import R5IBTreeBody
import R5IBPriceAlign

/-! 由同一个底行树及标签构造两份同步的替换。 -/
namespace ZeroY.IBMS.Tree
open Gap Price Lift RankBridge
set_option autoImplicit false
variable {A D X Y T U p s x y u v w z q t B E : Expr} {a b i j l k : Nat} {R : Expr → Expr → Prop}

structure Ready (D A : Expr) : Prop where
  len : D.values.length = A.values.length
  base : ∀ j, j < A.values.length → Gap.P D.values 0 j = Gap.P A.values 0 j
  one : ∀ {i}, i < A.values.length → (Gap.V D.values 1 i = 1 ↔ Gap.V A.values 1 i = 1)
  tag : ∀ {q i n}, Label A q i n → ∀ j, j < q.values.length →
    Gap.V D.values 0 (n+j) = Gap.V q.values 0 j + Gap.V D.values 0 i

def sectionAt (D p : Expr) := D.take p.values.length

def panelAt (D p s E : Expr) : Panel := ⟨sectionAt D p,E,p,s⟩

theorem emit (p : Expr) (hp : 0 < p.values.length) (l : Sequence) (pos : ∀ c ∈ l, 0 < c) :
    ∃ E, Put p l E := by
  refine ⟨⟨p.values ++ l,?_,?_⟩,rfl⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (p.legal.1 c) (pos c)
  · have ne := List.length_pos_iff.mp hp
    exact .inr ((List.head?_append_of_ne_nil _ ne).trans (p.legal.2.resolve_left ne))

theorem Ready.mark (f : Ready D A) (el : Put w (shift a q) X) (ha : At w a i)
    (pa : X.values <+: A.values) :
    Put (sectionAt D w) (shift (V D.values 0 i) q) (sectionAt D X) := by
  have lab := label_of_put ha el pa
  have hi := lab.within.trans f.len.ge
  unfold Put sectionAt
  rw [put_len el]
  change D.values.take _ = D.values.take _ ++ _
  rw [List.take_add]
  apply congrArg (D.values.take w.values.length ++ ·)
  unfold shift
  apply List.ext_getElem (by rw [List.length_map,List.length_take,List.length_drop]; omega)
  intro j hj hj'
  rw [List.length_map] at hj'
  have h := f.tag lab j hj'
  rw [Gap.base,Gap.base,List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem hj',
    Option.getD_some,Option.getD_some] at h
  rw [List.getElem_take,List.getElem_drop,List.getElem_map]
  exact h

theorem raise_parallel {p x : Panel} (g : Parallel R a b 0 l p x) (pr : x.d.values <+: D.values)
    (idx : i < p.d.values.length) (par : P D.values 0 x.d.values.length = some i) :
    Parallel R a b (V D.values 0 x.d.values.length) l p x := by
  cases g with
  | nil => exact .nil
  | @snoc a b _ l p y u w q t x e m gap gap' _ bd root root' prev wr kids rel tags =>
    have yp := prev.within.d.length_le
    have pp := kids.within.trans tags.within
    have du := pp.d.length_le
    have lw : u.d.values.length = y.d.values.length + 1 := by simp [show u.d.values = _ from wr.d]
    have lx : i < y.d.values.length := by omega
    have tx : y.d.values.length < x.d.values.length := by omega
    have val := head_val wr.d (pp.d.trans pr)
    unfold P mountainParent at par
    rw [Forest.layerParent_eq_nearestSmaller] at par
    have skip := (Forest.nearestSmaller_some_iff (fun h => linearParent_leftward h)).mp par |>.2.2
      y.d.values.length (linearParent_ancestor_of_lt tx)
    have bd' : V D.values 0 x.d.values.length ≤ e := by
      rw [← val]; exact not_lt.mp (fun h => not_le.mpr lx (skip h))
    exact .snoc gap gap' bd' bd root root' prev wr kids rel tags

theorem Ready.len_at (f : Ready D A) (hp : p.values <+: A.values) :
    (sectionAt D p).values.length = p.values.length := by
  change (D.values.take _).length = _
  rw [List.length_take,Nat.min_eq_left (hp.length_le.trans f.len.ge)]

theorem Ready.parallel (f : Ready D A) (g : Grove (fun q t => R q t ∧ Down t U) a l p s X Y)
    (stem : Stem p a i) (pa : X.values <+: A.values) (ne : 1 < a)
    (pre : U.values <+: E.values) (pos : 0 < U.values.length) :
    ∃ B, Parallel (fun q t => R q t ∧ Down t U) (V D.values 0 i) a 0 l
      (panelAt D p s E) (panelAt D X Y B) := by
  induction g generalizing E i with
  | nil => exact ⟨E,.nil⟩
  | @snoc a l b p s x y u v w z q t X Y gap bd root prev L H kids rel el er reach ih₁ ih₂ =>
    obtain ⟨_,_,hl,_,bl,_⟩ := paired_parts prev
    obtain ⟨_,_,hw,_,bkw,_⟩ := paired_parts kids
    have pw := pre_trans el pa
    have pu : u.values <+: A.values := (show u.values <+: w.values from ⟨_,hw.symm⟩).trans pw
    have px := pre_trans L pu
    have pp := (show p.values <+: x.values from ⟨_,hl.symm⟩).trans px
    obtain ⟨y',before⟩ := ih₁ stem px ne pre
    have high := fun c e => (bl c e).1
    have stem' := stem.extend gap root hl high L
    obtain ⟨par,_,ar⟩ := stem_parent stem gap root hl high L pu
    have ix := target_lt par
    have ip := stem.place.1
    have ia := ip.trans_le pp.length_le
    have id' := ia.trans_le f.len.ge
    have xd := ix.trans_le f.len.ge
    have pd := (f.base _ ix).trans par
    have vg : 2 ≤ V D.values 1 x.values.length := by
      have big := (stem.node gap root hl high L pu).2
      have n1 : V D.values 1 x.values.length ≠ 1 := mt (f.one ix).mp (by omega)
      have vp : 0 < V D.values 1 x.values.length := by
        rw [V,List.getElem?_eq_getElem (by simpa [mountainLayer,layerAfter_length] using xd),Option.getD_some]
        exact (mountainLayer_legal D.legal 1).1 _ (List.getElem_mem _)
      omega
    have dg := edge_gap pd vg
    have nr : V D.values 0 i ≠ 1 := by
      intro e
      have z := (none_iff D.legal id').mpr e
      rw [f.base i ia] at z
      have := (none_iff A.legal ia).mp z
      omega
    have lenx := f.len_at px
    have lenp := f.len_at pp
    have raised := raise_parallel before (D:=D) (List.take_prefix ..)
      (show i < (panelAt D p s E).d.values.length by exact ip.trans_eq lenp.symm)
      (show P D.values 0 (sectionAt D x).values.length = some i by rw [lenx]; exact pd)
    change Parallel _ _ _ (V D.values 0 (sectionAt D x).values.length) _ _ _ at raised
    rw [lenx] at raised
    have py' : U.values <+: y'.values := pre.trans before.within.e
    obtain ⟨v',yv⟩ := emit y' (pos.trans_le py'.length_le) [V D.values 0 x.values.length] (by simp; omega)
    have pv' := py'.trans (show y'.values <+: v'.values from ⟨_,Eq.symm yv⟩)
    have wr : Write (panelAt D x y y') (V D.values 0 x.values.length) b (panelAt D u v v') := by
      refine ⟨?_,yv,L,H⟩
      change D.values.take u.values.length = D.values.take x.values.length ++ _
      rw [show u.values.length = x.values.length+1 by simp [show u.values = _ from L],Gap.base]
      exact StrictPath.take_step _ _ xd
    obtain ⟨z',after⟩ := ih₂ stem' pw (by omega) pv'
    have pz' : U.values <+: z'.values := pv'.trans after.within.e
    obtain ⟨B,end'⟩ := emit z' (pos.trans_le pz'.length_le) (shift (V D.values 0 x.values.length) t)
      (fun _ he => lt_of_le_of_lt (Nat.zero_le _) (shift_gt he))
    have pt := pz'.trans (show z'.values <+: B.values from ⟨_,Eq.symm end'⟩)
    exact ⟨B,.snoc dg gap (Nat.zero_le _) bd (fun e => (nr e).elim) root raised wr after rel
      ⟨f.mark el (mark_at L hw bkw) pa,end',el,er,rel.2.trans (ordinary.path_prefix pt),reach⟩⟩

theorem wide_stem (hp : Stem p a i) (front : Front R l a p s T U) (wide : Wide l T)
    (left : Put T [l-1] u) : Stem u (l-1) T.values.length := by
  induction front generalizing i with
  | @tip a p s T U gap root prev =>
    obtain ⟨_,_,hl,_,bl⟩ := parts prev
    have ba : Back T.values l = some a := hl.symm ▸ back_more (hp.start _ gap root) (fun _ he => (bl _ he).1)
    obtain ⟨b,bb,lt⟩ := wide
    have eq := Option.some.inj (ba.symm.trans bb)
    apply hp.extend (by omega) (by intro e; have := root e; omega) hl _ left
    intro c e; have := (bl c e).1; omega
  | branch gap root prev l _ _ ih =>
    obtain ⟨_,_,hl,_,bl⟩ := parts prev
    exact ih (hp.extend gap root hl (fun _ e => (bl _ e).1) l) wide left

theorem rebuild_body (hp : Base p) (hs : Base s) (front : Front R l 1 p s T U)
    (L : Put T [l] X) (H : Put U [l] Y) (wide : Wide l T) (empty : R Expr.empty Expr.empty) (k : Nat)
    (f : Ready (I X (k+1)) (expandY X (k+1))) :
    ∃ u v E, Put T [l-1] u ∧ Put U [l-1] v ∧
      Price.Parallel (fun q t => R q t ∧ Down t U) (l-1) (l-1) 0 0 (.base u v)
        ⟨I X (k+1),E,expandY X (k+1),expandY Y (k+1)⟩ := by
  obtain ⟨u,v,lu,rv,g⟩ := wide_body hp hs front L H wide empty k
  obtain ⟨h,c,_,site,_⟩ := front_site hp hs front L H wide
  obtain ⟨_,_,eu,_,_⟩ := parts g
  obtain ⟨_,_,_,ev⟩ := front.parts'
  have pos := hs.1.trans_le (show s.values <+: U.values from ⟨_,ev.symm⟩).length_le
  have stem := wide_stem (stem_base hp) front wide lu
  obtain ⟨_,_,gt⟩ := wide
  obtain ⟨E,proof⟩ := f.parallel g stem (List.prefix_refl _) (by omega) ⟨_,Eq.symm rv⟩ pos
  have len : X.values.length-1 = T.values.length := by unfold Put at L; simp [L]
  have first := StrictPath.first_value site (selected_accepted X (k+1)) (Nat.zero_le _) _ le_rfl
  rw [if_pos rfl,len] at first
  have vl : StrictPath.V X 0 T.values.length = l := head_val L (List.prefix_refl _)
  rw [vl] at first
  have vd : V (I X (k+1)).values 0 T.values.length = l-1 := by
    rw [Gap.base,I,frozen_at_site site]; unfold StrictPath.W at first; omega
  have eq : sectionAt (I X (k+1)) u = u := by
    apply Expr.ext
    change (I X (k+1)).values.take u.values.length = u.values
    have le := (show u.values <+: (expandY X (k+1)).values from ⟨_,eu.symm⟩).length_le
    have pt := I_prefix X (Nat.zero_le (k+1))
    rw [I_zero,zero_put L] at pt
    rw [show u.values = _ from lu,List.length_append,List.length_singleton] at le ⊢
    rw [StrictPath.take_step _ _ (by rw [f.len]; exact le),← List.prefix_iff_eq_take.mp pt]
    rw [Gap.base] at vd; rw [vd]
  have endeq : sectionAt (I X (k+1)) (expandY X (k+1)) = I X (k+1) := by
    apply Expr.ext
    change (I X (k+1)).values.take _ = _
    rw [← f.len,List.take_length]
  unfold panelAt at proof
  rw [vd,eq,endeq] at proof
  exact ⟨u,v,E,lu,rv,proof⟩

end ZeroY.IBMS.Tree
