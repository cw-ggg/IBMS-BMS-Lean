import R5IBSevenTranslate

/-! 在同一前缀后把从 3 到 7 的段再挂一次。第 2 行及以上相同。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More LocalFreeze
set_option autoImplicit false
variable {X Y T U : Expr} {r j q i y x k n w : Nat} {l : Sequence}

structure LastSeven (Y : Expr) (y w : Nat) : Prop where
  width : 0 < w
  endpos : Y.values.length = y+w+1
  site : Site Y (y+w) y 2
  par : ∀ r < 2, P Y.values r (y+w) = some y
  root : ∀ r < 2, P Y.values r y = some 0

theorem last_seven (b : Base T) (p : Put T ([3] ++ l ++ [7]) Y) (flo : ∀ c ∈ l, 7 ≤ c) :
    LastSeven Y T.values.length (l.length+1) := by
  let i := T.values.length
  let x := i+(l.length+1)
  have eq : Y.values = T.values ++ [3] ++ l ++ [7] := by rw [show Y.values = _ from p];simp
  have endpos : Y.values.length = x+1 := by simp [eq,x,i];omega
  obtain ⟨u,g1,g2⟩ := above_three (v:=l ++ [7]) b (by simpa [Put] using p : Put T ([3] ++ (l ++ [7])) Y)
  change Gap.V Y.values 1 i = 2 at g1
  change Gap.V Y.values 2 i = 1 at g2
  have val : V Y.values 0 i = 3 := by rw [Gap.base,eq,List.append_assoc,List.append_assoc,
    List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have vx : V Y.values 0 x = 7 := by
    have ll : (T.values ++ [3] ++ l).length = x := by simp [x,i]
    rw [Gap.base,eq,← ll,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have lo : i < x := by unfold x;omega
  have par : P Y.values 0 x = some i := by
    apply initial lo (by change V Y.values 0 _ < V Y.values 0 _;omega)
    intro j left right
    change V Y.values 0 _ ≤ Y.values[j]?.getD 0
    have ll : (T.values ++ [3]).length = i+1 := by simp [i]
    have ll' : (T.values ++ [3] ++ l).length = x := by simp [x,i]
    rw [vx,eq,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),
      List.getElem?_eq_getElem (by unfold x at right;omega),Option.getD_some]
    exact flo _ (List.getElem_mem _)
  have diff : V Y.values 1 x = 4 := by rw [step (r:=0) (by omega),par];simp [val,vx]
  have pa := Gap.keep par (by rw [diff,g1];decide)
  have two : V Y.values 2 x = 2 := by rw [step (r:=1) (by omega),pa];simp [g1,diff]
  have pb := Gap.keep pa (by rw [two,g2];decide)
  refine ⟨by omega,endpos,⟨by show x = _;omega,pa,pb,g1,diff⟩,?_,?_⟩
  · rintro (r|r) hr
    · exact par
    obtain rfl : r=0 := by omega
    exact pa
  have p0 : P Y.values 0 i = some 0 := by
    apply initial b.1 (by change V Y.values 0 _ < V Y.values 0 _;rw [val,show V Y.values 0 0 = 1 from StrictPath.V_zero _ _ (by omega)];decide)
    intro j hj lt
    rw [show Y.values[i]?.getD 0 = 3 from val,show Y.values = _ from p,List.getElem?_append_left lt]
    exact b.2 j hj lt
  rintro (r|r) hr
  · exact p0
  obtain rfl : r=0 := by omega
  exact Gap.keep p0 (by rw [g1,show V Y.values 1 0 = 1 from StrictPath.V_zero _ _ (by omega)];decide)

structure Rehang (Y X : Expr) (y w : Nat) : Prop where
  old : LastSeven Y y w
  new : LastSeven X (y+w) w
  pre : ∃ U : Expr, U.values.length = y+w ∧ U.values <+: Y.values ∧ U.values <+: X.values
  val : ∀ i ≤ w, V Y.values 0 (y+i) = V X.values 0 (y+w+i)

theorem rehang (b : Base T) (p : Put T ([3] ++ l) U) (f : Put U [7] Y)
    (g : Put U ([3] ++ l ++ [7]) X) (flo : ∀ c ∈ l, 7 ≤ c) :
    Rehang Y X T.values.length (l.length+1) := by
  have len : U.values.length = T.values.length+(l.length+1) := by simp [show U.values = _ from p]
  have a := put_join p f
  have e := last_seven (put_base b p (by simp;intro c hc;have := flo c hc;omega)) g flo
  rw [len] at e
  refine ⟨last_seven b a flo,e,⟨U,len,Put_pre f,Put_pre g⟩,?_⟩
  intro i _
  rw [Gap.base,Gap.base,show Y.values = _ from a,show X.values = _ from g,←len,
    List.getElem?_append_right (Nat.le_add_right ..),List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

theorem Rehang.sync (h : Rehang Y X y w) : Sync Y X (Joint y (y+w) (w+1)) := by
  have ly := h.old.endpos
  have lx := h.new.endpos
  have y0 := left _ _ (h.old.root 0 (by decide))
  refine ⟨?_,?_,?_⟩
  · rintro i j (⟨rfl,rfl⟩|⟨t,ht,rfl,rfl⟩) <;> omega
  · rintro i j (⟨rfl,rfl⟩|⟨t,ht,rfl,rfl⟩)
    · exact (StrictPath.V_zero _ 0 (by omega)).trans (StrictPath.V_zero _ 0 (by omega)).symm
    exact h.val _ (by omega)
  rintro i j (⟨rfl,rfl⟩|⟨t,ht,rfl,rfl⟩)
  · exact .inl ⟨mountainParent_zero ..,mountainParent_zero ..⟩
  by_cases e : t = 0
  · subst t; exact .inr ⟨_,_,h.old.root _ (by decide),h.new.root _ (by decide),.inl ⟨rfl,rfl⟩⟩
  obtain ⟨a,p,lo⟩ := h.old.site.parent (by omega : y < y+t) (by omega)
  have lt := left _ _ p
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lo
  refine .inr ⟨_,y+w+u,p,?_,.inr ⟨u,by omega,rfl,rfl⟩⟩
  rw [Gap.P,mountainParent,layerParent_eq_nearestSmaller] at p
  obtain ⟨_,below,skip⟩ := (nearestSmaller_some_iff (fun e => linearParent_leftward e)).mp p
  apply initial (by omega)
  · change V X.values 0 _ < V X.values 0 _
    rw [← h.val u (by omega),← h.val t (by omega)]
    exact below
  intro j lo hi
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : y+w ≤ j)
  change V X.values 0 _ ≤ V X.values 0 _
  rw [← h.val t (by omega),← h.val v (by omega)]
  exact not_lt.mp fun lt => not_le.mpr (by omega : y+u < y+v) (skip _ (linearParent_ancestor_of_lt (by omega)) lt)

abbrev place (y w i : Nat) := if i < y then i else i + w

theorem Rehang.transfer (h : Rehang Y X y w) (r i : Nat) (hi : i ≤ w) :
    P X.values r (y+w+i) = (P Y.values r (y+i)).map (place y w) := by
  have e : Joint y (y+w) (w+1) (y+i) (y+w+i) := .inr ⟨i,by omega,rfl,rfl⟩
  rcases (h.sync.rows r).2 e with ⟨a,b⟩|⟨j,k,a,b,eq⟩
  · rw [a,b];rfl
  rw [a,b,Option.map_some]
  have y0 := left _ _ (h.old.root 0 (by decide))
  rcases eq with ⟨rfl,rfl⟩|⟨d,_,rfl,rfl⟩
  · simp [place,y0]
  simp [place];omega

theorem LastSeven.len (h : LastSeven Y y w) (m : Nat) :
    (expandY Y m).values.length = y+w + m*w := by
  have e := h.endpos
  rw [← frozen_empty,frozen_at_site h.site.site,frozenRow_length h.site.site,e];simp

theorem LastSeven.atCol (h : LastSeven Y y w) {m b i : Nat} (hb : b < m) (hi : i < w) :
    V (expandY Y m).values 2 (y+w+b*w+i) = V Y.values 2 (y+i) ∧
    ∀ r < 2, P (expandY Y m).values r (y+w+b*w+i) =
      if i=0 then some (y+b*w) else (P Y.values r (y+i)).map (place y ((b+1)*w)) := by
  have pos : y+w+b*w+i < (expandY Y m).values.length := by
    rw [h.len]
    have := Nat.mul_le_mul_right w hb;rw [Nat.succ_mul] at this;omega
  have e : Y.values.length-1 = y+w := h.site.last.symm
  have wd : Y.values.length-1-y = w := by omega
  constructor
  · have ht := pos
    rw [h.len] at ht
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have ff : Accepted Y (m+1) ∅ := .inl rfl
    rw [← frozen_empty]
    change StrictPath.V _ _ _ = _
    have lt : y+w+b*w+i < Y.values.length-1+(m+1)*(Y.values.length-1-y) := by rwa [wd,e]
    rw [actual_row h.site.site ff le_rfl lt,show y+w+b*w+i = col Y y (b+1) (y+i) by
      unfold col Tree.width lastCol;rw [wd,Nat.succ_mul];omega]
    exact top_col h.site.site (Nat.le_add_right ..) (by unfold lastCol;omega) hb ∅
  intro r hr
  rw [P,ordinary_low h.site.site hr pos]
  have f := frozenParent_at Y ∅ r y b i w wd hi
  by_cases eq : i=0
  · subst i;simpa [e,h.par r hr] using f
  simpa [e,eq,place,P] using f

theorem old_row {D : Expr} (pre : U.values <+: D.values) (lt : U.values.length ≤ D.values.length-1)
    (m r i : Nat) (hi : i < U.values.length) :
    V (expandY D m).values r i = V U.values r i ∧ P (expandY D m).values r i = P U.values r i := by
  apply pref_row _ r hi
  apply List.IsPrefix.trans _ (ordinary_prefix D (Nat.zero_le m))
  rw [expandY_zero]
  change U.values <+: D.values.take _
  rw [List.prefix_iff_eq_take,List.take_take,Nat.min_eq_left lt]
  exact List.prefix_iff_eq_take.mp pre

theorem LastSeven.first (h : LastSeven Y y w) {i m : Nat} (hi : i < y+w) (r : Nat) :
    V (expandY Y m).values r i = V Y.values r i ∧ P (expandY Y m).values r i = P Y.values r i := by
  let B := Y.take (y+w)
  have e : B.values.length = y+w := by simp [B,Expr.take,h.endpos]
  have pre : B.values <+: Y.values := List.take_prefix ..
  have hr := old_row pre (by rw [e,h.endpos];omega) m r i (by omega)
  have ir := pref_row pre r (by omega : i < B.values.length)
  exact ⟨hr.1.trans ir.1.symm,hr.2.trans ir.2.symm⟩

theorem Rehang.len (h : Rehang Y X y w) (m : Nat) :
    (expandY X m).values.length = (expandY Y (m+1)).values.length := by
  rw [h.new.len,h.old.len,Nat.succ_mul];omega

theorem Rehang.old_row (h : Rehang Y X y w) {i : Nat} (hi : i < y+w) (m r : Nat) :
    V (expandY X m).values r i = V (expandY Y (m+1)).values r i ∧
      P (expandY X m).values r i = P (expandY Y (m+1)).values r i := by
  obtain ⟨U,e,a,b⟩ := h.pre
  have u := Seven.old_row a (by rw [e,h.old.endpos];omega) (m+1) r i (by omega)
  have v := Seven.old_row b (by rw [e,h.new.endpos];omega) m r i (by omega)
  exact ⟨v.1.trans u.1.symm,v.2.trans u.2.symm⟩

theorem Rehang.rows (h : Rehang Y X y w) {m i : Nat} (hi : i < (expandY X m).values.length) :
    V (expandY X m).values 2 i = V (expandY Y (m+1)).values 2 i ∧
     (i ≠ y+w → ∀ r < 2, P (expandY X m).values r i = P (expandY Y (m+1)).values r i) := by
  rcases lt_or_ge i (y+w) with lt|ge
  · exact ⟨(h.old_row lt m 2).1,fun _ r _ => (h.old_row lt m r).2⟩
  have v (u : Nat) (hu : u < w) : V X.values 2 (y+w+u) = V Y.values 2 (y+u) :=
    ((h.sync.rows 2).1 (.inr ⟨u,by omega,rfl,rfl⟩)).symm
  rw [h.new.len] at hi
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ge
  rcases lt_or_ge a w with aw|wa
  · have ys := h.old.atCol (by omega : 0 < m+1) aw
    simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add] at ys
    have xs (r : Nat) := h.new.first (m:=m) (by omega : y+w+a < y+w+w) r
    refine ⟨(xs _).1.trans ((v a aw).trans ys.1.symm),?_⟩
    intro ne r hr
    rw [(xs _).2,h.transfer r _ aw.le,ys.2 r hr,if_neg (by omega : a ≠ 0),Nat.one_mul]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le wa
  let d := b / w
  let t := b % w
  have wt : t < w := Nat.mod_lt _ h.old.width
  have de : b = d*w+t := by unfold d t;rw [Nat.mul_comm,Nat.div_add_mod]
  have dm : d < m := lt_of_not_ge fun ge => by have := Nat.mul_le_mul_right w ge;omega
  have xs := h.new.atCol dm wt
  have ys := h.old.atCol (Nat.succ_lt_succ dm) wt
  rw [show y+w+(d+1)*w+t = y+w+w+d*w+t by rw [Nat.succ_mul];omega] at ys
  rw [show y+w+(w+b) = y+w+w+d*w+t by omega]
  refine ⟨xs.1.trans ((v t wt).trans ys.1.symm),?_⟩
  intro _ r hr
  rw [xs.2 r hr,ys.2 r hr,h.transfer r _ wt.le]
  split
  · rw [Nat.succ_mul];congr 1;omega
  rw [Option.map_map]
  congr 1
  funext j
  simp only [Function.comp_apply,place,Nat.succ_mul]
  split_ifs <;> omega

theorem Rehang.base (h : Rehang Y X y w) (m : Nat) (r : Nat) (hr : r < 2) :
    P (expandY X m).values r (y+w) = some 0 ∧
      Ancestor (P (expandY Y (m+1)).values r) (y+w) 0 ∧ V (expandY X m).values 2 (y+w) = 1 := by
  have hw := h.old.width
  have ys := (h.old.atCol (by omega : 0 < m+1) hw).2 r hr
  simp at ys
  have g (r : Nat) := h.new.first (m:=m) (by omega : y+w < y+w+w) r
  exact ⟨(g _).2.trans (h.new.root r hr),.tail (.single ys)
    ((h.old.first (m:=m+1) (by omega : y < y+w) r).2.trans (h.old.root _ hr)),
    (g _).1.trans h.new.site.top.2⟩
private theorem follow {f g : ParentMap} (hf : Leftward f) (hg : Leftward g) (a : Ancestor f i j)
    (ok : ∀ t, j < t → (t = i ∨ Ancestor f i t) → f t = g t) :
    Ancestor g i j ∧ ∀ t, j < t → Ancestor g i t → Ancestor f i t := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have eq := ok i (ancestor_lt hf a) (.inl rfl)
    rcases YesMetaZFC.BMS.transGen_head a with h|⟨k,h,ak⟩
    · have e := eq.symm.trans h
      refine ⟨.single e,?_⟩
      intro t lt at'
      rcases ancestor_eq_or_below_parent e at' with rfl|ta
      · omega
      · have := ancestor_lt hg ta; omega
    obtain ⟨path,back⟩ := ih k (hf h) ak (by
      rintro t lt (rfl|a)
      · exact ok t lt (.inr (.single h))
      · exact ok t lt (.inr (.head h a)))
    have e := eq.symm.trans h
    refine ⟨.head e path,?_⟩
    intro t lt at'
    rcases ancestor_eq_or_below_parent e at' with rfl|ta
    · exact .single h
    exact .head h (back t lt ta)

private theorem next_equal (len : X.values.length = Y.values.length)
    (val : ∀ i, i < X.values.length → V X.values (r+1) i = V Y.values (r+1) i)
    (prev : ∀ i, i < X.values.length → V X.values (r+1) i ≠ 1 → P X.values r i = P Y.values r i)
    (hi : i < X.values.length) : P X.values (r+1) i = P Y.values (r+1) i := by
  cases par : P X.values (r+1) i with
  | none =>
    exact ((none_iff Y.legal (len ▸ hi)).mpr ((val _ hi).symm.trans ((none_iff X.legal hi).mp par))).symm
  | some j =>
    obtain ⟨anc,lt,skip⟩ := next_iff.mp par
    have jl := left _ _ par
    have one : 1 < V X.values (r+1) i := lt_of_le_of_lt (pos X _ (jl.trans hi)) lt
    have ok (t : Nat) (jt : j < t) (path : t=i ∨ Ancestor (P X.values r) i t) :
        P X.values r t = P Y.values r t := by
      rcases path with rfl|a
      · exact prev _ hi one.ne'
      exact prev _ ((ancestor_lt (left _ _) a).trans hi) (fun h => not_le.mpr jt
        (skip t a (by rw [h]; exact one)))
    obtain ⟨a,back⟩ := follow (left _ _) (left _ _) anc ok
    symm
    apply next_iff.mpr
    refine ⟨a,(val _ (jl.trans hi)).symm.trans_lt (lt.trans_eq (val _ hi)),?_⟩
    intro t at' smaller
    by_contra! jt
    have ta := back t jt at'
    apply not_le.mpr jt (skip t ta _)
    rw [val _ ((ancestor_lt (left _ _) ta).trans hi),val _ hi]; exact smaller

theorem Rehang.high (h : Rehang Y X y w) (m r : Nat) (hr : 2 ≤ r)
    (hi : i < (expandY X m).values.length) :
    V (expandY X m).values r i = V (expandY Y (m+1)).values r i ∧
    P (expandY X m).values r i = P (expandY Y (m+1)).values r i := by
  induction hr generalizing i with
  | refl =>
    refine ⟨(h.rows hi).1,next_equal (r:=1) (h.len m) (fun _ e => (h.rows e).1) ?_ hi⟩
    intro i hi ne
    exact (h.rows hi).2 (fun e => ne (e ▸ (h.base m 1 (by decide)).2.2)) 1 (by decide)
  | @step r _ ih =>
    have val (j : Nat) (hj : j < (expandY X m).values.length) :
        V (expandY X m).values (r+1) j = V (expandY Y (m+1)).values (r+1) j := by
      rw [step hj,step (hj.trans_eq (h.len m)),(ih hj).2]
      cases par : P (expandY Y (m+1)).values r j with
      | none => rfl
      | some k => simp only [(ih hj).1,(ih ((left _ _ par).trans hj)).1]
    exact ⟨val i hi,next_equal (h.len m) val (fun _ e _ => (ih e).2) hi⟩

theorem Rehang.graph (h : Rehang Y X y w) (m : Nat) : Subgraph (expandY X m) (expandY Y (m+1)) := by
  refine ⟨h.len m,?_⟩
  intro r i j par
  have hi := valid par
  rcases lt_or_ge r 2 with lo|ge
  · by_cases z : i = y+w
    · subst i
      rw [show mountainParent _ _ _ = _ from (h.base m r lo).1] at par
      cases par; exact (h.base m r lo).2.1
    exact .single (((h.rows hi).2 z r lo).symm.trans par)
  exact .single ((h.high _ _ ge hi).2.symm.trans par)

theorem Rehang.bound (h : Rehang Y X y w) : Normalization.rank X ≤ Normalization.rank Y := by
  apply not_lt.mp
  intro lt
  rw [Normalization.rank_eq (s:=X),Ordinal.lt_iSup_iff] at lt
  obtain ⟨⟨t,⟨m,rfl⟩,_⟩,lt⟩ := lt
  have pos : 0 < Y.values.length := by rw [h.old.endpos];omega
  exact not_le.mpr (lt_of_le_of_lt (R5IBOrder.ordinary_rank_le (h.graph m))
    (Normalization.rank_lt_step (expandY_step pos _))) (Order.lt_succ_iff.mp lt)

theorem rehang_bound (b : Base T) (p : Put T ([3] ++ l) U) (f : Put U [7] Y)
    (g : Put U ([3] ++ l ++ [7]) X) (flo : ∀ c ∈ l, 7 ≤ c) :
    Normalization.rank X ≤ Normalization.rank Y := (rehang b p f g flo).bound

end ZeroY.IBMS.Seven
