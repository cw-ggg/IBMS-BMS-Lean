import R5IBSevenInside

/-! 把所有七阶正参数的右侧普通来源收进同一个普通真后裔。 -/
namespace ZeroY.IBMS.Seven
open Tree Price RankBridge StrictPath More Relation
set_option autoImplicit false
variable {s x z : Expr} {k t h y : Nat} {u : Sequence}
theorem four_up (path : Path expandY s x) (hs : s.values = u ++ [t+1])
    (site : expansionSite s.values = some (h,y)) (high : 2 ≤ h)
    (len : y+1 < s.values.length-1) (v : StrictPath.V s 1 (s.values.length-1) = 5)
    (q : mountainParent s.values 1 (y+1) = some y) :
    Below expandY x (u ++ [t,t+4]) := by
  let F : Freeze := ∅
  have hf : Accepted s (1+1) F := .inl rfl
  have eq : expandY s 2 = frozen s F 2 := (frozen_empty ..).symm
  have l : s.values.length-1+1 < s.values.length-1+2*(s.values.length-1-y) := by omega
  have e := copy_rec site (m:=1) hf (by omega : 0 < h) l
  rw [next_parent site hf,Option.map_some,Option.getD_some] at e
  have e₁ := copy_rec site (m:=1) hf (by omega : 1 < h) l
  have par := frozenParent_at s F 1 y 0 1 _ rfl (show 1 < s.values.length-1-y by omega)
  simp only [Nat.zero_mul,Nat.add_zero,one_ne_zero,↓reduceIte,q,lt_self_iff_false,
    Nat.zero_add,Nat.one_mul,Nat.add_sub_of_le (by omega : y ≤ s.values.length-1),Option.map_some] at par
  have pos (r j : Nat) (hj : j < s.values.length-1+2*(s.values.length-1-y)) :
      0 < W s F h y 2 r j := by
    have lt : j < (frozenRow s F h y 2 r).length := by rw [frozenRow_length site]; exact hj
    rw [W,List.getElem?_eq_getElem lt,Option.getD_some]
    exact (frozenRow_legal site F 2 r).1 _ (List.getElem_mem _)
  have big : 4 ≤ W s F h y 2 1 (s.values.length-1+1) := by
    rw [par] at e₁
    have := pos 2 _ l
    have b := first_value site hf (by omega : 1 ≤ h) _ le_rfl
    rw [if_pos rfl,v] at b
    rw [if_neg (show (1,y+1) ∉ F by simp [F]),Option.map_some,Option.getD_some] at e₁
    simp only [Nat.reduceAdd] at e₁ b
    omega
  have len' : s.values.length-1 = u.length := by simp [hs]
  have last : V s 0 (s.values.length-1) = t+1 := by
    change s.values[s.values.length-1]?.getD 0 = _
    rw [len',hs,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have e₀ := first_value site (m:=1) hf (Nat.zero_le _) _ le_rfl
  rw [if_pos rfl,last] at e₀
  rw [len'] at e big e₀
  have h₀ : W s F h y 2 0 u.length = t := Nat.succ.inj e₀
  have h₁ : t+4 ≤ W s F h y 2 0 (u.length+1) := by simp only [Nat.reduceAdd] at e; omega
  have pre := List.prefix_iff_eq_take.mp (frozen_prefix s F (by decide : 0 ≤ 2))
  change (expandY s 0).values = (frozen s F 2).values.take (expandY s 0).values.length at pre
  rw [expandY_zero] at pre
  change s.values.take (s.values.length-1) = (frozen s F 2).values.take (s.values.take (s.values.length-1)).length at pre
  rw [len',hs,List.take_left] at pre
  have lx : u.length + 1 < (frozen s F 2).values.length := by rw [frozen_at_site site,frozenRow_length site,← len']; exact l
  have pref : (u ++ [t]) ++ [W s F h y 2 0 (u.length+1)] <+: (frozen s F 2).values := by
    rw [List.prefix_iff_eq_take,List.length_append,List.length_append,List.length_singleton,List.length_singleton,
      take_step _ _ lx,take_step _ u.length (by omega),← pre,frozen_at_site site]
    unfold W at h₀; rw [h₀]; rfl
  have d : Below expandY x (frozen s F 2).values := ⟨_,rfl,(show Path expandY (frozen s F 2) s from eq ▸ path_expand expandY s 2).trans path⟩
  simpa using (d.prefix ordinary pref).lower ordinary ordinary_two (by omega : 0 < t+4) h₁

variable {a : Nat} {p w : Expr}

theorem lift_mark (st : Lift.Stem s (a+1) p.values.length) {l : Sequence}
    (hx : Put s ([a+3] ++ l) x) :
    Gap.V x.values 1 s.values.length = 2 ∧ Gap.V x.values 2 s.values.length = 1 := by
  obtain ⟨v,sv,vx⟩ := split_put hx
  have h := (st.two (T:=s) (l:=[]) (by simp) (by simp) sv).2.2.2
  have g := (st.node (T:=s) (l:=[]) le_rfl (by omega) (by simp) (by simp) sv (Put_pre vx)).2
  have pos := (put_at_node sv).1.trans_le (Put_pre vx).length_le
  have e : Gap.V x.values 1 s.values.length = 2 := g.trans (by omega)
  have p1 := (pref_row (Put_pre vx) 1 (put_at_node sv).1).2.trans h
  exact ⟨e,by rw [Gap.step (r:=1) pos,Gap.P,p1];change Gap.V _ 1 _ - Gap.V _ 1 _ = _
              rw [e,show Gap.V x.values 1 0 = 1 from V_zero x _ (by omega)]⟩

def reachList (a k : Nat) := [a,a+k,a+k+2,a+k,a+4,a+8]

theorem bump (hk : 5 ≤ k) (st : Lift.Stem s (a+1) p.values.length)
    (hx : Put s [a+3,a+3+k,a+3+k+2,a+3+k,a+3+5] x) :
    Below expandY x (s.values ++ reachList (a+3) k) := by
  let b := a+3
  have eq : x.values = s.values ++ [b,b+k,b+k+2,b+k,b+5] := hx
  let i := s.values.length
  have len : x.values.length-1 = i+4 := by simp [eq,i]
  have e (j : Nat) : x.values[i+j]?.getD 0 = [b,b+k,b+k+2,b+k,b+5][j]?.getD 0 := by
    rw [eq,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  have c : x.values[i]?.getD 0 = b := e 0
  have l : x.values[i+4]?.getD 0 = b+5 := e 4
  have v : x.values[i+1]?.getD 0 = b+k := e 1
  obtain ⟨e1,e2⟩ := lift_mark st (l:=[b+k,b+k+2,b+k,b+5]) hx
  change Gap.V x.values 1 i = 2 at e1
  change Gap.V x.values 2 i = 1 at e2
  have p : Gap.P x.values 0 (i+4) = some i := by
    apply Gap.initial (by omega) (by omega)
    intro j lo hi
    have u : x.values[i+2]?.getD 0 = b+k+2 := e 2
    have w : x.values[i+3]?.getD 0 = b+k := e 3
    rcases show j=i+1 ∨ j=i+2 ∨ j=i+3 by omega with rfl|rfl|rfl <;> omega
  have p' : Gap.P x.values 0 (i+1) = some i := Gap.initial (by omega) (by omega) (by intros; omega)
  have q' : Gap.P x.values 1 (i+1) = some i := by
    apply Gap.keep p'
    rw [Gap.step (j:=i+1) (r:=0) (by omega),p',e1]
    change 2 < x.values[i+1]?.getD 0 - x.values[i]?.getD 0; omega
  have hi : i+4 < x.values.length := by omega
  have v₁ : Gap.V x.values 1 (i+4) = 5 := by
    rw [Gap.step (r:=0) hi,p]; change x.values[i+4]?.getD 0 - x.values[i]?.getD 0 = _; omega
  have p₁ := Gap.keep p (by rw [e1,v₁]; decide)
  have v₂ : Gap.V x.values 2 (i+4) = 3 := by rw [Gap.step (r:=1) hi,p₁]; simp [v₁,e1]
  have p₂ := Gap.keep p₁ (by rw [e2,v₂]; decide)
  have v₃ : Gap.V x.values 3 (i+4) = 2 := by rw [Gap.step (r:=2) hi,p₂]; simp [v₂,e2]
  have v₀ : Gap.V x.values 3 i = 1 := by
    rw [Gap.step (r:=2) (by omega), (Gap.none_iff x.legal (by omega)).mpr e2]
  have p₃ := Gap.keep p₂ (by rw [v₀,v₃]; decide)
  have site : expansionSite x.values = some (3,i) := by
    rw [site_iff_unitDifference,UnitDifference,len]
    exact ⟨p₃,by change Gap.V x.values 3 (i+4) - Gap.V x.values 3 i = 1; omega⟩
  have h : x.values = (s.values ++ [b,b+k,b+k+2,b+k]) ++ [b+4+1] := by simpa using eq
  simpa [reachList,b] using four_up .refl h site (by decide) (by omega) (by rw [len];exact v₁) q'

def Enclosure (k : Nat) (x : Expr) := ∃ l, Put (x.take 8) l x ∧ (x.take 8).values = trunk k ∧ ∀ j ∈ l, Gap.b k ≤ j

theorem trunk_in (ht : p.values = trunk k) : Enclosure k p := by
  have l : p.values.length = 8 := by rw [ht]; rfl
  have e : p.take 8 = p := Expr.ext (by change p.values.take 8 = _; rw [← l,List.take_length])
  exact ⟨[],by simp [Put,e],by rw [e,ht],by simp⟩

theorem Enclosure.data (hk : 5 ≤ k) (h : Enclosure k p) :
    8 ≤ p.values.length ∧ [1,k,k+2,k-1] <+: p.values ∧ Base p ∧
      ∀ j, 3 < j → j < p.values.length → Gap.b k ≤ V p 0 j := by
  obtain ⟨l,hx,ht,hi⟩ := h
  have e : p.values = [1,k,k+2,k-1] ++ (body k ++ body k ++ l) := by
    rw [show p.values = _ from hx,ht,trunk];simp [List.append_assoc]
  have bg := Gap.b_gt (by omega : 2 ≤ k)
  refine ⟨by simp [e,body],⟨_,e.symm⟩,?_,?_⟩
  · rw [show Base p = High p.values 3 from rfl,e]
    apply high_cons (l:=[k,k+2,k-1] ++ (body k ++ body k ++ l)) _ rfl
    simp [body]; refine ⟨?_,?_,?_,?_,?_⟩ <;> first | omega | (intro c hc;have := hi c hc;omega)
  intro j lo lt
  rw [e,List.length_append] at lt
  change Gap.b k ≤ p.values[j]?.getD 0
  rw [e,List.getElem?_append_right (show [1,k,k+2,k-1].length ≤ j from lo),List.getElem?_eq_getElem (by have f : [1,k,k+2,k-1].length = 4 := rfl;omega),Option.getD_some]
  have g : ∀ c ∈ body k ++ body k ++ l, Gap.b k ≤ c := by simp [body]; exact hi
  exact g _ (List.getElem_mem _)

theorem Enclosure.column (hk : 5 ≤ k) (h : Enclosure k p) (e : Put p [Gap.b k] w) (pre : w.values <+: x.values) :
    (∀ r, r ≤ k-2 → V x r 3 = k-1-r ∧ (r < k-2 → mountainParent x.values r 3 = some 0)) ∧
    ∀ r, r ≤ k-2 → V x r p.values.length = Gap.b (k-r) ∧ mountainParent x.values r p.values.length = some 3 := by
  obtain ⟨l,f,_,g⟩ := h.data hk
  have b := (Put_pre e).trans pre
  apply tall hk (f.trans b) ((put_at_node e).1.trans_le pre.length_le) (by omega) (head_val e pre)
  intro j lo hi
  exact (g j lo hi).trans_eq (pref_row b 0 hi).1.symm

theorem Enclosure.stem (hk : 5 ≤ k) (h : Enclosure k p) (e : Put p [Gap.b k] w) :
    Lift.Stem w (Gap.b k) p.values.length := by
  have big := Gap.b_gt (by omega : 2 ≤ k)
  refine ⟨put_base (h.data hk).2.2.1 e (by simp;omega),by omega,put_at_node e,
    .inr (by simp [show w.values = _ from e]),?_⟩
  intro X pre
  obtain ⟨a,c⟩ := h.column hk e pre
  have u := (c 0 (by omega)).2
  have v := (a 0 (by omega)).2 (by omega)
  refine ⟨.inr (.tail (.single u) v),?_⟩
  rintro j (rfl|anc)
  · exact .inr (show 2 ≤ V X 1 _ by rw [(c 1 (by omega)).1];have := floor_one hk;omega)
  rcases Forest.ancestor_eq_or_below_parent u anc with rfl|d
  · exact .inr (show 2 ≤ V X 1 3 by rw [(a 1 (by omega)).1];omega)
  exact .inl (Gap.root_only v d)

theorem cap_source (hk : 5 ≤ k) (ht : p.values = trunk k) (hx : Put p (body k) x) :
    Below expandY x (p.values ++ [Gap.b k] ++ reachList (Gap.b k+2) k) := by
  obtain ⟨s,e,_⟩ := split_put (l:=[Gap.b k]) (u:=[Gap.b k+3]) hx
  let a := Gap.b k+2
  have h : Below expandY x (s.values ++ [a,a+k] ++ [a+k+2+1]) := by
    rw [show s.values = _ from e,List.append_assoc _ [a,a+k]];exact cap_start hk ht hx
  have g : Below expandY x (s.values ++ [a] ++ [a+k] ++ [a+k+2] ++ [a+k+1]) := by
    simpa using h.pair ordinary ordinary_two (by omega : 0 < a+k+1) (by omega : a+k+1 ≤ a+k+2) (by omega)
  have f : Below expandY x (s.values ++ [a,a+k,a+k+2,a+k] ++ [a+k+2]) := by
    simpa using again ordinary_agrees g (by simp) 1
  obtain ⟨u,hu,pu⟩ := f.lower ordinary ordinary_two (by omega : 0 < a+5) (by omega)
  have ef : Put s [a,a+k,a+k+2,a+k,a+5] u := by simpa [Put] using hu
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (show Gap.b k ≠ 0 by
    have := Gap.b_gt (by omega : 2 ≤ k);omega)
  have st := (trunk_in ht).stem hk e
  unfold a at ef
  rw [hd] at st ef
  obtain ⟨v,hv,pv⟩ := bump hk st ef
  rw [← show Gap.b k+2 = d+3 by omega,show s.values = _ from e] at hv
  exact ⟨v,hv,pv.trans pu⟩

theorem ordinary_cap (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ t z, t.values = trunk k ∧ Put t ([Gap.b k] ++ reachList (Gap.b k+2) k) z ∧
      rank p ≤ Normalization.rank t ∧ TransGen YStep z p := by
  obtain ⟨t,x,ht,hx,c,d⟩ := support hk hp
  obtain ⟨z,e,f⟩ := cap_source hk ht hx
  exact ⟨t,z,ht,by rw [Put,e,List.append_assoc],c,by rcases path_cases f with rfl|q; exact d; exact q.trans d⟩

end ZeroY.IBMS.Seven
