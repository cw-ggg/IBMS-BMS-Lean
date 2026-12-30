import R5IBSevenRoom

/-! 活动行 1 的第一新块是旧块的底行等距平移。 -/
namespace ZeroY.IBMS.Seven.Generic
open Tree Lift Gap Forest Price RankBridge More Relation
set_option autoImplicit false
variable {p s A B X Y : Expr} {k i j d c w t : Nat} {u v : Sequence}

theorem first (f : Inside X 1 c w) (eq : V (expandY X 1).values 0 (c+w) = V X.values 0 c + d)
    (lt : t < w) : V (expandY X 1).values 0 (c+w+t) = V X.values 0 (c+t) + d := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases Nat.eq_zero_or_pos t with rfl|pos
    · exact eq
    obtain ⟨b,pb,lo⟩ := f.bot pos lt.le
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lo
    have ia : a < t := Nat.lt_of_add_lt_add_left (left _ _ pb)
    have par := f.fp (k:=0) (m:=0) le_rfl lt (by decide : 0 < 1)
    have top := f.top (k:=0) (m:=0) le_rfl lt
    have p : P (expandY X 1).values 0 (c+w+t) = some (c+w+a) := by
      simpa [pos.ne',pb,Seven.place,show ¬ c+a < c by omega,Nat.add_assoc,Nat.add_comm a w] using par
    simp only [Nat.zero_mul,Nat.add_zero] at top
    have one := StrictPath.row_rec X 0 (LocalFreeze.valid pb)
    have two := StrictPath.row_rec (expandY X 1) 0 (LocalFreeze.valid p)
    unfold P at p pb
    rw [p,Option.map_some,Option.getD_some] at two
    rw [pb,Option.map_some,Option.getD_some] at one
    change V _ 0 _ = V _ 1 _ + V _ 0 _ at one two
    rw [two,top,ih a ia (ia.trans lt),one,Nat.add_assoc]

theorem first_block (f : Inside X 1 c w) (e : X.values = u ++ v ++ [10])
    (s : u.length = c) (a : V X.values 0 c = 3) :
    (expandY X 1).values = u ++ v ++ add 6 v := by
  have width : v.length = w := by have h := f.endpos;rw [e] at h;simp at h;omega
  have len : (expandY X 1).values.length = c+w+w := by rw [f.len,Nat.one_mul]
  have e' : X.values.length-1 = c+w := by rw [f.endpos,Nat.add_sub_cancel]
  have h : V X.values 0 (c+w) = 10 := by
    rw [Gap.base,e,show c+w=(u ++ v).length by simp [s,width],List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have z := StrictPath.first_value f.site (m:=0) (F:=∅) (.inl rfl) (by decide : 0 ≤ 1) _ le_rfl
  rw [if_pos rfl,e',show StrictPath.V X 0 _ = _ from h] at z
  have eq : V (expandY X 1).values 0 (c+w) = V X.values 0 c+6 := by
    rw [a,Gap.base,← frozen_empty,frozen_at_site f.site];exact Nat.succ.inj z
  apply seq_ext (by rw [len];simp [add,width,s];omega)
  intro j hj
  change V (expandY X 1).values 0 j = _
  rcases lt_or_ge j (c+w) with lt|ge
  · rw [(f.old _ _ lt).1,Gap.base,e,List.getElem?_append_left (by simp [s,width];omega),
      List.getElem?_append_left (l₁:=u ++ v) (by simp [s,width];omega)]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ge
  have lt : t < w := by omega
  rw [first f eq lt,Gap.base,e,List.getElem?_append_left (by simp [s,width];omega),
    List.getElem?_append_right (by omega),List.getElem?_append_right (by simp [s,width]),
    List.length_append,s,width,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,add,List.getElem?_map,
    List.getElem?_eq_getElem (by omega)];rfl


theorem under_ten (bs : Base s) (hi : ∀ i ∈ u, 7 ≤ i)
    (put : Put s ([3] ++ u ++ [7] ++ [10]) X) :
    (expandY X 1).values = s.values ++ ([3] ++ u ++ [7]) ++ add 6 ([3] ++ u ++ [7]) := by
  obtain ⟨B,sb,bx⟩ := split_put put
  obtain ⟨A,sa,ab⟩ := split_put sb
  have f := stemSeven bs sa hi ab
  obtain ⟨z,sz,za⟩ := split_put sa
  have zs := (stem_base bs).extend le_rfl (by simp) (l:=[]) (by simp) (by simp) sz
  have v := (zs.node (by decide : 3+2 ≤ 7) (by decide) za hi ab (Put_pre bx)).2
  have pp := stem_parent zs (by decide : 3+2 ≤ 7) (by decide) za hi ab (Put_pre bx)
  have z1 : V X.values 1 s.values.length = 2 :=
    ((stem_base bs).node (by decide : 1+2 ≤ 3) (by simp) (l:=[]) (by simp) (by simp)
      sz ((Put_pre za).trans ((Put_pre ab).trans (Put_pre bx)))).2
  have pv := stem_parent f (by decide : 7+2 ≤ 10) (by decide) (l:=[]) (by simp) (by simp) bx (List.prefix_refl _)
  have top := (f.node (by decide : 7+2 ≤ 10) (by decide) (l:=[]) (by simp) (by simp) bx (List.prefix_refl _)).2
  have one : P X.values 1 B.values.length = some s.values.length := by
    refine next_iff.mpr ⟨.tail (.single pv.1) pp.1,by rw [z1,top];decide,?_⟩
    intro j anc lt
    rcases ancestor_eq_or_below_parent pv.1 anc with rfl|a
    · rw [v,top] at lt;omega
    rcases ancestor_eq_or_below_parent pp.1 a with rfl|q
    · exact le_rfl
    exact (ancestor_lt (left _ _) q).le
  have site : Inside X 1 s.values.length ([3] ++ u ++ [7]).length := by
    refine ⟨(site_iff_unitDifference ..).mpr ?_,by decide,by simp [show X.values = _ from bx,show B.values = _ from sb];omega⟩
    change P X.values 1 _ = _ ∧ V X.values 1 _ - V X.values 1 _ = 1
    rw [show X.values.length - 1 = B.values.length by simp [show X.values = _ from bx],one,top,z1];exact ⟨rfl,rfl⟩
  exact first_block site (by rw [show X.values = _ from bx,show B.values = _ from sb]) rfl pp.2.2

end ZeroY.IBMS.Seven.Generic
