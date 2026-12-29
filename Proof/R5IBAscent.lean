import R5IBAscentStep

/-! 普通下降路径经任意固定底串提升后仍为普通下降路径。 -/
namespace ZeroY.IBMS.Ascent
open Branch Gap Tree RankBridge Relation
set_option autoImplicit false
variable {A D X s : Expr}

theorem take (hs : Base s) (put : Put s (L A) X) (n : Nat) :
    X.take (s.values.length+n) = liftAt s hs (A.take n) := by
  let Y := X.take (s.values.length+n)
  let B := A.take n
  have h : Put s (L B) (liftAt s hs B) := rfl
  have ep : Y.values <+: X.values := List.take_prefix ..
  have len : Y.values.length = s.values.length+B.values.length := by
    change (X.values.take _).length = s.values.length + (A.values.take n).length
    rw [List.length_take,List.length_take,lift_length put]; omega
  apply parents_ext (len.trans (lift_length h).symm)
  intro r j hj
  rw [len] at hj
  have e := (pref_row ep r (show j < Y.values.length by omega)).2.symm
  rcases lt_or_ge j s.values.length with lt|ge
  · exact e.trans (((pref_row (p:=s) (x:=X) ⟨_,Eq.symm put⟩ r lt).2).trans
      (pref_row (p:=s) (x:=liftAt s hs B) ⟨_,rfl⟩ r lt).2.symm)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ge
  have hi := Nat.lt_of_add_lt_add_left hj
  have p : B.values <+: A.values := List.take_prefix ..
  change P Y.values r _ = P (liftAt s hs B).values r _
  rw [show P Y.values r _ = P X.values r _ from e,lift_parent hs put _ (hi.trans_le p.length_le),
    lift_parent hs h _ hi,show P B.values r i = _ from (pref_row p r hi).2.symm]

theorem zero (hs : Base s) (hp : 0 < A.values.length) :
    expandY (liftAt s hs A) 0 = liftAt s hs (expandY A 0) := by
  have h : Put s (L A) (liftAt s hs A) := rfl
  rw [expandY_zero,expandY_zero,last h hp,take hs h]

theorem simulate (hs : Base s) (pos : 0 < A.values.length) (m : Nat) :
    TransGen YStep (liftAt s hs (expandY A m)) (liftAt s hs A) := by
  have put : Put s (L A) (liftAt s hs A) := rfl
  have hp : 0 < (liftAt s hs A).values.length := by rw [lift_length put];omega
  cases e : expansionSite A.values with
  | none =>
    rw [expandY_eq_take_of_no_site _ _ e,← expandY_zero,← zero hs pos]
    exact .single (expandY_step hp 0)
  | some t =>
    obtain ⟨h,y⟩ := t
    cases h with
    | zero => exact bottom hs put e _
    | succ h => rw [← commute hs put e];exact .single (expandY_step hp m)

theorem step_up (hs : Base s) (e : YStep D A) :
    TransGen YStep (liftAt s hs D) (liftAt s hs A) := by
  obtain ⟨⟨m,rfl⟩,ne⟩ := e
  exact simulate hs (Nat.pos_of_ne_zero fun h => ne (R5IBOrder.empty_expand h _)) m

theorem strict (hs : Base s) (p : TransGen YStep D A) :
    TransGen YStep (liftAt s hs D) (liftAt s hs A) := by
  induction p with
  | single e => exact step_up hs e
  | tail _ e ih => exact ih.trans (step_up hs e)

theorem path (hs : Base s) (p : Path expandY D A) :
    Path expandY (liftAt s hs D) (liftAt s hs A) := by
  rcases path_cases p with rfl|q
  · exact .refl
  · exact (strict hs q).to_reflTransGen

theorem rank_lt (hs : Base s) (p : TransGen YStep D A) :
    Normalization.rank (liftAt s hs D) < Normalization.rank (liftAt s hs A) :=
  R5IBOrder.rank_lt_path (strict hs p)

end ZeroY.IBMS.Ascent
