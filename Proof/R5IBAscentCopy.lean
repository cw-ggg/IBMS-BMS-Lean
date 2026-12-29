import R5IBAscentParents

/-! 对齐后的两个普通展开逐列具有提升后的父图。 -/
namespace ZeroY.IBMS.Ascent
open YesMetaZFC.BMS ZeroY.BMS Branch Gap Tree
set_option autoImplicit false
variable {A D s : Expr} {i j r m k n : Nat}
variable {c : ExpansionContext (encode A)} {d : ExpansionContext (encode D)}

theorem Aligned.map (a : Aligned c d n) (r k : Nat) (v : Option Nat) :
    (moved n r v).map (copyColumn d k) = moved n r (v.map (copyColumn c k)) := by
  cases v with
  | none =>
    simp only [moved, Option.map_none]
    split
    · rw [Option.map_some,copyColumn_good d k (by rw [a.root]; exact Nat.add_pos_left a.pos _)]
    · rfl
  | some p => simp only [moved,Option.map_some,a.shift]

theorem Aligned.copy (a : Aligned c d n) (km : k ≤ m) (hi : i < c.lastIndex) (r : Nat) :
    parent r ((encode D).expand m).raw (n + copyColumn c k i) =
      moved n r (parent r ((encode A).expand m).raw (copyColumn c k i)) := by
  have li : n+i < d.lastIndex := by rw [a.last]; omega
  have old : parent r (encode D).raw (n+i) = moved n r (parent r (encode A).raw i) := by
    rw [bms_parent_encode_mountain,bms_parent_encode_mountain];exact a.old r i hi
  rw [← a.shift]
  rcases Nat.eq_zero_or_pos k with eq|pk
  · subst k
    rw [copyColumn_zero,copyColumn_zero,parent_expand_prefix d m r li,parent_expand_prefix c m r hi]
    exact old
  by_cases low : r < c.maximalRow
  · by_cases root : i = c.parentColumn
    · subst i
      have last : parent r (encode D).raw d.lastIndex = moved n r (parent r (encode A).raw c.lastIndex) := by
        rw [bms_parent_encode_mountain,bms_parent_encode_mountain];exact a.low r low
      rw [← a.root,← Nat.add_zero d.parentColumn,← Nat.add_zero c.parentColumn,copyColumn_local,copyColumn_local,
        parent_copied_root_low_of_le d km pk (by rw [a.row]; exact low),parent_copied_root_low_of_le c km pk low,
        last,a.map]
    rw [parent_copyColumn_nonroot d km li (by rw [a.root]; omega),parent_copyColumn_nonroot c km hi root,old,a.map]
  · rw [parent_copyColumn_high d km li (by rw [a.row]; omega),parent_copyColumn_high c km hi (by omega),old,a.map]

theorem Aligned.edge (a : Aligned c d n) (hj : j < (expandY A m).values.length) (r : Nat) :
    P (expandY D m).values r (n+j) = moved n r (P (expandY A m).values r j) := by
  rw [expandY_length] at hj
  obtain ⟨k,i,hk,hi,rfl⟩ := index_repr c hj
  unfold P
  rw [← bms_parent_encode_mountain,← bms_parent_encode_mountain,encode_expandY,encode_expandY]
  exact a.copy hk hi r

theorem Aligned.expand (a : Aligned c d s.values.length) (hs : Base s) (pre : s.values <+: D.values) (m : Nat) :
    expandY D m = liftAt s hs (expandY A m) := by
  have put : Put s (L (expandY A m)) (liftAt s hs (expandY A m)) := rfl
  apply parents_ext ((a.length m).trans (lift_length put).symm)
  intro r j hj
  rw [a.length] at hj
  rcases lt_or_ge j s.values.length with lt|ge
  · have lj : j < d.lastIndex := by rw [a.last]; omega
    have ep : s.values <+: (liftAt s hs (expandY A m)).values := ⟨_,rfl⟩
    unfold P
    rw [← bms_parent_encode_mountain (expandY D m),encode_expandY,parent_expand_prefix d m r lj,
      bms_parent_encode_mountain,(pref_row pre r lt).2,(pref_row ep r lt).2]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ge
  have hi := Nat.lt_of_add_lt_add_left hj
  rw [a.edge hi,lift_parent hs put r hi]

end ZeroY.IBMS.Ascent
