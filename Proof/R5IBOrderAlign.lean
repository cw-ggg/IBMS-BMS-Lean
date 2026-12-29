import R5IBOrderCopy

/-! 用一次普通复制的首个新列替代末列，错位时所有必需的祖先都保留。 -/
namespace R5IBOrder
open ZeroY YesMetaZFC.BMS ZeroY.BMS
set_option autoImplicit false
variable {a b : ValidArray}

theorem maximal_exists {x r p : Nat} (w : a.raw.length = x + 1)
    (e : parent r a.raw x = some p) : ∃ t, maximalParentRow a.raw = some t ∧ r ≤ t := by
  have hgt := parent_some_row_lt_column_height e
  have hsome : (parent r a.raw x).isSome = true := by rw [e]; rfl
  cases h : maximalParentRow a.raw with
  | none =>
    simp only [maximalParentRow, w] at h
    have := greatestBelow?_eq_none_iff.mp h r hgt
    rw [hsome] at this
    contradiction
  | some t =>
    refine ⟨t, rfl, ?_⟩
    simp only [maximalParentRow, w] at h
    exact greatestBelow?_some_isGreatest h r hgt hsome

theorem maximal_bound (u : ExpansionContext a) {r p : Nat}
    (e : parent r a.raw u.lastIndex = some p) : r ≤ u.maximalRow := by
  obtain ⟨t, ht, rt⟩ := maximal_exists u.array_length e
  rw [u.maximal_row_eq] at ht
  exact Option.some.inj ht ▸ rt

theorem GraphIncl.context (h : GraphIncl a b) (u : ExpansionContext a) :
    ∃ v : ExpansionContext b, u.maximalRow ≤ v.maximalRow := by
  have anc := h.2 _ _ _ u.parent_eq
  cases e : parent u.maximalRow b.raw u.lastIndex with
  | none => rw [isAncestor_eq_false_of_parent_none e] at anc; contradiction
  | some p =>
    obtain ⟨t, ht, rt⟩ := maximal_exists (h.1.symm.trans u.array_length) e
    obtain ⟨v⟩ := exists_expansionContext_of_maximalParentRow_eq_some ht
    rw [v.maximal_row_eq] at ht
    exact ⟨v, Option.some.inj ht ▸ rt⟩

theorem first_copy_pos (v : ExpansionContext b) : v.copyPosition 1 0 = v.lastIndex := by
  have := v.parentColumn_lt_lastIndex
  simp only [ExpansionContext.copyPosition, ExpansionContext.copyStart,
    ExpansionContext.blockLength, Nat.one_mul]
  omega

theorem first_ancestor_low (v : ExpansionContext b) {r p : Nat} (lo : r < v.maximalRow) :
    isAncestor (b.expand 1).raw r p v.lastIndex = isAncestor b.raw r p v.lastIndex := by
  apply isAncestor_congr_below
  intro j hj
  rcases Nat.eq_or_lt_of_le hj with e | e
  · subst j
    have h := parent_copied_root_low v 0 lo
    rw [first_copy_pos v, show copyColumn v 0 = id from funext (copyColumn_zero v)] at h
    simpa only [Option.map_id, id_eq, Nat.zero_add] using h
  · exact parent_expand_prefix v 1 r e

theorem first_ancestor_high (v : ExpansionContext b) {r p : Nat} (hi : v.maximalRow ≤ r) :
    isAncestor (b.expand 1).raw r p v.lastIndex = isAncestor b.raw r p v.parentColumn := by
  have e := parent_copied_root_high v 1 hi
  rw [first_copy_pos v, ← parent_expand_prefix v 1 r v.parentColumn_lt_lastIndex] at e
  rw [isAncestor_congr_of_parent_eq e, isAncestor_expand_prefix v 1 r p v.parentColumn_lt_lastIndex]

theorem GraphIncl.adjust (h : GraphIncl a b) (u : ExpansionContext a)
    (v : ExpansionContext b) (le : u.maximalRow ≤ v.maximalRow)
    (diff : ¬ (u.maximalRow = v.maximalRow ∧ u.parentColumn = v.parentColumn)) :
    GraphIncl a (matrixPrefix (b.expand 1) b.raw.length) := by
  have last : u.lastIndex = v.lastIndex := Nat.succ.inj (u.array_length.symm.trans
    (h.1.trans v.array_length))
  have wide := v.copyPosition_lt_length (Nat.le_refl 1) v.blockLength_pos
  rw [first_copy_pos v] at wide
  have width : ((b.expand 1).raw.take b.raw.length).length = b.raw.length := by
    rw [List.length_take, Nat.min_eq_left (by rw [v.array_length]; exact wide)]
  constructor
  · simp only [matrixPrefix, length_trimZeroRows, width, h.1]
  intro r j p e
  have hj := parent_some_target_valid e
  have bound : j < ((b.expand 1).raw.take b.raw.length).length := by rw [width, ← h.1]; exact hj
  simp only [matrixPrefix, bms_isAncestor_trimZeroRows, bms_isAncestor_take bound]
  rw [u.array_length] at hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl' | earlier
  · subst j
    have hr := maximal_bound u e
    have anc := h.2 _ _ _ e
    rw [last] at anc ⊢
    by_cases lo : r < v.maximalRow
    · rw [first_ancestor_low v lo]; exact anc
    have he : r = u.maximalRow := by omega
    have he' : u.maximalRow = v.maximalRow := by omega
    subst r
    have ep := Option.some.inj (e.symm.trans u.parent_eq)
    rw [he'] at anc ⊢
    rw [first_ancestor_high v (Nat.le_refl _)]
    exact ((isAncestor_iff_of_parent_some v.parent_eq).mp anc).resolve_left
      (fun eq => diff ⟨he', ep.symm.trans eq⟩)
  · rw [isAncestor_expand_prefix v 1 r p (last ▸ earlier)]
    exact h.2 _ _ _ e

end R5IBOrder
