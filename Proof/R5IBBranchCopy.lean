import R5IBBranchMap

/-! 保留末列像时的同参数复制和错位调整。 -/
namespace ZeroY.IBMS.Branch
open YesMetaZFC.BMS ZeroY.BMS R5IBOrder
set_option autoImplicit false
variable {a b : ValidArray} {e : Nat → Nat}

theorem Graph.aligned (h : Graph a b e) (u : ExpansionContext a) (v : ExpansionContext b)
    (last : e u.lastIndex = v.lastIndex) (row : u.maximalRow = v.maximalRow)
    (root : e u.parentColumn = v.parentColumn) (m : Nat) :
    Graph (a.expand m) (b.expand m) (copied u v e) := by
  refine ⟨h.copied_columns root last m,?_⟩
  intro r j p edge
  by_cases hj : j < u.lastIndex
  · rw [parent_expand_prefix u m r hj] at edge
    rw [h.copied_old root hj,h.copied_old root ((parent_some_lt edge).trans hj),
      isAncestor_expand_prefix v m r _ (h.left last hj)]
    exact h.edge edge
  obtain ⟨k,i,km,hi,rfl⟩ := u.exists_copyPosition_of_not_good (parent_some_target_valid edge)
    (u.parentColumn_lt_lastIndex.le.trans (Nat.le_of_not_gt hj))
  have pos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he,u.copyPosition_zero] at hj
    unfold ExpansionContext.blockLength at hi
    omega
  have hi' : u.parentColumn+i < u.lastIndex := by unfold ExpansionContext.blockLength at hi; omega
  rw [← copyColumn_local] at edge ⊢
  rw [h.copied_at root k hi']
  by_cases special : i = 0 ∧ r < u.maximalRow
  · obtain ⟨rfl,lo⟩ := special
    rw [copyColumn_local,parent_copied_root_low_of_le u km pos lo] at edge
    obtain ⟨q,eq,rfl⟩ := Option.map_eq_some_iff.mp edge
    have bound := ancestor_le_parent eq (isAncestor_of_lt_row lo (direct_parent_isAncestor u.parent_eq))
    have bound' : v.parentColumn ≤ e q := by
      rw [← root]
      rcases bound.eq_or_lt with rfl|lt
      · exact le_rfl
      · exact (h.mono lt ((parent_some_lt eq).trans (by rw [u.array_length]; omega))).le
    rw [h.copied_at root _ (parent_some_lt eq),Nat.add_zero,root,← Nat.add_zero v.parentColumn,
      copyColumn_local]
    exact low_bridge v km pos (row ▸ lo) bound' (last ▸ h.edge eq)
  have mapEdge : parent r (a.expand m).raw (copyColumn u k (u.parentColumn+i)) =
      (parent r a.raw (u.parentColumn+i)).map (copyColumn u k) := by
    by_cases hi0 : i = 0
    · exact parent_copyColumn_high u km hi' (by omega)
    · exact parent_copyColumn_nonroot u km hi' (by omega) r
  rw [mapEdge] at edge
  obtain ⟨q,eq,rfl⟩ := Option.map_eq_some_iff.mp edge
  have hq := (parent_some_lt eq).trans hi'
  rw [h.copied_at root k hq,isAncestor_copyColumn v km (h.left last hq) (h.left last hi') r]
  exact h.edge eq

theorem Graph.context (h : Graph a b e) (u : ExpansionContext a)
    (len : b.raw.length = e u.lastIndex + 1) :
    ∃ v : ExpansionContext b, e u.lastIndex = v.lastIndex ∧ u.maximalRow ≤ v.maximalRow := by
  have anc := h.edge u.parent_eq
  cases eq : parent u.maximalRow b.raw (e u.lastIndex) with
  | none => rw [isAncestor_eq_false_of_parent_none eq] at anc; contradiction
  | some p =>
    obtain ⟨t,ht,rt⟩ := maximal_exists len eq
    obtain ⟨v⟩ := exists_expansionContext_of_maximalParentRow_eq_some ht
    rw [v.maximal_row_eq] at ht
    exact ⟨v,Nat.succ.inj (len.symm.trans v.array_length),Option.some.inj ht ▸ rt⟩

theorem Graph.adjust (h : Graph a b e) (u : ExpansionContext a) (v : ExpansionContext b)
    (last : e u.lastIndex = v.lastIndex) (le : u.maximalRow ≤ v.maximalRow)
    (diff : ¬ (u.maximalRow = v.maximalRow ∧ e u.parentColumn = v.parentColumn)) :
    Graph a (matrixPrefix (b.expand 1) b.raw.length) e ∧
    (matrixPrefix (b.expand 1) b.raw.length).raw.length = b.raw.length := by
  have wide := v.copyPosition_lt_length (Nat.le_refl 1) v.blockLength_pos
  rw [first_copy_pos v] at wide
  have width : ((b.expand 1).raw.take b.raw.length).length = b.raw.length := by
    rw [List.length_take,Nat.min_eq_left (by rw [v.array_length]; exact wide)]
  have eq : (matrixPrefix (b.expand 1) b.raw.length).raw.length = b.raw.length := by
    simp only [matrixPrefix,length_trimZeroRows,width]
  refine ⟨⟨by rw [eq]; exact h.toColumns,?_⟩,eq⟩
  intro r j p edge
  have hj := parent_some_target_valid edge
  have bound : e j < ((b.expand 1).raw.take b.raw.length).length := by rw [width]; exact h.bound hj
  simp only [matrixPrefix,bms_isAncestor_trimZeroRows,bms_isAncestor_take bound]
  rw [u.array_length] at hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl'|earlier
  · subst j
    have hr := maximal_bound u edge
    have anc := h.edge edge
    rw [last] at anc ⊢
    by_cases lo : r < v.maximalRow
    · rw [first_ancestor_low v lo]; exact anc
    have he : r = u.maximalRow := by omega
    have he' : u.maximalRow = v.maximalRow := by omega
    subst r
    have ep := Option.some.inj (edge.symm.trans u.parent_eq)
    rw [he'] at anc ⊢
    rw [first_ancestor_high v (Nat.le_refl _)]
    exact ((isAncestor_iff_of_parent_some v.parent_eq).mp anc).resolve_left
      (fun eq => diff ⟨he',(congrArg e ep.symm).trans eq⟩)
  · rw [isAncestor_expand_prefix v 1 r _ (h.left last earlier)]
    exact h.edge edge

end ZeroY.IBMS.Branch
