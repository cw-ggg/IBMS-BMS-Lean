import ZeroY.Structural.ExpansionParents
import ZeroY.Dynamics.Prefix

/-! 父图包含与对齐后的普通复制。两个图可以有完全不同的列深。 -/
namespace R5IBOrder

open ZeroY YesMetaZFC.BMS ZeroY.BMS
set_option autoImplicit false

def Incl (A B : Expr) : Prop :=
  A.values.length = B.values.length ∧
    ∀ r j p : Nat, mountainParent A.values r j = some p →
      Forest.Ancestor (mountainParent B.values r) j p

theorem Incl.refl (A : Expr) : Incl A A :=
  ⟨rfl, fun _ _ _ e => .single e⟩

theorem Incl.chain {A B : Expr} (h : Incl A B) {r j p : Nat}
    (a : Forest.Ancestor (mountainParent A.values r) j p) :
    Forest.Ancestor (mountainParent B.values r) j p := by
  induction a with
  | single e => exact h.2 r _ _ e
  | tail _ e ih => exact Forest.ancestor_trans ih (h.2 r _ _ e)

theorem Incl.trans {A B C : Expr} (h : Incl A B) (g : Incl B C) : Incl A C :=
  ⟨h.1.trans g.1, fun r j p e => g.chain (h.2 r j p e)⟩

def GraphIncl (a b : ValidArray) : Prop :=
  a.raw.length = b.raw.length ∧ ∀ r j p : Nat,
    parent r a.raw j = some p → isAncestor b.raw r p j = true

theorem incl_iff (A B : Expr) : Incl A B ↔ GraphIncl (encode A) (encode B) := by
  have edge (r : Nat) : ParentEdge r (encode B).raw =
      (fun a b => mountainParent B.values r a = some b) := by
    funext a b
    simp only [ParentEdge, bms_parent_encode_mountain]
  simp only [Incl, GraphIncl, encode_length, isAncestor_iff_strictAncestor,
    StrictAncestor, edge, Forest.Ancestor, bms_parent_encode_mountain]

variable {a b : ValidArray}

theorem GraphIncl.take (h : GraphIncl a b) (n : Nat) :
    GraphIncl (matrixPrefix a n) (matrixPrefix b n) := by
  constructor
  · simp only [matrixPrefix, length_trimZeroRows, List.length_take, h.1]
  intro r j p e
  simp only [matrixPrefix, bms_parent_trimZeroRows] at e
  have hj := parent_some_target_valid e
  rw [bms_parent_take hj r] at e
  have hj' : j < (b.raw.take n).length := by simpa only [List.length_take, h.1] using hj
  simp only [matrixPrefix, bms_isAncestor_trimZeroRows, bms_isAncestor_take hj', h.2 r j p e]

/-- 低行新块首的祖先包括末列在上一块内的祖先像。 -/
theorem low_bridge (c : ExpansionContext b) {m k r p : Nat} (km : k ≤ m) (pos : 0 < k)
    (lo : r < c.maximalRow) (hp : c.parentColumn ≤ p)
    (anc : isAncestor b.raw r p c.lastIndex = true) :
    isAncestor (b.expand m).raw r (copyColumn c (k - 1) p) (c.copyPosition k 0) = true := by
  have pl := isAncestor_lt anc
  have hl : p - c.parentColumn < c.blockLength := by unfold ExpansionContext.blockLength; omega
  rw [copyColumn_bad c _ hp, ← isAncestor_expand_indices c km
    (c.copyPosition_lt_length (Nat.le_refl k) c.blockLength_pos) r,
    ← (c.lemma25_all k r).previous_to_next pos lo hl, Nat.add_sub_of_le hp]
  exact anc

/-- 两边最高行、坏根对齐时，任意参数同时展开仍保持包含。 -/
theorem GraphIncl.aligned (h : GraphIncl a b) (u : ExpansionContext a)
    (v : ExpansionContext b) (row : u.maximalRow = v.maximalRow)
    (root : u.parentColumn = v.parentColumn) (m : Nat) :
    GraphIncl (a.expand m) (b.expand m) := by
  have last : u.lastIndex = v.lastIndex := Nat.succ.inj (u.array_length.symm.trans
    (h.1.trans v.array_length))
  have len : u.blockLength = v.blockLength := by simp only [ExpansionContext.blockLength, last, root]
  have copy (k : Nat) : copyColumn u k = copyColumn v k := by
    funext j
    simp only [copyColumn, root, len]
  constructor
  · rw [u.length_expand, v.length_expand, root, len]
  intro r j p e
  by_cases hj : j < u.lastIndex
  · rw [parent_expand_prefix u m r hj] at e
    rw [isAncestor_expand_prefix v m r p (last ▸ hj)]
    exact h.2 r j p e
  obtain ⟨k, i, km, hi, rfl⟩ := u.exists_copyPosition_of_not_good
    (parent_some_target_valid e) (Nat.le_trans (Nat.le_of_lt u.parentColumn_lt_lastIndex) (Nat.le_of_not_gt hj))
  have pos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, u.copyPosition_zero] at hj
    unfold ExpansionContext.blockLength at hi
    omega
  have hi' : u.parentColumn + i < u.lastIndex := by unfold ExpansionContext.blockLength at hi; omega
  rw [← copyColumn_local] at e ⊢
  by_cases special : i = 0 ∧ r < u.maximalRow
  · obtain ⟨rfl, lo⟩ := special
    rw [copyColumn_local, parent_copied_root_low_of_le u km pos lo] at e
    obtain ⟨q, eq, rfl⟩ := Option.map_eq_some_iff.mp e
    have bound := ancestor_le_parent eq (isAncestor_of_lt_row lo (direct_parent_isAncestor u.parent_eq))
    rw [copy k, root, copyColumn_local, copy (k - 1)]
    exact low_bridge v km pos (row ▸ lo) (root ▸ bound) (last ▸ h.2 r _ q eq)
  have mapEdge : parent r (a.expand m).raw (copyColumn u k (u.parentColumn + i)) =
      (parent r a.raw (u.parentColumn + i)).map (copyColumn u k) := by
    by_cases hi0 : i = 0
    · exact parent_copyColumn_high u km hi' (by omega)
    · exact parent_copyColumn_nonroot u km hi' (by omega) r
  rw [mapEdge] at e
  obtain ⟨q, eq, rfl⟩ := Option.map_eq_some_iff.mp e
  have hq := Nat.lt_trans (parent_some_lt eq) hi'
  rw [copy k, isAncestor_copyColumn v km (last ▸ hq) (last ▸ hi') r]
  exact h.2 r _ _ eq

end R5IBOrder
