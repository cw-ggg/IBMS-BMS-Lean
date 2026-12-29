import R5IBOrderIBMS

/-! §16 的跳列包含。只限制实际列域上的函数值。 -/
namespace ZeroY.IBMS.Branch
open YesMetaZFC.BMS ZeroY.BMS
set_option autoImplicit false

structure Columns (n m : Nat) (e : Nat → Nat) : Prop where
  bound : ∀ {i}, i < n → e i < m
  mono : ∀ {i j}, i < j → j < n → e i < e j

structure Embeds (A D : Expr) (e : Nat → Nat) : Prop extends Columns A.values.length D.values.length e where
  edge : ∀ {r i j}, mountainParent A.values r i = some j →
    Forest.Ancestor (mountainParent D.values r) (e i) (e j)

def Incl (A D : Expr) : Prop := ∃ e, Embeds A D e

structure Graph (a b : ValidArray) (e : Nat → Nat) : Prop extends Columns a.raw.length b.raw.length e where
  edge : ∀ {r i j}, parent r a.raw i = some j → isAncestor b.raw r (e j) (e i) = true

variable {A D : Expr} {a b : ValidArray} {e : Nat → Nat}

theorem embeds_iff : Embeds A D e ↔ Graph (encode A) (encode D) e := by
  have edge (r : Nat) : ParentEdge r (encode D).raw =
      (fun a b => mountainParent D.values r a = some b) := by
    funext a b
    simp only [ParentEdge,bms_parent_encode_mountain]
  constructor
  · intro h
    refine ⟨by rw [encode_length,encode_length]; exact h.toColumns,?_⟩
    intro r i j hp
    rw [bms_parent_encode_mountain] at hp
    rw [isAncestor_iff_strictAncestor,StrictAncestor,edge]
    exact h.edge hp
  · intro h
    refine ⟨by rw [← encode_length A,← encode_length D]; exact h.toColumns,?_⟩
    intro r i j hp
    rw [← bms_parent_encode_mountain] at hp
    have anc := h.edge hp
    rw [isAncestor_iff_strictAncestor,StrictAncestor,edge] at anc
    exact anc

theorem of_same (h : R5IBOrder.Incl A D) : Embeds A D id :=
  ⟨⟨fun hi => h.1 ▸ hi, fun lt _ => lt⟩,fun hp => h.2 _ _ _ hp⟩

theorem Embeds.chain (h : Embeds A D e) {r i j : Nat}
    (path : Forest.Ancestor (mountainParent A.values r) i j) :
    Forest.Ancestor (mountainParent D.values r) (e i) (e j) := by
  induction path with
  | single hp => exact h.edge hp
  | tail _ hp ih => exact Forest.ancestor_trans ih (h.edge hp)

theorem Graph.take (h : Graph a b e) {m n : Nat} (le : ∀ i, i < m → i < a.raw.length → e i < n) :
    Graph (matrixPrefix a m) (matrixPrefix b n) e := by
  have bound {i} (hi : i < (a.raw.take m).length) : e i < (b.raw.take n).length := by
    rw [List.length_take] at hi ⊢
    exact lt_min (le i (lt_min_iff.mp hi).1 (lt_min_iff.mp hi).2) (h.bound (lt_min_iff.mp hi).2)
  constructor
  · simp only [matrixPrefix,length_trimZeroRows]
    exact ⟨bound,fun hij hj => h.mono hij (hj.trans_le (List.length_take_le' ..))⟩
  intro r i j hp
  simp only [matrixPrefix,bms_parent_trimZeroRows] at hp
  have hi := parent_some_target_valid hp
  rw [bms_parent_take hi r] at hp
  simp only [matrixPrefix,bms_isAncestor_trimZeroRows,bms_isAncestor_take (bound hi),h.edge hp]

/-- 每一块保留其块号，用原坐标映射确定对应相位。 -/
def copied (u : ExpansionContext a) (v : ExpansionContext b) (e : Nat → Nat) (j : Nat) : Nat :=
  if j < u.parentColumn then e j else
    let d := j - u.parentColumn
    copyColumn v (d / u.blockLength) (e (u.parentColumn + d % u.blockLength))

variable {u : ExpansionContext a} {v : ExpansionContext b}

theorem Graph.copied_at (h : Graph a b e) (root : e u.parentColumn = v.parentColumn)
    (k : Nat) {i : Nat} (hi : i < u.lastIndex) :
    copied u v e (copyColumn u k i) = copyColumn v k (e i) := by
  by_cases good : i < u.parentColumn
  · have lt := h.mono good (u.parentColumn_lt_lastIndex.trans (by rw [u.array_length]; omega))
    rw [root] at lt
    rw [copyColumn_good u k good,copyColumn_good v k lt,copied,if_pos good]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt good)
  have ht : t < u.blockLength := by unfold ExpansionContext.blockLength; omega
  rw [copyColumn_local,copied,ExpansionContext.copyPosition,ExpansionContext.copyStart,if_neg (by omega)]
  simp only [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_comm (k * u.blockLength) t,
    Nat.add_mul_div_right _ _ u.blockLength_pos,Nat.div_eq_of_lt ht,Nat.zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ht]

theorem Graph.copied_old (h : Graph a b e) (root : e u.parentColumn = v.parentColumn)
    {i : Nat} (hi : i < u.lastIndex) : copied u v e i = e i := by
  simpa only [copyColumn_zero] using h.copied_at root 0 hi

theorem Graph.left (h : Graph a b e) (last : e u.lastIndex = v.lastIndex)
    {i : Nat} (hi : i < u.lastIndex) : e i < v.lastIndex := by
  rw [← last]; exact h.mono hi (by rw [u.array_length]; omega)

theorem block_lt (u : ExpansionContext a) {k l i j : Nat} (lt : k < l)
    (hi : i < u.blockLength) : u.copyPosition k i < u.copyPosition l j := by
  have le := Nat.mul_le_mul_right u.blockLength lt
  rw [Nat.succ_mul] at le
  unfold ExpansionContext.copyPosition ExpansionContext.copyStart
  omega

theorem Graph.copied_pos (h : Graph a b e) (root : e u.parentColumn = v.parentColumn)
    (last : e u.lastIndex = v.lastIndex) (k : Nat) {i : Nat} (hi : i < u.blockLength) :
    ∃ t, t < v.blockLength ∧ e (u.parentColumn+i) = v.parentColumn+t ∧
      copied u v e (u.copyPosition k i) = v.copyPosition k t := by
  have hi' : u.parentColumn+i < u.lastIndex := by unfold ExpansionContext.blockLength at hi; omega
  have hv := h.left last hi'
  have lo : v.parentColumn ≤ e (u.parentColumn+i) := by
    rw [← root]
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · exact le_rfl
    · exact (h.mono (by omega) (hi'.trans (by rw [u.array_length]; omega))).le
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le lo
  refine ⟨t,by unfold ExpansionContext.blockLength; omega,ht,?_⟩
  rw [← copyColumn_local,h.copied_at root k hi',ht,copyColumn_local]

theorem Graph.copied_columns (h : Graph a b e) (root : e u.parentColumn = v.parentColumn)
    (last : e u.lastIndex = v.lastIndex) (m : Nat) :
    Columns (a.expand m).raw.length (b.expand m).raw.length (copied u v e) := by
  have good {i : Nat} (hi : i < u.parentColumn) : copied u v e i < v.parentColumn := by
    rw [h.copied_old root (hi.trans u.parentColumn_lt_lastIndex),← root]
    exact h.mono hi (u.parentColumn_lt_lastIndex.trans (by rw [u.array_length]; omega))
  constructor
  · intro i hi
    rcases lt_or_ge i u.parentColumn with lt|le
    · rw [v.length_expand]; exact (good lt).trans_le (Nat.le_add_right ..)
    obtain ⟨k,t,km,ht,rfl⟩ := u.exists_copyPosition_of_not_good hi le
    obtain ⟨_,hv,_,eq⟩ := h.copied_pos root last k ht
    rw [eq]; exact v.copyPosition_lt_length km hv
  intro i j ij hj
  rcases lt_or_ge j u.parentColumn with lt|le
  · have jl := lt.trans u.parentColumn_lt_lastIndex
    rw [h.copied_old root (ij.trans jl),h.copied_old root jl]
    exact h.mono ij (jl.trans (by rw [u.array_length]; omega))
  obtain ⟨l,t,_,ht,rfl⟩ := u.exists_copyPosition_of_not_good hj le
  obtain ⟨t',_,et,eqt⟩ := h.copied_pos root last l ht
  rw [eqt]
  rcases lt_or_ge i u.parentColumn with lt|ge
  · have := good lt; unfold ExpansionContext.copyPosition ExpansionContext.copyStart; omega
  obtain ⟨k,s,_,hs,rfl⟩ := u.exists_copyPosition_of_not_good (ij.trans hj) ge
  obtain ⟨s',hs',es,eqs⟩ := h.copied_pos root last k hs
  rw [eqs]
  rcases lt_trichotomy k l with lt|rfl|gt
  · exact block_lt v lt hs'
  · have st : u.parentColumn+s < u.parentColumn+t := by unfold ExpansionContext.copyPosition at ij; omega
    have est := h.mono st (by rw [u.array_length]; unfold ExpansionContext.blockLength at ht; omega)
    unfold ExpansionContext.copyPosition
    omega
  · exact False.elim (not_lt_of_ge ij.le (block_lt u gt ht))

end ZeroY.IBMS.Branch
