import ZeroYNormalization.Rank

/-! 普通侧的端点、展开路径和任意长度路径上的两行不变性。 -/

namespace ZeroY.IBMS.Strict
open Normalization
set_option autoImplicit false

def upper : Expr := ⟨[1,3,6], by simp [Legal]⟩
def lower : Expr := ⟨[1,3,5,3], by simp [Legal]⟩

theorem upper_raw : (encode upper).raw = [[0,0],[1,1],[2,2]] := by decide +kernel

theorem lower_raw : (encode lower).raw = [[0,0],[1,1],[2,1],[1,1]] := by decide +kernel

theorem lower_lt : ExprLt lower upper := .tail 1 (.tail 3 (.head (by decide)))

theorem seed3_two : expandY (Expr.seed 3) 2 = upper := by
  apply Expr.ext
  decide +kernel

/-- 两行父表用 1 起始的行号，原生山脉用 0 起始。 -/
def TwoRows (s : Expr) : Prop := ∃ P : BM.Table 2, Agrees s P

theorem upper_twoRows : TwoRows upper := by
  refine ⟨tab upper 2, agrees _ ?_⟩
  rw [height, upper_raw]
  decide

theorem TwoRows.expand {s : Expr} (hs : TwoRows s) (k : Nat) : TwoRows (expandY s k) := by
  obtain ⟨P, hP⟩ := hs
  exact ⟨P.expand k, expand_agrees hP k⟩

theorem TwoRows.site {s : Expr} (hs : TwoRows s) (h y : Nat)
    (e : expansionSite s.values = some (h,y)) : h ≤ 1 := by
  obtain ⟨P, hP⟩ := hs
  have p := expansionSite_parent e
  have b := expansionSite_root_lt e
  rw [← bms_parent_encode_mountain s] at p
  have c := hP.cell (s.values.length - 1) (by rw [encode_length]; omega) h
  by_contra! bad
  rw [P.above (by omega), p, pack] at c
  omega

theorem path_twoRows {s : Expr} (p : YExpansionPath upper s) : TwoRows s := by
  induction p with
  | refl => exact upper_twoRows
  | tail _ k ih => exact ih.expand k

private theorem sumRow_prefix (parent : ParentMap) {u v : Sequence} (p : u <+: v) :
    sumRow parent u <+: sumRow parent v := by
  obtain ⟨w, rfl⟩ := p
  induction w using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w a ih =>
    rw [← List.append_assoc, sumRow_append_singleton]
    exact ih.trans (List.prefix_append ..)

/-- 参数单调性只对普通展开使用，且只在种子上需要正参数相容。 -/
theorem expandY_prefix (s : Expr) {j k : Nat} (le : j ≤ k) :
    (expandY s j).values <+: (expandY s k).values := by
  simp only [expandY_values, expandYRaw]
  cases expansionSite s.values with
  | none => exact List.prefix_rfl
  | some site =>
    rcases site with ⟨h, y⟩
    change List.IsPrefix (List.foldr _ _ (List.range h)) (List.foldr _ _ (List.range h))
    generalize List.range h = rows
    induction rows with
    | nil =>
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
      simp only [List.foldr_nil, copyMountainRow, List.range_add (n := j),
        List.flatMap_append, ← List.append_assoc]
      exact List.prefix_append ..
    | cons r rows ih => exact sumRow_prefix _ ih

theorem expandY_front (s : Expr) (k : Nat) :
    s.values.take (s.values.length - 1) <+: (expandY s k).values := by
  have p := expandY_prefix s (Nat.zero_le k)
  rw [expandY_zero] at p
  exact p

end ZeroY.IBMS.Strict
