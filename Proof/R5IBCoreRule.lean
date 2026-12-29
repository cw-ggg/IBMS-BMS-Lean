import R5IBCoreBase
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort

/-! 不限资源的来源检查和当前参数的合格集。 -/
namespace ZeroY.IBMS
set_option autoImplicit false

theorem exprLt_iff_values_lt (s t : Expr) : ExprLt s t ↔ s.values < t.values := by
  change SeqLt s.values t.values ↔ List.Lex (· < ·) s.values t.values
  generalize s.values = a, t.values = b
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | head h => exact .rel h
    | tail _ _ ih => exact .cons ih
  · intro h
    induction h with
    | nil => exact .nil _ _
    | rel h => exact .head h
    | cons _ ih => exact .tail _ ih

/-- 辅助操作，取到下标 k 为止并将该项加一。实际调用时 0 < k < 串长。 -/
def raiseAt (s : Expr) (k : Nat) : Expr :=
  if hk : 0 < k ∧ k < s.values.length then
    ⟨s.values.take k ++ [s.values[k]?.getD 0 + 1], by
      have ht := legal_take s.legal k
      have hn : s.values.take k ≠ [] := List.length_pos_iff.mp (by
        rw [List.length_take]; omega)
      refine ⟨?_, Or.inr ?_⟩
      · intro n h
        rcases List.mem_append.mp h with h | h
        · exact ht.1 n h
        · rw [List.mem_singleton.mp h]; omega
      · rw [List.head?_append_of_ne_nil _ hn]
        exact ht.2.resolve_left hn⟩
  else s

def source (s : Expr) (F : Freeze) (y : Nat) : Expr :=
  let x := s.values.length - 1
  raiseAt (frozen s F 3) (x + (x - y))

theorem source_values {s : Expr} {h y : Nat} (hs : expansionSite s.values = some (h,y))
    (F : Freeze) : let x := s.values.length - 1
                  let k := x + (x - y)
                  let c := (frozen s F 3).values
                  (source s F y).values = c.take k ++ [c[k]?.getD 0 + 1] := by
  have hy := expansionSite_root_lt hs
  unfold source raiseAt
  dsimp only
  rw [dif_pos (by rw [frozen_values hs (by decide : 0 < 3), frozenRow_length hs]; omega)]

theorem source_length {s : Expr} {h y : Nat} (hs : expansionSite s.values = some (h,y))
    (F : Freeze) : let x := s.values.length - 1
                  (source s F y).values.length = x + (x - y) + 1 := by
  have hy := expansionSite_root_lt hs
  rw [source_values hs]
  simp only [List.length_append, List.length_take, List.length_singleton,
    frozen_values hs (by decide : 0 < 3), frozenRow_length hs]
  omega

/-- 两次构造的值逐行相等，只比较顶行以下的父。 -/
def VerifySource (s : Expr) (F : Freeze) (h y : Nat) : Prop :=
  let x := s.values.length - 1
  let t := source s F y
  expansionSite t.values = some (h,x) ∧ t.values.length - 1 - x = x - y ∧
  (∀ r, r ≤ h → frozenRow s F h y 3 r = frozenRow t ∅ h x 2 r) ∧
  (∀ r, r < h → ∀ j, j < (frozen s F 3).values.length →
    frozenParent s F y r j = frozenParent t ∅ x r j)

/-- 从当前串出发，取不低于目标的最小普通展开参数。 -/
def GreedyStep (target child current : Expr) : Prop :=
  ExprLt target current ∧ ∃ n, expandY current n = child ∧ ¬ ExprLt child target ∧
    ∀ k, k < n → ExprLt (expandY current k) target

def OrdinarySourcePath (s target : Expr) : Prop :=
  Relation.TransGen (GreedyStep target) target s

theorem expandY_step {s : Expr} (hs : 0 < s.values.length) (m : Nat) :
    YStep (expandY s m) s := by
  refine ⟨⟨m,rfl⟩, ?_⟩
  intro he
  have h := expandY_lt s m hs
  rw [he] at h
  exact exprLt_irrefl _ h

theorem greedyStep_sub (target : Expr) : GreedyStep target ≤ YStep := by
  rintro child current ⟨hlt, n, rfl, _⟩
  apply expandY_step
  apply List.length_pos_iff.mpr
  intro he
  unfold ExprLt at hlt
  rw [he] at hlt
  generalize target.values = v at hlt
  cases hlt

theorem greedyStep_wf (target : Expr) : WellFounded (GreedyStep target) :=
  Subrelation.wf (fun {_ _} h => greedyStep_sub target _ _ h) Normalization.step_wellFounded

theorem OrdinarySourcePath.strict {s t : Expr} (h : OrdinarySourcePath s t) :
    Relation.TransGen YStep t s := Relation.TransGen.mono (greedyStep_sub t) t s h

/-- 空方案总通过。非空方案无条件先检查来源，再检查当前参数的两种证书。 -/
def Accepted (s : Expr) (m : Nat) (F : Freeze) : Prop :=
  F = ∅ ∨ (0 < m ∧ (∀ e ∈ F, Candidate s e.1 e.2) ∧
    ∃ h y, expansionSite s.values = some (h,y) ∧ VerifySource s F h y ∧
      (Subgraph (frozen s F m) (expandY s m) ∨
        (OrdinarySourcePath s (source s F y) ∧
          expandY (source s F y) (m-1) = frozen s F m)))

noncomputable def candidates (s : Expr) : Freeze := by
  classical
  exact ((Finset.range (maxValue s.values)) ×ˢ (Finset.range s.values.length)).filter
    (fun e => Candidate s e.1 e.2)

theorem mem_candidates {s : Expr} {e : Nat × Nat} : e ∈ candidates s ↔ Candidate s e.1 e.2 := by
  classical
  rw [candidates, Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨h,y,hs,_,hr,_,hj,_⟩
  have hh : h < maxValue s.values := by
    by_contra! hn
    have hp := expansionSite_parent hs
    rw [mountainParent_none_of_maxValue_le s.legal hn] at hp
    contradiction
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hr.trans hh), Finset.mem_range.mpr (by omega)⟩

noncomputable def trials (s : Expr) (m : Nat) : Finset Freeze := by
  classical
  exact (candidates s).powerset.filter (Accepted s m)

theorem mem_trials {s : Expr} {m : Nat} {F : Freeze} : F ∈ trials s m ↔ Accepted s m F := by
  classical
  rw [trials, Finset.mem_filter, Finset.mem_powerset]
  refine and_iff_right_of_imp ?_
  rintro (rfl | ⟨_,ha,_⟩)
  · exact Finset.empty_subset _
  · exact fun e he => mem_candidates.mpr (ha e he)

end ZeroY.IBMS
