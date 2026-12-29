import R5IBCore
import R5IBOrderRank

/-! direct-i-mode 的全合法串结论。 -/
namespace ZeroY.IBMS
open scoped ZeroY.Normalization
set_option autoImplicit false

theorem certified : R5IBOrder.Certified I := I_certificate

theorem simulate_I {s t u : Expr} (g : Subgraph s t) (st : IStep u s) :
    ∃ d, Relation.TransGen YStep d t ∧ Subgraph u d :=
  certified.cover g st

theorem step_wellFounded : WellFounded IStep := certified.wf

scoped instance stepWF : IsWellFounded Expr IStep := ⟨step_wellFounded⟩

noncomputable def rank : Expr → Ordinal.{0} := IsWellFounded.rank IStep

theorem rank_eq (s : Expr) : rank s = ⨆ t : {t // IStep t s}, Order.succ (rank t.val) :=
  IsWellFounded.rank_eq IStep s

theorem rank_lt_step {s t : Expr} (st : IStep t s) : rank t < rank s :=
  IsWellFounded.rank_lt_of_rel st

theorem rank_le_of_subgraph {s t : Expr} (h : Subgraph s t) : rank s ≤ Normalization.rank t :=
  certified.rank_le h

theorem rank_le (s : Expr) : rank s ≤ Normalization.rank s :=
  rank_le_of_subgraph (.refl s)

theorem rank_le_generated_order (s : YGeneratedExpr) :
    rank s.1 ≤ IsWellFounded.rank YGeneratedLt s := by
  rw [Normalization.generated_order_rank]
  exact rank_le _

end ZeroY.IBMS
