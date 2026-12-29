import R5IBOrderIBMS
import R5IBCoreStable
import R5IBRank

/-! 对确定选择的 I 实例化生成域秩定理。 -/
namespace ZeroY.IBMS
set_option autoImplicit false

theorem step_lt {s t : Expr} (st : IStep s t) : ExprLt s t := by
  obtain ⟨⟨m, rfl⟩, ne⟩ := st
  apply I_lt
  apply Nat.pos_of_ne_zero
  intro e
  have hl := I_length t m
  rw [R5IBOrder.empty_expand e, e] at hl
  exact ne (Expr.ext ((List.length_eq_zero_iff.mp hl).trans (List.length_eq_zero_iff.mp e).symm))

theorem laws : RankBridge.Laws I where
  wf := step_wellFounded
  decrease := fun {_ _} st => step_lt st
  zero := fun s => (I_zero s).trans (expandY_zero s)
  siblings := RankBridge.siblings_of_mono I_prefix
  seed := I_seed_succ_one

theorem generated_iff (s : Expr) : IGenerated s ↔ RankBridge.Generated I s := by
  constructor
  · intro g
    induction g with
    | seed d => exact ⟨d, .refl⟩
    | expand _ m ih => exact ih.expand m
  · exact RankBridge.generated_of_path IGenerated.seed IGenerated.expand

scoped instance generatedWO : IsWellOrder IGeneratedExpr IGeneratedLt :=
  laws.wellOrder generated_iff

theorem generated_order_rank (s : IGeneratedExpr) :
    IsWellFounded.rank IGeneratedLt s = rank s.1 := laws.order_rank generated_iff s

theorem generated_lt_iff {s t : Expr} (gs : IGenerated s) (gt : IGenerated t) :
    ExprLt s t ↔ rank s < rank t :=
  laws.lt_iff_rank ((generated_iff s).mp gs) ((generated_iff t).mp gt)

scoped instance ordinaryWO : IsWellOrder YGeneratedExpr YGeneratedLt where
  wf := Normalization.generated_wellFounded
  trichotomous s t hn hm := by
    rcases exprLt_trichotomy s.1 t.1 with e | l | g
    · exact Subtype.ext e
    · exact False.elim (hn l)
    · exact False.elim (hm g)

theorem generated_typein (s : IGeneratedExpr) :
    Ordinal.typein IGeneratedLt s = rank s.1 := by
  rw [← generated_order_rank, IsWellFounded.rank_eq_typein]

theorem ordinary_typein (s : YGeneratedExpr) :
    Ordinal.typein YGeneratedLt s = Normalization.rank s.1 := by
  rw [← Normalization.generated_order_rank, IsWellFounded.rank_eq_typein]

theorem common_rank_le {s : Expr} (gi : IGenerated s) (gb : YGenerated s) :
    Ordinal.typein IGeneratedLt ⟨s,gi⟩ ≤ Ordinal.typein YGeneratedLt ⟨s,gb⟩ := by
  rw [generated_typein, ordinary_typein]
  exact rank_le _

end ZeroY.IBMS
