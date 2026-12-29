import R5IBRankBoundary
import R5IBOrder
import R5IBStrictNative

/-! 普通展开、原生标准域及其严格路径。 -/
namespace ZeroY.RankBridge
set_option autoImplicit false

theorem ordinary : Laws expandY where
  wf := Normalization.step_wellFounded
  decrease := by
    intro s t st
    have pos := R5IBOrder.step_pos st
    obtain ⟨⟨m,rfl⟩,_⟩ := st
    exact expandY_lt t m pos
  zero := expandY_zero
  siblings := siblings_of_mono IBMS.Strict.expandY_prefix
  seed := expandY_seed_succ_one

theorem ordinary_domain (s : Expr) : YGenerated s ↔ Generated expandY s := by
  refine ⟨fun g => ?_, generated_of_path YGenerated.seed YGenerated.expand⟩
  induction g with
  | seed d => exact ⟨d, .refl⟩
  | expand _ m ih => exact ih.expand m

theorem ordinary_order_rank (s : YGeneratedExpr) :
    @IsWellFounded.rank _ YGeneratedLt Normalization.generatedWF s = Normalization.rank s.1 :=
  ordinary.order_rank ordinary_domain s

theorem ordinary_lt_iff_path {s t : Expr} (gs : YGenerated s) (gt : YGenerated t) :
    ExprLt s t ↔ Relation.TransGen YStep s t :=
  ordinary.lt_iff_path ((ordinary_domain s).mp gs) ((ordinary_domain t).mp gt)

end ZeroY.RankBridge
