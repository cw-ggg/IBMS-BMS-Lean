import R5IBStrictBarrier

/-! 原生补零矩阵序下，分别取各自整个标准域的严格初段。 -/
namespace ZeroY.IBMS.Strict
open YesMetaZFC.BMS
set_option autoImplicit false

/-- 非严格上界在标准域之外也有定义。 -/
def AtMost (x : ValidArray) : Prop := ¬ MatrixLt (encode upper).raw x.raw

theorem atMost_encode (s : Expr) : AtMost (encode s) ↔ Below s :=
  not_congr (encode_lt_iff _ _)

theorem AtMost.of_lt {x y : ValidArray} (h : AtMost x) (lt : MatrixLt y.raw x.raw) :
    AtMost y := fun b => h (b.trans lt)

theorem upper_atMost : AtMost (encode upper) := MatrixLt.irrefl _

theorem lower_matrix_lt : MatrixLt (encode lower).raw (encode upper).raw :=
  (encode_lt_iff _ _).mpr lower_lt

theorem lower_atMost : AtMost (encode lower) := upper_atMost.of_lt lower_matrix_lt

def cut (D : ValidArray → Prop) (x : ValidArray) : ValidArray → Prop :=
  fun y => D y ∧ MatrixLt y.raw x.raw

def onMatrices (P : ValidArray → Prop) (x y : Subtype P) : Prop := MatrixLt x.1.raw y.1.raw

private def toOrdinary {P : ValidArray → Prop} (inc : ∀ a, P a → Generated a)
    (a : Subtype P) : YGeneratedExpr := generatedDecode ⟨a.1, inc _ a.2⟩

private theorem toOrdinary_spec {P : ValidArray → Prop} (inc : ∀ a, P a → Generated a)
    (a : Subtype P) : encode (toOrdinary inc a).1 = a.1 :=
  congrArg Subtype.val (generatedOrderIso.right_inv ⟨a.1, inc _ a.2⟩)

private theorem ordinary_rel {P : ValidArray → Prop} (inc : ∀ a, P a → Generated a)
    (a b : Subtype P) : YGeneratedLt (toOrdinary inc a) (toOrdinary inc b) ↔ onMatrices P a b := by
  unfold YGeneratedLt onMatrices
  rw [← encode_lt_iff, toOrdinary_spec, toOrdinary_spec]

theorem ordinary_suborder {P : ValidArray → Prop} (inc : ∀ a, P a → Generated a) :
    IsWellOrder (Subtype P) (onMatrices P) where
  wf := Subrelation.wf (fun {a b} h => (ordinary_rel inc a b).mpr h)
    (InvImage.wf (toOrdinary inc) Normalization.generated_wellFounded)
  trichotomous a b hn hm := by
    rcases exprLt_trichotomy (toOrdinary inc a).1 (toOrdinary inc b).1 with e | l | g
    · apply Subtype.ext
      rw [← toOrdinary_spec inc a, ← toOrdinary_spec inc b, e]
    · exact False.elim (hn ((ordinary_rel inc a b).mp l))
    · exact False.elim (hm ((ordinary_rel inc b a).mp g))

theorem bCutWO (x : ValidArray) : IsWellOrder _ (onMatrices (cut Generated x)) :=
  ordinary_suborder (fun _ h => h.1)

/-- 位置就是严格初段的序型。只在已证该初段良序时定义。 -/
noncomputable def orderType (P : ValidArray → Prop) (wo : IsWellOrder _ (onMatrices P)) :
    Ordinal.{0} := @Ordinal.type _ (onMatrices P) wo

noncomputable def bRank (x : ValidArray) : Ordinal.{0} :=
  orderType (cut Generated x) (bCutWO x)

theorem orderType_congr {P Q : ValidArray → Prop} (wp : IsWellOrder _ (onMatrices P))
    (wq : IsWellOrder _ (onMatrices Q)) (e : P = Q) : orderType P wp = orderType Q wq := by
  subst Q; rfl

private theorem yWO : IsWellOrder _ YGeneratedLt where
  wf := Normalization.generated_wellFounded
  trichotomous a b hn hm := by
    rcases exprLt_trichotomy a.1 b.1 with e | l | g
    · exact Subtype.ext e
    · exact False.elim (hn l)
    · exact False.elim (hm g)

private noncomputable def ordinaryCutIso (s : YGeneratedExpr) :
    Subrel YGeneratedLt (fun t => YGeneratedLt t s) ≃r onMatrices (cut Generated (encode s.1)) := by
  let f : Subrel YGeneratedLt (fun t => YGeneratedLt t s) ↪r
      onMatrices (cut Generated (encode s.1)) := {
    toFun := fun t => ⟨encode t.1.1, generated_encode t.1.2, (encode_lt_iff _ _).mpr t.2⟩
    inj' := fun _ _ e => Subtype.ext (Subtype.ext (encode_injective (congrArg Subtype.val e)))
    map_rel_iff' := encode_lt_iff _ _ }
  refine RelIso.ofSurjective f ?_
  rintro ⟨x,hx,lt⟩
  obtain ⟨t,gt,rfl⟩ := bms_generated_y_preimage hx
  exact ⟨⟨⟨t,gt⟩, (encode_lt_iff _ _).mp lt⟩, rfl⟩

/-- 普通侧序型还等于上游定义的 0-Y 展开秩。 -/
theorem bRank_eq {s : Expr} (g : YGenerated s) : bRank (encode s) = Normalization.rank s := by
  letI := yWO
  letI := bCutWO (encode s)
  rw [← Normalization.generated_order_rank ⟨s,g⟩, IsWellFounded.rank_eq_typein]
  exact (Ordinal.type_eq.mpr ⟨ordinaryCutIso ⟨s,g⟩⟩).symm

end ZeroY.IBMS.Strict
