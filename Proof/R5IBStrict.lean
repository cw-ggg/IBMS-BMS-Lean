import R5IBStrictDirect
import R5IBStrictRank

/-! 第二问 n=2。两系统在闭初段内的标准性逐点等价，各自整个严格初段的序型相等。 -/
namespace ZeroY.IBMS.Strict
open YesMetaZFC.BMS
set_option autoImplicit false

/-- I 标准矩阵是 I 独立生成的串的深度编码。普通侧直接用 BM4 原生 `Generated`。 -/
def iDomain (a : ValidArray) : Prop := ∃ s, IGenerated s ∧ encode s = a

theorem matrix_domain {a : ValidArray} (le : AtMost a) : iDomain a ↔ Generated a := by
  constructor
  · rintro ⟨s, g, rfl⟩
    exact generated_encode ((same_domain ((atMost_encode s).mp le)).mp g)
  · intro g
    obtain ⟨s, gs, rfl⟩ := bms_generated_y_preimage g
    exact ⟨s, (same_domain ((atMost_encode s).mp le)).mpr gs, rfl⟩

theorem closed_domain_eq : (fun a => iDomain a ∧ AtMost a) =
    (fun a => Generated a ∧ AtMost a) := by
  funext a
  exact propext ⟨fun ⟨g, le⟩ => ⟨(matrix_domain le).mp g, le⟩,
    fun ⟨g, le⟩ => ⟨(matrix_domain le).mpr g, le⟩⟩

theorem closed_wellOrder : IsWellOrder _ (onMatrices (fun a => iDomain a ∧ AtMost a)) := by
  rw [closed_domain_eq]
  exact ordinary_suborder (fun _ h => h.1)

theorem strict_domain_eq {x : ValidArray} (le : AtMost x) : cut iDomain x = cut Generated x := by
  funext y
  exact propext ⟨fun ⟨g, lt⟩ => ⟨(matrix_domain (le.of_lt lt)).mp g, lt⟩,
    fun ⟨g, lt⟩ => ⟨(matrix_domain (le.of_lt lt)).mpr g, lt⟩⟩

theorem iCutWO {x : ValidArray} (le : AtMost x) : IsWellOrder _ (onMatrices (cut iDomain x)) := by
  rw [strict_domain_eq le]
  exact bCutWO x

noncomputable def iRank (x : ValidArray) (le : AtMost x) : Ordinal.{0} :=
  orderType (cut iDomain x) (iCutWO le)

theorem same_rank {x : ValidArray} (le : AtMost x) : iRank x le = bRank x :=
  orderType_congr _ _ (strict_domain_eq le)

theorem same_rank_normalization {s : Expr} (le : AtMost (encode s)) (g : YGenerated s) :
    iRank (encode s) le = Normalization.rank s := (same_rank le).trans (bRank_eq g)

theorem upper_common : iDomain (encode upper) ∧ Generated (encode upper) :=
  ⟨⟨upper, upper_direct, rfl⟩, generated_encode upper_generated⟩

/-- 按原题将首列写成 (0)。矩形数组把同一列写成 (0,0)。 -/
theorem endpoints_as_written :
    List.Forall₂ ColumnEq (encode lower).raw [[0],[1,1],[2,1],[1,1]] ∧
    List.Forall₂ ColumnEq (encode upper).raw [[0],[1,1],[2,2]] := by
  have hz : ColumnEq [0,0] [0] := by
    rintro (_ | _ | r) <;> rfl
  rw [lower_raw, upper_raw]
  exact ⟨.cons hz (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) .nil))),
    .cons hz (.cons (.refl _) (.cons (.refl _) .nil))⟩

theorem n2_counterexample :
    (encode lower).raw = [[0,0],[1,1],[2,1],[1,1]] ∧
    (encode upper).raw = [[0,0],[1,1],[2,2]] ∧
    iDomain (encode lower) ∧ Generated (encode lower) ∧
    iDomain (encode upper) ∧ Generated (encode upper) ∧
    MatrixLt (encode lower).raw (encode upper).raw ∧
    iRank (encode lower) lower_atMost = bRank (encode lower) :=
  ⟨lower_raw, upper_raw, ⟨lower, lower_direct, rfl⟩, generated_encode lower_generated,
    upper_common.1, upper_common.2, lower_matrix_lt, same_rank lower_atMost⟩

/-- n=2 的半开区间若要求每个共同标准点严格下降，则左端点已经矛盾。 -/
theorem n2_not_strict : ¬ ∀ x : ValidArray, iDomain x → Generated x →
    (x = encode lower ∨ MatrixLt (encode lower).raw x.raw) →
    ∀ h : MatrixLt x.raw (encode upper).raw, iRank x (upper_atMost.of_lt h) < bRank x := by
  intro h
  have bad := h (encode lower) ⟨lower, lower_direct, rfl⟩ (generated_encode lower_generated)
    (.inl rfl) lower_matrix_lt
  exact (ne_of_lt bad) (same_rank lower_atMost)

end ZeroY.IBMS.Strict
