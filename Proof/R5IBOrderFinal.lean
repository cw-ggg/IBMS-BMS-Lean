import R5IBOrderGenerated

/-! 第一问，两个独立标准矩阵域中严格初段序型的比较。 -/
namespace ZeroY.IBMS
open YesMetaZFC.BMS
set_option autoImplicit false

def iDomain (x : ValidArray) : Prop := ∃ s, IGenerated s ∧ encode s = x

def matrixCut (G : ValidArray → Prop) (x : ValidArray) : ValidArray → Prop :=
  fun y => G y ∧ MatrixLt y.raw x.raw

def matrixOrder (P : ValidArray → Prop) (x y : Subtype P) : Prop := MatrixLt x.1.raw y.1.raw

def Encodes (D : Expr → Prop) (G : ValidArray → Prop) : Prop :=
  ∀ x, G x ↔ ∃ s, D s ∧ encode s = x

theorem iEncodes : Encodes IGenerated iDomain := fun _ => Iff.rfl

theorem bEncodes : Encodes YGenerated Generated := by
  intro x
  refine ⟨bms_generated_y_preimage, ?_⟩
  rintro ⟨s, gs, rfl⟩
  exact generated_encode gs

variable {D : Expr → Prop} {G : ValidArray → Prop}

theorem Encodes.decode (e : Encodes D G) {x : ValidArray} (gx : G x) :
    D (ZeroY.decode x) ∧ encode (ZeroY.decode x) = x := by
  obtain ⟨s, gs, rfl⟩ := (e _).mp gx
  rw [decode_encode]
  exact ⟨gs, rfl⟩

theorem Encodes.order (e : Encodes D G) (wo : IsWellOrder _ (RankBridge.Lex D))
    {P : ValidArray → Prop} (sub : ∀ x, P x → G x) : IsWellOrder _ (matrixOrder P) := by
  let f : Subtype P → Subtype D := fun x => ⟨_, (e.decode (sub _ x.2)).1⟩
  have fe (x : Subtype P) : encode (f x).1 = x.1 := (e.decode (sub _ x.2)).2
  have rel (x y : Subtype P) : RankBridge.Lex D (f x) (f y) ↔ matrixOrder P x y := by
    unfold RankBridge.Lex matrixOrder
    rw [← encode_lt_iff, fe, fe]
  refine { wf := Subrelation.wf (fun {x y} h => (rel x y).mpr h) (InvImage.wf f wo.wf),
           trichotomous := ?_ }
  intro x y a b
  rcases exprLt_trichotomy (f x).1 (f y).1 with eq | lt | gt
  · exact Subtype.ext ((fe x).symm.trans ((congrArg encode eq).trans (fe y)))
  · exact False.elim (a ((rel x y).mp lt))
  · exact False.elim (b ((rel y x).mp gt))

noncomputable def Encodes.cutIso (e : Encodes D G) (s : Subtype D) :
    Subrel (RankBridge.Lex D) (fun t => RankBridge.Lex D t s) ≃r
      matrixOrder (matrixCut G (encode s.1)) := by
  let f : Subrel (RankBridge.Lex D) (fun t => RankBridge.Lex D t s) ↪r
      matrixOrder (matrixCut G (encode s.1)) := {
    toFun := fun t => ⟨encode t.1.1, (e _).mpr ⟨_, t.1.2, rfl⟩, (encode_lt_iff _ _).mpr t.2⟩
    inj' := fun _ _ eq => Subtype.ext (Subtype.ext (encode_injective (congrArg Subtype.val eq)))
    map_rel_iff' := encode_lt_iff _ _ }
  refine RelIso.ofSurjective f ?_
  rintro ⟨x,gx,lt⟩
  obtain ⟨t,gt,rfl⟩ := (e x).mp gx
  exact ⟨⟨⟨t,gt⟩, (encode_lt_iff _ _).mp lt⟩, rfl⟩

noncomputable def Encodes.position (e : Encodes D G) (wo : IsWellOrder _ (RankBridge.Lex D))
    (x : ValidArray) : Ordinal.{0} :=
  @Ordinal.type _ (matrixOrder (matrixCut G x)) (e.order wo (fun _ h => h.1))

theorem Encodes.position_eq (e : Encodes D G) (wo : IsWellOrder _ (RankBridge.Lex D))
    (s : Subtype D) : e.position wo (encode s.1) = @Ordinal.typein _ (RankBridge.Lex D) wo s := by
  letI := wo
  letI : IsWellOrder _ (matrixOrder (matrixCut G (encode s.1))) := e.order wo (fun _ h => h.1)
  exact (Ordinal.type_eq.mpr ⟨e.cutIso s⟩).symm

theorem iDomainWO : IsWellOrder _ (matrixOrder iDomain) := iEncodes.order generatedWO (fun _ h => h)

theorem bDomainWO : IsWellOrder _ (matrixOrder Generated) := bEncodes.order ordinaryWO (fun _ h => h)

noncomputable def iRank : ValidArray → Ordinal.{0} := iEncodes.position generatedWO

noncomputable def bRank : ValidArray → Ordinal.{0} := bEncodes.position ordinaryWO

theorem iRank_eq {s : Expr} (g : IGenerated s) : iRank (encode s) = rank s :=
  (iEncodes.position_eq generatedWO ⟨s,g⟩).trans (generated_typein _)

theorem bRank_eq {s : Expr} (g : YGenerated s) : bRank (encode s) = Normalization.rank s :=
  (bEncodes.position_eq ordinaryWO ⟨s,g⟩).trans (ordinary_typein _)

/-- 第一问。两边分别取整个标准域内严格小于 x 的所有矩阵。 -/
theorem first_question {x : ValidArray} (gi : iDomain x) (gb : Generated x) :
    iRank x ≤ bRank x := by
  obtain ⟨s, gs, rfl⟩ := gi
  rw [iRank_eq gs, bRank_eq ((generated_encode_iff _).mp gb)]
  exact rank_le s

end ZeroY.IBMS
