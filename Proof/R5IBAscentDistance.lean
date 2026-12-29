import R5IBAscentRank
import R5IBFour

/-! 共同标准式的秩只有相等或相隔至少 ω 两种情形。 -/
namespace ZeroY.IBMS.Ascent
open RankBridge Ordinal
open scoped Ordinal
set_option autoImplicit false
variable {X : Expr}

theorem no_site (e : expansionSite X.values = none) (p : 0 < X.values.length) :
    rank X = Order.succ (rank (expandY X 0)) ∧
    Normalization.rank X = Order.succ (Normalization.rank (expandY X 0)) := by
  have a (k : Nat) : expandY X k = expandY X 0 := by
    rw [expandY_eq_take_of_no_site _ _ e,expandY_zero]
  have b (k : Nat) : I X k = expandY X 0 := by
    rw [I_eq_of_site_le_one (by rw [e];simp : ∀ h y, expansionSite X.values = some (h,y) → h ≤ 1)]
    exact a k
  have step := expandY_step p 0
  constructor
  · refine le_antisymm (Price.by_children ?_) (Order.succ_le_iff.mpr
      (rank_lt_step ⟨⟨0,I_zero X⟩,step.2⟩))
    intro k
    rw [b];exact Order.lt_succ _
  · refine le_antisymm ?_ (Order.succ_le_iff.mpr (Normalization.rank_lt_step step))
    rw [Normalization.rank_eq]
    letI : Nonempty {t // YStep t X} := ⟨_,step⟩
    apply ciSup_le
    rintro ⟨_,⟨k,rfl⟩,_⟩
    dsimp only
    rw [a]

theorem distance (lt : rank X < Normalization.rank X) : rank X + ω ≤ Normalization.rank X := by
  induction X using Normalization.step_wellFounded.induction with
  | h X ih =>
    cases e : expansionSite X.values with
    | some t => obtain ⟨h,y⟩ := t;exact gap e lt
    | none =>
      have pos : 0 < X.values.length := by
        by_contra! zero
        have emp : X = Expr.empty := Expr.ext (List.length_eq_zero_iff.mp (by omega))
        rw [emp,show rank Expr.empty = 0 from laws.rank_empty] at lt
        exact lt.ne (show Normalization.rank Expr.empty = 0 from ordinary.rank_empty).symm
      obtain ⟨a,b⟩ := no_site e pos
      rw [a,b,Order.succ_lt_succ_iff] at lt
      rw [a,b,Order.succ_eq_add_one,add_assoc,Ordinal.add_omega0 one_lt_omega0]
      exact (ih _ (expandY_step pos 0) lt).trans (Order.le_succ _)

theorem rank_cases (X : Expr) : rank X = Normalization.rank X ∨ rank X + ω ≤ Normalization.rank X :=
  (rank_le X).eq_or_lt.imp_right distance

open YesMetaZFC.BMS
variable {a : ValidArray}

theorem native (gi : iDomain a) (gb : Generated a) : iRank a = bRank a ∨ iRank a + ω ≤ bRank a := by
  obtain ⟨x,gx,rfl⟩ := gi
  rw [iRank_eq gx,bRank_eq ((generated_encode_iff x).mp gb)]
  exact rank_cases x

theorem strict_iff (gi : iDomain a) (gb : Generated a) :
    iRank a < bRank a ↔ iRank a + ω ≤ bRank a := by
  refine ⟨fun lt => (native gi gb).resolve_left lt.ne,fun h => lt_of_lt_of_le ?_ h⟩
  have lt := (isNormal_add_right (iRank a)).strictMono omega0_pos
  simpa only [add_zero] using lt

theorem four {L H : ValidArray} {n : Nat} (hn : 3 ≤ n)
    (hl : L.raw = [List.replicate n 0,List.replicate n 1,
      2 :: 1 :: List.replicate (n-2) 0,List.replicate n 1])
    (hr : H.raw = encodeRaw [1,n+1,n+3,n+1,4])
    (gi : iDomain a) (gb : Generated a) (lo : ¬ MatrixLt a.raw L.raw) (hi : ¬ MatrixLt H.raw a.raw) :
    iRank a + ω ≤ bRank a := by
  obtain ⟨_,_,_,_,_,_,all⟩ := Price.native_four hn hl hr
  exact (strict_iff gi gb).mp (all a gi gb lo hi)

end ZeroY.IBMS.Ascent
