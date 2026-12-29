import R5IBThresholdCap

/-! 在原生矩阵的半开区间中，只需检查有活动位置的点。 -/
namespace ZeroY.IBMS.Threshold
open YesMetaZFC.BMS Ordinal
open scoped Ordinal
set_option autoImplicit false
variable {n : Nat}

def start (n : Nat) (hn : 3 ≤ n) : Expr :=
  ⟨Gap.A (n+1) 2,Gap.legalA le_rfl (by omega)⟩

theorem start_raw (hn : 3 ≤ n) : (encode (start n hn)).raw =
    [List.replicate n 0,List.replicate n 1,2 :: 1 :: List.replicate (n-2) 0,List.replicate n 1] := by
  rw [Gap.matrix (k:=n+1) (d:=2) le_rfl (by omega) (a:=start n hn) rfl]
  rfl

theorem right_raw (hn : 3 ≤ n) : (encode (cap (n+1))).raw =
    [List.replicate n 0,List.replicate n 1,List.replicate n 2] :=
  cap_matrix (k:=n+1) (by omega)

theorem native_test (hn : 3 ≤ n) :
    (∀ z : ValidArray, iDomain z → Generated z →
      ¬ MatrixLt z.raw [List.replicate n 0,List.replicate n 1,2 :: 1 :: List.replicate (n-2) 0,List.replicate n 1] →
      MatrixLt z.raw [List.replicate n 0,List.replicate n 1,List.replicate n 2] → iRank z < bRank z) ↔
    ∀ x, Window (start n hn) (cap (n+1)) x → Active x → Uniform x := by
  have s : Active (start n hn) := ⟨_,_,Gap.siteA (k:=n+1) (d:=2) le_rfl (by omega) rfl⟩
  have g : YGenerated (start n hn) := (StrictPath.common (k:=n+1) (d:=2) (a:=start n hn)
    le_rfl (by omega) rfl).2
  rw [← reduction_matrix s g (cap_common (k:=n+1) (by omega)).2,start_raw hn,right_raw hn]
  exact ⟨fun H z i o l r => (Ascent.strict_iff i o).mp (H z i o l r),
    fun H z i o l r => (Ascent.strict_iff i o).mpr (H z i o l r)⟩

end ZeroY.IBMS.Threshold
