import R5IBCoreSearch

/-! 用题给的识别串核对原父等于坏根这一条件。 -/
namespace ZeroY.IBMS
set_option autoImplicit false

def probe : Expr := ⟨[1,4,9,13,9], by simp [Legal]⟩

set_option maxHeartbeats 3000000 in
theorem probe_site : expansionSite probe.values = some (2,0) := by decide +kernel

theorem probe_none (r j : Nat) : ¬ Candidate probe r j := by
  rintro ⟨h,y,hs,hr,hh,hy,hj,hp,hn⟩
  rw [probe_site] at hs
  cases hs
  have : r = 1 := by omega
  subst r
  change j < 4 at hj
  have hc : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hc with rfl | rfl | rfl
  · apply hn
    exact .single (by decide +kernel)
  · exact (by decide +kernel : mountainParent probe.values 1 2 ≠ some 0) hp
  · exact (by decide +kernel : mountainParent probe.values 1 3 ≠ some 0) hp

theorem probe_ordinary (m : Nat) : I probe m = expandY probe m :=
  I_eq_of_no_candidate probe_none m

set_option maxHeartbeats 3000000 in
theorem probe_one : (I probe 1).values = [1,4,9,13,8,14,22,29] := by
  rw [probe_ordinary]
  decide +kernel

end ZeroY.IBMS
