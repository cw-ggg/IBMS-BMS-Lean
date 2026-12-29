import R5IBPath

/-! 三列串的共同标准性和末列无可冻边的一般条件。 -/
namespace ZeroY.IBMS.Threshold
open RankBridge StrictPath
set_option autoImplicit false

variable {s : Expr} {k t : Nat}

theorem below_seed {E : Expr → Nat → Expr} (L : Laws E) (H : Two E)
    (seed : E (Expr.seed k) 2 = expandY (Expr.seed k) 2)
    (hk : 4 ≤ k) (ht : 0 < t) (cap : t ≤ k*(k+1)/2) :
    Below E (Expr.seed k) [1,k,t] := by
  have a : Below E (Expr.seed k) ([1,k] ++ [b (k+1)-1]) :=
    ⟨_,by rw [seed];exact seed_two hk,path_expand E (Expr.seed k) 2⟩
  exact a.lower L H ht (by simpa [b,Nat.mul_comm] using cap)

theorem common (hs : s.values = [1,k,t]) (hk : 4 ≤ k) (ht : 0 < t)
    (cap : t ≤ k*(k+1)/2) : IGenerated s ∧ YGenerated s := by
  obtain ⟨u,eu,p⟩ := below_seed laws improved_two (I_seed k 2) hk ht cap
  obtain ⟨v,ev,q⟩ := below_seed ordinary ordinary_two rfl hk ht cap
  rw [show u = s from Expr.ext (eu.trans hs.symm)] at p
  rw [show v = s from Expr.ext (ev.trans hs.symm)] at q
  exact ⟨(generated_iff _).mpr ⟨k,p⟩,(ordinary_domain _).mpr ⟨k,q⟩⟩

/-- 三列情形唯一可能的内部位置为 1。若活动行至多为 2，底行父边已排除它。 -/
theorem no_freeze (len : s.values.length = 3) (par : mountainParent s.values 0 2 = some 1)
    (active : ∀ h, expansionSite s.values = some (h,0) → h ≤ 2) (m : Nat) :
    I s m = expandY s m := by
  apply I_eq_of_no_candidate
  rintro r j ⟨h,y,e,hr,lt,lo,hi,_,ne⟩
  obtain rfl : y = 0 := by omega
  have := active h e
  obtain rfl : r = 1 := by omega
  obtain rfl : j = 1 := by omega
  apply ne
  rw [len]
  exact .single par

end ZeroY.IBMS.Threshold
