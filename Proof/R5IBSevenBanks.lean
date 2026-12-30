import R5IBSevenCapacity

/-! 同一个普通真后裔一次容纳任意多份固定前缀，逐份比较新的一对。 -/
namespace ZeroY.IBMS.Seven.Generic
open Tree Lift Price RankBridge More Relation StrictPath
set_option autoImplicit false
variable {s p X Y : Expr} {k i : Nat}

theorem compare_pairs (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (bs : Base s)
    (cmp : rank p ≤ Normalization.rank s)
    (x : Put p (Next.repeatSeq [4,7] i) X) (gx : IGenerated X)
    (y : Put s (Next.repeatSeq (bank k) i) Y) :
    Header X (profile k i) ∧ rank X ≤ Normalization.rank Y := by
  induction i generalizing X Y with
  | zero =>
    obtain rfl : X = p := Expr.ext (by simpa [Put,Next.repeatSeq] using x)
    obtain rfl : Y = s := Expr.ext (by simpa [Put,Next.repeatSeq] using y)
    exact ⟨start hk hp,cmp⟩
  | succ i ih =>
    rw [Next.repeat_step] at x y
    obtain ⟨A,pa,ax⟩ := split_put x
    obtain ⟨B,sb,by'⟩ := split_put y
    have ga : IGenerated A := by
      obtain ⟨u,e,f⟩ := split_put (l:=[4]) (u:=[7]) ax
      rw [← zero_put e,← I_zero,← zero_put f,← I_zero]
      exact .expand (.expand gx _) _
    obtain ⟨b,c⟩ := ih pa ga sb
    have bb : Base B := by
      apply put_base bs sb
      intro t ht
      have := Next.repeat_mem ht
      simp [bank,head] at this; omega
    obtain ⟨Z,f,le⟩ := bank_binds hk bb by' i
    exact ⟨by rw [profile,Next.repeat_step,← List.append_assoc]; exact b.next ax,
      (charge hk b ax gx bb f c).trans le⟩

theorem uniform_pairs (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, TransGen YStep z p ∧ ∀ i X, Put p (Next.repeatSeq [4,7] i) X → IGenerated X →
      rank X ≤ Normalization.rank z := by
  obtain ⟨s,z,bs,cmp,sz,path⟩ := witness (by omega) hp
  refine ⟨z,path,?_⟩
  intro i X x gx
  obtain ⟨Y,y,d⟩ := banks hk sz i
  exact (compare_pairs hk hp bs cmp x gx y).2.trans (path_le d)

end ZeroY.IBMS.Seven.Generic
