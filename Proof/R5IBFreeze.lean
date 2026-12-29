import R5IBFreezeChoice

/-! 任意内部坏根的实际选择、显式子项、祖先证书与全域秩界。 -/
namespace ZeroY.IBMS.LocalFreeze
open Gap
set_option autoImplicit false
variable {X : Expr} {x y d b : Nat}

theorem identity (s : Site X x y d) (p : P X.values 0 x = some b) (n : Nat) :
    I X (n+1) = expandY (D s b) n := by
  rw [I,choice s n,(verified s p).identity s.site,source_eq s p]

theorem first_block (s : Site X x y d) (p : P X.values 0 x = some b) :
    (I X 1).values = X.values.take x ++ block X x y d b := by
  rw [show 1 = 0+1 by rfl,identity s p,expandY_zero]
  change (D s b).values.take _ = _
  rw [dlast]
  have eq : loc x y x = (X.values.take x ++ block X x y d b).length := by simp [s.len,block,loc]
  rw [eq]; exact List.take_left ..

theorem certificate (s : Site X x y d) (n : Nat) : Subgraph (I X (n+1)) (expandY X (n+1)) := by
  obtain ⟨_,p,_⟩ := s.parent s.lt le_rfl
  rw [I,choice s n]
  exact (verified s p).subgraph s.site s.allowed (subgraph s p) n

theorem bound (s : Site X x y d) (p : P X.values 0 x = some b) :
    rank X ≤ Normalization.rank (D s b) :=
  Gap.rank_le_source (by rw [dlen]; omega) (identity s p)

/-- 只给末列第 1、2 行的父和第 1 行值差，自动取底行父和来源。 -/
theorem formula (last : x = X.values.length-1) (one : P X.values 1 x = some y)
    (two : P X.values 2 x = some y) (root : V X.values 1 y = d) (diff : V X.values 1 x = d+2) :
    ∃ b T, P X.values 0 x = some b ∧
      T.values = X.values.take x ++ block X x y d b ++ [W X y d b b + d + 3] ∧
      source X (M X x y d) y = T ∧ VerifySource X (M X x y d) 2 y ∧
      rank X ≤ Normalization.rank T ∧
      ∀ n, selected X (n+1) = M X x y d ∧ I X (n+1) = expandY T n ∧
        Subgraph (I X (n+1)) (expandY X (n+1)) := by
  have s : Site X x y d := ⟨last,one,two,root,diff⟩
  obtain ⟨b,p,_⟩ := s.parent s.lt le_rfl
  exact ⟨b,D s b,p,rfl,source_eq s p,verified s p,bound s p,
    fun n => ⟨choice s n,identity s p n,certificate s n⟩⟩

end ZeroY.IBMS.LocalFreeze
