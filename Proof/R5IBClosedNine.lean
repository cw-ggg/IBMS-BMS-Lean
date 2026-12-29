import R5IBClosed
import R5IBThreeColumns

/-! (1,4,9) 的真后裔和 (1,4,9,7,7) 的原始候选与实际选择。 -/
namespace ZeroY.IBMS.Closed
open Gap LocalFreeze
set_option autoImplicit false
variable {X Y : Expr}

theorem nine_outside (e : X.values = [1,4,9]) : ¬ C X := by
  intro c
  have p : P X.values 2 2 = some 0 := by rw [e]; decide +kernel
  have a := c.same p
  rw [e] at a
  exact (by decide +kernel : P [1,4,9] 1 2 ≠ some 0) a

theorem nine_child (e : X.values = [1,4,9]) (n : Nat) : C (I X n) := by
  rw [Threshold.same_children e (by decide) (by decide)]
  have s : expansionSite X.values = some (2,0) := by rw [e]; decide +kernel
  apply expand_of_prefix s le_rfl (fun _ => mountainParent_zero _ _) _ n
  intro i j hi p
  rw [e] at hi p ⊢
  change i < 2 at hi
  have jl := left _ _ p
  obtain rfl : i = 1 := by omega
  obtain rfl : j = 0 := by omega
  decide +kernel

theorem nine_descendant (e : X.values = [1,4,9]) (p : Relation.TransGen IStep Y X) : C Y := by
  rcases p with st|⟨path,st⟩
  · obtain ⟨⟨k,rfl⟩,_⟩ := st
    exact nine_child e k
  obtain ⟨⟨k,rfl⟩,_⟩ := st
  exact (nine_child e k).descendant path.to_reflTransGen

/-- 末 7 有原始候选，但唯一实际方案为空，所有参数展开均同普通侧。 -/
theorem seven_choice (e : X.values = [1,4,9,7,7]) :
    Candidate X 1 3 ∧ ∀ n, (∀ F, Accepted X (n+1) F → F = ∅) ∧
      selected X (n+1) = ∅ ∧ I X (n+1) = expandY X (n+1) := by
  have s : Site X 4 0 1 := by constructor <;> rw [e] <;> decide +kernel
  constructor
  · refine ⟨2,0,s.site,by decide,by decide,by decide,by rw [e]; decide,by rw [e]; decide +kernel,?_⟩
    intro path
    have p : P X.values 0 4 = some 1 := by rw [e]; decide +kernel
    rw [e] at path p
    change Forest.Ancestor (P [1,4,9,7,7] 0) 4 3 at path
    rcases Forest.ancestor_eq_or_below_parent p path with h|h
    · contradiction
    have := Forest.ancestor_lt (left _ _) h
    omega
  intro n
  have m : M X 4 0 1 = ∅ := by unfold M; rw [e]; decide +kernel
  have eq := (LocalFreeze.choice s n).trans m
  refine ⟨?_,eq,by rw [I,eq,frozen_empty]⟩
  intro F ok
  have sub := LocalFreeze.only s ((accepted_iff_first X F n).mp ok)
  rw [m] at sub
  exact Finset.eq_empty_of_forall_notMem (fun f hf => Finset.notMem_empty f (sub hf))

end ZeroY.IBMS.Closed
