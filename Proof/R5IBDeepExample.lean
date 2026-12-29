import R5IBDeep

/-! 实例一同时含较早 P、紧随的叶 Q、低出口和末对。实例二没有可冻边。 -/
namespace ZeroY.IBMS.Deep.Example
open Gap LocalFreeze
set_option autoImplicit false

def pair : Expr := ⟨[1,4,9,6,4,9],by simp [Legal]⟩
def target : Expr := ⟨[1,4,9,6,4,8,14,22,16,14,22],by simp [Legal]⟩

theorem pair_site : Deep.Site pair 5 0 1 4 := by constructor <;> decide +kernel

theorem pair_exits : Exits pair 5 0 1 4 := by
  refine ⟨rfl,?_⟩
  intro j hj pj
  have jp := left _ _ pj
  rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl|rfl|rfl
  · refine ⟨by decide +kernel,?_⟩
    intro i p
    have hi := left _ _ p
    have len : i < 6 := valid p
    rcases show i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega with rfl|rfl|rfl|rfl
    · refine .inr ⟨by decide +kernel,?_⟩
      intro k h
      have hk := left _ _ h
      have len : k < 6 := valid h
      rcases show k = 3 ∨ k = 4 ∨ k = 5 by omega with rfl|rfl|rfl <;> revert h <;> decide +kernel
    · exact .inl (by decide +kernel)
    · exact False.elim (by revert p; decide +kernel)
    · exact False.elim (by revert p; decide +kernel)
  · exact False.elim (by revert pj; decide +kernel)
  · exact False.elim (by revert pj; decide +kernel)

theorem prior_candidate : Candidate pair 1 1 := by
  refine ⟨2,0,pair_site.site,by decide,by decide,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro h
  rcases Forest.ancestor_eq_or_below_parent pair_site.baseParent h with eq|a
  · contradiction
  rcases Forest.ancestor_eq_or_below_parent pair_site.prevParent a with eq|q
  · contradiction
  have := Forest.ancestor_lt (left _ _) q; omega

theorem prior_rejected {F : Freeze} (allowed : ∀ e ∈ F, Candidate pair e.1 e.2) (mem : (1,1) ∈ F) :
    ¬ VerifySource pair F 2 0 :=
  source_reject pair_site allowed mem (by decide +kernel) (by decide) (by decide +kernel)

theorem pair_formula (n : Nat) :
    selected pair (n+1) = {(1,3)} ∧ I pair (n+1) = expandY target n := by
  have m : M pair 5 0 1 = {(1,3)} := by decide +kernel
  have eq : Deep.D pair_site = target := by
    rw [← Deep.source_eq pair_site,m]
    apply Expr.ext; decide +kernel
  rw [Deep.choice pair_site pair_exits n,Deep.identity pair_site pair_exits n,eq,m]
  exact ⟨rfl,rfl⟩

def single : Expr := ⟨[1,4,9],by simp [Legal]⟩

theorem single_formula (n : Nat) : selected single (n+1) = ∅ ∧ I single (n+1) = expandY single (n+1) := by
  have s : Deep.Site single 2 0 1 1 := by constructor <;> decide +kernel
  have e : Exits single 2 0 1 1 := by
    refine ⟨rfl,?_⟩
    intro i h p
    have := left _ _ p; omega
  have m : M single 2 0 1 = ∅ := by decide +kernel
  rw [I,Deep.choice s e n,m,frozen_empty]
  exact ⟨rfl,rfl⟩

end ZeroY.IBMS.Deep.Example
