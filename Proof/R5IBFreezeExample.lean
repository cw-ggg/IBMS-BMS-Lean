import R5IBFreeze

/-! 内部非空冻结与空冻结的全参数实例。 -/
namespace ZeroY.IBMS.LocalFreeze.Example
open Gap
set_option autoImplicit false

def internal : Expr := ⟨[1,4,6,10,13,10],by simp [Legal]⟩
def target : Expr := ⟨[1,4,6,10,13,9,14,17,14],by simp [Legal]⟩

theorem internal_formula (n : Nat) :
    selected internal (n+1) = {(1,4)} ∧ I internal (n+1) = expandY target n := by
  have s : Site internal 5 2 2 := by constructor <;> decide +kernel
  have p : P internal.values 0 5 = some 2 := by decide +kernel
  have m : M internal 5 2 2 = {(1,4)} := by decide +kernel
  have eq : D s 2 = target := by
    rw [← source_eq s p,m]
    apply Expr.ext; decide +kernel
  rw [choice s n,identity s p n,eq,m]
  exact ⟨rfl,rfl⟩

def single : Expr := ⟨[1,4],by simp [Legal]⟩
def simple : Expr := ⟨[1,3,7],by simp [Legal]⟩

theorem empty_formula (n : Nat) :
    selected single (n+1) = ∅ ∧ I single (n+1) = expandY simple n := by
  have s : Site single 1 0 1 := by constructor <;> decide +kernel
  have p : P single.values 0 1 = some 0 := by decide +kernel
  have m : M single 1 0 1 = ∅ := by decide +kernel
  have eq : D s 0 = simple := by
    rw [← source_eq s p,m]
    apply Expr.ext; decide +kernel
  rw [choice s n,identity s p n,eq,m]
  exact ⟨rfl,rfl⟩

end ZeroY.IBMS.LocalFreeze.Example
