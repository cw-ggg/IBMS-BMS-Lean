import R5IBDeepExclude

/-! 早先各对的低出口。允许出口内部的值无上界。 -/
namespace ZeroY.IBMS.Deep
open Gap Forest LocalFreeze
set_option autoImplicit false
variable {X : Expr} {x y d i j b : Nat} {F : Freeze}

def Leaf (X : Expr) (j : Nat) : Prop := ∀ t, P X.values 0 t ≠ some j

/-- 只约束 y 的早先孩子及其下一层。较大的孩子可以是任意更高的叶。 -/
structure Exits (X : Expr) (x y d b : Nat) : Prop where
  adjacent : x = b+1
  pairs : ∀ j, j < b → P X.values 0 j = some y → V X.values 1 j = d+2 ∧
    ∀ i, P X.values 0 i = some j → V X.values 1 i ≤ d+1 ∨ (d+2 < V X.values 1 i ∧ Leaf X i)

theorem high_cases (s : Site X x y d b) (e : Exits X x y d b) (lo : y < i) (hi : i < b)
    (h : High X y d i) : P X.values 0 i = some y ∨
    (Leaf X i ∧ ∃ j, y < j ∧ P X.values 1 i = some j) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨j,p,yj⟩ := s.parent lo (hi.trans (left _ _ s.baseParent)).le
    rcases yj.eq_or_lt with rfl|l
    · exact .inl p
    have ji := left _ _ p
    obtain ⟨v,hj⟩ := (high_parent p lo).mp h
    rcases ih j ji l (ji.trans hi) hj with par|⟨leaf,_⟩
    · obtain ⟨u,children⟩ := e.pairs j (ji.trans hi) par
      rcases children i p with low|⟨gt,leaf⟩
      · omega
      exact .inr ⟨leaf,j,l,keep p (u.trans_lt gt)⟩
    exact (leaf i p).elim

theorem only (s : Site X x y d b) (e : Exits X x y d b) (a : Checked X y F) : F ⊆ M X x y d := by
  rintro ⟨r,i⟩ h
  obtain ⟨_,_,eq,l,u,lo,hi,par,_⟩ := a.allowed h
  rw [s.site] at eq
  cases eq
  dsimp only at l u lo hi par
  rw [← s.last] at hi
  obtain rfl : r=1 := by omega
  change P X.values 1 i = some y at par
  refine memM.mpr ⟨rfl,lo,hi,par,?_⟩
  have v : V X.values 1 y < V X.values 1 i := layerParent_some_value_lt par
  rw [s.root] at v
  by_contra ne
  have ib : i < b := by
    have := e.adjacent
    have : i ≠ b := fun eq => a.last s (eq ▸ h)
    omega
  rcases high_cases s e lo ib ((high_root par).mpr (by omega)) with p|⟨_,j,lt,q⟩
  · have := earlier_bound s a h p ib
    rw [(e.pairs i ib p).1] at this; omega
  rw [par] at q
  exact lt.ne (Option.some.inj q)

theorem accepted_subset (s : Site X x y d b) (e : Exits X x y d b) {n : Nat}
    (a : Accepted X (n+1) F) : F ⊆ M X x y d := only s e (checked_of_accepted s a)

end ZeroY.IBMS.Deep
