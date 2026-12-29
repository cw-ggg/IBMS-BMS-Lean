import R5IBPath
import R5IBGapBase
namespace ZeroY.IBMS.Tree
set_option autoImplicit false
abbrev Down := Relation.ReflTransGen YStep
def Base (p : Expr) : Prop := 0 < p.values.length ∧ ∀ j, 0 < j → j < p.values.length → 3 ≤ p.values[j]?.getD 0
def Put (p : Expr) (u : Sequence) (x : Expr) : Prop := x.values = p.values ++ u
def shift (a : Nat) (q : Expr) : Sequence := q.values.map (· + a)
inductive Grove (R : Expr → Expr → Prop) : Nat → Nat → Expr → Expr → Expr → Expr → Prop
  | nil {a lo p s} : Grove R a lo p s p s
  | snoc {a lo b p s x y u v w z q t X Y}
    (gap : a + 2 ≤ b) (bound : lo ≤ b) (root : a = 1 → b = 3)
    (prev : Grove R a b p s x y) (left : Put x [b] u) (right : Put y [b] v)
    (kids : Grove R b 0 u v w z) (labels : R q t)
    (endL : Put w (shift b q) X) (endR : Put z (shift b t) Y) (reach : Down t Y) :
    Grove R a lo p s X Y
abbrev Pair (R : Expr → Expr → Prop) := Grove R 1 0
def Match (q t : Expr) : Prop := IGenerated q ∧ rank q = Normalization.rank t
def At (p : Expr) (a i : Nat) : Prop := i < p.values.length ∧ p.values[i]?.getD 0 = a ∧
  ∀ j, i < j → j < p.values.length → a < p.values[j]?.getD 0
def Anchor (p : Expr) (a : Nat) : Prop := ∃ i, At p a i
end ZeroY.IBMS.Tree
