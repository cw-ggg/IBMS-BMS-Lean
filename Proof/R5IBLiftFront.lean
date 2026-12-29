import R5IBLiftStem
import R5IBPriceEnds

/-! 可见末叶的分解及边差 2 标签写入。 -/
namespace ZeroY.IBMS.Lift
open Tree RankBridge
set_option autoImplicit false
variable {R : Expr → Expr → Prop} {a i j k : Nat} {p s T U X Y : Expr} {l : Sequence}

def Room (a : Nat) (T X : Expr) := Anchor T a ∧ ∀ m,
  Put T (shift a (expandY X m)) (expandY X (m+1)) ∧ I X m = expandY X m

def Wide (k : Nat) (T : Expr) := ∃ a, Back T.values k = some a ∧ a+2 < k

theorem Stem.room (h : Stem p a i) (prev : T.values = p.values ++ l) (hi : ∀ c ∈ l, a+2 ≤ c)
    (put : Put T [a+2] X) : Room a T X := by
  obtain ⟨hb,atp,bound,top⟩ := h.two prev hi put
  exact ⟨⟨_,atp⟩,two_expand hb atp bound top put⟩

theorem Stem.start (h : Stem p a i) : Start p.values a := by
  rcases h.fresh with rfl|len
  · exact start_base h.base
  have eq := StrictPath.take_step p.values i h.place.1
  rw [← len,List.take_length,h.place.2.1] at eq
  exact eq.symm ▸ start_node

private def addLabel (R : Expr → Expr → Prop) (a b : Nat) (p s T U : Expr) :=
  ∀ {q t X' Y'}, R q t → Put T (shift b q) X' → Put U (shift b t) Y' → Down t Y' →
    Grove R a 0 p s X' Y'

private theorem Front.decompose (f : Front R k a p s T U) (empty : R Expr.empty Expr.empty)
    (hp : Stem p a i) (hs : Stem s a j) (left : Put T [k] X) (right : Put U [k] Y) :
    Grove R a 0 p s T U ∧ Base T ∧ Base U ∧ (k = 3 ∨ Wide k T ∨
      ∃ b, k = b+2 ∧ 1 < b ∧ Room b T X ∧ Room b U Y ∧ (b = a ∨ addLabel R a b p s T U)) := by
  induction f generalizing i j with
  | @tip a p s T U gap root prev =>
    obtain ⟨l,r,hl,hr,bl,br⟩ := Price.paired_parts prev
    have highL := fun c hc => (bl c hc).1
    have highR := fun c hc => (br c hc).1
    refine ⟨lower prev (Nat.zero_le _),(hp.before gap root hl highL).1,
      (hs.before gap root hr highR).1,?_⟩
    rcases lt_or_eq_of_le gap with lt|eq
    · exact .inr (.inl ⟨a,hl.symm ▸ back_more (hp.start k gap root) highL,lt⟩)
    by_cases small : a = 1
    · exact .inl (root small)
    have := hp.pos
    subst k
    exact .inr (.inr ⟨a,rfl,by omega,hp.room hl highL left,hs.room hr highR right,.inl rfl⟩)
  | @branch a b p s x y u v T U gap root prev l r _ ih =>
    obtain ⟨l₁,r₁,hx,hy,bl,br⟩ := Price.paired_parts prev
    have top := hp.extend gap root hx (fun c hc => (bl c hc).1) l
    have top' := hs.extend gap root hy (fun c hc => (br c hc).1) r
    obtain ⟨kids,bt,bu,choice⟩ := ih top top' left right
    have close {w z : Expr} (g : Grove R b 0 u v w z) : Grove R a 0 p s w z :=
      .snoc gap (Nat.zero_le _) root prev l r g empty (by simp [Put,shift,Expr.empty])
        (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)
    refine ⟨close kids,bt,bu,?_⟩
    rcases choice with eq | wide | ⟨c,eq,pos,L,H,tail⟩
    · exact .inl eq
    · exact .inr (.inl wide)
    refine .inr (.inr ⟨c,eq,pos,L,H,.inr ?_⟩)
    intro q t X' Y' pr el er reach
    rcases tail with rfl|add
    · exact .snoc gap (Nat.zero_le _) root prev l r kids pr el er reach
    exact close (add pr el er reach)

theorem Front.cases_leaf (f : Front R k 1 p s T U) (empty : R Expr.empty Expr.empty)
    (hp : Base p) (hs : Base s) (left : Put T [k] X) (right : Put U [k] Y) :
    Pair R p s T U ∧ Base T ∧ Base U ∧ (k = 3 ∨ Wide k T ∨
      ∃ b, k = b+2 ∧ 1 < b ∧ Room b T X ∧ Room b U Y ∧
        ∀ {q t X' Y'}, R q t → Put T (shift b q) X' → Put U (shift b t) Y' → Down t Y' → Pair R p s X' Y') := by
  obtain ⟨g,bt,bu,h⟩ := f.decompose empty (stem_base hp) (stem_base hs) left right
  refine ⟨g,bt,bu,?_⟩
  rcases h with eq | wide | ⟨b,eq,pos,L,H,tail⟩
  · exact .inl eq
  · exact .inr (.inl wide)
  exact .inr (.inr ⟨b,eq,pos,L,H,tail.resolve_left (by omega)⟩)

end ZeroY.IBMS.Lift
