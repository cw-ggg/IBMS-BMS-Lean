import R5IBPriceChoice
import R5IBPriceForest
import R5IBLift
namespace ZeroY.IBMS.Price
open Tree RankBridge Relation Lift
set_option autoImplicit false

variable {k : Nat} {p s x y T U : Expr}

theorem z_children (hk : 4 ≤ k) (hp : Base p) (hs : Base s) (steps : CopyWide p s)
    (hx : x.values = p.values ++ Z k 2) (hy : y.values = s.values ++ Z k 2) (m : Nat) :
    Pair Match p s (expandY x m) (expandY y m) := by
  classical
  cases m with
  | zero => exact z_pair hk hp hs empty_pair hx hy
  | succ m =>
    let H := Normalization.rank (expandY y (m+1))
    let e : PriceFn := fun q => if q = Expr.empty then 0 else Order.succ H
    have hz : e Expr.empty = 0 := if_pos rfl
    have pos : ∀ q, e q = 0 → q = Expr.empty := by
      intro q eq
      by_contra ne
      rw [show e q = Order.succ H from if_neg ne] at eq
      exact (ne_of_gt (lt_of_le_of_lt zero_le (Order.lt_succ H))) eq
    have emp : Priced e Expr.empty Expr.empty := hz.trans ordinary.rank_empty.symm
    obtain ⟨T,U,f,l,r,wide⟩ := z_front hk emp hx hy
    apply relabel (steps (m:=m) hz pos f l r wide)
    intro q t h d
    have le : e q ≤ H := (Eq.trans h rfl).le.trans (path_le d)
    have eq : q = Expr.empty := by
      by_contra ne
      rw [show e q = Order.succ H from if_neg ne] at le
      exact (not_le.mpr (Order.lt_succ _)) le
    subst q
    exact ⟨empty_pair.1,laws.rank_empty.trans (hz.symm.trans h)⟩

theorem four_bound (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) (hx : Put p [4] x)
    (hs : Base s) (base : rank p ≤ Normalization.rank s)
    (hy : y.values = s.values ++ Z k 2) (path : TransGen YStep y p)
    (ordinaryCopy : CopyWide p s) (chosenCopy : WideCopy p s) :
    rank x ≤ Normalization.rank y ∧ Normalization.rank y < Normalization.rank p := by
  obtain ⟨w,e,gi,_⟩ := StrictPath.common_four (by decide : 2 ≤ 2) hk hp
  have eqw : w = x := Expr.ext (e.trans (Eq.symm hx))
  subst w
  have bx : x.values = X k := by rw [show x.values = _ from hx,hp]; rfl
  have bp : Base p := by
    change High p.values 3
    rw [hp]; exact high_cons (l:=[k,k+2,k]) (by simp; omega) rfl
  obtain ⟨v,ev,_⟩ := left_path hk bx
  have el : v.values = p.values ++ Z k 2 := by rw [hp]; exact ev
  have ny : 0 < y.values.length := by simp [hy,Z]
  refine common_bound (s:=y) ?_ ny .refl path
  intro m
  have eq := identity hk bx ev m
  have g := z_children hk bp hs ordinaryCopy el hy m
  rw [← eq] at g
  exact replace bp hs base (local_of_wide bp hs ordinaryCopy) chosenCopy g (.expand gi _)

def Copies (p : Expr) : Prop := ∀ s, Base s → rank p ≤ Normalization.rank s →
  CopyWide p s ∧ WideCopy p s

theorem four_price (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) (hx : Put p [4] x)
    (ops : Copies p) : ∃ y, rank x ≤ Normalization.rank y ∧ Normalization.rank y < Normalization.rank p := by
  obtain ⟨s,y,hs,le,hy,path⟩ := right_path (by decide : 2 ≤ 2) hk hp
  obtain ⟨o,i⟩ := ops s hs le
  exact ⟨y,four_bound hk hp hx hs le hy path o i⟩

theorem four_interval (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) (ops : Copies p) :
    ∃ x, Put p [4] x ∧ IGenerated x ∧ YGenerated x ∧ rank x < Normalization.rank p ∧
      ∀ z, IGenerated z → YGenerated z → ¬ ExprLt z p → ¬ ExprLt x z → iRank (encode z) < bRank (encode z) := by
  obtain ⟨x,hx,gi,gy⟩ := StrictPath.common_four (by decide : 2 ≤ 2) hk hp
  obtain ⟨_,l,r⟩ := four_price hk hp hx ops
  have cmp := lt_of_le_of_lt l r
  exact ⟨x,hx,gi,gy,cmp,fun _ => sandwich (StrictPath.common (by decide : 2 ≤ 2) hk hp).2 gi cmp⟩

end ZeroY.IBMS.Price
