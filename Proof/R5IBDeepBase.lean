import R5IBFreeze

/-! 深末列的最后一对。这里不要求前面的子树也有刚性对形状。 -/
namespace ZeroY.IBMS.Deep
open Gap Forest LocalFreeze
set_option autoImplicit false

/-- 末列 x 的底行父 b 是低点 y 的直接孩子。 -/
structure Site (X : Expr) (x y d b : Nat) : Prop where
  last : x = X.values.length - 1
  root : V X.values 1 y = d
  lowRoot : V X.values 2 y = 1
  baseParent : P X.values 0 x = some b
  prevParent : P X.values 0 b = some y
  prevDiff : V X.values 1 b = d+2
  diff : V X.values 1 x = d+4

variable {X : Expr} {x y d b i j k r : Nat} {F : Freeze}

theorem Site.lt (s : Site X x y d b) : y < x :=
  (left _ _ s.prevParent).trans (left _ _ s.baseParent)

theorem Site.len (s : Site X x y d b) : X.values.length = x+1 := by
  have := s.lt; have := s.last; omega

theorem Site.one (s : Site X x y d b) : P X.values 1 x = some b :=
  keep s.baseParent (by rw [s.prevDiff,s.diff]; omega)

theorem Site.prevOne (s : Site X x y d b) : P X.values 1 b = some y :=
  keep s.prevParent (by rw [s.prevDiff,s.root]; omega)

theorem Site.prevTop (s : Site X x y d b) : V X.values 2 b = 2 := by
  rw [step (r:=1) (valid s.prevOne),s.prevOne]; simp [s.prevDiff,s.root]

theorem Site.top (s : Site X x y d b) : V X.values 2 x = 2 := by
  rw [step (r:=1) (valid s.one),s.one]; simp [s.diff,s.prevDiff]

theorem through_high (e : P X.values 1 i = some j) (f : P X.values 1 j = some k)
    (vi : V X.values 2 i = 2) (vj : V X.values 2 j = 2) (vk : V X.values 2 k = 1) :
    P X.values 2 i = some k := by
  apply (next_iff (r:=1)).mpr
  refine ⟨.head e (.single f),by rw [vi,vk]; decide,?_⟩
  intro t a small
  rcases ancestor_eq_or_below_parent e a with rfl|a
  · rw [vi,vj] at small; omega
  rcases ancestor_eq_or_below_parent f a with rfl|a
  · exact le_rfl
  exact (ancestor_lt (left _ _) a).le

theorem Site.two (s : Site X x y d b) : P X.values 2 x = some y :=
  through_high s.one s.prevOne s.top s.prevTop s.lowRoot

theorem Site.site (s : Site X x y d b) : expansionSite X.values = some (2,y) := by
  apply (site_iff_unitDifference _ _ _).mpr
  rw [UnitDifference,← s.last]
  exact ⟨s.two,by change V X.values 2 x - V X.values 2 y = 1; rw [s.top,s.lowRoot]⟩

/-- 只需要底行父和末列位置即可排除最后的 P。 -/
theorem last_not_candidate (last : x = X.values.length - 1) (p : P X.values 0 x = some b) :
    ¬ Candidate X 1 b := by
  rintro ⟨_,_,_,_,_,_,_,_,no⟩
  rw [← last] at no
  exact no (.single p)

theorem Site.last_not_frozen (s : Site X x y d b) {m : Nat} (a : Accepted X m F) :
    (1,b) ∉ F := fun h => last_not_candidate s.last s.baseParent (a.allowed h)

/-- 底行同父的两个孩子按列号从左到右，差不增。 -/
theorem sibling_diff (pj : P X.values 0 j = some k) (pi : P X.values 0 i = some k) (ji : j < i) :
    V X.values 1 i ≤ V X.values 1 j := by
  have kj := left _ _ pj
  have h : V X.values 0 i ≤ V X.values 0 j := by
    rw [P,mountainParent,layerParent_eq_nearestSmaller] at pi
    exact not_lt.mp (fun bad => not_le.mpr kj (((nearestSmaller_some_iff
      (fun h => linearParent_leftward h)).mp pi).2.2 _ (linearParent_ancestor_of_lt ji) bad))
  rw [step (r:=0) (valid pi),step (r:=0) (valid pj),pi,pj]; exact Nat.sub_le_sub_right h _

theorem Site.high (s : Site X x y d b) : High X y d x := by
  rintro k hk (rfl|a)
  · rw [s.diff]; omega
  rcases ancestor_eq_or_below_parent s.baseParent a with rfl|a
  · exact s.prevDiff.ge
  rcases ancestor_eq_or_below_parent s.prevParent a with rfl|a
  · omega
  have := ancestor_lt (left _ _) a; omega

theorem Site.allowed (s : Site X x y d b) : ∀ e ∈ M X x y d, Candidate X e.1 e.2 := by
  rintro ⟨r,i⟩ h
  obtain ⟨rfl,lo,hi,par,val⟩ := memM.mp h
  refine ⟨2,y,s.site,by simp,by simp,lo,s.last ▸ hi,par,?_⟩
  rw [← s.last]
  intro a
  have := s.high i lo (.inr a); omega

theorem Site.anc (s : Site X x y d b) (lo : y < i) (hi : i ≤ x) : Anc X i y := by
  have a : Anc X x y := .head s.baseParent (.single s.prevParent)
  rcases hi.eq_or_lt with rfl|lt
  · exact a
  rw [Anc,P,mountainParent,layerParent_eq_nearestSmaller] at a ⊢
  have l : Leftward linearParent := fun h => linearParent_leftward h
  obtain ⟨_,rec⟩ := nearestSmaller_ancestor_record l a
  apply ancestor_of_record_minimum l (linearParent_ancestor_of_lt lo) (rec i (linearParent_ancestor_of_lt lt) lo)
  intro k hk h
  exact rec k (linearParent_ancestor_of_lt ((ancestor_lt l hk).trans lt)) h

theorem Site.parent (s : Site X x y d b) (lo : y < i) (hi : i ≤ x) :
    ∃ p, P X.values 0 i = some p ∧ y ≤ p := by
  have a := s.anc lo hi
  rcases YesMetaZFC.BMS.transGen_head a with h|⟨p,h,pa⟩
  · exact ⟨_,h,le_rfl⟩
  · exact ⟨_,h,(ancestor_lt (left _ _) pa).le⟩

theorem Site.low (s : Site X x y d b) (lo : y < i) (hi : i ≤ x)
    (h : P X.values 1 i = some j) (lt : j < y) : V X.values 1 i ≤ d := by
  rw [← s.root]
  exact not_lt.mp (fun e => not_le.mpr lt ((next_iff.mp h).2.2 y (s.anc lo hi) e))

end ZeroY.IBMS.Deep
