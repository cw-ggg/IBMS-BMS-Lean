import R5IBGap

/-! 内部坏根的局部几何。x 为末列，y 为活动行 2 的坏根。 -/
namespace ZeroY.IBMS.LocalFreeze
open Gap Forest
set_option autoImplicit false

structure Site (X : Expr) (x y d : Nat) : Prop where
  last : x = X.values.length - 1
  one : P X.values 1 x = some y
  two : P X.values 2 x = some y
  root : V X.values 1 y = d
  diff : V X.values 1 x = d+2

variable {X : Expr} {x y d i j k r : Nat}

abbrev Anc (X : Expr) := Ancestor (P X.values 0)

theorem valid (h : P X.values r i = some j) : i < X.values.length := by
  have a := layerParent_some_column_valid h
  rwa [mountainLayer,layerAfter_length] at a

theorem pos (X : Expr) (r : Nat) (hi : i < X.values.length) : 0 < V X.values r i := by
  rw [V,List.getElem?_eq_getElem (by simpa [mountainLayer,layerAfter_length] using hi),Option.getD_some]
  exact (mountainLayer_legal X.legal r).1 _ (List.getElem_mem _)

theorem Site.lt (s : Site X x y d) : y < x := left _ _ s.one

theorem Site.len (s : Site X x y d) : X.values.length = x+1 := by have := s.lt; have := s.last; omega

theorem Site.top (s : Site X x y d) : V X.values 2 x = 2 ∧ V X.values 2 y = 1 := by
  have tx : V X.values 2 x = 2 := by
    rw [step (r:=1) (valid s.one),s.one]; simp [s.diff,s.root]
  have ty : V X.values 2 y < V X.values 2 x := layerParent_some_value_lt s.two
  have := pos X 2 (s.lt.trans (valid s.one))
  omega

theorem Site.site (s : Site X x y d) : expansionSite X.values = some (2,y) := by
  apply (site_iff_unitDifference _ _ _).mpr
  rw [UnitDifference,← s.last]
  exact ⟨s.two,by change V X.values 2 x - V X.values 2 y = 1; rw [s.top.1,s.top.2]⟩

theorem Site.anc (s : Site X x y d) (lo : y < i) (hi : i ≤ x) : Anc X i y := by
  have a : Anc X x y := (next_iff.mp s.one).1
  rcases hi.eq_or_lt with rfl|lt
  · exact a
  rw [Anc,P,mountainParent,layerParent_eq_nearestSmaller] at a ⊢
  have l : Leftward linearParent := fun h => linearParent_leftward h
  obtain ⟨_,rec⟩ := nearestSmaller_ancestor_record l a
  apply ancestor_of_record_minimum l (linearParent_ancestor_of_lt lo) (rec i (linearParent_ancestor_of_lt lt) lo)
  intro k hk h
  exact rec k (linearParent_ancestor_of_lt ((ancestor_lt l hk).trans lt)) h

theorem Site.parent (s : Site X x y d) (lo : y < i) (hi : i ≤ x) :
    ∃ p, P X.values 0 i = some p ∧ y ≤ p := by
  have a := s.anc lo hi
  rcases YesMetaZFC.BMS.transGen_head a with h|⟨p,h,pa⟩
  · exact ⟨_,h,le_rfl⟩
  · exact ⟨_,h,(ancestor_lt (left _ _) pa).le⟩

def High (X : Expr) (y d i : Nat) : Prop :=
  ∀ k, y < k → (k=i ∨ Anc X i k) → d+2 ≤ V X.values 1 k

theorem Site.high (s : Site X x y d) : High X y d x := by
  rintro k hk (rfl|anc)
  · exact s.diff.ge
  exact s.diff.ge.trans (not_lt.mp (fun lt => not_le.mpr hk ((next_iff.mp s.one).2.2 k anc lt)))

theorem High.inherit (h : High X y d i) (a : Anc X i j) : High X y d j := by
  rintro k hk (rfl|anc)
  · exact h _ hk (.inr a)
  exact h _ hk (.inr (ancestor_trans a anc))

theorem high_parent (h : P X.values 0 i = some j) (lo : y < i) :
    High X y d i ↔ d+2 ≤ V X.values 1 i ∧ High X y d j := by
  refine ⟨fun hi => ⟨hi _ lo (.inl rfl),hi.inherit (.single h)⟩,?_⟩
  rintro ⟨v,hi⟩ k hk (rfl|anc)
  · exact v
  exact hi k hk (ancestor_eq_or_below_parent h anc)

theorem high_one (h : P X.values 1 i = some j) (lo : y < j) :
    High X y d i ↔ High X y d j := by
  obtain ⟨anc,lt,skip⟩ := next_iff.mp h
  refine ⟨fun hi => hi.inherit anc,?_⟩
  intro hi
  have le := (hi _ lo (.inl rfl)).trans lt.le
  rintro k hk (rfl|a)
  · exact le
  rcases lt_trichotomy k j with l|rfl|l
  · exact hi _ hk (.inr (ancestor_of_common_target (left _ _) a anc l))
  · exact hi _ lo (.inl rfl)
  exact le.trans (not_lt.mp (fun e => not_le.mpr l (skip k a e)))

theorem high_root (h : P X.values 1 i = some y) :
    High X y d i ↔ d+2 ≤ V X.values 1 i := by
  refine ⟨fun hi => hi _ (left _ _ h) (.inl rfl),?_⟩
  rintro le k hk (rfl|a)
  · exact le
  exact le.trans (not_lt.mp (fun e => not_le.mpr hk ((next_iff.mp h).2.2 k a e)))

theorem Site.low (s : Site X x y d) (lo : y < i) (hi : i ≤ x)
    (h : P X.values 1 i = some j) (lt : j < y) : V X.values 1 i ≤ d := by
  rw [← s.root]
  exact not_lt.mp (fun e => not_le.mpr lt ((next_iff.mp h).2.2 y (s.anc lo hi) e))

def M (X : Expr) (x y d : Nat) : Freeze :=
  ((Finset.range x).filter (fun i => y < i ∧ P X.values 1 i = some y ∧ V X.values 1 i = d+1)).image
    (fun i => (1,i))

@[simp] theorem memM : (r,i) ∈ M X x y d ↔ r=1 ∧ y < i ∧ i < x ∧ P X.values 1 i = some y ∧
    V X.values 1 i = d+1 := by
  simp [M,eq_comm,and_assoc,and_left_comm,and_comm]

theorem Site.allowed (s : Site X x y d) : ∀ e ∈ M X x y d, Candidate X e.1 e.2 := by
  rintro ⟨r,i⟩ h
  obtain ⟨rfl,lo,hi,par,val⟩ := memM.mp h
  refine ⟨2,y,s.site,by simp,by simp,lo,s.last ▸ hi,par,?_⟩
  rw [← s.last]
  intro a
  have := s.high i lo (.inr a); omega

noncomputable def inc (X : Expr) (y d i : Nat) : Nat := by
  classical
  exact if High X y d i then 1 else 0

theorem inc_high (h : High X y d i) : inc X y d i = 1 := by unfold inc; exact if_pos h

theorem inc_low (h : V X.values 1 i < d+2) (lo : y < i) : inc X y d i = 0 := by
  unfold inc; exact if_neg (fun a => not_le.mpr h (a _ lo (.inl rfl)))

theorem inc_le (X : Expr) (y d i : Nat) : inc X y d i ≤ 1 := by unfold inc; split <;> omega

theorem inc_eq (h : P X.values 1 i = some j) (lo : y < j) : inc X y d i = inc X y d j := by
  unfold inc; split_ifs with a b <;> first | rfl | exact False.elim (by have := high_one (d:=d) h lo; tauto)

abbrev loc (x y i : Nat) := i + (x-y)

end ZeroY.IBMS.LocalFreeze
