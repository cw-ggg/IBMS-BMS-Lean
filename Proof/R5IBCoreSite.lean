import R5IBCoreStable

/-! 主程序 prepare 的逐行扫描及种子约定。 -/
namespace ZeroY.IBMS
open YesMetaZFC.BMS
set_option autoImplicit false

theorem no_higher {s : Expr} {r q j : Nat} (hr : r ≤ q)
    (he : mountainParent s.values r j = none) : mountainParent s.values q j = none := by
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · exact he
  rw [← bms_parent_encode_mountain] at he ⊢
  cases hp : parent q (encode s).raw j with
  | none => rfl
  | some p =>
    have h := isAncestor_of_lt_row hlt (direct_parent_isAncestor hp)
    rw [isAncestor_eq_false_of_parent_none he] at h
    contradiction

def UnitDifference (s : Expr) (r y : Nat) : Prop :=
  let x := s.values.length-1
  let v := (mountainLayer s.values r).values
  mountainParent s.values r x = some y ∧ v[x]?.getD 0 - v[y]?.getD 0 = 1

theorem unitDifference_iff (s : Expr) (r y : Nat) : UnitDifference s r y ↔
    mountainParent s.values r (s.values.length-1) = some y ∧
    mountainParent s.values (r+1) (s.values.length-1) = none := by
  apply and_congr_right
  intro hp
  have hx := layerParent_some_lt hp
  have hb : s.values.length-1 < s.values.length := by omega
  have hh := legal_layerAfter_parent_none_iff s.legal (r+1)
    (column := s.values.length-1) (by rw [layerAfter_length]; exact hb)
  unfold mountainParent mountainLayer at hp ⊢
  rw [hh,layerAfter_succ_next,nextLayer_getD (by rw [layerAfter_length]; exact hb),hp]

private theorem row_bound {s : Expr} {r y : Nat}
    (hp : mountainParent s.values r (s.values.length-1) = some y) : r < maxValue s.values := by
  by_contra! hn
  rw [mountainParent_none_of_maxValue_le s.legal hn] at hp
  contradiction

theorem site_iff_unitDifference (s : Expr) (h y : Nat) :
    expansionSite s.values = some (h,y) ↔ UnitDifference s h y := by
  rw [unitDifference_iff]
  let pred := fun r => (mountainParent s.values r (s.values.length-1)).isSome
  constructor
  · intro hs
    refine ⟨expansionSite_parent hs, ?_⟩
    have hg : greatestBelow? (maxValue s.values) pred = some h := by
      unfold expansionSite at hs
      cases he : greatestBelow? (maxValue s.values) pred with
      | none => rw [show greatestBelow? (maxValue s.values) _ = none from he] at hs; contradiction
      | some r =>
        rw [show greatestBelow? (maxValue s.values) _ = some r from he,Option.bind_some] at hs
        obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hs
        exact congrArg some (Prod.mk.inj eq).1
    cases hp : mountainParent s.values (h+1) (s.values.length-1) with
    | none => rfl
    | some p =>
      have := greatestBelow?_some_isGreatest hg _ (row_bound hp)
        (Option.isSome_iff_exists.mpr ⟨p,hp⟩)
      omega
  · rintro ⟨hp,hn⟩
    have hg : greatestBelow? (maxValue s.values) pred = some h := by
      apply greatestBelow?_eq_some_iff.mpr
      refine ⟨row_bound hp,Option.isSome_iff_exists.mpr ⟨_,hp⟩,?_⟩
      intro r _ hr
      by_contra! hl
      obtain ⟨p,he⟩ := Option.isSome_iff_exists.mp hr
      rw [no_higher hl hn] at he
      contradiction
    unfold expansionSite
    rw [show greatestBelow? (maxValue s.values) _ = some h from hg,Option.bind_some,hp]
    rfl

theorem site_first (s : Expr) (h y : Nat) : expansionSite s.values = some (h,y) ↔
    UnitDifference s h y ∧ ∀ r, r < h → ∀ p, ¬ UnitDifference s r p := by
  constructor
  · intro hs
    refine ⟨(site_iff_unitDifference _ _ _).mp hs, ?_⟩
    intro r _ p he
    have hu := (site_iff_unitDifference _ _ _).mpr he
    rw [hs] at hu
    cases hu
    omega
  · exact fun he => (site_iff_unitDifference s h y).mpr he.1

theorem site_none (s : Expr) : expansionSite s.values = none ↔
    mountainParent s.values 0 (s.values.length-1) = none := by
  rw [expansionSite_none_iff,maximalParentRow_encode,greatestBelow?_eq_none_iff]
  constructor
  · intro hn
    cases hp : mountainParent s.values 0 (s.values.length-1) with
    | none => rfl
    | some p =>
      have := hn 0 (row_bound hp)
      rw [hp] at this
      contradiction
  · intro hn r _
    rw [no_higher (Nat.zero_le r) hn]; rfl

theorem IGenerated_iff_positive_seed_path (s : Expr) : IGenerated s ↔
    ∃ d, 0 < d ∧ Relation.ReflTransGen IStep s (Expr.seed d) := by
  constructor
  · intro hs
    induction hs with
    | seed d =>
      cases d with
      | zero =>
        exact ⟨1,by decide,.single ⟨⟨1,I_seed_succ_one 0⟩,fun e => by
          have := congrArg Expr.values e
          simp [Expr.seed] at this⟩⟩
      | succ d => exact ⟨d+1,by omega,.refl⟩
    | @expand s _ k ih =>
      obtain ⟨d,hd,hp⟩ := ih
      refine ⟨d,hd,?_⟩
      by_cases he : I s k = s
      · rwa [he]
      · exact .head ⟨⟨k,rfl⟩,he⟩ hp
  · rintro ⟨d,_,hp⟩
    suffices ∀ t, Relation.ReflTransGen IStep s t → IGenerated t → IGenerated s from
      this _ hp (.seed d)
    intro t h
    induction h with
    | refl => exact id
    | tail _ he ih =>
      obtain ⟨⟨k,rfl⟩,_⟩ := he
      exact fun ht => ih (.expand ht k)

end ZeroY.IBMS
