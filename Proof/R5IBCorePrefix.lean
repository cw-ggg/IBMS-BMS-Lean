import R5IBCore

namespace ZeroY.IBMS
set_option autoImplicit false

theorem I_ordinary (s : Expr) (k : Nat)
    (hs : ∀ h y, expansionSite s.values = some (h,y) → h < 2 ∨ s.values.length ≤ 2) :
    I s k = expandY s k := by
  apply I_eq_of_no_candidate
  rintro r j ⟨h,y,he,hr,hh,hy,hj,_⟩
  have := hs h y he
  omega

theorem sumRow_prefix (p : ParentMap) {u v : Sequence} (h : u <+: v) :
    sumRow p u <+: sumRow p v := by
  obtain ⟨w,rfl⟩ := h
  induction w using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w a ih =>
    rw [← List.append_assoc, sumRow_append_singleton]
    exact ih.trans (List.prefix_append ..)

theorem frozenRow_prefix (s : Expr) (F : Freeze) (h y r : Nat) {m n : Nat} (hm : m ≤ n) :
    frozenRow s F h y m r <+: frozenRow s F h y n r := by
  unfold frozenRow
  induction (List.range h).drop r with
  | nil =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    simp only [List.foldr_nil, copyMountainRow, List.range_add (n := m),
      List.flatMap_append, ← List.append_assoc]
    exact List.prefix_append ..
  | cons i _ ih => exact sumRow_prefix _ ih

theorem frozenRow_zero {s : Expr} {h y : Nat} (hs : expansionSite s.values = some (h,y))
    (F : Freeze) : frozenRow s F h y 0 0 = (expandY s 0).values := by
  rw [expandY_values,expandYRaw,hs]
  simp only [frozenRow, List.drop_zero]
  apply sumRow_foldr_congr_parent
  intro i _ j hj
  rw [copyMountainRow_length (by simp [mountainLayer,layerAfter_length])
    (expansionSite_root_lt hs).le] at hj
  simp only [frozenParent, show ¬ s.values.length-1 ≤ j by omega, false_and, ↓reduceIte]

theorem frozen_at_site {s : Expr} {h y : Nat} (hs : expansionSite s.values = some (h,y))
    (F : Freeze) (m : Nat) : (frozen s F m).values = frozenRow s F h y m 0 := by
  cases m with
  | zero => exact (frozenRow_zero hs F).symm
  | succ m => exact frozen_values hs (by omega) F

theorem frozen_prefix (s : Expr) (F : Freeze) {m n : Nat} (hm : m ≤ n) :
    (frozen s F m).values <+: (frozen s F n).values := by
  cases hs : expansionSite s.values with
  | none =>
    have eq (k : Nat) : frozen s F k = s.take (s.values.length-1) := by
      cases k with
      | zero => exact expandY_zero s
      | succ k =>
        apply Expr.ext
        simp only [frozen, frozenRaw, Nat.succ_ne_zero, ↓reduceIte,hs,
          expandY_eq_take_of_no_site s _ hs]
    rw [eq,eq]
  | some pair =>
    rcases pair with ⟨h,y⟩
    rw [frozen_at_site hs, frozen_at_site hs]
    exact frozenRow_prefix _ _ _ _ _ hm

theorem I_front (s : Expr) (k : Nat) : s.values.take (s.values.length - 1) <+: (I s k).values := by
  have h := frozen_prefix s (selected s k) (Nat.zero_le k)
  change (expandY s 0).values <+: (I s k).values at h
  rw [expandY_zero] at h
  exact h

end ZeroY.IBMS
