import R5IBCoreSite

/-! 无预算普通路径搜索的有限单步界。 -/
namespace ZeroY.IBMS
set_option autoImplicit false

def coveringN (s target : Expr) : Nat :=
  match expansionSite s.values with
  | none => 0
  | some (_,y) =>
    let x := s.values.length-1
    let L := x-y
    max 1 ((target.values.length-x+L-1)/L)

theorem ordinary_prefix (s : Expr) {m n : Nat} (h : m ≤ n) :
    (expandY s m).values <+: (expandY s n).values := by
  rw [← frozen_empty s m,← frozen_empty s n]
  exact frozen_prefix s _ h

theorem prefix_values_le {u v : Sequence} (h : u <+: v) : u ≤ v := by
  obtain ⟨w,rfl⟩ := h
  induction u with
  | nil =>
    cases w with
    | nil => exact le_rfl
    | cons => exact le_of_lt List.Lex.nil
  | cons a u ih =>
    rw [List.cons_append]
    rcases lt_or_eq_of_le ih with hl | he
    · exact le_of_lt (List.Lex.cons hl)
    · rw [← he]

theorem reaches_mono {s t : Expr} {m n : Nat} (h : m ≤ n)
    (hm : ¬ ExprLt (expandY s m) t) : ¬ ExprLt (expandY s n) t := by
  simp only [exprLt_iff_values_lt,not_lt] at hm ⊢
  exact hm.trans (prefix_values_le (ordinary_prefix s h))

theorem coveringN_length {s : Expr} {h y : Nat} (hs : expansionSite s.values = some (h,y))
    (t : Expr) : t.values.length ≤ (expandY s (coveringN s t)).values.length := by
  have hy := expansionSite_root_lt hs
  rw [← frozen_empty,frozen_at_site hs,frozenRow_length hs]
  let x := s.values.length-1
  let L := x-y
  have hl : 0 < L := Nat.sub_pos_of_lt hy
  have hq : (t.values.length-x+L-1)/L ≤ coveringN s t := by
    simp only [coveringN,hs]; exact le_max_right _ _
  have hb := (Nat.div_le_iff_le_mul hl).mp hq
  change t.values.length ≤ x + coveringN s t * L
  omega

theorem reaches_cover {s t : Expr} {m : Nat} (hm : ¬ ExprLt (expandY s m) t) :
    ¬ ExprLt (expandY s (coveringN s t)) t := by
  rcases le_total m (coveringN s t) with h | h
  · exact reaches_mono h hm
  cases hs : expansionSite s.values with
  | none =>
    rwa [expandY_eq_take_of_no_site s m hs,← expandY_eq_take_of_no_site s (coveringN s t) hs] at hm
  | some pair =>
    rcases pair with ⟨r,y⟩
    simp only [exprLt_iff_values_lt,not_lt] at hm ⊢
    have he := List.prefix_iff_eq_take.mp (ordinary_prefix s h)
    exact le_trans (le_of_eq (List.take_of_length_le (coveringN_length hs t)).symm)
      ((take_mono_lex hm _).trans (le_of_eq he.symm))

theorem greedy_iff_bounded (t u s : Expr) : GreedyStep t u s ↔
    ExprLt t s ∧ ∃ n, n ≤ coveringN s t ∧ expandY s n = u ∧ ¬ ExprLt u t ∧
      ∀ k, k < n → ExprLt (expandY s k) t := by
  constructor
  · rintro ⟨hl,n,rfl,hn,hm⟩
    exact ⟨hl,n,le_of_not_gt (fun h => reaches_cover hn (hm _ h)),rfl,hn,hm⟩
  · rintro ⟨hl,n,_,he,hn,hm⟩
    exact ⟨hl,n,he,hn,hm⟩

theorem greedy_iff_cover (t s : Expr) : (∃ u, GreedyStep t u s) ↔
    ExprLt t s ∧ ¬ ExprLt (expandY s (coveringN s t)) t := by
  classical
  constructor
  · rintro ⟨u,hl,n,rfl,hn,_⟩
    exact ⟨hl,reaches_cover hn⟩
  · rintro ⟨hl,hn⟩
    have he : ∃ k, ¬ ExprLt (expandY s k) t := ⟨_,hn⟩
    exact ⟨_,hl,Nat.find he,rfl,Nat.find_spec he,fun _ hk => not_not.mp (Nat.find_min he hk)⟩

theorem GreedyStep.unique {t u v s : Expr} (hu : GreedyStep t u s) (hv : GreedyStep t v s) :
    u = v := by
  obtain ⟨_,m,rfl,hm,hmi⟩ := hu
  obtain ⟨_,n,rfl,hn,hni⟩ := hv
  rcases Nat.lt_trichotomy m n with h | rfl | h
  · exact (hm (hni m h)).elim
  · rfl
  · exact (hn (hmi n h)).elim

/-- 全山核验只需扫描有限矩形。父链最多沿 j 条边。 -/
theorem subgraph_bounded (s t : Expr) : Subgraph s t ↔
    s.values.length = t.values.length ∧ ∀ r, r < maxValue s.values →
    ∀ j, j < s.values.length → ∀ p, p < j → mountainParent s.values r j = some p →
      (YesMetaZFC.BMS.ancestorChain (mountainParent t.values r) j j).contains p = true := by
  have hl (r : Nat) : Forest.Leftward (mountainParent t.values r) := fun hp => layerParent_some_lt hp
  simp only [Forest.ancestorChain_contains_iff (hl _)]
  constructor
  · intro h
    exact ⟨h.1,fun r _ j _ p _ => h.2 r j p⟩
  · rintro ⟨he,h⟩
    refine ⟨he,?_⟩
    intro r j p hp
    have hr : r < maxValue s.values := by
      by_contra! hn
      rw [mountainParent_none_of_maxValue_le s.legal hn] at hp
      contradiction
    have hj : j < s.values.length := by
      rw [← bms_parent_encode_mountain] at hp
      rw [← encode_length s]
      exact YesMetaZFC.BMS.parent_some_target_valid hp
    exact h r hr j hj p (layerParent_some_lt hp) hp

/-- 任意参数下，合格输出唯一确定所用的冻结集。 -/
theorem Accepted.injective {s : Expr} {F G : Freeze} {m : Nat}
    (hf : Accepted s m F) (hg : Accepted s m G) (he : frozen s F m = frozen s G m) : F = G := by
  cases m with
  | zero =>
    rcases hf with rfl | ⟨h,_⟩
    · rcases hg with rfl | ⟨h,_⟩
      · rfl
      · omega
    · omega
  | succ m =>
    apply ((accepted_iff_first _ _ _).mp hf).ext ((accepted_iff_first _ _ _).mp hg)
    apply Expr.ext
    have hp (H : Freeze) := List.prefix_iff_eq_take.mp (frozen_prefix s H (by omega : 1 ≤ m+1))
    rw [hp F,hp G,frozen_length,frozen_length,he]

theorem selected_iff {s : Expr} {m : Nat} {F : Freeze} : selected s m = F ↔
    Accepted s m F ∧ ∀ G, Accepted s m G → (frozen s F m).values ≤ (frozen s G m).values := by
  constructor
  · rintro rfl
    exact ⟨selected_accepted _ _,fun _ h => I_min h⟩
  · rintro ⟨hf,hmin⟩
    have hs := selected_accepted s m
    exact hs.injective hf (Expr.ext (le_antisymm (I_min hf) (hmin _ hs)))

end ZeroY.IBMS
