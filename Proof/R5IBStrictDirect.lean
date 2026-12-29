import R5IBCorePrefix
import R5IBStrictBarrier

/-! 直接对确定选择展开证明前缀屏障，进而刻画各自的全部闭初段。 -/
namespace ZeroY.IBMS.Strict
set_option autoImplicit false

/-- 包含高度零种子的上游约定与只取正高度、再取全部有限参数串等价。 -/
theorem direct_positive_seed (s : Expr) : IGenerated s ↔
    ∃ n, 0 < n ∧ ∃ ks : List Nat, ks.foldl I (Expr.seed n) = s := by
  constructor
  · intro g
    induction g with
    | seed n =>
      cases n with
      | zero => exact ⟨1, by decide, [1], I_seed_succ_one 0⟩
      | succ n => exact ⟨n+1, Nat.succ_pos _, [], rfl⟩
    | expand _ k ih =>
      obtain ⟨n, hn, ks, rfl⟩ := ih
      exact ⟨n, hn, ks ++ [k], by rw [List.foldl_append]; rfl⟩
  · rintro ⟨n, _, ks, rfl⟩
    induction ks using List.reverseRecOn with
    | nil => exact .seed n
    | append_singleton _ k ih =>
      rw [List.foldl_append]
      exact .expand ih k

theorem direct_barrier {s : Expr} (g : IGenerated s) : Barrier s := by
  induction g with
  | seed n => exact seed_barrier n
  | expand _ k ih =>
    refine ih.next k (I_front _ k) ?_ (fun h => I_eq_of_site_le_one h.site k)
    rintro n rfl
    exact I_seed n k

theorem direct_seed3_two : I (Expr.seed 3) 2 = upper := (I_seed 3 2).trans seed3_two

theorem upper_direct : IGenerated upper := by
  rw [← direct_seed3_two]
  exact .expand (.seed 3) 2

theorem direct_of_path {s : Expr} (g : YExpansionPath upper s) : IGenerated s := by
  induction g with
  | refl => exact upper_direct
  | tail p k ih =>
    rw [← I_eq_of_site_le_one (path_twoRows p).site]
    exact .expand ih k

theorem direct_cut {s : Expr} (le : Below s) : IGenerated s ↔ YExpansionPath upper s :=
  ⟨fun g => (direct_barrier g).path le, direct_of_path⟩

theorem same_domain {s : Expr} (le : Below s) : IGenerated s ↔ YGenerated s :=
  (direct_cut le).trans (ordinary_cut le).symm

theorem same_run {s : Expr} (h : TwoRows s) (ks : List Nat) :
    ks.foldl I s = ks.foldl expandY s := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons, List.foldl_cons, I_eq_of_site_le_one h.site k]
    exact ih (h.expand k)

theorem direct_cut_runs {s : Expr} (le : Below s) :
    IGenerated s ↔ ∃ ks : List Nat, ks.foldl I upper = s := by
  rw [direct_cut le]
  constructor
  · intro p
    clear le
    induction p with
    | refl => exact ⟨[], rfl⟩
    | tail p k ih =>
      obtain ⟨ks, e⟩ := ih
      exact ⟨ks ++ [k], by rw [List.foldl_append, e]; exact I_eq_of_site_le_one (path_twoRows p).site k⟩
  · rintro ⟨ks, rfl⟩
    rw [same_run upper_twoRows]
    exact yPath_run _ _

theorem direct_run : steps.foldl I upper = lower :=
  (same_run upper_twoRows steps).trans ordinary_run

theorem lower_direct : IGenerated lower := direct_of_path lower_path

theorem both_runs :
    (2 :: steps).foldl I (Expr.seed 3) = lower ∧
    (2 :: steps).foldl expandY (Expr.seed 3) = lower := by
  rw [List.foldl_cons, List.foldl_cons, direct_seed3_two, seed3_two]
  exact ⟨direct_run, ordinary_run⟩

end ZeroY.IBMS.Strict
