import R5IBStrictNative

/-! 两侧种子共用的前缀屏障。只要求保留去尾前缀，且种子、两行输入按普通规则展开。 -/

namespace ZeroY.IBMS.Strict
set_option autoImplicit false

/-- 从 136 到 1353 的全部参数，0 表示删尾。 -/
def steps : List Nat := [2,1,0,0,1,1,0,0,1,0]

theorem ordinary_run : steps.foldl expandY upper = lower := by
  apply Expr.ext
  decide +kernel

theorem yPath_run (s : Expr) (ks : List Nat) : YExpansionPath s (ks.foldl expandY s) := by
  induction ks generalizing s with
  | nil => exact .refl _
  | cons k ks ih => exact (YExpansionPath.single s k).trans (ih _)

theorem lower_path : YExpansionPath upper lower :=
  ordinary_run ▸ yPath_run upper steps

theorem upper_generated : YGenerated upper := by
  rw [← seed3_two]
  exact .expand (.seed 3) 2

theorem lower_generated : YGenerated lower := yGenerated_of_path upper_generated lower_path

/-- 闭初段条件。全合法串上只使用原生严格字典序。 -/
def Below (s : Expr) : Prop := ¬ ExprLt upper s

def Barrier (s : Expr) : Prop :=
  YExpansionPath upper s ∨ upper.values <+: s.values ∨
    ∃ n, 3 ≤ n ∧ (Expr.seed n).values <+: s.values

theorem seed2_path : YExpansionPath upper (Expr.seed 2) := by
  have e : upper.take 2 = Expr.seed 2 := by apply Expr.ext; rfl
  exact e ▸ yPath_take upper 2

theorem seed_barrier (n : Nat) : Barrier (Expr.seed n) := by
  by_cases h : 3 ≤ n
  · exact .inr (.inr ⟨n, h, List.prefix_rfl⟩)
  left
  have h1 := seed2_path.tail 1
  rw [expandY_seed_succ_one 1] at h1
  have h0 := h1.tail 1
  rw [expandY_seed_succ_one 0] at h0
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact seed2_path

private theorem seed3_barrier (k : Nat) : Barrier (expandY (Expr.seed 3) k) := by
  match k with
  | 0 =>
    rw [expandY_zero]
    exact .inl (yPath_take upper 1)
  | 1 =>
    rw [expandY_seed_succ_one 2]
    exact .inl seed2_path
  | k+2 =>
    have p := expandY_prefix (Expr.seed 3) (show 2 ≤ k + 2 by omega)
    rw [seed3_two] at p
    exact .inr (.inl p)

private theorem high_seed_barrier (n : Nat) (hn : 3 ≤ n) (k : Nat) :
    Barrier (expandY (Expr.seed n) k) := by
  by_cases e : n = 3
  · subst n; exact seed3_barrier _
  cases k with
  | zero =>
    rw [expandY_zero]
    exact .inl (yPath_take upper 1)
  | succ j =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have p := expandY_prefix (Expr.seed (m+1)) (show 1 ≤ j+1 by omega)
    rw [expandY_seed_succ_one] at p
    exact .inr (.inr ⟨m, by omega, p⟩)

private theorem retain {a s t : Expr} (p : a.values <+: s.values) (ne : a ≠ s)
    (front : s.values.take (s.values.length - 1) <+: t.values) : a.values <+: t.values := by
  have b := p.length_le
  have d : a.values.length ≠ s.values.length := fun eq => ne (Expr.ext (p.eq_of_length eq))
  have q := p.take (s.values.length - 1)
  rw [List.take_of_length_le (by omega : a.values.length ≤ s.values.length - 1)] at q
  exact q.trans front

theorem Barrier.next {s t : Expr} (b : Barrier s) (k : Nat)
    (front : s.values.take (s.values.length - 1) <+: t.values)
    (seed : ∀ n, s = Expr.seed n → t = expandY s k)
    (two : TwoRows s → t = expandY s k) : Barrier t := by
  rcases b with path | p | ⟨n, hn, p⟩
  · rw [two (path_twoRows path)]
    exact .inl (path.tail k)
  · by_cases e : upper = s
    · subst s
      rw [two upper_twoRows]
      exact .inl (.single _ _)
    exact .inr (.inl (retain p e front))
  · by_cases e : Expr.seed n = s
    · rw [seed n e.symm, ← e]
      exact high_seed_barrier n hn k
    exact .inr (.inr ⟨n, hn, retain p e front⟩)

theorem Barrier.path {s : Expr} (b : Barrier s) (le : Below s) : YExpansionPath upper s := by
  rcases b with path | ⟨w, hw⟩ | ⟨n, hn, w, hw⟩
  · exact path
  · cases w with
    | nil =>
      rw [List.append_nil] at hw
      rw [← Expr.ext hw]
      exact .refl _
    | cons a w =>
      exfalso
      apply le
      unfold ExprLt
      rw [← hw]
      exact .tail 1 (.tail 3 (.tail 6 (.nil _ _)))
  · exfalso
    apply le
    unfold ExprLt
    rw [← hw]
    exact .tail 1 (.head (show 3 < n + 1 by omega))

theorem ordinary_barrier {s : Expr} (g : YGenerated s) : Barrier s := by
  induction g with
  | seed n => exact seed_barrier n
  | expand _ k ih => exact ih.next k (expandY_front _ k) (fun _ _ => rfl) (fun _ => rfl)

theorem ordinary_cut {s : Expr} (le : Below s) : YGenerated s ↔ YExpansionPath upper s :=
  ⟨fun g => (ordinary_barrier g).path le, yGenerated_of_path upper_generated⟩

end ZeroY.IBMS.Strict
