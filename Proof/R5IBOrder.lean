import R5IBOrderAlign
import ZeroYNormalization.Rank

/-! 任意普通展开及非空普通路径的严格模拟。 -/
namespace R5IBOrder
open ZeroY YesMetaZFC.BMS
set_option autoImplicit false

variable {A B C D : Expr}

theorem ordinary_step (pos : 0 < B.values.length) (m : Nat) : YStep (expandY B m) B := by
  refine ⟨⟨m, rfl⟩, fun e => ?_⟩
  have lt := expandY_lt B m pos
  rw [e] at lt
  exact exprLt_irrefl _ lt

theorem empty_expand (e : B.values.length = 0) (m : Nat) : expandY B m = B := by
  apply Expr.ext
  rw [expandY_values, List.length_eq_zero_iff.mp e]
  rfl

theorem step_pos (st : YStep A B) : 0 < B.values.length := by
  obtain ⟨⟨m, rfl⟩, ne⟩ := st
  exact Nat.pos_of_ne_zero (fun e => ne (empty_expand e m))

theorem path_after_step (path : YExpansionPath C D) (st : YStep C B) :
    Relation.TransGen YStep D B := by
  induction path with
  | refl => exact .single st
  | @tail middle prior m ih =>
    by_cases e : expandY middle m = middle
    · rw [e]; exact ih
    · exact .head ⟨⟨m, rfl⟩, e⟩ ih

/-- 在右侧预先作有限次对齐，每次修正都是非空普通路径。
收敛性直接来自全域普通展开良基性。 -/
theorem simulate (inc : Incl A B) (pos : 0 < A.values.length) (m : Nat) :
    ∃ D, Relation.TransGen YStep D B ∧ Incl (expandY A m) D := by
  induction B using Normalization.step_wellFounded.transGen.induction with
  | h B ih =>
    have posB : 0 < B.values.length := inc.1 ▸ pos
    have h := (incl_iff A B).mp inc
    cases site : maximalParentRow (encode A).raw with
    | none =>
      refine ⟨expandY B 0, .single (ordinary_step posB 0), ?_⟩
      rw [expandY_eq_take_of_no_site A m ((expansionSite_none_iff A).mpr site),
        expandY_zero, inc.1, incl_iff, encode_take, encode_take]
      exact h.take _
    | some r =>
      obtain ⟨u⟩ := exists_expansionContext_of_maximalParentRow_eq_some site
      obtain ⟨v, le⟩ := h.context u
      by_cases ok : u.maximalRow = v.maximalRow ∧ u.parentColumn = v.parentColumn
      · refine ⟨expandY B m, .single (ordinary_step posB m), ?_⟩
        rw [incl_iff, encode_expandY, encode_expandY]
        exact h.aligned u v ok.1 ok.2 m
      · let T := (expandY B 1).take B.values.length
        have path : Relation.TransGen YStep T B :=
          path_after_step (yPath_take _ _) (ordinary_step posB 1)
        have hT : Incl A T := by
          unfold T
          rw [incl_iff, encode_take, encode_expandY, ← encode_length B]
          exact h.adjust u v le ok
        obtain ⟨D, hd, g⟩ := ih T path hT
        exact ⟨D, hd.trans path, g⟩

theorem simulate_path (inc : Incl A B) (path : Relation.TransGen YStep C A) :
    ∃ D, Relation.TransGen YStep D B ∧ Incl C D := by
  induction path generalizing B with
  | single st =>
    have pos := step_pos st
    obtain ⟨⟨m, rfl⟩, _⟩ := st
    exact simulate inc pos m
  | tail _ st ih =>
    have pos := step_pos st
    obtain ⟨⟨m, rfl⟩, _⟩ := st
    obtain ⟨D, hd, g⟩ := simulate inc pos m
    obtain ⟨E, he, f⟩ := ih g
    exact ⟨E, he.trans hd, f⟩

end R5IBOrder
