import R5IBOrder

/-! 由两种逐项可核证的展开条件推得全域良基性和展开秩界。 -/
namespace R5IBOrder
open ZeroY
set_option autoImplicit false

variable {A B C : Expr} {J : Expr → Nat → Expr}

def Certified (J : Expr → Nat → Expr) : Prop :=
  ∀ A m, Incl (J A m) (expandY A m) ∨ Relation.TransGen YStep (J A m) A

theorem Certified.cover (cert : Certified J) (inc : Incl A B) (st : ExpansionStep J C A) :
    ∃ D, Relation.TransGen YStep D B ∧ Incl C D := by
  obtain ⟨⟨m, rfl⟩, ne⟩ := st
  rcases cert A m with g | path
  · have pos : 0 < A.values.length := by
      apply Nat.pos_of_ne_zero
      intro e
      have len := g.1
      rw [empty_expand e, e] at len
      exact ne (Expr.ext ((List.length_eq_zero_iff.mp len).trans
        (List.length_eq_zero_iff.mp e).symm))
    obtain ⟨D, hd, f⟩ := simulate inc pos m
    exact ⟨D, hd, g.trans f⟩
  · exact simulate_path inc path

theorem Certified.accessible (cert : Certified J) (inc : Incl A B) : Acc (ExpansionStep J) A := by
  induction B using Normalization.step_wellFounded.transGen.induction generalizing A with
  | h B ih =>
    constructor
    intro C st
    obtain ⟨D, hd, f⟩ := cert.cover inc st
    exact ih D hd f

theorem Certified.wf (cert : Certified J) : WellFounded (ExpansionStep J) :=
  ⟨fun A => cert.accessible (Incl.refl A)⟩

theorem rank_lt_path (path : Relation.TransGen YStep A B) :
    Normalization.rank A < Normalization.rank B := by
  induction path with
  | single e => exact Normalization.rank_lt_step e
  | tail _ e ih => exact lt_trans ih (Normalization.rank_lt_step e)

theorem Certified.rank_le [IsWellFounded Expr (ExpansionStep J)] (cert : Certified J)
    (inc : Incl A B) : IsWellFounded.rank (ExpansionStep J) A ≤ Normalization.rank B := by
  induction B using Normalization.step_wellFounded.transGen.induction generalizing A with
  | h B ih =>
    apply not_lt.mp
    intro lt
    rw [IsWellFounded.rank_eq, Ordinal.lt_iSup_iff] at lt
    obtain ⟨⟨C, st⟩, hc⟩ := lt
    obtain ⟨D, hd, f⟩ := cert.cover inc st
    exact (not_le.mpr (lt_of_le_of_lt (ih D hd f) (rank_lt_path hd)))
      (Order.lt_succ_iff.mp hc)

theorem ordinary_rank_le (inc : Incl A B) : Normalization.rank A ≤ Normalization.rank B := by
  have cert : Certified expandY := fun _ _ => .inl (Incl.refl _)
  letI := Normalization.stepWF
  exact cert.rank_le inc

end R5IBOrder
