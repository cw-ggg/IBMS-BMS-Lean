import R5IBRank

/-! 种子口径、空串与单列边界以及严格初段序型。 -/
namespace ZeroY.RankBridge
set_option autoImplicit false
variable {E : Expr → Nat → Expr} {D : Expr → Prop}

theorem Laws.positive_seed (L : Laws E) (s : Expr) :
    Generated E s ↔ ∃ d, 0 < d ∧ Path E s (Expr.seed d) := by
  constructor
  · rintro ⟨d, p⟩
    exact ⟨d+1, Nat.succ_pos _, p.trans (L.seed_path (Nat.le_succ _))⟩
  · rintro ⟨d, _, p⟩
    exact ⟨d, p⟩

theorem Laws.generated_take (L : Laws E) {s : Expr} (gs : Generated E s) (k : Nat) :
    Generated E (s.take k) := by
  obtain ⟨d, p⟩ := gs
  exact ⟨d, (L.path_take s k).trans p⟩

theorem Laws.generated_empty (L : Laws E) : Generated E Expr.empty :=
  L.generated_take ⟨1, .refl⟩ 0

theorem Laws.generated_singleton (L : Laws E) : Generated E ((Expr.seed 1).take 1) :=
  L.generated_take ⟨1, .refl⟩ 1

theorem Laws.rank_empty (L : Laws E) : L.rank Expr.empty = 0 := by
  letI : IsWellFounded Expr (ExpansionStep E) := ⟨L.wf⟩
  apply le_antisymm _ zero_le
  apply not_lt.mp
  intro lt
  rw [Laws.rank, IsWellFounded.rank_eq, Ordinal.lt_iSup_iff] at lt
  obtain ⟨⟨s, h⟩, _⟩ := lt
  have e : SeqLt s.values [] := L.decrease h
  generalize s.values = v at e
  cases e

private theorem lt_singleton {s : Expr} (h : ExprLt s ((Expr.seed 1).take 1)) : s = Expr.empty := by
  obtain ⟨v, legal⟩ := s
  change SeqLt v [1] at h
  apply Expr.ext
  cases h with
  | nil => rfl
  | @head a _ l _ lt => have := legal.1 a List.mem_cons_self; omega
  | tail _ h => cases h

theorem Laws.rank_singleton (L : Laws E) : L.rank ((Expr.seed 1).take 1) = 1 := by
  letI : IsWellFounded Expr (ExpansionStep E) := ⟨L.wf⟩
  apply le_antisymm
  · apply not_lt.mp
    intro lt
    rw [Laws.rank, IsWellFounded.rank_eq, Ordinal.lt_iSup_iff] at lt
    obtain ⟨⟨s, st⟩, h⟩ := lt
    have e := lt_singleton (L.decrease st)
    have l : 1 ≤ L.rank s := Order.lt_succ_iff.mp h
    rw [e, L.rank_empty] at l
    exact (not_le.mpr zero_lt_one) l
  · apply not_lt.mp
    intro h
    have h₀ := Order.lt_one_iff.mp h
    apply (ne_of_lt (show L.rank Expr.empty < L.rank ((Expr.seed 1).take 1) from ?_))
    · exact L.rank_empty.trans h₀.symm
    exact (L.lt_iff_rank L.generated_empty L.generated_singleton).mp (.nil 1 [])

theorem Laws.rank_le_of_prefix (L : Laws E) {s t : Expr} (p : s.values <+: t.values) :
    L.rank s ≤ L.rank t := by
  rcases path_cases (L.path_prefix p) with rfl | h
  · exact le_rfl
  · exact (L.rank_lt_path h).le

theorem Laws.typein_eq (L : Laws E) (dom : ∀ s, D s ↔ Generated E s) (s : Subtype D) :
    @Ordinal.typein _ (Lex D) (L.wellOrder dom) s = L.rank s.1 := by
  letI := L.wellOrder dom
  rw [← L.order_rank dom s, IsWellFounded.rank_eq_typein]

end ZeroY.RankBridge
