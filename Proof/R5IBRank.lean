import ZeroYNormalization.Rank

/-! 由局部前缀性质把任意 0-Y 展开的生成域字典秩还原为一步展开秩。 -/
namespace ZeroY.RankBridge
open Relation
set_option autoImplicit false

abbrev Path (E : Expr → Nat → Expr) := ReflTransGen (ExpansionStep E)

def Generated (E : Expr → Nat → Expr) (s : Expr) : Prop :=
  ∃ d, Path E s (Expr.seed d)

def Lex (D : Expr → Prop) (s t : Subtype D) : Prop := ExprLt s.1 t.1

def Siblings (E : Expr → Nat → Expr) : Prop := ∀ s m n,
  (E s m).values <+: (E s n).values ∨ (E s n).values <+: (E s m).values

structure Laws (E : Expr → Nat → Expr) : Prop where
  wf : WellFounded (ExpansionStep E)
  decrease : ∀ ⦃s t⦄, ExpansionStep E s t → ExprLt s t
  zero : ∀ s, E s 0 = s.take (s.values.length - 1)
  siblings : Siblings E
  seed : ∀ d, E (Expr.seed (d + 1)) 1 = Expr.seed d

variable {E : Expr → Nat → Expr} {s t u : Expr} {D : Expr → Prop}

theorem siblings_of_mono (h : ∀ s, ∀ {m n : Nat}, m ≤ n → (E s m).values <+: (E s n).values) :
    Siblings E := by
  intro s m n
  exact (le_total m n).imp (h s) (h s)

theorem path_expand (E : Expr → Nat → Expr) (s : Expr) (m : Nat) : Path E (E s m) s := by
  by_cases eq : E s m = s
  · rw [eq]
  · exact .single ⟨⟨m, rfl⟩, eq⟩

theorem generated_of_path (seed : ∀ d, D (Expr.seed d))
    (closed : ∀ {s}, D s → ∀ m, D (E s m)) (g : Generated E t) : D t := by
  obtain ⟨d, p⟩ := g
  suffices ∀ {u}, Path E t u → D u → D t from this p (seed d)
  intro u h
  induction h with
  | refl => exact id
  | tail _ st ih =>
    obtain ⟨⟨m, rfl⟩, _⟩ := st
    exact fun hu => ih (closed hu m)

theorem Generated.expand (g : Generated E s) (m : Nat) : Generated E (E s m) := by
  obtain ⟨d, p⟩ := g
  exact ⟨d, (path_expand E s m).trans p⟩

theorem Laws.path_take (L : Laws E) (s : Expr) (k : Nat) : Path E (s.take k) s := by
  induction s using L.wf.induction with
  | h s ih =>
    by_cases h : s.values.length ≤ k
    · rw [expr_take_of_length_le _ _ h]
    let t := s.take (s.values.length - 1)
    have st : ExpansionStep E t s := by
      refine ⟨⟨0, L.zero s⟩, fun e => ?_⟩
      have len := congrArg (fun v : Expr => v.values.length) e
      simp only [t, Expr.take, List.length_take] at len
      omega
    have p := ih t st
    have tk : t.take k = s.take k := by
      unfold t
      rw [expr_take_take, Nat.min_eq_left (by omega : k ≤ s.values.length - 1)]
    rw [tk] at p
    exact p.tail st

theorem Laws.path_prefix (L : Laws E) (h : s.values <+: t.values) : Path E s t := by
  have e : s = t.take s.values.length := Expr.ext (List.prefix_iff_eq_take.mp h)
  exact e.symm ▸ L.path_take t s.values.length

/-- 同一根下任意两条有限路径的终点按可达性可比。 -/
theorem Laws.compare_below (L : Laws E) (a : Path E s u) (b : Path E t u) :
    Path E s t ∨ Path E t s := by
  induction u using L.wf.induction with
  | h u ih =>
    rcases a.cases_tail with rfl | ⟨v, av, vu⟩
    · exact .inr b
    rcases b.cases_tail with rfl | ⟨w, bw, wu⟩
    · exact .inl a
    obtain ⟨m, rfl⟩ := vu.1
    obtain ⟨n, rfl⟩ := wu.1
    rcases L.siblings u m n with p | p
    · exact ih _ wu (av.trans (L.path_prefix p)) bw
    · exact ih _ vu av (bw.trans (L.path_prefix p))

theorem Laws.seed_path (L : Laws E) {m n : Nat} (h : m ≤ n) :
    Path E (Expr.seed m) (Expr.seed n) := by
  induction n, h using Nat.le_induction with
  | base => exact .refl
  | succ n _ ih =>
    have p := path_expand E (Expr.seed (n+1)) 1
    rw [L.seed] at p
    exact ih.trans p

theorem Laws.compare (L : Laws E) (gs : Generated E s) (gt : Generated E t) :
    Path E s t ∨ Path E t s := by
  obtain ⟨m, a⟩ := gs
  obtain ⟨n, b⟩ := gt
  exact L.compare_below (a.trans (L.seed_path (le_max_left m n)))
    (b.trans (L.seed_path (le_max_right m n)))

theorem Laws.path_lt (L : Laws E) (h : TransGen (ExpansionStep E) s t) : ExprLt s t := by
  induction h with
  | single e => exact L.decrease e
  | tail _ e ih => exact exprLt_trans ih (L.decrease e)

theorem path_cases (p : Path E s t) : s = t ∨ TransGen (ExpansionStep E) s t := by
  induction p with
  | refl => exact .inl rfl
  | tail _ st ih =>
    rcases ih with rfl | q
    · exact .inr (.single st)
    · exact .inr (.tail q st)

theorem Laws.lt_iff_path (L : Laws E) (gs : Generated E s) (gt : Generated E t) :
    ExprLt s t ↔ TransGen (ExpansionStep E) s t := by
  refine ⟨fun h => ?_, L.path_lt⟩
  have ne : s ≠ t := fun e => exprLt_irrefl t (e ▸ h)
  rcases L.compare gs gt with p | p
  · exact (path_cases p).resolve_left ne
  · exact False.elim (exprLt_irrefl s
      (exprLt_trans h (L.path_lt ((path_cases p).resolve_left ne.symm))))

noncomputable def Laws.rank (L : Laws E) : Expr → Ordinal.{0} :=
  @IsWellFounded.rank Expr (ExpansionStep E) ⟨L.wf⟩

theorem Laws.rank_lt_path (L : Laws E) (p : TransGen (ExpansionStep E) s t) :
    L.rank s < L.rank t := by
  letI : IsWellFounded Expr (ExpansionStep E) := ⟨L.wf⟩
  induction p with
  | single e => exact IsWellFounded.rank_lt_of_rel e
  | tail _ e ih => exact lt_trans ih (IsWellFounded.rank_lt_of_rel e)

theorem Laws.lt_iff_rank (L : Laws E) (gs : Generated E s) (gt : Generated E t) :
    ExprLt s t ↔ L.rank s < L.rank t := by
  refine ⟨fun h => L.rank_lt_path ((L.lt_iff_path gs gt).mp h), fun h => ?_⟩
  rcases exprLt_trichotomy s t with e | l | g
  · exact False.elim ((ne_of_lt h) (congrArg L.rank e))
  · exact l
  · exact False.elim ((not_lt.mpr h.le) (L.rank_lt_path ((L.lt_iff_path gt gs).mp g)))

theorem Laws.wellOrder (L : Laws E) (dom : ∀ s, D s ↔ Generated E s) :
    IsWellOrder (Subtype D) (Lex D) where
  wf := Subrelation.wf (fun {s t : Subtype D} h =>
    (L.lt_iff_rank ((dom _).mp s.2) ((dom _).mp t.2)).mp h)
    (InvImage.wf (fun s : Subtype D => L.rank s.1) Ordinal.lt_wf)
  trichotomous s t hn hm := by
    rcases exprLt_trichotomy s.1 t.1 with e | l | g
    · exact Subtype.ext e
    · exact False.elim (hn l)
    · exact False.elim (hm g)

/-- 沿用原生生成谓词，只需将其归纳定义与种子路径对接。 -/
theorem Laws.order_rank (L : Laws E) (dom : ∀ s, D s ↔ Generated E s) (s : Subtype D) :
    @IsWellFounded.rank _ (Lex D) ⟨(L.wellOrder dom).wf⟩ s = L.rank s.1 := by
  letI := L.wellOrder dom
  letI : IsWellFounded Expr (ExpansionStep E) := ⟨L.wf⟩
  induction s using (L.wellOrder dom).wf.induction with
  | h s ih =>
    have gs := (dom _).mp s.2
    apply le_antisymm
    · apply not_lt.mp
      intro lt
      rw [IsWellFounded.rank_eq, Ordinal.lt_iSup_iff] at lt
      obtain ⟨⟨t, st⟩, ht⟩ := lt
      have l := (L.lt_iff_rank ((dom _).mp t.2) gs).mp st
      rw [← ih t st] at l
      exact (not_le.mpr l) (Order.lt_succ_iff.mp ht)
    · apply not_lt.mp
      intro lt
      rw [Laws.rank, IsWellFounded.rank_eq (ExpansionStep E), Ordinal.lt_iSup_iff] at lt
      obtain ⟨⟨t, st⟩, ht⟩ := lt
      have gt : D t := by
        obtain ⟨⟨k, rfl⟩, _⟩ := st
        exact (dom _).mpr (gs.expand k)
      let u : Subtype D := ⟨t, gt⟩
      have us : Lex D u s := L.decrease st
      have l := IsWellFounded.rank_lt_of_rel us
      rw [ih u us] at l
      exact (not_le.mpr l) (Order.lt_succ_iff.mp ht)

theorem Laws.generated_order_rank (L : Laws E) (s : Subtype (Generated E)) :
    @IsWellFounded.rank _ (Lex (Generated E)) ⟨(L.wellOrder (fun _ => Iff.rfl)).wf⟩ s =
      L.rank s.1 := L.order_rank (fun _ => Iff.rfl) s

end ZeroY.RankBridge
