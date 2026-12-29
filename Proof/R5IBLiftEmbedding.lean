import R5IBPathBase

/-! §3 所需的有限保序赋值。中间标签可以是任意合法串。 -/
namespace ZeroY.IBMS.Lift
open RankBridge
set_option autoImplicit false

variable {x p y : Expr}

/-- 在合法串中，附 1 给出直接后继。 -/
private theorem below_one {v u : Sequence} (pos : ∀ a ∈ v, 0 < a)
    (lt : v < u ++ [1]) : v ≤ u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact le_rfl
    | cons a v =>
      have ha := pos a List.mem_cons_self
      change List.Lex (· < ·) (a :: v) [1] at lt
      cases lt with
      | rel h => omega
      | cons h => cases h
  | cons a u ih =>
    cases v with
    | nil => exact prefix_values_le List.nil_prefix
    | cons b v =>
      change List.Lex (· < ·) (b :: v) (a :: (u ++ [1])) at lt
      cases lt with
      | rel h => exact le_of_lt (List.Lex.rel h)
      | cons h =>
        rcases lt_or_eq_of_le (ih (fun c hc => pos c (List.mem_cons_of_mem _ hc)) h) with h' | e
        · exact le_of_lt (List.Lex.cons h')
        · rw [e]

theorem last_one (none : expansionSite y.values = none) (ne : y.values ≠ []) :
    y.values = y.values.take (y.values.length-1) ++ [1] := by
  have hl := List.length_pos_iff.mpr ne
  have hv := (legal_layerAfter_parent_none_iff y.legal 0 (column := y.values.length-1)
    (by rw [layerAfter_length]; change y.values.length-1 < y.values.length; omega)).mp ((site_none y).mp none)
  change y.values[y.values.length-1]?.getD 0 = 1 at hv
  have eq := StrictPath.take_step y.values (y.values.length-1) (by omega)
  rwa [Nat.sub_add_cancel hl,List.take_length,hv] at eq

theorem length_step {h j : Nat} (site : expansionSite y.values = some (h,j)) (n : Nat) :
    (expandY y n).values.length < (expandY y (n+1)).values.length := by
  have := expansionSite_root_lt site
  rw [← frozen_empty,← frozen_empty y (n+1),frozen_at_site site,frozen_at_site site,
    frozenRow_length site,frozenRow_length site,Nat.succ_mul]
  omega

theorem rank_step {h j : Nat} (site : expansionSite y.values = some (h,j)) (n : Nat) :
    Normalization.rank (expandY y n) < Normalization.rank (expandY y (n+1)) := by
  apply ordinary.rank_lt_path
  apply (path_cases (ordinary.path_prefix (ordinary_prefix y (Nat.le_succ n)))).resolve_left
  intro eq
  have lt := length_step site n
  rw [eq] at lt
  exact lt_irrefl _ lt

theorem i_rank_step {h j : Nat} (site : expansionSite y.values = some (h,j)) (n : Nat) :
    rank (I y n) < rank (I y (n+1)) := by
  apply laws.rank_lt_path
  apply (path_cases (laws.path_prefix (I_prefix y (Nat.le_succ n)))).resolve_left
  intro eq
  have lt := length_step site n
  rw [← I_length,← I_length y (n+1),eq] at lt
  exact lt_irrefl _ lt

/-- 夹着非标准串的任意两个标准串，秩差能容纳任意有限步。 -/
theorem gap (gp : IGenerated p) (nx : ¬ IGenerated x) (gy : IGenerated y)
    (px : ExprLt p x) (xy : ExprLt x y) (n : Nat) : rank p + n < rank y := by
  induction n generalizing y with
  | zero => simpa using (generated_lt_iff gp gy).mp (exprLt_trans px xy)
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one]
    have lt := ih gy xy
    rw [rank_eq y,Ordinal.lt_iSup_iff] at lt
    obtain ⟨⟨z,st⟩,hb⟩ := lt
    have le : rank p + n ≤ rank z := Order.lt_succ_iff.mp hb
    have zy := rank_lt_step st
    obtain ⟨⟨m,rfl⟩,_⟩ := st
    have ne : y.values ≠ [] := by
      intro e
      have bad := (exprLt_iff_values_lt _ _).mp xy
      rw [e] at bad
      exact (not_lt.mpr (prefix_values_le List.nil_prefix)) bad
    cases hs : expansionSite y.values with
    | some pair =>
      obtain ⟨h,j⟩ := pair
      have child : IStep (I y (m+1)) y := by
        refine ⟨⟨_,rfl⟩, fun e => ?_⟩
        have dec := I_lt y (m+1) (List.length_pos_iff.mpr ne)
        exact exprLt_irrefl _ (e ▸ dec)
      exact lt_of_le_of_lt (Order.succ_le_iff.mpr (lt_of_le_of_lt le (i_rank_step hs m)))
        (rank_lt_step child)
    | none =>
      have ge : IGenerated (I y m) := .expand gy m
      have hx : x.values ≤ (I y m).values := by
        rw [I_eq_of_site_le_one (s := y) (fun _ _ he => by rw [hs] at he; contradiction),
          expandY_eq_take_of_no_site y m hs]
        apply below_one x.legal.1
        change x.values < y.values.take (y.values.length-1) ++ [1]
        rw [← last_one hs ne]
        exact (exprLt_iff_values_lt _ _).mp xy
      have ex : x.values ≠ (I y m).values := fun e => nx ((Expr.ext e).symm ▸ ge)
      exact lt_of_le_of_lt (Order.succ_le_iff.mpr (ih ge
        ((exprLt_iff_values_lt _ _).mpr (lt_of_le_of_ne hx ex)))) zy

open scoped Classical in
private theorem floor_exists (S : Finset Expr) (q : Expr) :
    ∃ p ∈ insert Expr.empty S, IGenerated p ∧ p.values ≤ q.values ∧
      ∀ z ∈ insert Expr.empty S, IGenerated z → z.values ≤ q.values → rank z ≤ rank p := by
  let A := (insert Expr.empty S).filter (fun t => IGenerated t ∧ t.values ≤ q.values)
  have emp : Expr.empty ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,
    (generated_iff _).mpr laws.generated_empty,prefix_values_le List.nil_prefix⟩
  obtain ⟨p,hp,high⟩ := Finset.exists_max_image A rank ⟨_,emp⟩
  obtain ⟨h,g,l⟩ := Finset.mem_filter.mp hp
  exact ⟨p,h,g,l,fun z hz gz lz => high z (Finset.mem_filter.mpr ⟨hz,gz,lz⟩)⟩

/-- 只需固定不超过 β 的标准秩。截断让超过原标签最高秩的部分也有统一有限界。 -/
theorem finite_embedding (S : Finset Expr) (β : Ordinal.{0}) :
    ∃ e : Expr → Ordinal.{0},
      (∀ x ∈ S, ∀ y ∈ S, ExprLt x y → e x < e y) ∧
      (∀ x, IGenerated x → rank x ≤ β → e x = rank x) ∧
      (∀ x, e x ≤ β + S.card) ∧
      (Expr.empty ∈ S → ∀ x, e x = 0 → x = Expr.empty) := by
  classical
  choose f hf using floor_exists S
  let count := fun q : Expr => (S.filter (fun z => z.values ≤ q.values)).card
  let base := fun q : Expr => if IGenerated q then rank q else rank (f q) + (count q : Ordinal)
  let e := fun q : Expr => min (base q) (β + (count q : Ordinal))
  refine ⟨e,?_,?_,?_,?_⟩
  · intro x xs y ys xy
    have lt := (exprLt_iff_values_lt _ _).mp xy
    have cnt : count x < count y := by
      apply Finset.card_lt_card
      refine ⟨fun z hz => ?_,fun sub => ?_⟩
      · obtain ⟨zs,le⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨zs,le.trans lt.le⟩
      · exact (not_le.mpr lt) (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨ys,le_rfl⟩))).2
    have cc : (count x : Ordinal) < count y := Nat.cast_lt.mpr cnt
    apply min_lt_min _ (add_lt_add_right cc β)
    by_cases gx : IGenerated x
    · by_cases gy : IGenerated y
      · simpa only [base,if_pos gx,if_pos gy] using (generated_lt_iff gx gy).mp xy
      have le := (hf y).2.2.2 x (Finset.mem_insert_of_mem xs) gx lt.le
      simp only [base,if_pos gx,if_neg gy]
      exact lt_of_le_of_lt (le_add_right le) (add_lt_add_right cc _)
    · obtain ⟨fx,gf,hx,_⟩ := hf x
      by_cases gy : IGenerated y
      · have fxlt : ExprLt (f x) x := (exprLt_iff_values_lt _ _).mpr
          (lt_of_le_of_ne hx (fun e => gx (Expr.ext e ▸ gf)))
        simpa only [base,if_neg gx,if_pos gy] using gap gf gx gy fxlt xy (count x)
      · have le := (hf y).2.2.2 _ fx gf (hx.trans lt.le)
        simpa only [base,if_neg gx,if_neg gy] using add_lt_add_of_le_of_lt le cc
  · intro x gx h
    simp only [e,base,if_pos gx,min_eq_left (le_add_right h)]
  · intro x
    exact (min_le_right ..).trans (add_le_add_right (Nat.cast_le.mpr (Finset.card_filter_le ..)) _)

  · intro emp x eq
    have c : (0 : Ordinal.{0}) < count x := by
      rw [← Nat.cast_zero, Nat.cast_lt]
      exact
        (Finset.card_pos.mpr ⟨Expr.empty,Finset.mem_filter.mpr ⟨emp,prefix_values_le List.nil_prefix⟩⟩)
    by_contra ne
    apply (ne_of_gt (show 0 < e x from ?_)) eq
    apply lt_min _ (lt_of_lt_of_le c (le_add_left le_rfl))
    by_cases hx : IGenerated x
    · have ge := (generated_iff _).mpr laws.generated_empty
      have lt : ExprLt Expr.empty x := (exprLt_iff_values_lt _ _).mpr
        (lt_of_le_of_ne (prefix_values_le List.nil_prefix) (fun h => ne (Expr.ext h).symm))
      have h := (generated_lt_iff ge hx).mp lt
      rw [show rank Expr.empty = 0 from laws.rank_empty] at h
      simpa [base,hx] using h
    · simp only [base,if_neg hx]
      exact lt_of_lt_of_le c (le_add_left le_rfl)

end ZeroY.IBMS.Lift
