import R5IBLiftEmbedding

/-! 普通来源路径的中间点和参数约束。 -/
namespace ZeroY.IBMS.Lift
open Relation RankBridge StrictPath
set_option autoImplicit false

variable {D X T Z : Expr} {x p r : Sequence} {k : Nat}

theorem between (lo : p < x) (hi : x ≤ p ++ k :: r) :
    ∃ c u, x = p ++ c :: u ∧ c ≤ k := by
  have eq : x.take p.length = p := by
    apply le_antisymm
    · simpa using take_mono_lex hi p.length
    · simpa using take_mono_lex lo.le p.length
  obtain ⟨v,hv⟩ := List.prefix_iff_eq_take.mpr eq.symm
  cases v with
  | nil => simp at hv; exact (ne_of_lt lo hv).elim
  | cons c u =>
    refine ⟨c,u,hv.symm,le_of_not_gt ?_⟩
    intro bad
    rw [← hv] at hi
    exact not_lt.mpr hi (List.Lex.append_left (· < ·) (List.Lex.rel bad) p)

def Above (T D : Expr) : Prop := T.values < D.values ∧
  ∀ i, T.values.length ≤ i → i < D.values.length → 3 ≤ D.values[i]?.getD 0

def InBand (T D : Expr) (k : Nat) (X : Expr) : Prop :=
  D.values ≤ X.values ∧ X.values ≤ T.values ++ [k]

theorem InBand.front (a : Above T D) (h : InBand T D k X) :
    ∃ c u, X.values = T.values ++ c :: u ∧ c ≤ k :=
  between (lt_of_lt_of_le a.1 h.1) h.2

theorem InBand.trim (a : Above T D) (h : InBand T D k X) :
    T.values <+: (expandY X 0).values := by
  obtain ⟨c,u,eq,_⟩ := h.front a
  rw [expandY_zero]
  change T.values <+: X.values.take (X.values.length-1)
  rw [eq]
  exact List.prefix_of_prefix_length_le (List.prefix_append ..) (List.take_prefix ..)
    (by simp)

theorem first_drop {n : Nat} (hx : X.values = p ++ [k+1]) (hk : 0 < k) :
    ∃ r, (expandY X (n+1)).values = p ++ k :: r := by
  obtain ⟨h,y,hs⟩ := site_exists hx hk
  have hy := expansionSite_root_lt hs
  have le : X.values.length-1 = p.length := by simp [hx]
  have hl : p.length < (expandY X (n+1)).values.length := by
    rw [← frozen_empty,frozen_at_site hs,frozenRow_length hs,Nat.succ_mul]; omega
  have first := first_value hs (m:=n) (F:=∅) (.inl rfl) (Nat.zero_le _) _ le_rfl
  rw [if_pos rfl] at first
  change W X ∅ h y (n+1) 0 (X.values.length-1) + 1 = X.values[X.values.length-1]?.getD 0 at first
  rw [le,hx,List.getElem?_append_right le_rfl,Nat.sub_self] at first
  have val : (expandY X (n+1)).values[p.length]?.getD 0 = k := by
    rw [← frozen_empty,frozen_at_site hs]; exact Nat.succ.inj first
  have pref := ordinary_prefix X (Nat.zero_le (n+1))
  rw [expandY_zero] at pref
  change X.values.take (X.values.length-1) <+: _ at pref
  rw [le,hx,List.take_left] at pref
  have cut := take_step _ _ hl
  rw [val,← List.prefix_iff_eq_take.mp pref] at cut
  obtain ⟨r,hr⟩ := List.take_prefix (p.length+1) (expandY X (n+1)).values
  exact ⟨r,by rw [cut,List.append_assoc] at hr; exact hr.symm⟩

theorem no_root_copy (a : Above T D) (h : InBand T D k X)
    (g : GreedyStep D Z X) (hx : X.values = p ++ [3]) : Z = expandY X 0 := by
  obtain ⟨_,m,rfl,hn,minimal⟩ := g
  cases m with
  | zero => rfl
  | succ m =>
    obtain ⟨r,e⟩ := first_drop (n:=m) (k:=2) hx (by decide)
    have h₀ := (exprLt_iff_values_lt _ _).mp (minimal 0 (Nat.succ_pos m))
    have trim := h.trim a
    have te : (expandY X 0).values = p := by
      rw [expandY_zero]; change X.values.take _ = _; simp [hx]
    rw [te] at trim h₀
    rw [exprLt_iff_values_lt,not_lt,e] at hn
    obtain ⟨c,u,hd,hc⟩ := between h₀ hn
    have hi := a.2 p.length trim.length_le (by simp [hd])
    rw [hd,List.getElem?_append_right le_rfl,Nat.sub_self] at hi
    change 3 ≤ c at hi
    omega

theorem band_step (a : Above T D) (h : InBand T D k X) (g : GreedyStep D Z X) :
    InBand T D k Z ∧ (∀ p, X.values = p ++ [3] → Z = expandY X 0) := by
  have st := greedyStep_sub D Z X g
  have lt := (exprLt_iff_values_lt _ _).mp (ordinary.decrease st)
  refine ⟨⟨?_,lt.le.trans h.2⟩,fun _ => no_root_copy a h g⟩
  obtain ⟨_,_,_,hn,_⟩ := g
  exact not_lt.mp ((exprLt_iff_values_lt _ _).not.mp hn)

end ZeroY.IBMS.Lift
