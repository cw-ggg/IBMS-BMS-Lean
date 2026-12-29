import R5IBAscent
import R5IBPriceRank

/-! 提升后的每一步都跨过至少一个 ω 长的区间。原串在同一普通下降树内时还可反射路径。 -/
namespace ZeroY.IBMS.Ascent
open Branch Gap Tree RankBridge Relation Ordinal
open scoped Ordinal
set_option autoImplicit false
variable {A D X s : Expr} {o : Ordinal.{0}}

theorem active (hs : Base s) (put : Put s (L A) X) (pos : 0 < A.values.length) :
    ∃ h y, expansionSite X.values = some (h,y) := by
  cases site : expansionSite X.values with
  | some z => exact ⟨_,_,rfl⟩
  | none =>
    have e := (site_none X).mp site
    change P X.values 0 (X.values.length-1) = none at e
    rw [last put pos,lift_parent hs put 0 (by omega)] at e
    unfold moved at e
    split at e <;> simp at e

theorem between {h y : Nat} (ec : expansionSite X.values = some (h,y))
    (lt : o < Normalization.rank X) : ∃ b, o < b ∧ b < Normalization.rank X := by
  have hl := expansionSite_root_lt ec
  obtain ⟨c,_⟩ := site_context ec
  rw [Normalization.rank_eq,Ordinal.lt_iSup_iff] at lt
  obtain ⟨⟨_,⟨⟨k,rfl⟩,_⟩⟩,le⟩ := lt
  have ltlen : (expandY X k).values.length < (expandY X (k+1)).values.length := by
    rw [expandY_length,expandY_length,c.length_expand,c.length_expand,Nat.succ_mul (k+1)]
    have := c.blockLength_pos
    omega
  have steps : TransGen YStep (expandY X k) (expandY X (k+1)) :=
    (path_cases (ordinary.path_prefix (ordinary_prefix X (Nat.le_succ k)))).resolve_left
      (fun eq => (ne_of_lt ltlen) (congrArg (fun t => t.values.length) eq))
  exact ⟨_,lt_of_le_of_lt (Order.lt_succ_iff.mp le) (R5IBOrder.rank_lt_path steps),
    Normalization.rank_lt_step (expandY_step (by omega) _)⟩

theorem gap {h y : Nat} (ec : expansionSite X.values = some (h,y)) (lt : o < Normalization.rank X) :
    o + ω ≤ Normalization.rank X := by
  have step (n : Nat) : o + (n : Ordinal) < Normalization.rank X := by
    induction n with
    | zero => simpa using lt
    | succ n ih =>
      obtain ⟨b,e,f⟩ := between ec ih
      rw [Nat.cast_add_one,← add_assoc]
      exact lt_of_le_of_lt (Order.succ_le_iff.mpr e) f
  rw [← Ordinal.iSup_natCast,(isNormal_add_right o).map_iSup bddAbove_of_small]
  exact ciSup_le fun i => (step i).le

theorem spacing (hs : Base s) (p : TransGen YStep D A) :
    Normalization.rank (liftAt s hs D) + ω ≤ Normalization.rank (liftAt s hs A) := by
  have pos : 0 < A.values.length := by
    cases p with
    | single e => exact R5IBOrder.step_pos e
    | tail _ e => exact R5IBOrder.step_pos e
  obtain ⟨h,y,ec⟩ := active hs (X:=liftAt s hs A) rfl pos
  exact gap ec (rank_lt hs p)

theorem bound (hs : Base s) (A : Expr) :
    Normalization.rank s + ω * Normalization.rank A ≤ Normalization.rank (liftAt s hs A) := by
  induction A using Normalization.step_wellFounded.induction with
  | h A ih =>
    by_cases pos : 0 < A.values.length
    · letI : Nonempty {D // YStep D A} := ⟨_,expandY_step pos 0⟩
      rw [Normalization.rank_eq A,(isNormal_mul_right omega0_pos).map_iSup bddAbove_of_small,
        (isNormal_add_right _).map_iSup bddAbove_of_small]
      apply ciSup_le
      rintro ⟨D,st⟩
      dsimp only
      rw [Ordinal.mul_succ,← add_assoc]
      exact le_trans (add_le_add_left (ih D st) _) (spacing hs (.single st))
    · have e : A = Expr.empty := Expr.ext (List.length_eq_zero_iff.mp (by omega))
      have z : Normalization.rank A = 0 := e ▸ ordinary.rank_empty
      rw [z,mul_zero,add_zero]
      exact ordinary.rank_le_of_prefix (s:=s) (t:=liftAt s hs A) ⟨_,rfl⟩

/-- 允许两个原串只是在同一棵普通下降树中，提升后的串无需标准。 -/
theorem reflect (hs : Base s) (p : Path expandY D X) (q : Path expandY A X) :
    TransGen YStep D A ↔ Normalization.rank (liftAt s hs D) < Normalization.rank (liftAt s hs A) := by
  refine ⟨rank_lt hs,fun e => ?_⟩
  rcases ordinary.compare_below p q with l|g
  · exact (path_cases l).resolve_left (fun h => e.ne (congrArg (fun t => Normalization.rank (liftAt s hs t)) h))
  · exact False.elim (e.not_ge (Price.path_le (path hs g)))

theorem rank_iff (hs : Base s) (gd : YGenerated D) (ga : YGenerated A) :
    Normalization.rank (liftAt s hs D) < Normalization.rank (liftAt s hs A) ↔ ExprLt D A := by
  rw [ordinary_lt_iff_path gd ga]
  refine ⟨fun lt => ?_,rank_lt hs⟩
  rcases ordinary.compare ((ordinary_domain D).mp gd) ((ordinary_domain A).mp ga) with l|g
  · exact (reflect hs l .refl).mpr lt
  · exact False.elim (lt.not_ge (Price.path_le (path hs g)))

theorem path_iff (hs : Base s) (gd : YGenerated D) (ga : YGenerated A) :
    TransGen YStep (liftAt s hs D) (liftAt s hs A) ↔ TransGen YStep D A :=
  ⟨fun p => (ordinary_lt_iff_path gd ga).mp ((rank_iff hs gd ga).mp (R5IBOrder.rank_lt_path p)),strict hs⟩

end ZeroY.IBMS.Ascent
