import R5IBThresholdGap

/-! 半开区间的严格性可化为只在有活动位置的共同标准串上寻找统一的普通下标。 -/
namespace ZeroY.IBMS.Threshold
open RankBridge Relation Ordinal
open scoped Ordinal
set_option autoImplicit false
variable {a b x : Expr} {h y : Nat}

def Active (x : Expr) : Prop := ∃ r i, expansionSite x.values = some (r,i)

def Uniform (x : Expr) : Prop := ∃ n, ∀ m, rank (I x m) < Normalization.rank (expandY x n)

theorem active_uniform (u : Active x) : rank x < Normalization.rank x ↔ Uniform x := by
  obtain ⟨r,i,e⟩ := u
  exact fixed_index e (by have := expansionSite_root_lt e;omega)

theorem active_equal (u : Active x) : rank x = Normalization.rank x ↔
    ∀ n, ∃ m, Normalization.rank (expandY x n) ≤ rank (I x m) := by
  rw [show rank x = Normalization.rank x ↔ ¬ rank x < Normalization.rank x from
    ⟨fun e => e.not_lt,fun e => le_antisymm (rank_le x) (not_lt.mp e)⟩,active_uniform u,Uniform]
  push Not
  rfl

def Window (a b x : Expr) : Prop := Common x ∧ Normalization.rank a ≤ Normalization.rank x ∧
    Normalization.rank x < Normalization.rank b

private theorem positive (u : Active a) (l : Normalization.rank a ≤ Normalization.rank x) :
    0 < x.values.length := by
  obtain ⟨r,i,e⟩ := u
  have pos : 0 < a.values.length := by have := expansionSite_root_lt e;omega
  have lt := lt_of_lt_of_le (Normalization.rank_lt_step (expandY_step pos 0)) l
  by_contra! z
  have emp : x = Expr.empty := Expr.ext (List.length_eq_zero_iff.mp (by omega))
  rw [emp,show Normalization.rank Expr.empty = 0 from ordinary.rank_empty] at lt
  exact (not_lt_of_ge zero_le) lt

private theorem shorter (u : Active a) (w : Window a b x) (e : expansionSite x.values = none) :
    Window a b (expandY x 0) := by
  have p := positive u w.2.1
  have q := Normalization.rank_lt_step (expandY_step p 0)
  refine ⟨⟨IGenerated.expand w.1.1 0,YGenerated.expand w.1.2 0⟩,?_,q.trans w.2.2⟩
  by_contra! lt
  obtain ⟨r,i,ea⟩ := u
  obtain ⟨o,lo,hi⟩ := Ascent.between ea lt
  have le := w.2.1
  rw [(Ascent.no_site e p).2] at le
  exact (not_lt_of_ge (Order.succ_le_iff.mpr lo)) (hi.trans_le le)

theorem reduction (u : Active a) :
    (∀ x, Window a b x → rank x < Normalization.rank x) ↔
    (∀ x, Window a b x → Active x → Uniform x) := by
  refine ⟨fun H x w v => (active_uniform v).mp (H x w),fun H x => ?_⟩
  induction x using Normalization.step_wellFounded.induction with
  | h x ih =>
    intro w
    cases e : expansionSite x.values with
    | some t =>
      have v : Active x := ⟨t.1,t.2,e⟩
      exact (active_uniform v).mpr (H x w v)
    | none =>
      have p := positive u w.2.1
      obtain ⟨i,o⟩ := Ascent.no_site e p
      rw [i,o,Order.succ_lt_succ_iff]
      exact ih _ (expandY_step p 0) (shorter u w e)

open YesMetaZFC.BMS

theorem reduction_matrix (u : Active a) (ga : YGenerated a) (gb : YGenerated b) :
    (∀ z : ValidArray, iDomain z → Generated z → ¬ MatrixLt z.raw (encode a).raw →
      MatrixLt z.raw (encode b).raw → iRank z + ω ≤ bRank z) ↔
    (∀ x, Window a b x → Active x → Uniform x) := by
  rw [← reduction u]
  constructor
  · rintro h x ⟨⟨gi,gy⟩,l,r⟩
    have w := h (encode x) ⟨_,gi,rfl⟩ (generated_encode gy)
      (mt (fun e => (ordinary.lt_iff_rank ((ordinary_domain _).mp gy)
        ((ordinary_domain _).mp ga)).mp ((encode_lt_iff _ _).mp e)) l.not_gt)
      ((encode_lt_iff _ _).mpr ((ordinary.lt_iff_rank ((ordinary_domain _).mp gy)
        ((ordinary_domain _).mp gb)).mpr r))
    rw [iRank_eq gi,bRank_eq gy] at w
    exact (show rank x < rank x + ω by simpa only [add_zero] using
      (isNormal_add_right (rank x)).strictMono omega0_pos).trans_le w
  rintro h z gi gy l r
  apply (Ascent.strict_iff gi gy).mp
  obtain ⟨x,gx,rfl⟩ := gi
  have byx := (generated_encode_iff _).mp gy
  rw [iRank_eq gx,bRank_eq byx]
  apply h
  refine ⟨⟨gx,byx⟩,not_lt.mp (mt ?_ l),?_⟩
  · exact fun lt => (encode_lt_iff _ _).mpr ((ordinary.lt_iff_rank ((ordinary_domain _).mp byx)
      ((ordinary_domain _).mp ga)).mpr lt)
  · exact (ordinary.lt_iff_rank ((ordinary_domain _).mp byx) ((ordinary_domain _).mp gb)).mp
      ((encode_lt_iff _ _).mp r)

end ZeroY.IBMS.Threshold
