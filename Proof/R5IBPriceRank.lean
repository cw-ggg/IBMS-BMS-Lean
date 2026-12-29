import R5IBGap

/-! 普通后裔链、比较秩的归纳入口和严格区间。 -/
namespace ZeroY.IBMS.Price
open RankBridge Relation
set_option autoImplicit false

variable {v w x y : Expr} {o : Ordinal.{0}}

theorem at_rank (h : o ≤ Normalization.rank y) :
    ∃ v, Path expandY v y ∧ Normalization.rank v = o := by
  induction y using Normalization.step_wellFounded.induction with
  | h y ih =>
    rcases h.eq_or_lt with e|l
    · exact ⟨y,.refl,e.symm⟩
    rw [Normalization.rank_eq, Ordinal.lt_iSup_iff] at l
    obtain ⟨⟨t,st⟩,lt⟩ := l
    obtain ⟨v,p,e⟩ := ih t st (Order.lt_succ_iff.mp lt)
    exact ⟨v,p.tail st,e⟩

theorem unique_rank (p : Path expandY v y) (q : Path expandY w y)
    (e : Normalization.rank v = Normalization.rank w) : v = w := by
  by_contra h
  rcases ordinary.compare_below p q with r|r
  · exact (ne_of_lt (ordinary.rank_lt_path ((path_cases r).resolve_left h))) e
  · exact (ne_of_lt (ordinary.rank_lt_path ((path_cases r).resolve_left (Ne.symm h)))) e.symm

theorem path_le (p : Path expandY v y) : Normalization.rank v ≤ Normalization.rank y := by
  rcases path_cases p with rfl|q
  · exact le_rfl
  · exact (ordinary.rank_lt_path q).le

theorem descend (f : Expr → Expr) (lift : ∀ {a b}, Path expandY a b → Path expandY (f a) (f b))
    (ne : ∀ a, f a ≠ a) (p : Path expandY v y) (q : Path expandY y (f y)) :
    Path expandY v (f v) := by
  rcases ordinary.compare_below (p.trans q) (lift p) with good|bad
  · exact good
  suffices ∀ t, Path expandY (f t) t → False from False.elim (this v bad)
  intro t
  induction t using Normalization.step_wellFounded.transGen.induction with
  | h t ih =>
    intro bad
    exact ih (f t) ((path_cases bad).resolve_left (ne t)) (lift bad)

theorem by_children (h : ∀ m, rank (I x m) < o) : rank x ≤ o := by
  apply not_lt.mp
  intro l
  rw [rank_eq, Ordinal.lt_iSup_iff] at l
  obtain ⟨⟨t,⟨m,rfl⟩,_⟩,lt⟩ := l
  exact (not_le.mpr (h m)) (Order.lt_succ_iff.mp lt)

theorem by_positive (h : ∀ m, rank (I x (m+1)) < o) : rank x ≤ o := by
  apply by_children
  intro m
  exact lt_of_le_of_lt (laws.rank_le_of_prefix (I_prefix x (Nat.le_succ m))) (h m)

theorem common_bound {a b s z : Expr} (h : ∀ m, rank (I b (m+1)) ≤ Normalization.rank (expandY z m))
    (hp : 0 < z.values.length) (p : Path expandY z s) (q : TransGen YStep s a) :
    rank b ≤ Normalization.rank z ∧ Normalization.rank z < Normalization.rank a :=
  ⟨by_positive fun m => lt_of_le_of_lt (h m) (Normalization.rank_lt_step (expandY_step hp m)),
    lt_of_le_of_lt (path_le p) (ordinary.rank_lt_path q)⟩

theorem sandwich {a b : Expr} (ga : YGenerated a) (gb : IGenerated b)
    (h : rank b < Normalization.rank a) (gi : IGenerated x) (gy : YGenerated x)
    (lo : ¬ ExprLt x a) (hi : ¬ ExprLt b x) : iRank (encode x) < bRank (encode x) := by
  rw [iRank_eq gi,bRank_eq gy]
  have l : Normalization.rank a ≤ Normalization.rank x :=
    not_lt.mp (mt (ordinary.lt_iff_rank ((ordinary_domain _).mp gy) ((ordinary_domain _).mp ga)).mpr lo)
  have u : rank x ≤ rank b := not_lt.mp (mt (generated_lt_iff gb gi).mpr hi)
  exact lt_of_le_of_lt u (lt_of_lt_of_le h l)

open YesMetaZFC.BMS in
theorem sandwich_matrix {a b : Expr} (ga : YGenerated a) (gb : IGenerated b)
    (h : rank b < Normalization.rank a) {X : ValidArray} (gi : iDomain X) (gy : YesMetaZFC.BMS.Generated X)
    (lo : ¬ MatrixLt X.raw (encode a).raw) (hi : ¬ MatrixLt (encode b).raw X.raw) :
    iRank X < bRank X := by
  obtain ⟨x,gx,rfl⟩ := gi
  exact sandwich ga gb h gx ((generated_encode_iff _).mp gy)
    (mt (encode_lt_iff _ _).mpr lo) (mt (encode_lt_iff _ _).mpr hi)

end ZeroY.IBMS.Price
