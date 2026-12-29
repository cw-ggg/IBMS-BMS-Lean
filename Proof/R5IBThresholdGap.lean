import R5IBThresholdHigh

/-! 两个端点交叉秩界的逐项判据。弱不等式足以控制两端点之间的共同标准矩阵。 -/
namespace ZeroY.IBMS.Threshold
open RankBridge Relation Ordinal
open scoped Ordinal
set_option autoImplicit false
variable {x a b : Expr}

/-- 普通端有活动位置时，可以共用一个固定普通下标。 -/
theorem fixed_index {h y : Nat} (e : expansionSite a.values = some (h,y))
    (p : 0 < b.values.length) : rank b < Normalization.rank a ↔
    ∃ n, ∀ m, rank (I b m) < Normalization.rank (expandY a n) := by
  have pos : 0 < a.values.length := by have := expansionSite_root_lt e;omega
  constructor
  · intro lt
    obtain ⟨w,l,r⟩ := Ascent.between e lt
    rw [Normalization.rank_eq,Ordinal.lt_iSup_iff] at r
    obtain ⟨⟨_,⟨⟨n,rfl⟩,_⟩⟩,lim⟩ := r
    have bound : rank b < Normalization.rank (expandY a n) := lt_of_lt_of_le l (Order.lt_succ_iff.mp lim)
    exact ⟨n,fun m => lt_trans (rank_lt_step ⟨⟨m,rfl⟩,fun eq => ((exprLt_iff_values_lt _ _).mp (I_lt b m p)).ne (congrArg Expr.values eq)⟩) bound⟩
  rintro ⟨n,lt⟩
  exact lt_of_le_of_lt (Price.by_children lt) (Normalization.rank_lt_step (expandY_step pos n))

/-- 允许每个 IBMS 子项采用不同的普通下标。 -/
theorem varying_index {h y : Nat} (e : expansionSite a.values = some (h,y))
    (p : 0 < b.values.length) : rank b ≤ Normalization.rank a ↔
    ∀ m, ∃ n, rank (I b m) < Normalization.rank (expandY a n) := by
  have pos : 0 < a.values.length := by have := expansionSite_root_lt e;omega
  constructor
  · intro le m
    have z : rank (I b m) < rank b := rank_lt_step ⟨⟨m,rfl⟩,fun eq => ((exprLt_iff_values_lt _ _).mp (I_lt b m p)).ne (congrArg Expr.values eq)⟩
    obtain ⟨w,l,r⟩ := Ascent.between e (z.trans_le le)
    rw [Normalization.rank_eq,Ordinal.lt_iSup_iff] at r
    obtain ⟨⟨_,⟨⟨n,rfl⟩,_⟩⟩,lim⟩ := r
    exact ⟨n,lt_of_lt_of_le l (Order.lt_succ_iff.mp lim)⟩
  intro lt
  apply Price.by_children
  intro m
  obtain ⟨n,l⟩ := lt m
  exact lt_trans l (Normalization.rank_lt_step (expandY_step pos n))

open YesMetaZFC.BMS

/-- 交叉秩界允许等号时，两个端点之间只需有一个严格比较。 -/
theorem interval (ga : YGenerated a) (gb : IGenerated b) (e : rank b ≤ Normalization.rank a)
    {z : ValidArray} (i : iDomain z) (g : Generated z)
    (lo : ¬ MatrixLt z.raw (encode a).raw) (hi : ¬ MatrixLt (encode b).raw z.raw)
    (inside : MatrixLt (encode a).raw z.raw ∨ MatrixLt z.raw (encode b).raw) :
    iRank z + ω ≤ bRank z := by
  apply (Ascent.strict_iff i g).mp
  obtain ⟨x,gx,rfl⟩ := i
  have gy := (generated_encode_iff _).mp g
  rw [iRank_eq gx,bRank_eq gy]
  have l := ordinary.lt_iff_rank ((ordinary_domain _).mp ga) ((ordinary_domain _).mp gy)
  have u := generated_lt_iff gx gb
  rcases inside with h|h
  · have q : rank x ≤ rank b := not_lt.mp (mt (generated_lt_iff gb gx).mpr (mt (encode_lt_iff _ _).mpr hi))
    exact lt_of_le_of_lt (q.trans e) (l.mp ((encode_lt_iff _ _).mp h))
  · have q : Normalization.rank a ≤ Normalization.rank x := not_lt.mp (mt
      (ordinary.lt_iff_rank ((ordinary_domain _).mp gy) ((ordinary_domain _).mp ga)).mpr (mt (encode_lt_iff _ _).mpr lo))
    exact lt_of_lt_of_le (u.mp ((encode_lt_iff _ _).mp h)) (e.trans q)

theorem tip_matrix : (encode tip).raw = [[0,0,0],[1,1,1],[2,2,1],[2,1,1],[3,2,1]] ∧
    iDomain (encode tip) ∧ Generated (encode tip) ∧ MatrixLt (encode nine).raw (encode tip).raw ∧
    MatrixLt (encode tip).raw (encode ten).raw := by
  refine ⟨?_,⟨_,tip_path.1.1,rfl⟩,generated_encode tip_path.1.2,?_,
    (encode_lt_iff _ _).mpr (ordinary.path_lt tip_path.2.2)⟩
  · rw [encode_raw_eq_encodeRaw];decide +kernel
  apply (encode_lt_iff _ _).mpr
  exact exprLt_trans (Price.snoc_lt (x:=⟨[1,4,9,7],by simp [Legal]⟩) (b:=7) rfl) (Price.snoc_lt (b:=12) rfl)

theorem tip_criterion : iRank (encode tip) ≤ bRank (encode nine) ↔
    ∀ m, ∃ n, rank (expandY tip m) < Normalization.rank (expandY nine n) := by
  have gn : Common nine := common (k:=4) (t:=9) rfl le_rfl (by decide) (by decide)
  rw [iRank_eq tip_path.1.1,bRank_eq gn.2,varying_index
    (show expansionSite nine.values = some (2,0) from by decide +kernel) (by decide)]
  simp only [tip_ordinary]

theorem tip_interval (cmp : ∀ m, ∃ n, rank (expandY tip m) < Normalization.rank (expandY nine n))
    {z : ValidArray} (i : iDomain z) (g : Generated z)
    (lo : ¬ MatrixLt z.raw (encode nine).raw) (hi : ¬ MatrixLt (encode tip).raw z.raw) :
    iRank z + ω ≤ bRank z := by
  have gn : Common nine := common (k:=4) (t:=9) rfl le_rfl (by decide) (by decide)
  have e := tip_criterion.mpr cmp
  rw [iRank_eq tip_path.1.1,bRank_eq gn.2] at e
  refine interval gn.2 tip_path.1.1 e i g lo hi ?_
  obtain ⟨x,gx,rfl⟩ := i
  by_cases lt : ExprLt nine x
  · exact .inl ((encode_lt_iff _ _).mpr lt)
  have le : rank x ≤ rank nine := not_lt.mp (mt (generated_lt_iff gn.1 gx).mpr lt)
  have l := (generated_lt_iff gn.1 tip_path.1.1).mp ((encode_lt_iff _ _).mp tip_matrix.2.2.2.1)
  exact .inr ((encode_lt_iff _ _).mpr ((generated_lt_iff gx tip_path.1.1).mpr (lt_of_le_of_lt le l)))

end ZeroY.IBMS.Threshold
