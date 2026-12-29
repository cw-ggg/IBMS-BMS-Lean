import R5IBMoreSix

/-! n=3 的形式端点排除与 n≥3 余段判据。 -/
namespace ZeroY.IBMS.More
open Tree Price RankBridge YesMetaZFC.BMS
set_option autoImplicit false
variable {p x z : Expr} {n t : Nat}

/-- n=3 时共同标准的端点必须换成 P(5)。P(4,t) 在 t≥5 时均落在两系统的生成域外。 -/
theorem three_not_generated (ht : 5 ≤ t) (hx : x.values = [1,4,6,4,4,t]) :
    ¬ IGenerated x ∧ ¬ YGenerated x := by
  let p := Threshold.start 3 le_rfl
  have hp : p.values = Gap.A 4 2 := rfl
  obtain ⟨z,hz,gi,gy⟩ := common_end le_rfl hp
  have xz : ExprLt x z := by
    rw [exprLt_iff_values_lt,hx,show z.values = _ from hz,hp]
    exact List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide)))))
  have before (m : Nat) : ExprLt (expandY z m) x := by
    rw [exprLt_iff_values_lt,hx,(children hp hz m).1,if_pos rfl,hp]
    refine List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons ?_)))
    cases m with
    | zero => exact List.Lex.nil
    | succ m =>
      rw [List.replicate_succ]; apply List.Lex.cons
      cases m with
      | zero => exact List.Lex.nil
      | succ m => rw [List.replicate_succ]; exact List.Lex.rel (by omega)
  constructor
  · intro ix
    have lt := (generated_lt_iff ix gi).mp xz
    rw [rank_eq z,Ordinal.lt_iSup_iff] at lt
    obtain ⟨⟨y,⟨m,rfl⟩,_⟩,lt⟩ := lt
    have small := (generated_lt_iff (.expand gi m) ix).mp ((children hp hz m).2.symm ▸ before m)
    exact (not_le.mpr small) (Order.lt_succ_iff.mp lt)
  · intro yx
    have lt := (ordinary.lt_iff_rank ((ordinary_domain _).mp yx) ((ordinary_domain _).mp gy)).mp xz
    change Normalization.rank x < Normalization.rank z at lt
    rw [Normalization.rank_eq z,Ordinal.lt_iSup_iff] at lt
    obtain ⟨⟨y,⟨m,rfl⟩,_⟩,lt⟩ := lt
    have small := (ordinary.lt_iff_rank ((ordinary_domain _).mp (.expand gy m)) ((ordinary_domain _).mp yx)).mp (before m)
    exact (not_le.mpr small) (Order.lt_succ_iff.mp lt)

theorem right_interval (hn : 3 ≤ n) :
    ∃ z, z.values = right n ∧ StrictInterval (encode (Threshold.start n hn)) (encode z) := by
  have hp : (Threshold.start n hn).values = Gap.A (n+1) 2 := rfl
  rcases hn.eq_or_lt with rfl|lt
  · obtain ⟨z,hz,c⟩ := interval_end le_rfl hp
    exact ⟨z,hz,c⟩
  · obtain ⟨z,hz,c⟩ := interval_six (by omega : 5 ≤ n+1) hp
    exact ⟨z,by rw [right,if_neg (by omega)]; exact hz,c⟩

/-- 原生半开段的等价判据只在新闭段右端之后使用。 -/
theorem remaining (hn : 3 ≤ n) :
    (∀ z : ValidArray, iDomain z → Generated z → ¬ MatrixLt z.raw (lower n) →
      MatrixLt z.raw [List.replicate n 0,List.replicate n 1,List.replicate n 2] → iRank z < bRank z) ↔
    ∀ x, Threshold.Window (Threshold.start n hn) (Threshold.cap (n+1)) x →
      right n < x.values → Threshold.Active x → Threshold.Uniform x := by
  rw [lower,Threshold.native_test hn]
  refine ⟨fun h x w _ => h x w,?_⟩
  intro h x w active
  by_cases gt : right n < x.values
  · exact h x w gt active
  obtain ⟨z,hz,_,g,_,_,_,_,closed⟩ := right_interval hn
  have gy := (generated_encode_iff _).mp g
  have lo : ¬ MatrixLt (encode x).raw (encode (Threshold.start n hn)).raw := by
    intro lt
    exact (not_lt.mpr w.2.1) ((ordinary.lt_iff_rank ((ordinary_domain _).mp w.1.2)
      ((ordinary_domain _).mp gy)).mp ((encode_lt_iff _ _).mp lt))
  have hi : ¬ MatrixLt (encode z).raw (encode x).raw := by
    rw [encode_lt_iff,exprLt_iff_values_lt,hz]; exact gt
  have b := closed _ ⟨_,w.1.1,rfl⟩ (generated_encode w.1.2) lo hi
  rw [iRank_eq w.1.1,bRank_eq w.1.2] at b
  exact (Threshold.active_uniform active).mp b

end ZeroY.IBMS.More
