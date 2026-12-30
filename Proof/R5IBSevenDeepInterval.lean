import R5IBSevenDeepUniform

/-! 取上确界时保持同一个普通真后裔，得到闭段至 P(4,8)。 -/
namespace ZeroY.IBMS.Seven.Deep
open Tree Price RankBridge More Lift StrictPath YesMetaZFC.BMS Relation
open scoped Ordinal
set_option autoImplicit false
variable {p X T : Expr} {k n : Nat} {L H : ValidArray}

theorem first_cost (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (e : Put p [4,8] X) (g : IGenerated X) :
    ∃ z, TransGen YStep z p ∧ rank X ≤ Normalization.rank z ∧ ∀ i, rank (I X i) < Normalization.rank z := by
  obtain ⟨z,path,bound⟩ := uniform hk hp
  suffices ∀ i, rank (I X i) < Normalization.rank z from ⟨z,path,by_children this,this⟩
  intro i
  have h := children hk hp e
  have d : Put (I X i) [1+(i+1+1)*3] (I X (i+1)) := by
    rw [Put,show (I X (i+1)).values = _ from h _,climb_last 1 3 (i+1),
      ← List.append_assoc,show (I X i).values = _ from h _]
  exact lt_of_lt_of_le ((generated_lt_iff (.expand g _) (.expand g _)).mp
    (snoc_lt d)) (bound _ _ (h _) (.expand g _))

theorem first_interval (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, Put p [4,8] z ∧ StrictInterval (encode p) (encode z) := by
  obtain ⟨pi,py⟩ := StrictPath.common le_rfl (by omega : 2+2 ≤ k) hp
  obtain ⟨z,e,i,o⟩ := Next.common_high hk hp (by decide : 0 < 8) (by omega)
  obtain ⟨s,path,le,_⟩ := first_cost hk hp e i
  obtain ⟨u,a,b⟩ := split_put (l:=[4]) (u:=[8]) e
  exact ⟨z,e,native_interval pi py i o (exprLt_trans (snoc_lt a) (snoc_lt b))
    (lt_of_le_of_lt le (ordinary.rank_lt_path path))⟩

theorem native_four_eight (hn : 4 ≤ n) (hl : L.raw = lower n)
    (hr : H.raw = encodeRaw [1,n+1,n+3,n+1,4,8]) : StrictInterval L H ∧ iRank H + ω ≤ bRank L := by
  have h : 3 ≤ n := by omega
  let a := Threshold.start n h
  have ha : a.values = Gap.A (n+1) 2 := rfl
  obtain ⟨z,e,r⟩ := first_interval (by omega : 5 ≤ n+1) ha
  have el : L = encode a := ValidArray.ext (hl.trans (Threshold.start_raw h).symm)
  have er : H = encode z := ValidArray.ext (by rw [hr,encode_raw_eq_encodeRaw,show z.values = _ from e];rfl)
  rw [el,er]
  refine ⟨r,?_⟩
  have c := r.2.2.2.2.2.1
  have gy := (StrictPath.common le_rfl (by omega : 2+2 ≤ n+1) ha).2
  rw [bRank_eq gy] at c ⊢
  exact Ascent.gap (Gap.siteA le_rfl (by omega) ha) c

def rightDeep (n : Nat) : Sequence := if n=3 then [1,4,6,4,5] else [1,n+1,n+3,n+1,4,8]

theorem native_deep (hn : 3 ≤ n) (hl : L.raw = lower n) (hr : H.raw = encodeRaw (rightDeep n)) :
    StrictInterval L H ∧ iRank H + ω ≤ bRank L := by
  unfold rightDeep at hr
  split at hr
  · subst n; exact ⟨More.native_three hl hr,native_distance le_rfl hl hr⟩
  exact native_four_eight (by omega) hl hr

theorem rightDeep_interval (hn : 3 ≤ n) :
    ∃ z, z.values = rightDeep n ∧ StrictInterval (encode (Threshold.start n hn)) (encode z) := by
  have hp : (Threshold.start n hn).values = Gap.A (n+1) 2 := rfl
  rcases hn.eq_or_lt with rfl|lt
  · obtain ⟨z,hz,c⟩ := interval_end le_rfl hp
    exact ⟨z,hz,c⟩
  · obtain ⟨z,hz,c⟩ := first_interval (by omega : 5 ≤ n+1) hp
    exact ⟨z,by rw [rightDeep,if_neg (by omega)]; exact hz,c⟩

/-- 原生半开段的等价判据只在新闭段右端之后使用。 -/
theorem remaining_deep (hn : 3 ≤ n) :
    (∀ z : ValidArray, iDomain z → Generated z → ¬ MatrixLt z.raw (lower n) →
      MatrixLt z.raw [List.replicate n 0,List.replicate n 1,List.replicate n 2] → iRank z < bRank z) ↔
    ∀ x, Threshold.Window (Threshold.start n hn) (Threshold.cap (n+1)) x →
      rightDeep n < x.values → Threshold.Active x → Threshold.Uniform x := by
  rw [More.lower,Threshold.native_test hn]
  refine ⟨fun h x w _ => h x w,?_⟩
  intro h x w active
  by_cases gt : rightDeep n < x.values
  · exact h x w gt active
  obtain ⟨z,hz,_,g,_,_,_,_,closed⟩ := rightDeep_interval hn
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

end ZeroY.IBMS.Seven.Deep
