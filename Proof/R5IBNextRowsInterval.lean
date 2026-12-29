import R5IBNextRowsCompare

/-! 取上确界时保持同一个普通真后裔，得到闭段至 P(4,6,7)。 -/
namespace ZeroY.IBMS.Next
open Tree Price RankBridge More Lift StrictPath YesMetaZFC.BMS Relation
open scoped Ordinal
set_option autoImplicit false
variable {p X T : Expr} {k n : Nat} {L H : ValidArray}

theorem common_rows (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, Put p [4,6,7] z ∧ IGenerated z ∧ YGenerated z := by
  have f (E) (laws' : Laws E) (two : Two E) (M : Agrees E) :
      Below E (Expr.seed k) (Gap.A k 2 ++ [4,6,7]) := by
    have h : Below E (Expr.seed k) (Gap.A k 2 ++ [4] ++ [k+5]) := by simpa using seed_high laws' two M hk
    have e : Below E (Expr.seed k) (Gap.A k 2 ++ [4] ++ [] ++ [6+1]) := by
      simpa using h.lower laws' two (by decide : 0 < 7) (by omega)
    simpa using rise laws' two e (by decide) (by simp)
  obtain ⟨z,hz,pi⟩ := f _ laws improved_two direct_agrees
  obtain ⟨w,hw,pb⟩ := f _ ordinary ordinary_two ordinary_agrees
  rw [show w = z from Expr.ext (hw.trans hz.symm)] at pb
  exact ⟨_,by rw [Put,hp,hz],(generated_iff _).mpr ⟨_,pi⟩,(ordinary_domain _).mpr ⟨_,pb⟩⟩

theorem rows_child (e : Put p [4,6,7] X) (i : Nat) :
    Put p (stem 4 (i+1)) (expandY X i) ∧ I X i = expandY X i := by
  have eq : X.values = p.values ++ [4] ++ [6] ++ [] ++ [6+1] := by simpa [Put] using e
  obtain ⟨a,b⟩ := repeat_expand eq (by simp) i
  exact ⟨by simpa [Put,stem,List.replicate_succ,singles] using a,b⟩

theorem rows_cost (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (e : Put p [4,6,7] X) (g : IGenerated X) :
    ∃ z, TransGen YStep z p ∧ rank X ≤ Normalization.rank z ∧ ∀ i, rank (I X i) < Normalization.rank z := by
  obtain ⟨z,path,bound⟩ := uniform_rows hk hp
  suffices ∀ i, rank (I X i) < Normalization.rank z from ⟨z,path,by_children this,this⟩
  intro i
  have h (m : Nat) : Put p (stem 4 (m+1)) (I X m) := (rows_child e m).2.symm ▸ (rows_child e m).1
  have d : Put (I X i) [6] (I X (i+1)) := by
    rw [Put,show (I X (i+1)).values = _ from h _,stem_step 4 (i+1),
      ← List.append_assoc,show (I X i).values = _ from h _]
  exact lt_of_lt_of_le ((generated_lt_iff (.expand g _) (.expand g _)).mp (snoc_lt d))
    (bound _ _ (h _) (.expand g _))

theorem rows_interval (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, Put p [4,6,7] z ∧ StrictInterval (encode p) (encode z) := by
  obtain ⟨pi,py⟩ := StrictPath.common le_rfl (by omega : 2+2 ≤ k) hp
  obtain ⟨z,e,i,o⟩ := common_rows hk hp
  obtain ⟨s,path,le,_⟩ := rows_cost hk hp e i
  obtain ⟨u,a,b⟩ := split_put (l:=[4]) (u:=[6,7]) e
  obtain ⟨v,c,d⟩ := split_put (l:=[6]) (u:=[7]) b
  exact ⟨z,e,native_interval pi py i o (exprLt_trans (snoc_lt a) (exprLt_trans (snoc_lt c) (snoc_lt d)))
    (lt_of_le_of_lt le (ordinary.rank_lt_path path))⟩

theorem native_four_six_seven (hn : 4 ≤ n) (hl : L.raw = lower n)
    (hr : H.raw = encodeRaw [1,n+1,n+3,n+1,4,6,7]) : StrictInterval L H := by
  have h : 3 ≤ n := by omega
  let a := Threshold.start n h
  have ha : a.values = Gap.A (n+1) 2 := rfl
  obtain ⟨z,e,r⟩ := rows_interval (by omega : 5 ≤ n+1) ha
  have el : L = encode a := ValidArray.ext (hl.trans (Threshold.start_raw h).symm)
  have er : H = encode z := ValidArray.ext (by rw [hr,encode_raw_eq_encodeRaw,show z.values = _ from e];rfl)
  rwa [el,er]

def rightRows (n : Nat) : Sequence := if n=3 then [1,4,6,4,5] else [1,n+1,n+3,n+1,4,6,7]

theorem native_rows (hn : 3 ≤ n) (hl : L.raw = lower n) (hr : H.raw = encodeRaw (rightRows n)) :
    StrictInterval L H ∧ iRank H + ω ≤ bRank L := by
  have strict : StrictInterval L H := by
    unfold rightRows at hr
    split at hr
    · subst n; exact native_three hl hr
    · exact native_four_six_seven (by omega) hl hr
  refine ⟨strict,?_⟩
  have el : L = encode (Threshold.start n hn) := ValidArray.ext (hl.trans (Threshold.start_raw hn).symm)
  have c := strict.2.2.2.2.2.1
  have gy : YGenerated (Threshold.start n hn) :=
    (StrictPath.common (k:=n+1) (d:=2) le_rfl (by omega) rfl).2
  rw [el,bRank_eq gy] at c ⊢
  exact Ascent.gap (Gap.siteA (k:=n+1) (d:=2) le_rfl (by omega) rfl) c

theorem rightRows_interval (hn : 3 ≤ n) :
    ∃ z, z.values = rightRows n ∧ StrictInterval (encode (Threshold.start n hn)) (encode z) := by
  have hp : (Threshold.start n hn).values = Gap.A (n+1) 2 := rfl
  rcases hn.eq_or_lt with rfl|lt
  · obtain ⟨z,hz,c⟩ := interval_end le_rfl hp
    exact ⟨z,hz,c⟩
  · obtain ⟨z,hz,c⟩ := rows_interval (by omega : 5 ≤ n+1) hp
    exact ⟨z,by rw [rightRows,if_neg (by omega)]; exact hz,c⟩

/-- 原生半开段的等价判据只在新闭段右端之后使用。 -/
theorem remaining_rows (hn : 3 ≤ n) :
    (∀ z : ValidArray, iDomain z → Generated z → ¬ MatrixLt z.raw (lower n) →
      MatrixLt z.raw [List.replicate n 0,List.replicate n 1,List.replicate n 2] → iRank z < bRank z) ↔
    ∀ x, Threshold.Window (Threshold.start n hn) (Threshold.cap (n+1)) x →
      rightRows n < x.values → Threshold.Active x → Threshold.Uniform x := by
  rw [More.lower,Threshold.native_test hn]
  refine ⟨fun h x w _ => h x w,?_⟩
  intro h x w active
  by_cases gt : rightRows n < x.values
  · exact h x w gt active
  obtain ⟨z,hz,_,g,_,_,_,_,closed⟩ := rightRows_interval hn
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

end ZeroY.IBMS.Next
