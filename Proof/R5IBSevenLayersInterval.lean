import R5IBSevenLayersUniform

/-! 取上确界时保持同一个普通真后裔，得到闭段至 P(4,7,8)。 -/
namespace ZeroY.IBMS.Seven.Layers
open Tree Price RankBridge More Lift StrictPath YesMetaZFC.BMS Relation
open scoped Ordinal
set_option autoImplicit false
variable {p X T : Expr} {k n : Nat} {L H : ValidArray}

theorem common_first (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, Put p [4,7,8] z ∧ IGenerated z ∧ YGenerated z := by
  have f (E) (laws' : Laws E) (two : Two E) (M : Agrees E) :
      Below E (Expr.seed k) (Gap.A k 2 ++ [4,7,8]) := by
    have h : Below E (Expr.seed k) (Gap.A k 2 ++ [4] ++ [k+5]) := by simpa using Next.seed_high laws' two M hk
    have e : Below E (Expr.seed k) (Gap.A k 2 ++ [4] ++ [] ++ [7+1]) := by
      simpa using h.lower laws' two (by decide : 0 < 8) (by omega)
    simpa using rise laws' two e (by decide) (by simp)
  obtain ⟨z,hz,pi⟩ := f _ laws improved_two direct_agrees
  obtain ⟨w,hw,pb⟩ := f _ ordinary ordinary_two ordinary_agrees
  rw [show w = z from Expr.ext (hw.trans hz.symm)] at pb
  exact ⟨_,by rw [Put,hp,hz],(generated_iff _).mpr ⟨_,pi⟩,(ordinary_domain _).mpr ⟨_,pb⟩⟩

theorem first_child (e : Put p [4,7,8] X) (i : Nat) :
    Put p (row 4 7 (i+1)) (expandY X i) ∧ I X i = expandY X i := by
  have eq : X.values = p.values ++ [4] ++ [7] ++ [] ++ [7+1] := by simpa [Put] using e
  obtain ⟨a,b⟩ := repeat_expand eq (by simp) i
  exact ⟨by simpa [Put,row,singles,List.replicate_succ] using a,b⟩

theorem first_cost (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (e : Put p [4,7,8] X) (g : IGenerated X) :
    ∃ z, TransGen YStep z p ∧ rank X ≤ Normalization.rank z ∧ ∀ i, rank (I X i) < Normalization.rank z := by
  obtain ⟨z,path,bound⟩ := uniform hk hp
  suffices ∀ i, rank (I X i) < Normalization.rank z from ⟨z,path,by_children this,this⟩
  intro i
  have h (m : Nat) : Put p (row 4 7 (m+1)) (I X m) := (first_child e m).2.symm ▸ (first_child e m).1
  have d : Put (I X i) [7] (I X (i+1)) := by
    rw [Put,show (I X (i+1)).values = _ from h _,row_more 4 7 (i+1),
      ← List.append_assoc,show (I X i).values = _ from h _]
  exact lt_of_lt_of_le ((generated_lt_iff (.expand g _) (.expand g _)).mp
    (snoc_lt d)) (bound _ _ (h _) (.expand g _))

theorem first_interval (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, Put p [4,7,8] z ∧ StrictInterval (encode p) (encode z) := by
  obtain ⟨pi,py⟩ := StrictPath.common le_rfl (by omega : 2+2 ≤ k) hp
  obtain ⟨z,e,i,o⟩ := common_first hk hp
  obtain ⟨s,path,le,_⟩ := first_cost hk hp e i
  obtain ⟨u,a,b⟩ := split_put (l:=[4]) (u:=[7,8]) e
  obtain ⟨v,c,d⟩ := split_put (l:=[7]) (u:=[8]) b
  exact ⟨z,e,native_interval pi py i o (exprLt_trans (snoc_lt a) (exprLt_trans (snoc_lt c) (snoc_lt d)))
    (lt_of_le_of_lt le (ordinary.rank_lt_path path))⟩

theorem native_four_seven_eight (hn : 4 ≤ n) (hl : L.raw = lower n)
    (hr : H.raw = encodeRaw [1,n+1,n+3,n+1,4,7,8]) : StrictInterval L H ∧ iRank H + ω ≤ bRank L := by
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

def rightLayers (n : Nat) : Sequence := if n=3 then [1,4,6,4,5] else [1,n+1,n+3,n+1,4,7,8]

theorem native_layers (hn : 3 ≤ n) (hl : L.raw = lower n) (hr : H.raw = encodeRaw (rightLayers n)) :
    StrictInterval L H ∧ iRank H + ω ≤ bRank L := by
  unfold rightLayers at hr
  split at hr
  · subst n; exact ⟨More.native_three hl hr,native_distance le_rfl hl hr⟩
  exact native_four_seven_eight (by omega) hl hr

theorem rightLayers_interval (hn : 3 ≤ n) :
    ∃ z, z.values = rightLayers n ∧ StrictInterval (encode (Threshold.start n hn)) (encode z) := by
  have hp : (Threshold.start n hn).values = Gap.A (n+1) 2 := rfl
  rcases hn.eq_or_lt with rfl|lt
  · obtain ⟨z,hz,c⟩ := interval_end le_rfl hp
    exact ⟨z,hz,c⟩
  · obtain ⟨z,hz,c⟩ := first_interval (by omega : 5 ≤ n+1) hp
    exact ⟨z,by rw [rightLayers,if_neg (by omega)]; exact hz,c⟩

/-- 原生半开段的等价判据只在新闭段右端之后使用。 -/
theorem remaining_layers (hn : 3 ≤ n) :
    (∀ z : ValidArray, iDomain z → Generated z → ¬ MatrixLt z.raw (lower n) →
      MatrixLt z.raw [List.replicate n 0,List.replicate n 1,List.replicate n 2] → iRank z < bRank z) ↔
    ∀ x, Threshold.Window (Threshold.start n hn) (Threshold.cap (n+1)) x →
      rightLayers n < x.values → Threshold.Active x → Threshold.Uniform x := by
  rw [More.lower,Threshold.native_test hn]
  refine ⟨fun h x w _ => h x w,?_⟩
  intro h x w active
  by_cases gt : rightLayers n < x.values
  · exact h x w gt active
  obtain ⟨z,hz,_,g,_,_,_,_,closed⟩ := rightLayers_interval hn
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

end ZeroY.IBMS.Seven.Layers
