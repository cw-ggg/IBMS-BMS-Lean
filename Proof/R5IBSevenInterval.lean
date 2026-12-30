import R5IBSevenCompare

/-! 同一普通上界作用于全部参数。闭段的两端均为共同标准点。 -/
namespace ZeroY.IBMS.Seven
open Tree Price RankBridge More Lift StrictPath YesMetaZFC.BMS Relation
open scoped Ordinal
set_option autoImplicit false
variable {p X : Expr} {k n : Nat} {L H : ValidArray}

theorem cost (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (e : Put p [4,7] X) (gx : IGenerated X) :
    ∃ s z, Base s ∧ rank p ≤ Normalization.rank s ∧ Put s (sevenTarget k) z ∧
       Normalization.rank z < Normalization.rank p ∧ rank X ≤ Normalization.rank z ∧
       ∀ m, rank (I X (m+1)) ≤ Normalization.rank (expandY z m) := by
  obtain ⟨s,z,bs,base,y,lt,h⟩ := fixed_children hk hp e
  have bound (m : Nat) : rank (I X (m+1)) ≤ Normalization.rank (expandY z m) := by
    obtain ⟨l,lo,f,r,g⟩ := h m
    exact compare hk hp bs base (Raised.init bs lo f r g) (.expand gx _)
  have pos : 0 < z.values.length := bs.1.trans_le (Put_pre y).length_le
  exact ⟨s,z,bs,base,y,lt,by_positive (fun m => lt_of_le_of_lt (bound m)
    (Normalization.rank_lt_step (expandY_step pos m))),bound⟩

theorem strict (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (e : Put p [4,7] X) :
    IGenerated X ∧ YGenerated X ∧ rank X < Normalization.rank p := by
  obtain ⟨x,hx,gi,gy⟩ := Next.common_high hk hp (by decide : 0 < 7) (by omega)
  obtain rfl : x = X := Expr.ext ((Eq.trans hx) (Eq.symm e))
  obtain ⟨_,_,_,_,_,lt,le,_⟩ := cost hk hp e gi
  exact ⟨gi,gy,lt_of_le_of_lt le lt⟩

theorem interval (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, Put p [4,7] z ∧ StrictInterval (encode p) (encode z) := by
  obtain ⟨pi,py⟩ := StrictPath.common le_rfl (by omega : 2+2 ≤ k) hp
  obtain ⟨z,e,_⟩ := Next.common_high hk hp (by decide : 0 < 7) (by omega)
  obtain ⟨i,o,lt⟩ := strict hk hp e
  obtain ⟨_,a,b⟩ := split_put (l:=[4]) (u:=[7]) e
  exact ⟨z,e,native_interval pi py i o (exprLt_trans (snoc_lt a) (snoc_lt b)) lt⟩

theorem native_four_seven (hn : 4 ≤ n) (hl : L.raw = lower n)
    (hr : H.raw = encodeRaw [1,n+1,n+3,n+1,4,7]) : StrictInterval L H ∧ iRank H + ω ≤ bRank L := by
  have h : 3 ≤ n := by omega
  let a := Threshold.start n h
  have ha : a.values = Gap.A (n+1) 2 := rfl
  obtain ⟨z,e,r⟩ := interval (by omega : 5 ≤ n+1) ha
  have el : L = encode a := ValidArray.ext (hl.trans (Threshold.start_raw h).symm)
  have er : H = encode z := ValidArray.ext (by rw [hr,encode_raw_eq_encodeRaw,show z.values = _ from e];rfl)
  rw [el,er]
  refine ⟨r,?_⟩
  have c := r.2.2.2.2.2.1
  have gy := (StrictPath.common le_rfl (by omega : 2+2 ≤ n+1) ha).2
  rw [bRank_eq gy] at c ⊢
  exact Ascent.gap (Gap.siteA le_rfl (by omega) ha) c

def endpoint (n : Nat) : Sequence := if n=3 then [1,4,6,4,5] else [1,n+1,n+3,n+1,4,7]

theorem native (hn : 3 ≤ n) (hl : L.raw = lower n) (hr : H.raw = encodeRaw (endpoint n)) :
    StrictInterval L H ∧ iRank H + ω ≤ bRank L := by
  unfold endpoint at hr
  split at hr
  · subst n; exact ⟨More.native_three hl hr,native_distance le_rfl hl hr⟩
  exact native_four_seven (by omega) hl hr

theorem endpoint_interval (hn : 3 ≤ n) :
    ∃ z, z.values = endpoint n ∧ StrictInterval (encode (Threshold.start n hn)) (encode z) := by
  have hp : (Threshold.start n hn).values = Gap.A (n+1) 2 := rfl
  rcases hn.eq_or_lt with rfl|lt
  · obtain ⟨z,hz,c⟩ := interval_end le_rfl hp
    exact ⟨z,hz,c⟩
  · obtain ⟨z,hz,c⟩ := interval (by omega : 5 ≤ n+1) hp
    exact ⟨z,by rw [endpoint,if_neg (by omega)]; exact hz,c⟩
theorem remaining (hn : 3 ≤ n) :
    (∀ z : ValidArray, iDomain z → Generated z → ¬ MatrixLt z.raw (lower n) →
      MatrixLt z.raw [List.replicate n 0,List.replicate n 1,List.replicate n 2] → iRank z < bRank z) ↔
    ∀ x, Threshold.Window (Threshold.start n hn) (Threshold.cap (n+1)) x →
      endpoint n < x.values → Threshold.Active x → Threshold.Uniform x := by
  rw [More.lower,Threshold.native_test hn]
  refine ⟨fun h x w _ => h x w,?_⟩
  intro h x w active
  by_cases gt : endpoint n < x.values
  · exact h x w gt active
  obtain ⟨z,hz,_,g,_,_,_,_,closed⟩ := endpoint_interval hn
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

end ZeroY.IBMS.Seven
