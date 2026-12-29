import R5IBMoreRank
import R5IBThresholdNative

/-! 闭区间与余段判据，直接比较两个域的严格前段序型。 -/
namespace ZeroY.IBMS.More
open Tree Price RankBridge YesMetaZFC.BMS
open scoped Ordinal
set_option autoImplicit false

variable {p s x y z : Expr} {k m n : Nat} {L H : ValidArray}

theorem child_form (hp : p.values = Gap.A k 2) (hz : Put p (endList k) z) (m : Nat) :
    Put p (List.replicate (if k=4 then m else m+1) 4) (I z m) := by
  obtain ⟨h,e⟩ := children hp hz m
  rw [e]; exact h

theorem end_bound (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) (hz : Put p (endList k) z)
    (gi : IGenerated z) : rank z < Normalization.rank p := by
  obtain ⟨y,lt,b⟩ := uniform hk hp
  refine lt_of_le_of_lt (by_children ?_) lt
  intro m
  have sn : Put (I z m) [4] (I z (m+1)) := by
    rw [Put,show (I z m).values = _ from child_form hp hz m,
      show (I z (m+1)).values = _ from child_form hp hz (m+1)]
    split <;> rw [List.replicate_succ',List.append_assoc]
  exact lt_of_lt_of_le ((generated_lt_iff (.expand gi _) (.expand gi _)).mp (snoc_lt sn))
    (b _ _ (child_form hp hz (m+1)) (.expand gi _))

theorem interval_end (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, Put p (endList k) z ∧ StrictInterval (encode p) (encode z) := by
  obtain ⟨pi,py⟩ := StrictPath.common le_rfl hk hp
  obtain ⟨z,hz,i,o⟩ := common_end hk hp
  refine ⟨z,hz,native_interval pi py i o ?_ (end_bound hk hp hz i)⟩
  unfold endList at hz
  split at hz
  · exact snoc_lt hz
  · obtain ⟨u,e,f⟩ := split_put (l:=[4]) (u:=[5]) hz
    exact exprLt_trans (snoc_lt e) (snoc_lt f)

theorem interval_repeat (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) (m : Nat) :
    ∃ x, Put p (List.replicate (m+1) 4) x ∧ StrictInterval (encode p) (encode x) := by
  obtain ⟨pi,py⟩ := StrictPath.common le_rfl hk hp
  obtain ⟨z,hz,i,o⟩ := common_end hk hp
  let j := if k = 4 then m+1 else m
  have e : Put p (List.replicate (m+1) 4) (I z j) := by
    have h := child_form hp hz j
    rw [show (if k=4 then j else j+1) = m+1 by unfold j; split <;> rfl] at h
    exact h
  have gy : YGenerated (I z j) := by rw [(children hp hz j).2]; exact .expand o _
  have cmp := (rank_lt_step (proper_I (by simp [show z.values = _ from hz,hp,Gap.A]) j)).trans (end_bound hk hp hz i)
  refine ⟨_,e,native_interval pi py (.expand i j) gy ?_ cmp⟩
  apply (exprLt_iff_values_lt _ _).mpr
  rw [show (I z j).values = _ from e,hp,List.replicate_succ]
  exact List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons List.Lex.nil)))

def lower (n : Nat) : Matrix := [List.replicate n 0,List.replicate n 1,
  2 :: 1 :: List.replicate (n-2) 0,List.replicate n 1]

def endpoint (n : Nat) : Sequence := [1,n+1,n+3,n+1] ++ endList (n+1)

theorem native_end (hn : 3 ≤ n) (hl : L.raw = lower n) (hr : H.raw = encodeRaw (endpoint n)) :
    StrictInterval L H := by
  let a := Threshold.start n hn
  have ha : a.values = Gap.A (n+1) 2 := rfl
  obtain ⟨z,e,r⟩ := interval_end (by omega : 4 ≤ n+1) ha
  have el : L = encode a := ValidArray.ext (hl.trans (Threshold.start_raw hn).symm)
  have er : H = encode z := ValidArray.ext (by rw [hr,encode_raw_eq_encodeRaw,show z.values = _ from e]; rfl)
  rwa [el,er]

theorem native_repeat (hn : 3 ≤ n) (hl : L.raw = lower n)
    (hr : H.raw = encodeRaw ([1,n+1,n+3,n+1] ++ List.replicate (m+1) 4)) : StrictInterval L H := by
  let a := Threshold.start n hn
  have ha : a.values = Gap.A (n+1) 2 := rfl
  obtain ⟨z,e,r⟩ := interval_repeat (by omega : 4 ≤ n+1) ha m
  have el : L = encode a := ValidArray.ext (hl.trans (Threshold.start_raw hn).symm)
  have er : H = encode z := ValidArray.ext (by rw [hr,encode_raw_eq_encodeRaw,show z.values = _ from e]; rfl)
  rwa [el,er]

theorem native_four_five (hn : 4 ≤ n) (hl : L.raw = lower n)
    (hr : H.raw = encodeRaw [1,n+1,n+3,n+1,4,5]) : StrictInterval L H := by
  apply native_end (n:=n) (by omega) hl
  simpa [endpoint,endList,show n+1 ≠ 4 by omega] using hr

theorem native_three (hl : L.raw = lower 3) (hr : H.raw = encodeRaw [1,4,6,4,5]) : StrictInterval L H :=
  native_end (n:=3) le_rfl hl hr

theorem native_distance (hn : 3 ≤ n) (hl : L.raw = lower n) (hr : H.raw = encodeRaw (endpoint n)) :
    iRank H + ω ≤ bRank L := by
  obtain ⟨⟨p,i,ep⟩,g,_,_,_,c,_⟩ := native_end hn hl hr
  subst L
  have hd := Threshold.start_raw hn
  have eq : p = Threshold.start n hn := by
    have he : encode p = encode (Threshold.start n hn) := ValidArray.ext (hl.trans hd.symm)
    exact encode_injective he
  rw [eq,bRank_eq ((generated_encode_iff _).mp (eq ▸ g))] at c ⊢
  exact Ascent.gap (Gap.siteA (k:=n+1) (d:=2) le_rfl (by omega) rfl) c

end ZeroY.IBMS.More
