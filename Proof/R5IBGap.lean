import R5IBGapChoice
import R5IBPath

/-! 由唯一冻结选择、共同标准性和普通严格路径，证明各自标准域内的严格秩比较。 -/
namespace ZeroY.IBMS.Gap
set_option autoImplicit false
variable {k d : Nat} {a s : Expr} {G : Freeze}

theorem accepted (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d) : Accepted a 1 (F d) := by
  let s : Expr := ⟨S k d,legalS hd hk⟩
  have hs : s.values = S k d := rfl
  exact good hd hk ha hs (StrictPath.strict hd hk ha hs)

theorem choice (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d) (m : Nat) :
    selected a (m+1) = F d := selected_of_good hd hk ha (accepted hd hk ha) m

theorem unique (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d) {m : Nat}
    (hg : Accepted a (m+1) G) (ne : G ≠ F d) :
    (frozen a (F d) (m+1)).values < (frozen a G (m+1)).values := by
  have h := unique_minimum hd hk ha (accepted hd hk ha) ((accepted_iff_first _ _ _).mp hg) ne
  have he (g : Freeze) := List.prefix_iff_eq_take.mp (frozen_prefix a g (by omega : 1 ≤ m+1))
  rw [he (F d),he G,child_len hd hk ha,child_len hd hk ha] at h
  exact lt_of_not_ge fun hn => not_le.mpr h (take_mono_lex hn 6)

theorem identity (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hs : s.values = S k d) (m : Nat) : I a (m+1) = expandY s m := by
  rw [I,choice hd hk ha,frozen_eq hd hk ha hs]

theorem rank_le_source (hpos : 0 < s.values.length)
    (he : ∀ m, I a (m+1) = expandY s m) : rank a ≤ Normalization.rank s := by
  apply not_lt.mp
  intro h
  rw [rank_eq,Ordinal.lt_iSup_iff] at h
  obtain ⟨⟨t,⟨m,rfl⟩,_⟩,ht⟩ := h
  have bound (i : Nat) : rank (I a (i+1)) < Normalization.rank s := by
    rw [he i]
    exact lt_of_le_of_lt (rank_le _) (Normalization.rank_lt_step (expandY_step hpos i))
  apply not_le.mpr _ (Order.lt_succ_iff.mp ht)
  change rank (I a m) < Normalization.rank s
  cases m with
  | succ i => exact bound i
  | zero =>
    have pre := laws.path_prefix (I_prefix a (by decide : 0 ≤ 1))
    rcases RankBridge.path_cases pre with eq | p
    · rw [eq]; exact bound 0
    · exact lt_trans (laws.rank_lt_path p) (bound 0)

theorem strict_rank (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hs : s.values = S k d) : rank a ≤ Normalization.rank s ∧ Normalization.rank s < Normalization.rank a :=
  ⟨rank_le_source (by rw [hs]; exact Nat.zero_lt_succ 6) (identity hd hk ha hs),
    R5IBOrder.rank_lt_path (StrictPath.strict hd hk ha hs)⟩

theorem strict (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = [1,k,k+d,k]) :
    iRank (encode a) < bRank (encode a) := by
  obtain ⟨gi,gb⟩ := StrictPath.common hd hk ha
  rw [iRank_eq gi,bRank_eq gb]
  let s : Expr := ⟨S k d,legalS hd hk⟩
  obtain ⟨l,r⟩ := strict_rank hd hk ha (s:=s) rfl
  exact lt_of_le_of_lt l r

theorem endpoint {n : Nat} (hn : 3 ≤ n) (ha : a.values = [1,n+1,n+3,n+1]) :
    IGenerated a ∧ YGenerated a ∧ iRank (encode a) < bRank (encode a) := by
  have hk : 2+2 ≤ n+1 := by omega
  have hd : 2 ≤ 2 := le_rfl
  obtain ⟨gi,gb⟩ := StrictPath.common hd hk ha
  exact ⟨gi,gb,strict hd hk ha⟩

end ZeroY.IBMS.Gap
