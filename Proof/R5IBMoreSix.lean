import R5IBMoreLabels

/-! 两侧在差 2 处同时展开，得到一般 n 的新闭段。 -/
namespace ZeroY.IBMS.More
open Tree Price Lift RankBridge YesMetaZFC.BMS
open scoped Ordinal
set_option autoImplicit false
variable {p s x y X Y z u v q t T U : Expr} {k n : Nat} {L H : ValidArray}

theorem six_room (hp : Price.High p.values 4) (hx : Put p [4] x) (e : Put x [6] X) : Room 4 x X := by
  have bp : Base p := ⟨hp.1,fun j a b => (by decide : 3 ≤ 4).trans (hp.2 j a b)⟩
  have stem : Stem x 4 p.values.length := by
    refine ⟨put_base bp hx (by simp),by decide,put_at_node hx,.inr (by simp [show x.values = _ from hx]),?_⟩
    intro z pre
    have f := four_at hp hx pre
    refine ⟨.inr (.single f.1),?_⟩
    rintro j (rfl|anc)
    · have l := (put_at_node hx).1.trans_le pre.length_le
      exact .inr (by change 2 ≤ StrictPath.V z 1 _; rw [(StrictPath.root_column (a:=z) l f.1 f.2 (by decide : 1+2 ≤ 4)).1]; decide)
    exact .inl (Gap.root_only f.1 anc)
  exact stem.room (l:=[]) (by simp) (by simp) e

theorem compare_six (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (hs : Base s)
    (base : rank p ≤ Normalization.rank s) (hX : Put p [4,6] X) (gi : IGenerated X)
    (hY : Put s (crown k ++ [5]) Y) : rank X ≤ Normalization.rank Y := by
  obtain ⟨x,hx,ex⟩ := split_put (l:=[4]) (u:=[6]) hX
  obtain ⟨y,hy,ey⟩ := split_put hY
  have a := six_room (high_base (by omega) hp) hx ex
  have b := crown_room hk hs hy ey
  have pos := hs.1.trans_le (Put_pre hY).length_le
  have gen (m : Nat) : IGenerated (expandY X m) := (a.2 m).2 ▸ IGenerated.expand gi m
  have step {A B q t : Expr} (tag : Match q t) (u : Put x (shift 4 q) A)
      (v : Put y (shift 3 t) B) (reach : Down t B) (g : IGenerated A) :
      rank A ≤ Normalization.rank B := by
    have rel : Paired k p s A B :=
      ⟨_,_,_,.snoc .nil (put_join hx u) (put_join hy v) tag reach (by simp [follows])⟩
    exact paired_compare hk hp hs base rel g
  apply by_children
  intro m
  rw [(a.2 m).2]
  refine lt_of_le_of_lt ?_ (Normalization.rank_lt_step (expandY_step pos m))
  induction m with
  | zero =>
    refine step empty_pair ?_ ?_ (ordinary.path_prefix List.nil_prefix) (gen 0)
    · rw [zero_put ex]; simp [Put,shift,Expr.empty]
    · rw [zero_put ey]; simp [Put,shift,Expr.empty]
  | succ m ih =>
    obtain ⟨t,down,eq⟩ := at_rank ih
    obtain ⟨v,hv⟩ := put_exists b.1 t
    have path := lift_down b.1 (b.2 m).1 hv down
    have reach := lift_reach b.1 (b.2 m).1 hv down (ordinary.path_prefix (ordinary_prefix Y (Nat.le_succ m)))
    exact (step ⟨gen m,eq.symm⟩ (a.2 m).1 hv reach (gen _)).trans (path_le path)

theorem six_bound (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (hX : Put p [4,6] X) (gi : IGenerated X) :
    rank X < Normalization.rank p := by
  obtain ⟨s,y,hs,cmp,hy,path⟩ := witness (by omega : 4 ≤ k) hp
  obtain ⟨v,hv,pv⟩ := crown_five hk hy
  exact lt_of_le_of_lt ((compare_six hk hp hs cmp hX gi hv).trans (path_le pv)) (ordinary.rank_lt_path path)

theorem interval_six (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, Put p [4,6] z ∧ StrictInterval (encode p) (encode z) := by
  obtain ⟨pi,py⟩ := StrictPath.common le_rfl (by omega : 2+2 ≤ k) hp
  obtain ⟨z,hz,i,o⟩ := common_six hk hp
  obtain ⟨u,a,b⟩ := split_put (l:=[4]) (u:=[6]) hz
  exact ⟨z,hz,native_interval pi py i o (exprLt_trans (snoc_lt a) (snoc_lt b)) (six_bound hk hp hz i)⟩

theorem native_four_six (hn : 4 ≤ n) (hl : L.raw = lower n)
    (hr : H.raw = encodeRaw [1,n+1,n+3,n+1,4,6]) : StrictInterval L H := by
  have h : 3 ≤ n := by omega
  let a := Threshold.start n h
  have ha : a.values = Gap.A (n+1) 2 := rfl
  obtain ⟨z,e,r⟩ := interval_six (by omega : 5 ≤ n+1) ha
  have el : L = encode a := ValidArray.ext (hl.trans (Threshold.start_raw h).symm)
  have er : H = encode z := ValidArray.ext (by rw [hr,encode_raw_eq_encodeRaw,show z.values = _ from e]; rfl)
  rwa [el,er]

def right (n : Nat) : Sequence := if n=3 then [1,4,6,4,5] else [1,n+1,n+3,n+1,4,6]

theorem native_closed (hn : 3 ≤ n) (hl : L.raw = lower n) (hr : H.raw = encodeRaw (right n)) :
    StrictInterval L H ∧ iRank H + ω ≤ bRank L := by
  have strict : StrictInterval L H := by
    unfold right at hr
    split at hr
    · subst n; exact native_three hl hr
    · exact native_four_six (by omega) hl hr
  refine ⟨strict,?_⟩
  have el : L = encode (Threshold.start n hn) := ValidArray.ext (hl.trans (Threshold.start_raw hn).symm)
  have c := strict.2.2.2.2.2.1
  have gy : YGenerated (Threshold.start n hn) :=
    (StrictPath.common (k:=n+1) (d:=2) le_rfl (by omega) rfl).2
  rw [el,bRank_eq gy] at c ⊢
  exact Ascent.gap (Gap.siteA (k:=n+1) (d:=2) le_rfl (by omega) rfl) c

end ZeroY.IBMS.More
