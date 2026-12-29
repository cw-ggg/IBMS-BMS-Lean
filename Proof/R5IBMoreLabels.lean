import R5IBMorePlan

/-! 按右秩强归纳，保留右标签沿普通后裔链排列的附加条件。 -/
namespace ZeroY.IBMS.More
open Tree Price Lift RankBridge
set_option autoImplicit false
variable {p s x y X Y z u v q t T U : Expr} {k : Nat} {l r : Sequence} {o : Option Expr}

theorem Blocks.paid (hk : 5 ≤ k) (prev : Blocks k p s x y l r o) (left : Put x (tip 4 q) X)
    (right : Put y (crown k ++ shift 3 t) Y) (tags : Match q t) (reach : Down t Y)
    (link : follows o t) (ne : q.values ≠ []) (m : Nat) :
    ∃ Z, Paired k p s (I X m) Z ∧ Normalization.rank Z < Normalization.rank Y := by
  obtain ⟨u,eu,fu⟩ := split_put left
  obtain ⟨v,ev,fv⟩ := split_put right
  have hu := put_at_node eu
  have hv := at_crown hk ev
  have hn := List.length_pos_iff.mpr ne
  cases he : expansionSite q.values with
  | some pair =>
    obtain ⟨h,c⟩ := pair
    have lt := (rank_lt_step (proper_I hn m)).trans_eq tags.2
    obtain ⟨v',pv,eq⟩ := at_rank lt.le
    obtain ⟨Z,hZ⟩ := put_exists ⟨_,hv⟩ v'
    have re := lift_reach ⟨_,hv⟩ fv hZ pv reach
    exact ⟨Z,⟨_,_,_,.snoc prev (put_join eu (Tree.put_I (.inl hu) fu he m)) (put_join ev hZ)
      ⟨.expand tags.1 _,eq.symm⟩ re (link.descend pv)⟩,dock_lt (.inl hv) fv hZ pv (eq.trans_lt lt)⟩
  | none =>
    obtain ⟨t',pt,et,eq⟩ := find_one ((rank_lt_step (proper_I hn 0)).trans_eq tags.2)
    obtain ⟨B,hB⟩ := put_exists ⟨_,hv⟩ t'
    have nt : 0 < t'.values.length := by rw [et]; simp
    have nb : 0 < B.values.length := by rw [put_len hB]; omega
    obtain ⟨ea,ia⟩ := repeat_data eu (l:=[]) (by simp) (by simp) fu (no_site_end he hn) m
    have root := ev
    rw [crown_shape] at root
    obtain ⟨w,rw,hv'⟩ := split_put root
    have eb := (repeat_data rw hv' (by simp; omega) hB et m).1
    have ef := tail_take hB nt
    have down := (path_expand expandY t' 0).trans pt
    have re := lift_reach ⟨_,hv⟩ fv ef down reach
    have pr : Match (expandY q 0) (expandY t' 0) := ⟨.expand tags.1 0,eq⟩
    have b := Blocks.snoc prev (put_join eu (tail_take fu hn)) (put_join ev ef) pr re (link.descend down)
    obtain ⟨l',r',b'⟩ := b.duplicate pr re (n:=m) (X:=expandY X m) (Y:=expandY B m) ea eb
    rw [ia]
    exact ⟨_,⟨l',r',_,b'⟩,lt_of_lt_of_le (Normalization.rank_lt_step (expandY_step nb m))
      (path_le (lift_down ⟨_,hv⟩ fv hB pt))⟩

theorem paired_compare (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (hs : Base s)
    (base : rank p ≤ Normalization.rank s) (b : Paired k p s X Y) (gi : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  induction Y using (InvImage.wf Normalization.rank Ordinal.lt_wf).induction generalizing X with
  | h Y ih =>
    obtain ⟨l,r,o,a⟩ := b
    cases a with
    | nil => exact base
    | @snoc x y _ _ l r o q t prev left right tags reach link =>
      by_cases e : q.values = []
      · have f := empty_right tags e
        have ex : Put x [4] X := by simpa [tip,shift,e] using left
        have ey : Put y (crown k) Y := by simpa [shift,f] using right
        have lt : Normalization.rank y < Normalization.rank Y := by
          apply ordinary.rank_lt_path
          apply (path_cases (ordinary.path_prefix (Put_pre ey))).resolve_left
          intro bad
          have len := congrArg List.length (show Y.values = _ from ey)
          rw [← bad,List.length_append,crown,List.length_append,List.length_singleton] at len; omega
        have gx : IGenerated x := by rw [← zero_put ex,← I_zero]; exact .expand gi _
        have cmp := ih y lt ⟨_,_,_,prev⟩ gx
        have hy := (prev.bases (high_base (by omega) hp) hs).2
        obtain ⟨v,hv,pa⟩ := prev.cover hk hy ey
        exact (prev.bare hk hp hs cmp ex gi hv).trans (path_le pa)
      apply by_children
      intro m
      obtain ⟨v,b',lt⟩ := prev.paid hk left right tags reach link e m
      exact lt_of_le_of_lt (ih _ lt b' (.expand gi _)) lt

end ZeroY.IBMS.More
