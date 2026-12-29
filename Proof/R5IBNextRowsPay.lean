import R5IBNextRowsPlan

/-! 标签下降和差 2 的末叶展开。 -/
namespace ZeroY.IBMS.Next
open Tree Price RankBridge StrictPath More Lift Relation
set_option autoImplicit false
variable {p s x y X Y z u v q t T U : Expr} {k j i : Nat} {o : Option (Nat × Expr)} {l r w : Sequence}

theorem Rows.paid (hk : 5 ≤ k) (prev : Rows k p s x y l r o) (left : Put x (row 4 j q) X)
    (right : Put y (wing k j ++ shift 3 t) Y) (tags : Match q t) (reach : Down t Y)
    (link : followsRow o j t) (ne : q.values ≠ []) (m : Nat) :
    ∃ Z, RowPair k p s (I X m) Z ∧ Normalization.rank Z < Normalization.rank Y := by
  obtain ⟨u,eu,fu⟩ := split_put left
  obtain ⟨v,ev,fv⟩ := split_put right
  have hu := row_at eu
  have hv := wing_at hk ev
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
    obtain ⟨u',ux,tail⟩ := split_put eu
    obtain ⟨ea,ia⟩ := repeat_data ux tail (by simp [List.mem_replicate]) fu (no_site_end he hn) m
    have root : Put y ([3] ++ ([k+3,k+5,k+3,8] ++ List.replicate j 5)) v := ev
    obtain ⟨w,rw,hv'⟩ := split_put root
    have eb := (repeat_data rw hv' (by simp [List.mem_replicate];omega) hB et m).1
    have ef := tail_take hB nt
    have down := (path_expand expandY t' 0).trans pt
    have re := lift_reach ⟨_,hv⟩ fv ef down reach
    have pr : Match (expandY q 0) (expandY t' 0) := ⟨.expand tags.1 0,eq⟩
    have b := Rows.snoc prev (put_join eu (tail_take fu hn)) (put_join ev ef) pr re (link.descend down)
    obtain ⟨l',r',b'⟩ := b.duplicate pr re (n:=m) (X:=expandY X m) (Y:=expandY B m) ea eb
    rw [ia]
    exact ⟨_,⟨l',r',_,b'⟩,lt_of_lt_of_le (Normalization.rank_lt_step (expandY_step nb m))
      (path_le (lift_down ⟨_,hv⟩ fv hB pt))⟩

theorem row_room (hp : Price.High p.values 4) (hx : Put p (stem 4 j) x) (e : Put x [6] X) : Room 4 x X := by
  obtain ⟨a,hx,ax⟩ := split_put hx
  have bp : Base p := ⟨hp.1,fun j a b => (by decide : 3 ≤ 4).trans (hp.2 j a b)⟩
  have stem : Stem a 4 p.values.length := by
    refine ⟨put_base bp hx (by simp),by decide,put_at_node hx,.inr (by simp [show a.values = _ from hx]),?_⟩
    intro z pre
    have f := four_at hp hx pre
    refine ⟨.inr (.single f.1),?_⟩
    rintro j (rfl|anc)
    · have l := (put_at_node hx).1.trans_le pre.length_le
      exact .inr (by change 2 ≤ StrictPath.V z 1 _; rw [(StrictPath.root_column (a:=z) l f.1 f.2 (by decide : 1+2 ≤ 4)).1]; decide)
    exact .inl (Gap.root_only f.1 anc)
  exact stem.room ax (by simp [List.mem_replicate]) e

theorem wing_room (hk : 5 ≤ k) (hs : Base s) (e : Put s (wing k j) x) (a : Put x [5] X) : Room 3 x X := by
  have h : Put s ([3] ++ ([k+3,k+5,k+3,8] ++ List.replicate j 5)) x := e
  obtain ⟨v,l,r⟩ := split_put h
  have st : Stem v 3 s.values.length :=
    (stem_base hs).extend le_rfl (fun _ => rfl) (l:=[]) (by simp) (by simp) l
  exact st.room r (by simp [List.mem_replicate];omega) a

theorem pay_leaf (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (hs : Base s)
    (prev : Rows k p s x y l r o) (left : Put x (stem 4 (j+1)) X) (right : Put y (wing k (j+1)) Y)
    (link : followsRow o (j+1) t) (gi : IGenerated X)
    (ih : ∀ A B, Normalization.rank B < Normalization.rank Y → RowPair k p s A B → IGenerated A →
      rank A ≤ Normalization.rank B) : rank X ≤ Normalization.rank Y := by
  rw [stem_step] at left
  have e : wing k (j+1) = wing k j ++ [5] := by rw [wing,wing,List.replicate_succ',List.append_assoc]
  rw [e] at right
  obtain ⟨u,hx,ex⟩ := split_put left
  obtain ⟨v,hy,ey⟩ := split_put right
  have b := prev.bases (high_base (by omega) hp) hs
  have a := row_room b.1 hx ex
  have c := wing_room hk b.2 hy ey
  have pos := b.2.1.trans_le (Put_pre right).length_le
  have gen (m : Nat) : IGenerated (expandY X m) := (a.2 m).2 ▸ IGenerated.expand gi m
  have step {A B q t : Expr} (tag : Match q t) (a' : Put u (shift 4 q) A)
      (b' : Put v (shift 3 t) B) (reach : Down t B) (g : IGenerated A) (lt : Normalization.rank B < Normalization.rank Y) :
      rank A ≤ Normalization.rank B := by
    exact ih A B lt ⟨_,_,_,.snoc prev (put_join hx a') (put_join hy b') tag reach (link.lower _)⟩ g
  have lt (m : Nat) := Normalization.rank_lt_step (expandY_step pos m)
  apply by_children
  intro m
  rw [(a.2 m).2]
  refine lt_of_le_of_lt ?_ (lt m)
  induction m with
  | zero =>
    refine step empty_pair ?_ ?_ (ordinary.path_prefix List.nil_prefix) (gen 0) (lt _)
    · rw [zero_put ex];simp [Put,shift,Expr.empty]
    · rw [zero_put ey];simp [Put,shift,Expr.empty]
  | succ m ind =>
    obtain ⟨t,down,eq⟩ := at_rank ind
    obtain ⟨v,hv⟩ := put_exists c.1 t
    have path := lift_down c.1 (c.2 m).1 hv down
    have reach := lift_reach c.1 (c.2 m).1 hv down (ordinary.path_prefix (ordinary_prefix Y (Nat.le_succ m)))
    exact (step ⟨gen m,eq.symm⟩ (a.2 m).1 hv reach (gen _) (lt_of_le_of_lt (path_le path) (lt _))).trans (path_le path)

end ZeroY.IBMS.Next
