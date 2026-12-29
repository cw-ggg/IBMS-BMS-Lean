import R5IBTreeCut

/-! 首次新增列以后的子森林，连同对原标签的可达性。 -/
namespace ZeroY.IBMS.Tree
open Gap Lift RankBridge
set_option autoImplicit false
variable {p s X Y T U : Expr} {a l h c k : Nat} {R : Expr → Expr → Prop} {F : Freeze}

theorem mark_old (front : Front R l a p s T U) :
    Front (fun q t => R q t ∧ Down t U) l a p s T U := by
  induction front with
  | tip gap root prev => exact .tip gap root (relabel prev fun _ _ h d => ⟨h,d⟩)
  | @branch a b p s x y u v T U gap root prev left right child ih =>
    obtain ⟨_,_,_,hu⟩ := child.parts'
    have d : Down y U := ordinary.path_prefix (pre_trans right ⟨_,hu.symm⟩)
    exact .branch gap root (relabel prev fun _ _ h e => ⟨h,e.trans d⟩) left right ih

theorem first_node (L : Put T [l] X) (hs : expansionSite X.values = some (h,c)) (k : Nat) :
    node X c k 1 c = l-1 := by
  have e := StrictPath.first_value hs (F:=∅) (m:=k) (.inl rfl) (Nat.zero_le _) _ le_rfl
  have hc : c < lastCol X := expansionSite_root_lt hs
  have hl : T.values.length = lastCol X := by unfold Put at L; simp [lastCol,L]
  have v : StrictPath.V X 0 (X.values.length-1) = l := by
    unfold lastCol at hl; rw [← hl]; exact head_val L (List.prefix_refl _)
  rw [if_pos rfl,v] at e
  rw [node,base,← frozen_empty,frozen_at_site hs,show col X c 1 c = X.values.length-1 by
    unfold col width lastCol; rw [Nat.one_mul]; unfold lastCol at hc; omega]
  unfold StrictPath.W at e
  omega

theorem wide_body (hp : Base p) (hs : Base s) (front : Front R l 1 p s T U)
    (L : Put T [l] X) (H : Put U [l] Y) (wide : Wide l T) (empty : R Expr.empty Expr.empty) (k : Nat) :
    ∃ u v, Put T [l-1] u ∧ Put U [l-1] v ∧
      Grove (fun q t => R q t ∧ Down t U) (l-1) 0 u v (expandY X (k+1)) (expandY Y (k+1)) := by
  obtain ⟨tie,large⟩ := front_tied hp hs front L H wide
  obtain ⟨h,c,d,lx,ly,pos,cx,dy,t⟩ := tie.site large
  have forget {i j : Nat} (e : Tied X Y p.values.length s.values.length i j) : Tied X Y 0 0 i j := by
    induction e with
    | base x y => exact .base x y
    | child _ _ _ ex ey eq gap root ih => exact .child ih (Nat.zero_le _) (Nat.zero_le _) ex ey eq gap root
  have st : Setup X Y h c d := ⟨⟨lx,ly,forget tie,forget t⟩,pos,hp.1.trans_le cx,hs.1.trans_le dy,large⟩
  obtain ⟨_,_,xt,yu⟩ := front.parts'
  have pt : p.values <+: T.values := ⟨_,xt.symm⟩
  have su : s.values <+: U.values := ⟨_,yu.symm⟩
  have px := pt.trans (show T.values <+: X.values from ⟨_,Eq.symm L⟩)
  have sy := su.trans (show U.values <+: Y.values from ⟨_,Eq.symm H⟩)
  have ix : p.values.length ≤ lastCol X := pt.length_le.trans (by unfold Put at L; simp [lastCol,L])
  have jy : s.values.length ≤ lastCol Y := su.length_le.trans (by unfold Put at H; simp [lastCol,H])
  have op : Opened X Y p s 1 0 0 := ⟨stem_base hp,stem_base hs,.base (hp.1.trans_le px.length_le)
    (hs.1.trans_le sy.length_le)⟩
  have high : 1 < V X.values 0 c := by
    have e := visible_gap st.head.visible st.cx
    cases p0 : P X.values 0 c with
    | none => rw [step (r:=0) st.head.visible.valid,p0] at e; contradiction
    | some w => have := edge_gap p0 e; omega
  obtain ⟨_,_,_,opening,ix',jy',inner⟩ := cut_aux st op (mark_old front) L H high
  have emp : R Expr.empty Expr.empty ∧ Down Expr.empty U := ⟨empty,ordinary.path_prefix List.nil_prefix⟩
  have rest := st.rest opening ix' jy' inner L H emp (Nat.succ_pos k)
  have g := st.fill opening (.inr ⟨le_rfl,le_rfl⟩) (Nat.succ_pos k) emp inner L H rest
  unfold view at g
  rw [ix',jy',show col X c 1 (c+1) = col X c 1 c+1 by unfold col; omega,
    show col Y d 1 (d+1) = col Y d 1 d+1 by unfold col; omega,first_node L lx] at g
  have left := next_put lx L (Nat.zero_le k)
  have right := next_put ly H (Nat.zero_le k)
  rw [oldview (show T.values <+: X.values from ⟨_,Eq.symm L⟩) (by unfold Put at L; simp [lastCol,L]),first_node L lx] at left
  rw [oldview (show U.values <+: Y.values from ⟨_,Eq.symm H⟩) (by unfold Put at H; simp [lastCol,H]),first_node H ly] at right
  exact ⟨_,_,left,right,g⟩

end ZeroY.IBMS.Tree
