import R5IBTreeFill

/-! 切口是尚未封闭的一棵树的根。 -/
namespace ZeroY.IBMS.Tree
open Gap Lift Forest
set_option autoImplicit false
variable {p s X Y T U u v w z A B : Expr} {a b c d h i j k l : Nat} {R : Expr → Expr → Prop}

theorem open_anc (op : Opened X Y p s a i j) (front : Front R l a p s T U)
    (L : Put T [l] X) (H : Put U [l] Y) : Ancestor (P X.values 0) (lastCol X) i ∧
      Ancestor (P Y.values 0) (lastCol Y) j := by
  induction front generalizing i j with
  | @tip a p s T U gap root prev =>
    obtain ⟨_,_,hl,hr,bl,br⟩ := Price.paired_parts prev
    have ix : lastCol X = T.values.length := by unfold Put at L; simp [lastCol,L]
    have jy : lastCol Y = U.values.length := by unfold Put at H; simp [lastCol,H]
    rw [ix,jy]
    exact ⟨.single (stem_parent op.left gap root hl (fun _ e => (bl _ e).1) L (List.prefix_refl _)).1,
      .single (stem_parent op.right gap root hr (fun _ e => (br _ e).1) H (List.prefix_refl _)).1⟩
  | @branch a b p s x y u v T U gap root prev left right child ih =>
    obtain ⟨_,_,hl,hr,bl,br⟩ := Price.paired_parts prev
    obtain ⟨_,_,hu,hv⟩ := child.parts'
    have ux : u.values <+: X.values := (show u.values <+: T.values from ⟨_,hu.symm⟩).trans ⟨_,Eq.symm L⟩
    have vy : v.values <+: Y.values := (show v.values <+: U.values from ⟨_,hv.symm⟩).trans ⟨_,Eq.symm H⟩
    obtain ⟨ax,ay⟩ := ih (opened_child op gap root prev left right ux vy) L H
    exact ⟨.tail ax (stem_parent op.left gap root hl (fun _ e => (bl _ e).1) left ux).1,
      .tail ay (stem_parent op.right gap root hr (fun _ e => (br _ e).1) right vy).1⟩

theorem anc_val (h : Ancestor (P X.values 0) i j) : V X.values 0 j < V X.values 0 i := by
  unfold P mountainParent at h
  rw [layerParent_eq_nearestSmaller] at h
  exact (nearestSmaller_ancestor_record (fun h => linearParent_leftward h) h).1

private theorem cut_unique (hc : Ancestor (P X.values 0) (lastCol X) c)
    (hb : Ancestor (P X.values 0) (lastCol X) b) (par : P X.values 0 b = some i)
    (lo : V X.values 0 i < V X.values 0 c) (hi : V X.values 0 c ≤ V X.values 0 b) : b = c := by
  rcases lt_trichotomy b c with lt|eq|lt
  · exact False.elim (not_lt.mpr hi (anc_val (ancestor_of_common_target (left _ _) hb hc lt)))
  · exact eq
  · have a := ancestor_of_common_target (left _ _) hc hb lt
    rcases ancestor_eq_or_below_parent par a with rfl|e
    · omega
    · exact False.elim (not_lt.mpr lo.le (anc_val e))

theorem cut_aux (st : Setup X Y h c d) (op : Opened X Y p s a i j)
    (front : Front R l a p s T U) (L : Put T [l] X) (H : Put U [l] Y) (lt : a < V X.values 0 c) :
    ∃ t u v, Opened X Y u v t c d ∧ u.values.length = c+1 ∧ v.values.length = d+1 ∧ Front R l t u v T U := by
  have ax := parent_bottom X (expansionSite_parent st.lx)
  have ay := parent_bottom Y (expansionSite_parent st.ly)
  have val := (sync_tied _ _ _ _).value st.head
  induction front generalizing i j with
  | @tip a p s T U gap root prev =>
    obtain ⟨_,_,hl,_,bl,_⟩ := Price.paired_parts prev
    obtain ⟨par,_,vi⟩ := stem_parent op.left gap root hl (fun _ e => (bl _ e).1) L (List.prefix_refl _)
    rw [show T.values.length = X.values.length-1 by unfold Put at L; simp [L]] at par
    rcases ancestor_eq_or_below_parent par ax with rfl|e
    · omega
    · have := anc_val e; omega
  | @branch a b p s x y u v T U gap root prev left right child ih =>
    obtain ⟨_,_,hl,hr,bl,br⟩ := Price.paired_parts prev
    obtain ⟨_,_,hu,hv⟩ := child.parts'
    have ux : u.values <+: X.values := (show u.values <+: T.values from ⟨_,hu.symm⟩).trans ⟨_,Eq.symm L⟩
    have vy : v.values <+: Y.values := (show v.values <+: U.values from ⟨_,hv.symm⟩).trans ⟨_,Eq.symm H⟩
    have op' := opened_child op gap root prev left right ux vy
    rcases lt_or_ge b (V X.values 0 c) with low|high
    · exact ih op' L H low
    obtain ⟨ancX,ancY⟩ := open_anc op' child L H
    obtain ⟨parX,bx,ix⟩ := stem_parent op.left gap root hl (fun _ e => (bl _ e).1) left ux
    obtain ⟨parY,by',iy⟩ := stem_parent op.right gap root hr (fun _ e => (br _ e).1) right vy
    have ex := cut_unique ax ancX parX (by omega) (by omega)
    have ey := cut_unique ay ancY parY (by omega) (by omega)
    refine ⟨b,u,v,?_,?_,?_,child⟩
    · rw [← ex,← ey]; exact op'
    · unfold Put at left; simp [left,ex]
    · unfold Put at right; simp [right,ey]

theorem end_view (hs : expansionSite X.values = some (h,c)) (L : Put T [l] X) (k : Nat) :
    view X c k (k+1) T = expandY X (k+1) := by
  apply Expr.ext
  change (expandY X (k+1)).values.take _ = _
  rw [col,show T.values.length = lastCol X by unfold Put at L; simp [lastCol,L],← child_len hs,List.take_length]

theorem Setup.rest (st : Setup X Y h c d) (op : Opened X Y p s a c d)
    (lx : p.values.length = c+1) (ly : s.values.length = d+1)
    (front : Front R l a p s T U) (L : Put T [l] X) (H : Put U [l] Y) (empty : R Expr.empty Expr.empty)
    (hb : b ≤ k+1) : WithRest X Y c d k b R T U (expandY X (k+1)) (expandY Y (k+1)) := by
  induction hb using Nat.decreasingInduction with
  | self => exact .inl ⟨(end_view st.lx L k).symm,(end_view st.ly H k).symm⟩
  | of_succ b hb ih =>
    have g := st.fill op (.inr ⟨le_rfl,le_rfl⟩) hb empty front L H ih
    unfold view at g
    rw [lx,ly,show col X c (b+1) (c+1) = col X c (b+1) c+1 by unfold col; omega,
      show col Y d (b+1) (d+1) = col Y d (b+1) d+1 by unfold col; omega] at g
    exact .inr ⟨Nat.le_of_succ_le_succ hb,g⟩

theorem wide_pair (hp : Base p) (hs : Base s) (front : Front R l 1 p s T U)
    (L : Put T [l] X) (H : Put U [l] Y) (wide : Wide l T) (empty : R Expr.empty Expr.empty) (k : Nat) :
    Pair R p s (expandY X (k+1)) (expandY Y (k+1)) := by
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
  obtain ⟨_,_,_,opening,ix',jy',inner⟩ := cut_aux st op front L H high
  have rest := st.rest opening ix' jy' inner L H empty (Nat.zero_le (k+1))
  have g := st.fill op (.inl rfl) (Nat.zero_le _) empty front L H rest
  rw [oldnode op.left.place px ix,oldview px ix,oldview sy jy] at g
  exact g

end ZeroY.IBMS.Tree
