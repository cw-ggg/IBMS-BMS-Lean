import R5IBTreeGrove

/-! 把下一块安在本块原末叶的父节点上。 -/
namespace ZeroY.IBMS.Tree
open Gap Lift RankBridge
set_option autoImplicit false
variable {p s X Y T U u v w z A B : Expr} {a b c d h i j k l : Nat} {R : Expr → Expr → Prop}

def Inside (c d b i j : Nat) : Prop := b = 0 ∨ c ≤ i ∧ d ≤ j

def WithRest (X Y : Expr) (c d k b : Nat) (R : Expr → Expr → Prop) (T U A B : Expr) : Prop :=
  (A = view X c k b T ∧ B = view Y d k b U) ∨ (b ≤ k ∧
    Grove R (node X c k (b+1) c) 0 ((expandY X (k+1)).take (col X c (b+1) c+1))
      ((expandY Y (k+1)).take (col Y d (b+1) d+1)) A B)

theorem Setup.tip_prev (st : Setup X Y h c d) (op : Opened X Y p s a i j)
    (inside : Inside c d b i j) (bound : b ≤ k+1) (g : Grove R a l p s T U)
    (L : Put T [l] X) (H : Put U [l] Y) :
    Grove R (node X c k b i) 0 (view X c k b p) (view Y d k b s) (view X c k b T) (view Y d k b U) := by
  have pt : T.values <+: X.values := ⟨_,Eq.symm L⟩
  have pu : U.values <+: Y.values := ⟨_,Eq.symm H⟩
  have ix : T.values.length = lastCol X := by unfold Put at L; simp [lastCol,L]
  have jy : U.values.length = lastCol Y := by unfold Put at H; simp [lastCol,H]
  cases b with
  | succ b =>
    obtain ⟨il,jl⟩ := inside.resolve_left (by omega)
    exact st.grove op il jl bound g pt pu ix.le jy.le
  | zero =>
    obtain ⟨_,_,hl,hr,_⟩ := parts g
    have pp : p.values <+: T.values := ⟨_,hl.symm⟩
    have ps : s.values <+: U.values := ⟨_,hr.symm⟩
    have ip := pp.length_le.trans ix.le
    have js := ps.length_le.trans jy.le
    rw [oldview pt ix.le,oldview pu jy.le,oldview (pp.trans pt) ip,oldview (ps.trans pu) js,
      oldnode op.left.place (pp.trans pt) ip]
    exact lower g (Nat.zero_le _)

theorem next_col (hs : expansionSite X.values = some (h,c)) (L : Put T [l] X) :
    col X c b T.values.length = col X c (b+1) c := by
  have ix : T.values.length = lastCol X := by unfold Put at L; simp [lastCol,L]
  have lx : c < lastCol X := expansionSite_root_lt hs
  unfold col width; rw [Nat.succ_mul]; omega

theorem next_put (hs : expansionSite X.values = some (h,c)) (L : Put T [l] X) (bound : b ≤ k) :
    Put (view X c k b T) [node X c k (b+1) c] ((expandY X (k+1)).take (col X c (b+1) c + 1)) := by
  have lt : col X c (b+1) c < (expandY X (k+1)).values.length := by
    rw [child_len hs]; exact col_lt (expansionSite_root_lt hs) (Nat.succ_le_succ bound)
  unfold Put view node
  rw [next_col hs L,base]
  exact StrictPath.take_step _ _ lt

theorem Setup.fill_tip (st : Setup X Y h c d) (op : Opened X Y p s a i j)
    (inside : Inside c d b i j) (bound : b ≤ k+1) (empty : R Expr.empty Expr.empty)
    (gap : a+2 ≤ l) (root : a=1 → l=3) (g : Grove R a l p s T U)
    (L : Put T [l] X) (H : Put U [l] Y) (rest : WithRest X Y c d k b R T U A B) :
    Grove R (node X c k b i) 0 (view X c k b p) (view Y d k b s) A B := by
  have prev := st.tip_prev op inside bound g L H
  rcases rest with ⟨rfl,rfl⟩|⟨hb,gs⟩
  · exact prev
  have ix : T.values.length = lastCol X := by unfold Put at L; simp [lastCol,L]
  have cx : c < lastCol X := expansionSite_root_lt st.lx
  have dy : d < lastCol Y := expansionSite_root_lt st.ly
  obtain ⟨_,_,hl,_,bl,_⟩ := Price.paired_parts g
  have par := (stem_parent op.left gap root hl (fun _ e => (bl _ e).1) L (List.prefix_refl _)).1
  rw [ix] at par
  have ci : c ≤ i := by
    rcases Forest.ancestor_eq_or_below_parent par (block_anc st.lx cx le_rfl) with rfl|path
    · exact le_rfl
    · exact (Forest.ancestor_lt (Gap.left _ _) path).le
  have cp := ordinary_bottom st.lx st.pos le_rfl cx (Nat.succ_le_succ hb) (j:=i) (by rw [if_pos rfl]; exact par)
  rw [if_pos rfl] at cp
  have val := ordinary_gap st.lx st.pos le_rfl cx (Nat.succ_le_succ hb)
    (visible_gap st.head.visible st.cx) st.large
  have gip := edge_gap cp val
  have ne := st.no_root (Gap.left _ _ par) op.link.visible ci bound
  have pp : p.values.length ≤ lastCol X := by rw [← ix,hl,List.length_append]; omega
  have ip := op.left.place.1
  have lt := view_len st.lx bound ix.le
  rw [next_col st.lx L] at lt
  have idx : col X c b i < (view X c k b p).values.length := by
    rw [view_len st.lx bound pp]; unfold col; omega
  have gf := raise_prev prev (X:=expandY X (k+1)) (List.take_prefix ..) idx (by rw [lt]; exact cp)
  rw [lt] at gf
  have same : node X c k (b+1) c = node Y d k (b+1) d :=
    (st.sync st.pos k).value (.new st.head le_rfl le_rfl cx dy (by omega) (Nat.succ_le_succ hb))
  have yr := next_put st.ly H hb
  rw [← same] at yr
  exact .snoc gip (Nat.zero_le _) (fun e => (ne e).elim) gf (next_put st.lx L hb) yr gs empty
    (by simp [Put,shift,Expr.empty]) (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)

theorem Setup.fill (st : Setup X Y h c d) (op : Opened X Y p s a i j)
    (inside : Inside c d b i j) (bound : b ≤ k+1) (empty : R Expr.empty Expr.empty)
    (front : Front R l a p s T U) (L : Put T [l] X) (H : Put U [l] Y)
    (rest : WithRest X Y c d k b R T U A B) :
    Grove R (node X c k b i) 0 (view X c k b p) (view Y d k b s) A B := by
  induction front generalizing i j with
  | tip gap root g => exact st.fill_tip op inside bound empty gap root g L H rest
  | @branch a t p s x y u v T U gap root prev left right child ih =>
    obtain ⟨_,_,hx,hy,_⟩ := parts prev
    obtain ⟨_,_,hu,hv⟩ := child.parts'
    have ut : u.values <+: T.values := ⟨_,hu.symm⟩
    have vu : v.values <+: U.values := ⟨_,hv.symm⟩
    have ux := ut.trans (show T.values <+: X.values from ⟨_,Eq.symm L⟩)
    have vy := vu.trans (show U.values <+: Y.values from ⟨_,Eq.symm H⟩)
    have xu : x.values <+: u.values := ⟨_,Eq.symm left⟩
    have yv : y.values <+: v.values := ⟨_,Eq.symm right⟩
    have px : p.values <+: x.values := ⟨_,hx.symm⟩
    have sy : s.values <+: y.values := ⟨_,hy.symm⟩
    have ip := op.left.place.1
    have js := op.right.place.1
    have op' := opened_child op gap root prev left right ux vy
    have ix : T.values.length = lastCol X := by unfold Put at L; simp [lastCol,L]
    have jy : U.values.length = lastCol Y := by unfold Put at H; simp [lastCol,H]
    have lu := ut.length_le.trans ix.le
    have lv := vu.length_le.trans jy.le
    have lx : x.values.length < lastCol X := by unfold Put at left; rw [left,List.length_append,List.length_singleton] at lu; omega
    have ly : y.values.length < lastCol Y := by unfold Put at right; rw [right,List.length_append,List.length_singleton] at lv; omega
    have lp := px.length_le
    have ls := sy.length_le
    have inside' : Inside c d b x.values.length y.values.length := by unfold Inside at *; omega
    have g := ih op' inside' L H rest
    have step : ∀ {a' t' : Nat} {p' s' x' y' u' v' : Expr}, a'+2 ≤ t' → (a'=1 → t'=3) →
        Grove R a' t' p' s' x' y' → Put x' [t'] u' → Put y' [t'] v' → Grove R t' 0 u' v' A B →
        Grove R a' 0 p' s' A B := fun gg rr before one two after =>
      .snoc gg (Nat.zero_le _) rr before one two after empty (by simp [Put,shift,Expr.empty])
        (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)
    cases b with
    | zero =>
      have preX := px.trans (xu.trans ux)
      have preY := sy.trans (yv.trans vy)
      have ip' := lp.trans lx.le
      have js' := ls.trans ly.le
      rw [oldnode op.left.place preX ip',oldview preX ip',oldview preY js']
      rw [oldnode op'.left.place ux lu,oldview ux lu,oldview vy lv] at g
      exact step gap root prev left right g
    | succ b =>
      obtain ⟨il,jl⟩ := inside.resolve_left (by omega)
      have sp := st.grove op il jl bound prev (xu.trans ux) (yv.trans vy) lx.le ly.le
      obtain ⟨gg,rr,before,one,two⟩ := st.view_child op gap root prev left right ux vy lx ly il jl bound sp
      exact step gg rr before one two g

end ZeroY.IBMS.Tree
