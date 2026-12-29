import R5IBTreeFront
import R5IBTreeCargo

/-! 对每块内的可见节点同时维护旧、新父边。 -/
namespace ZeroY.IBMS.Tree
open Gap Lift
set_option autoImplicit false
variable {p s X Y T U u v w z : Expr} {a b c d h i j k t : Nat} {R : Expr → Expr → Prop}

structure Setup (X Y : Expr) (h c d : Nat) : Prop extends Along X Y 0 0 h c d where
  pos : 0 < h
  cx : 0 < c
  dy : 0 < d
  large : 2 < V X.values 1 (lastCol X)

structure Opened (X Y p s : Expr) (a i j : Nat) : Prop where
  left : Stem p a i
  right : Stem s a j
  link : Tied X Y 0 0 i j

def view (X : Expr) (c k b : Nat) (p : Expr) := (expandY X (k+1)).take (col X c b p.values.length)
def node (X : Expr) (c k b i : Nat) := V (expandY X (k+1)).values 0 (col X c b i)

theorem pre_trans {l : Sequence} (pl : Put p l T) (px : T.values <+: X.values) : p.values <+: X.values :=
  (show p.values <+: T.values from ⟨_,Eq.symm pl⟩).trans px

theorem head_val (pl : Put p [a] T) (px : T.values <+: X.values) : V X.values 0 p.values.length = a := by
  obtain ⟨w,hw⟩ := px
  rw [base,← hw,show T.values = _ from pl,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl

theorem opened_child (op : Opened X Y p s a i j) (gap : a+2 ≤ t) (root : a=1 → t=3)
    (prev : Grove R a t p s T U) (L : Put T [t] u) (H : Put U [t] v)
    (px : u.values <+: X.values) (py : v.values <+: Y.values) :
    Opened X Y u v t T.values.length U.values.length := by
  obtain ⟨_,_,hl,hr,bl,br⟩ := Price.paired_parts prev
  exact ⟨op.left.extend gap root hl (fun _ he => (bl _ he).1) L,
    op.right.extend gap root hr (fun _ he => (br _ he).1) H,
    stem_pair op.left op.right gap root prev L H px py op.link (Nat.zero_le _) (Nat.zero_le _)⟩

theorem oldview (hp : p.values <+: X.values) (lt : p.values.length ≤ lastCol X) :
    view X c k 0 p = p := by
  have pr : p.values <+: (expandY X (k+1)).values := by
    apply List.IsPrefix.trans _ (ordinary_prefix X (Nat.zero_le _))
    rw [expandY_zero]
    apply List.prefix_of_prefix_length_le hp (List.take_prefix ..)
    rw [List.length_take]; exact le_min lt hp.length_le
  apply Expr.ext
  unfold view col
  simp only [Nat.zero_mul,Nat.add_zero]
  exact (List.prefix_iff_eq_take.mp pr).symm

theorem oldnode (hp : At p a i) (pre : p.values <+: X.values) (lt : p.values.length ≤ lastCol X) :
    node X c k 0 i = a := by
  have eq := oldview (c:=c) (k:=k) pre lt
  have pr : p.values <+: (expandY X (k+1)).values := congrArg Expr.values eq ▸ List.take_prefix
    (col X c 0 p.values.length) (expandY X (k+1)).values
  unfold node col
  simp only [Nat.zero_mul,Nat.add_zero]
  exact (pref_row pr 0 hp.1).1.trans hp.2.1

theorem ordinary_gap (hs : expansionSite X.values = some (h,c))
    (pos : 0 < h) (lo : c ≤ i) (hi : i < lastCol X) (bound : b+1 ≤ k+1)
    (old : 2 ≤ V X.values 1 i) (tip : 2 < V X.values 1 (lastCol X)) :
    2 ≤ V (expandY X (k+1)).values 1 (col X c (b+1) i) := by
  rw [← frozen_empty]; exact copied_gap hs (.inl rfl) pos lo hi bound old tip

theorem view_node (hs : expansionSite X.values = some (h,c)) (bound : b ≤ k+1)
    (hi : T.values.length < lastCol X) (pl : Put T [a] u) :
    Put (view X c k b T) [node X c k b T.values.length] (view X c k b u) := by
  have lt : col X c b T.values.length < (expandY X (k+1)).values.length := by
    rw [child_len hs]; exact col_lt hi bound
  have eq : col X c b u.values.length = col X c b T.values.length+1 := by
    unfold Put at pl
    unfold col; rw [pl,List.length_append,List.length_singleton]; omega
  unfold Put view node
  rw [eq,base]; exact StrictPath.take_step _ _ lt

theorem view_len (hs : expansionSite X.values = some (h,c)) (bound : b ≤ k+1)
    (hi : p.values.length ≤ lastCol X) : (view X c k b p).values.length = col X c b p.values.length := by
  change ((expandY X (k+1)).values.take _).length = _
  rw [List.length_take,child_len hs,Nat.min_eq_left]
  have := Nat.mul_le_mul_right (width X c) bound
  unfold col; omega

theorem view_prev (hs : expansionSite X.values = some (h,c)) (bound : b ≤ k+1)
    (hi : p.values.length ≤ lastCol X) (lo : 0 < b) (ge : c ≤ p.values.length)
    (pre : u.values <+: X.values) (lt : u.values.length ≤ lastCol X) :
    u.values <+: (view X c k b p).values := by
  have pu : u.values <+: (expandY X (k+1)).values := by
    have eq := oldview (c:=c) (k:=k) pre lt
    exact congrArg Expr.values eq ▸ List.take_prefix (col X c 0 u.values.length) (expandY X (k+1)).values
  apply List.prefix_of_prefix_length_le pu (show (view X c k b p).values <+: _ from List.take_prefix ..)
  rw [view_len hs bound hi]
  have w := Nat.mul_le_mul_right (width X c) (show 1 ≤ b from lo)
  rw [Nat.one_mul] at w
  unfold col width at *; omega

theorem raise_prev (g : Grove R a 0 p s T U) (pr : T.values <+: X.values)
    (idx : i < p.values.length) (par : P X.values 0 T.values.length = some i) :
    Grove R a (V X.values 0 T.values.length) p s T U := by
  cases g with
  | nil => exact .nil
  | @snoc a _ b p s x y u v w z q t T U gap _ root prev L H kids tag el er dow =>
    obtain ⟨_,_,eq,_,_⟩ := parts prev
    obtain ⟨_,_,ew,_,_⟩ := parts kids
    have pp : u.values <+: T.values := (show u.values <+: w.values from ⟨_,ew.symm⟩).trans ⟨_,Eq.symm el⟩
    have lx : i < x.values.length := by rw [eq,List.length_append]; omega
    have tx : x.values.length < T.values.length := by
      have := pp.length_le
      unfold Put at L; rw [L,List.length_append,List.length_singleton] at this; omega
    have val := head_val L (pp.trans pr)
    unfold P mountainParent at par
    rw [Forest.layerParent_eq_nearestSmaller] at par
    have skip := (Forest.nearestSmaller_some_iff (fun h => linearParent_leftward h)).mp par |>.2.2
      x.values.length (linearParent_ancestor_of_lt tx)
    have bd : V X.values 0 T.values.length ≤ b := by
      rw [← val]; exact not_lt.mp (fun h => not_le.mpr lx (skip h))
    exact .snoc gap bd root prev L H kids tag el er dow

theorem edge_gap (par : P X.values 0 j = some i) (gap : 2 ≤ V X.values 1 j) :
    V X.values 0 i + 2 ≤ V X.values 0 j := by
  rw [step (r:=0) (target_lt par),par] at gap
  change 2 ≤ V X.values 0 j - V X.values 0 i at gap
  omega

theorem visible_gap (t : Visible X 0 i) (hi : 0 < i) : 2 ≤ V X.values 1 i := by
  cases t with
  | base => omega
  | child _ _ _ gap => exact gap

theorem ordinary_bottom (hs : expansionSite X.values = some (h,c)) (pos : 0 < h)
    (lo : c ≤ i) (hi : i < lastCol X) (bound : b+1 ≤ k+1)
    (e : P X.values 0 (if i = c then lastCol X else i) = some j) :
    P (expandY X (k+1)).values 0 (col X c (b+1) i) =
      some (col X c (if i = c then b else b+1) j) := by
  rw [← frozen_empty]; exact copied_bottom hs (.inl rfl) pos lo hi bound e

theorem Setup.no_root (st : Setup X Y h c d) (hi : i < lastCol X) (vis : Visible X 0 i)
    (lo : c ≤ i) (bound : b ≤ k+1) : node X c k b i ≠ 1 := by
  have pos := st.cx
  have lt := col_lt (c:=c) hi bound
  have ix : col X c b i < (expandY X (k+1)).values.length := by rw [child_len st.lx]; exact lt
  have gap := visible_gap vis (by omega)
  have cl : 2 ≤ V (expandY X (k+1)).values 1 (col X c b i) := by
    cases b with
    | succ b => exact ordinary_gap st.lx st.pos lo hi bound gap st.large
    | zero =>
      have e := StrictPath.first_value st.lx (F:=∅) (m:=k) (.inl rfl) st.pos i hi.le
      unfold lastCol at hi
      rw [if_neg hi.ne,Nat.add_zero] at e
      rw [← frozen_empty]
      simp only [col,Nat.zero_mul,Nat.add_zero] at lt ⊢
      exact le_trans gap (le_of_eq (e.symm.trans (actual_row st.lx (.inl rfl) st.pos lt).symm))
  intro one
  rw [step (r:=0) ix,(none_iff (expandY X (k+1)).legal ix).mpr one] at cl
  contradiction

theorem Setup.view_child (st : Setup X Y h c d) (op : Opened X Y p s a i j)
    (gap : a+2 ≤ t) (root : a=1 → t=3) (prev : Grove R a t p s T U)
    (L : Put T [t] u) (H : Put U [t] v) (px : u.values <+: X.values) (py : v.values <+: Y.values)
    (ix : T.values.length < lastCol X) (jy : U.values.length < lastCol Y)
    (il : c ≤ i) (jl : d ≤ j) (bound : b+1 ≤ k+1)
    (g : Grove R (node X c k (b+1) i) 0 (view X c k (b+1) p) (view Y d k (b+1) s)
        (view X c k (b+1) T) (view Y d k (b+1) U)) :
    let t' := node X c k (b+1) T.values.length
    let a' := node X c k (b+1) i
    a' + 2 ≤ t' ∧ (a'=1 → t'=3) ∧
    Grove R a' t' (view X c k (b+1) p) (view Y d k (b+1) s) (view X c k (b+1) T) (view Y d k (b+1) U) ∧
    Put (view X c k (b+1) T) [t'] (view X c k (b+1) u) ∧
    Put (view Y d k (b+1) U) [t'] (view Y d k (b+1) v) := by
  obtain ⟨_,_,hl,hr,bl,br⟩ := Price.paired_parts prev
  have tie := (opened_child op gap root prev L H px py).link
  have pi := op.left.place.1
  have pj := op.right.place.1
  have ip : p.values.length ≤ T.values.length := by rw [hl,List.length_append]; omega
  have jp : s.values.length ≤ U.values.length := by rw [hr,List.length_append]; omega
  have par := (stem_parent op.left gap root hl (fun _ e => (bl _ e).1) L px).1
  have rel := (st.sync st.pos k).value (.new tie (by omega) (by omega) ix jy (by omega) bound)
  have hni : T.values.length ≠ c := by omega
  have cp := ordinary_bottom st.lx st.pos (by omega : c ≤ T.values.length) ix bound
    (j:=i) (by rw [if_neg hni]; exact par)
  rw [if_neg hni] at cp
  have vg := visible_gap tie.visible (by omega)
  have lt := ordinary_gap st.lx st.pos (by omega : c ≤ T.values.length) ix bound vg st.large
  refine ⟨edge_gap cp lt,fun e => (st.no_root (by omega) op.link.visible il bound e).elim,?_,
    view_node st.lx bound ix L,?_⟩
  · have ld := view_len st.lx bound (ip.trans ix.le)
    have lt' := view_len st.lx bound ix.le
    have ph : P (expandY X (k+1)).values 0 (view X c k (b+1) T).values.length = some (col X c (b+1) i) :=
      lt'.symm ▸ cp
    have gd := raise_prev g (X:=expandY X (k+1)) (List.take_prefix ..)
      (by rw [ld]; unfold col; omega : col X c (b+1) i < _) ph
    rw [lt'] at gd; exact gd
  · rw [node,rel]; exact view_node st.ly bound jy H

end ZeroY.IBMS.Tree
