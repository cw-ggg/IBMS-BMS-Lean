import R5IBTreeVisible
import R5IBLiftFront

/-! 由开枝分解导出同步的坏根。 -/
namespace ZeroY.IBMS.Tree
open Gap Lift
set_option autoImplicit false
variable {p s X Y T U u v : Expr} {a b i j n m k : Nat} {R : Expr → Expr → Prop} {l : Sequence}

theorem stem_parent (hp : Stem p a i) (gap : a+2 ≤ b) (root : a=1 → b=3)
    (prev : T.values = p.values ++ l) (hi : ∀ c ∈ l, b ≤ c) (put : Put T [b] u)
    (pre : u.values <+: X.values) :
    P X.values 0 T.values.length = some i ∧ V X.values 0 T.values.length = b ∧ V X.values 0 i = a := by
  obtain ⟨_,⟨it,loc,_⟩,high⟩ := hp.before gap root prev hi
  obtain ⟨r,yr⟩ := pre
  unfold Put at put
  rw [put,List.append_assoc] at yr
  have vy : X.values[T.values.length]?.getD 0 = b := by
    rw [← yr,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have vi : X.values[i]?.getD 0 = a := by rw [← yr,List.getElem?_append_left it,loc]
  refine ⟨initial it (by omega) ?_,vy,vi⟩
  intro d hd hl
  rw [vy,← yr,List.getElem?_append_left hl]
  exact high _ hd hl

theorem stem_pair (hp : Stem p a i) (hs : Stem s a j) (gap : a+2 ≤ b) (root : a=1 → b=3)
    (prev : Grove R a b p s T U) (L : Put T [b] u) (H : Put U [b] v)
    (px : u.values <+: X.values) (py : v.values <+: Y.values) (rel : Tied X Y n m i j)
    (ln : n ≤ p.values.length) (lm : m ≤ s.values.length) :
    Tied X Y n m T.values.length U.values.length := by
  obtain ⟨l,r,hl,hr,bl,br⟩ := Price.paired_parts prev
  obtain ⟨ex,vx,va⟩ := stem_parent hp gap root hl (fun c h => (bl c h).1) L px
  obtain ⟨ey,vy,_⟩ := stem_parent hs gap root hr (fun c h => (br c h).1) H py
  refine .child rel (by rw [hl,List.length_append]; omega) (by rw [hr,List.length_append]; omega)
    ex ey (vx.trans vy.symm) (by omega) ?_
  rintro rfl
  have := StrictPath.V_zero X 0 (Nat.zero_lt_of_lt (target_lt ex))
  rw [vx,root (va.symm.trans this)]

private theorem front_tied_aux (front : Front R k a p s T U) (hp : Stem p a i) (hs : Stem s a j)
    (L : Put T [k] X) (H : Put U [k] Y) (rel : Tied X Y n m i j)
    (ln : n ≤ p.values.length) (lm : m ≤ s.values.length) :
    Tied X Y n m T.values.length U.values.length ∧ ∃ c, Back T.values k = some c ∧
      V X.values 1 T.values.length = k-c := by
  induction front generalizing i j with
  | tip gap root prev =>
    obtain ⟨l,_,hl,_,bl,_⟩ := Price.paired_parts prev
    have hi : ∀ d ∈ l, k ≤ d := fun d h => (bl d h).1
    exact ⟨stem_pair hp hs gap root prev L H (List.prefix_refl _) (List.prefix_refl _) rel ln lm,
      _,hl.symm ▸ back_more (hp.start k gap root) hi,(hp.node gap root hl hi L (List.prefix_refl _)).2⟩
  | @branch a b p s x y u v T U gap root prev left right child ih =>
    obtain ⟨l,r,hl,hr,bl,br⟩ := Price.paired_parts prev
    obtain ⟨d,e,hd,he⟩ := child.parts'
    have ux : u.values <+: X.values := (show u.values <+: T.values from ⟨d,hd.symm⟩).trans ⟨[k],Eq.symm L⟩
    have vy : v.values <+: Y.values := (show v.values <+: U.values from ⟨e,he.symm⟩).trans ⟨[k],Eq.symm H⟩
    apply ih (hp.extend gap root hl (fun c h => (bl c h).1) left)
      (hs.extend gap root hr (fun c h => (br c h).1) right) L H
      (stem_pair hp hs gap root prev left right ux vy rel ln lm)
    · unfold Put at left; rw [left,hl,List.length_append,List.length_append]; omega
    · unfold Put at right; rw [right,hr,List.length_append,List.length_append]; omega

theorem front_tied (hp : Base p) (hs : Base s) (front : Front R k 1 p s T U)
    (L : Put T [k] X) (H : Put U [k] Y) (wide : Wide k T) :
    Tied X Y p.values.length s.values.length (X.values.length-1) (Y.values.length-1) ∧
      2 < V X.values 1 (X.values.length-1) := by
  have ex : X.values.length = T.values.length+1 := by unfold Put at L; simp [L]
  have ey : Y.values.length = U.values.length+1 := by unfold Put at H; simp [H]
  rw [ex,ey,Nat.add_sub_cancel,Nat.add_sub_cancel]
  obtain ⟨tie,c,hc,v⟩ := front_tied_aux front (stem_base hp) (stem_base hs) L H
    (.base (by omega) (by omega)) le_rfl le_rfl
  obtain ⟨d,hd,lt⟩ := wide
  have := Option.some.inj (hc.symm.trans hd)
  exact ⟨tie,by omega⟩

theorem front_site (hp : Base p) (hs : Base s) (front : Front R k 1 p s T U)
    (L : Put T [k] X) (H : Put U [k] Y) (wide : Wide k T) :
    ∃ h c d, expansionSite X.values = some (h,c) ∧ expansionSite Y.values = some (h,d) ∧
      0 < h ∧ p.values.length ≤ c ∧ s.values.length ≤ d ∧ Tied X Y p.values.length s.values.length c d := by
  obtain ⟨tie,gap⟩ := front_tied hp hs front L H wide
  exact tie.site gap

end ZeroY.IBMS.Tree
