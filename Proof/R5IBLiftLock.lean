import R5IBLiftRead
import R5IBLiftPath

/-! 去末叶的两侧前缀。祖先未写标签，左兄弟森林已经写完。 -/
namespace ZeroY.IBMS.Lift
open RankBridge Tree
set_option autoImplicit false

inductive Front (R : Expr → Expr → Prop) (k : Nat) : Nat → Expr → Expr → Expr → Expr → Prop
  | tip {a p s T U} (gap : a+2 ≤ k) (root : a = 1 → k = 3) (prev : Grove R a k p s T U) : Front R k a p s T U
  | branch {a b p s x y u v T U} (gap : a+2 ≤ b) (root : a = 1 → b = 3)
    (prev : Grove R a b p s x y) (left : Put x [b] u) (right : Put y [b] v)
    (child : Front R k b u v T U) : Front R k a p s T U

variable {R : Expr → Expr → Prop} {a k : Nat} {P S T U X Y B D : Expr} {e : PriceFn}

theorem Front.parts' (f : Front R k a P S T U) :
    ∃ l r, T.values = P.values ++ l ∧ U.values = S.values ++ r := by
  induction f with
  | tip _ _ g => obtain ⟨l,r,h,h',_⟩ := parts g; exact ⟨l,r,h,h'⟩
  | @branch a b p s x y u v T U _ _ g left right _ ih =>
    obtain ⟨l,r,hx,hy,_⟩ := parts g
    obtain ⟨l',r',ht,hu⟩ := ih
    unfold Put at left right
    exact ⟨l ++ [b] ++ l',r ++ [b] ++ r',by simp [ht,left,hx],by simp [hu,right,hy]⟩

structure Assignment (e : PriceFn) (U : Expr) : Prop where
  keep : ∀ q, IGenerated q → rank q ≤ Normalization.rank U → e q = rank q
  pos : ∀ q, e q = 0 → q = Expr.empty

theorem Assignment.zero (h : Assignment e U) : e Expr.empty = 0 := by
  have z : rank Expr.empty = 0 := laws.rank_empty
  rw [h.keep _ ((generated_iff _).mpr laws.generated_empty) (z ▸ zero_le),z]

theorem Assignment.fix (h : Assignment e U) (down : Down U B)
    (g : Grove Match a k P S X Y) (old : Down Y U) : Grove (Fixed e B) a k P S X Y := by
  apply relabel g
  intro q t m d
  have d' := d.trans old
  exact ⟨(h.keep q m.1 (m.2 ▸ Price.path_le d')).trans m.2,d'.trans down⟩

theorem Front.scan (f : Front Match k a P S T U) (h : Assignment e U) (down : Down U B)
    (base : Start P.values a) {l r : Sequence} (hl : T.values = P.values ++ l)
    (hr : U.values = S.values ++ r) {c : Nat} (le : c ≤ k) (z : Sequence) :
    Scan e B true P.values (l ++ c :: z) r := by
  induction f generalizing l r with
  | @tip a p s T U _ _ prev =>
    have bound : Stops (max (a+1) k) (c :: z) := by
      intro d u eq; exact (List.cons.inj eq).1 ▸ le.trans (le_max_right _ _)
    simpa using scan_grove h.zero (h.fix down prev .refl) base hl hr bound
      (Scan.stop (partialRead := true) (by simp))
  | @branch a b p s x y u v T U gap root prev left right child ih =>
    obtain ⟨l₁,r₁,hx,hy,hi⟩ := parts prev
    obtain ⟨l₂,r₂,ht,hu⟩ := child.parts'
    unfold Put at left right
    have below : Down y U := by
      apply ordinary.path_prefix
      rw [hu,right,List.append_assoc]; exact List.prefix_append ..
    have h₁ : Back x.values b = some a := hx.symm ▸ back_more (base b gap root)
      (fun _ hc => (hi _ hc).1)
    have next := ih h down (left.symm ▸ start_node) ht hu
    rw [left] at next
    have head := Scan.vis (b := b) (p := x.values)
      (by rw [h₁]; intro eq; have := Option.some.inj eq; omega) next
    have st : Stops (max (a+1) b) (b :: (l₂ ++ c :: z)) := by
      intro d u eq; exact (List.cons.inj eq).1 ▸ le_max_right _ _
    have full := scan_grove h.zero (h.fix down prev below) base hx hy st head
    rw [ht,left,hx] at hl
    rw [hu,right,hy] at hr
    simp only [List.append_assoc,List.singleton_append,List.append_right_inj] at hl hr
    rw [← hl,← hr]
    simpa only [List.append_assoc,List.cons_append] using full

theorem full_scan (h0 : e Expr.empty = 0) (hp : Base P) (g : Pair (Fixed e B) P S X Y)
    {l r : Sequence} (hl : X.values = P.values ++ l) (hr : Y.values = S.values ++ r) :
    Scan e B false P.values l r := by
  simpa using scan_grove h0 g (start_base hp) hl hr (u := []) (by intro c w eq; cases eq)
    (Scan.stop (partialRead := false) (by simp))

/-- 左端还在固定截面之上，右端即使删尾也包含同一截面。 -/
theorem lock (front : Front Match k 1 P S T U) (h : Assignment e U) (hp : Base P)
    (down : Down U B) (a : Above T D) (band : InBand T D k X)
    (g : Pair (Priced e) P S X Y) (dy : Down Y B) : U.values <+: (expandY Y 0).values := by
  obtain ⟨l,r,ht,hu⟩ := front.parts'
  obtain ⟨c,z,hx,le⟩ := band.front a
  obtain ⟨_,w,_,hy,_⟩ := parts g
  rw [ht,List.append_assoc] at hx
  have scan := front.scan h down (start_base hp) ht hu le z
  have ended := full_scan h.zero hp (relabel g (R' := Fixed e B)
    (fun _ _ pr d => ⟨pr,d.trans dy⟩)) hx hy
  have longer := scan.longer h.pos ended
  have pre : U.values <+: Y.values := by
    obtain ⟨tail,eq⟩ := scan.initial ended
    rw [hu,hy,← eq,← List.append_assoc]; exact List.prefix_append ..
  rw [expandY_zero]
  change U.values <+: Y.values.take _
  apply List.prefix_of_prefix_length_le pre (List.take_prefix ..)
  simp only [hu,hy,List.length_take,List.length_append]; omega

/-- 右终点只有标签须从初始右串可达。此处不预设整个右终点可达。 -/
theorem endpoint {Y' : Expr} (h0 : e Expr.empty = 0) (hp : Base P)
    (g : Pair (Priced e) P S X Y) (dy : Down Y B) (g' : Pair (Fixed e B) P S X Y') : Y = Y' := by
  obtain ⟨l,r,hx,hy,_⟩ := parts g
  obtain ⟨_,w,_,hy',_⟩ := parts g'
  have s := full_scan h0 hp (relabel g (R' := Fixed e B) (fun _ _ pr d => ⟨pr,d.trans dy⟩)) hx hy
  have e := s.deterministic (full_scan h0 hp g' hx hy')
  apply Expr.ext
  rw [hy,hy',e]

end ZeroY.IBMS.Lift
