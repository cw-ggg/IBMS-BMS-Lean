import R5IBSevenDeepTags

/-! 在前沿上做整段平移，再用平移后的前沿替换末端。 -/
namespace ZeroY.IBMS.Seven.Deep
open Tree Gap Lift Forest Price RankBridge More Relation LocalFreeze
set_option autoImplicit false
variable {p s H X Y T U A B C D E Z F G : Expr} {a b i j k y d : Nat} {l r u v f g h : Sequence}

theorem translate (q : Front Match k a p s X Y) (hx : Put p l X) (hy : Put s r Y)
    (xl : Put A (add d l) T) (yr : Put B (add d r) U) (earlier : Y.values <+: B.values)
    (pos : 1 < a) : Front Match (k+d) (a+d) A B T U := by
  induction q generalizing l r A B T U with
  | @tip a p s T U gap root prev =>
    exact .tip (by omega) (by omega) (Layers.translate prev hx hy xl yr earlier pos)
  | @branch a b p s x y z w X Y gap root prev left right child ih =>
    obtain ⟨l₁,r₁,ex,ey,_⟩ := parts prev
    obtain ⟨l₂,r₂,ez,ew⟩ := child.parts'
    unfold Put at left right hx hy
    rw [ez,left,ex] at hx
    rw [ew,right,ey] at hy
    simp only [List.append_assoc,List.append_right_inj] at hx hy
    rw [←hx,←List.append_assoc,add_join,add_join] at xl
    rw [←hy,←List.append_assoc,add_join,add_join] at yr
    obtain ⟨z',hz,zt⟩ := split_put xl
    obtain ⟨x',xx,xz⟩ := split_put hz
    obtain ⟨w',hw,wu⟩ := split_put yr
    obtain ⟨y',yy,yw⟩ := split_put hw
    have py : y.values <+: Y.values := by rw [ew,right];simp only [List.append_assoc];exact List.prefix_append ..
    exact .branch (by omega : a+d+2 ≤ b+d) (by omega) (Layers.translate prev ex ey xx yy (py.trans earlier) pos)
      xz yw (ih ez ew zt wu (earlier.trans (Put_pre hw)) (by omega))

theorem bend (q : Front Match (b+4) a p s T U) (st : Stem p a i) (ss : Stem s a j)
    (back : Back T.values (b+4) = some b) (uy : Put U [b+4] Y) :
    (∃ j, Peg U b j ∧ P Y.values 0 U.values.length = some j) ∧
      ∀ {V W A B k}, Put T [b+2] V → Put U [b+2] W → Front Match k (b+2) V W A B → Front Match k a p s A B := by
  induction q generalizing i j with
  | @tip a p s T U gap root prev =>
    obtain ⟨l,r,pt,su,bl,br⟩ := paired_parts prev
    have eq := back_more (st.start _ gap root) (l:=l) (fun c h => (bl c h).1)
    rw [←pt] at eq
    obtain rfl := Option.some.inj (eq.symm.trans back)
    have root : a ≠ 1 := by omega
    have pr := peg_after ss (ss.fresh.resolve_left root) su (fun c h => by have := (br c h).1;omega)
    have pa := (stem_parent ss gap (by omega) su (fun c h => (br c h).1) uy (List.prefix_refl _)).1
    refine ⟨⟨_,pr,pa⟩,?_⟩
    intro V W A B k tv uw f
    exact .branch le_rfl (by omega) (lower prev (by omega)) tv uw f
  | branch gap root prev left right _ ih =>
    obtain ⟨_,_,pt,su,bl,br⟩ := paired_parts prev
    obtain ⟨first,next⟩ := ih (st.extend gap root pt (fun c h => (bl c h).1) left)
      (ss.extend gap root su (fun c h => (br c h).1) right) back uy
    exact ⟨first,fun tv uw f => .branch gap root prev left right (next tv uw f)⟩

theorem rootStem (b : Base s) (e : Put s [3] B) : Stem B 3 s.values.length :=
  (stem_base b).extend le_rfl (by simp) (l:=[]) (by simp) (by simp) e

theorem new_front (q : Front Match (b+4) 3 A B T U) (bh : Base H) (bs : Base s)
    (a : Put H [3] A) (e : Put s [3] B) (hx : Put A (l ++ [b] ++ f) T) (hy : Put B r U)
    (hi : ∀ i ∈ f, b+4 ≤ i) (pos : 3 ≤ b) (uy : Put U [b+4] Y)
    (xl : Put T (add (b-1) ([3] ++ (l ++ [b] ++ f))) F)
    (yr : Put U (add (b-1) ([3] ++ r)) G) :
    Front Match (b+4+(b-1)) 1 H s F G ∧ Wide (b+4+(b-1)) F ∧
      ∃ j, Peg U b j ∧ P Y.values 0 U.values.length = some j := by
  have back : Back T.values (b+4) = some b := back_eq (u:=A.values ++ l) (v:=f)
    (by simp [show T.values = _ from hx]) (by omega) hi
  obtain ⟨peg,fresh⟩ := bend q (rootStem bh a) (rootStem bs e) back uy
  rw [add_join] at xl yr
  obtain ⟨V,tv,vf⟩ := split_put xl
  obtain ⟨W,uw,wg⟩ := split_put yr
  have pt := translate q hx hy vf wg (Put_pre uw) (by decide)
  have eq : 3+(b-1) = b+2 := by omega
  rw [eq] at pt
  have tv' : Put T [b+2] V := by rw [←eq];exact tv
  have uw' : Put U [b+2] W := by rw [←eq];exact uw
  refine ⟨.branch le_rfl (by simp) .nil a e (fresh tv' uw' pt),?_,peg⟩
  refine ⟨b+(b-1),back_eq (u:=V.values ++ add (b-1) l) (v:=add (b-1) f) ?_ (by omega) ?_,by omega⟩
  · simp [show F.values = _ from vf,add]
  intro i j;obtain ⟨i,m,rfl⟩ := List.mem_map.mp j;have := hi _ m;omega

theorem raised_site (bs : Base s) (e : Put s [3] B) (p : B.values <+: Y.values)
    (j : Nat) (first : P Y.values 1 j = some s.values.length) (v : V Y.values 1 j = 4)
    (len : Y.values.length = j+1) : Site Y j s.values.length 2 ∧
      V Y.values 0 s.values.length = 3 ∧ ∀ d < 2, P Y.values d s.values.length = some 0 := by
  obtain ⟨m,three,_⟩ := stem_parent (stem_base bs) le_rfl (by simp) (l:=[]) (by simp) (by simp) e p
  have val := ((stem_base bs).node le_rfl (by simp) (l:=[]) (by simp) (by simp) e p).2
  have root : V Y.values 1 0 = 1 := StrictPath.V_zero Y _ (by omega)
  have m' := keep m (by rw [val,root];decide)
  have low : V Y.values 2 s.values.length = 1 := by rw [step (r:=1) (valid m),m'];simp [val,root]
  have high : V Y.values 2 j = 2 := by rw [step (r:=1) (valid first),first];simp [v,val]
  exact ⟨⟨by omega,first,keep first (by rw [low,high];decide),val,v⟩,three,
    fun d lt => by rcases show d=0 ∨ d=1 by omega with rfl|rfl;exact m;exact m'⟩

theorem transport_row (q : Front Match (b+4) 3 A B T U) (bh : Base H) (bs : Base s)
    (a : Put H [3] A) (e : Put s [3] B) (hy : Put B r U) (hi : ∀ i ∈ r, 7 ≤ i)
    (tx : Put T [b+4] X) (uy : Put U [b+4] Y) (wide : Wide (b+4) T)
    (one : P X.values 1 T.values.length = some H.values.length) (val : V X.values 1 T.values.length = 4) :
    P Y.values 1 U.values.length = some s.values.length ∧ V Y.values 1 U.values.length = 4 := by
  have qr : Front Match (b+4) 1 H s T U := .branch le_rfl (by simp) .nil a e q
  have tie := (front_tied bh bs qr tx uy wide).1
  have ex : X.values.length = T.values.length+1 := by simp [show X.values = _ from tx]
  have ey : Y.values.length = U.values.length+1 := by simp [show Y.values = _ from uy]
  rw [ex,ey,Nat.add_sub_cancel,Nat.add_sub_cancel] at tie
  have sy := sync_tied X Y H.values.length s.values.length
  refine ⟨?_,((sy.rows 1).1 tie).symm.trans val⟩
  rcases (sy.rows 1).2 tie with ⟨no,_⟩|⟨j,k,left,right,rel⟩
  · rw [no] at one;contradiction
  obtain rfl := Option.some.inj (left.symm.trans one)
  have va : V X.values 0 H.values.length = 3 := head_val a (by
    obtain ⟨_,_,h,_⟩ := q.parts'; exact List.IsPrefix.trans ⟨_,h.symm⟩ (Put_pre tx))
  have vk : V Y.values 0 k = 3 := (sy.value rel).symm.trans va
  have hk : s.values.length ≤ k := by
    have x := bh.1
    generalize H.values.length = t at rel x
    cases rel with
    | base => have := bh.1;omega
    | child _ _ he => exact he
  have eq : k = s.values.length := by
    by_contra! ne
    have m : 3 ∈ r ++ [b+4] := by
      have pos := (sy.valid rel).2
      have big : B.values.length ≤ k := by rw [show B.values = _ from e];simp;omega
      have y : Y.values = B.values ++ (r ++ [b+4]) := put_join hy uy
      rw [y,List.length_append] at pos
      rw [base,y,List.getElem?_append_right big,List.getElem?_eq_getElem (by omega),Option.getD_some] at vk
      exact vk ▸ List.getElem_mem _
    rcases List.mem_append.mp m with t|t
    · have := hi _ t;omega
    simp at t
  rw [←eq];exact right

end ZeroY.IBMS.Seven.Deep
