import R5IBPathBase

/-! 具体参数族的共同标准性、普通严格路径与贪心来源路径。 -/
namespace ZeroY.IBMS.StrictPath
open RankBridge Relation
set_option autoImplicit false

variable {a s : Expr} {k d r j : Nat}

def b (k : Nat) := k * (k-1) / 2 + 1

theorem b_succ (k : Nat) : b (k+1) = b k + k := by
  cases k with
  | zero => decide
  | succ k =>
    simp only [b,Nat.add_sub_cancel]
    rw [show (k+1+1)*(k+1) = (k+1)*k+2*(k+1) by
      rw [Nat.mul_comm (k+1+1),Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.two_mul,
        Nat.add_assoc]]
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    omega

theorem b_lower (hk : 4 ≤ k) : 2*k ≤ b k + 1 := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [b_succ]; omega

theorem V_zero (a : Expr) (r : Nat) (ha : 0 < a.values.length) : V a r 0 = 1 := by
  exact (legal_layerAfter_parent_none_iff a.legal r (column := 0) (by rw [layerAfter_length]; exact ha)).mp
    (mountainParent_zero a.values r)

theorem root_column (hj : j < a.values.length) (hp : mountainParent a.values 0 j = some 0)
    (hv : V a 0 j = k) (hr : r+2 ≤ k) : V a r j = k-r ∧ mountainParent a.values r j = some 0 := by
  induction r with
  | zero => exact ⟨hv,hp⟩
  | succ r ih =>
    obtain ⟨e,p⟩ := ih (by omega)
    have q := row_rec a r hj
    rw [p,Option.map_some,Option.getD_some,V_zero a _ (by omega)] at q
    have v : V a (r+1) j = k-(r+1) := by omega
    refine ⟨v,?_⟩
    rw [mountainParent,Forest.layerParent_eq_nearestSmaller]
    apply Forest.nearestSmaller_eq_of_direct (legal_layerAfter_rootInvariant a.legal (r+1)).leftward
    · rw [layerAfter_succ_next]; exact p
    · change V a (r+1) 0 < V a (r+1) j
      rw [V_zero a _ (by omega)]; omega

theorem root_site (hp : mountainParent a.values 0 (a.values.length-1) = some 0)
    (hv : V a 0 (a.values.length-1) = k) (hk : 2 ≤ k) : expansionSite a.values = some (k-2,0) := by
  have hx := layerParent_some_lt hp
  obtain ⟨e,p⟩ := root_column (by omega : a.values.length-1 < a.values.length) hp hv
    (show k-2+2 ≤ k by omega)
  apply (site_iff_unitDifference _ _ _).mpr
  refine ⟨p,?_⟩
  change V a (k-2) (a.values.length-1) - V a (k-2) 0 = 1
  rw [e,V_zero a _ (by omega)]; omega

theorem bottom_parent {z : Nat} (hl : z < j) (hv : V a 0 z < V a 0 j)
    (hmax : ∀ i, z < i → i < j → V a 0 j ≤ V a 0 i) : mountainParent a.values 0 j = some z := by
  rw [mountainParent,Forest.layerParent_eq_nearestSmaller]
  apply (Forest.nearestSmaller_some_iff (fun h => linearParent_leftward h)).mpr
  refine ⟨linearParent_ancestor_of_lt hl,hv,?_⟩
  intro i hi e
  by_contra! h
  exact (not_lt.mpr (hmax i h (Forest.ancestor_lt (fun h => linearParent_leftward h) hi))) e

theorem W_pos {h y m : Nat} (hs : expansionSite a.values = some (h,y)) (r : Nat)
    (hj : j < a.values.length-1 + m*(a.values.length-1-y)) : 0 < W a ∅ h y m r j := by
  have h : j < (frozenRow a ∅ h y m r).length := by rw [frozenRow_length hs]; exact hj
  rw [W,List.getElem?_eq_getElem h,Option.getD_some]
  exact (frozenRow_legal hs _ _ _).1 _ (List.getElem_mem _)

/-- 种子第二块和 A 首块的第二列采用同一个逐行求和公式。 -/
theorem second_sum {m : Nat} (hk : 2 ≤ k)
    (hp : mountainParent a.values 0 (a.values.length-1) = some 0)
    (hv : V a 0 (a.values.length-1) = k)
    (hj : j < a.values.length-1 + (m+1)*(a.values.length-1-0))
    (hpar : ∀ r, r < k-2 → frozenParent a ∅ 0 r j = some (a.values.length-1))
    (hr : r ≤ k-2) : W a ∅ (k-2) 0 (m+1) r j + 2 =
      b (k-r) + W a ∅ (k-2) 0 (m+1) (k-2) j := by
  have hs := root_site hp hv hk
  have hx := layerParent_some_lt hp
  have hf : Accepted a (m+1) ∅ := .inl rfl
  induction hr using Nat.decreasingInduction with
  | self => rw [show k-(k-2) = 2 by omega,show b 2 = 2 by decide,Nat.add_comm]
  | of_succ r hr ih =>
    have e := first_value hs hf hr.le _ le_rfl
    rw [if_pos rfl,(root_column (by omega : a.values.length-1 < a.values.length) hp hv
      (show r+2 ≤ k by omega)).1] at e
    have eq : b (k-r) = b (k-(r+1)) + (k-(r+1)) := by
      rw [← b_succ,show k-(r+1)+1 = k-r by omega]
    rw [copy_rec hs hf hr hj,hpar r hr,Option.map_some,Option.getD_some,eq]
    omega

theorem col_one (hj : 1 < a.values.length) (hv : V a 0 1 = k) (hk : 2 ≤ k) :
    mountainParent a.values 0 1 = some 0 := by
  apply bottom_parent (by decide)
  · rw [hv,V_zero a 0 (by omega)]; omega
  · intros; omega

theorem seed_two (hk : 4 ≤ k) : (expandY (Expr.seed k) 2).values = [1,k,b (k+1)-1] := by
  let a := Expr.seed k
  have hx : a.values.length-1 = 1 := rfl
  have hp := col_one (a := a) (by exact Nat.lt_succ_self 1) (show V a 0 1 = k+1 by rfl) (by omega)
  have hv : V a 0 (a.values.length-1) = k+1 := rfl
  have hs := root_site hp hv (by omega)
  have par (r : Nat) (hr : r < k+1-2) : frozenParent a ∅ 0 r 2 = some (a.values.length-1) := by
    have p := (root_column (a := a) (by exact Nat.lt_succ_self 1) hp hv
      (show r+2 ≤ k+1 by omega)).2
    have e := frozenParent_at a ∅ r 0 1 0 1 rfl (by decide)
    simpa [hx,p] using e
  have eq := second_sum (a := a) (m := 1) (by omega : 2 ≤ k+1) hp hv
    (show 2 < a.values.length-1 + 2*(a.values.length-1-0) by rw [hx]; decide) par (Nat.zero_le _)
  have ht := copyMountainRow_getD_copy
    (show a.values.length-1 ≤ (mountainLayer a.values (k+1-2)).values.length by simp [mountainLayer,layerAfter_length])
    (expansionSite_root_lt hs) (by decide : 2 ≤ 2) (by rw [hx]; decide : 0 < a.values.length-1-0)
  rw [hx] at ht
  have top : W a ∅ (k+1-2) 0 (1+1) (k+1-2) 2 = 1 := by
    rw [W,frozenRow_top,hx]
    exact ht.trans (V_zero a _ (by exact Nat.zero_lt_succ 1))
  rw [top,Nat.sub_zero] at eq
  let x := expandY a 2
  have l : x.values.length = 3 := by
    dsimp only [x]; rw [← frozen_empty,frozen_at_site hs,frozenRow_length hs,hx]
  have pre : x.values.take 2 = [1,k] := by
    have q := List.prefix_iff_eq_take.mp (ordinary_prefix a (by decide : 1 ≤ 2))
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    dsimp only [a] at q
    rw [expandY_seed_succ_one] at q
    exact q.symm
  have last : x.values[2]?.getD 0 = b (k+1)-1 := by
    dsimp only [x]
    rw [← frozen_empty,frozen_at_site hs]
    change W a ∅ (k+1-2) 0 (1+1) 0 2 = _
    omega
  change x.values = _
  calc
    _ = x.values.take 3 := (List.take_of_length_le l.le).symm
    _ = _ := by rw [take_step _ 2 (by omega),pre,last]; rfl

theorem common_seed {E : Expr → Nat → Expr} (L : Laws E) (H : Two E)
    (eq : E (Expr.seed k) 2 = expandY (Expr.seed k) 2) (hd : 2 ≤ d) (hk : d+2 ≤ k) :
    Below E (Expr.seed k) [1,k,k+d,k,4] := by
  have h4 : 4 ≤ k := by omega
  have high : Below E (Expr.seed k) ([1,k] ++ [b (k+1)-1]) :=
    ⟨_,by rw [eq]; exact seed_two h4,path_expand E (Expr.seed k) 2⟩
  have bound := b_lower h4
  have step : Below E (Expr.seed k) ([1,k,k+d] ++ [k+1]) :=
    high.pair L H (by omega : 0 < k+1) (by omega : k+1 ≤ k+d) (by rw [b_succ]; omega)
  exact step.pair L H (by decide : 0 < 4) h4 (Nat.lt_succ_self k)

theorem common_four (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = [1,k,k+d,k]) :
    ∃ u : Expr, u.values = a.values ++ [4] ∧ IGenerated u ∧ YGenerated u := by
  obtain ⟨u,eu,pu⟩ := common_seed laws improved_two (I_seed k 2) hd hk
  obtain ⟨v,ev,pv⟩ := common_seed ordinary ordinary_two rfl hd hk
  rw [show v = u from Expr.ext (ev.trans eu.symm)] at pv
  exact ⟨u,by rw [ha]; exact eu,(generated_iff _).mpr ⟨k,pu⟩,(ordinary_domain _).mpr ⟨k,pv⟩⟩

theorem common (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = [1,k,k+d,k]) :
    IGenerated a ∧ YGenerated a := by
  obtain ⟨u,e,gi,gb⟩ := common_four hd hk ha
  have pre : a.values <+: u.values := ⟨[4],e.symm⟩
  obtain ⟨i,pi⟩ := (generated_iff _).mp gi
  obtain ⟨j,pj⟩ := (ordinary_domain _).mp gb
  exact ⟨(generated_iff _).mpr ⟨i,(laws.path_prefix pre).trans pi⟩,
    (ordinary_domain _).mpr ⟨j,(ordinary.path_prefix pre).trans pj⟩⟩

theorem side_parent (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = [1,k,k+d,k]) :
    mountainParent a.values 0 2 = some 1 ∧ mountainParent a.values 1 2 = some 0 := by
  have hlen : a.values.length = 4 := by rw [ha]; rfl
  have v1 : V a 0 1 = k := by change a.values[1]?.getD 0 = _; rw [ha]; rfl
  have v2 : V a 0 2 = k+d := by change a.values[2]?.getD 0 = _; rw [ha]; rfl
  have p1 := col_one (by omega : 1 < a.values.length) v1 (by omega)
  have p2 : mountainParent a.values 0 2 = some 1 :=
    bottom_parent (by decide) (by rw [v1,v2]; omega) (by intros; omega)
  have w1 := (root_column (by omega : 1 < a.values.length) p1 v1 (show 1+2 ≤ k by omega)).1
  have w2 := row_rec a 0 (by omega : 2 < a.values.length)
  rw [p2,Option.map_some,Option.getD_some,v1,v2] at w2
  have w0 := V_zero a 1 (by omega)
  refine ⟨p2,?_⟩
  rw [mountainParent,Forest.layerParent_eq_nearestSmaller]
  have left : Forest.Leftward (mountainLayer a.values 1).previous :=
    (legal_layerAfter_rootInvariant a.legal 1).leftward
  apply (Forest.nearestSmaller_some_iff left).mpr
  refine ⟨?_,?_,?_⟩
  · change Forest.Ancestor (mountainParent a.values 0) 2 0
    exact .tail (.single p2) p1
  · change V a 1 0 < V a 1 2
    change k+d = V a 1 2 + k at w2
    omega
  · intro i hi h
    have := Forest.ancestor_lt left hi
    by_contra! bad
    change V a 1 i < V a 1 2 at h
    rw [show i = 1 by omega] at h
    change k+d = V a 1 2 + k at w2
    omega

/-- 复制列 5 在第 1 行加回列 3 的值 k-2，再加上第 2 行正值，故底行超出 b+d。 -/
theorem ordinary_block (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = [1,k,k+d,k]) :
    ∃ z, b k+d < z ∧ (expandY a 1).values = [1,k,k+d,k-1,b k,z] := by
  have hx : a.values.length-1 = 3 := by rw [ha]; rfl
  have hv : V a 0 3 = k := by change a.values[3]?.getD 0 = _; rw [ha]; rfl
  have v1 : V a 0 1 = k := by change a.values[1]?.getD 0 = _; rw [ha]; rfl
  have v2 : V a 0 2 = k+d := by change a.values[2]?.getD 0 = _; rw [ha]; rfl
  have hp : mountainParent a.values 0 (a.values.length-1) = some 0 := by
    rw [hx]
    apply bottom_parent (by decide)
    · rw [hv,V_zero a _ (by omega)]; omega
    · intro i hi hij
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> omega
  have hv' : V a 0 (a.values.length-1) = k := hx.symm ▸ hv
  have hs := root_site hp hv' (by omega)
  have hf : Accepted a (0+1) ∅ := .inl rfl
  have p1 := col_one (by omega : 1 < a.values.length) v1 (by omega)
  have par (r : Nat) (hr : r < k-2) : frozenParent a ∅ 0 r 4 = some (a.values.length-1) := by
    have p := (root_column (a := a) (by omega : 1 < a.values.length) p1 v1
      (show r+2 ≤ k by omega)).2
    have e := frozenParent_at a ∅ r 0 0 1 3 (by omega) (by decide)
    simpa [hx,p] using e
  have eq := second_sum (a := a) (m := 0) (by omega : 2 ≤ k) hp hv'
    (show 4 < a.values.length-1 + 1*(a.values.length-1-0) by rw [hx]; decide) par (Nat.zero_le _)
  have ht := copyMountainRow_getD_copy
    (show a.values.length-1 ≤ (mountainLayer a.values (k-2)).values.length by simp [mountainLayer,layerAfter_length])
    (expansionSite_root_lt hs) (by decide : 1 ≤ 1) (by rw [hx]; decide : 1 < a.values.length-1-0)
  rw [hx] at ht
  have top : W a ∅ (k-2) 0 1 (k-2) 4 = 2 := by
    rw [W,frozenRow_top,hx]
    exact ht.trans ((root_column (by omega : 1 < a.values.length) p1 v1
      (show k-2+2 ≤ k by omega)).1.trans (by omega))
  rw [top,Nat.sub_zero] at eq
  have w4 : W a ∅ (k-2) 0 1 0 4 = b k := Nat.add_right_cancel eq
  obtain ⟨p20,p21⟩ := side_parent hd hk ha
  have e0 := frozenParent_at a ∅ 0 0 0 2 3 (by omega) (by decide)
  have e1 := frozenParent_at a ∅ 1 0 0 2 3 (by omega) (by decide)
  have f0 : frozenParent a ∅ 0 0 5 = some 4 := by simpa [hx,p20] using e0
  have f1 : frozenParent a ∅ 0 1 5 = some 3 := by simpa [hx,p21] using e1
  have w3 (r : Nat) (hr : r ≤ 1) : W a ∅ (k-2) 0 1 r 3 = k-r-1 := by
    have e := first_value hs hf (by omega : r ≤ k-2) _ le_rfl
    rw [if_pos rfl,(root_column (by omega : a.values.length-1 < a.values.length) hp hv'
      (show r+2 ≤ k by omega)).1,hx] at e
    exact Nat.eq_sub_of_add_eq e
  have len : 5 < a.values.length-1 + 1*(a.values.length-1-0) := by rw [hx]; decide
  have c0 := copy_rec hs hf (show 0 < k-2 by omega) len
  have c1 := copy_rec hs hf (show 1 < k-2 by omega) len
  rw [f0,Option.map_some,Option.getD_some,w4] at c0
  rw [f1,Option.map_some,Option.getD_some,w3 1 le_rfl] at c1
  have pos := W_pos hs (m := 1) 2 len
  have last : b k+d < W a ∅ (k-2) 0 1 0 5 := by
    simp only [Nat.reduceAdd] at c0 c1
    omega
  refine ⟨_,last,?_⟩
  have l : (expandY a 1).values.length = 6 := by
    rw [← frozen_empty,frozen_at_site hs,frozenRow_length hs,hx]
  have pre : (expandY a 1).values.take 3 = [1,k,k+d] := by
    have p := List.prefix_iff_eq_take.mp (ordinary_prefix a (by decide : 0 ≤ 1))
    rw [expandY_zero] at p
    change a.values.take (a.values.length-1) = _ at p
    simp [Expr.take,ha] at p
    rw [expandY_values,ha]
    exact p.symm
  calc
    _ = (expandY a 1).values.take 6 := (List.take_of_length_le l.le).symm
    _ = _ := by
      rw [take_step _ 5 (by omega),take_step _ 4 (by omega),take_step _ 3 (by omega),pre,
        ← frozen_empty,frozen_at_site hs]
      have w := w3 0 (by decide)
      unfold W at w w4
      rw [w,w4]; rfl

theorem strict_four (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = [1,k,k+d,k])
    (hs : s.values = [1,k,k+d,k-1,b k,b k+d,b k]) :
    ∃ u : Expr, u.values = s.values ++ [4] ∧ TransGen YStep u a := by
  obtain ⟨z,hz,he⟩ := ordinary_block hd hk ha
  have p : Below expandY a ([1,k,k+d,k-1,b k] ++ [z]) :=
    ⟨_,he,path_expand expandY a 1⟩
  have q : Below expandY a ([1,k,k+d,k-1,b k,b k+d] ++ [b k+1]) :=
    p.pair ordinary ordinary_two (by omega : 0 < b k+1) (by omega) hz
  have bound := b_lower (by omega : 4 ≤ k)
  have w : Below expandY a (s.values ++ [4]) := by
    rw [hs]
    exact q.pair ordinary ordinary_two (by decide : 0 < 4) (by omega) (Nat.lt_succ_self _)
  obtain ⟨u,e,pa⟩ := w
  exact ⟨u,e,(path_cases pa).resolve_left (by intro h; rw [h,ha,hs] at e; simp at e)⟩

theorem strict (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = [1,k,k+d,k])
    (hs : s.values = [1,k,k+d,k-1,b k,b k+d,b k]) : TransGen YStep s a := by
  obtain ⟨u,e,p⟩ := strict_four hd hk ha hs
  have q : Below expandY a u.values := ⟨u,rfl,p.to_reflTransGen⟩
  exact (q.prefix ordinary (show s.values <+: u.values from ⟨[4],e.symm⟩)).strict
    (by intro h; rw [h,ha] at hs; simp at hs)

theorem greedy (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = [1,k,k+d,k])
    (hs : s.values = [1,k,k+d,k-1,b k,b k+d,b k]) : OrdinarySourcePath a s :=
  (greedy_iff_strict a s).mpr (strict hd hk ha hs)

end ZeroY.IBMS.StrictPath
