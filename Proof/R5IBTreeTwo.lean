import R5IBTreeBase

/-! 末列边差为 1 和 2 时的实际展开。 -/
namespace ZeroY.IBMS.Tree
open StrictPath
set_option autoImplicit false
variable {x p : Expr} {a i j : Nat}

theorem repeat_site {u v : Sequence} (hx : x.values = u ++ [a] ++ v ++ [a+1])
    (hv : ∀ b ∈ v, a < b) : expansionSite x.values = some (0,u.length) := by
  have hl : x.values.length-1 = u.length+1+v.length := by simp [hx]; omega
  have val : V x 0 u.length = a := by
    change x.values[u.length]?.getD 0 = a
    rw [hx,List.append_assoc,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have last : V x 0 (x.values.length-1) = a+1 := by
    change x.values[x.values.length-1]?.getD 0 = a+1
    rw [show x.values.length-1 = (u ++ [a] ++ v).length by simp [hl]; omega,hx,
      List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  apply (site_iff_unitDifference _ _ _).mpr
  constructor
  · apply bottom_parent (by omega) (by omega)
    intro k hlo hhi
    have hkv : k-(u ++ [a]).length < v.length := by simp only [List.length_append,List.length_singleton]; omega
    rw [last]
    change a+1 ≤ x.values[k]?.getD 0
    rw [hx,List.getElem?_append_left (by simp only [List.length_append,List.length_singleton]; omega),
      List.getElem?_append_right (by simp; omega),List.getElem?_eq_getElem hkv,Option.getD_some]
    exact hv _ (List.getElem_mem _)
  · change V x 0 (x.values.length-1) - V x 0 u.length = 1
    omega

theorem repeat_expand {u v : Sequence} (hx : x.values = u ++ [a] ++ v ++ [a+1])
    (hv : ∀ b ∈ v, a < b) (m : Nat) :
    (expandY x m).values = u ++ [a] ++ v ++ (List.range m).flatMap (fun _ => [a] ++ v) ∧
    I x m = expandY x m := by
  have hs := repeat_site hx hv
  constructor
  · rw [expandY_values,expandYRaw,hs]
    change copyMountainRow x.values u.length (x.values.length-1) m = _
    rw [copyMountainRow,show x.values.length-1 = (u ++ [a] ++ v).length by simp [hx],hx,List.take_left]
    have hd : (u ++ [a] ++ v ++ [a+1]).drop u.length = ([a] ++ v) ++ [a+1] := by
      rw [List.append_assoc,List.append_assoc,List.drop_left,List.append_assoc]
    rw [hd,show (u ++ [a] ++ v).length-u.length = ([a] ++ v).length by simp,List.take_left]
  · apply I_eq_of_site_le_one _ m
    intro h y e
    rw [hs] at e; cases e; decide

theorem two_site (hp : At p a i) (h : ∀ j, i < j → j < p.values.length → a+2 ≤ p.values[j]?.getD 0)
    (h1 : mountainParent x.values 1 p.values.length = some 0) (hx : Put p [a+2] x) :
    expansionSite x.values = some (1,0) ∧ mountainParent x.values 0 (x.values.length-1) = some i := by
  unfold Put at hx
  have hl : x.values.length-1 = p.values.length := by simp [hx]
  obtain ⟨hi,e,_⟩ := hp
  have last : V x 0 p.values.length = a+2 := by
    change x.values[p.values.length]?.getD 0 = a+2
    rw [hx,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have val : V x 0 i = a := by
    change x.values[i]?.getD 0 = a
    rw [hx,List.getElem?_append_left hi,e]
  have h0 : mountainParent x.values 0 p.values.length = some i := by
    apply bottom_parent hi (by omega)
    intro j lo hj
    rw [last]; change a+2 ≤ x.values[j]?.getD 0
    rw [hx,List.getElem?_append_left hj]; exact h j lo hj
  refine ⟨(site_iff_unitDifference _ _ _).mpr ⟨hl.symm ▸ h1,?_⟩,hl.symm ▸ h0⟩
  change V x 1 (x.values.length-1) - V x 1 0 = 1
  have w := row_rec x 0 (show p.values.length < x.values.length by omega)
  rw [h0,Option.map_some,Option.getD_some,show 0+1 = 1 by rfl] at w
  rw [hl,V_zero x _ (by omega)]; omega

private theorem two_value (hb : Base p) (hp : At p a i) (hx : Put p [a+2] x)
    (hs : expansionSite x.values = some (1,0)) (h0 : mountainParent x.values 0 (x.values.length-1) = some i)
    {k m : Nat} (hk : k ≤ m) (hj : j < p.values.length) :
    V (expandY x m) 0 (k*p.values.length+j) = V x 0 j + k*a := by
  unfold Put at hx
  have hl : x.values.length-1 = p.values.length := by simp [hx]
  have hi := hp.1
  have val : V x 0 i = a := by
    change x.values[i]?.getD 0 = a
    rw [hx,List.getElem?_append_left hi,hp.2.1]
  have w : V (expandY x m) 0 (k*p.values.length+j) = W x ∅ 1 0 m 0 (k*p.values.length+j) := by
    change (expandY x m).values[_]?.getD 0 = _
    rw [← frozen_empty,frozen_at_site hs]; rfl
  rw [w]
  clear w
  induction k generalizing j with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    cases m with
    | zero =>
      unfold W
      rw [← frozen_at_site hs,frozen_empty,expandY_zero]
      change (x.values.take _)[j]?.getD 0 = x.values[j]?.getD 0
      rw [List.getElem?_take,if_pos (by omega)]
    | succ m =>
      have e := first_value hs (m:=m) (F:=∅) (.inl rfl) (show 0 ≤ 1 by decide) j (by omega)
      rw [if_neg (by omega),Nat.add_zero] at e
      exact e
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      induction j using Nat.strong_induction_on with
      | h j inner =>
        have top := copyMountainRow_getD_copy
          (show x.values.length-1 ≤ (mountainLayer x.values 1).values.length by simp [mountainLayer,layerAfter_length])
          (expansionSite_root_lt hs) hk (localColumn:=j) (by omega)
        simp only [Nat.zero_add,Nat.sub_zero,hl] at top
        have par := frozenParent_at x ∅ 0 0 k j p.values.length (by omega) hj
        simp only [Finset.notMem_empty,↓reduceIte,Nat.zero_add,Nat.not_lt_zero,hl,
          show p.values.length + k * p.values.length = (k+1)*p.values.length by rw [Nat.succ_mul,Nat.add_comm]] at par
        have le := Nat.mul_le_mul_right p.values.length hk
        rw [copy_rec hs (m:=m) (F:=∅) (.inl rfl) (show 0 < 1 by decide) (by rw [hl,Nat.sub_zero]; omega),
          show W x ∅ 1 0 (m+1) 1 ((k+1)*p.values.length+j) = V x 1 j by rw [W,frozenRow_top,hl]; exact top,par]
        by_cases z : j = 0
        · subst j
          rw [hl] at h0
          simp only [↓reduceIte,h0,Option.map_some,Option.getD_some]
          rw [Nat.add_comm i (k*p.values.length),ih (by omega) hi,val,V_zero x 0 (by omega),V_zero x 1 (by omega),Nat.succ_mul]
          omega
        · obtain ⟨d,hd⟩ : ∃ d, mountainParent x.values 0 j = some d := by
            cases e : mountainParent x.values 0 j with
            | some d => exact ⟨_,rfl⟩
            | none =>
              have e' : x.values[j]?.getD 0 = 1 := (Gap.none_iff x.legal (by omega)).mp e
              rw [hx,List.getElem?_append_left hj] at e'
              have := hb.2 j (by omega) hj
              omega
          have hdj := layerParent_some_lt hd
          have wj := row_rec x 0 (show j < x.values.length by omega)
          rw [hd,Option.map_some,Option.getD_some,show 0+1 = 1 by rfl] at wj
          simp only [z,↓reduceIte,hd,Option.map_some,Option.getD_some]
          rw [Nat.add_comm d ((k+1)*p.values.length),inner d hdj (by omega)]
          omega

theorem two_expand (hb : Base p) (hp : At p a i)
    (h : ∀ j, i < j → j < p.values.length → a+2 ≤ p.values[j]?.getD 0)
    (h1 : mountainParent x.values 1 p.values.length = some 0) (hx : Put p [a+2] x) (m : Nat) :
    Put p (shift a (expandY x m)) (expandY x (m+1)) ∧ I x m = expandY x m := by
  obtain ⟨hs,h0⟩ := two_site hp h h1 hx
  have hl : x.values.length-1 = p.values.length := by unfold Put at hx; simp [hx]
  have len (k : Nat) : (expandY x k).values.length = (k+1)*p.values.length := by
    rw [← frozen_empty,frozen_at_site hs,frozenRow_length hs,hl,Nat.sub_zero,Nat.succ_mul,Nat.add_comm]
  constructor
  · unfold Put shift
    apply List.ext_getElem (by rw [List.length_append,List.length_map,len,len,Nat.succ_mul (m+1),Nat.add_comm])
    intro j hj hj'
    suffices he : (expandY x (m+1)).values[j]?.getD 0 =
        (p.values ++ (expandY x m).values.map (· + a))[j]?.getD 0 by
      simpa only [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hj',Option.getD_some] using he
    by_cases hlt : j < p.values.length
    · have e := two_value hb hp hx hs h0 (Nat.zero_le (m+1)) hlt
      simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at e
      rw [List.getElem?_append_left hlt]
      change V (expandY x (m+1)) 0 j = _
      rw [e]
      change x.values[j]?.getD 0 = _
      unfold Put at hx
      rw [hx,List.getElem?_append_left hlt]
    let l := j-p.values.length
    have ll : l < (m+1)*p.values.length := by
      rw [len,Nat.succ_mul (m+1)] at hj
      unfold l; omega
    have hk : l/p.values.length ≤ m := Nat.le_of_lt_succ <| (Nat.div_lt_iff_lt_mul hb.1).mpr ll
    have hm := Nat.mod_lt l hb.1
    have hd := Nat.div_add_mod l p.values.length
    rw [Nat.mul_comm] at hd
    have hleft := two_value hb hp hx hs h0 (Nat.succ_le_succ hk) hm
    have hright := two_value hb hp hx hs h0 hk hm
    rw [hd] at hright
    rw [show (l / p.values.length + 1) * p.values.length + l % p.values.length = j by
      rw [Nat.succ_mul]; dsimp [l] at *; omega,Nat.succ_mul] at hleft
    rw [List.getElem?_append_right (by omega),List.getElem?_map]
    change V (expandY x (m+1)) 0 j = ((expandY x m).values[l]?.map (· + a)).getD 0
    have hvl : ((expandY x m).values[l]?.map (· + a)).getD 0 = V (expandY x m) 0 l + a := by
      change _ = (expandY x m).values[l]?.getD 0 + a
      rw [List.getElem?_eq_getElem (by rw [len]; exact ll),Option.map_some,Option.getD_some,Option.getD_some]
    rw [hvl,hleft,hright,Nat.add_assoc]
  · apply I_eq_of_site_le_one _ m
    intro h y e
    rw [hs] at e; cases e; decide

end ZeroY.IBMS.Tree
