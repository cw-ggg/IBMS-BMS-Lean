import R5IBGap

/-! 将四列序列的结论改写成补零矩阵的原生表述。 -/
namespace ZeroY.IBMS.Gap
set_option autoImplicit false
variable {k d n r : Nat} {a : Expr}

theorem depths (hd : 2 ≤ d) (hk : d+2 ≤ k) (hr : r ≤ k-2) :
    let depth := parentDepth (P (A k d) r)
    depth 0 = 0 ∧ depth 1 = 1 ∧ depth 2 = (if r = 0 then 2 else if r < d then 1 else 0) ∧
      depth 3 = 1 := by
  have u := rowsA hd hk hr
  have h := @left (A k d) r
  have z := Forest.parentDepth_none (mountainParent_zero (A k d) r)
  have q := (Forest.parentDepth_some h u.p1).trans (congrArg (·+1) z)
  refine ⟨z,q,?_,(Forest.parentDepth_some h u.p3).trans (congrArg (·+1) z)⟩
  have p := u.p2
  unfold edge at p
  split_ifs at p ⊢
  · exact (Forest.parentDepth_some h p).trans (congrArg (·+1) q)
  · exact (Forest.parentDepth_some h p).trans (congrArg (·+1) z)
  · exact Forest.parentDepth_none p

theorem height (hd : 2 ≤ d) (hk : d+2 ≤ k) :
    (mountainRows (maxValue (A k d)) ⟨A k d,linearParent⟩).length = k-1 := by
  have q := rowsA hd hk (le_refl (k-2))
  have p2 : P (A k d) (k-2) 2 = none := q.p2.trans (by
    simp [edge,show k-2 ≠ 0 by omega,show ¬ k-2 < d by omega])
  have last : (mountainLayer (A k d) (k-1)).values = [1,1,1,1] := by
    have len : (mountainLayer (A k d) (k-1)).values.length = 4 := by rw [mountainLayer,layerAfter_length]; rfl
    refine seq_ext len ?_
    intro j hj
    rw [len] at hj
    change V _ _ j = _
    rw [show k-1=k-2+1 by omega,step hj]
    rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl
    · rw [show P (A k d) (k-2) 0 = none from mountainParent_zero _ _]; rfl
    · rw [q.p1]; change V _ _ 1 - V _ _ 0 = 1; rw [q.v1,q.v0]; omega
    · rw [p2]; rfl
    · rw [q.p3]; change V _ _ 3 - V _ _ 0 = 1; rw [q.v3,q.v0]; omega
  apply le_antisymm
  · apply mountainRows_length_le_of_layerAfter_all_ones
    unfold mountainLayer at last
    rw [last]; rfl
  · by_contra! h
    have u := mountainRows_getD_depth (layer:=⟨A k d,linearParent⟩) (legalA hd hk).1
      le_rfl (by decide : 1 < 4) (k-2)
    rw [List.getElem?_eq_none (i:=k-2) (by dsimp only; omega)] at u
    have hh : 0 = 1 := u.trans (depths hd hk (le_refl (k-2))).2.1
    contradiction

def raw (k d : Nat) : Matrix :=
  [List.replicate (k-1) 0,List.replicate (k-1) 1,
    2 :: (List.replicate (d-1) 1 ++ List.replicate (k-1-d) 0),List.replicate (k-1) 1]

theorem matrix (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d) :
    (encode a).raw = raw k d := by
  rw [encode_raw_eq_encodeRaw,ha]
  have len : (encodeRaw (A k d)).length = 4 := encodeRaw_length _
  apply List.ext_getElem (show (encodeRaw (A k d)).length = (raw k d).length from len)
  intro j hu hv
  have h := encodeRaw_column_length (List.getElem_mem hu)
  rw [height hd hk] at h
  have lj : j < 4 := by omega
  have h' : ((raw k d)[j]).length = k-1 := by
    rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl <;> simp [raw]
    omega
  apply seq_ext (h.trans h'.symm)
  intro r hr
  have hr' : r ≤ k-2 := by omega
  have e := encodeRaw_entry_depth (legalA hd hk) (column:=j) lj r
  rw [matrixEntry,List.getElem?_eq_getElem hu,Option.getD_some,columnEntry] at e
  rw [e]
  obtain ⟨z,x,y,w⟩ := depths hd hk hr'
  have rep (c : Nat) : (List.replicate (k-1) c)[r]?.getD 0 = c := by
    rw [List.getElem?_replicate_of_lt (by omega)]; rfl
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl
  · exact z.trans (rep 0).symm
  · exact x.trans (rep 1).symm
  · refine y.trans ?_
    change _ = (2 :: (List.replicate (d-1) 1 ++ List.replicate (k-1-d) 0))[r]?.getD 0
    cases r with
    | zero => rfl
    | succ r =>
      rw [if_neg (Nat.succ_ne_zero _),List.getElem?_cons_succ]
      split
      · rw [List.getElem?_append_left (by rw [List.length_replicate]; omega),
          List.getElem?_replicate_of_lt (by omega)]; rfl
      · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),
          List.length_replicate,List.getElem?_replicate_of_lt (by omega)]; rfl
  · exact w.trans (rep 1).symm

open YesMetaZFC.BMS

theorem native {x : ValidArray} (hd : 2 ≤ d) (hk : d+2 ≤ k) (hx : x.raw = raw k d) :
    iDomain x ∧ Generated x ∧ iRank x < bRank x := by
  let a : Expr := ⟨A k d,legalA hd hk⟩
  have ha : a.values = A k d := rfl
  have eq : x = encode a := ValidArray.ext (hx.trans (matrix hd hk ha).symm)
  rw [eq]
  obtain ⟨gi,gb⟩ := StrictPath.common hd hk ha
  exact ⟨⟨_,gi,rfl⟩,generated_encode gb,strict hd hk ha⟩

theorem native_endpoint {x : ValidArray} (hn : 3 ≤ n)
    (hx : x.raw = [List.replicate n 0,List.replicate n 1,
      2 :: 1 :: List.replicate (n-2) 0,List.replicate n 1]) :
    iDomain x ∧ Generated x ∧ iRank x < bRank x :=
  native (d:=2) (k:=n+1) le_rfl (by omega) hx

end ZeroY.IBMS.Gap
