import R5IBPriceAlign
import R5IBTreeCargo

/-! 普通子项和实际 I 子项的标签位置及内容相同。 -/
namespace ZeroY.IBMS.Price
open Tree Gap Lift RankBridge Forest
set_option autoImplicit false

variable {X D A : Expr} {c k h r i j n : Nat} {F : Freeze}

structure Fit (D A : Expr) (h c : Nat) : Prop where
  len : D.values.length = A.values.length
  base : ∀ j, j < A.values.length → P D.values 0 j = P A.values 0 j
  top : ∀ j, j < A.values.length → V D.values h j = V A.values h j
  change : ∀ {r j}, r < h → j < A.values.length → P D.values r j = P A.values r j ∨
    (P D.values r j = some c ∧ P A.values r j ≠ none)
  head : Visible A 0 c
  pos : 0 < h

theorem low_change (hs : expansionSite X.values = some (h,c)) (hf : Accepted X (k+1) F)
    (hr : r < h) (hj : j < (expandY X (k+1)).values.length) :
    P (frozen X F (k+1)).values r j = P (expandY X (k+1)).values r j ∨
    (0 < r ∧ P (frozen X F (k+1)).values r j = some c ∧ P (expandY X (k+1)).values r j ≠ none) := by
  unfold P
  rw [hf.low hs hr (by rw [frozen_length]; exact hj),ordinary_low hs hr hj]
  by_cases less : j < X.values.length-1
  · left; rw [StrictPath.first_parent hs _ _ less.le,StrictPath.first_parent hs _ _ less.le]
  let w := X.values.length-1-c
  have hw : 0 < w := Nat.sub_pos_of_lt (expansionSite_root_lt hs)
  let b := (j-(X.values.length-1))/w
  let t := (j-(X.values.length-1))%w
  have ht : t < w := Nat.mod_lt _ hw
  have e : j = X.values.length-1+b*w+t := by
    have eq : w*b+t = j-(X.values.length-1) := Nat.div_add_mod _ _
    rw [Nat.mul_comm w b] at eq; omega
  rw [e,frozenParent_at X F r c b t w rfl ht,frozenParent_at X ∅ r c b t w rfl ht,
    if_neg (Finset.notMem_empty _)]
  by_cases bad : (r,if t = 0 then X.values.length-1 else c+t) ∈ F
  · rw [if_pos bad]
    obtain ⟨_,_,site,lo,_,_,_,par,_⟩ := hf.allowed bad
    rw [hs] at site; cases site
    right
    refine ⟨lo,par,?_⟩
    simp only at par
    rw [par,Option.map_some]; exact Option.some_ne_none _
  · rw [if_neg bad]; exact .inl rfl

theorem fit_child (hs : expansionSite X.values = some (h,c)) (hf : Accepted X (k+1) F)
    (pos : 0 < h) (vis : Visible X 0 c) : Fit (frozen X F (k+1)) (expandY X (k+1)) h c := by
  refine ⟨frozen_length ..,fun j hj => (low_change hs hf pos hj).resolve_right (fun e =>
    (Nat.lt_irrefl 0) e.1),?_,fun hr hj => (low_change hs hf hr hj).imp_right And.right,?_,pos⟩
  · intro j hj
    rw [child_len hs] at hj
    change StrictPath.V _ _ _ = StrictPath.V _ _ _
    rw [actual_row hs hf le_rfl hj,← frozen_empty X (k+1),actual_row hs (.inl rfl) le_rfl hj,
      StrictPath.W,StrictPath.W,frozenRow_top,frozenRow_top]
  · have pre : (X.take (X.values.length-1)).values <+: (expandY X (k+1)).values := by
      rw [← expandY_zero]; exact ordinary_prefix X (Nat.zero_le _)
    have hi : c < lastCol X := expansionSite_root_lt hs
    have len : (X.take (X.values.length-1)).values.length = lastCol X := by
      simp [Expr.take,lastCol]
    have initial : (X.take (X.values.length-1)).values <+: X.values := List.take_prefix ..
    suffices ∀ i, Visible X 0 i → i < lastCol X → Visible (expandY X (k+1)) 0 i from this c vis hi
    intro i v
    induction v with
    | base => intro h; exact .base (lt_of_lt_of_le (by omega) pre.length_le)
    | @child i j prev _ par gap root ih =>
      intro hj
      have le := layerParent_some_lt par
      have cmp (r : Nat) := pref_row pre r (by omega : j < (X.take (X.values.length-1)).values.length)
      have old (r : Nat) := pref_row initial r (by omega : j < (X.take (X.values.length-1)).values.length)
      have eq : V (expandY X (k+1)).values 1 j = V X.values 1 j := (cmp 1).1.trans (old 1).1.symm
      exact .child (ih (by omega)) (Nat.zero_le _) ((cmp 0).2.trans ((old 0).2.symm.trans par))
        (eq.symm ▸ gap) (fun e => eq.trans (root e))

theorem Fit.one (f : Fit D A h c) (hi : i < A.values.length) : V D.values 1 i = 1 ↔ V A.values 1 i = 1 := by
  rcases (show 1 ≤ h from f.pos).eq_or_lt with e|lt
  · rw [e,f.top i hi]
  rw [← none_iff D.legal (by rw [f.len]; exact hi),← none_iff A.legal hi]
  rcases f.change lt hi with e|⟨e,ne⟩
  · rw [e]
  · simp [e,ne]

variable {q : Expr}

theorem hidden (lab : Label A q i n) (hj : j < q.values.length) : ¬ Visible A 0 (n+j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro vis
    have lt := lab.before
    have pos : 0 < n+j := by omega
    obtain ⟨v,p⟩ := lab.rows 0 j hj
    cases e : mountainParent q.values 0 j with
    | none =>
      have a := (lab.rows 1 j hj).1
      have no : P q.values 1 j = none := no_higher (s:=q) (by decide : 0 ≤ 1) e
      have one : V A.values 1 (n+j) = 1 := a.trans (by
        rw [if_neg (by decide),Nat.add_zero]; exact (none_iff q.legal hj).mp no)
      generalize n+j = u at vis pos one
      cases vis with
      | base => omega
      | child _ _ _ gap => omega
    | some d =>
      have dl := layerParent_some_lt e
      rw [e,move] at p
      exact ih d dl (by omega) (vis.anc (r:=0) (.single p))

theorem Fit.interior (f : Fit D A h c) (lab : Label A q i n) (hj : j < q.values.length) :
    ∃ z, n ≤ z ∧ V D.values 1 z = 1 ∧ (n+j = z ∨ Ancestor (P D.values 0) (n+j) z) := by
  have len := lab.within
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases e : mountainParent q.values 0 j with
    | none =>
      refine ⟨n+j,by omega,(f.one (by omega)).mpr ?_,.inl rfl⟩
      have no : P q.values 1 j = none := no_higher (s:=q) (by decide : 0 ≤ 1) e
      exact (lab.rows 1 j hj).1.trans (by
        rw [if_neg (by decide),Nat.add_zero]; exact (none_iff q.legal hj).mp no)
    | some d =>
      have dl := layerParent_some_lt e
      have p : P D.values 0 (n+j) = some (n+d) := by
        rw [f.base _ (by omega)]; exact (lab.rows 0 j hj).2.trans (by rw [e,move])
      obtain ⟨z,lz,o,path⟩ := ih d dl (by omega)
      refine ⟨z,lz,o,.inr ?_⟩
      rcases path with rfl|pa
      · exact .single p
      · exact .head p pa

theorem Fit.tag_parent (f : Fit D A h c) (lab : Label A q i n) (hj : j < q.values.length)
    (hr : 0 < r) (hr' : r < h) : P D.values r (n+j) = P A.values r (n+j) := by
  have len := lab.within
  rcases f.change hr' (by omega : n+j < A.values.length) with eq|⟨par,ne⟩
  · exact eq
  have less := layerParent_some_lt par
  have low : c < n := by
    by_contra! lo
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact hidden lab (by omega : d < q.values.length) f.head
  have anc : Ancestor (P D.values 1) (n+j) c := by
    rcases (show 1 ≤ r from hr).eq_or_lt with rfl|lt
    · exact .single par
    exact (ancestor_iff D 1 _ _).mpr (YesMetaZFC.BMS.isAncestor_of_lt_row lt
      ((ancestor_iff D r _ _).mp (.single par)))
  exfalso
  clear par less ne
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have ge {d : Nat} (p : P D.values 1 (n+j) = some d) : n ≤ d := by
      obtain ⟨z,lz,o,path⟩ := f.interior lab hj
      have lt : V D.values 1 d < V D.values 1 (n+j) := (next_iff.mp p).2.1
      have l : 0 < V D.values 1 d := by
        have := layerParent_some_lt p
        have bound : d < D.values.length := by rw [f.len]; omega
        rw [V,List.getElem?_eq_getElem (by simpa [mountainLayer,layerAfter_length] using bound),Option.getD_some]
        exact (mountainLayer_legal D.legal 1).1 _ (List.getElem_mem _)
      rcases path with rfl|pa
      · omega
      · exact lz.trans ((next_iff.mp p).2.2 _ pa (by change V D.values 1 z < V D.values 1 (n+j); omega))
    rcases YesMetaZFC.BMS.transGen_head anc with p|⟨d,p,a⟩
    · exact not_le.mpr low (ge p)
    · have := layerParent_some_lt p
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (ge p)
      exact ih u (by omega) (by omega) a

theorem Fit.tag_rows (f : Fit D A h c) (lab : Label A q i n) (hj : j < q.values.length)
    (hr : 1 ≤ r) (hr' : r ≤ h) : V D.values r (n+j) = V A.values r (n+j) := by
  have len := lab.within
  induction hr' using Nat.decreasingInduction generalizing j with
  | self => exact f.top _ (by omega)
  | of_succ r hr' ih =>
    induction j using Nat.strong_induction_on with
    | h j inner =>
      have hd := StrictPath.row_rec D r (show n+j < D.values.length by rw [f.len]; omega)
      have ha := StrictPath.row_rec A r (show n+j < A.values.length by omega)
      change StrictPath.V _ _ _ = StrictPath.V _ _ _
      rw [hd,ha,show StrictPath.V D (r+1) (n+j) = StrictPath.V A (r+1) (n+j) from ih hj (by omega),
        show mountainParent D.values r (n+j) = mountainParent A.values r (n+j) from f.tag_parent lab hj hr hr',
        (lab.rows r j hj).2]
      cases hp : mountainParent q.values r j with
      | none => simp [move,show r ≠ 0 by omega]
      | some d =>
        have := layerParent_some_lt hp
        simp only [move,Option.map_some,Option.getD_some]
        rw [show StrictPath.V D r (n+d) = StrictPath.V A r (n+d) from inner d this (by omega)]

theorem Fit.tag_value (f : Fit D A h c) (lab : Label A q i n) (hj : j < q.values.length) :
    StrictPath.V D 0 (n+j) = StrictPath.V q 0 j + StrictPath.V D 0 i := by
  have len := lab.within
  induction j using Nat.strong_induction_on with
  | h j inner =>
    have hd := StrictPath.row_rec D 0 (show n+j < D.values.length by rw [f.len]; omega)
    have hq := StrictPath.row_rec q 0 hj
    have v : StrictPath.V D 1 (n+j) = StrictPath.V q 1 j :=
      (f.tag_rows lab hj le_rfl f.pos).trans (lab.rows 1 j hj).1
    have e := (f.base (n+j) (by omega)).trans (lab.rows 0 j hj).2
    unfold P at e
    rw [hd,hq,e,v]
    cases hp : mountainParent q.values 0 j with
    | none => simp [move,lab.before]
    | some d =>
      have := layerParent_some_lt hp
      simp only [move,Option.map_some,Option.getD_some,inner d this (by omega),Nat.add_assoc]

theorem Fit.take_tag (f : Fit D A h c) (lab : Label A q i n) :
    Put (D.take n) (shift (V D.values 0 i) q) (D.take (n+q.values.length)) := by
  have len : n+q.values.length ≤ D.values.length := by rw [f.len]; exact lab.within
  change D.values.take _ = D.values.take _ ++ _
  rw [List.take_add]
  apply congrArg (D.values.take n ++ ·)
  apply List.ext_getElem (by simp [shift]; omega)
  intro j hj hj'
  rw [shift,List.length_map] at hj'
  simp only [List.getElem_take,List.getElem_drop,shift,List.getElem_map]
  have e := f.tag_value lab hj'
  change D.values[n+j]?.getD 0 = q.values[j]?.getD 0 + _ at e
  rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem hj'] at e
  exact e

theorem Fit.edge (f : Fit D A h c) (par : P A.values 0 j = some i)
    (gap : 2 ≤ V A.values 1 j) : V D.values 0 i + 2 ≤ V D.values 0 j := by
  have jl := target_lt par
  have jd : j < D.values.length := by rw [f.len]; exact jl
  have ne := mt (f.one jl).mp (show V A.values 1 j ≠ 1 by omega)
  have pos : 0 < V D.values 1 j := by
    rw [V,List.getElem?_eq_getElem (by simpa [mountainLayer,layerAfter_length] using jd),Option.getD_some]
    exact (mountainLayer_legal D.legal 1).1 _ (List.getElem_mem _)
  rw [step (r:=0) jd,f.base _ jl,par] at ne pos
  change V D.values 0 j - V D.values 0 i ≠ 1 at ne
  change 0 < V D.values 0 j - V D.values 0 i at pos
  omega
end ZeroY.IBMS.Price
