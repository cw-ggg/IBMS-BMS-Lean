import R5IBFreezeBase

/-! 新块按原底行树逐点求和。最后额外写入来源末列。 -/
namespace ZeroY.IBMS.LocalFreeze
open Gap Forest
set_option autoImplicit false
variable {X : Expr} {x y d i j k b : Nat}

noncomputable def W (X : Expr) (y d b : Nat) (i : Nat) : Nat :=
  if i = y then V X.values 0 b + d + 1 else
    match _h : P X.values 0 i with
    | none => 1
    | some p => W X y d b p + V X.values 1 i + inc X y d i
termination_by i
decreasing_by exact left _ _ _h

theorem W_root (X : Expr) (y d b : Nat) : W X y d b y = V X.values 0 b + d + 1 := by rw [W,if_pos rfl]

theorem W_step (lo : y < i) (h : P X.values 0 i = some j) :
    W X y d b i = W X y d b j + V X.values 1 i + inc X y d i := by
  rw [W,if_neg lo.ne']; split <;> simp_all

theorem W_pos (X : Expr) (y d b i : Nat) : 0 < W X y d b i := by
  rw [W]
  split
  · omega
  split
  · omega
  next p h => have := pos X 1 (valid h); omega

noncomputable def block (X : Expr) (x y d b : Nat) : Sequence :=
  (List.range (x-y)).map (fun t => W X y d b (y+t))

noncomputable def D (s : Site X x y d) (b : Nat) : Expr := by
  have l := s.lt
  refine ⟨X.values.take x ++ block X x y d b ++ [W X y d b b + d + 3],?_,?_⟩
  · intro n h
    simp only [List.mem_append,List.mem_singleton] at h
    rcases h with (h|h)|rfl
    · exact (legal_take X.legal x).1 _ h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact W_pos ..
    · omega
  · have ne : X.values.take x ≠ [] := List.length_pos_iff.mp (by rw [List.length_take,s.len]; omega)
    rw [List.append_assoc,List.head?_append_of_ne_nil _ ne]
    exact .inr ((legal_take X.legal x).2.resolve_left ne)

theorem dlen (s : Site X x y d) (b : Nat) : (D s b).values.length = loc x y x + 1 := by
  simp [D,s.len,block,loc,Nat.add_assoc]

theorem dpre (s : Site X x y d) (b : Nat) (hi : i < x) (r : Nat) :
    V (D s b).values r i = V X.values r i ∧ P (D s b).values r i = P X.values r i := by
  induction r generalizing i with
  | zero =>
    have e (k : Nat) (hk : k < x) : V (D s b).values 0 k = V X.values 0 k := by
      have l : (X.values.take x).length = x := by simp [s.len]
      rw [base,base,D]; simp only [List.append_assoc,List.getElem?_append_left (l.symm ▸ hk),List.getElem?_take_of_lt hk]
    exact ⟨e i hi,layerParent_congr_below (legal_layerAfter_rootInvariant (D s b).legal 0).leftward
      (fun k hk => e k (by omega)) (fun _ _ => rfl)⟩
  | succ r ih =>
    have e (k : Nat) (hk : k < x) : V (D s b).values (r+1) k = V X.values (r+1) k := by
      rw [step (by rw [dlen]; unfold loc; omega),step (by rw [s.len]; omega),(ih hk).2]
      cases h : P X.values r k with
      | none => rfl
      | some j => simp only [(ih hk).1,(ih ((left _ _ h).trans hk)).1]
    refine ⟨e i hi,layerParent_congr_below (legal_layerAfter_rootInvariant (D s b).legal (r+1)).leftward
      (fun k hk => e k (by omega)) ?_⟩
    intro k hk
    unfold mountainLayer
    rw [layerAfter_succ_next,layerAfter_succ_next]
    exact (ih (by omega : k < x)).2

theorem dval (s : Site X x y d) (p : P X.values 0 x = some b) (lo : y ≤ i) (hi : i ≤ x) :
    V (D s b).values 0 (loc x y i) = W X y d b i := by
  have len : (X.values.take x).length = x := by simp [s.len]
  have width : (block X x y d b).length = x-y := by simp [block]
  rw [base,D]
  dsimp only
  rcases hi.eq_or_lt with rfl|lt
  · rw [List.getElem?_append_right (by rw [List.length_append,len,width]),
      List.length_append,len,width,Nat.sub_self,W_step s.lt p,s.diff,inc_high s.high]
    simp; omega
  · rw [List.getElem?_append_left (by rw [List.length_append,len,width]; unfold loc; omega),
      List.getElem?_append_right (by rw [len]; unfold loc; omega),len,block,List.getElem?_map,
      List.getElem?_range (by unfold loc; omega),Option.map_some,Option.getD_some]
    rw [show y+(loc x y i-x) = i by unfold loc; omega]

private theorem sibling (par : P X.values 0 i = some k) (par' : P X.values 0 j = some k)
    (kj : k < j) (ji : j < i) (yk : y ≤ k) : W X y d b i ≤ W X y d b j := by
  have h : V X.values 0 i ≤ V X.values 0 j := by
    rw [P,mountainParent,layerParent_eq_nearestSmaller] at par
    exact not_lt.mp (fun bad => not_le.mpr kj (((nearestSmaller_some_iff
      (fun h => linearParent_leftward h)).mp par).2.2 _ (linearParent_ancestor_of_lt ji) bad))
  have a : V X.values 1 i ≤ V X.values 1 j := by
    rw [step (r:=0) (valid par),step (r:=0) (valid par'),par,par']; exact Nat.sub_le_sub_right h _
  rw [W_step (yk.trans_lt (kj.trans ji)) par,W_step (yk.trans_lt kj) par']
  unfold inc
  split_ifs with hi hj <;> try omega
  obtain ⟨l,hk⟩ := (high_parent par (yk.trans_lt (kj.trans ji))).mp hi
  exact False.elim (hj ((high_parent par' (yk.trans_lt kj)).mpr ⟨l.trans a,hk⟩))

theorem between (par : P X.values 0 i = some k) (kj : k < j) (ji : j < i) (yk : y ≤ k) :
    W X y d b i ≤ W X y d b j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have anc : Anc X j k := by
      rw [P,mountainParent,layerParent_eq_nearestSmaller] at par
      rw [Anc,P,mountainParent,layerParent_eq_nearestSmaller]
      exact nearestSmaller_ancestor_of_between (fun h => linearParent_leftward h) par
        (linearParent_ancestor_of_lt ji) kj
    rcases YesMetaZFC.BMS.transGen_head anc with h|⟨t,h,a⟩
    · exact sibling par h kj ji yk
    have lt := left _ _ h
    have le := ih t lt (ancestor_lt (left _ _) a) (lt.trans ji)
    rw [W_step (yk.trans_lt kj) h]; omega

theorem dparent (s : Site X x y d) (p : P X.values 0 x = some b) (lo : y < i) (hi : i ≤ x)
    (par : P X.values 0 i = some k) : P (D s b).values 0 (loc x y i) = some (loc x y k) := by
  have lt := left _ _ par
  have yk : y ≤ k := by
    obtain ⟨z,hz,le⟩ := s.parent lo hi
    cases par.symm.trans hz; exact le
  apply initial (by unfold loc; omega)
  · change V (D s b).values 0 _ < V (D s b).values 0 _
    rw [dval s p yk (lt.le.trans hi),dval s p lo.le hi,W_step lo par]
    have := pos X 1 (valid par); omega
  intro t h₁ h₂
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show x-y ≤ t by unfold loc at h₁; omega)
  change V (D s b).values 0 _ ≤ V (D s b).values 0 (loc x y j)
  unfold loc at h₁ h₂
  rw [dval s p lo.le hi,dval s p (by omega : y ≤ j) (by omega)]
  exact between par (by omega) (by omega) yk

theorem loc_y (h : y < x) : loc x y y = x := Nat.add_sub_of_le h.le

theorem droot (s : Site X x y d) (p : P X.values 0 x = some b) :
    P (D s b).values 0 x = some b ∧ V (D s b).values 1 x = d+1 := by
  have lt := left _ _ p
  have v : V (D s b).values 0 x = V X.values 0 b + d + 1 := by
    simpa only [loc_y s.lt,W_root] using dval s p le_rfl s.lt.le
  have par : P (D s b).values 0 x = some b := by
    apply initial lt
    · change V (D s b).values 0 b < V (D s b).values 0 x
      rw [(dpre s b lt _).1,v]; omega
    intro t lo hi
    have old : V X.values 0 x ≤ V X.values 0 t := by
      rw [P,mountainParent,layerParent_eq_nearestSmaller] at p
      exact not_lt.mp (fun bad => not_le.mpr lo (((nearestSmaller_some_iff
        (fun h => linearParent_leftward h)).mp p).2.2 _ (linearParent_ancestor_of_lt hi) bad))
    have diff := s.diff
    rw [step (r:=0) (valid p),p] at diff
    change V X.values 0 x - V X.values 0 b = _ at diff
    change V (D s b).values 0 x ≤ V (D s b).values 0 t
    rw [v,(dpre s b hi _).1]; omega
  refine ⟨par,?_⟩
  rw [step (r:=0) (by rw [dlen]; unfold loc; omega),par]
  simp only [v,(dpre s b lt 0).1]; omega

theorem dfirst (s : Site X x y d) (p : P X.values 0 x = some b) (lo : y < i) (hi : i ≤ x) :
    V (D s b).values 1 (loc x y i) = V X.values 1 i + inc X y d i := by
  obtain ⟨k,par,yk⟩ := s.parent lo hi
  rw [step (r:=0) (by rw [dlen]; unfold loc; omega),dparent s p lo hi par]
  simp only [dval s p lo.le hi,dval s p yk ((left _ _ par).le.trans hi),W_step lo par]; omega

end ZeroY.IBMS.LocalFreeze
