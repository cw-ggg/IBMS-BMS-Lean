import R5IBFreezeSource

/-! 第 2 行值为 1 的列阻断后续父搜索。 -/
namespace ZeroY.IBMS.LocalFreeze
open Gap Forest
set_option autoImplicit false
variable {X Y : Expr} {x y d i j k b r : Nat} {F : Freeze}

theorem actual (s : Site X x y d) (a : Accepted X 1 F) (hr : r ≤ 2) (hj : j < loc x y x) :
    V (frozen X F 1).values r j = StrictPath.W X F 2 y 1 r j := by
  induction r generalizing j with
  | zero => rw [base,frozen_at_site s.site]; rfl
  | succ r ih =>
    have jl : j < (frozen X F 1).values.length := by
      rw [frozen_at_site s.site,frozenRow_length s.site,← s.last,Nat.one_mul]; exact hj
    have recu := StrictPath.copy_rec s.site (m:=0) a hr
      (by rw [← s.last,Nat.one_mul]; exact hj : j < X.values.length-1+(0+1)*(X.values.length-1-y))
    have e := StrictPath.row_rec (frozen X F 1) r jl
    change V _ _ _ = V _ _ _ + ((mountainParent _ _ _).map (V (frozen X F 1).values r)).getD 0 at e
    rw [a.low (m:=0) s.site hr jl,ih (by omega) hj] at e
    cases f : frozenParent X F y r j with
    | none => rw [f] at e recu; exact Nat.add_right_cancel (e.symm.trans recu)
    | some u =>
      have := StrictPath.frozen_left s.site (m:=0) a hr f
      rw [f,Option.map_some,ih (by omega) (by omega : u < loc x y x)] at e
      rw [f,Option.map_some] at recu
      exact Nat.add_right_cancel (e.symm.trans recu)

theorem trial_len (s : Site X x y d) (F : Freeze) : (frozen X F 1).values.length = loc x y x := by
  rw [frozen_at_site s.site,frozenRow_length s.site,← s.last,Nat.one_mul]

theorem trial_top (s : Site X x y d) (a : Accepted X 1 F) (lo : y ≤ i) (hi : i < x) :
    V (frozen X F 1).values 2 (loc x y i) = V X.values 2 i := by
  rw [actual s a le_rfl (by unfold loc; omega),StrictPath.W,frozenRow_top,← s.last]
  simpa only [Nat.one_mul,loc] using copied_val s lo hi 1 1 le_rfl

theorem common_top (s : Site X x y d) (p : P X.values 0 x = some b) (hj : j < loc x y x) :
    V (frozen X (M X x y d) 1).values 2 j = V (expandY X 1).values 2 j := by
  rw [show 1 = 0+1 by rfl,(verified s p).identity s.site,source_eq s p]
  have ds := dsite s p
  have pre : V (expandY (D s b) 0).values 2 j = V (D s b).values 2 j := by
    obtain ⟨c,_,_,last⟩ := site_context ds
    rw [dlast] at last
    have eq (r : Nat) (i : Nat) (hi : i < loc x y x) :
        P (expandY (D s b) 0).values r i = P (D s b).values r i := by
      unfold P
      rw [← bms_parent_encode_mountain,encode_expandY,BMS.parent_expand_prefix c _ _ (last.symm ▸ hi),
        bms_parent_encode_mountain]
    suffices ∀ r i, i < loc x y x → V (expandY (D s b) 0).values r i = V (D s b).values r i from this 2 j hj
    intro r
    induction r with
    | zero =>
      intro i h; rw [base,base,expandY_zero]; change ((D s b).values.take _)[i]?.getD 0 = _
      rw [dlast,List.getElem?_take_of_lt h]
    | succ r ih =>
      intro i hi
      rw [step (by rw [expandY_zero]; simp [Expr.take,dlen]; omega),step (by rw [dlen]; omega),eq _ _ hi]
      cases z : P (D s b).values r i with
      | none => rfl
      | some k => simp only [ih i hi,ih k ((left _ _ z).trans hi)]
  rw [pre,← frozen_empty X (0+1)]
  rcases lt_or_ge j x with old|new
  · rw [(dpre s b old _).1,actual s (.inl rfl) le_rfl hj,StrictPath.W,frozenRow_top,← s.last,
      copyMountainRow_getD_prefix (by rw [mountainLayer,layerAfter_length,s.len]; omega) old]; rfl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : x-y ≤ j)
  unfold loc at hj
  exact (dtop s p (by omega : y ≤ i) (by omega)).trans (trial_top s (.inl rfl) (by omega) (by omega)).symm

private theorem follow {f g : ParentMap} (hf : Leftward f) (hg : Leftward g) (a : Ancestor f i j)
    (ok : ∀ t, j < t → (t = i ∨ Ancestor f i t) → f t = g t) :
    Ancestor g i j ∧ ∀ t, j < t → Ancestor g i t → Ancestor f i t := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have eq := ok i (ancestor_lt hf a) (.inl rfl)
    rcases YesMetaZFC.BMS.transGen_head a with h|⟨k,h,ak⟩
    · have e := eq.symm.trans h
      refine ⟨.single e,?_⟩
      intro t lt at'
      rcases ancestor_eq_or_below_parent e at' with rfl|ta
      · omega
      · have := ancestor_lt hg ta; omega
    obtain ⟨path,back⟩ := ih k (hf h) ak (by
      rintro t lt (rfl|a)
      · exact ok t lt (.inr (.single h))
      · exact ok t lt (.inr (.head h a)))
    have e := eq.symm.trans h
    refine ⟨.head e path,?_⟩
    intro t lt at'
    rcases ancestor_eq_or_below_parent e at' with rfl|ta
    · exact .single h
    exact .head h (back t lt ta)

private theorem next_equal (len : X.values.length = Y.values.length)
    (val : ∀ i, i < X.values.length → V X.values (r+1) i = V Y.values (r+1) i)
    (prev : ∀ i, i < X.values.length → V X.values (r+1) i ≠ 1 → P X.values r i = P Y.values r i)
    (hi : i < X.values.length) : P X.values (r+1) i = P Y.values (r+1) i := by
  cases par : P X.values (r+1) i with
  | none =>
    exact ((none_iff Y.legal (len ▸ hi)).mpr ((val _ hi).symm.trans ((none_iff X.legal hi).mp par))).symm
  | some j =>
    obtain ⟨anc,lt,skip⟩ := next_iff.mp par
    have jl := left _ _ par
    have one : 1 < V X.values (r+1) i := lt_of_le_of_lt (pos X _ (jl.trans hi)) lt
    have ok (t : Nat) (jt : j < t) (path : t=i ∨ Ancestor (P X.values r) i t) :
        P X.values r t = P Y.values r t := by
      rcases path with rfl|a
      · exact prev _ hi one.ne'
      exact prev _ ((ancestor_lt (left _ _) a).trans hi) (fun h => not_le.mpr jt
        (skip t a (by rw [h]; exact one)))
    obtain ⟨a,back⟩ := follow (left _ _) (left _ _) anc ok
    symm
    apply next_iff.mpr
    refine ⟨a,(val _ (jl.trans hi)).symm.trans_lt (lt.trans_eq (val _ hi)),?_⟩
    intro t at' smaller
    by_contra! jt
    have ta := back t jt at'
    apply not_le.mpr jt (skip t ta _)
    rw [val _ ((ancestor_lt (left _ _) ta).trans hi),val _ hi]; exact smaller

theorem low_same (s : Site X x y d) (p : P X.values 0 x = some b) (hi : i < loc x y x)
    (ne : V (frozen X (M X x y d) 1).values 2 i ≠ 1) :
    P (frozen X (M X x y d) 1).values 1 i = P (expandY X 1).values 1 i := by
  have v := verified s p
  have h : i < (frozen X (M X x y d) 1).values.length := by rw [trial_len s]; exact hi
  unfold P
  rw [v.low (m:=0) s.site (by decide) h,ordinary_low s.site (by decide) (by rw [← frozen_length X (M X x y d)]; exact h)]
  by_cases l : i ≤ x
  · rw [StrictPath.first_parent s.site _ _ (s.last ▸ l),StrictPath.first_parent s.site _ _ (s.last ▸ l)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : x-y ≤ i)
  unfold loc at hi
  have yj : y < j := by omega
  have jx : j < x := by omega
  rw [first s.last.symm yj jx,first s.last.symm yj jx,if_neg (Finset.notMem_empty _)]
  by_cases m : (1,j) ∈ M X x y d
  · obtain ⟨_,_,_,par,eq⟩ := memM.mp m
    exfalso
    apply ne
    rw [common_top s p hi,← frozen_empty X 1]
    change V _ 2 (loc x y j) = _
    rw [trial_top s (.inl rfl) yj.le jx,step (r:=1) (valid par),par]
    simp [eq,s.root]
  rw [if_neg m]

theorem high_same (s : Site X x y d) (p : P X.values 0 x = some b) (r : Nat) (hr : 2 ≤ r)
    (hi : i < loc x y x) :
    V (frozen X (M X x y d) 1).values r i = V (expandY X 1).values r i ∧
    P (frozen X (M X x y d) 1).values r i = P (expandY X 1).values r i := by
  have len := frozen_length X (M X x y d) 1
  have ht := trial_len s (M X x y d)
  induction hr generalizing i with
  | refl =>
    exact ⟨common_top s p hi,next_equal (r:=1) len (fun _ h => common_top s p (h.trans_eq ht))
      (fun _ h => low_same s p (h.trans_eq ht)) (hi.trans_eq ht.symm)⟩
  | @step r _ ih =>
    have val (j : Nat) (hj : j < loc x y x) :
        V (frozen X (M X x y d) 1).values (r+1) j = V (expandY X 1).values (r+1) j := by
      rw [step (hj.trans_eq ht.symm),step (hj.trans_eq (ht.symm.trans len)),(ih hj).2]
      cases par : P (expandY X 1).values r j with
      | none => rfl
      | some k => simp only [(ih hj).1,(ih ((left _ _ par).trans hj)).1]
    exact ⟨val i hi,next_equal len (fun _ h => val _ (h.trans_eq ht))
      (fun _ h _ => (ih (h.trans_eq ht)).2) (hi.trans_eq ht.symm)⟩

theorem subgraph (s : Site X x y d) (p : P X.values 0 x = some b) :
    Subgraph (frozen X (M X x y d) 1) (expandY X 1) := by
  refine ⟨frozen_length ..,?_⟩
  intro r i j par
  have hi := valid par
  rcases lt_or_ge r 2 with lo|ge
  · exact (verified s p).low_ancestor (m:=0) s.site s.allowed lo hi par
  exact .single ((high_same s p r ge (hi.trans_eq (trial_len s _))).2.symm.trans par)

theorem accepted (s : Site X x y d) (p : P X.values 0 x = some b) : Accepted X 1 (M X x y d) :=
  .inr ⟨by decide,s.allowed,2,y,s.site,verified s p,.inl (subgraph s p)⟩

end ZeroY.IBMS.LocalFreeze
