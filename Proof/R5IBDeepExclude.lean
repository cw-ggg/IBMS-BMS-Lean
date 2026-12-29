import R5IBDeepBase

/-! 通过来源的两个低行是真父。用首块的底行兄弟次序排除高冻结。 -/
namespace ZeroY.IBMS.Deep
open Gap Forest LocalFreeze
set_option autoImplicit false
variable {X Y : Expr} {x y d i j k b r : Nat} {F : Freeze}

theorem copied_val (s : Site X x y d b) (lo : y ≤ i) (hi : i < x) (k m : Nat) (km : k ≤ m) :
    (copyMountainRow (mountainLayer X.values 2).values y x m)[i+k*(x-y)]?.getD 0 = V X.values 2 i := by
  have a := copyMountainRow_getD_copy
    (show x ≤ (mountainLayer X.values 2).values.length by rw [mountainLayer,layerAfter_length,s.len]; omega)
    s.lt km (localColumn:=i-y) (by omega)
  rw [Nat.add_sub_of_le lo,show y+k*(x-y)+(i-y) = i+k*(x-y) by omega] at a
  exact a

/-- 仅检查候选、来源。空方案沿用规则中的直接放行。 -/
structure Checked (X : Expr) (y : Nat) (F : Freeze) : Prop where
  allowed : ∀ {e}, e ∈ F → Candidate X e.1 e.2
  sourceOK : F = ∅ ∨ VerifySource X F 2 y

theorem checked_of_accepted (s : Site X x y d b) {n : Nat} (a : Accepted X n F) : Checked X y F := by
  refine ⟨fun h => a.allowed h,?_⟩
  rcases a with empty|⟨_,_,_,_,eq,v,_⟩
  · exact .inl empty
  rw [s.site] at eq; cases eq; exact .inr v

theorem Checked.low (a : Checked X y F) (hs : expansionSite X.values = some (2,y))
    {m : Nat} (hr : r < 2) (hj : j < (frozen X F (m+1)).values.length) :
    mountainParent (frozen X F (m+1)).values r j = frozenParent X F y r j := by
  rcases a.sourceOK with rfl|v
  · exact Accepted.low (.inl rfl) hs hr hj
  exact v.low hs hr hj

theorem Checked.no_bottom (a : Checked X y F) (j : Nat) : (0,j) ∉ F :=
  fun h => by obtain ⟨_,_,_,bad,_⟩ := a.allowed h; exact (Nat.lt_irrefl 0) bad

theorem Checked.last (a : Checked X y F) (s : Site X x y d b) : (1,b) ∉ F :=
  fun h => last_not_candidate s.last s.baseParent (a.allowed h)

theorem Checked.frozen_left (a : Checked X y F) (s : Site X x y d b) (hr : r < 2) :
    Leftward (frozenParent X F y r) := by
  intro i k p
  have h : i < (frozen X F (i+1)).values.length := by
    rw [frozen_at_site s.site,frozenRow_length s.site,← s.last]
    have := s.lt
    have := Nat.mul_le_mul_left (i+1) (show 1 ≤ x-y by omega)
    omega
  rw [← a.low s.site hr h] at p
  exact layerParent_some_lt p

theorem checked_rec {m : Nat} (s : Site X x y d b) (hf : Checked X y F)
    (hr : r < 2) (hj : j < x+(m+1)*(x-y)) :
    StrictPath.W X F 2 y (m+1) r j = StrictPath.W X F 2 y (m+1) (r+1) j +
      ((frozenParent X F y r j).map (StrictPath.W X F 2 y (m+1) r)).getD 0 := by
  have eq : frozenRow X F 2 y (m+1) r =
      sumRow (frozenParent X F y r) (frozenRow X F 2 y (m+1) (r+1)) := by
    unfold frozenRow
    rw [List.drop_eq_getElem_cons (by simpa using hr : r < (List.range 2).length),
      List.getElem_range,List.foldr_cons]
  have hh := sumRow_getD (hf.frozen_left s hr)
    (upper := frozenRow X F 2 y (m+1) (r+1)) (column := j) (by rw [frozenRow_length s.site,← s.last]; exact hj)
  rw [← eq] at hh
  unfold StrictPath.W
  cases hp : frozenParent X F y r j <;> simp only [hp, Option.map_none, Option.getD_none,
    Nat.add_zero, Option.map_some, Option.getD_some] at hh ⊢ <;> exact hh

theorem actual_all {m : Nat} (s : Site X x y d b) (a : Checked X y F) (hr : r ≤ 2) (hj : j < x+(m+1)*(x-y)) :
    V (frozen X F (m+1)).values r j = StrictPath.W X F 2 y (m+1) r j := by
  induction r generalizing j with
  | zero => rw [base,frozen_at_site s.site]; rfl
  | succ r ih =>
    have jl : j < (frozen X F (m+1)).values.length := by
      rw [frozen_at_site s.site,frozenRow_length s.site,← s.last]; exact hj
    have recu := checked_rec (m:=m) s a hr hj
    have e := StrictPath.row_rec (frozen X F (m+1)) r jl
    change V _ _ _ = V _ _ _ + ((mountainParent _ _ _).map (V (frozen X F (m+1)).values r)).getD 0 at e
    rw [a.low (m:=m) s.site hr jl,ih (by omega) hj] at e
    cases f : frozenParent X F y r j with
    | none => rw [f] at e recu; exact Nat.add_right_cancel (e.symm.trans recu)
    | some u =>
      have := a.frozen_left s hr f
      rw [f,Option.map_some,ih (by omega) (by omega : u < x+(m+1)*(x-y))] at e
      rw [f,Option.map_some] at recu
      exact Nat.add_right_cancel (e.symm.trans recu)

theorem actual (s : Site X x y d b) (a : Checked X y F) (hr : r ≤ 2) (hj : j < loc x y x) :
    V (frozen X F 1).values r j = StrictPath.W X F 2 y 1 r j :=
  actual_all (m:=0) s a hr (by rw [Nat.one_mul]; exact hj)

theorem trial_len (s : Site X x y d b) (F : Freeze) : (frozen X F 1).values.length = loc x y x := by
  rw [frozen_at_site s.site,frozenRow_length s.site,← s.last,Nat.one_mul]

theorem trial_top (s : Site X x y d b) (a : Checked X y F) (lo : y ≤ i) (hi : i < x) :
    V (frozen X F 1).values 2 (loc x y i) = V X.values 2 i := by
  rw [actual s a le_rfl (by unfold loc; omega),StrictPath.W,frozenRow_top,← s.last]
  simpa only [Nat.one_mul,loc] using copied_val s lo hi 1 1 le_rfl

theorem old_value {m : Nat} (s : Site X x y d b) (a : Checked X y F) (hi : i < x) :
    V (frozen X F (m+1)).values 1 i = V X.values 1 i := by
  have pre := frozen_prefix X F (Nat.zero_le (m+1))
  change (expandY X 0).values <+: _ at pre
  rw [expandY_zero] at pre
  change X.values.take _ <+: _ at pre
  rw [← s.last] at pre
  obtain ⟨u,hu⟩ := pre
  have len : (X.values.take x).length = x := by simp [s.len]
  have val (j : Nat) (h : j < x) : V (frozen X F (m+1)).values 0 j = V X.values 0 j := by
    rw [base,base,← hu,List.getElem?_append_left (len.symm ▸ h),List.getElem?_take_of_lt h]
  have il : i < (frozen X F (m+1)).values.length := by rw [← hu,List.length_append,len]; omega
  rw [step (r:=0) il,step (r:=0) (by rw [s.len]; omega : i < X.values.length)]
  unfold P
  rw [a.low s.site (by decide) il,StrictPath.first_parent s.site _ _ (s.last ▸ hi.le)]
  cases p : mountainParent X.values 0 i with
  | none => rfl
  | some j => simp only [val i hi,val j ((left _ _ p).trans hi)]

theorem trial_anchor (s : Site X x y d b) (a : Checked X y F) :
    V (frozen X F 1).values 1 y = d ∧ V (frozen X F 1).values 1 x = d+3 := by
  have l := s.lt
  refine ⟨(old_value (m:=0) s a l).trans s.root,?_⟩
  have h : x < (frozen X F 1).values.length := by rw [trial_len s]; unfold loc; omega
  have v := trial_top s a le_rfl l
  rw [loc_y l,s.lowRoot] at v
  have par : P (frozen X F 1).values 1 x = some b := by
    unfold P
    rw [a.low (m:=0) s.site (by decide) h,StrictPath.first_parent s.site _ _ s.last.le]; exact s.one
  rw [row_v _ _ h,par]
  simp [v,old_value (m:=0) s a (left _ _ s.baseParent),s.prevDiff]; omega

theorem trial_zero (s : Site X x y d b) (a : Checked X y F) (hi : i < loc x y x) :
    P (frozen X F 1).values 0 i = frozenParent X ∅ y 0 i := by
  unfold P
  rw [a.low (m:=0) s.site (by decide) (hi.trans_eq (trial_len s F).symm)]
  simp only [frozenParent,a.no_bottom,Finset.notMem_empty]

theorem copy_child (s : Site X x y d b) (a : Checked X y F) (hi : i < x)
    (p : P X.values 0 i = some y) : P (frozen X F 1).values 0 (loc x y i) = some x := by
  have lo := left _ _ p
  rw [trial_zero s a (by unfold loc; omega),first s.last.symm lo hi,p]
  simp [LocalFreeze.trans,Nat.add_sub_of_le s.lt.le]

theorem copy_diff (s : Site X x y d b) (a : Checked X y F) (hi : i < x)
    (p : P X.values 1 i = some y) :
    V (frozen X F 1).values 1 (loc x y i) = V X.values 1 i + (if (1,i) ∈ F then 0 else 3) := by
  have lo := left _ _ p
  have bound : loc x y i < (frozen X F 1).values.length := by rw [trial_len s]; unfold loc; omega
  have par : P (frozen X F 1).values 1 (loc x y i) = if (1,i) ∈ F then some y else some x := by
    unfold P
    rw [a.low (m:=0) s.site (by decide) bound,first s.last.symm lo hi,p]
    simp [LocalFreeze.trans,Nat.add_sub_of_le s.lt.le]
  rw [row_v _ _ bound,row_v X 1 (valid p),trial_top s a lo.le hi,par,p]
  split <;> simp only [Nat.reduceAdd,Option.map_some,Option.getD_some,s.root,(trial_anchor s a).1,(trial_anchor s a).2] <;> omega

theorem last_copy (s : Site X x y d b) (a : Checked X y F) :
    P (frozen X F 1).values 0 (loc x y b) = some x ∧
    V (frozen X F 1).values 1 (loc x y b) = d+5 := by
  have hi := left _ _ s.baseParent
  refine ⟨copy_child s a hi s.prevParent,?_⟩
  rw [copy_diff s a hi s.prevOne,if_neg (a.last s),s.prevDiff]

/-- 较早同父孩子若能冻结，其原差就至少为 d+5。 -/
theorem earlier_bound (s : Site X x y d b) (a : Checked X y F) (h : (1,i) ∈ F)
    (p : P X.values 0 i = some y) (hi : i < b) : d+5 ≤ V X.values 1 i := by
  obtain ⟨_,_,eq,_,_,_,_,par,_⟩ := a.allowed h
  rw [s.site] at eq
  cases eq
  have ix := hi.trans (left _ _ s.baseParent)
  obtain ⟨bp,bv⟩ := last_copy s a
  have le := sibling_diff (copy_child s a ix p) bp (Nat.add_lt_add_right hi _)
  rw [bv,copy_diff s a ix par,if_pos h,Nat.add_zero] at le
  exact le

theorem source_reject (s : Site X x y d b) (allowed : ∀ e ∈ F, Candidate X e.1 e.2)
    (h : (1,i) ∈ F) (p : P X.values 0 i = some y) (hi : i < b) (val : V X.values 1 i < d+5) :
    ¬ VerifySource X F 2 y := by
  intro v
  exact not_le.mpr val (earlier_bound s ⟨fun h => allowed _ h,.inr v⟩ h p hi)

theorem no_sibling_freeze (s : Site X x y d b) {n : Nat} (a : Accepted X (n+1) F)
    (p : P X.values 0 i = some y) (hi : i ≤ b) (val : V X.values 1 i < d+5) : (1,i) ∉ F := by
  rcases hi.eq_or_lt with rfl | l
  · exact s.last_not_frozen a
  exact fun h => not_le.mpr val (earlier_bound s (checked_of_accepted s a) h p l)

end ZeroY.IBMS.Deep
