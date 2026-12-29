import R5IBTreeChoice

/-! 可见列及其父链。匹配关系只须在底行上同值并保持真实父。 -/
namespace ZeroY.IBMS.Tree
open Gap Forest YesMetaZFC.BMS
set_option autoImplicit false
variable {X Y : Expr} {f g : ParentMap} {i j k d r : Nat} {R : Nat → Nat → Prop}

def Similar (R : Nat → Nat → Prop) (f g : ParentMap) : Prop :=
  ∀ ⦃i j⦄, R i j → (f i = none ∧ g j = none) ∨ ∃ u v, f i = some u ∧ g j = some v ∧ R u v

theorem Similar.anc (s : Similar R f g) (a : R i j) (h : Ancestor f i k) :
    ∃ d, Ancestor g j d ∧ R k d := by
  induction h with
  | single e =>
    rcases s a with ⟨hn,_⟩|⟨u,v,hu,hv,rel⟩
    · rw [hn] at e; contradiction
    cases hu.symm.trans e
    exact ⟨_,.single hv,rel⟩
  | tail _ e ih =>
    obtain ⟨d,p,t⟩ := ih
    rcases s t with ⟨hn,_⟩|⟨u,v,hu,hv,rel⟩
    · rw [hn] at e; contradiction
    cases hu.symm.trans e
    exact ⟨_,.tail p hv,rel⟩

private def First (f : ParentMap) (v : Nat → Nat) (m i k : Nat) : Prop :=
  Ancestor f i k ∧ v k < m ∧ ∀ u, Ancestor f i u → v u < m → u ≤ k

private theorem first_transfer {v w : Nat → Nat} {m : Nat} (lf : Leftward f) (lg : Leftward g)
    (s : Similar R f g) (val : ∀ ⦃i j⦄, R i j → v i = w j) (a : R i j) (h : First f v m i k) :
    ∃ d, First g w m j d ∧ R k d := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    obtain ⟨anc,lt,skip⟩ := h
    rcases s a with ⟨hn,_⟩|⟨u,t,hu,ht,rel⟩
    · rcases transGen_head anc with e|⟨_,e,_⟩ <;> rw [hn] at e <;> contradiction
    rcases ancestor_eq_or_below_parent hu anc with rfl|path
    · refine ⟨t,⟨.single ht,(val rel).symm.trans_lt lt,?_⟩,rel⟩
      intro d hd _
      rcases ancestor_eq_or_below_parent ht hd with rfl|e
      · exact le_rfl
      · exact (ancestor_lt lg e).le
    · obtain ⟨d,⟨p,l,b⟩,rd⟩ := ih u (lf hu) rel
        ⟨path,lt,fun c hc => skip c (.head hu hc)⟩
      refine ⟨d,⟨.head ht p,l,?_⟩,rd⟩
      intro c hc low
      rcases ancestor_eq_or_below_parent ht hc with rfl|e
      · exact False.elim (not_le.mpr (ancestor_lt lf path) (skip u (.single hu) ((val rel).trans_lt low)))
      · exact b _ e low

structure Sync (X Y : Expr) (R : Nat → Nat → Prop) : Prop where
  valid : ∀ ⦃i j⦄, R i j → i < X.values.length ∧ j < Y.values.length
  value : ∀ ⦃i j⦄, R i j → V X.values 0 i = V Y.values 0 j
  parent : Similar R (P X.values 0) (P Y.values 0)

theorem Sync.rows (s : Sync X Y R) (r : Nat) :
    (∀ ⦃i j⦄, R i j → V X.values r i = V Y.values r j) ∧ Similar R (P X.values r) (P Y.values r) := by
  induction r with
  | zero => exact ⟨s.value,s.parent⟩
  | succ r ih =>
    have val : ∀ ⦃i j⦄, R i j → V X.values (r+1) i = V Y.values (r+1) j := by
      intro i j e
      rw [step (s.valid e).1,step (s.valid e).2]
      rcases ih.2 e with ⟨f,g⟩|⟨u,v,f,g,eq⟩
      · rw [f,g]
      · rw [f,g]; simp only [ih.1 e,ih.1 eq]
    refine ⟨val,?_⟩
    intro i j e
    cases ef : P X.values (r+1) i with
    | none =>
      left
      refine ⟨rfl,(none_iff Y.legal (s.valid e).2).mpr ?_⟩
      rw [← val e]; exact (none_iff X.legal (s.valid e).1).mp ef
    | some k =>
      obtain ⟨d,hd,eq⟩ := first_transfer (left _ _) (left _ _) ih.2 val e
        (m:=V X.values (r+1) i) (k:=k) (next_iff.mp ef)
      rw [val e] at hd
      exact .inr ⟨k,d,rfl,next_iff.mpr hd,eq⟩

theorem Sync.site (s : Sync X Y R) (e : R (X.values.length-1) (Y.values.length-1))
    (hs : expansionSite X.values = some (r,k)) :
    ∃ d, expansionSite Y.values = some (r,d) ∧ R k d := by
  obtain ⟨par,diff⟩ := (site_iff_unitDifference _ _ _).mp hs
  rcases (s.rows r).2 e with ⟨hn,_⟩|⟨u,v,f,g,eq⟩
  · rw [show mountainParent X.values r _ = none from hn] at par; contradiction
  have ek := Option.some.inj (par.symm.trans f)
  subst u
  refine ⟨v,(site_iff_unitDifference _ _ _).mpr ⟨g,?_⟩,eq⟩
  change V Y.values r (Y.values.length-1) - V Y.values r v = 1
  rw [← (s.rows r).1 e,← (s.rows r).1 eq]
  exact diff

/-- 有序树的可见路径。起点处只要求所在列为整体首列，其余父都在后缀中。 -/
inductive Visible (X : Expr) (n : Nat) : Nat → Prop
  | base (pos : 0 < X.values.length) : Visible X n 0
  | child {i j : Nat} (prev : Visible X n i) (inTree : n ≤ j) (par : P X.values 0 j = some i)
      (gap : 2 ≤ V X.values 1 j) (root : i = 0 → V X.values 1 j = 2) : Visible X n j

variable {n : Nat}

theorem Visible.valid (v : Visible X n j) : j < X.values.length := by
  cases v with
  | base pos => exact pos
  | child _ _ par => exact target_lt par

theorem Visible.anc (v : Visible X n j) (a : Ancestor (P X.values r) j k) : Visible X n k := by
  have h : Ancestor (P X.values 0) j k := by
    by_cases z : r = 0
    · subst r; exact a
    exact (ancestor_iff _ _ _ _).mpr (isAncestor_of_lt_row (by omega : 0 < r)
      ((ancestor_iff _ _ _ _).mp a))
  clear a
  induction h with
  | single e =>
    cases v with
    | base => have := left _ _ e; omega
    | child prev _ par => cases par.symm.trans e; exact prev
  | tail _ e ih =>
    cases ih with
    | base => have := left _ _ e; omega
    | child prev _ par => cases par.symm.trans e; exact prev

private theorem Visible.root_below (v : Visible X n j) (hj : 0 < j) :
    ∃ k, 0 < k ∧ V X.values 1 k = 2 ∧ (j = k ∨ Ancestor (P X.values 0) j k) := by
  induction v with
  | base => omega
  | @child i j prev _ par _ root ih =>
    by_cases z : i = 0
    · exact ⟨j,hj,root z,.inl rfl⟩
    obtain ⟨k,hk,e,rfl|h⟩ := ih (by omega)
    · exact ⟨_,hk,e,.inr (.single par)⟩
    · exact ⟨_,hk,e,.inr (.head par h)⟩

theorem Visible.first_zero (v : Visible X n j) (e : P X.values 1 j = some 0) : V X.values 1 j = 2 := by
  have hj := left _ _ e
  obtain ⟨k,hk,eq,rfl|h⟩ := v.root_below hj
  · exact eq
  have maxk := (next_iff.mp e).2.2 k h
  change V X.values 1 k < V X.values 1 j → k ≤ 0 at maxk
  cases v with
  | base => omega
  | child _ _ _ gap => omega

theorem Visible.second_no_zero (v : Visible X n j) : P X.values 2 j ≠ some 0 := by
  intro h
  obtain ⟨anc,lt,skip⟩ := next_iff.mp h
  obtain ⟨z,hz,par⟩ := ancestor_exists_last_edge anc
  have hv : Visible X n z := hz.elim (fun eq => eq.symm ▸ v) v.anc
  have v0 : V X.values 1 0 = 1 := StrictPath.V_zero X 1 (Nat.zero_lt_of_lt hv.valid)
  have vz : V X.values 2 z = 1 := by
    rw [step (r:=1) hv.valid,par]; exact congrArg₂ Nat.sub (hv.first_zero par) v0
  have vl : V X.values 2 z < V X.values 2 j := by
    rw [vz,← show V X.values 2 0 = 1 from StrictPath.V_zero X 2 (Nat.zero_lt_of_lt hv.valid)]
    exact lt
  have := left _ _ par
  rcases hz with rfl|h'
  · exact Nat.lt_irrefl _ vl
  · exact (not_le.mpr this) (skip z h' vl)

theorem Visible.high_no_zero (v : Visible X n j) (hr : 2 ≤ r) : ¬ Ancestor (P X.values r) j 0 := by
  intro anc
  have a : Ancestor (P X.values 2) j 0 := by
    rcases hr.eq_or_lt with rfl|le
    · exact anc
    exact (ancestor_iff _ _ _ _).mpr (isAncestor_of_lt_row le ((ancestor_iff _ _ _ _).mp anc))
  obtain ⟨z,hz,e⟩ := ancestor_exists_last_edge a
  have hv : Visible X n z := hz.elim (fun eq => eq.symm ▸ v) v.anc
  exact hv.second_no_zero e

theorem Visible.site (v : Visible X n (X.values.length-1)) (gap : 2 < V X.values 1 (X.values.length-1)) :
    ∃ h k, expansionSite X.values = some (h,k) ∧ 0 < h ∧ 0 < k ∧ n ≤ k ∧ Visible X n k := by
  have ne : P X.values 1 (X.values.length-1) ≠ none := fun e =>
    (by have := (none_iff X.legal v.valid).mp e; omega)
  obtain ⟨h,k,hs⟩ : ∃ h k, expansionSite X.values = some (h,k) := by
    cases e : expansionSite X.values with
    | some t => exact ⟨_,_,rfl⟩
    | none => exact False.elim (ne (no_higher (s:=X) (Nat.zero_le _) ((site_none _).mp e)))
  have par := expansionSite_parent hs
  have hpos : 0 < h := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z] at hs
    exact ne ((unitDifference_iff _ _ _).mp ((site_iff_unitDifference _ _ _).mp hs)).2
  have pos : 0 < k := by
    by_contra! z
    obtain rfl := Nat.eq_zero_of_le_zero z
    rcases (show 1 ≤ h from hpos).eq_or_lt with rfl|hr
    · have := v.first_zero par; omega
    · exact v.high_no_zero hr (.single par)
  have vk := v.anc (r:=h) (.single par)
  refine ⟨h,k,hs,hpos,pos,?_,vk⟩
  cases vk with
  | base => omega
  | child _ ge => exact ge

inductive Tied (X Y : Expr) (n m : Nat) : Nat → Nat → Prop
  | base (x : 0 < X.values.length) (y : 0 < Y.values.length) : Tied X Y n m 0 0
  | child {i j u v : Nat} (prev : Tied X Y n m i j) (left : n ≤ u) (right : m ≤ v)
      (px : P X.values 0 u = some i) (py : P Y.values 0 v = some j)
      (val : V X.values 0 u = V Y.values 0 v) (gap : V X.values 0 i + 2 ≤ V X.values 0 u)
      (root : i = 0 → V X.values 0 u = 3) : Tied X Y n m u v

variable {m : Nat}

theorem sync_tied (X Y : Expr) (n m : Nat) : Sync X Y (Tied X Y n m) := by
  constructor
  · intro i j h
    cases h with
    | base x y => exact ⟨x,y⟩
    | child _ _ _ px py => exact ⟨target_lt px,target_lt py⟩
  · intro i j h
    cases h with
    | base x y => exact (StrictPath.V_zero X 0 x).trans (StrictPath.V_zero Y 0 y).symm
    | child _ _ _ _ _ val => exact val
  · intro i j h
    cases h with
    | base => exact .inl ⟨mountainParent_zero _ _,mountainParent_zero _ _⟩
    | child prev _ _ px py => exact .inr ⟨_,_,px,py,prev⟩

theorem Tied.visible (t : Tied X Y n m i j) : Visible X n i := by
  induction t with
  | base hx => exact .base hx
  | @child i j u v _ left _ px _ _ gap root ih =>
    have eq : V X.values 1 u = V X.values 0 u - V X.values 0 i := by
      rw [step (r:=0) (target_lt px),px]
    refine .child ih left px (by omega) ?_
    intro h
    rw [eq,root h,h,show V X.values 0 0 = 1 from StrictPath.V_zero X 0
      (Nat.zero_lt_of_lt (target_lt px))]

theorem Tied.flip (t : Tied X Y n m i j) : Tied Y X m n j i := by
  induction t with
  | base x y => exact .base y x
  | @child i j u v prev left right px py val gap root ih =>
    refine .child ih right left py px val.symm ?_ ?_
    · rw [← (sync_tied _ _ _ _).value prev,← val]; exact gap
    · intro z
      cases prev with
      | base => exact val.symm.trans (root rfl)
      | child _ _ _ _ e => have := Gap.left _ _ e; omega

theorem Tied.site (t : Tied X Y n m (X.values.length-1) (Y.values.length-1))
    (gap : 2 < V X.values 1 (X.values.length-1)) :
    ∃ h k d, expansionSite X.values = some (h,k) ∧ expansionSite Y.values = some (h,d) ∧
      0 < h ∧ n ≤ k ∧ m ≤ d ∧ Tied X Y n m k d := by
  obtain ⟨h,k,hs,ph,pk,hk,_⟩ := t.visible.site gap
  obtain ⟨d,hd,e⟩ := (sync_tied _ _ _ _).site t hs
  refine ⟨h,k,d,hs,hd,ph,hk,?_,e⟩
  cases e with
  | base => omega
  | child _ _ ge => exact ge

end ZeroY.IBMS.Tree
