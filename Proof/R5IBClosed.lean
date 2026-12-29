import R5IBFreeze

/-! 第 1、2 行同父的类。先把数值上界换成完全由父图检查的条件。 -/
namespace ZeroY.IBMS.Closed
open Gap LocalFreeze ZeroY.BMS YesMetaZFC.BMS
set_option autoImplicit false

structure C (X : Expr) : Prop where
  bound : ∀ i, i < X.values.length → V X.values 2 i ≤ 2
  same : ∀ {i j}, P X.values 2 i = some j → P X.values 1 i = some j

variable {X Y : Expr} {i j h x y d b : Nat}

def Graph (X : Expr) : Prop :=
  ∀ ⦃i j⦄, P X.values 2 i = some j →
    P X.values 1 i = some j ∧ P X.values 2 j = none ∧ P X.values 3 i = none

theorem C.edge (c : C X) (p : P X.values 2 i = some j) :
    V X.values 2 i = 2 ∧ V X.values 2 j = 1 := by
  have hi := valid p
  have := pos X 2 ((left _ _ p).trans hi)
  have := c.bound i hi
  have lt : V X.values 2 j < V X.values 2 i := layerParent_some_value_lt p
  omega

theorem C.top (c : C X) (i : Nat) : P X.values 3 i = none := by
  cases e : P X.values 2 i with
  | none => exact no_higher (s:=X) (by decide : 2 ≤ 3) e
  | some j =>
    apply (none_iff X.legal (valid e)).mpr
    rw [step (r:=2) (valid e),e]
    change V X.values 2 i - V X.values 2 j = 1
    rw [(c.edge e).1,(c.edge e).2]

theorem C.graph (c : C X) : Graph X := by
  intro i j p
  exact ⟨c.same p,(none_iff X.legal ((left _ _ p).trans (valid p))).mpr (c.edge p).2,c.top i⟩

theorem Graph.closed (g : Graph X) : C X := by
  refine ⟨?_,fun p => (g p).1⟩
  intro i hi
  cases p : P X.values 2 i with
  | none => exact ((none_iff X.legal hi).mp p).le.trans (by decide)
  | some j =>
    obtain ⟨_,a,t⟩ := g p
    have low := (none_iff X.legal ((left _ _ p).trans hi)).mp a
    have diff := (none_iff X.legal hi).mp t
    rw [step (r:=2) hi,p] at diff
    change V X.values 2 i - V X.values 2 j = 1 at diff
    omega

theorem C.height (c : C X) (s : expansionSite X.values = some (h,y)) : h ≤ 2 := by
  by_contra! hi
  have p := expansionSite_parent s
  rw [no_higher (s:=X) hi (c.top _)] at p
  contradiction

theorem C.take (c : C X) (n : Nat) : C (X.take n) := by
  have pre (r i : Nat) (hi : i < (X.take n).values.length) :
      P (X.take n).values r i = P X.values r i := by
    unfold P
    rw [← bms_parent_encode_mountain,encode_take,matrixPrefix,bms_parent_trimZeroRows,
      bms_parent_take (by rw [List.length_take,encode_length]; simpa only [Expr.take,List.length_take] using hi),
      bms_parent_encode_mountain]
  apply Graph.closed
  intro i j p
  have hi := valid p
  have hj := (left _ _ p).trans hi
  rw [pre 2 i hi] at p
  rw [pre 1 i hi,pre 2 j hj,pre 3 i hi]
  exact c.graph p

/-- 普通复制只需去尾部分的父图条件。活动行 2 另需坏根为低点。 -/
theorem expand_of_prefix {r : Nat} (s : expansionSite X.values = some (r,y)) (bound : r ≤ 2)
    (rootLow : r = 2 → P X.values 2 y = none)
    (pre : ∀ ⦃i j⦄, i < X.values.length - 1 → P X.values 2 i = some j →
      P X.values 1 i = some j ∧ P X.values 2 j = none ∧ P X.values 3 i = none)
    (n : Nat) : C (expandY X n) := by
  obtain ⟨u,row,root,last⟩ := site_context s
  have le := row.trans_le bound
  have high {i k t : Nat} (hk : k ≤ n) (hi : i < u.lastIndex) (ht : 2 ≤ t) :
      P (expandY X n).values t (copyColumn u k i) =
        (P X.values t i).map (copyColumn u k) := by
    unfold P
    rw [← bms_parent_encode_mountain,encode_expandY,parent_copyColumn_high u hk hi (le.trans ht),
      bms_parent_encode_mountain]
  apply Graph.closed
  intro a z e
  have ha := valid e
  rw [expandY_length] at ha
  obtain ⟨k,i,hk,hi,rfl⟩ := index_repr u ha
  rw [high hk hi le_rfl] at e
  obtain ⟨j,p,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨one,low,top⟩ := pre (by omega) p
  refine ⟨?_,?_,?_⟩
  · have cp : P (expandY X n).values 1 (copyColumn u k i) =
        (P X.values 1 i).map (copyColumn u k) := by
      unfold P
      rw [← bms_parent_encode_mountain,encode_expandY,← bms_parent_encode_mountain]
      by_cases small : u.maximalRow ≤ 1
      · exact parent_copyColumn_high u hk hi small
      have ne : i ≠ u.parentColumn := by
        intro eq
        have rr : r = 2 := by omega
        have l := rootLow rr
        rw [eq,root,l] at p
        contradiction
      exact parent_copyColumn_nonroot u hk hi ne 1
    rw [cp,one]; rfl
  · rw [high hk ((left _ _ p).trans hi) le_rfl,low]; rfl
  · rw [high hk hi (by decide : 2 ≤ 3),top]; rfl


theorem C.expand (c : C X) (n : Nat) : C (expandY X n) := by
  cases s : expansionSite X.values with
  | none => rw [expandY_eq_take_of_no_site _ _ s]; exact c.take _
  | some pair =>
    obtain ⟨r,y⟩ := pair
    apply expand_of_prefix s (c.height s) _ (fun _ _ _ p => c.graph p)
    rintro rfl
    exact (c.graph (expansionSite_parent s)).2.1

/-- 逐列判据只看第 2 行值和第 1 行直接父。 -/
def Column (X : Expr) (i : Nat) : Prop :=
  V X.values 2 i = 1 ∨
    V X.values 2 i = 2 ∧ ∃ j, P X.values 1 i = some j ∧ V X.values 2 j = 1

theorem C.column (c : C X) (hi : i < X.values.length) : Column X i := by
  cases p : P X.values 2 i with
  | none => exact .inl ((none_iff X.legal hi).mp p)
  | some j => exact .inr ⟨(c.edge p).1,j,c.same p,(c.edge p).2⟩

theorem of_columns (a : ∀ i, i < X.values.length → Column X i) : C X := by
  constructor
  · intro i hi
    rcases a i hi with h|⟨h,_⟩ <;> omega
  intro i j p
  rcases a i (valid p) with h|⟨h,q,e,l⟩
  · rw [(none_iff X.legal (valid p)).mpr h] at p
    contradiction
  have t : P X.values 2 i = some q := keep e (by rw [l,h]; decide)
  exact Option.some.inj (t.symm.trans p) ▸ e

/-- 来源串连同新添的末列也保持同父条件。 -/
theorem C.source (c : C X) (s : Site X x y d) (p : P X.values 0 x = some b) : C (D s b) := by
  apply of_columns
  intro i hi
  rw [dlen] at hi
  rcases lt_or_ge i x with old|new
  · have ix : i < X.values.length := by rw [s.len]; omega
    unfold Column
    rw [(dpre s b old 2).1,(dpre s b old 1).2]
    rcases c.column ix with low|⟨high,j,par,low⟩
    · exact .inl low
    exact .inr ⟨high,j,par,((dpre s b ((left _ _ par).trans old) 2).1.trans low)⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : x-y ≤ i)
  unfold loc at hi
  have yt : y ≤ t := by have := s.lt; omega
  have tx : t ≤ x := by omega
  change Column _ (loc x y t)
  unfold Column
  rw [dtop s p yt tx]
  rcases yt.eq_or_lt with rfl|lt
  · exact .inl s.top.2
  rw [(drow s p lt tx).1]
  rcases c.column (show t < X.values.length by rw [s.len]; omega) with low|⟨high,j,par,low⟩
  · exact .inl low
  rw [par,Option.map_some]
  refine .inr ⟨high,_,rfl,?_⟩
  have jx := (left _ _ par).trans_le tx
  unfold move
  split
  · exact (dpre s b jx 2).1.trans low
  next no => exact (dtop s p (by omega) jx.le).trans low

theorem C.site (c : C X) (s : expansionSite X.values = some (2,y)) :
    Site X (X.values.length - 1) y (V X.values 1 y) := by
  have two := expansionSite_parent s
  have one := c.same two
  refine ⟨rfl,one,two,rfl,?_⟩
  have eq := (c.edge two).1
  rw [step (r:=1) (valid one),one] at eq
  change V X.values 1 (X.values.length - 1) - V X.values 1 y = 2 at eq
  omega

/-- 所有参数、所有合法串上第三档的实际封闭性。 -/
theorem C.direct (c : C X) (n : Nat) : C (I X n) := by
  by_cases low : ∀ h y, expansionSite X.values = some (h,y) → h ≤ 1
  · rw [I_eq_of_site_le_one low]; exact c.expand n
  push Not at low
  obtain ⟨r,y,s,hr⟩ := low
  have h := c.height s
  have eq : r = 2 := by omega
  rw [eq] at s
  have t := c.site s
  obtain ⟨_,p,_⟩ := t.parent t.lt le_rfl
  cases n with
  | zero => rw [I_zero]; exact c.expand 0
  | succ n => rw [LocalFreeze.identity t p]; exact (c.source t p).expand n

theorem C.descendant (c : C X) (path : Relation.ReflTransGen IStep Y X) : C Y := by
  induction path with
  | refl => exact c
  | tail _ step ih =>
    obtain ⟨⟨k,rfl⟩,_⟩ := step
    exact ih (c.direct k)

/-- 差至多超过底行父差 2。取等时孩子高、父低且三行父相同。 -/
theorem C.child (c : C X) (p : P X.values 0 i = some j) :
    V X.values 1 i ≤ V X.values 1 j + 1 ∨
    V X.values 1 i = V X.values 1 j + 2 ∧ V X.values 2 i = 2 ∧ V X.values 2 j = 1 ∧
      P X.values 1 i = some j ∧ P X.values 2 i = some j := by
  by_cases h : V X.values 1 i ≤ V X.values 1 j + 1
  · exact .inl h
  have one : P X.values 1 i = some j := keep p (by change V X.values 1 j < V X.values 1 i; omega)
  have val := step (r:=1) (valid p)
  rw [one] at val
  change V X.values 2 i = V X.values 1 i - V X.values 1 j at val
  have := c.bound i (valid p)
  have high : V X.values 2 i = 2 := by omega
  rcases c.column (valid p) with low|⟨_,k,par,low⟩
  · omega
  have eq := Option.some.inj (par.symm.trans one)
  subst k
  exact .inr ⟨by omega,high,low,one,keep one (by rw [high,low]; decide)⟩

end ZeroY.IBMS.Closed
