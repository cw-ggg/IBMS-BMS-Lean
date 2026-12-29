import ZeroYNormalization.Rank
import ZeroY.Forest.Stack
import ZeroY.Expansion.Conjugacy

/-! 原版 direct-i-mode 的候选与试展开。坐标顺序为行、列。 -/
namespace ZeroY.IBMS
set_option autoImplicit false

def Subgraph (s t : Expr) : Prop :=
  s.values.length = t.values.length ∧ ∀ r j p : Nat,
    mountainParent s.values r j = some p → Forest.Ancestor (mountainParent t.values r) j p

theorem Subgraph.refl (s : Expr) : Subgraph s s :=
  ⟨rfl, fun _ _ _ hp => Relation.TransGen.single hp⟩

theorem Subgraph.ancestor {s t : Expr} (st : Subgraph s t) {r j p : Nat}
    (hp : Forest.Ancestor (mountainParent s.values r) j p) :
    Forest.Ancestor (mountainParent t.values r) j p := by
  induction hp with
  | single e => exact st.2 r _ _ e
  | tail _ e ih => exact Relation.TransGen.trans ih (st.2 r _ _ e)

theorem Subgraph.trans {s t u : Expr} (st : Subgraph s t) (tu : Subgraph t u) :
    Subgraph s u := ⟨st.1.trans tu.1, fun r j p hp => tu.ancestor (st.2 r j p hp)⟩

theorem subgraph_iff_encode (s t : Expr) : Subgraph s t ↔
    (encode s).raw.length = (encode t).raw.length ∧ ∀ r j p : Nat,
      YesMetaZFC.BMS.parent r (encode s).raw j = some p →
      YesMetaZFC.BMS.isAncestor (encode t).raw r p j = true := by
  have hl (r : Nat) : Forest.Leftward (mountainParent t.values r) := fun hp => layerParent_some_lt hp
  simp only [Subgraph, encode_length, YesMetaZFC.BMS.isAncestor, bms_parent_encode_mountain,
    Forest.ancestorChain_contains_iff (hl _)]

def Candidate (s : Expr) (r j : Nat) : Prop :=
  ∃ h y, expansionSite s.values = some (h,y) ∧ 0 < r ∧ r < h ∧
    y < j ∧ j < s.values.length - 1 ∧ mountainParent s.values r j = some y ∧
    ¬ Forest.Ancestor (mountainParent s.values (r-1)) (s.values.length-1) j

abbrev Freeze := Finset (Nat × Nat)

/-- 块首以旧末列作来源。相位非零时，冻结的边保留原父，其余用上游平移。 -/
def frozenParent (s : Expr) (F : Freeze) (y r : Nat) : ParentMap := fun j =>
  let x := s.values.length - 1
  let c := y + (j - y) % (x - y)
  let origin := if c = y then x else c
  if x ≤ j ∧ (r, origin) ∈ F then mountainParent s.values r origin
  else copiedMountainParent (mountainParent s.values r) y x j

/-- 第 r 行的构造值，用于核对来源。仅访问 r ≤ h。 -/
def frozenRow (s : Expr) (F : Freeze) (h y m r : Nat) : Sequence :=
  ((List.range h).drop r).foldr (fun i u => sumRow (frozenParent s F y i) u)
    (copyMountainRow (mountainLayer s.values h).values y (s.values.length - 1) m)

theorem frozenRow_length {s : Expr} {h y : Nat} (hs : expansionSite s.values = some (h,y))
    (F : Freeze) (m r : Nat) : (frozenRow s F h y m r).length =
    s.values.length - 1 + m * (s.values.length - 1 - y) := by
  unfold frozenRow
  rw [sumRow_foldr_length]
  exact copyMountainRow_length (by simp [mountainLayer, layerAfter_length]) (expansionSite_root_lt hs).le m

theorem frozenRow_legal {s : Expr} {h y : Nat} (hs : expansionSite s.values = some (h,y))
    (F : Freeze) (m r : Nat) : Legal (frozenRow s F h y m r) := by
  have hx : 0 < s.values.length - 1 := Nat.zero_lt_of_lt (expansionSite_root_lt hs)
  unfold frozenRow
  induction (List.range h).drop r with
  | nil => exact copyMountainRow_legal (mountainLayer_legal s.legal h) y _ m hx
  | cons i _ ih =>
    apply sumRow_legal _ _ _ ih
    simp only [frozenParent, Nat.not_le_of_lt hx, false_and, ↓reduceIte]
    exact copiedMountainParent_zero _ _ _ hx (mountainParent_zero _ _)

def frozenRaw (s : Expr) (F : Freeze) (m : Nat) : Sequence :=
  if m = 0 then (expandY s 0).values else
    match expansionSite s.values with
    | none => (expandY s m).values
    | some (h,y) => frozenRow s F h y m 0

def frozen (s : Expr) (F : Freeze) (m : Nat) : Expr :=
  ⟨frozenRaw s F m, by
    unfold frozenRaw
    split
    · exact (expandY s 0).legal
    · split
      · exact (expandY s m).legal
      · exact frozenRow_legal (by assumption) F m 0⟩

theorem frozenParent_empty (s : Expr) (y r : Nat) : frozenParent s ∅ y r =
    copiedMountainParent (mountainParent s.values r) y (s.values.length - 1) := by
  funext j
  simp [frozenParent]

theorem frozen_values {s : Expr} {h y m : Nat} (hs : expansionSite s.values = some (h,y))
    (hm : 0 < m) (F : Freeze) : (frozen s F m).values = frozenRow s F h y m 0 := by
  simp [frozen, frozenRaw, hm.ne', hs]

theorem frozen_empty (s : Expr) (m : Nat) : frozen s ∅ m = expandY s m := by
  by_cases hm : m = 0
  · subst m; rfl
  cases hs : expansionSite s.values with
  | none => simp only [frozen, frozenRaw, if_neg hm, hs]
  | some pair =>
    rcases pair with ⟨h,y⟩
    apply Expr.ext
    rw [frozen_values hs (Nat.pos_of_ne_zero hm)]
    simp [frozenRow, frozenParent_empty, expandYRaw, hs]

theorem frozen_length (s : Expr) (F : Freeze) (m : Nat) :
    (frozen s F m).values.length = (expandY s m).values.length := by
  by_cases hm : m = 0
  · subst m; rfl
  cases hs : expansionSite s.values with
  | none => simp only [frozen, frozenRaw, if_neg hm, hs]
  | some pair =>
    rcases pair with ⟨h,y⟩
    rw [← frozen_empty s m, frozen_values hs (Nat.pos_of_ne_zero hm),
      frozen_values hs (Nat.pos_of_ne_zero hm), frozenRow_length hs, frozenRow_length hs]

end ZeroY.IBMS
