import R5IBBranch
import R5IBTreeRows

/-! §16 的同底串提升。把底行各列加上自身深度再加二。 -/
namespace ZeroY.IBMS.Branch
open Tree Gap Forest
set_option autoImplicit false
variable {s A X : Expr} {i j r k : Nat}

def L (A : Expr) : Sequence := (List.range A.values.length).map fun j =>
  V A.values 0 j + parentDepth (P A.values 0) j + 2

def liftAt (s : Expr) (hs : Base s) (A : Expr) : Expr := by
  refine ⟨s.values ++ L A,?_,?_⟩
  · intro n hn
    rcases List.mem_append.mp hn with h|h
    · exact s.legal.1 n h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    omega
  · have ne := List.length_pos_iff.mp hs.1
    exact .inr ((List.head?_append_of_ne_nil _ ne).trans (s.legal.2.resolve_left ne))

theorem lift_length (hx : Put s (L A) X) : X.values.length = s.values.length + A.values.length := by
  unfold Put at hx; simp [hx,L]

theorem lift_val (hx : Put s (L A) X) (hj : j < A.values.length) :
    V X.values 0 (s.values.length+j) = V A.values 0 j + parentDepth (P A.values 0) j + 2 := by
  rw [base,show X.values = _ from hx,List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,L,List.getElem?_map,List.getElem?_range hj]; rfl

def moved (n r : Nat) : Option Nat → Option Nat
  | none => if r ≤ 1 then some 0 else none
  | some k => some (n+k)

private theorem under_parent (par : P A.values 0 j = some k) (lo : k < i) (hi : i < j) :
    V A.values 0 j ≤ V A.values 0 i ∧ parentDepth (P A.values 0) j ≤ parentDepth (P A.values 0) i := by
  have h := parentDepth_some (parent:=P A.values 0) (left _ _) par
  have lt : Leftward linearParent := fun h => linearParent_leftward h
  rw [P,mountainParent,layerParent_eq_nearestSmaller] at par
  have anc := linearParent_ancestor_of_lt hi
  have step : Ancestor (P A.values 0) i k := by
    rw [P,mountainParent,layerParent_eq_nearestSmaller]
    exact nearestSmaller_ancestor_of_between lt par anc lo
  have := ancestor_depth_lt (parent:=P A.values 0) (left _ _) step
  exact ⟨not_lt.mp (fun bad => not_le.mpr lo (((nearestSmaller_some_iff lt).mp par).2.2 _ anc bad)),by omega⟩

private theorem lift_zero (hs : Base s) (hx : Put s (L A) X) (r : Nat) : V X.values r 0 = 1 :=
  StrictPath.V_zero X r (by rw [lift_length hx]; exact hs.1.trans_le (Nat.le_add_right ..))

private theorem val_pos (A : Expr) (r : Nat) (hj : j < A.values.length) : 0 < V A.values r j := by
  rw [V,List.getElem?_eq_getElem (by simpa [mountainLayer,layerAfter_length] using hj),Option.getD_some]
  exact (mountainLayer_legal A.legal r).1 _ (List.getElem_mem _)

theorem lift_bottom (hs : Base s) (hx : Put s (L A) X) (hj : j < A.values.length) :
    P X.values 0 (s.values.length+j) = moved s.values.length 0 (P A.values 0 j) := by
  cases par : P A.values 0 j with
  | none =>
    have val : V X.values 0 (s.values.length+j) = 3 := by
      rw [lift_val hx hj,(none_iff A.legal hj).mp par,parentDepth_none par]
    have len := hs.1
    change P X.values 0 _ = some 0
    apply initial (by omega) ((lift_zero hs hx 0).trans_lt ((by decide : 1 < 3).trans_eq val.symm))
    intro i hi ij
    change V X.values 0 _ ≤ V X.values 0 _
    rw [val]
    rcases lt_or_ge i s.values.length with lt|ge
    · rw [base,show X.values = _ from hx,List.getElem?_append_left lt]; exact hs.2 i hi lt
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ge
    have hd : d < A.values.length := by omega
    rw [lift_val hx hd]; have := val_pos A 0 hd; omega
  | some k =>
    have lt := left _ _ par
    have lt' : V A.values 0 k < V A.values 0 j := layerParent_some_value_lt par
    have dep := parentDepth_some (parent:=P A.values 0) (left _ _) par
    change P X.values 0 _ = some (s.values.length+k)
    apply initial (by omega)
    · change V X.values 0 _ < V X.values 0 _
      rw [lift_val hx hj,lift_val hx (lt.trans hj)]; omega
    intro i hi ij
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : s.values.length ≤ i)
    change V X.values 0 _ ≤ V X.values 0 _
    rw [lift_val hx hj,lift_val hx (by omega : d < A.values.length)]
    obtain ⟨_,_⟩ := under_parent par (by omega : k < d) (by omega)
    omega

private theorem inside (hs : Base s) (hj : j < A.values.length)
    (map : ∀ {i}, i < A.values.length →
      P X.values r (s.values.length+i) = moved s.values.length r (P A.values r i)) :
    Ancestor (P X.values r) (s.values.length+j) (s.values.length+k) ↔ Ancestor (P A.values r) j k := by
  apply segment_anc (left _ _) (left _ _) hj
  intro i hi d
  rw [map hi]
  cases P A.values r i with
  | some t => simp [moved]
  | none =>
    have := hs.1
    by_cases h : r ≤ 1 <;> simp [moved,h]
    omega

private theorem outer (hj : j < A.values.length)
    (map : ∀ {i}, i < A.values.length →
      P X.values r (s.values.length+i) = moved s.values.length r (P A.values r i)) (low : r ≤ 1) :
    Ancestor (P X.values r) (s.values.length+j) 0 ∧
    ∀ t, t < s.values.length → Ancestor (P X.values r) (s.values.length+j) t → t = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have eq := map hj
    cases par : P A.values r j with
    | none =>
      rw [par,moved,if_pos low] at eq
      exact ⟨.single eq,fun _ _ h => root_only eq h⟩
    | some k =>
      rw [par,moved] at eq
      have lt := left _ _ par
      obtain ⟨anc,rest⟩ := ih k lt (lt.trans hj)
      refine ⟨.head eq anc,?_⟩
      intro t ht h
      rcases YesMetaZFC.BMS.transGen_head h with first|⟨u,first,last⟩
      · have := Option.some.inj (first.symm.trans eq); omega
      · have := Option.some.inj (first.symm.trans eq); subst u; exact rest t ht last

private theorem lift_parent_next (hs : Base s) (hx : Put s (L A) X) (hj : j < A.values.length)
    (map : ∀ {i}, i < A.values.length →
      P X.values r (s.values.length+i) = moved s.values.length r (P A.values r i))
    (val : ∀ {i}, i < A.values.length →
      V X.values (r+1) (s.values.length+i) = V A.values (r+1) i + (if r = 0 then 1 else 0)) :
    P X.values (r+1) (s.values.length+j) = moved s.values.length (r+1) (P A.values (r+1) j) := by
  have len := lift_length hx
  cases par : P A.values (r+1) j with
  | none =>
    have vj := (val hj).trans (congrArg (· + _) ((none_iff A.legal hj).mp par))
    by_cases z : r = 0
    · subst r
      have v : V X.values (0+1) (s.values.length+j) = 2 := vj
      obtain ⟨anc,only⟩ := outer (s:=s) (X:=X) hj map (by decide)
      apply next_iff.mpr
      refine ⟨anc,by rw [v,lift_zero hs hx]; omega,?_⟩
      intro t ht lt
      rcases lt_or_ge t s.values.length with small|big
      · exact (only t small ht).le
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le big
      have := ancestor_lt (left _ _) ht
      have hi : i < A.values.length := by omega
      rw [v,val hi,if_pos rfl] at lt
      have := val_pos A (0+1) hi
      omega
    rw [moved,if_neg (by omega)]
    apply (none_iff X.legal (by omega)).mpr
    simpa only [if_neg z,Nat.add_zero] using vj
  | some k =>
    obtain ⟨anc,lt,skip⟩ := next_iff.mp par
    have hk := (left _ _ par).trans hj
    apply next_iff.mpr
    refine ⟨(inside (X:=X) hs hj map).mpr anc,?_,?_⟩
    · rw [val hk,val hj]; omega
    intro t ht less
    by_contra! large
    have := ancestor_lt (left _ _) ht
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : s.values.length ≤ t)
    rw [val (by omega : i < A.values.length),val hj] at less
    have := skip i ((inside (X:=X) hs hj map).mp ht) (by omega)
    omega

theorem lift_rows (hs : Base s) (hx : Put s (L A) X) (r : Nat) (hj : j < A.values.length) :
    V X.values (r+1) (s.values.length+j) = V A.values (r+1) j + (if r = 0 then 1 else 0) ∧
    P X.values (r+1) (s.values.length+j) = moved s.values.length (r+1) (P A.values (r+1) j) := by
  have len := lift_length hx
  induction r generalizing j with
  | zero =>
    have value {i} (hi : i < A.values.length) :
        V X.values (0+1) (s.values.length+i) = V A.values (0+1) i + 1 := by
      rw [step (by omega),step hi,lift_bottom hs hx hi]
      cases par : P A.values 0 i with
      | none =>
        simp only [moved,Nat.zero_le,↓reduceIte,lift_val hx hi,lift_zero hs hx,
          (none_iff A.legal hi).mp par,parentDepth_none par]
      | some k =>
        have hk := (left _ _ par).trans hi
        have lt : V A.values 0 k < V A.values 0 i := layerParent_some_value_lt par
        simp only [moved,lift_val hx hi,lift_val hx hk,
          parentDepth_some (parent:=P A.values 0) (left _ _) par]
        rw [Nat.add_sub_add_right,← Nat.add_assoc,Nat.add_right_comm (V A.values 0 i),Nat.add_sub_add_right]
        omega
    exact ⟨value hj,lift_parent_next hs hx hj (lift_bottom hs hx) value⟩
  | succ r ih =>
    have value {i} (hi : i < A.values.length) :
        V X.values (r+1+1) (s.values.length+i) = V A.values (r+1+1) i := by
      rw [step (by omega),step hi,(ih hi).2]
      cases par : P A.values (r+1) i with
      | none =>
        by_cases z : r = 0
        · subst r
          have one := (none_iff A.legal hi).mp par
          simp only [moved,le_rfl,↓reduceIte,(ih hi).1,lift_zero hs hx,one]
        · rw [moved,if_neg (by omega)]
      | some k =>
        have hk := (left _ _ par).trans hi
        simp only [moved,(ih hi).1,(ih hk).1,Nat.add_sub_add_right]
    exact ⟨value hj,lift_parent_next hs hx hj (fun hi => (ih hi).2) value⟩

theorem lift_parent (hs : Base s) (hx : Put s (L A) X) (r : Nat) (hj : j < A.values.length) :
    P X.values r (s.values.length+j) = moved s.values.length r (P A.values r j) := by
  cases r with
  | zero => exact lift_bottom hs hx hj
  | succ r => exact (lift_rows hs hx r hj).2

theorem lift_ancestor (hs : Base s) (hx : Put s (L A) X) (r : Nat) (hj : j < A.values.length) :
    Ancestor (P X.values r) (s.values.length+j) (s.values.length+k) ↔ Ancestor (P A.values r) j k :=
  inside hs hj (lift_parent hs hx r)

theorem lift_outer (hs : Base s) (hx : Put s (L A) X) (low : r ≤ 1) (hj : j < A.values.length) :
    Ancestor (P X.values r) (s.values.length+j) 0 := (outer hj (lift_parent hs hx r) low).1

/-- 底串上的恒等映射和森林上的原映射。 -/
def extend (n : Nat) (e : Nat → Nat) (j : Nat) : Nat := if j < n then j else n + e (j-n)

variable {e : Nat → Nat} {D Y : Expr}

theorem extend_add (n i : Nat) (e : Nat → Nat) : extend n e (n+i) = n + e i := by
  rw [extend,if_neg (by omega),Nat.add_sub_cancel_left]

theorem Columns.extend {n m : Nat} (h : Columns n m e) (l : Nat) :
    Columns (l+n) (l+m) (Branch.extend l e) := by
  constructor
  · intro i hi
    unfold Branch.extend
    split
    · omega
    · have := h.bound (by omega : i-l < n); omega
  intro i j ij hj
  unfold Branch.extend
  split <;> split
  · exact ij
  · omega
  · omega
  · have := h.mono (by omega : i-l < j-l) (by omega : j-l < n); omega

theorem Embeds.lift (h : Embeds A D e) (hs : Base s) (hx : Put s (L A) X) (hy : Put s (L D) Y) :
    Embeds X Y (extend s.values.length e) := by
  refine ⟨by rw [lift_length hx,lift_length hy]; exact h.toColumns.extend _,?_⟩
  intro r i j par
  rcases lt_or_ge i s.values.length with lt|ge
  · have lj := (layerParent_some_lt par).trans lt
    rw [extend,if_pos lt,extend,if_pos lj]
    apply Relation.TransGen.single
    have px : s.values <+: X.values := ⟨_,Eq.symm hx⟩
    have py : s.values <+: Y.values := ⟨_,Eq.symm hy⟩
    exact (pref_row py r lt).2.trans ((pref_row px r lt).2.symm.trans par)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ge
  have hk : k < A.values.length := by
    have hlen := layerParent_some_column_valid par
    rw [mountainLayer,layerAfter_length,lift_length hx] at hlen
    omega
  rw [extend_add]
  change P X.values r (s.values.length+k) = some j at par
  rw [lift_parent hs hx r hk] at par
  cases old : P A.values r k with
  | none =>
    rw [old,moved] at par
    split at par
    next low =>
      obtain rfl := Option.some.inj par
      rw [extend,if_pos hs.1]
      exact lift_outer hs hy low (h.bound hk)
    next => contradiction
  | some p =>
    rw [old,moved] at par
    obtain rfl := Option.some.inj par
    rw [extend_add]
    exact (lift_ancestor hs hy r (h.bound hk)).mpr (h.edge old)

theorem lifted_ranks (h : Embeds A D e) (hs : Base s) :
    rank (liftAt s hs A) ≤ Normalization.rank (liftAt s hs A) ∧
      Normalization.rank (liftAt s hs A) ≤ Normalization.rank (liftAt s hs D) :=
  ranks (h.lift hs rfl rfl)

end ZeroY.IBMS.Branch
