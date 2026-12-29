import R5IBFreezeBlock

/-! 核对显式来源的第 1 行真实父与第 2 行值。 -/
namespace ZeroY.IBMS.LocalFreeze
open Gap Forest
set_option autoImplicit false
variable {X : Expr} {x y d i j k b : Nat}

theorem root_anc (s : Site X x y d) (p : P X.values 0 x = some b) :
    Anc (D s b) x j ↔ Anc X x j := by
  have eq : ∀ i, i < x+1 → P (D s b).values 0 i = P X.values 0 i := by
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact (droot s p).1.trans p.symm
    exact (dpre s b lt 0).2
  exact ⟨ancestor_transfer_prefix (left _ _) (Nat.lt_succ_self x) eq,
    ancestor_transfer_prefix (left _ _) (Nat.lt_succ_self x) (fun i h => (eq i h).symm)⟩

theorem danc (s : Site X x y d) (p : P X.values 0 x = some b) (lo : y ≤ i) (hi : i ≤ x) (yj : y ≤ j) :
    Anc (D s b) (loc x y i) (loc x y j) ↔ Anc X i j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases eq : i = y
    · subst i
      exact iff_of_false (fun h => by have := ancestor_lt (left _ _) h; unfold loc at this; omega)
        (fun h => not_le.mpr (ancestor_lt (left _ _) h) yj)
    obtain ⟨k,h,yk⟩ := s.parent (by omega : y < i) hi
    have lt := left _ _ h
    have hp := dparent s p (by omega) hi h
    constructor
    · intro a
      rcases ancestor_eq_or_below_parent hp a with e|a
      · have : j = k := Nat.add_right_cancel e
        subst j; exact .single h
      exact .head h ((ih k lt yk (by omega)).mp a)
    · intro a
      rcases ancestor_eq_or_below_parent h a with rfl|a
      · exact .single hp
      exact .head hp ((ih k lt yk (by omega)).mpr a)

theorem dreach (s : Site X x y d) (p : P X.values 0 x = some b) (lo : y < i) (hi : i ≤ x) :
    Anc (D s b) (loc x y i) x := by
  simpa only [loc_y s.lt] using (danc s p lo.le hi le_rfl).mpr (s.anc lo hi)

theorem droot_one (s : Site X x y d) (p : P X.values 0 x = some b) : P (D s b).values 1 x = some y := by
  apply (next_iff (r:=0)).mpr
  refine ⟨(root_anc s p).mpr (s.anc s.lt le_rfl),?_,?_⟩
  · rw [(droot s p).2,(dpre s b s.lt 1).1,s.root]; omega
  intro t a lt
  rw [(dpre s b (ancestor_lt (left _ _) a) 1).1,(droot s p).2] at lt
  exact (next_iff.mp s.one).2.2 t ((root_anc s p).mp a) (by rw [s.diff]; exact lt.trans (Nat.lt_succ_self _))

theorem dinner (s : Site X x y d) (p : P X.values 0 x = some b) (lo : y < i) (hi : i ≤ x)
    (par : P X.values 1 i = some j) (yj : y ≤ j) (e : j = y → d+2 ≤ V X.values 1 i) :
    P (D s b).values 1 (loc x y i) = some (loc x y j) := by
  obtain ⟨anc,lt,skip⟩ := next_iff.mp par
  simp only [Nat.reduceAdd] at lt skip
  have jl := left _ _ par
  apply (next_iff (r:=0)).mpr
  refine ⟨(danc s p lo.le hi yj).mpr anc,?_,?_⟩
  · rw [dfirst s p lo hi]
    rcases yj.eq_or_lt with rfl|l
    · rw [loc_y s.lt,(droot s p).2]; have := e rfl; omega
    rw [dfirst s p l (by omega),inc_eq par l]; omega
  intro t a small
  by_contra! big
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by unfold loc at big; omega : x-y ≤ t)
  have kl := ancestor_lt (left _ _) a
  unfold loc at kl big
  have yk : y < k := by omega
  have ak := (danc s p lo.le hi yk.le).mp a
  have ge := not_lt.mp (fun bad => not_le.mpr (show j < k by omega) (skip k ak bad))
  change V (D s b).values 1 (loc x y k) < V (D s b).values 1 (loc x y i) at small
  rw [dfirst s p yk (by omega),dfirst s p lo hi] at small
  by_cases high : High X y d i
  · rw [inc_high high,inc_high (high.inherit ak)] at small; omega
  have z : inc X y d i = 0 := by unfold inc; exact if_neg high
  omega

theorem douter (s : Site X x y d) (p : P X.values 0 x = some b) (lo : y < i) (hi : i ≤ x)
    (par : P X.values 1 i = some j) (jy : j ≤ y) (e : V X.values 1 i ≤ d+1) :
    P (D s b).values 1 (loc x y i) = some j := by
  obtain ⟨anc,lt,skip⟩ := next_iff.mp par
  simp only [Nat.reduceAdd] at lt skip
  have ax := dreach s p lo hi
  have xy := s.anc s.lt le_rfl
  have iy := s.anc lo hi
  have a : Anc X x j := by
    rcases jy.eq_or_lt with rfl|l
    · exact xy
    exact ancestor_trans xy (ancestor_of_common_target (left _ _) anc iy l)
  have eq := dfirst s p lo hi
  rw [inc_low (by omega : V X.values 1 i < d+2) lo,Nat.add_zero] at eq
  apply (next_iff (r:=0)).mpr
  refine ⟨ancestor_trans ax ((root_anc s p).mpr a),?_,?_⟩
  · rw [eq,(dpre s b (jy.trans_lt s.lt) 1).1]; exact lt
  intro t at' small
  rw [eq] at small
  rcases lt_trichotomy t x with l|rfl|l
  · have ta := (root_anc s p).mp (ancestor_of_common_target (left _ _) at' ax l)
    rw [(dpre s b l 1).1] at small
    rcases lt_trichotomy t y with ty|rfl|ty
    · exact skip _ (ancestor_trans iy (ancestor_of_common_target (left _ _) ta xy ty)) small
    · exact skip _ iy small
    have := s.high t ty (.inr ta); omega
  · rw [(droot s p).2] at small; omega
  · have kl := ancestor_lt (left _ _) at'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : x-y ≤ t)
    unfold loc at kl
    have yk : y < k := by omega
    have ak := (danc s p lo.le hi yk.le).mp at'
    change V (D s b).values 1 (loc x y k) < _ at small
    rw [dfirst s p yk (by omega)] at small
    have := skip k ak (by omega); omega

def move (x y : Nat) (f : Bool) (j : Nat) : Nat := if f ∨ j < y then j else loc x y j

theorem drow (s : Site X x y d) (p : P X.values 0 x = some b) (lo : y < i) (hi : i ≤ x) :
    P (D s b).values 1 (loc x y i) =
      (P X.values 1 i).map (move x y (decide ((1,i) ∈ M X x y d))) ∧
    V (D s b).values 2 (loc x y i) = V X.values 2 i := by
  have len : loc x y i < (D s b).values.length := by rw [dlen]; unfold loc; omega
  have hx : i < X.values.length := by rw [s.len]; omega
  have v := dfirst s p lo hi
  rw [step (r:=1) len,step (r:=1) hx]
  cases par : P X.values 1 i with
  | none =>
    have val := (none_iff X.legal hx).mp par
    have n : P (D s b).values 1 (loc x y i) = none := (none_iff (D s b).legal len).mpr (by
      rw [v,inc_low (by omega : V X.values 1 i < d+2) lo,val])
    rw [n]; exact ⟨rfl,rfl⟩
  | some j =>
    have jl := left _ _ par
    rcases lt_trichotomy j y with l|rfl|l
    · have low := s.low lo hi par l
      rw [douter s p lo hi par l.le (by omega)]
      simp only [Option.map_some,move,l,or_true,↓reduceIte,v,(dpre s b (l.trans s.lt) 1).1,
        inc_low (by omega : V X.values 1 i < d+2) lo,Nat.add_zero,and_self]
    · have val : V X.values 1 j < V X.values 1 i := layerParent_some_value_lt par
      rw [s.root] at val
      rcases (show d+1 ≤ V X.values 1 i from val).eq_or_lt with low|high
      · have ne : i ≠ x := by intro eq; rw [eq,s.diff] at low; omega
        have m : (1,i) ∈ M X x j d := memM.mpr ⟨rfl,lo,lt_of_le_of_ne hi ne,par,low.symm⟩
        rw [douter s p lo hi par le_rfl low.ge]
        simp [move,m,v,(dpre s b s.lt 1).1,inc_low (by omega : V X.values 1 i < d+2) lo]
      have m : (1,i) ∉ M X x j d := fun h => (ne_of_gt high) (memM.mp h).2.2.2.2
      rw [dinner s p lo hi par le_rfl (fun _ => high)]
      simp [move,m,v,loc_y s.lt,(droot s p).2,inc_high ((high_root par).mpr high),s.root]
    · have m : (1,i) ∉ M X x y d := by simp [par,l.ne']
      rw [dinner s p lo hi par l.le (fun h => (l.ne' h).elim)]
      simp [move,m,v,dfirst s p l (jl.le.trans hi),inc_eq par l,not_lt.mpr l.le,Nat.add_sub_add_right]

theorem dtop (s : Site X x y d) (p : P X.values 0 x = some b) (lo : y ≤ i) (hi : i ≤ x) :
    V (D s b).values 2 (loc x y i) = V X.values 2 i := by
  rcases lo.eq_or_lt with rfl|l
  · rw [loc_y s.lt,s.top.2,step (r:=1) (by rw [dlen]; unfold loc; omega),droot_one s p]
    simp [(droot s p).2,(dpre s b s.lt 1).1,s.root]
  exact (drow s p l hi).2

theorem dsite (s : Site X x y d) (p : P X.values 0 x = some b) :
    expansionSite (D s b).values = some (2,x) := by
  have a := dinner s p s.lt le_rfl s.one le_rfl (fun _ => s.diff.ge)
  have u := (dtop s p le_rfl s.lt.le).trans s.top.2
  have t := (dtop s p s.lt.le le_rfl).trans s.top.1
  rw [loc_y s.lt] at a u
  apply (site_iff_unitDifference _ _ _).mpr
  rw [UnitDifference,dlen,Nat.add_sub_cancel]
  exact ⟨keep a (by rw [u,t]; decide),by change V (D s b).values 2 _ - V (D s b).values 2 _ = 1; rw [u,t]⟩

end ZeroY.IBMS.LocalFreeze
