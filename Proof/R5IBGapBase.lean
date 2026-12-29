import R5IBOrderFinal
import R5IBCoreSite

/-! 四列族和七列来源的行值、直接父。 -/
namespace ZeroY.IBMS.Gap
open YesMetaZFC.BMS
set_option autoImplicit false

abbrev P := mountainParent
def V (x : Sequence) (r j : Nat) : Nat := (mountainLayer x r).values[j]?.getD 0

theorem base (x : Sequence) (j : Nat) : V x 0 j = x[j]?.getD 0 := rfl

theorem step {x : Sequence} {r j : Nat} (hj : j < x.length) :
    V x (r+1) j = match P x r j with
    | none => 1
    | some p => V x r j - V x r p := by
  unfold V P mountainParent mountainLayer
  rw [layerAfter_succ_next, nextLayer_getD (by rw [layerAfter_length]; exact hj)]
  rfl

theorem left (x : Sequence) (r : Nat) : Forest.Leftward (P x r) := fun h => layerParent_some_lt h

theorem next_iff {x : Sequence} {r j p : Nat} :
    P x (r+1) j = some p ↔ Forest.Ancestor (P x r) j p ∧ V x (r+1) p < V x (r+1) j ∧
      ∀ q, Forest.Ancestor (P x r) j q → V x (r+1) q < V x (r+1) j → q ≤ p := by
  unfold V P mountainParent mountainLayer
  rw [layerAfter_succ_next, Forest.layerParent_eq_nearestSmaller]
  exact Forest.nearestSmaller_some_iff (left x r)

theorem keep {x : Sequence} {r j p : Nat} (hp : P x r j = some p)
    (lt : V x (r+1) p < V x (r+1) j) : P x (r+1) j = some p := by
  refine next_iff.mpr ⟨.single hp,lt,?_⟩
  intro q h _
  rcases transGen_head h with e | ⟨a,e,h⟩
  · exact le_of_eq (Option.some.inj (e.symm.trans hp))
  · have := Forest.ancestor_lt (left x r) h
    rw [Option.some.inj (e.symm.trans hp)] at this
    omega

theorem zero {x : Sequence} (hx : x[0]?.getD 0 = 1) (r : Nat) : V x r 0 = 1 := by
  cases r with
  | zero => exact hx
  | succ r =>
    have hz : 0 < x.length := by cases x <;> simp_all
    rw [step hz,show P x r 0 = none from mountainParent_zero _ _]

theorem initial {x : Sequence} {j p : Nat} (hp : p < j)
    (lt : x[p]?.getD 0 < x[j]?.getD 0)
    (skip : ∀ q, p < q → q < j → x[j]?.getD 0 ≤ x[q]?.getD 0) : P x 0 j = some p := by
  have hl : Forest.Leftward linearParent := by
    intro a b h
    cases a <;> simp [linearParent] at h
    omega
  change layerParent ⟨x,linearParent⟩ j = some p
  rw [Forest.layerParent_eq_nearestSmaller]
  refine (Forest.nearestSmaller_some_iff hl).mpr ⟨?_,lt,?_⟩
  · clear lt skip
    induction j, hp using Nat.le_induction with
    | base => exact .single rfl
    | succ j _ ih => exact .head rfl ih
  · intro q h l
    by_contra! hn
    exact not_lt.mpr (skip q hn (Forest.ancestor_lt hl h)) l

/-- 第 r 行第二相位的差，正行起逐次减一。 -/
def diff (k d r : Nat) : Nat := if r = 0 then k+d else max 1 (d+1-r)
def edge (d r : Nat) : Option Nat := if r = 0 then some 1 else if r < d then some 0 else none

def b (k : Nat) : Nat := k * (k-1) / 2 + 1

theorem b_add (n : Nat) : b (n+1) = b n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [b,Nat.add_sub_cancel,Nat.succ_mul,Nat.mul_succ]
    omega

theorem b_gt {n : Nat} (hn : 2 ≤ n) : n-1 < b n := by
  cases n with
  | zero => omega
  | succ n => rw [b_add]; unfold b; omega

theorem run {x : Sequence} {j n i : Nat} (hj : j < x.length) (hx : x[0]?.getD 0 = 1)
    (val : V x i j = n-i) (par : P x i j = some 0) {r : Nat} (lo : i ≤ r) (hi : r+2 ≤ n) :
    V x r j = n-r ∧ P x r j = some 0 := by
  induction r, lo using Nat.le_induction with
  | base => exact ⟨val,par⟩
  | succ r _ ih =>
    obtain ⟨v,p⟩ := ih (by omega)
    have u : V x (r+1) j = n-(r+1) := by rw [step hj,p]; simp only [v,zero hx]; omega
    exact ⟨u,keep p (by rw [zero hx,u]; omega)⟩

theorem none_iff {x : Sequence} {r j : Nat} (hx : Legal x) (hj : j < x.length) :
    P x r j = none ↔ V x r j = 1 :=
  legal_layerAfter_parent_none_iff hx r (by rw [layerAfter_length]; exact hj)

theorem branch {x : Sequence} {j p k d : Nat} (hl : Legal x) (hj : j < x.length)
    (hx : x[0]?.getD 0 = 1) (hd : 2 ≤ d) (hj0 : V x 0 j = k+d) (hp0 : V x 0 p = k)
    (h0 : P x 0 j = some p) (anc : Forest.Ancestor (P x 0) j 0)
    (block : ∀ q, Forest.Ancestor (P x 0) j q → 0 < q → d ≤ V x 1 q)
    (r : Nat) : V x r j = diff k d r ∧ P x r j =
      (if r = 0 then some p else if r < d then some 0 else none) := by
  by_cases hr : r = 0
  · simp [hr,diff,hj0,h0]
  have v1 : V x 1 j = d := by rw [step (r:=0) hj,h0]; simp [hp0,hj0]
  have p1 : P x 1 j = some 0 := by
    refine (next_iff (r:=0)).mpr ⟨anc,by rw [zero hx,v1]; omega,?_⟩
    intro q a lt
    by_contra! h
    exact not_lt.mpr (block q a h) (lt.trans_eq v1)
  simp only [diff,hr,↓reduceIte]
  by_cases h : r < d
  · obtain ⟨v,p'⟩ := run (n:=d+1) hj hx (by simpa using v1) p1 (r:=r) (by omega) (by omega)
    rw [if_pos h]; exact ⟨by omega,p'⟩
  rw [if_neg h]
  have hn : P x d j = none := by
    obtain ⟨v,p'⟩ := run (n:=d+1) hj hx (by simpa using v1) p1 (r:=d-1) (by omega) (by omega)
    apply (none_iff hl hj).mpr
    conv => lhs; arg 2; rw [show d = d-1+1 by omega]
    rw [step hj,p']; simp only [v,zero hx]; omega
  have hn' : P x r j = none := no_higher (s:=⟨x,hl⟩) (by exact Nat.le_of_not_gt h) hn
  exact ⟨by rw [(none_iff hl hj).mp hn']; omega,hn'⟩

def A (k d : Nat) : Sequence := [1,k,k+d,k]
def S (k d : Nat) : Sequence := [1,k,k+d,k-1,b k,b k+d,b k]

theorem legalA {k d : Nat} (hd : 2 ≤ d) (hk : d+2 ≤ k) : Legal (A k d) := by
  refine ⟨?_,.inr rfl⟩
  simp [A]; omega

theorem legalS {k d : Nat} (hd : 2 ≤ d) (hk : d+2 ≤ k) : Legal (S k d) := by
  refine ⟨?_,.inr rfl⟩
  simp [S,b]; omega

theorem root_only {x : Sequence} {r j q : Nat} (p : P x r j = some 0)
    (h : Forest.Ancestor (P x r) j q) : q = 0 := by
  rcases transGen_head h with e | ⟨a,e,h⟩
  · exact Option.some.inj (e.symm.trans p)
  · have := Forest.ancestor_lt (left x r) h
    rw [Option.some.inj (e.symm.trans p)] at this; omega

structure Start (x : Sequence) (k d r : Nat) : Prop where
  v0 : V x r 0 = 1
  v1 : V x r 1 = k-r
  v2 : V x r 2 = diff k d r
  p1 : P x r 1 = some 0
  p2 : P x r 2 = edge d r

theorem start {x : Sequence} {k d r : Nat} (hd : 2 ≤ d) (hk : d+2 ≤ k)
    (hl : Legal x) (len : 2 < x.length) (h0 : x[0]?.getD 0 = 1)
    (h1 : x[1]?.getD 0 = k) (h2 : x[2]?.getD 0 = k+d) (hr : r ≤ k-2) : Start x k d r := by
  have p1 : P x 0 1 = some 0 := initial (by decide) (by omega) (by intros; omega)
  have p2 : P x 0 2 = some 1 := initial (by decide) (by omega) (by intros; omega)
  obtain ⟨v1,q1⟩ := run (i:=0) (j:=1) (n:=k) (by omega) h0 h1 p1 (r:=r) (by omega) (by omega)
  obtain ⟨v2,q2⟩ := branch (p:=1) (k:=k) hl len h0 hd h2 h1 p2 (.tail (.single p2) p1) (by
    intro q h hq
    have hlt := Forest.ancestor_lt (left x 0) h
    rw [show q = 1 by omega,step (r:=0) (by omega : 1 < x.length),p1]
    simp only [base,h0,h1]; omega) r
  exact ⟨zero h0 r,v1,v2,q1,q2⟩

structure ARows (k d r : Nat) : Prop extends Start (A k d) k d r where
  v3 : V (A k d) r 3 = k-r
  p3 : P (A k d) r 3 = some 0

theorem rowsA {k d r : Nat} (hd : 2 ≤ d) (hk : d+2 ≤ k) (hr : r ≤ k-2) : ARows k d r := by
  have p : P (A k d) 0 3 = some 0 := by
    refine initial (by decide) (by change 1 < k; omega) ?_
    intro q hq h
    rcases show q = 1 ∨ q = 2 by omega with rfl|rfl
    · exact le_rfl
    · exact Nat.le_add_right k d
  obtain ⟨v3,p3⟩ := run (x:=A k d) (n:=k) (by decide : 3 < 4) rfl rfl p (r:=r) (by omega) (by omega)
  exact ⟨start hd hk (legalA hd hk) (by decide : 2 < 4) rfl rfl rfl hr,v3,p3⟩

structure SRows (k d r : Nat) : Prop extends Start (S k d) k d r where
  v3 : V (S k d) r 3 = k-1-r
  p3 : r < k-2 → P (S k d) r 3 = some 0
  v4 : V (S k d) r 4 = b (k-r)
  p4 : P (S k d) r 4 = some 3
  v5 : V (S k d) r 5 = diff (b k) d r
  p5 : P (S k d) r 5 = if r = 0 then some 4 else if r < d then some 0 else none
  v6 : V (S k d) r 6 = b (k-r)
  p6 : P (S k d) r 6 = some 3

theorem b_step {k r : Nat} (hr : r < k-2) : b (k-r) = b (k-(r+1)) + (k-1-r) := by
  rw [show k-r = k-(r+1)+1 by omega,b_add,show k-(r+1) = k-1-r by omega]

theorem rowsS {k d r : Nat} (hd : 2 ≤ d) (hk : d+2 ≤ k) (hr : r ≤ k-2) : SRows k d r := by
  have p3 : P (S k d) 0 3 = some 0 := by
    refine initial (by decide) (by change 1 < k-1; omega) ?_
    intro q hq h
    rcases show q = 1 ∨ q = 2 by omega with rfl|rfl
    · change k-1 ≤ k; omega
    · change k-1 ≤ k+d; omega
  have p4 : P (S k d) 0 4 = some 3 := initial (by decide) (b_gt (by omega : 2 ≤ k)) (by intros; omega)
  have p5 : P (S k d) 0 5 = some 4 := initial (by decide) (by change b k < b k+d; omega) (by intros; omega)
  have p6 : P (S k d) 0 6 = some 3 := by
    refine initial (by decide) (b_gt (by omega : 2 ≤ k)) ?_
    intro q hq h
    rcases show q = 4 ∨ q = 5 by omega with rfl|rfl
    · exact le_rfl
    · exact Nat.le_add_right (b k) d
  have col3 (t : Nat) (ht : t < k-2) := run (x:=S k d) (n:=k-1) (by decide : 3 < 7)
    rfl rfl p3 (r:=t) (by omega) (by omega)
  have v3 (t : Nat) (ht : t ≤ k-2) : V (S k d) t 3 = k-1-t := by
    cases t with
    | zero => rfl
    | succ t =>
      obtain ⟨v,p⟩ := col3 t (by omega)
      rw [step (by decide : 3 < 7),p]; simp only [v,zero (x:=S k d) rfl]; omega
  have bc (j : Nat) (hj : j < 7) (v : V (S k d) 0 j = b k) (p : P (S k d) 0 j = some 3)
      (t : Nat) (ht : t ≤ k-2) : V (S k d) t j = b (k-t) ∧ P (S k d) t j = some 3 := by
    induction t with
    | zero => exact ⟨v,p⟩
    | succ t ih =>
      obtain ⟨u,q⟩ := ih (by omega)
      have w : V (S k d) (t+1) j = b (k-(t+1)) := by
        rw [step hj,q]; simp only [u,v3 t (by omega),b_step (k:=k) (r:=t) (by omega),Nat.add_sub_cancel]
      exact ⟨w,keep q (by rw [v3 _ ht,w,show k-1-(t+1) = k-(t+1)-1 by omega]; exact b_gt (by omega))⟩
  obtain ⟨v5,q5⟩ := branch (x:=S k d) (p:=4) (k:=b k) (legalS hd hk) (by decide : 5 < 7)
    rfl hd rfl rfl p5 (.tail (.tail (.single p5) p4) p3) (by
      intro q h hq
      have he : q = 4 ∨ q = 3 := by
        rcases transGen_head h with e | ⟨a,e,h⟩
        · exact .inl (Option.some.inj (e.symm.trans p5))
        rw [Option.some.inj (e.symm.trans p5)] at h
        rcases transGen_head h with e | ⟨a,e,h⟩
        · exact .inr (Option.some.inj (e.symm.trans p4))
        rw [Option.some.inj (e.symm.trans p4)] at h
        have := root_only p3 h; omega
      rcases he with rfl|rfl
      · rw [(bc 4 (by decide) rfl p4 1 (by omega)).1]; have := b_gt (by omega : 2 ≤ k-1); omega
      · rw [v3 1 (by omega)]; omega) r
  exact ⟨start hd hk (legalS hd hk) (by decide : 2 < 7) rfl rfl rfl hr,v3 r hr,
    fun h => (col3 r h).2,(bc 4 (by decide) rfl p4 r hr).1,(bc 4 (by decide) rfl p4 r hr).2,
    v5,q5,(bc 6 (by decide) rfl p6 r hr).1,(bc 6 (by decide) rfl p6 r hr).2⟩

variable {a s : Expr} {k d : Nat}

theorem siteA (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d) :
    expansionSite a.values = some (k-2,0) := by
  have ar := rowsA hd hk (le_refl (k-2))
  rw [site_iff_unitDifference,UnitDifference,ha]
  exact ⟨ar.p3,show V (A k d) (k-2) 3 - V (A k d) (k-2) 0 = 1 by rw [ar.v3,ar.v0]; omega⟩

theorem siteS (hd : 2 ≤ d) (hk : d+2 ≤ k) (hs : s.values = S k d) :
    expansionSite s.values = some (k-2,3) := by
  have sr := rowsS hd hk (le_refl (k-2))
  rw [site_iff_unitDifference,UnitDifference,hs]
  refine ⟨sr.p6,?_⟩
  change V (S k d) (k-2) 6 - V (S k d) (k-2) 3 = 1
  rw [sr.v6,sr.v3,show k-(k-2) = 2 by omega,show k-1-(k-2) = 1 by omega]; rfl

def F (d : Nat) : Freeze := ((Finset.range d).filter (1 ≤ ·)) ×ˢ ({2} : Finset Nat)

theorem memF (r j d : Nat) : (r,j) ∈ F d ↔ (1 ≤ r ∧ r < d) ∧ j = 2 := by simp [F,eq_comm, and_comm]

theorem allowed (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d) :
    ∀ e ∈ F d, Candidate a e.1 e.2 := by
  rintro ⟨r,j⟩ h
  obtain ⟨⟨h1,h2⟩,rfl⟩ := (memF r j d).mp h
  refine ⟨k-2,0,siteA hd hk ha,h1,show r < k-2 by omega,show 0 < 2 by decide,by rw [ha]; exact Nat.lt_succ_self 2,?_,?_⟩
  · rw [ha]; exact (rowsA hd hk (r:=r) (by omega)).p2.trans (by simp [edge,h2,show r ≠ 0 by omega])
  · rw [ha]; intro h'
    have e := root_only (rowsA hd hk (r:=r-1) (by omega)).p3 h'
    contradiction

end ZeroY.IBMS.Gap
