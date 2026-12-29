import R5IBTreeVisible

/-! 任意活动行、任意复制参数下的可见列值同步。 -/
namespace ZeroY.IBMS.Tree
open Gap Forest
set_option autoImplicit false
variable {X Y : Expr} {n m c d i j r h k b u v : Nat}

def lastCol (X : Expr) := X.values.length-1
def width (X : Expr) (c : Nat) := lastCol X-c
def col (X : Expr) (c b i : Nat) := i+b*width X c

theorem parent_bottom (X : Expr) (e : P X.values r i = some u) : Ancestor (P X.values 0) i u := by
  by_cases z : r = 0
  · subst r; exact .single e
  exact (ancestor_iff _ _ _ _).mpr (YesMetaZFC.BMS.isAncestor_of_lt_row (by omega : 0 < r)
      ((ancestor_iff X r i u).mp (.single e)))

theorem block_anc (hs : expansionSite X.values = some (h,c)) (lo : c < i) (hi : i ≤ lastCol X) :
    Ancestor (P X.values 0) i c := by
  have old := parent_bottom X (expansionSite_parent hs)
  unfold P mountainParent at old ⊢
  rw [layerParent_eq_nearestSmaller] at old ⊢
  have recd := nearestSmaller_ancestor_record (fun h => linearParent_leftward h) old
  unfold lastCol at hi
  rcases hi.eq_or_lt with rfl|lt
  · exact old
  exact ancestor_of_record_minimum (fun h => linearParent_leftward h) (linearParent_ancestor_of_lt lo)
    (recd.2 _ (linearParent_ancestor_of_lt lt) lo)
    (fun l e => recd.2 l (linearParent_ancestor_of_lt ((ancestor_lt (fun h => linearParent_leftward h) e).trans lt)))

theorem cut_test (hs : expansionSite X.values = some (h,c)) (lo : c < i) (hi : i ≤ lastCol X)
    (e : P X.values r i = some u) : u < c ↔ Gap.V X.values 0 u < Gap.V X.values 0 c := by
  have ul := parent_bottom X e
  have cl := block_anc hs lo hi
  have val {t z} (a : Ancestor (P X.values 0) t z) : Gap.V X.values 0 z < Gap.V X.values 0 t := by
    unfold P mountainParent at a
    rw [layerParent_eq_nearestSmaller] at a
    exact (nearestSmaller_ancestor_record (fun h => linearParent_leftward h) a).1
  constructor
  · exact fun lt => val (ancestor_of_common_target (left _ _) ul cl lt)
  · intro lt; by_contra! le
    rcases le.eq_or_lt with rfl|lt'
    · exact Nat.lt_irrefl _ lt
    · exact not_lt.mpr lt.le (val (ancestor_of_common_target (left _ _) cl ul lt'))

structure Along (X Y : Expr) (n m h c d : Nat) : Prop where
  lx : expansionSite X.values = some (h,c)
  ly : expansionSite Y.values = some (h,d)
  tip : Tied X Y n m (lastCol X) (lastCol Y)
  head : Tied X Y n m c d

inductive Copied (X Y : Expr) (n m c d k : Nat) : Nat → Nat → Prop
  | old {i j : Nat} (tie : Tied X Y n m i j) (ix : i < lastCol X) (jy : j < lastCol Y) : Copied X Y n m c d k i j
  | new {i j b : Nat} (tie : Tied X Y n m i j) (il : c ≤ i) (jl : d ≤ j)
      (ix : i < lastCol X) (jy : j < lastCol Y) (pos : 0 < b) (bound : b ≤ k) :
      Copied X Y n m c d k (col X c b i) (col Y d b j)

theorem col_lt (hi : i < lastCol X) (hb : b ≤ k) :
    col X c b i < lastCol X + k*width X c := by
  have := Nat.mul_le_mul_right (width X c) hb
  unfold col; omega

theorem fparent_col (X : Expr) (F : Freeze) (r : Nat) (lo : c ≤ i) (hi : i < lastCol X) (b : Nat) :
    let t := if i = c then lastCol X else i
    let a := if i = c then b else b+1
    frozenParent X F c r (col X c (b+1) i) = if (r,t) ∈ F then P X.values r t else
      (P X.values r t).map fun z => if z < c then z else col X c a z := by
  have eq : col X c (b+1) i = lastCol X + b*width X c + (i-c) := by
    unfold col width; rw [Nat.succ_mul]; omega
  have he := frozenParent_at X F r c b (i-c) (width X c) rfl (by unfold width; omega)
  rw [eq]
  by_cases z : i = c
  · subst i; simpa only [Nat.sub_self,↓reduceIte,lastCol,col] using he
  · simp only [Nat.add_sub_of_le lo,z,show i-c ≠ 0 by omega,↓reduceIte,col] at he ⊢; exact he

theorem top_col (hs : expansionSite X.values = some (h,c)) (lo : c ≤ i)
    (hi : i < lastCol X) (hb : b ≤ k) (F : Freeze) :
    StrictPath.W X F h c k h (col X c b i) = Gap.V X.values h i := by
  have hc := expansionSite_root_lt hs
  unfold lastCol at hi
  have w := copyMountainRow_getD_copy
    (show X.values.length-1 ≤ (mountainLayer X.values h).values.length by simp [mountainLayer,layerAfter_length])
    hc hb (localColumn:=i-c) (by omega)
  rw [Nat.add_sub_of_le lo] at w
  rw [StrictPath.W,frozenRow_top,col]
  rw [show i+b*width X c = c+b*(X.values.length-1-c)+(i-c) by unfold width lastCol; omega]
  exact w

theorem Along.head_iff (s : Along X Y n m h c d) (tie : Tied X Y n m i j)
    (il : c ≤ i) (jl : d ≤ j) (ix : i < lastCol X) (jy : j < lastCol Y) : i = c ↔ j = d := by
  have val := (sync_tied _ _ _ _).value tie
  have head := (sync_tied _ _ _ _).value s.head
  constructor
  · rintro rfl
    by_contra ne
    have a := block_anc s.ly (by omega : d < j) jy.le
    unfold P mountainParent at a
    rw [layerParent_eq_nearestSmaller] at a
    have lt : V Y.values 0 d < V Y.values 0 j := (nearestSmaller_ancestor_record
      (fun h => linearParent_leftward h) a).1
    omega
  · rintro rfl
    by_contra ne
    have a := block_anc s.lx (by omega : c < i) ix.le
    unfold P mountainParent at a
    rw [layerParent_eq_nearestSmaller] at a
    have lt : V X.values 0 c < V X.values 0 i := (nearestSmaller_ancestor_record
      (fun h => linearParent_leftward h) a).1
    omega

private theorem copy_parent (s : Along X Y n m h c d) (r : Nat) (tie : Tied X Y n m i j)
    (il : c < i) (jl : d < j) (ix : i ≤ lastCol X) (jy : j ≤ lastCol Y) (hb : b ≤ k) :
    let f := (P X.values r i).map fun z => if z < c then z else col X c b z
    let g := (P Y.values r j).map fun z => if z < d then z else col Y d b z
    (f = none ∧ g = none) ∨ ∃ u v, f = some u ∧ g = some v ∧ Copied X Y n m c d k u v := by
  rcases ((sync_tied _ _ _ _).rows r).2 tie with ⟨ex,ey⟩|⟨u,v,ex,ey,e⟩
  · simp [ex,ey]
  have same : u < c ↔ v < d := by
    rw [cut_test s.lx il ix ex,cut_test s.ly jl jy ey,(sync_tied _ _ _ _).value e,
      (sync_tied _ _ _ _).value s.head]
  have hu := left _ _ ex
  have hv := left _ _ ey
  right
  simp only [ex,ey,Option.map_some,Option.some.injEq]
  refine ⟨_,_,rfl,rfl,?_⟩
  by_cases low : u < c
  · rw [if_pos low,if_pos (same.mp low)]; exact .old e (by omega) (by omega)
  · rw [if_neg low,if_neg (mt same.mpr low)]
    by_cases z : b = 0
    · subst b; simp only [col,Nat.zero_mul,Nat.add_zero]; exact .old e (by omega) (by omega)
    · exact .new e (by omega) (by omega) (by omega) (by omega) (by omega) hb

theorem Along.parents (s : Along X Y n m h c d) (r k : Nat) :
    Similar (Copied X Y n m c d k) (frozenParent X ∅ c r) (frozenParent Y ∅ d r) := by
  intro i j rel
  cases rel with
  | old tie ix jy =>
    rw [StrictPath.first_parent s.lx _ _ ix.le,StrictPath.first_parent s.ly _ _ jy.le]
    rcases ((sync_tied _ _ _ _).rows r).2 tie with ⟨ex,ey⟩|⟨u,v,ex,ey,e⟩
    · exact .inl ⟨ex,ey⟩
    · exact .inr ⟨_,_,ex,ey,.old e ((left _ _ ex).trans ix) ((left _ _ ey).trans jy)⟩
  | @new i j b tie il jl ix jy pos bound =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [fparent_col _ _ _ il ix,fparent_col _ _ _ jl jy]
    have eq := s.head_iff tie il jl ix jy
    by_cases lo : i = c
    · simp only [lo,eq.mp lo,↓reduceIte,Finset.notMem_empty]
      exact copy_parent s r s.tip (expansionSite_root_lt s.lx) (expansionSite_root_lt s.ly)
        le_rfl le_rfl (by omega : b ≤ k)
    · simp only [lo,mt eq.mpr lo,↓reduceIte,Finset.notMem_empty]
      exact copy_parent s r tie (by omega) (by omega) ix.le jy.le bound

theorem Copied.bounds (rel : Copied X Y n m c d k i j) :
    i < lastCol X + k*width X c ∧ j < lastCol Y + k*width Y d := by
  cases rel with
  | old => constructor <;> omega
  | new _ _ _ ix jy _ bound => exact ⟨col_lt ix bound,col_lt jy bound⟩

theorem Along.row (s : Along X Y n m h c d) (hr : r ≤ h) (rel : Copied X Y n m c d (k+1) i j) :
    StrictPath.W X ∅ h c (k+1) r i = StrictPath.W Y ∅ h d (k+1) r j := by
  induction hr using Nat.decreasingInduction generalizing i j with
  | self =>
    cases rel with
    | old tie ix jy =>
      have ex := StrictPath.first_value s.lx (m:=k) (F:=∅) (.inl rfl) le_rfl _ ix.le
      have ey := StrictPath.first_value s.ly (m:=k) (F:=∅) (.inl rfl) le_rfl _ jy.le
      unfold lastCol at ix jy
      rw [if_neg ix.ne,Nat.add_zero] at ex
      rw [if_neg jy.ne,Nat.add_zero] at ey
      exact ex.trans (((sync_tied _ _ _ _).rows h).1 tie |>.trans ey.symm)
    | new tie il jl ix jy _ bound =>
      rw [top_col s.lx il ix bound,top_col s.ly jl jy bound]
      exact ((sync_tied _ _ _ _).rows h).1 tie
  | of_succ r hr ih =>
    induction i using Nat.strong_induction_on generalizing j with
    | h i inner =>
      rw [StrictPath.copy_rec s.lx (m:=k) (F:=∅) (.inl rfl) hr rel.bounds.1,
        StrictPath.copy_rec s.ly (m:=k) (F:=∅) (.inl rfl) hr rel.bounds.2,ih rel]
      rcases s.parents r _ rel with ⟨ex,ey⟩|⟨u,v,ex,ey,e⟩
      · rw [ex,ey]; rfl
      · rw [ex,ey,Option.map_some,Option.map_some,inner u (trial_left s.lx ∅ r ex) e]

theorem child_len (hs : expansionSite X.values = some (h,c)) (k : Nat) :
    (expandY X k).values.length = lastCol X + k*width X c := by
  rw [← frozen_empty,frozen_at_site hs,frozenRow_length hs]; rfl

theorem Along.sync (s : Along X Y n m h c d) (pos : 0 < h) (k : Nat) :
    Sync (expandY X (k+1)) (expandY Y (k+1)) (Copied X Y n m c d (k+1)) := by
  constructor
  · intro i j e
    rw [child_len s.lx,child_len s.ly]; exact e.bounds
  · intro i j e
    rw [base,base,← frozen_empty,← frozen_empty Y,frozen_at_site s.lx,frozen_at_site s.ly]
    exact s.row (Nat.zero_le _) e
  · intro i j e
    unfold P
    have ix : i < (expandY X (k+1)).values.length := by rw [child_len s.lx]; exact e.bounds.1
    have jy : j < (expandY Y (k+1)).values.length := by rw [child_len s.ly]; exact e.bounds.2
    rw [ordinary_low s.lx pos ix,ordinary_low s.ly pos jy]
    exact s.parents 0 _ e

end ZeroY.IBMS.Tree
