import R5IBThresholdCriterion

/-! 右端 (0)(1ⁿ)(2ⁿ) 的三列编码及其活动行。 -/
namespace ZeroY.IBMS.Threshold
open Gap
set_option autoImplicit false
variable {k r : Nat}

def triangle (k : Nat) := StrictPath.b (k+1) - 1

theorem triangle_succ (k : Nat) : triangle (k+1) = triangle k + (k+1) := by
  unfold triangle
  rw [StrictPath.b_succ (k+1)]
  have p : 0 < StrictPath.b (k+1) := Nat.zero_lt_succ _
  omega

theorem triangle_gt (hk : 2 ≤ k) : k < triangle k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [triangle_succ];omega

def cap (k : Nat) := expandY (Expr.seed k) 2

theorem cap_values (hk : 4 ≤ k) : (cap k).values = [1,k,triangle k] := StrictPath.seed_two hk

theorem cap_common (hk : 4 ≤ k) : Common (cap k) := by
  exact common (cap_values hk) hk (by have := triangle_gt (show 2 ≤ k by omega);omega)
    (by simp [triangle,StrictPath.b,Nat.mul_comm])

private theorem levels (hk : 4 ≤ k) (hr : r ≤ k-2) :
    let s := (cap k).values
    V s r 1 = k-r ∧ V s r 2 = triangle (k-r) ∧ P s r 1 = some 0 ∧ P s r 2 = some 1 := by
  rw [cap_values hk]
  let X := [1,k,triangle k]
  have p1 : P X 0 1 = some 0 := initial (by decide) (by change 1 < k;omega) (by intros;omega)
  have p2 : P X 0 2 = some 1 := initial (by decide) (triangle_gt (k:=k) (by omega)) (by intros;omega)
  have g (t : Nat) (l : t ≤ k-2) : V X t 1 = k-t ∧ P X t 1 = some 0 :=
    run (x:=X) (j:=1) (i:=0) (n:=k) (by decide : 1 < 3) rfl rfl p1 (by omega) (by omega)
  have z : V X r 2 = triangle (k-r) ∧ P X r 2 = some 1 := by
    induction r with
    | zero => exact ⟨rfl,p2⟩
    | succ r ih =>
      obtain ⟨v,p⟩ := ih (by omega)
      have a : V X (r+1) 2 = triangle (k-(r+1)) := by
        rw [step (by decide : 2 < 3),p]
        change V X r 2 - V X r 1 = _
        rw [v,(g r (by omega)).1,show k-r=k-(r+1)+1 by omega,triangle_succ]
        omega
      exact ⟨a,keep p (by rw [a,(g _ hr).1];exact triangle_gt (by omega))⟩
  exact ⟨(g r hr).1,z.1,(g r hr).2,z.2⟩

private theorem depths (hk : 4 ≤ k) (hr : r ≤ k-2) :
    let f := parentDepth (P (cap k).values r)
    f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 := by
  obtain ⟨_,_,p,q⟩ := levels hk hr
  have z := Forest.parentDepth_none (mountainParent_zero (cap k).values r)
  have o := (Forest.parentDepth_some (left _ _) p).trans (congrArg (·+1) z)
  exact ⟨z,o,(Forest.parentDepth_some (left _ _) q).trans (congrArg (·+1) o)⟩

theorem cap_site (hk : 4 ≤ k) : expansionSite (cap k).values = some (k-2,1) := by
  obtain ⟨v,w,_,q⟩ := levels hk (le_refl (k-2))
  have l : (cap k).values.length = 3 := by rw [cap_values hk];rfl
  rw [site_iff_unitDifference,UnitDifference,l]
  refine ⟨q,?_⟩
  change V _ _ 2 - V _ _ 1 = 1
  rw [v,w,show k-(k-2)=2 by omega];rfl

theorem cap_height (hk : 4 ≤ k) :
    (mountainRows (maxValue (cap k).values) ⟨(cap k).values,linearParent⟩).length = k-1 := by
  obtain ⟨v,w,p,q⟩ := levels hk (le_refl (k-2))
  have l : (cap k).values.length = 3 := by rw [cap_values hk];rfl
  have last : (mountainLayer (cap k).values (k-1)).values = [1,1,1] := by
    have len : (mountainLayer (cap k).values (k-1)).values.length = 3 := by rw [mountainLayer,layerAfter_length,l]
    refine seq_ext len ?_
    intro j hj
    rw [len] at hj
    change V _ _ j = _
    rw [show k-1=k-2+1 by omega,step (by omega)]
    rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
    · rw [show P (cap k).values (k-2) 0 = none from mountainParent_zero _ _];rfl
    · rw [p];change V _ _ 1 - V _ _ 0 = 1
      rw [v,Gap.zero (by rw [cap_values hk];rfl)];omega
    · rw [q];change V _ _ 2 - V _ _ 1 = 1
      rw [v,w,show k-(k-2)=2 by omega];rfl
  apply le_antisymm
  · apply mountainRows_length_le_of_layerAfter_all_ones
    unfold mountainLayer at last
    rw [last];rfl
  · by_contra! h
    have e := mountainRows_getD_depth (layer:=⟨(cap k).values,linearParent⟩) (cap k).legal.1
      le_rfl (by omega : 1 < (cap k).values.length) (k-2)
    rw [List.getElem?_eq_none (i:=k-2) (by dsimp only;omega)] at e
    have hh : 0 = 1 := e.trans (depths hk (le_refl (k-2))).2.1
    contradiction

theorem cap_matrix (hk : 4 ≤ k) : (encode (cap k)).raw =
    [List.replicate (k-1) 0,List.replicate (k-1) 1,List.replicate (k-1) 2] := by
  rw [encode_raw_eq_encodeRaw]
  have l : (cap k).values.length = 3 := by rw [cap_values hk];rfl
  have len : (encodeRaw (cap k).values).length = 3 := (encodeRaw_length _).trans l
  apply List.ext_getElem len
  intro j hu hv
  have h := encodeRaw_column_length (List.getElem_mem hu)
  rw [cap_height hk] at h
  have lj : j < 3 := by omega
  have rep (c : Nat) {i : Nat} (hi : i < k-1) : (List.replicate (k-1) c)[i]?.getD 0 = c := by
    rw [List.getElem?_replicate_of_lt hi];rfl
  apply seq_ext (h.trans (by
    rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl <;> simp))
  intro r hr
  have f := encodeRaw_entry_depth (cap k).legal (column:=j) (by omega) r
  rw [matrixEntry,List.getElem?_eq_getElem hu,Option.getD_some,columnEntry] at f
  rw [f]
  obtain ⟨z,o,t⟩ := depths hk (show r ≤ k-2 by omega)
  rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
  · exact z.trans (rep 0 (by omega : r < k-1)).symm
  · exact o.trans (rep 1 (by omega : r < k-1)).symm
  · exact t.trans (rep 2 (by omega : r < k-1)).symm

end ZeroY.IBMS.Threshold
