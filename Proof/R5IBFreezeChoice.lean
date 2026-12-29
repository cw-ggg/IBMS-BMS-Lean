import R5IBFreezeGraph

/-! 任意通过方案只含 M 的边。全冻方案逐列最小。 -/
namespace ZeroY.IBMS.LocalFreeze
open Gap Forest
set_option autoImplicit false
variable {X : Expr} {x y d i j k b r : Nat} {F G : Freeze}

theorem trial_old (s : Site X x y d) (a : Accepted X 1 F) (hi : i ≤ x) :
    V (frozen X F 1).values 1 i + (if i=x then 1 else 0) = V X.values 1 i := by
  have := s.lt
  rw [actual s a (by decide) (by unfold loc; omega : i < loc x y x)]
  have q := StrictPath.first_value s.site (m:=0) a (by decide : 1 ≤ 2) i (s.last ▸ hi)
  rw [← s.last] at q; exact q

theorem trial_anchor (s : Site X x y d) (a : Accepted X 1 F) :
    V (frozen X F 1).values 1 y = d ∧ V (frozen X F 1).values 1 x = d+1 := by
  have vy := trial_old s a s.lt.le
  have vx := trial_old s a (le_refl x)
  rw [if_neg s.lt.ne,s.root] at vy
  rw [if_pos rfl,s.diff] at vx; omega

theorem trial_zero (s : Site X x y d) (a : Accepted X 1 F) (hi : i < loc x y x) :
    P (frozen X F 1).values 0 i = frozenParent X ∅ y 0 i := by
  unfold P
  rw [a.low (m:=0) s.site (by decide) (hi.trans_eq (trial_len s F).symm)]
  simp only [frozenParent,no_bottom a,Finset.notMem_empty]

theorem trial_reach (s : Site X x y d) (a : Accepted X 1 F) (lo : y < i) (hi : i < x) :
    Anc (frozen X F 1) (loc x y i) x := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨k,p,yk⟩ := s.parent lo hi.le
    have e : P (frozen X F 1).values 0 (loc x y i) = some (loc x y k) := by
      rw [trial_zero s a (by unfold loc; omega),first s.last.symm lo hi,p]
      simp [trans,loc,not_lt.mpr yk]
    rcases yk.eq_or_lt with rfl|l
    · rw [loc_y s.lt] at e; exact .single e
    exact .head e (ih k (left _ _ p) l ((left _ _ p).trans hi))

theorem only (s : Site X x y d) (a : Accepted X 1 F) : F ⊆ M X x y d := by
  rintro ⟨r,i⟩ h
  obtain ⟨h',y',eq,l,u,lo,hi,par,_⟩ := a.allowed h
  rw [s.site] at eq
  cases eq
  dsimp only at l u lo hi par
  rw [← s.last] at hi
  obtain rfl : r=1 := by omega
  change P X.values 1 i = some y at par
  refine memM.mpr ⟨rfl,lo,hi,par,?_⟩
  have vx := (trial_anchor s a).2
  have vy := (trial_anchor s a).1
  have bound : loc x y i < (frozen X F 1).values.length := by rw [trial_len s]; unfold loc; omega
  have pp : P (frozen X F 1).values 1 (loc x y i) = some y := by
    unfold P
    rw [a.low (m:=0) s.site (by decide) bound,first s.last.symm lo hi,if_pos h,par]
  have v := trial_top s a lo.le hi
  rw [step (r:=1) bound,step (r:=1) (valid par),pp,par] at v
  have q : V X.values 1 y < V X.values 1 i := layerParent_some_value_lt par
  have le : V (frozen X F 1).values 1 (loc x y i) ≤ d+1 := by
    by_contra! gt
    have skip := (next_iff.mp pp).2.2 x (trial_reach s a lo hi) (vx.trans_lt gt)
    omega
  simp only [vy,s.root] at v
  rw [s.root] at q; omega

theorem one_cases (s : Site X x y d) (a : Accepted X 1 F) (m : Accepted X 1 (M X x y d))
    (hi : i < loc x y x) :
    P (frozen X (M X x y d) 1).values 1 i = P (frozen X F 1).values 1 i ∨
    (P (frozen X (M X x y d) 1).values 1 i = some y ∧ P (frozen X F 1).values 1 i = some x) := by
  unfold P
  rw [a.low (m:=0) s.site (by decide) (hi.trans_eq (trial_len s _).symm),
    m.low (m:=0) s.site (by decide) (hi.trans_eq (trial_len s _).symm)]
  by_cases old : i ≤ x
  · left
    rw [StrictPath.first_parent s.site _ _ (s.last ▸ old),StrictPath.first_parent s.site _ _ (s.last ▸ old)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : x-y ≤ i)
  unfold loc at hi
  have lo : y < j := by omega
  have lt : j < x := by omega
  rw [first s.last.symm lo lt,first s.last.symm lo lt]
  by_cases z : (1,j) ∈ F
  · left; rw [if_pos z,if_pos (only s a z)]
  rw [if_neg z]
  by_cases t : (1,j) ∈ M X x y d
  · right
    rw [if_pos t,(memM.mp t).2.2.2.1,Option.map_some,trans,if_neg (lt_irrefl _),Nat.one_mul,Nat.add_sub_of_le s.lt.le]
    exact ⟨rfl,rfl⟩
  exact .inl (if_neg t)

theorem row_v (X : Expr) (r : Nat) (hi : i < X.values.length) :
    V X.values r i = V X.values (r+1) i + ((P X.values r i).map (V X.values r)).getD 0 :=
  StrictPath.row_rec X r hi

theorem trial_le (s : Site X x y d) (a : Accepted X 1 F) (m : Accepted X 1 (M X x y d))
    (hr : r ≤ 2) (hi : i < loc x y x) :
    V (frozen X (M X x y d) 1).values r i ≤ V (frozen X F 1).values r i := by
  induction hr using Nat.decreasingInduction generalizing i with
  | self =>
    rw [actual s a le_rfl hi,actual s m le_rfl hi,StrictPath.W,StrictPath.W,frozenRow_top,frozenRow_top]
  | of_succ r hr ih =>
    induction i using Nat.strong_induction_on with
    | h i inner =>
      have li := hi.trans_eq (trial_len s (M X x y d)).symm
      have ri := hi.trans_eq (trial_len s F).symm
      rw [row_v _ _ li,row_v _ _ ri]
      apply Nat.add_le_add (ih hi)
      have cases' : P (frozen X (M X x y d) 1).values r i = P (frozen X F 1).values r i ∨
          (r=1 ∧ P (frozen X (M X x y d) 1).values 1 i = some y ∧ P (frozen X F 1).values 1 i = some x) := by
        rcases show r=0 ∨ r=1 by omega with rfl|rfl
        · exact .inl ((trial_zero s m hi).trans (trial_zero s a hi).symm)
        exact (one_cases s a m hi).imp_right (fun h => ⟨rfl,h⟩)
      rcases cases' with eq|⟨rfl,py,px⟩
      · rw [eq]
        cases par : P (frozen X F 1).values r i with
        | none => exact le_rfl
        | some j => exact inner j (left _ _ par) ((left _ _ par).trans hi)
      simp only [py,px,Option.map_some,Option.getD_some,(trial_anchor s m).1,(trial_anchor s a).2]
      omega

private theorem lex_le {l r : List Nat} (len : l.length = r.length)
    (h : ∀ i, i < l.length → l[i]?.getD 0 ≤ r[i]?.getD 0) : l ≤ r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons a l ih =>
    cases r with
    | nil => simp at len
    | cons b r =>
      have le : a ≤ b := h 0 (by simp)
      rcases le.eq_or_lt with rfl|lt
      · have le := ih (r:=r) (by simpa using len) (fun i hi => h (i+1) (by simpa))
        rcases le.eq_or_lt with rfl|lt
        · exact le_rfl
        exact le_of_lt (List.Lex.cons lt)
      exact le_of_lt (List.Lex.rel lt)

theorem choice (s : Site X x y d) (n : Nat) : selected X (n+1) = M X x y d := by
  obtain ⟨_,p,_⟩ := s.parent s.lt le_rfl
  have m := accepted s p
  rw [selected_eq,selected_iff]
  refine ⟨m,?_⟩
  intro F a
  apply lex_le (by rw [trial_len s,trial_len s])
  intro i hi
  rw [trial_len s] at hi
  exact trial_le s a m (Nat.zero_le _) hi

theorem unique (s : Site X x y d) (n : Nat) (a : Accepted X (n+1) F) (ne : F ≠ M X x y d) :
    (frozen X (M X x y d) (n+1)).values < (frozen X F (n+1)).values := by
  rw [← choice s n] at ne ⊢
  exact lt_of_le_of_ne (I_min a) (fun eq => ne (a.injective (selected_accepted ..) (Expr.ext eq.symm)))

end ZeroY.IBMS.LocalFreeze
