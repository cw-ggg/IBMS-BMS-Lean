import R5IBDeepGraph

/-! 从可行方案上界与全冻通过性得到确定选冻，给出显式普通来源。 -/
namespace ZeroY.IBMS.Deep
open Gap Forest LocalFreeze
set_option autoImplicit false
variable {X Y : Expr} {x y d i j k b r : Nat} {F : Freeze}

theorem one_cases (s : Site X x y d b) (e : Exits X x y d b) (a : Accepted X 1 F) (m : Accepted X 1 (M X x y d))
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
  · left; rw [if_pos z,if_pos (accepted_subset s e (n:=0) a z)]
  rw [if_neg z]
  by_cases t : (1,j) ∈ M X x y d
  · right
    rw [if_pos t,(memM.mp t).2.2.2.1,Option.map_some,LocalFreeze.trans,if_neg (lt_irrefl _),Nat.one_mul,Nat.add_sub_of_le s.lt.le]
    exact ⟨rfl,rfl⟩
  exact .inl (if_neg t)

theorem trial_le (s : Site X x y d b) (e : Exits X x y d b) (a : Accepted X 1 F) (m : Accepted X 1 (M X x y d))
    (hr : r ≤ 2) (hi : i < loc x y x) :
    V (frozen X (M X x y d) 1).values r i ≤ V (frozen X F 1).values r i := by
  induction hr using Nat.decreasingInduction generalizing i with
  | self =>
    rw [actual s (checked_of_accepted s a) le_rfl hi,actual s (checked_of_accepted s m) le_rfl hi,
      StrictPath.W,StrictPath.W,frozenRow_top,frozenRow_top]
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
        · exact .inl ((trial_zero s (checked_of_accepted s m) hi).trans (trial_zero s (checked_of_accepted s a) hi).symm)
        exact (one_cases s e a m hi).imp_right (fun h => ⟨rfl,h⟩)
      rcases cases' with eq|⟨rfl,py,px⟩
      · rw [eq]
        cases par : P (frozen X F 1).values r i with
        | none => exact le_rfl
        | some j => exact inner j (left _ _ par) ((left _ _ par).trans hi)
      simp only [py,px,Option.map_some,Option.getD_some,
        (trial_anchor s (checked_of_accepted s m)).1,(trial_anchor s (checked_of_accepted s a)).2]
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

theorem choice (s : Site X x y d b) (e : Exits X x y d b) (n : Nat) : selected X (n+1) = M X x y d := by
  have m := Deep.accepted s
  rw [selected_eq,selected_iff]
  refine ⟨m,?_⟩
  intro F a
  apply lex_le (by rw [trial_len s,trial_len s])
  intro i hi
  rw [trial_len s] at hi
  exact trial_le s e a m (Nat.zero_le _) hi

theorem unique (s : Site X x y d b) (e : Exits X x y d b) (n : Nat) (a : Accepted X (n+1) F) (ne : F ≠ M X x y d) :
    (frozen X (M X x y d) (n+1)).values < (frozen X F (n+1)).values := by
  rw [← choice s e n] at ne ⊢
  exact lt_of_le_of_ne (I_min a) (fun eq => ne (a.injective (selected_accepted ..) (Expr.ext eq.symm)))

theorem identity (s : Site X x y d b) (e : Exits X x y d b) (n : Nat) :
    I X (n+1) = expandY (D s) n := by
  rw [I,choice s e n,(verified s).identity s.site,source_eq s]

theorem first_block (s : Site X x y d b) (e : Exits X x y d b) :
    (I X 1).values = X.values.take x ++ block X x y d b := by
  rw [show 1 = 0+1 by rfl,identity s e,expandY_zero]
  change (D s).values.take _ = _
  rw [dlast]
  have eq : loc x y x = (X.values.take x ++ block X x y d b).length := by simp [s.len,block,loc]
  rw [eq]; exact List.take_left ..

theorem certificate (s : Site X x y d b) (e : Exits X x y d b) (n : Nat) : Subgraph (I X (n+1)) (expandY X (n+1)) := by
  rw [I,choice s e n]
  exact (verified s).subgraph s.site s.allowed (subgraph s) n

theorem bound (s : Site X x y d b) (e : Exits X x y d b) :
    rank X ≤ Normalization.rank (D s) :=
  Gap.rank_le_source (by rw [dlen]; omega) (identity s e)

end ZeroY.IBMS.Deep
