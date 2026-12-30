import R5IBSevenLayers

/-! 末 7 在已有同父高叶之后的实际来源。 -/
namespace ZeroY.IBMS.Seven.Layers
open Tree Gap Lift Forest Price RankBridge More LocalFreeze Generic
set_option autoImplicit false
variable {p s H A B E X Y T U : Expr} {k i j : Nat} {l r h : Sequence}

theorem plus (b : Header p h) (pa : Put p (row 4 7 j) A) (ax : Put A [7] X) :
    block X A.values.length 0 1 p.values.length = add 3 ([3] ++ h ++ row 7 11 j) := by
  rw [←row_block b pa (Put_pre ax)]
  obtain ⟨t,pt,ta⟩ := split_put pa
  have four := (four_at b.high pt ((Put_pre ta).trans (Put_pre ax))).2
  have hi := high_after b.high (put_join pa ax) (by simp [row,List.mem_replicate];intros;omega)
  have len : X.values.length = A.values.length+1 := by simp [show X.values = _ from ax]
  have eq (i : Nat) (lt : i < A.values.length) : W X 0 1 p.values.length i = W X 0 1 0 i + 3 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases Nat.eq_zero_or_pos i with rfl|gt
      · rw [W_root,four,w_zero hi.1]
      cases e : P X.values 0 i with
      | none =>
        have v : V X.values 0 i = 1 := (none_iff X.legal (by omega)).mp e
        have u : 4 ≤ V X.values 0 i := hi.2 i gt (by omega);omega
      | some j =>
        have := left _ _ e
        rw [W_step gt e,W_step (b:=0) gt e,ih j this (by omega)];omega
  simp only [block,add,List.map_map,Function.comp_def,Nat.sub_zero,Nat.zero_add]
  exact List.map_congr_left (fun _ h => eq _ (List.mem_range.mp h))

theorem origin (b : Header p h) (pa : Put p (row 4 7 j) A) (ax : Put A [7] X) :
    ∃ D, Put A (add 3 ([3] ++ h ++ row 7 11 j ++ [11])) D ∧ ∀ m, I X (m+1) = expandY D m := by
  obtain ⟨f,_,par,one,v⟩ := seven b.high pa ax (List.prefix_refl _)
  have hi := valid par
  have v0 (t : Nat) : V X.values t 0 = 1 := StrictPath.V_zero X _ (by omega)
  have v2 : V X.values 2 A.values.length = 2 := by
    rw [step (r:=1) hi,one];simp [v,v0]
  have site : Site X A.values.length 0 1 :=
    ⟨by simp [show X.values = _ from ax],one,Gap.keep one (by rw [v2,v0];decide),v0 1,v⟩
  refine ⟨D site p.values.length,?_,LocalFreeze.identity site par⟩
  have eq : X.values.take A.values.length = A.values := by rw [show X.values = _ from ax,List.take_left]
  rw [Put,D];dsimp only
  obtain ⟨a,pt,ta⟩ := split_put pa
  obtain ⟨p0,four⟩ := four_at b.high pt ((Put_pre ta).trans (Put_pre ax))
  have w : W X 0 1 p.values.length p.values.length = 10 := by
    rw [W_step b.high.1 p0,W_root,four]
    rw [W_step b.high.1 p0,w_zero (b.high.1.trans (valid p0))] at f
    omega
  rw [eq,plus b pa ax,w,add_join 3 _ [11],List.append_assoc];rfl

theorem derived (v : Sequence) (hi : ∀ i ∈ v, 7 ≤ i) :
    ∃ t, Low (t ++ [10]) ∧ add 4 (t ++ [10]) = add 3 ([3] ++ v ++ [11]) ∧
      add 7 (t ++ [10]) = add 6 ([3] ++ v ++ [11]) := by
  refine ⟨[2] ++ v.map (·-1),?_,?_,?_⟩
  · simp [Low]; rintro i (⟨a,h,rfl⟩|rfl)
    · have := hi _ h;omega
    decide
  · have f : v.map (fun n => n-1+4) = v.map (·+3) :=
      List.map_congr_left (fun i h => by have := hi _ h;omega)
    simp [add,List.map_map,Function.comp_def,f]
  · have f : v.map (fun n => n-1+7) = v.map (·+6) :=
      List.map_congr_left (fun i h => by have := hi _ h;omega)
    simp [add,List.map_map,Function.comp_def,f]

end ZeroY.IBMS.Seven.Layers
