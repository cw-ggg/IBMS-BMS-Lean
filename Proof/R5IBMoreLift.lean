import R5IBMoreBlocks

/-! 冻结入口后的标签只作平移。来源上实际的普通子项可逐标签替换底串。 -/
namespace ZeroY.IBMS.More
open Tree Price Lift RankBridge Gap LocalFreeze
set_option autoImplicit false
variable {p s x y X Y z u v q t T U : Expr} {k n i : Nat} {l r : Sequence} {o : Option Expr}

theorem high_base (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) : Price.High p.values 4 := by
  rw [hp]; exact high_cons (l:=[k,k+2,k]) (by simp; omega) rfl

theorem four_at (h : Price.High x.values 4) (e : Put x [4] u) (pre : u.values <+: X.values) :
    P X.values 0 x.values.length = some 0 ∧ V X.values 0 x.values.length = 4 := by
  obtain ⟨l,eq⟩ := pre
  rw [show u.values = _ from e,List.append_assoc] at eq
  have f : X.values[x.values.length]?.getD 0 = 4 := by
    rw [← eq,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have z : X.values[0]?.getD 0 = 1 := StrictPath.V_zero X 0 (by rw [← eq]; simp)
  refine ⟨initial h.1 (by omega) ?_,f⟩
  intro j lo hi
  rw [f,← eq,List.getElem?_append_left hi]; exact h.2 _ lo hi

theorem frozen_label (h : Price.High x.values 4) (e : Put x [4] u) (f : Put u (shift 4 q) v)
    (pre : v.values <+: X.values) (i : Nat) (hi : i < q.values.length) :
    W X 0 1 0 (u.values.length+i) = V q.values 0 i + 7 ∧
      ¬ LocalFreeze.High X 0 1 (u.values.length+i) := by
  have a := put_at_node e
  have fu := (Put_pre f).trans pre
  have up := a.1
  have d := four_at h e fu
  have w := w_large (up.trans_le fu.length_le) d.1 d.2 le_rfl
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have pos : 0 < u.values.length+i := by omega
    have iv : u.values.length+i < v.values.length := by rw [put_len f]; omega
    have pr : P X.values 0 (u.values.length+i) = Tree.move u.values.length x.values.length 0
        (mountainParent q.values 0 i) := (pref_row pre 0 iv).2.trans (put_parent0 (.inl a) f hi)
    have vl : V X.values 1 (u.values.length+i) = V q.values 1 i := by
      exact (pref_row pre 1 iv).1.trans (by change StrictPath.V v 1 _ = StrictPath.V q 1 i; simpa using (put_row (.inl a) f 1 hi).1)
    cases par : mountainParent q.values 0 i with
    | none =>
      rw [par,Tree.move,if_pos ⟨rfl,up⟩] at pr
      have h0 : V q.values 0 i = 1 := (none_iff q.legal hi).mp par
      have h1 : V q.values 1 i = 1 := by rw [step (r:=0) hi,P,par]
      rw [W_step pos pr,w,inc_low (by omega) pos,vl,h0,h1,high_parent pr pos,vl,h1]
      exact ⟨rfl,by omega⟩
    | some j =>
      rw [par,Tree.move] at pr
      have lt := layerParent_some_lt par
      obtain ⟨wh,nh⟩ := ih j lt (lt.trans hi)
      have notHigh : ¬ LocalFreeze.High X 0 1 (u.values.length+i) :=
        fun bad => nh (bad.inherit (.single pr))
      have no : inc X 0 1 (u.values.length+i) = 0 := by rw [inc,if_neg notHigh]
      have row : V q.values 0 i = V q.values 1 i + V q.values 0 j := by
        have t := StrictPath.row_rec q 0 hi
        rw [par,Option.map_some,Option.getD_some] at t; exact t
      refine ⟨?_,notHigh⟩
      rw [W_step pos pr,no,wh,vl]; omega

theorem block_more (X : Expr) (n : Nat) :
    block X (n+1) 0 1 0 = block X n 0 1 0 ++ [W X 0 1 0 n] := by
  simp [block,List.range_succ]

theorem block_tag (h : Price.High x.values 4) (e : Put x [4] u) (f : Put u (shift 4 q) v)
    (pre : v.values <+: X.values) :
    block X v.values.length 0 1 0 = block X x.values.length 0 1 0 ++ tip 7 q := by
  have anc := (Put_pre f).trans pre
  have d := four_at h e anc
  have w := w_large ((put_at_node e).1.trans_le anc.length_le) d.1 d.2 le_rfl
  have step : block X v.values.length 0 1 0 = block X u.values.length 0 1 0 ++ shift 7 q := by
    unfold block
    rw [put_len f,Nat.sub_zero,Nat.sub_zero,List.range_add,List.map_append,List.map_map]
    congr 1
    apply seq_ext (by simp [shift])
    intro j hj
    rw [List.length_map,List.length_range] at hj
    rw [List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some,Function.comp_apply,
      Nat.zero_add,(frozen_label h e f pre j hj).1,base,shift,List.getElem?_map,List.getElem?_eq_getElem hj]
    rfl
  rw [step,show u.values.length = x.values.length+1 by simp [show u.values = _ from e],block_more,w,
    List.append_assoc]; rfl

theorem Blocks.block_eq (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) (hs : Base s)
    (b : Blocks k p s x y l r o) (pref : [1,k,k+2,k,4] <+: X.values) (pre : x.values <+: X.values) :
    block X x.values.length 0 1 0 = head k ++ l := by
  induction b with
  | nil =>
    rw [List.append_nil,hp]
    refine seq_ext rfl ?_
    intro j hj
    have lt : j < 4 := by simpa [block,Gap.A] using hj
    rw [block,List.getElem?_map,List.getElem?_range (show j < (A k 2).length-0 from lt),Option.map_some,
      Option.getD_some,Nat.zero_add]; exact w_head hk pref lt
  | snoc b e _ _ _ _ ih =>
    obtain ⟨u,h,f⟩ := split_put e
    rw [block_tag (b.bases (high_base hk hp) hs).1 h f pre,ih ((Put_pre e).trans pre),List.append_assoc]

theorem Blocks.four_prefix (b : Blocks k p s x y l r o) (e : Put x [4] X) :
    p.values ++ [4] <+: X.values := by
  induction b generalizing X with
  | nil => exact ⟨[],by rw [show X.values = _ from e,List.append_nil]⟩
  | snoc _ f _ _ _ _ ih =>
    obtain ⟨u,eu,fu⟩ := split_put f
    exact (ih eu).trans ((Put_pre fu).trans (Put_pre e))

theorem Blocks.formula (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) (hs : Base s)
    (b : Blocks k p s x y l r o) (e : Put x [4] X) :
    ∃ d, Put x (head k ++ l ++ [7]) d ∧ ∀ m, I X (m+1) = expandY d m := by
  have ex := show X.values = _ from e
  have len : X.values.length = x.values.length+1 := by simp [ex]
  have a := four_at (b.bases (high_base hk hp) hs).1 e (List.prefix_refl _)
  have rr (i : Nat) (hi : i ≤ 2) := StrictPath.root_column (a:=X)
    (by omega : x.values.length < X.values.length) a.1 a.2 (show i+2 ≤ 4 by omega)
  have site : Site X x.values.length 0 1 := ⟨by omega,(rr 1 (by decide)).2,(rr 2 le_rfl).2,
    StrictPath.V_zero X _ (by omega),(rr 1 (by decide)).1⟩
  have pref := b.four_prefix e
  rw [hp] at pref
  refine ⟨D site 0,?_,LocalFreeze.identity site a.1⟩
  rw [Put,D]; dsimp only
  rw [b.block_eq hk hp hs pref (Put_pre e),w_zero (by omega : 0 < X.values.length),ex,List.take_left]
  simp [List.append_assoc]

end ZeroY.IBMS.More
