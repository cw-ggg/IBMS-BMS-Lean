import R5IBNextRows

/-! 已写入的 6 在下一次根 4 复制时全部变为 9，后续标签仍只平移。 -/
namespace ZeroY.IBMS.Next
open Tree Price RankBridge More Lift Gap LocalFreeze
set_option autoImplicit false
variable {p s x y X Y z u v q t : Expr} {k j i : Nat} {o : Option (Nat × Expr)} {l r : Sequence}

theorem stem_step (a j : Nat) : stem a (j+1) = stem a j ++ [a+2] := by
  rw [stem,stem,List.replicate_succ',List.append_assoc]

theorem row_root (h : Price.High x.values 4) (e : Put x (stem 4 j) u) (pre : u.values <+: X.values) :
    P X.values 0 x.values.length = some 0 ∧ V X.values 0 x.values.length = 4 := by
  obtain ⟨a,b,c⟩ := split_put e
  exact four_at h b ((Put_pre c).trans pre)

theorem rows_block (h : Price.High x.values 4) (e : Put x (stem 4 j) u) (pre : u.values <+: X.values) :
    block X u.values.length 0 1 0 = block X x.values.length 0 1 0 ++ stem 7 j := by
  induction j generalizing u with
  | zero =>
    have a : Put x [4] u := e
    have d := four_at h a pre
    have w := w_large ((put_at_node a).1.trans_le pre.length_le) d.1 d.2 le_rfl
    rw [show u.values.length = x.values.length+1 by simp [show u.values = _ from a],block_more,w]
    rfl
  | succ j ih =>
    rw [stem_step] at e
    obtain ⟨b,c,f⟩ := split_put e
    have bp := (Put_pre f).trans pre
    have g := row_root h c bp
    have d : V X.values 0 b.values.length = 6 := head_val f pre
    have pc : At b 4 x.values.length := row_at c
    have p : P X.values 0 b.values.length = some x.values.length := by
      apply initial pc.1 (show V X.values 0 _ < V X.values 0 _ by rw [d,g.2];decide)
      intro i hi li
      change V X.values 0 _ ≤ V X.values 0 _
      rw [d,show V X.values 0 i = V b.values 0 i from (pref_row bp 0 li).1]
      change 6 ≤ b.values[i]?.getD 0
      have l' := li
      rw [show b.values = _ from c,stem,List.length_append,List.length_append,List.length_singleton,
        List.length_replicate] at l'
      rw [show b.values = _ from c,stem,← List.append_assoc,List.getElem?_append_right (by simp;omega),
        List.length_append,List.length_singleton,List.getElem?_replicate_of_lt (by omega)]
      exact le_rfl
    have hl : b.values.length < X.values.length := (put_at_node f).1.trans_le pre.length_le
    have d1 : V X.values 1 b.values.length = 2 := by rw [step (r:=0) hl,p];simp [d,g.2]
    have w := w_large (pc.1.trans hl) g.1 g.2 le_rfl
    have hb := h.1
    have hi := pc.1
    have w' : W X 0 1 0 b.values.length = 9 := by
      rw [W_step (by omega) p,inc_low (by omega) (by omega),d1,w]
    rw [show u.values.length = b.values.length+1 by simp [show u.values = _ from f],block_more,w',
      ih c bp,stem_step,List.append_assoc]

theorem row_label (h : Price.High x.values 4) (e : Put x (stem 4 j) u) (f : Put u (shift 4 q) v)
    (pre : v.values <+: X.values) (i : Nat) (hi : i < q.values.length) :
    W X 0 1 0 (u.values.length+i) = V q.values 0 i + 7 ∧
      ¬ LocalFreeze.High X 0 1 (u.values.length+i) := by
  have a := row_at e
  have fu := (Put_pre f).trans pre
  have up := a.1
  have d := row_root h e fu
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

theorem row_block_tag (h : Price.High x.values 4) (e : Put x (stem 4 j) u) (f : Put u (shift 4 q) v)
    (pre : v.values <+: X.values) :
    block X v.values.length 0 1 0 = block X x.values.length 0 1 0 ++ row 7 j q := by
  have anc := (Put_pre f).trans pre
  have step : block X v.values.length 0 1 0 = block X u.values.length 0 1 0 ++ shift 7 q := by
    unfold block
    rw [put_len f,Nat.sub_zero,Nat.sub_zero,List.range_add,List.map_append,List.map_map]
    congr 1
    apply seq_ext (by simp [shift])
    intro j hj
    rw [List.length_map,List.length_range] at hj
    rw [List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some,Function.comp_apply,
      Nat.zero_add,(row_label h e f pre j hj).1,base,shift,List.getElem?_map,List.getElem?_eq_getElem hj]
    rfl
  rw [step,rows_block h e anc,List.append_assoc];rfl

theorem Rows.block_eq (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) (hs : Base s)
    (b : Rows k p s x y l r o) (pref : [1,k,k+2,k,4] <+: X.values) (pre : x.values <+: X.values) :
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
    rw [row_block_tag (b.bases (high_base hk hp) hs).1 h f pre,ih ((Put_pre e).trans pre),List.append_assoc]

theorem Rows.four_prefix (b : Rows k p s x y l r o) (e : Put x [4] X) :
    p.values ++ [4] <+: X.values := by
  induction b generalizing X with
  | nil => exact ⟨[],by rw [show X.values = _ from e,List.append_nil]⟩
  | snoc _ f _ _ _ _ ih =>
    obtain ⟨u,eu,fu⟩ := split_put f
    obtain ⟨w,l,r⟩ := split_put eu
    exact (ih l).trans ((Put_pre r).trans ((Put_pre fu).trans (Put_pre e)))

theorem Rows.formula (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) (hs : Base s)
    (b : Rows k p s x y l r o) (e : Put x [4] X) :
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

end ZeroY.IBMS.Next
