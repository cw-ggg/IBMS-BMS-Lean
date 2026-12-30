import R5IBSevenDeepBlock

/-! 任一深度的高末叶在首个正参数上的来源。 -/
namespace ZeroY.IBMS.Seven.Deep
open Tree Gap Lift Forest Price RankBridge More LocalFreeze Generic
set_option autoImplicit false
variable {p s H X Y T U A B E Z : Expr} {a b i j y d : Nat} {l r u v f g h : Sequence}

theorem Focus.up (q : Focus a b l r) (high : Price.High p.values 4) (e : Put p l X) : ∃ i, Up X a b i := by
  induction q generalizing X with
  | root =>
    obtain rfl : X = p := Expr.ext (by simpa [Put] using e)
    exact ⟨_,.inl ⟨rfl,rfl,rfl,high⟩⟩
  | step _ c ih =>
    obtain ⟨T,pt,tx⟩ := split_put e
    obtain ⟨U,pu,ut⟩ := split_put pt
    obtain ⟨i,m⟩ := ih pu
    exact ⟨_,.inr (m.next c ut tx)⟩

theorem Focus.left (q : Focus a b l r) (c : Wood a b u f) (high : Price.High p.values 4)
    (e : Put p (l ++ u) T) (x : Put T [a+3] X) : Slope X (a+3) T.values.length 0 3 ∧
      ∀ {Z : Expr}, X.values <+: Z.values → W Z 0 1 0 T.values.length = b+4 := by
  obtain ⟨U,pu,ut⟩ := split_put e
  obtain ⟨_,e⟩ := q.up high pu
  exact e.next c ut x

theorem Focus.right (q : Focus a b l r) (c : Wood a b u f) (bs : Base s)
    (e : Put s ([3] ++ h) A) (high : ∀ i ∈ h, 7 ≤ i) (g : Put A (r ++ f) T) (x : Put T [b+4] X) :
    Slope X (b+4) T.values.length s.values.length 4 := by
  induction q generalizing T X u f with
  | root =>
    apply rootRight bs (l:=h ++ ([] ++ f)) _ _ x
    · rw [←List.append_assoc];exact put_join e g
    simpa using (show ∀ i ∈ h ++ f, 7 ≤ i from fun _ a => (List.mem_append.mp a).elim (high _) (c.high.2 _))
  | step _ k ih =>
    obtain ⟨U,au,ut⟩ := split_put g
    obtain ⟨B,ab,bu⟩ := split_put au
    exact (ih k ab bu).push ut c.high.2 x (by decide)

theorem Wood.body (c : Wood 1 3 l r) (hp : Header p h) (e : Put p l T) (ne : l ≠ [])
    (pre : T.values <+: X.values) : block X T.values.length 0 1 0 = [3] ++ (h ++ r) := by
  have p4 : p.values ++ [4] <+: X.values := by
    obtain ⟨w,eq⟩ := c.first ne
    exact List.IsPrefix.trans ⟨w,by rw [show T.values = _ from e,←eq,List.append_assoc]⟩ pre
  rw [c.blocks (.inl ⟨rfl,rfl,rfl,hp.high⟩ : Up p 1 3 0) e pre,hp.init p4,List.append_assoc]

theorem at_shift (hi : Price.High X.values 4) (j : Nat) (v : V X.values 0 i = a) (pos : 1 ≤ a)
    (hj : j < X.values.length) : W X 0 1 i j = W X 0 1 0 j + (a-1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases Nat.eq_zero_or_pos j with rfl|gt
    · rw [W_root,v,w_zero hi.1];omega
    cases e : P X.values 0 j with
    | none =>
      have v : V X.values 0 j = 1 := (none_iff X.legal hj).mp e
      have u : 4 ≤ V X.values 0 j := hi.2 j gt hj;omega
    | some k =>
      have := left _ _ e
      rw [W_step gt e,W_step (b:=0) gt e,ih k this (by omega)];omega

theorem origin (q : Focus a b l r) (c : Wood a b u f) (k : Wood (a+3) (b+4) v g)
    (hp : Header p h) (e : Put p (l ++ u) T) (x : Put T [a+3] A) (z : Put A v U) (x' : Put U [a+3+3] X) :
    ∃ D, Put U (add (a+3-1) ([3] ++ (h ++ (r ++ f ++ [b+4] ++ g)) ++ [b+4+4])) D ∧
      ∀ m, I X (m+1) = expandY D m := by
  obtain ⟨left,w⟩ := q.left c hp.high e x
  have pre := (Put_pre z).trans (Put_pre x')
  have par := (stem_parent left.stem (by omega : a+3+2 ≤ a+3+3) (by omega) z k.high.1 x' (List.prefix_refl _)).1
  obtain ⟨one,val⟩ := (left.push z k.high.1 x' (by decide)).rise (List.prefix_refl _)
  have v0 (t : Nat) : V X.values t 0 = 1 := StrictPath.V_zero X _ (by have := valid par;omega)
  have two : V X.values 2 U.values.length = 2 := by rw [step (r:=1) (valid par),one];simp [val,v0]
  have site : Site X U.values.length 0 1 :=
    ⟨by simp [show X.values = _ from x'],one,keep one (by rw [two,v0];decide),v0 1,val⟩
  have body := (q.step c).close k
  have pu := put_join (put_join e x) z
  have hU := body.header hp pu
  have hx := Layers.high_after hU.high x' (by simp)
  have add_val := head_val x pre
  have eq (j : Nat) (hj : j < X.values.length) := at_shift hx j add_val (by omega) hj
  have bl : block X U.values.length 0 1 T.values.length = add (a+3-1) ([3] ++ (h ++ (r ++ f ++ [b+4] ++ g))) := by
    rw [←body.body hp pu (by simp) (Put_pre x')]
    simp only [block,add,List.map_map,Function.comp_def,Nat.sub_zero,Nat.zero_add]
    exact List.map_congr_left (fun _ h => eq _ ((List.mem_range.mp h).trans_le (Put_pre x').length_le))
  refine ⟨D site T.values.length,?_,LocalFreeze.identity site par⟩
  have cut : X.values.take U.values.length = U.values := by rw [show X.values = _ from x',List.take_left]
  rw [Put,D];dsimp only
  rw [cut,bl,eq _ ((Gap.left _ _ par).trans (valid par)),w pre,add_join _ _ [b+4+4],List.append_assoc]
  simp [add];omega

end ZeroY.IBMS.Seven.Deep
