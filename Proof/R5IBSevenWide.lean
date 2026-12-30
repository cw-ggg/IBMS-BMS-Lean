import R5IBSevenPanel

/-! 非空低入口下大边差的统一付款。辅助串只须给定首列和 Ready。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {A B X Y D C E G s H T U : Expr} {a b i j k c h w r d m n u : Nat} {l v t : Sequence}

theorem rebuild_any (bh : Base H) (bs : Base s) (front : Front Match k 1 H s T U)
    (L : Put T [k] E) (R : Put U [k] Y) (wide : Wide k T)
    (f : Ready D (expandY E (m+1))) (pre : T.values ++ [k-1] <+: D.values) :
    ∃ Z, Pair (Old U) H s D Z ∧ (Subgraph D (expandY E (m+1)) → Subgraph Z (expandY Y (m+1))) := by
  obtain ⟨u,v,lu,rv,g⟩ := wide_body bh bs front L R wide empty_pair m
  obtain ⟨_,_,_,ev⟩ := front.parts'
  have pos := bs.1.trans_le (show s.values <+: U.values from ⟨_,ev.symm⟩).length_le
  have stem := wide_stem (stem_base bh) front wide lu
  have ne : 1 < k-1 := by obtain ⟨_,_,gt⟩ := wide;omega
  obtain ⟨Z,proof⟩ := f.parallel g stem (List.prefix_refl _) ne ⟨_,Eq.symm rv⟩ pos
  have p : u.values <+: D.values := by rwa [show u.values = _ from lu]
  have eq : sectionAt D u = u := Expr.ext (List.prefix_iff_eq_take.mp p).symm
  have vd : V D.values 0 T.values.length = k-1 := head_val lu p
  have endeq : sectionAt D (expandY E (m+1)) = D := by
    apply Expr.ext
    change D.values.take _ = _
    rw [← f.len,List.take_length]
  unfold panelAt at proof
  rw [vd,eq,endeq] at proof
  have q := parallel_front (mark_old front) (start_base bh) wide
    ⟨empty_pair,ordinary.path_prefix List.nil_prefix⟩ lu rv proof
  exact ⟨Z,q.both.1,aligned bh bs q⟩

theorem Hang.wide (x : Hang A X a i (l ++ [d])) (e : Hang B E b j (l ++ [d]))
    (ha : 3 ≤ a) (hb : 3 ≤ b) (bh : Base H) (bs : Base s) (base : Down X B)
    (front : Front Match (d+b) 1 H s T U) (L : Put T [d+b] E) (R : Put U [d+b] Y)
    (wide : Wide (d+b) T) (m : Nat) :
    ∃ t D Z, Hang A (I X (m+1)) a i t ∧ Hang B D b j t ∧
      Pair Match H s D Z ∧ Normalization.rank Z < Normalization.rank Y := by
  obtain ⟨tie,gap⟩ := front_tied bh bs front L R wide
  obtain ⟨h,c,w,se⟩ := e.inner gap
  have sx := e.site x se
  have vis : Visible E 0 (B.values.length+c) := by
    have q := tie.visible.anc (r:=h) (.single (expansionSite_parent se.site))
    have forget {d} (v : Visible E H.values.length d) : Visible E 0 d := by
      induction v with
      | base p => exact .base p
      | child _ _ p gap r ih => exact .child ih (Nat.zero_le _) p gap r
    exact forget q
  obtain ⟨t,D,tx,te,pre,f,graph⟩ := x.square e sx vis m
  obtain ⟨v,rfl⟩ := x.first sx tx pre
  have t := e.front L
  have pos := x.pos
  have dp : D.values = T.values ++ [d+b-1] ++ add b v := by
    rw [show D.values = _ from te.put,show T.values = _ from t.put,add_join]
    simp [add,show d-1+b = d+b-1 by omega]
  obtain ⟨Z,pair,pay⟩ := rebuild_any bh bs front L R wide f ⟨_,dp.symm⟩
  refine ⟨_,_,Z,tx,te,relabel pair (fun _ _ h _ => h.1),?_⟩
  rcases I_certificate X (m+1) with sub|path
  · exact lt_of_le_of_lt (R5IBOrder.ordinary_rank_le (pay (graph sub)))
      (Normalization.rank_lt_step (expandY_step (by simp [show Y.values = _ from R]) _))
  have high : Above T D := by
    have pre : T.values <+: D.values := ⟨[d+b-1] ++ add b v,by rw [dp,List.append_assoc]⟩
    refine ⟨lt_of_le_of_ne (prefix_values_le pre) (fun q => ?_),?_⟩
    · have := congrArg List.length q;rw [dp] at this;simp at this
    intro u lo hi
    exact (te.base hb).2 u ((t.base hb).1.trans_le lo) hi
  exact ordinary.rank_lt_path (transport bh front L R high pair (local_steps bh bs) (x.path e ha hb tx te base path))

end ZeroY.IBMS.Seven
