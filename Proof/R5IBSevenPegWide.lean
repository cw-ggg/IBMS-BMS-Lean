import R5IBSevenPegPanel

/-! 非空低入口下大边差的统一付款。辅助串只须给定首列和 Ready。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {A B X Y D C E G s H T U : Expr} {a b i j k c h w r d m n u : Nat} {l v t r' : Sequence}

theorem Sprig.wide (x : Sprig A X a i (l ++ [d])) (e : Sprig B E b j (l ++ [d]))
    (ha : 3 ≤ a) (hb : 3 ≤ b) (bh : Base H) (bs : Base s) (base : Down X B)
    (front : Front Match (d+b) 1 H s T U) (L : Put T [d+b] E) (R : Put U [d+b] Y)
    (wide : Wide (d+b) T) (m : Nat) :
    ∃ t D Z, Sprig A (I X (m+1)) a i t ∧ Sprig B D b j t ∧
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


theorem Sprig.two (x : Sprig A X a i (r' ++ [d])) (e : Sprig B E b j (r' ++ [d])) (ha : 3 ≤ a)
    (front : Front Match (d+b) 1 H s T U) (bh : Base H) (L : Put T [d+b] E)
    (small : ¬ Wide (d+b) T) : 2 ≤ d ∧ Room (d-2+a) (expandY X 0) X := by
  obtain ⟨par,val⟩ := front_low front (stem_base bh) L small
  rw [(e.front L).len] at par val
  have hd : 2 ≤ d := by
    obtain ⟨u,p,hu⟩ := e.parent (d:=r'.length) (by simp)
    rw [step (r:=0) (target_lt p),p,e.last] at val
    change d+b - V E.values 0 u = 2 at val
    rcases hu.eq_or_lt with rfl|lt
    · rw [e.root] at val;omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (e.past (by simp) p lt)
    have := left _ _ p
    rw [e.val (by simp;omega)] at val;omega
  refine ⟨hd,x.room ha hd ?_⟩
  rw [e.edge_eq x (by simp) (by decide),par];simp [offsetMap]

end ZeroY.IBMS.Seven
