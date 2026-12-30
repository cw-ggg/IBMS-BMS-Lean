import R5IBSevenIterate

/-! 任意个已处理的 (4,7) 后再接一对的统一接口。 -/
namespace ZeroY.IBMS.Seven.Generic
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {p s H A B E X Y T U : Expr} {k i j d a b : Nat} {l r h : Sequence}

def profile (k i : Nat) := [k+3,k+5,k+3] ++ Next.repeatSeq [7,11] i
def target (k i : Nat) := head k ++ Next.repeatSeq [7,11] i ++ [7,9,k+9,k+11,k+9] ++
  Next.repeatSeq [13,17] (i+1)

theorem target_eq (i : Nat) :
    target k i = [3] ++ profile k i ++ [7] ++ add 7 (startTail (profile k i)) := by
  have eq : add 7 ((Next.repeatSeq [7,11] i).map (·-1)) = Next.repeatSeq [13,17] i := by
    rw [show (Next.repeatSeq [7,11] i).map (·-1) = Next.repeatSeq [6,10] i by
      simp [Next.repeatSeq,List.map_flatMap],add_repeat];rfl
  have t := eq
  unfold add at t
  rw [target,Next.repeat_step [13,17]]
  simp only [startTail,profile,List.map_append,add,List.map_cons,List.map_nil,t]
  simp [head,List.append_assoc]

theorem paired (g : Grove Match a b A B T U) (gap : a+2 ≤ b) (small : 1 < a)
    (ex : Put T (Next.repeatSeq [b,b+4] i) X) (ey : Put U (Next.repeatSeq [b,b+4] i) Y) :
    Grove Match a b A B X Y := by
  induction i generalizing X Y with
  | zero =>
    obtain rfl : X = T := Expr.ext (by simpa [Put,Next.repeatSeq] using ex)
    obtain rfl : Y = U := Expr.ext (by simpa [Put,Next.repeatSeq] using ey)
    exact g
  | succ i ih =>
    rw [Next.repeat_step] at ex ey
    obtain ⟨x,tx,xx⟩ := split_put ex
    obtain ⟨y,uy,yy⟩ := split_put ey
    obtain ⟨v,xv,vx⟩ := split_put (l:=[b]) (u:=[b+4]) xx
    obtain ⟨w,yw,wy⟩ := split_put (l:=[b]) (u:=[b+4]) yy
    exact .snoc gap le_rfl (by omega) (ih tx uy) xv yw
      (leaf empty_pair (by omega) (Nat.zero_le _) (by omega) .nil vx wy) empty_pair
      (by simp [Put,shift,Expr.empty]) (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)

theorem fronts (hk : 5 ≤ k) (put : Put s (target k i) X) :
    ∃ u, Front Match 17 1 s s u u ∧ Put u [17] X ∧ Wide 17 u := by
  rw [target,Next.repeat_step [13,17],← List.append_assoc] at put
  obtain ⟨v,hv,vc⟩ := split_put put
  obtain ⟨u,vu,ux⟩ := split_put (l:=[13]) (u:=[17]) vc
  obtain ⟨j,sj,jv⟩ := split_put hv
  obtain ⟨a,sa,aj⟩ := split_put sj
  obtain ⟨z,sz,za⟩ := split_put sa
  obtain ⟨b,ab,bj⟩ := split_put (l:=[7]) (u:=[9,k+9,k+11,k+9]) aj
  obtain ⟨c,bc,cj⟩ := split_put (l:=[9]) (u:=[k+9,k+11,k+9]) bj
  obtain ⟨w,cw,wj⟩ := split_last (l:=[k+9,k+11]) (k:=k+9) cj
  obtain ⟨d,cd,dw⟩ := split_last (l:=[k+9]) (k:=k+11) cw
  have ga : Grove Match (k+9) 0 d d w w := leaf empty_pair le_rfl (Nat.zero_le _) (by omega) .nil dw dw
  have gb : Grove Match 9 (k+9) c c w w :=
    .snoc (by omega) le_rfl (by omega) .nil cd cd ga empty_pair (by simp [Put,shift,Expr.empty])
      (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)
  have gc : Grove Match 9 13 c c j j := leaf empty_pair (by omega) (by omega) (by omega) gb wj wj
  have tip : Front Match 17 9 c c u u := .branch (by decide) (by decide)
    (paired gc (by decide) (by decide) jv jv) vu vu (.tip (by decide) (by decide) .nil)
  obtain ⟨e,f,se,sf,g⟩ := canopy (by omega) sz sz
  refine ⟨u,.branch le_rfl (by simp) .nil se sf (.branch (by decide) (by decide)
    (paired g (by decide) (by decide) za za) ab ab (.branch le_rfl (by decide) .nil bc bc tip)),ux,?_⟩
  exact ⟨13,back_eq (u:=v.values) (v:=[]) (by simpa using show u.values = _ from vu) (by decide) (by simp),by decide⟩

theorem charge (hk : 5 ≤ k) (b : Header p (profile k i)) (px : Put p [4,7] X)
    (gx : IGenerated X) (bs : Base s) (put : Put s (target k i) Y) (cost : rank p ≤ Normalization.rank s) :
    rank X ≤ Normalization.rank Y := by
  obtain ⟨D,hd,eq⟩ := b.origin px
  obtain ⟨u,f,uy,wide⟩ := fronts hk put
  obtain ⟨_,gap⟩ := front_tied bs bs f uy uy wide
  rw [target_eq] at put
  obtain ⟨A,pa,ad⟩ := split_put hd
  obtain ⟨B,sb,by'⟩ := split_put put
  obtain ⟨z,sz,zb⟩ := split_put sb
  have x : Hang A D 4 p.values.length (startTail (profile k i)) :=
    ⟨stemFour b.high pa,ad,b.entry,by simp [show A.values = _ from pa]⟩
  have y : Hang B Y 7 z.values.length (startTail (profile k i)) :=
    ⟨stemSeven bs sz b.floor zb,by',b.entry,by simp [show B.values = _ from zb]⟩
  let r := [2] ++ (profile k i).map (·-1) ++ [6]
  have last : startTail (profile k i) = r ++ [10] := by simp [r,startTail]
  rw [last] at x y
  obtain ⟨h,c,w,sy⟩ := y.inner gap
  have pos := bs.1.trans_le (Put_pre put).length_le
  apply by_positive
  intro m
  refine lt_of_le_of_lt (compare b.floor b bs cost ?_ (.expand gx _))
    (Normalization.rank_lt_step (expandY_step pos m))
  rw [eq m]
  cases m with
  | zero =>
    have pair := (f.cases_leaf empty_pair bs bs uy uy).1
    rw [← zero_put uy] at pair
    exact Raised.init bs x.drop.low (put_join pa x.drop.put) (put_join sb y.drop.put) pair
  | succ m =>
    obtain ⟨l,dx,dy,_⟩ := x.copy y (y.site x sy) m
    exact Raised.init bs dx.low (put_join pa dx.put) (put_join sb dy.put) (wide_pair bs bs f uy uy wide empty_pair m)

end ZeroY.IBMS.Seven.Generic
