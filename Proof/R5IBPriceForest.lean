import R5IBPriceInduction
namespace ZeroY.IBMS.Price
open Tree RankBridge Relation Lift
set_option autoImplicit false

variable {k : Nat} {p s x y T U : Expr} {R : Expr → Expr → Prop}

theorem leaf {a lo b : Nat} (empty : R Expr.empty Expr.empty)
    (gap : a+2 ≤ b) (bd : lo ≤ b) (root : a = 1 → b = 3) (prev : Grove R a b p s T U)
    (left : Put T [b] x) (right : Put U [b] y) : Grove R a lo p s x y :=
  .snoc gap bd root prev left right .nil empty (by simp [Put,shift,Expr.empty])
    (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)

theorem split_last {k : Nat} {l : Sequence} (e : x.values = p.values ++ (l ++ [k])) :
    ∃ u : Expr, u.values = p.values ++ l ∧ Put u [k] x := by
  rw [← List.append_assoc] at e
  let u := x.take (p.values ++ l).length
  have h : u.values = p.values ++ l := by change x.values.take _ = _; rw [e,List.take_left]
  exact ⟨u,h,by rw [Put,h,e]⟩

theorem z_front (hk : 4 ≤ k) (empty : R Expr.empty Expr.empty)
    (hx : x.values = p.values ++ Z k 2) (hy : y.values = s.values ++ Z k 2) :
    ∃ T U, Front R 7 1 p s T U ∧ Put T [7] x ∧ Put U [7] y ∧ Wide 7 T := by
  obtain ⟨T,hT,l⟩ := split_last (k:=7) (l:=[3,k+3,k+2+3,k+3]) hx
  obtain ⟨U,hU,r⟩ := split_last (k:=7) (l:=[3,k+3,k+2+3,k+3]) hy
  have hw : Wide 7 T := ⟨3,back_eq (u:=p.values) (v:=[k+3,k+2+3,k+3])
    (by simp [hT]) (by decide) (by simp; omega),by decide⟩
  obtain ⟨a,ha,la⟩ := split_last (k:=k+3) (l:=[3,k+3,k+2+3]) hT
  obtain ⟨b,hb,rb⟩ := split_last (k:=k+3) (l:=[3,k+3,k+2+3]) hU
  obtain ⟨c,hc,lc⟩ := split_last (k:=k+2+3) (l:=[3,k+3]) ha
  obtain ⟨d,hd,rd⟩ := split_last (k:=k+2+3) (l:=[3,k+3]) hb
  obtain ⟨e,he,le⟩ := split_last (k:=k+3) (l:=[3]) hc
  obtain ⟨f,hf,rf⟩ := split_last (k:=k+3) (l:=[3]) hd
  have kids : Grove R (k+3) 0 c d a b :=
    leaf empty (by omega) (Nat.zero_le _) (by omega) .nil lc rd
  have prev : Grove R 3 (k+3) e f a b :=
    .snoc (by omega) le_rfl (by omega) .nil le rf kids empty (by simp [Put,shift,Expr.empty])
      (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)
  have g : Grove R 3 7 e f T U := leaf empty (by omega) (by omega) (by omega) prev la rb
  exact ⟨T,U,.branch le_rfl (fun _ => rfl) .nil he hf (.tip (by decide) (by omega) g),l,r,hw⟩

theorem z_pair (hk : 4 ≤ k) (hp : Base p) (hs : Base s) (empty : R Expr.empty Expr.empty)
    (hx : x.values = p.values ++ Z k 2) (hy : y.values = s.values ++ Z k 2) :
    Pair R p s (expandY x 0) (expandY y 0) := by
  obtain ⟨T,U,f,l,r,_⟩ := z_front hk empty hx hy
  rw [zero_put l,zero_put r]
  exact (f.cases_leaf empty hp hs l r).1
end ZeroY.IBMS.Price
