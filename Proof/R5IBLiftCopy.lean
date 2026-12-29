import R5IBLiftRoute
import R5IBTreeShift

/-! 重复已完成的兄弟子树时，各内部标签可删回第一份。 -/
namespace ZeroY.IBMS.Lift
open Tree RankBridge
set_option autoImplicit false
variable {R : Expr → Expr → Prop} {a b lo n : Nat} {p s X Y p' s' X' Y' : Expr} {l r : Sequence}

private theorem slice {q : Expr} {u v : Sequence} (h : q.values = u ++ v) :
    ∃ t : Expr, t.values = u := ⟨q.take u.length,by change q.values.take _ = _; rw [h,List.take_left]⟩

theorem lower (g : Grove R a lo p s X Y) (le : n ≤ lo) : Grove R a n p s X Y := by
  cases g with
  | nil => exact .nil
  | snoc gap bd root prev x y kids pr el er reach =>
    exact .snoc gap (le.trans bd) root prev x y kids pr el er reach

theorem copy (g : Grove R a lo p s X Y) (hx : X.values = p.values ++ l)
    (hy : Y.values = s.values ++ r) (xl : X'.values = p'.values ++ l)
    (yr : Y'.values = s'.values ++ r) (earlier : Y.values <+: s'.values) : Grove R a lo p' s' X' Y' := by
  induction g generalizing l r p' s' X' Y' with
  | nil =>
    have el : l = [] := by simpa using hx.symm
    have er : r = [] := by simpa using hy.symm
    obtain rfl : X' = p' := Expr.ext (by simp [xl,el])
    obtain rfl : Y' = s' := Expr.ext (by simp [yr,er])
    exact .nil
  | @snoc a lo b p s x y u v w z q t X Y gap bd root prev left right kids pr el er reach ih₁ ih₂ =>
    obtain ⟨l₁,r₁,ex,ey,_⟩ := parts prev
    obtain ⟨l₂,r₂,ew,ez,_⟩ := parts kids
    unfold Put at el er left right
    rw [el,ew,left,ex] at hx
    rw [er,ez,right,ey] at hy
    simp only [List.append_assoc,List.append_right_inj] at hx hy
    rw [← hx,← List.append_assoc,← List.append_assoc,← List.append_assoc] at xl
    rw [← hy,← List.append_assoc,← List.append_assoc,← List.append_assoc] at yr
    obtain ⟨w',hw⟩ := slice xl
    obtain ⟨u',hu⟩ := slice hw
    obtain ⟨x',xx⟩ := slice hu
    obtain ⟨z',hz⟩ := slice yr
    obtain ⟨v',hv⟩ := slice hz
    obtain ⟨y',yy⟩ := slice hv
    rw [← hw] at xl; rw [← hu] at hw; rw [← xx] at hu
    rw [← hz] at yr; rw [← hv] at hz; rw [← yy] at hv
    have py : y.values <+: Y.values := by
      rw [er,ez,right]; simp only [List.append_assoc]; exact List.prefix_append ..
    have pz : z.values <+: Y.values := by rw [er]; exact List.prefix_append ..
    have pv : s'.values <+: v'.values := by rw [hv,yy,List.append_assoc]; exact List.prefix_append ..
    have py' : s'.values <+: Y'.values := by
      rw [yr,hz,hv,yy]; simp only [List.append_assoc]; exact List.prefix_append ..
    exact .snoc gap bd root (ih₁ ex ey xx yy (py.trans earlier)) hu hv
      (ih₂ ew ez hw hz (pz.trans (earlier.trans pv))) pr xl yr
      (reach.trans (ordinary.path_prefix (earlier.trans py')))

theorem repeat_node {x y u v w z q t : Expr} (gap : a+2 ≤ b) (root : a = 1 → b = 3)
    (prev : Grove R a b p s x y) (left : Put x [b] u) (right : Put y [b] v)
    (kids : Grove R b 0 u v w z) (pr : R q t) (el : Put w (shift b q) X)
    (er : Put z (shift b t) Y) (reach : Down t Y) (hl : w.values = u.values ++ l)
    (hr : z.values = v.values ++ r)
    (xl : X'.values = X.values ++ (List.range n).flatMap (fun _ => [b] ++ l ++ shift b q))
    (yr : Y'.values = Y.values ++ (List.range n).flatMap (fun _ => [b] ++ r ++ shift b t)) :
    Grove R a b p s X' Y' := by
  induction n generalizing X' Y' with
  | zero =>
    have xx : X' = X := Expr.ext (by simpa using xl)
    have yy : Y' = Y := Expr.ext (by simpa using yr)
    rw [xx,yy]
    exact .snoc gap le_rfl root prev left right kids pr el er reach
  | succ n ih =>
    have early : Y.values <+: Y'.values := ⟨_,yr.symm⟩
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc] at xl yr
    obtain ⟨x',xx⟩ := slice xl
    obtain ⟨y',yy⟩ := slice yr
    have mid := ih xx yy
    rw [← xx,← List.append_assoc,← List.append_assoc] at xl
    rw [← yy,← List.append_assoc,← List.append_assoc] at yr
    obtain ⟨w',hw⟩ := slice xl
    obtain ⟨u',hu⟩ := slice hw
    obtain ⟨z',hz⟩ := slice yr
    obtain ⟨v',hv⟩ := slice hz
    rw [← hw] at xl; rw [← hu] at hw
    rw [← hz] at yr; rw [← hv] at hz
    have seen : z.values <+: v'.values := by
      have h₁ : z.values <+: Y.values := ⟨_,Eq.symm er⟩
      have h₂ : Y.values <+: y'.values := ⟨_,yy.symm⟩
      exact (h₁.trans h₂).trans ⟨[b],hv.symm⟩
    exact .snoc gap le_rfl root mid hu hv (copy kids hl hr hw hz seen) pr xl yr
      (reach.trans (ordinary.path_prefix early))

end ZeroY.IBMS.Lift
