import R5IBSevenLayersSource

/-! 整棵可见树平移，已写标签可经新底串删回其原位置。 -/
namespace ZeroY.IBMS.Seven.Layers
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {p s X Y T U A B E H : Expr} {a b d j lo : Nat} {l r u v : Sequence}

theorem translate (g : Grove Match a lo p s X Y) (hx : Put p l X) (hy : Put s r Y)
    (xl : Put A (add d l) T) (yr : Put B (add d r) U) (earlier : Y.values <+: B.values)
    (pos : 1 < a) : Grove Match (a+d) (lo+d) A B T U := by
  induction g generalizing l r A B T U with
  | nil =>
    have el : l = [] := by simpa using Eq.symm hx
    have er : r = [] := by simpa using Eq.symm hy
    obtain rfl : T = A := Expr.ext (by simp [show T.values = _ from xl,el,add])
    obtain rfl : U = B := Expr.ext (by simp [show U.values = _ from yr,er,add])
    exact .nil
  | @snoc a lo b p s x y u v w z q t X Y gap bd root prev left right kids pr el er reach ih₁ ih₂ =>
    obtain ⟨l₁,r₁,ex,ey,_⟩ := parts prev
    obtain ⟨l₂,r₂,ew,ez,_⟩ := parts kids
    unfold Put at el er left right hx hy
    rw [el,ew,left,ex] at hx
    rw [er,ez,right,ey] at hy
    simp only [List.append_assoc,List.append_right_inj] at hx hy
    rw [←hx,←List.append_assoc,←List.append_assoc,add_join,add_join,add_join,add_shift] at xl
    rw [←hy,←List.append_assoc,←List.append_assoc,add_join,add_join,add_join,add_shift] at yr
    obtain ⟨w',hw,tw⟩ := split_put xl
    obtain ⟨u',hu,wu⟩ := split_put hw
    obtain ⟨x',xx,xu⟩ := split_put hu
    obtain ⟨z',hz,uz⟩ := split_put yr
    obtain ⟨v',hv,zv⟩ := split_put hz
    obtain ⟨y',yy,yv⟩ := split_put hv
    have py : y.values <+: Y.values := by
      rw [er,ez,right]; simp only [List.append_assoc]; exact List.prefix_append ..
    have pz : z.values <+: Y.values := by rw [er]; exact List.prefix_append ..
    have pv : B.values <+: v'.values := Put_pre hv
    exact .snoc (by omega : a+d+2 ≤ b+d) (by omega) (by omega) (ih₁ ex ey xx yy (py.trans earlier) pos) xu yv
      (lower (ih₂ ew ez wu zv (pz.trans (earlier.trans pv)) (by omega)) (Nat.zero_le _)) pr tw uz
      (reach.trans (ordinary.path_prefix (earlier.trans (Put_pre yr))))

theorem copies (h : Put p (List.replicate j b) A) (e : Put s (List.replicate j b) B)
    (gap : a+2 ≤ b) (pos : 1 < a) : Grove Match a b p s A B := by
  induction j generalizing A B with
  | zero =>
    rw [show A = p from Expr.ext (by simpa [Put] using h),show B = s from Expr.ext (by simpa [Put] using e)]
    exact .nil
  | succ j ih =>
    rw [List.replicate_succ'] at h e
    obtain ⟨x,px,xa⟩ := split_put h
    obtain ⟨y,sy,yb⟩ := split_put e
    exact leaf empty_pair gap le_rfl (by omega) (ih px sy) xa yb

theorem same (g : Grove Match a lo p s X Y) (e : Put p l X) (hi : ∀ i ∈ l, i = b) : Put s l Y := by
  induction g generalizing l with
  | nil =>
    have eq : l = [] := by simpa using Eq.symm e
    simp [eq,Put]
  | @snoc a lo d p s x y u v w z q t X Y gap bd root prev left right kids pr el er reach ih _ =>
    obtain ⟨l₁,r₁,ex,ey,_⟩ := parts prev
    obtain ⟨l₂,r₂,ew,ez,fl⟩ := parts kids
    unfold Put at el er left right e
    rw [el,ew,left,ex] at e
    simp only [List.append_assoc,List.append_right_inj] at e
    subst l
    have db := hi d (by simp)
    have a₂ : l₂ = [] := by
      by_contra ne
      obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ ne
      have h := hi c (by simp [hc])
      have := fl c hc;omega
    have a₃ : shift d q = [] := by
      by_contra ne
      obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ ne
      have h := hi c (by simp [hc])
      have := shift_gt hc;omega
    have et := empty_right pr (by simpa [shift] using a₃)
    have yz := nil_pair kids (Expr.ext (by simp [ew,a₂]))
    have gy := ih ex (fun i h => hi i (by simp [h]))
    simp [Put,er,yz,right,show y.values = _ from gy,shift,et,a₂,show q.values = [] by simpa [shift] using a₃]

theorem cut (g : Grove Match 3 7 p s E Y) (pv : Put p l T) (e : Put T (row 7 11 j) E) :
    ∃ U, Grove Match 3 7 p s T U ∧ Put U (row 7 11 j) Y := by
  cases g with
  | nil => simp [Put,show T.values = _ from pv,row] at e
  | @snoc _ _ b _ _ x y u v w z q t E Y gap bd root prev left right kids pr el er reach =>
    obtain ⟨l₁,r₁,ex,ey,f₁⟩ := parts prev
    obtain ⟨l₂,r₂,ew,ez,f₂⟩ := parts kids
    have eq := show E.values = _ from e
    rw [show E.values = _ from el,ew,show u.values = _ from left,ex,show T.values = _ from pv,row] at eq
    simp only [List.append_assoc,List.append_right_inj] at eq
    have b7 : 7 = b := by
      have m : 7 ∈ l₁ ++ ([b] ++ (l₂ ++ shift b q)) := by rw [eq];simp
      simp only [List.mem_append,List.mem_singleton] at m
      rcases m with h|h|h|h
      · have := f₁ _ h;omega
      · exact h
      · have := f₂ _ h;omega
      have := shift_gt h;omega
    subst b
    have h₁ : ∀ i ∈ l₂ ++ shift 7 q, 7 < i := by
      intro i h;rcases List.mem_append.mp h with m|m
      · have := f₂ i m;omega
      exact shift_gt m
    have h₂ : ∀ i ∈ List.replicate j 11, 7 < i := by simp [List.mem_replicate]
    have ll : l₁ = l := by
      rcases List.append_eq_append_iff.mp eq with ⟨f,ef,eg⟩|⟨f,ef,eg⟩
      · cases f with
        | nil => simpa using ef.symm
        | cons d f =>
          have e : l₂ ++ shift 7 q = f ++ 7 :: List.replicate j 11 := (List.cons.inj eg).2
          exact (Nat.lt_irrefl 7 (h₁ _ (by rw [e];simp))).elim
      · cases f with
        | nil => simpa using ef
        | cons d f =>
          have e : List.replicate j 11 = f ++ 7 :: (l₂ ++ shift 7 q) := (List.cons.inj eg).2
          exact (Nat.lt_irrefl 7 (h₂ _ (by rw [e];simp))).elim
    subst l₁
    have endeq : l₂ ++ shift 7 q = List.replicate j 11 := List.cons.inj (List.append_cancel_left eq) |>.2
    have empty : q.values = [] := by
      by_contra ne
      obtain ⟨r,h⟩ := shift_first 7 ne
      have m : 8 ∈ List.replicate j 11 := by rw [←endeq,h];simp
      simp [List.mem_replicate] at m
    have f : l₂ = List.replicate j 11 := by simpa [shift,empty] using endeq
    have ey' := same (b:=11) kids ew (by simp [f,List.mem_replicate])
    obtain rfl : x = T := Expr.ext (ex.trans (Eq.symm pv))
    exact ⟨y,prev,by simp [Put,show Y.values = _ from er,show z.values = _ from ey',
      show v.values = _ from right,f,shift,empty_right pr empty,row]⟩

end ZeroY.IBMS.Seven.Layers
