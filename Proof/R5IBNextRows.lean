import R5IBNextInterval

/-! 每个根 4 可以带任意多个差 2 的叶 6。按叶数递减排列，相同叶数的相邻标签沿普通后裔链排列。 -/
namespace ZeroY.IBMS.Next
open Tree Price RankBridge More Lift
set_option autoImplicit false
variable {p s x y X Y z u v q t : Expr} {k a j i : Nat} {o : Option (Nat × Expr)} {l r : Sequence}

def stem (a j : Nat) := [a] ++ List.replicate j (a+2)
def row (a j : Nat) (t : Expr) := stem a j ++ shift a t
def wing (k j : Nat) := crown k ++ List.replicate j 5
def followsRow (o : Option (Nat × Expr)) (j : Nat) (t : Expr) : Prop :=
  ∀ i b, o = some (i,b) → j < i ∨ (j = i ∧ Down t b)

inductive Rows (k : Nat) (p s : Expr) : Expr → Expr → Sequence → Sequence → Option (Nat × Expr) → Prop
  | nil : Rows k p s p s [] [] none
  | snoc {x y X Y : Expr} {l r : Sequence} {o : Option (Nat × Expr)} {q t : Expr} {j : Nat}
    (prev : Rows k p s x y l r o) (left : Put x (row 4 j q) X) (right : Put y (wing k j ++ shift 3 t) Y)
    (tags : Match q t) (reach : Down t Y) (link : followsRow o j t) :
    Rows k p s X Y (l ++ row 7 j q) (r ++ row 7 j t) (some (j,t))

theorem row_floor (a j : Nat) (q : Expr) : ∀ c ∈ row a j q, a ≤ c := by
  intro c h
  rcases List.mem_append.mp h with h|h
  · simp [stem,List.mem_replicate] at h;omega
  exact (shift_gt h).le

theorem wing_floor (k j : Nat) (t : Expr) : ∀ c ∈ wing k j ++ shift 3 t, 3 ≤ c := by
  intro c h
  rcases List.mem_append.mp h with h|h
  · simp [wing,crown,head,List.mem_replicate] at h;omega
  exact (shift_gt h).le

theorem Rows.bases (b : Rows k p s x y l r o) (hp : Price.High p.values 4) (hs : Base s) :
    Price.High x.values 4 ∧ Base y := by
  induction b with
  | nil => exact ⟨hp,hs⟩
  | @snoc x y X Y _ _ _ q t j _ e f _ _ _ ih =>
    refine ⟨⟨?_,?_⟩,put_base ih.2 f (wing_floor k j t)⟩
    · exact ih.1.1.trans_le (Put_pre e).length_le
    intro j hj hl
    rw [show X.values = _ from e,List.length_append] at hl
    rw [show X.values = _ from e]
    rcases lt_or_ge j x.values.length with lt|ge
    · rw [List.getElem?_append_left lt]; exact ih.1.2 j hj lt
    rw [List.getElem?_append_right ge,List.getElem?_eq_getElem (by omega),Option.getD_some]
    exact row_floor 4 _ q _ (List.getElem_mem _)

theorem Rows.sevens (b : Rows k p s x y l r o) : ∀ c ∈ l, 7 ≤ c := by
  induction b with
  | nil => simp
  | snoc _ _ _ _ _ _ ih =>
    intro c h; exact (List.mem_append.mp h).elim (ih c) (row_floor _ _ _ c)

theorem Rows.left_prefix (b : Rows k p s x y l r o) : p.values <+: x.values := by
  induction b with
  | nil => exact List.prefix_refl _
  | snoc _ e _ _ _ _ ih => exact ih.trans (Put_pre e)

def RowPair (k : Nat) (p s x y : Expr) := ∃ l r o, Rows k p s x y l r o

theorem Rows.duplicate (b : Rows k p s x y l r (some (j,t))) (tags : Match q t) (reach : Down t y)
    {n : Nat} (ex : Put x ((List.range n).flatMap (fun _ => row 4 j q)) X)
    (ey : Put y ((List.range n).flatMap (fun _ => wing k j ++ shift 3 t)) Y) :
    ∃ l' r', Rows k p s X Y l' r' (some (j,t)) := by
  induction n generalizing X Y with
  | zero =>
    obtain rfl : X = x := Expr.ext (by simpa [Put] using ex)
    obtain rfl : Y = y := Expr.ext (by simpa [Put] using ey)
    exact ⟨_,_,b⟩
  | succ n ih =>
    have path := reach.trans (ordinary.path_prefix (Put_pre ey))
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton] at ex ey
    obtain ⟨u,xu,ux⟩ := split_put ex
    obtain ⟨v,yv,vy⟩ := split_put ey
    obtain ⟨_,_,g⟩ := ih xu yv
    exact ⟨_,_,.snoc g ux vy tags path (by rintro _ _ e; cases e; exact .inr ⟨rfl,.refl⟩)⟩

theorem followsRow.descend (f : followsRow o j t) (d : Down v t) : followsRow o j v := by
  intro i b e
  rcases f _ _ e with h | ⟨h,p⟩
  · exact .inl h
  exact .inr ⟨h,d.trans p⟩

theorem followsRow.lower (f : followsRow o (j+1) t) (v : Expr) : followsRow o j v := by
  intro i b e
  rcases f _ _ e with h | ⟨h,_⟩ <;> exact .inl (by omega)

theorem row_at (e : Put x (stem a j) v) : At v a x.values.length := by
  obtain ⟨w,left,rest⟩ := split_put e
  exact mark_at left rest (by simp [List.mem_replicate])

theorem wing_at (hk : 5 ≤ k) (e : Put x (wing k j) v) : At v 3 x.values.length := by
  have a : Put x ([3] ++ ([k+3,k+5,k+3,8] ++ List.replicate j 5)) v := e
  obtain ⟨w,left,rest⟩ := split_put a
  exact mark_at left rest (by simp [List.mem_replicate];omega)

end ZeroY.IBMS.Next
