import R5IBMoreSixPath

/-! 原串中每个根 4 包含一个可能为空的末标签。右串以 crown 的根 3 承载对应标签。
右侧的标签还沿普通后裔链排列，这使裸列 4 的匹配可直接由普通路径完成。 -/
namespace ZeroY.IBMS.More
open Tree Price RankBridge Lift
set_option autoImplicit false

variable {p s x y X Y z u v q t : Expr} {k a : Nat} {o : Option Expr} {l r b : Sequence}

def tip (a : Nat) (t : Expr) := [a] ++ shift a t

def follows (o : Option Expr) (t : Expr) : Prop := ∀ b, o = some b → Down t b

inductive Blocks (k : Nat) (p s : Expr) : Expr → Expr → Sequence → Sequence → Option Expr → Prop
  | nil : Blocks k p s p s [] [] none
  | snoc {x y X Y : Expr} {l r : Sequence} {o : Option Expr} {q t : Expr}
    (prev : Blocks k p s x y l r o) (left : Put x (tip 4 q) X) (right : Put y (crown k ++ shift 3 t) Y)
    (tags : Match q t) (reach : Down t Y) (link : follows o t) :
    Blocks k p s X Y (l ++ tip 7 q) (r ++ tip 7 t) (some t)

theorem Put_pre (e : Put x l X) : x.values <+: X.values := ⟨l,Eq.symm e⟩

theorem put_join (e : Put x l u) (f : Put u r X) : Put x (l ++ r) X := by
  rw [Put,show X.values = _ from f,show u.values = _ from e,List.append_assoc]

theorem put_at_node (e : Put x [a] u) : At u a x.values.length := by
  unfold Put at e
  rw [At,e,List.getElem?_append_right le_rfl,Nat.sub_self,List.length_append,List.length_singleton]
  exact ⟨by omega,rfl,by intros; omega⟩

theorem crown_shape (k : Nat) : crown k = [3] ++ [k+3,k+5,k+3,8] := rfl

theorem tip_floor (q : Expr) : ∀ c ∈ tip a q, a ≤ c := by
  intro c h
  exact (List.mem_append.mp h).elim (fun e => (List.mem_singleton.mp e).ge) (fun e => (shift_gt e).le)

theorem crown_floor (k : Nat) (q : Expr) : ∀ c ∈ crown k ++ shift 3 q, 3 ≤ c := by
  intro c h
  rcases List.mem_append.mp h with h|h
  · simp [crown,head] at h; omega
  exact (shift_gt h).le

theorem Blocks.bases (b : Blocks k p s x y l r o) (hp : Price.High p.values 4) (hs : Base s) :
    Price.High x.values 4 ∧ Base y := by
  induction b with
  | nil => exact ⟨hp,hs⟩
  | @snoc x y X Y _ _ _ q t _ e f _ _ _ ih =>
    refine ⟨⟨?_,?_⟩,put_base ih.2 f (crown_floor k t)⟩
    · exact ih.1.1.trans_le (Put_pre e).length_le
    intro j hj hl
    rw [show X.values = _ from e,List.length_append] at hl
    rw [show X.values = _ from e]
    rcases lt_or_ge j x.values.length with lt|ge
    · rw [List.getElem?_append_left lt]; exact ih.1.2 j hj lt
    rw [List.getElem?_append_right ge,List.getElem?_eq_getElem (by omega),Option.getD_some]
    exact tip_floor q _ (List.getElem_mem _)

theorem Blocks.sevens (b : Blocks k p s x y l r o) : ∀ c ∈ l, 7 ≤ c := by
  induction b with
  | nil => simp
  | snoc _ _ _ _ _ _ ih =>
    intro c h; exact (List.mem_append.mp h).elim (ih c) (tip_floor _ c)

theorem Blocks.left_prefix (b : Blocks k p s x y l r o) : p.values <+: x.values := by
  induction b with
  | nil => exact List.prefix_refl _
  | snoc _ e _ _ _ _ ih => exact ih.trans (Put_pre e)

def Paired (k : Nat) (p s x y : Expr) := ∃ l r o, Blocks k p s x y l r o

theorem Blocks.duplicate (b : Blocks k p s x y l r (some t)) (tags : Match q t) (reach : Down t y)
    {n : Nat} (ex : Put x ((List.range n).flatMap (fun _ => tip 4 q)) X)
    (ey : Put y ((List.range n).flatMap (fun _ => crown k ++ shift 3 t)) Y) :
    ∃ l' r', Blocks k p s X Y l' r' (some t) := by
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
    exact ⟨_,_,.snoc g ux vy tags path (by rintro _ e; cases e; exact .refl)⟩

theorem follows.descend (f : follows o t) (d : Down v t) : follows o v := fun _ e => d.trans (f _ e)

theorem at_crown (hk : 5 ≤ k) (e : Put y (crown k) v) : At v 3 y.values.length := by
  rw [crown_shape] at e
  obtain ⟨w,left,rest⟩ := split_put e
  exact mark_at left rest (by simp; omega)

end ZeroY.IBMS.More
