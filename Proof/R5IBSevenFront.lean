import R5IBSevenRenew

/-! 更换辅助串的底串。可见末叶不为大差时，第 1 行的父必为整体根。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {p s H A B E X Y q T U : Expr} {a b d i j lo k n : Nat} {l r u v w t : Sequence}

theorem rebase {R : Expr → Expr → Prop} (g : Grove R a lo p s E Y) (put : Put p l E)
    (new : Put H l X) : Grove R a lo H s X Y := by
  induction g generalizing H X l with
  | nil =>
    have z : l = [] := by simpa using Eq.symm put
    have eq : X = H := Expr.ext (by simp [show X.values = _ from new,z])
    rw [eq];exact .nil
  | @snoc a lo b p s x y u v w z q t E Y gap bd root prev left right kids pr el er reach ih₁ ih₂ =>
    obtain ⟨l₁,_,xx,_,_⟩ := parts prev
    obtain ⟨l₂,_,ww,_,_⟩ := parts kids
    have id : l = l₁ ++ [b] ++ l₂ ++ shift b q := by
      apply List.append_cancel_left (as:=p.values)
      rw [← show E.values = _ from put,show E.values = _ from el,ww,show u.values = _ from left,xx]
      simp only [List.append_assoc]
    subst l
    obtain ⟨w',pw,h'⟩ := split_put new
    obtain ⟨u',pu,w'k⟩ := split_put pw
    obtain ⟨x',px,L⟩ := split_put pu
    exact .snoc gap bd root (ih₁ xx px) L right (ih₂ ww w'k) pr h' er reach

theorem moved_floor (hk : 5 ≤ k) (c : Chunks l) :
    ∀ i ∈ [k+3,k+5,k+3] ++ add 3 l, 7 ≤ i := by
  intro i h
  rcases List.mem_append.mp h with m|m
  · simp at m;omega
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
  have := c.high z hz;omega

theorem moved_pos (k : Nat) (l : Sequence) : ∀ i ∈ moved k l, 0 < i := by
  intro i hi
  rcases List.mem_append.mp hi with m|m
  · simp [head] at m;omega
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m;omega

theorem front_low (f : Front Match k a p s T U) (st : Stem p a i) (L : Put T [k] E)
    (small : ¬ Wide k T) : P E.values 1 T.values.length = some 0 ∧ V E.values 1 T.values.length = 2 := by
  induction f generalizing i with
  | @tip a p s T U gap root prev =>
    obtain ⟨l,_,hl,_,bl,_⟩ := paired_parts prev
    have high := fun c hc => (bl c hc).1
    rcases gap.eq_or_lt with rfl|lt
    · exact ⟨(st.two hl high L).2.2.2,by rw [(st.node le_rfl root hl high L (List.prefix_refl _)).2];omega⟩
    exact (small ⟨a,hl.symm ▸ back_more (st.start k gap root) high,lt⟩).elim
  | @branch a b p s x y u v T U gap root prev left right _ ih =>
    obtain ⟨_,_,hl,_,bl,_⟩ := paired_parts prev
    exact ih (st.extend gap root hl (fun c hc => (bl c hc).1) left) L small

theorem Hang.two (x : Hang A X a i (r ++ [d])) (e : Hang B E b j (r ++ [d])) (ha : 3 ≤ a)
    (front : Front Match (d+b) 1 H s T U) (bh : Base H) (L : Put T [d+b] E)
    (small : ¬ Wide (d+b) T) : 2 ≤ d ∧ Room (d-2+a) (expandY X 0) X := by
  obtain ⟨par,val⟩ := front_low front (stem_base bh) L small
  rw [(e.front L).len] at par val
  have hd : 2 ≤ d := by
    obtain ⟨u,p,hu⟩ := e.parent (d:=r.length) (by simp)
    rw [step (r:=0) (target_lt p),p,e.last] at val
    change d+b - V E.values 0 u = 2 at val
    rcases hu.eq_or_lt with rfl|lt
    · rw [e.root] at val;omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show B.values.length ≤ u by have := e.size;omega)
    have := left _ _ p
    rw [e.val (by simp;omega)] at val;omega
  refine ⟨hd,x.room ha hd ?_⟩
  rw [e.edge_eq x (by simp) (by decide),par];simp [offsetMap]

end ZeroY.IBMS.Seven
