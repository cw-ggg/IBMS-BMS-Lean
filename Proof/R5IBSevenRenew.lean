import R5IBSevenLabels

/-! 标签子项与后继重复均保持 Chunks 及辅助串的平移关系。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {p s H A B E X Y q : Expr} {a b d lo k n : Nat} {l r u v w t : Sequence}

theorem add_repeat (a n : Nat) (w : Sequence) :
    add a (Next.repeatSeq w n) = Next.repeatSeq (add a w) n := by
  simp [add,Next.repeatSeq,List.map_flatMap]

theorem tagged_shift (eq : X.values = u ++ add a (t ++ limb d w q)) (hi : ∀ i ∈ w, d+2 ≤ i)
    (ne : q.values ≠ []) (m : Nat) :
    (I X m).values = u ++ add a (t ++ Next.repeatSeq (limb d w (I q m))
      (if expansionSite q.values = none then m+1 else 1)) := by
  rw [add_join,limb_add,← List.append_assoc] at eq
  rw [add_join,add_repeat,limb_add,← List.append_assoc]
  apply tagged_expansion eq _ ne
  intro i h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have := hi j hj;omega

theorem Chunks.many (c : Chunks l) (h : Low w) (n : Nat) :
    Chunks (l ++ add 4 (Next.repeatSeq (0::w) n)) := by
  induction n with
  | zero => simpa [add,Next.repeatSeq] using c
  | succ n ih =>
    rw [Next.repeat_step,add_join,← List.append_assoc]
    simpa [List.append_assoc,add] using Chunks.snoc ih h

theorem Chunks.renew (c : Chunks l) (h : Low r) (eq : 0::r = t ++ limb d w q) (j : Expr) (m : Nat) :
    Chunks (l ++ add 4 (t ++ Next.repeatSeq (limb d w j) (m+1))) := by
  cases t with
  | nil =>
    obtain ⟨rfl,rfl⟩ : 0 = d ∧ r = w ++ shift d q := List.cons.inj eq
    exact c.many (h.pre.tag j (d:=0) (by simp)) _
  | cons i t =>
    obtain ⟨rfl,rfl⟩ : 0 = i ∧ r = t ++ limb d w q := List.cons.inj eq
    have pos : 0 < d := h.1 d (by simp [limb])
    have h₁ : Low (t ++ [d] ++ w) := Low.pre (v:=shift d q) (by simpa only [limb,List.append_assoc] using h)
    have h₂ : Low (t ++ limb d w j) := by
      simpa only [limb,List.append_assoc] using h₁.tag j (d:=d) (by simp)
    have h₃ : Low (t ++ Next.repeatSeq (limb d w j) (m+1)) := by
      rw [Next.repeat_pre,← List.append_assoc]
      refine h₂.more ?_ (by simp [limb])
      intro b hb
      exact h₂.1 b (List.mem_append_right _ (Next.repeat_mem hb))
    simpa [add,List.append_assoc] using Chunks.snoc c h₃

theorem moved_snoc (k : Nat) (l r : Sequence) :
    moved k (l ++ add 4 r) = moved k l ++ add 7 r := by
  simp [moved,add,List.map_map,Function.comp_def,Nat.add_assoc]

theorem tagged_children (c : Chunks l) (h : Low r) (tag : HasTag E)
    (x : Put p (l ++ add 4 (0::r)) X) (e : Put H (moved k (l ++ add 4 (0::r))) E)
    (m : Nat) : ∃ v, Chunks v ∧ Put p v (I X m) ∧ Put H (moved k v) (I E m) := by
  rw [Put,moved_snoc,← List.append_assoc] at e
  rw [Put,← List.append_assoc] at x
  obtain ⟨t,d,w,q,eq,hi,ne⟩ := tag.locate e
  rw [eq] at e x
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (show
      (if expansionSite q.values = none then m+1 else 1) ≠ 0 by split <;> omega)
  refine ⟨_,c.renew h eq (I q m) n,?_,?_⟩
  · rw [Put,tagged_shift x hi ne,en,List.append_assoc]
  rw [Put,moved_snoc,tagged_shift e hi ne,en,List.append_assoc]

end ZeroY.IBMS.Seven
