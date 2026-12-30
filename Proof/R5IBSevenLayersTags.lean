import R5IBSevenLayersPay

/-! 末标签挂在 4 本身或挂在低入口内，不能挂在前面的 7 上。 -/
namespace ZeroY.IBMS.Seven.Layers
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {p s H A E X Y q : Expr} {a b d j n : Nat} {l r u v w t : Sequence}

theorem strip (e : List.replicate j 4 ++ r = w ++ shift 0 q) (ne : q.values ≠ []) :
    ∃ v, w = List.replicate j 4 ++ v ∧ r = v ++ shift 0 q := by
  rcases List.append_eq_append_iff.mp e with ⟨f,ef,eg⟩|⟨f,ef,eg⟩
  · exact ⟨_,ef,eg⟩
  cases f with
  | nil => exact ⟨[],by simpa using ef.symm,eg.symm⟩
  | cons c f =>
    have h : c ∈ List.replicate j 4 := by rw [ef];simp
    obtain ⟨u,eq⟩ := shift_first 0 ne
    have eq' := (List.cons.inj (eq.symm.trans eg)).1
    simp [List.mem_replicate] at h;omega

theorem inside (e : List.replicate j 4 ++ r = t ++ limb d w q) (lo : Low r) (nr : r ≠ [])
    (hi : ∀ i ∈ w, d+2 ≤ i) : ∃ v, t = List.replicate j 4 ++ v ∧ r = v ++ limb d w q := by
  rcases List.append_eq_append_iff.mp e with ⟨f,ef,eg⟩|⟨f,ef,eg⟩
  · exact ⟨_,ef,eg⟩
  cases f with
  | nil => exact ⟨[],by simpa using ef.symm,eg.symm⟩
  | cons c f =>
    have h : c ∈ List.replicate j 4 := by rw [ef];simp
    have ec : d = c ∧ w ++ shift d q = f ++ r := List.cons.inj eg
    simp [List.mem_replicate] at h
    cases r with
    | nil => contradiction
    | cons i r =>
      have low := lo.2 i r rfl
      have m : i ∈ w ++ shift d q := by rw [ec.2];simp
      rcases List.mem_append.mp m with a|a
      · have := hi i a;omega
      have := shift_gt a;omega

theorem Rows.repeat (c : Rows l r) (lo : Low v) (j n : Nat) :
    Rows (l ++ Next.repeatSeq (row 4 7 j ++ add 4 v) n)
      (r ++ Next.repeatSeq (row 7 11 j ++ add 7 v) n) := by
  induction n with
  | zero => simpa [Next.repeatSeq] using c
  | succ n ih =>
    rw [Next.repeat_step,Next.repeat_step,← List.append_assoc,← List.append_assoc]
    simpa only [List.append_assoc] using ih.snoc j lo

theorem root_tag (eq : Put p (l ++ row a b j ++ add a (w ++ shift 0 q)) X)
    (hi : ∀ i ∈ w, 2 ≤ i) (gap : a+2 ≤ b) (ne : q.values ≠ []) (m : Nat) :
    (I X m).values = p.values ++ (l ++ Next.repeatSeq (row a b j ++ add a (w ++ shift 0 (I q m)))
      (if expansionSite q.values = none then m+1 else 1)) := by
  have e : X.values = (p.values ++ l) ++ limb a (List.replicate j b ++ add a w) q := by
    rw [show X.values = _ from eq,add_join,add_shift];simp [row,limb]
  have t : ∀ i ∈ List.replicate j b ++ add a w, a+2 ≤ i := by
    intro i h;rcases List.mem_append.mp h with r|r
    · simp [List.mem_replicate] at r;omega
    obtain ⟨n,l,rfl⟩ := List.mem_map.mp r
    have := hi n l;omega
  rw [tagged_expansion e t ne,add_join,add_shift];simp [row,limb]

theorem inner_low (h : Low (t ++ limb d w q)) (a : Expr) (m : Nat) :
    Low (t ++ Next.repeatSeq (limb d w a) (m+1)) := by
  have h₁ : Low (t ++ [d] ++ w) := Low.pre (v:=shift d q) (by simpa only [limb,List.append_assoc] using h)
  have h₂ : Low (t ++ limb d w a) := by
    simpa only [limb,List.append_assoc] using h₁.tag a (d:=d) (by simp)
  rw [Next.repeat_pre,← List.append_assoc]
  refine h₂.more ?_ (by simp [limb])
  intro b hb
  exact h₂.1 b (List.mem_append_right _ (Next.repeat_mem hb))

theorem tags (c : Rows l r) (lo : Low v) (nv : v ≠ []) (tag : HasTag E)
    (x : Put p (l ++ row 4 7 j ++ add 4 v) X) (e : Put H (r ++ row 7 11 j ++ add 7 v) E)
    (m : Nat) : ∃ l' r', Rows l' r' ∧ Put p l' (I X m) ∧ Put H r' (I E m) := by
  have eh : E.values = (H.values ++ r) ++ add 7 (0::(List.replicate j 4 ++ v)) := by
    rw [show E.values = _ from e];simp [row,add]
  obtain ⟨t,d,w,q,eq,hi,ne⟩ := tag.locate eh
  cases t with
  | nil =>
    obtain ⟨rfl,h⟩ : 0 = d ∧ List.replicate j 4 ++ v = w ++ shift d q := List.cons.inj eq
    obtain ⟨u,rfl,rfl⟩ := strip h ne
    have hu : ∀ i ∈ u, 2 ≤ i := fun _ h => hi _ (List.mem_append_right _ h)
    exact ⟨_,_,c.repeat (lo.pre.tag _ (d:=0) (by simp)) j _,root_tag x hu (by decide) ne m,
      root_tag e hu (by decide) ne m⟩
  | cons i t =>
    obtain ⟨rfl,h⟩ : 0 = i ∧ List.replicate j 4 ++ v = t ++ limb d w q := List.cons.inj eq
    obtain ⟨u,_,rfl⟩ := inside h lo nv hi
    obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (show
      (if expansionSite q.values = none then m+1 else 1) ≠ 0 by split <;> omega)
    rw [Put,←List.append_assoc] at x e
    refine ⟨_,_,c.snoc j (inner_low lo (I q m) n),?_,?_⟩
    · rw [Put,tagged_shift x hi ne,en,List.append_assoc]
    rw [Put,tagged_shift e hi ne,en,List.append_assoc]

end ZeroY.IBMS.Seven.Layers
