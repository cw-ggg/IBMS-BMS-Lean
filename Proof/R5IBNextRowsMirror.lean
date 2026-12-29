import R5IBNextRowsOrigin

/-! 同步保留每个根下的全部差 2 叶。 -/
namespace ZeroY.IBMS.Next
open Tree Price RankBridge More Lift
set_option autoImplicit false
variable {p s x y X Y z u v q t T U : Expr} {k j : Nat} {o : Option (Nat × Expr)} {l r : Sequence}

theorem many_nine (h : Put x (List.replicate j 9) u) (h' : Put y (List.replicate j 9) v) :
    Grove Match 7 9 x y u v := by
  induction j generalizing u v with
  | zero =>
    rw [show u = x from Expr.ext (by simpa [Put] using h),show v = y from Expr.ext (by simpa [Put] using h')]
    exact .nil
  | succ j ih =>
    rw [List.replicate_succ'] at h h'
    obtain ⟨a,e,f⟩ := split_put h
    obtain ⟨b,c,d⟩ := split_put h'
    exact leaf empty_pair le_rfl le_rfl (by omega) (ih e c) f d

theorem Rows.grove (hk : 5 ≤ k) (b : Rows k p s x y l r o)
    (base : y.values <+: U.values) (ex : Put T (head k ++ l) X) (ey : Put U (head k ++ r) Y) :
    ∃ e f, Put T [3] e ∧ Put U [3] f ∧ Grove Match 3 7 e f X Y := by
  induction b generalizing X Y with
  | nil =>
    rw [List.append_nil] at ex ey
    exact canopy (by omega) ex ey
  | @snoc x y x' y' l r o q t j b _ right tags reach _ ih =>
    have earlier := (Put_pre right).trans base
    rw [← List.append_assoc] at ex ey
    obtain ⟨a,ea,ta⟩ := split_put ex
    obtain ⟨c,ec,tc⟩ := split_put ey
    obtain ⟨e,f,he,hf,g⟩ := ih earlier ea ec
    obtain ⟨u,eu,fu⟩ := split_put ta
    obtain ⟨v,ev,fv⟩ := split_put tc
    obtain ⟨u',au,kidsL⟩ := split_put eu
    obtain ⟨v',av,kidsR⟩ := split_put ev
    refine ⟨e,f,he,hf,.snoc (by decide) le_rfl (by omega) g au av
      (lower (many_nine kidsL kidsR) (Nat.zero_le _)) tags fu fv ?_⟩
    exact reach.trans (ordinary.path_prefix (base.trans (Put_pre ey)))

theorem Rows.mirror (hk : 5 ≤ k) (b : Rows k p s x y l r o) (bx : Base x) (by' : Base y)
    (ex : Put x (head k ++ l ++ [7]) X) (ey : Put y (head k ++ r ++ [7]) Y) (m : Nat) :
    Pair Match x y (expandY X m) (expandY Y m) := by
  obtain ⟨a,ea,ta⟩ := split_put ex
  obtain ⟨c,ec,tc⟩ := split_put ey
  obtain ⟨e,f,he,hf,g⟩ := b.grove hk (List.prefix_refl _) ea ec
  have fr : Front Match 7 1 x y a c :=
    .branch le_rfl (fun _ => rfl) .nil he hf (.tip (by decide) (by omega) g)
  have hw : Wide 7 a := by
    refine ⟨3,back_eq (u:=x.values) (v:=[k+3,k+5,k+3] ++ l)
      (by simp [show a.values = _ from ea,head]) (by decide) ?_,by decide⟩
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · simp at h; omega
    exact b.sevens _ h
  cases m with
  | zero => rw [zero_put ta,zero_put tc]; exact (fr.cases_leaf empty_pair bx by' ta tc).1
  | succ m => exact wide_pair bx by' fr ta tc hw empty_pair m

theorem Rows.bare (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (hs : Base s)
    (b : Rows k p s x y l r o) (cmp : rank x ≤ Normalization.rank y)
    (e : Put x [4] X) (gx : IGenerated X) (f : Put y (head k ++ r ++ [7]) Y) :
    rank X ≤ Normalization.rank Y := by
  obtain ⟨D,hD,eq⟩ := b.formula (by omega) hp hs e
  obtain ⟨a,h⟩ := b.bases (high_base (by omega) hp) hs
  have g : Base x := ⟨a.1,fun i hi hl => (by decide : 3 ≤ 4).trans (a.2 i hi hl)⟩
  have pos := h.1.trans_le (Put_pre f).length_le
  apply by_positive
  intro m
  have pair := b.mirror hk g h hD f m
  rw [← eq] at pair
  exact lt_of_le_of_lt (Price.replace g h cmp (local_steps g h) (wide_copy g h) pair (.expand gx _))
    (Normalization.rank_lt_step (expandY_step pos m))

end ZeroY.IBMS.Next
