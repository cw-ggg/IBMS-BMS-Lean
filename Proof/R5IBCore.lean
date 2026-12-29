import R5IBCoreRule

/-! 网站 direct-i-mode 的字典最小操作及独立生成域。 -/
namespace ZeroY.IBMS
set_option autoImplicit false

/-- 先比底行，同值时比集合基数，再比按行、列排列的坐标表。 -/
def key (s : Expr) (m : Nat) (F : Freeze) : List Nat ×ₗ (Nat ×ₗ List (Nat ×ₗ Nat)) :=
  toLex ((frozen s F m).values, toLex (F.card, (F.image toLex).sort))

theorem exists_best (s : Expr) (m : Nat) :
    ∃ F ∈ trials s m, ∀ G ∈ trials s m, key s m F ≤ key s m G :=
  Finset.exists_min_image _ _ ⟨∅, mem_trials.mpr (.inl rfl)⟩

noncomputable def selected (s : Expr) (m : Nat) : Freeze := (exists_best s m).choose

theorem selected_accepted (s : Expr) (m : Nat) : Accepted s m (selected s m) :=
  mem_trials.mp (exists_best s m).choose_spec.1

theorem selected_min {s : Expr} {m : Nat} {F : Freeze} (ha : Accepted s m F) :
    key s m (selected s m) ≤ key s m F :=
  (exists_best s m).choose_spec.2 F (mem_trials.mpr ha)

noncomputable def I (s : Expr) (m : Nat) : Expr := frozen s (selected s m) m

abbrev IStep := ExpansionStep I

inductive IGenerated : Expr → Prop
  | seed (height : Nat) : IGenerated (Expr.seed height)
  | expand {s : Expr} (prior : IGenerated s) (index : Nat) : IGenerated (I s index)

abbrev IGeneratedExpr := {s : Expr // IGenerated s}

def IGeneratedLt (s t : IGeneratedExpr) : Prop := ExprLt s.1 t.1

theorem I_min {s : Expr} {m : Nat} {F : Freeze} (ha : Accepted s m F) :
    (I s m).values ≤ (frozen s F m).values := by
  rcases Prod.Lex.le_iff.mp (selected_min ha) with h | ⟨h,_⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem I_le_ordinary (s : Expr) (m : Nat) : (I s m).values ≤ (expandY s m).values := by
  rw [← frozen_empty s m]
  exact I_min (.inl rfl)

theorem I_lt (s : Expr) (m : Nat) (hs : 0 < s.values.length) : ExprLt (I s m) s :=
  (exprLt_iff_values_lt _ _).mpr (lt_of_le_of_lt (I_le_ordinary s m)
    ((exprLt_iff_values_lt _ _).mp (expandY_lt s m hs)))

theorem I_length (s : Expr) (m : Nat) : (I s m).values.length = (expandY s m).values.length :=
  frozen_length s _ m

theorem I_zero (s : Expr) : I s 0 = expandY s 0 := rfl

theorem I_eq_of_no_candidate {s : Expr} (hc : ∀ r j, ¬ Candidate s r j) (m : Nat) :
    I s m = expandY s m := by
  have he : selected s m = ∅ := by
    rcases selected_accepted s m with he | ⟨_,ha,_⟩
    · exact he
    · exact Finset.eq_empty_of_forall_notMem (fun e he => hc _ _ (ha e he))
  rw [I, he, frozen_empty]

theorem I_eq_of_site_le_one {s : Expr}
    (hs : ∀ h y, expansionSite s.values = some (h,y) → h ≤ 1) (m : Nat) : I s m = expandY s m := by
  apply I_eq_of_no_candidate
  rintro r j ⟨h,y,he,hr,hh,_⟩
  have := hs h y he
  omega

theorem I_eq_of_two_rows {s : Expr}
    (hs : ∀ r, 2 ≤ r → ∀ j, mountainParent s.values r j = none) (m : Nat) : I s m = expandY s m := by
  apply I_eq_of_site_le_one
  intro h y he
  by_contra! hg
  have hp := expansionSite_parent he
  rw [hs h hg] at hp
  contradiction

theorem I_seed (d m : Nat) : I (Expr.seed d) m = expandY (Expr.seed d) m := by
  apply I_eq_of_no_candidate
  rintro r j ⟨h,y,_,_,_,hy,hj,_⟩
  change j < 1 at hj
  omega

theorem I_seed_succ_one (d : Nat) : I (Expr.seed (d+1)) 1 = Expr.seed d := by
  rw [I_seed, expandY_seed_succ_one]

theorem I_certificate (s : Expr) (m : Nat) :
    Subgraph (I s m) (expandY s m) ∨ Relation.TransGen YStep (I s m) s := by
  unfold I
  rcases selected_accepted s m with he | ⟨_,_,h,y,hs,_,hg | ⟨hp,hf⟩⟩
  · rw [he, frozen_empty]
    exact .inl (.refl _)
  · exact .inl hg
  · right
    rw [← hf]
    have hl := source_length hs (selected s m)
    exact Relation.TransGen.trans (.single (expandY_step (by dsimp only at hl; omega) _)) hp.strict

end ZeroY.IBMS
