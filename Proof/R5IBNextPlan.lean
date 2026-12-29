import R5IBNextMirror

/-! 按普通后裔链放入全部右标签。相邻标签相同时一起重复，真降时先在最后一份中降至所需后继。 -/
namespace ZeroY.IBMS.Next
open More Tree Price Lift RankBridge StrictPath Relation
set_option autoImplicit false
variable {p s x y X Y z u v q t T U g : Expr} {k i : Nat} {l r w : Sequence} {o : Option Expr}

theorem ready_plan (b : Blocks k p s x y l r o) (prefixY : y.values <+: z.values)
    (eg : Put z (bill k i ++ [7]) g) (seed : Below expandY X (z.values ++ bill k i ++ tip 7 g)) (n : Nat) :
    Below expandY X (z.values ++ bill k i ++ r ++ extra g o n) := by
  induction b generalizing n with
  | nil => simpa [extra] using seed
  | @snoc x y x' y' l r o q t b _ right _ reach link ih =>
    have io := ih ((Put_pre right).trans prefixY)
    rw [← List.append_assoc (z.values ++ bill k i)]
    have step := io 1
    cases o with
    | none =>
      have lt : TransGen YStep z g :=
        (path_cases (ordinary.path_prefix (Put_pre eg))).resolve_left (by
          intro e
          have h := congrArg List.length (show g.values = _ from eg)
          rw [← e,List.length_append,List.length_append,List.length_singleton] at h; omega)
      apply seven_step step
      rcases path_cases (reach.trans (ordinary.path_prefix prefixY)) with rfl|d
      · exact lt
      exact d.trans lt
    | some v =>
      rcases path_cases (link v rfl) with rfl|path
      · simpa [extra,List.range_succ_eq_map,List.flatMap_map] using io (n+1)
      · exact seven_step (by simpa [extra] using step) path n

theorem ready_nine (hk : 5 ≤ k) (hs : Base s) (h : Put s (bill k i ++ [7]) g) (e : Put g [9] X) :
    Room 7 g X := by
  have ee : Put s ([3] ++ ([k+3,k+5,k+3] ++ repeatSeq [7,9] i ++ [7])) g := h
  obtain ⟨v,l,r⟩ := split_put ee
  obtain ⟨w,rw,gw⟩ := split_put r
  have stem : Stem v 3 s.values.length :=
    (stem_base hs).extend le_rfl (fun _ => rfl) (l:=[]) (by simp) (by simp) l
  have stem' := stem.extend (by decide : 3+2 ≤ 7) (by omega) rw (bill_floor hk i) gw
  exact stem'.room (l:=[]) (by simp) (by simp) e

theorem ready_start (hk : 5 ≤ k) (hs : Base s) (h : Put s (crown k) X) :
    ∃ g, Put s (bill k i ++ [7]) g ∧ Below expandY X (s.values ++ bill k i ++ tip 7 g) := by
  obtain ⟨v,hv,path⟩ := pair_room hk hs h i
  have h' : Put s ((bill k i ++ [7]) ++ [9]) v := by simpa [Put,bill] using hv
  obtain ⟨g,hg,eg⟩ := split_put h'
  have ee := ((ready_nine hk hs hg eg).2 0).1
  rw [zero_put eg] at ee
  exact ⟨g,hg,expandY v 1,by rw [show (expandY v 1).values = _ from ee,show g.values = _ from hg,tip]; simp,
    (path_expand _ _ _).trans path⟩

/-- 末裸 4 的右侧控制串确由当前普通串下降取得。 -/
theorem ready_cover (hk : 5 ≤ k) (hy : Base y) (b : Blocks k p s x y l r o)
    (h : Put y (crown k) Y) : Below expandY Y (y.values ++ (bill k i ++ r ++ [7])) := by
  obtain ⟨g,hg,seed⟩ := ready_start (i:=i) hk hy h
  apply (ready_plan b (List.prefix_refl _) hg seed 1).prefix ordinary
  have pre : [7] <+: extra g o 1 := by
    cases o with
    | none => exact List.prefix_append _ _
    | some t => simp [extra,tip]
  obtain ⟨w,e⟩ := pre
  exact ⟨w,by rw [← e]; simp⟩

end ZeroY.IBMS.Next
