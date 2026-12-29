import R5IBMoreMirror

/-! 按普通后裔链放入全部右标签。相邻标签相同时一起重复，真降时先在最后一份中降至所需后继。 -/
namespace ZeroY.IBMS.More
open Tree Price Lift RankBridge StrictPath Relation
set_option autoImplicit false
variable {p s x y X Y z u v q t T U g : Expr} {k : Nat} {l r w : Sequence} {o : Option Expr}

def extra (g : Expr) : Option Expr → Nat → Sequence
  | none, _ => tip 7 g
  | some t, n => (List.range n).flatMap (fun _ => tip 7 t)

theorem seven_step (b : Below expandY X (w ++ tip 7 u)) (lt : TransGen YStep t u) (n : Nat) :
    Below expandY X (w ++ tip 7 t ++ extra g (some t) n) := by
  obtain ⟨a,pa,ea,eq⟩ := before_one (ordinary.rank_lt_path lt)
  have same : expandY a 0 = t := unique_rank ((path_expand _ _ 0).trans pa) lt.to_reflTransGen eq.symm
  obtain ⟨x,hx,px⟩ := b
  rw [tip,← List.append_assoc] at hx
  let v := x.take (w ++ [7]).length
  have hv : v.values = w ++ [7] := by change x.values.take _ = _; rw [hx,List.take_left]
  have at7 : Anchor v 7 := by
    have l : v.values.length = w.length+1 := by simp [hv]
    exact ⟨w.length,by omega,by rw [hv,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl,by intros; omega⟩
  obtain ⟨d,hd⟩ := put_exists at7 a
  have path := lift_down at7 (x:=x) (q:=u) (by rw [Put,hv,hx]) hd pa
  have ed : d.values = w ++ [7] ++ shift 7 t ++ [7+1] := by
    rw [show d.values = _ from hd,hv,shift,ea,same]; simp [shift]
  have pos : ∀ c ∈ shift 7 t, 7 < c := fun _ h => shift_gt h
  exact ⟨expandY d n,by simpa [tip,extra] using (repeat_expand ed pos n).1,
    (path_expand _ _ _).trans (path.trans px)⟩

theorem Blocks.plan (b : Blocks k p s x y l r o) (prefixY : y.values <+: z.values)
    (eg : Put z (head k ++ [7]) g) (seed : Below expandY X (z.values ++ head k ++ tip 7 g)) (n : Nat) :
    Below expandY X (z.values ++ head k ++ r ++ extra g o n) := by
  induction b generalizing n with
  | nil => simpa [extra] using seed
  | @snoc x y x' y' l r o q t b _ right _ reach link ih =>
    have io := ih ((Put_pre right).trans prefixY)
    rw [← List.append_assoc (z.values ++ head k)]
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

theorem crown_room (hk : 5 ≤ k) (hs : Base s) (h : Put s (crown k) x) (e : Put x [5] X) : Room 3 x X := by
  rw [crown_shape] at h
  obtain ⟨v,l,r⟩ := split_put h
  have stem : Stem v 3 s.values.length :=
    (stem_base hs).extend le_rfl (fun _ => rfl) (l:=[]) (by simp) (by simp) l
  exact stem.room r (by simp; omega) e

theorem nine_room (hk : 5 ≤ k) (hs : Base s) (h : Put s (head k ++ [7]) g) (e : Put g [9] X) :
    Room 7 g X := by
  have ee : Put s ([3] ++ ([k+3,k+5,k+3] ++ [7])) g := h
  obtain ⟨v,l,r⟩ := split_put ee
  obtain ⟨w,rw,gw⟩ := split_put r
  have stem : Stem v 3 s.values.length :=
    (stem_base hs).extend le_rfl (fun _ => rfl) (l:=[]) (by simp) (by simp) l
  have stem' := stem.extend (by decide : 3+2 ≤ 7) (by omega) rw (by simp; omega) gw
  exact stem'.room (l:=[]) (by simp) (by simp) e

theorem start_seven (hk : 5 ≤ k) (hs : Base s) (h : Put s (crown k) X) :
    ∃ g, Put s (head k ++ [7]) g ∧ Below expandY X (s.values ++ head k ++ tip 7 g) := by
  obtain ⟨v,hv,path⟩ := crown_nine hk hs h
  have h' : Put s ((head k ++ [7]) ++ [9]) v := by simpa [Put] using hv
  obtain ⟨g,hg,eg⟩ := split_put h'
  have ee := ((nine_room hk hs hg eg).2 0).1
  rw [zero_put eg] at ee
  exact ⟨g,hg,expandY v 1,by rw [show (expandY v 1).values = _ from ee,show g.values = _ from hg,tip]; simp,
    (path_expand _ _ _).trans path⟩

/-- 末裸 4 的右侧控制串确由当前普通串下降取得。 -/
theorem Blocks.cover (hk : 5 ≤ k) (hy : Base y) (b : Blocks k p s x y l r o)
    (h : Put y (crown k) Y) : Below expandY Y (y.values ++ (head k ++ r ++ [7])) := by
  obtain ⟨g,hg,seed⟩ := start_seven hk hy h
  apply (b.plan (List.prefix_refl _) hg seed 1).prefix ordinary
  have pre : [7] <+: extra g o 1 := by
    cases o with
    | none => exact List.prefix_append _ _
    | some t => simp [extra,tip]
  obtain ⟨w,e⟩ := pre
  exact ⟨w,by rw [← e]; simp⟩

end ZeroY.IBMS.More
