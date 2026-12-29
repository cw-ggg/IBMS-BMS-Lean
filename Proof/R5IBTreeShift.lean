import R5IBTreeRows

/-! 标签下降的提升、反射以及新前缀下的可达性。 -/
namespace ZeroY.IBMS.Tree
open StrictPath RankBridge Relation
set_option autoImplicit false
variable {p x q y t : Expr} {a i j : Nat}

theorem last_site (q : Expr) (h : q.values.getLast? ≠ some 1) (hne : q.values ≠ []) :
    ∃ h y, expansionSite q.values = some (h,y) := by
  cases e : q.values.getLast? with
  | none => exact False.elim (hne (List.getLast?_eq_none_iff.mp e))
  | some k =>
    have hk := q.legal.1 _ (List.mem_of_getLast? e)
    obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp e
    have hn : k ≠ 1 := by rintro rfl; exact h e
    cases k with
    | zero => omega
    | succ k => exact site_exists hu (by omega)

theorem last_one_none (h : q.values.getLast? = some 1) : expansionSite q.values = none := by
  have hl : q.values.length-1 < q.values.length := by
    obtain ⟨u,e⟩ := List.getLast?_eq_some_iff.mp h; simp [e]
  apply (site_none q).mpr
  apply (Gap.none_iff q.legal hl).mpr
  rw [List.getLast?_eq_getElem?] at h
  change q.values[q.values.length-1]?.getD 0 = 1
  rw [h]; rfl

theorem put_zero (hx : Put p (shift a q) x) (hne : q.values ≠ []) :
    Put p (shift a (expandY q 0)) (expandY x 0) := by
  rw [expandY_zero,expandY_zero]
  change x.values.take (x.values.length-1) = p.values ++ (q.values.take (q.values.length-1)).map (· + a)
  rw [put_last hx (List.length_pos_iff.mpr hne),show x.values = _ from hx,
    List.take_add,List.take_left,List.drop_left,List.map_take]; rfl

theorem shift_zero (q : Expr) : shift 0 q = q.values := by simp [shift]

theorem join_expand (hx : Put p q.values x) (hne : q.values ≠ []) (m : Nat) :
    Put p (expandY q m).values (expandY x m) := by
  have hp : Dock p 0 p.values.length := .inr ⟨rfl,rfl⟩
  have e : Put p (shift 0 q) x := by rw [shift_zero]; exact hx
  rw [← shift_zero (expandY q m)]
  by_cases h : q.values.getLast? = some 1
  · have h' : x.values.getLast? = some 1 := by unfold Put at hx; rw [hx,List.getLast?_append,h]; rfl
    rw [expandY_eq_take_of_no_site _ _ (last_one_none h'),expandY_eq_take_of_no_site _ _ (last_one_none h),
      ← expandY_zero,← expandY_zero]
    exact put_zero e hne
  · obtain ⟨_,_,hs⟩ := last_site q h hne
    exact put_expand hp e hs m

theorem lift_expand (hp : Anchor p a) (hx : Put p (shift a q) x) (h : q.values.getLast? ≠ some 1)
    (hne : q.values ≠ []) (m : Nat) : Put p (shift a (expandY q m)) (expandY x m) := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨_,_,hs⟩ := last_site q h hne
  exact put_expand (.inl hi : Dock p a i) hx hs m

theorem put_injective (hx : Put p (shift a q) x) (hy : Put p (shift a t) x) : q = t := by
  apply Expr.ext
  exact List.map_injective_iff.mpr (show Function.Injective (fun b : Nat => b + a) from
    fun _ _ => Nat.add_right_cancel) (List.append_cancel_left (Eq.trans (Eq.symm hx) hy))

theorem put_lt (hx : Put p (shift a q) x) (hy : Put p (shift a t) y) (lt : ExprLt q t) : ExprLt x y := by
  have hm : SeqLt (shift a q) (shift a t) := by
    unfold shift
    unfold ExprLt at lt
    generalize q.values = u, t.values = v at lt ⊢
    induction lt with
    | nil => exact .nil _ _
    | head h => exact .head (Nat.add_lt_add_right h a)
    | tail _ _ ih => exact .tail _ ih
  unfold ExprLt
  unfold Put at hx hy
  rw [hx,hy]
  generalize p.values = u
  induction u with
  | nil => exact hm
  | cons _ _ ih => exact .tail _ ih

theorem put_lt_iff (hx : Put p (shift a q) x) (hy : Put p (shift a t) y) : ExprLt x y ↔ ExprLt q t := by
  refine ⟨fun lt => ?_,put_lt hx hy⟩
  rcases exprLt_trichotomy q t with rfl|l|l
  · exact False.elim (exprLt_irrefl _ ((show y = x from Expr.ext (Eq.trans hy (Eq.symm hx))) ▸ lt))
  · exact l
  · exact False.elim (exprLt_irrefl _ (exprLt_trans lt (put_lt hy hx l)))

theorem lift_down (hp : Anchor p a) (hx : Put p (shift a q) x) (hy : Put p (shift a t) y)
    (ht : Down t q) : Down y x := by
  induction ht generalizing x with
  | refl => rw [show x = y from Expr.ext (Eq.trans hx (Eq.symm hy))]
  | @tail q u _ step ih =>
    obtain ⟨⟨m,rfl⟩,hne⟩ := step
    have hn : u.values ≠ [] := by
      intro e
      have bad := ordinary.decrease (show YStep (expandY u m) u from ⟨⟨m,rfl⟩,hne⟩)
      unfold ExprLt at bad
      rw [e] at bad
      generalize (expandY u m).values = v at bad
      cases bad
    by_cases h : u.values.getLast? = some 1
    · have eq : expandY u m = expandY u 0 := by
        rw [expandY_eq_take_of_no_site _ _ (last_one_none h),expandY_zero]
      rw [eq] at ih
      exact (ih (put_zero hx hn)).trans (path_expand expandY x 0)
    · exact (ih (lift_expand hp hx h hn m)).trans (path_expand expandY x m)

theorem lift_reach (hp : Anchor p a) (hx : Put p (shift a q) x) (hy : Put p (shift a t) y)
    (ht : Down t q) (hq : Down q x) : Down t y := by
  rcases ordinary.compare_below (ht.trans hq) (lift_down hp hx hy ht) with good|bad
  · exact good
  suffices ∀ v u, Put p (shift a v) u → Down u v → False from False.elim (this t y hy bad)
  intro v
  induction v using Normalization.step_wellFounded.transGen.induction with
  | h v ih =>
    intro u hu down
    have ne : u ≠ v := by
      intro e
      have := put_len hu
      obtain ⟨i,hi⟩ := hp
      have := hi.1
      subst u; omega
    obtain ⟨z,hz⟩ := put_exists hp u
    exact ih u ((path_cases down).resolve_left ne) z hz (lift_down hp hu hz down)

theorem down_le (ht : Down t q) : t.values ≤ q.values := by
  rcases path_cases ht with rfl|h
  · exact le_rfl
  · exact ((exprLt_iff_values_lt _ _).mp (ordinary.path_lt h)).le

private theorem drop_one (hp : At p a i) (hx : Put p (shift a q) x) (hy : Put p (shift a t) y)
    (h : q.values.getLast? = some 1) (ht : Down y x) (ne : x ≠ y) : Down y (expandY x 0) := by
  obtain ⟨u,hu,⟨⟨m,rfl⟩,_⟩⟩ := ht.cases_tail.resolve_left ne
  cases m with
  | zero => exact hu
  | succ m =>
    rcases ordinary.compare_below ht (path_expand expandY x 0) with good|bad
    · exact good
    rcases path_cases bad with e|bad
    · rw [e]
    have lt := (exprLt_iff_values_lt _ _).mp (ordinary.path_lt bad)
    have le := down_le hu
    obtain ⟨v,hv⟩ := List.getLast?_eq_some_iff.mp h
    let b := p.values ++ v.map (· + a)
    have ex : x.values = b ++ [a+1] := by
      unfold Put shift at hx
      simpa [hv,b,List.append_assoc,Nat.add_comm 1] using hx
    have ez : (expandY x 0).values = b := by
      rw [expandY_zero]; change x.values.take _ = _; simp [ex]
    rw [ez] at lt
    have ep := List.prefix_iff_eq_take.mp (ordinary_prefix x (Nat.zero_le (m+1)))
    rw [ez] at ep
    have ey : y.values.take b.length = b := le_antisymm
      ((take_mono_lex le _).trans_eq ep.symm) (by simpa using take_mono_lex lt.le b.length)
    have yl : b.length < y.values.length := by
      by_contra! hh
      rw [List.take_of_length_le hh] at ey
      exact ne_of_lt lt ey.symm
    obtain ⟨r,z,hs⟩ := site_exists ex (at_pos hp)
    have hz := expansionSite_root_lt hs
    have l : x.values.length-1 = b.length := by simp [ex]
    have el : b.length < (expandY x (m+1)).values.length := by
      rw [← frozen_empty,frozen_at_site hs,frozenRow_length hs,Nat.succ_mul]; omega
    have first := first_value hs (m:=m) (F:=∅) (.inl rfl) (Nat.zero_le _) _ le_rfl
    rw [if_pos rfl] at first
    change W x ∅ r z (m+1) 0 (x.values.length-1) + 1 = x.values[x.values.length-1]?.getD 0 at first
    rw [l,ex,List.getElem?_append_right le_rfl,Nat.sub_self] at first
    have val : (expandY x (m+1)).values[b.length]?.getD 0 = a := by
      rw [← frozen_empty,frozen_at_site hs]; exact Nat.succ.inj first
    have hi : a < y.values[b.length]?.getD 0 := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (by unfold b; simp : p.values.length ≤ b.length)
      rw [hd,put_len hy] at yl
      change a < V y 0 b.length
      rw [hd,put_val hy (by omega : d < t.values.length)]
      have hdt : 0 < V t 0 d := by
        change 0 < t.values[d]?.getD 0
        rw [List.getElem?_eq_getElem (by omega),Option.getD_some]
        exact t.legal.1 _ (List.getElem_mem _)
      omega
    have hm := take_mono_lex le (b.length+1)
    rw [take_step _ _ yl,take_step _ _ el,ey,← ep,val] at hm
    exact False.elim (not_lt.mpr hm (List.Lex.append_left (· < ·) (List.Lex.rel hi) b))

theorem reflect_down (hp : Dock p a i) (hx : Put p (shift a q) x) (hy : Put p (shift a t) y)
    (ht : Down y x) : Down t q := by
  induction q using Normalization.step_wellFounded.induction generalizing x with
  | h q ih =>
    by_cases eq : x = y
    · subst x; rw [put_injective hx hy]
    have ne : q.values ≠ [] := by
      intro he
      have e := (put_lt_iff hy hx).mp (ordinary.path_lt ((path_cases ht).resolve_left (Ne.symm eq)))
      unfold ExprLt at e; rw [he] at e; generalize t.values = v at e; cases e
    have hn := List.length_pos_iff.mpr ne
    obtain ⟨u,hu,⟨⟨m,rfl⟩,_⟩⟩ := ht.cases_tail.resolve_left eq
    suffices ∃ k, Put p (shift a (expandY q k)) (expandY x k) ∧ Down y (expandY x k) by
      obtain ⟨k,hk,hk'⟩ := this
      exact (ih _ (expandY_step hn k) hk hk').tail (expandY_step hn k)
    rcases hp with hp|⟨rfl,rfl⟩
    · by_cases h : q.values.getLast? = some 1
      · exact ⟨0,put_zero hx ne,drop_one hp hx hy h ht eq⟩
      · exact ⟨m,lift_expand ⟨i,hp⟩ hx h ne m,hu⟩
    · rw [shift_zero] at hx
      exact ⟨m,by rw [shift_zero]; exact join_expand hx ne m,hu⟩

end ZeroY.IBMS.Tree
