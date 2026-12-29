import R5IBLiftFront

/-! 以右串普通展开秩强归纳。仅将大边差时的树复制及祖先图相容性留作局部条件。 -/
namespace ZeroY.IBMS.Price
open Tree RankBridge Relation Lift
set_option autoImplicit false

variable {p s x y T U D E : Expr} {k b : Nat}

/-- 大边差时，已选子项中的树与旧标签逐列转移，祖先证书须在替换后保持。 -/
def WideCopy (p s : Expr) : Prop := ∀ {k T U x y},
    Front Match k 1 p s T U → Put T [k] x → Put U [k] y → Wide k T → ∀ m,
    ∃ E, Pair (Old U) p s (I x (m+1)) E ∧
      (Subgraph (I x (m+1)) (expandY x (m+1)) → Subgraph E (expandY y (m+1)))

theorem paid_above (front : Front Match k 1 p s T U) (left : Put T [k] x) (wide : Wide k T)
    (m : Nat) (g : Pair (Old U) p s (I x (m+1)) E) : Above T (I x (m+1)) := by
  obtain ⟨a,_,ha⟩ := wide
  obtain ⟨b,r,site⟩ := StrictPath.site_exists
    (show x.values = T.values ++ [k-1+1] by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact left)
    (by omega)
  have pre := I_prefix x (Nat.zero_le (m+1))
  rw [I_zero,zero_put left] at pre
  have ne : T ≠ I x (m+1) := by
    have len : x.values.length-1 = T.values.length := by simp [show x.values = _ from left]
    have hr := expansionSite_root_lt site
    have hlen : T.values.length < (I x (m+1)).values.length := by
      rw [I_length,← frozen_empty,frozen_at_site site,frozenRow_length site,Nat.succ_mul]; omega
    intro eq
    exact hlen.ne (congrArg (fun e : Expr => e.values.length) eq)
  refine ⟨lt_of_le_of_ne (prefix_values_le pre) (fun e => ne (Expr.ext e)),?_⟩
  intro j hj hl
  obtain ⟨l,_,h,_,hi⟩ := parts g
  obtain ⟨l₀,_,h₀,_⟩ := front.parts'
  rw [h₀,List.length_append] at hj
  rw [h,List.length_append] at hl
  rw [h,List.getElem?_append_right (by omega),List.getElem?_eq_getElem (by omega),Option.getD_some]
  exact (hi _ (List.getElem_mem _)).2

theorem big_step (hp : Base p) (localSteps : Local p s) (wideSteps : WideCopy p s)
    (front : Front Match k 1 p s T U) (left : Put T [k] x) (right : Put U [k] y)
    (wide : Wide k T) (m : Nat) :
    ∃ E, Pair Match p s (I x (m+1)) E ∧ Normalization.rank E < Normalization.rank y := by
  obtain ⟨E,g,transfer⟩ := wideSteps front left right wide m
  refine ⟨E,relabel g (fun _ _ h _ => h.1),?_⟩
  rcases I_certificate x (m+1) with inc|path
  · have hy : 0 < y.values.length := by simp [show y.values = _ from right]
    exact lt_of_le_of_lt (R5IBOrder.ordinary_rank_le (transfer inc))
      (Normalization.rank_lt_step (expandY_step hy _))
  · exact ordinary.rank_lt_path (transport hp front left right (paid_above front left wide m g)
      g localSteps path)

def Prior (p s y : Expr) : Prop := ∀ {u v}, Normalization.rank v < Normalization.rank y →
  Pair Match p s u v → IGenerated u → rank u ≤ Normalization.rank v

theorem two_compare (ih : Prior p s y) (gx : IGenerated x)
    (left : Put T [k] x) (right : Put U [k] y) (g : Pair Match p s T U)
    (rx : Room b T x) (ry : Room b U y)
    (add : ∀ {q t X' Y'}, Match q t → Put T (shift b q) X' → Put U (shift b t) Y' → Down t Y' → Pair Match p s X' Y') :
    rank x ≤ Normalization.rank y := by
  have pos : 0 < y.values.length := by simp [show y.values = _ from right]
  have lt (m : Nat) := Normalization.rank_lt_step (expandY_step pos m)
  have gen (m : Nat) : IGenerated (expandY x m) := (rx.2 m).2 ▸ IGenerated.expand gx m
  apply by_children
  intro m
  rw [(rx.2 m).2]
  refine lt_of_le_of_lt ?_ (lt m)
  induction m with
  | zero =>
    apply ih (lt 0) _ (gen 0)
    rw [zero_put left,zero_put right]; exact g
  | succ m ind =>
    obtain ⟨v,hv,ev⟩ := at_rank ind
    obtain ⟨w,hw⟩ := put_exists ry.1 v
    have down := lift_down ry.1 (ry.2 m).1 hw hv
    have reach := lift_reach ry.1 (ry.2 m).1 hw hv
      (ordinary.path_prefix (ordinary_prefix y (Nat.le_succ m)))
    have pair := add ⟨gen m,ev.symm⟩ (rx.2 m).1 hw reach
    have le := path_le down
    exact (ih (lt_of_le_of_lt le (lt _)) pair (gen _)).trans le

theorem replace (hp : Base p) (hs : Base s) (h : rank p ≤ Normalization.rank s)
    (localSteps : Local p s) (wideSteps : WideCopy p s)
    (g : Pair Match p s x y) (gx : IGenerated x) : rank x ≤ Normalization.rank y := by
  induction y using (InvImage.wf Normalization.rank Ordinal.lt_wf).induction generalizing x with
  | h y ind =>
    have ih : Prior p s y := fun {_ v} lt g' gen => ind v lt g' gen
    rcases end_cases g with ⟨rfl,rfl⟩ | pay | ⟨k,T,U,f,l,r⟩
    · exact h
    · apply by_children
      intro m
      obtain ⟨v,pair,lt⟩ := pay m
      exact lt_of_le_of_lt (ih lt pair (.expand gx _)) lt
    obtain ⟨cut,bt,bu,kind⟩ := f.cases_leaf empty_pair hp hs l r
    rcases kind with rfl | wide | ⟨b,_,_,rx,ry,add⟩
    · have gt : IGenerated T := by rw [← zero_put l,← I_zero]; exact .expand gx _
      have hy : 0 < y.values.length := by simp [show y.values = _ from r]
      have hu := Normalization.rank_lt_step (expandY_step hy 0)
      rw [zero_put r] at hu
      exact three_compare bt bu (ih hu cut gt) l r
    · apply by_positive
      intro m
      obtain ⟨v,pair,lt⟩ := big_step hp localSteps wideSteps f l r wide m
      exact lt_of_le_of_lt (ih lt pair (.expand gx _)) lt
    · exact two_compare ih gx l r cut rx ry add

end ZeroY.IBMS.Price
