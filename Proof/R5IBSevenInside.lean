import R5IBSevenSupport

/-! 末差 3 在第 1 行回到整体根，底行父允许在内部。 -/
namespace ZeroY.IBMS.Seven
open Tree Price RankBridge StrictPath More Relation
set_option autoImplicit false
variable {p : Sequence} {x t v : Expr} {k d b : Nat}

theorem first_inside (hd : 2 ≤ d) (hk : d+2 ≤ k) (hx : x.values = p ++ [b+3])
    (hp : [1,k,k+d] <+: p) (hs : expansionSite x.values = some (2,0))
    (one : V x 1 p.length = 3) :
    (p ++ [b+2,b+2+k,b+2+k+d+1]) <+: (expandY x 1).values := by
  let n := p.length
  have h : 2 < n := hp.length_le
  have hl : x.values.length-1 = n := by simp [hx,n]
  have start : ∀ r ≤ 2, Gap.Start x.values k d r := by
    have pref : [1,k,k+d] <+: x.values := hp.trans ⟨[b+3],hx.symm⟩
    obtain ⟨t,e⟩ := pref
    intro r hr
    apply Gap.start hd hk x.legal (by omega) <;> first | omega | rw [← e]; rfl
  have hf : Accepted x (0+1) ∅ := .inl rfl
  have first₀ : W x ∅ 2 0 1 0 n = b+2 := by
    have v := first_value hs hf (by decide : 0 ≤ 2) _ le_rfl
    rw [if_pos rfl,hl,show V x 0 n = b+3 by
      change x.values[p.length]?.getD 0 = _
      rw [hx,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl] at v
    exact Nat.succ.inj v
  have first₁ : W x ∅ 2 0 1 1 n = 2 := by
    have v := first_value hs hf (by decide : 1 ≤ 2) _ le_rfl
    rw [if_pos rfl,hl,one] at v
    exact Nat.succ.inj v
  have top (j : Nat) (hj : j ≤ 2) : W x ∅ 2 0 1 2 (n+j) = Gap.V x.values 2 j := by
    have cp := copyMountainRow_getD_copy (show x.values.length-1 ≤ (mountainLayer x.values 2).values.length by
      simp [mountainLayer,layerAfter_length]) (expansionSite_root_lt hs) (by decide : 1 ≤ 1)
      (show j < x.values.length-1-0 by omega)
    rw [W,frozenRow_top]; simpa [hl,Gap.V] using cp
  have par (r j : Nat) (hj : 0 < j) (h2 : j ≤ 2) (q : Nat)
      (hpj : Gap.P x.values r j = some q) : frozenParent x ∅ 0 r (n+j) = some (n+q) := by
    have e := frozenParent_at x ∅ r 0 0 j n (by omega) (by omega)
    unfold Gap.P at hpj
    simpa [hl,hpj,hj.ne',Nat.add_comm q] using e
  have recu (r j : Nat) (hr : r < 2) (hj : j ≤ 2) := copy_rec hs hf hr
    (show n+j < x.values.length-1+(0+1)*(x.values.length-1-0) by omega)
  have a₁ := recu 1 1 (by decide) (by decide)
  have a₀ := recu 0 1 (by decide) (by decide)
  have b₁ := recu 1 2 (by decide) (by decide)
  have b₀ := recu 0 2 (by decide) (by decide)
  have e₁ : Gap.P x.values 1 2 = some 0 := by rw [(start 1 (by decide)).p2]; simp [Gap.edge,show 1 < d by omega]
  have e₀ : Gap.P x.values 0 2 = some 1 := (start 0 (by decide)).p2
  simp only [Nat.reduceAdd,par 1 1 (by decide) (by decide) 0 (start 1 (by decide)).p1,
    par 0 1 (by decide) (by decide) 0 (start 0 (by decide)).p1,par 1 2 (by decide) (by decide) 0 e₁,
    par 0 2 (by decide) (by decide) 1 e₀,Option.map_some,Option.getD_some,Nat.add_zero,
    top 1 (by decide),top 2 (by decide),(start 2 le_rfl).v1,(start 2 le_rfl).v2,Gap.diff,if_neg (by decide : ¬ (2:Nat) = 0),
    first₁,first₀] at a₁ a₀ b₁ b₀
  have h1 : W x ∅ 2 0 1 0 (n+1) = b+2+k := by omega
  have h2 : W x ∅ 2 0 1 0 (n+2) = b+2+k+d+1 := by omega
  have pre := List.prefix_iff_eq_take.mp (ordinary_prefix x (by decide : 0 ≤ 1))
  rw [expandY_zero] at pre
  change x.values.take (x.values.length-1) = (expandY x 1).values.take (x.values.take (x.values.length-1)).length at pre
  rw [hl,hx,List.take_left] at pre
  have len : n+2 < (expandY x 1).values.length := by
    rw [← frozen_empty,frozen_at_site hs,frozenRow_length hs]; omega
  rw [List.prefix_iff_eq_take,List.length_append]
  change _ = (expandY x 1).values.take (n+2+1)
  rw [take_step _ _ len,take_step _ (n+1) (by omega),take_step _ n (by omega),← pre,
    ← frozen_empty,frozen_at_site hs]
  have h0 := first₀
  unfold W at h0 h1 h2
  rw [h0,h1,h2]; simp

/-- 第 3 列及以后任一不被更低值隔断的 b。 -/
theorem tall (hk : 5 ≤ k) {i : Nat} (ht : [1,k,k+2,k-1] <+: x.values)
    (hi : i < x.values.length) (lo : 3 < i) (val : V x 0 i = Gap.b k)
    (high : ∀ j, 3 < j → j < i → Gap.b k ≤ V x 0 j) :
    (∀ r, r ≤ k-2 → V x r 3 = k-1-r ∧ (r < k-2 → mountainParent x.values r 3 = some 0)) ∧
    ∀ r, r ≤ k-2 → V x r i = Gap.b (k-r) ∧ mountainParent x.values r i = some 3 := by
  have v : V x 0 3 = k-1 := by obtain ⟨_,e⟩ := ht; rw [V,← e];rfl
  have g : mountainParent x.values 0 3 = some 0 := by
    apply bottom_parent (by decide) (by rw [v,V_zero x 0 (by omega)];omega)
    intro j l h
    obtain ⟨_,e⟩ := ht
    change V x 0 3 ≤ x.values[j]?.getD 0
    rw [v,← e]
    rcases (show j=1 ∨ j=2 by omega) with rfl|rfl <;> simp; omega
  have h3 (r : Nat) (lr : r ≤ k-2) : V x r 3 = k-1-r ∧ (r < k-2 → mountainParent x.values r 3 = some 0) := by
    have pre (t : Nat) (lt : t < k-2) := root_column (by omega : 3 < x.values.length) g v (by omega : t+2 ≤ k-1)
    refine ⟨?_,fun lt => (pre r lt).2⟩
    cases r with
    | zero => exact v
    | succ r =>
      obtain ⟨a,c⟩ := pre r (by omega)
      have e := row_rec x r (by omega : 3 < x.values.length)
      rw [c,Option.map_some,Option.getD_some,a,V_zero x _ (by omega)] at e; omega
  refine ⟨h3,?_⟩
  intro r hr
  induction r with
  | zero =>
    exact ⟨val,bottom_parent lo (by rw [v,val]; exact Gap.b_gt (by omega)) (fun j a b => val ▸ high j a b)⟩
  | succ r ih =>
    obtain ⟨a,c⟩ := ih (by omega)
    have u : V x (r+1) i = Gap.b (k-(r+1)) := by
      have e := row_rec x r hi
      rw [c,Option.map_some,Option.getD_some,a,(h3 r (by omega)).1,Gap.b_step (by omega : r < k-2)] at e
      exact Nat.add_right_cancel e.symm
    refine ⟨u,Gap.keep c ?_⟩
    change V x (r+1) 3 < V x (r+1) i
    rw [u,(h3 _ hr).1,show k-1-(r+1) = k-(r+1)-1 by omega]
    exact Gap.b_gt (by omega)

theorem floor_one (hk : 5 ≤ k) : 3 ≤ Gap.b (k-1) := by
  have := Gap.b_gt (by omega : 2 ≤ k-1); omega

theorem cap_start (hk : 5 ≤ k) (ht : t.values = trunk k) (hx : Put t (body k) x) :
    Below expandY x (t.values ++ [Gap.b k] ++ [Gap.b k+2,Gap.b k+2+k,Gap.b k+2+k+2+1]) := by
  let b := Gap.b k
  have eq : x.values = [1,k,k+2,k-1,b,b+3,b,b+3,b,b+3] := by rw [show x.values = _ from hx,ht];rfl
  have len : x.values.length = 10 := by rw [eq];rfl
  have pos : 8 < x.values.length := by omega
  obtain ⟨a,g⟩ := tall hk (x:=x) ⟨[b,b+3,b,b+3,b,b+3],eq.symm⟩ pos (by decide)
    (by rw [V,eq];rfl) (by
      intro j lo hi
      change Gap.b k ≤ x.values[j]?.getD 0
      rw [eq]; rcases (show j=4 ∨ j=5 ∨ j=6 ∨ j=7 by omega) with rfl|rfl|rfl|rfl <;> simp [b])
  have pa : Gap.P x.values 0 9 = some 8 := Gap.initial (by decide) (by rw [eq]; exact Nat.lt_add_of_pos_right (by decide : 0 < 3)) (by intros; omega)
  have one : Gap.V x.values 1 9 = 3 := by rw [Gap.step (r:=0) (by omega),pa];simp [Gap.base,eq]
  have v₀ : Gap.V x.values 1 0 = 1 := V_zero x 1 (by omega)
  have u := (g 0 (by omega)).2
  have w := (a 0 (by omega)).2 (by omega)
  have p₁ : Gap.P x.values 1 9 = some 0 := by
    refine Gap.next_iff.mpr ⟨.tail (.tail (.single pa) u) w,by rw [v₀,one]; decide,?_⟩
    intro i anc lt
    change V x 1 i < V x 1 9 at lt
    have v9 : V x 1 9 = 3 := one
    rcases Forest.ancestor_eq_or_below_parent pa anc with rfl|h
    · rw [(g 1 (by omega)).1] at lt;have := floor_one hk;omega
    rcases Forest.ancestor_eq_or_below_parent u h with rfl|h'
    · rw [(a 1 (by omega)).1] at lt;omega
    exact (Gap.root_only w h').le
  have v₂ : Gap.V x.values 2 9 = 2 := by rw [Gap.step (r:=1) (by omega),p₁];simp [one,v₀]
  have st : LocalFreeze.Site x 9 0 1 := ⟨by omega,p₁,Gap.keep p₁
    (by rw [v₂,show Gap.V x.values 2 0 = 1 from V_zero x 2 (by omega)];decide),v₀,one⟩
  have h : Below expandY x (expandY x 1).values := ⟨_,rfl,path_expand _ _ _⟩
  exact h.prefix ordinary (first_inside (d:=2) le_rfl (by omega) (by rw [show x.values = _ from hx]; simp [body])
    (by rw [ht];exact ⟨[k-1,b,b+3,b,b+3,b],rfl⟩) st.site (by rw [ht]; exact one))

end ZeroY.IBMS.Seven
