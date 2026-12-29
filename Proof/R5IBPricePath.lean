import R5IBPriceRank
namespace ZeroY.IBMS.Price
open RankBridge Relation StrictPath
set_option autoImplicit false

variable {k d : Nat} {a s x : Expr} {p : Sequence}

def Z (k d : Nat) : Sequence := [3,k+3,k+d+3,k+3,7]

theorem source_path (hk : 4 ≤ k) (hd : 2 ≤ d) {z : Nat} (hz : k+d+3 < z)
    (h : Below expandY a (p ++ [3,k+3,z])) : Below expandY a (p ++ Z k d) := by
  have b : Below expandY a ((p ++ [3,k+3]) ++ [z]) := by simpa using h
  have c := b.pair ordinary ordinary_two (by omega : 0 < k+3+1) (by omega : k+3+1 ≤ k+d+3) hz
  have c' : Below expandY a ((p ++ [3,k+3,k+d+3]) ++ [k+3+1]) := by simpa using c
  simpa [Z] using c'.pair ordinary ordinary_two (by decide : 0 < 7) hk_add (Nat.lt_succ_self (k+3))
  where hk_add : 7 ≤ k+3 := by omega

theorem first_three (hd : 2 ≤ d) (hk : d+2 ≤ k) (hx : x.values = p ++ [4])
    (hp : [1,k,k+d] <+: p) (floor : ∀ i, 0 < i → i < p.length → 4 ≤ p[i]?.getD 0) :
    (p ++ [3,k+3,k+d+4]) <+: (expandY x 1).values := by
  let n := p.length
  have h : 2 < n := hp.length_le
  have hl : x.values.length-1 = n := by simp [hx,n]
  have h₄ : V x 0 n = 4 := by
    change x.values[p.length]?.getD 0 = _
    rw [hx,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have h₀ := V_zero x 0 (by omega)
  have hpar : mountainParent x.values 0 n = some 0 := by
    apply bottom_parent (by omega) (by omega)
    intro i hi li
    rw [h₄]; change 4 ≤ x.values[i]?.getD 0
    rw [hx,List.getElem?_append_left li]; exact floor i hi li
  have hs : expansionSite x.values = some (2,0) := root_site (hl.symm ▸ hpar) (hl.symm ▸ h₄) (by decide)
  have start : ∀ r ≤ 2, Gap.Start x.values k d r := by
    have pref : [1,k,k+d] <+: x.values := hp.trans ⟨[4],hx.symm⟩
    obtain ⟨t,e⟩ := pref
    intro r hr
    apply Gap.start hd hk x.legal (by omega) <;> first | omega | rw [← e]; rfl
  have hf : Accepted x (0+1) ∅ := .inl rfl
  have first (r : Nat) (hr : r ≤ 2) : W x ∅ 2 0 1 r n = 3-r := by
    have v := first_value hs hf hr _ le_rfl
    rw [if_pos rfl,hl,(root_column (by omega : n < x.values.length) hpar h₄ (by omega : r+2 ≤ 4)).1] at v
    change W x ∅ 2 0 1 r n + 1 = 4-r at v
    omega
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
    first 1 (by decide),first 0 (by decide)] at a₁ a₀ b₁ b₀
  have h1 : W x ∅ 2 0 1 0 (n+1) = k+3 := by omega
  have h2 : W x ∅ 2 0 1 0 (n+2) = k+d+4 := by omega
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
  have h0 := first 0 (by decide)
  unfold W at h0 h1 h2
  rw [h0,h1,h2]; simp

def High (p : Sequence) (b : Nat) : Prop :=
  0 < p.length ∧ ∀ i, 0 < i → i < p.length → b ≤ p[i]?.getD 0

theorem high_cons {v l : Sequence} {b : Nat} (h : ∀ j ∈ l, b ≤ j) (e : v = 1 :: l) : High v b := by
  subst v
  refine ⟨Nat.zero_lt_succ _,?_⟩
  rintro (_|i) hi hi'
  · omega
  · have hl : i < l.length := Nat.lt_of_succ_lt_succ hi'
    simp only [List.getElem?_cons_succ,List.getElem?_eq_getElem hl,Option.getD_some]
    exact h _ (List.getElem_mem _)

theorem start_path (hd : 2 ≤ d) (hk : d+2 ≤ k) (hx : x.values = p ++ [4])
    (hp : [1,k,k+d] <+: p) (floor : High p 4) : Below expandY x (p ++ Z k d) := by
  have b : Below expandY x (expandY x 1).values := ⟨_,rfl,path_expand _ _ _⟩
  exact source_path (by omega) hd (Nat.lt_succ_self _)
    (b.prefix ordinary (first_three hd hk hx hp floor.2))

private theorem small_two : expandYRaw [1,4,6,4] 2 = [1,4,6,3,7,10,6,11,15] := by decide +kernel
private theorem small_expansion : expandYRaw [1,4,6,3,7,10,4] 1 = [1,4,6,3,7,10,3,7,10] := by decide +kernel

theorem right_path (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = Gap.A k d) :
    ∃ s z, High s.values 3 ∧ rank a ≤ Normalization.rank s ∧
      z.values = s.values ++ Z k d ∧ TransGen YStep z a := by
  let t : Expr := ⟨Gap.S k d,Gap.legalS hd hk⟩
  have ht : t.values = Gap.S k d := rfl
  have hle := (Gap.strict_rank hd hk ha ht).1
  have aux (s : Expr) (hs : High s.values 3) (lt : Path expandY t s)
      (p : Below expandY a (s.values ++ Z k d)) :
      ∃ s z, High s.values 3 ∧ rank a ≤ Normalization.rank s ∧
        z.values = s.values ++ Z k d ∧ TransGen YStep z a := by
    obtain ⟨z,e,q⟩ := p
    refine ⟨s,z,hs,le_trans hle (path_le lt),e,(path_cases q).resolve_left ?_⟩
    intro he
    rw [he,ha] at e
    have he' := congrArg List.length e
    simp [Gap.A,Z] at he'
  by_cases big : 5 ≤ k
  · obtain ⟨v,ev,pv⟩ := strict_four hd hk ha ht
    have bg : 4 ≤ Gap.b k := by have := Gap.b_gt (by omega : 2 ≤ k); omega
    have h (l : Nat) (hl : l ≤ 4) : High t.values l := by
      rw [ht,Gap.S]; exact high_cons (by simp; omega) rfl
    apply aux t (h 3 (by decide)) .refl
    obtain ⟨z,e,q⟩ := start_path hd hk ev (by rw [ht]; exact ⟨[k-1,Gap.b k,Gap.b k+d,Gap.b k],rfl⟩)
      (h 4 le_rfl)
    exact ⟨z,e,q.trans pv.to_reflTransGen⟩
  · obtain rfl : k = 4 := by omega
    obtain rfl : d = 2 := by omega
    let s : Expr := ⟨[1,4,6,3,7,10],by simp [Legal]⟩
    have hst : Path expandY t s := by
      have b : Below expandY s ([1,4,6,3,7] ++ [10]) := ⟨s,rfl,.refl⟩
      obtain ⟨v,e,q⟩ := b.pair ordinary ordinary_two (by decide : 0 < 7)
        (by decide : 7 ≤ 9) (by decide)
      rwa [show v = t from Expr.ext e] at q
    apply aux s (high_cons (l:=[4,6,3,7,10]) (by simp) rfl) hst
    have e₂ : (expandY a 2).values = [1,4,6,3,7,10,6,11,15] := by
      rw [expandY_values,ha]; exact small_two
    have b : Below expandY a (expandY a 2).values := ⟨_,rfl,path_expand _ _ _⟩
    have c : Below expandY a (s.values ++ [6]) := b.prefix ordinary ⟨[11,15],e₂.symm⟩
    obtain ⟨u,eu,pu⟩ := c.lower ordinary ordinary_two (by decide : 0 < 4) (by decide)
    apply source_path (by decide) hd (by decide : 4+2+3 < 10)
    exact ⟨expandY u 1,by rw [expandY_values,eu]; exact small_expansion,(path_expand _ _ _).trans pu⟩

end ZeroY.IBMS.Price
