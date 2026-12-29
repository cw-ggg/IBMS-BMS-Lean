import R5IBPriceSource
namespace ZeroY.IBMS.Price
open Gap
set_option autoImplicit false

variable {k j : Nat} {x y : Expr} {G : Freeze}

theorem actual (hk : 4 ≤ k) (hx : x.values = X k) (hg : Accepted x 1 G) (hj : j < 8) :
    V (frozen x G 1).values 1 j = StrictPath.W x G 2 0 1 1 j := by
  have hs := xsite hk hx
  have len : x.values.length-1 = 4 := by rw [hx]; rfl
  have h : j < (frozen x G 1).values.length := by rw [frozen_at_site hs,frozenRow_length hs,len]; exact hj
  have recu := StrictPath.copy_rec hs (m:=0) hg (by decide : 0 < 2)
    (by rw [len]; exact hj : j < x.values.length-1+1*(x.values.length-1-0))
  have e := StrictPath.row_rec (frozen x G 1) 0 h
  rw [hg.low (m:=0) hs (by decide) h] at e
  have eq : StrictPath.V (frozen x G 1) 0 = StrictPath.W x G 2 0 1 0 := by
    funext i
    change (frozen x G 1).values[i]?.getD 0 = _
    rw [frozen_at_site hs]; rfl
  rw [eq] at e
  exact Nat.add_right_cancel (e.symm.trans recu)

theorem exclude (hk : 4 ≤ k) (hx : x.values = X k) (hg : Accepted x 1 G)
    (hj : j = 1 ∨ j = 3) : (1,j) ∉ G := by
  intro bad
  have hs := xsite hk hx
  have u := xfour hk hx
  have len : x.values.length = 5 := by rw [hx]; rfl
  have h : 4+j < (frozen x G 1).values.length := by rw [frozen_at_site hs,frozenRow_length hs,len]; omega
  have p0 : P (frozen x G 1).values 0 (4+j) = some 4 := by
    unfold P; rw [hg.low (m:=0) hs (by decide) h]
    rcases hj with rfl|rfl <;> simp [frozenParent,copiedMountainParent,len,no_bottom hg,u.p1,u.p3]
  have p1 : frozenParent x G 0 1 (4+j) = some 0 := by
    rcases hj with rfl|rfl <;> simp [frozenParent,len,bad,u.q1,u.q3]
  have r := StrictPath.copy_rec hs (m:=0) hg (by decide : 1 < 2)
    (by rw [len]; omega : 4+j < x.values.length-1+1*(x.values.length-1-0))
  rw [p1,Option.map_some,Option.getD_some] at r
  have t : StrictPath.W x G 2 0 1 2 (4+j) = k-2 := by
    rw [StrictPath.W,frozenRow_top,xtop hk hx,len]
    rcases hj with rfl|rfl <;> rfl
  have w0 := StrictPath.first_value hs (m:=0) hg (by decide : 1 ≤ 2) 0 (by omega)
  have w4 := StrictPath.first_value hs (m:=0) hg (by decide : 1 ≤ 2) 4 (by omega)
  have v4 : StrictPath.V x 1 4 = 3 := by
    change V x.values 1 4 = 3
    rw [step (r:=0) (by omega),u.p4,hx]; rfl
  rw [if_neg (by omega),Nat.add_zero,StrictPath.V_zero x _ (by omega)] at w0
  rw [if_pos (by omega),v4] at w4
  have q := keep p0 (by
    rw [actual hk hx hg (by omega),actual hk hx hg (by omega)]
    simp only [Nat.reduceAdd] at r w0 w4 ⊢
    omega)
  unfold P at q; rw [hg.low (m:=0) hs (by decide) h,p1] at q; contradiction

theorem only (hk : 4 ≤ k) (hx : x.values = X k) (hg : Accepted x 1 G) : G = ∅ ∨ G = F₁ := by
  have sub : G ⊆ F₁ := by
    rintro ⟨r,i⟩ e
    obtain ⟨h,b,s,lo,hi,pos,lt,_⟩ := hg.allowed e
    rw [xsite hk hx] at s
    cases s
    simp only at lo hi pos lt
    rw [hx] at lt
    change i < 4 at lt
    obtain rfl : r = 1 := by omega
    by_cases eq : i = 2
    · subst i; exact Finset.mem_singleton_self _
    exact False.elim (exclude hk hx hg (by omega : i = 1 ∨ i = 3) e)
  by_cases e : G = ∅
  · exact .inl e
  obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr e
  have eq := Finset.mem_singleton.mp (sub hv)
  right
  exact Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr (eq ▸ hv))

theorem choice (hk : 4 ≤ k) (hx : x.values = X k) : selected x 1 = F₁ := by
  rcases only hk hx (selected_accepted x 1) with h|h
  · obtain ⟨y,hy,_⟩ := left_path hk hx
    have le := I_min (accepted hk hx)
    rw [I,h,frozen_empty,show 1 = 0+1 by rfl,(verified hk hx hy).identity (xsite hk hx),
      source_eq hk hx hy,expandY_zero] at le
    have pref := first_three (d:=2) (by decide) hk hx ⟨[k],rfl⟩
      (high_cons (l:=[k,k+2,k]) (b:=4) (by simp; omega) rfl).2
    obtain ⟨t,e⟩ := pref
    change (expandY x 1).values ≤ y.values.take (y.values.length-1) at le
    rw [← e,hy] at le
    exact False.elim (not_le.mpr (show (Y k).take ((Y k).length-1) < _ from
      List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons
        (List.Lex.rel (Nat.lt_succ_self (k+2+3))))))))) le)
  · exact h

theorem identity (hk : 4 ≤ k) (hx : x.values = X k) (hy : y.values = Y k) (m : Nat) :
    I x (m+1) = expandY y m := by
  rw [I,selected_eq,choice hk hx,(verified hk hx hy).identity (xsite hk hx),source_eq hk hx hy]

end ZeroY.IBMS.Price
