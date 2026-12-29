import R5IBPriceRoot
namespace ZeroY.IBMS.Price
open Tree RankBridge StrictPath
set_option autoImplicit false

variable {p s x y : Expr} {k d : Nat}

theorem three_five_path {E : Expr → Nat → Expr} (L : Laws E) (H : Two E)
    (hd : 2 ≤ d) (hk : d+2 ≤ k) (hp : p.values = Gap.A k d) (hx : Put p [4] x) :
    Below E x (p.values ++ [3,5]) := by
  obtain ⟨F,hf,eq⟩ := H x
  have l : x.values.length-1 = 4 := by rw [show x.values = _ from hx,hp]; rfl
  have pre : x.values = [1,k,k+d,k,4] := by rw [show x.values = _ from hx,hp]; rfl
  have p4 : mountainParent x.values 0 4 = some 0 := by
    apply Gap.initial (by decide) (by rw [pre]; exact (by decide : 1 < 4))
    intro i hi hi'
    rw [pre]
    rcases show i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl <;>
      simp <;> omega
  have hs : expansionSite x.values = some (2,0) := by
    apply root_site (l.symm ▸ p4) (k:=4) _ (by decide)
    rw [l,V,pre]; rfl
  have st := Gap.start hd hk x.legal (by rw [pre]; exact (by decide : 2 < 5))
    (by rw [pre]; rfl) (by rw [pre]; rfl) (by rw [pre]; rfl) (by omega : 2 ≤ k-2)
  have htop : W x F 2 0 2 2 5 = k-2 := by
    have cp := copyMountainRow_getD_copy (show x.values.length-1 ≤ (mountainLayer x.values 2).values.length by
      simp [mountainLayer,layerAfter_length]) (expansionSite_root_lt hs) (by decide : 1 ≤ 2)
      (show 1 < x.values.length-1-0 by omega)
    rw [l] at cp
    rw [W,frozenRow_top,l]
    exact cp.trans st.v1
  have h4 := first_value hs (m:=1) hf (Nat.zero_le _) _ le_rfl
  rw [if_pos rfl,l] at h4
  have v4 : V x 0 4 = 4 := by rw [V,pre]; rfl
  rw [v4] at h4
  have r (i : Nat) (hi : i < 2) := copy_rec hs (m:=1) hf hi
    (show 5 < x.values.length-1+2*(x.values.length-1-0) by omega)
  have w1 := r 1 (by decide)
  have w0 := r 0 (by decide)
  have pp := next_parent hs hf
  rw [l] at pp
  rw [pp,Option.map_some,Option.getD_some] at w0
  simp only [Nat.reduceAdd] at h4 w0 w1
  have e4 : W x F 2 0 2 0 4 = 3 := by omega
  have e5 : 5 ≤ W x F 2 0 2 0 5 := by omega
  have hpre := List.prefix_iff_eq_take.mp (frozen_prefix x F (by decide : 0 ≤ 2))
  change (expandY x 0).values = (frozen x F 2).values.take (expandY x 0).values.length at hpre
  rw [zero_put hx] at hpre
  have len : p.values.length = 4 := by rw [hp]; rfl
  rw [len] at hpre
  have last : ((p.values ++ [3]) ++ [W x F 2 0 2 0 5]) <+: (frozen x F 2).values := by
    rw [List.prefix_iff_eq_take,List.length_append,List.length_append,len]
    have l' : 5 < (frozen x F 2).values.length := by rw [frozen_at_site hs,frozenRow_length hs]; omega
    change _ = (frozen x F 2).values.take (4+1+1)
    rw [take_step _ 5 l',take_step _ 4 (by omega),← hpre,frozen_at_site hs]
    unfold W at e4
    rw [e4]; rfl
  have b : Below E x (frozen x F 2).values := ⟨_,rfl,eq ▸ path_expand E x 2⟩
  simpa using (b.prefix L last).lower L H (by decide : 0 < 5) e5

theorem five_common (hd : 2 ≤ d) (hk : d+2 ≤ k) (hp : p.values = Gap.A k d) :
    ∃ x, Put p [3,5] x ∧ IGenerated x ∧ YGenerated x := by
  obtain ⟨u,e,gi,gy⟩ := common_four hd hk hp
  obtain ⟨v,ev,pv⟩ := three_five_path laws improved_two hd hk hp e
  obtain ⟨w,ew,pw⟩ := three_five_path ordinary ordinary_two hd hk hp e
  obtain rfl : w = v := Expr.ext (ew.trans ev.symm)
  obtain ⟨n,pn⟩ := (generated_iff _).mp gi
  obtain ⟨m,pm⟩ := (ordinary_domain _).mp gy
  exact ⟨_,ev,(generated_iff _).mpr ⟨n,pv.trans pn⟩,(ordinary_domain _).mpr ⟨m,pw.trans pm⟩⟩

theorem five_bound (hd : 2 ≤ d) (hk : d+2 ≤ k) (hp : p.values = Gap.A k d)
    (hx : Put p [3,5] x) : rank x < Normalization.rank p := by
  obtain ⟨s,z,hs,le,hz,path⟩ := right_path hd hk hp
  have pre : (s.values ++ [3]) ++ [k+3] <+: z.values := ⟨[k+d+3,k+3,7],by rw [hz,Z]; simp⟩
  have b : Below expandY z z.values := ⟨_,rfl,.refl⟩
  obtain ⟨y,hy,q⟩ := (b.prefix ordinary pre).lower ordinary ordinary_two (by decide : 0 < 5) (by omega)
  have bys : Base p := by
    change High p.values 3
    rw [hp]; exact high_cons (l:=[k,k+d,k]) (by simp; omega) rfl
  have cmp := five_compare bys hs le hx (y:=y) (by rw [Put,hy]; simp)
  exact lt_of_le_of_lt (cmp.trans (path_le q)) (ordinary.rank_lt_path path)

theorem five_interval (hd : 2 ≤ d) (hk : d+2 ≤ k) (hp : p.values = Gap.A k d) :
    ∃ x, Put p [3,5] x ∧ IGenerated x ∧ YGenerated x ∧ rank x < Normalization.rank p ∧
      ∀ z, IGenerated z → YGenerated z → ¬ ExprLt z p → ¬ ExprLt x z → iRank (encode z) < bRank (encode z) := by
  obtain ⟨x,hx,gi,gy⟩ := five_common hd hk hp
  have cmp := five_bound hd hk hp hx
  exact ⟨x,hx,gi,gy,cmp,fun _ => sandwich (common hd hk hp).2 gi cmp⟩

open YesMetaZFC.BMS in
theorem native_five {L H : ValidArray} (hd : 2 ≤ d) (hk : d+2 ≤ k) (hl : L.raw = Gap.raw k d)
    (hr : H.raw = encodeRaw [1,k,k+d,k,3,5]) : StrictInterval L H := by
  let p : Expr := ⟨Gap.A k d,Gap.legalA hd hk⟩
  have hp : p.values = Gap.A k d := rfl
  obtain ⟨x,hx,gi,gy,cmp,_⟩ := five_interval hd hk hp
  have hL : L = encode p := ValidArray.ext (hl.trans (Gap.matrix hd hk hp).symm)
  have hH : H = encode x := ValidArray.ext (by rw [hr,encode_raw_eq_encodeRaw,show x.values = _ from hx,hp]; rfl)
  rw [hL,hH]
  obtain ⟨pi,py⟩ := common hd hk hp
  obtain ⟨u,hu,hu'⟩ := split_put (l:=[3]) (u:=[5]) hx
  exact native_interval pi py gi gy (exprLt_trans (snoc_lt hu) (snoc_lt hu')) cmp

end ZeroY.IBMS.Price
