import R5IBPricePath
namespace ZeroY.IBMS.Price
open Gap
set_option autoImplicit false

variable {k : Nat} {x y : Expr}

def X (k : Nat) : Sequence := A k 2 ++ [4]
def Y (k : Nat) : Sequence := A k 2 ++ Z k 2
abbrev F₁ : Freeze := {(1,2)}

structure Four (l : Sequence) (k : Nat) : Prop where
  p1 : P l 0 1 = some 0
  q1 : P l 1 1 = some 0
  p2 : P l 0 2 = some 1
  q2 : P l 1 2 = some 0
  p3 : P l 0 3 = some 0
  q3 : P l 1 3 = some 0
  p4 : P l 0 4 = some 0
  q4 : P l 1 4 = some 0
  t1 : V l 2 1 = k-2
  t2 : V l 2 2 = 1
  t3 : V l 2 3 = k-2

theorem four {l : Sequence} {b : Nat} (hk : 4 ≤ k) (hl : Legal l)
    (pref : [1,k,k+2,k,b] <+: l) (lo : 3 ≤ b) (hi : b ≤ k) : Four l k := by
  obtain ⟨z,rfl⟩ := pref
  let t := [1,k,k+2,k,b] ++ z
  have l : 4 < t.length := by simp [t]
  have hx : t[0]?.getD 0 = 1 := rfl
  have s (r : Nat) (hr : r ≤ 2) := start (x:=t) (k:=k) (d:=2) (by decide) hk hl (by omega) hx rfl rfl (by omega : r ≤ k-2)
  have p : P t 0 3 = some 0 := by
    apply initial (by decide) (by change 1 < k; omega)
    intro j h h'
    rcases show j = 1 ∨ j = 2 by omega with rfl|rfl
    · exact le_rfl
    · exact Nat.le_add_right k 2
  have q : P t 0 4 = some 0 := by
    apply initial (by decide) (by change 1 < b; omega)
    intro j h h'
    rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl|rfl|rfl
    · exact hi
    · exact le_trans hi (Nat.le_add_right k 2)
    · exact hi
  have h (r : Nat) (hr : r ≤ 2) := run (n:=k) (i:=0) (by omega : 3 < t.length) hx rfl p
    (r:=r) (by omega) (by omega)
  exact ⟨(s 0 (by decide)).p1,(s 1 (by decide)).p1,(s 0 (by decide)).p2,(s 1 (by decide)).p2,
    p,(h 1 (by decide)).2,q,(run (n:=b) (i:=0) l hx rfl q (r:=1) (by decide) (by omega)).2,
    (s 2 le_rfl).v1,(s 2 le_rfl).v2,(h 2 le_rfl).1⟩

theorem xfour (hk : 4 ≤ k) (hx : x.values = X k) : Four x.values k :=
  four hk x.legal (b:=4) ⟨[],hx.symm⟩ (by decide) hk

theorem xsite (hk : 4 ≤ k) (hx : x.values = X k) : expansionSite x.values = some (2,0) := by
  have len : x.values.length-1 = 4 := by rw [hx]; rfl
  apply StrictPath.root_site (len.symm ▸ (xfour hk hx).p4) (k:=4) _ (by decide)
  rw [len,StrictPath.V,hx]; rfl

structure Nine (l : Sequence) (k : Nat) : Prop extends Four l k where
  p5 : P l 0 5 = some 4
  q5 : P l 1 5 = some 4
  p6 : P l 0 6 = some 5
  q6 : P l 1 6 = some 0
  p7 : P l 0 7 = some 4
  q7 : P l 1 7 = some 4
  p8 : P l 0 8 = some 4
  q8 : P l 1 8 = some 4
  t4 : V l 2 4 = 1
  t5 : V l 2 5 = k-2
  t6 : V l 2 6 = 1
  t7 : V l 2 7 = k-2
  t8 : V l 2 8 = 2

theorem nine (hk : 4 ≤ k) (hy : y.values = Y k) : Nine y.values k := by
  let l := y.values
  have h : Four l k := four hk y.legal (b:=3) ⟨[k+3,k+2+3,k+3,7],hy.symm⟩ (by decide) (by omega)
  have len : l.length = 9 := by dsimp [l]; rw [hy]; rfl
  have h0 : l[0]?.getD 0 = 1 := by rw [show l = Y k from hy]; rfl
  have h4 : l[4]?.getD 0 = 3 := by rw [show l = Y k from hy]; rfl
  have h5 : l[5]?.getD 0 = k+3 := by rw [show l = Y k from hy]; rfl
  have h6 : l[6]?.getD 0 = k+2+3 := by rw [show l = Y k from hy]; rfl
  have h7 : l[7]?.getD 0 = k+3 := by rw [show l = Y k from hy]; rfl
  have h8 : l[8]?.getD 0 = 7 := by rw [show l = Y k from hy]; rfl
  have p5 : P l 0 5 = some 4 := initial (by decide) (by omega) (by intros; omega)
  have p6 : P l 0 6 = some 5 := initial (by decide) (by omega) (by intros; omega)
  have p7 : P l 0 7 = some 4 := by
    apply initial (by decide) (by omega)
    intro i hi hi'; rcases show i=5 ∨ i=6 by omega with rfl|rfl <;> omega
  have p8 : P l 0 8 = some 4 := by
    apply initial (by decide) (by omega)
    intro i hi hi'; rcases show i=5 ∨ i=6 ∨ i=7 by omega with rfl|rfl|rfl <;> omega
  have v4 : V l 1 4 = 2 := by rw [step (r:=0) (by omega),h.p4]; simp [base,h4,h0]
  have v5 : V l 1 5 = k := by rw [step (r:=0) (by omega),p5]; simp [base,h5,h4]
  have v6 : V l 1 6 = 2 := by rw [step (r:=0) (by omega),p6]; simp [base,h6,h5]
  have v7 : V l 1 7 = k := by rw [step (r:=0) (by omega),p7]; simp [base,h7,h4]
  have v8 : V l 1 8 = 4 := by rw [step (r:=0) (by omega),p8]; simp [base,h8,h4]
  have q5 := keep p5 (by change V l 1 4 < V l 1 5; omega)
  have q7 := keep p7 (by change V l 1 4 < V l 1 7; omega)
  have q8 := keep p8 (by change V l 1 4 < V l 1 8; omega)
  have q6 : P l 1 6 = some 0 := by
    apply (next_iff (r:=0)).mpr
    refine ⟨.tail (.tail (.single p6) p5) h.p4,by rw [zero h0,v6]; decide,?_⟩
    intro j anc lt
    change V l 1 j < V l 1 6 at lt
    rcases YesMetaZFC.BMS.transGen_head anc with e|⟨z,e,anc⟩
    · rw [Option.some.inj (e.symm.trans p6)] at lt; omega
    rw [Option.some.inj (e.symm.trans p6)] at anc
    rcases YesMetaZFC.BMS.transGen_head anc with e|⟨z,e,anc⟩
    · rw [Option.some.inj (e.symm.trans p5)] at lt; omega
    rw [Option.some.inj (e.symm.trans p5)] at anc
    exact (root_only h.p4 anc).le
  change Nine l k
  refine ⟨h,p5,q5,p6,q6,p7,q7,p8,q8,?_,?_,?_,?_,?_⟩ <;>
    rw [step (r:=1) (by omega)] <;> simp [h.q4,q5,q6,q7,q8,v4,v5,v6,v7,v8,zero h0]

theorem ysite (hk : 4 ≤ k) (hy : y.values = Y k) : expansionSite y.values = some (2,4) := by
  have h := nine hk hy
  have len : y.values.length-1 = 8 := by rw [hy]; rfl
  apply (site_iff_unitDifference _ _ _).mpr
  rw [UnitDifference,len]
  exact ⟨keep h.q8 (by rw [h.t4,h.t8]; decide),by change V y.values 2 8 - V y.values 2 4 = 1; rw [h.t8,h.t4]⟩

theorem xtop (hk : 4 ≤ k) (hx : x.values = X k) :
    (mountainLayer x.values 2).values = [1,k-2,1,k-2,2] := by
  have h := xfour hk hx
  have l : x.values.length = 5 := by rw [hx]; rfl
  have f : x.values[0]?.getD 0 = 1 := by rw [hx]; rfl
  have t : V x.values 2 4 = 2 := by
    rw [step (r:=1) (by omega),h.q4]
    have a : V x.values 0 4 = 4 := by rw [hx]; rfl
    simp [step (r:=0) (j:=4) (by omega : 4 < x.values.length),h.p4,a,zero f]
  have len : (mountainLayer x.values 2).values.length = 5 := by rw [mountainLayer,layerAfter_length,l]
  refine seq_ext len ?_
  intro j hj
  rw [len] at hj
  change V _ _ j = _
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega with rfl|rfl|rfl|rfl|rfl
  exacts [zero f _,h.t1,h.t2,h.t3,t]

theorem ytop (hk : 4 ≤ k) (hy : y.values = Y k) :
    (mountainLayer y.values 2).values = [1,k-2,1,k-2,1,k-2,1,k-2,2] := by
  have h := nine hk hy
  have f : y.values[0]?.getD 0 = 1 := by rw [hy]; rfl
  have len : (mountainLayer y.values 2).values.length = 9 := by rw [mountainLayer,layerAfter_length,hy]; rfl
  refine seq_ext len ?_
  intro j hj
  rw [len] at hj
  change V _ _ j = _
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [zero f _,h.t1,h.t2,h.t3,h.t4,h.t5,h.t6,h.t7,h.t8]

set_option maxHeartbeats 800000 in
theorem parents (hk : 4 ≤ k) (hx : x.values = X k) (hy : y.values = Y k)
    {r : Nat} (hr : r < 2) (j : Nat) (hj : j < 16) :
    frozenParent x F₁ 0 r j = frozenParent y ∅ 4 r j := by
  have a := xfour hk hx
  have b := nine hk hy
  have l : x.values.length = 5 := by rw [hx]; rfl
  have m : y.values.length = 9 := by rw [hy]; rfl
  rcases show r=0 ∨ r=1 by omega with rfl|rfl <;>
    rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 by omega with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [frozenParent,copiedMountainParent,l,m,F₁,mountainParent_zero,
      a.p1,a.p2,a.p3,a.p4,a.q1,a.q2,a.q3,a.q4,b.p1,b.p2,b.p3,b.p4,b.p5,b.p6,b.p7,b.p8,
      b.q1,b.q2,b.q3,b.q4,b.q5,b.q6,b.q7,b.q8]

theorem rows (hk : 4 ≤ k) (hx : x.values = X k) (hy : y.values = Y k) (r : Nat) :
    frozenRow x F₁ 2 0 3 r = frozenRow y ∅ 2 4 2 r := by
  unfold frozenRow
  have top : copyMountainRow (mountainLayer x.values 2).values 0 (x.values.length-1) 3 =
      copyMountainRow (mountainLayer y.values 2).values 4 (y.values.length-1) 2 := by
    rw [xtop hk hx,ytop hk hy,hx,hy]; rfl
  rw [top]
  apply sumRow_foldr_congr_parent
  intro i hi j hj
  rw [ytop hk hy,hy] at hj
  exact parents hk hx hy (List.mem_range.mp (List.mem_of_mem_drop hi)) j hj

theorem source_eq (hk : 4 ≤ k) (hx : x.values = X k) (hy : y.values = Y k) :
    source x F₁ 0 = y := by
  have sx := xsite hk hx
  have sy := ysite hk hy
  have xl : x.values.length-1 = 4 := by rw [hx]; rfl
  have yl : y.values.length-1 = 8 := by rw [hy]; rfl
  have pre := List.prefix_iff_eq_take.mp (frozen_prefix y ∅ (by decide : 0 ≤ 2))
  rw [frozen_empty y 0,expandY_zero] at pre
  change y.values.take (y.values.length-1) = (frozen y ∅ 2).values.take (y.values.take (y.values.length-1)).length at pre
  rw [yl,hy,show ((Y k).take 8).length = 8 from rfl] at pre
  have last := StrictPath.first_value sy (m:=1) (F:=∅) (.inl rfl) (Nat.zero_le _) 8 yl.ge
  rw [yl,if_pos rfl] at last
  apply Expr.ext
  rw [source_values sx,xl,frozen_at_site sx,rows hk hx hy]
  change (frozenRow y ∅ 2 4 2 0).take 8 ++ [_] = y.values
  rw [← frozen_at_site sy,← pre,frozen_at_site sy]
  unfold StrictPath.W at last
  rw [last,StrictPath.V,hy]; rfl

theorem verified (hk : 4 ≤ k) (hx : x.values = X k) (hy : y.values = Y k) :
    VerifySource x F₁ 2 0 := by
  have xl : x.values.length-1 = 4 := by rw [hx]; rfl
  unfold VerifySource
  rw [source_eq hk hx hy,xl]
  refine ⟨ysite hk hy,by rw [hy]; rfl,fun r _ => rows hk hx hy r,?_⟩
  intro r hr j hj
  rw [frozen_at_site (xsite hk hx),frozenRow_length (xsite hk hx),xl] at hj
  exact parents hk hx hy hr j hj

theorem left_path (hk : 4 ≤ k) (hx : x.values = X k) :
    ∃ y, y.values = Y k ∧ Relation.TransGen YStep y x := by
  have b : High (A k 2) 4 := high_cons (l:=[k,k+2,k]) (by simp; omega) rfl
  obtain ⟨y,hy,p⟩ := start_path (d:=2) (k:=k) (by decide) hk hx ⟨[k],rfl⟩ b
  refine ⟨y,hy,(RankBridge.path_cases p).resolve_left ?_⟩
  intro e
  rw [e,hx] at hy
  simp [X,A,Z] at hy

theorem accepted (hk : 4 ≤ k) (hx : x.values = X k) : Accepted x 1 F₁ := by
  obtain ⟨y,hy,path⟩ := left_path hk hx
  have site := xsite hk hx
  have ver := verified hk hx hy
  have len : x.values.length-1 = 4 := by rw [hx]; rfl
  refine .inr ⟨by decide,?_,2,0,site,ver,.inr ?_⟩
  · intro e he
    obtain rfl := Finset.mem_singleton.mp he
    refine ⟨2,0,site,by decide,by decide,by decide,by rw [len]; decide,(xfour hk hx).q2,?_⟩
    rw [len]
    intro h
    exact (by decide : (2:Nat) ≠ 0) (root_only (xfour hk hx).p4 h)
  · rw [show 1 = 0+1 by rfl,ver.identity site,source_eq hk hx hy]
    exact ⟨(StrictPath.greedy_iff_strict _ _).mpr path,rfl⟩

end ZeroY.IBMS.Price
