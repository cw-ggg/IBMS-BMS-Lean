import R5IBMoreWindow

/-! 末 5 的展开在两套实际规则下都能到达前缀接 4,k+5。 -/
namespace ZeroY.IBMS.Next
open Tree Price RankBridge StrictPath More
set_option autoImplicit false
variable {E : Expr → Nat → Expr} {x s p : Expr} {k t : Nat} {u : Sequence}

theorem up_five (L : Laws E) (H : Two E) (hk : 5 ≤ k)
    (path : Path E s x) (hs : s.values = u ++ [5]) (len : 1 < u.length)
    (hi : High u 5) (val : u[1]?.getD 0 = k) : Below E x (u ++ [4,k+5]) := by
  have le : s.values.length-1 = u.length := by simp [hs]
  have v0 : s.values[0]?.getD 0 = 1 := V_zero s 0 (by omega)
  have v1 : V s 0 1 = k := by
    change s.values[1]?.getD 0 = _
    rw [hs,List.getElem?_append_left len,val]
  have e : V s 0 (s.values.length-1) = 5 := by
    change s.values[s.values.length-1]?.getD 0 = _
    rw [le,hs,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have p0 : mountainParent s.values 0 (s.values.length-1) = some 0 := by
    apply bottom_parent (by omega) (by rw [e]; change s.values[0]?.getD 0 < 5; omega)
    intro j a b
    rw [e]; change 5 ≤ s.values[j]?.getD 0
    rw [le] at b
    rw [hs,List.getElem?_append_left b]; exact hi.2 j a b
  have p1 : mountainParent s.values 0 1 = some 0 :=
    bottom_parent (by decide) (by rw [v1]; change s.values[0]?.getD 0 < k; omega) (by intros; omega)
  have site : expansionSite s.values = some (3,0) := root_site p0 e (by decide)
  obtain ⟨F,hf,ef⟩ := H s
  let i := s.values.length-1
  let z := frozen s F 2
  have ri : 1 < i := by unfold i; omega
  have nc : i+1 < i+2*(i-0) := by omega
  have nz : i+1 < z.values.length := by
    unfold z; rw [frozen_at_site site,frozenRow_length site]; exact nc
  have cv : V z 3 (i+1) = k-3 := by
    rw [show V z 3 (i+1) = W s F 3 0 2 3 (i+1) from actual_row site hf le_rfl nc,W,frozenRow_top]
    have hlen : i ≤ (mountainLayer s.values 3).values.length := by simp [mountainLayer,layerAfter_length,i]
    have h := copyMountainRow_getD_copy hlen (by omega : 0 < i) (by decide : 1 ≤ 2) (by omega : 1 < i-0)
    simp only [Nat.one_mul,Nat.zero_add,Nat.sub_zero] at h
    exact h.trans (root_column (by omega) p1 v1 (by omega : 3+2 ≤ k)).1
  have at_least (j : Nat) (_hj : 1 ≤ j) (hj' : j ≤ 2) : V z (j+1) (i+1) + 1 ≤ V z j (i+1) := by
    have p := frozenParent_at s F j 0 0 1 i (by simp [i]) (by omega)
    have q := (root_column (by omega) p1 v1 (by omega : j+2 ≤ k)).2
    simp only [Nat.zero_mul,Nat.add_zero,one_ne_zero,↓reduceIte,Nat.zero_add,q,Nat.one_mul,
      Nat.not_lt_zero,Option.map_some] at p
    have rec' := row_rec z j nz
    have pa : mountainParent z.values j (i+1) = frozenParent s F 0 j (i+1) := hf.low site (by omega) nz
    rw [pa,p] at rec'
    have pos : 0 < V z j i := LocalFreeze.pos z j (by omega)
    have start := V_zero z j (by omega)
    split at rec' <;> simp only [Option.map_some,Option.getD_some] at rec' <;> omega
  have mid : V z 1 i = 3 := by
    have m := first_value site hf (by decide : 1 ≤ 3) _ le_rfl
    rw [if_pos rfl,(root_column (by omega) p0 e (by decide : 1+2 ≤ 5)).1] at m
    rw [show V z 1 i = W s F 3 0 2 1 i from actual_row site hf (by decide) (by exact (Nat.lt_succ_self i).trans nc)]
    exact Nat.succ.inj m
  have pm : mountainParent z.values 0 (i+1) = some i := (hf.low site (by decide) nz).trans (next_parent site hf)
  have g := at_least 2 (by decide) le_rfl
  have h := at_least 1 le_rfl (by decide)
  simp only [Nat.reduceAdd] at g h
  have pp : mountainParent z.values 1 (i+1) = some i := Gap.keep pm
    (show V z 1 i < V z 1 (i+1) by omega)
  have d1 := row_rec z 1 nz
  rw [pp,Option.map_some,Option.getD_some,mid] at d1
  have start : V z 0 i = 4 := by
    have m := first_value site hf (by decide : 0 ≤ 3) _ le_rfl
    rw [if_pos rfl,e] at m
    rw [show V z 0 i = W s F 3 0 2 0 i from actual_row site hf (by decide) (by exact (Nat.lt_succ_self i).trans nc)]
    exact Nat.succ.inj m
  have d0 := row_rec z 0 nz
  rw [pm,Option.map_some,Option.getD_some,start] at d0
  simp only [Nat.reduceAdd] at d0 d1
  have bound : k+5 ≤ V z 0 (i+1) := by omega
  have pre : u <+: z.values := by
    have b := frozen_prefix s F (by decide : 0 ≤ 2)
    change (expandY s 0).values <+: z.values at b
    rw [expandY_zero] at b
    change s.values.take _ <+: _ at b
    rwa [le,hs,List.take_left] at b
  have pre' : u ++ [4] ++ [V z 0 (i+1)] <+: z.values := by
    have li : i = u.length := le
    rw [List.prefix_iff_eq_take,List.length_append,List.length_append,List.length_singleton,List.length_singleton,
      ← li,take_step _ _ nz,take_step _ i (by omega)]
    change _ = z.values.take i ++ [V z 0 i] ++ [V z 0 (i+1)]
    rw [start,li,← List.prefix_iff_eq_take.mp pre]
  have b : Below E x z.values := ⟨_,rfl,(show Path E (frozen s F 2) s from ef ▸ path_expand E s 2).trans path⟩
  simpa using (b.prefix L pre').lower L H (by omega : 0 < k+5) bound

theorem seed_high (L : Laws E) (H : Two E) (M : Agrees E) (hk : 5 ≤ k) :
    Below E (Expr.seed k) (Gap.A k 2 ++ [4,k+5]) := by
  have high : Below E (Expr.seed k) ([1,k] ++ [b (k+1)-1]) :=
    ⟨_,(congrArg Expr.values (M _ _ (I_seed k 2))).trans (seed_two (by omega)),path_expand E (Expr.seed k) 2⟩
  have bound := b_lower (by omega : 4 ≤ k)
  have step : Below E (Expr.seed k) ([1] ++ [k] ++ [k+2] ++ [k+1]) :=
    high.pair L H (by omega : 0 < k+1) (by omega) (by rw [b_succ]; omega)
  have next : Below E (Expr.seed k) (Gap.A k 2 ++ [k+2]) := again M step (by simp) 1
  obtain ⟨s,e,path⟩ := next.lower L H (by decide : 0 < 5) (by omega)
  exact up_five L H hk path e (by simp [Gap.A]) (high_cons (l:=[k,k+2,k]) (by simp; omega) rfl) rfl

theorem common_high (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (ht : 0 < t) (bound : t ≤ k+5) :
    ∃ z, Put p [4,t] z ∧ IGenerated z ∧ YGenerated z := by
  have f (E) (L : Laws E) (H : Two E) (M : Agrees E) : Below E (Expr.seed k) (Gap.A k 2 ++ [4,t]) := by
    have h : Below E (Expr.seed k) (Gap.A k 2 ++ [4] ++ [k+5]) := by simpa using seed_high L H M hk
    simpa using h.lower L H ht bound
  obtain ⟨z,hz,pi⟩ := f _ laws improved_two direct_agrees
  obtain ⟨w,hw,pb⟩ := f _ ordinary ordinary_two ordinary_agrees
  rw [show w = z from Expr.ext (hw.trans hz.symm)] at pb
  exact ⟨_,by rw [Put,hp,hz],(generated_iff _).mpr ⟨_,pi⟩,(ordinary_domain _).mpr ⟨_,pb⟩⟩

end ZeroY.IBMS.Next
