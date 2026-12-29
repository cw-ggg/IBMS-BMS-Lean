import R5IBCoreSource

/-! 正参数的祖先筛查。 -/
namespace ZeroY.IBMS
open YesMetaZFC.BMS ZeroY.BMS
set_option autoImplicit false

theorem site_context {s : Expr} {h y : Nat} (hs : expansionSite s.values = some (h,y)) :
    ∃ c : ExpansionContext (encode s), c.maximalRow = h ∧ c.parentColumn = y ∧
      c.lastIndex = s.values.length-1 := by
  cases he : maximalParentRow (encode s).raw with
  | none => rw [(expansionSite_none_iff s).mpr he] at hs; contradiction
  | some r =>
    obtain ⟨c⟩ := exists_expansionContext_of_maximalParentRow_eq_some he
    rw [expansionSite_of_context s c, Option.some.injEq, Prod.mk.injEq] at hs
    have hl := c.array_length
    rw [encode_length] at hl
    exact ⟨c,hs.1,hs.2,by omega⟩

theorem ordinary_low {s : Expr} {h y : Nat} (hs : expansionSite s.values = some (h,y))
    {m r j : Nat} (hr : r < h) (hj : j < (expandY s m).values.length) :
    mountainParent (expandY s m).values r j = frozenParent s ∅ y r j := by
  obtain ⟨c,hh,hy,hx⟩ := site_context hs
  rw [← bms_parent_encode_mountain, encode_expandY]
  rw [expandY_length] at hj
  rw [parent_expand_eq_copiedMountainParent c (hh.symm ▸ hr) hj, bms_parent_encode_mountain,
    hy,hx,frozenParent_empty]

theorem VerifySource.low {s : Expr} {F : Freeze} {h y : Nat}
    (hv : VerifySource s F h y) (hs : expansionSite s.values = some (h,y))
    {m r j : Nat} (hr : r < h) (hj : j < (frozen s F (m+1)).values.length) :
    mountainParent (frozen s F (m+1)).values r j = frozenParent s F y r j := by
  rw [hv.identity hs] at hj ⊢
  rw [ordinary_low hv.1 hr hj, hv.parents hs hr]

theorem ancestor_iff (s : Expr) (r j p : Nat) :
    Forest.Ancestor (mountainParent s.values r) j p ↔
      isAncestor (encode s).raw r p j = true := by
  rw [isAncestor, bms_parent_encode_mountain]
  exact (Forest.ancestorChain_contains_iff (fun hp => layerParent_some_lt hp)).symm

variable {a b : ValidArray}

theorem copy_root_chain (c : ExpansionContext a) {r m k : Nat}
    (hr : r < c.maximalRow) (hk : k ≤ m) (hp : 0 < k) :
    isAncestor (a.expand m).raw r c.parentColumn (c.copyPosition k 0) = true := by
  have step (q : Nat) (hq : q+1 ≤ m) : isAncestor (a.expand m).raw r
      (c.copyPosition q 0) (c.copyPosition (q+1) 0) = true := by
    rw [← isAncestor_expand_indices c hq
      (c.copyPosition_lt_length (Nat.le_refl (q+1)) c.blockLength_pos) r]
    have hb := (c.lemma25_all (q+1) r).previous_to_next (by omega) hr c.blockLength_pos
    simp only [Nat.add_sub_cancel, Nat.add_zero] at hb
    rw [← hb]
    exact isAncestor_of_lt_row hr (direct_parent_isAncestor c.parent_eq)
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k = 0
    · subst k
      simpa only [ExpansionContext.copyPosition_zero,Nat.add_zero] using step 0 hk
    · exact isAncestor_trans (ih (by omega) (by omega)) (step k hk)

/-- 非空方案的一条低行真实父边若冻结，普通侧对应链先到本块首，再回旧根。 -/
theorem VerifySource.low_ancestor {s : Expr} {F : Freeze} {h y : Nat}
    (hv : VerifySource s F h y) (hs : expansionSite s.values = some (h,y))
    (ha : ∀ e ∈ F, Candidate s e.1 e.2)
    {m r j p : Nat} (hr : r < h) (hj : j < (frozen s F (m+1)).values.length)
    (hp : mountainParent (frozen s F (m+1)).values r j = some p) :
    Forest.Ancestor (mountainParent (expandY s (m+1)).values r) j p := by
  rw [hv.low hs hr hj] at hp
  rw [frozen_length] at hj
  have direct (e : frozenParent s ∅ y r j = some p) :
      Forest.Ancestor (mountainParent (expandY s (m+1)).values r) j p :=
    .single ((ordinary_low hs hr hj).trans e)
  by_cases he : j < s.values.length-1
  · apply direct
    simpa only [frozenParent, Nat.not_le_of_lt he, false_and, ↓reduceIte] using hp
  obtain ⟨c,hh,hy,hx⟩ := site_context hs
  rw [expandY_length] at hj
  have hroot := c.parentColumn_lt_lastIndex
  obtain ⟨k,i,hk,hi,eq⟩ := c.exists_copyPosition_of_not_good hj (by omega)
  have hL : s.values.length-1-y = c.blockLength := by rw [← hx,← hy]; rfl
  have hk' : 0 < k := by
    by_contra! hk0
    rw [show k = 0 by omega, c.copyPosition_zero] at eq
    omega
  have eq' : j = s.values.length-1 + (k-1)*c.blockLength + i := by
    rw [eq, ExpansionContext.copyPosition, ExpansionContext.copyStart,
      Nat.sub_mul, Nat.one_mul]
    have hb := Nat.mul_le_mul_right c.blockLength hk'
    rw [Nat.one_mul] at hb
    omega
  rw [eq',frozenParent_at _ _ _ _ _ _ _ hL hi] at hp
  by_cases hf : (r, if i = 0 then s.values.length-1 else y+i) ∈ F
  · rw [if_pos hf] at hp
    obtain ⟨h',y',hs',_,_,_,hu,he',_⟩ := ha _ hf
    rw [hs] at hs'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hs')
    dsimp only at hu he'
    have hi' : i ≠ 0 := by intro hi0; simp [hi0] at hu
    simp only [hi',↓reduceIte] at hp he'
    rw [he'] at hp
    cases hp
    rw [ancestor_iff,encode_expandY,eq,← hy]
    apply isAncestor_trans (copy_root_chain c (by omega : r < c.maximalRow) hk hk')
    apply direct_parent_isAncestor
    rw [parent_copied_nonroot_of_le c hk r (Nat.pos_of_ne_zero hi') hi,
      bms_parent_encode_mountain,hy,he',Option.map_some,← hy]
    exact congrArg some (copyColumn_local c k 0)
  · rw [if_neg hf] at hp
    apply direct
    rw [eq',frozenParent_at _ _ _ _ _ _ _ hL hi]
    simp only [Finset.notMem_empty,↓reduceIte]
    exact hp

/-- 高行普通侧从第一副本向后复制时，可用来源的平移坐标。 -/
theorem high_copy (c : ExpansionContext a) (d : ExpansionContext b)
    (hx : d.parentColumn = c.lastIndex) (hl : d.blockLength = c.blockLength)
    {m k r j : Nat} (hk : k ≤ m) (hr : c.maximalRow ≤ r) (hj : j < (a.expand 1).raw.length) :
    parent r (a.expand (m+1)).raw (copyColumn d k j) =
      (parent r (a.expand 1).raw j).map (copyColumn d k) := by
  by_cases he : j < c.lastIndex
  · rw [copyColumn_good d k (by omega),parent_expand_prefix c _ _ he,parent_expand_prefix c _ _ he]
    cases hp : parent r a.raw j with
    | none => rfl
    | some p =>
      rw [Option.map_some,copyColumn_good d k (by have := parent_some_lt hp; omega)]
  have hy := c.parentColumn_lt_lastIndex
  have comp (z : Nat) : copyColumn d k (copyColumn c 1 z) = copyColumn c (k+1) z := by
    simp only [copyColumn,hx,hl,Nat.succ_mul]
    have heq : c.blockLength = c.lastIndex-c.parentColumn := rfl
    split_ifs <;> omega
  obtain ⟨q,i,hq,hi,eq⟩ := c.exists_copyPosition_of_not_good hj (by omega)
  have hq1 : q = 1 := by
    by_contra hq0
    rw [show q = 0 by omega,c.copyPosition_zero] at eq
    unfold ExpansionContext.blockLength at hi
    omega
  have hu : c.parentColumn+i < c.lastIndex := by unfold ExpansionContext.blockLength at hi; omega
  rw [eq,hq1,← copyColumn_local,comp,parent_copyColumn_high c (Nat.succ_le_succ hk) hu hr,
    parent_copyColumn_high c (Nat.le_refl 1) hu hr,Option.map_map]
  exact congrArg (fun f => (parent r a.raw (c.parentColumn+i)).map f) (funext comp).symm

theorem ancestor_map {P Q : ParentMap} {f : Nat → Nat} {bnd : Nat}
    (hl : Forest.Leftward P) (hm : ∀ j, j < bnd → Q (f j) = (P j).map f)
    {j p : Nat} (hj : j < bnd) (ha : Forest.Ancestor P j p) : Forest.Ancestor Q (f j) (f p) := by
  induction ha with
  | single e => exact .single (by rw [hm _ hj,e]; rfl)
  | tail h e ih =>
    exact .tail ih (by rw [hm _ ((Forest.ancestor_lt hl h).trans hj),e]; rfl)

theorem index_repr (d : ExpansionContext b) {m j : Nat} (hj : j < (b.expand m).raw.length) :
    ∃ k i, k ≤ m ∧ i < d.lastIndex ∧ j = copyColumn d k i := by
  by_cases he : j < d.parentColumn
  · exact ⟨0,j,Nat.zero_le _,he.trans d.parentColumn_lt_lastIndex,(copyColumn_zero d _).symm⟩
  obtain ⟨k,i,hk,hi,eq⟩ := d.exists_copyPosition_of_not_good hj (by omega)
  refine ⟨k,d.parentColumn+i,hk,?_,by rw [copyColumn_local,eq]⟩
  unfold ExpansionContext.blockLength at hi; omega

theorem high_ancestor (c : ExpansionContext a) (d : ExpansionContext b)
    (hx : d.parentColumn = c.lastIndex) (hl : d.blockLength = c.blockLength)
    {m r j p : Nat} (hr : c.maximalRow ≤ r) (hr' : d.maximalRow ≤ r)
    (hf : ∀ i q, parent r (b.expand 0).raw i = some q →
      isAncestor (a.expand 1).raw r q i = true)
    (hp : parent r (b.expand m).raw j = some p) :
    isAncestor (a.expand (m+1)).raw r p j = true := by
  obtain ⟨k,i,hk,hi,rfl⟩ := index_repr d (parent_some_target_valid hp)
  rw [parent_copyColumn_high d hk hi hr'] at hp
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hp
  have ha := hf i q (by rw [parent_expand_prefix d _ _ hi,hq])
  have hu : i < (a.expand 1).raw.length := by
    have hb : d.blockLength = d.lastIndex-d.parentColumn := rfl
    have hb' : c.blockLength = c.lastIndex-c.parentColumn := rfl
    have hy := c.parentColumn_lt_lastIndex
    rw [c.length_expand]; omega
  rw [isAncestor_iff_strictAncestor] at ha ⊢
  exact ancestor_map (P := parent r (a.expand 1).raw) (Q := parent r (a.expand (m+1)).raw)
    (fun e => parent_some_lt e) (fun _ hj => high_copy c d hx hl hk hr hj) hu ha

theorem VerifySource.subgraph {s : Expr} {F : Freeze} {h y : Nat}
    (hv : VerifySource s F h y) (hs : expansionSite s.values = some (h,y))
    (ha : ∀ e ∈ F, Candidate s e.1 e.2)
    (hf : Subgraph (frozen s F 1) (expandY s 1)) (m : Nat) :
    Subgraph (frozen s F (m+1)) (expandY s (m+1)) := by
  refine ⟨frozen_length _ _ _, ?_⟩
  intro r j p hp
  by_cases hr : r < h
  · have hj := hp
    rw [← bms_parent_encode_mountain] at hj
    have hj' := parent_some_target_valid hj
    rw [encode_length] at hj'
    exact hv.low_ancestor hs ha hr hj' hp
  obtain ⟨c,hc,hy,hx⟩ := site_context hs
  obtain ⟨d,hd,hx',hz⟩ := site_context hv.1
  rw [hv.identity hs 0] at hf
  have hi := (subgraph_iff_encode _ _).mp hf
  rw [encode_expandY,encode_expandY] at hi
  rw [hv.identity hs,← bms_parent_encode_mountain,encode_expandY] at hp
  rw [ancestor_iff,encode_expandY]
  exact high_ancestor c d (hx'.trans hx.symm)
    (by rw [ExpansionContext.blockLength,ExpansionContext.blockLength,hx',hz,hx,hy]; exact hv.2.1)
    (by omega : c.maximalRow ≤ r) (by omega : d.maximalRow ≤ r) (hi.2 r) hp

theorem VerifySource.subgraph_first {s : Expr} {F : Freeze} {h y m : Nat}
    (hv : VerifySource s F h y) (hs : expansionSite s.values = some (h,y))
    (hf : Subgraph (frozen s F (m+1)) (expandY s (m+1))) :
    Subgraph (frozen s F 1) (expandY s 1) := by
  have hl := frozen_length s F 1
  rw [hv.identity hs 0,expandY_length,expandY_length] at hl
  rw [hv.identity hs,subgraph_iff_encode,encode_expandY,encode_expandY] at hf
  rw [hv.identity hs 0,subgraph_iff_encode,encode_expandY,encode_expandY]
  obtain ⟨c,_⟩ := site_context hs
  obtain ⟨d,_⟩ := site_context hv.1
  refine ⟨hl,?_⟩
  intro r j p hp
  have hj := parent_some_target_valid hp
  rw [parent_expand_indices d (Nat.zero_le m) hj] at hp
  rw [isAncestor_expand_indices c (by omega : 1 ≤ m+1) (hl ▸ hj)]
  exact hf.2 r j p hp

theorem accepted_iff_first (s : Expr) (F : Freeze) (m : Nat) :
    Accepted s (m+1) F ↔ Accepted s 1 F := by
  constructor
  · rintro (he | ⟨_,ha,h,y,hs,hv,hg | ⟨hp,_⟩⟩)
    · exact .inl he
    · exact .inr ⟨by decide,ha,h,y,hs,hv,.inl (hv.subgraph_first hs hg)⟩
    · exact .inr ⟨by decide,ha,h,y,hs,hv,.inr ⟨hp,(hv.identity hs 0).symm⟩⟩
  · rintro (he | ⟨_,ha,h,y,hs,hv,hg | ⟨hp,_⟩⟩)
    · exact .inl he
    · exact .inr ⟨by omega,ha,h,y,hs,hv,.inl (hv.subgraph hs ha hg m)⟩
    · exact .inr ⟨by omega,ha,h,y,hs,hv,.inr ⟨hp,(hv.identity hs m).symm⟩⟩

end ZeroY.IBMS
