import R5IBSevenLayersInterval

/-! 非根差 4 的普通重挂。原块从 3 开始，副本在末 b 下从 b+2 开始。 -/
namespace ZeroY.IBMS.Seven.Deep
open Tree Gap Lift Forest Price RankBridge More LocalFreeze
set_option autoImplicit false
variable {T U X Y : Expr} {b r j q i y k n w t : Nat} {l : Sequence}

structure Bridge (T U Y X : Expr) (k w : Nat) (l : Sequence) (b : Nat) : Prop where
  orig : Sprig T Y 1 0 l
  copy : Sprig U X b k l
  old : Inside Y 2 T.values.length w
  size : U.values.length = T.values.length+w
  prev : Put U [b+4] Y
  start : V Y.values 0 T.values.length = 3
  bottom : P Y.values 0 (T.values.length+w) = some k
  upper : P Y.values 1 (T.values.length+w) = some T.values.length
  first : ∀ t < 2, P Y.values t T.values.length = some 0

namespace Bridge
variable (h : Bridge T U Y X k w l b)
include h

theorem new : Inside X 2 U.values.length w := h.orig.site (c:=0) h.copy h.old

theorem span : l.length = w+1 := by have := h.orig.len; have := h.old.endpos;omega

theorem map (hr : r < 2) (ht : t ≤ w) (ok : r ≠ 0 ∨ t ≠ 0) :
    P X.values r (T.values.length+w+t) = (P Y.values r (T.values.length+t)).map (place T.values.length w) := by
  have hv : t < l.length := by rw [h.span];omega
  have hy := h.orig.stem.base.1
  rw [← h.size]
  rcases Nat.eq_zero_or_pos r with rfl|pos
  · rcases h.orig.base_pair h.copy hv with ⟨p,_⟩|⟨u,p,q⟩
    · have := ok.resolve_left (by simp)
      obtain ⟨u,m,le⟩ := h.old.bot (by omega : 0 < t) ht
      have := Option.some.inj (p.symm.trans m); omega
    rw [p,q,Option.map_some,place,if_neg (by omega),h.size];congr 1;omega
  obtain rfl : r = 1 := by omega
  rcases (h.orig.edge h.copy hv pos).rel with ⟨p,q⟩|⟨p,q⟩|⟨u,p,q⟩
  · rw [p,q];rfl
  · rw [p,q,Option.map_some,place,if_pos hy]
  rw [p,q,Option.map_some,place,if_neg (by omega),h.size];congr 1;omega

theorem len (m : Nat) : (expandY X m).values.length = (expandY Y (m+1)).values.length := by
  rw [h.new.len,h.old.len,h.size,Nat.succ_mul];omega

theorem old_row {i : Nat} (hi : i < T.values.length+w) (m r : Nat) :
    V (expandY X m).values r i = V (expandY Y (m+1)).values r i ∧
      P (expandY X m).values r i = P (expandY Y (m+1)).values r i := by
  have e := h.size
  have f := h.old.endpos
  have g := h.new.endpos
  have u := Seven.old_row (Put_pre h.prev) (by omega) (m+1) r i (by omega)
  have v := Seven.old_row (Put_pre h.copy.put) (by omega) m r i (by omega)
  exact ⟨v.1.trans u.1.symm,v.2.trans u.2.symm⟩

theorem rows {m i : Nat} (hi : i < (expandY X m).values.length) :
    V (expandY X m).values 2 i = V (expandY Y (m+1)).values 2 i ∧
    (i ≠ T.values.length+w → ∀ r < 2, P (expandY X m).values r i = P (expandY Y (m+1)).values r i) := by
  let y := T.values.length
  have size : U.values.length = y+w := h.size
  have new : Inside X 2 (y+w) w := size ▸ h.new
  rcases lt_or_ge i (y+w) with lt|ge
  · exact ⟨(h.old_row lt m 2).1,fun _ r _ => (h.old_row lt m r).2⟩
  have v (u : Nat) (hu : u < w) : V X.values 2 (y+w+u) = V Y.values 2 (y+u) := by
    rw [←size];exact (h.orig.val_eq h.copy (by rw [h.span];omega) (by decide)).symm
  rw [new.len] at hi
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ge
  rcases lt_or_ge a w with aw|wa
  · have top := h.old.top (m:=m) (k:=0) (Nat.zero_le _) aw
    simp only [Nat.zero_mul,Nat.add_zero] at top
    have xs (r : Nat) := new.old m r (by omega : y+w+a < y+w+w)
    refine ⟨(xs _).1.trans ((v a aw).trans top.symm),?_⟩
    intro ne r hr
    have fp := h.old.fp (m:=m) (k:=0) (Nat.zero_le _) aw hr
    have nz : a ≠ 0 := by change y+w+a ≠ y+w at ne;omega
    simp only [Nat.zero_mul,Nat.add_zero,if_neg nz,Nat.zero_add,Nat.one_mul] at fp
    exact (xs _).2.trans ((h.map hr aw.le (.inr nz)).trans fp.symm)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le wa
  let d := b / w
  let t := b % w
  have wt : t < w := Nat.mod_lt _ h.old.width
  have de : b = d*w+t := by unfold d t;rw [Nat.mul_comm,Nat.div_add_mod]
  have dm : d < m := lt_of_not_ge fun ge => by have := Nat.mul_le_mul_right w ge;omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt dm))
  have hm : d ≤ m := by omega
  have pos : y+w+(d+1)*w+t = y+w+w+d*w+t := by rw [Nat.succ_mul];omega
  rw [show y+w+(w+b) = y+w+w+d*w+t by omega]
  refine ⟨?_,?_⟩
  · rw [new.top hm wt,v _ wt,← pos];exact (h.old.top (Nat.succ_le_succ hm) wt).symm
  intro _ r hr
  have fp := h.old.fp (Nat.succ_le_succ hm) wt hr
  change P _ _ (y+w+(d+1)*w+t) = _ at fp
  rw [pos] at fp
  rw [new.fp hm wt hr,fp,h.map hr (by split <;> omega) (.inr (by have := h.old.width;split <;> omega)),Option.map_map]
  congr 1
  funext j
  change (place (y+w) _ ∘ place y w) j = place y _ j
  simp only [Function.comp_apply,place]
  simp only [Nat.succ_mul,apply_ite (fun n => n * w)]
  split_ifs <;> omega

theorem base (m r : Nat) (hr : r < 2) :
    (∀ j, P (expandY X m).values r (T.values.length+w) = some j →
       Ancestor (P (expandY Y (m+1)).values r) (T.values.length+w) j) ∧
    V (expandY X m).values 2 (T.values.length+w) = 1 := by
  have hw := h.old.width
  have ys := h.old.fp (k:=0) (m:=m) (t:=0) (Nat.zero_le _) hw hr
  simp only [Nat.zero_mul,Nat.add_zero,↓reduceIte] at ys
  have new : Inside X 2 (T.values.length+w) w := h.size ▸ h.new
  have xs := new.old m r (by omega : T.values.length+w < T.values.length+w+w)
  have v := h.orig.val_eq h.copy (d:=0) (by rw [h.span];omega) (by decide : 0 < 2)
  rw [h.size,Nat.add_zero,Nat.add_zero] at v
  have one : V Y.values 2 T.values.length = 1 := by
    have h1 := h.first 1 (by decide)
    have h0 := h.first 0 (by decide)
    have lt := valid h0
    have vy := h.start
    rw [step (r:=1) lt,h1,step (r:=0) lt,h0]
    simp [vy,show V Y.values 0 0 = 1 from StrictPath.V_zero _ _ (by omega),
      show V Y.values 1 0 = 1 from StrictPath.V_zero _ _ (by omega)]
  refine ⟨?_,(new.old m 2 (by omega : T.values.length+w < T.values.length+w+w)).1.trans (v.symm.trans one)⟩
  intro j par
  rw [xs.2] at par
  rcases Nat.eq_zero_or_pos r with rfl|gt
  · have init := h.first 0 (by decide)
    rcases h.orig.base_pair h.copy (d:=0) (by rw [h.span];omega) with ⟨_,p⟩|⟨u,p,_⟩
    · rw [h.size,Nat.add_zero] at p
      rw [p] at par;cases par
      rw [h.bottom] at ys
      exact .single (by simpa [place] using ys)
    have := Option.some.inj (init.symm.trans p)
    have := h.orig.stem.base.1;omega
  obtain rfl : r = 1 := by omega
  have ex := h.map (r:=1) (by decide) (t:=0) (by omega) (.inl (by decide))
  rw [Nat.add_zero,Nat.add_zero,h.first _ (by decide),Option.map_some,place,if_pos h.orig.stem.base.1] at ex
  rw [ex] at par;cases par
  rw [h.upper] at ys
  have py := h.old.old (m+1) 1 (by omega : T.values.length < T.values.length+w)
  exact .tail (.single (by simpa [place] using ys)) (py.2.trans (h.first _ (by decide)))

end Bridge

private theorem bridge_follow {f g : ParentMap} (hf : Leftward f) (hg : Leftward g) (a : Ancestor f i j)
    (ok : ∀ t, j < t → (t = i ∨ Ancestor f i t) → f t = g t) :
    Ancestor g i j ∧ ∀ t, j < t → Ancestor g i t → Ancestor f i t := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have eq := ok i (ancestor_lt hf a) (.inl rfl)
    rcases YesMetaZFC.BMS.transGen_head a with h|⟨k,h,ak⟩
    · have e := eq.symm.trans h
      refine ⟨.single e,?_⟩
      intro t lt at'
      rcases ancestor_eq_or_below_parent e at' with rfl|ta
      · omega
      · have := ancestor_lt hg ta; omega
    obtain ⟨path,back⟩ := ih k (hf h) ak (by
      rintro t lt (rfl|a)
      · exact ok t lt (.inr (.single h))
      · exact ok t lt (.inr (.head h a)))
    have e := eq.symm.trans h
    refine ⟨.head e path,?_⟩
    intro t lt at'
    rcases ancestor_eq_or_below_parent e at' with rfl|ta
    · exact .single h
    exact .head h (back t lt ta)

private theorem bridge_next_equal (len : X.values.length = Y.values.length)
    (val : ∀ i, i < X.values.length → V X.values (r+1) i = V Y.values (r+1) i)
    (prev : ∀ i, i < X.values.length → V X.values (r+1) i ≠ 1 → P X.values r i = P Y.values r i)
    (hi : i < X.values.length) : P X.values (r+1) i = P Y.values (r+1) i := by
  cases par : P X.values (r+1) i with
  | none =>
    exact ((none_iff Y.legal (len ▸ hi)).mpr ((val _ hi).symm.trans ((none_iff X.legal hi).mp par))).symm
  | some j =>
    obtain ⟨anc,lt,skip⟩ := next_iff.mp par
    have jl := left _ _ par
    have one : 1 < V X.values (r+1) i := lt_of_le_of_lt (pos X _ (jl.trans hi)) lt
    have ok (t : Nat) (jt : j < t) (path : t=i ∨ Ancestor (P X.values r) i t) :
        P X.values r t = P Y.values r t := by
      rcases path with rfl|a
      · exact prev _ hi one.ne'
      exact prev _ ((ancestor_lt (left _ _) a).trans hi) (fun h => not_le.mpr jt
        (skip t a (by rw [h]; exact one)))
    obtain ⟨a,back⟩ := bridge_follow (left _ _) (left _ _) anc ok
    symm
    apply next_iff.mpr
    refine ⟨a,(val _ (jl.trans hi)).symm.trans_lt (lt.trans_eq (val _ hi)),?_⟩
    intro t at' smaller
    by_contra! jt
    have ta := back t jt at'
    apply not_le.mpr jt (skip t ta _)
    rw [val _ ((ancestor_lt (left _ _) ta).trans hi),val _ hi]; exact smaller

theorem Bridge.high (h : Bridge T U Y X k w l b) (m r : Nat) (hr : 2 ≤ r)
    (hi : i < (expandY X m).values.length) :
    V (expandY X m).values r i = V (expandY Y (m+1)).values r i ∧
    P (expandY X m).values r i = P (expandY Y (m+1)).values r i := by
  induction hr generalizing i with
  | refl =>
    refine ⟨(h.rows hi).1,bridge_next_equal (r:=1) (h.len m) (fun _ e => (h.rows e).1) ?_ hi⟩
    intro i hi ne
    exact (h.rows hi).2 (fun e => ne (e ▸ (h.base m 1 (by decide)).2)) 1 (by decide)
  | @step r _ ih =>
    have val (j : Nat) (hj : j < (expandY X m).values.length) :
        V (expandY X m).values (r+1) j = V (expandY Y (m+1)).values (r+1) j := by
      rw [step hj,step (hj.trans_eq (h.len m)),(ih hj).2]
      cases par : P (expandY Y (m+1)).values r j with
      | none => rfl
      | some k => simp only [(ih hj).1,(ih ((left _ _ par).trans hj)).1]
    exact ⟨val i hi,bridge_next_equal (h.len m) val (fun _ e _ => (ih e).2) hi⟩

theorem Bridge.graph (h : Bridge T U Y X k w l b) (m : Nat) : Subgraph (expandY X m) (expandY Y (m+1)) := by
  refine ⟨h.len m,?_⟩
  intro r i j par
  have hi := valid par
  rcases lt_or_ge r 2 with lo|ge
  · by_cases z : i = T.values.length+w
    · subst i
      exact (h.base m r lo).1 _ par
    exact .single (((h.rows hi).2 z r lo).symm.trans par)
  exact .single ((h.high _ _ ge hi).2.symm.trans par)

theorem Bridge.bound (h : Bridge T U Y X k w l b) : Normalization.rank X ≤ Normalization.rank Y := by
  apply not_lt.mp
  intro lt
  rw [Normalization.rank_eq (s:=X),Ordinal.lt_iSup_iff] at lt
  obtain ⟨⟨t,⟨m,rfl⟩,_⟩,lt⟩ := lt
  have pos : 0 < Y.values.length := by rw [h.old.endpos];omega
  exact not_le.mpr (lt_of_le_of_lt (R5IBOrder.ordinary_rank_le (h.graph m))
    (Normalization.rank_lt_step (expandY_step pos _))) (Order.lt_succ_iff.mp lt)


end ZeroY.IBMS.Seven.Deep
