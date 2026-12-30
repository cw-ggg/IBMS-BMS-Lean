import R5IBSevenLimit

/-! 低入口之前允许任意已写的高兄弟。仅要求这些列全部高于或等于挂点加二。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More
set_option autoImplicit false

variable {A B X Y : Expr} {n m i j a b d r u v : Nat} {l : Sequence}

structure Peg (A : Expr) (a i : Nat) : Prop where
  base : Base A
  pos : 0 < a
  place : At A a i
  clear : ∀ {X : Expr}, A.values <+: X.values → Clear X i
  high : ∀ j, i < j → j < A.values.length → a+2 ≤ A.values[j]?.getD 0

theorem peg_after {T : Expr} (f : Stem T a i) (e : T.values.length = i+1)
    (h : Put T l A) (high : ∀ b ∈ l, a+2 ≤ b) : Peg A a i := by
  have pos := f.pos
  have hi (j : Nat) (lo : i < j) (up : j < A.values.length) : a+2 ≤ A.values[j]?.getD 0 := by
    rw [show A.values = _ from h,List.length_append] at up
    rw [show A.values = _ from h,List.getElem?_append_right (by omega),List.getElem?_eq_getElem (by omega),Option.getD_some]
    exact high _ (List.getElem_mem _)
  refine ⟨put_base f.base h (fun b hb => by have := high b hb;omega),f.pos,?_,fun p => f.clear ((Put_pre h).trans p),hi⟩
  exact ⟨f.place.1.trans_le (Put_pre h).length_le,((pref_row (Put_pre h) 0 f.place.1).1.trans f.place.2.1),
    fun j lo up => by have := hi j lo up;omega⟩

structure Sprig (A X : Expr) (a i : Nat) (l : Sequence) : Prop where
  stem : Peg A a i
  put : Put A (add a l) X
  low : Low l
  size : i < A.values.length

theorem Sprig.len (h : Sprig A X a i l) : X.values.length = A.values.length+l.length := by
  simp [show X.values = _ from h.put,add]

theorem Sprig.val (h : Sprig A X a i l) (hd : d < l.length) :
    V X.values 0 (A.values.length+d) = l[d] + a := by
  rw [base,show X.values = _ from h.put,List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,add,List.getElem?_map,List.getElem?_eq_getElem hd];rfl

theorem Sprig.root (h : Sprig A X a i l) : V X.values 0 i = a :=
  (pref_row (Put_pre h.put) 0 h.stem.place.1).1.trans h.stem.place.2.1

theorem Sprig.parent (h : Sprig A X a i l) (hd : d < l.length) :
    ∃ j, P X.values 0 (A.values.length+d) = some j ∧ i ≤ j := by
  have anc : Ancestor (P X.values 0) (A.values.length+d) i := by
    rw [P,mountainParent,layerParent_eq_nearestSmaller]
    have lt : Leftward linearParent := fun e => linearParent_leftward e
    have len := h.size
    have pos (k : Nat) (hk : k < l.length) : V X.values 0 i < V X.values 0 (A.values.length+k) := by
      rw [h.root,h.val hk];have := h.low.1 _ (List.getElem_mem hk);omega
    apply ancestor_of_record_minimum lt (linearParent_ancestor_of_lt (by omega)) (pos d hd)
    intro k ak ik
    have := ancestor_lt lt ak
    rcases lt_or_ge k A.values.length with lt|ge
    · rw [h.root]
      exact (h.stem.place.2.2 _ ik lt).trans_eq (pref_row (Put_pre h.put) 0 lt).1.symm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
    exact pos j (by omega)
  rcases YesMetaZFC.BMS.transGen_head anc with p|⟨j,p,t⟩
  · exact ⟨_,p,le_rfl⟩
  exact ⟨j,p,(ancestor_lt (left _ _) t).le⟩

theorem Sprig.small (h : Sprig A X a i l) (hd : d < l.length)
    (p : P X.values 0 (A.values.length+d) = some i) : V X.values 1 (A.values.length+d) ≤ 2 := by
  have len := h.size
  have c : 0 < l.length := by omega
  have lf : l[0] ≤ 2 := h.low.2 _ l.tail (by cases l <;> simp_all)
  rw [step (r:=0) (by rw [h.len]; omega),p]; dsimp only
  have h0 : V X.values 0 (A.values.length+d) ≤ V X.values 0 (A.values.length+0) := by
    by_cases z : d=0
    · rw [z]
    rw [P,mountainParent,layerParent_eq_nearestSmaller] at p
    exact not_lt.mp (fun e => not_le.mpr (by omega : i < A.values.length+0)
      (((nearestSmaller_some_iff (fun h => linearParent_leftward h)).mp p).2.2 _
        (linearParent_ancestor_of_lt (by omega)) e))
  rw [h.root]; rw [h.val c] at h0; exact Nat.sub_le_iff_le_add.mpr (h0.trans (Nat.add_le_add_right lf _))

theorem Sprig.past (h : Sprig A X a i l) (hd : d < l.length)
    (p : P X.values 0 (A.values.length+d) = some u) (lt : i < u) : A.values.length ≤ u := by
  by_contra! le
  have val : V X.values 0 u < V X.values 0 (A.values.length+d) := layerParent_some_value_lt p
  have hi : a+2 ≤ V X.values 0 u := (h.stem.high u lt le).trans_eq (pref_row (Put_pre h.put) 0 le).1.symm
  have pos : 0 < l.length := by omega
  have low : l[0] ≤ 2 := h.low.2 _ l.tail (by cases l <;> simp_all)
  have small : V X.values 0 (A.values.length+0) ≤ a+2 := by rw [h.val pos];omega
  by_cases z : d = 0
  · subst d;omega
  rw [P,mountainParent,layerParent_eq_nearestSmaller] at p
  exact not_le.mpr le (((nearestSmaller_some_iff (fun h => linearParent_leftward h)).mp p).2.2 _
    (linearParent_ancestor_of_lt (by omega)) (small.trans_lt (hi.trans_lt val)))

theorem Sprig.gate (h : Sprig A X a i l) (hd : d < l.length) :
    ∃ k, A.values.length ≤ k ∧ V X.values 1 k ≤ 2 ∧
      (k = A.values.length+d ∨ Ancestor (P X.values 0) (A.values.length+d) k) ∧
      P X.values 0 k = some i := by
  have len := h.size
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain ⟨j,p,e⟩ := h.parent hd
    rcases e.eq_or_lt with rfl|lt
    · exact ⟨_,Nat.le_add_right ..,h.small hd p,.inl rfl,p⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (h.past hd p lt)
    have := left _ _ p
    obtain ⟨k,hk,v,rfl|g,u⟩ := ih j (by omega) (by omega)
    · exact ⟨_,hk,v,.inr (.single p),u⟩
    exact ⟨_,hk,v,.inr (.head p g),u⟩

theorem Sprig.internal (h : Sprig A X a i l) (g : Sprig B Y b j l) (hd : d < l.length)
    (p : P X.values 0 (A.values.length+d) = some (A.values.length+u)) :
    P Y.values 0 (B.values.length+d) = some (B.values.length+u) := by
  have du := left _ _ p
  rw [P,mountainParent,layerParent_eq_nearestSmaller] at p
  obtain ⟨_,lt,skip⟩ := (nearestSmaller_some_iff (fun h => linearParent_leftward h)).mp p
  change V X.values 0 _ < V X.values 0 _ at lt
  have hu : u < l.length := by omega
  rw [h.val hd,h.val hu] at lt
  apply initial (by omega)
  · change V Y.values 0 _ < V Y.values 0 _;rw [g.val hu,g.val hd];omega
  intro v lo hi
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : B.values.length ≤ v)
  have ht : t < l.length := by omega
  change V Y.values 0 _ ≤ V Y.values 0 _; rw [g.val hd,g.val ht]
  have n : V X.values 0 (A.values.length+d) ≤ V X.values 0 (A.values.length+t) :=
    not_lt.mp fun e => not_le.mpr (by omega : A.values.length+u < A.values.length+t)
      (skip _ (linearParent_ancestor_of_lt (by omega)) e)
  rw [h.val hd,h.val ht] at n;omega

theorem Sprig.base_pair (h : Sprig A X a i l) (g : Sprig B Y b j l) (hd : d < l.length) :
    (P X.values 0 (A.values.length+d) = some i ∧ P Y.values 0 (B.values.length+d) = some j) ∨
    ∃ z, P X.values 0 (A.values.length+d) = some (A.values.length+z) ∧
      P Y.values 0 (B.values.length+d) = some (B.values.length+z) := by
  obtain ⟨q,p,lo⟩ := h.parent hd
  have := h.size
  rcases lo.eq_or_lt with rfl|lt
  · obtain ⟨w,r,rw⟩ := g.parent hd
    rcases rw.eq_or_lt with rfl|lt'
    · exact .inl ⟨p,r⟩
    have := g.size
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (g.past hd r lt')
    have := Option.some.inj (p.symm.trans (g.internal h hd r));omega
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (h.past hd p lt)
  exact .inr ⟨_,p,h.internal g hd p⟩

theorem Sprig.ancestor (h : Sprig A X a i l) (g : Sprig B Y b j l) (hd : d < l.length) :
    Ancestor (P X.values 0) (A.values.length+d) (A.values.length+u) →
      Ancestor (P Y.values 0) (B.values.length+d) (B.values.length+u) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro anc
    rcases YesMetaZFC.BMS.transGen_head anc with p|⟨t,p,pa⟩
    · exact .single (h.internal g hd p)
    have := ancestor_lt (left _ _) pa
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : A.values.length ≤ t)
    have := left _ _ p
    exact .head (h.internal g hd p) (ih t (by omega) (by omega) pa)

theorem Sprig.one (h : Sprig A X a i l) (g : Sprig B Y b j l) (hd : d < l.length) :
    V X.values 1 (A.values.length+d) = V Y.values 1 (B.values.length+d) := by
  rw [step (r:=0) (by rw [h.len];omega),step (r:=0) (by rw [g.len];omega)]
  rcases h.base_pair g hd with ⟨p,q⟩|⟨t,p,q⟩
  · rw [p,q];dsimp only;rw [h.root,g.root,h.val hd,g.val hd];simp
  have ht : t < l.length := by have := left _ _ p;omega
  rw [p,q];dsimp only;rw [h.val hd,g.val hd,h.val ht,g.val ht];rw [Nat.add_sub_add_right,Nat.add_sub_add_right]

theorem Sprig.zero_anc (h : Sprig A X a i l) (hd : d < l.length) :
    Ancestor (P X.values 0) (A.values.length+d) 0 := by
  obtain ⟨_,_,_,e,v⟩ := h.gate hd
  have p : Ancestor (P X.values 0) (A.values.length+d) i := e.elim (fun eq => eq ▸ Relation.TransGen.single v) (fun pa => pa.tail v)
  rcases (h.stem.clear (Put_pre h.put)).1 with rfl|q
  · exact p
  exact ancestor_trans p q

theorem Sprig.outer (h : Sprig A X a i l) (hd : d < l.length)
    (p : P X.values 1 (A.values.length+d) = some u) (lu : u < A.values.length) :
    u = 0 ∧ V X.values 1 (A.values.length+d) = 2 := by
  obtain ⟨k,l₀,s,e,pk⟩ := h.gate hd
  obtain ⟨anc,lt,skip⟩ := next_iff.mp p
  have small : V X.values 1 (A.values.length+d) ≤ 2 := by
    rcases e with rfl|ek
    · exact s
    exact le_trans (not_lt.mp (fun t => not_le.mpr (lu.trans_le l₀) (skip k ek t))) s
  have p₀ : Ancestor (P X.values 0) (A.values.length+d) i :=
    e.elim (fun eq => eq ▸ Relation.TransGen.single pk) (fun pa => pa.tail pk)
  have rel : u = i ∨ Ancestor (P X.values 0) i u := by
    have ui : u ≤ i := by
      by_contra! gt
      have m : Ancestor (P X.values 0) k u := by
        rcases e with rfl|a
        · exact anc
        exact ancestor_of_common_target (left _ _) anc a (by omega)
      rcases ancestor_eq_or_below_parent pk m with rfl|z
      · omega
      have := ancestor_lt (left _ _) z; omega
    rcases ui.eq_or_lt with rfl|ne
    · exact .inl rfl
    exact .inr (ancestor_of_common_target (left _ _) anc p₀ ne)
  have pos := LocalFreeze.pos X 1 (lu.trans_le (Put_pre h.put).length_le)
  simp only [Nat.reduceAdd] at lt
  exact ⟨((h.stem.clear (Put_pre h.put)).2 _ rel).resolve_right (by omega),by omega⟩

theorem Sprig.above (h : Sprig A X a i l) (g : Sprig B Y b j l) (hd : d < l.length)
    (p : P X.values 1 (A.values.length+d) = some u) :
    ∃ v, P Y.values 1 (B.values.length+d) = some v ∧ Joint A.values.length B.values.length l.length u v := by
  have bound := left _ _ p
  have eq := h.one g hd
  obtain ⟨anc,lt,skip⟩ := next_iff.mp p
  rcases lt_or_ge u A.values.length with small|large
  · obtain ⟨rfl,two⟩ := h.outer hd p small
    have ly : B.values.length+d < Y.values.length := by rw [g.len]; omega
    cases q : P Y.values 1 (B.values.length+d) with
    | none => have := (none_iff Y.legal ly).mp q;omega
    | some v =>
      refine ⟨v,rfl,.inl ⟨rfl,(g.outer hd q ?_).1⟩⟩
      by_contra! ge
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ge
      have lv := left _ _ q
      obtain ⟨pa,le,_⟩ := next_iff.mp q
      have m := skip _ (g.ancestor h hd pa) ((h.one g (by omega : v < l.length)).trans_lt (le.trans_eq eq.symm))
      have := h.stem.base.1;omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le large
  have ht : t < l.length := by omega
  refine ⟨B.values.length+t,next_iff.mpr ⟨h.ancestor g hd anc,(h.one g ht).symm.trans_lt (lt.trans_eq eq),?_⟩,
    .inr ⟨t,ht,rfl,rfl⟩⟩
  intro w hw le
  by_contra! hi
  have := ancestor_lt (left _ _) hw
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : B.values.length ≤ w)
  have m := skip _ (g.ancestor h hd hw) ((h.one g (by omega : v < l.length)).trans_lt (le.trans_eq eq.symm))
  omega

open YesMetaZFC.BMS
variable {f g : ParentMap} {k : Nat} {R : Nat → Nat → Prop}
private def SprigFirst (f : ParentMap) (v : Nat → Nat) (m i k : Nat) : Prop :=
  Ancestor f i k ∧ v k < m ∧ ∀ u, Ancestor f i u → v u < m → u ≤ k

private theorem sprig_transfer {v w : Nat → Nat} {m : Nat} (lf : Leftward f) (lg : Leftward g)
    (s : Similar R f g) (val : ∀ ⦃i j⦄, R i j → v i = w j) (a : R i j) (h : SprigFirst f v m i k) :
    ∃ d, SprigFirst g w m j d ∧ R k d := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    obtain ⟨anc,lt,skip⟩ := h
    rcases s a with ⟨hn,_⟩|⟨u,t,hu,ht,rel⟩
    · rcases transGen_head anc with e|⟨_,e,_⟩ <;> rw [hn] at e <;> contradiction
    rcases ancestor_eq_or_below_parent hu anc with rfl|path
    · refine ⟨t,⟨.single ht,(val rel).symm.trans_lt lt,?_⟩,rel⟩
      intro d hd _
      rcases ancestor_eq_or_below_parent ht hd with rfl|e
      · exact le_rfl
      · exact (ancestor_lt lg e).le
    · obtain ⟨d,⟨p,l,b⟩,rd⟩ := ih u (lf hu) rel
        ⟨path,lt,fun c hc => skip c (.head hu hc)⟩
      refine ⟨d,⟨.head ht p,l,?_⟩,rd⟩
      intro c hc low
      rcases ancestor_eq_or_below_parent ht hc with rfl|e
      · exact False.elim (not_le.mpr (ancestor_lt lf path) (skip u (.single hu) ((val rel).trans_lt low)))
      · exact b _ e low


theorem Sprig.rows (h : Sprig A X a i l) (g : Sprig B Y b j l) (r : Nat) :
    let R := Joint A.values.length B.values.length l.length
    (∀ ⦃u v⦄, R u v → V X.values (r+1) u = V Y.values (r+1) v) ∧
      Similar R (P X.values (r+1)) (P Y.values (r+1)) := by
  let R := Joint A.values.length B.values.length l.length
  have valid {u v : Nat} (e : R u v) : u < X.values.length ∧ v < Y.values.length := by
    have := h.stem.base.1
    have := g.stem.base.1
    rw [h.len,g.len]
    rcases e with ⟨rfl,rfl⟩|⟨_,_,rfl,rfl⟩ <;> omega
  dsimp only
  induction r with
  | zero =>
    constructor
    · intro u v e
      have ve := valid e
      rcases e with ⟨rfl,rfl⟩|⟨d,hd,rfl,rfl⟩
      · exact (StrictPath.V_zero X 1 ve.1).trans (StrictPath.V_zero Y 1 ve.2).symm
      exact h.one g hd
    rintro u v (⟨rfl,rfl⟩|⟨d,hd,rfl,rfl⟩)
    · exact .inl ⟨mountainParent_zero ..,mountainParent_zero ..⟩
    cases p : P X.values 1 (A.values.length+d) with
    | none =>
      exact .inl ⟨rfl,(none_iff Y.legal (by rw [g.len];omega)).mpr ((h.one g hd).symm.trans
        ((none_iff X.legal (by rw [h.len];omega)).mp p))⟩
    | some q =>
      obtain ⟨v,pv,e⟩ := h.above g hd p
      exact .inr ⟨q,v,rfl,pv,e⟩
  | succ r ih =>
    have val : ∀ ⦃i j⦄, R i j → V X.values (r+1+1) i = V Y.values (r+1+1) j := by
      intro i j e
      rw [step (valid e).1,step (valid e).2]
      rcases ih.2 e with ⟨f,g⟩|⟨u,v,f,g,eq⟩
      · rw [f,g]
      · rw [f,g]; simp only [ih.1 e,ih.1 eq]
    refine ⟨val,?_⟩
    intro i j e
    cases ef : P X.values (r+1+1) i with
    | none =>
      left
      refine ⟨rfl,(none_iff Y.legal (valid e).2).mpr ?_⟩
      rw [← val e]; exact (none_iff X.legal (valid e).1).mp ef
    | some k =>
      obtain ⟨d,hd,eq⟩ := sprig_transfer (left _ _) (left _ _) ih.2 val e
        (m:=V X.values (r+1+1) i) (k:=k) (next_iff.mp ef)
      rw [val e] at hd
      exact .inr ⟨k,d,rfl,next_iff.mpr hd,eq⟩

end ZeroY.IBMS.Seven
