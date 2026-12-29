import R5IBTreeTwo

/-! 标签内列的实际父及行值。 -/
namespace ZeroY.IBMS.Tree
open StrictPath
set_option autoImplicit false
variable {p x q : Expr} {a i j d r n : Nat}

theorem put_len (hx : Put p (shift a q) x) : x.values.length = p.values.length + q.values.length := by
  unfold Put at hx; simp [hx,shift]

theorem put_val (hx : Put p (shift a q) x) (hj : j < q.values.length) :
    V x 0 (p.values.length+j) = V q 0 j + a := by
  change x.values[_]?.getD 0 = q.values[j]?.getD 0 + a
  unfold Put at hx
  rw [hx,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,shift,
    List.getElem?_map,List.getElem?_eq_getElem hj]; rfl

theorem put_at (hp : At p a i) (hx : Put p (shift a q) x) : V x 0 i = a := by
  change x.values[i]?.getD 0 = _
  unfold Put at hx
  rw [hx,List.getElem?_append_left hp.1,hp.2.1]

theorem at_pos (hp : At p a i) : 0 < a := by
  rw [← hp.2.1,List.getElem?_eq_getElem hp.1,Option.getD_some]
  exact p.legal.1 _ (List.getElem_mem _)

theorem put_exists (hp : Anchor p a) (q : Expr) : ∃ x, Put p (shift a q) x := by
  obtain ⟨i,hi⟩ := hp
  have hn : p.values ≠ [] := List.length_pos_iff.mp (Nat.zero_lt_of_lt hi.1)
  refine ⟨⟨p.values ++ shift a q,?_,?_⟩,rfl⟩
  · intro n h
    rcases List.mem_append.mp h with h|h
    · exact p.legal.1 n h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    have := at_pos hi
    omega
  · exact .inr ((List.head?_append_of_ne_nil _ hn).trans (p.legal.2.resolve_left hn))

/-- 允许 a = 0 时直接接尾，不引入新的父。 -/
def Dock (p : Expr) (a i : Nat) : Prop := At p a i ∨ (a = 0 ∧ i = p.values.length)

/-- 底行无父者在拼接后以 i 为父，其余父边只移列号。 -/
def move (n i r : Nat) : Option Nat → Option Nat
  | none => if r = 0 ∧ i < n then some i else none
  | some d => some (n+d)

theorem move_some (u : Option Nat) : move n i r u = some (n+d) ↔ u = some d := by
  cases u with
  | none => by_cases h : r = 0 ∧ i < n <;> simp [move,h]; omega
  | some k => simp [move]

theorem put_parent0 (hp : Dock p a i) (hx : Put p (shift a q) x) (hj : j < q.values.length) :
    mountainParent x.values 0 (p.values.length+j) = move p.values.length i 0 (mountainParent q.values 0 j) := by
  have v := put_val hx hj
  cases e : mountainParent q.values 0 j with
  | none =>
    have he : V q 0 j = 1 := (Gap.none_iff q.legal hj).mp e
    rcases hp with hp|⟨rfl,rfl⟩
    case inr =>
      simp only [move,lt_self_iff_false,and_false,↓reduceIte]
      apply (Gap.none_iff x.legal (by rw [put_len hx]; omega)).mpr
      exact v.trans (by rw [he,Nat.add_zero])
    have hi := hp.1
    rw [move,if_pos ⟨rfl,hi⟩]
    apply bottom_parent (by omega) (by rw [put_at hp hx,v,he]; omega)
    intro k hki hkj
    rw [v,he]
    by_cases hk : k < p.values.length
    · change _ ≤ x.values[k]?.getD 0
      unfold Put at hx
      rw [hx,List.getElem?_append_left hk]
      have := hp.2.2 k hki hk; omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
    have hl : l < q.values.length := by omega
    have hq : 0 < V q 0 l := by
      change 0 < q.values[l]?.getD 0
      rw [List.getElem?_eq_getElem hl,Option.getD_some]
      exact q.legal.1 _ (List.getElem_mem _)
    rw [put_val hx hl]; omega
  | some k =>
    have hkj := layerParent_some_lt e
    rw [mountainParent,Forest.layerParent_eq_nearestSmaller] at e
    obtain ⟨_,lt,skip⟩ := (Forest.nearestSmaller_some_iff (fun h => linearParent_leftward h)).mp e
    change V q 0 k < V q 0 j at lt
    apply bottom_parent (by omega) (by rw [v,put_val hx (by omega : k < q.values.length)]; omega)
    intro l hl hu
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p.values.length ≤ l)
    rw [v,put_val hx (by omega : d < q.values.length)]
    apply Nat.add_le_add_right
    exact not_lt.mp (fun bad => (not_le.mpr (by omega : k < d))
      (skip d (linearParent_ancestor_of_lt (by omega)) bad))

/-- 在同一段内比较祖先关系，不要求段首原来无父。 -/
theorem segment_anc {f g : ParentMap} (hf : Forest.Leftward f) (hg : Forest.Leftward g)
    (hj : j < n) (hp : ∀ k, k < n → ∀ l, g (i+k) = some (i+l) ↔ f k = some l) :
    Forest.Ancestor g (i+j) (i+d) ↔ Forest.Ancestor f j d := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    constructor
    · intro h
      rcases YesMetaZFC.BMS.transGen_head h with e|⟨l,e,t⟩
      · exact .single ((hp j hj d).mp e)
      have := Forest.ancestor_lt hg t
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ l)
      have ek := (hp j hj k).mp e
      have hk := hf ek
      exact .head ek ((ih k hk (by omega)).mp t)
    · intro h
      rcases YesMetaZFC.BMS.transGen_head h with e|⟨k,e,t⟩
      · exact .single ((hp j hj d).mpr e)
      have hk := hf e
      exact .head ((hp j hj k).mpr e) ((ih k hk (by omega)).mpr t)

theorem put_row (hp : Dock p a i) (hx : Put p (shift a q) x) (r : Nat) (hj : j < q.values.length) :
    V x r (p.values.length+j) = V q r j + (if r = 0 then a else 0) ∧
    mountainParent x.values r (p.values.length+j) = move p.values.length i r (mountainParent q.values r j) := by
  induction r generalizing j with
  | zero => exact ⟨put_val hx hj,put_parent0 hp hx hj⟩
  | succ r ih =>
    have hlen := put_len hx
    have hl : p.values.length+j < x.values.length := by omega
    have value (k : Nat) (hk : k < q.values.length) : V x (r+1) (p.values.length+k) = V q (r+1) k := by
      have hk' : p.values.length+k < x.values.length := by omega
      have ex := row_rec x r hk'
      have eq := row_rec q r hk
      rw [(ih hk).1,(ih hk).2] at ex
      cases e : mountainParent q.values r k with
      | none =>
        by_cases z : r = 0
        · subst r
          rcases hp with hp|⟨rfl,rfl⟩
          · simp only [e,move,hp.1,and_self,↓reduceIte,Option.map_some,Option.getD_some,put_at hp hx,
              Option.map_none,Option.getD_none] at ex eq
            omega
          · simp only [e,move,lt_self_iff_false,and_false,↓reduceIte,Option.map_none,Option.getD_none] at ex eq
            omega
        · simp only [e,move,z,false_and,↓reduceIte,Option.map_none,Option.getD_none] at ex eq
          omega
      | some t =>
        have ht := layerParent_some_lt e
        simp only [e,move,Option.map_some,Option.getD_some,(ih (by omega : t < q.values.length)).1] at ex eq
        omega
    refine ⟨by simpa using value j hj,?_⟩
    cases e : mountainParent q.values (r+1) j with
    | none =>
      apply (Gap.none_iff x.legal hl).mpr
      exact (value j hj).trans ((Gap.none_iff q.legal hj).mp e)
    | some k =>
      have hk := layerParent_some_lt e
      have ha (l : Nat) : Forest.Ancestor (mountainParent x.values r) (p.values.length+j) (p.values.length+l) ↔
          Forest.Ancestor (mountainParent q.values r) j l := by
        apply segment_anc (Gap.left _ _) (Gap.left _ _) hj
        intro u hu w
        unfold Gap.P
        rw [(ih hu).2,move_some]
      obtain ⟨anc,lt,skip⟩ := Gap.next_iff.mp e
      apply Gap.next_iff.mpr
      refine ⟨(ha k).mpr anc,?_,?_⟩
      · exact (value k (by omega)).trans_lt (lt.trans_eq (value j hj).symm)
      · intro t ht lt'
        by_contra! h
        have := Forest.ancestor_lt (Gap.left _ _) ht
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p.values.length ≤ t)
        have hdk := skip d ((ha d).mp ht) ((value d (by omega)).symm.trans_lt (lt'.trans_eq (value j hj)))
        omega

theorem put_anc (hp : Dock p a i) (hx : Put p (shift a q) x) (r : Nat) (hj : j < q.values.length) :
    Forest.Ancestor (mountainParent x.values r) (p.values.length+j) (p.values.length+d) ↔
      Forest.Ancestor (mountainParent q.values r) j d := by
  apply segment_anc (Gap.left _ _) (Gap.left _ _) hj
  intro k hk l
  unfold Gap.P
  rw [(put_row hp hx r hk).2,move_some]

theorem put_last (hx : Put p (shift a q) x) (hn : 0 < q.values.length) :
    x.values.length-1 = p.values.length+(q.values.length-1) := by rw [put_len hx]; omega

theorem put_site {h y : Nat} (hp : Dock p a i) (hx : Put p (shift a q) x)
    (hs : expansionSite q.values = some (h,y)) :
    expansionSite x.values = some (h,p.values.length+y) := by
  have hy := expansionSite_root_lt hs
  have hn : 0 < q.values.length := by omega
  have hj : q.values.length-1 < q.values.length := by omega
  obtain ⟨he,hu⟩ := (unitDifference_iff _ _ _).mp ((site_iff_unitDifference _ _ _).mp hs)
  apply (site_iff_unitDifference _ _ _).mpr
  rw [unitDifference_iff,put_last hx hn,(put_row hp hx h hj).2,(put_row hp hx (h+1) hj).2,he,hu]
  exact ⟨rfl,rfl⟩

end ZeroY.IBMS.Tree
