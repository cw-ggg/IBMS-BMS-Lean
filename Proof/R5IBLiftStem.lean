import R5IBLiftCopy

/-! 可见叶的底行祖先链上，除总根外，第 1 行均至少为 2。 -/
namespace ZeroY.IBMS.Lift
open Tree RankBridge YesMetaZFC.BMS
set_option autoImplicit false

variable {p T X Y : Expr} {a b i j : Nat} {l : Sequence}

def Clear (X : Expr) (i : Nat) : Prop :=
  (i = 0 ∨ Forest.Ancestor (Gap.P X.values 0) i 0) ∧
  ∀ j, j = i ∨ Forest.Ancestor (Gap.P X.values 0) i j →
    j = 0 ∨ 2 ≤ Gap.V X.values 1 j

structure Stem (p : Expr) (a i : Nat) : Prop where
  base : Base p
  pos : 0 < a
  place : At p a i
  fresh : a = 1 ∨ p.values.length = i+1
  clear : ∀ {X : Expr}, p.values <+: X.values → Clear X i

theorem stem_base (h : Base p) : Stem p 1 0 := by
  have z : p.values[0]?.getD 0 = 1 := StrictPath.V_zero p 0 h.1
  refine ⟨h,by decide,⟨h.1,z,fun j hj hl => by have := h.2 j hj hl; omega⟩,.inl rfl,?_⟩
  intro X _
  refine ⟨.inl rfl,?_⟩
  rintro j (rfl|anc)
  · exact .inl rfl
  · have := Forest.ancestor_lt (Gap.left _ _) anc; omega

theorem base_more (h : Base p) (prev : T.values = p.values ++ l) (hi : ∀ c ∈ l, 3 ≤ c) :
    Base T := by
  have := h.1
  refine ⟨by rw [prev,List.length_append]; omega,?_⟩
  intro j hj hl
  rw [prev]
  rcases lt_or_ge j p.values.length with less|more
  · rw [List.getElem?_append_left less]; exact h.2 j hj less
  rw [prev,List.length_append] at hl
  rw [List.getElem?_append_right more,List.getElem?_eq_getElem (by omega),Option.getD_some]
  exact hi _ (List.getElem_mem _)

theorem Stem.before (h : Stem p a i) (gap : a+2 ≤ b) (root : a=1 → b=3)
    (prev : T.values = p.values ++ l) (hi : ∀ c ∈ l, b ≤ c) :
    Base T ∧ At T a i ∧ (∀ j, i < j → j < T.values.length → b ≤ T.values[j]?.getD 0) := by
  have ha := h.pos
  obtain ⟨ip,loc,_⟩ := h.place
  have high (j : Nat) (hj : i < j) (hl : j < T.values.length) : b ≤ T.values[j]?.getD 0 := by
    rw [prev]
    rcases lt_or_ge j p.values.length with less|more
    · rw [List.getElem?_append_left less]
      have := h.base.2 j (by omega) less
      have := h.fresh
      omega
    rw [prev,List.length_append] at hl
    rw [List.getElem?_append_right more,List.getElem?_eq_getElem (by omega),Option.getD_some]
    exact hi _ (List.getElem_mem _)
  refine ⟨base_more h.base prev (fun c hc => by have := hi c hc; omega),⟨?_,?_,?_⟩,high⟩
  · rw [prev,List.length_append]; omega
  · rw [prev,List.getElem?_append_left ip,loc]
  · intro j hj hl; have := high j hj hl; omega

theorem Stem.node (h : Stem p a i) (gap : a+2 ≤ b) (root : a=1 → b=3)
    (prev : T.values = p.values ++ l) (hi : ∀ c ∈ l, b ≤ c) (put : Put T [b] X)
    (pre : X.values <+: Y.values) :
    Clear Y T.values.length ∧ Gap.V Y.values 1 T.values.length = b-a := by
  obtain ⟨_,⟨it,loc,_⟩,high⟩ := h.before gap root prev hi
  have pp : T.values <+: Y.values := (show T.values <+: X.values from ⟨[b],Eq.symm put⟩).trans pre
  have cl := h.clear ((show p.values <+: T.values from ⟨l,prev.symm⟩).trans pp)
  obtain ⟨r,yr⟩ := pre
  unfold Put at put
  rw [put,List.append_assoc] at yr
  have vy : Y.values[T.values.length]?.getD 0 = b := by
    rw [← yr,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have vi : Y.values[i]?.getD 0 = a := by rw [← yr,List.getElem?_append_left it,loc]
  have par : Gap.P Y.values 0 T.values.length = some i := by
    apply Gap.initial it (by omega)
    intro j hj hl
    rw [vy,← yr,List.getElem?_append_left hl]
    exact high j hj hl
  have val : Gap.V Y.values 1 T.values.length = b-a := by
    rw [Gap.step (r:=0) (by rw [← yr]; simp),par]
    change Y.values[T.values.length]?.getD 0 - Y.values[i]?.getD 0 = b-a
    rw [vi,vy]
  refine ⟨⟨.inr ?_,?_⟩,val⟩
  · rcases cl.1 with rfl|anc
    · exact .single par
    · exact .head par anc
  · rintro j (rfl|anc)
    · exact .inr (by omega)
    apply cl.2
    rcases transGen_head anc with e|⟨k,e,d⟩
    · exact .inl (Option.some.inj (e.symm.trans par))
    · obtain rfl := Option.some.inj (e.symm.trans par)
      exact .inr d

theorem Stem.extend (h : Stem p a i) (gap : a+2 ≤ b) (root : a=1 → b=3)
    (prev : T.values = p.values ++ l) (hi : ∀ c ∈ l, b ≤ c) (put : Put T [b] X) :
    Stem X b T.values.length := by
  have ha := h.pos
  have len : X.values.length = T.values.length+1 := by unfold Put at put; simp [put]
  refine ⟨base_more (h.before gap root prev hi).1 put (by simp; omega),by omega,
    ⟨by omega,?_,fun _ _ _ => by omega⟩,.inr len,fun pre => (h.node gap root prev hi put pre).1⟩
  unfold Put at put
  rw [put,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl

theorem Stem.two (h : Stem p a i) (prev : T.values = p.values ++ l)
    (hi : ∀ c ∈ l, a+2 ≤ c) (put : Put T [a+2] X) : Base T ∧ At T a i ∧
    (∀ j, i < j → j < T.values.length → a+2 ≤ T.values[j]?.getD 0) ∧
    mountainParent X.values 1 T.values.length = some 0 := by
  have root : a = 1 → a+2 = 3 := by omega
  obtain ⟨base,atp,hp⟩ := h.before le_rfl root prev hi
  obtain ⟨cl,val⟩ := h.node le_rfl root prev hi put (List.prefix_refl _)
  have ht := base.1
  refine ⟨base,atp,hp,Gap.next_iff.mpr ⟨cl.1.resolve_left (by omega),?_,?_⟩⟩
  · have hz : Gap.V X.values 1 0 = 1 := StrictPath.V_zero X 1 (by unfold Put at put; simp [put])
    simp only [Nat.zero_add] at *
    omega
  · intro j hj less
    have := cl.2 j (.inr hj)
    simp only [Nat.zero_add] at *
    omega

end ZeroY.IBMS.Lift
