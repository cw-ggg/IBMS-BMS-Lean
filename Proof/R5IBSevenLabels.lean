import R5IBSevenWide

/-! 非空末标签的定位。坐标从末棵树的根开始计，故 4 和 7 都移为 0。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {p s A B E X Y q : Expr} {a b d lo k n : Nat} {l r u v w t : Sequence}

def HasTag (E : Expr) : Prop := ∃ u b v q, E.values = u ++ [b] ++ v ++ shift b q ∧
  7 ≤ b ∧ (∀ i ∈ v, b+2 ≤ i) ∧ q.values ≠ []

theorem endings (g : Grove Match a lo p s E Y) (high : 7 ≤ a ∨ 7 ≤ lo) :
    (E = p ∧ Y = s) ∨ (HasTag E ∧ Paid a p s E Y) ∨ ∃ c T U,
      Front Match c a p s T U ∧ Put T [c] E ∧ Put U [c] Y := by
  induction g with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @snoc a lo b p s x y u v w z q t E Y gap bd root prev left right kids pr el er reach _ ih =>
    have hb : 7 ≤ b := by omega
    right
    by_cases e : q.values = []
    · have et := empty_right pr e
      obtain rfl : E = w := Expr.ext (by simp [show E.values = _ from el,shift,e])
      obtain rfl : Y = z := Expr.ext (by simp [show Y.values = _ from er,shift,et])
      rcases ih (.inl hb) with ⟨rfl,rfl⟩ | ⟨tag,pay⟩ | ⟨c,T,U,f,hT,hU⟩
      · exact .inr ⟨b,x,y,.tip gap root prev,left,right⟩
      · refine .inl ⟨tag,?_⟩
        intro m
        obtain ⟨Z,gZ,lt⟩ := pay m
        exact ⟨Z,.snoc gap (Nat.zero_le _) root prev left right gZ empty_pair
          (by simp [Put,shift,Expr.empty]) (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix),lt⟩
      · exact .inr ⟨c,T,U,.branch gap root prev left right f,hT,hU⟩
    obtain ⟨l,_,hw,_,hl⟩ := parts kids
    refine .inl ⟨⟨x.values,b,l,q,?_,hb,fun i h => (hl i h).2,e⟩,
      label_paid gap root prev left right kids pr el er reach e⟩
    rw [show E.values = _ from el,hw,show u.values = _ from left]

def limb (d : Nat) (w : Sequence) (q : Expr) := [d] ++ w ++ shift d q

theorem limb_add (a d : Nat) (w : Sequence) (q : Expr) :
    add a (limb d w q) = limb (d+a) (add a w) q := by
  rw [limb,add_join,add_join,add_shift];rfl

theorem HasTag.locate (tag : HasTag E) (e : E.values = u ++ add 7 (0::r)) :
    ∃ t d w q, 0::r = t ++ limb d w q ∧ (∀ i ∈ w, d+2 ≤ i) ∧ q.values ≠ [] := by
  obtain ⟨z,b,v,q,h,hb,hv,ne⟩ := tag
  rw [List.append_assoc,List.append_assoc] at h
  have p : ∃ f, add 7 (0::r) = f ++ ([b] ++ (v ++ shift b q)) := by
    rcases List.append_eq_append_iff.mp (e.symm.trans h) with ⟨f,_,eq⟩|⟨f,_,eq⟩
    · exact ⟨_,eq⟩
    cases f with
    | nil => exact ⟨[],eq.symm⟩
    | cons c f =>
      obtain ⟨_,ez⟩ := List.cons.inj eq
      change v ++ shift b q = f ++ add 7 (0::r) at ez
      have m : 7 ∈ v ++ shift b q := by rw [ez];simp [add]
      rcases List.mem_append.mp m with m|m
      · have := hv _ m;omega
      have := shift_gt m;omega
  obtain ⟨f,eq⟩ := p
  obtain ⟨t,t',h₁,_,h₂⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨d,w',rfl,rfl,h₃⟩ := List.map_eq_cons_iff.mp h₂
  change add 7 w' = v ++ shift (d+7) q at h₃
  obtain ⟨w,r',rfl,hw,hr⟩ := List.map_eq_append_iff.mp h₃
  have er : r' = shift d q := add_inj 7 (hr.trans (add_shift 7 d q).symm)
  subst r'
  refine ⟨t,d,w,q,h₁,?_,ne⟩
  intro i hi
  have := hv (i+7) (by rw [← hw];exact List.mem_map.mpr ⟨_,hi,rfl⟩)
  omega

theorem tagged_expansion (eq : X.values = u ++ limb d w q) (hi : ∀ i ∈ w, d+2 ≤ i)
    (ne : q.values ≠ []) (m : Nat) :
    (I X m).values = u ++ Next.repeatSeq (limb d w (I q m))
      (if expansionSite q.values = none then m+1 else 1) := by
  have e : X.values = u ++ [d] ++ w ++ shift d q := by rw [eq,limb];simp [List.append_assoc]
  let z := X.take (u ++ [d] ++ w).length
  have ez : z.values = u ++ [d] ++ w := by change X.values.take _ = _;rw [e,List.take_left]
  have el : Put z (shift d q) X := by rw [Put,ez,e]
  cases he : expansionSite q.values with
  | some pair =>
    obtain ⟨h,c⟩ := pair
    let y := z.take (u ++ [d]).length
    let x := y.take u.length
    have ey : y.values = u ++ [d] := by change z.values.take _ = _;rw [ez,List.take_left]
    have ex : x.values = u := by change y.values.take _ = _;rw [ey,List.take_left]
    have left : Put x [d] y := by rw [Put,ey,ex]
    have atp := mark_at left (by rw [ey];exact ez : z.values = y.values ++ w)
      (fun i h => ⟨Nat.zero_le _,hi i h⟩)
    rw [show (I X m).values = _ from put_I (.inl atp) el he m,ez]
    simp [Next.repeatSeq,limb,List.append_assoc]
  | none =>
    have tail := no_site_end he (List.length_pos_iff.mpr ne)
    have repl : I q m = expandY q 0 := by
      rw [I_eq_of_site_le_one (s:=q) (by simp [he]),expandY_eq_take_of_no_site q m he,expandY_zero]
    have rep : X.values = u ++ [d] ++ (w ++ shift d (expandY q 0)) ++ [d+1] := by
      rw [e,shift,tail];simp [shift,Nat.add_comm 1]
    have gt (i : Nat) (h : i ∈ w ++ shift d (expandY q 0)) : d < i := by
      rcases List.mem_append.mp h with h|h
      · have := hi i h;omega
      exact shift_gt h
    obtain ⟨out,actual⟩ := repeat_expand rep gt m
    rw [actual,out,repl,if_pos rfl,Next.repeat_pre];simp [limb,Next.repeatSeq,List.append_assoc]

end ZeroY.IBMS.Seven
