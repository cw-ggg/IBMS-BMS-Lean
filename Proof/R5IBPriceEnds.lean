import R5IBPriceThree
import R5IBLiftCopy

/-! 非空标签的实际 I 子项及其普通匹配串。 -/
namespace ZeroY.IBMS.Price
open Tree RankBridge Relation Lift
set_option autoImplicit false

variable {a b lo : Nat} {p s x y u v w z q t A B : Expr} {l r : Sequence}

theorem empty_pair : Match Expr.empty Expr.empty := (old_empty Expr.empty).1

theorem empty_right (h : Match q t) (e : q.values = []) : t.values = [] := by
  have eq : q = Expr.empty := Expr.ext e
  have hz : Normalization.rank t = Normalization.rank Expr.empty :=
    h.2.symm.trans ((congrArg rank eq).trans empty_pair.2)
  exact congrArg Expr.values (unique_rank .refl (ordinary.path_prefix List.nil_prefix) hz)

theorem paired_parts {R : Expr → Expr → Prop} (g : Grove R a lo p s x y) :
    ∃ l r, x.values = p.values ++ l ∧ y.values = s.values ++ r ∧
      (∀ c ∈ l, lo ≤ c ∧ a+2 ≤ c) ∧ (∀ c ∈ r, lo ≤ c ∧ a+2 ≤ c) := by
  induction g with
  | nil => exact ⟨[],[],by simp,by simp,by simp,by simp⟩
  | @snoc a lo b p s x y u v w z q t A B gap bd _ _ left right _ _ el er _ ih₁ ih₂ =>
    obtain ⟨l,r,hx,hy,hl,hr⟩ := ih₁
    obtain ⟨l',r',hw,hz,hl',hr'⟩ := ih₂
    unfold Put at *
    refine ⟨l ++ [b] ++ l' ++ shift b q,r ++ [b] ++ r' ++ shift b t,?_,?_,?_,?_⟩
    · simp only [el,hw,left,hx,List.append_assoc]
    · simp only [er,hz,right,hy,List.append_assoc]
    all_goals
      intro c hc
      simp only [List.mem_append,List.mem_singleton] at hc
      rcases hc with ((h|rfl)|h)|h
      · first | have := hl c h; omega | have := hr c h; omega
      · omega
      · first | have := hl' c h; omega | have := hr' c h; omega
      · have := shift_gt h; omega

theorem marked (left : Put x [b] u) (hw : w.values = u.values ++ l)
    (hl : ∀ c ∈ l, 0 ≤ c ∧ b+2 ≤ c) : Anchor w b := by
  unfold Put at left
  refine ⟨x.values.length,by simp [hw,left],?_,?_⟩
  · rw [hw,left,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  intro j hj hj'
  rw [hw,List.getElem?_append_right (by simp [left]; omega)]
  rw [hw,List.length_append] at hj'
  have lu : u.values.length = x.values.length+1 := by simp [left]
  rw [List.getElem?_eq_getElem (by omega : j-u.values.length < l.length),Option.getD_some]
  exact lt_of_lt_of_le (by omega) (hl _ (List.getElem_mem _)).2

theorem repeat_data (left : Put x [b] u) (hw : w.values = u.values ++ l)
    (hl : ∀ c ∈ l, 0 ≤ c ∧ b+2 ≤ c) (el : Put w (shift b q) A)
    (eq : q.values = (expandY q 0).values ++ [1]) (m : Nat) :
    (expandY A m).values = (expandY A 0).values ++
      (List.range m).flatMap (fun _ => [b] ++ l ++ shift b (expandY q 0)) ∧ I A m = expandY A m := by
  have h : A.values = x.values ++ [b] ++ (l ++ shift b (expandY q 0)) ++ [b+1] := by
    unfold Put at el left
    rw [el,hw,left,shift,eq]
    simp [shift,Nat.add_comm 1]
  have gt : ∀ c ∈ l ++ shift b (expandY q 0), b < c := by
    intro c hc
    rcases List.mem_append.mp hc with hl'|h'
    · have := hl c hl'; omega
    · exact shift_gt h'
  have e0 := (repeat_expand h gt 0).1
  rw [e0]; simpa [List.append_assoc] using repeat_expand h gt m

def Paid (a : Nat) (p s A B : Expr) : Prop := ∀ m, ∃ Z,
  Grove Match a 0 p s (I A m) Z ∧ Normalization.rank Z < Normalization.rank B

theorem label_paid (gap : a+2 ≤ b) (root : a = 1 → b = 3)
    (prev : Grove Match a b p s x y) (left : Put x [b] u) (right : Put y [b] v)
    (kids : Grove Match b 0 u v w z) (pr : Match q t) (el : Put w (shift b q) A)
    (er : Put z (shift b t) B) (reach : Down t B) (ne : q.values ≠ []) : Paid a p s A B := by
  obtain ⟨l,r,hw,hz,hl,hr⟩ := paired_parts kids
  obtain ⟨i,hi⟩ := marked left hw hl
  obtain ⟨j,hj⟩ := marked right hz hr
  have hn := List.length_pos_iff.mpr ne
  intro m
  cases he : expansionSite q.values with
  | some pair =>
    obtain ⟨h,c⟩ := pair
    have lt := (rank_lt_step (proper_I hn m)).trans_eq pr.2
    obtain ⟨v',pv,ev⟩ := at_rank lt.le
    obtain ⟨Z,hZ⟩ := put_exists ⟨j,hj⟩ v'
    have re := lift_reach ⟨j,hj⟩ er hZ pv reach
    exact ⟨Z,.snoc gap (Nat.zero_le _) root prev left right kids ⟨.expand pr.1 _,ev.symm⟩
      (Tree.put_I (.inl hi) el he m) hZ re,dock_lt (.inl hj) er hZ pv (ev.trans_lt lt)⟩
  | none =>
    obtain ⟨t',pt,et,eq⟩ := find_one ((rank_lt_step (proper_I hn 0)).trans_eq pr.2)
    obtain ⟨B',eB⟩ := put_exists ⟨j,hj⟩ t'
    have nt : 0 < t'.values.length := by rw [et]; simp
    have nb : 0 < B'.values.length := by rw [put_len eB]; omega
    obtain ⟨ea,ia⟩ := repeat_data left hw hl el (no_site_end he hn) m
    have eb := (repeat_data right hz hr eB et m).1
    have ef := tail_take eB nt
    have re := lift_reach ⟨j,hj⟩ er ef ((path_expand _ _ 0).trans pt) reach
    have pr' : Match (expandY q 0) (expandY t' 0) := ⟨.expand pr.1 0,eq⟩
    have g := repeat_node gap root prev left right kids pr' (tail_take el hn) ef re hw hz ea eb
    rw [ia]
    exact ⟨_,lower g (Nat.zero_le _),lt_of_lt_of_le (Normalization.rank_lt_step (expandY_step nb m))
      (path_le (lift_down ⟨j,hj⟩ er eB pt))⟩


theorem front_case (A B : Expr) (m : Nat) {R : Expr → Expr → Prop} {C : Expr → Expr → Prop}
    (empty : R Expr.empty Expr.empty) (zero : ∀ q t, R q t → q.values = [] → t.values = [])
    (pay : ∀ {a b : Nat} {p s x y u v w z q t : Expr},
      a+2 ≤ b → (a = 1 → b = 3) → Grove R a b p s x y → Put x [b] u → Put y [b] v →
      Grove R b 0 u v w z → R q t → Put w (shift b q) A → Put z (shift b t) B → Down t B →
      q.values ≠ [] → ∃ Z, Grove R a 0 p s (expandY A m) Z ∧ C Z B)
    (g : Grove R a lo p s A B) : (A = p ∧ B = s) ∨
    (∃ Z, Grove R a 0 p s (expandY A m) Z ∧ C Z B) ∨ ∃ k T U,
      Front R k a p s T U ∧ Put T [k] A ∧ Put U [k] B := by
  induction g with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @snoc a lo b p s x y u v w z q t A B gap _ root prev left right kids pr el er reach _ ih =>
    right
    by_cases e : q.values = []
    · have et := zero q t pr e
      obtain rfl : A = w := Expr.ext (by simp [show A.values = _ from el,shift,e])
      obtain rfl : B = z := Expr.ext (by simp [show B.values = _ from er,shift,et])
      rcases ih (fun h => pay h) with ⟨rfl,rfl⟩ | ⟨Z,gZ,lt⟩ | ⟨k,T,U,f,hT,hU⟩
      · exact .inr ⟨b,x,y,.tip gap root prev,left,right⟩
      · exact .inl ⟨Z,.snoc gap (Nat.zero_le _) root prev left right gZ empty
          (by simp [Put,shift,Expr.empty]) (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix),lt⟩
      · exact .inr ⟨k,T,U,.branch gap root prev left right f,hT,hU⟩
    exact .inl (pay gap root prev left right kids pr el er reach e)

theorem end_cases (g : Grove Match a lo p s A B) :
    (A = p ∧ B = s) ∨ Paid a p s A B ∨ ∃ k T U,
      Front Match k a p s T U ∧ Put T [k] A ∧ Put U [k] B := by
  induction g with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @snoc a lo b p s x y u v w z q t A B gap _ root prev left right kids pr el er reach _ ih =>
    right
    by_cases e : q.values = []
    · have et := empty_right pr e
      obtain rfl : A = w := Expr.ext (by simp [show A.values = _ from el,shift,e])
      obtain rfl : B = z := Expr.ext (by simp [show B.values = _ from er,shift,et])
      rcases ih with ⟨rfl,rfl⟩ | pay | ⟨k,T,U,f,hT,hU⟩
      · exact .inr ⟨b,x,y,.tip gap root prev,left,right⟩
      · left
        intro m
        obtain ⟨Z,gZ,lt⟩ := pay m
        exact ⟨Z,.snoc gap (Nat.zero_le _) root prev left right gZ empty_pair
          (by simp [Put,shift,Expr.empty]) (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix),lt⟩
      · exact .inr ⟨k,T,U,.branch gap root prev left right f,hT,hU⟩
    exact .inl (label_paid gap root prev left right kids pr el er reach e)
end ZeroY.IBMS.Price
