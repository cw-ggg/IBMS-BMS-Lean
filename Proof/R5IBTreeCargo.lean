import R5IBTreeBlock

/-! 块内整标签不冻结，且在真实被选子项中仍按新节点值平移。 -/
namespace ZeroY.IBMS.Tree
open StrictPath
set_option autoImplicit false
variable {X Y p q u : Expr} {a i n c b j r h k d : Nat} {F : Freeze}

/-- 从第 n 列开始、附着在第 i 列的末段。 -/
structure Label (X q : Expr) (i n : Nat) : Prop where
  before : i < n
  within : n + q.values.length ≤ X.values.length
  rows : ∀ r j, j < q.values.length → V X r (n+j) = V q r j + (if r = 0 then V X 0 i else 0) ∧
      mountainParent X.values r (n+j) = move n i r (mountainParent q.values r j)

theorem label_of_put (hp : At p a i) (hx : Put p (shift a q) u) (pre : u.values <+: X.values) :
    Label X q i p.values.length := by
  have len := put_len hx
  refine ⟨hp.1,len ▸ pre.length_le,?_⟩
  intro r j hj
  have hi := hp.1
  have e := pref_row pre r (by omega : p.values.length+j < u.values.length)
  rw [e.1,e.2,(pref_row pre 0 (by omega : i < u.values.length)).1,put_at hp hx]
  exact put_row (.inl hp : Dock p a i) hx r hj

theorem Label.no_freeze (label : Label X q i n) (hs : expansionSite X.values = some (h,c))
    (lo : c ≤ i) (hj : j < q.values.length) : ¬ Candidate X r (n+j) := by
  rintro ⟨h',y,he,hr,_,_,_,hp,_⟩
  rw [hs] at he; cases he
  rw [(label.rows r j hj).2] at hp
  have hi := label.before
  cases e : mountainParent q.values r j with
  | none => rw [e,move,if_neg (by omega)] at hp; contradiction
  | some d => rw [e,move,Option.some.injEq] at hp; omega

theorem actual_row (hs : expansionSite X.values = some (h,c)) (hf : Accepted X (k+1) F)
    (hr : r ≤ h) (hj : j < lastCol X + (k+1)*width X c) :
    V (frozen X F (k+1)) r j = W X F h c (k+1) r j := by
  induction r generalizing j with
  | zero =>
    change (frozen X F (k+1)).values[j]?.getD 0 = _
    rw [frozen_at_site hs]; rfl
  | succ r ih =>
    have hlen : (frozen X F (k+1)).values.length = lastCol X + (k+1)*width X c := by
      rw [frozen_length,child_len hs]
    have jl : j < (frozen X F (k+1)).values.length := hlen.symm ▸ hj
    have e := row_rec (frozen X F (k+1)) r jl
    rw [hf.low hs hr jl,ih (by omega) hj,copy_rec hs hf hr hj] at e
    cases f : frozenParent X F c r j with
    | none => rw [f] at e; exact Nat.add_right_cancel e.symm
    | some u =>
      have := trial_left hs F r f
      rw [f,Option.map_some,Option.map_some,ih (by omega) (by omega : u < lastCol X + (k+1)*width X c)] at e
      exact Nat.add_right_cancel e.symm

theorem Label.parent_copy (label : Label X q i n) (hs : expansionSite X.values = some (h,c))
    (hf : Accepted X (k+1) F) (lo : c ≤ i) (hi : n + q.values.length ≤ lastCol X)
    (hj : j < q.values.length) (r b : Nat) :
    frozenParent X F c r (col X c (b+1) (n+j)) = move (col X c (b+1) n) (col X c (b+1) i) r
      (mountainParent q.values r j) := by
  have hl := label.before
  have no : (r,n+j) ∉ F := fun e => label.no_freeze hs lo hj (hf.allowed e)
  rw [fparent_col _ _ _ (by omega : c ≤ n+j) (by omega)]
  simp only [show n+j ≠ c by omega,↓reduceIte,no,Gap.P,(label.rows r j hj).2]
  cases e : mountainParent q.values r j with
  | none =>
    have h' : col X c (b+1) i < col X c (b+1) n := by unfold col; omega
    by_cases hr : r = 0 <;> simp [move,hr,h',hl,Nat.not_lt.mpr lo]
  | some d => simp [move,Nat.not_lt.mpr (by omega : c ≤ n+d),col,Nat.add_right_comm]

theorem Label.value_copy (label : Label X q i n) (hs : expansionSite X.values = some (h,c))
    (hf : Accepted X (k+1) F) (lo : c ≤ i) (hi : n + q.values.length ≤ lastCol X)
    (pos : 0 < h) (bound : b+1 ≤ k+1) (hr : r ≤ h) (hj : j < q.values.length) :
    W X F h c (k+1) r (col X c (b+1) (n+j)) = V q r j +
      (if r = 0 then W X F h c (k+1) 0 (col X c (b+1) i) else 0) := by
  have hl := label.before
  induction hr using Nat.decreasingInduction generalizing j with
  | self =>
    rw [top_col hs (by omega : c ≤ n+j) (by omega) bound,if_neg (by omega),Nat.add_zero]
    have e := (label.rows h j hj).1
    rw [if_neg (by omega),Nat.add_zero] at e
    exact e
  | of_succ r hr ih =>
    induction j using Nat.strong_induction_on with
    | h j inner =>
      rw [copy_rec hs hf hr (col_lt (by omega : n+j < lastCol X) bound),ih hj,
        label.parent_copy hs hf lo hi hj,if_neg (by omega : r+1 ≠ 0),Nat.add_zero]
      have e := row_rec q r hj
      rw [e]
      cases eq : mountainParent q.values r j with
      | none =>
        have h' : col X c (b+1) i < col X c (b+1) n := by unfold col; omega
        by_cases z : r = 0 <;> simp [move,z,h']
      | some d =>
        have lt := layerParent_some_lt eq
        rw [move,Option.map_some,Option.getD_some,Option.map_some,Option.getD_some,
          show col X c (b+1) n+d = col X c (b+1) (n+d) by unfold col; omega,
          inner d lt (by omega),Nat.add_assoc]

theorem Label.put_copy (label : Label X q i n) (hs : expansionSite X.values = some (h,c))
    (hf : Accepted X (k+1) F) (lo : c ≤ i) (hi : n + q.values.length ≤ lastCol X)
    (pos : 0 < h) (bound : b+1 ≤ k+1) :
    let D := frozen X F (k+1)
    Put (D.take (col X c (b+1) n)) (shift (V D 0 (col X c (b+1) i)) q)
      (D.take (col X c (b+1) (n+q.values.length))) := by
  let D := frozen X F (k+1)
  have len : D.values.length = lastCol X + (k+1)*width X c := by
    dsimp only [D]; rw [frozen_length,child_len hs]
  have endb : col X c (b+1) n + q.values.length ≤ D.values.length := by
    have := Nat.mul_le_mul_right (width X c) bound
    unfold col; omega
  change D.values.take (col X c (b+1) (n+q.values.length)) = D.values.take _ ++ _
  rw [show col X c (b+1) (n+q.values.length) = col X c (b+1) n+q.values.length by unfold col; omega,
    List.take_add]
  apply congrArg (D.values.take (col X c (b+1) n) ++ ·)
  unfold shift
  apply List.ext_getElem (by rw [List.length_map,List.length_take,List.length_drop]; omega)
  intro j hj hj'
  rw [List.length_map] at hj'
  have e := label.value_copy hs hf lo hi pos bound (Nat.zero_le h) hj'
  have hi' : i < lastCol X := by have := label.before; omega
  rw [if_pos rfl,← actual_row hs hf (Nat.zero_le _) (col_lt hi' bound),
    ← actual_row hs hf (Nat.zero_le _) (col_lt (by omega : n+j < lastCol X) bound),
    show col X c (b+1) (n+j) = col X c (b+1) n+j by unfold col; omega] at e
  change D.values[col X c (b+1) n+j]?.getD 0 = q.values[j]?.getD 0 + _ at e
  rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem hj',Option.getD_some,Option.getD_some] at e
  rw [List.getElem_take,List.getElem_drop,List.getElem_map]
  exact e

/-- 新块首以原末列父在前一块的像为父，内部列沿本块复制。 -/
theorem copied_bottom (hs : expansionSite X.values = some (h,c)) (hf : Accepted X (k+1) F)
    (pos : 0 < h) (lo : c ≤ i) (hi : i < lastCol X) (bound : b+1 ≤ k+1)
    (e : mountainParent X.values 0 (if i = c then lastCol X else i) = some d) :
    mountainParent (frozen X F (k+1)).values 0 (col X c (b+1) i) =
      some (col X c (if i = c then b else b+1) d) := by
  let z := if i = c then lastCol X else i
  have hz : c < z := by unfold z; split <;> omega
  have hz' : z ≤ lastCol X := by unfold z; split <;> omega
  have anc := block_anc hs hz hz'
  have low : c ≤ d := by
    rcases Forest.ancestor_eq_or_below_parent e anc with rfl|a
    · exact le_rfl
    · exact (Forest.ancestor_lt (Gap.left _ _) a).le
  have no : (0,z) ∉ F := by
    intro bad
    obtain ⟨_,_,_,bad,_⟩ := hf.allowed bad
    exact Nat.lt_irrefl _ bad
  have lt : col X c (b+1) i < (frozen X F (k+1)).values.length := by
    rw [frozen_length,child_len hs]; exact col_lt hi bound
  rw [hf.low hs pos lt,fparent_col _ _ _ lo hi]
  rw [if_neg no,show Gap.P X.values 0 z = some d from e,Option.map_some,if_neg (Nat.not_lt.mpr low)]

theorem copied_gap (hs : expansionSite X.values = some (h,c)) (hf : Accepted X (k+1) F)
    (pos : 0 < h) (lo : c ≤ i) (hi : i < lastCol X) (bound : b+1 ≤ k+1)
    (old : 2 ≤ V X 1 i) (tip : 2 < V X 1 (lastCol X)) :
    2 ≤ V (frozen X F (k+1)) 1 (col X c (b+1) i) := by
  have hl := col_lt (c:=c) hi bound
  rcases (show 1 ≤ h from pos).eq_or_lt with rfl|hr
  · rw [actual_row hs hf le_rfl hl,top_col hs lo hi bound]; exact old
  let z := if i = c then lastCol X else i
  have hz : z < X.values.length := by unfold z; unfold lastCol at *; split <;> omega
  have val : 2 ≤ V X 1 z := by unfold z; split <;> omega
  obtain ⟨d,e⟩ : ∃ d, mountainParent X.values 1 z = some d := by
    cases e : mountainParent X.values 1 z with
    | some d => exact ⟨_,rfl⟩
    | none =>
      have he : V X 1 z = 1 := (Gap.none_iff X.legal hz).mp e
      omega
  have lt : col X c (b+1) i < (frozen X F (k+1)).values.length := by
    rw [frozen_length,child_len hs]; exact hl
  have ne : mountainParent (frozen X F (k+1)).values 1 (col X c (b+1) i) ≠ none := by
    rw [hf.low hs hr lt,fparent_col _ _ _ lo hi,show Gap.P X.values 1 z = some d from e]
    split <;> split <;> simp
  have notone : V (frozen X F (k+1)) 1 (col X c (b+1) i) ≠ 1 := mt (Gap.none_iff
    (frozen X F (k+1)).legal lt).mpr ne
  have positive : 0 < V (frozen X F (k+1)) 1 (col X c (b+1) i) := by
    rw [V,List.getElem?_eq_getElem (by simpa [mountainLayer,layerAfter_length] using lt),Option.getD_some]
    exact (mountainLayer_legal (frozen X F (k+1)).legal 1).1 _ (List.getElem_mem _)
  omega

end ZeroY.IBMS.Tree
