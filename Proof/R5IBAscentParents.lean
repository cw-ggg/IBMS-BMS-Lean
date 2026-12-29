import R5IBBranchLift
import R5IBFreezeBase

/-! 由所有行的父图恢复串，并对齐任意底串提升后的复制坐标。 -/
namespace ZeroY.IBMS.Ascent
open YesMetaZFC.BMS ZeroY.BMS Branch Gap
set_option autoImplicit false
variable {A D : Expr} {i j r m k n : Nat}

theorem parents_ext (len : A.values.length = D.values.length)
    (agree : ∀ r j, j < A.values.length → P A.values r j = P D.values r j) : A = D := by
  have eq (r i : Nat) (hi : i < A.values.length) : V A.values r i = V D.values r i := by
    induction h : V A.values r i using Nat.strong_induction_on generalizing r i with
    | h w ih =>
      have hd : i < D.values.length := len ▸ hi
      cases e : P A.values r i with
      | none =>
        rw [← h,(none_iff A.legal hi).mp e,(none_iff D.legal hd).mp ((agree _ _ hi).symm.trans e)]
      | some p =>
        have hp := (left _ _ e).trans hi
        have pos := LocalFreeze.pos A r hp
        have lt : V A.values r p < V A.values r i := layerParent_some_value_lt e
        have a := ih _ (lt.trans_eq h) r p hp rfl
        have u := step (r:=r) hi
        have v := step (r:=r) hd
        rw [e] at u
        rw [← agree r i hi,e] at v
        dsimp at u v
        rw [← a] at v
        have b := ih (V A.values (r+1) i) (by rw [u,← h]; exact Nat.sub_lt (pos.trans lt) pos) (r+1) i hi rfl
        have lt' : V D.values r p < V D.values r i := layerParent_some_value_lt ((agree _ _ hi).symm.trans e)
        rw [← a] at lt'
        rw [u,v] at b
        exact h.symm.trans (((Nat.sub_add_cancel lt.le).symm.trans (congrArg (· + V A.values r p) b)).trans
          (Nat.sub_add_cancel lt'.le))
  apply Expr.ext
  apply List.ext_getElem len
  intro j hj hj'
  have ev : A.values[j]?.getD 0 = D.values[j]?.getD 0 := eq 0 j hj
  simpa only [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hj',Option.getD_some] using ev

/-- 末列只要求各低行父相符。活动行 0 的末值可以先调低。 -/
structure Aligned (c : ExpansionContext (encode A)) (d : ExpansionContext (encode D)) (n : Nat) : Prop where
  pos : 0 < n
  last : d.lastIndex = n + c.lastIndex
  root : d.parentColumn = n + c.parentColumn
  row : d.maximalRow = c.maximalRow
  old : ∀ r i, i < c.lastIndex → P D.values r (n+i) = moved n r (P A.values r i)
  low : ∀ r, r < c.maximalRow → P D.values r d.lastIndex = moved n r (P A.values r c.lastIndex)

variable {c : ExpansionContext (encode A)} {d : ExpansionContext (encode D)}

theorem Aligned.size (a : Aligned c d n) : d.blockLength = c.blockLength := by
  rw [ExpansionContext.blockLength,ExpansionContext.blockLength,a.last,a.root,Nat.add_sub_add_left]

theorem Aligned.length (a : Aligned c d n) (m : Nat) :
    (expandY D m).values.length = n + (expandY A m).values.length := by
  rw [expandY_length,expandY_length,c.length_expand,d.length_expand,a.size,a.root,Nat.add_assoc]

theorem Aligned.shift (a : Aligned c d n) (k i : Nat) :
    copyColumn d k (n+i) = n + copyColumn c k i := by
  rcases lt_or_ge i c.parentColumn with h|h
  · rw [copyColumn_good c k h,copyColumn_good d k (by rw [a.root];omega)]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← Nat.add_assoc,← a.root,copyColumn_local,copyColumn_local]
  unfold ExpansionContext.copyPosition ExpansionContext.copyStart
  rw [a.size,a.root]; omega

end ZeroY.IBMS.Ascent
