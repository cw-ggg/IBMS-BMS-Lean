import R5IBThreeColumns

/-! n = 3 的三个普通上界候选所用的真实路径。 -/
namespace ZeroY.IBMS.Threshold
open RankBridge StrictPath Relation
set_option autoImplicit false

abbrev seven := point 7 (by decide)
abbrev eight := point 8 (by decide)
abbrev nine := point 9 (by decide)
abbrev ten := point 10 (by decide)
def chain : Expr := ⟨[1,4,7,10],by simp [Legal]⟩

theorem chain_step : expandY eight 2 = chain := by
  apply Expr.ext
  decide +kernel

theorem chain_ordinary (m : Nat) : I chain m = expandY chain m := by
  apply I_eq_of_no_candidate
  rintro r j ⟨h,y,e,hr,lt,lo,hi,_,ne⟩
  rw [show expansionSite chain.values = some (2,0) by decide +kernel] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
  change j < 3 at hi
  obtain rfl : r = 1 := by omega
  apply ne
  have a : Forest.Ancestor (mountainParent chain.values 0) 3 2 :=
    .single (by decide +kernel)
  change Forest.Ancestor (mountainParent chain.values 0) 3 j
  rcases show j = 1 ∨ j = 2 by omega with rfl|rfl
  · exact a.tail (by decide +kernel)
  · exact a

theorem chain_two : (expandY chain 2).values = [1,4,7,9,13,17,20,25,30] := by
  decide +kernel

theorem seven_two : (expandY seven 2).values = [1,4,6,10,13,18] := by
  decide +kernel

end ZeroY.IBMS.Threshold
