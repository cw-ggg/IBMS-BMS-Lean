import R5IBSevenFirstRow

/-! 删去一列，若后一列不高于所删列，整个像内父图不变。 -/
namespace ZeroY.IBMS.Seven.Generic
open Tree Gap Forest Price RankBridge More Relation
set_option autoImplicit false
variable {A B : Expr} {a b : Nat} {u v : Sequence}

def skipAt (n i : Nat) := if i < n then i else i+1

theorem insert_before (x : A.values = u ++ (a::v)) (y : B.values = u ++ (b::a::v)) (le : a ≤ b) :
    Branch.Embeds A B (skipAt u.length) := by
  let n := u.length
  let e := skipAt n
  have len : B.values.length = A.values.length+1 := by simp [x,y];omega
  have cols : Branch.Columns A.values.length B.values.length e := by
    constructor
    · intro i hi;unfold e skipAt;split <;> omega
    intro i j lt hi;unfold e skipAt;split_ifs <;> omega
  have val (i : Nat) : V A.values 0 i = V B.values 0 (e i) := by
    rw [Gap.base,Gap.base,x,y]
    by_cases h : i < n
    · rw [show e i = i from if_pos h,List.getElem?_append_left h,List.getElem?_append_left h]
    rw [show e i = i+1 from if_neg h,List.getElem?_append_right (show u.length ≤ i from by omega),
      List.getElem?_append_right (show u.length ≤ i+1 from by omega),
      show i+1-u.length = i-u.length+1 by omega];rfl
  have low : V A.values 0 n ≤ V B.values 0 n := by
    rw [Gap.base,Gap.base,x,y,List.getElem?_append_right le_rfl,List.getElem?_append_right le_rfl,Nat.sub_self];exact le
  have sync : Sync A B (fun i j => i < A.values.length ∧ j = e i) := by
    refine ⟨fun _ _ r => ⟨r.1,r.2 ▸ cols.bound r.1⟩,?_,?_⟩
    · rintro i j ⟨_,rfl⟩;exact val i
    rintro i j ⟨hi,rfl⟩
    cases p : P A.values 0 i with
    | none =>
      exact .inl ⟨rfl,(none_iff B.legal (cols.bound hi)).mpr ((val i).symm.trans ((none_iff A.legal hi).mp p))⟩
    | some j =>
      have lt := left _ _ p
      have sm : V A.values 0 j < V A.values 0 i := layerParent_some_value_lt p
      have high (k : Nat) (lo : j < k) (up : k < i) : V A.values 0 i ≤ V A.values 0 k := by
        rw [P,mountainParent,layerParent_eq_nearestSmaller] at p
        have h := (nearestSmaller_some_iff (fun h => linearParent_leftward h)).mp p
        exact not_lt.mp (fun z => not_le.mpr lo (h.2.2 _ (linearParent_ancestor_of_lt up) z))
      refine .inr ⟨j,e j,rfl,initial (cols.mono lt hi) ((val j).symm.trans_lt (sm.trans_eq (val i))) ?_,lt.trans hi,rfl⟩
      intro k lo up
      change V B.values 0 (e i) ≤ V B.values 0 k
      rw [← val]
      by_cases z : k = n
      · subst k
        apply le_trans _ low
        have h : j < n ∧ n ≤ i := by unfold e skipAt at up lo;split_ifs at up lo <;> omega
        rcases h.2.eq_or_lt with rfl|p
        · exact le_rfl
        exact high n h.1 p
      let w := if k < n then k else k-1
      have ew : e w = k := by unfold e w skipAt;split_ifs <;> omega
      have bw : j < w ∧ w < i := by unfold e skipAt at lo up;unfold w;split_ifs at * <;> omega
      rw [← ew,← val];exact high w bw.1 bw.2
  refine ⟨cols,?_⟩
  intro r i j p
  obtain ⟨v,anc,_,rfl⟩ := (sync.rows r).2.anc (show i < A.values.length ∧ e i = e i from ⟨target_lt p,rfl⟩) (.single p)
  exact anc

end ZeroY.IBMS.Seven.Generic
