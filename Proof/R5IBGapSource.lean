import R5IBGapBase
import R5IBPathBase

/-! 三个冻结块与来源的两个普通块逐行一致。 -/
namespace ZeroY.IBMS.Gap
set_option autoImplicit false
variable {k d : Nat} {a s : Expr}

theorem compare_parents (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hs : s.values = S k d) {r : Nat} (hr : r < k-2) (j : Nat) (hj : j < 12) :
    frozenParent a (F d) 0 r j = frozenParent s ∅ 3 r j := by
  have u := rowsA hd hk hr.le
  have v := rowsS hd hk hr.le
  have al : (A k d).length = 4 := rfl
  have sl : (S k d).length = 7 := rfl
  have pv := v.p3 hr
  have he : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [frozenParent,copiedMountainParent,ha,hs,al,sl,memF,mountainParent_zero,
      u.p1,u.p2,u.p3,pv,v.p1,v.p2,v.p4,v.p5,v.p6,edge]
  all_goals split_ifs <;> first | rfl | omega

theorem seq_ext {x y : Sequence} (hl : x.length = y.length)
    (hh : ∀ j, j < x.length → x[j]?.getD 0 = y[j]?.getD 0) : x = y := by
  apply List.ext_getElem hl
  intro j hj hj'
  simpa only [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hj',Option.getD_some] using hh j hj

theorem topA (hd : 2 ≤ d) (hk : d+2 ≤ k) :
    (mountainLayer (A k d) (k-2)).values = [1,2,1,2] := by
  have u := rowsA hd hk (le_refl (k-2))
  have len : (mountainLayer (A k d) (k-2)).values.length = 4 := by
    rw [mountainLayer,layerAfter_length]; rfl
  refine seq_ext len ?_
  intro j hj
  rw [len] at hj
  change V _ _ j = _
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl
  · exact u.v0
  · exact u.v1.trans (show k-(k-2) = 2 by omega)
  · exact u.v2.trans (show diff k d (k-2) = 1 by unfold diff; split <;> omega)
  · exact u.v3.trans (show k-(k-2) = 2 by omega)

theorem topS (hd : 2 ≤ d) (hk : d+2 ≤ k) :
    (mountainLayer (S k d) (k-2)).values = [1,2,1,1,2,1,2] := by
  have u := rowsS hd hk (le_refl (k-2))
  have len : (mountainLayer (S k d) (k-2)).values.length = 7 := by
    rw [mountainLayer,layerAfter_length]; rfl
  refine seq_ext len ?_
  intro j hj
  rw [len] at hj
  change V _ _ j = _
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact u.v0
  · exact u.v1.trans (show k-(k-2) = 2 by omega)
  · exact u.v2.trans (show diff k d (k-2) = 1 by unfold diff; split <;> omega)
  · exact u.v3.trans (show k-1-(k-2) = 1 by omega)
  · rw [u.v4,show k-(k-2) = 2 by omega]; rfl
  · exact u.v5.trans (show diff (b k) d (k-2) = 1 by unfold diff; split <;> omega)
  · rw [u.v6,show k-(k-2) = 2 by omega]; rfl

theorem compare_rows (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hs : s.values = S k d) (r : Nat) :
    frozenRow a (F d) (k-2) 0 3 r = frozenRow s ∅ (k-2) 3 2 r := by
  unfold frozenRow
  have top : copyMountainRow (mountainLayer a.values (k-2)).values 0 (a.values.length-1) 3 =
      copyMountainRow (mountainLayer s.values (k-2)).values 3 (s.values.length-1) 2 := by
    rw [ha,hs,topA hd hk,topS hd hk]; rfl
  rw [top]
  apply sumRow_foldr_congr_parent
  intro i hi j hj
  rw [hs,topS hd hk] at hj
  exact compare_parents hd hk ha hs (List.mem_range.mp (List.mem_of_mem_drop hi)) j hj

theorem source_eq (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hs : s.values = S k d) : source a (F d) 0 = s := by
  have sa := siteA hd hk ha
  have ss := siteS hd hk hs
  have al : a.values.length-1 = 3 := by rw [ha]; rfl
  have sl : s.values.length-1 = 6 := by rw [hs]; rfl
  have pre := List.prefix_iff_eq_take.mp (frozen_prefix s ∅ (by decide : 0 ≤ 2))
  rw [frozen_empty s 0,expandY_zero] at pre
  change s.values.take (s.values.length-1) = (frozen s ∅ 2).values.take (s.values.take (s.values.length-1)).length at pre
  rw [sl,hs,show ((S k d).take 6).length = 6 from rfl] at pre
  have last := StrictPath.first_value ss (m:=1) (F:=∅) (.inl rfl) (Nat.zero_le _) 6 sl.ge
  rw [sl,if_pos rfl] at last
  apply Expr.ext
  rw [source_values sa,al,frozen_at_site sa,compare_rows hd hk ha hs]
  change (frozenRow s ∅ (k-2) 3 2 0).take 6 ++ [_] = s.values
  rw [← frozen_at_site ss,← pre,frozen_at_site ss]
  unfold StrictPath.W at last
  rw [last,StrictPath.V,hs]
  rfl

theorem verified (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d) :
    VerifySource a (F d) (k-2) 0 := by
  let s : Expr := ⟨S k d,legalS hd hk⟩
  have hs : s.values = S k d := rfl
  have al : a.values.length-1 = 3 := by rw [ha]; rfl
  unfold VerifySource
  rw [source_eq hd hk ha hs,al]
  refine ⟨siteS hd hk hs,rfl,fun r _ => compare_rows hd hk ha hs r,?_⟩
  intro r hr j hj
  rw [frozen_at_site (siteA hd hk ha),frozenRow_length (siteA hd hk ha),al] at hj
  exact compare_parents hd hk ha hs hr j hj

theorem frozen_eq (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hs : s.values = S k d) (m : Nat) : frozen a (F d) (m+1) = expandY s m := by
  rw [(verified hd hk ha).identity (siteA hd hk ha),source_eq hd hk ha hs]

theorem good (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hs : s.values = S k d) (path : Relation.TransGen YStep s a) : Accepted a 1 (F d) := by
  refine .inr ⟨Nat.zero_lt_one,allowed hd hk ha,k-2,0,siteA hd hk ha,verified hd hk ha,.inr ?_⟩
  rw [source_eq hd hk ha hs]
  exact ⟨(StrictPath.greedy_iff_strict a s).mpr path,(frozen_eq hd hk ha hs 0).symm⟩

end ZeroY.IBMS.Gap
