import R5IBDeepRows
import R5IBDeepOnly

/-! 深末列来源的父映射、三块与两块的构造行相等。 -/
namespace ZeroY.IBMS.Deep
open Gap Forest LocalFreeze
set_option autoImplicit false
variable {X Y : Expr} {x y d i j k b r : Nat} {F : Freeze}

theorem dlast (s : Site X x y d b) : (D s).values.length-1 = loc x y x := by rw [dlen,Nat.add_sub_cancel]

theorem dmapped (s : Site X x y d b) (lo : y < i) (hi : i ≤ x) (hr : r < 2) :
    P (D s).values r (loc x y i) = if (r,i) ∈ M X x y d then P X.values r i else
      (P X.values r i).map (LocalFreeze.trans y (x-y) 1) := by
  rcases show r=0 ∨ r=1 by omega with rfl|rfl
  · obtain ⟨j,h,l⟩ := s.parent lo hi
    rw [dparent s lo hi h,h]; simp [LocalFreeze.trans,loc,not_lt.mpr l]
  rw [(drow s lo hi).1]
  by_cases m : (1,i) ∈ M X x y d
  · simp [m,(memM.mp m).2.2.2.1,move]
  cases P X.values 1 i <;> simp [m,move,LocalFreeze.trans,loc]

theorem parents (s : Site X x y d b) (hr : r < 2) (j : Nat) :
    frozenParent X (M X x y d) y r j = frozenParent (D s) ∅ x r j := by
  have lt := s.lt
  have last := dlast s
  have width : loc x y x - x = x-y := by unfold loc; omega
  by_cases old : j ≤ x
  · rw [StrictPath.first_parent s.site _ _ (by rw [← s.last]; exact old),
      StrictPath.first_parent (dsite s) _ _ (by rw [last]; unfold loc; omega)]
    rcases old.eq_or_lt with rfl|l
    · rcases show r=0 ∨ r=1 by omega with rfl|rfl
      · exact s.baseParent.trans (droot s).1.symm
      · exact s.one.trans (droot_one s).symm
    exact (dpre s l r).2.symm
  by_cases pre : j < loc x y x
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show x-y ≤ j by omega)
    unfold loc at pre
    rw [StrictPath.first_parent (dsite s) _ _ (by rw [last]; exact pre.le)]
    exact (first s.last.symm (by omega : y < i) (by omega) _ _).trans (dmapped s (by omega) (by omega) hr).symm
  have w : 0 < x-y := by omega
  let k := (j-loc x y x)/(x-y)
  let t := (j-loc x y x)%(x-y)
  have ht : t < x-y := Nat.mod_lt _ w
  have ej : j = loc x y x + k*(x-y) + t := by
    have a : (x-y)*k+t = j-loc x y x := Nat.div_add_mod _ _
    rw [Nat.mul_comm] at a; omega
  by_cases z : t = 0
  · have no : (r,x) ∉ M X x y d := by simp
    have eq : j = x + (k+1)*(x-y) := by rw [Nat.succ_mul]; unfold loc at ej; omega
    have eq' : j = loc x y x + k*(loc x y x-x) := by rw [width]; omega
    rw [eq,head s.last.symm lt _ _ _ no,← eq,eq',head last (by unfold loc; omega) _ _ _ (Finset.notMem_empty _),
      dmapped s lt le_rfl hr,if_neg no,Option.map_map,width,trans_comp lt]
  let i := y+t
  have yi : y < i := by unfold i; omega
  have ix : i < x := by unfold i; omega
  have l : x < loc x y i := by unfold loc; omega
  have u : loc x y i < loc x y x := by unfold loc; omega
  have eq : j = loc x y i+(k+1)*(x-y) := by rw [Nat.succ_mul]; unfold loc i; unfold loc at ej; omega
  have eq' : j = loc (loc x y x) x (loc x y i)+k*(loc x y x-x) := by
    rw [width]; rw [Nat.succ_mul] at eq; unfold loc at eq ⊢; omega
  rw [eq,phase s.last.symm yi ix,← eq,eq',phase last l u,if_neg (Finset.notMem_empty _),
    dmapped s yi ix.le hr,width]
  by_cases m : (r,i) ∈ M X x y d
  · obtain ⟨rfl,_,_,a,_⟩ := memM.mp m
    simp only [if_pos m,a,Option.map_some,LocalFreeze.trans,if_pos lt]
  simp only [if_neg m,Option.map_map,trans_comp lt]

theorem top (s : Site X x y d b) :
    copyMountainRow (mountainLayer X.values 2).values y x 3 =
    copyMountainRow (mountainLayer (D s).values 2).values x (loc x y x) 2 := by
  have lt := s.lt
  have a : x ≤ (mountainLayer X.values 2).values.length := by rw [mountainLayer,layerAfter_length,s.len]; omega
  have z : loc x y x ≤ (mountainLayer (D s).values 2).values.length := by
    rw [mountainLayer,layerAfter_length,dlen]; omega
  have l : x < loc x y x := by unfold loc; omega
  have w : loc x y x - x = x-y := by unfold loc; omega
  rw [← show 2+1=3 from rfl,copyMountainRow_succ,copyMountainRow_succ (mountainLayer (D s).values 2).values]
  have blk : ((mountainLayer X.values 2).values.drop y).take (x-y) =
      ((mountainLayer (D s).values 2).values.drop x).take (loc x y x-x) := by
    apply List.ext_getElem (by rw [List.length_take,List.length_take,List.length_drop,List.length_drop]; omega)
    intro j hj hj'
    have h : j < x-y := hj.trans_le (List.length_take_le ..)
    have v := dtop s (Nat.le_add_right y j) (by omega)
    rw [show loc x y (y+j) = x+j by unfold loc; omega] at v
    rw [List.getElem_take,List.getElem_drop,List.getElem_take,List.getElem_drop]
    unfold V at v
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at v
    exact v.symm
  rw [copyMountainRow_succ,copyMountainRow_succ (mountainLayer (D s).values 2).values,blk]
  apply congrArg (· ++ _); apply congrArg (· ++ _)
  have len : (copyMountainRow (mountainLayer X.values 2).values y x 1).length = loc x y x := by
    rw [copyMountainRow_length a lt.le,Nat.one_mul]
  apply seq_ext (by rw [len,copyMountainRow_length z l.le,Nat.zero_mul,Nat.add_zero])
  intro j hj
  rw [len] at hj
  rw [copyMountainRow_getD_prefix z hj]
  rcases lt_or_ge j x with old|new
  · rw [copyMountainRow_getD_prefix a old]; exact (dpre s old 2).1.symm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : x-y ≤ j)
  unfold loc at hj
  have h := copied_val s (by omega : y ≤ i) (by omega) 1 1 le_rfl
  rw [Nat.one_mul] at h
  exact h.trans (dtop s (by omega) (by omega)).symm

theorem rows (s : Site X x y d b) (r : Nat) :
    frozenRow X (M X x y d) 2 y 3 r = frozenRow (D s) ∅ 2 x 2 r := by
  unfold frozenRow
  rw [← s.last,dlast,top s]
  apply sumRow_foldr_congr_parent
  intro i hi j _
  exact parents s (List.mem_range.mp (List.mem_of_mem_drop hi)) j

theorem source_eq (s : Site X x y d b) :
    source X (M X x y d) y = D s := by
  have ds := dsite s
  have a := List.prefix_iff_eq_take.mp (frozen_prefix (D s) ∅ (by decide : 0 ≤ 2))
  rw [frozen_empty _ 0,expandY_zero] at a
  change (D s).values.take _ = (frozen (D s) ∅ 2).values.take ((D s).values.take _).length at a
  rw [List.length_take,Nat.min_eq_left (by omega),dlast] at a
  have last := StrictPath.first_value ds (m:=1) (F:=∅) (.inl rfl) (Nat.zero_le _) _ le_rfl
  rw [if_pos rfl,dlast,StrictPath.W,← frozen_at_site ds] at last
  apply Expr.ext
  rw [source_values s.site,← s.last,frozen_at_site s.site,rows s,← frozen_at_site ds]
  change (frozen (D s) ∅ 2).values.take (loc x y x) ++ [_] = _
  rw [← a,last]
  have e := StrictPath.take_step (D s).values (loc x y x) (by rw [dlen]; omega)
  rw [← dlen,List.take_length] at e
  exact e.symm

theorem verified (s : Site X x y d b) : VerifySource X (M X x y d) 2 y := by
  unfold VerifySource
  rw [source_eq s,← s.last]
  exact ⟨dsite s,by rw [dlast]; unfold loc; omega,fun r _ => rows s r,fun _ hr j _ => parents s hr j⟩

end ZeroY.IBMS.Deep
