import R5IBFreezeRows

/-! 对所有相位比较试冻结和普通来源的构造行。 -/
namespace ZeroY.IBMS.LocalFreeze
open Gap Forest
set_option autoImplicit false
variable {X : Expr} {x y d i j k b r : Nat} {F : Freeze}

def trans (y w k j : Nat) := if j < y then j else j+k*w

theorem phase (last : X.values.length-1 = x) (lo : y < i) (hi : i < x) (F : Freeze) (k r : Nat) :
    frozenParent X F y r (loc x y i+k*(x-y)) =
    if (r,i) ∈ F then P X.values r i else (P X.values r i).map (trans y (x-y) (k+1)) := by
  have a := frozenParent_at X F r y k (i-y) (x-y) (by rw [last]) (by omega)
  simp only [last,show i-y ≠ 0 by omega,↓reduceIte,Nat.add_sub_of_le lo.le] at a
  rw [show loc x y i+k*(x-y) = x+k*(x-y)+(i-y) by unfold loc; omega]
  exact a

theorem first (last : X.values.length-1 = x) (lo : y < i) (hi : i < x) (F : Freeze) (r : Nat) :
    frozenParent X F y r (loc x y i) =
    if (r,i) ∈ F then P X.values r i else (P X.values r i).map (trans y (x-y) 1) := by
  simpa only [Nat.zero_mul,Nat.add_zero] using phase last lo hi F 0 r

theorem head (last : X.values.length-1 = x) (lt : y < x) (F : Freeze) (k r : Nat)
    (no : (r,x) ∉ F) : frozenParent X F y r (x+k*(x-y)) =
    (P X.values r x).map (trans y (x-y) k) := by
  have a := frozenParent_at X F r y k 0 (x-y) (by rw [last]) (by omega)
  simp only [last,↓reduceIte,no,Nat.add_zero] at a; exact a

theorem dlast (s : Site X x y d) (b : Nat) : (D s b).values.length-1 = loc x y x := by rw [dlen,Nat.add_sub_cancel]

theorem dmapped (s : Site X x y d) (p : P X.values 0 x = some b) (lo : y < i) (hi : i ≤ x) (hr : r < 2) :
    P (D s b).values r (loc x y i) = if (r,i) ∈ M X x y d then P X.values r i else
      (P X.values r i).map (trans y (x-y) 1) := by
  rcases show r=0 ∨ r=1 by omega with rfl|rfl
  · obtain ⟨j,h,l⟩ := s.parent lo hi
    rw [dparent s p lo hi h,h]; simp [trans,loc,not_lt.mpr l]
  rw [(drow s p lo hi).1]
  by_cases m : (1,i) ∈ M X x y d
  · simp [m,(memM.mp m).2.2.2.1,move]
  cases P X.values 1 i <;> simp [m,move,trans,loc]

theorem trans_comp (lt : y < x) (k : Nat) :
    trans x (x-y) k ∘ trans y (x-y) 1 = trans y (x-y) (k+1) := by
  funext j
  simp only [Function.comp_apply,trans,Nat.succ_mul]
  split_ifs <;> omega

theorem parents (s : Site X x y d) (p : P X.values 0 x = some b) (hr : r < 2) (j : Nat) :
    frozenParent X (M X x y d) y r j = frozenParent (D s b) ∅ x r j := by
  have lt := s.lt
  have last := dlast s b
  have width : loc x y x - x = x-y := by unfold loc; omega
  by_cases old : j ≤ x
  · rw [StrictPath.first_parent s.site _ _ (by rw [← s.last]; exact old),
      StrictPath.first_parent (dsite s p) _ _ (by rw [last]; unfold loc; omega)]
    rcases old.eq_or_lt with rfl|l
    · rcases show r=0 ∨ r=1 by omega with rfl|rfl
      · exact p.trans (droot s p).1.symm
      · exact s.one.trans (droot_one s p).symm
    exact (dpre s b l r).2.symm
  by_cases pre : j < loc x y x
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show x-y ≤ j by omega)
    unfold loc at pre
    rw [StrictPath.first_parent (dsite s p) _ _ (by rw [last]; exact pre.le)]
    exact (first s.last.symm (by omega : y < i) (by omega) _ _).trans (dmapped s p (by omega) (by omega) hr).symm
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
      dmapped s p lt le_rfl hr,if_neg no,Option.map_map,width,trans_comp lt]
  let i := y+t
  have yi : y < i := by unfold i; omega
  have ix : i < x := by unfold i; omega
  have l : x < loc x y i := by unfold loc; omega
  have u : loc x y i < loc x y x := by unfold loc; omega
  have eq : j = loc x y i+(k+1)*(x-y) := by rw [Nat.succ_mul]; unfold loc i; unfold loc at ej; omega
  have eq' : j = loc (loc x y x) x (loc x y i)+k*(loc x y x-x) := by
    rw [width]; rw [Nat.succ_mul] at eq; unfold loc at eq ⊢; omega
  rw [eq,phase s.last.symm yi ix,← eq,eq',phase last l u,if_neg (Finset.notMem_empty _),
    dmapped s p yi ix.le hr,width]
  by_cases m : (r,i) ∈ M X x y d
  · obtain ⟨rfl,_,_,a,_⟩ := memM.mp m
    simp only [if_pos m,a,Option.map_some,trans,if_pos lt]
  simp only [if_neg m,Option.map_map,trans_comp lt]

theorem copied_val (s : Site X x y d) (lo : y ≤ i) (hi : i < x) (k m : Nat) (km : k ≤ m) :
    (copyMountainRow (mountainLayer X.values 2).values y x m)[i+k*(x-y)]?.getD 0 = V X.values 2 i := by
  have a := copyMountainRow_getD_copy
    (show x ≤ (mountainLayer X.values 2).values.length by rw [mountainLayer,layerAfter_length,s.len]; omega)
    s.lt km (localColumn:=i-y) (by omega)
  rw [Nat.add_sub_of_le lo,show y+k*(x-y)+(i-y) = i+k*(x-y) by omega] at a
  exact a

theorem top (s : Site X x y d) (p : P X.values 0 x = some b) :
    copyMountainRow (mountainLayer X.values 2).values y x 3 =
    copyMountainRow (mountainLayer (D s b).values 2).values x (loc x y x) 2 := by
  have lt := s.lt
  have a : x ≤ (mountainLayer X.values 2).values.length := by rw [mountainLayer,layerAfter_length,s.len]; omega
  have z : loc x y x ≤ (mountainLayer (D s b).values 2).values.length := by
    rw [mountainLayer,layerAfter_length,dlen]; omega
  have l : x < loc x y x := by unfold loc; omega
  have w : loc x y x - x = x-y := by unfold loc; omega
  rw [← show 2+1=3 from rfl,copyMountainRow_succ,copyMountainRow_succ (mountainLayer (D s b).values 2).values]
  have blk : ((mountainLayer X.values 2).values.drop y).take (x-y) =
      ((mountainLayer (D s b).values 2).values.drop x).take (loc x y x-x) := by
    apply List.ext_getElem (by rw [List.length_take,List.length_take,List.length_drop,List.length_drop]; omega)
    intro j hj hj'
    have h : j < x-y := hj.trans_le (List.length_take_le ..)
    have v := dtop s p (Nat.le_add_right y j) (by omega)
    rw [show loc x y (y+j) = x+j by unfold loc; omega] at v
    rw [List.getElem_take,List.getElem_drop,List.getElem_take,List.getElem_drop]
    unfold V at v
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at v
    exact v.symm
  rw [copyMountainRow_succ,copyMountainRow_succ (mountainLayer (D s b).values 2).values,blk]
  apply congrArg (· ++ _); apply congrArg (· ++ _)
  have len : (copyMountainRow (mountainLayer X.values 2).values y x 1).length = loc x y x := by
    rw [copyMountainRow_length a lt.le,Nat.one_mul]
  apply seq_ext (by rw [len,copyMountainRow_length z l.le,Nat.zero_mul,Nat.add_zero])
  intro j hj
  rw [len] at hj
  rw [copyMountainRow_getD_prefix z hj]
  rcases lt_or_ge j x with old|new
  · rw [copyMountainRow_getD_prefix a old]; exact (dpre s b old 2).1.symm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : x-y ≤ j)
  unfold loc at hj
  have h := copied_val s (by omega : y ≤ i) (by omega) 1 1 le_rfl
  rw [Nat.one_mul] at h
  exact h.trans (dtop s p (by omega) (by omega)).symm

theorem rows (s : Site X x y d) (p : P X.values 0 x = some b) (r : Nat) :
    frozenRow X (M X x y d) 2 y 3 r = frozenRow (D s b) ∅ 2 x 2 r := by
  unfold frozenRow
  rw [← s.last,dlast,top s p]
  apply sumRow_foldr_congr_parent
  intro i hi j _
  exact parents s p (List.mem_range.mp (List.mem_of_mem_drop hi)) j

theorem source_eq (s : Site X x y d) (p : P X.values 0 x = some b) :
    source X (M X x y d) y = D s b := by
  have ds := dsite s p
  have a := List.prefix_iff_eq_take.mp (frozen_prefix (D s b) ∅ (by decide : 0 ≤ 2))
  rw [frozen_empty _ 0,expandY_zero] at a
  change (D s b).values.take _ = (frozen (D s b) ∅ 2).values.take ((D s b).values.take _).length at a
  rw [List.length_take,Nat.min_eq_left (by omega),dlast] at a
  have last := StrictPath.first_value ds (m:=1) (F:=∅) (.inl rfl) (Nat.zero_le _) _ le_rfl
  rw [if_pos rfl,dlast,StrictPath.W,← frozen_at_site ds] at last
  apply Expr.ext
  rw [source_values s.site,← s.last,frozen_at_site s.site,rows s p,← frozen_at_site ds]
  change (frozen (D s b) ∅ 2).values.take (loc x y x) ++ [_] = _
  rw [← a,last]
  have e := StrictPath.take_step (D s b).values (loc x y x) (by rw [dlen]; omega)
  rw [← dlen,List.take_length] at e
  exact e.symm

theorem verified (s : Site X x y d) (p : P X.values 0 x = some b) : VerifySource X (M X x y d) 2 y := by
  unfold VerifySource
  rw [source_eq s p,← s.last]
  exact ⟨dsite s p,by rw [dlast]; unfold loc; omega,fun r _ => rows s p r,fun _ hr j _ => parents s p hr j⟩

end ZeroY.IBMS.LocalFreeze
