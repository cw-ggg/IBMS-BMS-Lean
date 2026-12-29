import R5IBAscentCopy
import R5IBPath

/-! 活动行非零时，提升与原参数的普通展开交换。 -/
namespace ZeroY.IBMS.Ascent
open YesMetaZFC.BMS ZeroY.BMS Branch Gap Tree RankBridge Relation
set_option autoImplicit false
variable {A X D s : Expr} {i j h y n : Nat}

theorem last (put : Put s (L A) X) (pos : 0 < A.values.length) :
    X.values.length-1 = s.values.length + (A.values.length-1) := by rw [lift_length put]; omega

theorem site (hs : Base s) (put : Put s (L A) X)
    (e : expansionSite A.values = some (h+1,y)) :
    expansionSite X.values = some (h+1,s.values.length+y) := by
  have lt := expansionSite_root_lt e
  have ha : A.values.length-1 < A.values.length := by omega
  have a := (site_iff_unitDifference A (h+1) y).mp e
  change P A.values (h+1) (A.values.length-1) = some y ∧
    V A.values (h+1) (A.values.length-1) - V A.values (h+1) y = 1 at a
  apply (site_iff_unitDifference ..).mpr
  change P X.values (h+1) (X.values.length-1) = some (s.values.length+y) ∧
    V X.values (h+1) (X.values.length-1) - V X.values (h+1) (s.values.length+y) = 1
  rw [last put (by omega), lift_parent hs put _ ha,a.1,(lift_rows hs put h ha).1,
    (lift_rows hs put h (lt.trans ha)).1,Nat.add_sub_add_right]
  exact ⟨rfl,a.2⟩

theorem commute (hs : Base s) (put : Put s (L A) X)
    (e : expansionSite A.values = some (h+1,y)) (m : Nat) :
    expandY X m = liftAt s hs (expandY A m) := by
  obtain ⟨c,cr,cp,cl⟩ := site_context e
  obtain ⟨d,dr,dp,dl⟩ := site_context (site hs put e)
  have lt := expansionSite_root_lt e
  have a : Aligned c d s.values.length := by
    refine ⟨hs.1,by rw [dl,cl,last put (by omega)],by rw [dp,cp],dr.trans cr.symm,?_,?_⟩
    · exact fun r i hi => lift_parent hs put r (by omega)
    · intro r _
      rw [dl,last put (by omega),cl,lift_parent hs put r (by omega)]
  exact a.expand hs ⟨_,Eq.symm put⟩ m

theorem align_first {j y : Nat} (p : P X.values 0 j = some y) (len : X.values.length = j+1) :
    ∃ D : Expr, Path expandY D X ∧ D.values.length = X.values.length ∧
      X.values.take j <+: D.values ∧ expansionSite D.values = some (0,y) := by
  have lt := left _ _ p
  have hj : j < X.values.length := by omega
  have hy : V X.values 0 y < V X.values 0 j := layerParent_some_value_lt p
  have own : StrictPath.Below expandY X (X.values.take j ++ [X.values[j]]) := by
    rw [List.take_append_getElem hj,← len,List.take_length]
    exact ⟨_,rfl,.refl⟩
  let v := V X.values 0 y + 1
  have hv : v ≤ X.values[j] := by rw [base _ j, List.getElem?_eq_getElem hj,Option.getD_some] at hy; exact hy
  obtain ⟨D,eq,path⟩ := own.lower ordinary StrictPath.ordinary_two (Nat.zero_lt_succ _) hv
  have width : D.values.length = j+1 := by rw [eq,List.length_append,List.length_take,Nat.min_eq_left hj.le];rfl
  have val (i : Nat) (hi : i < j) : D.values[i]?.getD 0 = V X.values 0 i := by
    rw [eq,List.getElem?_append_left (by simp;omega),List.getElem?_take_of_lt hi];rfl
  have bottom : D.values[j]?.getD 0 = v := by
    rw [eq,List.getElem?_append_right (by simp),List.length_take,Nat.min_eq_left hj.le,Nat.sub_self];rfl
  refine ⟨D,path,width.trans len.symm,⟨_,eq.symm⟩,(site_iff_unitDifference ..).mpr ?_⟩
  change P D.values 0 (D.values.length-1) = some y ∧
    D.values[D.values.length-1]?.getD 0 - D.values[y]?.getD 0 = 1
  rw [width,Nat.add_sub_cancel,bottom,val y lt]
  refine ⟨initial lt (by rw [bottom,val y lt];exact Nat.lt_succ_self _) ?_,Nat.add_sub_cancel_left ..⟩
  intro q yq qj
  rw [bottom,val q qj]
  have hw : V X.values 0 j ≤ V X.values 0 q := by
    have l : Forest.Leftward linearParent := fun a => linearParent_leftward a
    rw [P,mountainParent,Forest.layerParent_eq_nearestSmaller] at p
    exact not_lt.mp (fun bad => not_le.mpr yq (((Forest.nearestSmaller_some_iff l).mp p).2.2 _
      (linearParent_ancestor_of_lt qj) bad))
  exact Nat.le_trans hy hw

theorem bottom (hs : Base s) (put : Put s (L A) X)
    (e : expansionSite A.values = some (0,y)) (m : Nat) :
    TransGen YStep (liftAt s hs (expandY A m)) X := by
  have lt := expansionSite_root_lt e
  have anc : P X.values 0 (X.values.length-1) = some (s.values.length+y) := by
    rw [last put (by omega),lift_parent hs put _ (by omega),show P A.values 0 _ = _ from expansionSite_parent e]
    rfl
  have lx := lift_length put
  obtain ⟨D,path,len,pre,g⟩ := align_first anc (by omega)
  obtain ⟨c,cr,cp,cl⟩ := site_context e
  obtain ⟨d,dr,dp,dl⟩ := site_context g
  have ls : s.values.length ≤ X.values.length-1 := by omega
  have a : Aligned c d s.values.length := by
    refine ⟨hs.1,by rw [dl,len,cl,last put (by omega)],by rw [dp,cp],dr.trans cr.symm,?_,by omega⟩
    intro r i hi
    have b : s.values.length+i < (X.take (X.values.length-1)).values.length := by
      change _ < (X.values.take _).length
      rw [List.length_take];omega
    have p := (pref_row (p:=X.take _) (x:=D) pre r b).2
    have q := (pref_row (p:=X.take _) (x:=X) (List.take_prefix ..) r b).2
    exact p.trans (q.symm.trans (lift_parent hs put r (by omega)))
  have pref : s.values <+: D.values := by
    apply List.IsPrefix.trans _ pre
    rw [show X.values = _ from put]
    exact List.prefix_iff_eq_take.mpr (by rw [List.take_take,Nat.min_eq_left (by rw [← show X.values = _ from put]; exact ls),List.take_left])
  rw [← a.expand hs pref m]
  have st := expandY_step (s:=D) (by omega) m
  rcases path_cases path with rfl|q
  · exact .single st
  · exact q.head st

end ZeroY.IBMS.Ascent
