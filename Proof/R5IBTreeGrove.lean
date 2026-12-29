import R5IBTreeFrame

/-! 已封闭的左右兄弟森林整体搬入任意复制块。 -/
namespace ZeroY.IBMS.Tree
open Gap Lift RankBridge
set_option autoImplicit false
variable {p s X Y T U u v w z q t A B : Expr} {a b c d h i j k l : Nat} {R : Expr → Expr → Prop}

theorem view_label (hs : expansionSite X.values = some (h,c)) (pos : 0 < h)
    (bound : b+1 ≤ k+1) (lo : c ≤ i)
    (ha : At w a i) (el : Put w (shift a q) A) (pa : A.values <+: X.values)
    (ia : A.values.length ≤ lastCol X) :
    Put (view X c k (b+1) w) (shift (node X c k (b+1) i) q) (view X c k (b+1) A) := by
  have eq := put_len el
  have e := (label_of_put ha el pa).put_copy hs (F:=∅) (k:=k) (.inl rfl) lo (eq ▸ ia) pos bound
  simp only [frozen_empty] at e
  unfold view node
  rw [eq]; exact e

theorem mark_at {l' : Sequence} (left : Put T [a] u) (hw : w.values = u.values ++ l')
    (hl : ∀ d ∈ l', 0 ≤ d ∧ a+2 ≤ d) : At w a T.values.length := by
  unfold Put at left
  refine ⟨by simp [hw,left],?_,?_⟩
  · rw [hw,left,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  intro j hj hj'
  rw [hw,List.getElem?_append_right (by simp [left]; omega)]
  rw [hw,List.length_append] at hj'
  have := congrArg List.length left
  rw [List.length_append,List.length_singleton] at this
  rw [List.getElem?_eq_getElem (by omega),Option.getD_some]
  exact lt_of_lt_of_le (by omega) (hl _ (List.getElem_mem _)).2

theorem Setup.grove (st : Setup X Y h c d) (op : Opened X Y p s a i j)
    (il : c ≤ i) (jl : d ≤ j) (bound : b+1 ≤ k+1) (g : Grove R a l p s A B)
    (pa : A.values <+: X.values) (pb : B.values <+: Y.values)
    (ia : A.values.length ≤ lastCol X) (ib : B.values.length ≤ lastCol Y) :
    Grove R (node X c k (b+1) i) 0 (view X c k (b+1) p) (view Y d k (b+1) s)
       (view X c k (b+1) A) (view Y d k (b+1) B) := by
  induction g generalizing i j with
  | nil => exact .nil
  | @snoc a l e p s T U u v w z q t A B gap _ root prev L H kids tags el er reach ih₁ ih₂ =>
    obtain ⟨l,r,hw,hz,hl,hr⟩ := Price.paired_parts kids
    have pw := pre_trans el pa
    have pz := pre_trans er pb
    have pu : u.values <+: X.values := (show u.values <+: w.values from ⟨l,hw.symm⟩).trans pw
    have pv : v.values <+: Y.values := (show v.values <+: z.values from ⟨r,hz.symm⟩).trans pz
    have lt := op.left.place.1
    have lu := op.right.place.1
    obtain ⟨_,_,eT,eU,_⟩ := parts prev
    have ct : c ≤ T.values.length := by rw [eT,List.length_append]; omega
    have du : d ≤ U.values.length := by rw [eU,List.length_append]; omega
    have len := put_len el
    have len' := put_len er
    have mw := mark_at L hw hl
    have mz := mark_at H hz hr
    have ix := mw.1
    have jy := mz.1
    obtain ⟨big,root',before,one,two⟩ := st.view_child op gap root prev L H pu pv (by omega) (by omega)
      il jl bound (ih₁ op il jl (pre_trans L pu) (pre_trans H pv) (by omega) (by omega))
    have child := opened_child op gap root prev L H pu pv
    have after := ih₂ child ct du pw pz (by omega) (by omega)
    have same : node X c k (b+1) T.values.length = node Y d k (b+1) U.values.length :=
      (st.sync st.pos k).value (.new child.link ct du (by omega) (by omega) (by omega) bound)
    have eR := view_label st.ly st.pos bound du mz er pb ib
    rw [← same] at eR
    refine .snoc big (Nat.zero_le _) root' before one two after tags
      (view_label st.lx st.pos bound ct mw el pa ia) eR ?_
    exact reach.trans (ordinary.path_prefix (view_prev st.ly bound ib (by omega) (by omega) pb ib))

end ZeroY.IBMS.Tree
