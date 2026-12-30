import R5IBSevenLayersGrove

/-! 末高叶发动时，把旧配对复制到 9 之下。 -/
namespace ZeroY.IBMS.Seven.Layers
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {p s X Y T U A B E H D C F G : Expr} {a b d j lo : Nat} {l r u v : Sequence}

theorem unpack (h : Put X (add 6 ([3] ++ l ++ row 7 11 j ++ [11])) D) :
    ∃ V W Z F, Put X [9] V ∧ Put V (add 6 l) W ∧ Put W [13] Z ∧
      Put Z (List.replicate j 17) F ∧ Put F [17] D := by
  have e : Put X ([9] ++ add 6 l ++ [13] ++ List.replicate j 17 ++ [17]) D := by
    simpa [add,row] using h
  obtain ⟨F,f,g⟩ := split_put e
  obtain ⟨Z,z,k⟩ := split_put f
  obtain ⟨W,w,t⟩ := split_put z
  obtain ⟨V,p,q⟩ := split_put w
  exact ⟨V,W,Z,F,p,q,t,k,g⟩

theorem paired (a : Put H [3] A) (b : Put s [3] B) (g : Grove Match 3 7 A B T U)
    (t : Put A l T) (u : Put B r U) (x : Put T (row 7 11 j) X) (y : Put U (row 7 11 j) Y)
    (d : Put X (add 6 ([3] ++ l ++ row 7 11 j ++ [11])) D)
    (c : Put Y (add 6 ([3] ++ r ++ row 7 11 j ++ [11])) C) :
    ∃ F G, Front Match 17 1 H s F G ∧ Put F [17] D ∧ Put G [17] C ∧ Wide 17 F := by
  obtain ⟨V,W,Z,F,xv,vw,wz,zf,fd⟩ := unpack d
  obtain ⟨V',W',Z',G,yv,vw',wz',zg,gc⟩ := unpack c
  obtain ⟨L,tl,lx⟩ := split_put x
  obtain ⟨R,ur,ry⟩ := split_put y
  have kids := translate g t u vw vw' ((Put_pre y).trans (Put_pre yv)) (by decide)
  have f : Front Match 17 9 V V' F G := .branch (by decide) (by decide) kids wz wz'
    (.tip (by decide) (by decide) (copies zf zg (by decide) (by decide)))
  have leaf : Front Match 17 7 L R F G := .branch le_rfl (by decide)
    (lower (copies lx ry (by decide : 7+2 ≤ 11) (by decide)) (by decide)) xv yv f
  refine ⟨F,G,.branch le_rfl (by simp) .nil a b (.branch (by decide) (by decide) g tl ur leaf),fd,gc,?_⟩
  exact ⟨13,back_eq (u:=W.values) (v:=List.replicate j 17)
    (by simp [show F.values = _ from zf,show Z.values = _ from wz]) (by decide)
    (by simp [List.mem_replicate]),by decide⟩

theorem ceiling (bs : Base s) (b : Put s [3] B) (u : Put B r U) (hi : ∀ i ∈ r, 7 ≤ i)
    (y : Put U (row 7 11 j) Y) (step : Put Y [11] G) :
    ∃ C, Put Y (add 6 ([3] ++ r ++ row 7 11 j ++ [11])) C ∧ Normalization.rank C ≤ Normalization.rank G := by
  obtain ⟨V,d,w⟩ := split_put y
  have by' := bs.1.trans_le (((Put_pre b).trans (Put_pre u)).trans (Put_pre y)).length_le
  obtain ⟨C,e⟩ := emit Y by' (add 6 ([3] ++ r ++ row 7 11 j ++ [11]))
    (by intro i h;obtain ⟨_,_,rfl⟩ := List.mem_map.mp h;omega)
  refine ⟨C,e,bridge_bound bs (put_join b u) hi d w (by simp [List.mem_replicate]) step ?_⟩
  simpa [row] using e

end ZeroY.IBMS.Seven.Layers
