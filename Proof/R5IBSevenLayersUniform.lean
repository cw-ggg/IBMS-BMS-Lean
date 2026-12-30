import R5IBSevenLayersCompare

/-! 同一个真普通后裔容纳任意多个末 7。 -/
namespace ZeroY.IBMS.Seven.Layers
open Tree Gap Lift Forest Price RankBridge More Relation Generic StrictPath
set_option autoImplicit false
variable {p s X Y Z : Expr} {k i j : Nat}

theorem twelve (hk : 5 ≤ k) (bs : Base s) (h : Put s (bank k) X) :
    Below expandY X (s.values ++ head k ++ [8] ++ [7] ++ [12]) := by
  have f : Below expandY X (s.values ++ head k ++ [9]) := ⟨X,by simpa [Put,bank] using h,.refl⟩
  obtain ⟨x,e,p⟩ := f.pair ordinary ordinary_two (by decide : 0 < 8) (by decide : 8 ≤ 8) (by decide)
  have y : Put s ([3] ++ [k+3,k+5,k+3,8] ++ [8]) x := by simpa [Put,head] using e
  obtain ⟨u,eu,du⟩ := increase (a:=0) (p:=Expr.empty) (stem_base bs) (by simp) (by simp;omega) y
  exact ⟨u,by simpa [head] using eu,du.trans p⟩

theorem room (hk : 5 ≤ k) (bs : Base s) (h : Put s (bank k) X) (i : Nat) :
    ∃ Y, Put s (head k ++ row 7 11 i) Y ∧ Normalization.rank Y ≤ Normalization.rank X := by
  let u := s.values ++ head k
  have g : Below expandY X (u ++ [8] ++ [7] ++ [] ++ [11+1]) := by
    simpa [u] using twelve hk bs h
  have t : Below expandY X (u ++ [8] ++ [7] ++ [11] ++ [] ++ [11+1]) := by
    simpa using rise ordinary ordinary_two g (by decide) (by simp)
  have many : Below expandY X (u ++ [8] ++ [7] ++ List.replicate (i+1) 11) := by
    simpa [singles,List.replicate_succ] using again ordinary_agrees t (by simp) i
  rw [List.replicate_succ',←List.append_assoc] at many
  obtain ⟨w,ew,d⟩ := many.prefix ordinary (List.prefix_append _ [11])
  obtain ⟨Y,y⟩ := emit s bs.1 (head k ++ row 7 11 i) (by simp [head,row,List.mem_replicate])
  have ly : Y.values = u ++ (7::List.replicate i 11) := by simp [show Y.values = _ from y,u,row]
  have ry : w.values = u ++ (8::7::List.replicate i 11) := by simp [ew]
  exact ⟨Y,y,(Branch.ranks (insert_before ly ry (by decide))).2.trans (path_le d)⟩

theorem single (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (bs : Base s)
    (base : rank p ≤ Normalization.rank s) (x : Put p (row 4 7 i) X) (gx : IGenerated X)
    (y : Put s (head k ++ row 7 11 i) Y) : rank X ≤ Normalization.rank Y := by
  obtain ⟨T,t,ty⟩ := split_put y
  obtain ⟨U,V,su,sv,g⟩ := canopy (by omega) t t
  obtain ⟨B,tb,by'⟩ := split_put ty
  have gr : Grove Match 3 7 U V Y Y := .snoc (by decide : 3+2 ≤ 7) le_rfl (by decide) g tb tb
    (lower (copies by' by' (by decide : 7+2 ≤ 11) (by decide)) (by decide)) empty_pair
    (by simp [Put,shift,Expr.empty]) (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)
  apply compare (start hk hp) bs base _ gx
  have c := Rows.nil.snoc i (show Low [] by simp [Low])
  simp only [List.nil_append,add,List.map_nil,List.append_nil] at c
  exact ⟨_,_,s,T,Y,c,x,bs,t,ty,whole su sv gr⟩

theorem uniform (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, TransGen YStep z p ∧ ∀ i X, Put p (row 4 7 i) X → IGenerated X → rank X ≤ Normalization.rank z := by
  obtain ⟨s,z,bs,cmp,sz,path⟩ := witness (by omega) hp
  obtain ⟨B,b,d⟩ := banks hk sz 1
  have h : Put s (bank k) B := by simpa [Put,Next.repeatSeq] using b
  refine ⟨z,path,?_⟩
  intro i X x gx
  obtain ⟨Y,y,le⟩ := room hk bs h i
  exact ((single hk hp bs cmp x gx y).trans le).trans (path_le d)

end ZeroY.IBMS.Seven.Layers
