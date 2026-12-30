import R5IBSevenDeepChain

/-! 两边各取单条高链，每个长度使用同一个普通上界。 -/
namespace ZeroY.IBMS.Seven.Deep
open Tree Gap Lift Forest Price RankBridge More Relation Generic StrictPath
set_option autoImplicit false
variable {p s X Y T U : Expr} {a b i j d k : Nat}

theorem chains (a b i : Nat) : Wood a b (climb a 3 i) (climb b 4 i) := by
  induction i generalizing a b with
  | zero => exact .nil
  | succ i ih =>
    rw [climb_first,climb_first]
    simpa [branch,add] using Wood.snoc .nil (ih (a+3) (b+4)) (show Low [] by simp [Low])

theorem link (hi : 1 < b) (prev : Grove Match b (b+4) T U s s) (e : Put s (climb b 4 i) Y) :
    Grove Match b (b+4) T U Y Y := by
  induction i generalizing b T U Y s with
  | zero =>
    obtain rfl : Y = s := Expr.ext (by simpa [Put,climb] using e)
    exact prev
  | succ i ih =>
    rw [climb_first] at e
    obtain ⟨z,sz,zy⟩ := split_put e
    exact .snoc (by omega : b+2 ≤ b+4) le_rfl (by omega) prev sz sz
      (lower (ih (by omega) .nil zy) (by omega)) empty_pair
      (by simp [Put,shift,Expr.empty]) (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)

theorem single (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (bs : Base s)
    (base : rank p ≤ Normalization.rank s) (x : Put p (climb 1 3 i) X) (gx : IGenerated X)
    (y : Put s (head k ++ climb 3 4 i) Y) : rank X ≤ Normalization.rank Y := by
  obtain ⟨T,t,ty⟩ := split_put y
  obtain ⟨U,V,su,sv,g⟩ := canopy (by omega) t t
  exact compare (start hk hp) bs base ⟨_,_,s,T,Y,chains 1 3 i,x,bs,t,ty,whole su sv (link (by decide) g ty)⟩ gx

theorem room (hk : 5 ≤ k) (bs : Base s) (h : Put s (bank k) X) (i : Nat) :
    ∃ Y, Put s (head k ++ climb 3 4 (i+1)) Y ∧ Normalization.rank Y ≤ Normalization.rank X := by
  obtain ⟨W,e,down⟩ := Layers.twelve hk bs h
  have e' : Put s ((head k ++ [8]) ++ [7] ++ [12]) W := by simpa [Put] using e
  obtain ⟨A,sa,aw⟩ := split_put e'
  obtain ⟨T,st,ta⟩ := split_put sa
  have slope := rootRight bs (l:=[k+3,k+5,k+3,8]) (by simpa [head] using st) (by simp;omega) ta
  have col := (slope.rise (Put_pre aw)).2
  have many := (grow (a:=3) (d:=4) ta aw col i).1
  obtain ⟨Y,y⟩ := emit s bs.1 (head k ++ climb 3 4 (i+1)) (by simp [head,climb])
  let u := s.values ++ head k
  have ly : Y.values = u ++ (7::climb 7 4 i) := by
    rw [show Y.values = _ from y,climb_first];simp [u]
  have ry : (expandY W i).values = u ++ (8::7::climb 7 4 i) := by
    rw [show (expandY W i).values = _ from many,climb_first];simp [u,show T.values = _ from st]
  have path : Path expandY (expandY W i) X := (path_expand expandY W i).trans down
  exact ⟨Y,y,(Branch.ranks (insert_before ly ry (by decide))).2.trans (path_le path)⟩

theorem uniform (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, TransGen YStep z p ∧ ∀ i X, Put p (climb 1 3 (i+1)) X → IGenerated X → rank X ≤ Normalization.rank z := by
  obtain ⟨s,z,bs,cmp,sz,path⟩ := witness (by omega) hp
  obtain ⟨B,b,d⟩ := banks hk sz 1
  have h : Put s (bank k) B := by simpa [Put,Next.repeatSeq] using b
  refine ⟨z,path,?_⟩
  intro i X x gx
  obtain ⟨Y,y,le⟩ := room hk bs h i
  exact ((single hk hp bs cmp x gx y).trans le).trans (path_le d)

theorem children (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (e : Put p [4,8] X) (i : Nat) :
    Put p (climb 1 3 (i+1)) (I X i) := by
  obtain ⟨A,pa,ax⟩ := split_put (l:=[4]) (u:=[8]) e
  have v := ((rootLeft (start hk hp).high pa).rise (Put_pre ax)).2
  obtain ⟨t,eq⟩ := grow (a:=1) (d:=3) pa ax v i
  rw [eq];exact t

end ZeroY.IBMS.Seven.Deep
