import R5IBSevenLayersFront

/-! 一次非根高叶的正参数展开。在去掉末列的原配对后接低入口。 -/
namespace ZeroY.IBMS.Seven.Layers
open Tree Gap Lift Forest Price RankBridge More Relation Generic
set_option autoImplicit false
variable {p s X Y T U A B E H D C F G V Z : Expr} {j : Nat} {l r u v : Sequence}

theorem charge (b : Header p l) (x : Put p (row 4 7 j) X) (xz : Put X [7] Z)
    (bs : Base s) (bh : Base H) (ha : Put H [3] A) (sb : Put s [3] B)
    (g : Grove Match 3 7 A B T U) (t : Put A l T)
    (e : Put T (row 7 11 j) E) (y : Put U (row 7 11 j) Y) (yy : Put Y [11] V) :
    ∃ C, 0 < C.values.length ∧ Normalization.rank C ≤ Normalization.rank V ∧
      ∀ m, ∃ v E', Low v ∧ Put X (add 4 v) (I Z (m+1)) ∧
        Put E (add 7 v) E' ∧ Pair Match H s E' (expandY C m) := by
  obtain ⟨D,dx,eq⟩ := origin b x xz
  obtain ⟨_,r,_,u,_,hi⟩ := paired_parts g
  obtain ⟨C,cy,le⟩ := ceiling bs sb u (fun _ h => (hi _ h).1) y yy
  have hpos := bh.1.trans_le (((Put_pre ha).trans (Put_pre t)).trans (Put_pre e)).length_le
  obtain ⟨F,ef⟩ := emit E hpos (add 6 ([3] ++ l ++ row 7 11 j ++ [11]))
    (by intro i h;obtain ⟨_,_,rfl⟩ := List.mem_map.mp h;omega)
  obtain ⟨Q,R,front,qf,rc,wide⟩ := paired ha sb g t u e y ef cy
  obtain ⟨_,gap⟩ := front_tied bh bs front qf rc wide
  have hi' : ∀ i ∈ l ++ row 7 11 j, 7 ≤ i := by
    intro i h;rcases List.mem_append.mp h with a|a
    · exact b.floor i a
    simp [row,List.mem_replicate] at a;omega
  obtain ⟨v,low,m4,m7⟩ := derived _ hi'
  have lp := left_peg b.high x
  have rp := right_peg bh (put_join ha t) b.floor e
  have f : Sprig X D 4 p.values.length (v ++ [10]) :=
    ⟨lp,by rw [m4,←List.append_assoc [3]];exact dx,low,lp.place.1⟩
  have h : Sprig E F 7 T.values.length (v ++ [10]) :=
    ⟨rp,by rw [m7,←List.append_assoc [3]];exact ef,low,rp.place.1⟩
  obtain ⟨_,_,_,site⟩ := h.inner gap
  refine ⟨C,by simp [show C.values = _ from rc],le,?_⟩
  intro m
  rw [eq]
  cases m with
  | zero =>
    have pair := (front.cases_leaf empty_pair bh bs qf rc).1
    rw [←zero_put qf,←zero_put rc] at pair
    exact ⟨_,_,f.drop.low,f.drop.put,h.drop.put,pair⟩
  | succ m =>
    obtain ⟨_,a,c,_⟩ := f.copy h (h.site f site) m
    exact ⟨_,_,a.low,a.put,c.put,wide_pair bh bs front qf rc wide empty_pair m⟩

end ZeroY.IBMS.Seven.Layers
