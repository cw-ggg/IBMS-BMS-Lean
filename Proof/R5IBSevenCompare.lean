import R5IBSevenPair

/-! 右普通秩归纳。辅助底串可选为左侧的当前整串，保证路径证书可以搬运。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {p s H E X Y T U : Expr} {k d : Nat} {l r : Sequence}

theorem visible (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (bs : Base s)
    (c : Chunks l) (lo : Low (r ++ [d]))
    (x : Put p (l ++ [4] ++ add 4 (r ++ [d])) X)
    (e : Put X (moved k (l ++ [4] ++ add 4 (r ++ [d]))) E)
    (bh : Base X) (front : Front Match (d+7) 1 X s T U) (L : Put T [d+7] E) (R : Put U [d+7] Y)
    (ih : Before k p s Y) (gx : IGenerated X) : rank X ≤ Normalization.rank Y := by
  obtain ⟨A,pa,hx⟩ := split_put x
  obtain ⟨a,ha,ax⟩ := split_put pa
  rw [moved_snoc] at e
  obtain ⟨B,pb,he⟩ := split_put e
  have rb : Put X (moved k l ++ [7]) B := by simpa [moved,add] using pb
  obtain ⟨b,hb,by'⟩ := split_put rb
  have sb := stemSeven (l:=[k+3,k+5,k+3] ++ add 3 l) bh hb (moved_floor hk c) by'
  have f : Hang A X 4 a.values.length (r ++ [d]) :=
    ⟨stemFour (c.base hp (by omega) ha) ax,hx,lo,by simp [show A.values = _ from ax]⟩
  have g : Hang B E 7 b.values.length (r ++ [d]) := ⟨sb,he,lo,by simp [show B.values = _ from by']⟩
  have seat : Seats k p X A B := ⟨l,c,pa,rb⟩
  exact seat.leaf bh bs f g (ordinary.path_prefix (Put_pre rb)) front L R ih gx

theorem compare_last (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (bs : Base s)
    (c : Chunks l) (lo : Low (r ++ [d]))
    (x : Put p (l ++ [4] ++ add 4 (r ++ [d])) X)
    (e : Put H (moved k (l ++ [4] ++ add 4 (r ++ [d]))) E)
    (g : Pair Match H s E Y) (ih : Before k p s Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  have hx := (c.snoc lo).base hp (by omega) x
  have bh : Base X := ⟨hx.1,fun j a b => (by decide : 3 ≤ 4).trans (hx.2 j a b)⟩
  obtain ⟨D,ed⟩ := emit X bh.1 _ (moved_pos k (l ++ [4] ++ add 4 (r ++ [d])))
  obtain ⟨A,B,a,b,grove⟩ := Raised.opened hk (c.snoc lo) ed (rebase g e ed)
  rcases endings grove (.inr le_rfl) with ⟨eq,_⟩ | ⟨tag,pay⟩ | ⟨j,T,U,fr,L,R⟩
  · have ne := congrArg (fun t : Expr => t.values.length) eq
    simp [show D.values = _ from ed,show A.values = _ from a,moved,head] at ne
  · apply by_children
    intro m
    obtain ⟨Z,paid,lt⟩ := pay m
    have eq : l ++ add 4 (0::(r ++ [d])) = l ++ [4] ++ add 4 (r ++ [d]) := by simp [add]
    obtain ⟨v,c',x',e'⟩ := tagged_children c lo tag (eq.symm ▸ x) (eq.symm ▸ ed) m
    exact lt_of_le_of_lt (ih lt ⟨v,X,_,c',x',bh,e',whole a b paid⟩ (.expand gx _)) lt
  have eq : j = d+7 := by
    have h := congrArg List.reverse ((Eq.symm L).trans ed)
    simp [moved,add,Nat.add_assoc] at h
    exact h.1
  subst j
  exact visible hk hp bs c lo x ed bh (.branch le_rfl (by simp) .nil a b fr) L R ih gx

theorem compare (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (bs : Base s)
    (base : rank p ≤ Normalization.rank s) (g : Raised k p s X Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  induction Y using (InvImage.wf Normalization.rank Ordinal.lt_wf).induction generalizing X with
  | h Y ih =>
    have before : Before k p s Y := fun {_ v} lt g' gen => ih v lt g' gen
    obtain ⟨_,H,E,c,x,bh,e,pair⟩ := g
    cases c with
    | nil =>
      have eq : X = p := Expr.ext (by simpa [Put] using x)
      obtain ⟨_,_,_,ey,_⟩ := parts pair
      rw [eq];exact base.trans (ordinary.rank_le_of_prefix ⟨_,ey.symm⟩)
    | @snoc l r c lo =>
      rcases List.eq_nil_or_concat r with rfl|⟨v,d,eq⟩
      · simp only [add,List.map_nil,List.append_nil] at x e
        obtain ⟨_,_,_,_,gt,raised,lt,pay⟩ := pay_bare hk hp bs c x e bh pair gx
        exact pay (before lt raised gt)
      rw [List.concat_eq_append] at eq
      subst r
      exact compare_last hk hp bs c lo x e pair before gx

end ZeroY.IBMS.Seven
