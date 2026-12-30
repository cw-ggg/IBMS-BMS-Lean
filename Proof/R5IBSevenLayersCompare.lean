import R5IBSevenLayersLow

/-! 多根、每根任意个同父高叶、其后低入口任意延伸。 -/
namespace ZeroY.IBMS.Seven.Layers
open Tree Gap Lift Forest Price RankBridge More Relation Generic
set_option autoImplicit false
variable {p s H A B E X Y T U Z : Expr} {j : Nat} {l r h v : Sequence}

theorem high_end (b : Header p h) (bs : Base s) (c : Rows l r)
    (x : Put p (l ++ row 4 7 j) X) (bh : Base H) (a : Put H ([3] ++ h) Z)
    (e : Put Z (r ++ row 7 11 j) E) (g : Pair Match H s E Y) (ih : Before h p s Y)
    (gx : IGenerated X) : rank X ≤ Normalization.rank Y := by
  have w := c.snoc j (show Low [] by simp [Low])
  simp only [add,List.map_nil,List.append_nil] at w
  obtain ⟨A,B,ha,sb,grove⟩ := w.opened b a e g
  obtain ⟨t,pt,tx⟩ := split_put x
  obtain ⟨u,zu,ue⟩ := split_put e
  have au : Put A (h ++ r) u := by
    simp [Put,show A.values = _ from ha,show u.values = _ from zu,show Z.values = _ from a]
  obtain ⟨v,prev,vy⟩ := cut grove au ue
  have ht := c.header b pt
  cases j with
  | zero =>
    have left : Put t ([] ++ [4]) X := tx
    have right : Put H (Generic.moved (h ++ r) ([] ++ [4])) E := by
      simp [Put,Generic.moved,add,show E.values = _ from ue,show u.values = _ from au,
        show A.values = _ from ha,row]
    obtain ⟨q,z,qx,zy,gen,_,lt,pay⟩ := Generic.pay_bare ht.floor ht bs .nil left right bh g gx
    obtain rfl : q = t := (zero_put qx).symm.trans (zero_put (show Put t [4] X from tx))
    obtain rfl : z = v := (zero_put zy).symm.trans (zero_put (show Put v [7] Y from vy))
    exact pay (ih lt ⟨_,_,H,Z,u,c,pt,bh,a,zu,whole ha sb prev⟩ gen)
  | succ j =>
    rw [row_more] at tx ue vy
    obtain ⟨Q,tq,qx⟩ := split_put tx
    obtain ⟨F,uf,fe⟩ := split_put ue
    obtain ⟨G,vg,gy⟩ := split_put vy
    obtain ⟨C,pos,le,hits⟩ := charge ht tq qx bs bh ha sb prev au uf vg gy
    apply le_trans _ le
    apply by_positive
    intro m
    obtain ⟨w,D,lo,qw,fd,pa⟩ := hits m
    have lt := Normalization.rank_lt_step (expandY_step pos m)
    exact lt_of_le_of_lt (ih (lt_of_lt_of_le lt le)
      ⟨_,_,H,Z,D,c.snoc j lo,put_join (put_join pt tq) qw,bh,a,put_join (put_join zu uf) fd,pa⟩
      (.expand gx _)) lt

theorem compare (b : Header p h) (bs : Base s)
    (base : rank p ≤ Normalization.rank s) (g : Raised h p s X Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  induction Y using (InvImage.wf Normalization.rank Ordinal.lt_wf).induction generalizing X with
  | h Y ih =>
    have before : Before h p s Y := fun {_ v} lt g' gen => ih v lt g' gen
    obtain ⟨_,_,H,Z,E,c,x,bh,a,e,pair⟩ := g
    cases c with
    | nil =>
      have eq : X = p := Expr.ext (by simpa [Put] using x)
      obtain ⟨_,_,_,ey,_⟩ := parts pair
      rw [eq];exact base.trans (ordinary.rank_le_of_prefix ⟨_,ey.symm⟩)
    | @snoc l r v j c lo =>
      rcases List.eq_nil_or_concat v with rfl|⟨u,d,eq⟩
      · simp only [add,List.map_nil,List.append_nil] at x e
        exact high_end b bs c x bh a e pair before gx
      rw [List.concat_eq_append] at eq
      subst v
      exact low_end b bs c lo x a e pair before gx

end ZeroY.IBMS.Seven.Layers
