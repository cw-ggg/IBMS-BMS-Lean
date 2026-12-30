import R5IBSevenDeepLow

/-! 对任意深度的高森林使用一次右普通秩归纳。 -/
namespace ZeroY.IBMS.Seven.Deep
open Tree Gap Lift Forest Price RankBridge More Relation Generic
set_option autoImplicit false
variable {p s H A B E X Y T U Z : Expr} {a b d i j : Nat} {l r u v f g h w : Sequence}

theorem root_end (c : Wood 1 3 l r) (hp : Header p h) (bs : Base s)
    (x : Put p (l ++ [4]) X) (bh : Base H) (a' : Put H ([3] ++ h) Z) (e : Put Z (r ++ [7]) E)
    (pair : Pair Match H s E Y) (ih : Before h p s Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  obtain ⟨T,pt,tx⟩ := split_put x
  obtain ⟨U,zu,ue⟩ := split_put e
  have ht := c.header hp pt
  have left : Put T ([] ++ [4]) X := tx
  have right : Put H (Generic.moved (h ++ r) ([] ++ [4])) E := by
    simp [Put,Generic.moved,add,show E.values = _ from e,show Z.values = _ from a']
  obtain ⟨q,V,qx,vy,gen,_,lt,pay⟩ := Generic.pay_bare ht.floor ht bs .nil left right bh pair gx
  have eq : q = T := (zero_put qx).symm.trans (zero_put tx)
  subst q
  have t : Wood 1 3 (l ++ [4]) (r ++ [7]) := by
    simpa [branch,add] using c.snoc .nil (show Low [] by simp [Low])
  obtain ⟨P,Q,pa,sb,grove⟩ := open_wood t hp a' e pair
  have pp : P.values <+: U.values := ⟨h ++ r,by
    simp [show P.values = _ from pa,show U.values = _ from zu,show Z.values = _ from a']⟩
  obtain ⟨W,wy,j⟩ := last_root grove ue pp
  have eq : W = V := (zero_put wy).symm.trans (zero_put vy)
  subst W
  exact pay (ih lt ⟨_,_,H,Z,U,c,pt,bh,a',zu,whole pa sb j⟩ gen)

theorem high_end (q : Focus a b l r) (c : Wood a b u f) (k : Wood (a+3) (b+4) v g)
    (hp : Header p h) (bs : Base s) (bh : Base H) (a' : Put H ([3] ++ h) Z)
    (x : Put p (l ++ u ++ [a+3] ++ v ++ [a+3+3]) X)
    (e : Put Z (r ++ f ++ [b+4] ++ g ++ [b+4+4]) E)
    (pair : Pair Match H s E Y) (ih : Before h p s Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  obtain ⟨U,pu,ux⟩ := split_put x
  obtain ⟨A,pa,au⟩ := split_put pu
  obtain ⟨T,pt,ta⟩ := split_put pa
  obtain ⟨V,zv,ve⟩ := split_put e
  obtain ⟨F,zf,fv⟩ := split_put zv
  obtain ⟨B,zb,bf⟩ := split_put zf
  obtain ⟨C,pos,le,hits⟩ := charge q c k hp bs bh pt ta au ux a' zb bf fv ve pair
  apply le_trans _ le
  apply by_positive
  intro m
  obtain ⟨w,D,lo,qw,fd,pr⟩ := hits m
  have lt := Normalization.rank_lt_step (expandY_step pos m)
  refine lt_of_le_of_lt (ih (lt_of_lt_of_le lt le) ?_ (.expand gx _)) lt
  exact ⟨_,_,H,Z,D,by simpa only [branch,List.append_assoc] using q.put c k lo,
    put_join (put_join (put_join pt ta) au) qw,bh,a',put_join (put_join (put_join zb bf) fv) fd,pr⟩

theorem focus_end (k : Wood a b u f) (q : Focus a b l r) (hp : Header p h) (bs : Base s)
    (base : rank p ≤ Normalization.rank s) (bh : Base H) (a' : Put H ([3] ++ h) Z)
    (x : Put p (l ++ u) X) (e : Put Z (r ++ f) E)
    (pair : Pair Match H s E Y) (ih : Before h p s Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  induction k generalizing l r with
  | nil =>
    simp only [List.append_nil] at x e
    cases q with
    | root =>
      have eq : X = p := Expr.ext (by simpa [Put] using x)
      obtain ⟨_,_,_,ey,_⟩ := parts pair
      rw [eq];exact base.trans (ordinary.rank_le_of_prefix ⟨_,ey.symm⟩)
    | step q c =>
      cases q with
      | root =>
        simp only [List.nil_append] at x e
        exact root_end c hp bs x bh a' e pair ih gx
      | step q t => exact high_end q t c hp bs bh a' x e pair ih gx
  | @snoc a b l' r' u f v c k lo _ ind =>
    rw [←List.append_assoc] at x e
    rcases List.eq_nil_or_concat v with rfl|⟨t,d,eq⟩
    · simp only [branch,add,List.map_nil,List.append_nil,←List.append_assoc] at x e
      exact ind (q.step c) x e
    rw [List.concat_eq_append] at eq
    subst v
    exact low_end q c k hp bs lo x a' e pair ih gx

theorem compare (b : Header p h) (bs : Base s)
    (base : rank p ≤ Normalization.rank s) (g : Raised h p s X Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  induction Y using (InvImage.wf Normalization.rank Ordinal.lt_wf).induction generalizing X with
  | h Y ih =>
    have before : Before h p s Y := fun {_ v} lt g' gen => ih v lt g' gen
    obtain ⟨_,_,H,Z,E,c,x,bh,a,e,pair⟩ := g
    exact focus_end c .root b bs base bh a x e pair before gx

end ZeroY.IBMS.Seven.Deep
