import R5IBSevenHeader

/-! 任意满足 Header 的前缀，末森林的高列无需指定个数。 -/
namespace ZeroY.IBMS.Seven.Generic
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {p s H A B E X Y q T U V D : Expr} {i j d : Nat} {l r u K : Sequence}

def Raised (K : Sequence) (p s X Y : Expr) : Prop := ∃ l H E, Chunks l ∧ Put p l X ∧
  Base H ∧ Put H (moved K l) E ∧ Pair Match H s E Y

theorem Raised.opened (hk : ∀ i ∈ K, 7 ≤ i) (c : Chunks l) (f : Put H (moved K l) E)
    (g : Pair Match H s E Y) :
    ∃ A B, Put H [3] A ∧ Put s [3] B ∧ Grove Match 3 7 A B E Y := by
  apply root_parts (l:=K ++ add 3 l) f g
  intro j hj
  rcases List.mem_append.mp hj with a|b
  · exact hk _ a
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp b
  have := c.high i hi;omega

theorem Raised.init (hs : Base s) (lo : Low l) (f : Put p ([4] ++ add 4 l) X)
    (h : Put s ([3] ++ K ++ [7] ++ add 7 l) Y) (g : Pair Match s s Y Y) :
    Raised K p s X Y := by
  refine ⟨_,s,Y,Chunks.snoc .nil lo,f,hs,?_,g⟩
  simpa [Put,moved,add,List.map_map,Function.comp_def,Nat.add_assoc] using h

theorem Raised.base (hk : ∀ i ∈ K, 7 ≤ i) (g : Raised K p s X Y) :
    ∃ r, Put s ([3] ++ r) Y ∧ ∀ c ∈ r, 7 ≤ c := by
  obtain ⟨_,_,_,c,_,_,f,g⟩ := g
  obtain ⟨_,_,_,b,kids⟩ := opened hk c f g
  obtain ⟨_,r,_,h,_,lo⟩ := paired_parts kids
  exact ⟨r,put_join b h,fun i e => (lo i e).1⟩

theorem Raised.bare_end (hk : ∀ i ∈ K, 7 ≤ i) (c : Chunks l) (lo : Low r) (f : Put p (l ++ [4] ++ add 4 r) X)
    (v : Put H (moved K (l ++ [4] ++ add 4 r)) E) (bh : Base H) (g : Pair Match H s E Y)
    (emp : r = []) :
    ∃ T U, Put p l T ∧ Put T [4] X ∧ Put U [7] Y ∧ Raised K p s T U ∧
      ∃ A B V, Put H [3] A ∧ Put s [3] B ∧ Put H (moved K l) V ∧ Grove Match 3 7 A B V U := by
  obtain ⟨A,B,a,b,h⟩ := opened hk (.snoc c lo) v g
  subst r
  have e : Put H (moved K l ++ [7]) E := by simpa [Put,moved,add] using v
  obtain ⟨V,hv,ev⟩ := split_put e
  have pre : A.values <+: V.values := ⟨K ++ add 3 l,by
    rw [show A.values = _ from a,show V.values = _ from hv];simp [moved]⟩
  obtain ⟨U,hu,j⟩ := last_root h ev pre
  obtain ⟨T,ht,t⟩ := split_put (l:=l) (u:=[4]) (by simpa [Put,add] using f : Put p (l ++ [4]) X)
  exact ⟨T,U,ht,t,hu,⟨l,H,V,c,ht,bh,hv,whole a b j⟩,A,B,V,a,b,hv,j⟩

theorem replant (hk : ∀ i ∈ K, 7 ≤ i) (hs : Base s) (c : Chunks l)
    (a : Put H [3] A) (b : Put s [3] B) (hv : Put H (moved K l) V) (j : Grove Match 3 7 A B V U)
    (bt : Base T) (e : Put T (moved K l ++ [7]) D) (r : Put U [7] Y) :
    ∃ w, Normalization.rank w ≤ Normalization.rank Y ∧ ∀ m, Pair Match T U (expandY D m) (expandY w m) := by
  obtain ⟨_,v,_,uv,_,hi⟩ := paired_parts j
  have su := put_join b uv
  have high : ∀ c ∈ v, 7 ≤ c := fun _ x => (hi _ x).1
  have bu := put_base hs su (by simp;intro i h;have := high i h;omega)
  obtain ⟨w,hw⟩ := emit U bu.1 ([3] ++ v ++ [7]) (by simp;rintro i (h|rfl);swap;decide;have := high i h;omega)
  refine ⟨w,rehang_bound hs su r hw high,?_⟩
  obtain ⟨x,tx,xd⟩ := split_put e
  obtain ⟨y,uy,yw⟩ := split_put hw
  obtain ⟨u',tu,ux⟩ := split_put (l:=[3]) (u:=K ++ add 3 l) tx
  obtain ⟨v',vv,vy⟩ := split_put uy
  have pre : U.values <+: v'.values := Put_pre vv
  have va : V.values = A.values ++ (K ++ add 3 l) := by
    simp [show V.values = _ from hv,show A.values = _ from a,moved]
  have g' := Lift.copy j va uv ux vy pre
  have F : Front Match 7 1 T U x y := .branch le_rfl (by simp) .nil tu vv (.tip (by decide) (by decide) g')
  have hw : Wide 7 x := by
    refine ⟨3,back_eq (u:=T.values) (v:=K ++ add 3 l)
      (by simp [show x.values = _ from tx,moved]) (by decide) ?_,by decide⟩
    intro i h
    rcases List.mem_append.mp h with t|t
    · exact hk _ t
    obtain ⟨j,q,rfl⟩ := List.mem_map.mp t
    have := c.high _ q;omega
  rintro (_|m)
  · rw [zero_put xd,zero_put yw];exact (F.cases_leaf empty_pair bt bu xd yw).1
  exact wide_pair bt bu F xd yw hw empty_pair m

theorem pay_bare (hk : ∀ i ∈ K, 7 ≤ i) (hp : Header p K) (hs : Base s) (c : Chunks l)
    (f : Put p (l ++ [4]) X) (v : Put H (moved K (l ++ [4])) E)
    (bh : Base H) (g : Pair Match H s E Y) (gi : IGenerated X) :
    ∃ T U, Put T [4] X ∧ Put U [7] Y ∧ IGenerated T ∧ Raised K p s T U ∧
      Normalization.rank U < Normalization.rank Y ∧
      (rank T ≤ Normalization.rank U → rank X ≤ Normalization.rank Y) := by
  have lo : Low [] := by simp [Low]
  obtain ⟨T,U,ht,t,r,pr,A,B,V,a,b,hv,j⟩ := Raised.bare_end hk c lo
    (by simpa [add] using f : Put p (l ++ [4] ++ add 4 []) X)
    (by simpa [add] using v : Put H (moved K (l ++ [4] ++ add 4 [])) E) bh g rfl
  have igen : IGenerated T := by rw [← zero_put t,← I_zero];exact .expand gi _
  have lt := Normalization.rank_lt_step (expandY_step (s:=Y) (by simp [show Y.values = _ from r]) 0)
  rw [zero_put r] at lt
  refine ⟨T,U,t,r,igen,pr,lt,?_⟩
  intro cmp
  obtain ⟨D,e,eq⟩ := formula hp c ht t
  have h := above hp c ht
  have bt : Base T := ⟨h.1,fun _ p q => (by decide : 3 ≤ 4).trans (h.2 _ p q)⟩
  obtain ⟨w,le,pa⟩ := replant hk hs c a b hv j bt e r
  obtain ⟨r',su,flo⟩ := pr.base hk
  have bu := put_base hs su (by simp;intro i h;have := flo i h;omega)
  have pos : 0 < w.values.length := by
    by_contra! z
    have n := parts (pa 0)
    obtain ⟨_,_,_,e',_⟩ := n
    rw [expandY_zero] at e'
    have len := congrArg List.length e'
    have := bu.1
    simp only [Expr.take,List.length_take,List.length_append] at len;omega
  apply le_trans _ le
  apply by_positive
  intro m
  have pair := pa m
  rw [← eq] at pair
  exact lt_of_le_of_lt (Price.replace bt bu cmp (local_steps bt bu) (wide_copy bt bu) pair (.expand gi _))
    (Normalization.rank_lt_step (expandY_step pos m))

theorem moved_snoc (K : Sequence) (l r : Sequence) :
    moved K (l ++ add 4 r) = moved K l ++ add 7 r := by
  simp [moved,add,List.map_map,Function.comp_def,Nat.add_assoc]

theorem tagged_children (c : Chunks l) (h : Low r) (tag : HasTag E)
    (x : Put p (l ++ add 4 (0::r)) X) (e : Put H (moved K (l ++ add 4 (0::r))) E)
    (m : Nat) : ∃ v, Chunks v ∧ Put p v (I X m) ∧ Put H (moved K v) (I E m) := by
  rw [Put,moved_snoc,← List.append_assoc] at e
  rw [Put,← List.append_assoc] at x
  obtain ⟨t,d,w,q,eq,hi,ne⟩ := tag.locate e
  rw [eq] at e x
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (show
      (if expansionSite q.values = none then m+1 else 1) ≠ 0 by split <;> omega)
  refine ⟨_,c.renew h eq (I q m) n,?_,?_⟩
  · rw [Put,tagged_shift x hi ne,en,List.append_assoc]
  rw [Put,moved_snoc,tagged_shift e hi ne,en,List.append_assoc]

theorem moved_floor (hk : ∀ i ∈ K, 7 ≤ i) (c : Chunks l) :
    ∀ i ∈ K ++ add 3 l, 7 ≤ i := by
  intro i h
  rcases List.mem_append.mp h with m|m
  · exact hk _ m
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
  have := c.high z hz;omega

theorem moved_pos (K : Sequence) (hk : ∀ i ∈ K, 7 ≤ i) (l : Sequence) : ∀ i ∈ moved K l, 0 < i := by
  intro i hi
  rcases List.mem_append.mp hi with m|m
  · simp at m;rcases m with rfl|m;decide;have := hk _ m;omega
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m;omega

def Seats (K : Sequence) (p H A B : Expr) : Prop := ∃ l, Chunks l ∧ Put p (l ++ [4]) A ∧
    Put H (moved K l ++ [7]) B

theorem Seats.fill (seat : Seats K p H A B) (bh : Base H) (x : Hang A X 4 i r) (e : Hang B E 7 j r)
    (g : Pair Match H s E Y) : Raised K p s X Y := by
  obtain ⟨l,c,L,R⟩ := seat
  refine ⟨_,H,E,c.snoc x.low,put_join L x.put,bh,?_,g⟩
  have z : moved K (l ++ [4] ++ add 4 r) = (moved K l ++ [7]) ++ add 7 r := by
    rw [moved_snoc];simp [moved,add]
  rw [z];exact put_join R e.put

def Before (K : Sequence) (p s Y : Expr) : Prop := ∀ {u v}, Normalization.rank v < Normalization.rank Y →
  Raised K p s u v → IGenerated u → rank u ≤ Normalization.rank v

theorem Seats.narrow (seat : Seats K p H A B) (bh : Base H) (bs : Base s)
    (x : Hang A X 4 i (r ++ [d])) (e : Hang B E 7 j (r ++ [d]))
    (front : Front Match (d+7) 1 H s T U) (L : Put T [d+7] E) (R : Put U [d+7] Y)
    (small : ¬ Wide (d+7) T) (ih : Before K p s Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  obtain ⟨hd,rx⟩ := x.two e (by decide) front bh L small
  obtain ⟨cut,_,_,kind⟩ := front.cases_leaf empty_pair bh bs L R
  rcases kind with eq|wide|⟨b,eq,_,re,ry,write⟩
  · omega
  · contradiction
  have eb : b = d-2+7 := by omega
  subst b
  have pos : 0 < Y.values.length := by simp [show Y.values = _ from R]
  have lt (m : Nat) := Normalization.rank_lt_step (expandY_step pos m)
  have gen (m : Nat) : IGenerated (expandY X m) := (rx.2 m).2 ▸ IGenerated.expand gx m
  apply by_children
  intro m
  rw [(rx.2 m).2]
  refine lt_of_le_of_lt ?_ (lt m)
  induction m with
  | zero =>
    apply ih (lt 0) _ (gen 0)
    rw [zero_put R]
    exact seat.fill bh x.drop (e.front L) cut
  | succ m ind =>
    obtain ⟨v,hv,ev⟩ := at_rank ind
    obtain ⟨w,hw⟩ := put_exists ry.1 v
    obtain ⟨D,ew⟩ := put_exists re.1 (expandY X m)
    have down := lift_down ry.1 (ry.2 m).1 hw hv
    have reach := lift_reach ry.1 (ry.2 m).1 hw hv
      (ordinary.path_prefix (ordinary_prefix Y (Nat.le_succ m)))
    have pair := write ⟨gen m,ev.symm⟩ ew hw reach
    have le := path_le down
    have raised := seat.fill bh (x.write _ (rx.2 m).1)
      (e.write _ (by rw [zero_put L];exact ew : Put (expandY E 0) _ D)) pair
    exact (ih (lt_of_le_of_lt le (lt _)) raised (gen _)).trans le

theorem Seats.leaf (seat : Seats K p H A B) (bh : Base H) (bs : Base s)
    (x : Hang A X 4 i (r ++ [d])) (e : Hang B E 7 j (r ++ [d])) (path : Down X B)
    (front : Front Match (d+7) 1 H s T U) (L : Put T [d+7] E) (R : Put U [d+7] Y)
    (ih : Before K p s Y) (gx : IGenerated X) : rank X ≤ Normalization.rank Y := by
  by_cases wide : Wide (d+7) T
  · apply by_positive
    intro m
    obtain ⟨_,_,_,tx,te,pair,lt⟩ := x.wide e (by decide) (by decide) bh bs path front L R wide m
    exact lt_of_le_of_lt (ih lt (seat.fill bh tx te pair) (.expand gx _)) lt
  exact seat.narrow bh bs x e front L R wide ih gx

theorem visible (hk : ∀ i ∈ K, 7 ≤ i) (hp : Header p K) (bs : Base s)
    (c : Chunks l) (lo : Low (r ++ [d]))
    (x : Put p (l ++ [4] ++ add 4 (r ++ [d])) X)
    (e : Put X (moved K (l ++ [4] ++ add 4 (r ++ [d]))) E)
    (bh : Base X) (front : Front Match (d+7) 1 X s T U) (L : Put T [d+7] E) (R : Put U [d+7] Y)
    (ih : Before K p s Y) (gx : IGenerated X) : rank X ≤ Normalization.rank Y := by
  obtain ⟨A,pa,hx⟩ := split_put x
  obtain ⟨a,ha,ax⟩ := split_put pa
  rw [moved_snoc] at e
  obtain ⟨B,pb,he⟩ := split_put e
  have rb : Put X (moved K l ++ [7]) B := by simpa [moved,add] using pb
  obtain ⟨b,hb,by'⟩ := split_put rb
  have sb := stemSeven (l:=K ++ add 3 l) bh hb (moved_floor hk c) by'
  have f : Hang A X 4 a.values.length (r ++ [d]) :=
    ⟨stemFour (above hp c ha) ax,hx,lo,by simp [show A.values = _ from ax]⟩
  have g : Hang B E 7 b.values.length (r ++ [d]) := ⟨sb,he,lo,by simp [show B.values = _ from by']⟩
  have seat : Seats K p X A B := ⟨l,c,pa,rb⟩
  exact seat.leaf bh bs f g (ordinary.path_prefix (Put_pre rb)) front L R ih gx

theorem compare_last (hk : ∀ i ∈ K, 7 ≤ i) (hp : Header p K) (bs : Base s)
    (c : Chunks l) (lo : Low (r ++ [d]))
    (x : Put p (l ++ [4] ++ add 4 (r ++ [d])) X)
    (e : Put H (moved K (l ++ [4] ++ add 4 (r ++ [d]))) E)
    (g : Pair Match H s E Y) (ih : Before K p s Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  have hx := above hp (c.snoc lo) x
  have bh : Base X := ⟨hx.1,fun j a b => (by decide : 3 ≤ 4).trans (hx.2 j a b)⟩
  obtain ⟨D,ed⟩ := emit X bh.1 _ (moved_pos K hk (l ++ [4] ++ add 4 (r ++ [d])))
  obtain ⟨A,B,a,b,grove⟩ := Raised.opened hk (c.snoc lo) ed (rebase g e ed)
  rcases endings grove (.inr le_rfl) with ⟨eq,_⟩ | ⟨tag,pay⟩ | ⟨j,T,U,fr,L,R⟩
  · have ne := congrArg (fun t : Expr => t.values.length) eq
    simp [show D.values = _ from ed,show A.values = _ from a,moved,add] at ne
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

theorem compare (hk : ∀ i ∈ K, 7 ≤ i) (hp : Header p K) (bs : Base s)
    (base : rank p ≤ Normalization.rank s) (g : Raised K p s X Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  induction Y using (InvImage.wf Normalization.rank Ordinal.lt_wf).induction generalizing X with
  | h Y ih =>
    have before : Before K p s Y := fun {_ v} lt g' gen => ih v lt g' gen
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

end ZeroY.IBMS.Seven.Generic
