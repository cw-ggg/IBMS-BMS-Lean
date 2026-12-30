import R5IBSevenDeepPay

/-! 在任意深度上处理末低入口。 -/
namespace ZeroY.IBMS.Seven.Deep
open Tree Gap Lift Forest Price RankBridge More Relation Generic
set_option autoImplicit false
variable {p s H A B E X Y T U Z : Expr} {a b d i j : Nat} {l r u v f g h w : Sequence}

def Raised (h : Sequence) (p s X Y : Expr) : Prop := ∃ l r H A E,
  Wood 1 3 l r ∧ Put p l X ∧ Base H ∧ Put H ([3] ++ h) A ∧ Put A r E ∧ Pair Match H s E Y

structure Seats (a b : Nat) (h : Sequence) (p H A B : Expr) : Prop where
  ha : 3 ≤ a
  hb : 3 ≤ b
  reach : ∀ v, Low v → ∃ l r Z, Wood 1 3 (l ++ add a v) (r ++ add b v) ∧
    Put p l A ∧ Put H ([3] ++ h) Z ∧ Put Z r B

theorem Seats.fill (seat : Seats a b h p H A B) (bh : Base H) (x : Sprig A X a i v) (e : Sprig B E b j v)
    (g : Pair Match H s E Y) : Raised h p s X Y := by
  obtain ⟨l,r,Z,c,L,F,R⟩ := seat.reach v x.low
  exact ⟨_,_,H,Z,E,c,put_join L x.put,bh,F,put_join R e.put,g⟩

def Before (h : Sequence) (p s Y : Expr) : Prop := ∀ {u v}, Normalization.rank v < Normalization.rank Y →
  Raised h p s u v → IGenerated u → rank u ≤ Normalization.rank v
theorem Seats.narrow (seat : Seats a b h p H A B) (bh : Base H) (bs : Base s)
    (x : Sprig A X a i (r ++ [d])) (e : Sprig B E b j (r ++ [d]))
    (front : Front Match (d+b) 1 H s T U) (L : Put T [d+b] E) (R : Put U [d+b] Y)
    (small : ¬ Wide (d+b) T) (ih : Before h p s Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  obtain ⟨hd,rx⟩ := x.two e seat.ha front bh L small
  obtain ⟨cut,_,_,kind⟩ := front.cases_leaf empty_pair bh bs L R
  rcases kind with eq|wide|⟨c,eq,_,re,ry,write⟩
  · have := seat.hb;have := x.pos;omega
  · contradiction
  have eb : c = d-2+b := by omega
  subst c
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

theorem Seats.leaf (seat : Seats a b h p H A B) (bh : Base H) (bs : Base s)
    (x : Sprig A X a i (r ++ [d])) (e : Sprig B E b j (r ++ [d])) (path : Down X B)
    (front : Front Match (d+b) 1 H s T U) (L : Put T [d+b] E) (R : Put U [d+b] Y)
    (ih : Before h p s Y) (gx : IGenerated X) : rank X ≤ Normalization.rank Y := by
  by_cases wide : Wide (d+b) T
  · apply by_positive
    intro m
    obtain ⟨_,_,_,tx,te,pair,lt⟩ := x.wide e seat.ha seat.hb bh bs path front L R wide m
    exact lt_of_le_of_lt (ih lt (seat.fill bh tx te pair) (.expand gx _)) lt
  exact seat.narrow bh bs x e front L R wide ih gx

theorem open_wood (c : Wood 1 3 l r) (b : Header p h)
    (a : Put H ([3] ++ h) Z) (e : Put Z r E) (g : Pair Match H s E Y) :
    ∃ A B, Put H [3] A ∧ Put s [3] B ∧ Grove Match 3 7 A B E Y :=
  root_parts (by rw [← List.append_assoc];exact put_join a e : Put H ([3] ++ (h ++ r)) E) g
    (fun _ e => (List.mem_append.mp e).elim (b.floor _) (c.high.2 _))

theorem visible (q : Focus a b l r) (c : Wood a b u f) (k : Wood (a+3) (b+4) w g)
    (hp : Header p h) (bs : Base s) (lo : Low (v ++ [d]))
    (x : Put p (l ++ u ++ branch (a+3) w (v ++ [d])) X)
    (a' : Put X ([3] ++ h) Z) (e : Put Z (r ++ f ++ branch (b+4) g (v ++ [d])) E)
    (bh : Base X) (front : Front Match (d+(b+4)) 1 X s T U)
    (L : Put T [d+(b+4)] E) (R : Put U [d+(b+4)] Y)
    (ih : Before h p s Y) (gx : IGenerated X) : rank X ≤ Normalization.rank Y := by
  rw [branch,←List.append_assoc,←List.append_assoc] at x e
  obtain ⟨A,pa,hx⟩ := split_put x
  obtain ⟨V,pv,va⟩ := split_put pa
  obtain ⟨M,pm,mv⟩ := split_put pv
  obtain ⟨B,zb,be⟩ := split_put e
  obtain ⟨W,zw,wb⟩ := split_put zb
  obtain ⟨N,zn,nw⟩ := split_put zw
  have sa := peg_after (q.left c hp.high pm mv).1.stem (by simp [show V.values = _ from mv]) va
    (by intro i h;have := k.high.1 i h;omega)
  have sb := peg_after (q.right c bh a' hp.floor zn nw).stem (by simp [show W.values = _ from nw]) wb
    (by intro i h;have := k.high.2 i h;omega)
  have left : Sprig A X (a+3) M.values.length (v ++ [d]) := ⟨sa,hx,lo,sa.place.1⟩
  have right : Sprig B E (b+4) N.values.length (v ++ [d]) := ⟨sb,be,lo,sb.place.1⟩
  have seat : Seats (a+3) (b+4) h p X A B := by
    refine ⟨by omega,by omega,?_⟩
    intro t lt
    exact ⟨_,_,Z,by simpa only [branch,List.append_assoc] using q.put c k lt,pa,a',zb⟩
  exact seat.leaf bh bs left right (ordinary.path_prefix ((Put_pre a').trans (Put_pre zb))) front L R ih gx

theorem low_end (q : Focus a b l r) (c : Wood a b u f) (k : Wood (a+3) (b+4) w g)
    (hp : Header p h) (bs : Base s) (lo : Low (v ++ [d]))
    (x : Put p (l ++ u ++ branch (a+3) w (v ++ [d])) X)
    (a' : Put H ([3] ++ h) Z) (e : Put Z (r ++ f ++ branch (b+4) g (v ++ [d])) E)
    (pair : Pair Match H s E Y) (ih : Before h p s Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  have wide := q.put c k lo
  have hx := (wide.header hp x).high
  have bh : Base X := ⟨hx.1,fun j h l => (by decide : 3 ≤ 4).trans (hx.2 j h l)⟩
  have pos : ∀ t ∈ [3] ++ h ++ (r ++ f ++ branch (b+4) g (v ++ [d])), 0 < t := by
    rw [List.append_assoc];intro t ht;rcases List.mem_append.mp ht with m|m
    · simp at m;omega
    rcases List.mem_append.mp m with m|m
    · have := hp.floor _ m;omega
    have := wide.high.2 _ m;omega
  obtain ⟨D,ed⟩ := emit X bh.1 _ pos
  obtain ⟨Q,pq,qd⟩ := split_put ed
  obtain ⟨A,B,pa,sb,grove⟩ := open_wood wide hp pq qd (rebase pair (put_join a' e) ed)
  rcases endings grove (.inr le_rfl) with ⟨eq,_⟩ | ⟨tag,pay⟩ | ⟨j,T,U,fr,L,R⟩
  · have ne := congrArg (fun t : Expr => t.values.length) eq
    simp [show D.values = _ from ed,show A.values = _ from pa,branch,add] at ne
  · apply by_children
    intro m
    obtain ⟨V,paid,lt⟩ := pay m
    obtain ⟨_,_,c',x',e'⟩ := tags q c k lo (by simp) tag x qd m
    exact lt_of_le_of_lt (ih lt ⟨_,_,X,Q,_,c',x',bh,pq,e',whole pa sb paid⟩ (.expand gx _)) lt
  have eq : j = d+(b+4) := by
    have h := congrArg List.reverse ((Eq.symm L).trans ed)
    simp [add,branch] at h
    exact h.1
  subst j
  exact visible q c k hp bs lo x pq qd bh (.branch le_rfl (by simp) .nil pa sb fr) L R ih gx

end ZeroY.IBMS.Seven.Deep
