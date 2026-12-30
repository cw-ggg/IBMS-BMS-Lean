import R5IBSevenLayersTags

/-! 同父高叶之后的低入口。右边普通秩归纳的内部步骤。 -/
namespace ZeroY.IBMS.Seven.Layers
open Tree Gap Lift Forest Price RankBridge More Relation Generic
set_option autoImplicit false
variable {p s H A B E X Y T U Z : Expr} {d i j n : Nat} {l r h v : Sequence}

def Raised (h : Sequence) (p s X Y : Expr) : Prop := ∃ l r H A E,
  Rows l r ∧ Put p l X ∧ Base H ∧ Put H ([3] ++ h) A ∧ Put A r E ∧ Pair Match H s E Y

def Seats (h : Sequence) (p H A B : Expr) : Prop := ∃ l r n Z, Rows l r ∧
  Put p (l ++ row 4 7 n) A ∧ Put H ([3] ++ h) Z ∧ Put Z (r ++ row 7 11 n) B

theorem Seats.fill (seat : Seats h p H A B) (bh : Base H) (x : Sprig A X 4 i v) (e : Sprig B E 7 j v)
    (g : Pair Match H s E Y) : Raised h p s X Y := by
  obtain ⟨l,r,n,Z,c,L,F,R⟩ := seat
  exact ⟨_,_,H,Z,E,c.snoc n x.low,put_join L x.put,bh,F,put_join R e.put,g⟩

def Before (h : Sequence) (p s Y : Expr) : Prop := ∀ {u v}, Normalization.rank v < Normalization.rank Y →
  Raised h p s u v → IGenerated u → rank u ≤ Normalization.rank v

theorem Seats.narrow (seat : Seats h p H A B) (bh : Base H) (bs : Base s)
    (x : Sprig A X 4 i (r ++ [d])) (e : Sprig B E 7 j (r ++ [d]))
    (front : Front Match (d+7) 1 H s T U) (L : Put T [d+7] E) (R : Put U [d+7] Y)
    (small : ¬ Wide (d+7) T) (ih : Before h p s Y) (gx : IGenerated X) :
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

theorem Seats.leaf (seat : Seats h p H A B) (bh : Base H) (bs : Base s)
    (x : Sprig A X 4 i (r ++ [d])) (e : Sprig B E 7 j (r ++ [d])) (path : Down X B)
    (front : Front Match (d+7) 1 H s T U) (L : Put T [d+7] E) (R : Put U [d+7] Y)
    (ih : Before h p s Y) (gx : IGenerated X) : rank X ≤ Normalization.rank Y := by
  by_cases wide : Wide (d+7) T
  · apply by_positive
    intro m
    obtain ⟨_,_,_,tx,te,pair,lt⟩ := x.wide e (by decide) (by decide) bh bs path front L R wide m
    exact lt_of_le_of_lt (ih lt (seat.fill bh tx te pair) (.expand gx _)) lt
  exact seat.narrow bh bs x e front L R wide ih gx

theorem Rows.floor (c : Rows l r) (hk : ∀ t ∈ h, 7 ≤ t) : ∀ t ∈ h ++ r, 7 ≤ t :=
  fun _ e => (List.mem_append.mp e).elim (hk _) (c.high.2 _)

theorem Rows.opened (c : Rows l r) (b : Header p h)
    (a : Put H ([3] ++ h) Z) (e : Put Z r E) (g : Pair Match H s E Y) :
    ∃ A B, Put H [3] A ∧ Put s [3] B ∧ Grove Match 3 7 A B E Y :=
  root_parts (by rw [← List.append_assoc];exact put_join a e : Put H ([3] ++ (h ++ r)) E) g (c.floor b.floor)

theorem visible (b : Header p h) (bs : Base s) (c : Rows l r) (lo : Low (v ++ [d]))
    (x : Put p (l ++ row 4 7 n ++ add 4 (v ++ [d])) X)
    (a : Put X ([3] ++ h) Z) (e : Put Z (r ++ row 7 11 n ++ add 7 (v ++ [d])) E)
    (bh : Base X) (front : Front Match (d+7) 1 X s T U) (L : Put T [d+7] E) (R : Put U [d+7] Y)
    (ih : Before h p s Y) (gx : IGenerated X) : rank X ≤ Normalization.rank Y := by
  obtain ⟨A,pa,hx⟩ := split_put x
  obtain ⟨t,pt,ta⟩ := split_put pa
  obtain ⟨B,zb,be⟩ := split_put e
  obtain ⟨u,zu,ub⟩ := split_put zb
  have sb := right_peg bh (l:=h ++ r) (by rw [← List.append_assoc];exact put_join a zu) (c.floor b.floor) ub
  have sa := left_peg (c.header b pt).high ta
  have f : Sprig A X 4 t.values.length (v ++ [d]) := ⟨sa,hx,lo,sa.place.1⟩
  have g : Sprig B E 7 u.values.length (v ++ [d]) := ⟨sb,be,lo,sb.place.1⟩
  have seat : Seats h p X A B := ⟨l,r,n,Z,c,pa,a,zb⟩
  exact seat.leaf bh bs f g (ordinary.path_prefix ((Put_pre a).trans (Put_pre zb))) front L R ih gx

theorem low_end (b : Header p h) (bs : Base s) (c : Rows l r) (lo : Low (v ++ [d]))
    (x : Put p (l ++ row 4 7 n ++ add 4 (v ++ [d])) X)
    (a : Put H ([3] ++ h) Z) (e : Put Z (r ++ row 7 11 n ++ add 7 (v ++ [d])) E)
    (g : Pair Match H s E Y) (ih : Before h p s Y) (gx : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  have wide := c.snoc n lo
  have hx := (wide.header b x).high
  have bh : Base X := ⟨hx.1,fun j a b => (by decide : 3 ≤ 4).trans (hx.2 j a b)⟩
  have pos : ∀ t ∈ [3] ++ h ++ (r ++ row 7 11 n ++ add 7 (v ++ [d])), 0 < t := by
    rw [List.append_assoc];intro t ht;rcases List.mem_append.mp ht with m|m
    · simp at m;omega
    have := wide.floor b.floor _ m;omega
  obtain ⟨D,ed⟩ := emit X bh.1 _ pos
  obtain ⟨Q,pq,qd⟩ := split_put ed
  obtain ⟨A,B,pa,sb,grove⟩ := wide.opened b pq qd (rebase g (put_join a e) ed)
  rcases endings grove (.inr le_rfl) with ⟨eq,_⟩ | ⟨tag,pay⟩ | ⟨j,T,U,fr,L,R⟩
  · have ne := congrArg (fun t : Expr => t.values.length) eq
    simp [show D.values = _ from ed,show A.values = _ from pa,row,add] at ne
  · apply by_children
    intro m
    obtain ⟨V,paid,lt⟩ := pay m
    obtain ⟨_,_,c',x',e'⟩ := tags c lo (by simp) tag x qd m
    exact lt_of_le_of_lt (ih lt ⟨_,_,X,Q,_,c',x',bh,pq,e',whole pa sb paid⟩ (.expand gx _)) lt
  have eq : j = d+7 := by
    have h := congrArg List.reverse ((Eq.symm L).trans ed)
    simp [add] at h
    exact h.1
  subst j
  exact visible b bs c lo x pq qd bh (.branch le_rfl (by simp) .nil pa sb fr) L R ih gx

end ZeroY.IBMS.Seven.Layers
