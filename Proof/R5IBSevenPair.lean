import R5IBSevenFront

/-! 固定末根和前面的森林。差 2 时用参数归纳为上一子项选取等秩的普通标签。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {p s H A B E X Y q T U : Expr} {k d i j : Nat} {l r : Sequence}

def Seats (k : Nat) (p H A B : Expr) : Prop := ∃ l, Chunks l ∧ Put p (l ++ [4]) A ∧
    Put H (moved k l ++ [7]) B

theorem Seats.fill (seat : Seats k p H A B) (bh : Base H) (x : Hang A X 4 i r) (e : Hang B E 7 j r)
    (g : Pair Match H s E Y) : Raised k p s X Y := by
  obtain ⟨l,c,L,R⟩ := seat
  refine ⟨_,H,E,c.snoc x.low,put_join L x.put,bh,?_,g⟩
  have z : moved k (l ++ [4] ++ add 4 r) = (moved k l ++ [7]) ++ add 7 r := by
    rw [moved_snoc];simp [moved,add]
  rw [z];exact put_join R e.put

def Before (k : Nat) (p s Y : Expr) : Prop := ∀ {u v}, Normalization.rank v < Normalization.rank Y →
  Raised k p s u v → IGenerated u → rank u ≤ Normalization.rank v

theorem Seats.narrow (seat : Seats k p H A B) (bh : Base H) (bs : Base s)
    (x : Hang A X 4 i (r ++ [d])) (e : Hang B E 7 j (r ++ [d]))
    (front : Front Match (d+7) 1 H s T U) (L : Put T [d+7] E) (R : Put U [d+7] Y)
    (small : ¬ Wide (d+7) T) (ih : Before k p s Y) (gx : IGenerated X) :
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

theorem Seats.leaf (seat : Seats k p H A B) (bh : Base H) (bs : Base s)
    (x : Hang A X 4 i (r ++ [d])) (e : Hang B E 7 j (r ++ [d])) (path : Down X B)
    (front : Front Match (d+7) 1 H s T U) (L : Put T [d+7] E) (R : Put U [d+7] Y)
    (ih : Before k p s Y) (gx : IGenerated X) : rank X ≤ Normalization.rank Y := by
  by_cases wide : Wide (d+7) T
  · apply by_positive
    intro m
    obtain ⟨_,_,_,tx,te,pair,lt⟩ := x.wide e (by decide) (by decide) bh bs path front L R wide m
    exact lt_of_le_of_lt (ih lt (seat.fill bh tx te pair) (.expand gx _)) lt
  exact seat.narrow bh bs x e front L R wide ih gx

end ZeroY.IBMS.Seven
