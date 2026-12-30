import R5IBSevenDeepBridge

/-! 任意深度的差 3 高森林。左边自 1 开始，辅助串自 3 开始。 -/
namespace ZeroY.IBMS.Seven.Deep
open Tree Gap Lift Forest Price RankBridge More LocalFreeze
set_option autoImplicit false
variable {p s H X Y T U A B E Z : Expr} {a b i j y d : Nat} {l r u v f g h : Sequence}

def branch (a : Nat) (l v : Sequence) := [a] ++ l ++ add a v

inductive Wood : Nat → Nat → Sequence → Sequence → Prop
  | nil {a b : Nat} : Wood a b [] []
  | snoc {a b : Nat} {l r u f v : Sequence} : Wood a b l r → Wood (a+3) (b+4) u f → Low v →
      Wood a b (l ++ branch (a+3) u v) (r ++ branch (b+4) f v)

theorem Wood.high (c : Wood a b l r) : (∀ i ∈ l, a+3 ≤ i) ∧ ∀ i ∈ r, b+4 ≤ i := by
  induction c with
  | nil => simp
  | snoc _ _ _ prev kids =>
    simp [branch,add]
    constructor <;> rintro i (hi|rfl|hi|⟨q,_,rfl⟩) <;> first | exact prev.1 i hi | exact prev.2 i hi | have := kids.1 i hi;omega | have := kids.2 i hi;omega | omega

theorem Wood.repeat (c : Wood a b l r) (kids : Wood (a+3) (b+4) u f) (lo : Low v) (n : Nat) :
    Wood a b (l ++ Next.repeatSeq (branch (a+3) u v) n) (r ++ Next.repeatSeq (branch (b+4) f v) n) := by
  induction n with
  | zero => simpa [Next.repeatSeq] using c
  | succ n ih =>
    rw [Next.repeat_step,Next.repeat_step,← List.append_assoc,← List.append_assoc]
    exact ih.snoc kids lo

inductive Focus : Nat → Nat → Sequence → Sequence → Prop
  | root : Focus 1 3 [] []
  | step {a b : Nat} {l r u f : Sequence} : Focus a b l r → Wood a b u f →
      Focus (a+3) (b+4) (l ++ u ++ [a+3]) (r ++ f ++ [b+4])

theorem Focus.base (c : Focus a b l r) : 1 ≤ a ∧ 3 ≤ b := by cases c <;> omega

theorem Focus.close (c : Focus a b l r) (k : Wood a b u f) : Wood 1 3 (l ++ u) (r ++ f) := by
  induction c generalizing u f with
  | root => simpa
  | step _ t ih => simpa [branch,add] using ih (t.snoc k (show Low [] by simp [Low]))

theorem Focus.put (c : Focus a b l r) (t : Wood a b u f) (k : Wood (a+3) (b+4) v g) (lo : Low h) :
    Wood 1 3 (l ++ u ++ branch (a+3) v h) (r ++ f ++ branch (b+4) g h) := by
  simpa only [List.append_assoc] using c.close (t.snoc k lo)

theorem Focus.repeat (c : Focus a b l r) (t : Wood a b u f) (k : Wood (a+3) (b+4) v g)
    (lo : Low h) (n : Nat) : Wood 1 3 (l ++ u ++ Next.repeatSeq (branch (a+3) v h) n)
      (r ++ f ++ Next.repeatSeq (branch (b+4) g h) n) := by
  simpa only [List.append_assoc] using c.close (t.repeat k lo n)

structure Slope (X : Expr) (a i y d : Nat) : Prop where
  stem : Stem X a i
  large : 1 < a
  rise : ∀ {Y : Expr}, X.values <+: Y.values → P Y.values 1 i = some y ∧ V Y.values 1 i = d

theorem Slope.push (e : Slope X a i y d) (p : Put X l T) (high : ∀ j ∈ l, a+d ≤ j)
    (tx : Put T [a+d] U) (hd : 2 ≤ d) : Slope U (a+d) T.values.length y d := by
  have h := e.large
  have gap : a+2 ≤ a+d := by omega
  refine ⟨e.stem.extend gap (by omega) p high tx,by omega,?_⟩
  intro Z pre
  have q := (stem_parent e.stem gap (by omega) p high tx pre).1
  have v : V Z.values 1 T.values.length = d :=
    (e.stem.node gap (by omega) p high tx pre).2.trans (Nat.add_sub_cancel_left ..)
  obtain ⟨q',v'⟩ := e.rise ((Put_pre p).trans ((Put_pre tx).trans pre))
  obtain ⟨anc,lt,skip⟩ := next_iff.mp q'
  refine ⟨next_iff.mpr ⟨.head q anc,by rw [v,←v'];exact lt,?_⟩,v⟩
  intro j e le
  rw [v,←v'] at le
  rcases ancestor_eq_or_below_parent q e with rfl|a
  · exact (lt_irrefl _ le).elim
  exact skip _ a le

theorem rootLeft (hp : Price.High p.values 4) (x : Put p [4] X) : Slope X 4 p.values.length 0 3 := by
  refine ⟨stemFour hp x,by decide,?_⟩
  intro Y pre
  obtain ⟨r,f⟩ := four_at hp x pre
  have q := StrictPath.root_column (a:=Y) (valid r) r f (by decide : 1+2 ≤ 4)
  exact ⟨q.2,q.1⟩

theorem rootRight (bs : Base s) (e : Put s ([3] ++ l) T) (high : ∀ j ∈ l, 7 ≤ j)
    (tx : Put T [7] U) : Slope U 7 T.values.length s.values.length 4 := by
  obtain ⟨A,a,f⟩ := split_put e
  have st := (stem_base bs).extend (b:=3) le_rfl (by simp) (l:=[]) (by simp) (by simp) a
  refine ⟨st.extend (by decide : 3+2 ≤ 7) (by decide) f high tx,by decide,?_⟩
  intro Z pre
  have v := (st.node (by decide : 3+2 ≤ 7) (by decide) f high tx pre).2
  have p := (stem_parent st (by decide : 3+2 ≤ 7) (by decide) f high tx pre).1
  have w := ((stem_base bs).node le_rfl (by simp) (l:=[]) (by simp) (by simp) a
    ((Put_pre f).trans ((Put_pre tx).trans pre))).2
  exact ⟨keep p (by rw [v,w];decide),v⟩

end ZeroY.IBMS.Seven.Deep
