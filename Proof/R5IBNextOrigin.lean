import R5IBNextEnds

/-! P(4,7) 的活动行、实际冻结、首块及所有正下标的同一普通来源。 -/
namespace ZeroY.IBMS.Next
open Tree Price RankBridge More Gap LocalFreeze
set_option autoImplicit false
variable {p x s : Expr} {k : Nat}

theorem site_seven (hk : 5 ≤ k) (hx : x.values = A k 2 ++ [4,7]) :
    Site x 5 0 1 ∧ P x.values 0 5 = some 4 := by
  have f := Price.four (by omega : 4 ≤ k) x.legal (b:=4) ⟨[7],hx.symm⟩ (by decide) (by omega)
  have par : P x.values 0 5 = some 4 := initial (by decide) (by rw [hx]; exact (by decide : 4 < 7)) (by intros; omega)
  have v (r : Nat) : V x.values r 0 = 1 := StrictPath.V_zero x _ (by rw [hx]; simp [A])
  have q : V x.values 1 4 = 3 := (StrictPath.root_column (by rw [hx]; simp [A]) f.p4
    (show StrictPath.V x 0 4 = 4 by rw [StrictPath.V,hx];rfl) (by decide : 1+2 ≤ 4)).1
  have last : V x.values 1 5 = 3 := by
    rw [step (r:=0) (by rw [hx];simp [A]),par]; rw [hx]; rfl
  have one : P x.values 1 5 = some 0 := by
    refine next_iff.mpr ⟨.tail (.single par) f.p4,by rw [v,last]; decide,?_⟩
    intro j anc lt
    rcases Forest.ancestor_eq_or_below_parent par anc with rfl|a
    · simp only [Nat.reduceAdd,q,last,lt_self_iff_false] at lt
    exact (Gap.root_only f.p4 a).le
  have d : V x.values 2 5 = 2 := by
    rw [step (r:=1) (by rw [hx];simp [A]),one]; simp [last,v]
  exact ⟨⟨by rw [hx];rfl,one,keep one (by rw [d,v];decide),v 1,last⟩,par⟩

def source_list (k : Nat) : Sequence := [6,k+6,k+8,k+6,10,14]

theorem W_add (x : Expr) (i : Nat) (hx : V x.values 0 4 = 4) (h0 : 0 < x.values.length)
    (hp : ∀ j, 0 < j → j ≤ i → ∃ a, P x.values 0 j = some a) :
    W x 0 1 4 i = W x 0 1 0 i + 3 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : 0 < i
    · obtain ⟨a,p⟩ := hp i hi le_rfl
      have lt := left _ _ p
      rw [W_step hi p,W_step hi p,ih a lt (fun j h l => hp j h (l.trans lt.le))]; omega
    obtain rfl : i = 0 := by omega
    rw [W_root,W_root,hx,show V x.values 0 0 = 1 from StrictPath.V_zero x 0 h0]

theorem origin_seven (hk : 5 ≤ k) (hp : p.values = A k 2) (hx : Put p [4,7] x) :
    ∃ d, Put p ([4] ++ source_list k) d ∧ rank x ≤ Normalization.rank d ∧
      ∀ m, selected x (m+1) = M x 5 0 1 ∧ I x (m+1) = expandY d m ∧
        Subgraph (I x (m+1)) (expandY x (m+1)) := by
  have eq : x.values = A k 2 ++ [4,7] := by rw [show x.values = _ from hx,hp]
  obtain ⟨z,par⟩ := site_seven hk eq
  have pref : [1,k,k+2,k,4] <+: x.values := ⟨[7],eq.symm⟩
  have f := Price.four (by omega : 4 ≤ k) x.legal pref (by decide) (by omega)
  have h4 : V x.values 0 4 = 4 := by rw [eq];rfl
  have h0 : 0 < x.values.length := by rw [eq];simp [A]
  have h (j : Nat) (l : j ≤ 4) : W x 0 1 4 j = W x 0 1 0 j + 3 := by
    apply W_add _ _ h4 h0
    intro i a b
    rcases show i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl
    · exact ⟨_,f.p1⟩
    · exact ⟨_,f.p2⟩
    · exact ⟨_,f.p3⟩
    · exact ⟨_,f.p4⟩
  have tail : W x 0 1 4 4 = 10 := by
    rw [h _ le_rfl,w_large (by rw [eq];simp [A]) f.p4 h4 le_rfl]
  refine ⟨D z 4,?_,bound z par,fun m => ⟨choice z m,identity z par m,certificate z m⟩⟩
  have blockEq : block x 5 0 1 4  = [6,k+6,k+8,k+6,10] := by
    change [W x 0 1 4 0,W x 0 1 4 1,W x 0 1 4 2,W x 0 1 4 3,W x 0 1 4 4] = _
    rw [tail,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
    have g {j : Nat} (hj : j < 4) := w_head (by omega : 4 ≤ k) pref hj
    rw [g (j:=0) (by decide),g (j:=1) (by decide),g (j:=2) (by decide),g (j:=3) (by decide)]
    rfl
  rw [Put,D]; dsimp only
  rw [eq,hp,tail,blockEq];rfl

end ZeroY.IBMS.Next
