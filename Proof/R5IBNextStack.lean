import R5IBNextRoom

/-! 已有任意多对 4,6 时，新末 4 的实际来源会保存它们的像 7,9。 -/
namespace ZeroY.IBMS.Next
open Tree Price RankBridge More Lift Gap LocalFreeze
set_option autoImplicit false
variable {s x y p X Y : Expr} {k n i : Nat} {l r : Sequence} {o : Option Expr}

def Roots (k n : Nat) (p : Expr) := p.values = A k 2 ++ repeatSeq [4,6] n

def bill (k n : Nat) := head k ++ repeatSeq [7,9] n

theorem Roots.high (hk : 5 ≤ k) (h : Roots k n p) : Price.High p.values 4 := by
  rw [show p.values = _ from h]
  apply high_cons (l:=[k,k+2,k] ++ repeatSeq [4,6] n) _ rfl
  intro c hc
  rcases List.mem_append.mp hc with e|e
  · simp at e;omega
  have e' := repeat_mem e; simp at e';omega

theorem bill_floor (hk : 5 ≤ k) (n : Nat) : ∀ c ∈ [k+3,k+5,k+3] ++ repeatSeq [7,9] n, 7 ≤ c := by
  intro c hc
  rcases List.mem_append.mp hc with e|e
  · simp at e;omega
  have h := repeat_mem e;simp at h;omega

theorem Roots.next (h : Roots k n p) (e : Put p [4,6] x) : Roots k (n+1) x := by
  rw [Roots,repeat_step,← List.append_assoc,← show p.values = _ from h]; exact e

theorem two_phases (hp : Price.High p.values 4) (e : Put p [4,6] x) (pre : x.values <+: X.values) :
    block X x.values.length 0 1 0 = block X p.values.length 0 1 0 ++ [7,9] := by
  obtain ⟨a,ea,ax⟩ := split_put (l:=[4]) (u:=[6]) e
  have sl : a.values.length = p.values.length+1 := by simp [show a.values = _ from ea]
  have ll : x.values.length = a.values.length+1 := by simp [show x.values = _ from ax]
  have f := four_at hp ea ((Put_pre ax).trans pre)
  have val4 := f.2
  have val6 := head_val ax pre
  have g : P X.values 0 a.values.length = some p.values.length := by
    apply initial (by omega) (show V X.values 0 _ < V X.values 0 _ by omega) (by intros;omega)
  have hi := pre.length_le
  have v : V X.values 1 a.values.length = 2 := by
    rw [step (r:=0) (by omega),g];simp [val4,val6]
  have hp0 := hp.1
  have w4 := w_large (by omega) f.1 val4 le_rfl
  have w6 : W X 0 1 0 a.values.length = 9 := by
    rw [W_step (by omega) g,inc_low (by omega) (by omega),w4,v]
  rw [ll,block_more,w6,sl,block_more,w4,List.append_assoc];rfl

theorem Roots.source (hk : 5 ≤ k) (hp : Roots k n p) (pre : p.values <+: X.values)
    (pref : [1,k,k+2,k,4] <+: X.values) : block X p.values.length 0 1 0 = bill k n := by
  induction n generalizing p with
  | zero =>
    have h : p.values = A k 2 := by simpa [Roots,repeatSeq] using hp
    rw [bill,show repeatSeq [7,9] 0 = [] from rfl,List.append_nil,h]
    refine seq_ext rfl ?_
    intro j hj
    have lt : j < 4 := by simpa [block,A] using hj
    rw [block,List.getElem?_map,List.getElem?_range (show j < (A k 2).length-0 from lt),Option.map_some,
      Option.getD_some,Nat.zero_add]; exact w_head (by omega) pref lt
  | succ n ih =>
    have hp' : p.values = A k 2 ++ repeatSeq [4,6] n ++ [4,6] := by
      rw [show p.values = _ from hp,repeat_step,List.append_assoc]
    let z := p.take (A k 2 ++ repeatSeq [4,6] n).length
    have hz : Roots k n z := by change p.values.take _ = _;rw [hp',List.take_left]
    have e : Put z [4,6] p := by rw [Put,show z.values = _ from hz];exact hp'
    rw [two_phases (hz.high hk) e pre,ih hz ((Put_pre e).trans pre),bill,bill,repeat_step,List.append_assoc]

theorem Roots.first (hp : Roots k n p) (pre : p.values ++ [4] <+: X.values) :
    [1,k,k+2,k,4] <+: X.values := by
  apply List.IsPrefix.trans _ pre
  rw [show p.values = _ from hp]
  cases n with
  | zero => exact List.prefix_refl _
  | succ n => rw [repeat_pre]; exact ⟨[6] ++ repeatSeq [4,6] n ++ [4],by simp [A]⟩

theorem prepared (hk : 5 ≤ k) (hp : Roots k n p) (hs : Base s)
    (b : Blocks k p s x y l r o) (pref : [1,k,k+2,k,4] <+: X.values) (pre : x.values <+: X.values) :
    block X x.values.length 0 1 0 = bill k n ++ l := by
  induction b with
  | nil => rw [List.append_nil];exact hp.source hk pre pref
  | snoc b e _ _ _ _ ih =>
    obtain ⟨u,h,f⟩ := split_put e
    rw [block_tag (b.bases (hp.high hk) hs).1 h f pre,ih ((Put_pre e).trans pre),List.append_assoc]

theorem prepared_source (hk : 5 ≤ k) (hp : Roots k n p) (hs : Base s)
    (b : Blocks k p s x y l r o) (e : Put x [4] X) :
    ∃ d, Put x (bill k n ++ l ++ [7]) d ∧ ∀ m, I X (m+1) = expandY d m := by
  have ex := show X.values = _ from e
  have len : X.values.length = x.values.length+1 := by simp [ex]
  have a := four_at (b.bases (hp.high hk) hs).1 e (List.prefix_refl _)
  have rr (i : Nat) (hi : i ≤ 2) := StrictPath.root_column (a:=X)
    (by omega : x.values.length < X.values.length) a.1 a.2 (show i+2 ≤ 4 by omega)
  have site : Site X x.values.length 0 1 := ⟨by omega,(rr 1 (by decide)).2,(rr 2 le_rfl).2,
    StrictPath.V_zero X _ (by omega),(rr 1 (by decide)).1⟩
  have pref := hp.first (b.four_prefix e)
  refine ⟨D site 0,?_,LocalFreeze.identity site a.1⟩
  rw [Put,D]; dsimp only
  rw [prepared hk hp hs b pref (Put_pre e),w_zero (by omega : 0 < X.values.length),ex,List.take_left]
  simp [List.append_assoc]

end ZeroY.IBMS.Next
