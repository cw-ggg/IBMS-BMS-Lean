import R5IBNextRowsInterval

/-! 利用普通首块的第 1 行余量，把二列组完整地重复三份。 -/
namespace ZeroY.IBMS.Seven
open Tree Price RankBridge StrictPath More Relation
set_option autoImplicit false
variable {p s t x : Expr} {k : Nat}

def body (k : Nat) := [Gap.b k,Gap.b k+3]
def trunk (k : Nat) := [1,k,k+2,k-1] ++ body k ++ body k

theorem extra (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, Gap.b k + (k-1) ≤ z ∧ (expandY p 1).values = [1,k,k+2,k-1,Gap.b k,z] := by
  obtain ⟨z,_,e⟩ := ordinary_block (by decide : 2 ≤ 2) (by omega) hp
  have a := Gap.siteA (d:=2) le_rfl (by omega) hp
  have len : p.values.length-1 = 3 := by rw [hp]; rfl
  obtain ⟨p0,p1⟩ := side_parent (by decide : 2 ≤ 2) (by omega) hp
  have r0 : mountainParent (expandY p 1).values 0 5 = some 4 := by
    rw [ordinary_low a (by omega) (by rw [e]; simp)]
    have f := frozenParent_at p ∅ 0 0 0 2 3 (by omega) (by decide)
    simpa [len,p0] using f
  have r1 : mountainParent (expandY p 1).values 1 5 = some 3 := by
    rw [ordinary_low a (by omega) (by rw [e]; simp)]
    have f := frozenParent_at p ∅ 1 0 0 2 3 (by omega) (by decide)
    simpa [len,p1] using f
  have pos : 5 < (expandY p 1).values.length := by rw [e]; simp
  have w0 := row_rec (expandY p 1) 0 pos
  have w1 := row_rec (expandY p 1) 1 pos
  have good : mountainParent (expandY p 1).values 0 3 = some 0 := by
    apply Gap.initial (by decide) (by rw [e]; change 1 < k-1; omega)
    intro j lo hi
    rw [e]; rcases (show j=1 ∨ j=2 by omega) with rfl|rfl <;> simp; omega
  have w3 := (root_column (by omega : 3 < (expandY p 1).values.length) good
    (show V (expandY p 1) 0 3 = k-1 by rw [V,e];rfl) (by omega : 1+2 ≤ k-1)).1
  rw [r0,Option.map_some,Option.getD_some] at w0
  rw [r1,Option.map_some,Option.getD_some,w3] at w1
  have g : 0 < V (expandY p 1) 2 5 := LocalFreeze.pos _ _ pos
  rw [show V (expandY p 1) 0 5 = z by rw [V,e];rfl,
    show V (expandY p 1) 0 4 = Gap.b k by rw [V,e];rfl] at w0
  simp only [Nat.reduceAdd] at w1 w0
  exact ⟨z,by omega,e⟩

theorem support (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ t x, t.values = trunk k ∧ Put t (body k) x ∧
      rank p ≤ Normalization.rank t ∧ TransGen YStep x p := by
  obtain ⟨z,l,e⟩ := extra hk hp
  have a : Below expandY p ([1,k,k+2,k-1,Gap.b k] ++ [z]) := ⟨_,e,path_expand _ _ _⟩
  have a' : Below expandY p ([1,k,k+2,k-1] ++ [Gap.b k] ++ [Gap.b k+3] ++ [Gap.b k+1]) :=
    a.pair ordinary ordinary_two (by omega : 0 < Gap.b k+1) (by omega) (by omega)
  obtain ⟨x,hx,d⟩ := again ordinary_agrees a' (by simp) 2
  have e' : x.values = trunk k ++ body k := hx
  let t := x.take 8
  have ht : t.values = trunk k := by change x.values.take 8 = _; rw [e'];rfl
  let s : Expr := ⟨Gap.S k 2,Gap.legalS le_rfl (by omega)⟩
  have hs : s.values = Gap.S k 2 := rfl
  have es := (Gap.strict_rank le_rfl (by omega) hp hs).1
  have path : Path expandY s t := by
    have b' : Below expandY t ([1,k,k+2,k-1,Gap.b k] ++ [Gap.b k+3]) :=
      ⟨t.take 6,by change t.values.take 6 = _; rw [ht];rfl,ordinary.path_prefix (List.take_prefix ..)⟩
    have hi := Gap.b_gt (by omega : 2 ≤ k)
    obtain ⟨v,ev,pv⟩ := b'.pair ordinary ordinary_two (by omega : 0 < Gap.b k) (by omega : Gap.b k ≤ Gap.b k+2) (by omega)
    rwa [show v = s from Expr.ext ev] at pv
  exact ⟨t,x,ht,by rw [Put,ht,e'],es.trans (path_le path),
    (path_cases d).resolve_left (by intro eq; rw [eq,hp] at e'; exact (by decide : (4:Nat) ≠ 10) (congrArg List.length e'))⟩

end ZeroY.IBMS.Seven
