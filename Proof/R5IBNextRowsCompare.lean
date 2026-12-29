import R5IBNextRowsPay

/-! 差 2 的有限叶列可共用一个严格低于左端普通秩的普通界。 -/
namespace ZeroY.IBMS.Next
open Tree Price RankBridge StrictPath More Lift Relation
set_option autoImplicit false
variable {p s x y X Y z : Expr} {k j : Nat}

theorem row_compare (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (hs : Base s)
    (base : rank p ≤ Normalization.rank s) (b : RowPair k p s X Y) (gi : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  induction Y using (InvImage.wf Normalization.rank Ordinal.lt_wf).induction generalizing X with
  | h Y ih =>
    obtain ⟨l,r,o,a⟩ := b
    cases a with
    | nil => exact base
    | @snoc x y _ _ l r o q t j prev left right tags reach link =>
      by_cases e : q.values = []
      · have f := empty_right tags e
        have le : Put x (stem 4 j) X := by simpa [row,shift,e] using left
        have re : Put y (wing k j) Y := by simpa [shift,f] using right
        cases j with
        | succ j => exact pay_leaf hk hp hs prev le re link gi (fun _ B lt => ih B lt)
        | zero =>
          have ex : Put x [4] X := le
          have ey : Put y (crown k) Y := by simpa [wing] using re
          have lt : Normalization.rank y < Normalization.rank Y := by
            apply ordinary.rank_lt_path
            apply (path_cases (ordinary.path_prefix (Put_pre ey))).resolve_left
            intro bad
            have len := congrArg List.length (show Y.values = _ from ey)
            rw [← bad,List.length_append,crown,List.length_append,List.length_singleton] at len; omega
          have gx : IGenerated x := by rw [← zero_put ex,← I_zero]; exact .expand gi _
          have cmp := ih y lt ⟨_,_,_,prev⟩ gx
          have hy := (prev.bases (high_base (by omega) hp) hs).2
          obtain ⟨v,hv,pa⟩ := prev.cover hk hy ey
          exact (prev.bare hk hp hs cmp ex gi hv).trans (path_le pa)
      apply by_children
      intro m
      obtain ⟨v,b',lt⟩ := prev.paid hk left right tags reach link e m
      exact lt_of_le_of_lt (ih _ lt b' (.expand gi _)) lt

theorem crown_six (hk : 5 ≤ k) (hx : Put s (entry k) x) : Below expandY x (s.values ++ (crown k ++ [6])) := by
  have b : Below expandY x ((s.values ++ [3,k+3]) ++ [k+6]) := ⟨x,by simpa [Put,entry] using hx,.refl⟩
  have c := b.pair ordinary ordinary_two (by omega : 0 < k+3+1) (by omega : k+3+1 ≤ k+5) (by omega)
  have d : Below expandY x ((s.values ++ [3]) ++ [k+3] ++ [k+5] ++ [k+3+1]) := by simpa using c
  have e : Below expandY x ((s.values ++ head k) ++ [k+5]) := by
    simpa [head] using again ordinary_agrees d (by simp) 1
  have v : Below expandY x (s.values ++ crown k ++ [6]) := by
    simpa [crown] using e.pair ordinary ordinary_two (by decide : 0 < 6) (by decide : 6 ≤ 8) (by omega)
  simpa using v

theorem wings (hk : 5 ≤ k) (h : Put s (entry k) z) (j : Nat) : Below expandY z (s.values ++ wing k j) := by
  have f := crown_six hk h
  cases j with
  | zero =>
    apply f.prefix ordinary
    exact ⟨[6],by simp [wing]⟩
  | succ j =>
    have b : Below expandY z (s.values ++ crown k ++ [5] ++ [] ++ [5+1]) := by
      have e : Below expandY z (s.values ++ [3] ++ [k+3,k+5,k+3,8] ++ [5+1]) := by
        simpa [crown,head] using f
      simpa [crown,head] using rise ordinary ordinary_two e (by decide) (by simp;omega)
    simpa [wing,singles,List.replicate_succ] using again ordinary_agrees b (by simp) j

theorem uniform_rows (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, TransGen YStep z p ∧ ∀ j X, Put p (stem 4 j) X → IGenerated X → rank X ≤ Normalization.rank z := by
  obtain ⟨s,z,hs,cmp,hz,path⟩ := witness (by omega) hp
  refine ⟨z,path,?_⟩
  intro j X hx gi
  obtain ⟨y,hy,d⟩ := wings hk hz j
  have a : Put p (row 4 j Expr.empty) X := by simpa [row,shift,Expr.empty] using hx
  have b : Put s (wing k j ++ shift 3 Expr.empty) y := by simpa [Put,shift,Expr.empty] using hy
  have pair : RowPair k p s X y :=
    ⟨_,_,_,.snoc .nil a b empty_pair (ordinary.path_prefix List.nil_prefix) (by simp [followsRow])⟩
  exact (row_compare hk hp hs cmp pair gi).trans (path_le d)

end ZeroY.IBMS.Next
