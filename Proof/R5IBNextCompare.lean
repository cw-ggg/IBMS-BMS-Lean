import R5IBNextPlan

/-! 以闭合前缀的跨系统比较为归纳假设，再添一对 4,6。 -/
namespace ZeroY.IBMS.Next
open More Tree Price Lift RankBridge StrictPath Relation
set_option autoImplicit false
variable {p s x y X Y z u v q t T U g : Expr} {k i : Nat} {l r w : Sequence} {o : Option Expr}

theorem ready_compare (hk : 5 ≤ k) (hp : Roots k i p) (hs : Base s)
    (base : rank p ≤ Normalization.rank s) (b : Paired k p s X Y) (gi : IGenerated X) :
    rank X ≤ Normalization.rank Y := by
  induction Y using (InvImage.wf Normalization.rank Ordinal.lt_wf).induction generalizing X with
  | h Y ih =>
    obtain ⟨l,r,o,a⟩ := b
    cases a with
    | nil => exact base
    | @snoc x y _ _ l r o q t prev left right tags reach link =>
      by_cases e : q.values = []
      · have f := empty_right tags e
        have ex : Put x [4] X := by simpa [tip,shift,e] using left
        have ey : Put y (crown k) Y := by simpa [shift,f] using right
        have lt : Normalization.rank y < Normalization.rank Y := by
          apply ordinary.rank_lt_path
          apply (path_cases (ordinary.path_prefix (Put_pre ey))).resolve_left
          intro bad
          have len := congrArg List.length (show Y.values = _ from ey)
          rw [← bad,List.length_append,crown,List.length_append,List.length_singleton] at len; omega
        have gx : IGenerated x := by rw [← zero_put ex,← I_zero]; exact .expand gi _
        have cmp := ih y lt ⟨_,_,_,prev⟩ gx
        have hy := (prev.bases (hp.high hk) hs).2
        obtain ⟨v,hv,pa⟩ := ready_cover (i:=i) hk hy prev ey
        exact (ready_bare hk hp hs prev cmp ex gi hv).trans (path_le pa)
      apply by_children
      intro m
      obtain ⟨v,b',lt⟩ := prev.paid hk left right tags reach link e m
      exact lt_of_le_of_lt (ih _ lt b' (.expand gi _)) lt

theorem add_pair (hk : 5 ≤ k) (hp : Roots k i p) (hs : Base s)
    (base : rank p ≤ Normalization.rank s) (hX : Put p [4,6] X) (gi : IGenerated X)
    (hY : Put s (crown k ++ [5]) Y) : rank X ≤ Normalization.rank Y := by
  obtain ⟨x,hx,ex⟩ := split_put (l:=[4]) (u:=[6]) hX
  obtain ⟨y,hy,ey⟩ := split_put hY
  have a := six_room (hp.high hk) hx ex
  have b := crown_room hk hs hy ey
  have pos := hs.1.trans_le (Put_pre hY).length_le
  have gen (m : Nat) : IGenerated (expandY X m) := (a.2 m).2 ▸ IGenerated.expand gi m
  have step {A B q t : Expr} (tag : Match q t) (u : Put x (shift 4 q) A)
      (v : Put y (shift 3 t) B) (reach : Down t B) (g : IGenerated A) :
      rank A ≤ Normalization.rank B := by
    have rel : Paired k p s A B :=
      ⟨_,_,_,.snoc .nil (put_join hx u) (put_join hy v) tag reach (by simp [follows])⟩
    exact ready_compare hk hp hs base rel g
  apply by_children
  intro m
  rw [(a.2 m).2]
  refine lt_of_le_of_lt ?_ (Normalization.rank_lt_step (expandY_step pos m))
  induction m with
  | zero =>
    refine step empty_pair ?_ ?_ (ordinary.path_prefix List.nil_prefix) (gen 0)
    · rw [zero_put ex]; simp [Put,shift,Expr.empty]
    · rw [zero_put ey]; simp [Put,shift,Expr.empty]
  | succ m ih =>
    obtain ⟨t,down,eq⟩ := at_rank ih
    obtain ⟨v,hv⟩ := put_exists b.1 t
    have path := lift_down b.1 (b.2 m).1 hv down
    have reach := lift_reach b.1 (b.2 m).1 hv down (ordinary.path_prefix (ordinary_prefix Y (Nat.le_succ m)))
    exact (step ⟨gen m,eq.symm⟩ (a.2 m).1 hv reach (gen _)).trans (path_le path)


theorem compare_pairs (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (hs : Base s)
    (base : rank p ≤ Normalization.rank s) (hx : Put p (repeatSeq [4,6] i) X) (gi : IGenerated X)
    (hy : Put s (repeatSeq (charge k) i) Y) : rank X ≤ Normalization.rank Y := by
  induction i generalizing X Y with
  | zero =>
    rwa [show X = p from Expr.ext (by simpa [Put,repeatSeq] using hx),
      show Y = s from Expr.ext (by simpa [Put,repeatSeq] using hy)]
  | succ i ih =>
    rw [repeat_step] at hx hy
    obtain ⟨x,a,b⟩ := split_put hx
    obtain ⟨y,c,d⟩ := split_put hy
    have gx : IGenerated x := by
      obtain ⟨u,e,f⟩ := split_put (l:=[4]) (u:=[6]) b
      rw [← zero_put e,← I_zero,← zero_put f,← I_zero]
      exact .expand (.expand gi _) _
    have by' : Base y := by
      apply put_base hs c
      intro j hj
      have h := repeat_mem hj
      rcases List.mem_append.mp h with r|r
      · simp [crown,head] at r;omega
      simp at r;omega
    have shape : Roots k i x := by rw [Roots,← hp];exact a
    exact add_pair hk shape by' (ih a gx c) b gi d

/-- 同一个普通真后裔可比较所有有限次重复。 -/
theorem uniform_pairs (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, TransGen YStep z p ∧ ∀ i X, Put p (repeatSeq [4,6] i) X → IGenerated X → rank X ≤ Normalization.rank z := by
  obtain ⟨s,z,hs,cmp,hz,path⟩ := witness (by omega) hp
  refine ⟨z,path,?_⟩
  intro i X hx gi
  obtain ⟨y,e,d⟩ := full_room hk hz i
  exact (compare_pairs hk hp hs cmp hx gi e).trans (path_le d)

end ZeroY.IBMS.Next
