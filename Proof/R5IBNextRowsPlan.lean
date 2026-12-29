import R5IBNextRowsMirror

/-! 同一叶数靠标签下降，多一片叶便可写入任意一个底串的普通后裔。 -/
namespace ZeroY.IBMS.Next
open Tree Price RankBridge StrictPath More Lift Relation
set_option autoImplicit false
variable {p s x y X Y z u v q t T U : Expr} {k j i : Nat} {o : Option (Nat × Expr)} {l r w : Sequence}

theorem row_step (b : Below expandY X (w ++ row 7 j u)) (lt : TransGen YStep t u) (n : Nat) :
    Below expandY X (w ++ repeatSeq (row 7 j t) (n+1)) := by
  obtain ⟨a,pa,ea,eq⟩ := before_one (ordinary.rank_lt_path lt)
  have same : expandY a 0 = t := unique_rank ((path_expand _ _ 0).trans pa) lt.to_reflTransGen eq.symm
  obtain ⟨x,hx,px⟩ := b
  rw [row,← List.append_assoc] at hx
  let v := x.take (w ++ stem 7 j).length
  have hv : v.values = w ++ stem 7 j := by change x.values.take _ = _;rw [hx,List.take_left]
  let z := v.take w.length
  have hz : z.values = w := by change v.values.take _ = _;rw [hv,List.take_left]
  have at7 : Anchor v 7 := ⟨_,row_at (j:=j) (x:=z) (by rw [Put,hz,hv])⟩
  obtain ⟨d,hd⟩ := put_exists at7 a
  have path := lift_down at7 (x:=x) (q:=u) (by rw [Put,hv,hx]) hd pa
  have ed : d.values = w ++ [7] ++ (List.replicate j 9 ++ shift 7 t) ++ [7+1] := by
    rw [show d.values = _ from hd,hv,shift,ea,same];simp [shift,stem]
  have pos : ∀ c ∈ List.replicate j 9 ++ shift 7 t, 7 < c := by
    intro c h
    rcases List.mem_append.mp h with h|h
    · simp [List.mem_replicate] at h;omega
    exact shift_gt h
  rw [repeat_pre]
  exact ⟨expandY d n,by simpa [row,stem,repeatSeq] using (repeat_expand ed pos n).1,
    (path_expand _ _ _).trans (path.trans px)⟩

theorem Rows.right_sevens (b : Rows k p s x y l r o) : ∀ c ∈ r, 7 ≤ c := by
  induction b with
  | nil => simp
  | snoc _ _ _ _ _ _ ih =>
    intro c h;exact (List.mem_append.mp h).elim (ih c) (row_floor _ _ _ c)

theorem spend_nine (hk : 5 ≤ k) (hs : Base z) (hi : ∀ c ∈ r, 7 ≤ c)
    (b : Below expandY X (z.values ++ head k ++ r ++ stem 7 (j+1))) (reach : Down t z) (n : Nat) :
    Below expandY X (z.values ++ head k ++ r ++ repeatSeq (row 7 j t) (n+1)) := by
  rw [stem_step,← List.append_assoc] at b
  obtain ⟨v,hv,path⟩ := b
  have hv' : Put z (([3] ++ ([k+3,k+5,k+3] ++ r) ++ [7] ++ List.replicate j 9) ++ [9]) v := by
    simpa [Put,head,stem] using hv
  obtain ⟨g,hg,gv⟩ := split_put hv'
  obtain ⟨u,hu,ug⟩ := split_put hg
  obtain ⟨y,hy,yu⟩ := split_put hu
  obtain ⟨a,ha,ay⟩ := split_put hy
  have st : Stem a 3 z.values.length := (stem_base hs).extend le_rfl (fun _ => rfl) (l:=[]) (by simp) (by simp) ha
  have hi' : ∀ c ∈ [k+3,k+5,k+3] ++ r, 7 ≤ c := by
    intro c cc
    rcases List.mem_append.mp cc with h|h
    · simp at h;omega
    exact hi _ h
  have st' := st.extend (by decide : 3+2 ≤ 7) (by omega) ay hi' yu
  have room := st'.room ug (by simp [List.mem_replicate]) gv
  have ee := (room.2 0).1
  rw [zero_put gv] at ee
  have lt : TransGen YStep z g := (path_cases (ordinary.path_prefix (Put_pre hg))).resolve_left (by
    intro e
    have h := congrArg List.length (show g.values = _ from hg)
    rw [← e] at h;simp at h)
  have lt' : TransGen YStep t g := by
    rcases path_cases reach with rfl|e
    · exact lt
    exact e.trans lt
  apply row_step (u:=g) _ lt' n
  exact ⟨expandY v 1,by rw [show (expandY v 1).values = _ from ee,show g.values = _ from hg];simp [row,stem,head],
    (path_expand _ _ _).trans path⟩

theorem Rows.plan (hk : 5 ≤ k) (hs : Base z) (e : Put z (crown k) X)
    (b : Rows k p s x y l r o) (before : y.values <+: z.values) (link : followsRow o j t)
    (reach : Down t z) (n : Nat) :
    Below expandY X (z.values ++ head k ++ r ++ repeatSeq (row 7 j t) (n+1)) := by
  induction b generalizing j t n with
  | nil =>
    apply spend_nine hk hs (by simp) _ reach n
    have ten : Below expandY X (z.values ++ head k ++ [7] ++ [9] ++ [] ++ [9+1]) := by
      have b : Below expandY X (z.values ++ head k ++ [7] ++ [] ++ [9+1]) := by simpa using crown_ten hk hs e
      simpa using rise ordinary ordinary_two b (by decide) (by simp)
    have seed := ten
    have st := again ordinary_agrees seed (by simp) j
    simpa [stem,List.replicate_succ,singles] using st
  | @snoc a b x y l r o q u i prev _ right _ re old ih =>
    have step := ih ((Put_pre right).trans before) old (re.trans (ordinary.path_prefix before))
    rw [← List.append_assoc (z.values ++ head k)]
    rcases link i u rfl with h|⟨rfl,same⟩
    · rw [List.append_assoc (z.values ++ head k) r (row 7 i u)]
      apply spend_nine hk hs (r:=r ++ row 7 i u) _ _ reach n
      · intro c hc
        exact (List.mem_append.mp hc).elim (prev.right_sevens c) (row_floor _ _ _ c)
      · obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le h
        apply (step 1).prefix ordinary
        rw [repeat_pre,show repeatSeq (row 7 i u) 1 = row 7 i u by simp [repeatSeq],
          ← List.append_assoc,← List.append_assoc (z.values ++ head k ++ r)]
        refine ⟨List.replicate d 9 ++ shift 7 u,?_⟩
        simp [he,row,stem,List.replicate_add]
    · rcases path_cases same with rfl|path
      · rw [List.append_assoc,← repeat_pre];exact step _
      · apply row_step _ path n
        simpa [repeatSeq,List.range_succ] using step 1

theorem Rows.cover (hk : 5 ≤ k) (hs : Base y) (b : Rows k p s x y l r o) (h : Put y (crown k) Y) :
    Below expandY Y (y.values ++ (head k ++ r ++ [7])) := by
  have link : followsRow o 0 Expr.empty := by
    intro i _ _
    cases i with
    | zero => exact .inr ⟨rfl,ordinary.path_prefix List.nil_prefix⟩
    | succ i => exact .inl (by omega)
  have cost := b.plan hk hs h (List.prefix_refl _) link (ordinary.path_prefix List.nil_prefix) 0
  simpa [repeatSeq,row,stem,shift,Expr.empty] using cost

end ZeroY.IBMS.Next
