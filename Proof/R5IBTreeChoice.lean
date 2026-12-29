import R5IBTreeVerify

/-! 真实选择器与标签内展开交换，覆盖祖先证书、普通来源路径证书。 -/
namespace ZeroY.IBMS.Tree
open StrictPath
set_option autoImplicit false
variable {p x q : Expr} {a i j h y r n : Nat} {F G : Freeze}

def moveSet (n : Nat) (F : Freeze) : Freeze := F.image (fun e => (e.1,n+e.2))

theorem moves_set (n : Nat) (F : Freeze) : Moves n F (moveSet n F) := by
  intro r j
  constructor
  · intro e
    obtain ⟨⟨s,k⟩,h,eq⟩ := Finset.mem_image.mp e
    simp only [Prod.mk.injEq,Nat.add_right_inj] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact h
  · intro e; exact Finset.mem_image.mpr ⟨_,e,rfl⟩

theorem accepted_set (hp : Dock p a i) (hx : Put p (shift a q) x)
    (hs : expansionSite q.values = some (h,y)) {m : Nat} (hg : Accepted x m G) :
    ∃ F, G = moveSet p.values.length F := by
  let F := G.image (fun e => (e.1,e.2-p.values.length))
  have lo : ∀ e ∈ G, p.values.length ≤ e.2 := by
    intro e hmem
    obtain ⟨u,v,es,_,_,hl,_⟩ := hg.allowed hmem
    rw [put_site hp hx hs] at es
    cases es
    omega
  have eq (e : Nat × Nat) (he : e ∈ G) : (e.1,p.values.length+(e.2-p.values.length)) = e := by
    rw [Nat.add_sub_of_le (lo e he)]
  refine ⟨F,Finset.ext (fun e => ⟨fun he => ?_,fun he => ?_⟩)⟩
  · exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨_,he,rfl⟩,eq e he⟩
  · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hf
    rw [eq d hd]; exact hd

private theorem accepted_at (hs : expansionSite q.values = some (h,y)) (F : Freeze) (m : Nat) :
    Accepted q (m+1) F ↔ F = ∅ ∨ ((∀ e ∈ F, Candidate q e.1 e.2) ∧ VerifySource q F h y ∧
      (Subgraph (frozen q F (m+1)) (expandY q (m+1)) ∨ OrdinarySourcePath q (source q F y))) := by
  unfold Accepted
  apply or_congr_right
  constructor
  · rintro ⟨_,hc,u,v,es,hv,hg|⟨hw,_⟩⟩ <;> rw [hs] at es <;> cases es
    · exact ⟨hc,hv,.inl hg⟩
    · exact ⟨hc,hv,.inr hw⟩
  · rintro ⟨hc,hv,hw⟩
    refine ⟨Nat.succ_pos _,hc,h,y,hs,hv,hw.imp_right ?_⟩
    exact fun e => ⟨e,(hv.identity hs m).symm⟩

theorem put_accepted (hp : Dock p a i) (hx : Put p (shift a q) x)
    (hs : expansionSite q.values = some (h,y)) (F : Freeze) (m : Nat) :
    Accepted x (m+1) (moveSet p.values.length F) ↔ Accepted q (m+1) F := by
  have hf := moves_set p.values.length F
  have cand : (∀ e ∈ moveSet p.values.length F, Candidate x e.1 e.2) ↔ ∀ e ∈ F, Candidate q e.1 e.2 := by
    constructor
    · intro e d hd
      exact (put_candidate hp hx hs).mp (e (d.1,p.values.length+d.2) ((hf _ _).mpr hd))
    · intro e d hd
      obtain ⟨f,hf',rfl⟩ := Finset.mem_image.mp hd
      exact (put_candidate hp hx hs).mpr (e f hf')
  rw [accepted_at (put_site hp hx hs),accepted_at hs,cand,put_verify hp hx hs hf,
    put_subgraph hp (put_frozen hp hx hs hf (m+1)) (put_expand hp hx hs (m+1)),
    put_strict hp hx (put_source hp hx hs hf)]
  simp [moveSet]

theorem put_I {p q x : Expr} {a i h y : Nat} (hp : Dock p a i) (hx : Put p (shift a q) x)
    (hs : expansionSite q.values = some (h,y)) (m : Nat) : Put p (shift a (I q m)) (I x m) := by
  cases m with
  | zero => rw [I_zero,I_zero]; exact put_expand hp hx hs 0
  | succ m =>
    obtain ⟨F,he⟩ := accepted_set hp hx hs (selected_accepted x (m+1))
    have hf := selected_accepted x (m+1)
    rw [he] at hf
    have minq := I_min ((put_accepted hp hx hs F m).mp hf)
    have minx := I_min ((put_accepted hp hx hs _ m).mpr (selected_accepted q (m+1)))
    have left : Put p (shift a (frozen q F (m+1))) (I x (m+1)) := by
      rw [I,he]; exact put_frozen hp hx hs (moves_set _ _) _
    have right : Put p (shift a (I q (m+1))) (frozen x (moveSet p.values.length (selected q (m+1))) (m+1)) :=
      put_frozen hp hx hs (moves_set _ _) _
    rcases lt_or_eq_of_le minq with lt|eq
    · have bad := put_lt right left ((exprLt_iff_values_lt _ _).mpr lt)
      exact False.elim (not_lt.mpr minx ((exprLt_iff_values_lt _ _).mp bad))
    · rw [Expr.ext eq]; exact left

theorem lift_I (hp : Anchor p a) (hx : Put p (shift a q) x) (h : q.values.getLast? ≠ some 1)
    (hne : q.values ≠ []) (m : Nat) : Put p (shift a (I q m)) (I x m) := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨_,_,hs⟩ := last_site q h hne
  exact put_I (.inl hi : Dock p a i) hx hs m

theorem join_I (hx : Put p q.values x) (hne : q.values ≠ []) (m : Nat) :
    Put p (I q m).values (I x m) := by
  by_cases h : q.values.getLast? = some 1
  · have h' : x.values.getLast? = some 1 := by unfold Put at hx; rw [hx,List.getLast?_append,h]; rfl
    rw [I_eq_of_site_le_one (s:=x) (by simp [last_one_none h']),
      I_eq_of_site_le_one (s:=q) (by simp [last_one_none h])]
    exact join_expand hx hne m
  · obtain ⟨_,_,hs⟩ := last_site q h hne
    have hp : Dock p 0 p.values.length := .inr ⟨rfl,rfl⟩
    rw [← shift_zero (I q m)]
    exact put_I hp (by rw [shift_zero]; exact hx) hs m

end ZeroY.IBMS.Tree
