import R5IBSevenDeepSource

/-! 高路径的每条边都越过 1，故不能把高节点读成祖先的末标签。 -/
namespace ZeroY.IBMS.Seven.Deep
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {p s H X Y T U A B E Z q : Expr} {a b i j y d : Nat} {l r u v f g h t w : Sequence}

def Clean (r : Sequence) (b : Nat) : Prop := ∀ {d u v}, 7 ≤ d → d < b → r = u ++ [d] ++ v →
  (∀ i ∈ v, d < i) → ∀ i ∈ v, d+2 ≤ i

theorem old (e : r ++ f = u ++ [d] ++ v) (hi : ∀ i ∈ f, d < i) :
    ∃ w, r = u ++ [d] ++ w ∧ v = w ++ f := by
  rcases List.append_eq_append_iff.mp e with ⟨g,h₁,h₂⟩|⟨g,h₁,h₂⟩
  · rcases List.eq_nil_or_concat g with rfl|⟨w,c,h⟩
    · exact ⟨[],by simpa using h₁.symm,by simpa using h₂.symm⟩
    rw [List.concat_eq_append] at h
    subst g
    have z := congrArg List.reverse h₁
    simp at z
    exact (lt_irrefl _ (hi d (by rw [h₂];simp [z.1]))).elim
  exact ⟨g,h₁,h₂⟩

theorem Clean.step (c : Clean r b) (last : b=3 ∨ ∃ t, r=t ++ [b]) (hi : ∀ i ∈ f, b+4 ≤ i) :
    Clean (r ++ f ++ [b+4]) (b+4) := by
  intro d u v lo lt e rise
  rw [List.append_assoc] at e
  obtain ⟨w,eq,rfl⟩ := old e (by simp;rintro i (j|rfl);exact lt.trans_le (hi _ j);exact lt)
  have sw : ∀ i ∈ w, d < i := fun i h => rise i (List.mem_append_left _ h)
  rcases last with e|⟨t,rfl⟩
  · omega
  have gap : d ≤ b ∧ ∀ i ∈ w, d+2 ≤ i := by
    rcases List.eq_nil_or_concat w with rfl|⟨z,j,h⟩
    · have y := congrArg List.reverse eq
      simp at y;simp [y.1]
    rw [List.concat_eq_append] at h
    subst w
    have y := congrArg List.reverse eq
    simp at y
    have db : d < b := sw _ (by simp [y.1])
    exact ⟨db.le,c lo db eq sw⟩
  intro i h
  simp at h
  rcases h with m|m|rfl
  · exact gap.2 _ m
  · have := hi _ m;omega
  omega

theorem Focus.clean (q : Focus a b l r) (h s : Sequence) :
    Clean (s ++ h ++ r) b ∧ (b=3 ∨ ∃ t, s ++ h ++ r = t ++ [b]) := by
  induction q with
  | root => exact ⟨fun {_ _ _} _ _ _ _ => by omega,.inl rfl⟩
  | step _ c ih =>
    rw [←List.append_assoc,←List.append_assoc]
    exact ⟨Clean.step ih.1 ih.2 c.high.2,.inr ⟨_,rfl⟩⟩

theorem Clean.locate (clear : Clean u a) (tag : HasTag E) (e : E.values = u ++ add a r)
    (hi : ∀ i ∈ r, 0 < i) (u' : u = l ++ [a]) :
    ∃ t d w q, 0::r = t ++ limb d w q ∧ (∀ i ∈ w, d+2 ≤ i) ∧ q.values ≠ [] := by
  obtain ⟨z,b,v,q,h,hb,hv,ne⟩ := tag
  have ba : a ≤ b := by
    by_contra! lt
    have bnd : ∀ i ∈ add a r, b+2 ≤ i := by
      intro i m;obtain ⟨i,k,rfl⟩ := List.mem_map.mp m;have := hi _ k;omega
    rw [List.append_assoc _ v] at h
    obtain ⟨w,eq,he⟩ := old (e.symm.trans h) (fun i m => by have := bnd i m;omega)
    have rise : ∀ i ∈ w, b < i := by
      intro i m
      have t : i ∈ v ++ shift b q := by rw [he];simp [m]
      rcases List.mem_append.mp t with j|j
      · have := hv _ j;omega
      exact shift_gt j
    obtain ⟨l,f⟩ := shift_first b ne
    have mem : b+1 ∈ w ++ add a r := by rw [←he,f];simp
    rcases List.mem_append.mp mem with m|m
    · have := clear hb lt eq rise _ m;omega
    have := bnd _ m;omega
  have orig : E.values = l ++ add a (0::r) := by rw [e,u'];simp [add]
  rw [List.append_assoc,List.append_assoc] at h
  have p : ∃ f, add a (0::r) = f ++ ([b] ++ (v ++ shift b q)) := by
    rcases List.append_eq_append_iff.mp (orig.symm.trans h) with ⟨f,_,eq⟩|⟨f,_,eq⟩
    · exact ⟨_,eq⟩
    cases f with
    | nil => exact ⟨[],eq.symm⟩
    | cons c f =>
      obtain ⟨_,ez⟩ := List.cons.inj eq
      change v ++ shift b q = f ++ add a (0::r) at ez
      have m : a ∈ v ++ shift b q := by rw [ez];simp [add]
      rcases List.mem_append.mp m with m|m
      · have := hv _ m;omega
      have := shift_gt m;omega
  obtain ⟨f,eq⟩ := p
  obtain ⟨t,t',h₁,_,h₂⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨d,w',rfl,rfl,h₃⟩ := List.map_eq_cons_iff.mp h₂
  change add a w' = v ++ shift (d+a) q at h₃
  obtain ⟨w,r',rfl,hw,hr⟩ := List.map_eq_append_iff.mp h₃
  have er : r' = shift d q := add_inj a (hr.trans (add_shift a d q).symm)
  subst r'
  refine ⟨t,d,w,q,h₁,?_,ne⟩
  intro i hi
  have := hv (i+a) (by rw [← hw];exact List.mem_map.mpr ⟨_,hi,rfl⟩)
  omega

theorem strip (big : ∀ i ∈ l, 4 ≤ i) (e : l ++ r = w ++ shift 0 q) (ne : q.values ≠ []) :
    ∃ v, w = l ++ v ∧ r = v ++ shift 0 q := by
  rcases List.append_eq_append_iff.mp e with ⟨f,ef,eg⟩|⟨f,ef,eg⟩
  · exact ⟨_,ef,eg⟩
  cases f with
  | nil => exact ⟨[],by simpa using ef.symm,eg.symm⟩
  | cons c f =>
    have h : c ∈ l := by rw [ef];simp
    obtain ⟨u,eq⟩ := shift_first 0 ne
    have eq' := (List.cons.inj (eq.symm.trans eg)).1
    have := big c h;omega

theorem inside (big : ∀ i ∈ l, 4 ≤ i) (e : l ++ r = t ++ limb d w q) (lo : Low r) (nr : r ≠ [])
    (hi : ∀ i ∈ w, d+2 ≤ i) : ∃ v, t = l ++ v ∧ r = v ++ limb d w q := by
  rcases List.append_eq_append_iff.mp e with ⟨f,ef,eg⟩|⟨f,ef,eg⟩
  · exact ⟨_,ef,eg⟩
  cases f with
  | nil => exact ⟨[],by simpa using ef.symm,eg.symm⟩
  | cons c f =>
    have h : c ∈ l := by rw [ef];simp
    have ec : d = c ∧ w ++ shift d q = f ++ r := List.cons.inj eg
    have := big c h
    cases r with
    | nil => contradiction
    | cons i r =>
      have low := lo.2 i r rfl
      have m : i ∈ w ++ shift d q := by rw [ec.2];simp
      rcases List.mem_append.mp m with a|a
      · have := hi i a;omega
      have := shift_gt a;omega

theorem top_tag (eq : Put p (l ++ branch a f (w ++ shift 0 q)) X)
    (hi : ∀ i ∈ w, 2 ≤ i) (gap : ∀ i ∈ f, a+2 ≤ i) (ne : q.values ≠ []) (m : Nat) :
    (I X m).values = p.values ++ (l ++ Next.repeatSeq (branch a f (w ++ shift 0 (I q m)))
      (if expansionSite q.values = none then m+1 else 1)) := by
  have e : X.values = (p.values ++ l) ++ limb a (f ++ add a w) q := by
    rw [show X.values = _ from eq,branch,add_join,add_shift];simp [limb]
  have t : ∀ i ∈ f ++ add a w, a+2 ≤ i := by
    intro i h;rcases List.mem_append.mp h with r|r
    · exact gap _ r
    obtain ⟨n,l,rfl⟩ := List.mem_map.mp r
    have := hi n l;omega
  rw [tagged_expansion e t ne,branch,add_join,add_shift];simp [limb]

theorem focus_clear (q : Focus a b l r) (c : Wood a b u f) (s : Sequence) :
    Clean (s ++ (r ++ f) ++ [b+4]) (b+4) := by
  have y := (q.step c).clean [] s
  simp only [List.append_nil,List.append_assoc] at y ⊢; exact @y.1

theorem no_tag (z : Focus a b l r) (c : Wood a b u f) (e : Put H (r ++ f ++ [b+4]) E) : ¬ HasTag E := by
  intro tag
  have eq : E.values = H.values ++ (r ++ f) ++ [b+4] ++ add (b+4) [] := by simpa [Put,add] using e
  obtain ⟨t,d,w,q,h,_,ne⟩ := Clean.locate (focus_clear z c _) tag eq (by simp) rfl
  have := List.length_pos_iff.mpr ne
  have lh := congrArg List.length h
  simp [limb,shift] at lh;omega

theorem tags (z : Focus a b l r) (c : Wood a b u f) (k : Wood (a+3) (b+4) w g)
    (lo : Low v) (nv : v ≠ []) (tag : HasTag E)
    (x : Put p (l ++ u ++ branch (a+3) w v) X) (e : Put H (r ++ f ++ branch (b+4) g v) E)
    (m : Nat) : ∃ l' r', Wood 1 3 l' r' ∧ Put p l' (I X m) ∧ Put H r' (I E m) := by
  let s := g.map (·-(b+4))
  have big : ∀ i ∈ s, 4 ≤ i := by
    intro i j;obtain ⟨t,h,rfl⟩ := List.mem_map.mp j;have := k.high.2 t h;omega
  have eg : add (b+4) s = g := by
    simp only [s,add,List.map_map,Function.comp_def]
    exact (List.map_congr_left (g:=id) (fun i j => Nat.sub_add_cancel (show b+4 ≤ i by have := k.high.2 i j;omega))).trans (List.map_id g)
  have eh : E.values = H.values ++ (r ++ f) ++ [b+4] ++ add (b+4) (s ++ v) := by
    rw [show E.values = _ from e,branch,add_join,eg];simp
  obtain ⟨t,d,y,q,eq,hi,ne⟩ := Clean.locate (focus_clear z c _) tag eh
    (by intro i j;rcases List.mem_append.mp j with t|t;have := big i t;omega;exact lo.1 i t) rfl
  cases t with
  | nil =>
    obtain ⟨rfl,h⟩ : 0 = d ∧ s ++ v = y ++ shift d q := List.cons.inj eq
    obtain ⟨u,rfl,rfl⟩ := strip big h ne
    have hu : ∀ i ∈ u, 2 ≤ i := fun _ h => hi _ (List.mem_append_right _ h)
    exact ⟨_,_,z.repeat c k (lo.pre.tag _ (d:=0) (by simp)) _,
      top_tag x hu (by intro i h;have := k.high.1 i h;omega) ne m,
      top_tag e hu (by intro i h;have := k.high.2 i h;omega) ne m⟩
  | cons i t =>
    obtain ⟨rfl,h⟩ : 0 = i ∧ s ++ v = t ++ limb d y q := List.cons.inj eq
    obtain ⟨u,_,rfl⟩ := inside big h lo nv hi
    obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (show
      (if expansionSite q.values = none then m+1 else 1) ≠ 0 by split <;> omega)
    rw [Put,branch,← List.append_assoc,←List.append_assoc] at x e
    refine ⟨_,_,z.put c k (Layers.inner_low lo (I q m) n),?_,?_⟩
    · rw [Put,tagged_shift x hi ne,en,branch];simp only [List.append_assoc]
    rw [Put,tagged_shift e hi ne,en,branch];simp only [List.append_assoc]

end ZeroY.IBMS.Seven.Deep
