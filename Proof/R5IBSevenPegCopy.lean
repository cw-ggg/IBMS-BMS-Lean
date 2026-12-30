import R5IBSevenPeg

/-! 截口位于平移段内部时，所有正活动行的普通展开随平移对应。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More LocalFreeze
set_option autoImplicit false
variable {X Y A B : Expr} {a b i j n m c w h k t r d u v : Nat} {l : Sequence}

theorem Sprig.site (f : Sprig A X a i l) (g : Sprig B Y b j l)
    (s : Inside X h (A.values.length+c) w) : Inside Y h (B.values.length+c) w := by
  have lx := f.len
  have ly := g.len
  have ex := s.endpos
  refine ⟨(site_iff_unitDifference ..).mpr ?_,s.pos,by omega⟩
  have e : Joint A.values.length B.values.length l.length (X.values.length-1) (Y.values.length-1) :=
    .inr ⟨c+w,by omega,by omega,by omega⟩
  have d : Joint A.values.length B.values.length l.length (A.values.length+c) (B.values.length+c) :=
    .inr ⟨c,by omega,rfl,rfl⟩
  obtain ⟨z,ez⟩ := (site_iff_unitDifference ..).mp s.site
  have hr := s.pos
  have t := f.rows g (h-1)
  rw [Nat.sub_add_cancel hr] at t
  rcases t.2 e with ⟨f',_⟩|⟨u,v,fu,gv,rel⟩
  · cases f'.symm.trans z
  obtain rfl := Option.some.inj (fu.symm.trans z)
  have hA := f.stem.base.1
  have ve : v = B.values.length+c := by
    rcases rel with ⟨r,_⟩|⟨k,_,u,y⟩ <;> omega
  subst v
  refine ⟨gv,?_⟩
  change V Y.values h (Y.values.length-1) - V Y.values h (B.values.length+c) = 1
  rw [← t.1 e,← t.1 d]
  exact ez

theorem Sprig.edge (f : Sprig A X a i l) (g : Sprig B Y b j l) (hd : d < l.length) (hr : 0 < r) :
    Linked A.values.length B.values.length (P X.values r (A.values.length+d)) (P Y.values r (B.values.length+d)) := by
  have t := (f.rows g (r-1)).2
  rw [Nat.sub_add_cancel hr] at t
  refine ⟨?_,f.stem.base.1,g.stem.base.1⟩
  rcases t (show Joint _ _ _ (A.values.length+d) (B.values.length+d) from .inr ⟨d,hd,rfl,rfl⟩) with
      h|⟨u,v,pu,pv,⟨rfl,rfl⟩|⟨z,_,rfl,rfl⟩⟩
  · exact .inl h
  · exact .inr (.inl ⟨pu,pv⟩)
  exact .inr (.inr ⟨z,pu,pv⟩)

theorem Sprig.newParent (f : Sprig A X a i l) (g : Sprig B Y b j l)
    (s : Inside X h (A.values.length+c) w) (hd : c+w ≤ d) (bd : d < c+w+(m+1)*w) (hr : r < h) :
    let p := P (expandY X (m+1)).values r (A.values.length+d)
    let q := P (expandY Y (m+1)).values r (B.values.length+d)
    Linked A.values.length B.values.length p q ∧ (r = 0 → ∃ t, p=some (A.values.length+t) ∧ q=some (B.values.length+t)) := by
  have sy := f.site g s
  have e := s.endpos
  have lx := f.len
  obtain ⟨k,t,hk,ht,rfl⟩ := offset s.width hd bd
  dsimp only
  simp only [← Nat.add_assoc]
  rw [s.fp hk ht hr,sy.fp hk ht hr]
  let z := if t=0 then w else t
  have hw := s.width
  have lo : 0 < z := by unfold z;split <;> omega
  have hi : z ≤ w := by unfold z;split <;> omega
  rcases Nat.eq_zero_or_pos r with rfl|pos
  · obtain ⟨u,p,hu⟩ := s.bot lo hi
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : A.values.length ≤ u)
    have q := f.internal (u:=v) g (by omega : c+z < l.length) (by rw [← Nat.add_assoc];exact p)
    rw [← Nat.add_assoc] at q
    let e' := (if t=0 then k else k+1)*w
    have eq : ∃ d,
        (P X.values 0 (A.values.length+c+z)).map (place (A.values.length+c) e') = some (A.values.length+d) ∧
        (P Y.values 0 (B.values.length+c+z)).map (place (B.values.length+c) e') = some (B.values.length+d) := by
      refine ⟨v+e',?_⟩
      rw [p,q]; simp [place,show ¬ v < c by omega,Nat.add_assoc]
    exact ⟨⟨.inr (.inr eq),f.stem.base.1,g.stem.base.1⟩,fun _ => eq⟩
  have u := f.edge g (by omega : c+z < l.length) pos
  simp only [← Nat.add_assoc] at u
  exact ⟨u.place c _,by omega⟩

theorem Sprig.firstRow (f : Sprig A X a i l) (g : Sprig B Y b j l)
    (s : Inside X h (A.values.length+c) w) (hr : r ≤ h) (pr : 0 < r)
    (bd : d < c+w+(m+1)*w) :
    V (expandY X (m+1)).values r (A.values.length+d) = V (expandY Y (m+1)).values r (B.values.length+d) := by
  have sy := f.site g s
  have e := s.endpos
  have lx := f.len
  have old (r : Nat) (p : 0 < r) (u : Nat) (hu : u < c+w) :
      V (expandY X (m+1)).values r (A.values.length+u) = V (expandY Y (m+1)).values r (B.values.length+u) := by
    have h0 : Joint A.values.length B.values.length l.length (A.values.length+u) (B.values.length+u) := .inr ⟨u,by omega,rfl,rfl⟩
    rw [(s.old _ _ (by omega : A.values.length+u < A.values.length+c+w)).1,
      (sy.old _ _ (by omega : B.values.length+u < B.values.length+c+w)).1]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne';exact (f.rows g r).1 h0
  induction hr using Nat.decreasingInduction generalizing d with
  | self =>
    rcases lt_or_ge d (c+w) with lt|ge
    · exact old h pr _ lt
    obtain ⟨k,t,hk,ht,rfl⟩ := offset s.width ge bd
    simp only [← Nat.add_assoc]
    rw [s.top hk ht,sy.top hk ht,Nat.add_assoc,Nat.add_assoc B.values.length]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pr.ne'
    exact (f.rows g r).1 (.inr ⟨c+t,by omega,rfl,rfl⟩)
  | of_succ r hr ih =>
    induction d using Nat.strong_induction_on with
    | h d inner =>
      rcases lt_or_ge d (c+w) with lt|ge
      · exact old r pr _ lt
      have hx : A.values.length+d < (expandY X (m+1)).values.length := by rw [s.len];omega
      have hy : B.values.length+d < (expandY Y (m+1)).values.length := by rw [sy.len];omega
      have eu := ih (by omega) bd
      change StrictPath.V _ _ _ = StrictPath.V _ _ _ at eu ⊢
      rw [StrictPath.row_rec _ r hx,StrictPath.row_rec _ r hy,eu]
      rcases (f.newParent g s ge bd hr).1.rel with ⟨x,y⟩|⟨x,y⟩|⟨t,x,y⟩ <;> unfold P at x y
      · rw [x,y];rfl
      · rw [x,y,Option.map_some,Option.map_some,StrictPath.V_zero _ _ (by omega),StrictPath.V_zero _ _ (by omega)]
      have := left _ _ x
      have t1 := inner t (by omega) (by omega)
      change StrictPath.V _ _ _ = StrictPath.V _ _ _ at t1
      rw [x,y,Option.map_some,Option.map_some,t1]

theorem Sprig.botRow (f : Sprig A X a i l) (g : Sprig B Y b j l)
    (s : Inside X h (A.values.length+c) w) (bd : d < c+w+(m+1)*w) :
    ∃ u, 0 < u ∧ V (expandY X (m+1)).values 0 (A.values.length+d) = u+a ∧
      V (expandY Y (m+1)).values 0 (B.values.length+d) = u+b := by
  have sy := f.site g s
  have e := s.endpos
  have lx := f.len
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases lt_or_ge d (c+w) with lt|ge
    · have hd : d < l.length := by omega
      exact ⟨l[d],f.low.1 _ (List.getElem_mem _),
        (s.old _ _ (by omega : A.values.length+d < A.values.length+c+w)).1.trans (f.val hd),
        (sy.old _ _ (by omega : B.values.length+d < B.values.length+c+w)).1.trans (g.val hd)⟩
    have hx : A.values.length+d < (expandY X (m+1)).values.length := by rw [s.len];omega
    have hy : B.values.length+d < (expandY Y (m+1)).values.length := by rw [sy.len];omega
    obtain ⟨t,x,y⟩ := (f.newParent g s ge bd s.pos).2 rfl
    have := left _ _ x
    obtain ⟨u,hu,uv,uy⟩ := ih t (by omega) (by omega)
    have eu := f.firstRow g s s.pos (by decide) bd
    refine ⟨V (expandY X (m+1)).values 1 (A.values.length+d)+u,by omega,?_⟩
    have ex := StrictPath.row_rec _ 0 hx
    have ey := StrictPath.row_rec _ 0 hy
    unfold P at x y
    rw [x,Option.map_some,Option.getD_some] at ex
    rw [y,Option.map_some,Option.getD_some] at ey
    change V _ 0 _ = V _ 1 _ + V _ 0 _ at ex ey
    exact ⟨by rw [ex,uv,Nat.add_assoc],by rw [ey,uy,eu,Nat.add_assoc]⟩

theorem Sprig.copy (f : Sprig A X a i l) (g : Sprig B Y b j l)
    (s : Inside X h (A.values.length+c) w) (m : Nat) :
    ∃ l', Sprig A (expandY X (m+1)) a i l' ∧ Sprig B (expandY Y (m+1)) b j l' ∧
      ∃ u, (∀ v ∈ u, 0 < v) ∧ l' = l.take (c+w) ++ u := by
  let n := c+w+(m+1)*w
  let f' (v : Nat) := V (expandY X (m+1)).values 0 (A.values.length+v) - a
  let L := (List.range n).map f'
  have lx := f.len
  have e := s.endpos
  have w0 := s.width
  have sy := f.site g s
  have f0 (t : Nat) (ht : t < n) : 0 < f' t ∧
      V (expandY X (m+1)).values 0 (A.values.length+t) = f' t+a ∧
      V (expandY Y (m+1)).values 0 (B.values.length+t) = f' t+b := by
    obtain ⟨u,pu,x,y⟩ := f.botRow g s (m:=m) ht
    unfold f';rw [x,y,Nat.add_sub_cancel];exact ⟨pu,rfl,rfl⟩
  have pre : L.take (c+w) = l.take (c+w) := by
    apply List.ext_getElem (by simp [L,n];omega)
    intro t ht _
    have td : t < c+w := by rw [List.length_take] at ht; omega
    rw [List.getElem_take,List.getElem_take,List.getElem_map,List.getElem_range];unfold f'
    rw [(s.old _ _ (by omega : A.values.length+t < A.values.length+c+w)).1,f.val (by omega),Nat.add_sub_cancel]
  have pos : ∀ v ∈ L, 0 < v := by
    intro v hv
    obtain ⟨p,lp,rfl⟩ := List.mem_map.mp hv
    exact (f0 p (List.mem_range.mp lp)).1
  have low : Low L := by
    refine ⟨pos,?_⟩
    intro v u eq
    rw [eq] at pre
    obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c+w ≠ 0)
    rw [ek] at pre
    have low := f.low
    generalize l = l0 at low pre
    cases l0 with
    | nil => simp at pre
    | cons a b =>
      simp only [List.take_succ_cons,List.cons.injEq] at pre
      exact pre.1.symm ▸ low.2 a b rfl
  have finish {Q D : Expr} (u : Nat) (pre : Q.values <+: D.values) (len : D.values.length = Q.values.length+n)
      (e : ∀ t < n, V D.values 0 (Q.values.length+t) = f' t+u) : Put Q (add u L) D := by
    have e' := List.prefix_iff_eq_take.mp pre
    apply (show D.values = Q.values ++ D.values.drop Q.values.length by
      exact (List.take_append_drop _ _).symm.trans (congrArg (· ++ D.values.drop Q.values.length) e'.symm)).trans
    apply congrArg (Q.values ++ ·)
    apply List.ext_getElem (by simp [L,add,len])
    intro t ht _
    rw [List.length_drop] at ht
    have h' := e t (by omega)
    rw [Gap.base,List.getElem?_eq_getElem (by omega),Option.getD_some] at h'
    unfold add L
    erw [List.getElem_drop,List.getElem_map,List.getElem_map,List.getElem_range]
    exact h'
  have keepPre {Q D : Expr} (p : Q.values <+: D.values) (lt : Q.values.length ≤ D.values.length-1) :
      Q.values <+: (expandY D (m+1)).values := by
    apply List.IsPrefix.trans _ (ordinary_prefix D (Nat.zero_le _))
    rw [expandY_zero,List.prefix_iff_eq_take];change _ = (D.values.take _).take _
    rw [List.take_take,Nat.min_eq_left lt];exact List.prefix_iff_eq_take.mp p
  refine ⟨L,⟨f.stem,finish a (keepPre (Put_pre f.put) (by omega)) (by rw [s.len];unfold n;omega)
    (fun t ht => (f0 t ht).2.1),low,f.size⟩,
    ⟨g.stem,finish b (keepPre (Put_pre g.put) (by rw [g.len];omega)) (by rw [sy.len];unfold n;omega)
    (fun t ht => (f0 t ht).2.2),low,g.size⟩,
    L.drop (c+w),fun _ h => pos _ (List.mem_of_mem_drop h),?_⟩
  rw [← pre,List.take_append_drop]

end ZeroY.IBMS.Seven
