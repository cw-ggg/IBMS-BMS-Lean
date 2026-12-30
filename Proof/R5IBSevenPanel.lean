import R5IBSevenRoute

/-! 大差子项在换底后保持同一个底行父图和活跃行上的局部证书。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {A B X Y D C E G : Expr} {a b i j c h w r d m n u : Nat} {l v t : Sequence}

theorem Hang.relocate (f : Hang A X a i l) (g : Hang B Y b j v) : ∃ E, Hang B E b j l := by
  obtain ⟨E,put⟩ := emit B g.stem.base.1 (add b l) (by
    intro _ e;obtain ⟨_,_,rfl⟩ := List.mem_map.mp e;have := g.stem.pos;omega)
  exact ⟨E,g.stem,put,f.low,g.size⟩

theorem Hang.child (f : Hang A X a i (l ++ [d])) (s : Inside X h (A.values.length+c) w) (m : Nat) :
    ∃ t, Hang A (I X (m+1)) a i t ∧ l <+: t := by
  obtain ⟨v,g,_⟩ := f.copy f s m
  let D := I X (m+1)
  have len : D.values.length = A.values.length+v.length := (I_length ..).trans g.len
  have pre : (expandY X 0).values <+: D.values := I_prefix X (Nat.zero_le _)
  have pa := (Put_pre f.drop.put).trans pre
  have par (u : Nat) (e : u < (expandY X (m+1)).values.length) :
      P D.values 0 u = P (expandY X (m+1)).values 0 u :=
    (low_change s.site (selected_accepted X (m+1)) s.pos e).resolve_right (fun z => (Nat.lt_irrefl 0) z.1)
  have high (k : Nat) (hk : k < v.length) : a < V D.values 0 (A.values.length+k) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      obtain ⟨p,e,b⟩ := g.parent hk
      have ep := (par _ (target_lt e)).trans e
      have lt : V D.values 0 p < V D.values 0 (A.values.length+k) := layerParent_some_value_lt ep
      rcases b.eq_or_lt with rfl|gt
      · exact ((pref_row pa 0 f.stem.place.1).1.trans f.stem.place.2.1).symm.trans_lt lt
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by have := f.size;omega : A.values.length ≤ p)
      have := left _ _ ep
      exact lt_trans (ih t (by omega) (by omega)) lt
  let r := D.values.drop A.values.length
  have gt (u : Nat) (hu : u ∈ r) : a < u := by
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hu
    rw [List.getElem_drop]
    have kv : k < v.length := by simpa [r,len] using hk
    have e := high k kv
    rw [Gap.base,List.getElem?_eq_getElem (by omega)] at e;exact e
  let t := r.map (· - a)
  have put : Put A (add a t) D := by
    have eq : add a t = r := by
      unfold add t;rw [List.map_map]
      exact (List.map_congr_left (g:=id) (fun _ e => Nat.sub_add_cancel (gt _ e).le)).trans (List.map_id _)
    rw [Put,eq];exact (List.take_append_drop _ _).symm.trans (congrArg (· ++ r) (List.prefix_iff_eq_take.mp pa).symm)
  have p : l <+: t := by
    rw [show D.values = _ from put,show (expandY X 0).values = _ from f.drop.put] at pre
    obtain ⟨w,pw⟩ := pre
    rw [List.append_assoc,List.append_right_inj] at pw
    obtain ⟨t₁,t₂,eq,et,_⟩ := List.map_eq_append_iff.mp pw.symm
    obtain rfl : t₁=l := add_inj a et
    exact ⟨_,eq.symm⟩
  have low : Low t := by
    refine ⟨?_,?_⟩
    · intro x hx;obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx;have := gt _ hu;omega
    intro u r q
    have keep := s.endpos
    have := s.width
    have e := f.len
    rw [List.length_append,List.length_singleton] at e
    have s : l ≠ [] := List.length_pos_iff.mp (by omega)
    have hl := f.drop.low
    rw [q] at p
    cases l with
    | nil => contradiction
    | cons y z =>
      obtain ⟨rfl,_⟩ := List.cons_prefix_cons.mp p
      exact hl.2 _ _ rfl
  exact ⟨t,⟨f.stem,put,low,f.size⟩,p⟩

def offsetMap (n m u : Nat) := if u = 0 then 0 else m+(u-n)

theorem offsetMap.ext (h : Joint n m d i j) (pos : 0 < n) : j = offsetMap n m i := by
  rcases h with ⟨rfl,rfl⟩|⟨_,_,rfl,rfl⟩ <;> simp [offsetMap];omega

theorem Hang.edge_eq (f : Hang A X a i l) (g : Hang B Y b j l) (hd : d < l.length) (hr : 0 < r) :
    P Y.values r (B.values.length+d) =
      (P X.values r (A.values.length+d)).map (offsetMap A.values.length B.values.length) := by
  have pos := f.stem.base.1
  rcases (f.edge g hd hr).rel with ⟨x,y⟩|⟨x,y⟩|⟨z,x,y⟩ <;> rw [x,y] <;> simp [offsetMap,List.length_pos_iff.mp pos]

theorem Hang.val_eq (f : Hang A X a i l) (g : Hang B Y b j l) (hd : d < l.length) (hr : 0 < r) :
    V X.values r (A.values.length+d) = V Y.values r (B.values.length+d) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact (f.rows g t).1 (.inr ⟨d,hd,rfl,rfl⟩)

structure Square (A B C D E G : Expr) (a b i j : Nat) (l v : Sequence) : Prop where
  old : Hang A C a i l
  new : Hang A D a i v
  other : Hang B G b j l
  lift : Hang B E b j v
  len : v.length = l.length
  base : ∀ j, j < C.values.length → P D.values 0 j = P C.values 0 j

namespace Square
variable (f : Square A B C D E G a b i j l v)
include f

theorem bottom (u : Nat) (hu : u < G.values.length) : P E.values 0 u = P G.values 0 u := by
  rcases lt_or_ge u B.values.length with lt|ge
  · exact (pref_row (Put_pre f.lift.put) 0 lt).2.trans (pref_row (Put_pre f.other.put) 0 lt).2.symm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ge
  have hv : d < l.length := by rw [f.other.len] at hu;omega
  have eq := f.base (A.values.length+d) (by rw [f.old.len];omega)
  have lt := f.old.size
  rcases f.old.base_pair f.other hv with ⟨x,y⟩|⟨k,x,y⟩ <;>
    rcases f.new.base_pair f.lift (f.len.symm ▸ hv : d < v.length) with ⟨z,w⟩|⟨t,z,w⟩ <;>
    rw [z,x,Option.some.injEq] at eq <;> rw [w,y,Option.some.injEq] <;> omega

theorem size : E.values.length = G.values.length := by rw [f.lift.len,f.other.len,f.len]

theorem graph (sub : Subgraph D C) : Subgraph E G := by
  refine ⟨f.size,?_⟩
  intro r u j par
  have hi := target_lt par
  have hu := hi.trans_eq f.size
  rcases Nat.eq_zero_or_pos r with rfl|hr
  · exact .single ((f.bottom _ hu).symm.trans par)
  rcases lt_or_ge u B.values.length with lt|ge
  · exact .single ((pref_row (Put_pre f.other.put) r lt).2.trans
      ((pref_row (Put_pre f.lift.put) r lt).2.symm.trans par))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ge
  have hv : d < l.length := by rw [f.other.len] at hu;omega
  have he := f.new.edge_eq f.lift (f.len.symm ▸ hv : d < v.length) hr
  rw [show mountainParent E.values r _ = _ from he,Option.map_eq_some_iff] at par
  obtain ⟨z,p,rfl⟩ := par
  have eq := (f.old.rows f.other (r-1)).2
  rw [Nat.sub_add_cancel hr] at eq
  obtain ⟨t,anc,rel⟩ := eq.anc (.inr ⟨d,hv,rfl,rfl⟩) (sub.2 _ _ _ p)
  exact (offsetMap.ext rel f.old.stem.base.1) ▸ anc

theorem fit (hp : 0 < h) (vis : Visible G 0 (B.values.length+c))
    (top : ∀ j, j < C.values.length → V D.values h j = V C.values h j)
    (change : ∀ {r j}, r < h → j < C.values.length → P D.values r j = P C.values r j ∨
      (P D.values r j = some (A.values.length+c) ∧ P C.values r j ≠ none)) : Fit E G h (B.values.length+c) := by
  refine ⟨f.size,f.bottom,?_,?_,vis,hp⟩
  · intro u hu
    rcases lt_or_ge u B.values.length with lt|ge
    · exact (pref_row (Put_pre f.lift.put) h lt).1.trans (pref_row (Put_pre f.other.put) h lt).1.symm
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ge
    have hv : d < l.length := by rw [f.other.len] at hu;omega
    rw [← f.new.val_eq f.lift (f.len.symm ▸ hv : d < v.length) hp,← f.old.val_eq f.other hv hp]
    exact top _ (by rw [f.old.len];omega)
  intro r u hr hu
  rcases Nat.eq_zero_or_pos r with rfl|pos
  · exact .inl (f.bottom _ hu)
  rcases lt_or_ge u B.values.length with lt|ge
  · exact .inl ((pref_row (Put_pre f.lift.put) r lt).2.trans (pref_row (Put_pre f.other.put) r lt).2.symm)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ge
  have hv : d < l.length := by rw [f.other.len] at hu;omega
  rw [f.new.edge_eq f.lift (f.len.symm ▸ hv : d < v.length) pos,f.old.edge_eq f.other hv pos]
  rcases change hr (by rw [f.old.len];omega : A.values.length+d < C.values.length) with p|⟨p,q⟩
  · exact .inl (by rw [p])
  have nz := f.old.stem.base.1
  right; rw [p];simp [offsetMap,List.length_pos_iff.mp nz,q]
end Square

theorem Hang.square (f : Hang A X a i (l ++ [d])) (g : Hang B Y b j (l ++ [d]))
    (s : Inside X h (A.values.length+c) w) (vis : Visible Y 0 (B.values.length+c)) (m : Nat) :
    ∃ t E, Hang A (I X (m+1)) a i t ∧ Hang B E b j t ∧ l <+: t ∧
      Ready E (expandY Y (m+1)) ∧
      (Subgraph (I X (m+1)) (expandY X (m+1)) → Subgraph E (expandY Y (m+1))) := by
  obtain ⟨v,x,y,_⟩ := f.copy g s m
  obtain ⟨t,dx,pre⟩ := f.child s m
  obtain ⟨E,ey⟩ := dx.relocate g
  have size : t.length = v.length := by
    have := I_length X (m+1);rw [dx.len,x.len] at this;omega
  have fr := selected_accepted X (m+1)
  have sq : Square A B (expandY X (m+1)) (I X (m+1)) E (expandY Y (m+1)) a b i j v t :=
    ⟨x,dx,y,ey,size,fun _ e => (low_change s.site fr s.pos e).resolve_right (fun z => (Nat.lt_irrefl 0) z.1)⟩
  refine ⟨t,E,dx,ey,pre,Fit.ready (h:=h) (c:=B.values.length+c) ?_,sq.graph⟩
  have sy := f.site g s
  refine sq.fit s.pos (fit_child sy.site (selected_accepted Y (m+1)) sy.pos vis).head ?_
    (fun hr hj => (low_change s.site fr hr hj).imp_right And.right)
  intro j hj
  rw [child_len s.site] at hj
  change StrictPath.V _ _ _ = StrictPath.V _ _ _
  rw [I,actual_row s.site fr le_rfl hj,← frozen_empty X (m+1),actual_row s.site (.inl rfl) le_rfl hj,
    StrictPath.W,StrictPath.W,frozenRow_top,frozenRow_top]

theorem Hang.first (f : Hang A X a i (l ++ [d])) (s : Inside X h (A.values.length+c) w)
    (dx : Hang A (I X (m+1)) a i t) (pre : l <+: t) : ∃ u, t = l ++ (d-1)::u := by
  have len := dx.len
  rw [I_length,s.len] at len
  have size := s.endpos
  have ww := s.width
  rw [f.len,List.length_append,List.length_singleton] at size
  obtain ⟨_|⟨z,u⟩,e⟩ := pre
  · rw [← e,List.append_nil,Nat.succ_mul] at len;omega
  refine ⟨u,?_⟩
  have first := StrictPath.first_value s.site (selected_accepted X (m+1)) (Nat.zero_le _) _ le_rfl
  rw [if_pos rfl,f.tip,show StrictPath.V X 0 _ = _ from f.last] at first
  have val := dx.val (d:=l.length) (by rw [← e];simp)
  have low : V (I X (m+1)).values 0 (A.values.length+l.length) + 1 = d+a := by
    rw [Gap.base,I,frozen_at_site s.site]; exact first
  rw [val] at low
  subst t
  simp [List.getElem_append_right] at low;rw [show z=d-1 by omega]

end ZeroY.IBMS.Seven
