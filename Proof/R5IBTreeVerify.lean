import R5IBTreeShift

/-! 来源核查在拼接下等价。 -/
namespace ZeroY.IBMS.Tree
open StrictPath RankBridge Relation
set_option autoImplicit false
variable {p x q t z : Expr} {a i j h y r : Nat} {F G : Freeze}

theorem put_site_iff (hp : Dock p a i) (hx : Put p (shift a q) x) (hn : 0 < q.values.length) :
    expansionSite x.values = some (h,p.values.length+y) ↔ expansionSite q.values = some (h,y) := by
  refine ⟨?_,put_site hp hx⟩
  have hj : q.values.length-1 < q.values.length := by omega
  rw [site_iff_unitDifference,site_iff_unitDifference,unitDifference_iff,unitDifference_iff,put_last hx hn,
    (put_row hp hx h hj).2,(put_row hp hx (h+1) hj).2,move_some]
  intro e
  refine ⟨e.1,?_⟩
  cases m : mountainParent q.values (h+1) (q.values.length-1) with
  | none => rfl
  | some d => have he := e.2; rw [m] at he; contradiction

theorem put_source (hp : Dock p a i) (hx : Put p (shift a q) x)
    (hs : expansionSite q.values = some (h,y)) (hf : Moves p.values.length F G) :
    Put p (shift a (source q F y)) (source x G (p.values.length+y)) := by
  have hy := expansionSite_root_lt hs
  have len := put_last hx (by omega)
  let k := q.values.length-1 + (q.values.length-1-y)
  have hk : k < (frozen q F 3).values.length := by
    unfold k; rw [frozen_at_site hs,frozenRow_length hs]; omega
  have w := put_frozen hp hx hs hf 3
  have v : (frozen x G 3).values[p.values.length+k]?.getD 0 =
      (frozen q F 3).values[k]?.getD 0 + a := put_val w hk
  have et : (frozen x G 3).values.take (p.values.length+k) =
      p.values ++ ((frozen q F 3).values.take k).map (· + a) := by
    rw [show (frozen x G 3).values = _ from w,List.take_add,List.take_left,List.drop_left,List.map_take]; rfl
  unfold Put shift
  rw [source_values (put_site hp hx hs),source_values hs,
    show x.values.length-1+(x.values.length-1-(p.values.length+y)) = p.values.length+k by dsimp [k]; omega,
    et,v,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
  dsimp only [k]
  rw [Nat.add_right_comm _ a 1]

theorem move_inj (n i r : Nat) : Function.Injective (move n i r) := by
  intro u v e
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some d => exact (move_some _).mp e
  | some d => exact ((move_some _).mp e.symm).symm

theorem put_verify (hp : Dock p a i) (hx : Put p (shift a q) x)
    (hs : expansionSite q.values = some (h,y)) (hf : Moves p.values.length F G) :
    VerifySource x G h (p.values.length+y) ↔ VerifySource q F h y := by
  have ht := put_source hp hx hs hf
  have hy := expansionSite_root_lt hs
  have hn : 0 < (source q F y).values.length := by rw [source_length hs]; omega
  have hx' := put_last hx (by omega)
  have ht' := put_last ht hn
  have hw := put_len (put_frozen hp hx hs hf 3)
  unfold VerifySource
  simp only [hx',ht',Nat.add_sub_add_left,put_site_iff hp ht hn]
  refine and_congr_right fun hs' => ?_
  refine and_congr_right fun _ => and_congr ?_ ?_
  · have inj (r : Nat) : Function.Injective (plusRow a r) := by
      unfold plusRow; by_cases hz : r = 0
      · simp only [hz,↓reduceIte]
        exact List.map_injective_iff.mpr (fun _ _ => Nat.add_right_cancel)
      · simp [hz,Function.Injective]
    apply forall_congr'; intro r
    apply forall_congr'; intro hr
    rw [put_frow hp hx hs hf 3 hr,put_frow hp ht hs' (moves_empty _) 2 hr,List.append_right_inj,
      (inj _).eq_iff]
  · constructor
    · intro he r hr j hj
      have e := he r hr (p.values.length+j) (by omega)
      rw [put_fparent hp hx hs hf,put_fparent hp ht hs' (moves_empty _)] at e
      exact move_inj _ _ _ e
    · intro he r hr j hj
      by_cases hj' : j < p.values.length
      · rw [fparent_prefix hx hs hp _ _ hj',fparent_prefix ht hs' hp _ _ hj']
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hj')
      rw [put_fparent hp hx hs hf,put_fparent hp ht hs' (moves_empty _),he r hr k (by omega)]

theorem put_base_anc (hp : At p a i) (hx : Put p (shift a q) x) (hj : j < q.values.length) :
    Forest.Ancestor (mountainParent x.values 0) (p.values.length+j) i := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have e := put_parent0 (.inl hp : Dock p a i) hx hj
    cases he : mountainParent q.values 0 j with
    | none =>
      rw [he,move,if_pos ⟨rfl,hp.1⟩] at e
      exact .single e
    | some d =>
      have := layerParent_some_lt he
      rw [he,move] at e
      exact .head e (ih d this (by omega))

theorem target_lt {d : Nat} (he : mountainParent x.values r j = some d) : j < x.values.length := by
  rw [← bms_parent_encode_mountain] at he
  rw [← encode_length x]
  exact YesMetaZFC.BMS.parent_some_target_valid he

theorem put_subgraph (hp : Dock p a i) (hx : Put p (shift a q) x) (hz : Put p (shift a t) z) :
    Subgraph x z ↔ Subgraph q t := by
  unfold Subgraph
  rw [put_len hx,put_len hz,Nat.add_right_inj]
  refine and_congr_right fun len => ?_
  constructor
  · intro hg r j d e
    have hj := target_lt e
    have hi : mountainParent x.values r (p.values.length+j) = some (p.values.length+d) := by
      rw [(put_row hp hx r hj).2,e]; rfl
    exact (put_anc hp hz _ (by omega : j < t.values.length)).mp (hg r _ _ hi)
  · intro hg r j d e
    by_cases hj : j < p.values.length
    · rw [(pref_row ⟨_,Eq.symm hx⟩ _ hj).2] at e
      exact .single ((pref_row ⟨_,Eq.symm hz⟩ _ hj).2.trans e)
    have hlt := target_lt e
    rw [put_len hx] at hlt
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hj)
    rw [(put_row hp hx r (by omega : k < q.values.length)).2] at e
    cases he : mountainParent q.values r k with
    | some u =>
      rw [he,move,Option.some.injEq] at e
      subst d
      exact (put_anc hp hz _ (by omega : k < t.values.length)).mpr (hg r _ _ he)
    | none =>
      rw [he,move] at e
      split at e
      · rename_i h
        obtain ⟨rfl,hi⟩ := h
        cases e
        exact put_base_anc (hp.resolve_right (by rintro ⟨_,e⟩; omega)) hz (by omega)
      · contradiction

theorem put_candidate (hp : Dock p a i) (hx : Put p (shift a q) x)
    (hs : expansionSite q.values = some (h,y)) :
    Candidate x r (p.values.length+j) ↔ Candidate q r j := by
  have hy := expansionSite_root_lt hs
  have hl := put_last hx (by omega)
  unfold Candidate
  simp only [put_site hp hx hs,hs,Option.some.injEq,Prod.mk.injEq,hl,Nat.add_lt_add_iff_left]
  rw [put_anc hp hx (r-1) (by omega : q.values.length-1 < q.values.length)]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,hu,hv,hyj,hj,e,hn⟩
    rw [(put_row hp hx r (by omega : j < q.values.length)).2,move_some] at e
    exact ⟨_,_,⟨rfl,rfl⟩,hu,hv,by omega,hj,e,hn⟩
  · rintro ⟨_,_,⟨rfl,rfl⟩,hu,hv,hyj,hj,e,hn⟩
    refine ⟨_,_,⟨rfl,rfl⟩,hu,hv,by omega,hj,?_,hn⟩
    rw [(put_row hp hx r (by omega : j < q.values.length)).2,move_some]; exact e

theorem put_strict (hp : Dock p a i) (hx : Put p (shift a q) x) (hz : Put p (shift a t) z) :
    OrdinarySourcePath x z ↔ OrdinarySourcePath q t := by
  rw [greedy_iff_strict,greedy_iff_strict]
  constructor
  · intro h
    apply (path_cases (reflect_down hp hx hz h.to_reflTransGen)).resolve_left
    intro e
    exact exprLt_irrefl _ (e ▸ (put_lt_iff hz hx).mp (ordinary.path_lt h))
  · intro h
    have wd : Down z x := by
      rcases hp with hp|⟨rfl,_⟩
      · exact lift_down ⟨i,hp⟩ hx hz h.to_reflTransGen
      rw [shift_zero] at hx hz
      induction h generalizing x with
      | single st =>
        have hn := R5IBOrder.step_pos st
        obtain ⟨⟨m,rfl⟩,_⟩ := st
        rw [show z = expandY _ m from Expr.ext (Eq.trans hz (Eq.symm (join_expand hx (List.length_pos_iff.mp hn) m)))]
        exact path_expand _ _ _
      | tail _ st ih =>
        have hn := R5IBOrder.step_pos st
        obtain ⟨⟨m,rfl⟩,_⟩ := st
        exact (ih (join_expand hx (List.length_pos_iff.mp hn) m)).trans (path_expand _ _ _)
    apply (path_cases wd).resolve_left
    intro e
    exact exprLt_irrefl _ (e ▸ put_lt hz hx (ordinary.path_lt h))

end ZeroY.IBMS.Tree
