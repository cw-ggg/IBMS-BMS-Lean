import R5IBPriceNative

/-! 附根 3 可带任意等价或较小秩的标签。展开会重复整根，故比较要允许任意底串。 -/
namespace ZeroY.IBMS.Price
open Tree RankBridge
set_option autoImplicit false

variable {p s x y q t : Expr} {l r : Sequence}

def SuffixBound (l r : Sequence) : Prop := ∀ {p s x y : Expr}, Base p → Base s →
  rank p ≤ Normalization.rank s → Put p l x → Put s r y → rank x ≤ Normalization.rank y

theorem split_put {u : Sequence} (hx : Put p (l ++ u) x) : ∃ z, Put p l z ∧ Put z u x := by
  unfold Put at hx
  rw [← List.append_assoc] at hx
  let z := x.take (p.values ++ l).length
  have hz : z.values = p.values ++ l := by change x.values.take _ = _; rw [hx,List.take_left]
  exact ⟨z,hz,by rw [Put,hz,hx]⟩

theorem put_base (hp : Base p) (hx : Put p l x) (lo : ∀ c ∈ l, 3 ≤ c) : Base x := by
  have pos := hp.1
  unfold Put at hx
  refine ⟨by rw [hx,List.length_append]; omega,?_⟩
  intro j hj hl
  rw [hx,List.length_append] at hl
  rw [hx]
  rcases lt_or_ge j p.values.length with h|h
  · rw [List.getElem?_append_left h]; exact hp.2 j hj h
  rw [List.getElem?_append_right h,List.getElem?_eq_getElem (by omega),Option.getD_some]
  exact lo _ (List.getElem_mem _)

theorem SuffixBound.reps (h : SuffixBound l r) (hl : ∀ c ∈ l, 3 ≤ c) (hr : ∀ c ∈ r, 3 ≤ c)
    (n : Nat) : SuffixBound ((List.range n).flatMap (fun _ => l)) ((List.range n).flatMap (fun _ => r)) := by
  induction n with
  | zero =>
    intro p s x y _ _ cmp hx hy
    rwa [show x = p from Expr.ext (by simpa [Put] using hx),
      show y = s from Expr.ext (by simpa [Put] using hy)]
  | succ n ih =>
    intro p s x y hp hs cmp hx hy
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton] at hx hy
    obtain ⟨u,hu,hu'⟩ := split_put hx
    obtain ⟨v,hv,hv'⟩ := split_put hy
    apply h (put_base hp hu ?_) (put_base hs hv ?_) (ih hp hs cmp hu hv) hu' hv'
    · intro c hc; obtain ⟨_,_,e⟩ := List.mem_flatMap.mp hc; exact hl c e
    · intro c hc; obtain ⟨_,_,e⟩ := List.mem_flatMap.mp hc; exact hr c e

theorem anchor3 (hx : Put p [3] x) : Dock x 3 p.values.length := by
  unfold Put at hx
  left
  refine ⟨by simp [hx],?_,?_⟩
  · rw [hx,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  · rw [hx,List.length_append,List.length_singleton]; intros; omega

def rootTag (q : Expr) := [3] ++ shift 3 q

theorem good_root (q : Expr) : ∀ c ∈ rootTag q, 3 ≤ c := by
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact (List.mem_singleton.mp h).ge
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  omega

theorem root_repeat (hx : Put p (rootTag q) x)
    (hq : q.values = (expandY q 0).values ++ [1]) (m : Nat) :
    Put p ((List.range (m+1)).flatMap (fun _ => rootTag (expandY q 0))) (expandY x m) ∧
      I x m = expandY x m := by
  have e : x.values = p.values ++ [3] ++ shift 3 (expandY q 0) ++ [3+1] := by
    unfold Put rootTag shift at hx
    rw [hx,hq]; simp [shift]
  have hi : ∀ c ∈ shift 3 (expandY q 0), 3 < c := by
    intro c hc
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hc
    have := (expandY q 0).legal.1 a h; omega
  obtain ⟨eq,ix⟩ := repeat_expand e hi m
  exact ⟨by rw [Put,eq]; simp [List.range_succ_eq_map,rootTag,List.flatMap_map],ix⟩

theorem root_compare (le : rank q ≤ Normalization.rank t) : SuffixBound (rootTag q) (rootTag t) := by
  induction q using step_wellFounded.induction generalizing t with
  | h q ih =>
    intro p s x y hp hs h hx hy
    obtain ⟨u,hu,hu'⟩ := split_put hx
    obtain ⟨v,hv,hv'⟩ := split_put hy
    have bp := anchor3 hu
    have bs := anchor3 hv
    by_cases e : q.values = []
    · exact base_case (three_compare hp hs h hu hv) hu' hv' e
    have hn := List.length_pos_iff.mpr e
    cases he : expansionSite q.values with
    | some pair =>
      obtain ⟨b,c⟩ := pair
      apply by_children
      intro m
      have st := proper_I hn m
      obtain ⟨w,z,hz,eq,lt⟩ := dock_smaller bs hv' ((rank_lt_step st).trans_le le)
      have h' := Tree.put_I bp hu' he m
      apply lt_of_le_of_lt _ lt
      exact ih _ st eq.le hp hs h (by rw [Put,rootTag,show (I x m).values = _ from h',
        show u.values = _ from hu,List.append_assoc]) (by rw [Put,rootTag,show z.values = _ from hz,
        show v.values = _ from hv,List.append_assoc])
    | none =>
      have st := proper_I hn 0
      obtain ⟨w,pw,ew,eq⟩ := find_one ((rank_lt_step st).trans_le le)
      obtain ⟨z,hz⟩ := put_any bs w
      have l' := path_le (dock_path bs hv' hz pw)
      have nw : 0 < w.values.length := by rw [ew]; simp
      have nz : 0 < z.values.length := by rw [put_len hz]; omega
      have cmp : SuffixBound (rootTag (expandY q 0)) (rootTag (expandY w 0)) := ih _ st eq.le
      have hz' : Put s (rootTag w) z := by
        rw [Put,rootTag,show z.values = _ from hz,show v.values = _ from hv,List.append_assoc]
      apply le_trans _ l'
      apply by_children
      intro m
      obtain ⟨lx,ix⟩ := root_repeat hx (no_site_end he hn) m
      rw [ix]
      exact lt_of_le_of_lt (cmp.reps (good_root _) (good_root _) (m+1) hp hs h lx (root_repeat hz' ew m).1)
        (Normalization.rank_lt_step (expandY_step nz m))

theorem five_child (hp : Base p) (hx : Put p [3,5] x) (m : Nat) :
    Put p (rootTag (expandY x m)) (expandY x (m+1)) ∧ I x m = expandY x m := by
  obtain ⟨u,hu,hu'⟩ := split_put (l:=[3]) (u:=[5]) hx
  have bu := put_base hp hu (by simp)
  have pos := hp.1
  have len : u.values.length = p.values.length+1 := by simp [show u.values = _ from hu]
  have at3 : At u 3 p.values.length := (anchor3 hu).resolve_right (by simp)
  have hzero : x.values[0]?.getD 0 = 1 := StrictPath.V_zero x 0 (by simp [show x.values = _ from hx])
  have v3 : x.values[p.values.length]?.getD 0 = 3 := by
    rw [show x.values = _ from hx,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have v5 : x.values[u.values.length]?.getD 0 = 5 := by
    rw [show x.values = _ from hu',List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have p3 : Gap.P x.values 0 p.values.length = some 0 := by
    apply Gap.initial pos (by omega)
    intro i hi h
    rw [v3,show x.values = _ from hx,List.getElem?_append_left h]
    exact hp.2 _ hi h
  have p5 : Gap.P x.values 0 u.values.length = some p.values.length :=
    Gap.initial (by omega) (by omega) (by intros; omega)
  have plen : u.values.length < x.values.length := by simp [show x.values = _ from hu']
  have h1 : Gap.P x.values 1 u.values.length = some 0 := by
    apply (Gap.next_iff (r:=0)).mpr
    have w3 : Gap.V x.values 1 p.values.length = 2 := by
      rw [Gap.step (r:=0) (by omega),p3]; simp [Gap.base,v3,hzero]
    have w5 : Gap.V x.values 1 u.values.length = 2 := by
      rw [Gap.step (r:=0) plen,p5]; simp [Gap.base,v5,v3]
    refine ⟨.tail (.single p5) p3,by rw [Gap.zero hzero,w5]; decide,?_⟩
    intro j anc lt
    rcases YesMetaZFC.BMS.transGen_head anc with e|⟨z,e,anc⟩
    · rw [Option.some.inj (e.symm.trans p5),w3,w5] at lt; contradiction
    · rw [Option.some.inj (e.symm.trans p5)] at anc
      exact (Gap.root_only p3 anc).le
  obtain ⟨result,eq⟩ := two_expand bu at3 (by intros; omega) h1 hu' m
  exact ⟨by rw [Put,rootTag,show (expandY x (m+1)).values = _ from result,
    show u.values = _ from hu,List.append_assoc],eq⟩

theorem five_compare : SuffixBound [3,5] [3,5] := by
  intro p s x y hp hs h hx hy
  have hn : 0 < y.values.length := by simp [show y.values = _ from hy]
  apply by_children
  intro m
  rw [(five_child hp hx m).2]
  refine lt_of_le_of_lt ?_ (Normalization.rank_lt_step (expandY_step hn m))
  induction m with
  | zero =>
    obtain ⟨u,hu,hu'⟩ := split_put (l:=[3]) (u:=[5]) hx
    obtain ⟨v,hv,hv'⟩ := split_put (l:=[3]) (u:=[5]) hy
    rw [zero_put hu',zero_put hv']; exact three_compare hp hs h hu hv
  | succ m ih => exact root_compare ih hp hs h (five_child hp hx m).1 (five_child hs hy m).1

end ZeroY.IBMS.Price
