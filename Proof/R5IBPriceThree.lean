import R5IBPriceJoin
namespace ZeroY.IBMS.Price
open Tree RankBridge Relation
set_option autoImplicit false

variable {p s x y q t : Expr}

theorem base_first (hp : Base p) : At p 1 0 := by
  have h : p.values[0]?.getD 0 = 1 := by
    have he := p.legal.2.resolve_left (List.length_pos_iff.mp hp.1)
    rw [← List.head?_eq_getElem?,he]; rfl
  exact ⟨hp.1,h,fun j hj hl => lt_of_lt_of_le (by decide) (hp.2 j hj hl)⟩

theorem repeat_one (hp : Base p) (hx : Put p (shift 1 q) x)
    (hq : q.values = (expandY q 0).values ++ [1]) (m : Nat) :
    (expandY x m).values = copies (expandY x 0) m ∧ I x m = expandY x m := by
  have hn : 0 < q.values.length := by rw [hq]; simp
  have hz := tail_take hx hn
  let u := p.values.drop 1 ++ shift 1 (expandY q 0)
  have hp1 : p.values = [1] ++ p.values.drop 1 := by
    have e : p.values.take 1 = [1] := by
      have a := StrictPath.take_step p.values 0 hp.1
      rw [(base_first hp).2.1] at a; exact a
    rw [← e,List.take_append_drop]
  have end0 : (expandY x 0).values = [1] ++ u := by
    rw [show (expandY x 0).values = _ from hz,show u = _ from (rfl : u = p.values.drop 1 ++ shift 1 (expandY q 0)),← List.append_assoc [1] (p.values.drop 1),← hp1]
  have endx : x.values = [] ++ [1] ++ u ++ [1+1] := by
    rw [show x.values = _ from hx,shift,hq,List.map_append,← List.append_assoc]
    exact congrArg (· ++ [2]) (Eq.trans (Eq.symm hz) end0)
  have hu : ∀ b ∈ u, 1 < b := by
    intro b hb
    rcases List.mem_append.mp hb with h|h
    · obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
      have hj : 1+i < p.values.length := by simp only [List.length_drop] at hi; omega
      have low := hp.2 (1+i) (by omega) hj
      rw [List.getElem?_eq_getElem hj,Option.getD_some] at low
      rw [List.getElem_drop] at e; omega
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      have := (expandY q 0).legal.1 _ hc; omega
  rw [copies,end0]
  exact repeat_expand endx hu m

theorem shifted (hp : Base p) (hs : Base s) (h : rank p ≤ Normalization.rank s)
    (hx : Put p (shift 1 q) x) (hy : Put s (shift 1 t) y) (le : rank q ≤ Normalization.rank t) :
    rank x ≤ Normalization.rank y := by
  have bp : Dock p 1 0 := .inl (base_first hp)
  have bs : Dock s 1 0 := .inl (base_first hs)
  induction q using step_wellFounded.induction generalizing x y t with
  | h q ih =>
    by_cases e : q.values = []
    · exact base_case h hx hy e
    have hn := List.length_pos_iff.mpr e
    cases he : expansionSite q.values with
    | some pair =>
      obtain ⟨b,c⟩ := pair
      apply by_children
      intro m
      have st := proper_I hn m
      obtain ⟨v,z,hz,eq,lt⟩ := dock_smaller bs hy ((rank_lt_step st).trans_le le)
      exact lt_of_le_of_lt (ih _ st (Tree.put_I bp hx he m) hz eq.le) lt
    | none =>
      have st := proper_I hn 0
      obtain ⟨v,pv,ev,eq⟩ := find_one ((rank_lt_step st).trans_le le)
      obtain ⟨z,hz⟩ := put_any bs v
      have l := path_le (dock_path bs hy hz pv)
      have nv : 0 < v.values.length := by rw [ev]; simp
      have nz : 0 < z.values.length := by rw [put_len hz]; omega
      have cmp : rank (expandY x 0) ≤ Normalization.rank (expandY z 0) :=
        ih _ st (tail_take hx hn) (tail_take hz nv) eq.le
      apply le_trans _ l
      apply by_children
      intro m
      obtain ⟨lx,ix⟩ := repeat_one hp hx (no_site_end he hn) m
      rw [ix]
      exact lt_of_le_of_lt (copies_mono cmp m lx (repeat_one hs hz ev m).1)
        (Normalization.rank_lt_step (expandY_step nz m))

theorem appended (hp : Base p) (hx : Put p [3] x) (m : Nat) :
    Put p (shift 1 (expandY x m)) (expandY x (m+1)) ∧ I x m = expandY x m := by
  apply two_expand hp (base_first hp) hp.2 _ hx
  have hl : p.values.length < x.values.length := by rw [show x.values = _ from hx]; simp
  have last : StrictPath.V x 0 p.values.length = 3 := by
    change x.values[p.values.length]?.getD 0 = _
    rw [show x.values = _ from hx,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have h0 := StrictPath.V_zero x 0 (by omega)
  have par : mountainParent x.values 0 p.values.length = some 0 := by
    apply StrictPath.bottom_parent hp.1 (by omega)
    intro j hj h
    rw [last]
    change _ ≤ x.values[j]?.getD 0
    rw [show x.values = _ from hx,List.getElem?_append_left h]
    exact hp.2 j hj h
  exact (StrictPath.root_column hl par last (by decide : 1+2 ≤ 3)).2

theorem zero_put {b : Nat} (hx : Put p [b] x) : expandY x 0 = p := by
  rw [expandY_zero]
  exact Expr.ext (by simp [Expr.take,show x.values = _ from hx])

theorem three_compare (hp : Base p) (hs : Base s) (h : rank p ≤ Normalization.rank s)
    (hx : Put p [3] x) (hy : Put s [3] y) : rank x ≤ Normalization.rank y := by
  have hn : 0 < y.values.length := by rw [show y.values = _ from hy]; simp
  apply by_children
  intro m
  rw [(appended hp hx m).2]
  refine lt_of_le_of_lt ?_ (Normalization.rank_lt_step (expandY_step hn m))
  induction m with
  | zero => rw [zero_put hx,zero_put hy]; exact h
  | succ m ih => exact shifted hp hs h (appended hp hx m).1 (appended hs hy m).1 ih

variable {k d : Nat}

theorem three_bound (hd : 2 ≤ d) (hk : d+2 ≤ k)
    (hp : p.values = Gap.A k d) (hx : Put p [3] x) : rank x < Normalization.rank p := by
  obtain ⟨s,z,hs,le,hz,path⟩ := right_path hd hk hp
  have pre : s.values ++ [3] <+: z.values := ⟨[k+3,k+d+3,k+3,7],by rw [hz,Z]; simp⟩
  let y := z.take (s.values ++ [3]).length
  have hy : Put s [3] y := (List.prefix_iff_eq_take.mp pre).symm
  have bys : Base p := by
    change High p.values 3
    rw [hp]; exact high_cons (l:=[k,k+d,k]) (by simp; omega) rfl
  have cmp := three_compare bys hs le hx hy
  exact lt_of_le_of_lt (le_trans cmp (path_le (ordinary.path_take _ _))) (ordinary.rank_lt_path path)

theorem three_common (hd : 2 ≤ d) (hk : d+2 ≤ k) (hp : p.values = Gap.A k d) :
    ∃ x, Put p [3] x ∧ IGenerated x ∧ YGenerated x := by
  obtain ⟨u,e,gi,gy⟩ := StrictPath.common_four hd hk hp
  have bi : StrictPath.Below I u (p.values ++ [4]) := ⟨u,e,.refl⟩
  have bys : StrictPath.Below expandY u (p.values ++ [4]) := ⟨u,e,.refl⟩
  obtain ⟨v,ev,pv⟩ := bi.lower laws StrictPath.improved_two (by decide : 0 < 3) (by decide)
  obtain ⟨w,ew,pw⟩ := bys.lower ordinary StrictPath.ordinary_two (by decide : 0 < 3) (by decide)
  obtain rfl : w = v := Expr.ext (ew.trans ev.symm)
  obtain ⟨n,pn⟩ := (generated_iff _).mp gi
  obtain ⟨m,pm⟩ := (ordinary_domain _).mp gy
  exact ⟨_,ev,(generated_iff _).mpr ⟨n,pv.trans pn⟩,(ordinary_domain _).mpr ⟨m,pw.trans pm⟩⟩

theorem three_interval (hd : 2 ≤ d) (hk : d+2 ≤ k) (hp : p.values = Gap.A k d) :
    ∃ x, Put p [3] x ∧ IGenerated x ∧ YGenerated x ∧ rank x < Normalization.rank p ∧
      ∀ z, IGenerated z → YGenerated z → ¬ ExprLt z p → ¬ ExprLt x z → iRank (encode z) < bRank (encode z) := by
  obtain ⟨x,hx,gi,gy⟩ := three_common hd hk hp
  have cmp := three_bound hd hk hp hx
  exact ⟨x,hx,gi,gy,cmp,fun _ => sandwich (StrictPath.common hd hk hp).2 gi cmp⟩

end ZeroY.IBMS.Price
