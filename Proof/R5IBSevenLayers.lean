import R5IBSevenShift

/-! 同一根下的多枚高叶 7 和其后的低入口。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More LocalFreeze
set_option autoImplicit false
variable {X Y A B T U D s p z : Expr} {k m i d : Nat} {l r : Sequence}

theorem Sprig.w_low (f : Sprig A B 4 i l) (pre : B.values <+: X.values)
    (root : P X.values 0 i = some 0) (hd : d < l.length) :
    W X 0 1 0 (A.values.length+d) = l[d]+7 := by
  have size := f.size
  have x4 : V X.values 0 i = 4 := (pref_row pre 0 (f.stem.place.1.trans_le (Put_pre f.put).length_le)).1.trans f.root
  have ip := left _ _ root
  have wb := w_large (valid root) root x4 le_rfl
  have len := f.len
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have v : A.values.length+d < B.values.length := by omega
    have px := (pref_row pre 0 v).2
    have val : V X.values 0 (A.values.length+d) = l[d]+4 := (pref_row pre 0 v).1.trans (f.val hd)
    have ne : ¬ LocalFreeze.High X 0 1 (A.values.length+d) := by
      obtain ⟨k,lo,small,hk,pp⟩ := f.gate hd
      have aux : k = A.values.length+d ∨ Anc X (A.values.length+d) k := by
        rcases hk with rfl|a
        · exact .inl rfl
        right
        clear lo small pp
        generalize A.values.length+d = u at a v ⊢
        induction a with
        | single e => exact .single ((pref_row pre 0 v).2.trans e)
        | tail a e ih => exact ih.tail ((pref_row pre 0 ((ancestor_lt (left _ _) a).trans v)).2.trans e)
      have kv : k < B.values.length := by
        rcases hk with rfl|a
        · exact v
        exact (ancestor_lt (left _ _) a).trans v
      have le : V X.values 1 k ≤ 2 := (pref_row pre 1 kv).1.le.trans small
      intro bad
      have := bad k (by omega) aux;omega
    have no : inc X 0 1 (A.values.length+d) = 0 := by rw [inc,if_neg ne]
    obtain ⟨u,pu,iu⟩ := f.parent hd
    have par : P X.values 0 (A.values.length+d) = some u := px.trans pu
    rw [W_step (by omega) par,no,step (r:=0) (v.trans_le pre.length_le),par]
    simp only [val,Nat.add_zero]
    rcases iu.eq_or_lt with rfl|lt
    · omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (f.past hd pu lt)
    have := left _ _ pu
    have e := ih t (by omega) (by omega)
    have hl : V X.values 0 (A.values.length+t) = l[t]+4 := (pref_row pre 0 (by omega)).1.trans (f.val (by omega))
    have gt : V X.values 0 (A.values.length+t) < V X.values 0 (A.values.length+d) := layerParent_some_value_lt par
    omega

namespace Layers
open Generic
variable {h v : Sequence} {j : Nat}

def row (a b n : Nat) := [a] ++ List.replicate n b

theorem row_more (a b n : Nat) : row a b (n+1) = row a b n ++ [b] := by
  rw [row,row,List.replicate_succ',List.append_assoc]

inductive Rows : Sequence → Sequence → Prop
  | nil : Rows [] []
  | snoc {l r v : Sequence} (j : Nat) : Rows l r → Low v →
      Rows (l ++ row 4 7 j ++ add 4 v) (r ++ row 7 11 j ++ add 7 v)

theorem Rows.high (c : Rows l r) : (∀ i ∈ l, 4 ≤ i) ∧ ∀ i ∈ r, 7 ≤ i := by
  induction c with
  | nil => simp
  | snoc j _ _ ih =>
    simp [row,List.mem_replicate,add]
    constructor <;> rintro i (hi|rfl|⟨_,rfl⟩|⟨q,_,rfl⟩) <;> first | exact ih.1 i hi | exact ih.2 i hi | omega

theorem high_after (b : Price.High p.values 4) (x : Put p l X) (hi : ∀ i ∈ l, 4 ≤ i) : Price.High X.values 4 := by
  refine ⟨b.1.trans_le (Put_pre x).length_le,?_⟩
  intro i lo up
  rw [show X.values = _ from x]
  rcases lt_or_ge i p.values.length with lt|ge
  · rw [List.getElem?_append_left lt];exact b.2 i lo lt
  rw [show X.values = _ from x,List.length_append] at up
  rw [List.getElem?_append_right ge,List.getElem?_eq_getElem (by omega),Option.getD_some]
  exact hi _ (List.getElem_mem _)

theorem seven (hp : Price.High p.values 4) (pa : Put p (row 4 7 j) A) (ax : Put A [7] X)
    (pre : X.values <+: Y.values) :
    W Y 0 1 0 p.values.length = 7 ∧ W Y 0 1 0 A.values.length = 11 ∧
    P Y.values 0 A.values.length = some p.values.length ∧
    P Y.values 1 A.values.length = some 0 ∧ V Y.values 1 A.values.length = 3 := by
  obtain ⟨t,pt,ta⟩ := split_put pa
  obtain ⟨old,four⟩ := four_at hp pt ((Put_pre ta).trans ((Put_pre ax).trans pre))
  have st := stemFour hp pt
  have par := (stem_parent st (by decide : 4+2 ≤ 7) (by decide) ta
    (by simp [List.mem_replicate]) ax pre).1
  have one : V Y.values 1 A.values.length = 3 :=
    (st.node (by decide : 4+2 ≤ 7) (by decide) ta (by simp [List.mem_replicate]) ax pre).2
  have hi := valid par
  have ip := left _ _ par
  have pos := hp.1
  have one0 : V Y.values 1 0 = 1 := StrictPath.V_zero Y _ (by omega)
  have low : P Y.values 1 A.values.length = some 0 := by
    refine next_iff.mpr ⟨.tail (.single par) old,by rw [one0,one];decide,?_⟩
    intro i anc lt
    rcases ancestor_eq_or_below_parent par anc with rfl|y
    · have v : V Y.values 1 p.values.length = 3 :=
        (StrictPath.root_column (a:=Y) (by omega) old four (by decide : 1+2 ≤ 4)).1
      rw [v,one] at lt;omega
    exact (Gap.root_only old y).le
  have f := w_large (valid old) old four le_rfl
  have high : LocalFreeze.High Y 0 1 A.values.length := (high_root low).mpr (by omega)
  refine ⟨f,?_,par,low,one⟩
  rw [W_step (by omega) par,inc_high high,one,f]

theorem row_block (b : Header p h) (pa : Put p (row 4 7 j) A) (pre : A.values <+: Y.values) :
    block Y A.values.length 0 1 0 = [3] ++ h ++ row 7 11 j := by
  induction j generalizing A with
  | zero =>
    have e : Put p [4] A := pa
    have f := four_at b.high e pre
    have w := w_large (valid f.1) f.1 f.2 le_rfl
    have pref : p.values ++ [4] <+: Y.values := (Eq.trans e rfl) ▸ pre
    rw [show A.values.length = p.values.length+1 by simp [show A.values = _ from e],block_more,w,b.init pref];rfl
  | succ j ih =>
    rw [row_more] at pa
    obtain ⟨T,pt,ta⟩ := split_put pa
    have w := (seven b.high pt ta pre).2.1
    rw [show A.values.length = T.values.length+1 by simp [show A.values = _ from ta],block_more,w,
      ih pt ((Put_pre ta).trans pre),row_more,List.append_assoc]

theorem left_peg (b : Price.High p.values 4) (a : Put p (row 4 7 j) A) : Peg A 4 p.values.length := by
  obtain ⟨t,pt,ta⟩ := split_put a
  exact peg_after (stemFour b pt) (by simp [show t.values = _ from pt]) ta (by simp [List.mem_replicate])

theorem right_peg (b : Base p) (pa : Put p ([3] ++ l) A) (hi : ∀ t ∈ l, 7 ≤ t)
    (a : Put A (row 7 11 j) B) : Peg B 7 A.values.length := by
  obtain ⟨t,pt,ta⟩ := split_put a
  exact peg_after (stemSeven b pa hi pt) (by simp [show t.values = _ from pt]) ta (by simp [List.mem_replicate])

theorem with_low (b : Header p h) (pa : Put p (row 4 7 j) A) (a : Put A (add 4 l) B) (lo : Low l)
    (pre : B.values <+: X.values) : block X B.values.length 0 1 0 = [3] ++ h ++ row 7 11 j ++ add 7 l := by
  have peg := left_peg b.high pa
  obtain ⟨t,pt,ta⟩ := split_put pa
  have root := four_at b.high pt ((Put_pre ta).trans ((Put_pre a).trans pre))
  have f : Sprig A B 4 p.values.length l := ⟨peg,a,lo,peg.place.1⟩
  rw [←row_block b pa ((Put_pre a).trans pre),f.len];unfold block
  rw [Nat.sub_zero,Nat.sub_zero,List.range_add,List.map_append,List.map_map]
  congr 1
  apply seq_ext (by simp [add])
  intro d hd
  rw [List.length_map,List.length_range] at hd
  rw [List.getElem?_map,List.getElem?_range hd,Option.map_some,Option.getD_some,Function.comp_apply,
    Nat.zero_add,f.w_low pre root.1 hd,add,List.getElem?_map,List.getElem?_eq_getElem hd];rfl

theorem Rows.header (c : Rows l r) (b : Header p h) (x : Put p l X) : Header X (h ++ r) := by
  induction c generalizing X with
  | nil =>
    obtain rfl : X = p := Expr.ext (by simpa [Put] using x)
    simpa using b
  | snoc j prev low ih =>
    obtain ⟨A,pa,ax⟩ := split_put x
    obtain ⟨T,pt,ta⟩ := split_put pa
    have bh := ih pt
    have both := (prev.snoc j low).high
    refine ⟨high_after b.high x both.1,fun t ht => (List.mem_append.mp ht).elim (b.floor _) (both.2 _),?_⟩
    intro Y pre
    rw [with_low bh ta ax low ((List.prefix_append X.values [4]).trans pre)];simp

end Layers
end ZeroY.IBMS.Seven
