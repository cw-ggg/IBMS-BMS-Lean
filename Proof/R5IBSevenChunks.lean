import R5IBSevenInitial

/-! 末裸 4 在任意已完成森林后的精确来源。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More LocalFreeze
set_option autoImplicit false
variable {X Y A B T U D s p z : Expr} {k m i d : Nat} {l r : Sequence}

inductive Chunks : Sequence → Prop
  | nil : Chunks []
  | snoc {l r : Sequence} : Chunks l → Low r → Chunks (l ++ [4] ++ add 4 r)

theorem Chunks.high (c : Chunks l) : ∀ j ∈ l, 4 ≤ j := by
  induction c with
  | nil => simp
  | snoc _ _ ih =>
    simp [add]; rintro j (h|rfl|⟨_,_,rfl⟩) <;> first | exact ih j h | omega

theorem Chunks.base (c : Chunks l) (hp : p.values = Gap.A k 2) (hk : 4 ≤ k) (h : Put p l X) :
    Price.High X.values 4 := by
  rw [show X.values = _ from h,hp]
  exact high_cons (l:=[k,k+2,k] ++ l) (by simp;exact ⟨hk,by omega,hk,c.high⟩) rfl

theorem Hang.w_low (f : Hang A B 4 i l) (pre : B.values <+: X.values)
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
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : A.values.length ≤ u)
    have := left _ _ pu
    have e := ih t (by omega) (by omega)
    have hl : V X.values 0 (A.values.length+t) = l[t]+4 := (pref_row pre 0 (by omega)).1.trans (f.val (by omega))
    have gt : V X.values 0 (A.values.length+t) < V X.values 0 (A.values.length+d) := layerParent_some_value_lt par
    omega

theorem chunk_step (b : Price.High T.values 4) (e : Put T [4] A) (f : Put A (add 4 l) B)
    (lo : Low l) (pre : B.values <+: X.values) :
    block X B.values.length 0 1 0 = block X T.values.length 0 1 0 ++ add 3 ([4] ++ add 4 l) := by
  have p := (Put_pre f).trans pre
  have root := four_at b e p
  have w := w_large (valid root.1) root.1 root.2 le_rfl
  have size : A.values.length = T.values.length+1 := by simp [show A.values = _ from e]
  have t : Hang A B 4 T.values.length l := ⟨stemFour b e,f,lo,size⟩
  have eq : block X B.values.length 0 1 0 = block X A.values.length 0 1 0 ++ add 7 l := by
    rw [t.len];unfold block
    rw [Nat.sub_zero,Nat.sub_zero,List.range_add,List.map_append,List.map_map]
    congr 1
    apply seq_ext (by simp [add])
    intro d hd
    rw [List.length_map,List.length_range] at hd
    rw [List.getElem?_map,List.getElem?_range hd,Option.map_some,Option.getD_some,Function.comp_apply,
      Nat.zero_add,t.w_low pre root.1 hd,add,List.getElem?_map,List.getElem?_eq_getElem hd];rfl
  rw [eq,size,block_more,w]
  simp [add,List.map_map,Function.comp_def,Nat.add_assoc]

theorem Chunks.block_eq (hk : 4 ≤ k) (hp : p.values = Gap.A k 2)
    (c : Chunks l) (e : Put p l B) (pre : B.values <+: X.values) (pref : [1,k,k+2,k,4] <+: X.values) :
    block X B.values.length 0 1 0 = head k ++ add 3 l := by
  induction c generalizing B with
  | nil =>
    rw [show B.values = _ from e,List.append_nil,hp]
    refine seq_ext rfl ?_
    intro j hj
    have lt : j < 4 := by simpa [block,Gap.A] using hj
    simp only [block,List.getElem?_map,List.getElem?_range (show j < (Gap.A k 2).length-0 from lt),Option.map_some,
      Option.getD_some,Nat.zero_add,add,List.map_nil,List.append_nil]; exact w_head hk pref lt
  | snoc c low ih =>
    obtain ⟨a,pa,ab⟩ := split_put e
    obtain ⟨t,pt,ta⟩ := split_put pa
    rw [chunk_step (c.base hp hk pt) ta ab low pre,ih pt ((Put_pre ta).trans ((Put_pre ab).trans pre))]
    simp [add,List.append_assoc]

theorem Chunks.formula (hk : 4 ≤ k) (hp : p.values = Gap.A k 2)
    (c : Chunks l) (f : Put p l B) (e : Put B [4] X) :
    ∃ d, Put B (head k ++ add 3 l ++ [7]) d ∧ ∀ m, I X (m+1) = expandY d m := by
  have ex := show X.values = _ from e
  have len : X.values.length = B.values.length+1 := by simp [ex]
  have a := four_at (c.base hp hk f) e (List.prefix_refl _)
  have rr (i : Nat) (hi : i ≤ 2) := StrictPath.root_column (a:=X)
    (by omega : B.values.length < X.values.length) a.1 a.2 (show i+2 ≤ 4 by omega)
  have site : Site X B.values.length 0 1 := ⟨by omega,(rr 1 (by decide)).2,(rr 2 le_rfl).2,
    StrictPath.V_zero X _ (by omega),(rr 1 (by decide)).1⟩
  have pref : [1,k,k+2,k,4] <+: X.values := by
    have g : [4] <+: l ++ [4] := by
      clear f
      induction c with
      | nil => exact List.prefix_refl _
      | @snoc l r _ _ ih => exact ih.trans ⟨add 4 r ++ [4],by simp [List.append_assoc]⟩
    rw [ex,show B.values = _ from f,hp,List.append_assoc]
    obtain ⟨w,q⟩ := g
    exact ⟨w,by rw [← q];rfl⟩
  refine ⟨D site 0,?_,LocalFreeze.identity site a.1⟩
  rw [Put,D]; dsimp only
  rw [c.block_eq hk hp f (Put_pre e) pref,w_zero (by omega : 0 < X.values.length),ex,List.take_left]
  simp [List.append_assoc]

end ZeroY.IBMS.Seven
