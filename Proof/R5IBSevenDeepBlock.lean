import R5IBSevenDeep

/-! 同差 3 的树在实际来源中逐层加 4，低入口内整体平移。 -/
namespace ZeroY.IBMS.Seven.Deep
open Tree Gap Lift Forest Price RankBridge More LocalFreeze
set_option autoImplicit false
variable {X Y A B T U D s p z : Expr} {a b k m i d : Nat} {l r : Sequence}

theorem low_step (f : Sprig A B a i l) (pre : B.values <+: X.values)
    (wb : W X 0 1 0 i = b) (hd : d < l.length) :
    W X 0 1 0 (A.values.length+d) = l[d]+b := by
  have size := f.size
  have x4 : V X.values 0 i = a := (pref_row pre 0 (f.stem.place.1.trans_le (Put_pre f.put).length_le)).1.trans f.root

  have len := f.len
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have v : A.values.length+d < B.values.length := by omega
    have px := (pref_row pre 0 v).2
    have val : V X.values 0 (A.values.length+d) = l[d]+a := (pref_row pre 0 v).1.trans (f.val hd)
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
    have hl : V X.values 0 (A.values.length+t) = l[t]+a := (pref_row pre 0 (by omega)).1.trans (f.val (by omega))
    have gt : V X.values 0 (A.values.length+t) < V X.values 0 (A.values.length+d) := layerParent_some_value_lt par
    omega

variable {u v f h : Sequence}

def Up (T : Expr) (a b i : Nat) : Prop := (a=1 ∧ b=3 ∧ i=0 ∧ Price.High T.values 4) ∨
  (Slope T a i 0 3 ∧ ∀ {Y : Expr}, T.values <+: Y.values → W Y 0 1 0 i = b)

theorem Up.next (e : Up T a b i) (c : Wood a b l r) (tx : Put T l X) (xy : Put X [a+3] Y) :
    Slope Y (a+3) X.values.length 0 3 ∧ ∀ {Z : Expr}, Y.values <+: Z.values → W Z 0 1 0 X.values.length = b+4 := by
  rcases e with ⟨rfl,rfl,rfl,high⟩|⟨e,w⟩
  · have m := Layers.high_after high tx c.high.1
    refine ⟨rootLeft m xy,?_⟩
    intro Z pre
    obtain ⟨p,v⟩ := four_at m xy pre
    exact w_large (valid p) p v le_rfl
  have q := e.push tx c.high.1 xy (by decide)
  have ha := e.large
  refine ⟨q,?_⟩
  intro Z pre
  obtain ⟨p,v⟩ := q.rise pre
  have p0 := (stem_parent e.stem (by omega : a+2 ≤ a+3) (by omega) tx c.high.1 xy pre).1
  have wt := w ((Put_pre tx).trans ((Put_pre xy).trans pre))
  have hi : LocalFreeze.High Z 0 1 X.values.length := (high_root p).mpr (by omega)
  rw [W_step (left _ _ p) p0,inc_high hi,wt,v]

theorem Wood.blocks (c : Wood a b l r) (e : Up T a b i) (tx : Put T l X) (pre : X.values <+: Y.values) :
    block Y X.values.length 0 1 0 = block Y T.values.length 0 1 0 ++ r := by
  induction c generalizing i T X with
  | nil => simp [show X.values = _ from tx]
  | @snoc a b l r u f v c k lo ih₁ ih₂ =>
    rw [branch,←List.append_assoc,←List.append_assoc] at tx
    obtain ⟨B,tb,bx⟩ := split_put tx
    obtain ⟨A,ta,ab⟩ := split_put tb
    obtain ⟨U,tu,ua⟩ := split_put ta
    obtain ⟨slope,w⟩ := e.next c tu ua
    have peg := peg_after slope.stem (by simp [show A.values = _ from ua]) ab
      (by intro j h;have := k.high.1 j h;omega)
    have sprig : Sprig B X (a+3) U.values.length v := ⟨peg,bx,lo,peg.place.1⟩
    have pb := (Put_pre bx).trans pre
    have pa := (Put_pre ab).trans pb
    have wt := w pa
    have eq : block Y X.values.length 0 1 0 = block Y B.values.length 0 1 0 ++ add (b+4) v := by
      rw [sprig.len];unfold block
      rw [Nat.sub_zero,Nat.sub_zero,List.range_add,List.map_append,List.map_map]
      congr 1
      apply seq_ext (by simp [add])
      intro d hd
      rw [List.length_map,List.length_range] at hd
      rw [List.getElem?_map,List.getElem?_range hd,Option.map_some,Option.getD_some,Function.comp_apply,
        Nat.zero_add,low_step sprig pre wt hd,add,List.getElem?_map,List.getElem?_eq_getElem hd];rfl
    rw [eq,ih₂ (.inr ⟨slope,w⟩) ab pb,show A.values.length = U.values.length+1 by simp [show A.values = _ from ua],
      block_more,wt,ih₁ e tu ((Put_pre ua).trans pa)]
    simp only [branch,List.append_assoc]

theorem Wood.first (c : Wood a b l r) (ne : l ≠ []) : [a+3] <+: l := by
  induction c with
  | nil => contradiction
  | @snoc a b l r u f v c k lo ih _ =>
    by_cases t : l = []
    · rw [t,List.nil_append,branch,List.append_assoc];exact List.prefix_append ..
    exact (ih t).trans (List.prefix_append ..)

theorem Wood.header (c : Wood 1 3 l r) (b : Generic.Header p h) (x : Put p l X) : Generic.Header X (h ++ r) := by
  refine ⟨Layers.high_after b.high x c.high.1,fun _ e => (List.mem_append.mp e).elim (b.floor _) (c.high.2 _),?_⟩
  intro Y pre
  have e : p.values ++ [4] <+: Y.values := by
    apply List.IsPrefix.trans _ pre
    rw [show X.values = _ from x,List.append_assoc]
    by_cases z : l=[]
    · simp [z]
    obtain ⟨q,f⟩ := (c.first z).trans (List.prefix_append _ [4])
    exact ⟨q,by rw [List.append_assoc,f]⟩
  rw [c.blocks (.inl ⟨rfl,rfl,rfl,b.high⟩ : Up p 1 3 0) x ((List.prefix_append _ _).trans pre),b.init e,List.append_assoc]

end ZeroY.IBMS.Seven.Deep
