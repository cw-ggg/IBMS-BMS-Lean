import R5IBSevenBlock

/-! 所有正参数子项在同一固定普通上界中的逐项平移。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More LocalFreeze
set_option autoImplicit false
variable {X Y A B T U D s p z : Expr} {k m : Nat} {l r : Sequence}

theorem stemFour (hp : Price.High p.values 4) (hx : Put p [4] X) : Stem X 4 p.values.length := by
  have bp : Base p := ⟨hp.1,fun j a b => (by decide : 3 ≤ 4).trans (hp.2 j a b)⟩
  refine ⟨put_base bp hx (by simp),by decide,put_at_node hx,.inr (by simp [show X.values = _ from hx]),?_⟩
  intro z pre
  have f := four_at hp hx pre
  refine ⟨.inr (.single f.1),?_⟩
  rintro j (rfl|anc)
  · have len := (put_at_node hx).1.trans_le pre.length_le
    exact .inr (by change 2 ≤ StrictPath.V z 1 _; rw [(StrictPath.root_column (a:=z) len f.1 f.2 (by decide : 1+2 ≤ 4)).1]; decide)
  exact .inl (Gap.root_only f.1 anc)

theorem stemSeven (hs : Base s) (hu : Put s ([3] ++ l) U) (hl : ∀ v ∈ l, 7 ≤ v)
    (hy : Put U [7] Y) : Stem Y 7 U.values.length := by
  obtain ⟨e,a,b⟩ := split_put hu
  have st := (stem_base hs).extend (b:=3) le_rfl (fun _ => rfl) (l:=[]) (by simp) (by simp) a
  exact st.extend (by decide : 3+2 ≤ 7) (by omega) b hl hy

def startList (k : Nat) := [2,k+2,k+4,k+2,6,10]

theorem start_site (hk : 5 ≤ k) (hp : p.values = Gap.A k 2)
    (hd : Put p ([4] ++ Next.source_list k) D) :
    Inside D 2 5 5 := by
  have e : D.values = [1,k,k+2,k,4,6,k+6,k+8,k+6,10,14] := by rw [show D.values = _ from hd,hp];rfl
  obtain ⟨a,pa,av⟩ := split_put hd
  have st := stemFour (high_base (by omega) hp) pa
  have al : a.values.length = 5 := by rw [show a.values = _ from pa,hp];rfl
  obtain ⟨f,g⟩ := lift_mark (p:=p) (a:=3) st (l:=[k+6,k+8,k+6,10,14]) av
  rw [al] at f g
  have len : D.values.length = 11 := by rw [e];rfl
  have p9 : P D.values 0 9 = some 5 := by
    apply initial (by decide) (by rw [e];exact (by decide : 6 < 10))
    intro j lo hi
    rw [e];rcases show j=6 ∨ j=7 ∨ j=8 by omega with rfl|rfl|rfl <;> simp <;> omega
  have p10 : P D.values 0 10 = some 9 := initial (by decide) (by rw [e];exact (by decide : 10 < 14)) (by intros;omega)
  have v9 : V D.values 1 9 = 4 := by rw [step (r:=0) (by omega),p9,e];rfl
  have v10 : V D.values 1 10 = 4 := by rw [step (r:=0) (by omega),p10,e];rfl
  have p1 : P D.values 1 10 = some 5 := by
    refine next_iff.mpr ⟨.tail (.single p10) p9,by rw [f,v10];decide,?_⟩
    intro i h lt
    rcases ancestor_eq_or_below_parent p10 h with rfl|d
    · rw [v9,v10] at lt;omega
    rcases ancestor_eq_or_below_parent p9 d with rfl|u
    · exact le_rfl
    exact (ancestor_lt (left _ _) u).le
  have v2 : V D.values 2 10 = 2 := by rw [step (r:=1) (by omega),p1];simp [f,v10]
  have st' : Site D 10 5 2 := ⟨by omega,p1,Gap.keep p1 (by rw [v2,g];decide),f,v10⟩
  exact ⟨st'.site,by decide,len⟩

theorem init_front (hk : 5 ≤ k) (h : Put s (sevenTarget k) z) :
    ∃ u, Front Match 17 1 s s u u ∧ Put u [17] z ∧ Wide 17 u := by
  have eq : Put s (head k ++ [7,9,k+9,k+11,k+9,13,17]) z := by
    simpa [Put,sevenTarget,reachList,Nat.add_comm 9,Nat.add_assoc] using h
  obtain ⟨a,sa,az⟩ := split_put eq
  obtain ⟨u,au,uz⟩ := split_last (l:=[7,9,k+9,k+11,k+9,13]) (k:=17) az
  obtain ⟨v,av,vu⟩ := split_last (l:=[7,9,k+9,k+11,k+9]) (k:=13) au
  obtain ⟨b,ab,bv⟩ := split_put (l:=[7]) (u:=[9,k+9,k+11,k+9]) av
  obtain ⟨c,bc,cv⟩ := split_put (l:=[9]) (u:=[k+9,k+11,k+9]) bv
  obtain ⟨j,cj,jv⟩ := split_last (l:=[k+9,k+11]) (k:=k+9) cv
  obtain ⟨d,cd,dj⟩ := split_last (l:=[k+9]) (k:=k+11) cj
  have ga : Grove Match (k+9) 0 d d j j := leaf empty_pair le_rfl (Nat.zero_le _) (by omega) .nil dj dj
  have gb : Grove Match 9 (k+9) c c j j :=
    .snoc (by omega) le_rfl (by omega) .nil cd cd ga empty_pair (by simp [Put,shift,Expr.empty])
      (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)
  have gc : Grove Match 9 13 c c v v := leaf empty_pair (by omega) (by omega) (by omega) gb jv jv
  have tip : Front Match 17 9 c c u u := .branch (by decide) (by decide) gc vu vu
    (.tip (by decide) (by decide) .nil)
  obtain ⟨e,f,se,sf,g⟩ := canopy (by omega) sa sa
  refine ⟨u,.branch le_rfl (by simp) .nil se sf (.branch (by decide) (by decide) g ab ab
    (.branch le_rfl (by decide) .nil bc bc tip)),uz,?_⟩
  exact ⟨13,back_eq (u:=v.values) (v:=[]) (by simpa using show u.values = _ from vu) (by decide) (by simp),by decide⟩

theorem z_child (hk : 5 ≤ k) (hs : Base s) (h : Put s (sevenTarget k) z) (m : Nat) :
    Pair Match s s (expandY z m) (expandY z m) := by
  obtain ⟨u,f,uz,w⟩ := init_front hk h
  cases m with
  | zero => rw [zero_put uz];exact (f.cases_leaf empty_pair hs hs uz uz).1
  | succ m => exact wide_pair hs hs f uz uz w empty_pair m

theorem one_branch (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (hd : Put p ([4] ++ Next.source_list k) D)
    (hs : Base s) (h : Put s (sevenTarget k) z) (m : Nat) :
    ∃ l, Low l ∧ Put p ([4] ++ add 4 l) (expandY D m) ∧
      Put s (head k ++ [7] ++ add 7 l) (expandY z m) ∧
      Pair Match s s (expandY z m) (expandY z m) := by
  obtain ⟨a,pa,ad⟩ := split_put hd
  obtain ⟨b,sb,bz⟩ := split_put (l:=head k ++ [7]) (u:=reachList 9 k) h
  obtain ⟨u,su,ub⟩ := split_put sb
  have st := stemSeven (l:=[k+3,k+5,k+3]) hs su (by simp;omega) ub
  have low : Low (startList k) := by simp [Low,startList]
  have xl : Hang a D 4 p.values.length (startList k) :=
    ⟨stemFour (high_base (by omega) hp) pa,ad,low,by simp [show a.values = _ from pa]⟩
  have yl : Hang b z 7 u.values.length (startList k) := by
    refine ⟨st,?_,low,by simp [show b.values = _ from ub]⟩
    simpa [Put,startList,add,reachList,Nat.add_assoc,Nat.add_comm 9] using bz
  have s0 : Inside D 2 (a.values.length+0) 5 := by
    rw [show a.values.length+0 = 5 by rw [show a.values = _ from pa,hp];rfl]
    exact start_site hk hp hd
  cases m with
  | succ m =>
    obtain ⟨l,f,g,_⟩ := xl.copy yl s0 m
    exact ⟨l,f.low,put_join pa f.put,put_join sb g.put,z_child hk hs h _⟩
  | zero =>
    have eq (c : Nat) (x z : Expr) (h : Put x (add c (startList k)) z) :
        Put x (add c [2,k+2,k+4,k+2,6]) (expandY z 0) := by
      have e : z.values = (x.values ++ add c [2,k+2,k+4,k+2,6]) ++ [10+c] := by
        rw [show z.values = _ from h,List.append_assoc];rfl
      rw [Put,expandY_zero];change z.values.take _ = _;rw [e,List.length_append,List.length_singleton,Nat.add_sub_cancel,List.take_left]
    exact ⟨_,by simp [Low],put_join pa (eq 4 a D xl.put),put_join sb (eq 7 b z yl.put),z_child hk hs h _⟩

theorem fixed_children (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (hx : Put p [4,7] X) :
    ∃ s z, Base s ∧ rank p ≤ Normalization.rank s ∧ Put s (sevenTarget k) z ∧
      Normalization.rank z < Normalization.rank p ∧ ∀ m, ∃ l, Low l ∧
      Put p ([4] ++ add 4 l) (I X (m+1)) ∧ Put s (head k ++ [7] ++ add 7 l) (expandY z m) ∧
      Pair Match s s (expandY z m) (expandY z m) := by
  obtain ⟨s,z,b,cmp,g,lt⟩ := fixed_cap hk hp
  obtain ⟨d,hd,_,eq⟩ := Next.origin_seven hk hp hx
  refine ⟨s,z,b,cmp,g,lt,?_⟩
  intro m
  rw [(eq m).2.1]
  exact one_branch hk hp hd b g m

end ZeroY.IBMS.Seven
