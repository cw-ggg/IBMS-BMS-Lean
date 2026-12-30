import R5IBSevenBridge

/-! 把末 11 的上界落实为平移量 6 的重挂。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More LocalFreeze
set_option autoImplicit false
variable {p s T U A X Y : Expr} {k j n : Nat} {l r : Sequence}

theorem instance_shift (bs : Base s) (g : Put s ([3] ++ l) A) (high : ∀ i ∈ l, 7 ≤ i)
    (a : Put A [7] T) (u : Put T r U) (large : ∀ i ∈ r, 11 ≤ i) (b : Put U [11] Y) :
    let N := U.values.length
    let y := s.values.length
    P Y.values 0 N = some A.values.length ∧ P Y.values 1 N = some y ∧
    Site Y N y 2 ∧ V Y.values 0 y = 3 ∧ ∀ d < 2, P Y.values d y = some 0 := by
  obtain ⟨z,sz,za⟩ := split_put g
  have st := (stem_base bs).extend (b:=3) le_rfl (by simp) (l:=[]) (by simp) (by simp) sz
  have st' := stemSeven bs g high a
  have pre := (Put_pre u).trans (Put_pre b)
  obtain ⟨p,v7,v3⟩ := stem_parent st (by decide : 3+2 ≤ 7) (by decide) za high a pre
  have e7 := (st.node (by decide : 3+2 ≤ 7) (by decide) za high a pre).2
  have e3 := ((stem_base bs).node (by decide : 1+2 ≤ 3) (by simp) (l:=[]) (by simp) (by simp)
    sz ((Put_pre za).trans ((Put_pre a).trans pre))).2
  have r0 := (stem_parent (stem_base bs) (by decide : 1+2 ≤ 3) (by simp) (l:=[]) (by simp) (by simp)
    sz ((Put_pre za).trans ((Put_pre a).trans pre))).1
  have r1 := keep r0 (by rw [e3,show V Y.values 1 0 = 1 from StrictPath.V_zero _ _ (by have := valid r0;omega)];decide)
  have p0 := (stem_parent st' (by decide : 7+2 ≤ 11) (by decide) u large b (List.prefix_refl _)).1
  have e11 := (st'.node (by decide : 7+2 ≤ 11) (by decide) u large b (List.prefix_refl _)).2
  have p1 : P Y.values 1 U.values.length = some s.values.length := by
    refine next_iff.mpr ⟨.tail (.single p0) p,by rw [e3,e11];decide,?_⟩
    intro i anc lt
    rcases ancestor_eq_or_below_parent p0 anc with rfl|g
    · rw [e7,e11] at lt;omega
    rcases ancestor_eq_or_below_parent p g with rfl|h
    · exact le_rfl
    exact (ancestor_lt (left _ _) h).le
  have e2 : V Y.values 2 U.values.length = 2 := by rw [step (r:=1) (valid p0),p1];simp [e3,e11]
  have v2 : V Y.values 2 s.values.length = 1 := by
    rw [step (r:=1) (valid r0),r1];simp [e3,show V Y.values 1 0 = 1 from StrictPath.V_zero _ _ (by have := valid r0;omega)]
  refine ⟨p0,p1,⟨by simp [show Y.values = _ from b],p1,keep p1 (by rw [v2,e2];decide),e3,e11⟩,v3,?_⟩
  rintro (_|i) hi
  · exact r0
  obtain rfl : i = 0 := by omega
  exact r1

theorem bridge_bound (bs : Base s) (g : Put s ([3] ++ l) A) (high : ∀ i ∈ l, 7 ≤ i)
    (a : Put A [7] T) (u : Put T r U) (large : ∀ i ∈ r, 11 ≤ i) (b : Put U [11] Y)
    (x : Put U (add 6 ([3] ++ l ++ [7] ++ r ++ [11])) X) : Normalization.rank X ≤ Normalization.rank Y := by
  let v := [3] ++ l ++ [7] ++ r ++ [11]
  let L := v.map (· - 1)
  have vp : ∀ j ∈ v, 0 < j := by
    intro j hj
    simp [v] at hj
    rcases hj with rfl|q|rfl|q|rfl <;> first | decide | have := high _ q;omega | have := large _ q;omega
  have id1 : add 1 L = v := by
    unfold add L;rw [List.map_map]
    exact (List.map_congr_left (g:=id) (fun _ h => Nat.sub_add_cancel (vp _ h))).trans (List.map_id v)
  have low : Low L := by
    constructor
    · intro j hj
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hj
      simp [v] at hd
      rcases hd with rfl|q|rfl|q|rfl <;> first | decide | have := high _ q;omega | have := large _ q;omega
    simp [L,v]
  have peg : Peg s 1 0 := ⟨bs,by decide,(stem_base bs).place,(stem_base bs).clear,bs.2⟩
  have orig : Sprig s Y 1 0 L := ⟨peg,by rw [id1]; exact put_join (put_join (put_join g a) u) b,low,bs.1⟩
  have peg' := peg_after (stemSeven bs g high a) (by simp [show T.values = _ from a]) u
    (fun i h => by have := large _ h;omega)
  have copy : Sprig U X 7 A.values.length L := by
    refine ⟨peg',?_,low,peg'.place.1⟩
    rw [show add 7 L = add 6 v by rw [← id1];simp [add,List.map_map,Function.comp_def,Nat.add_assoc]]
    exact x
  obtain ⟨p0,p1,site,v3,par⟩ := instance_shift bs g high a u large b
  have len : U.values.length = s.values.length+(U.values.length-s.values.length) :=
    (Nat.add_sub_of_le (Put_pre (put_join (put_join g a) u)).length_le).symm
  have h : Bridge s U Y X A.values.length (U.values.length-s.values.length) L := by
    refine ⟨orig,copy,⟨site.site,by decide,?_⟩,len,b,v3,?_,?_,par⟩
    · rw [← len];simp [show Y.values = _ from b]
    · rw [←len];exact p0
    · rw [←len];exact p1
  exact h.bound

end ZeroY.IBMS.Seven
