import R5IBSevenGeneric

/-! 前缀加 (4,7) 时，首块尾部恰好添 (7,11)。 -/
namespace ZeroY.IBMS.Seven.Generic
open Tree Gap Lift Forest Price RankBridge More Relation LocalFreeze
set_option autoImplicit false
variable {p s H A B E X Y T U : Expr} {k i j : Nat} {l r h : Sequence}

theorem start (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) : Header p [k+3,k+5,k+3] := by
  refine ⟨high_base (by omega) hp,by simp;omega,?_⟩
  intro X pre
  rw [hp] at pre ⊢
  refine seq_ext rfl ?_
  intro j hj
  have lt : j < 4 := by simpa [block,Gap.A] using hj
  rw [block,List.getElem?_map,List.getElem?_range (show j < (Gap.A k 2).length-0 from lt),Option.map_some,
    Option.getD_some,Nat.zero_add];exact w_head (by omega) pre lt

theorem two_nodes (hp : Price.High p.values 4) (px : Put p [4,7] X) (pre : X.values <+: Y.values) :
    let n := p.values.length
    W Y 0 1 0 n = 7 ∧ W Y 0 1 0 (n+1) = 11 ∧ P Y.values 0 (n+1) = some n ∧
      P Y.values 1 (n+1) = some 0 ∧ V Y.values 1 (n+1) = 3 := by
  obtain ⟨a,pa,ax⟩ := split_put (l:=[4]) (u:=[7]) px
  have e : a.values.length = p.values.length+1 := by simp [show a.values = _ from pa]
  obtain ⟨old,four⟩ := four_at hp pa ((Put_pre ax).trans pre)
  have seven := head_val ax pre
  rw [e] at seven
  dsimp only
  have par : P Y.values 0 (p.values.length+1) = some p.values.length :=
    initial (Nat.lt_succ_self _) (four.trans_lt ((by decide : 4 < 7).trans_eq seven.symm)) (by intros;omega)
  have hi := valid par
  have pos := hp.1
  have one : V Y.values 1 (p.values.length+1) = 3 := by
    rw [step (r:=0) hi,par];simp [seven,four]
  have one0 : V Y.values 1 0 = 1 := StrictPath.V_zero Y _ (by omega)
  have low : P Y.values 1 (p.values.length+1) = some 0 := by
    refine next_iff.mpr ⟨.tail (.single par) old,by rw [one0,one];decide,?_⟩
    intro i anc lt
    rcases ancestor_eq_or_below_parent par anc with rfl|y
    · have v : V Y.values 1 p.values.length = 3 :=
        (StrictPath.root_column (a:=Y) (by omega) old four (by decide : 1+2 ≤ 4)).1
      rw [v,one] at lt;omega
    exact (Gap.root_only old y).le
  have f := w_large (valid old) old four le_rfl
  have high : LocalFreeze.High Y 0 1 (p.values.length+1) := (high_root low).mpr (by omega)
  refine ⟨f,?_,par,low,one⟩
  rw [W_step (by omega) par,inc_high high,one,f]

theorem Header.next (b : Header p h) (px : Put p [4,7] X) : Header X (h ++ [7,11]) := by
  have hi : Price.High X.values 4 := by
    have e := b.high
    refine ⟨e.1.trans_le (Put_pre px).length_le,?_⟩
    intro j hj hl
    rw [show X.values = _ from px]
    rcases lt_or_ge j p.values.length with lt|ge
    · rw [List.getElem?_append_left lt];exact e.2 j hj lt
    rw [show X.values = _ from px,List.length_append] at hl
    rw [List.getElem?_append_right ge,List.getElem?_eq_getElem (by omega),Option.getD_some]
    exact (show ∀ z ∈ [4,7], 4 ≤ z by simp) _ (List.getElem_mem _)
  refine ⟨hi,by simp;rintro i (e|rfl|rfl);exact b.floor i e;decide;decide,?_⟩
  intro Y pre
  have pre' := (List.prefix_append X.values [4]).trans pre
  obtain ⟨f,g,_⟩ := two_nodes b.high px pre'
  have pref : p.values ++ [4] <+: Y.values := by
    apply List.IsPrefix.trans _ pre';rw [show X.values = _ from px];exact ⟨[7],by simp⟩
  rw [show X.values.length = p.values.length+1+1 by simp [show X.values = _ from px],block_more,g,
    block_more,f,b.init pref];simp

theorem Header.plus (b : Header p h) (px : Put p [4,7] X) :
    block X (p.values.length+1) 0 1 p.values.length = add 3 (([3] ++ h) ++ [7]) := by
  obtain ⟨a,pa,ax⟩ := split_put (l:=[4]) (u:=[7]) px
  have pre := Put_pre ax
  obtain ⟨f,_⟩ := two_nodes b.high px (List.prefix_refl _)
  have four := (four_at b.high pa pre).2
  have old := b.init (show p.values ++ [4] <+: X.values from (Eq.trans pa rfl) ▸ pre)
  rw [← old,← f,← block_more]
  have hi := (b.next px).high
  have len : X.values.length = p.values.length+2 := by simp [show X.values = _ from px]
  have eq (i : Nat) (lt : i < p.values.length+1) : W X 0 1 p.values.length i = W X 0 1 0 i + 3 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases Nat.eq_zero_or_pos i with rfl|gt
      · rw [W_root,four,w_zero hi.1]
      cases e : P X.values 0 i with
      | none =>
        have v : V X.values 0 i = 1 := (none_iff X.legal (by omega)).mp e
        have u : 4 ≤ V X.values 0 i := hi.2 i gt (by omega);omega
      | some j =>
        have := left _ _ e
        rw [W_step gt e,W_step (b:=0) gt e,ih j this (by omega)];omega
  simp only [block,add,List.map_map,Function.comp_def,Nat.sub_zero,Nat.zero_add]
  exact List.map_congr_left (fun _ h => eq _ (List.mem_range.mp h))

def startTail (h : Sequence) := [2] ++ h.map (· - 1) ++ [6,10]

theorem Header.entry (b : Header p h) : Low (startTail h) := by
  constructor
  · intro t ht
    simp [startTail] at ht
    rcases ht with rfl|(⟨i,hi,rfl⟩|rfl|rfl) <;> first | decide | have := b.floor i hi;omega
  simp [startTail]

theorem Header.origin (b : Header p h) (px : Put p [4,7] X) :
    ∃ D, Put p ([4] ++ add 4 (startTail h)) D ∧ ∀ m, I X (m+1) = expandY D m := by
  obtain ⟨f,_,par,one,v⟩ := two_nodes b.high px (List.prefix_refl _)
  have hi := valid par
  have v0 (t : Nat) : V X.values t 0 = 1 := StrictPath.V_zero X _ (by omega)
  have v2 : V X.values 2 (p.values.length+1) = 2 := by
    rw [step (r:=1) hi,one];simp [v,v0]
  have site : Site X (p.values.length+1) 0 1 :=
    ⟨by simp [show X.values = _ from px],one,Gap.keep one (by rw [v2,v0];decide),v0 1,v⟩
  refine ⟨D site p.values.length,?_,LocalFreeze.identity site par⟩
  have eq : X.values.take (p.values.length+1) = p.values ++ [4] := by
    have e : X.values = p.values ++ [4] ++ [7] := by simp [show X.values = _ from px]
    rw [e,show p.values.length+1 = (p.values ++ [4]).length by simp,List.take_left]
  rw [Put,D];dsimp only
  obtain ⟨a,pa,ax⟩ := split_put (l:=[4]) (u:=[7]) px
  obtain ⟨p0,four⟩ := four_at b.high pa (Put_pre ax)
  have w : W X 0 1 p.values.length p.values.length = 10 := by
    rw [W_step b.high.1 p0,W_root,four]
    rw [W_step b.high.1 p0,w_zero (b.high.1.trans (valid p0))] at f
    omega
  rw [eq,b.plus px,w]
  have map : h.map (fun n => (n-1)+4) = h.map (· + 3) :=
    List.map_congr_left (fun i hi => by have := b.floor i hi;omega)
  simp [startTail,add,List.map_map,Function.comp_def,map]

end ZeroY.IBMS.Seven.Generic
