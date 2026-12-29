import R5IBNextOrigin

/-! 同一真普通后裔可容纳任意多份外树，每一份再容纳任意多对 7,9。 -/
namespace ZeroY.IBMS.Next
open Tree Price RankBridge StrictPath More Lift
set_option autoImplicit false
variable {s x : Expr} {k t h y : Nat} {u : Sequence}

theorem three_up (path : Path expandY s x) (hs : s.values = u ++ [t+1])
    (site : expansionSite s.values = some (h,y)) (high : 2 ≤ h)
    (len : y+1 < s.values.length-1) (v : StrictPath.V s 1 (s.values.length-1) = 5)
    (q : mountainParent s.values 1 (y+1) = some y) :
    Below expandY x (u ++ [t,t+3]) := by
  let F : Freeze := ∅
  have hf : Accepted s (1+1) F := .inl rfl
  have eq : expandY s 2 = frozen s F 2 := (frozen_empty ..).symm
  have l : s.values.length-1+1 < s.values.length-1+2*(s.values.length-1-y) := by omega
  have e := copy_rec site (m:=1) hf (by omega : 0 < h) l
  rw [next_parent site hf,Option.map_some,Option.getD_some] at e
  have e₁ := copy_rec site (m:=1) hf (by omega : 1 < h) l
  have par := frozenParent_at s F 1 y 0 1 _ rfl (show 1 < s.values.length-1-y by omega)
  simp only [Nat.zero_mul,Nat.add_zero,one_ne_zero,↓reduceIte,q,lt_self_iff_false,
    Nat.zero_add,Nat.one_mul,Nat.add_sub_of_le (by omega : y ≤ s.values.length-1),Option.map_some] at par
  have pos (r j : Nat) (hj : j < s.values.length-1+2*(s.values.length-1-y)) :
      0 < W s F h y 2 r j := by
    have lt : j < (frozenRow s F h y 2 r).length := by rw [frozenRow_length site]; exact hj
    rw [W,List.getElem?_eq_getElem lt,Option.getD_some]
    exact (frozenRow_legal site F 2 r).1 _ (List.getElem_mem _)
  have big : 3 ≤ W s F h y 2 1 (s.values.length-1+1) := by
    rw [par] at e₁
    have := pos 2 _ l
    have b := first_value site hf (by omega : 1 ≤ h) _ le_rfl
    rw [if_pos rfl,v] at b
    rw [if_neg (show (1,y+1) ∉ F by simp [F]),Option.map_some,Option.getD_some] at e₁
    simp only [Nat.reduceAdd] at e₁ b
    omega
  have len' : s.values.length-1 = u.length := by simp [hs]
  have last : V s 0 (s.values.length-1) = t+1 := by
    change s.values[s.values.length-1]?.getD 0 = _
    rw [len',hs,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have e₀ := first_value site (m:=1) hf (Nat.zero_le _) _ le_rfl
  rw [if_pos rfl,last] at e₀
  rw [len'] at e big e₀
  have h₀ : W s F h y 2 0 u.length = t := Nat.succ.inj e₀
  have h₁ : t+3 ≤ W s F h y 2 0 (u.length+1) := by simp only [Nat.reduceAdd] at e; omega
  have pre := List.prefix_iff_eq_take.mp (frozen_prefix s F (by decide : 0 ≤ 2))
  change (expandY s 0).values = (frozen s F 2).values.take (expandY s 0).values.length at pre
  rw [expandY_zero] at pre
  change s.values.take (s.values.length-1) = (frozen s F 2).values.take (s.values.take (s.values.length-1)).length at pre
  rw [len',hs,List.take_left] at pre
  have lx : u.length + 1 < (frozen s F 2).values.length := by rw [frozen_at_site site,frozenRow_length site,← len']; exact l
  have pref : (u ++ [t]) ++ [W s F h y 2 0 (u.length+1)] <+: (frozen s F 2).values := by
    rw [List.prefix_iff_eq_take,List.length_append,List.length_append,List.length_singleton,List.length_singleton,
      take_step _ _ lx,take_step _ u.length (by omega),← pre,frozen_at_site site]
    unfold W at h₀; rw [h₀]; rfl
  have d : Below expandY x (frozen s F 2).values := ⟨_,rfl,(show Path expandY (frozen s F 2) s from eq ▸ path_expand expandY s 2).trans path⟩
  simpa using (d.prefix ordinary pref).lower ordinary ordinary_two (by omega : 0 < t+3) h₁

theorem crown_ten (hk : 5 ≤ k) (hs : Base s) (hx : Put s (crown k) x) :
    Below expandY x (s.values ++ head k ++ [7,10]) := by
  have eq : x.values = s.values ++ [3,k+3,k+5,k+3,8] := hx
  let i := s.values.length
  have len : x.values.length-1 = i+4 := by simp [eq,i]
  have e (j : Nat) : x.values[i+j]?.getD 0 = [3,k+3,k+5,k+3,8][j]?.getD 0 := by
    rw [eq,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  have c : x.values[i]?.getD 0 = 3 := e 0
  have l : x.values[i+4]?.getD 0 = 8 := e 4
  have v : x.values[i+1]?.getD 0 = k+3 := e 1
  obtain ⟨_,a,b⟩ := above_three (v:=[k+3,k+5,k+3,8]) hs hx
  change Gap.V x.values 1 i = 2 at a
  change Gap.V x.values 2 i = 1 at b
  have p : Gap.P x.values 0 (i+4) = some i := by
    apply Gap.initial (by omega) (by omega)
    intro j lo hi
    have u : x.values[i+2]?.getD 0 = k+5 := e 2
    have w : x.values[i+3]?.getD 0 = k+3 := e 3
    rcases show j=i+1 ∨ j=i+2 ∨ j=i+3 by omega with rfl|rfl|rfl <;> omega
  have p' : Gap.P x.values 0 (i+1) = some i := Gap.initial (by omega) (by omega) (by intros; omega)
  have q' : Gap.P x.values 1 (i+1) = some i := by
    apply Gap.keep p'
    rw [Gap.step (j:=i+1) (r:=0) (by omega),p',a]
    change 2 < x.values[i+1]?.getD 0 - x.values[i]?.getD 0; omega
  have hi : i+4 < x.values.length := by omega
  have v₁ : Gap.V x.values 1 (i+4) = 5 := by
    rw [Gap.step (r:=0) hi,p]; change x.values[i+4]?.getD 0 - x.values[i]?.getD 0 = _; omega
  have p₁ := Gap.keep p (by rw [a,v₁]; decide)
  have v₂ : Gap.V x.values 2 (i+4) = 3 := by rw [Gap.step (r:=1) hi,p₁]; simp [v₁,a]
  have p₂ := Gap.keep p₁ (by rw [b,v₂]; decide)
  have v₃ : Gap.V x.values 3 (i+4) = 2 := by rw [Gap.step (r:=2) hi,p₂]; simp [v₂,b]
  have v₀ : Gap.V x.values 3 i = 1 := by
    rw [Gap.step (r:=2) (by omega), (Gap.none_iff x.legal (by omega)).mpr b]
  have p₃ := Gap.keep p₂ (by rw [v₀,v₃]; decide)
  have site : expansionSite x.values = some (3,i) := by
    rw [site_iff_unitDifference,UnitDifference,len]
    exact ⟨p₃,by change Gap.V x.values 3 (i+4) - Gap.V x.values 3 i = 1; omega⟩
  exact three_up .refl (by simpa [Put,crown] using hx : x.values = s.values ++ head k ++ [7+1])
    site (by decide) (by omega) (by rw [len];exact v₁) q'

theorem crown_many (hk : 5 ≤ k) (hx : Put s (entry k) x) : Below expandY x (s.values ++ (crown k ++ [5,4])) := by
  have b : Below expandY x ((s.values ++ [3,k+3]) ++ [k+6]) := ⟨x,by simpa [Put,entry] using hx,.refl⟩
  have c := b.pair ordinary ordinary_two (by omega : 0 < k+3+1) (by omega : k+3+1 ≤ k+5) (by omega)
  have d : Below expandY x ((s.values ++ [3]) ++ [k+3] ++ [k+5] ++ [k+3+1]) := by simpa using c
  have e : Below expandY x ((s.values ++ head k) ++ [k+5]) := by
    simpa [head] using again ordinary_agrees d (by simp) 1
  have v : Below expandY x (s.values ++ crown k ++ [6]) := by
    simpa [crown] using e.pair ordinary ordinary_two (by decide : 0 < 6) (by decide : 6 ≤ 8) (by omega)
  simpa using v.pair ordinary ordinary_two (by decide : 0 < 4) (by decide : 4 ≤ 5) (by decide)

def repeatSeq (w : Sequence) (n : Nat) := (List.range n).flatMap (fun _ => w)

theorem repeat_step (w : Sequence) (n : Nat) : repeatSeq w (n+1) = repeatSeq w n ++ w := by
  rw [repeatSeq,List.range_succ,List.flatMap_append,List.flatMap_singleton];rfl

theorem repeat_pre (w : Sequence) (n : Nat) : repeatSeq w (n+1) = w ++ repeatSeq w n := by
  simp [repeatSeq,List.range_succ_eq_map,List.flatMap_map]

theorem repeat_mem {a : Nat} {w : Sequence} {n : Nat} (b : a ∈ repeatSeq w n) : a ∈ w := by
  obtain ⟨_,_,e⟩ := List.mem_flatMap.mp b;exact e

theorem pair_room (hk : 5 ≤ k) (hs : Base s) (hx : Put s (crown k) x) (n : Nat) :
    Below expandY x (s.values ++ (head k ++ repeatSeq [7,9] n) ++ [7,9]) := by
  have ten : Below expandY x (s.values ++ head k ++ [7] ++ [10]) := by simpa using crown_ten hk hs hx
  have pair : Below expandY x (s.values ++ head k ++ [7] ++ [9] ++ [7+1]) := by
    simpa using ten.pair ordinary ordinary_two (by decide : 0 < 8) (by decide : 8 ≤ 9) (by decide)
  have h := again ordinary_agrees pair (by simp) n
  have span : Below expandY x (s.values ++ head k ++ repeatSeq [7,9] (n+1)) := by
    rw [repeat_pre];simpa [repeatSeq] using h
  rw [repeat_step] at span; simpa using span

def charge (k : Nat) := crown k ++ [5]

theorem full_room (hk : 5 ≤ k) (hx : Put s (entry k) x) (n : Nat) :
    Below expandY x (s.values ++ repeatSeq (charge k) n) := by
  cases n with
  | zero => exact ⟨s,by simp [repeatSeq],ordinary.path_prefix (Put_pre hx)⟩
  | succ n =>
    have h : Below expandY x (s.values ++ [3] ++ [k+3,k+5,k+3,8,5] ++ [3+1]) := by
      simpa [crown,head] using crown_many hk hx
    rw [repeat_pre]
    simpa [charge,crown,head,repeatSeq] using again ordinary_agrees h (by simp; omega) n

end ZeroY.IBMS.Next
