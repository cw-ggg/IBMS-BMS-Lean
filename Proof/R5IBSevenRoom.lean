import R5IBSevenSeries

/-! 固定普通上界内的多对空间。正行复制首两项的差至少为 5。 -/
namespace ZeroY.IBMS.Seven.Generic
open Tree Price RankBridge More Relation StrictPath
set_option autoImplicit false
variable {s x p T X : Expr} {k i j d y a t h : Nat} {u v : Sequence}
theorem five_up (path : Path expandY s x) (hs : s.values = u ++ [t+1])
    (site : expansionSite s.values = some (h,y)) (high : 2 ≤ h)
    (len : y+1 < s.values.length-1) (v : StrictPath.V s 1 (s.values.length-1) = 5)
    (q : mountainParent s.values 1 (y+1) = some y) :
    Below expandY x (u ++ [t,t+5]) := by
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
  have big : 5 ≤ W s F h y 2 1 (s.values.length-1+1) := by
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
  have h₁ : t+5 ≤ W s F h y 2 0 (u.length+1) := by simp only [Nat.reduceAdd] at e; omega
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
  simpa using (d.prefix ordinary pref).lower ordinary ordinary_two (by omega : 0 < t+5) h₁

theorem increase (st : Lift.Stem s (a+1) p.values.length) (len : 0 < v.length)
    (hi : ∀ b ∈ v, a+3+5 ≤ b) (hx : Put s ([a+3] ++ v ++ [a+3+5]) x) :
    Below expandY x (s.values ++ [a+3] ++ v ++ [a+3+4,a+3+9]) := by
  let b := a+3
  let i := s.values.length
  let j := i+1+v.length
  have eq : x.values = s.values ++ [b] ++ v ++ [b+5] := by simpa [Put,b] using hx
  have last : x.values.length-1 = j := by simp [eq,j,i];omega
  have c : x.values[i]?.getD 0 = b := by
    rw [eq,List.append_assoc,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have l : x.values[j]?.getD 0 = b+5 := by
    rw [eq,show j = (s.values ++ [b] ++ v).length by simp [i,j];omega,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have large (q : Nat) (lo : i < q) (lt : q < j) : b+5 ≤ x.values[q]?.getD 0 := by
    rw [eq,List.getElem?_append_left (by simp [j,i] at *;omega),List.getElem?_append_right (by simp [j,i] at *;omega),
      List.getElem?_eq_getElem (by simp [j,i] at *;omega),Option.getD_some]
    exact hi _ (List.getElem_mem _)
  have w := large (i+1) (by omega) (by unfold j;omega)
  obtain ⟨e1,e2⟩ := lift_mark st (l:=v++[a+3+5]) (x:=x) (by simpa only [List.append_assoc] using hx)
  change Gap.V x.values 1 i = 2 at e1
  change Gap.V x.values 2 i = 1 at e2
  have gt : i+1 < j := by unfold j;omega
  have par : Gap.P x.values 0 j = some i := by
    apply Gap.initial (by omega) (by omega)
    intro r lo lt;rw [l];exact large r lo lt
  have p' : Gap.P x.values 0 (i+1) = some i := Gap.initial (by omega) (by omega) (by intros; omega)
  have q' : Gap.P x.values 1 (i+1) = some i := by
    apply Gap.keep p'
    rw [Gap.step (j:=i+1) (r:=0) (by omega),p',e1]
    change 2 < x.values[i+1]?.getD 0 - x.values[i]?.getD 0; omega
  have hi : j < x.values.length := by omega
  have v₁ : Gap.V x.values 1 j = 5 := by
    rw [Gap.step (r:=0) hi,par]; change x.values[j]?.getD 0 - x.values[i]?.getD 0 = _; omega
  have p₁ := Gap.keep par (by rw [e1,v₁]; decide)
  have v₂ : Gap.V x.values 2 j = 3 := by rw [Gap.step (r:=1) hi,p₁]; simp [v₁,e1]
  have p₂ := Gap.keep p₁ (by rw [e2,v₂]; decide)
  have v₃ : Gap.V x.values 3 j = 2 := by rw [Gap.step (r:=2) hi,p₂]; simp [v₂,e2]
  have v₀ : Gap.V x.values 3 i = 1 := by
    rw [Gap.step (r:=2) (by omega), (Gap.none_iff x.legal (by omega)).mpr e2]
  have p₃ := Gap.keep p₂ (by rw [v₀,v₃]; decide)
  have site : expansionSite x.values = some (3,i) := by
    rw [site_iff_unitDifference,UnitDifference,last]
    exact ⟨p₃,by change Gap.V x.values 3 j - Gap.V x.values 3 i = 1; omega⟩
  exact five_up .refl (t:=b+4) eq site (by decide) (by omega) (by rw [last];exact v₁) q'

end ZeroY.IBMS.Seven.Generic
