import R5IBMoreNative

/-! 端点 P(4,6) 与右侧的普通支撑。 -/
namespace ZeroY.IBMS.More
open Price Tree Lift RankBridge StrictPath
set_option autoImplicit false

variable {p s x z : Expr} {k t h y : Nat} {u : Sequence} {E : Expr → Nat → Expr}

def crown (k : Nat) := head k ++ [8]

theorem two_up (L : Laws E) (H : Two E) (path : Path E s x) (hs : s.values = u ++ [t+1])
    (site : expansionSite s.values = some (h,y)) (high : 2 ≤ h)
    (len : y+1 < s.values.length-1) (q : mountainParent s.values 1 (y+1) = some y) :
    Below E x (u ++ [t,t+2]) := by
  obtain ⟨F,hf,eq⟩ := H s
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
  have big : 2 ≤ W s F h y 2 1 (s.values.length-1+1) := by
    rw [par] at e₁
    have := pos 2 _ l
    have := pos 1 y (by omega)
    have := pos 1 (s.values.length-1) (by omega)
    split at e₁ <;> simp only [Nat.reduceAdd,Option.map_some,Option.getD_some] at e₁ <;> omega
  have len' : s.values.length-1 = u.length := by simp [hs]
  have last : V s 0 (s.values.length-1) = t+1 := by
    change s.values[s.values.length-1]?.getD 0 = _
    rw [len',hs,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have e₀ := first_value site (m:=1) hf (Nat.zero_le _) _ le_rfl
  rw [if_pos rfl,last] at e₀
  rw [len'] at e big e₀
  have h₀ : W s F h y 2 0 u.length = t := Nat.succ.inj e₀
  have h₁ : t+2 ≤ W s F h y 2 0 (u.length+1) := by simp only [Nat.reduceAdd] at e; omega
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
  have d : Below E x (frozen s F 2).values := ⟨_,rfl,(show Path E (frozen s F 2) s from eq ▸ path_expand E s 2).trans path⟩
  simpa using (d.prefix L pref).lower L H (by omega : 0 < t+2) h₁

theorem seed_six (L : Laws E) (H : Two E) (M : Agrees E) (hk : 5 ≤ k) :
    Below E (Expr.seed k) (Gap.A k 2 ++ [4,6]) := by
  have high : Below E (Expr.seed k) ([1,k] ++ [b (k+1)-1]) :=
    ⟨_,(congrArg Expr.values (M _ _ (I_seed k 2))).trans (seed_two (by omega)),path_expand E (Expr.seed k) 2⟩
  have bound := b_lower (by omega : 4 ≤ k)
  have step : Below E (Expr.seed k) ([1] ++ [k] ++ [k+2] ++ [k+1]) :=
    high.pair L H (by omega : 0 < k+1) (by omega) (by rw [b_succ]; omega)
  have next : Below E (Expr.seed k) (Gap.A k 2 ++ [k+2]) := again M step (by simp) 1
  obtain ⟨s,e,path⟩ := next.lower L H (by decide : 0 < 5) (by omega)
  have f := Price.four (by omega : 4 ≤ k) s.legal (b:=5) ⟨[],e.symm⟩ (by decide) hk
  have len : s.values.length-1 = 4 := by rw [e]; rfl
  have site : expansionSite s.values = some (3,0) :=
    root_site (len.symm ▸ f.p4) (k:=5) (by rw [len,V,e]; rfl) (by decide)
  exact two_up L H path e site (by decide) (by omega) f.q1

theorem common_six (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, Put p [4,6] z ∧ IGenerated z ∧ YGenerated z := by
  obtain ⟨z,hz,pi⟩ := seed_six laws improved_two direct_agrees hk
  obtain ⟨w,hw,pb⟩ := seed_six ordinary ordinary_two ordinary_agrees hk
  rw [show w = z from Expr.ext (hw.trans hz.symm)] at pb
  exact ⟨_,by rw [Put,hp,hz],(generated_iff _).mpr ⟨_,pi⟩,(ordinary_domain _).mpr ⟨_,pb⟩⟩

theorem crown_five (hk : 5 ≤ k) (hx : Put s (entry k) x) : Below expandY x (s.values ++ (crown k ++ [5])) := by
  have b : Below expandY x ((s.values ++ [3,k+3]) ++ [k+6]) := ⟨x,by simpa [Put,entry] using hx,.refl⟩
  have c := b.pair ordinary ordinary_two (by omega : 0 < k+3+1) (by omega : k+3+1 ≤ k+5) (by omega)
  have d : Below expandY x ((s.values ++ [3]) ++ [k+3] ++ [k+5] ++ [k+3+1]) := by simpa using c
  have e : Below expandY x ((s.values ++ head k) ++ [k+5]) := by
    simpa [head] using again ordinary_agrees d (by simp) 1
  simpa [crown] using e.pair ordinary ordinary_two (by decide : 0 < 5) (by decide : 5 ≤ 8) (by omega)

theorem above_three (hs : Base s) {v : Sequence}
    (hx : Put s ([3] ++ v) x) :
    Gap.P x.values 0 s.values.length = some 0 ∧ Gap.V x.values 1 s.values.length = 2 ∧
    Gap.V x.values 2 s.values.length = 1 := by
  have pos := hs.1
  have lt : s.values.length < x.values.length := by simp [show x.values = _ from hx]
  have v3 : x.values[s.values.length]?.getD 0 = 3 := by
    rw [show x.values = _ from hx,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have v0 : x.values[0]?.getD 0 = 1 := V_zero x 0 (by omega)
  have p : Gap.P x.values 0 s.values.length = some 0 := by
    apply Gap.initial pos (by omega)
    intro j hj hl
    rw [v3,show x.values = _ from hx,List.getElem?_append_left hl]
    exact hs.2 _ hj hl
  obtain ⟨v1,p1⟩ := StrictPath.root_column (a:=x) lt p v3 (by decide : 1+2 ≤ 3)
  refine ⟨p,v1,?_⟩
  rw [Gap.step (r:=1) lt,Gap.P,p1]; change V x 1 s.values.length - V x 1 0 = _
  rw [v1,V_zero x _ (by omega)]

theorem crown_nine (hk : 5 ≤ k) (hs : Base s) (hx : Put s (crown k) x) :
    Below expandY x (s.values ++ head k ++ [7,9]) := by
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
  exact two_up ordinary ordinary_two .refl (by simpa [Put,crown] using hx : x.values = s.values ++ head k ++ [7+1])
    site (by decide) (by omega) q'

end ZeroY.IBMS.More
