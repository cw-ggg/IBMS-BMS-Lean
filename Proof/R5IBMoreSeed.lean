import R5IBFour
import R5IBFreeze
import R5IBTree

/-! 在两个实际生成域同时构造闭区间的右端。 -/
namespace ZeroY.IBMS.More
open Tree Price RankBridge StrictPath
set_option autoImplicit false

variable {E : Expr → Nat → Expr} {x z p : Expr} {k t a : Nat} {u v : Sequence}

def Agrees (E : Expr → Nat → Expr) : Prop :=
  ∀ z m, I z m = expandY z m → E z m = expandY z m

theorem ordinary_agrees : Agrees expandY := fun _ _ _ => rfl
theorem direct_agrees : Agrees I := fun _ _ h => h

theorem singles (m a : Nat) : (List.range m).flatMap (fun _ => [a]) = List.replicate m a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ,List.flatMap_append,ih,List.flatMap_singleton,List.replicate_succ']

theorem again (H : Agrees E) (b : Below E x (u ++ [a] ++ v ++ [a+1]))
    (hv : ∀ c ∈ v, a < c) (m : Nat) :
    Below E x (u ++ [a] ++ v ++ (List.range m).flatMap (fun _ => [a] ++ v)) := by
  obtain ⟨s,hs,path⟩ := b
  obtain ⟨eq,e⟩ := repeat_expand hs hv m
  exact ⟨E s m,(congrArg Expr.values (H _ _ e)).trans eq,(path_expand _ _ _).trans path⟩

/-- 若末列的底行边差至少为 2，两块展开时第二个新值严格大于第一个新值。 -/
theorem rise (L : Laws E) (H : Two E) (b : Below E x (u ++ [a] ++ v ++ [t+1]))
    (ha : a < t) (hv : ∀ c ∈ v, t+1 ≤ c) : Below E x (u ++ [a] ++ v ++ [t,t+1]) := by
  obtain ⟨s,hs,path⟩ := b
  let w := u ++ [a] ++ v
  have ht : 0 < t := by omega
  obtain ⟨h,y,site⟩ := site_exists hs ht
  have len : s.values.length-1 = w.length := by simp [hs,w]
  have mid : V s 0 u.length = a := by
    change s.values[u.length]?.getD 0 = _
    rw [hs,List.append_assoc,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have last : V s 0 (s.values.length-1) = t+1 := by
    change s.values[s.values.length-1]?.getD 0 = _
    rw [len,hs,List.getElem?_append_right (show w.length ≤ w.length from le_rfl),Nat.sub_self]; rfl
  have par : mountainParent s.values 0 (s.values.length-1) = some u.length := by
    apply bottom_parent (by simp [len,w]) (by omega)
    intro i lo hi
    rw [last]; change t+1 ≤ s.values[i]?.getD 0
    rw [len] at hi
    rw [hs,List.getElem?_append_left hi,List.getElem?_append_right (by simp; omega)]
    have lv : i - (u ++ [a]).length < v.length := by dsimp [w] at hi; simp at hi ⊢; omega
    rw [List.getElem?_eq_getElem lv,Option.getD_some]
    exact hv _ (List.getElem_mem _)
  have pos : 0 < h := by
    by_contra! le
    have ez : h = 0 := by omega
    subst h
    have e := (site_iff_unitDifference s 0 y).mp site
    rw [Option.some.inj (e.1.symm.trans par)] at e
    have bad : V s 0 (s.values.length-1) - V s 0 u.length = 1 := e.2
    omega
  obtain ⟨F,hf,eq⟩ := H s
  have root := expansionSite_root_lt site
  have l : s.values.length-1+1 < s.values.length-1+2*(s.values.length-1-y) := by omega
  have e := copy_rec site (m:=1) hf pos l
  rw [next_parent site hf,Option.map_some,Option.getD_some] at e
  have pp : 0 < W s F h y 2 1 (s.values.length-1+1) := by
    have lt : s.values.length-1+1 < (frozenRow s F h y 2 1).length := by rw [frozenRow_length site]; exact l
    rw [W,List.getElem?_eq_getElem lt,Option.getD_some]
    exact (frozenRow_legal site F 2 1).1 _ (List.getElem_mem _)
  have e₀ := first_value site (m:=1) hf (Nat.zero_le _) _ le_rfl
  rw [if_pos rfl,last] at e₀
  rw [len] at e pp e₀
  have h₀ : W s F h y 2 0 w.length = t := Nat.succ.inj e₀
  have h₁ : t+1 ≤ W s F h y 2 0 (w.length+1) := by simp only [Nat.reduceAdd] at e; omega
  have pre := List.prefix_iff_eq_take.mp (frozen_prefix s F (by decide : 0 ≤ 2))
  change (expandY s 0).values = (frozen s F 2).values.take (expandY s 0).values.length at pre
  rw [expandY_zero] at pre
  change s.values.take (s.values.length-1) = (frozen s F 2).values.take (s.values.take (s.values.length-1)).length at pre
  rw [len,hs,List.take_left] at pre
  have lx : w.length + 1 < (frozen s F 2).values.length := by rw [frozen_at_site site,frozenRow_length site,← len]; exact l
  have pref : (w ++ [t]) ++ [W s F h y 2 0 (w.length+1)] <+: (frozen s F 2).values := by
    rw [List.prefix_iff_eq_take,show (w ++ [t] ++ [W s F h y 2 0 (w.length+1)]).length = w.length+1+1 by simp only [List.length_append,List.length_singleton],
      take_step _ _ lx,take_step _ w.length (by omega),← pre,frozen_at_site site]
    unfold W at h₀; rw [h₀]; rfl
  have d : Below E x (frozen s F 2).values := ⟨_,rfl,(show Path E (frozen s F 2) s from eq ▸ path_expand E s 2).trans path⟩
  simpa [w] using (d.prefix L pref).lower L H (Nat.zero_lt_succ t) h₁

/-- k=4 时 P 已以 4 结尾。两种系统都在 P(5) 处恰好重复该列。 -/
def endList (k : Nat) : Sequence := if k = 4 then [5] else [4,5]

theorem seed_end (L : Laws E) (H : Two E) (M : Agrees E) (hk : 4 ≤ k) :
    Below E (Expr.seed k) (Gap.A k 2 ++ endList k) := by
  have high : Below E (Expr.seed k) ([1,k] ++ [b (k+1)-1]) :=
    ⟨_,(congrArg Expr.values (M _ _ (I_seed k 2))).trans (seed_two hk),path_expand E (Expr.seed k) 2⟩
  have bound := b_lower hk
  have step : Below E (Expr.seed k) ([1] ++ [k] ++ [k+2] ++ [k+1]) :=
    high.pair L H (by omega : 0 < k+1) (by omega) (by rw [b_succ]; omega)
  have next : Below E (Expr.seed k) (Gap.A k 2 ++ [k+2]) :=
    again M step (by simp) 1
  have five := next.lower L H (by decide : 0 < 5) (by omega)
  unfold endList
  split
  · exact five
  next ne =>
    exact rise (u:=[]) (a:=1) (v:=[k,k+2,k]) (t:=4) L H five (by decide) (by simp; omega)

theorem common_end (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ z, Put p (endList k) z ∧ IGenerated z ∧ YGenerated z := by
  obtain ⟨z,hz,pi⟩ := seed_end laws improved_two direct_agrees hk
  obtain ⟨w,hw,pb⟩ := seed_end ordinary ordinary_two ordinary_agrees hk
  rw [show w = z from Expr.ext (hw.trans hz.symm)] at pb
  exact ⟨_,by rw [Put,hp,hz],(generated_iff _).mpr ⟨_,pi⟩,(ordinary_domain _).mpr ⟨_,pb⟩⟩

theorem children (hp : p.values = Gap.A k 2) (hz : Put p (endList k) z) (m : Nat) :
    (expandY z m).values = p.values ++ List.replicate (if k=4 then m else m+1) 4 ∧
      I z m = expandY z m := by
  unfold Put endList at hz
  split at hz
  next e =>
    subst k
    have eq : z.values = [1,4,6] ++ [4] ++ [] ++ [4+1] := by rw [hz,hp]; rfl
    obtain ⟨h,i⟩ := repeat_expand eq (by simp) m
    simp only [List.append_nil,singles] at h
    rw [if_pos rfl,hp,h]
    exact ⟨rfl,i⟩
  next ne =>
    have eq : z.values = p.values ++ [4] ++ [] ++ [4+1] := by rw [hz]; simp
    obtain ⟨h,i⟩ := repeat_expand eq (by simp) m
    simp only [List.append_nil,singles] at h
    rw [if_neg ne,h,List.replicate_succ]
    exact ⟨by simp,i⟩

end ZeroY.IBMS.More
