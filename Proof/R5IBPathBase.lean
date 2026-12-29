import R5IBCoreSearch
import R5IBOrderGenerated
import R5IBRankInstances
import ZeroY.Forest.Blocker

/-! 普通搜索的完备性和两种实际展开共有的延长步。 -/
namespace ZeroY.IBMS.StrictPath
open RankBridge Relation
set_option autoImplicit false

/-- 同根下两条路径的终点可比，故贪心步只要不低于目标就保留其可达性。 -/
theorem greedy_iff_strict (a s : Expr) : OrdinarySourcePath a s ↔ TransGen YStep s a := by
  refine ⟨OrdinarySourcePath.strict, ?_⟩
  induction a using Normalization.step_wellFounded.induction with
  | h a ih =>
    intro p
    have lt := ordinary.path_lt p
    obtain ⟨v,pa,e⟩ := p.to_reflTransGen.cases_tail.resolve_left
      (fun eq => exprLt_irrefl a (eq ▸ lt))
    obtain ⟨⟨m,rfl⟩,_⟩ := e
    have hn : ¬ ExprLt (expandY a m) s := by
      intro bad
      rcases path_cases pa with eq | q
      · exact exprLt_irrefl s (eq ▸ bad)
      · exact exprLt_irrefl s (exprLt_trans (ordinary.path_lt q) bad)
    obtain ⟨u,g⟩ := (greedy_iff_cover s a).mpr ⟨lt,reaches_cover hn⟩
    have st := greedyStep_sub s _ _ g
    by_cases eq : s = u
    · subst u; exact .single g
    have su : TransGen YStep s u := by
      rcases ordinary.compare_below p.to_reflTransGen (.single st) with q | q
      · exact (path_cases q).resolve_left eq
      · obtain ⟨_,_,_,h,_⟩ := g
        exact False.elim (h (ordinary.path_lt ((path_cases q).resolve_left (Ne.symm eq))))
    exact .tail (ih _ st su) g

variable {a : Expr} {h y r m j : Nat} {F : Freeze}

def V (a : Expr) (r j : Nat) := (mountainLayer a.values r).values[j]?.getD 0

def W (a : Expr) (F : Freeze) (h y m r j : Nat) := (frozenRow a F h y m r)[j]?.getD 0

theorem row_rec (a : Expr) (r : Nat) {j : Nat} (hj : j < a.values.length) :
    V a r j = V a (r+1) j + ((mountainParent a.values r j).map (V a r)).getD 0 := by
  have eq : sumRow (mountainParent a.values r) (mountainLayer a.values (r+1)).values =
      (mountainLayer a.values r).values := by
    unfold mountainLayer
    rw [layerAfter_succ_next]
    exact legal_layerAfter_sumRow_nextLayer a.legal r
  have hh := sumRow_getD (parent := mountainParent a.values r) (fun hp => layerParent_some_lt hp)
    (upper := (mountainLayer a.values (r+1)).values) (column := j)
    (by simpa [mountainLayer,layerAfter_length] using hj)
  rw [eq] at hh
  unfold V
  cases hp : mountainParent a.values r j <;> simp only [hp, Option.map_none, Option.getD_none,
    Nat.add_zero, Option.map_some, Option.getD_some] at hh ⊢ <;> exact hh

theorem frozen_left (hs : expansionSite a.values = some (h,y)) (hf : Accepted a (m+1) F)
    (hr : r < h) : Forest.Leftward (frozenParent a F y r) := by
  intro j p e
  have hf' : Accepted a (j+1) F := (accepted_iff_first _ _ _).mpr ((accepted_iff_first _ _ _).mp hf)
  have hj : j < (frozen a F (j+1)).values.length := by
    rw [frozen_at_site hs,frozenRow_length hs]
    have hy := expansionSite_root_lt hs
    have hl := Nat.mul_le_mul_left (j+1) (show 1 ≤ a.values.length-1-y by omega)
    omega
  rw [← hf'.low hs hr hj] at e
  exact layerParent_some_lt e

theorem copy_rec (hs : expansionSite a.values = some (h,y)) (hf : Accepted a (m+1) F)
    (hr : r < h) (hj : j < a.values.length-1+(m+1)*(a.values.length-1-y)) :
    W a F h y (m+1) r j = W a F h y (m+1) (r+1) j +
      ((frozenParent a F y r j).map (W a F h y (m+1) r)).getD 0 := by
  have eq : frozenRow a F h y (m+1) r =
      sumRow (frozenParent a F y r) (frozenRow a F h y (m+1) (r+1)) := by
    unfold frozenRow
    rw [List.drop_eq_getElem_cons (by simpa using hr : r < (List.range h).length),
      List.getElem_range,List.foldr_cons]
  have hh := sumRow_getD (frozen_left hs hf hr)
    (upper := frozenRow a F h y (m+1) (r+1)) (column := j) (by rw [frozenRow_length hs]; exact hj)
  rw [← eq] at hh
  unfold W
  cases hp : frozenParent a F y r j <;> simp only [hp, Option.map_none, Option.getD_none,
    Nat.add_zero, Option.map_some, Option.getD_some] at hh ⊢ <;> exact hh

theorem first_parent (hs : expansionSite a.values = some (h,y)) (F : Freeze)
    (r : Nat) (hj : j ≤ a.values.length-1) : frozenParent a F y r j = mountainParent a.values r j := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hl
  · have hy := expansionSite_root_lt hs
    have he := frozenParent_at a F r y 0 0 _ rfl (by omega)
    simpa using he
  · simp [frozenParent, copiedMountainParent,hl,Nat.not_le_of_lt hl]

/-- 每个构造行上保留原前缀，块首比原末列恰好少一。 -/
theorem first_value (hs : expansionSite a.values = some (h,y)) (hf : Accepted a (m+1) F)
    (hr : r ≤ h) : ∀ j, j ≤ a.values.length-1 → W a F h y (m+1) r j +
      (if j = a.values.length-1 then 1 else 0) = V a r j := by
  have hy := expansionSite_root_lt hs
  have hlen : a.values.length-1 ≤ (mountainLayer a.values h).values.length := by
    simp [mountainLayer,layerAfter_length]
  induction hr using Nat.decreasingInduction with
  | self =>
    intro j hj
    rw [W,frozenRow_top]
    rcases Nat.eq_or_lt_of_le hj with rfl | hl
    · have hh := copyMountainRow_getD_copy hlen hy (by omega : 1 ≤ m+1) (by omega : 0 < a.values.length-1-y)
      simp only [Nat.one_mul, Nat.add_zero, Nat.add_sub_of_le hy.le] at hh
      rw [hh,if_pos rfl]
      have hu := ((site_iff_unitDifference a h y).mp hs).2
      unfold V
      omega
    · rw [copyMountainRow_getD_prefix hlen hl, if_neg hl.ne, Nat.add_zero]; rfl
  | of_succ r hr ih =>
    intro j
    induction j using Nat.strong_induction_on with
    | h j inner =>
      intro hj
      have b := ih j hj
      have hl : j < a.values.length-1+(m+1)*(a.values.length-1-y) := by
        have := Nat.mul_pos (by omega : 0 < m+1) (by omega : 0 < a.values.length-1-y)
        omega
      rw [copy_rec hs hf hr hl,first_parent hs _ _ hj,row_rec a r (by omega : j < a.values.length)]
      cases hp : mountainParent a.values r j with
      | none => simpa using b
      | some p =>
        have lt := layerParent_some_lt hp
        have he := inner p lt (by omega)
        rw [if_neg (by omega),Nat.add_zero] at he
        simp only [Option.map_some,Option.getD_some, he]
        omega

theorem next_root (hs : expansionSite a.values = some (h,y)) :
    mountainParent a.values 0 (y+1) = some y := by
  have hy := expansionSite_root_lt hs
  have anc : Forest.Ancestor (mountainParent a.values 0) (a.values.length-1) y := by
    by_cases hz : h = 0
    · subst h; exact .single (expansionSite_parent hs)
    rw [ancestor_iff]
    exact YesMetaZFC.BMS.isAncestor_of_lt_row (show 0 < h by omega)
      ((ancestor_iff a h _ _).mp (.single (expansionSite_parent hs)))
  rw [mountainParent,Forest.layerParent_eq_nearestSmaller] at anc ⊢
  have recd := Forest.nearestSmaller_ancestor_record (fun hp => linearParent_leftward hp) anc
  apply Forest.nearestSmaller_eq_of_direct (fun hp => linearParent_leftward hp) rfl
  rcases Nat.eq_or_lt_of_le (show y+1 ≤ a.values.length-1 by omega) with eq | lt
  · rw [eq]; exact recd.1
  exact recd.2 _ (linearParent_ancestor_of_lt lt) (by omega)

theorem next_parent (hs : expansionSite a.values = some (h,y)) (hf : Accepted a 2 F) :
    frozenParent a F y 0 (a.values.length-1+1) = some (a.values.length-1) := by
  have hy := expansionSite_root_lt hs
  have no (i : Nat) : (0,i) ∉ F := by
    intro he
    obtain ⟨_,_,_,bad,_⟩ := hf.allowed he
    exact (Nat.lt_irrefl 0) bad
  have p := next_root hs
  by_cases hl : a.values.length-1-y = 1
  · have hh := frozenParent_at a F 0 y 1 0 1 hl (by decide)
    rw [show a.values.length-1 = y+1 by omega] at hh ⊢
    simpa [no,p] using hh
  · have hh := frozenParent_at a F 0 y 0 1 _ rfl (by omega)
    simpa [no,p,Nat.add_sub_of_le hy.le] using hh

theorem next_value (hs : expansionSite a.values = some (h,y)) (hf : Accepted a 2 F) :
    W a F h y 2 0 (a.values.length-1) ≤ W a F h y 2 0 (a.values.length-1+1) := by
  have hy := expansionSite_root_lt hs
  by_cases hz : h = 0
  · subst h
    have hlen : a.values.length-1 ≤ (mountainLayer a.values 0).values.length := by simp [mountainLayer,layerAfter_length]
    have e := copyMountainRow_getD_copy hlen hy (by decide : 1 ≤ 2) (by omega : 0 < a.values.length-1-y)
    simp only [Nat.one_mul,Nat.add_zero,Nat.add_sub_of_le hy.le] at e
    simp only [W,frozenRow_top,e]
    by_cases hl : a.values.length-1-y = 1
    · have q := copyMountainRow_getD_copy hlen hy (by decide : 2 ≤ 2) (by omega : 0 < a.values.length-1-y)
      rw [show y + 2 * (a.values.length-1-y) + 0 = a.values.length-1+1 by omega, Nat.add_zero] at q
      exact le_of_eq q.symm
    · have q := copyMountainRow_getD_copy hlen hy (by decide : 1 ≤ 2) (by omega : 1 < a.values.length-1-y)
      rw [Nat.one_mul,Nat.add_sub_of_le hy.le] at q
      rw [q]
      exact le_of_lt (layerParent_some_value_lt (next_root hs))
  · have e := copy_rec hs (m := 1) hf (show 0 < h by omega)
      (show a.values.length-1+1 < a.values.length-1+2*(a.values.length-1-y) by omega)
    rw [next_parent hs hf] at e
    simp only [Option.map_some,Option.getD_some] at e
    rw [e]; exact Nat.le_add_left _ _

/-- 用同一条路径引理处理标准性与来源的普通可达性。 -/
def Below (E : Expr → Nat → Expr) (a : Expr) (p : Sequence) : Prop :=
  ∃ s, s.values = p ∧ Path E s a

def Two (E : Expr → Nat → Expr) : Prop :=
  ∀ s, ∃ F, Accepted s 2 F ∧ E s 2 = frozen s F 2

theorem ordinary_two : Two expandY := fun s => ⟨∅,.inl rfl,(frozen_empty s 2).symm⟩

theorem improved_two : Two I := fun s => ⟨_,selected_accepted s 2,rfl⟩

variable {E : Expr → Nat → Expr} {p : Sequence} {t v u : Nat}

theorem Below.prefix (L : Laws E) {q : Sequence} (b : Below E a q) (hp : p <+: q) : Below E a p := by
  obtain ⟨s,rfl,h⟩ := b
  exact ⟨s.take p.length,(List.prefix_iff_eq_take.mp hp).symm,(L.path_take _ _).trans h⟩

theorem take_step (x : Sequence) (i : Nat) (hi : i < x.length) :
    x.take (i+1) = x.take i ++ [x[i]?.getD 0] := by
  rw [List.take_succ_eq_append_getElem hi,List.getElem?_eq_getElem hi]; rfl

theorem site_exists (ha : a.values = p ++ [t+1]) (ht : 0 < t) : ∃ h y, expansionSite a.values = some (h,y) := by
  cases he : expansionSite a.values with
  | some pair => exact ⟨pair.1,pair.2,rfl⟩
  | none =>
    have hz := (site_none a).mp he
    have l : a.values.length-1 = p.length := by simp [ha]
    rw [l] at hz
    have hj : p.length < (layerAfter 0 ⟨a.values,linearParent⟩).values.length := by
      rw [layerAfter_length]; simp [ha]
    have bad := (legal_layerAfter_parent_none_iff a.legal 0 hj).mp hz
    change a.values[p.length]?.getD 0 = 1 at bad
    rw [ha,List.getElem?_append_right le_rfl,Nat.sub_self] at bad
    change t + 1 = 1 at bad
    omega

theorem Below.two (L : Laws E) (H : Two E) (b : Below E a (p ++ [t+1])) (ht : 0 < t) :
    ∃ z, t ≤ z ∧ Below E a (p ++ [t,z]) := by
  obtain ⟨s,he,pa⟩ := b
  obtain ⟨h,y,hs⟩ := site_exists he ht
  obtain ⟨F,hf,hE⟩ := H s
  let x := frozen s F 2
  have px := path_expand E s 2
  rw [hE] at px
  have l : s.values.length-1 = p.length := by simp [he]
  have hy := expansionSite_root_lt hs
  have len : p.length+1 < x.values.length := by
    dsimp only [x]; rw [frozen_at_site hs,frozenRow_length hs]; omega
  have b1 := first_value hs (m := 1) hf (Nat.zero_le _) _ le_rfl
  rw [if_pos rfl] at b1
  change W s F h y 2 0 (s.values.length-1) + 1 = s.values[s.values.length-1]?.getD 0 at b1
  rw [l, he,List.getElem?_append_right le_rfl,Nat.sub_self] at b1
  have hx : x.values[p.length]?.getD 0 = t := by
    dsimp only [x]
    rw [frozen_at_site hs]; exact Nat.succ.inj b1
  have pre : x.values.take p.length = p := by
    have pref := frozen_prefix s F (by decide : 0 ≤ 2)
    change (expandY s 0).values <+: x.values at pref
    rw [expandY_zero] at pref
    change s.values.take (s.values.length-1) <+: x.values at pref
    rw [l,he,List.take_left] at pref
    exact (List.prefix_iff_eq_take.mp pref).symm
  refine ⟨x.values[p.length+1]?.getD 0,?_,x.take (p.length+2),?_,(L.path_take _ _).trans (px.trans pa)⟩
  · rw [← hx]
    dsimp only [x]
    rw [frozen_at_site hs,← l]
    exact next_value hs hf
  · change x.values.take (p.length+1+1) = _
    rw [take_step _ _ len,take_step _ p.length (by omega),pre,hx,List.append_assoc]
    rfl

theorem Below.lower (L : Laws E) (H : Two E) (b : Below E a (p ++ [v]))
    (ht : 0 < t) (hv : t ≤ v) : Below E a (p ++ [t]) := by
  induction v,hv using Nat.le_induction with
  | base => exact b
  | succ v hv ih =>
    obtain ⟨z,_,bz⟩ := b.two L H (by omega)
    apply ih
    exact bz.prefix L ⟨[z],by simp⟩

/-- 若 t ≥ u > 0，则将 v 降到 t 后还能在尾部附 u。 -/
theorem Below.pair (L : Laws E) (H : Two E) (b : Below E a (p ++ [v]))
    (hu : 0 < u) (hut : u ≤ t) (ht : t < v) : Below E a (p ++ [t,u]) := by
  obtain ⟨z,hz,bz⟩ := (b.lower L H (by omega : 0 < t+1) ht).two L H (by omega)
  rw [show p ++ [t,z] = (p ++ [t]) ++ [z] by simp] at bz
  simpa using bz.lower L H hu (le_trans hut hz)

theorem Below.strict {s : Expr} (b : Below expandY a s.values) (ne : s ≠ a) : TransGen YStep s a := by
  obtain ⟨t,he,pa⟩ := b
  rw [Expr.ext he] at pa
  exact (path_cases pa).resolve_left ne

end ZeroY.IBMS.StrictPath
