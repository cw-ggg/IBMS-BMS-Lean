import R5IBDeepChoice

/-! 任意正参数的真实块首接点、内部父边和逐相位差公式。 -/
namespace ZeroY.IBMS.Deep
open Gap Forest LocalFreeze
set_option autoImplicit false
variable {X : Expr} {x y d i j k b r m : Nat}

theorem phase_valid (s : Site X x y d b) (km : k ≤ m+1) (hi : i < x) :
    i+k*(x-y) < (I X (m+1)).values.length := by
  rw [I,frozen_at_site s.site,frozenRow_length s.site,← s.last]
  exact Nat.add_lt_add_of_lt_of_le hi (Nat.mul_le_mul_right _ km)

theorem phase_top (s : Site X x y d b) (e : Exits X x y d b) (km : k ≤ m+1) (lo : y ≤ i) (hi : i < x) :
    V (I X (m+1)).values 2 (i+k*(x-y)) = V X.values 2 i := by
  rw [I,choice s e,actual_all s (checked_of_accepted s (Deep.accepted s)) le_rfl
    (Nat.add_lt_add_of_lt_of_le hi (Nat.mul_le_mul_right _ km)),StrictPath.W,frozenRow_top,← s.last]
  exact copied_val s lo hi _ _ km

theorem phase_parent (s : Site X x y d b) (e : Exits X x y d b) (km : k+1 ≤ m+1)
    (lo : y < i) (hi : i < x) (hr : r < 2) :
    P (I X (m+1)).values r (i+(k+1)*(x-y)) = if (r,i) ∈ M X x y d then P X.values r i
      else (P X.values r i).map (LocalFreeze.trans y (x-y) (k+1)) := by
  have h := phase_valid s km hi
  rw [I,choice s e] at h ⊢
  unfold P
  rw [(verified s).low s.site hr h,
    show i+(k+1)*(x-y) = loc x y i + k*(x-y) by rw [Nat.succ_mul]; unfold loc; omega]
  exact phase s.last.symm lo hi _ _ _

theorem head_parent (s : Site X x y d b) (e : Exits X x y d b) (km : k+1 ≤ m+1) (hr : r < 2) :
    P (I X (m+1)).values r (y+(k+1)*(x-y)) = some (b+k*(x-y)) := by
  have h := phase_valid s km s.lt
  have p : P X.values r x = some b := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact s.baseParent
    exact s.one
  rw [I,choice s e] at h ⊢
  unfold P
  rw [(verified s).low s.site hr h,
    show y+(k+1)*(x-y) = x+k*(x-y) by rw [Nat.succ_mul]; have := s.lt; omega,
    LocalFreeze.head s.last.symm s.lt _ _ _ (by simp),p]
  simp [LocalFreeze.trans,not_lt.mpr (left _ _ s.prevParent).le]

theorem raise_root (X : Expr) (y d : Nat) : raiseBy X y d y = 3 := by
  apply raise_high
  rintro j lt (rfl|a)
  · omega
  have := ancestor_lt (left _ _) a; omega

theorem phase_diff (s : Site X x y d b) (e : Exits X x y d b) (km : k ≤ m+1) (lo : y ≤ i) (hi : i < x) :
    V (I X (m+1)).values 1 (i+k*(x-y)) = V X.values 1 i + k * raiseBy X y d i := by
  induction k generalizing i with
  | zero =>
    rw [I,choice s e]; simp only [Nat.zero_mul,Nat.add_zero]
    exact old_value s (checked_of_accepted s (Deep.accepted s)) hi
  | succ k ih =>
    induction i using Nat.strong_induction_on with
    | h i inner =>
      rw [row_v _ 1 (phase_valid s km hi),phase_top s e km lo hi]
      rcases lo.eq_or_lt with rfl|l
      · have a := ih (by omega) (left _ _ s.prevParent).le (left _ _ s.baseParent)
        rw [head_parent s e km (by decide)]
        simp only [Option.map_some,Option.getD_some,a,s.prevDiff,s.lowRoot,s.root,raise_root,
          raise_high (s.high.inherit (.single s.baseParent)),Nat.succ_mul]; omega
      have ix : i < X.values.length := by rw [s.len]; omega
      have old := row_v X 1 ix
      rw [phase_parent s e km l hi (by decide)]
      by_cases h : (1,i) ∈ M X x y d
      · obtain ⟨_,_,_,par,v⟩ := memM.mp h
        rw [if_pos h,par,raise_low (by omega : V X.values 1 i < d+2) l]
        rw [par] at old
        simp only [Option.map_some,Option.getD_some,Nat.mul_zero,Nat.add_zero,
          I,choice s e,old_value s (checked_of_accepted s (Deep.accepted s)) s.lt]
        exact old.symm
      rw [if_neg h]
      cases p : P X.values 1 i with
      | none =>
        have v := (none_iff X.legal ix).mp p
        rw [p] at old
        rw [raise_low (by omega : V X.values 1 i < d+2) l,Nat.mul_zero,Nat.add_zero]
        exact old.symm
      | some j =>
        have ji := left _ _ p
        rw [p] at old
        simp only [Option.map_some,Option.getD_some,Nat.reduceAdd] at old ⊢
        rcases lt_or_ge j y with lt|ge
        · have := s.low l hi.le p lt
          rw [LocalFreeze.trans,if_pos lt,raise_low (by omega : V X.values 1 i < d+2) l,
            Nat.mul_zero,Nat.add_zero,I,choice s e,old_value s (checked_of_accepted s (Deep.accepted s)) (ji.trans hi)]
          exact old.symm
        have eq : raiseBy X y d i = raiseBy X y d j := by
          rcases ge.eq_or_lt with rfl|gt
          · have v : V X.values 1 y < V X.values 1 i := layerParent_some_value_lt p
            rw [s.root] at v
            have ne : V X.values 1 i ≠ d+1 := fun z => h (memM.mpr ⟨rfl,l,hi,p,z⟩)
            rw [raise_root,raise_high ((high_root p).mpr (by omega))]
          exact raise_eq p gt
        rw [LocalFreeze.trans,if_neg (not_lt.mpr ge),inner j ji ge (ji.trans hi),eq,← Nat.add_assoc]
        exact congrArg (· + _) old.symm

open YesMetaZFC.BMS ZeroY.BMS in
private theorem ordinary_high (hs : expansionSite X.values = some (2,y)) (last : X.values.length-1 = x)
    (hr : 2 ≤ r) (km : k ≤ m) (hi : i < x) :
    P (expandY X m).values r (LocalFreeze.trans y (x-y) k i) =
      (P X.values r i).map (LocalFreeze.trans y (x-y) k) := by
  obtain ⟨c,h,hy,hx⟩ := site_context hs
  rw [last] at hx
  have eq : LocalFreeze.trans y (x-y) k = copyColumn c k := by
    funext j
    simp only [LocalFreeze.trans,copyColumn,ExpansionContext.blockLength,hy,hx]
  unfold P
  rw [eq,← bms_parent_encode_mountain,encode_expandY,
    parent_copyColumn_high c km (by rw [hx]; exact hi) (h.trans_le hr),bms_parent_encode_mountain]

/-- 高行父在每个块平移，前缀中的父保持原坐标。 -/
theorem phase_high_parent (s : Site X x y d b) (e : Exits X x y d b) (km : k ≤ m+1)
    (lo : y ≤ i) (hi : i < x) (hr : 2 ≤ r) :
    P (I X (m+1)).values r (i+k*(x-y)) = (P X.values r i).map (LocalFreeze.trans y (x-y) k) := by
  have zero (a w : Nat) : LocalFreeze.trans a w 0 = id := by funext u; simp [LocalFreeze.trans]
  have same (t : Nat) (n : Nat) (tn : t ≤ n) (j : Nat) (hj : j < loc x y x) :=
    ordinary_high (dsite s) (dlast s) hr tn hj
  rw [identity s e]
  cases k with
  | zero =>
    have l := hi.trans_le (Nat.le_add_right x (x-y))
    have a := same 0 m (Nat.zero_le _) i l
    simp only [zero,id_eq,Nat.zero_mul,Nat.add_zero,(dpre s hi r).2] at a ⊢
    exact a
  | succ k =>
    have lt : loc x y i < loc x y x := Nat.add_lt_add_right hi _
    have f := same k m (Nat.le_of_succ_le_succ km) _ lt
    have z := same 0 0 le_rfl _ lt
    simp only [zero,id_eq,Option.map_id] at z
    have old := (high_same s r hr lt).2
    rw [← choice s e 0] at old
    change P (I X (0+1)).values r _ = _ at old
    rw [identity s e,z] at old
    have g := ordinary_high s.site s.last.symm hr (le_refl 1) hi
    have width : loc x y x - x = x-y := by unfold loc; omega
    have pos : LocalFreeze.trans y (x-y) 1 i = loc x y i := by
      simp [LocalFreeze.trans,not_lt.mpr lo,loc]
    rw [pos] at g
    rw [width,old,g,Option.map_map,trans_comp s.lt] at f
    have comp := congrFun (trans_comp s.lt k) i
    rw [Function.comp_apply,pos] at comp
    rw [← f,comp,LocalFreeze.trans,if_neg (not_lt.mpr lo)]

/-- 块首及该块最后的 P，含未移动的第 0 块。 -/
theorem phase_anchors (s : Site X x y d b) (e : Exits X x y d b) (km : k ≤ m+1) :
    V (I X (m+1)).values 1 (y+k*(x-y)) = d+3*k ∧
    V (I X (m+1)).values 1 (b+k*(x-y)) = d+2+3*k := by
  rw [phase_diff s e km le_rfl s.lt,
    phase_diff s e km (left _ _ s.prevParent).le (left _ _ s.baseParent),
    raise_root,raise_high (s.high.inherit (.single s.baseParent)),s.root,s.prevDiff,Nat.mul_comm k 3]
  exact ⟨rfl,rfl⟩

/-- 较早的一对 P、Q 同升。 -/
theorem phase_pair (s : Site X x y d b) (e : Exits X x y d b) (km : k ≤ m+1)
    (p : P X.values 0 i = some y) (q : P X.values 0 j = some i) (hi : i < b) (hj : j < x)
    (v : V X.values 1 j = d+4) :
    V (I X (m+1)).values 1 (i+k*(x-y)) = d+2+3*k ∧
    V (I X (m+1)).values 1 (j+k*(x-y)) = d+4+3*k := by
  have u := (e.pairs _ hi p).1
  have yi := left _ _ p
  have yj := yi.trans (left _ _ q)
  have a : High X y d i := (high_root (keep p (by rw [u,s.root]; omega))).mpr u.ge
  have c := (high_parent q yj).mpr ⟨by rw [v]; omega,a⟩
  rw [phase_diff s e km yi.le ((left _ _ q).trans hj),phase_diff s e km yj.le hj,
    raise_high a,raise_high c,u,v,Nat.mul_comm k 3]
  exact ⟨rfl,rfl⟩

/-- 低出口入口和整棵子树的差均不动，子树内不需要任何数值界。 -/
theorem phase_exit (s : Site X x y d b) (e : Exits X x y d b) (km : k ≤ m+1)
    (lo : y < j) (hi : i < x) (a : j = i ∨ Anc X i j) (v : V X.values 1 j ≤ d+1) :
    V (I X (m+1)).values 1 (i+k*(x-y)) = V X.values 1 i := by
  have yi : y < i := lo.trans_le (a.elim Eq.le (fun h => (ancestor_lt (left _ _) h).le))
  have low : ¬ High X y d i := fun h => by have := h j lo a; omega
  rw [phase_diff s e km yi.le hi,raiseBy,if_neg low,Nat.mul_zero,Nat.add_zero]

end ZeroY.IBMS.Deep
