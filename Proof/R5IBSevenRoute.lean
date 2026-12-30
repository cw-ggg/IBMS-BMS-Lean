import R5IBSevenGate

/-! 左底串能从新底串删回时，普通来源路径可逐步搬运。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {A B X Y D U W : Expr} {a b i j c m d : Nat} {l r v : Sequence}

theorem add_join (a : Nat) (l r : Sequence) : add a (l ++ r) = add a l ++ add a r := List.map_append

theorem Hang.again (f : Hang A X a i (l ++ [d])) (s : expansionSite X.values = some (0,A.values.length+c)) (m : Nat) :
    Hang A (expandY X m) a i (l ++ (List.range m).flatMap fun _ => l.drop c) := by
  have h := expansionSite_root_lt s;rw [f.tip] at h
  have ne : l ≠ [] := List.length_pos_iff.mp (by omega)
  refine ⟨f.stem,?_,f.drop.low.more (fun _ u => ?_) (fun e => (ne e).elim),f.size⟩
  · rw [Put,expandY_values,expandYRaw,s]
    change copyMountainRow X.values (A.values.length+c) (X.values.length-1) m = _
    have eq := f.tip
    have t : X.values.take (A.values.length+l.length) = (expandY X 0).values := by
      rw [← eq,expandY_zero];rfl
    have dr : X.values.drop (A.values.length+c) = add a (l.drop c) ++ [d+a] := by
      rw [show X.values = _ from f.put,add_join,← List.drop_drop,List.drop_left,
        List.drop_append_of_le_length (by simp [add];omega)]
      simp [add,List.map_drop]
    rw [copyMountainRow,eq,t,show (expandY X 0).values = _ from f.drop.put,dr,
      show A.values.length+l.length-(A.values.length+c) = (add a (l.drop c)).length by simp [add];omega,List.take_left]
    simp [add,List.map_flatMap]
  obtain ⟨_,_,v⟩ := List.mem_flatMap.mp u
  exact f.drop.low.1 _ (List.mem_of_mem_drop v)

theorem Hang.repeat_site (f : Hang A X a i (l ++ [d])) (g : Hang B Y b j (l ++ [d])) (hd : 2 ≤ d)
    (s : expansionSite X.values = some (0,c)) :
    ∃ t, c = A.values.length+t ∧ expansionSite Y.values = some (0,B.values.length+t) := by
  obtain ⟨p,val⟩ := (site_iff_unitDifference ..).mp s
  change V X.values 0 (X.values.length-1) - V X.values 0 c = 1 at val
  rw [f.tip] at p val
  rw [f.last] at val
  have le : A.values.length ≤ c := by
    obtain ⟨u,e,lo⟩ := f.parent (d:=l.length) (by simp)
    obtain rfl := Option.some.inj (p.symm.trans e)
    rcases lo.eq_or_lt with rfl|gt
    · rw [f.root] at val; omega
    have := f.size;omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  have lt := left _ _ p
  have ht : t < (l ++ [d]).length := by simp;omega
  refine ⟨_,rfl,(site_iff_unitDifference ..).mpr ?_⟩
  change P Y.values 0 _ = some _ ∧ V Y.values 0 _ - V Y.values 0 _ = 1
  rw [g.tip,g.last,g.val ht]
  rw [f.val ht] at val
  exact ⟨f.internal g (by simp) p,by omega⟩

theorem Hang.write (f : Hang A X a i (l ++ [d])) (q : Expr) (e : Put (expandY X 0) (shift (d-2+a) q) U) :
    Hang A U a i (l ++ shift (d-2) q) := by
  refine ⟨f.stem,?_,f.drop.low.tag q (by intro z;subst l;have := f.low.2 d [] rfl;omega),f.size⟩
  rw [Put,add_join,add_shift,← List.append_assoc,← show (expandY X 0).values = _ from f.drop.put];exact e

theorem Hang.step_path (f : Hang A X a i (l ++ [d])) (g : Hang B Y b j (l ++ [d]))
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 2 ≤ d) (base : Down X B) (m : Nat) :
    ∃ l' Z, Hang A (expandY X (m+1)) a i l' ∧ Hang B Z b j l' ∧ TransGen YStep Z Y := by
  have ypos := g.base hb |>.1
  have sy := expandY_step ypos (m+1)
  obtain ⟨h,c,s⟩ := StrictPath.site_exists (a:=X) (p:=(expandY X 0).values) (t:=d+a-1)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ d+a)];exact f.snoc) (by omega)
  rcases Nat.eq_zero_or_pos h with rfl|pos
  · obtain ⟨t,rfl,e⟩ := f.repeat_site g hd s
    exact ⟨_,_,f.again s _,g.again e _,.single sy⟩
  rcases lt_or_ge c A.values.length with lt|ge
  · obtain ⟨left,right⟩ := f.external g ha hb hd s pos lt
    have path : Down (expandY X m) (expandY Y 0) :=
      ((path_expand _ _ _).trans base).trans (ordinary.path_prefix (Put_pre g.drop.put))
    obtain ⟨z,pz⟩ := put_exists right.1 (expandY X m)
    refine ⟨_,_,f.write _ (left.2 m).1,g.write _ pz,?_⟩
    rcases path_cases (lift_down right.1 (right.2 0).1 pz path) with rfl|p
    · exact .single (expandY_step ypos 1)
    exact .tail p (expandY_step ypos 1)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ge
  have := expansionSite_root_lt s
  obtain ⟨r,x,y,_⟩ := f.copy g (w:=X.values.length-1-(A.values.length+t)) ⟨s,pos,by omega⟩ m
  exact ⟨r,_,x,y,.single sy⟩

theorem Hang.greedy (f : Hang A X a i l) (g : Hang B Y b j l) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (t : Hang A D a i r) (base : Down X B) (step : GreedyStep D W X) :
    ∃ l' Z, Hang A W a i l' ∧ Hang B Z b j l' ∧ TransGen YStep Z Y := by
  obtain ⟨lt,m,rfl,upper,small⟩ := step
  rcases List.eq_nil_or_concat l with rfl|⟨u,d,eq⟩
  · have := (exprLt_iff_values_lt ..).mp lt
    rw [show X.values = _ from f.put,add,List.map_nil,List.append_nil] at this
    exact (not_le.mpr this (prefix_values_le (Put_pre t.put))).elim
  rw [List.concat_eq_append] at eq
  subst l
  cases m with
  | zero => exact ⟨_,_,f.drop,g.drop,.single (expandY_step (g.base hb).1 _)⟩
  | succ m =>
    apply f.step_path g ha hb _ base
    have pos := f.pos
    obtain ⟨z,eq⟩ := first_drop (n:=m) (k:=d+a-1) (p:=(expandY X 0).values)
      (X:=X) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ d+a)];exact f.snoc) (by omega)
    rw [exprLt_iff_values_lt,not_lt,eq] at upper
    obtain ⟨c,v,e,hc⟩ := between ((exprLt_iff_values_lt ..).mp (small 0 (by omega))) upper
    have hu : u.length < r.length := by
      have := t.len;rw [e,List.length_append,f.trim,List.length_cons] at this;omega
    have val := t.val hu
    rw [← f.trim,Gap.base,e,List.getElem?_append_right le_rfl,Nat.sub_self] at val
    change c = r[u.length]+a at val
    have := t.low.1 _ (List.getElem_mem hu);omega

theorem Hang.route (f : Hang A X a i l) (g : Hang B Y b j l) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (t : Hang A D a i r) (base : Down X B) (path : TransGen (GreedyStep D) W X) :
    ∃ l' Z, Hang A W a i l' ∧ Hang B Z b j l' ∧ TransGen YStep Z Y := by
  induction path generalizing Y l with
  | single e => exact f.greedy g ha hb t base e
  | tail _ e ih =>
    obtain ⟨v,z,x,y,d⟩ := f.greedy g ha hb t base e
    obtain ⟨w,u,q,s,p⟩ := ih x y (.head (greedyStep_sub _ _ _ e) base)
    exact ⟨w,u,q,s,p.trans d⟩

theorem Hang.path (f : Hang A X a i l) (g : Hang B Y b j l) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (t : Hang A D a i r) (z : Hang B U b j r) (base : Down X B) (path : TransGen YStep D X) :
    TransGen YStep U Y := by
  obtain ⟨w,u,x,y,d⟩ := f.route g ha hb t base ((StrictPath.greedy_iff_strict ..).mpr path)
  obtain rfl : w = r := add_inj a ((List.append_right_inj _).mp ((Eq.symm x.put).trans t.put))
  rwa [show U = u from Expr.ext ((Eq.trans z.put) (Eq.symm y.put))]

end ZeroY.IBMS.Seven
