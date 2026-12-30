import R5IBSevenDeepCompare

/-! 活动行 1 的单列块给出等差链。 -/
namespace ZeroY.IBMS.Seven.Deep
open Tree Gap Lift Forest Price RankBridge More Relation Generic
set_option autoImplicit false
variable {p s H X Y T U A B E Z : Expr} {a b i j n m d k : Nat} {l r u v f g h : Sequence}

def climb (a d n : Nat) := (List.range n).map (fun i => a+(i+1)*d)

theorem climb_last (a d n : Nat) : climb a d (n+1) = climb a d n ++ [a+(n+1)*d] := by
  simp [climb,List.range_succ]

theorem climb_first (a d n : Nat) : climb a d (n+1) = [a+d] ++ climb (a+d) d n := by
  simp only [climb,List.range_succ_eq_map,List.map_cons,List.map_map,List.singleton_append,Nat.zero_add,Nat.one_mul]
  congr 1
  exact List.map_congr_left (fun i _ => by simp [Nat.succ_mul];omega)

theorem grow (tx : Put T [a+d] X) (xy : Put X [a+d+d+1] Y) (v : V Y.values 1 T.values.length = d)
    (m : Nat) : Put T (climb a d (m+1)) (expandY Y m) ∧ I Y m = expandY Y m := by
  let t := T.values.length
  have lx : X.values.length = t+1 := by simp [t,show X.values = _ from tx]
  have ly : Y.values.length = t+1+1 := by simp [show Y.values = _ from xy,lx]
  have x : V Y.values 0 t = a+d := head_val tx (Put_pre xy)
  have y : V Y.values 0 (t+1) = a+d+d+1 := lx ▸ head_val xy (List.prefix_refl _)
  have par : P Y.values 0 (t+1) = some t := initial (by omega) (x.trans_lt (by change _ < V Y.values 0 (t+1);rw [y];omega)) (by intros;omega)
  have val : V Y.values 1 (t+1) = d+1 := by rw [step (r:=0) (by omega),par];simp [x,y];omega
  have site : Inside Y 1 t 1 := by
    refine ⟨?_,by decide,ly⟩
    rw [site_iff_unitDifference,UnitDifference,ly,Nat.add_sub_cancel]
    change V Y.values 1 t = d at v
    exact ⟨keep par (by rw [v,val];omega),by change V Y.values 1 (t+1) - V Y.values 1 t = 1;omega⟩
  refine ⟨?_,I_eq_of_site_le_one (by simp [site.site]) m⟩
  have len : (expandY Y m).values.length = t+1+m := by rw [site.len,Nat.mul_one]
  have column (i : Nat) (hi : i ≤ m) : V (expandY Y m).values 0 (t+i) = a+(i+1)*d := by
    induction i with
    | zero => simpa using (site.old m 0 (Nat.lt_succ_self t)).1.trans x
    | succ i ih =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      simp only [Nat.succ_eq_add_one] at len ih hi ⊢
      have f := site.fp (k:=i) (m:=m) (by omega) (by decide : 0 < 1) (by decide : 0 < 1)
      have w := site.top (k:=i) (m:=m) (by omega) (by decide : 0 < 1)
      simp only [Nat.mul_one,Nat.add_zero,↓reduceIte,par,Option.map_some,place,lt_self_iff_false] at f
      simp only [Nat.mul_one,Nat.add_zero] at w
      have vv : V Y.values 1 t = d := v
      rw [vv] at w
      rw [step (r:=0) (by omega),f] at w
      have lt : V (expandY Y (m+1)).values 0 (t+i) < V (expandY Y (m+1)).values 0 (t+1+i) := layerParent_some_value_lt f
      change V (expandY Y (m+1)).values 0 (t+1+i) - V (expandY Y (m+1)).values 0 (t+i) = d at w
      rw [show t+(i+1) = t+1+i by omega,Nat.succ_mul]
      have old := ih (by omega);omega
  rw [Put];apply seq_ext (by rw [len,List.length_append,climb,List.length_map,List.length_range];omega)
  intro i hi
  rcases lt_or_ge i t with lt|ge
  · rw [List.getElem?_append_left lt]
    exact ((site.old m 0 (by omega : i < t+1)).1.trans (pref_row (Put_pre (put_join tx xy)) 0 lt).1)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ge
  have q : i ≤ m := by omega
  change _ = (T.values ++ climb a d (m+1))[T.values.length+i]?.getD 0
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,climb,List.getElem?_map,
    List.getElem?_range (by omega)];exact column i q

end ZeroY.IBMS.Seven.Deep
