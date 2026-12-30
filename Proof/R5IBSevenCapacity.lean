import R5IBSevenSkip

/-! 先在首层添一个 8，得到显式普通路径，再用插列比较去掉它。 -/
namespace ZeroY.IBMS.Seven.Generic
open Tree Lift Price RankBridge More Relation StrictPath
set_option autoImplicit false
variable {s X Y : Expr} {k i : Nat} {u : Sequence}

def bank (k : Nat) := head k ++ [9]
def extra (k i : Nat) := [k+3,k+5,k+3,8] ++ Next.repeatSeq [7,11] i

theorem extra_high (hk : 5 ≤ k) (i : Nat) : ∀ t ∈ extra k i, 7 ≤ t := by
  intro t ht
  rcases List.mem_append.mp ht with m|m
  · simp at m;omega
  have := Next.repeat_mem m;simp at this;omega

theorem pairs (d : Nat) (g : Below expandY X (u ++ [d] ++ [d+4+1])) (i : Nat) :
    Below expandY X (u ++ Next.repeatSeq [d,d+4] (i+1)) := by
  have e : Below expandY X (u ++ [d] ++ [d+4] ++ [d+1]) := by
    simpa using g.pair ordinary ordinary_two (by omega : 0 < d+1) (by omega : d+1 ≤ d+4) (by omega)
  rw [Next.repeat_pre]
  simpa [Next.repeatSeq] using again ordinary_agrees e (by simp) i

theorem first_space (hk : 5 ≤ k) (bs : Base s) (h : Put s (bank k) X) (i : Nat) :
    Below expandY X (s.values ++ ([3] ++ extra k i ++ [7] ++ [10])) := by
  have f : Below expandY X (s.values ++ head k ++ [9]) := ⟨X,by simpa [Put,bank] using h,.refl⟩
  obtain ⟨x,e,p⟩ := f.pair ordinary ordinary_two (by decide : 0 < 8) (by decide : 8 ≤ 8) (by decide)
  have y : Put s ([3] ++ [k+3,k+5,k+3,8] ++ [8]) x := by simpa [Put,head] using e
  have a := increase (a:=0) (p:=Expr.empty) (stem_base bs) (by simp) (by simp;omega) y
  have t : Below expandY X ((s.values ++ head k ++ [8]) ++ [7] ++ [12]) := by
    obtain ⟨z,ez,dz⟩ := a
    exact ⟨z,by simpa [head] using ez,dz.trans p⟩
  have v := pairs 7 t i
  rw [Next.repeat_step,← List.append_assoc,show [7,7+4] = [7] ++ [11] by rfl,← List.append_assoc] at v
  simpa [extra,head] using v.lower ordinary ordinary_two (by decide : 0 < 10) (by decide)

theorem full_space (hk : 5 ≤ k) (bs : Base s) (h : Put s (bank k) X) (i : Nat) :
    Below expandY X (s.values ++ ([3] ++ extra k i ++ [7,9,k+9,k+11,k+9] ++ Next.repeatSeq [13,17] (i+1))) := by
  obtain ⟨T,t,path⟩ := first_space hk bs h i
  have e := under_ten bs (extra_high hk i) (X:=T) t
  obtain ⟨B,sb,bt⟩ := split_put (l:=[3] ++ extra k i ++ [7]) (u:=[10]) (p:=s) (x:=T) t
  obtain ⟨A,sa,ab⟩ := split_put sb
  have st := stemSeven bs sa (extra_high hk i) ab
  have out : Below expandY X (B.values ++ [9,k+9,k+11,k+9,14]) := by
    have tmp : Below expandY X (expandY T 1).values := ⟨_,rfl,(path_expand _ _ _).trans path⟩
    apply tmp.prefix ordinary
    refine ⟨add 6 (Next.repeatSeq [7,11] i ++ [7]),?_⟩
    rw [e,show B.values = _ from sb]
    simp [add,extra,Nat.add_assoc]
  obtain ⟨q,eq,dq⟩ := out
  have z : Put B ([9] ++ [k+9,k+11,k+9] ++ [14]) q := eq
  have cap := increase (a:=6) (p:=A) st (by simp) (by simp;omega) z
  obtain ⟨w,ew,dw⟩ := cap
  have g : Below expandY X ((B.values ++ [9,k+9,k+11,k+9]) ++ [13] ++ [13+4+1]) :=
    ⟨w,by simpa using ew,dw.trans dq⟩
  simpa [show B.values = _ from sb] using pairs 13 g i

theorem bank_binds (hk : 5 ≤ k) (bs : Base s) (h : Put s (bank k) X) (i : Nat) :
    ∃ Y, Put s (target k i) Y ∧ Normalization.rank Y ≤ Normalization.rank X := by
  obtain ⟨A,e,d⟩ := full_space hk bs h i
  have pos : ∀ t ∈ target k i, 0 < t := by
    rw [target_eq]
    intro t ht
    rcases List.mem_append.mp ht with m|m
    · simp [profile] at m
      rcases m with rfl|rfl|rfl|rfl|m|rfl <;> try omega
      have := Next.repeat_mem m;simp at this;omega
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m;omega
  obtain ⟨Y,y⟩ := emit s bs.1 _ pos
  let v := Next.repeatSeq [7,11] i ++ [7,9,k+9,k+11,k+9] ++ Next.repeatSeq [13,17] (i+1)
  obtain ⟨w,eq⟩ : ∃ w, v = 7::w := by
    cases i with
    | zero => exact ⟨_,rfl⟩
    | succ i => unfold v; rw [Next.repeat_pre [7,11]]; exact ⟨_,rfl⟩
  have left : Y.values = (s.values ++ head k) ++ (7::w) := by
    rw [← eq,show Y.values = _ from y];simp [target,v]
  have right : A.values = (s.values ++ head k) ++ (8::7::w) := by
    rw [← eq,e];simp [head,extra,v]
  exact ⟨Y,y,(Branch.ranks (insert_before left right (by decide))).2.trans (path_le d)⟩

theorem banks (hk : 5 ≤ k) (hx : Put s (entry k) X) (i : Nat) :
    Below expandY X (s.values ++ Next.repeatSeq (bank k) i) := by
  cases i with
  | zero => exact ⟨s,by simp [Next.repeatSeq],ordinary.path_prefix (Put_pre hx)⟩
  | succ i =>
    have b : Below expandY X ((s.values ++ [3,k+3]) ++ [k+6]) := ⟨X,by simpa [Put,entry] using hx,.refl⟩
    have c := b.pair ordinary ordinary_two (by omega : 0 < k+3+1) (by omega : k+3+1 ≤ k+5) (by omega)
    have d : Below expandY X ((s.values ++ [3]) ++ [k+3] ++ [k+5] ++ [k+3+1]) := by simpa using c
    have e : Below expandY X ((s.values ++ head k) ++ [k+5]) := by
      simpa [head] using again ordinary_agrees d (by simp) 1
    have g : Below expandY X (s.values ++ [3] ++ [k+3,k+5,k+3,9] ++ [3+1]) := by
      simpa [head] using e.pair ordinary ordinary_two (by decide : 0 < 4) (by decide : 4 ≤ 9) (by omega)
    rw [Next.repeat_pre]
    simpa [bank,head,Next.repeatSeq] using again ordinary_agrees g (by simp;omega) i

end ZeroY.IBMS.Seven.Generic
