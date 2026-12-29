import R5IBMorePath

/-! 计算末尾再添 4 的实际来源，保留此前所有的 4。 -/
namespace ZeroY.IBMS.More
open Gap LocalFreeze Tree
set_option autoImplicit false

variable {x p T : Expr} {k n j : Nat}

theorem w_zero (pos : 0 < x.values.length) : W x 0 1 0 0 = 3 := by
  rw [W_root]; change StrictPath.V x 0 0 + 1 + 1 = _
  rw [StrictPath.V_zero x _ pos]

theorem w_large (hj : j < x.values.length) (par : P x.values 0 j = some 0)
    (h : V x.values 0 j = k) (hk : 4 ≤ k) : W x 0 1 0 j = k+3 := by
  have pos := left _ _ par
  have d := StrictPath.root_column (a:=x) hj par h (show 1+2 ≤ k by omega)
  have v : V x.values 1 j = k-1 := d.1
  have ok : High x 0 1 j := (high_root d.2).mpr (by omega)
  rw [W_step pos par,w_zero (pos.trans hj),inc_high ok,v]; omega

theorem w_head (hk : 4 ≤ k) (pref : [1,k,k+2,k,4] <+: x.values) (hj : j < 4) :
    W x 0 1 0 j = (head k)[j]?.getD 0 := by
  have f := Price.four hk x.legal pref (by decide) hk
  have len : 5 ≤ x.values.length := pref.length_le
  obtain ⟨l,e⟩ := pref
  have h1 : V x.values 0 1 = k := by rw [← e]; rfl
  have h2 : V x.values 0 2 = k+2 := by rw [← e]; rfl
  have h3 : V x.values 0 3 = k := by rw [← e]; rfl
  have w1 := w_large (by omega) f.p1 h1 hk
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl
  · exact w_zero (by omega)
  · exact w1
  · have d : V x.values 1 2 = 2 := by
      rw [step (r:=0) (by omega),f.p2]; change V _ _ _ - V _ _ _ = _
      rw [h1,h2]; omega
    rw [W_step (by decide : 0 < 2) f.p2,inc_low (by omega) (by decide),d,w1]
    rfl
  · exact w_large (by omega) f.p3 h3 hk

theorem base_four (hk : 4 ≤ k) (hx : x.values = Gap.A k 2 ++ List.replicate n 4) :
    Price.High x.values 4 := by
  rw [hx]
  exact Price.high_cons (l:=[k,k+2,k] ++ List.replicate n 4) (by simp [List.mem_replicate]; omega) rfl

theorem tail_four (hk : 4 ≤ k) (hx : x.values = Gap.A k 2 ++ List.replicate n 4)
    (lo : 4 ≤ j) (hi : j < x.values.length) :
    P x.values 0 j = some 0 ∧ V x.values 0 j = 4 := by
  have val : x.values[j]?.getD 0 = 4 := by
    have len : (Gap.A k 2).length = 4 := rfl
    rw [hx,List.length_append,len,List.length_replicate] at hi
    rw [hx,List.getElem?_append_right (show (Gap.A k 2).length ≤ j from lo),len,
      List.getElem?_replicate_of_lt (by omega)]; rfl
  refine ⟨initial (by omega) ?_ ?_,val⟩
  · rw [val,hx]; exact (by decide : 1 < 4)
  · rw [val]; intro i a b; exact (base_four hk hx).2 _ a (b.trans hi)

/-- 每个正参数选择均由同一普通来源计算。 -/
theorem origin (hk : 4 ≤ k) (ht : T.values = Gap.A k 2 ++ List.replicate n 4) (hx : Put T [4] x) :
    ∃ d, Put T (piece k (n+1)) d ∧ ∀ m, I x (m+1) = expandY d m := by
  have ex : x.values = Gap.A k 2 ++ List.replicate (n+1) 4 := by
    rw [List.replicate_succ',← List.append_assoc,← ht]; exact hx
  have len : x.values.length = 4+n+1 := by simp [ex,Gap.A,Nat.add_assoc]; omega
  have hj : 4+n < x.values.length := by omega
  have tf := tail_four hk ex (Nat.le_add_right 4 n) hj
  have r (i : Nat) (hi : i ≤ 2) := StrictPath.root_column (a:=x) hj tf.1 tf.2 (show i+2 ≤ 4 by omega)
  have site : Site x (4+n) 0 1 := ⟨by omega,(r 1 (by decide)).2,(r 2 le_rfl).2,
    StrictPath.V_zero x _ (by omega),(r 1 (by decide)).1⟩
  refine ⟨D site 0,?_,LocalFreeze.identity site tf.1⟩
  have pref : [1,k,k+2,k,4] <+: x.values := ⟨List.replicate n 4,by rw [ex,List.replicate_succ]; rfl⟩
  have b : block x (4+n) 0 1 0 = piece k n := by
    apply seq_ext (by simp [block,piece,head]; omega)
    intro j hi
    simp only [block,List.length_map,List.length_range,Nat.sub_zero] at hi
    rw [block,Nat.sub_zero,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some,
      Nat.zero_add,piece]
    rcases lt_or_ge j 4 with lt|ge
    · rw [List.getElem?_append_left (show j < (head k).length from lt)]
      exact w_head hk pref lt
    obtain ⟨p,v⟩ := tail_four hk ex ge (by omega : j < x.values.length)
    rw [w_large (by omega) p v le_rfl,List.getElem?_append_right (show (head k).length ≤ j from ge),
      show (head k).length = 4 from rfl,List.getElem?_replicate_of_lt (by omega)]; rfl
  have tl : T.values.length = 4+n := by simp [ht,Gap.A]; omega
  have pre : x.values.take (4+n) = T.values := by rw [← tl,show x.values = _ from hx,List.take_left]
  rw [Put,D]; dsimp only
  rw [pre,b,w_zero (by omega : 0 < x.values.length),piece,piece,List.replicate_succ',List.append_assoc,
    List.append_assoc]

end ZeroY.IBMS.More
