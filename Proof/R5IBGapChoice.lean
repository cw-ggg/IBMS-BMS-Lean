import R5IBGapSource

/-! 合格方案中只能冻结第三列。完整冻结的第一块字典序唯一最小。 -/
namespace ZeroY.IBMS.Gap
set_option autoImplicit false
variable {k d r : Nat} {a : Expr} {G : Freeze}

def C (a : Expr) (G : Freeze) (k r : Nat) := StrictPath.W a G (k-2) 0 1 r

theorem lengthA (ha : a.values = A k d) : a.values.length-1 = 3 := by rw [ha]; rfl

theorem child_len (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d) (G : Freeze) :
    (frozen a G 1).values.length = 6 := by
  rw [frozen_at_site (siteA hd hk ha),frozenRow_length (siteA hd hk ha),lengthA ha]

theorem real (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hg : Accepted a 1 G) (hr : r ≤ k-2) (j : Nat) (hj : j < 6) :
    V (frozen a G 1).values r j = C a G k r j := by
  have site := siteA hd hk ha
  have len := child_len hd hk ha G
  have bound : j < a.values.length-1+1*(a.values.length-1-0) := by rw [lengthA ha]; exact hj
  induction r generalizing j with
  | zero => rw [base,frozen_at_site site]; rfl
  | succ r ih =>
    have low : r < k-2 := by omega
    have realp := hg.low (m:=0) site low (show j < (frozen a G 1).values.length by omega)
    change P (frozen a G 1).values r j = _ at realp
    have atj := ih low.le j hj bound
    rw [step (by omega : j < (frozen a G 1).values.length),realp,atj]
    have recu := StrictPath.copy_rec site (m:=0) hg low bound
    change C a G k r j = C a G k (r+1) j + ((frozenParent a G 0 r j).map (C a G k r)).getD 0 at recu
    rw [recu]
    cases hp : frozenParent a G 0 r j with
    | none =>
      rw [hp] at realp
      have hn := (none_iff (frozen a G 1).legal (r:=r) (j:=j) (by omega)).mp realp
      rw [atj,recu,hp] at hn
      simpa using hn.symm
    | some p =>
      rw [hp] at realp
      have lt := layerParent_some_lt realp
      simp only [Option.map_some,Option.getD_some,ih low.le p (by omega) (by omega),Nat.add_sub_cancel]

theorem root_values (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hg : Accepted a 1 G) (hr : r ≤ k-2) : C a G k r 0 = 1 ∧ C a G k r 3 = k-1-r := by
  have w := StrictPath.first_value (siteA hd hk ha) (m:=0) hg hr
  have u := rowsA hd hk hr
  have w0 := w 0 (by rw [lengthA ha]; decide)
  have w3 := w 3 (by rw [lengthA ha])
  rw [lengthA ha,if_neg (by decide),Nat.add_zero] at w0
  rw [lengthA ha,if_pos rfl] at w3
  change C a G k r 0 = V a.values r 0 at w0
  change C a G k r 3 + 1 = V a.values r 3 at w3
  rw [ha,u.v0] at w0
  rw [ha,u.v3] at w3
  exact ⟨w0,by omega⟩

theorem recur (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hg : Accepted a 1 G) (hr : r < k-2) {j : Nat} (hj : j < 6) :
    C a G k r j = C a G k (r+1) j + ((frozenParent a G 0 r j).map (C a G k r)).getD 0 :=
  StrictPath.copy_rec (siteA hd hk ha) (m:=0) hg hr (j:=j) (by rw [lengthA ha]; exact hj)

theorem fp4 (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d) (hr : r < k-2) (G : Freeze) :
    frozenParent a G 0 r 4 = if (r,1) ∈ G then some 0 else some 3 := by
  have p := (rowsA hd hk hr.le).p1
  have al : (A k d).length = 4 := rfl
  simp [frozenParent,copiedMountainParent,ha,al,p]

theorem lower4 (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hg : Accepted a 1 G) (hr : r ≤ k-2) : k-r ≤ C a G k r 4 := by
  induction hr using Nat.decreasingInduction with
  | self =>
    rw [C,StrictPath.W,frozenRow_top,lengthA ha,ha,topA hd hk]
    change k-(k-2) ≤ 2; omega
  | of_succ r hr ih =>
    rw [recur hd hk ha hg hr (by decide : 4 < 6),fp4 hd hk ha hr]
    obtain ⟨u,v⟩ := root_values hd hk ha hg hr.le
    split <;> simp only [Option.map_some,Option.getD_some,u,v] <;> omega

theorem no_bottom (hg : Accepted a 1 G) (j : Nat) : (0,j) ∉ G := by
  intro h
  obtain ⟨_,_,_,bad,_⟩ := hg.allowed h
  exact (Nat.lt_irrefl 0) bad

theorem direct4 (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hg : Accepted a 1 G) (hr : r < k-2) : frozenParent a G 0 r 4 = some 3 := by
  have eq (t : Nat) (ht : t < k-2) : P (frozen a G 1).values t 4 = frozenParent a G 0 t 4 :=
    hg.low (m:=0) (siteA hd hk ha) ht (j:=4) (by rw [child_len hd hk ha]; decide)
  induction r with
  | zero => rw [fp4 hd hk ha hr,if_neg (no_bottom hg 1)]
  | succ r ih =>
    rw [← eq _ hr]
    apply keep ((eq r (by omega)).trans (ih (by omega)))
    rw [real hd hk ha hg hr.le 3 (by decide),real hd hk ha hg hr.le 4 (by decide),
      (root_values hd hk ha hg hr.le).2]
    have := lower4 hd hk ha hg hr.le
    omega

theorem value4 (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hg : Accepted a 1 G) (hr : r ≤ k-2) : C a G k r 4 = b (k-r) := by
  induction hr using Nat.decreasingInduction with
  | self =>
    rw [C,StrictPath.W,frozenRow_top,lengthA ha,ha,topA hd hk,show k-(k-2)=2 by omega]; rfl
  | of_succ r hr ih =>
    rw [recur hd hk ha hg hr (by decide : 4 < 6),direct4 hd hk ha hg hr,ih,b_step hr]
    exact congrArg (_ + ·) (root_values hd hk ha hg hr.le).2

theorem subset (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hg : Accepted a 1 G) : G ⊆ F d := by
  rintro ⟨r,j⟩ h
  obtain ⟨z,y,e,lo,hi,lj,hj,p,_⟩ := hg.allowed h
  rw [siteA hd hk ha] at e
  cases e
  change 0 < r at lo
  change r < k-2 at hi
  change 0 < j at lj
  rw [lengthA ha] at hj
  change j < 3 at hj
  rcases show j=1 ∨ j=2 by omega with rfl|rfl
  · have pe := direct4 hd hk ha hg hi
    rw [fp4 hd hk ha hi,if_pos h] at pe; contradiction
  · change P a.values r 2 = some 0 at p
    rw [ha,(rowsA hd hk hi.le).p2,edge,if_neg lo.ne'] at p
    exact (memF ..).mpr ⟨⟨lo,by split at p <;> first | assumption | contradiction⟩,rfl⟩

theorem fp5 (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d) (hr : r < k-2)
    (hg : Accepted a 1 G) : frozenParent a G 0 r 5 = if r = 0 then some 4 else
      if r < d then (if (r,2) ∈ G then some 0 else some 3) else none := by
  have p := (rowsA hd hk hr.le).p2
  have al : (A k d).length = 4 := rfl
  simp [frozenParent,copiedMountainParent,ha,al,p,edge]
  split_ifs <;> first | rfl | subst r; exact False.elim (no_bottom hg 2 (by assumption))

theorem lower5 (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hg : Accepted a 1 G) (hr : r ≤ k-2) (hp : 0 < r) : max 1 (d+1-r) ≤ C a G k r 5 := by
  induction hr using Nat.decreasingInduction with
  | self =>
    rw [C,StrictPath.W,frozenRow_top,lengthA ha,ha,topA hd hk]
    change max 1 (d+1-(k-2)) ≤ 1; omega
  | of_succ r hr ih =>
    specialize ih (by omega)
    rw [recur hd hk ha hg hr (by decide : 5 < 6),fp5 hd hk ha hr hg,if_neg hp.ne']
    obtain ⟨u,v⟩ := root_values hd hk ha hg hr.le
    split_ifs <;> simp only [Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,u,v] <;> omega

theorem first_block (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hg : Accepted a 1 G) : (frozen a G 1).values = [1,k,k+d,k-1,b k,b k + C a G k 1 5] := by
  have site := siteA hd hk ha
  have w := StrictPath.first_value site (m:=0) hg (Nat.zero_le _)
  have front (j : Nat) (hj : j < 3) : C a G k 0 j = (A k d)[j]?.getD 0 := by
    have x := w j (by rw [lengthA ha]; omega)
    rw [lengthA ha,if_neg hj.ne,Nat.add_zero,StrictPath.V,ha] at x
    exact x
  have q4 := value4 hd hk ha hg (Nat.zero_le _)
  have q5 := recur hd hk ha hg (by omega : 0 < k-2) (by decide : 5 < 6)
  rw [fp5 hd hk ha (by omega) hg,if_pos rfl,Option.map_some,Option.getD_some,q4,Nat.sub_zero,Nat.add_comm] at q5
  refine seq_ext (child_len hd hk ha G) ?_
  intro j hj
  rw [child_len hd hk ha] at hj
  rw [frozen_at_site site]
  change C a G k 0 j = _
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl
  · exact front 0 (by decide)
  · exact front 1 (by decide)
  · exact front 2 (by decide)
  · exact (root_values hd hk ha hg (Nat.zero_le _)).2
  · exact q4
  · exact q5

theorem ordinary_block (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d) :
    ∃ z, b k+d < z ∧ (expandY a 1).values = [1,k,k+d,k-1,b k,z] := by
  have hg : Accepted a 1 ∅ := .inl rfl
  have u := lower5 hd hk ha hg (by omega : 2 ≤ k-2) (by decide)
  have w := recur hd hk ha hg (by omega : 1 < k-2) (by decide : 5 < 6)
  rw [fp5 hd hk ha (by omega) hg,if_neg (by decide),if_pos (by omega),
    if_neg (Finset.notMem_empty _),Option.map_some,Option.getD_some,
    (root_values hd hk ha hg (by omega)).2] at w
  rw [show 1+1 = (2 : Nat) by decide] at w
  refine ⟨b k + C a ∅ k 1 5,by omega,?_⟩
  rw [← frozen_empty]; exact first_block hd hk ha hg

theorem optimum (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hg : Accepted a 1 G) : (frozen a (F d) 1).values ≤ (frozen a G 1).values := by
  let s : Expr := ⟨S k d,legalS hd hk⟩
  have hs : s.values = S k d := rfl
  rw [frozen_eq hd hk ha hs 0,expandY_zero,first_block hd hk ha hg]
  change [1,k,k+d,k-1,b k,b k+d] ≤ _
  have low := lower5 hd hk ha hg (by omega : 1 ≤ k-2) (by decide)
  rcases show d = C a G k 1 5 ∨ d < C a G k 1 5 by omega with e|e
  · rw [← e]
  · apply le_of_lt
    simp only [List.cons_lt_cons_self]
    exact List.Lex.rel (Nat.add_lt_add_left e (b k))

theorem unique_minimum (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hf : Accepted a 1 (F d)) (hg : Accepted a 1 G) (ne : G ≠ F d) :
    (frozen a (F d) 1).values < (frozen a G 1).values := by
  apply lt_of_le_of_ne (optimum hd hk ha hg)
  exact fun e => ne (hg.ext hf (Expr.ext e.symm))

theorem selected_of_good (hd : 2 ≤ d) (hk : d+2 ≤ k) (ha : a.values = A k d)
    (hf : Accepted a 1 (F d)) (m : Nat) : selected a (m+1) = F d := by
  rw [selected_eq]
  by_contra h
  exact not_lt.mpr (I_min hf) (unique_minimum hd hk ha hf (selected_accepted a 1) h)

end ZeroY.IBMS.Gap
