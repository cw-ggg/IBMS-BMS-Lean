import R5IBCore

/-! 从原版两个共同块的实际检查，推出任意正参数的来源等式。 -/
namespace ZeroY.IBMS
set_option autoImplicit false

/-- 固定相位下，父位置要么固定（包括无父），要么以块长为步长平移。 -/
def Affine (L : Nat) (f : Nat → Option Nat) : Prop :=
  (∀ n, f n = f 0) ∨ ∃ a, ∀ n, f n = some (a + n * L)

theorem Affine.ext {L : Nat} {f g : Nat → Option Nat} (hf : Affine L f) (hg : Affine L g)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (n : Nat) : f n = g n := by
  rcases hf with hf | ⟨a,hf⟩ <;> rcases hg with hg | ⟨b,hg⟩
  · rw [hf n,hg n,h0]
  · rw [hf n,h0,hg 0,hg n]
    rw [hf 1,h0,hg 0,hg 1] at h1
    simp only [Option.some.injEq, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at h1
    rw [show L = 0 by omega]
    simp
  · rw [hg n,← h0,hf 0,hf n]
    rw [hg 1,← h0,hf 0,hf 1] at h1
    simp only [Option.some.injEq, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at h1
    rw [show L = 0 by omega]
    simp
  · rw [hf 0,hg 0] at h0
    simp only [Option.some.injEq, Nat.zero_mul, Nat.add_zero] at h0
    rw [hf n,hg n,h0]

private theorem affine_map (L y k : Nat) (p : Option Nat) :
    Affine L (fun n => p.map fun a => if a < y then a else a + (k+n)*L) := by
  cases p with
  | none => exact .inl (fun _ => rfl)
  | some a =>
    by_cases ha : a < y
    · left; simp [ha]
    · right; exact ⟨a+k*L, fun n => by simp [ha,Nat.add_mul,Nat.add_assoc]⟩

theorem frozenParent_at (s : Expr) (F : Freeze) (r y k i L : Nat)
    (hl : s.values.length - 1 - y = L) (hi : i < L) :
    let x := s.values.length - 1
    let c := if i = 0 then x else y+i
    let p := mountainParent s.values r c
    frozenParent s F y r (x + k*L + i) =
      if (r,c) ∈ F then p else p.map fun a =>
        if a < y then a else a + (if i = 0 then k else k+1)*L := by
  let x := s.values.length - 1
  have hoff : x + k*L + i - y = i + (k+1)*L := by dsimp [x]; rw [Nat.succ_mul]; omega
  have hd : (x + k*L + i - y) / L = k+1 := by
    rw [hoff, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  have hm : (x + k*L + i - y) % L = i := by
    rw [hoff, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hx : x ≤ x + k*L + i := by omega
  dsimp only [x] at hd hm hx
  simp only [frozenParent, copiedMountainParent, hl, hm, hd, hx, Nat.not_lt_of_ge hx,
    true_and, ↓reduceIte, Nat.add_eq_left, Nat.add_sub_cancel]
  split <;> simp_all only

theorem frozenParent_affine (s : Expr) (F : Freeze) (r y k i L : Nat)
    (hl : s.values.length - 1 - y = L) (hi : i < L) :
    Affine L (fun n => frozenParent s F y r (s.values.length-1 + (k+n)*L + i)) := by
  simp only [frozenParent_at s F r y _ i L hl hi]
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte]
    split
    · exact .inl (fun _ => rfl)
    · exact affine_map _ _ _ _
  · simp only [hi0, ↓reduceIte, show ∀ n, k+n+1 = k+1+n by intros; omega]
    split
    · exact .inl (fun _ => rfl)
    · exact affine_map _ _ _ _

/-- 从第 2 块起按相位使用两点唯一性。前缀和第 1 块由检查直接给出。 -/
theorem VerifySource.parents {s : Expr} {F : Freeze} {h y : Nat}
    (hv : VerifySource s F h y) (hs : expansionSite s.values = some (h,y))
    {r : Nat} (hr : r < h) :
    frozenParent s F y r = frozenParent (source s F y) ∅ (s.values.length-1) r := by
  let x := s.values.length-1
  let L := x-y
  let t := source s F y
  have hy : y < x := expansionSite_root_lt hs
  have hL : 0 < L := by unfold L; omega
  have hl : t.values.length-1 = x + L := by
    have := source_length hs F
    dsimp only at this
    dsimp only [t,x,L]; omega
  have small (j : Nat) (hj : j < x + 3*L) := hv.2.2.2 r hr j (by
    rw [frozen_values hs (by decide : 0 < 3), frozenRow_length hs]; exact hj)
  funext j
  by_cases hj : j < x+L
  · exact small j (by omega)
  let n := (j - (x+L)) / L
  let i := (j - (x+L)) % L
  have hi : i < L := Nat.mod_lt _ hL
  have eq : j = x+L+n*L+i := by
    have hu := Nat.div_add_mod (j - (x+L)) L
    rw [Nat.mul_comm] at hu
    dsimp only [n,i]; omega
  have ha := frozenParent_affine s F r y 1 i L rfl hi
  have hb := frozenParent_affine t ∅ r x 0 i L hv.2.1 hi
  change Affine L (fun n => frozenParent s F y r (x + (1+n)*L+i)) at ha
  simp only [Nat.one_add, Nat.succ_mul, Nat.zero_add, hl] at ha hb
  have he (k : Nat) : x+(k*L+L)+i = x+L+k*L+i := by omega
  simp only [he] at ha
  rw [eq]
  exact ha.ext hb (small _ (by omega)) (small _ (by omega)) n

theorem frozenRow_top (s : Expr) (F : Freeze) (h y m : Nat) :
    frozenRow s F h y m h =
      copyMountainRow (mountainLayer s.values h).values y (s.values.length-1) m := by
  simp only [frozenRow, List.drop_eq_nil_of_le (by simp : (List.range h).length ≤ h), List.foldr_nil]

private theorem copy_all {u v : Sequence} {x y z : Nat}
    (hx : x ≤ u.length) (hy : y ≤ x) (hz : z ≤ v.length) (hl : z = x+(x-y))
    (he : copyMountainRow u y x 3 = copyMountainRow v x z 2) (m : Nat) :
    copyMountainRow u y x (m+1) = copyMountainRow v x z m := by
  have hl' : x ≤ z := by omega
  rw [copyMountainRow_succ, copyMountainRow_succ v] at he
  obtain ⟨he',hb⟩ := List.append_inj he (by
    rw [copyMountainRow_length hx hy, copyMountainRow_length hz hl']; omega)
  induction m with
  | zero =>
    rw [copyMountainRow_succ, copyMountainRow_succ v] at he'
    exact List.append_inj_left he' (by
      rw [copyMountainRow_length hx hy, copyMountainRow_length hz hl']; omega)
  | succ m ih => rw [copyMountainRow_succ, copyMountainRow_succ v, ih, hb]

theorem VerifySource.rows {s : Expr} {F : Freeze} {h y : Nat}
    (hv : VerifySource s F h y) (hs : expansionSite s.values = some (h,y)) (m r : Nat) :
    frozenRow s F h y (m+1) r =
      frozenRow (source s F y) ∅ h (s.values.length-1) m r := by
  have he := hv.2.2.1 h (Nat.le_refl h)
  rw [frozenRow_top, frozenRow_top] at he
  have ht := copy_all (by simp [mountainLayer,layerAfter_length])
    (expansionSite_root_lt hs).le (by simp [mountainLayer,layerAfter_length])
    (by rw [source_length hs]; simp) he m
  unfold frozenRow
  rw [ht]
  apply sumRow_foldr_congr_parent
  intro i hi _ _
  rw [hv.parents hs (List.mem_range.mp (List.mem_of_mem_drop hi))]

theorem VerifySource.identity {s : Expr} {F : Freeze} {h y : Nat}
    (hv : VerifySource s F h y) (hs : expansionSite s.values = some (h,y)) (m : Nat) :
    frozen s F (m+1) = expandY (source s F y) m := by
  apply Expr.ext
  rw [frozen_values hs (by omega : 0 < m+1), hv.rows hs, expandY_values, expandYRaw, hv.1]
  simp only [frozenRow, List.drop_zero, frozenParent_empty]

end ZeroY.IBMS
