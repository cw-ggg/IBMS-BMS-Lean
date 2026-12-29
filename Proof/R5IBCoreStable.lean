import R5IBCoreGraph
import R5IBCorePrefix

/-! 第一块唯一确定合格方案，因而所有正参数同选。 -/
namespace ZeroY.IBMS
set_option autoImplicit false

theorem Accepted.low {s : Expr} {F : Freeze} {h y m r j : Nat}
    (ha : Accepted s (m+1) F) (hs : expansionSite s.values = some (h,y))
    (hr : r < h) (hj : j < (frozen s F (m+1)).values.length) :
    mountainParent (frozen s F (m+1)).values r j = frozenParent s F y r j := by
  rcases ha with rfl | ⟨_,_,h',y',hs',hv,_⟩
  · rw [frozen_empty] at hj ⊢
    exact ordinary_low hs hr hj
  · rw [hs] at hs'
    cases hs'
    exact hv.low hs hr hj

theorem Accepted.allowed {s : Expr} {F : Freeze} {m : Nat} (ha : Accepted s m F)
    {e : Nat × Nat} (he : e ∈ F) : Candidate s e.1 e.2 := by
  rcases ha with rfl | ⟨_,hc,_⟩
  · exact False.elim (Finset.notMem_empty e he)
  · exact hc e he

theorem Accepted.detect {s : Expr} {F : Freeze} {h y r j : Nat}
    (ha : Accepted s 1 F) (hs : expansionSite s.values = some (h,y))
    (hr : r < h) (hy : y < j) (hj : j < s.values.length-1)
    (hp : mountainParent s.values r j = some y) :
    (r,j) ∈ F ↔ mountainParent (frozen s F 1).values r (s.values.length-1 + (j-y)) = some y := by
  have hi : j-y < s.values.length-1-y := by omega
  have hlt : s.values.length-1+(j-y) < (frozen s F 1).values.length := by
    rw [frozen_at_site hs, frozenRow_length hs]; omega
  have he := frozenParent_at s F r y 0 (j-y) _ rfl hi
  simp only [Nat.zero_mul,Nat.add_zero,show j-y ≠ 0 by omega,↓reduceIte,
    Nat.add_sub_of_le hy.le,hp,Option.map_some,Nat.lt_irrefl] at he
  rw [ha.low (m := 0) hs hr hlt,he]
  by_cases hf : (r,j) ∈ F <;> simp [hf]
  omega

theorem Accepted.ext {s : Expr} {F G : Freeze} (hf : Accepted s 1 F) (hg : Accepted s 1 G)
    (he : frozen s F 1 = frozen s G 1) : F = G := by
  apply Finset.ext
  rintro ⟨r,j⟩
  by_cases hc : Candidate s r j
  · obtain ⟨h,y,hs,_,hr,hy,hj,hp,_⟩ := hc
    rw [hf.detect hs hr hy hj hp,hg.detect hs hr hy hj hp,he]
  · exact iff_of_false (fun h => hc (hf.allowed h)) (fun h => hc (hg.allowed h))

theorem take_mono_lex {u v : Sequence} (h : u ≤ v) (k : Nat) : u.take k ≤ v.take k := by
  rcases lt_or_eq_of_le h with hl | rfl
  · clear h
    change List.Lex (· < ·) u v at hl
    induction hl generalizing k with
    | nil => cases k with
      | zero => exact le_rfl
      | succ _ => exact le_of_lt List.Lex.nil
    | rel e => cases k with
      | zero => exact le_rfl
      | succ k => exact le_of_lt (List.Lex.rel e)
    | cons _ ih => cases k with
      | zero => exact le_rfl
      | succ k =>
        simp only [List.take_succ_cons]
        rcases lt_or_eq_of_le (ih k) with hl | he
        · exact le_of_lt (List.Lex.cons hl)
        · rw [he]
  · exact le_rfl

theorem selected_eq (s : Expr) (m : Nat) : selected s (m+1) = selected s 1 := by
  have hf := (accepted_iff_first s _ m).mp (selected_accepted s (m+1))
  have hg := selected_accepted s 1
  apply hf.ext hg
  apply Expr.ext
  apply le_antisymm _ (I_min hf)
  have hp (F : Freeze) := List.prefix_iff_eq_take.mp (frozen_prefix s F (by omega : 1 ≤ m+1))
  rw [I,hp (selected s (m+1)),hp (selected s 1),frozen_length,frozen_length]
  exact take_mono_lex (I_min ((accepted_iff_first s _ m).mpr hg)) _

theorem I_prefix (s : Expr) {m n : Nat} (hm : m ≤ n) :
    (I s m).values <+: (I s n).values := by
  cases m with
  | zero => rw [I_zero,expandY_zero]; exact I_front s n
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      rw [I,I,selected_eq s m,selected_eq s n]
      exact frozen_prefix s (selected s 1) hm

theorem I_source {s : Expr} (he : selected s 1 ≠ ∅) :
    ∃ h y, expansionSite s.values = some (h,y) ∧ VerifySource s (selected s 1) h y ∧
      ∀ m, I s (m+1) = expandY (source s (selected s 1) y) m := by
  obtain ⟨_,_,h,y,hs,hv,_⟩ := (selected_accepted s 1).resolve_left he
  exact ⟨h,y,hs,hv,fun m => by rw [I,selected_eq,hv.identity hs]⟩

end ZeroY.IBMS
