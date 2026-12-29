import R5IBMoreSeed

/-! 普通侧固定上界。先留出一列，再在其下依次重复叶与整棵子树。 -/
namespace ZeroY.IBMS.More
open Tree Price RankBridge StrictPath Relation
set_option autoImplicit false

variable {x s p y : Expr} {k : Nat}

def entry (k : Nat) : Sequence := [3,k+3,k+6]

def head (k : Nat) : Sequence := [3,k+3,k+5,k+3]

def piece (k n : Nat) : Sequence := head k ++ List.replicate n 7

def forest (k n m : Nat) : Sequence := (List.range m).flatMap (fun _ => piece k n)

theorem floor (n : Nat) : ∀ c ∈ piece k n, 3 ≤ c := by
  simp [piece,head,List.mem_replicate]

theorem forest_floor (n m : Nat) : ∀ c ∈ forest k n m, 3 ≤ c := by
  intro c hc
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hc
  exact floor n c h

theorem forest_more (k n m : Nat) : forest k n (m+1) = forest k n m ++ piece k n := by
  rw [forest,List.range_succ,List.flatMap_append,List.flatMap_singleton]; rfl

private theorem small_two : expandYRaw [1,4,6,4] 2 = [1,4,6,3,7,10,6,11,15] := by decide +kernel
private theorem small_one : expandYRaw [1,4,6,3,7,10,4] 1 = [1,4,6,3,7,10,3,7,10] := by decide +kernel

/-- 同时取得底串 s 及比 P 严格小的普通上界 x。 -/
theorem witness (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ s x, Base s ∧ rank p ≤ Normalization.rank s ∧ Put s (entry k) x ∧ TransGen YStep x p := by
  let t : Expr := ⟨Gap.S k 2,Gap.legalS le_rfl hk⟩
  have ht : t.values = Gap.S k 2 := rfl
  have le := (Gap.strict_rank le_rfl hk hp ht).1
  have aux (s : Expr) (hs : Base s) (q : Path expandY t s) (b : Below expandY p (s.values ++ entry k)) :
      ∃ s x, Base s ∧ rank p ≤ Normalization.rank s ∧ Put s (entry k) x ∧ TransGen YStep x p := by
    obtain ⟨x,e,path⟩ := b
    refine ⟨s,x,hs,le.trans (path_le q),e,(path_cases path).resolve_left ?_⟩
    intro eq
    rw [eq,hp] at e
    have len := congrArg List.length e
    simp [Gap.A,entry] at len
    have hlen : 1 < s.values.length := by
      by_contra! bad
      have pos := hs.1
      have f := (base_first hs).2.1
      have se : s.values = [1] := Gap.seq_ext (by change s.values.length = 1; omega)
        (by intro j hj; rw [show j = 0 by omega]; exact f)
      rw [se,Gap.A,entry] at e; simp at e
    omega
  by_cases big : 5 ≤ k
  · obtain ⟨v,ev,pv⟩ := strict_four le_rfl hk hp ht
    have bg : 4 ≤ Gap.b k := by have := Gap.b_gt (by omega : 2 ≤ k); omega
    have h (l : Nat) (hl : l ≤ 4) : High t.values l := by
      rw [ht,Gap.S]; exact high_cons (by simp; omega) rfl
    apply aux t (h 3 (by decide)) .refl
    have b : Below expandY p (expandY v 1).values :=
      ⟨_,rfl,(path_expand _ _ _).trans pv.to_reflTransGen⟩
    exact b.prefix ordinary (first_three (d:=2) le_rfl hk ev
      (by rw [ht]; exact ⟨[k-1,Gap.b k,Gap.b k+2,Gap.b k],rfl⟩) (h 4 le_rfl).2)
  · obtain rfl : k = 4 := by omega
    let s : Expr := ⟨[1,4,6,3,7,10],by simp [Legal]⟩
    have hst : Path expandY t s := by
      have b : Below expandY s ([1,4,6,3,7] ++ [10]) := ⟨s,rfl,.refl⟩
      obtain ⟨v,e,q⟩ := b.pair ordinary ordinary_two (by decide : 0 < 7) (by decide : 7 ≤ 9) (by decide)
      rwa [show v = t from Expr.ext e] at q
    apply aux s (high_cons (l:=[4,6,3,7,10]) (by simp) rfl) hst
    have e₂ : (expandY p 2).values = [1,4,6,3,7,10,6,11,15] := by
      rw [expandY_values,hp]; exact small_two
    have b : Below expandY p (expandY p 2).values := ⟨_,rfl,path_expand _ _ _⟩
    have c : Below expandY p (s.values ++ [6]) := b.prefix ordinary ⟨[11,15],e₂.symm⟩
    obtain ⟨u,eu,pu⟩ := c.lower ordinary ordinary_two (by decide : 0 < 4) (by decide)
    exact ⟨expandY u 1,by rw [expandY_values,eu]; exact small_one,(path_expand _ _ _).trans pu⟩

theorem leaves (hk : 4 ≤ k) (hx : Put s (entry k) x) (n : Nat) :
    Below expandY x ((s.values ++ piece k n) ++ [4]) := by
  have b : Below expandY x ((s.values ++ [3,k+3]) ++ [k+6]) := ⟨x,by simpa [Put,entry] using hx,.refl⟩
  have c := b.pair ordinary ordinary_two (by omega : 0 < k+3+1) (by omega : k+3+1 ≤ k+5) (by omega)
  have d : Below expandY x ((s.values ++ [3]) ++ [k+3] ++ [k+5] ++ [k+3+1]) := by simpa using c
  have e : Below expandY x ((s.values ++ head k) ++ [k+5]) := by
    simpa [head] using again ordinary_agrees d (by simp) 1
  have eight := e.lower ordinary ordinary_two (by decide : 0 < 8) (by omega)
  have many : Below expandY x ((s.values ++ head k) ++ List.replicate (n+1) 7) := by
    rcases hk.eq_or_lt with rfl|lt
    · have h : Below expandY x ((s.values ++ [3,7,9]) ++ [7] ++ [] ++ [7+1]) := by
        simpa [head] using eight
      have q := again ordinary_agrees h (by simp) (n+1)
      simpa only [List.append_nil,singles,head,List.append_assoc,List.cons_append,List.nil_append] using q
    · have h : Below expandY x (s.values ++ [3] ++ [k+3,k+5,k+3] ++ [7+1]) := by
        simpa [head] using eight
      have hr := rise ordinary ordinary_two h (by decide) (by simp; omega)
      have h' : Below expandY x ((s.values ++ head k) ++ [7] ++ [] ++ [7+1]) := by
        simpa [head] using hr
      have q := again ordinary_agrees h' (by simp) n
      simpa only [List.append_nil,singles,List.replicate_succ,List.append_assoc,List.cons_append,List.nil_append] using q
  rw [List.replicate_succ',← List.append_assoc] at many
  simpa [piece] using many.lower ordinary ordinary_two (by decide : 0 < 4) (by decide)

theorem support (hk : 4 ≤ k) (hx : Put s (entry k) x) (n m : Nat) :
    Below expandY x (s.values ++ forest k n m) := by
  cases m with
  | zero =>
    exact ⟨s,by simp [forest],ordinary.path_prefix ⟨_,Eq.symm hx⟩⟩
  | succ m =>
    let v := [k+3,k+5,k+3] ++ List.replicate n 7
    have d : Below expandY x (s.values ++ [3] ++ v ++ [3+1]) := by
      simpa [piece,head,v] using leaves hk hx n
    have h := again ordinary_agrees d (by simp [v,List.mem_replicate]; omega) m
    simpa [forest,piece,head,v,List.range_succ_eq_map,List.flatMap_map] using h

end ZeroY.IBMS.More
