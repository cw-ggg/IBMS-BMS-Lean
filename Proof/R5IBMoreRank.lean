import R5IBMoreSource
import R5IBPriceRoot

/-! 任意多个裸 4 的秩比较。右侧用同一个长度足够的叶列补齐每份。 -/
namespace ZeroY.IBMS.More
open Tree Price Lift RankBridge
set_option autoImplicit false

variable {p s x y T U : Expr} {k n m : Nat}

theorem canopy (hk : 4 ≤ k) (ht : Put p (head k) T) (hu : Put s (head k) U) :
    ∃ e f, Put p [3] e ∧ Put s [3] f ∧ Grove Match 3 7 e f T U := by
  obtain ⟨a,ha,la⟩ := split_last (k:=k+3) (l:=[3,k+3,k+5]) ht
  obtain ⟨b,hb,rb⟩ := split_last (k:=k+3) (l:=[3,k+3,k+5]) hu
  obtain ⟨c,hc,lc⟩ := split_last (k:=k+5) (l:=[3,k+3]) ha
  obtain ⟨d,hd,rd⟩ := split_last (k:=k+5) (l:=[3,k+3]) hb
  obtain ⟨e,he,le⟩ := split_last (k:=k+3) (l:=[3]) hc
  obtain ⟨f,hf,rf⟩ := split_last (k:=k+3) (l:=[3]) hd
  have kids : Grove Match (k+3) 0 c d a b :=
    leaf empty_pair (by omega) (Nat.zero_le _) (by omega) .nil lc rd
  have prev : Grove Match 3 (k+3) e f a b :=
    .snoc (by omega) le_rfl (by omega) .nil le rf kids empty_pair (by simp [Put,shift,Expr.empty])
      (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)
  exact ⟨e,f,he,hf,leaf empty_pair (by omega) (by omega) (by omega) prev la rb⟩

theorem piece_more (k n : Nat) : piece k (n+1) = piece k n ++ [7] := by
  rw [piece,piece,List.replicate_succ',List.append_assoc]

theorem canopy_many (hk : 4 ≤ k) (ht : Put p (piece k n) T) (hu : Put s (piece k n) U) :
    ∃ e f, Put p [3] e ∧ Put s [3] f ∧ Grove Match 3 7 e f T U := by
  induction n generalizing T U with
  | zero => exact canopy hk ht hu
  | succ n ih =>
    rw [piece_more] at ht hu
    obtain ⟨u,eu,lu⟩ := split_put ht
    obtain ⟨v,ev,rv⟩ := split_put hu
    obtain ⟨e,f,he,hf,g⟩ := ih eu ev
    exact ⟨e,f,he,hf,leaf empty_pair (by decide) le_rfl (by omega) g lu rv⟩

theorem sync (hk : 4 ≤ k) (hp : Base p) (hs : Base s)
    (hx : Put p (piece k (n+1)) x) (hy : Put s (piece k (n+1)) y) (m : Nat) :
    Pair Match p s (expandY x m) (expandY y m) := by
  rw [piece_more] at hx hy
  obtain ⟨t,ht,lt⟩ := split_put hx
  obtain ⟨u,hu,ru⟩ := split_put hy
  obtain ⟨e,f,he,hf,g⟩ := canopy_many hk ht hu
  have fr : Front Match 7 1 p s t u :=
    .branch le_rfl (fun _ => rfl) .nil he hf (.tip (by decide) (by omega) g)
  have hw : Wide 7 t := ⟨3,back_eq (u:=p.values) (v:=[k+3,k+5,k+3] ++ List.replicate n 7)
    (by simp [show t.values = _ from ht,piece,head]) (by decide) (by simp [List.mem_replicate]; omega),by decide⟩
  cases m with
  | zero => rw [zero_put lt,zero_put ru]; exact (fr.cases_leaf empty_pair hp hs lt ru).1
  | succ m => exact wide_pair hp hs fr lt ru hw empty_pair m

theorem one_more (hk : 4 ≤ k) (ht : T.values = Gap.A k 2 ++ List.replicate m 4)
    (hs : Base s) (cmp : rank T ≤ Normalization.rank s)
    (hx : Put T [4] x) (gx : IGenerated x) (hy : Put s (piece k n) y) (le : m+1 ≤ n) :
    rank x ≤ Normalization.rank y := by
  obtain ⟨d,hd,formula⟩ := origin hk ht hx
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  have eq : piece k (m+1+i) = piece k (m+1) ++ List.replicate i 7 := by
    rw [piece,piece,List.replicate_add,List.append_assoc]
  rw [eq] at hy
  obtain ⟨v,hv,tail⟩ := split_put hy
  have hT : Base T := ⟨(base_four hk ht).1, fun j a l => (by decide : 3 ≤ 4).trans ((base_four hk ht).2 j a l)⟩
  have hvp := (put_base hs hv (floor _)).1
  refine le_trans ?_ (path_le (ordinary.path_prefix (show v.values <+: y.values from ⟨_,Eq.symm tail⟩)))
  apply by_positive
  intro j
  have pair := sync hk hT hs hd hv j
  rw [← formula] at pair
  exact lt_of_le_of_lt (Price.replace hT hs cmp (local_steps hT hs) (wide_copy hT hs) pair (.expand gx _))
    (Normalization.rank_lt_step (expandY_step hvp j))

theorem padded (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) (hs : Base s)
    (cmp : rank p ≤ Normalization.rank s) (hx : Put p (List.replicate m 4) x) (gx : IGenerated x)
    (hy : Put s (forest k n m) y) (le : m ≤ n) : rank x ≤ Normalization.rank y := by
  induction m generalizing x y with
  | zero =>
    rwa [show x = p from Expr.ext (by simpa [Put] using hx),show y = s from Expr.ext (by simpa [Put,forest] using hy)]
  | succ m ih =>
    rw [List.replicate_succ'] at hx
    rw [forest_more] at hy
    obtain ⟨t,ht,lt⟩ := split_put hx
    obtain ⟨u,hu,ru⟩ := split_put hy
    have gt : IGenerated t := by rw [← zero_put lt,← I_zero]; exact .expand gx _
    have h := ih ht gt hu (by omega)
    exact one_more hk (by rw [show t.values = _ from ht,hp]) (put_base hs hu (forest_floor n m)) h lt gx ru le

/-- 同一普通真后裔对任意有限长度都适用，包括长度 0。 -/
theorem uniform (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ y, Normalization.rank y < Normalization.rank p ∧
      ∀ (m : Nat) (x : Expr), Put p (List.replicate m 4) x → IGenerated x → rank x ≤ Normalization.rank y := by
  obtain ⟨s,y,hs,cmp,hy,path⟩ := witness hk hp
  refine ⟨y,ordinary.rank_lt_path path,?_⟩
  intro m x hx gx
  obtain ⟨v,hv,pv⟩ := support hk hy m m
  exact (padded hk hp hs cmp hx gx hv le_rfl).trans (path_le pv)

end ZeroY.IBMS.More
