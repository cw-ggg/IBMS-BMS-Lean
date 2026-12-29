import R5IBTreeRebuild
import R5IBPriceFit
import R5IBPriceNative

/-! 实际选择子项的四串重组与附 4 的共同标准闭区间。 -/
namespace ZeroY.IBMS.Price
open Tree Lift RankBridge
set_option autoImplicit false

variable {p s T U X Y u v D A : Expr} {a b l k h c : Nat} {R : Expr → Expr → Prop}

theorem Fit.ready (f : Fit D A h c) : Ready D A :=
  ⟨f.len, f.base, fun hi => f.one hi, fun lab _ hj => f.tag_value lab hj⟩

theorem ready_child (hp : Base p) (hs : Base s) (front : Front R l 1 p s T U)
    (L : Put T [l] X) (H : Put U [l] Y) (wide : Wide l T) (m : Nat) :
    Ready (I X (m+1)) (expandY X (m+1)) := by
  obtain ⟨_,c,_,site,_,pos,_,_,tie⟩ := front_site hp hs front L H wide
  have vis : Visible X 0 c := by
    have weaken {i} (e : Visible X p.values.length i) : Visible X 0 i := by
      induction e with
      | base hx => exact .base hx
      | child _ _ par gap root ih => exact .child ih (Nat.zero_le _) par gap root
    exact weaken tie.visible
  exact (fit_child site (selected_accepted X (m+1)) pos vis).ready

private theorem write_same (L : Put T [b] u) (H : Put U [b] v) :
    Write (.base T U) b b (.base u v) := ⟨L,H,L,H⟩

private theorem parallel_same (g : Grove R a b p s X Y) :
    Parallel R a a b b (.base p s) (.base X Y) := by
  induction g with
  | nil => exact .nil
  | snoc gap bd root _ L H _ rel el er reach prev kids =>
    exact .snoc gap gap bd bd root root prev (write_same L H) kids rel ⟨el,er,el,er,reach,reach⟩

private theorem close_node {z : Panel} (gap : a+2 ≤ b) (root : a = 1 → b = 3)
    (prev : Grove R a b p s T U) (L : Put T [b] u) (H : Put U [b] v)
    (kids : Parallel R b b 0 0 (.base u v) z) (empty : R Expr.empty Expr.empty) :
    Parallel R a a 0 0 (.base p s) z := by
  have endTag (x : Expr) : Put x (shift b Expr.empty) x := by simp [Put,shift,Expr.empty]
  refine .snoc gap gap (Nat.zero_le _) (Nat.zero_le _) root root (parallel_same prev)
    (write_same L H) kids empty ⟨endTag _,endTag _,endTag _,endTag _,?_,?_⟩ <;>
    exact ordinary.path_prefix List.nil_prefix

/-- 保留旧兄弟森林，将原末叶值降低一，再沿祖先链用空标签封口。 -/
theorem parallel_front {z : Panel} (front : Front R l a p s T U) (base : Start p.values a)
    (wide : Wide l T) (empty : R Expr.empty Expr.empty) (L : Put T [l-1] u) (H : Put U [l-1] v)
    (kids : Parallel R (l-1) (l-1) 0 0 (.base u v) z) : Parallel R a a 0 0 (.base p s) z := by
  induction front with
  | @tip a p s T U gap root prev =>
    obtain ⟨_,_,hl,_,bl,_⟩ := paired_parts prev
    have back : Back T.values l = some a := hl.symm ▸ back_more (base _ gap root) (fun _ e => (bl _ e).1)
    obtain ⟨b,hb,lt⟩ := wide
    have eq := Option.some.inj (back.symm.trans hb)
    exact close_node (by omega) (by intro e; have := root e; omega)
      (lower prev (Nat.sub_le l 1)) L H kids empty
  | branch gap root prev left right _ ih =>
    exact close_node gap root prev left right (ih (Eq.symm left ▸ start_node) wide L H) empty

theorem rebuild (hp : Base p) (hs : Base s) : Rebuild p s := by
  intro Q l T U X Y empty front L H wide m
  obtain ⟨u,v,E,lu,rv,kids⟩ := rebuild_body hp hs front L H wide empty m
    (ready_child hp hs front L H wide m)
  exact ⟨E,parallel_front (mark_old front) (start_base hp) wide
    ⟨empty,ordinary.path_prefix List.nil_prefix⟩ lu rv kids⟩

theorem wide_copy (hp : Base p) (hs : Base s) : WideCopy p s :=
  (rebuild_copies hp hs (rebuild hp hs)).2

theorem four_closed (hk : 4 ≤ k) (hp : p.values = Gap.A k 2) :
    ∃ x, Put p [4] x ∧ IGenerated x ∧ YGenerated x ∧ rank x < Normalization.rank p ∧
      ∀ z, IGenerated z → YGenerated z → ¬ ExprLt z p → ¬ ExprLt x z → iRank (encode z) < bRank (encode z) := by
  have bp : Base p := by
    change High p.values 3
    rw [hp]; exact high_cons (l:=[k,k+2,k]) (by simp; omega) rfl
  exact rebuilt_interval hk hp (fun _ hs => rebuild bp hs)

open YesMetaZFC.BMS
variable {L H : ValidArray} {n : Nat}

theorem native_four_k (hk : 4 ≤ k) (hl : L.raw = Gap.raw k 2)
    (hr : H.raw = encodeRaw [1,k,k+2,k,4]) : StrictInterval L H := by
  let p : Expr := ⟨Gap.A k 2,Gap.legalA le_rfl hk⟩
  have hp : p.values = Gap.A k 2 := rfl
  obtain ⟨x,hx,gi,gy,cmp,_⟩ := four_closed hk hp
  have hL : L = encode p := ValidArray.ext (hl.trans (Gap.matrix le_rfl hk hp).symm)
  have hH : H = encode x := ValidArray.ext (by rw [hr,encode_raw_eq_encodeRaw,show x.values = _ from hx,hp]; rfl)
  rw [hL,hH]
  obtain ⟨pi,py⟩ := StrictPath.common le_rfl hk hp
  exact native_interval pi py gi gy (snoc_lt hx) cmp

theorem native_four (hn : 3 ≤ n)
    (hl : L.raw = [List.replicate n 0,List.replicate n 1,
      2 :: 1 :: List.replicate (n-2) 0,List.replicate n 1])
    (hr : H.raw = encodeRaw [1,n+1,n+3,n+1,4]) : StrictInterval L H :=
  native_four_k (k:=n+1) (by omega) hl hr

end ZeroY.IBMS.Price
