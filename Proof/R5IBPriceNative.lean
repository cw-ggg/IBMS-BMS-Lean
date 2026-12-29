import R5IBPriceThree
import R5IBGapMatrix

/-! 无额外前提的共同标准闭区间，原生标准矩阵域的严格初段序型。 -/
namespace ZeroY.IBMS.Price
open Tree YesMetaZFC.BMS
set_option autoImplicit false

variable {k d n : Nat} {L H : ValidArray}

def StrictInterval (L H : ValidArray) : Prop :=
  iDomain L ∧ Generated L ∧ iDomain H ∧ Generated H ∧ MatrixLt L.raw H.raw ∧ iRank H < bRank L ∧
    ∀ z : ValidArray, iDomain z → Generated z → ¬ MatrixLt z.raw L.raw → ¬ MatrixLt H.raw z.raw →
      iRank z < bRank z

theorem native_interval {p x : Expr} (gi : IGenerated p) (gy : YGenerated p)
    (hi : IGenerated x) (hy : YGenerated x) (lt : ExprLt p x) (cmp : rank x < Normalization.rank p) :
    StrictInterval (encode p) (encode x) := by
  refine ⟨⟨_,gi,rfl⟩,generated_encode gy,⟨_,hi,rfl⟩,generated_encode hy,(encode_lt_iff _ _).mpr lt,
    by rw [iRank_eq hi,bRank_eq gy]; exact cmp,fun _ => sandwich_matrix gy hi cmp⟩

theorem snoc_lt {p x : Expr} {b : Nat} (hx : Put p [b] x) : ExprLt p x := by
  apply (exprLt_iff_values_lt _ _).mpr
  rw [show x.values = _ from hx]
  generalize p.values = l
  induction l with
  | nil => exact List.Lex.nil
  | cons _ _ ih => exact List.Lex.cons ih

theorem native_three (hd : 2 ≤ d) (hk : d+2 ≤ k) (hl : L.raw = Gap.raw k d)
    (hr : H.raw = encodeRaw [1,k,k+d,k,3]) : StrictInterval L H := by
  let p : Expr := ⟨Gap.A k d,Gap.legalA hd hk⟩
  have hp : p.values = Gap.A k d := rfl
  obtain ⟨x,hx,gi,gy,cmp,_⟩ := three_interval hd hk hp
  have hL : L = encode p := ValidArray.ext (hl.trans (Gap.matrix hd hk hp).symm)
  have hH : H = encode x := ValidArray.ext (by rw [hr,encode_raw_eq_encodeRaw,show x.values = _ from hx,hp]; rfl)
  rw [hL,hH]
  obtain ⟨pi,py⟩ := StrictPath.common hd hk hp
  exact native_interval pi py gi gy (snoc_lt hx) cmp

theorem native_n (hn : 3 ≤ n)
    (hl : L.raw = [List.replicate n 0,List.replicate n 1,
      2 :: 1 :: List.replicate (n-2) 0,List.replicate n 1])
    (hr : H.raw = encodeRaw [1,n+1,n+3,n+1,3]) : StrictInterval L H :=
  native_three (d:=2) (k:=n+1) le_rfl (by omega) hl hr

end ZeroY.IBMS.Price
