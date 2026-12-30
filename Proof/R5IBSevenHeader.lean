import R5IBSevenInterval

/-! 可替换的高前缀。只需知道其首块、内列下界及对新根 4 的遮挡。 -/
namespace ZeroY.IBMS.Seven.Generic
open Tree Gap Lift Forest Price RankBridge More Relation LocalFreeze
set_option autoImplicit false
variable {p s H A B E X Y T U : Expr} {k d : Nat} {l r h : Sequence}

structure Header (p : Expr) (h : Sequence) : Prop where
  high : Price.High p.values 4
  floor : ∀ i ∈ h, 7 ≤ i
  init : ∀ {X : Expr}, p.values ++ [4] <+: X.values → block X p.values.length 0 1 0 = [3] ++ h

def moved (h l : Sequence) := [3] ++ h ++ add 3 l

theorem above (b : Header p h) (c : Chunks l) (e : Put p l B) : Price.High B.values 4 := by
  refine ⟨b.high.1.trans_le (Put_pre e).length_le,?_⟩
  intro j hj hl
  rw [show B.values = _ from e]
  rcases lt_or_ge j p.values.length with lt|ge
  · rw [List.getElem?_append_left lt];exact b.high.2 j hj lt
  rw [show B.values = _ from e,List.length_append] at hl
  rw [List.getElem?_append_right ge,List.getElem?_eq_getElem (by omega),Option.getD_some]
  exact c.high _ (List.getElem_mem _)

theorem blocks (b : Header p h) (c : Chunks l) (e : Put p l B) (pre : B.values <+: X.values)
    (pref : p.values ++ [4] <+: X.values) : block X B.values.length 0 1 0 = moved h l := by
  induction c generalizing B with
  | nil =>
    rw [show B.values = _ from e,List.append_nil,b.init pref];simp [moved,add]
  | snoc c low ih =>
    obtain ⟨a,pa,ab⟩ := split_put e
    obtain ⟨t,pt,ta⟩ := split_put pa
    rw [chunk_step (above b c pt) ta ab low pre,ih pt ((Put_pre ta).trans ((Put_pre ab).trans pre))]
    simp [moved,add,List.append_assoc]
theorem formula (b : Header p h)
    (c : Chunks l) (f : Put p l B) (e : Put B [4] X) :
    ∃ d, Put B (moved h l ++ [7]) d ∧ ∀ m, I X (m+1) = expandY d m := by
  have ex := show X.values = _ from e
  have len : X.values.length = B.values.length+1 := by simp [ex]
  have a := four_at (above b c f) e (List.prefix_refl _)
  have rr (i : Nat) (hi : i ≤ 2) := StrictPath.root_column (a:=X)
    (by omega : B.values.length < X.values.length) a.1 a.2 (show i+2 ≤ 4 by omega)
  have site : Site X B.values.length 0 1 := ⟨by omega,(rr 1 (by decide)).2,(rr 2 le_rfl).2,
    StrictPath.V_zero X _ (by omega),(rr 1 (by decide)).1⟩
  have pref : p.values ++ [4] <+: X.values := by
    have g : [4] <+: l ++ [4] := by
      clear f
      induction c with
      | nil => exact List.prefix_refl _
      | @snoc l r _ _ ih => exact ih.trans ⟨add 4 r ++ [4],by simp [List.append_assoc]⟩
    rw [ex,show B.values = _ from f,List.append_assoc]
    obtain ⟨w,q⟩ := g
    exact ⟨w,by rw [← q,List.append_assoc]⟩
  refine ⟨D site 0,?_,LocalFreeze.identity site a.1⟩
  rw [Put,D]; dsimp only
  rw [blocks b c f (Put_pre e) pref,w_zero (by omega : 0 < X.values.length),ex,List.take_left]
  simp [List.append_assoc]

end ZeroY.IBMS.Seven.Generic
