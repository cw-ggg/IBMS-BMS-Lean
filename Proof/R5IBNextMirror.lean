import R5IBNextStack

/-! 闭合的前 n 对原样收入可见森林，后续 4 的标签仍用既有配对。 -/
namespace ZeroY.IBMS.Next
open Tree Price RankBridge More Lift
set_option autoImplicit false
variable {s x y p X Y T U : Expr} {k n : Nat} {l r : Sequence} {o : Option Expr}

theorem canopy_pairs (hk : 5 ≤ k) (ex : Put T (bill k n) X) (ey : Put U (bill k n) Y) :
    ∃ e f, Put T [3] e ∧ Put U [3] f ∧ Grove Match 3 7 e f X Y := by
  induction n generalizing X Y with
  | zero =>
    simp only [bill,show repeatSeq [7,9] 0 = [] from rfl,List.append_nil] at ex ey
    exact canopy (by omega) ex ey
  | succ n ih =>
    have h : bill k (n+1) = bill k n ++ [7] ++ [9] := by rw [bill,bill,repeat_step];simp
    rw [h] at ex ey
    obtain ⟨w,xw,wx⟩ := split_put ex
    obtain ⟨z,yz,zy⟩ := split_put ey
    obtain ⟨a,xa,aw⟩ := split_put xw
    obtain ⟨b,yb,bz⟩ := split_put yz
    obtain ⟨e,f,he,hf,g⟩ := ih xa yb
    have kid : Grove Match 7 0 w z X Y := leaf empty_pair le_rfl (Nat.zero_le _) (by omega) .nil wx zy
    exact ⟨e,f,he,hf,.snoc (by decide) le_rfl (by omega) g aw bz kid empty_pair
      (by simp [Put,shift,Expr.empty]) (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)⟩

theorem ready_grove (hk : 5 ≤ k) (b : Blocks k p s x y l r o)
    (base : y.values <+: U.values) (ex : Put T (bill k n ++ l) X) (ey : Put U (bill k n ++ r) Y) :
    ∃ e f, Put T [3] e ∧ Put U [3] f ∧ Grove Match 3 7 e f X Y := by
  induction b generalizing X Y with
  | nil =>
    rw [List.append_nil] at ex ey
    exact canopy_pairs hk ex ey
  | @snoc x y x' y' l r o q t b _ right tags reach _ ih =>
    have earlier := (Put_pre right).trans base
    rw [← List.append_assoc] at ex ey
    obtain ⟨a,ea,ta⟩ := split_put ex
    obtain ⟨c,ec,tc⟩ := split_put ey
    obtain ⟨e,f,he,hf,g⟩ := ih earlier ea ec
    obtain ⟨u,eu,fu⟩ := split_put ta
    obtain ⟨v,ev,fv⟩ := split_put tc
    refine ⟨e,f,he,hf,.snoc (by decide) le_rfl (by omega) g eu ev .nil tags fu fv ?_⟩
    exact reach.trans (ordinary.path_prefix (base.trans (Put_pre ey)))

theorem ready_mirror (hk : 5 ≤ k) (b : Blocks k p s x y l r o) (bx : Base x) (by' : Base y)
    (ex : Put x (bill k n ++ l ++ [7]) X) (ey : Put y (bill k n ++ r ++ [7]) Y) (m : Nat) :
    Pair Match x y (expandY X m) (expandY Y m) := by
  obtain ⟨a,ea,ta⟩ := split_put ex
  obtain ⟨c,ec,tc⟩ := split_put ey
  obtain ⟨e,f,he,hf,g⟩ := ready_grove hk b (List.prefix_refl _) ea ec
  have fr : Front Match 7 1 x y a c :=
    .branch le_rfl (fun _ => rfl) .nil he hf (.tip (by decide) (by omega) g)
  have hw : Wide 7 a := by
    refine ⟨3,back_eq (u:=x.values) (v:=[k+3,k+5,k+3] ++ repeatSeq [7,9] n ++ l)
      (by simp [show a.values = _ from ea,bill,head]) (by decide) ?_,by decide⟩
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact bill_floor hk n _ h
    exact b.sevens _ h
  cases m with
  | zero => rw [zero_put ta,zero_put tc]; exact (fr.cases_leaf empty_pair bx by' ta tc).1
  | succ m => exact wide_pair bx by' fr ta tc hw empty_pair m

theorem ready_bare (hk : 5 ≤ k) (hp : Roots k n p) (hs : Base s)
    (b : Blocks k p s x y l r o) (cmp : rank x ≤ Normalization.rank y)
    (e : Put x [4] X) (gx : IGenerated X) (f : Put y (bill k n ++ r ++ [7]) Y) :
    rank X ≤ Normalization.rank Y := by
  obtain ⟨D,hD,eq⟩ := prepared_source hk hp hs b e
  obtain ⟨a,h⟩ := b.bases (hp.high hk) hs
  have g : Base x := ⟨a.1,fun i hi hl => (by decide : 3 ≤ 4).trans (a.2 i hi hl)⟩
  have pos := h.1.trans_le (Put_pre f).length_le
  apply by_positive
  intro m
  have pair := ready_mirror hk b g h hD f m
  rw [← eq] at pair
  exact lt_of_le_of_lt (Price.replace g h cmp (local_steps g h) (wide_copy g h) pair (.expand gx _))
    (Normalization.rank_lt_step (expandY_step pos m))

end ZeroY.IBMS.Next
