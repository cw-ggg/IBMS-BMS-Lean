import R5IBPricePath
import R5IBTreeChoice

/-! 不用 ε 数公式。由标签内展开交换直接比较拼接和平移两侧的秩。 -/
namespace ZeroY.IBMS.Price
open Tree RankBridge Relation
set_option autoImplicit false

variable {p s x y q t u v : Expr} {a i : Nat}

theorem concat (p q : Expr) : ∃ x, Put p q.values x := by
  by_cases h : p.values = []
  · exact ⟨q,by simp [Put,h]⟩
  refine ⟨⟨p.values ++ q.values,?_,?_⟩,rfl⟩
  · intro k hk
    exact (List.mem_append.mp hk).elim (p.legal.1 k) (q.legal.1 k)
  · exact .inr ((List.head?_append_of_ne_nil _ h).trans (p.legal.2.resolve_left h))

theorem put_any (hp : Dock p a i) (q : Expr) : ∃ x, Put p (shift a q) x := by
  rcases hp with h|⟨rfl,_⟩
  · exact put_exists ⟨i,h⟩ q
  rw [shift_zero]; exact concat _ _

theorem no_site_end (h : expansionSite q.values = none) (hn : 0 < q.values.length) :
    q.values = (expandY q 0).values ++ [1] := by
  have e : q.values[q.values.length-1]?.getD 0 = 1 :=
    (Gap.none_iff q.legal (by omega)).mp ((site_none q).mp h)
  rw [expandY_zero]
  change _ = q.values.take _ ++ _
  simpa only [Nat.sub_add_cancel hn,List.take_length,e] using
    StrictPath.take_step q.values (q.values.length-1) (by omega)

theorem tail_take (hx : Put p (shift a q) x) (hn : 0 < q.values.length) :
    Put p (shift a (expandY q 0)) (expandY x 0) := by
  rw [expandY_zero,expandY_zero]
  change x.values.take (x.values.length-1) = p.values ++ (q.values.take (q.values.length-1)).map (· + a)
  rw [put_last hx hn,show x.values = _ from hx,List.take_add,List.take_left,List.drop_left,
    shift,List.map_take]

theorem put_inj (hx : Put p (shift a q) x) (hy : Put p (shift a t) x) : q = t := by
  apply Expr.ext
  apply List.map_injective_iff.mpr (show Function.Injective (fun n : Nat => n+a) from fun _ _ => Nat.add_right_cancel)
  exact List.append_cancel_left ((Eq.symm hx).trans hy)

theorem dock_path (hp : Dock p a i) (hx : Put p (shift a q) x) (hy : Put p (shift a t) y)
    (h : Path expandY t q) : Path expandY y x := by
  induction h generalizing x with
  | refl => rw [show y = x from Expr.ext ((Eq.trans hy) (Eq.symm hx))]
  | @tail v w _ st ih =>
    have hn := R5IBOrder.step_pos st
    obtain ⟨⟨m,rfl⟩,_⟩ := st
    cases e : expansionSite w.values with
    | some pair =>
      obtain ⟨h,j⟩ := pair
      exact (ih (put_expand hp hx e m)).trans (path_expand _ _ _)
    | none =>
      have eq : expandY w m = expandY w 0 := by rw [expandY_eq_take_of_no_site w m e,expandY_zero]
      rw [eq] at ih
      exact (ih (tail_take hx hn)).trans (path_expand _ _ _)

theorem dock_lt (hp : Dock p a i) (hx : Put p (shift a q) x) (hy : Put p (shift a t) y)
    (h : Path expandY t q) (lt : Normalization.rank t < Normalization.rank q) :
    Normalization.rank y < Normalization.rank x := by
  apply ordinary.rank_lt_path
  apply (path_cases (dock_path hp hx hy h)).resolve_left
  intro eq
  subst y
  exact (ne_of_lt lt) (congrArg Normalization.rank (put_inj hy hx))

theorem proper_I (hn : 0 < q.values.length) (m : Nat) : IStep (I q m) q := by
  refine ⟨⟨m,rfl⟩,fun he => exprLt_irrefl q ?_⟩
  simpa only [he] using I_lt q m hn

theorem dock_smaller (hp : Dock p a i) (hx : Put p (shift a t) x) (lt : rank q < Normalization.rank t) :
    ∃ v y, Put p (shift a v) y ∧ rank q = Normalization.rank v ∧ Normalization.rank y < Normalization.rank x := by
  obtain ⟨v,hv,ev⟩ := at_rank lt.le
  obtain ⟨y,hy⟩ := put_any hp v
  exact ⟨v,y,hy,ev.symm,dock_lt hp hx hy hv (ev.trans_lt lt)⟩

theorem base_case (h : rank p ≤ Normalization.rank s) (hx : Put p (shift a q) x)
    (hy : Put s (shift a t) y) (e : q.values = []) : rank x ≤ Normalization.rank y := by
  have eq : x = p := Expr.ext (by simp [show x.values = _ from hx,shift,e])
  rw [eq]
  exact h.trans (ordinary.rank_le_of_prefix ⟨_,Eq.symm hy⟩)

theorem join_mono (h : rank p ≤ Normalization.rank s)
    (hx : Put p q.values x) (hy : Put s t.values y) (le : rank q ≤ Normalization.rank t) :
    rank x ≤ Normalization.rank y := by
  rw [← shift_zero q] at hx
  rw [← shift_zero t] at hy
  have hs : Dock s 0 s.values.length := .inr ⟨rfl,rfl⟩
  induction q using step_wellFounded.induction generalizing x y t with
  | h q ih =>
    by_cases e : q.values = []
    · exact base_case h hx hy e
    have hn := List.length_pos_iff.mpr e
    apply by_children
    intro m
    have st := proper_I hn m
    obtain ⟨v,z,hz,eq,lt⟩ := dock_smaller hs hy ((rank_lt_step st).trans_le le)
    apply lt_of_le_of_lt _ lt
    apply ih _ st _ hz eq.le
    rw [shift_zero] at hx ⊢
    exact join_I hx e m

def copies (p : Expr) (m : Nat) := p.values ++ (List.range m).flatMap (fun _ => p.values)

theorem copies_mono (h : rank p ≤ Normalization.rank s) (m : Nat)
    (hx : x.values = copies p m) (hy : y.values = copies s m) : rank x ≤ Normalization.rank y := by
  induction m generalizing x y with
  | zero =>
    rw [show x = p from Expr.ext (by simpa [copies] using hx),
      show y = s from Expr.ext (by simpa [copies] using hy)]
    exact h
  | succ m ih =>
    have e (u : Expr) : copies u (m+1) = copies u m ++ u.values := by
      simp [copies,List.range_succ]
    rw [e] at hx hy
    let u := x.take (copies p m).length
    let v := y.take (copies s m).length
    have hu : u.values = copies p m := by simp [u,Expr.take,hx]
    have hv : v.values = copies s m := by simp [v,Expr.take,hy]
    exact join_mono (ih hu hv) (by rw [Put,hu,hx]) (by rw [Put,hv,hy]) h

theorem find_one (lt : rank q < Normalization.rank t) :
    ∃ v, Path expandY v t ∧ v.values = (expandY v 0).values ++ [1] ∧ rank q = Normalization.rank (expandY v 0) := by
  obtain ⟨v,path,e⟩ := at_rank (Order.succ_le_iff.mpr lt)
  have lo : rank q < Normalization.rank v := by rw [e]; exact Order.lt_succ _
  have hv : 0 < v.values.length := by
    by_contra! hl
    have emp : v = Expr.empty := Expr.ext (List.length_eq_zero_iff.mp (by omega))
    rw [emp,show Normalization.rank Expr.empty = 0 from ordinary.rank_empty] at lo
    exact not_lt.mpr zero_le lo
  have high := lo
  rw [Normalization.rank_eq,Ordinal.lt_iSup_iff] at high
  obtain ⟨⟨w,⟨m,rfl⟩,_⟩,h⟩ := high
  have ge : rank q ≤ Normalization.rank (expandY v m) := Order.lt_succ_iff.mp h
  have le (n : Nat) : Normalization.rank (expandY v n) ≤ rank q := by
    exact Order.lt_succ_iff.mp ((Normalization.rank_lt_step (expandY_step hv n)).trans_eq e)
  cases he : expansionSite v.values with
  | none =>
    rw [expandY_eq_take_of_no_site v m he,← expandY_zero] at ge
    exact ⟨v,path,no_site_end he hv,le_antisymm ge (le 0)⟩
  | some pair =>
    obtain ⟨b,c⟩ := pair
    have ne : expandY v m ≠ expandY v (m+1) := by
      intro eq
      have len := congrArg (fun v : Expr => v.values.length) eq
      rw [← frozen_empty,← frozen_empty v (m+1),frozen_at_site he,frozen_at_site he,
        frozenRow_length he,frozenRow_length he,Nat.succ_mul] at len
      have := expansionSite_root_lt he
      omega
    have inc := ordinary.rank_lt_path ((path_cases (ordinary.path_prefix (ordinary_prefix v (Nat.le_succ m)))).resolve_left ne)
    exact False.elim (not_lt.mpr ((le (m+1)).trans ge) inc)

end ZeroY.IBMS.Price
