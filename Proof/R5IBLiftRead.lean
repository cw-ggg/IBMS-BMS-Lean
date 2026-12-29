import R5IBLiftEmbedding
import R5IBPriceRank
import R5IBTreeBase

/-! 固定普通起点后，按左串从前向后还原右串。 -/
namespace ZeroY.IBMS.Lift
open RankBridge Tree
set_option autoImplicit false

abbrev PriceFn := Expr → Ordinal.{0}
def Priced (e : PriceFn) (q t : Expr) : Prop := e q = Normalization.rank t

def Back (p : Sequence) (b : Nat) : Option Nat := p.reverse.find? (fun c => decide (c < b))

def Stops (a : Nat) (u : Sequence) : Prop := ∀ b w, u = b :: w → b ≤ a

theorem back_eq {p u v : Sequence} {a b : Nat} (eq : p = u ++ [a] ++ v)
    (lt : a < b) (hi : ∀ c ∈ v, b ≤ c) : Back p b = some a := by
  have none : v.reverse.find? (fun c => decide (c < b)) = Option.none := by
    apply List.find?_eq_none.mpr
    intro c hc
    simp only [decide_eq_true_eq,not_lt]
    exact hi c (List.mem_reverse.mp hc)
  rw [Back,eq,List.reverse_append,List.find?_append,none,List.reverse_append]
  simp [lt]

theorem shift_gt {a c : Nat} {q : Expr} (h : c ∈ shift a q) : a < c := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  have := q.legal.1 d hd
  omega

private theorem token_unique {a : Nat} {q r : Expr} {u v : Sequence}
    (eq : shift a q ++ u = shift a r ++ v) (su : Stops a u) (sv : Stops a v) :
    q = r ∧ u = v := by
  let f := fun c => decide (a < c)
  have stop {w : Sequence} (h : Stops a w) : w.takeWhile f = [] := by
    cases w with
    | nil => rfl
    | cons c w => exact List.takeWhile_cons_of_neg (by simp [f,h c w rfl])
  have hi (x : Expr) : ∀ c ∈ shift a x, f c = true :=
    fun _ hc => decide_eq_true (shift_gt hc)
  have e := congrArg (List.takeWhile f) eq
  rw [List.takeWhile_append_of_pos (hi _),List.takeWhile_append_of_pos (hi _),stop su,stop sv,
    List.append_nil,List.append_nil] at e
  have er : q = r := Expr.ext (List.map_injective_iff.mpr
    (show Function.Injective (fun c : Nat => c + a) from fun _ _ => Nat.add_right_cancel) e)
  exact ⟨er,List.append_right_inj _ |>.mp (e ▸ eq)⟩

/-- `partialRead` 为真时，可在任意记号边界停下。普通起点 `Y` 固定右标签的来源。 -/
inductive Scan (e : PriceFn) (Y : Expr) (partialRead : Bool) : Sequence → Sequence → Sequence → Prop
  | stop {p u} (h : partialRead = true ↔ u ≠ []) : Scan e Y partialRead p u []
  | vis {p u v b} (h : Back p b ≠ some (b-1))
    (rest : Scan e Y partialRead (p ++ [b]) u v) : Scan e Y partialRead p (b :: u) (b :: v)
  | tag {p u w v a q t} (h : Back p (a+1) = some a)
    (tok : (a+1) :: u = shift a q ++ w) (fin : Stops a w) (ne : q.values ≠ [])
    (pr : Priced e q t) (down : Down t Y)
    (rest : Scan e Y partialRead (p ++ shift a q) w v) :
    Scan e Y partialRead p ((a+1) :: u) (shift a t ++ v)

variable {e : PriceFn} {Y : Expr} {p u v z : Sequence} {flag : Bool}

theorem Scan.initial (h : Scan e Y flag p u v) (g : Scan e Y false p u z) : v <+: z := by
  induction h generalizing z with
  | stop => exact List.nil_prefix
  | vis h _ ih =>
    cases g with
    | stop bad => simp at bad
    | vis _ rest => exact List.cons_prefix_cons.mpr ⟨rfl,ih rest⟩
    | tag eq => exact (h eq).elim
  | @tag p u w v a q t h tok fin _ pr down _ ih =>
    cases g with
    | stop bad => simp at bad
    | vis neq => exact (neq h).elim
    | tag _ tok' fin' _ pr' down' rest =>
      obtain ⟨rfl,rfl⟩ := token_unique (tok.symm.trans tok') fin fin'
      obtain rfl := Price.unique_rank down down' (Eq.trans (Eq.symm pr) pr')
      obtain ⟨r,rfl⟩ := ih rest
      exact ⟨r,List.append_assoc ..⟩

theorem Scan.deterministic (h : Scan e Y false p u v) (g : Scan e Y false p u z) : v = z :=
  (h.initial g).eq_of_length_le (g.initial h).length_le

variable {a lo : Nat} {P S X A B : Expr} {R : Expr → Expr → Prop}

theorem parts (g : Grove R a lo P S X Y) :
    ∃ l r, X.values = P.values ++ l ∧ Y.values = S.values ++ r ∧
    ∀ c ∈ l, lo ≤ c ∧ a+2 ≤ c := by
  induction g with
  | nil => exact ⟨[],[],by simp,by simp,by simp⟩
  | @snoc a lo b p s x y u v w z q t X Y gap bound _ _ left right _ _ el er _ prev kids =>
    obtain ⟨l,r,hx,hy,hi⟩ := prev
    obtain ⟨l',r',hw,hz,hi'⟩ := kids
    unfold Put at *
    refine ⟨l ++ [b] ++ l' ++ shift b q,r ++ [b] ++ r' ++ shift b t,?_,?_,?_⟩
    · simp only [el,hw,left,hx,List.append_assoc]
    · simp only [er,hz,right,hy,List.append_assoc]
    intro c hc
    simp only [List.mem_append,List.mem_singleton] at hc
    rcases hc with ((h|rfl)|h)|h
    · have := hi c h; omega
    · omega
    · have := hi' c h; omega
    · have := shift_gt h; omega

theorem Priced.empty (h0 : e Expr.empty = 0) (h : Priced e X Y) (hx : X.values = []) :
    Y.values = [] := by
  have ex : X = Expr.empty := Expr.ext hx
  have he : Normalization.rank Expr.empty = Normalization.rank Y := by
    rw [show Normalization.rank Expr.empty = 0 from ordinary.rank_empty,← h0,← ex]
    exact h
  have emp : Down Expr.empty Y := ordinary.path_prefix List.nil_prefix
  exact congrArg Expr.values (Price.unique_rank emp .refl he).symm

def Start (p : Sequence) (a : Nat) : Prop :=
  ∀ b, a+2 ≤ b → (a = 1 → b = 3) → Back p b = some a

theorem start_node {q : Sequence} {a : Nat} : Start (q ++ [a]) a := by
  intro b gap _
  apply back_eq (u := q) (v := []) (by simp) (by omega)
  simp

theorem start_base (hb : Base P) : Start P.values 1 := by
  intro b _ r
  obtain rfl := r rfl
  have h := hb.1
  obtain ⟨c,v,hv⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp h)
  have hc : c = 1 := by
    have := P.legal.2
    simp [hv] at this
    exact this
  subst c
  apply back_eq (u := []) (v := v) hv (by decide)
  intro d hd
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hd
  have := hb.2 (i+1) (by omega) (by simp [hv,hi])
  simpa [hv,List.getElem?_eq_getElem hi,eq] using this

theorem back_more {l : Sequence} {b : Nat} (h : Back p b = some a)
    (hi : ∀ c ∈ l, b ≤ c) : Back (p ++ l) b = some a := by
  have none : l.reverse.find? (fun c => decide (c < b)) = Option.none := by
    apply List.find?_eq_none.mpr
    intro c hc
    simp only [decide_eq_true_eq,not_lt]
    exact hi c (List.mem_reverse.mp hc)
  rw [Back,List.reverse_append,List.find?_append,none]
  exact h

theorem Stops.mono {b : Nat} (h : Stops a u) (hab : a ≤ b) : Stops b u :=
  fun c v eq => (h c v eq).trans hab

theorem shift_first (a : Nat) {q : Expr} (ne : q.values ≠ []) :
    ∃ l, shift a q = (a+1) :: l := by
  obtain ⟨c,v,hv⟩ := List.exists_cons_of_ne_nil ne
  have hc : c = 1 := by
    have := q.legal.2
    simp [hv] at this
    exact this
  exact ⟨v.map (· + a),by simp [shift,hv,hc,Nat.add_comm]⟩

def Fixed (e : PriceFn) (B q t : Expr) : Prop := Priced e q t ∧ Down t B

theorem relabel {R' : Expr → Expr → Prop} (g : Grove R a lo P S X Y)
    (f : ∀ q t, R q t → Down t Y → R' q t) : Grove R' a lo P S X Y := by
  induction g with
  | nil => exact .nil
  | @snoc a lo b p s x y U V w z q t X Y gap bound root prev left right kids pr el er reach ih₁ ih₂ =>
    obtain ⟨_,r,_,hz,_⟩ := parts kids
    unfold Put at er right
    have yl : Down y Y := by
      apply ordinary.path_prefix
      rw [er,hz,right]; simp only [List.append_assoc]; exact List.prefix_append ..
    have zl : Down z Y := ordinary.path_prefix (by rw [er]; exact List.prefix_append ..)
    exact .snoc gap bound root (ih₁ (fun _ _ h d => f _ _ h (d.trans yl))) left right
      (ih₂ (fun _ _ h d => f _ _ h (d.trans zl))) (f q t pr reach) el er reach

theorem scan_grove (h0 : e Expr.empty = 0) (g : Grove (Fixed e B) a lo P S X Y)
    (base : Start P.values a)
    {l r : Sequence} (hl : X.values = P.values ++ l) (hr : Y.values = S.values ++ r)
    (bound : Stops (max (a+1) lo) u) (rest : Scan e B flag X.values u v) :
    Scan e B flag P.values (l ++ u) (r ++ v) := by
  induction g generalizing u v l r with
  | nil =>
    have el : l = [] := by simpa using hl.symm
    have er : r = [] := by simpa using hr.symm
    rw [el,er]; exact rest
  | @snoc a lo b p s x y U V w z q t X Y gap bound' root prev left right kids pr el er reach ih₁ ih₂ =>
    obtain ⟨l₁,r₁,hx,hy,hi⟩ := parts prev
    obtain ⟨l₂,r₂,hw,hz,hi'⟩ := parts kids
    unfold Put at left right el er
    have h₁ : Back x.values b = some a := hx.symm ▸ back_more (base b gap root)
      (fun _ hc => (hi _ hc).1)
    have h₂ : Back w.values (b+1) = some b := by
      apply back_eq (u := x.values) (v := l₂) (by rw [hw,left]) (by omega)
      intro c hc; have := hi' c hc; omega
    have stop := bound.mono (show max (a+1) lo ≤ b by omega)
    have tag : Scan e B flag w.values (shift b q ++ u) (shift b t ++ v) := by
      rw [el] at rest
      by_cases ne : q.values = []
      · simpa [shift,ne,pr.1.empty h0 ne] using rest
      obtain ⟨k,hk⟩ := shift_first b ne
      rw [hk,List.cons_append]
      exact .tag h₂ (by rw [hk,List.cons_append]) stop ne pr.1 pr.2 rest
    have stop' : Stops (max (b+1) 0) (shift b q ++ u) := by
      by_cases ne : q.values = []
      · simpa [shift,ne] using stop.mono (Nat.le_succ _)
      obtain ⟨k,hk⟩ := shift_first b ne
      rw [hk,List.cons_append]
      intro c r e
      exact (List.cons.inj e).1 ▸ le_max_left _ _
    have child := ih₂ (left.symm ▸ start_node) hw hz stop' tag
    rw [left] at child
    have head := Scan.vis (b := b) (p := x.values)
      (by rw [h₁]; intro eq; have := Option.some.inj eq; omega) child
    have st : Stops (max (a+1) b) (b :: (l₂ ++ (shift b q ++ u))) := by
      intro c r e; exact (List.cons.inj e).1 ▸ le_max_right _ _
    have full := ih₁ base hx hy st head
    rw [el,hw,left,hx] at hl
    rw [er,hz,right,hy] at hr
    simp only [List.append_assoc,List.singleton_append,List.append_right_inj] at hl hr
    rw [← hl,← hr]
    simpa only [List.append_assoc,List.cons_append] using full


private theorem scan_ne (pos : ∀ q, e q = 0 → q = Expr.empty) (g : Scan e Y false p u z)
    (ne : u ≠ []) : z ≠ [] := by
  cases g with
  | stop bad => exact (Bool.false_ne_true (bad.mpr ne)).elim
  | vis => simp
  | @tag _ _ _ _ a q t _ _ _ nq pr =>
    intro eq
    have ht : t.values = [] := by simpa [shift] using (List.append_eq_nil_iff.mp eq).1
    have et : t = Expr.empty := Expr.ext ht
    have eq0 : e q = 0 := Eq.trans pr ((congrArg Normalization.rank et).trans ordinary.rank_empty)
    exact nq (congrArg Expr.values (pos q eq0))

theorem Scan.longer (pos : ∀ q, e q = 0 → q = Expr.empty) (h : Scan e Y true p u v)
    (g : Scan e Y false p u z) : v.length < z.length := by
  induction h generalizing z with
  | stop ok => exact List.length_pos_iff.mpr (scan_ne pos g (ok.mp rfl))
  | vis h _ ih =>
    cases g with
    | stop bad => simp at bad
    | vis _ rest => exact Nat.succ_lt_succ (ih rest)
    | tag eq => exact (h eq).elim
  | @tag p u w v a q t h tok fin _ pr down _ ih =>
    cases g with
    | stop bad => simp at bad
    | vis neq => exact (neq h).elim
    | tag _ tok' fin' _ pr' down' rest =>
      obtain ⟨rfl,rfl⟩ := token_unique (tok.symm.trans tok') fin fin'
      obtain rfl := Price.unique_rank down down' (Eq.trans (Eq.symm pr) pr')
      simp only [List.length_append]; exact Nat.add_lt_add_left (ih rest) _

end ZeroY.IBMS.Lift
