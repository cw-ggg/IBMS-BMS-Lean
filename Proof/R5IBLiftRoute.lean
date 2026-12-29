import R5IBLiftLock

/-! 将任意一条实际普通来源路径约化成带秩约束的局部步。 -/
namespace ZeroY.IBMS.Lift
open Tree RankBridge Relation
set_option autoImplicit false

variable {a k m : Nat} {P S T U X Y B D W Z : Expr} {e : PriceFn}

def Old (U q t : Expr) := Match q t ∧ Down t U

theorem old_empty (U : Expr) : Old U Expr.empty Expr.empty :=
  ⟨⟨(generated_iff _).mpr laws.generated_empty,laws.rank_empty.trans ordinary.rank_empty.symm⟩,
    ordinary.path_prefix List.nil_prefix⟩

theorem Front.close (f : Front Match k a P S T U) (left : Put T [k] X) (right : Put U [k] Y) :
    Grove (Old U) a 0 P S X Y := by
  induction f with
  | @tip a p s T U gap root prev =>
    exact .snoc gap (Nat.zero_le _) root (relabel prev fun _ _ h d => ⟨h,d⟩) left right .nil
      (old_empty U) (by simp [Put,shift,Expr.empty]) (by simp [Put,shift,Expr.empty])
      (ordinary.path_prefix List.nil_prefix)
  | @branch a b p s x y u v T U gap root prev l r child ih =>
    obtain ⟨_,w,_,hu⟩ := child.parts'
    have d : Down y U := by
      unfold Put at r
      apply ordinary.path_prefix
      rw [hu,r,List.append_assoc]; exact List.prefix_append ..
    exact .snoc gap (Nat.zero_le _) root (relabel prev fun _ _ h p => ⟨h,p.trans d⟩) l r
      (ih left right) (old_empty U) (by simp [Put,shift,Expr.empty]) (by simp [Put,shift,Expr.empty])
      (ordinary.path_prefix List.nil_prefix)

theorem Assignment.fixed (h : Assignment e U) (d : Down U B) (g : Pair (Old U) P S X Y) :
    Pair (Fixed e B) P S X Y := by
  apply relabel g
  rintro q t ⟨⟨gen,eq⟩,old⟩ _
  exact ⟨(h.keep _ gen (eq ▸ Price.path_le old)).trans eq,old.trans d⟩

def Fair (e : PriceFn) (X : Expr) (m : Nat) : Prop :=
  ∀ {w q : Expr} {b : Nat}, Put w (shift b q) X → q.values ≠ [] → e (expandY q m) < e q

def Ordered (F : Finset Expr) (e : PriceFn) := ∀ x ∈ F, ∀ y ∈ F, ExprLt x y → e x < e y

theorem fair_finite (X : Expr) (m : Nat) : ∃ F : Finset Expr, ∀ e, Ordered F e → Fair e X m := by
  classical
  let hit := fun (i : Nat) (q : Expr) => q.values ≠ [] ∧ ∃ b, X.values.drop i = shift b q
  have pick (i : Nat) : ∃ q, (∃ r, hit i r) → hit i q := by
    by_cases h : ∃ r, hit i r
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨Expr.empty,fun e => (h e).elim⟩
  choose f hf using pick
  let F := (Finset.range (X.values.length+1)).image f
  refine ⟨F ∪ F.image (fun q => expandY q m),?_⟩
  intro e ordered w q b put ne
  let i := w.values.length
  unfold Put at put
  have mem : i ∈ Finset.range (X.values.length+1) := Finset.mem_range.mpr (by simp [i,put])
  have drop : X.values.drop i = shift b q := by rw [put]; exact List.drop_left
  obtain ⟨ne',b',drop'⟩ := hf i ⟨q,ne,b,drop⟩
  have eq := drop.symm.trans drop'
  have bb : b = b' := by
    obtain ⟨u,hu⟩ := shift_first b ne
    obtain ⟨v,hv⟩ := shift_first b' ne'
    rw [hu,hv] at eq
    exact Nat.succ.inj (List.cons.inj eq).1
  subst b'
  have qf : q = f i := Expr.ext (List.map_injective_iff.mpr
    (show Function.Injective (fun c : Nat => c + b) from fun _ _ => Nat.add_right_cancel) eq)
  have mq : q ∈ F := Finset.mem_image.mpr ⟨i,mem,qf.symm⟩
  exact ordered _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q,mq,rfl⟩)) _
    (Finset.mem_union_left _ mq) (expandY_lt q m (List.length_pos_iff.mpr ne))

/-- 单步接口。左步是实际普通展开，右步可以是多步，必须严格下降。 -/
def Local (P S : Expr) : Prop := ∀ {e : PriceFn} {X Y : Expr} {m N : Nat},
  e Expr.empty = 0 → (∀ q, e q = 0 → q = Expr.empty) →
  (∀ q, e q ≤ Normalization.rank (expandY Y 0) + N) → Fair e X m →
  Pair (Priced e) P S X Y → X ≠ P →
  (∀ p, X.values = p ++ [3] → expandY X m = expandY X 0) →
    ∃ Z, Pair (Priced e) P S (expandY X m) Z ∧ TransGen YStep Z Y

private theorem Ordered.subset {F G : Finset Expr} (h : Ordered G e) (sub : F ⊆ G) : Ordered F e :=
  fun x hx y hy => h x (sub hx) y (sub hy)

theorem transport_finite (hp : Base P) (front : Front Match k 1 P S T U)
    (above : Above T D) (du : Down U B) (step : Local P S)
    (path : TransGen (GreedyStep D) W X) : ∃ F : Finset Expr,
    ∀ {e : PriceFn} {Y : Expr} {N : Nat}, Ordered F e → Assignment e U →
      (∀ q, e q ≤ Normalization.rank U + N) → InBand T D k X →
      Pair (Priced e) P S X Y → Down Y B →
      ∃ Z, Pair (Priced e) P S W Z ∧ TransGen YStep Z Y := by
  classical
  have one {x z : Expr} (g : GreedyStep D z x) : ∃ F : Finset Expr,
      ∀ {e : PriceFn} {y : Expr} {N : Nat}, Ordered F e → Assignment e U →
      (∀ q, e q ≤ Normalization.rank U + N) → InBand T D k x →
      Pair (Priced e) P S x y → Down y B →
      ∃ w, Pair (Priced e) P S z w ∧ TransGen YStep w y := by
    have g₀ := g
    obtain ⟨_,m,rfl,_,_⟩ := g
    obtain ⟨F,hF⟩ := fair_finite x m
    refine ⟨F,?_⟩
    intro e y N ord h cap band pair dy
    have pref := lock front h hp du above band pair dy
    have ne : x ≠ P := by
      obtain ⟨l,_,ht,_⟩ := front.parts'
      obtain ⟨c,u,hx,_⟩ := band.front above
      intro bad
      rw [bad,ht] at hx
      have eq := congrArg List.length hx
      simp at eq
    exact step (N:=N) h.zero h.pos
      (fun q => (cap q).trans (add_le_add_left (ordinary.rank_le_of_prefix pref) _))
      (hF _ ord) pair ne (band_step above band g₀).2
  induction path with
  | single g => exact one g
  | tail _ g ih =>
    obtain ⟨F,hF⟩ := one g
    obtain ⟨G,hG⟩ := ih
    refine ⟨F ∪ G,?_⟩
    intro e y N ord h cap band pair dy
    obtain ⟨w,pw,dw⟩ := hF (ord.subset Finset.subset_union_left) h cap band pair dy
    obtain ⟨v,pv,dv⟩ := hG (ord.subset Finset.subset_union_right) h cap (band_step above band g).1
      pw (dw.to_reflTransGen.trans dy)
    exact ⟨v,pv,dv.trans dw⟩

/-- 具体冻结终点只要求各标签有原来的秩及前缀来源，不假设右端可达。 -/
theorem transport {E : Expr} (hp : Base P) (front : Front Match k 1 P S T U)
    (left : Put T [k] X) (right : Put U [k] B) (above : Above T D)
    (goal : Pair (Old U) P S D E) (step : Local P S) (path : TransGen YStep D X) :
    TransGen YStep E B := by
  classical
  have d : Down U B := ordinary.path_prefix ⟨[k],Eq.symm right⟩
  obtain ⟨F,run⟩ := transport_finite hp front above d step
    ((StrictPath.greedy_iff_strict X D).mpr path)
  let G := insert Expr.empty F
  obtain ⟨e,ord,keep,cap,pos⟩ := finite_embedding G (Normalization.rank U)
  have h : Assignment e U := ⟨keep,pos (Finset.mem_insert_self ..)⟩
  have band : InBand T D k X :=
    ⟨((exprLt_iff_values_lt _ _).mp (ordinary.path_lt path)).le,le_of_eq left⟩
  have init : Pair (Priced e) P S X B :=
    relabel (h.fixed d (front.close left right)) (fun _ _ pr _ => pr.1)
  obtain ⟨Z,g,p⟩ := run (Ordered.subset ord (Finset.subset_insert ..)) h cap band init .refl
  exact endpoint h.zero hp g p.to_reflTransGen (h.fixed d goal) ▸ p

end ZeroY.IBMS.Lift
