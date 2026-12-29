import R5IBPriceFour
import R5IBTreeFront

/-! 一条同步底行链在两次右替换中保持左侧的任意行祖先证书。 -/
namespace ZeroY.IBMS.Price
open Tree Gap Lift RankBridge
set_option autoImplicit false

variable {D E X Y : Expr} {i j u v r : Nat} {R : Nat → Nat → Prop}

/-- 左冻结、右替换、左普通、右普通。两次写入的可见值可以不同。 -/
structure Panel where
  d : Expr
  e : Expr
  x : Expr
  y : Expr

def Panel.lengths (c : Panel) := c.d.values.length = c.x.values.length ∧ c.e.values.length = c.y.values.length

def Panel.base (p s : Expr) : Panel := ⟨p,s,p,s⟩

def Triple (c : Panel) (R : Nat → Nat → Prop) : Prop :=
  Sync c.d c.e R ∧ Sync c.x c.y R ∧ ∀ {i j k}, R i j → R i k → j = k

def OnChain (c : Panel) (i j : Nat) : Prop :=
  ∃ R, Triple c R ∧ R i j ∧ ∀ {u v}, R u v → u ≤ i

variable {c : Panel}

theorem OnChain.base (a : 0 < c.d.values.length) (b : 0 < c.e.values.length)
    (d : 0 < c.x.values.length) (e : 0 < c.y.values.length) : OnChain c 0 0 := by
  have start {p s : Expr} (hp : 0 < p.values.length) (hs : 0 < s.values.length) :
      Sync p s (fun i j => i = 0 ∧ j = 0) := by
    constructor
    · rintro _ _ ⟨rfl,rfl⟩; exact ⟨hp,hs⟩
    · rintro _ _ ⟨rfl,rfl⟩; exact (StrictPath.V_zero _ 0 hp).trans (StrictPath.V_zero _ 0 hs).symm
    · rintro _ _ ⟨rfl,rfl⟩; exact .inl ⟨mountainParent_zero ..,mountainParent_zero ..⟩
  exact ⟨_,⟨start a b,start d e,fun h g => h.2.trans g.2.symm⟩,⟨rfl,rfl⟩,fun h => h.1.le⟩

theorem add_sync (s : Sync D E R) (h : R i j) (p : P D.values 0 u = some i)
    (q : P E.values 0 v = some j) (e : V D.values 0 u = V E.values 0 v) :
    Sync D E (fun a b => R a b ∨ a = u ∧ b = v) := by
  constructor
  · rintro _ _ (t|⟨rfl,rfl⟩)
    · exact s.valid t
    · exact ⟨target_lt p,target_lt q⟩
  · rintro _ _ (t|⟨rfl,rfl⟩)
    · exact s.value t
    · exact e
  · rintro _ _ (t|⟨rfl,rfl⟩)
    · rcases s.parent t with a|⟨i,j,x,y,z⟩
      · exact .inl a
      · exact .inr ⟨i,j,x,y,.inl z⟩
    · exact .inr ⟨_,_,p,q,.inl h⟩

theorem OnChain.next (h : OnChain c i j)
    (pd : P c.d.values 0 u = some i) (pe : P c.e.values 0 v = some j)
    (px : P c.x.values 0 u = some i) (py : P c.y.values 0 v = some j)
    (eq : V c.d.values 0 u = V c.e.values 0 v) (eq' : V c.x.values 0 u = V c.y.values 0 v) :
    OnChain c u v := by
  obtain ⟨R,⟨l,r,fn⟩,t,bound⟩ := h
  have il := layerParent_some_lt pd
  refine ⟨_,⟨add_sync l t pd pe eq,add_sync r t px py eq',?_⟩,.inr ⟨rfl,rfl⟩,?_⟩
  · rintro a b d (x|⟨rfl,rfl⟩) (y|⟨e,f⟩)
    · exact fn x y
    · have := bound x; omega
    · have := bound y; omega
    · exact f.symm
  · rintro a b (x|⟨rfl,rfl⟩)
    · exact (bound x).trans il.le
    · exact le_rfl

theorem OnChain.transfer (h : OnChain c i j) (sub : Subgraph c.d c.x)
    (par : P c.e.values r j = some v) : Forest.Ancestor (P c.y.values r) j v := by
  obtain ⟨_,⟨l,r',fn⟩,t,_⟩ := h
  rcases (l.rows r).2 t with ⟨_,hn⟩|⟨a,b,pa,pb,eq⟩
  · rw [par] at hn; contradiction
  obtain rfl := Option.some.inj (pb.symm.trans par)
  obtain ⟨d,anc,z⟩ := (r'.rows r).2.anc t (sub.2 r i a pa)
  exact fn z eq ▸ anc

structure Write (p : Panel) (a b : Nat) (z : Panel) : Prop where
  d : Put p.d [a] z.d
  e : Put p.e [a] z.e
  x : Put p.x [b] z.x
  y : Put p.y [b] z.y

structure Tags (w : Panel) (a b : Nat) (q t : Expr) (z : Panel) : Prop where
  d : Put w.d (shift a q) z.d
  e : Put w.e (shift a t) z.e
  x : Put w.x (shift b q) z.x
  y : Put w.y (shift b t) z.y
  reach : Down t z.e
  old : Down t z.y

inductive Parallel (R : Expr → Expr → Prop) : Nat → Nat → Nat → Nat → Panel → Panel → Prop
  | nil {a b lo low p} : Parallel R a b lo low p p
  | snoc {a b lo low p x u w q t z k m}
    (gap : a+2 ≤ k) (gap' : b+2 ≤ m) (bd : lo ≤ k) (bd' : low ≤ m)
    (root : a = 1 → k = 3) (root' : b = 1 → m = 3)
    (prev : Parallel R a b k m p x) (write : Write x k m u)
    (kids : Parallel R k m 0 0 u w) (pr : R q t) (tags : Tags w k m q t z) :
    Parallel R a b lo low p z

variable {Q : Expr → Expr → Prop} {a b lo low : Nat} {p x : Panel}

theorem Parallel.both (g : Parallel Q a b lo low p x) :
    Grove Q a lo p.d p.e x.d x.e ∧ Grove Q b low p.x p.y x.x x.y := by
  induction g with
  | nil => exact ⟨.nil,.nil⟩
  | snoc h h' l l' r r' _ w _ pr t ih kh =>
    exact ⟨.snoc h l r ih.1 w.d w.e kh.1 pr t.d t.e t.reach,
      .snoc h' l' r' ih.2 w.x w.y kh.2 pr t.x t.y t.old⟩

theorem Write.lengths (h : Write p a b x) (len : p.lengths) : x.lengths := by
  obtain ⟨l,r⟩ := len
  obtain ⟨d,e,u,v⟩ := h
  unfold Put at *
  simp [Panel.lengths,d,e,u,v,l,r]

theorem Parallel.lengths (g : Parallel Q a b lo low p x) (len : p.lengths) : x.lengths := by
  induction g with
  | nil => exact len
  | snoc _ _ _ _ _ _ _ w _ _ t ih kh =>
    obtain ⟨l,r⟩ := kh (w.lengths (ih len))
    exact ⟨by rw [put_len t.d,put_len t.x,l],by rw [put_len t.e,put_len t.y,r]⟩

structure Within (z c : Panel) : Prop where
  d : z.d.values <+: c.d.values
  e : z.e.values <+: c.e.values
  x : z.x.values <+: c.x.values
  y : z.y.values <+: c.y.values

theorem Within.trans {z : Panel} (w : Within p x) (c : Within x z) : Within p z :=
  ⟨w.d.trans c.d,w.e.trans c.e,w.x.trans c.x,w.y.trans c.y⟩

theorem Write.within (w : Write p a b x) : Within p x :=
  ⟨⟨_,Eq.symm w.d⟩,⟨_,Eq.symm w.e⟩,⟨_,Eq.symm w.x⟩,⟨_,Eq.symm w.y⟩⟩

theorem Tags.within {q t : Expr} (w : Tags p a b q t x) : Within p x :=
  ⟨⟨_,Eq.symm w.d⟩,⟨_,Eq.symm w.e⟩,⟨_,Eq.symm w.x⟩,⟨_,Eq.symm w.y⟩⟩

theorem Parallel.within (g : Parallel Q a b lo low p x) : Within p x := by
  obtain ⟨l,r,hl,hr,_⟩ := parts g.both.1
  obtain ⟨l',r',hl',hr',_⟩ := parts g.both.2
  exact ⟨⟨l,hl.symm⟩,⟨r,hr.symm⟩,⟨l',hl'.symm⟩,⟨r',hr'.symm⟩⟩

structure Trunk (p : Panel) (a b i j : Nat) : Prop where
  d : Stem p.d a i
  e : Stem p.e a j
  x : Stem p.x b i
  y : Stem p.y b j

theorem Trunk.child {w : Panel} {k m : Nat} (t : Trunk p a b i j) (h : OnChain c i j)
    (gap : a+2 ≤ k) (gap' : b+2 ≤ m) (root : a=1 → k=3) (root' : b=1 → m=3)
    (g : Parallel Q a b k m p x) (len : x.lengths) (write : Write x k m w) (pre : Within w c) :
    Trunk w k m x.d.values.length x.e.values.length ∧ OnChain c x.d.values.length x.e.values.length := by
  obtain ⟨l,r,hl,hr,bl,br⟩ := paired_parts g.both.1
  obtain ⟨l',r',hl',hr',bl',br'⟩ := paired_parts g.both.2
  have dl := fun c h => (bl c h).1
  have er := fun c h => (br c h).1
  have xl := fun c h => (bl' c h).1
  have yr := fun c h => (br' c h).1
  obtain ⟨pd,vd,_⟩ := stem_parent t.d gap root hl dl write.d pre.d
  obtain ⟨pe,ve,_⟩ := stem_parent t.e gap root hr er write.e pre.e
  obtain ⟨px,vx,_⟩ := stem_parent t.x gap' root' hl' xl write.x pre.x
  obtain ⟨py,vy,_⟩ := stem_parent t.y gap' root' hr' yr write.y pre.y
  have tx := t.x.extend gap' root' hl' xl write.x
  have ty := t.y.extend gap' root' hr' yr write.y
  rw [← len.1] at px vx tx
  rw [← len.2] at py vy ty
  exact ⟨⟨t.d.extend gap root hl dl write.d,t.e.extend gap root hr er write.e,tx,ty⟩,
    h.next pd pe px py (vd.trans ve.symm) (vx.trans vy.symm)⟩

theorem tag_parents {w z : Panel} {q t : Expr} (g : Parallel Q a b 0 0 p w)
    (len : p.lengths) (tags : Tags w a b q t z) (pre : Within z c)
    (u : Expr) (hx : Put u [a] p.e) (hy : ∃ v, Put v [b] p.y)
    (lo : w.e.values.length ≤ j) (hi : j < z.e.values.length) (r : Nat) :
    P c.e.values r j = P c.y.values r j := by
  obtain ⟨v,hv⟩ := hy
  obtain ⟨_,l,_,he,_,hl⟩ := paired_parts g.both.1
  obtain ⟨_,l',_,hy,_,hl'⟩ := paired_parts g.both.2
  have eq := len.2
  rw [show p.e.values = _ from hx,show p.y.values = _ from hv] at eq
  simp only [List.length_append,List.length_singleton,Nat.add_left_inj] at eq
  have ew := (g.lengths len).2
  have col := put_len tags.e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  have hk : k < t.values.length := by omega
  have anchor {x y w : Expr} {a : Nat} {l : Sequence} (h : Put x [a] y)
      (e : w.values = y.values ++ l) (hi : ∀ c ∈ l, 0 ≤ c ∧ a+2 ≤ c) : At w a x.values.length := by
    unfold Put at h
    refine ⟨by simp [e,h],?_,?_⟩
    · rw [e,h,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
    intro j hj hj'
    have ly : y.values.length = x.values.length+1 := by simp [h]
    rw [e,List.getElem?_append_right (by omega)]
    rw [e,List.length_append] at hj'
    rw [List.getElem?_eq_getElem (by omega : j-y.values.length < l.length),Option.getD_some]
    exact lt_of_lt_of_le (by omega) (hi _ (List.getElem_mem _)).2
  have pr := (put_row (.inl (anchor hx he hl) : Dock w.e a u.values.length) tags.e r hk).2
  have pr' := (put_row (.inl (anchor hv hy hl') : Dock w.y b v.values.length) tags.y r hk).2
  have le : w.y.values.length+k < z.y.values.length := by rw [put_len tags.y]; omega
  unfold P
  rw [(pref_row pre.e r hi).2,pr,ew,eq,(pref_row pre.y r le).2,pr']

theorem Parallel.transfer (g : Parallel Q a b lo low p x) (pre : Within x c)
    (len : p.lengths) (st : Trunk p a b i j) (chain : OnChain c i j) (sub : Subgraph c.d c.x)
    (hl : p.e.values.length ≤ u) (hu : u < x.e.values.length) (par : P c.e.values r u = some v) :
    Forest.Ancestor (P c.y.values r) u v := by
  induction g generalizing i j with
  | nil => omega
  | @snoc a b lo low p y w z q t x k m gap gap' _ _ root root' prev wr kids _ tags ih kh =>
    have pz := tags.within.trans pre
    have pw := kids.within.trans pz
    have ly := prev.lengths len
    obtain ⟨sw,cw⟩ := st.child chain gap gap' root root' prev ly wr pw
    have lw := wr.lengths ly
    have zw : w.e.values.length = y.e.values.length+1 := by simp [show w.e.values = _ from wr.e]
    rcases lt_trichotomy u y.e.values.length with before|tip|after
    · exact ih (wr.within.trans pw) len st chain hl before
    · subst u; exact cw.transfer sub par
    rcases lt_or_ge u z.e.values.length with inKids|inTag
    · exact kh pz lw sw cw (by omega) inKids
    · exact .single ((tag_parents kids lw tags pre y.e wr.e ⟨_,wr.y⟩ inTag hu r).symm.trans par)

theorem aligned {s z : Expr} (hp : Base s) (hs : Base z)
    (g : Parallel Q 1 1 0 0 (.base s z) c) (sub : Subgraph c.d c.x) : Subgraph c.e c.y := by
  have len : (Panel.base s z).lengths := ⟨rfl,rfl⟩
  have bs := stem_base hp
  have bz := stem_base hs
  have pos := g.within
  have chain : OnChain c 0 0 := .base (hp.1.trans_le pos.d.length_le) (hs.1.trans_le pos.e.length_le)
    (hp.1.trans_le pos.x.length_le) (hs.1.trans_le pos.y.length_le)
  refine ⟨(g.lengths len).2,?_⟩
  intro r j k par
  by_cases small : j < z.values.length
  · have a := (pref_row pos.e r small).2
    have b := (pref_row pos.y r small).2
    exact .single (b.trans (a.symm.trans par))
  exact g.transfer ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩
    len ⟨bs,bz,bs,bz⟩ chain sub (Nat.le_of_not_gt small) (target_lt par) par

/-- 只要求重组语法树。两列方案有同一拓扑和原标签，可以逐节点使用两组不同的值。 -/
def Rebuild (p s : Expr) : Prop := ∀ {Q : Expr → Expr → Prop} {k T U X Y},
  Q Expr.empty Expr.empty → Front Q k 1 p s T U → Put T [k] X → Put U [k] Y → Wide k T →
  ∀ m, ∃ E, Parallel (fun q t => Q q t ∧ Down t U) 1 1 0 0 (.base p s)
    ⟨I X (m+1),E,expandY X (m+1),expandY Y (m+1)⟩

theorem rebuild_copies {s : Expr} {a : Expr} (hp : Base a) (hs : Base s)
    (rebuild : Rebuild a s) : CopyWide a s ∧ WideCopy a s := by
  constructor
  · intro e k m T U X Y zero _ f l r wide
    have emp : Priced e Expr.empty Expr.empty := zero.trans ordinary.rank_empty.symm
    obtain ⟨_,g⟩ := rebuild emp f l r wide m
    exact relabel g.both.2 (fun _ _ h _ => h.1)
  · intro k T U X Y f l r wide m
    obtain ⟨E,g⟩ := rebuild empty_pair f l r wide m
    exact ⟨E,g.both.1,aligned hp hs g⟩

theorem rebuilt_interval {s : Expr} {k : Nat} (hk : 4 ≤ k) (hp : s.values = Gap.A k 2)
    (rebuild : ∀ v, Base v → Rebuild s v) :
    ∃ x, Put s [4] x ∧ IGenerated x ∧ YGenerated x ∧ rank x < Normalization.rank s ∧
      ∀ z, IGenerated z → YGenerated z → ¬ ExprLt z s → ¬ ExprLt x z → iRank (encode z) < bRank (encode z) := by
  apply four_interval hk hp
  have base : Base s := by
    change High s.values 3
    rw [hp]; exact high_cons (l:=[k,k+2,k]) (by simp; omega) rfl
  exact fun v hv _ => rebuild_copies base hv (rebuild v hv)

end ZeroY.IBMS.Price
