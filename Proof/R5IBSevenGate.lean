import R5IBSevenGrove

/-! 低入口后缀的末列分类，差 2 付同一个标签，正活动行的内部切口同步。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More Relation
set_option autoImplicit false
variable {A B X Y T U Z : Expr} {a b i j d h c w r u : Nat} {l v : Sequence}

theorem add_inj (a : Nat) : Function.Injective (add a) :=
  List.map_injective_iff.mpr (fun _ _ => Nat.add_right_cancel)

theorem add_shift (a b : Nat) (q : Expr) : add a (shift b q) = shift (b+a) q := by
  simp [add,shift,List.map_map,Function.comp_def,Nat.add_assoc]

theorem Low.pre (e : Low (l ++ v)) : Low l :=
  ⟨fun _ h => e.1 _ (List.mem_append_left _ h),fun i t q => e.2 _ (t ++ v) (by rw [q];rfl)⟩

theorem Low.more (e : Low l) (pos : ∀ d ∈ v, 0 < d) (f : l=[] → ∀ i t, v=i::t → i≤2) : Low (l ++ v) := by
  refine ⟨fun _ h => (List.mem_append.mp h).elim (e.1 _) (pos _),?_⟩
  cases l with
  | nil => exact f rfl
  | cons i l => rintro j u eq; cases eq; exact e.2 _ _ rfl

theorem Low.tag (e : Low l) (q : Expr) (h : l = [] → d = 0) : Low (l ++ shift d q) := by
  apply e.more (fun _ u => (Nat.zero_le _).trans_lt (shift_gt u))
  intro z i t eq
  rw [h z,shift_zero] at eq
  have := q.legal.2
  simp [eq] at this;omega

theorem Hang.front (f : Hang A X a i (l ++ [d])) (e : Put T [d+a] X) : Hang A T a i l := by
  have q := (show X.values = _ from e).symm.trans f.put
  rw [add,List.map_append,← List.append_assoc] at q
  exact ⟨f.stem,(List.append_left_inj _).mp q,f.low.pre,f.size⟩

theorem Hang.drop (f : Hang A X a i (l ++ [d])) : Hang A (expandY X 0) a i l := by
  obtain ⟨t,_,e⟩ := split_put (l:=add a l) (u:=[d+a])
    (by simpa [Put,add] using f.put : Put A (add a l ++ [d+a]) X)
  rw [zero_put e]; exact f.front e

theorem Hang.pos (f : Hang A X a i (l ++ [d])) : 0 < d := f.low.1 _ (by simp)

theorem Hang.snoc (f : Hang A X a i (l ++ [d])) : Put (expandY X 0) [d+a] X := by
  simp only [List.append_assoc,List.map_append,List.map_singleton,Put,show X.values = _ from f.put,show (expandY X 0).values = _ from f.drop.put,add]

theorem Hang.base (f : Hang A X a i l) (ha : 3 ≤ a) : Base X := by
  refine put_base f.stem.base f.put ?_
  intro c hc; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc;omega

theorem Hang.trim (f : Hang A X a i (l ++ [d])) : (expandY X 0).values.length = A.values.length+l.length := f.drop.len

theorem Hang.tip (f : Hang A X a i (l ++ [d])) : X.values.length-1 = A.values.length+l.length := by
  simp [f.len]

theorem Hang.last (f : Hang A X a i (l ++ [d])) :
    V X.values 0 (A.values.length+l.length) = d+a := by
  rw [← f.trim]; exact head_val f.snoc (List.prefix_refl _)

theorem Hang.noHigh (f : Hang A X a i l) (_hd : d < l.length) (hr : 2 ≤ r)
    (pa : P X.values r (A.values.length+d) = some u) : A.values.length ≤ u := by
  have anc : Ancestor (P X.values 2) (A.values.length+d) u := by
    rcases hr.eq_or_lt with rfl|hi
    · exact .single pa
    exact (ancestor_iff X 2 _ _).mpr (YesMetaZFC.BMS.isAncestor_of_lt_row hi
      ((ancestor_iff X r _ _).mp (.single pa)))
  have edge {t z} (h : P X.values 2 t = some z) (ge : A.values.length ≤ t) : A.values.length ≤ z := by
    by_contra! low
    obtain ⟨p,lt,skip⟩ := next_iff.mp h
    obtain ⟨w,eq,e⟩ := ancestor_exists_last_edge p
    have lw := target_lt e
    have gw : A.values.length ≤ w := by
      by_contra! small
      rcases eq with rfl|manc
      · omega
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ge
      have tm := target_lt h
      have len := f.len
      have s := (f.rows f 0).2
      obtain ⟨_,_,v'⟩ := s.anc (show Joint _ _ _ (A.values.length+m) (A.values.length+m) from .inr ⟨m,by omega,rfl,rfl⟩) manc
      have := left _ _ e
      rcases v' with ⟨e,_⟩|⟨_,_,e,_⟩ <;> omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le gw
    have len := f.len
    obtain ⟨rfl,val⟩ := f.outer (by omega) e low
    have one : V X.values 2 (A.values.length+k) = 1 := by
      rw [step (r:=1) lw,e,val];simp [show V X.values 1 0 = 1 from StrictPath.V_zero X 1 (by omega)]
    have small : V X.values 2 (A.values.length+k) < V X.values 2 t := by
      rw [one,← show V X.values 2 0 = 1 from StrictPath.V_zero X 2 (by omega)];exact lt
    rcases eq with rfl|anc
    · exact Nat.lt_irrefl _ small
    have := skip _ anc small;have := left _ _ e;omega
  clear pa
  induction anc with
  | single e => exact edge e (Nat.le_add_right ..)
  | tail _ e ih => exact edge e ih

theorem Hang.inner (f : Hang A X a i (l ++ [d])) (gap : 2 < V X.values 1 (X.values.length-1)) :
    ∃ h c w, Inside X h (A.values.length+c) w := by
  have eq := f.tip
  have pos := f.pos
  have root := f.stem.pos
  obtain ⟨h,y,s⟩ := StrictPath.site_exists (a:=X) (p:=(expandY X 0).values) (t:=d+a-1)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ d+a)];exact f.snoc) (by omega)
  have e := expansionSite_parent s
  rw [eq] at e gap
  have hh : 0 < h := by
    by_contra! z
    obtain rfl := Nat.eq_zero_of_le_zero z
    have v := ((unitDifference_iff _ _ _).mp ((site_iff_unitDifference ..).mp s)).2
    rw [eq] at v
    have v1 : V X.values 1 (A.values.length+l.length) = 1 := (none_iff X.legal (target_lt e)).mp v;omega
  have le : A.values.length ≤ y := by
    rcases (show 1 ≤ h from hh).eq_or_lt with rfl|lt
    · exact le_of_not_gt (fun z => by have := (f.outer (by simp) e z).2;omega)
    exact f.noHigh (by simp) lt e
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le le
  have := expansionSite_root_lt s
  exact ⟨h,c,X.values.length-1-(A.values.length+c),s,hh,by omega⟩

theorem Hang.room (f : Hang A X a i (l ++ [d])) (ha : 3 ≤ a) (hd : 2 ≤ d)
    (e : P X.values 1 (A.values.length+l.length) = some 0) :
    Room (d-2+a) (expandY X 0) X := by
  have two := (f.outer (by simp) e f.stem.base.1).2
  obtain ⟨y,py,lo⟩ := f.parent (d:=l.length) (by simp)
  have lt := left _ _ py
  have len := f.trim
  have vx := f.last
  have vy : V X.values 0 y = d-2+a := by
    rw [step (r:=0) (target_lt py),py] at two
    change V X.values 0 _ - V X.values 0 y = 2 at two
    omega
  have pc := Put_pre f.snoc
  have high (u : Nat) (h : y < u) (l' : u < (expandY X 0).values.length) :
      d-2+a+2 ≤ (expandY X 0).values[u]?.getD 0 := by
    rw [P,mountainParent,layerParent_eq_nearestSmaller] at py
    have skip := (nearestSmaller_some_iff (fun h => linearParent_leftward h)).mp py |>.2.2
    have v : V X.values 0 (A.values.length+l.length) ≤ V X.values 0 u :=
      not_lt.mp (fun sm => not_le.mpr h (skip _ (linearParent_ancestor_of_lt (by omega)) sm))
    rw [show V X.values 0 u = V (expandY X 0).values 0 u from (pref_row pc 0 l').1] at v
    change _ ≤ V (expandY X 0).values 0 u;omega
  have atp : At (expandY X 0) (d-2+a) y := ⟨by omega,((pref_row pc 0 (by omega : y < (expandY X 0).values.length)).1).symm.trans vy,
    fun j h l => by have := high j h l;omega⟩
  refine ⟨⟨_,atp⟩,two_expand (f.drop.base ha) atp high (by rw [len];exact e) ?_⟩
  rw [show d-2+a+2 = d+a by omega];exact f.snoc

theorem Hang.external (f : Hang A X a i (l ++ [d])) (g : Hang B Y b j (l ++ [d]))
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 2 ≤ d) (site : expansionSite X.values = some (h,c))
    (ph : 0 < h) (lo : c < A.values.length) :
    Room (d-2+a) (expandY X 0) X ∧ Room (d-2+b) (expandY Y 0) Y := by
  have e : P X.values h (X.values.length-1) = some c := expansionSite_parent site
  rw [f.tip] at e
  rcases (show 1 ≤ h from ph).eq_or_lt with rfl|lt
  · obtain rfl := (f.outer (by simp) e lo).1
    refine ⟨f.room ha hd e,g.room hb hd ?_⟩
    rcases (f.edge g (by simp : l.length < (l ++ [d]).length) (by decide : 0 < 1)).rel with
      ⟨z,_⟩|⟨_,p⟩|⟨t,z,_⟩
    · rw [e] at z;contradiction
    · exact p
    rw [e,Option.some.injEq] at z;omega
  exact False.elim (not_le.mpr lo (f.noHigh (by simp) lt e))

end ZeroY.IBMS.Seven
