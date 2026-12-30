import R5IBSevenDeepFront

/-! 重挂后的普通秩界，以及非根末高叶的付款。 -/
namespace ZeroY.IBMS.Seven.Deep
open Tree Gap Lift Forest Price RankBridge More LocalFreeze Generic
set_option autoImplicit false
variable {p s H X Y T U A B E Z F G D C : Expr} {a b i j y d : Nat} {l r u v f g h t w : Sequence}

def lowered (v : Sequence) := v.map (·-1)

theorem low (hi : ∀ i ∈ v, 3 ≤ i) : Low (lowered ([3] ++ v)) := by
  simp [Low,lowered];intro i h;have := hi i h;omega

theorem recover (hi : ∀ i ∈ v, 3 ≤ i) (ha : 1 ≤ a) : add a (lowered v) = add (a-1) v := by
  simp only [lowered,add,List.map_map,Function.comp_def]
  exact List.map_congr_left (fun i h => by have := hi i h;omega)

theorem bound (bs : Base s) (e : Put s [3] B) (hy : Put B r U) (hi : ∀ i ∈ r, 7 ≤ i)
    (uy : Put U [b+4] Y) (one : P Y.values 1 U.values.length = some s.values.length)
    (val : V Y.values 1 U.values.length = 4) (peg : Peg U b j) (par : P Y.values 0 U.values.length = some j)
    (x : Put U (add (b-1) ([3] ++ r ++ [b+4])) X) : Normalization.rank X ≤ Normalization.rank Y := by
  let v := [3] ++ r ++ [b+4]
  have post : ∀ i ∈ r ++ [b+4], 3 ≤ i := by
    intro i h;rcases List.mem_append.mp h with m|m
    · have := hi _ m;omega
    simp at m;omega
  have hi' : ∀ i ∈ v, 3 ≤ i := by simp only [v,List.append_assoc];simp at post ⊢;exact post
  have lo : Low (lowered v) := by rw [show v = [3] ++ (r ++ [b+4]) by simp [v]];exact low post
  have root : Peg s 1 0 := ⟨bs,by decide,(stem_base bs).place,(stem_base bs).clear,bs.2⟩
  have orig : Sprig s Y 1 0 (lowered v) := by
    refine ⟨root,?_,lo,bs.1⟩
    rw [recover hi' le_rfl,show add (1-1) v = v by simp [add]];exact put_join (put_join e hy) uy
  have copy : Sprig U X b j (lowered v) := ⟨peg,by rw [recover hi' peg.pos];exact x,lo,peg.place.1⟩
  obtain ⟨site,v3,first⟩ := raised_site bs e ((Put_pre hy).trans (Put_pre uy)) _ one val
    (by simp [show Y.values = _ from uy])
  have len : U.values.length = s.values.length+(U.values.length-s.values.length) :=
    (Nat.add_sub_of_le (Put_pre (put_join e hy)).length_le).symm
  have h : Bridge s U Y X j (U.values.length-s.values.length) (lowered v) b := by
    refine ⟨orig,copy,⟨site.site,by decide,?_⟩,len,uy,v3,?_,?_,first⟩
    · rw [← len];simp [show Y.values = _ from uy]
    · rw [←len];exact par
    · rw [←len];exact one
  exact h.bound

theorem paid (bs : Base s) (bh : Base H) (ha : Put H [3] A) (sb : Put s [3] B)
    (front : Front Match (b+4) 3 A B E U) (t : Put A (l ++ [b] ++ f) E) (u : Put B r U)
    (hi : ∀ i ∈ f, b+4 ≤ i) (hr : ∀ i ∈ r, 7 ≤ i) (pos : 3 ≤ b)
    (ex : Put E [b+4] X) (uy : Put U [b+4] Y)
    (one : P X.values 1 E.values.length = some H.values.length) (val : V X.values 1 E.values.length = 4) :
    ∃ C D, Put E (add (b-1) ([3] ++ (l ++ [b] ++ f) ++ [b+4])) D ∧ 0 < C.values.length ∧
      Normalization.rank C ≤ Normalization.rank Y ∧ 2 < V D.values 1 (D.values.length-1) ∧ ∀ m, Pair Match H s (expandY D m) (expandY C m) := by
  have wid : Wide (b+4) E := ⟨b,back_eq (u:=A.values ++ l) (v:=f) (by simp [show E.values = _ from t])
    (by omega) hi,by omega⟩
  obtain ⟨one',val'⟩ := transport_row front bh bs ha sb u hr ex uy wid one val
  have hE := bh.1.trans_le (Put_pre (put_join ha t)).length_le
  have hU := bs.1.trans_le (Put_pre (put_join sb u)).length_le
  have grow (v : Sequence) : ∀ i ∈ add (b-1) v, 0 < i := by intro i h;obtain ⟨_,_,rfl⟩ := List.mem_map.mp h;omega
  obtain ⟨D,ed⟩ := emit E hE (add (b-1) ([3] ++ (l ++ [b] ++ f) ++ [b+4])) (grow _)
  obtain ⟨C,uc⟩ := emit U hU (add (b-1) ([3] ++ r ++ [b+4])) (grow _)
  have uc' := uc
  have ed' := ed
  rw [add_join] at ed' uc'
  obtain ⟨F,ef,fd⟩ := split_put ed'
  obtain ⟨G,ug,gc⟩ := split_put uc'
  obtain ⟨fr,wide,j,peg,par⟩ := new_front front bh bs ha sb t u hi pos uy ef ug
  refine ⟨C,D,ed,by simp [show C.values = _ from gc,add],bound bs sb u hr uy one' val' peg par uc,(front_tied bh bs fr fd gc wide).2,?_⟩
  rintro (_|m)
  · rw [zero_put fd,zero_put gc];exact (fr.cases_leaf empty_pair bh bs fd gc).1
  exact wide_pair bh bs fr fd gc wide empty_pair m

theorem charge (q : Focus a b l r) (c : Wood a b u f) (k : Wood (a+3) (b+4) v g)
    (hp : Header p h) (bs : Base s) (bh : Base H) (e : Put p (l ++ u) T) (x : Put T [a+3] A)
    (z : Put A v U) (x' : Put U [a+3+3] X)
    (az : Put H ([3] ++ h) Z) (zb : Put Z (r ++ f) B) (bf : Put B [b+4] F)
    (fe : Put F g E) (ed : Put E [b+4+4] D) (pr : Pair Match H s D Y) :
    ∃ C, 0 < C.values.length ∧ Normalization.rank C ≤ Normalization.rank Y ∧
      ∀ m, ∃ w E', Low w ∧ Put U (add (a+3) w) (I X (m+1)) ∧
        Put E (add (b+4) w) E' ∧ Pair Match H s E' (expandY C m) := by
  have v' := (q.step c).close k
  have high : ∀ i ∈ h ++ (r ++ f ++ [b+4] ++ g), 7 ≤ i := fun _ e =>
    (List.mem_append.mp e).elim (hp.floor _) (v'.high.2 _)
  have ze := put_join (put_join zb bf) fe
  have zd := put_join ze ed
  have pre : Put H ([3] ++ (h ++ (r ++ f ++ [b+4] ++ g ++ [b+4+4]))) D := by
    simpa only [List.append_assoc] using put_join az zd
  obtain ⟨h0,s0,hh,ss,grove⟩ := root_parts pre pr (by
    rw [← List.append_assoc];intro i a;rcases List.mem_append.mp a with m|m
    · exact high _ m
    simp at m;omega)
  rcases endings grove (.inr le_rfl) with ⟨eq,_⟩|⟨tag,_⟩|⟨d,W,Y',fr,L,R⟩
  · have bad := congrArg (fun x : Expr => x.values.length) eq
    simp [show D.values = _ from pre,show h0.values = _ from hh] at bad
  · exact (no_tag (q.step c) k zd tag).elim
  have eq : d = b+4+4 := by
    have h := congrArg List.reverse ((Eq.symm L).trans ed);simp at h;exact h.1
  subst d
  have eqWE : W = E := (zero_put L).symm.trans (zero_put ed)
  subst W
  have left := (q.left c hp.high e x).1
  have right := q.right c bh az hp.floor zb bf
  have slope := right.push fe k.high.2 ed (by decide)
  obtain ⟨one,val⟩ := slope.rise (List.prefix_refl _)
  obtain ⟨_,y,_,sY,_,fl⟩ := paired_parts grove
  obtain ⟨y',eq⟩ : ∃ t, y = t ++ [b+4+4] := by
    rcases List.eq_nil_or_concat y with rfl|⟨t,j,g⟩
    · have f := (show Y.values = _ from sY).symm.trans (show Y.values = _ from R)
      have h := fr.parts';obtain ⟨_,_,_,e⟩ := h
      have z := congrArg List.length f;simp [e] at z
    rw [List.concat_eq_append] at g
    have h := congrArg List.reverse (Eq.trans (Eq.symm R) sY)
    simp [g] at h;exact ⟨t,by rw [g,h.1]⟩
  have sy : Put s0 y' Y' := by
    rw [eq,←List.append_assoc] at sY
    exact (List.append_left_inj _).mp ((Eq.symm R).trans sY)
  have post : ∀ i ∈ y', 7 ≤ i := fun j m => (fl j (by rw [eq];simp [m])).1
  have leftE : Put h0 ((h ++ (r ++ f)) ++ [b+4] ++ g) E := by
    simp [Put,show h0.values = _ from hh,show Z.values = _ from az,show E.values = _ from ze]
  obtain ⟨C,M,em,pos,le,gap,pa⟩ := paid bs bh hh ss fr leftE sy k.high.2 post (by omega) ed R one val
  obtain ⟨N,un,eqn⟩ := origin q c k hp e x z x'
  let u' := h ++ (r ++ f ++ [b+4] ++ g)
  let t := lowered ([3] ++ u')
  let d := b+4+4-1
  have big : ∀ i ∈ [3] ++ u' ++ [b+4+4], 3 ≤ i := by
    simp only [List.mem_append,List.mem_singleton]
    rintro i ((rfl|m)|rfl) <;> first | omega | have := high i m;omega
  have lo : Low (t ++ [d]) := by
    have h : ∀ i ∈ u' ++ [b+4+4], 3 ≤ i := by intro i h;apply big;simp at h ⊢;tauto
    simpa [lowered,t,d] using low h
  have recov (i : Nat) (hi : 1 ≤ i) : add i (t ++ [d]) = add (i-1) ([3] ++ u' ++ [b+4+4]) := by
    simpa [lowered,t,d] using recover big hi
  have lp := peg_after left.stem (by simp [show A.values = _ from x]) z
    (by intro i h;have := k.high.1 i h;omega)
  have rp := peg_after right.stem (by simp [show F.values = _ from bf]) fe
    (by intro i h;have := k.high.2 i h;omega)
  have sl : Sprig U N (a+3) T.values.length (t ++ [d]) :=
    ⟨lp,by rw [recov _ (by omega)];exact un,lo,lp.place.1⟩
  have sr : Sprig E M (b+4) B.values.length (t ++ [d]) :=
    ⟨rp,by rw [recov _ (by omega)];simpa only [u',List.append_assoc] using em,lo,rp.place.1⟩
  obtain ⟨_,_,_,site⟩ := sr.inner gap
  refine ⟨C,pos,le,?_⟩
  intro m;rw [eqn]
  cases m with
  | zero => exact ⟨_,_,sl.drop.low,sl.drop.put,sr.drop.put,pa 0⟩
  | succ m =>
    obtain ⟨_,u,v,_⟩ := sl.copy sr (sr.site sl site) m
    exact ⟨_,_,u.low,u.put,v.put,pa _⟩

end ZeroY.IBMS.Seven.Deep
