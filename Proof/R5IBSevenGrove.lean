import R5IBSevenChunks

/-! 除去共同的首根 3，将非首列至少为 7 的配对与整棵树配对互换。 -/
namespace ZeroY.IBMS.Seven
open Tree Gap Lift Forest Price RankBridge More
set_option autoImplicit false
variable {A B D X Y U T p s E H V : Expr} {a d j k : Nat} {l r u : Sequence}

theorem nil_pair (g : Grove Match a d A B X Y) (e : X = A) : Y = B := by
  cases g with
  | nil => rfl
  | snoc _ _ _ prev h _ kids _ t _ _ =>
    obtain ⟨_,_,h₁,_⟩ := parts prev
    obtain ⟨_,_,h₂,_⟩ := parts kids
    exfalso; have := congrArg (fun x : Expr => x.values.length) e
    simp [show _ = _ from t,h₂,show _ = _ from h,h₁] at this

theorem raise_lo (g : Grove Match a d A B X Y) (e : Put A l X) (floor : ∀ j ∈ l, k ≤ j) :
    Grove Match a k A B X Y := by
  cases g with
  | nil => exact .nil
  | snoc gap _ root prev h f kids pr t s re =>
    refine .snoc gap (floor _ ?_) root prev h f kids pr t s re
    obtain ⟨_,_,h₁,_⟩ := parts prev
    obtain ⟨_,_,h₂,_⟩ := parts kids
    unfold Put at e h t
    rw [t,h₂,h,h₁] at e
    simp only [List.append_assoc,List.append_right_inj] at e
    rw [← e];simp

theorem root_parts (h : Put H ([3] ++ l) X) (g : Pair Match H s X Y) (floor : ∀ j ∈ l, 7 ≤ j) :
    ∃ A B, Put H [3] A ∧ Put s [3] B ∧ Grove Match 3 7 A B X Y := by
  cases g with
  | nil => simp [Put] at h
  | @snoc _ _ b _ _ t u a z w v q r X Y gap _ root prev L R kids pr el er reach =>
    obtain rfl : b = 3 := root rfl
    obtain ⟨l₀,_,ht,_,lo⟩ := parts prev
    obtain ⟨l₁,_,hw,_⟩ := parts kids
    unfold Put at h L el
    rw [el,hw,L,ht] at h
    simp only [List.append_assoc,List.append_right_inj] at h
    have ne : 3 ∉ l := fun e => by have := floor 3 e;omega
    have eq : l₀ = [] := by
      cases l₀ with
      | nil => rfl
      | cons d ds =>
        obtain ⟨_,m⟩ := List.cons.inj h
        change ds ++ ([3] ++ (l₁ ++ shift 3 q)) = l at m
        exact (ne (by rw [← m];simp)).elim
    subst l₀
    simp at ht h
    have eq' : q.values = [] := by
      by_contra nq
      obtain ⟨b,hb⟩ := shift_first 3 nq
      have := floor 4 (by rw [← h,hb];simp)
      omega
    have et := empty_right pr eq'
    obtain rfl : H = t := (Expr.ext ht).symm
    obtain rfl : s = u := (nil_pair prev rfl).symm
    obtain rfl : X = w := Expr.ext (by simp [el,shift,eq'])
    obtain rfl : Y = v := Expr.ext (by simp [show Y.values = _ from er,shift,et])
    have e : l₁ = l := by simpa [shift,eq'] using h
    subst l₁
    exact ⟨_,_,L,R,raise_lo kids hw floor⟩

theorem whole (a : Put H [3] A) (b : Put s [3] B) (g : Grove Match 3 d A B X Y) :
    Pair Match H s X Y := by
  exact .snoc le_rfl (Nat.zero_le _) (fun _ => rfl) .nil a b (lower g (Nat.zero_le _)) empty_pair
    (by simp [Put,shift,Expr.empty]) (by simp [Put,shift,Expr.empty]) (ordinary.path_prefix List.nil_prefix)

theorem last_forced {i : Nat} (e : X.values = u ++ [i]) (p : Put A l X)
    (hi : ∀ v ∈ l, i < v) : X = A := by
  by_cases z : l = []
  · exact Expr.ext (by simp [show X.values = _ from p,z])
  have hz := List.length_pos_iff.mpr z
  have le : X.values.length = u.length+1 := by simp [e]
  have le' : X.values.length = A.values.length+l.length := by simp [show X.values = _ from p]
  have r : X.values[u.length]?.getD 0 = i := by rw [e,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rw [show X.values = _ from p,List.getElem?_append_right (by omega),
    List.getElem?_eq_getElem (by omega),Option.getD_some] at r
  exact False.elim (ne_of_lt (hi _ (List.getElem_mem _)) r.symm)

theorem last_root (g : Grove Match 3 7 A B X Y) (e : Put T [7] X) (lA : A.values <+: T.values) :
    ∃ U, Put U [7] Y ∧ Grove Match 3 7 A B T U := by
  cases g with
  | nil =>
    have h := lA.length_le
    rw [show A.values = _ from e,List.length_append] at h;simp at h
  | @snoc _ _ b _ _ t u a z w v q r X Y gap bd root prev L R kids pr el er reach =>
    have ex := last_forced e el (fun _ h => bd.trans_lt (shift_gt h))
    have eq : q.values = [] := by
      have len := put_len el
      rw [ex] at len;exact List.length_eq_zero_iff.mp (by omega)
    have ey : Y = v := Expr.ext (by simp [show Y.values = _ from er,shift,empty_right pr eq])
    subst w v
    obtain ⟨_,_,gx,_,lo⟩ := parts kids
    have xeq := last_forced e gx (fun j h => by have := lo j h;omega)
    have yeq := nil_pair kids xeq
    subst a z
    have cut : t.values ++ [b] = T.values ++ [7] := (Eq.symm L).trans e
    have cn := congrArg List.reverse cut
    simp at cn
    obtain ⟨rfl,rfl⟩ : b=7 ∧ t=T := ⟨cn.1,Expr.ext cn.2⟩
    exact ⟨u,R,prev⟩

def moved (k : Nat) (l : Sequence) := head k ++ add 3 l

def Raised (k : Nat) (p s X Y : Expr) : Prop := ∃ l H E, Chunks l ∧ Put p l X ∧
  Base H ∧ Put H (moved k l) E ∧ Pair Match H s E Y

theorem Raised.opened (hk : 5 ≤ k) (c : Chunks l) (f : Put H (moved k l) E)
    (g : Pair Match H s E Y) :
    ∃ A B, Put H [3] A ∧ Put s [3] B ∧ Grove Match 3 7 A B E Y := by
  apply root_parts (l:=[k+3,k+5,k+3] ++ add 3 l) f g
  intro j hj
  rcases List.mem_append.mp hj with a|b
  · simp at a;omega
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp b
  have := c.high i hi;omega

theorem Raised.init (hs : Base s) (lo : Low l) (f : Put p ([4] ++ add 4 l) X)
    (h : Put s (head k ++ [7] ++ add 7 l) Y) (g : Pair Match s s Y Y) :
    Raised k p s X Y := by
  refine ⟨_,s,Y,Chunks.snoc .nil lo,f,hs,?_,g⟩
  simpa [Put,moved,add,List.map_map,Function.comp_def,Nat.add_assoc] using h

theorem Raised.base (hk : 5 ≤ k) (g : Raised k p s X Y) :
    ∃ r, Put s ([3] ++ r) Y ∧ ∀ c ∈ r, 7 ≤ c := by
  obtain ⟨_,_,_,c,_,_,f,g⟩ := g
  obtain ⟨_,_,_,b,kids⟩ := opened hk c f g
  obtain ⟨_,r,_,h,_,lo⟩ := paired_parts kids
  exact ⟨r,put_join b h,fun i e => (lo i e).1⟩

theorem Raised.bare_end (hk : 5 ≤ k) (c : Chunks l) (lo : Low r) (f : Put p (l ++ [4] ++ add 4 r) X)
    (v : Put H (moved k (l ++ [4] ++ add 4 r)) E) (bh : Base H) (g : Pair Match H s E Y)
    (emp : r = []) :
    ∃ T U, Put p l T ∧ Put T [4] X ∧ Put U [7] Y ∧ Raised k p s T U ∧
      ∃ A B V, Put H [3] A ∧ Put s [3] B ∧ Put H (moved k l) V ∧ Grove Match 3 7 A B V U := by
  obtain ⟨A,B,a,b,h⟩ := opened hk (.snoc c lo) v g
  subst r
  have e : Put H (moved k l ++ [7]) E := by simpa [Put,moved,add] using v
  obtain ⟨V,hv,ev⟩ := split_put e
  have pre : A.values <+: V.values := ⟨[k+3,k+5,k+3] ++ add 3 l,by
    rw [show A.values = _ from a,show V.values = _ from hv];simp [moved,head]⟩
  obtain ⟨U,hu,j⟩ := last_root h ev pre
  obtain ⟨T,ht,t⟩ := split_put (l:=l) (u:=[4]) (by simpa [Put,add] using f : Put p (l ++ [4]) X)
  exact ⟨T,U,ht,t,hu,⟨l,H,V,c,ht,bh,hv,whole a b j⟩,A,B,V,a,b,hv,j⟩

theorem replant (hk : 5 ≤ k) (hs : Base s) (c : Chunks l)
    (a : Put H [3] A) (b : Put s [3] B) (hv : Put H (moved k l) V) (j : Grove Match 3 7 A B V U)
    (bt : Base T) (e : Put T (moved k l ++ [7]) D) (r : Put U [7] Y) :
    ∃ w, Normalization.rank w ≤ Normalization.rank Y ∧ ∀ m, Pair Match T U (expandY D m) (expandY w m) := by
  obtain ⟨_,v,_,uv,_,hi⟩ := paired_parts j
  have su := put_join b uv
  have high : ∀ c ∈ v, 7 ≤ c := fun _ x => (hi _ x).1
  have bu := put_base hs su (by simp;intro i h;have := high i h;omega)
  obtain ⟨w,hw⟩ := emit U bu.1 ([3] ++ v ++ [7]) (by simp;rintro i (h|rfl);swap;decide;have := high i h;omega)
  refine ⟨w,rehang_bound hs su r hw high,?_⟩
  obtain ⟨x,tx,xd⟩ := split_put e
  obtain ⟨y,uy,yw⟩ := split_put hw
  obtain ⟨u',tu,ux⟩ := split_put (l:=[3]) (u:=[k+3,k+5,k+3] ++ add 3 l) tx
  obtain ⟨v',vv,vy⟩ := split_put uy
  have pre : U.values <+: v'.values := Put_pre vv
  have va : V.values = A.values ++ ([k+3,k+5,k+3] ++ add 3 l) := by
    simp [show V.values = _ from hv,show A.values = _ from a,moved,head]
  have g' := Lift.copy j va uv ux vy pre
  have F : Front Match 7 1 T U x y := .branch le_rfl (by simp) .nil tu vv (.tip (by decide) (by decide) g')
  have hw : Wide 7 x := by
    refine ⟨3,back_eq (u:=T.values) (v:=[k+3,k+5,k+3] ++ add 3 l)
      (by simp [show x.values = _ from tx,moved,head]) (by decide) ?_,by decide⟩
    intro i h
    rcases List.mem_append.mp h with t|t
    · simp at t;omega
    obtain ⟨j,q,rfl⟩ := List.mem_map.mp t
    have := c.high _ q;omega
  rintro (_|m)
  · rw [zero_put xd,zero_put yw];exact (F.cases_leaf empty_pair bt bu xd yw).1
  exact wide_pair bt bu F xd yw hw empty_pair m

theorem pay_bare (hk : 5 ≤ k) (hp : p.values = Gap.A k 2) (hs : Base s) (c : Chunks l)
    (f : Put p (l ++ [4]) X) (v : Put H (moved k (l ++ [4])) E)
    (bh : Base H) (g : Pair Match H s E Y) (gi : IGenerated X) :
    ∃ T U, Put T [4] X ∧ Put U [7] Y ∧ IGenerated T ∧ Raised k p s T U ∧
      Normalization.rank U < Normalization.rank Y ∧
      (rank T ≤ Normalization.rank U → rank X ≤ Normalization.rank Y) := by
  have lo : Low [] := by simp [Low]
  obtain ⟨T,U,ht,t,r,pr,A,B,V,a,b,hv,j⟩ := Raised.bare_end hk c lo
    (by simpa [add] using f : Put p (l ++ [4] ++ add 4 []) X)
    (by simpa [add] using v : Put H (moved k (l ++ [4] ++ add 4 [])) E) bh g rfl
  have igen : IGenerated T := by rw [← zero_put t,← I_zero];exact .expand gi _
  have lt := Normalization.rank_lt_step (expandY_step (s:=Y) (by simp [show Y.values = _ from r]) 0)
  rw [zero_put r] at lt
  refine ⟨T,U,t,r,igen,pr,lt,?_⟩
  intro cmp
  obtain ⟨D,e,eq⟩ := c.formula (by omega) hp ht t
  have h := c.base hp (by omega) ht
  have bt : Base T := ⟨h.1,fun _ p q => (by decide : 3 ≤ 4).trans (h.2 _ p q)⟩
  obtain ⟨w,le,pa⟩ := replant hk hs c a b hv j bt e r
  obtain ⟨r',su,flo⟩ := pr.base hk
  have bu := put_base hs su (by simp;intro i h;have := flo i h;omega)
  have pos : 0 < w.values.length := by
    by_contra! z
    have n := parts (pa 0)
    obtain ⟨_,_,_,e',_⟩ := n
    rw [expandY_zero] at e'
    have len := congrArg List.length e'
    have := bu.1
    simp only [Expr.take,List.length_take,List.length_append] at len;omega
  apply le_trans _ le
  apply by_positive
  intro m
  have pair := pa m
  rw [← eq] at pair
  exact lt_of_le_of_lt (Price.replace bt bu cmp (local_steps bt bu) (wide_copy bt bu) pair (.expand gi _))
    (Normalization.rank_lt_step (expandY_step pos m))

end ZeroY.IBMS.Seven
