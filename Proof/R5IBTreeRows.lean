import R5IBTreeLabel

/-! 将标签的试展开移入上下文，包含冻结方案与低行求和。 -/
namespace ZeroY.IBMS.Tree
open StrictPath
set_option autoImplicit false
variable {p x q : Expr} {a i j d r n h y : Nat} {F G : Freeze}

theorem pref_row (hp : p.values <+: x.values) (r : Nat) (hj : j < p.values.length) :
    V x r j = V p r j ∧ mountainParent x.values r j = mountainParent p.values r j := by
  induction r generalizing j with
  | zero =>
    have e (k : Nat) (hk : k < p.values.length) : V x 0 k = V p 0 k := by
      change x.values[k]?.getD 0 = p.values[k]?.getD 0
      obtain ⟨w,hw⟩ := hp
      rw [← hw,List.getElem?_append_left hk]
    exact ⟨e j hj,Forest.layerParent_congr_below (legal_layerAfter_rootInvariant x.legal 0).leftward
      (fun k hk => e k (by omega)) (fun _ _ => rfl)⟩
  | succ r ih =>
    have hl := hp.length_le
    have e (k : Nat) (hk : k < p.values.length) : V x (r+1) k = V p (r+1) k := by
      have ex := row_rec x r (show k < x.values.length by omega)
      have ep := row_rec p r hk
      rw [(ih hk).1,(ih hk).2,ep] at ex
      cases u : mountainParent p.values r k with
      | none => rw [u] at ex; exact Nat.add_right_cancel ex.symm
      | some l =>
        have := layerParent_some_lt u
        rw [u,Option.map_some,Option.map_some,(ih (by omega : l < p.values.length)).1] at ex
        exact Nat.add_right_cancel ex.symm
    refine ⟨e j hj,Forest.layerParent_congr_below (legal_layerAfter_rootInvariant x.legal (r+1)).leftward
      (fun k hk => e k (by omega)) ?_⟩
    intro k hk
    unfold mountainLayer
    rw [layerAfter_succ_next,layerAfter_succ_next]
    exact (ih (by omega : k < p.values.length)).2

def plusRow (a r : Nat) (l : Sequence) : Sequence := if r = 0 then l.map (· + a) else l

theorem put_layer (hp : Dock p a i) (hx : Put p (shift a q) x) (r : Nat) :
    (mountainLayer x.values r).values = (mountainLayer p.values r).values ++
      plusRow a r (mountainLayer q.values r).values := by
  cases r with
  | zero => exact hx
  | succ r =>
    have h (t : Expr) : (mountainLayer t.values (r+1)).values.length = t.values.length := by
      simp [mountainLayer,layerAfter_length]
    rw [plusRow,if_neg (by omega)]
    apply List.ext_getElem (by rw [List.length_append,h,h,h,put_len hx])
    intro k hk hk'
    suffices w : V x (r+1) k = ((mountainLayer p.values (r+1)).values ++
        (mountainLayer q.values (r+1)).values)[k]?.getD 0 by
      simpa only [V,List.getElem?_eq_getElem hk,List.getElem?_eq_getElem hk',Option.getD_some] using w
    rw [h,put_len hx] at hk
    rw [List.getElem?_append,h]
    split
    · exact (pref_row ⟨_,Eq.symm hx⟩ _ ‹_›).1
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p.values.length ≤ k)
      rw [(put_row hp hx (r+1) (by omega : l < q.values.length)).1,Nat.add_sub_cancel_left,
        if_neg (by omega),Nat.add_zero]; rfl

def Moves (n : Nat) (F G : Freeze) : Prop := ∀ r j, (r,n+j) ∈ G ↔ (r,j) ∈ F

private theorem move_map (u : Option Nat) {k : Nat} :
    (move n i r u).map (fun t => if t < n+y then t else t+k) =
    move n i r (u.map (fun t => if t < y then t else t+k)) := by
  cases u with
  | none =>
    simp only [move]
    split
    · rw [Option.map_some,if_pos (by omega)]; rfl
    · rfl
  | some d =>
    simp only [move,Option.map_some,Nat.add_lt_add_iff_left]
    split <;> simp [Nat.add_assoc]

private theorem block_pos {b : Nat} (hb : b ≤ j) (hy : y < b) :
    ∃ k l, l < b-y ∧ j = b+k*(b-y)+l := by
  refine ⟨(j-b)/(b-y),(j-b)%(b-y),Nat.mod_lt _ (by omega),?_⟩
  have h := Nat.div_add_mod (j-b) (b-y)
  rw [Nat.mul_comm] at h
  omega

theorem put_fparent (hp : Dock p a i) (hx : Put p (shift a q) x)
    (hs : expansionSite q.values = some (h,y)) (hf : Moves p.values.length F G) (r j : Nat) :
    frozenParent x G (p.values.length+y) r (p.values.length+j) =
      move p.values.length i r (frozenParent q F y r j) := by
  have hy := expansionSite_root_lt hs
  have hl := put_last hx (by omega)
  by_cases hj : j < q.values.length-1
  · rw [first_parent (put_site hp hx hs) _ _ (by omega),first_parent hs _ _ hj.le,
      (put_row hp hx r (by omega : j < q.values.length)).2]
  obtain ⟨k,l,hl',rfl⟩ := block_pos (Nat.le_of_not_gt hj) hy
  rw [← Nat.add_assoc,← Nat.add_assoc,← hl,frozenParent_at x G r _ k l _ (by rw [hl]; omega) hl',
    frozenParent_at q F r _ k l _ rfl hl']
  have e : (if l = 0 then x.values.length-1 else p.values.length+y+l) =
      p.values.length + (if l = 0 then q.values.length-1 else y+l) := by split <;> omega
  rw [e,(put_row hp hx r (by split <;> omega : (if l = 0 then q.values.length-1 else y+l) < q.values.length)).2,
    if_congr (hf _ _) rfl rfl]
  split <;> split <;> first | rfl | exact move_map _

theorem trial_left (hs : expansionSite q.values = some (h,y)) (F : Freeze) (r : Nat) :
    Forest.Leftward (frozenParent q F y r) := by
  intro j d he
  have hy := expansionSite_root_lt hs
  by_cases hj : j < q.values.length-1
  · rw [first_parent hs _ _ hj.le] at he; exact layerParent_some_lt he
  obtain ⟨k,l,hl,rfl⟩ := block_pos (Nat.le_of_not_gt hj) hy
  rw [frozenParent_at q F r _ k l _ rfl hl] at he
  split at he <;> split at he
  · have := layerParent_some_lt he; omega
  · obtain ⟨z,hz,eq⟩ := Option.map_eq_some_iff.mp he
    have := layerParent_some_lt hz
    split at eq <;> omega
  · have := layerParent_some_lt he; omega
  · obtain ⟨z,hz,eq⟩ := Option.map_eq_some_iff.mp he
    have := layerParent_some_lt hz
    rw [Nat.succ_mul] at eq
    split at eq <;> omega

private theorem put_sum {u : Sequence} {f g : ParentMap} (hp : Dock p a i)
    (hl : Forest.Leftward f) (hpre : sumRow g (mountainLayer p.values (r+1)).values = (mountainLayer p.values r).values)
    (hf : ∀ k, g (p.values.length+k) = move p.values.length i r (f k)) :
    sumRow g ((mountainLayer p.values (r+1)).values ++ u) =
      (mountainLayer p.values r).values ++ plusRow a r (sumRow f u) := by
  induction u using List.reverseRecOn with
  | nil => simpa [plusRow, sumRow] using hpre
  | append_singleton l t ih =>
    have plen : (mountainLayer p.values r).values.length = p.values.length := by simp [mountainLayer,layerAfter_length]
    have len : (plusRow a r (sumRow f l)).length = (sumRow f l).length := by unfold plusRow; split <;> simp
    rw [← List.append_assoc,sumRow_append_singleton,ih,sumRow_append_singleton,List.length_append,plen,len,hf]
    cases e : f (sumRow f l).length with
    | none =>
      by_cases z : r = 0
      · subst r
        rcases hp with hp|⟨rfl,rfl⟩
        · have hpi : (mountainLayer p.values 0).values[i]?.getD 0 = a := hp.2.1
          simp only [move,hp.1,and_self,↓reduceIte,plusRow,List.getElem?_append_left
            (show i < (mountainLayer p.values 0).values.length by rw [plen]; exact hp.1),hpi,
            List.map_append,List.map_cons,List.map_nil,List.append_assoc]
        · simp [move,plusRow]
      · simp [move,plusRow,z]
    | some d =>
      have hd := hl e
      simp only [move,List.getElem?_append_right (show (mountainLayer p.values r).values.length ≤ p.values.length+d by omega),
        plen,Nat.add_sub_cancel_left,plusRow]
      split <;> simp [List.getElem?_eq_getElem hd,Nat.add_assoc]

private theorem copy_row {u v : Sequence} (m : Nat) :
    copyMountainRow (u ++ plusRow a h v) (u.length+y) (u.length+j) m =
      u ++ plusRow a h (copyMountainRow v y j m) := by
  rw [copyMountainRow,copyMountainRow,List.take_add,List.take_left,List.drop_left,
    ← List.drop_drop,List.drop_left,Nat.add_sub_add_left]
  by_cases hh : h = 0
  · simp only [plusRow,hh,↓reduceIte,List.map_append,List.map_flatMap,List.map_take,
      List.map_drop,List.append_assoc]
  · simp [plusRow,hh]

theorem fparent_prefix (hx : Put p (shift a q) x) (hs : expansionSite q.values = some (h,y))
    (hp : Dock p a i) (G : Freeze) (r : Nat) (hj : j < p.values.length) :
    frozenParent x G (p.values.length+y) r j = mountainParent p.values r j := by
  have hl := put_len hx
  rw [first_parent (put_site hp hx hs) _ _ (by omega)]
  exact (pref_row ⟨_,Eq.symm hx⟩ r hj).2

theorem put_frow (hp : Dock p a i) (hx : Put p (shift a q) x)
    (hs : expansionSite q.values = some (h,y)) (hf : Moves p.values.length F G) (m : Nat) (hr : r ≤ h) :
    frozenRow x G h (p.values.length+y) m r = (mountainLayer p.values r).values ++
      plusRow a r (frozenRow q F h y m r) := by
  induction hr using Nat.decreasingInduction with
  | self =>
    have hy := expansionSite_root_lt hs
    rw [frozenRow_top,frozenRow_top,put_layer hp hx h,put_last hx (by omega)]
    have len : (mountainLayer p.values h).values.length = p.values.length := by simp [mountainLayer,layerAfter_length]
    rw [← len]; exact copy_row m
  | of_succ r hr ih =>
    have recRow (s : Expr) (E : Freeze) (b : Nat) : frozenRow s E h b m r =
        sumRow (frozenParent s E b r) (frozenRow s E h b m (r+1)) := by
      unfold frozenRow
      rw [List.drop_eq_getElem_cons (by simpa using hr : r < (List.range h).length),
        List.getElem_range,List.foldr_cons]
    rw [recRow x,recRow q,ih,plusRow,if_neg (by omega)]
    apply put_sum hp (trial_left hs F r) _ (put_fparent hp hx hs hf r)
    rw [sumRow_congr_parent_below (right:=mountainParent p.values r) _
      (fun k hk => fparent_prefix hx hs hp _ _ (by simpa [mountainLayer,layerAfter_length] using hk))]
    unfold mountainLayer
    rw [layerAfter_succ_next]
    exact legal_layerAfter_sumRow_nextLayer p.legal r

theorem put_frozen (hp : Dock p a i) (hx : Put p (shift a q) x)
    (hs : expansionSite q.values = some (h,y)) (hf : Moves p.values.length F G) (m : Nat) :
    Put p (shift a (frozen q F m)) (frozen x G m) := by
  unfold Put shift
  rw [frozen_at_site hs,frozen_at_site (put_site hp hx hs),put_frow hp hx hs hf _ (Nat.zero_le _)]
  rfl

theorem moves_empty (n : Nat) : Moves n ∅ ∅ := by simp [Moves]

theorem put_expand (hp : Dock p a i) (hx : Put p (shift a q) x)
    (hs : expansionSite q.values = some (h,y)) (m : Nat) :
    Put p (shift a (expandY q m)) (expandY x m) := by
  rw [← frozen_empty,← frozen_empty]
  exact put_frozen hp hx hs (moves_empty _) m

end ZeroY.IBMS.Tree
