import R5IBLiftFront

/-! §3 普通来源的路径搬运。仅保留可见大边差的同参数普通复制条件。 -/
namespace ZeroY.IBMS.Lift
open Tree RankBridge Relation
set_option autoImplicit false

variable {a b m N : Nat} {p s x y u v w z q t X Y T U : Expr} {e : PriceFn}

/-- 任一严格较小的序数都可以由一个末值 1 的后裔删尾实现。 -/
theorem before_one {o : Ordinal.{0}} (lt : o < Normalization.rank t) :
    ∃ v, Down v t ∧ v.values = (expandY v 0).values ++ [1] ∧ o = Normalization.rank (expandY v 0) := by
  obtain ⟨v,path,eq⟩ := Price.at_rank (Order.succ_le_iff.mpr lt)
  have big : o < Normalization.rank v := by rw [eq]; exact Order.lt_succ _
  have hv : v.values ≠ [] := by
    intro em
    rw [show v = Expr.empty from Expr.ext em,show Normalization.rank Expr.empty = 0 from ordinary.rank_empty] at big
    exact (not_lt.mpr zero_le) big
  rw [Normalization.rank_eq,Ordinal.lt_iSup_iff] at big
  obtain ⟨⟨w,⟨m,rfl⟩,_⟩,hm⟩ := big
  have ge : o ≤ Normalization.rank (expandY v m) := Order.lt_succ_iff.mp hm
  have le (n : Nat) : Normalization.rank (expandY v n) ≤ o := Order.lt_succ_iff.mp
    ((Normalization.rank_lt_step (expandY_step (List.length_pos_iff.mpr hv) n)).trans_eq eq)
  cases hs : expansionSite v.values with
  | none =>
    rw [expandY_eq_take_of_no_site v m hs,← expandY_zero] at ge
    exact ⟨v,path,Price.no_site_end hs (List.length_pos_iff.mpr hv),le_antisymm ge (le 0)⟩
  | some pair =>
    obtain ⟨h,j⟩ := pair
    exact False.elim (not_lt.mpr ((le (m+1)).trans ge) (rank_step hs m))

theorem move_label (fair : Fair e X m) (gap : a+2 ≤ b) (root : a = 1 → b = 3)
    (prev : Grove (Priced e) a b p s x y) (left : Put x [b] u) (right : Put y [b] v)
    (kids : Grove (Priced e) b 0 u v w z) (pr : Priced e q t) (el : Put w (shift b q) X)
    (er : Put z (shift b t) Y) (reach : Down t Y) (ne : q.values ≠ []) :
    ∃ Z, Grove (Priced e) a 0 p s (expandY X m) Z ∧ TransGen YStep Z Y := by
  obtain ⟨l,r,hw,hz,hl,hr⟩ := Price.paired_parts kids
  obtain ⟨i,hi⟩ := Price.marked left hw hl
  obtain ⟨j,hj⟩ := Price.marked right hz hr
  have hn := List.length_pos_iff.mpr ne
  have lt := (fair el ne).trans_eq pr
  cases he : expansionSite q.values with
  | some pair =>
    obtain ⟨h,c⟩ := pair
    obtain ⟨v',pv,ev⟩ := Price.at_rank lt.le
    obtain ⟨Z,hZ⟩ := put_exists ⟨j,hj⟩ v'
    have re := lift_reach ⟨j,hj⟩ er hZ pv reach
    refine ⟨Z,.snoc gap (Nat.zero_le _) root prev left right kids ev.symm
      (put_expand (.inl hi : Dock w b i) el he m) hZ re,?_⟩
    have dec := Price.dock_lt (.inl hj) er hZ pv (ev.trans_lt lt)
    exact (path_cases (lift_down ⟨j,hj⟩ er hZ pv)).resolve_left
      (fun he => ne_of_lt dec (congrArg Normalization.rank he))
  | none =>
    rw [expandY_eq_take_of_no_site q m he,← expandY_zero] at lt
    obtain ⟨t',pt,et,eq⟩ := before_one lt
    obtain ⟨Y',eY⟩ := put_exists ⟨j,hj⟩ t'
    have nt : 0 < t'.values.length := by rw [et]; simp
    have ny : 0 < Y'.values.length := by rw [put_len eY]; omega
    have ea := (Price.repeat_data left hw hl el (Price.no_site_end he hn) m).1
    have eb := (Price.repeat_data right hz hr eY et m).1
    have ef := put_zero eY (List.length_pos_iff.mp nt)
    have re := lift_reach ⟨j,hj⟩ er ef ((path_expand _ _ 0).trans pt) reach
    have g := repeat_node gap root prev left right kids eq (put_zero el ne) ef re hw hz ea eb
    exact ⟨_,lower g (Nat.zero_le _),
      TransGen.head' (expandY_step ny m) (lift_down ⟨j,hj⟩ er eY pt)⟩

/-- 右侧 V₀ 开始的严格同胞链可供任意有限个后继位置。 -/
theorem room_bound (room : Room a U Y) (n : Nat) :
    Normalization.rank (expandY Y 0) + n ≤ Normalization.rank (expandY Y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 < U.values.length := by obtain ⟨i,h⟩ := room.1; exact Nat.zero_lt_of_lt h.1
    have lt : (expandY Y n).values.length < (expandY Y (n+1)).values.length := by
      rw [put_len (room.2 n).1]; omega
    have ne : expandY Y n ≠ expandY Y (n+1) := fun eq => ne_of_lt lt
      (congrArg (fun v : Expr => v.values.length) eq)
    have d := ordinary.rank_lt_path ((path_cases (ordinary.path_prefix
      (ordinary_prefix Y (Nat.le_succ n)))).resolve_left ne)
    rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (lt_of_le_of_lt ih d)

theorem move_two (cap : ∀ q, e q ≤ Normalization.rank (expandY Y 0) + N)
    (room : Room a U Y) (ny : 0 < Y.values.length) (q : Expr) :
    ∃ t Z, Priced e q t ∧ Put U (shift a t) Z ∧ Down t Z ∧ TransGen YStep Z Y := by
  have high := (cap q).trans (room_bound room N)
  obtain ⟨t,path,eq⟩ := Price.at_rank high
  obtain ⟨Z,z⟩ := put_exists room.1 t
  have big := (room.2 N).1
  have prior : Down (expandY Y N) (expandY Y (N+1)) :=
    ordinary.path_prefix (ordinary_prefix _ (Nat.le_succ _))
  have down := lift_down room.1 big z path
  exact ⟨t,Z,eq.symm,z,lift_reach room.1 big z path prior,TransGen.tail' down (expandY_step ny (N+1))⟩

def CopyWide (p s : Expr) : Prop := ∀ {e : PriceFn} {k m : Nat} {T U X Y : Expr},
  e Expr.empty = 0 → (∀ q, e q = 0 → q = Expr.empty) → Front (Priced e) k 1 p s T U →
  Put T [k] X → Put U [k] Y → Wide k T →
  Pair (Priced e) p s (expandY X (m+1)) (expandY Y (m+1))

theorem drop_leaf {k : Nat} (left : Put T [k] X) : expandY X 0 = T := by
  apply Expr.ext
  rw [expandY_zero]; change X.values.take _ = _
  unfold Put at left
  simp [left]

theorem local_of_wide (hp : Base p) (hs : Base s) (wide : CopyWide p s) : Local p s := by
  intro e X Y m N zero pos cap fair pair ne root
  have empty : Priced e Expr.empty Expr.empty := zero.trans ordinary.rank_empty.symm
  rcases Price.front_case X Y m (C := TransGen YStep) empty (fun _ _ h => h.empty zero)
    (fun gap => move_label fair gap) pair with ⟨eq,_⟩ | done | ⟨k,T,U,f,left,right⟩
  · exact (ne eq).elim
  · exact done
  have ny : 0 < Y.values.length := by unfold Put at right; simp [right]
  obtain ⟨trim,_,_,branches⟩ := f.cases_leaf empty hp hs left right
  have drop : expandY X m = expandY X 0 →
      ∃ Z, Pair (Priced e) p s (expandY X m) Z ∧ TransGen YStep Z Y := by
    intro eq
    rw [eq,drop_leaf left]
    refine ⟨U,trim,?_⟩
    rw [← drop_leaf right]
    exact .single (expandY_step ny 0)
  cases m with
  | zero => exact drop rfl
  | succ m =>
    rcases branches with rfl | large | ⟨b,_,_,l,r,add⟩
    · exact drop (root _ left)
    · exact ⟨_,wide zero pos f left right large,.single (expandY_step ny _)⟩
    obtain ⟨t,Z,price,put,reach,dec⟩ := move_two cap r ny (expandY X m)
    exact ⟨Z,add price (l.2 m).1 put reach,dec⟩

/-- 正参数实际冻结的非平凡性由真实长度给出。目标右侧只需正确替换标签。 -/
theorem source_path {D E : Expr} {k : Nat} (hp : Base p) (hs : Base s) (wide : CopyWide p s)
    (front : Front Match k 1 p s T U) (left : Put T [k] X) (right : Put U [k] Y)
    (out : Pair (Old U) p s D E) (pref : T.values <+: D.values)
    (long : T.values.length < D.values.length) (path : TransGen YStep D X) : TransGen YStep E Y := by
  apply transport hp front left right _ out (local_of_wide hp hs wide) path
  refine ⟨lt_of_le_of_ne (prefix_values_le pref) (fun eq => ne_of_lt long (congrArg List.length eq)),?_⟩
  obtain ⟨l,_,hl,_,hi⟩ := parts out
  have bd := base_more hp hl (by
    intro c hc
    exact (hi c hc).2)
  obtain ⟨_,_,ht,_⟩ := front.parts'
  intro i hi len
  exact bd.2 _ (by have := hp.1; rw [ht,List.length_append] at hi; omega) len


/-- 直接使用来源检查及贪心证书。右侧无需对冻结方案作选择或验证。 -/
theorem frozen_source {F : Freeze} {h j k : Nat} {E : Expr}
    (hp : Base p) (hs : Base s) (wide : CopyWide p s)
    (front : Front Match k 1 p s T U) (left : Put T [k] X) (right : Put U [k] Y)
    (site : expansionSite X.values = some (h,j)) (verify : VerifySource X F h j)
    (path : OrdinarySourcePath X (source X F j))
    (out : Pair (Old U) p s (frozen X F (m+1)) E) : OrdinarySourcePath Y E := by
  have pos : 0 < (source X F j).values.length := by rw [source_length site]; omega
  have strict : TransGen YStep (frozen X F (m+1)) X := by
    rw [verify.identity site]
    exact .trans (.single (expandY_step pos m)) path.strict
  have pref := frozen_prefix X F (Nat.zero_le (m+1))
  change (expandY X 0).values <+: _ at pref
  rw [drop_leaf left] at pref
  apply (StrictPath.greedy_iff_strict Y E).mpr
  apply source_path hp hs wide front left right out pref _ strict
  have hy := expansionSite_root_lt site
  unfold Put at left
  have len : X.values.length-1 = T.values.length := by simp [left]
  rw [frozen_at_site site,frozenRow_length site,Nat.succ_mul]; omega

end ZeroY.IBMS.Lift
