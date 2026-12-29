import R5IBBranchCopy
import R5IBOrderFinal

/-! §16 不等宽祖先嵌入的非空普通路径模拟与全域秩界。 -/
namespace ZeroY.IBMS.Branch
open YesMetaZFC.BMS Relation
set_option autoImplicit false
variable {A B C D : Expr} {e : Nat → Nat}

private theorem simulate_last (inc : Embeds A B e) (pos : 0 < A.values.length)
    (last : B.values.length = e (A.values.length-1)+1) (m : Nat) :
    ∃ D, TransGen YStep D B ∧ Incl (expandY A m) D := by
  induction B using Normalization.step_wellFounded.transGen.induction with
  | h B ih =>
    have posB : 0 < B.values.length := by omega
    have h := embeds_iff.mp inc
    cases site : maximalParentRow (encode A).raw with
    | none =>
      refine ⟨expandY B 0,.single (R5IBOrder.ordinary_step posB 0),e,?_⟩
      rw [expandY_eq_take_of_no_site A m ((expansionSite_none_iff A).mpr site),
        expandY_zero,embeds_iff,encode_take,encode_take]
      apply h.take
      intro i hi _
      rw [last,Nat.add_sub_cancel]
      exact inc.mono hi (by omega)
    | some r =>
      obtain ⟨u⟩ := exists_expansionContext_of_maximalParentRow_eq_some site
      have la : A.values.length-1 = u.lastIndex := by rw [← encode_length A,u.array_length,Nat.add_sub_cancel]
      obtain ⟨v,lv,le⟩ := h.context u (by rw [encode_length,last,la])
      by_cases ok : u.maximalRow = v.maximalRow ∧ e u.parentColumn = v.parentColumn
      · refine ⟨expandY B m,.single (R5IBOrder.ordinary_step posB m),copied u v e,?_⟩
        rw [embeds_iff,encode_expandY,encode_expandY]
        exact h.aligned u v lv ok.1 ok.2 m
      · let T := (expandY B 1).take B.values.length
        have path : TransGen YStep T B :=
          R5IBOrder.path_after_step (yPath_take _ _) (R5IBOrder.ordinary_step posB 1)
        obtain ⟨g,len⟩ := h.adjust u v lv le ok
        have eq : encode T = matrixPrefix ((encode B).expand 1) (encode B).raw.length := by
          unfold T; rw [encode_take,encode_expandY,encode_length]
        have hT : Embeds A T e := by rw [embeds_iff,eq]; exact g
        have lt : T.values.length = B.values.length := by rw [← encode_length T,eq,len,encode_length]
        obtain ⟨D,hd,f⟩ := ih T path hT (lt.trans last)
        exact ⟨D,hd.trans path,f⟩

private theorem before (path : YExpansionPath B C) (st : TransGen YStep D C) : TransGen YStep D B := by
  induction path with
  | refl => exact st
  | @tail middle prior m ih =>
    apply ih
    by_cases eq : expandY middle m = middle
    · rw [eq] at st; exact st
    exact .tail st ⟨⟨m,rfl⟩,eq⟩

theorem simulate (inc : Incl A B) (pos : 0 < A.values.length) (m : Nat) :
    ∃ D, TransGen YStep D B ∧ Incl (expandY A m) D := by
  obtain ⟨e,h⟩ := inc
  let n := e (A.values.length-1)+1
  have lt : A.values.length-1 < A.values.length := by omega
  have hn : n ≤ B.values.length := h.bound lt
  have len : (B.take n).values.length = n := by simp [Expr.take,Nat.min_eq_left hn]
  have g : Embeds A (B.take n) e := by
    have t : A.take A.values.length = A := Expr.ext (List.take_length ..)
    have f := (embeds_iff.mp h).take (m:=A.values.length) (n:=n) (by
      intro i hi _
      unfold n
      rcases (show i ≤ A.values.length-1 by omega).eq_or_lt with eq|lt'
      · rw [eq]; omega
      · exact (h.mono lt' lt).trans (Nat.lt_succ_self _))
    rw [← encode_take,← encode_take,t] at f
    exact embeds_iff.mpr f
  obtain ⟨D,path,f⟩ := simulate_last g pos len m
  exact ⟨D,before (yPath_take B n) path,f⟩

theorem simulate_path (inc : Incl A B) (path : TransGen YStep C A) :
    ∃ D, TransGen YStep D B ∧ Incl C D := by
  induction path generalizing B with
  | single st =>
    have pos := R5IBOrder.step_pos st
    obtain ⟨⟨m,rfl⟩,_⟩ := st
    exact simulate inc pos m
  | tail _ st ih =>
    have pos := R5IBOrder.step_pos st
    obtain ⟨⟨m,rfl⟩,_⟩ := st
    obtain ⟨D,path,h⟩ := simulate inc pos m
    obtain ⟨E,next,g⟩ := ih h
    exact ⟨E,next.trans path,g⟩

theorem ordinary_rank_le (inc : Incl A D) : Normalization.rank A ≤ Normalization.rank D := by
  induction D using Normalization.step_wellFounded.transGen.induction generalizing A with
  | h D ih =>
    apply not_lt.mp
    intro lt
    rw [Normalization.rank_eq A,Ordinal.lt_iSup_iff] at lt
    obtain ⟨⟨C,st⟩,hc⟩ := lt
    obtain ⟨B,path,h⟩ := simulate_path inc (.single st)
    exact (not_le.mpr (lt_of_le_of_lt (ih B path h) (R5IBOrder.rank_lt_path path)))
      (Order.lt_succ_iff.mp hc)

/-- 无须任一侧标准。映射只在实际列号上要求严格递增且取值合法。 -/
theorem ranks (h : Embeds A D e) :
    rank A ≤ Normalization.rank A ∧ Normalization.rank A ≤ Normalization.rank D :=
  ⟨rank_le A,ordinary_rank_le ⟨e,h⟩⟩

/-- 原生矩阵两侧分别使用各自标准域的严格初段序型。 -/
theorem native {a d : ValidArray} (h : Graph a d e) (gi : iDomain a) (gb : Generated d) :
    iRank a ≤ bRank d := by
  obtain ⟨A,ga,rfl⟩ := (iEncodes _).mp gi
  obtain ⟨D,gd,rfl⟩ := (bEncodes _).mp gb
  rw [iRank_eq ga,bRank_eq gd]
  exact (rank_le A).trans (ranks (embeds_iff.mpr h)).2

end ZeroY.IBMS.Branch
