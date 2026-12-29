import R5IBSupport

/-! 共同标准式上的两条下降路径和相应的普通严格秩界。 -/
namespace ZeroY.IBMS.Threshold
open RankBridge StrictPath Relation
set_option autoImplicit false

variable {x y : Expr} {t : Nat}

def Common (x : Expr) := IGenerated x ∧ YGenerated x

theorem chain_below : Common chain ∧ Normalization.rank chain < Normalization.rank eight := by
  obtain ⟨i,b⟩ := common (s:=eight) (k:=4) (t:=8) rfl le_rfl (by decide) (by decide)
  have gi := IGenerated.expand i 2
  rw [same_children (s:=eight) (t:=8) rfl (by decide) (by decide),chain_step] at gi
  exact ⟨⟨gi,chain_step ▸ YGenerated.expand b 2⟩,
    Normalization.rank_lt_step (chain_step ▸ R5IBOrder.ordinary_step (B:=eight) (by decide) 2)⟩

private theorem below {p : Sequence} {c : Nat} {E : Expr → Nat → Expr}
    (L : Laws E) (H : Two E) (e : E x 2 = expandY x 2)
    (pre : p ++ [c] <+: (expandY x 2).values)
    (ht : 0 < t) (cap : t ≤ c) (val : y.values = p ++ [t]) : Path E y x := by
  have h : Below E x (expandY x 2).values := ⟨E x 2,by rw [e],path_expand E x 2⟩
  obtain ⟨z,f,g⟩ := (h.prefix L pre).lower L H ht cap
  rwa [← show z = y from Expr.ext (f.trans val.symm)]

theorem descend {p : Sequence} {c : Nat} (g : Common x) (e : I x 2 = expandY x 2)
    (pre : p ++ [c] <+: (expandY x 2).values) (ht : 0 < t) (cap : t ≤ c)
    (val : y.values = p ++ [t]) (ne : y ≠ x) :
    Common y ∧ TransGen IStep y x ∧ TransGen YStep y x ∧ Normalization.rank y < Normalization.rank x := by
  have a := below laws improved_two e pre ht cap val
  have b := below ordinary ordinary_two rfl pre ht cap val
  obtain ⟨k,i⟩ := (generated_iff x).mp g.1
  obtain ⟨l,j⟩ := (ordinary_domain x).mp g.2
  have s : TransGen YStep y x := (path_cases b).resolve_left ne
  exact ⟨⟨(generated_iff y).mpr ⟨k,a.trans i⟩,(ordinary_domain y).mpr ⟨l,b.trans j⟩⟩,
    (path_cases a).resolve_left ne,s,R5IBOrder.rank_lt_path s⟩

theorem below_seven (val : y.values = [1,4,6,10,13,t]) (ht : 0 < t) (cap : t ≤ 18) :
    Common y ∧ TransGen IStep y seven ∧ TransGen YStep y seven ∧
      Normalization.rank y < Normalization.rank seven := by
  refine descend (p:=[1,4,6,10,13]) (c:=18) ?_ ?_ ?_ ht cap val ?_
  · exact common (k:=4) (t:=7) rfl le_rfl (by decide) (by decide)
  · exact same_children (t:=7) rfl le_rfl (by decide) 2
  · rw [seven_two]; exact List.prefix_refl _
  · intro eq
    have len := congrArg List.length val
    rw [eq] at len
    exact (by decide : (3 : Nat) ≠ 6) len

theorem below_eight (val : y.values = [1,4,7,9,13,17,20,t]) (ht : 0 < t) (cap : t ≤ 25) :
    Common y ∧ TransGen IStep y chain ∧ TransGen YStep y chain ∧
      Normalization.rank y < Normalization.rank chain ∧ Normalization.rank chain < Normalization.rank eight := by
  have p : [1,4,7,9,13,17,20] ++ [25] <+: (expandY chain 2).values := ⟨[30],chain_two.symm⟩
  have ne : y ≠ chain := by
    intro eq
    have len := congrArg List.length val
    rw [eq] at len
    exact (by decide : (4 : Nat) ≠ 8) len
  obtain ⟨g,i,b,r⟩ := descend chain_below.1 (chain_ordinary 2) p ht cap val ne
  exact ⟨g,i,b,r,chain_below.2⟩

end ZeroY.IBMS.Threshold
