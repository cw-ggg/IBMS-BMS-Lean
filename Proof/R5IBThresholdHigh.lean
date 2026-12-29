import R5IBSupportPath
import R5IBAscentDistance

/-! 同一条普通与 IBMS 下降路径上的两族共同标准式。 -/
namespace ZeroY.IBMS.Threshold
open RankBridge StrictPath Relation
set_option autoImplicit false
variable {x y : Expr} {t : Nat}

def Link (x y : Expr) : Prop := Common y ∧ TransGen IStep y x ∧ TransGen YStep y x

theorem Link.trans {z : Expr} (a : Link x y) (b : Link y z) : Link x z :=
  ⟨b.1,b.2.1.trans a.2.1,b.2.2.trans a.2.2⟩

def branch : Expr := ⟨[1,4,9,8],by simp [Legal]⟩
def tip : Expr := ⟨[1,4,9,7,12],by simp [Legal]⟩

theorem ten_two : (expandY ten 2).values = [1,4,9,16] := by decide +kernel

theorem fourth (val : y.values = [1,4,9,t]) (ht : 0 < t) (cap : t ≤ 16) : Link ten y := by
  have c : Common ten := common (k:=4) (t:=10) rfl le_rfl (by decide) le_rfl
  obtain ⟨g,p,q,_⟩ := descend (x:=ten) (p:=[1,4,9]) (c:=16) c
    (same_children (t:=10) rfl (by decide) le_rfl 2) (by rw [ten_two]; exact List.prefix_refl _)
    ht cap val (by intro e; rw [e] at val;exact (by decide : (3:Nat) ≠ 4) (congrArg List.length val))
  exact ⟨g,p,q⟩

theorem branch_step : expandY branch 1 = tip := by apply Expr.ext;decide +kernel

theorem branch_ordinary (m : Nat) : I branch m = expandY branch m := by
  apply I_eq_of_site_le_one
  intro h y e
  rw [show expansionSite branch.values = some (1,1) by decide +kernel] at e
  exact (Prod.mk.inj (Option.some.inj e)).1.ge

theorem tip_ordinary (m : Nat) : I tip m = expandY tip m := by
  apply I_eq_of_no_candidate
  rintro r j ⟨h,y,e,hr,lt,lo,hi,p,ne⟩
  rw [show expansionSite tip.values = some (2,0) by decide +kernel] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
  change j < 4 at hi
  obtain rfl : r = 1 := by omega
  have a : Forest.Ancestor (mountainParent tip.values 0) 4 3 := .single (by decide +kernel)
  change ¬ Forest.Ancestor (mountainParent tip.values 0) 4 j at ne
  rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl|rfl|rfl
  · exact ne (a.tail (by decide +kernel))
  · exact (by decide +kernel : mountainParent tip.values 1 2 ≠ some 0) p
  · exact ne a

theorem fifth (val : y.values = [1,4,9,7,t]) (ht : 0 < t) (cap : t ≤ 12) : Link branch y := by
  have e : expandY branch 1 = tip := branch_step
  have pre : [1,4,9,7] ++ [12] <+: (expandY branch 2).values := by
    have p := ordinary_prefix branch (Nat.le_succ 1)
    rwa [e] at p
  obtain ⟨g,p,q,_⟩ := descend (p:=[1,4,9,7]) (c:=12) (fourth (y:=branch) (t:=8) rfl
    (by decide) (by decide)).1 (branch_ordinary 2) pre ht cap val
    (by intro eq;rw [eq] at val;exact (by decide : (4:Nat) ≠ 5) (congrArg List.length val))
  exact ⟨g,p,q⟩

theorem tip_path : Link ten tip :=
  (fourth (y:=branch) (t:=8) rfl (by decide) (by decide)).trans
    (fifth (y:=tip) (t:=12) rfl (by decide) le_rfl)

theorem descendants (m : Nat) : Link ten (expandY tip m) := by
  refine tip_path.trans ⟨⟨?_,YGenerated.expand tip_path.1.2 m⟩,?_,
    .single (expandY_step (by decide : 0 < tip.values.length) m)⟩
  · rw [← tip_ordinary]
    exact IGenerated.expand tip_path.1.1 m
  exact .single ⟨⟨m,tip_ordinary _⟩,(expandY_step (by decide : 0 < tip.values.length) m).2⟩

end ZeroY.IBMS.Threshold
