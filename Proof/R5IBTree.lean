import R5IBTreeCut
import R5IBLift

/-! 大边差普通展开的同步行值、真实父图与标签运送。 -/
namespace ZeroY.IBMS.Tree
open Lift Gap
set_option autoImplicit false
variable {p s X Y T U : Expr} {k : Nat} {R : Expr → Expr → Prop}

theorem wide_sync (hp : Base p) (hs : Base s) (front : Front R k 1 p s T U)
    (L : Put T [k] X) (H : Put U [k] Y) (wide : Wide k T) :
    ∃ h c d, 0 < h ∧ p.values.length ≤ c ∧ s.values.length ≤ d ∧
      Along X Y p.values.length s.values.length h c d ∧
      ∀ m, Sync (expandY X (m+1)) (expandY Y (m+1))
        (Copied X Y p.values.length s.values.length c d (m+1)) := by
  obtain ⟨h,c,d,lx,ly,pos,hc,hd,t⟩ := front_site hp hs front L H wide
  have e : Along X Y p.values.length s.values.length h c d := ⟨lx,ly,(front_tied hp hs front L H wide).1,t⟩
  exact ⟨h,c,d,pos,hc,hd,e,e.sync pos⟩

theorem copy_wide (hp : Base p) (hs : Base s) : CopyWide p s := by
  intro e l m t u x y zero _ front L H wide
  exact wide_pair hp hs front L H wide (zero.trans RankBridge.ordinary.rank_empty.symm) m

theorem local_steps (hp : Base p) (hs : Base s) : Local p s :=
  local_of_wide hp hs (copy_wide hp hs)

end ZeroY.IBMS.Tree
