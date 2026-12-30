import R5IBSevenReplay
import R5IBAscent

/-! 在普通下降路径上挂入一个固定标签 (1,k,k+1,k,4,7)。 -/
namespace ZeroY.IBMS.Seven
open Tree Price RankBridge More StrictPath Lift Relation
set_option autoImplicit false
variable {D T U X Y : Expr} {k : Nat}

def code (k : Nat) := [1,k,k+1,k]
def tag (k : Nat) := code k ++ [4,7]
def tagged (k : Nat) := [1,k,k+1,k,5,4,5,k+4,k+5,k+4,8,11]
def short (k : Nat) := [1,k,k+1,k,4,5,k+4,k+5,k+4,8,11]
def middle (k : Nat) := [1,k,k+2]

theorem below_tag (hk : 5 ≤ k) (h : D.values = middle k) :
    Below expandY D (tagged k) := by
  let p := D.take 2
  let q := D.take 1
  have he : p.values = [1,k] := by change D.values.take 2 = _;rw [h];rfl
  have hq : q.values = [1] := by change D.values.take 1 = _;rw [h];rfl
  have f : Put q [k] p := by rw [Put,hq,he];rfl
  have g : Put p [k+2] D := by rw [Put,h,he];rfl
  have bq : Base q := by change High q.values 3;rw [hq];exact high_cons (by simp) rfl
  have sk : Stem p k q.values.length := by
    refine ⟨put_base bq f (by simp;omega),by omega,put_at_node f,.inr (by simp [show p.values = _ from f]),?_⟩
    intro z pre
    have lj := (put_at_node f).1.trans_le pre.length_le
    have val := head_val f pre
    have pa : Gap.P z.values 0 q.values.length = some 0 := by
      apply bottom_parent (a:=z) bq.1
      · change Gap.V z.values 0 0 < Gap.V z.values 0 _
        rw [val,show Gap.V z.values 0 0 = 1 from V_zero z 0 (by omega)];omega
      intro j lo hi;rw [hq] at hi;simp at hi;omega
    refine ⟨.inr (.single pa),?_⟩
    rintro j (rfl|anc)
    · exact .inr (by change 2 ≤ V z 1 _;rw [(root_column lj pa val (by omega : 1+2 ≤ k)).1];omega)
    exact .inl (Gap.root_only pa anc)
  have ro := sk.room (l:=[]) (by simp) (by simp) g
  have a : Below expandY D ([1,k,k+1] ++ [k+k]) := by
    have hp := (ro.2 0).1
    rw [zero_put g] at hp
    exact ⟨expandY D 1,by rw [show (expandY D 1).values = _ from hp,shift,he];simp [Nat.add_comm 1],path_expand _ _ _⟩
  have c : Below expandY D ([1] ++ [k] ++ [k+1] ++ [k+1]) :=
    a.lower ordinary ordinary_two (by omega) (by omega)
  have d : Below expandY D (code k ++ [k+1]) := again ordinary_agrees c (by simp) 1
  obtain ⟨r,hr,dr⟩ := (d.lower ordinary ordinary_two (by decide : 0 < 6) (by omega)).pair ordinary ordinary_two
      (by decide : 0 < 5) (by decide : 5 ≤ 5) (by decide)
  have hc : High (code k) 5 := high_cons (l:=[k,k+1,k]) (by simp;omega) rfl
  have hc' : High (code k ++ [5]) 5 := high_cons (l:=[k,k+1,k,5]) (by simp;omega) rfl
  have b : Below expandY r ((code k ++ [5]) ++ [4] ++ [k+5]) :=
    Next.up_five ordinary ordinary_two hk .refl (by simpa using hr) (by simp [code]) hc' rfl
  obtain ⟨x,hx,px⟩ := b.lower ordinary ordinary_two (by decide : 0 < 6) (by omega)
  obtain ⟨u,hu,v⟩ := split_put (p:=x.take 6) (l:=[]) (u:=[6]) (x:=x)
    (by rw [Put]; change x.values = x.values.take 6 ++ _; rw [hx]; rfl)
  have eu : u.values = code k ++ [5] ++ [4] := by
    rw [show u.values = _ from hu,List.append_nil];change x.values.take 6 = _;rw [hx];rfl
  let w := u.take 5
  have ew : w.values = code k ++ [5] := by change u.values.take 5 = _;rw [eu];rfl
  have ew' : Put w [4] u := by rw [Put,eu,ew]
  have ro' := six_room (show High w.values 4 by rw [ew];exact high_cons (l:=[k,k+1,k,5]) (by simp;omega) rfl) ew' v
  have low : Below expandY w (code k ++ [4] ++ [k+5]) :=
    Next.up_five ordinary ordinary_two hk .refl ew (by simp [code]) hc rfl
  obtain ⟨t,et,pt⟩ := low.lower ordinary ordinary_two (by decide : 0 < 7) (by omega)
  obtain ⟨z,hz⟩ := put_exists ro'.1 t
  have pc := (ro'.2 0).1
  rw [zero_put v] at pc
  have pz := lift_down ro'.1 pc hz (pt.trans (ordinary.path_prefix (Put_pre ew')))
  exact ⟨z,by rw [show z.values = _ from hz,eu,shift,et];rfl,
    pz.trans ((path_expand _ _ _).trans (px.trans dr))⟩

def skip (i : Nat) := if i < 4 then i else i+1

set_option maxHeartbeats 1000000 in
theorem skip_graph (hk : 5 ≤ k) (a : X.values = short k) (b : Y.values = tagged k) :
    Branch.Embeds X Y skip := by
  have la : X.values.length = 11 := by rw [a];rfl
  have lb : Y.values.length = 12 := by rw [b];rfl
  have cols : Branch.Columns X.values.length Y.values.length skip := by
    constructor
    · intro i hi; unfold skip; split <;> omega
    intro i j ij hi; unfold skip; split_ifs <;> omega
  have s : Sync X Y (fun i j => i < X.values.length ∧ j = skip i) := by
    refine ⟨fun _ _ e => ⟨e.1,e.2 ▸ cols.bound e.1⟩,?_,?_⟩
    · rintro i j ⟨hi,rfl⟩
      rw [a,b]
      rw [la] at hi
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    rintro i j ⟨hi,rfl⟩
    rw [la] at hi
    have go (i j : Nat) (lt : j < i) (hi : i < 11)
        (sm : (short k)[j]?.getD 0 < (short k)[i]?.getD 0)
        (lo : ∀ v, j < v → v < i → (short k)[i]?.getD 0 ≤ (short k)[v]?.getD 0)
        (lo' : ∀ v, skip j < v → v < skip i → (tagged k)[skip i]?.getD 0 ≤ (tagged k)[v]?.getD 0)
        (sm' : (tagged k)[skip j]?.getD 0 < (tagged k)[skip i]?.getD 0) :
        ∃ u v, Gap.P X.values 0 i = some u ∧ Gap.P Y.values 0 (skip i) = some v ∧
          u < X.values.length ∧ v = skip u := by
      rw [a,b]
      exact ⟨_,_,Gap.initial lt sm lo,Gap.initial (cols.mono lt (by omega)) sm' lo',by rw [short];simp;omega,rfl⟩
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨mountainParent_zero ..,mountainParent_zero ..⟩
    · right; apply go 1 0 (by decide) (by decide) (by simp [short];try omega) _ _ (by simp [tagged,skip];try omega)
      · intro v vl vu; change 0 < v at vl; change v < 1 at vu
        omega
      · intro v vl vu; change 0 < v at vl; change v < 1 at vu
        omega
    · right; apply go 2 1 (by decide) (by decide) (by simp [short];try omega) _ _ (by simp [tagged,skip];try omega)
      · intro v vl vu; change 1 < v at vl; change v < 2 at vu
        omega
      · intro v vl vu; change 1 < v at vl; change v < 2 at vu
        omega
    · right; apply go 3 0 (by decide) (by decide) (by simp [short];try omega) _ _ (by simp [tagged,skip];try omega)
      · intro v vl vu; change 0 < v at vl; change v < 3 at vu
        rcases (show v=1 ∨ v=2 by omega) with rfl|rfl <;> simp [short]
      · intro v vl vu; change 0 < v at vl; change v < 3 at vu
        rcases (show v=1 ∨ v=2 by omega) with rfl|rfl <;> simp [tagged,skip]
    · right; apply go 4 0 (by decide) (by decide) (by simp [short];try omega) _ _ (by simp [tagged,skip];try omega)
      · intro v vl vu; change 0 < v at vl; change v < 4 at vu
        rcases (show v=1 ∨ v=2 ∨ v=3 by omega) with rfl|rfl|rfl <;> simp [short] <;> omega
      · intro v vl vu; change 0 < v at vl; change v < 5 at vu
        rcases (show v=1 ∨ v=2 ∨ v=3 ∨ v=4 by omega) with rfl|rfl|rfl|rfl <;> simp [tagged,skip] <;> omega
    · right; apply go 5 4 (by decide) (by decide) (by simp [short];try omega) _ _ (by simp [tagged,skip];try omega)
      · intro v vl vu; change 4 < v at vl; change v < 5 at vu
        omega
      · intro v vl vu; change 5 < v at vl; change v < 6 at vu
        omega
    · right; apply go 6 5 (by decide) (by decide) (by simp [short];try omega) _ _ (by simp [tagged,skip];try omega)
      · intro v vl vu; change 5 < v at vl; change v < 6 at vu
        omega
      · intro v vl vu; change 6 < v at vl; change v < 7 at vu
        omega
    · right; apply go 7 6 (by decide) (by decide) (by simp [short];try omega) _ _ (by simp [tagged,skip];try omega)
      · intro v vl vu; change 6 < v at vl; change v < 7 at vu
        omega
      · intro v vl vu; change 7 < v at vl; change v < 8 at vu
        omega
    · right; apply go 8 5 (by decide) (by decide) (by simp [short];try omega) _ _ (by simp [tagged,skip];try omega)
      · intro v vl vu; change 5 < v at vl; change v < 8 at vu
        rcases (show v=6 ∨ v=7 by omega) with rfl|rfl <;> simp [short]
      · intro v vl vu; change 6 < v at vl; change v < 9 at vu
        rcases (show v=7 ∨ v=8 by omega) with rfl|rfl <;> simp [tagged,skip]
    · right; apply go 9 5 (by decide) (by decide) (by simp [short];try omega) _ _ (by simp [tagged,skip];try omega)
      · intro v vl vu; change 5 < v at vl; change v < 9 at vu
        rcases (show v=6 ∨ v=7 ∨ v=8 by omega) with rfl|rfl|rfl <;> simp [short] <;> omega
      · intro v vl vu; change 6 < v at vl; change v < 10 at vu
        rcases (show v=7 ∨ v=8 ∨ v=9 by omega) with rfl|rfl|rfl <;> simp [tagged,skip] <;> omega
    · right; apply go 10 9 (by decide) (by decide) (by simp [short];try omega) _ _ (by simp [tagged,skip];try omega)
      · intro v vl vu; change 9 < v at vl; change v < 10 at vu
        omega
      · intro v vl vu; change 10 < v at vl; change v < 11 at vu
        omega
  refine ⟨cols,?_⟩
  intro r i j p
  have hi := target_lt p
  obtain ⟨v,anc,_,rfl⟩ := (s.rows r).2.anc (show i < X.values.length ∧ skip i = skip i from ⟨hi,rfl⟩) (.single p)
  exact anc

open Branch Forest

def sevenTarget (k : Nat) := head k ++ [7] ++ reachList 9 k

theorem middle_L (hk : 5 ≤ k) (h : D.values = middle k) : L D = entry k := by
  have p0 : parentDepth (Gap.P D.values 0) 0 = 0 := parentDepth_none (mountainParent_zero _ _)
  have p1 : Gap.P D.values 0 1 = some 0 := Gap.initial (by decide) (by rw [h];simp [middle];omega) (by intros;omega)
  have p2 : Gap.P D.values 0 2 = some 1 := Gap.initial (by decide) (by rw [h];simp [middle]) (by intros;omega)
  rw [L,show D.values.length = 3 by rw [h];rfl,show List.range 3 = [0,1,2] by rfl]
  simp only [List.map_cons,List.map_nil,parentDepth_some (Gap.left _ _) p2,parentDepth_some (Gap.left _ _) p1,
    p0];rw [h];rfl

set_option maxHeartbeats 500000 in
theorem short_L (hk : 5 ≤ k) (h : X.values = short k) : L X = sevenTarget k := by
  have p0 : parentDepth (Gap.P X.values 0) 0 = 0 := parentDepth_none (mountainParent_zero _ _)
  have p1 : Gap.P X.values 0 1 = some 0 := by
    apply Gap.initial (by decide) (by rw [h];simp [short];omega)
    intro v lo hi
    omega
  have p2 : Gap.P X.values 0 2 = some 1 := by
    apply Gap.initial (by decide) (by rw [h];simp [short])
    intro v lo hi
    omega
  have p3 : Gap.P X.values 0 3 = some 0 := by
    apply Gap.initial (by decide) (by rw [h];simp [short];omega)
    intro v lo hi
    rw [h]; rcases (show v=1 ∨ v=2 by omega) with rfl|rfl <;> simp [short]
  have p4 : Gap.P X.values 0 4 = some 0 := by
    apply Gap.initial (by decide) (by rw [h];simp [short])
    intro v lo hi
    rw [h]; rcases (show v=1 ∨ v=2 ∨ v=3 by omega) with rfl|rfl|rfl <;> simp [short] <;> omega
  have p5 : Gap.P X.values 0 5 = some 4 := by
    apply Gap.initial (by decide) (by rw [h];simp [short])
    intro v lo hi
    omega
  have p6 : Gap.P X.values 0 6 = some 5 := by
    apply Gap.initial (by decide) (by rw [h];simp [short];omega)
    intro v lo hi
    omega
  have p7 : Gap.P X.values 0 7 = some 6 := by
    apply Gap.initial (by decide) (by rw [h];simp [short])
    intro v lo hi
    omega
  have p8 : Gap.P X.values 0 8 = some 5 := by
    apply Gap.initial (by decide) (by rw [h];simp [short];omega)
    intro v lo hi
    rw [h]; rcases (show v=6 ∨ v=7 by omega) with rfl|rfl <;> simp [short]
  have p9 : Gap.P X.values 0 9 = some 5 := by
    apply Gap.initial (by decide) (by rw [h];simp [short])
    intro v lo hi
    rw [h]; rcases (show v=6 ∨ v=7 ∨ v=8 by omega) with rfl|rfl|rfl <;> simp [short] <;> omega
  have p10 : Gap.P X.values 0 10 = some 9 := by
    apply Gap.initial (by decide) (by rw [h];simp [short])
    intro v lo hi
    omega
  rw [L,show X.values.length = 11 by rw [h];rfl,show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] by rfl]
  simp only [List.map_cons,List.map_nil,parentDepth_some (Gap.left _ _) p10,
    parentDepth_some (Gap.left _ _) p9,parentDepth_some (Gap.left _ _) p8,parentDepth_some (Gap.left _ _) p7,
    parentDepth_some (Gap.left _ _) p6,parentDepth_some (Gap.left _ _) p5,parentDepth_some (Gap.left _ _) p4,
    parentDepth_some (Gap.left _ _) p3,parentDepth_some (Gap.left _ _) p2,parentDepth_some (Gap.left _ _) p1]
  simp only [p0];simp [h,Gap.base,short,sevenTarget,head,reachList];omega

theorem fixed_cap (hk : 5 ≤ k) (hp : T.values = Gap.A k 2) :
    ∃ s z, Base s ∧ rank T ≤ Normalization.rank s ∧ Put s (sevenTarget k) z ∧
      Normalization.rank z < Normalization.rank T := by
  obtain ⟨s,w,b,rank,hw,sw⟩ := witness (by omega) hp
  let D := T.take 3
  have d : D.values = middle k := by change T.values.take 3 = _;rw [hp];rfl
  obtain ⟨A,g,p⟩ := below_tag hk d
  let B : Expr := ⟨short k,by simp [Legal,short];omega⟩
  have h : B.values = short k := rfl
  have e : liftAt s b D = w := Expr.ext (by rw [show w.values = _ from hw,← middle_L hk d];rfl)
  refine ⟨s,liftAt s b B,b,rank,by rw [← short_L hk h];rfl,?_⟩
  have cp := (lifted_ranks (skip_graph hk h g) b).2.trans (path_le (Ascent.path b p))
  rw [e] at cp
  exact lt_of_le_of_lt cp (ordinary.rank_lt_path sw)

end ZeroY.IBMS.Seven
