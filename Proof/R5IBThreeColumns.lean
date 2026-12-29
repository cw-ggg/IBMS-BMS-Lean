import R5IBThreshold
import R5IBPriceNative

/-! n = 3 时从 (2,1,1) 到 (2,2,2) 的四个三列点。 -/
namespace ZeroY.IBMS.Threshold
open RankBridge StrictPath YesMetaZFC.BMS
set_option autoImplicit false

variable {s : Expr} {t : Nat}

def point (t : Nat) (p : 0 < t) : Expr := ⟨[1,4,t],by simp [Legal,p]⟩

def raw (t : Nat) : List (List Nat) :=
  [[0,0,0],[1,1,1],match t with
   | 7 => [2,1,1]
   | 8 => [2,2,0]
   | 9 => [2,2,1]
   | _ => [2,2,2]]

private theorem cases4 (lo : 7 ≤ t) (hi : t ≤ 10) : t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega

theorem encoded (hs : s.values = [1,4,t]) (lo : 7 ≤ t) (hi : t ≤ 10) :
    (encode s).raw = raw t := by
  rw [encode_raw_eq_encodeRaw,hs]
  rcases cases4 lo hi with rfl|rfl|rfl|rfl <;> decide +kernel

theorem same_children (hs : s.values = [1,4,t]) (lo : 7 ≤ t) (hi : t ≤ 10) (m : Nat) :
    I s m = expandY s m := by
  apply no_freeze (by rw [hs];rfl)
  · rw [hs]
    rcases cases4 lo hi with rfl|rfl|rfl|rfl <;> decide +kernel
  intro h
  rw [hs]
  have E : expansionSite [1,4,t] = some (if t = 8 then 1 else 2,if t = 7 ∨ t = 9 then 0 else 1) := by
    rcases cases4 lo hi with rfl|rfl|rfl|rfl <;> decide +kernel
  rw [E]
  intro e
  have := (Prod.mk.inj (Option.some.inj e)).1
  split_ifs at this <;> omega

theorem native (lo : 7 ≤ t) (hi : t ≤ 10) {X : ValidArray} (h : X.raw = raw t) :
    iDomain X ∧ YesMetaZFC.BMS.Generated X := by
  let a := point t (by omega)
  have ha : a.values = [1,4,t] := rfl
  rw [show X = encode a from ValidArray.ext (h.trans (encoded ha lo hi).symm)]
  obtain ⟨i,b⟩ := common ha le_rfl (by omega) hi
  exact ⟨⟨a,i,rfl⟩,generated_encode b⟩

end ZeroY.IBMS.Threshold
