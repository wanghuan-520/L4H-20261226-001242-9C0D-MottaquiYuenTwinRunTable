import TwinJoin11
import TwinForms
import Mathlib.FieldTheory.Finite.Basic

namespace Survivor9C0D

def modExp (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, n =>
    let y := modExp m f (n/2)
    (y*y*(if n%2 = 0 then 1 else 2)) % m

theorem spec (m f n : ℕ) (hn : n < 2^f) :
    (modExp m f n : ZMod m) = (2 : ZMod m)^n := by
  induction f generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    simp [he,modExp]
  | succ f ih =>
    rw [pow_succ] at hn
    simp only [modExp, ZMod.natCast_mod, Nat.cast_mul, ih (n/2) (by omega)]
    by_cases h : n%2 = 0
    · simp only [ite_eq_left h, Nat.cast_one, mul_one, ← pow_add]
      congr 1
      omega
    · simp only [ite_eq_right h, ← pow_add, Nat.cast_ofNat, ← pow_succ]
      congr 1
      omega

theorem reject {m f : ℕ} (hf : m < 2^f)
    (h : modExp m f m % m ≠ 2 % m) : ¬ m.Prime := by
  intro hp
  let : Fact (Nat.Prime m) := ⟨hp⟩
  have hh := spec m f m hf
  rw [ZMod.pow_card] at hh
  have hv := congrArg ZMod.val hh
  rw [ZMod.val_natCast, ZMod.val_ofNat] at hv
  exact h hv


def candidate (r : ℕ) : ℕ → ℕ
  | 0 => r
  | 1 => r + 2
  | 2 => (r^2+1)/2
  | 3 => ((r+2)^2+1)/2
  | 4 => (r^2+2)/3
  | _ => ((r+2)^2+2)/3

theorem candidate_prime {r : ℕ} (hr : 5 < r) (h : mkTwins r) (j : ℕ) :
    (candidate r j).Prime := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := (TwinForms.mkTwins_iff hr).mp h
  unfold candidate
  split
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

def valid (row : ℕ × ℕ) : Bool :=
  let r := 90*row.1-1
  let j := row.2 % 8
  let f := row.2 / 8
  let m := candidate r j
  decide (5 < r) &&
    (if j = 6 then decide (r ∈ mkValues)
    else if f = 0 then decide (m < 2^58) && decide (modExp m 58 m % m ≠ 2 % m)
    else decide (1 < f) && decide (f < m) && decide (m%f = 0))

theorem oneRow {row : ℕ × ℕ} (h : valid row = true)
    (ht : mkTwins (90*row.1-1)) : 90*row.1-1 ∈ mkValues := by
  unfold valid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hp := candidate_prime h.1 ht (row.2%8)
  split at h
  · exact of_decide_eq_true h.2
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact (reject h.2.1 h.2.2 hp).elim
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hd := Nat.dvd_of_mod_eq_zero h.2.2
      rcases (Nat.dvd_prime hp).mp hd with he | he
      · exact (Nat.ne_of_gt h.2.1.1 he).elim
      · exact (Nat.ne_of_lt h.2.1.2 he).elim

def Covers (l : List ℕ) : Prop := ∀ s ∈ l, mkTwins (90*s-1) → 90*s-1 ∈ mkValues

theorem ofRows {rows : List (ℕ × ℕ)} (h : rows.all valid = true) :
    Covers (rows.map Prod.fst) := by
  intro s hs
  obtain ⟨row, hm, rfl⟩ := List.mem_map.mp hs
  exact oneRow (List.all_eq_true.mp h row hm)

theorem combine {blocks : List (List ℕ)} (h : ∀ l ∈ blocks, Covers l) :
    Covers (blocks.flatMap id) := by
  intro s hs
  obtain ⟨l, hl, hs⟩ := List.mem_flatMap.mp hs
  exact h l hl s hs

end Survivor9C0D
