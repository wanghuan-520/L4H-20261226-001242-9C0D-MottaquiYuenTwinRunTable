import SieveRules
import Mathlib.Data.Nat.Bits

namespace TwinTable

def repeatMask (mask p : ℕ) : ℕ → ℕ
  | 0 => mask
  | k+1 =>
    let b := repeatMask mask p k
    b ||| (b <<< (p * 2^k))

theorem periodic_bit {mask p : ℕ} (hm : mask < 2^p) :
    ∀ k i : ℕ, (repeatMask mask p k).testBit i =
      (decide (i < p * 2^k) && mask.testBit (i % p)) := by
  intro k
  induction k with
  | zero =>
    intro i
    simp only [repeatMask, pow_zero, Nat.mul_one]
    by_cases h : i < p
    · simp [h, Nat.mod_eq_of_lt h]
    · have hpow : 2^p ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      have hf : mask.testBit i = false := Nat.testBit_lt_two_pow (hm.trans_le hpow)
      simp [h, hf]
  | succ k ih =>
    intro i
    simp only [repeatMask, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    have hwidth : p * 2^(k+1) = p * 2^k + p * 2^k := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    rw [hwidth]
    by_cases h : i < p * 2^k
    · have hi : i < p * 2^k + p * 2^k := by omega
      simp [h, hi, show ¬ i ≥ p * 2^k by omega]
    · have he : (i-p*2^k) % p = i % p := by
        have eq : i-p*2^k + p*2^k = i := by omega
        calc
          (i-p*2^k) % p = ((i-p*2^k)+p*2^k) % p := by
            simp [Nat.add_mod]
          _ = i % p := by rw [eq]
      rw [he]
      by_cases hi : i < p * 2^k + p * 2^k
      · simp [h, hi, show i ≥ p * 2^k by omega, show i-p*2^k < p*2^k by omega]
      · simp [h, hi, show i ≥ p * 2^k by omega, show ¬ i-p*2^k < p*2^k by omega]

theorem remainder_match {p r a i : ℕ} (hp : 0 < p) (hr : r < p) :
    (a+i) % p = r ↔ i % p = (r+p-a%p)%p := by
  have ha := Nat.mod_lt a hp
  have hi := Nat.mod_lt i hp
  have h0 : (a+i) % p = (a%p+i%p)%p := Nat.add_mod _ _ _
  rw [h0]
  have hm (x : ℕ) (hx : x < p+p) :
      x % p = if x < p then x else x-p := by
    split
    · exact Nat.mod_eq_of_lt ‹x < p›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hm (a%p+i%p) (by omega), hm (r+p-a%p) (by omega)]
  split <;> split <;> omega

def survivorBits (lo : ℕ) : List ℕ → ℕ
  | [] => 0
  | t::ts => (1 <<< (t-lo)) ||| survivorBits lo ts

theorem bits_sound (lo i : ℕ) (s : List ℕ)
    (hs : s.all (fun t => decide (lo ≤ t)) = true)
    (h : (survivorBits lo s).testBit i = true) :
    lo+i ∈ s := by
  induction s with
  | nil => simp [survivorBits] at h
  | cons t ts ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [survivorBits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hb
    · rw [Nat.testBit_shiftLeft] at ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      have hz : i-(t-lo) = 0 := by
        by_contra hn
        have hc : 2 ≤ 2^(i-(t-lo)) :=
          Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ i-(t-lo))
        have hf : (1 : ℕ).testBit (i-(t-lo)) = false := Nat.testBit_lt_two_pow (by omega)
        simp [hf] at ha
      exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons.mpr (Or.inr (ih hs.2 hb))


end TwinTable
