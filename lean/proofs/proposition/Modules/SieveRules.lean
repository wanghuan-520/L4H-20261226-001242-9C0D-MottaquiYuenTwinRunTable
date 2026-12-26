import Reduction
import Mathlib.Data.Nat.ModEq

namespace TwinTable

def forbiddenAt (p t : ℕ) : Bool :=
  decide (t % p = 0) || decide ((t^2 + 1) % p = 0) || decide ((t^2 + 2) % p = 0)

theorem prime_miss {t p : ℕ} (ht : 500 ≤ t) (hp : 5 < p) (hu : p < 500)
    (prime : p.Prime) (run : mkRun t) : forbiddenAt p t = false := by
  obtain ⟨h,h2,h3⟩ := (TwinForms.run_iff (by omega : 5 < t)).mp run
  obtain ⟨d2,d3⟩ := TwinForms.divisibility (by omega : 5 < t) h
  have ht2 : 250000 ≤ t ^ 2 := by rw [pow_two]; nlinarith
  have hn : t % p ≠ 0 := by
    intro hx
    have he := (Nat.prime_dvd_prime_iff_eq prime h).mp (Nat.dvd_of_mod_eq_zero hx)
    omega
  have ha : (t ^ 2 + 1) % p ≠ 0 := by
    intro hx
    have d := Nat.dvd_of_mod_eq_zero hx
    have hd := Nat.mul_div_cancel' d2
    rw [← hd] at d
    have hf := prime.dvd_mul.mp d
    have hz : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    have he := (Nat.prime_dvd_prime_iff_eq prime h2).mp (hf.resolve_left hz)
    omega
  have hb : (t ^ 2 + 2) % p ≠ 0 := by
    intro hx
    have d := Nat.dvd_of_mod_eq_zero hx
    have hd := Nat.mul_div_cancel' d3
    rw [← hd] at d
    have hf := prime.dvd_mul.mp d
    have hz : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
    have he := (Nat.prime_dvd_prime_iff_eq prime h3).mp (hf.resolve_left hz)
    omega
  simp [forbiddenAt,hn,ha,hb]

theorem forbidden_congr {p t u : ℕ} (h : t ≡ u [MOD p]) :
    forbiddenAt p t = forbiddenAt p u := by
  have h1 : (t^2+1)%p = (u^2+1)%p := (h.pow 2).add_right 1
  have h2 : (t^2+2)%p = (u^2+2)%p := (h.pow 2).add_right 2
  unfold forbiddenAt
  rw [h1,h2,show t % p = u % p from h]

def badIndex (p a : ℕ) : Bool :=
  forbiddenAt p (90*a + (p-1)) || forbiddenAt p (90*a+1)

theorem no_bad_index {s p a : ℕ} (hs : 6 ≤ s) (hp : 5 < p) (hu : p < 500)
    (prime : p.Prime) (ht : mkTwins (90*s-1)) (hm : s % p = a) :
    badIndex p a = false := by
  have h : s ≡ a [MOD p] := by rw [Nat.ModEq,hm,Nat.mod_eq_of_lt (hm ▸ Nat.mod_lt _ (by omega : 0 < p))]
  have hx : 90*s-1 ≡ 90*a+(p-1) [MOD p] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega), Nat.add_assoc, Nat.sub_add_cancel (by omega)]
    simpa only [Nat.ModEq, Nat.add_mod_right] using h.mul_left 90
  have hy : 90*s-1+2 ≡ 90*a+1 [MOD p] := by
    rw [show 90*s-1+2 = 90*s+1 by omega]
    exact (h.mul_left 90).add_right 1
  unfold badIndex
  rw [← forbidden_congr hx, ← forbidden_congr hy, prime_miss (by omega) hp hu prime ht.2.1,
    prime_miss (by omega) hp hu prime ht.2.2]
  rfl

end TwinTable
