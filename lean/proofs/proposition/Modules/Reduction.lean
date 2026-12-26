import Wheel
import Mathlib.Tactic.NormNum.Prime

namespace TwinForms

theorem small_exclusion {r : ℕ} (hr : r ≤ 5) : ¬ mkTwins r := by
  intro h
  have h0 : r.Prime := square_iff r |>.mp h.2.1.1
  have h1 : (r+2).Prime := square_iff (r+2) |>.mp h.2.2.1
  have cases : r = 3 ∨ r = 5 := by
    have h2 := h0.two_le
    have hn2 : r ≠ 2 := by
      intro e
      subst r
      exact (by decide : ¬ Nat.Prime (2 + 2)) h1
    have hn4 : r ≠ 4 := by
      intro e
      subst r
      exact (by decide : ¬ Nat.Prime 4) h0
    omega
  rcases cases with rfl|rfl
  · have hf : mkSemiprime 11 := h.2.1.2.2
    obtain ⟨p,q,hp,hq,hprod⟩ := hf
    have hh := (Nat.dvd_prime (by decide : Nat.Prime 11)).mp
      (show p ∣ 11 from hprod.symm ▸ dvd_mul_right p q)
    rcases hh with hh|hh
    · exact hp.ne_one hh
    · have hq' := hq.two_le
      rw [hh] at hprod
      norm_num at hprod
      omega
  · have hf : mkSemiprime 27 := h.2.1.2.2
    have hh := quotient_iff Nat.prime_three (by decide : 3 ∣ 27) |>.mp hf
    exact (by decide : ¬ Nat.Prime 9) hh

theorem all_wheel90 {r : ℕ} (h : mkTwins r) : r % 90 = 89 := by
  have hr : 5 < r := Nat.lt_of_not_ge fun hh => small_exclusion hh h
  exact wheel90 hr h

end TwinForms
