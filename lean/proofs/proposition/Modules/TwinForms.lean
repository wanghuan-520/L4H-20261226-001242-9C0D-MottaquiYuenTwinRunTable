import Positive9C0D
import Target
import Mathlib.Tactic.Ring

namespace TwinForms

theorem square_iff (t : ℕ) : mkSemiprime (t ^ 2) ↔ t.Prime := by
  constructor
  · rintro ⟨p,q,hp,hq,he⟩
    have hp' := hp.dvd_of_dvd_pow (show p ∣ t^2 from he.symm ▸ dvd_mul_right p q)
    have hq' := hq.dvd_of_dvd_pow (show q ∣ t^2 from he.symm ▸ dvd_mul_left q p)
    have ht : 0 < t := by
      by_contra! hh
      have hz : t = 0 := by omega
      have := Nat.mul_pos hp.pos hq.pos
      simp only [hz, Nat.zero_pow (by decide : 0 < 2)] at he
      omega
    have hpt := Nat.le_of_dvd ht hp'
    have hqt := Nat.le_of_dvd ht hq'
    have hep : t = p := by
      by_contra h
      have hl : p*q < t*t := Nat.mul_lt_mul_of_lt_of_le (by omega) hqt ht
      rw [pow_two] at he
      omega
    exact hep.symm ▸ hp
  · intro ht
    exact ⟨t,t,ht,ht,pow_two t⟩

theorem quotient_iff {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    mkSemiprime n ↔ (n / p).Prime := by
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    rcases hp.dvd_mul.mp hd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp ha).mp h
      subst a
      rwa [Nat.mul_div_cancel_left b hp.pos]
    · have he := (Nat.prime_dvd_prime_iff_eq hp hb).mp h
      subst b
      rwa [Nat.mul_div_cancel _ hp.pos]
  · intro h
    exact ⟨p,n/p,hp,h,(Nat.mul_div_cancel' hd).symm⟩

theorem divisibility {t : ℕ} (ht : 5 < t) (hp : t.Prime) :
    2 ∣ t^2+1 ∧ 3 ∣ t^2+2 := by
  have h2 : ¬ 2 ∣ t := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3 : ¬ 3 ∣ t := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3
  constructor
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, show t%2 = 1 by omega]
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    rcases (show t%3 = 1 ∨ t%3 = 2 by omega) with h|h <;> rw [h]

theorem run_iff {t : ℕ} (ht : 5 < t) :
    mkRun t ↔ t.Prime ∧ ((t^2+1)/2).Prime ∧ ((t^2+2)/3).Prime := by
  unfold mkRun
  rw [square_iff]
  refine and_congr_right fun hp => ?_
  obtain ⟨h2,h3⟩ := divisibility ht hp
  rw [quotient_iff Nat.prime_two h2, quotient_iff Nat.prime_three h3]

theorem mkTwins_iff {r : ℕ} (hr : 5 < r) :
    mkTwins r ↔ r.Prime ∧ (r+2).Prime ∧ ((r^2+1)/2).Prime ∧
      (((r+2)^2+1)/2).Prime ∧ ((r^2+2)/3).Prime ∧ (((r+2)^2+2)/3).Prime := by
  rw [mkTwins, run_iff hr, run_iff (show 5 < r+2 by omega), and_iff_right (by omega : 0 < r)]
  tauto

end TwinForms
