import TwinForms
import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
namespace TwinForms

theorem square_mod_eq {t m r : ℕ} (h : t % m = r) :
    (t ^ 2) % m = (r ^ 2) % m := by
  rw [Nat.pow_mod, h]

theorem no_five_roots {t : ℕ} (h : 5 < t)
    (hp : t.Prime) (hq : ((t ^ 2 + 1) / 2).Prime) : t % 5 = 1 ∨ t % 5 = 4 := by
  have hm : t % 5 < 5 := Nat.mod_lt _ (by decide)
  have h0 : t % 5 ≠ 0 := by
    intro H
    have hh := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero H)
    omega
  have h2 := (divisibility h hp).1
  have hbad : t % 5 = 2 ∨ t % 5 = 3 → False := by
    intro hx
    have hs : (t ^ 2) % 5 = 4 := by
      rcases hx with hx|hx
      · rw [square_mod_eq hx]; decide
      · rw [square_mod_eq hx]; decide
    have hd : 5 ∣ t ^ 2 + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hs]
    have he : 2 * ((t ^ 2 + 1) / 2) = t ^ 2 + 1 := Nat.mul_div_cancel' h2
    rw [← he] at hd
    have hh := (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hd
    have h5 : 5 ∣ (t ^ 2 + 1) / 2 := hh.resolve_left (by decide)
    have hv := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h5
    have ht : 25 < t ^ 2 := by
      rw [pow_two]
      nlinarith
    omega
  have hn2 : t % 5 ≠ 2 := fun z => hbad (.inl z)
  have hn3 : t % 5 ≠ 3 := fun z => hbad (.inr z)
  omega

theorem no_nine_roots {t : ℕ} (h : 5 < t)
    (hp : t.Prime) (hq : ((t ^ 2 + 2) / 3).Prime) : t % 9 ≠ 4 ∧ t % 9 ≠ 5 := by
  have h3 := (divisibility h hp).2
  have hbad : t % 9 = 4 ∨ t % 9 = 5 → False := by
    intro hx
    have hs : (t ^ 2) % 9 = 7 := by
      rcases hx with hx|hx
      · rw [square_mod_eq hx]; decide
      · rw [square_mod_eq hx]; decide
    have he : 3 * ((t ^ 2 + 2) / 3) = t ^ 2 + 2 := Nat.mul_div_cancel' h3
    have hm : (t ^ 2 + 2) % 9 = 0 := by
      rw [Nat.add_mod, hs]
    have hco := Nat.dvd_of_mod_eq_zero hm
    rw [← he] at hco
    have hd : 3 ∣ (t ^ 2 + 2) / 3 := by
      obtain ⟨c,hc⟩ := hco
      exact ⟨c, by omega⟩
    have hv := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    have ht : 25 < t ^ 2 := by
      rw [pow_two]
      nlinarith
    omega
  exact ⟨fun a => hbad (.inl a), fun a => hbad (.inr a)⟩

theorem wheel90 {r : ℕ} (hr : 5 < r) (h : mkTwins r) : r % 90 = 89 := by
  obtain ⟨hp,hp',hq,hq',hs,hs'⟩ := mkTwins_iff hr |>.mp h
  have odd : r % 2 = 1 := by
    have p : r % 2 ≠ 0 := by
      intro H
      have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero H)
      omega
    omega
  have hmod3 : r % 3 ≠ 0 ∧ (r+2) % 3 ≠ 0 := by
    constructor <;> intro H
    · have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero H)
      omega
    · have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').mp (Nat.dvd_of_mod_eq_zero H)
      omega
  have hmod5 := no_five_roots hr hp hq
  have hmod5' := no_five_roots (by omega : 5 < r+2) hp' hq'
  have hmod9 := no_nine_roots hr hp hs
  have hmod9' := no_nine_roots (by omega : 5 < r+2) hp' hs'
  have h3 : r % 3 = 2 := by omega
  have h5 : r % 5 = 4 := by omega
  have h9 : r % 9 = 8 := by omega
  have hred : (r % 90) % 2 = 1 ∧ (r % 90) % 5 = 4 ∧ (r % 90) % 9 = 8 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 90),
      Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 90),
      Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 90)]
    exact ⟨odd,h5,h9⟩
  generalize h : r % 90 = v at *
  have hb : v < 90 := h ▸ Nat.mod_lt _ (by decide)
  clear h
  have htest : ∀ j : Fin 90, j.val % 2 = 1 ∧ j.val % 5 = 4 ∧ j.val % 9 = 8 → j.val = 89 := by
    decide +kernel
  exact htest ⟨v,hb⟩ hred

end TwinForms
