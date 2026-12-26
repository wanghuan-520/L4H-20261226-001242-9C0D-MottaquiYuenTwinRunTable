import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Target

section
namespace Positive9C0D

def power (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, n =>
    let z := power m a f (n/2)
    (z*z*a^(n%2)) % m

theorem power_cast (m a f n : ℕ) (h : n < 1 <<< f) :
    (power m a f n : ZMod m) = (a : ZMod m)^n := by
  rw [Nat.one_shiftLeft] at h
  induction f generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, power]
  | succ f ih =>
    rw [pow_succ] at h
    simp only [power, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
      ih (n/2) (by omega), ← pow_add]
    congr 1
    omega

theorem order_exponent {q d n : ℕ} (hq : q.Prime) (hd : d ≠ 0) (hn : n ≠ 0)
    (hdiv : d ∣ n) (hqd : q ∣ n) (hnot : ¬ d ∣ n/q) :
    n.factorization q ≤ d.factorization q := by
  by_contra! h
  have hpos : n/q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hqd) hq.pos).ne'
  apply hnot
  apply (Nat.factorization_le_iff_dvd hd hpos).mp
  rw [Nat.factorization_div hqd, hq.factorization, Finsupp.le_def]
  intro r
  have he := (Nat.factorization_le_iff_dvd hd hn).mpr hdiv r
  by_cases hr : q = r
  · subst r
    simpa using (show d.factorization q ≤ n.factorization q - 1 by omega)
  · simpa [Finsupp.single_apply, hr] using he

theorem partial_lucas (m F : ℕ) (hm : 1 < m) (hF : F ∣ m-1) (hsq : m < F^2)
    (checks : ∀ q, q.Prime → q ∣ F →
      ∃ a r : ℕ, (a : ZMod m)^(m-1) = 1 ∧
        (a : ZMod m)^((m-1)/q) = (r : ZMod m) ∧
        0 < r ∧ Nat.Coprime (r-1) m) : m.Prime := by
  by_contra hc
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ m := Nat.minFac_dvd m
  let : Fact p.Prime := ⟨hp⟩
  have hF0 : F ≠ 0 := by
    intro he
    simp [he] at hsq
  have hp0 : p-1 ≠ 0 := by have := hp.two_le; omega
  have hm0 : m-1 ≠ 0 := by omega
  have hFp : F ∣ p-1 := by
    apply (Nat.factorization_le_iff_dvd hF0 hp0).mp
    intro q
    by_cases hqF : 0 < F.factorization q
    · have hq := Nat.prime_of_mem_primeFactors (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega : q ∈ F.primeFactors)
      have hqd := (hq.dvd_iff_one_le_factorization hF0).mpr hqF
      obtain ⟨a,r,ha,hr,hrpos,hcop⟩ := checks q hq hqd
      let A : ZMod p := a
      let φ := ZMod.castHom hpd (ZMod p)
      have h1 : A^(m-1) = 1 := by
        simpa only [A, map_pow, map_natCast, map_one] using congrArg φ ha
      have h2 : A^((m-1)/q) ≠ 1 := by
        intro e
        have hh : A^((m-1)/q) = (r : ZMod p) := by
          simpa only [A, map_pow, map_natCast] using congrArg φ hr
        have hz : ((r-1 : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one, ← hh, e, sub_self]
        have hd := (ZMod.natCast_eq_zero_iff (r-1) p).mp hz
        have hG := Nat.dvd_gcd hd hpd
        rw [hcop.gcd_eq_one] at hG
        exact hp.not_dvd_one hG
      have hOrdPos : orderOf A ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m-1, by omega, h1⟩)).ne'
      have hdiv := orderOf_dvd_of_pow_eq_one h1
      have hnot : ¬ orderOf A ∣ (m-1)/q := by
        intro h
        exact h2 (orderOf_dvd_iff_pow_eq_one.mp h)
      have hOrd := order_exponent hq hOrdPos hm0 hdiv (hqd.trans hF) hnot
      have ha0 : A ≠ 0 := by
        intro hh
        rw [hh, zero_pow hm0] at h1
        exact zero_ne_one h1
      have hsmall := (Nat.factorization_le_iff_dvd hOrdPos hp0).mpr
        (ZMod.orderOf_dvd_card_sub_one ha0)
      exact (((Nat.factorization_le_iff_dvd hF0 hm0).mpr hF) q).trans
        (hOrd.trans (hsmall q))
    · exact (Nat.eq_zero_of_not_pos hqF).symm ▸ Nat.zero_le _
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hFp
  have hbound := Nat.minFac_sq_le_self (show 0 < m by omega) hc
  exact (not_lt.mpr ((Nat.pow_le_pow_left (show F ≤ p by omega) 2).trans hbound)) hsq

end Positive9C0D
end

section
namespace Positive9C0D
theorem p503 : Nat.Prime 503 := by norm_num
theorem p47 : Nat.Prime 47 := by norm_num
theorem p661949 : Nat.Prime 661949 := by
  apply partial_lucas 661949 23641 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 23641 = 503^1 * 47^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p503 h
    subst q
    refine ⟨2, 254207, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 661949 2 20 _ (by decide),
        show power 661949 2 20 (661949-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 661949 2 20 _ (by decide),
        show power 661949 2 20 ((661949-1)/503) = 254207 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p47 h
    subst q
    refine ⟨2, 323867, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 661949 2 20 _ (by decide),
        show power 661949 2 20 (661949-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 661949 2 20 _ (by decide),
        show power 661949 2 20 ((661949-1)/47) = 323867 by decide +kernel]
theorem p1471 : Nat.Prime 1471 := by norm_num
theorem p219088239301 : Nat.Prime 219088239301 := by
  apply partial_lucas 219088239301 739913 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 739913 = 1471^1 * 503^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1471 h
    subst q
    refine ⟨2, 160895292688, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 219088239301 2 38 _ (by decide),
        show power 219088239301 2 38 (219088239301-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 219088239301 2 38 _ (by decide),
        show power 219088239301 2 38 ((219088239301-1)/1471) = 160895292688 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p503 h
    subst q
    refine ⟨2, 87340658622, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 219088239301 2 38 _ (by decide),
        show power 219088239301 2 38 (219088239301-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 219088239301 2 38 _ (by decide),
        show power 219088239301 2 38 ((219088239301-1)/503) = 87340658622 by decide +kernel]
theorem p146058826201 : Nat.Prime 146058826201 := by
  apply partial_lucas 146058826201 739913 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 739913 = 1471^1 * 503^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1471 h
    subst q
    refine ⟨2, 33604570304, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 146058826201 2 38 _ (by decide),
        show power 146058826201 2 38 (146058826201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 146058826201 2 38 _ (by decide),
        show power 146058826201 2 38 ((146058826201-1)/1471) = 33604570304 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p503 h
    subst q
    refine ⟨2, 41145441400, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 146058826201 2 38 _ (by decide),
        show power 146058826201 2 38 (146058826201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 146058826201 2 38 _ (by decide),
        show power 146058826201 2 38 ((146058826201-1)/503) = 41145441400 by decide +kernel]
theorem p661951 : Nat.Prime 661951 := by
  apply partial_lucas 661951 1471 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1471 = 1471^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1471 h
    subst q
    refine ⟨2, 498353, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 661951 2 20 _ (by decide),
        show power 661951 2 20 (661951-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 661951 2 20 _ (by decide),
        show power 661951 2 20 ((661951-1)/1471) = 498353 by decide +kernel]
theorem p5171 : Nat.Prime 5171 := by norm_num
theorem p10343 : Nat.Prime 10343 := by
  apply partial_lucas 10343 5171 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 5171 = 5171^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5171 h
    subst q
    refine ⟨2, 4, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 10343 2 14 _ (by decide),
        show power 10343 2 14 (10343-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 10343 2 14 _ (by decide),
        show power 10343 2 14 ((10343-1)/5171) = 4 by decide +kernel]
theorem p219089563201 : Nat.Prime 219089563201 := by
  apply partial_lucas 219089563201 15214553 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 15214553 = 10343^1 * 1471^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p10343 h
    subst q
    refine ⟨2, 3003183514, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 219089563201 2 38 _ (by decide),
        show power 219089563201 2 38 (219089563201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 219089563201 2 38 _ (by decide),
        show power 219089563201 2 38 ((219089563201-1)/10343) = 3003183514 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1471 h
    subst q
    refine ⟨2, 57013393858, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 219089563201 2 38 _ (by decide),
        show power 219089563201 2 38 (219089563201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 219089563201 2 38 _ (by decide),
        show power 219089563201 2 38 ((219089563201-1)/1471) = 57013393858 by decide +kernel]
theorem p146059708801 : Nat.Prime 146059708801 := by
  apply partial_lucas 146059708801 15214553 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 15214553 = 10343^1 * 1471^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p10343 h
    subst q
    refine ⟨2, 118534059331, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 146059708801 2 38 _ (by decide),
        show power 146059708801 2 38 (146059708801-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 146059708801 2 38 _ (by decide),
        show power 146059708801 2 38 ((146059708801-1)/10343) = 118534059331 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1471 h
    subst q
    refine ⟨2, 80842144783, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 146059708801 2 38 _ (by decide),
        show power 146059708801 2 38 (146059708801-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 146059708801 2 38 _ (by decide),
        show power 146059708801 2 38 ((146059708801-1)/1471) = 80842144783 by decide +kernel]
theorem p5351 : Nat.Prime 5351 := by norm_num
theorem p6142949 : Nat.Prime 6142949 := by
  apply partial_lucas 6142949 5351 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 5351 = 5351^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5351 h
    subst q
    refine ⟨2, 44823, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6142949 2 23 _ (by decide),
        show power 6142949 2 23 (6142949-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6142949 2 23 _ (by decide),
        show power 6142949 2 23 ((6142949-1)/5351) = 44823 by decide +kernel]
theorem p73 : Nat.Prime 73 := by norm_num
theorem p41 : Nat.Prime 41 := by norm_num
theorem p18867911208301 : Nat.Prime 18867911208301 := by
  apply partial_lucas 18867911208301 16015543 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 16015543 = 5351^1 * 73^1 * 41^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5351 h
    subst q
    refine ⟨2, 302639366650, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 18867911208301 2 45 _ (by decide),
        show power 18867911208301 2 45 (18867911208301-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 18867911208301 2 45 _ (by decide),
        show power 18867911208301 2 45 ((18867911208301-1)/5351) = 302639366650 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p73 h
    subst q
    refine ⟨2, 11058850835189, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 18867911208301 2 45 _ (by decide),
        show power 18867911208301 2 45 (18867911208301-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 18867911208301 2 45 _ (by decide),
        show power 18867911208301 2 45 ((18867911208301-1)/73) = 11058850835189 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p41 h
    subst q
    refine ⟨2, 2522100294690, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 18867911208301 2 45 _ (by decide),
        show power 18867911208301 2 45 (18867911208301-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 18867911208301 2 45 _ (by decide),
        show power 18867911208301 2 45 ((18867911208301-1)/41) = 2522100294690 by decide +kernel]
theorem p12578607472201 : Nat.Prime 12578607472201 := by
  apply partial_lucas 12578607472201 16015543 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 16015543 = 5351^1 * 73^1 * 41^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5351 h
    subst q
    refine ⟨2, 10048626097547, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 12578607472201 2 44 _ (by decide),
        show power 12578607472201 2 44 (12578607472201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 12578607472201 2 44 _ (by decide),
        show power 12578607472201 2 44 ((12578607472201-1)/5351) = 10048626097547 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p73 h
    subst q
    refine ⟨2, 2992340103436, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 12578607472201 2 44 _ (by decide),
        show power 12578607472201 2 44 (12578607472201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 12578607472201 2 44 _ (by decide),
        show power 12578607472201 2 44 ((12578607472201-1)/73) = 2992340103436 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p41 h
    subst q
    refine ⟨2, 3707141316720, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 12578607472201 2 44 _ (by decide),
        show power 12578607472201 2 44 (12578607472201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 12578607472201 2 44 _ (by decide),
        show power 12578607472201 2 44 ((12578607472201-1)/41) = 3707141316720 by decide +kernel]
theorem p5 : Nat.Prime 5 := by norm_num
theorem p17 : Nat.Prime 17 := by norm_num
theorem p6142951 : Nat.Prime 6142951 := by
  apply partial_lucas 6142951 31025 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 31025 = 73^1 * 5^2 * 17^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p73 h
    subst q
    refine ⟨2, 1747947, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6142951 2 23 _ (by decide),
        show power 6142951 2 23 (6142951-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6142951 2 23 _ (by decide),
        show power 6142951 2 23 ((6142951-1)/73) = 1747947 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5 h
    subst q
    refine ⟨3, 2453455, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6142951 3 23 _ (by decide),
        show power 6142951 3 23 (6142951-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6142951 3 23 _ (by decide),
        show power 6142951 3 23 ((6142951-1)/5) = 2453455 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p17 h
    subst q
    refine ⟨2, 1931329, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6142951 2 23 _ (by decide),
        show power 6142951 2 23 (6142951-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6142951 2 23 _ (by decide),
        show power 6142951 2 23 ((6142951-1)/17) = 1931329 by decide +kernel]
theorem p1049 : Nat.Prime 1049 := by norm_num
theorem p767869 : Nat.Prime 767869 := by
  apply partial_lucas 767869 1049 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1049 = 1049^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1049 h
    subst q
    refine ⟨2, 280067, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 767869 2 20 _ (by decide),
        show power 767869 2 20 (767869-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 767869 2 20 _ (by decide),
        show power 767869 2 20 ((767869-1)/1049) = 280067 by decide +kernel]
theorem p18867923494201 : Nat.Prime 18867923494201 := by
  apply partial_lucas 18867923494201 56054437 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 56054437 = 767869^1 * 73^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p767869 h
    subst q
    refine ⟨2, 16080626143144, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 18867923494201 2 45 _ (by decide),
        show power 18867923494201 2 45 (18867923494201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 18867923494201 2 45 _ (by decide),
        show power 18867923494201 2 45 ((18867923494201-1)/767869) = 16080626143144 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p73 h
    subst q
    refine ⟨2, 6134300814790, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 18867923494201 2 45 _ (by decide),
        show power 18867923494201 2 45 (18867923494201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 18867923494201 2 45 _ (by decide),
        show power 18867923494201 2 45 ((18867923494201-1)/73) = 6134300814790 by decide +kernel]
theorem p12578615662801 : Nat.Prime 12578615662801 := by
  apply partial_lucas 12578615662801 56054437 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 56054437 = 767869^1 * 73^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p767869 h
    subst q
    refine ⟨2, 11808604188024, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 12578615662801 2 44 _ (by decide),
        show power 12578615662801 2 44 (12578615662801-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 12578615662801 2 44 _ (by decide),
        show power 12578615662801 2 44 ((12578615662801-1)/767869) = 11808604188024 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p73 h
    subst q
    refine ⟨2, 5535244222286, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 12578615662801 2 44 _ (by decide),
        show power 12578615662801 2 44 (12578615662801-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 12578615662801 2 44 _ (by decide),
        show power 12578615662801 2 44 ((12578615662801-1)/73) = 5535244222286 by decide +kernel]
theorem p311 : Nat.Prime 311 := by norm_num
theorem p37321 : Nat.Prime 37321 := by
  apply partial_lucas 37321 311 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 311 = 311^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p311 h
    subst q
    refine ⟨2, 28958, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 37321 2 16 _ (by decide),
        show power 37321 2 16 (37321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 37321 2 16 _ (by decide),
        show power 37321 2 16 ((37321-1)/311) = 28958 by decide +kernel]
theorem p597137 : Nat.Prime 597137 := by
  apply partial_lucas 597137 37321 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 37321 = 37321^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p37321 h
    subst q
    refine ⟨2, 65536, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 597137 2 20 _ (by decide),
        show power 597137 2 20 (597137-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 597137 2 20 _ (by decide),
        show power 597137 2 20 ((597137-1)/37321) = 65536 by decide +kernel]
theorem p8359919 : Nat.Prime 8359919 := by
  apply partial_lucas 8359919 597137 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 597137 = 597137^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p597137 h
    subst q
    refine ⟨2, 16384, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 8359919 2 23 _ (by decide),
        show power 8359919 2 23 (8359919-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 8359919 2 23 _ (by decide),
        show power 8359919 2 23 ((8359919-1)/597137) = 16384 by decide +kernel]
theorem p683 : Nat.Prime 683 := by norm_num
theorem p34944122843281 : Nat.Prime 34944122843281 := by
  apply partial_lucas 34944122843281 407844571 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 407844571 = 597137^1 * 683^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p597137 h
    subst q
    refine ⟨2, 1426713508464, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 34944122843281 2 45 _ (by decide),
        show power 34944122843281 2 45 (34944122843281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 34944122843281 2 45 _ (by decide),
        show power 34944122843281 2 45 ((34944122843281-1)/597137) = 1426713508464 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p683 h
    subst q
    refine ⟨2, 6187108029522, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 34944122843281 2 45 _ (by decide),
        show power 34944122843281 2 45 (34944122843281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 34944122843281 2 45 _ (by decide),
        show power 34944122843281 2 45 ((34944122843281-1)/683) = 6187108029522 by decide +kernel]
theorem p23296081895521 : Nat.Prime 23296081895521 := by
  apply partial_lucas 23296081895521 407844571 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 407844571 = 597137^1 * 683^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p597137 h
    subst q
    refine ⟨2, 16542974764013, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 23296081895521 2 45 _ (by decide),
        show power 23296081895521 2 45 (23296081895521-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 23296081895521 2 45 _ (by decide),
        show power 23296081895521 2 45 ((23296081895521-1)/597137) = 16542974764013 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p683 h
    subst q
    refine ⟨2, 2228423485661, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 23296081895521 2 45 _ (by decide),
        show power 23296081895521 2 45 (23296081895521-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 23296081895521 2 45 _ (by decide),
        show power 23296081895521 2 45 ((23296081895521-1)/683) = 2228423485661 by decide +kernel]
theorem p8359921 : Nat.Prime 8359921 := by
  apply partial_lucas 8359921 11611 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 11611 = 683^1 * 17^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p683 h
    subst q
    refine ⟨2, 5296542, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 8359921 2 23 _ (by decide),
        show power 8359921 2 23 (8359921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 8359921 2 23 _ (by decide),
        show power 8359921 2 23 ((8359921-1)/683) = 5296542 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p17 h
    subst q
    refine ⟨2, 1812738, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 8359921 2 23 _ (by decide),
        show power 8359921 2 23 (8359921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 8359921 2 23 _ (by decide),
        show power 8359921 2 23 ((8359921-1)/17) = 1812738 by decide +kernel]
theorem p6521 : Nat.Prime 6521 := by norm_num
theorem p641 : Nat.Prime 641 := by norm_num
theorem p34944139563121 : Nat.Prime 34944139563121 := by
  apply partial_lucas 34944139563121 2854913363 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 2854913363 = 6521^1 * 683^1 * 641^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p6521 h
    subst q
    refine ⟨2, 6541790003218, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 34944139563121 2 45 _ (by decide),
        show power 34944139563121 2 45 (34944139563121-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 34944139563121 2 45 _ (by decide),
        show power 34944139563121 2 45 ((34944139563121-1)/6521) = 6541790003218 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p683 h
    subst q
    refine ⟨2, 11716081159530, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 34944139563121 2 45 _ (by decide),
        show power 34944139563121 2 45 (34944139563121-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 34944139563121 2 45 _ (by decide),
        show power 34944139563121 2 45 ((34944139563121-1)/683) = 11716081159530 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p641 h
    subst q
    refine ⟨2, 21812845282846, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 34944139563121 2 45 _ (by decide),
        show power 34944139563121 2 45 (34944139563121-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 34944139563121 2 45 _ (by decide),
        show power 34944139563121 2 45 ((34944139563121-1)/641) = 21812845282846 by decide +kernel]
theorem p23296093042081 : Nat.Prime 23296093042081 := by
  apply partial_lucas 23296093042081 2854913363 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 2854913363 = 6521^1 * 683^1 * 641^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p6521 h
    subst q
    refine ⟨2, 22782642589962, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 23296093042081 2 45 _ (by decide),
        show power 23296093042081 2 45 (23296093042081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 23296093042081 2 45 _ (by decide),
        show power 23296093042081 2 45 ((23296093042081-1)/6521) = 22782642589962 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p683 h
    subst q
    refine ⟨2, 16351631582916, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 23296093042081 2 45 _ (by decide),
        show power 23296093042081 2 45 (23296093042081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 23296093042081 2 45 _ (by decide),
        show power 23296093042081 2 45 ((23296093042081-1)/683) = 16351631582916 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p641 h
    subst q
    refine ⟨2, 8000714153237, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 23296093042081 2 45 _ (by decide),
        show power 23296093042081 2 45 (23296093042081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 23296093042081 2 45 _ (by decide),
        show power 23296093042081 2 45 ((23296093042081-1)/641) = 8000714153237 by decide +kernel]
theorem p347 : Nat.Prime 347 := by norm_num
theorem p79811 : Nat.Prime 79811 := by
  apply partial_lucas 79811 347 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 347 = 347^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p347 h
    subst q
    refine ⟨2, 2185, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 79811 2 17 _ (by decide),
        show power 79811 2 17 (79811-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 79811 2 17 _ (by decide),
        show power 79811 2 17 ((79811-1)/347) = 2185 by decide +kernel]
theorem p159623 : Nat.Prime 159623 := by
  apply partial_lucas 159623 79811 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 79811 = 79811^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p79811 h
    subst q
    refine ⟨2, 4, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 159623 2 18 _ (by decide),
        show power 159623 2 18 (159623-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 159623 2 18 _ (by decide),
        show power 159623 2 18 ((159623-1)/79811) = 4 by decide +kernel]
theorem p23304959 : Nat.Prime 23304959 := by
  apply partial_lucas 23304959 159623 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 159623 = 159623^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p159623 h
    subst q
    refine ⟨2, 16772251, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 23304959 2 25 _ (by decide),
        show power 23304959 2 25 (23304959-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 23304959 2 25 _ (by decide),
        show power 23304959 2 25 ((23304959-1)/159623) = 16772251 by decide +kernel]
theorem p271560556995841 : Nat.Prime 271560556995841 := by
  apply partial_lucas 271560556995841 46131047 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 46131047 = 159623^1 * 17^2 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p159623 h
    subst q
    refine ⟨2, 240292200713790, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 271560556995841 2 48 _ (by decide),
        show power 271560556995841 2 48 (271560556995841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 271560556995841 2 48 _ (by decide),
        show power 271560556995841 2 48 ((271560556995841-1)/159623) = 240292200713790 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p17 h
    subst q
    refine ⟨2, 118105643121216, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 271560556995841 2 48 _ (by decide),
        show power 271560556995841 2 48 (271560556995841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 271560556995841 2 48 _ (by decide),
        show power 271560556995841 2 48 ((271560556995841-1)/17) = 118105643121216 by decide +kernel]
theorem p2 : Nat.Prime 2 := by norm_num
theorem p181040371330561 : Nat.Prime 181040371330561 := by
  apply partial_lucas 181040371330561 81726976 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 81726976 = 159623^1 * 2^9 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p159623 h
    subst q
    refine ⟨2, 154426138173787, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 181040371330561 2 48 _ (by decide),
        show power 181040371330561 2 48 (181040371330561-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 181040371330561 2 48 _ (by decide),
        show power 181040371330561 2 48 ((181040371330561-1)/159623) = 154426138173787 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨11, 181040371330560, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 181040371330561 11 48 _ (by decide),
        show power 181040371330561 11 48 (181040371330561-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 181040371330561 11 48 _ (by decide),
        show power 181040371330561 11 48 ((181040371330561-1)/2) = 181040371330560 by decide +kernel]
theorem p23304961 : Nat.Prime 23304961 := by
  apply partial_lucas 23304961 73984 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 73984 = 17^2 * 2^8 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p17 h
    subst q
    refine ⟨2, 11355539, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 23304961 2 25 _ (by decide),
        show power 23304961 2 25 (23304961-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 23304961 2 25 _ (by decide),
        show power 23304961 2 25 ((23304961-1)/17) = 11355539 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨29, 23304960, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 23304961 29 25 _ (by decide),
        show power 23304961 29 25 (23304961-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 23304961 29 25 _ (by decide),
        show power 23304961 29 25 ((23304961-1)/2) = 23304960 by decide +kernel]
theorem p11652481 : Nat.Prime 11652481 := by
  apply partial_lucas 11652481 36992 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 36992 = 17^2 * 2^7 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p17 h
    subst q
    refine ⟨2, 4047546, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 11652481 2 24 _ (by decide),
        show power 11652481 2 24 (11652481-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 11652481 2 24 _ (by decide),
        show power 11652481 2 24 ((11652481-1)/17) = 4047546 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨23, 11652480, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 11652481 23 24 _ (by decide),
        show power 11652481 23 24 (11652481-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 11652481 23 24 _ (by decide),
        show power 11652481 23 24 ((11652481-1)/2) = 11652480 by decide +kernel]
theorem p271560603605761 : Nat.Prime 271560603605761 := by
  apply partial_lucas 271560603605761 3367567009 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 3367567009 = 11652481^1 * 17^2 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p11652481 h
    subst q
    refine ⟨2, 250233856660126, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 271560603605761 2 48 _ (by decide),
        show power 271560603605761 2 48 (271560603605761-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 271560603605761 2 48 _ (by decide),
        show power 271560603605761 2 48 ((271560603605761-1)/11652481) = 250233856660126 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p17 h
    subst q
    refine ⟨2, 25426250182758, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 271560603605761 2 48 _ (by decide),
        show power 271560603605761 2 48 (271560603605761-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 271560603605761 2 48 _ (by decide),
        show power 271560603605761 2 48 ((271560603605761-1)/17) = 25426250182758 by decide +kernel]
theorem p181040402403841 : Nat.Prime 181040402403841 := by
  apply partial_lucas 181040402403841 5966070272 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 5966070272 = 11652481^1 * 2^9 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p11652481 h
    subst q
    refine ⟨2, 98296686860763, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 181040402403841 2 48 _ (by decide),
        show power 181040402403841 2 48 (181040402403841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 181040402403841 2 48 _ (by decide),
        show power 181040402403841 2 48 ((181040402403841-1)/11652481) = 98296686860763 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨11, 181040402403840, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 181040402403841 11 48 _ (by decide),
        show power 181040402403841 11 48 (181040402403841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 181040402403841 11 48 _ (by decide),
        show power 181040402403841 11 48 ((181040402403841-1)/2) = 181040402403840 by decide +kernel]
theorem p97 : Nat.Prime 97 := by norm_num
theorem p90017 : Nat.Prime 90017 := by
  apply partial_lucas 90017 3104 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 3104 = 97^1 * 2^5 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p97 h
    subst q
    refine ⟨2, 50358, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 90017 2 17 _ (by decide),
        show power 90017 2 17 (90017-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 90017 2 17 _ (by decide),
        show power 90017 2 17 ((90017-1)/97) = 50358 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨3, 90016, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 90017 3 17 _ (by decide),
        show power 90017 3 17 (90017-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 90017 3 17 _ (by decide),
        show power 90017 3 17 ((90017-1)/2) = 90016 by decide +kernel]
theorem p1800341 : Nat.Prime 1800341 := by
  apply partial_lucas 1800341 90017 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 90017 = 90017^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p90017 h
    subst q
    refine ⟨2, 1048576, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1800341 2 21 _ (by decide),
        show power 1800341 2 21 (1800341-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1800341 2 21 _ (by decide),
        show power 1800341 2 21 ((1800341-1)/90017) = 1048576 by decide +kernel]
theorem p68412959 : Nat.Prime 68412959 := by
  apply partial_lucas 68412959 1800341 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1800341 = 1800341^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1800341 h
    subst q
    refine ⟨2, 63050641, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 68412959 2 27 _ (by decide),
        show power 68412959 2 27 (68412959-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 68412959 2 27 _ (by decide),
        show power 68412959 2 27 ((68412959-1)/1800341) = 63050641 by decide +kernel]
theorem p617 : Nat.Prime 617 := by norm_num
theorem p2340166479567841 : Nat.Prime 2340166479567841 := by
  apply partial_lucas 2340166479567841 1110810397 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1110810397 = 1800341^1 * 617^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1800341 h
    subst q
    refine ⟨2, 1506143491635212, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2340166479567841 2 52 _ (by decide),
        show power 2340166479567841 2 52 (2340166479567841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2340166479567841 2 52 _ (by decide),
        show power 2340166479567841 2 52 ((2340166479567841-1)/1800341) = 1506143491635212 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p617 h
    subst q
    refine ⟨2, 174174203283341, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2340166479567841 2 52 _ (by decide),
        show power 2340166479567841 2 52 (2340166479567841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2340166479567841 2 52 _ (by decide),
        show power 2340166479567841 2 52 ((2340166479567841-1)/617) = 174174203283341 by decide +kernel]
theorem p1560110986378561 : Nat.Prime 1560110986378561 := by
  apply partial_lucas 1560110986378561 1110810397 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1110810397 = 1800341^1 * 617^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1800341 h
    subst q
    refine ⟨2, 571255366239121, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1560110986378561 2 51 _ (by decide),
        show power 1560110986378561 2 51 (1560110986378561-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1560110986378561 2 51 _ (by decide),
        show power 1560110986378561 2 51 ((1560110986378561-1)/1800341) = 571255366239121 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p617 h
    subst q
    refine ⟨2, 415397134969200, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1560110986378561 2 51 _ (by decide),
        show power 1560110986378561 2 51 (1560110986378561-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1560110986378561 2 51 _ (by decide),
        show power 1560110986378561 2 51 ((1560110986378561-1)/617) = 415397134969200 by decide +kernel]
theorem p68412961 : Nat.Prime 68412961 := by
  apply partial_lucas 68412961 19744 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 19744 = 617^1 * 2^5 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p617 h
    subst q
    refine ⟨2, 56432109, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 68412961 2 27 _ (by decide),
        show power 68412961 2 27 (68412961-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 68412961 2 27 _ (by decide),
        show power 68412961 2 27 ((68412961-1)/617) = 56432109 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨13, 68412960, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 68412961 13 27 _ (by decide),
        show power 68412961 13 27 (68412961-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 68412961 13 27 _ (by decide),
        show power 68412961 13 27 ((68412961-1)/2) = 68412960 by decide +kernel]
theorem p34206481 : Nat.Prime 34206481 := by
  apply partial_lucas 34206481 9872 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 9872 = 617^1 * 2^4 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p617 h
    subst q
    refine ⟨2, 25756189, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 34206481 2 26 _ (by decide),
        show power 34206481 2 26 (34206481-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 34206481 2 26 _ (by decide),
        show power 34206481 2 26 ((34206481-1)/617) = 25756189 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨19, 34206480, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 34206481 19 26 _ (by decide),
        show power 34206481 19 26 (34206481-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 34206481 19 26 _ (by decide),
        show power 34206481 19 26 ((34206481-1)/2) = 34206480 by decide +kernel]
theorem p2340166616393761 : Nat.Prime 2340166616393761 := by
  apply partial_lucas 2340166616393761 21105398777 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 21105398777 = 34206481^1 * 617^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p34206481 h
    subst q
    refine ⟨2, 408584371358569, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2340166616393761 2 52 _ (by decide),
        show power 2340166616393761 2 52 (2340166616393761-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2340166616393761 2 52 _ (by decide),
        show power 2340166616393761 2 52 ((2340166616393761-1)/34206481) = 408584371358569 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p617 h
    subst q
    refine ⟨2, 1586873656619394, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 2340166616393761 2 52 _ (by decide),
        show power 2340166616393761 2 52 (2340166616393761-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 2340166616393761 2 52 _ (by decide),
        show power 2340166616393761 2 52 ((2340166616393761-1)/617) = 1586873656619394 by decide +kernel]
theorem p1560111077595841 : Nat.Prime 1560111077595841 := by
  apply partial_lucas 1560111077595841 21105398777 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 21105398777 = 34206481^1 * 617^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p34206481 h
    subst q
    refine ⟨2, 961377160520317, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1560111077595841 2 51 _ (by decide),
        show power 1560111077595841 2 51 (1560111077595841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1560111077595841 2 51 _ (by decide),
        show power 1560111077595841 2 51 ((1560111077595841-1)/34206481) = 961377160520317 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p617 h
    subst q
    refine ⟨2, 501808123111293, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1560111077595841 2 51 _ (by decide),
        show power 1560111077595841 2 51 (1560111077595841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1560111077595841 2 51 _ (by decide),
        show power 1560111077595841 2 51 ((1560111077595841-1)/617) = 501808123111293 by decide +kernel]
theorem p79 : Nat.Prime 79 := by norm_num
theorem p12641 : Nat.Prime 12641 := by
  apply partial_lucas 12641 2528 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 2528 = 79^1 * 2^5 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p79 h
    subst q
    refine ⟨2, 7451, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 12641 2 14 _ (by decide),
        show power 12641 2 14 (12641-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 12641 2 14 _ (by decide),
        show power 12641 2 14 ((12641-1)/79) = 7451 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨3, 12640, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 12641 3 14 _ (by decide),
        show power 12641 3 14 (12641-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 12641 3 14 _ (by decide),
        show power 12641 3 14 ((12641-1)/2) = 12640 by decide +kernel]
theorem p1618049 : Nat.Prime 1618049 := by
  apply partial_lucas 1618049 12641 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 12641 = 12641^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p12641 h
    subst q
    refine ⟨2, 700237, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1618049 2 21 _ (by decide),
        show power 1618049 2 21 (1618049-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1618049 2 21 _ (by decide),
        show power 1618049 2 21 ((1618049-1)/12641) = 700237 by decide +kernel]
theorem p100319039 : Nat.Prime 100319039 := by
  apply partial_lucas 100319039 1618049 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1618049 = 1618049^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1618049 h
    subst q
    refine ⟨2, 42698190, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 100319039 2 27 _ (by decide),
        show power 100319039 2 27 (100319039-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 100319039 2 27 _ (by decide),
        show power 100319039 2 27 ((100319039-1)/1618049) = 42698190 by decide +kernel]
theorem p5031954792941761 : Nat.Prime 5031954792941761 := by
  apply partial_lucas 5031954792941761 1105127467 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1105127467 = 1618049^1 * 683^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1618049 h
    subst q
    refine ⟨2, 1956109839531578, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 5031954792941761 2 53 _ (by decide),
        show power 5031954792941761 2 53 (5031954792941761-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 5031954792941761 2 53 _ (by decide),
        show power 5031954792941761 2 53 ((5031954792941761-1)/1618049) = 1956109839531578 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p683 h
    subst q
    refine ⟨2, 4436625675350174, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 5031954792941761 2 53 _ (by decide),
        show power 5031954792941761 2 53 (5031954792941761-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 5031954792941761 2 53 _ (by decide),
        show power 5031954792941761 2 53 ((5031954792941761-1)/683) = 4436625675350174 by decide +kernel]
theorem p3354636528627841 : Nat.Prime 3354636528627841 := by
  apply partial_lucas 3354636528627841 1105127467 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1105127467 = 1618049^1 * 683^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1618049 h
    subst q
    refine ⟨2, 2865857548808106, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3354636528627841 2 52 _ (by decide),
        show power 3354636528627841 2 52 (3354636528627841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3354636528627841 2 52 _ (by decide),
        show power 3354636528627841 2 52 ((3354636528627841-1)/1618049) = 2865857548808106 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p683 h
    subst q
    refine ⟨2, 1807060885843777, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3354636528627841 2 52 _ (by decide),
        show power 3354636528627841 2 52 (3354636528627841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3354636528627841 2 52 _ (by decide),
        show power 3354636528627841 2 52 ((3354636528627841-1)/683) = 1807060885843777 by decide +kernel]
theorem p100319041 : Nat.Prime 100319041 := by
  apply partial_lucas 100319041 43712 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 43712 = 683^1 * 2^6 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p683 h
    subst q
    refine ⟨2, 13423145, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 100319041 2 27 _ (by decide),
        show power 100319041 2 27 (100319041-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 100319041 2 27 _ (by decide),
        show power 100319041 2 27 ((100319041-1)/683) = 13423145 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨19, 100319040, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 100319041 19 27 _ (by decide),
        show power 100319041 19 27 (100319041-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 100319041 19 27 _ (by decide),
        show power 100319041 19 27 ((100319041-1)/2) = 100319040 by decide +kernel]
theorem p479 : Nat.Prime 479 := by norm_num
theorem p90053 : Nat.Prime 90053 := by
  apply partial_lucas 90053 479 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 479 = 479^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p479 h
    subst q
    refine ⟨2, 83792, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 90053 2 17 _ (by decide),
        show power 90053 2 17 (90053-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 90053 2 17 _ (by decide),
        show power 90053 2 17 ((90053-1)/479) = 83792 by decide +kernel]
theorem p557 : Nat.Prime 557 := by norm_num
theorem p5031954993579841 : Nat.Prime 5031954993579841 := by
  apply partial_lucas 5031954993579841 34258952843 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 34258952843 = 90053^1 * 683^1 * 557^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p90053 h
    subst q
    refine ⟨2, 4269600224242259, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 5031954993579841 2 53 _ (by decide),
        show power 5031954993579841 2 53 (5031954993579841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 5031954993579841 2 53 _ (by decide),
        show power 5031954993579841 2 53 ((5031954993579841-1)/90053) = 4269600224242259 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p683 h
    subst q
    refine ⟨2, 400301062588217, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 5031954993579841 2 53 _ (by decide),
        show power 5031954993579841 2 53 (5031954993579841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 5031954993579841 2 53 _ (by decide),
        show power 5031954993579841 2 53 ((5031954993579841-1)/683) = 400301062588217 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p557 h
    subst q
    refine ⟨2, 840949955286807, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 5031954993579841 2 53 _ (by decide),
        show power 5031954993579841 2 53 (5031954993579841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 5031954993579841 2 53 _ (by decide),
        show power 5031954993579841 2 53 ((5031954993579841-1)/557) = 840949955286807 by decide +kernel]
theorem p3354636662386561 : Nat.Prime 3354636662386561 := by
  apply partial_lucas 3354636662386561 61506199 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 61506199 = 90053^1 * 683^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p90053 h
    subst q
    refine ⟨2, 1010726750235735, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3354636662386561 2 52 _ (by decide),
        show power 3354636662386561 2 52 (3354636662386561-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3354636662386561 2 52 _ (by decide),
        show power 3354636662386561 2 52 ((3354636662386561-1)/90053) = 1010726750235735 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p683 h
    subst q
    refine ⟨2, 1303133142285569, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 3354636662386561 2 52 _ (by decide),
        show power 3354636662386561 2 52 (3354636662386561-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 3354636662386561 2 52 _ (by decide),
        show power 3354636662386561 2 52 ((3354636662386561-1)/683) = 1303133142285569 by decide +kernel]
theorem p2531 : Nat.Prime 2531 := by norm_num
theorem p71 : Nat.Prime 71 := by norm_num
theorem p118243259 : Nat.Prime 118243259 := by
  apply partial_lucas 118243259 179701 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 179701 = 2531^1 * 71^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2531 h
    subst q
    refine ⟨2, 29988993, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 118243259 2 27 _ (by decide),
        show power 118243259 2 27 (118243259-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 118243259 2 27 _ (by decide),
        show power 118243259 2 27 ((118243259-1)/2531) = 29988993 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p71 h
    subst q
    refine ⟨2, 70530351, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 118243259 2 27 _ (by decide),
        show power 118243259 2 27 (118243259-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 118243259 2 27 _ (by decide),
        show power 118243259 2 27 ((118243259-1)/71) = 70530351 by decide +kernel]
theorem p271 : Nat.Prime 271 := by norm_num
theorem p101 : Nat.Prime 101 := by norm_num
theorem p218969 : Nat.Prime 218969 := by
  apply partial_lucas 218969 27371 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 27371 = 271^1 * 101^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p271 h
    subst q
    refine ⟨2, 20164, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 218969 2 18 _ (by decide),
        show power 218969 2 18 (218969-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 218969 2 18 _ (by decide),
        show power 218969 2 18 ((218969-1)/271) = 20164 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p101 h
    subst q
    refine ⟨2, 175873, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 218969 2 18 _ (by decide),
        show power 218969 2 18 (218969-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 218969 2 18 _ (by decide),
        show power 218969 2 18 ((218969-1)/101) = 175873 by decide +kernel]
theorem p6990734149470541 : Nat.Prime 6990734149470541 := by
  apply partial_lucas 6990734149470541 554210539 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 554210539 = 218969^1 * 2531^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p218969 h
    subst q
    refine ⟨2, 2622341314958061, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6990734149470541 2 53 _ (by decide),
        show power 6990734149470541 2 53 (6990734149470541-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6990734149470541 2 53 _ (by decide),
        show power 6990734149470541 2 53 ((6990734149470541-1)/218969) = 2622341314958061 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2531 h
    subst q
    refine ⟨2, 498276272449958, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6990734149470541 2 53 _ (by decide),
        show power 6990734149470541 2 53 (6990734149470541-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6990734149470541 2 53 _ (by decide),
        show power 6990734149470541 2 53 ((6990734149470541-1)/2531) = 498276272449958 by decide +kernel]
theorem p4660489432980361 : Nat.Prime 4660489432980361 := by
  apply partial_lucas 4660489432980361 554210539 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 554210539 = 218969^1 * 2531^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p218969 h
    subst q
    refine ⟨2, 2670235468307091, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4660489432980361 2 53 _ (by decide),
        show power 4660489432980361 2 53 (4660489432980361-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4660489432980361 2 53 _ (by decide),
        show power 4660489432980361 2 53 ((4660489432980361-1)/218969) = 2670235468307091 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2531 h
    subst q
    refine ⟨2, 3911486619649211, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4660489432980361 2 53 _ (by decide),
        show power 4660489432980361 2 53 (4660489432980361-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4660489432980361 2 53 _ (by decide),
        show power 4660489432980361 2 53 ((4660489432980361-1)/2531) = 3911486619649211 by decide +kernel]
theorem p118243261 : Nat.Prime 118243261 := by
  apply partial_lucas 118243261 218969 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 218969 = 218969^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p218969 h
    subst q
    refine ⟨2, 116668741, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 118243261 2 27 _ (by decide),
        show power 118243261 2 27 (118243261-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 118243261 2 27 _ (by decide),
        show power 118243261 2 27 ((118243261-1)/218969) = 116668741 by decide +kernel]
theorem p313 : Nat.Prime 313 := by norm_num
theorem p6990734385957061 : Nat.Prime 6990734385957061 := by
  apply partial_lucas 6990734385957061 18573607487 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 18573607487 = 218969^1 * 313^1 * 271^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p218969 h
    subst q
    refine ⟨2, 5175428170896177, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6990734385957061 2 53 _ (by decide),
        show power 6990734385957061 2 53 (6990734385957061-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6990734385957061 2 53 _ (by decide),
        show power 6990734385957061 2 53 ((6990734385957061-1)/218969) = 5175428170896177 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p313 h
    subst q
    refine ⟨2, 1218979150260855, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6990734385957061 2 53 _ (by decide),
        show power 6990734385957061 2 53 (6990734385957061-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6990734385957061 2 53 _ (by decide),
        show power 6990734385957061 2 53 ((6990734385957061-1)/313) = 1218979150260855 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p271 h
    subst q
    refine ⟨2, 5927054789697257, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 6990734385957061 2 53 _ (by decide),
        show power 6990734385957061 2 53 (6990734385957061-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 6990734385957061 2 53 _ (by decide),
        show power 6990734385957061 2 53 ((6990734385957061-1)/271) = 5927054789697257 by decide +kernel]
theorem p4660489590638041 : Nat.Prime 4660489590638041 := by
  apply partial_lucas 4660489590638041 68537297 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 68537297 = 218969^1 * 313^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p218969 h
    subst q
    refine ⟨2, 2426050888000282, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4660489590638041 2 53 _ (by decide),
        show power 4660489590638041 2 53 (4660489590638041-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4660489590638041 2 53 _ (by decide),
        show power 4660489590638041 2 53 ((4660489590638041-1)/218969) = 2426050888000282 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p313 h
    subst q
    refine ⟨2, 2178769779740627, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 4660489590638041 2 53 _ (by decide),
        show power 4660489590638041 2 53 (4660489590638041-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 4660489590638041 2 53 _ (by decide),
        show power 4660489590638041 2 53 ((4660489590638041-1)/313) = 2178769779740627 by decide +kernel]
theorem p197 : Nat.Prime 197 := by norm_num
theorem p110321 : Nat.Prime 110321 := by
  apply partial_lucas 110321 3152 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 3152 = 197^1 * 2^4 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p197 h
    subst q
    refine ⟨2, 19434, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 110321 2 17 _ (by decide),
        show power 110321 2 17 (110321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 110321 2 17 _ (by decide),
        show power 110321 2 17 ((110321-1)/197) = 19434 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨3, 110320, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 110321 3 17 _ (by decide),
        show power 110321 3 17 (110321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 110321 3 17 _ (by decide),
        show power 110321 3 17 ((110321-1)/2) = 110320 by decide +kernel]
theorem p123338879 : Nat.Prime 123338879 := by
  apply partial_lucas 123338879 110321 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 110321 = 110321^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p110321 h
    subst q
    refine ⟨2, 22323572, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 123338879 2 27 _ (by decide),
        show power 123338879 2 27 (123338879-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 123338879 2 27 _ (by decide),
        show power 123338879 2 27 ((123338879-1)/110321) = 22323572 by decide +kernel]
theorem p7 : Nat.Prime 7 := by norm_num
theorem p7606239536488321 : Nat.Prime 7606239536488321 := by
  apply partial_lucas 7606239536488321 691933312 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 691933312 = 110321^1 * 2^7 * 7^2 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p110321 h
    subst q
    refine ⟨2, 7463318723575447, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7606239536488321 2 53 _ (by decide),
        show power 7606239536488321 2 53 (7606239536488321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7606239536488321 2 53 _ (by decide),
        show power 7606239536488321 2 53 ((7606239536488321-1)/110321) = 7463318723575447 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨17, 7606239536488320, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7606239536488321 17 53 _ (by decide),
        show power 7606239536488321 17 53 (7606239536488321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7606239536488321 17 53 _ (by decide),
        show power 7606239536488321 17 53 ((7606239536488321-1)/2) = 7606239536488320 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨3, 1163965211806094, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7606239536488321 3 53 _ (by decide),
        show power 7606239536488321 3 53 (7606239536488321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7606239536488321 3 53 _ (by decide),
        show power 7606239536488321 3 53 ((7606239536488321-1)/7) = 1163965211806094 by decide +kernel]
theorem p5070826357658881 : Nat.Prime 5070826357658881 := by
  apply partial_lucas 5070826357658881 1383866624 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1383866624 = 110321^1 * 2^8 * 7^2 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p110321 h
    subst q
    refine ⟨2, 4974020160802794, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 5070826357658881 2 53 _ (by decide),
        show power 5070826357658881 2 53 (5070826357658881-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 5070826357658881 2 53 _ (by decide),
        show power 5070826357658881 2 53 ((5070826357658881-1)/110321) = 4974020160802794 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨11, 5070826357658880, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 5070826357658881 11 53 _ (by decide),
        show power 5070826357658881 11 53 (5070826357658881-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 5070826357658881 11 53 _ (by decide),
        show power 5070826357658881 11 53 ((5070826357658881-1)/2) = 5070826357658880 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨2, 1430637932907160, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 5070826357658881 2 53 _ (by decide),
        show power 5070826357658881 2 53 (5070826357658881-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 5070826357658881 2 53 _ (by decide),
        show power 5070826357658881 2 53 ((5070826357658881-1)/7) = 1430637932907160 by decide +kernel]
theorem p23 : Nat.Prime 23 := by norm_num
theorem p123338881 : Nat.Prime 123338881 := by
  apply partial_lucas 123338881 144256 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 144256 = 2^7 * 7^2 * 23^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨11, 123338880, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 123338881 11 27 _ (by decide),
        show power 123338881 11 27 (123338881-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 123338881 11 27 _ (by decide),
        show power 123338881 11 27 ((123338881-1)/2) = 123338880 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨2, 108838665, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 123338881 2 27 _ (by decide),
        show power 123338881 2 27 (123338881-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 123338881 2 27 _ (by decide),
        show power 123338881 2 27 ((123338881-1)/7) = 108838665 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p23 h
    subst q
    refine ⟨2, 20664968, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 123338881 2 27 _ (by decide),
        show power 123338881 2 27 (123338881-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 123338881 2 27 _ (by decide),
        show power 123338881 2 27 ((123338881-1)/23) = 20664968 by decide +kernel]
theorem p61669441 : Nat.Prime 61669441 := by
  apply partial_lucas 61669441 72128 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 72128 = 2^6 * 7^2 * 23^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨13, 61669440, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 61669441 13 26 _ (by decide),
        show power 61669441 13 26 (61669441-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 61669441 13 26 _ (by decide),
        show power 61669441 13 26 ((61669441-1)/2) = 61669440 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨3, 53371907, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 61669441 3 26 _ (by decide),
        show power 61669441 3 26 (61669441-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 61669441 3 26 _ (by decide),
        show power 61669441 3 26 ((61669441-1)/7) = 53371907 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p23 h
    subst q
    refine ⟨2, 53894949, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 61669441 2 26 _ (by decide),
        show power 61669441 2 26 (61669441-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 61669441 2 26 _ (by decide),
        show power 61669441 2 26 ((61669441-1)/23) = 53894949 by decide +kernel]
theorem p7606239783166081 : Nat.Prime 7606239783166081 := by
  apply partial_lucas 7606239783166081 7893688448 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 7893688448 = 61669441^1 * 2^7 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p61669441 h
    subst q
    refine ⟨2, 679046626901899, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7606239783166081 2 53 _ (by decide),
        show power 7606239783166081 2 53 (7606239783166081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7606239783166081 2 53 _ (by decide),
        show power 7606239783166081 2 53 ((7606239783166081-1)/61669441) = 679046626901899 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨11, 7606239783166080, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7606239783166081 11 53 _ (by decide),
        show power 7606239783166081 11 53 (7606239783166081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7606239783166081 11 53 _ (by decide),
        show power 7606239783166081 11 53 ((7606239783166081-1)/2) = 7606239783166080 by decide +kernel]
theorem p5070826522110721 : Nat.Prime 5070826522110721 := by
  apply partial_lucas 5070826522110721 15787376896 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 15787376896 = 61669441^1 * 2^8 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p61669441 h
    subst q
    refine ⟨2, 3828927123732858, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 5070826522110721 2 53 _ (by decide),
        show power 5070826522110721 2 53 (5070826522110721-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 5070826522110721 2 53 _ (by decide),
        show power 5070826522110721 2 53 ((5070826522110721-1)/61669441) = 3828927123732858 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨13, 5070826522110720, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 5070826522110721 13 53 _ (by decide),
        show power 5070826522110721 13 53 (5070826522110721-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 5070826522110721 13 53 _ (by decide),
        show power 5070826522110721 13 53 ((5070826522110721-1)/2) = 5070826522110720 by decide +kernel]
theorem p761 : Nat.Prime 761 := by norm_num
theorem p199 : Nat.Prime 199 := by norm_num
theorem p1817269 : Nat.Prime 1817269 := by
  apply partial_lucas 1817269 151439 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 151439 = 761^1 * 199^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p761 h
    subst q
    refine ⟨2, 364773, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1817269 2 21 _ (by decide),
        show power 1817269 2 21 (1817269-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1817269 2 21 _ (by decide),
        show power 1817269 2 21 ((1817269-1)/761) = 364773 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p199 h
    subst q
    refine ⟨2, 983796, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1817269 2 21 _ (by decide),
        show power 1817269 2 21 (1817269-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1817269 2 21 _ (by decide),
        show power 1817269 2 21 ((1817269-1)/199) = 983796 by decide +kernel]
theorem p149016059 : Nat.Prime 149016059 := by
  apply partial_lucas 149016059 1817269 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1817269 = 1817269^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1817269 h
    subst q
    refine ⟨2, 80528906, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 149016059 2 28 _ (by decide),
        show power 149016059 2 28 (149016059-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 149016059 2 28 _ (by decide),
        show power 149016059 2 28 ((149016059-1)/1817269) = 80528906 by decide +kernel]
theorem p1873 : Nat.Prime 1873 := by norm_num
theorem p827867 : Nat.Prime 827867 := by
  apply partial_lucas 827867 1873 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1873 = 1873^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1873 h
    subst q
    refine ⟨2, 111137, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 827867 2 20 _ (by decide),
        show power 827867 2 20 (827867-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 827867 2 20 _ (by decide),
        show power 827867 2 20 ((827867-1)/1873) = 111137 by decide +kernel]
theorem p11102892919945741 : Nat.Prime 11102892919945741 := by
  apply partial_lucas 11102892919945741 1504457035223 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1504457035223 = 1817269^1 * 827867^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1817269 h
    subst q
    refine ⟨2, 3346851634970139, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 11102892919945741 2 54 _ (by decide),
        show power 11102892919945741 2 54 (11102892919945741-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 11102892919945741 2 54 _ (by decide),
        show power 11102892919945741 2 54 ((11102892919945741-1)/1817269) = 3346851634970139 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p827867 h
    subst q
    refine ⟨2, 346572601947717, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 11102892919945741 2 54 _ (by decide),
        show power 11102892919945741 2 54 (11102892919945741-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 11102892919945741 2 54 _ (by decide),
        show power 11102892919945741 2 54 ((11102892919945741-1)/827867) = 346572601947717 by decide +kernel]
theorem p7401928613297161 : Nat.Prime 7401928613297161 := by
  apply partial_lucas 7401928613297161 1504457035223 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1504457035223 = 1817269^1 * 827867^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1817269 h
    subst q
    refine ⟨2, 1651599131969772, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7401928613297161 2 53 _ (by decide),
        show power 7401928613297161 2 53 (7401928613297161-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7401928613297161 2 53 _ (by decide),
        show power 7401928613297161 2 53 ((7401928613297161-1)/1817269) = 1651599131969772 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p827867 h
    subst q
    refine ⟨2, 5984931915925604, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7401928613297161 2 53 _ (by decide),
        show power 7401928613297161 2 53 (7401928613297161-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7401928613297161 2 53 _ (by decide),
        show power 7401928613297161 2 53 ((7401928613297161-1)/827867) = 5984931915925604 by decide +kernel]
theorem p149016061 : Nat.Prime 149016061 := by
  apply partial_lucas 149016061 827867 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 827867 = 827867^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p827867 h
    subst q
    refine ⟨2, 7039921, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 149016061 2 28 _ (by decide),
        show power 149016061 2 28 (149016061-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 149016061 2 28 _ (by decide),
        show power 149016061 2 28 ((149016061-1)/827867) = 7039921 by decide +kernel]
theorem p859 : Nat.Prime 859 := by norm_num
theorem p41233 : Nat.Prime 41233 := by
  apply partial_lucas 41233 859 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 859 = 859^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p859 h
    subst q
    refine ⟨2, 21997, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 41233 2 16 _ (by decide),
        show power 41233 2 16 (41233-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 41233 2 16 _ (by decide),
        show power 41233 2 16 ((41233-1)/859) = 21997 by decide +kernel]
theorem p11102893217977861 : Nat.Prime 11102893217977861 := by
  apply partial_lucas 11102893217977861 34135440011 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 34135440011 = 827867^1 * 41233^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p827867 h
    subst q
    refine ⟨2, 9497336104851682, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 11102893217977861 2 54 _ (by decide),
        show power 11102893217977861 2 54 (11102893217977861-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 11102893217977861 2 54 _ (by decide),
        show power 11102893217977861 2 54 ((11102893217977861-1)/827867) = 9497336104851682 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p41233 h
    subst q
    refine ⟨2, 1177519498413306, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 11102893217977861 2 54 _ (by decide),
        show power 11102893217977861 2 54 (11102893217977861-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 11102893217977861 2 54 _ (by decide),
        show power 11102893217977861 2 54 ((11102893217977861-1)/41233) = 1177519498413306 by decide +kernel]
theorem p7401928811985241 : Nat.Prime 7401928811985241 := by
  apply partial_lucas 7401928811985241 34135440011 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 34135440011 = 827867^1 * 41233^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p827867 h
    subst q
    refine ⟨2, 3455925717926554, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7401928811985241 2 53 _ (by decide),
        show power 7401928811985241 2 53 (7401928811985241-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7401928811985241 2 53 _ (by decide),
        show power 7401928811985241 2 53 ((7401928811985241-1)/827867) = 3455925717926554 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p41233 h
    subst q
    refine ⟨2, 4959536161664416, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7401928811985241 2 53 _ (by decide),
        show power 7401928811985241 2 53 (7401928811985241-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7401928811985241 2 53 _ (by decide),
        show power 7401928811985241 2 53 ((7401928811985241-1)/41233) = 4959536161664416 by decide +kernel]
theorem p4153 : Nat.Prime 4153 := by norm_num
theorem p769 : Nat.Prime 769 := by norm_num
theorem p204394049 : Nat.Prime 204394049 := by
  apply partial_lucas 204394049 3193657 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 3193657 = 4153^1 * 769^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p4153 h
    subst q
    refine ⟨2, 58746413, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 204394049 2 28 _ (by decide),
        show power 204394049 2 28 (204394049-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 204394049 2 28 _ (by decide),
        show power 204394049 2 28 ((204394049-1)/4153) = 58746413 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p769 h
    subst q
    refine ⟨2, 45614742, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 204394049 2 28 _ (by decide),
        show power 204394049 2 28 (204394049-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 204394049 2 28 _ (by decide),
        show power 204394049 2 28 ((204394049-1)/769) = 45614742 by decide +kernel]
theorem p20888463633307201 : Nat.Prime 20888463633307201 := by
  apply partial_lucas 20888463633307201 1606409471 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1606409471 = 4153^1 * 769^1 * 503^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p4153 h
    subst q
    refine ⟨2, 11989887897878339, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 20888463633307201 2 55 _ (by decide),
        show power 20888463633307201 2 55 (20888463633307201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 20888463633307201 2 55 _ (by decide),
        show power 20888463633307201 2 55 ((20888463633307201-1)/4153) = 11989887897878339 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p769 h
    subst q
    refine ⟨2, 13643949464225017, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 20888463633307201 2 55 _ (by decide),
        show power 20888463633307201 2 55 (20888463633307201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 20888463633307201 2 55 _ (by decide),
        show power 20888463633307201 2 55 ((20888463633307201-1)/769) = 13643949464225017 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p503 h
    subst q
    refine ⟨2, 7734228505704737, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 20888463633307201 2 55 _ (by decide),
        show power 20888463633307201 2 55 (20888463633307201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 20888463633307201 2 55 _ (by decide),
        show power 20888463633307201 2 55 ((20888463633307201-1)/503) = 7734228505704737 by decide +kernel]
theorem p13925642422204801 : Nat.Prime 13925642422204801 := by
  apply partial_lucas 13925642422204801 1606409471 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1606409471 = 4153^1 * 769^1 * 503^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p4153 h
    subst q
    refine ⟨2, 620681865810297, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 13925642422204801 2 54 _ (by decide),
        show power 13925642422204801 2 54 (13925642422204801-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 13925642422204801 2 54 _ (by decide),
        show power 13925642422204801 2 54 ((13925642422204801-1)/4153) = 620681865810297 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p769 h
    subst q
    refine ⟨2, 2177303248706578, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 13925642422204801 2 54 _ (by decide),
        show power 13925642422204801 2 54 (13925642422204801-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 13925642422204801 2 54 _ (by decide),
        show power 13925642422204801 2 54 ((13925642422204801-1)/769) = 2177303248706578 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p503 h
    subst q
    refine ⟨2, 5389285341559541, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 13925642422204801 2 54 _ (by decide),
        show power 13925642422204801 2 54 (13925642422204801-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 13925642422204801 2 54 _ (by decide),
        show power 13925642422204801 2 54 ((13925642422204801-1)/503) = 5389285341559541 by decide +kernel]
theorem p43 : Nat.Prime 43 := by norm_num
theorem p204394051 : Nat.Prime 204394051 := by
  apply partial_lucas 204394051 21629 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 21629 = 503^1 * 43^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p503 h
    subst q
    refine ⟨2, 4166876, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 204394051 2 28 _ (by decide),
        show power 204394051 2 28 (204394051-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 204394051 2 28 _ (by decide),
        show power 204394051 2 28 ((204394051-1)/503) = 4166876 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p43 h
    subst q
    refine ⟨2, 59702060, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 204394051 2 28 _ (by decide),
        show power 204394051 2 28 (204394051-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 204394051 2 28 _ (by decide),
        show power 204394051 2 28 ((204394051-1)/43) = 59702060 by decide +kernel]
theorem p51098513 : Nat.Prime 51098513 := by
  apply partial_lucas 51098513 3193657 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 3193657 = 4153^1 * 769^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p4153 h
    subst q
    refine ⟨2, 545088, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 51098513 2 26 _ (by decide),
        show power 51098513 2 26 (51098513-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 51098513 2 26 _ (by decide),
        show power 51098513 2 26 ((51098513-1)/4153) = 545088 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p769 h
    subst q
    refine ⟨2, 45856830, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 51098513 2 26 _ (by decide),
        show power 51098513 2 26 (51098513-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 51098513 2 26 _ (by decide),
        show power 51098513 2 26 ((51098513-1)/769) = 45856830 by decide +kernel]
theorem p20888464042095301 : Nat.Prime 20888464042095301 := by
  apply partial_lucas 20888464042095301 25702552039 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 25702552039 = 51098513^1 * 503^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p51098513 h
    subst q
    refine ⟨2, 4393226719355647, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 20888464042095301 2 55 _ (by decide),
        show power 20888464042095301 2 55 (20888464042095301-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 20888464042095301 2 55 _ (by decide),
        show power 20888464042095301 2 55 ((20888464042095301-1)/51098513) = 4393226719355647 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p503 h
    subst q
    refine ⟨2, 9024220334324017, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 20888464042095301 2 55 _ (by decide),
        show power 20888464042095301 2 55 (20888464042095301-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 20888464042095301 2 55 _ (by decide),
        show power 20888464042095301 2 55 ((20888464042095301-1)/503) = 9024220334324017 by decide +kernel]
theorem p13925642694730201 : Nat.Prime 13925642694730201 := by
  apply partial_lucas 13925642694730201 25702552039 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 25702552039 = 51098513^1 * 503^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p51098513 h
    subst q
    refine ⟨2, 4614728020158878, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 13925642694730201 2 54 _ (by decide),
        show power 13925642694730201 2 54 (13925642694730201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 13925642694730201 2 54 _ (by decide),
        show power 13925642694730201 2 54 ((13925642694730201-1)/51098513) = 4614728020158878 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p503 h
    subst q
    refine ⟨2, 5609532056767714, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 13925642694730201 2 54 _ (by decide),
        show power 13925642694730201 2 54 (13925642694730201-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 13925642694730201 2 54 _ (by decide),
        show power 13925642694730201 2 54 ((13925642694730201-1)/503) = 5609532056767714 by decide +kernel]
theorem p53 : Nat.Prime 53 := by norm_num
theorem p11 : Nat.Prime 11 := by norm_num
theorem p146917 : Nat.Prime 146917 := by
  apply partial_lucas 146917 583 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 583 = 53^1 * 11^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p53 h
    subst q
    refine ⟨2, 17093, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 146917 2 18 _ (by decide),
        show power 146917 2 18 (146917-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 146917 2 18 _ (by decide),
        show power 146917 2 18 ((146917-1)/53) = 17093 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p11 h
    subst q
    refine ⟨2, 96372, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 146917 2 18 _ (by decide),
        show power 146917 2 18 (146917-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 146917 2 18 _ (by decide),
        show power 146917 2 18 ((146917-1)/11) = 96372 by decide +kernel]
theorem p256223249 : Nat.Prime 256223249 := by
  apply partial_lucas 256223249 146917 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 146917 = 146917^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p146917 h
    subst q
    refine ⟨2, 104944012, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 256223249 2 28 _ (by decide),
        show power 256223249 2 28 (256223249-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 256223249 2 28 _ (by decide),
        show power 256223249 2 28 ((256223249-1)/146917) = 104944012 by decide +kernel]
theorem p3163 : Nat.Prime 3163 := by norm_num
theorem p12653 : Nat.Prime 12653 := by
  apply partial_lucas 12653 3163 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 3163 = 3163^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3163 h
    subst q
    refine ⟨2, 16, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 12653 2 14 _ (by decide),
        show power 12653 2 14 (12653-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 12653 2 14 _ (by decide),
        show power 12653 2 14 ((12653-1)/3163) = 16 by decide +kernel]
theorem p32825176664058001 : Nat.Prime 32825176664058001 := by
  apply partial_lucas 32825176664058001 1858940801 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1858940801 = 146917^1 * 12653^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p146917 h
    subst q
    refine ⟨2, 3473505575547133, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 32825176664058001 2 55 _ (by decide),
        show power 32825176664058001 2 55 (32825176664058001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 32825176664058001 2 55 _ (by decide),
        show power 32825176664058001 2 55 ((32825176664058001-1)/146917) = 3473505575547133 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p12653 h
    subst q
    refine ⟨2, 10341862078170987, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 32825176664058001 2 55 _ (by decide),
        show power 32825176664058001 2 55 (32825176664058001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 32825176664058001 2 55 _ (by decide),
        show power 32825176664058001 2 55 ((32825176664058001-1)/12653) = 10341862078170987 by decide +kernel]
theorem p21883451109372001 : Nat.Prime 21883451109372001 := by
  apply partial_lucas 21883451109372001 1858940801 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1858940801 = 146917^1 * 12653^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p146917 h
    subst q
    refine ⟨2, 935404862799170, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 21883451109372001 2 55 _ (by decide),
        show power 21883451109372001 2 55 (21883451109372001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 21883451109372001 2 55 _ (by decide),
        show power 21883451109372001 2 55 ((21883451109372001-1)/146917) = 935404862799170 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p12653 h
    subst q
    refine ⟨2, 4749601829404595, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 21883451109372001 2 55 _ (by decide),
        show power 21883451109372001 2 55 (21883451109372001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 21883451109372001 2 55 _ (by decide),
        show power 21883451109372001 2 55 ((21883451109372001-1)/12653) = 4749601829404595 by decide +kernel]
theorem p256223251 : Nat.Prime 256223251 := by
  apply partial_lucas 256223251 1581625 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1581625 = 12653^1 * 5^3 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p12653 h
    subst q
    refine ⟨2, 234197496, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 256223251 2 28 _ (by decide),
        show power 256223251 2 28 (256223251-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 256223251 2 28 _ (by decide),
        show power 256223251 2 28 ((256223251-1)/12653) = 234197496 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5 h
    subst q
    refine ⟨2, 111027592, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 256223251 2 28 _ (by decide),
        show power 256223251 2 28 (256223251-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 256223251 2 28 _ (by decide),
        show power 256223251 2 28 ((256223251-1)/5) = 111027592 by decide +kernel]
theorem p59 : Nat.Prime 59 := by norm_num
theorem p29 : Nat.Prime 29 := by norm_num
theorem p10267 : Nat.Prime 10267 := by
  apply partial_lucas 10267 1711 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1711 = 59^1 * 29^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p59 h
    subst q
    refine ⟨2, 1112, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 10267 2 14 _ (by decide),
        show power 10267 2 14 (10267-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 10267 2 14 _ (by decide),
        show power 10267 2 14 ((10267-1)/59) = 1112 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p29 h
    subst q
    refine ⟨2, 780, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 10267 2 14 _ (by decide),
        show power 10267 2 14 (10267-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 10267 2 14 _ (by decide),
        show power 10267 2 14 ((10267-1)/29) = 780 by decide +kernel]
theorem p367 : Nat.Prime 367 := by norm_num
theorem p32825177176504501 : Nat.Prime 32825177176504501 := by
  apply partial_lucas 32825177176504501 47676364817 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 47676364817 = 12653^1 * 10267^1 * 367^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p12653 h
    subst q
    refine ⟨2, 25103166550071146, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 32825177176504501 2 55 _ (by decide),
        show power 32825177176504501 2 55 (32825177176504501-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 32825177176504501 2 55 _ (by decide),
        show power 32825177176504501 2 55 ((32825177176504501-1)/12653) = 25103166550071146 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p10267 h
    subst q
    refine ⟨2, 1153108489921145, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 32825177176504501 2 55 _ (by decide),
        show power 32825177176504501 2 55 (32825177176504501-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 32825177176504501 2 55 _ (by decide),
        show power 32825177176504501 2 55 ((32825177176504501-1)/10267) = 1153108489921145 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p367 h
    subst q
    refine ⟨2, 27683224652923325, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 32825177176504501 2 55 _ (by decide),
        show power 32825177176504501 2 55 (32825177176504501-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 32825177176504501 2 55 _ (by decide),
        show power 32825177176504501 2 55 ((32825177176504501-1)/367) = 27683224652923325 by decide +kernel]
theorem p21883451451003001 : Nat.Prime 21883451451003001 := by
  apply partial_lucas 21883451451003001 47676364817 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 47676364817 = 12653^1 * 10267^1 * 367^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p12653 h
    subst q
    refine ⟨2, 4478273419703028, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 21883451451003001 2 55 _ (by decide),
        show power 21883451451003001 2 55 (21883451451003001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 21883451451003001 2 55 _ (by decide),
        show power 21883451451003001 2 55 ((21883451451003001-1)/12653) = 4478273419703028 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p10267 h
    subst q
    refine ⟨2, 14695595520759459, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 21883451451003001 2 55 _ (by decide),
        show power 21883451451003001 2 55 (21883451451003001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 21883451451003001 2 55 _ (by decide),
        show power 21883451451003001 2 55 ((21883451451003001-1)/10267) = 14695595520759459 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p367 h
    subst q
    refine ⟨2, 10889266280175690, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 21883451451003001 2 55 _ (by decide),
        show power 21883451451003001 2 55 (21883451451003001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 21883451451003001 2 55 _ (by decide),
        show power 21883451451003001 2 55 ((21883451451003001-1)/367) = 10889266280175690 by decide +kernel]
theorem p14951 : Nat.Prime 14951 := by
  apply partial_lucas 14951 575 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 575 = 5^2 * 23^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5 h
    subst q
    refine ⟨3, 10249, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 14951 3 14 _ (by decide),
        show power 14951 3 14 (14951-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 14951 3 14 _ (by decide),
        show power 14951 3 14 ((14951-1)/5) = 10249 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p23 h
    subst q
    refine ⟨2, 816, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 14951 2 14 _ (by decide),
        show power 14951 2 14 (14951-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 14951 2 14 _ (by decide),
        show power 14951 2 14 ((14951-1)/23) = 816 by decide +kernel]
theorem p388727 : Nat.Prime 388727 := by
  apply partial_lucas 388727 14951 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 14951 = 14951^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p14951 h
    subst q
    refine ⟨2, 247820, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 388727 2 19 _ (by decide),
        show power 388727 2 19 (388727-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 388727 2 19 _ (by decide),
        show power 388727 2 19 ((388727-1)/14951) = 247820 by decide +kernel]
theorem p133722089 : Nat.Prime 133722089 := by
  apply partial_lucas 133722089 388727 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 388727 = 388727^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p388727 h
    subst q
    refine ⟨2, 119346227, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 133722089 2 27 _ (by decide),
        show power 133722089 2 27 (133722089-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 133722089 2 27 _ (by decide),
        show power 133722089 2 27 ((133722089-1)/388727) = 119346227 by decide +kernel]
theorem p267444179 : Nat.Prime 267444179 := by
  apply partial_lucas 267444179 133722089 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 133722089 = 133722089^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p133722089 h
    subst q
    refine ⟨2, 4, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 267444179 2 28 _ (by decide),
        show power 267444179 2 28 (267444179-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 267444179 2 28 _ (by decide),
        show power 267444179 2 28 ((267444179-1)/133722089) = 4 by decide +kernel]
theorem p67 : Nat.Prime 67 := by norm_num
theorem p165089 : Nat.Prime 165089 := by
  apply partial_lucas 165089 2144 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 2144 = 67^1 * 2^5 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p67 h
    subst q
    refine ⟨2, 75874, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 165089 2 18 _ (by decide),
        show power 165089 2 18 (165089-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 165089 2 18 _ (by decide),
        show power 165089 2 18 ((165089-1)/67) = 75874 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨3, 165088, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 165089 3 18 _ (by decide),
        show power 165089 3 18 (165089-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 165089 3 18 _ (by decide),
        show power 165089 3 18 ((165089-1)/2) = 165088 by decide +kernel]
theorem p35763194440492021 : Nat.Prime 35763194440492021 := by
  apply partial_lucas 35763194440492021 22076045950921 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 22076045950921 = 133722089^1 * 165089^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p133722089 h
    subst q
    refine ⟨2, 12747694902350907, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 35763194440492021 2 55 _ (by decide),
        show power 35763194440492021 2 55 (35763194440492021-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 35763194440492021 2 55 _ (by decide),
        show power 35763194440492021 2 55 ((35763194440492021-1)/133722089) = 12747694902350907 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p165089 h
    subst q
    refine ⟨2, 25916641991879855, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 35763194440492021 2 55 _ (by decide),
        show power 35763194440492021 2 55 (35763194440492021-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 35763194440492021 2 55 _ (by decide),
        show power 35763194440492021 2 55 ((35763194440492021-1)/165089) = 25916641991879855 by decide +kernel]
theorem p23842129626994681 : Nat.Prime 23842129626994681 := by
  apply partial_lucas 23842129626994681 22076045950921 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 22076045950921 = 133722089^1 * 165089^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p133722089 h
    subst q
    refine ⟨2, 23265563168411232, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 23842129626994681 2 55 _ (by decide),
        show power 23842129626994681 2 55 (23842129626994681-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 23842129626994681 2 55 _ (by decide),
        show power 23842129626994681 2 55 ((23842129626994681-1)/133722089) = 23265563168411232 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p165089 h
    subst q
    refine ⟨2, 1788990876806217, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 23842129626994681 2 55 _ (by decide),
        show power 23842129626994681 2 55 (23842129626994681-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 23842129626994681 2 55 _ (by decide),
        show power 23842129626994681 2 55 ((23842129626994681-1)/165089) = 1788990876806217 by decide +kernel]
theorem p267444181 : Nat.Prime 267444181 := by
  apply partial_lucas 267444181 165089 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 165089 = 165089^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p165089 h
    subst q
    refine ⟨2, 154028238, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 267444181 2 28 _ (by decide),
        show power 267444181 2 28 (267444181-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 267444181 2 28 _ (by decide),
        show power 267444181 2 28 ((267444181-1)/165089) = 154028238 by decide +kernel]
theorem p3 : Nat.Prime 3 := by norm_num
theorem p308827 : Nat.Prime 308827 := by
  apply partial_lucas 308827 1161 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1161 = 43^1 * 3^3 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p43 h
    subst q
    refine ⟨2, 291044, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 308827 2 19 _ (by decide),
        show power 308827 2 19 (308827-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 308827 2 19 _ (by decide),
        show power 308827 2 19 ((308827-1)/43) = 291044 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨2, 299883, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 308827 2 19 _ (by decide),
        show power 308827 2 19 (308827-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 308827 2 19 _ (by decide),
        show power 308827 2 19 ((308827-1)/3) = 299883 by decide +kernel]
theorem p35763194975380381 : Nat.Prime 35763194975380381 := by
  apply partial_lucas 35763194975380381 50983940603 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 50983940603 = 308827^1 * 165089^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p308827 h
    subst q
    refine ⟨2, 8564269306857984, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 35763194975380381 2 55 _ (by decide),
        show power 35763194975380381 2 55 (35763194975380381-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 35763194975380381 2 55 _ (by decide),
        show power 35763194975380381 2 55 ((35763194975380381-1)/308827) = 8564269306857984 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p165089 h
    subst q
    refine ⟨2, 25481980766505230, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 35763194975380381 2 55 _ (by decide),
        show power 35763194975380381 2 55 (35763194975380381-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 35763194975380381 2 55 _ (by decide),
        show power 35763194975380381 2 55 ((35763194975380381-1)/165089) = 25481980766505230 by decide +kernel]
theorem p23842129983586921 : Nat.Prime 23842129983586921 := by
  apply partial_lucas 23842129983586921 50983940603 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 50983940603 = 308827^1 * 165089^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p308827 h
    subst q
    refine ⟨2, 16679505975490655, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 23842129983586921 2 55 _ (by decide),
        show power 23842129983586921 2 55 (23842129983586921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 23842129983586921 2 55 _ (by decide),
        show power 23842129983586921 2 55 ((23842129983586921-1)/308827) = 16679505975490655 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p165089 h
    subst q
    refine ⟨2, 15257904476982519, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 23842129983586921 2 55 _ (by decide),
        show power 23842129983586921 2 55 (23842129983586921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 23842129983586921 2 55 _ (by decide),
        show power 23842129983586921 2 55 ((23842129983586921-1)/165089) = 15257904476982519 by decide +kernel]
theorem p4597 : Nat.Prime 4597 := by norm_num
theorem p4241 : Nat.Prime 4241 := by norm_num
theorem p272942279 : Nat.Prime 272942279 := by
  apply partial_lucas 272942279 19495877 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 19495877 = 4597^1 * 4241^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p4597 h
    subst q
    refine ⟨2, 180516566, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 272942279 2 29 _ (by decide),
        show power 272942279 2 29 (272942279-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 272942279 2 29 _ (by decide),
        show power 272942279 2 29 ((272942279-1)/4597) = 180516566 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p4241 h
    subst q
    refine ⟨2, 133987807, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 272942279 2 29 _ (by decide),
        show power 272942279 2 29 (272942279-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 272942279 2 29 _ (by decide),
        show power 272942279 2 29 ((272942279-1)/4241) = 133987807 by decide +kernel]
theorem p58321 : Nat.Prime 58321 := by
  apply partial_lucas 58321 729 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 729 = 3^6 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨2, 27696, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 58321 2 16 _ (by decide),
        show power 58321 2 16 (58321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 58321 2 16 _ (by decide),
        show power 58321 2 16 ((58321-1)/3) = 27696 by decide +kernel]
theorem p37248743832856921 : Nat.Prime 37248743832856921 := by
  apply partial_lucas 37248743832856921 268101637 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 268101637 = 58321^1 * 4597^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p58321 h
    subst q
    refine ⟨2, 1516326569799096, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 37248743832856921 2 56 _ (by decide),
        show power 37248743832856921 2 56 (37248743832856921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 37248743832856921 2 56 _ (by decide),
        show power 37248743832856921 2 56 ((37248743832856921-1)/58321) = 1516326569799096 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p4597 h
    subst q
    refine ⟨2, 1715768472456779, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 37248743832856921 2 56 _ (by decide),
        show power 37248743832856921 2 56 (37248743832856921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 37248743832856921 2 56 _ (by decide),
        show power 37248743832856921 2 56 ((37248743832856921-1)/4597) = 1715768472456779 by decide +kernel]
theorem p24832495888571281 : Nat.Prime 24832495888571281 := by
  apply partial_lucas 24832495888571281 268101637 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 268101637 = 58321^1 * 4597^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p58321 h
    subst q
    refine ⟨2, 3984738763108472, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 24832495888571281 2 55 _ (by decide),
        show power 24832495888571281 2 55 (24832495888571281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 24832495888571281 2 55 _ (by decide),
        show power 24832495888571281 2 55 ((24832495888571281-1)/58321) = 3984738763108472 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p4597 h
    subst q
    refine ⟨2, 23198437454872259, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 24832495888571281 2 55 _ (by decide),
        show power 24832495888571281 2 55 (24832495888571281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 24832495888571281 2 55 _ (by decide),
        show power 24832495888571281 2 55 ((24832495888571281-1)/4597) = 23198437454872259 by decide +kernel]
theorem p272942281 : Nat.Prime 272942281 := by
  apply partial_lucas 272942281 58321 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 58321 = 58321^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p58321 h
    subst q
    refine ⟨2, 184306682, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 272942281 2 29 _ (by decide),
        show power 272942281 2 29 (272942281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 272942281 2 29 _ (by decide),
        show power 272942281 2 29 ((272942281-1)/58321) = 184306682 by decide +kernel]
theorem p136471141 : Nat.Prime 136471141 := by
  apply partial_lucas 136471141 58321 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 58321 = 58321^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p58321 h
    subst q
    refine ⟨2, 83295737, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 136471141 2 28 _ (by decide),
        show power 136471141 2 28 (136471141-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 136471141 2 28 _ (by decide),
        show power 136471141 2 28 ((136471141-1)/58321) = 83295737 by decide +kernel]
theorem p37248744378741481 : Nat.Prime 37248744378741481 := by
  apply partial_lucas 37248744378741481 7959133414261 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 7959133414261 = 136471141^1 * 58321^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p136471141 h
    subst q
    refine ⟨2, 29799888605733944, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 37248744378741481 2 56 _ (by decide),
        show power 37248744378741481 2 56 (37248744378741481-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 37248744378741481 2 56 _ (by decide),
        show power 37248744378741481 2 56 ((37248744378741481-1)/136471141) = 29799888605733944 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p58321 h
    subst q
    refine ⟨2, 17493469675717101, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 37248744378741481 2 56 _ (by decide),
        show power 37248744378741481 2 56 (37248744378741481-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 37248744378741481 2 56 _ (by decide),
        show power 37248744378741481 2 56 ((37248744378741481-1)/58321) = 17493469675717101 by decide +kernel]
theorem p24832496252494321 : Nat.Prime 24832496252494321 := by
  apply partial_lucas 24832496252494321 7959133414261 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 7959133414261 = 136471141^1 * 58321^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p136471141 h
    subst q
    refine ⟨2, 19814764330277833, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 24832496252494321 2 55 _ (by decide),
        show power 24832496252494321 2 55 (24832496252494321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 24832496252494321 2 55 _ (by decide),
        show power 24832496252494321 2 55 ((24832496252494321-1)/136471141) = 19814764330277833 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p58321 h
    subst q
    refine ⟨2, 9591022045914799, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 24832496252494321 2 55 _ (by decide),
        show power 24832496252494321 2 55 (24832496252494321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 24832496252494321 2 55 _ (by decide),
        show power 24832496252494321 2 55 ((24832496252494321-1)/58321) = 9591022045914799 by decide +kernel]
theorem p701 : Nat.Prime 701 := by norm_num
theorem p471073 : Nat.Prime 471073 := by
  apply partial_lucas 471073 701 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 701 = 701^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p701 h
    subst q
    refine ⟨2, 351921, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 471073 2 19 _ (by decide),
        show power 471073 2 19 (471073-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 471073 2 19 _ (by decide),
        show power 471073 2 19 ((471073-1)/701) = 351921 by decide +kernel]
theorem p1884293 : Nat.Prime 1884293 := by
  apply partial_lucas 1884293 471073 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 471073 = 471073^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p471073 h
    subst q
    refine ⟨2, 16, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1884293 2 21 _ (by decide),
        show power 1884293 2 21 (1884293-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1884293 2 21 _ (by decide),
        show power 1884293 2 21 ((1884293-1)/471073) = 16 by decide +kernel]
theorem p275106779 : Nat.Prime 275106779 := by
  apply partial_lucas 275106779 1884293 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1884293 = 1884293^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1884293 h
    subst q
    refine ⟨2, 136466041, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 275106779 2 29 _ (by decide),
        show power 275106779 2 29 (275106779-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 275106779 2 29 _ (by decide),
        show power 275106779 2 29 ((275106779-1)/1884293) = 136466041 by decide +kernel]
theorem p13063 : Nat.Prime 13063 := by
  apply partial_lucas 13063 311 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 311 = 311^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p311 h
    subst q
    refine ⟨2, 8020, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 13063 2 14 _ (by decide),
        show power 13063 2 14 (13063-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 13063 2 14 _ (by decide),
        show power 13063 2 14 ((13063-1)/311) = 8020 by decide +kernel]
theorem p37841869925877421 : Nat.Prime 37841869925877421 := by
  apply partial_lucas 37841869925877421 24614519459 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 24614519459 = 1884293^1 * 13063^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1884293 h
    subst q
    refine ⟨2, 26691841206206305, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 37841869925877421 2 56 _ (by decide),
        show power 37841869925877421 2 56 (37841869925877421-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 37841869925877421 2 56 _ (by decide),
        show power 37841869925877421 2 56 ((37841869925877421-1)/1884293) = 26691841206206305 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p13063 h
    subst q
    refine ⟨2, 26165727303466992, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 37841869925877421 2 56 _ (by decide),
        show power 37841869925877421 2 56 (37841869925877421-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 37841869925877421 2 56 _ (by decide),
        show power 37841869925877421 2 56 ((37841869925877421-1)/13063) = 26165727303466992 by decide +kernel]
theorem p25227913283918281 : Nat.Prime 25227913283918281 := by
  apply partial_lucas 25227913283918281 24614519459 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 24614519459 = 1884293^1 * 13063^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1884293 h
    subst q
    refine ⟨2, 6030959478307692, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 25227913283918281 2 55 _ (by decide),
        show power 25227913283918281 2 55 (25227913283918281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 25227913283918281 2 55 _ (by decide),
        show power 25227913283918281 2 55 ((25227913283918281-1)/1884293) = 6030959478307692 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p13063 h
    subst q
    refine ⟨2, 281372178266086, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 25227913283918281 2 55 _ (by decide),
        show power 25227913283918281 2 55 (25227913283918281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 25227913283918281 2 55 _ (by decide),
        show power 25227913283918281 2 55 ((25227913283918281-1)/13063) = 281372178266086 by decide +kernel]
theorem p275106781 : Nat.Prime 275106781 := by
  apply partial_lucas 275106781 1058103 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1058103 = 13063^1 * 3^4 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p13063 h
    subst q
    refine ⟨2, 195649446, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 275106781 2 29 _ (by decide),
        show power 275106781 2 29 (275106781-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 275106781 2 29 _ (by decide),
        show power 275106781 2 29 ((275106781-1)/13063) = 195649446 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨3, 67086062, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 275106781 3 29 _ (by decide),
        show power 275106781 3 29 (275106781-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 275106781 3 29 _ (by decide),
        show power 275106781 3 29 ((275106781-1)/3) = 67086062 by decide +kernel]
theorem p37 : Nat.Prime 37 := by norm_num
theorem p15541 : Nat.Prime 15541 := by
  apply partial_lucas 15541 259 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 259 = 37^1 * 7^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p37 h
    subst q
    refine ⟨2, 13810, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 15541 2 14 _ (by decide),
        show power 15541 2 14 (15541-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 15541 2 14 _ (by decide),
        show power 15541 2 14 ((15541-1)/37) = 13810 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨2, 7745, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 15541 2 14 _ (by decide),
        show power 15541 2 14 (15541-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 15541 2 14 _ (by decide),
        show power 15541 2 14 ((15541-1)/7) = 7745 by decide +kernel]
theorem p37841870476090981 : Nat.Prime 37841870476090981 := by
  apply partial_lucas 37841870476090981 203012083 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 203012083 = 15541^1 * 13063^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p15541 h
    subst q
    refine ⟨2, 23716774828010557, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 37841870476090981 2 56 _ (by decide),
        show power 37841870476090981 2 56 (37841870476090981-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 37841870476090981 2 56 _ (by decide),
        show power 37841870476090981 2 56 ((37841870476090981-1)/15541) = 23716774828010557 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p13063 h
    subst q
    refine ⟨2, 34795323338655420, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 37841870476090981 2 56 _ (by decide),
        show power 37841870476090981 2 56 (37841870476090981-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 37841870476090981 2 56 _ (by decide),
        show power 37841870476090981 2 56 ((37841870476090981-1)/13063) = 34795323338655420 by decide +kernel]
theorem p25227913650727321 : Nat.Prime 25227913650727321 := by
  apply partial_lucas 25227913650727321 203012083 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 203012083 = 15541^1 * 13063^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p15541 h
    subst q
    refine ⟨2, 10669837715677340, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 25227913650727321 2 55 _ (by decide),
        show power 25227913650727321 2 55 (25227913650727321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 25227913650727321 2 55 _ (by decide),
        show power 25227913650727321 2 55 ((25227913650727321-1)/15541) = 10669837715677340 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p13063 h
    subst q
    refine ⟨2, 10504286605111335, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 25227913650727321 2 55 _ (by decide),
        show power 25227913650727321 2 55 (25227913650727321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 25227913650727321 2 55 _ (by decide),
        show power 25227913650727321 2 55 ((25227913650727321-1)/13063) = 10504286605111335 by decide +kernel]
theorem p5081 : Nat.Prime 5081 := by norm_num
theorem p2111 : Nat.Prime 2111 := by norm_num
theorem p300327749 : Nat.Prime 300327749 := by
  apply partial_lucas 300327749 10725991 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 10725991 = 5081^1 * 2111^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5081 h
    subst q
    refine ⟨2, 205984291, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 300327749 2 29 _ (by decide),
        show power 300327749 2 29 (300327749-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 300327749 2 29 _ (by decide),
        show power 300327749 2 29 ((300327749-1)/5081) = 205984291 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2111 h
    subst q
    refine ⟨2, 115514477, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 300327749 2 29 _ (by decide),
        show power 300327749 2 29 (300327749-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 300327749 2 29 _ (by decide),
        show power 300327749 2 29 ((300327749-1)/2111) = 115514477 by decide +kernel]
theorem p1483 : Nat.Prime 1483 := by norm_num
theorem p14831 : Nat.Prime 14831 := by
  apply partial_lucas 14831 1483 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1483 = 1483^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1483 h
    subst q
    refine ⟨2, 1024, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 14831 2 14 _ (by decide),
        show power 14831 2 14 (14831-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 14831 2 14 _ (by decide),
        show power 14831 2 14 ((14831-1)/1483) = 1024 by decide +kernel]
theorem p45098378409703501 : Nat.Prime 45098378409703501 := by
  apply partial_lucas 45098378409703501 159077172521 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 159077172521 = 14831^1 * 5081^1 * 2111^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p14831 h
    subst q
    refine ⟨2, 27910484743311711, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 45098378409703501 2 56 _ (by decide),
        show power 45098378409703501 2 56 (45098378409703501-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 45098378409703501 2 56 _ (by decide),
        show power 45098378409703501 2 56 ((45098378409703501-1)/14831) = 27910484743311711 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5081 h
    subst q
    refine ⟨2, 35496663811847386, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 45098378409703501 2 56 _ (by decide),
        show power 45098378409703501 2 56 (45098378409703501-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 45098378409703501 2 56 _ (by decide),
        show power 45098378409703501 2 56 ((45098378409703501-1)/5081) = 35496663811847386 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2111 h
    subst q
    refine ⟨2, 27558299248921465, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 45098378409703501 2 56 _ (by decide),
        show power 45098378409703501 2 56 (45098378409703501-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 45098378409703501 2 56 _ (by decide),
        show power 45098378409703501 2 56 ((45098378409703501-1)/2111) = 27558299248921465 by decide +kernel]
theorem p30065585606469001 : Nat.Prime 30065585606469001 := by
  apply partial_lucas 30065585606469001 159077172521 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 159077172521 = 14831^1 * 5081^1 * 2111^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p14831 h
    subst q
    refine ⟨2, 22777142304416861, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 30065585606469001 2 55 _ (by decide),
        show power 30065585606469001 2 55 (30065585606469001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 30065585606469001 2 55 _ (by decide),
        show power 30065585606469001 2 55 ((30065585606469001-1)/14831) = 22777142304416861 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5081 h
    subst q
    refine ⟨2, 11039050093844413, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 30065585606469001 2 55 _ (by decide),
        show power 30065585606469001 2 55 (30065585606469001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 30065585606469001 2 55 _ (by decide),
        show power 30065585606469001 2 55 ((30065585606469001-1)/5081) = 11039050093844413 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2111 h
    subst q
    refine ⟨2, 5982926007085735, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 30065585606469001 2 55 _ (by decide),
        show power 30065585606469001 2 55 (30065585606469001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 30065585606469001 2 55 _ (by decide),
        show power 30065585606469001 2 55 ((30065585606469001-1)/2111) = 5982926007085735 by decide +kernel]
theorem p300327751 : Nat.Prime 300327751 := by
  apply partial_lucas 300327751 1853875 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1853875 = 14831^1 * 5^3 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p14831 h
    subst q
    refine ⟨2, 33258926, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 300327751 2 29 _ (by decide),
        show power 300327751 2 29 (300327751-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 300327751 2 29 _ (by decide),
        show power 300327751 2 29 ((300327751-1)/14831) = 33258926 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5 h
    subst q
    refine ⟨2, 51294259, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 300327751 2 29 _ (by decide),
        show power 300327751 2 29 (300327751-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 300327751 2 29 _ (by decide),
        show power 300327751 2 29 ((300327751-1)/5) = 51294259 by decide +kernel]
theorem p25229 : Nat.Prime 25229 := by
  apply partial_lucas 25229 901 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 901 = 53^1 * 17^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p53 h
    subst q
    refine ⟨2, 15701, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 25229 2 15 _ (by decide),
        show power 25229 2 15 (25229-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 25229 2 15 _ (by decide),
        show power 25229 2 15 ((25229-1)/53) = 15701 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p17 h
    subst q
    refine ⟨2, 5586, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 25229 2 15 _ (by decide),
        show power 25229 2 15 (25229-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 25229 2 15 _ (by decide),
        show power 25229 2 15 ((25229-1)/17) = 5586 by decide +kernel]
theorem p201833 : Nat.Prime 201833 := by
  apply partial_lucas 201833 25229 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 25229 = 25229^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p25229 h
    subst q
    refine ⟨2, 256, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 201833 2 18 _ (by decide),
        show power 201833 2 18 (201833-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 201833 2 18 _ (by decide),
        show power 201833 2 18 ((201833-1)/25229) = 256 by decide +kernel]
theorem p1210999 : Nat.Prime 1210999 := by
  apply partial_lucas 1210999 201833 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 201833 = 201833^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p201833 h
    subst q
    refine ⟨2, 64, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 1210999 2 21 _ (by decide),
        show power 1210999 2 21 (1210999-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 1210999 2 21 _ (by decide),
        show power 1210999 2 21 ((1210999-1)/201833) = 64 by decide +kernel]
theorem p45098379010359001 : Nat.Prime 45098379010359001 := by
  apply partial_lucas 45098379010359001 17960326169 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 17960326169 = 1210999^1 * 14831^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1210999 h
    subst q
    refine ⟨2, 11717780080803147, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 45098379010359001 2 56 _ (by decide),
        show power 45098379010359001 2 56 (45098379010359001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 45098379010359001 2 56 _ (by decide),
        show power 45098379010359001 2 56 ((45098379010359001-1)/1210999) = 11717780080803147 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p14831 h
    subst q
    refine ⟨2, 36076848270772121, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 45098379010359001 2 56 _ (by decide),
        show power 45098379010359001 2 56 (45098379010359001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 45098379010359001 2 56 _ (by decide),
        show power 45098379010359001 2 56 ((45098379010359001-1)/14831) = 36076848270772121 by decide +kernel]
theorem p30065586006906001 : Nat.Prime 30065586006906001 := by
  apply partial_lucas 30065586006906001 17960326169 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 17960326169 = 1210999^1 * 14831^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1210999 h
    subst q
    refine ⟨2, 23678402151725622, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 30065586006906001 2 55 _ (by decide),
        show power 30065586006906001 2 55 (30065586006906001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 30065586006906001 2 55 _ (by decide),
        show power 30065586006906001 2 55 ((30065586006906001-1)/1210999) = 23678402151725622 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p14831 h
    subst q
    refine ⟨2, 11301710585104852, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 30065586006906001 2 55 _ (by decide),
        show power 30065586006906001 2 55 (30065586006906001-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 30065586006906001 2 55 _ (by decide),
        show power 30065586006906001 2 55 ((30065586006906001-1)/14831) = 11301710585104852 by decide +kernel]
theorem p9539 : Nat.Prime 9539 := by norm_num
theorem p19079 : Nat.Prime 19079 := by
  apply partial_lucas 19079 9539 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 9539 = 9539^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p9539 h
    subst q
    refine ⟨2, 4, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 19079 2 15 _ (by decide),
        show power 19079 2 15 (19079-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 19079 2 15 _ (by decide),
        show power 19079 2 15 ((19079-1)/9539) = 4 by decide +kernel]
theorem p309117959 : Nat.Prime 309117959 := by
  apply partial_lucas 309117959 19079 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 19079 = 19079^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p19079 h
    subst q
    refine ⟨2, 55002222, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 309117959 2 29 _ (by decide),
        show power 309117959 2 29 (309117959-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 309117959 2 29 _ (by decide),
        show power 309117959 2 29 ((309117959-1)/19079) = 55002222 by decide +kernel]
theorem p8101 : Nat.Prime 8101 := by norm_num
theorem p1021 : Nat.Prime 1021 := by norm_num
theorem p47776956288162841 : Nat.Prime 47776956288162841 := by
  apply partial_lucas 47776956288162841 157804717559 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 157804717559 = 19079^1 * 8101^1 * 1021^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p19079 h
    subst q
    refine ⟨2, 21113383334871205, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 47776956288162841 2 56 _ (by decide),
        show power 47776956288162841 2 56 (47776956288162841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 47776956288162841 2 56 _ (by decide),
        show power 47776956288162841 2 56 ((47776956288162841-1)/19079) = 21113383334871205 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p8101 h
    subst q
    refine ⟨2, 10411841170767604, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 47776956288162841 2 56 _ (by decide),
        show power 47776956288162841 2 56 (47776956288162841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 47776956288162841 2 56 _ (by decide),
        show power 47776956288162841 2 56 ((47776956288162841-1)/8101) = 10411841170767604 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1021 h
    subst q
    refine ⟨2, 30733512249984820, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 47776956288162841 2 56 _ (by decide),
        show power 47776956288162841 2 56 (47776956288162841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 47776956288162841 2 56 _ (by decide),
        show power 47776956288162841 2 56 ((47776956288162841-1)/1021) = 30733512249984820 by decide +kernel]
theorem p31851304192108561 : Nat.Prime 31851304192108561 := by
  apply partial_lucas 31851304192108561 157804717559 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 157804717559 = 19079^1 * 8101^1 * 1021^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p19079 h
    subst q
    refine ⟨2, 23784516614602122, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 31851304192108561 2 55 _ (by decide),
        show power 31851304192108561 2 55 (31851304192108561-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 31851304192108561 2 55 _ (by decide),
        show power 31851304192108561 2 55 ((31851304192108561-1)/19079) = 23784516614602122 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p8101 h
    subst q
    refine ⟨2, 12195773666579854, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 31851304192108561 2 55 _ (by decide),
        show power 31851304192108561 2 55 (31851304192108561-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 31851304192108561 2 55 _ (by decide),
        show power 31851304192108561 2 55 ((31851304192108561-1)/8101) = 12195773666579854 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1021 h
    subst q
    refine ⟨2, 30987963433547598, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 31851304192108561 2 55 _ (by decide),
        show power 31851304192108561 2 55 (31851304192108561-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 31851304192108561 2 55 _ (by decide),
        show power 31851304192108561 2 55 ((31851304192108561-1)/1021) = 30987963433547598 by decide +kernel]
theorem p309117961 : Nat.Prime 309117961 := by
  apply partial_lucas 309117961 858661 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 858661 = 1021^1 * 29^2 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1021 h
    subst q
    refine ⟨2, 11871223, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 309117961 2 29 _ (by decide),
        show power 309117961 2 29 (309117961-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 309117961 2 29 _ (by decide),
        show power 309117961 2 29 ((309117961-1)/1021) = 11871223 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p29 h
    subst q
    refine ⟨2, 90742067, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 309117961 2 29 _ (by decide),
        show power 309117961 2 29 (309117961-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 309117961 2 29 _ (by decide),
        show power 309117961 2 29 ((309117961-1)/29) = 90742067 by decide +kernel]
theorem p127 : Nat.Prime 127 := by norm_num
theorem p15241 : Nat.Prime 15241 := by
  apply partial_lucas 15241 127 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 127 = 127^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p127 h
    subst q
    refine ⟨2, 9952, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 15241 2 14 _ (by decide),
        show power 15241 2 14 (15241-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 15241 2 14 _ (by decide),
        show power 15241 2 14 ((15241-1)/127) = 9952 by decide +kernel]
theorem p13 : Nat.Prime 13 := by norm_num
theorem p10141 : Nat.Prime 10141 := by
  apply partial_lucas 10141 169 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 169 = 13^2 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p13 h
    subst q
    refine ⟨2, 599, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 10141 2 14 _ (by decide),
        show power 10141 2 14 (10141-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 10141 2 14 _ (by decide),
        show power 10141 2 14 ((10141-1)/13) = 599 by decide +kernel]
theorem p47776956906398761 : Nat.Prime 47776956906398761 := by
  apply partial_lucas 47776956906398761 157804719601 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 157804719601 = 15241^1 * 10141^1 * 1021^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p15241 h
    subst q
    refine ⟨2, 23670609726375722, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 47776956906398761 2 56 _ (by decide),
        show power 47776956906398761 2 56 (47776956906398761-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 47776956906398761 2 56 _ (by decide),
        show power 47776956906398761 2 56 ((47776956906398761-1)/15241) = 23670609726375722 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p10141 h
    subst q
    refine ⟨2, 45964323126852430, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 47776956906398761 2 56 _ (by decide),
        show power 47776956906398761 2 56 (47776956906398761-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 47776956906398761 2 56 _ (by decide),
        show power 47776956906398761 2 56 ((47776956906398761-1)/10141) = 45964323126852430 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1021 h
    subst q
    refine ⟨2, 14770762117583854, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 47776956906398761 2 56 _ (by decide),
        show power 47776956906398761 2 56 (47776956906398761-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 47776956906398761 2 56 _ (by decide),
        show power 47776956906398761 2 56 ((47776956906398761-1)/1021) = 14770762117583854 by decide +kernel]
theorem p31851304604265841 : Nat.Prime 31851304604265841 := by
  apply partial_lucas 31851304604265841 157804719601 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 157804719601 = 15241^1 * 10141^1 * 1021^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p15241 h
    subst q
    refine ⟨2, 8763838475460635, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 31851304604265841 2 55 _ (by decide),
        show power 31851304604265841 2 55 (31851304604265841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 31851304604265841 2 55 _ (by decide),
        show power 31851304604265841 2 55 ((31851304604265841-1)/15241) = 8763838475460635 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p10141 h
    subst q
    refine ⟨2, 10617947311230112, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 31851304604265841 2 55 _ (by decide),
        show power 31851304604265841 2 55 (31851304604265841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 31851304604265841 2 55 _ (by decide),
        show power 31851304604265841 2 55 ((31851304604265841-1)/10141) = 10617947311230112 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1021 h
    subst q
    refine ⟨2, 21645770285814248, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 31851304604265841 2 55 _ (by decide),
        show power 31851304604265841 2 55 (31851304604265841-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 31851304604265841 2 55 _ (by decide),
        show power 31851304604265841 2 55 ((31851304604265841-1)/1021) = 21645770285814248 by decide +kernel]
theorem p449 : Nat.Prime 449 := by norm_num
theorem p239 : Nat.Prime 239 := by norm_num
theorem p315279719 : Nat.Prime 315279719 := by
  apply partial_lucas 315279719 107311 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 107311 = 449^1 * 239^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p449 h
    subst q
    refine ⟨2, 30385399, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 315279719 2 29 _ (by decide),
        show power 315279719 2 29 (315279719-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 315279719 2 29 _ (by decide),
        show power 315279719 2 29 ((315279719-1)/449) = 30385399 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p239 h
    subst q
    refine ⟨2, 233653766, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 315279719 2 29 _ (by decide),
        show power 315279719 2 29 (315279719-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 315279719 2 29 _ (by decide),
        show power 315279719 2 29 ((315279719-1)/239) = 233653766 by decide +kernel]
theorem p293 : Nat.Prime 293 := by norm_num
theorem p113 : Nat.Prime 113 := by norm_num
theorem p49700650606359481 : Nat.Prime 49700650606359481 := by
  apply partial_lucas 49700650606359481 3552959899 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 3552959899 = 449^1 * 293^1 * 239^1 * 113^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p449 h
    subst q
    refine ⟨2, 21908853822073516, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 49700650606359481 2 56 _ (by decide),
        show power 49700650606359481 2 56 (49700650606359481-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 49700650606359481 2 56 _ (by decide),
        show power 49700650606359481 2 56 ((49700650606359481-1)/449) = 21908853822073516 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p293 h
    subst q
    refine ⟨2, 6857694008683608, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 49700650606359481 2 56 _ (by decide),
        show power 49700650606359481 2 56 (49700650606359481-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 49700650606359481 2 56 _ (by decide),
        show power 49700650606359481 2 56 ((49700650606359481-1)/293) = 6857694008683608 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p239 h
    subst q
    refine ⟨2, 45151148242450160, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 49700650606359481 2 56 _ (by decide),
        show power 49700650606359481 2 56 (49700650606359481-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 49700650606359481 2 56 _ (by decide),
        show power 49700650606359481 2 56 ((49700650606359481-1)/239) = 45151148242450160 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p113 h
    subst q
    refine ⟨2, 14607583076894884, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 49700650606359481 2 56 _ (by decide),
        show power 49700650606359481 2 56 (49700650606359481-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 49700650606359481 2 56 _ (by decide),
        show power 49700650606359481 2 56 ((49700650606359481-1)/113) = 14607583076894884 by decide +kernel]
theorem p33133767070906321 : Nat.Prime 33133767070906321 := by
  apply partial_lucas 33133767070906321 3552959899 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 3552959899 = 449^1 * 293^1 * 239^1 * 113^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p449 h
    subst q
    refine ⟨2, 702327823602701, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 33133767070906321 2 55 _ (by decide),
        show power 33133767070906321 2 55 (33133767070906321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 33133767070906321 2 55 _ (by decide),
        show power 33133767070906321 2 55 ((33133767070906321-1)/449) = 702327823602701 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p293 h
    subst q
    refine ⟨2, 27894991204020741, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 33133767070906321 2 55 _ (by decide),
        show power 33133767070906321 2 55 (33133767070906321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 33133767070906321 2 55 _ (by decide),
        show power 33133767070906321 2 55 ((33133767070906321-1)/293) = 27894991204020741 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p239 h
    subst q
    refine ⟨2, 8476435551381836, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 33133767070906321 2 55 _ (by decide),
        show power 33133767070906321 2 55 (33133767070906321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 33133767070906321 2 55 _ (by decide),
        show power 33133767070906321 2 55 ((33133767070906321-1)/239) = 8476435551381836 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p113 h
    subst q
    refine ⟨2, 15513537233254627, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 33133767070906321 2 55 _ (by decide),
        show power 33133767070906321 2 55 (33133767070906321-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 33133767070906321 2 55 _ (by decide),
        show power 33133767070906321 2 55 ((33133767070906321-1)/113) = 15513537233254627 by decide +kernel]
theorem p61 : Nat.Prime 61 := by norm_num
theorem p315279721 : Nat.Prime 315279721 := by
  apply partial_lucas 315279721 17873 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 17873 = 293^1 * 61^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p293 h
    subst q
    refine ⟨2, 224990113, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 315279721 2 29 _ (by decide),
        show power 315279721 2 29 (315279721-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 315279721 2 29 _ (by decide),
        show power 315279721 2 29 ((315279721-1)/293) = 224990113 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p61 h
    subst q
    refine ⟨3, 78321949, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 315279721 3 29 _ (by decide),
        show power 315279721 3 29 (315279721-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 315279721 3 29 _ (by decide),
        show power 315279721 3 29 ((315279721-1)/61) = 78321949 by decide +kernel]
theorem p7607 : Nat.Prime 7607 := by norm_num
theorem p49700651236918921 : Nat.Prime 49700651236918921 := by
  apply partial_lucas 49700651236918921 7205875283 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 7205875283 = 7607^1 * 293^1 * 61^1 * 53^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7607 h
    subst q
    refine ⟨2, 9597373332246289, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 49700651236918921 2 56 _ (by decide),
        show power 49700651236918921 2 56 (49700651236918921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 49700651236918921 2 56 _ (by decide),
        show power 49700651236918921 2 56 ((49700651236918921-1)/7607) = 9597373332246289 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p293 h
    subst q
    refine ⟨2, 17026750098786172, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 49700651236918921 2 56 _ (by decide),
        show power 49700651236918921 2 56 (49700651236918921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 49700651236918921 2 56 _ (by decide),
        show power 49700651236918921 2 56 ((49700651236918921-1)/293) = 17026750098786172 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p61 h
    subst q
    refine ⟨2, 47416072272985137, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 49700651236918921 2 56 _ (by decide),
        show power 49700651236918921 2 56 (49700651236918921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 49700651236918921 2 56 _ (by decide),
        show power 49700651236918921 2 56 ((49700651236918921-1)/61) = 47416072272985137 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p53 h
    subst q
    refine ⟨2, 6530340300491021, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 49700651236918921 2 56 _ (by decide),
        show power 49700651236918921 2 56 (49700651236918921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 49700651236918921 2 56 _ (by decide),
        show power 49700651236918921 2 56 ((49700651236918921-1)/53) = 6530340300491021 by decide +kernel]
theorem p33133767491279281 : Nat.Prime 33133767491279281 := by
  apply partial_lucas 33133767491279281 7205875283 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 7205875283 = 7607^1 * 293^1 * 61^1 * 53^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7607 h
    subst q
    refine ⟨2, 4644162177705327, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 33133767491279281 2 55 _ (by decide),
        show power 33133767491279281 2 55 (33133767491279281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 33133767491279281 2 55 _ (by decide),
        show power 33133767491279281 2 55 ((33133767491279281-1)/7607) = 4644162177705327 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p293 h
    subst q
    refine ⟨2, 24836719995016389, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 33133767491279281 2 55 _ (by decide),
        show power 33133767491279281 2 55 (33133767491279281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 33133767491279281 2 55 _ (by decide),
        show power 33133767491279281 2 55 ((33133767491279281-1)/293) = 24836719995016389 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p61 h
    subst q
    refine ⟨3, 25176363558254308, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 33133767491279281 3 55 _ (by decide),
        show power 33133767491279281 3 55 (33133767491279281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 33133767491279281 3 55 _ (by decide),
        show power 33133767491279281 3 55 ((33133767491279281-1)/61) = 25176363558254308 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p53 h
    subst q
    refine ⟨2, 29062511883174008, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 33133767491279281 2 55 _ (by decide),
        show power 33133767491279281 2 55 (33133767491279281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 33133767491279281 2 55 _ (by decide),
        show power 33133767491279281 2 55 ((33133767491279281-1)/53) = 29062511883174008 by decide +kernel]
theorem p1297 : Nat.Prime 1297 := by norm_num
theorem p863803 : Nat.Prime 863803 := by
  apply partial_lucas 863803 1297 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1297 = 1297^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1297 h
    subst q
    refine ⟨2, 285534, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 863803 2 20 _ (by decide),
        show power 863803 2 20 (863803-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 863803 2 20 _ (by decide),
        show power 863803 2 20 ((863803-1)/1297) = 285534 by decide +kernel]
theorem p324789929 : Nat.Prime 324789929 := by
  apply partial_lucas 324789929 863803 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 863803 = 863803^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p863803 h
    subst q
    refine ⟨2, 157276625, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 324789929 2 29 _ (by decide),
        show power 324789929 2 29 (324789929-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 324789929 2 29 _ (by decide),
        show power 324789929 2 29 ((324789929-1)/863803) = 157276625 by decide +kernel]
theorem p212281 : Nat.Prime 212281 := by
  apply partial_lucas 212281 1769 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1769 = 61^1 * 29^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p61 h
    subst q
    refine ⟨2, 160684, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 212281 2 18 _ (by decide),
        show power 212281 2 18 (212281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 212281 2 18 _ (by decide),
        show power 212281 2 18 ((212281-1)/61) = 160684 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p29 h
    subst q
    refine ⟨2, 201568, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 212281 2 18 _ (by decide),
        show power 212281 2 18 (212281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 212281 2 18 _ (by decide),
        show power 212281 2 18 ((212281-1)/29) = 201568 by decide +kernel]
theorem p52744248989912521 : Nat.Prime 52744248989912521 := by
  apply partial_lucas 52744248989912521 183368964643 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 183368964643 = 863803^1 * 212281^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p863803 h
    subst q
    refine ⟨2, 42589695009994657, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 52744248989912521 2 56 _ (by decide),
        show power 52744248989912521 2 56 (52744248989912521-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 52744248989912521 2 56 _ (by decide),
        show power 52744248989912521 2 56 ((52744248989912521-1)/863803) = 42589695009994657 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p212281 h
    subst q
    refine ⟨2, 43299455094280434, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 52744248989912521 2 56 _ (by decide),
        show power 52744248989912521 2 56 (52744248989912521-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 52744248989912521 2 56 _ (by decide),
        show power 52744248989912521 2 56 ((52744248989912521-1)/212281) = 43299455094280434 by decide +kernel]
theorem p35162832659941681 : Nat.Prime 35162832659941681 := by
  apply partial_lucas 35162832659941681 183368964643 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 183368964643 = 863803^1 * 212281^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p863803 h
    subst q
    refine ⟨2, 48342030722873, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 35162832659941681 2 55 _ (by decide),
        show power 35162832659941681 2 55 (35162832659941681-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 35162832659941681 2 55 _ (by decide),
        show power 35162832659941681 2 55 ((35162832659941681-1)/863803) = 48342030722873 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p212281 h
    subst q
    refine ⟨2, 11163849851164397, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 35162832659941681 2 55 _ (by decide),
        show power 35162832659941681 2 55 (35162832659941681-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 35162832659941681 2 55 _ (by decide),
        show power 35162832659941681 2 55 ((35162832659941681-1)/212281) = 11163849851164397 by decide +kernel]
theorem p324789931 : Nat.Prime 324789931 := by
  apply partial_lucas 324789931 212281 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 212281 = 212281^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p212281 h
    subst q
    refine ⟨2, 50546713, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 324789931 2 29 _ (by decide),
        show power 324789931 2 29 (324789931-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 324789931 2 29 _ (by decide),
        show power 324789931 2 29 ((324789931-1)/212281) = 50546713 by decide +kernel]
theorem p81197483 : Nat.Prime 81197483 := by
  apply partial_lucas 81197483 863803 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 863803 = 863803^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p863803 h
    subst q
    refine ⟨2, 46681040, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 81197483 2 27 _ (by decide),
        show power 81197483 2 27 (81197483-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 81197483 2 27 _ (by decide),
        show power 81197483 2 27 ((81197483-1)/863803) = 46681040 by decide +kernel]
theorem p52744249639492381 : Nat.Prime 52744249639492381 := by
  apply partial_lucas 52744249639492381 17236682888723 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 17236682888723 = 81197483^1 * 212281^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p81197483 h
    subst q
    refine ⟨2, 30874577820487995, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 52744249639492381 2 56 _ (by decide),
        show power 52744249639492381 2 56 (52744249639492381-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 52744249639492381 2 56 _ (by decide),
        show power 52744249639492381 2 56 ((52744249639492381-1)/81197483) = 30874577820487995 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p212281 h
    subst q
    refine ⟨2, 7069443485315771, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 52744249639492381 2 56 _ (by decide),
        show power 52744249639492381 2 56 (52744249639492381-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 52744249639492381 2 56 _ (by decide),
        show power 52744249639492381 2 56 ((52744249639492381-1)/212281) = 7069443485315771 by decide +kernel]
theorem p35162833092994921 : Nat.Prime 35162833092994921 := by
  apply partial_lucas 35162833092994921 17236682888723 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 17236682888723 = 81197483^1 * 212281^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p81197483 h
    subst q
    refine ⟨2, 14646321785072093, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 35162833092994921 2 55 _ (by decide),
        show power 35162833092994921 2 55 (35162833092994921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 35162833092994921 2 55 _ (by decide),
        show power 35162833092994921 2 55 ((35162833092994921-1)/81197483) = 14646321785072093 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p212281 h
    subst q
    refine ⟨2, 4556026617694953, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 35162833092994921 2 55 _ (by decide),
        show power 35162833092994921 2 55 (35162833092994921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 35162833092994921 2 55 _ (by decide),
        show power 35162833092994921 2 55 ((35162833092994921-1)/212281) = 4556026617694953 by decide +kernel]
theorem p419 : Nat.Prime 419 := by norm_num
theorem p80449 : Nat.Prime 80449 := by
  apply partial_lucas 80449 419 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 419 = 419^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p419 h
    subst q
    refine ⟨2, 2226, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 80449 2 17 _ (by decide),
        show power 80449 2 17 (80449-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 80449 2 17 _ (by decide),
        show power 80449 2 17 ((80449-1)/419) = 2226 by decide +kernel]
theorem p332415269 : Nat.Prime 332415269 := by
  apply partial_lucas 332415269 80449 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 80449 = 80449^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p80449 h
    subst q
    refine ⟨2, 29111077, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 332415269 2 29 _ (by decide),
        show power 332415269 2 29 (332415269-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 332415269 2 29 _ (by decide),
        show power 332415269 2 29 ((332415269-1)/80449) = 29111077 by decide +kernel]
theorem p1033 : Nat.Prime 1033 := by norm_num
theorem p719 : Nat.Prime 719 := by norm_num
theorem p55249955532171181 : Nat.Prime 55249955532171181 := by
  apply partial_lucas 55249955532171181 59751644423 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 59751644423 = 80449^1 * 1033^1 * 719^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p80449 h
    subst q
    refine ⟨2, 2056014278699224, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 55249955532171181 2 56 _ (by decide),
        show power 55249955532171181 2 56 (55249955532171181-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 55249955532171181 2 56 _ (by decide),
        show power 55249955532171181 2 56 ((55249955532171181-1)/80449) = 2056014278699224 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1033 h
    subst q
    refine ⟨2, 42808029110940296, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 55249955532171181 2 56 _ (by decide),
        show power 55249955532171181 2 56 (55249955532171181-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 55249955532171181 2 56 _ (by decide),
        show power 55249955532171181 2 56 ((55249955532171181-1)/1033) = 42808029110940296 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p719 h
    subst q
    refine ⟨2, 54598247316535998, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 55249955532171181 2 56 _ (by decide),
        show power 55249955532171181 2 56 (55249955532171181-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 55249955532171181 2 56 _ (by decide),
        show power 55249955532171181 2 56 ((55249955532171181-1)/719) = 54598247316535998 by decide +kernel]
theorem p36833303688114121 : Nat.Prime 36833303688114121 := by
  apply partial_lucas 36833303688114121 59751644423 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 59751644423 = 80449^1 * 1033^1 * 719^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p80449 h
    subst q
    refine ⟨2, 35955408908758299, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 36833303688114121 2 56 _ (by decide),
        show power 36833303688114121 2 56 (36833303688114121-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 36833303688114121 2 56 _ (by decide),
        show power 36833303688114121 2 56 ((36833303688114121-1)/80449) = 35955408908758299 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1033 h
    subst q
    refine ⟨2, 15354924110699710, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 36833303688114121 2 56 _ (by decide),
        show power 36833303688114121 2 56 (36833303688114121-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 36833303688114121 2 56 _ (by decide),
        show power 36833303688114121 2 56 ((36833303688114121-1)/1033) = 15354924110699710 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p719 h
    subst q
    refine ⟨2, 34599985352914766, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 36833303688114121 2 56 _ (by decide),
        show power 36833303688114121 2 56 (36833303688114121-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 36833303688114121 2 56 _ (by decide),
        show power 36833303688114121 2 56 ((36833303688114121-1)/719) = 34599985352914766 by decide +kernel]
theorem p467 : Nat.Prime 467 := by norm_num
theorem p332415271 : Nat.Prime 332415271 := by
  apply partial_lucas 332415271 335773 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 335773 = 719^1 * 467^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p719 h
    subst q
    refine ⟨2, 229402819, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 332415271 2 29 _ (by decide),
        show power 332415271 2 29 (332415271-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 332415271 2 29 _ (by decide),
        show power 332415271 2 29 ((332415271-1)/719) = 229402819 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p467 h
    subst q
    refine ⟨2, 40381089, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 332415271 2 29 _ (by decide),
        show power 332415271 2 29 (332415271-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 332415271 2 29 _ (by decide),
        show power 332415271 2 29 ((332415271-1)/467) = 40381089 by decide +kernel]
theorem p673 : Nat.Prime 673 := by norm_num
theorem p47111 : Nat.Prime 47111 := by
  apply partial_lucas 47111 673 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 673 = 673^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p673 h
    subst q
    refine ⟨2, 8972, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 47111 2 16 _ (by decide),
        show power 47111 2 16 (47111-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 47111 2 16 _ (by decide),
        show power 47111 2 16 ((47111-1)/673) = 8972 by decide +kernel]
theorem p5935987 : Nat.Prime 5935987 := by
  apply partial_lucas 5935987 47111 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 47111 = 47111^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p47111 h
    subst q
    refine ⟨2, 2877936, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 5935987 2 23 _ (by decide),
        show power 5935987 2 23 (5935987-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 5935987 2 23 _ (by decide),
        show power 5935987 2 23 ((5935987-1)/47111) = 2877936 by decide +kernel]
theorem p55249956197001721 : Nat.Prime 55249956197001721 := by
  apply partial_lucas 55249956197001721 4267974653 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 4267974653 = 5935987^1 * 719^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5935987 h
    subst q
    refine ⟨2, 47278627334418306, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 55249956197001721 2 56 _ (by decide),
        show power 55249956197001721 2 56 (55249956197001721-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 55249956197001721 2 56 _ (by decide),
        show power 55249956197001721 2 56 ((55249956197001721-1)/5935987) = 47278627334418306 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p719 h
    subst q
    refine ⟨2, 12321332886834265, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 55249956197001721 2 56 _ (by decide),
        show power 55249956197001721 2 56 (55249956197001721-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 55249956197001721 2 56 _ (by decide),
        show power 55249956197001721 2 56 ((55249956197001721-1)/719) = 12321332886834265 by decide +kernel]
theorem p36833304131334481 : Nat.Prime 36833304131334481 := by
  apply partial_lucas 36833304131334481 4267974653 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 4267974653 = 5935987^1 * 719^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5935987 h
    subst q
    refine ⟨2, 30339020016574492, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 36833304131334481 2 56 _ (by decide),
        show power 36833304131334481 2 56 (36833304131334481-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 36833304131334481 2 56 _ (by decide),
        show power 36833304131334481 2 56 ((36833304131334481-1)/5935987) = 30339020016574492 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p719 h
    subst q
    refine ⟨2, 14128301674809300, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 36833304131334481 2 56 _ (by decide),
        show power 36833304131334481 2 56 (36833304131334481-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 36833304131334481 2 56 _ (by decide),
        show power 36833304131334481 2 56 ((36833304131334481-1)/719) = 14128301674809300 by decide +kernel]
theorem p1783 : Nat.Prime 1783 := by norm_num
theorem p171169 : Nat.Prime 171169 := by
  apply partial_lucas 171169 1783 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1783 = 1783^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1783 h
    subst q
    refine ⟨2, 148973, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 171169 2 18 _ (by decide),
        show power 171169 2 18 (171169-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 171169 2 18 _ (by decide),
        show power 171169 2 18 ((171169-1)/1783) = 148973 by decide +kernel]
theorem p383760899 : Nat.Prime 383760899 := by
  apply partial_lucas 383760899 171169 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 171169 = 171169^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p171169 h
    subst q
    refine ⟨2, 320833495, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 383760899 2 29 _ (by decide),
        show power 383760899 2 29 (383760899-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 383760899 2 29 _ (by decide),
        show power 383760899 2 29 ((383760899-1)/171169) = 320833495 by decide +kernel]
theorem p426401 : Nat.Prime 426401 := by
  apply partial_lucas 426401 1312 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1312 = 41^1 * 2^5 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p41 h
    subst q
    refine ⟨2, 262967, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 426401 2 19 _ (by decide),
        show power 426401 2 19 (426401-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 426401 2 19 _ (by decide),
        show power 426401 2 19 ((426401-1)/41) = 262967 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2 h
    subst q
    refine ⟨3, 426400, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 426401 3 19 _ (by decide),
        show power 426401 3 19 (426401-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 426401 3 19 _ (by decide),
        show power 426401 3 19 ((426401-1)/2) = 426400 by decide +kernel]
theorem p73636213800644101 : Nat.Prime 73636213800644101 := by
  apply partial_lucas 73636213800644101 72986632769 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 72986632769 = 426401^1 * 171169^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p426401 h
    subst q
    refine ⟨2, 57029878644930135, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 73636213800644101 2 57 _ (by decide),
        show power 73636213800644101 2 57 (73636213800644101-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 73636213800644101 2 57 _ (by decide),
        show power 73636213800644101 2 57 ((73636213800644101-1)/426401) = 57029878644930135 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p171169 h
    subst q
    refine ⟨2, 5770592750580827, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 73636213800644101 2 57 _ (by decide),
        show power 73636213800644101 2 57 (73636213800644101-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 73636213800644101 2 57 _ (by decide),
        show power 73636213800644101 2 57 ((73636213800644101-1)/171169) = 5770592750580827 by decide +kernel]
theorem p49090809200429401 : Nat.Prime 49090809200429401 := by
  apply partial_lucas 49090809200429401 72986632769 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 72986632769 = 426401^1 * 171169^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p426401 h
    subst q
    refine ⟨2, 19208134787096383, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 49090809200429401 2 56 _ (by decide),
        show power 49090809200429401 2 56 (49090809200429401-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 49090809200429401 2 56 _ (by decide),
        show power 49090809200429401 2 56 ((49090809200429401-1)/426401) = 19208134787096383 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p171169 h
    subst q
    refine ⟨2, 43143672519790398, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 49090809200429401 2 56 _ (by decide),
        show power 49090809200429401 2 56 (49090809200429401-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 49090809200429401 2 56 _ (by decide),
        show power 49090809200429401 2 56 ((49090809200429401-1)/171169) = 43143672519790398 by decide +kernel]
theorem p383760901 : Nat.Prime 383760901 := by
  apply partial_lucas 383760901 426401 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 426401 = 426401^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p426401 h
    subst q
    refine ⟨2, 251785302, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 383760901 2 29 _ (by decide),
        show power 383760901 2 29 (383760901-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 383760901 2 29 _ (by decide),
        show power 383760901 2 29 ((383760901-1)/426401) = 251785302 by decide +kernel]
theorem p6491 : Nat.Prime 6491 := by norm_num
theorem p73636214568165901 : Nat.Prime 73636214568165901 := by
  apply partial_lucas 73636214568165901 2767768891 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 2767768891 = 426401^1 * 6491^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p426401 h
    subst q
    refine ⟨2, 33497220056707455, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 73636214568165901 2 57 _ (by decide),
        show power 73636214568165901 2 57 (73636214568165901-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 73636214568165901 2 57 _ (by decide),
        show power 73636214568165901 2 57 ((73636214568165901-1)/426401) = 33497220056707455 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p6491 h
    subst q
    refine ⟨2, 68546868531518795, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 73636214568165901 2 57 _ (by decide),
        show power 73636214568165901 2 57 (73636214568165901-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 73636214568165901 2 57 _ (by decide),
        show power 73636214568165901 2 57 ((73636214568165901-1)/6491) = 68546868531518795 by decide +kernel]
theorem p49090809712110601 : Nat.Prime 49090809712110601 := by
  apply partial_lucas 49090809712110601 2767768891 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 2767768891 = 426401^1 * 6491^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p426401 h
    subst q
    refine ⟨2, 2612829506701795, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 49090809712110601 2 56 _ (by decide),
        show power 49090809712110601 2 56 (49090809712110601-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 49090809712110601 2 56 _ (by decide),
        show power 49090809712110601 2 56 ((49090809712110601-1)/426401) = 2612829506701795 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p6491 h
    subst q
    refine ⟨2, 11634492623775278, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 49090809712110601 2 56 _ (by decide),
        show power 49090809712110601 2 56 (49090809712110601-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 49090809712110601 2 56 _ (by decide),
        show power 49090809712110601 2 56 ((49090809712110601-1)/6491) = 11634492623775278 by decide +kernel]
theorem p6971 : Nat.Prime 6971 := by norm_num
theorem p7737811 : Nat.Prime 7737811 := by
  apply partial_lucas 7737811 6971 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 6971 = 6971^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p6971 h
    subst q
    refine ⟨2, 155415, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 7737811 2 23 _ (by decide),
        show power 7737811 2 23 (7737811-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 7737811 2 23 _ (by decide),
        show power 7737811 2 23 ((7737811-1)/6971) = 155415 by decide +kernel]
theorem p216658709 : Nat.Prime 216658709 := by
  apply partial_lucas 216658709 7737811 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 7737811 = 7737811^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7737811 h
    subst q
    refine ⟨2, 51776747, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 216658709 2 28 _ (by decide),
        show power 216658709 2 28 (216658709-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 216658709 2 28 _ (by decide),
        show power 216658709 2 28 ((216658709-1)/7737811) = 51776747 by decide +kernel]
theorem p433317419 : Nat.Prime 433317419 := by
  apply partial_lucas 433317419 216658709 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 216658709 = 216658709^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p216658709 h
    subst q
    refine ⟨2, 4, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 433317419 2 29 _ (by decide),
        show power 433317419 2 29 (433317419-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 433317419 2 29 _ (by decide),
        show power 433317419 2 29 ((433317419-1)/216658709) = 4 by decide +kernel]
theorem p257 : Nat.Prime 257 := by norm_num
theorem p93881992804410781 : Nat.Prime 93881992804410781 := by
  apply partial_lucas 93881992804410781 55681288213 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 55681288213 = 216658709^1 * 257^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p216658709 h
    subst q
    refine ⟨2, 51862772222454856, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 93881992804410781 2 57 _ (by decide),
        show power 93881992804410781 2 57 (93881992804410781-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 93881992804410781 2 57 _ (by decide),
        show power 93881992804410781 2 57 ((93881992804410781-1)/216658709) = 51862772222454856 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p257 h
    subst q
    refine ⟨2, 2996724018056919, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 93881992804410781 2 57 _ (by decide),
        show power 93881992804410781 2 57 (93881992804410781-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 93881992804410781 2 57 _ (by decide),
        show power 93881992804410781 2 57 ((93881992804410781-1)/257) = 2996724018056919 by decide +kernel]
theorem p62587995202940521 : Nat.Prime 62587995202940521 := by
  apply partial_lucas 62587995202940521 55681288213 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 55681288213 = 216658709^1 * 257^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p216658709 h
    subst q
    refine ⟨2, 43160739624345024, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 62587995202940521 2 56 _ (by decide),
        show power 62587995202940521 2 56 (62587995202940521-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 62587995202940521 2 56 _ (by decide),
        show power 62587995202940521 2 56 ((62587995202940521-1)/216658709) = 43160739624345024 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p257 h
    subst q
    refine ⟨2, 53891782019519417, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 62587995202940521 2 56 _ (by decide),
        show power 62587995202940521 2 56 (62587995202940521-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 62587995202940521 2 56 _ (by decide),
        show power 62587995202940521 2 56 ((62587995202940521-1)/257) = 53891782019519417 by decide +kernel]
theorem p19 : Nat.Prime 19 := by norm_num
theorem p433317421 : Nat.Prime 433317421 := by
  apply partial_lucas 433317421 141607 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 141607 = 257^1 * 29^1 * 19^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p257 h
    subst q
    refine ⟨2, 399360830, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 433317421 2 29 _ (by decide),
        show power 433317421 2 29 (433317421-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 433317421 2 29 _ (by decide),
        show power 433317421 2 29 ((433317421-1)/257) = 399360830 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p29 h
    subst q
    refine ⟨2, 424376368, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 433317421 2 29 _ (by decide),
        show power 433317421 2 29 (433317421-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 433317421 2 29 _ (by decide),
        show power 433317421 2 29 ((433317421-1)/29) = 424376368 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p19 h
    subst q
    refine ⟨2, 10716845, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 433317421 2 29 _ (by decide),
        show power 433317421 2 29 (433317421-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 433317421 2 29 _ (by decide),
        show power 433317421 2 29 ((433317421-1)/19) = 10716845 by decide +kernel]
theorem p787 : Nat.Prime 787 := by norm_num
theorem p92867 : Nat.Prime 92867 := by
  apply partial_lucas 92867 787 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 787 = 787^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p787 h
    subst q
    refine ⟨2, 22234, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 92867 2 17 _ (by decide),
        show power 92867 2 17 (92867-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 92867 2 17 _ (by decide),
        show power 92867 2 17 ((92867-1)/787) = 22234 by decide +kernel]
theorem p2333 : Nat.Prime 2333 := by norm_num
theorem p93881993671045621 : Nat.Prime 93881993671045621 := by
  apply partial_lucas 93881993671045621 55681288727 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 55681288727 = 92867^1 * 2333^1 * 257^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p92867 h
    subst q
    refine ⟨2, 49866141836978561, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 93881993671045621 2 57 _ (by decide),
        show power 93881993671045621 2 57 (93881993671045621-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 93881993671045621 2 57 _ (by decide),
        show power 93881993671045621 2 57 ((93881993671045621-1)/92867) = 49866141836978561 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2333 h
    subst q
    refine ⟨2, 61834902143058229, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 93881993671045621 2 57 _ (by decide),
        show power 93881993671045621 2 57 (93881993671045621-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 93881993671045621 2 57 _ (by decide),
        show power 93881993671045621 2 57 ((93881993671045621-1)/2333) = 61834902143058229 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p257 h
    subst q
    refine ⟨2, 90977628312367921, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 93881993671045621 2 57 _ (by decide),
        show power 93881993671045621 2 57 (93881993671045621-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 93881993671045621 2 57 _ (by decide),
        show power 93881993671045621 2 57 ((93881993671045621-1)/257) = 90977628312367921 by decide +kernel]
theorem p62587995780697081 : Nat.Prime 62587995780697081 := by
  apply partial_lucas 62587995780697081 55681288727 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 55681288727 = 92867^1 * 2333^1 * 257^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p92867 h
    subst q
    refine ⟨2, 33275517073222769, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 62587995780697081 2 56 _ (by decide),
        show power 62587995780697081 2 56 (62587995780697081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 62587995780697081 2 56 _ (by decide),
        show power 62587995780697081 2 56 ((62587995780697081-1)/92867) = 33275517073222769 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2333 h
    subst q
    refine ⟨2, 26520976651254638, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 62587995780697081 2 56 _ (by decide),
        show power 62587995780697081 2 56 (62587995780697081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 62587995780697081 2 56 _ (by decide),
        show power 62587995780697081 2 56 ((62587995780697081-1)/2333) = 26520976651254638 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p257 h
    subst q
    refine ⟨2, 23572301738643282, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 62587995780697081 2 56 _ (by decide),
        show power 62587995780697081 2 56 (62587995780697081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 62587995780697081 2 56 _ (by decide),
        show power 62587995780697081 2 56 ((62587995780697081-1)/257) = 23572301738643282 by decide +kernel]
theorem p3739 : Nat.Prime 3739 := by norm_num
theorem p643 : Nat.Prime 643 := by norm_num
theorem p115400497 : Nat.Prime 115400497 := by
  apply partial_lucas 115400497 2404177 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 2404177 = 3739^1 * 643^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3739 h
    subst q
    refine ⟨2, 91459203, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 115400497 2 27 _ (by decide),
        show power 115400497 2 27 (115400497-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 115400497 2 27 _ (by decide),
        show power 115400497 2 27 ((115400497-1)/3739) = 91459203 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p643 h
    subst q
    refine ⟨2, 3322275, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 115400497 2 27 _ (by decide),
        show power 115400497 2 27 (115400497-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 115400497 2 27 _ (by decide),
        show power 115400497 2 27 ((115400497-1)/643) = 3322275 by decide +kernel]
theorem p461601989 : Nat.Prime 461601989 := by
  apply partial_lucas 461601989 115400497 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 115400497 = 115400497^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p115400497 h
    subst q
    refine ⟨2, 16, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 461601989 2 29 _ (by decide),
        show power 461601989 2 29 (461601989-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 461601989 2 29 _ (by decide),
        show power 461601989 2 29 ((461601989-1)/115400497) = 16 by decide +kernel]
theorem p457 : Nat.Prime 457 := by norm_num
theorem p106538198124378061 : Nat.Prime 106538198124378061 := by
  apply partial_lucas 106538198124378061 52738027129 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 52738027129 = 115400497^1 * 457^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p115400497 h
    subst q
    refine ⟨2, 30304873586932823, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 106538198124378061 2 57 _ (by decide),
        show power 106538198124378061 2 57 (106538198124378061-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 106538198124378061 2 57 _ (by decide),
        show power 106538198124378061 2 57 ((106538198124378061-1)/115400497) = 30304873586932823 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p457 h
    subst q
    refine ⟨2, 73749353586432615, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 106538198124378061 2 57 _ (by decide),
        show power 106538198124378061 2 57 (106538198124378061-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 106538198124378061 2 57 _ (by decide),
        show power 106538198124378061 2 57 ((106538198124378061-1)/457) = 73749353586432615 by decide +kernel]
theorem p71025465416252041 : Nat.Prime 71025465416252041 := by
  apply partial_lucas 71025465416252041 52738027129 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 52738027129 = 115400497^1 * 457^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p115400497 h
    subst q
    refine ⟨2, 29429745330584997, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 71025465416252041 2 56 _ (by decide),
        show power 71025465416252041 2 56 (71025465416252041-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 71025465416252041 2 56 _ (by decide),
        show power 71025465416252041 2 56 ((71025465416252041-1)/115400497) = 29429745330584997 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p457 h
    subst q
    refine ⟨2, 46503127387511352, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 71025465416252041 2 56 _ (by decide),
        show power 71025465416252041 2 56 (71025465416252041-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 71025465416252041 2 56 _ (by decide),
        show power 71025465416252041 2 56 ((71025465416252041-1)/457) = 46503127387511352 by decide +kernel]
theorem p461601991 : Nat.Prime 461601991 := by
  apply partial_lucas 461601991 37017 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 37017 = 457^1 * 3^4 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p457 h
    subst q
    refine ⟨2, 291512737, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 461601991 2 29 _ (by decide),
        show power 461601991 2 29 (461601991-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 461601991 2 29 _ (by decide),
        show power 461601991 2 29 ((461601991-1)/457) = 291512737 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨2, 283671537, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 461601991 2 29 _ (by decide),
        show power 461601991 2 29 (461601991-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 461601991 2 29 _ (by decide),
        show power 461601991 2 29 ((461601991-1)/3) = 283671537 by decide +kernel]
theorem p1933 : Nat.Prime 1933 := by norm_num
theorem p289951 : Nat.Prime 289951 := by
  apply partial_lucas 289951 1933 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1933 = 1933^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p1933 h
    subst q
    refine ⟨2, 155538, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 289951 2 19 _ (by decide),
        show power 289951 2 19 (289951-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 289951 2 19 _ (by decide),
        show power 289951 2 19 ((289951-1)/1933) = 155538 by decide +kernel]
theorem p106538199047582041 : Nat.Prime 106538199047582041 := by
  apply partial_lucas 106538199047582041 26369013793 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 26369013793 = 289951^1 * 457^1 * 199^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p289951 h
    subst q
    refine ⟨2, 27251781778058052, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 106538199047582041 2 57 _ (by decide),
        show power 106538199047582041 2 57 (106538199047582041-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 106538199047582041 2 57 _ (by decide),
        show power 106538199047582041 2 57 ((106538199047582041-1)/289951) = 27251781778058052 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p457 h
    subst q
    refine ⟨2, 78169901086769868, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 106538199047582041 2 57 _ (by decide),
        show power 106538199047582041 2 57 (106538199047582041-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 106538199047582041 2 57 _ (by decide),
        show power 106538199047582041 2 57 ((106538199047582041-1)/457) = 78169901086769868 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p199 h
    subst q
    refine ⟨2, 43688441593863812, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 106538199047582041 2 57 _ (by decide),
        show power 106538199047582041 2 57 (106538199047582041-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 106538199047582041 2 57 _ (by decide),
        show power 106538199047582041 2 57 ((106538199047582041-1)/199) = 43688441593863812 by decide +kernel]
theorem p71025466031721361 : Nat.Prime 71025466031721361 := by
  apply partial_lucas 71025466031721361 26369013793 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 26369013793 = 289951^1 * 457^1 * 199^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p289951 h
    subst q
    refine ⟨2, 761449366335746, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 71025466031721361 2 56 _ (by decide),
        show power 71025466031721361 2 56 (71025466031721361-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 71025466031721361 2 56 _ (by decide),
        show power 71025466031721361 2 56 ((71025466031721361-1)/289951) = 761449366335746 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p457 h
    subst q
    refine ⟨2, 26188804908824210, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 71025466031721361 2 56 _ (by decide),
        show power 71025466031721361 2 56 (71025466031721361-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 71025466031721361 2 56 _ (by decide),
        show power 71025466031721361 2 56 ((71025466031721361-1)/457) = 26188804908824210 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p199 h
    subst q
    refine ⟨2, 69400668418381542, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 71025466031721361 2 56 _ (by decide),
        show power 71025466031721361 2 56 (71025466031721361-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 71025466031721361 2 56 _ (by decide),
        show power 71025466031721361 2 56 ((71025466031721361-1)/199) = 69400668418381542 by decide +kernel]
theorem p659 : Nat.Prime 659 := by norm_num
theorem p613 : Nat.Prime 613 := by norm_num
theorem p20198351 : Nat.Prime 20198351 := by
  apply partial_lucas 20198351 403967 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 403967 = 659^1 * 613^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p659 h
    subst q
    refine ⟨2, 1988774, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 20198351 2 25 _ (by decide),
        show power 20198351 2 25 (20198351-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 20198351 2 25 _ (by decide),
        show power 20198351 2 25 ((20198351-1)/659) = 1988774 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p613 h
    subst q
    refine ⟨2, 11263636, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 20198351 2 25 _ (by decide),
        show power 20198351 2 25 (20198351-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 20198351 2 25 _ (by decide),
        show power 20198351 2 25 ((20198351-1)/613) = 11263636 by decide +kernel]
theorem p121190107 : Nat.Prime 121190107 := by
  apply partial_lucas 121190107 20198351 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 20198351 = 20198351^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p20198351 h
    subst q
    refine ⟨2, 64, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 121190107 2 27 _ (by decide),
        show power 121190107 2 27 (121190107-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 121190107 2 27 _ (by decide),
        show power 121190107 2 27 ((121190107-1)/20198351) = 64 by decide +kernel]
theorem p484760429 : Nat.Prime 484760429 := by
  apply partial_lucas 484760429 121190107 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 121190107 = 121190107^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p121190107 h
    subst q
    refine ⟨2, 16, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 484760429 2 29 _ (by decide),
        show power 484760429 2 29 (484760429-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 484760429 2 29 _ (by decide),
        show power 484760429 2 29 ((484760429-1)/121190107) = 16 by decide +kernel]
theorem p3331 : Nat.Prime 3331 := by norm_num
theorem p117496336762132021 : Nat.Prime 117496336762132021 := by
  apply partial_lucas 117496336762132021 403684246417 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 403684246417 = 121190107^1 * 3331^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p121190107 h
    subst q
    refine ⟨2, 7032916882296369, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 117496336762132021 2 57 _ (by decide),
        show power 117496336762132021 2 57 (117496336762132021-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 117496336762132021 2 57 _ (by decide),
        show power 117496336762132021 2 57 ((117496336762132021-1)/121190107) = 7032916882296369 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3331 h
    subst q
    refine ⟨2, 32210055201552227, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 117496336762132021 2 57 _ (by decide),
        show power 117496336762132021 2 57 (117496336762132021-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 117496336762132021 2 57 _ (by decide),
        show power 117496336762132021 2 57 ((117496336762132021-1)/3331) = 32210055201552227 by decide +kernel]
theorem p78330891174754681 : Nat.Prime 78330891174754681 := by
  apply partial_lucas 78330891174754681 403684246417 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 403684246417 = 121190107^1 * 3331^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p121190107 h
    subst q
    refine ⟨2, 15593148533974923, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 78330891174754681 2 57 _ (by decide),
        show power 78330891174754681 2 57 (78330891174754681-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 78330891174754681 2 57 _ (by decide),
        show power 78330891174754681 2 57 ((78330891174754681-1)/121190107) = 15593148533974923 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3331 h
    subst q
    refine ⟨2, 18926812569548535, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 78330891174754681 2 57 _ (by decide),
        show power 78330891174754681 2 57 (78330891174754681-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 78330891174754681 2 57 _ (by decide),
        show power 78330891174754681 2 57 ((78330891174754681-1)/3331) = 18926812569548535 by decide +kernel]
theorem p484760431 : Nat.Prime 484760431 := by
  apply partial_lucas 484760431 163219 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 163219 = 3331^1 * 7^2 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3331 h
    subst q
    refine ⟨2, 401939402, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 484760431 2 29 _ (by decide),
        show power 484760431 2 29 (484760431-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 484760431 2 29 _ (by decide),
        show power 484760431 2 29 ((484760431-1)/3331) = 401939402 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p7 h
    subst q
    refine ⟨2, 111243017, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 484760431 2 29 _ (by decide),
        show power 484760431 2 29 (484760431-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 484760431 2 29 _ (by decide),
        show power 484760431 2 29 ((484760431-1)/7) = 111243017 by decide +kernel]
theorem p29501 : Nat.Prime 29501 := by
  apply partial_lucas 29501 7375 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 7375 = 5^3 * 59^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p5 h
    subst q
    refine ⟨2, 20802, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 29501 2 15 _ (by decide),
        show power 29501 2 15 (29501-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 29501 2 15 _ (by decide),
        show power 29501 2 15 ((29501-1)/5) = 20802 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p59 h
    subst q
    refine ⟨2, 16435, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 29501 2 15 _ (by decide),
        show power 29501 2 15 (29501-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 29501 2 15 _ (by decide),
        show power 29501 2 15 ((29501-1)/59) = 16435 by decide +kernel]
theorem p117496337731652881 : Nat.Prime 117496337731652881 := by
  apply partial_lucas 117496337731652881 7763158649 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 7763158649 = 29501^1 * 3331^1 * 79^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p29501 h
    subst q
    refine ⟨2, 58710152187337508, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 117496337731652881 2 57 _ (by decide),
        show power 117496337731652881 2 57 (117496337731652881-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 117496337731652881 2 57 _ (by decide),
        show power 117496337731652881 2 57 ((117496337731652881-1)/29501) = 58710152187337508 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3331 h
    subst q
    refine ⟨2, 76549097556104532, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 117496337731652881 2 57 _ (by decide),
        show power 117496337731652881 2 57 (117496337731652881-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 117496337731652881 2 57 _ (by decide),
        show power 117496337731652881 2 57 ((117496337731652881-1)/3331) = 76549097556104532 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p79 h
    subst q
    refine ⟨2, 14394215372484839, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 117496337731652881 2 57 _ (by decide),
        show power 117496337731652881 2 57 (117496337731652881-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 117496337731652881 2 57 _ (by decide),
        show power 117496337731652881 2 57 ((117496337731652881-1)/79) = 14394215372484839 by decide +kernel]
theorem p78330891821101921 : Nat.Prime 78330891821101921 := by
  apply partial_lucas 78330891821101921 7763158649 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 7763158649 = 29501^1 * 3331^1 * 79^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p29501 h
    subst q
    refine ⟨2, 41069929068119152, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 78330891821101921 2 57 _ (by decide),
        show power 78330891821101921 2 57 (78330891821101921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 78330891821101921 2 57 _ (by decide),
        show power 78330891821101921 2 57 ((78330891821101921-1)/29501) = 41069929068119152 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3331 h
    subst q
    refine ⟨2, 41639045449875705, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 78330891821101921 2 57 _ (by decide),
        show power 78330891821101921 2 57 (78330891821101921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 78330891821101921 2 57 _ (by decide),
        show power 78330891821101921 2 57 ((78330891821101921-1)/3331) = 41639045449875705 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p79 h
    subst q
    refine ⟨2, 35823864561645143, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 78330891821101921 2 57 _ (by decide),
        show power 78330891821101921 2 57 (78330891821101921-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 78330891821101921 2 57 _ (by decide),
        show power 78330891821101921 2 57 ((78330891821101921-1)/79) = 35823864561645143 by decide +kernel]
theorem p307 : Nat.Prime 307 := by norm_num
theorem p521416169 : Nat.Prime 521416169 := by
  apply partial_lucas 521416169 716231 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 716231 = 2333^1 * 307^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2333 h
    subst q
    refine ⟨2, 118858228, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 521416169 2 29 _ (by decide),
        show power 521416169 2 29 (521416169-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 521416169 2 29 _ (by decide),
        show power 521416169 2 29 ((521416169-1)/2333) = 118858228 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p307 h
    subst q
    refine ⟨2, 193126759, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 521416169 2 29 _ (by decide),
        show power 521416169 2 29 (521416169-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 521416169 2 29 _ (by decide),
        show power 521416169 2 29 ((521416169-1)/307) = 193126759 by decide +kernel]
theorem p135937410647318281 : Nat.Prime 135937410647318281 := by
  apply partial_lucas 135937410647318281 409583813 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 409583813 = 419^2 * 2333^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p419 h
    subst q
    refine ⟨2, 95223625267956265, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 135937410647318281 2 57 _ (by decide),
        show power 135937410647318281 2 57 (135937410647318281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 135937410647318281 2 57 _ (by decide),
        show power 135937410647318281 2 57 ((135937410647318281-1)/419) = 95223625267956265 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2333 h
    subst q
    refine ⟨2, 52233938696231009, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 135937410647318281 2 57 _ (by decide),
        show power 135937410647318281 2 57 (135937410647318281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 135937410647318281 2 57 _ (by decide),
        show power 135937410647318281 2 57 ((135937410647318281-1)/2333) = 52233938696231009 by decide +kernel]
theorem p90624940431545521 : Nat.Prime 90624940431545521 := by
  apply partial_lucas 90624940431545521 409583813 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 409583813 = 419^2 * 2333^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p419 h
    subst q
    refine ⟨2, 66748167639911563, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 90624940431545521 2 57 _ (by decide),
        show power 90624940431545521 2 57 (90624940431545521-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 90624940431545521 2 57 _ (by decide),
        show power 90624940431545521 2 57 ((90624940431545521-1)/419) = 66748167639911563 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p2333 h
    subst q
    refine ⟨2, 75370131945071433, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 90624940431545521 2 57 _ (by decide),
        show power 90624940431545521 2 57 (90624940431545521-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 90624940431545521 2 57 _ (by decide),
        show power 90624940431545521 2 57 ((90624940431545521-1)/2333) = 75370131945071433 by decide +kernel]
theorem p521416171 : Nat.Prime 521416171 := by
  apply partial_lucas 521416171 175561 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 175561 = 419^2 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p419 h
    subst q
    refine ⟨2, 443515049, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 521416171 2 29 _ (by decide),
        show power 521416171 2 29 (521416171-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 521416171 2 29 _ (by decide),
        show power 521416171 2 29 ((521416171-1)/419) = 443515049 by decide +kernel]
theorem p6679 : Nat.Prime 6679 := by norm_num
theorem p135937411690150621 : Nat.Prime 135937411690150621 := by
  apply partial_lucas 135937411690150621 1172571919 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1172571919 = 419^2 * 6679^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p419 h
    subst q
    refine ⟨2, 57913544368135986, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 135937411690150621 2 57 _ (by decide),
        show power 135937411690150621 2 57 (135937411690150621-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 135937411690150621 2 57 _ (by decide),
        show power 135937411690150621 2 57 ((135937411690150621-1)/419) = 57913544368135986 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p6679 h
    subst q
    refine ⟨2, 80355821942071218, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 135937411690150621 2 57 _ (by decide),
        show power 135937411690150621 2 57 (135937411690150621-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 135937411690150621 2 57 _ (by decide),
        show power 135937411690150621 2 57 ((135937411690150621-1)/6679) = 80355821942071218 by decide +kernel]
theorem p90624941126767081 : Nat.Prime 90624941126767081 := by
  apply partial_lucas 90624941126767081 1172571919 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 1172571919 = 419^2 * 6679^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p419 h
    subst q
    refine ⟨2, 72924249341146350, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 90624941126767081 2 57 _ (by decide),
        show power 90624941126767081 2 57 (90624941126767081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 90624941126767081 2 57 _ (by decide),
        show power 90624941126767081 2 57 ((90624941126767081-1)/419) = 72924249341146350 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p6679 h
    subst q
    refine ⟨2, 82927448233862454, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 90624941126767081 2 57 _ (by decide),
        show power 90624941126767081 2 57 (90624941126767081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 90624941126767081 2 57 _ (by decide),
        show power 90624941126767081 2 57 ((90624941126767081-1)/6679) = 82927448233862454 by decide +kernel]
theorem p89 : Nat.Prime 89 := by norm_num
theorem p90247 : Nat.Prime 90247 := by
  apply partial_lucas 90247 15041 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 15041 = 13^2 * 89^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p13 h
    subst q
    refine ⟨2, 33130, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 90247 2 17 _ (by decide),
        show power 90247 2 17 (90247-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 90247 2 17 _ (by decide),
        show power 90247 2 17 ((90247-1)/13) = 33130 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p89 h
    subst q
    refine ⟨2, 26196, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 90247 2 17 _ (by decide),
        show power 90247 2 17 (90247-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 90247 2 17 _ (by decide),
        show power 90247 2 17 ((90247-1)/89) = 26196 by decide +kernel]
theorem p536428169 : Nat.Prime 536428169 := by
  apply partial_lucas 536428169 90247 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 90247 = 90247^1 by decide] at hd
  have h := hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p90247 h
    subst q
    refine ⟨2, 455894195, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 536428169 2 29 _ (by decide),
        show power 536428169 2 29 (536428169-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 536428169 2 29 _ (by decide),
        show power 536428169 2 29 ((536428169-1)/90247) = 455894195 by decide +kernel]
theorem p743 : Nat.Prime 743 := by norm_num
theorem p143877590248346281 : Nat.Prime 143877590248346281 := by
  apply partial_lucas 143877590248346281 6772405621 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 6772405621 = 90247^1 * 743^1 * 101^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p90247 h
    subst q
    refine ⟨2, 97021818989206959, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 143877590248346281 2 57 _ (by decide),
        show power 143877590248346281 2 57 (143877590248346281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 143877590248346281 2 57 _ (by decide),
        show power 143877590248346281 2 57 ((143877590248346281-1)/90247) = 97021818989206959 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p743 h
    subst q
    refine ⟨2, 136040540293699948, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 143877590248346281 2 57 _ (by decide),
        show power 143877590248346281 2 57 (143877590248346281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 143877590248346281 2 57 _ (by decide),
        show power 143877590248346281 2 57 ((143877590248346281-1)/743) = 136040540293699948 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p101 h
    subst q
    refine ⟨2, 139264008509322348, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 143877590248346281 2 57 _ (by decide),
        show power 143877590248346281 2 57 (143877590248346281-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 143877590248346281 2 57 _ (by decide),
        show power 143877590248346281 2 57 ((143877590248346281-1)/101) = 139264008509322348 by decide +kernel]
theorem p95918393498897521 : Nat.Prime 95918393498897521 := by
  apply partial_lucas 95918393498897521 6772405621 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 6772405621 = 90247^1 * 743^1 * 101^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p90247 h
    subst q
    refine ⟨2, 82038092510891477, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 95918393498897521 2 57 _ (by decide),
        show power 95918393498897521 2 57 (95918393498897521-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 95918393498897521 2 57 _ (by decide),
        show power 95918393498897521 2 57 ((95918393498897521-1)/90247) = 82038092510891477 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p743 h
    subst q
    refine ⟨2, 1078834255733294, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 95918393498897521 2 57 _ (by decide),
        show power 95918393498897521 2 57 (95918393498897521-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 95918393498897521 2 57 _ (by decide),
        show power 95918393498897521 2 57 ((95918393498897521-1)/743) = 1078834255733294 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p101 h
    subst q
    refine ⟨2, 20608285818101985, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 95918393498897521 2 57 _ (by decide),
        show power 95918393498897521 2 57 (95918393498897521-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 95918393498897521 2 57 _ (by decide),
        show power 95918393498897521 2 57 ((95918393498897521-1)/101) = 20608285818101985 by decide +kernel]
theorem p83 : Nat.Prime 83 := by norm_num
theorem p536428171 : Nat.Prime 536428171 := by
  apply partial_lucas 536428171 679023 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 679023 = 101^1 * 83^1 * 3^4 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p101 h
    subst q
    refine ⟨2, 370456220, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 536428171 2 29 _ (by decide),
        show power 536428171 2 29 (536428171-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 536428171 2 29 _ (by decide),
        show power 536428171 2 29 ((536428171-1)/101) = 370456220 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p83 h
    subst q
    refine ⟨2, 524020795, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 536428171 2 29 _ (by decide),
        show power 536428171 2 29 (536428171-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 536428171 2 29 _ (by decide),
        show power 536428171 2 29 ((536428171-1)/83) = 524020795 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p3 h
    subst q
    refine ⟨2, 132146017, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 536428171 2 29 _ (by decide),
        show power 536428171 2 29 (536428171-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 536428171 2 29 _ (by decide),
        show power 536428171 2 29 ((536428171-1)/3) = 132146017 by decide +kernel]
theorem p181 : Nat.Prime 181 := by norm_num
theorem p832963 : Nat.Prime 832963 := by
  apply partial_lucas 832963 10679 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 10679 = 181^1 * 59^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p181 h
    subst q
    refine ⟨2, 362322, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 832963 2 20 _ (by decide),
        show power 832963 2 20 (832963-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 832963 2 20 _ (by decide),
        show power 832963 2 20 ((832963-1)/181) = 362322 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p59 h
    subst q
    refine ⟨2, 666984, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 832963 2 20 _ (by decide),
        show power 832963 2 20 (832963-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 832963 2 20 _ (by decide),
        show power 832963 2 20 ((832963-1)/59) = 666984 by decide +kernel]
theorem p143877591321202621 : Nat.Prime 143877591321202621 := by
  apply partial_lucas 143877591321202621 6982728829 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 6982728829 = 832963^1 * 101^1 * 83^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p832963 h
    subst q
    refine ⟨2, 115175312164649506, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 143877591321202621 2 57 _ (by decide),
        show power 143877591321202621 2 57 (143877591321202621-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 143877591321202621 2 57 _ (by decide),
        show power 143877591321202621 2 57 ((143877591321202621-1)/832963) = 115175312164649506 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p101 h
    subst q
    refine ⟨2, 51901519139181153, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 143877591321202621 2 57 _ (by decide),
        show power 143877591321202621 2 57 (143877591321202621-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 143877591321202621 2 57 _ (by decide),
        show power 143877591321202621 2 57 ((143877591321202621-1)/101) = 51901519139181153 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p83 h
    subst q
    refine ⟨2, 81831782744274595, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 143877591321202621 2 57 _ (by decide),
        show power 143877591321202621 2 57 (143877591321202621-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 143877591321202621 2 57 _ (by decide),
        show power 143877591321202621 2 57 ((143877591321202621-1)/83) = 81831782744274595 by decide +kernel]
theorem p95918394214135081 : Nat.Prime 95918394214135081 := by
  apply partial_lucas 95918394214135081 6982728829 (by decide) (by decide) (by decide)
  intro q hq hd
  rw [show 6982728829 = 832963^1 * 101^1 * 83^1 by decide] at hd
  simp only [mul_assoc, hq.dvd_mul] at hd
  rcases hd with h | h | h
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p832963 h
    subst q
    refine ⟨2, 2950608669059457, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 95918394214135081 2 57 _ (by decide),
        show power 95918394214135081 2 57 (95918394214135081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 95918394214135081 2 57 _ (by decide),
        show power 95918394214135081 2 57 ((95918394214135081-1)/832963) = 2950608669059457 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p101 h
    subst q
    refine ⟨2, 11941476529287163, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 95918394214135081 2 57 _ (by decide),
        show power 95918394214135081 2 57 (95918394214135081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 95918394214135081 2 57 _ (by decide),
        show power 95918394214135081 2 57 ((95918394214135081-1)/101) = 11941476529287163 by decide +kernel]
  · have he := Nat.prime_eq_prime_of_dvd_pow hq p83 h
    subst q
    refine ⟨2, 62100860287434826, ?_, ?_, by decide, by decide +kernel⟩
    · rw [← power_cast 95918394214135081 2 57 _ (by decide),
        show power 95918394214135081 2 57 (95918394214135081-1) = 1 by decide +kernel]
      exact Nat.cast_one
    · rw [← power_cast 95918394214135081 2 57 _ (by decide),
        show power 95918394214135081 2 57 ((95918394214135081-1)/83) = 62100860287434826 by decide +kernel]
end Positive9C0D
end

section
namespace Positive9C0D

theorem certifyRun (t : ℕ) (h : Nat.Prime t)
    (h2 : 2 ∣ t^2+1) (h3 : 3 ∣ t^2+2)
    (hp : Nat.Prime ((t^2+1)/2)) (hq : Nat.Prime ((t^2+2)/3)) : mkRun t :=
  ⟨⟨t,t,h,h,pow_two t⟩,
    ⟨2,(t^2+1)/2,Nat.prime_two,hp,(Nat.mul_div_cancel' h2).symm⟩,
    ⟨3,(t^2+2)/3,Nat.prime_three,hq,(Nat.mul_div_cancel' h3).symm⟩⟩

theorem row661949 : mkTwins 661949 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 661949 p661949 (by decide) (by decide) p219088239301 p146058826201
  · exact certifyRun 661951 p661951 (by decide) (by decide) p219089563201 p146059708801
theorem row6142949 : mkTwins 6142949 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 6142949 p6142949 (by decide) (by decide) p18867911208301 p12578607472201
  · exact certifyRun 6142951 p6142951 (by decide) (by decide) p18867923494201 p12578615662801
theorem row8359919 : mkTwins 8359919 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 8359919 p8359919 (by decide) (by decide) p34944122843281 p23296081895521
  · exact certifyRun 8359921 p8359921 (by decide) (by decide) p34944139563121 p23296093042081
theorem row23304959 : mkTwins 23304959 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 23304959 p23304959 (by decide) (by decide) p271560556995841 p181040371330561
  · exact certifyRun 23304961 p23304961 (by decide) (by decide) p271560603605761 p181040402403841
theorem row68412959 : mkTwins 68412959 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 68412959 p68412959 (by decide) (by decide) p2340166479567841 p1560110986378561
  · exact certifyRun 68412961 p68412961 (by decide) (by decide) p2340166616393761 p1560111077595841
theorem row100319039 : mkTwins 100319039 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 100319039 p100319039 (by decide) (by decide) p5031954792941761 p3354636528627841
  · exact certifyRun 100319041 p100319041 (by decide) (by decide) p5031954993579841 p3354636662386561
theorem row118243259 : mkTwins 118243259 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 118243259 p118243259 (by decide) (by decide) p6990734149470541 p4660489432980361
  · exact certifyRun 118243261 p118243261 (by decide) (by decide) p6990734385957061 p4660489590638041
theorem row123338879 : mkTwins 123338879 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 123338879 p123338879 (by decide) (by decide) p7606239536488321 p5070826357658881
  · exact certifyRun 123338881 p123338881 (by decide) (by decide) p7606239783166081 p5070826522110721
theorem row149016059 : mkTwins 149016059 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 149016059 p149016059 (by decide) (by decide) p11102892919945741 p7401928613297161
  · exact certifyRun 149016061 p149016061 (by decide) (by decide) p11102893217977861 p7401928811985241
theorem row204394049 : mkTwins 204394049 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 204394049 p204394049 (by decide) (by decide) p20888463633307201 p13925642422204801
  · exact certifyRun 204394051 p204394051 (by decide) (by decide) p20888464042095301 p13925642694730201
theorem row256223249 : mkTwins 256223249 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 256223249 p256223249 (by decide) (by decide) p32825176664058001 p21883451109372001
  · exact certifyRun 256223251 p256223251 (by decide) (by decide) p32825177176504501 p21883451451003001
theorem row267444179 : mkTwins 267444179 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 267444179 p267444179 (by decide) (by decide) p35763194440492021 p23842129626994681
  · exact certifyRun 267444181 p267444181 (by decide) (by decide) p35763194975380381 p23842129983586921
theorem row272942279 : mkTwins 272942279 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 272942279 p272942279 (by decide) (by decide) p37248743832856921 p24832495888571281
  · exact certifyRun 272942281 p272942281 (by decide) (by decide) p37248744378741481 p24832496252494321
theorem row275106779 : mkTwins 275106779 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 275106779 p275106779 (by decide) (by decide) p37841869925877421 p25227913283918281
  · exact certifyRun 275106781 p275106781 (by decide) (by decide) p37841870476090981 p25227913650727321
theorem row300327749 : mkTwins 300327749 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 300327749 p300327749 (by decide) (by decide) p45098378409703501 p30065585606469001
  · exact certifyRun 300327751 p300327751 (by decide) (by decide) p45098379010359001 p30065586006906001
theorem row309117959 : mkTwins 309117959 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 309117959 p309117959 (by decide) (by decide) p47776956288162841 p31851304192108561
  · exact certifyRun 309117961 p309117961 (by decide) (by decide) p47776956906398761 p31851304604265841
theorem row315279719 : mkTwins 315279719 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 315279719 p315279719 (by decide) (by decide) p49700650606359481 p33133767070906321
  · exact certifyRun 315279721 p315279721 (by decide) (by decide) p49700651236918921 p33133767491279281
theorem row324789929 : mkTwins 324789929 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 324789929 p324789929 (by decide) (by decide) p52744248989912521 p35162832659941681
  · exact certifyRun 324789931 p324789931 (by decide) (by decide) p52744249639492381 p35162833092994921
theorem row332415269 : mkTwins 332415269 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 332415269 p332415269 (by decide) (by decide) p55249955532171181 p36833303688114121
  · exact certifyRun 332415271 p332415271 (by decide) (by decide) p55249956197001721 p36833304131334481
theorem row383760899 : mkTwins 383760899 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 383760899 p383760899 (by decide) (by decide) p73636213800644101 p49090809200429401
  · exact certifyRun 383760901 p383760901 (by decide) (by decide) p73636214568165901 p49090809712110601
theorem row433317419 : mkTwins 433317419 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 433317419 p433317419 (by decide) (by decide) p93881992804410781 p62587995202940521
  · exact certifyRun 433317421 p433317421 (by decide) (by decide) p93881993671045621 p62587995780697081
theorem row461601989 : mkTwins 461601989 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 461601989 p461601989 (by decide) (by decide) p106538198124378061 p71025465416252041
  · exact certifyRun 461601991 p461601991 (by decide) (by decide) p106538199047582041 p71025466031721361
theorem row484760429 : mkTwins 484760429 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 484760429 p484760429 (by decide) (by decide) p117496336762132021 p78330891174754681
  · exact certifyRun 484760431 p484760431 (by decide) (by decide) p117496337731652881 p78330891821101921
theorem row521416169 : mkTwins 521416169 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 521416169 p521416169 (by decide) (by decide) p135937410647318281 p90624940431545521
  · exact certifyRun 521416171 p521416171 (by decide) (by decide) p135937411690150621 p90624941126767081
theorem row536428169 : mkTwins 536428169 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 536428169 p536428169 (by decide) (by decide) p143877590248346281 p95918393498897521
  · exact certifyRun 536428171 p536428171 (by decide) (by decide) p143877591321202621 p95918394214135081

theorem positive : ∀ r, r ∈ mkValues → mkTwins r := by
  intro r h
  simp only [mkValues, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row661949
  · exact row6142949
  · exact row8359919
  · exact row23304959
  · exact row68412959
  · exact row100319039
  · exact row118243259
  · exact row123338879
  · exact row149016059
  · exact row204394049
  · exact row256223249
  · exact row267444179
  · exact row272942279
  · exact row275106779
  · exact row300327749
  · exact row309117959
  · exact row315279719
  · exact row324789929
  · exact row332415269
  · exact row383760899
  · exact row433317419
  · exact row461601989
  · exact row484760429
  · exact row521416169
  · exact row536428169

end Positive9C0D
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
namespace TwinTable

def residueWord (p lo : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::as => (1 <<< ((a+p-lo%p)%p)) ||| residueWord p lo as

theorem residue_hit (lo i p : ℕ) (as : List ℕ)
    (hs : 6 ≤ lo+i) (hp : 5 < p) (hu : p < 500) (prime : p.Prime)
    (hv : as.all (fun a => decide (a < p) && badIndex p a) = true)
    (ht : mkTwins (90*(lo+i)-1))
    (h : (residueWord p lo as).testBit (i%p) = true) : False := by
  induction as with
  | nil => simp only [residueWord,Nat.zero_testBit] at h; contradiction
  | cons a as ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    rw [residueWord, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · have ha : decide (a < p) = true ∧ badIndex p a = true := by simpa only [Bool.and_eq_true] using hv.1
      have he : i % p = (a+p-lo%p)%p := by
        rw [Nat.testBit_shiftLeft] at h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        have hz : i % p - (a+p-lo%p)%p = 0 := by
          by_contra hn
          have hc : 2 ≤ 2^(i % p - (a+p-lo%p)%p) :=
            Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
              (by omega : 1 ≤ i % p - (a+p-lo%p)%p)
          have hf : (1 : ℕ).testBit (i % p - (a+p-lo%p)%p) = false :=
            Nat.testBit_lt_two_pow (by omega)
          simp [hf] at h
        omega
      have hmod := (remainder_match (a := lo) (i := i) (by omega : 0 < p)
        (of_decide_eq_true ha.1)).2 he
      have hbad := no_bad_index hs hp hu prime ht hmod
      rw [ha.2] at hbad
      contradiction
    · exact ih hv.2 h

structure PeriodClass where
  divisor : ℕ
  shifts : ℕ
  roots : List ℕ

def PeriodClass.sound (b : PeriodClass) : Prop :=
  5 < b.divisor ∧ b.divisor < 500 ∧ b.divisor.Prime ∧
  b.roots.all (fun a => decide (a < b.divisor) && badIndex b.divisor a) = true

def PeriodClass.mask (b : PeriodClass) (lo : ℕ) : ℕ :=
  repeatMask ((residueWord b.divisor lo b.roots) % 2^b.divisor) b.divisor b.shifts

def exclusion (lo : ℕ) : List PeriodClass → ℕ
  | [] => 0
  | b::bs => b.mask lo ||| exclusion lo bs

theorem exclusion_sound (lo i : ℕ) (bs : List PeriodClass)
    (hv : ∀ b ∈ bs, b.sound) (hs : 6 ≤ lo+i)
    (ht : mkTwins (90*(lo+i)-1)) (hit : (exclusion lo bs).testBit i = true) : False := by
  induction bs with
  | nil => simp [exclusion] at hit
  | cons b bs ih =>
    rw [exclusion, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with ha|hb
    · unfold PeriodClass.mask at ha
      rw [periodic_bit (Nat.mod_lt _ (Nat.two_pow_pos _)), Bool.and_eq_true,
        Nat.testBit_mod_two_pow, Bool.and_eq_true] at ha
      obtain ⟨hp,hu,pr,hv⟩ := hv b List.mem_cons_self
      exact residue_hit lo i b.divisor b.roots hs hp hu pr hv ht ha.2.2
    · exact ih (fun b hm => hv b (List.mem_cons_of_mem _ hm)) hb

theorem check_window {lo width : ℕ} (bs : List PeriodClass) (xs : List ℕ)
    (valid : ∀ b ∈ bs, b.sound)
    (cover : (exclusion lo bs ||| survivorBits lo xs) % 2^width = 2^width - 1)
    (hs : xs.all (fun t => decide (lo ≤ t)) = true)
    (k : ℕ) (hk : 6 ≤ k) (hl : lo ≤ k) (hu : k < lo + width)
    (ht : mkTwins (90*k-1)) : k ∈ xs := by
  have hh := congrArg (fun x : ℕ => x.testBit (k-lo)) cover
  have hi : k-lo < width := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hi, decide_true,
    Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at hh
  rcases hh with ha|hb
  · exact (exclusion_sound lo (k-lo) bs valid (by omega) (by rwa [Nat.add_sub_of_le hl]) ha).elim
  · have hx := bits_sound lo (k-lo) xs hs hb
    rwa [Nat.add_sub_of_le hl] at hx

end TwinTable
end

section
namespace TwinTable
def P7 : PeriodClass := ⟨7, 14, [1, 6]⟩
theorem P7_ok : P7.sound := ⟨by decide, by decide, by change Nat.Prime 7; norm_num, by decide +kernel⟩
def P11 : PeriodClass := ⟨11, 14, [1, 2, 5, 6, 9, 10]⟩
theorem P11_ok : P11.sound := ⟨by decide, by decide, by change Nat.Prime 11; norm_num, by decide +kernel⟩
def P13 : PeriodClass := ⟨13, 13, [1, 4, 6, 7, 9, 12]⟩
theorem P13_ok : P13.sound := ⟨by decide, by decide, by change Nat.Prime 13; norm_num, by decide +kernel⟩
def P17 : PeriodClass := ⟨17, 13, [1, 4, 5, 7, 8, 9, 10, 12, 13, 16]⟩
theorem P17_ok : P17.sound := ⟨by decide, by decide, by change Nat.Prime 17; norm_num, by decide +kernel⟩
def P19 : PeriodClass := ⟨19, 13, [1, 4, 9, 10, 15, 18]⟩
theorem P19_ok : P19.sound := ⟨by decide, by decide, by change Nat.Prime 19; norm_num, by decide +kernel⟩
def P23 : PeriodClass := ⟨23, 13, [11, 12]⟩
theorem P23_ok : P23.sound := ⟨by decide, by decide, by change Nat.Prime 23; norm_num, by decide +kernel⟩
def P29 : PeriodClass := ⟨29, 12, [6, 10, 14, 15, 19, 23]⟩
theorem P29_ok : P29.sound := ⟨by decide, by decide, by change Nat.Prime 29; norm_num, by decide +kernel⟩
def P31 : PeriodClass := ⟨31, 12, [10, 21]⟩
theorem P31_ok : P31.sound := ⟨by decide, by decide, by change Nat.Prime 31; norm_num, by decide +kernel⟩
def P37 : PeriodClass := ⟨37, 12, [2, 7, 12, 25, 30, 35]⟩
theorem P37_ok : P37.sound := ⟨by decide, by decide, by change Nat.Prime 37; norm_num, by decide +kernel⟩
def P41 : PeriodClass := ⟨41, 12, [1, 5, 9, 19, 22, 32, 36, 40]⟩
theorem P41_ok : P41.sound := ⟨by decide, by decide, by change Nat.Prime 41; norm_num, by decide +kernel⟩
def P43 : PeriodClass := ⟨43, 12, [7, 11, 15, 28, 32, 36]⟩
theorem P43_ok : P43.sound := ⟨by decide, by decide, by change Nat.Prime 43; norm_num, by decide +kernel⟩
def P47 : PeriodClass := ⟨47, 12, [12, 35]⟩
theorem P47_ok : P47.sound := ⟨by decide, by decide, by change Nat.Prime 47; norm_num, by decide +kernel⟩
def P53 : PeriodClass := ⟨53, 11, [8, 10, 25, 28, 43, 45]⟩
theorem P53_ok : P53.sound := ⟨by decide, by decide, by change Nat.Prime 53; norm_num, by decide +kernel⟩
def P59 : PeriodClass := ⟨59, 11, [5, 16, 19, 40, 43, 54]⟩
theorem P59_ok : P59.sound := ⟨by decide, by decide, by change Nat.Prime 59; norm_num, by decide +kernel⟩
def P61 : PeriodClass := ⟨61, 11, [8, 21, 27, 34, 40, 53]⟩
theorem P61_ok : P61.sound := ⟨by decide, by decide, by change Nat.Prime 61; norm_num, by decide +kernel⟩
def P67 : PeriodClass := ⟨67, 11, [2, 5, 32, 35, 62, 65]⟩
theorem P67_ok : P67.sound := ⟨by decide, by decide, by change Nat.Prime 67; norm_num, by decide +kernel⟩
def P71 : PeriodClass := ⟨71, 11, [15, 56]⟩
theorem P71_ok : P71.sound := ⟨by decide, by decide, by change Nat.Prime 71; norm_num, by decide +kernel⟩
def P73 : PeriodClass := ⟨73, 11, [23, 25, 30, 35, 36, 37, 38, 43, 48, 50]⟩
theorem P73_ok : P73.sound := ⟨by decide, by decide, by change Nat.Prime 73; norm_num, by decide +kernel⟩
def P79 : PeriodClass := ⟨79, 11, [36, 43]⟩
theorem P79_ok : P79.sound := ⟨by decide, by decide, by change Nat.Prime 79; norm_num, by decide +kernel⟩
def P83 : PeriodClass := ⟨83, 11, [12, 13, 37, 46, 70, 71]⟩
theorem P83_ok : P83.sound := ⟨by decide, by decide, by change Nat.Prime 83; norm_num, by decide +kernel⟩
def P89 : PeriodClass := ⟨89, 11, [1, 33, 35, 39, 41, 48, 50, 54, 56, 88]⟩
theorem P89_ok : P89.sound := ⟨by decide, by decide, by change Nat.Prime 89; norm_num, by decide +kernel⟩
def P97 : PeriodClass := ⟨97, 11, [3, 14, 30, 31, 39, 58, 66, 67, 83, 94]⟩
theorem P97_ok : P97.sound := ⟨by decide, by decide, by change Nat.Prime 97; norm_num, by decide +kernel⟩
def P101 : PeriodClass := ⟨101, 10, [1, 10, 46, 55, 91, 100]⟩
theorem P101_ok : P101.sound := ⟨by decide, by decide, by change Nat.Prime 101; norm_num, by decide +kernel⟩
def P103 : PeriodClass := ⟨103, 10, [8, 95]⟩
theorem P103_ok : P103.sound := ⟨by decide, by decide, by change Nat.Prime 103; norm_num, by decide +kernel⟩
def P107 : PeriodClass := ⟨107, 10, [17, 36, 44, 63, 71, 90]⟩
theorem P107_ok : P107.sound := ⟨by decide, by decide, by change Nat.Prime 107; norm_num, by decide +kernel⟩
def P109 : PeriodClass := ⟨109, 10, [19, 23, 27, 82, 86, 90]⟩
theorem P109_ok : P109.sound := ⟨by decide, by decide, by change Nat.Prime 109; norm_num, by decide +kernel⟩
def P113 : PeriodClass := ⟨113, 10, [6, 11, 35, 40, 54, 59, 73, 78, 102, 107]⟩
theorem P113_ok : P113.sound := ⟨by decide, by decide, by change Nat.Prime 113; norm_num, by decide +kernel⟩
def P127 : PeriodClass := ⟨127, 10, [24, 103]⟩
theorem P127_ok : P127.sound := ⟨by decide, by decide, by change Nat.Prime 127; norm_num, by decide +kernel⟩
def P131 : PeriodClass := ⟨131, 10, [16, 39, 60, 71, 92, 115]⟩
theorem P131_ok : P131.sound := ⟨by decide, by decide, by change Nat.Prime 131; norm_num, by decide +kernel⟩
def P137 : PeriodClass := ⟨137, 10, [27, 31, 35, 39, 40, 97, 98, 102, 106, 110]⟩
theorem P137_ok : P137.sound := ⟨by decide, by decide, by change Nat.Prime 137; norm_num, by decide +kernel⟩
def P139 : PeriodClass := ⟨139, 10, [1, 17, 33, 106, 122, 138]⟩
theorem P139_ok : P139.sound := ⟨by decide, by decide, by change Nat.Prime 139; norm_num, by decide +kernel⟩
def P149 : PeriodClass := ⟨149, 10, [22, 48, 74, 75, 101, 127]⟩
theorem P149_ok : P149.sound := ⟨by decide, by decide, by change Nat.Prime 149; norm_num, by decide +kernel⟩
def P151 : PeriodClass := ⟨151, 10, [52, 99]⟩
theorem P151_ok : P151.sound := ⟨by decide, by decide, by change Nat.Prime 151; norm_num, by decide +kernel⟩
def P157 : PeriodClass := ⟨157, 10, [16, 23, 75, 82, 134, 141]⟩
theorem P157_ok : P157.sound := ⟨by decide, by decide, by change Nat.Prime 157; norm_num, by decide +kernel⟩
def P163 : PeriodClass := ⟨163, 10, [2, 31, 67, 96, 132, 161]⟩
theorem P163_ok : P163.sound := ⟨by decide, by decide, by change Nat.Prime 163; norm_num, by decide +kernel⟩
def P167 : PeriodClass := ⟨167, 10, [13, 154]⟩
theorem P167_ok : P167.sound := ⟨by decide, by decide, by change Nat.Prime 167; norm_num, by decide +kernel⟩
def P173 : PeriodClass := ⟨173, 10, [25, 51, 72, 101, 122, 148]⟩
theorem P173_ok : P173.sound := ⟨by decide, by decide, by change Nat.Prime 173; norm_num, by decide +kernel⟩
def P179 : PeriodClass := ⟨179, 10, [2, 21, 25, 154, 158, 177]⟩
theorem P179_ok : P179.sound := ⟨by decide, by decide, by change Nat.Prime 179; norm_num, by decide +kernel⟩
def P181 : PeriodClass := ⟨181, 10, [2, 36, 40, 141, 145, 179]⟩
theorem P181_ok : P181.sound := ⟨by decide, by decide, by change Nat.Prime 181; norm_num, by decide +kernel⟩
def P191 : PeriodClass := ⟨191, 10, [87, 104]⟩
theorem P191_ok : P191.sound := ⟨by decide, by decide, by change Nat.Prime 191; norm_num, by decide +kernel⟩
def P193 : PeriodClass := ⟨193, 10, [15, 42, 54, 72, 84, 109, 121, 139, 151, 178]⟩
theorem P193_ok : P193.sound := ⟨by decide, by decide, by change Nat.Prime 193; norm_num, by decide +kernel⟩
def P197 : PeriodClass := ⟨197, 9, [33, 68, 81, 116, 129, 164]⟩
theorem P197_ok : P197.sound := ⟨by decide, by decide, by change Nat.Prime 197; norm_num, by decide +kernel⟩
def P199 : PeriodClass := ⟨199, 9, [42, 157]⟩
theorem P199_ok : P199.sound := ⟨by decide, by decide, by change Nat.Prime 199; norm_num, by decide +kernel⟩
def P211 : PeriodClass := ⟨211, 9, [62, 68, 74, 137, 143, 149]⟩
theorem P211_ok : P211.sound := ⟨by decide, by decide, by change Nat.Prime 211; norm_num, by decide +kernel⟩
def P223 : PeriodClass := ⟨223, 9, [57, 166]⟩
theorem P223_ok : P223.sound := ⟨by decide, by decide, by change Nat.Prime 223; norm_num, by decide +kernel⟩
def P227 : PeriodClass := ⟨227, 9, [20, 58, 96, 131, 169, 207]⟩
theorem P227_ok : P227.sound := ⟨by decide, by decide, by change Nat.Prime 227; norm_num, by decide +kernel⟩
def P229 : PeriodClass := ⟨229, 9, [9, 28, 47, 182, 201, 220]⟩
theorem P229_ok : P229.sound := ⟨by decide, by decide, by change Nat.Prime 229; norm_num, by decide +kernel⟩
def P233 : PeriodClass := ⟨233, 9, [1, 44, 53, 89, 92, 141, 144, 180, 189, 232]⟩
theorem P233_ok : P233.sound := ⟨by decide, by decide, by change Nat.Prime 233; norm_num, by decide +kernel⟩
def P239 : PeriodClass := ⟨239, 9, [77, 162]⟩
theorem P239_ok : P239.sound := ⟨by decide, by decide, by change Nat.Prime 239; norm_num, by decide +kernel⟩
def P241 : PeriodClass := ⟨241, 9, [62, 73, 83, 93, 104, 137, 148, 158, 168, 179]⟩
theorem P241_ok : P241.sound := ⟨by decide, by decide, by change Nat.Prime 241; norm_num, by decide +kernel⟩
def P251 : PeriodClass := ⟨251, 9, [1, 53, 107, 144, 198, 250]⟩
theorem P251_ok : P251.sound := ⟨by decide, by decide, by change Nat.Prime 251; norm_num, by decide +kernel⟩
def P257 : PeriodClass := ⟨257, 9, [20, 43, 55, 83, 95, 162, 174, 202, 214, 237]⟩
theorem P257_ok : P257.sound := ⟨by decide, by decide, by change Nat.Prime 257; norm_num, by decide +kernel⟩
def P263 : PeriodClass := ⟨263, 9, [38, 225]⟩
theorem P263_ok : P263.sound := ⟨by decide, by decide, by change Nat.Prime 263; norm_num, by decide +kernel⟩
def P269 : PeriodClass := ⟨269, 9, [3, 20, 26, 243, 249, 266]⟩
theorem P269_ok : P269.sound := ⟨by decide, by decide, by change Nat.Prime 269; norm_num, by decide +kernel⟩
def P271 : PeriodClass := ⟨271, 9, [3, 268]⟩
theorem P271_ok : P271.sound := ⟨by decide, by decide, by change Nat.Prime 271; norm_num, by decide +kernel⟩
def P277 : PeriodClass := ⟨277, 9, [40, 53, 133, 144, 224, 237]⟩
theorem P277_ok : P277.sound := ⟨by decide, by decide, by change Nat.Prime 277; norm_num, by decide +kernel⟩
def P281 : PeriodClass := ⟨281, 9, [69, 88, 94, 113, 128, 153, 168, 187, 193, 212]⟩
theorem P281_ok : P281.sound := ⟨by decide, by decide, by change Nat.Prime 281; norm_num, by decide +kernel⟩
def P283 : PeriodClass := ⟨283, 9, [14, 22, 58, 225, 261, 269]⟩
theorem P283_ok : P283.sound := ⟨by decide, by decide, by change Nat.Prime 283; norm_num, by decide +kernel⟩
def P293 : PeriodClass := ⟨293, 9, [122, 135, 140, 153, 158, 171]⟩
theorem P293_ok : P293.sound := ⟨by decide, by decide, by change Nat.Prime 293; norm_num, by decide +kernel⟩
def P307 : PeriodClass := ⟨307, 9, [58, 66, 125, 182, 241, 249]⟩
theorem P307_ok : P307.sound := ⟨by decide, by decide, by change Nat.Prime 307; norm_num, by decide +kernel⟩
def P311 : PeriodClass := ⟨311, 9, [38, 273]⟩
theorem P311_ok : P311.sound := ⟨by decide, by decide, by change Nat.Prime 311; norm_num, by decide +kernel⟩
def P313 : PeriodClass := ⟨313, 9, [9, 42, 80, 111, 151, 162, 202, 233, 271, 304]⟩
theorem P313_ok : P313.sound := ⟨by decide, by decide, by change Nat.Prime 313; norm_num, by decide +kernel⟩
def P317 : PeriodClass := ⟨317, 9, [40, 81, 122, 195, 236, 277]⟩
theorem P317_ok : P317.sound := ⟨by decide, by decide, by change Nat.Prime 317; norm_num, by decide +kernel⟩
def P331 : PeriodClass := ⟨331, 9, [58, 114, 161, 170, 217, 273]⟩
theorem P331_ok : P331.sound := ⟨by decide, by decide, by change Nat.Prime 331; norm_num, by decide +kernel⟩
def P337 : PeriodClass := ⟨337, 9, [39, 54, 62, 77, 161, 176, 260, 275, 283, 298]⟩
theorem P337_ok : P337.sound := ⟨by decide, by decide, by change Nat.Prime 337; norm_num, by decide +kernel⟩
def P347 : PeriodClass := ⟨347, 9, [27, 86, 140, 207, 261, 320]⟩
theorem P347_ok : P347.sound := ⟨by decide, by decide, by change Nat.Prime 347; norm_num, by decide +kernel⟩
def P349 : PeriodClass := ⟨349, 9, [145, 159, 173, 176, 190, 204]⟩
theorem P349_ok : P349.sound := ⟨by decide, by decide, by change Nat.Prime 349; norm_num, by decide +kernel⟩
def P353 : PeriodClass := ⟨353, 9, [27, 51, 74, 75, 176, 177, 278, 279, 302, 326]⟩
theorem P353_ok : P353.sound := ⟨by decide, by decide, by change Nat.Prime 353; norm_num, by decide +kernel⟩
def P359 : PeriodClass := ⟨359, 9, [4, 355]⟩
theorem P359_ok : P359.sound := ⟨by decide, by decide, by change Nat.Prime 359; norm_num, by decide +kernel⟩
def P367 : PeriodClass := ⟨367, 9, [53, 314]⟩
theorem P367_ok : P367.sound := ⟨by decide, by decide, by change Nat.Prime 367; norm_num, by decide +kernel⟩
def P373 : PeriodClass := ⟨373, 9, [3, 29, 61, 312, 344, 370]⟩
theorem P373_ok : P373.sound := ⟨by decide, by decide, by change Nat.Prime 373; norm_num, by decide +kernel⟩
def P379 : PeriodClass := ⟨379, 9, [45, 80, 174, 205, 299, 334]⟩
theorem P379_ok : P379.sound := ⟨by decide, by decide, by change Nat.Prime 379; norm_num, by decide +kernel⟩
def P383 : PeriodClass := ⟨383, 9, [183, 200]⟩
theorem P383_ok : P383.sound := ⟨by decide, by decide, by change Nat.Prime 383; norm_num, by decide +kernel⟩
def P389 : PeriodClass := ⟨389, 9, [16, 105, 134, 255, 284, 373]⟩
theorem P389_ok : P389.sound := ⟨by decide, by decide, by change Nat.Prime 389; norm_num, by decide +kernel⟩
def P397 : PeriodClass := ⟨397, 8, [36, 75, 114, 283, 322, 361]⟩
theorem P397_ok : P397.sound := ⟨by decide, by decide, by change Nat.Prime 397; norm_num, by decide +kernel⟩
def P401 : PeriodClass := ⟨401, 8, [49, 129, 141, 162, 174, 227, 239, 260, 272, 352]⟩
theorem P401_ok : P401.sound := ⟨by decide, by decide, by change Nat.Prime 401; norm_num, by decide +kernel⟩
def P409 : PeriodClass := ⟨409, 8, [50, 64, 147, 162, 164, 245, 247, 262, 345, 359]⟩
theorem P409_ok : P409.sound := ⟨by decide, by decide, by change Nat.Prime 409; norm_num, by decide +kernel⟩
def P419 : PeriodClass := ⟨419, 8, [106, 135, 164, 255, 284, 313]⟩
theorem P419_ok : P419.sound := ⟨by decide, by decide, by change Nat.Prime 419; norm_num, by decide +kernel⟩
def P421 : PeriodClass := ⟨421, 8, [140, 145, 150, 271, 276, 281]⟩
theorem P421_ok : P421.sound := ⟨by decide, by decide, by change Nat.Prime 421; norm_num, by decide +kernel⟩
def P431 : PeriodClass := ⟨431, 8, [91, 340]⟩
theorem P431_ok : P431.sound := ⟨by decide, by decide, by change Nat.Prime 431; norm_num, by decide +kernel⟩
def P433 : PeriodClass := ⟨433, 8, [2, 20, 75, 97, 178, 255, 336, 358, 413, 431]⟩
theorem P433_ok : P433.sound := ⟨by decide, by decide, by change Nat.Prime 433; norm_num, by decide +kernel⟩
def P439 : PeriodClass := ⟨439, 8, [200, 239]⟩
theorem P439_ok : P439.sound := ⟨by decide, by decide, by change Nat.Prime 439; norm_num, by decide +kernel⟩
def P443 : PeriodClass := ⟨443, 8, [49, 64, 79, 364, 379, 394]⟩
theorem P443_ok : P443.sound := ⟨by decide, by decide, by change Nat.Prime 443; norm_num, by decide +kernel⟩
def P449 : PeriodClass := ⟨449, 8, [5, 109, 119, 167, 177, 272, 282, 330, 340, 444]⟩
theorem P449_ok : P449.sound := ⟨by decide, by decide, by change Nat.Prime 449; norm_num, by decide +kernel⟩
def P457 : PeriodClass := ⟨457, 8, [52, 66, 91, 184, 223, 234, 273, 366, 391, 405]⟩
theorem P457_ok : P457.sound := ⟨by decide, by decide, by change Nat.Prime 457; norm_num, by decide +kernel⟩
def P461 : PeriodClass := ⟨461, 8, [148, 189, 210, 251, 272, 313]⟩
theorem P461_ok : P461.sound := ⟨by decide, by decide, by change Nat.Prime 461; norm_num, by decide +kernel⟩
def P463 : PeriodClass := ⟨463, 8, [36, 427]⟩
theorem P463_ok : P463.sound := ⟨by decide, by decide, by change Nat.Prime 463; norm_num, by decide +kernel⟩
def P467 : PeriodClass := ⟨467, 8, [100, 183, 192, 275, 284, 367]⟩
theorem P467_ok : P467.sound := ⟨by decide, by decide, by change Nat.Prime 467; norm_num, by decide +kernel⟩
def P479 : PeriodClass := ⟨479, 8, [165, 314]⟩
theorem P479_ok : P479.sound := ⟨by decide, by decide, by change Nat.Prime 479; norm_num, by decide +kernel⟩
def P487 : PeriodClass := ⟨487, 8, [92, 395]⟩
theorem P487_ok : P487.sound := ⟨by decide, by decide, by change Nat.Prime 487; norm_num, by decide +kernel⟩
def P491 : PeriodClass := ⟨491, 8, [60, 179, 192, 299, 312, 431]⟩
theorem P491_ok : P491.sound := ⟨by decide, by decide, by change Nat.Prime 491; norm_num, by decide +kernel⟩
def P499 : PeriodClass := ⟨499, 8, [34, 61, 156, 343, 438, 465]⟩
theorem P499_ok : P499.sound := ⟨by decide, by decide, by change Nat.Prime 499; norm_num, by decide +kernel⟩
def block0 : List PeriodClass := [P7, P11, P13, P17, P19, P23, P29, P31]
theorem block0_ok : ∀ b ∈ block0, b.sound := by
  simp only [block0, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P7_ok
  · exact P11_ok
  · exact P13_ok
  · exact P17_ok
  · exact P19_ok
  · exact P23_ok
  · exact P29_ok
  · exact P31_ok
def block1 : List PeriodClass := [P37, P41, P43, P47, P53, P59, P61, P67]
theorem block1_ok : ∀ b ∈ block1, b.sound := by
  simp only [block1, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P37_ok
  · exact P41_ok
  · exact P43_ok
  · exact P47_ok
  · exact P53_ok
  · exact P59_ok
  · exact P61_ok
  · exact P67_ok
def block2 : List PeriodClass := [P71, P73, P79, P83, P89, P97, P101, P103]
theorem block2_ok : ∀ b ∈ block2, b.sound := by
  simp only [block2, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P71_ok
  · exact P73_ok
  · exact P79_ok
  · exact P83_ok
  · exact P89_ok
  · exact P97_ok
  · exact P101_ok
  · exact P103_ok
def block3 : List PeriodClass := [P107, P109, P113, P127, P131, P137, P139, P149]
theorem block3_ok : ∀ b ∈ block3, b.sound := by
  simp only [block3, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P107_ok
  · exact P109_ok
  · exact P113_ok
  · exact P127_ok
  · exact P131_ok
  · exact P137_ok
  · exact P139_ok
  · exact P149_ok
def block4 : List PeriodClass := [P151, P157, P163, P167, P173, P179, P181, P191]
theorem block4_ok : ∀ b ∈ block4, b.sound := by
  simp only [block4, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P151_ok
  · exact P157_ok
  · exact P163_ok
  · exact P167_ok
  · exact P173_ok
  · exact P179_ok
  · exact P181_ok
  · exact P191_ok
def block5 : List PeriodClass := [P193, P197, P199, P211, P223, P227, P229, P233]
theorem block5_ok : ∀ b ∈ block5, b.sound := by
  simp only [block5, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P193_ok
  · exact P197_ok
  · exact P199_ok
  · exact P211_ok
  · exact P223_ok
  · exact P227_ok
  · exact P229_ok
  · exact P233_ok
def block6 : List PeriodClass := [P239, P241, P251, P257, P263, P269, P271, P277]
theorem block6_ok : ∀ b ∈ block6, b.sound := by
  simp only [block6, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P239_ok
  · exact P241_ok
  · exact P251_ok
  · exact P257_ok
  · exact P263_ok
  · exact P269_ok
  · exact P271_ok
  · exact P277_ok
def block7 : List PeriodClass := [P281, P283, P293, P307, P311, P313, P317, P331]
theorem block7_ok : ∀ b ∈ block7, b.sound := by
  simp only [block7, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P281_ok
  · exact P283_ok
  · exact P293_ok
  · exact P307_ok
  · exact P311_ok
  · exact P313_ok
  · exact P317_ok
  · exact P331_ok
def block8 : List PeriodClass := [P337, P347, P349, P353, P359, P367, P373, P379]
theorem block8_ok : ∀ b ∈ block8, b.sound := by
  simp only [block8, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P337_ok
  · exact P347_ok
  · exact P349_ok
  · exact P353_ok
  · exact P359_ok
  · exact P367_ok
  · exact P373_ok
  · exact P379_ok
def block9 : List PeriodClass := [P383, P389, P397, P401, P409, P419, P421, P431]
theorem block9_ok : ∀ b ∈ block9, b.sound := by
  simp only [block9, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P383_ok
  · exact P389_ok
  · exact P397_ok
  · exact P401_ok
  · exact P409_ok
  · exact P419_ok
  · exact P421_ok
  · exact P431_ok
def block10 : List PeriodClass := [P433, P439, P443, P449, P457, P461, P463, P467]
theorem block10_ok : ∀ b ∈ block10, b.sound := by
  simp only [block10, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P433_ok
  · exact P439_ok
  · exact P443_ok
  · exact P449_ok
  · exact P457_ok
  · exact P461_ok
  · exact P463_ok
  · exact P467_ok
def block11 : List PeriodClass := [P479, P487, P491, P499]
theorem block11_ok : ∀ b ∈ block11, b.sound := by
  simp only [block11, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact P479_ok
  · exact P487_ok
  · exact P491_ok
  · exact P499_ok
def classes : List PeriodClass := block0 ++ (block1 ++ (block2 ++ (block3 ++ (block4 ++ (block5 ++ (block6 ++ (block7 ++ (block8 ++ (block9 ++ (block10 ++ (block11)))))))))))
theorem classes_ok : ∀ b ∈ classes, b.sound := by
  intro b hb
  simp only [classes, List.mem_append] at hb
  rcases hb with h | h | h | h | h | h | h | h | h | h | h | h
  · exact block0_ok _ h
  · exact block1_ok _ h
  · exact block2_ok _ h
  · exact block3_ok _ h
  · exact block4_ok _ h
  · exact block5_ok _ h
  · exact block6_ok _ h
  · exact block7_ok _ h
  · exact block8_ok _ h
  · exact block9_ok _ h
  · exact block10_ok _ h
  · exact block11_ok _ h
end TwinTable
end

section
namespace TwinWindow6
open TwinTable

def kept : List ℕ := [117, 1360, 1698, 1753, 1859, 1906, 3414, 4690, 5327, 7290, 7355, 7480, 8621, 9607, 9826, 10083, 10619, 11022, 11286, 13314, 13445, 13764, 15382, 15668, 16195, 17108, 17428, 17644, 18447, 18813, 18938, 19071, 19463, 20134, 21182, 22542, 23548, 23866, 23972, 24398, 24588, 26089, 27030, 27529, 27610, 27823, 28702, 29172, 29923, 30313, 31244, 31941, 32685, 35479, 35604, 38405, 39746, 41584, 42299, 42812, 44249, 45489, 47611, 47861, 47968, 48227, 50879, 51686, 52309, 52720, 53599, 53952, 55312, 55333, 55689, 56199, 56675, 58341, 58784, 59111, 59316, 59381, 59579, 61831, 62660, 63357, 64101, 64467, 64768, 64815, 66638, 66693, 66932, 67980, 68255, 69443, 70327, 70697, 71074, 71573, 73323, 73582, 74126, 75262, 76230, 76659, 77322, 77404, 78676, 80036, 80985, 81084, 81198, 82691, 83897, 84539, 84726, 85459, 85470, 85683, 86944, 87820, 88168, 88704, 89763, 89962, 90038, 90438, 91270, 91458, 92584, 92888, 94531, 94710, 95755, 96631, 96826, 98347, 98798, 99858]

theorem cover : (exclusion 6 classes ||| survivorBits 6 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 6 ≤ s) (hu : s < 100006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow6

namespace TwinWindow100006
open TwinTable

def kept : List ℕ := [100030, 100217, 100280, 100298, 101182, 103173, 103932, 105219, 105794, 105823, 106015, 107599, 108012, 108188, 108896, 110653, 111452, 111790, 113150, 113682, 113880, 113883, 114546, 116028, 116036, 116142, 117026, 118118, 118815, 119394, 119431, 119584, 119941, 120068, 120409, 120864, 121586, 122488, 122504, 123112, 123307, 124667, 125375, 128245, 128594, 128755, 130665, 131336, 131835, 133416, 134552, 135198, 136066, 136869, 136887, 137074, 137090, 137870, 137907, 140907, 141034, 141607, 143367, 143873, 143990, 146274, 146710, 147903, 148650, 149266, 150605, 151232, 152017, 152071, 152266, 154074, 155038, 155360, 155493, 155841, 156593, 158004, 158106, 158202, 159052, 159203, 159947, 160295, 160669, 161208, 162412, 162591, 162781, 164915, 165345, 166177, 166467, 167274, 167739, 167963, 168238, 168623, 168677, 169697, 170321, 170342, 171171, 172499, 172513, 172905, 174094, 174471, 177140, 178251, 178313, 178358, 179506, 180877, 181001, 181192, 181540, 181673, 181716, 182702, 184572, 184767, 187150, 187561, 187712, 188188, 189717, 190369, 190564, 191180, 192437, 192519, 192834, 194092, 194378, 194491, 194631, 195554, 196438, 196724, 196786, 198733]

theorem cover : (exclusion 100006 classes ||| survivorBits 100006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 100006 ≤ s) (hu : s < 200006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow100006

namespace TwinWindow200006
open TwinTable

def kept : List ℕ := [200398, 200445, 200504, 201113, 201864, 202184, 202337, 202374, 202561, 204768, 205051, 205345, 206650, 208091, 208145, 208278, 209165, 210228, 210522, 210712, 211307, 211820, 212132, 212483, 212919, 216484, 217173, 220246, 220521, 222142, 223454, 223689, 223975, 224759, 226200, 226369, 226523, 226548, 227290, 228176, 228478, 229247, 231338, 232775, 233977, 234348, 236096, 236379, 236519, 238238, 238425, 239473, 241113, 241967, 242205, 242440, 242499, 242590, 242630, 243423, 243544, 244307, 246517, 248355, 248908, 249546, 249660, 250770, 250903, 251207, 251365, 252465, 253487, 255479, 257756, 258482, 258921, 258944, 260216, 261055, 262720, 263942, 264106, 264862, 266016, 266082, 266515, 266537, 266885, 268088, 268411, 269167, 269805, 270603, 270655, 270897, 273005, 273445, 274666, 277170, 277820, 278462, 278670, 280452, 280789, 280893, 281806, 282319, 284328, 285311, 285563, 286333, 286741, 287107, 287929, 287966, 288127, 288629, 289593, 290451, 290664, 291020, 291148, 291463, 292266, 293384, 294437, 295024, 297752, 298350, 298756, 299024, 299673]

theorem cover : (exclusion 200006 classes ||| survivorBits 200006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 200006 ≤ s) (hu : s < 300006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow200006

namespace TwinWindow300006
open TwinTable

def kept : List ℕ := [300186, 300583, 301158, 303090, 304861, 305357, 306610, 306852, 307281, 307442, 307689, 308539, 309075, 309584, 311659, 311803, 312154, 312239, 312704, 313316, 314013, 315047, 315109, 315747, 316220, 316914, 317611, 319041, 319730, 320856, 322164, 322879, 324222, 324431, 326825, 328408, 329828, 330125, 330928, 331086, 331191, 333058, 334506, 334631, 335013, 335291, 335790, 336053, 336534, 336838, 337725, 338195, 339391, 339419, 339456, 339867, 340062, 340589, 341014, 342111, 342207, 342862, 343406, 346463, 346624, 346658, 347032, 347168, 348124, 348582, 348894, 349118, 349573, 349624, 349760, 349968, 350574, 350849, 351120, 351920, 352594, 353020, 354996, 355113, 355659, 355740, 355997, 357632, 359700, 359791, 361057, 361431, 362344, 363514, 363543, 363755, 364749, 365724, 368405, 368511, 368987, 369021, 369509, 370011, 371847, 372710, 372915, 372929, 375804, 376735, 377627, 377655, 377780, 380564, 380993, 382231, 382463, 383654, 384750, 385877, 386815, 387702, 389077, 389961, 390101, 390119, 390133, 390569, 391032, 391482, 392374, 393034, 393297, 394181, 395145, 395876, 396459, 397126, 397917, 397922, 398291, 398346, 398622, 398874, 399880]

theorem cover : (exclusion 300006 classes ||| survivorBits 300006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 300006 ≤ s) (hu : s < 400006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow300006

namespace TwinWindow400006
open TwinTable

def kept : List ℕ := [401427, 401492, 402376, 403223, 403821, 404331, 405702, 406861, 406931, 407165, 407620, 408592, 409966, 411122, 412199, 412794, 414568, 414729, 415888, 416871, 417310, 417435, 417641, 418007, 418597, 420178, 421957, 423540, 424377, 426935, 426995, 427182, 427845, 428963, 429723, 430610, 430661, 430965, 431732, 432120, 432656, 434639, 434772, 435461, 436660, 437577, 437918, 438940, 439736, 440575, 440762, 440949, 441522, 441628, 442640, 443289, 444293, 444888, 445063, 446145, 447267, 447876, 447956, 448199, 450772, 450970, 451033, 453050, 453120, 453152, 453240, 454373, 454696, 454787, 455143, 455275, 455821, 456178, 456643, 456830, 457013, 457761, 458216, 458323, 458663, 459958, 460533, 460915, 462088, 462997, 463188, 463624, 464438, 464919, 465616, 465798, 466338, 467140, 468993, 471200, 471518, 472600, 472696, 473393, 473855, 474229, 474646, 476487, 476546, 477430, 477459, 477771, 477921, 479729, 480774, 481276, 481712, 482016, 482199, 484213, 484565, 485917, 486236, 486644, 487022, 487898, 488535, 488642, 489206, 489632, 490388, 490677, 491213, 493105, 494226, 494681, 494791, 496862, 497214, 497494, 498017, 499936]

theorem cover : (exclusion 400006 classes ||| survivorBits 400006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 400006 ≤ s) (hu : s < 500006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow400006

namespace TwinTable
def keptJoin0 : List ℕ := TwinWindow6.kept ++ TwinWindow100006.kept ++ TwinWindow200006.kept ++ TwinWindow300006.kept ++ TwinWindow400006.kept

theorem join0_reduce (t : ℕ) (hl : 6 ≤ t) (hu : t < 500006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin0 := by
  simp only [keptJoin0, List.mem_append]
  by_cases h0 : t < 100006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow6.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 200006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow100006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 300006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow200006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 400006
  · exact Or.inl (Or.inr (TwinWindow300006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow400006.reduce t (by omega) (by omega) ht)

end TwinTable
end

section
namespace TwinWindow500006
open TwinTable

def kept : List ℕ := [500134, 500313, 500346, 500848, 500885, 501350, 501834, 502110, 502330, 504067, 504116, 504189, 504390, 505172, 505747, 505934, 506033, 506399, 507031, 507705, 508966, 509407, 509688, 512020, 514210, 514371, 514792, 517444, 520931, 521118, 521792, 521979, 522104, 523211, 523619, 524345, 524652, 525158, 525705, 525808, 527530, 527865, 528957, 529973, 530372, 530556, 531066, 533067, 534069, 534168, 535026, 535990, 537441, 537555, 537750, 540246, 541042, 541790, 542362, 543356, 543403, 543748, 544533, 544640, 545142, 545867, 546348, 546884, 548082, 548299, 548324, 548826, 549029, 549967, 551364, 551393, 551444, 551639, 551925, 553282, 553795, 556314, 556608, 556629, 556798, 556883, 557224, 557645, 559804, 559816, 559827, 561355, 561748, 561899, 562235, 562804, 562889, 563428, 563896, 564091, 564806, 564853, 565386, 565528, 565656, 565749, 565953, 566459, 566485, 568176, 568950, 570203, 571249, 572668, 573939, 576077, 577437, 577530, 577731, 578762, 579022, 579077, 579392, 579465, 579740, 579873, 580331, 581368, 581644, 581661, 582337, 582439, 583191, 583289, 583440, 584152, 584301, 585681, 586498, 586630, 586953, 587228, 587862, 588115, 588500, 589834, 590070, 591866, 591976, 592023, 592665, 593799, 593824, 593842, 593861, 594011, 597751, 597924, 598364]

theorem cover : (exclusion 500006 classes ||| survivorBits 500006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 500006 ≤ s) (hu : s < 600006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow500006

namespace TwinWindow600006
open TwinTable

def kept : List ℕ := [600134, 600834, 601029, 601755, 602389, 602990, 603489, 603585, 605594, 605880, 606903, 607204, 608135, 609924, 610558, 610657, 612924, 613111, 614229, 615318, 616151, 616213, 616278, 616367, 617115, 617885, 619414, 620162, 621148, 621673, 621772, 622695, 623917, 624169, 624866, 625662, 627315, 628745, 630898, 631587, 632023, 632398, 633097, 633505, 633916, 633927, 634051, 635360, 635562, 636248, 637483, 638250, 638370, 638407, 638726, 639338, 639452, 640115, 640713, 641391, 641799, 642122, 642917, 644124, 645029, 645983, 646459, 646646, 647379, 648399, 649729, 650031, 650052, 651149, 652330, 655146, 655574, 656843, 657379, 657902, 658068, 658331, 658361, 658614, 659274, 661507, 663567, 664422, 664430, 665621, 666564, 667763, 670194, 670446, 670941, 671055, 671349, 672602, 672826, 672999, 673325, 674237, 674560, 674817, 676008, 676756, 676793, 676889, 677586, 677651, 679598, 679606, 680269, 681354, 681530, 683394, 683720, 683823, 684112, 685219, 686122, 687019, 687822, 688384, 689637, 690914, 691082, 691779, 692765, 692835, 693058, 694291, 695677, 696215, 696399, 696556, 698570, 698771, 699468, 699493, 699688]

theorem cover : (exclusion 600006 classes ||| survivorBits 600006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 600006 ≤ s) (hu : s < 700006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow600006

namespace TwinWindow700006
open TwinTable

def kept : List ℕ := [700091, 700245, 700318, 700513, 701316, 701605, 702166, 702816, 704069, 704602, 705115, 705196, 705313, 705401, 706123, 706857, 708022, 708073, 708095, 708341, 708656, 708914, 709548, 710024, 710322, 711895, 712467, 713507, 715983, 716037, 716042, 716349, 716378, 716867, 717236, 717351, 718018, 718825, 719001, 719327, 719404, 719561, 720445, 720800, 720811, 722311, 722792, 723642, 723968, 724882, 724937, 725413, 726425, 726869, 729711, 731232, 732581, 732904, 733535, 735269, 735984, 736234, 738257, 738423, 738525, 739214, 740033, 740777, 740945, 742056, 742401, 742914, 743039, 743629, 744209, 744263, 744583, 746111, 746757, 747068, 747201, 747861, 748283, 749086, 749822, 750516, 750956, 751369, 751538, 751814, 752001, 752052, 752932, 753035, 753412, 753485, 753595, 753888, 754262, 755191, 756327, 756345, 759855, 760144, 761589, 763217, 763485, 763745, 764592, 764878, 765695, 766626, 767000, 767811, 768471, 769150, 769486, 770591, 771012, 772497, 774777, 776732, 778360, 778767, 779776, 780791, 781609, 782119, 783853, 784326, 785283, 785419, 785759, 787230, 787493, 787542, 788242, 790948, 791157, 791263, 791611, 792503, 792946, 792971, 793804, 795912, 796518, 798255, 798926, 799648]

theorem cover : (exclusion 700006 classes ||| survivorBits 700006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 700006 ≤ s) (hu : s < 800006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow700006

namespace TwinWindow800006
open TwinTable

def kept : List ℕ := [800459, 800672, 800902, 801042, 801629, 802058, 802776, 803873, 804463, 804536, 804625, 804723, 805849, 805868, 807880, 808038, 808727, 810098, 810472, 811093, 811892, 812991, 815173, 815966, 816020, 816156, 816533, 817014, 817128, 817425, 817451, 817715, 818667, 818870, 818969, 819933, 820108, 820724, 821077, 822279, 823210, 824226, 824421, 824689, 824736, 825092, 826236, 826478, 827192, 827328, 827526, 828583, 829785, 830074, 832730, 832762, 833924, 834111, 834600, 835975, 835986, 836539, 837933, 838225, 838625, 838791, 839678, 839836, 841162, 841687, 841778, 842454, 843367, 843554, 844529, 845089, 847231, 848830, 850476, 850652, 851477, 852199, 854128, 857293, 857358, 857446, 857703, 859415, 860512, 861044, 862370, 862404, 862480, 864141, 865748, 866096, 866297, 866492, 866609, 866660, 867584, 867904, 868311, 868530, 868634, 869074, 869689, 870074, 870181, 870236, 871049, 872043, 872183, 873777, 874239, 874786, 875124, 875347, 875571, 876033, 876106, 877027, 877466, 878852, 878985, 879413, 880789, 880960, 880971, 881844, 882555, 883374, 884210, 884257, 884895, 885141, 885383, 886519, 888423, 889273, 889808, 890307, 891410, 892741, 894194, 895492, 895843, 895991, 897699, 897736, 898656]

theorem cover : (exclusion 800006 classes ||| survivorBits 800006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 800006 ≤ s) (hu : s < 900006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow800006

namespace TwinWindow900006
open TwinTable

def kept : List ℕ := [902239, 902850, 903159, 903196, 906238, 906440, 906986, 907998, 908035, 908219, 908871, 909872, 911713, 911815, 912439, 912795, 914415, 914807, 915325, 916073, 917759, 918827, 918848, 919839, 921573, 922485, 923816, 924271, 924458, 924576, 925015, 925327, 926604, 927061, 927535, 927656, 928931, 929316, 929596, 933629, 934773, 934864, 935938, 936819, 938462, 939843, 940009, 940123, 940888, 940893, 942406, 942440, 943324, 943738, 945557, 947625, 947812, 947973, 947999, 948467, 950136, 951717, 952768, 952864, 953103, 953176, 953703, 953748, 954055, 954111, 956134, 956384, 956876, 957726, 958360, 958800, 960659, 960806, 961755, 961880, 962299, 962882, 964535, 966210, 967354, 967689, 968433, 968609, 969155, 970086, 970541, 970816, 971700, 971890, 971989, 972814, 973299, 973471, 974080, 974641, 975593, 976103, 976253, 977519, 977548, 978486, 978721, 979792, 979865, 980460, 980642, 981087, 981680, 981841, 982308, 983822, 983946, 984162, 984331, 984459, 985504, 986890, 986949, 987584, 988159, 990363, 990777, 990839, 991034, 992126, 994466, 996296, 997103, 999801, 999815]

theorem cover : (exclusion 900006 classes ||| survivorBits 900006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 900006 ≤ s) (hu : s < 1000006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow900006

namespace TwinTable
def keptJoin1 : List ℕ := TwinWindow500006.kept ++ TwinWindow600006.kept ++ TwinWindow700006.kept ++ TwinWindow800006.kept ++ TwinWindow900006.kept

theorem join1_reduce (t : ℕ) (hl : 500006 ≤ t) (hu : t < 1000006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin1 := by
  simp only [keptJoin1, List.mem_append]
  by_cases h0 : t < 600006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow500006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 700006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow600006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 800006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow700006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 900006
  · exact Or.inl (Or.inr (TwinWindow800006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow900006.reduce t (by omega) (by omega) ht)

end TwinTable
end

section
namespace TwinWindow1000006
open TwinTable

def kept : List ℕ := [1000839, 1000937, 1002339, 1003805, 1004281, 1004391, 1004476, 1004549, 1004924, 1005051, 1005573, 1006075, 1007108, 1008205, 1008542, 1009785, 1010160, 1010716, 1011600, 1013339, 1014494, 1015297, 1015935, 1016844, 1017005, 1017195, 1017482, 1019813, 1022102, 1022479, 1023066, 1025302, 1025783, 1027052, 1027089, 1027661, 1027873, 1028030, 1030172, 1030916, 1031532, 1031877, 1031940, 1033721, 1033739, 1034044, 1036662, 1037164, 1037831, 1037935, 1039012, 1039530, 1040457, 1041763, 1042400, 1042423, 1042715, 1043534, 1044409, 1046118, 1046789, 1047163, 1048149, 1048271, 1048520, 1048546, 1048575, 1049682, 1049807, 1050683, 1051130, 1051201, 1052209, 1052524, 1052795, 1054555, 1054830, 1055065, 1056326, 1056734, 1057423, 1057899, 1058673, 1059846, 1059901, 1060007, 1060517, 1060678, 1062919, 1063044, 1063132, 1064100, 1065053, 1066068, 1066744, 1066926, 1067719, 1068078, 1068218, 1069170, 1069952, 1070391, 1072243, 1072482, 1075389, 1075576, 1076072, 1077237, 1077326, 1078231, 1078766, 1078894, 1079041, 1079687, 1083240, 1083815, 1084156, 1084603, 1085297, 1085495, 1086841, 1087343, 1088105, 1088266, 1088479, 1089091, 1089788, 1089876, 1091556, 1092660, 1093474, 1093950, 1094530, 1094888, 1095325, 1095497, 1096230, 1096664, 1097484, 1098251]

theorem cover : (exclusion 1000006 classes ||| survivorBits 1000006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 1000006 ≤ s) (hu : s < 1100006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow1000006

namespace TwinWindow1100006
open TwinTable

def kept : List ℕ := [1100668, 1101152, 1101427, 1101818, 1101940, 1102801, 1102988, 1103039, 1103385, 1103952, 1104059, 1104646, 1104782, 1106003, 1106193, 1106992, 1107561, 1109885, 1110205, 1110270, 1110970, 1114110, 1114160, 1114622, 1114656, 1114670, 1115249, 1115712, 1116679, 1116750, 1118003, 1118861, 1119144, 1119753, 1120688, 1120948, 1121934, 1123598, 1123995, 1124043, 1124123, 1124786, 1124890, 1125457, 1127115, 1127199, 1128361, 1129091, 1129461, 1129835, 1130378, 1131177, 1131265, 1131977, 1132758, 1133818, 1133953, 1134070, 1134767, 1135823, 1136770, 1137612, 1137986, 1139406, 1139666, 1140136, 1141023, 1141437, 1141873, 1142321, 1144117, 1144140, 1144899, 1145679, 1146460, 1147149, 1147242, 1147996, 1148488, 1149166, 1149761, 1151022, 1151374, 1151395, 1151407, 1151883, 1151901, 1155326, 1155388, 1156074, 1156782, 1158612, 1158924, 1158927, 1160261, 1160471, 1160694, 1161769, 1163687, 1164251, 1165029, 1165101, 1165112, 1165208, 1165370, 1167800, 1167987, 1168867, 1168937, 1168988, 1170158, 1171144, 1171742, 1172530, 1173323, 1174056, 1174264, 1174360, 1174397, 1174422, 1174870, 1175276, 1175808, 1176193, 1176879, 1177213, 1178510, 1180582, 1181162, 1182225, 1183010, 1183047, 1183746, 1184846, 1184851, 1185056, 1186325, 1187329, 1187431, 1188371, 1189037, 1189547, 1190002, 1190941, 1191307, 1191447, 1191788, 1192191, 1192264, 1192807, 1193145, 1194281, 1194354, 1194505, 1194604, 1197584, 1198194, 1198897]

theorem cover : (exclusion 1100006 classes ||| survivorBits 1100006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 1100006 ≤ s) (hu : s < 1200006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow1100006

namespace TwinWindow1200006
open TwinTable

def kept : List ℕ := [1200015, 1204023, 1204346, 1205251, 1205438, 1205960, 1205974, 1207133, 1207323, 1209871, 1210037, 1210066, 1210326, 1210381, 1210927, 1211052, 1211845, 1212846, 1212981, 1213347, 1214554, 1214822, 1216285, 1216828, 1220747, 1220926, 1221792, 1222218, 1222757, 1223170, 1223493, 1225312, 1225422, 1227483, 1228014, 1228817, 1231953, 1233760, 1235138, 1235843, 1236968, 1237394, 1237691, 1238941, 1241082, 1241544, 1241555, 1243536, 1246476, 1246502, 1246539, 1246913, 1249908, 1250330, 1252779, 1254073, 1254620, 1256838, 1257113, 1258096, 1260142, 1260145, 1260420, 1260922, 1260989, 1261190, 1262474, 1263017, 1263236, 1263251, 1263468, 1263735, 1265891, 1266562, 1267996, 1268920, 1268946, 1270280, 1271853, 1272297, 1274284, 1274798, 1276205, 1278009, 1279044, 1280242, 1280440, 1280752, 1280814, 1281683, 1284514, 1285809, 1286311, 1286560, 1286813, 1286849, 1288620, 1288900, 1288929, 1290149, 1290468, 1290898, 1291722, 1291943, 1293043, 1293575, 1293927, 1295338, 1295653, 1296386, 1297046, 1297480, 1297714, 1298029, 1298169, 1299163, 1299228]

theorem cover : (exclusion 1200006 classes ||| survivorBits 1200006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 1200006 ≤ s) (hu : s < 1300006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow1200006

namespace TwinWindow1300006
open TwinTable

def kept : List ℕ := [1300010, 1300574, 1300588, 1300600, 1301692, 1301744, 1302759, 1302767, 1303393, 1303690, 1304186, 1304277, 1304306, 1304937, 1305840, 1306448, 1307192, 1308960, 1313210, 1313814, 1313848, 1316032, 1317264, 1318013, 1319183, 1319542, 1320883, 1320987, 1321140, 1323333, 1324617, 1325595, 1326091, 1326255, 1326663, 1328000, 1328884, 1331536, 1332760, 1333197, 1333545, 1334128, 1334630, 1336767, 1337061, 1337065, 1337817, 1338620, 1339679, 1339866, 1342063, 1343521, 1343745, 1344941, 1345040, 1345773, 1346525, 1347448, 1348069, 1349990, 1350716, 1351600, 1352369, 1352684, 1352743, 1353334, 1353679, 1354379, 1354852, 1359985, 1360037, 1360887, 1361532, 1362805, 1363794, 1364454, 1364800, 1367784, 1368092, 1368755, 1369420, 1369438, 1370036, 1370432, 1370619, 1372756, 1374167, 1375337, 1375532, 1376581, 1377644, 1378018, 1381593, 1382077, 1382630, 1382964, 1383616, 1384240, 1385069, 1385681, 1386110, 1386367, 1387657, 1387844, 1388285, 1389484, 1390634, 1391486, 1391962, 1392079, 1392289, 1393135, 1393238, 1393403, 1393439, 1394099, 1394291, 1394510, 1394521, 1395082, 1395643, 1396497, 1398210, 1399681]

theorem cover : (exclusion 1300006 classes ||| survivorBits 1300006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 1300006 ≤ s) (hu : s < 1400006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow1300006

namespace TwinWindow1400006
open TwinTable

def kept : List ℕ := [1400066, 1401766, 1401818, 1402188, 1402364, 1403696, 1403860, 1405121, 1405422, 1405511, 1405609, 1408223, 1408535, 1410357, 1410453, 1410742, 1412411, 1413009, 1413225, 1413258, 1414553, 1415318, 1416833, 1418480, 1418890, 1419381, 1420466, 1421563, 1423518, 1423667, 1423705, 1424504, 1426128, 1428255, 1430510, 1431224, 1431672, 1432270, 1432434, 1434139, 1434888, 1435002, 1437641, 1439141, 1440920, 1441685, 1442397, 1442654, 1444539, 1444747, 1444810, 1445572, 1446354, 1446515, 1447108, 1447794, 1448704, 1449422, 1450519, 1452792, 1452971, 1453361, 1453489, 1454637, 1456991, 1457064, 1458124, 1459572, 1460085, 1460433, 1461127, 1461658, 1461705, 1461952, 1464463, 1464533, 1465097, 1466091, 1466369, 1466902, 1467055, 1467744, 1468896, 1469310, 1469809, 1471738, 1471990, 1472996, 1473656, 1473974, 1474393, 1474616, 1474645, 1475092, 1475602, 1477725, 1478012, 1478150, 1478862, 1479104, 1479779, 1480703, 1481641, 1482621, 1483570, 1484145, 1484871, 1485151, 1485304, 1486851, 1487588, 1487736, 1490239, 1490401, 1490486, 1491399, 1491934, 1492246, 1492538, 1494680, 1495751, 1497213, 1497800, 1498570]

theorem cover : (exclusion 1400006 classes ||| survivorBits 1400006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 1400006 ≤ s) (hu : s < 1500006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow1400006

namespace TwinTable
def keptJoin2 : List ℕ := TwinWindow1000006.kept ++ TwinWindow1100006.kept ++ TwinWindow1200006.kept ++ TwinWindow1300006.kept ++ TwinWindow1400006.kept

theorem join2_reduce (t : ℕ) (hl : 1000006 ≤ t) (hu : t < 1500006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin2 := by
  simp only [keptJoin2, List.mem_append]
  by_cases h0 : t < 1100006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow1000006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 1200006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow1100006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 1300006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow1200006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 1400006
  · exact Or.inl (Or.inr (TwinWindow1300006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow1400006.reduce t (by omega) (by omega) ht)

end TwinTable
end

section
namespace TwinWindow1500006
open TwinTable

def kept : List ℕ := [1500525, 1500998, 1501404, 1503278, 1503630, 1504583, 1505364, 1505452, 1505658, 1508393, 1508892, 1509428, 1510303, 1510975, 1511034, 1512207, 1512709, 1514048, 1514851, 1515038, 1516270, 1516720, 1517318, 1519840, 1521432, 1521517, 1521791, 1521821, 1523078, 1523504, 1523665, 1524460, 1525157, 1525594, 1525935, 1526096, 1526283, 1527232, 1527537, 1527776, 1528688, 1529099, 1529598, 1530272, 1530797, 1531647, 1531842, 1532820, 1533165, 1533210, 1533550, 1533672, 1533844, 1534167, 1534673, 1536267, 1536670, 1538259, 1539556, 1539806, 1539871, 1539956, 1540333, 1544023, 1544125, 1544741, 1545232, 1545833, 1547070, 1547091, 1547385, 1549875, 1550343, 1550432, 1550729, 1550791, 1550882, 1550887, 1551553, 1552540, 1552933, 1553505, 1553633, 1555650, 1555855, 1557798, 1558898, 1559140, 1559379, 1560039, 1561311, 1562319, 1562400, 1562745, 1562876, 1562946, 1563833, 1566029, 1566040, 1566162, 1567020, 1567057, 1567893, 1568996, 1569264, 1570730, 1572347, 1573135, 1573569, 1575563, 1576663, 1577158, 1577326, 1577844, 1578299, 1578694, 1579625, 1580439, 1582787, 1582838, 1584312, 1584674, 1584726, 1585400, 1585621, 1586270, 1586676, 1586882, 1587253, 1587513, 1587913, 1588041, 1590097, 1591223, 1591917, 1593174, 1593342, 1594611, 1597456, 1597552, 1597731, 1598014, 1598989]

theorem cover : (exclusion 1500006 classes ||| survivorBits 1500006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 1500006 ≤ s) (hu : s < 1600006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow1500006

namespace TwinWindow1600006
open TwinTable

def kept : List ℕ := [1600888, 1604764, 1605942, 1606418, 1606803, 1606927, 1607042, 1607877, 1609205, 1609545, 1609996, 1610546, 1612138, 1613510, 1614683, 1614748, 1614998, 1615266, 1616090, 1616626, 1616974, 1617553, 1618173, 1620726, 1620850, 1620952, 1621701, 1622112, 1623596, 1623871, 1624231, 1624704, 1624828, 1625627, 1626441, 1626900, 1626991, 1627509, 1627798, 1629163, 1629448, 1629532, 1629940, 1630226, 1630281, 1630816, 1630878, 1631238, 1632173, 1632733, 1633188, 1633530, 1634017, 1635385, 1636386, 1636437, 1637610, 1639279, 1639789, 1641603, 1642678, 1642776, 1643294, 1644914, 1645262, 1645394, 1645691, 1646312, 1646388, 1646656, 1647459, 1647555, 1647929, 1648405, 1648442, 1648827, 1650345, 1650649, 1650961, 1651416, 1651939, 1652805, 1653524, 1655236, 1655449, 1655734, 1656211, 1656512, 1658764, 1659695, 1659775, 1660087, 1661132, 1663163, 1663181, 1663790, 1664413, 1665352, 1665781, 1665836, 1666525, 1666870, 1667057, 1667923, 1669096, 1670060, 1670596, 1670706, 1671072, 1673214, 1674515, 1675931, 1676353, 1677427, 1677580, 1679158, 1680297, 1680518, 1682062, 1682215, 1682728, 1684405, 1685395, 1685786, 1686997, 1688438, 1688794, 1689152, 1689828, 1690769, 1691602, 1693435, 1693772, 1694821, 1694987, 1696016, 1698099, 1699467]

theorem cover : (exclusion 1600006 classes ||| survivorBits 1600006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 1600006 ≤ s) (hu : s < 1700006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow1600006

namespace TwinWindow1700006
open TwinTable

def kept : List ℕ := [1700153, 1702573, 1704388, 1705077, 1706973, 1707123, 1707449, 1708787, 1708795, 1708990, 1709645, 1710933, 1711409, 1712648, 1712818, 1713954, 1714482, 1715303, 1715821, 1715893, 1717643, 1717716, 1720077, 1720675, 1720737, 1720836, 1722310, 1722355, 1723488, 1724104, 1724231, 1724364, 1724426, 1724635, 1725706, 1726106, 1726333, 1727645, 1728745, 1731095, 1731473, 1733662, 1733743, 1733802, 1733989, 1734187, 1734275, 1734436, 1737006, 1737879, 1738202, 1738261, 1738488, 1739514, 1740032, 1740310, 1741418, 1742843, 1744948, 1745846, 1747156, 1748087, 1748469, 1748784, 1749374, 1750114, 1750543, 1751423, 1752527, 1752938, 1753008, 1754210, 1754482, 1756157, 1756219, 1757514, 1757891, 1757987, 1758138, 1758486, 1760059, 1760267, 1761602, 1761840, 1761848, 1763648, 1764144, 1764381, 1765852, 1766014, 1766354, 1768099, 1768793, 1769617, 1770629, 1770816, 1772873, 1776089, 1776112, 1776460, 1777534, 1778117, 1778455, 1779052, 1779830, 1780376, 1780574, 1781271, 1781351, 1783416, 1784692, 1786073, 1786309, 1787669, 1788145, 1788267, 1788321, 1789494, 1789707, 1790115, 1790199, 1790709, 1791156, 1791930, 1795134, 1795589, 1796186, 1796974, 1799010, 1799091, 1799549]

theorem cover : (exclusion 1700006 classes ||| survivorBits 1700006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 1700006 ≤ s) (hu : s < 1800006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow1700006

namespace TwinWindow1800006
open TwinTable

def kept : List ℕ := [1802419, 1803116, 1803391, 1804348, 1805092, 1805185, 1805793, 1806808, 1807242, 1810531, 1810820, 1811696, 1813651, 1814277, 1814340, 1814535, 1814920, 1815135, 1815224, 1815271, 1815569, 1816427, 1816654, 1817515, 1818425, 1819139, 1819275, 1819326, 1819660, 1820156, 1820192, 1821955, 1821978, 1822873, 1823180, 1824820, 1825392, 1826888, 1827075, 1827551, 1827800, 1827940, 1828115, 1829461, 1830169, 1830580, 1833741, 1833920, 1834654, 1835012, 1835654, 1837264, 1837558, 1837932, 1838361, 1838756, 1838785, 1839471, 1839992, 1840865, 1841910, 1842321, 1842386, 1843112, 1843548, 1843886, 1844260, 1844432, 1844656, 1846028, 1846574, 1846827, 1847843, 1848459, 1848884, 1850350, 1850461, 1851094, 1851153, 1851348, 1851762, 1851861, 1851923, 1851957, 1852513, 1853610, 1853618, 1854307, 1856533, 1858820, 1859440, 1861772, 1863019, 1863228, 1863370, 1863997, 1865586, 1866538, 1866631, 1867099, 1868864, 1869717, 1869725, 1872068, 1873139, 1873674, 1874507, 1874576, 1875573, 1876768, 1876955, 1877605, 1878177, 1878770, 1881217, 1881271, 1881784, 1883373, 1883427, 1883464, 1884813, 1885473, 1886731, 1887168, 1887652, 1888073, 1888583, 1889748, 1889961, 1890551, 1890621, 1892880, 1893239, 1893390, 1893679, 1894644, 1894786, 1895528, 1896216, 1897152, 1899186, 1899807, 1899968]

theorem cover : (exclusion 1800006 classes ||| survivorBits 1800006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 1800006 ≤ s) (hu : s < 1900006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow1800006

namespace TwinWindow1900006
open TwinTable

def kept : List ℕ := [1900602, 1900917, 1903059, 1903249, 1903645, 1904427, 1904833, 1906539, 1906853, 1907176, 1908995, 1910296, 1910407, 1912545, 1914993, 1915625, 1916764, 1917968, 1918620, 1918639, 1918826, 1919005, 1919130, 1920116, 1920641, 1921117, 1921125, 1921150, 1921286, 1923259, 1925077, 1925315, 1927398, 1927908, 1928087, 1928545, 1928652, 1928924, 1929158, 1929613, 1930063, 1931475, 1932439, 1933495, 1933841, 1934075, 1935248, 1936051, 1936561, 1936638, 1936711, 1938779, 1938890, 1939039, 1940760, 1943352, 1943510, 1943667, 1943828, 1944441, 1946667, 1947943, 1948016, 1948713, 1948742, 1949027, 1949251, 1949288, 1950106, 1950718, 1951807, 1953702, 1953791, 1954025, 1954334, 1955686, 1956159, 1956281, 1957230, 1959958, 1961780, 1962287, 1962342, 1962389, 1962480, 1963965, 1964310, 1964399, 1964560, 1965520, 1966209, 1967464, 1969261, 1970566, 1971713, 1973221, 1973613, 1974672, 1975295, 1977341, 1978358, 1978611, 1978644, 1978662, 1978951, 1980069, 1980990, 1982321, 1983418, 1983660, 1983982, 1984260, 1984671, 1985683, 1985804, 1986057, 1986189, 1986215, 1986520, 1986600, 1986827, 1988067, 1988280, 1988998, 1989666, 1990014, 1990578, 1991091, 1993919, 1995242, 1995887, 1995950, 1998059, 1998722, 1999049, 1999525]

theorem cover : (exclusion 1900006 classes ||| survivorBits 1900006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 1900006 ≤ s) (hu : s < 2000006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow1900006

namespace TwinTable
def keptJoin3 : List ℕ := TwinWindow1500006.kept ++ TwinWindow1600006.kept ++ TwinWindow1700006.kept ++ TwinWindow1800006.kept ++ TwinWindow1900006.kept

theorem join3_reduce (t : ℕ) (hl : 1500006 ≤ t) (hu : t < 2000006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin3 := by
  simp only [keptJoin3, List.mem_append]
  by_cases h0 : t < 1600006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow1500006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 1700006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow1600006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 1800006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow1700006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 1900006
  · exact Or.inl (Or.inr (TwinWindow1800006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow1900006.reduce t (by omega) (by omega) ht)

end TwinTable
end

section
namespace TwinWindow2000006
open TwinTable

def kept : List ℕ := [2000838, 2003719, 2004145, 2004527, 2004816, 2005271, 2006308, 2006763, 2008009, 2008482, 2009109, 2009179, 2010250, 2010320, 2010341, 2010720, 2011391, 2011761, 2012007, 2012083, 2012868, 2013466, 2014225, 2015450, 2015874, 2016121, 2016458, 2016495, 2018118, 2019399, 2019974, 2020949, 2021880, 2022178, 2022181, 2022743, 2023156, 2023640, 2026318, 2027711, 2028205, 2028437, 2028964, 2029225, 2029984, 2031143, 2032093, 2032254, 2032690, 2032891, 2033551, 2033665, 2033874, 2034461, 2035829, 2036632, 2036988, 2037571, 2038535, 2039235, 2039334, 2039620, 2039781, 2039994, 2040283, 2041567, 2041728, 2041816, 2045831, 2049484, 2049707, 2050342, 2050781, 2051613, 2051970, 2052234, 2052391, 2052442, 2052801, 2054231, 2055963, 2056824, 2057377, 2057513, 2058009, 2059717, 2060011, 2060165, 2060810, 2062676, 2063292, 2063560, 2063696, 2066540, 2066761, 2067013, 2067200, 2068022, 2068118, 2069543, 2070988, 2071963, 2072660, 2073068, 2073437, 2074802, 2075377, 2075902, 2076599, 2077941, 2078898, 2079157, 2079205, 2079404, 2079987, 2080375, 2081222, 2081376, 2081599, 2082259, 2082953, 2083268, 2084155, 2084877, 2086004, 2086175, 2087005, 2089178, 2089337, 2090564, 2090657, 2091045, 2091848, 2093567, 2094011, 2095350, 2095537, 2095712, 2099398, 2099435]

theorem cover : (exclusion 2000006 classes ||| survivorBits 2000006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 2000006 ≤ s) (hu : s < 2100006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow2000006

namespace TwinWindow2100006
open TwinTable

def kept : List ℕ := [2100200, 2100633, 2100894, 2101367, 2101642, 2102404, 2102812, 2103064, 2103493, 2103574, 2103922, 2104568, 2107017, 2107178, 2109133, 2109258, 2109320, 2110020, 2111046, 2111083, 2111692, 2112388, 2112737, 2112822, 2114684, 2114882, 2115194, 2115256, 2117178, 2117211, 2118134, 2118163, 2118959, 2119234, 2119257, 2119341, 2119847, 2120492, 2121067, 2122677, 2124796, 2125508, 2126358, 2126626, 2126974, 2128976, 2129333, 2130047, 2131033, 2131118, 2131764, 2132959, 2136951, 2137733, 2138433, 2141037, 2143677, 2143838, 2144326, 2145806, 2146133, 2147387, 2147434, 2148066, 2148083, 2148109, 2148344, 2148715, 2149007, 2149704, 2151900, 2152147, 2153764, 2154038, 2154940, 2154948, 2155974, 2157433, 2158691, 2159414, 2159890, 2160260, 2161731, 2161856, 2162542, 2167316, 2169489, 2169776, 2170560, 2170880, 2171752, 2172053, 2173384, 2173707, 2174099, 2174510, 2176512, 2177476, 2178652, 2180332, 2180966, 2181098, 2181748, 2181905, 2182117, 2183225, 2183771, 2184047, 2185557, 2185857, 2186338, 2186390, 2189462, 2190261, 2190892, 2192318, 2193100, 2194481, 2195263, 2195284, 2196194, 2197624, 2199993]

theorem cover : (exclusion 2100006 classes ||| survivorBits 2100006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 2100006 ≤ s) (hu : s < 2200006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow2100006

namespace TwinWindow2200006
open TwinTable

def kept : List ℕ := [2201565, 2202112, 2202200, 2202483, 2202735, 2204473, 2204605, 2205591, 2205892, 2206768, 2207912, 2208243, 2208910, 2211051, 2211388, 2211536, 2212004, 2213372, 2214006, 2214656, 2216001, 2221065, 2222756, 2223653, 2224266, 2224926, 2226892, 2226898, 2228380, 2229139, 2229986, 2230147, 2230386, 2231460, 2232612, 2232916, 2233205, 2233301, 2234052, 2234151, 2234279, 2234848, 2234976, 2235027, 2235361, 2236297, 2236314, 2236369, 2238460, 2238577, 2238987, 2240513, 2240781, 2240968, 2242277, 2242739, 2242893, 2243509, 2243589, 2243696, 2243850, 2244377, 2245009, 2246072, 2246688, 2247534, 2249782, 2250292, 2250339, 2250344, 2250747, 2251410, 2251891, 2252429, 2252588, 2253823, 2253930, 2255503, 2255872, 2256548, 2256917, 2258839, 2259455, 2259943, 2260867, 2261329, 2261340, 2262447, 2264738, 2265468, 2265630, 2268346, 2269880, 2270305, 2271045, 2271713, 2272592, 2272886, 2273087, 2273429, 2273770, 2274155, 2274815, 2275039, 2275801, 2276300, 2277847, 2279020, 2281199, 2281261, 2281601, 2282805, 2283361, 2284139, 2284168, 2284649, 2285840, 2286086, 2289745, 2290442, 2290974, 2291172, 2292418, 2292521, 2293382, 2293816, 2294388, 2294541, 2296499, 2298145, 2298788, 2299315, 2299729, 2299796]

theorem cover : (exclusion 2200006 classes ||| survivorBits 2200006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 2200006 ≤ s) (hu : s < 2300006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow2200006

namespace TwinWindow2300006
open TwinTable

def kept : List ℕ := [2300646, 2300800, 2301548, 2301681, 2301933, 2302066, 2302347, 2304339, 2305571, 2306575, 2310077, 2310506, 2310807, 2310927, 2311034, 2311405, 2311470, 2311983, 2312065, 2313209, 2313462, 2314403, 2314536, 2314601, 2314700, 2315848, 2318290, 2320817, 2321007, 2321140, 2321246, 2322427, 2324072, 2324410, 2325942, 2326082, 2326184, 2327574, 2328011, 2328165, 2328428, 2328505, 2328539, 2329023, 2329507, 2329946, 2330643, 2331417, 2331805, 2332267, 2332470, 2333536, 2335494, 2336227, 2339087, 2339521, 2340660, 2341225, 2341430, 2342637, 2342849, 2343096, 2344555, 2346006, 2346836, 2346997, 2348416, 2348621, 2350528, 2350715, 2351060, 2352105, 2353270, 2354740, 2354961, 2355262, 2356214, 2356625, 2360439, 2360776, 2360878, 2361065, 2364035, 2364091, 2364919, 2365293, 2365550, 2366130, 2366822, 2368051, 2368293, 2368982, 2369474, 2370100, 2371145, 2371549, 2372752, 2373070, 2373217, 2373639, 2374031, 2374614, 2374694, 2376580, 2379535, 2380521, 2381277, 2381496, 2381533, 2381629, 2381745, 2382208, 2386046, 2386241, 2387172, 2387627, 2387752, 2387851, 2390645, 2391048, 2392387, 2392416, 2393113, 2396079, 2396331, 2397190, 2397920, 2398872, 2399581]

theorem cover : (exclusion 2300006 classes ||| survivorBits 2300006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 2300006 ≤ s) (hu : s < 2400006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow2300006

namespace TwinWindow2400006
open TwinTable

def kept : List ℕ := [2404010, 2404160, 2405587, 2405634, 2406518, 2407368, 2407772, 2409022, 2409781, 2410951, 2413114, 2413122, 2413348, 2413785, 2414661, 2414734, 2415116, 2415343, 2415567, 2416040, 2416165, 2417264, 2417704, 2418570, 2419420, 2419443, 2420275, 2420415, 2421078, 2421669, 2422511, 2423106, 2423619, 2423722, 2423832, 2426042, 2426427, 2426889, 2427399, 2427462, 2428181, 2430150, 2430391, 2431257, 2431476, 2431949, 2433142, 2436273, 2436800, 2437222, 2439166, 2439239, 2440914, 2442209, 2446719, 2447331, 2447547, 2448428, 2448864, 2449575, 2449884, 2450037, 2450242, 2450632, 2451111, 2452655, 2454389, 2455240, 2457063, 2457569, 2457738, 2458118, 2459849, 2460773, 2460799, 2460869, 2460923, 2461144, 2461547, 2462159, 2462640, 2463557, 2464569, 2464777, 2467091, 2468627, 2468672, 2469584, 2471058, 2471165, 2471641, 2473534, 2473585, 2474568, 2475062, 2475268, 2475543, 2475554, 2476056, 2476339, 2476885, 2477017, 2477472, 2480629, 2480980, 2481204, 2481490, 2481692, 2482714, 2482898, 2483213, 2483723, 2484820, 2485168, 2485355, 2485623, 2487097, 2489021, 2489307, 2489568, 2490826, 2491738, 2492784, 2493337, 2493384, 2493528, 2494489, 2495496, 2495600, 2495790, 2496835, 2497077, 2498405, 2499952]

theorem cover : (exclusion 2400006 classes ||| survivorBits 2400006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 2400006 ≤ s) (hu : s < 2500006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow2400006

namespace TwinTable
def keptJoin4 : List ℕ := TwinWindow2000006.kept ++ TwinWindow2100006.kept ++ TwinWindow2200006.kept ++ TwinWindow2300006.kept ++ TwinWindow2400006.kept

theorem join4_reduce (t : ℕ) (hl : 2000006 ≤ t) (hu : t < 2500006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin4 := by
  simp only [keptJoin4, List.mem_append]
  by_cases h0 : t < 2100006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow2000006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 2200006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow2100006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 2300006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow2200006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 2400006
  · exact Or.inl (Or.inr (TwinWindow2300006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow2400006.reduce t (by omega) (by omega) ht)

end TwinTable
end

section
namespace TwinWindow2500006
open TwinTable

def kept : List ℕ := [2501000, 2501125, 2502602, 2503673, 2504268, 2507370, 2509665, 2509829, 2509951, 2511722, 2511803, 2512359, 2514626, 2514790, 2515879, 2515994, 2516082, 2516847, 2517595, 2518700, 2523308, 2523601, 2526223, 2526704, 2528713, 2529028, 2529226, 2529343, 2530822, 2531147, 2531807, 2532351, 2532819, 2533325, 2533414, 2533835, 2534264, 2535536, 2535816, 2537197, 2537363, 2538440, 2540018, 2540172, 2540678, 2540835, 2541030, 2541290, 2541502, 2543999, 2545140, 2545455, 2548847, 2549246, 2549841, 2551479, 2552352, 2552547, 2553423, 2553470, 2554757, 2554911, 2556491, 2557126, 2557508, 2559333, 2559692, 2561996, 2563220, 2564669, 2566879, 2567323, 2567495, 2570638, 2571301, 2571363, 2573259, 2574367, 2574392, 2575279, 2576824, 2577440, 2578067, 2578254, 2578392, 2578730, 2579174, 2579866, 2579969, 2580141, 2580487, 2581212, 2582606, 2583677, 2583875, 2584215, 2584920, 2585723, 2585921, 2586995, 2587130, 2589902, 2593250, 2593888, 2595549, 2596410, 2596909, 2597122, 2597844, 2598248, 2598516, 2599439]

theorem cover : (exclusion 2500006 classes ||| survivorBits 2500006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 2500006 ≤ s) (hu : s < 2600006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow2500006

namespace TwinWindow2600006
open TwinTable

def kept : List ℕ := [2600419, 2600535, 2601529, 2602366, 2602442, 2602974, 2603190, 2603879, 2604066, 2604261, 2604924, 2605111, 2605372, 2605915, 2606446, 2606783, 2607033, 2607477, 2607766, 2609072, 2609721, 2610608, 2611716, 2611840, 2614300, 2617552, 2617904, 2618249, 2618796, 2618954, 2620615, 2620790, 2621062, 2623327, 2623610, 2624505, 2624695, 2626367, 2627144, 2628234, 2629645, 2631291, 2631351, 2632095, 2632248, 2632380, 2633711, 2635388, 2635805, 2636714, 2637297, 2639094, 2639406, 2639843, 2640157, 2640675, 2641228, 2641496, 2641896, 2641933, 2642208, 2642248, 2642684, 2643058, 2643553, 2644653, 2644738, 2645016, 2645508, 2646171, 2646486, 2646707, 2649192, 2649694, 2649728, 2649805, 2651436, 2651646, 2652507, 2652983, 2653035, 2653380, 2654080, 2654858, 2655117, 2655198, 2656188, 2656321, 2656808, 2657718, 2658905, 2659631, 2660299, 2662543, 2664259, 2665887, 2666414, 2666804, 2667247, 2667353, 2668050, 2668292, 2669308, 2669422, 2670125, 2670785, 2671170, 2671310, 2671357, 2671482, 2671918, 2671926, 2672168, 2673286, 2674217, 2674565, 2675083, 2675270, 2675335, 2675585, 2675871, 2677041, 2677140, 2678195, 2678302, 2680813, 2681206, 2683354, 2684113, 2684136, 2685441, 2686478, 2686929, 2687006, 2687417, 2687732, 2688595, 2689372, 2689398, 2690303, 2690894, 2691021, 2691307, 2691374, 2691642, 2693072, 2693210, 2694585, 2695194, 2696829]

theorem cover : (exclusion 2600006 classes ||| survivorBits 2600006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 2600006 ≤ s) (hu : s < 2700006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow2600006

namespace TwinWindow2700006
open TwinTable

def kept : List ℕ := [2700742, 2701218, 2701387, 2702318, 2704159, 2705703, 2706088, 2707052, 2707346, 2707422, 2707507, 2709088, 2709590, 2709718, 2711009, 2711460, 2712673, 2713982, 2714169, 2714631, 2715149, 2715464, 2718357, 2718812, 2719153, 2721961, 2722548, 2723131, 2725081, 2725335, 2726038, 2727205, 2727296, 2727410, 2728481, 2730611, 2731256, 2731594, 2732650, 2733258, 2733988, 2734431, 2735400, 2735549, 2736456, 2736671, 2737805, 2737870, 2737878, 2738666, 2738970, 2740584, 2741230, 2741783, 2743921, 2744126, 2744669, 2748860, 2749425, 2749450, 2751045, 2751518, 2751635, 2751668, 2752082, 2752456, 2753777, 2753909, 2754099, 2754661, 2755298, 2755431, 2755966, 2757058, 2757729, 2758712, 2759148, 2759468, 2759676, 2759710, 2760222, 2760667, 2760755, 2762060, 2764164, 2765206, 2767461, 2767552, 2767937, 2769093, 2769247, 2769847, 2770929, 2771156, 2771563, 2771618, 2772003, 2772312, 2772635, 2772833, 2774691, 2775154, 2775318, 2775677, 2775703, 2776953, 2777679, 2778142, 2778240, 2779480, 2779774, 2780880, 2782447, 2782699, 2782923, 2783557, 2784005, 2784654, 2784870, 2785640, 2786399, 2789017, 2789493, 2789927, 2790128, 2791100, 2792031, 2792057, 2792584, 2792618, 2792709, 2794355, 2794480, 2795236, 2797641, 2797758, 2797883, 2798591, 2798716, 2799937]

theorem cover : (exclusion 2700006 classes ||| survivorBits 2700006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 2700006 ≤ s) (hu : s < 2800006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow2700006

namespace TwinWindow2800006
open TwinTable

def kept : List ℕ := [2800289, 2800663, 2800850, 2801362, 2805187, 2805751, 2806107, 2806312, 2807196, 2807522, 2808193, 2808281, 2808369, 2808678, 2808754, 2808908, 2809924, 2811190, 2811981, 2812477, 2812597, 2813650, 2814123, 2814633, 2815750, 2816492, 2817038, 2817085, 2817906, 2818104, 2819175, 2819997, 2820634, 2820946, 2823205, 2823264, 2823286, 2823527, 2824162, 2825097, 2826112, 2826150, 2828746, 2829746, 2830264, 2831722, 2832419, 2833563, 2834583, 2835976, 2836218, 2836314, 2837762, 2838150, 2838454, 2840901, 2841139, 2841564, 2842177, 2844153, 2844259, 2845092, 2846511, 2846925, 2847834, 2848458, 2848744, 2849121, 2849576, 2850796, 2850962, 2852325, 2853198, 2853518, 2853580, 2853716, 2853979, 2854387, 2854889, 2856201, 2856924, 2857320, 2857972, 2859355, 2860286, 2861896, 2863219, 2863593, 2864243, 2864381, 2865203, 2866152, 2866300, 2866784, 2867407, 2867730, 2868569, 2868577, 2869090, 2869475, 2869823, 2870299, 2870431, 2870436, 2871234, 2871388, 2871510, 2873325, 2874974, 2875569, 2878627, 2880673, 2884203, 2885106, 2885696, 2886359, 2886957, 2887537, 2889385, 2889560, 2889590, 2890456, 2892178, 2892718, 2892890, 2893275, 2893844, 2895098, 2895233, 2895310, 2895358, 2897191, 2897664, 2898976]

theorem cover : (exclusion 2800006 classes ||| survivorBits 2800006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 2800006 ≤ s) (hu : s < 2900006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow2800006

namespace TwinWindow2900006
open TwinTable

def kept : List ℕ := [2900440, 2900747, 2900861, 2904333, 2906218, 2906493, 2907292, 2907513, 2908734, 2910091, 2911080, 2911576, 2912089, 2912947, 2914868, 2915344, 2915367, 2917691, 2918050, 2919803, 2920419, 2921215, 2922946, 2923144, 2926378, 2927020, 2927213, 2927400, 2929990, 2930463, 2930496, 2930704, 2932919, 2933245, 2933296, 2933773, 2933942, 2934319, 2935761, 2936274, 2936871, 2937223, 2937634, 2937972, 2938855, 2941187, 2941221, 2941612, 2942618, 2943377, 2944487, 2945862, 2946148, 2946408, 2946731, 2946765, 2946837, 2947766, 2951674, 2951795, 2951897, 2951967, 2952217, 2953277, 2954450, 2954611, 2955087, 2955274, 2955605, 2955708, 2956858, 2957152, 2958116, 2960225, 2961655, 2962032, 2963425, 2964717, 2965134, 2967027, 2968079, 2969626, 2971602, 2973051, 2974675, 2976179, 2976358, 2976439, 2977978, 2978147, 2979116, 2980442, 2980593, 2980794, 2981568, 2983809, 2984707, 2984769, 2988190, 2989056, 2989569, 2991453, 2992283, 2992374, 2993723, 2995062, 2995281, 2997680, 2998032, 2998174, 2998879]

theorem cover : (exclusion 2900006 classes ||| survivorBits 2900006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 2900006 ≤ s) (hu : s < 3000006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow2900006

namespace TwinTable
def keptJoin5 : List ℕ := TwinWindow2500006.kept ++ TwinWindow2600006.kept ++ TwinWindow2700006.kept ++ TwinWindow2800006.kept ++ TwinWindow2900006.kept

theorem join5_reduce (t : ℕ) (hl : 2500006 ≤ t) (hu : t < 3000006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin5 := by
  simp only [keptJoin5, List.mem_append]
  by_cases h0 : t < 2600006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow2500006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 2700006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow2600006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 2800006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow2700006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 2900006
  · exact Or.inl (Or.inr (TwinWindow2800006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow2900006.reduce t (by omega) (by omega) ht)

end TwinTable
end

section
namespace TwinWindow3000006
open TwinTable

def kept : List ℕ := [3000639, 3000741, 3001061, 3001152, 3001313, 3003271, 3003294, 3003418, 3003455, 3003609, 3004815, 3005849, 3006278, 3006286, 3006707, 3006869, 3007056, 3007540, 3008577, 3008691, 3008705, 3009380, 3009640, 3009695, 3009937, 3013281, 3014939, 3015075, 3015324, 3015896, 3017549, 3017791, 3018143, 3018727, 3018979, 3019404, 3019525, 3020251, 3020376, 3020560, 3021000, 3021421, 3021634, 3021923, 3024094, 3024149, 3024816, 3025935, 3026125, 3026933, 3027596, 3029023, 3029029, 3029213, 3029887, 3030269, 3030321, 3031548, 3032326, 3032692, 3033214, 3033418, 3035263, 3036015, 3038654, 3039164, 3039957, 3040895, 3041251, 3043703, 3043898, 3046743, 3046802, 3047146, 3047536, 3048276, 3049475, 3049636, 3049967, 3050325, 3050656, 3050817, 3052067, 3052200, 3053750, 3053900, 3055005, 3055510, 3055580, 3056742, 3059331, 3062111, 3062425, 3062616, 3062958, 3063471, 3063669, 3064355, 3064383, 3064542, 3064607, 3065080, 3065769, 3066598, 3066679, 3067599, 3067911, 3069367, 3069594, 3070251, 3070291, 3070818, 3072373, 3072659, 3072799, 3073073, 3073793, 3074580, 3074654, 3076637, 3078595, 3079157, 3080381, 3080924, 3081312, 3081349, 3081635, 3081830, 3082406, 3083293, 3084664, 3085038, 3086395, 3087744, 3088243, 3088558, 3088719, 3090241, 3090461, 3091161, 3092723, 3093303, 3093402, 3093930, 3094117, 3097372, 3097640, 3099247, 3099712]

theorem cover : (exclusion 3000006 classes ||| survivorBits 3000006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 3000006 ≤ s) (hu : s < 3100006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow3000006

namespace TwinWindow3100006
open TwinTable

def kept : List ℕ := [3100016, 3102432, 3102825, 3104098, 3104878, 3104948, 3106535, 3106646, 3107024, 3108402, 3109719, 3109813, 3109876, 3110929, 3111423, 3111771, 3111937, 3112340, 3112853, 3113191, 3114100, 3114496, 3114675, 3115728, 3115780, 3116344, 3116766, 3117228, 3117392, 3117712, 3118112, 3118503, 3118958, 3119009, 3119160, 3121030, 3121389, 3121610, 3123442, 3124487, 3126776, 3127033, 3127527, 3127824, 3128374, 3129397, 3129592, 3130530, 3131040, 3131487, 3133497, 3133947, 3135121, 3135426, 3135741, 3135990, 3138517, 3141416, 3141453, 3142246, 3145300, 3145329, 3146091, 3146785, 3147063, 3147225, 3147258, 3147386, 3147581, 3147771, 3147833, 3148857, 3148992, 3151437, 3151475, 3151848, 3152996, 3153194, 3153608, 3155878, 3156541, 3156597, 3157807, 3158158, 3159439, 3160175, 3161785, 3166618, 3166779, 3167421, 3167523, 3168267, 3169262, 3169415, 3169925, 3169962, 3170247, 3170897, 3171696, 3172062, 3172843, 3172946, 3173375, 3173662, 3174285, 3175263, 3175356, 3176745, 3176826, 3177039, 3178388, 3179997, 3181006, 3181805, 3182655, 3183448, 3184519, 3184816, 3185556, 3186818, 3187005, 3187613, 3188089, 3188211, 3190920, 3190982, 3191276, 3192717, 3192772, 3193110, 3193484, 3193575, 3193601, 3193762, 3193957, 3194986, 3196130, 3197428, 3198258, 3198650, 3199347, 3199581]

theorem cover : (exclusion 3100006 classes ||| survivorBits 3100006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 3100006 ≤ s) (hu : s < 3200006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow3100006

namespace TwinWindow3200006
open TwinTable

def kept : List ℕ := [3200145, 3200732, 3201315, 3201341, 3202287, 3202735, 3202885, 3203072, 3204043, 3205517, 3206115, 3207911, 3207971, 3208158, 3209209, 3210181, 3210413, 3210665, 3211912, 3212575, 3215072, 3215110, 3215212, 3216822, 3218043, 3218967, 3219088, 3219279, 3219564, 3219785, 3221353, 3221519, 3224078, 3225427, 3225934, 3226325, 3227682, 3227770, 3228045, 3228306, 3228727, 3228943, 3230700, 3231686, 3232416, 3233230, 3234894, 3235372, 3236769, 3238965, 3239316, 3239959, 3240013, 3240729, 3241098, 3241758, 3242067, 3242510, 3243203, 3243713, 3245778, 3246870, 3247325, 3248703, 3248788, 3249459, 3249909, 3251420, 3251945, 3252018, 3253066, 3254160, 3254295, 3254431, 3255333, 3257126, 3258120, 3260033, 3261269, 3261724, 3264363, 3265397, 3265720, 3265889, 3266391, 3266692, 3266986, 3267113, 3268554, 3268559, 3269978, 3270256, 3270857, 3270964, 3271023, 3271551, 3274656, 3275118, 3275132, 3276221, 3276544, 3279859, 3280680, 3281117, 3282323, 3283306, 3284185, 3285363, 3285740, 3286012, 3286400, 3287273, 3287581, 3287820, 3289744, 3290217, 3290284, 3290786, 3292175, 3292523, 3293132, 3293909, 3294793, 3295563, 3296659, 3296660, 3297110, 3298269, 3298864, 3299244]

theorem cover : (exclusion 3200006 classes ||| survivorBits 3200006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 3200006 ≤ s) (hu : s < 3300006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow3200006

namespace TwinWindow3300006
open TwinTable

def kept : List ℕ := [3302148, 3303183, 3303766, 3304364, 3304936, 3305409, 3305822, 3307267, 3307484, 3307769, 3309005, 3310395, 3310897, 3311173, 3311532, 3312852, 3313266, 3315275, 3315793, 3315980, 3316757, 3317582, 3318011, 3318091, 3319012, 3319958, 3320060, 3320408, 3321953, 3322576, 3323757, 3323877, 3324038, 3325359, 3325402, 3328024, 3328509, 3328889, 3329025, 3329121, 3329869, 3330184, 3331258, 3332054, 3334445, 3334888, 3336655, 3336715, 3336975, 3337162, 3337290, 3338288, 3339333, 3341166, 3341679, 3342266, 3344070, 3344565, 3346031, 3346592, 3347102, 3347612, 3349712, 3349882, 3350256, 3350482, 3353859, 3353896, 3355378, 3355539, 3356262, 3357226, 3357273, 3357302, 3357996, 3358033, 3358131, 3358568, 3358605, 3358722, 3358880, 3359738, 3360430, 3360815, 3361200, 3361501, 3362751, 3362968, 3363155, 3363605, 3363771, 3365065, 3365864, 3366374, 3367481, 3368467, 3368578, 3369142, 3369975, 3371386, 3371867, 3372267, 3372904, 3374452, 3374511, 3374693, 3374704, 3374880, 3375089, 3375452, 3375526, 3375874, 3376971, 3377642, 3379589, 3379974, 3380634, 3381422, 3381430, 3381898, 3383343, 3383949, 3384329, 3384579, 3384685, 3386658, 3387057, 3387304, 3387618, 3390270, 3390273, 3391715, 3392228, 3392756, 3393299, 3393577, 3394090, 3395212, 3395319, 3395884, 3396547, 3397350, 3399190, 3399828]

theorem cover : (exclusion 3300006 classes ||| survivorBits 3300006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 3300006 ≤ s) (hu : s < 3400006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow3300006

namespace TwinWindow3400006
open TwinTable

def kept : List ℕ := [3400394, 3403496, 3404859, 3404984, 3406021, 3406902, 3407066, 3408265, 3409619, 3410202, 3410253, 3411866, 3413704, 3415009, 3415739, 3416879, 3417542, 3417663, 3418103, 3418496, 3419845, 3420534, 3421184, 3426148, 3426756, 3427421, 3428443, 3428971, 3429506, 3429543, 3429701, 3432128, 3432476, 3434065, 3434207, 3434644, 3434714, 3435502, 3435681, 3435898, 3437250, 3438094, 3438256, 3439114, 3439982, 3441350, 3441435, 3441596, 3441771, 3441786, 3442821, 3443297, 3443690, 3444914, 3446391, 3447946, 3448742, 3449178, 3449464, 3449927, 3450450, 3450697, 3452379, 3452530, 3452753, 3453590, 3453637, 3453926, 3454360, 3454521, 3456302, 3456919, 3457267, 3457517, 3457696, 3458444, 3458562, 3458616, 3458627, 3459412, 3459596, 3460790, 3463068, 3463288, 3463408, 3463782, 3463988, 3465308, 3467555, 3467592, 3470173, 3470225, 3470547, 3472201, 3472256, 3472315, 3472516, 3473914, 3474375, 3476007, 3477866, 3479611, 3480059, 3481294, 3481343, 3483795, 3484785, 3484918, 3485771, 3487344, 3488041, 3489252, 3490336, 3490953, 3491763, 3492767, 3492786, 3493630, 3494670, 3495100, 3496090, 3497200, 3497960, 3498649]

theorem cover : (exclusion 3400006 classes ||| survivorBits 3400006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 3400006 ≤ s) (hu : s < 3500006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow3400006

namespace TwinTable
def keptJoin6 : List ℕ := TwinWindow3000006.kept ++ TwinWindow3100006.kept ++ TwinWindow3200006.kept ++ TwinWindow3300006.kept ++ TwinWindow3400006.kept

theorem join6_reduce (t : ℕ) (hl : 3000006 ≤ t) (hu : t < 3500006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin6 := by
  simp only [keptJoin6, List.mem_append]
  by_cases h0 : t < 3100006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow3000006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 3200006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow3100006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 3300006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow3200006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 3400006
  · exact Or.inl (Or.inr (TwinWindow3300006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow3400006.reduce t (by omega) (by omega) ht)

end TwinTable
end

section
namespace TwinWindow3500006
open TwinTable

def kept : List ℕ := [3500226, 3500742, 3502712, 3503108, 3503966, 3505213, 3505759, 3506800, 3510434, 3510587, 3510874, 3511097, 3511211, 3512623, 3513081, 3513694, 3513843, 3515211, 3515670, 3515787, 3516147, 3516924, 3517187, 3517434, 3519215, 3521009, 3521037, 3521378, 3522802, 3523270, 3524199, 3524323, 3524726, 3525610, 3525683, 3531671, 3532734, 3533541, 3534230, 3534638, 3537014, 3537303, 3537765, 3538462, 3538587, 3539258, 3540672, 3540771, 3541608, 3541769, 3543291, 3543514, 3543907, 3544494, 3545539, 3546931, 3547115, 3548101, 3548438, 3548790, 3552560, 3553652, 3553734, 3553924, 3554210, 3555578, 3556436, 3558474, 3558646, 3558987, 3559696, 3561430, 3561605, 3562951, 3563523, 3564103, 3564158, 3564337, 3566262, 3566615, 3567223, 3567567, 3570816, 3570933, 3571209, 3571615, 3571813, 3572221, 3572397, 3572488, 3572697, 3572896, 3572943, 3573185, 3573819, 3573955, 3574069, 3575689, 3576885, 3577325, 3577941, 3581256, 3581685, 3581937, 3583492, 3583653, 3584053, 3585249, 3585340, 3585402, 3585535, 3585655, 3587504, 3588405, 3589105, 3589901, 3590015, 3590891, 3591434, 3591885, 3595259, 3596318, 3597220, 3597883, 3599937]

theorem cover : (exclusion 3500006 classes ||| survivorBits 3500006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 3500006 ≤ s) (hu : s < 3600006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow3500006

namespace TwinWindow3600006
open TwinTable

def kept : List ℕ := [3600275, 3600296, 3600413, 3601741, 3601847, 3603369, 3604440, 3604601, 3605462, 3605511, 3606496, 3606930, 3607601, 3608587, 3608777, 3608847, 3611083, 3611109, 3611270, 3612268, 3613152, 3613764, 3613925, 3614593, 3614614, 3614707, 3614809, 3614933, 3615524, 3615719, 3616753, 3617614, 3617926, 3618909, 3620368, 3620386, 3620643, 3620866, 3621083, 3621329, 3625981, 3627998, 3628053, 3629689, 3630370, 3631147, 3631724, 3632626, 3633186, 3634722, 3635042, 3636017, 3636999, 3637450, 3637564, 3638521, 3639116, 3639391, 3640208, 3641825, 3642012, 3646464, 3646515, 3647438, 3647824, 3648806, 3649566, 3651105, 3652465, 3652745, 3653694, 3653790, 3653855, 3654105, 3654471, 3656609, 3657020, 3657360, 3657969, 3659945, 3660451, 3661721, 3662376, 3662542, 3663124, 3663910, 3664386, 3667815, 3667888, 3669515, 3671169, 3673751, 3675100, 3675581, 3676060, 3677102, 3677443, 3680604, 3681025, 3683248, 3683376, 3683815, 3684816, 3685385, 3685411, 3687827, 3688220, 3688836, 3689697, 3690349, 3690547, 3690885, 3691431, 3691688, 3691992, 3692840, 3693063, 3693503, 3695032, 3695820, 3695970, 3695989, 3697265, 3697302, 3697587, 3699330]

theorem cover : (exclusion 3600006 classes ||| survivorBits 3600006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 3600006 ≤ s) (hu : s < 3700006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow3600006

namespace TwinWindow3700006
open TwinTable

def kept : List ℕ := [3700902, 3702912, 3703359, 3703637, 3704404, 3704855, 3704935, 3705793, 3706640, 3707400, 3709508, 3709709, 3710949, 3713582, 3714531, 3714956, 3715418, 3715463, 3716185, 3716962, 3717784, 3718484, 3718580, 3719305, 3719394, 3719445, 3720691, 3721799, 3721861, 3721960, 3723020, 3724703, 3725564, 3725927, 3726814, 3727570, 3727584, 3727661, 3728468, 3729003, 3729271, 3729840, 3730295, 3730664, 3732531, 3733364, 3733891, 3735498, 3736241, 3736509, 3737297, 3737745, 3738654, 3739663, 3739915, 3742632, 3743589, 3744507, 3744788, 3745760, 3745914, 3746871, 3747406, 3748279, 3748979, 3749200, 3751018, 3751316, 3751410, 3756184, 3756504, 3756569, 3757442, 3757666, 3758022, 3758575, 3759808, 3759858, 3761992, 3763126, 3764057, 3764126, 3764449, 3764959, 3765902, 3766110, 3766194, 3767738, 3768061, 3770580, 3771248, 3771617, 3771742, 3772447, 3772912, 3773492, 3773796, 3774053, 3776799, 3777958, 3778086, 3778533, 3779695, 3779919, 3780777, 3781848, 3781939, 3781976, 3785954, 3786274, 3787121, 3788265, 3788484, 3788759, 3792430, 3792462, 3793314, 3794032, 3794788, 3794908, 3796884, 3797885, 3799294, 3799341, 3799378, 3799455]

theorem cover : (exclusion 3700006 classes ||| survivorBits 3700006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 3700006 ≤ s) (hu : s < 3800006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow3700006

namespace TwinWindow3800006
open TwinTable

def kept : List ℕ := [3800027, 3800288, 3802087, 3802817, 3802953, 3803067, 3803441, 3804687, 3804705, 3805469, 3805784, 3806059, 3806096, 3806946, 3809887, 3810165, 3810737, 3811559, 3812728, 3814122, 3814972, 3815126, 3816582, 3816633, 3816706, 3817803, 3818500, 3818789, 3819358, 3820157, 3820458, 3820612, 3821144, 3821326, 3821430, 3821818, 3822002, 3822691, 3822705, 3823552, 3825796, 3827127, 3828440, 3828723, 3829210, 3830032, 3830083, 3830255, 3830647, 3830780, 3831630, 3831670, 3831942, 3832987, 3834820, 3835044, 3835234, 3836968, 3837603, 3837951, 3838266, 3839129, 3839810, 3840790, 3841966, 3843315, 3844173, 3847085, 3847165, 3847412, 3847587, 3848089, 3849142, 3849227, 3850044, 3851642, 3851778, 3852053, 3852149, 3855189, 3857011, 3857098, 3857901, 3858943, 3859104, 3859354, 3860043, 3860105, 3861140, 3861301, 3861718, 3861756, 3862521, 3862768, 3863116, 3864336, 3864850, 3866559, 3866665, 3867328, 3867999, 3868186, 3868231, 3869019, 3869478, 3871931, 3872022, 3872872, 3872887, 3872971, 3873818, 3874094, 3874119, 3874544, 3875186, 3875204, 3875861, 3876173, 3877034, 3877507, 3878178, 3879143, 3879176, 3880375, 3880726, 3881199, 3881545, 3882156, 3883682, 3884213, 3885611, 3885926, 3885996, 3887767, 3888412, 3889585, 3890110, 3891331, 3891345, 3891396, 3892101, 3892793, 3893326, 3894088, 3896009, 3899514]

theorem cover : (exclusion 3800006 classes ||| survivorBits 3800006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 3800006 ≤ s) (hu : s < 3900006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow3800006

namespace TwinWindow3900006
open TwinTable

def kept : List ℕ := [3900783, 3900993, 3902455, 3902811, 3903911, 3904098, 3904563, 3905939, 3906126, 3906313, 3907776, 3908362, 3910119, 3910496, 3910881, 3911014, 3911289, 3912615, 3913499, 3913522, 3914386, 3915480, 3916190, 3916250, 3918072, 3919645, 3920441, 3921141, 3922259, 3924209, 3925574, 3925672, 3926458, 3926629, 3926765, 3926827, 3927558, 3929156, 3929434, 3931315, 3932778, 3933373, 3933743, 3934172, 3934432, 3934653, 3936398, 3937776, 3939206, 3939294, 3944241, 3945898, 3946059, 3946756, 3946896, 3946990, 3947746, 3947955, 3948794, 3949528, 3949865, 3949998, 3951647, 3951959, 3952494, 3953089, 3956612, 3956883, 3957478, 3958061, 3959212, 3959421, 3959909, 3959982, 3961459, 3961844, 3962970, 3963006, 3963853, 3964573, 3965145, 3966149, 3966196, 3966497, 3968044, 3968580, 3969948, 3971355, 3971690, 3972070, 3973174, 3975954, 3977116, 3977867, 3978796, 3980790, 3980930, 3981941, 3982337, 3982652, 3983166, 3983837, 3984599, 3984783, 3984970, 3985293, 3986426, 3986825, 3987123, 3987812, 3988064, 3988285, 3988296, 3988619, 3991764, 3993147, 3994224, 3994258, 3994356, 3994573, 3994921, 3995493, 3996748, 3997697, 3997726, 3998496, 3999278, 3999916]

theorem cover : (exclusion 3900006 classes ||| survivorBits 3900006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 3900006 ≤ s) (hu : s < 4000006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow3900006

namespace TwinTable
def keptJoin7 : List ℕ := TwinWindow3500006.kept ++ TwinWindow3600006.kept ++ TwinWindow3700006.kept ++ TwinWindow3800006.kept ++ TwinWindow3900006.kept

theorem join7_reduce (t : ℕ) (hl : 3500006 ≤ t) (hu : t < 4000006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin7 := by
  simp only [keptJoin7, List.mem_append]
  by_cases h0 : t < 3600006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow3500006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 3700006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow3600006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 3800006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow3700006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 3900006
  · exact Or.inl (Or.inr (TwinWindow3800006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow3900006.reduce t (by omega) (by omega) ht)

end TwinTable
end

section
namespace TwinWindow4000006
open TwinTable

def kept : List ℕ := [4000880, 4001902, 4002078, 4002754, 4002882, 4003545, 4003571, 4005251, 4005797, 4006889, 4007447, 4008275, 4009192, 4009603, 4009640, 4010515, 4011711, 4012445, 4013090, 4013306, 4013805, 4015216, 4015253, 4017013, 4019363, 4019920, 4020027, 4020310, 4023016, 4023617, 4023719, 4024064, 4024072, 4024093, 4025101, 4025271, 4025637, 4025798, 4026388, 4027181, 4027532, 4028258, 4028841, 4031584, 4033403, 4033689, 4034301, 4035309, 4036310, 4036970, 4038268, 4038738, 4039812, 4040073, 4041055, 4041268, 4043707, 4043762, 4043827, 4044183, 4044451, 4044575, 4044708, 4044961, 4045569, 4047222, 4048275, 4048884, 4050046, 4050384, 4051505, 4051777, 4052942, 4053327, 4053772, 4053852, 4054619, 4054806, 4054871, 4054923, 4055132, 4055894, 4056551, 4056899, 4057214, 4060724, 4060756, 4064060, 4064354, 4064819, 4064881, 4065527, 4065680, 4066179, 4066190, 4066961, 4068969, 4069018, 4069432, 4069985, 4072313, 4075068, 4075365, 4076410, 4076691, 4079028, 4079254, 4079658, 4083193, 4083284, 4083797, 4084150, 4084286, 4084304, 4084454, 4085287, 4085429, 4085876, 4086987, 4087325, 4088157, 4088466, 4090474, 4090478, 4091656, 4091838, 4091864, 4093411, 4093716, 4094108, 4094688, 4095065, 4095770, 4096246, 4096326, 4096407, 4096734, 4098383, 4098944, 4099989, 4099994]

theorem cover : (exclusion 4000006 classes ||| survivorBits 4000006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 4000006 ≤ s) (hu : s < 4100006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow4000006

namespace TwinWindow4100006
open TwinTable

def kept : List ℕ := [4100434, 4100488, 4100572, 4100995, 4102556, 4102714, 4104800, 4105013, 4105808, 4106806, 4106905, 4108577, 4109336, 4109586, 4109922, 4109971, 4110186, 4110543, 4110719, 4111019, 4111070, 4114799, 4116193, 4116318, 4116369, 4116570, 4118749, 4120321, 4123353, 4123914, 4124300, 4125201, 4126195, 4126328, 4129073, 4129671, 4129986, 4132609, 4133836, 4133862, 4135222, 4135656, 4137052, 4138160, 4138423, 4138852, 4138922, 4139055, 4139226, 4139307, 4139418, 4139704, 4139718, 4140183, 4140892, 4140976, 4141291, 4141797, 4141959, 4142710, 4143102, 4144228, 4144291, 4147195, 4147535, 4148680, 4149394, 4149702, 4150612, 4152621, 4153102, 4153641, 4153905, 4155452, 4155786, 4156446, 4157879, 4158234, 4158546, 4158656, 4161209, 4161292, 4162499, 4163416, 4163430, 4164743, 4165444, 4165850, 4165975, 4166459, 4168377, 4169048, 4170213, 4170247, 4171692, 4171713, 4172550, 4173557, 4173804, 4173991, 4175215, 4175699, 4175798, 4176018, 4176359, 4177807, 4177969, 4178577, 4178925, 4179861, 4180158, 4180334, 4180337, 4181658, 4181811, 4182563, 4182615, 4183428, 4184224, 4185360, 4185657, 4185998, 4186112, 4187939, 4189588, 4190149, 4192053, 4192305, 4192526, 4193137, 4194370, 4194663, 4195007, 4196405, 4197013, 4197141, 4197149, 4197336, 4197659, 4197867, 4199291, 4199440]

theorem cover : (exclusion 4100006 classes ||| survivorBits 4100006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 4100006 ≤ s) (hu : s < 4200006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow4100006

namespace TwinWindow4200006
open TwinTable

def kept : List ℕ := [4200357, 4200753, 4200952, 4201615, 4202198, 4206023, 4206041, 4207273, 4208284, 4208285, 4208948, 4212908, 4213869, 4214213, 4214569, 4215076, 4216597, 4218445, 4218944, 4220601, 4224264, 4224979, 4225764, 4226472, 4226555, 4226659, 4229547, 4231370, 4231388, 4232433, 4232951, 4233309, 4234017, 4235374, 4235480, 4235884, 4237230, 4240537, 4241897, 4242488, 4243151, 4243302, 4243572, 4246036, 4247771, 4248725, 4248787, 4248918, 4249084, 4249747, 4250015, 4250173, 4251005, 4251375, 4252178, 4252531, 4253961, 4254162, 4254539, 4255170, 4255171, 4256101, 4259127, 4260058, 4260571, 4264010, 4265961, 4266691, 4267006, 4267065, 4267861, 4268953, 4271080, 4271165, 4271927, 4272221, 4273797, 4275554, 4276067, 4276979, 4277772, 4278648, 4278783, 4280603, 4281175, 4283612, 4283708, 4284023, 4284397, 4286550, 4288112, 4288284, 4290492, 4293216, 4293637, 4294470, 4294727, 4296178, 4296464, 4296952, 4298180, 4298775]

theorem cover : (exclusion 4200006 classes ||| survivorBits 4200006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 4200006 ≤ s) (hu : s < 4300006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow4200006

namespace TwinWindow4300006
open TwinTable

def kept : List ℕ := [4300637, 4301308, 4301833, 4301887, 4303530, 4303582, 4304604, 4304942, 4305199, 4306060, 4307207, 4308106, 4309302, 4309412, 4311435, 4311458, 4311993, 4312987, 4313008, 4313192, 4313489, 4314515, 4314963, 4315875, 4318116, 4318223, 4319175, 4319417, 4320935, 4321772, 4322505, 4323217, 4323561, 4323576, 4324749, 4324939, 4325160, 4326502, 4327081, 4327594, 4328027, 4329328, 4329413, 4329614, 4330102, 4333124, 4333366, 4333425, 4333574, 4334598, 4334762, 4334796, 4335147, 4338859, 4339046, 4339239, 4339899, 4341131, 4344421, 4345492, 4345525, 4345645, 4345840, 4346305, 4346353, 4349257, 4350357, 4350812, 4351399, 4352337, 4352912, 4355249, 4355908, 4357647, 4357701, 4357987, 4359766, 4360540, 4360704, 4362075, 4363231, 4363396, 4363494, 4363931, 4364591, 4366260, 4366282, 4366435, 4367927, 4367997, 4368133, 4369017, 4369428, 4369479, 4370088, 4370901, 4371195, 4372097, 4372420, 4373086, 4373754, 4374862, 4377160, 4377293, 4379177, 4379489, 4379676, 4380222, 4381549, 4381611, 4382679, 4383316, 4383368, 4384978, 4386000, 4386085, 4386210, 4388314, 4389689, 4389887, 4390108, 4390290, 4390661, 4391831, 4392084, 4392377, 4392432, 4394574, 4396044, 4396483, 4397239, 4397291, 4397676, 4398467, 4399722, 4399798, 4399993]

theorem cover : (exclusion 4300006 classes ||| survivorBits 4300006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 4300006 ≤ s) (hu : s < 4400006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow4300006

namespace TwinWindow4400006
open TwinTable

def kept : List ℕ := [4400788, 4401467, 4401470, 4401756, 4402552, 4403649, 4403703, 4403864, 4404150, 4404689, 4406054, 4406108, 4408103, 4408154, 4408763, 4409849, 4410278, 4410681, 4411344, 4412471, 4412642, 4413934, 4414681, 4415348, 4416415, 4417597, 4418201, 4418230, 4418586, 4419147, 4419558, 4419756, 4420504, 4420507, 4421805, 4422910, 4423060, 4423162, 4423687, 4425106, 4425710, 4426188, 4427525, 4427602, 4428718, 4429285, 4430132, 4430767, 4431112, 4431614, 4432090, 4432475, 4432846, 4432909, 4435434, 4436590, 4438052, 4438541, 4440077, 4440704, 4440763, 4441554, 4444092, 4444905, 4445698, 4446424, 4446673, 4447237, 4449365, 4450079, 4450509, 4453199, 4453782, 4453816, 4455987, 4458457, 4458542, 4459268, 4459341, 4460636, 4461784, 4462183, 4462362, 4464793, 4465050, 4466667, 4466803, 4470232, 4471493, 4471904, 4472065, 4472702, 4473539, 4474771, 4475882, 4476259, 4478346, 4479277, 4480879, 4480985, 4481271, 4483047, 4485257, 4487751, 4488377, 4488473, 4488850, 4489719, 4490021, 4490904, 4491638, 4491814, 4492301, 4494168, 4495780, 4496217, 4496481, 4496698, 4496965, 4498333, 4498359, 4498483, 4499575, 4499744, 4499898]

theorem cover : (exclusion 4400006 classes ||| survivorBits 4400006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 4400006 ≤ s) (hu : s < 4500006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow4400006

namespace TwinTable
def keptJoin8 : List ℕ := TwinWindow4000006.kept ++ TwinWindow4100006.kept ++ TwinWindow4200006.kept ++ TwinWindow4300006.kept ++ TwinWindow4400006.kept

theorem join8_reduce (t : ℕ) (hl : 4000006 ≤ t) (hu : t < 4500006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin8 := by
  simp only [keptJoin8, List.mem_append]
  by_cases h0 : t < 4100006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow4000006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 4200006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow4100006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 4300006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow4200006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 4400006
  · exact Or.inl (Or.inr (TwinWindow4300006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow4400006.reduce t (by omega) (by omega) ht)

end TwinTable
end

section
namespace TwinWindow4500006
open TwinTable

def kept : List ℕ := [4500701, 4502886, 4503133, 4504742, 4504827, 4504892, 4505083, 4505839, 4507573, 4507752, 4508717, 4510030, 4510803, 4511658, 4513395, 4514554, 4514877, 4515508, 4515665, 4516288, 4516762, 4516886, 4517433, 4518056, 4518789, 4519240, 4519793, 4519907, 4520212, 4521025, 4521169, 4523677, 4523732, 4524380, 4526338, 4526639, 4527372, 4527593, 4527681, 4527817, 4527897, 4528106, 4528139, 4528477, 4529137, 4530732, 4530757, 4531964, 4533940, 4534467, 4535003, 4535058, 4535143, 4535164, 4535645, 4537008, 4537200, 4537757, 4539572, 4539901, 4540133, 4540547, 4540720, 4541768, 4542211, 4542618, 4543066, 4543261, 4543367, 4543796, 4544085, 4545471, 4545772, 4546154, 4546820, 4546857, 4549087, 4549696, 4550044, 4550070, 4550392, 4550983, 4552364, 4552951, 4554113, 4554620, 4555694, 4555709, 4557935, 4559074, 4559797, 4559823, 4560168, 4560171, 4560545, 4561032, 4561183, 4561539, 4562066, 4562254, 4562511, 4563452, 4563738, 4564497, 4566287, 4567511, 4568135, 4568319, 4569430, 4569682, 4570368, 4570431, 4570486, 4571175, 4571234, 4571387, 4571739, 4572773, 4573275, 4573525, 4575706, 4575854, 4579424, 4580004, 4582076, 4582146, 4583509, 4583967, 4584554, 4584764, 4584928, 4586535, 4587469, 4590612, 4590682, 4590869, 4591122, 4591496, 4593428, 4596321, 4596644, 4597908, 4599962]

theorem cover : (exclusion 4500006 classes ||| survivorBits 4500006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 4500006 ≤ s) (hu : s < 4600006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow4500006

namespace TwinWindow4600006
open TwinTable

def kept : List ℕ := [4601033, 4603144, 4603365, 4604215, 4604563, 4605421, 4605510, 4606709, 4606870, 4607255, 4608615, 4608700, 4608762, 4609272, 4609777, 4610130, 4610317, 4611919, 4612590, 4613661, 4614537, 4616029, 4616370, 4617478, 4618460, 4618988, 4619017, 4622285, 4622467, 4623351, 4623726, 4623864, 4624232, 4626284, 4627436, 4628052, 4628346, 4628902, 4629485, 4629523, 4630259, 4631414, 4631942, 4633874, 4634784, 4636089, 4637589, 4638286, 4638410, 4639731, 4640116, 4640335, 4641593, 4642311, 4643119, 4643247, 4643394, 4644258, 4644482, 4645571, 4646276, 4646514, 4647321, 4647445, 4647500, 4649010, 4649978, 4650319, 4650433, 4650896, 4651727, 4652237, 4652541, 4652846, 4653990, 4654169, 4656311, 4656722, 4656759, 4657980, 4658643, 4658878, 4659091, 4659923, 4660773, 4661485, 4662507, 4662864, 4662947, 4663183, 4663740, 4664322, 4664429, 4664564, 4666387, 4667348, 4667429, 4667616, 4668121, 4668591, 4669662, 4669728, 4669915, 4670157, 4670416, 4671033, 4671487, 4672125, 4673541, 4675513, 4676009, 4676103, 4680408, 4680676, 4680837, 4681185, 4681633, 4681883, 4682780, 4683375, 4684633, 4686201, 4686554, 4687085, 4687155, 4688296, 4691739, 4691955, 4692303, 4692457, 4692784, 4694246, 4694261, 4694349, 4695199, 4695519, 4695610, 4696388, 4697641, 4698041, 4698361, 4699669, 4699919]

theorem cover : (exclusion 4600006 classes ||| survivorBits 4600006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 4600006 ≤ s) (hu : s < 4700006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow4600006

namespace TwinWindow4700006
open TwinTable

def kept : List ℕ := [4700766, 4701279, 4701778, 4703982, 4706093, 4706452, 4706606, 4707043, 4708998, 4709785, 4710834, 4711242, 4711275, 4712092, 4713639, 4713698, 4713805, 4714559, 4717060, 4717247, 4717617, 4718387, 4720235, 4720999, 4722198, 4722513, 4723631, 4725640, 4725794, 4727720, 4728573, 4728896, 4729725, 4729879, 4730338, 4730414, 4730451, 4731933, 4735871, 4737835, 4738136, 4739501, 4739504, 4741371, 4743456, 4743918, 4745752, 4745998, 4746287, 4747780, 4749950, 4750163, 4751183, 4752212, 4753185, 4753390, 4753775, 4753793, 4755047, 4755480, 4755597, 4756617, 4756957, 4758289, 4761006, 4761430, 4761479, 4761853, 4761918, 4761970, 4762238, 4763411, 4763712, 4763972, 4766403, 4768962, 4769684, 4769809, 4769828, 4769879, 4770066, 4770894, 4771133, 4771543, 4772170, 4772331, 4772464, 4773325, 4774294, 4774312, 4774448, 4775493, 4775719, 4776119, 4777201, 4777542, 4778524, 4778785, 4782089, 4783831, 4783985, 4784307, 4785701, 4785877, 4786254, 4787435, 4787746, 4788605, 4789085, 4791707, 4792725, 4793033, 4793173, 4793220, 4793467, 4793836, 4795065, 4795578, 4795630, 4796176, 4797037, 4798196, 4798482, 4798519, 4799132, 4799267]

theorem cover : (exclusion 4700006 classes ||| survivorBits 4700006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 4700006 ≤ s) (hu : s < 4800006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow4700006

namespace TwinWindow4800006
open TwinTable

def kept : List ℕ := [4800547, 4800565, 4800700, 4802523, 4802600, 4802670, 4802842, 4806072, 4806123, 4807649, 4808053, 4809368, 4810850, 4811389, 4811422, 4813042, 4813102, 4814462, 4814638, 4816017, 4817732, 4818341, 4819001, 4820450, 4821138, 4821674, 4822664, 4824152, 4824857, 4825091, 4825147, 4825161, 4825821, 4826705, 4827266, 4827501, 4827743, 4827779, 4827867, 4828967, 4830595, 4832524, 4834273, 4835820, 4836044, 4836557, 4836928, 4837492, 4838699, 4839222, 4839370, 4839707, 4840399, 4840917, 4841606, 4843974, 4844045, 4844539, 4844998, 4845269, 4846366, 4846431, 4846740, 4847986, 4848092, 4848275, 4848522, 4849273, 4850123, 4850417, 4852291, 4854080, 4854127, 4855100, 4855177, 4855965, 4856745, 4857149, 4857526, 4857960, 4858084, 4859158, 4859320, 4859533, 4859584, 4860643, 4861267, 4863159, 4864431, 4865292, 4865318, 4865689, 4866477, 4868069, 4868794, 4869389, 4869631, 4870770, 4871225, 4872002, 4872670, 4873778, 4874144, 4874548, 4874951, 4875908, 4877876, 4877946, 4878016, 4878416, 4879597, 4879677, 4880286, 4880587, 4882075, 4882530, 4882672, 4883777, 4885577, 4886346, 4886401, 4888067, 4889500, 4890350, 4890681, 4890982, 4891187, 4891747, 4891968, 4892657, 4892682, 4894300, 4894706, 4894997, 4895212, 4895646, 4896357, 4897391, 4898278, 4899074]

theorem cover : (exclusion 4800006 classes ||| survivorBits 4800006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 4800006 ≤ s) (hu : s < 4900006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow4800006

namespace TwinWindow4900006
open TwinTable

def kept : List ℕ := [4900012, 4901083, 4901153, 4901460, 4904174, 4904812, 4905722, 4906517, 4906631, 4906696, 4906704, 4907749, 4909887, 4910371, 4911060, 4911090, 4911779, 4913444, 4915123, 4915482, 4916655, 4916912, 4917440, 4919497, 4920219, 4920732, 4920869, 4922211, 4922585, 4923823, 4924257, 4924356, 4925268, 4925767, 4926504, 4927414, 4927652, 4929181, 4929335, 4930079, 4930380, 4930754, 4931176, 4931227, 4932216, 4932671, 4932837, 4933079, 4933173, 4933500, 4934743, 4935689, 4938245, 4939114, 4939569, 4939690, 4940283, 4941303, 4942017, 4943206, 4944210, 4945923, 4946186, 4947283, 4947660, 4947785, 4948034, 4948765, 4949989, 4950125, 4951026, 4951664, 4953021, 4955078, 4955772, 4956047, 4959684, 4962540, 4963467, 4964190, 4964391, 4965235, 4965924, 4966346, 4966918, 4968766, 4968967, 4970709, 4970786, 4970870, 4972004, 4973356, 4973603, 4974214, 4976059, 4977702, 4977921, 4978025, 4978405, 4978501, 4978974, 4980994, 4981270, 4981680, 4984723, 4987304, 4988618, 4988937, 4989761, 4989868, 4990282, 4990692, 4991067, 4991313, 4993461, 4995027, 4995928, 4996093, 4996266, 4996680, 4997538, 4997575, 4999192, 4999332]

theorem cover : (exclusion 4900006 classes ||| survivorBits 4900006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 4900006 ≤ s) (hu : s < 5000006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow4900006

namespace TwinTable
def keptJoin9 : List ℕ := TwinWindow4500006.kept ++ TwinWindow4600006.kept ++ TwinWindow4700006.kept ++ TwinWindow4800006.kept ++ TwinWindow4900006.kept

theorem join9_reduce (t : ℕ) (hl : 4500006 ≤ t) (hu : t < 5000006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin9 := by
  simp only [keptJoin9, List.mem_append]
  by_cases h0 : t < 4600006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow4500006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 4700006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow4600006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 4800006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow4700006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 4900006
  · exact Or.inl (Or.inr (TwinWindow4800006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow4900006.reduce t (by omega) (by omega) ht)

end TwinTable
end

section
namespace TwinWindow5000006
open TwinTable

def kept : List ℕ := [5000263, 5000471, 5001516, 5002371, 5002847, 5003009, 5003871, 5006412, 5006664, 5006701, 5007670, 5008593, 5010002, 5010276, 5011212, 5011237, 5013283, 5013668, 5014097, 5014475, 5016190, 5016715, 5020202, 5023429, 5023982, 5025353, 5026838, 5026894, 5027004, 5028866, 5029724, 5030153, 5030776, 5031250, 5031411, 5031700, 5032295, 5033277, 5033787, 5033941, 5035012, 5035825, 5036083, 5036881, 5037230, 5037641, 5038355, 5038602, 5038803, 5038883, 5038964, 5039669, 5040570, 5040735, 5041454, 5043035, 5045399, 5045719, 5047133, 5047830, 5049663, 5049796, 5049839, 5050295, 5050477, 5050745, 5050958, 5051394, 5051680, 5054863, 5056007, 5057276, 5057455, 5057973, 5058064, 5058820, 5058926, 5059285, 5060286, 5060443, 5060965, 5061812, 5062501, 5063014, 5063201, 5063861, 5064217, 5065526, 5065728, 5066388, 5067626, 5067634, 5070791, 5071591, 5072067, 5072650, 5072701, 5073310, 5073820, 5073871, 5074209, 5074498, 5076404, 5077460, 5078455, 5078869, 5080215, 5080416, 5081765, 5082348, 5084544, 5085182, 5086224, 5087210, 5087537, 5088366, 5088559, 5089256, 5091468, 5091783, 5093389, 5094016, 5094115, 5094294, 5094427, 5095659, 5096413, 5096549, 5098485, 5098691, 5098980, 5099266]

theorem cover : (exclusion 5000006 classes ||| survivorBits 5000006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 5000006 ≤ s) (hu : s < 5100006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow5000006

namespace TwinWindow5100006
open TwinTable

def kept : List ℕ := [5100461, 5100615, 5100935, 5103777, 5103959, 5103997, 5104426, 5105089, 5106556, 5107091, 5107245, 5108030, 5108859, 5109874, 5110053, 5112489, 5112786, 5112807, 5113581, 5115476, 5115745, 5116790, 5117159, 5118337, 5119723, 5120742, 5120848, 5122850, 5123071, 5123477, 5125656, 5128911, 5131376, 5132306, 5132421, 5134283, 5134495, 5134496, 5135541, 5138159, 5139204, 5139901, 5140135, 5140938, 5142200, 5142217, 5143050, 5143211, 5143806, 5143959, 5144472, 5144568, 5145067, 5145231, 5145320, 5145507, 5145753, 5146750, 5148294, 5149779, 5150119, 5150717, 5150779, 5150875, 5151388, 5151703, 5152227, 5152360, 5153060, 5153918, 5154695, 5155264, 5155329, 5155766, 5155902, 5155927, 5155979, 5156081, 5156676, 5157024, 5157870, 5158171, 5158304, 5158772, 5159466, 5161016, 5162979, 5163540, 5163595, 5163884, 5164079, 5165685, 5166436, 5166549, 5166725, 5167082, 5169442, 5169868, 5170074, 5170994, 5171632, 5172471, 5175427, 5176740, 5177806, 5178792, 5181036, 5181568, 5181631, 5182427, 5182499, 5182980, 5183787, 5185117, 5185133, 5187850, 5188040, 5188601, 5188978, 5191919, 5192176, 5192554, 5192822, 5194163, 5195062, 5195461, 5195710, 5197871, 5198042, 5198079, 5198739]

theorem cover : (exclusion 5100006 classes ||| survivorBits 5100006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 5100006 ≤ s) (hu : s < 5200006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow5100006

namespace TwinWindow5200006
open TwinTable

def kept : List ℕ := [5200583, 5200830, 5200965, 5202699, 5204097, 5204448, 5204771, 5207015, 5209344, 5209596, 5209817, 5210319, 5211565, 5212438, 5214220, 5214909, 5215394, 5216614, 5216809, 5218374, 5219354, 5220519, 5220530, 5220647, 5221689, 5221972, 5223078, 5223083, 5223244, 5224131, 5225092, 5225953, 5225976, 5227324, 5228293, 5228792, 5229066, 5230526, 5230698, 5231816, 5231985, 5232586, 5232619, 5233184, 5233980, 5234115, 5234226, 5236359, 5238207, 5238431, 5238992, 5239315, 5240154, 5241701, 5242534, 5242559, 5242905, 5244041, 5244995, 5246421, 5246486, 5247084, 5247762, 5250396, 5251209, 5251612, 5252496, 5253113, 5253479, 5254051, 5254312, 5254329, 5255063, 5255565, 5255786, 5255924, 5257865, 5259012, 5259207, 5259998, 5260120, 5260372, 5260460, 5260874, 5261095, 5261396, 5263214, 5263962, 5264373, 5264439, 5265036, 5265158, 5266118, 5268065, 5271677, 5272080, 5272633, 5272652, 5273385, 5274558, 5274896, 5274958, 5275267, 5275944, 5276715, 5277176, 5279820, 5280410, 5280917, 5282119, 5282786, 5283190, 5283887, 5283946, 5284282, 5285005, 5285368, 5285672, 5286762, 5291426, 5292675, 5295041, 5295217, 5295316, 5295789, 5295987, 5296093, 5296926, 5297882, 5297911, 5298036, 5298829]

theorem cover : (exclusion 5200006 classes ||| survivorBits 5200006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 5200006 ≤ s) (hu : s < 5300006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow5200006

namespace TwinWindow5300006
open TwinTable

def kept : List ℕ := [5300589, 5301634, 5301923, 5302195, 5303114, 5304236, 5304691, 5304912, 5305128, 5305139, 5306689, 5307258, 5307547, 5307585, 5308061, 5308196, 5308930, 5309213, 5313828, 5313880, 5314577, 5314775, 5316425, 5317232, 5317364, 5317419, 5319200, 5320513, 5320747, 5320994, 5321496, 5321984, 5322397, 5324389, 5324777, 5327611, 5328477, 5329217, 5329426, 5329438, 5329698, 5331407, 5332668, 5333200, 5333526, 5334989, 5336060, 5336433, 5337031, 5337152, 5337615, 5337901, 5337930, 5339649, 5340811, 5341780, 5341861, 5342043, 5343250, 5344160, 5345644, 5346554, 5347163, 5348878, 5349523, 5349659, 5351195, 5352435, 5352552, 5352911, 5354165, 5354594, 5355053, 5356244, 5356260, 5356494, 5359588, 5360729, 5364047, 5364180, 5364268, 5364520, 5364590, 5364656, 5366897, 5367050, 5367663, 5369229, 5369702, 5369977, 5370680, 5370974, 5371153, 5371161, 5371930, 5372117, 5372133, 5372136, 5373035, 5373958, 5373987, 5374380, 5374717, 5375487, 5375619, 5375862, 5380141, 5381339, 5382135, 5382223, 5382627, 5382934, 5382993, 5383796, 5383880, 5384251, 5384727, 5385138, 5386201, 5386227, 5387385, 5388204, 5388490, 5389241, 5390205, 5390609, 5390686, 5393061, 5394998, 5396724, 5397520, 5397642, 5397829, 5397982, 5398382, 5398577, 5399441, 5399534, 5399831]

theorem cover : (exclusion 5300006 classes ||| survivorBits 5300006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 5300006 ≤ s) (hu : s < 5400006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow5300006

namespace TwinWindow5400006
open TwinTable

def kept : List ℕ := [5400237, 5400413, 5401242, 5401781, 5402283, 5402467, 5403486, 5403830, 5404501, 5405935, 5406728, 5408076, 5409602, 5410046, 5411094, 5411208, 5411409, 5413257, 5414061, 5414126, 5416525, 5417724, 5418119, 5418189, 5418795, 5419377, 5420852, 5420907, 5422365, 5422688, 5423121, 5424430, 5425233, 5426083, 5426216, 5426754, 5426853, 5427100, 5427469, 5428306, 5429182, 5430378, 5432339, 5432900, 5433883, 5436090, 5436603, 5436753, 5437736, 5438807, 5439522, 5440321, 5441473, 5441524, 5441649, 5441660, 5443258, 5443298, 5443695, 5443823, 5445136, 5447398, 5447783, 5448656, 5449169, 5451630, 5451971, 5453144, 5453521, 5453653, 5455226, 5458570, 5460283, 5462270, 5462355, 5463021, 5463645, 5465163, 5465735, 5465889, 5466186, 5467217, 5467257, 5467623, 5468881, 5468900, 5469277, 5470007, 5471903, 5473900, 5476159, 5476655, 5478536, 5480186, 5480548, 5481630, 5482942, 5488486, 5488821, 5489162, 5489209, 5489323, 5489689, 5489949, 5490683, 5491442, 5492414, 5493961, 5495014, 5496117, 5496774, 5497063, 5497338, 5497789, 5498061, 5498537, 5499333, 5499387]

theorem cover : (exclusion 5400006 classes ||| survivorBits 5400006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 5400006 ≤ s) (hu : s < 5500006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow5400006

namespace TwinTable
def keptJoin10 : List ℕ := TwinWindow5000006.kept ++ TwinWindow5100006.kept ++ TwinWindow5200006.kept ++ TwinWindow5300006.kept ++ TwinWindow5400006.kept

theorem join10_reduce (t : ℕ) (hl : 5000006 ≤ t) (hu : t < 5500006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin10 := by
  simp only [keptJoin10, List.mem_append]
  by_cases h0 : t < 5100006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow5000006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 5200006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow5100006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 5300006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow5200006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 5400006
  · exact Or.inl (Or.inr (TwinWindow5300006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow5400006.reduce t (by omega) (by omega) ht)

end TwinTable
end

section
namespace TwinWindow5500006
open TwinTable

def kept : List ℕ := [5501015, 5502336, 5502625, 5502915, 5505518, 5505742, 5506553, 5508360, 5509119, 5509717, 5509842, 5510377, 5510502, 5512686, 5513783, 5513973, 5514462, 5514644, 5514964, 5517424, 5517684, 5519418, 5519441, 5520141, 5521058, 5522554, 5522597, 5523235, 5523294, 5526243, 5526264, 5528278, 5529290, 5531768, 5531874, 5532347, 5532681, 5532831, 5533234, 5534331, 5535644, 5536237, 5537140, 5537144, 5537327, 5537495, 5537595, 5540246, 5540337, 5541144, 5541573, 5542236, 5543003, 5543787, 5545020, 5545522, 5545899, 5546049, 5547927, 5548891, 5549684, 5550332, 5550823, 5551726, 5552206, 5552628, 5552815, 5554344, 5556031, 5557269, 5557944, 5558751, 5559734, 5561267, 5561314, 5561582, 5561637, 5562440, 5562825, 5563023, 5563397, 5563621, 5565233, 5565887, 5566327, 5568552, 5569249, 5571662, 5573300, 5573410, 5573656, 5576113, 5577366, 5577770, 5578009, 5578669, 5579317, 5580414, 5581319, 5584007, 5584103, 5584290, 5584659, 5587860, 5587949, 5588833, 5591149, 5591198, 5592382, 5592748, 5594043, 5594626, 5595616, 5595964, 5596125, 5597720, 5598409, 5598799, 5598952]

theorem cover : (exclusion 5500006 classes ||| survivorBits 5500006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 5500006 ≤ s) (hu : s < 5600006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow5500006

namespace TwinWindow5600006
open TwinTable

def kept : List ℕ := [5600775, 5600922, 5601435, 5601549, 5602560, 5603572, 5603678, 5605850, 5606135, 5606356, 5606674, 5607654, 5609354, 5610168, 5611434, 5612765, 5613330, 5613436, 5614063, 5614788, 5615038, 5615426, 5615680, 5615797, 5617367, 5617792, 5618995, 5619416, 5619798, 5621613, 5621821, 5622529, 5623394, 5623940, 5624435, 5624439, 5624957, 5625370, 5625895, 5627289, 5628014, 5628329, 5629276, 5629323, 5630097, 5630555, 5631057, 5631579, 5631992, 5632102, 5632268, 5632833, 5633001, 5633324, 5634431, 5635175, 5635362, 5635443, 5635446, 5637075, 5639597, 5640313, 5640903, 5641963, 5642028, 5642663, 5643586, 5643708, 5644499, 5645533, 5645703, 5647491, 5647848, 5652166, 5653211, 5653721, 5653996, 5654693, 5654946, 5655268, 5656042, 5656948, 5657410, 5659251, 5659651, 5660904, 5660952, 5660977, 5661164, 5662363, 5662668, 5663357, 5663471, 5663479, 5663705, 5663754, 5664519, 5665103, 5665168, 5666845, 5667270, 5669298, 5669701, 5669906, 5670101, 5670420, 5670441, 5670628, 5672048, 5672132, 5672968, 5674277, 5674926, 5675971, 5678104, 5680587, 5681258, 5682233, 5683293, 5684390, 5684466, 5684616, 5685563, 5688478, 5688529, 5690293, 5690407, 5690934, 5691220, 5692606, 5693277, 5693438, 5693608, 5695011, 5695763, 5695833, 5696017, 5697513, 5698168, 5698360]

theorem cover : (exclusion 5600006 classes ||| survivorBits 5600006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 5600006 ≤ s) (hu : s < 5700006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow5600006

namespace TwinWindow5700006
open TwinTable

def kept : List ℕ := [5703537, 5703940, 5704384, 5705081, 5705308, 5705781, 5708498, 5708960, 5709954, 5709975, 5711501, 5713502, 5713734, 5715164, 5715640, 5715754, 5716077, 5716737, 5716774, 5717540, 5719508, 5720634, 5720855, 5721786, 5721807, 5722325, 5723149, 5723897, 5726567, 5726773, 5726809, 5728203, 5729490, 5729903, 5729904, 5730090, 5731000, 5731315, 5731646, 5733086, 5734612, 5735832, 5736976, 5737721, 5738367, 5738450, 5740529, 5741013, 5741237, 5743584, 5743657, 5745836, 5746034, 5747745, 5747856, 5747859, 5750001, 5750763, 5750847, 5750958, 5752560, 5753477, 5754276, 5756215, 5756333, 5757749, 5759003, 5759806, 5760311, 5760498, 5761572, 5762284, 5762390, 5762578, 5762640, 5762827, 5763376, 5763695, 5763916, 5764003, 5764426, 5765170, 5766215, 5766589, 5767890, 5769936, 5771693, 5772078, 5772302, 5775557, 5776925, 5777005, 5779067, 5779844, 5781578, 5782021, 5782077, 5782675, 5783312, 5784061, 5784196, 5784270, 5785182, 5786851, 5788039, 5788846, 5789098, 5789704, 5790865, 5791838, 5792633, 5792974, 5793447, 5793513, 5793708, 5796014, 5796560, 5797899, 5799068, 5799680]

theorem cover : (exclusion 5700006 classes ||| survivorBits 5700006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 5700006 ≤ s) (hu : s < 5800006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow5700006

namespace TwinWindow5800006
open TwinTable

def kept : List ℕ := [5800655, 5802030, 5802170, 5802386, 5802423, 5803322, 5803343, 5803585, 5803772, 5804531, 5805111, 5806364, 5807597, 5808954, 5809195, 5809625, 5810670, 5812030, 5812558, 5812914, 5813603, 5813728, 5814391, 5814648, 5816463, 5818134, 5820173, 5820360, 5820378, 5820987, 5821137, 5822638, 5822710, 5822854, 5823722, 5823730, 5824130, 5824585, 5825388, 5825864, 5826025, 5826818, 5826909, 5827929, 5828750, 5828776, 5828860, 5828875, 5830136, 5830422, 5830524, 5830641, 5830674, 5831844, 5832666, 5833139, 5833264, 5835349, 5835856, 5837505, 5837718, 5840112, 5840299, 5840560, 5842951, 5843170, 5843786, 5843952, 5844891, 5845686, 5845920, 5846306, 5846430, 5848461, 5849085, 5849511, 5850369, 5850871, 5851729, 5851989, 5852114, 5852488, 5852975, 5853746, 5854131, 5854446, 5855304, 5855517, 5856638, 5857420, 5857826, 5858149, 5858234, 5858237, 5860444, 5860727, 5862178, 5863289, 5865083, 5865780, 5866128, 5866765, 5866817, 5868177, 5868723, 5869355, 5869757, 5870400, 5871679, 5872214, 5872563, 5872618, 5872797, 5872919, 5873619, 5874939, 5875313, 5875543, 5876013, 5876141, 5877344, 5877770, 5878532, 5878759, 5879107, 5880677, 5880878, 5881692, 5881913, 5882034, 5883005, 5884343, 5884718, 5887219, 5887879, 5887973, 5888171, 5890570, 5890596, 5892044, 5894101, 5894280, 5894710, 5895640, 5896569, 5898765, 5899660]

theorem cover : (exclusion 5800006 classes ||| survivorBits 5800006 kept) % 2^100000 = 2^100000 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 5800006 ≤ s) (hu : s < 5900006) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow5800006

namespace TwinWindow5900006
open TwinTable

def kept : List ℕ := [5901093, 5903032, 5903711, 5903791, 5903916, 5904693, 5906087, 5906157, 5907146, 5907744, 5908812, 5909160, 5909215, 5910039, 5911342, 5911407, 5912130, 5912280, 5915016, 5915892, 5915913, 5917938, 5917975, 5918055, 5920406, 5920644, 5920967, 5921204, 5921604, 5922007, 5922667, 5922683, 5923647, 5923775, 5924846, 5925741, 5925840, 5926126, 5926393, 5926814, 5928135, 5929271, 5929311, 5929432, 5931604, 5931846, 5932267, 5932696, 5933546, 5933814, 5934680, 5935717, 5935802, 5936296, 5938559, 5938735, 5939398, 5941262, 5943098, 5943319, 5944495, 5945067, 5945404, 5946637, 5946853, 5949354, 5951085, 5951935, 5952097, 5952195, 5952697, 5952958, 5954652, 5954809, 5954996, 5957138, 5958451, 5959268, 5960313]

theorem cover : (exclusion 5900006 classes ||| survivorBits 5900006 kept) % 2^60308 = 2^60308 - 1 := by decide +kernel

theorem reduce (s : ℕ) (hl : 5900006 ≤ s) (hu : s < 5960314) (ht : mkTwins (90*s-1)) :
    s ∈ kept := check_window classes kept classes_ok cover (by decide +kernel) s (by omega) hl (by omega) ht

end TwinWindow5900006

namespace TwinTable
def keptJoin11 : List ℕ := TwinWindow5500006.kept ++ TwinWindow5600006.kept ++ TwinWindow5700006.kept ++ TwinWindow5800006.kept ++ TwinWindow5900006.kept

theorem join11_reduce (t : ℕ) (hl : 5500006 ≤ t) (hu : t < 5960314)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin11 := by
  simp only [keptJoin11, List.mem_append]
  by_cases h0 : t < 5600006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow5500006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 5700006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow5600006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 5800006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow5700006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 5900006
  · exact Or.inl (Or.inr (TwinWindow5800006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow5900006.reduce t (by omega) (by omega) ht)

end TwinTable
end

section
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
end

section
namespace Survivor9C0D

def evidence0 : List (ℕ × ℕ) := [
  (1, 57), (2, 92), (3, 778), (4, 153), (5, 89), (117, 6635),
  (1360, 25098), (1698, 2), (1753, 31261), (1859, 5276), (1906, 7435), (3414, 5290),
  (4690, 8413), (5327, 89418), (7290, 6472), (7355, 6), (7480, 4074), (8621, 4809),
  (9607, 5148), (9826, 7096), (10083, 4459), (10619, 78300), (11022, 44651), (11286, 4905),
  (13314, 21706), (13445, 21834), (13764, 39116), (15382, 5144), (15668, 9224), (16195, 7256),
  (17108, 6300), (17428, 14301), (17644, 12572), (18447, 7773), (18813, 35277), (18938, 5128),
  (19071, 3), (19463, 8248), (20134, 56011), (21182, 7818), (22542, 2), (23548, 4617),
  (23866, 6632), (23972, 6376), (24398, 10377), (24588, 11624), (26089, 8264), (27030, 8072),
  (27529, 5), (27610, 24540), (27823, 6058), (28702, 11852), (29172, 4904), (29923, 5464),
  (30313, 4700), (31244, 9449), (31941, 5288), (32685, 128554), (35479, 12856), (35604, 5128),
  (38405, 4328), (39746, 5048), (41584, 8264), (42299, 31260), (42812, 4171), (44249, 11848),
  (45489, 8396), (47611, 5385), (47861, 6858), (47968, 9496), (48227, 22028), (50879, 5944),
  (51686, 8107), (52309, 17097), (52720, 4024), (53599, 12813), (53952, 6156), (55312, 3),
  (55333, 9500), (55689, 7048), (56199, 8104), (56675, 40906), (58341, 4956), (58784, 6301),
  (59111, 5225), (59316, 5864), (59381, 5291), (59579, 4956), (61831, 5048), (62660, 14025),
  (63357, 68778), (64101, 4553), (64467, 4376), (64768, 5), (64815, 8265), (66638, 75468),
  (66693, 7500), (66932, 6092), (67980, 12953), (68255, 6), (69443, 7816), (70327, 18664),
  (70697, 4458), (71074, 2), (71573, 6378), (73323, 7928), (73582, 4329), (74126, 7016),
  (75262, 4748), (76230, 5816), (76659, 4377), (77322, 4808), (77404, 59148), (78676, 6489),
  (80036, 28266), (80985, 33834), (81084, 17098), (81198, 40092), (82691, 12249), (83897, 48971),
  (84539, 4), (84726, 29610), (85459, 12632), (85470, 9368), (85683, 18859), (86944, 16504),
  (87820, 11432), (88168, 12569), (88704, 16796), (89763, 21995), (89962, 21512), (90038, 175499),
  (90438, 4072), (91270, 4376), (91458, 6187), (92584, 33227), (92888, 6), (94531, 2),
  (94710, 4377), (95755, 13977), (96631, 9613), (96826, 12813), (98347, 20169), (98798, 6184),
  (99858, 9994), (100030, 21544), (100217, 10571), (100280, 4904), (100298, 12185), (101182, 7064),
  (103173, 3), (103932, 23993), (105219, 6570), (105794, 6058), (105823, 7018), (106015, 5049),
  (107599, 29418), (108012, 15116), (108188, 24715), (108896, 24012), (110653, 9304), (111452, 4329),
  (111790, 17625), (113150, 4376), (113682, 28234), (113880, 11916), (113883, 7530), (114546, 5133),
  (116028, 12089), (116036, 7065), (116142, 10616), (117026, 52620), (118118, 12778), (118815, 6376),
  (119394, 4793), (119431, 24632), (119584, 17037), (119941, 2), (120068, 7864), (120409, 6376),
  (120864, 46858), (121586, 14072), (122488, 14409), (122504, 9832), (123112, 7769), (123307, 19065),
  (124667, 5865), (125375, 4953), (128245, 14029), (128594, 12776), (128755, 46891), (130665, 14776)]

def input0 : List ℕ := evidence0.map Prod.fst

theorem checked0 : Covers input0 := ofRows (rows := evidence0) (by decide +kernel)



def evidence1 : List (ℕ × ℕ) := [
  (131336, 7628), (131835, 2), (133416, 15897), (134552, 19019), (135198, 5528), (136066, 21276),
  (136869, 12569), (136887, 6088), (137074, 11944), (137090, 16140), (137870, 20728), (137907, 15208),
  (140907, 52234), (141034, 14297), (141607, 4505), (143367, 19577), (143873, 18345), (143990, 28089),
  (146274, 20745), (146710, 6376), (147903, 3), (148650, 6621), (149266, 4937), (150605, 17944),
  (151232, 20168), (152017, 15949), (152071, 16669), (152266, 5128), (154074, 22553), (155038, 11912),
  (155360, 38314), (155493, 4939), (155841, 17129), (156593, 3), (158004, 4376), (158106, 15448),
  (158202, 151580), (159052, 19065), (159203, 8074), (159947, 7018), (160295, 33259), (160669, 7434),
  (161208, 8392), (162412, 24297), (162591, 11513), (162781, 7628), (164915, 10073), (165345, 173610),
  (166177, 10265), (166467, 5133), (167274, 11613), (167739, 28264), (167963, 18781), (168238, 5753),
  (168623, 3), (168677, 5917), (169697, 8413), (170321, 6569), (170342, 4568), (171171, 15304),
  (172499, 4941), (172513, 5), (172905, 4074), (174094, 28664), (174471, 7064), (177140, 30905),
  (178251, 26968), (178313, 32586), (178358, 14025), (179506, 10893), (180877, 4171), (181001, 12089),
  (181192, 9548), (181540, 20169), (181673, 6489), (181716, 12856), (182702, 4), (184572, 43548),
  (184767, 4508), (187150, 15785), (187561, 7624), (187712, 4956), (188188, 5816), (189717, 7068),
  (190369, 5816), (190564, 9305), (191180, 7818), (192437, 132490), (192519, 4618), (192834, 21705),
  (194092, 8504), (194378, 5226), (194491, 6157), (194631, 6488), (195554, 11577), (196438, 5129),
  (196724, 8169), (196786, 17049), (198733, 21064), (200398, 186955), (200445, 8168), (200504, 28313),
  (201113, 5277), (201864, 15305), (202184, 7051), (202337, 7530), (202374, 7353), (202561, 12812),
  (204768, 20345), (205051, 10616), (205345, 4330), (206650, 105997), (208091, 5226), (208145, 18713),
  (208278, 21512), (209165, 8984), (210228, 19788), (210522, 6008), (210712, 12968), (211307, 11416),
  (211820, 33944), (212132, 7432), (212483, 7353), (212919, 6153), (216484, 4616), (217173, 23273),
  (220246, 5176), (220521, 2), (222142, 14264), (223454, 13099), (223689, 21546), (223975, 3),
  (224759, 2), (226200, 6057), (226369, 5675), (226523, 5), (226548, 24489), (227290, 4184),
  (228176, 28088), (228478, 7016), (229247, 20024), (231338, 24491), (232775, 8697), (233977, 31913),
  (234348, 11273), (236096, 28939), (236379, 8489), (236519, 17225), (238238, 5464), (238425, 6488),
  (239473, 6472), (241113, 4169), (241967, 4456), (242205, 30155), (242440, 2), (242499, 31353),
  (242590, 4552), (242630, 5277), (243423, 7069), (243544, 6584), (244307, 15114), (246517, 12632),
  (248355, 4744), (248908, 17292), (249546, 5149), (249660, 7434), (250770, 5177), (250903, 4812),
  (251207, 32409), (251365, 10316), (252465, 93069), (253487, 5129), (255479, 17948), (257756, 5277),
  (258482, 12252), (258921, 28216), (258944, 6), (260216, 30136), (261055, 30809), (262720, 17624),
  (263942, 8778), (264106, 11416), (264862, 16712), (266016, 13099), (266082, 4748), (266515, 4184),
  (266537, 9037), (266885, 2), (268088, 4074), (268411, 22665), (269167, 15307), (269805, 16313)]

def input1 : List ℕ := evidence1.map Prod.fst

theorem checked1 : Covers input1 := ofRows (rows := evidence1) (by decide +kernel)



def evidence2 : List (ℕ × ℕ) := [
  (270603, 4381), (270655, 113771), (270897, 17656), (273005, 7529), (273445, 4458), (274666, 5752),
  (277170, 87498), (277820, 2), (278462, 4189), (278670, 5276), (280452, 12184), (280789, 12536),
  (280893, 8153), (281806, 9225), (282319, 20248), (284328, 28264), (285311, 16221), (285563, 29369),
  (286333, 5816), (286741, 7433), (287107, 19192), (287929, 5945), (287966, 18858), (288127, 32168),
  (288629, 16424), (289593, 38392), (290451, 14777), (290664, 28216), (291020, 34987), (291148, 3),
  (291463, 53901), (292266, 3), (293384, 5130), (294437, 135900), (295024, 39112), (297752, 11624),
  (298350, 17628), (298756, 37784), (299024, 73293), (299673, 7865), (300186, 4171), (300583, 7065),
  (301158, 34089), (303090, 4), (304861, 32457), (305357, 8872), (306610, 16715), (306852, 4856),
  (307281, 34793), (307442, 21464), (307689, 3), (308539, 5416), (309075, 4906), (309584, 4168),
  (311659, 14987), (311803, 32456), (312154, 7928), (312239, 36729), (312704, 15832), (313316, 17432),
  (314013, 8266), (315047, 27592), (315109, 7576), (315747, 7736), (316220, 15897), (316914, 26461),
  (317611, 14986), (319041, 6153), (319730, 25097), (320856, 21544), (322164, 4509), (322879, 6873),
  (324222, 35656), (324431, 14410), (326825, 24872), (328408, 24665), (329828, 2), (330125, 41576),
  (330928, 9501), (331086, 4328), (331191, 4572), (333058, 68172), (334506, 35528), (334631, 17912),
  (335013, 8396), (335291, 29096), (335790, 8074), (336053, 29913), (336534, 8504), (336838, 39544),
  (337725, 25357), (338195, 25304), (339391, 14297), (339419, 18728), (339456, 9225), (339867, 8396),
  (340062, 7435), (340589, 31736), (341014, 8153), (342111, 6153), (342207, 4170), (342862, 33016),
  (343406, 15992), (346463, 4330), (346624, 45130), (346658, 11945), (347032, 24712), (347168, 29611),
  (348124, 7864), (348582, 8744), (348894, 4746), (349118, 4747), (349573, 7628), (349624, 7432),
  (349760, 4380), (349968, 40648), (350574, 43096), (350849, 13098), (351120, 104267), (351920, 4568),
  (352594, 16137), (353020, 9898), (354996, 4173), (355113, 98253), (355659, 8488), (355740, 7821),
  (355997, 9369), (357632, 80732), (359700, 3), (359791, 56875), (361057, 4), (361431, 13580),
  (362344, 4941), (363514, 7580), (363543, 4569), (363755, 8988), (364749, 5672), (365724, 13096),
  (368405, 7816), (368511, 5049), (368987, 7529), (369021, 31544), (369509, 16024), (370011, 8312),
  (371847, 22664), (372710, 4173), (372915, 12185), (372929, 4940), (375804, 22668), (376735, 5389),
  (377627, 10571), (377655, 28936), (377780, 23096), (380564, 69901), (380993, 28313), (382231, 15993),
  (382463, 5388), (383654, 13576), (384750, 4617), (385877, 2), (386815, 8696), (387702, 22312),
  (389077, 4169), (389961, 4552), (390101, 187979), (390119, 4169), (390133, 8989), (390569, 46505),
  (391032, 9226), (391482, 4171), (392374, 6472), (393034, 180971), (393297, 8072), (394181, 7065),
  (395145, 7432), (395876, 35368), (396459, 4025), (397126, 22136), (397917, 14648), (397922, 17704),
  (398291, 5816), (398346, 20169), (398622, 5148), (398874, 2), (399880, 4184), (401427, 21546),
  (401492, 23177), (402376, 11672), (403223, 5608), (403821, 11624), (404331, 45897), (405702, 2)]

def input2 : List ℕ := evidence2.map Prod.fst

theorem checked2 : Covers input2 := ofRows (rows := evidence2) (by decide +kernel)



def evidence3 : List (ℕ × ℕ) := [
  (406861, 12184), (406931, 16221), (407165, 16888), (407620, 86891), (408592, 8732), (409966, 36392),
  (411122, 47385), (412199, 21546), (412794, 15017), (414568, 30348), (414729, 4938), (415888, 8076),
  (416871, 9612), (417310, 4792), (417435, 6473), (417641, 6632), (418007, 6056), (418597, 4),
  (420178, 13099), (421957, 5532), (423540, 10984), (424377, 20729), (426935, 15112), (426995, 31432),
  (427182, 136988), (427845, 40168), (428963, 9501), (429723, 17433), (430610, 18381), (430661, 15208),
  (430965, 73258), (431732, 32056), (432120, 11193), (432656, 9834), (434639, 11608), (434772, 25449),
  (435461, 5674), (436660, 49066), (437577, 7864), (437918, 13769), (438940, 6300), (439736, 126301),
  (440575, 28857), (440762, 5387), (440949, 35272), (441522, 22376), (441628, 7069), (442640, 150347),
  (443289, 4184), (444293, 29149), (444888, 9996), (445063, 5917), (446145, 32394), (447267, 3),
  (447876, 13577), (447956, 15453), (448199, 37528), (450772, 9309), (450970, 9849), (451033, 13546),
  (453050, 5611), (453120, 4552), (453152, 46953), (453240, 8988), (454373, 4072), (454696, 38073),
  (454787, 6476), (455143, 4170), (455275, 6492), (455821, 21368), (456178, 5), (456643, 24873),
  (456830, 28744), (457013, 133835), (457761, 7096), (458216, 5), (458323, 10425), (458663, 16425),
  (459958, 8697), (460533, 5417), (460915, 16907), (462088, 2), (462997, 10408), (463188, 27464),
  (463624, 12969), (464438, 8104), (464919, 5131), (465616, 4793), (465798, 34025), (466338, 8076),
  (467140, 24330), (468993, 5291), (471200, 6489), (471518, 4616), (472600, 2), (472696, 7928),
  (473393, 17096), (473855, 5913), (474229, 19192), (474646, 9035), (476487, 49385), (476546, 6296),
  (477430, 47896), (477459, 37625), (477771, 40089), (477921, 19784), (479729, 4697), (480774, 46408),
  (481276, 4024), (481712, 23096), (482016, 17704), (482199, 49976), (484213, 8265), (484565, 40697),
  (485917, 4856), (486236, 30136), (486644, 13260), (487022, 9372), (487898, 11769), (488535, 46264),
  (488642, 42424), (489206, 9897), (489632, 2), (490388, 4792), (490677, 6297), (491213, 4170),
  (493105, 10376), (494226, 4939), (494681, 5469), (494791, 11896), (496862, 171020), (497214, 8872),
  (497494, 18250), (498017, 12429), (499936, 53224), (500134, 27737), (500313, 5610), (500346, 7437),
  (500848, 6877), (500885, 4), (501350, 23272), (501834, 38312), (502110, 12665), (502330, 10410),
  (504067, 9739), (504116, 4554), (504189, 4617), (504390, 6474), (505172, 2), (505747, 45128),
  (505934, 2), (506033, 6377), (506399, 19529), (507031, 11868), (507705, 35528), (508966, 7528),
  (509407, 11192), (509688, 8875), (512020, 41576), (514210, 8554), (514371, 5388), (514792, 5387),
  (517444, 20344), (520931, 2), (521118, 8267), (521792, 9497), (521979, 10333), (522104, 181355),
  (523211, 121098), (523619, 23656), (524345, 9305), (524652, 4377), (525158, 36153), (525705, 22378),
  (525808, 9226), (527530, 16088), (527865, 18297), (528957, 7529), (529973, 3), (530372, 4616),
  (530556, 16216), (531066, 42424), (533067, 38538), (534069, 4568), (534168, 20025), (535026, 5145),
  (535990, 7773), (537441, 8504), (537555, 5385), (537750, 8408), (540246, 2), (541042, 5291)]

def input3 : List ℕ := evidence3.map Prod.fst

theorem checked3 : Covers input3 := ofRows (rows := evidence3) (by decide +kernel)



def evidence4 : List (ℕ × ℕ) := [
  (541790, 12632), (542362, 11626), (543356, 10410), (543403, 4457), (543748, 5912), (544533, 4746),
  (544640, 11864), (545142, 8392), (545867, 4552), (546348, 15593), (546884, 10269), (548082, 69901),
  (548299, 44552), (548324, 134748), (548826, 35850), (549029, 10573), (549967, 35176), (551364, 10268),
  (551393, 13577), (551444, 5224), (551639, 28330), (551925, 5672), (553282, 15032), (553795, 43545),
  (556314, 22552), (556608, 46616), (556629, 15115), (556798, 27688), (556883, 26507), (557224, 4328),
  (557645, 8248), (559804, 22377), (559816, 117981), (559827, 11273), (561355, 10217), (561748, 4168),
  (561899, 22028), (562235, 14489), (562804, 53864), (562889, 3), (563428, 34024), (563896, 12632),
  (564091, 38312), (564806, 23178), (564853, 50105), (565386, 9304), (565528, 4941), (565656, 7529),
  (565749, 8393), (565953, 8505), (566459, 13544), (566485, 19112), (568176, 5417), (568950, 53752),
  (570203, 5384), (571249, 52616), (572668, 34904), (573939, 4456), (576077, 18856), (577437, 12184),
  (577530, 35273), (577731, 4552), (578762, 14584), (579022, 7436), (579077, 45512), (579392, 6091),
  (579465, 39785), (579740, 10571), (579873, 30424), (580331, 21706), (581368, 6092), (581644, 5384),
  (581661, 4557), (582337, 26552), (582439, 28456), (583191, 12872), (583289, 20968), (583440, 19144),
  (584152, 5), (584301, 9848), (585681, 32168), (586498, 17656), (586630, 12253), (586953, 55672),
  (587228, 7625), (587862, 18856), (588115, 17052), (588500, 4856), (589834, 26168), (590070, 51417),
  (591866, 23627), (591976, 8269), (592023, 43768), (592665, 4952), (593799, 6009), (593824, 26891),
  (593842, 4616), (593861, 15256), (594011, 12248), (597751, 34617), (597924, 15976), (598364, 4701),
  (600134, 9497), (600834, 18716), (601029, 9834), (601755, 13016), (602389, 3), (602990, 6152),
  (603489, 25529), (603585, 34184), (605594, 7053), (605880, 35609), (606903, 8312), (607204, 35944),
  (608135, 14777), (609924, 45513), (610558, 24713), (610657, 19064), (612924, 2), (613111, 51929),
  (614229, 10552), (615318, 7432), (616151, 55336), (616213, 11576), (616278, 22217), (616367, 8744),
  (617115, 9706), (617885, 31336), (619414, 10073), (620162, 38536), (621148, 4813), (621673, 4811),
  (621772, 55688), (622695, 27114), (623917, 5), (624169, 37099), (624866, 8392), (625662, 6634),
  (627315, 34168), (628745, 4813), (630898, 28748), (631587, 2), (632023, 4074), (632398, 19115),
  (633097, 10380), (633505, 4328), (633916, 7352), (633927, 7629), (634051, 59914), (635360, 19021),
  (635562, 48729), (636248, 54105), (637483, 6872), (638250, 7531), (638370, 2), (638407, 5610),
  (638726, 48425), (639338, 53272), (639452, 26073), (640115, 29577), (640713, 39754), (641391, 4330),
  (641799, 8408), (642122, 6059), (642917, 27307), (644124, 11577), (645029, 9496), (645983, 9544),
  (646459, 38888), (646646, 42376), (647379, 4856), (648399, 10072), (649729, 3), (650031, 22856),
  (650052, 16906), (651149, 11384), (652330, 50589), (655146, 5226), (655574, 52792), (656843, 17704),
  (657379, 5529), (657902, 13773), (658068, 6568), (658331, 39113), (658361, 11896), (658614, 57016),
  (659274, 12809), (661507, 19021), (663567, 61194), (664422, 9706), (664430, 5464), (665621, 5865)]

def input4 : List ℕ := evidence4.map Prod.fst

theorem checked4 : Covers input4 := ofRows (rows := evidence4) (by decide +kernel)



def evidence5 : List (ℕ × ℕ) := [
  (666564, 13788), (667763, 3), (670194, 5128), (670446, 60712), (670941, 24332), (671055, 8248),
  (671349, 18248), (672602, 5132), (672826, 6493), (672999, 38297), (673325, 21416), (674237, 5225),
  (674560, 8554), (674817, 7496), (676008, 35608), (676756, 31913), (676793, 8555), (676889, 4168),
  (677586, 21597), (677651, 7053), (679598, 11848), (679606, 32729), (680269, 12088), (681354, 9608),
  (681530, 5144), (683394, 14028), (683720, 10216), (683823, 10568), (684112, 61624), (685219, 4557),
  (686122, 4), (687019, 2), (687822, 3), (688384, 4620), (689637, 7049), (690914, 21593),
  (691082, 50872), (691779, 30153), (692765, 6826), (692835, 5528), (693058, 4747), (694291, 4744),
  (695677, 5273), (696215, 97195), (696399, 10570), (696556, 62733), (698570, 51593), (698771, 4168),
  (699468, 18141), (699493, 4700), (699688, 8157), (700091, 31256), (700245, 9368), (700318, 4618),
  (700513, 4), (701316, 32397), (701605, 14984), (702166, 187788), (702816, 4376), (704069, 8072),
  (704602, 21176), (705115, 142091), (705196, 4572), (705313, 28749), (705401, 4554), (706123, 24872),
  (706857, 4555), (708022, 15785), (708073, 12636), (708095, 14217), (708341, 32633), (708656, 61496),
  (708914, 2), (709548, 11467), (710024, 16029), (710322, 6858), (711895, 46812), (712467, 14264),
  (713507, 10329), (715983, 2), (716037, 81949), (716042, 13096), (716349, 22668), (716378, 60377),
  (716867, 25624), (717236, 13337), (717351, 17433), (718018, 12904), (718825, 13257), (719001, 28569),
  (719327, 20745), (719404, 36536), (719561, 64075), (720445, 20170), (720800, 4459), (720811, 10568),
  (722311, 6616), (722792, 6057), (723642, 7581), (723968, 5144), (724882, 12856), (724937, 4380),
  (725413, 4504), (726425, 14584), (726869, 4857), (729711, 69596), (731232, 6009), (732581, 5273),
  (732904, 15608), (733535, 26505), (735269, 6185), (735984, 4025), (736234, 3), (738257, 4956),
  (738423, 13016), (738525, 36664), (739214, 4936), (740033, 45995), (740777, 6155), (740945, 36395),
  (742056, 6488), (742401, 9368), (742914, 108429), (743039, 31049), (743629, 4957), (744209, 4459),
  (744263, 14969), (744583, 61785), (746111, 6488), (746757, 60664), (747068, 4744), (747201, 3),
  (747861, 62056), (748283, 7629), (749086, 4936), (749822, 29417), (750516, 11992), (750956, 34185),
  (751369, 21929), (751538, 5418), (751814, 14987), (752001, 5864), (752052, 9032), (752932, 41673),
  (753035, 31114), (753412, 9036), (753485, 16650), (753595, 5916), (753888, 12568), (754262, 7769),
  (755191, 10332), (756327, 16653), (756345, 6154), (759855, 38536), (760144, 6), (761589, 19676),
  (763217, 6825), (763485, 26987), (763745, 60489), (764592, 19049), (764878, 13784), (765695, 7500),
  (766626, 32168), (767000, 6633), (767811, 4569), (768471, 19785), (769150, 26745), (769486, 5419),
  (770591, 23180), (771012, 4745), (772497, 7068), (774777, 5148), (776732, 2), (778360, 36488),
  (778767, 31289), (779776, 17128), (780791, 20394), (781609, 7432), (782119, 26012), (783853, 10936),
  (784326, 5048), (785283, 9835), (785419, 5131), (785759, 21416), (787230, 41577), (787493, 13928),
  (787542, 6088), (788242, 13544), (790948, 4329), (791157, 5387), (791263, 8075), (791611, 5753)]

def input5 : List ℕ := evidence5.map Prod.fst

theorem checked5 : Covers input5 := ofRows (rows := evidence5) (by decide +kernel)



def evidence6 : List (ℕ × ℕ) := [
  (792503, 5387), (792946, 12776), (792971, 40616), (793804, 24664), (795912, 4072), (796518, 29917),
  (798255, 18728), (798926, 7626), (799648, 10888), (800459, 4619), (800672, 17897), (800902, 33737),
  (801042, 5384), (801629, 5867), (802058, 6092), (802776, 59288), (803873, 44153), (804463, 12665),
  (804536, 8779), (804625, 12953), (804723, 4568), (805849, 34024), (805868, 5290), (807880, 12905),
  (808038, 16424), (808727, 9225), (810098, 38539), (810472, 4747), (811093, 8984), (811892, 62728),
  (812991, 4457), (815173, 2), (815966, 31432), (816020, 60328), (816156, 37768), (816533, 51784),
  (817014, 6872), (817128, 26984), (817425, 3), (817451, 11612), (817715, 8872), (818667, 2),
  (818870, 5291), (818969, 50585), (819933, 8872), (820108, 13545), (820724, 6616), (821077, 3),
  (822279, 12424), (823210, 60376), (824226, 4953), (824421, 20968), (824689, 33034), (824736, 11848),
  (825092, 33849), (826236, 27128), (826478, 46713), (827192, 6825), (827328, 5608), (827526, 19144),
  (828583, 4937), (829785, 12248), (830074, 21497), (832730, 8555), (832762, 5226), (833924, 4),
  (834111, 18249), (834600, 4793), (835975, 2), (835986, 55977), (836539, 3), (837933, 15018),
  (838225, 16232), (838625, 6009), (838791, 12956), (839678, 161867), (839836, 47625), (841162, 8409),
  (841687, 15018), (841778, 5389), (842454, 5609), (843367, 27737), (843554, 19384), (844529, 4618),
  (845089, 5130), (847231, 58024), (848830, 11672), (850476, 33257), (850652, 4701), (851477, 8729),
  (852199, 15304), (854128, 5912), (857293, 5528), (857358, 9224), (857446, 9832), (857703, 3),
  (859415, 5048), (860512, 37864), (861044, 29273), (862370, 13580), (862404, 10408), (862480, 11768),
  (864141, 7928), (865748, 4793), (866096, 14985), (866297, 24489), (866492, 27112), (866609, 23179),
  (866660, 18009), (867584, 30776), (867904, 7736), (868311, 4329), (868530, 35369), (868634, 37256),
  (869074, 9544), (869689, 2), (870074, 6857), (870181, 6301), (870236, 39465), (871049, 8937),
  (872043, 18489), (872183, 26873), (873777, 4905), (874239, 17433), (874786, 7576), (875124, 7256),
  (875347, 6472), (875571, 4936), (876033, 7928), (876106, 5418), (877027, 25496), (877466, 23337),
  (878852, 12905), (878985, 18472), (879413, 55577), (880789, 9996), (880960, 6904), (880971, 14489),
  (881844, 36489), (882555, 13592), (883374, 9704), (884210, 33949), (884257, 40472), (884895, 25336),
  (885141, 13304), (885383, 4), (886519, 57416), (888423, 8107), (889273, 4808), (889808, 53896),
  (890307, 4793), (891410, 8777), (892741, 2), (894194, 64713), (895492, 21930), (895843, 8554),
  (895991, 13547), (897699, 40169), (897736, 36104), (898656, 17096), (902239, 130795), (902850, 66189),
  (903159, 14218), (903196, 7576), (906238, 5132), (906440, 9849), (906986, 50393), (907998, 8168),
  (908035, 53291), (908219, 7097), (908871, 16907), (909872, 4746), (911713, 40856), (911815, 4189),
  (912439, 9736), (912795, 68297), (914415, 5128), (914807, 6090), (915325, 4553), (916073, 4744),
  (917759, 4330), (918827, 19530), (918848, 14029), (919839, 11864), (921573, 37529), (922485, 5752),
  (923816, 43256), (924271, 8265), (924458, 6377), (924576, 4956), (925015, 18347), (925327, 5145)]

def input6 : List ℕ := evidence6.map Prod.fst

theorem checked6 : Covers input6 := ofRows (rows := evidence6) (by decide +kernel)

end Survivor9C0D

namespace Survivor9C0D

def evidence7 : List (ℕ × ℕ) := [
  (926604, 4904), (927061, 7820), (927535, 9496), (927656, 4618), (928931, 8264), (929316, 7501),
  (929596, 17770), (933629, 6633), (934773, 29817), (934864, 6584), (935938, 44025), (936819, 6571),
  (938462, 3), (939843, 65768), (940009, 37304), (940123, 39225), (940888, 8152), (940893, 18008),
  (942406, 5133), (942440, 6617), (943324, 5418), (943738, 33112), (945557, 4457), (947625, 16552),
  (947812, 9544), (947973, 5417), (947999, 2), (948467, 18666), (950136, 37528), (951717, 16553),
  (952768, 15836), (952864, 5148), (953103, 14221), (953176, 19193), (953703, 32729), (953748, 4188),
  (954055, 13865), (954111, 18296), (956134, 10376), (956384, 48714), (956876, 2), (957726, 42584),
  (958360, 28376), (958800, 5132), (960659, 18188), (960806, 9304), (961755, 8744), (961880, 52651),
  (962299, 9992), (962882, 6152), (964535, 9036), (966210, 17897), (967354, 30571), (967689, 49208),
  (968433, 16664), (968609, 8396), (969155, 2), (970086, 76172), (970541, 22313), (970816, 13576),
  (971700, 56969), (971890, 6089), (971989, 59912), (972814, 62056), (973299, 4508), (973471, 8106),
  (974080, 6569), (974641, 7019), (975593, 11384), (976103, 4939), (976253, 4749), (977519, 11467),
  (977548, 2), (978486, 52171), (978721, 67549), (979792, 5417), (979865, 19736), (980460, 11416),
  (980642, 11864), (981087, 15992), (981680, 4330), (981841, 94940), (982308, 12968), (983822, 4573),
  (983946, 4746), (984162, 4458), (984331, 4748), (984459, 5276), (985504, 23224), (986890, 16553),
  (986949, 19112), (987584, 10268), (988159, 8104), (990363, 7064), (990777, 21512), (990839, 15449),
  (991034, 6472), (992126, 18472), (994466, 32104), (996296, 14891), (997103, 39448), (999801, 4940),
  (999815, 5144), (1000839, 40696), (1000937, 20747), (1002339, 21464), (1003805, 17145), (1004281, 3),
  (1004391, 4), (1004476, 5528), (1004549, 16025), (1004924, 26024), (1005051, 18856), (1005573, 15018),
  (1006075, 8268), (1007108, 8268), (1008205, 4508), (1008542, 17098), (1009785, 3), (1010160, 5276),
  (1010716, 37432), (1011600, 14312), (1013339, 5389), (1014494, 29277), (1015297, 15976), (1015935, 20168),
  (1016844, 11272), (1017005, 12472), (1017195, 3), (1017482, 23337), (1019813, 6570), (1022102, 6584),
  (1022479, 40652), (1023066, 15992), (1025302, 5752), (1025783, 9368), (1027052, 59144), (1027089, 9784),
  (1027661, 8873), (1027873, 5816), (1028030, 42376), (1030172, 53753), (1030916, 113226), (1031532, 9547),
  (1031877, 12248), (1031940, 52856), (1033721, 26552), (1033739, 9305), (1034044, 7528), (1036662, 12425),
  (1037164, 13592), (1037831, 24714), (1037935, 2), (1039012, 6568), (1039530, 19146), (1040457, 163146),
  (1041763, 11996), (1042400, 7628), (1042423, 4700), (1042715, 7501), (1043534, 7929), (1044409, 2),
  (1046118, 5), (1046789, 15786), (1047163, 30345), (1048149, 6616), (1048271, 110877), (1048520, 4376),
  (1048546, 4), (1048575, 4504), (1049682, 4568), (1049807, 8504), (1050683, 23992), (1051130, 8729),
  (1051201, 155658), (1052209, 21928), (1052524, 26872), (1052795, 36536), (1054555, 8107), (1054830, 8745),
  (1055065, 56217), (1056326, 57706), (1056734, 66329), (1057423, 5227), (1057899, 21706), (1058673, 26058),
  (1059846, 60713), (1059901, 6873), (1060007, 4376), (1060517, 26584), (1060678, 4331), (1062919, 28312)]

def input7 : List ℕ := evidence7.map Prod.fst

theorem checked7 : Covers input7 := ofRows (rows := evidence7) (by decide +kernel)



def evidence8 : List (ℕ × ℕ) := [
  (1063044, 4184), (1063132, 13355), (1064100, 14410), (1065053, 29048), (1066068, 6088), (1066744, 82667),
  (1066926, 6568), (1067719, 6093), (1068078, 6488), (1068218, 22312), (1069170, 37388), (1069952, 13259),
  (1070391, 7257), (1072243, 74729), (1072482, 7064), (1075389, 6185), (1075576, 12189), (1076072, 29752),
  (1077237, 43352), (1077326, 20941), (1078231, 15608), (1078766, 5387), (1078894, 4813), (1079041, 37196),
  (1079687, 4185), (1083240, 10376), (1083815, 72328), (1084156, 12185), (1084603, 30137), (1085297, 53096),
  (1085495, 9896), (1086841, 18665), (1087343, 27128), (1088105, 8076), (1088266, 40409), (1088479, 4168),
  (1089091, 7821), (1089788, 4811), (1089876, 2), (1091556, 6568), (1092660, 27691), (1093474, 4509),
  (1093950, 23416), (1094530, 11850), (1094888, 56824), (1095325, 9449), (1095497, 6477), (1096230, 20172),
  (1096664, 9833), (1097484, 4747), (1098251, 7288), (1100668, 3), (1101152, 7496), (1101427, 10264),
  (1101818, 121290), (1101940, 16504), (1102801, 7625), (1102988, 4569), (1103039, 55064), (1103385, 8937),
  (1103952, 7500), (1104059, 8073), (1104646, 20749), (1104782, 10077), (1106003, 6635), (1106193, 4168),
  (1106992, 10408), (1107561, 61736), (1109885, 18472), (1110205, 9704), (1110270, 8107), (1110970, 3),
  (1114110, 10572), (1114160, 4376), (1114622, 14218), (1114656, 6), (1114670, 68009), (1115249, 4808),
  (1115712, 9997), (1116679, 5384), (1116750, 8072), (1118003, 64744), (1118861, 15032), (1119144, 12248),
  (1119753, 10568), (1120688, 21496), (1120948, 4555), (1121934, 25832), (1123598, 4), (1123995, 10379),
  (1124043, 58472), (1124123, 19049), (1124786, 4813), (1124890, 31017), (1125457, 22024), (1127115, 9304),
  (1127199, 35530), (1128361, 4557), (1129091, 3), (1129461, 2), (1129835, 8989), (1130378, 35576),
  (1131177, 5465), (1131265, 13304), (1131977, 15016), (1132758, 4376), (1133818, 181099), (1133953, 19528),
  (1134070, 12568), (1134767, 31112), (1135823, 7068), (1136770, 29272), (1137612, 27112), (1137986, 11946),
  (1139406, 5128), (1139666, 7529), (1140136, 9608), (1141023, 4074), (1141437, 6584), (1141873, 69517),
  (1142321, 13337), (1144117, 11915), (1144140, 113226), (1144899, 9037), (1145679, 75466), (1146460, 66953),
  (1147149, 22856), (1147242, 60616), (1147996, 4328), (1148488, 7769), (1149166, 148171), (1149761, 5133),
  (1151022, 21273), (1151374, 56344), (1151395, 7096), (1151407, 7501), (1151883, 6090), (1151901, 57832),
  (1155326, 43193), (1155388, 10312), (1156074, 29816), (1156782, 6008), (1158612, 8312), (1158924, 12906),
  (1158927, 28936), (1160261, 24184), (1160471, 4509), (1160694, 16024), (1161769, 2), (1163687, 5177),
  (1164251, 68649), (1165029, 4184), (1165101, 8392), (1165112, 30570), (1165208, 24969), (1165370, 64648),
  (1167800, 8504), (1167987, 13592), (1168867, 12872), (1168937, 13673), (1168988, 26012), (1170158, 56105),
  (1171144, 6634), (1171742, 30344), (1172530, 21833), (1173323, 65432), (1174056, 39352), (1174264, 14264),
  (1174360, 11420), (1174397, 6859), (1174422, 5416), (1174870, 46889), (1175276, 69929), (1175808, 42664),
  (1176193, 15784), (1176879, 7576), (1177213, 34856), (1178510, 125901), (1180582, 29864), (1181162, 57548),
  (1182225, 4904), (1183010, 6904), (1183047, 9898), (1183746, 10312), (1184846, 6296), (1184851, 3),
  (1185056, 6584), (1186325, 65373), (1187329, 15448), (1187431, 36489), (1188371, 9034), (1189037, 4618)]

def input8 : List ℕ := evidence8.map Prod.fst

theorem checked8 : Covers input8 := ofRows (rows := evidence8) (by decide +kernel)



def evidence9 : List (ℕ × ℕ) := [
  (1189547, 34700), (1190002, 21513), (1190941, 48345), (1191307, 17436), (1191447, 48088), (1191788, 47416),
  (1192191, 4616), (1192264, 2), (1192807, 39452), (1193145, 81128), (1194281, 4617), (1194354, 11513),
  (1194505, 8939), (1194604, 17225), (1197584, 4172), (1198194, 59289), (1198897, 4617), (1200015, 5),
  (1204023, 64650), (1204346, 13788), (1205251, 21848), (1205438, 6876), (1205960, 40860), (1205974, 4941),
  (1207133, 2), (1207323, 5611), (1209871, 15946), (1210037, 45464), (1210066, 4075), (1210326, 5912),
  (1210381, 59288), (1210927, 27688), (1211052, 6634), (1211845, 4504), (1212846, 69516), (1212981, 65336),
  (1213347, 7097), (1214554, 12776), (1214822, 12904), (1216285, 3), (1216828, 7529), (1220747, 31048),
  (1220926, 2), (1221792, 28216), (1222218, 5273), (1222757, 39896), (1223170, 34184), (1223493, 4557),
  (1225312, 5), (1225422, 11464), (1227483, 11512), (1228014, 16696), (1228817, 6378), (1231953, 4075),
  (1233760, 25625), (1235138, 27737), (1235843, 11421), (1236968, 84108), (1237394, 11577), (1237691, 11992),
  (1238941, 57032), (1241082, 69707), (1241544, 58377), (1241555, 38536), (1243536, 4331), (1246476, 9898),
  (1246502, 34696), (1246539, 13353), (1246913, 61144), (1249908, 80632), (1250330, 29385), (1252779, 4554),
  (1254073, 11613), (1254620, 21497), (1256838, 16024), (1257113, 5291), (1258096, 5288), (1260142, 74972),
  (1260145, 4621), (1260420, 6008), (1260922, 4555), (1260989, 44984), (1261190, 19051), (1262474, 36728),
  (1263017, 9738), (1263236, 4568), (1263251, 55592), (1263468, 11192), (1263735, 5273), (1265891, 20172),
  (1266562, 10984), (1267996, 10985), (1268920, 4857), (1268946, 4568), (1270280, 20392), (1271853, 10379),
  (1272297, 11465), (1274284, 8268), (1274798, 3), (1276205, 29416), (1278009, 68877), (1279044, 5049),
  (1280242, 27464), (1280440, 41337), (1280752, 17768), (1280814, 5469), (1281683, 4746), (1284514, 13099),
  (1285809, 7768), (1286311, 47625), (1286560, 45224), (1286813, 28744), (1286849, 78635), (1288620, 3),
  (1288900, 6300), (1288929, 74968), (1290149, 8872), (1290468, 63497), (1290898, 30808), (1291722, 5945),
  (1291943, 4808), (1293043, 7628), (1293575, 3), (1293927, 14296), (1295338, 6584), (1295653, 6474),
  (1296386, 79256), (1297046, 23513), (1297480, 2), (1297714, 32732), (1298029, 85017), (1298169, 77432),
  (1299163, 37144), (1299228, 13304), (1300010, 4938), (1300574, 61929), (1300588, 4937), (1300600, 14648),
  (1301692, 14216), (1301744, 10328), (1302759, 22027), (1302767, 5533), (1303393, 51851), (1303690, 6570),
  (1304186, 83416), (1304277, 9707), (1304306, 11384), (1304937, 45737), (1305840, 50585), (1306448, 4074),
  (1307192, 68584), (1308960, 17096), (1313210, 4505), (1313814, 6), (1313848, 6634), (1316032, 33736),
  (1317264, 7096), (1318013, 7097), (1319183, 18473), (1319542, 7260), (1320883, 4184), (1320987, 33116),
  (1321140, 25448), (1323333, 3), (1324617, 18152), (1325595, 4), (1326091, 7048), (1326255, 12664),
  (1326663, 26972), (1328000, 8268), (1328884, 5387), (1331536, 4025), (1332760, 14409), (1333197, 26984),
  (1333545, 4744), (1334128, 49769), (1334630, 24489), (1336767, 23224), (1337061, 55064), (1337065, 7773),
  (1337817, 30569), (1338620, 16553), (1339679, 10552), (1339866, 8747), (1342063, 37192), (1343521, 4812),
  (1343745, 24488), (1344941, 4184), (1345040, 7768), (1345773, 69544), (1346525, 18248), (1347448, 19736)]

def input9 : List ℕ := evidence9.map Prod.fst

theorem checked9 : Covers input9 := ofRows (rows := evidence9) (by decide +kernel)



def evidence10 : List (ℕ × ℕ) := [
  (1348069, 67352), (1349990, 31580), (1350716, 5224), (1351600, 4), (1352369, 73929), (1352684, 53753),
  (1352743, 164893), (1353334, 27752), (1353679, 6873), (1354379, 39944), (1354852, 9612), (1359985, 12472),
  (1360037, 16664), (1360887, 30376), (1361532, 5386), (1362805, 31257), (1363794, 9832), (1364454, 25770),
  (1364800, 4620), (1367784, 70937), (1368092, 26072), (1368755, 5917), (1369420, 4619), (1369438, 35657),
  (1370036, 6858), (1370432, 6), (1370619, 45736), (1372756, 27257), (1374167, 38392), (1375337, 72329),
  (1375532, 9608), (1376581, 17289), (1377644, 7769), (1378018, 5609), (1381593, 82409), (1382077, 7530),
  (1382630, 8412), (1382964, 9369), (1383616, 7050), (1384240, 29673), (1385069, 26968), (1385681, 11468),
  (1386110, 26873), (1386367, 15593), (1387657, 37304), (1387844, 60829), (1388285, 4568), (1389484, 4),
  (1390634, 10424), (1391486, 8733), (1391962, 7432), (1392079, 24953), (1392289, 85672), (1393135, 8395),
  (1393238, 15832), (1393403, 6872), (1393439, 5417), (1394099, 24156), (1394291, 6152), (1394510, 14891),
  (1394521, 10568), (1395082, 48424), (1395643, 31352), (1396497, 6905), (1398210, 10987), (1399681, 5291),
  (1400066, 54616), (1401766, 4024), (1401818, 4812), (1402188, 4380), (1402364, 98780), (1403696, 7577),
  (1403860, 14315), (1405121, 7050), (1405422, 5912), (1405511, 31053), (1405609, 4184), (1408223, 66824),
  (1408535, 5469), (1410357, 4939), (1410453, 4173), (1410742, 23032), (1412411, 50537), (1413009, 5387),
  (1413225, 7261), (1413258, 4509), (1414553, 11512), (1415318, 2), (1416833, 16138), (1418480, 13578),
  (1418890, 4553), (1419381, 9450), (1420466, 8412), (1421563, 12568), (1423518, 12569), (1423667, 5272),
  (1423705, 4857), (1424504, 4617), (1426128, 11049), (1428255, 4568), (1430510, 24009), (1431224, 7628),
  (1431672, 87513), (1432270, 71768), (1432434, 2), (1434139, 48810), (1434888, 25352), (1435002, 125034),
  (1437641, 11768), (1439141, 31115), (1440920, 6187), (1441685, 4188), (1442397, 12872), (1442654, 4),
  (1444539, 104349), (1444747, 5944), (1444810, 49693), (1445572, 13304), (1446354, 43816), (1446515, 10456),
  (1447108, 40168), (1447794, 45128), (1448704, 62824), (1449422, 13016), (1450519, 4937), (1452792, 4811),
  (1452971, 11945), (1453361, 42665), (1453489, 9035), (1454637, 15976), (1456991, 7019), (1457064, 12573),
  (1458124, 9496), (1459572, 32057), (1460085, 11848), (1460433, 32157), (1461127, 5290), (1461658, 27657),
  (1461705, 12872), (1461952, 20747), (1464463, 29048), (1464533, 56872), (1465097, 14217), (1466091, 8264),
  (1466369, 25624), (1466902, 23656), (1467055, 30585), (1467744, 57897), (1468896, 20872), (1469310, 4074),
  (1469809, 25496), (1471738, 6092), (1471990, 3), (1472996, 25496), (1473656, 5416), (1473974, 4),
  (1474393, 16712), (1474616, 6632), (1474645, 4184), (1475092, 12968), (1475602, 59613), (1477725, 21513),
  (1478012, 34025), (1478150, 86827), (1478862, 5148), (1479104, 14073), (1479779, 9740), (1480703, 7353),
  (1481641, 2), (1482621, 32408), (1483570, 12665), (1484145, 23624), (1484871, 13336), (1485151, 7433),
  (1485304, 23336), (1486851, 14989), (1487588, 17624), (1487736, 3), (1490239, 26873), (1490401, 54861),
  (1490486, 9706), (1491399, 6857), (1491934, 26072), (1492246, 9448), (1492538, 11915), (1494680, 5608),
  (1495751, 59997), (1497213, 4744), (1497800, 19114), (1498570, 19576), (1500525, 5049), (1500998, 9834)]

def input10 : List ℕ := evidence10.map Prod.fst

theorem checked10 : Covers input10 := ofRows (rows := evidence10) (by decide +kernel)



def evidence11 : List (ℕ × ℕ) := [
  (1501404, 19340), (1503278, 5675), (1503630, 69129), (1504583, 51368), (1505364, 14312), (1505452, 10617),
  (1505658, 6184), (1508393, 7497), (1508892, 18858), (1509428, 14937), (1510303, 21496), (1510975, 24296),
  (1511034, 6634), (1512207, 8937), (1512709, 7581), (1514048, 87272), (1514851, 16555), (1515038, 5049),
  (1516270, 17436), (1516720, 9304), (1517318, 4808), (1519840, 70232), (1521432, 10216), (1521517, 68584),
  (1521791, 6585), (1521821, 2), (1523078, 13592), (1523504, 11673), (1523665, 5227), (1524460, 9993),
  (1525157, 54425), (1525594, 14216), (1525935, 70568), (1526096, 158029), (1526283, 44009), (1527232, 44249),
  (1527537, 11193), (1527776, 6008), (1528688, 3), (1529099, 4552), (1529598, 24717), (1530272, 23512),
  (1530797, 6056), (1531647, 16233), (1531842, 6186), (1532820, 105740), (1533165, 2), (1533210, 44056),
  (1533550, 15787), (1533672, 22408), (1533844, 166797), (1534167, 7736), (1534673, 8106), (1536267, 2),
  (1536670, 13592), (1538259, 4621), (1539556, 15112), (1539806, 82313), (1539871, 66189), (1539956, 60328),
  (1540333, 9833), (1544023, 10233), (1544125, 11416), (1544741, 5416), (1545232, 9037), (1545833, 50584),
  (1547070, 15113), (1547091, 50296), (1547385, 17034), (1549875, 4189), (1550343, 12873), (1550432, 49067),
  (1550729, 4330), (1550791, 5388), (1550882, 8744), (1550887, 92969), (1551553, 6297), (1552540, 7736),
  (1552933, 56458), (1553505, 28233), (1553633, 8169), (1555650, 8488), (1555855, 61928), (1557798, 43145),
  (1558898, 65897), (1559140, 87832), (1559379, 2), (1560039, 4554), (1561311, 19340), (1562319, 125131),
  (1562400, 35533), (1562745, 3), (1562876, 2), (1562946, 9848), (1563833, 5752), (1566029, 4072),
  (1566040, 2), (1566162, 42232), (1567020, 34858), (1567057, 4), (1567893, 21064), (1568996, 28312),
  (1569264, 4376), (1570730, 6378), (1572347, 82569), (1573135, 5), (1573569, 55818), (1575563, 4793),
  (1576663, 2), (1577158, 50155), (1577326, 6826), (1577844, 113194), (1578299, 5176), (1578694, 10376),
  (1579625, 43257), (1580439, 19529), (1582787, 6088), (1582838, 9997), (1584312, 2), (1584674, 11577),
  (1584726, 8728), (1585400, 52169), (1585621, 8746), (1586270, 57896), (1586676, 130909), (1586882, 13770),
  (1587253, 32392), (1587513, 35384), (1587913, 5608), (1588041, 40904), (1590097, 76905), (1591223, 5913),
  (1591917, 5273), (1593174, 9308), (1593342, 16024), (1594611, 3), (1597456, 6059), (1597552, 15592),
  (1597731, 72348), (1598014, 21689), (1598989, 43528), (1600888, 14493), (1604764, 10269), (1605942, 34617),
  (1606418, 14776), (1606803, 9448), (1606927, 13577), (1607042, 64989), (1607877, 10408), (1609205, 6376),
  (1609545, 10216), (1609996, 6057), (1610546, 17656), (1612138, 4504), (1613510, 4810), (1614683, 38408),
  (1614748, 93752), (1614998, 54345), (1615266, 39656), (1616090, 11576), (1616626, 8266), (1616974, 4700),
  (1617553, 4024), (1618173, 34795), (1620726, 17288), (1620850, 4938), (1620952, 32153), (1621701, 8504),
  (1622112, 21464), (1623596, 4189), (1623871, 10424), (1624231, 42232), (1624704, 11946), (1624828, 21592),
  (1625627, 52792), (1626441, 7821), (1626900, 75704), (1626991, 8780), (1627509, 24008), (1627798, 8488),
  (1629163, 22697), (1629448, 6824), (1629532, 5388), (1629940, 8107), (1630226, 21592), (1630281, 13976),
  (1630816, 9225), (1630878, 53896), (1631238, 62987), (1632173, 4618), (1632733, 14936), (1633188, 73096)]

def input11 : List ℕ := evidence11.map Prod.fst

theorem checked11 : Covers input11 := ofRows (rows := evidence11) (by decide +kernel)



def evidence12 : List (ℕ × ℕ) := [
  (1633530, 4173), (1634017, 23768), (1635385, 26456), (1636386, 65770), (1636437, 89416), (1637610, 37768),
  (1639279, 21496), (1639789, 4907), (1641603, 34904), (1642678, 6152), (1642776, 12088), (1643294, 5385),
  (1644914, 16653), (1645262, 80056), (1645394, 2), (1645691, 16712), (1646312, 9372), (1646388, 72232),
  (1646656, 107819), (1647459, 27997), (1647555, 41432), (1647929, 14989), (1648405, 6584), (1648442, 29913),
  (1648827, 10616), (1650345, 8744), (1650649, 6376), (1650961, 44552), (1651416, 23993), (1651939, 4747),
  (1652805, 42808), (1653524, 6876), (1655236, 14217), (1655449, 22808), (1655734, 6), (1656211, 5817),
  (1656512, 15901), (1658764, 93944), (1659695, 4744), (1659775, 22744), (1660087, 25673), (1661132, 8732),
  (1663163, 34088), (1663181, 31048), (1663790, 90952), (1664413, 11944), (1665352, 5419), (1665781, 3),
  (1665836, 66152), (1666525, 46860), (1666870, 10424), (1667057, 6056), (1667923, 4953), (1669096, 64984),
  (1670060, 8491), (1670596, 9896), (1670706, 14297), (1671072, 24536), (1673214, 4568), (1674515, 12664),
  (1675931, 175691), (1676353, 11435), (1677427, 2), (1677580, 64985), (1679158, 48297), (1680297, 4812),
  (1680518, 46859), (1682062, 12088), (1682215, 10937), (1682728, 33064), (1684405, 23993), (1685395, 38347),
  (1685786, 5917), (1686997, 11420), (1688438, 8552), (1688794, 38411), (1689152, 36152), (1689828, 8985),
  (1690769, 22890), (1691602, 40952), (1693435, 4), (1693772, 2), (1694821, 3), (1694987, 4),
  (1696016, 8553), (1698099, 4), (1699467, 16793), (1700153, 33272), (1702573, 79256), (1704388, 9209),
  (1705077, 20968), (1706973, 9848), (1707123, 16909), (1707449, 11050), (1708787, 77995), (1708795, 11864),
  (1708990, 4168), (1709645, 37625), (1710933, 37784), (1711409, 4556), (1712648, 7501), (1712818, 12776),
  (1713954, 23625), (1714482, 24329), (1715303, 59608), (1715821, 45992), (1715893, 97257), (1717643, 2),
  (1717716, 26392), (1720077, 5277), (1720675, 21259), (1720737, 12809), (1720836, 45225), (1722310, 8824),
  (1722355, 2), (1723488, 7068), (1724104, 13337), (1724231, 17657), (1724364, 12393), (1724426, 5133),
  (1724635, 6616), (1725706, 4376), (1726106, 38539), (1726333, 7929), (1727645, 32168), (1728745, 63498),
  (1731095, 60472), (1731473, 4904), (1733662, 46616), (1733743, 141994), (1733802, 15448), (1733989, 15211),
  (1734187, 7499), (1734275, 3), (1734436, 32169), (1737006, 30776), (1737879, 51112), (1738202, 9833),
  (1738261, 15464), (1738488, 30585), (1739514, 7289), (1740032, 33688), (1740310, 52168), (1741418, 28568),
  (1742843, 30569), (1744948, 4330), (1745846, 68312), (1747156, 20875), (1748087, 111307), (1748469, 18973),
  (1748784, 5133), (1749374, 5528), (1750114, 8396), (1750543, 67114), (1751423, 8874), (1752527, 24712),
  (1752938, 102571), (1753008, 39752), (1754210, 100377), (1754482, 41224), (1756157, 75448), (1756219, 17896),
  (1757514, 7629), (1757891, 8073), (1757987, 53433), (1758138, 70089), (1758486, 69900), (1760059, 6856),
  (1760267, 6185), (1761602, 40809), (1761840, 30152), (1761848, 73928), (1763648, 4), (1764144, 50058),
  (1764381, 5128), (1765852, 4189), (1766014, 7288), (1766354, 19784), (1768099, 21417), (1768793, 7261),
  (1769617, 4184), (1770629, 8269), (1770816, 7977), (1772873, 4170), (1776089, 6091), (1776112, 4696),
  (1776460, 58664), (1777534, 5049), (1778117, 13258), (1778455, 13096), (1779052, 26888), (1779830, 7821)]

def input12 : List ℕ := evidence12.map Prod.fst

theorem checked12 : Covers input12 := ofRows (rows := evidence12) (by decide +kernel)



def evidence13 : List (ℕ × ℕ) := [
  (1780376, 26409), (1780574, 36968), (1781271, 46745), (1781351, 6092), (1783416, 17032), (1784692, 5176),
  (1786073, 15033), (1786309, 17705), (1787669, 133194), (1788145, 26872), (1788267, 53512), (1788321, 9497),
  (1789494, 2), (1789707, 96952), (1790115, 77864), (1790199, 6493), (1790709, 3), (1791156, 51608),
  (1791930, 12856), (1795134, 10892), (1795589, 20459), (1796186, 5944), (1796974, 4377), (1799010, 57898),
  (1799091, 15785), (1799549, 5387), (1802419, 5608), (1803116, 15948), (1803391, 5048), (1804348, 8505),
  (1805092, 32104), (1805185, 23752), (1805793, 80313), (1806808, 98249), (1807242, 50696), (1810531, 2),
  (1810820, 22216), (1811696, 7736), (1813651, 91148), (1814277, 24664), (1814340, 13017), (1814535, 5132),
  (1814920, 5469), (1815135, 21688), (1815224, 29867), (1815271, 78297), (1815569, 67449), (1816427, 6009),
  (1816654, 9224), (1817515, 5227), (1818425, 68345), (1819139, 22410), (1819275, 24184), (1819326, 10553),
  (1819660, 49304), (1820156, 36392), (1820192, 16908), (1821955, 11897), (1821978, 4376), (1822873, 4172),
  (1823180, 16697), (1824820, 33945), (1825392, 5816), (1826888, 141020), (1827075, 101513), (1827551, 4),
  (1827800, 19144), (1827940, 44504), (1828115, 39464), (1829461, 14216), (1830169, 9896), (1830580, 14024),
  (1833741, 2), (1833920, 44217), (1834654, 44587), (1835012, 21497), (1835654, 29387), (1837264, 4572),
  (1837558, 11434), (1837932, 11624), (1838361, 2), (1838756, 74265), (1838785, 2), (1839471, 15257),
  (1839992, 6379), (1840865, 40409), (1841910, 10985), (1842321, 13672), (1842386, 39784), (1843112, 19018),
  (1843548, 4937), (1843886, 23625), (1844260, 11897), (1844432, 5672), (1844656, 68296), (1846028, 46891),
  (1846574, 16797), (1846827, 34793), (1847843, 16792), (1848459, 25832), (1848884, 5532), (1850350, 2),
  (1850461, 32633), (1851094, 12808), (1851153, 4552), (1851348, 9704), (1851762, 26744), (1851861, 7629),
  (1851923, 50984), (1851957, 12904), (1852513, 8825), (1853610, 7436), (1853618, 164747), (1854307, 5913),
  (1856533, 23225), (1858820, 7501), (1859440, 23512), (1861772, 16714), (1863019, 4), (1863228, 17049),
  (1863370, 50410), (1863997, 9832), (1865586, 12473), (1866538, 4024), (1866631, 2), (1867099, 21661),
  (1868864, 5128), (1869717, 54088), (1869725, 4377), (1872068, 4793), (1873139, 2), (1873674, 9034),
  (1874507, 11672), (1874576, 21176), (1875573, 18379), (1876768, 14988), (1876955, 46232), (1877605, 34024),
  (1878177, 6827), (1878770, 63209), (1881217, 9548), (1881271, 22857), (1881784, 9368), (1883373, 6376),
  (1883427, 5672), (1883464, 8872), (1884813, 8157), (1885473, 21928), (1886731, 5419), (1887168, 76168),
  (1887652, 122652), (1888073, 7625), (1888583, 31432), (1889748, 5609), (1889961, 44168), (1890551, 135370),
  (1890621, 15256), (1892880, 64473), (1893239, 4953), (1893390, 91145), (1893679, 62312), (1894644, 2),
  (1894786, 8264), (1895528, 4459), (1896216, 22553), (1897152, 5226), (1899186, 16141), (1899807, 83818),
  (1899968, 15976), (1900602, 10408), (1900917, 7016), (1903059, 44648), (1903249, 9496), (1903645, 64808),
  (1904427, 10568), (1904833, 51752), (1906539, 4189), (1906853, 17629), (1907176, 65336), (1908995, 5528),
  (1910296, 60824), (1910407, 7352), (1912545, 90008), (1914993, 4809), (1915625, 8872), (1916764, 11512),
  (1917968, 2), (1918620, 31544), (1918639, 75368), (1918826, 5224), (1919005, 23176), (1919130, 49688)]

def input13 : List ℕ := evidence13.map Prod.fst

theorem checked13 : Covers input13 := ofRows (rows := evidence13) (by decide +kernel)

end Survivor9C0D
end

section
namespace Survivor9C0D

def evidence14 : List (ℕ × ℕ) := [
  (1920116, 12953), (1920641, 9898), (1921117, 23179), (1921125, 50393), (1921150, 5464), (1921286, 6379),
  (1923259, 5468), (1925077, 16504), (1925315, 10552), (1927398, 2), (1927908, 73448), (1928087, 105304),
  (1928545, 6476), (1928652, 4170), (1928924, 7432), (1929158, 35577), (1929613, 26008), (1930063, 51594),
  (1931475, 31449), (1932439, 7928), (1933495, 7737), (1933841, 21305), (1934075, 71708), (1935248, 8780),
  (1936051, 2), (1936561, 16553), (1936638, 48348), (1936711, 8744), (1938779, 4552), (1938890, 8393),
  (1939039, 6377), (1940760, 5385), (1943352, 6824), (1943510, 69547), (1943667, 12395), (1943828, 14313),
  (1944441, 100712), (1946667, 6633), (1947943, 6156), (1948016, 55576), (1948713, 4906), (1948742, 11997),
  (1949027, 39113), (1949251, 55577), (1949288, 2), (1950106, 11465), (1950718, 46745), (1951807, 14776),
  (1953702, 5944), (1953791, 5866), (1954025, 5290), (1954334, 17096), (1955686, 5289), (1956159, 19576),
  (1956281, 10328), (1957230, 13256), (1959958, 7976), (1961780, 104796), (1962287, 6056), (1962342, 10890),
  (1962389, 62984), (1962480, 82137), (1963965, 24952), (1964310, 8072), (1964399, 4747), (1964560, 4748),
  (1965520, 11050), (1966209, 30089), (1967464, 4952), (1969261, 63064), (1970566, 26393), (1971713, 5864),
  (1973221, 53752), (1973613, 34188), (1974672, 43864), (1975295, 6712), (1977341, 74217), (1978358, 76169),
  (1978611, 10936), (1978644, 94507), (1978662, 10408), (1978951, 21464), (1980069, 4621), (1980990, 7580),
  (1982321, 5128), (1983418, 11272), (1983660, 11993), (1983982, 80536), (1984260, 45512), (1984671, 3),
  (1985683, 2), (1985804, 11513), (1986057, 50873), (1986189, 12633), (1986215, 24972), (1986520, 20168),
  (1986600, 127210), (1986827, 7628), (1988067, 90088), (1988280, 8697), (1988998, 2), (1989666, 38009),
  (1990014, 10424), (1990578, 8728), (1991091, 21706), (1993919, 4557), (1995242, 5291), (1995887, 105500),
  (1995950, 36056), (1998059, 6184), (1998722, 7626), (1999049, 30233), (1999525, 31448), (2000838, 2),
  (2003719, 8984), (2004145, 7352), (2004527, 35944), (2004816, 59992), (2005271, 38409), (2006308, 47052),
  (2006763, 17896), (2008009, 32793), (2008482, 37784), (2009109, 28905), (2009179, 26026), (2010250, 46569),
  (2010320, 5609), (2010341, 24971), (2010720, 4184), (2011391, 19016), (2011761, 18136), (2012007, 74584),
  (2012083, 12810), (2012868, 8989), (2013466, 6632), (2014225, 43530), (2015450, 8269), (2015874, 7531),
  (2016121, 15785), (2016458, 7289), (2016495, 4697), (2018118, 10378), (2019399, 28856), (2019974, 8733),
  (2020949, 13977), (2021880, 26648), (2022178, 47385), (2022181, 5610), (2022743, 75929), (2023156, 7864),
  (2023640, 18488), (2026318, 29528), (2027711, 2), (2028205, 9899), (2028437, 17224), (2028964, 75689),
  (2029225, 25741), (2029984, 98776), (2031143, 27596), (2032093, 25677), (2032254, 6859), (2032690, 5532),
  (2032891, 69657), (2033551, 105464), (2033665, 85864), (2033874, 71992), (2034461, 78329), (2035829, 12536),
  (2036632, 93752), (2036988, 35529), (2037571, 4554), (2038535, 26648), (2039235, 4), (2039334, 44504),
  (2039620, 2), (2039781, 55976), (2039994, 6632), (2040283, 27656), (2041567, 27688), (2041728, 4328),
  (2041816, 55688), (2045831, 6492), (2049484, 8937), (2049707, 71437), (2050342, 120970), (2050781, 13673),
  (2051613, 6056), (2051970, 7977), (2052234, 30093), (2052391, 66328), (2052442, 6472), (2052801, 4508)]

def input14 : List ℕ := evidence14.map Prod.fst

theorem checked14 : Covers input14 := ofRows (rows := evidence14) (by decide +kernel)



def evidence15 : List (ℕ × ℕ) := [
  (2054231, 10315), (2055963, 5529), (2056824, 15116), (2057377, 101708), (2057513, 26392), (2058009, 37192),
  (2059717, 105304), (2060011, 21416), (2060165, 8072), (2060810, 18731), (2062676, 23704), (2063292, 30233),
  (2063560, 12633), (2063696, 11192), (2066540, 25625), (2066761, 61928), (2067013, 6616), (2067200, 8153),
  (2068022, 92697), (2068118, 13977), (2069543, 7051), (2070988, 10315), (2071963, 19192), (2072660, 9992),
  (2073068, 47225), (2073437, 12536), (2074802, 3), (2075377, 17034), (2075902, 30348), (2076599, 3),
  (2077941, 6904), (2078898, 10218), (2079157, 10409), (2079205, 8105), (2079404, 121101), (2079987, 9036),
  (2080375, 6155), (2081222, 13355), (2081376, 112075), (2081599, 30905), (2082259, 32409), (2082953, 19021),
  (2083268, 66632), (2084155, 7256), (2084877, 82571), (2086004, 56216), (2086175, 5865), (2087005, 3),
  (2089178, 9373), (2089337, 10264), (2090564, 80489), (2090657, 4189), (2091045, 9848), (2091848, 17949),
  (2093567, 92744), (2094011, 15896), (2095350, 31112), (2095537, 6632), (2095712, 33944), (2099398, 13353),
  (2099435, 48968), (2100200, 71433), (2100633, 161757), (2100894, 4939), (2101367, 26072), (2101642, 9448),
  (2102404, 71145), (2102812, 68344), (2103064, 101768), (2103493, 96056), (2103574, 8939), (2103922, 4937),
  (2104568, 90570), (2107017, 31112), (2107178, 13673), (2109133, 102392), (2109258, 100621), (2109320, 42665),
  (2110020, 8988), (2111046, 28265), (2111083, 13593), (2111692, 8989), (2112388, 37784), (2112737, 5945),
  (2112822, 12424), (2114684, 88569), (2114882, 3), (2115194, 36107), (2115256, 34073), (2117178, 24328),
  (2117211, 97913), (2118134, 4509), (2118163, 4811), (2118959, 18667), (2119234, 9208), (2119257, 5276),
  (2119341, 46264), (2119847, 4940), (2120492, 4381), (2121067, 78152), (2122677, 5048), (2124796, 22024),
  (2125508, 52952), (2126358, 28649), (2126626, 8504), (2126974, 5133), (2128976, 9993), (2129333, 28267),
  (2130047, 55288), (2131033, 4376), (2131118, 16909), (2131764, 15896), (2132959, 10264), (2136951, 6905),
  (2137733, 40184), (2138433, 18346), (2141037, 15032), (2143677, 5384), (2143838, 39609), (2144326, 4169),
  (2145806, 20456), (2146133, 103352), (2147387, 20171), (2147434, 15016), (2148066, 15256), (2148083, 66905),
  (2148109, 79384), (2148344, 74056), (2148715, 13785), (2149007, 40472), (2149704, 4856), (2151900, 6872),
  (2152147, 10984), (2153764, 9208), (2154038, 4553), (2154940, 108296), (2154948, 2), (2155974, 70904),
  (2157433, 73448), (2158691, 39609), (2159414, 68316), (2159890, 13352), (2160260, 5468), (2161731, 37832),
  (2161856, 26649), (2162542, 8488), (2167316, 4904), (2169489, 12777), (2169776, 75497), (2170560, 31016),
  (2170880, 8266), (2171752, 4380), (2172053, 5673), (2173384, 4553), (2173707, 14969), (2174099, 10313),
  (2174510, 24540), (2176512, 11944), (2177476, 13864), (2178652, 33757), (2180332, 24089), (2180966, 8106),
  (2181098, 15261), (2181748, 5289), (2181905, 26504), (2182117, 33833), (2183225, 12344), (2183771, 2),
  (2184047, 9784), (2185557, 6876), (2185857, 11512), (2186338, 6859), (2186390, 31737), (2189462, 5130),
  (2190261, 5865), (2190892, 31576), (2192318, 26507), (2193100, 4171), (2194481, 5385), (2195263, 44216),
  (2195284, 48088), (2196194, 47624), (2197624, 5533), (2199993, 107529), (2201565, 82745), (2202112, 38409),
  (2202200, 34905), (2202483, 14072), (2202735, 24664), (2204473, 12537), (2204605, 4509), (2205591, 2)]

def input15 : List ℕ := evidence15.map Prod.fst

theorem checked15 : Covers input15 := ofRows (rows := evidence15) (by decide +kernel)



def evidence16 : List (ℕ × ℕ) := [
  (2205892, 46809), (2206768, 57417), (2207912, 79736), (2208243, 18474), (2208910, 26009), (2211051, 80889),
  (2211388, 18347), (2211536, 11672), (2212004, 7816), (2213372, 13928), (2214006, 7016), (2214656, 14985),
  (2216001, 5817), (2221065, 20248), (2222756, 5912), (2223653, 7016), (2224266, 33421), (2224926, 9496),
  (2226892, 22699), (2226898, 17768), (2228380, 74552), (2229139, 23336), (2229986, 4173), (2230147, 22216),
  (2230386, 53625), (2231460, 5418), (2232612, 4619), (2232916, 4170), (2233205, 85017), (2233301, 27660),
  (2234052, 4188), (2234151, 8825), (2234279, 4810), (2234848, 18858), (2234976, 10376), (2235027, 26013),
  (2235361, 10616), (2236297, 18140), (2236314, 5529), (2236369, 53224), (2238460, 17097), (2238577, 14219),
  (2238987, 49144), (2240513, 4746), (2240781, 6184), (2240968, 37833), (2242277, 32585), (2242739, 19288),
  (2242893, 26744), (2243509, 15595), (2243589, 41896), (2243696, 105017), (2243850, 5675), (2244377, 9739),
  (2245009, 13352), (2246072, 86393), (2246688, 12968), (2247534, 55288), (2249782, 4811), (2250292, 98154),
  (2250339, 13865), (2250344, 35945), (2250747, 6059), (2251410, 23032), (2251891, 6474), (2252429, 18488),
  (2252588, 8744), (2253823, 5916), (2253930, 4696), (2255503, 154317), (2255872, 5132), (2256548, 4808),
  (2256917, 16889), (2258839, 13576), (2259455, 6489), (2259943, 2), (2260867, 58456), (2261329, 11432),
  (2261340, 112264), (2262447, 22889), (2264738, 5417), (2265468, 83464), (2265630, 17128), (2268346, 43096),
  (2269880, 12809), (2270305, 4700), (2271045, 6), (2271713, 13352), (2272592, 14264), (2272886, 8488),
  (2273087, 21993), (2273429, 12569), (2273770, 21272), (2274155, 54328), (2274815, 156010), (2275039, 16138),
  (2275801, 67385), (2276300, 4189), (2277847, 112665), (2279020, 6904), (2281199, 20636), (2281261, 3),
  (2281601, 11677), (2282805, 51176), (2283361, 5611), (2284139, 19338), (2284168, 9611), (2284649, 53288),
  (2285840, 4748), (2286086, 100557), (2289745, 5388), (2290442, 29384), (2290974, 30776), (2291172, 31435),
  (2292418, 5608), (2292521, 22136), (2293382, 82026), (2293816, 6570), (2294388, 10936), (2294541, 17292),
  (2296499, 33117), (2298145, 21417), (2298788, 10378), (2299315, 10333), (2299729, 82952), (2299796, 4458),
  (2300646, 4170), (2300800, 24009), (2301548, 7821), (2301681, 28217), (2301933, 18731), (2302066, 26061),
  (2302347, 43869), (2304339, 4618), (2305571, 14411), (2306575, 5913), (2310077, 85788), (2310506, 73288),
  (2310807, 2), (2310927, 17291), (2311034, 11612), (2311405, 23768), (2311470, 38504), (2311983, 14891),
  (2312065, 4458), (2313209, 5816), (2313462, 74792), (2314403, 6904), (2314536, 7736), (2314601, 2),
  (2314700, 5177), (2315848, 4555), (2318290, 9833), (2320817, 8778), (2321007, 3), (2321140, 52170),
  (2321246, 10888), (2322427, 7769), (2324072, 17944), (2324410, 83417), (2325942, 10216), (2326082, 14264),
  (2326184, 13785), (2327574, 4749), (2328011, 43305), (2328165, 184139), (2328428, 6634), (2328505, 16216),
  (2328539, 7580), (2329023, 98025), (2329507, 4957), (2329946, 4749), (2330643, 41848), (2331417, 6057),
  (2331805, 24329), (2332267, 19529), (2332470, 2), (2333536, 72393), (2335494, 8105), (2336227, 6296),
  (2339087, 63705), (2339521, 16669), (2340660, 4504), (2341225, 4331), (2341430, 46328), (2342637, 22696),
  (2342849, 135372), (2343096, 11384), (2344555, 17624), (2346006, 5944), (2346836, 19340), (2346997, 7501)]

def input16 : List ℕ := evidence16.map Prod.fst

theorem checked16 : Covers input16 := ofRows (rows := evidence16) (by decide +kernel)



def evidence17 : List (ℕ × ℕ) := [
  (2348416, 6476), (2348621, 7528), (2350528, 11849), (2350715, 95177), (2351060, 20345), (2352105, 31577),
  (2353270, 10313), (2354740, 10332), (2354961, 13772), (2355262, 14936), (2356214, 43306), (2356625, 4458),
  (2360439, 4), (2360776, 6376), (2360878, 19288), (2361065, 4792), (2364035, 18808), (2364091, 14891),
  (2364919, 166796), (2365293, 45517), (2365550, 24541), (2366130, 20728), (2366822, 24009), (2368051, 4173),
  (2368293, 70088), (2368982, 4696), (2369474, 79784), (2370100, 5917), (2371145, 85529), (2371549, 4),
  (2372752, 4746), (2373070, 18346), (2373217, 90185), (2373639, 6186), (2374031, 11915), (2374614, 13097),
  (2374694, 14968), (2376580, 4024), (2379535, 6872), (2380521, 16024), (2381277, 25356), (2381496, 46236),
  (2381533, 18008), (2381629, 11849), (2381745, 24328), (2382208, 109771), (2386046, 5916), (2386241, 80296),
  (2387172, 63417), (2387627, 11946), (2387752, 49049), (2387851, 42088), (2390645, 6186), (2391048, 37770),
  (2392387, 25336), (2392416, 4381), (2393113, 13784), (2396079, 117112), (2396331, 95389), (2397190, 9707),
  (2397920, 11849), (2398872, 55593), (2399581, 4953), (2404010, 4857), (2404160, 21848), (2405587, 43529),
  (2405634, 54905), (2406518, 55576), (2407368, 7736), (2407772, 89578), (2409022, 12393), (2409781, 14984),
  (2410951, 10889), (2413114, 43448), (2413122, 107336), (2413348, 4189), (2413785, 8408), (2414661, 16025),
  (2414734, 18377), (2415116, 73816), (2415343, 25672), (2415567, 100888), (2416040, 5416), (2416165, 12637),
  (2417264, 11465), (2417704, 84713), (2418570, 10985), (2419420, 24536), (2419443, 5752), (2420275, 17034),
  (2420415, 2), (2421078, 7528), (2421669, 34857), (2422511, 6475), (2423106, 38969), (2423619, 40952),
  (2423722, 53512), (2423832, 36105), (2426042, 6057), (2426427, 4509), (2426889, 5225), (2427399, 33833),
  (2427462, 36536), (2428181, 10985), (2430150, 5387), (2430391, 25336), (2431257, 81545), (2431476, 53625),
  (2431949, 113769), (2433142, 30777), (2436273, 4569), (2436800, 49049), (2437222, 42777), (2439166, 18345),
  (2439239, 32056), (2440914, 13337), (2442209, 19533), (2446719, 70889), (2447331, 17437), (2447547, 8780),
  (2448428, 36188), (2448864, 18488), (2449575, 65369), (2449884, 2), (2450037, 9448), (2450242, 33113),
  (2450632, 12776), (2451111, 65289), (2452655, 4184), (2454389, 21256), (2455240, 36968), (2457063, 4811),
  (2457569, 30344), (2457738, 5048), (2458118, 8552), (2459849, 23659), (2460773, 4171), (2460799, 8728),
  (2460869, 24713), (2460923, 32153), (2461144, 71769), (2461547, 54348), (2462159, 11864), (2462640, 5144),
  (2463557, 5131), (2464569, 5144), (2464777, 22552), (2467091, 11913), (2468627, 6712), (2468672, 14024),
  (2469584, 76088), (2471058, 18248), (2471165, 15944), (2471641, 99368), (2473534, 23180), (2473585, 5416),
  (2474568, 5387), (2475062, 27113), (2475268, 57033), (2475543, 2), (2475554, 20344), (2476056, 36824),
  (2476339, 15992), (2476885, 2), (2477017, 6712), (2477472, 17228), (2480629, 5817), (2480980, 3),
  (2481204, 4024), (2481490, 7581), (2481692, 7821), (2482714, 2), (2482898, 23755), (2483213, 43336),
  (2483723, 23768), (2484820, 4812), (2485168, 34378), (2485355, 11049), (2485623, 7289), (2487097, 64809),
  (2489021, 3), (2489307, 9033), (2489568, 22859), (2490826, 58472), (2491738, 8776), (2492784, 7051),
  (2493337, 10328), (2493384, 29368), (2493528, 18969), (2494489, 83193), (2495496, 19531), (2495600, 56217)]

def input17 : List ℕ := evidence17.map Prod.fst

theorem checked17 : Covers input17 := ofRows (rows := evidence17) (by decide +kernel)



def evidence18 : List (ℕ × ℕ) := [
  (2495790, 68344), (2496835, 5944), (2497077, 29419), (2498405, 23176), (2499952, 35272), (2501000, 8312),
  (2501125, 91864), (2502602, 6475), (2503673, 30665), (2504268, 7929), (2507370, 56313), (2509665, 6154),
  (2509829, 20873), (2509951, 28856), (2511722, 13931), (2511803, 11420), (2512359, 43145), (2514626, 4457),
  (2514790, 184332), (2515879, 6476), (2515994, 43192), (2516082, 6058), (2516847, 96952), (2517595, 34264),
  (2518700, 39449), (2523308, 25673), (2523601, 23624), (2526223, 7624), (2526704, 11769), (2528713, 10892),
  (2529028, 28857), (2529226, 6857), (2529343, 2), (2530822, 24185), (2531147, 9610), (2531807, 5416),
  (2532351, 4456), (2532819, 13597), (2533325, 33033), (2533414, 13336), (2533835, 18969), (2534264, 7434),
  (2535536, 58264), (2535816, 9834), (2537197, 100312), (2537363, 28216), (2538440, 6860), (2540018, 35864),
  (2540172, 23768), (2540678, 6059), (2540835, 42776), (2541030, 5048), (2541290, 11512), (2541502, 14411),
  (2543999, 33931), (2545140, 8104), (2545455, 15784), (2548847, 5753), (2549246, 60394), (2549841, 33033),
  (2551479, 51176), (2552352, 74489), (2552547, 46745), (2553423, 3), (2553470, 34904), (2554757, 60233),
  (2554911, 15832), (2556491, 69705), (2557126, 13545), (2557508, 9448), (2559333, 15977), (2559692, 31048),
  (2561996, 8393), (2563220, 6186), (2564669, 4907), (2566879, 21708), (2567323, 5385), (2567495, 32456),
  (2570638, 9707), (2571301, 14584), (2571363, 84104), (2573259, 38648), (2574367, 4074), (2574392, 10888),
  (2575279, 18473), (2576824, 46456), (2577440, 10409), (2578067, 89288), (2578254, 4697), (2578392, 12776),
  (2578730, 9740), (2579174, 46890), (2579866, 54621), (2579969, 64075), (2580141, 106648), (2580487, 4808),
  (2581212, 67736), (2582606, 15017), (2583677, 5130), (2583875, 161994), (2584215, 46812), (2584920, 35705),
  (2585723, 5291), (2585921, 7048), (2586995, 64984), (2587130, 4810), (2589902, 8413), (2593250, 5226),
  (2593888, 35177), (2595549, 8312), (2596410, 14776), (2596909, 36395), (2597122, 24952), (2597844, 44025),
  (2598248, 8170), (2598516, 4), (2599439, 6872), (2600419, 109065), (2600535, 8505), (2601529, 8313),
  (2602366, 19017), (2602442, 6476), (2602974, 4330), (2603190, 117784), (2603879, 8168), (2604066, 12637),
  (2604261, 44216), (2604924, 8777), (2605111, 33832), (2605372, 6632), (2605915, 52409), (2606446, 14984),
  (2606783, 51112), (2607033, 13785), (2607477, 13931), (2607766, 2), (2609072, 26008), (2609721, 25305),
  (2610608, 6058), (2611716, 21848), (2611840, 23755), (2614300, 5225), (2617552, 5128), (2617904, 5291),
  (2618249, 4573), (2618796, 4811), (2618954, 20729), (2620615, 70090), (2620790, 20316), (2621062, 4381),
  (2623327, 10379), (2623610, 6632), (2624505, 4905), (2624695, 11192), (2626367, 74264), (2627144, 46408),
  (2628234, 4170), (2629645, 4508), (2631291, 13304), (2631351, 5945), (2632095, 14889), (2632248, 5388),
  (2632380, 64888), (2633711, 135851), (2635388, 5416), (2635805, 38265), (2636714, 17037), (2637297, 48296),
  (2639094, 118265), (2639406, 23416), (2639843, 6187), (2640157, 4621), (2640675, 12776), (2641228, 18857),
  (2641496, 12344), (2641896, 7625), (2641933, 7049), (2642208, 38349), (2642248, 12969), (2642684, 10233),
  (2643058, 12088), (2643553, 52425), (2644653, 8875), (2644738, 40792), (2645016, 4856), (2645508, 10568),
  (2646171, 10461), (2646486, 21497), (2646707, 17037), (2649192, 14985), (2649694, 11049), (2649728, 69353)]

def input18 : List ℕ := evidence18.map Prod.fst

theorem checked18 : Covers input18 := ofRows (rows := evidence18) (by decide +kernel)



def evidence19 : List (ℕ × ℕ) := [
  (2649805, 3), (2651436, 4504), (2651646, 5227), (2652507, 82957), (2652983, 7434), (2653035, 29144),
  (2653380, 69176), (2654080, 12345), (2654858, 23225), (2655117, 29864), (2655198, 121096), (2656188, 9544),
  (2656321, 21256), (2656808, 8171), (2657718, 5673), (2658905, 13581), (2659631, 3), (2660299, 38392),
  (2662543, 27656), (2664259, 24968), (2665887, 5225), (2666414, 69016), (2666804, 4172), (2667247, 15113),
  (2667353, 9736), (2668050, 16217), (2668292, 7016), (2669308, 15900), (2669422, 6905), (2670125, 7049),
  (2670785, 14936), (2671170, 32587), (2671310, 6057), (2671357, 8267), (2671482, 6377), (2671918, 8552),
  (2671926, 6713), (2672168, 59853), (2673286, 10216), (2674217, 7737), (2674565, 79434), (2675083, 25832),
  (2675270, 2), (2675335, 6856), (2675585, 64088), (2675871, 98584), (2677041, 9451), (2677140, 4812),
  (2678195, 16137), (2678302, 56217), (2680813, 10985), (2681206, 4184), (2683354, 4328), (2684113, 79064),
  (2684136, 4331), (2685441, 5129), (2686478, 31112), (2686929, 76265), (2687006, 84104), (2687417, 11273),
  (2687732, 25737), (2688595, 10889), (2689372, 12872), (2689398, 12185), (2690303, 7019), (2690894, 62025),
  (2691021, 7064), (2691307, 4568), (2691374, 96905), (2691642, 27691), (2693072, 5913), (2693210, 3),
  (2694585, 66824), (2695194, 33849), (2696829, 9305), (2700742, 55289), (2701218, 3), (2701387, 22745),
  (2702318, 24665), (2704159, 4696), (2705703, 11416), (2706088, 4329), (2707052, 12968), (2707346, 2),
  (2707422, 6492), (2707507, 8313), (2709088, 44728), (2709590, 5465), (2709718, 21514), (2711009, 39449),
  (2711460, 37096), (2712673, 7051), (2713982, 7019), (2714169, 115832), (2714631, 19049), (2715149, 58952),
  (2715464, 4552), (2718357, 12637), (2718812, 15453), (2719153, 13981), (2721961, 14025), (2722548, 9848),
  (2723131, 53624), (2725081, 17656), (2725335, 56456), (2726038, 2), (2727205, 101097), (2727296, 3),
  (2727410, 10568), (2728481, 7096), (2730611, 14648), (2731256, 25336), (2731594, 36728), (2732650, 4381),
  (2733258, 19145), (2733988, 70552), (2734431, 7528), (2735400, 40797), (2735549, 20729), (2736456, 123737),
  (2736671, 116297), (2737805, 32057), (2737870, 9304), (2737878, 95513), (2738666, 35529), (2738970, 4553),
  (2740584, 21469), (2741230, 35853), (2741783, 4456), (2743921, 17145), (2744126, 8312), (2744669, 19113),
  (2748860, 4505), (2749425, 102251), (2749450, 32745), (2751045, 15977), (2751518, 4621), (2751635, 7289),
  (2751668, 21068), (2752082, 101704), (2752456, 14313), (2753777, 70088), (2753909, 6092), (2754099, 13577),
  (2754661, 22669), (2755298, 2), (2755431, 6092), (2755966, 6571), (2757058, 21273), (2757729, 16088),
  (2758712, 30232), (2759148, 6827), (2759468, 17912), (2759676, 22696), (2759710, 4744), (2760222, 102584),
  (2760667, 11576), (2760755, 4810), (2762060, 2), (2764164, 69512), (2765206, 6493), (2767461, 23272),
  (2767552, 27737), (2767937, 2), (2769093, 4812), (2769247, 27736), (2769847, 7256), (2770929, 32409),
  (2771156, 102472), (2771563, 74792), (2771618, 19193), (2772003, 7581), (2772312, 4700), (2772635, 16665),
  (2772833, 85256), (2774691, 6090), (2775154, 68011), (2775318, 27657), (2775677, 18969), (2775703, 3),
  (2776953, 6152), (2777679, 14027), (2778142, 10890), (2778240, 23757), (2779480, 5224), (2779774, 123416),
  (2780880, 5817), (2782447, 6058), (2782699, 21592), (2782923, 5945), (2783557, 4072), (2784005, 81066)]

def input19 : List ℕ := evidence19.map Prod.fst

theorem checked19 : Covers input19 := ofRows (rows := evidence19) (by decide +kernel)



def evidence20 : List (ℕ × ℕ) := [
  (2784654, 123548), (2784870, 20409), (2785640, 45737), (2786399, 3), (2789017, 55816), (2789493, 10216),
  (2789927, 5144), (2790128, 5608), (2791100, 11624), (2792031, 55592), (2792057, 11912), (2792584, 7049),
  (2792618, 75497), (2792709, 42189), (2794355, 7576), (2794480, 45944), (2795236, 6379), (2797641, 10333),
  (2797758, 80296), (2797883, 89945), (2798591, 11625), (2798716, 12392), (2799937, 18664), (2800289, 11464),
  (2800663, 10616), (2800850, 34088), (2801362, 8553), (2805187, 11467), (2805751, 5418), (2806107, 9897),
  (2806312, 45256), (2807196, 32587), (2807522, 13592), (2808193, 102328), (2808281, 58025), (2808369, 5417),
  (2808678, 10570), (2808754, 14024), (2808908, 126472), (2809924, 3), (2811190, 22744), (2811981, 2),
  (2812477, 9032), (2812597, 15976), (2813650, 43336), (2814123, 100893), (2814633, 19049), (2815750, 4700),
  (2816492, 6008), (2817038, 34985), (2817085, 4556), (2817906, 37833), (2818104, 40792), (2819175, 5865),
  (2819997, 21832), (2820634, 21930), (2820946, 44553), (2823205, 2), (2823264, 31288), (2823286, 3),
  (2823527, 17129), (2824162, 16553), (2825097, 11274), (2826112, 8778), (2826150, 17226), (2828746, 97688),
  (2829746, 28648), (2830264, 9501), (2831722, 5144), (2832419, 28312), (2833563, 48233), (2834583, 36392),
  (2835976, 4953), (2836218, 51608), (2836314, 13259), (2837762, 22553), (2838150, 107704), (2838454, 10936),
  (2840901, 5917), (2841139, 20168), (2841564, 4508), (2842177, 7928), (2844153, 12472), (2844259, 17656),
  (2845092, 28937), (2846511, 5144), (2846925, 6), (2847834, 37148), (2848458, 29096), (2848744, 53609),
  (2849121, 161290), (2849576, 8824), (2850796, 2), (2850962, 7816), (2852325, 33117), (2853198, 6377),
  (2853518, 146061), (2853580, 5817), (2853716, 21929), (2853979, 104824), (2854387, 8169), (2854889, 15977),
  (2856201, 88744), (2856924, 8171), (2857320, 11944), (2857972, 3), (2859355, 6379), (2860286, 33034),
  (2861896, 98408), (2863219, 118937), (2863593, 8490), (2864243, 6474), (2864381, 4), (2865203, 11624),
  (2866152, 57757), (2866300, 2), (2866784, 8156), (2867407, 33032), (2867730, 5144), (2868569, 4074),
  (2868577, 45352), (2869090, 67736), (2869475, 15209), (2869823, 6632), (2870299, 4168), (2870431, 9897),
  (2870436, 20877), (2871234, 100620), (2871388, 5128), (2871510, 25528), (2873325, 18249), (2874974, 21928),
  (2875569, 21704), (2878627, 46808), (2880673, 21496), (2884203, 4952), (2885106, 4505), (2885696, 31048),
  (2886359, 45224), (2886957, 7737), (2887537, 7581), (2889385, 15897), (2889560, 8104), (2889590, 4700),
  (2890456, 128553), (2892178, 46952), (2892718, 7928), (2892890, 7019), (2893275, 16668), (2893844, 4456),
  (2895098, 4), (2895233, 5673), (2895310, 7018), (2895358, 84233), (2897191, 5272), (2897664, 8104),
  (2898976, 3), (2900440, 14296), (2900747, 9992), (2900861, 39112), (2904333, 7261), (2906218, 51416),
  (2906493, 22424), (2907292, 6570), (2907513, 68792), (2908734, 8072), (2910091, 11192), (2911080, 12971),
  (2911576, 124552), (2912089, 4573), (2912947, 11608), (2914868, 5867), (2915344, 16217), (2915367, 36395),
  (2917691, 2), (2918050, 12536), (2919803, 13305), (2920419, 23512), (2921215, 5608), (2922946, 66328),
  (2923144, 6905), (2926378, 18717), (2927020, 7257), (2927213, 22664), (2927400, 34072), (2929990, 8156),
  (2930463, 45112), (2930496, 74792), (2930704, 9448), (2932919, 10312), (2933245, 2), (2933296, 4328)]

def input20 : List ℕ := evidence20.map Prod.fst

theorem checked20 : Covers input20 := ofRows (rows := evidence20) (by decide +kernel)

end Survivor9C0D

namespace Survivor9C0D

def evidence21 : List (ℕ × ℕ) := [
  (2933773, 40908), (2933942, 36189), (2934319, 73208), (2935761, 14985), (2936274, 7737), (2936871, 4189),
  (2937223, 6584), (2937634, 14985), (2937972, 12248), (2938855, 12968), (2941187, 83673), (2941221, 4),
  (2941612, 34264), (2942618, 100556), (2943377, 25833), (2944487, 10317), (2945862, 15837), (2946148, 9373),
  (2946408, 3), (2946731, 8312), (2946765, 4073), (2946837, 5), (2947766, 5133), (2951674, 4952),
  (2951795, 33833), (2951897, 8408), (2951967, 16652), (2952217, 10376), (2953277, 13930), (2954450, 17096),
  (2954611, 33017), (2955087, 12253), (2955274, 9609), (2955605, 12813), (2955708, 6186), (2956858, 115497),
  (2957152, 8408), (2958116, 91768), (2960225, 9225), (2961655, 4905), (2962032, 110393), (2963425, 13672),
  (2964717, 61928), (2965134, 13672), (2967027, 8874), (2968079, 19817), (2969626, 10379), (2971602, 6),
  (2973051, 123784), (2974675, 109773), (2976179, 7576), (2976358, 25835), (2976439, 78136), (2977978, 56632),
  (2978147, 96776), (2979116, 28744), (2980442, 119181), (2980593, 4749), (2980794, 117928), (2981568, 4957),
  (2983809, 51592), (2984707, 4024), (2984769, 40696), (2988190, 7052), (2989056, 38296), (2989569, 26408),
  (2991453, 8490), (2992283, 40953), (2992374, 9738), (2993723, 15465), (2995062, 20024), (2995281, 11865),
  (2997680, 5611), (2998032, 12424), (2998174, 4073), (2998879, 11624), (3000639, 14073), (3000741, 37384),
  (3001061, 4744), (3001152, 14888), (3001313, 5272), (3003271, 5752), (3003294, 32729), (3003418, 99832),
  (3003455, 4169), (3003609, 122312), (3004815, 5048), (3005849, 14408), (3006278, 3), (3006286, 61113),
  (3006707, 13770), (3006869, 39449), (3007056, 22856), (3007540, 16668), (3008577, 58475), (3008691, 8268),
  (3008705, 17657), (3009380, 12392), (3009640, 7433), (3009695, 129737), (3009937, 32413), (3013281, 4556),
  (3014939, 57944), (3015075, 8825), (3015324, 33832), (3015896, 4552), (3017549, 5144), (3017791, 18859),
  (3018143, 4700), (3018727, 108953), (3018979, 11673), (3019404, 91064), (3019525, 51421), (3020251, 66904),
  (3020376, 4572), (3020560, 92024), (3021000, 50937), (3021421, 11849), (3021634, 10572), (3021923, 27752),
  (3024094, 45176), (3024149, 68586), (3024816, 4169), (3025935, 43050), (3026125, 11608), (3026933, 36488),
  (3027596, 4696), (3029023, 53384), (3029029, 12345), (3029213, 14072), (3029887, 6488), (3030269, 15018),
  (3030321, 188395), (3031548, 11613), (3032326, 4173), (3032692, 6), (3033214, 46408), (3033418, 12344),
  (3035263, 7352), (3036015, 103144), (3038654, 9612), (3039164, 3), (3039957, 25673), (3040895, 4555),
  (3041251, 12537), (3043703, 4811), (3043898, 10381), (3046743, 72473), (3046802, 9037), (3047146, 26776),
  (3047536, 13256), (3048276, 126873), (3049475, 4940), (3049636, 24184), (3049967, 7352), (3050325, 5130),
  (3050656, 10424), (3050817, 113384), (3052067, 6153), (3052200, 54616), (3053750, 7260), (3053900, 50216),
  (3055005, 16505), (3055510, 6297), (3055580, 5916), (3056742, 6), (3059331, 37260), (3062111, 85017),
  (3062425, 11945), (3062616, 39273), (3062958, 3), (3063471, 59148), (3063669, 123736), (3064355, 2),
  (3064383, 36136), (3064542, 123688), (3064607, 9784), (3065080, 22313), (3065769, 3), (3066598, 18381),
  (3066679, 12429), (3067599, 10408), (3067911, 14072), (3069367, 5291), (3069594, 121817), (3070251, 64424),
  (3070291, 19384), (3070818, 48713), (3072373, 6377), (3072659, 50536), (3072799, 18376), (3073073, 13773)]

def input21 : List ℕ := evidence21.map Prod.fst

theorem checked21 : Covers input21 := ofRows (rows := evidence21) (by decide +kernel)



def evidence22 : List (ℕ × ℕ) := [
  (3073793, 69976), (3074580, 57977), (3074654, 9035), (3076637, 22315), (3078595, 4377), (3079157, 37832),
  (3080381, 25501), (3080924, 110105), (3081312, 79385), (3081349, 17033), (3081635, 179530), (3081830, 41864),
  (3082406, 19384), (3083293, 113944), (3084664, 6296), (3085038, 96328), (3086395, 68649), (3087744, 5288),
  (3088243, 90569), (3088558, 48733), (3088719, 4), (3090241, 60665), (3090461, 13258), (3091161, 4856),
  (3092723, 68776), (3093303, 9736), (3093402, 60328), (3093930, 10616), (3094117, 37834), (3097372, 63593),
  (3097640, 45213), (3099247, 7096), (3099712, 45544), (3100016, 14216), (3102432, 15309), (3102825, 4572),
  (3104098, 8268), (3104878, 9737), (3104948, 11624), (3106535, 8554), (3106646, 29752), (3107024, 118237),
  (3108402, 78137), (3109719, 50632), (3109813, 6297), (3109876, 14776), (3110929, 64888), (3111423, 6472),
  (3111771, 4808), (3111937, 5469), (3112340, 29576), (3112853, 5917), (3113191, 48632), (3114100, 16653),
  (3114496, 48057), (3114675, 31048), (3115728, 62344), (3115780, 123608), (3116344, 109769), (3116766, 7977),
  (3117228, 7256), (3117392, 5864), (3117712, 8490), (3118112, 72728), (3118503, 8488), (3118958, 16505),
  (3119009, 86697), (3119160, 45261), (3121030, 10233), (3121389, 11273), (3121610, 14941), (3123442, 108952),
  (3124487, 6476), (3126776, 60824), (3127033, 4957), (3127527, 4329), (3127824, 84249), (3128374, 21832),
  (3129397, 5387), (3129592, 19144), (3130530, 65177), (3131040, 63065), (3131487, 7576), (3133497, 8313),
  (3133947, 55672), (3135121, 17432), (3135426, 20748), (3135741, 16025), (3135990, 59337), (3138517, 10571),
  (3141416, 102825), (3141453, 133592), (3142246, 84776), (3145300, 114728), (3145329, 4377), (3146091, 99609),
  (3146785, 106136), (3147063, 8395), (3147225, 9496), (3147258, 8312), (3147386, 8824), (3147581, 132584),
  (3147771, 9784), (3147833, 45993), (3148857, 16714), (3148992, 5672), (3151437, 4808), (3151475, 29416),
  (3151848, 12425), (3152996, 5224), (3153194, 18376), (3153608, 94315), (3155878, 11993), (3156541, 16906),
  (3156597, 7068), (3157807, 12633), (3158158, 99032), (3159439, 5674), (3160175, 9704), (3161785, 35176),
  (3166618, 5611), (3166779, 85208), (3167421, 2), (3167523, 30826), (3168267, 32153), (3169262, 94648),
  (3169415, 5912), (3169925, 54092), (3169962, 6905), (3170247, 9785), (3170897, 73768), (3171696, 19021),
  (3172062, 42248), (3172843, 8397), (3172946, 4620), (3173375, 93752), (3173662, 17098), (3174285, 57944),
  (3175263, 17433), (3175356, 103624), (3176745, 11048), (3176826, 10571), (3177039, 8397), (3178388, 22028),
  (3179997, 60824), (3181006, 14777), (3181805, 39737), (3182655, 113195), (3183448, 23272), (3184519, 7576),
  (3184816, 24393), (3185556, 39019), (3186818, 37785), (3187005, 16792), (3187613, 37257), (3188089, 58648),
  (3188211, 19336), (3190920, 18346), (3190982, 36777), (3191276, 6488), (3192717, 10264), (3192772, 25497),
  (3193110, 48088), (3193484, 5048), (3193575, 44008), (3193601, 4553), (3193762, 65289), (3193957, 93592),
  (3194986, 51853), (3196130, 96056), (3197428, 69033), (3198258, 87836), (3198650, 9608), (3199347, 14648),
  (3199581, 9304), (3200145, 8077), (3200732, 2), (3201315, 9612), (3201341, 43594), (3202287, 20632),
  (3202735, 18345), (3202885, 58473), (3203072, 11050), (3204043, 10316), (3205517, 2), (3206115, 8412),
  (3207911, 70425), (3207971, 43449), (3208158, 4), (3209209, 12636), (3210181, 77513), (3210413, 37833)]

def input22 : List ℕ := evidence22.map Prod.fst

theorem checked22 : Covers input22 := ofRows (rows := evidence22) (by decide +kernel)



def evidence23 : List (ℕ × ℕ) := [
  (3210665, 15307), (3211912, 7736), (3212575, 112073), (3215072, 14026), (3215110, 68649), (3215212, 33609),
  (3216822, 15946), (3218043, 2), (3218967, 30813), (3219088, 40904), (3219279, 5864), (3219564, 43818),
  (3219785, 10891), (3221353, 12632), (3221519, 121193), (3224078, 4), (3225427, 10568), (3225934, 12184),
  (3226325, 30809), (3227682, 75352), (3227770, 15309), (3228045, 163532), (3228306, 5611), (3228727, 4171),
  (3228943, 2), (3230700, 6713), (3231686, 54328), (3232416, 18856), (3233230, 6617), (3234894, 118937),
  (3235372, 25337), (3236769, 55064), (3238965, 13259), (3239316, 95513), (3239959, 3), (3240013, 58666),
  (3240729, 13099), (3241098, 5912), (3241758, 4189), (3242067, 104057), (3242510, 48729), (3243203, 4809),
  (3243713, 6570), (3245778, 5608), (3246870, 75018), (3247325, 5273), (3248703, 132426), (3248788, 2),
  (3249459, 8733), (3249909, 15452), (3251420, 6872), (3251945, 4328), (3252018, 35865), (3253066, 7352),
  (3254160, 39945), (3254295, 10461), (3254431, 29416), (3255333, 117704), (3257126, 29912), (3258120, 4618),
  (3260033, 7624), (3261269, 35945), (3261724, 18009), (3264363, 4), (3265397, 4184), (3265720, 6858),
  (3265889, 8106), (3266391, 4), (3266692, 97628), (3266986, 4509), (3267113, 8248), (3268554, 13576),
  (3268559, 6376), (3269978, 18297), (3270256, 42185), (3270857, 82169), (3270964, 8267), (3271023, 33944),
  (3271551, 9451), (3274656, 12088), (3275118, 6296), (3275132, 78633), (3276221, 65896), (3276544, 32458),
  (3279859, 6008), (3280680, 15211), (3281117, 5675), (3282323, 7529), (3283306, 11851), (3284185, 22856),
  (3285363, 46328), (3285740, 130552), (3286012, 14985), (3286400, 39453), (3287273, 22860), (3287581, 45544),
  (3287820, 25096), (3289744, 57017), (3290217, 19016), (3290284, 4377), (3290786, 14312), (3292175, 3),
  (3292523, 12971), (3293132, 18666), (3293909, 5272), (3294793, 6296), (3295563, 3), (3296659, 4505),
  (3296660, 6856), (3297110, 5130), (3298269, 24873), (3298864, 30155), (3299244, 104872), (3302148, 4621),
  (3303183, 27112), (3303766, 5945), (3304364, 33848), (3304936, 15465), (3305409, 16668), (3305822, 11946),
  (3307267, 6489), (3307484, 11433), (3307769, 23275), (3309005, 6824), (3310395, 66184), (3310897, 21177),
  (3311173, 18859), (3311532, 71993), (3312852, 7864), (3313266, 4749), (3315275, 2), (3315793, 132537),
  (3315980, 14985), (3316757, 6617), (3317582, 22808), (3318011, 17436), (3318091, 95672), (3319012, 5227),
  (3319958, 125288), (3320060, 35864), (3320408, 7260), (3321953, 28380), (3322576, 5), (3323757, 48809),
  (3323877, 21992), (3324038, 88664), (3325359, 13788), (3325402, 83417), (3328024, 6713), (3328509, 7019),
  (3328889, 32792), (3329025, 3), (3329121, 4377), (3329869, 32632), (3330184, 84236), (3331258, 7818),
  (3332054, 5133), (3334445, 8778), (3334888, 11865), (3336655, 7736), (3336715, 120248), (3336975, 6),
  (3337162, 42780), (3337290, 15208), (3338288, 4331), (3339333, 48297), (3341166, 4809), (3341679, 45514),
  (3342266, 27657), (3344070, 69849), (3344565, 10329), (3346031, 8157), (3346592, 101133), (3347102, 66376),
  (3347612, 63033), (3349712, 10936), (3349882, 6858), (3350256, 5131), (3350482, 50297), (3353859, 36057),
  (3353896, 4744), (3355378, 30812), (3355539, 5609), (3356262, 34904), (3357226, 7097), (3357273, 72008),
  (3357302, 39225), (3357996, 61192), (3358033, 12905), (3358131, 143818), (3358568, 6826), (3358605, 44008)]

def input23 : List ℕ := evidence23.map Prod.fst

theorem checked23 : Covers input23 := ofRows (rows := evidence23) (by decide +kernel)



def evidence24 : List (ℕ × ℕ) := [
  (3358722, 26888), (3358880, 43048), (3359738, 138873), (3360430, 4811), (3360815, 50585), (3361200, 2),
  (3361501, 100025), (3362751, 7018), (3362968, 16313), (3363155, 34701), (3363605, 92025), (3363771, 13768),
  (3365065, 4376), (3365864, 2), (3366374, 2), (3367481, 4616), (3368467, 7256), (3368578, 87272),
  (3369142, 13980), (3369975, 8552), (3371386, 143372), (3371867, 75466), (3372267, 11992), (3372904, 5385),
  (3374452, 40072), (3374511, 7581), (3374693, 4188), (3374704, 4184), (3374880, 60616), (3375089, 23769),
  (3375452, 97576), (3375526, 20729), (3375874, 101272), (3376971, 50152), (3377642, 5389), (3379589, 128008),
  (3379974, 4936), (3380634, 32013), (3381422, 7629), (3381430, 11576), (3381898, 73624), (3383343, 5384),
  (3383949, 4328), (3384329, 101097), (3384579, 25097), (3384685, 4747), (3386658, 91289), (3387057, 4747),
  (3387304, 6089), (3387618, 139449), (3390270, 76952), (3390273, 32221), (3391715, 4616), (3392228, 22552),
  (3392756, 7435), (3393299, 34905), (3393577, 20344), (3394090, 6301), (3395212, 7052), (3395319, 3),
  (3395884, 4072), (3396547, 43048), (3397350, 32153), (3399190, 5048), (3399828, 31256), (3400394, 36107),
  (3403496, 30378), (3404859, 26652), (3404984, 38347), (3406021, 5145), (3406902, 34700), (3407066, 131048),
  (3408265, 10232), (3409619, 4173), (3410202, 30345), (3410253, 26589), (3411866, 4380), (3413704, 4328),
  (3415009, 4459), (3415739, 30377), (3416879, 5128), (3417542, 7097), (3417663, 5468), (3418103, 73821),
  (3418496, 22409), (3419845, 8747), (3420534, 109784), (3421184, 5866), (3426148, 16217), (3426756, 4696),
  (3427421, 8393), (3428443, 6712), (3428971, 57897), (3429506, 4459), (3429543, 5912), (3429701, 9224),
  (3432128, 5385), (3432476, 4938), (3434065, 14313), (3434207, 33613), (3434644, 6), (3434714, 37304),
  (3435502, 26585), (3435681, 8937), (3435898, 4024), (3437250, 12957), (3438094, 4552), (3438256, 39224),
  (3439114, 7737), (3439982, 43816), (3441350, 4505), (3441435, 87128), (3441596, 9833), (3441771, 15897),
  (3441786, 61624), (3442821, 20393), (3443297, 18717), (3443690, 62312), (3444914, 2), (3446391, 3),
  (3447946, 11946), (3448742, 64424), (3449178, 33737), (3449464, 7261), (3449927, 91144), (3450450, 4557),
  (3450697, 5131), (3452379, 2), (3452530, 45993), (3452753, 110248), (3453590, 33417), (3453637, 27592),
  (3453926, 6826), (3454360, 5276), (3454521, 8553), (3456302, 4552), (3456919, 6856), (3457267, 34712),
  (3457517, 51784), (3457696, 43544), (3458444, 5817), (3458562, 123416), (3458616, 24713), (3458627, 34187),
  (3459412, 73673), (3459596, 49689), (3460790, 4376), (3463068, 38408), (3463288, 28664), (3463408, 56011),
  (3463782, 53529), (3463988, 6861), (3465308, 12429), (3467555, 25353), (3467592, 7257), (3470173, 75369),
  (3470225, 2), (3470547, 14409), (3472201, 5608), (3472256, 6827), (3472315, 4505), (3472516, 72473),
  (3473914, 13596), (3474375, 4936), (3476007, 113384), (3477866, 11273), (3479611, 11913), (3480059, 7352),
  (3481294, 19147), (3481343, 27688), (3483795, 33227), (3484785, 16425), (3484918, 77512), (3485771, 4569),
  (3487344, 12952), (3488041, 5816), (3489252, 64744), (3490336, 19336), (3490953, 25770), (3491763, 33016),
  (3492767, 5528), (3492786, 51033), (3493630, 14265), (3494670, 103530), (3495100, 121928), (3496090, 5389),
  (3497200, 7064), (3497960, 27464), (3498649, 3), (3500226, 22312), (3500742, 15261), (3502712, 2)]

def input24 : List ℕ := evidence24.map Prod.fst

theorem checked24 : Covers input24 := ofRows (rows := evidence24) (by decide +kernel)



def evidence25 : List (ℕ × ℕ) := [
  (3503108, 6), (3503966, 6872), (3505213, 25101), (3505759, 2), (3506800, 10568), (3510434, 21832),
  (3510587, 55688), (3510874, 7819), (3511097, 9036), (3511211, 2), (3512623, 6056), (3513081, 69657),
  (3513694, 8872), (3513843, 8747), (3515211, 176988), (3515670, 116505), (3515787, 43352), (3516147, 11624),
  (3516924, 4616), (3517187, 5048), (3517434, 5533), (3519215, 4697), (3521009, 18152), (3521037, 4701),
  (3521378, 6058), (3522802, 6376), (3523270, 20344), (3524199, 28664), (3524323, 4792), (3524726, 28232),
  (3525610, 10889), (3525683, 4555), (3531671, 11677), (3532734, 80537), (3533541, 4376), (3534230, 6153),
  (3534638, 51928), (3537014, 22696), (3537303, 4953), (3537765, 36488), (3538462, 6824), (3538587, 43144),
  (3539258, 59338), (3540672, 59144), (3540771, 12952), (3541608, 57032), (3541769, 29752), (3543291, 6477),
  (3543514, 17433), (3543907, 50488), (3544494, 127928), (3545539, 119384), (3546931, 9785), (3547115, 10984),
  (3548101, 4330), (3548438, 104824), (3548790, 22217), (3552560, 117112), (3553652, 55673), (3553734, 6877),
  (3553924, 2), (3554210, 24536), (3555578, 49768), (3556436, 4936), (3558474, 10217), (3558646, 15017),
  (3558987, 61355), (3559696, 72872), (3561430, 92408), (3561605, 9610), (3562951, 33224), (3563523, 15784),
  (3564103, 45931), (3564158, 7580), (3564337, 5419), (3566262, 8392), (3566615, 6856), (3567223, 103352),
  (3567567, 141657), (3570816, 80797), (3570933, 6584), (3571209, 19048), (3571615, 99466), (3571813, 55977),
  (3572221, 29096), (3572397, 21417), (3572488, 16136), (3572697, 10316), (3572896, 54329), (3572943, 67385),
  (3573185, 5130), (3573819, 18665), (3573955, 12779), (3574069, 24632), (3575689, 8074), (3576885, 89049),
  (3577325, 36828), (3577941, 37768), (3581256, 8728), (3581685, 5533), (3581937, 39757), (3583492, 17229),
  (3583653, 32152), (3584053, 7624), (3585249, 5133), (3585340, 7772), (3585402, 21369), (3585535, 9544),
  (3585655, 5418), (3587504, 6093), (3588405, 13770), (3589105, 2), (3589901, 27128), (3590015, 51592),
  (3590891, 11465), (3591434, 21464), (3591885, 75736), (3595259, 93752), (3596318, 24668), (3597220, 2),
  (3597883, 18296), (3599937, 91064), (3600275, 4376), (3600296, 40696), (3600413, 15113), (3601741, 5048),
  (3601847, 55257), (3603369, 3), (3604440, 22424), (3604601, 2), (3605462, 18136), (3605511, 16664),
  (3606496, 8312), (3606930, 49304), (3607601, 21368), (3608587, 12088), (3608777, 6), (3608847, 112664),
  (3611083, 26025), (3611109, 58573), (3611270, 3), (3612268, 19049), (3613152, 57704), (3613764, 5130),
  (3613925, 10328), (3614593, 20938), (3614614, 4568), (3614707, 56153), (3614809, 105752), (3614933, 133976),
  (3615524, 46617), (3615719, 62984), (3616753, 89417), (3617614, 50155), (3617926, 36381), (3618909, 14968),
  (3620368, 97144), (3620386, 19064), (3620643, 2), (3620866, 26969), (3621083, 7529), (3621329, 15787),
  (3625981, 3), (3627998, 4810), (3628053, 76905), (3629689, 7531), (3630370, 16797), (3631147, 6621),
  (3631724, 4), (3632626, 22378), (3633186, 36778), (3634722, 4619), (3635042, 4380), (3636017, 6492),
  (3636999, 8171), (3637450, 78541), (3637564, 22748), (3638521, 64697), (3639116, 6824), (3639391, 5610),
  (3640208, 2), (3641825, 6297), (3642012, 7064), (3646464, 46329), (3646515, 5149), (3647438, 10232),
  (3647824, 9608), (3648806, 14408), (3649566, 172170), (3651105, 13544), (3652465, 73096), (3652745, 10216)]

def input25 : List ℕ := evidence25.map Prod.fst

theorem checked25 : Covers input25 := ofRows (rows := evidence25) (by decide +kernel)



def evidence26 : List (ℕ × ℕ) := [
  (3653694, 71992), (3653790, 8988), (3653855, 130024), (3654105, 56872), (3654471, 62584), (3656609, 7577),
  (3657020, 9368), (3657360, 6477), (3657969, 16553), (3659945, 128488), (3660451, 110648), (3661721, 8392),
  (3662376, 53273), (3662542, 17130), (3663124, 7050), (3663910, 12957), (3664386, 40856), (3667815, 8989),
  (3667888, 2), (3669515, 4557), (3671169, 6856), (3673751, 11513), (3675100, 12472), (3675581, 121112),
  (3676060, 15978), (3677102, 5276), (3677443, 7577), (3680604, 2), (3681025, 78249), (3683248, 10425),
  (3683376, 94712), (3683815, 48536), (3684816, 16504), (3685385, 7053), (3685411, 6570), (3687827, 11625),
  (3688220, 115352), (3688836, 18781), (3689697, 6300), (3690349, 9208), (3690547, 6476), (3690885, 4938),
  (3691431, 18186), (3691688, 10573), (3691992, 100665), (3692840, 12664), (3693063, 101944), (3693503, 6),
  (3695032, 4749), (3695820, 5608), (3695970, 46504), (3695989, 17096), (3697265, 112233), (3697302, 113768),
  (3697587, 17897), (3699330, 24873), (3700902, 18858), (3702912, 26073), (3703359, 16792), (3703637, 10984),
  (3704404, 127928), (3704855, 40089), (3704935, 4457), (3705793, 13773), (3706640, 45113), (3707400, 12777),
  (3709508, 6712), (3709709, 67113), (3710949, 18809), (3713582, 4172), (3714531, 104297), (3714956, 75736),
  (3715418, 60492), (3715463, 48056), (3716185, 8777), (3716962, 131465), (3717784, 139596), (3718484, 14413),
  (3718580, 7530), (3719305, 60328), (3719394, 8744), (3719445, 17131), (3720691, 34185), (3721799, 12425),
  (3721861, 24632), (3721960, 61496), (3723020, 5145), (3724703, 9832), (3725564, 33225), (3725927, 5388),
  (3726814, 65528), (3727570, 29276), (3727584, 15210), (3727661, 31289), (3728468, 8073), (3729003, 28264),
  (3729271, 7629), (3729840, 4025), (3730295, 125032), (3730664, 14888), (3732531, 10985), (3733364, 31581),
  (3733891, 69449), (3735498, 19048), (3736241, 7865), (3736509, 128728), (3737297, 17225), (3737745, 31433),
  (3738654, 17144), (3739663, 4568), (3739915, 84809), (3742632, 4328), (3743589, 4376), (3744507, 13257),
  (3744788, 6088), (3745760, 46860), (3745914, 63065), (3746871, 4376), (3747406, 119752), (3748279, 12808),
  (3748979, 5289), (3749200, 30376), (3751018, 6571), (3751316, 9992), (3751410, 56824), (3756184, 79257),
  (3756504, 4556), (3756569, 4381), (3757442, 38073), (3757666, 22408), (3758022, 8552), (3758575, 12776),
  (3759808, 10328), (3759858, 3), (3761992, 11865), (3763126, 100953), (3764057, 14969), (3764126, 24393),
  (3764449, 25496), (3764959, 7050), (3765902, 16664), (3766110, 24156), (3766194, 5533), (3767738, 8553),
  (3768061, 17224), (3770580, 69752), (3771248, 7497), (3771617, 40792), (3771742, 4554), (3772447, 11049),
  (3772912, 5672), (3773492, 91741), (3773796, 3), (3774053, 37624), (3776799, 33928), (3777958, 109675),
  (3778086, 4793), (3778533, 12968), (3779695, 7773), (3779919, 53096), (3780777, 69512), (3781848, 10408),
  (3781939, 8075), (3781976, 7289), (3785954, 101369), (3786274, 12473), (3787121, 4556), (3788265, 33017),
  (3788484, 81066), (3788759, 67384), (3792430, 4377), (3792462, 4793), (3793314, 6090), (3794032, 4168),
  (3794788, 16425), (3794908, 6476), (3796884, 63593), (3797885, 7625), (3799294, 48057), (3799341, 5226),
  (3799378, 2), (3799455, 10936), (3800027, 9992), (3800288, 10329), (3802087, 16234), (3802817, 5533),
  (3802953, 11945), (3803067, 2), (3803441, 6379), (3804687, 6617), (3804705, 4381), (3805469, 2)]

def input26 : List ℕ := evidence26.map Prod.fst

theorem checked26 : Covers input26 := ofRows (rows := evidence26) (by decide +kernel)



def evidence27 : List (ℕ × ℕ) := [
  (3805784, 5532), (3806059, 14649), (3806096, 35704), (3806946, 19497), (3809887, 6568), (3810165, 4810),
  (3810737, 14217), (3811559, 8171), (3812728, 3), (3814122, 84809), (3814972, 10264), (3815126, 4328),
  (3816582, 70712), (3816633, 95512), (3816706, 35128), (3817803, 19146), (3818500, 4906), (3818789, 19340),
  (3819358, 22808), (3820157, 126536), (3820458, 136169), (3820612, 6488), (3821144, 6856), (3821326, 183372),
  (3821430, 12904), (3821818, 28217), (3822002, 10457), (3822691, 5912), (3822705, 4024), (3823552, 4744),
  (3825796, 27257), (3827127, 65673), (3828440, 44552), (3828723, 4172), (3829210, 4811), (3830032, 135224),
  (3830083, 82425), (3830255, 142091), (3830647, 13867), (3830780, 20409), (3831630, 108952), (3831670, 39498),
  (3831942, 45261), (3832987, 5133), (3834820, 5816), (3835044, 9229), (3835234, 5469), (3836968, 24093),
  (3837603, 147608), (3837951, 99368), (3838266, 16424), (3839129, 7769), (3839810, 8874), (3840790, 7576),
  (3841966, 113272), (3843315, 37785), (3844173, 8313), (3847085, 136793), (3847165, 14312), (3847412, 23768),
  (3847587, 102476), (3848089, 29272), (3849142, 12808), (3849227, 24392), (3850044, 4700), (3851642, 5867),
  (3851778, 35528), (3852053, 4377), (3852149, 8072), (3855189, 35704), (3857011, 4808), (3857098, 23176),
  (3857901, 6825), (3858943, 7928), (3859104, 161997), (3859354, 13593), (3860043, 6824), (3860105, 145352),
  (3861140, 13768), (3861301, 4907), (3861718, 33227), (3861756, 92408), (3862521, 9547), (3862768, 42808),
  (3863116, 9368), (3864336, 8824), (3864850, 2), (3866559, 12188), (3866665, 111704), (3867328, 26649),
  (3867999, 11625), (3868186, 8248), (3868231, 84472), (3869019, 12428), (3869478, 22668), (3871931, 4328),
  (3872022, 82856), (3872872, 9209), (3872887, 11272), (3872971, 6634), (3873818, 4618), (3874094, 17032),
  (3874119, 8872), (3874544, 6824), (3875186, 31736), (3875204, 11273), (3875861, 9450), (3876173, 46504),
  (3877034, 21064), (3877507, 2), (3878178, 77913), (3879143, 15448), (3879176, 96811), (3880375, 18713),
  (3880726, 29144), (3881199, 6475), (3881545, 7817), (3882156, 8412), (3883682, 5148), (3884213, 8168),
  (3885611, 21496), (3885926, 6904), (3885996, 68009), (3887767, 4184), (3888412, 57017), (3889585, 64888),
  (3890110, 4556), (3891331, 57835), (3891345, 16221), (3891396, 71756), (3892101, 14777), (3892793, 27993),
  (3893326, 35529), (3894088, 6712), (3896009, 41227), (3899514, 101225), (3900783, 6296), (3900993, 102392),
  (3902455, 155228), (3902811, 76810), (3903911, 13675), (3904098, 11624), (3904563, 9897), (3905939, 2),
  (3906126, 18380), (3906313, 69977), (3907776, 5048), (3908362, 15112), (3910119, 21176), (3910496, 32728),
  (3910881, 21592), (3911014, 6296), (3911289, 32393), (3912615, 10987), (3913499, 6873), (3913522, 14026),
  (3914386, 20393), (3915480, 52792), (3916190, 37832), (3916250, 21277), (3918072, 40649), (3919645, 4072),
  (3920441, 48088), (3921141, 9613), (3922259, 31384), (3924209, 45512), (3925574, 17944), (3925672, 16713),
  (3926458, 15993), (3926629, 56345), (3926765, 5672), (3926827, 7820), (3927558, 51849), (3929156, 73628),
  (3929434, 6621), (3931315, 7977), (3932778, 178077), (3933373, 9448), (3933743, 135848), (3934172, 50872),
  (3934432, 4812), (3934653, 12248), (3936398, 10937), (3937776, 98984), (3939206, 13261), (3939294, 5128),
  (3944241, 83992), (3945898, 48585), (3946059, 11608), (3946756, 15032), (3946896, 4744), (3946990, 24968)]

def input27 : List ℕ := evidence27.map Prod.fst

theorem checked27 : Covers input27 := ofRows (rows := evidence27) (by decide +kernel)

end Survivor9C0D
end

section
namespace Survivor9C0D

def evidence28 : List (ℕ × ℕ) := [
  (3947746, 11672), (3947955, 88904), (3948794, 69448), (3949528, 9610), (3949865, 41176), (3949998, 66635),
  (3951647, 8076), (3951959, 37529), (3952494, 4856), (3953089, 70889), (3956612, 137337), (3956883, 7531),
  (3957478, 40648), (3958061, 54424), (3959212, 14648), (3959421, 6635), (3959909, 15032), (3959982, 26653),
  (3961459, 144104), (3961844, 56345), (3962970, 4748), (3963006, 5387), (3963853, 26648), (3964573, 20392),
  (3965145, 39275), (3966149, 53224), (3966196, 21837), (3966497, 4619), (3968044, 35368), (3968580, 151193),
  (3969948, 7053), (3971355, 2), (3971690, 5944), (3972070, 5864), (3973174, 63497), (3975954, 4075),
  (3977116, 54634), (3977867, 107177), (3978796, 123784), (3980790, 58792), (3980930, 52618), (3981941, 5416),
  (3982337, 4185), (3982652, 54665), (3983166, 149705), (3983837, 73209), (3984599, 73769), (3984783, 27592),
  (3984970, 12253), (3985293, 4697), (3986426, 150376), (3986825, 7818), (3987123, 4170), (3987812, 7437),
  (3988064, 28937), (3988285, 5753), (3988296, 131368), (3988619, 4568), (3991764, 14314), (3993147, 16553),
  (3994224, 8985), (3994258, 6856), (3994356, 36105), (3994573, 21849), (3994921, 4025), (3995493, 40089),
  (3996748, 5276), (3997697, 16554), (3997726, 116152), (3998496, 13931), (3999278, 40076), (3999916, 5049),
  (4000880, 69448), (4001902, 45901), (4002078, 21369), (4002754, 81305), (4002882, 33032), (4003545, 14969),
  (4003571, 13099), (4005251, 70648), (4005797, 4024), (4006889, 84536), (4007447, 60664), (4008275, 4329),
  (4009192, 19576), (4009603, 21704), (4009640, 45608), (4010515, 98744), (4011711, 125897), (4012445, 49625),
  (4013090, 5528), (4013306, 11993), (4013805, 5288), (4015216, 11576), (4015253, 23181), (4017013, 5944),
  (4019363, 12905), (4019920, 106696), (4020027, 3), (4020310, 27465), (4023016, 16139), (4023617, 38344),
  (4023719, 13576), (4024064, 62059), (4024072, 8076), (4024093, 4904), (4025101, 4025), (4025271, 51785),
  (4025637, 9705), (4025798, 15116), (4026388, 4376), (4027181, 69656), (4027532, 37193), (4028258, 135211),
  (4028841, 8488), (4031584, 11048), (4033403, 78153), (4033689, 3), (4034301, 4696), (4035309, 13261),
  (4036310, 20024), (4036970, 40857), (4038268, 8397), (4038738, 6056), (4039812, 99018), (4040073, 10569),
  (4041055, 56008), (4041268, 40908), (4043707, 8733), (4043762, 11865), (4043827, 4939), (4044183, 126584),
  (4044451, 82665), (4044575, 30425), (4044708, 37256), (4044961, 5130), (4045569, 6089), (4047222, 5),
  (4048275, 12568), (4048884, 53433), (4050046, 3), (4050384, 13336), (4051505, 5148), (4051777, 135896),
  (4052942, 4185), (4053327, 40473), (4053772, 4025), (4053852, 8744), (4054619, 10617), (4054806, 17290),
  (4054871, 6157), (4054923, 3), (4055132, 73672), (4055894, 78664), (4056551, 72105), (4056899, 103864),
  (4057214, 12776), (4060724, 123016), (4060756, 139352), (4064060, 52648), (4064354, 6634), (4064819, 33752),
  (4064881, 5417), (4065527, 78248), (4065680, 9305), (4066179, 4), (4066190, 12185), (4066961, 136093),
  (4068969, 4952), (4069018, 6056), (4069432, 5389), (4069985, 142314), (4072313, 5611), (4075068, 66488),
  (4075365, 10315), (4076410, 7736), (4076691, 11273), (4079028, 27304), (4079254, 51609), (4079658, 10888),
  (4083193, 5753), (4083284, 24089), (4083797, 6091), (4084150, 18297), (4084286, 5144), (4084304, 93611),
  (4084454, 56156), (4085287, 104793), (4085429, 25448), (4085876, 8696), (4086987, 7353), (4087325, 54088)]

def input28 : List ℕ := evidence28.map Prod.fst

theorem checked28 : Covers input28 := ofRows (rows := evidence28) (by decide +kernel)



def evidence29 : List (ℕ × ℕ) := [
  (4088157, 4), (4088466, 11416), (4090474, 51115), (4090478, 36189), (4091656, 6617), (4091838, 12473),
  (4091864, 5528), (4093411, 40904), (4093716, 55816), (4094108, 7064), (4094688, 35849), (4095065, 9449),
  (4095770, 15945), (4096246, 9449), (4096326, 4857), (4096407, 4456), (4096734, 129992), (4098383, 73065),
  (4098944, 5131), (4099989, 46569), (4099994, 4573), (4100434, 10984), (4100488, 9784), (4100572, 8728),
  (4100995, 4508), (4102556, 30136), (4102714, 31353), (4104800, 4557), (4105013, 74488), (4105808, 18969),
  (4106806, 11864), (4106905, 94936), (4108577, 29384), (4109336, 24008), (4109586, 6635), (4109922, 91977),
  (4109971, 4328), (4110186, 10315), (4110543, 13353), (4110719, 12392), (4111019, 10460), (4111070, 11465),
  (4114799, 15208), (4116193, 90186), (4116318, 4184), (4116369, 11917), (4116570, 5465), (4118749, 7051),
  (4120321, 6297), (4123353, 7257), (4123914, 7496), (4124300, 79528), (4125201, 17944), (4126195, 3),
  (4126328, 13304), (4129073, 12184), (4129671, 5128), (4129986, 14313), (4132609, 142456), (4133836, 70233),
  (4133862, 136089), (4135222, 121928), (4135656, 4811), (4137052, 12392), (4138160, 119576), (4138423, 3),
  (4138852, 5528), (4138922, 11384), (4139055, 134488), (4139226, 4189), (4139307, 45272), (4139418, 24152),
  (4139704, 13020), (4139718, 99896), (4140183, 2), (4140892, 13579), (4140976, 6059), (4141291, 48809),
  (4141797, 4025), (4141959, 25736), (4142710, 12427), (4143102, 4168), (4144228, 19115), (4144291, 11420),
  (4147195, 43337), (4147535, 6090), (4148680, 10553), (4149394, 7256), (4149702, 4744), (4150612, 4172),
  (4152621, 94233), (4153102, 34089), (4153641, 24713), (4153905, 4808), (4155452, 39944), (4155786, 109768),
  (4156446, 4856), (4157879, 4552), (4158234, 4456), (4158546, 55580), (4158656, 80792), (4161209, 18345),
  (4161292, 39545), (4162499, 104747), (4163416, 2), (4163430, 42232), (4164743, 9033), (4165444, 102056),
  (4165850, 59896), (4165975, 4938), (4166459, 19048), (4168377, 23178), (4169048, 24488), (4170213, 28857),
  (4170247, 25528), (4171692, 53864), (4171713, 110872), (4172550, 5913), (4173557, 156620), (4173804, 33612),
  (4173991, 10376), (4175215, 16312), (4175699, 64136), (4175798, 30344), (4176018, 4745), (4176359, 9848),
  (4177807, 6296), (4177969, 17144), (4178577, 127304), (4178925, 60713), (4179861, 106648), (4180158, 6568),
  (4180334, 17226), (4180337, 7352), (4181658, 50744), (4181811, 6056), (4182563, 5464), (4182615, 14219),
  (4183428, 126872), (4184224, 6059), (4185360, 13672), (4185657, 8504), (4185998, 154552), (4186112, 4376),
  (4187939, 57416), (4189588, 30669), (4190149, 5272), (4192053, 5532), (4192305, 53673), (4192526, 19528),
  (4193137, 5945), (4194370, 9497), (4194663, 2), (4195007, 13260), (4196405, 8412), (4197013, 87496),
  (4197141, 26460), (4197149, 18136), (4197336, 17048), (4197659, 31737), (4197867, 27595), (4199291, 6089),
  (4199440, 18152), (4200357, 148169), (4200753, 3), (4200952, 26873), (4201615, 25673), (4202198, 41514),
  (4206023, 139019), (4206041, 4937), (4207273, 17224), (4208284, 4189), (4208285, 9227), (4208948, 21688),
  (4212908, 6712), (4213869, 2), (4214213, 4621), (4214569, 91869), (4215076, 2), (4216597, 6824),
  (4218445, 14937), (4218944, 6472), (4220601, 2), (4224264, 7529), (4224979, 6088), (4225764, 116488),
  (4226472, 67544), (4226555, 14217), (4226659, 109433), (4229547, 21496), (4231370, 78635), (4231388, 92408)]

def input29 : List ℕ := evidence29.map Prod.fst

theorem checked29 : Covers input29 := ofRows (rows := evidence29) (by decide +kernel)



def evidence30 : List (ℕ × ℕ) := [
  (4232433, 43528), (4232951, 169692), (4233309, 2), (4234017, 5049), (4235374, 38537), (4235480, 4952),
  (4235884, 152409), (4237230, 12872), (4240537, 14488), (4241897, 137515), (4242488, 7437), (4243151, 9036),
  (4243302, 6569), (4243572, 6155), (4246036, 8777), (4247771, 4745), (4248725, 10333), (4248787, 6856),
  (4248918, 11851), (4249084, 26460), (4249747, 10616), (4250015, 5609), (4250173, 15465), (4251005, 40905),
  (4251375, 4812), (4252178, 4), (4252531, 4072), (4253961, 7257), (4254162, 169692), (4254539, 9740),
  (4255170, 21994), (4255171, 12777), (4256101, 5533), (4259127, 3), (4260058, 5673), (4260571, 34376),
  (4264010, 6), (4265961, 12472), (4266691, 14584), (4267006, 83997), (4267065, 106140), (4267861, 78633),
  (4268953, 10218), (4271080, 26984), (4271165, 46808), (4271927, 7436), (4272221, 115289), (4273797, 4696),
  (4275554, 14408), (4276067, 162957), (4276979, 52168), (4277772, 7064), (4278648, 107817), (4278783, 11048),
  (4280603, 4569), (4281175, 5416), (4283612, 2), (4283708, 16093), (4284023, 105176), (4284397, 4568),
  (4286550, 2), (4288112, 19736), (4288284, 4331), (4290492, 10889), (4293216, 6632), (4293637, 24714),
  (4294470, 10268), (4294727, 27736), (4296178, 36381), (4296464, 145144), (4296952, 8728), (4298180, 117352),
  (4298775, 5277), (4300637, 70233), (4301308, 5), (4301833, 5610), (4301887, 15032), (4303530, 53225),
  (4303582, 5224), (4304604, 53385), (4304942, 3), (4305199, 13256), (4306060, 8781), (4307207, 4330),
  (4308106, 113992), (4309302, 2), (4309412, 8265), (4311435, 29817), (4311458, 65673), (4311993, 28457),
  (4312987, 13593), (4313008, 36392), (4313192, 41848), (4313489, 4184), (4314515, 32056), (4314963, 6089),
  (4315875, 120617), (4318116, 4573), (4318223, 7625), (4319175, 44505), (4319417, 15992), (4320935, 43769),
  (4321772, 20344), (4322505, 156008), (4323217, 72824), (4323561, 12249), (4323576, 8412), (4324749, 69177),
  (4324939, 11944), (4325160, 5225), (4326502, 106648), (4327081, 9704), (4327594, 4808), (4328027, 53608),
  (4329328, 9034), (4329413, 26509), (4329614, 78248), (4330102, 5291), (4333124, 45209), (4333366, 12428),
  (4333425, 93256), (4333574, 34904), (4334598, 20456), (4334762, 10329), (4334796, 9608), (4335147, 4938),
  (4338859, 6489), (4339046, 70552), (4339239, 39497), (4339899, 8872), (4341131, 5291), (4344421, 156060),
  (4345492, 45176), (4345525, 81976), (4345645, 49768), (4345840, 9992), (4346305, 18776), (4346353, 95897),
  (4349257, 75368), (4350357, 140153), (4350812, 11417), (4351399, 152584), (4352337, 34616), (4352912, 11915),
  (4355249, 21277), (4355908, 157672), (4357647, 13020), (4357701, 14984), (4357987, 6904), (4359766, 28907),
  (4360540, 117593), (4360704, 4504), (4362075, 150348), (4363231, 5384), (4363396, 19528), (4363494, 21368),
  (4363931, 5388), (4364591, 69017), (4366260, 128889), (4366282, 36377), (4366435, 28940), (4367927, 81545),
  (4367997, 74489), (4368133, 5227), (4369017, 41816), (4369428, 61529), (4369479, 60188), (4370088, 21837),
  (4370901, 17224), (4371195, 31257), (4372097, 126090), (4372420, 97288), (4373086, 73292), (4373754, 5864),
  (4374862, 60728), (4377160, 6059), (4377293, 119512), (4379177, 10312), (4379489, 6857), (4379676, 121288),
  (4380222, 3), (4381549, 4377), (4381611, 11612), (4382679, 9994), (4383316, 17145), (4383368, 4173),
  (4384978, 94264), (4386000, 8249), (4386085, 65865), (4386210, 145192), (4388314, 57037), (4389689, 64648)]

def input30 : List ℕ := evidence30.map Prod.fst

theorem checked30 : Covers input30 := ofRows (rows := evidence30) (by decide +kernel)



def evidence31 : List (ℕ × ℕ) := [
  (4389887, 136232), (4390108, 27737), (4390290, 131049), (4390661, 16088), (4391831, 16792), (4392084, 70088),
  (4392377, 23627), (4392432, 12904), (4394574, 18152), (4396044, 37144), (4396483, 69704), (4397239, 12189),
  (4397291, 8746), (4397676, 4907), (4398467, 9739), (4399722, 4939), (4399798, 90297), (4399993, 36777),
  (4400788, 16424), (4401467, 43144), (4401470, 15593), (4401756, 11627), (4402552, 5273), (4403649, 129832),
  (4403703, 8824), (4403864, 4553), (4404150, 13259), (4404689, 12808), (4406054, 27752), (4406108, 12537),
  (4408103, 71704), (4408154, 6056), (4408763, 9500), (4409849, 35177), (4410278, 2), (4410681, 34264),
  (4411344, 35528), (4412471, 78635), (4412642, 6488), (4413934, 73209), (4414681, 6057), (4415348, 81416),
  (4416415, 9994), (4417597, 10984), (4418201, 110728), (4418230, 127353), (4418586, 4), (4419147, 40313),
  (4419558, 6473), (4419756, 39544), (4420504, 20248), (4420507, 54345), (4421805, 35529), (4422910, 17432),
  (4423060, 21834), (4423162, 5609), (4423687, 7048), (4425106, 18666), (4425710, 7352), (4426188, 23097),
  (4427525, 41865), (4427602, 26056), (4428718, 25528), (4429285, 111306), (4430132, 18475), (4430767, 8874),
  (4431112, 8248), (4431614, 126473), (4432090, 74248), (4432475, 150955), (4432846, 145784), (4432909, 2),
  (4435434, 57704), (4436590, 53225), (4438052, 8936), (4438541, 2), (4440077, 79737), (4440704, 90637),
  (4440763, 79385), (4441554, 35608), (4444092, 4331), (4444905, 15978), (4445698, 37096), (4446424, 9896),
  (4446673, 51113), (4447237, 11896), (4449365, 9449), (4450079, 124329), (4450509, 50888), (4453199, 12777),
  (4453782, 6186), (4453816, 2), (4455987, 77576), (4458457, 4456), (4458542, 21993), (4459268, 3),
  (4459341, 104874), (4460636, 35659), (4461784, 47049), (4462183, 35128), (4462362, 5610), (4464793, 4074),
  (4465050, 95768), (4466667, 62731), (4466803, 12953), (4470232, 20968), (4471493, 123688), (4471904, 11384),
  (4472065, 19144), (4472702, 54088), (4473539, 5291), (4474771, 40168), (4475882, 143657), (4476259, 125176),
  (4478346, 4073), (4479277, 16235), (4480879, 96056), (4480985, 37194), (4481271, 34712), (4483047, 4),
  (4485257, 21064), (4487751, 18376), (4488377, 12873), (4488473, 8777), (4488850, 8873), (4489719, 9896),
  (4490021, 4748), (4490904, 4573), (4491638, 22552), (4491814, 13257), (4492301, 9611), (4494168, 7624),
  (4495780, 5130), (4496217, 5224), (4496481, 10077), (4496698, 4952), (4496965, 2), (4498333, 95849),
  (4498359, 3), (4498483, 11272), (4499575, 45128), (4499744, 26776), (4499898, 5917), (4500701, 37099),
  (4502886, 100024), (4503133, 8988), (4504742, 3), (4504827, 10936), (4504892, 32057), (4505083, 78137),
  (4505839, 5913), (4507573, 2), (4507752, 44585), (4508717, 13578), (4510030, 7928), (4510803, 39752),
  (4511658, 26024), (4513395, 12345), (4514554, 12632), (4514877, 50890), (4515508, 60664), (4515665, 13977),
  (4516288, 4616), (4516762, 37144), (4516886, 20024), (4517433, 2), (4518056, 4456), (4518789, 24716),
  (4519240, 146024), (4519793, 15114), (4519907, 166989), (4520212, 109689), (4521025, 107704), (4521169, 11915),
  (4523677, 6824), (4523732, 92776), (4524380, 8168), (4526338, 4169), (4526639, 72232), (4527372, 156665),
  (4527593, 45993), (4527681, 42232), (4527817, 134584), (4527897, 27306), (4528106, 4509), (4528139, 60056),
  (4528477, 17913), (4529137, 147176), (4530732, 4808), (4530757, 53512), (4531964, 80072), (4533940, 28568)]

def input31 : List ℕ := evidence31.map Prod.fst

theorem checked31 : Covers input31 := ofRows (rows := evidence31) (by decide +kernel)



def evidence32 : List (ℕ × ℕ) := [
  (4534467, 12907), (4535003, 11849), (4535058, 7433), (4535143, 4025), (4535164, 5), (4535645, 4376),
  (4537008, 4857), (4537200, 8264), (4537757, 4809), (4539572, 10328), (4539901, 66905), (4540133, 35528),
  (4540547, 118936), (4540720, 96952), (4541768, 4171), (4542211, 10552), (4542618, 18347), (4543066, 15112),
  (4543261, 8875), (4543367, 20632), (4543796, 89944), (4544085, 6058), (4545471, 14072), (4545772, 38313),
  (4546154, 37385), (4546820, 17048), (4546857, 130185), (4549087, 20393), (4549696, 80488), (4550044, 19385),
  (4550070, 69419), (4550392, 5611), (4550983, 4938), (4552364, 34168), (4552951, 8105), (4554113, 12857),
  (4554620, 12874), (4555694, 21259), (4555709, 5384), (4557935, 29272), (4559074, 5384), (4559797, 20940),
  (4559823, 61528), (4560168, 10986), (4560171, 82952), (4560545, 63208), (4561032, 9368), (4561183, 64716),
  (4561539, 6057), (4562066, 41433), (4562254, 6872), (4562511, 103736), (4563452, 5917), (4563738, 191658),
  (4564497, 7432), (4566287, 20936), (4567511, 6184), (4568135, 182220), (4568319, 5944), (4569430, 65896),
  (4569682, 22696), (4570368, 35850), (4570431, 39752), (4570486, 53384), (4571175, 36395), (4571234, 6088),
  (4571387, 10332), (4571739, 68344), (4572773, 86024), (4573275, 20313), (4573525, 65768), (4575706, 2),
  (4575854, 67097), (4579424, 67736), (4580004, 68776), (4582076, 30904), (4582146, 10891), (4583509, 35944),
  (4583967, 46233), (4584554, 18155), (4584764, 13354), (4584928, 46953), (4586535, 7352), (4587469, 2),
  (4590612, 12776), (4590682, 48968), (4590869, 2), (4591122, 11576), (4591496, 9707), (4593428, 12813),
  (4596321, 6300), (4596644, 7352), (4597908, 4185), (4599962, 125033), (4601033, 14889), (4603144, 7261),
  (4603365, 13592), (4604215, 119181), (4604563, 19048), (4605421, 7019), (4605510, 2), (4606709, 9225),
  (4606870, 8392), (4607255, 12429), (4608615, 4509), (4608700, 4), (4608762, 6476), (4609272, 15992),
  (4609777, 27992), (4610130, 7581), (4610317, 50217), (4611919, 54329), (4612590, 3), (4613661, 26408),
  (4614537, 47513), (4616029, 10569), (4616370, 68584), (4617478, 43864), (4618460, 2), (4618988, 15452),
  (4619017, 2), (4622285, 103192), (4622467, 11192), (4623351, 5290), (4623726, 38008), (4623864, 91288),
  (4624232, 6185), (4626284, 83193), (4627436, 15896), (4628052, 32392), (4628346, 4188), (4628902, 20877),
  (4629485, 34025), (4629523, 7769), (4630259, 52857), (4631414, 17224), (4631942, 66632), (4633874, 7049),
  (4634784, 18008), (4636089, 62536), (4637589, 11769), (4638286, 140312), (4638410, 28313), (4639731, 3),
  (4640116, 8169), (4640335, 5133), (4641593, 56105), (4642311, 69661), (4643119, 4808), (4643247, 9548),
  (4643394, 128555), (4644258, 13257), (4644482, 34090), (4645571, 72088), (4646276, 14888), (4646514, 5418),
  (4647321, 26632), (4647445, 133065), (4647500, 4746), (4649010, 12968), (4649978, 130888), (4650319, 5132),
  (4650433, 6377), (4650896, 7979), (4651727, 31449), (4652237, 15465), (4652541, 6184), (4652846, 10313),
  (4653990, 9706), (4654169, 15019), (4656311, 18252), (4656722, 10888), (4656759, 14777), (4657980, 6568),
  (4658643, 37832), (4658878, 14488), (4659091, 66536), (4659923, 171179), (4660773, 5224), (4661485, 75225),
  (4662507, 115096), (4662864, 77865), (4662947, 7768), (4663183, 25496), (4663740, 11850), (4664322, 61453),
  (4664429, 80888), (4664564, 9224), (4666387, 4555), (4667348, 31016), (4667429, 41864), (4667616, 7432)]

def input32 : List ℕ := evidence32.map Prod.fst

theorem checked32 : Covers input32 := ofRows (rows := evidence32) (by decide +kernel)



def evidence33 : List (ℕ × ℕ) := [
  (4668121, 83656), (4668591, 115112), (4669662, 137913), (4669728, 3), (4669915, 5224), (4670157, 18809),
  (4670416, 24012), (4671033, 9832), (4671487, 109017), (4672125, 20877), (4673541, 55737), (4675513, 32728),
  (4676009, 117928), (4676103, 4568), (4680408, 29817), (4680676, 57704), (4680837, 11945), (4681185, 123211),
  (4681633, 5144), (4681883, 21992), (4682780, 10937), (4683375, 4173), (4684633, 29577), (4686201, 7053),
  (4686554, 4572), (4687085, 2), (4687155, 4569), (4688296, 33032), (4691739, 6008), (4691955, 8248),
  (4692303, 46857), (4692457, 6058), (4692784, 20969), (4694246, 28089), (4694261, 19340), (4694349, 50057),
  (4695199, 9304), (4695519, 47177), (4695610, 145144), (4696388, 5865), (4697641, 82141), (4698041, 5385),
  (4698361, 18728), (4699669, 19293), (4699919, 4813), (4700766, 13547), (4701279, 16505), (4701778, 8873),
  (4703982, 155368), (4706093, 8152), (4706452, 136216), (4706606, 4811), (4707043, 16696), (4708998, 52648),
  (4709785, 21592), (4710834, 104392), (4711242, 11272), (4711275, 10328), (4712092, 2), (4713639, 40185),
  (4713698, 4171), (4713805, 20971), (4714559, 120856), (4717060, 7048), (4717247, 53672), (4717617, 12957),
  (4718387, 4171), (4720235, 133976), (4720999, 21546), (4722198, 15304), (4722513, 14411), (4723631, 39896),
  (4725640, 22424), (4725794, 36969), (4727720, 15976), (4728573, 4), (4728896, 106073), (4729725, 19050),
  (4729879, 6056), (4730338, 7864), (4730414, 39659), (4730451, 6300), (4731933, 75977), (4735871, 20877),
  (4737835, 118376), (4738136, 7624), (4739501, 9704), (4739504, 5416), (4741371, 131944), (4743456, 4749),
  (4743918, 4184), (4745752, 4072), (4745998, 18488), (4746287, 61529), (4747780, 13592), (4749950, 14988),
  (4750163, 23624), (4751183, 92408), (4752212, 18489), (4753185, 15947), (4753390, 5417), (4753775, 5176),
  (4753793, 7352), (4755047, 10376), (4755480, 145064), (4755597, 33848), (4756617, 17768), (4756957, 151288),
  (4758289, 9705), (4761006, 21593), (4761430, 8747), (4761479, 3), (4761853, 5132), (4761918, 6378),
  (4761970, 7737), (4762238, 13784), (4763411, 16089), (4763712, 35659), (4763972, 15016), (4766403, 43100),
  (4768962, 5945), (4769684, 4074), (4769809, 12872), (4769828, 13768), (4769879, 5419), (4770066, 2),
  (4770894, 40408), (4771133, 33016), (4771543, 81416), (4772170, 100552), (4772331, 10314), (4772464, 147179),
  (4773325, 18729), (4774294, 27305), (4774312, 48968), (4774448, 48969), (4775493, 10936), (4775719, 93737),
  (4776119, 17129), (4777201, 20409), (4777542, 139769), (4778524, 19064), (4778785, 125432), (4782089, 15837),
  (4783831, 36537), (4783985, 13865), (4784307, 85340), (4785701, 3), (4785877, 95849), (4786254, 10219),
  (4787435, 17032), (4787746, 39656), (4788605, 49145), (4789085, 26392), (4791707, 5277), (4792725, 10408),
  (4793033, 40856), (4793173, 141017), (4793220, 6376), (4793467, 6056), (4793836, 18186), (4795065, 6185),
  (4795578, 6152), (4795630, 8505), (4796176, 22027), (4797037, 25496), (4798196, 2), (4798482, 8988),
  (4798519, 2), (4799132, 6008), (4799267, 19676), (4800547, 52649), (4800565, 24330), (4800700, 5913),
  (4802523, 12664), (4802600, 14888), (4802670, 4573), (4802842, 34696), (4806072, 39753), (4806123, 4),
  (4807649, 33945), (4808053, 7581), (4809368, 4074), (4810850, 4747), (4811389, 47050), (4811422, 4074),
  (4813042, 25352), (4813102, 81784), (4814462, 38344), (4814638, 6), (4816017, 51176), (4817732, 2)]

def input33 : List ℕ := evidence33.map Prod.fst

theorem checked33 : Covers input33 := ofRows (rows := evidence33) (by decide +kernel)



def evidence34 : List (ℕ × ℕ) := [
  (4818341, 40857), (4819001, 8939), (4820450, 7016), (4821138, 8744), (4821674, 15304), (4822664, 128552),
  (4824152, 120424), (4824857, 7628), (4825091, 4168), (4825147, 4074), (4825161, 70556), (4825821, 68169),
  (4826705, 9992), (4827266, 31736), (4827501, 4744), (4827743, 4376), (4827779, 5528), (4827867, 10411),
  (4828967, 2), (4830595, 4329), (4832524, 32584), (4834273, 17032), (4835820, 11421), (4836044, 23704),
  (4836557, 40408), (4836928, 64717), (4837492, 44456), (4838699, 8392), (4839222, 29608), (4839370, 83705),
  (4839707, 113420), (4840399, 80297), (4840917, 4953), (4841606, 5610), (4843974, 20459), (4844045, 34904),
  (4844539, 26969), (4844998, 8777), (4845269, 70425), (4846366, 48810), (4846431, 10553), (4846740, 10216),
  (4847986, 12344), (4848092, 4810), (4848275, 4), (4848522, 5867), (4849273, 6568), (4850123, 13673),
  (4850417, 4904), (4852291, 111736), (4854080, 7576), (4854127, 30376), (4855100, 65337), (4855177, 72537),
  (4855965, 4744), (4856745, 21177), (4857149, 5129), (4857526, 26056), (4857960, 8697), (4858084, 145192),
  (4859158, 115357), (4859320, 13768), (4859533, 159496), (4859584, 70712), (4860643, 2), (4861267, 4457),
  (4863159, 12184), (4864431, 9544), (4865292, 10376), (4865318, 16217), (4865689, 62728), (4866477, 13597),
  (4868069, 77149), (4868794, 120968), (4869389, 5144), (4869631, 26456), (4870770, 139736), (4871225, 21464),
  (4872002, 12813), (4872670, 5), (4873778, 15019), (4874144, 9704), (4874548, 30905), (4874951, 32393),
  (4875908, 7096), (4877876, 63017), (4877946, 10573), (4878016, 43496), (4878416, 62536), (4879597, 8248),
  (4879677, 5144), (4880286, 8393), (4880587, 5176), (4882075, 18248), (4882530, 118648), (4882672, 18155),
  (4883777, 8733), (4885577, 25769), (4886346, 75128), (4886401, 152651), (4888067, 72089), (4889500, 72056),
  (4890350, 54329), (4890681, 123977), (4890982, 5386), (4891187, 4329), (4891747, 4956), (4891968, 67545),
  (4892657, 157496), (4892682, 16221), (4894300, 43341), (4894706, 23517), (4894997, 49304), (4895212, 155864),
  (4895646, 4618), (4896357, 111032), (4897391, 88457), (4898278, 159417), (4899074, 9450), (4900012, 21689),
  (4901083, 2), (4901153, 153689), (4901460, 135832), (4904174, 34793), (4904812, 20312), (4905722, 4553),
  (4906517, 9448), (4906631, 84232), (4906696, 6477), (4906704, 33688), (4907749, 38968), (4909887, 44008),
  (4910371, 12877), (4911060, 87112), (4911090, 10232), (4911779, 14313), (4913444, 4573), (4915123, 15256),
  (4915482, 5468), (4916655, 24329), (4916912, 69513), (4917440, 32012), (4919497, 4696), (4920219, 88905),
  (4920732, 161992), (4920869, 127672), (4922211, 37304), (4922585, 20312), (4923823, 135368), (4924257, 11997),
  (4924356, 5131), (4925268, 76696), (4925767, 104505), (4926504, 58953), (4927414, 18008), (4927652, 18377),
  (4929181, 49693), (4929335, 15452), (4930079, 15449), (4930380, 28265), (4930754, 19338), (4931176, 162873),
  (4931227, 11992), (4932216, 3), (4932671, 3), (4932837, 11864), (4933079, 13337), (4933173, 121929),
  (4933500, 3), (4934743, 6379), (4935689, 5049), (4938245, 25309), (4939114, 65945), (4939569, 6008),
  (4939690, 4074), (4940283, 167176), (4941303, 7434), (4942017, 7528), (4943206, 7580), (4944210, 72345),
  (4945923, 43307), (4946186, 4568), (4947283, 39016), (4947660, 124648), (4947785, 56873), (4948034, 60392),
  (4948765, 3), (4949989, 4907), (4950125, 20317), (4951026, 4184), (4951664, 16714), (4953021, 111224)]

def input34 : List ℕ := evidence34.map Prod.fst

theorem checked34 : Covers input34 := ofRows (rows := evidence34) (by decide +kernel)

end Survivor9C0D

namespace Survivor9C0D

def evidence35 : List (ℕ × ℕ) := [
  (4955078, 19112), (4955772, 3), (4956047, 166024), (4959684, 40792), (4962540, 26409), (4963467, 2),
  (4964190, 6300), (4964391, 16024), (4965235, 18728), (4965924, 5912), (4966346, 8696), (4966918, 72344),
  (4968766, 8408), (4968967, 114584), (4970709, 69547), (4970786, 6713), (4970870, 11465), (4972004, 108537),
  (4973356, 33016), (4973603, 48808), (4974214, 8505), (4976059, 5048), (4977702, 18381), (4977921, 4904),
  (4978025, 4747), (4978405, 142090), (4978501, 16025), (4978974, 87944), (4980994, 89052), (4981270, 25625),
  (4981680, 102824), (4984723, 10888), (4987304, 122393), (4988618, 113224), (4988937, 4620), (4989761, 42776),
  (4989868, 5752), (4990282, 5916), (4990692, 52424), (4991067, 14029), (4991313, 23769), (4993461, 5389),
  (4995027, 19148), (4995928, 18379), (4996093, 8106), (4996266, 47177), (4996680, 21416), (4997538, 25737),
  (4997575, 30089), (4999192, 21368), (4999332, 13580), (5000263, 12249), (5000471, 70552), (5001516, 43593),
  (5002371, 3), (5002847, 6473), (5003009, 14889), (5003871, 8267), (5006412, 7820), (5006664, 7736),
  (5006701, 7432), (5007670, 6857), (5008593, 8397), (5010002, 20249), (5010276, 23416), (5011212, 9610),
  (5011237, 20457), (5013283, 68169), (5013668, 69352), (5014097, 8552), (5014475, 6584), (5016190, 33688),
  (5016715, 154552), (5020202, 7736), (5023429, 6377), (5023982, 29675), (5025353, 13770), (5026838, 106507),
  (5026894, 52168), (5027004, 24152), (5028866, 40313), (5029724, 8408), (5030153, 7864), (5030776, 11848),
  (5031250, 69896), (5031411, 10312), (5031700, 107896), (5032295, 21752), (5033277, 87512), (5033787, 34905),
  (5033941, 5916), (5035012, 4508), (5035825, 55737), (5036083, 9784), (5036881, 129784), (5037230, 7069),
  (5037641, 26744), (5038355, 5288), (5038602, 38506), (5038803, 93257), (5038883, 159705), (5038964, 8168),
  (5039669, 43864), (5040570, 11625), (5040735, 90392), (5041454, 7016), (5043035, 21176), (5045399, 53389),
  (5045719, 7432), (5047133, 3), (5047830, 13544), (5049663, 18856), (5049796, 13579), (5049839, 17624),
  (5050295, 6861), (5050477, 12777), (5050745, 6861), (5050958, 2), (5051394, 30378), (5051680, 18249),
  (5054863, 17898), (5056007, 3), (5057276, 10424), (5057455, 15837), (5057973, 5866), (5058064, 100328),
  (5058820, 4170), (5058926, 33226), (5059285, 143656), (5060286, 168856), (5060443, 98216), (5060965, 18154),
  (5061812, 10617), (5062501, 118072), (5063014, 66633), (5063201, 56008), (5063861, 4616), (5064217, 7017),
  (5065526, 5389), (5065728, 12472), (5066388, 6185), (5067626, 22218), (5067634, 83992), (5070791, 81544),
  (5071591, 62312), (5072067, 5227), (5072650, 56457), (5072701, 145449), (5073310, 8313), (5073820, 147608),
  (5073871, 2), (5074209, 18859), (5074498, 37768), (5076404, 4573), (5077460, 22664), (5078455, 9208),
  (5078869, 14489), (5080215, 39273), (5080416, 8746), (5081765, 5945), (5082348, 37864), (5084544, 28232),
  (5085182, 5290), (5086224, 76168), (5087210, 9448), (5087537, 4504), (5088366, 5272), (5088559, 43816),
  (5089256, 11275), (5091468, 6568), (5091783, 40649), (5093389, 15608), (5094016, 4906), (5094115, 13864),
  (5094294, 30345), (5094427, 88937), (5095659, 10456), (5096413, 50488), (5096549, 7289), (5098485, 111977),
  (5098691, 5864), (5098980, 12395), (5099266, 162952), (5100461, 45260), (5100615, 4188), (5100935, 31337),
  (5103777, 9208), (5103959, 11851), (5103997, 17100), (5104426, 39608), (5105089, 7820), (5106556, 6858)]

def input35 : List ℕ := evidence35.map Prod.fst

theorem checked35 : Covers input35 := ofRows (rows := evidence35) (by decide +kernel)



def evidence36 : List (ℕ × ℕ) := [
  (5107091, 4808), (5107245, 17896), (5108030, 8104), (5108859, 27689), (5109874, 5291), (5110053, 45516),
  (5112489, 4380), (5112786, 10411), (5112807, 11272), (5113581, 40472), (5115476, 33689), (5115745, 134296),
  (5116790, 32008), (5117159, 33017), (5118337, 5384), (5119723, 25833), (5120742, 11853), (5120848, 11896),
  (5122850, 4557), (5123071, 117355), (5123477, 128889), (5125656, 77193), (5128911, 6), (5131376, 6476),
  (5132306, 4617), (5132421, 7352), (5134283, 4552), (5134495, 47224), (5134496, 5272), (5135541, 6472),
  (5138159, 6861), (5139204, 8728), (5139901, 5913), (5140135, 94312), (5140938, 72392), (5142200, 53753),
  (5142217, 9704), (5143050, 19020), (5143211, 4573), (5143806, 4793), (5143959, 53514), (5144472, 19784),
  (5144568, 17624), (5145067, 7624), (5145231, 6473), (5145320, 91980), (5145507, 24488), (5145753, 34376),
  (5146750, 11193), (5148294, 14936), (5149779, 6824), (5150119, 16714), (5150717, 55768), (5150779, 10984),
  (5150875, 33833), (5151388, 24713), (5151703, 6473), (5152227, 86313), (5152360, 56968), (5153060, 4552),
  (5153918, 71433), (5154695, 4952), (5155264, 4456), (5155329, 21994), (5155766, 6472), (5155902, 115384),
  (5155927, 16425), (5155979, 63256), (5156081, 31048), (5156676, 5752), (5157024, 4072), (5157870, 58808),
  (5158171, 9613), (5158304, 93514), (5158772, 95752), (5159466, 52504), (5161016, 130792), (5162979, 4504),
  (5163540, 107608), (5163595, 16664), (5163884, 9896), (5164079, 60488), (5165685, 159689), (5166436, 15112),
  (5166549, 72473), (5166725, 4904), (5167082, 9208), (5169442, 19049), (5169868, 87784), (5170074, 29384),
  (5170994, 5418), (5171632, 76808), (5172471, 124811), (5175427, 65177), (5176740, 48088), (5177806, 22889),
  (5178792, 6474), (5181036, 7096), (5181568, 3), (5181631, 2), (5182427, 20637), (5182499, 128013),
  (5182980, 106936), (5183787, 109785), (5185117, 4620), (5185133, 37193), (5187850, 10984), (5188040, 125337),
  (5188601, 95464), (5188978, 10077), (5191919, 7048), (5192176, 88568), (5192554, 18713), (5192822, 16025),
  (5194163, 6474), (5195062, 9736), (5195461, 19192), (5195710, 5465), (5197871, 22136), (5198042, 32460),
  (5198079, 69704), (5198739, 8107), (5200583, 128776), (5200830, 39225), (5200965, 74729), (5202699, 12810),
  (5204097, 59144), (5204448, 29386), (5204771, 8106), (5207015, 11848), (5209344, 9032), (5209596, 135544),
  (5209817, 6056), (5210319, 5290), (5211565, 5145), (5212438, 5386), (5214220, 9996), (5214909, 3),
  (5215394, 4617), (5216614, 8824), (5216809, 22377), (5218374, 22856), (5219354, 62349), (5220519, 5226),
  (5220530, 4168), (5220647, 38648), (5221689, 87224), (5221972, 6059), (5223078, 11465), (5223083, 64088),
  (5223244, 97144), (5224131, 4331), (5225092, 10616), (5225953, 4857), (5225976, 4568), (5227324, 4701),
  (5228293, 4074), (5228792, 24536), (5229066, 4170), (5230526, 7260), (5230698, 2), (5231816, 13021),
  (5231985, 131849), (5232586, 111257), (5232619, 63032), (5233184, 109689), (5233980, 4188), (5234115, 5290),
  (5234226, 6824), (5236359, 16424), (5238207, 7581), (5238431, 82184), (5238992, 20394), (5239315, 12632),
  (5240154, 4618), (5241701, 11466), (5242534, 15304), (5242559, 11848), (5242905, 7051), (5244041, 7016),
  (5244995, 6568), (5246421, 11192), (5246486, 69709), (5247084, 157288), (5247762, 20024), (5250396, 11912),
  (5251209, 10936), (5251612, 17144), (5252496, 4504), (5253113, 107705), (5253479, 141704), (5254051, 15466)]

def input36 : List ℕ := evidence36.map Prod.fst

theorem checked36 : Covers input36 := ofRows (rows := evidence36) (by decide +kernel)



def evidence37 : List (ℕ × ℕ) := [
  (5254312, 17048), (5254329, 8156), (5255063, 77864), (5255565, 8412), (5255786, 8553), (5255924, 16696),
  (5257865, 24392), (5259012, 11192), (5259207, 99656), (5259998, 60185), (5260120, 4746), (5260372, 18136),
  (5260460, 9225), (5260874, 7865), (5261095, 2), (5261396, 8728), (5263214, 9736), (5263962, 13577),
  (5264373, 5177), (5264439, 4617), (5265036, 89194), (5265158, 129549), (5266118, 48540), (5268065, 27689),
  (5271677, 4456), (5272080, 18713), (5272633, 8776), (5272652, 25451), (5273385, 23337), (5274558, 23512),
  (5274896, 9309), (5274958, 47384), (5275267, 8265), (5275944, 5817), (5276715, 113944), (5277176, 31385),
  (5279820, 125864), (5280410, 9609), (5280917, 72104), (5282119, 84812), (5282786, 17099), (5283190, 32107),
  (5283887, 95179), (5283946, 8825), (5284282, 19292), (5285005, 13976), (5285368, 16140), (5285672, 82409),
  (5286762, 9832), (5291426, 4), (5292675, 25673), (5295041, 62585), (5295217, 8728), (5295316, 18728),
  (5295789, 12968), (5295987, 21705), (5296093, 36376), (5296926, 67576), (5297882, 125193), (5297911, 36104),
  (5298036, 61384), (5298829, 18008), (5300589, 8552), (5301634, 4696), (5301923, 7016), (5302195, 6472),
  (5303114, 5417), (5304236, 21833), (5304691, 18968), (5304912, 7256), (5305128, 41225), (5305139, 29144),
  (5306689, 52616), (5307258, 14264), (5307547, 103112), (5307585, 8984), (5308061, 10457), (5308196, 4),
  (5308930, 72536), (5309213, 150184), (5313828, 39944), (5313880, 155865), (5314577, 39449), (5314775, 97576),
  (5316425, 3), (5317232, 5917), (5317364, 21497), (5317419, 6186), (5319200, 3), (5320513, 17656),
  (5320747, 75977), (5320994, 30156), (5321496, 78539), (5321984, 18137), (5322397, 26968), (5324389, 9227),
  (5324777, 2), (5327611, 130904), (5328477, 144377), (5329217, 65368), (5329426, 13261), (5329438, 15466),
  (5329698, 18776), (5331407, 147656), (5332668, 15112), (5333200, 128584), (5333526, 2), (5334989, 40088),
  (5336060, 12970), (5336433, 7530), (5337031, 5469), (5337152, 127256), (5337615, 23656), (5337901, 7501),
  (5337930, 37864), (5339649, 6872), (5340811, 102328), (5341780, 6296), (5341861, 23705), (5342043, 4904),
  (5343250, 4700), (5344160, 8939), (5345644, 44587), (5346554, 31112), (5347163, 96808), (5348878, 63033),
  (5349523, 6617), (5349659, 134073), (5351195, 5384), (5352435, 38300), (5352552, 14408), (5352911, 76409),
  (5354165, 21464), (5354594, 159832), (5355053, 58792), (5356244, 6861), (5356260, 19336), (5356494, 2),
  (5359588, 11944), (5360729, 17768), (5364047, 30424), (5364180, 67688), (5364268, 24633), (5364520, 10333),
  (5364590, 4025), (5364656, 4380), (5366897, 6473), (5367050, 13097), (5367663, 11913), (5369229, 2),
  (5369702, 20168), (5369977, 7628), (5370680, 56632), (5370974, 6634), (5371153, 46808), (5371161, 7068),
  (5371930, 2), (5372117, 41225), (5372133, 26009), (5372136, 4329), (5373035, 53752), (5373958, 168105),
  (5373987, 8107), (5374380, 11273), (5374717, 63064), (5375487, 127050), (5375619, 4793), (5375862, 114425),
  (5380141, 8872), (5381339, 6477), (5382135, 10888), (5382223, 10333), (5382627, 35848), (5382934, 18968),
  (5382993, 43144), (5383796, 7435), (5383880, 5752), (5384251, 66824), (5384727, 6059), (5385138, 166472),
  (5386201, 4952), (5386227, 6), (5387385, 79736), (5388204, 4505), (5388490, 3), (5389241, 49736),
  (5390205, 13672), (5390609, 118937), (5390686, 32792), (5393061, 13340), (5394998, 80793), (5396724, 4952)]

def input37 : List ℕ := evidence37.map Prod.fst

theorem checked37 : Covers input37 := ofRows (rows := evidence37) (by decide +kernel)



def evidence38 : List (ℕ × ℕ) := [
  (5397520, 127096), (5397642, 5273), (5397829, 30088), (5397982, 32395), (5398382, 11993), (5398577, 33224),
  (5399441, 102633), (5399534, 4169), (5399831, 69017), (5400237, 80490), (5400413, 11577), (5401242, 3),
  (5401781, 122888), (5402283, 92153), (5402467, 18972), (5403486, 26025), (5403830, 4811), (5404501, 16235),
  (5405935, 58653), (5406728, 24013), (5408076, 167434), (5409602, 4907), (5410046, 25832), (5411094, 9208),
  (5411208, 11912), (5411409, 21497), (5413257, 54329), (5414061, 9209), (5414126, 161864), (5416525, 8073),
  (5417724, 112456), (5418119, 6296), (5418189, 78136), (5418795, 158105), (5419377, 34168), (5420852, 38296),
  (5420907, 2), (5422365, 8170), (5422688, 99305), (5423121, 18488), (5424430, 18717), (5425233, 4937),
  (5426083, 20744), (5426216, 6186), (5426754, 59673), (5426853, 154312), (5427100, 17706), (5427469, 19021),
  (5428306, 6089), (5429182, 66297), (5430378, 10381), (5432339, 69033), (5432900, 23224), (5433883, 25528),
  (5436090, 15464), (5436603, 4616), (5436753, 6187), (5437736, 10984), (5438807, 36184), (5439522, 5416),
  (5440321, 28744), (5441473, 7432), (5441524, 145016), (5441649, 163816), (5441660, 6873), (5443258, 6584),
  (5443298, 21272), (5443695, 7260), (5443823, 61384), (5445136, 4746), (5447398, 8488), (5447783, 4185),
  (5448656, 2), (5449169, 33034), (5451630, 26984), (5451971, 60584), (5453144, 16653), (5453521, 11385),
  (5453653, 4508), (5455226, 16905), (5458570, 2), (5460283, 140152), (5462270, 4457), (5462355, 5177),
  (5463021, 2), (5463645, 163818), (5465163, 2), (5465735, 3), (5465889, 8408), (5466186, 131368),
  (5467217, 53512), (5467257, 5225), (5467623, 13355), (5468881, 36537), (5468900, 11676), (5469277, 18472),
  (5470007, 6873), (5471903, 7497), (5473900, 5917), (5476159, 13544), (5476655, 134072), (5478536, 55928),
  (5480186, 4618), (5480548, 22667), (5481630, 12664), (5482942, 81976), (5488486, 139593), (5488821, 18248),
  (5489162, 105497), (5489209, 4330), (5489323, 39114), (5489689, 33033), (5489949, 8248), (5490683, 50893),
  (5491442, 8781), (5492414, 4556), (5493961, 13355), (5495014, 19385), (5496117, 19532), (5496774, 98984),
  (5497063, 15784), (5497338, 5464), (5497789, 99032), (5498061, 7864), (5498537, 2), (5499333, 12185),
  (5499387, 5464), (5501015, 21657), (5502336, 14888), (5502625, 9308), (5502915, 4025), (5505518, 6057),
  (5505742, 6088), (5506553, 15593), (5508360, 59145), (5509119, 8170), (5509717, 13546), (5509842, 5130),
  (5510377, 62537), (5510502, 94504), (5512686, 4459), (5513783, 20317), (5513973, 8776), (5514462, 23273),
  (5514644, 50635), (5514964, 9226), (5517424, 8488), (5517684, 8729), (5519418, 5388), (5519441, 10328),
  (5520141, 7736), (5521058, 130905), (5522554, 7050), (5522597, 13976), (5523235, 40184), (5523294, 80553),
  (5526243, 6056), (5526264, 164072), (5528278, 9368), (5529290, 183947), (5531768, 35176), (5531874, 12189),
  (5532347, 13336), (5532681, 8744), (5532831, 69176), (5533234, 25496), (5534331, 41672), (5535644, 64984),
  (5536237, 30904), (5537140, 157449), (5537144, 8264), (5537327, 114424), (5537495, 96056), (5537595, 120489),
  (5540246, 12875), (5540337, 9612), (5541144, 52424), (5541573, 11513), (5542236, 171065), (5543003, 5865),
  (5543787, 8777), (5545020, 17944), (5545522, 6617), (5545899, 89273), (5546049, 23176), (5547927, 24665),
  (5548891, 4459), (5549684, 111368), (5550332, 34795), (5550823, 8824), (5551726, 21832), (5552206, 131288)]

def input38 : List ℕ := evidence38.map Prod.fst

theorem checked38 : Covers input38 := ofRows (rows := evidence38) (by decide +kernel)



def evidence39 : List (ℕ × ℕ) := [
  (5552628, 2), (5552815, 18136), (5554344, 4697), (5556031, 12664), (5557269, 73067), (5557944, 4075),
  (5558751, 18489), (5559734, 5048), (5561267, 2), (5561314, 7432), (5561582, 10315), (5561637, 18472),
  (5562440, 104873), (5562825, 6091), (5563023, 16139), (5563397, 159416), (5563621, 6153), (5565233, 4074),
  (5565887, 4380), (5566327, 6621), (5568552, 39497), (5569249, 38296), (5571662, 11435), (5573300, 4458),
  (5573410, 4907), (5573656, 11897), (5576113, 6152), (5577366, 14296), (5577770, 165016), (5578009, 10077),
  (5578669, 5384), (5579317, 38537), (5580414, 15467), (5581319, 88696), (5584007, 4554), (5584103, 4504),
  (5584290, 29578), (5584659, 33272), (5587860, 2), (5587949, 6009), (5588833, 52171), (5591149, 4939),
  (5591198, 57898), (5592382, 75225), (5592748, 32056), (5594043, 31737), (5594626, 67016), (5595616, 70792),
  (5595964, 6477), (5596125, 60395), (5597720, 9032), (5598409, 4555), (5598799, 28216), (5598952, 49064),
  (5600775, 8152), (5600922, 42185), (5601435, 112665), (5601549, 177272), (5602560, 63017), (5603572, 7017),
  (5603678, 12633), (5605850, 10408), (5606135, 80555), (5606356, 27465), (5606674, 52424), (5607654, 74265),
  (5609354, 147307), (5610168, 25529), (5611434, 4616), (5612765, 5464), (5613330, 47416), (5613436, 75448),
  (5614063, 12907), (5614788, 44509), (5615038, 7864), (5615426, 5277), (5615680, 7048), (5615797, 4508),
  (5617367, 30428), (5617792, 15464), (5618995, 6621), (5619416, 8937), (5619798, 159978), (5621613, 12184),
  (5621821, 5130), (5622529, 140072), (5623394, 39944), (5623940, 6616), (5624435, 24536), (5624439, 89292),
  (5624957, 54585), (5625370, 90088), (5625895, 32009), (5627289, 24397), (5628014, 7048), (5628329, 5128),
  (5629276, 4555), (5629323, 5944), (5630097, 20249), (5630555, 5673), (5631057, 4), (5631579, 4171),
  (5631992, 4904), (5632102, 13099), (5632268, 15465), (5632833, 7928), (5633001, 46952), (5633324, 109452),
  (5634431, 127209), (5635175, 5416), (5635362, 61928), (5635443, 27256), (5635446, 150185), (5637075, 124856),
  (5639597, 13771), (5640313, 37304), (5640903, 22669), (5641963, 26873), (5642028, 15944), (5642663, 76701),
  (5643586, 13259), (5643708, 4939), (5644499, 84248), (5645533, 32104), (5645703, 13336), (5647491, 100328),
  (5647848, 4), (5652166, 73208), (5653211, 4552), (5653721, 142088), (5653996, 66955), (5654693, 38008),
  (5654946, 21752), (5655268, 2), (5656042, 27596), (5656948, 5867), (5657410, 5384), (5659251, 35656),
  (5659651, 33613), (5660904, 5533), (5660952, 121592), (5660977, 45225), (5661164, 11048), (5662363, 179528),
  (5662668, 14220), (5663357, 5675), (5663471, 12393), (5663479, 4072), (5663705, 6568), (5663754, 105752),
  (5664519, 142808), (5665103, 39352), (5665168, 21515), (5666845, 152648), (5667270, 3), (5669298, 17432),
  (5669701, 20168), (5669906, 32009), (5670101, 6185), (5670420, 138392), (5670441, 50057), (5670628, 17944),
  (5672048, 21497), (5672132, 4072), (5672968, 26168), (5674277, 115256), (5674926, 62058), (5675971, 4552),
  (5678104, 10072), (5680587, 34187), (5681258, 21596), (5682233, 7069), (5683293, 7018), (5684390, 107368),
  (5684466, 7528), (5684616, 18972), (5685563, 4169), (5688478, 5), (5688529, 8072), (5690293, 21752),
  (5690407, 128504), (5690934, 12424), (5691220, 11992), (5692606, 4952), (5693277, 36136), (5693438, 43448),
  (5693608, 110648), (5695011, 5672), (5695763, 46617), (5695833, 144968), (5696017, 75512), (5697513, 2)]

def input39 : List ℕ := evidence39.map Prod.fst

theorem checked39 : Covers input39 := ofRows (rows := evidence39) (by decide +kernel)



def evidence40 : List (ℕ × ℕ) := [
  (5698168, 6157), (5698360, 17228), (5703537, 108105), (5703940, 14300), (5704384, 44456), (5705081, 5277),
  (5705308, 8747), (5705781, 4170), (5708498, 54105), (5708960, 4376), (5709954, 7432), (5709975, 21305),
  (5711501, 37528), (5713502, 16652), (5713734, 15016), (5715164, 6058), (5715640, 6859), (5715754, 37384),
  (5716077, 7928), (5716737, 12248), (5716774, 15032), (5717540, 45465), (5719508, 2), (5720634, 14648),
  (5720855, 3), (5721786, 34793), (5721807, 4569), (5722325, 21848), (5723149, 27469), (5723897, 58808),
  (5726567, 4505), (5726773, 18184), (5726809, 158889), (5728203, 39273), (5729490, 11913), (5729903, 126136),
  (5729904, 4377), (5730090, 18731), (5731000, 104025), (5731315, 4), (5731646, 16793), (5733086, 18344),
  (5734612, 14488), (5735832, 46456), (5736976, 16908), (5737721, 4957), (5738367, 148330), (5738450, 16648),
  (5740529, 160569), (5741013, 16713), (5741237, 13931), (5743584, 25625), (5743657, 19496), (5745836, 19673),
  (5746034, 37769), (5747745, 114008), (5747856, 18153), (5747859, 78248), (5750001, 9609), (5750763, 15033),
  (5750847, 142696), (5750958, 115211), (5752560, 9835), (5753477, 4937), (5754276, 30345), (5756215, 4508),
  (5756333, 10985), (5757749, 20728), (5759003, 103784), (5759806, 51416), (5760311, 11627), (5760498, 43336),
  (5761572, 4189), (5762284, 19672), (5762390, 11848), (5762578, 13546), (5762640, 24297), (5762827, 12856),
  (5763376, 2), (5763695, 32792), (5763916, 15033), (5764003, 57832), (5764426, 5), (5765170, 83896),
  (5766215, 7288), (5766589, 179048), (5767890, 6091), (5769936, 32104), (5771693, 8073), (5772078, 70904),
  (5772302, 15209), (5775557, 59288), (5776925, 7817), (5777005, 188394), (5779067, 28088), (5779844, 9737),
  (5781578, 56553), (5782021, 74585), (5782077, 7051), (5782675, 51592), (5783312, 32025), (5784061, 19112),
  (5784196, 7096), (5784270, 5272), (5785182, 4555), (5786851, 26589), (5788039, 123416), (5788846, 120104),
  (5789098, 4957), (5789704, 6904), (5790865, 10424), (5791838, 42585), (5792633, 12957), (5792974, 4189),
  (5793447, 33689), (5793513, 6), (5793708, 8776), (5796014, 6301), (5796560, 4856), (5797899, 10552),
  (5799068, 9610), (5799680, 11897), (5800655, 4459), (5802030, 65672), (5802170, 10328), (5802386, 27256),
  (5802423, 75785), (5803322, 5128), (5803343, 12345), (5803585, 9208), (5803772, 47629), (5804531, 14217),
  (5805111, 10232), (5806364, 15833), (5807597, 6187), (5808954, 12953), (5809195, 92777), (5809625, 9450),
  (5810670, 84009), (5812030, 135373), (5812558, 26648), (5812914, 5176), (5813603, 31545), (5813728, 18012),
  (5814391, 84905), (5814648, 7977), (5816463, 10986), (5818134, 9834), (5820173, 46570), (5820360, 128537),
  (5820378, 66488), (5820987, 50827), (5821137, 52234), (5822638, 4939), (5822710, 9704), (5822854, 19577),
  (5823722, 8312), (5823730, 58472), (5824130, 117032), (5824585, 45609), (5825388, 32024), (5825864, 64989),
  (5826025, 71384), (5826818, 28572), (5826909, 23416), (5827929, 9309), (5828750, 171849), (5828776, 37528),
  (5828860, 41817), (5828875, 7018), (5830136, 30345), (5830422, 15464), (5830524, 26009), (5830641, 64072),
  (5830674, 5144), (5831844, 157576), (5832666, 4941), (5833139, 82137), (5833264, 7864), (5835349, 15944),
  (5835856, 6056), (5837505, 4376), (5837718, 191659), (5840112, 31448), (5840299, 8075), (5840560, 15900),
  (5842951, 4957), (5843170, 74216), (5843786, 19112), (5843952, 50829), (5844891, 59289), (5845686, 9209)]

def input40 : List ℕ := evidence40.map Prod.fst

theorem checked40 : Covers input40 := ofRows (rows := evidence40) (by decide +kernel)



def evidence41 : List (ℕ × ℕ) := [
  (5845920, 66344), (5846306, 11944), (5846430, 51850), (5848461, 65771), (5849085, 8107), (5849511, 5272),
  (5850369, 32152), (5850871, 3), (5851729, 9739), (5851989, 46857), (5852114, 151289), (5852488, 69928),
  (5852975, 23033), (5853746, 42425), (5854131, 8392), (5854446, 5132), (5855304, 140776), (5855517, 6155),
  (5856638, 180536), (5857420, 12429), (5857826, 18665), (5858149, 5418), (5858234, 4168), (5858237, 6058),
  (5860444, 4748), (5860727, 14024), (5862178, 7530), (5863289, 7019), (5865083, 17224), (5865780, 50985),
  (5866128, 180968), (5866765, 5912), (5866817, 5608), (5868177, 71528), (5868723, 5149), (5869355, 17624),
  (5869757, 9228), (5870400, 63608), (5871679, 7049), (5872214, 21660), (5872563, 25768), (5872618, 99977),
  (5872797, 142713), (5872919, 4568), (5873619, 41432), (5874939, 76813), (5875313, 11626), (5875543, 8248),
  (5876013, 9449), (5876141, 24184), (5877344, 162776), (5877770, 165448), (5878532, 51033), (5878759, 14218),
  (5879107, 111256), (5880677, 158408), (5880878, 159704), (5881692, 30153), (5881913, 37208), (5882034, 10073),
  (5883005, 23993), (5884343, 54617), (5884718, 6827), (5887219, 17048), (5887879, 14025), (5887973, 119752),
  (5888171, 19288), (5890570, 12776), (5890596, 7352), (5892044, 122648), (5894101, 8248), (5894280, 17945),
  (5894710, 2), (5895640, 46264), (5896569, 20729), (5898765, 45688), (5899660, 10073), (5901093, 45992),
  (5903032, 16716), (5903711, 28456), (5903791, 38301), (5903916, 70648), (5904693, 41432), (5906087, 73385),
  (5906157, 16136), (5907146, 11853), (5907744, 4792), (5908812, 70457), (5909160, 103673), (5909215, 37624),
  (5910039, 2), (5911342, 104392), (5911407, 115592), (5912130, 13597), (5912280, 2), (5915016, 92217),
  (5915892, 37387), (5915913, 34313), (5917938, 5277), (5917975, 49578), (5918055, 49304), (5920406, 87896),
  (5920644, 38888), (5920967, 152249), (5921204, 12185), (5921604, 53753), (5922007, 27752), (5922667, 4185),
  (5922683, 39016), (5923647, 24152), (5923775, 33416), (5924846, 181737), (5925741, 9225), (5925840, 40168),
  (5926126, 19676), (5926393, 17769), (5926814, 43304), (5928135, 3), (5929271, 32013), (5929311, 50409),
  (5929432, 4), (5931604, 20345), (5931846, 16552), (5932267, 8153), (5932696, 16669), (5933546, 30568),
  (5933814, 6568), (5934680, 89945), (5935717, 116504), (5935802, 4906), (5936296, 92632), (5938559, 11464),
  (5938735, 8105), (5939398, 28328), (5941262, 30346), (5943098, 9304), (5943319, 72056), (5944495, 8153),
  (5945067, 16312), (5945404, 129832), (5946637, 54904), (5946853, 148138), (5949354, 5674), (5951085, 6904),
  (5951935, 7928), (5952097, 4808), (5952195, 68105), (5952697, 6568), (5952958, 13016), (5954652, 141465),
  (5954809, 42088), (5954996, 2), (5957138, 12249), (5958451, 5273), (5959268, 120617), (5960313, 6)]

def input41 : List ℕ := evidence41.map Prod.fst

theorem checked41 : Covers input41 := ofRows (rows := evidence41) (by decide +kernel)

end Survivor9C0D
end

section
namespace Survivor9C0D

def residualList : List ℕ :=
  [input0, input1, input2, input3, input4, input5, input6, input7, input8, input9, input10, input11, input12, input13, input14, input15, input16, input17, input18, input19, input20, input21, input22, input23, input24, input25, input26, input27, input28, input29, input30, input31, input32, input33, input34, input35, input36, input37, input38, input39, input40, input41].flatMap id

theorem residualCase (s : ℕ) (hs : s ∈ residualList) :
    (mkTwins (90*s-1) → 90*s-1 ∈ mkValues) := by
  apply combine (blocks := [input0, input1, input2, input3, input4, input5, input6, input7, input8, input9, input10, input11, input12, input13, input14, input15, input16, input17, input18, input19, input20, input21, input22, input23, input24, input25, input26, input27, input28, input29, input30, input31, input32, input33, input34, input35, input36, input37, input38, input39, input40, input41]) _ s hs
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41

end Survivor9C0D
end

section
namespace TwinTable

def coverageList : List ℕ := [1, 2, 3, 4, 5] ++ keptJoin0 ++ keptJoin1 ++ keptJoin2 ++ keptJoin3 ++ keptJoin4 ++ keptJoin5 ++ keptJoin6 ++ keptJoin7 ++ keptJoin8 ++ keptJoin9 ++ keptJoin10 ++ keptJoin11
theorem registered_survivors : coverageList = Survivor9C0D.residualList := by decide +kernel

theorem all_candidates (t : ℕ) (hl : 1 ≤ t) (hu : t ≤ 5960313)
    (ht : mkTwins (90*t-1)) : t ∈ Survivor9C0D.residualList := by
  rw [← registered_survivors]
  simp only [coverageList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  by_cases hs : t < 6
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ((by omega)))))))))))))
  by_cases h0 : t < 500006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join0_reduce t (by omega) h0 ht))))))))))))
  by_cases h1 : t < 1000006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join1_reduce t (by omega) h1 ht)))))))))))
  by_cases h2 : t < 1500006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join2_reduce t (by omega) h2 ht))))))))))
  by_cases h3 : t < 2000006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join3_reduce t (by omega) h3 ht)))))))))
  by_cases h4 : t < 2500006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join4_reduce t (by omega) h4 ht))))))))
  by_cases h5 : t < 3000006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join5_reduce t (by omega) h5 ht)))))))
  by_cases h6 : t < 3500006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join6_reduce t (by omega) h6 ht))))))
  by_cases h7 : t < 4000006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join7_reduce t (by omega) h7 ht)))))
  by_cases h8 : t < 4500006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (join8_reduce t (by omega) h8 ht))))
  by_cases h9 : t < 5000006
  · exact Or.inl (Or.inl (Or.inr (join9_reduce t (by omega) h9 ht)))
  by_cases h10 : t < 5500006
  · exact Or.inl (Or.inr (join10_reduce t (by omega) h10 ht))
  exact Or.inr (join11_reduce t (by omega) (by omega) ht)

end TwinTable
end
