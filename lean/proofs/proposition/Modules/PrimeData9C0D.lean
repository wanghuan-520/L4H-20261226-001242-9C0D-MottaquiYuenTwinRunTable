import Criterion9C0D
import Mathlib.Tactic.NormNum.Prime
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
