import TwinPeriod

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
