module

public import Mathlib.Algebra.BigOperators.Intervals

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Variation of Parameters for Inhomogeneous Linear Recurrences

This module develops the Belbachir–Rami–Szalay structural identity (a discrete analogue of
variation of parameters) relating a homogeneous order-`ℓ` linear recurrence
`f n = ∑ i ∈ Finset.Icc 1 ℓ, A i * f (n - i)` (`ℓ ≤ n`) to an inhomogeneous counterpart
`G n = ∑ i ∈ Finset.Icc 1 ℓ, A i * G (n - i) + w (n - ℓ)` (`ℓ ≤ n`) over an arbitrary
commutative semiring `R`, together with its unit-coefficient and constant-forcing
specializations.

## Main declarations

* `PaperLib.LinearRecurrence.inhomogeneous_sopron_identity`,
  `PaperLib.LinearRecurrence.inhomogeneous_sopron_identity_of_le`: general
  Belbachir–Rami–Szalay structural identity for all `n ≥ ℓ - 1` (and the `n ≥ ℓ` convenience
  form) over any commutative semiring `R`.
* `PaperLib.LinearRecurrence.inhomogeneous_unit_eq`,
  `PaperLib.LinearRecurrence.inhomogeneous_unit_eq_sum_range`,
  `PaperLib.LinearRecurrence.inhomogeneous_unit_eq_add`,
  `PaperLib.LinearRecurrence.inhomogeneous_sum_Ico_eq`: unit-coefficient specialization
  (`A i = 1` for `1 ≤ i ≤ ℓ`, standard `0, …, 0, 1` initial values) expressing `G n` in terms
  of `f` and the forcing sequence `w`.
* `PaperLib.LinearRecurrence.inhomogeneous_unit_const_eq`,
  `PaperLib.LinearRecurrence.inhomogeneous_unit_const_eq_add`,
  `PaperLib.LinearRecurrence.inhomogeneous_sum_Ico_const_eq`,
  `PaperLib.LinearRecurrence.inhomogeneous_sum_Ico_const_eq_add`: constant-forcing
  specialization `G n = ∑ j ∈ Finset.Ico (n - ℓ) n, f j + w₀ * ∑ j ∈ Finset.range n, f j` and
  its `f n + w₀ * ∑ j ∈ Finset.range n, f j` form.

## References

* H. Belbachir, B. Rami, and L. Szalay, variation-of-parameters identity for inhomogeneous linear
  recurrences.
* M. Bicknell-Johnson and G. E. Bergum, *The Generalized Fibonacci Numbers $\{C_n\}$,
  $C_n = C_{n-1} + C_{n-2} + K$*, in *Applications of Fibonacci Numbers*, Springer, 1988,
  pp. 193–205, doi:10.1007/978-94-015-7801-1_18.
* A. F. Horadam, *A Generalized Fibonacci Sequence*, Amer. Math. Monthly **68** (1961), 455–459,
  doi:10.1080/00029890.1961.11989696.
* D. A. Wolfram, *Solving Generalized Fibonacci Recurrences*, Fibonacci Quart. **36** (1998),
  129–145, doi:10.1080/00150517.1998.12428948.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  doi:10.1002/9781118033067.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs, American Mathematical Society, 2003,
  doi:10.1090/surv/104.
-/

public section

namespace PaperLib.LinearRecurrence

/-! ### Belbachir–Rami–Szalay structural identity -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

private def sopronRemCoeff (ℓ : ℕ) (A f : ℕ → R) (k s : ℕ) : R :=
  if s < ℓ then f s else ∑ m ∈ Finset.Ico (s - ℓ) k, f m * A (s - m)

private lemma sopronRemCoeff_of_lt (ℓ : ℕ) (A f : ℕ → R) (k : ℕ) {s : ℕ} (hs : s < ℓ) :
    sopronRemCoeff ℓ A f k s = f s :=
  ite_eq_left hs

private lemma sopronRemCoeff_of_le (ℓ : ℕ) (A f : ℕ → R) (k : ℕ) {s : ℕ} (hs : ℓ ≤ s) :
    sopronRemCoeff ℓ A f k s = ∑ m ∈ Finset.Ico (s - ℓ) k, f m * A (s - m) :=
  ite_eq_right (Nat.not_lt.mpr hs)

private lemma sopronRemCoeff_self {ℓ : ℕ} {A f : ℕ → R}
    (hf : ∀ n, ℓ ≤ n → f n = ∑ i ∈ Finset.Icc 1 ℓ, A i * f (n - i)) (k : ℕ) :
    sopronRemCoeff ℓ A f k k = f k := by
  by_cases hk : k < ℓ
  · exact sopronRemCoeff_of_lt ℓ A f k hk
  · have hle : ℓ ≤ k := Nat.not_lt.mp hk
    rw [sopronRemCoeff_of_le ℓ A f k hle, hf k hle]
    have href :
        ∑ m ∈ Finset.Ico (k - ℓ) k, f m * A (k - m) =
          ∑ m ∈ Finset.Ico (k - ℓ) k, A (k - m) * f (k - (k - m)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := (Finset.mem_Ico.mp hm).2.le
      rw [Nat.sub_sub_self hmk, mul_comm]
    rw [href, Finset.sum_Ico_reflect (fun i ↦ A i * f (k - i)) (k - ℓ) (Nat.le_succ k)]
    have hlo : k + 1 - k = 1 := by omega
    have hhi : k + 1 - (k - ℓ) = ℓ + 1 := by omega
    rw [hlo, hhi, Finset.Ico_add_one_right_eq_Icc]

private lemma sopronRemCoeff_succ (ℓ : ℕ) (A f : ℕ → R) (k : ℕ) {s : ℕ} (hs : s < k + ℓ) :
    sopronRemCoeff ℓ A f (k + 1) s =
      sopronRemCoeff ℓ A f k s + if ℓ ≤ s then f k * A (s - k) else 0 := by
  by_cases hle : ℓ ≤ s
  · rw [sopronRemCoeff_of_le ℓ A f (k + 1) hle, sopronRemCoeff_of_le ℓ A f k hle, ite_eq_left hle]
    have hsk : s - ℓ ≤ k := by omega
    exact Finset.sum_Ico_succ_top hsk fun m ↦ f m * A (s - m)
  · have hlt : s < ℓ := Nat.not_le.mp hle
    rw [sopronRemCoeff_of_lt ℓ A f (k + 1) hlt, sopronRemCoeff_of_lt ℓ A f k hlt,
      ite_eq_right hle, add_zero]

private lemma sopronRemCoeff_succ_add (ℓ : ℕ) (A f : ℕ → R) (k : ℕ) :
    sopronRemCoeff ℓ A f (k + 1) (k + ℓ) = f k * A ℓ := by
  have hle : ℓ ≤ k + ℓ := Nat.le_add_left ℓ k
  rw [sopronRemCoeff_of_le ℓ A f (k + 1) hle, Nat.add_sub_cancel, Nat.Ico_succ_singleton,
    Finset.sum_singleton, Nat.add_sub_cancel_left]

private def sopronInv (ℓ : ℕ) (A w f G : ℕ → R) (n k : ℕ) : R :=
  (∑ s ∈ Finset.Ico k (k + ℓ), sopronRemCoeff ℓ A f k s * G (n + ℓ - s)) +
    (∑ j ∈ Finset.range (min k (ℓ - 1)),
      ∑ i ∈ Finset.Icc 1 (ℓ - 1 - j), f j * A i * G (n + ℓ - j - i)) +
    ∑ m ∈ Finset.range k, f m * w (n - m)

private lemma sopronInv_zero (ℓ : ℕ) (A w f G : ℕ → R) (n : ℕ) :
    sopronInv ℓ A w f G n 0 = ∑ j ∈ Finset.range ℓ, f j * G (n + ℓ - j) := by
  simp only [sopronInv, zero_add, Nat.zero_min, Finset.range_zero, Finset.sum_empty, add_zero,
    Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [sopronRemCoeff_of_lt ℓ A f 0 (Finset.mem_range.mp hs)]

private lemma sopronInv_step {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {A w f G : ℕ → R}
    (hf : ∀ n, ℓ ≤ n → f n = ∑ i ∈ Finset.Icc 1 ℓ, A i * f (n - i))
    (hG : ∀ n, ℓ ≤ n → G n = ∑ i ∈ Finset.Icc 1 ℓ, A i * G (n - i) + w (n - ℓ))
    {n k : ℕ} (hk : k ≤ n) :
    sopronInv ℓ A w f G n k = sopronInv ℓ A w f G n (k + 1) := by
  have hbot :
      ∑ s ∈ Finset.Ico k (k + ℓ), sopronRemCoeff ℓ A f k s * G (n + ℓ - s) =
        f k * G (n + ℓ - k) +
          ∑ s ∈ Finset.Ico (k + 1) (k + ℓ), sopronRemCoeff ℓ A f k s * G (n + ℓ - s) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k + ℓ), sopronRemCoeff_self hf k]
  have hGexp :
      f k * G (n + ℓ - k) =
        (∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ), f k * A (s - k) * G (n + ℓ - s)) +
          f k * w (n - k) := by
    rw [hG (n + ℓ - k) (by omega), mul_add, Finset.mul_sum]
    have hnk : n + ℓ - k - ℓ = n - k := by omega
    rw [hnk]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc]
    have hcongr :
        ∑ i ∈ Finset.Ico 1 (ℓ + 1), f k * (A i * G (n + ℓ - k - i)) =
          ∑ i ∈ Finset.Ico 1 (ℓ + 1), f k * A i * G (n + ℓ - k - i) :=
      Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
    have hshift :
        ∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ), f k * A (s - k) * G (n + ℓ - s) =
          ∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ), f k * A (s - k) * G (n + ℓ - k - (s - k)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs1 : k + 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hsub : n + ℓ - s = n + ℓ - k - (s - k) := by omega
      rw [hsub]
    have hIco : Finset.Ico (k + 1) (k + 1 + ℓ) = Finset.Ico (1 + k) (ℓ + 1 + k) := by
      congr 1 <;> omega
    rw [hcongr, hshift, hIco,
      Finset.sum_Ico_add_right_sub_eq (f := fun i ↦ f k * A i * G (n + ℓ - k - i))]
  have hsplit_ite :
      ∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ), f k * A (s - k) * G (n + ℓ - s) =
        (∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ),
          if s < ℓ then f k * A (s - k) * G (n + ℓ - s) else 0) +
        ∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ),
          if ℓ ≤ s then f k * A (s - k) * G (n + ℓ - s) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s < ℓ
    · simp [hs, Nat.not_le.mpr hs]
    · simp [hs, Nat.not_lt.mp hs]
  have hrem_next :
      (∑ s ∈ Finset.Ico (k + 1) (k + ℓ), sopronRemCoeff ℓ A f k s * G (n + ℓ - s)) +
        (∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ),
          if ℓ ≤ s then f k * A (s - k) * G (n + ℓ - s) else 0) =
      ∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ),
        sopronRemCoeff ℓ A f (k + 1) s * G (n + ℓ - s) := by
    have htop1 :
        ∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ),
            (if ℓ ≤ s then f k * A (s - k) * G (n + ℓ - s) else 0) =
          (∑ s ∈ Finset.Ico (k + 1) (k + ℓ),
            if ℓ ≤ s then f k * A (s - k) * G (n + ℓ - s) else 0) +
          f k * A ℓ * G (n + ℓ - (k + ℓ)) := by
      have hle_top : k + 1 ≤ k + ℓ := by omega
      have hsucc_eq : k + ℓ + 1 = k + 1 + ℓ := by omega
      rw [← hsucc_eq, Finset.sum_Ico_succ_top hle_top, ite_eq_left (Nat.le_add_left ℓ k),
        Nat.add_sub_cancel_left]
    have htop2 :
        ∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ), sopronRemCoeff ℓ A f (k + 1) s * G (n + ℓ - s) =
          (∑ s ∈ Finset.Ico (k + 1) (k + ℓ), sopronRemCoeff ℓ A f (k + 1) s * G (n + ℓ - s)) +
            f k * A ℓ * G (n + ℓ - (k + ℓ)) := by
      have hle_top : k + 1 ≤ k + ℓ := by omega
      have hsucc_eq : k + ℓ + 1 = k + 1 + ℓ := by omega
      rw [← hsucc_eq, Finset.sum_Ico_succ_top hle_top, sopronRemCoeff_succ_add]
    rw [htop1, htop2, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hlt : s < k + ℓ := (Finset.mem_Ico.mp hs).2
    rw [sopronRemCoeff_succ ℓ A f k hlt, add_mul]
    by_cases hle : ℓ ≤ s
    · simp [hle]
    · simp [hle]
  have hmid_next :
      (∑ j ∈ Finset.range (min k (ℓ - 1)),
        ∑ i ∈ Finset.Icc 1 (ℓ - 1 - j), f j * A i * G (n + ℓ - j - i)) +
      (∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ),
        if s < ℓ then f k * A (s - k) * G (n + ℓ - s) else 0) =
      ∑ j ∈ Finset.range (min (k + 1) (ℓ - 1)),
        ∑ i ∈ Finset.Icc 1 (ℓ - 1 - j), f j * A i * G (n + ℓ - j - i) := by
    by_cases hklt : k < ℓ - 1
    · have hmin1 : min k (ℓ - 1) = k := Nat.min_eq_left hklt.le
      have hmin2 : min (k + 1) (ℓ - 1) = k + 1 := Nat.min_eq_left hklt
      rw [hmin1, hmin2, Finset.sum_range_succ]
      congr 1
      have hcon : k + 1 ≤ ℓ ∧ ℓ ≤ k + 1 + ℓ := by omega
      rw [← Finset.sum_Ico_consecutive _ hcon.1 hcon.2]
      have hzero :
          ∑ s ∈ Finset.Ico ℓ (k + 1 + ℓ),
            (if s < ℓ then f k * A (s - k) * G (n + ℓ - s) else 0) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hsle : ℓ ≤ s := (Finset.mem_Ico.mp hs).1
        exact ite_eq_right (Nat.not_lt.mpr hsle)
      rw [hzero, add_zero]
      have hpart :
          ∑ s ∈ Finset.Ico (k + 1) ℓ,
              (if s < ℓ then f k * A (s - k) * G (n + ℓ - s) else 0) =
            ∑ s ∈ Finset.Ico (k + 1) ℓ, f k * A (s - k) * G (n + ℓ - k - (s - k)) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
        have hsub : n + ℓ - s = n + ℓ - k - (s - k) := by omega
        rw [ite_eq_left hs2, hsub]
      have hIco : Finset.Ico (k + 1) ℓ = Finset.Ico (1 + k) (ℓ - 1 - k + 1 + k) := by
        congr 1 <;> omega
      rw [hpart, ← Finset.Ico_add_one_right_eq_Icc, hIco,
        Finset.sum_Ico_add_right_sub_eq (f := fun i ↦ f k * A i * G (n + ℓ - k - i))]
    · have hkle : ℓ - 1 ≤ k := Nat.not_lt.mp hklt
      have hmin1 : min k (ℓ - 1) = ℓ - 1 := Nat.min_eq_right hkle
      have hmin2 : min (k + 1) (ℓ - 1) = ℓ - 1 := Nat.min_eq_right (Nat.le_succ_of_le hkle)
      rw [hmin1, hmin2]
      have hzero :
          ∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ),
            (if s < ℓ then f k * A (s - k) * G (n + ℓ - s) else 0) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hsge : ℓ ≤ s := by have := (Finset.mem_Ico.mp hs).1; omega
        exact ite_eq_right (Nat.not_lt.mpr hsge)
      rw [hzero, add_zero]
  have htail_next :
      (∑ m ∈ Finset.range k, f m * w (n - m)) + f k * w (n - k) =
        ∑ m ∈ Finset.range (k + 1), f m * w (n - m) :=
    (Finset.sum_range_succ (fun m ↦ f m * w (n - m)) k).symm
  calc
    sopronInv ℓ A w f G n k
        = (f k * G (n + ℓ - k) +
            ∑ s ∈ Finset.Ico (k + 1) (k + ℓ), sopronRemCoeff ℓ A f k s * G (n + ℓ - s)) +
          (∑ j ∈ Finset.range (min k (ℓ - 1)),
            ∑ i ∈ Finset.Icc 1 (ℓ - 1 - j), f j * A i * G (n + ℓ - j - i)) +
          ∑ m ∈ Finset.range k, f m * w (n - m) := by
          rw [sopronInv, hbot]
    _ = ((∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ), f k * A (s - k) * G (n + ℓ - s)) +
            f k * w (n - k) +
            ∑ s ∈ Finset.Ico (k + 1) (k + ℓ), sopronRemCoeff ℓ A f k s * G (n + ℓ - s)) +
          (∑ j ∈ Finset.range (min k (ℓ - 1)),
            ∑ i ∈ Finset.Icc 1 (ℓ - 1 - j), f j * A i * G (n + ℓ - j - i)) +
          ∑ m ∈ Finset.range k, f m * w (n - m) := by
          rw [hGexp]
    _ = ((∑ s ∈ Finset.Ico (k + 1) (k + ℓ), sopronRemCoeff ℓ A f k s * G (n + ℓ - s)) +
            ∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ),
              if ℓ ≤ s then f k * A (s - k) * G (n + ℓ - s) else 0) +
          ((∑ j ∈ Finset.range (min k (ℓ - 1)),
            ∑ i ∈ Finset.Icc 1 (ℓ - 1 - j), f j * A i * G (n + ℓ - j - i)) +
            ∑ s ∈ Finset.Ico (k + 1) (k + 1 + ℓ),
              if s < ℓ then f k * A (s - k) * G (n + ℓ - s) else 0) +
          ((∑ m ∈ Finset.range k, f m * w (n - m)) + f k * w (n - k)) := by
          rw [hsplit_ite]
          ac_rfl
    _ = sopronInv ℓ A w f G n (k + 1) := by
          rw [hrem_next, hmid_next, htail_next, sopronInv]

private lemma sopronInv_succ_n {ℓ : ℕ} {A w f G : ℕ → R} {n : ℕ} (hn : ℓ - 1 ≤ n) :
    sopronInv ℓ A w f G n (n + 1) =
      ∑ j ∈ Finset.range ℓ, ∑ i ∈ Finset.range (ℓ - j),
        f (n - j) * A (j + 1 + i) * G (ℓ - 1 - i) +
      ∑ j ∈ Finset.range (ℓ - 1), ∑ i ∈ Finset.Icc 1 (ℓ - 1 - j),
        f j * A i * G (n + ℓ - j - i) +
      ∑ j ∈ Finset.range (n + 1), f (n - j) * w j := by
  have hfirst :
      ∑ s ∈ Finset.Ico (n + 1) (n + 1 + ℓ), sopronRemCoeff ℓ A f (n + 1) s * G (n + ℓ - s) =
        ∑ j ∈ Finset.range ℓ, ∑ i ∈ Finset.range (ℓ - j),
          f (n - j) * A (j + 1 + i) * G (ℓ - 1 - i) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hlen : n + 1 + ℓ - (n + 1) = ℓ := by omega
    rw [hlen]
    have hshift :
        ∑ i ∈ Finset.range ℓ,
            sopronRemCoeff ℓ A f (n + 1) (n + 1 + i) * G (n + ℓ - (n + 1 + i)) =
          ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range (ℓ - i),
            f (n - j) * A (j + 1 + i) * G (ℓ - 1 - i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < ℓ := Finset.mem_range.mp hi
      have hge : ℓ ≤ n + 1 + i := by omega
      have hGidx : n + ℓ - (n + 1 + i) = ℓ - 1 - i := by omega
      rw [sopronRemCoeff_of_le ℓ A f (n + 1) hge, hGidx, Finset.sum_mul]
      have href :
          ∑ m ∈ Finset.Ico (n + 1 + i - ℓ) (n + 1), f m * A (n + 1 + i - m) =
            ∑ m ∈ Finset.Ico (n + 1 + i - ℓ) (n + 1),
              f (n - (n - m)) * A (n - m + 1 + i) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≤ n := by have := (Finset.mem_Ico.mp hm).2; omega
        have hsub : n + 1 + i - m = n - m + 1 + i := by omega
        rw [Nat.sub_sub_self hmn, hsub]
      have hreflect :
          ∑ m ∈ Finset.Ico (n + 1 + i - ℓ) (n + 1), f m * A (n + 1 + i - m) =
            ∑ j ∈ Finset.range (ℓ - i), f (n - j) * A (j + 1 + i) := by
        rw [href, Finset.sum_Ico_reflect (fun j ↦ f (n - j) * A (j + 1 + i))
          (n + 1 + i - ℓ) le_rfl]
        have hlo : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
        have hhi : n + 1 - (n + 1 + i - ℓ) = ℓ - i := by omega
        rw [hlo, hhi, Nat.Ico_zero_eq_range]
      rw [← Finset.sum_mul, hreflect, Finset.sum_mul]
    rw [hshift, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1⟩) (fun x ↦ ⟨x.2, x.1⟩)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
      omega
    · simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
      omega
  have hmin : min (n + 1) (ℓ - 1) = ℓ - 1 := Nat.min_eq_right (by omega)
  have htail :
      ∑ m ∈ Finset.range (n + 1), f m * w (n - m) =
        ∑ j ∈ Finset.range (n + 1), f (n - j) * w j := by
    have href :
        ∑ m ∈ Finset.range (n + 1), f m * w (n - m) =
          ∑ m ∈ Finset.range (n + 1), f (n - (n - m)) * w (n - m) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Nat.sub_sub_self hmn]
    rw [href]
    simpa [Nat.succ_sub_one] using
      Finset.sum_range_reflect (fun j ↦ f (n - j) * w j) (n + 1)
  rw [sopronInv, hfirst, hmin, htail]

/-- **Belbachir–Rami–Szalay structural identity**: for any commutative semiring `R`, positive
order `ℓ ≥ 1`, coefficient sequence `A`, forcing sequence `w`, homogeneous solution `f`, and
associated inhomogeneous solution `G`, the bilinear coupling identity holds for all `n ≥ ℓ - 1`. -/
theorem inhomogeneous_sopron_identity {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {A w f G : ℕ → R}
    (hf : ∀ n, ℓ ≤ n → f n = ∑ i ∈ Finset.Icc 1 ℓ, A i * f (n - i))
    (hG : ∀ n, ℓ ≤ n → G n = ∑ i ∈ Finset.Icc 1 ℓ, A i * G (n - i) + w (n - ℓ))
    {n : ℕ} (hn : ℓ - 1 ≤ n) :
    ∑ j ∈ Finset.range ℓ, f j * G (n + ℓ - j) =
      ∑ j ∈ Finset.range ℓ, ∑ i ∈ Finset.range (ℓ - j),
        f (n - j) * A (j + 1 + i) * G (ℓ - 1 - i) +
      ∑ j ∈ Finset.range (ℓ - 1), ∑ i ∈ Finset.Icc 1 (ℓ - 1 - j),
        f j * A i * G (n + ℓ - j - i) +
      ∑ j ∈ Finset.range (n + 1), f (n - j) * w j := by
  have hinv : ∀ k, k ≤ n + 1 → sopronInv ℓ A w f G n 0 = sopronInv ℓ A w f G n k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans (sopronInv_step hℓ hf hG (Nat.lt_succ_iff.mp hk))
  rw [← sopronInv_zero ℓ A w f G n, hinv (n + 1) le_rfl, sopronInv_succ_n hn]

/-- Convenience form of `PaperLib.LinearRecurrence.inhomogeneous_sopron_identity` for `ℓ ≤ n`. -/
theorem inhomogeneous_sopron_identity_of_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {A w f G : ℕ → R}
    (hf : ∀ n, ℓ ≤ n → f n = ∑ i ∈ Finset.Icc 1 ℓ, A i * f (n - i))
    (hG : ∀ n, ℓ ≤ n → G n = ∑ i ∈ Finset.Icc 1 ℓ, A i * G (n - i) + w (n - ℓ))
    {n : ℕ} (hn : ℓ ≤ n) :
    ∑ j ∈ Finset.range ℓ, f j * G (n + ℓ - j) =
      ∑ j ∈ Finset.range ℓ, ∑ i ∈ Finset.range (ℓ - j),
        f (n - j) * A (j + 1 + i) * G (ℓ - 1 - i) +
      ∑ j ∈ Finset.range (ℓ - 1), ∑ i ∈ Finset.Icc 1 (ℓ - 1 - j),
        f j * A i * G (n + ℓ - j - i) +
      ∑ j ∈ Finset.range (n + 1), f (n - j) * w j :=
  inhomogeneous_sopron_identity hℓ hf hG (Nat.le_trans (Nat.sub_le ℓ 1) hn)

/-! ### Unit-coefficient and constant-forcing specializations -/

/-- Unit-coefficient specialization with full forcing sum over `Finset.range n`: when
`A i = 1` on `1 ≤ i ≤ ℓ` and both `f` and `G` satisfy the standard `0, …, 0, 1` initial
conditions, `G n = ∑ j ∈ Finset.Ico (n - ℓ) n, f j + ∑ j ∈ Finset.range n, f (n - 1 - j) * w j`
for all `n ≥ ℓ`. -/
theorem inhomogeneous_unit_eq_sum_range {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {A w f G : ℕ → R} (hA : ∀ i ∈ Finset.Icc 1 ℓ, A i = 1)
    (hf : ∀ n, ℓ ≤ n → f n = ∑ i ∈ Finset.Icc 1 ℓ, A i * f (n - i))
    (hG : ∀ n, ℓ ≤ n → G n = ∑ i ∈ Finset.Icc 1 ℓ, A i * G (n - i) + w (n - ℓ))
    (hf_lt : ∀ j < ℓ - 1, f j = 0) (hf_eq : f (ℓ - 1) = 1)
    (hG_lt : ∀ j < ℓ - 1, G j = 0) (hG_eq : G (ℓ - 1) = 1)
    {n : ℕ} (hn : ℓ ≤ n) :
    G n = ∑ j ∈ Finset.Ico (n - ℓ) n, f j + ∑ j ∈ Finset.range n, f (n - 1 - j) * w j := by
  have hid := inhomogeneous_sopron_identity hℓ hf hG (n := n - 1) (by omega)
  have hlhs : ∑ j ∈ Finset.range ℓ, f j * G (n - 1 + ℓ - j) = G n := by
    rw [Finset.sum_eq_single (ℓ - 1)]
    · have hidx : n - 1 + ℓ - (ℓ - 1) = n := by omega
      rw [hf_eq, one_mul, hidx]
    · intro j hj hne
      have hjlt : j < ℓ - 1 := by
        have := Finset.mem_range.mp hj
        omega
      rw [hf_lt j hjlt, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  have hterm1 :
      ∑ j ∈ Finset.range ℓ, ∑ i ∈ Finset.range (ℓ - j),
          f (n - 1 - j) * A (j + 1 + i) * G (ℓ - 1 - i) =
        ∑ j ∈ Finset.Ico (n - ℓ) n, f j := by
    have hinner :
        ∑ j ∈ Finset.range ℓ, ∑ i ∈ Finset.range (ℓ - j),
            f (n - 1 - j) * A (j + 1 + i) * G (ℓ - 1 - i) =
          ∑ j ∈ Finset.range ℓ, f (n - 1 - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < ℓ := Finset.mem_range.mp hj
      rw [Finset.sum_eq_single 0]
      · have hjmem : j + 1 + 0 ∈ Finset.Icc 1 ℓ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Nat.sub_zero, hG_eq, hA _ hjmem, mul_one, mul_one]
      · intro i hi hne
        have hilt : ℓ - 1 - i < ℓ - 1 := by
          have := Finset.mem_range.mp hi
          omega
        rw [hG_lt (ℓ - 1 - i) hilt, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    rw [hinner, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_reflect f 0 (by omega : ℓ ≤ n - 1 + 1)]
    have hlo : n - 1 + 1 - ℓ = n - ℓ := by omega
    have hhi : n - 1 + 1 - 0 = n := by omega
    rw [hlo, hhi]
  have hterm2 :
      ∑ j ∈ Finset.range (ℓ - 1), ∑ i ∈ Finset.Icc 1 (ℓ - 1 - j),
          f j * A i * G (n - 1 + ℓ - j - i) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hf_lt j (Finset.mem_range.mp hj), zero_mul, zero_mul]
  have hlen : n - 1 + 1 = n := by omega
  rw [hlhs, hterm1, hterm2, add_zero, hlen] at hid
  exact hid

/-- Unit-coefficient specialization with truncated forcing sum: for `ℓ ≤ n`,
`G n = ∑ j ∈ Finset.Ico (n - ℓ) n, f j + ∑ j ∈ Finset.range (n - ℓ + 1), f (n - 1 - j) * w j`. -/
theorem inhomogeneous_unit_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {A w f G : ℕ → R} (hA : ∀ i ∈ Finset.Icc 1 ℓ, A i = 1)
    (hf : ∀ n, ℓ ≤ n → f n = ∑ i ∈ Finset.Icc 1 ℓ, A i * f (n - i))
    (hG : ∀ n, ℓ ≤ n → G n = ∑ i ∈ Finset.Icc 1 ℓ, A i * G (n - i) + w (n - ℓ))
    (hf_lt : ∀ j < ℓ - 1, f j = 0) (hf_eq : f (ℓ - 1) = 1)
    (hG_lt : ∀ j < ℓ - 1, G j = 0) (hG_eq : G (ℓ - 1) = 1)
    {n : ℕ} (hn : ℓ ≤ n) :
    G n =
      ∑ j ∈ Finset.Ico (n - ℓ) n, f j +
        ∑ j ∈ Finset.range (n - ℓ + 1), f (n - 1 - j) * w j := by
  rw [inhomogeneous_unit_eq_sum_range hℓ hA hf hG hf_lt hf_eq hG_lt hG_eq hn]
  congr 1
  have hle : n - ℓ + 1 ≤ n := by omega
  rw [← Finset.sum_range_add_sum_Ico (fun j ↦ f (n - 1 - j) * w j) hle]
  have htail : ∑ j ∈ Finset.Ico (n - ℓ + 1) n, f (n - 1 - j) * w j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have hjlt : n - 1 - j < ℓ - 1 := by omega
    rw [hf_lt (n - 1 - j) hjlt, zero_mul]
  rw [htail, add_zero]

private lemma unit_sum_Ico_eq_self {ℓ : ℕ} {A f : ℕ → R}
    (hA : ∀ i ∈ Finset.Icc 1 ℓ, A i = 1)
    (hf : ∀ n, ℓ ≤ n → f n = ∑ i ∈ Finset.Icc 1 ℓ, A i * f (n - i))
    {n : ℕ} (hn : ℓ ≤ n) :
    ∑ j ∈ Finset.Ico (n - ℓ) n, f j = f n := by
  rw [hf n hn]
  have hcoeff : ∑ i ∈ Finset.Icc 1 ℓ, A i * f (n - i) = ∑ i ∈ Finset.Icc 1 ℓ, f (n - i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hA i hi, one_mul]
  rw [hcoeff, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_reflect f 1 (by omega : ℓ + 1 ≤ n + 1)]
  have hlo : n + 1 - (ℓ + 1) = n - ℓ := by omega
  have hhi : n + 1 - 1 = n := by omega
  rw [hlo, hhi]

/-- Unit-coefficient specialization expressed directly via `f n`: for `ℓ ≤ n`,
`G n = f n + ∑ j ∈ Finset.range (n - ℓ + 1), f (n - 1 - j) * w j`. -/
theorem inhomogeneous_unit_eq_add {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {A w f G : ℕ → R} (hA : ∀ i ∈ Finset.Icc 1 ℓ, A i = 1)
    (hf : ∀ n, ℓ ≤ n → f n = ∑ i ∈ Finset.Icc 1 ℓ, A i * f (n - i))
    (hG : ∀ n, ℓ ≤ n → G n = ∑ i ∈ Finset.Icc 1 ℓ, A i * G (n - i) + w (n - ℓ))
    (hf_lt : ∀ j < ℓ - 1, f j = 0) (hf_eq : f (ℓ - 1) = 1)
    (hG_lt : ∀ j < ℓ - 1, G j = 0) (hG_eq : G (ℓ - 1) = 1)
    {n : ℕ} (hn : ℓ ≤ n) :
    G n = f n + ∑ j ∈ Finset.range (n - ℓ + 1), f (n - 1 - j) * w j := by
  rw [inhomogeneous_unit_eq hℓ hA hf hG hf_lt hf_eq hG_lt hG_eq hn,
    unit_sum_Ico_eq_self hA hf hn]

/-- Constant-forcing specialization for unit coefficients: if `w m = w₀` for all `m ≤ n - ℓ`, then
`G n = ∑ j ∈ Finset.Ico (n - ℓ) n, f j + w₀ * ∑ j ∈ Finset.range n, f j` for `n ≥ ℓ`. -/
theorem inhomogeneous_unit_const_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {A w f G : ℕ → R} {w₀ : R} (hA : ∀ i ∈ Finset.Icc 1 ℓ, A i = 1)
    (hf : ∀ n, ℓ ≤ n → f n = ∑ i ∈ Finset.Icc 1 ℓ, A i * f (n - i))
    (hG : ∀ n, ℓ ≤ n → G n = ∑ i ∈ Finset.Icc 1 ℓ, A i * G (n - i) + w (n - ℓ))
    (hf_lt : ∀ j < ℓ - 1, f j = 0) (hf_eq : f (ℓ - 1) = 1)
    (hG_lt : ∀ j < ℓ - 1, G j = 0) (hG_eq : G (ℓ - 1) = 1)
    {n : ℕ} (hn : ℓ ≤ n) (hw : ∀ m ≤ n - ℓ, w m = w₀) :
    G n = ∑ j ∈ Finset.Ico (n - ℓ) n, f j + w₀ * ∑ j ∈ Finset.range n, f j := by
  rw [inhomogeneous_unit_eq hℓ hA hf hG hf_lt hf_eq hG_lt hG_eq hn]
  congr 1
  have hconst :
      ∑ j ∈ Finset.range (n - ℓ + 1), f (n - 1 - j) * w j =
        w₀ * ∑ j ∈ Finset.range (n - ℓ + 1), f (n - 1 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n - ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hw j hjle, mul_comm]
  have hpad :
      ∑ j ∈ Finset.range (n - ℓ + 1), f (n - 1 - j) = ∑ j ∈ Finset.range n, f (n - 1 - j) := by
    have hle : n - ℓ + 1 ≤ n := by omega
    rw [← Finset.sum_range_add_sum_Ico (fun j ↦ f (n - 1 - j)) hle]
    have hzero : ∑ j ∈ Finset.Ico (n - ℓ + 1) n, f (n - 1 - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      exact hf_lt (n - 1 - j) (by omega)
    rw [hzero, add_zero]
  rw [hconst, hpad]
  congr 1
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using Finset.sum_range_reflect f n

/-- Constant-forcing specialization expressed directly via `f n`: if `w m = w₀` for all `m ≤ n - ℓ`,
then `G n = f n + w₀ * ∑ j ∈ Finset.range n, f j` for `n ≥ ℓ`. -/
theorem inhomogeneous_unit_const_eq_add {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {A w f G : ℕ → R} {w₀ : R} (hA : ∀ i ∈ Finset.Icc 1 ℓ, A i = 1)
    (hf : ∀ n, ℓ ≤ n → f n = ∑ i ∈ Finset.Icc 1 ℓ, A i * f (n - i))
    (hG : ∀ n, ℓ ≤ n → G n = ∑ i ∈ Finset.Icc 1 ℓ, A i * G (n - i) + w (n - ℓ))
    (hf_lt : ∀ j < ℓ - 1, f j = 0) (hf_eq : f (ℓ - 1) = 1)
    (hG_lt : ∀ j < ℓ - 1, G j = 0) (hG_eq : G (ℓ - 1) = 1)
    {n : ℕ} (hn : ℓ ≤ n) (hw : ∀ m ≤ n - ℓ, w m = w₀) :
    G n = f n + w₀ * ∑ j ∈ Finset.range n, f j := by
  rw [inhomogeneous_unit_const_eq hℓ hA hf hG hf_lt hf_eq hG_lt hG_eq hn hw,
    unit_sum_Ico_eq_self hA hf hn]

private lemma sum_Ico_eq_sum_Icc_one_mul {ℓ : ℕ} (u : ℕ → R) {n : ℕ} (hn : ℓ ≤ n) :
    ∑ j ∈ Finset.Ico (n - ℓ) n, u j = ∑ i ∈ Finset.Icc 1 ℓ, (1 : R) * u (n - i) := by
  simp only [one_mul, ← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_Ico_reflect u 1 (by omega : ℓ + 1 ≤ n + 1)]
  have hlo : n + 1 - (ℓ + 1) = n - ℓ := by omega
  have hhi : n + 1 - 1 = n := by omega
  rw [hlo, hhi]

/-- Direct interval-recurrence version of `PaperLib.LinearRecurrence.inhomogeneous_unit_eq_add`
for sequences satisfying `f n = ∑ j ∈ Finset.Ico (n - ℓ) n, f j` and
`G n = ∑ j ∈ Finset.Ico (n - ℓ) n, G j + w (n - ℓ)` for `n ≥ ℓ`. -/
theorem inhomogeneous_sum_Ico_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {w f G : ℕ → R}
    (hf : ∀ n, ℓ ≤ n → f n = ∑ j ∈ Finset.Ico (n - ℓ) n, f j)
    (hG : ∀ n, ℓ ≤ n → G n = ∑ j ∈ Finset.Ico (n - ℓ) n, G j + w (n - ℓ))
    (hf_lt : ∀ j < ℓ - 1, f j = 0) (hf_eq : f (ℓ - 1) = 1)
    (hG_lt : ∀ j < ℓ - 1, G j = 0) (hG_eq : G (ℓ - 1) = 1)
    {n : ℕ} (hn : ℓ ≤ n) :
    G n = f n + ∑ j ∈ Finset.range (n - ℓ + 1), f (n - 1 - j) * w j := by
  refine inhomogeneous_unit_eq_add hℓ (A := fun _ ↦ 1) (fun _ _ ↦ rfl)
    (fun m hm ↦ (hf m hm).trans (sum_Ico_eq_sum_Icc_one_mul f hm))
    (fun m hm ↦ ?_) hf_lt hf_eq hG_lt hG_eq hn
  rw [hG m hm, sum_Ico_eq_sum_Icc_one_mul G hm]

/-- Direct interval-recurrence version of
`PaperLib.LinearRecurrence.inhomogeneous_unit_const_eq`: if `w m = w₀` for all `m ≤ n - ℓ`, then
`G n = ∑ j ∈ Finset.Ico (n - ℓ) n, f j + w₀ * ∑ j ∈ Finset.range n, f j` for `n ≥ ℓ`. -/
theorem inhomogeneous_sum_Ico_const_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {w f G : ℕ → R} {w₀ : R}
    (hf : ∀ n, ℓ ≤ n → f n = ∑ j ∈ Finset.Ico (n - ℓ) n, f j)
    (hG : ∀ n, ℓ ≤ n → G n = ∑ j ∈ Finset.Ico (n - ℓ) n, G j + w (n - ℓ))
    (hf_lt : ∀ j < ℓ - 1, f j = 0) (hf_eq : f (ℓ - 1) = 1)
    (hG_lt : ∀ j < ℓ - 1, G j = 0) (hG_eq : G (ℓ - 1) = 1)
    {n : ℕ} (hn : ℓ ≤ n) (hw : ∀ m ≤ n - ℓ, w m = w₀) :
    G n = ∑ j ∈ Finset.Ico (n - ℓ) n, f j + w₀ * ∑ j ∈ Finset.range n, f j := by
  refine inhomogeneous_unit_const_eq hℓ (A := fun _ ↦ 1) (fun _ _ ↦ rfl)
    (fun m hm ↦ (hf m hm).trans (sum_Ico_eq_sum_Icc_one_mul f hm))
    (fun m hm ↦ ?_) hf_lt hf_eq hG_lt hG_eq hn hw
  rw [hG m hm, sum_Ico_eq_sum_Icc_one_mul G hm]

/-- Direct interval-recurrence version of
`PaperLib.LinearRecurrence.inhomogeneous_unit_const_eq_add`: if `w m = w₀` for all `m ≤ n - ℓ`,
then `G n = f n + w₀ * ∑ j ∈ Finset.range n, f j` for `n ≥ ℓ`. -/
theorem inhomogeneous_sum_Ico_const_eq_add {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {w f G : ℕ → R} {w₀ : R}
    (hf : ∀ n, ℓ ≤ n → f n = ∑ j ∈ Finset.Ico (n - ℓ) n, f j)
    (hG : ∀ n, ℓ ≤ n → G n = ∑ j ∈ Finset.Ico (n - ℓ) n, G j + w (n - ℓ))
    (hf_lt : ∀ j < ℓ - 1, f j = 0) (hf_eq : f (ℓ - 1) = 1)
    (hG_lt : ∀ j < ℓ - 1, G j = 0) (hG_eq : G (ℓ - 1) = 1)
    {n : ℕ} (hn : ℓ ≤ n) (hw : ∀ m ≤ n - ℓ, w m = w₀) :
    G n = f n + w₀ * ∑ j ∈ Finset.range n, f j := by
  rw [inhomogeneous_sum_Ico_const_eq hℓ hf hG hf_lt hf_eq hG_lt hG_eq hn hw, hf n hn]

end CommSemiring

end PaperLib.LinearRecurrence
