/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Discrete Fourier Unitaries, Phase-Torus Orthogonality, and Birthday Collision Bounds

This module develops reusable discrete Fourier, phase-torus, and combinatorial collision tools for
finite-dimensional passive linear optics under standard Lean axioms:

1. **Roots-of-unity phase factors and discrete Fourier / phase-torus unitaries**: the $M$-th
   root-of-unity phase factor `PaperLib.LinearOptics.phaseFactor`, the $r \times r$ unitary discrete
   Fourier transform `PaperLib.LinearOptics.dftMatrix` / `PaperLib.LinearOptics.dftUnitary`,
   diagonal discrete phase-torus matrices `PaperLib.LinearOptics.phaseDiagMatrix` /
   `PaperLib.LinearOptics.phaseDiagUnitary`, and contiguous subblock embeddings
   `PaperLib.LinearOptics.subblockMatrix` / `PaperLib.LinearOptics.subblockUnitary` into `Fin m`
   with $*$-algebraic homomorphism laws.
2. **Discrete phase-torus monomial orthogonality**: exact cancellation of off-diagonal phase
   monomial products averaged over $(\mathbb{Z} / M\mathbb{Z})^r$
   (`PaperLib.LinearOptics.discrete_phase_orthog_mod` and
   `PaperLib.LinearOptics.discrete_phase_orthog`).
3. **Binomial falling moments, birthday collision bounds, and Scheffé's identity**: binomial weights
   `PaperLib.LinearOptics.binomialProb`, normalization and first/second falling moments, the
   no-collision ratio inequality `PaperLib.LinearOptics.one_sub_choose_mul_factorial_div_pow_le`,
   its binomial expectation bound `PaperLib.LinearOptics.sum_binomialProb_collision_le`, Scheffé's
   finite $\ell_1$ positive-part identity `PaperLib.LinearOptics.scheffe_l1_eq_sum_pos`, and a
   concrete $r = 3$ non-vacuity witness `PaperLib.LinearOptics.witnessPhaseRandomization_threeMode`.

## Main declarations

* `PaperLib.LinearOptics.phaseFactor`, `PaperLib.LinearOptics.phaseFactor_def`,
  `PaperLib.LinearOptics.norm_phaseFactor`, `PaperLib.LinearOptics.star_phaseFactor_mul_self`,
  `PaperLib.LinearOptics.sum_phaseFactor_pow`: $M$-th root-of-unity phase factors and character
  orthogonality sums.
* `PaperLib.LinearOptics.dftMatrix`, `PaperLib.LinearOptics.dftUnitary`,
  `PaperLib.LinearOptics.dftMatrix_col_zero`, `PaperLib.LinearOptics.dftMatrix_conjTranspose_mul`,
  `PaperLib.LinearOptics.dftMatrix_mul_conjTranspose`: $r \times r$ discrete Fourier transform
  matrix and unitary group element.
* `PaperLib.LinearOptics.phaseDiagMatrix`, `PaperLib.LinearOptics.phaseDiagUnitary`,
  `PaperLib.LinearOptics.phaseDiagMatrix_conjTranspose_mul`,
  `PaperLib.LinearOptics.phaseDiagMatrix_mul_conjTranspose`: diagonal root-of-unity phase unitaries.
* `PaperLib.LinearOptics.subblockMatrix`, `PaperLib.LinearOptics.subblockUnitary`,
  `PaperLib.LinearOptics.subblockMatrix_one`, `PaperLib.LinearOptics.subblockMatrix_mul`,
  `PaperLib.LinearOptics.subblockMatrix_conjTranspose`: contiguous subblock $*$-homomorphic matrix
  and unitary embeddings into `Fin m`.
* `PaperLib.LinearOptics.discrete_phase_orthog_mod`, `PaperLib.LinearOptics.discrete_phase_orthog`:
  discrete phase-torus monomial orthogonality over `Fin r → Fin M` and `Fin r → Fin (r + 1)`.
* `PaperLib.LinearOptics.binomialProb`, `PaperLib.LinearOptics.sum_binomialProb_eq_one`,
  `PaperLib.LinearOptics.sum_binomialProb_mul_self`,
  `PaperLib.LinearOptics.sum_binomialProb_mul_desc_two`,
  `PaperLib.LinearOptics.choose_mul_factorial_le_pow`,
  `PaperLib.LinearOptics.one_sub_choose_mul_factorial_div_pow_le`,
  `PaperLib.LinearOptics.sum_binomialProb_collision_le`,
  `PaperLib.LinearOptics.scheffe_l1_eq_sum_pos`,
  `PaperLib.LinearOptics.witnessPhaseRandomization_threeMode`: binomial falling moments, birthday
  collision bounds, Scheffé's $\ell_1$ identity, and concrete $r = 3$ witness.
-/

public section

open scoped Matrix

namespace PaperLib.LinearOptics

/-! ### 1. Discrete Fourier Unitary, Phase-Torus Matrices, and Subblock Embedding -/

section PhaseAndDFTUnitaries

private lemma star_exp_I_mul_ofReal (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-(Complex.I * (x : ℂ))) := by
  rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf

private lemma exp_I_mul_ofReal_cancel (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) * Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  rw [star_exp_I_mul_ofReal, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma sum_root_of_unity_eq {M : ℕ} (hM : 0 < M) {d : ℤ}
    (hd_lo : -(M : ℤ) < d) (hd_hi : d < M) :
    (∑ a : Fin M,
        (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ))) ^ (a : ℕ)) =
      if d = 0 then (M : ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ))
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ w ^ a) M]
  by_cases hd : d = 0
  · subst hd; simp [w]
  · rw [ite_eq_right hd]
    have hw_ne : w ≠ 1 := by
      intro hw1; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hw1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk1 : (d : ℂ) / (M : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI <| by
        calc (2 * Real.pi * Complex.I) * ((d : ℂ) / (M : ℂ))
            = 2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
      have hk_int : d = k * (M : ℤ) := Int.cast_injective (α := ℂ) (by
        rw [Int.cast_mul, Int.cast_natCast]; exact (div_eq_iff hM_ne).mp hk1)
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · nlinarith [show k ≤ -1 by omega]
      · exact hd (by simpa using hk_int)
      · nlinarith [show 1 ≤ k by omega]
    have hwM : w ^ M = 1 := by
      dsimp only [w]; rw [← Complex.exp_nat_mul, show (M : ℂ) *
        (2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ)) = (d : ℂ) * (2 * Real.pi * Complex.I) by
          field_simp [hM_ne], Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hw_ne M, hwM, sub_self, zero_div]

/-- Discrete $M$-th root-of-unity phase factor $\exp(2 \pi i t / M) \in \mathbb{C}$
(totalized to `1` when `M = 0`). -/
noncomputable def phaseFactor (M t : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) / (M : ℝ) : ℝ) : ℂ))

theorem phaseFactor_def (M t : ℕ) :
    phaseFactor M t = Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) / (M : ℝ) : ℝ) : ℂ)) :=
  by rfl

@[simp, grind =]
theorem phaseFactor_zero_right (M : ℕ) : phaseFactor M 0 = 1 := by simp [phaseFactor_def]

@[simp, grind =]
theorem phaseFactor_zero_left (t : ℕ) : phaseFactor 0 t = 1 := by simp [phaseFactor_def]

/-- Multiplicativity of `phaseFactor M` in the discrete phase index. -/
theorem phaseFactor_add (M s t : ℕ) :
    phaseFactor M (s + t) = phaseFactor M s * phaseFactor M t := by
  rw [phaseFactor_def, phaseFactor_def, phaseFactor_def, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Natural-number powers of `phaseFactor M t` shift the discrete angle by multiplication. -/
theorem phaseFactor_pow (M t k : ℕ) :
    (phaseFactor M t) ^ k = phaseFactor M (t * k) := by
  rw [phaseFactor_def, phaseFactor_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Every discrete phase factor lies on the complex unit circle. -/
@[simp]
theorem norm_phaseFactor (M t : ℕ) : ‖phaseFactor M t‖ = 1 := by
  rw [phaseFactor_def, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

theorem phaseFactor_ne_zero (M t : ℕ) : phaseFactor M t ≠ 0 := by
  rw [phaseFactor_def]; exact Complex.exp_ne_zero _

/-- Unit-modulus cancellation `star (phaseFactor M t) * phaseFactor M t = 1`. -/
@[grind =]
theorem star_phaseFactor_mul_self (M t : ℕ) :
    star (phaseFactor M t) * phaseFactor M t = 1 := by
  rw [phaseFactor_def]; exact exp_I_mul_ofReal_cancel _

/-- Unit-modulus cancellation `phaseFactor M t * star (phaseFactor M t) = 1`. -/
@[grind =]
theorem phaseFactor_mul_star_self (M t : ℕ) :
    phaseFactor M t * star (phaseFactor M t) = 1 := by
  rw [mul_comm]; exact star_phaseFactor_mul_self M t

@[simp, grind =]
theorem conj_phaseFactor_mul_self (M t : ℕ) :
    (starRingEnd ℂ) (phaseFactor M t) * phaseFactor M t = 1 := by
  rw [← RCLike.star_def]; exact star_phaseFactor_mul_self M t

@[simp, grind =]
theorem phaseFactor_mul_conj_self (M t : ℕ) :
    phaseFactor M t * (starRingEnd ℂ) (phaseFactor M t) = 1 := by
  rw [← RCLike.star_def]; exact phaseFactor_mul_star_self M t

/-- Character sum of `k`-th powers of $M$-th roots of unity: equals `M` when `M ∣ k` and `0`
otherwise. -/
theorem sum_phaseFactor_pow {M : ℕ} (hM : 0 < M) (k : ℕ) :
    (∑ t : Fin M, (phaseFactor M t.1) ^ k) = if M ∣ k then (M : ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hterm : ∀ t : Fin M, (phaseFactor M t.1) ^ k = w ^ (t : ℕ) := fun t ↦ by
    dsimp only [w]; rw [phaseFactor_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hterm]; rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ w ^ t) M]
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hw1 : w = 1 := by
      dsimp only [w]
      rw [show 2 * Real.pi * Complex.I * ((M * q : ℕ) : ℂ) / (M : ℂ) =
          ((q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hM_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hw1]
  · have hw_ne : w ≠ 1 := by
      intro hw1; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hw1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm1 : (k : ℂ) / (M : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI <| by
        calc (2 * Real.pi * Complex.I) * ((k : ℂ) / (M : ℂ))
            = 2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
      have hm_int : (k : ℤ) = (M : ℤ) * m := Int.cast_injective (α := ℂ) (by
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_comm]
        exact (div_eq_iff hM_ne).mp hm1)
      exact hdiv (Int.ofNat_dvd.mp ⟨m, hm_int⟩)
    have hwM : w ^ M = 1 := by
      dsimp only [w]; rw [← Complex.exp_nat_mul, show (M : ℂ) *
        (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) = ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hM_ne], Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hw_ne M, hwM, sub_self, zero_div]

/-- Character sum of `k`-th powers of $M$-th roots of unity for `k < M`. -/
theorem sum_phaseFactor_pow_of_lt {M : ℕ} (hM : 0 < M) {k : ℕ} (hk : k < M) :
    (∑ t : Fin M, (phaseFactor M t.1) ^ k) = if k = 0 then (M : ℂ) else 0 := by
  rw [sum_phaseFactor_pow hM k]
  have hdvd_iff : M ∣ k ↔ k = 0 :=
    ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h hk, fun h ↦ by subst h; exact dvd_zero M⟩
  by_cases hk0 : k = 0 <;> [simp [hk0]; simp [hk0, mt hdvd_iff.mp hk0]]

/-- Single-mode orthogonality of discrete phase powers for exponents `a, b < M`. -/
theorem sum_phaseFactor_pow_mul_star_pow {M : ℕ} (hM : 0 < M) {a b : ℕ}
    (ha : a < M) (hb : b < M) :
    (∑ t : Fin M, (phaseFactor M t.1) ^ a * star ((phaseFactor M t.1) ^ b)) =
      if a = b then (M : ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (M : ℂ))
  have hfac : ∀ t : Fin M,
      (phaseFactor M t.1) ^ a * star ((phaseFactor M t.1) ^ b) = w ^ (t : ℕ) := fun t ↦ by
    dsimp only [w]; rw [phaseFactor_def, star_pow, star_exp_I_mul_ofReal, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hfac]; rw [sum_root_of_unity_eq hM (by omega) (by omega)]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, show ((a : ℤ) - (b : ℤ)) ≠ 0 by omega]

/-- The $r \times r$ unitary discrete Fourier transform matrix with $(a, b)$ entry
$r^{-1/2} \exp(2 \pi i a b / r)$. -/
noncomputable def dftMatrix (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b : Fin r ↦ (((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi * ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) / (r : ℝ) : ℝ) : ℂ))

theorem dftMatrix_def (r : ℕ) :
    dftMatrix r = Matrix.of fun a b : Fin r ↦ (((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp
        (Complex.I * ((2 * Real.pi * ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) / (r : ℝ) : ℝ) : ℂ)) :=
  by rfl

@[simp, grind =]
theorem dftMatrix_apply (r : ℕ) (a b : Fin r) :
    dftMatrix r a b = (((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp
        (Complex.I * ((2 * Real.pi * ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) / (r : ℝ) : ℝ) : ℂ)) :=
  by rfl

/-- Expression of `dftMatrix r a b` in terms of `phaseFactor r (a * b)`. -/
theorem dftMatrix_apply_eq_phaseFactor (r : ℕ) (a b : Fin r) :
    dftMatrix r a b = (((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) * phaseFactor r (a.1 * b.1) := by
  rw [dftMatrix_apply, phaseFactor_def]; congr 2; push_cast; ring

/-- Symmetry of the discrete Fourier transform matrix: `(dftMatrix r)ᵀ = dftMatrix r`. -/
theorem dftMatrix_transpose (r : ℕ) : (dftMatrix r)ᵀ = dftMatrix r := by
  ext a b; simp only [Matrix.transpose_apply, dftMatrix_apply]; congr 2; ring

/-- Column `0` of `dftMatrix r` is the uniform vector `((Real.sqrt r)⁻¹ : ℂ)`. -/
theorem dftMatrix_col_zero (r : ℕ) [NeZero r] (a : Fin r) :
    dftMatrix r a 0 = (((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) := by simp [dftMatrix_apply]

/-- Row `0` of `dftMatrix r` is the uniform vector `((Real.sqrt r)⁻¹ : ℂ)`. -/
theorem dftMatrix_row_zero (r : ℕ) [NeZero r] (b : Fin r) :
    dftMatrix r 0 b = (((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) := by simp [dftMatrix_apply]

/-- Orthonormality of the columns of `dftMatrix r`: `(dftMatrix r)ᴴ * dftMatrix r = 1`. -/
theorem dftMatrix_conjTranspose_mul (r : ℕ) : (dftMatrix r)ᴴ * dftMatrix r = 1 := by
  ext i j; have hr_pos : 0 < r := i.pos
  have hrC_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftMatrix_apply, Matrix.one_apply]
  have hsqrt : star ((((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ)) * (((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) =
      (((r : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg r)]
  let d : ℤ := (j : ℤ) - (i : ℤ)
  have hterm : ∀ a : Fin r,
      star ((((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I *
          ((2 * Real.pi * ((a : ℕ) : ℝ) * ((i : ℕ) : ℝ) / (r : ℝ) : ℝ) : ℂ))) *
        ((((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I *
          ((2 * Real.pi * ((a : ℕ) : ℝ) * ((j : ℕ) : ℝ) / (r : ℝ) : ℝ) : ℂ))) =
        (((r : ℝ)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (r : ℂ))) ^ (a : ℕ) := fun a ↦ by
    calc _ = (star ((((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ)) * (((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ)) *
            (star (Complex.exp _) * Complex.exp _) := by rw [star_mul']; ring
      _ = _ := by
          rw [hsqrt, star_exp_I_mul_ofReal, ← Complex.exp_add, ← Complex.exp_nat_mul]
          congr 2; dsimp only [d]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_root_of_unity_eq (d := d) hr_pos (by dsimp [d]; have := i.2; omega)
    (by dsimp [d]; have := j.2; omega)]
  have hd0 : d = 0 ↔ i = j :=
    ⟨fun h ↦ Fin.ext (by dsimp only [d] at h; omega), fun h ↦ by subst h; simp [d]⟩
  by_cases hij : i = j <;> [simp [hij, hd0.mpr hij, hrC_ne]; simp [hij, mt hd0.mp hij]]

/-- The $r \times r$ discrete Fourier transform element of `Matrix.unitaryGroup (Fin r) ℂ`. -/
noncomputable def dftUnitary (r : ℕ) : Matrix.unitaryGroup (Fin r) ℂ :=
  ⟨dftMatrix r, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact dftMatrix_conjTranspose_mul r⟩

/-- Orthonormality of the rows of `dftMatrix r`: `dftMatrix r * (dftMatrix r)ᴴ = 1`. -/
theorem dftMatrix_mul_conjTranspose (r : ℕ) : dftMatrix r * (dftMatrix r)ᴴ = 1 := by
  have hmem := (Matrix.mem_unitaryGroup_iff).mp (dftUnitary r).2
  simpa [dftUnitary, Matrix.star_eq_conjTranspose] using hmem

@[simp, grind =]
theorem dftUnitary_coe (r : ℕ) :
    (dftUnitary r : Matrix (Fin r) (Fin r) ℂ) = dftMatrix r := by rfl

theorem dftUnitary_apply (r : ℕ) (a b : Fin r) :
    (dftUnitary r : Matrix (Fin r) (Fin r) ℂ) a b = dftMatrix r a b := by rfl

/-- Diagonal root-of-unity phase matrix $\mathrm{diag}(\exp(2 \pi i \theta_j / M))$ on `Fin r`. -/
noncomputable def phaseDiagMatrix (r M : ℕ) (θ : Fin r → Fin M) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal fun j : Fin r ↦ phaseFactor M (θ j).1

theorem phaseDiagMatrix_def (r M : ℕ) (θ : Fin r → Fin M) :
    phaseDiagMatrix r M θ = Matrix.diagonal fun j : Fin r ↦ phaseFactor M (θ j).1 := by rfl

@[simp, grind =]
theorem phaseDiagMatrix_apply (r M : ℕ) (θ : Fin r → Fin M) (a b : Fin r) :
    phaseDiagMatrix r M θ a b = if a = b then phaseFactor M (θ a).1 else 0 := by
  simp [phaseDiagMatrix_def, Matrix.diagonal_apply]

/-- At the zero phase tuple, `phaseDiagMatrix` equals the identity matrix. -/
theorem phaseDiagMatrix_zero (r M : ℕ) [NeZero M] :
    phaseDiagMatrix r M (fun _ ↦ 0) = 1 := by
  ext a b; simp [phaseDiagMatrix_apply, Matrix.one_apply]

/-- Orthonormality of the columns of `phaseDiagMatrix`. -/
theorem phaseDiagMatrix_conjTranspose_mul (r M : ℕ) (θ : Fin r → Fin M) :
    (phaseDiagMatrix r M θ)ᴴ * phaseDiagMatrix r M θ = 1 := by
  ext a b
  simp only [phaseDiagMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]; exact star_phaseFactor_mul_self M (θ a).1
  · simp [hab]

/-- Diagonal root-of-unity phase unitary element of `Matrix.unitaryGroup (Fin r) ℂ`. -/
noncomputable def phaseDiagUnitary (r M : ℕ) (θ : Fin r → Fin M) :
    Matrix.unitaryGroup (Fin r) ℂ :=
  ⟨phaseDiagMatrix r M θ, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact phaseDiagMatrix_conjTranspose_mul r M θ⟩

/-- Orthonormality of the rows of `phaseDiagMatrix`. -/
theorem phaseDiagMatrix_mul_conjTranspose (r M : ℕ) (θ : Fin r → Fin M) :
    phaseDiagMatrix r M θ * (phaseDiagMatrix r M θ)ᴴ = 1 := by
  have hmem := (Matrix.mem_unitaryGroup_iff).mp (phaseDiagUnitary r M θ).2
  simpa [phaseDiagUnitary, Matrix.star_eq_conjTranspose] using hmem

@[simp, grind =]
theorem phaseDiagUnitary_coe (r M : ℕ) (θ : Fin r → Fin M) :
    (phaseDiagUnitary r M θ : Matrix (Fin r) (Fin r) ℂ) = phaseDiagMatrix r M θ := by rfl

theorem phaseDiagUnitary_apply (r M : ℕ) (θ : Fin r → Fin M) (a b : Fin r) :
    (phaseDiagUnitary r M θ : Matrix (Fin r) (Fin r) ℂ) a b = phaseDiagMatrix r M θ a b := by rfl

/-- Embed an $r \times r$ matrix `V` into the contiguous mode block `{k, ..., k + r - 1}` of
`Fin m`, acting as the identity outside that block. -/
noncomputable def subblockMatrix (m k r : ℕ) (V : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j : Fin m ↦
    if _hi : k ≤ i.1 ∧ i.1 < k + r then
      if _hj : k ≤ j.1 ∧ j.1 < k + r then V ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ else 0
    else if i = j then 1 else 0

theorem subblockMatrix_def (m k r : ℕ) (V : Matrix (Fin r) (Fin r) ℂ) :
    subblockMatrix m k r V = Matrix.of fun i j : Fin m ↦
      if _hi : k ≤ i.1 ∧ i.1 < k + r then
        if _hj : k ≤ j.1 ∧ j.1 < k + r then V ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ else 0
      else if i = j then 1 else 0 := by rfl

@[simp, grind =]
theorem subblockMatrix_apply (m k r : ℕ) (V : Matrix (Fin r) (Fin r) ℂ) (i j : Fin m) :
    subblockMatrix m k r V i j =
      if _hi : k ≤ i.1 ∧ i.1 < k + r then
        if _hj : k ≤ j.1 ∧ j.1 < k + r then V ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ else 0
      else if i = j then 1 else 0 := by rfl

/-- Embedding the $r \times r$ identity matrix yields the $m \times m$ identity matrix. -/
@[simp]
theorem subblockMatrix_one (m k r : ℕ) :
    subblockMatrix m k r 1 = 1 := by
  ext i j; rw [subblockMatrix_apply, Matrix.one_apply]
  by_cases hi : k ≤ i.1 ∧ i.1 < k + r
  · by_cases hj : k ≤ j.1 ∧ j.1 < k + r
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · have hne : (⟨i.1 - k, by omega⟩ : Fin r) ≠ ⟨j.1 - k, by omega⟩ :=
          fun heq ↦ hij (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        simp [hi, hj, hij, hne]
    · have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
      simp [hi, hj, hij]
  · simp [hi]

/-- `subblockMatrix` commutes with conjugate transposition. -/
theorem subblockMatrix_conjTranspose (m k r : ℕ) (V : Matrix (Fin r) (Fin r) ℂ) :
    (subblockMatrix m k r V)ᴴ = subblockMatrix m k r Vᴴ := by
  ext i j; simp only [Matrix.conjTranspose_apply, subblockMatrix_apply]
  by_cases hi : k ≤ i.1 ∧ i.1 < k + r
  · by_cases hj : k ≤ j.1 ∧ j.1 < k + r
    · simp [hi, hj]
    · simp [hi, hj, show j ≠ i from fun heq ↦ hj (heq ▸ hi)]
  · by_cases hj : k ≤ j.1 ∧ j.1 < k + r
    · simp [hi, hj, show i ≠ j from fun heq ↦ hi (heq ▸ hj)]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hi, hj, hij, Ne.symm hij]

/-- When the target block `{k, ..., k + r - 1}` fits inside `Fin m` (`k + r ≤ m`),
`subblockMatrix m k r` is multiplicative:
`subblockMatrix m k r (U * V) = subblockMatrix m k r U * subblockMatrix m k r V`. -/
theorem subblockMatrix_mul (m k r : ℕ) (h : k + r ≤ m) (U V : Matrix (Fin r) (Fin r) ℂ) :
    subblockMatrix m k r (U * V) = subblockMatrix m k r U * subblockMatrix m k r V := by
  ext i j; rw [Matrix.mul_apply, subblockMatrix_apply]
  by_cases hi : k ≤ i.1 ∧ i.1 < k + r
  · by_cases hj : k ≤ j.1 ∧ j.1 < k + r
    · simp only [hi, hj, Matrix.mul_apply]
      rw [← Finset.sum_subset (Finset.filter_subset (fun a : Fin m ↦ k ≤ a.1 ∧ a.1 < k + r)
        Finset.univ) (fun a _ ha ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp [subblockMatrix_apply, hi, ha])]
      exact Finset.sum_nbij (fun c : Fin r ↦ (⟨k + c.1, by omega⟩ : Fin m))
        (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        (fun a ha ↦ have ha' := (Finset.mem_filter.mp ha).2
          ⟨⟨a.1 - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun c _ ↦ by
          have hc : k ≤ k + c.1 ∧ k + c.1 < k + r := by omega
          simp [subblockMatrix_apply, hi, hj, hc])
    · simp only [hi, hj]
      refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
      by_cases ha : k ≤ a.1 ∧ a.1 < k + r <;> simp [subblockMatrix_apply, hi, hj, ha]
  · by_cases hj : k ≤ j.1 ∧ j.1 < k + r
    · have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
      simp only [hi, ↓reduceDIte, ite_eq_right hij]
      refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
      by_cases ha : k ≤ a.1 ∧ a.1 < k + r
      · simp [subblockMatrix_apply, hi, ha, show i ≠ a from fun heq ↦ hi (heq ▸ ha)]
      · simp [subblockMatrix_apply, ha, show a ≠ j from fun heq ↦ ha (heq ▸ hj)]
    · simp only [hi, ↓reduceDIte]; symm; rw [Finset.sum_eq_single i]
      · simp [subblockMatrix_apply, hi]
      · intro a _ hai; simp [subblockMatrix_apply, hi, hai.symm]
      · simp

/-- Unitary block embedding of `V ∈ Matrix.unitaryGroup (Fin r) ℂ` into `{k, ..., k + r - 1}` of
`Fin m` for `k + r ≤ m`. -/
noncomputable def subblockUnitary (m k r : ℕ) (h : k + r ≤ m)
    (V : Matrix.unitaryGroup (Fin r) ℂ) : Matrix.unitaryGroup (Fin m) ℂ :=
  ⟨subblockMatrix m k r (V : Matrix (Fin r) (Fin r) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, subblockMatrix_conjTranspose,
      ← subblockMatrix_mul m k r h, ← Matrix.star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem V.2, subblockMatrix_one]⟩

@[simp, grind =]
theorem subblockUnitary_coe (m k r : ℕ) (h : k + r ≤ m) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    (subblockUnitary m k r h V : Matrix (Fin m) (Fin m) ℂ) =
      subblockMatrix m k r (V : Matrix (Fin r) (Fin r) ℂ) := by rfl

theorem subblockUnitary_apply (m k r : ℕ) (h : k + r ≤ m)
    (V : Matrix.unitaryGroup (Fin r) ℂ) (i j : Fin m) :
    (subblockUnitary m k r h V : Matrix (Fin m) (Fin m) ℂ) i j =
      subblockMatrix m k r (V : Matrix (Fin r) (Fin r) ℂ) i j := by rfl

@[simp]
theorem subblockUnitary_one (m k r : ℕ) (h : k + r ≤ m) :
    subblockUnitary m k r h 1 = 1 :=
  Subtype.ext (subblockMatrix_one m k r)

/-- Group homomorphism property of `subblockUnitary` on `Matrix.unitaryGroup (Fin r) ℂ`. -/
theorem subblockUnitary_mul (m k r : ℕ) (h : k + r ≤ m)
    (U V : Matrix.unitaryGroup (Fin r) ℂ) :
    subblockUnitary m k r h (U * V) = subblockUnitary m k r h U * subblockUnitary m k r h V :=
  Subtype.ext (subblockMatrix_mul m k r h _ _)

end PhaseAndDFTUnitaries

/-! ### 2. Discrete Phase-Torus Monomial Orthogonality -/

section DiscretePhaseOrthogonality

/-- **Discrete phase-torus monomial orthogonality (general modulus $M > 0$)**: averaging the
monomial product $\prod_{j < r} \omega_M^{\theta_j a_j} \overline{\omega_M^{\theta_j b_j}}$ over
all $\theta \in (\mathbb{Z} / M\mathbb{Z})^r$ for occupation vectors $a, b : \mathrm{Fin}\, r \to
\mathbb{N}$ bounded below $M$ yields $M^r$ if $a = b$ and $0$ otherwise. -/
theorem discrete_phase_orthog_mod (r M : ℕ) (hM : 0 < M) (a b : Fin r → ℕ)
    (ha : ∀ j, a j < M) (hb : ∀ j, b j < M) :
    (∑ θ : Fin r → Fin M,
      ∏ j : Fin r,
        (phaseFactor M (θ j).1) ^ (a j) * star ((phaseFactor M (θ j).1) ^ (b j))) =
      if a = b then ((M : ℂ) ^ r) else 0 := by
  rw [← Fintype.prod_sum
    (fun j (t : Fin M) ↦ (phaseFactor M t.1) ^ (a j) * star ((phaseFactor M t.1) ^ (b j)))]
  simp_rw [fun j ↦ sum_phaseFactor_pow_mul_star_pow hM (ha j) (hb j)]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right hab]
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin r, a j ≠ b j := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)

/-- **Discrete phase-torus monomial orthogonality at modulus $r + 1$**: for occupation vectors
`a b : Fin r → ℕ` with coordinatewise bound `≤ r`, summing over `θ : Fin r → Fin (r + 1)` isolates
the diagonal `a = b` with weight `(r + 1) ^ r` and annihilates all off-diagonal pairs `a ≠ b`. -/
theorem discrete_phase_orthog (r : ℕ) (a b : Fin r → ℕ) (ha : ∀ j, a j ≤ r)
    (hb : ∀ j, b j ≤ r) :
    (∑ θ : Fin r → Fin (r + 1),
      ∏ j : Fin r,
        (phaseFactor (r + 1) (θ j).1) ^ (a j) * star ((phaseFactor (r + 1) (θ j).1) ^ (b j))) =
      if a = b then (((r + 1 : ℕ) : ℂ) ^ r) else 0 :=
  discrete_phase_orthog_mod r (r + 1) (Nat.succ_pos r) a b
    (fun j ↦ Nat.lt_succ_of_le (ha j)) (fun j ↦ Nat.lt_succ_of_le (hb j))

end DiscretePhaseOrthogonality

/-! ### 3. Binomial Falling Moments, Birthday Collision Ratio Bound, and Scheffé's Identity -/

section BinomialMomentsAndCollisionBounds

/-- Binomial survival weight $\binom{r}{l} \eta^l (1 - \eta)^{r - l}$. -/
noncomputable def binomialProb (r : ℕ) (η : ℝ) (l : ℕ) : ℝ :=
  (Nat.choose r l : ℝ) * η ^ l * (1 - η) ^ (r - l)

theorem binomialProb_def (r : ℕ) (η : ℝ) (l : ℕ) :
    binomialProb r η l = (Nat.choose r l : ℝ) * η ^ l * (1 - η) ^ (r - l) := by rfl

/-- `binomialProb r η l` vanishes outside the support `l ≤ r`. -/
theorem binomialProb_of_gt {r l : ℕ} (hl : r < l) (η : ℝ) :
    binomialProb r η l = 0 := by
  rw [binomialProb_def, Nat.choose_eq_zero_of_lt hl]; simp

/-- Binomial probabilities are nonnegative whenever `0 ≤ η ≤ 1`. -/
theorem binomialProb_nonneg (r : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (l : ℕ) :
    0 ≤ binomialProb r η l := by
  rw [binomialProb_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hη0 _))
    (pow_nonneg (sub_nonneg.mpr hη1) _)

/-- Binomial probabilities over `l ∈ {0, ..., r}` sum to `1`. -/
theorem sum_binomialProb_eq_one (r : ℕ) (η : ℝ) :
    ∑ l : Fin (r + 1), binomialProb r η l = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ ↦ binomialProb r η l) (r + 1)]
  have h := (Commute.add_pow (Commute.all η (1 - η)) r).symm
  rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun l _ ↦ by rw [binomialProb_def]; ring).trans h

/-- Individual binomial probabilities are bounded above by `1` whenever `0 ≤ η ≤ 1`. -/
theorem binomialProb_le_one (r : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (l : ℕ) :
    binomialProb r η l ≤ 1 := by
  by_cases hl : l ≤ r
  · rw [← sum_binomialProb_eq_one r η]
    exact Finset.single_le_sum (f := fun j : Fin (r + 1) ↦ binomialProb r η j.1)
      (fun j _ ↦ binomialProb_nonneg r hη0 hη1 j.1) (Finset.mem_univ ⟨l, Nat.lt_succ_of_le hl⟩)
  · rw [binomialProb_of_gt (by omega) η]; exact zero_le_one

/-- First binomial moment `∑ l, binomialProb r η l * l = r * η`. -/
theorem sum_binomialProb_mul_self (r : ℕ) (η : ℝ) :
    ∑ l : Fin (r + 1), binomialProb r η l * (l : ℝ) = (r : ℝ) * η := by
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ ↦ binomialProb r η l * (l : ℝ)) (r + 1)]
  rcases r with _ | r'
  · simp
  · rw [Finset.sum_range_succ']
    have h0 : binomialProb (r' + 1) η 0 * ((0 : ℕ) : ℝ) = 0 := by simp
    rw [h0, add_zero]
    have hterm : ∀ j ∈ Finset.range (r' + 1),
        binomialProb (r' + 1) η (j + 1) * (((j + 1 : ℕ) : ℝ)) =
          ((r' + 1 : ℕ) : ℝ) * η * binomialProb r' η j := fun j _ ↦ by
      have hch := congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.add_one_mul_choose_eq r' j)
      push_cast at hch
      rw [binomialProb_def, binomialProb_def, Nat.succ_sub_succ_eq_sub]
      calc (Nat.choose (r' + 1) (j + 1) : ℝ) * η ^ (j + 1) * (1 - η) ^ (r' - j) *
              (((j + 1 : ℕ) : ℝ))
          = ((Nat.choose (r' + 1) (j + 1) : ℝ) * ((j : ℝ) + 1)) *
              (η ^ j * η) * (1 - η) ^ (r' - j) := by push_cast; rw [pow_succ]; ring
        _ = (((r' : ℝ) + 1) * (Nat.choose r' j : ℝ)) *
              (η ^ j * η) * (1 - η) ^ (r' - j) := by rw [← hch]
        _ = ((r' + 1 : ℕ) : ℝ) * η *
              ((Nat.choose r' j : ℝ) * η ^ j * (1 - η) ^ (r' - j)) := by push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum1 := sum_binomialProb_eq_one r' η
    rw [Fin.sum_univ_eq_sum_range (fun l : ℕ ↦ binomialProb r' η l) (r' + 1)] at hsum1
    rw [hsum1, mul_one]

/-- Second falling binomial moment
`∑ l, binomialProb r η l * (l * (l - 1)) = r * (r - 1) * η ^ 2`. -/
theorem sum_binomialProb_mul_desc_two (r : ℕ) (η : ℝ) :
    ∑ l : Fin (r + 1), binomialProb r η l * ((l : ℝ) * ((l : ℝ) - 1)) =
      (r : ℝ) * ((r : ℝ) - 1) * η ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun l : ℕ ↦ binomialProb r η l * ((l : ℝ) * ((l : ℝ) - 1))) (r + 1)]
  rcases r with _ | _ | r'
  · simp
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : binomialProb (r' + 1 + 1) η 0 * (((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1)) = 0 := by simp
    have h1 : binomialProb (r' + 1 + 1) η (0 + 1) *
        (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1)) = 0 := by simp
    rw [h0, h1, add_zero, add_zero]
    have hterm : ∀ j ∈ Finset.range (r' + 1),
        binomialProb (r' + 1 + 1) η (j + 1 + 1) *
            (((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1)) =
          ((r' + 1 + 1 : ℕ) : ℝ) * (((r' + 1 + 1 : ℕ) : ℝ) - 1) * η ^ 2 * binomialProb r' η j := by
      intro j _
      have hch : Nat.choose (r' + 2) (j + 2) * (j + 2) * (j + 1) =
          (r' + 2) * (r' + 1) * Nat.choose r' j := by
        calc Nat.choose (r' + 2) (j + 2) * (j + 2) * (j + 1)
            = ((r' + 2) * Nat.choose (r' + 1) (j + 1)) * (j + 1) := by
                rw [Nat.add_one_mul_choose_eq (r' + 1) (j + 1)]
          _ = (r' + 2) * ((r' + 1) * Nat.choose r' j) := by
                rw [mul_assoc, Nat.add_one_mul_choose_eq r' j]
          _ = (r' + 2) * (r' + 1) * Nat.choose r' j := by ring
      have hchR := congrArg (fun n : ℕ ↦ (n : ℝ)) hch; push_cast at hchR
      rw [binomialProb_def, binomialProb_def, show r' + 1 + 1 - (j + 1 + 1) = r' - j by omega,
        show r' + 1 + 1 = r' + 2 by ring]
      calc _ = ((Nat.choose (r' + 2) (j + 2) : ℝ) * ((j : ℝ) + 2) * ((j : ℝ) + 1)) *
              η ^ (j + 2) * (1 - η) ^ (r' - j) := by push_cast; ring
        _ = (((r' : ℝ) + 2) * ((r' : ℝ) + 1) * (Nat.choose r' j : ℝ)) *
              (η ^ j * η ^ 2) * (1 - η) ^ (r' - j) := by rw [hchR, pow_add]
        _ = _ := by push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum1 := sum_binomialProb_eq_one r' η
    rw [Fin.sum_univ_eq_sum_range (fun l : ℕ ↦ binomialProb r' η l) (r' + 1)] at hsum1
    rw [hsum1, mul_one]

private lemma prod_one_sub_ge_one_sub_sum (l : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    1 - ∑ j ∈ Finset.range l, f j ≤ ∏ j ∈ Finset.range l, (1 - f j) := by
  have h01 : ∀ k, 0 ≤ ∏ j ∈ Finset.range k, (1 - f j) ∧
      ∏ j ∈ Finset.range k, (1 - f j) ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]; have hk := hf k
      exact ⟨mul_nonneg ih.1 (sub_nonneg.mpr hk.2), by nlinarith⟩
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hfl := hf l; have hP := h01 l; nlinarith

private lemma two_mul_sum_range (l : ℕ) :
    2 * ∑ j ∈ Finset.range l, (j : ℝ) = (l : ℝ) * ((l : ℝ) - 1) := by
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Falling-factorial bound $\binom{r}{l} l! \le r^l$ in $\mathbb{R}$. -/
theorem choose_mul_factorial_le_pow (r l : ℕ) :
    (Nat.choose r l : ℝ) * (l.factorial : ℝ) ≤ (r : ℝ) ^ l := by
  have hnat : Nat.choose r l * l.factorial ≤ r ^ l := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc ∏ i ∈ Finset.range l, (r - i) ≤ ∏ _i ∈ Finset.range l, r :=
          Finset.prod_le_prod fun i _ ↦ Nat.sub_le r i
      _ = r ^ l := by simp
  exact_mod_cast hnat

/-- **Birthday collision ratio bound**: for `0 < r` and `l ≤ r`, the collision probability
$1 - \binom{r}{l} l! / r^l$ of $l$ uniform draws from $r$ bins is at most $l (l - 1) / (2 r)$. -/
theorem one_sub_choose_mul_factorial_div_pow_le {r l : ℕ} (hr : 0 < r) (hl : l ≤ r) :
    1 - ((Nat.choose r l : ℝ) * (l.factorial : ℝ)) / ((r : ℝ) ^ l) ≤
      (l : ℝ) * ((l : ℝ) - 1) / (2 * (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdesc : ((Nat.choose r l : ℝ) * (l.factorial : ℝ)) / ((r : ℝ) ^ l) =
      ∏ j ∈ Finset.range l, (1 - (j : ℝ) / (r : ℝ)) := by
    have hnat : Nat.choose r l * l.factorial = ∏ j ∈ Finset.range l, (r - j) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hreal : (Nat.choose r l : ℝ) * (l.factorial : ℝ) =
        ∏ j ∈ Finset.range l, ((r : ℝ) - (j : ℝ)) := by
      have hcast := congrArg (fun x : ℕ ↦ (x : ℝ)) hnat; push_cast at hcast; rw [hcast]
      exact Finset.prod_congr rfl fun j hj ↦ Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hl)
    rw [hreal, show (r : ℝ) ^ l = ∏ _j ∈ Finset.range l, (r : ℝ) by simp,
      ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hr_pos.ne']
  rw [hdesc]
  let f : ℕ → ℝ := fun j ↦ if j < r then (j : ℝ) / (r : ℝ) else 1
  have hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := fun j ↦ by
    dsimp only [f]; split_ifs with hj
    · exact ⟨div_nonneg (Nat.cast_nonneg _) hr_pos.le,
        (div_le_one hr_pos).mpr (Nat.cast_le.mpr hj.le)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hprod_eq : ∏ j ∈ Finset.range l, (1 - (j : ℝ) / (r : ℝ)) =
      ∏ j ∈ Finset.range l, (1 - f j) := Finset.prod_congr rfl fun j hj ↦ by
    simp [f, show j < r from (Finset.mem_range.mp hj).trans_le hl]
  have hsum_eq : ∑ j ∈ Finset.range l, f j = (∑ j ∈ Finset.range l, (j : ℝ)) / (r : ℝ) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [f, div_eq_mul_inv, show j < r from (Finset.mem_range.mp hj).trans_le hl]
  have hle := prod_one_sub_ge_one_sub_sum l f hf
  rw [← hprod_eq, hsum_eq] at hle
  have h2 := two_mul_sum_range l
  have hdiv : (∑ j ∈ Finset.range l, (j : ℝ)) / (r : ℝ) =
      (l : ℝ) * ((l : ℝ) - 1) / (2 * (r : ℝ)) := by field_simp [hr_pos.ne']; linarith [h2]
  linarith

/-- **Binomial-averaged birthday collision bound**: averaging the collision probability
$1 - \binom{r}{l} l! / r^l$ against `binomialProb r η` for `0 ≤ η ≤ 1` yields at most
$\eta^2 r / 2$. -/
theorem sum_binomialProb_collision_le (r : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∑ l : Fin (r + 1),
        binomialProb r η l.1 *
          (1 - ((Nat.choose r l.1 : ℝ) * (l.1.factorial : ℝ)) / ((r : ℝ) ^ l.1)) ≤
      η ^ 2 * (r : ℝ) / 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · refine (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
      (one_sub_choose_mul_factorial_div_pow_le hr_pos (Nat.le_of_lt_succ l.2))
      (binomialProb_nonneg r hη0 hη1 l.1)).trans ?_
    have hfactor : (∑ l : Fin (r + 1),
        binomialProb r η l.1 * ((l.1 : ℝ) * ((l.1 : ℝ) - 1) / (2 * (r : ℝ)))) =
        (∑ l : Fin (r + 1), binomialProb r η l.1 * ((l.1 : ℝ) * ((l.1 : ℝ) - 1))) /
          (2 * (r : ℝ)) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [div_eq_mul_inv]; ring
    rw [hfactor, sum_binomialProb_mul_desc_two]
    have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg η]

/-- **Scheffé's finite $\ell_1$ identity**: for any two functions `p q : α → ℝ` on a finite type
whose sums both equal `1`, half the $\ell_1$ distance `(1 / 2) * ∑ x, |p x - q x|` equals the
positive-part sum `∑ x, max (p x - q x) 0`. -/
theorem scheffe_l1_eq_sum_pos {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    (1 / 2 : ℝ) * ∑ x : α, |p x - q x| = ∑ x : α, max (p x - q x) 0 := by
  have hpoint : ∀ x : α, |p x - q x| = 2 * max (p x - q x) 0 - (p x - q x) := fun x ↦ by
    rcases le_total (p x - q x) 0 with h | h <;>
      [rw [abs_of_nonpos h, max_eq_right h]; rw [abs_of_nonneg h, max_eq_left h]] <;> ring
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hq, sub_self, sub_zero]; ring

end BinomialMomentsAndCollisionBounds

/-! ### 4. Concrete Three-Mode Phase-Randomization and Birthday Collision Witness -/

section Witnesses

/-- Concrete non-degenerate `r = 3` witness verifying:
1. $3 \times 3$ discrete Fourier transform unitarity `(dftMatrix 3)ᴴ * dftMatrix 3 = 1`,
2. discrete phase-torus monomial orthogonality on `Fin 3 → Fin 4` distinguishing equal occupation
   vectors (`![1, 1, 0]` vs `![1, 1, 0]`, sum `4^3 = 64`) from distinct occupation vectors
   (`![2, 0, 0]` vs `![1, 1, 0]`, sum `0`),
3. exact equality in the birthday collision bound at `r = 3, l = 2` (`1 - 6 / 9 = 1 / 3`), and
4. strictness of the birthday collision bound at `r = 3, l = 3` (`1 - 6 / 27 = 7 / 9 < 1`). -/
theorem witnessPhaseRandomization_threeMode :
    (dftMatrix 3)ᴴ * dftMatrix 3 = 1 ∧
    (∑ θ : Fin 3 → Fin 4,
      ∏ j : Fin 3,
        (phaseFactor 4 (θ j).1) ^ (![1, 1, 0] j) *
          star ((phaseFactor 4 (θ j).1) ^ (![1, 1, 0] j))) = (64 : ℂ) ∧
    (∑ θ : Fin 3 → Fin 4,
      ∏ j : Fin 3,
        (phaseFactor 4 (θ j).1) ^ (![2, 0, 0] j) *
          star ((phaseFactor 4 (θ j).1) ^ (![1, 1, 0] j))) = 0 ∧
    1 - ((Nat.choose 3 2 : ℝ) * ((2 : ℕ).factorial : ℝ)) / ((3 : ℝ) ^ 2) = 1 / 3 ∧
    (2 : ℝ) * ((2 : ℝ) - 1) / (2 * (3 : ℝ)) = 1 / 3 ∧
    1 - ((Nat.choose 3 3 : ℝ) * ((3 : ℕ).factorial : ℝ)) / ((3 : ℝ) ^ 3) = 7 / 9 ∧
    1 - ((Nat.choose 3 3 : ℝ) * ((3 : ℕ).factorial : ℝ)) / ((3 : ℝ) ^ 3) <
      (3 : ℝ) * ((3 : ℝ) - 1) / (2 * (3 : ℝ)) := by
  have hb110 : ∀ j : Fin 3, (![1, 1, 0] : Fin 3 → ℕ) j ≤ 3 := fun j ↦ by fin_cases j <;> decide
  have hb200 : ∀ j : Fin 3, (![2, 0, 0] : Fin 3 → ℕ) j ≤ 3 := fun j ↦ by fin_cases j <;> decide
  have hne : (![2, 0, 0] : Fin 3 → ℕ) ≠ ![1, 1, 0] := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  refine ⟨dftMatrix_conjTranspose_mul 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [discrete_phase_orthog 3 ![1, 1, 0] ![1, 1, 0] hb110 hb110, ite_eq_left rfl]; norm_num
  · rw [discrete_phase_orthog 3 ![2, 0, 0] ![1, 1, 0] hb200 hb110, ite_eq_right hne]
  · norm_num [Nat.factorial]
  · norm_num
  · norm_num [Nat.factorial]
  · norm_num [Nat.factorial]

end Witnesses

end PaperLib.LinearOptics
