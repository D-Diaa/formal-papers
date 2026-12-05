module

public import PaperLib.Analysis.Sobolev.PeriodicStrip.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spectral Decomposition of the Linearized Stratified Boussinesq System on a Strip

This module develops the modal spectral algebra for the linearized stratified Boussinesq
equations on the horizontally periodic strip $\Omega_k = \mathbb{T}^k \times [-1, 1]$ with
horizontal damping exponent $\alpha \in \mathbb{N}$ (focusing on $\alpha \in \{0, 1\}$).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace StratifiedBoussinesq

open scoped Matrix ComplexConjugate

/-! ### 1. Modal Leray Projection Matrix -/

/-- The `(k + 1)`-component spectral wavevector `(2π n_0, ..., 2π n_{k-1}, i (π/2) q)`
associated with a strip Fourier mode `(n, q)`. -/
noncomputable def modalWaveVec {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : Fin (k + 1) → ℂ :=
  Fin.snoc (fun j ↦ (StripFourier.horizFreq n j : ℂ)) (Complex.I * (StripFourier.vertFreq q : ℂ))

theorem modalWaveVec_def {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    modalWaveVec n q = Fin.snoc (fun j ↦ (StripFourier.horizFreq n j : ℂ))
      (Complex.I * (StripFourier.vertFreq q : ℂ)) := by rfl

@[simp] theorem modalWaveVec_castSucc {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (j : Fin k) :
    modalWaveVec n q (Fin.castSucc j) = (StripFourier.horizFreq n j : ℂ) := by
  rw [modalWaveVec_def, Fin.snoc_castSucc]

@[simp] theorem modalWaveVec_last {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    modalWaveVec n q (Fin.last k) = Complex.I * (StripFourier.vertFreq q : ℂ) := by
  rw [modalWaveVec_def, Fin.snoc_last]

/-- Squared Euclidean norm of `modalWaveVec n q` equals `StripFourier.modeFreqSq n q`. -/
theorem sum_modalWaveVec_mul_star {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    (∑ i : Fin (k + 1), modalWaveVec n q i * star (modalWaveVec n q i)) =
      (StripFourier.modeFreqSq n q : ℂ) := by
  rw [Fin.sum_univ_castSucc, StripFourier.modeFreqSq_def, StripFourier.horizFreqSq_def]
  simp only [modalWaveVec_castSucc, modalWaveVec_last, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  have hlast : Complex.I * (StripFourier.vertFreq q : ℂ) *
      ((StripFourier.vertFreq q : ℂ) * -Complex.I) = (StripFourier.vertFreq q : ℂ) ^ 2 := by
    calc _ = -(Complex.I * Complex.I) * (StripFourier.vertFreq q : ℂ) ^ 2 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hlast]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem sum_star_mul_modalWaveVec {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    (∑ i : Fin (k + 1), star (modalWaveVec n q i) * modalWaveVec n q i) =
      (StripFourier.modeFreqSq n q : ℂ) := by simpa [mul_comm] using sum_modalWaveVec_mul_star n q

/-- Modal Leray projection matrix $\mathbb{P}(\eta)$ on $\mathbb{C}^{k+1}$. For `(0, 0)` it is
the identity matrix, and for `(n, q) ≠ (0, 0)` it is the orthogonal projection onto the
hyperplane orthogonal to `modalWaveVec n q`. -/
noncomputable def lerayProj {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  if n = 0 ∧ q = 0 then 1
  else 1 - ((StripFourier.modeFreqSq n q : ℂ)⁻¹) •
    Matrix.of (fun i j ↦ modalWaveVec n q i * star (modalWaveVec n q j))

theorem lerayProj_def {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    lerayProj n q = if n = 0 ∧ q = 0 then 1
      else 1 - ((StripFourier.modeFreqSq n q : ℂ)⁻¹) •
        Matrix.of (fun i j ↦ modalWaveVec n q i * star (modalWaveVec n q j)) := by rfl

@[simp] theorem lerayProj_zero {k : ℕ} : lerayProj (0 : Fin k → ℤ) 0 = 1 := by
  simp [lerayProj_def]

theorem lerayProj_of_ne_zero {k : ℕ} {n : Fin k → ℤ} {q : ℕ} (h : n ≠ 0 ∨ q ≠ 0) :
    lerayProj n q = 1 - ((StripFourier.modeFreqSq n q : ℂ)⁻¹) •
      Matrix.of (fun i j ↦ modalWaveVec n q i * star (modalWaveVec n q j)) := by
  have hnot : ¬(n = 0 ∧ q = 0) := fun ⟨hn, hq⟩ ↦ h.elim (· hn) (· hq)
  simp [lerayProj_def, hnot]

theorem lerayProj_apply {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (i j : Fin (k + 1)) :
    lerayProj n q i j = if n = 0 ∧ q = 0 then (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j
      else (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j - (StripFourier.modeFreqSq n q : ℂ)⁻¹ *
        (modalWaveVec n q i * star (modalWaveVec n q j)) := by
  rw [lerayProj_def]; split_ifs <;> simp

/-- The modal Leray projection matrix is Hermitian for every mode `(n, q)`. -/
theorem lerayProj_isHermitian {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : (lerayProj n q).IsHermitian := by
  by_cases h0 : n = 0 ∧ q = 0
  · simp [lerayProj_def, h0, Matrix.isHermitian_one]
  · rw [Matrix.IsHermitian]; ext i j
    simp only [Matrix.conjTranspose_apply, lerayProj_apply, h0, ↓reduceIte, star_sub, star_mul,
      star_inv₀, star_star]
    have h1 : star ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) j i) =
        (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j := by simp [Matrix.one_apply, eq_comm]
    have h2 : star (StripFourier.modeFreqSq n q : ℂ) = (StripFourier.modeFreqSq n q : ℂ) := by
      simp
    rw [h1, h2]; ring

/-- The modal Leray projection matrix is idempotent: `P(η) * P(η) = P(η)`. -/
theorem lerayProj_mul_self {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    lerayProj n q * lerayProj n q = lerayProj n q := by
  by_cases h0 : n = 0 ∧ q = 0
  · simp [lerayProj_def, h0]
  · have hne : n ≠ 0 ∨ q ≠ 0 := by tauto
    set m : ℂ := (StripFourier.modeFreqSq n q : ℂ)
    have hmne : m ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (StripFourier.modeFreqSq_pos_of_ne_zero hne))
    rw [lerayProj_of_ne_zero hne]
    set R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
      Matrix.of fun i j ↦ modalWaveVec n q i * star (modalWaveVec n q j)
    have hRR : R * R = m • R := by
      ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, R, Matrix.of_apply]
      calc _ = modalWaveVec n q i * star (modalWaveVec n q j) *
            ∑ l : Fin (k + 1), star (modalWaveVec n q l) * modalWaveVec n q l := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = _ := by rw [sum_star_mul_modalWaveVec, mul_comm]
    calc (1 - m⁻¹ • R) * (1 - m⁻¹ • R) = 1 - m⁻¹ • R - m⁻¹ • R + (m⁻¹ * m⁻¹) • (R * R) := by
          simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul]; abel
      _ = 1 - m⁻¹ • R := by
          rw [hRR, smul_smul]; have hc : m⁻¹ * m⁻¹ * m = m⁻¹ := by field_simp [hmne]
          rw [hc]; abel

/-- For every nonzero mode, the modal Leray projection annihilates `modalWaveVec n q`. -/
theorem lerayProj_mulVec_modalWaveVec {k : ℕ} {n : Fin k → ℤ} {q : ℕ} (h : n ≠ 0 ∨ q ≠ 0) :
    lerayProj n q *ᵥ modalWaveVec n q = 0 := by
  set m : ℂ := (StripFourier.modeFreqSq n q : ℂ)
  have hmne : m ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (StripFourier.modeFreqSq_pos_of_ne_zero h))
  have hnot : ¬(n = 0 ∧ q = 0) := fun ⟨hn, hq⟩ ↦ h.elim (· hn) (· hq)
  ext i; rw [Matrix.mulVec, dotProduct]
  simp only [lerayProj_apply, hnot, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
  have h1 : (∑ j : Fin (k + 1), (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j *
      modalWaveVec n q j) = modalWaveVec n q i := by simp [Matrix.one_apply]
  have h2 : (∑ j : Fin (k + 1), m⁻¹ * (modalWaveVec n q i * star (modalWaveVec n q j)) *
      modalWaveVec n q j) = modalWaveVec n q i := by
    calc _ = m⁻¹ * modalWaveVec n q i *
          ∑ j : Fin (k + 1), star (modalWaveVec n q j) * modalWaveVec n q j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by rw [sum_star_mul_modalWaveVec]; dsimp [m] at hmne ⊢; field_simp [hmne]
  rw [h1, h2, sub_self]

/-- Exact formula for the vertical component of `lerayProj n q *ᵥ w` at a nonzero mode. -/
theorem lerayProj_mulVec_last {k : ℕ} {n : Fin k → ℤ} {q : ℕ} (h : n ≠ 0 ∨ q ≠ 0)
    (w : Fin (k + 1) → ℂ) :
    (lerayProj n q *ᵥ w) (Fin.last k) =
      (1 - (StripFourier.vertFreq q : ℂ) ^ 2 / (StripFourier.modeFreqSq n q : ℂ)) *
          w (Fin.last k) -
        ∑ j : Fin k,
          (Complex.I * (StripFourier.vertFreq q : ℂ) * (StripFourier.horizFreq n j : ℂ) /
            (StripFourier.modeFreqSq n q : ℂ)) * w (Fin.castSucc j) := by
  have hnot : ¬(n = 0 ∧ q = 0) := fun ⟨hn, hq⟩ ↦ h.elim (· hn) (· hq)
  have hne : ∀ j : Fin k, Fin.last k ≠ Fin.castSucc j := fun j ↦ (Fin.castSucc_ne_last j).symm
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [lerayProj_apply, hnot, ↓reduceIte, modalWaveVec_last, modalWaveVec_castSucc,
    Matrix.one_apply, hne, zero_sub, neg_mul, Finset.sum_neg_distrib, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  set v : ℂ := (StripFourier.vertFreq q : ℂ); set m : ℂ := (StripFourier.modeFreqSq n q : ℂ)
  have hI : Complex.I * v * (v * -Complex.I) = v ^ 2 := by
    calc _ = -(Complex.I * Complex.I) * v ^ 2 := by ring
      _ = v ^ 2 := by rw [Complex.I_mul_I]; ring
  rw [hI, ← div_eq_inv_mul]
  have hsum : (∑ j : Fin k, m⁻¹ * (Complex.I * v * (StripFourier.horizFreq n j : ℂ)) *
      w (Fin.castSucc j)) = ∑ j : Fin k, (Complex.I * v * (StripFourier.horizFreq n j : ℂ) / m) *
      w (Fin.castSucc j) := Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; ring

/-- Action of `lerayProj n q` on `(0, ..., 0, c)` gives `(|ξ(n)|^2 / |η|^2) * c` vertically. -/
theorem lerayProj_mulVec_last_single {k : ℕ} {n : Fin k → ℤ} {q : ℕ} (h : n ≠ 0 ∨ q ≠ 0)
    (c : ℂ) :
    (lerayProj n q *ᵥ Fin.snoc (fun _ : Fin k ↦ (0 : ℂ)) c) (Fin.last k) =
      ((StripFourier.horizFreqSq n : ℂ) / (StripFourier.modeFreqSq n q : ℂ)) * c := by
  have hmne : (StripFourier.modeFreqSq n q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (StripFourier.modeFreqSq_pos_of_ne_zero h))
  rw [lerayProj_mulVec_last h]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, mul_zero, Finset.sum_const_zero, sub_zero]
  congr 1
  have hmode : (StripFourier.modeFreqSq n q : ℂ) =
      (StripFourier.horizFreqSq n : ℂ) + (StripFourier.vertFreq q : ℂ) ^ 2 := by
    rw [StripFourier.modeFreqSq_def]; push_cast; rfl
  field_simp [hmne]; rw [hmode]; ring

/-- Exact formula for the horizontal components of `lerayProj n q *ᵥ w` at a nonzero mode. -/
theorem lerayProj_mulVec_horiz {k : ℕ} {n : Fin k → ℤ} {q : ℕ} (h : n ≠ 0 ∨ q ≠ 0)
    (w : Fin (k + 1) → ℂ) (j : Fin k) :
    (lerayProj n q *ᵥ w) (Fin.castSucc j) =
      w (Fin.castSucc j) -
        (∑ l : Fin k, (StripFourier.horizFreq n j : ℂ) * (StripFourier.horizFreq n l : ℂ) /
          (StripFourier.modeFreqSq n q : ℂ) * w (Fin.castSucc l)) +
        (Complex.I * (StripFourier.vertFreq q : ℂ) * (StripFourier.horizFreq n j : ℂ) /
          (StripFourier.modeFreqSq n q : ℂ)) * w (Fin.last k) := by
  have hnot : ¬(n = 0 ∧ q = 0) := fun ⟨hn, hq⟩ ↦ h.elim (· hn) (· hq)
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [lerayProj_apply, hnot, ↓reduceIte, modalWaveVec_castSucc, modalWaveVec_last,
    Matrix.one_apply, Fin.castSucc_inj, Fin.castSucc_ne_last, zero_sub, sub_mul,
    Finset.sum_sub_distrib, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  set m : ℂ := (StripFourier.modeFreqSq n q : ℂ)
  have hdiag : (∑ l : Fin k, (if j = l then (1 : ℂ) else 0) * w (Fin.castSucc l)) =
      w (Fin.castSucc j) := by simp
  have hhoriz : (∑ l : Fin k, m⁻¹ * ((StripFourier.horizFreq n j : ℂ) *
      (StripFourier.horizFreq n l : ℂ)) * w (Fin.castSucc l)) =
      ∑ l : Fin k, (StripFourier.horizFreq n j : ℂ) * (StripFourier.horizFreq n l : ℂ) / m *
        w (Fin.castSucc l) := Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hdiag, hhoriz]; ring

/-! ### 2. Linearized 2×2 Boussinesq Matrix and Spectral Decomposition -/

/-- The buoyancy ratio $b(n, q) = |\xi(n)|^2 / (|\xi(n)|^2 + \omega_q^2) \in [0, 1]$. -/
noncomputable def buoyancyRatio {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : ℝ :=
  StripFourier.horizFreqSq n / StripFourier.modeFreqSq n q

theorem buoyancyRatio_def {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    buoyancyRatio n q = StripFourier.horizFreqSq n / StripFourier.modeFreqSq n q := by rfl

theorem buoyancyRatio_nonneg {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : 0 ≤ buoyancyRatio n q :=
  div_nonneg (StripFourier.horizFreqSq_nonneg n) (StripFourier.modeFreqSq_nonneg n q)

theorem buoyancyRatio_le_one {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : buoyancyRatio n q ≤ 1 := by
  rw [buoyancyRatio_def]; by_cases hm : StripFourier.modeFreqSq n q = 0
  · simp [hm]
  · rw [div_le_one (lt_of_le_of_ne (StripFourier.modeFreqSq_nonneg n q) (Ne.symm hm)),
      StripFourier.modeFreqSq_def]; linarith [sq_nonneg (StripFourier.vertFreq q)]

@[simp] theorem buoyancyRatio_zero_of_horiz_zero {k : ℕ} (q : ℕ) :
    buoyancyRatio (0 : Fin k → ℤ) q = 0 := by
  rw [buoyancyRatio_def, StripFourier.horizFreqSq_zero, zero_div]

private theorem horizFreqSq_ge_four_pi_sq_of_ne_zero {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0) :
    4 * Real.pi ^ 2 ≤ StripFourier.horizFreqSq n := by
  have hex : ∃ j : Fin k, n j ≠ 0 := by by_contra h; push Not at h; exact hn (funext h)
  rcases hex with ⟨j, hj⟩; rw [StripFourier.horizFreqSq_def]
  have hterm : 4 * Real.pi ^ 2 ≤ StripFourier.horizFreq n j ^ 2 := by
    rw [StripFourier.horizFreq_def]
    have habsR : (1 : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have h1 : (1 : ℝ) ≤ (n j : ℝ) ^ 2 := by nlinarith [sq_abs (n j : ℝ)]
    have hpi : 0 ≤ 4 * Real.pi ^ 2 := by positivity
    nlinarith
  exact le_trans hterm (Finset.single_le_sum (f := fun i : Fin k ↦ StripFourier.horizFreq n i ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))

theorem buoyancyRatio_pos_of_horiz_ne_zero {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0) (q : ℕ) :
    0 < buoyancyRatio n q := by
  rw [buoyancyRatio_def]; have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
  exact div_pos (lt_of_lt_of_le hpi (horizFreqSq_ge_four_pi_sq_of_ne_zero hn))
    (StripFourier.modeFreqSq_pos_of_ne_zero (Or.inl hn))

/-- The dissipation symbol $d_\alpha(n, q) = (|\xi(n)|^2 + \omega_q^2)^\alpha$. -/
noncomputable def dissipSymbol (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : ℝ :=
  StripFourier.modeFreqSq n q ^ α

theorem dissipSymbol_def (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    dissipSymbol α n q = StripFourier.modeFreqSq n q ^ α := by rfl

@[simp] theorem dissipSymbol_zero {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : dissipSymbol 0 n q = 1 := by
  rw [dissipSymbol_def, pow_zero]

@[simp] theorem dissipSymbol_one {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    dissipSymbol 1 n q = StripFourier.modeFreqSq n q := by rw [dissipSymbol_def, pow_one]

theorem dissipSymbol_nonneg (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : 0 ≤ dissipSymbol α n q :=
  pow_nonneg (StripFourier.modeFreqSq_nonneg n q) α

theorem dissipSymbol_pos_of_vert_pos (α : ℕ) {k : ℕ} (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) :
    0 < dissipSymbol α n q := pow_pos (StripFourier.modeFreqSq_pos_of_vert_pos n hq) α

/-- The linearized $2 \times 2$ Boussinesq modal matrix
$M_\alpha(n, q) = \begin{pmatrix} d_\alpha(n, q) & -b(n, q) \\ 1 & 0 \end{pmatrix}$. -/
noncomputable def linMatrix (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (dissipSymbol α n q : ℂ) | 0, 1 => -(buoyancyRatio n q : ℂ)
    | 1, 0 => 1 | 1, 1 => 0

theorem linMatrix_def (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    linMatrix α n q = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (dissipSymbol α n q : ℂ) | 0, 1 => -(buoyancyRatio n q : ℂ)
      | 1, 0 => 1 | 1, 1 => 0 := by rfl

theorem linMatrix_apply (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (i j : Fin 2) :
    linMatrix α n q i j = match i, j with
      | 0, 0 => (dissipSymbol α n q : ℂ) | 0, 1 => -(buoyancyRatio n q : ℂ)
      | 1, 0 => 1 | 1, 1 => 0 := by rfl

@[simp] theorem linMatrix_apply_zero_zero (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    linMatrix α n q 0 0 = (dissipSymbol α n q : ℂ) := by rfl

@[simp] theorem linMatrix_apply_zero_one (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    linMatrix α n q 0 1 = -(buoyancyRatio n q : ℂ) := by rfl

@[simp] theorem linMatrix_apply_one_zero (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    linMatrix α n q 1 0 = 1 := by rfl

@[simp] theorem linMatrix_apply_one_one (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    linMatrix α n q 1 1 = 0 := by rfl

theorem linMatrix_det (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    Matrix.det (linMatrix α n q) = (buoyancyRatio n q : ℂ) := by rw [Matrix.det_fin_two]; simp

theorem linMatrix_trace (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    Matrix.trace (linMatrix α n q) = (dissipSymbol α n q : ℂ) := by rw [Matrix.trace_fin_two]; simp

theorem linMatrix_charpoly_eval (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (μ : ℂ) :
    Matrix.det (linMatrix α n q - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      μ ^ 2 - (dissipSymbol α n q : ℂ) * μ + (buoyancyRatio n q : ℂ) := by
  rw [Matrix.det_fin_two]; simp; ring

/-- The spectral discriminant $\Delta_\alpha(n, q) = d_\alpha(n, q)^2 - 4 b(n, q)$. -/
noncomputable def spectralDisc (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : ℝ :=
  dissipSymbol α n q ^ 2 - 4 * buoyancyRatio n q

theorem spectralDisc_def (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    spectralDisc α n q = dissipSymbol α n q ^ 2 - 4 * buoyancyRatio n q := by rfl

/-- For `α = 1` and `q > 0` (arbitrary `k`), `Δ_1(n, q) ≥ (1 / 4) * d_1(n, q)^2`. -/
theorem spectralDisc_alpha_one_ge {k : ℕ} (n : Fin k → ℤ) {q : ℕ} (_hq : 0 < q) :
    (1 / 4 : ℝ) * dissipSymbol 1 n q ^ 2 ≤ spectralDisc 1 n q := by
  rw [spectralDisc_def, dissipSymbol_one]; by_cases hn : n = 0
  · subst hn; rw [buoyancyRatio_zero_of_horiz_zero]
    nlinarith [sq_nonneg (StripFourier.modeFreqSq (0 : Fin k → ℤ) q)]
  · have hhoriz := horizFreqSq_ge_four_pi_sq_of_ne_zero hn
    have hmode : 4 * Real.pi ^ 2 ≤ StripFourier.modeFreqSq n q := by
      rw [StripFourier.modeFreqSq_def]; linarith [sq_nonneg (StripFourier.vertFreq q)]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h36 : (36 : ℝ) < StripFourier.modeFreqSq n q := by nlinarith
    have hb := buoyancyRatio_le_one n q; nlinarith

theorem spectralDisc_alpha_one_pos {k : ℕ} (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) :
    0 < spectralDisc 1 n q := by
  have hge := spectralDisc_alpha_one_ge n hq; have hd := dissipSymbol_pos_of_vert_pos 1 n hq
  nlinarith

private theorem nat_sq_mod_three (x : ℕ) :
    (x % 3 = 0 → x ^ 2 % 3 = 0) ∧ (x % 3 ≠ 0 → x ^ 2 % 3 = 1) := by
  have hx : x = 3 * (x / 3) + x % 3 := (Nat.div_add_mod x 3).symm
  have hlt : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hlt with h | h | h <;> rw [h] at hx
  · exact ⟨fun _ ↦ by rw [hx]; ring_nf; omega, fun hn ↦ (hn h).elim⟩
  · exact ⟨fun h0 ↦ by omega, fun _ ↦ by rw [hx]; ring_nf; omega⟩
  · exact ⟨fun h0 ↦ by omega, fun _ ↦ by rw [hx]; ring_nf; omega⟩

private theorem nat_sq_ne_48_mul_sum_two_sq :
    ∀ q : ℕ, 0 < q → ∀ a b : ℕ, q ^ 2 ≠ 48 * (a ^ 2 + b ^ 2) := by
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq a b heq
    have hq3 : q % 3 = 0 := by by_contra hne; have := (nat_sq_mod_three q).2 hne; omega
    set q' := q / 3
    have hstep : 3 * q' ^ 2 = 16 * (a ^ 2 + b ^ 2) := by
      have hqeq : q = 3 * q' := by omega
      rw [hqeq] at heq; nlinarith
    have ha3 : a % 3 = 0 := by
      by_contra ha; have := (nat_sq_mod_three a).2 ha
      by_cases hb : b % 3 = 0
      · have := (nat_sq_mod_three b).1 hb; omega
      · have := (nat_sq_mod_three b).2 hb; omega
    have hb3 : b % 3 = 0 := by
      by_contra hb; have := (nat_sq_mod_three a).1 ha3; have := (nat_sq_mod_three b).2 hb; omega
    have heq' : q' ^ 2 = 48 * ((a / 3) ^ 2 + (b / 3) ^ 2) := by
      have haeq : a = 3 * (a / 3) := by omega
      have hbeq : b = 3 * (b / 3) := by omega
      rw [haeq, hbeq] at hstep; nlinarith
    exact ih q' (by omega) (by omega) (a / 3) (b / 3) heq'

/-- For `α = 0`, horizontal dimension `k ≤ 2`, and `q > 0`, the spectral discriminant is nonzero. -/
theorem spectralDisc_alpha_zero_ne_zero {k : ℕ} (hk : k ≤ 2) (n : Fin k → ℤ) {q : ℕ}
    (hq : 0 < q) : spectralDisc 0 n q ≠ 0 := by
  intro hzero
  rw [spectralDisc_def, dissipSymbol_zero, one_pow, buoyancyRatio_def] at hzero
  have hmne : StripFourier.modeFreqSq n q ≠ 0 :=
    ne_of_gt (StripFourier.modeFreqSq_pos_of_vert_pos n hq)
  have hrel : StripFourier.modeFreqSq n q = 4 * StripFourier.horizFreqSq n := by
    have h1 : 4 * (StripFourier.horizFreqSq n / StripFourier.modeFreqSq n q) = 1 := by linarith
    field_simp [hmne] at h1; linarith
  rw [StripFourier.modeFreqSq_def] at hrel
  have hv : StripFourier.vertFreq q ^ 2 = 3 * StripFourier.horizFreqSq n := by linarith
  rw [StripFourier.vertFreq_def, StripFourier.horizFreqSq_def] at hv
  have hsum : (∑ j : Fin k, StripFourier.horizFreq n j ^ 2) =
      4 * Real.pi ^ 2 * ((∑ j : Fin k, (n j).natAbs ^ 2 : ℕ) : ℝ) := by
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [StripFourier.horizFreq_def]
    have hna : ((n j).natAbs : ℝ) ^ 2 = (n j : ℝ) ^ 2 := by simp
    rw [hna]; ring
  rw [hsum] at hv
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hreal : ((q ^ 2 : ℕ) : ℝ) = ((48 * ∑ j : Fin k, (n j).natAbs ^ 2 : ℕ) : ℝ) := by
    push_cast at hv ⊢; exact mul_left_cancel₀ hpi2 (by linarith)
  have hnat : q ^ 2 = 48 * ∑ j : Fin k, (n j).natAbs ^ 2 := Nat.cast_injective hreal
  match k, hk, n, hnat with
  | 0, _, _, hnat => exact nat_sq_ne_48_mul_sum_two_sq q hq 0 0 (by simpa using hnat)
  | 1, _, n, hnat =>
    rw [Fin.sum_univ_one] at hnat
    exact nat_sq_ne_48_mul_sum_two_sq q hq (n 0).natAbs 0 (by simpa using hnat)
  | 2, _, n, hnat =>
    rw [Fin.sum_univ_two] at hnat
    exact nat_sq_ne_48_mul_sum_two_sq q hq (n 0).natAbs (n 1).natAbs hnat

/-- Non-degeneracy of the spectral discriminant for `α ∈ {0, 1}`, `k ≤ 2`, and `q > 0`. -/
theorem spectralDisc_ne_zero {k : ℕ} (hk : k ≤ 2) {α : ℕ} (hα : α = 0 ∨ α = 1)
    (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) : spectralDisc α n q ≠ 0 := by
  rcases hα with rfl | rfl
  · exact spectralDisc_alpha_zero_ne_zero hk n hq
  · exact ne_of_gt (spectralDisc_alpha_one_pos n hq)

/-- Sharpness of `k ≤ 2` for `α = 0`: whenever `k ≥ 3`, `n = (1, 1, 1, 0, ...)`, `q = 12`
has vanishing spectral discriminant. -/
theorem exists_spectralDisc_alpha_zero_eq_zero {k : ℕ} (hk : 3 ≤ k) :
    ∃ (n : Fin k → ℤ) (q : ℕ), 0 < q ∧ spectralDisc 0 n q = 0 := by
  let n : Fin k → ℤ := fun j ↦ if j.1 < 3 then 1 else 0
  refine ⟨n, 12, by norm_num, ?_⟩
  rw [spectralDisc_def, dissipSymbol_zero, one_pow, buoyancyRatio_def, StripFourier.modeFreqSq_def,
    StripFourier.vertFreq_def, StripFourier.horizFreqSq_def]
  have hsum : (∑ j : Fin k, StripFourier.horizFreq n j ^ 2) = 12 * Real.pi ^ 2 := by
    have hbij : Finset.univ.filter (fun j : Fin k ↦ j.1 < 3) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]; omega
    have hcard : (Finset.univ.filter fun j : Fin k ↦ j.1 < 3).card = 3 := by
      rw [hbij]; simp [Fin.ext_iff]
    have hrew : (∑ j : Fin k, StripFourier.horizFreq n j ^ 2) =
        ∑ j : Fin k, if j.1 < 3 then 4 * Real.pi ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [StripFourier.horizFreq_def]; dsimp only [n]; split_ifs <;> ring
    rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard,
      nsmul_eq_mul]; ring
  rw [hsum]; have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero; field_simp [hpi2]; ring

/-- Principal complex square root of a real number: `√r` for `r ≥ 0` and `i √(-r)` for `r < 0`. -/
noncomputable def complexSqrt (r : ℝ) : ℂ :=
  if 0 ≤ r then (Real.sqrt r : ℂ) else Complex.I * (Real.sqrt (-r) : ℂ)

theorem complexSqrt_def (r : ℝ) :
    complexSqrt r = if 0 ≤ r then (Real.sqrt r : ℂ) else Complex.I * (Real.sqrt (-r) : ℂ) := by rfl

theorem complexSqrt_of_nonneg {r : ℝ} (hr : 0 ≤ r) : complexSqrt r = (Real.sqrt r : ℂ) := by
  simp [complexSqrt_def, hr]

theorem complexSqrt_of_neg {r : ℝ} (hr : r < 0) :
    complexSqrt r = Complex.I * (Real.sqrt (-r) : ℂ) := by
  simp [complexSqrt_def, not_le.mpr hr]

@[simp] theorem complexSqrt_zero : complexSqrt 0 = 0 := by simp [complexSqrt_of_nonneg le_rfl]

@[simp] theorem complexSqrt_sq (r : ℝ) : complexSqrt r ^ 2 = (r : ℂ) := by
  by_cases hr : 0 ≤ r
  · rw [complexSqrt_of_nonneg hr, ← Complex.ofReal_pow, Real.sq_sqrt hr]
  · rw [complexSqrt_of_neg (not_le.mp hr), mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith)]; push_cast; ring

@[simp] theorem complexSqrt_re (r : ℝ) :
    (complexSqrt r).re = if 0 ≤ r then Real.sqrt r else 0 := by
  rw [complexSqrt_def]; split_ifs <;> simp

@[simp] theorem complexSqrt_im (r : ℝ) :
    (complexSqrt r).im = if 0 ≤ r then 0 else Real.sqrt (-r) := by
  rw [complexSqrt_def]; split_ifs <;> simp

theorem complexSqrt_ne_zero_iff (r : ℝ) : complexSqrt r ≠ 0 ↔ r ≠ 0 := by
  refine ⟨fun h hr ↦ h (by rw [hr, complexSqrt_zero]), fun hr h0 ↦ ?_⟩
  have hsq : complexSqrt r ^ 2 = 0 := by rw [h0]; ring
  rw [complexSqrt_sq] at hsq; exact hr (Complex.ofReal_eq_zero.mp hsq)

/-- The larger-real-part eigenvalue $\lambda_+(n, q) = (d_\alpha + \sqrt{\Delta_\alpha}) / 2$. -/
noncomputable def eigvalPlus (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : ℂ :=
  ((dissipSymbol α n q : ℂ) + complexSqrt (spectralDisc α n q)) / 2

/-- The smaller-real-part eigenvalue $\lambda_-(n, q) = (d_\alpha - \sqrt{\Delta_\alpha}) / 2$. -/
noncomputable def eigvalMinus (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : ℂ :=
  ((dissipSymbol α n q : ℂ) - complexSqrt (spectralDisc α n q)) / 2

theorem eigvalPlus_def (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvalPlus α n q = ((dissipSymbol α n q : ℂ) + complexSqrt (spectralDisc α n q)) / 2 := by rfl

theorem eigvalMinus_def (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvalMinus α n q = ((dissipSymbol α n q : ℂ) - complexSqrt (spectralDisc α n q)) / 2 := by rfl

theorem eigvalPlus_add_eigvalMinus (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvalPlus α n q + eigvalMinus α n q = (dissipSymbol α n q : ℂ) := by
  rw [eigvalPlus_def, eigvalMinus_def]; ring

theorem eigvalPlus_sub_eigvalMinus (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvalPlus α n q - eigvalMinus α n q = complexSqrt (spectralDisc α n q) := by
  rw [eigvalPlus_def, eigvalMinus_def]; ring

theorem eigvalPlus_mul_eigvalMinus (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvalPlus α n q * eigvalMinus α n q = (buoyancyRatio n q : ℂ) := by
  rw [eigvalPlus_def, eigvalMinus_def]
  calc _ = ((dissipSymbol α n q : ℂ) ^ 2 - complexSqrt (spectralDisc α n q) ^ 2) / 4 := by ring
    _ = (buoyancyRatio n q : ℂ) := by rw [complexSqrt_sq, spectralDisc_def]; push_cast; ring

theorem eigvalPlus_sq_sub (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvalPlus α n q ^ 2 - (dissipSymbol α n q : ℂ) * eigvalPlus α n q +
      (buoyancyRatio n q : ℂ) = 0 := by
  rw [← eigvalPlus_add_eigvalMinus α n q, ← eigvalPlus_mul_eigvalMinus α n q]; ring

theorem eigvalMinus_sq_sub (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvalMinus α n q ^ 2 - (dissipSymbol α n q : ℂ) * eigvalMinus α n q +
      (buoyancyRatio n q : ℂ) = 0 := by
  rw [← eigvalPlus_add_eigvalMinus α n q, ← eigvalPlus_mul_eigvalMinus α n q]; ring

theorem eigvalPlus_ne_eigvalMinus_iff (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvalPlus α n q ≠ eigvalMinus α n q ↔ spectralDisc α n q ≠ 0 := by
  rw [← sub_ne_zero, eigvalPlus_sub_eigvalMinus, complexSqrt_ne_zero_iff]

theorem eigvalPlus_ne_eigvalMinus {k : ℕ} (hk : k ≤ 2) {α : ℕ} (hα : α = 0 ∨ α = 1)
    (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) : eigvalPlus α n q ≠ eigvalMinus α n q :=
  (eigvalPlus_ne_eigvalMinus_iff α n q).mpr (spectralDisc_ne_zero hk hα n hq)

theorem eigvalPlus_re (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : (eigvalPlus α n q).re =
    (dissipSymbol α n q + if 0 ≤ spectralDisc α n q then Real.sqrt (spectralDisc α n q) else 0) /
      2 := by rw [eigvalPlus_def]; simp

theorem eigvalMinus_re (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : (eigvalMinus α n q).re =
    (dissipSymbol α n q - if 0 ≤ spectralDisc α n q then Real.sqrt (spectralDisc α n q) else 0) /
      2 := by rw [eigvalMinus_def]; simp

theorem eigvalPlus_im (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : (eigvalPlus α n q).im =
    (if 0 ≤ spectralDisc α n q then 0 else Real.sqrt (-spectralDisc α n q)) / 2 := by
  rw [eigvalPlus_def]; simp

theorem eigvalMinus_im (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : (eigvalMinus α n q).im =
    -(if 0 ≤ spectralDisc α n q then 0 else Real.sqrt (-spectralDisc α n q)) / 2 := by
  rw [eigvalMinus_def]; simp

theorem eigvalPlus_re_pos (α : ℕ) {k : ℕ} (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) :
    0 < (eigvalPlus α n q).re := by
  rw [eigvalPlus_re]; have hd := dissipSymbol_pos_of_vert_pos α n hq
  split_ifs <;> linarith [Real.sqrt_nonneg (spectralDisc α n q)]

theorem eigvalMinus_re_nonneg (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    0 ≤ (eigvalMinus α n q).re := by
  rw [eigvalMinus_re]; have hd := dissipSymbol_nonneg α n q; split_ifs with h
  · have hle : Real.sqrt (spectralDisc α n q) ≤ dissipSymbol α n q :=
      Real.sqrt_le_iff.mpr ⟨hd, by rw [spectralDisc_def]; linarith [buoyancyRatio_nonneg n q]⟩
    linarith
  · linarith

theorem eigvalMinus_re_pos (α : ℕ) {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0) {q : ℕ} (hq : 0 < q) :
    0 < (eigvalMinus α n q).re := by
  rw [eigvalMinus_re]; have hd := dissipSymbol_pos_of_vert_pos α n hq; split_ifs with h
  · have hlt : Real.sqrt (spectralDisc α n q) < dissipSymbol α n q := (Real.sqrt_lt' hd).mpr (by
      rw [spectralDisc_def]; linarith [buoyancyRatio_pos_of_horiz_ne_zero hn q])
    linarith
  · linarith

theorem eigvalMinus_re_eq_div_of_nonneg (α : ℕ) {k : ℕ} (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q)
    (hdisc : 0 ≤ spectralDisc α n q) :
    (eigvalMinus α n q).re =
      2 * buoyancyRatio n q / (dissipSymbol α n q + Real.sqrt (spectralDisc α n q)) := by
  rw [eigvalMinus_re, ite_eq_left_iff.mpr (fun hn ↦ (hn hdisc).elim)]
  have hden_ne : dissipSymbol α n q + Real.sqrt (spectralDisc α n q) ≠ 0 := ne_of_gt
    (add_pos_of_pos_of_nonneg (dissipSymbol_pos_of_vert_pos α n hq) (Real.sqrt_nonneg _))
  have hsq : Real.sqrt (spectralDisc α n q) ^ 2 = spectralDisc α n q := Real.sq_sqrt hdisc
  field_simp [hden_ne]
  have hdiff : (dissipSymbol α n q - Real.sqrt (spectralDisc α n q)) *
      (dissipSymbol α n q + Real.sqrt (spectralDisc α n q)) = 4 * buoyancyRatio n q := by
    calc _ = dissipSymbol α n q ^ 2 - Real.sqrt (spectralDisc α n q) ^ 2 := by ring
      _ = 4 * buoyancyRatio n q := by rw [hsq, spectralDisc_def]; ring
  linarith

/-- Conjugate-transpose left eigenvector `a_+` of `M_α(n, q)` for `λ_+`. -/
noncomputable def eigvecPlus (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : Fin 2 → ℂ :=
  Fin.cases (star (eigvalPlus α n q)) (fun _ ↦ -(buoyancyRatio n q : ℂ))

/-- Conjugate-transpose left eigenvector `a_-` of `M_α(n, q)` for `λ_-`. -/
noncomputable def eigvecMinus (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : Fin 2 → ℂ :=
  Fin.cases (star (eigvalMinus α n q)) (fun _ ↦ -(buoyancyRatio n q : ℂ))

/-- Right eigenvector `b_+` dual to `a_+`. -/
noncomputable def dualVecPlus (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : Fin 2 → ℂ :=
  (eigvalPlus α n q - eigvalMinus α n q)⁻¹ •
    Fin.cases (1 : ℂ) (fun _ ↦ (buoyancyRatio n q : ℂ)⁻¹ * eigvalMinus α n q)

/-- Right eigenvector `b_-` dual to `a_-`. -/
noncomputable def dualVecMinus (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : Fin 2 → ℂ :=
  (eigvalPlus α n q - eigvalMinus α n q)⁻¹ •
    Fin.cases (-1 : ℂ) (fun _ ↦ -((buoyancyRatio n q : ℂ)⁻¹ * eigvalPlus α n q))

theorem eigvecPlus_def (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvecPlus α n q =
      Fin.cases (star (eigvalPlus α n q)) (fun _ ↦ -(buoyancyRatio n q : ℂ)) := by rfl

theorem eigvecMinus_def (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvecMinus α n q =
      Fin.cases (star (eigvalMinus α n q)) (fun _ ↦ -(buoyancyRatio n q : ℂ)) := by rfl

theorem dualVecPlus_def (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    dualVecPlus α n q = (eigvalPlus α n q - eigvalMinus α n q)⁻¹ •
      Fin.cases (1 : ℂ) (fun _ ↦ (buoyancyRatio n q : ℂ)⁻¹ * eigvalMinus α n q) := by rfl

theorem dualVecMinus_def (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    dualVecMinus α n q = (eigvalPlus α n q - eigvalMinus α n q)⁻¹ •
      Fin.cases (-1 : ℂ) (fun _ ↦ -((buoyancyRatio n q : ℂ)⁻¹ * eigvalPlus α n q)) := by rfl

@[simp] theorem eigvecPlus_zero (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvecPlus α n q 0 = star (eigvalPlus α n q) := by rfl

@[simp] theorem eigvecPlus_one (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvecPlus α n q 1 = -(buoyancyRatio n q : ℂ) := by rfl

@[simp] theorem eigvecMinus_zero (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvecMinus α n q 0 = star (eigvalMinus α n q) := by rfl

@[simp] theorem eigvecMinus_one (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    eigvecMinus α n q 1 = -(buoyancyRatio n q : ℂ) := by rfl

@[simp] theorem dualVecPlus_zero (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    dualVecPlus α n q 0 = (eigvalPlus α n q - eigvalMinus α n q)⁻¹ := by simp [dualVecPlus_def]

@[simp] theorem dualVecPlus_one (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    dualVecPlus α n q 1 = (eigvalPlus α n q - eigvalMinus α n q)⁻¹ *
      ((buoyancyRatio n q : ℂ)⁻¹ * eigvalMinus α n q) := by
  rw [dualVecPlus_def, Pi.smul_apply, smul_eq_mul]; rfl

@[simp] theorem dualVecMinus_zero (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    dualVecMinus α n q 0 = -(eigvalPlus α n q - eigvalMinus α n q)⁻¹ := by simp [dualVecMinus_def]

@[simp] theorem dualVecMinus_one (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    dualVecMinus α n q 1 = -((eigvalPlus α n q - eigvalMinus α n q)⁻¹ *
      ((buoyancyRatio n q : ℂ)⁻¹ * eigvalPlus α n q)) := by
  rw [dualVecMinus_def, Pi.smul_apply, smul_eq_mul]
  change (eigvalPlus α n q - eigvalMinus α n q)⁻¹ *
    (-((buoyancyRatio n q : ℂ)⁻¹ * eigvalPlus α n q)) = _; ring

/-- `star ∘ eigvecPlus` is an eigenvector of `(linMatrix α n q)ᵀ` for `eigvalPlus`. -/
theorem linMatrix_transpose_mulVec_eigvecPlus (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    (linMatrix α n q)ᵀ *ᵥ (star ∘ eigvecPlus α n q) =
      eigvalPlus α n q • (star ∘ eigvecPlus α n q) := by
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -eigvalPlus_sq_sub α n q
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- `star ∘ eigvecMinus` is an eigenvector of `(linMatrix α n q)ᵀ` for `eigvalMinus`. -/
theorem linMatrix_transpose_mulVec_eigvecMinus (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    (linMatrix α n q)ᵀ *ᵥ (star ∘ eigvecMinus α n q) =
      eigvalMinus α n q • (star ∘ eigvecMinus α n q) := by
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -eigvalMinus_sq_sub α n q
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private theorem buoyancyRatio_complex_ne_zero {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0) (q : ℕ) :
    (buoyancyRatio n q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (buoyancyRatio_pos_of_horiz_ne_zero hn q))

private theorem eigval_diff_ne_zero (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ)
    (hd : spectralDisc α n q ≠ 0) : eigvalPlus α n q - eigvalMinus α n q ≠ 0 :=
  sub_ne_zero.mpr ((eigvalPlus_ne_eigvalMinus_iff α n q).mpr hd)

/-- For `n ≠ 0`, `dualVecPlus` is a right eigenvector of `linMatrix` for `eigvalPlus`. -/
theorem linMatrix_mulVec_dualVecPlus (α : ℕ) {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0) (q : ℕ) :
    linMatrix α n q *ᵥ dualVecPlus α n q = eigvalPlus α n q • dualVecPlus α n q := by
  have hbne := buoyancyRatio_complex_ne_zero hn q
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [hbne]
    rw [← eigvalPlus_add_eigvalMinus α n q]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [hbne]
    rw [← eigvalPlus_mul_eigvalMinus α n q]

/-- For `n ≠ 0`, `dualVecMinus` is a right eigenvector of `linMatrix` for `eigvalMinus`. -/
theorem linMatrix_mulVec_dualVecMinus (α : ℕ) {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0) (q : ℕ) :
    linMatrix α n q *ᵥ dualVecMinus α n q = eigvalMinus α n q • dualVecMinus α n q := by
  have hbne := buoyancyRatio_complex_ne_zero hn q
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [hbne]
    rw [← eigvalPlus_add_eigvalMinus α n q]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [hbne]
    rw [← eigvalPlus_mul_eigvalMinus α n q]

theorem dotProduct_dualVecPlus_eigvecPlus (α : ℕ) {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0)
    (q : ℕ) (hd : spectralDisc α n q ≠ 0) :
    (∑ i : Fin 2, dualVecPlus α n q i * star (eigvecPlus α n q i)) = 1 := by
  have hbne := buoyancyRatio_complex_ne_zero hn q
  have hdiff := eigval_diff_ne_zero α n q hd
  rw [Fin.sum_univ_two]; simp; field_simp [hbne, hdiff]; ring

theorem dotProduct_dualVecPlus_eigvecMinus (α : ℕ) {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0) (q : ℕ) :
    (∑ i : Fin 2, dualVecPlus α n q i * star (eigvecMinus α n q i)) = 0 := by
  have hbne := buoyancyRatio_complex_ne_zero hn q
  rw [Fin.sum_univ_two]; simp; field_simp [hbne]; ring

theorem dotProduct_dualVecMinus_eigvecPlus (α : ℕ) {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0) (q : ℕ) :
    (∑ i : Fin 2, dualVecMinus α n q i * star (eigvecPlus α n q i)) = 0 := by
  have hbne := buoyancyRatio_complex_ne_zero hn q
  rw [Fin.sum_univ_two]; simp; field_simp [hbne]; ring

theorem dotProduct_dualVecMinus_eigvecMinus (α : ℕ) {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0)
    (q : ℕ) (hd : spectralDisc α n q ≠ 0) :
    (∑ i : Fin 2, dualVecMinus α n q i * star (eigvecMinus α n q i)) = 1 := by
  have hbne := buoyancyRatio_complex_ne_zero hn q
  have hdiff := eigval_diff_ne_zero α n q hd
  rw [Fin.sum_univ_two]; simp; field_simp [hbne, hdiff]; ring

/-- Combined biorthogonality identities for `(dualVecPlus, dualVecMinus)` and
`(eigvecPlus, eigvecMinus)`. -/
theorem dotProduct_dualVec_eigvec (α : ℕ) {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0)
    (q : ℕ) (hd : spectralDisc α n q ≠ 0) :
    (∑ i : Fin 2, dualVecPlus α n q i * star (eigvecPlus α n q i)) = 1 ∧
      (∑ i : Fin 2, dualVecPlus α n q i * star (eigvecMinus α n q i)) = 0 ∧
      (∑ i : Fin 2, dualVecMinus α n q i * star (eigvecPlus α n q i)) = 0 ∧
      (∑ i : Fin 2, dualVecMinus α n q i * star (eigvecMinus α n q i)) = 1 :=
  ⟨dotProduct_dualVecPlus_eigvecPlus α hn q hd, dotProduct_dualVecPlus_eigvecMinus α hn q,
    dotProduct_dualVecMinus_eigvecPlus α hn q, dotProduct_dualVecMinus_eigvecMinus α hn q hd⟩

/-- Completeness of the biorthogonal basis in $\mathbb{C}^2$. -/
theorem dualVec_basis_decomp (α : ℕ) {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0)
    (q : ℕ) (hd : spectralDisc α n q ≠ 0) (w : Fin 2 → ℂ) :
    (∑ i : Fin 2, w i * star (eigvecPlus α n q i)) • dualVecPlus α n q +
      (∑ i : Fin 2, w i * star (eigvecMinus α n q i)) • dualVecMinus α n q = w := by
  have hbne := buoyancyRatio_complex_ne_zero hn q
  have hdiff := eigval_diff_ne_zero α n q hd
  ext i; fin_cases i
  · simp [Fin.sum_univ_two]; field_simp [hdiff]; ring
  · simp [Fin.sum_univ_two]; field_simp [hbne, hdiff]; ring

/-! ### 3. Frequency Decomposition $J = D_1 \cup D_2 \cup D_3$ -/

/-- Oscillatory frequency region $D_1 = \{\eta \mid \Delta_\alpha(\eta) \le 0\}$. -/
def freqRegionD1 (α k : ℕ) : Set (StripFourier.DirichletMode k) :=
  {η | spectralDisc α η.1 η.2.1 ≤ 0}

/-- Intermediate real-eigenvalue region
$D_2 = \{\eta \mid 0 \le \Delta_\alpha(\eta) \le \frac{1}{4} d_\alpha(\eta)^2\}$. -/
def freqRegionD2 (α k : ℕ) : Set (StripFourier.DirichletMode k) :=
  {η | 0 ≤ spectralDisc α η.1 η.2.1 ∧
    spectralDisc α η.1 η.2.1 ≤ (1 / 4 : ℝ) * dissipSymbol α η.1 η.2.1 ^ 2}

/-- Strongly overdamped frequency region
$D_3 = \{\eta \mid \frac{1}{4} d_\alpha(\eta)^2 \le \Delta_\alpha(\eta)\}$. -/
def freqRegionD3 (α k : ℕ) : Set (StripFourier.DirichletMode k) :=
  {η | (1 / 4 : ℝ) * dissipSymbol α η.1 η.2.1 ^ 2 ≤ spectralDisc α η.1 η.2.1}

@[simp] theorem mem_freqRegionD1 {α k : ℕ} {η : StripFourier.DirichletMode k} :
    η ∈ freqRegionD1 α k ↔ spectralDisc α η.1 η.2.1 ≤ 0 := by rfl

@[simp] theorem mem_freqRegionD2 {α k : ℕ} {η : StripFourier.DirichletMode k} :
    η ∈ freqRegionD2 α k ↔ 0 ≤ spectralDisc α η.1 η.2.1 ∧
      spectralDisc α η.1 η.2.1 ≤ (1 / 4 : ℝ) * dissipSymbol α η.1 η.2.1 ^ 2 := by rfl

@[simp] theorem mem_freqRegionD3 {α k : ℕ} {η : StripFourier.DirichletMode k} :
    η ∈ freqRegionD3 α k ↔
      (1 / 4 : ℝ) * dissipSymbol α η.1 η.2.1 ^ 2 ≤ spectralDisc α η.1 η.2.1 := by rfl

/-- The three frequency regions cover the entire Dirichlet mode lattice. -/
theorem freqRegion_cover (α k : ℕ) :
    freqRegionD1 α k ∪ freqRegionD2 α k ∪ freqRegionD3 α k = Set.univ := by
  ext η
  simp only [Set.mem_union, mem_freqRegionD1, mem_freqRegionD2, mem_freqRegionD3, Set.mem_univ,
    iff_true]
  by_cases h1 : spectralDisc α η.1 η.2.1 ≤ 0
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : spectralDisc α η.1 η.2.1 ≤ (1 / 4 : ℝ) * dissipSymbol α η.1 η.2.1 ^ 2
    · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
    · exact Or.inr (le_of_not_ge h2)

/-- For `α = 1`, every Dirichlet mode lies in `freqRegionD3 1 k`. -/
theorem mem_freqRegionD3_of_alpha_one {k : ℕ} (η : StripFourier.DirichletMode k) :
    η ∈ freqRegionD3 1 k := spectralDisc_alpha_one_ge η.1 η.2.2

private theorem buoyancyRatio_single_one {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    buoyancyRatio (Pi.single (⟨0, hk⟩ : Fin k) (1 : ℤ)) q = 16 / (16 + (q : ℝ) ^ 2) := by
  rw [buoyancyRatio_def, StripFourier.modeFreqSq_def, StripFourier.horizFreqSq_def,
    StripFourier.vertFreq_def]
  have hterm : (∑ j : Fin k, StripFourier.horizFreq (Pi.single (⟨0, hk⟩ : Fin k) (1 : ℤ)) j ^ 2) =
      4 * Real.pi ^ 2 := by
    have h1 : (∑ j : Fin k, StripFourier.horizFreq (Pi.single (⟨0, hk⟩ : Fin k) (1 : ℤ)) j ^ 2) =
        ∑ j : Fin k, if j = ⟨0, hk⟩ then 4 * Real.pi ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [StripFourier.horizFreq_def]; by_cases hj : j = ⟨0, hk⟩
        · subst hj; simp; ring
        · simp [hj]
    rw [h1, Finset.sum_ite_eq']; simp
  rw [hterm]
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hden : 16 + (q : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [hpi2, hden]; ring

theorem exists_mem_freqRegionD1_alpha_zero {k : ℕ} (hk : 1 ≤ k) :
    ∃ η : StripFourier.DirichletMode k, η ∈ freqRegionD1 0 k := by
  refine ⟨(Pi.single ⟨0, hk⟩ 1, ⟨1, by norm_num⟩), ?_⟩
  rw [mem_freqRegionD1, spectralDisc_def, dissipSymbol_zero, one_pow,
    buoyancyRatio_single_one hk 1]; norm_num

theorem exists_mem_freqRegionD2_alpha_zero {k : ℕ} (hk : 1 ≤ k) :
    ∃ η : StripFourier.DirichletMode k, η ∈ freqRegionD2 0 k := by
  refine ⟨(Pi.single ⟨0, hk⟩ 1, ⟨7, by norm_num⟩), ?_⟩
  rw [mem_freqRegionD2, spectralDisc_def, dissipSymbol_zero, one_pow,
    buoyancyRatio_single_one hk 7]; norm_num

theorem exists_mem_freqRegionD3 {k : ℕ} (hk : 1 ≤ k) {α : ℕ} (hα : α = 0 ∨ α = 1) :
    ∃ η : StripFourier.DirichletMode k, η.1 ≠ 0 ∧ η ∈ freqRegionD3 α k := by
  let η : StripFourier.DirichletMode k := (Pi.single ⟨0, hk⟩ 1, ⟨10, by norm_num⟩)
  have hne : η.1 ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 ⟨0, hk⟩; simp [η] at h1
  refine ⟨η, hne, ?_⟩
  rcases hα with rfl | rfl
  · rw [mem_freqRegionD3, spectralDisc_def, dissipSymbol_zero, one_pow]
    dsimp only [η]; rw [buoyancyRatio_single_one hk 10]; norm_num
  · exact mem_freqRegionD3_of_alpha_one η

/-! ### 4. Linearized Modal System and Explicit Exponential Flow -/

/-- A curve `u : ℝ → X^s(Ω_k) × X^s(Ω_k)` solves the linearized stratified Boussinesq system if
every Dirichlet modal pair `(u_d(η, t), θ(η, t))` satisfies `w'(t) = -M_α(η) w(t)`. -/
def IsLinearBoussinesqSol (α : ℕ) {k : ℕ} {s : ℝ}
    (u : ℝ → PeriodicStrip.DirichletStripSobolev k s ×
      PeriodicStrip.DirichletStripSobolev k s) : Prop :=
  ∀ (η : StripFourier.DirichletMode k) (t : ℝ),
    HasDerivAt (fun τ ↦ Fin.cases ((u τ).1.coeff η) (fun _ ↦ (u τ).2.coeff η))
      (-(linMatrix α η.1 η.2.1 *ᵥ
        Fin.cases ((u t).1.coeff η) (fun _ ↦ (u t).2.coeff η))) t

theorem isLinearBoussinesqSol_iff (α : ℕ) {k : ℕ} {s : ℝ}
    (u : ℝ → PeriodicStrip.DirichletStripSobolev k s ×
      PeriodicStrip.DirichletStripSobolev k s) :
    IsLinearBoussinesqSol α u ↔
      ∀ (η : StripFourier.DirichletMode k) (t : ℝ),
        HasDerivAt (fun τ ↦ Fin.cases ((u τ).1.coeff η) (fun _ ↦ (u τ).2.coeff η))
          (-(linMatrix α η.1 η.2.1 *ᵥ
            Fin.cases ((u t).1.coeff η) (fun _ ↦ (u t).2.coeff η))) t := by rfl

/-- Explicit single-mode linear propagator for the $2 \times 2$ Boussinesq ODE
$w'(t) = -M_\alpha(n, q) w(t)$. -/
noncomputable def linModeFlow (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (t : ℝ)
    (w₀ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  if n = 0 then
    Fin.cases (Complex.exp (-(dissipSymbol α (0 : Fin k → ℤ) q : ℂ) * (t : ℂ)) * w₀ 0)
      (fun _ ↦ w₀ 1 - ((1 - Complex.exp (-(dissipSymbol α (0 : Fin k → ℤ) q : ℂ) * (t : ℂ))) /
        (dissipSymbol α (0 : Fin k → ℤ) q : ℂ)) * w₀ 0)
  else
    ((Complex.exp (-eigvalMinus α n q * (t : ℂ)) - Complex.exp (-eigvalPlus α n q * (t : ℂ))) *
      (∑ i : Fin 2, w₀ i * star (eigvecMinus α n q i))) • dualVecMinus α n q +
    Complex.exp (-eigvalPlus α n q * (t : ℂ)) • w₀

theorem linModeFlow_def (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (t : ℝ) (w₀ : Fin 2 → ℂ) :
    linModeFlow α n q t w₀ = if n = 0 then
      Fin.cases (Complex.exp (-(dissipSymbol α (0 : Fin k → ℤ) q : ℂ) * (t : ℂ)) * w₀ 0)
        (fun _ ↦ w₀ 1 - ((1 - Complex.exp (-(dissipSymbol α (0 : Fin k → ℤ) q : ℂ) * (t : ℂ))) /
          (dissipSymbol α (0 : Fin k → ℤ) q : ℂ)) * w₀ 0)
    else ((Complex.exp (-eigvalMinus α n q * (t : ℂ)) -
        Complex.exp (-eigvalPlus α n q * (t : ℂ))) *
      (∑ i : Fin 2, w₀ i * star (eigvecMinus α n q i))) • dualVecMinus α n q +
      Complex.exp (-eigvalPlus α n q * (t : ℂ)) • w₀ := by rfl

theorem linModeFlow_horiz_zero (α : ℕ) {k : ℕ} (q : ℕ) (t : ℝ) (w₀ : Fin 2 → ℂ) :
    linModeFlow α (0 : Fin k → ℤ) q t w₀ =
      Fin.cases (Complex.exp (-(dissipSymbol α (0 : Fin k → ℤ) q : ℂ) * (t : ℂ)) * w₀ 0)
        (fun _ ↦ w₀ 1 - ((1 - Complex.exp (-(dissipSymbol α (0 : Fin k → ℤ) q : ℂ) * (t : ℂ))) /
          (dissipSymbol α (0 : Fin k → ℤ) q : ℂ)) * w₀ 0) := by
  rw [linModeFlow_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

theorem linModeFlow_horiz_ne_zero (α : ℕ) {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0) (q : ℕ)
    (t : ℝ) (w₀ : Fin 2 → ℂ) :
    linModeFlow α n q t w₀ =
      ((Complex.exp (-eigvalMinus α n q * (t : ℂ)) - Complex.exp (-eigvalPlus α n q * (t : ℂ))) *
        (∑ i : Fin 2, w₀ i * star (eigvecMinus α n q i))) • dualVecMinus α n q +
      Complex.exp (-eigvalPlus α n q * (t : ℂ)) • w₀ := by
  rw [linModeFlow_def, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)]

private theorem fin_cases_one {α : Type*} (a b : α) : Fin.cases a (fun _ : Fin 1 ↦ b) 1 = b := rfl

@[simp] theorem linModeFlow_zero (α : ℕ) {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (w₀ : Fin 2 → ℂ) :
    linModeFlow α n q 0 w₀ = w₀ := by
  by_cases hn : n = 0
  · subst hn; rw [linModeFlow_horiz_zero]; ext i; fin_cases i <;> simp [fin_cases_one]
  · rw [linModeFlow_horiz_ne_zero α hn]; simp

/-- Eigenbasis expansion of `linModeFlow` for `n ≠ 0` and nonzero spectral discriminant. -/
theorem linModeFlow_eq_eig_sum (α : ℕ) {k : ℕ} {n : Fin k → ℤ} (hn : n ≠ 0) (q : ℕ)
    (hd : spectralDisc α n q ≠ 0) (t : ℝ) (w₀ : Fin 2 → ℂ) :
    linModeFlow α n q t w₀ =
      (Complex.exp (-eigvalPlus α n q * (t : ℂ)) *
        (∑ i : Fin 2, w₀ i * star (eigvecPlus α n q i))) • dualVecPlus α n q +
      (Complex.exp (-eigvalMinus α n q * (t : ℂ)) *
        (∑ i : Fin 2, w₀ i * star (eigvecMinus α n q i))) • dualVecMinus α n q := by
  rw [linModeFlow_horiz_ne_zero α hn]; nth_rw 2 [← dualVec_basis_decomp α hn q hd w₀]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z))
      (Complex.exp (c * (t : ℂ)) * (c * 1)) (t : ℂ) := ((hasDerivAt_id (t : ℂ)).const_mul c).cexp
  simpa [mul_comm] using h.comp_ofReal

/-- `linModeFlow` solves `w'(t) = -M_α(n, q) w(t)` whenever `q > 0` and `Δ_α(n, q) ≠ 0`. -/
theorem hasDerivAt_linModeFlow (α : ℕ) {k : ℕ} (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q)
    (hd : spectralDisc α n q ≠ 0) (w₀ : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun τ ↦ linModeFlow α n q τ w₀)
      (-(linMatrix α n q *ᵥ linModeFlow α n q t w₀)) t := by
  by_cases hn : n = 0
  · subst hn; set d : ℂ := (dissipSymbol α (0 : Fin k → ℤ) q : ℂ)
    have hdne : d ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (dissipSymbol_pos_of_vert_pos α 0 hq))
    rw [hasDerivAt_pi, Fin.forall_fin_two]; constructor
    · have hf : (fun τ : ℝ ↦ linModeFlow α (0 : Fin k → ℤ) q τ w₀ 0) =
          fun τ : ℝ ↦ Complex.exp (-d * (τ : ℂ)) * w₀ 0 := by
        ext τ; simp [linModeFlow_horiz_zero, d]
      rw [hf]; convert (hasDerivAt_cexp_const_mul (-d) t).mul_const (w₀ 0) using 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linModeFlow_horiz_zero, d]; ring
    · have hf : (fun τ : ℝ ↦ linModeFlow α (0 : Fin k → ℤ) q τ w₀ 1) =
          fun τ : ℝ ↦ w₀ 1 - ((1 - Complex.exp (-d * (τ : ℂ))) / d) * w₀ 0 := by
        ext τ; simp [linModeFlow_horiz_zero, fin_cases_one, d]
      rw [hf]
      have hfull := (hasDerivAt_const t (w₀ 1)).sub
        ((((hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_cexp_const_mul (-d) t)).div_const
          d).mul_const (w₀ 0))
      convert hfull using 1
      simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        linMatrix_apply_one_zero, linMatrix_apply_one_one, one_mul, zero_mul, add_zero,
        linModeFlow_horiz_zero, Fin.cases_zero]
      change -(Complex.exp (-d * (t : ℂ)) * w₀ 0) = _; field_simp [hdne]; ring
  · set cP : ℂ := ∑ i : Fin 2, w₀ i * star (eigvecPlus α n q i)
    set cM : ℂ := ∑ i : Fin 2, w₀ i * star (eigvecMinus α n q i)
    have hf : (fun τ : ℝ ↦ linModeFlow α n q τ w₀) = fun τ : ℝ ↦
        (Complex.exp (-eigvalPlus α n q * (τ : ℂ)) * cP) • dualVecPlus α n q +
        (Complex.exp (-eigvalMinus α n q * (τ : ℂ)) * cM) • dualVecMinus α n q := by
      ext τ i; exact congrFun (linModeFlow_eq_eig_sum α hn q hd τ w₀) i
    rw [hf]
    have hP := ((hasDerivAt_cexp_const_mul (-eigvalPlus α n q) t).mul_const cP).smul_const
      (dualVecPlus α n q)
    have hM := ((hasDerivAt_cexp_const_mul (-eigvalMinus α n q) t).mul_const cM).smul_const
      (dualVecMinus α n q)
    convert hP.add hM using 1
    rw [linModeFlow_eq_eig_sum α hn q hd t w₀, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, linMatrix_mulVec_dualVecPlus α hn q,
      linMatrix_mulVec_dualVecMinus α hn q]
    ext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem hasDerivAt_linModeFlow_of_le_two {k : ℕ} (hk : k ≤ 2) {α : ℕ} (hα : α = 0 ∨ α = 1)
    (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) (w₀ : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun τ ↦ linModeFlow α n q τ w₀)
      (-(linMatrix α n q *ᵥ linModeFlow α n q t w₀)) t :=
  hasDerivAt_linModeFlow α n hq (spectralDisc_ne_zero hk hα n hq) w₀ t

private theorem eq_const_of_hasDerivAt_zero {f : ℝ → ℂ} (h : ∀ t : ℝ, HasDerivAt f 0 t)
    (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun τ ↦ (h τ).differentiableAt) (fun τ ↦ (h τ).deriv) t 0

private theorem eq_of_cexp_mul_eq {a b c : ℂ} (h : Complex.exp a * b = c) :
    b = Complex.exp (-a) * c := by
  rw [← h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- Uniqueness of solutions to `w'(t) = -M_α(n, q) w(t)` whenever `q > 0` and `Δ_α(n, q) ≠ 0`. -/
theorem linModeFlow_unique (α : ℕ) {k : ℕ} (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q)
    (hd : spectralDisc α n q ≠ 0) {w : ℝ → Fin 2 → ℂ} {w₀ : Fin 2 → ℂ}
    (hderiv : ∀ t : ℝ, HasDerivAt w (-(linMatrix α n q *ᵥ w t)) t)
    (h0 : w 0 = w₀) (t : ℝ) : w t = linModeFlow α n q t w₀ := by
  by_cases hn : n = 0
  · subst hn; set d : ℂ := (dissipSymbol α (0 : Fin k → ℤ) q : ℂ)
    have hdne : d ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (dissipSymbol_pos_of_vert_pos α 0 hq))
    have hcomp : ∀ τ : ℝ, HasDerivAt (fun s ↦ w s 0) (-d * w τ 0) τ ∧
        HasDerivAt (fun s ↦ w s 1) (-w τ 0) τ := fun τ ↦ by
      have hpi := hasDerivAt_pi.mp (hderiv τ); refine ⟨?_, ?_⟩
      · convert hpi 0 using 1
        simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          linMatrix_apply_zero_zero, linMatrix_apply_zero_one, buoyancyRatio_zero_of_horiz_zero,
          Complex.ofReal_zero, neg_zero, zero_mul, add_zero, d]; ring
      · convert hpi 1 using 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hw0 : ∀ τ : ℝ, w τ 0 = Complex.exp (-d * (τ : ℂ)) * w₀ 0 := fun τ ↦ by
      have hzero : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Complex.exp (d * (r : ℂ)) * w r 0) 0 s :=
        fun s ↦ by convert (hasDerivAt_cexp_const_mul d s).mul (hcomp s).1 using 1; ring
      have hc : Complex.exp (d * (τ : ℂ)) * w τ 0 = w₀ 0 := by
        simpa [h0] using eq_const_of_hasDerivAt_zero hzero τ
      simpa [neg_mul] using eq_of_cexp_mul_eq hc
    have hw1 : w t 1 = w₀ 1 - ((1 - Complex.exp (-d * (t : ℂ))) / d) * w₀ 0 := by
      have hzero : ∀ s : ℝ, HasDerivAt
          (fun r : ℝ ↦ w r 1 - (Complex.exp (-d * (r : ℂ)) / d) * w₀ 0) 0 s := fun s ↦ by
        convert (hcomp s).2.sub (((hasDerivAt_cexp_const_mul (-d) s).div_const d).mul_const
          (w₀ 0)) using 1
        rw [hw0 s]; field_simp [hdne]; ring
      have hval := eq_const_of_hasDerivAt_zero hzero t
      simp only [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hval
      linear_combination hval
    rw [linModeFlow_horiz_zero]; ext i; fin_cases i
    · simpa [d] using hw0 t
    · simpa [fin_cases_one, d] using hw1
  · have hpair : ∀ (v : Fin 2 → ℂ) (μ : ℂ), (linMatrix α n q)ᵀ *ᵥ (star ∘ v) = μ • (star ∘ v) →
        (∑ i : Fin 2, w t i * star (v i)) =
          Complex.exp (-μ * (t : ℂ)) * (∑ i : Fin 2, w₀ i * star (v i)) := by
      intro v μ heig
      have hdot : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ ∑ i : Fin 2, w r i * star (v i))
          (-μ * ∑ i : Fin 2, w s i * star (v i)) s := fun s ↦ by
        have hpi := hasDerivAt_pi.mp (hderiv s)
        convert HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hpi i).mul_const (star (v i))
          using 1
        have htr : (∑ i : Fin 2, (-(linMatrix α n q *ᵥ w s)) i * star (v i)) =
            -(∑ j : Fin 2, w s j * ((linMatrix α n q)ᵀ *ᵥ (star ∘ v)) j) := by
          simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, Function.comp_apply, Fin.sum_univ_two]; ring
        rw [htr, heig]
        simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Fin.sum_univ_two]; ring
      have hzero : ∀ s : ℝ, HasDerivAt
          (fun r : ℝ ↦ Complex.exp (μ * (r : ℂ)) * ∑ i : Fin 2, w r i * star (v i)) 0 s :=
        fun s ↦ by convert (hasDerivAt_cexp_const_mul μ s).mul (hdot s) using 1; ring
      have hconst := eq_const_of_hasDerivAt_zero hzero t
      simp only [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hconst
      simpa [neg_mul] using eq_of_cexp_mul_eq hconst
    have hP := hpair (eigvecPlus α n q) (eigvalPlus α n q)
      (linMatrix_transpose_mulVec_eigvecPlus α n q)
    have hM := hpair (eigvecMinus α n q) (eigvalMinus α n q)
      (linMatrix_transpose_mulVec_eigvecMinus α n q)
    rw [linModeFlow_eq_eig_sum α hn q hd t w₀, ← hP, ← hM, dualVec_basis_decomp α hn q hd]

theorem linModeFlow_unique_of_le_two {k : ℕ} (hk : k ≤ 2) {α : ℕ} (hα : α = 0 ∨ α = 1)
    (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) {w : ℝ → Fin 2 → ℂ} {w₀ : Fin 2 → ℂ}
    (hderiv : ∀ t : ℝ, HasDerivAt w (-(linMatrix α n q *ᵥ w t)) t)
    (h0 : w 0 = w₀) (t : ℝ) : w t = linModeFlow α n q t w₀ :=
  linModeFlow_unique α n hq (spectralDisc_ne_zero hk hα n hq) hderiv h0 t

/-- Semigroup property of `linModeFlow`. -/
theorem linModeFlow_add (α : ℕ) {k : ℕ} (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q)
    (hd : spectralDisc α n q ≠ 0) (t s : ℝ) (w₀ : Fin 2 → ℂ) :
    linModeFlow α n q (t + s) w₀ = linModeFlow α n q t (linModeFlow α n q s w₀) := by
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun r ↦ linModeFlow α n q (r + s) w₀)
      (-(linMatrix α n q *ᵥ linModeFlow α n q (τ + s) w₀)) τ := fun τ ↦ by
    rw [hasDerivAt_pi]; intro i
    have hcomp := (hasDerivAt_pi.mp (hasDerivAt_linModeFlow α n hq hd w₀ (τ + s)) i).scomp τ
      ((hasDerivAt_id' τ).add_const s)
    simpa [Function.comp_def] using hcomp
  exact linModeFlow_unique α n hq hd hderiv (by simp) t

/-- Modal representation of any solution to `IsLinearBoussinesqSol` at a mode with nonzero
discriminant. -/
theorem isLinearBoussinesqSol_coeff_eq_of_disc_ne_zero (α : ℕ) {k : ℕ} {s : ℝ}
    {u : ℝ → PeriodicStrip.DirichletStripSobolev k s ×
      PeriodicStrip.DirichletStripSobolev k s}
    (hu : IsLinearBoussinesqSol α u) (η : StripFourier.DirichletMode k)
    (hd : spectralDisc α η.1 η.2.1 ≠ 0) (t : ℝ) :
    Fin.cases ((u t).1.coeff η) (fun _ ↦ (u t).2.coeff η) =
      linModeFlow α η.1 η.2.1 t (Fin.cases ((u 0).1.coeff η) (fun _ ↦ (u 0).2.coeff η)) :=
  linModeFlow_unique α η.1 η.2.2 hd (hu η) rfl t

/-- Modal representation of any solution to `IsLinearBoussinesqSol` for `k ≤ 2` and `α ∈ {0, 1}`. -/
theorem isLinearBoussinesqSol_coeff_eq {k : ℕ} (hk : k ≤ 2) {α : ℕ} (hα : α = 0 ∨ α = 1)
    {s : ℝ} {u : ℝ → PeriodicStrip.DirichletStripSobolev k s ×
      PeriodicStrip.DirichletStripSobolev k s}
    (hu : IsLinearBoussinesqSol α u) (η : StripFourier.DirichletMode k) (t : ℝ) :
    Fin.cases ((u t).1.coeff η) (fun _ ↦ (u t).2.coeff η) =
      linModeFlow α η.1 η.2.1 t (Fin.cases ((u 0).1.coeff η) (fun _ ↦ (u 0).2.coeff η)) :=
  isLinearBoussinesqSol_coeff_eq_of_disc_ne_zero α hu η
    (spectralDisc_ne_zero hk hα η.1 η.2.2) t

end StratifiedBoussinesq
