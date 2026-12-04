module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectral Sobolev Interpolation and Noncommutative Matrix Difference Calculus

This module develops Japanese-bracket spectral Sobolev norms and interpolation for finite matrix
families together with noncommutative first- and second-order matrix difference operators attached
to unital ring homomorphisms $R \to \mathrm{M}_m(R)$, providing the algebraic symbol-calculus
counterpart to `PaperLib.RepresentationTheory.Continuous.CompactMultiplier`.

## Main declarations

* `TauCeti.matrixHilbertSchmidtNormSq`, `TauCeti.matrixHilbertSchmidtNorm`: Hilbert–Schmidt squared
  norm and norm on `Matrix n n ℂ`, with nonnegativity and submultiplicativity.
* `TauCeti.spectralBracket`, `TauCeti.spectralSobolevNormSq`: spectral Japanese bracket
  $\langle i \rangle_\lambda = \sqrt{1 + \lambda_i}$ and finite-support spectral Sobolev squared
  norms, with definiteness, monotonicity in the Sobolev order, Hilbert–Schmidt multiplier
  boundedness $H^s \to H^{s - r}$, $H^{-s}$–$H^s$ Cauchy–Schwarz duality, and midpoint
  $(s_1 + s_2)/2$ log-convexity interpolation.
* `RingHom.matrixDiff`, `RingHom.symmTraceDiff`: first-order matrix difference operators
  $\Delta^\Phi_{a, b}(\sigma) = \Phi(\sigma)_{a, b} - \delta_{a, b}\,\sigma$ and symmetrized
  second-order trace difference operators
  $L_{\Phi, \Psi}(\sigma) = -\sum_{a \in m} (\Delta^\Phi_{a, a}(\sigma) +
  \Delta^\Psi_{a, a}(\sigma))$,
  satisfying the first- and second-order noncommutative Leibniz rules and paired unitary trace
  decomposition.
* `RingHom.intForwardShiftHom`, `RingHom.intBackwardShiftHom`,
  `RingHom.symmTraceDiff_intShift_apply`: forward and backward lattice shifts on `ℤ → R` realizing
  the $1$-dimensional discrete Laplacian $2\sigma(k) - \sigma(k + 1) - \sigma(k - 1)$.
-/

public section

open Matrix

namespace TauCeti

/-! ### Spectral Japanese-bracket Sobolev norms and interpolation -/

section SpectralSobolev

/-- Hilbert–Schmidt squared norm `∑ a, ∑ b, ‖A a b‖ ^ 2` of a finite complex matrix `A`. -/
noncomputable def matrixHilbertSchmidtNormSq {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ :=
  ∑ a : n, ∑ b : n, ‖A a b‖ ^ 2

/-- Hilbert–Schmidt norm `√(∑ a, ∑ b, ‖A a b‖ ^ 2)` of a finite complex matrix `A`. -/
noncomputable def matrixHilbertSchmidtNorm {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ :=
  Real.sqrt (matrixHilbertSchmidtNormSq A)

/-- Definitional unfolding of `TauCeti.matrixHilbertSchmidtNormSq`. -/
lemma matrixHilbertSchmidtNormSq_def {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    matrixHilbertSchmidtNormSq A = ∑ a : n, ∑ b : n, ‖A a b‖ ^ 2 := by
  rw [matrixHilbertSchmidtNormSq]

/-- Definitional unfolding of `TauCeti.matrixHilbertSchmidtNorm`. -/
lemma matrixHilbertSchmidtNorm_def {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    matrixHilbertSchmidtNorm A = Real.sqrt (matrixHilbertSchmidtNormSq A) := by
  rw [matrixHilbertSchmidtNorm]

/-- Nonnegativity of `TauCeti.matrixHilbertSchmidtNormSq`. -/
lemma matrixHilbertSchmidtNormSq_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    0 ≤ matrixHilbertSchmidtNormSq A := by
  rw [matrixHilbertSchmidtNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `TauCeti.matrixHilbertSchmidtNorm`. -/
lemma matrixHilbertSchmidtNorm_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    0 ≤ matrixHilbertSchmidtNorm A := by
  rw [matrixHilbertSchmidtNorm_def]
  exact Real.sqrt_nonneg _

/-- Squaring `matrixHilbertSchmidtNorm A` recovers `matrixHilbertSchmidtNormSq A`. -/
@[simp, grind =]
lemma sq_matrixHilbertSchmidtNorm {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    matrixHilbertSchmidtNorm A ^ 2 = matrixHilbertSchmidtNormSq A := by
  rw [matrixHilbertSchmidtNorm_def, Real.sq_sqrt (matrixHilbertSchmidtNormSq_nonneg A)]

/-- The Hilbert–Schmidt squared norm of the zero matrix vanishes. -/
@[simp, grind =]
lemma matrixHilbertSchmidtNormSq_zero {n : Type*} [Fintype n] :
    matrixHilbertSchmidtNormSq (0 : Matrix n n ℂ) = 0 := by
  simp [matrixHilbertSchmidtNormSq_def]

/-- Submultiplicativity of `matrixHilbertSchmidtNormSq`:
`matrixHilbertSchmidtNormSq (A * B) ≤
matrixHilbertSchmidtNormSq A * matrixHilbertSchmidtNormSq B`. -/
theorem matrixHilbertSchmidtNormSq_mul_le {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    matrixHilbertSchmidtNormSq (A * B) ≤
      matrixHilbertSchmidtNormSq A * matrixHilbertSchmidtNormSq B := by
  rw [matrixHilbertSchmidtNormSq_def, matrixHilbertSchmidtNormSq_def,
    matrixHilbertSchmidtNormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  calc
    (∑ b : n, ‖(A * B) a b‖ ^ 2)
      ≤ ∑ b : n, (∑ c : n, ‖A a c‖ ^ 2) * ∑ c : n, ‖B c b‖ ^ 2 :=
      Finset.sum_le_sum fun b _ ↦ by
        calc
          ‖(A * B) a b‖ ^ 2 = ‖∑ c : n, A a c * B c b‖ ^ 2 := rfl
          _ ≤ (∑ c : n, ‖A a c * B c b‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ = (∑ c : n, ‖A a c‖ * ‖B c b‖) ^ 2 := by simp_rw [norm_mul]
          _ ≤ (∑ c : n, ‖A a c‖ ^ 2) * ∑ c : n, ‖B c b‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c ↦ ‖A a c‖) (fun c ↦ ‖B c b‖)
    _ = (∑ c : n, ‖A a c‖ ^ 2) * ∑ c : n, ∑ b : n, ‖B c b‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]

/-- Spectral Japanese bracket `⟨i⟩_λ = √(1 + λ i)` associated to an eigenvalue family
`eig : ι → ℝ`. -/
noncomputable def spectralBracket {ι : Type*} (eig : ι → ℝ) (i : ι) : ℝ :=
  Real.sqrt (1 + eig i)

/-- Definitional unfolding of `TauCeti.spectralBracket`. -/
lemma spectralBracket_apply {ι : Type*} (eig : ι → ℝ) (i : ι) :
    spectralBracket eig i = Real.sqrt (1 + eig i) := by
  rw [spectralBracket]

/-- Nonnegativity of `TauCeti.spectralBracket`. -/
lemma spectralBracket_nonneg {ι : Type*} (eig : ι → ℝ) (i : ι) :
    0 ≤ spectralBracket eig i := by
  rw [spectralBracket_apply]; exact Real.sqrt_nonneg _

/-- Whenever `0 ≤ eig i`, the spectral Japanese bracket satisfies `1 ≤ spectralBracket eig i`. -/
theorem one_le_spectralBracket {ι : Type*} {eig : ι → ℝ} {i : ι} (heig : 0 ≤ eig i) :
    1 ≤ spectralBracket eig i := by
  rw [spectralBracket_apply, Real.one_le_sqrt]; linarith

/-- Positivity of `TauCeti.spectralBracket` whenever `0 ≤ eig i`. -/
theorem spectralBracket_pos {ι : Type*} {eig : ι → ℝ} {i : ι} (heig : 0 ≤ eig i) :
    0 < spectralBracket eig i :=
  zero_lt_one.trans_le (one_le_spectralBracket heig)

/-- Squaring `spectralBracket eig i` gives `1 + eig i` whenever `0 ≤ eig i`. -/
theorem sq_spectralBracket {ι : Type*} {eig : ι → ℝ} {i : ι} (heig : 0 ≤ eig i) :
    spectralBracket eig i ^ 2 = 1 + eig i := by
  rw [spectralBracket_apply, Real.sq_sqrt (by linarith)]

/-- Finite-support spectral Sobolev squared norm
`∑ i ∈ S, (d i : ℝ) * spectralBracket eig i ^ (2 * s) * matrixHilbertSchmidtNormSq (F i)`. -/
noncomputable def spectralSobolevNormSq {ι : Type*} (d : ι → ℕ) (eig : ι → ℝ) (s : ℝ)
    (S : Finset ι) {n : ι → Type*} [∀ i, Fintype (n i)]
    (F : ∀ i : ι, Matrix (n i) (n i) ℂ) : ℝ :=
  ∑ i ∈ S, (d i : ℝ) * (spectralBracket eig i ^ (2 * s)) * matrixHilbertSchmidtNormSq (F i)

/-- Definitional unfolding of `TauCeti.spectralSobolevNormSq`. -/
lemma spectralSobolevNormSq_def {ι : Type*} (d : ι → ℕ) (eig : ι → ℝ) (s : ℝ)
    (S : Finset ι) {n : ι → Type*} [∀ i, Fintype (n i)]
    (F : ∀ i : ι, Matrix (n i) (n i) ℂ) :
    spectralSobolevNormSq d eig s S F =
      ∑ i ∈ S, (d i : ℝ) * (spectralBracket eig i ^ (2 * s)) *
        matrixHilbertSchmidtNormSq (F i) := by
  rw [spectralSobolevNormSq]

/-- Nonnegativity of `TauCeti.spectralSobolevNormSq`. -/
lemma spectralSobolevNormSq_nonneg {ι : Type*} (d : ι → ℕ) (eig : ι → ℝ) (s : ℝ)
    (S : Finset ι) {n : ι → Type*} [∀ i, Fintype (n i)]
    (F : ∀ i : ι, Matrix (n i) (n i) ℂ) :
    0 ≤ spectralSobolevNormSq d eig s S F := by
  rw [spectralSobolevNormSq_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (spectralBracket_nonneg eig i) _))
      (matrixHilbertSchmidtNormSq_nonneg (F i))

/-- At Sobolev order `s = 0`, `spectralSobolevNormSq` reduces to the weighted `L²`-sum. -/
@[simp]
lemma spectralSobolevNormSq_zero_order {ι : Type*} (d : ι → ℕ) (eig : ι → ℝ)
    (S : Finset ι) {n : ι → Type*} [∀ i, Fintype (n i)]
    (F : ∀ i : ι, Matrix (n i) (n i) ℂ) :
    spectralSobolevNormSq d eig 0 S F =
      ∑ i ∈ S, (d i : ℝ) * matrixHilbertSchmidtNormSq (F i) := by
  rw [spectralSobolevNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_zero, Real.rpow_zero, mul_one]

/-- Definiteness of `spectralSobolevNormSq`: under `∀ i, 1 ≤ d i` and `∀ i, 0 ≤ eig i`,
`spectralSobolevNormSq d eig s S F = 0 ↔ ∀ i ∈ S, F i = 0`. -/
theorem spectralSobolevNormSq_eq_zero_iff {ι : Type*} {d : ι → ℕ} {eig : ι → ℝ}
    (hd : ∀ i, 1 ≤ d i) (heig : ∀ i, 0 ≤ eig i) (s : ℝ)
    (S : Finset ι) {n : ι → Type*} [∀ i, Fintype (n i)]
    (F : ∀ i : ι, Matrix (n i) (n i) ℂ) :
    spectralSobolevNormSq d eig s S F = 0 ↔ ∀ i ∈ S, F i = 0 := by
  rw [spectralSobolevNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (spectralBracket_nonneg eig i) _))
      (matrixHilbertSchmidtNormSq_nonneg (F i))]
  refine forall₂_congr fun i _ ↦ ?_
  have hw_pos : 0 < (d i : ℝ) * spectralBracket eig i ^ (2 * s) :=
    mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hd i)))
      (Real.rpow_pos_of_pos (spectralBracket_pos (heig i)) _)
  rw [mul_eq_zero, or_iff_right hw_pos.ne', matrixHilbertSchmidtNormSq_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ Matrix.ext fun a b ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (h a (Finset.mem_univ a))
      b (Finset.mem_univ b))), fun h ↦ ?_⟩
  simp [h]

/-- Monotonicity of `spectralSobolevNormSq` in the Sobolev exponent `s`: under `∀ i, 0 ≤ eig i`,
`s₁ ≤ s₂` implies `spectralSobolevNormSq d eig s₁ S F ≤ spectralSobolevNormSq d eig s₂ S F`. -/
theorem spectralSobolevNormSq_mono {ι : Type*} (d : ι → ℕ) {eig : ι → ℝ}
    (heig : ∀ i, 0 ≤ eig i) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (S : Finset ι) {n : ι → Type*} [∀ i, Fintype (n i)]
    (F : ∀ i : ι, Matrix (n i) (n i) ℂ) :
    spectralSobolevNormSq d eig s₁ S F ≤ spectralSobolevNormSq d eig s₂ S F := by
  rw [spectralSobolevNormSq_def, spectralSobolevNormSq_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_spectralBracket (heig i)) (by linarith))
      (Nat.cast_nonneg _)) (matrixHilbertSchmidtNormSq_nonneg (F i))

/-- Hilbert–Schmidt multiplier boundedness `H^s → H^{s - r}`: if
`matrixHilbertSchmidtNormSq (M i * F i) ≤ C * spectralBracket eig i ^ (2 * r) *
matrixHilbertSchmidtNormSq (F i)` on `S`, then
`spectralSobolevNormSq d eig (s - r) S (fun i ↦ M i * F i) ≤ C * spectralSobolevNormSq d eig s S F`.
-/
theorem spectralSobolevNormSq_mul_le_of_bound {ι : Type*} (d : ι → ℕ) {eig : ι → ℝ}
    (heig : ∀ i, 0 ≤ eig i) (s r : ℝ) {C : ℝ}
    (S : Finset ι) {n : ι → Type*} [∀ i, Fintype (n i)]
    (M F : ∀ i : ι, Matrix (n i) (n i) ℂ)
    (hM : ∀ i ∈ S, matrixHilbertSchmidtNormSq (M i * F i) ≤
      C * (spectralBracket eig i ^ (2 * r)) * matrixHilbertSchmidtNormSq (F i)) :
    spectralSobolevNormSq d eig (s - r) S (fun i ↦ M i * F i) ≤
      C * spectralSobolevNormSq d eig s S F := by
  rw [spectralSobolevNormSq_def, spectralSobolevNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (hM i hi)
    (mul_nonneg (Nat.cast_nonneg (d i))
      (Real.rpow_nonneg (spectralBracket_nonneg eig i) (2 * (s - r))))
  have hpow : spectralBracket eig i ^ (2 * (s - r)) * spectralBracket eig i ^ (2 * r) =
      spectralBracket eig i ^ (2 * s) := by
    rw [← Real.rpow_add (spectralBracket_pos (heig i))]; congr 1; ring
  calc
    (d i : ℝ) * (spectralBracket eig i ^ (2 * (s - r))) *
        matrixHilbertSchmidtNormSq (M i * F i)
      ≤ (d i : ℝ) * (spectralBracket eig i ^ (2 * (s - r))) *
          (C * (spectralBracket eig i ^ (2 * r)) * matrixHilbertSchmidtNormSq (F i)) := h1
    _ = C * ((d i : ℝ) *
          (spectralBracket eig i ^ (2 * (s - r)) * spectralBracket eig i ^ (2 * r)) *
          matrixHilbertSchmidtNormSq (F i)) := by ring
    _ = C * ((d i : ℝ) * (spectralBracket eig i ^ (2 * s)) *
          matrixHilbertSchmidtNormSq (F i)) := by rw [hpow]

/-- Spectral `H^{-s}`–`H^s` Cauchy–Schwarz duality inequality over finite subsets `S`:
`(∑ i ∈ S, d i * ‖F i‖_HS * ‖H i‖_HS) ^ 2 ≤ ‖F‖_{H^{-s}(S)} ^ 2 * ‖H‖_{H^s(S)} ^ 2`. -/
theorem spectralSobolevNormSq_duality_le {ι : Type*} (d : ι → ℕ) {eig : ι → ℝ}
    (heig : ∀ i, 0 ≤ eig i) (s : ℝ)
    (S : Finset ι) {n : ι → Type*} [∀ i, Fintype (n i)]
    (F H : ∀ i : ι, Matrix (n i) (n i) ℂ) :
    (∑ i ∈ S, (d i : ℝ) * matrixHilbertSchmidtNorm (F i) * matrixHilbertSchmidtNorm (H i)) ^ 2 ≤
      spectralSobolevNormSq d eig (-s) S F * spectralSobolevNormSq d eig s S H := by
  let a : ι → ℝ := fun i ↦
    Real.sqrt ((d i : ℝ) * spectralBracket eig i ^ (2 * -s) * matrixHilbertSchmidtNormSq (F i))
  let b : ι → ℝ := fun i ↦
    Real.sqrt ((d i : ℝ) * spectralBracket eig i ^ (2 * s) * matrixHilbertSchmidtNormSq (H i))
  have ha_nn : ∀ i, 0 ≤ (d i : ℝ) * spectralBracket eig i ^ (2 * -s) *
      matrixHilbertSchmidtNormSq (F i) := fun i ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (spectralBracket_nonneg eig i) _))
      (matrixHilbertSchmidtNormSq_nonneg (F i))
  have hb_nn : ∀ i, 0 ≤ (d i : ℝ) * spectralBracket eig i ^ (2 * s) *
      matrixHilbertSchmidtNormSq (H i) := fun i ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (spectralBracket_nonneg eig i) _))
      (matrixHilbertSchmidtNormSq_nonneg (H i))
  have hterm : ∀ i : ι,
      (d i : ℝ) * matrixHilbertSchmidtNorm (F i) * matrixHilbertSchmidtNorm (H i) =
        a i * b i := fun i ↦ by
    have hlhs_nn : 0 ≤ (d i : ℝ) * matrixHilbertSchmidtNorm (F i) *
        matrixHilbertSchmidtNorm (H i) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (matrixHilbertSchmidtNorm_nonneg (F i)))
        (matrixHilbertSchmidtNorm_nonneg (H i))
    have hpow : spectralBracket eig i ^ (2 * -s) * spectralBracket eig i ^ (2 * s) = 1 := by
      rw [← Real.rpow_add (spectralBracket_pos (heig i))]; ring_nf; exact Real.rpow_zero _
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_mul (ha_nn i)]
    congr 1
    calc
      ((d i : ℝ) * matrixHilbertSchmidtNorm (F i) * matrixHilbertSchmidtNorm (H i)) ^ 2
        = (d i : ℝ) ^ 2 * matrixHilbertSchmidtNormSq (F i) *
            matrixHilbertSchmidtNormSq (H i) := by
            rw [← sq_matrixHilbertSchmidtNorm (F i), ← sq_matrixHilbertSchmidtNorm (H i)]; ring
      _ = (d i : ℝ) ^ 2 *
            (spectralBracket eig i ^ (2 * -s) * spectralBracket eig i ^ (2 * s)) *
            matrixHilbertSchmidtNormSq (F i) * matrixHilbertSchmidtNormSq (H i) := by
            rw [hpow, mul_one]
      _ = _ := by ring
  simp_rw [hterm]
  calc
    (∑ i ∈ S, a i * b i) ^ 2
      ≤ (∑ i ∈ S, a i ^ 2) * ∑ i ∈ S, b i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq S a b
    _ = spectralSobolevNormSq d eig (-s) S F * spectralSobolevNormSq d eig s S H := by
      rw [spectralSobolevNormSq_def, spectralSobolevNormSq_def]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (ha_nn i)
      · exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hb_nn i)

/-- Midpoint `(s₁ + s₂) / 2` log-convexity interpolation inequality for `spectralSobolevNormSq`:
`spectralSobolevNormSq d eig ((s₁ + s₂) / 2) S F ^ 2 ≤
spectralSobolevNormSq d eig s₁ S F * spectralSobolevNormSq d eig s₂ S F`. -/
theorem spectralSobolevNormSq_interpolation_le {ι : Type*} (d : ι → ℕ) {eig : ι → ℝ}
    (heig : ∀ i, 0 ≤ eig i) (s₁ s₂ : ℝ)
    (S : Finset ι) {n : ι → Type*} [∀ i, Fintype (n i)]
    (F : ∀ i : ι, Matrix (n i) (n i) ℂ) :
    spectralSobolevNormSq d eig ((s₁ + s₂) / 2) S F ^ 2 ≤
      spectralSobolevNormSq d eig s₁ S F * spectralSobolevNormSq d eig s₂ S F := by
  let a : ι → ℝ := fun i ↦
    Real.sqrt ((d i : ℝ) * spectralBracket eig i ^ (2 * s₁) * matrixHilbertSchmidtNormSq (F i))
  let b : ι → ℝ := fun i ↦
    Real.sqrt ((d i : ℝ) * spectralBracket eig i ^ (2 * s₂) * matrixHilbertSchmidtNormSq (F i))
  have hterm_nn : ∀ t : ℝ, ∀ i : ι,
      0 ≤ (d i : ℝ) * spectralBracket eig i ^ (2 * t) * matrixHilbertSchmidtNormSq (F i) :=
    fun t i ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (spectralBracket_nonneg eig i) _))
      (matrixHilbertSchmidtNormSq_nonneg (F i))
  have hmid : ∀ i : ι,
      (d i : ℝ) * spectralBracket eig i ^ (2 * ((s₁ + s₂) / 2)) *
        matrixHilbertSchmidtNormSq (F i) = a i * b i := fun i ↦ by
    have hpow : (spectralBracket eig i ^ (2 * ((s₁ + s₂) / 2))) ^ 2 =
        spectralBracket eig i ^ (2 * s₁) * spectralBracket eig i ^ (2 * s₂) := by
      rw [sq, ← Real.rpow_add (spectralBracket_pos (heig i)),
        ← Real.rpow_add (spectralBracket_pos (heig i))]
      congr 1; ring
    rw [← Real.sqrt_sq (hterm_nn ((s₁ + s₂) / 2) i), ← Real.sqrt_mul (hterm_nn s₁ i)]
    congr 1
    calc
      ((d i : ℝ) * spectralBracket eig i ^ (2 * ((s₁ + s₂) / 2)) *
          matrixHilbertSchmidtNormSq (F i)) ^ 2
        = (d i : ℝ) ^ 2 * (spectralBracket eig i ^ (2 * ((s₁ + s₂) / 2))) ^ 2 *
            matrixHilbertSchmidtNormSq (F i) ^ 2 := by ring
      _ = (d i : ℝ) ^ 2 *
            (spectralBracket eig i ^ (2 * s₁) * spectralBracket eig i ^ (2 * s₂)) *
            matrixHilbertSchmidtNormSq (F i) ^ 2 := by rw [hpow]
      _ = _ := by ring
  rw [spectralSobolevNormSq_def]
  simp_rw [hmid]
  calc
    (∑ i ∈ S, a i * b i) ^ 2
      ≤ (∑ i ∈ S, a i ^ 2) * ∑ i ∈ S, b i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq S a b
    _ = spectralSobolevNormSq d eig s₁ S F * spectralSobolevNormSq d eig s₂ S F := by
      rw [spectralSobolevNormSq_def, spectralSobolevNormSq_def]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hterm_nn s₁ i)
      · exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hterm_nn s₂ i)

end SpectralSobolev

end TauCeti

/-! ### Ring-homomorphism matrix difference calculus and noncommutative Leibniz rules -/

namespace RingHom

section MatrixDifference

variable {R m : Type*} [Ring R] [Fintype m] [DecidableEq m]

/-- First-order matrix difference operator $\Delta^\Phi_{a, b}(\sigma) = \Phi(\sigma)_{a, b} -
\delta_{a, b}\,\sigma$ attached to a unital ring homomorphism `Φ : R →+* Matrix m m R`. -/
def matrixDiff (Φ : R →+* Matrix m m R) (a b : m) (σ : R) : R :=
  Φ σ a b - if a = b then σ else 0

/-- Definitional unfolding of `RingHom.matrixDiff`. -/
lemma matrixDiff_def (Φ : R →+* Matrix m m R) (a b : m) (σ : R) :
    Φ.matrixDiff a b σ = Φ σ a b - if a = b then σ else 0 := by
  rw [matrixDiff]

/-- Every first-order matrix difference operator vanishes on `0 : R`. -/
@[simp, grind =]
lemma matrixDiff_zero (Φ : R →+* Matrix m m R) (a b : m) :
    Φ.matrixDiff a b 0 = 0 := by
  simp [matrixDiff_def]

/-- A first-order matrix difference operator annihilates the multiplicative identity `1 : R`. -/
@[simp, grind =]
theorem matrixDiff_one (Φ : R →+* Matrix m m R) (a b : m) :
    Φ.matrixDiff a b 1 = 0 := by
  simp [matrixDiff_def, Matrix.one_apply]

/-- Additivity of `RingHom.matrixDiff`. -/
lemma matrixDiff_add (Φ : R →+* Matrix m m R) (a b : m) (σ τ : R) :
    Φ.matrixDiff a b (σ + τ) = Φ.matrixDiff a b σ + Φ.matrixDiff a b τ := by
  rw [matrixDiff_def, matrixDiff_def, matrixDiff_def, map_add, Matrix.add_apply]
  split_ifs <;> abel

/-- Negation compatibility of `RingHom.matrixDiff`. -/
lemma matrixDiff_neg (Φ : R →+* Matrix m m R) (a b : m) (σ : R) :
    Φ.matrixDiff a b (-σ) = -Φ.matrixDiff a b σ := by
  rw [matrixDiff_def, matrixDiff_def, map_neg, Matrix.neg_apply]
  split_ifs <;> abel

/-- Subtraction compatibility of `RingHom.matrixDiff`. -/
lemma matrixDiff_sub (Φ : R →+* Matrix m m R) (a b : m) (σ τ : R) :
    Φ.matrixDiff a b (σ - τ) = Φ.matrixDiff a b σ - Φ.matrixDiff a b τ := by
  rw [sub_eq_add_neg, matrixDiff_add, matrixDiff_neg, ← sub_eq_add_neg]

/-- First-order noncommutative Leibniz rule for `RingHom.matrixDiff`:
`Φ.matrixDiff a b (σ * τ) = Φ.matrixDiff a b σ * τ + σ * Φ.matrixDiff a b τ +
∑ c, Φ.matrixDiff a c σ * Φ.matrixDiff c b τ`. -/
theorem matrixDiff_mul (Φ : R →+* Matrix m m R) (a b : m) (σ τ : R) :
    Φ.matrixDiff a b (σ * τ) =
      Φ.matrixDiff a b σ * τ + σ * Φ.matrixDiff a b τ +
        ∑ c : m, Φ.matrixDiff a c σ * Φ.matrixDiff c b τ := by
  have hc : ∀ c : m, Φ.matrixDiff a c σ * Φ.matrixDiff c b τ =
      Φ σ a c * Φ τ c b -
        (if c = b then Φ σ a c * τ else 0) -
        ((if a = c then σ * Φ τ c b else 0) -
          (if a = c then (if c = b then σ * τ else 0) else 0)) := fun c ↦ by
    rw [matrixDiff_def, matrixDiff_def, sub_mul, mul_sub, mul_sub]
    split_ifs <;> simp
  have hmul : ∑ c : m, Φ σ a c * Φ τ c b = Φ (σ * τ) a b := by
    rw [map_mul, Matrix.mul_apply]
  simp_rw [hc, Finset.sum_sub_distrib, hmul]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [matrixDiff_def, matrixDiff_def, matrixDiff_def, sub_mul, mul_sub]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- Symmetrized second-order trace difference operator
$L_{\Phi, \Psi}(\sigma) = -\sum_{a \in m} (\Delta^\Phi_{a, a}(\sigma) +
\Delta^\Psi_{a, a}(\sigma))$ attached to a pair of unital ring homomorphisms
`Φ Ψ : R →+* Matrix m m R`. -/
def symmTraceDiff (Φ Ψ : R →+* Matrix m m R) (σ : R) : R :=
  -∑ a : m, (Φ.matrixDiff a a σ + Ψ.matrixDiff a a σ)

/-- Definitional unfolding of `RingHom.symmTraceDiff`. -/
lemma symmTraceDiff_def (Φ Ψ : R →+* Matrix m m R) (σ : R) :
    Φ.symmTraceDiff Ψ σ = -∑ a : m, (Φ.matrixDiff a a σ + Ψ.matrixDiff a a σ) := by
  rw [symmTraceDiff]

/-- `RingHom.symmTraceDiff` vanishes on `0 : R`. -/
@[simp, grind =]
lemma symmTraceDiff_zero (Φ Ψ : R →+* Matrix m m R) :
    Φ.symmTraceDiff Ψ 0 = 0 := by
  simp [symmTraceDiff_def]

/-- `RingHom.symmTraceDiff` vanishes on `1 : R`. -/
@[simp, grind =]
lemma symmTraceDiff_one (Φ Ψ : R →+* Matrix m m R) :
    Φ.symmTraceDiff Ψ 1 = 0 := by
  simp [symmTraceDiff_def]

/-- Second-order noncommutative Leibniz rule for `RingHom.symmTraceDiff`. -/
theorem symmTraceDiff_mul (Φ Ψ : R →+* Matrix m m R) (σ τ : R) :
    Φ.symmTraceDiff Ψ (σ * τ) =
      Φ.symmTraceDiff Ψ σ * τ + σ * Φ.symmTraceDiff Ψ τ -
        ∑ a : m, ∑ c : m,
          (Φ.matrixDiff a c σ * Φ.matrixDiff c a τ +
            Ψ.matrixDiff a c σ * Ψ.matrixDiff c a τ) := by
  rw [symmTraceDiff_def, symmTraceDiff_def, symmTraceDiff_def, neg_mul, mul_neg,
    Finset.sum_mul, Finset.mul_sum]
  have ha : ∀ a : m,
      Φ.matrixDiff a a (σ * τ) + Ψ.matrixDiff a a (σ * τ) =
        (Φ.matrixDiff a a σ + Ψ.matrixDiff a a σ) * τ +
          σ * (Φ.matrixDiff a a τ + Ψ.matrixDiff a a τ) +
          ∑ c : m, (Φ.matrixDiff a c σ * Φ.matrixDiff c a τ +
            Ψ.matrixDiff a c σ * Ψ.matrixDiff c a τ) := fun a ↦ by
    rw [Φ.matrixDiff_mul a a σ τ, Ψ.matrixDiff_mul a a σ τ, Finset.sum_add_distrib,
      add_mul, mul_add]
    abel
  simp_rw [ha, Finset.sum_add_distrib]
  abel

/-- Paired unitary trace decomposition: whenever `∀ a σ, ∑ c : m, Φ (Ψ σ c a) a c = σ`, one has
`∑ a : m, ∑ c : m, Φ.matrixDiff a c (Ψ.matrixDiff c a σ) = Φ.symmTraceDiff Ψ σ`. -/
theorem sum_sum_matrixDiff_comp_eq_symmTraceDiff (Φ Ψ : R →+* Matrix m m R)
    (hunit : ∀ (a : m) (σ : R), (∑ c : m, Φ (Ψ σ c a) a c) = σ) (σ : R) :
    (∑ a : m, ∑ c : m, Φ.matrixDiff a c (Ψ.matrixDiff c a σ)) =
      Φ.symmTraceDiff Ψ σ := by
  have hrow : ∀ a : m, (∑ c : m, Φ.matrixDiff a c (Ψ.matrixDiff c a σ)) =
      -(Φ.matrixDiff a a σ + Ψ.matrixDiff a a σ) := fun a ↦ by
    have hterm : ∀ c : m, Φ.matrixDiff a c (Ψ.matrixDiff c a σ) =
        Φ (Ψ σ c a) a c -
          if a = c then Φ σ a a + Ψ σ a a - σ else 0 := fun c ↦ by
      rw [matrixDiff_def, matrixDiff_def, map_sub, Matrix.sub_apply]
      by_cases hac : a = c
      · subst hac; simp; abel
      · simp [hac, Ne.symm hac]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, hunit a σ]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, matrixDiff_def]
    abel
  simp_rw [hrow, Finset.sum_neg_distrib, symmTraceDiff_def]

variable (R) in
/-- Forward integer lattice shift homomorphism `(ℤ → R) →+* Matrix Unit Unit (ℤ → R)`. -/
def intForwardShiftHom : (ℤ → R) →+* Matrix Unit Unit (ℤ → R) where
  toFun σ := Matrix.of fun _ _ k ↦ σ (k + 1)
  map_one' := by ext ⟨⟩ ⟨⟩ k; rfl
  map_mul' _ _ := by ext ⟨⟩ ⟨⟩ k; simp [Matrix.mul_apply]
  map_zero' := by ext ⟨⟩ ⟨⟩ k; rfl
  map_add' _ _ := by ext ⟨⟩ ⟨⟩ k; rfl

variable (R) in
/-- Backward integer lattice shift homomorphism `(ℤ → R) →+* Matrix Unit Unit (ℤ → R)`. -/
def intBackwardShiftHom : (ℤ → R) →+* Matrix Unit Unit (ℤ → R) where
  toFun σ := Matrix.of fun _ _ k ↦ σ (k - 1)
  map_one' := by ext ⟨⟩ ⟨⟩ k; rfl
  map_mul' _ _ := by ext ⟨⟩ ⟨⟩ k; simp [Matrix.mul_apply]
  map_zero' := by ext ⟨⟩ ⟨⟩ k; rfl
  map_add' _ _ := by ext ⟨⟩ ⟨⟩ k; rfl

/-- Pointwise evaluation of `RingHom.intForwardShiftHom`. -/
@[simp, grind =]
lemma intForwardShiftHom_apply (σ : ℤ → R) (u v : Unit) (k : ℤ) :
    intForwardShiftHom R σ u v k = σ (k + 1) := by
  rw [intForwardShiftHom]; rfl

/-- Pointwise evaluation of `RingHom.intBackwardShiftHom`. -/
@[simp, grind =]
lemma intBackwardShiftHom_apply (σ : ℤ → R) (u v : Unit) (k : ℤ) :
    intBackwardShiftHom R σ u v k = σ (k - 1) := by
  rw [intBackwardShiftHom]; rfl

/-- The forward and backward integer lattice shifts satisfy the paired unitary trace identity. -/
theorem sum_intForward_intBackward_shift (a : Unit) (σ : ℤ → R) :
    (∑ c : Unit, intForwardShiftHom R (intBackwardShiftHom R σ c a) a c) = σ := by
  ext k; simp

/-- On `ℤ → R` with singleton index type `Unit`, forward and backward lattice shifts realize the
`1`-dimensional discrete Laplacian `2 * σ k - σ (k + 1) - σ (k - 1)`. -/
theorem symmTraceDiff_intShift_apply (σ : ℤ → R) (k : ℤ) :
    (intForwardShiftHom R).symmTraceDiff (intBackwardShiftHom R) σ k =
      2 * σ k - σ (k + 1) - σ (k - 1) := by
  rw [symmTraceDiff_def]
  simp only [matrixDiff_def, Fintype.univ_punit, Finset.sum_singleton, ↓reduceIte,
    Pi.neg_apply, Pi.add_apply, Pi.sub_apply, intForwardShiftHom_apply, intBackwardShiftHom_apply,
    two_mul]
  abel

end MatrixDifference

end RingHom
