module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous

/-!
# Matrix-Valued Positive-Definite Kernels and Cramér's Spectral Density Theorem

This module develops the theory of matrix-valued positive-definite kernels on additive commutative
groups, the angular-frequency Fourier transform and inversion on finite-dimensional real inner
product spaces, and Cramér's 1940 spectral density characterization for continuous entrywise `L¹`
matrix-valued covariance functions:

1. **Matrix-valued positive-definite kernels (`Matrix.IsPosDefKernel`)**:
   a function `C : G → Matrix ι ι ℂ` on an additive commutative group `G` is positive definite
   when every finite block Hermitian form
   `∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) * C (s k - s l) i j` is a nonnegative real number.
   We establish closure under zero, addition, nonnegative real scaling, and matrix congruence
   `h ↦ B * C h * Bᴴ`; scalar quadratic projections `h ↦ ∑ i, ∑ j, u i * conj (u j) * C h i j`
   into `TauCeti.IsPositiveDefiniteSub` (including diagonal entries); Hermitian reflection symmetry
   `C (-h) = (C h)ᴴ`; positive semidefiniteness of `C 0`; `1 × 1` equivalence with
   `TauCeti.IsPositiveDefiniteSub`; and the `2 × 2` Hermitian positive-semidefinite entrywise
   Cauchy–Schwarz / determinant inequalities (`Matrix.PosSemidef.norm_sq_le_mul_diag`,
   `Matrix.PosSemidef.diag_re_nonneg`, `Matrix.PosSemidef.diag_im_eq_zero`,
   `Matrix.PosSemidef.apply_eq_conj_swap`).
2. **Angular-frequency Euclidean Fourier transform and inversion**:
   on a finite-dimensional real inner product space `E`, we define the spectral density transform
   `MeasureTheory.spectralDensityTransform C ω = (2π)^{-d} ∫_E exp(-i ⟪ω, h⟫) C(h) dh` and the
   spectral covariance transform
   `MeasureTheory.spectralCovTransform f h = ∫_E exp(i ⟪ω, h⟫) f(ω) dω`,
   together with their entrywise matrix counterparts `Matrix.spectralDensityTransform` and
   `Matrix.spectralCovTransform`. Bridging to Mathlib's `𝓕` and `𝓕⁻` via the frequency scaling
   `ω ↦ (2π)⁻¹ • ω` yields linearity, conjugation laws, continuity on `L¹`, two-sided Fourier
   inversion, and `L¹` almost-everywhere (and continuous pointwise) uniqueness.
3. **Cramér's Spectral Density Theorem (1940)**:
   - *Sufficiency* (`Matrix.continuous_and_isPosDefKernel_spectralCovTransform`): if
     `f : E → Matrix ι ι ℂ` is entrywise integrable and a.e. positive semidefinite, then
     `Matrix.spectralCovTransform f` is entrywise continuous and satisfies `Matrix.IsPosDefKernel`.
   - *Necessity and inversion* (`Matrix.spectralDensityTransform_posSemidef_and_inversion`): if
     `C : E → Matrix ι ι ℂ` is entrywise continuous, entrywise integrable, and satisfies
     `Matrix.IsPosDefKernel C`, then `f = Matrix.spectralDensityTransform C` is entrywise
     continuous, entrywise integrable, everywhere positive semidefinite, and satisfies
     `Matrix.spectralCovTransform f h = C h` for all `h`.
   - *Equivalence* (`Matrix.isPosDefKernel_iff_exists_posSemidef_spectralDensity`): characterization
     of `Matrix.IsPosDefKernel C` for entrywise continuous `L¹` matrix functions via existence of
     an entrywise integrable a.e. positive-semidefinite spectral density (and uniquely up to a.e.
     equality, or pointwise among continuous densities).
4. **Sharpness and non-vacuity witnesses on nontrivial carriers**:
   the Gaussian identity covariance `h ↦ exp (-‖h‖²) • 1` on `E = ℝ`, `ι = Fin 2` is positive
   definite with strictly positive Gaussian spectral density; `-1` fails `Matrix.IsPosDefKernel`;
   and the constant `1` matrix on `ℝ` is continuous and `IsPosDefKernel` yet admits no `L¹`
   spectral density by the Riemann–Lebesgue lemma, proving that the `L¹` hypothesis in Cramér's
   density theorem is sharp.

## Main declarations

* `Matrix.IsPosDefKernel`, `Matrix.isPosDefKernel_def`, `Matrix.isPosDefKernel_iff`:
  matrix-valued positive-definite kernels on additive commutative groups.
* `Matrix.isPosDefKernel_zero`, `Matrix.IsPosDefKernel.add`, `Matrix.IsPosDefKernel.smul_nonneg`,
  `Matrix.IsPosDefKernel.conjTranspose_mul_mul`,
  `Matrix.IsPosDefKernel.isPositiveDefiniteSub_quadratic`,
  `Matrix.IsPosDefKernel.isPositiveDefiniteSub_diag`,
  `Matrix.IsPosDefKernel.apply_neg_eq_conjTranspose`,
  `Matrix.IsPosDefKernel.apply_eq_conj_neg_swap`, `Matrix.IsPosDefKernel.posSemidef_zero`,
  `Matrix.isPosDefKernel_iff_isPositiveDefiniteSub_finOne`: structural properties and `1 × 1`
  equivalence.
* `Matrix.PosSemidef.diag_re_nonneg`, `Matrix.PosSemidef.diag_im_eq_zero`,
  `Matrix.PosSemidef.apply_eq_conj_swap`, `Matrix.PosSemidef.norm_sq_le_mul_diag`:
  entrywise Hermitian positive-semidefinite Cauchy–Schwarz inequalities.
* `MeasureTheory.spectralDensityTransform`, `MeasureTheory.spectralDensityTransform_def`,
  `MeasureTheory.spectralDensityTransform_apply`,
  `MeasureTheory.spectralDensityTransform_eq_fourier`, `MeasureTheory.spectralCovTransform`,
  `MeasureTheory.spectralCovTransform_def`, `MeasureTheory.spectralCovTransform_apply`,
  `MeasureTheory.spectralCovTransform_eq_fourierInv`,
  `MeasureTheory.spectralCovTransform_spectralDensityTransform`,
  `MeasureTheory.spectralDensityTransform_spectralCovTransform`,
  `MeasureTheory.ae_eq_of_spectralCovTransform_eq`,
  `MeasureTheory.eq_of_spectralCovTransform_eq`: angular-frequency Fourier transform, inversion,
  and uniqueness.
* `Matrix.spectralDensityTransform`, `Matrix.spectralDensityTransform_def`,
  `Matrix.spectralDensityTransform_apply`, `Matrix.spectralCovTransform`,
  `Matrix.spectralCovTransform_def`, `Matrix.spectralCovTransform_apply`:
  entrywise matrix spectral transforms.
* `Matrix.continuous_and_isPosDefKernel_spectralCovTransform`,
  `Matrix.spectralDensityTransform_posSemidef_and_inversion`,
  `Matrix.isPosDefKernel_iff_exists_posSemidef_spectralDensity`:
  Cramér's Spectral Density Theorem (1940).
* `Matrix.isPosDefKernel_gaussianIdentity`, `Matrix.not_isPosDefKernel_neg_one`,
  `Matrix.exists_isPosDefKernel_and_not`, `Matrix.isPosDefKernel_const_one`,
  `Matrix.not_exists_integrable_spectralCovTransform_const_one`:
  positive, negative, and sharpness witnesses.
-/

public section

open Complex ComplexConjugate Filter MeasureTheory
open scoped ComplexOrder FourierTransform Matrix RealInnerProductSpace Topology

/-! ### Part 1: Matrix-valued positive-definite kernels and PSD entry bounds -/

namespace Matrix

section PosSemidefBounds

variable {ι : Type*}

/-- Every diagonal entry of a complex positive-semidefinite matrix has nonnegative real part. -/
theorem PosSemidef.diag_re_nonneg {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i : ι) :
    0 ≤ (M i i).re :=
  (Complex.nonneg_iff.mp (hM.diag_nonneg (i := i))).1

/-- Every diagonal entry of a complex positive-semidefinite matrix has vanishing imaginary part. -/
theorem PosSemidef.diag_im_eq_zero {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i : ι) :
    (M i i).im = 0 :=
  ((Complex.nonneg_iff.mp (hM.diag_nonneg (i := i))).2).symm

/-- Entrywise conjugate symmetry of a complex positive-semidefinite matrix:
`M i j = conj (M j i)`. -/
theorem PosSemidef.apply_eq_conj_swap {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i j : ι) :
    M i j = conj (M j i) := by
  simpa only [starRingEnd_apply] using (hM.isHermitian.apply i j).symm

/-- Entrywise Cauchy–Schwarz / `2 × 2` determinant inequality for complex positive-semidefinite
matrices: `‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re`. -/
theorem PosSemidef.norm_sq_le_mul_diag {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i j : ι) :
    ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by
  have h := hM.normSq_le i j
  rwa [RCLike.normSq_eq_def', RCLike.re_to_complex, RCLike.re_to_complex] at h

end PosSemidefBounds

section PosDefKernel

variable {G ι : Type*} [AddCommGroup G] [Fintype ι]

/-- Helper swapping two adjacent pairs of finite sums:
`∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d`. -/
private theorem sum_comm_pair {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [AddCommMonoid M] (F : α → β → γ → δ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d
      = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d := Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

/-- Helper evaluating the quadratic form `∑ p, ∑ q, u p * conj (u q) * M p q` at a two-point
vector `e_i + c • e_j`. -/
private theorem sum_quad_single_add_single [DecidableEq ι] (M : Matrix ι ι ℂ)
    (i j : ι) (c : ℂ) :
    (∑ p, ∑ q, (Pi.single i (1 : ℂ) + Pi.single j c : ι → ℂ) p *
        conj ((Pi.single i (1 : ℂ) + Pi.single j c : ι → ℂ) q) * M p q) =
      M i i + conj c * M i j + c * M j i + (c * conj c) * M j j := by
  have hsingle (k : ι) (z : ℂ) (g : ι → ℂ) :
      (∑ p, (Pi.single k z : ι → ℂ) p * g p) = z * g k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro p _ hpk; simp [Pi.single_eq_of_ne hpk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hsingle_conj (k : ι) (z : ℂ) (g : ι → ℂ) :
      (∑ q, conj ((Pi.single k z : ι → ℂ) q) * g q) = conj z * g k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro q _ hqk; simp [Pi.single_eq_of_ne hqk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hrow (p : ι) :
      (∑ q, (Pi.single i (1 : ℂ) + Pi.single j c : ι → ℂ) p *
          conj ((Pi.single i (1 : ℂ) + Pi.single j c : ι → ℂ) q) * M p q) =
        (Pi.single i (1 : ℂ) + Pi.single j c : ι → ℂ) p * (M p i + conj c * M p j) := by
    have hsplit : ∀ q,
        (Pi.single i (1 : ℂ) + Pi.single j c : ι → ℂ) p *
            conj ((Pi.single i (1 : ℂ) + Pi.single j c : ι → ℂ) q) * M p q =
          (Pi.single i (1 : ℂ) + Pi.single j c : ι → ℂ) p *
            (conj ((Pi.single i (1 : ℂ) : ι → ℂ) q) * M p q +
             conj ((Pi.single j c : ι → ℂ) q) * M p q) := fun q ↦ by
      simp only [Pi.add_apply, map_add]; ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, hsingle_conj, map_one, one_mul]
  simp_rw [hrow]
  have hcol : ∀ p,
      (Pi.single i (1 : ℂ) + Pi.single j c : ι → ℂ) p * (M p i + conj c * M p j) =
        (Pi.single i (1 : ℂ) : ι → ℂ) p * (M p i + conj c * M p j) +
        (Pi.single j c : ι → ℂ) p * (M p i + conj c * M p j) := fun p ↦ by
    simp only [Pi.add_apply, add_mul]
  simp_rw [hcol, Finset.sum_add_distrib, hsingle]
  ring

/-- A matrix-valued function `C : G → Matrix ι ι ℂ` on an additive commutative group is a
**positive-definite kernel** when for every finite family of lag locations `s : Fin n → G` and
complex weights `a : ι → Fin n → ℂ`, the Hermitian quadratic form
`∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) * C (s k - s l) i j` is real and nonnegative. -/
def IsPosDefKernel (C : G → Matrix ι ι ℂ) : Prop :=
  ∀ (n : ℕ) (a : ι → Fin n → ℂ) (s : Fin n → G),
    0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) * C (s k - s l) i j

/-- Definitional unfolding of `Matrix.IsPosDefKernel`. -/
theorem isPosDefKernel_def (C : G → Matrix ι ι ℂ) :
    IsPosDefKernel C =
      (∀ (n : ℕ) (a : ι → Fin n → ℂ) (s : Fin n → G),
        0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) * C (s k - s l) i j) := by
  rfl

/-- Characterization of `Matrix.IsPosDefKernel` by finite quadratic forms. -/
theorem isPosDefKernel_iff {C : G → Matrix ι ι ℂ} :
    IsPosDefKernel C ↔
      ∀ (n : ℕ) (a : ι → Fin n → ℂ) (s : Fin n → G),
        0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) * C (s k - s l) i j := by
  rfl

/-- The zero matrix-valued function is a positive-definite kernel. -/
theorem isPosDefKernel_zero : IsPosDefKernel (fun _ : G ↦ (0 : Matrix ι ι ℂ)) := by
  rw [isPosDefKernel_iff]
  intro n a s
  simp

/-- Pointwise sums of matrix-valued positive-definite kernels are positive definite. -/
theorem IsPosDefKernel.add {C₁ C₂ : G → Matrix ι ι ℂ}
    (h₁ : IsPosDefKernel C₁) (h₂ : IsPosDefKernel C₂) :
    IsPosDefKernel (fun h ↦ C₁ h + C₂ h) := by
  rw [isPosDefKernel_iff] at h₁ h₂ ⊢
  intro n a s
  have hsum :
      (∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) * (C₁ (s k - s l) + C₂ (s k - s l)) i j) =
        (∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) * C₁ (s k - s l) i j) +
        (∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) * C₂ (s k - s l) i j) := by
    simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hsum]
  exact add_nonneg (h₁ n a s) (h₂ n a s)

/-- Nonnegative real scalar multiples of a matrix-valued positive-definite kernel are positive
definite. -/
theorem IsPosDefKernel.smul_nonneg {C : G → Matrix ι ι ℂ} (hC : IsPosDefKernel C)
    {r : ℝ} (hr : 0 ≤ r) :
    IsPosDefKernel (fun h ↦ r • C h) := by
  rw [isPosDefKernel_iff] at hC ⊢
  intro n a s
  have hsum :
      (∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) * (r • C (s k - s l)) i j) =
        (r : ℂ) * ∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) * C (s k - s l) i j := by
    simp_rw [Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]
  exact mul_nonneg (Complex.zero_le_real.mpr hr) (hC n a s)

/-- Congruence `h ↦ B * C h * Bᴴ` preserves matrix-valued positive definiteness. -/
theorem IsPosDefKernel.conjTranspose_mul_mul {κ : Type*} [Fintype κ]
    {C : G → Matrix ι ι ℂ} (hC : IsPosDefKernel C) (B : Matrix κ ι ℂ) :
    IsPosDefKernel (fun h ↦ B * C h * Bᴴ) := by
  rw [isPosDefKernel_iff] at hC ⊢
  intro n a s
  let b : ι → Fin n → ℂ := fun p k ↦ ∑ i, a i k * B i p
  have hsum :
      (∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) * (B * C (s k - s l) * Bᴴ) i j) =
        ∑ p, ∑ q, ∑ k, ∑ l, b p k * conj (b q l) * C (s k - s l) p q := by
    have hmul : ∀ (i j : κ) (h : G),
        (B * C h * Bᴴ) i j = ∑ p, ∑ q, B i p * C h p q * conj (B j q) := by
      intro i j h
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hrhs :
        (∑ p, ∑ q, ∑ k, ∑ l, b p k * conj (b q l) * C (s k - s l) p q) =
          ∑ p, ∑ q, ∑ k, ∑ l, ∑ i, ∑ j,
            a i k * conj (a j l) * (B i p * C (s k - s l) p q * conj (B j q)) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [b, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrhs]
    simp_rw [hmul, Finset.mul_sum]
    calc
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
          a i k * conj (a j l) * (B i p * C (s k - s l) p q * conj (B j q))
        = ∑ i, ∑ j, ∑ p, ∑ q, ∑ k, ∑ l,
            a i k * conj (a j l) * (B i p * C (s k - s l) p q * conj (B j q)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sum_comm_pair _
      _ = ∑ p, ∑ q, ∑ i, ∑ j, ∑ k, ∑ l,
            a i k * conj (a j l) * (B i p * C (s k - s l) p q * conj (B j q)) :=
          sum_comm_pair (fun i j p q ↦ ∑ k, ∑ l,
            a i k * conj (a j l) * (B i p * C (s k - s l) p q * conj (B j q)))
      _ = ∑ p, ∑ q, ∑ k, ∑ l, ∑ i, ∑ j,
            a i k * conj (a j l) * (B i p * C (s k - s l) p q * conj (B j q)) :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ sum_comm_pair _
  rw [hsum]
  exact hC n b s

/-- Quadratic projection: for any complex vector `u : ι → ℂ`, the scalar function
`h ↦ ∑ i, ∑ j, u i * conj (u j) * C h i j` is positive definite in the sense of
`TauCeti.IsPositiveDefiniteSub`. -/
theorem IsPosDefKernel.isPositiveDefiniteSub_quadratic {C : G → Matrix ι ι ℂ}
    (hC : IsPosDefKernel C) (u : ι → ℂ) :
    TauCeti.IsPositiveDefiniteSub (fun h ↦ ∑ i, ∑ j, u i * conj (u j) * C h i j) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  rw [isPosDefKernel_iff] at hC
  intro n c s
  have hsum :
      (∑ k, ∑ l, c k * conj (c l) * ∑ i, ∑ j, u i * conj (u j) * C (s k - s l) i j) =
        ∑ i, ∑ j, ∑ k, ∑ l, (u i * c k) * conj (u j * c l) * C (s k - s l) i j := by
    simp_rw [Finset.mul_sum, map_mul]
    rw [sum_comm_pair]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]
  exact hC n (fun i k ↦ u i * c k) s

/-- Every diagonal entry `h ↦ C h i i` of a matrix-valued positive-definite kernel is a scalar
positive-definite function. -/
theorem IsPosDefKernel.isPositiveDefiniteSub_diag {C : G → Matrix ι ι ℂ}
    (hC : IsPosDefKernel C) (i : ι) :
    TauCeti.IsPositiveDefiniteSub (fun h ↦ C h i i) := by
  classical
  have hq := hC.isPositiveDefiniteSub_quadratic (Pi.single i (1 : ℂ))
  have heq : (fun h ↦ ∑ p, ∑ q, (Pi.single i (1 : ℂ) : ι → ℂ) p *
      conj ((Pi.single i (1 : ℂ) : ι → ℂ) q) * C h p q) = fun h ↦ C h i i := by
    funext h
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro q _ hqi; simp [Pi.single_eq_of_ne hqi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro p _ hpi; simp [Pi.single_eq_of_ne hpi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rwa [heq] at hq

/-- Evaluating a matrix-valued positive-definite kernel at the origin yields a positive-semidefinite
matrix. -/
theorem IsPosDefKernel.posSemidef_zero {C : G → Matrix ι ι ℂ} (hC : IsPosDefKernel C) :
    (C 0).PosSemidef := by
  classical
  have hquad : ∀ u : ι → ℂ, 0 ≤ ∑ i, ∑ j, u i * conj (u j) * C 0 i j := fun u ↦
    (hC.isPositiveDefiniteSub_quadratic u).map_zero_nonneg
  have hdot : ∀ x : ι → ℂ, 0 ≤ star x ⬝ᵥ (C 0 *ᵥ x) := by
    intro x
    have hx := hquad (fun i ↦ conj (x i))
    have heq : (∑ i, ∑ j, conj (x i) * conj (conj (x j)) * C 0 i j) =
        star x ⬝ᵥ (C 0 *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [heq] at hx
  have hHerm : (C 0).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, RCLike.star_def]
    have him : ∀ u : ι → ℂ, (∑ p, ∑ q, u p * conj (u q) * C 0 p q).im = 0 := fun u ↦
      ((Complex.nonneg_iff.mp (hquad u)).2).symm
    have hi : (C 0 i i).im = 0 := (hC.isPositiveDefiniteSub_diag i).map_zero_im
    have hj : (C 0 j j).im = 0 := (hC.isPositiveDefiniteSub_diag j).map_zero_im
    have h1 := him (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ))
    have h2 := him (Pi.single i (1 : ℂ) + Pi.single j Complex.I)
    rw [sum_quad_single_add_single (C 0) i j 1] at h1
    rw [sum_quad_single_add_single (C 0) i j Complex.I] at h2
    have hI2 : Complex.I * conj Complex.I = 1 := by
      rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
    rw [hI2] at h2
    simp only [map_one, one_mul, mul_one, Complex.conj_I, neg_mul, Complex.add_im,
      Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add,
      add_zero, hi, hj] at h1 h2
    exact Complex.ext (by simp; linarith) (by simp; linarith)
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm hdot

/-- Entrywise Hermitian reflection symmetry of a matrix-valued positive-definite kernel:
`C h i j = conj (C (-h) j i)`. -/
theorem IsPosDefKernel.apply_eq_conj_neg_swap {C : G → Matrix ι ι ℂ}
    (hC : IsPosDefKernel C) (h : G) (i j : ι) :
    C h i j = conj (C (-h) j i) := by
  classical
  have hmap : ∀ u : ι → ℂ,
      (∑ p, ∑ q, u p * conj (u q) * C (-h) p q) =
        conj (∑ p, ∑ q, u p * conj (u q) * C h p q) := fun u ↦
    (hC.isPositiveDefiniteSub_quadratic u).map_neg h
  have hi : C (-h) i i = conj (C h i i) := (hC.isPositiveDefiniteSub_diag i).map_neg h
  have hj : C (-h) j j = conj (C h j j) := (hC.isPositiveDefiniteSub_diag j).map_neg h
  have h1 := hmap (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ))
  have h2 := hmap (Pi.single i (1 : ℂ) + Pi.single j Complex.I)
  rw [sum_quad_single_add_single (C (-h)) i j 1, sum_quad_single_add_single (C h) i j 1,
    hi, hj] at h1
  rw [sum_quad_single_add_single (C (-h)) i j Complex.I,
    sum_quad_single_add_single (C h) i j Complex.I, hi, hj] at h2
  have hI2 : Complex.I * conj Complex.I = 1 := by
    rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
  rw [hI2] at h2
  simp only [map_one, one_mul, mul_one, Complex.conj_I, neg_mul, map_add, map_neg, map_mul] at h1 h2
  have hsum : C (-h) i j + C (-h) j i = conj (C h i j) + conj (C h j i) := by
    linear_combination h1
  have hdiff : -Complex.I * C (-h) i j + Complex.I * C (-h) j i =
      Complex.I * conj (C h i j) - Complex.I * conj (C h j i) := by
    linear_combination h2
  have hdiff' : C (-h) j i - C (-h) i j = conj (C h i j) - conj (C h j i) := by
    have := congrArg (fun z : ℂ ↦ (-Complex.I) * z) hdiff
    simp only [mul_add, mul_sub, ← mul_assoc, neg_mul, mul_neg, neg_neg, Complex.I_mul_I,
      one_mul] at this
    linear_combination this
  have hji : C (-h) j i = conj (C h i j) := by
    have : (2 : ℂ) * C (-h) j i = 2 * conj (C h i j) := by
      linear_combination hsum + hdiff'
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) this
  simpa using (congrArg conj hji).symm

/-- Matrix-level Hermitian reflection symmetry of a matrix-valued positive-definite kernel:
`C (-h) = (C h)ᴴ`. -/
theorem IsPosDefKernel.apply_neg_eq_conjTranspose {C : G → Matrix ι ι ℂ}
    (hC : IsPosDefKernel C) (h : G) :
    C (-h) = (C h)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply, RCLike.star_def]
  have h1 := hC.apply_eq_conj_neg_swap (-h) i j
  simpa using h1

/-- For `1 × 1` matrices (`ι = Fin 1`), `Matrix.IsPosDefKernel` is equivalent to scalar
positive definiteness `TauCeti.IsPositiveDefiniteSub` of the sole entry. -/
theorem isPosDefKernel_iff_isPositiveDefiniteSub_finOne (C : G → Matrix (Fin 1) (Fin 1) ℂ) :
    IsPosDefKernel C ↔ TauCeti.IsPositiveDefiniteSub (fun h ↦ C h 0 0) := by
  constructor
  · intro hC
    exact hC.isPositiveDefiniteSub_diag 0
  · intro hC
    rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg] at hC
    rw [isPosDefKernel_iff]
    intro n a s
    simpa [Fin.sum_univ_one] using hC n (a 0) s

end PosDefKernel

end Matrix

/-! ### Part 2: Angular-frequency Euclidean Fourier transform and inversion -/

namespace MeasureTheory

section SpectralTransforms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Angular-frequency spectral density transform of `C : E → ℂ` on a finite-dimensional real inner
product space `E`:
`spectralDensityTransform C ω = (2π)^{-dim E} ∫_E exp (-i ⟪ω, h⟫) C(h) dh`. -/
noncomputable def spectralDensityTransform (C : E → ℂ) (ω : E) : ℂ :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) •
    ∫ h : E, Complex.exp (-(⟪ω, h⟫ : ℂ) * Complex.I) * C h

/-- Definitional unfolding of `MeasureTheory.spectralDensityTransform`. -/
theorem spectralDensityTransform_def (C : E → ℂ) :
    spectralDensityTransform C = fun ω ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) •
        ∫ h : E, Complex.exp (-(⟪ω, h⟫ : ℂ) * Complex.I) * C h := by
  rfl

/-- Evaluation formula for `MeasureTheory.spectralDensityTransform`. -/
@[simp, grind =]
theorem spectralDensityTransform_apply (C : E → ℂ) (ω : E) :
    spectralDensityTransform C ω =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) •
        ∫ h : E, Complex.exp (-(⟪ω, h⟫ : ℂ) * Complex.I) * C h := by
  rfl

/-- Angular-frequency spectral covariance transform of `f : E → ℂ` on a finite-dimensional real
inner product space `E`:
`spectralCovTransform f h = ∫_E exp (i ⟪ω, h⟫) f(ω) dω`. -/
noncomputable def spectralCovTransform (f : E → ℂ) (h : E) : ℂ :=
  ∫ ω : E, Complex.exp ((⟪ω, h⟫ : ℂ) * Complex.I) * f ω

/-- Definitional unfolding of `MeasureTheory.spectralCovTransform`. -/
theorem spectralCovTransform_def (f : E → ℂ) :
    spectralCovTransform f = fun h ↦
      ∫ ω : E, Complex.exp ((⟪ω, h⟫ : ℂ) * Complex.I) * f ω := by
  rfl

/-- Evaluation formula for `MeasureTheory.spectralCovTransform`. -/
@[simp, grind =]
theorem spectralCovTransform_apply (f : E → ℂ) (h : E) :
    spectralCovTransform f h = ∫ ω : E, Complex.exp ((⟪ω, h⟫ : ℂ) * Complex.I) * f ω := by
  rfl

/-- Bridge from `spectralDensityTransform` to Mathlib's `𝓕` via frequency scaling
`ω ↦ (2π)⁻¹ • ω`. -/
theorem spectralDensityTransform_eq_fourier (C : E → ℂ) (ω : E) :
    spectralDensityTransform C ω =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • 𝓕 C ((2 * Real.pi)⁻¹ • ω) := by
  rw [spectralDensityTransform_apply, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  rw [real_inner_smul_right, real_inner_comm ω h]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : (-2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪ω, h⟫) : ℝ) = -⟪ω, h⟫ := by
    field_simp [hpi]
  rw [h1, Complex.ofReal_neg]

/-- Bridge from `spectralCovTransform` to Mathlib's `𝓕⁻` via frequency scaling
`h ↦ (2π)⁻¹ • h`. -/
theorem spectralCovTransform_eq_fourierInv (f : E → ℂ) (h : E) :
    spectralCovTransform f h = 𝓕⁻ f ((2 * Real.pi)⁻¹ • h) := by
  rw [spectralCovTransform_apply, Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  rw [real_inner_smul_right]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : (2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪ω, h⟫) : ℝ) = ⟪ω, h⟫ := by
    field_simp [hpi]
  rw [h1]

/-- The spectral density transform of the zero function is zero. -/
theorem spectralDensityTransform_zero (ω : E) :
    spectralDensityTransform (0 : E → ℂ) ω = 0 := by
  simp [spectralDensityTransform_apply]

/-- The spectral density transform is homogeneous over `ℂ`. -/
theorem spectralDensityTransform_const_smul (c : ℂ) (C : E → ℂ) (ω : E) :
    spectralDensityTransform (fun h ↦ c * C h) ω = c * spectralDensityTransform C ω := by
  rw [spectralDensityTransform_eq_fourier, spectralDensityTransform_eq_fourier]
  have hfn : (fun h ↦ c * C h) = c • C := rfl
  rw [hfn, Real.fourier_const_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- The spectral density transform is additive on integrable functions. -/
theorem spectralDensityTransform_add {C₁ C₂ : E → ℂ}
    (h₁ : Integrable C₁) (h₂ : Integrable C₂) (ω : E) :
    spectralDensityTransform (fun h ↦ C₁ h + C₂ h) ω =
      spectralDensityTransform C₁ ω + spectralDensityTransform C₂ ω := by
  rw [spectralDensityTransform_eq_fourier, spectralDensityTransform_eq_fourier,
    spectralDensityTransform_eq_fourier, ← smul_add]
  congr 1
  exact congrFun (h₁.fourier_add h₂) ((2 * Real.pi)⁻¹ • ω)

/-- Finite linear combinations commute with `spectralDensityTransform` on integrable functions. -/
theorem spectralDensityTransform_sum {ι : Type*} (s : Finset ι) (F : ι → E → ℂ)
    (hF : ∀ i ∈ s, Integrable (F i)) (ω : E) :
    spectralDensityTransform (fun h ↦ ∑ i ∈ s, F i h) ω =
      ∑ i ∈ s, spectralDensityTransform (F i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [spectralDensityTransform_apply]
  | insert a s ha ih =>
    have ha_int : Integrable (F a) := hF a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun h ↦ ∑ i ∈ s, F i h) :=
      integrable_finsetSum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hstep : (fun h ↦ ∑ i ∈ insert a s, F i h) =
        fun h ↦ F a h + ∑ i ∈ s, F i h := by
      funext h
      exact Finset.sum_insert ha
    rw [hstep, spectralDensityTransform_add ha_int hs_int, Finset.sum_insert ha,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Conjugating a function reflects its spectral density transform:
`conj (spectralDensityTransform C ω) = spectralDensityTransform (fun h ↦ conj (C (-h))) ω`. -/
theorem conj_spectralDensityTransform (C : E → ℂ) (ω : E) :
    conj (spectralDensityTransform C ω) =
      spectralDensityTransform (fun h ↦ conj (C (-h))) ω := by
  rw [spectralDensityTransform_apply, spectralDensityTransform_apply,
    Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  have hpt : ∀ h : E, conj (Complex.exp (-(⟪ω, h⟫ : ℂ) * Complex.I) * C h) =
      Complex.exp (-(⟪ω, -h⟫ : ℂ) * Complex.I) * conj (C (-(-h))) := by
    intro h
    rw [map_mul, ← Complex.exp_conj, neg_neg, inner_neg_right, Complex.ofReal_neg, neg_neg,
      map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, neg_neg]
  simp_rw [hpt]
  exact integral_neg_eq_self (fun h ↦ Complex.exp (-(⟪ω, h⟫ : ℂ) * Complex.I) * conj (C (-h)))
    volume

/-- The spectral density transform of an integrable function is continuous. -/
theorem continuous_spectralDensityTransform {C : E → ℂ} (hC : Integrable C) :
    Continuous (spectralDensityTransform C) := by
  have heq : spectralDensityTransform C =
      fun ω ↦ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) •
        𝓕 C ((2 * Real.pi)⁻¹ • ω) := funext (spectralDensityTransform_eq_fourier C)
  rw [heq]
  exact (hC.continuous_fourier.comp (continuous_const_smul (2 * Real.pi)⁻¹)).const_smul
    ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ)

/-- The spectral covariance transform of an integrable function is continuous. -/
theorem continuous_spectralCovTransform {f : E → ℂ} (hf : Integrable f) :
    Continuous (spectralCovTransform f) := by
  have heq : spectralCovTransform f = fun h ↦ 𝓕⁻ f ((2 * Real.pi)⁻¹ • h) :=
    funext (spectralCovTransform_eq_fourierInv f)
  rw [heq]
  exact hf.continuous_fourierInv.comp (continuous_const_smul (2 * Real.pi)⁻¹)

/-- The spectral covariance transform of the zero function is zero. -/
theorem spectralCovTransform_zero (h : E) :
    spectralCovTransform (0 : E → ℂ) h = 0 := by
  simp [spectralCovTransform_apply]

/-- The spectral covariance transform is additive on integrable functions. -/
theorem spectralCovTransform_add {f₁ f₂ : E → ℂ}
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h : E) :
    spectralCovTransform (fun ω ↦ f₁ ω + f₂ ω) h =
      spectralCovTransform f₁ h + spectralCovTransform f₂ h := by
  rw [spectralCovTransform_eq_fourierInv, spectralCovTransform_eq_fourierInv,
    spectralCovTransform_eq_fourierInv, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
  exact congrFun (h₁.fourier_add h₂) (-((2 * Real.pi)⁻¹ • h))

/-- The spectral covariance transform is subtractive on integrable functions. -/
theorem spectralCovTransform_sub {f₁ f₂ : E → ℂ}
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h : E) :
    spectralCovTransform (fun ω ↦ f₁ ω - f₂ ω) h =
      spectralCovTransform f₁ h - spectralCovTransform f₂ h := by
  rw [spectralCovTransform_eq_fourierInv, spectralCovTransform_eq_fourierInv,
    spectralCovTransform_eq_fourierInv, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
  exact congrFun (h₁.fourier_sub h₂) (-((2 * Real.pi)⁻¹ • h))

/-- Scaling relation between integrability of `spectralDensityTransform C` and integrability of
Mathlib's `𝓕 C`. -/
private theorem integrable_fourier_iff_integrable_spectralDensityTransform (C : E → ℂ) :
    Integrable (𝓕 C) ↔ Integrable (spectralDensityTransform C) := by
  have hc_pos : 0 < (2 * Real.pi : ℝ) := by positivity
  have hpow_ne : ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hc_pos _).ne'
  have hcomp : Integrable (𝓕 C) ↔ Integrable (fun ω : E ↦ 𝓕 C ((2 * Real.pi)⁻¹ • ω)) :=
    (integrable_comp_smul_iff (volume : Measure E) (𝓕 C) (inv_ne_zero hc_pos.ne')).symm
  rw [hcomp]
  have heq : spectralDensityTransform C =
      fun ω ↦ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) •
        𝓕 C ((2 * Real.pi)⁻¹ • ω) := funext (spectralDensityTransform_eq_fourier C)
  rw [heq]
  exact (integrable_smul_iff hpow_ne _).symm

/-- **Angular-frequency Fourier inversion (covariance recovery)**:
if `C : E → ℂ` is continuous and integrable, and its spectral density transform
`spectralDensityTransform C` is integrable, then
`spectralCovTransform (spectralDensityTransform C) h = C h`. -/
theorem spectralCovTransform_spectralDensityTransform {C : E → ℂ}
    (hC_int : Integrable C) (hC_cont : Continuous C)
    (hf_int : Integrable (spectralDensityTransform C)) (h : E) :
    spectralCovTransform (spectralDensityTransform C) h = C h := by
  have hFT_int : Integrable (𝓕 C) :=
    (integrable_fourier_iff_integrable_spectralDensityTransform C).mpr hf_int
  have hpi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
  have hcov : spectralCovTransform (spectralDensityTransform C) h = 𝓕⁻ (𝓕 C) h := by
    rw [spectralCovTransform_apply, Real.fourierInv_eq']
    have hrpow : ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) =
        ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ := by
      rw [Real.rpow_neg hpi_pos.le, Real.rpow_natCast]
    have hrew : (fun ω : E ↦ Complex.exp ((⟪ω, h⟫ : ℂ) * Complex.I) *
        spectralDensityTransform C ω) =
        fun ω : E ↦ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ •
          (Complex.exp ((↑(2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • ω, h⟫) * Complex.I)) •
            𝓕 C ((2 * Real.pi)⁻¹ • ω)) := by
      funext ω
      rw [spectralDensityTransform_eq_fourier, hrpow, real_inner_smul_left]
      have hmul : (2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪ω, h⟫) : ℝ) = ⟪ω, h⟫ := by
        field_simp [hpi_pos.ne']
      rw [hmul, smul_eq_mul, Complex.real_smul, Complex.real_smul]
      ring
    rw [hrew, integral_smul]
    have hch := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
      (fun ξ : E ↦ Complex.exp ((↑(2 * Real.pi * ⟪ξ, h⟫) * Complex.I)) • 𝓕 C ξ)
      (hR := hpi_pos.le)
    rw [hch, ← mul_smul, inv_mul_cancel₀ (pow_ne_zero _ hpi_pos.ne'), one_smul]
  rw [hcov]
  exact congrFun (hC_cont.fourierInv_fourier_eq hC_int hFT_int) h

/-- **Angular-frequency Fourier inversion (spectral density recovery)**:
if `f : E → ℂ` is continuous and integrable, and `spectralCovTransform f` is integrable, then
`spectralDensityTransform (spectralCovTransform f) ω = f ω`. -/
theorem spectralDensityTransform_spectralCovTransform {f : E → ℂ}
    (hf_int : Integrable f) (hf_cont : Continuous f)
    (hC_int : Integrable (spectralCovTransform f)) (ω : E) :
    spectralDensityTransform (spectralCovTransform f) ω = f ω := by
  have hpi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
  have hF_inv_int : Integrable (𝓕⁻ f) := by
    have heq : spectralCovTransform f = fun h ↦ 𝓕⁻ f ((2 * Real.pi)⁻¹ • h) :=
      funext (spectralCovTransform_eq_fourierInv f)
    rw [heq] at hC_int
    exact (integrable_comp_smul_iff (volume : Measure E) (𝓕⁻ f) (inv_ne_zero hpi_pos.ne')).mp hC_int
  have hF_int : Integrable (𝓕 f) := by
    have heq : 𝓕 f = fun x ↦ 𝓕⁻ f (-x) := by
      ext x
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [heq]
    exact hF_inv_int.comp_neg
  have hcov : spectralDensityTransform (spectralCovTransform f) ω = 𝓕 (𝓕⁻ f) ω := by
    rw [spectralDensityTransform_apply, Real.fourier_eq']
    have hrpow : ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) =
        ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ := by
      rw [Real.rpow_neg hpi_pos.le, Real.rpow_natCast]
    rw [hrpow]
    have hrew : (fun h : E ↦ Complex.exp (-(⟪ω, h⟫ : ℂ) * Complex.I) *
        spectralCovTransform f h) =
        fun h : E ↦ Complex.exp ((↑(-2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • h, ω⟫) * Complex.I)) •
          𝓕⁻ f ((2 * Real.pi)⁻¹ • h) := by
      funext h
      rw [spectralCovTransform_eq_fourierInv, real_inner_smul_left, real_inner_comm ω h]
      have hmul : (-2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪ω, h⟫) : ℝ) = -⟪ω, h⟫ := by
        field_simp [hpi_pos.ne']
      rw [hmul, Complex.ofReal_neg, smul_eq_mul]
    rw [hrew]
    have hch := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
      (fun ξ : E ↦ Complex.exp ((↑(-2 * Real.pi * ⟪ξ, ω⟫) * Complex.I)) • 𝓕⁻ f ξ)
      (hR := hpi_pos.le)
    rw [hch, ← mul_smul, inv_mul_cancel₀ (pow_ne_zero _ hpi_pos.ne'), one_smul]
  rw [hcov]
  exact congrFun (hf_cont.fourier_fourierInv_eq hf_int hF_int) ω

/-- **Uniqueness of `L¹` spectral densities**: if two integrable functions have the same angular-
frequency spectral covariance transform everywhere, they agree almost everywhere. -/
theorem ae_eq_of_spectralCovTransform_eq {f₁ f₂ : E → ℂ}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (heq : ∀ h : E, spectralCovTransform f₁ h = spectralCovTransform f₂ h) :
    f₁ =ᵐ[volume] f₂ := by
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set g : E → ℂ := fun ω ↦ f₁ ω - f₂ ω
  have hg_int : Integrable g := hf₁.sub hf₂
  have hg_fourier : ∀ ξ : E, 𝓕 g ξ = 0 := by
    intro ξ
    have h0 := heq (-(2 * Real.pi) • ξ)
    have hsub : spectralCovTransform g (-(2 * Real.pi) • ξ) = 0 := by
      rw [spectralCovTransform_sub hf₁ hf₂, h0, sub_self]
    rw [spectralCovTransform_eq_fourierInv, Real.fourierInv_eq_fourier_neg] at hsub
    have harg : -((2 * Real.pi)⁻¹ • (-(2 * Real.pi) • ξ)) = ξ := by
      rw [smul_smul, mul_neg, inv_mul_cancel₀ hpi_ne, neg_smul, neg_neg, one_smul]
    simpa only [harg] using hsub
  have hg_mem : MemLp g 1 volume := memLp_one_iff_integrable.mpr hg_int
  let u : Lp ℂ 1 (volume : Measure E) := hg_mem.toLp g
  have hu_fourier : 𝓕 (u : TemperedDistribution E ℂ) =
      ((0 : Lp ℂ 1 (volume : Measure E)) : TemperedDistribution E ℂ) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hg_int hg_mem.coeFn_toLp φ]
    simp [hg_fourier]
  have hae_u : u =ᵐ[volume] 𝓕⁻ ((0 : Lp ℂ 1 (volume : Measure E)) : E → ℂ) :=
    Lp.ae_eq_fourierInv_of_fourier_eq hu_fourier
  have hae_zero : g =ᵐ[volume] (0 : E → ℂ) := by
    have hzero_inv : 𝓕⁻ ((0 : Lp ℂ 1 (volume : Measure E)) : E → ℂ) = 0 := by
      ext ω
      rw [Real.fourierInv_eq]
      exact integral_eq_zero_of_ae ((Lp.coeFn_zero ℂ 1 (volume : Measure E)).mono fun x hx ↦ by
        dsimp only; rw [hx]; simp)
    filter_upwards [hg_mem.coeFn_toLp, hae_u] with ω hω1 hω2
    rw [← hω1, hω2, hzero_inv]
  filter_upwards [hae_zero] with ω hω
  exact sub_eq_zero.mp hω

/-- **Pointwise uniqueness of continuous `L¹` spectral densities**: if two continuous integrable
functions have the same angular-frequency spectral covariance transform everywhere, they are equal
everywhere. -/
theorem eq_of_spectralCovTransform_eq {f₁ f₂ : E → ℂ}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hc₁ : Continuous f₁) (hc₂ : Continuous f₂)
    (heq : ∀ h : E, spectralCovTransform f₁ h = spectralCovTransform f₂ h) :
    f₁ = f₂ :=
  (hc₁.ae_eq_iff_eq volume hc₂).mp (ae_eq_of_spectralCovTransform_eq hf₁ hf₂ heq)

end SpectralTransforms

end MeasureTheory

/-! ### Part 3: Entrywise matrix spectral transforms and Cramér's Spectral Density Theorem -/

namespace Matrix

section MatrixSpectralTransforms

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Entrywise angular-frequency spectral density transform of a matrix-valued function
`C : E → Matrix ι ι ℂ`. -/
noncomputable def spectralDensityTransform (C : E → Matrix ι ι ℂ) (ω : E) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ MeasureTheory.spectralDensityTransform (fun h ↦ C h i j) ω

/-- Definitional unfolding of `Matrix.spectralDensityTransform`. -/
theorem spectralDensityTransform_def (C : E → Matrix ι ι ℂ) :
    Matrix.spectralDensityTransform C =
      fun ω ↦ Matrix.of fun i j ↦ MeasureTheory.spectralDensityTransform (fun h ↦ C h i j) ω := by
  rfl

/-- Entrywise evaluation of `Matrix.spectralDensityTransform`. -/
@[simp, grind =]
theorem spectralDensityTransform_apply (C : E → Matrix ι ι ℂ) (ω : E) (i j : ι) :
    Matrix.spectralDensityTransform C ω i j =
      MeasureTheory.spectralDensityTransform (fun h ↦ C h i j) ω := by
  rfl

/-- Entrywise angular-frequency spectral covariance transform of a matrix-valued spectral density
`f : E → Matrix ι ι ℂ`. -/
noncomputable def spectralCovTransform (f : E → Matrix ι ι ℂ) (h : E) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ MeasureTheory.spectralCovTransform (fun ω ↦ f ω i j) h

/-- Definitional unfolding of `Matrix.spectralCovTransform`. -/
theorem spectralCovTransform_def (f : E → Matrix ι ι ℂ) :
    Matrix.spectralCovTransform f =
      fun h ↦ Matrix.of fun i j ↦ MeasureTheory.spectralCovTransform (fun ω ↦ f ω i j) h := by
  rfl

/-- Entrywise evaluation of `Matrix.spectralCovTransform`. -/
@[simp, grind =]
theorem spectralCovTransform_apply (f : E → Matrix ι ι ℂ) (h : E) (i j : ι) :
    Matrix.spectralCovTransform f h i j =
      MeasureTheory.spectralCovTransform (fun ω ↦ f ω i j) h := by
  rfl

end MatrixSpectralTransforms

section CramerTheorem

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι]

/-- **Cramér's Spectral Density Theorem (sufficiency)**: if `f : E → Matrix ι ι ℂ` is entrywise
integrable and almost everywhere positive semidefinite, then its angular-frequency spectral
covariance transform `C = Matrix.spectralCovTransform f` is entrywise continuous and satisfies
`Matrix.IsPosDefKernel C`. -/
theorem continuous_and_isPosDefKernel_spectralCovTransform {f : E → Matrix ι ι ℂ}
    (hf_int : ∀ i j, Integrable (fun ω ↦ f ω i j))
    (hf_psd : ∀ᵐ ω, (f ω).PosSemidef) :
    (∀ i j, Continuous (fun h ↦ Matrix.spectralCovTransform f h i j)) ∧
      IsPosDefKernel (Matrix.spectralCovTransform f) := by
  refine ⟨fun i j ↦ MeasureTheory.continuous_spectralCovTransform (hf_int i j), ?_⟩
  rw [isPosDefKernel_iff]
  intro n a s
  let v : E → ι → ℂ := fun ω i ↦
    ∑ k : Fin n, conj (a i k) * Complex.exp (-(⟪ω, s k⟫ : ℂ) * Complex.I)
  have hterm_int : ∀ (i j : ι) (k l : Fin n),
      Integrable (fun ω : E ↦ a i k * conj (a j l) *
        (Complex.exp ((⟪ω, s k - s l⟫ : ℂ) * Complex.I) * f ω i j)) := by
    intro i j k l
    refine Integrable.const_mul ?_ _
    refine (hf_int i j).bdd_mul (c := 1) ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
  have hpt : ∀ ω : E,
      (∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) *
          (Complex.exp ((⟪ω, s k - s l⟫ : ℂ) * Complex.I) * f ω i j)) =
        star (v ω) ⬝ᵥ (f ω *ᵥ v ω) := by
    intro ω
    symm
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, v, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hexp : Complex.exp ((⟪ω, s k - s l⟫ : ℂ) * Complex.I) =
        conj (Complex.exp (-(⟪ω, s k⟫ : ℂ) * Complex.I)) *
          Complex.exp (-(⟪ω, s l⟫ : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, neg_mul, neg_neg, ← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
      congr 1
      ring
    rw [hexp]
    ring
  have hint_quad : Integrable (fun ω : E ↦ star (v ω) ⬝ᵥ (f ω *ᵥ v ω)) := by
    have heq : (fun ω : E ↦ star (v ω) ⬝ᵥ (f ω *ᵥ v ω)) =
        fun ω ↦ ∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) *
          (Complex.exp ((⟪ω, s k - s l⟫ : ℂ) * Complex.I) * f ω i j) :=
      funext fun ω ↦ (hpt ω).symm
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm_int i j k l
  have hsum_eq :
      (∑ i, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) *
          Matrix.spectralCovTransform f (s k - s l) i j) =
        ∫ ω : E, star (v ω) ⬝ᵥ (f ω *ᵥ v ω) := by
    have hinner : ∀ (i j : ι) (k l : Fin n),
        a i k * conj (a j l) * Matrix.spectralCovTransform f (s k - s l) i j =
          ∫ ω : E, a i k * conj (a j l) *
            (Complex.exp ((⟪ω, s k - s l⟫ : ℂ) * Complex.I) * f ω i j) := by
      intro i j k l
      rw [Matrix.spectralCovTransform_apply, MeasureTheory.spectralCovTransform_apply,
        ← integral_const_mul]
    simp_rw [hinner]
    have h4 : ∀ (i j : ι) (k : Fin n),
        (∑ l, ∫ ω : E, a i k * conj (a j l) *
            (Complex.exp ((⟪ω, s k - s l⟫ : ℂ) * Complex.I) * f ω i j)) =
          ∫ ω : E, ∑ l, a i k * conj (a j l) *
            (Complex.exp ((⟪ω, s k - s l⟫ : ℂ) * Complex.I) * f ω i j) := fun i j k ↦
      (integral_finsetSum _ fun l _ ↦ hterm_int i j k l).symm
    have h3 : ∀ (i j : ι),
        (∑ k, ∫ ω : E, ∑ l, a i k * conj (a j l) *
            (Complex.exp ((⟪ω, s k - s l⟫ : ℂ) * Complex.I) * f ω i j)) =
          ∫ ω : E, ∑ k, ∑ l, a i k * conj (a j l) *
            (Complex.exp ((⟪ω, s k - s l⟫ : ℂ) * Complex.I) * f ω i j) := fun i j ↦
      (integral_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦ hterm_int i j k l).symm
    have h2 : ∀ (i : ι),
        (∑ j, ∫ ω : E, ∑ k, ∑ l, a i k * conj (a j l) *
            (Complex.exp ((⟪ω, s k - s l⟫ : ℂ) * Complex.I) * f ω i j)) =
          ∫ ω : E, ∑ j, ∑ k, ∑ l, a i k * conj (a j l) *
            (Complex.exp ((⟪ω, s k - s l⟫ : ℂ) * Complex.I) * f ω i j) := fun i ↦
      (integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦ hterm_int i j k l).symm
    simp_rw [h4, h3, h2]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm_int i j k l]
    exact integral_congr_ae (ae_of_all _ hpt)
  rw [hsum_eq]
  have hnonneg_ae : ∀ᵐ ω : E, 0 ≤ star (v ω) ⬝ᵥ (f ω *ᵥ v ω) :=
    hf_psd.mono fun ω hω ↦ hω.dotProduct_mulVec_nonneg (v ω)
  have hre_nonneg : 0 ≤ (∫ ω : E, star (v ω) ⬝ᵥ (f ω *ᵥ v ω)).re := by
    rw [show (∫ ω : E, star (v ω) ⬝ᵥ (f ω *ᵥ v ω)).re =
        ∫ ω : E, (star (v ω) ⬝ᵥ (f ω *ᵥ v ω)).re from
      (integral_re hint_quad).symm]
    exact integral_nonneg_of_ae (hnonneg_ae.mono fun ω hω ↦ (Complex.nonneg_iff.mp hω).1)
  have him_zero : (∫ ω : E, star (v ω) ⬝ᵥ (f ω *ᵥ v ω)).im = 0 := by
    rw [show (∫ ω : E, star (v ω) ⬝ᵥ (f ω *ᵥ v ω)).im =
        ∫ ω : E, (star (v ω) ⬝ᵥ (f ω *ᵥ v ω)).im from
      (integral_im hint_quad).symm]
    exact integral_eq_zero_of_ae (hnonneg_ae.mono fun ω hω ↦ ((Complex.nonneg_iff.mp hω).2).symm)
  exact Complex.nonneg_iff.mpr ⟨hre_nonneg, him_zero.symm⟩

/-- **Cramér's Spectral Density Theorem (necessity and inversion)**:
if `C : E → Matrix ι ι ℂ` is entrywise continuous, entrywise integrable, and satisfies
`Matrix.IsPosDefKernel C`, then `f = Matrix.spectralDensityTransform C` is entrywise continuous,
entrywise integrable, positive semidefinite at every frequency `ω`, and recovers `C` via
`Matrix.spectralCovTransform f h = C h`. -/
theorem spectralDensityTransform_posSemidef_and_inversion {C : E → Matrix ι ι ℂ}
    (hC_cont : ∀ i j, Continuous (fun h ↦ C h i j))
    (hC_int : ∀ i j, Integrable (fun h ↦ C h i j))
    (hC_pd : IsPosDefKernel C) :
    (∀ i j, Continuous (fun ω ↦ Matrix.spectralDensityTransform C ω i j)) ∧
      (∀ i j, Integrable (fun ω ↦ Matrix.spectralDensityTransform C ω i j)) ∧
      (∀ ω, (Matrix.spectralDensityTransform C ω).PosSemidef) ∧
      (∀ h, Matrix.spectralCovTransform (Matrix.spectralDensityTransform C) h = C h) := by
  classical
  let f : E → Matrix ι ι ℂ := Matrix.spectralDensityTransform C
  -- (a) Entrywise continuity of `f`.
  have hf_cont : ∀ i j, Continuous (fun ω ↦ f ω i j) := fun i j ↦
    MeasureTheory.continuous_spectralDensityTransform (hC_int i j)
  -- Helper: quadratic form `q u h = ∑ i, ∑ j, u i * conj (u j) * C h i j`.
  let q : (ι → ℂ) → E → ℂ := fun u h ↦ ∑ i, ∑ j, u i * conj (u j) * C h i j
  have hq_cont : ∀ u, Continuous (q u) := fun u ↦
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (hC_cont i j)
  have hq_int : ∀ u, Integrable (q u) := fun u ↦
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hC_int i j).const_mul _
  have hq_pd : ∀ u, TauCeti.IsPositiveDefiniteSub (q u) := fun u ↦
    hC_pd.isPositiveDefiniteSub_quadratic u
  -- Linearity of `spectralDensityTransform` relates `q u` to `f`.
  have hq_transform : ∀ (u : ι → ℂ) (ω : E),
      MeasureTheory.spectralDensityTransform (q u) ω =
        ∑ i, ∑ j, u i * conj (u j) * f ω i j := by
    intro u ω
    have h1 : MeasureTheory.spectralDensityTransform (q u) ω =
        ∑ i, MeasureTheory.spectralDensityTransform
          (fun h ↦ ∑ j, u i * conj (u j) * C h i j) ω :=
      MeasureTheory.spectralDensityTransform_sum Finset.univ _
        (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hC_int i j).const_mul _) ω
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.spectralDensityTransform_sum Finset.univ _
      (fun j _ ↦ (hC_int i j).const_mul _) ω]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact MeasureTheory.spectralDensityTransform_const_smul (u i * conj (u j))
      (fun h ↦ C h i j) ω
  -- For every `u`, `spectralDensityTransform (q u)` is real, nonnegative, and integrable.
  have hq_nonneg : ∀ (u : ι → ℂ) (ω : E),
      0 ≤ MeasureTheory.spectralDensityTransform (q u) ω := by
    intro u ω
    rw [MeasureTheory.spectralDensityTransform_eq_fourier]
    have hpsd := (hq_pd u).posSemidef
    have hre := TauCeti.fourier_re_nonneg_of_posSemidef (q u) hpsd (hq_cont u)
      ((2 * Real.pi)⁻¹ • ω)
    have him := TauCeti.fourier_im_eq_zero_of_posSemidef (q u) hpsd ((2 * Real.pi)⁻¹ • ω)
    have hft_nn : (0 : ℂ) ≤ 𝓕 (q u) ((2 * Real.pi)⁻¹ • ω) :=
      Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
    rw [Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr (Real.rpow_nonneg (by positivity) _)) hft_nn
  have hq_ft_int : ∀ u : ι → ℂ, Integrable (MeasureTheory.spectralDensityTransform (q u)) := by
    intro u
    exact (MeasureTheory.integrable_fourier_iff_integrable_spectralDensityTransform (q u)).mp
      (TauCeti.integrable_fourier_of_posSemidef (q u) (hq_pd u).posSemidef (hq_int u) (hq_cont u))
  -- (c) Pointwise positive semidefiniteness of `f ω`.
  have hf_Herm : ∀ ω, (f ω).IsHermitian := by
    intro ω
    ext i j
    rw [Matrix.conjTranspose_apply, RCLike.star_def]
    simp only [f, Matrix.spectralDensityTransform_apply]
    rw [MeasureTheory.conj_spectralDensityTransform]
    have heq : (fun h ↦ conj (C (-h) j i)) = fun h ↦ C h i j :=
      funext fun h ↦ (hC_pd.apply_eq_conj_neg_swap h i j).symm
    rw [heq]
  have hf_psd : ∀ ω, (f ω).PosSemidef := by
    intro ω
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hf_Herm ω) fun x ↦ ?_
    have hnn := hq_nonneg (fun i ↦ conj (x i)) ω
    rw [hq_transform] at hnn
    have heq : (∑ i, ∑ j, conj (x i) * conj (conj (x j)) * f ω i j) =
        star x ⬝ᵥ (f ω *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [heq] at hnn
  -- (b) Entrywise integrability of `f` via polarization.
  have hf_int : ∀ i j, Integrable (fun ω ↦ f ω i j) := by
    intro i j
    have hdiag : ∀ k : ι, Integrable (fun ω ↦ f ω k k) := by
      intro k
      have hk := hq_ft_int (Pi.single k (1 : ℂ))
      have heq : MeasureTheory.spectralDensityTransform (q (Pi.single k (1 : ℂ))) =
          fun ω ↦ f ω k k := by
        funext ω
        rw [hq_transform, Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single k]
          · simp
          · intro q _ hqk; simp [Pi.single_eq_of_ne hqk]
          · intro hk'; exact absurd (Finset.mem_univ k) hk'
        · intro p _ hpk; simp [Pi.single_eq_of_ne hpk]
        · intro hk'; exact absurd (Finset.mem_univ k) hk'
      rwa [heq] at hk
    have h1 := hq_ft_int (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ))
    have h2 := hq_ft_int (Pi.single i (1 : ℂ) + Pi.single j Complex.I)
    have hI2 : Complex.I * conj Complex.I = 1 := by
      rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
    have heval1 : MeasureTheory.spectralDensityTransform
        (q (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ))) =
        fun ω ↦ f ω i i + f ω i j + f ω j i + f ω j j := by
      funext ω
      rw [hq_transform, sum_quad_single_add_single (f ω) i j 1]
      simp
    have heval2 : MeasureTheory.spectralDensityTransform
        (q (Pi.single i (1 : ℂ) + Pi.single j Complex.I)) =
        fun ω ↦ f ω i i - Complex.I * f ω i j + Complex.I * f ω j i + f ω j j := by
      funext ω
      rw [hq_transform, sum_quad_single_add_single (f ω) i j Complex.I, hI2]
      rw [Complex.conj_I]
      ring
    rw [heval1] at h1
    rw [heval2] at h2
    have hsum_ij : Integrable (fun ω ↦ f ω i j + f ω j i) := by
      have : (fun ω ↦ f ω i j + f ω j i) =
          fun ω ↦ (f ω i i + f ω i j + f ω j i + f ω j j) - f ω i i - f ω j j := by
        funext ω; ring
      rw [this]
      exact (h1.sub (hdiag i)).sub (hdiag j)
    have hdiff_ij : Integrable (fun ω ↦ f ω i j - f ω j i) := by
      have : (fun ω ↦ f ω i j - f ω j i) =
          fun ω ↦ Complex.I * ((f ω i i - Complex.I * f ω i j + Complex.I * f ω j i +
            f ω j j) - f ω i i - f ω j j) := by
        funext ω
        linear_combination (f ω i j - f ω j i) * Complex.I_mul_I
      rw [this]
      exact ((h2.sub (hdiag i)).sub (hdiag j)).const_mul Complex.I
    have hcomb : (fun ω ↦ f ω i j) =
        fun ω ↦ (2 : ℂ)⁻¹ * ((f ω i j + f ω j i) + (f ω i j - f ω j i)) := by
      funext ω; ring
    rw [hcomb]
    exact (hsum_ij.add hdiff_ij).const_mul (2 : ℂ)⁻¹
  -- (d) Fourier inversion entrywise.
  have hinv : ∀ h, Matrix.spectralCovTransform f h = C h := by
    intro h
    ext i j
    exact MeasureTheory.spectralCovTransform_spectralDensityTransform
      (hC_int i j) (hC_cont i j) (hf_int i j) h
  exact ⟨hf_cont, hf_int, hf_psd, hinv⟩

/-- **Cramér's Spectral Density Theorem (equivalence)**: for an entrywise continuous and entrywise
integrable matrix-valued function `C : E → Matrix ι ι ℂ`, `C` is a positive-definite kernel if and
only if it is the angular-frequency spectral covariance transform of an entrywise integrable,
almost everywhere positive-semidefinite spectral density `f : E → Matrix ι ι ℂ`. -/
theorem isPosDefKernel_iff_exists_posSemidef_spectralDensity {C : E → Matrix ι ι ℂ}
    (hC_cont : ∀ i j, Continuous (fun h ↦ C h i j))
    (hC_int : ∀ i j, Integrable (fun h ↦ C h i j)) :
    IsPosDefKernel C ↔
      ∃ f : E → Matrix ι ι ℂ,
        (∀ i j, Integrable (fun ω ↦ f ω i j)) ∧
        (∀ᵐ ω, (f ω).PosSemidef) ∧
        (∀ h, Matrix.spectralCovTransform f h = C h) := by
  constructor
  · intro hC_pd
    obtain ⟨_, hf_int, hf_psd, hinv⟩ :=
      spectralDensityTransform_posSemidef_and_inversion hC_cont hC_int hC_pd
    exact ⟨Matrix.spectralDensityTransform C, hf_int, ae_of_all _ hf_psd, hinv⟩
  · rintro ⟨f, hf_int, hf_psd, hrep⟩
    have hpd := (continuous_and_isPosDefKernel_spectralCovTransform hf_int hf_psd).2
    have heq : Matrix.spectralCovTransform f = C := funext hrep
    rwa [heq] at hpd

end CramerTheorem

/-! ### Part 4: Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Positive witness: the Gaussian identity matrix kernel `h ↦ exp (-‖h‖²) • 1` on `ℝ` with
`ι = Fin 2` is positive definite. -/
theorem isPosDefKernel_gaussianIdentity :
    IsPosDefKernel (fun h : ℝ ↦ Complex.exp (-(‖h‖ ^ 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hgauss : TauCeti.IsPositiveDefiniteSub (fun h : ℝ ↦ Complex.exp (-(‖h‖ ^ 2 : ℝ))) :=
    TauCeti.isPositiveDefiniteSub_iff_posSemidef.mpr TauCeti.posSemidef_cexp_neg_sq_norm
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg] at hgauss
  rw [isPosDefKernel_iff]
  intro n a s
  have hsum :
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k, ∑ l,
          a i k * conj (a j l) *
            (Complex.exp (-(‖s k - s l‖ ^ 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j) =
        ∑ i : Fin 2, ∑ k, ∑ l,
          a i k * conj (a i l) * Complex.exp (-(‖s k - s l‖ ^ 2 : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  exact Finset.sum_nonneg fun i _ ↦ hgauss n (a i) s

/-- Negative witness: the constant matrix `-1` on `ℝ` with `ι = Fin 2` fails
`Matrix.IsPosDefKernel`. -/
theorem not_isPosDefKernel_neg_one :
    ¬ IsPosDefKernel (fun _ : ℝ ↦ -(1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro hpd
  have h0 := (hpd.posSemidef_zero).diag_re_nonneg (0 : Fin 2)
  norm_num at h0

/-- Non-vacuity and non-tautology witness on the nontrivial carrier `(ℝ, Fin 2)`. -/
theorem exists_isPosDefKernel_and_not :
    (∃ C : ℝ → Matrix (Fin 2) (Fin 2) ℂ, IsPosDefKernel C) ∧
      (∃ C : ℝ → Matrix (Fin 2) (Fin 2) ℂ, ¬ IsPosDefKernel C) :=
  ⟨⟨_, isPosDefKernel_gaussianIdentity⟩, ⟨_, not_isPosDefKernel_neg_one⟩⟩

/-- Constant `1` matrix on `ℝ` (`ι = Fin 1`) is continuous and a positive-definite kernel. -/
theorem isPosDefKernel_const_one :
    IsPosDefKernel (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  rw [isPosDefKernel_iff_isPositiveDefiniteSub_finOne]
  simpa using (TauCeti.isPositiveDefiniteSub_const (G := ℝ) (k := (1 : ℂ)) zero_le_one)

/-- **Sharpness of the `L¹` hypothesis in Cramér's Spectral Density Theorem**: the constant `1`
matrix on `ℝ` (`ι = Fin 1`) is continuous and satisfies `Matrix.IsPosDefKernel`, yet admits no
entrywise integrable spectral density (since `spectralCovTransform f h → 0` as `|h| → ∞` by the
Riemann–Lebesgue lemma). -/
theorem not_exists_integrable_spectralCovTransform_const_one :
    ¬ ∃ f : ℝ → Matrix (Fin 1) (Fin 1) ℂ,
        (∀ i j, Integrable (fun ω ↦ f ω i j)) ∧
        (∀ h, Matrix.spectralCovTransform f h = (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  rintro ⟨f, _, hrep⟩
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hscale : Tendsto (fun h : ℝ ↦ -((2 * Real.pi)⁻¹ * h)) atTop (cocompact ℝ) := by
    have hneg : Tendsto (fun h : ℝ ↦ -((2 * Real.pi)⁻¹ * h)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (inv_pos.mpr hpi_pos))
    exact hneg.mono_right atBot_le_cocompact
  have hrl : Tendsto (fun h : ℝ ↦ MeasureTheory.spectralCovTransform (fun ω ↦ f ω 0 0) h)
      atTop (𝓝 0) := by
    have h1 := (Real.zero_at_infty_fourier (fun ω : ℝ ↦ f ω 0 0)).comp hscale
    refine h1.congr fun h ↦ ?_
    simp only [Function.comp_apply, MeasureTheory.spectralCovTransform_eq_fourierInv,
      Real.fourierInv_eq_fourier_neg, smul_eq_mul]
  have hconst : ∀ h : ℝ, MeasureTheory.spectralCovTransform (fun ω ↦ f ω 0 0) h = 1 := by
    intro h
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) (hrep h)
    simpa using this
  have hlim1 : Tendsto (fun h : ℝ ↦ MeasureTheory.spectralCovTransform (fun ω ↦ f ω 0 0) h)
      atTop (𝓝 1) := by
    simp_rw [hconst]
    exact tendsto_const_nhds
  have h01 : (0 : ℂ) = 1 := tendsto_nhds_unique hrl hlim1
  norm_num at h01

end Witnesses

end Matrix
