module

public import PaperLib.Analysis.Matrix.ProlateMatrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Regularizations and Chebyshev Eigenvalue Decay of Prolate Matrices

This module develops truncated singular value decomposition (TSVD) and Tikhonov spectral
regularizations of the discrete prolate matrices $\mathbb{P}_J(\alpha)$ and their alternating
counterparts $\mathbb{P}_{d,J}(\alpha)$, together with $\ell^2$ stability bounds,
vanishing-parameter convergence, and exponential decay of the smallest prolate eigenvalue via
Chebyshev polynomials.

## Main declarations

* `PaperLib.Matrix.prolateTSVD`, `PaperLib.Matrix.prolateTikhonovShift`,
  `PaperLib.Matrix.prolateTikhonov`, `PaperLib.Matrix.altProlateTSVD`,
  `PaperLib.Matrix.altProlateTikhonovShift`, `PaperLib.Matrix.altProlateTikhonov`:
  TSVD, shifted Tikhonov, and squared Tikhonov spectral regularizers of $\mathbb{P}_J(\alpha)$
  and $\mathbb{P}_{d,J}(\alpha)$, their entrywise formulas, and Hermitian symmetry.
* `PaperLib.Matrix.prolateTSVD_mulVec_prolateEigVec`,
  `PaperLib.Matrix.prolateTikhonovShift_mulVec_prolateEigVec`,
  `PaperLib.Matrix.prolateTikhonov_mulVec_prolateEigVec`,
  `PaperLib.Matrix.prolate_mul_prolateTSVD_mulVec_prolateEigVec`,
  `PaperLib.Matrix.prolate_mul_prolateTikhonovShift_mulVec_prolateEigVec`,
  `PaperLib.Matrix.prolate_mul_prolateTikhonov_mulVec_prolateEigVec`: spectral filter action on
  the orthonormal eigenbasis $\{u^{(m)}\}$ and filtered products with $\mathbb{P}_J(\alpha)$.
* `PaperLib.Matrix.tendsto_prolateEig_div_add`, `PaperLib.Matrix.tendsto_prolateEig_sq_div_add`,
  `PaperLib.Matrix.tendsto_prolate_mul_prolateTikhonovShift_apply`,
  `PaperLib.Matrix.tendsto_prolate_mul_prolateTikhonov_apply`: convergence of filtered
  eigenvalues to $1$ and entrywise convergence
  $\mathbb{P}_J(\alpha)\,R_\varepsilon \to I_{2J+1}$ as $\varepsilon \to 0^+$.
* `PaperLib.Matrix.norm_prolateTikhonov_mulVec_le`,
  `PaperLib.Matrix.norm_prolateTikhonovShift_mulVec_le`,
  `PaperLib.Matrix.norm_altProlateTikhonov_mulVec_le`,
  `PaperLib.Matrix.norm_altProlateTikhonovShift_mulVec_le`: Euclidean $\ell^2$ operator-norm
  stability bounds $(2\sqrt{\varepsilon})^{-1}$ and $\varepsilon^{-1}$.
* `PaperLib.Matrix.prolateDecayRate`, `PaperLib.Matrix.prolateDecayRate_pos`,
  `PaperLib.Matrix.cosh_prolateDecayRate`, `PaperLib.Matrix.prolateEig_last_le_exp_decay`,
  `PaperLib.Matrix.exists_pos_prolateEig_last_le_exp_decay`,
  `PaperLib.Matrix.one_le_prolateEig_zero_div_last`,
  `PaperLib.Matrix.exists_pos_exp_le_prolateEig_zero_div_last`: exponential decay rate
  $\gamma(\alpha) = \log\bigl((\sqrt{2} + \sqrt{1 + \cos\alpha}) /
  (\sqrt{2} - \sqrt{1 + \cos\alpha})\bigr) > 0$, Chebyshev upper bound on the smallest
  eigenvalue $\sigma_J(\alpha)$, and exponential condition-number growth.
* `PaperLib.Matrix.prolateDecayRate_pi_div_two`, `PaperLib.Matrix.prolateTSVD_zero_dim_apply`:
  low-dimensional and $\alpha = \pi/2$ witnesses.

## References

* J. M. Varah, *The prolate matrix*, Linear Algebra and its Applications 187 (1993), 269--278,
  doi:10.1016/0024-3795(93)90142-b.
* P. C. Hansen, *Discrete Inverse Problems*, SIAM (2010), doi:10.1137/1.9780898718836.
* D. Slepian, *Prolate Spheroidal Wave Functions, Fourier Analysis, and Uncertainty--V: The
  Discrete Case*, Bell System Technical Journal 57 (1978), 1371--1430,
  doi:10.1002/j.1538-7305.1978.tb02104.x.
-/

public section

open Complex Matrix MeasureTheory Set
open PaperLib.MeasureTheory
open scoped InnerProductSpace Interval Matrix Polynomial Topology

namespace PaperLib.Matrix

/-! ### Private spectral-multiplier and Parseval helpers -/

private noncomputable def spectralSum (α : ℝ) (J : ℕ) (w : Fin (2 * J + 1) → ℝ) :
    _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  _root_.Matrix.of fun i j ↦
    ∑ m : Fin (2 * J + 1), w m * (prolateEigVec α J m i * prolateEigVec α J m j)

private lemma isHermitian_spectralSum (α : ℝ) (J : ℕ) (w : Fin (2 * J + 1) → ℝ) :
    (spectralSum α J w).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, spectralSum, of_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma signDiag_mul_mul_signDiag_apply (J : ℕ)
    (M : _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ) (i j : Fin (2 * J + 1)) :
    (signDiag J * M * signDiag J) i j =
      (-1 : ℝ) ^ (Equiv.intCenteredVal J i - Equiv.intCenteredVal J j) * M i j := by
  rw [signDiag_def, _root_.Matrix.mul_assoc, _root_.Matrix.diagonal_mul,
    _root_.Matrix.mul_diagonal]
  have hpow : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (j : ℕ) =
      (-1 : ℝ) ^ (Equiv.intCenteredVal J i - Equiv.intCenteredVal J j) := by
    have h2j : (-1 : ℝ) ^ ((j : ℕ) : ℤ) * (-1 : ℝ) ^ ((j : ℕ) : ℤ) = 1 := by
      rw [← mul_zpow]
      norm_num
    rw [Equiv.intCenteredVal_sub_intCenteredVal, ← zpow_natCast (-1 : ℝ) (i : ℕ),
      ← zpow_natCast (-1 : ℝ) (j : ℕ), ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      show ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) =
        (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) + (((j : ℕ) : ℤ) + ((j : ℕ) : ℤ)) by ring,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      h2j, mul_one]
  calc (-1 : ℝ) ^ (i : ℕ) * (M i j * (-1 : ℝ) ^ (j : ℕ))
      = ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (j : ℕ)) * M i j := by ring
    _ = (-1 : ℝ) ^ (Equiv.intCenteredVal J i - Equiv.intCenteredVal J j) * M i j := by
        rw [hpow]

private lemma isHermitian_signDiag_conj (J : ℕ)
    {M : _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ} (hM : M.IsHermitian) :
    (signDiag J * M * signDiag J).IsHermitian := by
  have hs : (signDiag J)ᴴ = signDiag J := (isHermitian_signDiag J).eq
  have h := isHermitian_conjTranspose_mul_mul (signDiag J) hM
  rwa [hs] at h

private lemma spectralSum_mulVec_eq_sum (α : ℝ) (J : ℕ) (w : Fin (2 * J + 1) → ℝ)
    (v : Fin (2 * J + 1) → ℝ) :
    spectralSum α J w *ᵥ v =
      ∑ m : Fin (2 * J + 1), (w m * (⇑(prolateEigVec α J m) ⬝ᵥ v)) • ⇑(prolateEigVec α J m) := by
  ext i
  simp only [_root_.Matrix.mulVec, dotProduct, spectralSum, of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma spectralSum_mulVec_prolateEigVec (α : ℝ) (J : ℕ) (w : Fin (2 * J + 1) → ℝ)
    (m : Fin (2 * J + 1)) :
    spectralSum α J w *ᵥ ⇑(prolateEigVec α J m) = w m • ⇑(prolateEigVec α J m) := by
  rw [spectralSum_mulVec_eq_sum]
  simp [dotProduct_prolateEigVec]

private lemma prolate_mul_spectralSum_mulVec_prolateEigVec (α : ℝ) (J : ℕ)
    (w : Fin (2 * J + 1) → ℝ) (m : Fin (2 * J + 1)) :
    (prolate α J * spectralSum α J w) *ᵥ ⇑(prolateEigVec α J m) =
      (w m * prolateEig α J m) • ⇑(prolateEigVec α J m) := by
  rw [← _root_.Matrix.mulVec_mulVec _ (prolate α J) (spectralSum α J w),
    spectralSum_mulVec_prolateEigVec, _root_.Matrix.mulVec_smul,
    prolate_mulVec_prolateEigVec, smul_smul]

private lemma vec_eq_sum_eigVec (α : ℝ) (J : ℕ) (v : Fin (2 * J + 1) → ℝ) :
    v = ∑ m : Fin (2 * J + 1), (⇑(prolateEigVec α J m) ⬝ᵥ v) • ⇑(prolateEigVec α J m) := by
  let x : EuclideanSpace ℝ (Fin (2 * J + 1)) :=
    (WithLp.equiv 2 (Fin (2 * J + 1) → ℝ)).symm v
  have hrepr := congrArg WithLp.ofLp ((prolateEigVec α J).sum_repr x)
  have hofLp_sum : ∀ (s : Finset (Fin (2 * J + 1)))
      (f : Fin (2 * J + 1) → EuclideanSpace ℝ (Fin (2 * J + 1))),
      (∑ m ∈ s, f m).ofLp = ∑ m ∈ s, (f m).ofLp := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((f a).ofLp + ·) ih
  rw [hofLp_sum] at hrepr
  have hcoord : ∀ m : Fin (2 * J + 1),
      (prolateEigVec α J).repr x m = ⇑(prolateEigVec α J m) ⬝ᵥ v := fun m ↦ by
    rw [OrthonormalBasis.repr_apply_apply]
    simp [x, PiLp.inner_apply, dotProduct, mul_comm]
  have hterm : ∀ m : Fin (2 * J + 1),
      ((prolateEigVec α J).repr x m • prolateEigVec α J m).ofLp =
        (⇑(prolateEigVec α J m) ⬝ᵥ v) • ⇑(prolateEigVec α J m) := fun m ↦ by
    rw [← hcoord m]
    rfl
  simp_rw [hterm] at hrepr
  exact hrepr.symm

private lemma dotProduct_self_sum_eigVec (α : ℝ) (J : ℕ) (c : Fin (2 * J + 1) → ℝ) :
    (∑ m : Fin (2 * J + 1), c m • ⇑(prolateEigVec α J m)) ⬝ᵥ
      (∑ m : Fin (2 * J + 1), c m • ⇑(prolateEigVec α J m)) =
      ∑ m : Fin (2 * J + 1), c m ^ 2 := by
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
    dotProduct_prolateEigVec, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sq]

private lemma sum_prolateEigVec_mul_self (α : ℝ) (J : ℕ) (i j : Fin (2 * J + 1)) :
    ∑ m : Fin (2 * J + 1), prolateEigVec α J m i * prolateEigVec α J m j =
      if i = j then 1 else 0 := by
  have hv := congrFun (vec_eq_sum_eigVec α J (Pi.single j (1 : ℝ))) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct_single, mul_one,
    Pi.single_apply] at hv
  rw [eq_comm] at hv
  convert hv using 2 with m
  ring

private lemma spectralSum_mul_prolate_apply (α : ℝ) (J : ℕ) (w : Fin (2 * J + 1) → ℝ)
    (i j : Fin (2 * J + 1)) :
    (prolate α J * spectralSum α J w) i j =
      ∑ m : Fin (2 * J + 1),
        (w m * prolateEig α J m) * (prolateEigVec α J m i * prolateEigVec α J m j) := by
  have hcol : (prolate α J * spectralSum α J w) *ᵥ Pi.single j (1 : ℝ) =
      (prolate α J * spectralSum α J w) *ᵥ
        (∑ m : Fin (2 * J + 1), prolateEigVec α J m j • ⇑(prolateEigVec α J m)) := by
    congr 1
    have hv := vec_eq_sum_eigVec α J (Pi.single j (1 : ℝ))
    simpa [dotProduct_single] using hv
  have hi := congrFun hcol i
  simp only [mulVec_single_one, col_apply] at hi
  rw [hi, mulVec_sum]
  simp only [mulVec_smul, prolate_mul_spectralSum_mulVec_prolateEigVec, smul_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma sum_sq_spectralSum_mulVec_le (α : ℝ) (J : ℕ) (w : Fin (2 * J + 1) → ℝ) {C : ℝ}
    (hw : ∀ m : Fin (2 * J + 1), w m ^ 2 ≤ C ^ 2) (v : Fin (2 * J + 1) → ℝ) :
    ∑ i : Fin (2 * J + 1), (spectralSum α J w *ᵥ v) i ^ 2 ≤
      C ^ 2 * ∑ i : Fin (2 * J + 1), v i ^ 2 := by
  let c : Fin (2 * J + 1) → ℝ := fun m ↦ ⇑(prolateEigVec α J m) ⬝ᵥ v
  have hv_norm : ∑ i : Fin (2 * J + 1), v i ^ 2 = ∑ m : Fin (2 * J + 1), c m ^ 2 := by
    have hdot : v ⬝ᵥ v = ∑ m : Fin (2 * J + 1), c m ^ 2 := by
      conv_lhs => rw [vec_eq_sum_eigVec α J v]
      exact dotProduct_self_sum_eigVec α J c
    simpa only [dotProduct, sq] using hdot
  have hMv_norm : ∑ i : Fin (2 * J + 1), (spectralSum α J w *ᵥ v) i ^ 2 =
      ∑ m : Fin (2 * J + 1), (w m * c m) ^ 2 := by
    have hdot : (spectralSum α J w *ᵥ v) ⬝ᵥ (spectralSum α J w *ᵥ v) =
        ∑ m : Fin (2 * J + 1), (w m * c m) ^ 2 := by
      rw [spectralSum_mulVec_eq_sum]
      exact dotProduct_self_sum_eigVec α J (fun m ↦ w m * c m)
    simpa only [dotProduct, sq] using hdot
  rw [hv_norm, hMv_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  calc (w m * c m) ^ 2 = w m ^ 2 * c m ^ 2 := by ring
    _ ≤ C ^ 2 * c m ^ 2 := mul_le_mul_of_nonneg_right (hw m) (sq_nonneg _)

/-! ### TSVD and Tikhonov regularizers of prolate and alternating prolate matrices -/

/-- Truncated SVD (spectral cutoff) regularizer of `PaperLib.Matrix.prolate α J` retaining the
leading `Jα` eigenmodes `0 ≤ m < Jα`. -/
noncomputable def prolateTSVD (α : ℝ) (J Jα : ℕ) :
    _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  spectralSum α J fun m ↦ if (m : ℕ) < Jα then (prolateEig α J m)⁻¹ else 0

/-- Definitional unfolding of `PaperLib.Matrix.prolateTSVD`. -/
theorem prolateTSVD_def (α : ℝ) (J Jα : ℕ) :
    prolateTSVD α J Jα =
      _root_.Matrix.of fun i j ↦
        ∑ m : Fin (2 * J + 1),
          (if (m : ℕ) < Jα then (prolateEig α J m)⁻¹ else 0) *
            (prolateEigVec α J m i * prolateEigVec α J m j) := by rfl

/-- Entry formula for `PaperLib.Matrix.prolateTSVD`. -/
@[simp, grind =]
theorem prolateTSVD_apply (α : ℝ) (J Jα : ℕ) (i j : Fin (2 * J + 1)) :
    prolateTSVD α J Jα i j =
      ∑ m : Fin (2 * J + 1),
        (if (m : ℕ) < Jα then (prolateEig α J m)⁻¹ else 0) *
          (prolateEigVec α J m i * prolateEigVec α J m j) := by rfl

/-- Shifted Tikhonov regularizer `(prolate α J + ε • 1)⁻¹` defined spectrally by
`∑ m, (σ_m + ε)⁻¹ u_m u_mᵀ`. -/
noncomputable def prolateTikhonovShift (α ε : ℝ) (J : ℕ) :
    _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  spectralSum α J fun m ↦ (prolateEig α J m + ε)⁻¹

/-- Definitional unfolding of `PaperLib.Matrix.prolateTikhonovShift`. -/
theorem prolateTikhonovShift_def (α ε : ℝ) (J : ℕ) :
    prolateTikhonovShift α ε J =
      _root_.Matrix.of fun i j ↦
        ∑ m : Fin (2 * J + 1),
          (prolateEig α J m + ε)⁻¹ * (prolateEigVec α J m i * prolateEigVec α J m j) := by rfl

/-- Entry formula for `PaperLib.Matrix.prolateTikhonovShift`. -/
@[simp, grind =]
theorem prolateTikhonovShift_apply (α ε : ℝ) (J : ℕ) (i j : Fin (2 * J + 1)) :
    prolateTikhonovShift α ε J i j =
      ∑ m : Fin (2 * J + 1),
        (prolateEig α J m + ε)⁻¹ * (prolateEigVec α J m i * prolateEigVec α J m j) := by rfl

/-- Standard squared Tikhonov regularizer `(prolate α J ^ 2 + ε • 1)⁻¹ * prolate α J` defined
spectrally by `∑ m, (σ_m / (σ_m ^ 2 + ε)) u_m u_mᵀ`. -/
noncomputable def prolateTikhonov (α ε : ℝ) (J : ℕ) :
    _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  spectralSum α J fun m ↦ prolateEig α J m / (prolateEig α J m ^ 2 + ε)

/-- Definitional unfolding of `PaperLib.Matrix.prolateTikhonov`. -/
theorem prolateTikhonov_def (α ε : ℝ) (J : ℕ) :
    prolateTikhonov α ε J =
      _root_.Matrix.of fun i j ↦
        ∑ m : Fin (2 * J + 1),
          (prolateEig α J m / (prolateEig α J m ^ 2 + ε)) *
            (prolateEigVec α J m i * prolateEigVec α J m j) := by rfl

/-- Entry formula for `PaperLib.Matrix.prolateTikhonov`. -/
@[simp, grind =]
theorem prolateTikhonov_apply (α ε : ℝ) (J : ℕ) (i j : Fin (2 * J + 1)) :
    prolateTikhonov α ε J i j =
      ∑ m : Fin (2 * J + 1),
        (prolateEig α J m / (prolateEig α J m ^ 2 + ε)) *
          (prolateEigVec α J m i * prolateEigVec α J m j) := by rfl

/-- Alternating TSVD regularizer `signDiag J * prolateTSVD α J Jα * signDiag J`. -/
noncomputable def altProlateTSVD (α : ℝ) (J Jα : ℕ) :
    _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  signDiag J * prolateTSVD α J Jα * signDiag J

/-- Definitional unfolding of `PaperLib.Matrix.altProlateTSVD`. -/
theorem altProlateTSVD_def (α : ℝ) (J Jα : ℕ) :
    altProlateTSVD α J Jα = signDiag J * prolateTSVD α J Jα * signDiag J := by rfl

/-- Entry formula for `PaperLib.Matrix.altProlateTSVD`. -/
@[simp, grind =]
theorem altProlateTSVD_apply (α : ℝ) (J Jα : ℕ) (i j : Fin (2 * J + 1)) :
    altProlateTSVD α J Jα i j =
      (-1 : ℝ) ^ (Equiv.intCenteredVal J i - Equiv.intCenteredVal J j) *
        prolateTSVD α J Jα i j := by
  rw [altProlateTSVD_def, signDiag_mul_mul_signDiag_apply]

/-- Alternating shifted Tikhonov regularizer
`signDiag J * prolateTikhonovShift α ε J * signDiag J`. -/
noncomputable def altProlateTikhonovShift (α ε : ℝ) (J : ℕ) :
    _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  signDiag J * prolateTikhonovShift α ε J * signDiag J

/-- Definitional unfolding of `PaperLib.Matrix.altProlateTikhonovShift`. -/
theorem altProlateTikhonovShift_def (α ε : ℝ) (J : ℕ) :
    altProlateTikhonovShift α ε J =
      signDiag J * prolateTikhonovShift α ε J * signDiag J := by rfl

/-- Entry formula for `PaperLib.Matrix.altProlateTikhonovShift`. -/
@[simp, grind =]
theorem altProlateTikhonovShift_apply (α ε : ℝ) (J : ℕ) (i j : Fin (2 * J + 1)) :
    altProlateTikhonovShift α ε J i j =
      (-1 : ℝ) ^ (Equiv.intCenteredVal J i - Equiv.intCenteredVal J j) *
        prolateTikhonovShift α ε J i j := by
  rw [altProlateTikhonovShift_def, signDiag_mul_mul_signDiag_apply]

/-- Alternating squared Tikhonov regularizer `signDiag J * prolateTikhonov α ε J * signDiag J`. -/
noncomputable def altProlateTikhonov (α ε : ℝ) (J : ℕ) :
    _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  signDiag J * prolateTikhonov α ε J * signDiag J

/-- Definitional unfolding of `PaperLib.Matrix.altProlateTikhonov`. -/
theorem altProlateTikhonov_def (α ε : ℝ) (J : ℕ) :
    altProlateTikhonov α ε J = signDiag J * prolateTikhonov α ε J * signDiag J := by rfl

/-- Entry formula for `PaperLib.Matrix.altProlateTikhonov`. -/
@[simp, grind =]
theorem altProlateTikhonov_apply (α ε : ℝ) (J : ℕ) (i j : Fin (2 * J + 1)) :
    altProlateTikhonov α ε J i j =
      (-1 : ℝ) ^ (Equiv.intCenteredVal J i - Equiv.intCenteredVal J j) *
        prolateTikhonov α ε J i j := by
  rw [altProlateTikhonov_def, signDiag_mul_mul_signDiag_apply]

/-! ### Hermitian symmetry of the spectral regularizers -/

/-- `PaperLib.Matrix.prolateTSVD α J Jα` is symmetric (Hermitian). -/
theorem isHermitian_prolateTSVD (α : ℝ) (J Jα : ℕ) : (prolateTSVD α J Jα).IsHermitian :=
  isHermitian_spectralSum α J _

/-- `PaperLib.Matrix.prolateTikhonovShift α ε J` is symmetric (Hermitian). -/
theorem isHermitian_prolateTikhonovShift (α ε : ℝ) (J : ℕ) :
    (prolateTikhonovShift α ε J).IsHermitian :=
  isHermitian_spectralSum α J _

/-- `PaperLib.Matrix.prolateTikhonov α ε J` is symmetric (Hermitian). -/
theorem isHermitian_prolateTikhonov (α ε : ℝ) (J : ℕ) :
    (prolateTikhonov α ε J).IsHermitian :=
  isHermitian_spectralSum α J _

/-- `PaperLib.Matrix.altProlateTSVD α J Jα` is symmetric (Hermitian). -/
theorem isHermitian_altProlateTSVD (α : ℝ) (J Jα : ℕ) :
    (altProlateTSVD α J Jα).IsHermitian :=
  isHermitian_signDiag_conj J (isHermitian_prolateTSVD α J Jα)

/-- `PaperLib.Matrix.altProlateTikhonovShift α ε J` is symmetric (Hermitian). -/
theorem isHermitian_altProlateTikhonovShift (α ε : ℝ) (J : ℕ) :
    (altProlateTikhonovShift α ε J).IsHermitian :=
  isHermitian_signDiag_conj J (isHermitian_prolateTikhonovShift α ε J)

/-- `PaperLib.Matrix.altProlateTikhonov α ε J` is symmetric (Hermitian). -/
theorem isHermitian_altProlateTikhonov (α ε : ℝ) (J : ℕ) :
    (altProlateTikhonov α ε J).IsHermitian :=
  isHermitian_signDiag_conj J (isHermitian_prolateTikhonov α ε J)

/-! ### Eigenbasis action, filtered products, and vanishing-parameter convergence -/

/-- Eigenbasis action of `PaperLib.Matrix.prolateTSVD α J Jα`. -/
theorem prolateTSVD_mulVec_prolateEigVec (α : ℝ) (J Jα : ℕ) (m : Fin (2 * J + 1)) :
    prolateTSVD α J Jα *ᵥ ⇑(prolateEigVec α J m) =
      (if (m : ℕ) < Jα then (prolateEig α J m)⁻¹ else 0) • ⇑(prolateEigVec α J m) :=
  spectralSum_mulVec_prolateEigVec α J _ m

/-- Eigenbasis action of `PaperLib.Matrix.prolateTikhonovShift α ε J`. -/
theorem prolateTikhonovShift_mulVec_prolateEigVec (α ε : ℝ) (J : ℕ) (m : Fin (2 * J + 1)) :
    prolateTikhonovShift α ε J *ᵥ ⇑(prolateEigVec α J m) =
      (prolateEig α J m + ε)⁻¹ • ⇑(prolateEigVec α J m) :=
  spectralSum_mulVec_prolateEigVec α J _ m

/-- Eigenbasis action of `PaperLib.Matrix.prolateTikhonov α ε J`. -/
theorem prolateTikhonov_mulVec_prolateEigVec (α ε : ℝ) (J : ℕ) (m : Fin (2 * J + 1)) :
    prolateTikhonov α ε J *ᵥ ⇑(prolateEigVec α J m) =
      (prolateEig α J m / (prolateEig α J m ^ 2 + ε)) • ⇑(prolateEigVec α J m) :=
  spectralSum_mulVec_prolateEigVec α J _ m

/-- Filtered product `(prolate α J * prolateTSVD α J Jα) *ᵥ u_m` for `0 < α`. -/
theorem prolate_mul_prolateTSVD_mulVec_prolateEigVec {α : ℝ} (hα₀ : 0 < α) (J Jα : ℕ)
    (m : Fin (2 * J + 1)) :
    (prolate α J * prolateTSVD α J Jα) *ᵥ ⇑(prolateEigVec α J m) =
      (if (m : ℕ) < Jα then (1 : ℝ) else 0) • ⇑(prolateEigVec α J m) := by
  rw [prolateTSVD, prolate_mul_spectralSum_mulVec_prolateEigVec]
  congr 1
  split_ifs with hm
  · exact inv_mul_cancel₀ (prolateEig_pos hα₀ J m).ne'
  · simp

/-- Filtered product `(prolate α J * prolateTikhonovShift α ε J) *ᵥ u_m`. -/
theorem prolate_mul_prolateTikhonovShift_mulVec_prolateEigVec (α ε : ℝ) (J : ℕ)
    (m : Fin (2 * J + 1)) :
    (prolate α J * prolateTikhonovShift α ε J) *ᵥ ⇑(prolateEigVec α J m) =
      (prolateEig α J m / (prolateEig α J m + ε)) • ⇑(prolateEigVec α J m) := by
  rw [prolateTikhonovShift, prolate_mul_spectralSum_mulVec_prolateEigVec, inv_mul_eq_div]

/-- Filtered product `(prolate α J * prolateTikhonov α ε J) *ᵥ u_m`. -/
theorem prolate_mul_prolateTikhonov_mulVec_prolateEigVec (α ε : ℝ) (J : ℕ)
    (m : Fin (2 * J + 1)) :
    (prolate α J * prolateTikhonov α ε J) *ᵥ ⇑(prolateEigVec α J m) =
      (prolateEig α J m ^ 2 / (prolateEig α J m ^ 2 + ε)) • ⇑(prolateEigVec α J m) := by
  rw [prolateTikhonov, prolate_mul_spectralSum_mulVec_prolateEigVec]
  congr 1
  ring

/-- Shifted Tikhonov filter factor `σ_m / (σ_m + ε)` tends to `1` as `ε → 0⁺` for `0 < α`. -/
theorem tendsto_prolateEig_div_add {α : ℝ} (hα₀ : 0 < α) (J : ℕ) (m : Fin (2 * J + 1)) :
    Filter.Tendsto (fun ε : ℝ ↦ prolateEig α J m / (prolateEig α J m + ε))
      (𝓝[>] 0) (𝓝 1) := by
  have hσ : prolateEig α J m ≠ 0 := (prolateEig_pos hα₀ J m).ne'
  have hcont : ContinuousAt (fun ε : ℝ ↦ prolateEig α J m / (prolateEig α J m + ε)) 0 :=
    ContinuousAt.div continuousAt_const (continuousAt_const.add continuousAt_id) (by simpa)
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ prolateEig α J m / (prolateEig α J m + ε))
      (𝓝 0) (𝓝 1) := by
    simpa [div_self hσ] using hcont.tendsto
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Squared Tikhonov filter factor `σ_m^2 / (σ_m^2 + ε)` tends to `1` as `ε → 0⁺` for `0 < α`. -/
theorem tendsto_prolateEig_sq_div_add {α : ℝ} (hα₀ : 0 < α) (J : ℕ) (m : Fin (2 * J + 1)) :
    Filter.Tendsto (fun ε : ℝ ↦ prolateEig α J m ^ 2 / (prolateEig α J m ^ 2 + ε))
      (𝓝[>] 0) (𝓝 1) := by
  have hσ : prolateEig α J m ≠ 0 := (prolateEig_pos hα₀ J m).ne'
  have hσ2 : prolateEig α J m ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hcont : ContinuousAt (fun ε : ℝ ↦ prolateEig α J m ^ 2 / (prolateEig α J m ^ 2 + ε)) 0 :=
    ContinuousAt.div continuousAt_const (continuousAt_const.add continuousAt_id) (by simpa)
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ prolateEig α J m ^ 2 / (prolateEig α J m ^ 2 + ε))
      (𝓝 0) (𝓝 1) := by
    simpa [div_self hσ2] using hcont.tendsto
  exact hlim.mono_left nhdsWithin_le_nhds

private lemma tendsto_finset_sum_nhdsWithin {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (l : ι → ℝ)
    (hf : ∀ m ∈ s, Filter.Tendsto (f m) (𝓝[>] 0) (𝓝 (l m))) :
    Filter.Tendsto (fun ε : ℝ ↦ ∑ m ∈ s, f m ε) (𝓝[>] 0) (𝓝 (∑ m ∈ s, l m)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

/-- Entrywise convergence
`(prolate α J * prolateTikhonovShift α ε J) i j → (1 : _root_.Matrix ...) i j` as `ε → 0⁺` for
`0 < α`. -/
theorem tendsto_prolate_mul_prolateTikhonovShift_apply {α : ℝ} (hα₀ : 0 < α) (J : ℕ)
    (i j : Fin (2 * J + 1)) :
    Filter.Tendsto (fun ε : ℝ ↦ (prolate α J * prolateTikhonovShift α ε J) i j)
      (𝓝[>] 0) (𝓝 ((1 : _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ) i j)) := by
  have hentry : ∀ ε : ℝ, (prolate α J * prolateTikhonovShift α ε J) i j =
      ∑ m : Fin (2 * J + 1),
        (prolateEig α J m / (prolateEig α J m + ε)) *
          (prolateEigVec α J m i * prolateEigVec α J m j) := fun ε ↦ by
    rw [prolateTikhonovShift, spectralSum_mul_prolate_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inv_mul_eq_div]
  simp_rw [hentry]
  have hlim : Filter.Tendsto
      (fun ε : ℝ ↦ ∑ m : Fin (2 * J + 1),
        (prolateEig α J m / (prolateEig α J m + ε)) *
          (prolateEigVec α J m i * prolateEigVec α J m j))
      (𝓝[>] 0)
      (𝓝 (∑ m : Fin (2 * J + 1),
        (1 : ℝ) * (prolateEigVec α J m i * prolateEigVec α J m j))) :=
    tendsto_finset_sum_nhdsWithin Finset.univ _ _ fun m _ ↦
      (tendsto_prolateEig_div_add hα₀ J m).mul tendsto_const_nhds
  simpa [_root_.Matrix.one_apply, sum_prolateEigVec_mul_self] using hlim

/-- Entrywise convergence `(prolate α J * prolateTikhonov α ε J) i j → (1 : _root_.Matrix ...) i j`
as `ε → 0⁺` for `0 < α`. -/
theorem tendsto_prolate_mul_prolateTikhonov_apply {α : ℝ} (hα₀ : 0 < α) (J : ℕ)
    (i j : Fin (2 * J + 1)) :
    Filter.Tendsto (fun ε : ℝ ↦ (prolate α J * prolateTikhonov α ε J) i j)
      (𝓝[>] 0) (𝓝 ((1 : _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ) i j)) := by
  have hentry : ∀ ε : ℝ, (prolate α J * prolateTikhonov α ε J) i j =
      ∑ m : Fin (2 * J + 1),
        (prolateEig α J m ^ 2 / (prolateEig α J m ^ 2 + ε)) *
          (prolateEigVec α J m i * prolateEigVec α J m j) := fun ε ↦ by
    rw [prolateTikhonov, spectralSum_mul_prolate_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  simp_rw [hentry]
  have hlim : Filter.Tendsto
      (fun ε : ℝ ↦ ∑ m : Fin (2 * J + 1),
        (prolateEig α J m ^ 2 / (prolateEig α J m ^ 2 + ε)) *
          (prolateEigVec α J m i * prolateEigVec α J m j))
      (𝓝[>] 0)
      (𝓝 (∑ m : Fin (2 * J + 1),
        (1 : ℝ) * (prolateEigVec α J m i * prolateEigVec α J m j))) :=
    tendsto_finset_sum_nhdsWithin Finset.univ _ _ fun m _ ↦
      (tendsto_prolateEig_sq_div_add hα₀ J m).mul tendsto_const_nhds
  simpa [_root_.Matrix.one_apply, sum_prolateEigVec_mul_self] using hlim

/-! ### Euclidean `ℓ²` operator-norm stability bounds -/

/-- Squared Euclidean `ℓ²` norm bound for `PaperLib.Matrix.prolateTikhonov α ε J`:
`‖prolateTikhonov α ε J *ᵥ v‖₂² ≤ (2 * √ε)⁻¹ ^ 2 * ‖v‖₂²` for `0 < ε`. -/
theorem norm_prolateTikhonov_mulVec_le {α ε : ℝ} (hε : 0 < ε) (J : ℕ)
    (v : Fin (2 * J + 1) → ℝ) :
    ∑ i : Fin (2 * J + 1), (prolateTikhonov α ε J *ᵥ v) i ^ 2 ≤
      (2 * Real.sqrt ε)⁻¹ ^ 2 * ∑ i : Fin (2 * J + 1), v i ^ 2 := by
  refine sum_sq_spectralSum_mulVec_le α J _ (fun m ↦ ?_) v
  set σ : ℝ := prolateEig α J m
  have hsqrt_pos : 0 < 2 * Real.sqrt ε := by positivity
  have hamgm : 2 * Real.sqrt ε * |σ| ≤ σ ^ 2 + ε := by
    have habs_sq : |σ| ^ 2 = σ ^ 2 := sq_abs σ
    have hsqrt_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    nlinarith [sq_nonneg (|σ| - Real.sqrt ε)]
  have hdenom_pos : 0 < σ ^ 2 + ε := by positivity
  have habs_le : |σ / (σ ^ 2 + ε)| ≤ (2 * Real.sqrt ε)⁻¹ := by
    rw [abs_div, abs_of_pos hdenom_pos, div_le_iff₀ hdenom_pos]
    calc |σ| = (2 * Real.sqrt ε)⁻¹ * (2 * Real.sqrt ε * |σ|) := by field_simp [hsqrt_pos.ne']
      _ ≤ (2 * Real.sqrt ε)⁻¹ * (σ ^ 2 + ε) :=
          mul_le_mul_of_nonneg_left hamgm (inv_nonneg.mpr hsqrt_pos.le)
  calc (σ / (σ ^ 2 + ε)) ^ 2 = |σ / (σ ^ 2 + ε)| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * Real.sqrt ε)⁻¹ ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)])

/-- Squared Euclidean `ℓ²` norm bound for `PaperLib.Matrix.prolateTikhonovShift α ε J`:
`‖prolateTikhonovShift α ε J *ᵥ v‖₂² ≤ ε⁻¹ ^ 2 * ‖v‖₂²` for `0 ≤ α` and `0 < ε`. -/
theorem norm_prolateTikhonovShift_mulVec_le {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (J : ℕ)
    (v : Fin (2 * J + 1) → ℝ) :
    ∑ i : Fin (2 * J + 1), (prolateTikhonovShift α ε J *ᵥ v) i ^ 2 ≤
      ε⁻¹ ^ 2 * ∑ i : Fin (2 * J + 1), v i ^ 2 := by
  refine sum_sq_spectralSum_mulVec_le α J _ (fun m ↦ ?_) v
  have hσ : 0 ≤ prolateEig α J m := prolateEig_nonneg hα J m
  have hle : (prolateEig α J m + ε)⁻¹ ≤ ε⁻¹ :=
    inv_anti₀ hε (by linarith)
  have hnonneg : 0 ≤ (prolateEig α J m + ε)⁻¹ := inv_nonneg.mpr (by linarith)
  exact pow_le_pow_left₀ hnonneg hle 2

private lemma sum_sq_signDiag_mulVec (J : ℕ) (v : Fin (2 * J + 1) → ℝ) :
    ∑ i : Fin (2 * J + 1), (signDiag J *ᵥ v) i ^ 2 = ∑ i : Fin (2 * J + 1), v i ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signDiag_def, _root_.Matrix.mulVec_diagonal]
  have hsq : ((-1 : ℝ) ^ (i : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  calc ((-1 : ℝ) ^ (i : ℕ) * v i) ^ 2 = ((-1 : ℝ) ^ (i : ℕ)) ^ 2 * v i ^ 2 := by ring
    _ = v i ^ 2 := by rw [hsq, one_mul]

/-- Squared Euclidean `ℓ²` norm bound for `PaperLib.Matrix.altProlateTikhonov α ε J`. -/
theorem norm_altProlateTikhonov_mulVec_le {α ε : ℝ} (hε : 0 < ε) (J : ℕ)
    (v : Fin (2 * J + 1) → ℝ) :
    ∑ i : Fin (2 * J + 1), (altProlateTikhonov α ε J *ᵥ v) i ^ 2 ≤
      (2 * Real.sqrt ε)⁻¹ ^ 2 * ∑ i : Fin (2 * J + 1), v i ^ 2 := by
  rw [altProlateTikhonov_def, ← _root_.Matrix.mulVec_mulVec, ← _root_.Matrix.mulVec_mulVec,
    sum_sq_signDiag_mulVec]
  calc ∑ i, (prolateTikhonov α ε J *ᵥ (signDiag J *ᵥ v)) i ^ 2
      ≤ (2 * Real.sqrt ε)⁻¹ ^ 2 * ∑ i, (signDiag J *ᵥ v) i ^ 2 :=
          norm_prolateTikhonov_mulVec_le hε J (signDiag J *ᵥ v)
    _ = (2 * Real.sqrt ε)⁻¹ ^ 2 * ∑ i, v i ^ 2 := by rw [sum_sq_signDiag_mulVec]

/-- Squared Euclidean `ℓ²` norm bound for `PaperLib.Matrix.altProlateTikhonovShift α ε J`. -/
theorem norm_altProlateTikhonovShift_mulVec_le {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (J : ℕ)
    (v : Fin (2 * J + 1) → ℝ) :
    ∑ i : Fin (2 * J + 1), (altProlateTikhonovShift α ε J *ᵥ v) i ^ 2 ≤
      ε⁻¹ ^ 2 * ∑ i : Fin (2 * J + 1), v i ^ 2 := by
  rw [altProlateTikhonovShift_def, ← _root_.Matrix.mulVec_mulVec, ← _root_.Matrix.mulVec_mulVec,
    sum_sq_signDiag_mulVec]
  calc ∑ i, (prolateTikhonovShift α ε J *ᵥ (signDiag J *ᵥ v)) i ^ 2
      ≤ ε⁻¹ ^ 2 * ∑ i, (signDiag J *ᵥ v) i ^ 2 :=
          norm_prolateTikhonovShift_mulVec_le hα hε J (signDiag J *ᵥ v)
    _ = ε⁻¹ ^ 2 * ∑ i, v i ^ 2 := by rw [sum_sq_signDiag_mulVec]

/-! ### Chebyshev exponential decay rate of the smallest prolate eigenvalue -/

/-- Asymptotic exponential decay rate
`γ(α) = log ((√2 + √(1 + cos α)) / (√2 - √(1 + cos α)))` of the smallest eigenvalue of
`PaperLib.Matrix.prolate α J`. -/
noncomputable def prolateDecayRate (α : ℝ) : ℝ :=
  Real.log ((Real.sqrt 2 + Real.sqrt (1 + Real.cos α)) /
    (Real.sqrt 2 - Real.sqrt (1 + Real.cos α)))

/-- Definitional unfolding of `PaperLib.Matrix.prolateDecayRate`. -/
theorem prolateDecayRate_def (α : ℝ) :
    prolateDecayRate α =
      Real.log ((Real.sqrt 2 + Real.sqrt (1 + Real.cos α)) /
        (Real.sqrt 2 - Real.sqrt (1 + Real.cos α))) := by rfl

private lemma cos_lt_one_of_Ioo {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi) :
    Real.cos α < 1 := by
  rw [← Real.cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hαπ.le hα₀

private lemma neg_one_lt_cos_of_Ioo {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi) :
    -1 < Real.cos α := by
  rw [← Real.cos_pi]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi hα₀.le le_rfl hαπ

/-- For `0 < α < π`, `PaperLib.Matrix.prolateDecayRate α` is strictly positive. -/
theorem prolateDecayRate_pos {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi) :
    0 < prolateDecayRate α := by
  have hc1 : Real.cos α < 1 := cos_lt_one_of_Ioo hα₀ hαπ
  have hc2 : -1 < Real.cos α := neg_one_lt_cos_of_Ioo hα₀ hαπ
  have hB_pos : 0 < Real.sqrt (1 + Real.cos α) := Real.sqrt_pos.mpr (by linarith)
  have hB_lt_A : Real.sqrt (1 + Real.cos α) < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hden_pos : 0 < Real.sqrt 2 - Real.sqrt (1 + Real.cos α) := sub_pos.mpr hB_lt_A
  rw [prolateDecayRate_def]
  refine Real.log_pos ?_
  rw [one_lt_div hden_pos]
  linarith

/-- Hyperbolic cosine identity `cosh (prolateDecayRate α) = (3 + cos α) / (1 - cos α)` for
`0 < α < π`. -/
theorem cosh_prolateDecayRate {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi) :
    Real.cosh (prolateDecayRate α) = (3 + Real.cos α) / (1 - Real.cos α) := by
  have hc1 : Real.cos α < 1 := cos_lt_one_of_Ioo hα₀ hαπ
  have hc2 : -1 < Real.cos α := neg_one_lt_cos_of_Ioo hα₀ hαπ
  set A : ℝ := Real.sqrt 2
  set B : ℝ := Real.sqrt (1 + Real.cos α)
  have hA2 : A ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hB2 : B ^ 2 = 1 + Real.cos α := Real.sq_sqrt (by linarith)
  have hB_lt_A : B < A := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hsub_pos : 0 < A - B := sub_pos.mpr hB_lt_A
  have hadd_pos : 0 < A + B := by linarith [Real.sqrt_nonneg (1 + Real.cos α)]
  have hratio_pos : 0 < (A + B) / (A - B) := div_pos hadd_pos hsub_pos
  have hexp : Real.exp (prolateDecayRate α) = (A + B) / (A - B) :=
    Real.exp_log hratio_pos
  have hexp_neg : Real.exp (-prolateDecayRate α) = (A - B) / (A + B) := by
    rw [Real.exp_neg, hexp, inv_div]
  rw [Real.cosh_eq, hexp, hexp_neg]
  have h1c_ne : 1 - Real.cos α ≠ 0 := by linarith
  field_simp [hsub_pos.ne', hadd_pos.ne', h1c_ne]
  nlinarith [hA2, hB2, show (A - B) * (A + B) = 1 - Real.cos α by
    calc (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
      _ = 1 - Real.cos α := by rw [hA2, hB2]; ring]

private lemma cos_mul_circleFourierMode (m : ℤ) (θ : ℝ) :
    (Real.cos θ : ℂ) * circleFourierMode m θ =
      ((1 / 2 : ℝ) : ℂ) * circleFourierMode (m + 1) θ +
        ((1 / 2 : ℝ) : ℂ) * circleFourierMode (m - 1) θ := by
  have hcos : (Real.cos θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) / 2 := by
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      simpa using Complex.exp_mul_I (θ : ℂ)
    have h2 : Complex.exp (-(θ : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      have h2' : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
          (Real.cos (-θ) : ℂ) + (Real.sin (-θ) : ℂ) * Complex.I := by
        simpa using Complex.exp_mul_I ((-θ : ℝ) : ℂ)
      simpa [Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using h2'
    rw [h1, h2]
    ring
  rw [hcos, circleFourierMode_def, circleFourierMode_def, circleFourierMode_def]
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (-(θ : ℂ) * Complex.I) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  set c : ℂ := ↑((Real.sqrt (2 * Real.pi))⁻¹ : ℝ)
  calc (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) / 2 *
        (c * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
      = ((1 / 2 : ℝ) : ℂ) * (c *
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) +
        ((1 / 2 : ℝ) : ℂ) * (c *
          (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) := by
          push_cast
          ring
    _ = ((1 / 2 : ℝ) : ℂ) * (c * Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ))) +
        ((1 / 2 : ℝ) : ℂ) * (c * Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * (θ : ℂ))) := by
          rw [h1, h2]

private lemma cos_pow_eq_sum_circleFourierMode (k : ℕ) :
    ∃ a : ℤ → ℝ, ∀ θ : ℝ,
      ((Real.cos θ : ℂ) ^ k) =
        ∑ m ∈ Finset.Icc (-(k : ℤ)) k, (a m : ℂ) * circleFourierMode m θ := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ Real.sqrt (2 * Real.pi), fun θ ↦ ?_⟩
    have hpos : 0 < 2 * Real.pi := by positivity
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
      circleFourierMode_zero, pow_zero]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hpos), Complex.ofReal_one]
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    let s : Finset ℤ := Finset.Icc (-(k : ℤ)) k
    let s' : Finset ℤ := Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ)
    let a' : ℤ → ℝ := fun n ↦
      (1 / 2 : ℝ) * (if n - 1 ∈ s then a (n - 1) else 0) +
        (1 / 2 : ℝ) * (if n + 1 ∈ s then a (n + 1) else 0)
    refine ⟨a', fun θ ↦ ?_⟩
    rw [pow_succ', ha θ, Finset.mul_sum]
    have hterm : ∀ m ∈ s,
        (Real.cos θ : ℂ) * ((a m : ℂ) * circleFourierMode m θ) =
          (((1 / 2 : ℝ) * a m : ℝ) : ℂ) * circleFourierMode (m + 1) θ +
            (((1 / 2 : ℝ) * a m : ℝ) : ℂ) * circleFourierMode (m - 1) θ := fun m _ ↦ by
      rw [show (Real.cos θ : ℂ) * ((a m : ℂ) * circleFourierMode m θ) =
          (a m : ℂ) * ((Real.cos θ : ℂ) * circleFourierMode m θ) by ring,
        cos_mul_circleFourierMode]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hplus : ∑ m ∈ s, (((1 / 2 : ℝ) * a m : ℝ) : ℂ) * circleFourierMode (m + 1) θ =
        ∑ n ∈ s', (((1 / 2 : ℝ) * (if n - 1 ∈ s then a (n - 1) else 0) : ℝ) : ℂ) *
          circleFourierMode n θ := by
      have hsub : s.image (fun m : ℤ ↦ m + 1) ⊆ s' := by
        intro n hn
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        simp only [s, s', Finset.mem_Icc] at hm ⊢
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp [hm]
      · intro n _ hn
        have hn1 : n - 1 ∉ s := fun h ↦ hn (Finset.mem_image.mpr ⟨n - 1, h, by omega⟩)
        simp [hn1]
    have hminus : ∑ m ∈ s, (((1 / 2 : ℝ) * a m : ℝ) : ℂ) * circleFourierMode (m - 1) θ =
        ∑ n ∈ s', (((1 / 2 : ℝ) * (if n + 1 ∈ s then a (n + 1) else 0) : ℝ) : ℂ) *
          circleFourierMode n θ := by
      have hsub : s.image (fun m : ℤ ↦ m - 1) ⊆ s' := by
        intro n hn
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        simp only [s, s', Finset.mem_Icc] at hm ⊢
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp [hm]
      · intro n _ hn
        have hn1 : n + 1 ∉ s := fun h ↦ hn (Finset.mem_image.mpr ⟨n + 1, h, by omega⟩)
        simp [hn1]
    rw [hplus, hminus, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [a']
    push_cast
    ring

private lemma poly_cos_eq_sum_circleFourierMode (J : ℕ) (P : ℝ[X]) (hdeg : P.natDegree ≤ J) :
    ∃ v : Fin (2 * J + 1) → ℝ, ∀ θ : ℝ,
      ((P.eval (Real.cos θ) : ℝ) : ℂ) =
        ∑ i : Fin (2 * J + 1), (v i : ℂ) * circleFourierMode (Equiv.intCenteredVal J i) θ := by
  choose a ha using cos_pow_eq_sum_circleFourierMode
  let S : Finset ℤ := Finset.Icc (-(J : ℤ)) J
  let b : ℤ → ℝ := fun m ↦
    ∑ k ∈ Finset.range (J + 1), P.coeff k * (if m ∈ Finset.Icc (-(k : ℤ)) k then a k m else 0)
  refine ⟨fun i ↦ b (Equiv.intCenteredVal J i), fun θ ↦ ?_⟩
  have heval : ((P.eval (Real.cos θ) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (J + 1), (P.coeff k : ℂ) * ((Real.cos θ : ℂ) ^ k) := by
    have hpoly : P.eval (Real.cos θ) =
        Polynomial.evalRingHom (Real.cos θ)
          (∑ k ∈ Finset.range (J + 1), Polynomial.monomial k (P.coeff k)) := by
      rw [← Polynomial.as_sum_range' P (J + 1) (Nat.lt_succ_of_le hdeg)]
      rfl
    rw [hpoly, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.evalRingHom]
  rw [heval]
  have hinner : ∀ k ∈ Finset.range (J + 1),
      (P.coeff k : ℂ) * ((Real.cos θ : ℂ) ^ k) =
        ∑ m ∈ S,
          ((P.coeff k * (if m ∈ Finset.Icc (-(k : ℤ)) k then a k m else 0) : ℝ) : ℂ) *
            circleFourierMode m θ := fun k hk ↦ by
    have hkJ : k ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : Finset.Icc (-(k : ℤ)) k ⊆ S := by
      intro m hm
      simp only [S, Finset.mem_Icc] at hm ⊢
      omega
    rw [ha k θ, Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [hm, ↓reduceIte]
      push_cast
      ring
    · intro m _ hm
      simp [hm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hS_sum :
      ∑ m ∈ S, (b m : ℂ) * circleFourierMode m θ =
        ∑ i : Fin (2 * J + 1),
          (b (Equiv.intCenteredVal J i) : ℂ) * circleFourierMode (Equiv.intCenteredVal J i) θ := by
    have hfin : (Finset.univ : Finset (Set.Icc (-(J : ℤ)) J)).map
        ⟨Subtype.val, Subtype.val_injective⟩ = S := by
      ext m
      simp [S]
    simp_rw [← Equiv.coe_intCentered J]
    rw [_root_.Equiv.sum_comp (Equiv.intCentered J)
      (fun x : Set.Icc (-(J : ℤ)) J ↦ (b (x : ℤ) : ℂ) * circleFourierMode (x : ℤ) θ),
      ← hfin, Finset.sum_map]
    rfl
  rw [← hS_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [b]
  push_cast
  rw [Finset.sum_mul]

private lemma exists_chebyshev_trig_poly (α : ℝ) (J : ℕ) :
    ∃ v : Fin (2 * J + 1) → ℝ, ∀ θ : ℝ,
      (((Polynomial.Chebyshev.T ℝ J).eval
          ((2 * Real.cos θ - (1 + Real.cos α)) / (1 - Real.cos α)) : ℝ) : ℂ) =
        ∑ i : Fin (2 * J + 1),
          (v i : ℂ) * circleFourierMode (Equiv.intCenteredVal J i) θ := by
  let L : ℝ[X] :=
    Polynomial.C (2 / (1 - Real.cos α)) * Polynomial.X -
      Polynomial.C ((1 + Real.cos α) / (1 - Real.cos α))
  let P : ℝ[X] := (Polynomial.Chebyshev.T ℝ J).comp L
  have hdegL : L.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · calc (Polynomial.C (2 / (1 - Real.cos α)) * Polynomial.X).natDegree
          ≤ (Polynomial.C (2 / (1 - Real.cos α))).natDegree + Polynomial.X.natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := add_le_add (by simp) Polynomial.natDegree_X_le
        _ = 1 := zero_add 1
    · simp
  have hdegP : P.natDegree ≤ J := by
    calc P.natDegree ≤ (Polynomial.Chebyshev.T ℝ J).natDegree * L.natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ J * 1 := by
          rw [Polynomial.Chebyshev.natDegree_T]
          simp only [Int.natAbs_natCast]
          exact Nat.mul_le_mul_left J hdegL
      _ = J := Nat.mul_one J
  obtain ⟨v, hv⟩ := poly_cos_eq_sum_circleFourierMode J P hdegP
  refine ⟨v, fun θ ↦ ?_⟩
  have heval : P.eval (Real.cos θ) =
      (Polynomial.Chebyshev.T ℝ J).eval
        ((2 * Real.cos θ - (1 + Real.cos α)) / (1 - Real.cos α)) := by
    simp only [P, L, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    congr 1
    ring
  rw [← heval]
  exact hv θ

private lemma prolateEig_last_mul_dotProduct_le (α : ℝ) (J : ℕ) (v : Fin (2 * J + 1) → ℝ) :
    prolateEig α J (Fin.last (2 * J)) * (star v ⬝ᵥ v) ≤
      star v ⬝ᵥ (prolate α J *ᵥ v) := by
  let c : Fin (2 * J + 1) → ℝ := fun m ↦ ⇑(prolateEigVec α J m) ⬝ᵥ v
  have hv_eq : v = ∑ m : Fin (2 * J + 1), c m • ⇑(prolateEigVec α J m) :=
    vec_eq_sum_eigVec α J v
  have hstar : star v = v := star_trivial v
  rw [hstar]
  have hvv : v ⬝ᵥ v = ∑ m : Fin (2 * J + 1), c m ^ 2 := by
    conv_lhs => rw [hv_eq]
    exact dotProduct_self_sum_eigVec α J c
  have hPv : prolate α J *ᵥ v =
      ∑ m : Fin (2 * J + 1), (c m * prolateEig α J m) • ⇑(prolateEigVec α J m) := by
    conv_lhs => rw [hv_eq]
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mulVec_smul, prolate_mulVec_prolateEigVec, smul_smul]
  have hvPv : v ⬝ᵥ (prolate α J *ᵥ v) =
      ∑ m : Fin (2 * J + 1), prolateEig α J m * c m ^ 2 := by
    calc v ⬝ᵥ (prolate α J *ᵥ v)
        = (∑ m : Fin (2 * J + 1), c m • ⇑(prolateEigVec α J m)) ⬝ᵥ
            (∑ m : Fin (2 * J + 1), (c m * prolateEig α J m) • ⇑(prolateEigVec α J m)) := by
          rw [← hv_eq, ← hPv]
      _ = ∑ m : Fin (2 * J + 1), prolateEig α J m * c m ^ 2 := by
          simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
            dotProduct_prolateEigVec, smul_eq_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
  rw [hvv, hvPv, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (prolateEig_antitone α J (Fin.le_last m)) (sq_nonneg (c m))

private lemma chebyshev_abs_le_one_of_Icc {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (J : ℕ) :
    |(Polynomial.Chebyshev.T ℝ J).eval x| ≤ 1 := by
  let φ : ℝ := Real.arccos x
  have hcos : Real.cos φ = x := Real.cos_arccos hx1 hx2
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

private lemma half_exp_sub_mul_le_cosh_sub {γ s : ℝ} (hs0 : 0 ≤ s) (hsγ : s ≤ γ / 2) :
    (Real.exp (γ / 2) - Real.exp (-γ)) * s / 2 ≤ Real.cosh γ - Real.cosh (γ - s) := by
  have hexp_s : s ≤ Real.exp s - 1 := by
    have h1 := Real.add_one_le_exp s
    linarith
  have hexp_diff : Real.exp (γ / 2) - Real.exp (-γ) ≤ Real.exp (γ - s) - Real.exp (-γ) :=
    sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) _
  have hnonneg : 0 ≤ Real.exp (γ / 2) - Real.exp (-γ) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have hid : Real.cosh γ - Real.cosh (γ - s) =
      (Real.exp (γ - s) - Real.exp (-γ)) * (Real.exp s - 1) / 2 := by
    have h1 : Real.exp (γ - s) * Real.exp s = Real.exp γ := by
      rw [← Real.exp_add]
      ring_nf
    have h2 : Real.exp (-γ) * Real.exp s = Real.exp (-(γ - s)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [Real.cosh_eq, Real.cosh_eq]
    linear_combination (-h1 + h2) / 2
  rw [hid]
  have hmul : (Real.exp (γ / 2) - Real.exp (-γ)) * s ≤
      (Real.exp (γ - s) - Real.exp (-γ)) * (Real.exp s - 1) :=
    mul_le_mul hexp_diff hexp_s hs0 (hnonneg.trans hexp_diff)
  linarith

/-- Explicit exponential upper bound on the smallest eigenvalue `prolateEig α J (Fin.last (2 * J))`
of `PaperLib.Matrix.prolate α J` for `0 < α < π` and `1 ≤ J`, derived from Chebyshev extremal
polynomial approximation on `[-α, α]`. -/
theorem prolateEig_last_le_exp_decay {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    {J : ℕ} (hJ : 1 ≤ J) :
    let γ : ℝ := prolateDecayRate α
    let c : ℝ := (Real.exp (γ / 2) - Real.exp (-γ)) / 2
    let δ : ℝ :=
      Real.sqrt ((1 - Real.cos α) * c * min (γ / 2) (1 / (2 * (J : ℝ))))
    prolateEig α J (Fin.last (2 * J)) ≤
      (8 * α * Real.exp 1 / δ) * Real.exp (-2 * (J : ℝ) * γ) := by
  intro γ c δ
  have hc1 : Real.cos α < 1 := cos_lt_one_of_Ioo hα₀ hαπ
  have hc2 : -1 < Real.cos α := neg_one_lt_cos_of_Ioo hα₀ hαπ
  have h1c_pos : 0 < 1 - Real.cos α := sub_pos.mpr hc1
  have hγ_pos : 0 < γ := prolateDecayRate_pos hα₀ hαπ
  have hc_pos : 0 < c := by
    have hlt : Real.exp (-γ) < Real.exp (γ / 2) := Real.exp_lt_exp.mpr (by linarith)
    dsimp [c]
    linarith
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJ_ge_one : (1 : ℝ) ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ
  set s : ℝ := min (γ / 2) (1 / (2 * (J : ℝ)))
  have hs_pos : 0 < s := lt_min (by linarith) (by positivity)
  have hs_le_γ : s ≤ γ / 2 := min_le_left _ _
  have hs_le_halfJ : s ≤ 1 / (2 * (J : ℝ)) := min_le_right _ _
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = (1 - Real.cos α) * c * s := Real.sq_sqrt (by positivity)
  have hδ_lt_pi : δ < Real.pi := by
    have hprod : (1 - Real.cos α) * Real.exp γ < 8 := by
      set A : ℝ := Real.sqrt 2
      set B : ℝ := Real.sqrt (1 + Real.cos α)
      have hA2 : A ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hB2 : B ^ 2 = 1 + Real.cos α := Real.sq_sqrt (by linarith)
      have hB_lt_A : B < A := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      have hsub_pos : 0 < A - B := sub_pos.mpr hB_lt_A
      have hadd_pos : 0 < A + B := by linarith [Real.sqrt_nonneg (1 + Real.cos α)]
      have hexp : Real.exp γ = (A + B) / (A - B) :=
        Real.exp_log (div_pos hadd_pos hsub_pos)
      have hdiff_sq : (A - B) * (A + B) = 1 - Real.cos α := by
        calc (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
          _ = 1 - Real.cos α := by rw [hA2, hB2]; ring
      have heq : (1 - Real.cos α) * Real.exp γ = (A + B) ^ 2 := by
        rw [← hdiff_sq, hexp]
        field_simp [hsub_pos.ne']
      rw [heq]
      nlinarith [hA2, hadd_pos, show A + B < 2 * A by linarith]
    have hc_le : c ≤ Real.exp γ / 2 := by
      have hlt : Real.exp (γ / 2) ≤ Real.exp γ := Real.exp_le_exp.mpr (by linarith)
      have hneg_pos : 0 < Real.exp (-γ) := Real.exp_pos _
      dsimp [c]
      linarith
    have hs_le_half : s ≤ 1 / 2 := hs_le_halfJ.trans (by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith)
    have h1c_c : (1 - Real.cos α) * c ≤ 4 := by
      have hm := mul_le_mul_of_nonneg_left hc_le h1c_pos.le
      linarith
    have hδ_le_two : δ ^ 2 ≤ 2 := by
      have hm := mul_le_mul_of_nonneg_left hs_le_half (mul_nonneg h1c_pos.le hc_pos.le)
      linarith
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith [hδ_le_two, hpi2]
  let w : ℝ → ℝ := fun θ ↦ (2 * Real.cos θ - (1 + Real.cos α)) / (1 - Real.cos α)
  let P : ℝ → ℝ := fun θ ↦ (Polynomial.Chebyshev.T ℝ J).eval (w θ)
  have hP_cont : Continuous P :=
    (Polynomial.continuous (Polynomial.Chebyshev.T ℝ J)).comp
      (((continuous_const.mul Real.continuous_cos).sub continuous_const).div_const _)
  obtain ⟨v, hv⟩ := exists_chebyshev_trig_poly α J
  have hquad_alpha : star v ⬝ᵥ (prolate α J *ᵥ v) = ∫ θ in (-α)..α, P θ ^ 2 := by
    rw [dotProduct_mulVec_prolate α J v]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← hv θ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hquad_pi : star v ⬝ᵥ v = ∫ θ in (-Real.pi)..Real.pi, P θ ^ 2 := by
    rw [dotProduct_mulVec_prolate_pi J v]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← hv θ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hint_alpha : ∫ θ in (-α)..α, P θ ^ 2 ≤ 2 * α := by
    have hle : ∀ θ ∈ Set.Icc (-α) α, P θ ^ 2 ≤ (1 : ℝ) := fun θ hθ ↦ by
      have habsθ : |θ| ≤ α := abs_le.mpr hθ
      have hcos_ge : Real.cos α ≤ Real.cos θ := by
        rw [← Real.cos_abs θ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hαπ.le habsθ
      have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
      have hw1 : -1 ≤ w θ := by
        rw [le_div_iff₀ h1c_pos]
        linarith
      have hw2 : w θ ≤ 1 := by
        rw [div_le_iff₀ h1c_pos]
        linarith
      have hP_abs : |P θ| ≤ 1 := chebyshev_abs_le_one_of_Icc hw1 hw2 J
      calc P θ ^ 2 = |P θ| ^ 2 := (sq_abs _).symm
        _ ≤ 1 ^ 2 := sq_le_sq.mpr (by rwa [abs_abs, abs_one])
        _ = 1 := one_pow 2
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      ((hP_cont.pow 2).intervalIntegrable (-α) α)
      (intervalIntegrable_const (μ := volume)) hle
    simpa [two_mul] using hmono
  set L : ℝ := (Real.exp (-1) / 4) * Real.exp (2 * (J : ℝ) * γ)
  have hL_pos : 0 < L := by positivity
  have hint_pi : δ * L ≤ ∫ θ in (-Real.pi)..Real.pi, P θ ^ 2 := by
    have hsub1 : ∫ θ in (Real.pi - δ)..Real.pi, P θ ^ 2 ≤
        ∫ θ in (-Real.pi)..Real.pi, P θ ^ 2 :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((hP_cont.pow 2).intervalIntegrable (-Real.pi) Real.pi)
    have hsub2 : δ * L ≤ ∫ θ in (Real.pi - δ)..Real.pi, P θ ^ 2 := by
      have hpt : ∀ θ ∈ Set.Icc (Real.pi - δ) Real.pi, L ≤ P θ ^ 2 := fun θ hθ ↦ by
        set t : ℝ := Real.pi - θ
        have ht0 : 0 ≤ t := by linarith [hθ.2]
        have htδ : t ≤ δ := by linarith [hθ.1]
        have hθ_eq : θ = Real.pi - t := by ring
        have h1_sub_cos : 1 - Real.cos t ≤ t ^ 2 / 2 := by
          have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
          have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
            rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
            exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
          have hcos2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
            simpa [two_mul] using Real.cos_two_mul (t / 2)
          have hpyth := Real.cos_sq_add_sin_sq (t / 2)
          linarith
        have hw_neg : Real.cosh (γ - s) ≤ -w θ := by
          have hw_expr : -w θ =
              Real.cosh γ - 2 * (1 - Real.cos t) / (1 - Real.cos α) := by
            have hcosh : Real.cosh γ = (3 + Real.cos α) / (1 - Real.cos α) :=
              cosh_prolateDecayRate hα₀ hαπ
            rw [hcosh]
            simp only [w, hθ_eq, Real.cos_pi_sub]
            field_simp [h1c_pos.ne']
            ring
          have ht_bound : 2 * (1 - Real.cos t) / (1 - Real.cos α) ≤ c * s := by
            have ht_sq : t ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ ht0 htδ 2
            rw [div_le_iff₀ h1c_pos]
            nlinarith [hδ_sq, h1_sub_cos, h1c_pos]
          have hcosh_sub : c * s ≤ Real.cosh γ - Real.cosh (γ - s) := by
            simpa [c, div_mul_eq_mul_div] using half_exp_sub_mul_le_cosh_sub hs_pos.le hs_le_γ
          have hstep1 : Real.cosh (γ - s) ≤ Real.cosh γ - c * s :=
            le_sub_iff_add_le.mpr (by linarith)
          have hstep2 : Real.cosh γ - c * s ≤ -w θ := by
            rw [hw_expr]
            exact sub_le_sub_left ht_bound _
          exact hstep1.trans hstep2
        have hexists_η : ∃ η ∈ Set.Ici (γ - s), Real.cosh η = -w θ := by
          have hlim : Filter.Tendsto Real.cosh Filter.atTop Filter.atTop := by
            refine Filter.tendsto_atTop_mono (fun u ↦ ?_)
              (Filter.Tendsto.atTop_div_const zero_lt_two Real.tendsto_exp_atTop)
            rw [Real.cosh_eq]
            linarith [Real.exp_pos (-u)]
          exact intermediate_value_Ici Real.continuous_cosh.continuousOn hlim hw_neg
        obtain ⟨η, hη_ge, hη_eq⟩ := hexists_η
        have hη_nonneg : 0 ≤ η := by linarith [hη_ge.out]
        have hw_eq : w θ = -Real.cosh η := by linarith
        have hP_eval : |P θ| = Real.cosh ((J : ℝ) * η) := by
          simp only [P, hw_eq, Polynomial.Chebyshev.T_eval_neg, Polynomial.Chebyshev.T_real_cosh,
            abs_mul, abs_of_pos (Real.cosh_pos _)]
          have hneg1 : |((J : ℤ).negOnePow : ℝ)| = 1 := by
            simp [Int.negOnePow_def]
          rw [hneg1, one_mul]
          norm_cast
        have hcosh_ge : (Real.exp (-1 / 2) / 2) * Real.exp ((J : ℝ) * γ) ≤
            Real.cosh ((J : ℝ) * η) := by
          have hJη : (J : ℝ) * γ - 1 / 2 ≤ (J : ℝ) * η := by
            have h1 : (J : ℝ) * (γ - s) ≤ (J : ℝ) * η :=
              mul_le_mul_of_nonneg_left hη_ge.out hJ_pos.le
            have h2 : (J : ℝ) * s ≤ 1 / 2 := by
              rw [le_div_iff₀ (by positivity)] at hs_le_halfJ
              linarith
            linarith
          have hexp_ge : Real.exp ((J : ℝ) * γ - 1 / 2) ≤ Real.exp ((J : ℝ) * η) :=
            Real.exp_le_exp.mpr hJη
          have hexp_split : Real.exp ((J : ℝ) * γ - 1 / 2) =
              Real.exp (-1 / 2) * Real.exp ((J : ℝ) * γ) := by
            rw [sub_eq_add_neg, add_comm, Real.exp_add]
            congr 1
            ring_nf
          rw [Real.cosh_eq]
          have hneg_pos : 0 < Real.exp (-((J : ℝ) * η)) := Real.exp_pos _
          linarith
        calc L = ((Real.exp (-1 / 2) / 2) * Real.exp ((J : ℝ) * γ)) ^ 2 := by
              simp only [L]
              have hexp1 : Real.exp (-1 / 2) * Real.exp (-1 / 2) = Real.exp (-1) := by
                rw [← Real.exp_add]
                ring_nf
              have hexp2 : Real.exp ((J : ℝ) * γ) * Real.exp ((J : ℝ) * γ) =
                  Real.exp (2 * (J : ℝ) * γ) := by
                rw [← Real.exp_add]
                ring_nf
              calc (Real.exp (-1) / 4) * Real.exp (2 * (J : ℝ) * γ)
                  = ((Real.exp (-1 / 2) * Real.exp (-1 / 2)) / 4) *
                      (Real.exp ((J : ℝ) * γ) * Real.exp ((J : ℝ) * γ)) := by rw [hexp1, hexp2]
                _ = ((Real.exp (-1 / 2) / 2) * Real.exp ((J : ℝ) * γ)) ^ 2 := by ring
          _ ≤ Real.cosh ((J : ℝ) * η) ^ 2 := pow_le_pow_left₀ (by positivity) hcosh_ge 2
          _ = |P θ| ^ 2 := by rw [hP_eval]
          _ = P θ ^ 2 := sq_abs _
      have hmono := intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_const (μ := volume))
        ((hP_cont.pow 2).intervalIntegrable (Real.pi - δ) Real.pi) hpt
      simpa using hmono
    exact hsub2.trans hsub1
  have hray := prolateEig_last_mul_dotProduct_le α J v
  rw [hquad_alpha, hquad_pi] at hray
  have hσ_nonneg : 0 ≤ prolateEig α J (Fin.last (2 * J)) :=
    (prolateEig_pos hα₀ J (Fin.last (2 * J))).le
  have hprod_le : prolateEig α J (Fin.last (2 * J)) * (δ * L) ≤ 2 * α := by
    calc prolateEig α J (Fin.last (2 * J)) * (δ * L)
        ≤ prolateEig α J (Fin.last (2 * J)) * ∫ θ in (-Real.pi)..Real.pi, P θ ^ 2 :=
            mul_le_mul_of_nonneg_left hint_pi hσ_nonneg
      _ ≤ ∫ θ in (-α)..α, P θ ^ 2 := hray
      _ ≤ 2 * α := hint_alpha
  have hδL_pos : 0 < δ * L := mul_pos hδ_pos hL_pos
  have hdiv_le : prolateEig α J (Fin.last (2 * J)) ≤ 2 * α / (δ * L) :=
    (le_div_iff₀ hδL_pos).mpr hprod_le
  have hexp_inv : (Real.exp (2 * (J : ℝ) * γ))⁻¹ = Real.exp (-2 * (J : ℝ) * γ) := by
    rw [← Real.exp_neg]
    ring_nf
  have hexp1_inv : (Real.exp (-1))⁻¹ = Real.exp 1 := by
    rw [← Real.exp_neg]
    ring_nf
  calc prolateEig α J (Fin.last (2 * J))
      ≤ 2 * α / (δ * L) := hdiv_le
    _ = (8 * α * Real.exp 1 / δ) * Real.exp (-2 * (J : ℝ) * γ) := by
        simp only [L, ← hexp_inv, ← hexp1_inv]
        field_simp [hδ_pos.ne', (Real.exp_pos (-1)).ne', (Real.exp_pos (2 * (J : ℝ) * γ)).ne']
        ring

/-- `J`-uniform exponential decay bound: for `0 < α < π`, there exists `C > 0` such that
`prolateEig α J (Fin.last (2 * J)) ≤ C * √J * exp (-2 * J * prolateDecayRate α)` for all
`1 ≤ J`. -/
theorem exists_pos_prolateEig_last_le_exp_decay {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : ℕ}, 1 ≤ J →
      prolateEig α J (Fin.last (2 * J)) ≤
        C * Real.sqrt J * Real.exp (-2 * (J : ℝ) * prolateDecayRate α) := by
  set γ : ℝ := prolateDecayRate α
  have hγ_pos : 0 < γ := prolateDecayRate_pos hα₀ hαπ
  have h1c_pos : 0 < 1 - Real.cos α := sub_pos.mpr (cos_lt_one_of_Ioo hα₀ hαπ)
  set c : ℝ := (Real.exp (γ / 2) - Real.exp (-γ)) / 2
  have hc_pos : 0 < c := by
    have hlt : Real.exp (-γ) < Real.exp (γ / 2) := Real.exp_lt_exp.mpr (by linarith)
    dsimp [c]
    linarith
  set c₀ : ℝ := Real.sqrt ((1 - Real.cos α) * c * min (γ / 2) (1 / 2))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨8 * α * Real.exp 1 / c₀, by positivity, fun {J} hJ ↦ ?_⟩
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJ_ge_one : (1 : ℝ) ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ
  set s : ℝ := min (γ / 2) (1 / (2 * (J : ℝ)))
  set δ : ℝ := Real.sqrt ((1 - Real.cos α) * c * s)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hs_ge : min (γ / 2) (1 / 2) / (J : ℝ) ≤ s := by
    refine le_min ?_ ?_
    · exact (div_le_iff₀ hJ_pos).mpr
        ((min_le_left (γ / 2) (1 / 2)).trans (le_mul_of_one_le_right (by linarith) hJ_ge_one))
    · have h1 : min (γ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      rw [div_le_div_iff₀ hJ_pos (by positivity)]
      nlinarith
  have hδ_ge : c₀ / Real.sqrt J ≤ δ := by
    rw [← Real.sqrt_div (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc (1 - Real.cos α) * c * min (γ / 2) (1 / 2) / (J : ℝ)
        = (1 - Real.cos α) * c * (min (γ / 2) (1 / 2) / (J : ℝ)) := by ring
      _ ≤ (1 - Real.cos α) * c * s := by gcongr
  have hpref : 8 * α * Real.exp 1 / δ ≤ (8 * α * Real.exp 1 / c₀) * Real.sqrt J := by
    have hsqrtJ_pos : 0 < Real.sqrt J := Real.sqrt_pos.mpr hJ_pos
    rw [div_le_iff₀ hδ_pos]
    calc 8 * α * Real.exp 1
        = (8 * α * Real.exp 1 / c₀) * Real.sqrt J * (c₀ / Real.sqrt J) := by
            field_simp [hc₀_pos.ne', hsqrtJ_pos.ne']
      _ ≤ (8 * α * Real.exp 1 / c₀) * Real.sqrt J * δ :=
            mul_le_mul_of_nonneg_left hδ_ge (by positivity)
  calc prolateEig α J (Fin.last (2 * J))
      ≤ (8 * α * Real.exp 1 / δ) * Real.exp (-2 * (J : ℝ) * γ) :=
          prolateEig_last_le_exp_decay hα₀ hαπ hJ
    _ ≤ (8 * α * Real.exp 1 / c₀) * Real.sqrt J * Real.exp (-2 * (J : ℝ) * γ) :=
          mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le

/-- Spectral condition number lower bound `1 ≤ prolateEig α J 0 / prolateEig α J (Fin.last (2 * J))`
for `0 < α`. -/
theorem one_le_prolateEig_zero_div_last {α : ℝ} (hα₀ : 0 < α) (J : ℕ) :
    1 ≤ prolateEig α J 0 / prolateEig α J (Fin.last (2 * J)) := by
  rw [one_le_div (prolateEig_pos hα₀ J (Fin.last (2 * J)))]
  exact prolateEig_antitone α J (Fin.zero_le _)

/-- Exponential growth of the spectral condition number
`prolateEig α J 0 / prolateEig α J (Fin.last (2 * J))` for `0 < α < π`: there exists `c > 0`
such that `(c / √J) * exp (2 * J * prolateDecayRate α) ≤ σ_{-J}(α) / σ_J(α)` for all `1 ≤ J`. -/
theorem exists_pos_exp_le_prolateEig_zero_div_last {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi) :
    ∃ c : ℝ, 0 < c ∧ ∀ {J : ℕ}, 1 ≤ J →
      (c / Real.sqrt J) * Real.exp (2 * (J : ℝ) * prolateDecayRate α) ≤
        prolateEig α J 0 / prolateEig α J (Fin.last (2 * J)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_prolateEig_last_le_exp_decay hα₀ hαπ
  refine ⟨(α / Real.pi) / C, by positivity, fun {J} hJ ↦ ?_⟩
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtJ_pos : 0 < Real.sqrt J := Real.sqrt_pos.mpr hJ_pos
  have htop : α / Real.pi ≤ prolateEig α J 0 := by
    have hsum : (2 * J + 1 : ℝ) * (α / Real.pi) ≤
        (2 * J + 1 : ℝ) * prolateEig α J 0 := by
      rw [← sum_prolateEig α J]
      calc ∑ i : Fin (2 * J + 1), prolateEig α J i
          ≤ ∑ _ : Fin (2 * J + 1), prolateEig α J 0 :=
              Finset.sum_le_sum fun i _ ↦ prolateEig_antitone α J (Fin.zero_le i)
        _ = (2 * J + 1 : ℝ) * prolateEig α J 0 := by
              simp [Fintype.card_fin]
    exact le_of_mul_le_mul_left hsum (by positivity)
  have hbot_pos : 0 < prolateEig α J (Fin.last (2 * J)) :=
    prolateEig_pos hα₀ J (Fin.last (2 * J))
  have hbot_le : prolateEig α J (Fin.last (2 * J)) ≤
      C * Real.sqrt J * Real.exp (-2 * (J : ℝ) * prolateDecayRate α) := hC hJ
  have hexp_mul : Real.exp (2 * (J : ℝ) * prolateDecayRate α) *
      Real.exp (-2 * (J : ℝ) * prolateDecayRate α) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [le_div_iff₀ hbot_pos]
  calc (α / Real.pi) / C / Real.sqrt J * Real.exp (2 * (J : ℝ) * prolateDecayRate α) *
        prolateEig α J (Fin.last (2 * J))
      ≤ (α / Real.pi) / C / Real.sqrt J * Real.exp (2 * (J : ℝ) * prolateDecayRate α) *
          (C * Real.sqrt J * Real.exp (-2 * (J : ℝ) * prolateDecayRate α)) :=
          mul_le_mul_of_nonneg_left hbot_le (by positivity)
    _ = (α / Real.pi) * (Real.exp (2 * (J : ℝ) * prolateDecayRate α) *
          Real.exp (-2 * (J : ℝ) * prolateDecayRate α)) := by
          field_simp [hC_pos.ne', hsqrtJ_pos.ne']
    _ = α / Real.pi := by rw [hexp_mul, mul_one]
    _ ≤ prolateEig α J 0 := htop

/-! ### Low-dimensional and `α = π / 2` witnesses -/

/-- At `α = π / 2`, `prolateDecayRate (π / 2) = log ((√2 + 1) / (√2 - 1))`. -/
theorem prolateDecayRate_pi_div_two :
    prolateDecayRate (Real.pi / 2) = Real.log ((Real.sqrt 2 + 1) / (Real.sqrt 2 - 1)) := by
  simp [prolateDecayRate_def]

/-- At `J = 0`, `prolateTSVD α 0 1` has single entry `(α / π)⁻¹`. -/
theorem prolateTSVD_zero_dim_apply (α : ℝ) (i j : Fin 1) :
    prolateTSVD α 0 1 i j = (α / Real.pi)⁻¹ := by
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext m
    simp [Subsingleton.elim m 0]
  have hu0 : prolateEigVec α 0 0 0 ^ 2 = 1 := by
    have hdot := dotProduct_prolateEigVec α 0 0 0
    simp only [dotProduct, huniv, Finset.sum_singleton, ↓reduceIte] at hdot
    linarith [sq (prolateEigVec α 0 0 0)]
  have hσ0 : prolateEig α 0 0 = α / Real.pi := by
    have heq := prolateEig_eq_dotProduct α 0 0
    simp only [dotProduct, _root_.Matrix.mulVec, huniv, Finset.sum_singleton,
      prolate_zero_dim_apply] at heq
    calc prolateEig α 0 0 = prolateEigVec α 0 0 0 ^ 2 * (α / Real.pi) := by
          rw [heq]
          ring
      _ = α / Real.pi := by rw [hu0, one_mul]
  simp [prolateTSVD_apply, hσ0, ← sq, hu0]

end PaperLib.Matrix
