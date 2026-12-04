module

public import PaperLib.Geometry.ComplexGeometricAnalysis.SzegoKernel
public import PaperLib.Geometry.Contact.TransversalPoisson
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Signature Szegő Phases, Stationary-Phase Composition Calculus, and Invariant Leading Coefficients

This module develops the local microlocal-analytic calculus underlying Szegő kernel compositions,
Toeplitz commutator symbols, exterior `(0, q)`-form Levi projections, and `G`-invariant leading
coefficients for arbitrary nondegenerate Levi signatures `μ : Fin n → ℝ`:

1. **Arbitrary-Signature Quadratic Szegő Phase (`Complex`)**:
   - `Complex.signatureSzegoPhase` extends `Complex.heisenbergSzegoPhase` to arbitrary nonzero Levi
     eigenvalues `μ : Fin n → ℝ`:
     `φ_-(p, q) = -(p.2 - q.2) + i ∑ |μ j| ‖p.1 j - q.1 j‖²`
     `+ i ∑ μ j (conj (p.1 j) * q.1 j - p.1 j * conj (q.1 j))`.
   - Exact real/imaginary parts, nonnegativity, diagonal vanishing, off-diagonal characterization
     (`Complex.signatureSzegoPhase_eq_zero_iff`), skew-conjugation symmetry, opposite-sign phase
     `Complex.signatureSzegoPhasePos`, bridge to `Complex.heisenbergSzegoPhase` for `∀ j, 0 < μ j`,
     and exact Fréchet derivatives at the diagonal recovering `Complex.contactOneFormAt`.
2. **Szegő Composition Critical-Point Calculus, Hessian Determinant, and Subprincipal Commutator
   (`Complex`)**:
   - Explicit composition critical-point maps `Complex.szegoCompCriticalSpatial` and
     `Complex.szegoCompCriticalPoint`, diagonal fixed point, exact Fréchet derivatives
     (`Complex.hasFDerivAt_szegoCompCriticalSpatial_fst`,
     `Complex.hasFDerivAt_szegoCompCriticalSpatial_snd`), and Wirtinger projections along
     `β(0, u)` and `β(u, 0)`.
   - The `(2n + 2) × (2n + 2)` stationary-phase Hessian `Complex.szegoCompHessian`, its exact
     determinant `Complex.det_szegoCompHessian`, rescaled determinant
     `Complex.det_szegoCompHessian_div_two_pi_I`, and real composition constant
     `Complex.szegoCompLeadingConst` satisfying `Complex.szegoCompLeadingConst_sq` and
     `Complex.szegoCompLeadingConst_mul_volume_mul_szego`.
   - Subprincipal symbol commutator cancellation (`Complex.szegoSubprincipalCoupling` and
     `Complex.szegoSubprincipalCommutator_eq_I_mul_symbolTransversalPoissonBracket`), isolating
     `i * PaperLib.Contact.symbolTransversalPoissonBracket ...` and
     `i * PaperLib.Contact.leviPoissonBracket ...`.
3. **Rank-One Exterior `(0, q)`-Form Orthogonal Projection and Levi Determinant (`Complex`)**:
   - Negative and positive Levi index sets `Complex.negLeviIdx`, `Complex.posLeviIdx`, rank-one
     orthogonal projections `Complex.leviNegRankOneProj` and `Complex.leviPosRankOneProj` on
     `Complex.ExteriorZeroQSpace n q` (idempotence, self-adjointness, unit trace, basis action,
     mutual orthogonality when `q = n_- = n_+ > 0`), and `Complex.abs_det_leviMatrix_eq_prod_abs`.
4. **`G`-Invariant Quadratic Szegő Phase Coercivity and Leading Coefficient Formula (`Complex`)**:
   - Quadratic `G`-invariant phase `Complex.invariantSzegoPhase`, uniform coercivity
     `Complex.exists_im_invariantSzegoPhase_ge`, slice vanishing characterization
     `Complex.invariantSzegoPhase_eq_zero_iff`, and algebraic leading-coefficient identities
     `Complex.invariantSzegoLeadingCoeff_eq` and `Complex.invariantSzegoLeadingCoeff_eigenvalue_eq`.
5. **Nontrivial Positive & Separating Negative Witnesses (`Complex`)**:
   - Concrete indefinite signature `(1, 1)` witness (`n = 2`, `μ = ![1, -2]`) and degenerate-Levi
     separating negative witness (`μ 0 = 0`).

## Main declarations

- `Complex.signatureSzegoPhase`, `Complex.signatureSzegoPhasePos`, `Complex.contactOneFormAt`,
  `Complex.re_signatureSzegoPhase`, `Complex.im_signatureSzegoPhase`,
  `Complex.im_signatureSzegoPhase_nonneg`, `Complex.signatureSzegoPhase_self`,
  `Complex.signatureSzegoPhase_eq_zero_iff`, `Complex.signatureSzegoPhase_swap`,
  `Complex.signatureSzegoPhase_eq_heisenberg_two_smul`,
  `Complex.hasFDerivAt_signatureSzegoPhase_diag`,
  `Complex.hasFDerivAt_signatureSzegoPhase_snd_diag`
- `Complex.szegoCompCriticalSpatial`, `Complex.szegoCompCriticalPoint`,
  `Complex.szegoCompCriticalPoint_diag`, `Complex.hasFDerivAt_szegoCompCriticalSpatial_fst`,
  `Complex.hasFDerivAt_szegoCompCriticalSpatial_snd`, `Complex.szegoCompHessian`,
  `Complex.det_szegoCompHessian`, `Complex.det_szegoCompHessian_div_two_pi_I`,
  `Complex.szegoCompLeadingConst`, `Complex.szegoCompLeadingConst_sq`,
  `Complex.szegoCompLeadingConst_mul_volume_mul_szego`
- `Complex.szegoSubprincipalCoupling`,
  `Complex.szegoSubprincipalCommutator_eq_I_mul_symbolTransversalPoissonBracket`,
  `Complex.szegoSubprincipalCommutator_eq_I_mul_leviPoissonBracket`
- `Complex.negLeviIdx`, `Complex.posLeviIdx`, `Complex.leviNegRankOneProj`,
  `Complex.leviPosRankOneProj`, `Complex.leviNegRankOneProj_comp_self`,
  `Complex.adjoint_leviNegRankOneProj`, `Complex.trace_leviNegRankOneProj`,
  `Complex.abs_det_leviMatrix_eq_prod_abs`
- `Complex.invariantSzegoPhase`, `Complex.exists_im_invariantSzegoPhase_ge`,
  `Complex.invariantSzegoPhase_eq_zero_iff`, `Complex.invariantSzegoLeadingCoeff_eq`,
  `Complex.invariantSzegoLeadingCoeff_eigenvalue_eq`
- `Complex.exists_signatureSzegoPhase_indefinite_witness`,
  `Complex.exists_signatureSzegoPhase_degenerate_counterexample`
-/

public section
noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix BigOperators

namespace Complex

/-! ### 1. Arbitrary-Signature Quadratic Szegő Phase -/

section SignatureSzegoPhase

/-- Arbitrary-signature local quadratic Szegő phase `φ_-(p, q)` on `(ℂⁿ × ℝ) × (ℂⁿ × ℝ)` for
Levi eigenvalues `μ : Fin n → ℝ`:
`φ_-(p, q) = -(p.2 - q.2) + i ∑ |μ j| ‖p.1 j - q.1 j‖²`
`+ i ∑ μ j (conj (p.1 j) * q.1 j - p.1 j * conj (q.1 j))`. -/
def signatureSzegoPhase {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) : ℂ :=
  -((p.2 - q.2 : ℝ) : ℂ) +
    Complex.I * ((∑ j : Fin n, |μ j| * ‖p.1 j - q.1 j‖ ^ 2 : ℝ) : ℂ) +
    Complex.I * ∑ j : Fin n, (μ j : ℂ) * (conj (p.1 j) * q.1 j - p.1 j * conj (q.1 j))

/-- Definitional unfolding of `Complex.signatureSzegoPhase`. -/
theorem signatureSzegoPhase_def {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    signatureSzegoPhase μ p q =
      -((p.2 - q.2 : ℝ) : ℂ) +
        Complex.I * ((∑ j : Fin n, |μ j| * ‖p.1 j - q.1 j‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ∑ j : Fin n, (μ j : ℂ) * (conj (p.1 j) * q.1 j - p.1 j * conj (q.1 j)) := by
  rfl

/-- Opposite-sign quadratic Szegő phase `φ_+(p, q) := -conj (φ_-(p, q))`. -/
def signatureSzegoPhasePos {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) : ℂ :=
  -conj (signatureSzegoPhase μ p q)

/-- Definitional unfolding of `Complex.signatureSzegoPhasePos`. -/
theorem signatureSzegoPhasePos_def {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    signatureSzegoPhasePos μ p q = -conj (signatureSzegoPhase μ p q) := by rfl

private lemma I_mul_conj_mul_sub_eq_ofReal (z w : ℂ) :
    Complex.I * (conj z * w - z * conj w) = ((2 * (z * conj w).im : ℝ) : ℂ) := by
  apply Complex.ext
  · simp; ring
  · simp

private lemma signatureSzegoPhase_eq_re_add_im {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    signatureSzegoPhase μ p q =
      ((-(p.2 - q.2) + 2 * ∑ j : Fin n, μ j * (p.1 j * conj (q.1 j)).im : ℝ) : ℂ) +
        ((∑ j : Fin n, |μ j| * ‖p.1 j - q.1 j‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
  rw [signatureSzegoPhase_def, Finset.mul_sum]
  have hterm :
      ∑ j : Fin n, Complex.I * ((μ j : ℂ) * (conj (p.1 j) * q.1 j - p.1 j * conj (q.1 j))) =
        ((2 * ∑ j : Fin n, μ j * (p.1 j * conj (q.1 j)).im : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : Complex.I * ((μ j : ℂ) * (conj (p.1 j) * q.1 j - p.1 j * conj (q.1 j))) =
        (μ j : ℂ) * (Complex.I * (conj (p.1 j) * q.1 j - p.1 j * conj (q.1 j))) := by ring
    rw [h1, I_mul_conj_mul_sub_eq_ofReal]; push_cast; ring
  rw [hterm]; push_cast; ring

/-- Exact imaginary part of `Complex.signatureSzegoPhase μ p q`. -/
@[simp, grind =]
theorem im_signatureSzegoPhase {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    (signatureSzegoPhase μ p q).im = ∑ j : Fin n, |μ j| * ‖p.1 j - q.1 j‖ ^ 2 := by
  rw [signatureSzegoPhase_eq_re_add_im, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]

/-- Exact real part of `Complex.signatureSzegoPhase μ p q`. -/
@[simp, grind =]
theorem re_signatureSzegoPhase {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    (signatureSzegoPhase μ p q).re =
      -(p.2 - q.2) + 2 * ∑ j : Fin n, μ j * (p.1 j * conj (q.1 j)).im := by
  rw [signatureSzegoPhase_eq_re_add_im, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]

/-- The imaginary part of `Complex.signatureSzegoPhase μ p q` is always nonnegative. -/
theorem im_signatureSzegoPhase_nonneg {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    0 ≤ (signatureSzegoPhase μ p q).im := by
  rw [im_signatureSzegoPhase]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)

/-- `Complex.signatureSzegoPhase` vanishes identically on the diagonal `p = q`. -/
@[simp, grind =]
theorem signatureSzegoPhase_self {n : ℕ} (μ : Fin n → ℝ) (p : (Fin n → ℂ) × ℝ) :
    signatureSzegoPhase μ p p = 0 := by
  apply Complex.ext <;> simp [mul_conj]

/-- Skew-conjugation symmetry of the quadratic Szegő phase: `φ_-(q, p) = -conj (φ_-(p, q))`. -/
theorem signatureSzegoPhase_swap {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    signatureSzegoPhase μ q p = -conj (signatureSzegoPhase μ p q) := by
  apply Complex.ext
  · simp only [re_signatureSzegoPhase, neg_re, conj_re]
    have hsum : ∑ j : Fin n, μ j * (q.1 j * conj (p.1 j)).im =
        -∑ j : Fin n, μ j * (p.1 j * conj (q.1 j)).im := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have him : (q.1 j * conj (p.1 j)).im = -(p.1 j * conj (q.1 j)).im := by simp; ring
      rw [him]; ring
    rw [hsum]; ring
  · simp only [im_signatureSzegoPhase, neg_im, conj_im, neg_neg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev]

/-- The opposite-sign phase satisfies `φ_+(p, q) = φ_-(q, p)`. -/
@[simp, grind =]
theorem signatureSzegoPhasePos_eq_swap {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    signatureSzegoPhasePos μ p q = signatureSzegoPhase μ q p := by
  rw [signatureSzegoPhasePos_def, ← signatureSzegoPhase_swap]

/-- Imaginary part of `signatureSzegoPhasePos` equals that of `signatureSzegoPhase`. -/
@[grind =]
theorem im_signatureSzegoPhasePos {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    (signatureSzegoPhasePos μ p q).im = ∑ j : Fin n, |μ j| * ‖p.1 j - q.1 j‖ ^ 2 := by
  rw [signatureSzegoPhasePos_def, neg_im, conj_im, neg_neg, im_signatureSzegoPhase]

/-- Nonnegativity of `(signatureSzegoPhasePos μ p q).im`. -/
theorem im_signatureSzegoPhasePos_nonneg {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    0 ≤ (signatureSzegoPhasePos μ p q).im := by
  rw [im_signatureSzegoPhasePos]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)

/-- Exact vanishing characterization: when every Levi eigenvalue is nonzero (`∀ j, μ j ≠ 0`),
`signatureSzegoPhase μ p q = 0 ↔ p = q`. -/
theorem signatureSzegoPhase_eq_zero_iff {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, μ j ≠ 0)
    (p q : (Fin n → ℂ) × ℝ) : signatureSzegoPhase μ p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun hpq ↦ hpq ▸ signatureSzegoPhase_self μ p⟩
  have him : ∑ j : Fin n, |μ j| * ‖p.1 j - q.1 j‖ ^ 2 = 0 := by
    simpa using congrArg Complex.im h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (abs_nonneg _) (sq_nonneg ‖p.1 j - q.1 j‖)).mp him
  have hp1 : p.1 = q.1 := funext fun j ↦ sub_eq_zero.mp <| norm_eq_zero.mp <| by
    rcases mul_eq_zero.mp (hall j (Finset.mem_univ j)) with habs | hsq
    · exact False.elim (hμ j (abs_eq_zero.mp habs))
    · exact sq_eq_zero_iff.mp hsq
  have hre : -(p.2 - q.2) + 2 * ∑ j : Fin n, μ j * (p.1 j * conj (q.1 j)).im = 0 := by
    simpa using congrArg Complex.re h0
  have hsum_im : ∑ j : Fin n, μ j * (p.1 j * conj (q.1 j)).im = 0 := by
    rw [hp1]; simp [mul_conj]
  exact Prod.ext hp1 (by linarith)

/-- Exact bridge to `Complex.heisenbergSzegoPhase` in the strictly pseudoconvex regime
`∀ j, 0 < μ j`: `signatureSzegoPhase μ p q = heisenbergSzegoPhase (fun j ↦ 2 * μ j) p q`. -/
theorem signatureSzegoPhase_eq_heisenberg_two_smul {n : ℕ} {μ : Fin n → ℝ}
    (hμ : ∀ j : Fin n, 0 < μ j) (p q : (Fin n → ℂ) × ℝ) :
    signatureSzegoPhase μ p q = heisenbergSzegoPhase (fun j ↦ 2 * μ j) p q := by
  apply Complex.ext
  · simp only [re_signatureSzegoPhase, re_heisenbergSzegoPhase, Finset.mul_sum]
    have hsum : ∑ j : Fin n, 2 * (μ j * (p.1 j * conj (q.1 j)).im) =
        ∑ j : Fin n, 2 * μ j * (p.1 j * conj (q.1 j)).im :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  · simp only [im_signatureSzegoPhase, im_heisenbergSzegoPhase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_of_pos (hμ j)]; ring

/-- The local canonical contact 1-form `ω_0(p)` on `(Fin n → ℂ) × ℝ` associated to Levi eigenvalues
`μ : Fin n → ℝ`: `ω_0(p)(v, s) = s - 2 ∑ j, μ j Im(v j * conj(p.1 j))`. -/
def contactOneFormAt {n : ℕ} (μ : Fin n → ℝ) (p : (Fin n → ℂ) × ℝ) :
    ((Fin n → ℂ) × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℝ -
    ∑ j : Fin n, (2 * μ j) •
      (Complex.imCLM.comp
        (((ContinuousLinearMap.mul ℝ ℂ (conj (p.1 j)))).comp
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℝ))))

/-- Definitional unfolding of `Complex.contactOneFormAt`. -/
theorem contactOneFormAt_def {n : ℕ} (μ : Fin n → ℝ) (p : (Fin n → ℂ) × ℝ) :
    contactOneFormAt μ p =
      ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℝ -
        ∑ j : Fin n, (2 * μ j) •
          (Complex.imCLM.comp
            (((ContinuousLinearMap.mul ℝ ℂ (conj (p.1 j)))).comp
              ((ContinuousLinearMap.proj (R := ℝ) j).comp
                (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℝ)))) := by
  rfl

/-- Evaluation formula for `Complex.contactOneFormAt μ p`. -/
@[simp, grind =]
theorem contactOneFormAt_apply {n : ℕ} (μ : Fin n → ℝ) (p v : (Fin n → ℂ) × ℝ) :
    contactOneFormAt μ p v = v.2 - 2 * ∑ j : Fin n, μ j * (v.1 j * conj (p.1 j)).im := by
  rw [contactOneFormAt_def]
  simp only [sub_apply, ContinuousLinearMap.coe_snd', sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply,
    Complex.imCLM_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (conj (p.1 j)) (v.1 j)]; ring

/-- At the origin `0`, `contactOneFormAt μ 0` reduces to the pure Reeb coframe `dt`. -/
@[grind =]
theorem contactOneFormAt_zero {n : ℕ} (μ : Fin n → ℝ) (v : (Fin n → ℂ) × ℝ) :
    contactOneFormAt μ 0 v = v.2 := by
  simp

private lemma hasFDerivAt_re_signatureSzegoPhase_fst {n : ℕ} (μ : Fin n → ℝ)
    (q p : (Fin n → ℂ) × ℝ) :
    HasFDerivAt (fun x : (Fin n → ℂ) × ℝ ↦ (signatureSzegoPhase μ x q).re)
      (-contactOneFormAt μ q) p := by
  have hfun : (fun x : (Fin n → ℂ) × ℝ ↦ (signatureSzegoPhase μ x q).re) =
      fun x ↦ (-contactOneFormAt μ q) x + q.2 := by
    ext x
    simp only [re_signatureSzegoPhase, FunLike.coe_neg, Pi.neg_apply, contactOneFormAt_apply]
    ring
  rw [hfun]
  simpa using ((-contactOneFormAt μ q).hasFDerivAt).add_const q.2

private lemma hasFDerivAt_im_signatureSzegoPhase_diag {n : ℕ} (μ : Fin n → ℝ)
    (p : (Fin n → ℂ) × ℝ) :
    HasFDerivAt (fun x : (Fin n → ℂ) × ℝ ↦ (signatureSzegoPhase μ x p).im)
      (0 : ((Fin n → ℂ) × ℝ) →L[ℝ] ℝ) p := by
  have hfun : (fun x : (Fin n → ℂ) × ℝ ↦ (signatureSzegoPhase μ x p).im) =
      fun x ↦ ∑ j : Fin n, |μ j| * ‖x.1 j - p.1 j‖ ^ 2 := by
    ext x; exact im_signatureSzegoPhase μ x p
  rw [hfun]
  have hsum : HasFDerivAt (fun x : (Fin n → ℂ) × ℝ ↦ ∑ j : Fin n, |μ j| * ‖x.1 j - p.1 j‖ ^ 2)
      (∑ _j : Fin n, (0 : ((Fin n → ℂ) × ℝ) →L[ℝ] ℝ)) p := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    let proj_j : ((Fin n → ℂ) × ℝ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℝ)
    have hre : HasFDerivAt (fun x : (Fin n → ℂ) × ℝ ↦ (x.1 j - p.1 j).re)
        (Complex.reCLM.comp proj_j) p :=
      Complex.reCLM.hasFDerivAt.comp p (proj_j.hasFDerivAt.sub_const (p.1 j))
    have him : HasFDerivAt (fun x : (Fin n → ℂ) × ℝ ↦ (x.1 j - p.1 j).im)
        (Complex.imCLM.comp proj_j) p :=
      Complex.imCLM.hasFDerivAt.comp p (proj_j.hasFDerivAt.sub_const (p.1 j))
    have hsq_re : HasFDerivAt (fun x : (Fin n → ℂ) × ℝ ↦ (x.1 j - p.1 j).re ^ 2)
        (0 : ((Fin n → ℂ) × ℝ) →L[ℝ] ℝ) p := by
      simpa [sub_self] using hre.pow 2
    have hsq_im : HasFDerivAt (fun x : (Fin n → ℂ) × ℝ ↦ (x.1 j - p.1 j).im ^ 2)
        (0 : ((Fin n → ℂ) × ℝ) →L[ℝ] ℝ) p := by
      simpa [sub_self] using him.pow 2
    have hnorm : (fun x : (Fin n → ℂ) × ℝ ↦ |μ j| * ‖x.1 j - p.1 j‖ ^ 2) =
        fun x ↦ |μ j| * ((x.1 j - p.1 j).re ^ 2 + (x.1 j - p.1 j).im ^ 2) := by
      ext x; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm]
    simpa using (hsq_re.add hsq_im).const_mul |μ j|
  simpa using hsum

/-- Exact diagonal first-variable Fréchet derivative of the quadratic Szegő phase:
`d_x φ_-(x, y)|_{x = y = p} = -ω_0(p)`. -/
theorem hasFDerivAt_signatureSzegoPhase_diag {n : ℕ} (μ : Fin n → ℝ) (p : (Fin n → ℂ) × ℝ) :
    HasFDerivAt (fun x : (Fin n → ℂ) × ℝ ↦ signatureSzegoPhase μ x p)
      (Complex.ofRealCLM.comp (-contactOneFormAt μ p)) p := by
  have hre := hasFDerivAt_re_signatureSzegoPhase_fst μ p p
  have him := hasFDerivAt_im_signatureSzegoPhase_diag μ p
  have hcomb : HasFDerivAt
      (fun x : (Fin n → ℂ) × ℝ ↦
        ((signatureSzegoPhase μ x p).re : ℂ) + ((signatureSzegoPhase μ x p).im : ℂ) * Complex.I)
      (Complex.ofRealCLM.comp (-contactOneFormAt μ p) +
        Complex.I • (Complex.ofRealCLM.comp (0 : ((Fin n → ℂ) × ℝ) →L[ℝ] ℝ))) p :=
    (Complex.ofRealCLM.hasFDerivAt.comp p hre).add
      ((Complex.ofRealCLM.hasFDerivAt.comp p him).mul_const Complex.I)
  have hfun : (fun x : (Fin n → ℂ) × ℝ ↦
      ((signatureSzegoPhase μ x p).re : ℂ) + ((signatureSzegoPhase μ x p).im : ℂ) * Complex.I) =
      fun x ↦ signatureSzegoPhase μ x p := by
    ext x; exact Complex.re_add_im _
  rw [hfun] at hcomb
  simpa using hcomb

/-- Exact diagonal second-variable Fréchet derivative of the quadratic Szegő phase:
`d_y φ_-(x, y)|_{x = y = p} = ω_0(p)`. -/
theorem hasFDerivAt_signatureSzegoPhase_snd_diag {n : ℕ} (μ : Fin n → ℝ) (p : (Fin n → ℂ) × ℝ) :
    HasFDerivAt (fun y : (Fin n → ℂ) × ℝ ↦ signatureSzegoPhase μ p y)
      (Complex.ofRealCLM.comp (contactOneFormAt μ p)) p := by
  have h1 := hasFDerivAt_signatureSzegoPhase_diag μ p
  have h2 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p h1).neg
  have hfun : (-(⇑Complex.conjCLE.toContinuousLinearMap ∘
      fun x : (Fin n → ℂ) × ℝ ↦ signatureSzegoPhase μ x p)) =
      fun y ↦ signatureSzegoPhase μ p y := by
    ext y
    change -(conj (signatureSzegoPhase μ y p)) = signatureSzegoPhase μ p y
    exact (signatureSzegoPhase_swap μ y p).symm
  have hderiv : -(Complex.conjCLE.toContinuousLinearMap.comp
      (Complex.ofRealCLM.comp (-contactOneFormAt μ p))) =
      Complex.ofRealCLM.comp (contactOneFormAt μ p) := by
    apply ContinuousLinearMap.ext
    intro v
    change -(conj ((-contactOneFormAt μ p v : ℝ) : ℂ)) = ((contactOneFormAt μ p v : ℝ) : ℂ)
    rw [Complex.conj_ofReal]
    push_cast
    ring
  rw [hfun, hderiv] at h2
  exact h2

end SignatureSzegoPhase

/-! ### 2. Szegő Composition Critical-Point Calculus, Hessian Determinant, and Commutator -/

section SzegoCompositionCalculus

/-- Levi sign factor `sgn_μ(j) := μ j / |μ j|`. -/
def leviSign {n : ℕ} (μ : Fin n → ℝ) (j : Fin n) : ℝ :=
  μ j / |μ j|

/-- Definitional unfolding of `Complex.leviSign`. -/
theorem leviSign_def {n : ℕ} (μ : Fin n → ℝ) (j : Fin n) :
    leviSign μ j = μ j / |μ j| := by rfl

/-- `leviSign μ j = 1` when `0 < μ j`. -/
@[simp]
theorem leviSign_of_pos {n : ℕ} {μ : Fin n → ℝ} {j : Fin n} (h : 0 < μ j) :
    leviSign μ j = 1 := by
  rw [leviSign_def, abs_of_pos h, div_self h.ne']

/-- `leviSign μ j = -1` when `μ j < 0`. -/
@[simp]
theorem leviSign_of_neg {n : ℕ} {μ : Fin n → ℝ} {j : Fin n} (h : μ j < 0) :
    leviSign μ j = -1 := by
  rw [leviSign_def, abs_of_neg h, div_neg_self h.ne]

/-- For nonzero Levi eigenvalue `μ j ≠ 0`, `(leviSign μ j) ^ 2 = 1`. -/
theorem leviSign_sq {n : ℕ} {μ : Fin n → ℝ} {j : Fin n} (h : μ j ≠ 0) :
    (leviSign μ j) ^ 2 = 1 := by
  rcases lt_or_gt_of_ne h with hneg | hpos
  · rw [leviSign_of_neg hneg]; norm_num
  · rw [leviSign_of_pos hpos]; norm_num

/-- Explicit complexified spatial critical-point coordinates `β'(p, q)` solving the quadratic
stationary-phase system `∂_{u'} (φ_-(p, u) + φ_-(u, q)) = 0` in real-pair coordinates. -/
def szegoCompCriticalSpatial {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    Fin n → ℂ × ℂ :=
  fun j ↦
    let s : ℂ := (μ j : ℂ) / (2 * Complex.I * ((|μ j| : ℝ) : ℂ))
    (((1 / 2 : ℂ) * ((p.1 j).re + (q.1 j).re) + s * (-(p.1 j).im + (q.1 j).im)),
     ((1 / 2 : ℂ) * ((p.1 j).im + (q.1 j).im) + s * ((p.1 j).re - (q.1 j).re)))

/-- Definitional unfolding of `Complex.szegoCompCriticalSpatial`. -/
theorem szegoCompCriticalSpatial_def {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) (j : Fin n) :
    szegoCompCriticalSpatial μ p q j =
      (((1 / 2 : ℂ) * ((p.1 j).re + (q.1 j).re) +
          ((μ j : ℂ) / (2 * Complex.I * ((|μ j| : ℝ) : ℂ))) * (-(p.1 j).im + (q.1 j).im)),
       ((1 / 2 : ℂ) * ((p.1 j).im + (q.1 j).im) +
          ((μ j : ℂ) / (2 * Complex.I * ((|μ j| : ℝ) : ℂ))) * ((p.1 j).re - (q.1 j).re))) := by
  rfl

/-- Explicit full stationary-phase critical point `β(p, q) = (β'(p, q), β_{2n+1}(p, q))` of
`F(σ, u) = σ φ_-(p, u) + φ_-(u, q)` at `σ = 1`, solving `φ_-(p, β(p, q)) = 0`. -/
def szegoCompCriticalPoint {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    (Fin n → ℂ × ℂ) × ℂ :=
  (szegoCompCriticalSpatial μ p q,
   (p.2 : ℂ) -
     Complex.I * ∑ j : Fin n, ((|μ j| : ℝ) : ℂ) *
       (((p.1 j).re - (szegoCompCriticalSpatial μ p q j).1) ^ 2 +
        ((p.1 j).im - (szegoCompCriticalSpatial μ p q j).2) ^ 2) -
     2 * ∑ j : Fin n, (μ j : ℂ) *
       ((p.1 j).im * (szegoCompCriticalSpatial μ p q j).1 -
        (p.1 j).re * (szegoCompCriticalSpatial μ p q j).2))

/-- Definitional unfolding of `Complex.szegoCompCriticalPoint`. -/
theorem szegoCompCriticalPoint_def {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    szegoCompCriticalPoint μ p q =
      (szegoCompCriticalSpatial μ p q,
       (p.2 : ℂ) -
         Complex.I * ∑ j : Fin n, ((|μ j| : ℝ) : ℂ) *
           (((p.1 j).re - (szegoCompCriticalSpatial μ p q j).1) ^ 2 +
            ((p.1 j).im - (szegoCompCriticalSpatial μ p q j).2) ^ 2) -
         2 * ∑ j : Fin n, (μ j : ℂ) *
           ((p.1 j).im * (szegoCompCriticalSpatial μ p q j).1 -
            (p.1 j).re * (szegoCompCriticalSpatial μ p q j).2)) := by
  rfl

/-- On the diagonal `p = q`, `szegoCompCriticalSpatial μ p p j` equals
`((p.1 j).re, (p.1 j).im)`. -/
@[simp, grind =]
theorem szegoCompCriticalSpatial_diag {n : ℕ} (μ : Fin n → ℝ) (p : (Fin n → ℂ) × ℝ) (j : Fin n) :
    szegoCompCriticalSpatial μ p p j = (((p.1 j).re : ℂ), ((p.1 j).im : ℂ)) := by
  rw [szegoCompCriticalSpatial_def]; ext <;> ring

/-- On the diagonal `p = q`, `szegoCompCriticalPoint μ p p` recovers `p`. -/
@[simp, grind =]
theorem szegoCompCriticalPoint_diag {n : ℕ} (μ : Fin n → ℝ) (p : (Fin n → ℂ) × ℝ) :
    szegoCompCriticalPoint μ p p =
      (fun j ↦ (((p.1 j).re : ℂ), ((p.1 j).im : ℂ)), (p.2 : ℂ)) := by
  rw [szegoCompCriticalPoint_def]
  ext
  · simp [szegoCompCriticalSpatial_diag]
  · simp [szegoCompCriticalSpatial_diag]
  · simp [szegoCompCriticalSpatial_diag, mul_comm]

/-- Independence of `szegoCompCriticalPoint μ p q` from the Reeb coordinate `q.2`. -/
theorem szegoCompCriticalPoint_snd_indep {n : ℕ} (μ : Fin n → ℝ) (p : (Fin n → ℂ) × ℝ)
    (w : Fin n → ℂ) (s₁ s₂ : ℝ) :
    szegoCompCriticalPoint μ p (w, s₁) = szegoCompCriticalPoint μ p (w, s₂) := by rfl

/-- Exact complex holomorphic and antiholomorphic combinations of `β(0, u)`:
the sign of `μ j` projects `β_{2j-1}(0, u) ± i β_{2j}(0, u)` onto `u_j` or `ū_j`. -/
theorem szegoCompCriticalSpatial_zero_left_comb {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j, μ j ≠ 0)
    (u : (Fin n → ℂ) × ℝ) (j : Fin n) :
    ((szegoCompCriticalSpatial μ 0 u j).1 + Complex.I * (szegoCompCriticalSpatial μ 0 u j).2 =
        if 0 < μ j then (0 : ℂ) else u.1 j) ∧
    ((szegoCompCriticalSpatial μ 0 u j).1 - Complex.I * (szegoCompCriticalSpatial μ 0 u j).2 =
        if 0 < μ j then conj (u.1 j) else (0 : ℂ)) := by
  simp only [szegoCompCriticalSpatial_def, Prod.fst_zero, Pi.zero_apply, zero_re, zero_im,
    Complex.ofReal_zero]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rcases lt_or_gt_of_ne (hμ j) with hneg | hpos
  · have habs : ((|μ j| : ℝ) : ℂ) = -(μ j : ℂ) := by exact_mod_cast abs_of_neg hneg
    have hμc : (μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hneg.ne
    rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right (not_lt.mpr hneg.le), habs]
    constructor
    · conv_rhs => rw [← Complex.re_add_im (u.1 j)]
      field_simp [hμc, Complex.I_ne_zero]; ring_nf; rw [hI]; ring
    · field_simp [hμc, Complex.I_ne_zero]; ring_nf; rw [hI]; ring
  · have habs : ((|μ j| : ℝ) : ℂ) = (μ j : ℂ) := by exact_mod_cast abs_of_pos hpos
    have hμc : (μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [ite_eq_left hpos, ite_eq_left hpos, habs]
    constructor
    · field_simp [hμc, Complex.I_ne_zero]; ring_nf; rw [hI]; ring
    · have hconj : conj (u.1 j) = ((u.1 j).re : ℂ) - ((u.1 j).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hconj]; field_simp [hμc, Complex.I_ne_zero]; ring_nf; rw [hI]; ring

/-- Exact holomorphic and antiholomorphic combinations of `β(u, 0)`: opposite projection to
`β(0, u)`. -/
theorem szegoCompCriticalSpatial_zero_right_comb {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j, μ j ≠ 0)
    (u : (Fin n → ℂ) × ℝ) (j : Fin n) :
    ((szegoCompCriticalSpatial μ u 0 j).1 + Complex.I * (szegoCompCriticalSpatial μ u 0 j).2 =
        if 0 < μ j then u.1 j else (0 : ℂ)) ∧
    ((szegoCompCriticalSpatial μ u 0 j).1 - Complex.I * (szegoCompCriticalSpatial μ u 0 j).2 =
        if 0 < μ j then (0 : ℂ) else conj (u.1 j)) := by
  simp only [szegoCompCriticalSpatial_def, Prod.fst_zero, Pi.zero_apply, zero_re, zero_im,
    Complex.ofReal_zero]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rcases lt_or_gt_of_ne (hμ j) with hneg | hpos
  · have habs : ((|μ j| : ℝ) : ℂ) = -(μ j : ℂ) := by exact_mod_cast abs_of_neg hneg
    have hμc : (μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hneg.ne
    rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right (not_lt.mpr hneg.le), habs]
    constructor
    · field_simp [hμc, Complex.I_ne_zero]; ring_nf; rw [hI]; ring
    · have hconj : conj (u.1 j) = ((u.1 j).re : ℂ) - ((u.1 j).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hconj]; field_simp [hμc, Complex.I_ne_zero]; ring_nf; rw [hI]; ring
  · have habs : ((|μ j| : ℝ) : ℂ) = (μ j : ℂ) := by exact_mod_cast abs_of_pos hpos
    have hμc : (μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [ite_eq_left hpos, ite_eq_left hpos, habs]
    constructor
    · conv_rhs => rw [← Complex.re_add_im (u.1 j)]
      field_simp [hμc, Complex.I_ne_zero]; ring_nf; rw [hI]; ring
    · field_simp [hμc, Complex.I_ne_zero]; ring_nf; rw [hI]; ring

/-- Exact first-variable Fréchet derivative of `szegoCompCriticalSpatial μ · q`. -/
def szegoCompCriticalSpatialDerivFst {n : ℕ} (μ : Fin n → ℝ) :
    ((Fin n → ℂ) × ℝ) →L[ℝ] (Fin n → ℂ × ℂ) :=
  ContinuousLinearMap.pi fun j ↦
    let s : ℂ := (μ j : ℂ) / (2 * Complex.I * ((|μ j| : ℝ) : ℂ))
    let re_j : ((Fin n → ℂ) × ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp
        (Complex.reCLM.comp
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℝ)))
    let im_j : ((Fin n → ℂ) × ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp
        (Complex.imCLM.comp
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℝ)))
    ((1 / 2 : ℂ) • re_j + (-s) • im_j).prod ((1 / 2 : ℂ) • im_j + s • re_j)

/-- Evaluation formula for `Complex.szegoCompCriticalSpatialDerivFst`. -/
@[simp, grind =]
theorem szegoCompCriticalSpatialDerivFst_apply {n : ℕ} (μ : Fin n → ℝ)
    (v : (Fin n → ℂ) × ℝ) (j : Fin n) :
    szegoCompCriticalSpatialDerivFst μ v j =
      ((1 / 2 : ℂ) * ((v.1 j).re : ℂ) +
          (-((μ j : ℂ) / (2 * Complex.I * ((|μ j| : ℝ) : ℂ)))) * ((v.1 j).im : ℂ),
       (1 / 2 : ℂ) * ((v.1 j).im : ℂ) +
          ((μ j : ℂ) / (2 * Complex.I * ((|μ j| : ℝ) : ℂ))) * ((v.1 j).re : ℂ)) := by
  simp [szegoCompCriticalSpatialDerivFst]

/-- Exact second-variable Fréchet derivative of `szegoCompCriticalSpatial μ p ·`. -/
def szegoCompCriticalSpatialDerivSnd {n : ℕ} (μ : Fin n → ℝ) :
    ((Fin n → ℂ) × ℝ) →L[ℝ] (Fin n → ℂ × ℂ) :=
  ContinuousLinearMap.pi fun j ↦
    let s : ℂ := (μ j : ℂ) / (2 * Complex.I * ((|μ j| : ℝ) : ℂ))
    let re_j : ((Fin n → ℂ) × ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp
        (Complex.reCLM.comp
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℝ)))
    let im_j : ((Fin n → ℂ) × ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp
        (Complex.imCLM.comp
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℝ)))
    ((1 / 2 : ℂ) • re_j + s • im_j).prod ((1 / 2 : ℂ) • im_j + (-s) • re_j)

/-- Evaluation formula for `Complex.szegoCompCriticalSpatialDerivSnd`. -/
@[simp, grind =]
theorem szegoCompCriticalSpatialDerivSnd_apply {n : ℕ} (μ : Fin n → ℝ)
    (v : (Fin n → ℂ) × ℝ) (j : Fin n) :
    szegoCompCriticalSpatialDerivSnd μ v j =
      ((1 / 2 : ℂ) * ((v.1 j).re : ℂ) +
          ((μ j : ℂ) / (2 * Complex.I * ((|μ j| : ℝ) : ℂ))) * ((v.1 j).im : ℂ),
       (1 / 2 : ℂ) * ((v.1 j).im : ℂ) +
          (-((μ j : ℂ) / (2 * Complex.I * ((|μ j| : ℝ) : ℂ)))) * ((v.1 j).re : ℂ)) := by
  simp [szegoCompCriticalSpatialDerivSnd]

/-- `szegoCompCriticalSpatial μ · q` is affine in its first argument with exact Fréchet derivative
`szegoCompCriticalSpatialDerivFst μ`. -/
theorem hasFDerivAt_szegoCompCriticalSpatial_fst {n : ℕ} (μ : Fin n → ℝ)
    (p q : (Fin n → ℂ) × ℝ) :
    HasFDerivAt (fun x ↦ szegoCompCriticalSpatial μ x q)
      (szegoCompCriticalSpatialDerivFst μ) p := by
  have hfun : (fun x ↦ szegoCompCriticalSpatial μ x q) =
      fun x ↦ szegoCompCriticalSpatialDerivFst μ x + szegoCompCriticalSpatial μ 0 q := by
    ext x j <;> simp [szegoCompCriticalSpatial_def] <;> ring
  rw [hfun]
  exact (szegoCompCriticalSpatialDerivFst μ).hasFDerivAt.add_const (szegoCompCriticalSpatial μ 0 q)

/-- `szegoCompCriticalSpatial μ p ·` is affine in its second argument with exact Fréchet derivative
`szegoCompCriticalSpatialDerivSnd μ`. -/
theorem hasFDerivAt_szegoCompCriticalSpatial_snd {n : ℕ} (μ : Fin n → ℝ)
    (p q : (Fin n → ℂ) × ℝ) :
    HasFDerivAt (fun y ↦ szegoCompCriticalSpatial μ p y)
      (szegoCompCriticalSpatialDerivSnd μ) q := by
  have hfun : (fun y ↦ szegoCompCriticalSpatial μ p y) =
      fun y ↦ szegoCompCriticalSpatialDerivSnd μ y + szegoCompCriticalSpatial μ p 0 := by
    ext y j <;> simp [szegoCompCriticalSpatial_def] <;> ring
  rw [hfun]
  exact (szegoCompCriticalSpatialDerivSnd μ).hasFDerivAt.add_const (szegoCompCriticalSpatial μ p 0)

/-- Index type for the `(2n + 2)` stationary-phase composition variables
`(σ, u_{2n+1}, u_1, …, u_{2n})`, split as `Fin 2 ⊕ (Fin 2 × Fin n)`. -/
abbrev SzegoCompIdx (n : ℕ) := Fin 2 ⊕ (Fin 2 × Fin n)

/-- The `2 × 2` Reeb-frequency Hessian block `[[0, 1], [1, 0]]`. -/
def szegoCompReebBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional unfolding of `Complex.szegoCompReebBlock`. -/
theorem szegoCompReebBlock_def :
    szegoCompReebBlock = Matrix.of fun i j ↦ if i = j then (0 : ℂ) else 1 := by rfl

/-- Entry evaluation of `Complex.szegoCompReebBlock`. -/
@[simp, grind =]
theorem szegoCompReebBlock_apply (i j : Fin 2) :
    szegoCompReebBlock i j = if i = j then (0 : ℂ) else 1 := by rfl

/-- The `2 × 2` spatial Hessian block `4 i |μ| I₂`. -/
def szegoCompSpatialBlock (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ : Fin 2 ↦ (4 : ℂ) * Complex.I * ((|μ| : ℝ) : ℂ)

/-- Definitional unfolding of `Complex.szegoCompSpatialBlock`. -/
theorem szegoCompSpatialBlock_def (μ : ℝ) :
    szegoCompSpatialBlock μ =
      Matrix.diagonal fun _ : Fin 2 ↦ (4 : ℂ) * Complex.I * ((|μ| : ℝ) : ℂ) := by rfl

/-- Entry evaluation of `Complex.szegoCompSpatialBlock`. -/
@[simp, grind =]
theorem szegoCompSpatialBlock_apply (μ : ℝ) (i j : Fin 2) :
    szegoCompSpatialBlock μ i j =
      if i = j then (4 : ℂ) * Complex.I * ((|μ| : ℝ) : ℂ) else 0 := by
  simp [szegoCompSpatialBlock_def, Matrix.diagonal_apply]

/-- The `(2n + 2) × (2n + 2)` stationary-phase Hessian matrix `F''_{σ, u}(p, p, 1, p)` of
`F(σ, u) = σ φ_-(p, u) + φ_-(u, p)` at `(σ, u) = (1, p)` in Levi-diagonal coordinates. -/
def szegoCompHessian {n : ℕ} (μ : Fin n → ℝ) :
    Matrix (SzegoCompIdx n) (SzegoCompIdx n) ℂ :=
  Matrix.fromBlocks szegoCompReebBlock 0 0
    (Matrix.blockDiagonal (fun j : Fin n ↦ szegoCompSpatialBlock (μ j)))

/-- Definitional unfolding of `Complex.szegoCompHessian`. -/
theorem szegoCompHessian_def {n : ℕ} (μ : Fin n → ℝ) :
    szegoCompHessian μ =
      Matrix.fromBlocks szegoCompReebBlock 0 0
        (Matrix.blockDiagonal (fun j : Fin n ↦ szegoCompSpatialBlock (μ j))) := by
  rfl

/-- Exact determinant of the `2 × 2` Reeb-frequency Hessian block: `det [[0, 1], [1, 0]] = -1`. -/
@[simp]
theorem det_szegoCompReebBlock : Matrix.det szegoCompReebBlock = (-1 : ℂ) := by
  rw [Matrix.det_fin_two]; simp [szegoCompReebBlock_def]

/-- Exact determinant of the `2 × 2` spatial block: `det (4 i |μ| I₂) = -16 |μ|²`. -/
@[simp]
theorem det_szegoCompSpatialBlock (μ : ℝ) :
    Matrix.det (szegoCompSpatialBlock μ) = (-16 : ℂ) * (((|μ| : ℝ) : ℂ) ^ 2) := by
  rw [szegoCompSpatialBlock, Matrix.det_diagonal]
  simp only [Fin.prod_univ_two]; ring_nf; rw [Complex.I_sq]; ring

/-- Exact determinant of the `(2n + 2) × (2n + 2)` stationary-phase composition Hessian:
`det(F''_{σ, u}) = -(4 i)^{2n} ∏ j, |μ j|²`. -/
theorem det_szegoCompHessian {n : ℕ} (μ : Fin n → ℝ) :
    Matrix.det (szegoCompHessian μ) =
      -((4 * Complex.I) ^ (2 * n)) * ∏ j : Fin n, ((|μ j| : ℝ) : ℂ) ^ 2 := by
  rw [szegoCompHessian_def, Matrix.det_fromBlocks_zero₂₁, det_szegoCompReebBlock,
    Matrix.det_blockDiagonal]
  have hprod : ∏ j : Fin n, Matrix.det (szegoCompSpatialBlock (μ j)) =
      ((4 * Complex.I) ^ (2 * n)) * ∏ j : Fin n, ((|μ j| : ℝ) : ℂ) ^ 2 := by
    simp only [det_szegoCompSpatialBlock, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have h4i : (4 * Complex.I) ^ (2 * n) = (-16 : ℂ) ^ n := by
      rw [pow_mul]; congr 1; ring_nf; rw [Complex.I_sq]; ring
    rw [h4i]
  rw [hprod]; ring

/-- Exact determinant of the Melin–Sjöstrand rescaled Hessian `(1 / (2 π i)) F''_{σ, u}`:
`det((2 π i)⁻¹ F''_{σ, u}) = 2^{2n} / (4 π^{2n + 2}) * ∏ j, |μ j|²`. -/
theorem det_szegoCompHessian_div_two_pi_I {n : ℕ} (μ : Fin n → ℝ) :
    Matrix.det (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) • szegoCompHessian μ) =
      ((2 : ℂ) ^ (2 * n) / (4 * (Real.pi : ℂ) ^ (2 * n + 2))) *
        ∏ j : Fin n, ((|μ j| : ℝ) : ℂ) ^ 2 := by
  rw [Matrix.det_smul, det_szegoCompHessian]
  have hcard : Fintype.card (SzegoCompIdx n) = 2 * n + 2 := by simp [SzegoCompIdx]; ring
  rw [hcard, inv_pow]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * n + 2) =
      -(4 * (Real.pi : ℂ) ^ (2 * n + 2)) * (2 * Complex.I) ^ (2 * n) := by
    rw [pow_add, pow_two]
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * n) =
        (Real.pi : ℂ) ^ (2 * n) * (2 * Complex.I) ^ (2 * n) := by
      rw [← mul_pow]; congr 1; ring
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) =
        -(4 * (Real.pi : ℂ) ^ 2) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h1, h2]; ring
  have h4i : (4 * Complex.I) ^ (2 * n) = (2 : ℂ) ^ (2 * n) * (2 * Complex.I) ^ (2 * n) := by
    rw [← mul_pow]; congr 1; ring
  have h2i_ne : (2 * Complex.I) ^ (2 * n) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  rw [hpow, h4i]
  field_simp [hpi, h2i_ne]

/-- The positive real stationary-phase prefactor
`C_0(μ) = 2^{1 - n} π^{n + 1} (∏ j, |μ j|)⁻¹` arising as `det(F''_{σ, u} / (2 π i))^{-1/2}`. -/
def szegoCompLeadingConst {n : ℕ} (μ : Fin n → ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - (n : ℤ)) * Real.pi ^ (n + 1) * (∏ j : Fin n, |μ j|)⁻¹

/-- Definitional unfolding of `Complex.szegoCompLeadingConst`. -/
theorem szegoCompLeadingConst_def {n : ℕ} (μ : Fin n → ℝ) :
    szegoCompLeadingConst μ =
      (2 : ℝ) ^ (1 - (n : ℤ)) * Real.pi ^ (n + 1) * (∏ j : Fin n, |μ j|)⁻¹ := by rfl

/-- Positivity of `szegoCompLeadingConst μ` when all Levi eigenvalues are nonzero. -/
theorem szegoCompLeadingConst_pos {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j, μ j ≠ 0) :
    0 < szegoCompLeadingConst μ := by
  rw [szegoCompLeadingConst_def]
  have hprod : 0 < ∏ j : Fin n, |μ j| := Finset.prod_pos fun j _ ↦ abs_pos.mpr (hμ j)
  positivity

/-- Exact square identity verifying that `szegoCompLeadingConst μ` is the positive inverse square
root of `det(F''_{σ, u} / (2 π i))`. -/
theorem szegoCompLeadingConst_sq {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j, μ j ≠ 0) :
    ((szegoCompLeadingConst μ : ℂ) ^ 2) *
      Matrix.det (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) • szegoCompHessian μ) = 1 := by
  rw [szegoCompLeadingConst_def, det_szegoCompHessian_div_two_pi_I]
  have hprod_ne : (∏ j : Fin n, ((|μ j| : ℝ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (hμ j))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzpow : ((2 : ℂ) ^ (1 - (n : ℤ))) ^ 2 = (4 : ℂ) / ((2 : ℂ) ^ (2 * n)) := by
    rw [zpow_sub₀ (two_ne_zero : (2 : ℂ) ≠ 0), zpow_one, zpow_natCast, div_pow, ← pow_mul]
    have hmul : n * 2 = 2 * n := mul_comm n 2
    rw [hmul]; norm_num
  have hprod_sq : ∏ j : Fin n, ((|μ j| : ℝ) : ℂ) ^ 2 = (∏ j : Fin n, ((|μ j| : ℝ) : ℂ)) ^ 2 :=
    Finset.prod_pow Finset.univ 2 (fun j : Fin n ↦ ((|μ j| : ℝ) : ℂ))
  push_cast
  rw [mul_pow, mul_pow, hzpow, inv_pow, hprod_sq]
  have hpi_pow : ((Real.pi : ℂ) ^ (n + 1)) ^ 2 = (Real.pi : ℂ) ^ (2 * n + 2) := by
    rw [← pow_mul]; congr 1; ring
  rw [hpi_pow]
  have h2_ne : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [hpi, hprod_ne, h2_ne]

/-- Exact composition-idempotence normalization: multiplying `C_0(μ)` by the Levi-coordinate volume
density `2^n` and the diagonal Szegő leading term `(1 / 2) π^{-n - 1} ∏ |μ j|` yields `1`. -/
theorem szegoCompLeadingConst_mul_volume_mul_szego {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j, μ j ≠ 0) :
    szegoCompLeadingConst μ * (2 : ℝ) ^ n *
      ((1 / 2 : ℝ) * Real.pi ^ (-(n : ℤ) - 1) * ∏ j : Fin n, |μ j|) = 1 := by
  rw [szegoCompLeadingConst_def]
  have hprod : (∏ j : Fin n, |μ j|) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ abs_ne_zero.mpr (hμ j)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2 : (2 : ℝ) ^ (1 - (n : ℤ)) * (2 : ℝ) ^ n = 2 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]; field_simp
  have hpi_cancel : Real.pi ^ (n + 1) * Real.pi ^ (-(n : ℤ) - 1) = 1 := by
    rw [← zpow_natCast Real.pi (n + 1), ← zpow_add₀ hpi]
    have hexp : ((n + 1 : ℕ) : ℤ) + (-(n : ℤ) - 1) = 0 := by omega
    rw [hexp, zpow_zero]
  calc
    (2 : ℝ) ^ (1 - (n : ℤ)) * Real.pi ^ (n + 1) * (∏ j : Fin n, |μ j|)⁻¹ * (2 : ℝ) ^ n *
        ((1 / 2 : ℝ) * Real.pi ^ (-(n : ℤ) - 1) * ∏ j : Fin n, |μ j|)
      = ((2 : ℝ) ^ (1 - (n : ℤ)) * (2 : ℝ) ^ n) * (1 / 2) *
          (Real.pi ^ (n + 1) * Real.pi ^ (-(n : ℤ) - 1)) *
          ((∏ j : Fin n, |μ j|)⁻¹ * ∏ j : Fin n, |μ j|) := by ring
    _ = 2 * (1 / 2) * 1 * 1 := by rw [h2, hpi_cancel, inv_mul_cancel₀ hprod]
    _ = 1 := by ring

/-- First-order stationary-phase derivative coupling term arising from the composition Laplacian
`L = -2 ∂_{u_{2n+1}} ∂_σ + i ∑ j, |μ j|⁻¹ ∂_{z̄_j} ∂_{z_j}` applied to the pulled-back principal
symbols along `β(0, u')` and `β(u, 0)`. -/
def szegoSubprincipalCoupling {n : ℕ} (μ : Fin n → ℝ)
    (dzA dzbA dthA dthbA dzB dzbB dthB dthbB : Fin n → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ j : Fin n,
    if 0 < μ j then
      (1 / ((|μ j| : ℝ) : ℂ)) *
        ((dzbA j - 2 * Complex.I * (μ j : ℂ) * dthbA j) *
          (dzB j + 2 * Complex.I * (μ j : ℂ) * dthB j))
    else
      (1 / ((|μ j| : ℝ) : ℂ)) *
        ((dzA j + 2 * Complex.I * (μ j : ℂ) * dthA j) *
          (dzbB j - 2 * Complex.I * (μ j : ℂ) * dthbB j))

/-- Definitional unfolding of `Complex.szegoSubprincipalCoupling`. -/
theorem szegoSubprincipalCoupling_def {n : ℕ} (μ : Fin n → ℝ)
    (dzA dzbA dthA dthbA dzB dzbB dthB dthbB : Fin n → ℂ) :
    szegoSubprincipalCoupling μ dzA dzbA dthA dthbA dzB dzbB dthB dthbB =
      (1 / 2 : ℂ) * ∑ j : Fin n,
        if 0 < μ j then
          (1 / ((|μ j| : ℝ) : ℂ)) *
            ((dzbA j - 2 * Complex.I * (μ j : ℂ) * dthbA j) *
              (dzB j + 2 * Complex.I * (μ j : ℂ) * dthB j))
        else
          (1 / ((|μ j| : ℝ) : ℂ)) *
            ((dzA j + 2 * Complex.I * (μ j : ℂ) * dthA j) *
              (dzbB j - 2 * Complex.I * (μ j : ℂ) * dthbB j)) := by
  rfl

/-- **Exact subprincipal commutator cancellation identity.**
For any nondegenerate Levi eigenvalues `μ : Fin n → ℝ` (`∀ j, μ j ≠ 0`), subtracting the swapped
composition subprincipal symbol cancels all symmetric terms (`a₁ b₀ + a₀ b₁`, `a₀ b₀ K`)
identically and isolates `Complex.I * PaperLib.Contact.symbolTransversalPoissonBracket ...`. -/
theorem szegoSubprincipalCommutator_eq_I_mul_symbolTransversalPoissonBracket {n : ℕ}
    {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, μ j ≠ 0)
    (c a₀ b₀ a₁ b₁ K : ℂ) (dzA dzbA dthA dthbA dzB dzbB dthB dthbB : Fin n → ℂ) :
    (a₁ * b₀ + a₀ * b₁ + a₀ * b₀ * K +
        c * szegoSubprincipalCoupling μ dzA dzbA dthA dthbA dzB dzbB dthB dthbB) -
      (b₁ * a₀ + b₀ * a₁ + b₀ * a₀ * K +
        c * szegoSubprincipalCoupling μ dzB dzbB dthB dthbB dzA dzbA dthA dthbA) =
      c * (Complex.I *
        PaperLib.Contact.symbolTransversalPoissonBracket (fun j ↦ Units.mk0 (μ j) (hμ j))
          dzA dzbA dthA dthbA dzB dzbB dthB dthbB) := by
  have hsym : (a₁ * b₀ + a₀ * b₁ + a₀ * b₀ * K +
        c * szegoSubprincipalCoupling μ dzA dzbA dthA dthbA dzB dzbB dthB dthbB) -
      (b₁ * a₀ + b₀ * a₁ + b₀ * a₀ * K +
        c * szegoSubprincipalCoupling μ dzB dzbB dthB dthbB dzA dzbA dthA dthbA) =
      c * (szegoSubprincipalCoupling μ dzA dzbA dthA dthbA dzB dzbB dthB dthbB -
        szegoSubprincipalCoupling μ dzB dzbB dthB dthbB dzA dzbA dthA dthbA) := by ring
  rw [hsym]; congr 1
  rw [szegoSubprincipalCoupling_def, szegoSubprincipalCoupling_def,
    PaperLib.Contact.symbolTransversalPoissonBracket_eq_div]
  have hI : Complex.I * (-Complex.I) = 1 := by
    calc Complex.I * (-Complex.I) = -(Complex.I ^ 2) := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  rw [← mul_assoc, hI, one_mul, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Units.val_mk0]
  rcases lt_or_gt_of_ne (hμ j) with hneg | hpos
  · have habs : ((|μ j| : ℝ) : ℂ) = -(μ j : ℂ) := by exact_mod_cast abs_of_neg hneg
    have hμc : (μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hneg.ne
    rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right (not_lt.mpr hneg.le), habs]
    field_simp [hμc]; ring
  · have habs : ((|μ j| : ℝ) : ℂ) = (μ j : ℂ) := by exact_mod_cast abs_of_pos hpos
    have hμc : (μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [ite_eq_left hpos, ite_eq_left hpos, habs]
    field_simp [hμc]

/-- Base-function specialization (`∂θ = ∂θ̄ = 0`) of the subprincipal commutator identity:
reduces identically to `c * (i * PaperLib.Contact.leviPoissonBracket ...)`. -/
theorem szegoSubprincipalCommutator_eq_I_mul_leviPoissonBracket {n : ℕ}
    {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, μ j ≠ 0)
    (c a₀ b₀ a₁ b₁ K : ℂ) (dzA dzbA dzB dzbB : Fin n → ℂ) :
    (a₁ * b₀ + a₀ * b₁ + a₀ * b₀ * K +
        c * szegoSubprincipalCoupling μ dzA dzbA 0 0 dzB dzbB 0 0) -
      (b₁ * a₀ + b₀ * a₁ + b₀ * a₀ * K +
        c * szegoSubprincipalCoupling μ dzB dzbB 0 0 dzA dzbA 0 0) =
      c * (Complex.I *
        PaperLib.Contact.leviPoissonBracket (fun j ↦ Units.mk0 (μ j) (hμ j))
          dzA dzbA dzB dzbB) := by
  rw [szegoSubprincipalCommutator_eq_I_mul_symbolTransversalPoissonBracket hμ,
    PaperLib.Contact.symbolTransversalPoissonBracket_eq_leviPoissonBracket_of_zero_momentum]

end SzegoCompositionCalculus

/-! ### 3. Rank-One Exterior `(0, q)`-Form Orthogonal Projection and Levi Determinant -/

section LeviRankOneProjection

/-- The finite set of negative Levi eigenvalue indices `{ j : Fin n | μ j < 0 }`. -/
def negLeviIdx {n : ℕ} (μ : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ μ j < 0)

/-- The finite set of positive Levi eigenvalue indices `{ j : Fin n | 0 < μ j }`. -/
def posLeviIdx {n : ℕ} (μ : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ 0 < μ j)

/-- Definitional unfolding of `Complex.negLeviIdx`. -/
theorem negLeviIdx_def {n : ℕ} (μ : Fin n → ℝ) :
    negLeviIdx μ = Finset.univ.filter (fun j ↦ μ j < 0) := by rfl

/-- Definitional unfolding of `Complex.posLeviIdx`. -/
theorem posLeviIdx_def {n : ℕ} (μ : Fin n → ℝ) :
    posLeviIdx μ = Finset.univ.filter (fun j ↦ 0 < μ j) := by rfl

/-- Membership characterization for `Complex.negLeviIdx`. -/
@[simp, grind =]
theorem mem_negLeviIdx {n : ℕ} (μ : Fin n → ℝ) (j : Fin n) :
    j ∈ negLeviIdx μ ↔ μ j < 0 := by
  simp [negLeviIdx_def]

/-- Membership characterization for `Complex.posLeviIdx`. -/
@[simp, grind =]
theorem mem_posLeviIdx {n : ℕ} (μ : Fin n → ℝ) (j : Fin n) :
    j ∈ posLeviIdx μ ↔ 0 < μ j := by
  simp [posLeviIdx_def]

/-- `negLeviIdx μ` and `posLeviIdx μ` are always disjoint. -/
theorem disjoint_negLeviIdx_posLeviIdx {n : ℕ} (μ : Fin n → ℝ) :
    Disjoint (negLeviIdx μ) (posLeviIdx μ) := by
  rw [Finset.disjoint_left]
  intro j hneg hpos
  exact lt_asymm ((mem_negLeviIdx μ j).mp hneg) ((mem_posLeviIdx μ j).mp hpos)

/-- For nondegenerate Levi eigenvalues (`∀ j, μ j ≠ 0`), `n_- + n_+ = n`. -/
theorem card_negLeviIdx_add_card_posLeviIdx {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j, μ j ≠ 0) :
    (negLeviIdx μ).card + (posLeviIdx μ).card = n := by
  have hunion : negLeviIdx μ ∪ posLeviIdx μ = Finset.univ := by
    ext j
    simp only [Finset.mem_union, mem_negLeviIdx, mem_posLeviIdx, Finset.mem_univ, iff_true]
    exact lt_or_gt_of_ne (hμ j)
  rw [← Finset.card_union_of_disjoint (disjoint_negLeviIdx_posLeviIdx μ), hunion,
    Finset.card_univ, Fintype.card_fin]

/-- Canonical finite-dimensional complex Hilbert space of exterior `(0, q)`-forms with orthonormal
multi-index basis `{ dz̄^I : |I| = q }`. -/
abbrev ExteriorZeroQSpace (n q : ℕ) :=
  EuclideanSpace ℂ { s : Finset (Fin n) // s.card = q }

/-- Rank-one orthogonal projection `τ_{p, n_-}` onto `ℂ • e_{negLeviIdx μ}` inside
`ExteriorZeroQSpace n q` when `q = (negLeviIdx μ).card`. -/
def leviNegRankOneProj {n q : ℕ} (μ : Fin n → ℝ) (hq : (negLeviIdx μ).card = q) :
    ExteriorZeroQSpace n q →L[ℂ] ExteriorZeroQSpace n q :=
  let e : ExteriorZeroQSpace n q := EuclideanSpace.single ⟨negLeviIdx μ, hq⟩ (1 : ℂ)
  InnerProductSpace.rankOne ℂ e e

/-- Definitional unfolding of `Complex.leviNegRankOneProj`. -/
theorem leviNegRankOneProj_def {n q : ℕ} (μ : Fin n → ℝ) (hq : (negLeviIdx μ).card = q) :
    leviNegRankOneProj μ hq =
      InnerProductSpace.rankOne ℂ
        (EuclideanSpace.single (⟨negLeviIdx μ, hq⟩ : { s : Finset (Fin n) // s.card = q }) (1 : ℂ))
        (EuclideanSpace.single (⟨negLeviIdx μ, hq⟩ : { s : Finset (Fin n) // s.card = q })
          (1 : ℂ)) := by
  rfl

/-- Rank-one orthogonal projection `τ_{p, n_+}` onto `ℂ • e_{posLeviIdx μ}` inside
`ExteriorZeroQSpace n q` when `q = (posLeviIdx μ).card`. -/
def leviPosRankOneProj {n q : ℕ} (μ : Fin n → ℝ) (hq : (posLeviIdx μ).card = q) :
    ExteriorZeroQSpace n q →L[ℂ] ExteriorZeroQSpace n q :=
  let e : ExteriorZeroQSpace n q := EuclideanSpace.single ⟨posLeviIdx μ, hq⟩ (1 : ℂ)
  InnerProductSpace.rankOne ℂ e e

/-- Definitional unfolding of `Complex.leviPosRankOneProj`. -/
theorem leviPosRankOneProj_def {n q : ℕ} (μ : Fin n → ℝ) (hq : (posLeviIdx μ).card = q) :
    leviPosRankOneProj μ hq =
      InnerProductSpace.rankOne ℂ
        (EuclideanSpace.single (⟨posLeviIdx μ, hq⟩ : { s : Finset (Fin n) // s.card = q }) (1 : ℂ))
        (EuclideanSpace.single (⟨posLeviIdx μ, hq⟩ : { s : Finset (Fin n) // s.card = q })
          (1 : ℂ)) := by
  rfl

private lemma rankOne_single_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (v : EuclideanSpace ℂ ι) :
    InnerProductSpace.rankOne ℂ (EuclideanSpace.single i (1 : ℂ))
        (EuclideanSpace.single i (1 : ℂ)) v =
      (v i) • EuclideanSpace.single i (1 : ℂ) := by
  simp [InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]

private lemma rankOne_single_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    InnerProductSpace.rankOne ℂ (EuclideanSpace.single i (1 : ℂ))
        (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j (1 : ℂ)) =
      if j = i then EuclideanSpace.single i (1 : ℂ) else 0 := by
  rw [rankOne_single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma rankOne_single_comp_self {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (InnerProductSpace.rankOne ℂ (EuclideanSpace.single i (1 : ℂ))
        (EuclideanSpace.single i (1 : ℂ))).comp
      (InnerProductSpace.rankOne ℂ (EuclideanSpace.single i (1 : ℂ))
        (EuclideanSpace.single i (1 : ℂ))) =
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single i (1 : ℂ))
        (EuclideanSpace.single i (1 : ℂ)) := by
  ext v j; simp [PiLp.single_apply]

private lemma trace_rankOne_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    LinearMap.trace ℂ (EuclideanSpace ℂ ι)
      (InnerProductSpace.rankOne ℂ (EuclideanSpace.single i (1 : ℂ))
        (EuclideanSpace.single i (1 : ℂ))).toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun ι ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ j : ι,
      LinearMap.toMatrix b b
        (InnerProductSpace.rankOne ℂ (EuclideanSpace.single i (1 : ℂ))
          (EuclideanSpace.single i (1 : ℂ))).toLinearMap j j =
        if j = i then (1 : ℂ) else 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    change (EuclideanSpace.basisFun ι ℂ).repr
      ((InnerProductSpace.rankOne ℂ (EuclideanSpace.single i (1 : ℂ))
        (EuclideanSpace.single i (1 : ℂ))) (EuclideanSpace.basisFun ι ℂ j)) j = _
    rw [EuclideanSpace.basisFun_apply, rankOne_single_apply_single]
    by_cases h : j = i
    · subst h; simp [EuclideanSpace.basisFun_repr]
    · simp only [ite_eq_right h, map_zero, PiLp.zero_apply]
  simp [Matrix.diag_apply, hdiag]

/-- Pointwise evaluation of `Complex.leviNegRankOneProj`. -/
@[simp, grind =]
theorem leviNegRankOneProj_apply {n q : ℕ} (μ : Fin n → ℝ) (hq : (negLeviIdx μ).card = q)
    (v : ExteriorZeroQSpace n q) :
    leviNegRankOneProj μ hq v =
      (v ⟨negLeviIdx μ, hq⟩) • EuclideanSpace.single ⟨negLeviIdx μ, hq⟩ (1 : ℂ) := by
  rw [leviNegRankOneProj_def]; exact rankOne_single_apply _ v

/-- Basis evaluation of `Complex.leviNegRankOneProj`. -/
theorem leviNegRankOneProj_apply_basis {n q : ℕ} (μ : Fin n → ℝ) (hq : (negLeviIdx μ).card = q)
    (I : { s : Finset (Fin n) // s.card = q }) :
    leviNegRankOneProj μ hq (EuclideanSpace.single I (1 : ℂ)) =
      if I = ⟨negLeviIdx μ, hq⟩ then EuclideanSpace.single ⟨negLeviIdx μ, hq⟩ (1 : ℂ) else 0 := by
  rw [leviNegRankOneProj_def]; exact rankOne_single_apply_single _ I

/-- Operator idempotence `τ_{p, n_-} ∘ τ_{p, n_-} = τ_{p, n_-}`. -/
@[simp, grind =]
theorem leviNegRankOneProj_comp_self {n q : ℕ} (μ : Fin n → ℝ) (hq : (negLeviIdx μ).card = q) :
    (leviNegRankOneProj μ hq).comp (leviNegRankOneProj μ hq) = leviNegRankOneProj μ hq := by
  rw [leviNegRankOneProj_def]; exact rankOne_single_comp_self _

/-- Pointwise idempotence `τ_{p, n_-} (τ_{p, n_-} v) = τ_{p, n_-} v`. -/
@[grind =]
theorem leviNegRankOneProj_idem {n q : ℕ} (μ : Fin n → ℝ) (hq : (negLeviIdx μ).card = q)
    (v : ExteriorZeroQSpace n q) :
    leviNegRankOneProj μ hq (leviNegRankOneProj μ hq v) = leviNegRankOneProj μ hq v :=
  DFunLike.congr_fun (leviNegRankOneProj_comp_self μ hq) v

/-- Self-adjointness `(τ_{p, n_-})^* = τ_{p, n_-}`. -/
@[simp, grind =]
theorem adjoint_leviNegRankOneProj {n q : ℕ} (μ : Fin n → ℝ) (hq : (negLeviIdx μ).card = q) :
    (leviNegRankOneProj μ hq).adjoint = leviNegRankOneProj μ hq := by
  rw [leviNegRankOneProj_def, InnerProductSpace.adjoint_rankOne]

/-- Unit trace `tr(τ_{p, n_-}) = 1` on `ExteriorZeroQSpace n q`. -/
@[simp]
theorem trace_leviNegRankOneProj {n q : ℕ} (μ : Fin n → ℝ) (hq : (negLeviIdx μ).card = q) :
    LinearMap.trace ℂ (ExteriorZeroQSpace n q) (leviNegRankOneProj μ hq).toLinearMap = 1 := by
  rw [leviNegRankOneProj_def]; exact trace_rankOne_single _

/-- Pointwise evaluation of `Complex.leviPosRankOneProj`. -/
@[simp, grind =]
theorem leviPosRankOneProj_apply {n q : ℕ} (μ : Fin n → ℝ) (hq : (posLeviIdx μ).card = q)
    (v : ExteriorZeroQSpace n q) :
    leviPosRankOneProj μ hq v =
      (v ⟨posLeviIdx μ, hq⟩) • EuclideanSpace.single ⟨posLeviIdx μ, hq⟩ (1 : ℂ) := by
  rw [leviPosRankOneProj_def]; exact rankOne_single_apply _ v

/-- Basis evaluation of `Complex.leviPosRankOneProj`. -/
theorem leviPosRankOneProj_apply_basis {n q : ℕ} (μ : Fin n → ℝ) (hq : (posLeviIdx μ).card = q)
    (I : { s : Finset (Fin n) // s.card = q }) :
    leviPosRankOneProj μ hq (EuclideanSpace.single I (1 : ℂ)) =
      if I = ⟨posLeviIdx μ, hq⟩ then EuclideanSpace.single ⟨posLeviIdx μ, hq⟩ (1 : ℂ) else 0 := by
  rw [leviPosRankOneProj_def]; exact rankOne_single_apply_single _ I

/-- Operator idempotence `τ_{p, n_+} ∘ τ_{p, n_+} = τ_{p, n_+}`. -/
@[simp, grind =]
theorem leviPosRankOneProj_comp_self {n q : ℕ} (μ : Fin n → ℝ) (hq : (posLeviIdx μ).card = q) :
    (leviPosRankOneProj μ hq).comp (leviPosRankOneProj μ hq) = leviPosRankOneProj μ hq := by
  rw [leviPosRankOneProj_def]; exact rankOne_single_comp_self _

/-- Pointwise idempotence `τ_{p, n_+} (τ_{p, n_+} v) = τ_{p, n_+} v`. -/
@[grind =]
theorem leviPosRankOneProj_idem {n q : ℕ} (μ : Fin n → ℝ) (hq : (posLeviIdx μ).card = q)
    (v : ExteriorZeroQSpace n q) :
    leviPosRankOneProj μ hq (leviPosRankOneProj μ hq v) = leviPosRankOneProj μ hq v :=
  DFunLike.congr_fun (leviPosRankOneProj_comp_self μ hq) v

/-- Self-adjointness `(τ_{p, n_+})^* = τ_{p, n_+}`. -/
@[simp, grind =]
theorem adjoint_leviPosRankOneProj {n q : ℕ} (μ : Fin n → ℝ) (hq : (posLeviIdx μ).card = q) :
    (leviPosRankOneProj μ hq).adjoint = leviPosRankOneProj μ hq := by
  rw [leviPosRankOneProj_def, InnerProductSpace.adjoint_rankOne]

/-- Unit trace `tr(τ_{p, n_+}) = 1` on `ExteriorZeroQSpace n q`. -/
@[simp]
theorem trace_leviPosRankOneProj {n q : ℕ} (μ : Fin n → ℝ) (hq : (posLeviIdx μ).card = q) :
    LinearMap.trace ℂ (ExteriorZeroQSpace n q) (leviPosRankOneProj μ hq).toLinearMap = 1 := by
  rw [leviPosRankOneProj_def]; exact trace_rankOne_single _

/-- When `q = n_- = n_+ > 0`, `τ_{p, n_-}` and `τ_{p, n_+}` are mutually orthogonal projections:
`τ_{p, n_-} ∘ τ_{p, n_+} = 0`. -/
theorem leviNegRankOneProj_comp_leviPosRankOneProj {n q : ℕ} (μ : Fin n → ℝ)
    (hneg : (negLeviIdx μ).card = q) (hpos : (posLeviIdx μ).card = q) (hq : 0 < q) :
    (leviNegRankOneProj μ hneg).comp (leviPosRankOneProj μ hpos) = 0 := by
  have hne : negLeviIdx μ ≠ posLeviIdx μ := by
    intro hset
    have hdisj := disjoint_negLeviIdx_posLeviIdx μ
    rw [hset, disjoint_self, Finset.bot_eq_empty] at hdisj
    rw [hdisj, Finset.card_empty] at hpos; omega
  apply ContinuousLinearMap.ext; intro v
  simp [leviPosRankOneProj_apply, hne]

/-- Exact modulus of the diagonal Levi matrix determinant: `|det(diag μ)| = ∏ j, |μ j|`. -/
@[grind =]
theorem abs_det_leviMatrix_eq_prod_abs {n : ℕ} (μ : Fin n → ℝ) :
    |Matrix.det (Matrix.diagonal μ)| = ∏ j : Fin n, |μ j| := by
  rw [Matrix.det_diagonal, Finset.abs_prod]

end LeviRankOneProjection

/-! ### 4. `G`-Invariant Quadratic Szegő Phase Coercivity and Leading Coefficient Formula -/

section InvariantSzegoPhase

/-- Quadratic `G`-invariant Szegő phase `Φ_-(x'', y'')` on the slice
`(ℝ^d × ℂ^m × ℝ) × (ℝ^d × ℂ^m × ℝ)` associated to a symmetric positive-definite `G`-transversality
matrix `R : Matrix (Fin d) (Fin d) ℝ` and transversal Levi eigenvalues `μ : Fin m → ℝ`. -/
def invariantSzegoPhase {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (μ : Fin m → ℝ)
    (x y : (Fin d → ℝ) × (Fin m → ℂ) × ℝ) : ℂ :=
  Complex.I * ((dotProduct x.1 (R.mulVec x.1) + dotProduct y.1 (R.mulVec y.1) : ℝ) : ℂ) +
    signatureSzegoPhase μ x.2 y.2

/-- Definitional unfolding of `Complex.invariantSzegoPhase`. -/
theorem invariantSzegoPhase_def {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (μ : Fin m → ℝ)
    (x y : (Fin d → ℝ) × (Fin m → ℂ) × ℝ) :
    invariantSzegoPhase R μ x y =
      Complex.I * ((dotProduct x.1 (R.mulVec x.1) + dotProduct y.1 (R.mulVec y.1) : ℝ) : ℂ) +
        signatureSzegoPhase μ x.2 y.2 := by
  rfl

/-- Exact imaginary part of `Complex.invariantSzegoPhase`. -/
@[simp, grind =]
theorem im_invariantSzegoPhase {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (μ : Fin m → ℝ)
    (x y : (Fin d → ℝ) × (Fin m → ℂ) × ℝ) :
    (invariantSzegoPhase R μ x y).im =
      dotProduct x.1 (R.mulVec x.1) + dotProduct y.1 (R.mulVec y.1) +
        ∑ j : Fin m, |μ j| * ‖x.2.1 j - y.2.1 j‖ ^ 2 := by
  simp [invariantSzegoPhase_def]

/-- Exact real part of `Complex.invariantSzegoPhase`. -/
@[simp, grind =]
theorem re_invariantSzegoPhase {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (μ : Fin m → ℝ)
    (x y : (Fin d → ℝ) × (Fin m → ℂ) × ℝ) :
    (invariantSzegoPhase R μ x y).re =
      -(x.2.2 - y.2.2) + 2 * ∑ j : Fin m, μ j * (x.2.1 j * conj (y.2.1 j)).im := by
  simp [invariantSzegoPhase_def]

/-- Nonnegativity of `(invariantSzegoPhase R μ x y).im` whenever `R` is positive semidefinite. -/
theorem im_invariantSzegoPhase_nonneg {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.PosSemidef) (μ : Fin m → ℝ) (x y : (Fin d → ℝ) × (Fin m → ℂ) × ℝ) :
    0 ≤ (invariantSzegoPhase R μ x y).im := by
  rw [im_invariantSzegoPhase]
  have hx : 0 ≤ dotProduct x.1 (R.mulVec x.1) := by
    simpa [star_trivial] using hR.dotProduct_mulVec_nonneg x.1
  have hy : 0 ≤ dotProduct y.1 (R.mulVec y.1) := by
    simpa [star_trivial] using hR.dotProduct_mulVec_nonneg y.1
  have hz : 0 ≤ ∑ j : Fin m, |μ j| * ‖x.2.1 j - y.2.1 j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  linarith

private lemma posDef_exists_coercivity_const {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.PosDef) :
    ∃ c > 0, ∀ v : Fin d → ℝ, c * (∑ i : Fin d, (v i) ^ 2) ≤ dotProduct v (R.mulVec v) := by
  by_cases hd : d = 0
  · subst hd; exact ⟨1, one_pos, fun v ↦ by simp⟩
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin d)) hR.isHermitian.eigenvalues hne
    refine ⟨hR.isHermitian.eigenvalues i₀, hR.eigenvalues_pos i₀, fun v ↦ ?_⟩
    let U : Matrix (Fin d) (Fin d) ℝ := hR.isHermitian.eigenvectorUnitary
    let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal hR.isHermitian.eigenvalues
    let w : Fin d → ℝ := Uᵀ *ᵥ v
    have hU_orth' : U * Uᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hR.isHermitian.eigenvectorUnitary
    have hspec : R = U * D * Uᵀ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
        hR.isHermitian.spectral_theorem
    have hquad : dotProduct v (R.mulVec v) =
        ∑ i : Fin d, hR.isHermitian.eigenvalues i * (w i) ^ 2 := by
      calc
        dotProduct v (R.mulVec v)
            = dotProduct v ((U * D * Uᵀ) *ᵥ v) := by congr 1; exact congrArg (· *ᵥ v) hspec
        _ = dotProduct v (U *ᵥ (D *ᵥ w)) := by
              simp only [w, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = dotProduct w (D *ᵥ w) := by
              rw [Matrix.dotProduct_mulVec]; congr 1; exact (Matrix.mulVec_transpose U v).symm
        _ = ∑ i : Fin d, hR.isHermitian.eigenvalues i * (w i) ^ 2 := by
              simp only [D, dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hnorm : ∑ i : Fin d, (w i) ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
      have hdot : dotProduct w w = dotProduct v v := by
        calc
          dotProduct w w = dotProduct (Uᵀ *ᵥ v) (Uᵀ *ᵥ v) := rfl
          _ = dotProduct v (U *ᵥ (Uᵀ *ᵥ v)) := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
                  dotProduct_comm]
          _ = dotProduct v ((U * Uᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct v v := by rw [hU_orth', Matrix.one_mulVec]
      simpa [dotProduct, pow_two] using hdot
    rw [hquad, ← hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg (w i))

/-- **Uniform quadratic coercivity of the `G`-invariant Szegő phase.**
If `R : Matrix (Fin d) (Fin d) ℝ` is positive definite and every transversal Levi eigenvalue
`μ j` is nonzero, then there exists `c > 0` such that
`Im Φ_-(x'', y'') ≥ c * (∑ i, (x̂'' i)² + ∑ i, (ŷ'' i)² + ∑ j, ‖x̊'' j - ẙ'' j‖²)`. -/
theorem exists_im_invariantSzegoPhase_ge {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {μ : Fin m → ℝ} (hR : R.PosDef) (hμ : ∀ j : Fin m, μ j ≠ 0) :
    ∃ c > 0, ∀ x y : (Fin d → ℝ) × (Fin m → ℂ) × ℝ,
      c * ((∑ i : Fin d, (x.1 i) ^ 2) + (∑ i : Fin d, (y.1 i) ^ 2) +
          (∑ j : Fin m, ‖x.2.1 j - y.2.1 j‖ ^ 2)) ≤
        (invariantSzegoPhase R μ x y).im := by
  obtain ⟨c₁, hc₁, hR_ge⟩ := posDef_exists_coercivity_const hR
  by_cases hm : m = 0
  · subst hm
    refine ⟨c₁, hc₁, fun x y ↦ ?_⟩
    rw [im_invariantSzegoPhase]; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hx := hR_ge x.1; have hy := hR_ge y.1; linarith
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin m)) (fun j ↦ |μ j|) hne
    have hc₂ : 0 < |μ j₀| := abs_pos.mpr (hμ j₀)
    refine ⟨min c₁ |μ j₀|, lt_min hc₁ hc₂, fun x y ↦ ?_⟩
    rw [im_invariantSzegoPhase]
    have hx : min c₁ |μ j₀| * (∑ i : Fin d, (x.1 i) ^ 2) ≤ dotProduct x.1 (R.mulVec x.1) :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hR_ge x.1)
    have hy : min c₁ |μ j₀| * (∑ i : Fin d, (y.1 i) ^ 2) ≤ dotProduct y.1 (R.mulVec y.1) :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hR_ge y.1)
    have hz : min c₁ |μ j₀| * (∑ j : Fin m, ‖x.2.1 j - y.2.1 j‖ ^ 2) ≤
        ∑ j : Fin m, |μ j| * ‖x.2.1 j - y.2.1 j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (hj₀ j (Finset.mem_univ j)))
        (sq_nonneg _)
    linarith

/-- **Zero-locus characterization of the `G`-invariant quadratic Szegő phase on the slice.**
When `R` is positive definite and `∀ j, μ j ≠ 0`, `Φ_-(x'', y'') = 0` holds if and only if
`x̂'' = 0`, `ŷ'' = 0`, and `x_trans = y_trans`. -/
theorem invariantSzegoPhase_eq_zero_iff {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {μ : Fin m → ℝ} (hR : R.PosDef) (hμ : ∀ j : Fin m, μ j ≠ 0)
    (x y : (Fin d → ℝ) × (Fin m → ℂ) × ℝ) :
    invariantSzegoPhase R μ x y = 0 ↔ x.1 = 0 ∧ y.1 = 0 ∧ x.2 = y.2 := by
  constructor
  · intro h0
    have him : dotProduct x.1 (R.mulVec x.1) + dotProduct y.1 (R.mulVec y.1) +
        ∑ j : Fin m, |μ j| * ‖x.2.1 j - y.2.1 j‖ ^ 2 = 0 := by
      simpa using congrArg Complex.im h0
    have hx_nn : 0 ≤ dotProduct x.1 (R.mulVec x.1) := by
      simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg x.1
    have hy_nn : 0 ≤ dotProduct y.1 (R.mulVec y.1) := by
      simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg y.1
    have hz_nn : 0 ≤ ∑ j : Fin m, |μ j| * ‖x.2.1 j - y.2.1 j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
    have hx0 : dotProduct x.1 (R.mulVec x.1) = 0 := by linarith
    have hy0 : dotProduct y.1 (R.mulVec y.1) = 0 := by linarith
    have hx1 : x.1 = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct x.1 (R.mulVec x.1) := by
        simpa [star_trivial] using hR.dotProduct_mulVec_pos hne
      linarith
    have hy1 : y.1 = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct y.1 (R.mulVec y.1) := by
        simpa [star_trivial] using hR.dotProduct_mulVec_pos hne
      linarith
    have hsig : signatureSzegoPhase μ x.2 y.2 = 0 := by
      rw [invariantSzegoPhase_def, hx0, hy0, add_zero, Complex.ofReal_zero, mul_zero,
        zero_add] at h0
      exact h0
    exact ⟨hx1, hy1, (signatureSzegoPhase_eq_zero_iff hμ x.2 y.2).mp hsig⟩
  · rintro ⟨hx1, hy1, hxy2⟩
    rw [invariantSzegoPhase_def, hx1, hy1, hxy2]; simp

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Exact algebraic identity for the `G`-invariant Szegő and Toeplitz leading coefficient.**
Connecting `m(0) = 2^{d / 2} / (Veff * Gx)` with the stationary-phase integral factor over `𝔤`
yields `2^{d - 1} (Veff * Gx)⁻¹ π^{-n - 1 + d / 2} detR^{-1/2} |detL|`, nonnegative whenever
`Veff > 0`, `Gx > 0`, and `detR > 0`. -/
theorem invariantSzegoLeadingCoeff_eq {n d : ℕ} {Veff Gx detR detL : ℝ}
    (hV : 0 < Veff) (hG : 0 < Gx) (hR : 0 < detR) :
    ((2 : ℝ) ^ ((d : ℝ) / 2) / (Veff * Gx) / 2) *
        Real.pi ^ (-(n : ℝ) - 1 + (d : ℝ) / 2) *
        ((2 : ℝ) ^ ((d : ℝ) / 2) * detR ^ (-(1 / 2 : ℝ)) * |detL|) =
      (2 : ℝ) ^ ((d : ℤ) - 1) * (Veff * Gx)⁻¹ *
        Real.pi ^ (-(n : ℝ) - 1 + (d : ℝ) / 2) *
        detR ^ (-(1 / 2 : ℝ)) * |detL| ∧
    0 ≤ (2 : ℝ) ^ ((d : ℤ) - 1) * (Veff * Gx)⁻¹ *
        Real.pi ^ (-(n : ℝ) - 1 + (d : ℝ) / 2) *
        detR ^ (-(1 / 2 : ℝ)) * |detL| := by
  have h2 : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) / 2 = (2 : ℝ) ^ ((d : ℤ) - 1) := by
    rw [← Real.rpow_add two_pos, add_halves, Real.rpow_natCast,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one]
  have hVG : Veff * Gx ≠ 0 := (mul_pos hV hG).ne'
  refine ⟨?_, ?_⟩
  · calc
      ((2 : ℝ) ^ ((d : ℝ) / 2) / (Veff * Gx) / 2) *
          Real.pi ^ (-(n : ℝ) - 1 + (d : ℝ) / 2) *
          ((2 : ℝ) ^ ((d : ℝ) / 2) * detR ^ (-(1 / 2 : ℝ)) * |detL|)
        = ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) / 2) * (Veff * Gx)⁻¹ *
            Real.pi ^ (-(n : ℝ) - 1 + (d : ℝ) / 2) *
            detR ^ (-(1 / 2 : ℝ)) * |detL| := by field_simp [hVG]
      _ = (2 : ℝ) ^ ((d : ℤ) - 1) * (Veff * Gx)⁻¹ *
            Real.pi ^ (-(n : ℝ) - 1 + (d : ℝ) / 2) *
            detR ^ (-(1 / 2 : ℝ)) * |detL| := by rw [h2]
  · have hpi : 0 < Real.pi ^ (-(n : ℝ) - 1 + (d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    have hRpow : 0 < detR ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hR _
    positivity

/-- **Eigenvalue-factor form of the `G`-invariant Szegő leading coefficient.**
When `R_x` has diagonal eigenvalues `2 |μ₁|, …, 2 |μ_d|` (`detR = 2^d ∏_{i : Fin d} |μ_orb i|`),
the stationary-phase formula
`(m(0) / 2) * π^{-n - 1 + d/2} * (∏ i, |μ_orb i|^{1/2}) * (∏ j, |μ_trans j|)`
equals `2^{d - 1} * (V_eff * |G_x|)⁻¹ * π^{-n - 1 + d/2} * detR^{-1/2} * |det L_x|`. -/
theorem invariantSzegoLeadingCoeff_eigenvalue_eq {d m : ℕ}
    {μOrb : Fin d → ℝ} {μTrans : Fin m → ℝ} {Veff Gx : ℝ}
    (hOrb : ∀ i : Fin d, μOrb i ≠ 0) (hV : 0 < Veff) (hG : 0 < Gx) :
    let m0 : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) / (Veff * Gx)
    let detR : ℝ := (2 : ℝ) ^ d * ∏ i : Fin d, |μOrb i|
    let absDetL : ℝ := (∏ i : Fin d, |μOrb i|) * (∏ j : Fin m, |μTrans j|)
    (m0 / 2) * Real.pi ^ (-((d + m : ℕ) : ℝ) - 1 + (d : ℝ) / 2) *
        ((∏ i : Fin d, |μOrb i| ^ (1 / 2 : ℝ)) * (∏ j : Fin m, |μTrans j|)) =
      (2 : ℝ) ^ ((d : ℤ) - 1) * (Veff * Gx)⁻¹ *
        Real.pi ^ (-((d + m : ℕ) : ℝ) - 1 + (d : ℝ) / 2) *
        detR ^ (-(1 / 2 : ℝ)) * absDetL := by
  intro m0 detR absDetL
  have hprod_pos : 0 < ∏ i : Fin d, |μOrb i| :=
    Finset.prod_pos fun i _ ↦ abs_pos.mpr (hOrb i)
  have hpow_detR : detR ^ (-(1 / 2 : ℝ)) * (∏ i : Fin d, |μOrb i|) =
      (2 : ℝ) ^ (-((d : ℝ) / 2)) * (∏ i : Fin d, |μOrb i| ^ (1 / 2 : ℝ)) := by
    have hmul : detR ^ (-(1 / 2 : ℝ)) =
        ((2 : ℝ) ^ d) ^ (-(1 / 2 : ℝ)) * (∏ i : Fin d, |μOrb i|) ^ (-(1 / 2 : ℝ)) :=
      Real.mul_rpow (by positivity) hprod_pos.le
    have h2pow : ((2 : ℝ) ^ d) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-((d : ℝ) / 2)) := by
      rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul two_pos.le]; congr 1; ring
    have hprod_rpow : (∏ i : Fin d, |μOrb i|) ^ (-(1 / 2 : ℝ)) * (∏ i : Fin d, |μOrb i|) =
        ∏ i : Fin d, |μOrb i| ^ (1 / 2 : ℝ) := by
      have h1 : (∏ i : Fin d, |μOrb i|) ^ (-(1 / 2 : ℝ)) * (∏ i : Fin d, |μOrb i|) =
          (∏ i : Fin d, |μOrb i|) ^ (1 / 2 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (∏ i : Fin d, |μOrb i|)]
        rw [← Real.rpow_add hprod_pos]; norm_num
      rw [h1, finset_prod_rpow_of_nonneg _ _ _ (fun i _ ↦ abs_nonneg _)]
    rw [hmul, h2pow, mul_assoc, hprod_rpow]
  have h2comb : (2 : ℝ) ^ ((d : ℤ) - 1) * (2 : ℝ) ^ (-((d : ℝ) / 2)) =
      (2 : ℝ) ^ ((d : ℝ) / 2) / 2 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one, div_mul_eq_mul_div,
      ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add two_pos]
    congr 2; ring
  have hVG : Veff * Gx ≠ 0 := (mul_pos hV hG).ne'
  calc
    (m0 / 2) * Real.pi ^ (-((d + m : ℕ) : ℝ) - 1 + (d : ℝ) / 2) *
        ((∏ i : Fin d, |μOrb i| ^ (1 / 2 : ℝ)) * (∏ j : Fin m, |μTrans j|))
      = ((2 : ℝ) ^ ((d : ℝ) / 2) / 2) * (Veff * Gx)⁻¹ *
          Real.pi ^ (-((d + m : ℕ) : ℝ) - 1 + (d : ℝ) / 2) *
          ((∏ i : Fin d, |μOrb i| ^ (1 / 2 : ℝ)) * (∏ j : Fin m, |μTrans j|)) := by
        dsimp only [m0]; field_simp [hVG]
    _ = ((2 : ℝ) ^ ((d : ℤ) - 1) * (2 : ℝ) ^ (-((d : ℝ) / 2))) * (Veff * Gx)⁻¹ *
          Real.pi ^ (-((d + m : ℕ) : ℝ) - 1 + (d : ℝ) / 2) *
          ((∏ i : Fin d, |μOrb i| ^ (1 / 2 : ℝ)) * (∏ j : Fin m, |μTrans j|)) := by rw [h2comb]
    _ = (2 : ℝ) ^ ((d : ℤ) - 1) * (Veff * Gx)⁻¹ *
          Real.pi ^ (-((d + m : ℕ) : ℝ) - 1 + (d : ℝ) / 2) *
          ((2 : ℝ) ^ (-((d : ℝ) / 2)) * (∏ i : Fin d, |μOrb i| ^ (1 / 2 : ℝ))) *
          (∏ j : Fin m, |μTrans j|) := by ring
    _ = (2 : ℝ) ^ ((d : ℤ) - 1) * (Veff * Gx)⁻¹ *
          Real.pi ^ (-((d + m : ℕ) : ℝ) - 1 + (d : ℝ) / 2) *
          (detR ^ (-(1 / 2 : ℝ)) * (∏ i : Fin d, |μOrb i|)) *
          (∏ j : Fin m, |μTrans j|) := by rw [← hpow_detR]
    _ = (2 : ℝ) ^ ((d : ℤ) - 1) * (Veff * Gx)⁻¹ *
          Real.pi ^ (-((d + m : ℕ) : ℝ) - 1 + (d : ℝ) / 2) *
          detR ^ (-(1 / 2 : ℝ)) * absDetL := by dsimp only [absDetL]; ring

end InvariantSzegoPhase

/-! ### 5. Nontrivial Positive & Separating Negative Witnesses -/

section Witnesses

/-- Concrete indefinite-signature `(1, 1)` positive witness (`n = 2`, `μ = ![1, -2]`):
`signatureSzegoPhase μ p q = 0 ↔ p = q`, strict off-diagonal positivity of `im`,
`(negLeviIdx μ).card = 1`, `(posLeviIdx μ).card = 1`, unit trace of `leviNegRankOneProj`, and
`|det(diag μ)| = 2`. -/
theorem exists_signatureSzegoPhase_indefinite_witness :
    Nontrivial ((Fin 2 → ℂ) × ℝ) ∧
    ∃ (μ : Fin 2 → ℝ) (p q : (Fin 2 → ℂ) × ℝ) (hq : (negLeviIdx μ).card = 1),
      (∀ j, μ j ≠ 0) ∧
      (negLeviIdx μ).card = 1 ∧ (posLeviIdx μ).card = 1 ∧
      p ≠ q ∧
      0 < (signatureSzegoPhase μ p q).im ∧
      signatureSzegoPhase μ p q ≠ 0 ∧
      LinearMap.trace ℂ (ExteriorZeroQSpace 2 1) (leviNegRankOneProj μ hq).toLinearMap = 1 ∧
      |Matrix.det (Matrix.diagonal μ)| = 2 := by
  let μ : Fin 2 → ℝ := ![1, -2]
  have hμ : ∀ j : Fin 2, μ j ≠ 0 := by intro j; fin_cases j <;> simp [μ]
  have hneg_eq : negLeviIdx μ = {1} := by ext j; fin_cases j <;> simp [μ]
  have hpos_eq : posLeviIdx μ = {0} := by ext j; fin_cases j <;> simp [μ]
  have hq : (negLeviIdx μ).card = 1 := by rw [hneg_eq]; simp
  have hpos_card : (posLeviIdx μ).card = 1 := by rw [hpos_eq]; simp
  let p : (Fin 2 → ℂ) × ℝ := (![1, 0], 0)
  let q : (Fin 2 → ℂ) × ℝ := (0, 0)
  have hne : p ≠ q := by
    intro h; have h0 := congr_fun (congrArg Prod.fst h) 0; simp [p, q] at h0
  refine ⟨inferInstance, μ, p, q, hq, hμ, hq, hpos_card, hne, ?_, ?_,
    trace_leviNegRankOneProj μ hq, ?_⟩
  · rw [im_signatureSzegoPhase]; simp [μ, p, q, Fin.sum_univ_two]
  · rwa [ne_eq, signatureSzegoPhase_eq_zero_iff hμ]
  · rw [abs_det_leviMatrix_eq_prod_abs]; simp [μ, Fin.prod_univ_two]

/-- Separating negative witness for degenerate Levi forms (`μ 0 = 0`, `μ 1 = 1`):
distinct points `p ≠ q` in `(Fin 2 → ℂ) × ℝ` with `signatureSzegoPhase μ p q = 0`, showing that
nondegeneracy `∀ j, μ j ≠ 0` is sharp in `signatureSzegoPhase_eq_zero_iff`. -/
theorem exists_signatureSzegoPhase_degenerate_counterexample :
    Nontrivial ((Fin 2 → ℂ) × ℝ) ∧
    ∃ (μ : Fin 2 → ℝ) (p q : (Fin 2 → ℂ) × ℝ),
      p ≠ q ∧ signatureSzegoPhase μ p q = 0 := by
  let μ : Fin 2 → ℝ := ![0, 1]
  let p : (Fin 2 → ℂ) × ℝ := (![1, 0], 0)
  let q : (Fin 2 → ℂ) × ℝ := (0, 0)
  have hne : p ≠ q := by
    intro h; have h0 := congr_fun (congrArg Prod.fst h) 0; simp [p, q] at h0
  refine ⟨inferInstance, μ, p, q, hne, ?_⟩
  apply Complex.ext
  · simp [μ, p, q]
  · simp [μ, p, q, Fin.sum_univ_two]

end Witnesses

end Complex
