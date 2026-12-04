module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Frequency-Domain Duhamel Solution Operators and Geometric Matrix Exponential Sums

Exact time-frequency calculus for finite-dimensional complex linear time-invariant (LTI) ODEs
$q'(t) = A q(t) + g(t)$ over uniform discrete time grids $t_j = j \Delta t$
($j \in \mathbb{Z}/N_\omega\mathbb{Z}$), providing reusable infrastructure for spectral proper
orthogonal decomposition (SPOD) and spectral solution operator projection.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.SpectralPod.expStepSum`: finite geometric sum of discrete-time shifted matrix
  exponentials $\sum_{j=0}^{N_\omega - 1} \exp((j \Delta t)(A - s I))$.
* `PaperLib.SpectralPod.duhamelSol`: exact Duhamel variation-of-constants trajectory for
  $q'(t) = A q(t) + g(t)$ with initial value $q(0) = q_0$.

## Main results

* `PaperLib.SpectralPod.one_sub_exp_mul_expStepSum`,
  `PaperLib.SpectralPod.expStepSum_mul_one_sub_exp`: unconditional left and right telescoping
  identities for `PaperLib.SpectralPod.expStepSum`.
* `PaperLib.SpectralPod.exp_smul_sub_smul_one_eq_of_exp_eq_one`,
  `PaperLib.SpectralPod.expStepSum_eq_inv_mul`,
  `PaperLib.SpectralPod.sum_stdAddChar_smul_exp_eq_expStepSum`: periodicity collapse, closed-form
  inverse formula, and identification with `ZMod Nω`-indexed Fourier-weighted sums.
* `PaperLib.SpectralPod.hasDerivAt_duhamelSol`,
  `PaperLib.SpectralPod.eq_duhamelSol_of_hasDerivAt`,
  `PaperLib.SpectralPod.existsUnique_duhamelSol`: global existence and uniqueness for continuous
  forcing `g`.
* `PaperLib.SpectralPod.smul_one_sub_mulVec_integral_exp_smul`,
  `PaperLib.SpectralPod.integral_exp_smul_eq_inv_mulVec`: unconditional and resolvent-inverse
  harmonic Duhamel integral formulas.
* `PaperLib.SpectralPod.dft_exp_smul_mulVec`, `PaperLib.SpectralPod.dft_duhamelSol`: exact
  discrete Fourier transforms of unforced transients and harmonically forced Duhamel trajectories.
* `PaperLib.SpectralPod.hasDerivAt_spectralShift`, `PaperLib.SpectralPod.duhamelSol_spectralShift`,
  `PaperLib.SpectralPod.eq_duhamelSol_spectralShift_of_hasDerivAt`: spectral-shift invariance
  under $A \mapsto A - \alpha I$, $g(t) \mapsto g(t) + \alpha q(t)$.

## References

* A. Towne, O. T. Schmidt, and T. Colonius, *Spectral proper orthogonal decomposition and its
  relationship to dynamic mode decomposition and resolvent analysis*, Journal of Fluid Mechanics
  847 (2018), 821–867, `doi:10.1017/jfm.2018.283`.
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II*, Springer Series in
  Computational Mathematics, Springer Berlin Heidelberg, 1996, `doi:10.1007/978-3-642-05221-7`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013, `doi:10.56021/9781421407944`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, SIAM, Philadelphia, PA, 1997,
  `doi:10.1137/1.9780898719574`.

## Tags

SPOD, Duhamel formula, matrix exponential, discrete Fourier transform, resolvent, model reduction
-/

open MeasureTheory NormedSpace
open scoped BigOperators Matrix ZMod

namespace PaperLib.SpectralPod

public section

/-! ### 1. Geometric Sum of Matrix Exponentials -/

section ExpStepSum

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exp_smul_one_eq (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix n n ℂ)) = Complex.exp c • (1 : Matrix n n ℂ) := by
  have hdiag : c • (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  split_ifs <;> simp

private lemma commute_smul_one_left (A : Matrix n n ℂ) (c : ℂ) :
    Commute (c • (1 : Matrix n n ℂ)) A := by
  rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

private lemma commute_smul_one_right (A : Matrix n n ℂ) (c : ℂ) :
    Commute A (c • (1 : Matrix n n ℂ)) :=
  (commute_smul_one_left A c).symm

/-- Finite geometric sum of discrete-time shifted matrix exponentials:
`∑ j ∈ Finset.range Nω, NormedSpace.exp (((j : ℝ) * Δt : ℂ) • (A - s • 1))`. -/
noncomputable def expStepSum (A : Matrix n n ℂ) (s : ℂ) (Δt : ℝ) (Nω : ℕ) : Matrix n n ℂ :=
  ∑ j ∈ Finset.range Nω, NormedSpace.exp (((j : ℝ) * Δt : ℂ) • (A - s • 1))

/-- Definitional formula for `PaperLib.SpectralPod.expStepSum`. -/
theorem expStepSum_def (A : Matrix n n ℂ) (s : ℂ) (Δt : ℝ) (Nω : ℕ) :
    expStepSum A s Δt Nω =
      ∑ j ∈ Finset.range Nω, NormedSpace.exp (((j : ℝ) * Δt : ℂ) • (A - s • 1)) := by
  rfl

/-- Zero-step geometric matrix exponential sum vanishes. -/
@[simp, grind =]
theorem expStepSum_zero (A : Matrix n n ℂ) (s : ℂ) (Δt : ℝ) :
    expStepSum A s Δt 0 = 0 := by
  simp [expStepSum_def]

/-- Inductive step formula for `PaperLib.SpectralPod.expStepSum`. -/
theorem expStepSum_succ (A : Matrix n n ℂ) (s : ℂ) (Δt : ℝ) (Nω : ℕ) :
    expStepSum A s Δt (Nω + 1) =
      expStepSum A s Δt Nω + NormedSpace.exp (((Nω : ℝ) * Δt : ℂ) • (A - s • 1)) := by
  simp [expStepSum_def, Finset.sum_range_succ]

private lemma exp_step_pow_eq (B : Matrix n n ℂ) (Δt : ℝ) (j : ℕ) :
    NormedSpace.exp (((j : ℝ) * Δt : ℂ) • B) =
      (NormedSpace.exp ((Δt : ℂ) • B)) ^ j := by
  have hsmul : (((j : ℝ) * Δt : ℂ) • B) = j • ((Δt : ℂ) • B) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ j, smul_smul]
    push_cast
    rfl
  rw [hsmul, Matrix.exp_nsmul]

/-- Unconditional left telescoping identity for `PaperLib.SpectralPod.expStepSum`. -/
theorem one_sub_exp_mul_expStepSum (A : Matrix n n ℂ) (s : ℂ) (Δt : ℝ) (Nω : ℕ) :
    (1 - NormedSpace.exp ((Δt : ℂ) • (A - s • 1))) * expStepSum A s Δt Nω =
      1 - NormedSpace.exp (((Nω : ℝ) * Δt : ℂ) • (A - s • 1)) := by
  induction Nω with
  | zero => simp
  | succ m ih =>
    rw [expStepSum_succ, mul_add, ih, exp_step_pow_eq (A - s • 1) Δt m,
      exp_step_pow_eq (A - s • 1) Δt (m + 1), sub_mul, one_mul, pow_succ']
    abel

/-- Unconditional right telescoping identity for `PaperLib.SpectralPod.expStepSum`. -/
theorem expStepSum_mul_one_sub_exp (A : Matrix n n ℂ) (s : ℂ) (Δt : ℝ) (Nω : ℕ) :
    expStepSum A s Δt Nω * (1 - NormedSpace.exp ((Δt : ℂ) • (A - s • 1))) =
      1 - NormedSpace.exp (((Nω : ℝ) * Δt : ℂ) • (A - s • 1)) := by
  induction Nω with
  | zero => simp
  | succ m ih =>
    rw [expStepSum_succ, add_mul, ih, exp_step_pow_eq (A - s • 1) Δt m,
      exp_step_pow_eq (A - s • 1) Δt (m + 1), mul_sub, mul_one, pow_succ]
    abel

/-- When `Complex.exp (s * ((Nω : ℝ) * Δt)) = 1`, the period-`Nω * Δt` shifted exponential
reduces to the unshifted matrix exponential. -/
theorem exp_smul_sub_smul_one_eq_of_exp_eq_one (A : Matrix n n ℂ) (s : ℂ) (Δt : ℝ) (Nω : ℕ)
    (hper : Complex.exp (s * ((Nω : ℝ) * Δt)) = 1) :
    NormedSpace.exp (((Nω : ℝ) * Δt : ℂ) • (A - s • 1)) =
      NormedSpace.exp (((Nω : ℝ) * Δt : ℂ) • A) := by
  set T : ℂ := ((Nω : ℝ) * Δt : ℂ)
  have hsplit : T • (A - s • (1 : Matrix n n ℂ)) =
      T • A + (-(s * T)) • (1 : Matrix n n ℂ) := by
    rw [smul_sub, sub_eq_add_neg, smul_smul, ← neg_smul, mul_comm T s]
  have hcomm : Commute (T • A) ((-(s * T)) • (1 : Matrix n n ℂ)) :=
    commute_smul_one_right (T • A) (-(s * T))
  have hexp1 : Complex.exp (-(s * T)) = 1 := by
    rw [Complex.exp_neg, hper, inv_one]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_eq, hexp1, one_smul, mul_one]

/-- Closed-form inverse formula for `PaperLib.SpectralPod.expStepSum` under invertibility of
`1 - exp (Δt • (A - s • 1))` and periodicity `Complex.exp (s * (Nω * Δt)) = 1`. -/
theorem expStepSum_eq_inv_mul (A : Matrix n n ℂ) (s : ℂ) (Δt : ℝ) (Nω : ℕ)
    (hunit : IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - s • 1))))
    (hper : Complex.exp (s * ((Nω : ℝ) * Δt)) = 1) :
    expStepSum A s Δt Nω =
      (1 - NormedSpace.exp ((Δt : ℂ) • (A - s • 1)))⁻¹ *
        (1 - NormedSpace.exp (((Nω : ℝ) * Δt : ℂ) • A)) := by
  have hdet : IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - s • 1))).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have htele := one_sub_exp_mul_expStepSum A s Δt Nω
  rw [exp_smul_sub_smul_one_eq_of_exp_eq_one A s Δt Nω hper] at htele
  calc expStepSum A s Δt Nω
      = (1 - NormedSpace.exp ((Δt : ℂ) • (A - s • 1)))⁻¹ *
          ((1 - NormedSpace.exp ((Δt : ℂ) • (A - s • 1))) * expStepSum A s Δt Nω) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (1 - NormedSpace.exp ((Δt : ℂ) • (A - s • 1)))⁻¹ *
          (1 - NormedSpace.exp (((Nω : ℝ) * Δt : ℂ) • A)) := by
        rw [htele]

/-- Identification of the `ZMod Nω`-indexed Fourier-weighted matrix exponential sum with
`PaperLib.SpectralPod.expStepSum`. -/
theorem sum_stdAddChar_smul_exp_eq_expStepSum {Nω : ℕ} [NeZero Nω]
    (A : Matrix n n ℂ) (s : ℂ) (Δt : ℝ) (k : ZMod Nω)
    (hchar : ∀ j : ZMod Nω,
      Complex.exp (-s * ((j.val : ℝ) * Δt)) = ZMod.stdAddChar (-(j * k))) :
    ∑ j : ZMod Nω, ZMod.stdAddChar (-(j * k)) •
        NormedSpace.exp (((j.val : ℝ) * Δt : ℂ) • A) =
      expStepSum A s Δt Nω := by
  have hterm (j : ZMod Nω) :
      ZMod.stdAddChar (-(j * k)) • NormedSpace.exp (((j.val : ℝ) * Δt : ℂ) • A) =
        NormedSpace.exp (((j.val : ℝ) * Δt : ℂ) • (A - s • 1)) := by
    have hsplit : (((j.val : ℝ) * Δt : ℂ) • (A - s • (1 : Matrix n n ℂ))) =
        (-s * ((j.val : ℝ) * Δt)) • (1 : Matrix n n ℂ) +
          (((j.val : ℝ) * Δt : ℂ) • A) := by
      rw [smul_sub, sub_eq_add_neg, add_comm, smul_smul, ← neg_smul]
      congr 2
      ring
    have hcomm : Commute ((-s * ((j.val : ℝ) * Δt)) • (1 : Matrix n n ℂ))
        (((j.val : ℝ) * Δt : ℂ) • A) :=
      commute_smul_one_left (((j.val : ℝ) * Δt : ℂ) • A) (-s * ((j.val : ℝ) * Δt))
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_eq, hchar j,
      Matrix.smul_mul, Matrix.one_mul]
  simp_rw [hterm]
  rw [expStepSum_def]
  refine Finset.sum_bij (fun j _ ↦ j.val) (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j))
    (fun j₁ _ j₂ _ h ↦ ZMod.val_injective Nω h) ?_ (fun _ _ ↦ rfl)
  intro m hm
  refine ⟨(m : ZMod Nω), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩

end ExpStepSum

/-! ### 2. Duhamel Solution Operator and Harmonic Integral Identities -/

section DuhamelAux

private lemma exp_real_smul_eq_coe {n : Type*} (r : ℝ) (M : Matrix n n ℂ) :
    ((r : ℂ) • M) = r • M := by
  ext i j
  simp [RCLike.real_smul_eq_coe_mul]

section MulVecCLM

variable {n : Type*} [Fintype n]

private noncomputable def mulVecCLM (M : Matrix n n ℂ) : (n → ℂ) →L[ℝ] (n → ℂ) :=
  (M.mulVecLin.restrictScalars ℝ).toContinuousLinearMap

private lemma mulVecCLM_apply (M : Matrix n n ℂ) (v : n → ℂ) :
    mulVecCLM M v = M *ᵥ v :=
  rfl

private lemma mulVecCLM_smul (r : ℝ) (M : Matrix n n ℂ) :
    mulVecCLM (r • M) = r • mulVecCLM M := by
  ext v i
  exact congrFun (Matrix.smul_mulVec r M v) i

private lemma mulVecCLM_exp [DecidableEq n] (M : Matrix n n ℂ) :
    mulVecCLM (NormedSpace.exp M) = NormedSpace.exp (mulVecCLM M) := by
  ext v i
  have hL : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • ((M ^ k) *ᵥ v) i)
      ((NormedSpace.exp M *ᵥ v) i) := by
    have hterm (j : n) : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • ((M ^ k) i j * v j))
        (NormedSpace.exp M i j * v j) := by
      have h1 := (Matrix.exp_series_hasSum_exp_apply M i j).mul_right (v j)
      refine h1.congr_fun fun k ↦ ?_
      rw [Complex.real_smul, Rat.smul_def]
      push_cast
      ring
    have hsum := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    refine hsum.congr_fun fun k ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.smul_sum]
  have hR : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • ((M ^ k) *ᵥ v) i)
      ((NormedSpace.exp (mulVecCLM M) v) i) := by
    let eval : ((n → ℂ) →L[ℝ] (n → ℂ)) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).comp
        (ContinuousLinearMap.apply ℝ (n → ℂ) v)
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (mulVecCLM M)).mapL eval
    refine h1.congr_fun fun k ↦ ?_
    have hpow : (((mulVecCLM M) ^ k) v) = (M ^ k) *ᵥ v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change mulVecCLM M (((mulVecCLM M) ^ k) v) = _
        rw [ih, mulVecCLM_apply, Matrix.mulVec_mulVec, ← pow_succ']
    dsimp only [eval]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.apply_apply, ← hpow]
    rfl
  exact hL.unique hR

end MulVecCLM

end DuhamelAux

section Duhamel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact Duhamel variation-of-constants solution operator for `q'(t) = A q(t) + g(t)` with
initial condition `q(0) = q₀`. -/
noncomputable def duhamelSol (A : Matrix n n ℂ) (q₀ : n → ℂ) (g : ℝ → n → ℂ) (t : ℝ) :
    n → ℂ :=
  NormedSpace.exp ((t : ℂ) • A) *ᵥ q₀ +
    ∫ t' in (0 : ℝ)..t, NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ g t'

/-- Definitional formula for `PaperLib.SpectralPod.duhamelSol`. -/
theorem duhamelSol_def (A : Matrix n n ℂ) (q₀ : n → ℂ) (g : ℝ → n → ℂ) (t : ℝ) :
    duhamelSol A q₀ g t =
      NormedSpace.exp ((t : ℂ) • A) *ᵥ q₀ +
        ∫ t' in (0 : ℝ)..t, NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ g t' := by
  rfl

/-- Evaluation of `PaperLib.SpectralPod.duhamelSol` at `t = 0` recovers the initial condition
`q₀`. -/
@[simp, grind =]
theorem duhamelSol_zero (A : Matrix n n ℂ) (q₀ : n → ℂ) (g : ℝ → n → ℂ) :
    duhamelSol A q₀ g 0 = q₀ := by
  simp [duhamelSol_def]

/-- Under zero forcing, `PaperLib.SpectralPod.duhamelSol` reduces to the homogeneous exponential
flow. -/
@[simp, grind =]
theorem duhamelSol_zero_forcing (A : Matrix n n ℂ) (q₀ : n → ℂ) (t : ℝ) :
    duhamelSol A q₀ 0 t = NormedSpace.exp ((t : ℂ) • A) *ᵥ q₀ := by
  simp [duhamelSol_def]

private lemma duhamelSol_eq_clm (A : Matrix n n ℂ) (q₀ : n → ℂ) (g : ℝ → n → ℂ) (t : ℝ) :
    duhamelSol A q₀ g t =
      NormedSpace.exp (t • mulVecCLM A) q₀ +
        ∫ t' in (0 : ℝ)..t, NormedSpace.exp ((t - t') • mulVecCLM A) (g t') := by
  rw [duhamelSol_def, exp_real_smul_eq_coe t A, ← mulVecCLM_apply, mulVecCLM_exp, mulVecCLM_smul]
  congr 2
  ext t' i
  rw [← Complex.ofReal_sub, exp_real_smul_eq_coe (t - t') A, ← mulVecCLM_apply, mulVecCLM_exp,
    mulVecCLM_smul]

private lemma duhamelSol_eq_clm_integrating_factor (A : Matrix n n ℂ) (q₀ : n → ℂ)
    {g : ℝ → n → ℂ} (hg : Continuous g) (t : ℝ) :
    duhamelSol A q₀ g t =
      NormedSpace.exp (t • mulVecCLM A)
        (q₀ + ∫ t' in (0 : ℝ)..t, NormedSpace.exp ((-t') • mulVecCLM A) (g t')) := by
  let B := mulVecCLM A
  have hint : IntervalIntegrable (fun t' ↦ NormedSpace.exp ((-t') • B) (g t')) volume 0 t :=
    (((differentiable_exp_smul_const ℝ B).continuous.comp continuous_neg).clm_apply hg
      |>.intervalIntegrable 0 t)
  have hrew : (fun t' : ℝ ↦ NormedSpace.exp ((t - t') • B) (g t')) =
      fun t' ↦ NormedSpace.exp (t • B) (NormedSpace.exp ((-t') • B) (g t')) := by
    funext t'
    rw [← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]
  rw [duhamelSol_eq_clm, hrew, (NormedSpace.exp (t • B)).intervalIntegral_comp_comm hint,
    ← map_add]

/-- The Duhamel solution `PaperLib.SpectralPod.duhamelSol A q₀ g` satisfies
`q'(t) = A *ᵥ q(t) + g(t)` everywhere whenever `g` is continuous. -/
theorem hasDerivAt_duhamelSol (A : Matrix n n ℂ) (q₀ : n → ℂ) {g : ℝ → n → ℂ}
    (hg : Continuous g) (t : ℝ) :
    HasDerivAt (duhamelSol A q₀ g) (A *ᵥ duhamelSol A q₀ g t + g t) t := by
  let B := mulVecCLM A
  let h : ℝ → n → ℂ := fun t' ↦ NormedSpace.exp ((-t') • B) (g t')
  have hh : Continuous h :=
    ((differentiable_exp_smul_const ℝ B).continuous.comp continuous_neg).clm_apply hg
  have hi : HasDerivAt (fun u ↦ ∫ t' in (0 : ℝ)..u, h t') (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 t)
      hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
  have hinv (z : n → ℂ) : NormedSpace.exp (t • B) (NormedSpace.exp ((-t) • B) z) = z := by
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
      one_apply_eq_self]
  have hderiv := (hasDerivAt_exp_smul_const' B t).clm_apply ((hasDerivAt_const t q₀).add hi)
  have hfun : duhamelSol A q₀ g =
      fun u ↦ NormedSpace.exp (u • B) (q₀ + ∫ t' in (0 : ℝ)..u, h t') :=
    funext (duhamelSol_eq_clm_integrating_factor A q₀ hg)
  rw [hfun]
  refine hderiv.congr_deriv ?_
  change B (NormedSpace.exp (t • B) (q₀ + ∫ t' in (0 : ℝ)..t, h t')) +
      NormedSpace.exp (t • B) (0 + h t) = _
  rw [zero_add, hinv]
  simp only [map_add]
  rw [Matrix.mulVec_add]
  rfl

/-- Any global solution of `q'(t) = A *ᵥ q(t) + g(t)` with `q(0) = q₀` agrees with
`PaperLib.SpectralPod.duhamelSol A q₀ g`. -/
theorem eq_duhamelSol_of_hasDerivAt (A : Matrix n n ℂ) (q₀ : n → ℂ) {g : ℝ → n → ℂ}
    (hg : Continuous g) {q : ℝ → n → ℂ} (hq0 : q 0 = q₀)
    (hq : ∀ t : ℝ, HasDerivAt q (A *ᵥ q t + g t) t) :
    q = duhamelSol A q₀ g := by
  let B := mulVecCLM A
  obtain ⟨u, _, hu_uniq⟩ := ContinuousLinearMap.existsUnique_hasDerivAt_add B hg q₀ 0
  have hq_eq : q = u := hu_uniq q ⟨hq0, hq⟩
  have hd_eq : duhamelSol A q₀ g = u :=
    hu_uniq (duhamelSol A q₀ g) ⟨duhamelSol_zero A q₀ g, hasDerivAt_duhamelSol A q₀ hg⟩
  exact hq_eq.trans hd_eq.symm

omit [DecidableEq n] in
/-- Existence and uniqueness of global classical solutions to `q'(t) = A *ᵥ q(t) + g(t)` with
`q(0) = q₀` for continuous forcing `g`. -/
theorem existsUnique_duhamelSol (A : Matrix n n ℂ) (q₀ : n → ℂ) {g : ℝ → n → ℂ}
    (hg : Continuous g) :
    ∃! q : ℝ → n → ℂ, q 0 = q₀ ∧ ∀ t : ℝ, HasDerivAt q (A *ᵥ q t + g t) t := by
  classical
  exact ⟨duhamelSol A q₀ g, ⟨duhamelSol_zero A q₀ g, hasDerivAt_duhamelSol A q₀ hg⟩,
    fun _ ⟨hq0, hq⟩ ↦ eq_duhamelSol_of_hasDerivAt A q₀ hg hq0 hq⟩

private lemma hasDerivAt_exp_sub_smul_mulVec (A : Matrix n n ℂ) (s : ℂ) (v : n → ℂ) (t t' : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ NormedSpace.exp (((t - u) : ℂ) • A) *ᵥ (Complex.exp (s * u) • v))
      ((s • 1 - A) *ᵥ (NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ (Complex.exp (s * t') • v)))
      t' := by
  let B := mulVecCLM A
  have hexp_clm : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • B))
      (-(B * NormedSpace.exp ((t - t') • B))) t' := by
    have hlin : HasDerivAt (fun u : ℝ ↦ t - u) (-1) t' := (hasDerivAt_id t').const_sub t
    have hcomp := (hasDerivAt_exp_smul_const' B (t - t')).scomp t' hlin
    simpa [Function.comp_def] using hcomp
  have hexp_vec : HasDerivAt (fun u : ℝ ↦ Complex.exp (s * u) • v)
      ((s * Complex.exp (s * t')) • v) t' := by
    have harg : HasDerivAt (fun u : ℝ ↦ s * (u : ℂ)) s t' := by
      have hof : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t' := Complex.ofRealCLM.hasDerivAt
      simpa using hof.const_mul s
    have hcexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (s * (u : ℂ)))
        (Complex.exp (s * (t' : ℂ)) * s) t' :=
      (Complex.hasDerivAt_exp (s * (t' : ℂ))).comp t' harg
    simpa [mul_comm] using hcexp.smul_const v
  have hfun : (fun u : ℝ ↦ NormedSpace.exp (((t - u) : ℂ) • A) *ᵥ (Complex.exp (s * u) • v)) =
      fun u : ℝ ↦ NormedSpace.exp ((t - u) • B) (Complex.exp (s * u) • v) := by
    funext u
    rw [← Complex.ofReal_sub, exp_real_smul_eq_coe (t - u) A, ← mulVecCLM_apply, mulVecCLM_exp,
      mulVecCLM_smul]
  rw [hfun]
  refine (hexp_clm.clm_apply hexp_vec).congr_deriv ?_
  have hcomm : NormedSpace.exp ((t - t') • B) (s • (Complex.exp (s * t') • v)) =
      s • (NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ (Complex.exp (s * t') • v)) := by
    rw [← mulVecCLM_smul, ← mulVecCLM_exp, ← exp_real_smul_eq_coe (t - t') A, Complex.ofReal_sub]
    exact Matrix.mulVec_smul _ _ _
  have hB : B (NormedSpace.exp ((t - t') • B) (Complex.exp (s * t') • v)) =
      A *ᵥ (NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ (Complex.exp (s * t') • v)) := by
    rw [← mulVecCLM_smul, ← mulVecCLM_exp, ← exp_real_smul_eq_coe (t - t') A, Complex.ofReal_sub]
    rfl
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, mul_smul]
  change -(B (NormedSpace.exp ((t - t') • B) (Complex.exp (s * t') • v))) +
      NormedSpace.exp ((t - t') • B) (s • (Complex.exp (s * t') • v)) = _
  rw [hB, hcomm, add_comm, ← sub_eq_add_neg]

/-- Unconditional integration-by-parts / resolvent identity for harmonic Duhamel integrals:
`(s • 1 - A) *ᵥ ∫₀ᵗ exp ((t - t') • A) *ᵥ (exp (s * t') • v) dt'` equals
`(exp (s * t) • 1 - exp (t • A)) *ᵥ v`. -/
theorem smul_one_sub_mulVec_integral_exp_smul (A : Matrix n n ℂ) (s : ℂ) (v : n → ℂ) (t : ℝ) :
    (s • 1 - A) *ᵥ
        (∫ t' in (0 : ℝ)..t, NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ (Complex.exp (s * t') • v)) =
      (Complex.exp (s * t) • 1 - NormedSpace.exp ((t : ℂ) • A)) *ᵥ v := by
  let G : ℝ → n → ℂ :=
    fun u ↦ NormedSpace.exp (((t - u) : ℂ) • A) *ᵥ (Complex.exp (s * u) • v)
  have hderiv : ∀ u : ℝ, HasDerivAt G ((s • 1 - A) *ᵥ G u) u :=
    hasDerivAt_exp_sub_smul_mulVec A s v t
  have hcont : Continuous fun u : ℝ ↦ (s • 1 - A) *ᵥ G u :=
    continuous_iff_continuousAt.mpr fun u ↦
      (mulVecCLM (s • 1 - A)).continuous.continuousAt.comp (hderiv u).continuousAt
  have hcomm : (s • 1 - A) *ᵥ (∫ u in (0 : ℝ)..t, G u) = ∫ u in (0 : ℝ)..t, (s • 1 - A) *ᵥ G u := by
    have hcontG : Continuous G :=
      continuous_iff_continuousAt.mpr fun u ↦ (hderiv u).continuousAt
    exact ((mulVecCLM (s • 1 - A)).intervalIntegral_comp_comm
      (hcontG.intervalIntegrable (μ := volume) 0 t)).symm
  rw [hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    (hcont.intervalIntegrable (μ := volume) 0 t)]
  simp only [G, sub_self, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
    sub_zero, mul_zero, Complex.exp_zero, one_smul, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- Closed-form resolvent evaluation of the harmonic Duhamel integral whenever
`IsUnit (s • 1 - A)`. -/
theorem integral_exp_smul_eq_inv_mulVec (A : Matrix n n ℂ) (s : ℂ) (v : n → ℂ) (t : ℝ)
    (hunit : IsUnit (s • 1 - A)) :
    ∫ t' in (0 : ℝ)..t,
        NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ (Complex.exp (s * t') • v) =
      (s • 1 - A)⁻¹ *ᵥ ((Complex.exp (s * t) • 1 - NormedSpace.exp ((t : ℂ) • A)) *ᵥ v) := by
  have hdet : IsUnit (s • 1 - A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  calc ∫ t' in (0 : ℝ)..t,
          NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ (Complex.exp (s * t') • v)
      = ((s • 1 - A)⁻¹ * (s • 1 - A)) *ᵥ
          ∫ t' in (0 : ℝ)..t,
            NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ (Complex.exp (s * t') • v) := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (s • 1 - A)⁻¹ *ᵥ ((s • 1 - A) *ᵥ
          ∫ t' in (0 : ℝ)..t,
            NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ (Complex.exp (s * t') • v)) := by
        rw [Matrix.mulVec_mulVec]
    _ = (s • 1 - A)⁻¹ *ᵥ ((Complex.exp (s * t) • 1 - NormedSpace.exp ((t : ℂ) • A)) *ᵥ v) := by
        rw [smul_one_sub_mulVec_integral_exp_smul]

end Duhamel

/-! ### 3. Exact DFT of the LTI Duhamel Solution Operator and Spectral Shift -/

section FrequencyDFT

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exp_neg_I_mul_freq_eq {Nω : ℕ} [NeZero Nω] (Δt : ℝ) (ω : ZMod Nω → ℝ)
    (hω_char : ∀ k j : ZMod Nω,
      Complex.exp (Complex.I * ω k * ((j.val : ℝ) * Δt)) = ZMod.stdAddChar (j * k))
    (k j : ZMod Nω) :
    Complex.exp (-(Complex.I * ω k) * ((j.val : ℝ) * Δt)) = ZMod.stdAddChar (-(j * k)) := by
  rw [neg_mul, Complex.exp_neg, hω_char k j]
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

/-- Exact discrete Fourier transform of the unforced linear transient
`j ↦ exp ((j * Δt) • A) *ᵥ v₀`. -/
theorem dft_exp_smul_mulVec {Nω : ℕ} [NeZero Nω] (A : Matrix n n ℂ)
    (Δt : ℝ) (ω : ZMod Nω → ℝ)
    (hω_char : ∀ l j : ZMod Nω,
      Complex.exp (Complex.I * ω l * ((j.val : ℝ) * Δt)) = ZMod.stdAddChar (j * l))
    (hω_per : ∀ l : ZMod Nω, Complex.exp (Complex.I * ω l * ((Nω : ℝ) * Δt)) = 1)
    (v₀ : n → ℂ) (k : ZMod Nω)
    (hGeom : IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * ω k) • 1)))) :
    𝓕 (fun j : ZMod Nω ↦ NormedSpace.exp (((j.val : ℝ) * Δt : ℂ) • A) *ᵥ v₀) k =
      ((1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * ω k) • 1)))⁻¹ *
        (1 - NormedSpace.exp (((Nω : ℝ) * Δt : ℂ) • A))) *ᵥ v₀ := by
  rw [ZMod.dft_apply]
  have hsmul (j : ZMod Nω) :
      ZMod.stdAddChar (-(j * k)) • (NormedSpace.exp (((j.val : ℝ) * Δt : ℂ) • A) *ᵥ v₀) =
        (ZMod.stdAddChar (-(j * k)) • NormedSpace.exp (((j.val : ℝ) * Δt : ℂ) • A)) *ᵥ v₀ := by
    rw [Matrix.smul_mulVec]
  simp_rw [hsmul]
  rw [← Matrix.sum_mulVec, sum_stdAddChar_smul_exp_eq_expStepSum A (Complex.I * ω k) Δt k
      (exp_neg_I_mul_freq_eq Δt ω hω_char k),
    expStepSum_eq_inv_mul A (Complex.I * ω k) Δt Nω hGeom (hω_per k)]

private lemma resolvent_mul_exp_comm (A : Matrix n n ℂ) (s t : ℂ) (hunit : IsUnit (s • 1 - A)) :
    (s • 1 - A)⁻¹ * NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * (s • 1 - A)⁻¹ := by
  have hdet : IsUnit (s • 1 - A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hcommA : Commute (NormedSpace.exp (t • A)) (s • 1 - A) :=
    ((commute_smul_one_right A s).sub_right (Commute.refl A)).smul_left t |>.exp_left
  calc (s • 1 - A)⁻¹ * NormedSpace.exp (t • A)
      = (s • 1 - A)⁻¹ * (NormedSpace.exp (t • A) * ((s • 1 - A) * (s • 1 - A)⁻¹)) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (s • 1 - A)⁻¹ * ((NormedSpace.exp (t • A) * (s • 1 - A)) * (s • 1 - A)⁻¹) := by
        rw [Matrix.mul_assoc]
    _ = (s • 1 - A)⁻¹ * (((s • 1 - A) * NormedSpace.exp (t • A)) * (s • 1 - A)⁻¹) := by
        rw [hcommA.eq]
    _ = ((s • 1 - A)⁻¹ * (s • 1 - A)) * (NormedSpace.exp (t • A) * (s • 1 - A)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp (t • A) * (s • 1 - A)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Exact discrete Fourier transform of the harmonically forced LTI Duhamel solution operator:
when `g(t) = Nω⁻¹ • ∑ l, exp (I * ω l * t) • ghat l`, `R l = ((I * ω l) • 1 - A)⁻¹`, and
all resolvents and geometric differences are invertible,
`𝓕 (j ↦ duhamelSol A q₀ g (j * Δt)) k` equals
`R k *ᵥ ghat k + ((I - exp (Δt (A - I ω_k I)))⁻¹ * (I - exp (Nω Δt A))) *ᵥ`
`(q₀ - Nω⁻¹ • ∑ l, R l *ᵥ ghat l)`. -/
theorem dft_duhamelSol {Nω : ℕ} [NeZero Nω] (A : Matrix n n ℂ)
    (Δt : ℝ) (ω : ZMod Nω → ℝ)
    (hω_char : ∀ l j : ZMod Nω,
      Complex.exp (Complex.I * ω l * ((j.val : ℝ) * Δt)) = ZMod.stdAddChar (j * l))
    (hω_per : ∀ l : ZMod Nω, Complex.exp (Complex.I * ω l * ((Nω : ℝ) * Δt)) = 1)
    (q₀ : n → ℂ) (ghat : ZMod Nω → n → ℂ) (g : ℝ → n → ℂ)
    (hg : ∀ t : ℝ, g t = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * ω l * t) • ghat l)
    (hRes : ∀ l : ZMod Nω, IsUnit ((Complex.I * ω l) • 1 - A))
    (hGeom : ∀ l : ZMod Nω,
      IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * ω l) • 1))))
    (k : ZMod Nω) :
    𝓕 (fun j : ZMod Nω ↦ duhamelSol A q₀ g ((j.val : ℝ) * Δt)) k =
      ((Complex.I * ω k) • 1 - A)⁻¹ *ᵥ ghat k +
        ((1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * ω k) • 1)))⁻¹ *
          (1 - NormedSpace.exp (((Nω : ℝ) * Δt : ℂ) • A))) *ᵥ
            (q₀ - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, ((Complex.I * ω l) • 1 - A)⁻¹ *ᵥ ghat l) := by
  let R : ZMod Nω → Matrix n n ℂ := fun l ↦ ((Complex.I * ω l) • 1 - A)⁻¹
  let v₀ : n → ℂ := q₀ - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, R l *ᵥ ghat l
  have hpoint (j : ZMod Nω) :
      duhamelSol A q₀ g ((j.val : ℝ) * Δt) =
        𝓕⁻ (fun l ↦ R l *ᵥ ghat l) j +
          NormedSpace.exp (((j.val : ℝ) * Δt : ℂ) • A) *ᵥ v₀ := by
    let t : ℝ := (j.val : ℝ) * Δt
    have hint_term (l : ZMod Nω) : IntervalIntegrable
        (fun t' : ℝ ↦ NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ
          (Complex.exp (Complex.I * ω l * t') • ghat l)) volume 0 t := by
      have hderiv := hasDerivAt_exp_sub_smul_mulVec A (Complex.I * ω l) (ghat l) t
      exact (continuous_iff_continuousAt.mpr fun u ↦ (hderiv u).continuousAt).intervalIntegrable 0 t
    have hsplit_int :
        (∫ t' in (0 : ℝ)..t, NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ g t') =
          (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω,
            (ZMod.stdAddChar (l * j) • (R l *ᵥ ghat l) -
              NormedSpace.exp ((t : ℂ) • A) *ᵥ (R l *ᵥ ghat l)) := by
      have hrew : (fun t' : ℝ ↦ NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ g t') =
          fun t' : ℝ ↦ (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω,
            NormedSpace.exp (((t - t') : ℂ) • A) *ᵥ
              (Complex.exp (Complex.I * ω l * t') • ghat l) := by
        funext t'
        rw [hg t', Matrix.mulVec_smul, Matrix.mulVec_sum]
      rw [hrew, intervalIntegral.integral_smul,
        intervalIntegral.integral_finsetSum (fun l _ ↦ hint_term l)]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_exp_smul_eq_inv_mulVec A (Complex.I * ω l) (ghat l) t (hRes l)]
      have ht_coe : (t : ℂ) = ((j.val : ℝ) : ℂ) * (Δt : ℂ) := Complex.ofReal_mul _ _
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_smul, ht_coe, hω_char l j, mul_comm j l]
      have hcomm := resolvent_mul_exp_comm A (Complex.I * ω l) (t : ℂ) (hRes l)
      dsimp only [R]
      rw [Matrix.mulVec_mulVec, ← ht_coe, hcomm, ← Matrix.mulVec_mulVec]
    rw [duhamelSol_def, hsplit_int, ZMod.invDFT_apply]
    simp only [Finset.sum_sub_distrib, smul_sub, Matrix.mulVec_sum, Matrix.mulVec_smul,
      Matrix.mulVec_sub, v₀]
    have ht_eq : (t : ℂ) = ((j.val : ℝ) : ℂ) * (Δt : ℂ) := Complex.ofReal_mul _ _
    rw [ht_eq, sub_eq_add_neg, add_left_comm, ← sub_eq_add_neg]
  have hfun : (fun j : ZMod Nω ↦ duhamelSol A q₀ g ((j.val : ℝ) * Δt)) =
      𝓕⁻ (fun l ↦ R l *ᵥ ghat l) +
        fun j : ZMod Nω ↦ NormedSpace.exp (((j.val : ℝ) * Δt : ℂ) • A) *ᵥ v₀ := by
    funext j
    exact hpoint j
  rw [hfun, ZMod.dft.map_add, Pi.add_apply, ZMod.dft.apply_symm_apply,
    dft_exp_smul_mulVec A Δt ω hω_char hω_per v₀ k (hGeom k)]

/-- Spectral-shift derivative identity: any solution of `q'(t) = A *ᵥ q(t) + g(t)` simultaneously
solves `q'(t) = (A - α • 1) *ᵥ q(t) + (g(t) + α • q(t))`. -/
theorem hasDerivAt_spectralShift (A : Matrix n n ℂ) (α : ℂ) {q g : ℝ → n → ℂ}
    (hq : ∀ t : ℝ, HasDerivAt q (A *ᵥ q t + g t) t) (t : ℝ) :
    HasDerivAt q ((A - α • 1) *ᵥ q t + (g t + α • q t)) t := by
  refine (hq t).congr_deriv ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  abel

/-- Spectral-shift invariance of `PaperLib.SpectralPod.duhamelSol`: shifting `A ↦ A - α • 1` while
adding `α • duhamelSol A q₀ g` to the forcing preserves the exact Duhamel trajectory. -/
theorem duhamelSol_spectralShift (A : Matrix n n ℂ) (α : ℂ) (q₀ : n → ℂ) {g : ℝ → n → ℂ}
    (hg : Continuous g) (t : ℝ) :
    duhamelSol A q₀ g t =
      duhamelSol (A - α • 1) q₀ (fun s ↦ g s + α • duhamelSol A q₀ g s) t := by
  have hderiv := hasDerivAt_duhamelSol A q₀ hg
  have hcont_q : Continuous (duhamelSol A q₀ g) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt
  have hcont_g' : Continuous (fun s ↦ g s + α • duhamelSol A q₀ g s) :=
    hg.add (hcont_q.const_smul α)
  have heq := eq_duhamelSol_of_hasDerivAt (A - α • 1) q₀ hcont_g' (duhamelSol_zero A q₀ g)
    (hasDerivAt_spectralShift A α hderiv)
  exact congrFun heq t

/-- Combined spectral-shift invariance for an arbitrary global ODE solution `q` with `q(0) = q₀`. -/
theorem eq_duhamelSol_spectralShift_of_hasDerivAt (A : Matrix n n ℂ) (α : ℂ) (q₀ : n → ℂ)
    {q g : ℝ → n → ℂ} (hg : Continuous g) (hq0 : q 0 = q₀)
    (hq : ∀ t : ℝ, HasDerivAt q (A *ᵥ q t + g t) t) :
    (∀ t : ℝ, HasDerivAt q ((A - α • 1) *ᵥ q t + (g t + α • q t)) t) ∧
      ∀ t : ℝ, q t = duhamelSol (A - α • 1) q₀ (fun s ↦ g s + α • q s) t := by
  have hshift := hasDerivAt_spectralShift A α hq
  have hcont_q : Continuous q :=
    continuous_iff_continuousAt.mpr fun s ↦ (hq s).continuousAt
  have hcont_g' : Continuous (fun s ↦ g s + α • q s) :=
    hg.add (hcont_q.const_smul α)
  exact ⟨hshift, fun t ↦
    congrFun (eq_duhamelSol_of_hasDerivAt (A - α • 1) q₀ hcont_g' hq0 hshift) t⟩

end FrequencyDFT

end

/-! ### 4. Nontrivial `Fin 2` Witnesses and Resonant Sharpness Counterexample -/

section Witnesses

private def dampedCoupledTwoMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 0 else -2)

private lemma dampedCoupledTwoMatrix_apply (i j : Fin 2) :
    dampedCoupledTwoMatrix i j =
      if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 0 else -2) :=
  rfl

example : dampedCoupledTwoMatrix 0 1 ≠ 0 := by
  simp [dampedCoupledTwoMatrix_apply]

private lemma dampedCoupledTwoMatrix_isUpperTriangular :
    dampedCoupledTwoMatrix.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [dampedCoupledTwoMatrix_apply]

private noncomputable def twoStepFreq (k : ZMod 2) : ℝ :=
  if k = 0 then 0 else Real.pi

private lemma twoStepFreq_zero : twoStepFreq 0 = 0 := by
  simp [twoStepFreq]

private lemma twoStepFreq_one : twoStepFreq 1 = Real.pi := by
  simp [twoStepFreq]

private lemma twoStepFreq_char (k j : ZMod 2) :
    Complex.exp (Complex.I * twoStepFreq k * ((j.val : ℝ) * 1)) = ZMod.stdAddChar (j * k) := by
  have h1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    have hcoe : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := by simp
    rw [hcoe, ZMod.stdAddChar_coe]
    norm_num
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hval1 : (1 : ZMod 2).val = 1 := by decide
  rcases hcases k with rfl | rfl <;> rcases hcases j with rfl | rfl
  · simp [twoStepFreq_zero]
  · simp [twoStepFreq_zero]
  · simp [twoStepFreq_one]
  · rw [twoStepFreq_one, hval1]
    norm_num
    rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, h1]

private lemma twoStepFreq_per (k : ZMod 2) :
    Complex.exp (Complex.I * twoStepFreq k * ((2 : ℝ) * 1)) = 1 := by
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hcases k with rfl | rfl
  · simp [twoStepFreq_zero]
  · rw [twoStepFreq_one]
    norm_num
    rw [show Complex.I * (Real.pi : ℂ) * 2 = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]

private lemma isUnit_resolvent_dampedCoupledTwoMatrix (l : ZMod 2) :
    IsUnit ((Complex.I * twoStepFreq l) • 1 - dampedCoupledTwoMatrix) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  have h10 : ((Complex.I * twoStepFreq l) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      dampedCoupledTwoMatrix) 1 0 = 0 := by
    simp [dampedCoupledTwoMatrix_apply]
  have h00 : ((Complex.I * twoStepFreq l) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      dampedCoupledTwoMatrix) 0 0 = Complex.I * twoStepFreq l + 1 := by
    simp [dampedCoupledTwoMatrix_apply, sub_neg_eq_add]
  have h11 : ((Complex.I * twoStepFreq l) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      dampedCoupledTwoMatrix) 1 1 = Complex.I * twoStepFreq l + 2 := by
    simp [dampedCoupledTwoMatrix_apply, sub_neg_eq_add]
  rw [h10, h00, h11, mul_zero, sub_zero]
  refine mul_ne_zero ?_ ?_
  · intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  · intro h0
    have hre := congrArg Complex.re h0
    simp at hre

private lemma isUnit_one_sub_exp_dampedCoupledTwoMatrix (k : ZMod 2) :
    IsUnit (1 - NormedSpace.exp ((1 : ℂ) •
      (dampedCoupledTwoMatrix - (Complex.I * twoStepFreq k) • 1))) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 : ℂ) • (dampedCoupledTwoMatrix - (Complex.I * twoStepFreq k) • 1)
  have hM_tri : M.IsUpperTriangular := by
    intro i j hij
    have hd := dampedCoupledTwoMatrix_isUpperTriangular hij
    have hne : i ≠ j := ne_of_gt hij
    simp only [M, one_smul, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hne,
      ↓reduceIte, smul_zero, sub_zero, hd]
  have hexp_tri : (NormedSpace.exp M).IsUpperTriangular :=
    Matrix.BlockTriangular.exp hM_tri
  have hexp10 : (NormedSpace.exp M) 1 0 = 0 :=
    hexp_tri (by decide : (0 : Fin 2) < 1)
  have hexp00 : (NormedSpace.exp M) 0 0 = Complex.exp (-1 - Complex.I * twoStepFreq k) := by
    rw [Matrix.IsUpperTriangular.exp_apply_diag hM_tri 0, Complex.exp_eq_exp_ℂ]
    simp [M, dampedCoupledTwoMatrix_apply]
  have hexp11 : (NormedSpace.exp M) 1 1 = Complex.exp (-2 - Complex.I * twoStepFreq k) := by
    rw [Matrix.IsUpperTriangular.exp_apply_diag hM_tri 1, Complex.exp_eq_exp_ℂ]
    simp [M, dampedCoupledTwoMatrix_apply]
  have hdiag_ne (c : ℝ) (hc : c < 0) :
      1 - Complex.exp ((c : ℂ) - Complex.I * twoStepFreq k) ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    have hnorm := congrArg norm heq.symm
    have hre : ((c : ℂ) - Complex.I * twoStepFreq k).re = c := by simp
    rw [Complex.norm_exp, hre, norm_one] at hnorm
    exact hc.ne ((Real.exp_eq_one_iff c).mp hnorm)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, zero_sub,
    one_ne_zero, hexp10, hexp00, hexp11, mul_zero, sub_zero]
  exact mul_ne_zero (by simpa using hdiag_ne (-1) (by norm_num))
    (by simpa using hdiag_ne (-2) (by norm_num))

example (q₀ : Fin 2 → ℂ) (ghat : ZMod 2 → Fin 2 → ℂ) (g : ℝ → Fin 2 → ℂ)
    (hg : ∀ t : ℝ, g t = (2 : ℂ)⁻¹ •
      ∑ l : ZMod 2, Complex.exp (Complex.I * twoStepFreq l * t) • ghat l)
    (k : ZMod 2) :
    let R : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun l ↦ ((Complex.I * twoStepFreq l) • 1 - dampedCoupledTwoMatrix)⁻¹
    𝓕 (fun j : ZMod 2 ↦ duhamelSol dampedCoupledTwoMatrix q₀ g ((j.val : ℝ) * 1)) k =
      R k *ᵥ ghat k +
        ((1 - NormedSpace.exp ((1 : ℂ) •
            (dampedCoupledTwoMatrix - (Complex.I * twoStepFreq k) • 1)))⁻¹ *
          (1 - NormedSpace.exp (((2 : ℝ) * 1 : ℂ) • dampedCoupledTwoMatrix))) *ᵥ
            (q₀ - (2 : ℂ)⁻¹ • ∑ l : ZMod 2, R l *ᵥ ghat l) :=
  dft_duhamelSol dampedCoupledTwoMatrix 1 twoStepFreq twoStepFreq_char twoStepFreq_per
    q₀ ghat g hg isUnit_resolvent_dampedCoupledTwoMatrix
    isUnit_one_sub_exp_dampedCoupledTwoMatrix k

example :
    1 - NormedSpace.exp ((1 : ℂ) • ((0 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * twoStepFreq 0) • 1)) = 0 ∧
      ¬ IsUnit (1 - NormedSpace.exp ((1 : ℂ) • ((0 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * twoStepFreq 0) • 1))) ∧
      (Complex.I * twoStepFreq 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 0 = 0 ∧
      ¬ IsUnit ((Complex.I * twoStepFreq 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 0) := by
  have hzero : 1 - NormedSpace.exp ((1 : ℂ) • ((0 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * twoStepFreq 0) • 1)) = 0 := by
    simp [twoStepFreq_zero]
  have hres : (Complex.I * twoStepFreq 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 0 = 0 := by
    simp [twoStepFreq_zero]
  refine ⟨hzero, ?_, hres, ?_⟩
  · rw [hzero]
    exact not_isUnit_zero
  · rw [hres]
    exact not_isUnit_zero

end Witnesses

end PaperLib.SpectralPod
