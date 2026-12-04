/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Gaussian.PolarComplexification
public import PaperLib.Probability.Moments.ComplexIsserlis
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Algebra.MvPolynomial.Monad
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Complex Gaussian Hypercontractivity

This module develops sharp hypercontractive moment bounds (`q ≥ 2`) for finite-degree and
$L^2$-limit circular complex Gaussian chaos in `(z, star z)` via polar complexification
(`PaperLib.Probability.Gaussian.PolarComplexification`):

1. **Circular complex Gaussian chaos hypercontractivity**: defining conjugate-polynomial
   evaluation `evalConjPoly z Q` on `(z, star z)`, pulling back `properComplexGaussianMeasure 0 1`
   along `stdComplexFromRealPi` via the degree-preserving substitution `conjPolyToRealVars`,
   and deriving finite-dimensional `HasLaw` and arbitrary-index multilinear chaos bounds for
   `IsStdCircularComplexGaussianFamily`.
2. **$L^2$-limit extension**: extending hypercontractivity and $L^q$-membership to $L^2$-limits
   of bounded-degree complex Gaussian chaos sequences via completeness of $L^q$ and convergence in
   measure.

## Main declarations

* `ProbabilityTheory.evalConjPoly`, `ProbabilityTheory.evalConjPoly_def`,
  `ProbabilityTheory.evalConjPoly_apply`, `ProbabilityTheory.evalConjPoly_C`,
  `ProbabilityTheory.evalConjPoly_X_inl`, `ProbabilityTheory.evalConjPoly_X_inr`,
  `ProbabilityTheory.evalConjPoly_add`, `ProbabilityTheory.evalConjPoly_sub`,
  `ProbabilityTheory.evalConjPoly_mul`, `ProbabilityTheory.evalConjPoly_smul`,
  `ProbabilityTheory.continuous_evalConjPoly`, `ProbabilityTheory.measurable_evalConjPoly`,
  `ProbabilityTheory.conjPolyToRealVars`, `ProbabilityTheory.conjPolyToRealVars_def`,
  `ProbabilityTheory.eval_conjPolyToRealVars`,
  `ProbabilityTheory.totalDegree_conjPolyToRealVars_le`.
* `ProbabilityTheory.memLp_evalConjPoly_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_norm_evalConjPoly_rpow_le`,
  `ProbabilityTheory.evalConjPoly_hypercontractivity_of_totalDegree_le`,
  `ProbabilityTheory.HasLaw.memLp_evalConjPoly`,
  `ProbabilityTheory.HasLaw.integral_norm_evalConjPoly_rpow_le`,
  `ProbabilityTheory.HasLaw.moment_le_evalConjPoly`.
* In `ProbabilityTheory.IsStdCircularComplexGaussianFamily`:
  `memLp_evalConjPoly`, `integral_norm_evalConjPoly_rpow_le`, `moment_le_evalConjPoly`,
  `memLp_finsetProdSum`, `moment_rpow_le_of_finsetProdSum`, `moment_le_of_finsetProdSum`,
  `memLp_multilinearSum`, `moment_rpow_le_of_multilinearSum`, `moment_le_of_multilinearSum`,
  `moment_rpow_le_of_tendsto_eLpNorm_evalConjPoly`,
  `moment_le_of_tendsto_eLpNorm_evalConjPoly`,
  `moment_rpow_le_of_tendsto_l2_evalConjPoly`,
  `moment_rpow_le_of_tendsto_eLpNorm_finsetProdSum`,
  `moment_rpow_le_of_tendsto_l2_finsetProdSum`,
  `moment_rpow_le_of_tendsto_eLpNorm_multilinearSum`,
  `moment_rpow_le_of_tendsto_l2_multilinearSum`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory MvPolynomial ProbabilityTheory Real
open TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma moment_one_div_le_of_rpow_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {d : ℕ} {q : ℝ} (hq : 0 < q) (hq1 : 0 ≤ q - 1)
    (h : A ≤ (q - 1) ^ (q * (d : ℝ) / 2) * B ^ (q / 2)) :
    A ^ (1 / q) ≤ (q - 1) ^ ((d : ℝ) / 2) * B ^ (1 / 2 : ℝ) := by
  have hpow := Real.rpow_le_rpow hA h (one_div_nonneg.mpr hq.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hq1 _) (Real.rpow_nonneg hB _),
    ← Real.rpow_mul hq1, ← Real.rpow_mul hB] at hpow
  refine hpow.trans_eq ?_
  congr 1
  · congr 1; field_simp [hq.ne']
  · congr 1; field_simp [hq.ne']

/-! ### 1. Complex Circular Gaussian Chaos in `(z, star z)` -/

section CircularComplexChaos

section EvalConjPoly

variable {ι : Type*}

/-- Evaluate a multivariate polynomial `Q : MvPolynomial (ι ⊕ ι) ℂ` on `(z, star z)` by sending
`Sum.inl i ↦ z i` and `Sum.inr i ↦ star (z i)`. -/
def evalConjPoly (z : ι → ℂ) (Q : MvPolynomial (ι ⊕ ι) ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim z fun i ↦ star (z i)) Q

/-- Definitional formula for `evalConjPoly`. -/
theorem evalConjPoly_def (z : ι → ℂ) (Q : MvPolynomial (ι ⊕ ι) ℂ) :
    evalConjPoly z Q = MvPolynomial.eval (Sum.elim z fun i ↦ star (z i)) Q := by rfl

/-- Evaluation formula for `evalConjPoly`. -/
theorem evalConjPoly_apply (z : ι → ℂ) (Q : MvPolynomial (ι ⊕ ι) ℂ) :
    evalConjPoly z Q = MvPolynomial.eval (Sum.elim z fun i ↦ star (z i)) Q := by rfl

/-- `evalConjPoly` on constant polynomials. -/
@[simp]
theorem evalConjPoly_C (z : ι → ℂ) (c : ℂ) :
    evalConjPoly z (MvPolynomial.C c) = c := by simp [evalConjPoly_def]

/-- `evalConjPoly` on un-conjugated coordinate variables `X (Sum.inl i)`. -/
@[simp]
theorem evalConjPoly_X_inl (z : ι → ℂ) (i : ι) :
    evalConjPoly z (MvPolynomial.X (Sum.inl i)) = z i := by simp [evalConjPoly_def]

/-- `evalConjPoly` on conjugated coordinate variables `X (Sum.inr i)`. -/
@[simp]
theorem evalConjPoly_X_inr (z : ι → ℂ) (i : ι) :
    evalConjPoly z (MvPolynomial.X (Sum.inr i)) = star (z i) := by simp [evalConjPoly_def]

/-- `evalConjPoly` distributes over addition. -/
@[simp]
theorem evalConjPoly_add (z : ι → ℂ) (P Q : MvPolynomial (ι ⊕ ι) ℂ) :
    evalConjPoly z (P + Q) = evalConjPoly z P + evalConjPoly z Q := by
  simp only [evalConjPoly_def, map_add]

/-- `evalConjPoly` distributes over subtraction. -/
@[simp]
theorem evalConjPoly_sub (z : ι → ℂ) (P Q : MvPolynomial (ι ⊕ ι) ℂ) :
    evalConjPoly z (P - Q) = evalConjPoly z P - evalConjPoly z Q := by
  simp only [evalConjPoly_def, map_sub]

/-- `evalConjPoly` distributes over multiplication. -/
@[simp]
theorem evalConjPoly_mul (z : ι → ℂ) (P Q : MvPolynomial (ι ⊕ ι) ℂ) :
    evalConjPoly z (P * Q) = evalConjPoly z P * evalConjPoly z Q := by
  simp only [evalConjPoly_def, map_mul]

/-- `evalConjPoly` distributes over scalar multiplication. -/
@[simp]
theorem evalConjPoly_smul (z : ι → ℂ) (c : ℂ) (Q : MvPolynomial (ι ⊕ ι) ℂ) :
    evalConjPoly z (c • Q) = c * evalConjPoly z Q := by
  simp [evalConjPoly_def, MvPolynomial.smul_eval]

/-- `evalConjPoly` is continuous in `z : ι → ℂ`. -/
@[fun_prop]
theorem continuous_evalConjPoly (Q : MvPolynomial (ι ⊕ ι) ℂ) :
    Continuous (fun z : ι → ℂ ↦ evalConjPoly z Q) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial s c =>
    have hfn : (fun z : ι → ℂ ↦ evalConjPoly z (MvPolynomial.monomial s c)) =
        fun z : ι → ℂ ↦ c * ∏ k ∈ s.support, (Sum.elim z (fun i ↦ star (z i)) k) ^ (s k) := by
      ext z; simp [evalConjPoly_def, MvPolynomial.eval_monomial, Finsupp.prod]
    rw [hfn]
    refine continuous_const.mul ?_
    induction s.support using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert k t hk ih =>
      simp only [Finset.prod_insert hk]
      refine Continuous.mul ?_ ih
      cases k with
      | inl i => exact (continuous_apply i).pow _
      | inr i => exact (continuous_star.comp (continuous_apply i)).pow _
  | add P Q hP hQ =>
    have hadd : (fun z : ι → ℂ ↦ evalConjPoly z (P + Q)) =
        fun z : ι → ℂ ↦ evalConjPoly z P + evalConjPoly z Q := by
      ext z; simp
    rw [hadd]; exact hP.add hQ

/-- `evalConjPoly` is measurable in `z : ι → ℂ`. -/
@[fun_prop]
theorem measurable_evalConjPoly (Q : MvPolynomial (ι ⊕ ι) ℂ) :
    Measurable (fun z : ι → ℂ ↦ evalConjPoly z Q) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial s c =>
    have hfn : (fun z : ι → ℂ ↦ evalConjPoly z (MvPolynomial.monomial s c)) =
        fun z : ι → ℂ ↦ c * ∏ k ∈ s.support, (Sum.elim z (fun i ↦ star (z i)) k) ^ (s k) := by
      ext z; simp [evalConjPoly_def, MvPolynomial.eval_monomial, Finsupp.prod]
    rw [hfn]
    refine measurable_const.mul (Finset.measurable_prod _ fun k _ ↦ ?_)
    cases k with
    | inl i => exact (measurable_pi_apply (X := fun _ : ι ↦ ℂ) i).pow_const _
    | inr i =>
      exact (continuous_star.measurable.comp
        (measurable_pi_apply (X := fun _ : ι ↦ ℂ) i)).pow_const _
  | add P Q hP hQ =>
    have hadd : (fun z : ι → ℂ ↦ evalConjPoly z (P + Q)) =
        fun z : ι → ℂ ↦ evalConjPoly z P + evalConjPoly z Q := by
      ext z; simp
    rw [hadd]; exact hP.add hQ

/-- Degree-preserving `ℂ`-algebra homomorphism mapping `(z, star z)` polynomials in `ι ⊕ ι` to
polynomials in the independent real coordinates `ι × Fin 2` via `stdComplexFromRealPi`. -/
def conjPolyToRealVars (ι : Type*) :
    MvPolynomial (ι ⊕ ι) ℂ →ₐ[ℂ] MvPolynomial (ι × Fin 2) ℂ :=
  MvPolynomial.aeval
    (Sum.elim
      (fun i ↦ MvPolynomial.C ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (MvPolynomial.X (i, (0 : Fin 2)) + MvPolynomial.C Complex.I * MvPolynomial.X (i, 1)))
      (fun i ↦ MvPolynomial.C ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (MvPolynomial.X (i, (0 : Fin 2)) - MvPolynomial.C Complex.I * MvPolynomial.X (i, 1))))

/-- Definitional formula for `conjPolyToRealVars`. -/
theorem conjPolyToRealVars_def (ι : Type*) :
    conjPolyToRealVars ι =
      MvPolynomial.aeval
        (Sum.elim
          (fun i ↦ MvPolynomial.C ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (MvPolynomial.X (i, (0 : Fin 2)) + MvPolynomial.C Complex.I * MvPolynomial.X (i, 1)))
          (fun i ↦ MvPolynomial.C ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (MvPolynomial.X (i, (0 : Fin 2)) -
              MvPolynomial.C Complex.I * MvPolynomial.X (i, 1)))) := by
  rfl

/-- Evaluating `conjPolyToRealVars ι Q` on real coordinates `g : ι × Fin 2 → ℝ` equals
`evalConjPoly (stdComplexFromRealPi g) Q`. -/
theorem eval_conjPolyToRealVars (g : ι × Fin 2 → ℝ) (Q : MvPolynomial (ι ⊕ ι) ℂ) :
    MvPolynomial.eval (fun p ↦ (g p : ℂ)) (conjPolyToRealVars ι Q) =
      evalConjPoly (stdComplexFromRealPi g) Q := by
  rw [evalConjPoly_def, ← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  have hcomp : (MvPolynomial.aeval (fun p ↦ (g p : ℂ))).comp (conjPolyToRealVars ι) =
      MvPolynomial.aeval (Sum.elim (stdComplexFromRealPi g) fun i ↦
        star (stdComplexFromRealPi g i)) := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    cases k with
    | inl i =>
      simp [conjPolyToRealVars_def, stdComplexFromRealPi_apply]
    | inr i =>
      simp only [AlgHom.comp_apply, conjPolyToRealVars_def, MvPolynomial.aeval_X, Sum.elim_inr,
        map_mul, map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        stdComplexFromRealPi_apply, Complex.star_def, map_add, Complex.conj_ofReal,
        Complex.conj_I]
      ring
  exact DFunLike.congr_fun hcomp Q

/-- `conjPolyToRealVars` does not increase total degree. -/
theorem totalDegree_conjPolyToRealVars_le (Q : MvPolynomial (ι ⊕ ι) ℂ) :
    (conjPolyToRealVars ι Q).totalDegree ≤ Q.totalDegree := by
  let f : ι ⊕ ι → MvPolynomial (ι × Fin 2) ℂ := Sum.elim
    (fun i ↦ MvPolynomial.C ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (MvPolynomial.X (i, (0 : Fin 2)) + MvPolynomial.C Complex.I * MvPolynomial.X (i, 1)))
    (fun i ↦ MvPolynomial.C ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (MvPolynomial.X (i, (0 : Fin 2)) - MvPolynomial.C Complex.I * MvPolynomial.X (i, 1)))
  have hf_deg : ∀ k : ι ⊕ ι, (f k).totalDegree ≤ 1 := fun k ↦ by
    cases k with
    | inl i =>
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    | inr i =>
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  have hbind : conjPolyToRealVars ι Q = MvPolynomial.bind₁ f Q := by
    have hcomp : conjPolyToRealVars ι = MvPolynomial.bind₁ f := by
      refine MvPolynomial.algHom_ext fun k ↦ ?_
      simp [conjPolyToRealVars_def, f]
    exact DFunLike.congr_fun hcomp Q
  rw [hbind]
  exact (MvPolynomial.totalDegree_bind₁_le hf_deg Q).trans_eq (mul_one _)

end EvalConjPoly

section FiniteDimCircular

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every `(z, star z)`-polynomial belongs to `L^p` under `properComplexGaussianMeasure 0 1` for
every finite `p : ℝ≥0∞`. -/
theorem memLp_evalConjPoly_properComplexGaussianMeasure (Q : MvPolynomial (ι ⊕ ι) ℂ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ evalConjPoly z Q) p
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  have hmeas : AEStronglyMeasurable (fun z : ι → ℂ ↦ evalConjPoly z Q)
      ((Measure.pi fun _ : ι × Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)).map
        stdComplexFromRealPi) :=
    (measurable_evalConjPoly Q).aestronglyMeasurable
  rw [← map_stdComplexFromRealPi_pi_gaussianReal ι,
    memLp_map_measure_iff hmeas measurable_stdComplexFromRealPi.aemeasurable]
  have hcomp : (fun z : ι → ℂ ↦ evalConjPoly z Q) ∘ stdComplexFromRealPi =
      fun g : ι × Fin 2 → ℝ ↦
        MvPolynomial.eval (fun q ↦ (g q : ℂ)) (conjPolyToRealVars ι Q) := by
    ext g; exact (eval_conjPolyToRealVars g Q).symm
  rw [hcomp]
  exact memLp_eval_real_pi_gaussianReal (conjPolyToRealVars ι Q) hp

/-- **Finite-Dimensional Circular Complex Gaussian Hypercontractivity** (power form):
for `Q : MvPolynomial (ι ⊕ ι) ℂ` with `Q.totalDegree ≤ d` and `q ≥ 2`,
`∫ z, ‖evalConjPoly z Q‖ ^ q ≤ (q - 1) ^ (q * d / 2) * (∫ z, ‖evalConjPoly z Q‖ ^ 2) ^ (q / 2)`
under `properComplexGaussianMeasure 0 1`. -/
theorem integral_norm_evalConjPoly_rpow_le {d : ℕ} {Q : MvPolynomial (ι ⊕ ι) ℂ}
    (hdeg : Q.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    ∫ z : ι → ℂ, ‖evalConjPoly z Q‖ ^ q
        ∂(properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) ≤
      (q - 1) ^ (q * (d : ℝ) / 2) *
        (∫ z : ι → ℂ, ‖evalConjPoly z Q‖ ^ 2
          ∂(properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) ^ (q / 2) := by
  have hq0 : 0 ≤ q := by linarith
  have hmap (r : ℝ) (hr : 0 ≤ r) :
      (∫ z : ι → ℂ, ‖evalConjPoly z Q‖ ^ r
        ∂(properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) =
        ∫ g : ι × Fin 2 → ℝ,
          ‖MvPolynomial.eval (fun p ↦ (g p : ℂ)) (conjPolyToRealVars ι Q)‖ ^ r
            ∂(Measure.pi fun _ : ι × Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    rw [← map_stdComplexFromRealPi_pi_gaussianReal ι,
      integral_map measurable_stdComplexFromRealPi.aemeasurable
        ((continuous_evalConjPoly Q).norm.rpow_const fun _ ↦ Or.inr hr).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [eval_conjPolyToRealVars]
  have hq_eq := hmap q hq0
  have h2_eq : (∫ z : ι → ℂ, ‖evalConjPoly z Q‖ ^ 2
      ∂(properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) =
      ∫ g : ι × Fin 2 → ℝ,
        ‖MvPolynomial.eval (fun p ↦ (g p : ℂ)) (conjPolyToRealVars ι Q)‖ ^ 2
          ∂(Measure.pi fun _ : ι × Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    simpa only [Real.rpow_two] using hmap 2 (by norm_num)
  rw [hq_eq, h2_eq]
  exact pi_gaussianReal_complex_eval_rpow_le
    ((totalDegree_conjPolyToRealVars_le Q).trans hdeg) hq

/-- **Finite-Dimensional Circular Complex Gaussian Hypercontractivity** (`L^q`-norm form):
for `Q : MvPolynomial (ι ⊕ ι) ℂ` with `Q.totalDegree ≤ d` and `q ≥ 2`,
`(∫ z, ‖evalConjPoly z Q‖ ^ q)^(1/q) ≤ (q - 1) ^ (d / 2) * (∫ z, ‖evalConjPoly z Q‖ ^ 2)^(1/2)`. -/
theorem evalConjPoly_hypercontractivity_of_totalDegree_le {d : ℕ} {Q : MvPolynomial (ι ⊕ ι) ℂ}
    (hdeg : Q.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    (∫ z : ι → ℂ, ‖evalConjPoly z Q‖ ^ q
        ∂(properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) ^ (1 / q) ≤
      (q - 1) ^ ((d : ℝ) / 2) *
        (∫ z : ι → ℂ, ‖evalConjPoly z Q‖ ^ 2
          ∂(properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) ^ (1 / 2 : ℝ) :=
  moment_one_div_le_of_rpow_le
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
    (integral_nonneg fun _ ↦ sq_nonneg _) (by linarith) (by linarith)
    (integral_norm_evalConjPoly_rpow_le hdeg hq)

/-- `HasLaw` pushforward of `evalConjPoly` `L^p`-membership for any random vector `Z` with
standard circular complex Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem HasLaw.memLp_evalConjPoly {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ι → ℂ} (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P)
    (Q : MvPolynomial (ι ⊕ ι) ℂ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ evalConjPoly (Z ω) Q) p P :=
  hZ.memLp_comp (memLp_evalConjPoly_properComplexGaussianMeasure Q hp)

/-- `HasLaw` pushforward of circular complex Gaussian hypercontractivity (power form). -/
theorem HasLaw.integral_norm_evalConjPoly_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ι → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P)
    {d : ℕ} {Q : MvPolynomial (ι ⊕ ι) ℂ} (hdeg : Q.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    ∫ ω, ‖evalConjPoly (Z ω) Q‖ ^ q ∂P ≤
      (q - 1) ^ (q * (d : ℝ) / 2) *
        (∫ ω, ‖evalConjPoly (Z ω) Q‖ ^ 2 ∂P) ^ (q / 2) := by
  have hmap (r : ℝ) (hr : 0 ≤ r) :
      (∫ ω, ‖evalConjPoly (Z ω) Q‖ ^ r ∂P) =
        ∫ z : ι → ℂ, ‖evalConjPoly z Q‖ ^ r
          ∂(properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
    have hcont : Continuous (fun z : ι → ℂ ↦ ‖evalConjPoly z Q‖ ^ r) :=
      (continuous_evalConjPoly Q).norm.rpow_const fun _ ↦ Or.inr hr
    rw [← hZ.map_eq, integral_map hZ.aemeasurable hcont.aestronglyMeasurable]
  have hq_eq := hmap q (by linarith)
  have h2_eq : (∫ ω, ‖evalConjPoly (Z ω) Q‖ ^ 2 ∂P) =
      ∫ z : ι → ℂ, ‖evalConjPoly z Q‖ ^ 2
        ∂(properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
    simpa only [Real.rpow_two] using hmap 2 (by norm_num)
  rw [hq_eq, h2_eq]
  exact ProbabilityTheory.integral_norm_evalConjPoly_rpow_le hdeg hq

/-- `HasLaw` pushforward of circular complex Gaussian hypercontractivity (`L^q`-norm form). -/
theorem HasLaw.moment_le_evalConjPoly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ι → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P)
    {d : ℕ} {Q : MvPolynomial (ι ⊕ ι) ℂ} (hdeg : Q.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    (∫ ω, ‖evalConjPoly (Z ω) Q‖ ^ q ∂P) ^ (1 / q) ≤
      (q - 1) ^ ((d : ℝ) / 2) *
        (∫ ω, ‖evalConjPoly (Z ω) Q‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) :=
  moment_one_div_le_of_rpow_le
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
    (integral_nonneg fun _ ↦ sq_nonneg _) (by linarith) (by linarith)
    (hZ.integral_norm_evalConjPoly_rpow_le hdeg hq)

end FiniteDimCircular

section FamilyMultilinearChaos

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : κ → Ω → ℂ}

private lemma totalDegree_finset_sum_le {σ α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℂ) :
    (∑ k ∈ s, f k).totalDegree ≤ s.sup fun k ↦ (f k).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

private lemma totalDegree_finset_prod_le {σ β : Type*} (s : Finset β) (f : β → MvPolynomial σ ℂ) :
    (∏ j ∈ s, f j).totalDegree ≤ ∑ j ∈ s, (f j).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add le_rfl ih)

omit [MeasurableSpace Ω] in
private lemma exists_evalConjPoly_of_finsetProdSum
    {α β : Type*} (Z : κ → Ω → ℂ) (n : ℕ)
    (S : Finset α) (T : α → Finset β) (hdeg : ∀ k ∈ S, #(T k) ≤ n)
    (a : α → ℂ) (idx : α → β → κ) (sgn : α → β → Bool) :
    ∃ (s : Finset κ) (Q : MvPolynomial (s ⊕ s) ℂ), Q.totalDegree ≤ n ∧
      ∀ ω, (∑ k ∈ S, a k * ∏ j ∈ T k, conjIf (sgn k j) (Z (idx k j) ω)) =
        evalConjPoly (fun u : s ↦ Z u.1 ω) Q := by
  classical
  let s : Finset κ := S.biUnion fun k ↦ (T k).image (idx k)
  let Q : MvPolynomial (s ⊕ s) ℂ :=
    ∑ k ∈ S.attach, MvPolynomial.C (a k.1) *
      ∏ j ∈ (T k.1).attach, MvPolynomial.X (let u : s :=
        ⟨idx k.1 j.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, Finset.mem_image_of_mem _ j.2⟩⟩
        if sgn k.1 j.1 then Sum.inl u else Sum.inr u)
  refine ⟨s, Q, ?_, fun ω ↦ ?_⟩
  · refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (totalDegree_finset_prod_le _ _).trans ?_
    have hle1 : ∀ j ∈ (T k.1).attach,
        (MvPolynomial.X (let u : s := ⟨idx k.1 j.1, Finset.mem_biUnion.mpr
          ⟨k.1, k.2, Finset.mem_image_of_mem _ j.2⟩⟩;
          if sgn k.1 j.1 then Sum.inl u else Sum.inr u) : MvPolynomial (s ⊕ s) ℂ).totalDegree ≤
          1 := fun j _ ↦ by
      rw [MvPolynomial.totalDegree_X]
    refine (Finset.sum_le_sum hle1).trans ?_
    simpa [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_attach] using hdeg k.1 k.2
  · rw [← Finset.sum_attach S fun k ↦ a k * ∏ j ∈ T k, conjIf (sgn k j) (Z (idx k j) ω)]
    simp only [Q, evalConjPoly_apply, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
      MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [← Finset.prod_attach (T k.1) fun j ↦ conjIf (sgn k.1 j) (Z (idx k.1 j) ω)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases hs : sgn k.1 j.1 <;> simp

/-- `L^p` membership of an `evalConjPoly` expression evaluated on a finite subfamily of a
standard circular complex Gaussian family for every finite `p : ℝ≥0∞`. -/
theorem IsStdCircularComplexGaussianFamily.memLp_evalConjPoly
    (hZ : IsStdCircularComplexGaussianFamily P Z) (s : Finset κ)
    (Q : MvPolynomial (s ⊕ s) ℂ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ evalConjPoly (fun k : s ↦ Z k.1 ω) Q) p P := by
  classical
  exact (hZ.hasLaw_finset s).memLp_evalConjPoly Q hp

/-- Power-form hypercontractivity for an `evalConjPoly` expression on a finite subfamily of a
standard circular complex Gaussian family. -/
theorem IsStdCircularComplexGaussianFamily.integral_norm_evalConjPoly_rpow_le
    (hZ : IsStdCircularComplexGaussianFamily P Z) (s : Finset κ)
    {d : ℕ} {Q : MvPolynomial (s ⊕ s) ℂ} (hdeg : Q.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    ∫ ω, ‖evalConjPoly (fun k : s ↦ Z k.1 ω) Q‖ ^ q ∂P ≤
      (q - 1) ^ (q * (d : ℝ) / 2) *
        (∫ ω, ‖evalConjPoly (fun k : s ↦ Z k.1 ω) Q‖ ^ 2 ∂P) ^ (q / 2) := by
  classical
  exact (hZ.hasLaw_finset s).integral_norm_evalConjPoly_rpow_le hdeg hq

/-- `L^q`-norm hypercontractivity for an `evalConjPoly` expression on a finite subfamily of a
standard circular complex Gaussian family. -/
theorem IsStdCircularComplexGaussianFamily.moment_le_evalConjPoly
    (hZ : IsStdCircularComplexGaussianFamily P Z) (s : Finset κ)
    {d : ℕ} {Q : MvPolynomial (s ⊕ s) ℂ} (hdeg : Q.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    (∫ ω, ‖evalConjPoly (fun k : s ↦ Z k.1 ω) Q‖ ^ q ∂P) ^ (1 / q) ≤
      (q - 1) ^ ((d : ℝ) / 2) *
        (∫ ω, ‖evalConjPoly (fun k : s ↦ Z k.1 ω) Q‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  classical
  exact (hZ.hasLaw_finset s).moment_le_evalConjPoly hdeg hq

/-- `L^p` membership of any finite complex multilinear chaos sum of degree at most `n` in a
standard circular complex Gaussian family for every finite `p : ℝ≥0∞`. -/
theorem IsStdCircularComplexGaussianFamily.memLp_finsetProdSum
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α β : Type*} (n : ℕ)
    (S : Finset α) (T : α → Finset β) (hdeg : ∀ k ∈ S, #(T k) ≤ n)
    (a : α → ℂ) (idx : α → β → κ) (sgn : α → β → Bool) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ ∑ k ∈ S, a k * ∏ j ∈ T k, conjIf (sgn k j) (Z (idx k j) ω)) p P := by
  obtain ⟨s, Q, _, hQ⟩ := exists_evalConjPoly_of_finsetProdSum Z n S T hdeg a idx sgn
  have hfn : (fun ω ↦ ∑ k ∈ S, a k * ∏ j ∈ T k, conjIf (sgn k j) (Z (idx k j) ω)) =
      fun ω ↦ evalConjPoly (fun u : s ↦ Z u.1 ω) Q := funext hQ
  rw [hfn]
  exact hZ.memLp_evalConjPoly s Q hp

/-- **Arbitrary-Index Finite Multilinear Chaos Hypercontractivity** (varying-degree `Finset` product
form, power version): for any finite sum
`X ω = ∑ k ∈ S, a k * ∏ j ∈ T k, conjIf (sgn k j) (Z (idx k j) ω)` with `∀ k ∈ S, #(T k) ≤ n`
and any `q ≥ 2`,
`∫ ω, ‖X ω‖ ^ q ∂P ≤ (q - 1) ^ ((n : ℝ) * q / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) ^ (q / 2)`. -/
theorem IsStdCircularComplexGaussianFamily.moment_rpow_le_of_finsetProdSum
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α β : Type*} (n : ℕ)
    (S : Finset α) (T : α → Finset β) (hdeg : ∀ k ∈ S, #(T k) ≤ n)
    (a : α → ℂ) (idx : α → β → κ) (sgn : α → β → Bool) {q : ℝ} (hq : 2 ≤ q) :
    ∫ ω, ‖∑ k ∈ S, a k * ∏ j ∈ T k, conjIf (sgn k j) (Z (idx k j) ω)‖ ^ q ∂P ≤
      (q - 1) ^ ((n : ℝ) * q / 2) *
        (∫ ω, ‖∑ k ∈ S, a k * ∏ j ∈ T k, conjIf (sgn k j) (Z (idx k j) ω)‖ ^ 2 ∂P) ^ (q / 2) := by
  obtain ⟨s, Q, hQdeg, hQ⟩ := exists_evalConjPoly_of_finsetProdSum Z n S T hdeg a idx sgn
  simp_rw [hQ]
  rw [mul_comm (n : ℝ) q]
  exact hZ.integral_norm_evalConjPoly_rpow_le s hQdeg hq

/-- **Arbitrary-Index Finite Multilinear Chaos Hypercontractivity** (varying-degree `Finset` product
form, `L^q`-norm version). -/
theorem IsStdCircularComplexGaussianFamily.moment_le_of_finsetProdSum
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α β : Type*} (n : ℕ)
    (S : Finset α) (T : α → Finset β) (hdeg : ∀ k ∈ S, #(T k) ≤ n)
    (a : α → ℂ) (idx : α → β → κ) (sgn : α → β → Bool) {q : ℝ} (hq : 2 ≤ q) :
    (∫ ω, ‖∑ k ∈ S, a k * ∏ j ∈ T k, conjIf (sgn k j) (Z (idx k j) ω)‖ ^ q ∂P) ^ (1 / q) ≤
      (q - 1) ^ ((n : ℝ) / 2) *
        (∫ ω, ‖∑ k ∈ S, a k * ∏ j ∈ T k, conjIf (sgn k j) (Z (idx k j) ω)‖ ^ 2 ∂P) ^
          (1 / 2 : ℝ) := by
  obtain ⟨s, Q, hQdeg, hQ⟩ := exists_evalConjPoly_of_finsetProdSum Z n S T hdeg a idx sgn
  simp_rw [hQ]
  exact hZ.moment_le_evalConjPoly s hQdeg hq

/-- `L^p` membership of any finite degree-`n` multilinear chaos sum in a standard circular complex
Gaussian family. -/
theorem IsStdCircularComplexGaussianFamily.memLp_multilinearSum
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*} (n : ℕ)
    (S : Finset α) (a : α → ℂ) (idx : α → Fin n → κ) (sgn : Fin n → Bool)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ ∑ k ∈ S, a k * ∏ j : Fin n, conjIf (sgn j) (Z (idx k j) ω)) p P :=
  hZ.memLp_finsetProdSum n S (fun _ ↦ Finset.univ) (fun _ _ ↦ by simp) a idx (fun _ ↦ sgn) hp

/-- **Arbitrary-Index Finite Multilinear Chaos Hypercontractivity** (fixed-arity `Fin n` product
form, power version): for any finite sum
`X ω = ∑ k ∈ S, a k * ∏ j : Fin n, conjIf (sgn j) (Z (idx k j) ω)` and any `q ≥ 2`,
`∫ ω, ‖X ω‖ ^ q ∂P ≤ (q - 1) ^ ((n : ℝ) * q / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) ^ (q / 2)`. -/
theorem IsStdCircularComplexGaussianFamily.moment_rpow_le_of_multilinearSum
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*} (n : ℕ)
    (S : Finset α) (a : α → ℂ) (idx : α → Fin n → κ) (sgn : Fin n → Bool)
    {q : ℝ} (hq : 2 ≤ q) :
    ∫ ω, ‖∑ k ∈ S, a k * ∏ j : Fin n, conjIf (sgn j) (Z (idx k j) ω)‖ ^ q ∂P ≤
      (q - 1) ^ ((n : ℝ) * q / 2) *
        (∫ ω, ‖∑ k ∈ S, a k * ∏ j : Fin n, conjIf (sgn j) (Z (idx k j) ω)‖ ^ 2 ∂P) ^
          (q / 2) :=
  hZ.moment_rpow_le_of_finsetProdSum n S (fun _ ↦ Finset.univ) (fun _ _ ↦ by simp)
    a idx (fun _ ↦ sgn) hq

/-- **Arbitrary-Index Finite Multilinear Chaos Hypercontractivity** (fixed-arity `Fin n` product
form, `L^q`-norm version). -/
theorem IsStdCircularComplexGaussianFamily.moment_le_of_multilinearSum
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*} (n : ℕ)
    (S : Finset α) (a : α → ℂ) (idx : α → Fin n → κ) (sgn : Fin n → Bool)
    {q : ℝ} (hq : 2 ≤ q) :
    (∫ ω, ‖∑ k ∈ S, a k * ∏ j : Fin n, conjIf (sgn j) (Z (idx k j) ω)‖ ^ q ∂P) ^ (1 / q) ≤
      (q - 1) ^ ((n : ℝ) / 2) *
        (∫ ω, ‖∑ k ∈ S, a k * ∏ j : Fin n, conjIf (sgn j) (Z (idx k j) ω)‖ ^ 2 ∂P) ^
          (1 / 2 : ℝ) :=
  hZ.moment_le_of_finsetProdSum n S (fun _ ↦ Finset.univ) (fun _ _ ↦ by simp)
    a idx (fun _ ↦ sgn) hq

end FamilyMultilinearChaos

end CircularComplexChaos

/-! ### 2. Countable / Infinite Chaos Extension ($L^2$-Limit of Multilinear Sums) -/

section L2LimitChaos

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : κ → Ω → ℂ}

private lemma eLpNorm_evalConjPoly_diff_le
    (hZ : IsStdCircularComplexGaussianFamily P Z) (n : ℕ)
    (s₁ s₂ : Finset κ) (Q₁ : MvPolynomial (s₁ ⊕ s₁) ℂ) (Q₂ : MvPolynomial (s₂ ⊕ s₂) ℂ)
    (hdeg₁ : Q₁.totalDegree ≤ n) (hdeg₂ : Q₂.totalDegree ≤ n)
    {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun ω ↦ evalConjPoly (fun k : s₁ ↦ Z k.1 ω) Q₁ -
        evalConjPoly (fun k : s₂ ↦ Z k.1 ω) Q₂) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((q - 1) ^ ((n : ℝ) / 2)) *
        eLpNorm (fun ω ↦ evalConjPoly (fun k : s₁ ↦ Z k.1 ω) Q₁ -
          evalConjPoly (fun k : s₂ ↦ Z k.1 ω) Q₂) 2 P := by
  classical
  let s : Finset κ := s₁ ∪ s₂
  let emb₁ : s₁ ⊕ s₁ → s ⊕ s :=
    Sum.map (fun k ↦ ⟨k.1, Finset.mem_union_left s₂ k.2⟩)
      (fun k ↦ ⟨k.1, Finset.mem_union_left s₂ k.2⟩)
  let emb₂ : s₂ ⊕ s₂ → s ⊕ s :=
    Sum.map (fun k ↦ ⟨k.1, Finset.mem_union_right s₁ k.2⟩)
      (fun k ↦ ⟨k.1, Finset.mem_union_right s₁ k.2⟩)
  let Q : MvPolynomial (s ⊕ s) ℂ := MvPolynomial.rename emb₁ Q₁ - MvPolynomial.rename emb₂ Q₂
  have hQdeg : Q.totalDegree ≤ n :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ((MvPolynomial.totalDegree_rename_le emb₁ Q₁).trans hdeg₁)
        ((MvPolynomial.totalDegree_rename_le emb₂ Q₂).trans hdeg₂))
  have hev₁ : ∀ ω, evalConjPoly (fun k : s ↦ Z k.1 ω) (MvPolynomial.rename emb₁ Q₁) =
      evalConjPoly (fun k : s₁ ↦ Z k.1 ω) Q₁ := fun ω ↦ by
    have hmap : (Sum.elim (fun k : s ↦ Z k.1 ω) fun i : s ↦ star (Z i.1 ω)) ∘ emb₁ =
        Sum.elim (fun k : s₁ ↦ Z k.1 ω) fun i : s₁ ↦ star (Z i.1 ω) := by
      ext k; cases k <;> rfl
    rw [evalConjPoly_def, evalConjPoly_def, MvPolynomial.eval_rename, hmap]
  have hev₂ : ∀ ω, evalConjPoly (fun k : s ↦ Z k.1 ω) (MvPolynomial.rename emb₂ Q₂) =
      evalConjPoly (fun k : s₂ ↦ Z k.1 ω) Q₂ := fun ω ↦ by
    have hmap : (Sum.elim (fun k : s ↦ Z k.1 ω) fun i : s ↦ star (Z i.1 ω)) ∘ emb₂ =
        Sum.elim (fun k : s₂ ↦ Z k.1 ω) fun i : s₂ ↦ star (Z i.1 ω) := by
      ext k; cases k <;> rfl
    rw [evalConjPoly_def, evalConjPoly_def, MvPolynomial.eval_rename, hmap]
  have hfn : (fun ω ↦ evalConjPoly (fun k : s₁ ↦ Z k.1 ω) Q₁ -
      evalConjPoly (fun k : s₂ ↦ Z k.1 ω) Q₂) =
      fun ω ↦ evalConjPoly (fun k : s ↦ Z k.1 ω) Q := by
    ext ω; simp only [Q, evalConjPoly_sub, hev₁, hev₂]
  rw [hfn]
  have hq0 : 0 < q := by linarith
  have hq_mem : MemLp (fun ω ↦ evalConjPoly (fun k : s ↦ Z k.1 ω) Q) (ENNReal.ofReal q) P :=
    hZ.memLp_evalConjPoly s Q ENNReal.ofReal_ne_top
  have h2_mem : MemLp (fun ω ↦ evalConjPoly (fun k : s ↦ Z k.1 ω) Q) 2 P :=
    hZ.memLp_evalConjPoly s Q (by simp)
  rw [hq_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hq0)
      ENNReal.ofReal_ne_top,
    h2_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofNat]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [one_div, Real.rpow_two] using hZ.moment_le_evalConjPoly s hQdeg hq

private lemma lpNorm_eq_integral_rpow {Y : Ω → ℂ} {r : ℝ} (hr : 0 < r)
    (hY : MemLp Y (ENNReal.ofReal r) P) :
    ‖hY.toLp Y‖ = (∫ ω, ‖Y ω‖ ^ r ∂P) ^ (1 / r) := by
  rw [Lp.norm_def, eLpNorm_congr_ae hY.coeFn_toLp,
    hY.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r) _),
    one_div]

private lemma lpNorm_two_eq {Y : Ω → ℂ} (hY : MemLp Y 2 P) :
    ‖hY.toLp Y‖ = (∫ ω, ‖Y ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  rw [Lp.norm_def, eLpNorm_congr_ae hY.coeFn_toLp,
    hY.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp),
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    one_div]
  simp only [Real.rpow_two]

/-- **Countable / Infinite Chaos $L^q$-Membership and Hypercontractivity** (`eLpNorm` convergence
form for degree-`≤ n` circular complex Gaussian chaos sequences): if `X_N` is a sequence of
degree-`≤ n` chaos polynomials converging to `X` in `L^2(P)`, then `X ∈ L^q(P)` and
`∫ ω, ‖X ω‖ ^ q ∂P ≤ (q - 1) ^ ((n : ℝ) * q / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) ^ (q / 2)` for `q ≥ 2`. -/
theorem IsStdCircularComplexGaussianFamily.moment_rpow_le_of_tendsto_eLpNorm_evalConjPoly
    (hZ : IsStdCircularComplexGaussianFamily P Z) (n : ℕ)
    (s : ℕ → Finset κ) (Q : ∀ N : ℕ, MvPolynomial (s N ⊕ s N) ℂ)
    (hdeg : ∀ N : ℕ, (Q N).totalDegree ≤ n)
    {X : Ω → ℂ} {q : ℝ} (hq : 2 ≤ q)
    (hlim : Tendsto (fun N ↦ eLpNorm (fun ω ↦ evalConjPoly (fun k : s N ↦ Z k.1 ω) (Q N) - X ω)
      2 P) atTop (𝓝 0)) :
    MemLp X (ENNReal.ofReal q) P ∧
      ∫ ω, ‖X ω‖ ^ q ∂P ≤
        (q - 1) ^ ((n : ℝ) * q / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) ^ (q / 2) := by
  have hq0 : 0 < q := by linarith
  have hq1_nn : 0 ≤ q - 1 := by linarith
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hp1 : (1 : ℝ≥0∞) ≤ p := by
    simpa only [p, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ q)
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp0 : p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq0
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  let X_N : ℕ → Ω → ℂ := fun N ω ↦ evalConjPoly (fun k : s N ↦ Z k.1 ω) (Q N)
  have hXN_q : ∀ N, MemLp (X_N N) p P := fun N ↦ hZ.memLp_evalConjPoly (s N) (Q N) hp_top
  have hXN_2 : ∀ N, MemLp (X_N N) 2 P := fun N ↦ hZ.memLp_evalConjPoly (s N) (Q N) (by simp)
  let F_N : ℕ → Lp ℂ p P := fun N ↦ (hXN_q N).toLp (X_N N)
  let C : ℝ≥0∞ := ENNReal.ofReal ((q - 1) ^ ((n : ℝ) / 2))
  have h_cauchy_norm : Tendsto (fun m : ℕ × ℕ ↦ eLpNorm (⇑(F_N m.1) - ⇑(F_N m.2)) p P)
      atTop (𝓝 0) := by
    have hdiff_tend : Tendsto (fun m : ℕ × ℕ ↦
        C * (eLpNorm (X_N m.1 - X) 2 P + eLpNorm (X_N m.2 - X) 2 P)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ × ℕ ↦ eLpNorm (X_N m.1 - X) 2 P) atTop (𝓝 0) := by
        rw [← Filter.prod_atTop_atTop_eq]; exact hlim.comp tendsto_fst
      have h2 : Tendsto (fun m : ℕ × ℕ ↦ eLpNorm (X_N m.2 - X) 2 P) atTop (𝓝 0) := by
        rw [← Filter.prod_atTop_atTop_eq]; exact hlim.comp tendsto_snd
      simpa only [add_zero, mul_zero] using
        ENNReal.Tendsto.const_mul (h1.add h2) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_tend
      (fun _ ↦ zero_le) fun m ↦ ?_
    have heq_ae : (⇑(F_N m.1) - ⇑(F_N m.2)) =ᵐ[P] (X_N m.1 - X_N m.2) :=
      ((hXN_q m.1).coeFn_toLp).sub ((hXN_q m.2).coeFn_toLp)
    rw [eLpNorm_congr_ae heq_ae]
    have hhyper := eLpNorm_evalConjPoly_diff_le hZ n (s m.1) (s m.2) (Q m.1) (Q m.2)
      (hdeg m.1) (hdeg m.2) hq
    have htri : eLpNorm (X_N m.1 - X_N m.2) 2 P ≤
        eLpNorm (X_N m.1 - X) 2 P + eLpNorm (X_N m.2 - X) 2 P := by
      have hsub : X_N m.1 - X_N m.2 = (X_N m.1 - X) - (X_N m.2 - X) := by
        ext ω; simp only [Pi.sub_apply]; ring
      rw [hsub]
      exact eLpNorm_sub_le (by norm_num)
    exact hhyper.trans (mul_le_mul_right htri C)
  have h_cauchy : CauchySeq F_N := (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm F_N).mpr h_cauchy_norm
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hF_lim : Tendsto (fun N ↦ eLpNorm (X_N N - ⇑F) p P) atTop (𝓝 0) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F_N F).mp hF
    exact ht.congr fun N ↦ eLpNorm_congr_ae (((hXN_q N).coeFn_toLp).sub EventuallyEq.rfl)
  have hFX : ⇑F =ᵐ[P] X := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm hp0 hF_lim)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim)
  have hX_q : MemLp X p P := (Lp.memLp F).ae_eq hFX
  have hX_lim_q : Tendsto (fun N ↦ eLpNorm (X_N N - X) p P) atTop (𝓝 0) :=
    hF_lim.congr fun N ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub hFX)
  obtain ⟨N₀, hN₀⟩ := ENNReal.tendsto_atTop_zero.mp hlim 1 one_pos
  have hN₀_lt : eLpNorm (X_N N₀ - X) 2 P < ∞ :=
    (hN₀ N₀ le_rfl).trans_lt (by norm_num)
  have hX_2 : MemLp X 2 P := by
    have hsub : X = X_N N₀ - (X_N N₀ - X) := by ext ω; simp
    rw [hsub]
    exact (hXN_2 N₀).sub hN₀_lt
  have h_tLp_q : Tendsto (fun N ↦ (hXN_q N).toLp (X_N N)) atTop (𝓝 (hX_q.toLp X)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X_N hXN_q X hX_q).mpr hX_lim_q
  have h_tLp_2 : Tendsto (fun N ↦ (hXN_2 N).toLp (X_N N)) atTop (𝓝 (hX_2.toLp X)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X_N hXN_2 X hX_2).mpr hlim
  have h_norm_q : Tendsto (fun N ↦ (∫ ω, ‖X_N N ω‖ ^ q ∂P) ^ (1 / q)) atTop
      (𝓝 ((∫ ω, ‖X ω‖ ^ q ∂P) ^ (1 / q))) := by
    simpa only [lpNorm_eq_integral_rpow hq0] using h_tLp_q.norm
  have h_norm_2 : Tendsto
      (fun N ↦ (q - 1) ^ ((n : ℝ) / 2) * (∫ ω, ‖X_N N ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) atTop
      (𝓝 ((q - 1) ^ ((n : ℝ) / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ))) := by
    simpa only [lpNorm_two_eq] using tendsto_const_nhds.mul h_tLp_2.norm
  have h_inv_le : (∫ ω, ‖X ω‖ ^ q ∂P) ^ (1 / q) ≤
      (q - 1) ^ ((n : ℝ) / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) :=
    le_of_tendsto_of_tendsto h_norm_q h_norm_2
      (Filter.Eventually.of_forall fun N ↦ hZ.moment_le_evalConjPoly (s N) (hdeg N) hq)
  refine ⟨hX_q, ?_⟩
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) _)
    h_inv_le hq0.le
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q),
    one_div_mul_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hq1_nn _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
    ← Real.rpow_mul hq1_nn, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hpow
  refine hpow.trans_eq ?_
  congr 1 <;> congr 1 <;> ring

/-- $L^q$-norm form of `moment_rpow_le_of_tendsto_eLpNorm_evalConjPoly`. -/
theorem IsStdCircularComplexGaussianFamily.moment_le_of_tendsto_eLpNorm_evalConjPoly
    (hZ : IsStdCircularComplexGaussianFamily P Z) (n : ℕ)
    (s : ℕ → Finset κ) (Q : ∀ N : ℕ, MvPolynomial (s N ⊕ s N) ℂ)
    (hdeg : ∀ N : ℕ, (Q N).totalDegree ≤ n)
    {X : Ω → ℂ} {q : ℝ} (hq : 2 ≤ q)
    (hlim : Tendsto (fun N ↦ eLpNorm (fun ω ↦ evalConjPoly (fun k : s N ↦ Z k.1 ω) (Q N) - X ω)
      2 P) atTop (𝓝 0)) :
    (∫ ω, ‖X ω‖ ^ q ∂P) ^ (1 / q) ≤
      (q - 1) ^ ((n : ℝ) / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) :=
  moment_one_div_le_of_rpow_le
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
    (integral_nonneg fun _ ↦ sq_nonneg _) (by linarith) (by linarith)
    (by
      simpa only [mul_comm (n : ℝ) q] using
        (hZ.moment_rpow_le_of_tendsto_eLpNorm_evalConjPoly n s Q hdeg hq hlim).2)

/-- Bochner $L^2$-integral convergence form of
`moment_rpow_le_of_tendsto_eLpNorm_evalConjPoly`. -/
theorem IsStdCircularComplexGaussianFamily.moment_rpow_le_of_tendsto_l2_evalConjPoly
    (hZ : IsStdCircularComplexGaussianFamily P Z) (n : ℕ)
    (s : ℕ → Finset κ) (Q : ∀ N : ℕ, MvPolynomial (s N ⊕ s N) ℂ)
    (hdeg : ∀ N : ℕ, (Q N).totalDegree ≤ n)
    {X : Ω → ℂ} (hX2 : MemLp X 2 P) {q : ℝ} (hq : 2 ≤ q)
    (hlim : Tendsto (fun N ↦ ∫ ω, ‖evalConjPoly (fun k : s N ↦ Z k.1 ω) (Q N) - X ω‖ ^ 2 ∂P)
      atTop (𝓝 0)) :
    MemLp X (ENNReal.ofReal q) P ∧
      ∫ ω, ‖X ω‖ ^ q ∂P ≤
        (q - 1) ^ ((n : ℝ) * q / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) ^ (q / 2) := by
  refine hZ.moment_rpow_le_of_tendsto_eLpNorm_evalConjPoly n s Q hdeg hq ?_
  have hmem : ∀ N, MemLp (fun ω ↦ evalConjPoly (fun k : s N ↦ Z k.1 ω) (Q N) - X ω) 2 P :=
    fun N ↦ (hZ.memLp_evalConjPoly (s N) (Q N) (by simp)).sub hX2
  have heq : (fun N ↦ eLpNorm (fun ω ↦ evalConjPoly (fun k : s N ↦ Z k.1 ω) (Q N) - X ω) 2 P) =
      fun N ↦ ENNReal.ofReal ((∫ ω, ‖evalConjPoly (fun k : s N ↦ Z k.1 ω) (Q N) - X ω‖ ^ 2 ∂P) ^
        (1 / 2 : ℝ)) := funext fun N ↦ by
    rw [(hmem N).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    simp
  rw [heq, ← ENNReal.ofReal_zero]
  refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
  have hrpow : Continuous (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
  have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := by norm_num
  simpa [Function.comp_def, h0] using hrpow.continuousAt.tendsto.comp hlim

/-- **Countable / Infinite Chaos $L^q$-Membership and Hypercontractivity** (`eLpNorm` convergence
form for varying-degree finite multilinear chaos sums). -/
theorem IsStdCircularComplexGaussianFamily.moment_rpow_le_of_tendsto_eLpNorm_finsetProdSum
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α β : Type*} (n : ℕ)
    (F : ℕ → Finset α) (T : ℕ → α → Finset β) (hdeg : ∀ N, ∀ k ∈ F N, #(T N k) ≤ n)
    (a : ℕ → α → ℂ) (idx : ℕ → α → β → κ) (sgn : ℕ → α → β → Bool)
    {X : Ω → ℂ} {q : ℝ} (hq : 2 ≤ q)
    (hlim : Tendsto (fun N ↦ eLpNorm (fun ω ↦ (∑ k ∈ F N, a N k * ∏ j ∈ T N k,
      conjIf (sgn N k j) (Z (idx N k j) ω)) - X ω) 2 P) atTop (𝓝 0)) :
    MemLp X (ENNReal.ofReal q) P ∧
      ∫ ω, ‖X ω‖ ^ q ∂P ≤
        (q - 1) ^ ((n : ℝ) * q / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) ^ (q / 2) := by
  choose s Q hQdeg hQ using fun N ↦ exists_evalConjPoly_of_finsetProdSum Z n
    (F N) (T N) (hdeg N) (a N) (idx N) (sgn N)
  refine hZ.moment_rpow_le_of_tendsto_eLpNorm_evalConjPoly n s Q hQdeg hq ?_
  simpa only [← hQ] using hlim

/-- **Countable / Infinite Chaos $L^q$-Membership and Hypercontractivity** (Bochner $L^2$
convergence form for varying-degree finite multilinear chaos sums). -/
theorem IsStdCircularComplexGaussianFamily.moment_rpow_le_of_tendsto_l2_finsetProdSum
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α β : Type*} (n : ℕ)
    (F : ℕ → Finset α) (T : ℕ → α → Finset β) (hdeg : ∀ N, ∀ k ∈ F N, #(T N k) ≤ n)
    (a : ℕ → α → ℂ) (idx : ℕ → α → β → κ) (sgn : ℕ → α → β → Bool)
    {X : Ω → ℂ} (hX2 : MemLp X 2 P) {q : ℝ} (hq : 2 ≤ q)
    (hlim : Tendsto (fun N ↦ ∫ ω, ‖(∑ k ∈ F N, a N k * ∏ j ∈ T N k,
      conjIf (sgn N k j) (Z (idx N k j) ω)) - X ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    MemLp X (ENNReal.ofReal q) P ∧
      ∫ ω, ‖X ω‖ ^ q ∂P ≤
        (q - 1) ^ ((n : ℝ) * q / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) ^ (q / 2) := by
  choose s Q hQdeg hQ using fun N ↦ exists_evalConjPoly_of_finsetProdSum Z n
    (F N) (T N) (hdeg N) (a N) (idx N) (sgn N)
  refine hZ.moment_rpow_le_of_tendsto_l2_evalConjPoly n s Q hQdeg hX2 hq ?_
  simpa only [← hQ] using hlim

/-- **Countable / Infinite Chaos $L^q$-Membership and Hypercontractivity** (`eLpNorm` convergence
form for fixed-arity `Fin n` multilinear chaos sums). -/
theorem IsStdCircularComplexGaussianFamily.moment_rpow_le_of_tendsto_eLpNorm_multilinearSum
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*} (n : ℕ)
    (F : ℕ → Finset α) (a : α → ℂ) (idx : α → Fin n → κ) (sgn : Fin n → Bool)
    {X : Ω → ℂ} {q : ℝ} (hq : 2 ≤ q)
    (hlim : Tendsto (fun N ↦ eLpNorm (fun ω ↦ (∑ k ∈ F N, a k * ∏ j : Fin n,
      conjIf (sgn j) (Z (idx k j) ω)) - X ω) 2 P) atTop (𝓝 0)) :
    MemLp X (ENNReal.ofReal q) P ∧
      ∫ ω, ‖X ω‖ ^ q ∂P ≤
        (q - 1) ^ ((n : ℝ) * q / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) ^ (q / 2) :=
  hZ.moment_rpow_le_of_tendsto_eLpNorm_finsetProdSum n F (fun _ _ ↦ Finset.univ)
    (fun _ _ _ ↦ by simp) (fun _ ↦ a) (fun _ ↦ idx) (fun _ _ ↦ sgn) hq hlim

/-- **Countable / Infinite Chaos $L^q$-Membership and Hypercontractivity** (Bochner $L^2$
convergence form for fixed-arity `Fin n` multilinear chaos sums). -/
theorem IsStdCircularComplexGaussianFamily.moment_rpow_le_of_tendsto_l2_multilinearSum
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*} (n : ℕ)
    (F : ℕ → Finset α) (a : α → ℂ) (idx : α → Fin n → κ) (sgn : Fin n → Bool)
    {X : Ω → ℂ} (hX2 : MemLp X 2 P) {q : ℝ} (hq : 2 ≤ q)
    (hlim : Tendsto (fun N ↦ ∫ ω, ‖(∑ k ∈ F N, a k * ∏ j : Fin n,
      conjIf (sgn j) (Z (idx k j) ω)) - X ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    MemLp X (ENNReal.ofReal q) P ∧
      ∫ ω, ‖X ω‖ ^ q ∂P ≤
        (q - 1) ^ ((n : ℝ) * q / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) ^ (q / 2) :=
  hZ.moment_rpow_le_of_tendsto_l2_finsetProdSum n F (fun _ _ ↦ Finset.univ)
    (fun _ _ _ ↦ by simp) (fun _ ↦ a) (fun _ ↦ idx) (fun _ _ ↦ sgn) hX2 hq hlim

end L2LimitChaos

end ProbabilityTheory
