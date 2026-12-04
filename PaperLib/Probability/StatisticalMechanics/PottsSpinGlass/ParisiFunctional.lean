module

public import PaperLib.Probability.StatisticalMechanics.PottsSpinGlass.Path

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Potts Spin-Glass Vector Parisi Variational Functional

This module constructs Panchenko's vector Parisi variational functional $\mathscr{P}_\beta(\pi)$
for the mean-field $\kappa$-color Potts spin glass on the matrix order-parameter path space
`PaperLib.ProbabilityTheory.pottsMatrixPathSpace d` ($\Pi_d$) and establishes its foundational
properties:

1. **Terminal log-sum-exp profile and multivariate Parisi operator**: `pottsParisiTerm` and
   `pottsParisiStep S m f`, exact vanishing-covariance invariance `pottsParisiStep 0 m f = f`,
   Gaussian moment evaluation at `m = 1` on diagonal covariances, and Jensen lower bounds
   preserving linear growth and dominance over `pottsParisiTerm`.
2. **Dyadic cascade and continuum Parisi potential**: backward recursion `pottsParisiDyadic` along
   dyadic partitions $u_{n, \ell} = \ell / 2^n$, the infimum cascade potential
   `pottsParisiCascade π β lam`, its universal lower bound
   `pottsParisiTerm lam ≤ pottsParisiCascade π β lam`, and exact evaluation on
   `pottsZeroStepPath d`.
3. **Potts Parisi variational functional and replica-symmetric upper bound**: the
   multiplier-indexed functional `pottsParisiFunctionalMultiplier β d π lam` and infimum
   `pottsParisiFunctional β d π`, universal lower bound $-\frac{\beta^2}{2} \sum_k d_k^2$,
   exact zero-step evaluation at $\lambda = 0$, and the uniform replica-symmetric upper bound
   $\inf_{\pi \in \Pi_{u_\kappa}} \mathscr{P}_\beta(\pi) \le \log \kappa + \frac{\beta^2}{2\kappa}$.

## Main declarations

* `PaperLib.ProbabilityTheory.pottsVecGaussianMeasure`: standard multivariate Gaussian product
  measure $\mathcal{N}(0, 1)^{\otimes \kappa}$ on `Fin κ → ℝ`.
* `PaperLib.ProbabilityTheory.pottsParisiTerm`, `PaperLib.ProbabilityTheory.pottsParisiStep`,
  `PaperLib.ProbabilityTheory.pottsParisiStep_zero_matrix`,
  `PaperLib.ProbabilityTheory.pottsParisiStep_diagonal_one_term`: terminal log-sum-exp profile and
  multivariate Gaussian fractional log-moment operator.
* `PaperLib.ProbabilityTheory.pottsParisiDyadic`,
  `PaperLib.ProbabilityTheory.pottsParisiCascade`,
  `PaperLib.ProbabilityTheory.pottsParisiTerm_le_pottsParisiCascade`,
  `PaperLib.ProbabilityTheory.pottsParisiCascade_pottsZeroStepPath`: dyadic cascade recursion and
  continuum potential.
* `PaperLib.ProbabilityTheory.pottsParisiFunctionalMultiplier`,
  `PaperLib.ProbabilityTheory.pottsParisiFunctional`,
  `PaperLib.ProbabilityTheory.pottsParisiFunctional_ge`,
  `PaperLib.ProbabilityTheory.pottsParisiFunctionalMultiplier_pottsZeroStepPath_zero`,
  `PaperLib.ProbabilityTheory.pottsParisiFunctional_pottsZeroStepPath_uniform_le`,
  `PaperLib.ProbabilityTheory.sInf_pottsParisiFunctional_uniform_le`: multiplier-indexed and
  infimum Potts Parisi functional and replica-symmetric balanced upper bound.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped MatrixOrder NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Terminal profile and multivariate Gaussian Parisi operator -/

section ParisiOperator

/-- Standard i.i.d. multivariate Gaussian probability measure $\mathcal{N}(0, 1)^{\otimes \kappa}$
on `Fin κ → ℝ`. -/
noncomputable def pottsVecGaussianMeasure (κ : ℕ) : Measure (Fin κ → ℝ) :=
  Measure.pi fun _ : Fin κ ↦ gaussianReal 0 1

/-- Definitional expansion of `pottsVecGaussianMeasure`. -/
theorem pottsVecGaussianMeasure_def (κ : ℕ) :
    pottsVecGaussianMeasure κ = Measure.pi fun _ : Fin κ ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasurePottsVecGaussian (κ : ℕ) :
    IsProbabilityMeasure (pottsVecGaussianMeasure κ) := by
  rw [pottsVecGaussianMeasure_def]; infer_instance

private lemma memLp_coord_pottsVecGaussian (κ : ℕ) (k : Fin κ) :
    MemLp (fun z : Fin κ → ℝ ↦ z k) 2 (pottsVecGaussianMeasure κ) := by
  rw [pottsVecGaussianMeasure_def]
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin κ ↦ gaussianReal 0 1) k)

private lemma integrable_coord_pottsVecGaussian (κ : ℕ) (k : Fin κ) :
    Integrable (fun z : Fin κ → ℝ ↦ z k) (pottsVecGaussianMeasure κ) :=
  (memLp_coord_pottsVecGaussian κ k).integrable one_le_two

private lemma integral_coord_pottsVecGaussian (κ : ℕ) (k : Fin κ) :
    (∫ z : Fin κ → ℝ, z k ∂pottsVecGaussianMeasure κ) = 0 := by
  have hmp := measurePreserving_eval (fun _ : Fin κ ↦ gaussianReal 0 1) k
  rw [pottsVecGaussianMeasure_def]
  simpa [hmp.map_eq, integral_id_gaussianReal] using
    (integral_map (μ := Measure.pi fun _ : Fin κ ↦ gaussianReal 0 1)
      hmp.measurable.aemeasurable (f := id) aestronglyMeasurable_id).symm

private lemma integrable_exp_linear_pottsVecGaussian (κ : ℕ) (c : Fin κ → ℝ) :
    Integrable (fun z : Fin κ → ℝ ↦ Real.exp (∑ k : Fin κ, c k * z k))
      (pottsVecGaussianMeasure κ) := by
  have heq : (fun z : Fin κ → ℝ ↦ Real.exp (∑ k : Fin κ, c k * z k)) =
      fun z ↦ ∏ k : Fin κ, Real.exp (c k * z k) := by
    ext z; rw [Real.exp_sum]
  rw [heq, pottsVecGaussianMeasure_def]
  exact Integrable.fintype_prod
    (f := fun (k : Fin κ) (t : ℝ) ↦ Real.exp (c k * t))
    (μ := fun _ : Fin κ ↦ gaussianReal 0 1)
    fun k ↦ integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (c k)

private lemma integral_exp_linear_pottsVecGaussian (κ : ℕ) (c : Fin κ → ℝ) :
    (∫ z : Fin κ → ℝ, Real.exp (∑ k : Fin κ, c k * z k) ∂pottsVecGaussianMeasure κ) =
      Real.exp (∑ k : Fin κ, (c k) ^ 2 / 2) := by
  have heq : (fun z : Fin κ → ℝ ↦ Real.exp (∑ k : Fin κ, c k * z k)) =
      fun z ↦ ∏ k : Fin κ, Real.exp (c k * z k) := by
    ext z; rw [Real.exp_sum]
  rw [heq, pottsVecGaussianMeasure_def]
  rw [integral_fintype_prod_eq_prod
    (f := fun (k : Fin κ) (t : ℝ) ↦ Real.exp (c k * t))
    (μ := fun _ : Fin κ ↦ gaussianReal 0 1)]
  have hmgf (k : Fin κ) :
      (∫ t : ℝ, Real.exp (c k * t) ∂gaussianReal 0 1) = Real.exp ((c k) ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (c k)
    simpa [mgf] using h
  simp_rw [hmgf]
  rw [← Real.exp_sum]

private lemma integrable_exp_abs_sum_pottsVecGaussian (κ : ℕ) (B : ℝ) :
    Integrable (fun z : Fin κ → ℝ ↦ Real.exp (B * ∑ k : Fin κ, |z k|))
      (pottsVecGaussianMeasure κ) := by
  have hprod_int : Integrable (fun z : Fin κ → ℝ ↦
      ∏ k : Fin κ, (Real.exp (B * z k) + Real.exp ((-B) * z k)))
      (pottsVecGaussianMeasure κ) := by
    rw [pottsVecGaussianMeasure_def]
    exact Integrable.fintype_prod
      (f := fun (_ : Fin κ) (t : ℝ) ↦ Real.exp (B * t) + Real.exp ((-B) * t))
      (μ := fun _ : Fin κ ↦ gaussianReal 0 1)
      fun _ ↦ (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) B).add
        (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-B))
  have hmeas : AEStronglyMeasurable
      (fun z : Fin κ → ℝ ↦ Real.exp (B * ∑ k : Fin κ, |z k|))
      (pottsVecGaussianMeasure κ) := by
    have hcont : Continuous (fun z : Fin κ → ℝ ↦ Real.exp (B * ∑ k : Fin κ, |z k|)) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hprod_int.mono' hmeas (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Finset.mul_sum, Real.exp_sum]
  suffices hprod : ∀ s : Finset (Fin κ),
      ∏ k ∈ s, Real.exp (B * |z k|) ≤ ∏ k ∈ s, (Real.exp (B * z k) + Real.exp ((-B) * z k)) from
    hprod Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
      (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    rcases le_total 0 (z k) with hz | hz
    · rw [abs_of_nonneg hz]
      linarith [Real.exp_pos ((-B) * z k)]
    · rw [abs_of_nonpos hz]
      have hneg : B * -z k = (-B) * z k := by ring
      rw [hneg]
      linarith [Real.exp_pos (B * z k)]

/-- The terminal log-sum-exp potential $\Phi_{\mathrm{term}}(x) = \log \sum_k \exp(x_k)$ on
`Fin κ → ℝ`. -/
noncomputable def pottsParisiTerm {κ : ℕ} (x : Fin κ → ℝ) : ℝ :=
  Finset.univ.logSumExp x

/-- Definitional expansion of `pottsParisiTerm`. -/
theorem pottsParisiTerm_def {κ : ℕ} (x : Fin κ → ℝ) :
    pottsParisiTerm x = Finset.univ.logSumExp x := by rfl

/-- At `κ = 0`, `pottsParisiTerm` evaluates to `0`. -/
@[simp, grind =] theorem pottsParisiTerm_zero_colors (x : Fin 0 → ℝ) :
    pottsParisiTerm x = 0 := by
  simp [pottsParisiTerm_def]

/-- Adding a constant `c` to every coordinate shifts `pottsParisiTerm x` by `c` when `1 ≤ κ`. -/
theorem pottsParisiTerm_add_const {κ : ℕ} (hκ : 1 ≤ κ) (x : Fin κ → ℝ) (c : ℝ) :
    pottsParisiTerm (fun k ↦ x k + c) = pottsParisiTerm x + c := by
  have hne : (Finset.univ : Finset (Fin κ)).Nonempty :=
    ⟨⟨0, hκ⟩, Finset.mem_univ _⟩
  rw [pottsParisiTerm_def, pottsParisiTerm_def]
  exact Finset.logSumExp_add_const hne x c

private lemma abs_pottsParisiTerm_le {κ : ℕ} (hκ : 1 ≤ κ) (x : Fin κ → ℝ) :
    |pottsParisiTerm x| ≤ Real.log (κ : ℝ) + ∑ k : Fin κ, |x k| := by
  have hne : (Finset.univ : Finset (Fin κ)).Nonempty :=
    ⟨⟨0, hκ⟩, Finset.mem_univ _⟩
  have hlo := Finset.sup'_le_logSumExp hne x
  have hhi := Finset.logSumExp_le_sup'_add_log_card hne x
  rw [Finset.card_univ, Fintype.card_fin] at hhi
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne x
  have hsup_abs : |Finset.univ.sup' hne x| ≤ ∑ k : Fin κ, |x k| := by
    rw [hk₀]
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ k₀)
  rw [pottsParisiTerm_def, abs_le]
  constructor
  · linarith [(abs_le.mp hsup_abs).1]
  · linarith [(abs_le.mp hsup_abs).2]

/-- The multivariate Parisi fractional log-moment operator $T_{S, m} f$ on `Fin κ → ℝ`,
acting via the positive semidefinite matrix square root `CFC.sqrt S` under standard Gaussian
disorder. -/
noncomputable def pottsParisiStep {κ : ℕ} (S : Matrix (Fin κ) (Fin κ) ℝ) (m : ℝ)
    (f : (Fin κ → ℝ) → ℝ) (x : Fin κ → ℝ) : ℝ :=
  if m = 0 then
    ∫ z : Fin κ → ℝ, f (x + (CFC.sqrt S) *ᵥ z) ∂pottsVecGaussianMeasure κ
  else
    m⁻¹ * Real.log (∫ z : Fin κ → ℝ, Real.exp (m * f (x + (CFC.sqrt S) *ᵥ z))
      ∂pottsVecGaussianMeasure κ)

/-- Definitional expansion of `pottsParisiStep`. -/
theorem pottsParisiStep_def {κ : ℕ} (S : Matrix (Fin κ) (Fin κ) ℝ) (m : ℝ)
    (f : (Fin κ → ℝ) → ℝ) (x : Fin κ → ℝ) :
    pottsParisiStep S m f x =
      if m = 0 then
        ∫ z : Fin κ → ℝ, f (x + (CFC.sqrt S) *ᵥ z) ∂pottsVecGaussianMeasure κ
      else
        m⁻¹ * Real.log (∫ z : Fin κ → ℝ, Real.exp (m * f (x + (CFC.sqrt S) *ᵥ z))
          ∂pottsVecGaussianMeasure κ) := by rfl

/-- At `m = 0`, `pottsParisiStep` reduces to linear multivariate Gaussian expectation. -/
@[simp, grind =] theorem pottsParisiStep_zero {κ : ℕ} (S : Matrix (Fin κ) (Fin κ) ℝ)
    (f : (Fin κ → ℝ) → ℝ) (x : Fin κ → ℝ) :
    pottsParisiStep S 0 f x =
      ∫ z : Fin κ → ℝ, f (x + (CFC.sqrt S) *ᵥ z) ∂pottsVecGaussianMeasure κ := by
  simp [pottsParisiStep_def]

/-- Under zero covariance increment `S = 0`, `pottsParisiStep 0 m f` acts as the identity for
every exponent `m : ℝ` and every potential `f`. -/
@[simp, grind =] theorem pottsParisiStep_zero_matrix {κ : ℕ} (m : ℝ)
    (f : (Fin κ → ℝ) → ℝ) (x : Fin κ → ℝ) :
    pottsParisiStep (0 : Matrix (Fin κ) (Fin κ) ℝ) m f x = f x := by
  rw [pottsParisiStep_def, CFC.sqrt_zero]
  simp only [Matrix.zero_mulVec, add_zero, integral_const, probReal_univ, one_smul]
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm, Real.log_exp]

private lemma cfc_sqrt_smul_diagonal {κ : ℕ} {β : ℝ} (hβ : 0 ≤ β) {d : Fin κ → ℝ}
    (hd : ∀ k, 0 ≤ d k) :
    CFC.sqrt ((2 * β ^ 2) • Matrix.diagonal d) =
      Matrix.diagonal (fun k ↦ β * Real.sqrt (2 * d k)) := by
  have hnonneg_diag : ∀ k : Fin κ, 0 ≤ β * Real.sqrt (2 * d k) :=
    fun k ↦ mul_nonneg hβ (Real.sqrt_nonneg _)
  have hR_psd : (Matrix.diagonal (fun k ↦ β * Real.sqrt (2 * d k))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr hnonneg_diag
  have hA_psd : ((2 * β ^ 2) • Matrix.diagonal d).PosSemidef :=
    (Matrix.posSemidef_diagonal_iff.mpr hd).smul (by positivity)
  rw [CFC.sqrt_eq_iff _ _ hA_psd.nonneg hR_psd.nonneg]
  ext i j
  rw [sq, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    rw [smul_eq_mul, ← mul_assoc, mul_comm (β * Real.sqrt (2 * d i)) β, ← mul_assoc, ← sq,
      mul_assoc, Real.mul_self_sqrt (by linarith [hd i])]
    ring
  · simp

/-- Exact Gaussian moment evaluation of `pottsParisiStep` at exponent `m = 1` on a diagonal
covariance matrix `(2 * β ^ 2) • Matrix.diagonal d` applied to `pottsParisiTerm`. -/
theorem pottsParisiStep_diagonal_one_term {κ : ℕ} (hκ : 1 ≤ κ) {β : ℝ} (hβ : 0 ≤ β)
    {d : Fin κ → ℝ} (hd : ∀ k, 0 ≤ d k) (x : Fin κ → ℝ) :
    pottsParisiStep ((2 * β ^ 2) • Matrix.diagonal d) 1 pottsParisiTerm x =
      Finset.univ.logSumExp (fun k ↦ x k + β ^ 2 * d k) := by
  have hne : (Finset.univ : Finset (Fin κ)).Nonempty := ⟨⟨0, hκ⟩, Finset.mem_univ _⟩
  simp only [pottsParisiStep_def, one_ne_zero, ↓reduceIte, inv_one, one_mul,
    cfc_sqrt_smul_diagonal hβ hd]
  have hexp (z : Fin κ → ℝ) :
      Real.exp (pottsParisiTerm (x + Matrix.diagonal (fun k ↦ β * Real.sqrt (2 * d k)) *ᵥ z)) =
        ∑ k : Fin κ, Real.exp (x k + (β * Real.sqrt (2 * d k)) * z k) := by
    rw [pottsParisiTerm_def, Finset.logSumExp_def,
      Real.exp_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Pi.add_apply, Matrix.mulVec_diagonal]
  simp_rw [hexp]
  have hint (k : Fin κ) :
      Integrable (fun z : Fin κ → ℝ ↦ Real.exp (x k + (β * Real.sqrt (2 * d k)) * z k))
        (pottsVecGaussianMeasure κ) := by
    have heq : (fun z : Fin κ → ℝ ↦ Real.exp (x k + (β * Real.sqrt (2 * d k)) * z k)) =
        fun z ↦ Real.exp (x k) *
          Real.exp (∑ j : Fin κ, (if j = k then β * Real.sqrt (2 * d k) else 0) * z j) := by
      ext z; simp [Real.exp_add]
    rw [heq]
    exact (integrable_exp_linear_pottsVecGaussian κ
      (fun j ↦ if j = k then β * Real.sqrt (2 * d k) else 0)).const_mul _
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint k, Finset.logSumExp_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : (fun z : Fin κ → ℝ ↦ Real.exp (x k + (β * Real.sqrt (2 * d k)) * z k)) =
      fun z ↦ Real.exp (x k) *
        Real.exp (∑ j : Fin κ, (if j = k then β * Real.sqrt (2 * d k) else 0) * z j) := by
    ext z; simp [Real.exp_add]
  rw [heq, integral_const_mul, integral_exp_linear_pottsVecGaussian]
  have hsum_sq : (∑ j : Fin κ, (if j = k then β * Real.sqrt (2 * d k) else 0) ^ 2 / 2) =
      β ^ 2 * d k := by
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (by simp)]
    simp only [↓reduceIte]
    rw [mul_pow, Real.sq_sqrt (by linarith [hd k])]
    ring
  rw [hsum_sq, ← Real.exp_add]

private def HasLinearGrowth {κ : ℕ} (f : (Fin κ → ℝ) → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin κ → ℝ, |f x| ≤ C + ∑ k : Fin κ, |x k|

private lemma continuous_pottsParisiTerm {κ : ℕ} (hκ : 1 ≤ κ) :
    Continuous (@pottsParisiTerm κ) := by
  have hne : (Finset.univ : Finset (Fin κ)).Nonempty := ⟨⟨0, hκ⟩, Finset.mem_univ _⟩
  have heq : (@pottsParisiTerm κ) = fun x ↦ Real.log (∑ k : Fin κ, Real.exp (x k)) := by
    ext x
    rw [pottsParisiTerm_def, Finset.logSumExp_def]
  rw [heq]
  refine Continuous.log (by fun_prop) fun x ↦ ?_
  exact (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne).ne'

private lemma hasLinearGrowth_pottsParisiTerm {κ : ℕ} (hκ : 1 ≤ κ) :
    HasLinearGrowth (@pottsParisiTerm κ) :=
  ⟨(continuous_pottsParisiTerm hκ).measurable, Real.log (κ : ℝ),
    Real.log_nonneg (by exact_mod_cast hκ), abs_pottsParisiTerm_le hκ⟩

private lemma pottsParisiStep_preserves {κ : ℕ} (hκ : 1 ≤ κ)
    (S : Matrix (Fin κ) (Fin κ) ℝ) {m : ℝ} (hm : 0 ≤ m) {f : (Fin κ → ℝ) → ℝ}
    (hf_grow : HasLinearGrowth f) (hf_ge : ∀ y, pottsParisiTerm y ≤ f y) :
    HasLinearGrowth (pottsParisiStep S m f) ∧
      ∀ x, pottsParisiTerm x ≤ pottsParisiStep S m f x := by
  have hne : (Finset.univ : Finset (Fin κ)).Nonempty := ⟨⟨0, hκ⟩, Finset.mem_univ _⟩
  obtain ⟨hf_meas, C, hC, hf_bound⟩ := hf_grow
  let A : Matrix (Fin κ) (Fin κ) ℝ := CFC.sqrt S
  let W : ℝ := ∑ i : Fin κ, ∑ j : Fin κ, |A i j|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcont_shift (x : Fin κ → ℝ) : Continuous (fun z : Fin κ → ℝ ↦ x + A *ᵥ z) := by
    rw [continuous_pi_iff]
    intro k
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    fun_prop
  have hlin (x z : Fin κ → ℝ) :
      ∑ k : Fin κ, |(x + A *ᵥ z) k| ≤ (∑ k : Fin κ, |x k|) + W * ∑ j : Fin κ, |z j| := by
    have h1 : ∑ k : Fin κ, |(x + A *ᵥ z) k| ≤
        (∑ k : Fin κ, |x k|) + ∑ k : Fin κ, |(A *ᵥ z) k| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ abs_add_le (x k) ((A *ᵥ z) k)
    have h2 : ∑ k : Fin κ, |(A *ᵥ z) k| ≤ W * ∑ j : Fin κ, |z j| := by
      have hW_swap : W = ∑ j : Fin κ, ∑ k : Fin κ, |A k j| := Finset.sum_comm
      calc ∑ k : Fin κ, |(A *ᵥ z) k|
          ≤ ∑ k : Fin κ, ∑ j : Fin κ, |A k j| * |z j| := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Matrix.mulVec, dotProduct]
            exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
        _ = ∑ j : Fin κ, (∑ k : Fin κ, |A k j|) * |z j| := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
        _ ≤ ∑ j : Fin κ, W * |z j| := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [hW_swap]
            exact Finset.single_le_sum (f := fun j' : Fin κ ↦ ∑ k : Fin κ, |A k j'|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
        _ = W * ∑ j : Fin κ, |z j| := by rw [← Finset.mul_sum]
    linarith
  have hmeas_shift (x : Fin κ → ℝ) :
      Measurable (fun z : Fin κ → ℝ ↦ f (x + A *ᵥ z)) :=
    hf_meas.comp (hcont_shift x).measurable
  have hint_f (x : Fin κ → ℝ) :
      Integrable (fun z : Fin κ → ℝ ↦ f (x + A *ᵥ z)) (pottsVecGaussianMeasure κ) := by
    have hdom : Integrable (fun z : Fin κ → ℝ ↦
        (C + ∑ k : Fin κ, |x k|) + W * ∑ j : Fin κ, |z j|) (pottsVecGaussianMeasure κ) :=
      (integrable_const _).add ((integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_coord_pottsVecGaussian κ j).norm).const_mul W)
    refine hdom.mono' (hmeas_shift x).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    linarith [hf_bound (x + A *ᵥ z), hlin x z]
  have hint_exp (x : Fin κ → ℝ) :
      Integrable (fun z : Fin κ → ℝ ↦ Real.exp (m * f (x + A *ᵥ z)))
        (pottsVecGaussianMeasure κ) := by
    let K : ℝ := Real.exp (m * (C + ∑ k : Fin κ, |x k|))
    have hdom : Integrable (fun z : Fin κ → ℝ ↦
        K * Real.exp ((m * W) * ∑ j : Fin κ, |z j|)) (pottsVecGaussianMeasure κ) :=
      (integrable_exp_abs_sum_pottsVecGaussian κ (m * W)).const_mul K
    refine hdom.mono' ((measurable_const.mul (hmeas_shift x)).exp).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have habs_le : m * f (x + A *ᵥ z) ≤
        m * (C + ∑ k : Fin κ, |x k|) + (m * W) * ∑ j : Fin κ, |z j| := by
      have hf1 : f (x + A *ᵥ z) ≤ (C + ∑ k : Fin κ, |x k|) + W * ∑ j : Fin κ, |z j| := by
        linarith [(abs_le.mp (hf_bound (x + A *ᵥ z))).2, hlin x z]
      nlinarith
    calc Real.exp (m * f (x + A *ᵥ z))
        ≤ Real.exp (m * (C + ∑ k : Fin κ, |x k|) + (m * W) * ∑ j : Fin κ, |z j|) :=
          Real.exp_le_exp.mpr habs_le
      _ = K * Real.exp ((m * W) * ∑ j : Fin κ, |z j|) := Real.exp_add _ _
  have hint_term (x : Fin κ → ℝ) :
      Integrable (fun z : Fin κ → ℝ ↦ pottsParisiTerm (x + A *ᵥ z))
        (pottsVecGaussianMeasure κ) := by
    have hdom : Integrable (fun z : Fin κ → ℝ ↦
        (Real.log (κ : ℝ) + ∑ k : Fin κ, |x k|) + W * ∑ j : Fin κ, |z j|)
        (pottsVecGaussianMeasure κ) :=
      (integrable_const _).add ((integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_coord_pottsVecGaussian κ j).norm).const_mul W)
    have hcont_t : Continuous (fun z : Fin κ → ℝ ↦ pottsParisiTerm (x + A *ᵥ z)) :=
      (continuous_pottsParisiTerm hκ).comp (hcont_shift x)
    refine hdom.mono' hcont_t.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    linarith [abs_pottsParisiTerm_le hκ (x + A *ᵥ z), hlin x z]
  have hjensen_term (x : Fin κ → ℝ) :
      pottsParisiTerm x ≤ ∫ z : Fin κ → ℝ, f (x + A *ᵥ z) ∂pottsVecGaussianMeasure κ := by
    have hconv : ConvexOn ℝ Set.univ (@pottsParisiTerm κ) := Finset.convexOn_univ_logSumExp hne
    have hcont : ContinuousOn (@pottsParisiTerm κ) Set.univ :=
      (continuous_pottsParisiTerm hκ).continuousOn
    have hcoord_int (k : Fin κ) :
        Integrable (fun z : Fin κ → ℝ ↦ (x + A *ᵥ z) k) (pottsVecGaussianMeasure κ) := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact (integrable_const _).add (integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_coord_pottsVecGaussian κ j).const_mul _)
    have haff_int : Integrable (fun z : Fin κ → ℝ ↦ x + A *ᵥ z) (pottsVecGaussianMeasure κ) := by
      have hdecomp : (fun z : Fin κ → ℝ ↦ x + A *ᵥ z) =
          fun z ↦ ∑ k : Fin κ, Pi.single k ((x + A *ᵥ z) k) := by
        ext z k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp]
      exact integrable_finsetSum Finset.univ fun k _ ↦
        (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin κ ↦ ℝ) k).integrable_comp
          (hcoord_int k)
    have hmean_shift : (∫ z : Fin κ → ℝ, (x + A *ᵥ z) ∂pottsVecGaussianMeasure κ) = x := by
      ext k
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin κ) (φ := fun _ ↦ ℝ) k)
        |>.integral_comp_comm haff_int
      simp only [ContinuousLinearMap.proj_apply, Pi.add_apply, Matrix.mulVec, dotProduct] at hproj
      rw [← hproj, integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_coord_pottsVecGaussian κ j).const_mul _), integral_const, probReal_univ,
        one_smul, integral_finsetSum Finset.univ fun j _ ↦
          (integrable_coord_pottsVecGaussian κ j).const_mul _]
      simp [integral_const_mul, integral_coord_pottsVecGaussian]
    have hj := hconv.map_integral_le hcont isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _)
      haff_int (hint_term x)
    rw [hmean_shift] at hj
    exact hj.trans (integral_mono (hint_term x) (hint_f x) fun z ↦ hf_ge (x + A *ᵥ z))
  have hjensen_exp (x : Fin κ → ℝ) (hm_pos : 0 < m) :
      ∫ z : Fin κ → ℝ, f (x + A *ᵥ z) ∂pottsVecGaussianMeasure κ ≤ pottsParisiStep S m f x := by
    rw [pottsParisiStep_def, ite_eq_right_iff.mpr fun h ↦ (hm_pos.ne' h).elim]
    have hconv_exp : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (m * t)) :=
      convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ m)
    have hcont_exp : ContinuousOn (fun t : ℝ ↦ Real.exp (m * t)) Set.univ := by
      rw [continuousOn_univ]; fun_prop
    have hj := hconv_exp.map_integral_le hcont_exp isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) (hint_f x) (hint_exp x)
    have hlog := Real.log_le_log (Real.exp_pos _) hj
    rw [Real.log_exp] at hlog
    rw [le_inv_mul_iff₀ hm_pos]
    linarith
  have hge_all (x : Fin κ → ℝ) : pottsParisiTerm x ≤ pottsParisiStep S m f x := by
    rcases eq_or_lt_of_le hm with rfl | hm_pos
    · rw [pottsParisiStep_zero]
      exact hjensen_term x
    · exact (hjensen_term x).trans (hjensen_exp x hm_pos)
  let C' : ℝ := max C (Real.log (κ : ℝ)) +
    (if m = 0 then W * ∫ z : Fin κ → ℝ, (∑ j : Fin κ, |z j|) ∂pottsVecGaussianMeasure κ
     else m⁻¹ * Real.log (∫ z : Fin κ → ℝ, Real.exp ((m * W) * ∑ j : Fin κ, |z j|)
       ∂pottsVecGaussianMeasure κ))
  have htail_nn : 0 ≤ C' - max C (Real.log (κ : ℝ)) := by
    dsimp only [C']
    rw [add_sub_cancel_left]
    split_ifs with hm0
    · have h2 : 0 ≤ ∫ z : Fin κ → ℝ, (∑ j : Fin κ, |z j|) ∂pottsVecGaussianMeasure κ :=
        integral_nonneg fun z ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      exact mul_nonneg hW h2
    · have h2 : 1 ≤ ∫ z : Fin κ → ℝ, Real.exp ((m * W) * ∑ j : Fin κ, |z j|)
          ∂pottsVecGaussianMeasure κ := by
        have h1_int : (1 : ℝ) = ∫ _ : Fin κ → ℝ, (1 : ℝ) ∂pottsVecGaussianMeasure κ := by
          simp
        rw [h1_int]
        exact integral_mono (integrable_const _)
          (integrable_exp_abs_sum_pottsVecGaussian κ (m * W))
          fun z ↦ Real.one_le_exp (mul_nonneg (mul_nonneg hm hW)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      exact mul_nonneg (inv_nonneg.mpr hm) (Real.log_nonneg h2)
  have hC' : 0 ≤ C' := by
    have h1 : 0 ≤ max C (Real.log (κ : ℝ)) := le_max_of_le_left hC
    linarith
  have hmeas_out : Measurable (pottsParisiStep S m f) := by
    have hcont_add : Continuous (fun p : (Fin κ → ℝ) × (Fin κ → ℝ) ↦ p.1 + A *ᵥ p.2) := by
      rw [continuous_pi_iff]
      intro k
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      fun_prop
    by_cases hm0 : m = 0
    · subst hm0
      have heq : pottsParisiStep S 0 f =
          fun x ↦ ∫ z : Fin κ → ℝ, f (x + A *ᵥ z) ∂pottsVecGaussianMeasure κ := by
        ext x; exact pottsParisiStep_zero S f x
      rw [heq]
      exact (hf_meas.comp hcont_add.measurable).stronglyMeasurable.integral_prod_right'.measurable
    · have heq : pottsParisiStep S m f = fun x ↦
          m⁻¹ * Real.log (∫ z : Fin κ → ℝ, Real.exp (m * f (x + A *ᵥ z))
            ∂pottsVecGaussianMeasure κ) := by
        ext x; rw [pottsParisiStep_def, ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
      rw [heq]
      exact measurable_const.mul ((measurable_const.mul (hf_meas.comp hcont_add.measurable)).exp
        |>.stronglyMeasurable.integral_prod_right'.measurable.log)
  refine ⟨⟨hmeas_out, C', hC', fun x ↦ ?_⟩, hge_all⟩
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hlo1 : -(Real.log (κ : ℝ) + ∑ k : Fin κ, |x k|) ≤ pottsParisiTerm x :=
      (abs_le.mp (abs_pottsParisiTerm_le hκ x)).1
    have hle_max : Real.log (κ : ℝ) ≤ max C (Real.log (κ : ℝ)) := le_max_right _ _
    linarith [hge_all x]
  · by_cases hm0 : m = 0
    · subst hm0
      rw [pottsParisiStep_zero]
      have hpt : (fun z : Fin κ → ℝ ↦ f (x + A *ᵥ z)) ≤
          fun z : Fin κ → ℝ ↦ (C + ∑ k : Fin κ, |x k|) + W * ∑ j : Fin κ, |z j| := by
        intro z
        linarith [(abs_le.mp (hf_bound (x + A *ᵥ z))).2, hlin x z]
      have hint_z : Integrable (fun z : Fin κ → ℝ ↦ ∑ j : Fin κ, |z j|)
          (pottsVecGaussianMeasure κ) :=
        integrable_finsetSum Finset.univ fun j _ ↦ (integrable_coord_pottsVecGaussian κ j).norm
      have hm_int := integral_mono (hint_f x)
        ((integrable_const (C + ∑ k : Fin κ, |x k|)).add (hint_z.const_mul W)) hpt
      simp only [Pi.add_apply] at hm_int
      rw [integral_add (integrable_const _) (hint_z.const_mul W), integral_const,
        probReal_univ, one_smul, integral_const_mul] at hm_int
      have hC_le : C ≤ max C (Real.log (κ : ℝ)) := le_max_left _ _
      dsimp only [C']
      simp only [↓reduceIte]
      linarith
    · rw [pottsParisiStep_def, ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
      let K : ℝ := Real.exp (m * (C + ∑ k : Fin κ, |x k|))
      have hpt : (fun z : Fin κ → ℝ ↦ Real.exp (m * f (x + A *ᵥ z))) ≤
          fun z : Fin κ → ℝ ↦ K * Real.exp ((m * W) * ∑ j : Fin κ, |z j|) := by
        intro z
        have habs_le : m * f (x + A *ᵥ z) ≤
            m * (C + ∑ k : Fin κ, |x k|) + (m * W) * ∑ j : Fin κ, |z j| := by
          have hf1 : f (x + A *ᵥ z) ≤ (C + ∑ k : Fin κ, |x k|) + W * ∑ j : Fin κ, |z j| := by
            linarith [(abs_le.mp (hf_bound (x + A *ᵥ z))).2, hlin x z]
          nlinarith
        exact (Real.exp_le_exp.mpr habs_le).trans_eq (Real.exp_add _ _)
      have hm_int := integral_mono (hint_exp x)
        ((integrable_exp_abs_sum_pottsVecGaussian κ (m * W)).const_mul K) hpt
      rw [integral_const_mul] at hm_int
      have hpos1 : 0 < ∫ z : Fin κ → ℝ, Real.exp (m * f (x + A *ᵥ z))
          ∂pottsVecGaussianMeasure κ :=
        (integral_pos_iff_support_of_nonneg_ae
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _) (hint_exp x)).mpr (by
            simp [Function.support, (Real.exp_pos _).ne'])
      have hpos2 : 0 < ∫ z : Fin κ → ℝ, Real.exp ((m * W) * ∑ j : Fin κ, |z j|)
          ∂pottsVecGaussianMeasure κ :=
        (integral_pos_iff_support_of_nonneg_ae
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          (integrable_exp_abs_sum_pottsVecGaussian κ (m * W))).mpr (by
            simp [Function.support, (Real.exp_pos _).ne'])
      have hlog := Real.log_le_log hpos1 hm_int
      rw [Real.log_mul (Real.exp_ne_zero _) hpos2.ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hm)
      rw [mul_add, inv_mul_cancel_left₀ hm0] at hmul
      have hC_le : C ≤ max C (Real.log (κ : ℝ)) := le_max_left _ _
      dsimp only [C']
      rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
      linarith

end ParisiOperator

/-! ### 2. Dyadic cascade and continuum Parisi potential -/

section DyadicCascade

/-- Backward dyadic Parisi cascade at level `n : ℕ` and remaining step count `r : ℕ`,
propagating `pottsParisiTerm` across increments
`Δ_{n, ℓ} = π ((ℓ + 1) / 2^n) - π (ℓ / 2^n)` with weights `(ℓ + 1) / 2^n`. -/
noncomputable def pottsParisiDyadicAux {κ : ℕ} (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) (β : ℝ)
    (n : ℕ) : ℕ → (Fin κ → ℝ) → ℝ
  | 0 => pottsParisiTerm
  | r + 1 =>
    let ℓ : ℕ := 2 ^ n - (r + 1)
    let u₀ : ℝ := (ℓ : ℝ) / ((2 : ℝ) ^ n)
    let u₁ : ℝ := ((ℓ + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ n)
    let m : ℝ := ((ℓ + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ n)
    pottsParisiStep ((2 * β ^ 2) • (π u₁ - π u₀)) m (pottsParisiDyadicAux π β n r)

/-- Level-`n` dyadic Parisi cascade potential $\Phi_{\pi, n}(\beta, \lambda)$ evaluated at
$\lambda \in \mathbb{R}^\kappa$. -/
noncomputable def pottsParisiDyadic {κ : ℕ} (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) (β : ℝ)
    (n : ℕ) (lam : Fin κ → ℝ) : ℝ :=
  pottsParisiDyadicAux π β n (2 ^ n) lam

/-- Definitional expansion of `pottsParisiDyadic`. -/
theorem pottsParisiDyadic_def {κ : ℕ} (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) (β : ℝ)
    (n : ℕ) (lam : Fin κ → ℝ) :
    pottsParisiDyadic π β n lam = pottsParisiDyadicAux π β n (2 ^ n) lam := by rfl

private lemma pottsParisiTerm_le_pottsParisiDyadicAux {κ : ℕ} (hκ : 1 ≤ κ)
    (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) (β : ℝ) (n : ℕ) :
    ∀ r : ℕ, HasLinearGrowth (pottsParisiDyadicAux π β n r) ∧
      ∀ x : Fin κ → ℝ, pottsParisiTerm x ≤ pottsParisiDyadicAux π β n r x
  | 0 => ⟨hasLinearGrowth_pottsParisiTerm hκ, fun _ ↦ le_rfl⟩
  | r + 1 => by
      obtain ⟨ih_grow, ih_ge⟩ := pottsParisiTerm_le_pottsParisiDyadicAux hκ π β n r
      refine pottsParisiStep_preserves hκ _ ?_ ih_grow ih_ge
      positivity

/-- Universal terminal lower bound on the dyadic cascade: for `1 ≤ κ`,
`pottsParisiTerm lam ≤ pottsParisiDyadic π β n lam`. -/
theorem pottsParisiTerm_le_pottsParisiDyadic {κ : ℕ} (hκ : 1 ≤ κ)
    (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) (β : ℝ) (n : ℕ) (lam : Fin κ → ℝ) :
    pottsParisiTerm lam ≤ pottsParisiDyadic π β n lam := by
  rw [pottsParisiDyadic_def]
  exact (pottsParisiTerm_le_pottsParisiDyadicAux hκ π β n (2 ^ n)).2 lam

/-- The continuum Potts Parisi cascade potential
$\Phi_\pi(\beta, \lambda) = \inf_{n \ge 0} \Phi_{\pi, n}(\beta, \lambda)$. -/
noncomputable def pottsParisiCascade {κ : ℕ} (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) (β : ℝ)
    (lam : Fin κ → ℝ) : ℝ :=
  ⨅ n : ℕ, pottsParisiDyadic π β n lam

/-- Definitional expansion of `pottsParisiCascade`. -/
theorem pottsParisiCascade_def {κ : ℕ} (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) (β : ℝ)
    (lam : Fin κ → ℝ) :
    pottsParisiCascade π β lam = ⨅ n : ℕ, pottsParisiDyadic π β n lam := by rfl

/-- Universal terminal lower bound on `pottsParisiCascade`: for `1 ≤ κ`,
`pottsParisiTerm lam ≤ pottsParisiCascade π β lam`. -/
theorem pottsParisiTerm_le_pottsParisiCascade {κ : ℕ} (hκ : 1 ≤ κ)
    (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) (β : ℝ) (lam : Fin κ → ℝ) :
    pottsParisiTerm lam ≤ pottsParisiCascade π β lam := by
  rw [pottsParisiCascade_def]
  exact le_ciInf fun n ↦ pottsParisiTerm_le_pottsParisiDyadic hκ π β n lam

private lemma pottsParisiDyadicAux_pottsZeroStepPath {κ : ℕ} (hκ : 1 ≤ κ) {β : ℝ} (hβ : 0 ≤ β)
    {d : Fin κ → ℝ} (hd : ∀ k, 0 ≤ d k) (n : ℕ) :
    ∀ r : ℕ, 1 ≤ r → r ≤ 2 ^ n →
      pottsParisiDyadicAux (pottsZeroStepPath d) β n r =
        fun x ↦ Finset.univ.logSumExp (fun k ↦ x k + β ^ 2 * d k)
  | 0, hr, _ => by omega
  | 1, _, hn => by
      ext x
      have hℓ : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hn
      have hu₀ : ((2 ^ n - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ n) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast Nat.sub_lt (Nat.one_le_two_pow) zero_lt_one
      have hu₁ : ((2 ^ n - 1 + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ n) = 1 := by
        rw [hℓ, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
      rw [pottsParisiDyadicAux]
      simp only [pottsZeroStepPath_of_lt_one d hu₀, hu₁, pottsZeroStepPath_one d, sub_zero]
      exact pottsParisiStep_diagonal_one_term hκ hβ hd x
  | r + 2, _, hr => by
      have ih := pottsParisiDyadicAux_pottsZeroStepPath hκ hβ hd n (r + 1) (by omega) (by omega)
      ext x
      have hu₀ : ((2 ^ n - (r + 2) : ℕ) : ℝ) / ((2 : ℝ) ^ n) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast (by omega : 2 ^ n - (r + 2) < 2 ^ n)
      have hu₁ : ((2 ^ n - (r + 2) + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ n) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast (by omega : 2 ^ n - (r + 2) + 1 < 2 ^ n)
      rw [pottsParisiDyadicAux]
      simp only [pottsZeroStepPath_of_lt_one d hu₀, pottsZeroStepPath_of_lt_one d hu₁,
        sub_self, smul_zero, pottsParisiStep_zero_matrix, ih]

/-- Exact evaluation of `pottsParisiDyadic` on `pottsZeroStepPath d` at every dyadic level `n`. -/
theorem pottsParisiDyadic_pottsZeroStepPath {κ : ℕ} (hκ : 1 ≤ κ) {β : ℝ} (hβ : 0 ≤ β)
    {d : Fin κ → ℝ} (hd : ∀ k, 0 ≤ d k) (n : ℕ) (lam : Fin κ → ℝ) :
    pottsParisiDyadic (pottsZeroStepPath d) β n lam =
      Finset.univ.logSumExp (fun k ↦ lam k + β ^ 2 * d k) := by
  rw [pottsParisiDyadic_def]
  exact congrFun
    (pottsParisiDyadicAux_pottsZeroStepPath hκ hβ hd n (2 ^ n) Nat.one_le_two_pow le_rfl) lam

/-- Exact evaluation of `pottsParisiCascade` on `pottsZeroStepPath d`. -/
theorem pottsParisiCascade_pottsZeroStepPath {κ : ℕ} (hκ : 1 ≤ κ) {β : ℝ} (hβ : 0 ≤ β)
    {d : Fin κ → ℝ} (hd : ∀ k, 0 ≤ d k) (lam : Fin κ → ℝ) :
    pottsParisiCascade (pottsZeroStepPath d) β lam =
      Finset.univ.logSumExp (fun k ↦ lam k + β ^ 2 * d k) := by
  rw [pottsParisiCascade_def]
  simp_rw [pottsParisiDyadic_pottsZeroStepPath hκ hβ hd]
  exact ciInf_const

end DyadicCascade

/-! ### 3. Potts Parisi variational functional and replica-symmetric upper bound -/

section ParisiVariationalFunctional

/-- The multiplier-indexed Potts Parisi functional
$\mathscr{P}_\beta(\pi, \lambda) = \Phi_\pi(\beta, \lambda) - \sum_k d_k \lambda_k -
\frac{\beta^2}{2}\bigl(\sum_k d_k^2 - \int_0^1 \|\pi(u)\|_F^2\,\mathrm{d}u\bigr)$. -/
noncomputable def pottsParisiFunctionalMultiplier {κ : ℕ} (β : ℝ) (d : Fin κ → ℝ)
    (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) (lam : Fin κ → ℝ) : ℝ :=
  pottsParisiCascade π β lam - (∑ k : Fin κ, d k * lam k) -
    (β ^ 2 / 2) * ((∑ k : Fin κ, (d k) ^ 2) -
      ∫ u in (0 : ℝ)..1, ∑ i : Fin κ, ∑ j : Fin κ, (π u i j) ^ 2)

/-- Definitional expansion of `pottsParisiFunctionalMultiplier`. -/
theorem pottsParisiFunctionalMultiplier_def {κ : ℕ} (β : ℝ) (d : Fin κ → ℝ)
    (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) (lam : Fin κ → ℝ) :
    pottsParisiFunctionalMultiplier β d π lam =
      pottsParisiCascade π β lam - (∑ k : Fin κ, d k * lam k) -
        (β ^ 2 / 2) * ((∑ k : Fin κ, (d k) ^ 2) -
          ∫ u in (0 : ℝ)..1, ∑ i : Fin κ, ∑ j : Fin κ, (π u i j) ^ 2) := by rfl

/-- The Potts Parisi variational functional
$\mathscr{P}_\beta(\pi) = \inf_{\lambda \in \mathbb{R}^\kappa} \mathscr{P}_\beta(\pi, \lambda)$. -/
noncomputable def pottsParisiFunctional {κ : ℕ} (β : ℝ) (d : Fin κ → ℝ)
    (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) : ℝ :=
  sInf (Set.range (pottsParisiFunctionalMultiplier β d π))

/-- Definitional expansion of `pottsParisiFunctional`. -/
theorem pottsParisiFunctional_def {κ : ℕ} (β : ℝ) (d : Fin κ → ℝ)
    (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) :
    pottsParisiFunctional β d π =
      sInf (Set.range (pottsParisiFunctionalMultiplier β d π)) := by rfl

private lemma integral_sum_sq_nonneg {κ : ℕ} (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) :
    0 ≤ ∫ u in (0 : ℝ)..1, ∑ i : Fin κ, ∑ j : Fin κ, (π u i j) ^ 2 := by
  refine intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Universal lower bound on `pottsParisiFunctionalMultiplier`**: for `d ∈ pottsColorSimplex κ`,
`π : ℝ → Matrix (Fin κ) (Fin κ) ℝ`, and every `lam : Fin κ → ℝ`,
$\mathscr{P}_\beta(\pi, \lambda) \ge -\frac{\beta^2}{2} \sum_k d_k^2$. -/
theorem pottsParisiFunctionalMultiplier_ge {κ : ℕ} {d : Fin κ → ℝ}
    (hd : d ∈ pottsColorSimplex κ) (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ)
    (β : ℝ) (lam : Fin κ → ℝ) :
    -(β ^ 2 / 2) * (∑ k : Fin κ, (d k) ^ 2) ≤ pottsParisiFunctionalMultiplier β d π lam := by
  have hd' := mem_pottsColorSimplex_iff.mp hd
  have hκ : 1 ≤ κ := by
    by_contra h0
    have hk0 : κ = 0 := by omega
    subst hk0
    have hsum := hd'.2
    simp at hsum
  have hterm_ge : ∑ k : Fin κ, d k * lam k ≤ pottsParisiTerm lam := by
    have hsimplex : (Finset.univ : Finset (Fin κ)).IsSimplexWeightOn d :=
      Finset.isSimplexWeightOn_iff.mpr ⟨fun k _ ↦ (hd'.1 k).1, hd'.2⟩
    have hj := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hsimplex lam
    have hlog_le : ∑ k : Fin κ, d k * Real.log (d k) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ ↦ ?_
      rcases eq_or_lt_of_le (hd'.1 k).1 with h0 | hpos
      · simp [← h0]
      · exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le (hd'.1 k).2)
    rw [pottsParisiTerm_def]
    linarith
  have hcasc := hterm_ge.trans (pottsParisiTerm_le_pottsParisiCascade hκ π β lam)
  have hint := integral_sum_sq_nonneg π
  have hpen : 0 ≤ (β ^ 2 / 2) * ∫ u in (0 : ℝ)..1, ∑ i : Fin κ, ∑ j : Fin κ, (π u i j) ^ 2 :=
    mul_nonneg (by positivity) hint
  rw [pottsParisiFunctionalMultiplier_def]
  linarith

/-- Lower boundedness of `Set.range (pottsParisiFunctionalMultiplier β d π)` for
`d ∈ pottsColorSimplex κ`. -/
theorem bddBelow_range_pottsParisiFunctionalMultiplier {κ : ℕ} {d : Fin κ → ℝ}
    (hd : d ∈ pottsColorSimplex κ) (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) (β : ℝ) :
    BddBelow (Set.range (pottsParisiFunctionalMultiplier β d π)) :=
  ⟨-(β ^ 2 / 2) * (∑ k : Fin κ, (d k) ^ 2), by
    rintro _ ⟨lam, rfl⟩
    exact pottsParisiFunctionalMultiplier_ge hd π β lam⟩

/-- Upper bound `pottsParisiFunctional β d π ≤ pottsParisiFunctionalMultiplier β d π lam` for any
path `π` and multiplier `lam`. -/
theorem pottsParisiFunctional_le_multiplier {κ : ℕ} {d : Fin κ → ℝ}
    (hd : d ∈ pottsColorSimplex κ) (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ)
    (β : ℝ) (lam : Fin κ → ℝ) :
    pottsParisiFunctional β d π ≤ pottsParisiFunctionalMultiplier β d π lam := by
  rw [pottsParisiFunctional_def]
  exact csInf_le (bddBelow_range_pottsParisiFunctionalMultiplier hd π β) (Set.mem_range_self lam)

/-- **Universal lower bound on `pottsParisiFunctional`**: for `d ∈ pottsColorSimplex κ`,
$\mathscr{P}_\beta(\pi) \ge -\frac{\beta^2}{2} \sum_k d_k^2$. -/
theorem pottsParisiFunctional_ge {κ : ℕ} {d : Fin κ → ℝ}
    (hd : d ∈ pottsColorSimplex κ) (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) (β : ℝ) :
    -(β ^ 2 / 2) * (∑ k : Fin κ, (d k) ^ 2) ≤ pottsParisiFunctional β d π := by
  rw [pottsParisiFunctional_def]
  refine le_csInf ⟨pottsParisiFunctionalMultiplier β d π 0, Set.mem_range_self 0⟩ ?_
  rintro _ ⟨lam, rfl⟩
  exact pottsParisiFunctionalMultiplier_ge hd π β lam

/-- Exact evaluation of `pottsParisiFunctionalMultiplier` on `pottsZeroStepPath d` at `lam = 0`. -/
theorem pottsParisiFunctionalMultiplier_pottsZeroStepPath_zero {κ : ℕ} (hκ : 1 ≤ κ)
    {β : ℝ} (hβ : 0 ≤ β) {d : Fin κ → ℝ} (hd : ∀ k, 0 ≤ d k) :
    pottsParisiFunctionalMultiplier β d (pottsZeroStepPath d) 0 =
      Finset.univ.logSumExp (fun k ↦ β ^ 2 * d k) - (β ^ 2 / 2) * (∑ k : Fin κ, (d k) ^ 2) := by
  rw [pottsParisiFunctionalMultiplier_def, pottsParisiCascade_pottsZeroStepPath hκ hβ hd 0]
  have hint_zero : (∫ u in (0 : ℝ)..1,
      ∑ i : Fin κ, ∑ j : Fin κ, (pottsZeroStepPath d u i j) ^ 2) = 0 := by
    have hae : ∀ᵐ u ∂volume.restrict (Set.uIoc (0 : ℝ) 1),
        ∑ i : Fin κ, ∑ j : Fin κ, (pottsZeroStepPath d u i j) ^ 2 = 0 := by
      have hne1 : ∀ᵐ u ∂volume.restrict (Set.uIoc (0 : ℝ) 1), u ≠ 1 :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 1))
      filter_upwards [ae_restrict_mem measurableSet_uIoc, hne1] with u hu hu1
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hlt : u < 1 := lt_of_le_of_ne hu.2 hu1
      simp [pottsZeroStepPath_of_lt_one d hlt]
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae),
      intervalIntegral.integral_zero]
  simp [hint_zero]

/-- **Balanced replica-symmetric upper bound on `pottsZeroStepPath (uniformColorProp κ)`**:
for `1 ≤ κ` and `0 ≤ β`,
$\mathscr{P}_\beta(\pi_{u_\kappa}^{\mathrm{zero}}) \le \log \kappa + \frac{\beta^2}{2\kappa}$. -/
theorem pottsParisiFunctional_pottsZeroStepPath_uniform_le {κ : ℕ} (hκ : 1 ≤ κ)
    {β : ℝ} (hβ : 0 ≤ β) :
    pottsParisiFunctional β (uniformColorProp κ) (pottsZeroStepPath (uniformColorProp κ)) ≤
      Real.log (κ : ℝ) + β ^ 2 / (2 * (κ : ℝ)) := by
  have hd_mem := uniformColorProp_mem_pottsColorSimplex hκ
  have hd_nn : ∀ k : Fin κ, 0 ≤ uniformColorProp κ k :=
    fun k ↦ ((mem_pottsColorSimplex_iff.mp hd_mem).1 k).1
  have hne : (Finset.univ : Finset (Fin κ)).Nonempty := ⟨⟨0, hκ⟩, Finset.mem_univ _⟩
  have hκ_ne : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (pottsParisiFunctional_le_multiplier hd_mem (pottsZeroStepPath (uniformColorProp κ))
    β 0).trans_eq ?_
  rw [pottsParisiFunctionalMultiplier_pottsZeroStepPath_zero hκ hβ hd_nn]
  simp only [uniformColorProp_apply, Finset.logSumExp_const hne, Finset.card_univ,
    Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
  field_simp [hκ_ne]
  ring

/-- **Balanced variational infimum upper bound**: for every `1 ≤ κ` and `0 ≤ β`,
$$
\inf_{\pi \in \Pi_{u_\kappa}} \mathscr{P}_\beta(\pi) \le \log \kappa + \frac{\beta^2}{2\kappa}.
$$ -/
theorem sInf_pottsParisiFunctional_uniform_le {κ : ℕ} (hκ : 1 ≤ κ) {β : ℝ} (hβ : 0 ≤ β) :
    sInf (pottsParisiFunctional β (uniformColorProp κ) ''
      pottsMatrixPathSpace (uniformColorProp κ)) ≤
        Real.log (κ : ℝ) + β ^ 2 / (2 * (κ : ℝ)) := by
  have hd_mem := uniformColorProp_mem_pottsColorSimplex hκ
  have hd_nn : ∀ k : Fin κ, 0 ≤ uniformColorProp κ k :=
    fun k ↦ ((mem_pottsColorSimplex_iff.mp hd_mem).1 k).1
  have hbdd : BddBelow (pottsParisiFunctional β (uniformColorProp κ) ''
      pottsMatrixPathSpace (uniformColorProp κ)) :=
    ⟨-(β ^ 2 / 2) * (∑ k : Fin κ, (uniformColorProp κ k) ^ 2), by
      rintro _ ⟨π, _, rfl⟩
      exact pottsParisiFunctional_ge hd_mem π β⟩
  have hmem : pottsParisiFunctional β (uniformColorProp κ)
      (pottsZeroStepPath (uniformColorProp κ)) ∈
      pottsParisiFunctional β (uniformColorProp κ) ''
        pottsMatrixPathSpace (uniformColorProp κ) :=
    ⟨pottsZeroStepPath (uniformColorProp κ),
      mem_pottsMatrixPathSpace_iff.mpr (isPottsMatrixPath_pottsZeroStepPath hd_nn), rfl⟩
  exact (csInf_le hbdd hmem).trans (pottsParisiFunctional_pottsZeroStepPath_uniform_le hκ hβ)

end ParisiVariationalFunctional

end PaperLib.ProbabilityTheory
