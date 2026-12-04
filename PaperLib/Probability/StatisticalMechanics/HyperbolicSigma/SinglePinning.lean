module

public import PaperLib.Combinatorics.MatrixTree.TreeGradient
public import PaperLib.Probability.StatisticalMechanics.HyperbolicSigma.SabotTarres

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Single-Pinning Factorization and Shift Invariance for `H^{2|2}`

When the pinning field of the `H^{2|2}` hyperbolic sigma model is concentrated at a single anchor
vertex `x : V`, `ε = singlePinning x ε₀` with `0 ≤ ε₀`, the horospherical marginal `t`-density
factorizes into the product of a one-dimensional anchor density for `t x` and a pinning-independent
gradient density for `τ = fun v : {v : V // v ≠ x} ↦ t v.1 - t x`. When `0 < ε₀`, the anchor and
gradient coordinates are independent under the measure-preserving anchor-shift equivalence, both
factors are probability densities, expectations of shift-invariant observables reduce to the
gradient marginal (independent of `ε₀ > 0`), and the exponential gradient moment equals `1`.

## Main declarations

- Anchor marginal density: `anchorMarginalDensity`, `anchorMarginalDensity_def`,
  `anchorMarginalDensity_apply`, `anchorMarginalDensity_nonneg`,
  `continuous_anchorMarginalDensity`, `measurable_anchorMarginalDensity`,
  `lintegral_anchorMarginalDensity`, `integrable_anchorMarginalDensity`,
  `integral_anchorMarginalDensity`, `lintegral_exp_mul_anchorMarginalDensity`,
  `integrable_exp_mul_anchorMarginalDensity`, `integral_exp_mul_anchorMarginalDensity`.
- Gradient marginal density: `gradientMarginalDensity`, `gradientMarginalDensity_def`,
  `gradientMarginalDensity_apply`, `gradientMarginalDensity_nonneg`,
  `continuous_gradientMarginalDensity`, `measurable_gradientMarginalDensity`.
- Determinant factorization: `det_horosphericalMatrix_singlePinning`.
- Single-pinning factorization & shift invariance: `horosphericalMarginalDensity_singlePinning`,
  `lintegral_gradientMarginalDensity`, `integrable_gradientMarginalDensity`,
  `integral_gradientMarginalDensity`, `lintegral_exp_mul_gradientMarginalDensity`,
  `integrable_exp_mul_gradientMarginalDensity`, `integral_exp_mul_gradientMarginalDensity`,
  `lintegral_horosphericalMarginalDensity_singlePinning_eq_gradient`,
  `lintegral_horosphericalMarginalDensity_singlePinning_eq_of_pos`,
  `lintegral_exp_sub_mul_horosphericalMarginalDensity_singlePinning`,
  `integrable_exp_sub_mul_horosphericalMarginalDensity_singlePinning`,
  `integral_exp_sub_mul_horosphericalMarginalDensity_singlePinning`,
  `integral_horosphericalMarginalDensity_singlePinning_eq_gradient`,
  `integral_horosphericalMarginalDensity_singlePinning_eq_of_pos`.
- Non-vacuity witnesses on `ℝ` and `Fin 2`:
  `integral_anchorMarginalDensity_one`, `integral_exp_mul_anchorMarginalDensity_one`,
  `integral_gradientMarginalDensity_top_fin_two`,
  `integral_exp_mul_gradientMarginalDensity_top_fin_two`,
  `integral_exp_sub_mul_horosphericalMarginalDensity_top_fin_two`.
-/

public section

open MeasureTheory Real
open scoped ENNReal Finset Matrix Real

namespace PaperLib.ProbabilityTheory

/-! ### 1. Private integration and finite-indexing helpers -/

section Helpers

private lemma integrable_of_lintegral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : AEStronglyMeasurable f μ) (hnn : ∀ x, 0 ≤ f x)
    (hl : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) : Integrable f μ :=
  ⟨hm, by rw [HasFiniteIntegral]; simp_rw [eNorm_eq_ofReal (hnn _), hl]; exact ENNReal.one_lt_top⟩

private lemma integral_eq_one_of_lintegral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hi : Integrable f μ) (hnn : ∀ x, 0 ≤ f x)
    (hl : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) : ∫ x, f x ∂μ = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn), ← ENNReal.ofReal_one] at hl
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp hl

private lemma sum_eq_add_sum_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V)
    (f : V → ℝ) : ∑ i : V, f i = f v₀ + ∑ i : {i : V // i ≠ v₀}, f i.1 := by
  rw [← Fintype.sum_equiv (Equiv.sumCompl (· = v₀)) (f ∘ Equiv.sumCompl (· = v₀)) f (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

private lemma prod_eq_mul_prod_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V)
    (f : V → ℝ) : ∏ i : V, f i = f v₀ * ∏ i : {i : V // i ≠ v₀}, f i.1 := by
  rw [← Fintype.prod_equiv (Equiv.sumCompl (· = v₀)) (f ∘ Equiv.sumCompl (· = v₀)) f (fun _ ↦ rfl),
    Fintype.prod_sum_type, Fintype.prod_unique]
  rfl

private lemma card_eq_card_subtype_ne_add_one {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) :
    Fintype.card V = Fintype.card {i : V // i ≠ v₀} + 1 := by
  have h := Fintype.card_congr (Equiv.sumCompl (· = v₀))
  rw [Fintype.card_sum, Fintype.card_unique] at h
  change 1 + Fintype.card {i : V // i ≠ v₀} = Fintype.card V at h
  omega

private lemma continuous_extendZeroAt {V : Type*} (x : V) :
    Continuous (SimpleGraph.extendZeroAt x : ({v : V // v ≠ x} → ℝ) → (V → ℝ)) :=
  continuous_pi fun i ↦ eq_or_ne i x |>.elim
    (fun h ↦ h ▸ by simp_rw [SimpleGraph.extendZeroAt_self]; exact continuous_const)
    fun hi ↦ by
      simp_rw [SimpleGraph.extendZeroAt_of_ne x _ hi]
      exact continuous_apply (⟨i, hi⟩ : {v : V // v ≠ x})

private lemma extendZeroAt_sub_anchor {V : Type*} (x : V) (t : V → ℝ) (u : V) :
    SimpleGraph.extendZeroAt x (fun v : {v : V // v ≠ x} ↦ t v.1 - t x) u = t u - t x := by
  rcases eq_or_ne u x with rfl | hu
  · simp
  · simp [SimpleGraph.extendZeroAt_of_ne x _ hu]

end Helpers

/-! ### 2. One-dimensional anchor marginal density -/

section AnchorDensity

/-- One-dimensional anchor marginal density
`u ↦ √(ε₀ / (2π)) * exp (-u / 2) * exp (-ε₀ * (cosh u - 1))`. -/
noncomputable def anchorMarginalDensity (ε₀ u : ℝ) : ℝ :=
  √(ε₀ / (2 * π)) * exp (-u / 2) * exp (-ε₀ * (cosh u - 1))

/-- Defining formula for `anchorMarginalDensity`. -/
theorem anchorMarginalDensity_def (ε₀ : ℝ) :
    anchorMarginalDensity ε₀ = fun u ↦
      √(ε₀ / (2 * π)) * exp (-u / 2) * exp (-ε₀ * (cosh u - 1)) := by rfl

/-- Evaluation of `anchorMarginalDensity`. -/
@[simp, grind =]
theorem anchorMarginalDensity_apply (ε₀ u : ℝ) :
    anchorMarginalDensity ε₀ u =
      √(ε₀ / (2 * π)) * exp (-u / 2) * exp (-ε₀ * (cosh u - 1)) := by rfl

/-- Nonnegativity of `anchorMarginalDensity`. -/
theorem anchorMarginalDensity_nonneg (ε₀ u : ℝ) : 0 ≤ anchorMarginalDensity ε₀ u := by
  simp only [anchorMarginalDensity_apply]
  positivity

/-- Continuity of `anchorMarginalDensity ε₀`. -/
theorem continuous_anchorMarginalDensity (ε₀ : ℝ) : Continuous (anchorMarginalDensity ε₀) := by
  simp_rw [anchorMarginalDensity_def]
  fun_prop

/-- Measurability of `anchorMarginalDensity ε₀`. -/
@[fun_prop]
theorem measurable_anchorMarginalDensity (ε₀ : ℝ) : Measurable (anchorMarginalDensity ε₀) :=
  (continuous_anchorMarginalDensity ε₀).measurable

private lemma anchorMarginalDensity_eq_unit {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (u : ℝ) :
    anchorMarginalDensity ε₀ u = horosphericalMarginalDensity (⊥ : SimpleGraph Unit)
      (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ ε₀) (fun _ ↦ u) := by
  classical
  rw [horosphericalMarginalDensity_apply, anchorMarginalDensity_apply]
  have hdet : (horosphericalMatrix (⊥ : SimpleGraph Unit) (fun _ _ ↦ (0 : ℝ))
      (fun _ ↦ ε₀) (fun _ ↦ u)).det = ε₀ * exp u := by
    rw [Matrix.det_unique, horosphericalMatrix_def, Matrix.add_apply,
      unpinnedHorosphericalMatrix_apply_diag, pinningDiagMatrix_apply_diag]
    simp
  rw [hdet, sqrt_mul hε₀,
    show √(exp u) = exp (u / 2) by rw [sqrt_eq_rpow, ← exp_mul]; congr 1; ring,
    Fintype.card_unique, pow_one, Fintype.prod_unique,
    show ∑ _ : Unit, ∑ _ : Unit, (if (⊥ : SimpleGraph Unit).Adj () () then
      (0 : ℝ) * (cosh (u - u) - 1) else 0) = 0 by simp,
    show ∑ _ : Unit, ε₀ * (cosh u - 1) = ε₀ * (cosh u - 1) by simp,
    mul_zero, zero_sub, sqrt_div hε₀, div_eq_mul_inv,
    show exp (-u / 2) = exp (-u) * exp (u / 2) by rw [← exp_add]; congr 1; ring,
    show -ε₀ * (cosh u - 1) = -(ε₀ * (cosh u - 1)) by ring]
  ring

/-- Normalization of `anchorMarginalDensity ε₀` (`lintegral` form) for `0 < ε₀`. -/
theorem lintegral_anchorMarginalDensity {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∫⁻ u : ℝ, ENNReal.ofReal (anchorMarginalDensity ε₀ u) = 1 := by
  have hu := lintegral_horosphericalMarginalDensity (⊥ : SimpleGraph Unit) (β := fun _ _ ↦ (0 : ℝ))
    (fun _ _ ↦ rfl) (fun _ _ h ↦ False.elim h) ⟨fun _ ↦ hε₀.le, fun v ↦ ⟨v, .refl _, hε₀⟩⟩
  have hcomp := (volume_preserving_funUnique Unit ℝ).symm.lintegral_comp
    (f := fun t : Unit → ℝ ↦ ENNReal.ofReal
      (horosphericalMarginalDensity (⊥ : SimpleGraph Unit) (fun _ _ ↦ 0) (fun _ ↦ ε₀) t))
    (ENNReal.measurable_ofReal.comp (measurable_horosphericalMarginalDensity _ _ _))
  exact (lintegral_congr fun u ↦
    congrArg ENNReal.ofReal (anchorMarginalDensity_eq_unit hε₀.le u)).trans (hcomp.trans hu)

/-- Integrability of `anchorMarginalDensity ε₀` for `0 < ε₀`. -/
theorem integrable_anchorMarginalDensity {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Integrable (anchorMarginalDensity ε₀) volume :=
  integrable_of_lintegral_eq_one (continuous_anchorMarginalDensity ε₀).aestronglyMeasurable
    (anchorMarginalDensity_nonneg ε₀) (lintegral_anchorMarginalDensity hε₀)

/-- Normalization of `anchorMarginalDensity ε₀` for `0 < ε₀`:
`∫ u : ℝ, anchorMarginalDensity ε₀ u = 1`. -/
theorem integral_anchorMarginalDensity {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∫ u : ℝ, anchorMarginalDensity ε₀ u = 1 :=
  integral_eq_one_of_lintegral_eq_one (integrable_anchorMarginalDensity hε₀)
    (anchorMarginalDensity_nonneg ε₀) (lintegral_anchorMarginalDensity hε₀)

/-- Exponential moment of `anchorMarginalDensity ε₀` (`lintegral` form) for `0 < ε₀`. -/
theorem lintegral_exp_mul_anchorMarginalDensity {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∫⁻ u : ℝ, ENNReal.ofReal (exp u * anchorMarginalDensity ε₀ u) = 1 := by
  have hu := lintegral_exp_mul_horosphericalMarginalDensity (⊥ : SimpleGraph Unit)
    (β := fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ rfl) (fun _ _ h ↦ False.elim h)
    ⟨fun _ ↦ hε₀.le, fun v ↦ ⟨v, .refl _, hε₀⟩⟩ ()
  have hcomp := (volume_preserving_funUnique Unit ℝ).symm.lintegral_comp
    (f := fun t : Unit → ℝ ↦ ENNReal.ofReal (exp (t ()) *
      horosphericalMarginalDensity (⊥ : SimpleGraph Unit) (fun _ _ ↦ 0) (fun _ ↦ ε₀) t))
    (ENNReal.measurable_ofReal.comp ((measurable_exp.comp (measurable_pi_apply ())).mul
      (measurable_horosphericalMarginalDensity _ _ _)))
  exact (lintegral_congr fun u ↦ congrArg ENNReal.ofReal
    (congrArg (exp u * ·) (anchorMarginalDensity_eq_unit hε₀.le u))).trans (hcomp.trans hu)

/-- Integrability of `u ↦ exp u * anchorMarginalDensity ε₀ u` for `0 < ε₀`. -/
theorem integrable_exp_mul_anchorMarginalDensity {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Integrable (fun u : ℝ ↦ exp u * anchorMarginalDensity ε₀ u) volume :=
  integrable_of_lintegral_eq_one
    (continuous_exp.mul (continuous_anchorMarginalDensity ε₀)).aestronglyMeasurable
    (fun u ↦ mul_nonneg (exp_nonneg _) (anchorMarginalDensity_nonneg ε₀ u))
    (lintegral_exp_mul_anchorMarginalDensity hε₀)

/-- Exponential moment of `anchorMarginalDensity ε₀` for `0 < ε₀`:
`∫ u : ℝ, exp u * anchorMarginalDensity ε₀ u = 1`. -/
theorem integral_exp_mul_anchorMarginalDensity {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∫ u : ℝ, exp u * anchorMarginalDensity ε₀ u = 1 :=
  integral_eq_one_of_lintegral_eq_one (integrable_exp_mul_anchorMarginalDensity hε₀)
    (fun u ↦ mul_nonneg (exp_nonneg _) (anchorMarginalDensity_nonneg ε₀ u))
    (lintegral_exp_mul_anchorMarginalDensity hε₀)

end AnchorDensity

/-! ### 3. Gradient marginal density and determinant factorization -/

section GradientAndDeterminant

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pinning-independent marginal density of the gradient field `τ : {v : V // v ≠ x} → ℝ` on
`(G, β)` anchored at `x : V`. -/
noncomputable def gradientMarginalDensity (G : SimpleGraph V) (β : V → V → ℝ) (x : V)
    (τ : {v : V // v ≠ x} → ℝ) : ℝ :=
  let t₀ := SimpleGraph.extendZeroAt x τ
  (√(2 * π) ^ Fintype.card {v : V // v ≠ x})⁻¹ * (∏ v : {v : V // v ≠ x}, exp (-τ v)) *
    √((unpinnedHorosphericalMatrix G β t₀).submatrix
      (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det *
    exp (-(1 / 2 : ℝ) * (∑ i, ∑ j, @ite _ (G.Adj i j) (Classical.propDecidable _)
      (β i j * (cosh (t₀ i - t₀ j) - 1)) 0))

/-- Defining formula for `gradientMarginalDensity`. -/
theorem gradientMarginalDensity_def (G : SimpleGraph V) (β : V → V → ℝ) (x : V) :
    gradientMarginalDensity G β x = fun τ ↦
      let t₀ := SimpleGraph.extendZeroAt x τ
      (√(2 * π) ^ Fintype.card {v : V // v ≠ x})⁻¹ * (∏ v : {v : V // v ≠ x}, exp (-τ v)) *
        √((unpinnedHorosphericalMatrix G β t₀).submatrix
          (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det *
        exp (-(1 / 2 : ℝ) * (∑ i, ∑ j, @ite _ (G.Adj i j) (Classical.propDecidable _)
          (β i j * (cosh (t₀ i - t₀ j) - 1)) 0)) := by rfl

/-- Evaluation of `gradientMarginalDensity` with explicit `[DecidableRel G.Adj]`. -/
theorem gradientMarginalDensity_apply (G : SimpleGraph V) [DecidableRel G.Adj] (β : V → V → ℝ)
    (x : V) (τ : {v : V // v ≠ x} → ℝ) :
    gradientMarginalDensity G β x τ =
      (√(2 * π) ^ Fintype.card {v : V // v ≠ x})⁻¹ * (∏ v : {v : V // v ≠ x}, exp (-τ v)) *
        √((unpinnedHorosphericalMatrix G β (SimpleGraph.extendZeroAt x τ)).submatrix
          (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det *
        exp (-(1 / 2 : ℝ) * (∑ i, ∑ j, if G.Adj i j then
          β i j * (cosh (SimpleGraph.extendZeroAt x τ i - SimpleGraph.extendZeroAt x τ j) - 1)
          else 0)) := by
  unfold gradientMarginalDensity
  dsimp only
  congr 3
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : G.Adj i j <;> simp [h]

/-- Nonnegativity of `gradientMarginalDensity`. -/
theorem gradientMarginalDensity_nonneg (G : SimpleGraph V) (β : V → V → ℝ) (x : V)
    (τ : {v : V // v ≠ x} → ℝ) : 0 ≤ gradientMarginalDensity G β x τ := by
  classical
  rw [gradientMarginalDensity_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ ↦ exp_nonneg _)) (sqrt_nonneg _)) (exp_nonneg _)

/-- Continuity of `gradientMarginalDensity G β x`. -/
theorem continuous_gradientMarginalDensity (G : SimpleGraph V) (β : V → V → ℝ) (x : V) :
    Continuous (gradientMarginalDensity G β x) := by
  classical
  have hext := continuous_extendZeroAt x
  have hmat : Continuous (fun τ : {v : V // v ≠ x} → ℝ ↦
      (unpinnedHorosphericalMatrix G β (SimpleGraph.extendZeroAt x τ)).submatrix
        (Subtype.val : {v : V // v ≠ x} → V) Subtype.val) :=
    continuous_pi fun i : {v : V // v ≠ x} ↦ continuous_pi fun j : {v : V // v ≠ x} ↦
      (((continuous_apply j.1).comp ((continuous_apply i.1).comp
        (continuous_horosphericalMatrix G β 0))).comp hext).congr fun τ ↦ by
        change horosphericalMatrix G β 0 (SimpleGraph.extendZeroAt x τ) i.1 j.1 =
          unpinnedHorosphericalMatrix G β (SimpleGraph.extendZeroAt x τ) i.1 j.1
        simp [horosphericalMatrix_def, pinningDiagMatrix_def]
  refine Continuous.congr ?_ (fun τ ↦ (gradientMarginalDensity_apply G β x τ).symm)
  exact ((continuous_const.mul (continuous_finsetProd _ fun _ _ ↦ by fun_prop)).mul
    (continuous_sqrt.comp hmat.matrix_det)).mul
    (continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ by
        by_cases h : G.Adj i j
        · simp only [h, ↓reduceIte]
          exact continuous_const.mul ((continuous_cosh.comp
            (((continuous_apply i).comp hext).sub ((continuous_apply j).comp hext))).sub
              continuous_const)
        · simp only [h, ↓reduceIte]
          exact continuous_const)))

/-- Measurability of `gradientMarginalDensity G β x`. -/
@[fun_prop]
theorem measurable_gradientMarginalDensity (G : SimpleGraph V) (β : V → V → ℝ) (x : V) :
    Measurable (gradientMarginalDensity G β x) :=
  (continuous_gradientMarginalDensity G β x).measurable

/-- Determinant factorization of the horospherical precision matrix under single-site pinning at
`x` with arbitrary weight `ε₀ : ℝ` and arbitrary edge weights `β`. -/
theorem det_horosphericalMatrix_singlePinning (G : SimpleGraph V) (β : V → V → ℝ)
    (x : V) (ε₀ : ℝ) (t : V → ℝ) :
    (horosphericalMatrix G β (singlePinning x ε₀) t).det =
      ε₀ * exp (t x) * exp (2 * t x) ^ Fintype.card {v : V // v ≠ x} *
        ((unpinnedHorosphericalMatrix G β
          (SimpleGraph.extendZeroAt x fun v : {v : V // v ≠ x} ↦ t v.1 - t x)).submatrix
            (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det := by
  classical
  set τ : {v : V // v ≠ x} → ℝ := fun v ↦ t v.1 - t x
  set M := horosphericalMatrix G β (singlePinning x ε₀) t
  have hcol : ∀ j : V, ∑ i : V, M i j = if j = x then ε₀ * exp (t x) else 0 := fun j ↦ by
    have hL0 : ∑ i : V, unpinnedHorosphericalMatrix G β t i j = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), unpinnedHorosphericalMatrix_apply_diag,
        show ∑ i ∈ Finset.univ.erase j, unpinnedHorosphericalMatrix G β t i j =
            -(∑ i : V, if G.Adj i j then β i j * exp (t i + t j) else 0) by
          rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            show -(if G.Adj j j then β j j * exp (t j + t j) else 0) = 0 by simp, zero_add]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [unpinnedHorosphericalMatrix_apply_of_ne G β t (Finset.ne_of_mem_erase hi)]
            split_ifs <;> ring, add_neg_cancel]
    simp_rw [M, horosphericalMatrix_def, Matrix.add_apply]
    rw [Finset.sum_add_distrib, hL0, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_eq_zero fun i hi ↦ pinningDiagMatrix_apply_of_ne _ _ (Finset.ne_of_mem_erase hi),
      add_zero, pinningDiagMatrix_apply_diag, singlePinning_apply]
    by_cases hj : j = x <;> simp [hj]
  let E : Matrix V V ℝ := Matrix.of fun i j ↦ if i = j then 1 else if i = x then 1 else 0
  let e : {i : V // i = x} ⊕ {i : V // i ≠ x} ≃ V := Equiv.sumCompl (· = x)
  have hdetE : E.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e E,
      show E.submatrix e e = Matrix.fromBlocks
          (1 : Matrix {i : V // i = x} {i : V // i = x} ℝ) (Matrix.of fun _ _ ↦ (1 : ℝ)) 0
          (1 : Matrix {i : V // i ≠ x} {i : V // i ≠ x} ℝ) by
        ext p q
        rcases p with p | p <;> rcases q with q | q
        · have : p = q := Subtype.ext (p.2.trans q.2.symm); subst this; simp [E, e]
        · simp [E, e, p.2, q.2.symm]
        · simp [E, e, p.2, q.2]
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, E, e,
            Equiv.sumCompl_apply_inr, Matrix.of_apply, p.2, ↓reduceIte]
          by_cases hpq : p = q
          · subst hpq; simp
          · simp [hpq, show p.1 ≠ q.1 from fun h ↦ hpq (Subtype.ext h)],
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hsh : ∀ a b : V, exp (t a + t b) = exp (2 * t x) *
      exp (SimpleGraph.extendZeroAt x τ a + SimpleGraph.extendZeroAt x τ b) := fun a b ↦ by
    rw [← exp_add, extendZeroAt_sub_anchor, extendZeroAt_sub_anchor]
    congr 1; ring
  have hEM : (E * M).submatrix e e = Matrix.fromBlocks (Matrix.of fun _ _ ↦ ε₀ * exp (t x)) 0
      (Matrix.of fun (i : {i : V // i ≠ x}) (j : {i : V // i = x}) ↦ M i.1 j.1)
      (exp (2 * t x) • (unpinnedHorosphericalMatrix G β (SimpleGraph.extendZeroAt x τ)).submatrix
        (Subtype.val : {v : V // v ≠ x} → V) Subtype.val) := by
    ext p q
    rcases p with p | p
    · have hr : ∀ j : V, (E * M) x j = ∑ k : V, M k j := fun j ↦ Finset.sum_congr rfl fun k _ ↦ by
        simp only [E, Matrix.of_apply]
        by_cases hkx : x = k <;> simp [hkx]
      rcases q with q | q <;> simp [e, p.2, q.2, hr, hcol]
    · have hr : ∀ j : V, (E * M) p.1 j = M p.1 j := fun j ↦ by
        simp only [Matrix.mul_apply, E, Matrix.of_apply, p.2, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
          Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.ne_of_mem_erase hk).symm]]
        simp
      rcases q with q | q
      · simp [e, hr]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
          smul_eq_mul, e, Equiv.sumCompl_apply_inr, hr]
        rw [show M p.1 q.1 = unpinnedHorosphericalMatrix G β t p.1 q.1 +
            pinningDiagMatrix (singlePinning x ε₀) t p.1 q.1 from rfl,
          show pinningDiagMatrix (singlePinning x ε₀) t p.1 q.1 = 0 by
            by_cases hpq : p.1 = q.1
            · rw [hpq, pinningDiagMatrix_apply_diag, singlePinning_of_ne x ε₀ q.2, zero_mul]
            · exact pinningDiagMatrix_apply_of_ne _ _ hpq, add_zero]
        by_cases hpq : p.1 = q.1
        · rw [hpq, unpinnedHorosphericalMatrix_apply_diag, unpinnedHorosphericalMatrix_apply_diag,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk : G.Adj k q.1 <;> simp [hk, hsh]; ring
        · rw [unpinnedHorosphericalMatrix_apply_of_ne G β t hpq,
            unpinnedHorosphericalMatrix_apply_of_ne G β _ hpq]
          by_cases h : G.Adj p.1 q.1 <;> simp [h, hsh]; ring
  calc M.det = ((E * M).submatrix e e).det := by
        rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, hdetE, one_mul]
    _ = _ := by
        rw [hEM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, Matrix.det_smul]
        simp [mul_assoc]

end GradientAndDeterminant

/-! ### 4. Single-pinning factorization, moments, and shift invariance -/

section SinglePinningFactorization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact factorization of `horosphericalMarginalDensity` under `singlePinning x ε₀` (`0 ≤ ε₀`). -/
theorem horosphericalMarginalDensity_singlePinning (G : SimpleGraph V) (β : V → V → ℝ)
    (x : V) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (t : V → ℝ) :
    horosphericalMarginalDensity G β (singlePinning x ε₀) t =
      anchorMarginalDensity ε₀ (t x) *
        gradientMarginalDensity G β x (fun v : {v : V // v ≠ x} ↦ t v.1 - t x) := by
  classical
  set τ : {v : V // v ≠ x} → ℝ := fun v ↦ t v.1 - t x
  set k := Fintype.card {v : V // v ≠ x}
  rw [horosphericalMarginalDensity_apply, anchorMarginalDensity_apply,
    gradientMarginalDensity_apply]
  have hprod : ∏ j : V, exp (-t j) =
      exp (-t x) * (exp (-t x) ^ k * ∏ v : {v : V // v ≠ x}, exp (-τ v)) := by
    rw [prod_eq_mul_prod_subtype_ne x]
    congr 1
    rw [show exp (-t x) ^ k = ∏ _v : {v : V // v ≠ x}, exp (-t x) by
        rw [Finset.prod_const, Finset.card_univ], ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [← exp_add]; congr 1; dsimp only [τ]; ring
  have hsqrt_det : √(horosphericalMatrix G β (singlePinning x ε₀) t).det =
      √ε₀ * exp (t x / 2) * exp (t x) ^ k * √((unpinnedHorosphericalMatrix G β
        (SimpleGraph.extendZeroAt x τ)).submatrix (Subtype.val : {v : V // v ≠ x} → V)
          Subtype.val).det := by
    rw [det_horosphericalMatrix_singlePinning G β x ε₀ t,
      sqrt_mul (by positivity : 0 ≤ ε₀ * exp (t x) * exp (2 * t x) ^ k),
      sqrt_mul (by positivity), sqrt_mul hε₀,
      show √(exp (t x)) = exp (t x / 2) by rw [sqrt_eq_rpow, ← exp_mul]; congr 1; ring,
      show √(exp (2 * t x) ^ k) = exp (t x) ^ k by
        rw [show exp (2 * t x) ^ k = (exp (t x) ^ k) ^ 2 by
          rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul]; congr 1; ring, sqrt_sq (by positivity)]]
  have hpin : ∑ i : V, singlePinning x ε₀ i * (cosh (t i) - 1) = ε₀ * (cosh (t x) - 1) := by
    rw [sum_eq_add_sum_subtype_ne x, singlePinning_self,
      Finset.sum_eq_zero fun i _ ↦ by rw [singlePinning_of_ne x ε₀ i.2, zero_mul], add_zero]
  have hpair : (∑ i, ∑ j, if G.Adj i j then β i j * (cosh (t i - t j) - 1) else 0) =
      ∑ i, ∑ j, if G.Adj i j then β i j * (cosh (SimpleGraph.extendZeroAt x τ i -
        SimpleGraph.extendZeroAt x τ j) - 1) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      split_ifs
      · congr 3
        rw [extendZeroAt_sub_anchor, extendZeroAt_sub_anchor]
        ring
      · rfl
  rw [card_eq_card_subtype_ne_add_one x, pow_succ, mul_inv, hprod, hsqrt_det, hpin, hpair,
    sub_eq_add_neg, exp_add, sqrt_div hε₀,
    show √ε₀ / √(2 * π) = √ε₀ * (√(2 * π))⁻¹ from div_eq_mul_inv _ _,
    show exp (-t x / 2) = exp (-t x) * exp (t x / 2) by rw [← exp_add]; congr 1; ring,
    show -ε₀ * (cosh (t x) - 1) = -(ε₀ * (cosh (t x) - 1)) by ring]
  have hk1 : exp (-t x) ^ k * exp (t x) ^ k = 1 := by
    rw [← mul_pow, ← exp_add, neg_add_cancel, exp_zero, one_pow]
  linear_combination (√(2 * π) ^ k)⁻¹ * (√(2 * π))⁻¹ * exp (-t x) *
    (∏ v : {v : V // v ≠ x}, exp (-τ v)) * √ε₀ * exp (t x / 2) *
    √((unpinnedHorosphericalMatrix G β (SimpleGraph.extendZeroAt x τ)).submatrix
      (Subtype.val : {v : V // v ≠ x} → V) Subtype.val).det *
    exp (-(1 / 2 : ℝ) * (∑ i, ∑ j, if G.Adj i j then β i j *
      (cosh (SimpleGraph.extendZeroAt x τ i - SimpleGraph.extendZeroAt x τ j) - 1) else 0)) *
    exp (-(ε₀ * (cosh (t x) - 1))) * hk1

private lemma anchorShift_prod_lintegral (x : V) {f : ℝ → ℝ≥0∞} {g : ({v : V // v ≠ x} → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ t : V → ℝ, f (t x) * g (fun v : {v : V // v ≠ x} ↦ t v.1 - t x) =
      (∫⁻ u : ℝ, f u) * ∫⁻ τ : {v : V // v ≠ x} → ℝ, g τ := by
  have hcomp := (SimpleGraph.measurePreserving_anchorShiftLinearEquiv x).lintegral_comp
    (f := fun p : ℝ × ({v : V // v ≠ x} → ℝ) ↦ f p.1 * g p.2)
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd))
  exact (lintegral_congr fun t ↦ by
    rw [SimpleGraph.anchorShiftLinearEquiv_apply_fst]
    congr 2
    ext v
    exact SimpleGraph.anchorShiftLinearEquiv_apply_snd x t v).symm.trans
    (hcomp.trans (lintegral_prod_mul hf.aemeasurable hg.aemeasurable))

/-- Normalization of `gradientMarginalDensity G β x` (`lintegral` form) on any connected positively
weighted graph. -/
theorem lintegral_gradientMarginalDensity {G : SimpleGraph V} (hG : G.Connected)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    (x : V) :
    ∫⁻ τ : {v : V // v ≠ x} → ℝ, ENNReal.ofReal (gradientMarginalDensity G β x τ) = 1 := by
  have h1 := lintegral_horosphericalMarginalDensity G hβsymm hβpos
    (isComponentPinned_singlePinning hG x one_pos)
  simp_rw [horosphericalMarginalDensity_singlePinning G β x zero_le_one,
    ENNReal.ofReal_mul (anchorMarginalDensity_nonneg 1 _)] at h1
  rw [anchorShift_prod_lintegral x
    (f := fun u ↦ ENNReal.ofReal (anchorMarginalDensity 1 u))
    (g := fun τ ↦ ENNReal.ofReal (gradientMarginalDensity G β x τ))
    (ENNReal.measurable_ofReal.comp (measurable_anchorMarginalDensity 1))
    (ENNReal.measurable_ofReal.comp (measurable_gradientMarginalDensity G β x)),
    lintegral_anchorMarginalDensity one_pos, one_mul] at h1
  exact h1

/-- Integrability of `gradientMarginalDensity G β x` on any connected positively weighted graph. -/
theorem integrable_gradientMarginalDensity {G : SimpleGraph V} (hG : G.Connected)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    (x : V) : Integrable (gradientMarginalDensity G β x) volume :=
  integrable_of_lintegral_eq_one (continuous_gradientMarginalDensity G β x).aestronglyMeasurable
    (gradientMarginalDensity_nonneg G β x) (lintegral_gradientMarginalDensity hG hβsymm hβpos x)

/-- Normalization of `gradientMarginalDensity G β x`:
`∫ τ, gradientMarginalDensity G β x τ = 1`. -/
theorem integral_gradientMarginalDensity {G : SimpleGraph V} (hG : G.Connected)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    (x : V) : ∫ τ : {v : V // v ≠ x} → ℝ, gradientMarginalDensity G β x τ = 1 :=
  integral_eq_one_of_lintegral_eq_one (integrable_gradientMarginalDensity hG hβsymm hβpos x)
    (gradientMarginalDensity_nonneg G β x) (lintegral_gradientMarginalDensity hG hβsymm hβpos x)

/-- Exponential moment of `gradientMarginalDensity G β x` (`lintegral` form):
`∫⁻ τ, ENNReal.ofReal (exp (extendZeroAt x τ z) * gradientMarginalDensity G β x τ) = 1`. -/
theorem lintegral_exp_mul_gradientMarginalDensity {G : SimpleGraph V} (hG : G.Connected)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    (x z : V) :
    ∫⁻ τ : {v : V // v ≠ x} → ℝ,
      ENNReal.ofReal (exp (SimpleGraph.extendZeroAt x τ z) * gradientMarginalDensity G β x τ) =
        1 := by
  have hm_grad : Measurable fun τ : {v : V // v ≠ x} → ℝ ↦
      ENNReal.ofReal (exp (SimpleGraph.extendZeroAt x τ z) * gradientMarginalDensity G β x τ) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_exp.comp ((continuous_apply z).comp (continuous_extendZeroAt x)).measurable).mul
        (measurable_gradientMarginalDensity G β x))
  have hmom := lintegral_exp_mul_horosphericalMarginalDensity G hβsymm hβpos
    (isComponentPinned_singlePinning hG x one_pos) z
  simp_rw [show ∀ t : V → ℝ, ENNReal.ofReal (exp (t z) *
      horosphericalMarginalDensity G β (singlePinning x 1) t) =
    ENNReal.ofReal (exp (t x) * anchorMarginalDensity 1 (t x)) *
      ENNReal.ofReal (exp (SimpleGraph.extendZeroAt x (fun v : {v : V // v ≠ x} ↦ t v.1 - t x) z) *
        gradientMarginalDensity G β x (fun v : {v : V // v ≠ x} ↦ t v.1 - t x)) from fun t ↦ by
    rw [horosphericalMarginalDensity_singlePinning G β x zero_le_one t,
      ← ENNReal.ofReal_mul (mul_nonneg (exp_nonneg _) (anchorMarginalDensity_nonneg 1 _)),
      extendZeroAt_sub_anchor,
      show exp (t z) = exp (t x) * exp (t z - t x) by rw [← exp_add]; congr 1; ring]
    congr 1; ring] at hmom
  rw [anchorShift_prod_lintegral x
    (f := fun u ↦ ENNReal.ofReal (exp u * anchorMarginalDensity 1 u))
    (g := fun τ ↦ ENNReal.ofReal (exp (SimpleGraph.extendZeroAt x τ z) *
      gradientMarginalDensity G β x τ))
    (ENNReal.measurable_ofReal.comp (measurable_exp.mul (measurable_anchorMarginalDensity 1)))
    hm_grad, lintegral_exp_mul_anchorMarginalDensity one_pos, one_mul] at hmom
  exact hmom

/-- Integrability of `τ ↦ exp (extendZeroAt x τ z) * gradientMarginalDensity G β x τ`. -/
theorem integrable_exp_mul_gradientMarginalDensity {G : SimpleGraph V} (hG : G.Connected)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    (x z : V) :
    Integrable (fun τ : {v : V // v ≠ x} → ℝ ↦
      exp (SimpleGraph.extendZeroAt x τ z) * gradientMarginalDensity G β x τ) volume :=
  integrable_of_lintegral_eq_one
    ((continuous_exp.comp ((continuous_apply z).comp (continuous_extendZeroAt x))).mul
      (continuous_gradientMarginalDensity G β x)).aestronglyMeasurable
    (fun τ ↦ mul_nonneg (exp_nonneg _) (gradientMarginalDensity_nonneg G β x τ))
    (lintegral_exp_mul_gradientMarginalDensity hG hβsymm hβpos x z)

/-- Exponential moment identity for the gradient marginal density:
`∫ τ, exp (extendZeroAt x τ z) * gradientMarginalDensity G β x τ = 1`. -/
theorem integral_exp_mul_gradientMarginalDensity {G : SimpleGraph V} (hG : G.Connected)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    (x z : V) :
    ∫ τ : {v : V // v ≠ x} → ℝ,
      exp (SimpleGraph.extendZeroAt x τ z) * gradientMarginalDensity G β x τ = 1 :=
  integral_eq_one_of_lintegral_eq_one
    (integrable_exp_mul_gradientMarginalDensity hG hβsymm hβpos x z)
    (fun τ ↦ mul_nonneg (exp_nonneg _) (gradientMarginalDensity_nonneg G β x τ))
    (lintegral_exp_mul_gradientMarginalDensity hG hβsymm hβpos x z)

/-- Extended-integral (`lintegral`) reduction of any nonnegative measurable shift-invariant
observable under `singlePinning x ε₀` (`0 < ε₀`) to `gradientMarginalDensity G β x`. -/
theorem lintegral_horosphericalMarginalDensity_singlePinning_eq_gradient (G : SimpleGraph V)
    (β : V → V → ℝ) (x : V) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {f : (V → ℝ) → ℝ≥0∞}
    (hf_meas : Measurable f) (hf : ∀ t (c : ℝ), f (fun i ↦ t i + c) = f t) :
    ∫⁻ t : V → ℝ,
        f t * ENNReal.ofReal (horosphericalMarginalDensity G β (singlePinning x ε₀) t) =
      ∫⁻ τ : {v : V // v ≠ x} → ℝ,
        f (SimpleGraph.extendZeroAt x τ) * ENNReal.ofReal (gradientMarginalDensity G β x τ) := by
  have hrew : ∀ t : V → ℝ,
      f t * ENNReal.ofReal (horosphericalMarginalDensity G β (singlePinning x ε₀) t) =
        ENNReal.ofReal (anchorMarginalDensity ε₀ (t x)) *
          (f (SimpleGraph.extendZeroAt x fun v : {v : V // v ≠ x} ↦ t v.1 - t x) *
            ENNReal.ofReal (gradientMarginalDensity G β x fun v : {v : V // v ≠ x} ↦
              t v.1 - t x)) := fun t ↦ by
    have hft : f t = f (SimpleGraph.extendZeroAt x fun v : {v : V // v ≠ x} ↦ t v.1 - t x) := by
      conv_lhs =>
        rw [show t = fun i ↦
            SimpleGraph.extendZeroAt x (fun v : {v : V // v ≠ x} ↦ t v.1 - t x) i + t x from
          funext fun i ↦ by rw [extendZeroAt_sub_anchor]; ring]
      exact hf _ (t x)
    rw [horosphericalMarginalDensity_singlePinning G β x hε₀.le t,
      ENNReal.ofReal_mul (anchorMarginalDensity_nonneg ε₀ _), hft]
    ring
  simp_rw [hrew]
  rw [anchorShift_prod_lintegral x
    (f := fun u ↦ ENNReal.ofReal (anchorMarginalDensity ε₀ u))
    (g := fun τ ↦ f (SimpleGraph.extendZeroAt x τ) *
      ENNReal.ofReal (gradientMarginalDensity G β x τ))
    (ENNReal.measurable_ofReal.comp (measurable_anchorMarginalDensity ε₀))
    ((hf_meas.comp (continuous_extendZeroAt x).measurable).mul
      (ENNReal.measurable_ofReal.comp (measurable_gradientMarginalDensity G β x))),
    lintegral_anchorMarginalDensity hε₀, one_mul]

/-- Extended-integral (`lintegral`) expectations of nonnegative measurable shift-invariant
observables under `singlePinning x ε₀` are independent of `ε₀ > 0`. -/
theorem lintegral_horosphericalMarginalDensity_singlePinning_eq_of_pos (G : SimpleGraph V)
    (β : V → V → ℝ) (x : V) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {f : (V → ℝ) → ℝ≥0∞}
    (hf_meas : Measurable f) (hf : ∀ t (c : ℝ), f (fun i ↦ t i + c) = f t) :
    ∫⁻ t : V → ℝ,
        f t * ENNReal.ofReal (horosphericalMarginalDensity G β (singlePinning x ε₁) t) =
      ∫⁻ t : V → ℝ,
        f t * ENNReal.ofReal (horosphericalMarginalDensity G β (singlePinning x ε₂) t) := by
  rw [lintegral_horosphericalMarginalDensity_singlePinning_eq_gradient G β x hε₁ hf_meas hf,
    lintegral_horosphericalMarginalDensity_singlePinning_eq_gradient G β x hε₂ hf_meas hf]

/-- Exponential gradient moment (`lintegral` form) under single-site pinning:
`E[exp (t z - t x)] = 1`. -/
theorem lintegral_exp_sub_mul_horosphericalMarginalDensity_singlePinning {G : SimpleGraph V}
    (hG : G.Connected) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j) (x z : V) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∫⁻ t : V → ℝ, ENNReal.ofReal (exp (t z - t x) *
      horosphericalMarginalDensity G β (singlePinning x ε₀) t) = 1 := by
  have h1 := lintegral_horosphericalMarginalDensity_singlePinning_eq_gradient G β x hε₀
    (f := fun t : V → ℝ ↦ ENNReal.ofReal (exp (t z - t x)))
    (ENNReal.measurable_ofReal.comp
      (measurable_exp.comp ((measurable_pi_apply z).sub (measurable_pi_apply x))))
    (fun t c ↦ by simp only [add_sub_add_right_eq_sub])
  simp_rw [ENNReal.ofReal_mul (exp_nonneg _)]
  rw [h1]
  simpa only [SimpleGraph.extendZeroAt_self, sub_zero,
    ← ENNReal.ofReal_mul (exp_nonneg _)] using
    lintegral_exp_mul_gradientMarginalDensity hG hβsymm hβpos x z

/-- Integrability of `exp (t z - t x) * horosphericalMarginalDensity G β (singlePinning x ε₀) t`.
-/
theorem integrable_exp_sub_mul_horosphericalMarginalDensity_singlePinning {G : SimpleGraph V}
    (hG : G.Connected) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j) (x z : V) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Integrable (fun t : V → ℝ ↦ exp (t z - t x) *
      horosphericalMarginalDensity G β (singlePinning x ε₀) t) volume :=
  integrable_of_lintegral_eq_one
    ((continuous_exp.comp ((continuous_apply z).sub (continuous_apply x))).mul
      (continuous_horosphericalMarginalDensity G β (singlePinning x ε₀))).aestronglyMeasurable
    (fun t ↦ mul_nonneg (exp_nonneg _) (horosphericalMarginalDensity_nonneg G β _ t))
    (lintegral_exp_sub_mul_horosphericalMarginalDensity_singlePinning hG hβsymm hβpos x z hε₀)

/-- Exponential gradient moment identity under single-site pinning:
`∫ t, exp (t z - t x) * horosphericalMarginalDensity G β (singlePinning x ε₀) t = 1`. -/
theorem integral_exp_sub_mul_horosphericalMarginalDensity_singlePinning {G : SimpleGraph V}
    (hG : G.Connected) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j) (x z : V) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∫ t : V → ℝ, exp (t z - t x) * horosphericalMarginalDensity G β (singlePinning x ε₀) t = 1 :=
  integral_eq_one_of_lintegral_eq_one
    (integrable_exp_sub_mul_horosphericalMarginalDensity_singlePinning hG hβsymm hβpos x z hε₀)
    (fun t ↦ mul_nonneg (exp_nonneg _) (horosphericalMarginalDensity_nonneg G β _ t))
    (lintegral_exp_sub_mul_horosphericalMarginalDensity_singlePinning hG hβsymm hβpos x z hε₀)

/-- Any shift-invariant real-valued observable integrates under `singlePinning x ε₀` (`0 < ε₀`)
against `gradientMarginalDensity G β x`. -/
theorem integral_horosphericalMarginalDensity_singlePinning_eq_gradient (G : SimpleGraph V)
    (β : V → V → ℝ) (x : V) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {f : (V → ℝ) → ℝ}
    (hf : ∀ t (c : ℝ), f (fun i ↦ t i + c) = f t) :
    ∫ t : V → ℝ, f t * horosphericalMarginalDensity G β (singlePinning x ε₀) t =
      ∫ τ : {v : V // v ≠ x} → ℝ,
        f (SimpleGraph.extendZeroAt x τ) * gradientMarginalDensity G β x τ := by
  let e : (V → ℝ) ≃ᵐ ℝ × ({v : V // v ≠ x} → ℝ) :=
    (SimpleGraph.anchorShiftLinearEquiv x).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hfun : (fun t : V → ℝ ↦ f t * horosphericalMarginalDensity G β (singlePinning x ε₀) t) =
      fun t ↦ anchorMarginalDensity ε₀ (e t).1 *
        (f (SimpleGraph.extendZeroAt x (e t).2) * gradientMarginalDensity G β x (e t).2) :=
    funext fun t ↦ by
      have hft : f t = f (SimpleGraph.extendZeroAt x (e t).2) := by
        conv_lhs =>
          rw [show t = fun i ↦ SimpleGraph.extendZeroAt x (e t).2 i + t x from
            funext fun i ↦ eq_or_ne i x |>.elim (fun h ↦ by subst h; simp) fun hi ↦ by
              simp [SimpleGraph.extendZeroAt_of_ne x _ hi, e,
                SimpleGraph.anchorShiftLinearEquiv_apply_snd x t ⟨i, hi⟩]]
        exact hf _ (t x)
      have he1 : (e t).1 = t x := SimpleGraph.anchorShiftLinearEquiv_apply_fst x t
      have he2 : (e t).2 = fun v : {v : V // v ≠ x} ↦ t v.1 - t x :=
        funext fun v ↦ SimpleGraph.anchorShiftLinearEquiv_apply_snd x t v
      rw [horosphericalMarginalDensity_singlePinning G β x hε₀.le t, hft, he1, he2]
      ring
  rw [hfun, (SimpleGraph.measurePreserving_anchorShiftLinearEquiv x).integral_comp'
    (g := fun p : ℝ × ({v : V // v ≠ x} → ℝ) ↦
      anchorMarginalDensity ε₀ p.1 *
        (f (SimpleGraph.extendZeroAt x p.2) * gradientMarginalDensity G β x p.2)),
    integral_prod_mul (f := anchorMarginalDensity ε₀)
      (g := fun τ ↦ f (SimpleGraph.extendZeroAt x τ) * gradientMarginalDensity G β x τ),
    integral_anchorMarginalDensity hε₀, one_mul]

/-- Bochner expectations of shift-invariant observables under `singlePinning x ε₀` are independent
of `ε₀ > 0`. -/
theorem integral_horosphericalMarginalDensity_singlePinning_eq_of_pos (G : SimpleGraph V)
    (β : V → V → ℝ) (x : V) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {f : (V → ℝ) → ℝ}
    (hf : ∀ t (c : ℝ), f (fun i ↦ t i + c) = f t) :
    ∫ t : V → ℝ, f t * horosphericalMarginalDensity G β (singlePinning x ε₁) t =
      ∫ t : V → ℝ, f t * horosphericalMarginalDensity G β (singlePinning x ε₂) t := by
  rw [integral_horosphericalMarginalDensity_singlePinning_eq_gradient G β x hε₁ hf,
    integral_horosphericalMarginalDensity_singlePinning_eq_gradient G β x hε₂ hf]

end SinglePinningFactorization

/-! ### 5. Non-vacuity witnesses on `ℝ` and `Fin 2` -/

section Witnesses

private theorem connected_top_fin_two : (⊤ : SimpleGraph (Fin 2)).Connected :=
  ⟨fun u v ↦ by
    rcases eq_or_ne u v with rfl | h
    · exact .refl _
    · exact SimpleGraph.Adj.reachable h⟩

/-- Positive witness: normalization of `anchorMarginalDensity 1` on `ℝ`. -/
theorem integral_anchorMarginalDensity_one :
    ∫ u : ℝ, anchorMarginalDensity 1 u = 1 :=
  integral_anchorMarginalDensity one_pos

/-- Positive witness: exponential moment of `anchorMarginalDensity 1` on `ℝ`. -/
theorem integral_exp_mul_anchorMarginalDensity_one :
    ∫ u : ℝ, exp u * anchorMarginalDensity 1 u = 1 :=
  integral_exp_mul_anchorMarginalDensity one_pos

/-- Positive witness: normalization of `gradientMarginalDensity` on `⊤ : SimpleGraph (Fin 2)`. -/
theorem integral_gradientMarginalDensity_top_fin_two :
    ∫ τ : {v : Fin 2 // v ≠ 0} → ℝ,
      gradientMarginalDensity (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ (1 : ℝ)) 0 τ = 1 :=
  integral_gradientMarginalDensity connected_top_fin_two (fun _ _ ↦ rfl) (fun _ _ _ ↦ one_pos) 0

/-- Positive witness: exponential moment of `gradientMarginalDensity` on
`⊤ : SimpleGraph (Fin 2)`. -/
theorem integral_exp_mul_gradientMarginalDensity_top_fin_two :
    ∫ τ : {v : Fin 2 // v ≠ 0} → ℝ,
      exp (SimpleGraph.extendZeroAt (0 : Fin 2) τ 1) *
        gradientMarginalDensity (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ (1 : ℝ)) 0 τ = 1 :=
  integral_exp_mul_gradientMarginalDensity connected_top_fin_two
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ one_pos) 0 1

/-- Positive witness: gradient moment `E[exp (t 1 - t 0)] = 1` on `⊤ : SimpleGraph (Fin 2)`. -/
theorem integral_exp_sub_mul_horosphericalMarginalDensity_top_fin_two :
    ∫ t : Fin 2 → ℝ, exp (t 1 - t 0) * horosphericalMarginalDensity (⊤ : SimpleGraph (Fin 2))
      (fun _ _ ↦ (1 : ℝ)) (singlePinning (0 : Fin 2) 1) t = 1 :=
  integral_exp_sub_mul_horosphericalMarginalDensity_singlePinning connected_top_fin_two
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ one_pos) 0 1 one_pos

end Witnesses

end PaperLib.ProbabilityTheory
