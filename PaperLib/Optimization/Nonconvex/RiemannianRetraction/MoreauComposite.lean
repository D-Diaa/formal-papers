module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Convex Lipschitz Moreau Envelopes, Eliminated Augmented Lagrangians, and Dual Stepsize Bounds

Hilbert-space Moreau–Yosida smoothing for globally convex Lipschitz penalties, split and slack-
eliminated composite augmented Lagrangians, exact first-order gradient and Lipschitz regularity
identities via operator adjoints, primal–dual subdifferential stationarity certificates, and
adaptive dual-stepsize summability and multiplier boundedness estimates.

## Main declarations

* **Convex Lipschitz Moreau envelope calculus**: `moreauEnvelope_eq_convex`,
  `moreauEnvelope_le_convex`, `hasGradientAt_moreauEnvelope_convex`,
  `gradient_moreauEnvelope_convex`, `smul_sub_proximalMap_mem_subdifferential_convex`,
  `lipschitzWith_gradient_moreauEnvelope_convex`, `norm_subgradient_le_of_lipschitzWith`,
  `norm_gradient_moreauEnvelope_le_convex`, `norm_sub_proximalMap_le_convex`,
  `moreauEnvelope_le_self_convex`, `self_le_moreauEnvelope_add_convex`.
* **Split and eliminated composite augmented Lagrangians**: `splitLagrangian`,
  `splitAugLagrangian`, `elimAugLagrangian`, `splitAugLagrangian_eq_complete_square`,
  `elimAugLagrangian_eq_splitAugLagrangian_prox`, `elimAugLagrangian_le_splitAugLagrangian`,
  `hasGradientAt_elimAugLagrangian`, `hasGradientAt_elimAugLagrangian_sub_adjoint`,
  `gradient_elimAugLagrangian`, `lipschitz_gradient_elimAugLagrangian`,
  `lipschitzWith_gradient_elimAugLagrangian`, `norm_gradient_elimAugLagrangian_le`,
  `elimAugLagrangian_le_composite`, `composite_le_elimAugLagrangian_add`,
  `elimAugLagrangian_le_primalComposite`, `primalComposite_le_elimAugLagrangian_add`,
  `smul_sub_prox_eq_neg_barZ`, `neg_barZ_mem_subdifferential_prox`,
  `infDist_neg_barZ_subdifferential_prox`, `norm_constraint_residual_prox_le`, `norm_barZ_le`.
* **Adaptive dual-stepsize summability and uniform multiplier bounds**:
  `sum_inv_sq_mul_log_weight_le`, `sum_inv_mul_log_sq_weight_le`,
  `norm_dual_seq_le_of_weighted_bound`.
* **Concrete witness on `ℝ`**: `proximalMap_abs_one_two`, `moreauEnvelope_abs_one_two`,
  `elimAugLagrangian_sq_id_abs_two`, `hasGradientAt_elimAugLagrangian_sq_id_abs_two`.
-/

public section

open Set
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace PaperLib.Optimization.RiemannianRetraction

/-! ### Convex Lipschitz Moreau Envelope Properties -/

section EpigraphAndLscHelpers

private lemma convex_epigraph_coe_of_convexOn {F : Type*} [AddCommMonoid F] [Module ℝ F]
    {h : F → ℝ} (hh : ConvexOn ℝ Set.univ h) :
    Convex ℝ {p : F × ℝ | (h p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hc := hh.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hc
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

private lemma lsc_coe_of_lipschitzWith {F : Type*} [PseudoEMetricSpace F]
    {h : F → ℝ} {ℓ_h : ℝ≥0} (hlip : LipschitzWith ℓ_h h) :
    LowerSemicontinuous (fun z : F ↦ (h z : EReal)) :=
  (continuous_coe_real_ereal.comp hlip.continuous).lowerSemicontinuous

end EpigraphAndLscHelpers

section SubgradientLipschitz

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every subgradient in `TauCeti.subdifferential (innerₗ F) (fun w ↦ (h w : EReal)) z` of an
`ℓ_h`-Lipschitz function `h : F → ℝ` has norm at most `ℓ_h`. -/
theorem norm_subgradient_le_of_lipschitzWith {h : F → ℝ} {ℓ_h : ℝ≥0} {z v : F}
    (hlip : LipschitzWith ℓ_h h)
    (hv : v ∈ TauCeti.subdifferential (innerₗ F) (fun w ↦ (h w : EReal)) z) :
    ‖v‖ ≤ (ℓ_h : ℝ) := by
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]; exact NNReal.coe_nonneg ℓ_h
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ F) h).1 hv (z + v)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hsub
  have hdist := hlip.dist_le_mul (z + v) z
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hdist
  exact le_of_mul_le_mul_right (by linarith [sq ‖v‖, le_abs_self (h (z + v) - h z)]) hv_pos

end SubgradientLipschitz

section ConvexMoreauEnvelope

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Attainment identity for the Moreau envelope of a globally convex `ℓ_h`-Lipschitz function
`h : F → ℝ` with parameter `0 < μ`. -/
theorem moreauEnvelope_eq_convex {h : F → ℝ} {ℓ_h μ : ℝ≥0} (hh : ConvexOn ℝ Set.univ h)
    (hlip : LipschitzWith ℓ_h h) (hμ : 0 < μ) (y : F) :
    TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ y =
      h (TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ y) +
        ‖y - TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ y‖ ^ 2 / (2 * (μ : ℝ)) := by
  simpa only [EReal.toReal_coe] using
    TauCeti.moreauEnvelope_eq_toReal_add_div (TauCeti.isProper_coe h)
      (convex_epigraph_coe_of_convexOn hh) (lsc_coe_of_lipschitzWith hlip) hμ y

/-- Pointwise upper bound on the Moreau envelope of a globally convex `ℓ_h`-Lipschitz function
`h : F → ℝ` against any competitor `w : F`. -/
theorem moreauEnvelope_le_convex {h : F → ℝ} {ℓ_h μ : ℝ≥0} (hh : ConvexOn ℝ Set.univ h)
    (hlip : LipschitzWith ℓ_h h) (hμ : 0 < μ) (y w : F) :
    TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ y ≤ h w + ‖y - w‖ ^ 2 / (2 * (μ : ℝ)) := by
  simpa only [EReal.toReal_coe] using
    TauCeti.moreauEnvelope_le_toReal_add_div (TauCeti.isProper_coe h)
      (convex_epigraph_coe_of_convexOn hh) (lsc_coe_of_lipschitzWith hlip) hμ y
      (EReal.coe_ne_top (h w))

/-- Fréchet gradient formula `HasGradientAt` for the Moreau envelope of a globally convex
`ℓ_h`-Lipschitz function `h : F → ℝ` with parameter `0 < μ`. -/
theorem hasGradientAt_moreauEnvelope_convex {h : F → ℝ} {ℓ_h μ : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) (hμ : 0 < μ) (y : F) :
    HasGradientAt (TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ)
      ((μ : ℝ)⁻¹ • (y - TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ y)) y :=
  TauCeti.hasGradientAt_moreauEnvelope (TauCeti.isProper_coe h)
    (convex_epigraph_coe_of_convexOn hh) (lsc_coe_of_lipschitzWith hlip) hμ y

/-- Hilbert gradient identity `∇ (moreauEnvelope h μ) y = μ⁻¹ • (y - proximalMap h μ y)` for a
globally convex `ℓ_h`-Lipschitz function `h : F → ℝ` and `0 < μ`. -/
theorem gradient_moreauEnvelope_convex {h : F → ℝ} {ℓ_h μ : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) (hμ : 0 < μ) (y : F) :
    ∇ (TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ) y =
      (μ : ℝ)⁻¹ • (y - TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ y) :=
  (hasGradientAt_moreauEnvelope_convex hh hlip hμ y).gradient

/-- Proximal subgradient inclusion: for globally convex `ℓ_h`-Lipschitz `h : F → ℝ` and `0 < μ`,
`(μ : ℝ)⁻¹ • (y - proximalMap h μ y)` lies in the convex subdifferential of `h` at
`proximalMap h μ y`. -/
theorem smul_sub_proximalMap_mem_subdifferential_convex {h : F → ℝ} {ℓ_h μ : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) (hμ : 0 < μ) (y : F) :
    (μ : ℝ)⁻¹ • (y - TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ y) ∈
      TauCeti.subdifferential (innerₗ F) (fun z ↦ (h z : EReal))
        (TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ y) :=
  TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe h)
    (convex_epigraph_coe_of_convexOn hh) (lsc_coe_of_lipschitzWith hlip) hμ y

/-- The gradient `∇ (moreauEnvelope h μ)` of the Moreau envelope of a globally convex
`ℓ_h`-Lipschitz function `h : F → ℝ` is `μ⁻¹`-Lipschitz for `0 < μ`. -/
theorem lipschitzWith_gradient_moreauEnvelope_convex {h : F → ℝ} {ℓ_h μ : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) (hμ : 0 < μ) :
    LipschitzWith μ⁻¹ (∇ (TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ)) :=
  TauCeti.lipschitzWith_gradient_moreauEnvelope (TauCeti.isProper_coe h)
    (convex_epigraph_coe_of_convexOn hh) (lsc_coe_of_lipschitzWith hlip) hμ

/-- Uniform gradient norm bound `‖∇ (moreauEnvelope h μ) y‖ ≤ ℓ_h` for globally convex
`ℓ_h`-Lipschitz `h : F → ℝ` and `0 < μ`. -/
theorem norm_gradient_moreauEnvelope_le_convex {h : F → ℝ} {ℓ_h μ : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) (hμ : 0 < μ) (y : F) :
    ‖∇ (TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ) y‖ ≤ (ℓ_h : ℝ) := by
  rw [gradient_moreauEnvelope_convex hh hlip hμ y]
  exact norm_subgradient_le_of_lipschitzWith hlip
    (smul_sub_proximalMap_mem_subdifferential_convex hh hlip hμ y)

/-- Uniform proximal displacement bound `‖y - proximalMap h μ y‖ ≤ μ * ℓ_h` for globally convex
`ℓ_h`-Lipschitz `h : F → ℝ` and `0 < μ`. -/
theorem norm_sub_proximalMap_le_convex {h : F → ℝ} {ℓ_h μ : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) (hμ : 0 < μ) (y : F) :
    ‖y - TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ y‖ ≤ (μ : ℝ) * (ℓ_h : ℝ) := by
  have hμ' : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  have hgrad := norm_gradient_moreauEnvelope_le_convex hh hlip hμ y
  rw [gradient_moreauEnvelope_convex hh hlip hμ y, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hμ'.le)] at hgrad
  have hmul := mul_le_mul_of_nonneg_left hgrad hμ'.le
  rwa [← mul_assoc, mul_inv_cancel₀ hμ'.ne', one_mul] at hmul

/-- Lower sandwich bound `moreauEnvelope h μ y ≤ h y` for globally convex `ℓ_h`-Lipschitz
`h : F → ℝ` and `0 < μ`. -/
theorem moreauEnvelope_le_self_convex {h : F → ℝ} {ℓ_h μ : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) (hμ : 0 < μ) (y : F) :
    TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ y ≤ h y := by
  simpa using moreauEnvelope_le_convex hh hlip hμ y y

/-- Upper sandwich bound `h y ≤ moreauEnvelope h μ y + (μ * ℓ_h ^ 2) / 2` for globally convex
`ℓ_h`-Lipschitz `h : F → ℝ` and `0 < μ`. -/
theorem self_le_moreauEnvelope_add_convex {h : F → ℝ} {ℓ_h μ : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) (hμ : 0 < μ) (y : F) :
    h y ≤ TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ y + ((μ : ℝ) * (ℓ_h : ℝ) ^ 2) / 2 := by
  have hμ' : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  set p := TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ y
  rw [moreauEnvelope_eq_convex hh hlip hμ y]
  have hdist := hlip.dist_le_mul y p
  rw [Real.dist_eq, dist_eq_norm] at hdist
  have hdiff : h y - h p ≤ (ℓ_h : ℝ) * ‖y - p‖ := (le_abs_self _).trans hdist
  have hsq : 0 ≤ (‖y - p‖ - (μ : ℝ) * (ℓ_h : ℝ)) ^ 2 / (2 * (μ : ℝ)) := by positivity
  have halg : (‖y - p‖ - (μ : ℝ) * (ℓ_h : ℝ)) ^ 2 / (2 * (μ : ℝ)) =
      ‖y - p‖ ^ 2 / (2 * (μ : ℝ)) - (ℓ_h : ℝ) * ‖y - p‖ + ((μ : ℝ) * (ℓ_h : ℝ) ^ 2) / 2 := by
    field_simp [hμ'.ne']; ring
  linarith

end ConvexMoreauEnvelope

/-! ### Split Augmented Lagrangian & Eliminated Augmented Lagrangian -/

section SplitAndElimDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The split Lagrangian `L(x, y, z) = f x + h y - ⟪z, A x - y⟫` associated with the composite
problem `min_x f x + h (A x)` rewritten via `A x = y`. -/
noncomputable def splitLagrangian (f : E → ℝ) (A : E →L[ℝ] F) (h : F → ℝ) (x : E) (y z : F) : ℝ :=
  f x + h y - ⟪z, A x - y⟫

/-- Definitional unfolding of `splitLagrangian`. -/
theorem splitLagrangian_def (f : E → ℝ) (A : E →L[ℝ] F) (h : F → ℝ) (x : E) (y z : F) :
    splitLagrangian f A h x y z = f x + h y - ⟪z, A x - y⟫ := by rfl

@[simp, grind =]
theorem splitLagrangian_zero_right (f : E → ℝ) (A : E →L[ℝ] F) (h : F → ℝ) (x : E) (y : F) :
    splitLagrangian f A h x y 0 = f x + h y := by simp [splitLagrangian_def]

@[simp, grind =]
theorem splitLagrangian_apply_eq (f : E → ℝ) (A : E →L[ℝ] F) (h : F → ℝ) (x : E) (z : F) :
    splitLagrangian f A h x (A x) z = f x + h (A x) := by simp [splitLagrangian_def]

/-- The split augmented Lagrangian `L_σ(x, y, z) = splitLagrangian f A h x y z + (σ / 2) ‖A x - y‖²`
with penalty parameter `σ : ℝ`. -/
noncomputable def splitAugLagrangian (f : E → ℝ) (A : E →L[ℝ] F) (h : F → ℝ) (σ : ℝ)
    (x : E) (y z : F) : ℝ :=
  splitLagrangian f A h x y z + (σ / 2) * ‖A x - y‖ ^ 2

/-- Definitional unfolding of `splitAugLagrangian`. -/
theorem splitAugLagrangian_def (f : E → ℝ) (A : E →L[ℝ] F) (h : F → ℝ) (σ : ℝ)
    (x : E) (y z : F) :
    splitAugLagrangian f A h σ x y z =
      splitLagrangian f A h x y z + (σ / 2) * ‖A x - y‖ ^ 2 := by rfl

@[simp, grind =]
theorem splitAugLagrangian_zero_penalty (f : E → ℝ) (A : E →L[ℝ] F) (h : F → ℝ)
    (x : E) (y z : F) :
    splitAugLagrangian f A h 0 x y z = splitLagrangian f A h x y z := by
  simp [splitAugLagrangian_def]

@[simp, grind =]
theorem splitAugLagrangian_apply_eq (f : E → ℝ) (A : E →L[ℝ] F) (h : F → ℝ) (σ : ℝ)
    (x : E) (z : F) :
    splitAugLagrangian f A h σ x (A x) z = f x + h (A x) := by simp [splitAugLagrangian_def]

/-- The slack-eliminated augmented Lagrangian
`ψ_σ(x, z) = f x + moreauEnvelope h (toNNReal σ⁻¹) (A x - σ⁻¹ • z) - (1 / (2 * σ)) ‖z‖²`. -/
noncomputable def elimAugLagrangian (f : E → ℝ) (A : E →L[ℝ] F) (h : F → ℝ) (σ : ℝ)
    (x : E) (z : F) : ℝ :=
  f x + TauCeti.moreauEnvelope (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z) -
    (1 / (2 * σ)) * ‖z‖ ^ 2

/-- Definitional unfolding of `elimAugLagrangian`. -/
theorem elimAugLagrangian_def (f : E → ℝ) (A : E →L[ℝ] F) (h : F → ℝ) (σ : ℝ)
    (x : E) (z : F) :
    elimAugLagrangian f A h σ x z =
      f x + TauCeti.moreauEnvelope (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z) -
        (1 / (2 * σ)) * ‖z‖ ^ 2 := by rfl

/-- Completing the square in `y` for `splitAugLagrangian` when `0 < σ`. -/
theorem splitAugLagrangian_eq_complete_square {f : E → ℝ} {A : E →L[ℝ] F} {h : F → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (x : E) (y z : F) :
    splitAugLagrangian f A h σ x y z =
      f x + (h y + (σ / 2) * ‖y - (A x - σ⁻¹ • z)‖ ^ 2) - (1 / (2 * σ)) * ‖z‖ ^ 2 := by
  have hσ_ne : σ ≠ 0 := hσ.ne'
  rw [splitAugLagrangian_def, splitLagrangian_def,
    show y - (A x - σ⁻¹ • z) = σ⁻¹ • z - (A x - y) by abel,
    norm_sub_sq_real (σ⁻¹ • z) (A x - y), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left]
  field_simp; ring

/-- Algebraic identity equating the scaled Moreau displacement `σ • (A x - σ⁻¹ • z - y_next)` with
`-zbar = -(z - σ • (A x - y_next))` for `0 < σ`. -/
theorem smul_sub_prox_eq_neg_barZ (A : E →L[ℝ] F) (h : F → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : E) (z : F) :
    σ • (A x - σ⁻¹ • z -
        TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z)) =
      -(z - σ • (A x -
        TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z))) := by
  set y_next := TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z)
  rw [show A x - σ⁻¹ • z - y_next = (A x - y_next) - σ⁻¹ • z by abel,
    smul_sub, smul_inv_smul₀ hσ.ne', neg_sub]

end SplitAndElimDefs

section ElimAugLagrangianValues

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Minimizing `splitAugLagrangian f A h σ x · z` over `y` attains `elimAugLagrangian f A h σ x z`
at `proximalMap h (toNNReal σ⁻¹) (A x - σ⁻¹ • z)`. -/
theorem elimAugLagrangian_eq_splitAugLagrangian_prox {f : E → ℝ} {A : E →L[ℝ] F} {h : F → ℝ}
    {ℓ_h : ℝ≥0} (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    (x : E) (z : F) :
    elimAugLagrangian f A h σ x z =
      splitAugLagrangian f A h σ x
        (TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z)) z := by
  set μ : ℝ≥0 := Real.toNNReal σ⁻¹
  have hμ : 0 < μ := Real.toNNReal_pos.2 (inv_pos.2 hσ)
  have hμ_coe : (μ : ℝ) = σ⁻¹ := Real.coe_toNNReal _ (inv_pos.2 hσ).le
  set w₀ : F := A x - σ⁻¹ • z
  set p : F := TauCeti.proximalMap (fun w ↦ (h w : EReal)) μ w₀
  rw [elimAugLagrangian_def, splitAugLagrangian_eq_complete_square hσ x p z,
    moreauEnvelope_eq_convex hh hlip hμ w₀, hμ_coe, norm_sub_rev p w₀]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hpen : ‖w₀ - p‖ ^ 2 / (2 * σ⁻¹) = (σ / 2) * ‖w₀ - p‖ ^ 2 := by field_simp
  linarith

/-- Global lower-bound property: `elimAugLagrangian f A h σ x z ≤ splitAugLagrangian f A h σ x y z`
for every `y : F`. -/
theorem elimAugLagrangian_le_splitAugLagrangian {f : E → ℝ} {A : E →L[ℝ] F} {h : F → ℝ}
    {ℓ_h : ℝ≥0} (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    (x : E) (z y : F) :
    elimAugLagrangian f A h σ x z ≤ splitAugLagrangian f A h σ x y z := by
  set μ : ℝ≥0 := Real.toNNReal σ⁻¹
  have hμ : 0 < μ := Real.toNNReal_pos.2 (inv_pos.2 hσ)
  have hμ_coe : (μ : ℝ) = σ⁻¹ := Real.coe_toNNReal _ (inv_pos.2 hσ).le
  have hle := moreauEnvelope_le_convex hh hlip hμ (A x - σ⁻¹ • z) y
  rw [hμ_coe, norm_sub_rev] at hle
  rw [elimAugLagrangian_def, splitAugLagrangian_eq_complete_square hσ x y z]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hpen : ‖y - (A x - σ⁻¹ • z)‖ ^ 2 / (2 * σ⁻¹) = (σ / 2) * ‖y - (A x - σ⁻¹ • z)‖ ^ 2 := by
    field_simp
  linarith

/-- Upper bound `elimAugLagrangian f A h σ x z ≤ f x + h (A x - σ⁻¹ • z)` on the shifted composite
objective. -/
theorem elimAugLagrangian_le_composite {f : E → ℝ} {A : E →L[ℝ] F} {h : F → ℝ}
    {ℓ_h : ℝ≥0} (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    (x : E) (z : F) :
    elimAugLagrangian f A h σ x z ≤ f x + h (A x - σ⁻¹ • z) := by
  have hμ : 0 < Real.toNNReal σ⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hσ)
  have hle := moreauEnvelope_le_self_convex hh hlip hμ (A x - σ⁻¹ • z)
  rw [elimAugLagrangian_def]
  linarith [(by positivity : 0 ≤ (1 / (2 * σ)) * ‖z‖ ^ 2)]

/-- Reverse sandwich bound `f x + h (A x - σ⁻¹ • z) ≤ elimAugLagrangian f A h σ x z +
((ℓ_h ^ 2 + ‖z‖ ^ 2) / (2 * σ))` on the shifted composite objective. -/
theorem composite_le_elimAugLagrangian_add {f : E → ℝ} {A : E →L[ℝ] F} {h : F → ℝ}
    {ℓ_h : ℝ≥0} (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    (x : E) (z : F) :
    f x + h (A x - σ⁻¹ • z) ≤
      elimAugLagrangian f A h σ x z + ((ℓ_h : ℝ) ^ 2 + ‖z‖ ^ 2) / (2 * σ) := by
  set μ : ℝ≥0 := Real.toNNReal σ⁻¹
  have hμ : 0 < μ := Real.toNNReal_pos.2 (inv_pos.2 hσ)
  have hup := self_le_moreauEnvelope_add_convex hh hlip hμ (A x - σ⁻¹ • z)
  rw [Real.coe_toNNReal _ (inv_pos.2 hσ).le] at hup
  rw [elimAugLagrangian_def]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have halg : (σ⁻¹ * (ℓ_h : ℝ) ^ 2) / 2 + (1 / (2 * σ)) * ‖z‖ ^ 2 =
      ((ℓ_h : ℝ) ^ 2 + ‖z‖ ^ 2) / (2 * σ) := by field_simp
  linarith

/-- Upper bound `elimAugLagrangian f A h σ x z ≤ f x + h (A x)` against the primal composite
objective `f x + h (A x)`. -/
theorem elimAugLagrangian_le_primalComposite {f : E → ℝ} {A : E →L[ℝ] F} {h : F → ℝ}
    {ℓ_h : ℝ≥0} (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    (x : E) (z : F) :
    elimAugLagrangian f A h σ x z ≤ f x + h (A x) := by
  simpa using elimAugLagrangian_le_splitAugLagrangian (f := f) (A := A) hh hlip hσ x z (A x)

/-- Reverse sandwich bound `f x + h (A x) ≤ elimAugLagrangian f A h σ x z +
((ℓ_h + ‖z‖) ^ 2 / (2 * σ))` against the primal composite objective `f x + h (A x)`. -/
theorem primalComposite_le_elimAugLagrangian_add {f : E → ℝ} {A : E →L[ℝ] F} {h : F → ℝ}
    {ℓ_h : ℝ≥0} (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    (x : E) (z : F) :
    f x + h (A x) ≤ elimAugLagrangian f A h σ x z + ((ℓ_h : ℝ) + ‖z‖) ^ 2 / (2 * σ) := by
  set p := TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z)
  rw [elimAugLagrangian_eq_splitAugLagrangian_prox hh hlip hσ x z, splitAugLagrangian_def,
    splitLagrangian_def]
  set r := A x - p
  have hdist := hlip.dist_le_mul (A x) p
  rw [Real.dist_eq, dist_eq_norm] at hdist
  have hdiff : h (A x) - h p ≤ (ℓ_h : ℝ) * ‖r‖ := (le_abs_self _).trans hdist
  have hinner : ⟪z, r⟫ ≤ ‖z‖ * ‖r‖ := real_inner_le_norm z r
  have hsq : 0 ≤ (σ * ‖r‖ - ((ℓ_h : ℝ) + ‖z‖)) ^ 2 / (2 * σ) := by positivity
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have halg : (σ * ‖r‖ - ((ℓ_h : ℝ) + ‖z‖)) ^ 2 / (2 * σ) =
      (σ / 2) * ‖r‖ ^ 2 - ((ℓ_h : ℝ) + ‖z‖) * ‖r‖ + ((ℓ_h : ℝ) + ‖z‖) ^ 2 / (2 * σ) := by
    field_simp; ring
  linarith

/-- Primal–dual subdifferential inclusion: for
`y_next = proximalMap h (toNNReal σ⁻¹) (A x - σ⁻¹ • z)` and `zbar = z - σ • (A x - y_next)`,
`-zbar` lies in the convex subdifferential of `h` at `y_next`. -/
theorem neg_barZ_mem_subdifferential_prox (A : E →L[ℝ] F) {h : F → ℝ} {ℓ_h : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    (x : E) (z : F) :
    -(z - σ • (A x -
        TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z))) ∈
      TauCeti.subdifferential (innerₗ F) (fun w ↦ (h w : EReal))
        (TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z)) := by
  have hμ : 0 < Real.toNNReal σ⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hσ)
  have hmem := smul_sub_proximalMap_mem_subdifferential_convex hh hlip hμ (A x - σ⁻¹ • z)
  rwa [Real.coe_toNNReal _ (inv_pos.2 hσ).le, inv_inv, smul_sub_prox_eq_neg_barZ A h hσ x z]
    at hmem

/-- Zero subdifferential distance certificate `infDist (-zbar) (∂h(y_next)) = 0` at the proximal
slack update `y_next`. -/
theorem infDist_neg_barZ_subdifferential_prox (A : E →L[ℝ] F) {h : F → ℝ} {ℓ_h : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    (x : E) (z : F) :
    Metric.infDist
      (-(z - σ • (A x -
        TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z))))
      (TauCeti.subdifferential (innerₗ F) (fun w ↦ (h w : EReal))
        (TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z))) = 0 :=
  Metric.infDist_zero_of_mem (neg_barZ_mem_subdifferential_prox A hh hlip hσ x z)

/-- Constraint-residual norm bound `‖A x - y_next‖ ≤ (ℓ_h + ‖z‖) / σ` at the proximal slack
update `y_next = proximalMap h (toNNReal σ⁻¹) (A x - σ⁻¹ • z)`. -/
theorem norm_constraint_residual_prox_le (A : E →L[ℝ] F) {h : F → ℝ} {ℓ_h : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    (x : E) (z : F) :
    ‖A x - TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z)‖ ≤
      ((ℓ_h : ℝ) + ‖z‖) / σ := by
  set μ : ℝ≥0 := Real.toNNReal σ⁻¹
  have hμ : 0 < μ := Real.toNNReal_pos.2 (inv_pos.2 hσ)
  set y_next := TauCeti.proximalMap (fun w ↦ (h w : EReal)) μ (A x - σ⁻¹ • z)
  have hprox := norm_sub_proximalMap_le_convex hh hlip hμ (A x - σ⁻¹ • z)
  rw [Real.coe_toNNReal _ (inv_pos.2 hσ).le] at hprox
  have htri : ‖A x - y_next‖ ≤ ‖A x - σ⁻¹ • z - y_next‖ + ‖σ⁻¹ • z‖ := by
    simpa [show (A x - σ⁻¹ • z - y_next) + σ⁻¹ • z = A x - y_next by abel] using
      norm_add_le (A x - σ⁻¹ • z - y_next) (σ⁻¹ • z)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hσ).le] at htri
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have halg : σ⁻¹ * (ℓ_h : ℝ) + σ⁻¹ * ‖z‖ = ((ℓ_h : ℝ) + ‖z‖) / σ := by field_simp
  linarith

/-- Uniform norm bound `‖zbar‖ ≤ ℓ_h` on the full-step dual candidate
`zbar = z - σ • (A x - y_next)`. -/
theorem norm_barZ_le (A : E →L[ℝ] F) {h : F → ℝ} {ℓ_h : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    (x : E) (z : F) :
    ‖z - σ • (A x -
        TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z))‖ ≤
      (ℓ_h : ℝ) := by
  rw [← norm_neg]
  exact norm_subgradient_le_of_lipschitzWith hlip
    (neg_barZ_mem_subdifferential_prox A hh hlip hσ x z)

end ElimAugLagrangianValues

section ElimAugLagrangianCalculus

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Fréchet gradient of the eliminated augmented Lagrangian `u ↦ elimAugLagrangian f A h σ u z`
at `x` in terms of `A.adjoint` and `proximalMap`. -/
theorem hasGradientAt_elimAugLagrangian {f : E → ℝ} {A : E →L[ℝ] F} {h : F → ℝ} {ℓ_h : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    {x gx : E} (hf : HasGradientAt f gx x) (z : F) :
    HasGradientAt (fun u ↦ elimAugLagrangian f A h σ u z)
      (gx + σ • A.adjoint (A x - σ⁻¹ • z -
        TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z))) x := by
  set μ : ℝ≥0 := Real.toNNReal σ⁻¹
  have hμ : 0 < μ := Real.toNNReal_pos.2 (inv_pos.2 hσ)
  have hμ_coe : (μ : ℝ) = σ⁻¹ := Real.coe_toNNReal _ (inv_pos.2 hσ).le
  set w₀ : F := A x - σ⁻¹ • z
  have hM := (hasGradientAt_moreauEnvelope_convex hh hlip hμ w₀).hasFDerivAt
  rw [hμ_coe, inv_inv] at hM
  have haff : HasFDerivAt (fun u : E ↦ A u - σ⁻¹ • z) A x := A.hasFDerivAt.sub_const (σ⁻¹ • z)
  have hsum := (hf.hasFDerivAt.add (hM.comp x haff)).sub_const ((1 / (2 * σ)) * ‖z‖ ^ 2)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsum using 1
  · rfl
  · ext d
    simp only [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

/-- Primal–dual form `gx - A.adjoint zbar` of the Fréchet gradient of `elimAugLagrangian`. -/
theorem hasGradientAt_elimAugLagrangian_sub_adjoint {f : E → ℝ} {A : E →L[ℝ] F} {h : F → ℝ}
    {ℓ_h : ℝ≥0} (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    {x gx : E} (hf : HasGradientAt f gx x) (z : F) :
    HasGradientAt (fun u ↦ elimAugLagrangian f A h σ u z)
      (gx - A.adjoint (z - σ • (A x -
        TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z)))) x := by
  have hgrad := hasGradientAt_elimAugLagrangian (A := A) hh hlip hσ hf z
  rwa [← map_smul, smul_sub_prox_eq_neg_barZ A h hσ x z, map_neg, ← sub_eq_add_neg] at hgrad

/-- Hilbert gradient formula `∇ (fun u ↦ elimAugLagrangian f A h σ u z) x` when
`HasGradientAt f gx x`. -/
theorem gradient_elimAugLagrangian {f : E → ℝ} {A : E →L[ℝ] F} {h : F → ℝ} {ℓ_h : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    {x gx : E} (hf : HasGradientAt f gx x) (z : F) :
    ∇ (fun u ↦ elimAugLagrangian f A h σ u z) x =
      gx + σ • A.adjoint (A x - σ⁻¹ • z -
        TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z)) :=
  (hasGradientAt_elimAugLagrangian (A := A) hh hlip hσ hf z).gradient

/-- `(L_f + σ * ‖A‖ ^ 2)`-Lipschitz continuity of the eliminated augmented Lagrangian gradient
map `u ↦ g u + σ • A.adjoint (A u - σ⁻¹ • z - proximalMap h (toNNReal σ⁻¹) (A u - σ⁻¹ • z))`. -/
theorem lipschitz_gradient_elimAugLagrangian {A : E →L[ℝ] F} {h : F → ℝ} {ℓ_h : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    {g : E → E} {L_f : ℝ} (hlip_g : ∀ u v, ‖g u - g v‖ ≤ L_f * ‖u - v‖) (z : F) (u v : E) :
    ‖(g u + σ • A.adjoint (A u - σ⁻¹ • z -
        TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A u - σ⁻¹ • z))) -
      (g v + σ • A.adjoint (A v - σ⁻¹ • z -
        TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A v - σ⁻¹ • z)))‖ ≤
      (L_f + σ * ‖A‖ ^ 2) * ‖u - v‖ := by
  have hμ : 0 < Real.toNNReal σ⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hσ)
  set P : F → F := fun w ↦ w - TauCeti.proximalMap (fun y ↦ (h y : EReal)) (Real.toNNReal σ⁻¹) w
  have hP_lip : LipschitzWith 1 P :=
    TauCeti.lipschitzWith_id_sub_proximalMap (TauCeti.isProper_coe h)
      (convex_epigraph_coe_of_convexOn hh) (lsc_coe_of_lipschitzWith hlip) hμ
  set w₁ : F := A u - σ⁻¹ • z
  set w₂ : F := A v - σ⁻¹ • z
  have hw_sub : w₁ - w₂ = A (u - v) := by simp only [w₁, w₂, map_sub]; abel
  have hP_le : ‖P w₁ - P w₂‖ ≤ ‖A‖ * ‖u - v‖ := by
    have hd := hP_lip.dist_le_mul w₁ w₂
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hw_sub] at hd
    exact hd.trans (A.le_opNorm (u - v))
  have hadj_le : ‖σ • A.adjoint (P w₁) - σ • A.adjoint (P w₂)‖ ≤ (σ * ‖A‖ ^ 2) * ‖u - v‖ := by
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hσ.le]
    calc σ * ‖A.adjoint (P w₁ - P w₂)‖
        ≤ σ * (‖A.adjoint‖ * ‖P w₁ - P w₂‖) :=
          mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm _) hσ.le
      _ = σ * (‖A‖ * ‖P w₁ - P w₂‖) := by rw [ContinuousLinearMap.adjoint.norm_map A]
      _ ≤ σ * (‖A‖ * (‖A‖ * ‖u - v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_le (norm_nonneg A)) hσ.le
      _ = (σ * ‖A‖ ^ 2) * ‖u - v‖ := by ring
  calc ‖(g u + σ • A.adjoint (P w₁)) - (g v + σ • A.adjoint (P w₂))‖
      = ‖(g u - g v) + (σ • A.adjoint (P w₁) - σ • A.adjoint (P w₂))‖ := by congr 1; abel
    _ ≤ ‖g u - g v‖ + ‖σ • A.adjoint (P w₁) - σ • A.adjoint (P w₂)‖ := norm_add_le _ _
    _ ≤ L_f * ‖u - v‖ + (σ * ‖A‖ ^ 2) * ‖u - v‖ := add_le_add (hlip_g u v) hadj_le
    _ = (L_f + σ * ‖A‖ ^ 2) * ‖u - v‖ := by ring

/-- Bundled `LipschitzWith` regularity of `∇ (fun u ↦ elimAugLagrangian f A h σ u z)` when `f`
has an `L_f`-Lipschitz gradient (`0 ≤ L_f`). -/
theorem lipschitzWith_gradient_elimAugLagrangian {f : E → ℝ} {A : E →L[ℝ] F} {h : F → ℝ}
    {ℓ_h : ℝ≥0} (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    {g : E → E} {L_f : ℝ} (hLf : 0 ≤ L_f) (hgrad : ∀ u, HasGradientAt f (g u) u)
    (hlip_g : ∀ u v, ‖g u - g v‖ ≤ L_f * ‖u - v‖) (z : F) :
    LipschitzWith (Real.toNNReal (L_f + σ * ‖A‖ ^ 2))
      (∇ (fun u ↦ elimAugLagrangian f A h σ u z)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm,
    gradient_elimAugLagrangian (A := A) hh hlip hσ (hgrad u) z,
    gradient_elimAugLagrangian (A := A) hh hlip hσ (hgrad v) z]
  exact lipschitz_gradient_elimAugLagrangian hh hlip hσ hlip_g z u v

/-- Penalty-independent gradient norm bound
`‖gx + σ • A.adjoint (A x - σ⁻¹ • z - prox(A x - σ⁻¹ • z))‖ ≤ ‖gx‖ + ‖A‖ * ℓ_h`. -/
theorem norm_gradient_elimAugLagrangian_le {A : E →L[ℝ] F} {h : F → ℝ} {ℓ_h : ℝ≥0}
    (hh : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith ℓ_h h) {σ : ℝ} (hσ : 0 < σ)
    (x gx : E) (z : F) :
    ‖gx + σ • A.adjoint (A x - σ⁻¹ • z -
        TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z))‖ ≤
      ‖gx‖ + ‖A‖ * (ℓ_h : ℝ) := by
  set d := A x - σ⁻¹ • z -
    TauCeti.proximalMap (fun w ↦ (h w : EReal)) (Real.toNNReal σ⁻¹) (A x - σ⁻¹ • z)
  have hd_norm : ‖σ • d‖ ≤ (ℓ_h : ℝ) := by
    rw [smul_sub_prox_eq_neg_barZ A h hσ x z, norm_neg]
    exact norm_barZ_le A hh hlip hσ x z
  calc ‖gx + σ • A.adjoint d‖
      ≤ ‖gx‖ + ‖A.adjoint (σ • d)‖ := by rw [map_smul]; exact norm_add_le _ _
    _ ≤ ‖gx‖ + ‖A.adjoint‖ * ‖σ • d‖ := add_le_add le_rfl (A.adjoint.le_opNorm _)
    _ = ‖gx‖ + ‖A‖ * ‖σ • d‖ := by rw [ContinuousLinearMap.adjoint.norm_map A]
    _ ≤ ‖gx‖ + ‖A‖ * (ℓ_h : ℝ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_norm (norm_nonneg A))

end ElimAugLagrangianCalculus

/-! ### Adaptive Dual Stepsize Summability & Uniform Multiplier Bounds -/

section DualStepsizeSummability

/-- Inverse-square-log dual-stepsize weight bound:
`∑ k ∈ range N, (log 2) ^ 2 / ((k + 1) ^ 2 * log (k + 2)) ≤ π ^ 2 / 6` for every `N : ℕ`. -/
theorem sum_inv_sq_mul_log_weight_le (N : ℕ) :
    ∑ k ∈ Finset.range N,
      (Real.log 2) ^ 2 / (((k + 1 : ℕ) : ℝ) ^ 2 * Real.log ((k + 2 : ℕ) : ℝ)) ≤
        Real.pi ^ 2 / 6 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hterm (k : ℕ) :
      (Real.log 2) ^ 2 / (((k + 1 : ℕ) : ℝ) ^ 2 * Real.log ((k + 2 : ℕ) : ℝ)) ≤
        1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have hlogk : Real.log 2 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast Nat.le_add_left 2 k)
    have hlogk_pos : 0 < Real.log ((k + 2 : ℕ) : ℝ) := hlog2_pos.trans_le hlogk
    have hsq : (Real.log 2) ^ 2 ≤ Real.log ((k + 2 : ℕ) : ℝ) := by nlinarith
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ (mul_pos hk1_pos hlogk_pos) hk1_pos]
    nlinarith
  calc ∑ k ∈ Finset.range N,
          (Real.log 2) ^ 2 / (((k + 1 : ℕ) : ℝ) ^ 2 * Real.log ((k + 2 : ℕ) : ℝ))
      ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ∑ n ∈ (Finset.range N).map ⟨(· + 1), add_left_injective 1⟩, (1 : ℝ) / (n : ℝ) ^ 2 := by
        rw [Finset.sum_map]; rfl
    _ ≤ Real.pi ^ 2 / 6 := sum_le_hasSum _ (fun _ _ ↦ by positivity) hasSum_zeta_two

private lemma one_div_mul_log_sq_le_sub {k : ℕ} (hk : 2 ≤ k) :
    1 / (((k + 1 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) ≤
      1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [(show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)]
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_add_of_pos_left (by omega : 0 < k))
  have hlog_le1 : Real.log (k : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
    Real.log_le_log hk_pos (by exact_mod_cast Nat.le_add_right k 2)
  have hlog_le2 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
    Real.log_le_log hk1_pos (by exact_mod_cast Nat.add_le_add_left (by norm_num : 1 ≤ 2) k)
  have hnum : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
    have hlow := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne', inv_div] at hlow
    linarith [show 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) by
      push_cast; field_simp; ring]
  have hden : Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ≤ (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 := by
    rw [sq]; exact mul_le_mul hlog_le1 hlog_le2 hlogk1_pos.le (hlogk_pos.le.trans hlog_le1)
  calc 1 / (((k + 1 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2)
      = (1 / ((k + 1 : ℕ) : ℝ)) / (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 := by ring
    _ ≤ (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ ≤ (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
          (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by linarith [div_pos one_pos hk1_pos])
          (mul_pos hlogk_pos hlogk1_pos) hden
    _ = 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
        field_simp [hlogk_pos.ne', hlogk1_pos.ne']

/-- Inverse-log-square dual-stepsize weight bound:
`∑ k ∈ range N, (log 2) ^ 2 / ((k + 1) * (log (k + 2)) ^ 2) ≤ π ^ 2 / 6` for every `N : ℕ`. -/
theorem sum_inv_mul_log_sq_weight_le (N : ℕ) :
    ∑ k ∈ Finset.range N,
      (Real.log 2) ^ 2 / (((k + 1 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) ≤
        Real.pi ^ 2 / 6 := by
  set a : ℕ → ℝ := fun k ↦
    (Real.log 2) ^ 2 / (((k + 1 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2)
  have ha_nn (k : ℕ) : 0 ≤ a k := by simp only [a]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlog3 : (1.095 : ℝ) < Real.log 3 := by
    have h98 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
    rw [Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, hlog8] at h98; norm_num at h98; linarith
  have hlog5 : (1.586 : ℝ) < Real.log 5 := by
    have h54 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    rw [Real.log_div (by norm_num) (by norm_num), hlog4] at h54; linarith
  have hlog6 : (1.788 : ℝ) < Real.log 6 := by
    have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hlog7 : (1.936 : ℝ) < Real.log 7 := by
    have h87 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)
    rw [Real.log_div (by norm_num) (by norm_num), hlog8] at h87; linarith
  have hlog9 : (2.19 : ℝ) < Real.log 9 := by
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hbound (c : ℝ) {d b : ℝ} (hc : 0 < c) (hb : 0 < b) (hdb : b < d) :
      (Real.log 2) ^ 2 / (c * d ^ 2) ≤ (0.6932 : ℝ) ^ 2 / (c * b ^ 2) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hlog2_pos.le hlog2_hi.le 2) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hdb.le 2) hc.le))
  have ha0 : a 0 = 1 := by
    simp only [a, Nat.zero_add, Nat.cast_one, Nat.cast_ofNat, one_mul]
    exact div_self (pow_ne_zero 2 hlog2_pos.ne')
  have ha1 : a 1 ≤ (0.6932 : ℝ) ^ 2 / (2 * 1.095 ^ 2) := by
    simp only [a, Nat.reduceAdd, Nat.cast_ofNat]; exact hbound 2 (by norm_num) (by norm_num) hlog3
  have ha2 : a 2 = 1 / 12 := by simp only [a]; norm_num [hlog4]; field_simp [hlog2_pos.ne']; ring
  have ha3 : a 3 ≤ (0.6932 : ℝ) ^ 2 / (4 * 1.586 ^ 2) := by
    simp only [a, Nat.reduceAdd, Nat.cast_ofNat]; exact hbound 4 (by norm_num) (by norm_num) hlog5
  have ha4 : a 4 ≤ (0.6932 : ℝ) ^ 2 / (5 * 1.788 ^ 2) := by
    simp only [a, Nat.reduceAdd, Nat.cast_ofNat]; exact hbound 5 (by norm_num) (by norm_num) hlog6
  have ha5 : a 5 ≤ (0.6932 : ℝ) ^ 2 / (6 * 1.936 ^ 2) := by
    simp only [a, Nat.reduceAdd, Nat.cast_ofNat]; exact hbound 6 (by norm_num) (by norm_num) hlog7
  have ha6 : a 6 = 1 / 63 := by simp only [a]; norm_num [hlog8]; field_simp [hlog2_pos.ne']; ring
  have ha7 : a 7 ≤ (0.6932 : ℝ) ^ 2 / (8 * 2.19 ^ 2) := by
    simp only [a, Nat.reduceAdd, Nat.cast_ofNat]; exact hbound 8 (by norm_num) (by norm_num) hlog9
  have hhead : ∑ k ∈ Finset.range 8, a k ≤ 1 + (0.6932 : ℝ) ^ 2 / (2 * 1.095 ^ 2) + 1 / 12 +
      (0.6932 : ℝ) ^ 2 / (4 * 1.586 ^ 2) + (0.6932 : ℝ) ^ 2 / (5 * 1.788 ^ 2) +
      (0.6932 : ℝ) ^ 2 / (6 * 1.936 ^ 2) + 1 / 63 + (0.6932 : ℝ) ^ 2 / (8 * 2.19 ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; linarith
  set m := max N 8 - 8
  have htail : ∑ j ∈ Finset.range m, a (8 + j) ≤ (0.6932 : ℝ) / 3 := by
    have hstep : ∑ j ∈ Finset.range m, a (8 + j) ≤ (Real.log 2) ^ 2 * ∑ j ∈ Finset.range m,
        (1 / Real.log ((8 + j : ℕ) : ℝ) - 1 / Real.log ((8 + (j + 1) : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa only [a, mul_one_div, Nat.add_assoc] using
        mul_le_mul_of_nonneg_left (one_div_mul_log_sq_le_sub (k := 8 + j) (by omega))
          (sq_nonneg (Real.log 2))
    rw [Finset.sum_range_sub' (fun j ↦ 1 / Real.log ((8 + j : ℕ) : ℝ))] at hstep
    have hm_nn : 0 ≤ 1 / Real.log ((8 + m : ℕ) : ℝ) :=
      one_div_nonneg.2 (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 + m by omega)))
    have hsub_le : 1 / Real.log ((8 + 0 : ℕ) : ℝ) - 1 / Real.log ((8 + m : ℕ) : ℝ) ≤
        1 / (3 * Real.log 2) := by rw [Nat.add_zero, Nat.cast_ofNat, hlog8]; linarith
    calc ∑ j ∈ Finset.range m, a (8 + j)
        ≤ (Real.log 2) ^ 2 * (1 / (3 * Real.log 2)) :=
          hstep.trans (mul_le_mul_of_nonneg_left hsub_le (sq_nonneg _))
      _ = Real.log 2 / 3 := by field_simp [hlog2_pos.ne']
      _ ≤ (0.6932 : ℝ) / 3 := by linarith
  have hpi : (3.1415 : ℝ) ^ 2 / 6 ≤ Real.pi ^ 2 / 6 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.1415) Real.pi_gt_d4.le 2]
  calc ∑ k ∈ Finset.range N, a k
      ≤ ∑ k ∈ Finset.range (8 + m), a k := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : N ≤ 8 + m)) (fun k _ _ ↦ ha_nn k)
    _ = (∑ k ∈ Finset.range 8, a k) + ∑ j ∈ Finset.range m, a (8 + j) := Finset.sum_range_add a 8 m
    _ ≤ (3.1415 : ℝ) ^ 2 / 6 := by linarith
    _ ≤ Real.pi ^ 2 / 6 := hpi

end DualStepsizeSummability

section DualMultiplierBound

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform dual multiplier norm bound `‖z k‖ ≤ C * S` along an adaptive dual update
`z (k + 1) = z k - β (k + 1) • r (k + 1)` started at `z 0 = 0` with weighted step bound
`β (k + 1) * ‖r (k + 1)‖ ≤ C * w k` and partial-sum bound `∑ j < N, w j ≤ S`. -/
theorem norm_dual_seq_le_of_weighted_bound {z r : ℕ → F} {β w : ℕ → ℝ} {C S : ℝ}
    (hz0 : z 0 = 0) (hstep : ∀ k, z (k + 1) = z k - β (k + 1) • r (k + 1))
    (hβ : ∀ k, 0 ≤ β (k + 1)) (hC : 0 ≤ C)
    (hr : ∀ k, β (k + 1) * ‖r (k + 1)‖ ≤ C * w k)
    (hS : ∀ N, ∑ k ∈ Finset.range N, w k ≤ S) (k : ℕ) :
    ‖z k‖ ≤ C * S := by
  have hsum : ∀ n : ℕ, ‖z n‖ ≤ ∑ j ∈ Finset.range n, C * w j := by
    intro n
    induction n with
    | zero => simp [hz0]
    | succ n ih =>
      rw [hstep n, Finset.sum_range_succ]
      calc ‖z n - β (n + 1) • r (n + 1)‖
          ≤ ‖z n‖ + ‖β (n + 1) • r (n + 1)‖ := norm_sub_le _ _
        _ = ‖z n‖ + β (n + 1) * ‖r (n + 1)‖ := by rw [norm_smul, Real.norm_of_nonneg (hβ n)]
        _ ≤ (∑ j ∈ Finset.range n, C * w j) + C * w n := add_le_add ih (hr n)
  calc ‖z k‖
      ≤ ∑ j ∈ Finset.range k, C * w j := hsum k
    _ = C * ∑ j ∈ Finset.range k, w j := (Finset.mul_sum _ _ _).symm
    _ ≤ C * S := mul_le_mul_of_nonneg_left (hS k) hC

end DualMultiplierBound

/-! ### Concrete Witness on `ℝ` -/

section ConcreteWitness

private lemma convexOn_abs_univ : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
  ⟨convex_univ, fun _ _ _ _ a b ha hb _ ↦ by
    simp only [smul_eq_mul]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩

private lemma lipschitzWith_abs : LipschitzWith 1 (abs : ℝ → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_abs_sub_abs_le_abs_sub x y

/-- Explicit soft-thresholding evaluation `proximalMap (|·|) 1 2 = 1` on `ℝ`. -/
theorem proximalMap_abs_one_two :
    TauCeti.proximalMap (fun w : ℝ ↦ ((|w| : ℝ) : EReal)) 1 (2 : ℝ) = 1 := by
  have hmem : (1 : ℝ) ∈ TauCeti.moreauYosidaResolvent (fun w : ℝ ↦ ((|w| : ℝ) : EReal)) 1 2 := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro w
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, Real.dist_eq, Real.dist_eq,
      NNReal.coe_one, mul_one, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [show |(1 : ℝ)| + |2 - (1 : ℝ)| ^ 2 / 2 = 3 / 2 by norm_num, sq_abs]
    linarith [le_abs_self w, sq_nonneg (w - 1)]
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe abs)
    (convex_epigraph_coe_of_convexOn convexOn_abs_univ)
    (lsc_coe_of_lipschitzWith lipschitzWith_abs) zero_lt_one).2 hmem).symm

/-- Explicit Huber Moreau envelope evaluation `moreauEnvelope (|·|) 1 2 = 3 / 2` on `ℝ`. -/
theorem moreauEnvelope_abs_one_two :
    TauCeti.moreauEnvelope (fun w : ℝ ↦ ((|w| : ℝ) : EReal)) 1 (2 : ℝ) = 3 / 2 := by
  rw [moreauEnvelope_eq_convex convexOn_abs_univ lipschitzWith_abs zero_lt_one 2,
    proximalMap_abs_one_two]; norm_num

/-- Explicit evaluation `elimAugLagrangian (fun x ↦ x ^ 2) id abs 1 2 0 = 11 / 2` on `ℝ`,
attaining sharp equality in `composite_le_elimAugLagrangian_add` (`2 ^ 2 + |2| = 11 / 2 + 1 / 2`).
-/
theorem elimAugLagrangian_sq_id_abs_two :
    elimAugLagrangian (fun x : ℝ ↦ x ^ 2) (ContinuousLinearMap.id ℝ ℝ) abs 1 2 0 = 11 / 2 := by
  rw [elimAugLagrangian_def]
  have h1 : Real.toNNReal (1 : ℝ)⁻¹ = 1 := by ext; norm_num
  have h2 : (ContinuousLinearMap.id ℝ ℝ) (2 : ℝ) - (1 : ℝ)⁻¹ • (0 : ℝ) = 2 := by norm_num
  rw [h1, h2, moreauEnvelope_abs_one_two]; norm_num

/-- Explicit Fréchet gradient witness on `ℝ` for `h x = |x|` (`ConvexOn`, `LipschitzWith 1`),
`f x = x ^ 2`, `A = id`, `σ = 1`, `z = 0` at `x = 2`. -/
theorem hasGradientAt_elimAugLagrangian_sq_id_abs_two :
    ConvexOn ℝ Set.univ (abs : ℝ → ℝ) ∧ LipschitzWith 1 (abs : ℝ → ℝ) ∧
      elimAugLagrangian (fun x : ℝ ↦ x ^ 2) (ContinuousLinearMap.id ℝ ℝ) abs 1 2 0 = 11 / 2 ∧
      HasGradientAt
        (fun u : ℝ ↦ elimAugLagrangian (fun x : ℝ ↦ x ^ 2) (ContinuousLinearMap.id ℝ ℝ) abs 1 u 0)
        5 2 := by
  refine ⟨convexOn_abs_univ, lipschitzWith_abs, elimAugLagrangian_sq_id_abs_two, ?_⟩
  have hsq : HasGradientAt (fun x : ℝ ↦ x ^ 2) 4 2 := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with d hd
    rw [Metric.mem_ball, dist_zero_right] at hd
    rw [show (2 + d) ^ 2 - 2 ^ 2 - ⟪(4 : ℝ), d⟫ = d ^ 2 by simp [RCLike.inner_apply]; ring,
      Real.norm_eq_abs, abs_pow, sq]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hd.le) (abs_nonneg d)
  have hgrad := hasGradientAt_elimAugLagrangian (A := ContinuousLinearMap.id ℝ ℝ)
    convexOn_abs_univ lipschitzWith_abs (by norm_num : (0 : ℝ) < 1) hsq 0
  have h1 : Real.toNNReal (1 : ℝ)⁻¹ = 1 := by ext; norm_num
  have h2 : (ContinuousLinearMap.id ℝ ℝ) (2 : ℝ) - (1 : ℝ)⁻¹ • (0 : ℝ) = 2 := by norm_num
  have hadj : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ :=
    ((ContinuousLinearMap.eq_adjoint_iff (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.id ℝ ℝ)).2 fun x y ↦ by simp).symm
  rw [h1, h2, proximalMap_abs_one_two, hadj] at hgrad
  convert hgrad using 2; norm_num
end ConcreteWitness

end PaperLib.Optimization.RiemannianRetraction
