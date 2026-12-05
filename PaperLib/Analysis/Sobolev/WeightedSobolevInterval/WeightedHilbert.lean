module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import PaperLib.Analysis.Sobolev.WeightedSobolevInterval.Basic

import PaperLib.Analysis.Sobolev.WeightedSobolevInterval.WeakOperator
import PaperLib.Analysis.Variational.WeakStarCompactness
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Hilbert Structure and Rellich Compactness on $H^2(x_0, x_1) \cap H_0^1(x_0, x_1)$

This module equips $H^2(x_0, x_1) \cap H_0^1(x_0, x_1)$ on a bounded interval $(x_0, x_1)$ with
the weighted inner product
`a * ∫ x in Ioo x₀ x₁, u''(x) v''(x) + b * ∫ x in Ioo x₀ x₁, ω(x) u'(x) v'(x)`
for parameters $a > 0$, $b \ge 0$, and an admissible nonnegative bounded measurable weight $\omega$.

1. **Weighted bilinear form and norm equivalence**: `H2CapH01.weightedInnerBilin` is symmetric,
   bilinear, nonnegative, agrees with interval integrals (`weightedInnerBilin_eq_intervalIntegral`),
   and satisfies explicit upper and Poincaré-coercive lower bounds with respect to the unweighted
   norm (`weightedInnerBilin_self_le`, `mul_norm_sq_le_weightedInnerBilin_self`,
   `exists_pos_mul_norm_sq_le_weightedInnerBilin_self`).
2. **Weighted Hilbert wrapper `WeightedH2CapH01`**: under `IsAdmissibleIntervalWeight x₀ x₁ a b ω`
   (instantiated on constant `1` and the Lorentzian weight
   `x ↦ (1 + (c * ((x₁ - x₀) / 2 - (x - x₀))) ^ 2)⁻¹`), `WeightedH2CapH01 x₀ x₁ a b ω` carries
   canonical `NormedAddCommGroup`, `InnerProductSpace ℝ`, and `CompleteSpace` instances together
   with `WeightedH2CapH01.toH2CapH01CLE`.
3. **Rellich compactness and weighted derivative estimates**: `lowerOrderL`, `valL`, `deriv1L`, and
   `deriv1L1` are compact operators upgrading weak convergence to strong convergence, and satisfy
   explicit weighted Cauchy--Schwarz and pointwise lower-bound derivative estimates
   (`sq_integral_abs_deriv1_le`, `norm_deriv1L1_sq_le`, `norm_deriv1L_sq_le_mul_integral`,
   `norm_deriv1L_sq_le`).
4. **Weak sequential compactness and Riesz--Lax--Milgram solver**: bounded sequences admit weakly
   convergent subsequences (`exists_subseq_tendsto_toWeakSpace`), and `rieszRep` yields unique
   isometric Riesz--Lax--Milgram solutions (`existsUnique_inner_eq`).

## Main declarations

* `PaperLib.WeightedSobolevInterval.H2CapH01.weightedInnerBilin`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.weightedInnerBilin_eq_intervalIntegral`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.mul_norm_deriv2L_sq_le_weightedInnerBilin_self`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.mul_integral_deriv1_sq_le_weightedInnerBilin_self`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.weightedInnerBilin_self_le`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.mul_norm_sq_le_weightedInnerBilin_self`,
  `PaperLib.WeightedSobolevInterval.H2CapH01.exists_pos_mul_norm_sq_le_weightedInnerBilin_self`
* `PaperLib.WeightedSobolevInterval.IsAdmissibleIntervalWeight`,
  `PaperLib.WeightedSobolevInterval.IsAdmissibleIntervalWeight.of_continuousOn`,
  `PaperLib.WeightedSobolevInterval.instIsAdmissibleIntervalWeightConstOne`,
  `PaperLib.WeightedSobolevInterval.lorentzianIntervalWeight`,
  `PaperLib.WeightedSobolevInterval.instIsAdmissibleIntervalWeightLorentzian`
* `PaperLib.WeightedSobolevInterval.WeightedH2CapH01`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.innerCore`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.inner_def`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.norm_sq_eq`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.norm_sq_eq_intervalIntegral`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.toH2CapH01CLE`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.not_finiteDimensional`
* `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.valL`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.deriv1L`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.deriv1L1`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.deriv2L`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.isCompactOperator_lowerOrderL`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.isCompactOperator_valL`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.isCompactOperator_deriv1L`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.isCompactOperator_deriv1L1`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.tendsto_valL_of_tendsto_toWeakSpace`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.tendsto_deriv1L_of_tendsto_toWeakSpace`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.tendsto_deriv1L1_of_tendsto_toWeakSpace`
* `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.sq_integral_abs_deriv1_le`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.norm_deriv1L1_sq_le`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.norm_deriv1L_sq_le_mul_integral`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.norm_deriv1L_sq_le`
* `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.exists_subseq_tendsto_toWeakSpace`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.rieszRep`,
  `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.existsUnique_inner_eq`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib

namespace WeightedSobolevInterval

/-! ### Section 1: Weighted symmetric bilinear form and norm equivalence on `H2CapH01` -/

namespace H2CapH01

section WeightedBilin

private lemma integrable_lp_mul {x₀ x₁ : ℝ} (f g : Lp ℝ 2 (volume.restrict (Ioo x₀ x₁))) :
    Integrable (fun x ↦ f x * g x) (volume.restrict (Ioo x₀ x₁)) :=
  (L2.integrable_inner (𝕜 := ℝ) f g).congr <| Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma integrable_weight_mul_lp_mul {x₀ x₁ M : ℝ} {ω : ℝ → ℝ}
    (hω_meas : AEStronglyMeasurable ω (volume.restrict (Ioo x₀ x₁)))
    (hω_nn : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), 0 ≤ ω x)
    (hω_le : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), ω x ≤ M)
    (f g : Lp ℝ 2 (volume.restrict (Ioo x₀ x₁))) :
    Integrable (fun x ↦ ω x * (f x * g x)) (volume.restrict (Ioo x₀ x₁)) := by
  have hfg := integrable_lp_mul f g
  refine (hfg.norm.const_mul (max M 0)).mono' (hω_meas.mul hfg.aestronglyMeasurable) ?_
  filter_upwards [hω_nn, hω_le] with x hx0 hxM
  rw [norm_mul, Real.norm_of_nonneg hx0]
  exact mul_le_mul_of_nonneg_right (hxM.trans (le_max_left M 0)) (norm_nonneg _)

private lemma integral_lp_sq_eq_norm_sq {x₀ x₁ : ℝ} (f : Lp ℝ 2 (volume.restrict (Ioo x₀ x₁))) :
    ∫ x in Ioo x₀ x₁, (f x) ^ 2 = ‖f‖ ^ 2 :=
  (integral_congr_ae <| Eventually.of_forall fun _ ↦ by rw [← sq_abs, ← Real.norm_eq_abs]).trans
    (Lp.integral_norm_sq_eq_norm_sq f)

/-- Weighted inner-product bilinear form on `H²(x₀, x₁) ∩ H₀¹(x₀, x₁)` with second-derivative
weight `a`, first-derivative coefficient `b`, and spatial weight `ω : ℝ → ℝ`. -/
def weightedInnerBilin (x₀ x₁ a b : ℝ) (ω : ℝ → ℝ) (u v : H2CapH01 x₀ x₁) : ℝ :=
  a * (∫ x in Ioo x₀ x₁, H2CapH01.deriv2L u x * H2CapH01.deriv2L v x) +
    b * (∫ x in Ioo x₀ x₁, ω x * (H2CapH01.deriv1L u x * H2CapH01.deriv1L v x))

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.H2CapH01.weightedInnerBilin`. -/
theorem weightedInnerBilin_def (x₀ x₁ a b : ℝ) (ω : ℝ → ℝ) (u v : H2CapH01 x₀ x₁) :
    weightedInnerBilin x₀ x₁ a b ω u v =
      a * (∫ x in Ioo x₀ x₁, H2CapH01.deriv2L u x * H2CapH01.deriv2L v x) +
        b * (∫ x in Ioo x₀ x₁, ω x * (H2CapH01.deriv1L u x * H2CapH01.deriv1L v x)) := by rfl

/-- On `[x₀, x₁]` with `x₀ ≤ x₁`, `weightedInnerBilin` agrees with its interval-integral
representation over `x₀..x₁`. -/
theorem weightedInnerBilin_eq_intervalIntegral {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (a b : ℝ)
    (ω : ℝ → ℝ) (u v : H2CapH01 x₀ x₁) :
    weightedInnerBilin x₀ x₁ a b ω u v =
      a * (∫ x in x₀..x₁, H2CapH01.deriv2L u x * H2CapH01.deriv2L v x) +
        b * (∫ x in x₀..x₁, ω x * (H2CapH01.deriv1L u x * H2CapH01.deriv1L v x)) := by
  rw [weightedInnerBilin_def, intervalIntegral_eq_setIntegral_Ioo hx,
    intervalIntegral_eq_setIntegral_Ioo hx]

/-- Symmetry of `weightedInnerBilin`. -/
theorem weightedInnerBilin_comm (x₀ x₁ a b : ℝ) (ω : ℝ → ℝ) (u v : H2CapH01 x₀ x₁) :
    weightedInnerBilin x₀ x₁ a b ω u v = weightedInnerBilin x₀ x₁ a b ω v u := by
  rw [weightedInnerBilin_def, weightedInnerBilin_def]
  congr 2
  · exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [mul_comm (deriv1L u x)]

/-- Left additivity of `weightedInnerBilin` for an a.e.-nonnegative bounded measurable weight. -/
theorem weightedInnerBilin_add_left {x₀ x₁ a b M : ℝ} {ω : ℝ → ℝ}
    (hω_meas : AEStronglyMeasurable ω (volume.restrict (Ioo x₀ x₁)))
    (hω_nn : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), 0 ≤ ω x)
    (hω_le : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), ω x ≤ M) (u₁ u₂ v : H2CapH01 x₀ x₁) :
    weightedInnerBilin x₀ x₁ a b ω (u₁ + u₂) v =
      weightedInnerBilin x₀ x₁ a b ω u₁ v + weightedInnerBilin x₀ x₁ a b ω u₂ v := by
  rw [weightedInnerBilin_def, weightedInnerBilin_def, weightedInnerBilin_def]
  have h2_ae : (fun x ↦ deriv2L (u₁ + u₂) x * deriv2L v x) =ᵐ[volume.restrict (Ioo x₀ x₁)]
      fun x ↦ deriv2L u₁ x * deriv2L v x + deriv2L u₂ x * deriv2L v x := by
    rw [map_add]; exact (Lp.coeFn_add (deriv2L u₁) (deriv2L u₂)).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.add_apply, add_mul]
  have h1_ae : (fun x ↦ ω x * (deriv1L (u₁ + u₂) x * deriv1L v x)) =ᵐ[volume.restrict (Ioo x₀ x₁)]
      fun x ↦ ω x * (deriv1L u₁ x * deriv1L v x) + ω x * (deriv1L u₂ x * deriv1L v x) := by
    rw [map_add]; exact (Lp.coeFn_add (deriv1L u₁) (deriv1L u₂)).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.add_apply, add_mul, mul_add]
  rw [integral_congr_ae h2_ae, integral_add (integrable_lp_mul _ _) (integrable_lp_mul _ _),
    integral_congr_ae h1_ae,
    integral_add (integrable_weight_mul_lp_mul hω_meas hω_nn hω_le _ _)
      (integrable_weight_mul_lp_mul hω_meas hω_nn hω_le _ _)]; ring

/-- Right additivity of `weightedInnerBilin` for an a.e.-nonnegative bounded measurable weight. -/
theorem weightedInnerBilin_add_right {x₀ x₁ a b M : ℝ} {ω : ℝ → ℝ}
    (hω_meas : AEStronglyMeasurable ω (volume.restrict (Ioo x₀ x₁)))
    (hω_nn : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), 0 ≤ ω x)
    (hω_le : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), ω x ≤ M) (u v₁ v₂ : H2CapH01 x₀ x₁) :
    weightedInnerBilin x₀ x₁ a b ω u (v₁ + v₂) =
      weightedInnerBilin x₀ x₁ a b ω u v₁ + weightedInnerBilin x₀ x₁ a b ω u v₂ := by
  rw [weightedInnerBilin_comm, weightedInnerBilin_add_left hω_meas hω_nn hω_le,
    weightedInnerBilin_comm x₀ x₁ a b ω v₁ u, weightedInnerBilin_comm x₀ x₁ a b ω v₂ u]

/-- Left scalar linearity of `weightedInnerBilin`. -/
theorem weightedInnerBilin_smul_left (x₀ x₁ a b : ℝ) (ω : ℝ → ℝ) (c : ℝ) (u v : H2CapH01 x₀ x₁) :
    weightedInnerBilin x₀ x₁ a b ω (c • u) v = c * weightedInnerBilin x₀ x₁ a b ω u v := by
  rw [weightedInnerBilin_def, weightedInnerBilin_def]
  have h2_ae : (fun x ↦ deriv2L (c • u) x * deriv2L v x) =ᵐ[volume.restrict (Ioo x₀ x₁)]
      fun x ↦ c * (deriv2L u x * deriv2L v x) := by
    rw [map_smul]; exact (Lp.coeFn_smul c (deriv2L u)).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have h1_ae : (fun x ↦ ω x * (deriv1L (c • u) x * deriv1L v x)) =ᵐ[volume.restrict (Ioo x₀ x₁)]
      fun x ↦ c * (ω x * (deriv1L u x * deriv1L v x)) := by
    rw [map_smul]; exact (Lp.coeFn_smul c (deriv1L u)).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae h2_ae, integral_const_mul, integral_congr_ae h1_ae, integral_const_mul]
  ring

/-- Right scalar linearity of `weightedInnerBilin`. -/
theorem weightedInnerBilin_smul_right (x₀ x₁ a b : ℝ) (ω : ℝ → ℝ) (c : ℝ) (u v : H2CapH01 x₀ x₁) :
    weightedInnerBilin x₀ x₁ a b ω u (c • v) = c * weightedInnerBilin x₀ x₁ a b ω u v := by
  rw [weightedInnerBilin_comm, weightedInnerBilin_smul_left,
    weightedInnerBilin_comm x₀ x₁ a b ω v u]

@[simp, grind =] theorem weightedInnerBilin_zero_left (x₀ x₁ a b : ℝ) (ω : ℝ → ℝ)
    (v : H2CapH01 x₀ x₁) : weightedInnerBilin x₀ x₁ a b ω 0 v = 0 := by
  simpa only [zero_smul, zero_mul] using weightedInnerBilin_smul_left x₀ x₁ a b ω 0 0 v

@[simp, grind =] theorem weightedInnerBilin_zero_right (x₀ x₁ a b : ℝ) (ω : ℝ → ℝ)
    (u : H2CapH01 x₀ x₁) : weightedInnerBilin x₀ x₁ a b ω u 0 = 0 := by
  rw [weightedInnerBilin_comm, weightedInnerBilin_zero_left]

/-- Diagonal evaluation of `weightedInnerBilin` in terms of squared weak derivatives. -/
theorem weightedInnerBilin_self_eq (x₀ x₁ a b : ℝ) (ω : ℝ → ℝ) (u : H2CapH01 x₀ x₁) :
    weightedInnerBilin x₀ x₁ a b ω u u =
      a * (∫ x in Ioo x₀ x₁, (H2CapH01.deriv2L u x) ^ 2) +
        b * (∫ x in Ioo x₀ x₁, ω x * (H2CapH01.deriv1L u x) ^ 2) := by
  rw [weightedInnerBilin_def]; simp only [sq]

/-- Nonnegativity of `weightedInnerBilin x₀ x₁ a b ω u u` when `0 ≤ a`, `0 ≤ b`, and `0 ≤ ω` a.e. -/
theorem weightedInnerBilin_self_nonneg {x₀ x₁ a b : ℝ} {ω : ℝ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hω_nn : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), 0 ≤ ω x) (u : H2CapH01 x₀ x₁) :
    0 ≤ weightedInnerBilin x₀ x₁ a b ω u u := by
  rw [weightedInnerBilin_self_eq]
  have h2 : 0 ≤ ∫ x in Ioo x₀ x₁, (deriv2L u x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : 0 ≤ ∫ x in Ioo x₀ x₁, ω x * (deriv1L u x) ^ 2 :=
    integral_nonneg_of_ae (hω_nn.mono fun _ hx ↦ mul_nonneg hx (sq_nonneg _))
  positivity

/-- Lower bound `a * ‖deriv2L u‖ ^ 2 ≤ weightedInnerBilin x₀ x₁ a b ω u u` when `0 ≤ b` and
`0 ≤ ω` a.e. on `Ioo x₀ x₁`. -/
theorem mul_norm_deriv2L_sq_le_weightedInnerBilin_self {x₀ x₁ a b : ℝ} {ω : ℝ → ℝ} (hb : 0 ≤ b)
    (hω_nn : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), 0 ≤ ω x) (u : H2CapH01 x₀ x₁) :
    a * ‖H2CapH01.deriv2L u‖ ^ 2 ≤ weightedInnerBilin x₀ x₁ a b ω u u := by
  rw [weightedInnerBilin_self_eq, integral_lp_sq_eq_norm_sq]
  have h1 : 0 ≤ ∫ x in Ioo x₀ x₁, ω x * (deriv1L u x) ^ 2 :=
    integral_nonneg_of_ae (hω_nn.mono fun _ hx ↦ mul_nonneg hx (sq_nonneg _))
  linarith [mul_nonneg hb h1]

/-- Lower bound `b * ∫ ω (u')² ≤ weightedInnerBilin x₀ x₁ a b ω u u` when `0 ≤ a`. -/
theorem mul_integral_deriv1_sq_le_weightedInnerBilin_self {x₀ x₁ a : ℝ} (b : ℝ) (ω : ℝ → ℝ)
    (ha : 0 ≤ a) (u : H2CapH01 x₀ x₁) :
    b * (∫ x in Ioo x₀ x₁, ω x * (H2CapH01.deriv1L u x) ^ 2) ≤
      weightedInnerBilin x₀ x₁ a b ω u u := by
  rw [weightedInnerBilin_self_eq, integral_lp_sq_eq_norm_sq]
  linarith [mul_nonneg ha (sq_nonneg ‖deriv2L u‖)]

/-- Upper bound `weightedInnerBilin x₀ x₁ a b ω u u ≤ (a + b * M) * ‖u‖ ^ 2` when `0 < a`,
`0 ≤ b`, `0 ≤ M`, and `0 ≤ ω ≤ M` a.e. on `Ioo x₀ x₁`. -/
theorem weightedInnerBilin_self_le {x₀ x₁ a b M : ℝ} {ω : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hω_meas : AEStronglyMeasurable ω (volume.restrict (Ioo x₀ x₁)))
    (hω_nn : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), 0 ≤ ω x)
    (hω_le : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), ω x ≤ M)
    (u : H2CapH01 x₀ x₁) :
    weightedInnerBilin x₀ x₁ a b ω u u ≤ (a + b * M) * ‖u‖ ^ 2 := by
  rw [weightedInnerBilin_self_eq, integral_lp_sq_eq_norm_sq]
  have hint_w : Integrable (fun x ↦ ω x * (deriv1L u x) ^ 2) (volume.restrict (Ioo x₀ x₁)) := by
    simpa only [sq] using integrable_weight_mul_lp_mul hω_meas hω_nn hω_le (deriv1L u) (deriv1L u)
  have hint_M : Integrable (fun x ↦ M * (deriv1L u x) ^ 2) (volume.restrict (Ioo x₀ x₁)) := by
    simpa only [sq] using (integrable_lp_mul (deriv1L u) (deriv1L u)).const_mul M
  have h1_le : (∫ x in Ioo x₀ x₁, ω x * (deriv1L u x) ^ 2) ≤ M * ‖deriv1L u‖ ^ 2 :=
    (integral_mono_ae hint_w hint_M (hω_le.mono fun _ hx ↦
      mul_le_mul_of_nonneg_right hx (sq_nonneg _))).trans_eq
      ((integral_const_mul M _).trans (by rw [integral_lp_sq_eq_norm_sq]))
  have hnorm := norm_sq_eq u
  have hd2 : ‖deriv2L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖valL u‖, sq_nonneg ‖deriv1L u‖]
  have hd1 : ‖deriv1L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖valL u‖, sq_nonneg ‖deriv2L u‖]
  have h_a := mul_le_mul_of_nonneg_left hd2 ha.le
  have h_b := mul_le_mul_of_nonneg_left (h1_le.trans (mul_le_mul_of_nonneg_left hd1 hM)) hb
  linarith

/-- Explicit Poincaré coercivity bound on `H²(x₀, x₁) ∩ H₀¹(x₀, x₁)` with constant
`a / (1 + (2 * (x₁ - x₀) + 2 * (x₁ - x₀) ^ 2) ^ 2)`. -/
theorem mul_norm_sq_le_weightedInnerBilin_self {x₀ x₁ a b : ℝ} {ω : ℝ → ℝ} (hx : x₀ < x₁)
    (ha : 0 < a) (hb : 0 ≤ b) (hω_nn : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), 0 ≤ ω x)
    (u : H2CapH01 x₀ x₁) :
    (a / (1 + (2 * (x₁ - x₀) + 2 * (x₁ - x₀) ^ 2) ^ 2)) * ‖u‖ ^ 2 ≤
      weightedInnerBilin x₀ x₁ a b ω u u := by
  set L : ℝ := 2 * (x₁ - x₀) + 2 * (x₁ - x₀) ^ 2
  have hden_pos : 0 < 1 + L ^ 2 := by positivity
  have hlow_sq : ‖lowerOrderL u‖ ^ 2 ≤ L ^ 2 * ‖deriv2L u‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_lowerOrderL_le hx u) 2
  have hnorm_low : ‖valL u‖ ^ 2 + ‖deriv1L u‖ ^ 2 = ‖lowerOrderL u‖ ^ 2 := by
    have hcoe : ‖lowerOrderL u‖ =
        ‖Wkp.lowerOrder 1 (u : Wkp volume ⟨Ioo x₀ x₁, isOpen_Ioo⟩ 2 2)‖ := by
      rw [← coe_lowerOrderL]; exact (Submodule.norm_coe (lowerOrderL u)).symm
    rw [hcoe, Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
      (Wkp.lowerOrder 1 (u : Wkp volume ⟨Ioo x₀ x₁, isOpen_Ioo⟩ 2 2)), Wkp.lowerOrder_zero,
      Wkp.iteratedGradient_zero, Wkp.value_lowerOrder_one, ← valL_apply u, ← deriv1L_apply u]
  have hu_sq : ‖u‖ ^ 2 ≤ (1 + L ^ 2) * ‖deriv2L u‖ ^ 2 := by rw [norm_sq_eq u, hnorm_low]; linarith
  exact ((mul_le_mul_of_nonneg_left hu_sq (div_nonneg ha.le hden_pos.le)).trans_eq
    (by field_simp [hden_pos.ne'])).trans
    (mul_norm_deriv2L_sq_le_weightedInnerBilin_self hb hω_nn u)

/-- Existential coercivity bound: for `x₀ < x₁`, `0 < a`, `0 ≤ b`, and `0 ≤ ω` a.e. on
`Ioo x₀ x₁`, there exists `c₁ > 0` such that `c₁ * ‖u‖ ^ 2 ≤ weightedInnerBilin x₀ x₁ a b ω u u`. -/
theorem exists_pos_mul_norm_sq_le_weightedInnerBilin_self {x₀ x₁ a b : ℝ} {ω : ℝ → ℝ}
    (hx : x₀ < x₁) (ha : 0 < a) (hb : 0 ≤ b) (hω_nn : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), 0 ≤ ω x) :
    ∃ c₁ > 0, ∀ u : H2CapH01 x₀ x₁, c₁ * ‖u‖ ^ 2 ≤ weightedInnerBilin x₀ x₁ a b ω u u :=
  ⟨a / (1 + (2 * (x₁ - x₀) + 2 * (x₁ - x₀) ^ 2) ^ 2), div_pos ha (by positivity),
    mul_norm_sq_le_weightedInnerBilin_self hx ha hb hω_nn⟩

end WeightedBilin

end H2CapH01

/-! ### Section 2: Admissible interval weights and the weighted Hilbert space `WeightedH2CapH01` -/

/-- Admissibility hypotheses on an interval `(x₀, x₁)`, elliptic second-order coefficient `a > 0`,
first-order coefficient `b ≥ 0`, and nonnegative essentially bounded measurable weight `ω` on
`Ioo x₀ x₁`. -/
class IsAdmissibleIntervalWeight (x₀ x₁ a b : ℝ) (ω : ℝ → ℝ) : Prop where
  /-- Non-degenerate interval endpoints `x₀ < x₁`. -/
  lt_endpoints : x₀ < x₁
  /-- Strict positivity of the second-derivative coefficient `a > 0`. -/
  a_pos : 0 < a
  /-- Nonnegativity of the first-derivative coefficient `b ≥ 0`. -/
  b_nonneg : 0 ≤ b
  /-- Strong measurability of `ω` on `Ioo x₀ x₁`. -/
  aestronglyMeasurable_weight : AEStronglyMeasurable ω (volume.restrict (Ioo x₀ x₁))
  /-- Almost-everywhere nonnegativity of `ω` on `Ioo x₀ x₁`. -/
  ae_nonneg_weight : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), 0 ≤ ω x
  /-- Almost-everywhere upper bound on `ω` on `Ioo x₀ x₁`. -/
  exists_ae_le_weight : ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), ω x ≤ M

namespace IsAdmissibleIntervalWeight

/-- Any weight `ω : ℝ → ℝ` that is continuous and nonnegative on `[x₀, x₁]` defines an admissible
interval weight for `x₀ < x₁`, `0 < a`, and `0 ≤ b`. -/
theorem of_continuousOn {x₀ x₁ a b : ℝ} {ω : ℝ → ℝ}
    (hx : x₀ < x₁) (ha : 0 < a) (hb : 0 ≤ b)
    (hcont : ContinuousOn ω (Icc x₀ x₁)) (hnn : ∀ x ∈ Icc x₀ x₁, 0 ≤ ω x) :
    IsAdmissibleIntervalWeight x₀ x₁ a b ω where
  lt_endpoints := hx
  a_pos := ha
  b_nonneg := hb
  aestronglyMeasurable_weight :=
    (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  ae_nonneg_weight :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hxI ↦ hnn x (Ioo_subset_Icc_self hxI)
  exists_ae_le_weight := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max C 0, le_max_right C 0, (ae_restrict_mem measurableSet_Ioo).mono fun x hxI ↦ ?_⟩
    exact ((le_abs_self (ω x)).trans (hC x (Ioo_subset_Icc_self hxI))).trans (le_max_left C 0)

end IsAdmissibleIntervalWeight

/-- The constant weight `1` on `(x₀, x₁)` is admissible whenever `x₀ < x₁`, `0 < a`, and `0 ≤ b`. -/
theorem isAdmissibleIntervalWeight_const_one {x₀ x₁ a b : ℝ}
    (hx : x₀ < x₁) (ha : 0 < a) (hb : 0 ≤ b) :
    IsAdmissibleIntervalWeight x₀ x₁ a b (fun _ ↦ (1 : ℝ)) :=
  IsAdmissibleIntervalWeight.of_continuousOn hx ha hb continuousOn_const (fun _ _ ↦ zero_le_one)

/-- Canonical `IsAdmissibleIntervalWeight` instance on `(0, 1)` with `a = 1`, `b = 1`, and constant
weight `1`. -/
instance instIsAdmissibleIntervalWeightConstOne :
    IsAdmissibleIntervalWeight 0 1 1 1 (fun _ ↦ (1 : ℝ)) :=
  isAdmissibleIntervalWeight_const_one zero_lt_one zero_lt_one zero_le_one

/-- The centered Lorentzian weight `x ↦ (1 + (c * ((x₁ - x₀) / 2 - (x - x₀))) ^ 2)⁻¹` arising in
one-dimensional suspension-bridge and Melan-equation weighted Sobolev norms. -/
def lorentzianIntervalWeight (x₀ x₁ c x : ℝ) : ℝ :=
  (1 + (c * ((x₁ - x₀) / 2 - (x - x₀))) ^ 2)⁻¹

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.lorentzianIntervalWeight`. -/
@[grind =]
theorem lorentzianIntervalWeight_def (x₀ x₁ c x : ℝ) :
    lorentzianIntervalWeight x₀ x₁ c x = (1 + (c * ((x₁ - x₀) / 2 - (x - x₀))) ^ 2)⁻¹ := by rfl

/-- `lorentzianIntervalWeight` is strictly positive everywhere on `ℝ`. -/
theorem lorentzianIntervalWeight_pos (x₀ x₁ c x : ℝ) : 0 < lorentzianIntervalWeight x₀ x₁ c x := by
  rw [lorentzianIntervalWeight_def]; positivity

/-- `lorentzianIntervalWeight` is bounded above by `1` everywhere on `ℝ`. -/
theorem lorentzianIntervalWeight_le_one (x₀ x₁ c x : ℝ) : lorentzianIntervalWeight x₀ x₁ c x ≤ 1 :=
  lorentzianIntervalWeight_def x₀ x₁ c x ▸
    inv_le_one_of_one_le₀ (by linarith [sq_nonneg (c * ((x₁ - x₀) / 2 - (x - x₀)))])

/-- The Lorentzian weight `x ↦ (1 + (c * ((x₁ - x₀) / 2 - (x - x₀))) ^ 2)⁻¹` is an admissible
interval weight whenever `x₀ < x₁`, `0 < a`, and `0 ≤ b`. -/
theorem isAdmissibleIntervalWeight_lorentzian {x₀ x₁ a b : ℝ} (hx : x₀ < x₁) (ha : 0 < a)
    (hb : 0 ≤ b) (c : ℝ) :
    IsAdmissibleIntervalWeight x₀ x₁ a b
      (fun x ↦ (1 + (c * ((x₁ - x₀) / 2 - (x - x₀))) ^ 2)⁻¹) where
  lt_endpoints := hx
  a_pos := ha
  b_nonneg := hb
  aestronglyMeasurable_weight :=
    (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
  ae_nonneg_weight := Eventually.of_forall fun x ↦ (lorentzianIntervalWeight_pos x₀ x₁ c x).le
  exists_ae_le_weight := ⟨1, zero_le_one,
    Eventually.of_forall fun x ↦ lorentzianIntervalWeight_le_one x₀ x₁ c x⟩

/-- Canonical `IsAdmissibleIntervalWeight` instance for `lorentzianIntervalWeight` on `(0, 1)` with
`a = 1` and `b = 1`. -/
instance instIsAdmissibleIntervalWeightLorentzian (c : ℝ) :
    IsAdmissibleIntervalWeight 0 1 1 1 (lorentzianIntervalWeight 0 1 c) :=
  isAdmissibleIntervalWeight_lorentzian zero_lt_one zero_lt_one zero_le_one c

/-- Wrapper around `H2CapH01 x₀ x₁` carrying the `(a, b, ω)`-weighted Hilbert inner product and
norm without colliding with the unweighted `W^{2,2}` norm on `H2CapH01 x₀ x₁`. -/
@[ext]
structure WeightedH2CapH01 (x₀ x₁ a b : ℝ) (ω : ℝ → ℝ) where
  /-- Construct a weighted Sobolev element from its underlying `H2CapH01 x₀ x₁` element. -/
  ofBase ::
  /-- Underlying element of `H²(x₀, x₁) ∩ H₀¹(x₀, x₁)`. -/
  toBase : H2CapH01 x₀ x₁

namespace WeightedH2CapH01

section Algebraic

variable {x₀ x₁ a b : ℝ} {ω : ℝ → ℝ}

@[simp] theorem toBase_ofBase (u : H2CapH01 x₀ x₁) :
    (ofBase u : WeightedH2CapH01 x₀ x₁ a b ω).toBase = u := by rfl

@[simp, grind =] theorem ofBase_toBase (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    ofBase u.toBase = u := by rfl

/-- The underlying projection `toBase` is injective. -/
theorem toBase_injective :
    Function.Injective (toBase : WeightedH2CapH01 x₀ x₁ a b ω → H2CapH01 x₀ x₁) :=
  fun _ _ ↦ WeightedH2CapH01.ext

/-- Zero element of `WeightedH2CapH01`. -/
instance instZero : Zero (WeightedH2CapH01 x₀ x₁ a b ω) := ⟨⟨0⟩⟩

/-- Addition on `WeightedH2CapH01`. -/
instance instAdd : Add (WeightedH2CapH01 x₀ x₁ a b ω) := ⟨fun u v ↦ ⟨u.toBase + v.toBase⟩⟩

/-- Negation on `WeightedH2CapH01`. -/
instance instNeg : Neg (WeightedH2CapH01 x₀ x₁ a b ω) := ⟨fun u ↦ ⟨-u.toBase⟩⟩

/-- Subtraction on `WeightedH2CapH01`. -/
instance instSub : Sub (WeightedH2CapH01 x₀ x₁ a b ω) := ⟨fun u v ↦ ⟨u.toBase - v.toBase⟩⟩

/-- Real scalar multiplication on `WeightedH2CapH01`. -/
instance instSMulReal : SMul ℝ (WeightedH2CapH01 x₀ x₁ a b ω) := ⟨fun c u ↦ ⟨c • u.toBase⟩⟩

/-- Natural-number scalar multiplication on `WeightedH2CapH01`. -/
instance instSMulNat : SMul ℕ (WeightedH2CapH01 x₀ x₁ a b ω) := ⟨fun n u ↦ ⟨n • u.toBase⟩⟩

/-- Integer scalar multiplication on `WeightedH2CapH01`. -/
instance instSMulInt : SMul ℤ (WeightedH2CapH01 x₀ x₁ a b ω) := ⟨fun n u ↦ ⟨n • u.toBase⟩⟩

@[simp, grind =] theorem zero_toBase : (0 : WeightedH2CapH01 x₀ x₁ a b ω).toBase = 0 := by rfl

@[simp, grind =] theorem add_toBase (u v : WeightedH2CapH01 x₀ x₁ a b ω) :
    (u + v).toBase = u.toBase + v.toBase := by rfl

@[simp, grind =] theorem neg_toBase (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    (-u).toBase = -u.toBase := by rfl

@[simp, grind =] theorem sub_toBase (u v : WeightedH2CapH01 x₀ x₁ a b ω) :
    (u - v).toBase = u.toBase - v.toBase := by rfl

@[simp, grind =] theorem smul_toBase (c : ℝ) (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    (c • u).toBase = c • u.toBase := by rfl

@[simp, grind =] theorem nsmul_toBase (n : ℕ) (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    (n • u).toBase = n • u.toBase := by rfl

@[simp, grind =] theorem zsmul_toBase (n : ℤ) (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    (n • u).toBase = n • u.toBase := by rfl

/-- Additive commutative group structure on `WeightedH2CapH01`. -/
instance instAddCommGroup : AddCommGroup (WeightedH2CapH01 x₀ x₁ a b ω) :=
  toBase_injective.addCommGroup _ zero_toBase add_toBase neg_toBase sub_toBase
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `WeightedH2CapH01`. -/
instance instModuleReal : Module ℝ (WeightedH2CapH01 x₀ x₁ a b ω) :=
  toBase_injective.module ℝ
    { toFun := toBase, map_zero' := zero_toBase, map_add' := add_toBase } smul_toBase

/-- Linear equivalence between `WeightedH2CapH01 x₀ x₁ a b ω` and `H2CapH01 x₀ x₁`. -/
def toBaseLinearEquiv : WeightedH2CapH01 x₀ x₁ a b ω ≃ₗ[ℝ] H2CapH01 x₀ x₁ :=
  { toFun := toBase, invFun := ofBase, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[grind =] theorem toBaseLinearEquiv_apply (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    toBaseLinearEquiv u = u.toBase := by rfl

@[grind =] theorem toBaseLinearEquiv_symm_apply (u : H2CapH01 x₀ x₁) :
    (toBaseLinearEquiv (a := a) (b := b) (ω := ω)).symm u = ofBase u := by rfl

end Algebraic

section HilbertStructure

section ExplicitCore

variable (x₀ x₁ a b : ℝ) (ω : ℝ → ℝ) [IsAdmissibleIntervalWeight x₀ x₁ a b ω]

/-- Real `InnerProductSpace.Core` witness on `WeightedH2CapH01 x₀ x₁ a b ω`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (WeightedH2CapH01 x₀ x₁ a b ω) where
  inner u v := H2CapH01.weightedInnerBilin x₀ x₁ a b ω u.toBase v.toBase
  conj_inner_symm u v := by
    simp only [conj_trivial]; exact H2CapH01.weightedInnerBilin_comm x₀ x₁ a b ω v.toBase u.toBase
  re_inner_nonneg u := by
    rw [RCLike.re_to_real]
    exact H2CapH01.weightedInnerBilin_self_nonneg
      (IsAdmissibleIntervalWeight.a_pos (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)).le
      (IsAdmissibleIntervalWeight.b_nonneg (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω))
      (IsAdmissibleIntervalWeight.ae_nonneg_weight (x₀ := x₀) (x₁ := x₁) (a := a) (b := b)
        (ω := ω)) u.toBase
  add_left u₁ u₂ v := by
    obtain ⟨M, -, hM⟩ := IsAdmissibleIntervalWeight.exists_ae_le_weight
      (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
    exact H2CapH01.weightedInnerBilin_add_left
      (IsAdmissibleIntervalWeight.aestronglyMeasurable_weight (x₀ := x₀) (x₁ := x₁) (a := a)
        (b := b) (ω := ω))
      (IsAdmissibleIntervalWeight.ae_nonneg_weight (x₀ := x₀) (x₁ := x₁) (a := a) (b := b)
        (ω := ω)) hM u₁.toBase u₂.toBase v.toBase
  smul_left u v c := by
    simp only [conj_trivial, smul_toBase]
    exact H2CapH01.weightedInnerBilin_smul_left x₀ x₁ a b ω c u.toBase v.toBase
  definite u hu := by
    obtain ⟨c₁, hc₁, hcoerc⟩ := H2CapH01.exists_pos_mul_norm_sq_le_weightedInnerBilin_self
      (IsAdmissibleIntervalWeight.lt_endpoints (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω))
      (IsAdmissibleIntervalWeight.a_pos (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω))
      (IsAdmissibleIntervalWeight.b_nonneg (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω))
      (IsAdmissibleIntervalWeight.ae_nonneg_weight (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω))
    exact WeightedH2CapH01.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right (hu ▸ hcoerc u.toBase) hc₁) (sq_nonneg _))))

end ExplicitCore

variable {x₀ x₁ a b : ℝ} {ω : ℝ → ℝ} [IsAdmissibleIntervalWeight x₀ x₁ a b ω]

/-- Weighted normed additive commutative group instance on `WeightedH2CapH01 x₀ x₁ a b ω`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedH2CapH01 x₀ x₁ a b ω) :=
  (innerCore x₀ x₁ a b ω).toNormedAddCommGroup

/-- Weighted real inner product space instance on `WeightedH2CapH01 x₀ x₁ a b ω`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (WeightedH2CapH01 x₀ x₁ a b ω) :=
  InnerProductSpace.ofCore (innerCore x₀ x₁ a b ω).toCore

/-- Definitional formula for the inner product on `WeightedH2CapH01 x₀ x₁ a b ω`. -/
theorem inner_def (u v : WeightedH2CapH01 x₀ x₁ a b ω) :
    ⟪u, v⟫_ℝ = H2CapH01.weightedInnerBilin x₀ x₁ a b ω u.toBase v.toBase := by rfl

/-- Exact weighted squared-norm decomposition on `WeightedH2CapH01 x₀ x₁ a b ω` over `Ioo x₀ x₁`. -/
theorem norm_sq_eq (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    ‖u‖ ^ 2 =
      a * (∫ x in Ioo x₀ x₁, (H2CapH01.deriv2L u.toBase x) ^ 2) +
        b * (∫ x in Ioo x₀ x₁, ω x * (H2CapH01.deriv1L u.toBase x) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_def, H2CapH01.weightedInnerBilin_self_eq]

/-- Exact weighted squared-norm decomposition on `WeightedH2CapH01 x₀ x₁ a b ω` written as
interval integrals over `x₀..x₁`. -/
theorem norm_sq_eq_intervalIntegral (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    ‖u‖ ^ 2 =
      a * (∫ x in x₀..x₁, (H2CapH01.deriv2L u.toBase x) ^ 2) +
        b * (∫ x in x₀..x₁, ω x * (H2CapH01.deriv1L u.toBase x) ^ 2) := by
  have hx :=
    (IsAdmissibleIntervalWeight.lt_endpoints (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)).le
  rw [norm_sq_eq, intervalIntegral_eq_setIntegral_Ioo hx, intervalIntegral_eq_setIntegral_Ioo hx]

private lemma norm_toBase_le_mul_norm (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    ‖u.toBase‖ ≤ √((1 + (2 * (x₁ - x₀) + 2 * (x₁ - x₀) ^ 2) ^ 2) / a) * ‖u‖ := by
  set L : ℝ := 2 * (x₁ - x₀) + 2 * (x₁ - x₀) ^ 2
  have ha := IsAdmissibleIntervalWeight.a_pos (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
  have hden : 0 < 1 + L ^ 2 := by positivity
  have hcoerc := H2CapH01.mul_norm_sq_le_weightedInnerBilin_self
    (IsAdmissibleIntervalWeight.lt_endpoints (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)) ha
    (IsAdmissibleIntervalWeight.b_nonneg (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω))
    (IsAdmissibleIntervalWeight.ae_nonneg_weight (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω))
    u.toBase
  rw [← inner_def, real_inner_self_eq_norm_sq] at hcoerc
  have hsq : ‖u.toBase‖ ^ 2 ≤ (√((1 + L ^ 2) / a) * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hden.le ha.le)]
    exact (by field_simp [ha.ne', hden.ne'] :
      ‖u.toBase‖ ^ 2 = ((1 + L ^ 2) / a) * ((a / (1 + L ^ 2)) * ‖u.toBase‖ ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left hcoerc (div_nonneg hden.le ha.le))
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Continuous linear map sending `WeightedH2CapH01 x₀ x₁ a b ω` to `H2CapH01 x₀ x₁`. -/
def toH2CapH01CLM : WeightedH2CapH01 x₀ x₁ a b ω →L[ℝ] H2CapH01 x₀ x₁ :=
  LinearMap.mkContinuous toBaseLinearEquiv.toLinearMap
    (√((1 + (2 * (x₁ - x₀) + 2 * (x₁ - x₀) ^ 2) ^ 2) / a)) norm_toBase_le_mul_norm

@[grind =] theorem toH2CapH01CLM_apply (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    toH2CapH01CLM u = u.toBase := by rfl

/-- Continuous linear map sending `H2CapH01 x₀ x₁` to `WeightedH2CapH01 x₀ x₁ a b ω`. -/
def ofH2CapH01CLM : H2CapH01 x₀ x₁ →L[ℝ] WeightedH2CapH01 x₀ x₁ a b ω :=
  let hM :=
    IsAdmissibleIntervalWeight.exists_ae_le_weight (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
  LinearMap.mkContinuous toBaseLinearEquiv.symm.toLinearMap (√(a + b * hM.choose)) fun v ↦ by
    have ha := IsAdmissibleIntervalWeight.a_pos (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
    have hb := IsAdmissibleIntervalWeight.b_nonneg (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
    have hM_nn := hM.choose_spec.1
    have hub := H2CapH01.weightedInnerBilin_self_le ha hb hM_nn
      (IsAdmissibleIntervalWeight.aestronglyMeasurable_weight (x₀ := x₀) (x₁ := x₁) (a := a)
        (b := b) (ω := ω))
      (IsAdmissibleIntervalWeight.ae_nonneg_weight (x₀ := x₀) (x₁ := x₁) (a := a) (b := b)
        (ω := ω)) hM.choose_spec.2 v
    change ‖ofBase v‖ ≤ √(a + b * hM.choose) * ‖v‖
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    simpa only [← real_inner_self_eq_norm_sq, inner_def, toBase_ofBase] using hub

@[grind =] theorem ofH2CapH01CLM_apply (u : H2CapH01 x₀ x₁) :
    (ofH2CapH01CLM (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)) u = ofBase u := by rfl

/-- Continuous linear equivalence between the weighted space `WeightedH2CapH01 x₀ x₁ a b ω` and
the unweighted Sobolev space `H2CapH01 x₀ x₁`. -/
def toH2CapH01CLE : WeightedH2CapH01 x₀ x₁ a b ω ≃L[ℝ] H2CapH01 x₀ x₁ :=
  ContinuousLinearEquiv.equivOfInverse toH2CapH01CLM ofH2CapH01CLM
    (fun u ↦ by rw [toH2CapH01CLM_apply, ofH2CapH01CLM_apply, ofBase_toBase])
    (fun v ↦ by rw [ofH2CapH01CLM_apply, toH2CapH01CLM_apply, toBase_ofBase])

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.toH2CapH01CLE`. -/
theorem toH2CapH01CLE_def :
    toH2CapH01CLE (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) =
      ContinuousLinearEquiv.equivOfInverse toH2CapH01CLM ofH2CapH01CLM
        (fun u ↦ by rw [toH2CapH01CLM_apply, ofH2CapH01CLM_apply, ofBase_toBase])
        (fun v ↦ by rw [ofH2CapH01CLM_apply, toH2CapH01CLM_apply, toBase_ofBase]) := by rfl

@[grind =] theorem toH2CapH01CLE_apply (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    toH2CapH01CLE u = u.toBase := by rfl

@[grind =] theorem toH2CapH01CLE_symm_apply (u : H2CapH01 x₀ x₁) :
    (toH2CapH01CLE (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)).symm u = ofBase u := by rfl

/-- Hilbert completeness of `WeightedH2CapH01 x₀ x₁ a b ω`, deduced directly from
`toH2CapH01CLE` and `CompleteSpace (H2CapH01 x₀ x₁)`. -/
instance instCompleteSpace : CompleteSpace (WeightedH2CapH01 x₀ x₁ a b ω) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let e := toH2CapH01CLE (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  exact ⟨e.symm v, ((e.symm.continuous.tendsto v).comp hv).congr fun n ↦ e.symm_apply_apply (u n)⟩

/-- `WeightedH2CapH01 x₀ x₁ a b ω` is infinite-dimensional for every admissible weight. -/
theorem not_finiteDimensional : ¬FiniteDimensional ℝ (WeightedH2CapH01 x₀ x₁ a b ω) := fun _ ↦
  H2CapH01.not_finiteDimensional
    (IsAdmissibleIntervalWeight.lt_endpoints (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω))
    (Module.Finite.equiv (toBaseLinearEquiv (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)))

/-- `WeightedH2CapH01 x₀ x₁ a b ω` is nontrivial for every admissible weight. -/
instance instNontrivial : Nontrivial (WeightedH2CapH01 x₀ x₁ a b ω) := by
  have hx :=
    IsAdmissibleIntervalWeight.lt_endpoints (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
  exact ⟨ofBase (H2CapH01.sinMode hx 1), 0, fun h ↦
    H2CapH01.sinMode_ne_zero hx (le_refl 1) (congrArg toBase h)⟩

end HilbertStructure

/-! ### Section 3: Weighted derivative embeddings, Rellich compactness, and Melan estimates -/

section EmbeddingsAndCompactness

variable {x₀ x₁ a b : ℝ} {ω : ℝ → ℝ} [IsAdmissibleIntervalWeight x₀ x₁ a b ω]

/-- Continuous linear lower-order projection `WeightedH2CapH01 →L[ℝ] W^{1,2}_0(x₀, x₁)` factoring
through `toH2CapH01CLE`. -/
def lowerOrderL : WeightedH2CapH01 x₀ x₁ a b ω →L[ℝ] W1p0 volume ⟨Ioo x₀ x₁, isOpen_Ioo⟩ 2 :=
  H2CapH01.lowerOrderL.comp toH2CapH01CLE.toContinuousLinearMap

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.lowerOrderL`. -/
theorem lowerOrderL_def : lowerOrderL (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) =
    H2CapH01.lowerOrderL.comp toH2CapH01CLE.toContinuousLinearMap := by rfl

@[grind =] theorem lowerOrderL_apply (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    lowerOrderL u = H2CapH01.lowerOrderL u.toBase := by rfl

/-- Continuous linear value embedding `WeightedH2CapH01 →L[ℝ] L²(x₀, x₁)` factoring through
`toH2CapH01CLE`. -/
def valL : WeightedH2CapH01 x₀ x₁ a b ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo x₀ x₁)) :=
  H2CapH01.valL.comp toH2CapH01CLE.toContinuousLinearMap

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.valL`. -/
theorem valL_def : valL (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) =
    H2CapH01.valL.comp toH2CapH01CLE.toContinuousLinearMap := by rfl

@[simp, grind =] theorem valL_apply (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    valL u = H2CapH01.valL u.toBase := by rfl

/-- Continuous linear weak first-derivative map `WeightedH2CapH01 →L[ℝ] L²(x₀, x₁)` factoring
through `toH2CapH01CLE`. -/
def deriv1L : WeightedH2CapH01 x₀ x₁ a b ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo x₀ x₁)) :=
  H2CapH01.deriv1L.comp toH2CapH01CLE.toContinuousLinearMap

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.deriv1L`. -/
theorem deriv1L_def : deriv1L (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) =
    H2CapH01.deriv1L.comp toH2CapH01CLE.toContinuousLinearMap := by rfl

@[simp, grind =] theorem deriv1L_apply (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    deriv1L u = H2CapH01.deriv1L u.toBase := by rfl

/-- Continuous linear weak first-derivative map `WeightedH2CapH01 →L[ℝ] L¹(x₀, x₁)` factoring
through `toH2CapH01CLE`. -/
def deriv1L1 : WeightedH2CapH01 x₀ x₁ a b ω →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo x₀ x₁)) :=
  H2CapH01.deriv1L1.comp toH2CapH01CLE.toContinuousLinearMap

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.deriv1L1`. -/
theorem deriv1L1_def : deriv1L1 (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) =
    H2CapH01.deriv1L1.comp toH2CapH01CLE.toContinuousLinearMap := by rfl

@[simp, grind =] theorem deriv1L1_apply (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    deriv1L1 u = H2CapH01.deriv1L1 u.toBase := by rfl

/-- Continuous linear weak second-derivative map `WeightedH2CapH01 →L[ℝ] L²(x₀, x₁)` factoring
through `toH2CapH01CLE`. -/
def deriv2L : WeightedH2CapH01 x₀ x₁ a b ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo x₀ x₁)) :=
  H2CapH01.deriv2L.comp toH2CapH01CLE.toContinuousLinearMap

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.deriv2L`. -/
theorem deriv2L_def : deriv2L (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) =
    H2CapH01.deriv2L.comp toH2CapH01CLE.toContinuousLinearMap := by rfl

@[simp, grind =] theorem deriv2L_apply (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    deriv2L u = H2CapH01.deriv2L u.toBase := by rfl

/-- **Rellich--Kondrachov compactness of `WeightedH2CapH01.lowerOrderL` into `H₀¹(x₀, x₁)`.** -/
theorem isCompactOperator_lowerOrderL :
    IsCompactOperator (lowerOrderL (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)) := by
  let Ω : Opens ℝ := ⟨Ioo x₀ x₁, isOpen_Ioo⟩
  have hx :=
    IsAdmissibleIntervalWeight.lt_endpoints (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
  let f : WeightedH2CapH01 x₀ x₁ a b ω →L[ℝ] W1p volume Ω 2 :=
    (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1).comp (H2CapH01.subtypeL.comp
      (toH2CapH01CLE (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)).toContinuousLinearMap)
  have hf_comp : IsCompactOperator f :=
    (Wkp.isCompactOperator_lowerOrderL_interval (by norm_num) hx 1).comp_clm _
  have hmem : ∀ u : WeightedH2CapH01 x₀ x₁ a b ω,
      f u ∈ (w1p0Submodule volume Ω 2).toSubmodule := fun u ↦ by
    change Wkp.lowerOrderL 1 (H2CapH01.subtypeL u.toBase) ∈ w1p0Submodule volume Ω 2
    rw [H2CapH01.subtypeL_apply, Wkp.lowerOrderL_apply]
    exact (mem_h2CapH01Submodule_iff _).1 u.toBase.2
  have heq : (lowerOrderL (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) :
      WeightedH2CapH01 x₀ x₁ a b ω → _) =
      Set.codRestrict f (w1p0Submodule volume Ω 2).toSubmodule hmem := by
    funext u; apply Subtype.ext
    rw [lowerOrderL_apply, H2CapH01.coe_lowerOrderL, Set.val_codRestrict_apply]
    change Wkp.lowerOrder 1 (u.toBase : Wkp volume Ω 2 2) =
      Wkp.lowerOrderL 1 (H2CapH01.subtypeL u.toBase)
    rw [H2CapH01.subtypeL_apply, Wkp.lowerOrderL_apply]
  rw [heq]; exact hf_comp.codRestrict hmem (w1p0Submodule volume Ω 2).isClosed

/-- **Rellich--Kondrachov compactness of `WeightedH2CapH01.valL` into `L²(x₀, x₁)`.** -/
theorem isCompactOperator_valL :
    IsCompactOperator (valL (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)) := by
  have hx :=
    IsAdmissibleIntervalWeight.lt_endpoints (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
  have heq : valL (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) =
      (Wkp.valueL (mu := volume) (Omega := ⟨Ioo x₀ x₁, isOpen_Ioo⟩) (p := 2) 2).comp
        (H2CapH01.subtypeL.comp toH2CapH01CLE.toContinuousLinearMap) := by
    ext1 u; rw [valL_apply, H2CapH01.valL_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, toH2CapH01CLE_apply,
      H2CapH01.subtypeL_apply, Wkp.valueL_apply]
  rw [heq]; exact (Wkp.isCompactOperator_valueL_interval (by norm_num) hx (by omega)).comp_clm _

/-- **Rellich--Kondrachov compactness of `WeightedH2CapH01.deriv1L` into `L²(x₀, x₁)`.** -/
theorem isCompactOperator_deriv1L :
    IsCompactOperator (deriv1L (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)) := by
  let G : W1p0 volume ⟨Ioo x₀ x₁, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo x₀ x₁)) :=
    (W1p.gradientL (mu := volume) (Omega := ⟨Ioo x₀ x₁, isOpen_Ioo⟩) (p := 2)).comp
      (w1p0Submodule volume ⟨Ioo x₀ x₁, isOpen_Ioo⟩ 2).toSubmodule.subtypeL
  have heq : (deriv1L (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) :
      WeightedH2CapH01 x₀ x₁ a b ω → _) =
      G ∘ lowerOrderL (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) := by
    funext u
    change H2CapH01.deriv1L u.toBase =
      W1p.gradientL ((w1p0Submodule volume ⟨Ioo x₀ x₁, isOpen_Ioo⟩ 2).toSubmodule.subtypeL
        (H2CapH01.lowerOrderL u.toBase))
    rw [Submodule.subtypeL_apply, W1p.gradientL_apply, H2CapH01.coe_lowerOrderL,
      H2CapH01.deriv1L_apply]
  rw [heq]
  exact (isCompactOperator_lowerOrderL (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)).clm_comp G

/-- **Rellich--Kondrachov compactness of `WeightedH2CapH01.deriv1L1` into `L¹(x₀, x₁)`.** -/
theorem isCompactOperator_deriv1L1 :
    IsCompactOperator (deriv1L1 (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo x₀ x₁)) := Real.isFiniteMeasure_restrict_Ioo x₀ x₁
  let J : Lp ℝ 2 (volume.restrict (Ioo x₀ x₁)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo x₀ x₁)) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨f.1, Lp.antitone (by norm_num) f.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (((volume.restrict (Ioo x₀ x₁) univ) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal) fun f ↦ by
        change ‖(⟨f.1, Lp.antitone (by norm_num) f.2⟩ :
          Lp ℝ 1 (volume.restrict (Ioo x₀ x₁)))‖ ≤ _
        rw [L1.norm_eq_integral_norm]; exact Lp.integral_norm_le_mul_norm f
  have heq : (deriv1L1 (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) :
      WeightedH2CapH01 x₀ x₁ a b ω → _) =
      J ∘ deriv1L (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) := by
    funext u; apply Lp.ext; exact H2CapH01.deriv1L1_ae_eq_deriv1L u.toBase
  rw [heq]
  exact (isCompactOperator_deriv1L (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)).clm_comp J

/-- Weak convergence `u n ⇀ u₀` in `WeightedH2CapH01` implies strong `L²(x₀, x₁)` convergence
`valL (u n) → valL u₀`. -/
theorem tendsto_valL_of_tendsto_toWeakSpace {u : ℕ → WeightedH2CapH01 x₀ x₁ a b ω}
    {u₀ : WeightedH2CapH01 x₀ x₁ a b ω}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (WeightedH2CapH01 x₀ x₁ a b ω) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (WeightedH2CapH01 x₀ x₁ a b ω) u₀))) :
    Tendsto (fun n ↦ valL (u n)) atTop (𝓝 (valL u₀)) :=
  PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace isCompactOperator_valL hu

/-- Weak convergence `u n ⇀ u₀` in `WeightedH2CapH01` implies strong `L²(x₀, x₁)` convergence of
weak first derivatives `deriv1L (u n) → deriv1L u₀`. -/
theorem tendsto_deriv1L_of_tendsto_toWeakSpace {u : ℕ → WeightedH2CapH01 x₀ x₁ a b ω}
    {u₀ : WeightedH2CapH01 x₀ x₁ a b ω}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (WeightedH2CapH01 x₀ x₁ a b ω) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (WeightedH2CapH01 x₀ x₁ a b ω) u₀))) :
    Tendsto (fun n ↦ deriv1L (u n)) atTop (𝓝 (deriv1L u₀)) :=
  PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace isCompactOperator_deriv1L hu

/-- Weak convergence `u n ⇀ u₀` in `WeightedH2CapH01` implies strong `L¹(x₀, x₁)` convergence of
weak first derivatives `deriv1L1 (u n) → deriv1L1 u₀`. -/
theorem tendsto_deriv1L1_of_tendsto_toWeakSpace {u : ℕ → WeightedH2CapH01 x₀ x₁ a b ω}
    {u₀ : WeightedH2CapH01 x₀ x₁ a b ω}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (WeightedH2CapH01 x₀ x₁ a b ω) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (WeightedH2CapH01 x₀ x₁ a b ω) u₀))) :
    Tendsto (fun n ↦ deriv1L1 (u n)) atTop (𝓝 (deriv1L1 u₀)) :=
  PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace isCompactOperator_deriv1L1 hu

private lemma integrable_weight_mul_deriv1_sq (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    Integrable (fun x ↦ ω x * (H2CapH01.deriv1L u.toBase x) ^ 2)
      (volume.restrict (Ioo x₀ x₁)) := by
  obtain ⟨M, -, hω_le⟩ :=
    IsAdmissibleIntervalWeight.exists_ae_le_weight (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
  have hω_meas := IsAdmissibleIntervalWeight.aestronglyMeasurable_weight
    (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
  have hω_nn :=
    IsAdmissibleIntervalWeight.ae_nonneg_weight (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
  have hd1 : Integrable (fun x ↦ (H2CapH01.deriv1L u.toBase x) ^ 2)
      (volume.restrict (Ioo x₀ x₁)) := by
    simpa using (Lp.memLp (H2CapH01.deriv1L u.toBase)).integrable_sq
  refine (hd1.norm.const_mul (max M 0)).mono' (hω_meas.mul hd1.aestronglyMeasurable) ?_
  filter_upwards [hω_nn, hω_le] with x hx0 hxM
  rw [norm_mul, Real.norm_of_nonneg hx0]
  exact mul_le_mul_of_nonneg_right (hxM.trans (le_max_left M 0)) (norm_nonneg _)

/-- **Weighted Cauchy--Schwarz estimate for `∫ |u'|`**: if `ω > 0` a.e. on `Ioo x₀ x₁`
and `ω⁻¹` is integrable on `Ioo x₀ x₁`, then
`(∫ x in Ioo x₀ x₁, |u'(x)|)² ≤ (∫ x in Ioo x₀ x₁, (ω x)⁻¹) * (∫ x in Ioo x₀ x₁, ω x * u'(x)²)`. -/
theorem sq_integral_abs_deriv1_le (hω_pos : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), 0 < ω x)
    (hω_inv : IntegrableOn (fun x ↦ (ω x)⁻¹) (Ioo x₀ x₁) volume)
    (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    (∫ x in Ioo x₀ x₁, |H2CapH01.deriv1L u.toBase x|) ^ 2 ≤
      (∫ x in Ioo x₀ x₁, (ω x)⁻¹) *
        (∫ x in Ioo x₀ x₁, ω x * (H2CapH01.deriv1L u.toBase x) ^ 2) := by
  let μ := volume.restrict (Ioo x₀ x₁)
  have hω_meas : AEStronglyMeasurable ω μ := IsAdmissibleIntervalWeight.aestronglyMeasurable_weight
    (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
  let f : ℝ → ℝ := fun x ↦ √((ω x)⁻¹)
  let g : ℝ → ℝ := fun x ↦ √(ω x) * |H2CapH01.deriv1L u.toBase x|
  have hf_meas : AEStronglyMeasurable f μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hω_inv.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hω_meas).mul
      (Lp.aestronglyMeasurable (H2CapH01.deriv1L u.toBase)).norm
  have hf_mem : MemLp f (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq_norm hf_meas).2 (hω_inv.congr <| hω_pos.mono fun x hx ↦ by
      dsimp only [f]; rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (inv_nonneg.2 hx.le)])
  have hg_mem : MemLp g (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq_norm hg_meas).2
      ((integrable_weight_mul_deriv1_sq u).congr <| hω_pos.mono fun x hx ↦ by
        dsimp only [g]; rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hx.le, sq_abs])
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hf_mem hg_mem
  have hInt_f : ∫ x, f x ^ (2 : ℝ) ∂μ = ∫ x, (ω x)⁻¹ ∂μ :=
    integral_congr_ae <| hω_pos.mono fun x hx ↦ by
      dsimp only [f]; rw [Real.rpow_two, Real.sq_sqrt (inv_nonneg.2 hx.le)]
  have hInt_g : ∫ x, g x ^ (2 : ℝ) ∂μ = ∫ x, ω x * (H2CapH01.deriv1L u.toBase x) ^ 2 ∂μ :=
    integral_congr_ae <| hω_pos.mono fun x hx ↦ by
      dsimp only [g]; rw [Real.rpow_two, mul_pow, Real.sq_sqrt hx.le, sq_abs]
  have hInt_fg : ∫ x, |H2CapH01.deriv1L u.toBase x| ∂μ = ∫ x, f x * g x ∂μ :=
    integral_congr_ae <| hω_pos.mono fun x hx ↦ by
      dsimp only [f, g]; rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.2 hx.le),
        inv_mul_cancel₀ hx.ne', Real.sqrt_one, one_mul]
  rw [hInt_f, hInt_g, ← hInt_fg] at hhold
  refine (pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hhold 2).trans_eq ?_
  rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg_of_ae (hω_pos.mono fun _ hx ↦ inv_nonneg.2 hx.le)),
    Real.sq_sqrt (integral_nonneg_of_ae (hω_pos.mono fun _ hx ↦ mul_nonneg hx.le (sq_nonneg _)))]

/-- **Weighted `L¹` first-derivative norm bound**: if `0 < b`, `ω > 0` a.e. on `Ioo x₀ x₁`, and
`ω⁻¹` is integrable on `Ioo x₀ x₁`, then
`‖deriv1L1 u‖ ^ 2 ≤ ((∫ x in Ioo x₀ x₁, (ω x)⁻¹) / b) * ‖u‖ ^ 2`. -/
theorem norm_deriv1L1_sq_le (hb : 0 < b) (hω_pos : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), 0 < ω x)
    (hω_inv : IntegrableOn (fun x ↦ (ω x)⁻¹) (Ioo x₀ x₁) volume)
    (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    ‖deriv1L1 u‖ ^ 2 ≤ ((∫ x in Ioo x₀ x₁, (ω x)⁻¹) / b) * ‖u‖ ^ 2 := by
  have ha := IsAdmissibleIntervalWeight.a_pos (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
  have hw_le := H2CapH01.mul_integral_deriv1_sq_le_weightedInnerBilin_self b ω ha.le u.toBase
  rw [← inner_def, real_inner_self_eq_norm_sq] at hw_le
  have hint_le : (∫ x in Ioo x₀ x₁, ω x * (H2CapH01.deriv1L u.toBase x) ^ 2) ≤ ‖u‖ ^ 2 / b := by
    rw [le_div_iff₀ hb]; linarith
  rw [deriv1L1_apply, H2CapH01.norm_deriv1L1_eq_integral_abs]
  exact ((sq_integral_abs_deriv1_le hω_pos hω_inv u).trans
    (mul_le_mul_of_nonneg_left hint_le
      (integral_nonneg_of_ae (hω_pos.mono fun _ hx ↦ inv_nonneg.2 hx.le)))).trans_eq (by ring)

/-- **Pointwise lower-bound `L²` derivative estimate (integral form)**: if `0 < K` and
`K⁻¹ ≤ ω x` a.e. on `Ioo x₀ x₁`, then
`‖deriv1L u‖ ^ 2 ≤ K * (∫ x in Ioo x₀ x₁, ω x * (H2CapH01.deriv1L u.toBase x) ^ 2)`. -/
theorem norm_deriv1L_sq_le_mul_integral {K : ℝ} (hK : 0 < K)
    (hω_ge : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), K⁻¹ ≤ ω x)
    (u : WeightedH2CapH01 x₀ x₁ a b ω) :
    ‖deriv1L u‖ ^ 2 ≤ K * (∫ x in Ioo x₀ x₁, ω x * (H2CapH01.deriv1L u.toBase x) ^ 2) := by
  let μ := volume.restrict (Ioo x₀ x₁)
  have hd1_int : Integrable (fun x ↦ (H2CapH01.deriv1L u.toBase x) ^ 2) μ := by
    simpa using (Lp.memLp (H2CapH01.deriv1L u.toBase)).integrable_sq
  have hnorm_sq : ‖deriv1L u‖ ^ 2 = ∫ x, (H2CapH01.deriv1L u.toBase x) ^ 2 ∂μ := by
    rw [deriv1L_apply, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  rw [hnorm_sq]
  change (∫ x, (H2CapH01.deriv1L u.toBase x) ^ 2 ∂μ) ≤
    K * (∫ x, ω x * (H2CapH01.deriv1L u.toBase x) ^ 2 ∂μ)
  rw [← integral_const_mul]
  refine integral_mono_ae hd1_int ((integrable_weight_mul_deriv1_sq u).const_mul K) ?_
  filter_upwards [hω_ge] with x hx
  have h1 : 1 ≤ K * ω x := (mul_inv_cancel₀ hK.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hx hK.le)
  exact (one_mul ((H2CapH01.deriv1L u.toBase x) ^ 2)).symm.trans_le
    ((mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (mul_assoc _ _ _))

/-- **Pointwise lower-bound `L²` derivative estimate (weighted-norm form)**: if `0 < b`, `0 < K`,
and `K⁻¹ ≤ ω x` a.e. on `Ioo x₀ x₁`, then `‖deriv1L u‖ ^ 2 ≤ (K / b) * ‖u‖ ^ 2`. -/
theorem norm_deriv1L_sq_le (hb : 0 < b) {K : ℝ} (hK : 0 < K)
    (hω_ge : ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), K⁻¹ ≤ ω x)
    (u : WeightedH2CapH01 x₀ x₁ a b ω) : ‖deriv1L u‖ ^ 2 ≤ (K / b) * ‖u‖ ^ 2 := by
  have ha := IsAdmissibleIntervalWeight.a_pos (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)
  have hw_le := H2CapH01.mul_integral_deriv1_sq_le_weightedInnerBilin_self b ω ha.le u.toBase
  rw [← inner_def, real_inner_self_eq_norm_sq] at hw_le
  have hint_le : (∫ x in Ioo x₀ x₁, ω x * (H2CapH01.deriv1L u.toBase x) ^ 2) ≤ ‖u‖ ^ 2 / b := by
    rw [le_div_iff₀ hb]; linarith
  exact ((norm_deriv1L_sq_le_mul_integral hK hω_ge u).trans
    (mul_le_mul_of_nonneg_left hint_le hK.le)).trans_eq (by ring)

end EmbeddingsAndCompactness

/-! ### Section 4: Weak sequential compactness and Riesz--Lax--Milgram solver -/

section WeakCompactnessAndRiesz

variable {x₀ x₁ a b : ℝ} {ω : ℝ → ℝ} [IsAdmissibleIntervalWeight x₀ x₁ a b ω]

/-- **Weak sequential compactness on `WeightedH2CapH01`**: every norm-bounded sequence
`u : ℕ → WeightedH2CapH01 x₀ x₁ a b ω` (`∀ n, ‖u n‖ ≤ C`) admits a weak limit `u₀` satisfying
`‖u₀‖ ≤ C` and a strictly increasing subsequence converging weakly to `u₀`. -/
theorem exists_subseq_tendsto_toWeakSpace
    {u : ℕ → WeightedH2CapH01 x₀ x₁ a b ω} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ u₀ : WeightedH2CapH01 x₀ x₁ a b ω, ‖u₀‖ ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (WeightedH2CapH01 x₀ x₁ a b ω) (u (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (WeightedH2CapH01 x₀ x₁ a b ω) u₀)) :=
  exists_subseq_tendsto_toWeakSpace_of_bounded hu

/-- **Riesz--Lax--Milgram representation operator** on `WeightedH2CapH01 x₀ x₁ a b ω`: maps any
continuous linear functional `ℓ : StrongDual ℝ (WeightedH2CapH01 x₀ x₁ a b ω)` isometrically to
the unique vector `w` representing `ℓ` via `⟪w, v⟫_ℝ = ℓ v`. -/
def rieszRep :
    StrongDual ℝ (WeightedH2CapH01 x₀ x₁ a b ω) ≃ₗᵢ[ℝ] WeightedH2CapH01 x₀ x₁ a b ω :=
  (InnerProductSpace.toDual ℝ (WeightedH2CapH01 x₀ x₁ a b ω)).symm

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.WeightedH2CapH01.rieszRep`. -/
theorem rieszRep_def : rieszRep (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω) =
    (InnerProductSpace.toDual ℝ (WeightedH2CapH01 x₀ x₁ a b ω)).symm := by rfl

@[simp, grind =] theorem inner_rieszRep_left (ℓ : StrongDual ℝ (WeightedH2CapH01 x₀ x₁ a b ω))
    (v : WeightedH2CapH01 x₀ x₁ a b ω) : ⟪rieszRep ℓ, v⟫_ℝ = ℓ v :=
  InnerProductSpace.toDual_symm_apply

@[simp, grind =] theorem inner_rieszRep_right (u : WeightedH2CapH01 x₀ x₁ a b ω)
    (ℓ : StrongDual ℝ (WeightedH2CapH01 x₀ x₁ a b ω)) : ⟪u, rieszRep ℓ⟫_ℝ = ℓ u := by
  rw [real_inner_comm, inner_rieszRep_left]

@[simp, grind =] theorem norm_rieszRep (ℓ : StrongDual ℝ (WeightedH2CapH01 x₀ x₁ a b ω)) :
    ‖rieszRep ℓ‖ = ‖ℓ‖ :=
  (rieszRep (x₀ := x₀) (x₁ := x₁) (a := a) (b := b) (ω := ω)).norm_map ℓ

/-- **Unique Lax--Milgram / Riesz solvability on `WeightedH2CapH01`**: for every continuous linear
functional `ℓ : StrongDual ℝ (WeightedH2CapH01 x₀ x₁ a b ω)`, there exists a unique
`w : WeightedH2CapH01 x₀ x₁ a b ω` such that `∀ v, ⟪w, v⟫_ℝ = ℓ v` (namely `rieszRep ℓ`). -/
theorem existsUnique_inner_eq (ℓ : StrongDual ℝ (WeightedH2CapH01 x₀ x₁ a b ω)) :
    ∃! w : WeightedH2CapH01 x₀ x₁ a b ω, ∀ v, ⟪w, v⟫_ℝ = ℓ v :=
  ⟨rieszRep ℓ, fun v ↦ inner_rieszRep_left ℓ v, fun _ hw ↦
    ext_inner_right ℝ fun v ↦ by rw [hw v, inner_rieszRep_left]⟩

end WeakCompactnessAndRiesz

end WeightedH2CapH01

end WeightedSobolevInterval

end PaperLib

end
