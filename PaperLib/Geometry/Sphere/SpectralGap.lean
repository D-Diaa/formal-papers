module

public import PaperLib.Geometry.Sphere.HarmonicSplit
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Spherical Lipschitz Gradient and Poincaré Spectral Gap Bounds

For any finite-dimensional real inner product space `E` equipped with the uniform probability
measure `TauCeti.Probability.uniformSphereMeasure E` on `Metric.sphere (0 : E) 1`, this module
establishes quantitative $L^\infty$ and $L^2$ bounds on the first-order spherical harmonic
decomposition (`InnerProductGeometry.sphericalMean`, `InnerProductGeometry.sphericalLinearVec`,
and `InnerProductGeometry.sphericalHarmonicRem`) of any `L`-Lipschitz scalar observable `F`:

1. **Degree-one Lipschitz gradient bound** (`InnerProductGeometry.norm_sphericalLinearVec_le` and
   `InnerProductGeometry.norm_sphericalLinearVec_le_sqrt_three_div_two_mul`): using axial
   antisymmetry under Householder reflection, `‖sphericalLinearVec E F‖ ≤ L` (and
   `≤ √(3 / 2) * L`), hence `|sphericalHarmonicRem E F u| ≤ 2 * M + √(3 / 2) * L` whenever
   `|F v| ≤ M` (`InnerProductGeometry.abs_sphericalHarmonicRem_le`).
2. **Spherical Poincaré $L^2$ spectral gap inequality**
   (`InnerProductGeometry.integral_sq_sphericalHarmonicRem_le`): when `2 ≤ Module.finrank ℝ E`,
   integration by parts with radial smooth transitions against harmonic polynomials and Parseval's
   identity in the spherical harmonic `HilbertBasis` give
   `∫ u, sphericalHarmonicRem E F u ^ 2 ∂uniformSphereMeasure E ≤ L ^ 2 / (2 * d)`.

## Main declarations

* `InnerProductGeometry.norm_sphericalLinearVec_le`
* `InnerProductGeometry.norm_sphericalLinearVec_le_sqrt_three_div_two_mul`
* `InnerProductGeometry.abs_sphericalHarmonicRem_le`
* `InnerProductGeometry.integral_sq_sphericalHarmonicRem_le`
-/

@[expose] public section

noncomputable section

namespace InnerProductGeometry

open Filter MeasureTheory Metric Module ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace
open scoped Topology

section SpectralGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma unitReflection_inv {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    {w : E₀} (hw : ‖w‖ = 1) (y : E₀) :
    (y - (2 * ⟪w, y⟫) • w) - (2 * ⟪w, y - (2 * ⟪w, y⟫) • w⟫) • w = y := by
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
  have h2 : (2 * (⟪w, y⟫ - 2 * ⟪w, y⟫)) • w = (-(2 * ⟪w, y⟫)) • w := by congr 1; ring
  rw [h2, neg_smul, sub_neg_eq_add, sub_add_cancel]

private def unitReflection {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    (w : E₀) (hw : ‖w‖ = 1) : E₀ ≃ₗᵢ[ℝ] E₀ where
  toFun y := y - (2 * ⟪w, y⟫) • w
  invFun y := y - (2 * ⟪w, y⟫) • w
  left_inv := unitReflection_inv hw
  right_inv := unitReflection_inv hw
  map_add' y₁ y₂ := by rw [inner_add_right, mul_add, add_smul]; abel
  map_smul' c y := by
    rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul, mul_left_comm c 2 ⟪w, y⟫]
  norm_map' y := by
    change ‖y - (2 * ⟪w, y⟫) • w‖ = ‖y‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm y w, hw]
    ring

private lemma integrable_of_dist_le {F : sphere (0 : E) 1 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ u v : sphere (0 : E) 1, |F u - F v| ≤ L * dist u v) :
    Integrable F (uniformSphereMeasure E) := by
  have hcont : Continuous F :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u v ↦ hF u v).continuous
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_smul_coe {F : sphere (0 : E) 1 → ℝ}
    (hF : Integrable F (uniformSphereMeasure E)) :
    Integrable (fun u : sphere (0 : E) 1 ↦ F u • (u : E)) (uniformSphereMeasure E) := by
  refine hF.norm.mono' (hF.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  rw [norm_smul, norm_eq_of_mem_sphere u, mul_one]

/-- For any `L`-Lipschitz scalar observable `F` on `sphere (0 : E) 1` (`0 ≤ L`), the degree-one
harmonic vector satisfies `‖sphericalLinearVec E F‖ ≤ L`. -/
theorem norm_sphericalLinearVec_le {F : sphere (0 : E) 1 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ u v : sphere (0 : E) 1, |F u - F v| ≤ L * dist u v) :
    ‖sphericalLinearVec E F‖ ≤ L := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    simp [sphericalLinearVec_def, hzero, hL]
  · set d : ℕ := Module.finrank ℝ E
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
    have hF_int : Integrable F (uniformSphereMeasure E) := integrable_of_dist_le hL hF
    have hFu_int : Integrable (fun u : sphere (0 : E) 1 ↦ F u • (u : E))
        (uniformSphereMeasure E) :=
      integrable_smul_coe hF_int
    set V := sphericalLinearVec E F
    by_cases hV0 : V = 0
    · rw [hV0, norm_zero]
      exact hL
    · have hV_pos : 0 < ‖V‖ := norm_pos_iff.mpr hV0
      let w : E := ‖V‖⁻¹ • V
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV_pos.le),
          inv_mul_cancel₀ hV_pos.ne']
      have hnorm_eq : ‖V‖ = (d : ℝ) *
          ∫ u : sphere (0 : E) 1, F u * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E := by
        have h1 : ‖V‖ = ⟪V, w⟫ := by
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hV_pos.ne', one_mul]
        rw [h1]
        dsimp only [V]
        rw [sphericalLinearVec_def, real_inner_smul_left]
        congr 1
        rw [real_inner_comm _ _, ← integral_inner hFu_int w]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [real_inner_smul_right, mul_comm (F u)]
      let R := unitReflection w hw
      let φ : sphere (0 : E) 1 → sphere (0 : E) 1 :=
        Subtype.map R (fun x hx ↦ by simpa using hx)
      have hφ_meas : Measurable φ := R.continuous.measurable.subtype_map _
      have hmp : (uniformSphereMeasure E).map φ = uniformSphereMeasure E :=
        R.map_uniformSphereMeasure
      have hint1 : Integrable (fun u : sphere (0 : E) 1 ↦ F u * ⟪w, (u : E)⟫)
          (uniformSphereMeasure E) := by
        refine (hF_int.norm).mono'
          (hF_int.aestronglyMeasurable.mul
            (continuous_const.inner continuous_subtype_val).aestronglyMeasurable)
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _)
          ((abs_real_inner_le_norm w (u : E)).trans_eq
            (by rw [hw, norm_eq_of_mem_sphere u, mul_one]))
      have hint2 : Integrable (fun u : sphere (0 : E) 1 ↦ F (φ u) * ⟪w, (u : E)⟫)
          (uniformSphereMeasure E) := by
        have hFφ_int : Integrable (fun u : sphere (0 : E) 1 ↦ F (φ u))
            (uniformSphereMeasure E) :=
          integrable_of_dist_le hL fun u v ↦ by
            refine (hF (φ u) (φ v)).trans_eq ?_
            congr 1
            rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
            change ‖R (u : E) - R (v : E)‖ = ‖(u : E) - (v : E)‖
            rw [← R.map_sub, R.norm_map]
        refine (hFφ_int.norm).mono'
          (hFφ_int.aestronglyMeasurable.mul
            (continuous_const.inner continuous_subtype_val).aestronglyMeasurable)
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _)
          ((abs_real_inner_le_norm w (u : E)).trans_eq
            (by rw [hw, norm_eq_of_mem_sphere u, mul_one]))
      have h_sym : ∫ u : sphere (0 : E) 1, F u * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E =
          -∫ u : sphere (0 : E) 1, F (φ u) * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E := by
        conv_lhs => rw [← hmp]
        have hint_map : Integrable (fun u : sphere (0 : E) 1 ↦ F u * ⟪w, (u : E)⟫)
            ((uniformSphereMeasure E).map φ) := by
          rw [hmp]
          exact hint1
        rw [integral_map hφ_meas.aemeasurable hint_map.aestronglyMeasurable, ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        have hinner : ⟪w, (φ u : E)⟫ = -⟪w, (u : E)⟫ := by
          change ⟪w, (u : E) - (2 * ⟪w, (u : E)⟫) • w⟫ = -⟪w, (u : E)⟫
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
          ring
        change F (φ u) * ⟪w, (φ u : E)⟫ = -(F (φ u) * ⟪w, (u : E)⟫)
        rw [hinner, mul_neg]
      have h_twice : 2 * ∫ u : sphere (0 : E) 1, F u * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E =
          ∫ u : sphere (0 : E) 1, (F u - F (φ u)) * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E := by
        have hsub : (fun u : sphere (0 : E) 1 ↦ (F u - F (φ u)) * ⟪w, (u : E)⟫) =
            fun u ↦ F u * ⟪w, (u : E)⟫ - F (φ u) * ⟪w, (u : E)⟫ :=
          funext fun u ↦ sub_mul _ _ _
        rw [hsub, integral_sub hint1 hint2]
        linarith
      have h_bound :
          |∫ u : sphere (0 : E) 1, (F u - F (φ u)) * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E| ≤
            2 * L / (d : ℝ) := by
        refine abs_integral_le_integral_abs.trans ?_
        have hdom : Integrable (fun u : sphere (0 : E) 1 ↦ 2 * L * ⟪w, (u : E)⟫ ^ 2)
            (uniformSphereMeasure E) :=
          (((memLp_coe_uniformSphereMeasure (E := E) 2).const_inner w).integrable_sq).const_mul _
        have hle_pt : ∀ u : sphere (0 : E) 1,
            |(F u - F (φ u)) * ⟪w, (u : E)⟫| ≤ 2 * L * ⟪w, (u : E)⟫ ^ 2 := fun u ↦ by
          have hdist : dist u (φ u) = 2 * |⟪w, (u : E)⟫| := by
            rw [Subtype.dist_eq, dist_eq_norm]
            have hsub : (u : E) - (φ u : E) = (2 * ⟪w, (u : E)⟫) • w := by
              change (u : E) - ((u : E) - (2 * ⟪w, (u : E)⟫) • w) = _
              abel
            rw [hsub, norm_smul, Real.norm_eq_abs, hw, mul_one, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [abs_mul]
          calc |F u - F (φ u)| * |⟪w, (u : E)⟫|
              ≤ (L * dist u (φ u)) * |⟪w, (u : E)⟫| :=
                  mul_le_mul_of_nonneg_right (hF u (φ u)) (abs_nonneg _)
            _ = 2 * L * |⟪w, (u : E)⟫| ^ 2 := by
                  rw [hdist]
                  ring
            _ = 2 * L * ⟪w, (u : E)⟫ ^ 2 := by rw [sq_abs]
        have hsub_eq :
            ∫ u : sphere (0 : E) 1, |(F u - F (φ u)) * ⟪w, (u : E)⟫| ∂uniformSphereMeasure E ≤
              ∫ u : sphere (0 : E) 1, 2 * L * ⟪w, (u : E)⟫ ^ 2 ∂uniformSphereMeasure E := by
          have hint_abs : Integrable (fun u : sphere (0 : E) 1 ↦ |(F u - F (φ u)) * ⟪w, (u : E)⟫|)
              (uniformSphereMeasure E) := by
            have heq : (fun u : sphere (0 : E) 1 ↦ |(F u - F (φ u)) * ⟪w, (u : E)⟫|) =
                fun u ↦ |F u * ⟪w, (u : E)⟫ - F (φ u) * ⟪w, (u : E)⟫| :=
              funext fun u ↦ by rw [sub_mul]
            rw [heq]
            exact (hint1.sub hint2).abs
          exact integral_mono hint_abs hdom hle_pt
        refine hsub_eq.trans_eq ?_
        rw [integral_const_mul]
        have hsq : ∫ u : sphere (0 : E) 1, ⟪w, (u : E)⟫ ^ 2 ∂uniformSphereMeasure E =
            1 / (d : ℝ) := by
          have h := integral_inner_mul_inner_uniformSphereMeasure (E := E) w w
          have hcomm : (fun u : sphere (0 : E) 1 ↦ ⟪w, (u : E)⟫ ^ 2) =
              fun u : sphere (0 : E) 1 ↦ ⟪w, (u : E)⟫ * ⟪w, (u : E)⟫ :=
            funext fun u ↦ sq _
          rw [hcomm, h, real_inner_self_eq_norm_sq, hw, one_pow]
        rw [hsq]
        ring
      have habs_int : |∫ u : sphere (0 : E) 1, F u * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E| ≤
          L / (d : ℝ) := by
        have h1 : 2 * |∫ u : sphere (0 : E) 1, F u * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E| ≤
            2 * (L / (d : ℝ)) := by
          rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, h_twice]
          exact h_bound.trans_eq (by ring)
        linarith
      calc ‖V‖ = (d : ℝ) * ∫ u : sphere (0 : E) 1, F u * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E :=
            hnorm_eq
        _ ≤ (d : ℝ) * |∫ u : sphere (0 : E) 1, F u * ⟪w, (u : E)⟫ ∂uniformSphereMeasure E| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hd_pos.le
        _ ≤ (d : ℝ) * (L / (d : ℝ)) := mul_le_mul_of_nonneg_left habs_int hd_pos.le
        _ = L := mul_div_cancel₀ L hd_pos.ne'

/-- For any `L`-Lipschitz scalar observable `F` on `sphere (0 : E) 1` (`0 ≤ L`),
`‖sphericalLinearVec E F‖ ≤ √(3 / 2) * L`. -/
theorem norm_sphericalLinearVec_le_sqrt_three_div_two_mul {F : sphere (0 : E) 1 → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hF : ∀ u v : sphere (0 : E) 1, |F u - F v| ≤ L * dist u v) :
    ‖sphericalLinearVec E F‖ ≤ Real.sqrt (3 / 2) * L := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (3 / 2) := Real.one_le_sqrt.mpr (by norm_num)
  calc ‖sphericalLinearVec E F‖ ≤ L := norm_sphericalLinearVec_le hL hF
    _ = 1 * L := (one_mul L).symm
    _ ≤ Real.sqrt (3 / 2) * L := mul_le_mul_of_nonneg_right h1 hL

/-- Pointwise uniform bound on `sphericalHarmonicRem E F` for a bounded Lipschitz observable `F`:
if `|F v| ≤ M` and `|F v₁ - F v₂| ≤ L * dist v₁ v₂` everywhere on `sphere (0 : E) 1`, then
`|sphericalHarmonicRem E F u| ≤ 2 * M + √(3 / 2) * L`. -/
theorem abs_sphericalHarmonicRem_le {F : sphere (0 : E) 1 → ℝ} {M L : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hF_bdd : ∀ v, |F v| ≤ M)
    (hF_lip : ∀ v₁ v₂ : sphere (0 : E) 1, |F v₁ - F v₂| ≤ L * dist v₁ v₂)
    (u : sphere (0 : E) 1) :
    |sphericalHarmonicRem E F u| ≤ 2 * M + Real.sqrt (3 / 2) * L := by
  rw [sphericalHarmonicRem_def]
  have hmean : |sphericalMean E F| ≤ M := abs_sphericalMean_le hM hF_bdd
  have hlin : |⟪sphericalLinearVec E F, (u : E)⟫| ≤ Real.sqrt (3 / 2) * L := by
    calc |⟪sphericalLinearVec E F, (u : E)⟫|
        ≤ ‖sphericalLinearVec E F‖ * ‖(u : E)‖ := abs_real_inner_le_norm _ _
      _ = ‖sphericalLinearVec E F‖ := by rw [norm_eq_of_mem_sphere u, mul_one]
      _ ≤ Real.sqrt (3 / 2) * L := norm_sphericalLinearVec_le_sqrt_three_div_two_mul hL hF_lip
  calc |F u - sphericalMean E F - ⟪sphericalLinearVec E F, (u : E)⟫|
      ≤ |F u - sphericalMean E F| + |⟪sphericalLinearVec E F, (u : E)⟫| := abs_sub _ _
    _ ≤ (|F u| + |sphericalMean E F|) + |⟪sphericalLinearVec E F, (u : E)⟫| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ (M + M) + Real.sqrt (3 / 2) * L :=
        add_le_add (add_le_add (hF_bdd u) hmean) hlin
    _ = 2 * M + Real.sqrt (3 / 2) * L := by ring

section Poincare

open MvPolynomial TauCeti

private lemma integrable_sum_finset {ι α E₁ : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E₁] {μ : Measure α} (s : Finset ι) {f : ι → α → E₁}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι α E₁ : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {μ : Measure α} (s : Finset ι) {f : ι → α → E₁}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma gradient_cutoff_norm_sq (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ)
    {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ψ (‖y‖ ^ 2)) x =
      (2 * deriv ψ (‖x‖ ^ 2)) • x := by
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [real_inner_comm, inner_gradient_left]
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      (2 • innerSL ℝ x ∘SL ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).norm_sq
  have hψd : HasDerivAt ψ (deriv ψ (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    ((hψ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero
      (‖x‖ ^ 2)).hasDerivAt
  have hcomp := hψd.comp_hasFDerivAt x hnorm
  change (fderiv ℝ (ψ ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x) v = _
  rw [hcomp.fderiv]
  simp [real_inner_smul_right, real_inner_comm, mul_assoc, mul_left_comm]

private lemma gradient_mul_fun {d : ℕ} {χ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ χ y * f y) x = χ x • ∇ f x + f x • ∇ χ x := by
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [real_inner_comm, inner_gradient_left]
  have hmul : HasFDerivAt (fun y ↦ χ y * f y)
      (χ x • fderiv ℝ f x + f x • fderiv ℝ χ x) x :=
    (hχ x).hasFDerivAt.mul (hf x).hasFDerivAt
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ← inner_gradient_left, inner_add_right, real_inner_smul_right, real_inner_comm v]

private lemma fderiv_eval_self_of_isHomogeneous {d ℓ : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.IsHomogeneous ℓ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ eval (fun i ↦ y i) P) x x =
      (ℓ : ℝ) * eval (fun i ↦ x i) P := by
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ eval (fun i ↦ y i) P
  have hp_cd : ContDiff ℝ (∞ : ℕ∞ω) p :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap P).contDiff
  have h_id : (fun t : ℝ ↦ p (t • x)) = fun t : ℝ ↦ t ^ ℓ * p x := by
    ext t
    change eval (t • fun i ↦ x i) P = t ^ ℓ * eval (fun i ↦ x i) P
    simpa [smul_eq_mul] using hP.eval_smul t (fun i ↦ x i)
  have hd1 : HasDerivAt (fun t : ℝ ↦ p (t • x)) (fderiv ℝ p x x) 1 := by
    have hf : HasFDerivAt p (fderiv ℝ p x) ((1 : ℝ) • x) := by
      rw [one_smul]
      exact ((hp_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable
        one_ne_zero x).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    exact hf.comp_hasDerivAt 1 hline
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ ℓ * p x) ((ℓ : ℝ) * p x) 1 := by
    simpa using (hasDerivAt_pow ℓ (1 : ℝ)).mul_const (p x)
  rw [h_id] at hd1
  exact hd1.unique hd2

private lemma integral_cutoff_inner_gradient_harmonic {d ℓ : ℕ}
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ harmonicSubmodule (Fin d) ℝ ℓ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (∞ : ℕ∞ω) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        Real.smoothTransition ((1 - ‖x‖ ^ 2) / ε) *
          ⟪∇ f x, ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ eval (fun i ↦ y i) P) x⟫ =
      (ℓ : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d),
        (-2 * deriv (fun t ↦ Real.smoothTransition ((1 - t) / ε)) (‖x‖ ^ 2)) *
          f x * eval (fun i ↦ x i) P := by
  let E₀ := EuclideanSpace ℝ (Fin d)
  let ψ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((1 - t) / ε)
  let χ : E₀ → ℝ := fun x ↦ ψ (‖x‖ ^ 2)
  let p : E₀ → ℝ := fun x ↦ eval (fun i ↦ x i) P
  have hψ_cd : ContDiff ℝ (∞ : ℕ∞ω) ψ :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le le_rfl).comp
      ((contDiff_const.sub contDiff_id).div_const ε)
  have hχ_cd : ContDiff ℝ (∞ : ℕ∞ω) χ := hψ_cd.comp (contDiff_norm_sq ℝ)
  have hp_cd : ContDiff ℝ (∞ : ℕ∞ω) p :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap P).contDiff
  have hχ_cs : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E₀) 1) ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra! hlt
    have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
    have hnonpos : (1 - ‖x‖ ^ 2) / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) hε.le
    exact hx (Real.smoothTransition.zero_of_nonpos hnonpos)
  have hχf_cd : ContDiff ℝ 1 (fun x ↦ χ x * f x) := ((hχ_cd.mul hf).of_le (by simp))
  have hχf_cs : HasCompactSupport (fun x ↦ χ x * f x) := hχ_cs.mul_right
  have hp_cd2 : ContDiff ℝ 2 p := hp_cd.of_le (by simp)
  have hibp := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (u := p) (v := fun x ↦ χ x * f x) hp_cd2 hχf_cd hχf_cs
  have hΔp : Δ p = 0 := by
    ext x
    change Laplacian.laplacian (fun y : E₀ ↦ eval y P) x = 0
    rw [MvPolynomial.laplacian_eval_euclidean P, (mem_harmonicSubmodule_iff.mp hP).2]
    dsimp only
    exact map_zero _
  rw [hΔp] at hibp
  simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero] at hibp
  have hχ_diff : Differentiable ℝ χ :=
    (hχ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero
  have hf_diff : Differentiable ℝ f :=
    (hf.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero
  have hsplit : (fun x : E₀ ↦ ⟪∇ p x, ∇ (fun y ↦ χ y * f y) x⟫) =
      fun x : E₀ ↦
        χ x * ⟪∇ f x, ∇ p x⟫ +
          f x * (2 * deriv ψ (‖x‖ ^ 2) * ((ℓ : ℝ) * p x)) := by
    ext x
    have hp_euler : ⟪∇ p x, x⟫ = (ℓ : ℝ) * p x := by
      rw [inner_gradient_left]
      exact fderiv_eval_self_of_isHomogeneous (mem_harmonicSubmodule_iff.mp hP).1 x
    rw [gradient_mul_fun hχ_diff hf_diff, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm (∇ f x) (∇ p x),
      gradient_cutoff_norm_sq ψ hψ_cd x, real_inner_smul_right, hp_euler]
  have hint1 : Integrable (fun x : E₀ ↦ χ x * ⟪∇ f x, ∇ p x⟫) := by
    have hg_cont : Continuous (∇ f) := by
      have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
      have hfd : Continuous (fderiv ℝ f) := hf2.continuous_fderiv (by simp)
      have heq : ∇ f = fun x ↦ (InnerProductSpace.toDual ℝ E₀).symm (fderiv ℝ f x) := rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ E₀).symm.continuous.comp hfd
    have hp_cont : Continuous (∇ p) := by
      have hfd : Continuous (fderiv ℝ p) := hp_cd2.continuous_fderiv (by simp)
      have heq : ∇ p = fun x ↦ (InnerProductSpace.toDual ℝ E₀).symm (fderiv ℝ p x) := rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ E₀).symm.continuous.comp hfd
    have hcont : Continuous (fun x : E₀ ↦ χ x * ⟪∇ f x, ∇ p x⟫) :=
      (hχ_cd.continuous).mul (hg_cont.inner hp_cont)
    exact hcont.integrable_of_hasCompactSupport hχ_cs.mul_right
  have hint2 : Integrable (fun x : E₀ ↦ f x * (2 * deriv ψ (‖x‖ ^ 2) * ((ℓ : ℝ) * p x))) := by
    have hdψ_cont : Continuous (deriv ψ) :=
      ((hψ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).deriv' (n := 1)).continuous
    have hcont : Continuous
        (fun x : E₀ ↦ f x * (2 * deriv ψ (‖x‖ ^ 2) * ((ℓ : ℝ) * p x))) :=
      hf.continuous.mul
        ((continuous_const.mul (hdψ_cont.comp (continuous_norm.pow 2))).mul
          (continuous_const.mul hp_cd.continuous))
    have hcs : HasCompactSupport
        (fun x : E₀ ↦ f x * (2 * deriv ψ (‖x‖ ^ 2) * ((ℓ : ℝ) * p x))) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E₀) 1) ?_
      intro x hx
      rw [mem_closedBall_zero_iff]
      by_contra! hlt
      have hsq : 1 < ‖x‖ ^ 2 := by nlinarith
      have hev : (fun t : ℝ ↦ Real.smoothTransition ((1 - t) / ε)) =ᶠ[𝓝 (‖x‖ ^ 2)] 0 := by
        have hopen : IsOpen {t : ℝ | 1 < t} := isOpen_lt continuous_const continuous_id
        filter_upwards [hopen.mem_nhds hsq] with t ht
        have hnonpos : (1 - t) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
        exact Real.smoothTransition.zero_of_nonpos hnonpos
      have hd0 : deriv ψ (‖x‖ ^ 2) = 0 := by simpa [ψ] using hev.deriv_eq
      exact hx (by simp [hd0])
    exact hcont.integrable_of_hasCompactSupport hcs
  rw [hsplit, integral_add hint1 hint2] at hibp
  have hlhs : ∫ x : E₀, χ x * ⟪∇ f x, ∇ p x⟫ =
      -∫ x : E₀, f x * (2 * deriv ψ (‖x‖ ^ 2) * ((ℓ : ℝ) * p x)) :=
    eq_neg_of_add_eq_zero_left hibp
  rw [hlhs, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [ψ, p]
  ring

private lemma tendsto_integral_cutoff_deriv_mul {d : ℕ} (hd : 2 ≤ d)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (hH : Continuous H) :
    Tendsto
      (fun ε : ℝ ↦
        ∫ x : EuclideanSpace ℝ (Fin d),
          (-2 * deriv (fun t ↦ Real.smoothTransition ((1 - t) / ε)) (‖x‖ ^ 2)) * H x)
      (𝓝[>] 0)
      (𝓝 (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        H (u : EuclideanSpace ℝ (Fin d))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)) := by
  let E₀ := EuclideanSpace ℝ (Fin d)
  let μ₀ : Measure (sphere (0 : E₀) 1) := (volume : Measure E₀).toSphere
  let Φ : ℝ → ℝ := fun r ↦
    r ^ (d - 2) * ∫ u : sphere (0 : E₀) 1, H (r • (u : E₀)) ∂μ₀
  have hΦ_cont : Continuous Φ := by
    have h_sphere_cont : Continuous fun r : ℝ ↦ ∫ u : sphere (0 : E₀) 1, H (r • (u : E₀)) ∂μ₀ := by
      refine continuous_iff_continuousAt.mpr fun r₀ ↦ ?_
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E₀) (|r₀| + 1)).exists_bound_of_continuousOn
        hH.continuousOn
      have hball : ∀ r ∈ Metric.ball r₀ 1, ∀ u : sphere (0 : E₀) 1,
          r • (u : E₀) ∈ closedBall (0 : E₀) (|r₀| + 1) := fun r hr u ↦ by
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs]
        have hr1 : |r - r₀| < 1 := by simpa [Real.dist_eq] using hr
        linarith [abs_sub_abs_le_abs_sub r r₀]
      have h_int_cont : ContinuousOn (fun r ↦ ∫ u : sphere (0 : E₀) 1, H (r • (u : E₀)) ∂μ₀)
          (Metric.ball r₀ 1) := by
        refine continuousOn_of_dominated (bound := fun _ ↦ M)
          (fun r _ ↦
            (by fun_prop : Continuous fun u : sphere (0 : E₀) 1 ↦
              H (r • (u : E₀))).aestronglyMeasurable)
          (fun r hr ↦ ae_of_all _ fun u ↦ ?_)
          (integrable_const M)
          (ae_of_all _ fun u ↦
            (by fun_prop : Continuous fun r : ℝ ↦ H (r • (u : E₀))).continuousOn)
        exact hM (r • (u : E₀)) (hball r hr u)
      exact h_int_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    exact (continuous_pow (d - 2)).mul h_sphere_cont
  have hΦ_one : Φ 1 = ∫ u : sphere (0 : E₀) 1, H (u : E₀) ∂μ₀ := by simp [Φ]
  rw [← hΦ_one, Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hΦ_cont.continuousAt (η / 2) (half_pos hη)
  refine ⟨min (1 / 4) (δ / 2), lt_min (by norm_num) (half_pos hδ_pos), fun ε hε_pos hε_lt ↦ ?_⟩
  rw [mem_Ioi] at hε_pos
  have hε_dist : ε < min (1 / 4) (δ / 2) := by
    simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt
  have hε_quarter : ε < 1 / 4 := hε_dist.trans_le (min_le_left _ _)
  have hε_delta : ε < δ / 2 := hε_dist.trans_le (min_le_right _ _)
  let ψ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((1 - t) / ε)
  let w : ℝ → ℝ := fun r ↦ -2 * deriv ψ (r ^ 2)
  have hψ_cd : ContDiff ℝ (∞ : ℕ∞ω) ψ :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le le_rfl).comp
      ((contDiff_const.sub contDiff_id).div_const ε)
  have hw_cont : Continuous w :=
    continuous_const.mul
      (((hψ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).deriv' (n := 1)).continuous.comp
        (continuous_pow 2))
  have hint_x : Integrable (fun x : E₀ ↦ w ‖x‖ * H x) := by
    have hcont : Continuous (fun x : E₀ ↦ w ‖x‖ * H x) := (hw_cont.comp continuous_norm).mul hH
    have hcs : HasCompactSupport (fun x : E₀ ↦ w ‖x‖ * H x) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E₀) 1) ?_
      intro x hx
      rw [mem_closedBall_zero_iff]
      by_contra! hlt
      have hsq : 1 < ‖x‖ ^ 2 := by nlinarith
      have hev : ψ =ᶠ[𝓝 (‖x‖ ^ 2)] (fun _ ↦ 0) := by
        filter_upwards [Ioi_mem_nhds hsq] with t ht
        rw [mem_Ioi] at ht
        exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hε_pos.le)
      have hd0 : deriv ψ (‖x‖ ^ 2) = 0 := by simpa using hev.deriv_eq
      exact hx (by simp [w, hd0])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hpolar : ∫ x : E₀, w ‖x‖ * H x = ∫ r in Ioi (0 : ℝ), (w r * r) * Φ r := by
    have : Nontrivial E₀ := Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]; omega)
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_x, finrank_euclideanSpace_fin]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [mem_Ioi] at hr
    simp only [smul_eq_mul]
    have h_sphere : ∫ u : sphere (0 : E₀) 1, w ‖r • (u : E₀)‖ * H (r • (u : E₀)) ∂μ₀ =
        w r * ∫ u : sphere (0 : E₀) 1, H (r • (u : E₀)) ∂μ₀ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
    rw [h_sphere]
    dsimp only [Φ]
    have hpow : r ^ (d - 1) = r * r ^ (d - 2) := by
      have hd1 : d - 1 = d - 2 + 1 := by omega
      rw [hd1, pow_succ']
    rw [hpow]
    ring
  set r₀ : ℝ := Real.sqrt (1 - ε)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
  have hr₀_lt_one : r₀ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hw_nonneg : ∀ r : ℝ, 0 ≤ w r := fun r ↦ by
    have hanti : Antitone ψ := fun a b hab ↦
      Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (sub_le_sub_left hab 1) hε_pos.le)
    have hd_nonpos : deriv ψ (r ^ 2) ≤ 0 := hanti.deriv_nonpos
    dsimp only [w]
    linarith
  have hw_zero_of_lt : ∀ r : ℝ, 0 ≤ r → r < r₀ → w r = 0 := fun r hr0 hrr₀ ↦ by
    have hsq : r ^ 2 < 1 - ε := by
      have h1 : r ^ 2 < r₀ ^ 2 := sq_lt_sq' (by linarith) hrr₀
      rwa [Real.sq_sqrt (by linarith)] at h1
    have hev : ψ =ᶠ[𝓝 (r ^ 2)] (fun _ ↦ 1) := by
      filter_upwards [Iio_mem_nhds hsq] with t ht
      rw [mem_Iio] at ht
      have hge1 : 1 ≤ (1 - t) / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
      exact Real.smoothTransition.one_of_one_le hge1
    have hd0 : deriv ψ (r ^ 2) = 0 := by simpa using hev.deriv_eq
    simp [w, hd0]
  have hw_zero_of_gt : ∀ r : ℝ, 1 < r → w r = 0 := fun r hr1 ↦ by
    have hsq : 1 < r ^ 2 := by nlinarith
    have hev : ψ =ᶠ[𝓝 (r ^ 2)] (fun _ ↦ 0) := by
      filter_upwards [Ioi_mem_nhds hsq] with t ht
      rw [mem_Ioi] at ht
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε_pos.le)
    have hd0 : deriv ψ (r ^ 2) = 0 := by simpa using hev.deriv_eq
    simp [w, hd0]
  have hF_deriv : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ -ψ (s ^ 2)) (w r * r) r := fun r ↦ by
    have h1 : HasDerivAt ψ (deriv ψ (r ^ 2)) (r ^ 2) :=
      ((hψ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero
        (r ^ 2)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have hcomp : HasDerivAt (ψ ∘ fun s : ℝ ↦ s ^ 2) (deriv ψ (r ^ 2) * (2 * r)) r :=
      HasDerivAt.comp r h1 h2
    have h3 : HasDerivAt (fun s : ℝ ↦ -ψ (s ^ 2)) (-(deriv ψ (r ^ 2) * (2 * r))) r := hcomp.neg
    refine h3.congr_deriv ?_
    dsimp only [w]
    ring
  have hint_unit : ∫ r in Icc r₀ 1, w r * r = 1 := by
    have hint_ivl : ∫ r in r₀..1, w r * r = (-ψ (1 ^ 2)) - (-ψ (r₀ ^ 2)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hF_deriv r)
        ((hw_cont.mul continuous_id).intervalIntegrable r₀ 1)
    have hψ1 : ψ (1 ^ 2) = 0 := by simp [ψ, Real.smoothTransition.zero_of_nonpos]
    have hψr₀ : ψ (r₀ ^ 2) = 1 := by
      have hsq : r₀ ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
      have hge1 : 1 ≤ (1 - r₀ ^ 2) / ε := by rw [hsq, sub_sub_cancel, div_self hε_pos.ne']
      exact Real.smoothTransition.one_of_one_le hge1
    rw [intervalIntegral.integral_of_le hr₀_lt_one.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc] at hint_ivl
    linarith
  have hset_eq : ∫ r in Ioi (0 : ℝ), (w r * r) * Φ r = ∫ r in Icc r₀ 1, (w r * r) * Φ r := by
    have hsub : Icc r₀ 1 ⊆ Ioi (0 : ℝ) := fun r hr ↦ hr₀_pos.trans_le hr.1
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ r : ℝ, r ≠ r₀ ∧ r ≠ 1 := by
      refine ae_iff.mpr ?_
      rw [show {r : ℝ | ¬(r ≠ r₀ ∧ r ≠ 1)} = ({r₀} ∪ {1} : Set ℝ) by ext r; simp; tauto]
      exact measure_union_null (measure_singleton r₀) (measure_singleton 1)
    filter_upwards [hae] with r ⟨hrr₀, hr1⟩
    by_cases hr_mem : r ∈ Icc r₀ 1
    · simp [hr_mem, hsub hr_mem]
    · simp only [Set.indicator_of_notMem hr_mem]
      by_cases hr_pos : r ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hr_pos]
        rw [mem_Icc, not_and_or, not_le, not_le] at hr_mem
        rcases hr_mem with hlt | hgt
        · rw [hw_zero_of_lt r (le_of_lt hr_pos) hlt, zero_mul, zero_mul]
        · rw [hw_zero_of_gt r hgt, zero_mul, zero_mul]
      · simp [hr_pos]
  have hint_wr_int : IntegrableOn (fun r ↦ w r * r) (Icc r₀ 1) :=
    (hw_cont.mul continuous_id).continuousOn.integrableOn_Icc
  have hint_wrΦ_int : IntegrableOn (fun r ↦ (w r * r) * Φ r) (Icc r₀ 1) :=
    ((hw_cont.mul continuous_id).mul hΦ_cont).continuousOn.integrableOn_Icc
  have hint_wrΦ1_int : IntegrableOn (fun r ↦ (w r * r) * Φ 1) (Icc r₀ 1) :=
    hint_wr_int.mul_const (Φ 1)
  have hdiff_eq : (∫ r in Icc r₀ 1, (w r * r) * Φ r) - Φ 1 =
      ∫ r in Icc r₀ 1, (w r * r) * (Φ r - Φ 1) := by
    have hconst : ∫ r in Icc r₀ 1, (w r * r) * Φ 1 = Φ 1 := by
      rw [integral_mul_const, hint_unit, one_mul]
    conv_lhs => rhs; rw [← hconst]
    rw [← integral_sub hint_wrΦ_int hint_wrΦ1_int]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
    ring
  have h_one_sub_r₀ : 1 - r₀ ≤ ε := by
    have hsq : r₀ ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
    nlinarith
  have habs_le : |∫ r in Icc r₀ 1, (w r * r) * (Φ r - Φ 1)| ≤ η / 2 := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hint_abs : IntegrableOn (fun r ↦ |(w r * r) * (Φ r - Φ 1)|) (Icc r₀ 1) := by
      have heq : (fun r ↦ |(w r * r) * (Φ r - Φ 1)|) =
          fun r ↦ |(w r * r) * Φ r - (w r * r) * Φ 1| :=
        funext fun _ ↦ by rw [mul_sub]
      rw [heq]
      exact (hint_wrΦ_int.sub hint_wrΦ1_int).abs
    have hmono : ∫ r in Icc r₀ 1, |(w r * r) * (Φ r - Φ 1)| ≤
        ∫ r in Icc r₀ 1, (w r * r) * (η / 2) := by
      refine setIntegral_mono_on hint_abs (hint_wr_int.mul_const (η / 2)) measurableSet_Icc ?_
      intro r hr
      have hwr_nn : 0 ≤ w r * r := mul_nonneg (hw_nonneg r) (hr₀_pos.le.trans hr.1)
      rw [abs_mul, abs_of_nonneg hwr_nn]
      refine mul_le_mul_of_nonneg_left ?_ hwr_nn
      have hdist : dist r 1 < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
        linarith [hr.1]
      exact (hδ hdist).le
    refine hmono.trans_eq ?_
    rw [integral_mul_const, hint_unit, one_mul]
  rw [Real.dist_eq, hpolar, hset_eq, hdiff_eq]
  linarith

private lemma finite_sum_inner_hilbertBasis_le {d : ℕ} (hd : 2 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g)
    {L : ℝ} (hL : 0 ≤ L) (hg_lip : LipschitzWith ⟨L, hL⟩ g)
    (S : Finset (Σ ℓ : ℕ,
      Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) ℓ))))
    (hS : ∀ idx ∈ S, 2 ≤ idx.1) :
    let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    ∑ idx ∈ S,
      ⟪(ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ)
          ⟨fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            g (u : EuclideanSpace ℝ (Fin d)),
            hg_cd.continuous.comp continuous_subtype_val⟩,
        sphericalHarmonicHilbertBasis idx⟫ ^ 2 ≤ L ^ 2 / (2 * (d : ℝ)) := by
  classical
  let E₀ := EuclideanSpace ℝ (Fin d)
  let σ₀ := uniformSphereMeasure E₀
  let μ₀ : Measure (sphere (0 : E₀) 1) := (volume : Measure E₀).toSphere
  have hne_fin : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hpoly : ∀ idx : Σ ℓ : ℕ,
      Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) ℓ)),
      ∃ P ∈ harmonicSubmodule (Fin d) ℝ idx.1,
        (ContinuousMap.toLp 2 σ₀ ℝ) (sphereEval P) =
          @sphericalHarmonicHilbertBasis (Fin d) _ hne_fin idx := by
    intro idx
    have h1 := @sphericalHarmonicHilbertBasis_mem (Fin d) _ hne_fin idx
    rw [mem_sphericalHarmonicLpSubmodule_iff] at h1
    obtain ⟨Y, hY, hY_eq⟩ := h1
    rw [mem_sphericalHarmonicSubmodule_iff] at hY
    obtain ⟨P, hP, rfl⟩ := hY
    exact ⟨P, hP, hY_eq⟩
  choose P hP_mem hP_eq using hpoly
  let gC : C(sphere (0 : E₀) 1, ℝ) :=
    ⟨fun u ↦ g (u : E₀), hg_cd.continuous.comp continuous_subtype_val⟩
  let gLp : Lp ℝ 2 σ₀ := (ContinuousMap.toLp 2 σ₀ ℝ) gC
  let c : (Σ ℓ : ℕ, Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) ℓ))) → ℝ :=
    fun idx ↦ ⟪gLp, @sphericalHarmonicHilbertBasis (Fin d) _ hne_fin idx⟫
  let V : ℝ := μ₀.real univ
  have hV_pos : 0 < V := by
    dsimp [V, μ₀]
    rw [measureReal_def, TauCeti.toSphere_volume_apply_univ, ENNReal.toReal_ofReal (by positivity)]
    refine div_pos (by positivity) (Real.Gamma_pos_of_pos ?_)
    rw [finrank_euclideanSpace_fin]
    positivity
  have h_ball_vol : (volume : Measure E₀).real (ball 0 1) = V / (d : ℝ) := by
    have h := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (E := E₀) (μ := volume) (R := 1)
    rw [finrank_euclideanSpace_fin] at h
    have hint_pow : ∫ s in Ioo (0 : ℝ) 1, s ^ (d - 1) = 1 / (d : ℝ) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow]
      have hd0 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by rw [Nat.cast_sub (by omega)]; ring
      rw [hd0, one_pow, zero_pow (by omega), sub_zero]
    rw [hint_pow] at h
    rw [← h]
    dsimp [V, μ₀]
    ring
  have h_inner_toSphere : ∀ F₁ F₂ : C(sphere (0 : E₀) 1, ℝ),
      ∫ u : sphere (0 : E₀) 1, F₁ u * F₂ u ∂μ₀ =
        V * ⟪(ContinuousMap.toLp 2 σ₀ ℝ) F₁, (ContinuousMap.toLp 2 σ₀ ℝ) F₂⟫ := by
    intro F₁ F₂
    have hL2 : ⟪(ContinuousMap.toLp 2 σ₀ ℝ) F₁, (ContinuousMap.toLp 2 σ₀ ℝ) F₂⟫ =
        ∫ u : sphere (0 : E₀) 1, F₁ u * F₂ u ∂σ₀ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [F₁.coeFn_toAEEqFun σ₀, F₂.coeFn_toAEEqFun σ₀] with u h₁ h₂
      simp [h₁, h₂, mul_comm]
    rw [hL2]
    have hσ₀ : σ₀ = ENNReal.ofReal V⁻¹ • μ₀ := by
      rw [show σ₀ = uniformSphereMeasure E₀ from rfl, uniformSphereMeasure_def]
      congr 1
      rw [ENNReal.ofReal_inv_of_pos hV_pos]
      dsimp [V, μ₀]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (volume : Measure E₀).toSphere _)]
    rw [hσ₀, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hV_pos.le), smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul]
  have h_ineq_eps : ∀ ε : ℝ, 0 < ε →
      0 ≤ (L ^ 2 * (V / (d : ℝ))
        - 2 * ∑ idx ∈ S, c idx * (idx.1 : ℝ) *
            ∫ x : E₀, (-2 * deriv (fun t ↦ Real.smoothTransition ((1 - t) / ε)) (‖x‖ ^ 2)) *
              g x * eval (fun i ↦ x i) (P idx))
        + ∑ idx₁ ∈ S, ∑ idx₂ ∈ S, c idx₁ * c idx₂ * (idx₂.1 : ℝ) *
            ∫ x : E₀, (-2 * deriv (fun t ↦ Real.smoothTransition ((1 - t) / ε)) (‖x‖ ^ 2)) *
              eval (fun i ↦ x i) (P idx₁) * eval (fun i ↦ x i) (P idx₂) := by
    intro ε hε
    let χ : E₀ → ℝ := fun x ↦ Real.smoothTransition ((1 - ‖x‖ ^ 2) / ε)
    have hχ_nn : ∀ x, 0 ≤ χ x := fun _ ↦ Real.smoothTransition.nonneg _
    have hχ_le_one : ∀ x, χ x ≤ 1 := fun _ ↦ Real.smoothTransition.le_one _
    have hχ_cs : HasCompactSupport χ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E₀) 1) ?_
      intro x hx
      rw [mem_closedBall_zero_iff]
      by_contra! hlt
      exact hx (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hε.le))
    let pFun : (Σ ℓ : ℕ, Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) ℓ))) →
        E₀ → ℝ := fun idx x ↦ eval (fun i ↦ x i) (P idx)
    have hp_cd : ∀ idx, ContDiff ℝ (∞ : ℕ∞ω) (pFun idx) := fun idx ↦
      (AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap (P idx)).contDiff
    have hg_cont : Continuous (∇ g) := by
      have hg2 : ContDiff ℝ 2 g := hg_cd.of_le (by simp)
      have hfd : Continuous (fderiv ℝ g) := hg2.continuous_fderiv (by simp)
      have heq : ∇ g = fun x ↦ (InnerProductSpace.toDual ℝ E₀).symm (fderiv ℝ g x) := rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ E₀).symm.continuous.comp hfd
    have hp_grad_cont : ∀ idx, Continuous (∇ (pFun idx)) := fun idx ↦ by
      have hp2 : ContDiff ℝ 2 (pFun idx) := (hp_cd idx).of_le (by simp)
      have hfd : Continuous (fderiv ℝ (pFun idx)) := hp2.continuous_fderiv (by simp)
      have heq : ∇ (pFun idx) =
          fun x ↦ (InnerProductSpace.toDual ℝ E₀).symm (fderiv ℝ (pFun idx) x) := rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ E₀).symm.continuous.comp hfd
    have h_int_nonneg : 0 ≤ ∫ x : E₀,
        χ x * ‖∇ g x - ∑ idx ∈ S, c idx • ∇ (pFun idx) x‖ ^ 2 :=
      integral_nonneg fun x ↦ mul_nonneg (hχ_nn x) (sq_nonneg _)
    have h_expand : (fun x : E₀ ↦
        χ x * ‖∇ g x - ∑ idx ∈ S, c idx • ∇ (pFun idx) x‖ ^ 2) =
        fun x : E₀ ↦
          (χ x * ‖∇ g x‖ ^ 2
            - 2 * ∑ idx ∈ S, c idx * (χ x * ⟪∇ g x, ∇ (pFun idx) x⟫))
            + ∑ idx₁ ∈ S, ∑ idx₂ ∈ S,
                c idx₁ * c idx₂ * (χ x * ⟪∇ (pFun idx₁) x, ∇ (pFun idx₂) x⟫) := by
      ext x
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ idx ∈ S, c idx • ∇ (pFun idx) x),
        inner_sum, sum_inner]
      simp only [inner_sum, real_inner_smul_right, real_inner_smul_left]
      have hs1 : χ x * (2 * ∑ idx ∈ S, c idx * ⟪∇ g x, ∇ (pFun idx) x⟫) =
          2 * ∑ idx ∈ S, c idx * (χ x * ⟪∇ g x, ∇ (pFun idx) x⟫) := by
        rw [← mul_assoc, mul_comm (χ x) 2, mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun idx _ ↦ by ring
      have hs2 : χ x * ∑ idx₁ ∈ S, ∑ idx₂ ∈ S,
            c idx₂ * (c idx₁ * ⟪∇ (pFun idx₁) x, ∇ (pFun idx₂) x⟫) =
          ∑ idx₁ ∈ S, ∑ idx₂ ∈ S,
            c idx₁ * c idx₂ * (χ x * ⟪∇ (pFun idx₁) x, ∇ (pFun idx₂) x⟫) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun idx₂ _ ↦ by ring
      rw [mul_add, mul_sub, hs1, hs2]
    have hχ_cont : Continuous χ :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp
        ((continuous_const.sub (continuous_norm.pow 2)).div_const ε)
    have hint_T1 : Integrable (fun x : E₀ ↦ χ x * ‖∇ g x‖ ^ 2) :=
      (hχ_cont.mul ((hg_cont.norm).pow 2)).integrable_of_hasCompactSupport hχ_cs.mul_right
    have hint_T2_item : ∀ idx, Integrable
        (fun x : E₀ ↦ c idx * (χ x * ⟪∇ g x, ∇ (pFun idx) x⟫)) := fun idx ↦
      ((hχ_cont.mul (hg_cont.inner (hp_grad_cont idx))).integrable_of_hasCompactSupport
        (μ := volume) hχ_cs.mul_right).const_mul (c idx)
    have hint_T3_item : ∀ idx₁ idx₂, Integrable
        (fun x : E₀ ↦ c idx₁ * c idx₂ * (χ x * ⟪∇ (pFun idx₁) x, ∇ (pFun idx₂) x⟫)) :=
      fun idx₁ idx₂ ↦
        ((hχ_cont.mul ((hp_grad_cont idx₁).inner
            (hp_grad_cont idx₂))).integrable_of_hasCompactSupport
          (μ := volume) hχ_cs.mul_right).const_mul (c idx₁ * c idx₂)
    have hint_T2 : Integrable (fun x : E₀ ↦
        2 * ∑ idx ∈ S, c idx * (χ x * ⟪∇ g x, ∇ (pFun idx) x⟫)) :=
      (integrable_sum_finset S fun idx _ ↦ hint_T2_item idx).const_mul 2
    have hint_T3 : Integrable (fun x : E₀ ↦
        ∑ idx₁ ∈ S, ∑ idx₂ ∈ S,
          c idx₁ * c idx₂ * (χ x * ⟪∇ (pFun idx₁) x, ∇ (pFun idx₂) x⟫)) :=
      integrable_sum_finset S fun idx₁ _ ↦ integrable_sum_finset S fun idx₂ _ ↦
        hint_T3_item idx₁ idx₂
    have hint_T12 : Integrable (fun x : E₀ ↦
        χ x * ‖∇ g x‖ ^ 2 - 2 * ∑ idx ∈ S, c idx * (χ x * ⟪∇ g x, ∇ (pFun idx) x⟫)) :=
      hint_T1.sub hint_T2
    rw [h_expand, integral_add hint_T12 hint_T3, integral_sub hint_T1 hint_T2]
      at h_int_nonneg
    have hT1_le : ∫ x : E₀, χ x * ‖∇ g x‖ ^ 2 ≤ L ^ 2 * (V / (d : ℝ)) := by
      have hgrad_le : ∀ x : E₀, ‖∇ g x‖ ≤ L := fun x ↦ by
        have hnorm_eq : ‖∇ g x‖ = ‖fderiv ℝ g x‖ :=
          (InnerProductSpace.toDual ℝ E₀).symm.norm_map (fderiv ℝ g x)
        rw [hnorm_eq]
        refine ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          have hfd : HasFDerivAt g (fderiv ℝ g x) x :=
            ((hg_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable
              one_ne_zero x).hasFDerivAt
          refine le_of_forall_pos_le_add fun η hη ↦ ?_
          obtain ⟨r, hr_pos, hr⟩ :=
            Metric.mem_nhds_iff.mp (hfd.isLittleO.bound (div_pos hη hv_pos))
          set t : ℝ := r / (2 * ‖v‖)
          have ht_pos : 0 < t := div_pos hr_pos (mul_pos two_pos hv_pos)
          have htv : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          have hmem : x + t • v ∈ Metric.ball x r := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, htv]
            have htr : t * ‖v‖ = r / 2 := by dsimp [t]; field_simp
            linarith
          have hlo : ‖g (x + t • v) - g x - fderiv ℝ g x (t • v)‖ ≤ (η / ‖v‖) * (t * ‖v‖) := by
            simpa [add_sub_cancel_left, htv] using hr hmem
          have hlip_t : ‖g (x + t • v) - g x‖ ≤ L * (t * ‖v‖) := by
            rw [← dist_eq_norm]
            exact (hg_lip.dist_le_mul _ _).trans_eq (by
              change L * dist (x + t • v) x = L * (t * ‖v‖)
              rw [dist_eq_norm, add_sub_cancel_left, htv])
          have htri : t * ‖fderiv ℝ g x v‖ ≤
              ‖g (x + t • v) - g x‖ + ‖g (x + t • v) - g x - fderiv ℝ g x (t • v)‖ := by
            have h1 : t * ‖fderiv ℝ g x v‖ = ‖fderiv ℝ g x (t • v)‖ := by
              rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le]
            rw [h1, norm_sub_rev (g (x + t • v) - g x)]
            exact norm_le_insert' _ _
          have hcancel : (η / ‖v‖) * (t * ‖v‖) = t * η := by field_simp [hv_pos.ne']
          exact le_of_mul_le_mul_left (by linarith : t * ‖fderiv ℝ g x v‖ ≤ t * (L * ‖v‖ + η))
            ht_pos
      have hind_le : ∀ x : E₀, χ x * ‖∇ g x‖ ^ 2 ≤
          (ball (0 : E₀) 1).indicator (fun _ ↦ L ^ 2) x := fun x ↦ by
        by_cases hx : x ∈ ball (0 : E₀) 1
        · rw [Set.indicator_of_mem hx]
          have hsq : ‖∇ g x‖ ^ 2 ≤ L ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (∇ g x)]) (hgrad_le x)
          calc χ x * ‖∇ g x‖ ^ 2 ≤ 1 * ‖∇ g x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (hχ_le_one x) (sq_nonneg _)
            _ = ‖∇ g x‖ ^ 2 := one_mul _
            _ ≤ L ^ 2 := hsq
        · rw [Set.indicator_of_notMem hx]
          rw [mem_ball_zero_iff, not_lt] at hx
          have hχ0 : χ x = 0 := Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hε.le)
          simp [hχ0]
      have hint_ind : Integrable ((ball (0 : E₀) 1).indicator (fun _ : E₀ ↦ L ^ 2)) :=
        (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
          measurableSet_ball
      refine (integral_mono hint_T1 hint_ind hind_le).trans_eq ?_
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm,
        h_ball_vol]
    have hT2_eq : ∫ x : E₀,
        2 * ∑ idx ∈ S, c idx * (χ x * ⟪∇ g x, ∇ (pFun idx) x⟫) =
        2 * ∑ idx ∈ S, c idx * (idx.1 : ℝ) *
          ∫ x : E₀, (-2 * deriv (fun t ↦ Real.smoothTransition ((1 - t) / ε)) (‖x‖ ^ 2)) *
            g x * eval (fun i ↦ x i) (P idx) := by
      rw [integral_const_mul, integral_sum_finset S fun idx _ ↦ hint_T2_item idx]
      congr 1
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [integral_const_mul, integral_cutoff_inner_gradient_harmonic (hP_mem idx) hg_cd hε]
      ring
    have hT3_eq : ∫ x : E₀,
        ∑ idx₁ ∈ S, ∑ idx₂ ∈ S,
          c idx₁ * c idx₂ * (χ x * ⟪∇ (pFun idx₁) x, ∇ (pFun idx₂) x⟫) =
        ∑ idx₁ ∈ S, ∑ idx₂ ∈ S, c idx₁ * c idx₂ * (idx₂.1 : ℝ) *
          ∫ x : E₀, (-2 * deriv (fun t ↦ Real.smoothTransition ((1 - t) / ε)) (‖x‖ ^ 2)) *
            eval (fun i ↦ x i) (P idx₁) * eval (fun i ↦ x i) (P idx₂) := by
      rw [integral_sum_finset S fun idx₁ _ ↦ integrable_sum_finset S fun idx₂ _ ↦
        hint_T3_item idx₁ idx₂]
      refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
      rw [integral_sum_finset S fun idx₂ _ ↦ hint_T3_item idx₁ idx₂]
      refine Finset.sum_congr rfl fun idx₂ _ ↦ ?_
      rw [integral_const_mul,
        integral_cutoff_inner_gradient_harmonic (hP_mem idx₂) (hp_cd idx₁) hε]
      ring
    linarith
  have h_lim_T2 : Tendsto
      (fun ε : ℝ ↦ 2 * ∑ idx ∈ S, c idx * (idx.1 : ℝ) *
        ∫ x : E₀, (-2 * deriv (fun t ↦ Real.smoothTransition ((1 - t) / ε)) (‖x‖ ^ 2)) *
          g x * eval (fun i ↦ x i) (P idx))
      (𝓝[>] 0)
      (𝓝 (2 * ∑ idx ∈ S, c idx * (idx.1 : ℝ) * (V * c idx))) := by
    refine tendsto_const_nhds.mul (tendsto_sum_finset S fun idx _ ↦ tendsto_const_nhds.mul ?_)
    have hcont : Continuous (fun x : E₀ ↦ g x * eval (fun i ↦ x i) (P idx)) :=
      hg_cd.continuous.mul
        (((AnalyticOnNhd.eval_continuousLinearMap
          (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap (P idx)).contDiff
          (n := (∞ : ℕ∞ω))).continuous)
    have ht := tendsto_integral_cutoff_deriv_mul hd
      (fun x : E₀ ↦ g x * eval (fun i ↦ x i) (P idx)) hcont
    have heq_fn : (fun ε : ℝ ↦
        ∫ x : E₀, (-2 * deriv (fun t ↦ Real.smoothTransition ((1 - t) / ε)) (‖x‖ ^ 2)) *
          g x * eval (fun i ↦ x i) (P idx)) = fun ε : ℝ ↦
        ∫ x : E₀, (-2 * deriv (fun t ↦ Real.smoothTransition ((1 - t) / ε)) (‖x‖ ^ 2)) *
          (g x * eval (fun i ↦ x i) (P idx)) :=
      funext fun _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have h1 := h_inner_toSphere gC (sphereEval (P idx))
    rw [hP_eq idx] at h1
    have himg : ∫ u : sphere (0 : E₀) 1,
        g (u : E₀) * eval (fun i ↦ (u : E₀) i) (P idx) ∂μ₀ = V * c idx :=
      (integral_congr_ae (ae_of_all _ fun u ↦ by
        rw [MvPolynomial.sphereEval_apply]; rfl)).trans h1
    rwa [heq_fn, ← himg]
  have h_lim_T3 : Tendsto
      (fun ε : ℝ ↦ ∑ idx₁ ∈ S, ∑ idx₂ ∈ S, c idx₁ * c idx₂ * (idx₂.1 : ℝ) *
        ∫ x : E₀, (-2 * deriv (fun t ↦ Real.smoothTransition ((1 - t) / ε)) (‖x‖ ^ 2)) *
          eval (fun i ↦ x i) (P idx₁) * eval (fun i ↦ x i) (P idx₂))
      (𝓝[>] 0)
      (𝓝 (∑ idx₁ ∈ S, ∑ idx₂ ∈ S, c idx₁ * c idx₂ * (idx₂.1 : ℝ) *
        (V * if idx₁ = idx₂ then (1 : ℝ) else 0))) := by
    refine tendsto_sum_finset S fun idx₁ _ ↦ tendsto_sum_finset S fun idx₂ _ ↦
      tendsto_const_nhds.mul ?_
    have hcont : Continuous
        (fun x : E₀ ↦ eval (fun i ↦ x i) (P idx₁) * eval (fun i ↦ x i) (P idx₂)) :=
      (((AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap (P idx₁)).contDiff
        (n := (∞ : ℕ∞ω))).continuous).mul
        (((AnalyticOnNhd.eval_continuousLinearMap
          (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap (P idx₂)).contDiff
          (n := (∞ : ℕ∞ω))).continuous)
    have ht := tendsto_integral_cutoff_deriv_mul hd
      (fun x : E₀ ↦ eval (fun i ↦ x i) (P idx₁) * eval (fun i ↦ x i) (P idx₂)) hcont
    have heq_fn : (fun ε : ℝ ↦
        ∫ x : E₀, (-2 * deriv (fun t ↦ Real.smoothTransition ((1 - t) / ε)) (‖x‖ ^ 2)) *
          eval (fun i ↦ x i) (P idx₁) * eval (fun i ↦ x i) (P idx₂)) = fun ε : ℝ ↦
        ∫ x : E₀, (-2 * deriv (fun t ↦ Real.smoothTransition ((1 - t) / ε)) (‖x‖ ^ 2)) *
          (eval (fun i ↦ x i) (P idx₁) * eval (fun i ↦ x i) (P idx₂)) :=
      funext fun _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have h1 := h_inner_toSphere (sphereEval (P idx₁)) (sphereEval (P idx₂))
    rw [hP_eq idx₁, hP_eq idx₂] at h1
    have horth : ⟪@sphericalHarmonicHilbertBasis (Fin d) _ hne_fin idx₁,
        @sphericalHarmonicHilbertBasis (Fin d) _ hne_fin idx₂⟫ =
        if idx₁ = idx₂ then (1 : ℝ) else 0 := by
      by_cases h12 : idx₁ = idx₂
      · subst h12
        simp [(@sphericalHarmonicHilbertBasis (Fin d) _ hne_fin).orthonormal.1 idx₁]
      · simp [h12, (@sphericalHarmonicHilbertBasis (Fin d) _ hne_fin).orthonormal.2 h12]
    rw [horth] at h1
    have himg : ∫ u : sphere (0 : E₀) 1,
        eval (fun i ↦ (u : E₀) i) (P idx₁) * eval (fun i ↦ (u : E₀) i) (P idx₂) ∂μ₀ =
        V * if idx₁ = idx₂ then (1 : ℝ) else 0 :=
      (integral_congr_ae (ae_of_all _ fun u ↦ by
        rw [MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_apply])).trans h1
    rwa [heq_fn, ← himg]
  have h_lim_full : 0 ≤ L ^ 2 * (V / (d : ℝ))
      - 2 * ∑ idx ∈ S, c idx * (idx.1 : ℝ) * (V * c idx)
      + ∑ idx₁ ∈ S, ∑ idx₂ ∈ S, c idx₁ * c idx₂ * (idx₂.1 : ℝ) *
          (V * if idx₁ = idx₂ then (1 : ℝ) else 0) := by
    have ht_all := (tendsto_const_nhds (x := L ^ 2 * (V / (d : ℝ))).sub h_lim_T2).add h_lim_T3
    refine ge_of_tendsto ht_all ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h_ineq_eps ε (mem_Ioi.mp hε)
  have h_collapse :
      L ^ 2 * (V / (d : ℝ))
        - 2 * ∑ idx ∈ S, c idx * (idx.1 : ℝ) * (V * c idx)
        + ∑ idx₁ ∈ S, ∑ idx₂ ∈ S, c idx₁ * c idx₂ * (idx₂.1 : ℝ) *
            (V * if idx₁ = idx₂ then (1 : ℝ) else 0) =
      V * (L ^ 2 / (d : ℝ) - ∑ idx ∈ S, (idx.1 : ℝ) * c idx ^ 2) := by
    have hdiag : ∀ idx₁ ∈ S,
        ∑ idx₂ ∈ S, c idx₁ * c idx₂ * (idx₂.1 : ℝ) * (V * if idx₁ = idx₂ then (1 : ℝ) else 0) =
          V * ((idx₁.1 : ℝ) * c idx₁ ^ 2) := fun idx₁ hidx₁ ↦ by
      rw [Finset.sum_eq_single idx₁]
      · simp only [↓reduceIte]
        ring
      · intro idx₂ _ hne
        simp [hne.symm]
      · intro hnot
        exact (hnot hidx₁).elim
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
    have h2 : ∑ idx ∈ S, c idx * (idx.1 : ℝ) * (V * c idx) =
        V * ∑ idx ∈ S, (idx.1 : ℝ) * c idx ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      ring
    rw [h2]
    ring
  rw [h_collapse, mul_nonneg_iff_of_pos_left hV_pos] at h_lim_full
  have h_deg : 2 * ∑ idx ∈ S, c idx ^ 2 ≤ L ^ 2 / (d : ℝ) := by
    calc 2 * ∑ idx ∈ S, c idx ^ 2
        = ∑ idx ∈ S, (2 : ℝ) * c idx ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ idx ∈ S, (idx.1 : ℝ) * c idx ^ 2 :=
          Finset.sum_le_sum fun idx hidx ↦ mul_le_mul_of_nonneg_right
            (by exact_mod_cast hS idx hidx) (sq_nonneg _)
      _ ≤ L ^ 2 / (d : ℝ) := by linarith
  have hdiv : L ^ 2 / (d : ℝ) / 2 = L ^ 2 / (2 * (d : ℝ)) := by ring
  linarith

private lemma integral_sq_sphericalHarmonicRem_le_smooth {d : ℕ} (hd : 2 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g)
    {L : ℝ} (hL : 0 ≤ L) (hg_lip : LipschitzWith ⟨L, hL⟩ g) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      sphericalHarmonicRem (EuclideanSpace ℝ (Fin d))
        (fun v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          g (v : EuclideanSpace ℝ (Fin d))) u ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤ L ^ 2 / (2 * (d : ℝ)) := by
  classical
  let E₀ := EuclideanSpace ℝ (Fin d)
  let σ₀ := uniformSphereMeasure E₀
  have hne_fin : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hnontriv : Nontrivial E₀ := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]
    omega)
  let g' : sphere (0 : E₀) 1 → ℝ := fun v ↦ g (v : E₀)
  let gC : C(sphere (0 : E₀) 1, ℝ) := ⟨g', hg_cd.continuous.comp continuous_subtype_val⟩
  let gLp : Lp ℝ 2 σ₀ := (ContinuousMap.toLp 2 σ₀ ℝ) gC
  let h : sphere (0 : E₀) 1 → ℝ := sphericalHarmonicRem E₀ g'
  have hh_cont : Continuous h := by
    have h1 : h = fun u : sphere (0 : E₀) 1 ↦
        g' u - sphericalMean E₀ g' - ⟪sphericalLinearVec E₀ g', (u : E₀)⟫ :=
      funext fun u ↦ sphericalHarmonicRem_def E₀ g' u
    rw [h1]
    exact (gC.continuous.sub continuous_const).sub
      (continuous_const.inner continuous_subtype_val)
  let hC : C(sphere (0 : E₀) 1, ℝ) := ⟨h, hh_cont⟩
  let hLp : Lp ℝ 2 σ₀ := (ContinuousMap.toLp 2 σ₀ ℝ) hC
  have hg'_int : Integrable g' σ₀ :=
    gC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoly : ∀ idx : Σ ℓ : ℕ,
      Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) ℓ)),
      ∃ P ∈ harmonicSubmodule (Fin d) ℝ idx.1,
        (ContinuousMap.toLp 2 σ₀ ℝ) (sphereEval P) =
          @sphericalHarmonicHilbertBasis (Fin d) _ hne_fin idx := by
    intro idx
    have h1 := @sphericalHarmonicHilbertBasis_mem (Fin d) _ hne_fin idx
    rw [mem_sphericalHarmonicLpSubmodule_iff] at h1
    obtain ⟨Y, hY, hY_eq⟩ := h1
    rw [mem_sphericalHarmonicSubmodule_iff] at hY
    obtain ⟨P, hP, rfl⟩ := hY
    exact ⟨P, hP, hY_eq⟩
  choose P hP_mem hP_eq using hpoly
  have h_inner_eq_integral : ∀ F₁ F₂ : C(sphere (0 : E₀) 1, ℝ),
      ⟪(ContinuousMap.toLp 2 σ₀ ℝ) F₁, (ContinuousMap.toLp 2 σ₀ ℝ) F₂⟫ =
        ∫ u : sphere (0 : E₀) 1, F₁ u * F₂ u ∂σ₀ := by
    intro F₁ F₂
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [F₁.coeFn_toAEEqFun σ₀, F₂.coeFn_toAEEqFun σ₀] with u h₁ h₂
    simp [h₁, h₂, mul_comm]
  have h_coeff : ∀ idx : Σ ℓ : ℕ,
      Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) ℓ)),
      ⟪hLp, @sphericalHarmonicHilbertBasis (Fin d) _ hne_fin idx⟫ ^ 2 =
        if 2 ≤ idx.1 then
          ⟪gLp, @sphericalHarmonicHilbertBasis (Fin d) _ hne_fin idx⟫ ^ 2
        else 0 := by
    intro idx
    rw [← hP_eq idx]
    have h_inner_h : ⟪hLp, (ContinuousMap.toLp 2 σ₀ ℝ) (sphereEval (P idx))⟫ =
        ∫ u : sphere (0 : E₀) 1, h u * sphereEval (P idx) u ∂σ₀ :=
      h_inner_eq_integral hC (sphereEval (P idx))
    by_cases h2 : 2 ≤ idx.1
    · simp only [h2, ↓reduceIte]
      have h_inner_g : ⟪gLp, (ContinuousMap.toLp 2 σ₀ ℝ) (sphereEval (P idx))⟫ =
          ∫ u : sphere (0 : E₀) 1, g' u * sphereEval (P idx) u ∂σ₀ :=
        h_inner_eq_integral gC (sphereEval (P idx))
      have h0 : ∫ u : sphere (0 : E₀) 1,
          sphereEval (C (sphericalMean E₀ g') : MvPolynomial (Fin d) ℝ) u *
            sphereEval (P idx) u ∂σ₀ = 0 :=
        integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
          (mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_C (Fin d) _, laplacian_C _⟩)
          (hP_mem idx) (by omega)
      let P_lin : MvPolynomial (Fin d) ℝ :=
        ∑ j : Fin d, C ((sphericalLinearVec E₀ g') j) * X j
      have hP_lin_mem : P_lin ∈ harmonicSubmodule (Fin d) ℝ 1 := by
        have hhom : P_lin.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun j _ ↦ by
          simpa using (isHomogeneous_C (Fin d) ((sphericalLinearVec E₀ g') j)).mul
            (isHomogeneous_X ℝ j)
        exact mem_harmonicSubmodule_iff.mpr ⟨hhom, hhom.laplacian_eq_zero_of_le_one le_rfl⟩
      have h1 : ∫ u : sphere (0 : E₀) 1,
          sphereEval P_lin u * sphereEval (P idx) u ∂σ₀ = 0 :=
        integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
          hP_lin_mem (hP_mem idx) (by omega)
      have hsub_int : ∫ u : sphere (0 : E₀) 1, h u * sphereEval (P idx) u ∂σ₀ =
          ∫ u : sphere (0 : E₀) 1, g' u * sphereEval (P idx) u ∂σ₀ := by
        have hint_a : Integrable
            (fun u : sphere (0 : E₀) 1 ↦ g' u * sphereEval (P idx) u) σ₀ :=
          (gC.continuous.mul (sphereEval (P idx)).continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_b : Integrable (fun u : sphere (0 : E₀) 1 ↦
            sphereEval (C (sphericalMean E₀ g') : MvPolynomial (Fin d) ℝ) u *
              sphereEval (P idx) u) σ₀ :=
          ((sphereEval (C (sphericalMean E₀ g') : MvPolynomial (Fin d) ℝ)).continuous.mul
            (sphereEval (P idx)).continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_c : Integrable
            (fun u : sphere (0 : E₀) 1 ↦ sphereEval P_lin u * sphereEval (P idx) u) σ₀ :=
          ((sphereEval P_lin).continuous.mul
            (sphereEval (P idx)).continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have heq_pt : (fun u : sphere (0 : E₀) 1 ↦ h u * sphereEval (P idx) u) =
            fun u : sphere (0 : E₀) 1 ↦
              g' u * sphereEval (P idx) u
                - sphereEval (C (sphericalMean E₀ g') : MvPolynomial (Fin d) ℝ) u *
                    sphereEval (P idx) u
                - sphereEval P_lin u * sphereEval (P idx) u := by
          ext u
          have hlin_eval : sphereEval P_lin u = ⟪sphericalLinearVec E₀ g', (u : E₀)⟫ := by
            rw [sphereEval_apply, PiLp.inner_apply]
            simp only [P_lin, map_sum, map_mul, eval_C, eval_X, RCLike.inner_apply, conj_trivial]
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          have hconst_eval :
              sphereEval (C (sphericalMean E₀ g') : MvPolynomial (Fin d) ℝ) u =
                sphericalMean E₀ g' := by simp
          dsimp only [h]
          rw [sphericalHarmonicRem_def, hconst_eval, hlin_eval]
          ring
        have hint_ab : Integrable (fun u : sphere (0 : E₀) 1 ↦
            g' u * sphereEval (P idx) u -
              sphereEval (C (sphericalMean E₀ g') : MvPolynomial (Fin d) ℝ) u *
                sphereEval (P idx) u) σ₀ := hint_a.sub hint_b
        rw [heq_pt, integral_sub hint_ab hint_c, integral_sub hint_a hint_b, h0, h1,
          sub_zero, sub_zero]
      rw [h_inner_h, hsub_int, ← h_inner_g]
    · simp only [h2, ↓reduceIte]
      have h_zero : ⟪hLp, (ContinuousMap.toLp 2 σ₀ ℝ) (sphereEval (P idx))⟫ = 0 := by
        rw [h_inner_h]
        have h01_or : idx.1 = 0 ∨ idx.1 = 1 := by omega
        rcases h01_or with h01 | h01
        · have hdeg0 : (P idx).IsHomogeneous 0 := by
            have hh := (mem_harmonicSubmodule_iff.mp (hP_mem idx)).1
            rwa [h01] at hh
          have hP0 : P idx = C (eval 0 (P idx)) := by
            have hc₀ := totalDegree_eq_zero_iff_eq_C.mp
              ((totalDegree_zero_iff_isHomogeneous (Fin d) (R := ℝ)).mpr hdeg0)
            have hev : eval 0 (P idx) = (P idx).coeff 0 := by (conv_lhs => rw [hc₀]); simp
            rwa [hev]
          have heq_const : (fun u : sphere (0 : E₀) 1 ↦ h u * sphereEval (P idx) u) =
              fun u : sphere (0 : E₀) 1 ↦ eval 0 (P idx) * h u := by
            ext u; (conv_lhs => rw [hP0]); simp [mul_comm]
          rw [heq_const, integral_const_mul, integral_sphericalHarmonicRem hg'_int, mul_zero]
        · have hdeg1 : (P idx).IsHomogeneous 1 := by
            have hh := (mem_harmonicSubmodule_iff.mp (hP_mem idx)).1
            rwa [h01] at hh
          let w : E₀ := WithLp.toLp 2 fun j : Fin d ↦ (P idx).coeff (Finsupp.single j 1)
          have hP1 : P idx = ∑ j : Fin d, C (w j) * X j := by
            have hmem1 : ∀ m ∈ (P idx).support, ∃ j : Fin d, m = Finsupp.single j 1 := fun m hm ↦ by
              have hdegm : 1 = ∑ i ∈ m.support, m i := hdeg1.degree_eq_sum_deg_support hm
              obtain ⟨j, hj⟩ := Finset.nonempty_of_ne_empty
                (by rintro he; simp [he] at hdegm : m.support ≠ ∅)
              have hsum := (Finset.add_sum_erase m.support m hj).trans hdegm.symm
              have hmj : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
              have hrest : ∑ i ∈ m.support.erase j, m i = 0 := by omega
              refine ⟨j, Finsupp.ext fun i ↦ ?_⟩
              rcases eq_or_ne i j with rfl | hij
              · rw [Finsupp.single_eq_same]; omega
              · rw [Finsupp.single_eq_of_ne hij]; by_contra hne
                exact hne (Finset.sum_eq_zero_iff.mp hrest i
                  (Finset.mem_erase.mpr ⟨hij, Finsupp.mem_support_iff.mpr hne⟩))
            ext m
            rw [MvPolynomial.coeff_sum]
            classical
            by_cases hmem_dec : ∃ j : Fin d, m = Finsupp.single j 1
            · obtain ⟨j, rfl⟩ := hmem_dec
              rw [Finset.sum_eq_single j]
              · simp only [C_mul_X_eq_monomial, coeff_monomial, ↓reduceIte]; rfl
              · intro j' _ hj'
                rw [C_mul_X_eq_monomial, coeff_monomial]; split_ifs with heq
                · have h1 := DFunLike.congr_fun heq j'
                  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hj'] at h1; omega
                · rfl
              · intro hnot; exact (hnot (Finset.mem_univ j)).elim
            · have h0_lhs : (P idx).coeff m = 0 :=
                notMem_support_iff.mp fun hm ↦ hmem_dec (hmem1 m hm)
              have h0_rhs : ∑ j : Fin d, (C (w j) * X j).coeff m = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by
                  rw [C_mul_X_eq_monomial, coeff_monomial]; split_ifs with heq
                  · exact (hmem_dec ⟨j, heq.symm⟩).elim
                  · rfl
              rw [h0_lhs, h0_rhs]
          have heq_lin : (fun u : sphere (0 : E₀) 1 ↦ h u * sphereEval (P idx) u) =
              fun u : sphere (0 : E₀) 1 ↦ h u * ⟪w, (u : E₀)⟫ := by
            ext u; congr 1
            rw [hP1, sphereEval_apply, PiLp.inner_apply]
            simp only [map_sum, map_mul, eval_C, eval_X, RCLike.inner_apply, conj_trivial]
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          rw [heq_lin, integral_sphericalHarmonicRem_mul_inner hg'_int w]
      rw [h_zero]; norm_num
  have h_finite_le : ∀ S : Finset (Σ ℓ : ℕ,
      Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) ℓ))),
      ∑ idx ∈ S, ⟪hLp, @sphericalHarmonicHilbertBasis (Fin d) _ hne_fin idx⟫ ^ 2 ≤
        L ^ 2 / (2 * (d : ℝ)) := by
    intro S
    simp_rw [h_coeff]
    rw [← Finset.sum_filter]
    simpa only [hne_fin] using finite_sum_inner_hilbertBasis_le hd hg_cd hL hg_lip
      (S.filter (fun idx ↦ 2 ≤ idx.1)) (fun idx hidx ↦ (Finset.mem_filter.mp hidx).2)
  have h_parseval :=
    (@sphericalHarmonicHilbertBasis (Fin d) _ hne_fin).hasSum_inner_mul_inner hLp hLp
  have h_parseval_sq :
      HasSum (fun idx : Σ ℓ : ℕ,
          Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) ℓ)) ↦
          ⟪hLp, @sphericalHarmonicHilbertBasis (Fin d) _ hne_fin idx⟫ ^ 2)
        (∫ u : sphere (0 : E₀) 1, h u ^ 2 ∂σ₀) := by
    have hnorm_sq : ⟪hLp, hLp⟫ = ∫ u : sphere (0 : E₀) 1, h u ^ 2 ∂σ₀ := by
      rw [h_inner_eq_integral hC hC]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [hC, sq])
    rw [← hnorm_sq]
    refine h_parseval.congr_fun fun idx ↦ ?_
    rw [real_inner_comm (@sphericalHarmonicHilbertBasis (Fin d) _ hne_fin idx) hLp, sq]
  exact le_of_tendsto h_parseval_sq (Eventually.of_forall h_finite_le)

private lemma integral_sq_sphericalHarmonicRem_le_euclidean {d : ℕ} (hd : 2 ≤ d)
    {G : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hG : ∀ u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |G u - G v| ≤ L * dist u v) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      sphericalHarmonicRem (EuclideanSpace ℝ (Fin d)) G u ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤ L ^ 2 / (2 * (d : ℝ)) := by
  let E₀ := EuclideanSpace ℝ (Fin d)
  let σ₀ := uniformSphereMeasure E₀
  have hnontriv : Nontrivial E₀ := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]; omega)
  have hG_int : Integrable G σ₀ := integrable_of_dist_le hL hG
  let u₀ : sphere (0 : E₀) 1 := ⟨PiLp.single 2 ⟨0, by omega⟩ 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  set M₀ : ℝ := |G u₀| + 2 * L
  have hM₀_nonneg : 0 ≤ M₀ := add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) hL)
  have hG_bdd : ∀ u : sphere (0 : E₀) 1, |G u| ≤ M₀ := fun u ↦ by
    have hdist : dist u u₀ ≤ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      calc ‖(u : E₀) - (u₀ : E₀)‖ ≤ ‖(u : E₀)‖ + ‖(u₀ : E₀)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere u₀]
        _ = 2 := by norm_num
    calc |G u| = |(G u - G u₀) + G u₀| := by ring_nf
      _ ≤ |G u - G u₀| + |G u₀| := abs_add_le _ _
      _ ≤ L * dist u u₀ + |G u₀| := add_le_add (hG u u₀) le_rfl
      _ ≤ L * 2 + |G u₀| := add_le_add (mul_le_mul_of_nonneg_left hdist hL) le_rfl
      _ = M₀ := by ring
  have h_approx : ∀ ε : ℝ, 0 < ε →
      ∫ u : sphere (0 : E₀) 1, sphericalHarmonicRem E₀ G u ^ 2 ∂σ₀ ≤
        L ^ 2 / (2 * (d : ℝ)) + ε := by
    intro ε hε
    let G_ext : E₀ → ℝ := Function.extend Subtype.val G (fun _ ↦ 0)
    have hG_ext_val : ∀ u : sphere (0 : E₀) 1, G_ext (u : E₀) = G u :=
      fun u ↦ Subtype.val_injective.extend_apply G (fun _ ↦ 0) u
    have hLipOn : LipschitzOnWith ⟨L, hL⟩ G_ext (sphere (0 : E₀) 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Real.dist_eq, hG_ext_val ⟨x, hx⟩, hG_ext_val ⟨y, hy⟩]
      exact hG ⟨x, hx⟩ ⟨y, hy⟩
    have hMemIcc : ∀ x ∈ sphere (0 : E₀) 1, G_ext x ∈ Icc (-M₀) M₀ := fun x hx ↦ by
      rw [hG_ext_val ⟨x, hx⟩]; exact abs_le.mp (hG_bdd ⟨x, hx⟩)
    let c₀ : ℝ :=
      (2 + Real.sqrt d) * (2 * (2 * M₀ + Real.sqrt (3 / 2) * L) + (2 + Real.sqrt d)) + 1
    have hc₀_pos : 0 < c₀ := by positivity
    set η : ℝ := min 1 (ε / c₀)
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε hc₀_pos)
    obtain ⟨g, hg_cd, hg_lip, _, hg_dist⟩ :=
      hLipOn.exists_contDiff_lipschitzWith_mem_Icc_dist_lt (by linarith) hMemIcc hη_pos
    let g' : sphere (0 : E₀) 1 → ℝ := fun u ↦ g (u : E₀)
    have hg'_int : Integrable g' σ₀ := integrable_of_dist_le hL fun u v ↦ by
      rw [← Real.dist_eq]; exact hg_lip.dist_le_mul (u : E₀) (v : E₀)
    have hg'_close : ∀ u : sphere (0 : E₀) 1, |g' u - G u| ≤ η := fun u ↦ by
      have h1 := hg_dist (u : E₀) u.2
      rw [Real.dist_eq, hG_ext_val u] at h1; exact h1.le
    have hrem_close : ∀ u : sphere (0 : E₀) 1,
        |sphericalHarmonicRem E₀ g' u - sphericalHarmonicRem E₀ G u| ≤
          (2 + Real.sqrt d) * η := fun u ↦ by
      have hsub := abs_sphericalHarmonicRem_sub_le hg'_int hG_int hη_pos.le hg'_close u
      rwa [finrank_euclideanSpace_fin] at hsub
    have hG_rem_bdd : ∀ u : sphere (0 : E₀) 1,
        |sphericalHarmonicRem E₀ G u| ≤ 2 * M₀ + Real.sqrt (3 / 2) * L :=
      fun u ↦ abs_sphericalHarmonicRem_le hM₀_nonneg hL hG_bdd hG u
    have hsq_diff : ∀ u : sphere (0 : E₀) 1,
        sphericalHarmonicRem E₀ G u ^ 2 ≤ sphericalHarmonicRem E₀ g' u ^ 2 + ε := fun u ↦ by
      set a := sphericalHarmonicRem E₀ G u
      set b := sphericalHarmonicRem E₀ g' u
      have hab : |b - a| ≤ (2 + Real.sqrt d) * η := hrem_close u
      have ha_le : |a| ≤ 2 * M₀ + Real.sqrt (3 / 2) * L := hG_rem_bdd u
      have hη_le_one : η ≤ 1 := min_le_left _ _
      have hb_le : |b| ≤ (2 * M₀ + Real.sqrt (3 / 2) * L) + (2 + Real.sqrt d) := by
        calc |b| = |(b - a) + a| := by ring_nf
          _ ≤ |b - a| + |a| := abs_add_le _ _
          _ ≤ (2 + Real.sqrt d) * η + (2 * M₀ + Real.sqrt (3 / 2) * L) :=
              add_le_add hab ha_le
          _ ≤ (2 + Real.sqrt d) * 1 + (2 * M₀ + Real.sqrt (3 / 2) * L) :=
              add_le_add (mul_le_mul_of_nonneg_left hη_le_one (by positivity)) le_rfl
          _ = (2 * M₀ + Real.sqrt (3 / 2) * L) + (2 + Real.sqrt d) := by ring
      have hdiff_sq : |a ^ 2 - b ^ 2| ≤ c₀ * η := by
        have hfac : |a ^ 2 - b ^ 2| = |a - b| * |a + b| := by
          rw [← abs_mul]; congr 1; ring
        have h1 : |a - b| ≤ (2 + Real.sqrt d) * η := by rw [abs_sub_comm]; exact hab
        have h2 : |a + b| ≤ 2 * (2 * M₀ + Real.sqrt (3 / 2) * L) + (2 + Real.sqrt d) := by
          calc |a + b| ≤ |a| + |b| := abs_add_le _ _
            _ ≤ (2 * M₀ + Real.sqrt (3 / 2) * L) +
                  ((2 * M₀ + Real.sqrt (3 / 2) * L) + (2 + Real.sqrt d)) := add_le_add ha_le hb_le
            _ = 2 * (2 * M₀ + Real.sqrt (3 / 2) * L) + (2 + Real.sqrt d) := by ring
        have hc₀_ge :
            (2 + Real.sqrt d) * (2 * (2 * M₀ + Real.sqrt (3 / 2) * L) + (2 + Real.sqrt d)) ≤
              c₀ := by dsimp [c₀]; linarith
        calc |a ^ 2 - b ^ 2| = |a - b| * |a + b| := hfac
          _ ≤ ((2 + Real.sqrt d) * η) *
                (2 * (2 * M₀ + Real.sqrt (3 / 2) * L) + (2 + Real.sqrt d)) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = (2 + Real.sqrt d) *
                (2 * (2 * M₀ + Real.sqrt (3 / 2) * L) + (2 + Real.sqrt d)) * η := by ring
          _ ≤ c₀ * η := mul_le_mul_of_nonneg_right hc₀_ge hη_pos.le
      have hc₀η : c₀ * η ≤ ε := by
        calc c₀ * η ≤ c₀ * (ε / c₀) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc₀_pos.le
          _ = ε := mul_div_cancel₀ ε hc₀_pos.ne'
      linarith [le_abs_self (a ^ 2 - b ^ 2)]
    have hcont_rem : ∀ (F : sphere (0 : E₀) 1 → ℝ), Continuous F →
        Integrable (fun u : sphere (0 : E₀) 1 ↦ sphericalHarmonicRem E₀ F u ^ 2) σ₀ :=
      fun F hF ↦ by
        have h1 : (fun u : sphere (0 : E₀) 1 ↦ sphericalHarmonicRem E₀ F u ^ 2) =
            fun u ↦ (F u - sphericalMean E₀ F - ⟪sphericalLinearVec E₀ F, (u : E₀)⟫) ^ 2 :=
          funext fun u ↦ by rw [sphericalHarmonicRem_def]
        rw [h1]
        have hc : Continuous
            (fun u : sphere (0 : E₀) 1 ↦
              (F u - sphericalMean E₀ F - ⟪sphericalLinearVec E₀ F, (u : E₀)⟫) ^ 2) := by
          fun_prop
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_G : Integrable (fun u : sphere (0 : E₀) 1 ↦ sphericalHarmonicRem E₀ G u ^ 2) σ₀ :=
      hcont_rem G (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) hG).continuous
    have hint_g : Integrable (fun u : sphere (0 : E₀) 1 ↦ sphericalHarmonicRem E₀ g' u ^ 2) σ₀ :=
      hcont_rem g' (hg_cd.continuous.comp continuous_subtype_val)
    calc ∫ u : sphere (0 : E₀) 1, sphericalHarmonicRem E₀ G u ^ 2 ∂σ₀
        ≤ ∫ u : sphere (0 : E₀) 1, (sphericalHarmonicRem E₀ g' u ^ 2 + ε) ∂σ₀ :=
          integral_mono hint_G (hint_g.add (integrable_const ε)) hsq_diff
      _ = (∫ u : sphere (0 : E₀) 1, sphericalHarmonicRem E₀ g' u ^ 2 ∂σ₀) + ε := by
          rw [integral_add hint_g (integrable_const ε), integral_const, probReal_univ, one_smul]
      _ ≤ L ^ 2 / (2 * (d : ℝ)) + ε :=
          add_le_add (integral_sq_sphericalHarmonicRem_le_smooth hd hg_cd hL hg_lip) le_rfl
  exact le_of_forall_pos_le_add h_approx

/-- **Spherical Poincaré $L^2$ spectral gap bound**: on any finite-dimensional real inner product
space `E` of dimension `d = Module.finrank ℝ E ≥ 2`, if `F : sphere (0 : E) 1 → ℝ` is `L`-Lipschitz
with `0 ≤ L`, then its higher-harmonic remainder satisfies
`∫ u, sphericalHarmonicRem E F u ^ 2 ∂uniformSphereMeasure E ≤ L ^ 2 / (2 * d)`. -/
theorem integral_sq_sphericalHarmonicRem_le (hd : 2 ≤ Module.finrank ℝ E)
    {F : sphere (0 : E) 1 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ u v : sphere (0 : E) 1, |F u - F v| ≤ L * dist u v) :
    ∫ u : sphere (0 : E) 1, sphericalHarmonicRem E F u ^ 2 ∂uniformSphereMeasure E ≤
      L ^ 2 / (2 * (Module.finrank ℝ E : ℝ)) := by
  set d : ℕ := Module.finrank ℝ E
  let E₀ := EuclideanSpace ℝ (Fin d)
  let e : E ≃ₗᵢ[ℝ] E₀ := ((stdOrthonormalBasis ℝ E).reindex (finCongr (by simp [d]))).repr
  let φ : sphere (0 : E) 1 → sphere (0 : E₀) 1 :=
    Subtype.map e (fun x hx ↦ by simpa using hx)
  let ψ : sphere (0 : E₀) 1 → sphere (0 : E) 1 :=
    Subtype.map e.symm (fun x hx ↦ by simpa using hx)
  have hψφ : ∀ u : sphere (0 : E) 1, ψ (φ u) = u := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
  have hφ_meas : Measurable φ := e.continuous.measurable.subtype_map _
  have hψ_meas : Measurable ψ := e.symm.continuous.measurable.subtype_map _
  have hmap_φ : (uniformSphereMeasure E).map φ = uniformSphereMeasure E₀ :=
    e.map_uniformSphereMeasure
  have hmap_ψ : (uniformSphereMeasure E₀).map ψ = uniformSphereMeasure E :=
    e.symm.map_uniformSphereMeasure
  let G : sphere (0 : E₀) 1 → ℝ := fun w ↦ F (ψ w)
  have hG_lip : ∀ w₁ w₂ : sphere (0 : E₀) 1, |G w₁ - G w₂| ≤ L * dist w₁ w₂ := fun w₁ w₂ ↦ by
    refine (hF (ψ w₁) (ψ w₂)).trans_eq ?_
    congr 1
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖e.symm w₁.1 - e.symm w₂.1‖ = ‖w₁.1 - w₂.1‖
    rw [← e.symm.map_sub, e.symm.norm_map]
  have hF_int : Integrable F (uniformSphereMeasure E) := integrable_of_dist_le hL hF
  have hmean_eq : sphericalMean E F = sphericalMean E₀ G := by
    rw [sphericalMean_def, sphericalMean_def, ← hmap_ψ]
    have hint : Integrable F ((uniformSphereMeasure E₀).map ψ) := by rw [hmap_ψ]; exact hF_int
    rw [integral_map hψ_meas.aemeasurable hint.aestronglyMeasurable]
  have hlin_eq : e (sphericalLinearVec E F) = sphericalLinearVec E₀ G := by
    rw [sphericalLinearVec_def, sphericalLinearVec_def, finrank_euclideanSpace_fin, map_smul]
    congr 1
    have hFu_int : Integrable (fun u : sphere (0 : E) 1 ↦ F u • (u : E))
        (uniformSphereMeasure E) := integrable_smul_coe hF_int
    have hint_map : Integrable (fun u : sphere (0 : E) 1 ↦ F u • (u : E))
        ((uniformSphereMeasure E₀).map ψ) := by rw [hmap_ψ]; exact hFu_int
    have hcomm : e (∫ u : sphere (0 : E) 1, F u • (u : E) ∂uniformSphereMeasure E) =
        ∫ u : sphere (0 : E) 1, e (F u • (u : E)) ∂uniformSphereMeasure E :=
      (e.toLinearIsometry.integral_comp_comm (fun u : sphere (0 : E) 1 ↦ F u • (u : E))).symm
    have haesm : AEStronglyMeasurable (fun u : sphere (0 : E) 1 ↦ e (F u • (u : E)))
        ((uniformSphereMeasure E₀).map ψ) :=
      e.continuous.comp_aestronglyMeasurable hint_map.aestronglyMeasurable
    rw [hcomm, ← hmap_ψ, integral_map hψ_meas.aemeasurable haesm]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp [G, ψ]
  have hrem_eq : ∀ u : sphere (0 : E) 1,
      sphericalHarmonicRem E F u = sphericalHarmonicRem E₀ G (φ u) := fun u ↦ by
    rw [sphericalHarmonicRem_def, sphericalHarmonicRem_def, hmean_eq, ← hlin_eq]
    have hFu : G (φ u) = F u := by simp [G, hψφ u]
    have hinner : ⟪e (sphericalLinearVec E F), (φ u : E₀)⟫ = ⟪sphericalLinearVec E F, (u : E)⟫ := by
      change ⟪e (sphericalLinearVec E F), e (u : E)⟫ = ⟪sphericalLinearVec E F, (u : E)⟫
      exact e.inner_map_map _ _
    rw [hFu, hinner]
  have hint_sq_eq :
      ∫ u : sphere (0 : E) 1, sphericalHarmonicRem E F u ^ 2 ∂uniformSphereMeasure E =
        ∫ w : sphere (0 : E₀) 1, sphericalHarmonicRem E₀ G w ^ 2 ∂uniformSphereMeasure E₀ := by
    have hcont : Continuous (fun w : sphere (0 : E₀) 1 ↦ sphericalHarmonicRem E₀ G w ^ 2) := by
      have h1 : (fun w : sphere (0 : E₀) 1 ↦ sphericalHarmonicRem E₀ G w ^ 2) =
          fun w ↦ (G w - sphericalMean E₀ G - ⟪sphericalLinearVec E₀ G, (w : E₀)⟫) ^ 2 :=
        funext fun w ↦ by rw [sphericalHarmonicRem_def]
      have hG_cont : Continuous G :=
        (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) hG_lip).continuous
      rw [h1]; fun_prop
    have hint : Integrable (fun w : sphere (0 : E₀) 1 ↦ sphericalHarmonicRem E₀ G w ^ 2)
        ((uniformSphereMeasure E).map φ) := by
      rw [hmap_φ]
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 := (integral_map hφ_meas.aemeasurable hint.aestronglyMeasurable).symm
    rw [hmap_φ] at h1
    change ∫ u : sphere (0 : E) 1, sphericalHarmonicRem E F u ^ 2 ∂uniformSphereMeasure E =
        ∫ w : sphere (0 : E₀) 1, sphericalHarmonicRem E₀ G w ^ 2 ∂uniformSphereMeasure E₀
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [hrem_eq u])
  rw [hint_sq_eq]
  exact integral_sq_sphericalHarmonicRem_le_euclidean hd hL hG_lip

end Poincare

end SpectralGap

end InnerProductGeometry

end
