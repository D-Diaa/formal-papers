module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt

import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.AronsonLower
import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.AronsonUpper

/-!
# Assembly of Two-Sided Whole-Space Aronson Heat-Kernel Bounds

Combines the whole-space Aronson upper bound (`ProbabilityTheory.exists_wholeSpace_aronson_upper`)
and lower bound (`ProbabilityTheory.exists_wholeSpace_aronson_lower`) across all tempering regimes
$\beta \in [0, \infty]$ into the complete two-sided Aronson profile sandwich with Borel
measurability of the time slices $t \mapsto p(t, x, y)$.

## Main declaration

* `ProbabilityTheory.exists_wholeSpace_aronson_sandwich`: full two-sided whole-space Aronson
  comparison bounds for every `IsJumpHuntHeatKernel β α ψ κ p pD`.
-/

@[expose] public section

open MeasureTheory Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Complete two-sided whole-space Aronson heat-kernel comparison sandwich for every Euclidean
symmetric pure-jump Hunt heat-kernel system `IsJumpHuntHeatKernel β α ψ κ p pD`, combining the
whole-space upper and lower bounds across all tempering regimes $\beta \in [0, \infty]$ and all
positive time thresholds $T > 0$. -/
theorem exists_wholeSpace_aronson_sandwich {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ γ ≥ 1, ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
      (∀ x y : EuclideanSpace ℝ (Fin d), Measurable fun t : ℝ ↦ p t x y) ∧
      (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        c⁻¹ * stableLikeSmallTimeProfile β d α C₁ γ T t ‖x - y‖ ≤ p t x y ∧
          p t x y ≤ c * stableLikeSmallTimeProfile β d α C₁⁻¹ γ⁻¹ T t ‖x - y‖) ∧
      (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        c⁻¹ * stableLikeLargeTimeProfile β d α C₁ T t ‖x - y‖ ≤ p t x y ∧
          p t x y ≤ c * stableLikeLargeTimeProfile β d α C₁⁻¹ T t ‖x - y‖) := by
  obtain ⟨γ_up, hγ_up, hup⟩ := exists_wholeSpace_aronson_upper hsys
  obtain ⟨γ_lo, hγ_lo, hlo⟩ := exists_wholeSpace_aronson_lower hsys
  let γ : ℝ := max γ_up γ_lo
  have hγ1 : 1 ≤ γ := hγ_up.trans (le_max_left _ _)
  have hγ_inv : γ⁻¹ ≤ γ_up⁻¹ :=
    (inv_le_inv₀ (zero_lt_one.trans_le hγ1) (zero_lt_one.trans_le hγ_up)).mpr (le_max_left _ _)
  have hmeas : ∀ x y : EuclideanSpace ℝ (Fin d), Measurable fun t : ℝ ↦ p t x y := fun x y ↦
    hsys.killedFamily.isSymmetricSubMarkovDensity_ambient.measurable.comp
      (measurable_id.prodMk (measurable_const (a := (x, y))))
  refine ⟨γ, hγ1, fun T hT ↦ ?_⟩
  obtain ⟨C₁_up, hC₁_up, c_up, hc_up, hsm_up, hlg_up⟩ := hup T hT
  obtain ⟨C₁_lo, hC₁_lo, c_lo, hc_lo, hsm_lo, hlg_lo⟩ := hlo T hT
  let C₁ : ℝ := max C₁_up C₁_lo
  have hC₁ : 1 ≤ C₁ := hC₁_up.trans (le_max_left _ _)
  have hC₁_inv : C₁⁻¹ ≤ C₁_up⁻¹ :=
    (inv_le_inv₀ (zero_lt_one.trans_le hC₁) (zero_lt_one.trans_le hC₁_up)).mpr (le_max_left _ _)
  let c : ℝ := max c_up c_lo
  have hc1 : 1 ≤ c := hc_up.trans (le_max_left _ _)
  have hc_inv : c⁻¹ ≤ c_lo⁻¹ :=
    (inv_le_inv₀ (zero_lt_one.trans_le hc1) (zero_lt_one.trans_le hc_lo)).mpr (le_max_right _ _)
  refine ⟨C₁, hC₁, c, hc1, hmeas, ?_, ?_⟩
  · intro t ht x y
    refine ⟨?_, ?_⟩
    · have hanti := stableLikeSmallTimeProfile_anti_param β d α (le_max_right C₁_up C₁_lo)
        (le_max_right γ_up γ_lo) ht.1 ht.2 ‖x - y‖
      calc c⁻¹ * stableLikeSmallTimeProfile β d α C₁ γ T t ‖x - y‖
          ≤ c_lo⁻¹ * stableLikeSmallTimeProfile β d α C₁_lo γ_lo T t ‖x - y‖ :=
            mul_le_mul hc_inv hanti (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
              (inv_nonneg.mpr (zero_le_one.trans hc_lo))
        _ ≤ p t x y := hsm_lo t ht x y
    · have hanti := stableLikeSmallTimeProfile_anti_param β d α hC₁_inv hγ_inv ht.1 ht.2 ‖x - y‖
      calc p t x y
          ≤ c_up * stableLikeSmallTimeProfile β d α C₁_up⁻¹ γ_up⁻¹ T t ‖x - y‖ := hsm_up t ht x y
        _ ≤ c * stableLikeSmallTimeProfile β d α C₁⁻¹ γ⁻¹ T t ‖x - y‖ :=
            mul_le_mul (le_max_left _ _) hanti (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
              (zero_le_one.trans hc1)
  · intro t ht x y
    refine ⟨?_, ?_⟩
    · have hanti := stableLikeLargeTimeProfile_anti_param β d α (le_max_right C₁_up C₁_lo)
        T t ‖x - y‖
      calc c⁻¹ * stableLikeLargeTimeProfile β d α C₁ T t ‖x - y‖
          ≤ c_lo⁻¹ * stableLikeLargeTimeProfile β d α C₁_lo T t ‖x - y‖ :=
            mul_le_mul hc_inv hanti (stableLikeLargeTimeProfile_nonneg _ _ _ _ _ _ _)
              (inv_nonneg.mpr (zero_le_one.trans hc_lo))
        _ ≤ p t x y := hlg_lo t ht x y
    · have hanti := stableLikeLargeTimeProfile_anti_param β d α hC₁_inv T t ‖x - y‖
      calc p t x y
          ≤ c_up * stableLikeLargeTimeProfile β d α C₁_up⁻¹ T t ‖x - y‖ := hlg_up t ht x y
        _ ≤ c * stableLikeLargeTimeProfile β d α C₁⁻¹ T t ‖x - y‖ :=
            mul_le_mul (le_max_left _ _) hanti (stableLikeLargeTimeProfile_nonneg _ _ _ _ _ _ _)
              (zero_le_one.trans hc1)

end ProbabilityTheory
