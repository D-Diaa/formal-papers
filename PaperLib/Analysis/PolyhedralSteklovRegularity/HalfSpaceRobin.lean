/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.DgjkHalfTrace
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Instances.Matrix

/-!
# Half-Space Robin $H^2$ Regularity

This module proves global $W^{2,2}$ regularity up to the flat boundary of an open half-space for
divergence-form uniformly elliptic equations with variable Lipschitz Robin boundary conditions
and $W^{2,2}$ boundary forcing, via tangential Nirenberg difference quotients and the
multiplicative trace inequality.

## Main declarations

* `TauCeti.integral_mul_zero_lp_eq_zero`: integrating any function against the zero `L²(E)` trace
  gives zero.
* `TauCeti.exists_w22_of_halfSpaceD_robin`: half-space Robin $H^2$ regularity with $W^{2,2}$
  boundary forcing.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace TauCeti

/-! ### Half-space Robin $H^2$ regularity -/

section HalfSpaceRobinRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrating any function against the zero `L²(E)` trace gives `0`. -/
theorem integral_mul_zero_lp_eq_zero (g : E → ℝ) :
    ∫ y : E, g y * (0 : Lp ℝ 2 (volume : Measure E)) y = 0 := by
  calc ∫ y : E, g y * (0 : Lp ℝ 2 (volume : Measure E)) y
      = ∫ _ : E, (0 : ℝ) := integral_congr_ae <|
          (Lp.coeFn_zero ℝ 2 (volume : Measure E)).mono fun y hy ↦ by
            dsimp only
            rw [hy, Pi.zero_apply, mul_zero]
    _ = 0 := integral_zero _ _

/-- Uniform `H¹(halfSpaceD)` difference-quotient norm bound for a `W^{2,2}(halfSpaceD)`
function. -/
private theorem norm_differenceQuotient_halfSpaceD_of_w22
    {w : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))} (hw : w 0 = 0)
    (g : Wkp volume (halfSpaceD (E := E)) 2 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖W1p.differenceQuotient le_rfl w t (mapsTo_add_tangential_halfSpaceD hw t)
        (Wkp.firstOrder 1 g)‖ ≤ C := by
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ
  choose D hD using fun j : Fin (finrank ℝ E + 1) ↦
    Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq g (b j)
  have hDj_ae : ∀ j, (W1p.value (D j) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E))]
      fun x ↦ ⟪W1p.gradient (Wkp.firstOrder 1 g) x, b j⟫_ℝ := fun j ↦ by
    have h1 := ((W1p.hasWeakFDerivOn (Wkp.firstOrder 1 g)).hasWeakLineDerivOn (b j))
    have h2 : HasWeakLineDerivOn volume (halfSpaceD (E := E))
        (W1p.value (Wkp.firstOrder 1 g)) (W1p.value (D j)) (b j) := by
      simpa only [Wkp.value_firstOrder 1 g] using (hD j).1
    exact (h2.ae_eq h1).mono fun x hx ↦ by simpa only [innerSL_apply_apply] using hx
  let C_grad : ℝ := ∑ j : Fin (finrank ℝ E + 1), 2 * ‖w‖ * ‖W1p.gradient (D j)‖
  refine ⟨2 * ‖w‖ * ‖W1p.gradient (Wkp.firstOrder 1 g)‖ + C_grad,
    by positivity, fun t ↦ ?_⟩
  have hmaps := mapsTo_add_tangential_halfSpaceD (E := E) hw t
  set q := W1p.differenceQuotient le_rfl w t hmaps (Wkp.firstOrder 1 g)
  have hval := norm_value_differenceQuotient_halfSpaceD_le hw t hmaps (Wkp.firstOrder 1 g)
  have hgrad : ‖W1p.gradient q‖ ≤ C_grad := by
    have hcomp : ∀ j : Fin (finrank ℝ E + 1),
        eLpNorm (fun x ↦ ⟪W1p.gradient q x, b j⟫_ℝ) 2 (volume.restrict (halfSpaceD (E := E))) ≤
          ENNReal.ofReal (2 * ‖w‖ * ‖W1p.gradient (D j)‖) := by
      intro j
      have hmp : MeasurePreserving (· + t • w)
          (volume.restrict (halfSpaceD (E := E))) (volume.restrict (halfSpaceD (E := E))) := by
        have heq : (halfSpaceD (E := E) : Set _) = (· + t • w) ⁻¹' halfSpaceD (E := E) := by
          ext x; simp [mem_halfSpaceD, hw]
        simpa only [← heq] using (measurePreserving_add_right volume (t • w)).restrict_preimage
          (halfSpaceD (E := E)).isOpen.measurableSet
      have hae : (fun x ↦ ⟪W1p.gradient q x, b j⟫_ℝ) =ᵐ[volume.restrict (halfSpaceD (E := E))]
          W1p.value (W1p.differenceQuotient le_rfl w t hmaps (D j)) := by
        filter_upwards [W1p.gradient_differenceQuotient_ae le_rfl w t hmaps (Wkp.firstOrder 1 g),
          W1p.value_differenceQuotient_ae le_rfl w t hmaps (D j),
          hDj_ae j, hmp.quasiMeasurePreserving.ae_eq_comp (hDj_ae j)] with x h1 h2 h3 h4
        simp only [Function.comp_apply] at h4
        rw [h1, h2, h3, h4, inner_smul_left, inner_sub_left]
        simp [mul_sub]
      rw [eLpNorm_congr_ae hae, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal
        (norm_value_differenceQuotient_halfSpaceD_le hw t hmaps (D j))
    have hsum_bound : eLpNorm (W1p.gradient q) 2 (volume.restrict (halfSpaceD (E := E))) ≤
        ENNReal.ofReal C_grad := by
      have hpw : ∀ x, ‖W1p.gradient q x‖ ≤
          ∑ j : Fin (finrank ℝ E + 1), |⟪W1p.gradient q x, b j⟫_ℝ| := by
        intro x
        conv_lhs => rw [← b.sum_repr' (W1p.gradient q x)]
        calc ‖∑ j, ⟪b j, W1p.gradient q x⟫_ℝ • b j‖
            ≤ ∑ j, ‖⟪b j, W1p.gradient q x⟫_ℝ • b j‖ := norm_sum_le _ _
          _ = ∑ j, |⟪W1p.gradient q x, b j⟫_ℝ| := Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 j, mul_one, real_inner_comm]
      have hsum_fn : (fun x ↦ ∑ j : Fin (finrank ℝ E + 1), |⟪W1p.gradient q x, b j⟫_ℝ|) =
          ∑ j : Fin (finrank ℝ E + 1), fun x ↦ |⟪W1p.gradient q x, b j⟫_ℝ| := by
        funext x; simp
      calc eLpNorm (W1p.gradient q) 2 (volume.restrict (halfSpaceD (E := E)))
          ≤ eLpNorm (fun x ↦ ∑ j : Fin (finrank ℝ E + 1), |⟪W1p.gradient q x, b j⟫_ℝ|) 2
              (volume.restrict (halfSpaceD (E := E))) :=
            eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
              exact hpw x)
        _ ≤ ∑ j : Fin (finrank ℝ E + 1),
              eLpNorm (fun x ↦ |⟪W1p.gradient q x, b j⟫_ℝ|) 2
                (volume.restrict (halfSpaceD (E := E))) := by
            rw [hsum_fn]
            exact eLpNorm_sum_le one_le_two
        _ = ∑ j : Fin (finrank ℝ E + 1),
              eLpNorm (fun x ↦ ⟪W1p.gradient q x, b j⟫_ℝ) 2
                (volume.restrict (halfSpaceD (E := E))) :=
            Finset.sum_congr rfl fun j _ ↦ eLpNorm_congr_norm_ae
              (continuous_abs.comp_aestronglyMeasurable
                ((Lp.aestronglyMeasurable (W1p.gradient q)).inner_const))
              ((Lp.aestronglyMeasurable (W1p.gradient q)).inner_const)
              (.of_forall fun x ↦ by simp [Real.norm_eq_abs])
        _ ≤ ∑ j : Fin (finrank ℝ E + 1), ENNReal.ofReal (2 * ‖w‖ * ‖W1p.gradient (D j)‖) :=
            Finset.sum_le_sum fun j _ ↦ hcomp j
        _ = ENNReal.ofReal C_grad :=
            (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity).symm
    rw [Lp.norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_bound).trans_eq
      (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hnorm_le : ‖q‖ ≤ ‖W1p.value q‖ + ‖W1p.gradient q‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    nlinarith [norm_nonneg (W1p.value q), norm_nonneg (W1p.gradient q)]
  linarith

/-- Discrete tangential integration by parts on `E` for bounded Lipschitz weights. -/
private theorem discrete_ibp_boundary {β : E → ℝ} {Mβ Lβ : ℝ} (hLβ : 0 ≤ Lβ)
    (hβ_meas : AEStronglyMeasurable β volume)
    (hβ_bd : ∀ y, |β y| ≤ Mβ) (hβ_lip : ∀ y₁ y₂, |β y₁ - β y₂| ≤ Lβ * ‖y₁ - y₂‖)
    (U G : Lp ℝ 2 (volume : Measure E)) (τ : E) {t : ℝ} (ht : t ≠ 0)
    (hG : (G : E → ℝ) =ᵐ[volume] fun y ↦ t⁻¹ * (U (y + t • τ) - U y)) :
    |-∫ y : E, β y * U y * ((-t)⁻¹ * (G (y + (-t) • τ) - G y))| ≤
      Mβ * ‖G‖ ^ 2 + Lβ * ‖τ‖ * ‖U‖ * ‖G‖ := by
  have hmp : MeasurePreserving (· + t • τ) (volume : Measure E) volume :=
    measurePreserving_add_right volume (t • τ)
  have hmp_neg : MeasurePreserving (· + (-t) • τ) (volume : Measure E) volume :=
    measurePreserving_add_right volume ((-t) • τ)
  have hβU : MemLp (fun y ↦ β y * U y) 2 (volume : Measure E) :=
    (memLp_top_of_bound hβ_meas Mβ (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hβ_bd y)).mul (Lp.memLp U)
  have hG_shift : MemLp (fun y ↦ G (y + (-t) • τ)) 2 (volume : Measure E) :=
    (Lp.memLp G).comp_measurePreserving hmp_neg
  have hI1 : Integrable (fun y ↦ β y * U y * G (y + (-t) • τ)) volume :=
    hβU.integrable_mul hG_shift
  have hI2 : Integrable (fun y ↦ β y * U y * G y) volume :=
    hβU.integrable_mul (Lp.memLp G)
  have hshift_eq : ∫ y : E, β y * U y * G (y + (-t) • τ) =
      ∫ y : E, β (y + t • τ) * U (y + t • τ) * G y := by
    rw [← hmp.integral_comp (Homeomorph.addRight (t • τ)).measurableEmbedding
      (fun y ↦ β y * U y * G (y + (-t) • τ))]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hadd : y + t • τ + (-t) • τ = y := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    dsimp only
    rw [hadd]
  have hI1' : Integrable (fun y ↦ β (y + t • τ) * U (y + t • τ) * G y) volume :=
    (hβU.comp_measurePreserving hmp).integrable_mul (Lp.memLp G)
  have hrewrite : -∫ y : E, β y * U y * ((-t)⁻¹ * (G (y + (-t) • τ) - G y)) =
      ∫ y : E, (β (y + t • τ) * (G y) ^ 2 +
        (t⁻¹ * (β (y + t • τ) - β y)) * U y * G y) := by
    have hstep : ∫ y : E, β y * U y * ((-t)⁻¹ * (G (y + (-t) • τ) - G y)) =
        (-t)⁻¹ * ((∫ y : E, β y * U y * G (y + (-t) • τ)) -
          ∫ y : E, β y * U y * G y) := by
      rw [← integral_sub hI1 hI2, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ by ring)
    rw [hstep, inv_neg, neg_mul, neg_neg, hshift_eq, ← integral_sub hI1' hI2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hG] with y hy
    have halg : t⁻¹ * (β (y + t • τ) * U (y + t • τ) * G y - β y * U y * G y) =
        β (y + t • τ) * (t⁻¹ * (U (y + t • τ) - U y)) * G y +
          (t⁻¹ * (β (y + t • τ) - β y)) * U y * G y := by ring
    rw [halg, ← hy]
    ring
  rw [hrewrite]
  have hβG : MemLp (fun y ↦ β (y + t • τ) * G y) 2 (volume : Measure E) :=
    (memLp_top_of_bound (hβ_meas.comp_measurePreserving hmp) Mβ (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hβ_bd _)).mul (Lp.memLp G)
  have hI_a : Integrable (fun y ↦ β (y + t • τ) * (G y) ^ 2) volume :=
    (hβG.integrable_mul (Lp.memLp G)).congr
      (.of_forall fun y ↦ by simp only [Pi.mul_apply]; ring)
  have hI_b : Integrable (fun y ↦ (t⁻¹ * (β (y + t • τ) - β y)) * U y * G y) volume := by
    have hmem : MemLp (fun y ↦ t⁻¹ * (β (y + t • τ) - β y)) ⊤ volume :=
      memLp_top_of_bound
        (((hβ_meas.comp_measurePreserving hmp).sub hβ_meas).const_mul t⁻¹)
        (Lβ * ‖τ‖) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_inv]
          have hlip := hβ_lip (y + t • τ) y
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
          calc |t|⁻¹ * |β (y + t • τ) - β y|
              ≤ |t|⁻¹ * (Lβ * (|t| * ‖τ‖)) := by gcongr
            _ = Lβ * ‖τ‖ := by field_simp [abs_ne_zero.2 ht])
    exact ((hmem.mul (Lp.memLp U) : MemLp _ 2 volume).integrable_mul (Lp.memLp G))
  rw [integral_add hI_a hI_b]
  have hbd_a : |∫ y : E, β (y + t • τ) * (G y) ^ 2| ≤ Mβ * ‖G‖ ^ 2 := by
    have hnormG : ∫ y : E, (G y) ^ 2 = ‖G‖ ^ 2 := by
      have h2 := Lp.integral_norm_rpow_eq_norm_rpow (f := G) (by norm_num) ENNReal.ofNat_ne_top
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h2
    calc |∫ y : E, β (y + t • τ) * (G y) ^ 2|
        ≤ ∫ y : E, |β (y + t • τ) * (G y) ^ 2| := abs_integral_le_integral_abs
      _ ≤ ∫ y : E, Mβ * (G y) ^ 2 :=
          integral_mono hI_a.abs ((Lp.memLp G).integrable_sq.const_mul Mβ) fun y ↦ by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (G y))]
            exact mul_le_mul_of_nonneg_right (hβ_bd _) (sq_nonneg _)
      _ = Mβ * ‖G‖ ^ 2 := by rw [integral_const_mul, hnormG]
  have hbd_b : |∫ y : E, (t⁻¹ * (β (y + t • τ) - β y)) * U y * G y| ≤
      Lβ * ‖τ‖ * ‖U‖ * ‖G‖ := by
    have hcs : ∫ y : E, |U y| * |G y| ≤ ‖U‖ * ‖G‖ := by
      set Ua : Lp ℝ 2 (volume : Measure E) := (Lp.memLp U).norm.toLp (fun y ↦ ‖U y‖)
      set Ga : Lp ℝ 2 (volume : Measure E) := (Lp.memLp G).norm.toLp (fun y ↦ ‖G y‖)
      have h1 := abs_real_inner_le_norm Ua Ga
      have hL : ⟪Ua, Ga⟫_ℝ = ∫ y : E, |U y| * |G y| := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp U).norm.coeFn_toLp, (Lp.memLp G).norm.coeFn_toLp] with y hU hG
        rw [hU, hG]
        simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
        exact mul_comm _ _
      have hUa : ‖Ua‖ = ‖U‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp U).norm.coeFn_toLp]
        congr 1
        exact eLpNorm_norm (U : E → ℝ) (Lp.aestronglyMeasurable U)
      have hGa : ‖Ga‖ = ‖G‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp G).norm.coeFn_toLp]
        congr 1
        exact eLpNorm_norm (G : E → ℝ) (Lp.aestronglyMeasurable G)
      have hnonneg : 0 ≤ ∫ y : E, |U y| * |G y| :=
        integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [hL, abs_of_nonneg hnonneg, hUa, hGa] at h1
      exact h1
    calc |∫ y : E, (t⁻¹ * (β (y + t • τ) - β y)) * U y * G y|
        ≤ ∫ y : E, |(t⁻¹ * (β (y + t • τ) - β y)) * U y * G y| := abs_integral_le_integral_abs
      _ ≤ ∫ y : E, (Lβ * ‖τ‖) * (|U y| * |G y|) := by
          refine integral_mono hI_b.abs
            (((Lp.memLp U).norm.integrable_mul (Lp.memLp G).norm).const_mul (Lβ * ‖τ‖))
            fun y ↦ ?_
          rw [abs_mul, abs_mul, abs_mul, abs_inv]
          have hlip := hβ_lip (y + t • τ) y
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
          have hcoef : |t|⁻¹ * |β (y + t • τ) - β y| ≤ Lβ * ‖τ‖ := by
            calc |t|⁻¹ * |β (y + t • τ) - β y|
                ≤ |t|⁻¹ * (Lβ * (|t| * ‖τ‖)) := by gcongr
              _ = Lβ * ‖τ‖ := by field_simp [abs_ne_zero.2 ht]
          calc |t|⁻¹ * |β (y + t • τ) - β y| * |U y| * |G y|
              = (|t|⁻¹ * |β (y + t • τ) - β y|) * (|U y| * |G y|) := by ring
            _ ≤ (Lβ * ‖τ‖) * (|U y| * |G y|) :=
                mul_le_mul_of_nonneg_right hcoef (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (Lβ * ‖τ‖) * ∫ y : E, |U y| * |G y| := integral_const_mul _ _
      _ ≤ Lβ * ‖τ‖ * (‖U‖ * ‖G‖) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = Lβ * ‖τ‖ * ‖U‖ * ‖G‖ := by ring
  exact (abs_add_le _ _).trans (add_le_add hbd_a hbd_b)

/-- Boundary forcing estimate for a tangential difference quotient test function. -/
private theorem robin_gb_dq_bound
    {w : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))} {τ : E}
    (hw0 : w 0 = 0) (hw_eq : w = eSplit (WithLp.toLp 2 ((0 : ℝ), τ)))
    {g_b : Wkp volume (halfSpaceD (E := E)) 2 2} {Cgb : ℝ}
    (hCgb : ∀ t : ℝ, ‖W1p.differenceQuotient le_rfl w t
      (mapsTo_add_tangential_halfSpaceD hw0 t) (Wkp.firstOrder 1 g_b)‖ ≤ Cgb)
    {t : ℝ} (g : W1p volume (halfSpaceD (E := E)) 2) :
    let v := W1p.differenceQuotient le_rfl w (-t) (mapsTo_add_tangential_halfSpaceD hw0 (-t)) g
    |-∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD v y| ≤
      Cgb * ‖halfSpaceTraceD g‖ := by
  intro v
  have hmaps_pos := mapsTo_add_tangential_halfSpaceD (E := E) hw0 t
  have hmaps_neg := mapsTo_add_tangential_halfSpaceD (E := E) hw0 (-t)
  set gb1 : W1p volume (halfSpaceD (E := E)) 2 := Wkp.firstOrder 1 g_b
  set dq_gb := W1p.differenceQuotient le_rfl w t hmaps_pos gb1
  have hTr_v : (halfSpaceTraceD v : E → ℝ) =ᵐ[volume]
      fun y ↦ (-t)⁻¹ * (halfSpaceTraceD g (y + (-t) • τ) - halfSpaceTraceD g y) := by
    simpa only [← hw_eq] using halfSpaceTraceD_differenceQuotient_tangential_ae τ (-t)
      (by simpa only [← hw_eq] using hmaps_neg) g
  have hTr_gb : (halfSpaceTraceD dq_gb : E → ℝ) =ᵐ[volume]
      fun y ↦ t⁻¹ * (halfSpaceTraceD gb1 (y + t • τ) - halfSpaceTraceD gb1 y) := by
    simpa only [← hw_eq] using halfSpaceTraceD_differenceQuotient_tangential_ae τ t
      (by simpa only [← hw_eq] using hmaps_pos) gb1
  have hmp : MeasurePreserving (· + t • τ) (volume : Measure E) volume :=
    measurePreserving_add_right volume (t • τ)
  have hmp_neg : MeasurePreserving (· + (-t) • τ) (volume : Measure E) volume :=
    measurePreserving_add_right volume ((-t) • τ)
  have hI1 : Integrable (fun y ↦ halfSpaceTraceD gb1 y *
      halfSpaceTraceD g (y + (-t) • τ)) volume :=
    (Lp.memLp _).integrable_mul ((Lp.memLp _).comp_measurePreserving hmp_neg)
  have hI2 : Integrable (fun y ↦ halfSpaceTraceD gb1 y * halfSpaceTraceD g y) volume :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hI1' : Integrable (fun y ↦ halfSpaceTraceD gb1 (y + t • τ) *
      halfSpaceTraceD g y) volume :=
    ((Lp.memLp _).comp_measurePreserving hmp).integrable_mul (Lp.memLp _)
  have hsh : ∫ y : E, halfSpaceTraceD gb1 y * halfSpaceTraceD g (y + (-t) • τ) =
      ∫ y : E, halfSpaceTraceD gb1 (y + t • τ) * halfSpaceTraceD g y := by
    rw [← hmp.integral_comp (Homeomorph.addRight (t • τ)).measurableEmbedding
      (fun y ↦ halfSpaceTraceD gb1 y * halfSpaceTraceD g (y + (-t) • τ))]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hadd : y + t • τ + (-t) • τ = y := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    dsimp only
    rw [hadd]
  have heq_gb : -∫ y : E, halfSpaceTraceD gb1 y * halfSpaceTraceD v y =
      ⟪halfSpaceTraceD dq_gb, halfSpaceTraceD g⟫_ℝ := by
    have h1 : ∫ y : E, halfSpaceTraceD gb1 y * halfSpaceTraceD v y =
        (-t)⁻¹ * ((∫ y : E, halfSpaceTraceD gb1 y * halfSpaceTraceD g (y + (-t) • τ)) -
          ∫ y : E, halfSpaceTraceD gb1 y * halfSpaceTraceD g y) := by
      rw [← integral_sub hI1 hI2, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hTr_v] with y hy
      rw [hy]; ring
    rw [h1, inv_neg, neg_mul, neg_neg, hsh, ← integral_sub hI1' hI2, ← integral_const_mul,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hTr_gb] with y hy
    rw [hy]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [heq_gb]
  calc |⟪halfSpaceTraceD dq_gb, halfSpaceTraceD g⟫_ℝ|
      ≤ ‖halfSpaceTraceD dq_gb‖ * ‖halfSpaceTraceD g‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖dq_gb‖ * ‖halfSpaceTraceD g‖ := by
        gcongr; exact norm_halfSpaceTraceD_le_norm dq_gb
    _ ≤ Cgb * ‖halfSpaceTraceD g‖ := by gcongr; exact hCgb t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Zero-step difference quotient vanishes. -/
private theorem differenceQuotient_halfSpaceD_zero
    {w : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))} (hw0 : w 0 = 0)
    (u : W1p volume (halfSpaceD (E := E)) 2) :
    W1p.differenceQuotient le_rfl w 0 (mapsTo_add_tangential_halfSpaceD hw0 0) u = 0 := by
  refine (W1p.differenceQuotient_def (mu := volume) (p := 2)
    (le_rfl : halfSpaceD (E := E) ≤ halfSpaceD (E := E)) w 0
    (mapsTo_add_tangential_halfSpaceD hw0 0) u).trans ?_
  have h0 : (0 : ℝ)⁻¹ = 0 := inv_zero
  rw [h0]
  exact zero_smul ℝ _

/-- Uniform gradient bound on tangential difference quotients of a half-space weak Robin
solution. -/
private theorem robin_dq_uniform_bound
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
      Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    {lam Lam : ℝ} {K : ℝ≥0}
    (ha : PDE.UniformlyEllipticOn (halfSpaceD (E := E) : Set _) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ PDE.matrixBilinearForm (a x)) (halfSpaceD (E := E)))
    (hmeas_a : AEStronglyMeasurable a (volume.restrict (halfSpaceD (E := E))))
    (hcoeff : MemLp (fun x ↦ PDE.energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (halfSpaceD (E := E))))
    {β : E → ℝ} {Mβ Lβ : ℝ} (hMβ : 0 ≤ Mβ) (hLβ : 0 ≤ Lβ)
    (hβ_meas : AEStronglyMeasurable β volume)
    (hβ_bd : ∀ y, |β y| ≤ Mβ) (hβ_lip : ∀ y₁ y₂, |β y₁ - β y₂| ≤ Lβ * ‖y₁ - y₂‖)
    {f : Lp ℝ 2 (volume.restrict (halfSpaceD (E := E)))}
    {g_b : Wkp volume (halfSpaceD (E := E)) 2 2}
    {u : W1p volume (halfSpaceD (E := E)) 2}
    (hu : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      PDE.energyFormH1 a 0 0 u v -
        ∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD v y =
        (∫ x in halfSpaceD (E := E), f x * W1p.value v x) +
          ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD v y)
    {w : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))} {τ : E}
    (hw0 : w 0 = 0) (hw_eq : w = eSplit (WithLp.toLp 2 ((0 : ℝ), τ)))
    {Cgb : ℝ} (hCgb0 : 0 ≤ Cgb)
    (hCgb : ∀ t : ℝ, ‖W1p.differenceQuotient le_rfl w t
      (mapsTo_add_tangential_halfSpaceD hw0 t) (Wkp.firstOrder 1 g_b)‖ ≤ Cgb) :
    ∃ C_dq : ℝ, 0 ≤ C_dq ∧ ∀ t : ℝ,
      ‖W1p.gradient (W1p.differenceQuotient le_rfl w t
        (mapsTo_add_tangential_halfSpaceD hw0 t) u)‖ ≤ C_dq := by
  have hlam : 0 < lam := ha.pos
  let ε : ℝ := lam / (4 * (Mβ + 1))
  have hε_pos : 0 < ε := by positivity
  let M_val : ℝ := 2 * ‖w‖ * ‖W1p.gradient u‖
  let A_lin : ℝ := (K * ‖w‖ * ‖W1p.gradient u‖) + (2 * ‖w‖ * ‖f‖) +
    (Lβ * ‖τ‖ * ‖halfSpaceTraceD u‖ + Cgb)
  let B_const : ℝ := (Mβ * ε⁻¹) * M_val ^ 2 +
    (Lβ * ‖τ‖ * ‖halfSpaceTraceD u‖ + Cgb) * M_val
  refine ⟨Real.sqrt (2 * (A_lin ^ 2 / lam + B_const) / lam), Real.sqrt_nonneg _, fun t ↦ ?_⟩
  by_cases ht : t = 0
  · subst ht
    rw [differenceQuotient_halfSpaceD_zero hw0 u, ← W1p.gradientL_apply, map_zero, norm_zero]
    exact Real.sqrt_nonneg _
  have hmaps_pos := mapsTo_add_tangential_halfSpaceD (E := E) hw0 t
  have hmaps_neg := mapsTo_add_tangential_halfSpaceD (E := E) hw0 (-t)
  set g := W1p.differenceQuotient le_rfl w t hmaps_pos u
  set v := W1p.differenceQuotient le_rfl w (-t) hmaps_neg g
  have hDQ := PDE.abs_energyFormH1_differenceQuotient_add_le
    (mapsTo_add_tangential_halfSpaceD hw0) hcoeff hK t u g
  have hlow : lam * ‖W1p.gradient g‖ ^ 2 ≤ PDE.energyFormH1 a 0 0 g g :=
    ha.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0) hmeas_a
      aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) g
  have hsol := hu v
  have hv_norm : ‖W1p.value v‖ ≤ 2 * ‖w‖ * ‖W1p.gradient g‖ :=
    norm_value_differenceQuotient_halfSpaceD_le hw0 (-t) hmaps_neg g
  have hf_term : |∫ x in halfSpaceD (E := E), f x * W1p.value v x| ≤
      2 * ‖w‖ * ‖f‖ * ‖W1p.gradient g‖ := by
    have h1 : ∫ x in halfSpaceD (E := E), f x * W1p.value v x = ⟪f, W1p.value v⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
    rw [h1]
    calc |⟪f, W1p.value v⟫_ℝ| ≤ ‖f‖ * ‖W1p.value v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖f‖ * (2 * ‖w‖ * ‖W1p.gradient g‖) := by gcongr
      _ = 2 * ‖w‖ * ‖f‖ * ‖W1p.gradient g‖ := by ring
  have hTr_g : (halfSpaceTraceD g : E → ℝ) =ᵐ[volume]
      fun y ↦ t⁻¹ * (halfSpaceTraceD u (y + t • τ) - halfSpaceTraceD u y) := by
    simpa only [← hw_eq] using halfSpaceTraceD_differenceQuotient_tangential_ae τ t
      (by simpa only [← hw_eq] using hmaps_pos) u
  have hTr_v : (halfSpaceTraceD v : E → ℝ) =ᵐ[volume]
      fun y ↦ (-t)⁻¹ * (halfSpaceTraceD g (y + (-t) • τ) - halfSpaceTraceD g y) := by
    simpa only [← hw_eq] using halfSpaceTraceD_differenceQuotient_tangential_ae τ (-t)
      (by simpa only [← hw_eq] using hmaps_neg) g
  have hβ_term : |-∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD v y| ≤
      Mβ * ‖halfSpaceTraceD g‖ ^ 2 + Lβ * ‖τ‖ * ‖halfSpaceTraceD u‖ * ‖halfSpaceTraceD g‖ := by
    have heq : ∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD v y =
        ∫ y : E, β y * halfSpaceTraceD u y *
          ((-t)⁻¹ * (halfSpaceTraceD g (y + (-t) • τ) - halfSpaceTraceD g y)) := by
      refine integral_congr_ae ?_
      filter_upwards [hTr_v] with y hy
      rw [hy]
    rw [heq]
    exact discrete_ibp_boundary hLβ hβ_meas hβ_bd hβ_lip
      (halfSpaceTraceD u) (halfSpaceTraceD g) τ ht hTr_g
  have hgb_term := robin_gb_dq_bound hw0 hw_eq hCgb (t := t) g
  have hg_val : ‖W1p.value g‖ ≤ M_val :=
    norm_value_differenceQuotient_halfSpaceD_le hw0 t hmaps_pos u
  have htr_mult := norm_halfSpaceTraceD_sq_le g hε_pos
  have htr_lin : ‖halfSpaceTraceD g‖ ≤ ‖W1p.value g‖ + ‖W1p.gradient g‖ := by
    have h1 := norm_halfSpaceTraceD_le_norm g
    have h2 : ‖g‖ ≤ ‖W1p.value g‖ + ‖W1p.gradient g‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)),
        W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      have hmul : 0 ≤ 2 * ‖W1p.value g‖ * ‖W1p.gradient g‖ := by positivity
      linarith [show (‖W1p.value g‖ + ‖W1p.gradient g‖) ^ 2 =
        ‖W1p.value g‖ ^ 2 + 2 * ‖W1p.value g‖ * ‖W1p.gradient g‖ + ‖W1p.gradient g‖ ^ 2 by ring]
    exact h1.trans h2
  have hMβ_eps : Mβ * ε ≤ lam / 4 := by
    have : Mβ ≤ Mβ + 1 := by linarith
    calc Mβ * ε = Mβ * (lam / (4 * (Mβ + 1))) := rfl
      _ ≤ (Mβ + 1) * (lam / (4 * (Mβ + 1))) := by gcongr
      _ = lam / 4 := by field_simp [show (Mβ + 1 : ℝ) ≠ 0 by linarith]
  have hval_sq : ‖W1p.value g‖ ^ 2 ≤ M_val ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (W1p.value g)]) hg_val
  have hquad : lam * ‖W1p.gradient g‖ ^ 2 ≤
      (lam / 4) * ‖W1p.gradient g‖ ^ 2 + A_lin * ‖W1p.gradient g‖ + B_const := by
    have hDQ2 : PDE.energyFormH1 a 0 0 g g ≤
        -PDE.energyFormH1 a 0 0 u v + K * ‖w‖ * ‖W1p.gradient u‖ * ‖W1p.gradient g‖ := by
      have := (abs_le.1 hDQ).2
      linarith
    have hneg_sol : -PDE.energyFormH1 a 0 0 u v =
        -(∫ x in halfSpaceD (E := E), f x * W1p.value v x) +
        (-∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD v y) +
        (-∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD v y) := by
      linarith
    have h1 := (abs_le.1 hf_term).1
    have h2 := (abs_le.1 hβ_term).2
    have h3 := (abs_le.1 hgb_term).2
    have h4 : Mβ * ‖halfSpaceTraceD g‖ ^ 2 ≤
        (lam / 4) * ‖W1p.gradient g‖ ^ 2 + (Mβ * ε⁻¹) * M_val ^ 2 := by
      calc Mβ * ‖halfSpaceTraceD g‖ ^ 2
          ≤ Mβ * (ε * ‖W1p.gradient g‖ ^ 2 + ε⁻¹ * ‖W1p.value g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left htr_mult hMβ
        _ = (Mβ * ε) * ‖W1p.gradient g‖ ^ 2 + (Mβ * ε⁻¹) * ‖W1p.value g‖ ^ 2 := by ring
        _ ≤ (lam / 4) * ‖W1p.gradient g‖ ^ 2 + (Mβ * ε⁻¹) * M_val ^ 2 :=
            add_le_add
              (mul_le_mul_of_nonneg_right hMβ_eps (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hval_sq (by positivity))
    have h5 : (Lβ * ‖τ‖ * ‖halfSpaceTraceD u‖ + Cgb) * ‖halfSpaceTraceD g‖ ≤
        (Lβ * ‖τ‖ * ‖halfSpaceTraceD u‖ + Cgb) * ‖W1p.gradient g‖ +
        (Lβ * ‖τ‖ * ‖halfSpaceTraceD u‖ + Cgb) * M_val := by
      have hcoef : 0 ≤ Lβ * ‖τ‖ * ‖halfSpaceTraceD u‖ + Cgb := by positivity
      calc (Lβ * ‖τ‖ * ‖halfSpaceTraceD u‖ + Cgb) * ‖halfSpaceTraceD g‖
          ≤ (Lβ * ‖τ‖ * ‖halfSpaceTraceD u‖ + Cgb) * (‖W1p.value g‖ + ‖W1p.gradient g‖) :=
            mul_le_mul_of_nonneg_left htr_lin hcoef
        _ ≤ (Lβ * ‖τ‖ * ‖halfSpaceTraceD u‖ + Cgb) * (M_val + ‖W1p.gradient g‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hg_val le_rfl) hcoef
        _ = _ := by ring
    have hA_expand : A_lin * ‖W1p.gradient g‖ =
        K * ‖w‖ * ‖W1p.gradient u‖ * ‖W1p.gradient g‖ +
        2 * ‖w‖ * ‖f‖ * ‖W1p.gradient g‖ +
        (Lβ * ‖τ‖ * ‖halfSpaceTraceD u‖ + Cgb) * ‖W1p.gradient g‖ := by ring
    linarith
  have hsq_absorb : A_lin * ‖W1p.gradient g‖ ≤
      (lam / 4) * ‖W1p.gradient g‖ ^ 2 + A_lin ^ 2 / lam := by
    have h0 : 0 ≤ (Real.sqrt (lam / 4) * ‖W1p.gradient g‖ -
        A_lin / Real.sqrt lam) ^ 2 := sq_nonneg _
    have hsqrt : Real.sqrt (lam / 4) = Real.sqrt lam / 2 := by
      rw [Real.sqrt_div hlam.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hexp : (Real.sqrt (lam / 4) * ‖W1p.gradient g‖ -
        A_lin / Real.sqrt lam) ^ 2 =
        (lam / 4) * ‖W1p.gradient g‖ ^ 2 - A_lin * ‖W1p.gradient g‖ + A_lin ^ 2 / lam := by
      rw [hsqrt]
      have hne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hlam).ne'
      have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
      have hcalc : (Real.sqrt lam / 2 * ‖W1p.gradient g‖ - A_lin / Real.sqrt lam) ^ 2 =
          (Real.sqrt lam ^ 2 / 4) * ‖W1p.gradient g‖ ^ 2 - A_lin * ‖W1p.gradient g‖ +
          A_lin ^ 2 / Real.sqrt lam ^ 2 := by field_simp [hne]; ring
      rw [hcalc, hsq]
    linarith
  have hhalf : ‖W1p.gradient g‖ ^ 2 ≤ 2 * (A_lin ^ 2 / lam + B_const) / lam := by
    have : (lam / 2) * ‖W1p.gradient g‖ ^ 2 ≤ A_lin ^ 2 / lam + B_const := by linarith
    rw [le_div_iff₀ hlam]
    linarith
  exact Real.le_sqrt_of_sq_le hhalf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Helper converting a gradient norm bound on `g` to an `eLpNorm` bound on `⟪∇g, y⟫`. -/
private theorem eLpNorm_inner_gradient_le
    (g : W1p volume (halfSpaceD (E := E)) 2)
    (y : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) {C : ℝ} (hC : ‖W1p.gradient g‖ ≤ C) :
    eLpNorm (fun x ↦ ⟪W1p.gradient g x, y⟫_ℝ) 2 (volume.restrict (halfSpaceD (E := E))) ≤
      ENNReal.ofReal (‖y‖ * C) := by
  calc eLpNorm (fun x ↦ ⟪W1p.gradient g x, y⟫_ℝ) 2 (volume.restrict (halfSpaceD (E := E)))
      ≤ eLpNorm (‖y‖ • fun x ↦ ‖W1p.gradient g x‖) 2
          (volume.restrict (halfSpaceD (E := E))) :=
        eLpNorm_mono_ae ((Lp.aestronglyMeasurable (W1p.gradient g)).inner_const)
          (.of_forall fun x ↦ by
            rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
            exact abs_real_inner_le_norm _ y)
    _ = ‖y‖ₑ * eLpNorm (fun x ↦ ‖W1p.gradient g x‖) 2
          (volume.restrict (halfSpaceD (E := E))) :=
        (eLpNorm_const_smul ‖y‖ (fun x ↦ ‖W1p.gradient g x‖) 2 _).trans (by rw [eNorm_norm])
    _ = ‖y‖ₑ * ENNReal.ofReal ‖W1p.gradient g‖ := by
        rw [eLpNorm_norm (W1p.gradient g : _ → _) (Lp.aestronglyMeasurable (W1p.gradient g)),
          Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    _ ≤ ‖y‖ₑ * ENNReal.ofReal C := by gcongr
    _ = ENNReal.ofReal (‖y‖ * C) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg y)]

/-- Uniform tangential difference-quotient bound for a half-space weak Robin solution. -/
private theorem robin_tangential_dq_bound
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
      Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    {lam Lam : ℝ} {K : ℝ≥0}
    (ha : PDE.UniformlyEllipticOn (halfSpaceD (E := E) : Set _) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ PDE.matrixBilinearForm (a x)) (halfSpaceD (E := E)))
    (hmeas_a : AEStronglyMeasurable a (volume.restrict (halfSpaceD (E := E))))
    (hcoeff : MemLp (fun x ↦ PDE.energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (halfSpaceD (E := E))))
    {β : E → ℝ} {Mβ Lβ : ℝ} (hMβ : 0 ≤ Mβ) (hLβ : 0 ≤ Lβ)
    (hβ_meas : AEStronglyMeasurable β volume)
    (hβ_bd : ∀ y, |β y| ≤ Mβ) (hβ_lip : ∀ y₁ y₂, |β y₁ - β y₂| ≤ Lβ * ‖y₁ - y₂‖)
    {f : Lp ℝ 2 (volume.restrict (halfSpaceD (E := E)))}
    {g_b : Wkp volume (halfSpaceD (E := E)) 2 2}
    {u : W1p volume (halfSpaceD (E := E)) 2}
    (hu : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      PDE.energyFormH1 a 0 0 u v -
        ∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD v y =
        (∫ x in halfSpaceD (E := E), f x * W1p.value v x) +
          ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD v y)
    (y w : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))
    (hw_inner : ⟪w, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ 0⟫_ℝ = 0) :
    ∃ G : Lp ℝ 2 (volume.restrict (halfSpaceD (E := E))),
      HasWeakLineDerivOn volume (halfSpaceD (E := E))
        (fun x ↦ ⟪W1p.gradient u x, y⟫_ℝ) G w := by
  have hw0 : w 0 = 0 := by
    simpa only [EuclideanSpace.inner_basisFun_real] using hw_inner
  set τ : E := (eSplit.symm w).snd
  have hw_eq : w = eSplit (WithLp.toLp 2 ((0 : ℝ), τ)) := by
    have hsym : eSplit.symm w = WithLp.toLp 2 ((0 : ℝ), τ) := by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [hw0]
      · rfl
    rw [← hsym, eSplit.apply_symm_apply]
  obtain ⟨Cgb, hCgb0, hCgb⟩ := norm_differenceQuotient_halfSpaceD_of_w22 hw0 g_b
  obtain ⟨C_dq, hC_dq0, hdq_bound⟩ := robin_dq_uniform_bound ha hK hmeas_a hcoeff hMβ hLβ
    hβ_meas hβ_bd hβ_lip hu hw0 hw_eq hCgb0 hCgb
  have hloc : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient u x, y⟫_ℝ)
      (halfSpaceD (E := E) : Set _) volume := by
    simpa using ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn y).locallyIntegrableOn_deriv
  have hglobal : ∀ t : ℝ, eLpNorm
      (fun x ↦ t⁻¹ * (⟪W1p.gradient u (x + t • w), y⟫_ℝ - ⟪W1p.gradient u x, y⟫_ℝ)) 2
      (volume.restrict (halfSpaceD (E := E))) ≤ ENNReal.ofReal (‖y‖ * C_dq) := by
    intro t
    have hae : (fun x ↦ t⁻¹ * (⟪W1p.gradient u (x + t • w), y⟫_ℝ - ⟪W1p.gradient u x, y⟫_ℝ))
        =ᵐ[volume.restrict (halfSpaceD (E := E))]
        fun x ↦ ⟪W1p.gradient (W1p.differenceQuotient le_rfl w t
          (mapsTo_add_tangential_halfSpaceD hw0 t) u) x, y⟫_ℝ := by
      filter_upwards [W1p.gradient_differenceQuotient_ae le_rfl w t
        (mapsTo_add_tangential_halfSpaceD hw0 t) u] with x hx
      rw [hx, inner_smul_left, inner_sub_left]
      simp [mul_sub]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_inner_gradient_le _ y (hdq_bound t)
  obtain ⟨G, -, hG⟩ := exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
    hloc w (mul_nonneg (norm_nonneg y) hC_dq0) fun S hS _ ↦
      Filter.Eventually.frequently (Filter.Eventually.of_forall fun t ↦
        (eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl)).trans (hglobal t))
  exact ⟨G, hG⟩

/-- **Half-space Robin `H²` regularity.** Let `a` be uniformly elliptic, bounded, and Lipschitz on
`halfSpaceD`, let `β : E → ℝ` be bounded and Lipschitz, let `f ∈ L²(halfSpaceD)` and
`g_b ∈ W^{2,2}(halfSpaceD)`. Every `u ∈ W^{1,2}(halfSpaceD)` satisfying the weak Robin equation
`energyFormH1 a 0 0 u v - ∫_E β (Tr u) (Tr v) = ∫_{H_d} f v + ∫_E (Tr g_b) (Tr v)` for all
`v ∈ W^{1,2}(halfSpaceD)` lies in `W^{2,2}(halfSpaceD)`. -/
theorem exists_w22_of_halfSpaceD_robin
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
      Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    {lam Lam : ℝ} {K : ℝ≥0}
    (ha : PDE.UniformlyEllipticOn (halfSpaceD (E := E) : Set _) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ PDE.matrixBilinearForm (a x)) (halfSpaceD (E := E)))
    {β : E → ℝ} {Mβ Lβ : ℝ} (hMβ : 0 ≤ Mβ) (hLβ : 0 ≤ Lβ)
    (hβ_meas : AEStronglyMeasurable β volume)
    (hβ_bd : ∀ y, |β y| ≤ Mβ) (hβ_lip : ∀ y₁ y₂, |β y₁ - β y₂| ≤ Lβ * ‖y₁ - y₂‖)
    {f : Lp ℝ 2 (volume.restrict (halfSpaceD (E := E)))}
    {g_b : Wkp volume (halfSpaceD (E := E)) 2 2}
    {u : W1p volume (halfSpaceD (E := E)) 2}
    (hu : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      PDE.energyFormH1 a 0 0 u v -
        ∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD v y =
        (∫ x in halfSpaceD (E := E), f x * W1p.value v x) +
          ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD v y) :
    ∃ U : Wkp volume (halfSpaceD (E := E)) 2 2, Wkp.firstOrder 1 U = u := by
  set e₀ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) :=
    EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ 0
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congrFun (congrArg WithLp.ofLp h) 0
    simp [e₀, EuclideanSpace.basisFun_apply] at this
  have hmeas_a : AEStronglyMeasurable a (volume.restrict (halfSpaceD (E := E))) :=
    (PDE.continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
      (halfSpaceD (E := E)).isOpen.measurableSet
  have hcoeff : MemLp (fun x ↦ PDE.energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (halfSpaceD (E := E))) :=
    PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) ha.upper_nonneg hmeas_a
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun x hx ↦ ha.upper_bound hx) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hU_int : ∀ φ : 𝓓(halfSpaceD (E := E), ℝ),
      PDE.energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume (halfSpaceD (E := E)) 2 φ) =
        ∫ x in halfSpaceD (E := E), f x * φ x := by
    intro φ
    let vφ := W1p.ofTestFunctionₗ volume (halfSpaceD (E := E)) 2 φ
    have hEq := hu vφ
    have h0_β : ∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD vφ y = 0 := by
      rw [halfSpaceTraceD_ofTestFunction_eq_zero φ]
      exact integral_mul_zero_lp_eq_zero _
    have h0_gb : ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD vφ y = 0 := by
      rw [halfSpaceTraceD_ofTestFunction_eq_zero φ]
      exact integral_mul_zero_lp_eq_zero _
    have hEq' : PDE.energyFormH1 a 0 0 u vφ =
        ∫ x in halfSpaceD (E := E), f x * W1p.value vφ x := by linarith
    rw [hEq']
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [W1p.value_ofTestFunctionₗ, hx]
  obtain ⟨U, hU⟩ := exists_lowerOrder_eq_of_tangential_derivs he₀_ne ha hK hU_int
    (robin_tangential_dq_bound ha hK hmeas_a hcoeff hMβ hLβ hβ_meas hβ_bd hβ_lip hu)
  exact ⟨U, (Wkp.firstOrder_one U).trans hU⟩

end HalfSpaceRobinRegularity

end TauCeti
