/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszBlowUp
public import PaperLib.Analysis.QuantitativeRectifiability.RieszChristCubes
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Normal Jump Law and Bilateral Flatness at Paired Reduced-Boundary Points

This module deduces from the blow-up limit in `RieszBlowUp`:

1. `jump_eq_smul_outerNormal_and_nonneg`: at any paired reduced-boundary point
   $x \in \partial^* U_i \cap \partial^* U_j$ with $\nu_{U_j}(x) = -\nu_{U_i}(x)$, the Riesz field
   jump is a nonnegative multiple of the outer normal,
   $v_j - v_i = \langle v_j - v_i, \nu \rangle\,\nu$ with $\langle v_j - v_i, \nu \rangle \ge 0$,
   and $c_n r^{-n} \int \varphi((w - x)/r)\,d\mu \to \langle v_j - v_i, \nu \rangle
   \int_{H^0} \varphi\,d\mu_{\mathrm{HE}}^n$ for all $\varphi \in C^2_c(\mathbb{R}^{n+1})$.
2. `jump_bounds_and_tendsto_bilateralBeta_of_adr`: for an $n$-ADR measure on $E$, the normal jump
   is strictly positive and $\mathrm{b}\beta_\infty(E; x, r) \to 0$ as $r \to 0^+$.
-/

public section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff

namespace MeasureTheory

variable {n : ℕ}

/-- **Exact jump law at a paired reduced-boundary point**: at any point
$x \in \partial^* U_i \cap \partial^* U_j$ with $\nu_{U_j}(x) = -\nu_{U_i}(x)$, the jump in the
Riesz field is a nonnegative multiple of the outer normal $\nu = \nu_{U_i}(x)$,
$$v_j - v_i = \langle v_j - v_i, \nu \rangle\,\nu, \qquad \langle v_j - v_i, \nu \rangle \ge 0,$$
and for every $\varphi \in C^2_c(\mathbb{R}^{n+1})$,
$$c_n r^{-n} \int \varphi\!\left(r^{-1}(w - x)\right)\,d\mu(w)
  \longrightarrow \langle v_j - v_i, \nu \rangle \int_{\{\langle y, \nu \rangle = 0\}} \varphi\,
    d\mu_{\mathrm{HE}}^n \qquad (r \to 0^+).$$ -/
lemma jump_eq_smul_outerNormal_and_nonneg {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    (hμ_supp : ∀ w ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball w δ) = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    {R : ℝ} {U_i U_j : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hUi_open : IsOpen U_i) (hUj_open : IsOpen U_j)
    (hUi_sub : U_i ⊆ Eᶜ) (hUj_sub : U_j ⊆ Eᶜ)
    {v_i v_j : EuclideanSpace ℝ (Fin (n + 1))} {c_i c_j : ℝ}
    (hVi : ∀ w ∈ U_i, rieszDiff n μ w z₀ = v_i)
    (hΨi : ∀ w ∈ closure U_i, rieszPotential n μ z₀ w = c_i + ⟪v_i, w⟫)
    (hΨj : ∀ w ∈ closure U_j, rieszPotential n μ z₀ w = c_j + ⟪v_j, w⟫)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hxi : x ∈ TauCeti.reducedBoundary volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ U_i)
    (hxj : x ∈ TauCeti.reducedBoundary volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ U_j)
    (hν_opp : TauCeti.outerNormal volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ U_j x =
      -TauCeti.outerNormal volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ U_i x) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let ν := TauCeti.outerNormal volume Ω U_i x
    v_j - v_i = ⟪v_j - v_i, ν⟫ • ν ∧
      0 ≤ ⟪v_j - v_i, ν⟫ ∧
      ∀ {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
        Tendsto (fun r : ℝ ↦ divConst n * r ^ (-(n : ℝ)) * ∫ w, φ (r⁻¹ • (w - x)) ∂μ)
          (𝓝[>] 0)
          (𝓝 (⟪v_j - v_i, ν⟫ * ∫ y in {y | ⟪y, ν⟫ = 0}, φ y
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1])) := by
  intro Ω ν
  have hν : ‖ν‖ = 1 := TauCeti.norm_outerNormal hxi
  have hA : 0 < A := hμ.1
  let w : EuclideanSpace ℝ (Fin (n + 1)) := v_j - v_i
  let u : EuclideanSpace ℝ (Fin (n + 1)) := w - ⟪w, ν⟫ • ν
  have hu_orth : ⟪u, ν⟫ = 0 := by
    dsimp only [u]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    ring
  have hu_zero : u = 0 := by
    by_contra hu_ne
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
      ⟨1, 2, zero_lt_one, one_lt_two⟩
    let ρ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    have hI_pos : 0 < ∫ y in {y : EuclideanSpace ℝ (Fin (n + 1)) | ⟪y, ν⟫ = 0},
        β y * ⟪u, y⟫ ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] := by
      rw [TauCeti.setIntegral_setOf_inner_eq hν 0]
      simp only [zero_smul, zero_add]
      let f : (ℝ ∙ ν)ᗮ → ℝ := fun y ↦ β (y : EuclideanSpace ℝ (Fin (n + 1))) * ⟪u, (y : _)⟫ ^ 2
      change 0 < ∫ y : (ℝ ∙ ν)ᗮ, f y ∂volume
      have hf_cont : Continuous f :=
        (β.continuous.comp continuous_subtype_val).mul
          ((continuous_const.inner continuous_subtype_val).pow 2)
      have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ mul_nonneg β.nonneg (sq_nonneg _)
      have hf_int : Integrable f volume := by
        have hsupp : HasCompactSupport f := by
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_closedBall (0 : (ℝ ∙ ν)ᗮ) 2) fun y hy ↦ ?_
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt
          push Not at hgt
          have hβ0 : β (y : EuclideanSpace ℝ (Fin (n + 1))) = 0 :=
            β.zero_of_le_dist (by simpa [dist_zero_right] using hgt.le)
          exact hy (by simp [f, hβ0])
        exact hf_cont.integrable_of_hasCompactSupport hsupp
      have hu_mem : u ∈ (ℝ ∙ ν)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hu_orth
      let y₀ : (ℝ ∙ ν)ᗮ := ⟨(2 * ‖u‖)⁻¹ • u, Submodule.smul_mem _ _ hu_mem⟩
      have hy₀_norm : ‖(y₀ : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 / 2 := by
        change ‖(2 * ‖u‖)⁻¹ • u‖ = 1 / 2
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp [hu_pos.ne']
      have hf_y₀ : 0 < f y₀ := by
        dsimp only [f]
        have hβ1 : β (y₀ : EuclideanSpace ℝ (Fin (n + 1))) = 1 :=
          β.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right, hy₀_norm]; norm_num)
        have hin : ⟪u, (y₀ : EuclideanSpace ℝ (Fin (n + 1)))⟫ = ‖u‖ / 2 := by
          change ⟪u, (2 * ‖u‖)⁻¹ • u⟫ = ‖u‖ / 2
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hu_pos.ne']
        rw [hβ1, one_mul, hin]
        positivity
      obtain ⟨δ, hδ_pos, hδ_ge⟩ : ∃ δ > 0, ∀ y ∈ Metric.ball y₀ δ, f y₀ / 2 ≤ f y := by
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f y₀ / 2)
          (half_pos hf_y₀)
        refine ⟨δ, hδ, fun y hy ↦ ?_⟩
        have hdist := hball hy
        rw [Real.dist_eq] at hdist
        linarith [(abs_lt.mp hdist).1]
      have hvol_pos : 0 < volume.real (Metric.ball y₀ δ) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ hδ_pos).ne' measure_ball_lt_top.ne
      have hlow : (f y₀ / 2) * volume.real (Metric.ball y₀ δ) ≤ ∫ y, f y ∂volume := by
        calc (f y₀ / 2) * volume.real (Metric.ball y₀ δ)
            = ∫ _y in Metric.ball y₀ δ, (f y₀ / 2) ∂volume := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in Metric.ball y₀ δ, f y ∂volume := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
                hf_int.integrableOn measurableSet_ball hδ_ge
          _ ≤ ∫ y, f y ∂volume :=
              setIntegral_le_integral hf_int (ae_of_all _ hf_nn)
      exact lt_of_lt_of_le (mul_pos (half_pos hf_y₀) hvol_pos) hlow
    set I₀ := ∫ y in {y : EuclideanSpace ℝ (Fin (n + 1)) | ⟪y, ν⟫ = 0},
      β y * ⟪u, y⟫ ^ 2 ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1]
    set C_ε : ℝ := divConst n * (4 * ‖u‖) * A * (2 : ℝ) ^ n
    have hC_ε_pos : 0 < C_ε := by have := divConst_pos n; positivity
    set ε : ℝ := I₀ / (2 * C_ε)
    have hε_pos : 0 < ε := by positivity
    let φ_ε : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun y ↦ β y * ⟪u, y⟫ * (⟪y, ν⟫ * ρ (⟪y, ν⟫ / ε))
    have hφ_c2 : ContDiff ℝ 2 φ_ε :=
      ((β.contDiff).mul (contDiff_const.inner ℝ contDiff_id)).mul
        ((contDiff_id.inner ℝ contDiff_const).mul
          ((ρ.contDiff).comp
            ((contDiff_id.inner ℝ contDiff_const).div_const ε)))
    have hφ_supp : HasCompactSupport φ_ε := (β.hasCompactSupport.mul_right).mul_right
    have hφ_lim := tendsto_rescaled_integral_of_paired_reducedBoundary hn hμ hE_closed hE_haus
      hμ_supp hδ₀ hz₀ hUi_open hUj_open hUi_sub hUj_sub hVi hΨi hΨj hxi hxj hν_opp hφ_c2 hφ_supp
    dsimp only at hφ_lim
    have hRHS_eq : ∫ y in {y : EuclideanSpace ℝ (Fin (n + 1)) | ⟪y, ν⟫ = 0},
        (⟪v_j - v_i, ν⟫ * φ_ε y - ⟪v_j - v_i, y⟫ * fderiv ℝ φ_ε y ν)
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] = -I₀ := by
      have hcongr : ∀ y ∈ {y : EuclideanSpace ℝ (Fin (n + 1)) | ⟪y, ν⟫ = 0},
          ⟪v_j - v_i, ν⟫ * φ_ε y - ⟪v_j - v_i, y⟫ * fderiv ℝ φ_ε y ν = -(β y * ⟪u, y⟫ ^ 2) := by
        intro y hy
        change ⟪y, ν⟫ = 0 at hy
        have hφ0 : φ_ε y = 0 := by simp [φ_ε, hy]
        have hd_φ : fderiv ℝ φ_ε y ν = β y * ⟪u, y⟫ := by
          let g₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ β z * ⟪u, z⟫
          let g₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ ⟪z, ν⟫ * ρ (⟪z, ν⟫ / ε)
          have hg₁_d : DifferentiableAt ℝ g₁ y :=
            ((β.contDiff).differentiable one_ne_zero y).mul
              ((innerSL ℝ u).differentiableAt)
          have hlin_ν : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ⟪z, ν⟫)
              (innerSL ℝ ν) y := by
            have heq : (fun z ↦ ⟪z, ν⟫) = fun z ↦ ⟪ν, z⟫ := funext fun z ↦ real_inner_comm ν z
            rw [heq]; exact (innerSL ℝ ν).hasFDerivAt
          have hρ_d : DifferentiableAt ℝ (fun z ↦ ρ (⟪z, ν⟫ / ε)) y :=
            ((ρ.contDiff).comp
              ((contDiff_id.inner ℝ contDiff_const).div_const ε)).differentiable one_ne_zero y
          have hg₂_hd := hlin_ν.mul hρ_d.hasFDerivAt
          have hprod := hg₁_d.hasFDerivAt.mul hg₂_hd
          have hfeq := congrArg (fun L ↦ L ν) hprod.fderiv
          have hρ0 : ρ 0 = 1 := ρ.one_of_mem_closedBall (by simp [ρ])
          exact hfeq.trans (by simp [g₁, hy, hρ0, hν])
        have hwy : ⟪v_j - v_i, y⟫ = ⟪u, y⟫ := by
          symm
          dsimp only [u, w]
          rw [inner_sub_left, real_inner_smul_left, real_inner_comm y ν, hy, mul_zero, sub_zero]
        rw [hφ0, mul_zero, zero_sub, hd_φ, hwy]
        ring
      have hmeas_H : MeasurableSet {y : EuclideanSpace ℝ (Fin (n + 1)) | ⟪y, ν⟫ = 0} :=
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
      rw [setIntegral_congr_fun hmeas_H hcongr, integral_neg]
    rw [hRHS_eq] at hφ_lim
    have hLHS_bound : ∀ r > 0,
        |divConst n * r ^ (-(n : ℝ)) * ∫ z, φ_ε (r⁻¹ • (z - x)) ∂μ| ≤ I₀ / 2 := fun r hr ↦ by
      have hφ_le : ∀ y, |φ_ε y| ≤ 4 * ‖u‖ * ε := fun y ↦ by
        dsimp only [φ_ε]
        by_cases hy2 : ‖y‖ ≤ 2
        · by_cases ht : |⟪y, ν⟫| ≤ 2 * ε
          · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg β.nonneg, abs_of_nonneg ρ.nonneg]
            have h1 : β y * |⟪u, y⟫| ≤ 2 * ‖u‖ := by
              calc β y * |⟪u, y⟫| ≤ 1 * (‖u‖ * ‖y‖) :=
                    mul_le_mul β.le_one (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
                _ ≤ 1 * (‖u‖ * 2) := by gcongr
                _ = 2 * ‖u‖ := by ring
            have h2 : |⟪y, ν⟫| * ρ (⟪y, ν⟫ / ε) ≤ 2 * ε := by
              calc |⟪y, ν⟫| * ρ (⟪y, ν⟫ / ε) ≤ (2 * ε) * 1 :=
                    mul_le_mul ht ρ.le_one ρ.nonneg (by positivity)
                _ = 2 * ε := mul_one _
            calc β y * |⟪u, y⟫| * (|⟪y, ν⟫| * ρ (⟪y, ν⟫ / ε))
                ≤ (2 * ‖u‖) * (2 * ε) :=
                  mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) ρ.nonneg) (by positivity)
              _ = 4 * ‖u‖ * ε := by ring
          · push Not at ht
            have hρ0 : ρ (⟪y, ν⟫ / ε) = 0 := ρ.zero_of_le_dist (by
              rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hε_pos]
              exact (le_div_iff₀ hε_pos).mpr ht.le)
            simp only [hρ0, mul_zero, abs_zero]; positivity
        · push Not at hy2
          have hβ0 : β y = 0 := β.zero_of_le_dist (by simpa [dist_zero_right] using hy2.le)
          simp only [hβ0, zero_mul, abs_zero]; positivity
      have hφ_out : ∀ z, z ∉ Metric.ball x (2 * r) → φ_ε (r⁻¹ • (z - x)) = 0 := fun z hz ↦ by
        have hge : 2 ≤ ‖r⁻¹ • (z - x)‖ := by
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
          exact (le_div_iff₀ hr).mpr hz
        have hβ0 : β (r⁻¹ • (z - x)) = 0 :=
          β.zero_of_le_dist (by simpa [dist_zero_right] using hge)
        simp [φ_ε, hβ0]
      have hint_φr : Integrable (fun z ↦ φ_ε (r⁻¹ • (z - x))) μ := by
        have hcont : Continuous (fun z ↦ φ_ε (r⁻¹ • (z - x))) :=
          hφ_c2.continuous.comp ((continuous_const_smul r⁻¹).comp
            (continuous_id.sub continuous_const))
        have hsub_ind : (fun z ↦ φ_ε (r⁻¹ • (z - x))) =
            (Metric.ball x (2 * r)).indicator (fun z ↦ φ_ε (r⁻¹ • (z - x))) := by
          funext z; by_cases hz : z ∈ Metric.ball x (2 * r)
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz, hφ_out z hz]
        rw [hsub_ind, integrable_indicator_iff measurableSet_ball]
        have hμB : μ (Metric.ball x (2 * r)) < ⊤ :=
          (hμ.2 x (2 * r) (by positivity)).trans_lt ENNReal.ofReal_lt_top
        exact (integrableOn_const (C := 4 * ‖u‖ * ε) (hs := hμB.ne)).mono'
          hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ by
            simpa [Real.norm_eq_abs] using hφ_le _)
      have habs_int : |∫ z, φ_ε (r⁻¹ • (z - x)) ∂μ| ≤
          (4 * ‖u‖ * ε) * (A * (2 * r) ^ n) := by
        have hsub_ind : (fun z ↦ |φ_ε (r⁻¹ • (z - x))|) =
            (Metric.ball x (2 * r)).indicator (fun z ↦ |φ_ε (r⁻¹ • (z - x))|) := by
          funext z; by_cases hz : z ∈ Metric.ball x (2 * r)
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz, hφ_out z hz, abs_zero]
        have hμB : μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal (A * (2 * r) ^ n) :=
          hμ.2 x (2 * r) (by positivity)
        have hμB_real : μ.real (Metric.ball x (2 * r)) ≤ A * (2 * r) ^ n := by
          rw [measureReal_def]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμB).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        calc |∫ z, φ_ε (r⁻¹ • (z - x)) ∂μ|
            ≤ ∫ z, |φ_ε (r⁻¹ • (z - x))| ∂μ := abs_integral_le_integral_abs
          _ = ∫ z in Metric.ball x (2 * r), |φ_ε (r⁻¹ • (z - x))| ∂μ := by
              rw [← integral_indicator measurableSet_ball]
              exact integral_congr_ae (ae_of_all _ fun z ↦ congrFun hsub_ind z)
          _ ≤ ∫ _z in Metric.ball x (2 * r), (4 * ‖u‖ * ε) ∂μ :=
              setIntegral_mono_on hint_φr.abs.integrableOn
                (integrableOn_const (hs := (hμB.trans_lt ENNReal.ofReal_lt_top).ne))
                measurableSet_ball (fun z _ ↦ hφ_le _)
          _ = μ.real (Metric.ball x (2 * r)) * (4 * ‖u‖ * ε) := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ (A * (2 * r) ^ n) * (4 * ‖u‖ * ε) :=
              mul_le_mul_of_nonneg_right hμB_real (by positivity)
          _ = (4 * ‖u‖ * ε) * (A * (2 * r) ^ n) := mul_comm _ _
      rw [abs_mul, abs_mul, abs_of_pos (divConst_pos n),
        abs_of_pos (Real.rpow_pos_of_pos hr _)]
      calc divConst n * r ^ (-(n : ℝ)) * |∫ z, φ_ε (r⁻¹ • (z - x)) ∂μ|
          ≤ divConst n * r ^ (-(n : ℝ)) * ((4 * ‖u‖ * ε) * (A * (2 * r) ^ n)) :=
            mul_le_mul_of_nonneg_left habs_int (by have := divConst_pos n; positivity)
        _ = C_ε * ε * (r ^ (-(n : ℝ)) * r ^ (n : ℝ)) := by
            dsimp only [C_ε]; rw [mul_pow, Real.rpow_natCast]; ring
        _ = C_ε * ε := by rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
        _ = I₀ / 2 := by dsimp only [ε]; field_simp [hC_ε_pos.ne']
    have hlim_abs : |-I₀| ≤ I₀ / 2 :=
      le_of_tendsto (continuous_abs.tendsto (-I₀) |>.comp hφ_lim)
        (eventually_nhdsWithin_of_forall hLHS_bound)
    rw [abs_neg, abs_of_pos hI_pos] at hlim_abs
    linarith
  have hw_eq : v_j - v_i = ⟪v_j - v_i, ν⟫ • ν := sub_eq_zero.mp hu_zero
  have hlim_clean : ∀ {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
      ContDiff ℝ 2 φ → HasCompactSupport φ →
        Tendsto (fun r : ℝ ↦ divConst n * r ^ (-(n : ℝ)) * ∫ z, φ (r⁻¹ • (z - x)) ∂μ)
          (𝓝[>] 0)
          (𝓝 (⟪v_j - v_i, ν⟫ * ∫ y in {y | ⟪y, ν⟫ = 0}, φ y
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1])) := by
    intro φ hφ hφc
    have hlim := tendsto_rescaled_integral_of_paired_reducedBoundary hn hμ hE_closed hE_haus
      hμ_supp hδ₀ hz₀ hUi_open hUj_open hUi_sub hUj_sub hVi hΨi hΨj hxi hxj hν_opp hφ hφc
    dsimp only at hlim
    have heq : ∫ y in {y : EuclideanSpace ℝ (Fin (n + 1)) | ⟪y, ν⟫ = 0},
        (⟪v_j - v_i, ν⟫ * φ y - ⟪v_j - v_i, y⟫ * fderiv ℝ φ y ν)
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] =
        ⟪v_j - v_i, ν⟫ * ∫ y in {y | ⟪y, ν⟫ = 0}, φ y
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (isClosed_eq (continuous_id.inner continuous_const)
        continuous_const).measurableSet fun y hy ↦ ?_
      change ⟪y, ν⟫ = 0 at hy
      have hvy : ⟪v_j - v_i, y⟫ = 0 := by
        rw [hw_eq, real_inner_smul_left, real_inner_comm y ν, hy, mul_zero]
      rw [hvy, zero_mul, sub_zero]
    rwa [heq] at hlim
  have hlam_nn : 0 ≤ ⟪v_j - v_i, ν⟫ := by
    let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    have hlim := hlim_clean (β.contDiff) β.hasCompactSupport
    have hpos_rhs : 0 ≤ ⟪v_j - v_i, ν⟫ * ∫ y in {y | ⟪y, ν⟫ = 0}, β y
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] := by
      refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
      refine mul_nonneg (mul_nonneg (divConst_pos n).le (Real.rpow_nonneg hr.le _)) ?_
      exact integral_nonneg fun _ ↦ β.nonneg
    have hβ_int_pos : 0 < ∫ y in {y | ⟪y, ν⟫ = 0}, β y
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] := by
      rw [TauCeti.setIntegral_setOf_inner_eq hν 0]
      simp only [zero_smul, zero_add]
      have hβ_int : Integrable (fun y : (ℝ ∙ ν)ᗮ ↦ β (y : EuclideanSpace ℝ (Fin (n + 1))))
          volume := by
        have hsupp : HasCompactSupport
            (fun y : (ℝ ∙ ν)ᗮ ↦ β (y : EuclideanSpace ℝ (Fin (n + 1)))) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun y hy ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            by_contra hgt; push Not at hgt
            exact hy (β.zero_of_le_dist (by simpa [dist_zero_right] using hgt.le))
        exact (β.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport hsupp
      have hvol1 : 0 < volume.real (Metric.closedBall (0 : (ℝ ∙ ν)ᗮ) 1) :=
        ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
          measure_closedBall_lt_top.ne
      have hlow : volume.real (Metric.closedBall (0 : (ℝ ∙ ν)ᗮ) 1) ≤
          ∫ y : (ℝ ∙ ν)ᗮ, β (y : EuclideanSpace ℝ (Fin (n + 1))) ∂volume := by
        calc volume.real (Metric.closedBall (0 : (ℝ ∙ ν)ᗮ) 1)
            = ∫ _y in Metric.closedBall (0 : (ℝ ∙ ν)ᗮ) 1, (1 : ℝ) ∂volume := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
          _ ≤ ∫ y in Metric.closedBall (0 : (ℝ ∙ ν)ᗮ) 1,
                β (y : EuclideanSpace ℝ (Fin (n + 1))) ∂volume :=
              setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
                hβ_int.integrableOn measurableSet_closedBall fun y hy ↦
                  (β.one_of_mem_closedBall (by
                    simpa [Metric.mem_closedBall, dist_zero_right] using hy)).ge
          _ ≤ ∫ y : (ℝ ∙ ν)ᗮ, β (y : EuclideanSpace ℝ (Fin (n + 1))) ∂volume :=
              setIntegral_le_integral hβ_int (ae_of_all _ fun _ ↦ β.nonneg)
      exact lt_of_lt_of_le hvol1 hlow
    exact nonneg_of_mul_nonneg_left hpos_rhs hβ_int_pos
  exact ⟨hw_eq, hlam_nn, fun hφ hφc ↦ hlim_clean hφ hφc⟩

/-- **Positive jump bounds and bilateral flatness for ADR measures**: if `μ` is an `n`-ADR measure
on `E`, then at any paired reduced-boundary point `x ∈ E ∩ ∂* U_i ∩ ∂* U_j` with opposite outer
normals, the normal jump `λ = ⟪v_j - v_i, ν⟫` is strictly positive and `bilateralBeta E x r → 0`
as `r → 0⁺`. -/
lemma jump_bounds_and_tendsto_bilateralBeta_of_adr {C : ℝ} (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hADR : IsADRMeasureWith n C μ E)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    {R : ℝ} {U_i U_j : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hUi_open : IsOpen U_i) (hUj_open : IsOpen U_j)
    (hUi_sub : U_i ⊆ Eᶜ) (hUj_sub : U_j ⊆ Eᶜ)
    {v_i v_j : EuclideanSpace ℝ (Fin (n + 1))} {c_i c_j : ℝ}
    (hVi : ∀ w ∈ U_i, rieszDiff n μ w z₀ = v_i)
    (hΨi : ∀ w ∈ closure U_i, rieszPotential n μ z₀ w = c_i + ⟪v_i, w⟫)
    (hΨj : ∀ w ∈ closure U_j, rieszPotential n μ z₀ w = c_j + ⟪v_j, w⟫)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hxE : x ∈ E)
    (hxi : x ∈ TauCeti.reducedBoundary volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ U_i)
    (hxj : x ∈ TauCeti.reducedBoundary volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ U_j)
    (hν_opp : TauCeti.outerNormal volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ U_j x =
      -TauCeti.outerNormal volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ U_i x) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let ν := TauCeti.outerNormal volume Ω U_i x
    0 < ⟪v_j - v_i, ν⟫ ∧
      Tendsto (fun r : ℝ ↦ bilateralBeta E x r) (𝓝[>] 0) (𝓝 0) := by
  intro Ω ν
  have hν : ‖ν‖ = 1 := TauCeti.norm_outerNormal hxi
  have hC : 0 < C := hADR.C_pos
  have hsf : SigmaFinite μ := hADR.sigmaFinite
  have hμ_ug : HasUpperGrowth n ((2 : ℝ) ^ n * C) μ := hADR.hasUpperGrowth
  have hE_closed : IsClosed E := hADR.isClosed
  have hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤ := fun r hr ↦ by
    refine lt_of_le_of_lt (measure_mono (Set.inter_subset_inter_right E
      (Metric.closedBall_subset_ball (by linarith : r < r + 1)))) ?_
    exact (hADR.hausdorffMeasure_inter_ball_le 0 (by positivity)).trans_lt ENNReal.ofReal_lt_top
  have hμ_supp : ∀ w ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball w δ) = 0 := fun w hw ↦ by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hE_closed.isOpen_compl w hw
    exact ⟨δ, hδ, measure_mono_null hsub hADR.measure_compl⟩
  obtain ⟨_, _, hlim_all⟩ := @jump_eq_smul_outerNormal_and_nonneg n ((2 : ℝ) ^ n * C) hn μ hsf
    hμ_ug E hE_closed hE_haus hμ_supp z₀ δ₀ hδ₀ hz₀ R U_i U_j hUi_open hUj_open hUi_sub hUj_sub
    v_i v_j c_i c_j hVi hΨi hΨj x hxi hxj hν_opp
  have hlam_pos : 0 < ⟪v_j - v_i, ν⟫ := by
    let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    have hlim := hlim_all (β.contDiff) β.hasCompactSupport
    have hlow : ∀ r > 0, divConst n * C⁻¹ ≤
        divConst n * r ^ (-(n : ℝ)) * ∫ w, β (r⁻¹ • (w - x)) ∂μ := fun r hr ↦ by
      have hμ_ball : ENNReal.ofReal (C⁻¹ * r ^ n) ≤ μ (Metric.ball x r) := hADR.le_ball hxE hr
      have hμ_lt : μ (Metric.ball x (2 * r)) < ⊤ :=
        (hADR.ball_le hxE (by positivity)).trans_lt ENNReal.ofReal_lt_top
      have hβ_int : Integrable (fun w ↦ β (r⁻¹ • (w - x))) μ := by
        have hcont : Continuous (fun w ↦ β (r⁻¹ • (w - x))) :=
          β.continuous.comp ((continuous_const_smul r⁻¹).comp
            (continuous_id.sub continuous_const))
        have hind : (fun w ↦ β (r⁻¹ • (w - x))) =
            (Metric.ball x (2 * r)).indicator (fun w ↦ β (r⁻¹ • (w - x))) := by
          funext w; by_cases hw : w ∈ Metric.ball x (2 * r)
          · rw [Set.indicator_of_mem hw]
          · rw [Set.indicator_of_notMem hw]
            rw [Metric.mem_ball, dist_eq_norm, not_lt] at hw
            exact β.zero_of_le_dist (by
              rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
                ← div_eq_inv_mul]
              exact (le_div_iff₀ hr).mpr hw)
        rw [hind, integrable_indicator_iff measurableSet_ball]
        exact (integrableOn_const (C := (1 : ℝ)) (hs := hμ_lt.ne)).mono'
          hcont.aestronglyMeasurable (ae_of_all _ fun w ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg β.nonneg]; exact β.le_one)
      have hint_ge : C⁻¹ * r ^ n ≤ ∫ w, β (r⁻¹ • (w - x)) ∂μ := by
        have hμ_real : C⁻¹ * r ^ n ≤ μ.real (Metric.ball x r) := by
          rw [measureReal_def]
          have hball_lt : μ (Metric.ball x r) ≠ ⊤ :=
            ((hADR.ball_le hxE hr).trans_lt ENNReal.ofReal_lt_top).ne
          exact (ENNReal.toReal_ofReal (by positivity)).symm.le.trans
            (ENNReal.toReal_mono hball_lt hμ_ball)
        calc C⁻¹ * r ^ n ≤ μ.real (Metric.ball x r) := hμ_real
          _ = ∫ _w in Metric.ball x r, (1 : ℝ) ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
          _ ≤ ∫ w in Metric.ball x r, β (r⁻¹ • (w - x)) ∂μ :=
              setIntegral_mono_on
                (integrableOn_const (hs := ((hADR.ball_le hxE hr).trans_lt
                  ENNReal.ofReal_lt_top).ne))
                hβ_int.integrableOn measurableSet_ball fun w hw ↦ by
                  have hmem : r⁻¹ • (w - x) ∈ Metric.closedBall 0 1 := by
                    rw [Metric.mem_ball, dist_eq_norm] at hw
                    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
                      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
                    exact (div_le_one hr).mpr hw.le
                  exact (β.one_of_mem_closedBall hmem).ge
          _ ≤ ∫ w, β (r⁻¹ • (w - x)) ∂μ :=
              setIntegral_le_integral hβ_int (ae_of_all _ fun _ ↦ β.nonneg)
      calc divConst n * C⁻¹
          = divConst n * r ^ (-(n : ℝ)) * (C⁻¹ * r ^ n) := by
            rw [← Real.rpow_natCast r n]
            have hrpow : r ^ (-(n : ℝ)) * r ^ (n : ℝ) = 1 := by
              rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
            calc divConst n * C⁻¹ = divConst n * C⁻¹ * 1 := (mul_one _).symm
              _ = divConst n * C⁻¹ * (r ^ (-(n : ℝ)) * r ^ (n : ℝ)) := by rw [hrpow]
              _ = divConst n * r ^ (-(n : ℝ)) * (C⁻¹ * r ^ (n : ℝ)) := by ring
        _ ≤ divConst n * r ^ (-(n : ℝ)) * ∫ w, β (r⁻¹ • (w - x)) ∂μ :=
            mul_le_mul_of_nonneg_left hint_ge (by have := divConst_pos n; positivity)
    have hlim_ge : divConst n * C⁻¹ ≤ ⟪v_j - v_i, ν⟫ * ∫ y in {y | ⟪y, ν⟫ = 0}, β y
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :=
      ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hlow)
    have hprod_pos : 0 < ⟪v_j - v_i, ν⟫ * ∫ y in {y | ⟪y, ν⟫ = 0}, β y
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :=
      lt_of_lt_of_le (mul_pos (divConst_pos n) (inv_pos.mpr hC)) hlim_ge
    have hβ_nn : 0 ≤ ∫ y in {y | ⟪y, ν⟫ = 0}, β y
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :=
      setIntegral_nonneg (isClosed_eq (continuous_id.inner continuous_const)
        continuous_const).measurableSet fun _ _ ↦ β.nonneg
    exact pos_of_mul_pos_left hprod_pos hβ_nn
  refine ⟨hlam_pos, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hslab_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ ∀ y ∈ E ∩ Metric.closedBall x r, |⟪y - x, ν⟫| ≤ δ * r := by
    let β_rad : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
      ⟨2, 3, by norm_num, by norm_num⟩
    let β_slab : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
    let φ_slab : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun y ↦ β_rad y * (1 - β_slab ⟪y, ν⟫)
    have hφ_c2 : ContDiff ℝ 2 φ_slab :=
      (β_rad.contDiff).mul
        (contDiff_const.sub ((β_slab.contDiff).comp
          (contDiff_id.inner ℝ contDiff_const)))
    have hφ_supp : HasCompactSupport φ_slab := β_rad.hasCompactSupport.mul_right
    have hφ_nn : ∀ y, 0 ≤ φ_slab y := fun y ↦
      mul_nonneg β_rad.nonneg (sub_nonneg.mpr β_slab.le_one)
    have hlim := hlim_all hφ_c2 hφ_supp
    have hRHS0 : ∫ y in {y | ⟪y, ν⟫ = 0}, φ_slab y
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      change ⟪y, ν⟫ = 0 at hy
      have h1 : β_slab 0 = 1 :=
        β_slab.one_of_mem_closedBall (by simp only [Metric.mem_closedBall, dist_self]; positivity)
      simp [φ_slab, hy, h1]
    rw [hRHS0, mul_zero] at hlim
    set η : ℝ := divConst n * C⁻¹ * (δ / 2) ^ n
    have hη_pos : 0 < η := by have := divConst_pos n; positivity
    filter_upwards [hlim.eventually (Iio_mem_nhds hη_pos),
      eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ hr] with r hlt hr
    refine ⟨hr, fun y ⟨hyE, hyB⟩ ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hsub_ball : Metric.ball y ((δ / 2) * r) ⊆
        {w | 1 ≤ φ_slab (r⁻¹ • (w - x))} := fun w hw ↦ by
      have hw_norm : ‖r⁻¹ • (w - x)‖ ≤ 2 := by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        rw [Metric.mem_closedBall, dist_eq_norm] at hyB
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
        refine (div_le_iff₀ hr).mpr ?_
        have htri : ‖w - x‖ ≤ ‖w - y‖ + ‖y - x‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (w - y) (y - x)
        nlinarith
      have hw_slab : δ / 2 ≤ |⟪r⁻¹ • (w - x), ν⟫| := by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have h1 : ⟪w - x, ν⟫ = ⟪y - x, ν⟫ + ⟪w - y, ν⟫ := by
          rw [← inner_add_left]; congr 1; abel
        have h2 : |⟪w - y, ν⟫| ≤ (δ / 2) * r := by
          calc |⟪w - y, ν⟫| ≤ ‖w - y‖ * ‖ν‖ := abs_real_inner_le_norm _ _
            _ = ‖w - y‖ := by rw [hν, mul_one]
            _ ≤ (δ / 2) * r := hw.le
        have h3 : (δ / 2) * r ≤ |⟪w - x, ν⟫| := by
          rw [h1]
          have htri := abs_sub_abs_le_abs_sub ⟪y - x, ν⟫ (-⟪w - y, ν⟫)
          rw [abs_neg, sub_neg_eq_add] at htri
          linarith
        rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
        exact (le_div_iff₀ hr).mpr h3
      have hrad1 : β_rad (r⁻¹ • (w - x)) = 1 :=
        β_rad.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hw_norm)
      have hslab0 : β_slab ⟪r⁻¹ • (w - x), ν⟫ = 0 :=
        β_slab.zero_of_le_dist (by simpa [Real.dist_eq, β_slab] using hw_slab)
      change 1 ≤ φ_slab (r⁻¹ • (w - x))
      simp [φ_slab, hrad1, hslab0]
    have hμ_ball_pos : C⁻¹ * ((δ / 2) * r) ^ n ≤ μ.real (Metric.ball y ((δ / 2) * r)) := by
      have h1 := hADR.le_ball hyE (by positivity : 0 < (δ / 2) * r)
      have hfin : μ (Metric.ball y ((δ / 2) * r)) ≠ ⊤ :=
        ((hADR.ball_le hyE (by positivity)).trans_lt ENNReal.ofReal_lt_top).ne
      rw [measureReal_def]
      exact (ENNReal.toReal_ofReal (by positivity)).symm.le.trans (ENNReal.toReal_mono hfin h1)
    have hφ_int : Integrable (fun w ↦ φ_slab (r⁻¹ • (w - x))) μ := by
      have hcont : Continuous (fun w ↦ φ_slab (r⁻¹ • (w - x))) :=
        hφ_c2.continuous.comp ((continuous_const_smul r⁻¹).comp
          (continuous_id.sub continuous_const))
      have hind : (fun w ↦ φ_slab (r⁻¹ • (w - x))) =
          (Metric.ball x (3 * r)).indicator (fun w ↦ φ_slab (r⁻¹ • (w - x))) := by
        funext w; by_cases hw : w ∈ Metric.ball x (3 * r)
        · rw [Set.indicator_of_mem hw]
        · rw [Set.indicator_of_notMem hw]
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hw
          have h0 : β_rad (r⁻¹ • (w - x)) = 0 := β_rad.zero_of_le_dist (by
            rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
              ← div_eq_inv_mul]
            exact (le_div_iff₀ hr).mpr hw)
          simp [φ_slab, h0]
      rw [hind, integrable_indicator_iff measurableSet_ball]
      have hμ3 : μ (Metric.ball x (3 * r)) < ⊤ :=
        (hADR.ball_le hxE (by positivity)).trans_lt ENNReal.ofReal_lt_top
      exact (integrableOn_const (C := (1 : ℝ)) (hs := hμ3.ne)).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]
          calc β_rad (r⁻¹ • (w - x)) * (1 - β_slab (⟪r⁻¹ • (w - x), ν⟫)) ≤ 1 * 1 :=
                mul_le_mul β_rad.le_one
                  (by linarith [β_slab.nonneg (x := ⟪r⁻¹ • (w - x), ν⟫)])
                  (sub_nonneg.mpr β_slab.le_one) zero_le_one
            _ = 1 := one_mul 1)
    have hint_ge : C⁻¹ * ((δ / 2) * r) ^ n ≤ ∫ w, φ_slab (r⁻¹ • (w - x)) ∂μ := by
      calc C⁻¹ * ((δ / 2) * r) ^ n
          ≤ μ.real (Metric.ball y ((δ / 2) * r)) := hμ_ball_pos
        _ = ∫ _w in Metric.ball y ((δ / 2) * r), (1 : ℝ) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ w in Metric.ball y ((δ / 2) * r), φ_slab (r⁻¹ • (w - x)) ∂μ :=
            setIntegral_mono_on
              (integrableOn_const (hs := ((hADR.ball_le hyE (by positivity)).trans_lt
                ENNReal.ofReal_lt_top).ne))
              hφ_int.integrableOn measurableSet_ball fun w hw ↦ hsub_ball hw
        _ ≤ ∫ w, φ_slab (r⁻¹ • (w - x)) ∂μ :=
            setIntegral_le_integral hφ_int (ae_of_all _ fun _ ↦ hφ_nn _)
    have hge_η : η ≤ divConst n * r ^ (-(n : ℝ)) * ∫ w, φ_slab (r⁻¹ • (w - x)) ∂μ := by
      calc η = divConst n * r ^ (-(n : ℝ)) * (C⁻¹ * ((δ / 2) * r) ^ n) := by
            dsimp only [η]; rw [mul_pow, ← Real.rpow_natCast r n]
            have hrpow : r ^ (-(n : ℝ)) * r ^ (n : ℝ) = 1 := by
              rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
            calc divConst n * C⁻¹ * (δ / 2) ^ n
                = divConst n * C⁻¹ * (δ / 2) ^ n * 1 := (mul_one _).symm
              _ = divConst n * C⁻¹ * (δ / 2) ^ n * (r ^ (-(n : ℝ)) * r ^ (n : ℝ)) := by rw [hrpow]
              _ = divConst n * r ^ (-(n : ℝ)) * (C⁻¹ * ((δ / 2) ^ n * r ^ (n : ℝ))) := by ring
        _ ≤ divConst n * r ^ (-(n : ℝ)) * ∫ w, φ_slab (r⁻¹ • (w - x)) ∂μ :=
            mul_le_mul_of_nonneg_left hint_ge (by have := divConst_pos n; positivity)
    exact not_lt.mpr hge_η hlt
  have hnet_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ z ∈ Metric.closedBall x r, ⟪z - x, ν⟫ = 0 → ∃ y ∈ E, dist y z ≤ δ * r := by
    set K : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      Metric.closedBall 0 1 ∩ {u | ⟪u, ν⟫ = 0}
    have hK_comp : IsCompact K :=
      (isCompact_closedBall 0 1).inter_right
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    obtain ⟨T, hcov⟩ := hK_comp.elim_finite_subcover
      (fun p : K ↦ Metric.ball (p : EuclideanSpace ℝ (Fin (n + 1))) (δ / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (by positivity)⟩)
    have hsingle : ∀ p ∈ T, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∃ y ∈ E, dist y (x + r • (p : EuclideanSpace ℝ (Fin (n + 1)))) < (δ / 2) * r :=
      fun p _ ↦ by
      have hp_orth : ⟪(p : EuclideanSpace ℝ (Fin (n + 1))), ν⟫ = 0 := p.2.2
      let χ : ContDiffBump (p : EuclideanSpace ℝ (Fin (n + 1))) :=
        ⟨δ / 4, δ / 2, by positivity, by linarith⟩
      have hlim := hlim_all (χ.contDiff) χ.hasCompactSupport
      have hχ_pos : 0 < ∫ y in {y | ⟪y, ν⟫ = 0}, χ y
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] := by
        rw [TauCeti.setIntegral_setOf_inner_eq hν 0]
        simp only [zero_smul, zero_add]
        have hp_mem : (p : EuclideanSpace ℝ (Fin (n + 1))) ∈ (ℝ ∙ ν)ᗮ :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hp_orth
        let p₀ : (ℝ ∙ ν)ᗮ := ⟨p, hp_mem⟩
        have hχ_int : Integrable (fun y : (ℝ ∙ ν)ᗮ ↦ χ (y : EuclideanSpace ℝ (Fin (n + 1))))
            volume := by
          have hsupp : HasCompactSupport
              (fun y : (ℝ ∙ ν)ᗮ ↦ χ (y : EuclideanSpace ℝ (Fin (n + 1)))) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p₀ (δ / 2))
              fun y hy ↦ by
                rw [Metric.mem_closedBall, Subtype.dist_eq]
                by_contra hgt; push Not at hgt
                exact hy (χ.zero_of_le_dist hgt.le)
          exact (χ.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport hsupp
        have hvol_pos : 0 < volume.real (Metric.closedBall p₀ (δ / 4)) :=
          ENNReal.toReal_pos (Metric.measure_closedBall_pos volume p₀ (by positivity)).ne'
            measure_closedBall_lt_top.ne
        have hlow : volume.real (Metric.closedBall p₀ (δ / 4)) ≤
            ∫ y : (ℝ ∙ ν)ᗮ, χ (y : EuclideanSpace ℝ (Fin (n + 1))) ∂volume := by
          calc volume.real (Metric.closedBall p₀ (δ / 4))
              = ∫ _y in Metric.closedBall p₀ (δ / 4), (1 : ℝ) ∂volume := by
                rw [setIntegral_const, smul_eq_mul, mul_one]
            _ ≤ ∫ y in Metric.closedBall p₀ (δ / 4),
                  χ (y : EuclideanSpace ℝ (Fin (n + 1))) ∂volume :=
                setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
                  hχ_int.integrableOn measurableSet_closedBall fun y hy ↦
                    (χ.one_of_mem_closedBall (by
                      rwa [Metric.mem_closedBall, Subtype.dist_eq] at hy)).ge
            _ ≤ ∫ y : (ℝ ∙ ν)ᗮ, χ (y : EuclideanSpace ℝ (Fin (n + 1))) ∂volume :=
                setIntegral_le_integral hχ_int (ae_of_all _ fun _ ↦ χ.nonneg)
        exact lt_of_lt_of_le hvol_pos hlow
      have hpos_lim : 0 < ⟪v_j - v_i, ν⟫ * ∫ y in {y | ⟪y, ν⟫ = 0}, χ y
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :=
        mul_pos hlam_pos hχ_pos
      filter_upwards [hlim.eventually (Ioi_mem_nhds hpos_lim),
        eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ hr] with r hgt hr
      have hint_pos : 0 < ∫ w, χ (r⁻¹ • (w - x)) ∂μ :=
        pos_of_mul_pos_right hgt (by have := divConst_pos n; positivity)
      have hex : ∃ w ∈ E, χ (r⁻¹ • (w - x)) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hae : (fun w ↦ χ (r⁻¹ • (w - x))) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
          filter_upwards [compl_mem_ae_iff.mpr hADR.measure_compl] with w hw
          exact hall w (by simpa using hw)
        rw [integral_congr_ae hae, integral_zero] at hint_pos
        exact lt_irrefl 0 hint_pos
      obtain ⟨w, hwE, hw_ne⟩ := hex
      refine ⟨w, hwE, ?_⟩
      by_contra hge
      push Not at hge
      have hdist : δ / 2 ≤ dist (r⁻¹ • (w - x)) (p : EuclideanSpace ℝ (Fin (n + 1))) := by
        rw [dist_eq_norm] at hge ⊢
        have heq : r⁻¹ • (w - x) - (p : EuclideanSpace ℝ (Fin (n + 1))) =
            r⁻¹ • (w - (x + r • (p : EuclideanSpace ℝ (Fin (n + 1))))) := by
          rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hr.ne']; abel
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
        exact (le_div_iff₀ hr).mpr hge
      exact hw_ne (χ.zero_of_le_dist hdist)
    have hall_T : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        0 < r ∧ ∀ p ∈ T, ∃ y ∈ E,
          dist y (x + r • (p : EuclideanSpace ℝ (Fin (n + 1)))) < (δ / 2) * r := by
      have hfin_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          ∀ p ∈ T, ∃ y ∈ E,
            dist y (x + r • (p : EuclideanSpace ℝ (Fin (n + 1)))) < (δ / 2) * r :=
        (Filter.eventually_all_finset T).mpr hsingle
      exact (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ hr).and hfin_ev
    filter_upwards [hall_T] with r ⟨hr, hT⟩ z hzB hz_orth
    let u := r⁻¹ • (z - x)
    have huK : u ∈ K := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm] at hzB
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
        exact (div_le_one hr).mpr hzB
      · change ⟪r⁻¹ • (z - x), ν⟫ = 0
        rw [real_inner_smul_left, hz_orth, mul_zero]
    have hu_cov := hcov huK
    simp only [Set.mem_iUnion] at hu_cov
    obtain ⟨p, hpT, hup⟩ := hu_cov
    obtain ⟨y, hyE, hyp⟩ := hT p hpT
    refine ⟨y, hyE, ?_⟩
    have hzp : dist (x + r • (p : EuclideanSpace ℝ (Fin (n + 1)))) z < (δ / 2) * r := by
      rw [Metric.mem_ball, dist_eq_norm] at hup
      rw [dist_eq_norm]
      have heq : x + r • (p : EuclideanSpace ℝ (Fin (n + 1))) - z =
          -(r • (u - (p : EuclideanSpace ℝ (Fin (n + 1))))) := by
        dsimp only [u]; rw [smul_sub, smul_inv_smul₀ hr.ne']; abel
      rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
    calc dist y z ≤ dist y (x + r • (p : EuclideanSpace ℝ (Fin (n + 1)))) +
            dist (x + r • (p : EuclideanSpace ℝ (Fin (n + 1)))) z := dist_triangle _ _ _
      _ ≤ (δ / 2) * r + (δ / 2) * r := add_le_add hyp.le hzp.le
      _ = δ * r := by ring
  filter_upwards [hslab_ev, hnet_ev] with r ⟨hr, hslab⟩ hnet
  have hflat : IsBilateralFlatWith E x r δ :=
    ⟨hδ_pos.le, x, ν, hν, by rw [dist_self]; exact div_nonneg hr.le zero_le_two, hslab, hnet⟩
  have hle : bilateralBeta E x r ≤ δ := bilateralBeta_le_of_isBilateralFlatWith hflat
  have hnn : 0 ≤ bilateralBeta E x r := bilateralBeta_nonneg E x r
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact lt_of_le_of_lt hle hδ_lt_ε

end MeasureTheory
