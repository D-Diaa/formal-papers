/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszBoundaryPairing
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace

/-!
# Blow-Up Analysis of the Renormalized Newtonian Potential

This module establishes the blow-up analysis of the renormalized Newtonian potential $\Psi$ at any
point $x \in \partial^* U_i \cap \partial^* U_j$ shared by two disjoint complementary components
with opposite outer normals $\nu_{U_j}(x) = -\nu_{U_i}(x)$, on which $\Psi$ is affine with slopes
$v_i$ and $v_j$:

1. `rieszPotential_sub_sub_inner_eq`: exact algebraic cancellation of the basepoint $z_0$ in
   $\Psi(z) - \Psi(x) - \langle \Delta V_\mu(z_1, z_0), z - x \rangle$.
2. `exists_good_basepoint_in_open` and `abs_rieszPotential_sub_sub_inner_le`: Tonelli averaging
   over $z_1 \in U_i \cap \overline{B}(x, r)$ yields a uniform $O(r)$ blow-up bound on
   $\overline{B}(x, R_0 r)$ independent of $r$.
3. `integral_rieszPotential_laplacian_eq` and `setIntegral_inner_mul_laplacian_halfSpace_eq`:
   distributional Laplacian identity $\int \Psi\,\Delta\varphi = c_n \int \varphi\,d\mu$ and
   half-space Green formula for linear functions.
4. `tendsto_rescaled_integral_of_paired_reducedBoundary`: blow-up $L^1$ convergence yields the
   exact limit of $c_n r^{-n} \int \varphi((w - x)/r)\,d\mu$ as $r \to 0^+$ for all
   $\varphi \in C^2_c(\mathbb{R}^{n+1})$.
-/

public section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff symmDiff

namespace MeasureTheory

variable {n : ℕ}

/-- Strict lintegral monotonicity against a finite constant on a positive finite-measure set. -/
private lemma lintegral_strict_mono_of_const_lt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {D : Set α} (hD : MeasurableSet D) (hD_pos : 0 < μ D) (hD_lt : μ D < ⊤)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {g : α → ℝ≥0∞} (hg : Measurable g) (hgt : ∀ x ∈ D, c < g x) :
    c * μ D < ∫⁻ x in D, g x ∂μ := by
  have hge : ∀ x ∈ D, c ≤ g x := fun x hx ↦ (hgt x hx).le
  have hle : c * μ D ≤ ∫⁻ x in D, g x ∂μ := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hD hge
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsub : ∫⁻ x in D, (g x - c) ∂μ = 0 := by
    have hadd : ∫⁻ x in D, g x ∂μ = ∫⁻ x in D, (g x - c) ∂μ + ∫⁻ _x in D, c ∂μ := by
      rw [← lintegral_add_right _ measurable_const]
      refine setLIntegral_congr_fun hD fun x hx ↦ ?_
      exact (tsub_add_cancel_of_le (hge x hx)).symm
    rw [setLIntegral_const] at hadd
    have hfin : c * μ D ≠ ⊤ := ENNReal.mul_ne_top hc hD_lt.ne
    have h0 : ∫⁻ x in D, (g x - c) ∂μ + c * μ D = 0 + c * μ D := by
      rw [← hadd, ← heq, zero_add]
    exact (ENNReal.add_left_inj hfin).mp h0
  have hcov : D ⊆ ⋃ k : ℕ, {x ∈ D | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ g x - c} := fun x hx ↦ by
    have hpos : 0 < g x - c := tsub_pos_of_lt (hgt x hx)
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    refine mem_iUnion.mpr ⟨k, hx, ?_⟩
    exact le_trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ k)) hk.le
  have hzero_k : ∀ k : ℕ, μ {x ∈ D | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ g x - c} = 0 := fun k ↦ by
    set S := {x ∈ D | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ g x - c}
    have hS_meas : MeasurableSet S :=
      hD.inter (measurableSet_le measurable_const (hg.sub measurable_const))
    have hle' : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * μ S ≤ ∫⁻ x in D, (g x - c) ∂μ := by
      calc ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * μ S
          = ∫⁻ _x in S, ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in S, (g x - c) ∂μ := setLIntegral_mono' hS_meas fun x hx ↦ hx.2
        _ ≤ ∫⁻ x in D, (g x - c) ∂μ := lintegral_mono_set (fun _ hx ↦ hx.1)
    rw [hsub, nonpos_iff_eq_zero, mul_eq_zero] at hle'
    exact hle'.resolve_left (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  exact hD_pos.ne' (measure_mono_null hcov (measure_iUnion_null hzero_k))

/-- Exact algebraic cancellation of the basepoint `z₀` in the first-order increment of the
renormalized Newtonian potential: for any `z₁` with a `μ`-null ball around it,
`Ψ(z) - Ψ(x) - ⟪ΔV_μ(z₁, z₀), z - x⟫ = ∫ (G_n(z - w) - G_n(x - w) - ⟪K_n(z₁ - w), z - x⟫) dμ`. -/
lemma rieszPotential_sub_sub_inner_eq {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {z₀ z₁ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0) (hz₁ : μ (Metric.ball z₁ δ₁) = 0)
    (z x : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszPotential n μ z₀ z - rieszPotential n μ z₀ x - ⟪rieszDiff n μ z₁ z₀, z - x⟫ =
      ∫ w, (newtonKernel n (z - w) - newtonKernel n (x - w) -
        ⟪rieszLayerKernel n (z₁ - w), z - x⟫) ∂μ := by
  have hΨ : ∀ a, rieszPotential n μ z₀ a = ∫ w, rieszPotentialIntegrand n z₀ a w ∂μ := fun _ ↦ rfl
  have hI : ∀ a w, rieszPotentialIntegrand n z₀ a w =
      newtonKernel n (a - w) - newtonKernel n (z₀ - w) -
        ⟪rieszLayerKernel n (z₀ - w), a - z₀⟫ := fun _ _ ↦ rfl
  have hint_z : Integrable (fun w ↦ rieszPotentialIntegrand n z₀ z w) μ :=
    integrable_rieszPotentialIntegrand hn hμ hδ₀ hz₀ z
  have hint_x : Integrable (fun w ↦ rieszPotentialIntegrand n z₀ x w) μ :=
    integrable_rieszPotentialIntegrand hn hμ hδ₀ hz₀ x
  set δ : ℝ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hint_V : Integrable (fun w ↦ rieszLayerKernel n (z₁ - w) - rieszLayerKernel n (z₀ - w)) μ :=
    integrable_rieszDiff_of_measure_ball_zero hμ hδ
      (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₁)
      (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) hz₀)
  have hinner_V : ⟪rieszDiff n μ z₁ z₀, z - x⟫ =
      ∫ w, ⟪rieszLayerKernel n (z₁ - w) - rieszLayerKernel n (z₀ - w), z - x⟫ ∂μ := by
    rw [rieszDiff_def, real_inner_comm]
    have hc := ((innerSL ℝ (z - x)).integral_comp_comm hint_V).symm
    simp only [innerSL_apply_apply] at hc
    rw [hc]
    exact integral_congr_ae (ae_of_all _ fun w ↦ real_inner_comm _ _)
  have hint_in : Integrable
      (fun w ↦ ⟪rieszLayerKernel n (z₁ - w) - rieszLayerKernel n (z₀ - w), z - x⟫) μ := by
    have h1 : Integrable
        (fun w ↦ ⟪z - x, rieszLayerKernel n (z₁ - w) - rieszLayerKernel n (z₀ - w)⟫) μ := by
      have hc := (innerSL ℝ (z - x)).integrable_comp hint_V
      simpa only [Function.comp_def, innerSL_apply_apply] using hc
    exact h1.congr (ae_of_all _ fun w ↦ real_inner_comm _ _)
  have hint_zx : Integrable
      (fun w ↦ rieszPotentialIntegrand n z₀ z w - rieszPotentialIntegrand n z₀ x w) μ :=
    hint_z.sub hint_x
  rw [hΨ z, hΨ x, hinner_V, ← integral_sub hint_z hint_x, ← integral_sub hint_zx hint_in]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [hI z w, hI x w, inner_sub_left]
  have hsub_in : ⟪rieszLayerKernel n (z₀ - w), z - z₀⟫ -
      ⟪rieszLayerKernel n (z₀ - w), x - z₀⟫ =
      ⟪rieszLayerKernel n (z₀ - w), z - x⟫ := by
    rw [← inner_sub_right]
    congr 1
    abel
  linarith

/-- Tonelli averaging over `U ∩ closedBall x r`: whenever `U` occupies at least one quarter of
`closedBall x r`, there exists a basepoint `z₁ ∈ U ∩ closedBall x r` at which the local Riesz
kernel integral `∫_{B(x, 4 R₀ r)} ‖K_n(z₁ - w)‖ dμ(w)` is bounded by a constant depending only on
`(n, A, R₀)`, completely independent of `r`. -/
lemma exists_good_basepoint_in_open {A : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU_meas : MeasurableSet U)
    (x : EuclideanSpace ℝ (Fin (n + 1))) {R₀ r : ℝ} (hR₀ : 1 ≤ R₀) (hr : 0 < r)
    (hvol : (4 : ℝ≥0∞)⁻¹ * volume (Metric.closedBall x r) ≤
      volume (U ∩ Metric.closedBall x r)) :
    ∃ z₁ ∈ U ∩ Metric.closedBall x r,
      ∫⁻ w in Metric.ball x (4 * R₀ * r), ENNReal.ofReal ‖rieszLayerKernel n (z₁ - w)‖ ∂μ ≤
        ENNReal.ofReal (4 * (2 : ℝ) ^ (2 * n + 2) * (5 * R₀) * A * (4 * R₀) ^ n) := by
  have hA : 0 < A := hμ.1
  have hR₀_pos : 0 < R₀ := by linarith
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x (4 * R₀ * r)
  set D : Set (EuclideanSpace ℝ (Fin (n + 1))) := U ∩ Metric.closedBall x r
  have hD_meas : MeasurableSet D := hU_meas.inter measurableSet_closedBall
  set v_unit : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hv_pos : 0 < v_unit :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hvol_cb : volume (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ (n + 1)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [Measure.addHaar_closedBall volume x hr.le, finrank_euclideanSpace_fin]
  have hvol_cb_eq : volume (Metric.closedBall x r) = ENNReal.ofReal (r ^ (n + 1) * v_unit) := by
    rw [hvol_cb, ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    congr 1
    exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hD_pos : 0 < volume D := by
    refine lt_of_lt_of_le ?_ hvol
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num))
      (Metric.measure_closedBall_pos volume x hr).ne'
  have hD_lt : volume D < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top
  set M : ℝ := 4 * (2 : ℝ) ^ (2 * n + 2) * (5 * R₀) * A * (4 * R₀) ^ n
  have hM_nonneg : 0 ≤ M := by positivity
  have hmeas_K : Measurable
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ENNReal.ofReal ‖rieszLayerKernel n (p.1 - p.2)‖) := by
    have hK_meas : Measurable
        (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ rieszLayerKernel n z) :=
      (continuous_norm.measurable.pow_const (-(n : ℝ) - 1)).smul measurable_id
    exact ENNReal.measurable_ofReal.comp
      ((hK_meas.comp (measurable_fst.sub measurable_snd)).norm)
  have htonelli :
      ∫⁻ z₁ in D, (∫⁻ w in S, ENNReal.ofReal ‖rieszLayerKernel n (z₁ - w)‖ ∂μ) ∂volume =
        ∫⁻ w in S, (∫⁻ z₁ in D, ENNReal.ofReal ‖rieszLayerKernel n (z₁ - w)‖ ∂volume) ∂μ :=
    lintegral_lintegral_swap hmeas_K.aemeasurable
  have hinner_le : ∀ w ∈ S,
      ∫⁻ z₁ in D, ENNReal.ofReal ‖rieszLayerKernel n (z₁ - w)‖ ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 2) * v_unit * (5 * R₀ * r)) := fun w hw ↦ by
    have hD_sub : D ⊆ Metric.ball w (5 * R₀ * r) := fun z₁ hz₁ ↦ by
      rw [Metric.mem_ball] at hw ⊢
      have h1 : dist z₁ x ≤ r := Metric.mem_closedBall.mp hz₁.2
      have h2 : dist x w < 4 * R₀ * r := by rwa [dist_comm]
      calc dist z₁ w ≤ dist z₁ x + dist x w := dist_triangle z₁ x w
        _ < r + 4 * R₀ * r := add_lt_add_of_le_of_lt h1 h2
        _ ≤ R₀ * r + 4 * R₀ * r := by nlinarith
        _ = 5 * R₀ * r := by ring
    refine (lintegral_mono_set hD_sub).trans ?_
    refine (lintegral_mono fun z₁ ↦ ?_).trans
      (setLIntegral_volume_rpow_neg_dim_le w (by positivity : 0 < 5 * R₀ * r))
    exact ENNReal.ofReal_le_ofReal (norm_rieszLayerKernel_le (z₁ - w))
  have hdouble_le :
      ∫⁻ z₁ in D, (∫⁻ w in S, ENNReal.ofReal ‖rieszLayerKernel n (z₁ - w)‖ ∂μ) ∂volume ≤
        ENNReal.ofReal M * volume D := by
    rw [htonelli]
    have h1 : ∫⁻ w in S, (∫⁻ z₁ in D, ENNReal.ofReal ‖rieszLayerKernel n (z₁ - w)‖ ∂volume) ∂μ ≤
        ∫⁻ _w in S, ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 2) * v_unit * (5 * R₀ * r)) ∂μ :=
      setLIntegral_mono' measurableSet_ball hinner_le
    refine h1.trans ?_
    rw [setLIntegral_const]
    have hμS : μ S ≤ ENNReal.ofReal (A * (4 * R₀ * r) ^ n) := by
      simpa [S] using hμ.2 x (4 * R₀ * r) (by positivity)
    refine (mul_le_mul_right hμS _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hvol_lower : ENNReal.ofReal (4⁻¹ * (r ^ (n + 1) * v_unit)) ≤ volume D := by
      refine le_trans ?_ hvol
      rw [hvol_cb_eq, ENNReal.ofReal_mul (by norm_num)]
      have h4 : ENNReal.ofReal (4 : ℝ)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      rw [h4]
    calc ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 2) * v_unit * (5 * R₀ * r) * (A * (4 * R₀ * r) ^ n))
        = ENNReal.ofReal (M * (4⁻¹ * (r ^ (n + 1) * v_unit))) := by
          congr 1
          dsimp only [M]
          rw [mul_pow, pow_succ]
          ring
      _ = ENNReal.ofReal M * ENNReal.ofReal (4⁻¹ * (r ^ (n + 1) * v_unit)) :=
          ENNReal.ofReal_mul hM_nonneg
      _ ≤ ENNReal.ofReal M * volume D := mul_le_mul_right hvol_lower _
  by_contra hall
  push Not at hall
  have hmeas_g : Measurable (fun z₁ ↦ ∫⁻ w in S, ENNReal.ofReal ‖rieszLayerKernel n (z₁ - w)‖ ∂μ) :=
    hmeas_K.lintegral_prod_right'
  have hstrict := lintegral_strict_mono_of_const_lt hD_meas hD_pos hD_lt ENNReal.ofReal_ne_top
    hmeas_g hall
  exact not_lt.mpr hdouble_le hstrict

/-- Uniform `O(r)` blow-up bound for `Ψ(z) - Ψ(x) - ⟪v, z - x⟫` on `closedBall x (R₀ * r)`
whenever `U` has volume density at least `1 / 4` in `closedBall x r` and `rieszDiff n μ · z₀ = v`
on `U`. -/
lemma abs_rieszPotential_sub_sub_inner_le {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU_meas : MeasurableSet U)
    (hU_off : ∀ w ∈ U, ∃ δ > 0, μ (Metric.ball w δ) = 0)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ∀ w ∈ U, rieszDiff n μ w z₀ = v)
    (x : EuclideanSpace ℝ (Fin (n + 1))) {R₀ r : ℝ} (hR₀ : 1 ≤ R₀) (hr : 0 < r)
    (hvol : (4 : ℝ≥0∞)⁻¹ * volume (Metric.closedBall x r) ≤
      volume (U ∩ Metric.closedBall x r)) :
    ∀ z ∈ Metric.closedBall x (R₀ * r),
      |rieszPotential n μ z₀ z - rieszPotential n μ z₀ x - ⟪v, z - x⟫| ≤
        (4 * (2 : ℝ) ^ (2 * n + 2) * (5 * R₀) * A * (4 * R₀) ^ n * R₀ +
          2 * max ((2 : ℝ) ^ (2 * n) * A * (5 * R₀)) (16 * A * (5 * R₀)) +
          ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (2 * (2 : ℝ) ^ n * A) * R₀) * r := by
  have hA : 0 < A := hμ.1
  have hR₀_pos : 0 < R₀ := by linarith
  set C_av : ℝ := 4 * (2 : ℝ) ^ (2 * n + 2) * (5 * R₀) * A * (4 * R₀) ^ n
  set C_G : ℝ := max ((2 : ℝ) ^ (2 * n) * A * (5 * R₀)) (16 * A * (5 * R₀))
  set C_far : ℝ := ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (2 * (2 : ℝ) ^ n * A) * R₀
  set M : ℝ := C_av * R₀ + 2 * C_G + C_far
  have hM_nonneg : 0 ≤ M := by
    have h1 : 0 ≤ C_av * R₀ := by positivity
    have h2 : 0 ≤ 2 * C_G := by
      have : 0 ≤ (16 : ℝ) * A * (5 * R₀) := by positivity
      linarith [le_max_right ((2 : ℝ) ^ (2 * n) * A * (5 * R₀)) (16 * A * (5 * R₀))]
    have h3 : 0 ≤ C_far := by positivity
    linarith
  intro z hz
  obtain ⟨z₁, hz₁_mem, hz₁_int⟩ :=
    exists_good_basepoint_in_open hμ hU_meas x hR₀ hr hvol
  obtain ⟨δ₁, hδ₁, hz₁_null⟩ := hU_off z₁ hz₁_mem.1
  have hv_eq : rieszDiff n μ z₁ z₀ = v := hv z₁ hz₁_mem.1
  rw [← hv_eq, rieszPotential_sub_sub_inner_eq hn hμ hδ₀ hδ₁ hz₀ hz₁_null z x]
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x (4 * R₀ * r)
  have hS_meas : MeasurableSet S := measurableSet_ball
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun w ↦
    newtonKernel n (z - w) - newtonKernel n (x - w) - ⟪rieszLayerKernel n (z₁ - w), z - x⟫
  have hzx : ‖z - x‖ ≤ R₀ * r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hz₁x : ‖z₁ - x‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz₁_mem.2
  have hnear_G :
      ∫⁻ w in S, ENNReal.ofReal |newtonKernel n (z - w) - newtonKernel n (x - w)| ∂μ ≤
        ENNReal.ofReal (2 * C_G * r) := by
    have hS_sub_z : S ⊆ Metric.ball z (5 * R₀ * r) := fun w hw ↦ by
      rw [Metric.mem_ball] at hw ⊢
      have h1 : dist w z ≤ dist w x + dist x z := dist_triangle w x z
      have h2 : dist x z ≤ R₀ * r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hz
      linarith
    have hS_sub_x : S ⊆ Metric.ball x (5 * R₀ * r) := Metric.ball_subset_ball (by nlinarith)
    by_cases hn1 : n = 1
    · subst hn1
      have h5pos : 0 < 5 * R₀ * r := by positivity
      have hnull_zx : μ ({z, x} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
        rw [Set.insert_eq]
        exact measure_union_null (hμ.measure_singleton le_rfl z) (hμ.measure_singleton le_rfl x)
      have hae_ne : ∀ᵐ w ∂(μ.restrict S), z - w ≠ 0 ∧ x - w ≠ 0 := by
        have h1 : ∀ᵐ w ∂μ, w ∉ ({z, x} : Set (EuclideanSpace ℝ (Fin 2))) :=
          compl_mem_ae_iff.mpr hnull_zx
        filter_upwards [ae_restrict_of_ae h1] with w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
        exact ⟨sub_ne_zero.mpr (Ne.symm hw.1), sub_ne_zero.mpr (Ne.symm hw.2)⟩
      have hpt_ae : ∀ᵐ w ∂(μ.restrict S),
          ENNReal.ofReal |newtonKernel 1 (z - w) - newtonKernel 1 (x - w)| ≤
            ENNReal.ofReal |Real.log (‖z - w‖ / (5 * R₀ * r))| +
              ENNReal.ofReal |Real.log (‖x - w‖ / (5 * R₀ * r))| := by
        filter_upwards [hae_ne] with w ⟨hzw, hxw⟩
        rw [newtonKernel_one, newtonKernel_one]
        have h1 : Real.log ‖z - w‖ - Real.log ‖x - w‖ =
            Real.log (‖z - w‖ / (5 * R₀ * r)) - Real.log (‖x - w‖ / (5 * R₀ * r)) := by
          rw [Real.log_div (norm_ne_zero_iff.mpr hzw) h5pos.ne',
            Real.log_div (norm_ne_zero_iff.mpr hxw) h5pos.ne']
          ring
        rw [h1, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
      have hmeas_log : ∀ u : EuclideanSpace ℝ (Fin 2),
          AEMeasurable (fun w ↦ ENNReal.ofReal |Real.log (‖u - w‖ / (5 * R₀ * r))|)
            (μ.restrict S) := fun u ↦
        (ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp
            (Real.measurable_log.comp
              ((continuous_const.sub continuous_id).norm.measurable.div_const _)))).aemeasurable
      calc ∫⁻ w in S, ENNReal.ofReal |newtonKernel 1 (z - w) - newtonKernel 1 (x - w)| ∂μ
          ≤ ∫⁻ w in S, (ENNReal.ofReal |Real.log (‖z - w‖ / (5 * R₀ * r))| +
              ENNReal.ofReal |Real.log (‖x - w‖ / (5 * R₀ * r))|) ∂μ :=
            lintegral_mono_ae hpt_ae
        _ = (∫⁻ w in S, ENNReal.ofReal |Real.log (‖z - w‖ / (5 * R₀ * r))| ∂μ) +
              (∫⁻ w in S, ENNReal.ofReal |Real.log (‖x - w‖ / (5 * R₀ * r))| ∂μ) :=
            lintegral_add_left' (hmeas_log z) _
        _ ≤ (∫⁻ w in Metric.ball z (5 * R₀ * r),
              ENNReal.ofReal |Real.log (‖z - w‖ / (5 * R₀ * r))| ∂μ) +
            (∫⁻ w in Metric.ball x (5 * R₀ * r),
              ENNReal.ofReal |Real.log (‖x - w‖ / (5 * R₀ * r))| ∂μ) :=
            add_le_add (lintegral_mono_set hS_sub_z) (lintegral_mono_set hS_sub_x)
        _ ≤ ENNReal.ofReal (16 * A * (5 * R₀ * r)) + ENNReal.ofReal (16 * A * (5 * R₀ * r)) :=
            add_le_add (setLIntegral_abs_log_div_le hμ z h5pos)
              (setLIntegral_abs_log_div_le hμ x h5pos)
        _ ≤ ENNReal.ofReal (2 * C_G * r) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hCG : 16 * A * (5 * R₀) ≤ C_G := le_max_right _ _
            nlinarith
    · have hn2 : 2 ≤ n := by omega
      have hcoeff : |(-(((n : ℝ) - 1)⁻¹))| ≤ 1 := by
        have hge1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
        exact inv_le_one_of_one_le₀ hge1
      have hG_le : ∀ u : EuclideanSpace ℝ (Fin (n + 1)),
          |newtonKernel n u| ≤ ‖u‖ ^ (1 - (n : ℝ)) := fun u ↦ by
        rw [newtonKernel_of_ne_one hn1, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _)]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg u) _) hcoeff
      have hpt : ∀ w,
          ENNReal.ofReal |newtonKernel n (z - w) - newtonKernel n (x - w)| ≤
            ENNReal.ofReal (‖z - w‖ ^ (1 - (n : ℝ))) +
              ENNReal.ofReal (‖x - w‖ ^ (1 - (n : ℝ))) := fun w ↦ by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _)]
        exact ENNReal.ofReal_le_ofReal
          ((abs_sub _ _).trans (add_le_add (hG_le _) (hG_le _)))
      have hmeas_p : ∀ u : EuclideanSpace ℝ (Fin (n + 1)),
          AEMeasurable (fun w ↦ ENNReal.ofReal (‖u - w‖ ^ (1 - (n : ℝ)))) (μ.restrict S) :=
        fun u ↦ (ENNReal.measurable_ofReal.comp
          ((continuous_const.sub continuous_id).norm.measurable.pow_const _)).aemeasurable
      have h5pos : 0 < 5 * R₀ * r := by positivity
      calc ∫⁻ w in S, ENNReal.ofReal |newtonKernel n (z - w) - newtonKernel n (x - w)| ∂μ
          ≤ ∫⁻ w in S, (ENNReal.ofReal (‖z - w‖ ^ (1 - (n : ℝ))) +
              ENNReal.ofReal (‖x - w‖ ^ (1 - (n : ℝ)))) ∂μ := lintegral_mono hpt
        _ = (∫⁻ w in S, ENNReal.ofReal (‖z - w‖ ^ (1 - (n : ℝ))) ∂μ) +
              (∫⁻ w in S, ENNReal.ofReal (‖x - w‖ ^ (1 - (n : ℝ))) ∂μ) :=
            lintegral_add_left' (hmeas_p z) _
        _ ≤ (∫⁻ w in Metric.ball z (5 * R₀ * r), ENNReal.ofReal (‖z - w‖ ^ (1 - (n : ℝ))) ∂μ) +
            (∫⁻ w in Metric.ball x (5 * R₀ * r), ENNReal.ofReal (‖x - w‖ ^ (1 - (n : ℝ))) ∂μ) :=
            add_le_add (lintegral_mono_set hS_sub_z) (lintegral_mono_set hS_sub_x)
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * n) * A * (5 * R₀ * r)) +
              ENNReal.ofReal ((2 : ℝ) ^ (2 * n) * A * (5 * R₀ * r)) :=
            add_le_add (setLIntegral_rpow_one_sub_le hn2 hμ z h5pos)
              (setLIntegral_rpow_one_sub_le hn2 hμ x h5pos)
        _ ≤ ENNReal.ofReal (2 * C_G * r) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hCG : (2 : ℝ) ^ (2 * n) * A * (5 * R₀) ≤ C_G := le_max_left _ _
            nlinarith
  have hnear_K :
      ∫⁻ w in S, ENNReal.ofReal |⟪rieszLayerKernel n (z₁ - w), z - x⟫| ∂μ ≤
        ENNReal.ofReal (C_av * R₀ * r) := by
    have hpt : ∀ w, ENNReal.ofReal |⟪rieszLayerKernel n (z₁ - w), z - x⟫| ≤
        ENNReal.ofReal (R₀ * r) * ENNReal.ofReal ‖rieszLayerKernel n (z₁ - w)‖ := fun w ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |⟪rieszLayerKernel n (z₁ - w), z - x⟫|
          ≤ ‖rieszLayerKernel n (z₁ - w)‖ * ‖z - x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖rieszLayerKernel n (z₁ - w)‖ * (R₀ * r) :=
            mul_le_mul_of_nonneg_left hzx (norm_nonneg _)
        _ = R₀ * r * ‖rieszLayerKernel n (z₁ - w)‖ := mul_comm _ _
    calc ∫⁻ w in S, ENNReal.ofReal |⟪rieszLayerKernel n (z₁ - w), z - x⟫| ∂μ
        ≤ ∫⁻ w in S, ENNReal.ofReal (R₀ * r) *
            ENNReal.ofReal ‖rieszLayerKernel n (z₁ - w)‖ ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (R₀ * r) *
            ∫⁻ w in S, ENNReal.ofReal ‖rieszLayerKernel n (z₁ - w)‖ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (R₀ * r) * ENNReal.ofReal C_av :=
          mul_le_mul_right hz₁_int _
      _ = ENNReal.ofReal (C_av * R₀ * r) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hnear : ∫⁻ w in S, ENNReal.ofReal |F w| ∂μ ≤
      ENNReal.ofReal ((C_av * R₀ + 2 * C_G) * r) := by
    have hpt : ∀ w, ENNReal.ofReal |F w| ≤
        ENNReal.ofReal |newtonKernel n (z - w) - newtonKernel n (x - w)| +
          ENNReal.ofReal |⟪rieszLayerKernel n (z₁ - w), z - x⟫| := fun w ↦ by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
    have hmeas1 : AEMeasurable
        (fun w ↦ ENNReal.ofReal |newtonKernel n (z - w) - newtonKernel n (x - w)|)
        (μ.restrict S) :=
      (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          ((measurable_newtonKernel.comp (measurable_const.sub measurable_id)).sub
            (measurable_newtonKernel.comp (measurable_const.sub measurable_id))))).aemeasurable
    calc ∫⁻ w in S, ENNReal.ofReal |F w| ∂μ
        ≤ (∫⁻ w in S, ENNReal.ofReal |newtonKernel n (z - w) - newtonKernel n (x - w)| ∂μ) +
          (∫⁻ w in S, ENNReal.ofReal |⟪rieszLayerKernel n (z₁ - w), z - x⟫| ∂μ) := by
          refine (lintegral_mono hpt).trans_eq ?_
          exact lintegral_add_left' hmeas1 _
      _ ≤ ENNReal.ofReal (2 * C_G * r) + ENNReal.ofReal (C_av * R₀ * r) :=
          add_le_add hnear_G hnear_K
      _ = ENNReal.ofReal ((C_av * R₀ + 2 * C_G) * r) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hfar : ∫⁻ w in Sᶜ, ENNReal.ofReal |F w| ∂μ ≤ ENNReal.ofReal (C_far * r) := by
    have hpt : ∀ w ∈ Sᶜ, ENNReal.ofReal |F w| ≤
        ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (R₀ * r) ^ 2) *
          ENNReal.ofReal (‖x - w‖ ^ (-(n : ℝ) - 1)) := fun w hw ↦ by
      have hxw_ge : 4 * R₀ * r ≤ ‖x - w‖ := by
        rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hw
        exact hw
      have hxw_pos : 0 < ‖x - w‖ := lt_of_lt_of_le (by positivity) hxw_ge
      have hxw_ne : x - w ≠ 0 := norm_pos_iff.mp hxw_pos
      have h2zx : 2 * ‖z - x‖ ≤ ‖x - w‖ := by linarith
      have htay := abs_newtonKernel_sub_taylor_le hn hxw_ne h2zx
      have hadd_eq : (x - w) + (z - x) = z - w := by abel
      rw [hadd_eq] at htay
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x - w‖ / 2 ≤ ‖((1 - t) • z₁ + t • x) - w‖ := by
        intro t ht
        have heq : ((1 - t) • z₁ + t • x) - w = (x - w) + (1 - t) • (z₁ - x) := by module
        rw [heq]
        have h1t : ‖(1 - t) • (z₁ - x)‖ ≤ r := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
          calc (1 - t) * ‖z₁ - x‖ ≤ 1 * r :=
                mul_le_mul (by linarith [ht.1]) hz₁x (norm_nonneg _) zero_le_one
            _ = r := one_mul r
        have htri : ‖x - w‖ ≤ ‖(x - w) + (1 - t) • (z₁ - x)‖ + ‖(1 - t) • (z₁ - x)‖ := by
          simpa [add_sub_cancel_right] using
            norm_sub_le ((x - w) + (1 - t) • (z₁ - x)) ((1 - t) • (z₁ - x))
        have hr_le : r ≤ ‖x - w‖ / 2 := by nlinarith
        linarith
      have hKdiff := norm_rieszLayerKernel_sub_le_of_segment_dist (half_pos hxw_pos) hseg
      have hpow_half : (‖x - w‖ / 2) ^ (-(n : ℝ) - 1) =
          (2 : ℝ) ^ (n + 1) * ‖x - w‖ ^ (-(n : ℝ) - 1) := by
        rw [div_eq_mul_inv, Real.mul_rpow hxw_pos.le (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        have hexp : -(-(n : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast, mul_comm]
      rw [hpow_half] at hKdiff
      have hsplit : F w = (newtonKernel n (z - w) - newtonKernel n (x - w) -
          ⟪rieszLayerKernel n (x - w), z - x⟫) +
          ⟪rieszLayerKernel n (x - w) - rieszLayerKernel n (z₁ - w), z - x⟫ := by
        dsimp only [F]
        rw [inner_sub_left]
        ring
      have hF_le : |F w| ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (R₀ * r) ^ 2 *
          ‖x - w‖ ^ (-(n : ℝ) - 1) := by
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        have hterm1 : |newtonKernel n (z - w) - newtonKernel n (x - w) -
            ⟪rieszLayerKernel n (x - w), z - x⟫| ≤
            ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (R₀ * r) ^ 2 * ‖x - w‖ ^ (-(n : ℝ) - 1) := by
          refine htay.trans ?_
          have hsq : ‖z - x‖ ^ 2 ≤ (R₀ * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzx 2
          gcongr
        have hterm2 : |⟪rieszLayerKernel n (x - w) - rieszLayerKernel n (z₁ - w), z - x⟫| ≤
            ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (R₀ * r) ^ 2 * ‖x - w‖ ^ (-(n : ℝ) - 1) := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          have hxz₁ : ‖x - z₁‖ ≤ R₀ * r := by
            rw [norm_sub_rev]
            exact hz₁x.trans (by nlinarith)
          calc ‖rieszLayerKernel n (x - w) - rieszLayerKernel n (z₁ - w)‖ * ‖z - x‖
              ≤ (((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * ‖x - w‖ ^ (-(n : ℝ) - 1)) * ‖x - z₁‖) *
                  (R₀ * r) :=
                mul_le_mul hKdiff hzx (norm_nonneg _) (by positivity)
            _ ≤ (((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * ‖x - w‖ ^ (-(n : ℝ) - 1)) * (R₀ * r)) *
                  (R₀ * r) := by gcongr
            _ = ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (R₀ * r) ^ 2 *
                  ‖x - w‖ ^ (-(n : ℝ) - 1) := by ring
        calc |newtonKernel n (z - w) - newtonKernel n (x - w) -
                ⟪rieszLayerKernel n (x - w), z - x⟫| +
              |⟪rieszLayerKernel n (x - w) - rieszLayerKernel n (z₁ - w), z - x⟫|
            ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (R₀ * r) ^ 2 * ‖x - w‖ ^ (-(n : ℝ) - 1) +
              ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (R₀ * r) ^ 2 * ‖x - w‖ ^ (-(n : ℝ) - 1) :=
              add_le_add hterm1 hterm2
          _ = ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (R₀ * r) ^ 2 * ‖x - w‖ ^ (-(n : ℝ) - 1) := by
              rw [pow_succ]; ring
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hF_le
    calc ∫⁻ w in Sᶜ, ENNReal.ofReal |F w| ∂μ
        ≤ ∫⁻ w in Sᶜ, ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (R₀ * r) ^ 2) *
            ENNReal.ofReal (‖x - w‖ ^ (-(n : ℝ) - 1)) ∂μ :=
          setLIntegral_mono' hS_meas.compl hpt
      _ = ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (R₀ * r) ^ 2) *
            ∫⁻ w in Sᶜ, ENNReal.ofReal (‖x - w‖ ^ (-(n : ℝ) - 1)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (R₀ * r) ^ 2) *
            ENNReal.ofReal (2 * (2 : ℝ) ^ n * A * (4 * R₀ * r)⁻¹) :=
          mul_le_mul_right (setLIntegral_rpow_neg_succ_le hμ x (by positivity : 0 < 4 * R₀ * r)) _
      _ ≤ ENNReal.ofReal (C_far * r) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [C_far]
          have h4inv : (R₀ * r) ^ 2 * (4 * R₀ * r)⁻¹ = (1 / 4 : ℝ) * R₀ * r := by
            have hne : R₀ * r ≠ 0 := by positivity
            field_simp [hne]
          have hEq : ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (R₀ * r) ^ 2 *
              (2 * (2 : ℝ) ^ n * A * (4 * R₀ * r)⁻¹) =
              ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (2 * (2 : ℝ) ^ n * A) *
                ((R₀ * r) ^ 2 * (4 * R₀ * r)⁻¹) := by ring
          rw [hEq, h4inv]
          have hpos' : 0 ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (2 * (2 : ℝ) ^ n * A) * R₀ * r := by
            positivity
          linarith
  have htotal : ∫⁻ w, ENNReal.ofReal |F w| ∂μ ≤ ENNReal.ofReal (M * r) := by
    rw [← lintegral_add_compl _ hS_meas]
    refine (add_le_add hnear hfar).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [M]
    ring
  have hF_abs_meas : AEStronglyMeasurable (fun w ↦ |F w|) μ := by
    have hint_z := integrable_rieszPotentialIntegrand hn hμ hδ₀ hz₀ z
    have hint_x := integrable_rieszPotentialIntegrand hn hμ hδ₀ hz₀ x
    have hint_V := integrable_rieszDiff_of_measure_ball_zero hμ (lt_min hδ₀ hδ₁)
      (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₁_null)
      (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) hz₀)
    have hint_in : Integrable
        (fun w ↦ ⟪rieszLayerKernel n (z₁ - w) - rieszLayerKernel n (z₀ - w), z - x⟫) μ := by
      have hc := (innerSL ℝ (z - x)).integrable_comp hint_V
      have h1 : Integrable
          (fun w ↦ ⟪z - x, rieszLayerKernel n (z₁ - w) - rieszLayerKernel n (z₀ - w)⟫) μ := by
        simpa only [Function.comp_def, innerSL_apply_apply] using hc
      exact h1.congr (ae_of_all _ fun w ↦ real_inner_comm _ _)
    have hF_eq : F = fun w ↦ (rieszPotentialIntegrand n z₀ z w -
        rieszPotentialIntegrand n z₀ x w) -
        ⟪rieszLayerKernel n (z₁ - w) - rieszLayerKernel n (z₀ - w), z - x⟫ := by
      funext w
      have hI : ∀ a, rieszPotentialIntegrand n z₀ a w =
          newtonKernel n (a - w) - newtonKernel n (z₀ - w) -
            ⟪rieszLayerKernel n (z₀ - w), a - z₀⟫ := fun _ ↦ rfl
      dsimp only [F]
      rw [hI z, hI x, inner_sub_left]
      have hsub_in : ⟪rieszLayerKernel n (z₀ - w), z - z₀⟫ -
          ⟪rieszLayerKernel n (z₀ - w), x - z₀⟫ =
          ⟪rieszLayerKernel n (z₀ - w), z - x⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      linarith
    rw [hF_eq]
    exact ((hint_z.sub hint_x).sub hint_in).aestronglyMeasurable.norm
  calc |∫ w, F w ∂μ|
      ≤ ∫ w, |F w| ∂μ := abs_integral_le_integral_abs
    _ = (∫⁻ w, ENNReal.ofReal |F w| ∂μ).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w ↦ abs_nonneg (F w)) hF_abs_meas
    _ ≤ (ENNReal.ofReal (M * r)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
    _ = M * r := ENNReal.toReal_ofReal (by positivity)

/-- **Distributional Laplacian identity for the renormalized Newtonian potential**:
for every $\varphi \in C^2_c(\mathbb{R}^{n+1})$,
$$\int_{\mathbb{R}^{n+1}} \Psi(x) \sum_{k=0}^n \partial_{e_k}^2 \varphi(x)\,dx
  = c_n \int \varphi\,d\mu.$$ -/
lemma integral_rieszPotential_laplacian_eq {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    (hμ_supp : ∀ x ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball x δ) = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    ∫ x, rieszPotential n μ z₀ x *
        (∑ k : Fin (n + 1), fderiv ℝ (fun y ↦ fderiv ℝ φ y (b k)) x (b k)) ∂volume =
      divConst n * ∫ y, φ y ∂μ := by
  intro b
  have hΨ_cont : Continuous (rieszPotential n μ z₀) := continuous_rieszPotential hn hμ hδ₀ hz₀
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdk : ∀ k : Fin (n + 1), ContDiff ℝ 1 (fun y ↦ fderiv ℝ φ y (b k)) := fun k ↦
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdkc : ∀ k : Fin (n + 1), HasCompactSupport (fun y ↦ fderiv ℝ φ y (b k)) := fun k ↦
    hφc.fderiv_apply (𝕜 := ℝ) (b k)
  have hd2k : ∀ k : Fin (n + 1),
      Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y (b k)) x (b k)) := fun k ↦
    ((hdk k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd2kc : ∀ k : Fin (n + 1),
      HasCompactSupport (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y (b k)) x (b k)) := fun k ↦
    (hdkc k).fderiv_apply (𝕜 := ℝ) (b k)
  have hint_lhs : ∀ k : Fin (n + 1),
      Integrable (fun x ↦ rieszPotential n μ z₀ x *
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (b k)) x (b k)) volume := fun k ↦
    (hΨ_cont.mul (hd2k k)).integrable_of_hasCompactSupport ((hd2kc k).mul_left)
  have hstep : ∀ k : Fin (n + 1),
      ∫ x, rieszPotential n μ z₀ x * fderiv ℝ (fun y ↦ fderiv ℝ φ y (b k)) x (b k) ∂volume =
        - ∫ x, ⟪rieszDiff n μ x z₀, b k⟫ * fderiv ℝ φ x (b k) ∂volume := fun k ↦
    integral_rieszPotential_fderiv_eq hn hμ hE_closed hE_haus hμ_supp hδ₀ hz₀
      (b k) (b.orthonormal.1 k) (hdk k) (hdkc k)
  obtain ⟨R, hR_pos, hsupp⟩ : ∃ R > 0, tsupport φ ⊆ Metric.ball 0 R := by
    obtain ⟨R₀, hR₀⟩ := hφc.isBounded.subset_ball 0
    exact ⟨max R₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  have hV_int := integrableOn_rieszDiff_ball hμ hδ₀ hz₀ 0 hR_pos
  have hint_rhs : ∀ k : Fin (n + 1),
      Integrable (fun x ↦ ⟪rieszDiff n μ x z₀, b k⟫ * fderiv ℝ φ x (b k)) volume := fun k ↦ by
    obtain ⟨M, hM⟩ := ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm
      |>.bounded_above_of_compact_support (hdkc k).norm
    have hM' : ∀ x, ‖fderiv ℝ φ x (b k)‖ ≤ M := fun x ↦ by simpa [norm_norm] using hM x
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
    have hind_eq : (fun x ↦ ⟪rieszDiff n μ x z₀, b k⟫ * fderiv ℝ φ x (b k)) =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).indicator
          (fun x ↦ ⟪rieszDiff n μ x z₀, b k⟫ * fderiv ℝ φ x (b k)) := by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R
      · rw [Set.indicator_of_mem hx]
      · have hzero : fderiv ℝ φ x (b k) = 0 := by
          have hnot : x ∉ tsupport (fun y ↦ fderiv ℝ φ y (b k)) := fun hm ↦
            hx (hsupp (tsupport_fderiv_apply_subset (𝕜 := ℝ) (b k) hm))
          exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ φ y (b k)) hnot
        rw [Set.indicator_of_notMem hx, hzero, mul_zero]
    rw [hind_eq, integrable_indicator_iff measurableSet_ball]
    have hmeas : AEStronglyMeasurable
        (fun x ↦ ⟪rieszDiff n μ x z₀, b k⟫ * fderiv ℝ φ x (b k))
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)) :=
      (continuous_inner.comp_aestronglyMeasurable
        (hV_int.aestronglyMeasurable.prodMk aestronglyMeasurable_const)).mul
        ((hdk k).continuous.aestronglyMeasurable)
    refine (hV_int.norm.const_mul M).mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul]
    calc ‖⟪rieszDiff n μ x z₀, b k⟫‖ * ‖fderiv ℝ φ x (b k)‖
        ≤ (‖rieszDiff n μ x z₀‖ * ‖b k‖) * M :=
          mul_le_mul (norm_inner_le_norm _ _) (hM' x) (norm_nonneg _) (by positivity)
      _ = M * ‖rieszDiff n μ x z₀‖ := by rw [b.orthonormal.1 k, mul_one, mul_comm]
  have hsum_eq : ∀ x,
      ∑ k : Fin (n + 1), ⟪rieszDiff n μ x z₀, b k⟫ * fderiv ℝ φ x (b k) =
        fderiv ℝ φ x (rieszDiff n μ x z₀) := fun x ↦ by
    have hexp : rieszDiff n μ x z₀ =
        ∑ k : Fin (n + 1), ⟪b k, rieszDiff n μ x z₀⟫ • b k := (b.sum_repr' _).symm
    conv_rhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, real_inner_comm]
  calc ∫ x, rieszPotential n μ z₀ x *
          (∑ k : Fin (n + 1), fderiv ℝ (fun y ↦ fderiv ℝ φ y (b k)) x (b k)) ∂volume
      = ∫ x, ∑ k : Fin (n + 1), rieszPotential n μ z₀ x *
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (b k)) x (b k) ∂volume := by
        simp_rw [Finset.mul_sum]
    _ = ∑ k : Fin (n + 1), ∫ x, rieszPotential n μ z₀ x *
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (b k)) x (b k) ∂volume :=
        integral_finsetSum _ fun k _ ↦ hint_lhs k
    _ = ∑ k : Fin (n + 1), - ∫ x, ⟪rieszDiff n μ x z₀, b k⟫ * fderiv ℝ φ x (b k) ∂volume :=
        Finset.sum_congr rfl fun k _ ↦ hstep k
    _ = - ∑ k : Fin (n + 1), ∫ x, ⟪rieszDiff n μ x z₀, b k⟫ * fderiv ℝ φ x (b k) ∂volume := by
        rw [Finset.sum_neg_distrib]
    _ = - ∫ x, ∑ k : Fin (n + 1), ⟪rieszDiff n μ x z₀, b k⟫ * fderiv ℝ φ x (b k) ∂volume := by
        rw [integral_finsetSum _ fun k _ ↦ hint_rhs k]
    _ = - ∫ x, fderiv ℝ φ x (rieszDiff n μ x z₀) ∂volume := by simp_rw [hsum_eq]
    _ = divConst n * ∫ y, φ y ∂μ := by
        rw [integral_fderiv_rieszDiff_eq hμ hδ₀ hz₀ hφ1 hφc]; ring

/-- Half-space Green formula for a linear function `y ↦ ⟪w, y⟫`: for any unit vector `ν` and
`φ ∈ C^2_c(ℝ^{n+1})`, integrating `⟪w, y⟫ Δφ(y)` over the half-space `{⟪y, -ν⟫ < 0}` gives
`∫_{⟪y, ν⟫ = 0} (⟪w, ν⟫ φ(y) - ⟪w, y⟫ ∂_ν φ(y)) dμHE[n]`. -/
lemma setIntegral_inner_mul_laplacian_halfSpace_eq
    {w ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    ∫ y in {y | ⟪y, -ν⟫ < 0}, ⟪w, y⟫ *
        (∑ k : Fin (n + 1), fderiv ℝ (fun u ↦ fderiv ℝ φ u (b k)) y (b k)) ∂volume =
      ∫ y in {y | ⟪y, ν⟫ = 0}, (⟪w, ν⟫ * φ y - ⟪w, y⟫ * fderiv ℝ φ y ν)
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] := by
  intro b
  let gradφ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ ∑ k : Fin (n + 1), fderiv ℝ φ y (b k) • b k
  let F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ ⟪w, y⟫ • gradφ y - φ y • w
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hgrad_c1 : ContDiff ℝ 1 gradφ :=
    ContDiff.sum fun k _ ↦ ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).smul contDiff_const
  have hF_c1 : ContDiff ℝ 1 F :=
    (contDiff_const.inner ℝ contDiff_id).smul hgrad_c1 |>.sub (hφ1.smul contDiff_const)
  have hF_supp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hφc fun y hy ↦ by
      by_contra hnot
      have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hgrad0 : gradφ y = 0 := Finset.sum_eq_zero fun k _ ↦ by
        have h0 : fderiv ℝ φ y (b k) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun u ↦ fderiv ℝ φ u (b k))
            fun hm ↦ hnot (tsupport_fderiv_apply_subset (𝕜 := ℝ) (b k) hm)
        rw [h0, zero_smul]
      exact hy (by simp [F, hgrad0, hφ0])
  have hgrad_inner : ∀ y u, ⟪gradφ y, u⟫ = fderiv ℝ φ y u := fun y u ↦ by
    dsimp only [gradφ]
    rw [sum_inner]
    have hu : u = ∑ k : Fin (n + 1), ⟪b k, u⟫ • b k := (b.sum_repr' u).symm
    conv_rhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, map_smul, smul_eq_mul, mul_comm]
  have htr : ∀ y, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (fderiv ℝ F y : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))) =
      ⟪w, y⟫ * ∑ k : Fin (n + 1), fderiv ℝ (fun u ↦ fderiv ℝ φ u (b k)) y (b k) := fun y ↦ by
    rw [LinearMap.trace_eq_sum_inner _ b]
    have hterm : ∀ k : Fin (n + 1),
        ⟪b k, fderiv ℝ F y (b k)⟫ =
          ⟪w, y⟫ * fderiv ℝ (fun u ↦ fderiv ℝ φ u (b k)) y (b k) := fun k ↦ by
      have hcoord : (fun u ↦ ⟪b k, F u⟫) =
          fun u ↦ ⟪w, u⟫ * fderiv ℝ φ u (b k) - φ u * ⟪w, b k⟫ := by
        funext u
        dsimp only [F]
        rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm (gradφ u) (b k),
          hgrad_inner, real_inner_comm w (b k)]
      have hd1 : HasFDerivAt (fun u ↦ ⟪b k, F u⟫)
          ((innerSL ℝ (b k)).comp (fderiv ℝ F y)) y :=
        (innerSL ℝ (b k)).hasFDerivAt.comp y (hF_c1.differentiable one_ne_zero y).hasFDerivAt
      have hlin : HasFDerivAt (fun u ↦ ⟪w, u⟫) (innerSL ℝ w) y := (innerSL ℝ w).hasFDerivAt
      have hdk_diff : DifferentiableAt ℝ (fun u ↦ fderiv ℝ φ u (b k)) y :=
        ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
          one_ne_zero y
      have hd2 := ((hlin.mul hdk_diff.hasFDerivAt).sub
        ((hφ1.differentiable one_ne_zero y).hasFDerivAt.mul_const ⟪w, b k⟫)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ congrFun hcoord u)
      have hfeq := congrArg (fun L ↦ L (b k)) (hd1.unique hd2)
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        sub_apply, add_apply, smul_apply, smul_eq_mul] at hfeq
      linarith
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  have hν_neg : ‖-ν‖ = 1 := by simpa using hν
  have hdiv := TauCeti.setIntegral_setOf_inner_lt_trace_fderiv hν_neg 0 hF_c1 hF_supp
  simp_rw [htr] at hdiv
  have hH_eq : {y : EuclideanSpace ℝ (Fin (n + 1)) | ⟪y, -ν⟫ = 0} =
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ⟪y, ν⟫ = 0} := by
    ext y; simp [inner_neg_right]
  rw [hdiv, hH_eq]
  refine setIntegral_congr_fun (isClosed_eq (continuous_id.inner continuous_const)
    continuous_const).measurableSet fun y _ ↦ ?_
  dsimp only [F]
  rw [inner_neg_right, inner_sub_left, inner_smul_left, inner_smul_left, hgrad_inner]
  simp only [conj_trivial]
  ring

/-- Every point of the reduced boundary of a set belongs to its closure. -/
lemma mem_closure_of_mem_reducedBoundary (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ TauCeti.reducedBoundary volume Ω U) : x ∈ closure U := by
  have hfin2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hdens := TauCeti.hasDensityAt_of_mem_reducedBoundary hfin2 hx
  rw [TauCeti.hasDensityAt_iff] at hdens
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt : (4 : ℝ≥0∞)⁻¹ < (1 / 2 : ℝ≥0∞) := by
    rw [one_div]; exact ENNReal.inv_lt_inv.mpr (by norm_num)
  have hev := (hdens.eventually (Ioi_mem_nhds hlt)).and
    (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ hr) |>.and
    (nhdsWithin_le_nhds (Iio_mem_nhds hε))
  obtain ⟨r, ⟨hdens_gt, _hr_pos⟩, hr_lt⟩ := hev.exists
  have hne : (U ∩ Metric.closedBall x r).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty, ENNReal.zero_div] at hdens_gt
    exact not_lt_zero hdens_gt
  obtain ⟨y, hyU, hyB⟩ := hne
  exact ⟨y, hyU, lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_comm] using hyB) hr_lt⟩

/-- Blow-up limit of `c_n r^{-n} ∫ φ((w - x)/r) dμ` at any paired reduced-boundary point
`x ∈ ∂* U_i ∩ ∂* U_j` with opposite outer normals `ν_j = -ν_i`. -/
lemma tendsto_rescaled_integral_of_paired_reducedBoundary {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    (hμ_supp : ∀ w ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball w δ) = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    {R : ℝ} {U_i U_j : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hUi_open : IsOpen U_i) (hUj_open : IsOpen U_j)
    (hUi_sub : U_i ⊆ Eᶜ) (_hUj_sub : U_j ⊆ Eᶜ)
    {v_i v_j : EuclideanSpace ℝ (Fin (n + 1))} {c_i c_j : ℝ}
    (hVi : ∀ w ∈ U_i, rieszDiff n μ w z₀ = v_i)
    (hΨi : ∀ w ∈ closure U_i, rieszPotential n μ z₀ w = c_i + ⟪v_i, w⟫)
    (hΨj : ∀ w ∈ closure U_j, rieszPotential n μ z₀ w = c_j + ⟪v_j, w⟫)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hxi : x ∈ TauCeti.reducedBoundary volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ U_i)
    (hxj : x ∈ TauCeti.reducedBoundary volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ U_j)
    (hν_opp : TauCeti.outerNormal volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ U_j x =
      -TauCeti.outerNormal volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ U_i x)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let ν := TauCeti.outerNormal volume Ω U_i x
    Tendsto (fun r : ℝ ↦ divConst n * r ^ (-(n : ℝ)) * ∫ w, φ (r⁻¹ • (w - x)) ∂μ)
      (𝓝[>] 0)
      (𝓝 (∫ y in {y | ⟪y, ν⟫ = 0},
        (⟪v_j - v_i, ν⟫ * φ y - ⟪v_j - v_i, y⟫ * fderiv ℝ φ y ν)
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1])) := by
  intro Ω ν
  have hν : ‖ν‖ = 1 := TauCeti.norm_outerNormal hxi
  have hfin2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hx_cl_i : x ∈ closure U_i := mem_closure_of_mem_reducedBoundary hn hxi
  have hx_cl_j : x ∈ closure U_j := mem_closure_of_mem_reducedBoundary hn hxj
  obtain ⟨R₀, hR₀_ge, hsupp_φ⟩ : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ tsupport φ ⊆ Metric.closedBall 0 R₀ := by
    obtain ⟨r₀, hr₀⟩ := hφc.isBounded.subset_closedBall 0
    exact ⟨max r₀ 1, le_max_right _ _,
      hr₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  have hR₀_pos : 0 < R₀ := by linarith
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let lapφ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ ∑ k : Fin (n + 1), fderiv ℝ (fun u ↦ fderiv ℝ φ u (b k)) y (b k)
  have hlap_cont : Continuous lapφ :=
    (ContDiff.sum fun k _ ↦ (((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).fderiv_right (m := 0) le_rfl).clm_apply contDiff_const).continuous
  have hlap_supp : HasCompactSupport lapφ :=
    HasCompactSupport.of_support_subset_isCompact hφc fun y hy ↦ by
      by_contra hnot
      refine hy (Finset.sum_eq_zero fun k _ ↦ ?_)
      have hnot2 : y ∉ tsupport (fun u ↦ fderiv ℝ (fun v ↦ fderiv ℝ φ v (b k)) u (b k)) :=
        fun hm ↦ hnot ((tsupport_fderiv_apply_subset (𝕜 := ℝ) (b k)).trans
          (tsupport_fderiv_apply_subset (𝕜 := ℝ) (b k)) hm)
      exact image_eq_zero_of_notMem_tsupport
        (f := fun u ↦ fderiv ℝ (fun v ↦ fderiv ℝ φ v (b k)) u (b k)) hnot2
  have hlap_zero_out : ∀ y, y ∉ Metric.closedBall 0 R₀ → lapφ y = 0 := fun y hy ↦ by
    dsimp only [lapφ]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : y ∉ tsupport (fun u ↦ fderiv ℝ (fun v ↦ fderiv ℝ φ v (b k)) u (b k)) := fun hm ↦
      hy (hsupp_φ ((tsupport_fderiv_apply_subset (𝕜 := ℝ) (b k)).trans
        (tsupport_fderiv_apply_subset (𝕜 := ℝ) (b k)) hm))
    exact image_eq_zero_of_notMem_tsupport
      (f := fun u ↦ fderiv ℝ (fun v ↦ fderiv ℝ φ v (b k)) u (b k)) hnot
  obtain ⟨M_lap, hM_lap_pos, hM_lap⟩ : ∃ M_lap > 0, ∀ y, |lapφ y| ≤ M_lap := by
    obtain ⟨C, hC⟩ := hlap_cont.norm.bounded_above_of_compact_support hlap_supp.norm
    exact ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun y ↦ (by simpa [Real.norm_eq_abs] using hC y : |lapφ y| ≤ C).trans (le_max_left _ _)⟩
  let Ψ_r : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun r y ↦
    (rieszPotential n μ z₀ (x + r • y) - rieszPotential n μ z₀ x) / r - ⟪v_i, y⟫
  have hrescale_id : ∀ r > 0,
      divConst n * r ^ (-(n : ℝ)) * ∫ w, φ (r⁻¹ • (w - x)) ∂μ =
        ∫ y, Ψ_r r y * lapφ y ∂volume := fun r hr ↦ by
    let φ_r : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ φ (r⁻¹ • (z - x))
    have haff : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ r⁻¹ • (z - x)) :=
      (contDiff_id.sub contDiff_const).const_smul r⁻¹
    have hφr_c2 : ContDiff ℝ 2 φ_r := hφ.comp haff
    have hφr_supp : HasCompactSupport φ_r :=
      hφc.comp_homeomorph ((Homeomorph.subRight x).trans
        (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).unit))
    have hlap_r : ∀ z,
        (∑ k : Fin (n + 1), fderiv ℝ (fun u ↦ fderiv ℝ φ_r u (b k)) z (b k)) =
          r⁻¹ ^ 2 * lapφ (r⁻¹ • (z - x)) := fun z ↦ by
      have hlin_all : ∀ u, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ r⁻¹ • (w - x))
          (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) u := fun u ↦ by
        have h1 : HasFDerivAt
            (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦
              (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (w - x))
            ((r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).comp
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))) u :=
          (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).hasFDerivAt.comp u
            ((hasFDerivAt_id u).sub_const x)
        simpa [ContinuousLinearMap.comp_id] using h1
      have hd1 : ∀ k u, fderiv ℝ φ_r u (b k) = r⁻¹ * fderiv ℝ φ (r⁻¹ • (u - x)) (b k) := by
        intro k u
        have hcomp : HasFDerivAt φ_r
            ((fderiv ℝ φ (r⁻¹ • (u - x))).comp
              (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))) u :=
          ((hφ.of_le (by norm_num)).differentiable one_ne_zero
            (r⁻¹ • (u - x))).hasFDerivAt.comp u (hlin_all u)
        rw [hcomp.fderiv]
        simp [smul_eq_mul]
      have hd2 : ∀ k, fderiv ℝ (fun u ↦ fderiv ℝ φ_r u (b k)) z (b k) =
          r⁻¹ ^ 2 * fderiv ℝ (fun w ↦ fderiv ℝ φ w (b k)) (r⁻¹ • (z - x)) (b k) := fun k ↦ by
        have heq : (fun u ↦ fderiv ℝ φ_r u (b k)) =
            fun u ↦ r⁻¹ * fderiv ℝ φ (r⁻¹ • (u - x)) (b k) := funext (hd1 k)
        rw [heq]
        have hdk_diff : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ w (b k)) (r⁻¹ • (z - x)) :=
          ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
            one_ne_zero _
        have hcomp0 := (hdk_diff.hasFDerivAt.comp z (hlin_all z)).const_mul r⁻¹
        have hcomp : HasFDerivAt (fun u ↦ r⁻¹ * fderiv ℝ φ (r⁻¹ • (u - x)) (b k))
            (r⁻¹ • ((fderiv ℝ (fun w ↦ fderiv ℝ φ w (b k)) (r⁻¹ • (z - x))).comp
              (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))))) z :=
          hcomp0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        rw [hcomp.fderiv]
        simp [sq, mul_assoc]
      dsimp only [lapφ]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hd2 k
    have haff_zero : ∫ z, (rieszPotential n μ z₀ x + ⟪v_i, z - x⟫) *
        (∑ k : Fin (n + 1), fderiv ℝ (fun u ↦ fderiv ℝ φ_r u (b k)) z (b k)) ∂volume = 0 := by
      let gradφr : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
        fun z ↦ ∑ k : Fin (n + 1), fderiv ℝ φ_r z (b k) • b k
      let G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
        fun z ↦ (rieszPotential n μ z₀ x + ⟪v_i, z - x⟫) • gradφr z - φ_r z • v_i
      have hG_c1 : ContDiff ℝ 1 G :=
        (contDiff_const.add (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))).smul
          (ContDiff.sum fun k _ ↦ ((hφr_c2.fderiv_right (m := 1) (by norm_num)).clm_apply
            contDiff_const).smul contDiff_const) |>.sub
          ((hφr_c2.of_le (by norm_num)).smul contDiff_const)
      have hG_supp : HasCompactSupport G :=
        HasCompactSupport.of_support_subset_isCompact hφr_supp fun y hy ↦ by
          by_contra hnot
          have hφ0 : φ_r y = 0 := image_eq_zero_of_notMem_tsupport hnot
          have hgrad0 : gradφr y = 0 := Finset.sum_eq_zero fun k _ ↦ by
            have h0 : fderiv ℝ φ_r y (b k) = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun u ↦ fderiv ℝ φ_r u (b k))
                fun hm ↦ hnot (tsupport_fderiv_apply_subset (𝕜 := ℝ) (b k) hm)
            rw [h0, zero_smul]
          exact hy (by simp [G, hgrad0, hφ0])
      have htrG : ∀ z, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ G z : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (n + 1))) =
          (rieszPotential n μ z₀ x + ⟪v_i, z - x⟫) *
            ∑ k : Fin (n + 1), fderiv ℝ (fun u ↦ fderiv ℝ φ_r u (b k)) z (b k) := fun z ↦ by
        rw [LinearMap.trace_eq_sum_inner _ b]
        have hterm : ∀ k : Fin (n + 1),
            ⟪b k, fderiv ℝ G z (b k)⟫ =
              (rieszPotential n μ z₀ x + ⟪v_i, z - x⟫) *
                fderiv ℝ (fun u ↦ fderiv ℝ φ_r u (b k)) z (b k) := fun k ↦ by
          have hcoord : (fun u ↦ ⟪b k, G u⟫) =
              fun u ↦ (rieszPotential n μ z₀ x + ⟪v_i, u - x⟫) * fderiv ℝ φ_r u (b k) -
                φ_r u * ⟪v_i, b k⟫ := by
            funext u; dsimp only [G]
            rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm v_i (b k)]
            have hgiu : ⟪b k, gradφr u⟫ = fderiv ℝ φ_r u (b k) := by
              rw [real_inner_comm]; dsimp only [gradφr]; rw [sum_inner]
              have : ∀ j : Fin (n + 1), ⟪fderiv ℝ φ_r u (b j) • b j, b k⟫ =
                  if j = k then fderiv ℝ φ_r u (b k) else 0 := fun j ↦ by
                rw [real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal j k]
                split_ifs with hjk
                · subst hjk; ring
                · ring
              simp [this]
            rw [hgiu]
          have hd1 : HasFDerivAt (fun u ↦ ⟪b k, G u⟫)
              ((innerSL ℝ (b k)).comp (fderiv ℝ G z)) z :=
            (innerSL ℝ (b k)).hasFDerivAt.comp z (hG_c1.differentiable one_ne_zero z).hasFDerivAt
          have hlin : HasFDerivAt (fun u ↦ rieszPotential n μ z₀ x + ⟪v_i, u - x⟫)
              (innerSL ℝ v_i) z := by
            simpa using (((innerSL ℝ v_i).hasFDerivAt.comp z
              ((hasFDerivAt_id z).sub_const x)).const_add (rieszPotential n μ z₀ x))
          have hdk_diff : DifferentiableAt ℝ (fun u ↦ fderiv ℝ φ_r u (b k)) z :=
            ((hφr_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
              one_ne_zero z
          have hd2 := ((hlin.mul hdk_diff.hasFDerivAt).sub
            (((hφr_c2.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt.mul_const
              ⟪v_i, b k⟫)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ congrFun hcoord u)
          have hfeq := congrArg (fun L ↦ L (b k)) (hd1.unique hd2)
          simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            sub_apply, add_apply, smul_apply, smul_eq_mul] at hfeq
          linarith
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hterm k
      have h0 := integral_trace_fderiv_eq_zero hG_c1 hG_supp
      simp_rw [htrG] at h0
      exact h0
    have hlap_id := integral_rieszPotential_laplacian_eq hn hμ hE_closed hE_haus hμ_supp
      hδ₀ hz₀ hφr_c2 hφr_supp
    have hΨ_cont := continuous_rieszPotential hn hμ hδ₀ hz₀
    have hlapr_cont : Continuous (fun z ↦ ∑ k : Fin (n + 1),
        fderiv ℝ (fun u ↦ fderiv ℝ φ_r u (b k)) z (b k)) :=
      (ContDiff.sum fun k _ ↦ (((hφr_c2.fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const).fderiv_right (m := 0) le_rfl).clm_apply contDiff_const).continuous
    have hlapr_supp : HasCompactSupport (fun z ↦ ∑ k : Fin (n + 1),
        fderiv ℝ (fun u ↦ fderiv ℝ φ_r u (b k)) z (b k)) :=
      HasCompactSupport.of_support_subset_isCompact hφr_supp fun y hy ↦ by
        by_contra hnot
        refine hy (Finset.sum_eq_zero fun k _ ↦ ?_)
        have hnot2 : y ∉ tsupport (fun u ↦ fderiv ℝ (fun v ↦ fderiv ℝ φ_r v (b k)) u (b k)) :=
          fun hm ↦ hnot ((tsupport_fderiv_apply_subset (𝕜 := ℝ) (b k)).trans
            (tsupport_fderiv_apply_subset (𝕜 := ℝ) (b k)) hm)
        exact image_eq_zero_of_notMem_tsupport
          (f := fun u ↦ fderiv ℝ (fun v ↦ fderiv ℝ φ_r v (b k)) u (b k)) hnot2
    have hint1 : Integrable (fun z ↦ rieszPotential n μ z₀ z *
        (∑ k : Fin (n + 1), fderiv ℝ (fun u ↦ fderiv ℝ φ_r u (b k)) z (b k))) volume :=
      (hΨ_cont.mul hlapr_cont).integrable_of_hasCompactSupport hlapr_supp.mul_left
    have hint2 : Integrable (fun z ↦ (rieszPotential n μ z₀ x + ⟪v_i, z - x⟫) *
        (∑ k : Fin (n + 1), fderiv ℝ (fun u ↦ fderiv ℝ φ_r u (b k)) z (b k))) volume :=
      ((continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))).mul
        hlapr_cont).integrable_of_hasCompactSupport hlapr_supp.mul_left
    have hdiff_eq : divConst n * ∫ w, φ_r w ∂μ =
        ∫ z, (rieszPotential n μ z₀ z - rieszPotential n μ z₀ x - ⟪v_i, z - x⟫) *
          (r⁻¹ ^ 2 * lapφ (r⁻¹ • (z - x))) ∂volume := by
      rw [← hlap_id, ← sub_zero (∫ z, _ ∂volume), ← haff_zero, ← integral_sub hint1 hint2]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [hlap_r z]
      ring
    have hcov : ∫ z, (rieszPotential n μ z₀ z - rieszPotential n μ z₀ x - ⟪v_i, z - x⟫) *
          (r⁻¹ ^ 2 * lapφ (r⁻¹ • (z - x))) ∂volume =
        r ^ (n : ℝ) * ∫ y, Ψ_r r y * lapφ y ∂volume := by
      let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
        (rieszPotential n μ z₀ z - rieszPotential n μ z₀ x - ⟪v_i, z - x⟫) *
          (r⁻¹ ^ 2 * lapφ (r⁻¹ • (z - x)))
      change ∫ z, g z ∂volume = _
      rw [← integral_add_left_eq_self g x]
      have hsmul := Measure.integral_comp_smul_of_nonneg volume (fun y ↦ g (x + y)) r (hR := hr.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
      have hmul_eq : ∫ y, g (x + y) ∂volume = r ^ (n + 1) * ∫ y, g (x + r • y) ∂volume := by
        rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
      rw [hmul_eq, ← integral_const_mul]
      have hpt : ∀ y, r ^ (n + 1) * g (x + r • y) = r ^ (n : ℝ) * (Ψ_r r y * lapφ y) := fun y ↦ by
        dsimp only [g, Ψ_r]
        have hsub : x + r • y - x = r • y := by abel
        rw [hsub, inv_smul_smul₀ hr.ne', inner_smul_right, Real.rpow_natCast]
        have hrne : r ≠ 0 := hr.ne'
        rw [pow_succ]
        field_simp [hrne]
      simp_rw [hpt]
      rw [integral_const_mul]
    calc divConst n * r ^ (-(n : ℝ)) * ∫ w, φ_r w ∂μ
        = r ^ (-(n : ℝ)) * (divConst n * ∫ w, φ_r w ∂μ) := by ring
      _ = r ^ (-(n : ℝ)) * (r ^ (n : ℝ) * ∫ y, Ψ_r r y * lapφ y ∂volume) := by
          rw [hdiff_eq, hcov]
      _ = (r ^ (-(n : ℝ)) * r ^ (n : ℝ)) * ∫ y, Ψ_r r y * lapφ y ∂volume := by ring
      _ = ∫ y, Ψ_r r y * lapφ y ∂volume := by
          rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
  have hlim_eq := setIntegral_inner_mul_laplacian_halfSpace_eq (w := v_j - v_i) hν hφ hφc
  dsimp only at hlim_eq
  rw [← hlim_eq]
  let H_neg : Set (EuclideanSpace ℝ (Fin (n + 1))) := {y | ⟪y, ν⟫ < 0}
  let H_pos : Set (EuclideanSpace ℝ (Fin (n + 1))) := {y | ⟪y, -ν⟫ < 0}
  have hHp_meas : MeasurableSet H_pos :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  let L : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    H_pos.indicator (fun y ↦ ⟪v_j - v_i, y⟫)
  have hL_int : ∫ y, L y * lapφ y ∂volume = ∫ y in H_pos, ⟪v_j - v_i, y⟫ * lapφ y ∂volume := by
    have heq : (fun y ↦ L y * lapφ y) = H_pos.indicator (fun y ↦ ⟪v_j - v_i, y⟫ * lapφ y) := by
      funext y; dsimp only [L]
      by_cases hy : y ∈ H_pos <;> simp [hy]
    rw [heq, integral_indicator hHp_meas]
  rw [← hL_int]
  set M_blow : ℝ := 4 * (2 : ℝ) ^ (2 * n + 2) * (5 * R₀) * A * (4 * R₀) ^ n * R₀ +
    2 * max ((2 : ℝ) ^ (2 * n) * A * (5 * R₀)) (16 * A * (5 * R₀)) +
    ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (2 * (2 : ℝ) ^ n * A) * R₀
  set B_err : ℝ := (M_blow + ‖v_j - v_i‖ * R₀) * M_lap
  have hM_blow_nonneg : 0 ≤ M_blow := by
    have hA : 0 < A := hμ.1
    have h1 : 0 ≤ 4 * (2 : ℝ) ^ (2 * n + 2) * (5 * R₀) * A * (4 * R₀) ^ n * R₀ := by positivity
    have h2 : 0 ≤ 2 * max ((2 : ℝ) ^ (2 * n) * A * (5 * R₀)) (16 * A * (5 * R₀)) := by
      have : 0 ≤ (16 : ℝ) * A * (5 * R₀) := by positivity
      linarith [le_max_right ((2 : ℝ) ^ (2 * n) * A * (5 * R₀)) (16 * A * (5 * R₀))]
    have h3 : 0 ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 2) * (2 * (2 : ℝ) ^ n * A) * R₀ := by positivity
    linarith
  have hB_err_nonneg : 0 ≤ B_err := by positivity
  have hΔi : Tendsto (fun r : ℝ ↦ volume ((((fun y ↦ x + r • y) ⁻¹' U_i) ∆ H_neg) ∩
      Metric.closedBall 0 R₀)) (𝓝[>] 0) (𝓝 0) :=
    TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter
      hfin2 hxi (isCompact_closedBall 0 R₀)
  have hΔj : Tendsto (fun r : ℝ ↦ volume ((((fun y ↦ x + r • y) ⁻¹' U_j) ∆ H_pos) ∩
      Metric.closedBall 0 R₀)) (𝓝[>] 0) (𝓝 0) := by
    have h := TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter
      hfin2 hxj (isCompact_closedBall 0 R₀)
    simpa [H_pos, hν_opp] using h
  have hΔ_real : Tendsto (fun r : ℝ ↦
      B_err * (volume.real ((((fun y ↦ x + r • y) ⁻¹' U_i) ∆ H_neg) ∩ Metric.closedBall 0 R₀) +
        volume.real ((((fun y ↦ x + r • y) ⁻¹' U_j) ∆ H_pos) ∩ Metric.closedBall 0 R₀)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ volume.real
        ((((fun y ↦ x + r • y) ⁻¹' U_i) ∆ H_neg) ∩ Metric.closedBall 0 R₀)) (𝓝[>] 0) (𝓝 0) := by
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hΔi
    have h2 : Tendsto (fun r : ℝ ↦ volume.real
        ((((fun y ↦ x + r • y) ⁻¹' U_j) ∆ H_pos) ∩ Metric.closedBall 0 R₀)) (𝓝[>] 0) (𝓝 0) := by
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hΔj
    simpa using (h1.add h2).const_mul B_err
  have hdens_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ (4 : ℝ≥0∞)⁻¹ * volume (Metric.closedBall x r) ≤
        volume (U_i ∩ Metric.closedBall x r) := by
    have hdens_i := TauCeti.hasDensityAt_of_mem_reducedBoundary hfin2 hxi
    rw [TauCeti.hasDensityAt_iff] at hdens_i
    have hlt : (4 : ℝ≥0∞)⁻¹ < (1 / 2 : ℝ≥0∞) := by
      rw [one_div]; exact ENNReal.inv_lt_inv.mpr (by norm_num)
    filter_upwards [hdens_i.eventually (Ioi_mem_nhds hlt),
      eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ hr] with r hgt hr
    refine ⟨hr, ?_⟩
    have hne0 : volume (Metric.closedBall x r) ≠ 0 :=
      (Metric.measure_closedBall_pos volume x hr).ne'
    have hnetop : volume (Metric.closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
    exact (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)).mp hgt.le
  have hplane_null : volume {y : EuclideanSpace ℝ (Fin (n + 1)) | ⟪y, ν⟫ = 0} = 0 := by
    have hsub : {y : EuclideanSpace ℝ (Fin (n + 1)) | ⟪y, ν⟫ = 0} =
        ((Submodule.span ℝ ({ν} : Set _))ᗮ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      ext y; simp [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [hsub]
    refine Measure.addHaar_submodule volume _ ?_
    intro htop
    have hmem : ν ∈ (Submodule.span ℝ ({ν} : Set _))ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq, hν] at hmem
    norm_num at hmem
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hdens_ev, hΔ_real.eventually (Iio_mem_nhds hε)] with r ⟨hr, hvol⟩ herr_lt
  rw [hrescale_id r hr, Real.dist_eq]
  have hΨ_cont := continuous_rieszPotential hn hμ hδ₀ hz₀
  have hint_Ψr : Integrable (fun y ↦ Ψ_r r y * lapφ y) volume := by
    have hcont : Continuous (Ψ_r r) := by
      have haff_c : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x + r • y) :=
        continuous_const.add (continuous_const_smul r)
      exact (((hΨ_cont.comp haff_c).sub continuous_const).div_const r).sub
        (continuous_const.inner continuous_id)
    exact (hcont.mul hlap_cont).integrable_of_hasCompactSupport hlap_supp.mul_left
  have hint_L : Integrable (fun y ↦ L y * lapφ y) volume := by
    have heq : (fun y ↦ L y * lapφ y) = H_pos.indicator (fun y ↦ ⟪v_j - v_i, y⟫ * lapφ y) := by
      funext y; dsimp only [L]; by_cases hy : y ∈ H_pos <;> simp [hy]
    rw [heq, integrable_indicator_iff hHp_meas]
    exact ((continuous_const.inner continuous_id).mul hlap_cont).integrable_of_hasCompactSupport
      hlap_supp.mul_left |>.integrableOn
  rw [← integral_sub hint_Ψr hint_L]
  have hblow := abs_rieszPotential_sub_sub_inner_le hn hμ hδ₀ hz₀ hUi_open.measurableSet
    (fun w hw ↦ hμ_supp w (hUi_sub hw)) hVi x hR₀_ge hr hvol
  set E_i := (((fun y ↦ x + r • y) ⁻¹' U_i) ∆ H_neg) ∩ Metric.closedBall 0 R₀
  set E_j := (((fun y ↦ x + r • y) ⁻¹' U_j) ∆ H_pos) ∩ Metric.closedBall 0 R₀
  set H₀ := {y : EuclideanSpace ℝ (Fin (n + 1)) | ⟪y, ν⟫ = 0}
  have hEi_meas : MeasurableSet E_i :=
    (((hUi_open.preimage (continuous_const.add
      (continuous_const_smul r))).measurableSet).symmDiff
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet).inter
      measurableSet_closedBall
  have hEj_meas : MeasurableSet E_j :=
    (((hUj_open.preimage (continuous_const.add
      (continuous_const_smul r))).measurableSet).symmDiff
      hHp_meas).inter measurableSet_closedBall
  have hpt_bound : ∀ y, y ∉ H₀ →
      |Ψ_r r y * lapφ y - L y * lapφ y| ≤
        (E_i ∪ E_j).indicator (fun _ ↦ B_err) y := fun y hy0 ↦ by
    by_cases hyB : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀
    · have hΨr_le : |Ψ_r r y| ≤ M_blow := by
        have hz_mem : x + r • y ∈ Metric.closedBall x (R₀ * r) := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hyB ⊢
          have hsub : x + r • y - x = r • y := by abel
          rw [hsub, norm_smul, Real.norm_of_nonneg hr.le]
          rw [sub_zero] at hyB
          nlinarith
        have hb := hblow (x + r • y) hz_mem
        have hsub : x + r • y - x = r • y := by abel
        rw [hsub, inner_smul_right] at hb
        have heq : Ψ_r r y = (rieszPotential n μ z₀ (x + r • y) - rieszPotential n μ z₀ x -
            r * ⟪v_i, y⟫) / r := by
          dsimp only [Ψ_r]; field_simp [hr.ne']
        rw [heq, abs_div, abs_of_pos hr, div_le_iff₀ hr]
        exact hb
      have hL_le : |L y| ≤ ‖v_j - v_i‖ * R₀ := by
        dsimp only [L]
        by_cases hyP : y ∈ H_pos
        · rw [Set.indicator_of_mem hyP]
          have hyR : ‖y‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hyB
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hyR (norm_nonneg _))
        · rw [Set.indicator_of_notMem hyP, abs_zero]; positivity
      have herr_le : |Ψ_r r y * lapφ y - L y * lapφ y| ≤ B_err := by
        rw [← sub_mul, abs_mul]
        calc |Ψ_r r y - L y| * |lapφ y|
            ≤ (|Ψ_r r y| + |L y|) * M_lap :=
              mul_le_mul (abs_sub _ _) (hM_lap y) (abs_nonneg _) (by positivity)
          _ ≤ (M_blow + ‖v_j - v_i‖ * R₀) * M_lap := by gcongr
      by_cases hyU : y ∈ E_i ∪ E_j
      · rw [Set.indicator_of_mem hyU]; exact herr_le
      · rw [Set.indicator_of_notMem hyU]
        have hy_not_i : y ∉ ((fun y ↦ x + r • y) ⁻¹' U_i) ∆ H_neg := fun h ↦ hyU (Or.inl ⟨h, hyB⟩)
        have hy_not_j : y ∉ ((fun y ↦ x + r • y) ⁻¹' U_j) ∆ H_pos := fun h ↦ hyU (Or.inr ⟨h, hyB⟩)
        have hne0 : ⟪y, ν⟫ ≠ 0 := hy0
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · have hyH : y ∈ H_neg := hlt
          have hyUi : x + r • y ∈ U_i := by
            by_contra hnot
            exact hy_not_i (Or.inr ⟨hyH, hnot⟩)
          have hy_not_Hp : y ∉ H_pos := by
            change ¬ (⟪y, -ν⟫ < 0); rw [inner_neg_right]; linarith
          have hΨr0 : Ψ_r r y = 0 := by
            dsimp only [Ψ_r]
            rw [hΨi (x + r • y) (subset_closure hyUi), hΨi x hx_cl_i,
              inner_add_right, inner_smul_right]
            have : c_i + (⟪v_i, x⟫ + r * ⟪v_i, y⟫) - (c_i + ⟪v_i, x⟫) = r * ⟪v_i, y⟫ := by ring
            rw [this, mul_div_cancel_left₀ _ hr.ne', sub_self]
          have hL0 : L y = 0 := Set.indicator_of_notMem hy_not_Hp _
          rw [hΨr0, hL0, zero_mul, sub_self, abs_zero]
        · have hyHp : y ∈ H_pos := by change ⟪y, -ν⟫ < 0; rw [inner_neg_right]; linarith
          have hyUj : x + r • y ∈ U_j := by
            by_contra hnot
            exact hy_not_j (Or.inr ⟨hyHp, hnot⟩)
          have hΨrj : Ψ_r r y = ⟪v_j - v_i, y⟫ := by
            dsimp only [Ψ_r]
            rw [hΨj (x + r • y) (subset_closure hyUj), hΨj x hx_cl_j,
              inner_add_right, inner_smul_right, inner_sub_left]
            have : c_j + (⟪v_j, x⟫ + r * ⟪v_j, y⟫) - (c_j + ⟪v_j, x⟫) = r * ⟪v_j, y⟫ := by ring
            rw [this, mul_div_cancel_left₀ _ hr.ne']
          have hLj : L y = ⟪v_j - v_i, y⟫ := Set.indicator_of_mem hyHp _
          rw [hΨrj, hLj, sub_self, abs_zero]
    · rw [hlap_zero_out y hyB, mul_zero, mul_zero, sub_self, abs_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ hB_err_nonneg) y
  have hint_ind : Integrable ((E_i ∪ E_j).indicator (fun _ ↦ B_err)) volume := by
    rw [integrable_indicator_iff (hEi_meas.union hEj_meas)]
    refine integrableOn_const (hs := ?_)
    have hsub : E_i ∪ E_j ⊆ Metric.closedBall 0 R₀ :=
      Set.union_subset inter_subset_right inter_subset_right
    exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  have hbound : |∫ y, (Ψ_r r y * lapφ y - L y * lapφ y) ∂volume| ≤
      B_err * (volume.real E_i + volume.real E_j) := by
    calc |∫ y, (Ψ_r r y * lapφ y - L y * lapφ y) ∂volume|
        ≤ ∫ y, |Ψ_r r y * lapφ y - L y * lapφ y| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ y, (E_i ∪ E_j).indicator (fun _ ↦ B_err) y ∂volume := by
          refine integral_mono_ae (hint_Ψr.sub hint_L).abs hint_ind ?_
          filter_upwards [compl_mem_ae_iff.mpr hplane_null] with y hy0
          exact hpt_bound y hy0
      _ = volume.real (E_i ∪ E_j) * B_err := by
          rw [integral_indicator (hEi_meas.union hEj_meas), setIntegral_const, smul_eq_mul]
      _ ≤ (volume.real E_i + volume.real E_j) * B_err := by
          refine mul_le_mul_of_nonneg_right ?_ hB_err_nonneg
          exact measureReal_union_le E_i E_j
      _ = B_err * (volume.real E_i + volume.real E_j) := mul_comm _ _
  exact lt_of_le_of_lt hbound herr_lt

end MeasureTheory
