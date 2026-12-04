/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.BiSpeciesCollision

import Mathlib.MeasureTheory.Group.Prod

/-!
# Maxwell-Molecule Spherical Integrals, Weak Formulations, and Moment Transfer Laws

Angular-cutoff Maxwell-molecule collision kernels $B(v, v_*, \sigma) = b(\langle n(v, v_*),
\sigma\rangle)$ on $\mathbb{R}^3$ (`PaperLib.Analysis.PDE.HomogeneousBoltzmann.VelSpace3`), their
spherical integrals over $S^2$, rigorous strong-to-weak formulations of the mono-species and
bi-species Boltzmann collision operators for distributions in $L^1_2(\mathbb{R}^3)$ paired against
test functions of quadratic growth, and the closed Maxwell-molecule moment transfer equations for
mass, momentum, and kinetic energy.

## Main declarations

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.maxwellCrossSection`: Maxwell-molecule angular
  cross-section $B(v, v_*, \sigma) = b(\langle n(v, v_*), \sigma\rangle)$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integrable_and_integral_toSphere_zonal_Ioo`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_toSphere_maxwellCrossSection`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_toSphere_smul_even_zonal_eq_zero`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_toSphere_smul_maxwellCrossSection_eq_zero`,
  `integral_toSphere_inner_mul_maxwellCrossSection_eq_zero`: zonal spherical integrals
  $\int_{S^2} B\,d\sigma = 2\pi\|b\|_{L^1(-1, 1)}$, $\int_{S^2} \sigma B\,d\sigma = 0$, and
  $\int_{S^2} \langle w, \sigma\rangle B\,d\sigma = 0$ for even nonnegative $b \in L^1(-1, 1)$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_smul_biSpeciesCollisionOp_maxwell`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_smul_monoSpeciesCollisionOp_maxwell`:
  rigorous strong-to-weak collision operator identities for Banach-space-valued test functions of
  quadratic growth.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_monoSpeciesCollisionOp_maxwell_eq_zero`,
  `integral_smul_vel_monoSpeciesCollisionOp_maxwell_eq_zero`,
  `integral_norm_sq_mul_monoSpeciesCollisionOp_maxwell_eq_zero`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_biSpeciesCollisionOp_maxwell_eq_zero`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_smul_vel_biSpeciesCollisionOp_maxwell`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_norm_sq_mul_biSpeciesCollisionOp_maxwell`:
  exact Maxwell-molecule collision moment transfer laws for 0th, 1st, and 2nd velocity moments.

## References

* C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, 1988,
  `doi:10.1007/978-1-4612-1039-9`.
* C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  Springer, 1994, `doi:10.1007/978-1-4419-8524-8`.
* L. Desvillettes, *Some applications of the method of moments for the homogeneous Boltzmann and
  Kac equations*, Arch. Ration. Mech. Anal. 123 (1993), `doi:10.1007/bf00375586`.
* T. Elmroth, *Global boundedness of moments of solutions of the Boltzmann equation for forces of
  infinite range*, Arch. Ration. Mech. Anal. 82 (1983), `doi:10.1007/bf00251722`.
* C. Villani, *A Review of Mathematical Topics in Collisional Kinetic Theory*, Handbook of
  Mathematical Fluid Dynamics, Vol. I, Elsevier, 2002, `doi:10.1016/s1874-5792(02)80004-0`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Maxwell-molecule cross-sections and spherical integrals -/

/-- Maxwell-molecule collision cross-section $B(v, v_*, \sigma) = b(\langle n(v, v_*), \sigma
\rangle)$ depending only on the cosine of the deviation angle between $v - v_*$ and $\sigma$. -/
def maxwellCrossSection (b : ℝ → ℝ) (v vStar σ : VelSpace3) : ℝ :=
  b ⟪relVelDir v vStar, σ⟫

lemma maxwellCrossSection_def (b : ℝ → ℝ) (v vStar σ : VelSpace3) :
    maxwellCrossSection b v vStar σ = b ⟪relVelDir v vStar, σ⟫ := by rfl

lemma maxwellCrossSection_swap_neg (b : ℝ → ℝ) (v vStar σ : VelSpace3) :
    maxwellCrossSection b vStar v (-σ) = maxwellCrossSection b v vStar σ := by
  rw [maxwellCrossSection_def, maxwellCrossSection_def, relVelDir_swap, inner_neg_left,
    inner_neg_right, neg_neg]

lemma maxwellCrossSection_prePost {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0) (b : ℝ → ℝ)
    {v vStar : VelSpace3} (hvv : v ≠ vStar) {σ : VelSpace3} (hσ : ‖σ‖ = 1) :
    maxwellCrossSection b (biSpeciesPostVel m₁ m₂ v vStar σ)
      (biSpeciesPostVelStar m₁ m₂ v vStar σ) (relVelDir v vStar) =
      maxwellCrossSection b v vStar σ := by
  have hne : ‖v - vStar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvv)
  rw [maxwellCrossSection_def, maxwellCrossSection_def, relVelDir_def,
    biSpeciesPostVel_sub_biSpeciesPostVelStar hm,
    norm_smul, Real.norm_of_nonneg (norm_nonneg _), hσ, mul_one,
    smul_smul, inv_mul_cancel₀ hne, one_smul, real_inner_comm]

/-- Zonal spherical integration on $S^2 \subset \mathbb{R}^3$ directly in terms of
$b \in L^1(-1, 1)$: $\int_{S^2} b(\langle n, \sigma\rangle)\,d\sigma =
2\pi \int_{-1}^1 b(s)\,ds$ for every unit vector $n \in S^2$. -/
theorem integrable_and_integral_toSphere_zonal_Ioo {n : VelSpace3} (hn : ‖n‖ = 1)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_int : IntegrableOn b (Ioo (-1 : ℝ) 1) volume) :
    Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ b ⟪n, (σ : VelSpace3)⟫)
        (volume : Measure VelSpace3).toSphere ∧
      ∫ σ : Metric.sphere (0 : VelSpace3) 1, b ⟪n, (σ : VelSpace3)⟫
          ∂(volume : Measure VelSpace3).toSphere =
        2 * Real.pi * ∫ s in Ioo (-1 : ℝ) 1, b s := by
  have h_proj_meas : Measurable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
      ⟪n, (σ : VelSpace3)⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have h_map := map_inner_toSphere_velSpace3 hn
  have hb_map : Integrable b (((volume : Measure VelSpace3).toSphere).map
      (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ ⟪n, (σ : VelSpace3)⟫)) := by
    rw [h_map]
    exact hb_int.integrable.smul_measure ENNReal.ofReal_lt_top.ne
  refine ⟨hb_map.comp_measurable h_proj_meas, ?_⟩
  rw [← integral_map h_proj_meas.aemeasurable hb_meas.aestronglyMeasurable, h_map,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- Spherical integral of a nonnegative angular-cutoff Maxwell cross-section: for $v \ne v_*$,
$\int_{S^2} B(v, v_*, \sigma)\,d\sigma = 2\pi \int_{-1}^1 |b(s)|\,ds$. -/
theorem integral_toSphere_maxwellCrossSection {v vStar : VelSpace3} (hvv : v ≠ vStar)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_int : IntegrableOn b (Ioo (-1 : ℝ) 1) volume)
    (hb_nn : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ b s) :
    ∫ σ : Metric.sphere (0 : VelSpace3) 1, maxwellCrossSection b v vStar σ
        ∂(volume : Measure VelSpace3).toSphere =
      2 * Real.pi * ∫ s in Ioo (-1 : ℝ) 1, |b s| := by
  have h := (integrable_and_integral_toSphere_zonal_Ioo (norm_relVelDir hvv) hb_meas hb_int).2
  simp_rw [maxwellCrossSection_def]
  rw [h]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (abs_of_nonneg (hb_nn s hs)).symm

/-- For any even angular profile $b(-s) = b(s)$ and any vector $n \in \mathbb{R}^3$, the first
vector spherical moment vanishes: $\int_{S^2} b(\langle n, \sigma\rangle)\,\sigma\,d\sigma = 0$. -/
theorem integral_toSphere_smul_even_zonal_eq_zero (n : VelSpace3) {b : ℝ → ℝ}
    (hb_even : ∀ s : ℝ, b (-s) = b s) :
    ∫ σ : Metric.sphere (0 : VelSpace3) 1, b ⟪n, (σ : VelSpace3)⟫ • (σ : VelSpace3)
        ∂(volume : Measure VelSpace3).toSphere = 0 := by
  let negSph : Metric.sphere (0 : VelSpace3) 1 ≃ₜ Metric.sphere (0 : VelSpace3) 1 :=
    { toFun := Subtype.map (LinearIsometryEquiv.neg ℝ : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3)
        fun x (hx : x ∈ Metric.sphere (0 : VelSpace3) 1) ↦ by simpa using hx
      invFun := Subtype.map (LinearIsometryEquiv.neg ℝ : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3)
        fun x (hx : x ∈ Metric.sphere (0 : VelSpace3) 1) ↦ by simpa using hx
      left_inv := fun σ ↦ Subtype.ext (neg_neg (σ : VelSpace3))
      right_inv := fun σ ↦ Subtype.ext (neg_neg (σ : VelSpace3))
      continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _ }
  have hmp : MeasurePreserving negSph
      (volume : Measure VelSpace3).toSphere (volume : Measure VelSpace3).toSphere :=
    measurePreserving_neg_toSphere_velSpace3
  set I : VelSpace3 := ∫ σ : Metric.sphere (0 : VelSpace3) 1,
    b ⟪n, (σ : VelSpace3)⟫ • (σ : VelSpace3) ∂(volume : Measure VelSpace3).toSphere
  have h_neg : I = -I := by
    calc
      I = ∫ σ : Metric.sphere (0 : VelSpace3) 1,
            b ⟪n, (negSph σ : VelSpace3)⟫ • (negSph σ : VelSpace3)
            ∂(volume : Measure VelSpace3).toSphere :=
          (hmp.integral_comp negSph.measurableEmbedding
            (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
              b ⟪n, (σ : VelSpace3)⟫ • (σ : VelSpace3))).symm
      _ = ∫ σ : Metric.sphere (0 : VelSpace3) 1,
            -(b ⟪n, (σ : VelSpace3)⟫ • (σ : VelSpace3))
            ∂(volume : Measure VelSpace3).toSphere := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
          change b ⟪n, -(σ : VelSpace3)⟫ • (-(σ : VelSpace3)) = _
          rw [inner_neg_right, hb_even, smul_neg]
      _ = -I := integral_neg _
  have h2 : (2 : ℝ) • I = 0 := by
    rw [two_smul]
    calc I + I = I + (-I) := by rw [← h_neg]
    _ = 0 := add_neg_cancel I
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Vanishing of the vector spherical moment $\int_{S^2} B(v, v_*, \sigma)\,\sigma\,d\sigma = 0$
for any even Maxwell cross-section $b$. -/
theorem integral_toSphere_smul_maxwellCrossSection_eq_zero (v vStar : VelSpace3) {b : ℝ → ℝ}
    (hb_even : ∀ s : ℝ, b (-s) = b s) :
    ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        maxwellCrossSection b v vStar σ • (σ : VelSpace3)
        ∂(volume : Measure VelSpace3).toSphere = 0 :=
  integral_toSphere_smul_even_zonal_eq_zero (relVelDir v vStar) hb_even

/-- Vanishing of $\int_{S^2} \langle w, \sigma\rangle B(v, v_*, \sigma)\,d\sigma = 0$ for any
vector $w \in \mathbb{R}^3$ and even Maxwell cross-section $b$. -/
theorem integral_toSphere_inner_mul_maxwellCrossSection_eq_zero (w v vStar : VelSpace3)
    {b : ℝ → ℝ} (hb_even : ∀ s : ℝ, b (-s) = b s) :
    ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ⟪w, (σ : VelSpace3)⟫ * maxwellCrossSection b v vStar σ
        ∂(volume : Measure VelSpace3).toSphere = 0 := by
  let L : VelSpace3 →L[ℝ] ℝ := innerSL ℝ w
  have h_eq : (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
      ⟪w, (σ : VelSpace3)⟫ * maxwellCrossSection b v vStar σ) =
      fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        L (maxwellCrossSection b v vStar σ • (σ : VelSpace3)) := by
    ext σ
    simp only [L, map_smul, innerSL_apply_apply, smul_eq_mul, mul_comm]
  rw [h_eq]
  by_cases hint : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
      maxwellCrossSection b v vStar σ • (σ : VelSpace3))
      (volume : Measure VelSpace3).toSphere
  · rw [L.integral_comp_comm hint,
      integral_toSphere_smul_maxwellCrossSection_eq_zero v vStar hb_even, map_zero]
  · let negSph : Metric.sphere (0 : VelSpace3) 1 ≃ₜ Metric.sphere (0 : VelSpace3) 1 :=
      { toFun := Subtype.map (LinearIsometryEquiv.neg ℝ : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3)
          fun x (hx : x ∈ Metric.sphere (0 : VelSpace3) 1) ↦ by simpa using hx
        invFun := Subtype.map (LinearIsometryEquiv.neg ℝ : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3)
          fun x (hx : x ∈ Metric.sphere (0 : VelSpace3) 1) ↦ by simpa using hx
        left_inv := fun σ ↦ Subtype.ext (neg_neg (σ : VelSpace3))
        right_inv := fun σ ↦ Subtype.ext (neg_neg (σ : VelSpace3))
        continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _ }
    have hmp : MeasurePreserving negSph
        (volume : Measure VelSpace3).toSphere (volume : Measure VelSpace3).toSphere :=
      measurePreserving_neg_toSphere_velSpace3
    set J : ℝ := ∫ σ : Metric.sphere (0 : VelSpace3) 1,
      L (maxwellCrossSection b v vStar σ • (σ : VelSpace3))
      ∂(volume : Measure VelSpace3).toSphere
    have h_neg : J = -J := by
      calc
        J = ∫ σ : Metric.sphere (0 : VelSpace3) 1,
              L (maxwellCrossSection b v vStar (negSph σ) • (negSph σ : VelSpace3))
              ∂(volume : Measure VelSpace3).toSphere :=
            (hmp.integral_comp negSph.measurableEmbedding
              (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
                L (maxwellCrossSection b v vStar σ • (σ : VelSpace3)))).symm
        _ = ∫ σ : Metric.sphere (0 : VelSpace3) 1,
              -L (maxwellCrossSection b v vStar σ • (σ : VelSpace3))
              ∂(volume : Measure VelSpace3).toSphere := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
            change L (maxwellCrossSection b v vStar (-(σ : VelSpace3)) • (-(σ : VelSpace3))) = _
            rw [maxwellCrossSection_def, inner_neg_right, hb_even,
              ← maxwellCrossSection_def b v vStar (σ : VelSpace3), smul_neg, map_neg]
        _ = -J := integral_neg _
    linarith

/-! ### 2. Polynomial-growth integrability and strong-to-weak formulations -/

private lemma ae_ne_prod_velSpace3 :
    ∀ᵐ p : VelSpace3 × VelSpace3 ∂(volume.prod volume), p.1 ≠ p.2 := by
  have h_diag : (volume.prod volume) {p : VelSpace3 × VelSpace3 | p.1 = p.2} = 0 := by
    have hmeas : MeasurableSet {p : VelSpace3 × VelSpace3 | p.1 = p.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    rw [Measure.prod_apply hmeas]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas) |>.mpr ?_
    refine Filter.Eventually.of_forall fun v ↦ ?_
    dsimp only [Pi.zero_apply]
    have hslice : Prod.mk v ⁻¹' {p : VelSpace3 × VelSpace3 | p.1 = p.2} = {v} := by
      ext w; simp [eq_comm]
    rw [hslice, measure_singleton]
  exact ae_iff.mpr (by simpa [Set.compl_ofPred] using h_diag)

private lemma ae_inner_mem_Ioo_toSphere {n : VelSpace3} (hn : ‖n‖ = 1) :
    ∀ᵐ σ : Metric.sphere (0 : VelSpace3) 1 ∂(volume : Measure VelSpace3).toSphere,
      ⟪n, (σ : VelSpace3)⟫ ∈ Ioo (-1 : ℝ) 1 := by
  have h_meas : Measurable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ ⟪n, (σ : VelSpace3)⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have h_map := map_inner_toSphere_velSpace3 hn
  have h_compl : ((volume : Measure VelSpace3).toSphere)
      ((fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ ⟪n, (σ : VelSpace3)⟫) ⁻¹'
        (Ioo (-1 : ℝ) 1)ᶜ) = 0 := by
    rw [← Measure.map_apply h_meas measurableSet_Ioo.compl, h_map]
    simp [Measure.restrict_apply measurableSet_Ioo.compl]
  exact ae_iff.mpr h_compl

private lemma measurable_maxwellCrossSection_triple {b : ℝ → ℝ} (hb_meas : Measurable b) :
    Measurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
      maxwellCrossSection b z.1.1 z.1.2 z.2) := by
  have hdir : Measurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
      relVelDir z.1.1 z.1.2) := by
    simp only [relVelDir_def]; fun_prop
  exact hb_meas.comp (continuous_inner.measurable.comp (hdir.prodMk measurable_snd))

private lemma integrable_triple_maxwell_of_bound {E : Type*} [NormedAddCommGroup E]
    {b : ℝ → ℝ} (hb_meas : Measurable b)
    (hb_int : IntegrableOn b (Ioo (-1 : ℝ) 1) volume)
    (hb_nn : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ b s)
    {f g : VelSpace3 → ℝ} (hf : MemWeightedVelL1 2 f) (hg : MemWeightedVelL1 2 g)
    {F : VelSpace3 → VelSpace3 → VelSpace3 → E}
    (hF_meas : StronglyMeasurable
      (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦ F z.1.1 z.1.2 z.2))
    (C : ℝ)
    (hF_bound : ∀ v vStar : VelSpace3, v ≠ vStar → ∀ σ : Metric.sphere (0 : VelSpace3) 1,
      ⟪relVelDir v vStar, (σ : VelSpace3)⟫ ∈ Ioo (-1 : ℝ) 1 →
      ‖F v vStar σ‖ ≤
        C * (|f v| * velPolyWeight 2 v) * (|g vStar| * velPolyWeight 2 vStar) *
          maxwellCrossSection b v vStar σ) :
    Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      F z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  have h_asm : AEStronglyMeasurable
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        F z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    (hF_meas.comp_measurable
      (measurable_fst.prodMk (continuous_subtype_val.measurable.comp measurable_snd)))
      |>.aestronglyMeasurable
  rw [integrable_prod_iff h_asm]
  set B₁ : ℝ := 2 * Real.pi * ∫ s in Ioo (-1 : ℝ) 1, |b s|
  have _hB₁_nn : 0 ≤ B₁ := by
    dsimp only [B₁]
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
  have h_slice : ∀ p : VelSpace3 × VelSpace3, p.1 ≠ p.2 →
      Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ F p.1 p.2 (σ : VelSpace3))
          (volume : Measure VelSpace3).toSphere ∧
        ∫ σ : Metric.sphere (0 : VelSpace3) 1, ‖F p.1 p.2 (σ : VelSpace3)‖
            ∂(volume : Measure VelSpace3).toSphere ≤
          C * B₁ * ((|f p.1| * velPolyWeight 2 p.1) * (|g p.2| * velPolyWeight 2 p.2)) := by
    intro p hp
    have h_zonal := integrable_and_integral_toSphere_zonal_Ioo (norm_relVelDir hp) hb_meas hb_int
    have h_dom : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        C * (|f p.1| * velPolyWeight 2 p.1) * (|g p.2| * velPolyWeight 2 p.2) *
          maxwellCrossSection b p.1 p.2 σ) (volume : Measure VelSpace3).toSphere :=
      h_zonal.1.const_mul _
    have h_ae : ∀ᵐ σ : Metric.sphere (0 : VelSpace3) 1 ∂(volume : Measure VelSpace3).toSphere,
        ‖F p.1 p.2 (σ : VelSpace3)‖ ≤
          C * (|f p.1| * velPolyWeight 2 p.1) * (|g p.2| * velPolyWeight 2 p.2) *
            maxwellCrossSection b p.1 p.2 σ :=
      (ae_inner_mem_Ioo_toSphere (norm_relVelDir hp)).mono fun σ hσ ↦ hF_bound p.1 p.2 hp σ hσ
    have h_sm : StronglyMeasurable
        (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ F p.1 p.2 (σ : VelSpace3)) :=
      hF_meas.comp_measurable (measurable_const.prodMk continuous_subtype_val.measurable)
    have h_int : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ F p.1 p.2 (σ : VelSpace3))
        (volume : Measure VelSpace3).toSphere := h_dom.mono' h_sm.aestronglyMeasurable h_ae
    refine ⟨h_int, ?_⟩
    calc
      ∫ σ : Metric.sphere (0 : VelSpace3) 1, ‖F p.1 p.2 (σ : VelSpace3)‖
          ∂(volume : Measure VelSpace3).toSphere
        ≤ ∫ σ : Metric.sphere (0 : VelSpace3) 1,
            C * (|f p.1| * velPolyWeight 2 p.1) * (|g p.2| * velPolyWeight 2 p.2) *
              maxwellCrossSection b p.1 p.2 σ ∂(volume : Measure VelSpace3).toSphere :=
          integral_mono_ae h_int.norm h_dom h_ae
      _ = C * (|f p.1| * velPolyWeight 2 p.1) * (|g p.2| * velPolyWeight 2 p.2) * B₁ := by
          rw [integral_const_mul, integral_toSphere_maxwellCrossSection hp hb_meas hb_int hb_nn]
      _ = C * B₁ * ((|f p.1| * velPolyWeight 2 p.1) * (|g p.2| * velPolyWeight 2 p.2)) := by ring
  refine ⟨ae_ne_prod_velSpace3.mono fun p hp ↦ (h_slice p hp).1, ?_⟩
  have h_prod : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      C * B₁ * ((|f p.1| * velPolyWeight 2 p.1) * (|g p.2| * velPolyWeight 2 p.2)))
      (volume.prod volume) :=
    (hf.integrable_abs.mul_prod hg.integrable_abs).const_mul (C * B₁)
  refine h_prod.mono' h_asm.norm.integral_prod_right' (ae_ne_prod_velSpace3.mono fun p hp ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (h_slice p hp).2

/-- Strong-to-weak formulation of the bi-species Maxwell-molecule collision operator for any
Banach-space-valued test function $\psi \colon \mathbb{R}^3 \to E$ of quadratic growth:
$\int_{\mathbb{R}^3} Q^b_{m_1, m_2}(f, g)(v)\,\psi(v)\,dv =
\int_{\mathbb{R}^3} \int_{\mathbb{R}^3} \int_{S^2}
f(v) g(v_*) B(v, v_*, \sigma)\,(\psi(v') - \psi(v))\,d\sigma\,dv_*\,dv$. -/
theorem integral_smul_biSpeciesCollisionOp_maxwell {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {b : ℝ → ℝ}
    (hb_meas : Measurable b) (hb_int : IntegrableOn b (Ioo (-1 : ℝ) 1) volume)
    (hb_nn : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ b s)
    {f g : VelSpace3 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : MemWeightedVelL1 2 f) (hg : MemWeightedVelL1 2 g)
    {ψ : VelSpace3 → E} (hψ_meas : StronglyMeasurable ψ)
    {K : ℝ} (hK : 0 ≤ K) (hψ_bound : ∀ v : VelSpace3, ‖ψ v‖ ≤ K * velPolyWeight 2 v) :
    ∫ v : VelSpace3, biSpeciesCollisionOp m₁ m₂ (maxwellCrossSection b) f g v • ψ v =
      ∫ v : VelSpace3, ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        (f v * g vStar * maxwellCrossSection b v vStar σ) •
          (ψ (biSpeciesPostVel m₁ m₂ v vStar σ) - ψ v)
        ∂(volume : Measure VelSpace3).toSphere := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  let F_loss : VelSpace3 → VelSpace3 → VelSpace3 → E :=
    fun v vStar σ ↦ (f v * g vStar * maxwellCrossSection b v vStar σ) • ψ v
  let F_post : VelSpace3 → VelSpace3 → VelSpace3 → E :=
    fun v vStar σ ↦ (f v * g vStar * maxwellCrossSection b v vStar σ) •
      ψ (biSpeciesPostVel m₁ m₂ v vStar σ)
  let F_gain : VelSpace3 → VelSpace3 → VelSpace3 → E :=
    fun v vStar σ ↦ (f (biSpeciesPostVel m₁ m₂ v vStar σ) *
      g (biSpeciesPostVelStar m₁ m₂ v vStar σ) * maxwellCrossSection b v vStar σ) • ψ v
  have hB_meas := measurable_maxwellCrossSection_triple hb_meas
  have h_post_cont : Continuous (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
      biSpeciesPostVel m₁ m₂ z.1.1 z.1.2 z.2) := by
    simp only [biSpeciesPostVel_def]; fun_prop
  have _h_postStar_cont : Continuous (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
      biSpeciesPostVelStar m₁ m₂ z.1.1 z.1.2 z.2) := by
    simp only [biSpeciesPostVelStar_def]; fun_prop
  have hFloss_meas : StronglyMeasurable
      (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦ F_loss z.1.1 z.1.2 z.2) :=
    (((hf_meas.comp (measurable_fst.comp measurable_fst)).mul
      (hg_meas.comp (measurable_snd.comp measurable_fst))).mul hB_meas).stronglyMeasurable.smul
      (hψ_meas.comp_measurable (measurable_fst.comp measurable_fst))
  have hFpost_meas : StronglyMeasurable
      (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦ F_post z.1.1 z.1.2 z.2) :=
    (((hf_meas.comp (measurable_fst.comp measurable_fst)).mul
      (hg_meas.comp (measurable_snd.comp measurable_fst))).mul hB_meas).stronglyMeasurable.smul
      (hψ_meas.comp_measurable h_post_cont.measurable)
  have hFloss_int : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      F_loss z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    refine integrable_triple_maxwell_of_bound hb_meas hb_int hb_nn hf hg hFloss_meas K ?_
    intro v vStar _ σ hσ
    have hb0 : 0 ≤ maxwellCrossSection b v vStar σ := hb_nn _ hσ
    have hw2 : 1 ≤ velPolyWeight 2 vStar := one_le_velPolyWeight (by positivity) vStar
    dsimp only [F_loss]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb0]
    calc
      |f v| * |g vStar| * maxwellCrossSection b v vStar σ * ‖ψ v‖
        ≤ |f v| * |g vStar| * maxwellCrossSection b v vStar σ * (K * velPolyWeight 2 v) := by
          gcongr; exact hψ_bound v
      _ = K * (|f v| * velPolyWeight 2 v) * |g vStar| * maxwellCrossSection b v vStar σ := by ring
      _ ≤ K * (|f v| * velPolyWeight 2 v) * (|g vStar| * velPolyWeight 2 vStar) *
            maxwellCrossSection b v vStar σ := by
          have h1 : |g vStar| ≤ |g vStar| * velPolyWeight 2 vStar :=
            le_mul_of_one_le_right (abs_nonneg _) hw2
          have h2 : 0 ≤ K * (|f v| * velPolyWeight 2 v) :=
            mul_nonneg hK (mul_nonneg (abs_nonneg _) (velPolyWeight_nonneg 2 v))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) hb0
  have hFpost_int : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      F_post z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    refine integrable_triple_maxwell_of_bound hb_meas hb_int hb_nn hf hg hFpost_meas
      (K * (1 + m₂ / m₁)) ?_
    intro v vStar _ σ hσ
    have hb0 : 0 ≤ maxwellCrossSection b v vStar σ := hb_nn _ hσ
    have hσ1 : ‖(σ : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere σ
    dsimp only [F_post]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb0]
    have hψ' : ‖ψ (biSpeciesPostVel m₁ m₂ v vStar σ)‖ ≤
        K * ((1 + m₂ / m₁) * velPolyWeight 2 v * velPolyWeight 2 vStar) :=
      (hψ_bound _).trans (mul_le_mul_of_nonneg_left
        (velPolyWeight_two_biSpeciesPostVel_le hm₁ hm₂ v vStar hσ1) hK)
    calc
      |f v| * |g vStar| * maxwellCrossSection b v vStar σ *
          ‖ψ (biSpeciesPostVel m₁ m₂ v vStar σ)‖
        ≤ |f v| * |g vStar| * maxwellCrossSection b v vStar σ *
            (K * ((1 + m₂ / m₁) * velPolyWeight 2 v * velPolyWeight 2 vStar)) := by
          gcongr
      _ = K * (1 + m₂ / m₁) * (|f v| * velPolyWeight 2 v) * (|g vStar| * velPolyWeight 2 vStar) *
            maxwellCrossSection b v vStar σ := by ring
  obtain ⟨hFpost_pull_int, hFpost_pull_eq⟩ :=
    integral_biSpecies_prePost_involution hm hFpost_meas hFpost_int
  have h_ae_gain : (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      F_post (biSpeciesPostVel m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
        (biSpeciesPostVelStar m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
        (relVelDir z.1.1 z.1.2)) =ᵐ[(volume.prod volume).prod (volume : Measure VelSpace3).toSphere]
      fun z ↦ F_gain z.1.1 z.1.2 (z.2 : VelSpace3) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_ne_prod_velSpace3] with z hz
    have hσ1 : ‖(z.2 : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere z.2
    have hne : ‖z.1.1 - z.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
    have h_inv_vel : biSpeciesPostVel m₁ m₂
        (biSpeciesPostVel m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
        (biSpeciesPostVelStar m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
        (relVelDir z.1.1 z.1.2) = z.1.1 := by
      rw [biSpeciesPostVel_def, biSpecies_momentum_conservation hm,
        norm_biSpeciesPostVel_sub_biSpeciesPostVelStar hm z.1.1 z.1.2 hσ1,
        relVelDir_def, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      have h_id : m₁ • z.1.1 + m₂ • z.1.2 + m₂ • (z.1.1 - z.1.2) = (m₁ + m₂) • z.1.1 := by
        rw [smul_sub, add_smul]; abel
      rw [h_id, smul_smul, inv_mul_cancel₀ hm, one_smul]
    dsimp only [F_post, F_gain]
    rw [maxwellCrossSection_prePost hm b hz hσ1, h_inv_vel]
  have hFgain_int : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      F_gain z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    hFpost_pull_int.congr h_ae_gain
  have hFgain_eq : ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
      F_gain z.1.1 z.1.2 (z.2 : VelSpace3)
      ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        F_post z.1.1 z.1.2 (z.2 : VelSpace3)
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    (integral_congr_ae h_ae_gain).symm.trans hFpost_pull_eq
  have h_diff_int : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      F_gain z.1.1 z.1.2 (z.2 : VelSpace3) - F_loss z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    hFgain_int.sub hFloss_int
  have h_rhs_int : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      F_post z.1.1 z.1.2 (z.2 : VelSpace3) - F_loss z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    hFpost_int.sub hFloss_int
  have h_lhs_eq : ∫ v : VelSpace3, biSpeciesCollisionOp m₁ m₂ (maxwellCrossSection b) f g v • ψ v =
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        (F_gain z.1.1 z.1.2 (z.2 : VelSpace3) - F_loss z.1.1 z.1.2 (z.2 : VelSpace3))
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    rw [integral_prod _ h_diff_int, integral_prod _ h_diff_int.integral_prod_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [biSpeciesCollisionOp_def, ← integral_smul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun vStar ↦ ?_)
    dsimp only
    rw [← integral_smul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    dsimp only [F_gain, F_loss]
    rw [sub_mul, sub_smul]
  rw [h_lhs_eq, integral_sub hFgain_int hFloss_int, hFgain_eq, ← integral_sub hFpost_int hFloss_int,
    integral_prod _ h_rhs_int, integral_prod _ h_rhs_int.integral_prod_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦
    integral_congr_ae (Filter.Eventually.of_forall fun vStar ↦
      integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)))
  dsimp only [F_post, F_loss]
  rw [smul_sub]

/-- Strong-to-weak formulation of the mono-species Maxwell-molecule collision operator for any
Banach-space-valued test function $\psi \colon \mathbb{R}^3 \to E$ of quadratic growth:
$\int_{\mathbb{R}^3} Q^m(f, f)(v)\,\psi(v)\,dv = -\frac{1}{4} \int_{\mathbb{R}^3}
\int_{\mathbb{R}^3} \int_{S^2} [f(v')f(v'_*) - f(v)f(v_*)] B(v, v_*, \sigma)\,
(\psi(v') + \psi(v'_*) - \psi(v) - \psi(v_*))\,d\sigma\,dv_*\,dv$. -/
theorem integral_smul_monoSpeciesCollisionOp_maxwell {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {b : ℝ → ℝ} (hb_meas : Measurable b)
    (hb_int : IntegrableOn b (Ioo (-1 : ℝ) 1) volume)
    (hb_nn : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ b s)
    {f : VelSpace3 → ℝ} (hf_meas : Measurable f) (hf : MemWeightedVelL1 2 f)
    {ψ : VelSpace3 → E} (hψ_meas : StronglyMeasurable ψ)
    {K : ℝ} (hK : 0 ≤ K) (hψ_bound : ∀ v : VelSpace3, ‖ψ v‖ ≤ K * velPolyWeight 2 v) :
    ∫ v : VelSpace3, monoSpeciesCollisionOp (maxwellCrossSection b) f v • ψ v =
      -(1 / 4 : ℝ) • ∫ v : VelSpace3, ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ((f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) - f v * f vStar) *
          maxwellCrossSection b v vStar σ) •
          (ψ (sigmaPostVel v vStar σ) + ψ (sigmaPostVelStar v vStar σ) - ψ v - ψ vStar)
        ∂(volume : Measure VelSpace3).toSphere := by
  have hm : (1 : ℝ) + 1 ≠ 0 := by norm_num
  have h_self : ∀ v : VelSpace3,
      monoSpeciesCollisionOp (maxwellCrossSection b) f v =
        biSpeciesCollisionOp 1 1 (maxwellCrossSection b) f f v := fun v ↦
    (biSpeciesCollisionOp_self_mass one_ne_zero (maxwellCrossSection b) f v).symm
  let F_loss : VelSpace3 → VelSpace3 → VelSpace3 → E :=
    fun v vStar σ ↦ (f v * f vStar * maxwellCrossSection b v vStar σ) • ψ v
  let F_lossStar : VelSpace3 → VelSpace3 → VelSpace3 → E :=
    fun v vStar σ ↦ (f v * f vStar * maxwellCrossSection b v vStar σ) • ψ vStar
  let F_post : VelSpace3 → VelSpace3 → VelSpace3 → E :=
    fun v vStar σ ↦ (f v * f vStar * maxwellCrossSection b v vStar σ) •
      ψ (sigmaPostVel v vStar σ)
  let F_postStar : VelSpace3 → VelSpace3 → VelSpace3 → E :=
    fun v vStar σ ↦ (f v * f vStar * maxwellCrossSection b v vStar σ) •
      ψ (sigmaPostVelStar v vStar σ)
  let G_loss : VelSpace3 → VelSpace3 → VelSpace3 → E :=
    fun v vStar σ ↦ (f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) *
      maxwellCrossSection b v vStar σ) • ψ v
  let G_lossStar : VelSpace3 → VelSpace3 → VelSpace3 → E :=
    fun v vStar σ ↦ (f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) *
      maxwellCrossSection b v vStar σ) • ψ vStar
  let G_post : VelSpace3 → VelSpace3 → VelSpace3 → E :=
    fun v vStar σ ↦ (f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) *
      maxwellCrossSection b v vStar σ) • ψ (sigmaPostVel v vStar σ)
  let G_postStar : VelSpace3 → VelSpace3 → VelSpace3 → E :=
    fun v vStar σ ↦ (f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) *
      maxwellCrossSection b v vStar σ) • ψ (sigmaPostVelStar v vStar σ)
  have hB_meas := measurable_maxwellCrossSection_triple hb_meas
  have h_sp_cont : Continuous (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
      sigmaPostVel z.1.1 z.1.2 z.2) := by
    simp only [sigmaPostVel_def]; fun_prop
  have h_sps_cont : Continuous (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
      sigmaPostVelStar z.1.1 z.1.2 z.2) := by
    simp only [sigmaPostVelStar_def]; fun_prop
  have hffB_meas : Measurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
      f z.1.1 * f z.1.2 * maxwellCrossSection b z.1.1 z.1.2 z.2) :=
    ((hf_meas.comp (measurable_fst.comp measurable_fst)).mul
      (hf_meas.comp (measurable_snd.comp measurable_fst))).mul hB_meas
  have hFloss_meas : StronglyMeasurable
      (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦ F_loss z.1.1 z.1.2 z.2) :=
    hffB_meas.stronglyMeasurable.smul
      (hψ_meas.comp_measurable (measurable_fst.comp measurable_fst))
  have hFlossStar_meas : StronglyMeasurable
      (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦ F_lossStar z.1.1 z.1.2 z.2) :=
    hffB_meas.stronglyMeasurable.smul
      (hψ_meas.comp_measurable (measurable_snd.comp measurable_fst))
  have hFpost_meas : StronglyMeasurable
      (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦ F_post z.1.1 z.1.2 z.2) :=
    hffB_meas.stronglyMeasurable.smul (hψ_meas.comp_measurable h_sp_cont.measurable)
  have hFpostStar_meas : StronglyMeasurable
      (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦ F_postStar z.1.1 z.1.2 z.2) :=
    hffB_meas.stronglyMeasurable.smul (hψ_meas.comp_measurable h_sps_cont.measurable)
  have hFloss_int : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      F_loss z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    refine integrable_triple_maxwell_of_bound hb_meas hb_int hb_nn hf hf hFloss_meas K ?_
    intro v vStar _ σ hσ
    have hb0 : 0 ≤ maxwellCrossSection b v vStar σ := hb_nn _ hσ
    have hw2 : 1 ≤ velPolyWeight 2 vStar := one_le_velPolyWeight (by positivity) vStar
    dsimp only [F_loss]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb0]
    calc
      |f v| * |f vStar| * maxwellCrossSection b v vStar σ * ‖ψ v‖
        ≤ |f v| * |f vStar| * maxwellCrossSection b v vStar σ * (K * velPolyWeight 2 v) := by
          gcongr; exact hψ_bound v
      _ = K * (|f v| * velPolyWeight 2 v) * |f vStar| * maxwellCrossSection b v vStar σ := by ring
      _ ≤ K * (|f v| * velPolyWeight 2 v) * (|f vStar| * velPolyWeight 2 vStar) *
            maxwellCrossSection b v vStar σ := by
          have h1 : |f vStar| ≤ |f vStar| * velPolyWeight 2 vStar :=
            le_mul_of_one_le_right (abs_nonneg _) hw2
          have h2 : 0 ≤ K * (|f v| * velPolyWeight 2 v) :=
            mul_nonneg hK (mul_nonneg (abs_nonneg _) (velPolyWeight_nonneg 2 v))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) hb0
  have hFlossStar_int : Integrable
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        F_lossStar z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    refine integrable_triple_maxwell_of_bound hb_meas hb_int hb_nn hf hf hFlossStar_meas K ?_
    intro v vStar _ σ hσ
    have hb0 : 0 ≤ maxwellCrossSection b v vStar σ := hb_nn _ hσ
    have hw1 : 1 ≤ velPolyWeight 2 v := one_le_velPolyWeight (by positivity) v
    dsimp only [F_lossStar]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb0]
    calc
      |f v| * |f vStar| * maxwellCrossSection b v vStar σ * ‖ψ vStar‖
        ≤ |f v| * |f vStar| * maxwellCrossSection b v vStar σ * (K * velPolyWeight 2 vStar) := by
          gcongr; exact hψ_bound vStar
      _ = K * |f v| * (|f vStar| * velPolyWeight 2 vStar) * maxwellCrossSection b v vStar σ := by
          ring
      _ ≤ K * (|f v| * velPolyWeight 2 v) * (|f vStar| * velPolyWeight 2 vStar) *
            maxwellCrossSection b v vStar σ := by
          have h1 : |f v| ≤ |f v| * velPolyWeight 2 v := le_mul_of_one_le_right (abs_nonneg _) hw1
          have h2 : 0 ≤ |f vStar| * velPolyWeight 2 vStar :=
            mul_nonneg (abs_nonneg _) (velPolyWeight_nonneg 2 vStar)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hK) h2) hb0
  have hFpost_int : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      F_post z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    refine integrable_triple_maxwell_of_bound hb_meas hb_int hb_nn hf hf hFpost_meas (K * 2) ?_
    intro v vStar _ σ hσ
    have hb0 : 0 ≤ maxwellCrossSection b v vStar σ := hb_nn _ hσ
    have hσ1 : ‖(σ : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere σ
    have hbw : velPolyWeight 2 (sigmaPostVel v vStar σ) ≤
        2 * velPolyWeight 2 v * velPolyWeight 2 vStar := by
      have h := velPolyWeight_two_biSpeciesPostVel_le zero_lt_one zero_lt_one v vStar hσ1
      rw [biSpeciesPostVel_self_mass one_ne_zero] at h
      simpa [div_one, one_add_one_eq_two] using h
    dsimp only [F_post]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb0]
    calc
      |f v| * |f vStar| * maxwellCrossSection b v vStar σ * ‖ψ (sigmaPostVel v vStar σ)‖
        ≤ |f v| * |f vStar| * maxwellCrossSection b v vStar σ *
            (K * (2 * velPolyWeight 2 v * velPolyWeight 2 vStar)) := by
          gcongr; exact (hψ_bound _).trans (mul_le_mul_of_nonneg_left hbw hK)
      _ = K * 2 * (|f v| * velPolyWeight 2 v) * (|f vStar| * velPolyWeight 2 vStar) *
            maxwellCrossSection b v vStar σ := by ring
  have hFpostStar_int : Integrable
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        F_postStar z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    refine integrable_triple_maxwell_of_bound hb_meas hb_int hb_nn hf hf hFpostStar_meas
      (K * 2) ?_
    intro v vStar _ σ hσ
    have hb0 : 0 ≤ maxwellCrossSection b v vStar σ := hb_nn _ hσ
    have hσ1 : ‖-(σ : VelSpace3)‖ = 1 := by rw [norm_neg]; exact norm_eq_of_mem_sphere σ
    have hbw : velPolyWeight 2 (sigmaPostVelStar v vStar σ) ≤
        2 * velPolyWeight 2 v * velPolyWeight 2 vStar := by
      rw [← sigmaPostVel_neg_sigma]
      have h := velPolyWeight_two_biSpeciesPostVel_le zero_lt_one zero_lt_one v vStar hσ1
      rw [biSpeciesPostVel_self_mass one_ne_zero] at h
      simpa [div_one, one_add_one_eq_two] using h
    dsimp only [F_postStar]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb0]
    calc
      |f v| * |f vStar| * maxwellCrossSection b v vStar σ * ‖ψ (sigmaPostVelStar v vStar σ)‖
        ≤ |f v| * |f vStar| * maxwellCrossSection b v vStar σ *
            (K * (2 * velPolyWeight 2 v * velPolyWeight 2 vStar)) := by
          gcongr; exact (hψ_bound _).trans (mul_le_mul_of_nonneg_left hbw hK)
      _ = K * 2 * (|f v| * velPolyWeight 2 v) * (|f vStar| * velPolyWeight 2 vStar) *
            maxwellCrossSection b v vStar σ := by ring
  have h_inv_ids : ∀ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
      z.1.1 ≠ z.1.2 →
      sigmaPostVel (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))
        (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) (relVelDir z.1.1 z.1.2) = z.1.1 ∧
      sigmaPostVelStar (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))
        (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) (relVelDir z.1.1 z.1.2) = z.1.2 ∧
      maxwellCrossSection b (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))
        (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) (relVelDir z.1.1 z.1.2) =
        maxwellCrossSection b z.1.1 z.1.2 (z.2 : VelSpace3) := by
    intro z hz
    have hσ1 : ‖(z.2 : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere z.2
    have hne : ‖z.1.1 - z.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
    have h_coeff : ‖z.1.1 - z.1.2‖ / 2 * ‖z.1.1 - z.1.2‖⁻¹ = (2 : ℝ)⁻¹ := by
      field_simp [hne]
    have h1 : sigmaPostVel (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))
        (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) (relVelDir z.1.1 z.1.2) = z.1.1 := by
      rw [sigmaPostVel_def, sigmaPostVel_add_sigmaPostVelStar,
        norm_sigmaPostVel_sub_sigmaPostVelStar z.1.1 z.1.2 hσ1, relVelDir_def,
        smul_smul, h_coeff]
      module
    have h2 : sigmaPostVelStar (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))
        (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) (relVelDir z.1.1 z.1.2) = z.1.2 := by
      rw [sigmaPostVelStar_def, sigmaPostVel_add_sigmaPostVelStar,
        norm_sigmaPostVel_sub_sigmaPostVelStar z.1.1 z.1.2 hσ1, relVelDir_def,
        smul_smul, h_coeff]
      module
    have h3 : maxwellCrossSection b (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))
        (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) (relVelDir z.1.1 z.1.2) =
        maxwellCrossSection b z.1.1 z.1.2 (z.2 : VelSpace3) := by
      simpa only [biSpeciesPostVel_self_mass one_ne_zero,
        biSpeciesPostVelStar_self_mass one_ne_zero] using
        maxwellCrossSection_prePost hm b hz hσ1
    exact ⟨h1, h2, h3⟩
  have h_pull : ∀ (F G : VelSpace3 → VelSpace3 → VelSpace3 → E),
      StronglyMeasurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦ F z.1.1 z.1.2 z.2) →
      Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        F z.1.1 z.1.2 (z.2 : VelSpace3))
        ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) →
      (∀ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1, z.1.1 ≠ z.1.2 →
        F (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))
          (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) (relVelDir z.1.1 z.1.2) =
          G z.1.1 z.1.2 (z.2 : VelSpace3)) →
      Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        G z.1.1 z.1.2 (z.2 : VelSpace3))
        ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) ∧
        ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          G z.1.1 z.1.2 (z.2 : VelSpace3)
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
        ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          F z.1.1 z.1.2 (z.2 : VelSpace3)
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    intro F G hFm hFi hFG
    obtain ⟨hp_int, hp_eq⟩ := integral_biSpecies_prePost_involution hm hFm hFi
    have h_ae : (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        F (biSpeciesPostVel 1 1 z.1.1 z.1.2 (z.2 : VelSpace3))
          (biSpeciesPostVelStar 1 1 z.1.1 z.1.2 (z.2 : VelSpace3))
          (relVelDir z.1.1 z.1.2)) =ᵐ[(volume.prod volume).prod
          (volume : Measure VelSpace3).toSphere]
        fun z ↦ G z.1.1 z.1.2 (z.2 : VelSpace3) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_ne_prod_velSpace3] with z hz
      simp only [biSpeciesPostVel_self_mass one_ne_zero,
        biSpeciesPostVelStar_self_mass one_ne_zero]
      exact hFG z hz
    exact ⟨hp_int.congr h_ae, (integral_congr_ae h_ae).symm.trans hp_eq⟩
  obtain ⟨hGloss_int, hGloss_eq⟩ := h_pull F_post G_loss hFpost_meas hFpost_int fun z hz ↦ by
    obtain ⟨h1, _, h3⟩ := h_inv_ids z hz
    dsimp only [F_post, G_loss]; rw [h1, h3]
  obtain ⟨hGlossStar_int, hGlossStar_eq⟩ :=
    h_pull F_postStar G_lossStar hFpostStar_meas hFpostStar_int fun z hz ↦ by
      obtain ⟨_, h2, h3⟩ := h_inv_ids z hz
      dsimp only [F_postStar, G_lossStar]; rw [h2, h3]
  obtain ⟨hGpost_int, hGpost_eq⟩ := h_pull F_loss G_post hFloss_meas hFloss_int fun z hz ↦ by
    obtain ⟨_, _, h3⟩ := h_inv_ids z hz
    dsimp only [F_loss, G_post]; rw [h3]
  obtain ⟨hGpostStar_int, hGpostStar_eq⟩ :=
    h_pull F_lossStar G_postStar hFlossStar_meas hFlossStar_int fun z hz ↦ by
      obtain ⟨_, _, h3⟩ := h_inv_ids z hz
      dsimp only [F_lossStar, G_postStar]; rw [h3]
  have h_exch_loss : ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
      F_lossStar z.1.1 z.1.2 (z.2 : VelSpace3)
      ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        F_loss z.1.1 z.1.2 (z.2 : VelSpace3)
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    have h := integral_monoSpecies_exchange_involution (F := F_loss)
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [F_loss, F_lossStar]
    rw [maxwellCrossSection_swap_neg, mul_comm (f z.1.2) (f z.1.1)]
  have h_exch_post : ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
      F_postStar z.1.1 z.1.2 (z.2 : VelSpace3)
      ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        F_post z.1.1 z.1.2 (z.2 : VelSpace3)
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    have h := integral_monoSpecies_exchange_involution (F := F_post)
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [F_post, F_postStar]
    rw [maxwellCrossSection_swap_neg, mul_comm (f z.1.2) (f z.1.1), sigmaPostVel_swap,
      sigmaPostVel_neg_sigma]
  set μ := ((volume : Measure VelSpace3).prod (volume : Measure VelSpace3)).prod
    (volume : Measure VelSpace3).toSphere
  set I_loss : E := ∫ z, F_loss z.1.1 z.1.2 (z.2 : VelSpace3) ∂μ
  set I_post : E := ∫ z, F_post z.1.1 z.1.2 (z.2 : VelSpace3) ∂μ
  have h_lhs : ∫ v : VelSpace3, monoSpeciesCollisionOp (maxwellCrossSection b) f v • ψ v =
      I_post - I_loss := by
    have h_bi := integral_smul_biSpeciesCollisionOp_maxwell zero_lt_one zero_lt_one hb_meas hb_int
      hb_nn hf_meas hf_meas hf hf hψ_meas hK hψ_bound
    have h_sub : ∫ v : VelSpace3, ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        (f v * f vStar * maxwellCrossSection b v vStar σ) •
          (ψ (biSpeciesPostVel 1 1 v vStar σ) - ψ v)
        ∂(volume : Measure VelSpace3).toSphere = I_post - I_loss := by
      have h_eq_fn : (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
          F_post z.1.1 z.1.2 (z.2 : VelSpace3) - F_loss z.1.1 z.1.2 (z.2 : VelSpace3)) =
          fun z ↦ (f z.1.1 * f z.1.2 * maxwellCrossSection b z.1.1 z.1.2 (z.2 : VelSpace3)) •
            (ψ (biSpeciesPostVel 1 1 z.1.1 z.1.2 (z.2 : VelSpace3)) - ψ z.1.1) := by
        ext z
        dsimp only [F_post, F_loss]
        rw [biSpeciesPostVel_self_mass one_ne_zero, smul_sub]
      have h_int_sub : Integrable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
            F_post z.1.1 z.1.2 (z.2 : VelSpace3) - F_loss z.1.1 z.1.2 (z.2 : VelSpace3)) μ :=
        hFpost_int.sub hFloss_int
      dsimp only [I_post, I_loss]
      rw [← integral_sub hFpost_int hFloss_int, integral_prod _ h_int_sub,
        integral_prod _ h_int_sub.integral_prod_left]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦
        integral_congr_ae (Filter.Eventually.of_forall fun vStar ↦
          integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)))
      exact (congrFun h_eq_fn ((v, vStar), σ)).symm
    calc
      ∫ v : VelSpace3, monoSpeciesCollisionOp (maxwellCrossSection b) f v • ψ v
        = ∫ v : VelSpace3, biSpeciesCollisionOp 1 1 (maxwellCrossSection b) f f v • ψ v := by
          simp_rw [h_self]
      _ = I_post - I_loss := h_bi.trans h_sub
  let g1 : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → E :=
    fun z ↦ G_post z.1.1 z.1.2 (z.2 : VelSpace3) + G_postStar z.1.1 z.1.2 (z.2 : VelSpace3)
  let g2 : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → E :=
    fun z ↦ g1 z - G_loss z.1.1 z.1.2 (z.2 : VelSpace3)
  let g3 : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → E :=
    fun z ↦ g2 z - G_lossStar z.1.1 z.1.2 (z.2 : VelSpace3)
  let f1 : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → E :=
    fun z ↦ F_post z.1.1 z.1.2 (z.2 : VelSpace3) + F_postStar z.1.1 z.1.2 (z.2 : VelSpace3)
  let f2 : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → E :=
    fun z ↦ f1 z - F_loss z.1.1 z.1.2 (z.2 : VelSpace3)
  let f3 : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → E :=
    fun z ↦ f2 z - F_lossStar z.1.1 z.1.2 (z.2 : VelSpace3)
  have hg1 : Integrable g1 μ := hGpost_int.add hGpostStar_int
  have hg2 : Integrable g2 μ := hg1.sub hGloss_int
  have hg3 : Integrable g3 μ := hg2.sub hGlossStar_int
  have hf1 : Integrable f1 μ := hFpost_int.add hFpostStar_int
  have hf2 : Integrable f2 μ := hf1.sub hFloss_int
  have hf3 : Integrable f3 μ := hf2.sub hFlossStar_int
  let H : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → E := fun z ↦ g3 z - f3 z
  have hH_int : Integrable H μ := hg3.sub hf3
  have hH_val : ∫ z, H z ∂μ = (4 : ℝ) • (I_loss - I_post) := by
    have h_g3 : ∫ z, g3 z ∂μ = (2 : ℝ) • I_loss - (2 : ℝ) • I_post := by
      dsimp only [g3, g2, g1]
      rw [integral_sub hg2 hGlossStar_int, integral_sub hg1 hGloss_int,
        integral_add hGpost_int hGpostStar_int, hGpost_eq, hGpostStar_eq, hGloss_eq,
        hGlossStar_eq, h_exch_loss, h_exch_post]
      module
    have h_f3 : ∫ z, f3 z ∂μ = (2 : ℝ) • I_post - (2 : ℝ) • I_loss := by
      dsimp only [f3, f2, f1]
      rw [integral_sub hf2 hFlossStar_int, integral_sub hf1 hFloss_int,
        integral_add hFpost_int hFpostStar_int, h_exch_loss, h_exch_post]
      module
    dsimp only [H]
    rw [integral_sub hg3 hf3, h_g3, h_f3]
    module
  have h_rhs : ∫ v : VelSpace3, ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
      ((f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) - f v * f vStar) *
        maxwellCrossSection b v vStar σ) •
        (ψ (sigmaPostVel v vStar σ) + ψ (sigmaPostVelStar v vStar σ) - ψ v - ψ vStar)
      ∂(volume : Measure VelSpace3).toSphere = ∫ z, H z ∂μ := by
    rw [integral_prod _ hH_int, integral_prod _ hH_int.integral_prod_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦
      integral_congr_ae (Filter.Eventually.of_forall fun vStar ↦
        integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)))
    dsimp only [H, g3, g2, g1, f3, f2, f1, G_post, G_postStar, G_loss, G_lossStar,
      F_post, F_postStar, F_loss, F_lossStar]
    rw [sub_mul, sub_smul]
    simp only [smul_sub, smul_add]
  rw [h_lhs, h_rhs, hH_val, smul_smul]
  module

/-! ### 3. Closed Maxwell-molecule moment transfer laws -/

/-- Vanishing of the 0th moment (particle number conservation) for the mono-species Maxwell
collision operator: $\int_{\mathbb{R}^3} Q^m(f, f)(v)\,dv = 0$. -/
theorem integral_monoSpeciesCollisionOp_maxwell_eq_zero {b : ℝ → ℝ} (hb_meas : Measurable b)
    (hb_int : IntegrableOn b (Ioo (-1 : ℝ) 1) volume) (hb_nn : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ b s)
    {f : VelSpace3 → ℝ} (hf_meas : Measurable f) (hf : MemWeightedVelL1 2 f) :
    ∫ v : VelSpace3, monoSpeciesCollisionOp (maxwellCrossSection b) f v = 0 := by
  have h := integral_smul_monoSpeciesCollisionOp_maxwell hb_meas hb_int hb_nn hf_meas hf
    (ψ := fun _ : VelSpace3 ↦ (1 : ℝ)) stronglyMeasurable_const zero_le_one
    (fun v ↦ by simp)
  simp only [smul_eq_mul, mul_one, add_sub_cancel_right, sub_self, mul_zero, integral_zero] at h
  exact h

/-- Vanishing of the 1st moment (linear momentum conservation) for the mono-species Maxwell
collision operator: $\int_{\mathbb{R}^3} v\,Q^m(f, f)(v)\,dv = 0$. -/
theorem integral_smul_vel_monoSpeciesCollisionOp_maxwell_eq_zero {b : ℝ → ℝ}
    (hb_meas : Measurable b) (hb_int : IntegrableOn b (Ioo (-1 : ℝ) 1) volume)
    (hb_nn : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ b s)
    {f : VelSpace3 → ℝ} (hf_meas : Measurable f) (hf : MemWeightedVelL1 2 f) :
    ∫ v : VelSpace3, monoSpeciesCollisionOp (maxwellCrossSection b) f v • v = 0 := by
  have h := integral_smul_monoSpeciesCollisionOp_maxwell hb_meas hb_int hb_nn hf_meas hf
    (ψ := fun v : VelSpace3 ↦ v) continuous_id.stronglyMeasurable zero_le_one
    (fun v ↦ by
      rw [one_mul, velPolyWeight_two]
      nlinarith [sq_nonneg (‖v‖ - 1)])
  rw [h]
  suffices h0 : ∫ v : VelSpace3, ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
      ((f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) - f v * f vStar) *
        maxwellCrossSection b v vStar σ) •
        (sigmaPostVel v vStar σ + sigmaPostVelStar v vStar σ - v - vStar)
      ∂(volume : Measure VelSpace3).toSphere = 0 by rw [h0, smul_zero]
  simp_rw [sigmaPostVel_add_sigmaPostVelStar, sub_sub, sub_self, smul_zero, integral_zero]

/-- Vanishing of the 2nd moment (kinetic energy conservation) for the mono-species Maxwell
collision operator: $\int_{\mathbb{R}^3} \|v\|^2 Q^m(f, f)(v)\,dv = 0$. -/
theorem integral_norm_sq_mul_monoSpeciesCollisionOp_maxwell_eq_zero {b : ℝ → ℝ}
    (hb_meas : Measurable b) (hb_int : IntegrableOn b (Ioo (-1 : ℝ) 1) volume)
    (hb_nn : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ b s)
    {f : VelSpace3 → ℝ} (hf_meas : Measurable f) (hf : MemWeightedVelL1 2 f) :
    ∫ v : VelSpace3, ‖v‖ ^ 2 * monoSpeciesCollisionOp (maxwellCrossSection b) f v = 0 := by
  have h := integral_smul_monoSpeciesCollisionOp_maxwell hb_meas hb_int hb_nn hf_meas hf
    (ψ := fun v : VelSpace3 ↦ ‖v‖ ^ 2) (continuous_norm.pow 2).stronglyMeasurable zero_le_one
    (fun v ↦ by
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact norm_sq_le_velPolyWeight_two v)
  simp_rw [mul_comm (‖_‖ ^ 2)]
  change ∫ v : VelSpace3, monoSpeciesCollisionOp (maxwellCrossSection b) f v • ‖v‖ ^ 2 = 0
  rw [h]
  suffices h0 : ∫ v : VelSpace3, ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
      ((f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) - f v * f vStar) *
        maxwellCrossSection b v vStar σ) •
        (‖sigmaPostVel v vStar σ‖ ^ 2 + ‖sigmaPostVelStar v vStar σ‖ ^ 2 - ‖v‖ ^ 2 - ‖vStar‖ ^ 2)
      ∂(volume : Measure VelSpace3).toSphere = 0 by rw [h0, smul_zero]
  have hzero : ∀ (v vStar : VelSpace3) (σ : Metric.sphere (0 : VelSpace3) 1),
      ‖sigmaPostVel v vStar σ‖ ^ 2 + ‖sigmaPostVelStar v vStar σ‖ ^ 2 -
        ‖v‖ ^ 2 - ‖vStar‖ ^ 2 = 0 := fun v vStar σ ↦ by
    have he := norm_sigmaPostVel_sq_add_sq_unit v vStar (norm_eq_of_mem_sphere σ)
    linarith
  simp_rw [hzero, smul_zero, integral_zero]

/-- Vanishing of the 0th moment (species mass conservation) for the bi-species Maxwell collision
operator: $\int_{\mathbb{R}^3} Q^b_{m_1, m_2}(f, g)(v)\,dv = 0$. -/
theorem integral_biSpeciesCollisionOp_maxwell_eq_zero {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_int : IntegrableOn b (Ioo (-1 : ℝ) 1) volume)
    (hb_nn : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ b s)
    {f g : VelSpace3 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : MemWeightedVelL1 2 f) (hg : MemWeightedVelL1 2 g) :
    ∫ v : VelSpace3, biSpeciesCollisionOp m₁ m₂ (maxwellCrossSection b) f g v = 0 := by
  have h := integral_smul_biSpeciesCollisionOp_maxwell hm₁ hm₂ hb_meas hb_int hb_nn
    hf_meas hg_meas hf hg (ψ := fun _ : VelSpace3 ↦ (1 : ℝ)) stronglyMeasurable_const zero_le_one
    (fun v ↦ by simp)
  simp only [smul_eq_mul, mul_one, sub_self, mul_zero, integral_zero] at h
  exact h

private lemma integrable_smul_vel_of_memWeightedVelL1_two {f : VelSpace3 → ℝ}
    (hf : MemWeightedVelL1 2 f) : Integrable (fun v : VelSpace3 ↦ f v • v) := by
  refine hf.integrable_abs.mono'
    (hf.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, velPolyWeight_two]
  have hle : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- Exact 1st moment (momentum transfer) of the bi-species Maxwell-molecule collision operator
for even nonnegative $b \in L^1(-1, 1)$ and $f, g \in L^1_2(\mathbb{R}^3)$:
$\int_{\mathbb{R}^3} Q^b_{m_1, m_2}(f, g)(v)\,v\,dv =
2\pi \|b\|_{L^1} \frac{m_2}{m_1 + m_2}
\bigl((\int f)(\int v_* g) - (\int g)(\int v f)\bigr)$. -/
theorem integral_smul_vel_biSpeciesCollisionOp_maxwell {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_int : IntegrableOn b (Ioo (-1 : ℝ) 1) volume)
    (hb_nn : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ b s) (hb_even : ∀ s : ℝ, b (-s) = b s)
    {f g : VelSpace3 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : MemWeightedVelL1 2 f) (hg : MemWeightedVelL1 2 g) :
    ∫ v : VelSpace3, biSpeciesCollisionOp m₁ m₂ (maxwellCrossSection b) f g v • v =
      (2 * Real.pi * (∫ s in Ioo (-1 : ℝ) 1, |b s|) * (m₂ / (m₁ + m₂))) •
        ((∫ v : VelSpace3, f v) • (∫ v : VelSpace3, g v • v) -
          (∫ v : VelSpace3, g v) • (∫ v : VelSpace3, f v • v)) := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  rw [integral_smul_biSpeciesCollisionOp_maxwell hm₁ hm₂ hb_meas hb_int hb_nn hf_meas hg_meas
    hf hg (ψ := fun v : VelSpace3 ↦ v) continuous_id.stronglyMeasurable zero_le_one
    (fun v ↦ by rw [one_mul, velPolyWeight_two]; nlinarith [sq_nonneg (‖v‖ - 1)])]
  set C : ℝ := 2 * Real.pi * ∫ s in Ioo (-1 : ℝ) 1, |b s|
  have h_sph : ∀ v vStar : VelSpace3, v ≠ vStar →
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        (f v * g vStar * maxwellCrossSection b v vStar σ) •
          (biSpeciesPostVel m₁ m₂ v vStar σ - v) ∂(volume : Measure VelSpace3).toSphere =
        (C * (m₂ / (m₁ + m₂))) • ((f v * g vStar) • (vStar - v)) := by
    intro v vStar hvv
    have h_diff : ∀ σ : VelSpace3,
        biSpeciesPostVel m₁ m₂ v vStar σ - v =
          (m₂ / (m₁ + m₂)) • (vStar - v) + (m₂ / (m₁ + m₂) * ‖v - vStar‖) • σ := fun σ ↦ by
      rw [biSpeciesPostVel_def]
      have hc1 : (m₁ + m₂)⁻¹ * m₁ - 1 = -(m₂ / (m₁ + m₂)) := by field_simp [hm]; ring
      have hc2 : (m₁ + m₂)⁻¹ * m₂ = m₂ / (m₁ + m₂) := by field_simp [hm]
      have hc3 : (m₁ + m₂)⁻¹ * (m₂ * ‖v - vStar‖) = m₂ / (m₁ + m₂) * ‖v - vStar‖ := by
        field_simp [hm]
      simp only [smul_add, smul_smul, hc2, hc3]
      calc
        ((m₁ + m₂)⁻¹ * m₁) • v + (m₂ / (m₁ + m₂)) • vStar + (m₂ / (m₁ + m₂) * ‖v - vStar‖) • σ - v
          = ((m₁ + m₂)⁻¹ * m₁ - 1) • v + (m₂ / (m₁ + m₂)) • vStar +
              (m₂ / (m₁ + m₂) * ‖v - vStar‖) • σ := by rw [sub_smul, one_smul]; abel
        _ = (m₂ / (m₁ + m₂)) • (vStar - v) + (m₂ / (m₁ + m₂) * ‖v - vStar‖) • σ := by
            rw [hc1, neg_smul, smul_sub]; abel
    have h_zonal := integrable_and_integral_toSphere_zonal_Ioo (norm_relVelDir hvv) hb_meas hb_int
    have h_int1 : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        (f v * g vStar * maxwellCrossSection b v vStar σ) • ((m₂ / (m₁ + m₂)) • (vStar - v)))
        (volume : Measure VelSpace3).toSphere :=
      (h_zonal.1.const_mul (f v * g vStar)).smul_const _
    have h_int2 : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        (f v * g vStar * maxwellCrossSection b v vStar σ) •
          ((m₂ / (m₁ + m₂) * ‖v - vStar‖) • (σ : VelSpace3)))
        (volume : Measure VelSpace3).toSphere := by
      have h_sm : StronglyMeasurable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
          (f v * g vStar * maxwellCrossSection b v vStar σ) •
            ((m₂ / (m₁ + m₂) * ‖v - vStar‖) • (σ : VelSpace3))) := by
        have hB : Measurable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
            maxwellCrossSection b v vStar σ) :=
          hb_meas.comp (continuous_const.inner continuous_subtype_val).measurable
        exact ((measurable_const.mul hB).stronglyMeasurable).smul
          (by fun_prop : Continuous fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
            (m₂ / (m₁ + m₂) * ‖v - vStar‖) • (σ : VelSpace3)).stronglyMeasurable
      refine (h_zonal.1.norm.const_mul
        (|f v * g vStar| * |m₂ / (m₁ + m₂) * ‖v - vStar‖|)).mono'
        h_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun σ ↦ ?_)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_eq_of_mem_sphere σ,
        mul_one, abs_mul]
      exact le_of_eq (by rw [Real.norm_eq_abs, maxwellCrossSection_def]; ring)
    have h_split : ∀ σ : Metric.sphere (0 : VelSpace3) 1,
        (f v * g vStar * maxwellCrossSection b v vStar σ) •
          (biSpeciesPostVel m₁ m₂ v vStar σ - v) =
          (f v * g vStar * maxwellCrossSection b v vStar σ) • ((m₂ / (m₁ + m₂)) • (vStar - v)) +
          (f v * g vStar * maxwellCrossSection b v vStar σ) •
            ((m₂ / (m₁ + m₂) * ‖v - vStar‖) • (σ : VelSpace3)) := fun σ ↦ by
      rw [h_diff σ, smul_add]
    simp_rw [h_split]
    rw [integral_add h_int1 h_int2]
    have h_term2 : ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        (f v * g vStar * maxwellCrossSection b v vStar σ) •
          ((m₂ / (m₁ + m₂) * ‖v - vStar‖) • (σ : VelSpace3))
        ∂(volume : Measure VelSpace3).toSphere = 0 := by
      have h_pull : ∀ σ : Metric.sphere (0 : VelSpace3) 1,
          (f v * g vStar * maxwellCrossSection b v vStar σ) •
            ((m₂ / (m₁ + m₂) * ‖v - vStar‖) • (σ : VelSpace3)) =
            (f v * g vStar * (m₂ / (m₁ + m₂) * ‖v - vStar‖)) •
              (maxwellCrossSection b v vStar σ • (σ : VelSpace3)) := fun σ ↦ by
        rw [smul_smul, smul_smul]; congr 1; ring
      simp_rw [h_pull]
      rw [integral_smul, integral_toSphere_smul_maxwellCrossSection_eq_zero v vStar hb_even,
        smul_zero]
    rw [h_term2, add_zero, integral_smul_const, integral_const_mul,
      integral_toSphere_maxwellCrossSection hvv hb_meas hb_int hb_nn]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have h_ae_v : ∀ v : VelSpace3,
      ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        (f v * g vStar * maxwellCrossSection b v vStar σ) •
          (biSpeciesPostVel m₁ m₂ v vStar σ - v) ∂(volume : Measure VelSpace3).toSphere =
        (C * (m₂ / (m₁ + m₂))) •
          (f v • (∫ vStar : VelSpace3, g vStar • vStar) -
            (∫ vStar : VelSpace3, g vStar) • (f v • v)) := by
    intro v
    have h_ae_star : ∀ᵐ vStar : VelSpace3 ∂volume, v ≠ vStar := by
      rw [ae_iff]
      have hset : {vStar : VelSpace3 | ¬ v ≠ vStar} = {v} := by ext w; simp [eq_comm]
      rw [hset, measure_singleton]
    rw [integral_congr_ae (h_ae_star.mono fun vStar hvv ↦ h_sph v vStar hvv), integral_smul]
    congr 1
    have hg0 : Integrable g := hg.integrable (by positivity)
    have hg1 : Integrable (fun vStar : VelSpace3 ↦ g vStar • vStar) :=
      integrable_smul_vel_of_memWeightedVelL1_two hg
    have hg1' : Integrable (fun vStar : VelSpace3 ↦ f v • (g vStar • vStar)) := hg1.smul (f v)
    have hg0' : Integrable (fun vStar : VelSpace3 ↦ g vStar • (f v • v)) := hg0.smul_const (f v • v)
    have h_eq_fn : (fun vStar : VelSpace3 ↦ (f v * g vStar) • (vStar - v)) =
        fun vStar ↦ f v • (g vStar • vStar) - g vStar • (f v • v) := by
      ext vStar
      rw [smul_sub, mul_smul, mul_comm (f v) (g vStar), mul_smul]
    rw [h_eq_fn, integral_sub hg1' hg0', integral_smul, integral_smul_const]
  simp_rw [h_ae_v]
  rw [integral_smul]
  congr 1
  have hf0 : Integrable f := hf.integrable (by positivity)
  have hf1 : Integrable (fun v : VelSpace3 ↦ f v • v) :=
    integrable_smul_vel_of_memWeightedVelL1_two hf
  have hf0' : Integrable (fun v : VelSpace3 ↦ f v • (∫ vStar : VelSpace3, g vStar • vStar)) :=
    hf0.smul_const _
  have hf1' : Integrable (fun v : VelSpace3 ↦ (∫ vStar : VelSpace3, g vStar) • (f v • v)) :=
    hf1.smul (∫ vStar : VelSpace3, g vStar)
  rw [integral_sub hf0' hf1', integral_smul_const, integral_smul]

/-- Exact 2nd moment (kinetic energy transfer) of the bi-species Maxwell-molecule collision
operator for even nonnegative $b \in L^1(-1, 1)$ and $f, g \in L^1_2(\mathbb{R}^3)$:
$\int_{\mathbb{R}^3} \|v\|^2 Q^b_{m_1, m_2}(f, g)(v)\,dv =
4\pi \|b\|_{L^1} \frac{m_2}{(m_1 + m_2)^2}
\bigl(m_2 (\int f)(\int \|v_*\|^2 g) - m_1 (\int g)(\int \|v\|^2 f)
+ (m_1 - m_2) \langle \int v f, \int v_* g\rangle\bigr)$. -/
theorem integral_norm_sq_mul_biSpeciesCollisionOp_maxwell {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_int : IntegrableOn b (Ioo (-1 : ℝ) 1) volume)
    (hb_nn : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ b s) (hb_even : ∀ s : ℝ, b (-s) = b s)
    {f g : VelSpace3 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : MemWeightedVelL1 2 f) (hg : MemWeightedVelL1 2 g) :
    ∫ v : VelSpace3, ‖v‖ ^ 2 * biSpeciesCollisionOp m₁ m₂ (maxwellCrossSection b) f g v =
      4 * Real.pi * (∫ s in Ioo (-1 : ℝ) 1, |b s|) * (m₂ / (m₁ + m₂) ^ 2) *
        (m₂ * (∫ v : VelSpace3, f v) * (∫ v : VelSpace3, ‖v‖ ^ 2 * g v) -
          m₁ * (∫ v : VelSpace3, g v) * (∫ v : VelSpace3, ‖v‖ ^ 2 * f v) +
          (m₁ - m₂) * ⟪∫ v : VelSpace3, f v • v, ∫ v : VelSpace3, g v • v⟫) := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  simp_rw [mul_comm (‖_‖ ^ 2)]
  change ∫ v : VelSpace3, biSpeciesCollisionOp m₁ m₂ (maxwellCrossSection b) f g v • ‖v‖ ^ 2 = _
  rw [integral_smul_biSpeciesCollisionOp_maxwell hm₁ hm₂ hb_meas hb_int hb_nn hf_meas hg_meas
    hf hg (ψ := fun v : VelSpace3 ↦ ‖v‖ ^ 2) (continuous_norm.pow 2).stronglyMeasurable zero_le_one
    (fun v ↦ by
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact norm_sq_le_velPolyWeight_two v)]
  set C : ℝ := 2 * Real.pi * ∫ s in Ioo (-1 : ℝ) 1, |b s|
  have h_norm_sq : ∀ (v vStar : VelSpace3) (σ : Metric.sphere (0 : VelSpace3) 1),
      ‖biSpeciesPostVel m₁ m₂ v vStar σ‖ ^ 2 - ‖v‖ ^ 2 =
        (2 * m₂ / (m₁ + m₂) ^ 2) *
          (m₂ * ‖vStar‖ ^ 2 - m₁ * ‖v‖ ^ 2 + (m₁ - m₂) * ⟪v, vStar⟫) +
        (2 * m₂ * ‖v - vStar‖ / (m₁ + m₂) ^ 2) *
          ⟪m₁ • v + m₂ • vStar, (σ : VelSpace3)⟫ := by
    intro v vStar σ
    have hσ1 : ‖(σ : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere σ
    rw [biSpeciesPostVel_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real,
      norm_add_sq_real, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, hσ1, mul_one]
    simp only [mul_pow, sq_abs, inner_smul_left, inner_smul_right, conj_trivial]
    rw [norm_sub_sq_real]
    field_simp [hm]
    ring
  have h_sph : ∀ v vStar : VelSpace3, v ≠ vStar →
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        (f v * g vStar * maxwellCrossSection b v vStar σ) •
          (‖biSpeciesPostVel m₁ m₂ v vStar σ‖ ^ 2 - ‖v‖ ^ 2)
        ∂(volume : Measure VelSpace3).toSphere =
        (2 * C * (m₂ / (m₁ + m₂) ^ 2)) * (f v * g vStar *
          (m₂ * ‖vStar‖ ^ 2 - m₁ * ‖v‖ ^ 2 + (m₁ - m₂) * ⟪v, vStar⟫)) := by
    intro v vStar hvv
    have h_zonal := integrable_and_integral_toSphere_zonal_Ioo (norm_relVelDir hvv) hb_meas hb_int
    set A : ℝ := (2 * m₂ / (m₁ + m₂) ^ 2) *
      (m₂ * ‖vStar‖ ^ 2 - m₁ * ‖v‖ ^ 2 + (m₁ - m₂) * ⟪v, vStar⟫)
    set D : ℝ := 2 * m₂ * ‖v - vStar‖ / (m₁ + m₂) ^ 2
    have h_int1 : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        (f v * g vStar * A) * maxwellCrossSection b v vStar σ)
        (volume : Measure VelSpace3).toSphere := h_zonal.1.const_mul _
    have h_int2 : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        (f v * g vStar * D) *
          (⟪m₁ • v + m₂ • vStar, (σ : VelSpace3)⟫ * maxwellCrossSection b v vStar σ))
        (volume : Measure VelSpace3).toSphere := by
      have hB : Measurable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
          maxwellCrossSection b v vStar σ) :=
        hb_meas.comp (continuous_const.inner continuous_subtype_val).measurable
      have h_sm : StronglyMeasurable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
          (f v * g vStar * D) *
            (⟪m₁ • v + m₂ • vStar, (σ : VelSpace3)⟫ * maxwellCrossSection b v vStar σ)) :=
        (measurable_const.mul
          ((continuous_const.inner continuous_subtype_val).measurable.mul hB)).stronglyMeasurable
      refine (h_zonal.1.norm.const_mul
        (|f v * g vStar * D| * ‖m₁ • v + m₂ • vStar‖)).mono'
        h_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun σ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul (f v * g vStar * D),
        abs_mul ⟪m₁ • v + m₂ • vStar, (σ : VelSpace3)⟫]
      have hcs : |⟪m₁ • v + m₂ • vStar, (σ : VelSpace3)⟫| ≤ ‖m₁ • v + m₂ • vStar‖ := by
        simpa [norm_eq_of_mem_sphere σ] using abs_real_inner_le_norm (m₁ • v + m₂ • vStar) σ
      calc
        |f v * g vStar * D| * (|⟪m₁ • v + m₂ • vStar, (σ : VelSpace3)⟫| *
            |maxwellCrossSection b v vStar σ|)
          ≤ |f v * g vStar * D| * (‖m₁ • v + m₂ • vStar‖ *
              |maxwellCrossSection b v vStar σ|) := by gcongr
        _ = |f v * g vStar * D| * ‖m₁ • v + m₂ • vStar‖ *
              ‖b ⟪relVelDir v vStar, (σ : VelSpace3)⟫‖ := by
            rw [Real.norm_eq_abs, maxwellCrossSection_def]; ring
    have h_split : ∀ σ : Metric.sphere (0 : VelSpace3) 1,
        (f v * g vStar * maxwellCrossSection b v vStar σ) •
          (‖biSpeciesPostVel m₁ m₂ v vStar σ‖ ^ 2 - ‖v‖ ^ 2) =
          (f v * g vStar * A) * maxwellCrossSection b v vStar σ +
          (f v * g vStar * D) *
            (⟪m₁ • v + m₂ • vStar, (σ : VelSpace3)⟫ * maxwellCrossSection b v vStar σ) := by
      intro σ
      rw [smul_eq_mul, h_norm_sq v vStar σ]
      dsimp only [A, D]
      ring
    simp_rw [h_split]
    rw [integral_add h_int1 h_int2, integral_const_mul, integral_const_mul,
      integral_toSphere_inner_mul_maxwellCrossSection_eq_zero _ v vStar hb_even, mul_zero,
      add_zero, integral_toSphere_maxwellCrossSection hvv hb_meas hb_int hb_nn]
    dsimp only [A, C]
    ring
  have hf0 : Integrable f := hf.integrable (by positivity)
  have hg0 : Integrable g := hg.integrable (by positivity)
  have hf1 : Integrable (fun v : VelSpace3 ↦ f v • v) :=
    integrable_smul_vel_of_memWeightedVelL1_two hf
  have hg1 : Integrable (fun v : VelSpace3 ↦ g v • v) :=
    integrable_smul_vel_of_memWeightedVelL1_two hg
  have hf2 : Integrable (fun v : VelSpace3 ↦ ‖v‖ ^ 2 * f v) := hf.integrable_mul_norm_sq le_rfl
  have hg2 : Integrable (fun v : VelSpace3 ↦ ‖v‖ ^ 2 * g v) := hg.integrable_mul_norm_sq le_rfl
  have h_ae_v : ∀ v : VelSpace3,
      ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        (f v * g vStar * maxwellCrossSection b v vStar σ) •
          (‖biSpeciesPostVel m₁ m₂ v vStar σ‖ ^ 2 - ‖v‖ ^ 2)
        ∂(volume : Measure VelSpace3).toSphere =
        (2 * C * (m₂ / (m₁ + m₂) ^ 2)) *
          (m₂ * f v * (∫ vStar : VelSpace3, ‖vStar‖ ^ 2 * g vStar) -
            m₁ * (‖v‖ ^ 2 * f v) * (∫ vStar : VelSpace3, g vStar) +
            (m₁ - m₂) * ⟪f v • v, ∫ vStar : VelSpace3, g vStar • vStar⟫) := by
    intro v
    have h_ae_star : ∀ᵐ vStar : VelSpace3 ∂volume, v ≠ vStar := by
      rw [ae_iff]
      have hset : {vStar : VelSpace3 | ¬ v ≠ vStar} = {v} := by ext w; simp [eq_comm]
      rw [hset, measure_singleton]
    rw [integral_congr_ae (h_ae_star.mono fun vStar hvv ↦ h_sph v vStar hvv), integral_const_mul]
    congr 1
    let Lv : VelSpace3 →L[ℝ] ℝ := innerSL ℝ (f v • v)
    have h_inner_eq : ∀ vStar : VelSpace3,
        f v * g vStar * ((m₁ - m₂) * ⟪v, vStar⟫) =
          (m₁ - m₂) * Lv (g vStar • vStar) := fun vStar ↦ by
      simp only [Lv, innerSL_apply_apply, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    have h_rew : (fun vStar : VelSpace3 ↦ f v * g vStar *
        (m₂ * ‖vStar‖ ^ 2 - m₁ * ‖v‖ ^ 2 + (m₁ - m₂) * ⟪v, vStar⟫)) =
        fun vStar ↦ ((m₂ * f v) * (‖vStar‖ ^ 2 * g vStar) -
          (m₁ * (‖v‖ ^ 2 * f v)) * g vStar) + (m₁ - m₂) * Lv (g vStar • vStar) := by
      ext vStar
      rw [mul_add, mul_sub, h_inner_eq]
      ring
    have h_t1 : Integrable (fun vStar : VelSpace3 ↦ (m₂ * f v) * (‖vStar‖ ^ 2 * g vStar)) :=
      hg2.const_mul _
    have h_t2 : Integrable (fun vStar : VelSpace3 ↦ (m₁ * (‖v‖ ^ 2 * f v)) * g vStar) :=
      hg0.const_mul _
    have h_t12 : Integrable (fun vStar : VelSpace3 ↦
        (m₂ * f v) * (‖vStar‖ ^ 2 * g vStar) - (m₁ * (‖v‖ ^ 2 * f v)) * g vStar) :=
      h_t1.sub h_t2
    have h_t3 : Integrable (fun vStar : VelSpace3 ↦ (m₁ - m₂) * Lv (g vStar • vStar)) :=
      (Lv.integrable_comp hg1).const_mul _
    rw [h_rew, integral_add h_t12 h_t3, integral_sub h_t1 h_t2,
      integral_const_mul, integral_const_mul, integral_const_mul, Lv.integral_comp_comm hg1]
    simp only [Lv, innerSL_apply_apply]
  simp_rw [h_ae_v]
  rw [integral_const_mul]
  let Lg : VelSpace3 →L[ℝ] ℝ := innerSL ℝ (∫ vStar : VelSpace3, g vStar • vStar)
  have h_rew2 : (fun v : VelSpace3 ↦
      m₂ * f v * (∫ vStar : VelSpace3, ‖vStar‖ ^ 2 * g vStar) -
        m₁ * (‖v‖ ^ 2 * f v) * (∫ vStar : VelSpace3, g vStar) +
        (m₁ - m₂) * ⟪f v • v, ∫ vStar : VelSpace3, g vStar • vStar⟫) =
      fun v ↦ ((m₂ * ∫ vStar : VelSpace3, ‖vStar‖ ^ 2 * g vStar) * f v -
        (m₁ * ∫ vStar : VelSpace3, g vStar) * (‖v‖ ^ 2 * f v)) +
        (m₁ - m₂) * Lg (f v • v) := by
    ext v
    simp only [Lg, innerSL_apply_apply, real_inner_comm]
    ring
  have h_u1 : Integrable (fun v : VelSpace3 ↦
      (m₂ * ∫ vStar : VelSpace3, ‖vStar‖ ^ 2 * g vStar) * f v) := hf0.const_mul _
  have h_u2 : Integrable (fun v : VelSpace3 ↦
      (m₁ * ∫ vStar : VelSpace3, g vStar) * (‖v‖ ^ 2 * f v)) := hf2.const_mul _
  have h_u12 : Integrable (fun v : VelSpace3 ↦
      (m₂ * ∫ vStar : VelSpace3, ‖vStar‖ ^ 2 * g vStar) * f v -
        (m₁ * ∫ vStar : VelSpace3, g vStar) * (‖v‖ ^ 2 * f v)) := h_u1.sub h_u2
  have h_u3 : Integrable (fun v : VelSpace3 ↦ (m₁ - m₂) * Lg (f v • v)) :=
    (Lg.integrable_comp hf1).const_mul _
  rw [h_rew2, integral_add h_u12 h_u3, integral_sub h_u1 h_u2,
    integral_const_mul, integral_const_mul, integral_const_mul, Lg.integral_comp_comm hf1]
  simp only [Lg, innerSL_apply_apply, real_inner_comm, C]
  have hfg_comm : (∫ v : VelSpace3, ‖v‖ ^ 2 * g v) = ∫ v : VelSpace3, g v * ‖v‖ ^ 2 := by
    simp_rw [mul_comm]
  have hff_comm : (∫ v : VelSpace3, ‖v‖ ^ 2 * f v) = ∫ v : VelSpace3, f v * ‖v‖ ^ 2 := by
    simp_rw [mul_comm]
  rw [hfg_comm, hff_comm]
  ring

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
