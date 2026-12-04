/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.Convection
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.HeatTest

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Regularized Backward Heat Identity for Distributional Navier–Stokes Solutions

Defines the localized velocity `localizedVel` and localized inhomogeneous heat forcing
`localizedHeatForcing` for arbitrary smooth compactly supported spatial and temporal cutoffs
$\chi \in C_c^\infty(\Omega)$ and $\eta \in C_c^\infty((t_0, \infty))$, proves global spatial
integrability of localized locally integrable fields, and establishes the exact regularized
backward heat identity `cutoff_backHeat_identity` by testing the distributional Navier–Stokes
momentum equation on $\Omega \times (t_0, t)$ against
$\psi_\varepsilon(x, s) = \eta(s)\,\chi(x)\,\Phi_\varepsilon(x, s)$ with
$\Phi_\varepsilon(x, s) = \rho_\varepsilon(s)\,(K_{t - s} \star \varphi)(x)$, proved under
standard Lean axioms.

## Main definitions (in `PaperLib.Analysis.IncompressibleNavierStokesRegularity`)

* `localizedVel`: localized velocity field $(\eta(s)\,\chi(x)) u(x, s)$.
* `localizedHeatForcing`: localized inhomogeneous heat forcing
  $(\eta'\chi - \eta\Delta\chi)u - 2\eta G\nabla\chi - \eta\chi((u\cdot\nabla)u + P)$.

## Main results (in `PaperLib.Analysis.IncompressibleNavierStokesRegularity`)

* `integrable_smul_of_locallyIntegrableOn`: global integrability of a compactly supported
  continuous scalar multiple of a locally integrable field on an arbitrary space.
* `integrable_localizedVel`: global spatial integrability of `localizedVel` slices.
* `cutoff_backHeat_identity`: exact regularized backward heat identity for arbitrary open
  $\Omega \subseteq \mathbb{R}^3$, $t_0 \in \mathbb{R}$, $t \le 0$, $\varepsilon > 0$, smooth
  compactly supported cutoffs $\chi, \eta$, and minimal $L^1_{\mathrm{loc}} / L^2_{\mathrm{loc}}$
  regularity.

## References

* J. Leray, "Sur le mouvement d'un liquide visqueux emplissant l'espace," *Acta Math.* **63**
  (1934), 193–248, doi:10.1007/bf02547354.
* F. Lin, "A new proof of the Caffarelli–Kohn–Nirenberg theorem," *Comm. Pure Appl. Math.* **51**
  (1998), no. 3, 241–257, doi:10.1002/(sici)1097-0312(199803)51:3<241::aid-cpa2>3.0.co;2-a.
* O. A. Ladyzhenskaya and G. A. Seregin, "On partial regularity of suitable weak solutions to the
  three-dimensional Navier–Stokes equations," *J. Math. Fluid Mech.* **1** (1999), 356–387,
  doi:10.1007/s000210050015.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics, Vol. 19,
  AMS, 2010, doi:10.1090/gsm/019.
* G. Seregin, *Lecture Notes on Regularity Theory for the Navier–Stokes Equations*, World
  Scientific, 2014, doi:10.1142/9314.
* T.-P. Tsai, *Lectures on Navier–Stokes Equations*, Graduate Studies in Mathematics, Vol. 192,
  AMS, 2018, doi:10.1090/gsm/192.
-/

public section

noncomputable section

namespace PaperLib.Analysis.IncompressibleNavierStokesRegularity

open IncompressibleNavierStokes
open ContinuousLinearMap EuclideanSpace InnerProductSpace MeasureTheory Metric Set Filter
  TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient Laplacian RealInnerProductSpace
  Topology

/-! ### Localized velocity and forcing fields -/

/-- Localized velocity field $w_{\chi,\eta}(x, s) = \eta(s)\,\chi(x)\,u(x, s)$ for arbitrary
spatial cutoff $\chi : \mathbb{R}^3 \to \mathbb{R}$ and temporal cutoff $\eta : \mathbb{R} \to
\mathbb{R}$. -/
@[expose] def localizedVel (χ : Vec3 → ℝ) (η : ℝ → ℝ) (u : Spacetime3 → Vec3)
    (z : Spacetime3) : Vec3 :=
  (η z.2 * χ z.1) • u z

/-- Definitional unfolding of `localizedVel`. -/
lemma localizedVel_def (χ : Vec3 → ℝ) (η : ℝ → ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) :
    localizedVel χ η u z = (η z.2 * χ z.1) • u z := rfl

/-- Vanishing of `localizedVel` outside the spatial topological support `tsupport χ`. -/
lemma localizedVel_eq_zero_of_notMem_tsupport_spatial (χ : Vec3 → ℝ) (η : ℝ → ℝ)
    (u : Spacetime3 → Vec3) {z : Spacetime3} (hz : z.1 ∉ tsupport χ) :
    localizedVel χ η u z = 0 := by
  simp [localizedVel, image_eq_zero_of_notMem_tsupport hz]

/-- Vanishing of `localizedVel` outside the temporal topological support `tsupport η`. -/
lemma localizedVel_eq_zero_of_notMem_tsupport_temporal (χ : Vec3 → ℝ) (η : ℝ → ℝ)
    (u : Spacetime3 → Vec3) {z : Spacetime3} (hz : z.2 ∉ tsupport η) :
    localizedVel χ η u z = 0 := by
  simp [localizedVel, image_eq_zero_of_notMem_tsupport hz]

/-- Localized inhomogeneous heat forcing
$F_{\chi,\eta} = (\eta'\chi)u - 2\eta(G\nabla\chi) - (\eta\Delta\chi)u -
(\eta\chi)(u\cdot\nabla)u - (\eta\chi)P$ associated with $\partial_s(\eta\chi u) -
\Delta(\eta\chi u) = F_{\chi,\eta}$. -/
@[expose] def localizedHeatForcing (χ : Vec3 → ℝ) (η : ℝ → ℝ) (u : Spacetime3 → Vec3)
    (G : Spacetime3 → VelGrad3) (P : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  (deriv η z.2 * χ z.1) • u z -
    (2 * η z.2) • velGradMul (G z) (∇ χ z.1) -
    (η z.2 * Δ χ z.1) • u z -
    (η z.2 * χ z.1) • convectiveForce u G z -
    (η z.2 * χ z.1) • P z

/-- Definitional unfolding of `localizedHeatForcing`. -/
lemma localizedHeatForcing_def (χ : Vec3 → ℝ) (η : ℝ → ℝ) (u : Spacetime3 → Vec3)
    (G : Spacetime3 → VelGrad3) (P : Spacetime3 → Vec3) (z : Spacetime3) :
    localizedHeatForcing χ η u G P z =
      (deriv η z.2 * χ z.1) • u z -
        (2 * η z.2) • velGradMul (G z) (∇ χ z.1) -
        (η z.2 * Δ χ z.1) • u z -
        (η z.2 * χ z.1) • convectiveForce u G z -
        (η z.2 * χ z.1) • P z := rfl

/-- Vanishing of `localizedHeatForcing` outside the spatial topological support `tsupport χ`. -/
lemma localizedHeatForcing_eq_zero_of_notMem_tsupport (χ : Vec3 → ℝ) (η : ℝ → ℝ)
    (u : Spacetime3 → Vec3) (G : Spacetime3 → VelGrad3) (P : Spacetime3 → Vec3)
    {z : Spacetime3} (hz : z.1 ∉ tsupport χ) :
    localizedHeatForcing χ η u G P z = 0 := by
  have hχ0 : χ z.1 = 0 := image_eq_zero_of_notMem_tsupport hz
  have hgrad0 : ∇ χ z.1 = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_gradient_subset χ hm)
  have hΔ0 : Δ χ z.1 = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_laplacian_subset χ hm)
  have hvel0 : velGradMul (G z) (∇ χ z.1) = 0 := by
    rw [hgrad0]; ext i; simp [velGradMul_apply]
  simp [localizedHeatForcing, hχ0, hΔ0, hvel0]

/-! ### Restriction and local-integrability helpers -/

private lemma integrableOn_smul_bdd {B : Set Vec3} {c : Vec3 → ℝ} {f : Vec3 → Vec3} {M : ℝ}
    (hf : IntegrableOn f B volume) (hc_m : AEStronglyMeasurable c (volume.restrict B))
    (hc_bd : ∀ᵐ x ∂volume.restrict B, ‖c x‖ ≤ M) :
    IntegrableOn (fun x ↦ c x • f x) B volume := by
  refine (hf.norm.const_mul M).mono' (hc_m.smul hf.aestronglyMeasurable) ?_
  filter_upwards [hc_bd] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma aestronglyMeasurable_velGrad_entry {B : Set Vec3} {G : Vec3 → VelGrad3}
    (hG : AEStronglyMeasurable G (volume.restrict B)) (i j : Fin 3) :
    AEStronglyMeasurable (fun x ↦ G x i j) (volume.restrict B) :=
  (continuous_apply j).comp_aestronglyMeasurable
    ((continuous_apply i).comp_aestronglyMeasurable hG)

private lemma continuous_velGrad_entry {H : Vec3 → VelGrad3} (hH : Continuous H) (i j : Fin 3) :
    Continuous (fun x ↦ H x i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp hH)

private lemma memLp_coord_of_velGradNormSq_integrable {B : Set Vec3}
    {G : Vec3 → VelGrad3} (hG_m : AEStronglyMeasurable G (volume.restrict B))
    (hG_int : IntegrableOn (fun x ↦ velGradNormSq (G x)) B volume) (i j : Fin 3) :
    MemLp (fun x ↦ G x i j) 2 (volume.restrict B) := by
  have hm : AEStronglyMeasurable (fun x ↦ G x i j) (volume.restrict B) :=
    aestronglyMeasurable_velGrad_entry hG_m i j
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  refine hG_int.mono' (hm.pow 2) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), velGradNormSq_apply]
  have h1 : G x i j ^ 2 ≤ ∑ k : Fin 3, G x i k ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ G x i k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ k : Fin 3, G x i k ^ 2) ≤ ∑ l : Fin 3, ∑ k : Fin 3, G x l k ^ 2 :=
    Finset.single_le_sum (f := fun l ↦ ∑ k : Fin 3, G x l k ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

private lemma velGradPairing_smul_right (G H : VelGrad3) (c : ℝ) :
    velGradPairing G (fun i j ↦ c * H i j) = c * velGradPairing G H := by
  simp only [velGradPairing_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma bounded_continuousOn_compact_closure {E : Type*} [NormedAddCommGroup E]
    {U : Set Vec3} (hU : IsCompact (closure U)) {f : Vec3 → E} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hU.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x (subset_closure hx)).trans (le_max_left _ _)⟩

private lemma integrableOn_inner_bounded {B : Set Vec3} (hB : MeasurableSet B)
    {w v : Vec3 → Vec3} (hw : IntegrableOn w B volume) (hv_c : Continuous v)
    (hv_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ B, ‖v x‖ ≤ C) :
    IntegrableOn (fun x ↦ ⟪w x, v x⟫) B volume := by
  obtain ⟨C, _, hC⟩ := hv_bd
  have hm : AEStronglyMeasurable (fun x ↦ ⟪w x, v x⟫) (volume.restrict B) :=
    hw.aestronglyMeasurable.inner hv_c.aestronglyMeasurable
  refine (hw.norm.const_mul C).mono' hm ?_
  filter_upwards [ae_restrict_mem hB] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (w x) (v x)).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))

private lemma abs_velGradPairing_le (G H : VelGrad3) :
    |velGradPairing G H| ≤
      Real.sqrt (velGradNormSq G) * Real.sqrt (velGradNormSq H) := by
  have hsq : |velGradPairing G H| ^ 2 ≤ velGradNormSq G * velGradNormSq H := by
    rw [sq_abs, velGradPairing_apply, velGradNormSq_apply, velGradNormSq_apply]
    have h1 : (∑ i : Fin 3, ∑ j : Fin 3, G i j * H i j) =
        ∑ p : Fin 3 × Fin 3, G p.1 p.2 * H p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 ↦ G p.1 p.2 * H p.1 p.2)).symm
    have h2 : (∑ i : Fin 3, ∑ j : Fin 3, G i j ^ 2) =
        ∑ p : Fin 3 × Fin 3, G p.1 p.2 ^ 2 :=
      (Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 ↦ G p.1 p.2 ^ 2)).symm
    have h3 : (∑ i : Fin 3, ∑ j : Fin 3, H i j ^ 2) =
        ∑ p : Fin 3 × Fin 3, H p.1 p.2 ^ 2 :=
      (Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 ↦ H p.1 p.2 ^ 2)).symm
    rw [h1, h2, h3]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin 3 × Fin 3 ↦ G p.1 p.2) (fun p : Fin 3 × Fin 3 ↦ H p.1 p.2)
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (velGradNormSq_nonneg _), Real.sq_sqrt (velGradNormSq_nonneg _)]
  exact hsq

private lemma abs_convPairing_le (v : Vec3) (H : VelGrad3) :
    |convPairing v H| ≤ ‖v‖ ^ 2 * Real.sqrt (velGradNormSq H) := by
  let M : VelGrad3 := fun i j ↦ v i * v j
  have hM : velGradNormSq M = ‖v‖ ^ 4 := by
    rw [velGradNormSq_apply]
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3, (v i * v j) ^ 2) =
        (∑ i : Fin 3, v i ^ 2) * (∑ j : Fin 3, v j ^ 2) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    change (∑ i : Fin 3, ∑ j : Fin 3, (v i * v j) ^ 2) = ‖v‖ ^ 4
    rw [hsum]
    have hn : ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [← hn]; ring
  have hcp : convPairing v H = velGradPairing M H := by
    rw [convPairing_apply, velGradPairing_apply]
  rw [hcp]
  calc |velGradPairing M H|
      ≤ Real.sqrt (velGradNormSq M) * Real.sqrt (velGradNormSq H) := abs_velGradPairing_le M H
    _ = ‖v‖ ^ 2 * Real.sqrt (velGradNormSq H) := by
        rw [hM, show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]

private lemma continuous_velGradNormSq : Continuous (velGradNormSq : VelGrad3 → ℝ) := by
  have heq : (velGradNormSq : VelGrad3 → ℝ) =
      fun H ↦ ∑ i : Fin 3, ∑ j : Fin 3, H i j ^ 2 :=
    funext fun H ↦ velGradNormSq_apply H
  rw [heq]; fun_prop

/-- Global integrability of `x ↦ χ x • w x` from `LocallyIntegrableOn w Ω μ` whenever `χ` is
continuous and compactly supported with `tsupport χ ⊆ Ω`. -/
theorem integrable_smul_of_locallyIntegrableOn {X E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {Ω : Set X} {χ : X → ℝ} {w : X → E}
    (hχ_cont : Continuous χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ Ω)
    (hw : LocallyIntegrableOn w Ω μ) :
    Integrable (fun x ↦ χ x • w x) μ := by
  let K : Set X := tsupport χ
  have hw_K : IntegrableOn w K μ := hw.integrableOn_compact_subset hχ_sub hχ_cs
  obtain ⟨C, hC⟩ := hχ_cs.exists_bound_of_continuousOn hχ_cont.continuousOn
  have hmeas_K : MeasurableSet K := (isClosed_tsupport χ).measurableSet
  have hint_K : IntegrableOn (fun x ↦ χ x • w x) K μ := by
    refine (hw_K.norm.const_mul (max C 0)).mono'
      (hχ_cont.measurable.aestronglyMeasurable.smul hw_K.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hmeas_K] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    have hCx : |χ x| ≤ max C 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hC x hx) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hCx (norm_nonneg _)
  have hEq : (fun x ↦ χ x • w x) = K.indicator (fun x ↦ χ x • w x) := by
    ext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  rw [hEq, integrable_indicator_iff hmeas_K]
  exact hint_K

/-- Global spatial integrability of `localizedVel χ η u (·, t)` from local integrability of
`u (·, t)` on an open set `Ω` containing `tsupport χ`. -/
theorem integrable_localizedVel {Ω : Set Vec3} {χ : Vec3 → ℝ} {η : ℝ → ℝ}
    {u : Spacetime3 → Vec3} {t : ℝ}
    (hχ_cont : Continuous χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ Ω)
    (hloc : LocallyIntegrableOn (fun x ↦ u (x, t)) Ω volume) :
    Integrable (fun x ↦ localizedVel χ η u (x, t)) volume := by
  have heq : (fun x ↦ localizedVel χ η u (x, t)) =
      fun x ↦ η t • (χ x • u (x, t)) := by
    ext x; simp [localizedVel, smul_smul]
  rw [heq]
  exact (integrable_smul_of_locallyIntegrableOn hχ_cont hχ_cs hχ_sub hloc).smul (η t)

private lemma gradient_const_mul {f : Vec3 → ℝ} (c : ℝ) (hf : Differentiable ℝ f) (x : Vec3) :
    ∇ (fun y ↦ c * f y) x = c • ∇ f x := by
  ext j
  rw [gradient_apply_eq_fderiv, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv]
  have hd : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f x) x :=
    (hf x).hasFDerivAt.const_mul c
  rw [hd.fderiv]; rfl

private lemma spatialDiv_const_smul {v : Vec3 → Vec3} (c : ℝ) (hv : Differentiable ℝ v)
    (x : Vec3) :
    spatialDiv (fun y ↦ c • v y) x = c * spatialDiv v x := by
  rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    ((proj i : Vec3 →L[ℝ] ℝ).differentiableAt).comp x (hv x)
  have hd : HasFDerivAt (fun y ↦ (c • v y) i) (c • fderiv ℝ (fun y ↦ v y i) x) x := by
    simpa [PiLp.smul_apply, smul_eq_mul] using hvi.hasFDerivAt.const_mul c
  rw [hd.fderiv]; simp

private lemma exists_isOpen_superset_isCompact_closure {K Ω : Set Vec3}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ U : Set Vec3, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ Ω ∧ IsCompact (closure U) := by
  classical
  have hball : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ Ω := fun x hx ↦ by
    obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds (hKΩ hx))
    exact ⟨R / 2, half_pos hR, (closedBall_subset_ball (half_lt_self hR)).trans hsub⟩
  let r : Vec3 → ℝ := fun x ↦ if hx : x ∈ K then (hball x hx).choose else 1
  have hr_pos : ∀ x, 0 < r x := fun x ↦ by
    by_cases hx : x ∈ K
    · simp only [r, hx, ↓reduceDIte]; exact (hball x hx).choose_spec.1
    · simp only [r, hx, ↓reduceDIte]; exact zero_lt_one
  have hr_sub : ∀ x ∈ K, closedBall x (r x) ⊆ Ω := fun x hx ↦ by
    simp only [r, hx, ↓reduceDIte]; exact (hball x hx).choose_spec.2
  obtain ⟨s, hs_sub, hs_fin, hcov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball (x := x) (ε := r x))
    fun x hx ↦ mem_biUnion hx (mem_ball_self (hr_pos x))
  let U : Set Vec3 := ⋃ x ∈ s, ball x (r x)
  let C : Set Vec3 := ⋃ x ∈ s, closedBall x (r x)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hC_cpt : IsCompact C := hs_fin.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
  have hUC : U ⊆ C := iUnion₂_mono fun _ _ ↦ ball_subset_closedBall
  have hclC : closure U ⊆ C := closure_minimal hUC hC_cpt.isClosed
  have hCΩ : C ⊆ Ω := iUnion₂_subset fun x hx ↦ hr_sub x (hs_sub hx)
  exact ⟨U, hU_open, hcov, hclC.trans hCΩ, hC_cpt.of_isClosed_subset isClosed_closure hclC⟩

private lemma continuousOn_heatKernel_convolution_lt {t : ℝ} (ht : t ≤ 0)
    {φ : Vec3 → Vec3} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    ContinuousOn
      (fun z : Spacetime3 ↦ (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1)
      {z : Spacetime3 | z.2 < t} := by
  intro z₀ hz₀
  let ε₀ : ℝ := (t - z₀.2) / 3
  have hε₀ : 0 < ε₀ := div_pos (sub_pos.mpr hz₀) (by norm_num)
  let V : Set Spacetime3 := {z : Spacetime3 | z.2 < t - 2 * ε₀}
  have hV_open : IsOpen V := isOpen_lt continuous_snd continuous_const
  have hz₀_V : z₀ ∈ V := by
    have hz₀_lt : z₀.2 < t := hz₀
    change z₀.2 < t - 2 * ε₀
    dsimp [ε₀]; linarith
  have hcd : Continuous (backHeatTest t ε₀ hε₀ φ) :=
    (contDiff_backHeatTest hε₀ ht hφ_cont hφ_cs).continuous
  have hev : backHeatTest t ε₀ hε₀ φ =ᶠ[𝓝 z₀]
      fun z : Spacetime3 ↦ (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1 := by
    refine Filter.mem_of_superset (hV_open.mem_nhds hz₀_V) fun z hz ↦ ?_
    have hz_lt : z.2 < t := lt_of_lt_of_le hz (by linarith)
    have hρ : timeCutoff t ε₀ hε₀ z.2 = 1 := timeCutoff_eq_one_of_le hε₀ ht hz.le
    simp [backHeatTest_def, hz_lt, hρ]
  exact (hcd.continuousAt.congr hev).continuousWithinAt

/-! ### Exact backward heat identity for `localizedVel` and `localizedHeatForcing` -/

/-- Exact regularized backward heat identity obtained by testing the distributional Navier–Stokes
momentum equation on $\Omega \times (t_0, t)$ with
$\psi_\varepsilon(x, s) = \eta(s)\,\chi(x)\,\Phi_\varepsilon(x, s)$. -/
theorem cutoff_backHeat_identity {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {t₀ t ε : ℝ} (ht : t ≤ 0) (hε : 0 < ε)
    {χ : Vec3 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ Ω)
    {η : ℝ → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ioi t₀)
    {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ}
    {P : Spacetime3 → Vec3}
    (hmom : IsDistributionalMomentumOn Ω t₀ t u G π)
    (hslice : ∀ᵐ s ∂volume.restrict (Ioo t₀ t),
      IsDistributionalDivFreeOn Ω (fun x ↦ u (x, s)) ∧
      LocallyIntegrableOn (fun x ↦ ‖u (x, s)‖ ^ 2) Ω volume ∧
      HasWeakVelGradOn Ω (fun x ↦ u (x, s)) (fun x ↦ G (x, s)) ∧
      LocallyIntegrableOn (fun x ↦ velGradNormSq (G (x, s))) Ω volume ∧
      LocallyIntegrableOn (fun x ↦ π (x, s)) Ω volume ∧
      LocallyIntegrableOn (fun x ↦ P (x, s)) Ω volume ∧
      ∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ω →
        ∫ x in Ω, π (x, s) • ∇ θ x = -∫ x in Ω, θ x • P (x, s))
    (hF_int : IntegrableOn (localizedHeatForcing χ η u G P) (Ω ×ˢ Ioo t₀ t) volume)
    {φ : Vec3 → Vec3} (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    IntegrableOn (fun s ↦ timeBumpNormed t ε hε s *
      ∫ x, ⟪localizedVel χ η u (x, s),
        (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫)
      (Ioo t₀ t) volume ∧
    (∫ s in Ioo t₀ t, timeBumpNormed t ε hε s *
      ∫ x, ⟪localizedVel χ η u (x, s),
        (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) =
      ∫ s in Ioo t₀ t, timeCutoff t ε hε s *
        ∫ x, ⟪localizedHeatForcing χ η u G P (x, s),
          (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫ := by
  obtain ⟨U, hU_open, hχ_subU, hclU_sub, hclU_cpt⟩ :=
    exists_isOpen_superset_isCompact_closure hχ_cs hΩ hχ_sub
  have hU_sub : U ⊆ Ω := subset_closure.trans hclU_sub
  have hU_m : MeasurableSet U := hU_open.measurableSet
  have hU_fin : volume U ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hclU_cpt.measure_lt_top).ne
  let I : Set ℝ := Ioo t₀ t
  let Φ : Spacetime3 → Vec3 := backHeatTest t ε hε φ
  let ψ : Spacetime3 → Vec3 := fun z ↦ (η z.2 * χ z.1) • Φ z
  let F : Spacetime3 → Vec3 := localizedHeatForcing χ η u G P
  let w : Spacetime3 → Vec3 := localizedVel χ η u
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    ((hη_cd.comp contDiff_snd).mul (hχ_cd.comp contDiff_fst)).smul
      (contDiff_backHeatTest hε ht hφ.continuous hφ_cs)
  have hψ_tsupp : tsupport ψ ⊆ tsupport χ ×ˢ (tsupport η ∩ Iic (t - ε)) := by
    refine closure_minimal (fun z hz ↦ ?_)
      ((isClosed_tsupport χ).prod ((isClosed_tsupport η).inter isClosed_Iic))
    refine ⟨?_, ?_, ?_⟩
    · by_contra hx
      exact hz (by simp [ψ, image_eq_zero_of_notMem_tsupport hx])
    · by_contra hs
      exact hz (by simp [ψ, image_eq_zero_of_notMem_tsupport hs])
    · by_contra hs
      simp only [mem_Iic, not_le] at hs
      exact hz (by simp [ψ, Φ, backHeatTest_eq_zero_of_ge hε ht φ hs.le])
  have hψ_cs : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset (hχ_cs.prod hη_cs) (isClosed_tsupport _)
      (hψ_tsupp.trans (Set.prod_mono Subset.rfl inter_subset_left))
  have hψ_sub_UI : tsupport ψ ⊆ U ×ˢ I := by
    refine hψ_tsupp.trans (Set.prod_mono hχ_subU fun s hs ↦ ?_)
    exact ⟨hη_sub hs.1, lt_of_le_of_lt hs.2 (by linarith)⟩
  have hψ_subΩ : tsupport ψ ⊆ Ω ×ˢ I := hψ_sub_UI.trans (Set.prod_mono hU_sub Subset.rfl)
  obtain ⟨htot_intΩ, htot_eqΩ⟩ := hmom ψ hψ_cd hψ_cs hψ_subΩ
  let total : Spacetime3 → ℝ := fun z ↦
    -⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z) -
      convPairing (u z) (spatialVelGrad ψ z) - π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1
  have htot_eq_UI : ∫ z in U ×ˢ I, total z = 0 := by
    have hEq : ∫ z in U ×ˢ I, total z = ∫ z in Ω ×ˢ I, total z := by
      symm
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (hΩ.measurableSet.prod measurableSet_Ioo) (Set.prod_mono hU_sub Subset.rfl) fun z hz ↦ ?_
      have hnot : z ∉ tsupport ψ := fun hm ↦ hz.2 (hψ_sub_UI hm)
      have hev : ψ =ᶠ[𝓝 z] 0 :=
        Filter.mem_of_superset ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)
          fun q hq ↦ image_eq_zero_of_notMem_tsupport hq
      have hdt0 : timeDerivSpacetime ψ z = 0 := by
        rw [timeDerivSpacetime_apply]
        have hev_t : (fun s ↦ ψ (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
          hev.comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt)
        rw [hev_t.deriv_eq]; simp
      have hgrad0 : spatialVelGrad ψ z = 0 := by
        ext i j; rw [spatialVelGrad_apply]
        have hev_x : (fun x ↦ ψ (x, z.2) i) =ᶠ[𝓝 z.1] 0 :=
          (hev.comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt)).mono
            fun x hx ↦ by change ψ (x, z.2) = 0 at hx; simp [hx]
        have hfd : fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1 = 0 := by rw [hev_x.fderiv_eq]; simp
        rw [gradient_apply_eq_fderiv, hfd]; simp
      have hdiv0 : spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = 0 := by
        rw [spatialDiv_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hev_x : (fun x ↦ ψ (x, z.2) i) =ᶠ[𝓝 z.1] 0 :=
          (hev.comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt)).mono
            fun x hx ↦ by change ψ (x, z.2) = 0 at hx; simp [hx]
        have hfd : fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1 = 0 := by rw [hev_x.fderiv_eq]; simp
        change fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1 (single i 1) = 0
        rw [hfd]; simp
      change -⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z) -
        convPairing (u z) (spatialVelGrad ψ z) - π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = 0
      rw [hdt0, hgrad0, hdiv0]
      simp [velGradPairing_apply, convPairing_apply]
    exact hEq.trans htot_eqΩ
  have hprod_UI : (volume : Measure Spacetime3).restrict (U ×ˢ I) =
      (volume.restrict U).prod (volume.restrict I) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have htot_prod : Integrable total ((volume.restrict U).prod (volume.restrict I)) := by
    rw [← hprod_UI]
    exact htot_intΩ.mono_set (Set.prod_mono hU_sub Subset.rfl)
  have htot_fub_int : IntegrableOn (fun s ↦ ∫ x in U, total (x, s)) I volume :=
    htot_prod.integral_prod_right
  have htot_fub_zero : ∫ s in I, ∫ x in U, total (x, s) = 0 := by
    rw [← integral_prod_symm total htot_prod, ← hprod_UI]
    exact htot_eq_UI
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_backHeatTest hε ht hφ.continuous hφ_cs
  have hslice_eq : ∀ᵐ s ∂volume.restrict I,
      (∫ x in U, total (x, s)) =
        timeBumpNormed t ε hε s *
          (∫ x, ⟪w (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) -
        timeCutoff t ε hε s *
          (∫ x, ⟪F (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hslice] with
      s hs ⟨hdiv, hu_sq_loc, hwg, hG_sq_loc, hπ_loc, hP_loc, hPibp⟩
    have hst : s < t := hs.2
    have hu_i : IntegrableOn (fun x ↦ u (x, s)) U volume :=
      (hwg.1.integrableOn_compact_subset hclU_sub hclU_cpt).mono_set subset_closure
    have hu_sq_i : IntegrableOn (fun x ↦ ‖u (x, s)‖ ^ 2) U volume :=
      (hu_sq_loc.integrableOn_compact_subset hclU_sub hclU_cpt).mono_set subset_closure
    have hu2_U : MemLp (fun x ↦ u (x, s)) 2 (volume.restrict U) :=
      (memLp_norm_iff hu_i.aestronglyMeasurable).mp
        ((memLp_two_iff_integrable_sq hu_i.norm.aestronglyMeasurable).mpr
          (hu_sq_i.congr_fun (fun _ _ ↦ by simp) hU_m))
    have hGij_int : ∀ i j, IntegrableOn (fun x ↦ G (x, s) i j) U volume := fun i j ↦
      ((hwg.2.1 i j).integrableOn_compact_subset hclU_sub hclU_cpt).mono_set subset_closure
    have hGm : AEStronglyMeasurable (fun x ↦ G (x, s)) (volume.restrict U) :=
      aestronglyMeasurable_iff_aemeasurable.mpr
        (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦
          (hGij_int i j).aestronglyMeasurable.aemeasurable)
    have hGi : IntegrableOn (fun x ↦ velGradNormSq (G (x, s))) U volume :=
      (hG_sq_loc.integrableOn_compact_subset hclU_sub hclU_cpt).mono_set subset_closure
    have hG_norm_i : IntegrableOn (fun x ↦ Real.sqrt (velGradNormSq (G (x, s)))) U volume := by
      have hm : AEStronglyMeasurable (fun x ↦ Real.sqrt (velGradNormSq (G (x, s))))
          (volume.restrict U) :=
        (Real.continuous_sqrt.comp continuous_velGradNormSq).comp_aestronglyMeasurable hGm
      refine ((integrableOn_const hU_fin :
          IntegrableOn (fun _ : Vec3 ↦ (1 : ℝ)) U volume).add hGi).mono' hm
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [Real.sq_sqrt (velGradNormSq_nonneg (G (x, s))),
        sq_nonneg (Real.sqrt (velGradNormSq (G (x, s))) - 1)]
    have hπ_i : IntegrableOn (fun x ↦ π (x, s)) U volume :=
      (hπ_loc.integrableOn_compact_subset hclU_sub hclU_cpt).mono_set subset_closure
    have hP_i : IntegrableOn (fun x ↦ P (x, s)) U volume :=
      (hP_loc.integrableOn_compact_subset hclU_sub hclU_cpt).mono_set subset_closure
    have hπm : AEStronglyMeasurable (fun x ↦ π (x, s)) (volume.restrict U) :=
      hπ_i.aestronglyMeasurable
    have hΦs_cd : ContDiff ℝ ∞ (fun x ↦ Φ (x, s)) :=
      hΦ_cd.comp (contDiff_id.prodMk contDiff_const)
    have hψs_cd : ContDiff ℝ ∞ (fun x ↦ ψ (x, s)) :=
      hψ_cd.comp (contDiff_id.prodMk contDiff_const)
    have hψs_sub_chi : tsupport (fun x ↦ ψ (x, s)) ⊆ tsupport χ := by
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport χ)
      by_contra hnot
      exact hx (by simp [ψ, image_eq_zero_of_notMem_tsupport hnot])
    have hψs_cs : HasCompactSupport (fun x ↦ ψ (x, s)) :=
      IsCompact.of_isClosed_subset hχ_cs (isClosed_tsupport _) hψs_sub_chi
    have hψs_sub : tsupport (fun x ↦ ψ (x, s)) ⊆ U := hψs_sub_chi.trans hχ_subU
    have hPibp_U : ∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ U →
        ∫ x in U, π (x, s) • ∇ θ x = -∫ x in U, θ x • P (x, s) := fun θ hθ hθ_cs hθ_sub ↦ by
      have hL : ∫ x in U, π (x, s) • ∇ θ x = ∫ x in Ω, π (x, s) • ∇ θ x := by
        symm
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hU_sub
          fun x hx ↦ ?_
        have hx0 : ∇ θ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx.2 (hθ_sub (tsupport_gradient_subset θ hm))
        simp [hx0]
      have hR : ∫ x in U, θ x • P (x, s) = ∫ x in Ω, θ x • P (x, s) := by
        symm
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hU_sub
          fun x hx ↦ ?_
        have hx0 : θ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx.2 (hθ_sub hm)
        simp [hx0]
      rw [hL, hR]
      exact hPibp θ hθ hθ_cs (hθ_sub.trans hU_sub)
    -- Product rule for `∂_s ψ(x, s)`.
    have hdt_eq : ∀ x, timeDerivSpacetime ψ (x, s) =
        (deriv η s * χ x) • Φ (x, s) + (η s * χ x) • timeDerivSpacetime Φ (x, s) := by
      intro x
      rw [timeDerivSpacetime_apply, timeDerivSpacetime_apply]
      have h1 : HasDerivAt (fun r ↦ η r * χ x) (deriv η s * χ x) s :=
        ((hη_cd.differentiable (by simp) s).hasDerivAt).mul_const _
      have h2 : HasDerivAt (fun r ↦ Φ (x, r)) (deriv (fun r ↦ Φ (x, r)) s) s :=
        ((hΦ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s).hasDerivAt
      have hd := (h1.smul h2).deriv
      change deriv (fun r ↦ (η r * χ x) • Φ (x, r)) s = _
      rw [add_comm]
      exact hd
    have hdtΦ_c : Continuous (fun x ↦ timeDerivSpacetime Φ (x, s)) := by
      have hcd : ContDiff ℝ ∞ (fun z : Spacetime3 ↦ timeDerivSpacetime Φ z) := by
        have heq : (fun z : Spacetime3 ↦ timeDerivSpacetime Φ z) =
            fun z ↦ fderiv ℝ Φ z (0, 1) := by
          funext z; rw [timeDerivSpacetime_apply]
          have hd : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
            (hΦ_cd.differentiable (by simp) z).hasFDerivAt
          have hc : HasDerivAt (fun r ↦ (z.1, r)) (0, 1) z.2 :=
            (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
          exact (hd.comp_hasDerivAt z.2 hc).deriv
        rw [heq]
        exact (hΦ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact hcd.continuous.comp (continuous_id.prodMk continuous_const)
    have hΔΦ_c : Continuous (fun x ↦ Δ (fun y ↦ Φ (y, s)) x) :=
      (hΦs_cd.of_le (by simp)).continuous_laplacian
    have hgradψ_c : Continuous (fun x ↦ spatialVelGrad ψ (x, s)) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      have heq : (fun x ↦ spatialVelGrad ψ (x, s) i j) =
          fun x ↦ ∇ (fun y ↦ ψ (y, s) i) x j := funext fun x ↦ spatialVelGrad_apply ψ (x, s) i j
      rw [heq]
      exact (contDiff_gradient_coord ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hψs_cd) j).continuous
    have hdivψ_c : Continuous (fun x ↦ spatialDiv (fun y ↦ ψ (y, s)) x) := by
      have heq : (fun x ↦ spatialDiv (fun y ↦ ψ (y, s)) x) =
          fun x ↦ ∑ i : Fin 3, ∇ (fun y ↦ ψ (y, s) i) x i := by
        ext x; rw [spatialDiv_apply]
        refine Finset.sum_congr rfl fun i _ ↦ (gradient_apply_eq_fderiv _ x i).symm
      rw [heq]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        (contDiff_gradient_coord ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hψs_cd) i).continuous
    have hT1_i : IntegrableOn (fun x ↦ -⟪u (x, s), timeDerivSpacetime ψ (x, s)⟫) U volume := by
      have hdtψ_c : Continuous (fun x ↦ timeDerivSpacetime ψ (x, s)) := by
        have heq : (fun x ↦ timeDerivSpacetime ψ (x, s)) =
            fun x ↦ (deriv η s * χ x) • Φ (x, s) +
              (η s * χ x) • timeDerivSpacetime Φ (x, s) :=
          funext hdt_eq
        rw [heq]
        exact ((continuous_const.mul hχ_cd.continuous).smul hΦs_cd.continuous).add
          ((continuous_const.mul hχ_cd.continuous).smul hdtΦ_c)
      exact (integrableOn_inner_bounded hU_m hu_i hdtψ_c
        (bounded_continuousOn_compact_closure hclU_cpt hdtψ_c)).neg
    have hT2_i : IntegrableOn (fun x ↦ velGradPairing (G (x, s)) (spatialVelGrad ψ (x, s)))
        U volume := by
      obtain ⟨C, _, hC⟩ := bounded_continuousOn_compact_closure hclU_cpt
        (Real.continuous_sqrt.comp (continuous_velGradNormSq.comp hgradψ_c))
      have hm : AEStronglyMeasurable
          (fun x ↦ velGradPairing (G (x, s)) (spatialVelGrad ψ (x, s))) (volume.restrict U) :=
        Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
            (aestronglyMeasurable_velGrad_entry hGm i j).mul
              (continuous_velGrad_entry hgradψ_c i j).aestronglyMeasurable
      refine (hG_norm_i.const_mul C).mono' hm ?_
      filter_upwards [ae_restrict_mem hU_m] with x hx
      rw [Real.norm_eq_abs]
      refine (abs_velGradPairing_le _ _).trans ?_
      rw [mul_comm]
      have hle := hC x hx
      dsimp only [Function.comp_apply] at hle
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hle
      exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
    have hT3_i : IntegrableOn (fun x ↦ convPairing (u (x, s)) (spatialVelGrad ψ (x, s)))
        U volume := by
      obtain ⟨C, _, hC⟩ := bounded_continuousOn_compact_closure hclU_cpt
        (Real.continuous_sqrt.comp (continuous_velGradNormSq.comp hgradψ_c))
      have hm : AEStronglyMeasurable
          (fun x ↦ convPairing (u (x, s)) (spatialVelGrad ψ (x, s))) (volume.restrict U) :=
        Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
            ((((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
              hu2_U.aestronglyMeasurable).mul
              ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
                hu2_U.aestronglyMeasurable)).mul
              (continuous_velGrad_entry hgradψ_c i j).aestronglyMeasurable)
      refine (hu_sq_i.const_mul C).mono' hm ?_
      filter_upwards [ae_restrict_mem hU_m] with x hx
      rw [Real.norm_eq_abs]
      refine (abs_convPairing_le _ _).trans ?_
      rw [mul_comm]
      have hle := hC x hx
      dsimp only [Function.comp_apply] at hle
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hle
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hT4_i : IntegrableOn (fun x ↦ π (x, s) * spatialDiv (fun y ↦ ψ (y, s)) x) U volume := by
      obtain ⟨C, _, hC⟩ := bounded_continuousOn_compact_closure hclU_cpt hdivψ_c
      have hm : AEStronglyMeasurable (fun x ↦ π (x, s) * spatialDiv (fun y ↦ ψ (y, s)) x)
          (volume.restrict U) :=
        hπm.mul hdivψ_c.aestronglyMeasurable
      refine (hπ_i.norm.const_mul C).mono' hm ?_
      filter_upwards [ae_restrict_mem hU_m] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
    have hsplit_tot : (∫ x in U, total (x, s)) =
        (∫ x in U, -⟪u (x, s), timeDerivSpacetime ψ (x, s)⟫) +
        (∫ x in U, velGradPairing (G (x, s)) (spatialVelGrad ψ (x, s))) -
        (∫ x in U, convPairing (u (x, s)) (spatialVelGrad ψ (x, s))) -
        (∫ x in U, π (x, s) * spatialDiv (fun y ↦ ψ (y, s)) x) := by
      let f₁ : Vec3 → ℝ := fun x ↦ -⟪u (x, s), timeDerivSpacetime ψ (x, s)⟫
      let f₂ : Vec3 → ℝ := fun x ↦ velGradPairing (G (x, s)) (spatialVelGrad ψ (x, s))
      let f₃ : Vec3 → ℝ := fun x ↦ convPairing (u (x, s)) (spatialVelGrad ψ (x, s))
      let f₄ : Vec3 → ℝ := fun x ↦ π (x, s) * spatialDiv (fun y ↦ ψ (y, s)) x
      have hf12 : IntegrableOn (fun x ↦ f₁ x + f₂ x) U volume := hT1_i.add hT2_i
      have hf123 : IntegrableOn (fun x ↦ f₁ x + f₂ x - f₃ x) U volume := hf12.sub hT3_i
      change ∫ x in U, (f₁ x + f₂ x - f₃ x - f₄ x) =
        (∫ x in U, f₁ x) + (∫ x in U, f₂ x) - (∫ x in U, f₃ x) - (∫ x in U, f₄ x)
      rw [integral_sub hf123 hT4_i, integral_sub hf12 hT3_i, integral_add hT1_i hT2_i]
    have hκη_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ‖η s * χ x‖ ≤ C :=
      bounded_continuousOn_compact_closure hclU_cpt (continuous_const.mul hχ_cd.continuous)
    have hw_i : IntegrableOn (fun x ↦ w (x, s)) U volume := by
      obtain ⟨C, _, hC⟩ := hκη_bd
      change IntegrableOn (fun x ↦ (η s * χ x) • u (x, s)) U volume
      refine integrableOn_smul_bdd (M := C) hu_i
        (continuous_const.mul hχ_cd.continuous).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hU_m] with x hx; exact hC x hx
    have h1_a : IntegrableOn (fun x ↦
        ⟪(deriv η s * χ x) • u (x, s), Φ (x, s)⟫) U volume := by
      have hw1 : IntegrableOn (fun x ↦ (deriv η s * χ x) • u (x, s)) U volume := by
        obtain ⟨C, _, hC⟩ := bounded_continuousOn_compact_closure hclU_cpt
          (continuous_const.mul hχ_cd.continuous)
        refine integrableOn_smul_bdd (M := C) hu_i
          (continuous_const.mul hχ_cd.continuous).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hU_m] with x hx; exact hC x hx
      exact integrableOn_inner_bounded hU_m hw1 hΦs_cd.continuous
        (bounded_continuousOn_compact_closure hclU_cpt hΦs_cd.continuous)
    have h1_b : IntegrableOn (fun x ↦ ⟪w (x, s), timeDerivSpacetime Φ (x, s)⟫) U volume :=
      integrableOn_inner_bounded hU_m hw_i hdtΦ_c
        (bounded_continuousOn_compact_closure hclU_cpt hdtΦ_c)
    have hT1_eq : (∫ x in U, -⟪u (x, s), timeDerivSpacetime ψ (x, s)⟫) =
        -(∫ x in U, ⟪(deriv η s * χ x) • u (x, s), Φ (x, s)⟫) -
        (∫ x in U, ⟪w (x, s), timeDerivSpacetime Φ (x, s)⟫) := by
      have hpt : (fun x ↦ -⟪u (x, s), timeDerivSpacetime ψ (x, s)⟫) =
          fun x ↦ -(⟪(deriv η s * χ x) • u (x, s), Φ (x, s)⟫) -
            ⟪w (x, s), timeDerivSpacetime Φ (x, s)⟫ := by
        ext x
        rw [hdt_eq x, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        dsimp only [w]; rw [localizedVel_def]; simp only [real_inner_smul_left]; ring
      have h1_a_neg : IntegrableOn
          (fun x ↦ -⟪(deriv η s * χ x) • u (x, s), Φ (x, s)⟫) U volume := h1_a.neg
      rw [hpt, integral_sub h1_a_neg h1_b, integral_neg]
    have hT2_eq : (∫ x in U, velGradPairing (G (x, s)) (spatialVelGrad ψ (x, s))) =
        (∫ x in U, ⟪(2 * η s) • velGradMul (G (x, s)) (∇ χ x), Φ (x, s)⟫) +
        (∫ x in U, ⟪(η s * Δ χ x) • u (x, s), Φ (x, s)⟫) -
        (∫ x in U, ⟪w (x, s), Δ (fun y ↦ Φ (y, s)) x⟫) := by
      have hvg : (fun x ↦ velGradPairing (G (x, s)) (spatialVelGrad ψ (x, s))) =
          fun x ↦ η s * velGradPairing (G (x, s)) (fun i j ↦ ∇ (fun y ↦ χ y * Φ (y, s) i) x j) := by
        ext x
        rw [← velGradPairing_smul_right]
        congr 1
        ext i j
        rw [spatialVelGrad_apply]
        have hf : (fun y ↦ ψ (y, s) i) = fun y ↦ η s * (χ y * Φ (y, s) i) := by
          ext y; dsimp only [ψ]; simp [PiLp.smul_apply, smul_eq_mul, mul_assoc]
        have hd : Differentiable ℝ (fun y ↦ χ y * Φ (y, s) i) :=
          (hχ_cd.mul ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hΦs_cd)).differentiable (by simp)
        rw [hf, gradient_const_mul (η s) hd x]
        simp [PiLp.smul_apply, smul_eq_mul]
      rw [hvg, integral_const_mul,
        integral_velGradPairing_cutoff_eq hU_open (hwg.mono hU_sub) hχ_cd hχ_cs hχ_subU hΦs_cd]
      have hpull1 : η s * (2 * ∫ x in U, ⟪velGradMul (G (x, s)) (∇ χ x), Φ (x, s)⟫) =
          ∫ x in U, ⟪(2 * η s) • velGradMul (G (x, s)) (∇ χ x), Φ (x, s)⟫ := by
        rw [← mul_assoc, mul_comm (η s) 2, ← integral_const_mul]
        refine setIntegral_congr_fun hU_m fun x _ ↦ ?_
        rw [real_inner_smul_left]
      have hpull2 : η s * (∫ x in U, ⟪(Δ χ x) • u (x, s), Φ (x, s)⟫) =
          ∫ x in U, ⟪(η s * Δ χ x) • u (x, s), Φ (x, s)⟫ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hU_m fun x _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_left, mul_assoc]
      have hpull3 : η s * (∫ x in U, ⟪χ x • u (x, s), Δ (fun y ↦ Φ (y, s)) x⟫) =
          ∫ x in U, ⟪w (x, s), Δ (fun y ↦ Φ (y, s)) x⟫ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hU_m fun x _ ↦ ?_
        dsimp only [w]; rw [localizedVel_def, real_inner_smul_left, real_inner_smul_left, mul_assoc]
      rw [mul_sub, mul_add, hpull1, hpull2, hpull3]
    have hT3_eq : (∫ x in U, convPairing (u (x, s)) (spatialVelGrad ψ (x, s))) =
        -(∫ x in U, ⟪(η s * χ x) • convectiveForce u G (x, s), Φ (x, s)⟫) := by
      have hconv := integral_convPairing_eq_neg_integral_inner_convectiveForce hU_open
        (hdiv.mono hU_sub) (hwg.mono hU_sub) hu2_U
        (fun i j ↦ memLp_coord_of_velGradNormSq_integrable hGm hGi i j)
        hψs_cd hψs_cs hψs_sub
      have hL : (fun x ↦ convPairing (u (x, s)) (spatialVelGrad ψ (x, s))) =
          fun x ↦ convPairing (u (x, s)) (fun i j ↦ ∇ (fun y ↦ ψ (y, s) i) x j) := rfl
      rw [hL, hconv]
      congr 1
      refine setIntegral_congr_fun hU_m fun x _ ↦ ?_
      change ⟪convectiveForce u G (x, s), (η s * χ x) • Φ (x, s)⟫ =
        ⟪(η s * χ x) • convectiveForce u G (x, s), Φ (x, s)⟫
      rw [real_inner_smul_right, real_inner_smul_left]
    have hT4_eq : (∫ x in U, π (x, s) * spatialDiv (fun y ↦ ψ (y, s)) x) =
        -(∫ x in U, ⟪(η s * χ x) • P (x, s), Φ (x, s)⟫) := by
      have hsd : (fun x ↦ π (x, s) * spatialDiv (fun y ↦ ψ (y, s)) x) =
          fun x ↦ η s * (π (x, s) * spatialDiv (fun y ↦ χ y • Φ (y, s)) x) := by
        ext x
        have hfv : (fun y ↦ ψ (y, s)) = fun y ↦ η s • (χ y • Φ (y, s)) := by
          ext y; dsimp only [ψ]; rw [mul_smul]
        have hd : Differentiable ℝ (fun y ↦ χ y • Φ (y, s)) :=
          (hχ_cd.smul hΦs_cd).differentiable (by simp)
        rw [hfv, spatialDiv_const_smul (η s) hd x]
        ring
      rw [hsd, integral_const_mul,
        integral_pressure_mul_spatialDiv_eq hU_open (hπ_i.locallyIntegrableOn)
          (hP_i.locallyIntegrableOn) hPibp_U hχ_cd hχ_cs hχ_subU hΦs_cd,
        mul_neg, ← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun hU_m fun x _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_left, mul_assoc]
    have hT2a_i : IntegrableOn (fun x ↦
        ⟪(2 * η s) • velGradMul (G (x, s)) (∇ χ x), Φ (x, s)⟫) U volume := by
      have hgx_c : Continuous (fun x ↦ ∇ χ x) := by
        have heq : (fun x ↦ ∇ χ x) =
            (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
              (fun x j ↦ ∇ χ x j) := by ext x j; rfl
        rw [heq]
        exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
          (continuous_pi fun j ↦ (contDiff_gradient_coord hχ_cd j).continuous)
      obtain ⟨Cg, _, hCg⟩ := bounded_continuousOn_compact_closure hclU_cpt hgx_c
      have hvel_m : AEStronglyMeasurable
          (fun x ↦ velGradMul (G (x, s)) (∇ χ x)) (volume.restrict U) := by
        have heq : (fun x ↦ velGradMul (G (x, s)) (∇ χ x)) =
            (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
              (fun x i ↦ ∑ j : Fin 3, G (x, s) i j * ∇ χ x j) := by ext x i; rfl
        rw [heq]
        refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous
          |>.comp_aestronglyMeasurable
            (aestronglyMeasurable_iff_aemeasurable.mpr
              (aemeasurable_pi_iff.mpr fun i ↦
                (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
                  (aestronglyMeasurable_velGrad_entry hGm i j).mul
                    ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp hgx_c
                      |>.aestronglyMeasurable)).aemeasurable))
      have hvel_i : IntegrableOn (fun x ↦ (2 * η s) • velGradMul (G (x, s)) (∇ χ x)) U volume := by
        refine (hG_norm_i.const_mul (|2 * η s| * Cg)).mono'
          ((continuous_const_smul (2 * η s)).comp_aestronglyMeasurable hvel_m) ?_
        filter_upwards [ae_restrict_mem hU_m] with x hx
        rw [norm_smul, Real.norm_eq_abs]
        calc |2 * η s| * ‖velGradMul (G (x, s)) (∇ χ x)‖
            ≤ |2 * η s| * (‖∇ χ x‖ * Real.sqrt (velGradNormSq (G (x, s)))) :=
              mul_le_mul_of_nonneg_left (norm_velGradMul_le _ _) (abs_nonneg _)
          _ ≤ |2 * η s| * (Cg * Real.sqrt (velGradNormSq (G (x, s)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hCg x hx) (Real.sqrt_nonneg _)) (abs_nonneg _)
          _ = |2 * η s| * Cg * Real.sqrt (velGradNormSq (G (x, s))) := by ring
      exact integrableOn_inner_bounded hU_m hvel_i hΦs_cd.continuous
        (bounded_continuousOn_compact_closure hclU_cpt hΦs_cd.continuous)
    have hT2b_i : IntegrableOn (fun x ↦ ⟪(η s * Δ χ x) • u (x, s), Φ (x, s)⟫) U volume := by
      have hΔχ_c : Continuous (fun x ↦ Δ χ x) := (hχ_cd.of_le (by simp)).continuous_laplacian
      obtain ⟨Cd, _, hCd⟩ :=
        bounded_continuousOn_compact_closure hclU_cpt (continuous_const.mul hΔχ_c)
      have hw2 : IntegrableOn (fun x ↦ (η s * Δ χ x) • u (x, s)) U volume := by
        refine integrableOn_smul_bdd (M := Cd) hu_i
          (continuous_const.mul hΔχ_c).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hU_m] with x hx; exact hCd x hx
      exact integrableOn_inner_bounded hU_m hw2 hΦs_cd.continuous
        (bounded_continuousOn_compact_closure hclU_cpt hΦs_cd.continuous)
    have hT2c_i : IntegrableOn (fun x ↦ ⟪w (x, s), Δ (fun y ↦ Φ (y, s)) x⟫) U volume :=
      integrableOn_inner_bounded hU_m hw_i hΔΦ_c
        (bounded_continuousOn_compact_closure hclU_cpt hΔΦ_c)
    have hT3a_i : IntegrableOn (fun x ↦
        ⟪(η s * χ x) • convectiveForce u G (x, s), Φ (x, s)⟫) U volume := by
      have hbm : AEStronglyMeasurable (fun x ↦ convectiveForce u G (x, s)) (volume.restrict U) := by
        have heq : (fun x ↦ convectiveForce u G (x, s)) =
            (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
              (fun x i ↦ ∑ j : Fin 3, u (x, s) j * G (x, s) i j) := by ext x i; rfl
        rw [heq]
        refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous
          |>.comp_aestronglyMeasurable
            (aestronglyMeasurable_iff_aemeasurable.mpr
              (aemeasurable_pi_iff.mpr fun i ↦
                (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
                  (((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
                    hu2_U.aestronglyMeasurable).mul
                    (aestronglyMeasurable_velGrad_entry hGm i j))).aemeasurable))
      have hbi : IntegrableOn (fun x ↦ convectiveForce u G (x, s)) U volume := by
        refine ((hu_sq_i.add hGi).mono' hbm (Eventually.of_forall fun x ↦ ?_))
        have hle := norm_convectiveForce_le u G (x, s)
        have hsq : ‖u (x, s)‖ * Real.sqrt (velGradNormSq (G (x, s))) ≤
            ‖u (x, s)‖ ^ 2 + velGradNormSq (G (x, s)) := by
          have h1 : 0 ≤ (‖u (x, s)‖ - Real.sqrt (velGradNormSq (G (x, s)))) ^ 2 := sq_nonneg _
          have h2 : Real.sqrt (velGradNormSq (G (x, s))) ^ 2 = velGradNormSq (G (x, s)) :=
            Real.sq_sqrt (velGradNormSq_nonneg _)
          nlinarith [sq_nonneg ‖u (x, s)‖, velGradNormSq_nonneg (G (x, s))]
        exact hle.trans hsq
      obtain ⟨C, _, hC⟩ := hκη_bd
      have hbi_w : IntegrableOn (fun x ↦ (η s * χ x) • convectiveForce u G (x, s)) U volume := by
        refine integrableOn_smul_bdd (M := C) hbi
          (continuous_const.mul hχ_cd.continuous).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hU_m] with x hx; exact hC x hx
      exact integrableOn_inner_bounded hU_m hbi_w hΦs_cd.continuous
        (bounded_continuousOn_compact_closure hclU_cpt hΦs_cd.continuous)
    have hT4a_i : IntegrableOn (fun x ↦ ⟪(η s * χ x) • P (x, s), Φ (x, s)⟫) U volume := by
      obtain ⟨C, _, hC⟩ := hκη_bd
      have hPw : IntegrableOn (fun x ↦ (η s * χ x) • P (x, s)) U volume := by
        refine integrableOn_smul_bdd (M := C) hP_i
          (continuous_const.mul hχ_cd.continuous).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hU_m] with x hx; exact hC x hx
      exact integrableOn_inner_bounded hU_m hPw hΦs_cd.continuous
        (bounded_continuousOn_compact_closure hclU_cpt hΦs_cd.continuous)
    have hF_comb :
        -(∫ x in U, ⟪(deriv η s * χ x) • u (x, s), Φ (x, s)⟫) +
          (∫ x in U, ⟪(2 * η s) • velGradMul (G (x, s)) (∇ χ x), Φ (x, s)⟫) +
          (∫ x in U, ⟪(η s * Δ χ x) • u (x, s), Φ (x, s)⟫) +
          (∫ x in U, ⟪(η s * χ x) • convectiveForce u G (x, s), Φ (x, s)⟫) +
          (∫ x in U, ⟪(η s * χ x) • P (x, s), Φ (x, s)⟫) =
        -(∫ x in U, ⟪F (x, s), Φ (x, s)⟫) := by
      let g₁ : Vec3 → ℝ := fun x ↦ -⟪(deriv η s * χ x) • u (x, s), Φ (x, s)⟫
      let g₂ : Vec3 → ℝ := fun x ↦ ⟪(2 * η s) • velGradMul (G (x, s)) (∇ χ x), Φ (x, s)⟫
      let g₃ : Vec3 → ℝ := fun x ↦ ⟪(η s * Δ χ x) • u (x, s), Φ (x, s)⟫
      let g₄ : Vec3 → ℝ := fun x ↦ ⟪(η s * χ x) • convectiveForce u G (x, s), Φ (x, s)⟫
      let g₅ : Vec3 → ℝ := fun x ↦ ⟪(η s * χ x) • P (x, s), Φ (x, s)⟫
      have hg1 : IntegrableOn g₁ U volume := h1_a.neg
      have hg12 : IntegrableOn (fun x ↦ g₁ x + g₂ x) U volume := hg1.add hT2a_i
      have hg123 : IntegrableOn (fun x ↦ g₁ x + g₂ x + g₃ x) U volume := hg12.add hT2b_i
      have hg1234 : IntegrableOn (fun x ↦ g₁ x + g₂ x + g₃ x + g₄ x) U volume :=
        hg123.add hT3a_i
      rw [← integral_neg]
      change (∫ x in U, g₁ x) + (∫ x in U, g₂ x) + (∫ x in U, g₃ x) +
        (∫ x in U, g₄ x) + (∫ x in U, g₅ x) = -(∫ x in U, ⟪F (x, s), Φ (x, s)⟫)
      rw [← integral_add hg1 hT2a_i, ← integral_add hg12 hT2b_i, ← integral_add hg123 hT3a_i,
        ← integral_add hg1234 hT4a_i, ← integral_neg]
      refine setIntegral_congr_fun hU_m fun x _ ↦ ?_
      dsimp only [g₁, g₂, g₃, g₄, g₅, F]; rw [localizedHeatForcing_def]
      simp only [inner_sub_left]
      ring
    have hw_comb :
        -(∫ x in U, ⟪w (x, s), timeDerivSpacetime Φ (x, s)⟫) -
          (∫ x in U, ⟪w (x, s), Δ (fun y ↦ Φ (y, s)) x⟫) =
        timeBumpNormed t ε hε s *
          (∫ x, ⟪w (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) := by
      have hU_eq :
          ∫ x in U, ⟪w (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫ =
          ∫ x, ⟪w (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫ := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        have hw0 : w (x, s) = 0 :=
          localizedVel_eq_zero_of_notMem_tsupport_spatial χ η u fun hm ↦ hx (hχ_subU hm)
        simp [hw0]
      have h1_b_neg : IntegrableOn
          (fun x ↦ -⟪w (x, s), timeDerivSpacetime Φ (x, s)⟫) U volume := h1_b.neg
      rw [← hU_eq, ← integral_neg, ← integral_sub h1_b_neg hT2c_i, ← integral_const_mul]
      refine setIntegral_congr_fun hU_m fun x _ ↦ ?_
      have hid := timeDeriv_add_laplacian_backHeatTest hε hφ.continuous hφ_cs (z := (x, s)) hst
      calc -⟪w (x, s), timeDerivSpacetime Φ (x, s)⟫ - ⟪w (x, s), Δ (fun y ↦ Φ (y, s)) x⟫
          = -⟪w (x, s), timeDerivSpacetime Φ (x, s) + Δ (fun y ↦ Φ (y, s)) x⟫ := by
              rw [inner_add_right]; ring
        _ = -⟪w (x, s), -(timeBumpNormed t ε hε s) •
              (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫ := by rw [hid]
        _ = timeBumpNormed t ε hε s *
              ⟪w (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫ := by
              rw [neg_smul, inner_neg_right, real_inner_smul_right, neg_neg]
    have hF_full : ∫ x in U, ⟪F (x, s), Φ (x, s)⟫ =
        timeCutoff t ε hε s *
          ∫ x, ⟪F (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫ := by
      have heq1 : ∫ x in U, ⟪F (x, s), Φ (x, s)⟫ =
          timeCutoff t ε hε s *
            ∫ x in U, ⟪F (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hU_m fun x _ ↦ ?_
        dsimp only [Φ]; rw [backHeatTest_def]
        simp only [hst, ↓reduceIte, real_inner_smul_right]
      rw [heq1]
      congr 1
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hz0 : F (x, s) = 0 :=
        localizedHeatForcing_eq_zero_of_notMem_tsupport χ η u G P fun hm ↦ hx (hχ_subU hm)
      simp [hz0]
    rw [hsplit_tot, hT1_eq, hT2_eq, hT3_eq, hT4_eq]
    linarith [hF_comb, hw_comb, hF_full]
  -- Integrability of the RHS in `s` via `IntegrableOn` of `F` on `U ×ˢ I`.
  let Kφ : Spacetime3 → Vec3 :=
    fun z ↦ (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1
  have hKφ_cont : ContinuousOn Kφ (U ×ˢ I) :=
    (continuousOn_heatKernel_convolution_lt ht hφ.continuous hφ_cs).mono
      fun z hz ↦ hz.2.2
  have hFU : IntegrableOn F (U ×ˢ I) volume :=
    hF_int.mono_set (Set.prod_mono hU_sub Subset.rfl)
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφ_cs
  have hCφ_nn : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  have hKφ_m : AEStronglyMeasurable Kφ (volume.restrict (U ×ˢ I)) :=
    hKφ_cont.aestronglyMeasurable (hU_m.prod measurableSet_Ioo)
  have hFK_int : IntegrableOn (fun z ↦ ⟪F z, Kφ z⟫) (U ×ˢ I) volume := by
    refine (hFU.norm.const_mul Cφ).mono' (hFU.aestronglyMeasurable.inner hKφ_m) ?_
    filter_upwards [ae_restrict_mem (hU_m.prod measurableSet_Ioo)] with z hz
    rw [Real.norm_eq_abs]
    have hKφ_bd : ‖Kφ z‖ ≤ Cφ :=
      TauCeti.norm_heatKernel_convolution_le (sub_pos.mpr hz.2.2) (Eventually.of_forall hCφ) z.1
    exact (abs_real_inner_le_norm (F z) (Kφ z)).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hKφ_bd (norm_nonneg _))
  have hFK_prod : Integrable (fun z ↦ ⟪F z, Kφ z⟫) ((volume.restrict U).prod (volume.restrict I)) :=
    hprod_UI ▸ hFK_int
  have hpair_intU : IntegrableOn (fun s ↦ ∫ x in U, ⟪F (x, s), Kφ (x, s)⟫) I volume :=
    hFK_prod.integral_prod_right
  have hpair_eq : ∀ s, (∫ x in U, ⟪F (x, s), Kφ (x, s)⟫) = ∫ x, ⟪F (x, s), Kφ (x, s)⟫ := fun s ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hz0 : F (x, s) = 0 :=
        localizedHeatForcing_eq_zero_of_notMem_tsupport χ η u G P fun hm ↦ hx (hχ_subU hm)
      simp [hz0]
  have hpair_int : IntegrableOn (fun s ↦ ∫ x, ⟪F (x, s), Kφ (x, s)⟫) I volume := by
    simpa only [hpair_eq] using hpair_intU
  have hRHS_int : IntegrableOn (fun s ↦ timeCutoff t ε hε s *
      ∫ x, ⟪F (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫)
      I volume := by
    refine hpair_int.norm.mono'
      (((contDiff_timeCutoff t ε hε).continuous.aestronglyMeasurable).mul
        hpair_int.aestronglyMeasurable) (Eventually.of_forall fun s ↦ ?_)
    have hρ := timeCutoff_mem_Icc hε ht s
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hρ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hρ.2
  have hLHS_int : IntegrableOn (fun s ↦ timeBumpNormed t ε hε s *
      ∫ x, ⟪w (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫)
      I volume := by
    refine (htot_fub_int.add hRHS_int).congr ?_
    filter_upwards [hslice_eq] with s hs
    dsimp only [Pi.add_apply]; linarith
  refine ⟨hLHS_int, ?_⟩
  have hdiff : ∫ s in I, (timeBumpNormed t ε hε s *
      (∫ x, ⟪w (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) -
      timeCutoff t ε hε s *
      (∫ x, ⟪F (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫)) = 0 := by
    rw [← integral_congr_ae hslice_eq]
    exact htot_fub_zero
  rw [integral_sub hLHS_int hRHS_int] at hdiff
  linarith

-- Non-vacuity witness for `cutoff_backHeat_identity` with nonzero constant velocity `u ≡ e₀`.
example :
    let χ : Vec3 → ℝ := spatialCutoffBump 1 zero_lt_one
    let η : ℝ → ℝ := timeCutoffBump 1 zero_lt_one
    let u : Spacetime3 → Vec3 := fun _ ↦ single 0 1
    let φ : Vec3 → Vec3 := fun x ↦ χ x • single 0 1
    localizedVel χ η u (0, 0) ≠ 0 ∧
      IntegrableOn (fun s ↦ timeBumpNormed 0 (1 / 4) (by norm_num) s *
        ∫ x, ⟪localizedVel χ η u (x, s),
          (TauCeti.heatKernel (0 - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫)
        (Ioo (-2) 0) volume ∧
      (∫ s in Ioo (-2) 0, timeBumpNormed 0 (1 / 4) (by norm_num) s *
        ∫ x, ⟪localizedVel χ η u (x, s),
          (TauCeti.heatKernel (0 - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) =
        ∫ s in Ioo (-2) 0, timeCutoff 0 (1 / 4) (by norm_num) s *
          ∫ x, ⟪localizedHeatForcing χ η u 0 0 (x, s),
            (TauCeti.heatKernel (0 - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫ := by
  let χ : Vec3 → ℝ := spatialCutoffBump 1 zero_lt_one
  let η : ℝ → ℝ := timeCutoffBump 1 zero_lt_one
  let u : Spacetime3 → Vec3 := fun _ ↦ single 0 1
  let φ : Vec3 → Vec3 := fun x ↦ χ x • single 0 1
  have hχ0 : χ 0 = 1 := spatialCutoffBump_eq_one zero_lt_one (by simp)
  have hη0 : η 0 = 1 := timeCutoffBump_eq_one zero_lt_one (by norm_num)
  have hw0 : localizedVel χ η u (0, 0) ≠ 0 := by
    intro h0
    have := congrArg (fun v : Vec3 ↦ v 0) h0
    simp [localizedVel, u, hχ0, hη0] at this
  have hχ_cd : ContDiff ℝ ∞ χ := (spatialCutoffBump 1 zero_lt_one).contDiff
  have hχ_cs : HasCompactSupport χ := (spatialCutoffBump 1 zero_lt_one).hasCompactSupport
  have hη_cd : ContDiff ℝ ∞ η := (timeCutoffBump 1 zero_lt_one).contDiff
  have hη_cs : HasCompactSupport η := (timeCutoffBump 1 zero_lt_one).hasCompactSupport
  have hη_sub : tsupport η ⊆ Ioi (-2 : ℝ) := by
    refine (tsupport_timeCutoffBump_subset zero_lt_one).trans fun s hs ↦ ?_
    change -2 < s
    linarith [hs.1]
  have hwg : HasWeakVelGradOn (univ : Set Vec3) (fun _ ↦ single 0 (1 : ℝ)) 0 := by
    have h := hasWeakVelGradOn_of_contDiffOn isOpen_univ
      (contDiff_const (c := (single 0 (1 : ℝ) : Vec3))).contDiffOn
    refine ⟨h.1, fun i j ↦ ?_, fun i φ hφ hφ_cs hφ_sub ↦ ?_⟩
    · simpa [gradient_const'] using h.2.1 i j
    · have h0' : (WithLp.toLp 2 (fun _ : Fin 3 ↦ (0 : ℝ)) : Vec3) = 0 := by ext; simp
      simpa [gradient_const', h0'] using h.2.2 i φ hφ hφ_cs hφ_sub
  have hdiv : IsDistributionalDivFreeOn (univ : Set Vec3) (fun _ ↦ single 0 (1 : ℝ)) := by
    refine ⟨locallyIntegrableOn_const _, fun θ hθ hθ_cs _ ↦ ?_⟩
    have hibp := hwg.2.2 0 θ hθ hθ_cs (subset_univ _)
    have h0_fn : (fun x : Vec3 ↦ θ x • WithLp.toLp 2 ((0 : Vec3 → VelGrad3) x 0)) =
        fun _ ↦ (0 : Vec3) := by
      ext x j; simp
    have h01 : (single 0 (1 : ℝ) : Vec3) 0 = 1 := by simp
    rw [h0_fn, setIntegral_univ, setIntegral_univ, integral_zero, neg_zero] at hibp
    simp only [h01, one_smul] at hibp
    have hcoord := congr_arg (fun v : Vec3 ↦ v 0) hibp
    have hint : Integrable (fun x : Vec3 ↦ ∇ θ x) volume := by
      have hc : Continuous (fun x : Vec3 ↦ ∇ θ x) :=
        hθ.continuous_gradient (by simp)
      have hcs : HasCompactSupport (fun x : Vec3 ↦ ∇ θ x) :=
        hθ_cs.mono' fun x hx ↦ by
          by_contra hn; apply hx
          exact TauCeti.gradient_of_notMem_tsupport hn
      exact hc.integrable_of_hasCompactSupport hcs
    have hpt : (fun x : Vec3 ↦ ⟪(single 0 (1 : ℝ) : Vec3), ∇ θ x⟫) = fun x ↦ ∇ θ x 0 :=
      funext fun x ↦ by rw [real_inner_comm, PiLp.inner_apply]; simp
    dsimp only
    rw [setIntegral_univ, hpt, ← eval_integral_piLp (integrable_piLp_iff.mp hint) 0]
    exact hcoord
  have hmom : IsDistributionalMomentumOn (univ : Set Vec3) (-2) 0 u 0 0 := by
    intro ψ hψ hψ_cs hψ_sub
    have htot_eq : (fun z : Spacetime3 ↦
        -⟪u z, timeDerivSpacetime ψ z⟫ +
          velGradPairing ((0 : Spacetime3 → VelGrad3) z) (spatialVelGrad ψ z) -
          convPairing (u z) (spatialVelGrad ψ z) -
          (0 : Spacetime3 → ℝ) z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) =
        fun z ↦ -⟪single 0 (1 : ℝ), timeDerivSpacetime ψ z⟫ -
          fderiv ℝ (fun x ↦ ψ (x, z.2) 0) z.1 (single 0 1) := by
      ext z
      simp only [u, velGradPairing_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        convPairing_apply, sub_zero, add_zero]
      have hc : (∑ i : Fin 3, ∑ j : Fin 3,
          (single 0 (1 : ℝ) : Vec3) i * (single 0 (1 : ℝ) : Vec3) j *
            spatialVelGrad ψ z i j) =
          spatialVelGrad ψ z 0 0 := by
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj; simp [hj]
          · intro h0; exact absurd (Finset.mem_univ 0) h0
        · intro i _ hi; simp [hi]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      rw [hc]
      simp [spatialVelGrad_apply, gradient_apply_eq_fderiv]
    have hcs_dt : HasCompactSupport (fun z : Spacetime3 ↦ timeDerivSpacetime ψ z) :=
      hψ_cs.mono' fun z hz ↦ by
        by_contra hn
        apply hz
        have hev_t : (fun s ↦ ψ (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
          Filter.Eventually.mono
            ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
              ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hn))
            fun _ hs ↦ image_eq_zero_of_notMem_tsupport hs
        dsimp only
        rw [timeDerivSpacetime_apply, hev_t.deriv_eq]; simp
    have hcd_dt : Continuous (fun z : Spacetime3 ↦ timeDerivSpacetime ψ z) := by
      have heq : (fun z : Spacetime3 ↦ timeDerivSpacetime ψ z) = fun z ↦ fderiv ℝ ψ z (0, 1) := by
        funext z; rw [timeDerivSpacetime_apply]
        have hd := (hψ.differentiable (by simp) z).hasFDerivAt
        have hc : HasDerivAt (fun r ↦ (z.1, r)) (0, 1) z.2 :=
          (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
        exact (hd.comp_hasDerivAt z.2 hc).deriv
      rw [heq]
      exact ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    have hint1 : Integrable (fun z : Spacetime3 ↦ -⟪single 0 (1 : ℝ), timeDerivSpacetime ψ z⟫)
        volume :=
      ((continuous_const.inner hcd_dt).neg).integrable_of_hasCompactSupport
        (hcs_dt.comp_left (by simp)).neg
    have hcs_sp : HasCompactSupport
        (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ ψ (x, z.2) 0) z.1 (single 0 1)) :=
      hψ_cs.mono' fun z hz ↦ by
        by_contra hn
        apply hz
        have hev_x : (fun x ↦ ψ (x, z.2) 0) =ᶠ[𝓝 z.1] 0 :=
          Filter.Eventually.mono
            ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
              ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hn))
            fun _ hs ↦ by
              simpa using congr_arg (fun v : Vec3 ↦ v 0) (image_eq_zero_of_notMem_tsupport hs)
        dsimp only
        rw [hev_x.fderiv_eq]; simp
    have hcd_sp : Continuous
        (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ ψ (x, z.2) 0) z.1 (single 0 1)) := by
      have heq : (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ ψ (x, z.2) 0) z.1 (single 0 1)) =
          fun z ↦ fderiv ℝ (fun q : Spacetime3 ↦ ψ q 0) z (single 0 1, 0) := by
        funext z
        have h1 := (((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.comp hψ).differentiable
          (by simp) z).hasFDerivAt
        have h2 : HasFDerivAt (fun x : Vec3 ↦ (x, z.2))
            (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
          (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
        exact congr_arg (fun L ↦ L (single 0 1)) (h1.comp z.1 h2).fderiv
      rw [heq]
      exact ((((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.comp hψ).fderiv_right (m := ∞)
        (by simp)).clm_apply contDiff_const).continuous
    have hint2 : Integrable
        (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ ψ (x, z.2) 0) z.1 (single 0 1)) volume :=
      hcd_sp.integrable_of_hasCompactSupport hcs_sp
    have hint_all : Integrable (fun z : Spacetime3 ↦
        -⟪u z, timeDerivSpacetime ψ z⟫ +
          velGradPairing ((0 : Spacetime3 → VelGrad3) z) (spatialVelGrad ψ z) -
          convPairing (u z) (spatialVelGrad ψ z) -
          (0 : Spacetime3 → ℝ) z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) volume := by
      rw [htot_eq]; exact hint1.sub hint2
    refine ⟨hint_all.integrableOn, ?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      have hn : z ∉ tsupport ψ := fun hm ↦ hz (hψ_sub hm)
      have hdt0 : timeDerivSpacetime ψ z = 0 := by
        rw [timeDerivSpacetime_apply]
        have hev_t : (fun s ↦ ψ (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
          Filter.Eventually.mono
            ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
              ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hn))
            fun _ hs ↦ image_eq_zero_of_notMem_tsupport hs
        rw [hev_t.deriv_eq]; simp
      have hgrad0 : spatialVelGrad ψ z = 0 := by
        ext i j; rw [spatialVelGrad_apply, gradient_apply_eq_fderiv]
        have hev_x : (fun x ↦ ψ (x, z.2) i) =ᶠ[𝓝 z.1] 0 :=
          Filter.Eventually.mono
            ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
              ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hn))
            fun _ hs ↦ by
              simpa using congr_arg (fun v : Vec3 ↦ v i) (image_eq_zero_of_notMem_tsupport hs)
        rw [hev_x.fderiv_eq]; simp
      rw [hdt0]
      simp [hgrad0, velGradPairing_apply, convPairing_apply]]
    rw [htot_eq, integral_sub hint1 hint2]
    have hi1 : ∫ z : Spacetime3, -⟪single 0 (1 : ℝ), timeDerivSpacetime ψ z⟫ = 0 := by
      have hint1p : Integrable (fun z : Spacetime3 ↦ ⟪single 0 (1 : ℝ), timeDerivSpacetime ψ z⟫)
          volume := by
        simpa using hint1.neg
      rw [integral_neg, Measure.volume_eq_prod, integral_prod _ hint1p]
      refine neg_eq_zero.mpr (integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_))
      dsimp only
      have hslice_cs : HasCompactSupport (fun s : ℝ ↦ ⟪single 0 (1 : ℝ), ψ (x, s)⟫) :=
        HasCompactSupport.of_support_subset_isCompact (hψ_cs.image continuous_snd) fun s hs ↦
          ⟨(x, s), subset_tsupport _ (fun h0 ↦ hs (by simp [h0])), rfl⟩
      obtain ⟨R, hR⟩ := hslice_cs.isBounded.subset_closedBall 0
      let A : ℝ := max R 0 + 1
      have hA_pos : 0 < A := by dsimp [A]; linarith [le_max_right R 0]
      have hder : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ ⟪single 0 (1 : ℝ), ψ (x, r)⟫)
          ⟪single 0 (1 : ℝ), timeDerivSpacetime ψ (x, s)⟫ s := fun s ↦ by
        have hcd_s : ContDiff ℝ ∞ (fun r : ℝ ↦ ψ (x, r)) :=
          hψ.comp (contDiff_const.prodMk contDiff_id)
        have hd_s : HasDerivAt (fun r : ℝ ↦ ψ (x, r)) (timeDerivSpacetime ψ (x, s)) s := by
          rw [timeDerivSpacetime_apply]
          exact ((hcd_s.differentiable (by simp)) s).hasDerivAt
        exact ((innerSL ℝ (single 0 (1 : ℝ))).hasFDerivAt.comp_hasDerivAt s hd_s).congr_deriv
          (innerSL_apply_apply ℝ (single 0 (1 : ℝ)) _)
      have hnot_ball : ∀ s : ℝ, s ∉ Ioc (-A) A →
          s ∉ tsupport (fun r ↦ ⟪single 0 (1 : ℝ), ψ (x, r)⟫) := fun s hs hm ↦ by
        have hcb := hR hm
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hcb
        apply hs
        rcases le_or_gt s (-A) with hle | hlt
        · rw [abs_of_nonpos (by dsimp [A] at hle; linarith [le_max_right R 0])] at hcb
          dsimp [A] at hle; linarith [le_max_left R 0]
        · have hAs : A < s := not_le.mp fun hle2 ↦ hs ⟨hlt, hle2⟩
          rw [abs_of_pos (by linarith)] at hcb; dsimp [A] at hAs; linarith [le_max_left R 0]
      have hcs_d : HasCompactSupport
          (fun s : ℝ ↦ ⟪single 0 (1 : ℝ), timeDerivSpacetime ψ (x, s)⟫) :=
        hslice_cs.mono' fun s hs ↦ by
          by_contra hn; apply hs
          have hev_s : (fun r : ℝ ↦ ⟪single 0 (1 : ℝ), ψ (x, r)⟫) =ᶠ[𝓝 s] 0 :=
            Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)
              fun _ hr ↦ image_eq_zero_of_notMem_tsupport
                (f := fun r ↦ ⟪single 0 (1 : ℝ), ψ (x, r)⟫) hr
          have hd0 : deriv (fun r : ℝ ↦ ⟪single 0 (1 : ℝ), ψ (x, r)⟫) s = 0 := by
            rw [hev_s.deriv_eq]; simp
          dsimp only
          rw [← (hder s).deriv, hd0]
      have hcd_d : Continuous (fun s : ℝ ↦ ⟪single 0 (1 : ℝ), timeDerivSpacetime ψ (x, s)⟫) :=
        continuous_const.inner (hcd_dt.comp (continuous_const.prodMk continuous_id))
      have hint_d : Integrable
          (fun s : ℝ ↦ ⟪single 0 (1 : ℝ), timeDerivSpacetime ψ (x, s)⟫) volume :=
        hcd_d.integrable_of_hasCompactSupport hcs_d
      have heq_int : (∫ s : ℝ, ⟪single 0 (1 : ℝ), timeDerivSpacetime ψ (x, s)⟫) =
          ∫ s in (-A)..A, ⟪single 0 (1 : ℝ), timeDerivSpacetime ψ (x, s)⟫ := by
        rw [intervalIntegral.integral_of_le (by linarith),
          setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_]
        have hn := hnot_ball s hs
        have hev_s : (fun r : ℝ ↦ ⟪single 0 (1 : ℝ), ψ (x, r)⟫) =ᶠ[𝓝 s] 0 :=
          Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)
            fun _ hr ↦ image_eq_zero_of_notMem_tsupport
              (f := fun r ↦ ⟪single 0 (1 : ℝ), ψ (x, r)⟫) hr
        have hd0 : deriv (fun r : ℝ ↦ ⟪single 0 (1 : ℝ), ψ (x, r)⟫) s = 0 := by
          rw [hev_s.deriv_eq]; simp
        rw [← (hder s).deriv, hd0]
      rw [heq_int, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s)
        hint_d.intervalIntegrable]
      have hA_not : A ∉ tsupport (fun r ↦ ⟪single 0 (1 : ℝ), ψ (x, r)⟫) := fun hm ↦ by
        have := hR hm; rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos hA_pos] at this
        dsimp [A] at this; linarith [le_max_left R 0]
      have hnA_not : -A ∉ tsupport (fun r ↦ ⟪single 0 (1 : ℝ), ψ (x, r)⟫) := fun hm ↦ by
        have := hR hm
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos hA_pos] at this
        dsimp [A] at this; linarith [le_max_left R 0]
      rw [image_eq_zero_of_notMem_tsupport (f := fun r ↦ ⟪single 0 (1 : ℝ), ψ (x, r)⟫) hA_not,
        image_eq_zero_of_notMem_tsupport (f := fun r ↦ ⟪single 0 (1 : ℝ), ψ (x, r)⟫) hnA_not,
        sub_self]
      rfl
    have hi2 : ∫ z : Spacetime3,
        fderiv ℝ (fun x ↦ ψ (x, z.2) 0) z.1 (single 0 1) = 0 := by
      rw [Measure.volume_eq_prod, integral_prod_symm _ hint2]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      have hθ_cd : ContDiff ℝ ∞ (fun x : Vec3 ↦ ψ (x, s) 0) :=
        (proj 0 : Vec3 →L[ℝ] ℝ).contDiff.comp (hψ.comp (contDiff_id.prodMk contDiff_const))
      have hθ_cs : HasCompactSupport (fun x : Vec3 ↦ ψ (x, s) 0) :=
        HasCompactSupport.of_support_subset_isCompact (hψ_cs.image continuous_fst) fun x hx ↦
          ⟨(x, s), subset_tsupport _ (fun h0 ↦ hx (by simp [h0])), rfl⟩
      have hibp := hwg.2.2 0 (fun x ↦ ψ (x, s) 0) hθ_cd hθ_cs (subset_univ _)
      have h0_fn : (fun x : Vec3 ↦ ψ (x, s) 0 • WithLp.toLp 2 ((0 : Vec3 → VelGrad3) x 0)) =
          fun _ ↦ (0 : Vec3) := by
        ext x j; simp
      have h01 : (single 0 (1 : ℝ) : Vec3) 0 = 1 := by simp
      rw [h0_fn, setIntegral_univ, setIntegral_univ, integral_zero, neg_zero] at hibp
      simp only [h01, one_smul] at hibp
      have hcoord := congr_arg (fun v : Vec3 ↦ v 0) hibp
      have hint_x : Integrable (fun x : Vec3 ↦ ∇ (fun y ↦ ψ (y, s) 0) x) volume := by
        have hc : Continuous (fun x : Vec3 ↦ ∇ (fun y ↦ ψ (y, s) 0) x) :=
          hθ_cd.continuous_gradient (by simp)
        have hcs : HasCompactSupport (fun x : Vec3 ↦ ∇ (fun y ↦ ψ (y, s) 0) x) :=
          hθ_cs.mono' fun x hx ↦ by
            by_contra hn; apply hx
            exact TauCeti.gradient_of_notMem_tsupport hn
        exact hc.integrable_of_hasCompactSupport hcs
      have hpt : (fun x : Vec3 ↦ fderiv ℝ (fun y ↦ ψ (y, s) 0) x (single 0 1)) =
          fun x ↦ ∇ (fun y ↦ ψ (y, s) 0) x 0 := funext fun x ↦ by
        rw [gradient_apply_eq_fderiv]
      rw [hpt, ← eval_integral_piLp (integrable_piLp_iff.mp hint_x) 0]
      exact hcoord
    rw [hi1, hi2, sub_zero]
  have hF_int : IntegrableOn (localizedHeatForcing χ η u 0 0) (univ ×ˢ Ioo (-2) 0) volume := by
    have hF_c : Continuous (localizedHeatForcing χ η u 0 0) := by
      have hη'_c : Continuous (deriv η) := hη_cd.continuous_deriv (by simp)
      have hΔχ_c : Continuous (Δ χ) := (hχ_cd.of_le (by simp)).continuous_laplacian
      have heq_F : localizedHeatForcing χ η u 0 0 = fun z : Spacetime3 ↦
          (deriv η z.2 * χ z.1) • (single 0 (1 : ℝ) : Vec3) -
            (η z.2 * Δ χ z.1) • (single 0 (1 : ℝ) : Vec3) := by
        ext z i
        simp [localizedHeatForcing, u, velGradMul_apply, convectiveForce_apply]
      rw [heq_F]
      exact (((hη'_c.comp continuous_snd).mul (hχ_cd.continuous.comp continuous_fst)).smul
        continuous_const).sub
        (((hη_cd.continuous.comp continuous_snd).mul (hΔχ_c.comp continuous_fst)).smul
          continuous_const)
    have hF_cs : HasCompactSupport (localizedHeatForcing χ η u 0 0) :=
      IsCompact.of_isClosed_subset (hχ_cs.prod hη_cs) (isClosed_tsupport _)
        (closure_minimal (fun z hz ↦ ⟨by
          by_contra hx
          exact hz (localizedHeatForcing_eq_zero_of_notMem_tsupport χ η u 0 0 hx),
          by
            by_contra hs
            apply hz
            have hη0' : η z.2 = 0 := image_eq_zero_of_notMem_tsupport hs
            have hη'0 : deriv η z.2 = 0 := by
              have hev : η =ᶠ[𝓝 z.2] 0 :=
                Filter.mem_of_superset ((isClosed_tsupport η).isOpen_compl.mem_nhds hs)
                  fun r hr ↦ image_eq_zero_of_notMem_tsupport hr
              rw [hev.deriv_eq]; simp
            simp [localizedHeatForcing, hη0', hη'0]⟩)
          ((isClosed_tsupport χ).prod (isClosed_tsupport η)))
    exact (hF_c.integrable_of_hasCompactSupport hF_cs).integrableOn
  have hφ_cd : ContDiff ℝ ∞ φ := hχ_cd.smul contDiff_const
  have hφ_cs : HasCompactSupport φ := hχ_cs.smul_right
  have hslice_w : ∀ᵐ s ∂volume.restrict (Ioo (-2 : ℝ) 0),
      IsDistributionalDivFreeOn (univ : Set Vec3) (fun x ↦ u (x, s)) ∧
      LocallyIntegrableOn (fun x ↦ ‖u (x, s)‖ ^ 2) (univ : Set Vec3) volume ∧
      HasWeakVelGradOn (univ : Set Vec3) (fun x ↦ u (x, s))
        (fun x ↦ (0 : Spacetime3 → VelGrad3) (x, s)) ∧
      LocallyIntegrableOn (fun x ↦ velGradNormSq ((0 : Spacetime3 → VelGrad3) (x, s)))
        (univ : Set Vec3) volume ∧
      LocallyIntegrableOn (fun x ↦ (0 : Spacetime3 → ℝ) (x, s)) (univ : Set Vec3) volume ∧
      LocallyIntegrableOn (fun x ↦ (0 : Spacetime3 → Vec3) (x, s)) (univ : Set Vec3) volume ∧
      ∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ univ →
        ∫ x in univ, (0 : Spacetime3 → ℝ) (x, s) • ∇ θ x =
          -∫ x in univ, θ x • (0 : Spacetime3 → Vec3) (x, s) :=
    Eventually.of_forall fun _ ↦
      ⟨hdiv, locallyIntegrableOn_const (‖(single 0 (1 : ℝ) : Vec3)‖ ^ 2), hwg,
        locallyIntegrableOn_const (velGradNormSq 0), locallyIntegrableOn_const (0 : ℝ),
        locallyIntegrableOn_const (0 : Vec3), fun _ _ _ _ ↦ by simp⟩
  have hid := cutoff_backHeat_identity isOpen_univ le_rfl (by norm_num : (0 : ℝ) < 1 / 4)
    hχ_cd hχ_cs (subset_univ _) hη_cd hη_cs hη_sub hmom hslice_w hF_int hφ_cd hφ_cs
  exact ⟨hw0, hid.1, hid.2⟩

end PaperLib.Analysis.IncompressibleNavierStokesRegularity

end
