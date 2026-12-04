/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev

import PaperLib.Analysis.EllipticBoundarySystems.EpigraphNitsche
import PaperLib.Analysis.EllipticBoundarySystems.EuclideanKorn
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Korn's Second Inequality on Bounded Lipschitz Domains

Proves the (under standard Lean axioms) second Korn inequality on any bounded Lipschitz domain `Ω ⊆
ℝ^d` (`0 < d`),
combining the smooth epigraph Korn estimate (`TauCeti.PDE.exists_epigraph_korn_bound`), the
whole-space Korn inequality (`TauCeti.PDE.integral_hsNormSq_le_two_mul_symPart_of_contDiff`),
smooth partitions of unity on bounded Lipschitz domains
(`Set.IsLipschitzDomainWith.exists_contDiff_partitionOfUnity`), and density of restrictions of
whole-space test functions (`TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top`).

## Main declarations

* `TauCeti.PDE.korn_second_inequality_aux`: for every bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`),
  there exists `C > 0` such that `‖u‖ ≤ C * (‖sobolevSymmStrainL u‖ + ‖sobolevH1VecValueL u‖)`
  for all `u ∈ H¹(Ω; ℝ^d)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology ContDiff Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

section PartitionKorn

/-- Pointwise product-rule bound on the symmetric part of the derivative of `η • u`:
when `|η y| ≤ 1`, `‖sym(D(η u)(y))‖_HS² ≤ 2 ‖sym(Du(y))‖_HS² + 2 ‖Dη(y)‖² ‖u(y)‖²`. -/
private theorem hsNormSq_symPartL_fderiv_smul_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {η : V → ℝ} {u : V → V} {y : V}
    (hη : DifferentiableAt ℝ η y) (hu : DifferentiableAt ℝ u y) (hη_le : |η y| ≤ 1) :
    eucHsSq (symPartL (fderiv ℝ (fun z ↦ η z • u z) y)) ≤
      2 * eucHsSq (symPartL (fderiv ℝ u y)) + 2 * ‖fderiv ℝ η y‖ ^ 2 * ‖u y‖ ^ 2 := by
  have hfd : fderiv ℝ (fun z ↦ η z • u z) y =
      η y • fderiv ℝ u y + (fderiv ℝ η y).smulRight (u y) :=
    (hη.hasFDerivAt.smul hu.hasFDerivAt).fderiv
  have hgrad_eq : fderiv ℝ η y = innerSL ℝ (∇ η y) := by
    ext v
    have hg := congrArg (fun F : StrongDual ℝ V ↦ F v) (toDual_gradient (f := η) (x := y))
    rw [InnerProductSpace.toDual_apply_apply] at hg
    rw [innerSL_apply_apply, hg]
  have h1 := eucHsSq_add_le (η y • symPartL (fderiv ℝ u y))
    (symPartL ((innerSL ℝ (∇ η y)).smulRight (u y)))
  have h2 : eucHsSq (η y • symPartL (fderiv ℝ u y)) ≤ eucHsSq (symPartL (fderiv ℝ u y)) := by
    rw [hsNormSq_smul]
    have hsq : (η y) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (η y)]
    calc (η y) ^ 2 * eucHsSq (symPartL (fderiv ℝ u y))
        ≤ 1 * eucHsSq (symPartL (fderiv ℝ u y)) :=
          mul_le_mul_of_nonneg_right hsq (eucHsSq_nonneg _)
      _ = eucHsSq (symPartL (fderiv ℝ u y)) := one_mul _
  have h3 : eucHsSq (symPartL ((innerSL ℝ (∇ η y)).smulRight (u y))) ≤
      ‖fderiv ℝ η y‖ ^ 2 * ‖u y‖ ^ 2 := by
    have hgn : ‖∇ η y‖ = ‖fderiv ℝ η y‖ := by
      rw [hgrad_eq]
      exact (InnerProductSpace.toDual ℝ V).norm_map (∇ η y) |>.symm
    calc eucHsSq (symPartL ((innerSL ℝ (∇ η y)).smulRight (u y)))
        ≤ eucHsSq ((innerSL ℝ (∇ η y)).smulRight (u y)) := hsNormSq_symPartL_le _
      _ = ‖u y‖ ^ 2 * ‖∇ η y‖ ^ 2 := hsNormSq_smulRight_innerSL (u y) (∇ η y)
      _ = ‖fderiv ℝ η y‖ ^ 2 * ‖u y‖ ^ 2 := by rw [hgn, mul_comm]
  have hsym : symPartL (fderiv ℝ (fun z ↦ η z • u z) y) =
      η y • symPartL (fderiv ℝ u y) + symPartL ((innerSL ℝ (∇ η y)).smulRight (u y)) := by
    rw [hfd, hgrad_eq, map_add, map_smul]
  rw [hsym]
  linarith

private theorem affineIsometryEquiv_symm_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (e : V ≃ᵃⁱ[ℝ] V) :
    (e.symm : V → V) = fun w ↦ e.linearIsometryEquiv.symm w + e.symm 0 := by
  have hlin : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := by
    ext w
    have h1 : e.linearIsometryEquiv (e.symm.linearIsometryEquiv w) = w := by
      have h2 := e.map_vadd (e.symm 0) (e.symm.linearIsometryEquiv w)
      have h3 := e.symm.map_vadd 0 w
      simp only [vadd_eq_add, add_zero] at h2 h3
      rw [← h3, e.apply_symm_apply, e.apply_symm_apply, add_zero] at h2
      exact h2.symm
    exact e.linearIsometryEquiv.eq_symm_apply.mpr h1
  funext w
  have h3 := e.symm.map_vadd 0 w
  simp only [vadd_eq_add, add_zero, hlin] at h3
  exact h3

private theorem contDiff_affineIsometryEquiv_symm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (e : V ≃ᵃⁱ[ℝ] V) :
    ContDiff ℝ ∞ (e.symm : V → V) := by
  rw [affineIsometryEquiv_symm_eq e]
  exact e.linearIsometryEquiv.symm.toContinuousLinearMap.contDiff.add contDiff_const

/-- Fréchet derivative of the rigid-coordinate pushforward `w(z) = U (v (e.symm z))` for an affine
isometry equivalence `e` with linear part `U`. -/
private theorem fderiv_affineIsometryEquiv_pushforward {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    (e : V ≃ᵃⁱ[ℝ] V) {v : V → V} (hv : Differentiable ℝ v) (z : V) :
    fderiv ℝ (fun w ↦ e.linearIsometryEquiv (v (e.symm w))) z =
      (e.linearIsometryEquiv : V →L[ℝ] V).comp
        ((fderiv ℝ v (e.symm z)).comp (e.linearIsometryEquiv.symm : V →L[ℝ] V)) := by
  have he_symm_deriv : HasFDerivAt (e.symm : V → V) (e.linearIsometryEquiv.symm : V →L[ℝ] V) z := by
    rw [affineIsometryEquiv_symm_eq e]
    exact (e.linearIsometryEquiv.symm : V →L[ℝ] V).hasFDerivAt.add_const (e.symm 0)
  have hcomp : HasFDerivAt (fun w ↦ (e.linearIsometryEquiv : V →L[ℝ] V) (v (e.symm w)))
      ((e.linearIsometryEquiv : V →L[ℝ] V).comp
        ((fderiv ℝ v (e.symm z)).comp (e.linearIsometryEquiv.symm : V →L[ℝ] V))) z :=
    (e.linearIsometryEquiv : V →L[ℝ] V).hasFDerivAt.comp z
      ((hv (e.symm z)).hasFDerivAt.comp z he_symm_deriv)
  exact hcomp.fderiv

/-- Interior piece Korn estimate: if `tsupport v ⊆ Ω`, whole-space Korn applies directly on `Ω`. -/
private theorem integral_hsNormSq_le_two_mul_symPart_of_tsupport_subset
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {Ω : Set V} (hΩ_open : IsOpen Ω) {v : V → V}
    (hv_cd : ContDiff ℝ ∞ v) (hv_cpt : HasCompactSupport v) (hv_supp : tsupport v ⊆ Ω) :
    ∫ y in Ω, eucHsSq (fderiv ℝ v y) ≤
      2 * ∫ y in Ω, eucHsSq (symPartL (fderiv ℝ v y)) := by
  have hzero_out : ∀ y : V, y ∉ Ω → fderiv ℝ v y = 0 := fun y hy ↦ by
    have hnot : y ∉ tsupport v := fun h ↦ hy (hv_supp h)
    have hev : v =ᶠ[𝓝 y] fun _ ↦ (0 : V) :=
      Filter.eventuallyEq_of_mem ((isClosed_tsupport v).isOpen_compl.mem_nhds hnot)
        fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
    rw [hev.fderiv_eq, fderiv_const_apply]
  have h1 : ∫ y in Ω, eucHsSq (fderiv ℝ v y) = ∫ y : V, eucHsSq (fderiv ℝ v y) := by
    rw [← integral_indicator hΩ_open.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Ω
    · rw [Set.indicator_of_mem hy]
    · dsimp only; rw [Set.indicator_of_notMem hy, hzero_out y hy, eucHsSq_zero]
  have h2 : ∫ y in Ω, eucHsSq (symPartL (fderiv ℝ v y)) =
      ∫ y : V, eucHsSq (symPartL (fderiv ℝ v y)) := by
    rw [← integral_indicator hΩ_open.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Ω
    · rw [Set.indicator_of_mem hy]
    · dsimp only; rw [Set.indicator_of_notMem hy, hzero_out y hy, map_zero, eucHsSq_zero]
  rw [h1, h2]
  exact integral_hsNormSq_le_two_mul_symPart_of_contDiff hv_cd hv_cpt

/-- Boundary chart piece Korn estimate: if `tsupport v ⊆ e ⁻¹' normalCylinder a b` for a Lipschitz
chart `(e, φ, a, b)` of `Ω`, then the epigraph Korn bound transfers back to `Ω`. -/
private theorem integral_hsNormSq_le_of_chart_tsupport_subset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0} {C_epi : ℝ}
    (hΩ_open : IsOpen Ω)
    (hepi : ∀ (φ : E → ℝ), LipschitzWith L φ →
      ∀ (u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∫ x in {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst}, eucHsSq (fderiv ℝ u x) ≤
        C_epi * ∫ x in {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst},
          eucHsSq (symPartL (fderiv ℝ u x)))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hch : Ω.IsLipschitzChartWith L e φ a b)
    {v : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hv_cd : ContDiff ℝ ∞ v) (hv_cpt : HasCompactSupport v)
    (hv_supp : tsupport v ⊆ e ⁻¹' normalCylinder a b) :
    ∫ y in Ω, eucHsSq (fderiv ℝ v y) ≤
      C_epi * ∫ y in Ω, eucHsSq (symPartL (fderiv ℝ v y)) := by
  let V := WithLp 2 (ℝ × E)
  obtain ⟨_, _, _, hφ_lip, hmem_iff⟩ := (Set.isLipschitzChartWith_iff ..).mp hch
  let w : V → V := fun z ↦ e.linearIsometryEquiv (v (e.symm z))
  have hw_cd : ContDiff ℝ ∞ w :=
    e.linearIsometryEquiv.toContinuousLinearMap.contDiff.comp
      (hv_cd.comp (contDiff_affineIsometryEquiv_symm e))
  have hw_cpt : HasCompactSupport w :=
    (hv_cpt.comp_homeomorph e.symm.toHomeomorph).comp_left (g := e.linearIsometryEquiv) (map_zero _)
  have hw_hs : ∀ z : V, eucHsSq (fderiv ℝ w z) = eucHsSq (fderiv ℝ v (e.symm z)) := fun z ↦ by
    rw [fderiv_affineIsometryEquiv_pushforward e (hv_cd.differentiable (by simp)) z]
    exact hsNormSq_conj_linearIsometryEquiv e.linearIsometryEquiv _
  have hw_sym : ∀ z : V, eucHsSq (symPartL (fderiv ℝ w z)) =
      eucHsSq (symPartL (fderiv ℝ v (e.symm z))) := fun z ↦ by
    rw [fderiv_affineIsometryEquiv_pushforward e (hv_cd.differentiable (by simp)) z,
      symPartL_conj_linearIsometryEquiv e.linearIsometryEquiv _]
    exact hsNormSq_conj_linearIsometryEquiv e.linearIsometryEquiv _
  let S : Set V := {z : V | φ z.snd < z.fst}
  have hS_open : IsOpen S :=
    isOpen_lt (hφ_lip.continuous.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ E)))
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ E))
  have hzero_out : ∀ z : V, e.symm z ∉ tsupport v → fderiv ℝ v (e.symm z) = 0 := fun z hz ↦ by
    have hev : v =ᶠ[𝓝 (e.symm z)] fun _ ↦ (0 : V) :=
      Filter.eventuallyEq_of_mem ((isClosed_tsupport v).isOpen_compl.mem_nhds hz)
        fun p hp ↦ image_eq_zero_of_notMem_tsupport hp
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hmp : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have hemb : MeasurableEmbedding e.symm :=
    e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hgrad_eq : ∫ y in Ω, eucHsSq (fderiv ℝ v y) = ∫ z in S, eucHsSq (fderiv ℝ w z) := by
    rw [← integral_indicator hΩ_open.measurableSet, ← integral_indicator hS_open.measurableSet,
      ← hmp.integral_comp hemb (Ω.indicator fun y ↦ eucHsSq (fderiv ℝ v y))]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    by_cases hts : e.symm z ∈ tsupport v
    · have hcyl : z ∈ normalCylinder a b := by
        have hmem := hv_supp hts
        rwa [Set.mem_preimage, AffineIsometryEquiv.apply_symm_apply] at hmem
      have hiff : e.symm z ∈ Ω ↔ z ∈ S := hmem_iff z hcyl
      by_cases hzΩ : e.symm z ∈ Ω
      · rw [Set.indicator_of_mem hzΩ, Set.indicator_of_mem (hiff.mp hzΩ), hw_hs z]
      · rw [Set.indicator_of_notMem hzΩ, Set.indicator_of_notMem (mt hiff.mpr hzΩ)]
    · have h0 := hzero_out z hts
      by_cases hzΩ : e.symm z ∈ Ω <;> by_cases hzS : z ∈ S <;>
        simp [hzΩ, hzS, hw_hs z, h0, eucHsSq_zero]
  have hsym_eq : ∫ y in Ω, eucHsSq (symPartL (fderiv ℝ v y)) =
      ∫ z in S, eucHsSq (symPartL (fderiv ℝ w z)) := by
    rw [← integral_indicator hΩ_open.measurableSet, ← integral_indicator hS_open.measurableSet,
      ← hmp.integral_comp hemb (Ω.indicator fun y ↦ eucHsSq (symPartL (fderiv ℝ v y)))]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    by_cases hts : e.symm z ∈ tsupport v
    · have hcyl : z ∈ normalCylinder a b := by
        have hmem := hv_supp hts
        rwa [Set.mem_preimage, AffineIsometryEquiv.apply_symm_apply] at hmem
      have hiff : e.symm z ∈ Ω ↔ z ∈ S := hmem_iff z hcyl
      by_cases hzΩ : e.symm z ∈ Ω
      · rw [Set.indicator_of_mem hzΩ, Set.indicator_of_mem (hiff.mp hzΩ), hw_sym z]
      · rw [Set.indicator_of_notMem hzΩ, Set.indicator_of_notMem (mt hiff.mpr hzΩ)]
    · have h0 := hzero_out z hts
      have hw0 : eucHsSq (symPartL (fderiv ℝ w z)) = 0 := by
        rw [hw_sym z, h0, map_zero, eucHsSq_zero]
      have hv0 : eucHsSq (symPartL (fderiv ℝ v (e.symm z))) = 0 := by
        rw [h0, map_zero, eucHsSq_zero]
      by_cases hzΩ : e.symm z ∈ Ω
      · rw [Set.indicator_of_mem hzΩ, hv0]
        by_cases hzS : z ∈ S
        · rw [Set.indicator_of_mem hzS, hw0]
        · rw [Set.indicator_of_notMem hzS]
      · rw [Set.indicator_of_notMem hzΩ]
        by_cases hzS : z ∈ S
        · rw [Set.indicator_of_mem hzS, hw0]
        · rw [Set.indicator_of_notMem hzS]
  rw [hgrad_eq, hsym_eq]
  exact hepi φ hφ_lip w hw_cd hw_cpt

private theorem integrableOn_hsNormSq_fderiv_smul
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {Ω : Set V} {u : V → V} {η : V → ℝ}
    (hu : ContDiff ℝ ∞ u) (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η) :
    IntegrableOn (fun y : V ↦ eucHsSq (fderiv ℝ (fun z ↦ η z • u z) y)) Ω volume ∧
    IntegrableOn (fun y : V ↦ eucHsSq (symPartL (fderiv ℝ (fun z ↦ η z • u z) y))) Ω volume := by
  have hv_cd : ContDiff ℝ ∞ (fun z : V ↦ η z • u z) := hη.smul hu
  have hv_cpt : HasCompactSupport (fun z : V ↦ η z • u z) := hη_cpt.smul_right
  have hv_fd : Continuous (fderiv ℝ (fun z : V ↦ η z • u z)) := hv_cd.continuous_fderiv (by simp)
  refine ⟨((continuous_eucHsSq.comp hv_fd).integrable_of_hasCompactSupport
    ((hv_cpt.fderiv ℝ).comp_left (g := fun T : V →L[ℝ] V ↦ eucHsSq T)
      eucHsSq_zero)).integrableOn,
    ((continuous_eucHsSq.comp (symPartL.continuous.comp hv_fd)).integrable_of_hasCompactSupport
      ((hv_cpt.fderiv ℝ).comp_left (g := fun T : V →L[ℝ] V ↦ eucHsSq (symPartL T))
        (by simp [map_zero, eucHsSq_zero]))).integrableOn⟩

private theorem integral_hsNormSq_symPartL_smul_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {Ω : Set V} (hΩ_open : IsOpen Ω)
    {u : V → V} (hu : ContDiff ℝ ∞ u)
    (hint_sym : IntegrableOn (fun y : V ↦ eucHsSq (symPartL (fderiv ℝ u y))) Ω volume)
    (hint_u2 : IntegrableOn (fun y : V ↦ ‖u y‖ ^ 2) Ω volume)
    {η : V → ℝ} (hη : ContDiff ℝ ∞ η) (hη_rng : range η ⊆ Icc 0 1)
    (hη_cpt : HasCompactSupport η) {M : ℝ} (hDη_bd : ∀ y : V, ‖fderiv ℝ η y‖ ≤ M) :
    ∫ y in Ω, eucHsSq (symPartL (fderiv ℝ (fun z ↦ η z • u z) y)) ≤
      2 * (∫ y in Ω, eucHsSq (symPartL (fderiv ℝ u y))) +
        2 * M ^ 2 * ∫ y in Ω, ‖u y‖ ^ 2 := by
  have hRHS_int : IntegrableOn (fun y : V ↦
      2 * eucHsSq (symPartL (fderiv ℝ u y)) + 2 * M ^ 2 * ‖u y‖ ^ 2) Ω volume :=
    (hint_sym.const_mul 2).add (hint_u2.const_mul (2 * M ^ 2))
  have hle : ∫ y in Ω, eucHsSq (symPartL (fderiv ℝ (fun z ↦ η z • u z) y)) ≤
      ∫ y in Ω, (2 * eucHsSq (symPartL (fderiv ℝ u y)) + 2 * M ^ 2 * ‖u y‖ ^ 2) := by
    refine setIntegral_mono_on (integrableOn_hsNormSq_fderiv_smul hu hη hη_cpt).2 hRHS_int
      hΩ_open.measurableSet fun y _ ↦ ?_
    have hmem : η y ∈ Icc (0 : ℝ) 1 := hη_rng ⟨y, rfl⟩
    have habs : |η y| ≤ 1 := by rw [abs_of_nonneg hmem.1]; exact hmem.2
    have hpt := hsNormSq_symPartL_fderiv_smul_le (hη.differentiable (by simp) y)
      (hu.differentiable (by simp) y) habs
    have hsq : ‖fderiv ℝ η y‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDη_bd y) 2
    have hmul : 2 * ‖fderiv ℝ η y‖ ^ 2 * ‖u y‖ ^ 2 ≤ 2 * M ^ 2 * ‖u y‖ ^ 2 := by gcongr
    linarith only [hpt, hmul]
  rw [integral_add (hint_sym.const_mul 2) (hint_u2.const_mul (2 * M ^ 2)),
    integral_const_mul, integral_const_mul] at hle
  exact hle

private theorem partition_korn_algebra {D V₀ Vx S U c C_epi M C_comb : ℝ}
    (hc : 0 ≤ c) (hS : 0 ≤ S) (hU : 0 ≤ U)
    (h1 : D ≤ 2 * V₀ + 2 * c * Vx)
    (h2 : V₀ ≤ 4 * S + 4 * M ^ 2 * U)
    (h3 : Vx ≤ c * C_epi * (2 * S + 2 * M ^ 2 * U))
    (hC1 : 8 + 4 * c ^ 2 * C_epi ≤ C_comb)
    (hC2 : (8 + 4 * c ^ 2 * C_epi) * M ^ 2 ≤ C_comb) :
    D ≤ C_comb * (S + U) := by
  have hmul : 2 * c * Vx ≤ 2 * c * (c * C_epi * (2 * S + 2 * M ^ 2 * U)) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have hcomb : D ≤ (8 + 4 * c ^ 2 * C_epi) * S + (8 + 4 * c ^ 2 * C_epi) * M ^ 2 * U := by
    nlinarith [h1, h2, hmul]
  calc D ≤ (8 + 4 * c ^ 2 * C_epi) * S + (8 + 4 * c ^ 2 * C_epi) * M ^ 2 * U := hcomb
    _ ≤ C_comb * S + C_comb * U :=
        add_le_add (mul_le_mul_of_nonneg_right hC1 hS) (mul_le_mul_of_nonneg_right hC2 hU)
    _ = C_comb * (S + U) := by ring

private theorem hsNormSq_fderiv_le_partition_sum
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set V} (hΩ_open : IsOpen Ω) {t : Finset V} {ψ₀ : V → ℝ} {ψ : V → V → ℝ}
    (hψ₀ : ContDiff ℝ ∞ ψ₀) (hψ : ∀ x ∈ t, ContDiff ℝ ∞ (ψ x))
    (hsum : ∀ z ∈ closure Ω, ψ₀ z + ∑ x ∈ t, ψ x z = 1)
    {u : V → V} (hu : ContDiff ℝ ∞ u) {y : V} (hy : y ∈ Ω) :
    eucHsSq (fderiv ℝ u y) ≤
      2 * eucHsSq (fderiv ℝ (fun z ↦ ψ₀ z • u z) y) +
        2 * (t.card : ℝ) * ∑ x ∈ t, eucHsSq (fderiv ℝ (fun z ↦ ψ x z • u z) y) := by
  have hev : u =ᶠ[𝓝 y] fun z ↦ ψ₀ z • u z + ∑ x ∈ t, ψ x z • u z := by
    filter_upwards [hΩ_open.mem_nhds hy] with z hz
    have hcomb : ψ₀ z • u z + ∑ x ∈ t, ψ x z • u z = (ψ₀ z + ∑ x ∈ t, ψ x z) • u z := by
      rw [add_smul, Finset.sum_smul]
    rw [hcomb, hsum z (subset_closure hz), one_smul]
  have hdiff_0 : DifferentiableAt ℝ (fun z ↦ ψ₀ z • u z) y :=
    (hψ₀.differentiable (by simp) y).smul (hu.differentiable (by simp) y)
  have hdiff_x : ∀ x ∈ t, DifferentiableAt ℝ (fun z ↦ ψ x z • u z) y := fun x hx ↦
    ((hψ x hx).differentiable (by simp) y).smul (hu.differentiable (by simp) y)
  have hfd_eq : fderiv ℝ u y =
      fderiv ℝ (fun z ↦ ψ₀ z • u z) y + ∑ x ∈ t, fderiv ℝ (fun z ↦ ψ x z • u z) y := by
    rw [hev.fderiv_eq, fderiv_fun_add hdiff_0 (DifferentiableAt.fun_sum hdiff_x),
      fderiv_fun_sum hdiff_x]
  rw [hfd_eq]
  have h1 := eucHsSq_add_le (fderiv ℝ (fun z ↦ ψ₀ z • u z) y)
    (∑ x ∈ t, fderiv ℝ (fun z ↦ ψ x z • u z) y)
  have h2 := hsNormSq_finset_sum_le t (fun x ↦ fderiv ℝ (fun z ↦ ψ x z • u z) y)
  have h2' : 2 * eucHsSq (∑ x ∈ t, fderiv ℝ (fun z ↦ ψ x z • u z) y) ≤
      2 * (t.card : ℝ) * ∑ x ∈ t, eucHsSq (fderiv ℝ (fun z ↦ ψ x z • u z) y) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  linarith only [h1, h2']

private theorem smooth_korn_bound_of_partition
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {Ω : Set V} (hΩ_open : IsOpen Ω) {C_epi M_ψ : ℝ} (hCepi_pos : 0 < C_epi)
    {t : Finset V} {ψ₀ : V → ℝ} {ψ : V → V → ℝ}
    (hψ₀_cd : ContDiff ℝ ∞ ψ₀) (hψ₀_rng : range ψ₀ ⊆ Icc 0 1)
    (hψ₀_cpt : HasCompactSupport ψ₀) (hψ₀_supp : tsupport ψ₀ ⊆ Ω)
    (hψ_cd : ∀ x ∈ t, ContDiff ℝ ∞ (ψ x)) (hψ_rng : ∀ x ∈ t, range (ψ x) ⊆ Icc 0 1)
    (hψ_cpt : ∀ x ∈ t, HasCompactSupport (ψ x))
    (hsum : ∀ z ∈ closure Ω, ψ₀ z + ∑ x ∈ t, ψ x z = 1)
    (hDψ₀_bd : ∀ y, ‖fderiv ℝ ψ₀ y‖ ≤ M_ψ)
    (hDψ_bd : ∀ x ∈ t, ∀ y, ‖fderiv ℝ (ψ x) y‖ ≤ M_ψ)
    {u : V → V} (hu : ContDiff ℝ ∞ u) (hcpt : HasCompactSupport u)
    (hvx_korn : ∀ x ∈ t, ∫ y in Ω, eucHsSq (fderiv ℝ (fun z ↦ ψ x z • u z) y) ≤
      C_epi * ∫ y in Ω, eucHsSq (symPartL (fderiv ℝ (fun z ↦ ψ x z • u z) y))) :
    ∫ y in Ω, eucHsSq (fderiv ℝ u y) ≤
      max (8 + 4 * (t.card : ℝ) ^ 2 * C_epi) ((8 + 4 * (t.card : ℝ) ^ 2 * C_epi) * M_ψ ^ 2) *
        ((∫ y in Ω, eucHsSq (symPartL (fderiv ℝ u y))) + ∫ y in Ω, ‖u y‖ ^ 2) := by
  have hfd_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hint_sym : IntegrableOn (fun y : V ↦ eucHsSq (symPartL (fderiv ℝ u y))) Ω volume :=
    ((continuous_eucHsSq.comp (symPartL.continuous.comp hfd_cont)).integrable_of_hasCompactSupport
      ((hcpt.fderiv ℝ).comp_left (g := fun T : V →L[ℝ] V ↦ eucHsSq (symPartL T))
        (by rw [map_zero, eucHsSq_zero]))).integrableOn
  have hu2_cont : Continuous (fun y : V ↦ ‖u y‖ ^ 2) := (continuous_pow 2).comp hu.continuous.norm
  have hu2_cpt : HasCompactSupport (fun y : V ↦ ‖u y‖ ^ 2) :=
    hcpt.comp_left (g := fun w : V ↦ ‖w‖ ^ 2) (by rw [norm_zero, zero_pow two_ne_zero])
  have hint_u2 : IntegrableOn (fun y : V ↦ ‖u y‖ ^ 2) Ω volume :=
    (hu2_cont.integrable_of_hasCompactSupport hu2_cpt).integrableOn
  have hint_Du : IntegrableOn (fun y : V ↦ eucHsSq (fderiv ℝ u y)) Ω volume :=
    ((continuous_eucHsSq.comp hfd_cont).integrable_of_hasCompactSupport
      ((hcpt.fderiv ℝ).comp_left (g := fun T : V →L[ℝ] V ↦ eucHsSq T) eucHsSq_zero)).integrableOn
  have hint_v₀ := (integrableOn_hsNormSq_fderiv_smul (Ω := Ω) hu hψ₀_cd hψ₀_cpt).1
  have hint_vx : ∀ x ∈ t, IntegrableOn
      (fun y : V ↦ eucHsSq (fderiv ℝ (fun z ↦ ψ x z • u z) y)) Ω volume :=
    fun x hx ↦ (integrableOn_hsNormSq_fderiv_smul (Ω := Ω) hu (hψ_cd x hx) (hψ_cpt x hx)).1
  have hint_sum := integrable_finsetSum t hint_vx
  have hstep1 : ∫ y in Ω, eucHsSq (fderiv ℝ u y) ≤
      2 * (∫ y in Ω, eucHsSq (fderiv ℝ (fun z ↦ ψ₀ z • u z) y)) +
        2 * (t.card : ℝ) *
          ∑ x ∈ t, ∫ y in Ω, eucHsSq (fderiv ℝ (fun z ↦ ψ x z • u z) y) := by
    have hrhs : IntegrableOn (fun y : V ↦
        2 * eucHsSq (fderiv ℝ (fun z ↦ ψ₀ z • u z) y) +
          2 * (t.card : ℝ) * ∑ x ∈ t, eucHsSq (fderiv ℝ (fun z ↦ ψ x z • u z) y)) Ω volume :=
      (hint_v₀.const_mul 2).add (hint_sum.const_mul (2 * (t.card : ℝ)))
    have h := setIntegral_mono_on hint_Du hrhs hΩ_open.measurableSet fun y hy ↦
      hsNormSq_fderiv_le_partition_sum hΩ_open hψ₀_cd hψ_cd hsum hu hy
    rw [integral_add (hint_v₀.const_mul 2) (hint_sum.const_mul (2 * (t.card : ℝ))),
      integral_const_mul, integral_const_mul, integral_finsetSum t hint_vx] at h
    exact h
  have hv₀_final : ∫ y in Ω, eucHsSq (fderiv ℝ (fun z ↦ ψ₀ z • u z) y) ≤
      4 * (∫ y in Ω, eucHsSq (symPartL (fderiv ℝ u y))) +
        4 * M_ψ ^ 2 * ∫ y in Ω, ‖u y‖ ^ 2 := by
    have h1 : ∫ y in Ω, eucHsSq (fderiv ℝ (fun z ↦ ψ₀ z • u z) y) ≤
        2 * ∫ y in Ω, eucHsSq (symPartL (fderiv ℝ (fun z ↦ ψ₀ z • u z) y)) :=
      integral_hsNormSq_le_two_mul_symPart_of_tsupport_subset hΩ_open (hψ₀_cd.smul hu)
        hψ₀_cpt.smul_right ((tsupport_smul_subset_left ψ₀ u).trans hψ₀_supp)
    have h2 := integral_hsNormSq_symPartL_smul_le hΩ_open hu hint_sym hint_u2
      hψ₀_cd hψ₀_rng hψ₀_cpt hDψ₀_bd
    linarith only [h1, h2]
  have hvx_sum_final :
      ∑ x ∈ t, ∫ y in Ω, eucHsSq (fderiv ℝ (fun z ↦ ψ x z • u z) y) ≤
        (t.card : ℝ) * C_epi *
          (2 * (∫ y in Ω, eucHsSq (symPartL (fderiv ℝ u y))) +
            2 * M_ψ ^ 2 * ∫ y in Ω, ‖u y‖ ^ 2) := by
    have hterm : ∀ x ∈ t, ∫ y in Ω, eucHsSq (fderiv ℝ (fun z ↦ ψ x z • u z) y) ≤
        C_epi * (2 * (∫ y in Ω, eucHsSq (symPartL (fderiv ℝ u y))) +
          2 * M_ψ ^ 2 * ∫ y in Ω, ‖u y‖ ^ 2) := fun x hx ↦
      (hvx_korn x hx).trans (mul_le_mul_of_nonneg_left
        (integral_hsNormSq_symPartL_smul_le hΩ_open hu hint_sym hint_u2
          (hψ_cd x hx) (hψ_rng x hx) (hψ_cpt x hx) (hDψ_bd x hx)) hCepi_pos.le)
    exact (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc])
  exact partition_korn_algebra (Nat.cast_nonneg t.card)
    (setIntegral_nonneg hΩ_open.measurableSet fun _ _ ↦ eucHsSq_nonneg _)
    (setIntegral_nonneg hΩ_open.measurableSet fun _ _ ↦ sq_nonneg _)
    hstep1 hv₀_final hvx_sum_final (le_max_left _ _) (le_max_right _ _)

/-- **Smooth second Korn inequality on a bounded Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E)`**:
for every `u ∈ C^∞_c`, `∫_Ω ‖Du‖_HS² ≤ C (∫_Ω ‖sym(Du)‖_HS² + ∫_Ω ‖u‖²)`. -/
private theorem exists_smooth_korn_bound_of_isLipschitzDomainWith
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E),
      ContDiff ℝ ∞ u → HasCompactSupport u →
      ∫ y in Ω, eucHsSq (fderiv ℝ u y) ≤
        C * ((∫ y in Ω, eucHsSq (symPartL (fderiv ℝ u y))) + ∫ y in Ω, ‖u y‖ ^ 2) := by
  have hΩ_open : IsOpen Ω := ((Set.isLipschitzDomainWith_iff ..).mp hΩ).1
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, hchart, hψ₀, hψ, hsum⟩ :=
    hΩ.exists_contDiff_partitionOfUnity hb
  obtain ⟨C_epi, hCepi_pos, hepi⟩ := exists_epigraph_korn_bound E L
  obtain ⟨M₀, hM₀⟩ :=
    (hψ₀.1.continuous_fderiv (by simp)).bounded_above_of_compact_support (hψ₀.2.2.1.fderiv ℝ)
  have hMx_ex : ∀ x : WithLp 2 (ℝ × E),
      ∃ M : ℝ, 0 ≤ M ∧ (x ∈ t → ∀ y : WithLp 2 (ℝ × E), ‖fderiv ℝ (ψ x) y‖ ≤ M) := fun x ↦ by
    by_cases hx : x ∈ t
    · obtain ⟨M, hM⟩ := ((hψ x hx).1.continuous_fderiv (by simp)).bounded_above_of_compact_support
        ((hψ x hx).2.2.1.fderiv ℝ)
      exact ⟨max M 0, le_max_right _ _, fun _ y ↦ (hM y).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hx⟩
  choose Mx hMx_nn hMx_bd using hMx_ex
  let M_ψ : ℝ := max (max M₀ 0) (∑ x ∈ t, Mx x)
  have hDψ₀_bd : ∀ y : WithLp 2 (ℝ × E), ‖fderiv ℝ ψ₀ y‖ ≤ M_ψ := fun y ↦
    (hM₀ y).trans ((le_max_left M₀ 0).trans (le_max_left _ _))
  have hDψ_bd : ∀ x ∈ t, ∀ y : WithLp 2 (ℝ × E), ‖fderiv ℝ (ψ x) y‖ ≤ M_ψ := fun x hx y ↦
    (hMx_bd x hx y).trans
      ((Finset.single_le_sum (fun z _ ↦ hMx_nn z) hx).trans (le_max_right _ _))
  have hψ_supp : ∀ x ∈ t, tsupport (ψ x) ⊆ (e x) ⁻¹' normalCylinder (a x) (b x) := fun x hx ↦ by
    obtain ⟨_, _, hch, _⟩ := hchart x hx
    obtain ⟨_, hb_pos, _, _, _⟩ := (Set.isLipschitzChartWith_iff ..).mp hch
    exact (hψ x hx).2.2.2.trans
      (Set.preimage_mono (normalCylinder_mono (by nlinarith [L.coe_nonneg, hb_pos]) le_rfl))
  refine ⟨max (8 + 4 * (t.card : ℝ) ^ 2 * C_epi)
      ((8 + 4 * (t.card : ℝ) ^ 2 * C_epi) * M_ψ ^ 2),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), fun u hu hcpt ↦ ?_⟩
  exact smooth_korn_bound_of_partition hΩ_open hCepi_pos
    hψ₀.1 hψ₀.2.1 hψ₀.2.2.1 hψ₀.2.2.2 (fun x hx ↦ (hψ x hx).1) (fun x hx ↦ (hψ x hx).2.1)
    (fun x hx ↦ (hψ x hx).2.2.1) hsum hDψ₀_bd hDψ_bd hu hcpt fun x hx ↦
      integral_hsNormSq_le_of_chart_tsupport_subset hΩ_open hepi (hchart x hx).2.2.1
        ((hψ x hx).1.smul hu) (hψ x hx).2.2.1.smul_right
        ((tsupport_smul_subset_left (ψ x) u).trans (hψ_supp x hx))

end PartitionKorn

section KornSecond

private theorem korn_second_testFn_integrals {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ : Fin d → 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))), ℝ)) :
    let Φ := euclideanSplitEquiv hd
    let e := Φ.toAffineIsometryEquiv
    let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
      ⟨Φ '' (Ω : Set (EuclideanSpace ℝ (Fin d))), Φ.toHomeomorph.isOpenMap _ Ω.isOpen⟩
    let hΩΩ' : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Ω' : Set _) :=
      (e.injective.preimage_image _).symm
    let emb : SobolevH1Vec Ω := WithLp.toLp 2 fun i : Fin d ↦
      W1p.compAffineIsometryEquivL e hΩΩ'
        (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i)))
    let u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
      fun z ↦ Φ (WithLp.toLp 2 fun i : Fin d ↦ (ψ i : _ → ℝ) z)
    ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      ‖sobolevH1VecValueL emb‖ ^ 2 = ∫ z in (Ω' : Set _), ‖u z‖ ^ 2 ∧
      ‖sobolevGradL emb‖ ^ 2 = ∫ z in (Ω' : Set _), eucHsSq (fderiv ℝ u z) ∧
      ‖sobolevSymmStrainL emb‖ ^ 2 = ∫ z in (Ω' : Set _), eucHsSq (symPartL (fderiv ℝ u z)) := by
  intro Φ e Ω' hΩΩ' emb u
  let b : OrthonormalBasis (Fin d) ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).map Φ
  have hb_apply : ∀ i : Fin d, b i = Φ (EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
    simp [b, EuclideanSpace.basisFun_apply]
  have hu_inner : ∀ (i : Fin d) z, ⟪b i, u z⟫_ℝ = (ψ i : _ → ℝ) z := fun i z ↦ by
    rw [hb_apply i]
    dsimp only [u]
    rw [Φ.inner_map_map, EuclideanSpace.inner_single_left]
    simp
  have hu_cd : ContDiff ℝ ∞ u := by
    have hcoord : ContDiff ℝ ∞ (fun z ↦ WithLp.toLp 2 fun i : Fin d ↦ (ψ i : _ → ℝ) z) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr fun i ↦ (ψ i).contDiff)
    exact Φ.toContinuousLinearMap.contDiff.comp hcoord
  have hu_cpt : HasCompactSupport u := by
    have hsupp : Function.support u ⊆ ⋃ i : Fin d, tsupport (ψ i : _ → ℝ) := fun z hz ↦ by
      by_contra hnot
      rw [Set.mem_iUnion] at hnot
      push Not at hnot
      apply hz
      dsimp only [u]
      have hzero : (WithLp.toLp 2 fun i : Fin d ↦ (ψ i : _ → ℝ) z) = 0 :=
        PiLp.ext fun i ↦ by
          simpa only [WithLp.ofLp_toLp, PiLp.zero_apply] using
            image_eq_zero_of_notMem_tsupport (hnot i)
      rw [hzero, map_zero]
    exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun i ↦ (ψ i).hasCompactSupport.isCompact) hsupp
  have hDu_inner : ∀ (i j : Fin d) z,
      ⟪b i, fderiv ℝ u z (b j)⟫_ℝ = ⟪∇ (ψ i : _ → ℝ) z, b j⟫_ℝ := fun i j z ↦ by
    have h1 : HasFDerivAt (fun ζ ↦ ⟪b i, u ζ⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ u z)) z :=
      (innerSL ℝ (b i)).hasFDerivAt.comp z (hu_cd.differentiable (by simp) z).hasFDerivAt
    have heq : (fun ζ ↦ ⟪b i, u ζ⟫_ℝ) = (ψ i : _ → ℝ) := funext (hu_inner i)
    rw [heq] at h1
    have hval := congrArg (fun F : StrongDual ℝ _ ↦ F (b j)) h1.fderiv
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hval
    rw [← hval]
    have hg := congrArg (fun F : StrongDual ℝ _ ↦ F (b j))
      (toDual_gradient (f := (ψ i : _ → ℝ)) (x := z))
    rw [InnerProductSpace.toDual_apply_apply] at hg
    exact hg.symm
  have hmp : MeasurePreserving Φ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set _)) := by
    have h1 := e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    rwa [hΩΩ'.symm] at h1
  have hemb_mp : MeasurableEmbedding Φ := Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hval_ae : ∀ i : Fin d,
      W1p.value (emb i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ (ψ i : _ → ℝ) (Φ x) := fun i ↦ by
    have h1 := W1p.value_compAffineIsometryEquivL_ae e hΩΩ'
      (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i)))
    have h2 := W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i))
    have h3 : W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i)) =ᵐ[volume.restrict (Ω' : Set _)]
        (ψ i : _ → ℝ) :=
      (W1p.value_ofTestFunctionₗ_top_ae (p := 2) (ψ i)).filter_mono
        (Measure.ae_le_iff_absolutelyContinuous.mpr Measure.restrict_le_self.absolutelyContinuous)
    exact h1.trans (hmp.quasiMeasurePreserving.ae (h2.trans h3))
  have hgrad_ae : ∀ i : Fin d,
      W1p.gradient (emb i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ Φ.symm (∇ (ψ i : _ → ℝ) (Φ x)) := fun i ↦ by
    have h1 := W1p.gradient_compAffineIsometryEquivL_ae e hΩΩ'
      (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i)))
    have h2 := W1p.gradient_restrictL_ae (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i))
    have h3 : W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i)) =ᵐ[volume.restrict (Ω' : Set _)]
        ∇ (ψ i : _ → ℝ) :=
      (W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) (ψ i)).filter_mono
        (Measure.ae_le_iff_absolutelyContinuous.mpr Measure.restrict_le_self.absolutelyContinuous)
    filter_upwards [h1, hmp.quasiMeasurePreserving.ae (h2.trans h3)] with x hx1 hx2
    simpa [e] using hx1.trans (congrArg Φ.symm hx2)
  have hpart_ae : ∀ i j : Fin d,
      w1pPartialDerivL j (emb i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ⟪b i, fderiv ℝ u (Φ x) (b j)⟫_ℝ := fun i j ↦ by
    filter_upwards [w1pPartialDerivL_apply_ae j (emb i), hgrad_ae i] with x hx1 hx2
    rw [hx1, hx2, hDu_inner i j (Φ x), hb_apply j]
    simpa using (Φ.inner_map_map (Φ.symm (∇ (ψ i : _ → ℝ) (Φ x)))
      (EuclideanSpace.single j (1 : ℝ))).symm
  have hL2_eq : ‖sobolevH1VecValueL emb‖ ^ 2 = ∫ z in (Ω' : Set _), ‖u z‖ ^ 2 := by
    rw [norm_sobolevH1VecValueL_sq_eq]
    have hterm (i : Fin d) : ‖W1p.value (emb i)‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ((ψ i : _ → ℝ) (Φ x)) ^ 2 := by
      rw [← W1p.integral_value_sq_eq_norm_value_sq]
      exact integral_congr_ae ((hval_ae i).mono fun x hx ↦ by dsimp only; rw [hx])
    simp_rw [hterm]
    have hint (i : Fin d) :
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ((ψ i : _ → ℝ) (Φ x)) ^ 2)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.memLp (W1p.value (emb i))).norm.integrable_sq).congr
        ((hval_ae i).mono fun x hx ↦ by simp [hx, Real.norm_eq_abs, sq_abs])
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin d, ((ψ i : _ → ℝ) (Φ x)) ^ 2 = ‖u (Φ x)‖ ^ 2 := fun x ↦ by
      simp_rw [← hu_inner _ (Φ x)]
      exact b.sum_sq_inner_right (u (Φ x))
    simp_rw [hpt]
    exact hmp.integral_comp hemb_mp (fun z ↦ ‖u z‖ ^ 2)
  have hgrad_eq : ‖sobolevGradL emb‖ ^ 2 = ∫ z in (Ω' : Set _), eucHsSq (fderiv ℝ u z) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm (i : Fin d) : ‖sobolevGradL emb i‖ ^ 2 =
        ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪b i, fderiv ℝ u (Φ x) (b j)⟫_ℝ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sobolevGradL_apply, ← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae
        ((hpart_ae i j).mono fun x hx ↦ by simp [hx, Real.norm_eq_abs, sq_abs])
    simp_rw [hterm]
    have hint (i j : Fin d) :
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪b i, fderiv ℝ u (Φ x) (b j)⟫_ℝ ^ 2)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.memLp (w1pPartialDerivL j (emb i))).norm.integrable_sq).congr
        ((hpart_ae i j).mono fun x hx ↦ by simp [hx, Real.norm_eq_abs, sq_abs])
    have hsum_int :
        ∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪b i, fderiv ℝ u (Φ x) (b j)⟫_ℝ ^ 2 =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ∑ i : Fin d, ∑ j : Fin d, ⟪b i, fderiv ℝ u (Φ x) (b j)⟫_ℝ ^ 2 := by
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
      exact Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
    rw [hsum_int]
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin d, ∑ j : Fin d, ⟪b i, fderiv ℝ u (Φ x) (b j)⟫_ℝ ^ 2 =
          eucHsSq (fderiv ℝ u (Φ x)) := fun x ↦ by
      rw [Finset.sum_comm, hsNormSq_eq_sum_orthonormalBasis b]
      exact Finset.sum_congr rfl fun j _ ↦ b.sum_sq_inner_right _
    simp_rw [hpt]
    exact hmp.integral_comp hemb_mp (fun z ↦ eucHsSq (fderiv ℝ u z))
  have hsym_eq : ‖sobolevSymmStrainL emb‖ ^ 2 =
      ∫ z in (Ω' : Set _), eucHsSq (symPartL (fderiv ℝ u z)) := by
    have hstrain_ae (i j : Fin d) :
        sobolevSymmStrainL emb i j =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ ⟪b i, symPartL (fderiv ℝ u (Φ x)) (b j)⟫_ℝ := by
      rw [sobolevSymmStrainL_apply]
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
          (w1pPartialDerivL j (emb i) + w1pPartialDerivL i (emb j)),
        Lp.coeFn_add (w1pPartialDerivL j (emb i)) (w1pPartialDerivL i (emb j)),
        hpart_ae i j, hpart_ae j i] with x hsm hadd hij hji
      rw [hsm, Pi.smul_apply, hadd, Pi.add_apply, hij, hji, smul_eq_mul,
        real_inner_comm (symPartL (fderiv ℝ u (Φ x)) (b j)) (b i), symPartL_inner,
        real_inner_comm (fderiv ℝ u (Φ x) (b j)) (b i)]
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm (i : Fin d) : ‖sobolevSymmStrainL emb i‖ ^ 2 =
        ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪b i, symPartL (fderiv ℝ u (Φ x)) (b j)⟫_ℝ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae
        ((hstrain_ae i j).mono fun x hx ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs, hx])
    simp_rw [hterm]
    have hint (i j : Fin d) :
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
            ⟪b i, symPartL (fderiv ℝ u (Φ x)) (b j)⟫_ℝ ^ 2)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.memLp (sobolevSymmStrainL emb i j)).norm.integrable_sq).congr
        ((hstrain_ae i j).mono fun x hx ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs, hx])
    have hsum_int :
        ∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪b i, symPartL (fderiv ℝ u (Φ x)) (b j)⟫_ℝ ^ 2 =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ∑ i : Fin d, ∑ j : Fin d, ⟪b i, symPartL (fderiv ℝ u (Φ x)) (b j)⟫_ℝ ^ 2 := by
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
      exact Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
    rw [hsum_int]
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin d, ∑ j : Fin d, ⟪b i, symPartL (fderiv ℝ u (Φ x)) (b j)⟫_ℝ ^ 2 =
          eucHsSq (symPartL (fderiv ℝ u (Φ x))) := fun x ↦ by
      rw [Finset.sum_comm, hsNormSq_eq_sum_orthonormalBasis b]
      exact Finset.sum_congr rfl fun j _ ↦ b.sum_sq_inner_right _
    simp_rw [hpt]
    exact hmp.integral_comp hemb_mp (fun z ↦ eucHsSq (symPartL (fderiv ℝ u z)))
  exact ⟨hu_cd, hu_cpt, hL2_eq, hgrad_eq, hsym_eq⟩

private theorem korn_sq_to_norm_bound {u g s v C₀ : ℝ}
    (hC₀ : 0 < C₀) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hu2 : u ^ 2 = v ^ 2 + g ^ 2) (hg2 : g ^ 2 ≤ C₀ * (s ^ 2 + v ^ 2)) :
    u ≤ Real.sqrt (C₀ + 1) * (s + v) := by
  have hC_pos : 0 < Real.sqrt (C₀ + 1) := Real.sqrt_pos.mpr (by linarith)
  refine le_of_sq_le_sq ?_ (mul_nonneg hC_pos.le (add_nonneg hs hv))
  rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ C₀ + 1), hu2]
  nlinarith [sq_nonneg s, mul_nonneg hs hv]

/-- **standard Lean axioms Second Korn Inequality on Bounded Lipschitz Domains**: for every
bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`0 < d`), there exists `C > 0` depending only on `Ω` such that
`‖u‖ ≤ C * (‖sobolevSymmStrainL u‖ + ‖sobolevH1VecValueL u‖)` for all `u ∈ H¹(Ω; ℝ^d)`. -/
theorem korn_second_inequality_aux {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH1Vec Ω,
      ‖u‖ ≤ C * (‖sobolevSymmStrainL u‖ + ‖sobolevH1VecValueL u‖) := by
  let Φ := euclideanSplitEquiv hd
  let e := Φ.toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨Φ '' (Ω : Set (EuclideanSpace ℝ (Fin d))), Φ.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  obtain ⟨L, hΩ'_lip, hΩ'_bdd⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  obtain ⟨C₀, hC₀_pos, hsmooth⟩ :=
    exists_smooth_korn_bound_of_isLipschitzDomainWith hΩ'_lip hΩ'_bdd
  let C : ℝ := Real.sqrt (C₀ + 1)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by linarith)
  refine ⟨C, hC_pos, ?_⟩
  have hΩΩ' : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Ω' : Set _) :=
    (e.injective.preimage_image _).symm
  have hΩ'Ω : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    e.toEquiv.image_eq_preimage_symm _
  let pull : W1p volume Ω' 2 →L[ℝ] W1p volume Ω 2 := W1p.compAffineIsometryEquivL e hΩΩ'
  let rest : 𝓓((⊤ : Opens _), ℝ) → W1p volume Ω' 2 := fun φ ↦
    W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  let emb1 : 𝓓((⊤ : Opens _), ℝ) → W1p volume Ω 2 := fun φ ↦ pull (rest φ)
  let emb : (Fin d → 𝓓((⊤ : Opens _), ℝ)) → SobolevH1Vec Ω := fun ψ ↦
    WithLp.toLp 2 (fun i : Fin d ↦ emb1 (ψ i))
  have hemb_bound : ∀ ψ,
      ‖emb ψ‖ ≤ C * (‖sobolevSymmStrainL (emb ψ)‖ + ‖sobolevH1VecValueL (emb ψ)‖) := fun ψ ↦ by
    obtain ⟨hu_cd, hu_cpt, hL2_eq, hgrad_eq, hsym_eq⟩ := korn_second_testFn_integrals hd (Ω := Ω) ψ
    have hkorn_sq : ‖sobolevGradL (emb ψ)‖ ^ 2 ≤
        C₀ * (‖sobolevSymmStrainL (emb ψ)‖ ^ 2 + ‖sobolevH1VecValueL (emb ψ)‖ ^ 2) := by
      rw [hgrad_eq, hsym_eq, hL2_eq]
      exact hsmooth _ hu_cd hu_cpt
    exact korn_sq_to_norm_bound hC₀_pos (norm_nonneg _) (norm_nonneg _)
      (norm_sobolevH1Vec_sq_eq (emb ψ)) hkorn_sq
  have hpull_surj : Function.Surjective pull := fun v ↦
    ⟨W1p.compAffineIsometryEquivL e.symm hΩ'Ω v,
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e.symm hΩ'Ω hΩΩ' v⟩
  have hemb1_dense : DenseRange emb1 :=
    hpull_surj.denseRange.comp
      (W1p.denseRange_restrictL_ofTestFunctionₗ_top (by simp) hΩ'_lip hΩ'_bdd) pull.continuous
  have hemb_dense : DenseRange emb := by
    have hpi : DenseRange (Pi.map fun _ : Fin d ↦ emb1) := DenseRange.piMap fun _ ↦ hemb1_dense
    have htoLp_surj : Function.Surjective (WithLp.toLp (2 : ℝ≥0∞) (V := Fin d → W1p volume Ω 2)) :=
      (WithLp.equiv 2 (Fin d → W1p volume Ω 2)).symm.surjective
    exact htoLp_surj.denseRange.comp hpi (PiLp.continuous_toLp 2 _)
  have hclosed : IsClosed {u : SobolevH1Vec Ω |
      ‖u‖ ≤ C * (‖sobolevSymmStrainL u‖ + ‖sobolevH1VecValueL u‖)} :=
    isClosed_le continuous_norm
      (continuous_const.mul ((sobolevSymmStrainL.continuous.norm).add
        (sobolevH1VecValueL.continuous.norm)))
  exact fun u ↦ hclosed.closure_subset_iff.mpr (Set.range_subset_iff.mpr hemb_bound) (hemb_dense u)

end KornSecond

end TauCeti.PDE
