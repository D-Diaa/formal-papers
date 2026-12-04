module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.WeakDerivative
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij

import PaperLib.Analysis.LipschitzMaxwellRegularity.GraphCurlModel
import PaperLib.Analysis.LipschitzMaxwellRegularity.GraphCurlReflection
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Global $\mathbf{H}(\mathrm{curl})$ Extension Operator on Bounded Lipschitz Domains

This module constructs a bounded linear $\mathbf{H}(\mathrm{curl})$ extension operator from any
bounded Lipschitz domain $\Omega \subset \mathbb{R}^3$ to all of $\mathbb{R}^3$ by combining:
1. a smooth partition of unity subordinate to $\Omega$ and finitely many boundary chart balls
   $B(z_i, r_0 / 8)$ covering $\partial\Omega$,
2. zero-extension for the interior component supported in $\Omega$,
3. rigid-motion $\mathbf{H}(\mathrm{curl})$ pushforward/pullback (handling both $\det Q = \pm 1$)
   together with the local Lipschitz graph Piola reflection extension
   `MeasureTheory.exists_graph_hCurl_extension`.

## Main declarations

* `MeasureTheory.exists_hCurl_extension`: global $\mathbf{H}(\mathrm{curl})$ extension from a
  bounded Lipschitz domain $\Omega \subset \mathbb{R}^3$ to $\mathbb{R}^3$.
-/

@[expose] public section

namespace MeasureTheory

section CurlExtension

open Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

/-! ### Basic Measure-Theoretic and Vector-Calculus Helpers -/

private lemma locallyIntegrableOn_of_memLp {Ω : Set Euclid3} {f : Euclid3 → Vec3C}
    (hf : MemLp f 2 (volume.restrict Ω)) : LocallyIntegrableOn f Ω volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable one_le_two)

private lemma integrable_inner_of_memLp {μ : Measure Euclid3} {f g : Euclid3 → Vec3C}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℂ) μ :=
  (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
    ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun _ ⟨h1, h2⟩ ↦ by simp [h1, h2])

private lemma hasWeakCurlOn_mono {Ω₁ Ω₂ : Set Euclid3} (hsub : Ω₁ ⊆ Ω₂)
    {u w : Euclid3 → Vec3C} (hcurl : HasWeakCurlOn Ω₂ u w) :
    HasWeakCurlOn Ω₁ u w := by
  refine ⟨hcurl.1.mono_set hsub, hcurl.2.1.mono_set hsub, fun Φ hΦ ↦ ?_⟩
  have hΦ₂ : IsSmoothCompactVec3TestOn Ω₂ Φ := fun j ↦
    ⟨⟨(hΦ j).1.1, (hΦ j).1.2.1, (hΦ j).1.2.2.trans hsub⟩,
      ⟨(hΦ j).2.1, (hΦ j).2.2.1, (hΦ j).2.2.2.trans hsub⟩⟩
  have hΦ_zero : ∀ x ∉ Ω₁, Φ x = 0 := fun x hx ↦ by
    ext j
    exact Complex.ext
      (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (Φ y j).re) fun hm ↦
        hx ((hΦ j).1.2.2 hm))
      (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (Φ y j).im) fun hm ↦
        hx ((hΦ j).2.2.2 hm))
  have hcurlΦ_zero : ∀ x ∉ Ω₁, classicalCurlVec3C Φ x = 0 := fun x hx ↦ by
    have hpd (k j : Fin 3) : partialDerivComplex k (fun y ↦ Φ y j) x = 0 := by
      rw [partialDerivComplex_eq_re_add_I_im (contDiff_of_isSmoothCompactComplexTestOn (hΦ j))]
      have hre : partialDerivReal k (fun y ↦ (Φ y j).re) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hx ((tsupport_partialDerivReal_subset k _ hm) |> (hΦ j).1.2.2)
      have him : partialDerivReal k (fun y ↦ (Φ y j).im) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hx ((tsupport_partialDerivReal_subset k _ hm) |> (hΦ j).2.2.2)
      rw [hre, him]; simp
    ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.zero_apply,
      classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
      classicalCurlVec3C_apply_two, hpd, sub_self]
  have hl : (∫ x in Ω₁, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ) =
      ∫ x in Ω₂, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [hcurlΦ_zero x hx]).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [hcurlΦ_zero x fun h1 ↦ hx (hsub h1)]).symm
  have hr : (∫ x in Ω₁, ⟪w x, Φ x⟫_ℂ) = ∫ x in Ω₂, ⟪w x, Φ x⟫_ℂ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [hΦ_zero x hx]).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [hΦ_zero x fun h1 ↦ hx (hsub h1)]).symm
  rw [hl, hr]
  exact hcurl.2.2 Φ hΦ₂

private lemma hasWeakCurlOn_zero (Ω : Set Euclid3) :
    HasWeakCurlOn Ω (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ ↦ by simp⟩

private lemma hasWeakCurlOn_add {Ω : Set Euclid3} {u₁ w₁ u₂ w₂ : Euclid3 → Vec3C}
    (hu₁ : MemLp u₁ 2 (volume.restrict Ω)) (hw₁ : MemLp w₁ 2 (volume.restrict Ω))
    (hu₂ : MemLp u₂ 2 (volume.restrict Ω)) (hw₂ : MemLp w₂ 2 (volume.restrict Ω))
    (h₁ : HasWeakCurlOn Ω u₁ w₁) (h₂ : HasWeakCurlOn Ω u₂ w₂) :
    HasWeakCurlOn Ω (fun x ↦ u₁ x + u₂ x) (fun x ↦ w₁ x + w₂ x) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun Φ hΦ ↦ ?_⟩
  have hΦ_lp := memLp_of_isSmoothCompactVec3TestOn hΦ
  have hcurlΦ_lp := memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ
  have hl : (∫ x in Ω, ⟪u₁ x + u₂ x, classicalCurlVec3C Φ x⟫_ℂ) =
      (∫ x in Ω, ⟪u₁ x, classicalCurlVec3C Φ x⟫_ℂ) +
      (∫ x in Ω, ⟪u₂ x, classicalCurlVec3C Φ x⟫_ℂ) := by
    rw [← integral_add (integrable_inner_of_memLp hu₁ hcurlΦ_lp)
      (integrable_inner_of_memLp hu₂ hcurlΦ_lp)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_add_left])
  have hr : (∫ x in Ω, ⟪w₁ x + w₂ x, Φ x⟫_ℂ) =
      (∫ x in Ω, ⟪w₁ x, Φ x⟫_ℂ) + (∫ x in Ω, ⟪w₂ x, Φ x⟫_ℂ) := by
    rw [← integral_add (integrable_inner_of_memLp hw₁ hΦ_lp)
      (integrable_inner_of_memLp hw₂ hΦ_lp)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_add_left])
  rw [hl, hr, h₁.2.2 Φ hΦ, h₂.2.2 Φ hΦ]

private lemma lpNorm_add_le_of_memLp {μ : Measure Euclid3} {f g : Euclid3 → Vec3C}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    lpNorm (fun x ↦ f x + g x) 2 μ ≤ lpNorm f 2 μ + lpNorm g 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm]
  calc (eLpNorm (f + g) 2 μ).toReal
      ≤ (eLpNorm f 2 μ + eLpNorm g 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
          (eLpNorm_add_le one_le_two)
    _ = (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal :=
        ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne

private lemma hasWeakCurlOn_finset_sum {ι : Type*} (s : Finset ι) {Ω : Set Euclid3}
    (u w : ι → Euclid3 → Vec3C)
    (hu : ∀ i ∈ s, MemLp (u i) 2 (volume.restrict Ω))
    (hw : ∀ i ∈ s, MemLp (w i) 2 (volume.restrict Ω))
    (hcurl : ∀ i ∈ s, HasWeakCurlOn Ω (u i) (w i)) :
    MemLp (fun x ↦ ∑ i ∈ s, u i x) 2 (volume.restrict Ω) ∧
    MemLp (fun x ↦ ∑ i ∈ s, w i x) 2 (volume.restrict Ω) ∧
    HasWeakCurlOn Ω (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, w i x) ∧
    lpNorm (fun x ↦ ∑ i ∈ s, u i x) 2 (volume.restrict Ω) ≤
      ∑ i ∈ s, lpNorm (u i) 2 (volume.restrict Ω) ∧
    lpNorm (fun x ↦ ∑ i ∈ s, w i x) 2 (volume.restrict Ω) ≤
      ∑ i ∈ s, lpNorm (w i) 2 (volume.restrict Ω) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨by simp, by simp, ?_, ?_, ?_⟩
    · simpa using hasWeakCurlOn_zero Ω
    · simp
    · simp
  | cons a s ha ih =>
    obtain ⟨hu_s, hw_s, hc_s, hlu_s, hlw_s⟩ := ih
      (fun i hi ↦ hu i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hw i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hcurl i (Finset.mem_cons_of_mem hi))
    have hu_a := hu a (Finset.mem_cons_self a s)
    have hw_a := hw a (Finset.mem_cons_self a s)
    have hc_a := hcurl a (Finset.mem_cons_self a s)
    simp only [Finset.sum_cons]
    refine ⟨hu_a.add hu_s, hw_a.add hw_s, hasWeakCurlOn_add hu_a hw_a hu_s hw_s hc_a hc_s, ?_, ?_⟩
    · exact (lpNorm_add_le_of_memLp hu_a hu_s).trans (add_le_add_right hlu_s _)
    · exact (lpNorm_add_le_of_memLp hw_a hw_s).trans (add_le_add_right hlw_s _)

/-! ### Smooth Scalar Cutoff Product Rule and Zero Extension -/

private noncomputable def gradRealVec (χ : Euclid3 → ℝ) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 fun j ↦ partialDerivReal j χ x

private lemma gradRealVec_apply (χ : Euclid3 → ℝ) (x : Euclid3) (j : Fin 3) :
    gradRealVec χ x j = partialDerivReal j χ x := rfl

private lemma continuous_gradRealVec {χ : Euclid3 → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Continuous (gradRealVec χ) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (contDiff_partialDerivReal j hχ).continuous)

private lemma gradRealVec_eq_zero_of_notMem_tsupport {χ : Euclid3 → ℝ} {x : Euclid3}
    (hx : x ∉ tsupport χ) : gradRealVec χ x = 0 := by
  ext j
  rw [gradRealVec_apply, PiLp.zero_apply]
  exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_partialDerivReal_subset j χ hm)

private lemma exists_bound_of_continuous_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    {f : Euclid3 → F} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Euclid3, ‖f x‖ ≤ B := by
  obtain ⟨C, hC⟩ := hf_cs.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left C 0)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right C 0

private lemma inner_crossVec3C_real_right (a : Euclid3) (u v : Vec3C) :
    ⟪u, crossVec3C (realToVec3C a) v⟫_ℂ = -⟪crossVec3C (realToVec3C a) u, v⟫_ℂ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two, realToVec3C_apply,
    map_sub, map_mul, Complex.conj_ofReal]
  ring

private lemma classicalCurlVec3C_smul_real {χ : Euclid3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {Φ : Euclid3 → Vec3C} (hΦ : ContDiff ℝ ∞ Φ) (x : Euclid3) :
    classicalCurlVec3C (fun y ↦ (χ y : ℂ) • Φ y) x =
      (χ x : ℂ) • classicalCurlVec3C Φ x + crossVec3C (realToVec3C (gradRealVec χ x)) (Φ x) := by
  have hpd (k j : Fin 3) :
      partialDerivComplex k (fun y ↦ (χ y : ℂ) * Φ y j) x =
        (partialDerivReal k χ x : ℂ) * Φ x j +
          (χ x : ℂ) * partialDerivComplex k (fun y ↦ Φ y j) x := by
    have hχc : HasFDerivAt (fun y ↦ (χ y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hχ.differentiable (by simp) x).hasFDerivAt
    have hΦj_d : DifferentiableAt ℝ (fun y ↦ Φ y j) x :=
      (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp x
        (hΦ.differentiable (by simp) x)
    have hmul : HasFDerivAt (fun y ↦ (χ y : ℂ) * Φ y j)
        ((χ x : ℂ) • fderiv ℝ (fun y ↦ Φ y j) x +
          (Φ x j) • (Complex.ofRealCLM.comp (fderiv ℝ χ x))) x :=
      hχc.mul hΦj_d.hasFDerivAt
    have hfd := congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L (EuclideanSpace.single k 1)) hmul.fderiv
    change fderiv ℝ (fun y ↦ (χ y : ℂ) * Φ y j) x (EuclideanSpace.single k 1) = _
    rw [hfd]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      partialDerivReal_apply, partialDerivComplex_apply]
    ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      classicalCurlVec3C_apply_zero, crossVec3C_apply_zero, realToVec3C_apply, gradRealVec_apply,
      hpd]
    ring
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      classicalCurlVec3C_apply_one, crossVec3C_apply_one, realToVec3C_apply, gradRealVec_apply,
      hpd]
    ring
  · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      classicalCurlVec3C_apply_two, crossVec3C_apply_two, realToVec3C_apply, gradRealVec_apply,
      hpd]
    ring

private lemma isSmoothCompactVec3TestOn_smul_real {Ω : Set Euclid3} {χ : Euclid3 → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) {Φ : Euclid3 → Vec3C} (hΦ : IsSmoothCompactVec3TestOn Ω Φ) :
    IsSmoothCompactVec3TestOn Ω (fun y ↦ (χ y : ℂ) • Φ y) := by
  intro j
  have hre : (fun y ↦ (((χ y : ℂ) • Φ y) j).re) = fun y ↦ χ y * (Φ y j).re := by
    ext y; simp [PiLp.smul_apply]
  have him : (fun y ↦ (((χ y : ℂ) • Φ y) j).im) = fun y ↦ χ y * (Φ y j).im := by
    ext y; simp [PiLp.smul_apply]
  have hsub_mul (f : Euclid3 → ℝ) : tsupport (fun y ↦ χ y * f y) ⊆ tsupport f :=
    closure_minimal (fun y hy ↦ subset_tsupport f fun h0 ↦ hy (by simp [h0])) (isClosed_tsupport f)
  rw [isSmoothCompactComplexTestOn_iff, hre, him]
  refine ⟨⟨HasCompactSupport.of_support_subset_isCompact (hΦ j).1.1.isCompact
      ((subset_tsupport _).trans (hsub_mul _)), hχ_cd.mul (hΦ j).1.2.1,
      (hsub_mul _).trans (hΦ j).1.2.2⟩,
    ⟨HasCompactSupport.of_support_subset_isCompact (hΦ j).2.1.isCompact
      ((subset_tsupport _).trans (hsub_mul _)), hχ_cd.mul (hΦ j).2.2.1,
      (hsub_mul _).trans (hΦ j).2.2.2⟩⟩

private lemma hasWeakCurlOn_smul_real {Ω : Set Euclid3} {χ : Euclid3 → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hχ_bd : ∀ x : Euclid3, |χ x| ≤ B₀) (hgχ_bd : ∀ x : Euclid3, ‖gradRealVec χ x‖ ≤ B₁)
    {v w : Euclid3 → Vec3C} (hv : MemLp v 2 (volume.restrict Ω))
    (hw : MemLp w 2 (volume.restrict Ω)) (hcurl : HasWeakCurlOn Ω v w) :
    let v' : Euclid3 → Vec3C := fun x ↦ (χ x : ℂ) • v x
    let w' : Euclid3 → Vec3C :=
      fun x ↦ (χ x : ℂ) • w x + crossVec3C (realToVec3C (gradRealVec χ x)) (v x)
    MemLp v' 2 (volume.restrict Ω) ∧ MemLp w' 2 (volume.restrict Ω) ∧
    HasWeakCurlOn Ω v' w' ∧
    lpNorm v' 2 (volume.restrict Ω) ≤ B₀ * lpNorm v 2 (volume.restrict Ω) ∧
    lpNorm w' 2 (volume.restrict Ω) ≤
      B₀ * lpNorm w 2 (volume.restrict Ω) + B₁ * lpNorm v 2 (volume.restrict Ω) := by
  intro v' w'
  have hχc_cont : Continuous (fun x : Euclid3 ↦ (χ x : ℂ)) :=
    Complex.continuous_ofReal.comp hχ_cd.continuous
  have hv'_aem : AEStronglyMeasurable v' (volume.restrict Ω) :=
    hχc_cont.aestronglyMeasurable.smul hv.aestronglyMeasurable
  have hw1_aem : AEStronglyMeasurable (fun x ↦ (χ x : ℂ) • w x) (volume.restrict Ω) :=
    hχc_cont.aestronglyMeasurable.smul hw.aestronglyMeasurable
  have hcross_aem : AEStronglyMeasurable
      (fun x ↦ crossVec3C (realToVec3C (gradRealVec χ x)) (v x)) (volume.restrict Ω) := by
    have ha (j : Fin 3) : AEStronglyMeasurable
        (fun x ↦ (realToVec3C (gradRealVec χ x)) j) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp (contDiff_partialDerivReal j hχ_cd).continuous
        ).aestronglyMeasurable
    have hvf (j : Fin 3) : AEStronglyMeasurable (fun x ↦ v x j) (volume.restrict Ω) :=
      (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
        hv.aestronglyMeasurable
    have hpi : AEMeasurable
        (fun x ↦ fun j : Fin 3 ↦ (crossVec3C (realToVec3C (gradRealVec χ x)) (v x)).ofLp j)
        (volume.restrict Ω) := by
      refine AEMeasurable.of_eval fun j ↦ ?_
      fin_cases j
      · exact ((ha 1).mul (hvf 2)).sub ((ha 2).mul (hvf 1)) |>.aemeasurable
      · exact ((ha 2).mul (hvf 0)).sub ((ha 0).mul (hvf 2)) |>.aemeasurable
      · exact ((ha 0).mul (hvf 1)).sub ((ha 1).mul (hvf 0)) |>.aemeasurable
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).measurable.comp_aemeasurable
      hpi).aestronglyMeasurable
  have hv'_lp : MemLp v' 2 (volume.restrict Ω) :=
    (hv.const_smul B₀).mono hv'_aem (Eventually.of_forall fun x ↦ by
      simp only [v', Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hB₀]
      exact mul_le_mul_of_nonneg_right (hχ_bd x) (norm_nonneg _))
  have hw1_lp : MemLp (fun x ↦ (χ x : ℂ) • w x) 2 (volume.restrict Ω) :=
    (hw.const_smul B₀).mono hw1_aem (Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB₀]
      exact mul_le_mul_of_nonneg_right (hχ_bd x) (norm_nonneg _))
  have hcross_lp : MemLp (fun x ↦ crossVec3C (realToVec3C (gradRealVec χ x)) (v x))
      2 (volume.restrict Ω) :=
    (hv.const_smul B₁).mono hcross_aem (Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB₁]
      calc ‖crossVec3C (realToVec3C (gradRealVec χ x)) (v x)‖
          ≤ ‖realToVec3C (gradRealVec χ x)‖ * ‖v x‖ := norm_crossVec3C_le _ _
        _ = ‖gradRealVec χ x‖ * ‖v x‖ := by rw [norm_realToVec3C]
        _ ≤ B₁ * ‖v x‖ := mul_le_mul_of_nonneg_right (hgχ_bd x) (norm_nonneg _))
  have hw'_lp : MemLp w' 2 (volume.restrict Ω) := hw1_lp.add hcross_lp
  have hbound_scale {f g : Euclid3 → Vec3C} {B : ℝ} (hB : 0 ≤ B)
      (hg_lp : MemLp g 2 (volume.restrict Ω))
      (hf_aem : AEStronglyMeasurable f (volume.restrict Ω))
      (hbd : ∀ x, ‖f x‖ ≤ B * ‖g x‖) :
      lpNorm f 2 (volume.restrict Ω) ≤ B * lpNorm g 2 (volume.restrict Ω) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    have he : eLpNorm f 2 (volume.restrict Ω) ≤
        ENNReal.ofReal B * eLpNorm g 2 (volume.restrict Ω) := by
      calc eLpNorm f 2 (volume.restrict Ω)
          ≤ eLpNorm (B • g) 2 (volume.restrict Ω) :=
            eLpNorm_mono hf_aem fun x ↦ by
              simpa [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB] using hbd x
        _ = ENNReal.ofReal B * eLpNorm g 2 (volume.restrict Ω) := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hB]
    calc (eLpNorm f 2 (volume.restrict Ω)).toReal
        ≤ (ENNReal.ofReal B * eLpNorm g 2 (volume.restrict Ω)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_lp.eLpNorm_lt_top.ne) he
      _ = B * (eLpNorm g 2 (volume.restrict Ω)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]
  have hv'_norm : lpNorm v' 2 (volume.restrict Ω) ≤ B₀ * lpNorm v 2 (volume.restrict Ω) :=
    hbound_scale hB₀ hv hv'_aem fun x ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hχ_bd x) (norm_nonneg _)
  have hw1_norm : lpNorm (fun x ↦ (χ x : ℂ) • w x) 2 (volume.restrict Ω) ≤
      B₀ * lpNorm w 2 (volume.restrict Ω) :=
    hbound_scale hB₀ hw hw1_aem fun x ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hχ_bd x) (norm_nonneg _)
  have hcross_norm : lpNorm (fun x ↦ crossVec3C (realToVec3C (gradRealVec χ x)) (v x)) 2
      (volume.restrict Ω) ≤ B₁ * lpNorm v 2 (volume.restrict Ω) :=
    hbound_scale hB₁ hv hcross_aem fun x ↦ by
      calc ‖crossVec3C (realToVec3C (gradRealVec χ x)) (v x)‖
          ≤ ‖realToVec3C (gradRealVec χ x)‖ * ‖v x‖ := norm_crossVec3C_le _ _
        _ = ‖gradRealVec χ x‖ * ‖v x‖ := by rw [norm_realToVec3C]
        _ ≤ B₁ * ‖v x‖ := mul_le_mul_of_nonneg_right (hgχ_bd x) (norm_nonneg _)
  have hw'_norm : lpNorm w' 2 (volume.restrict Ω) ≤
      B₀ * lpNorm w 2 (volume.restrict Ω) + B₁ * lpNorm v 2 (volume.restrict Ω) :=
    (lpNorm_add_le_of_memLp hw1_lp hcross_lp).trans (add_le_add hw1_norm hcross_norm)
  have hcurl' : HasWeakCurlOn Ω v' w' := by
    refine ⟨locallyIntegrableOn_of_memLp hv'_lp, locallyIntegrableOn_of_memLp hw'_lp,
      fun Φ hΦ ↦ ?_⟩
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      contDiff_piLp' 2 fun j ↦ contDiff_of_isSmoothCompactComplexTestOn (hΦ j)
    have hχΦ_test : IsSmoothCompactVec3TestOn Ω (fun y ↦ (χ y : ℂ) • Φ y) :=
      isSmoothCompactVec3TestOn_smul_real hχ_cd hΦ
    have hΦ_lp := memLp_of_isSmoothCompactVec3TestOn hΦ
    have hcurlχΦ_lp := memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hχΦ_test
    have h1 : (∫ x in Ω, ⟪v' x, classicalCurlVec3C Φ x⟫_ℂ) =
        (∫ x in Ω, ⟪v x, classicalCurlVec3C (fun y ↦ (χ y : ℂ) • Φ y) x⟫_ℂ) +
        (∫ x in Ω, ⟪crossVec3C (realToVec3C (gradRealVec χ x)) (v x), Φ x⟫_ℂ) := by
      rw [← integral_add (integrable_inner_of_memLp hv hcurlχΦ_lp)
        (integrable_inner_of_memLp hcross_lp hΦ_lp)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [v']
      rw [classicalCurlVec3C_smul_real hχ_cd hΦ_cd x, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, inner_crossVec3C_real_right]
      ring
    have h2 : (∫ x in Ω, ⟪w' x, Φ x⟫_ℂ) =
        (∫ x in Ω, ⟪w x, (χ x : ℂ) • Φ x⟫_ℂ) +
        (∫ x in Ω, ⟪crossVec3C (realToVec3C (gradRealVec χ x)) (v x), Φ x⟫_ℂ) := by
      rw [← integral_add
        (integrable_inner_of_memLp hw (memLp_of_isSmoothCompactVec3TestOn hχΦ_test))
        (integrable_inner_of_memLp hcross_lp hΦ_lp)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [w']
      rw [inner_add_left, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [h1, h2, hcurl.2.2 _ hχΦ_test]
  exact ⟨hv'_lp, hw'_lp, hcurl', hv'_norm, hw'_norm⟩

private lemma hasWeakCurlOn_zero_ext {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {u g : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) (hcurl : HasWeakCurlOn Ω u g)
    {K : Set Euclid3} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hu0 : ∀ x, x ∉ K → u x = 0) (hg0 : ∀ x, x ∉ K → g x = 0) :
    MemLp u 2 (volume.restrict (univ : Set Euclid3)) ∧
    MemLp g 2 (volume.restrict (univ : Set Euclid3)) ∧
    HasWeakCurlOn univ u g ∧
    lpNorm u 2 (volume.restrict (univ : Set Euclid3)) = lpNorm u 2 (volume.restrict Ω) ∧
    lpNorm g 2 (volume.restrict (univ : Set Euclid3)) = lpNorm g 2 (volume.restrict Ω) := by
  have hu_ind : Set.indicator Ω u = u := funext fun x ↦ by
    by_cases hx : x ∈ Ω
    · exact Set.indicator_of_mem hx u
    · rw [Set.indicator_of_notMem hx, hu0 x fun hK' ↦ hx (hKΩ hK')]
  have hg_ind : Set.indicator Ω g = g := funext fun x ↦ by
    by_cases hx : x ∈ Ω
    · exact Set.indicator_of_mem hx g
    · rw [Set.indicator_of_notMem hx, hg0 x fun hK' ↦ hx (hKΩ hK')]
  have hu_univ : MemLp u 2 (volume.restrict (univ : Set Euclid3)) := by
    rw [Measure.restrict_univ, ← hu_ind]
    exact (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hu
  have hg_univ : MemLp g 2 (volume.restrict (univ : Set Euclid3)) := by
    rw [Measure.restrict_univ, ← hg_ind]
    exact (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hg
  have hlu : lpNorm u 2 (volume.restrict (univ : Set Euclid3)) =
      lpNorm u 2 (volume.restrict Ω) := by
    rw [Measure.restrict_univ, ← toReal_eLpNorm, ← toReal_eLpNorm]
    conv_lhs => rw [← hu_ind]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet]
  have hlg : lpNorm g 2 (volume.restrict (univ : Set Euclid3)) =
      lpNorm g 2 (volume.restrict Ω) := by
    rw [Measure.restrict_univ, ← toReal_eLpNorm, ← toReal_eLpNorm]
    conv_lhs => rw [← hg_ind]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet]
  have hcurl_univ : HasWeakCurlOn univ u g := by
    refine ⟨locallyIntegrableOn_of_memLp hu_univ, locallyIntegrableOn_of_memLp hg_univ,
      fun Φ hΦ ↦ ?_⟩
    obtain ⟨η, hη_cd, -, hη_one, hη_cs, hη_sub⟩ := hK.exists_contDiff_cutoff hΩ hKΩ
    let Φ₀ : Euclid3 → Vec3C := fun x ↦ (η x : ℂ) • Φ x
    have hΦ₀_test : IsSmoothCompactVec3TestOn Ω Φ₀ := by
      intro j
      have hre : (fun y ↦ (Φ₀ y j).re) = fun y ↦ η y * (Φ y j).re := by
        ext y; simp [Φ₀, PiLp.smul_apply]
      have him : (fun y ↦ (Φ₀ y j).im) = fun y ↦ η y * (Φ y j).im := by
        ext y; simp [Φ₀, PiLp.smul_apply]
      have hsub_mul (f : Euclid3 → ℝ) : tsupport (fun y ↦ η y * f y) ⊆ tsupport η :=
        closure_minimal (fun y hy ↦ subset_tsupport η fun h0 ↦ hy (by simp [h0]))
          (isClosed_tsupport η)
      rw [isSmoothCompactComplexTestOn_iff, hre, him]
      exact ⟨⟨HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact
          ((subset_tsupport _).trans (hsub_mul _)), hη_cd.mul (hΦ j).1.2.1,
          (hsub_mul _).trans hη_sub⟩,
        ⟨HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact
          ((subset_tsupport _).trans (hsub_mul _)), hη_cd.mul (hΦ j).2.2.1,
          (hsub_mul _).trans hη_sub⟩⟩
    have hΦ₀_ev {x : Euclid3} (hx : x ∈ K) : Φ₀ =ᶠ[𝓝 x] Φ := by
      have hmem : η ⁻¹' {1} ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (hη_one hx)
      filter_upwards [hmem] with y hy
      have hy1 : η y = 1 := hy
      simp [Φ₀, hy1]
    have hcurlΦ₀_eq {x : Euclid3} (hx : x ∈ K) :
        classicalCurlVec3C Φ₀ x = classicalCurlVec3C Φ x := by
      have hpd (k j : Fin 3) :
          partialDerivComplex k (fun y ↦ Φ₀ y j) x = partialDerivComplex k (fun y ↦ Φ y j) x := by
        rw [partialDerivComplex_apply, partialDerivComplex_apply]
        have hevj : (fun y ↦ Φ₀ y j) =ᶠ[𝓝 x] (fun y ↦ Φ y j) :=
          (hΦ₀_ev hx).mono fun y hy ↦ congrArg (fun v : Vec3C ↦ v j) hy
        rw [hevj.fderiv_eq]
      ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
        classicalCurlVec3C_apply_two, hpd]
    have hl : (∫ x in univ, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ) =
        ∫ x in Ω, ⟪u x, classicalCurlVec3C Φ₀ x⟫_ℂ := by
      rw [Measure.restrict_univ,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hu0 x fun hK' ↦ hx (hKΩ hK'), inner_zero_left]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hxK : x ∈ K
      · rw [hcurlΦ₀_eq hxK]
      · simp [hu0 x hxK]
    have hr : (∫ x in univ, ⟪g x, Φ x⟫_ℂ) = ∫ x in Ω, ⟪g x, Φ₀ x⟫_ℂ := by
      rw [Measure.restrict_univ,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hg0 x fun hK' ↦ hx (hKΩ hK'), inner_zero_left]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hxK : x ∈ K
      · rw [(hΦ₀_ev hxK).self_of_nhds]
      · simp [hg0 x hxK]
    rw [hl, hr]
    exact hcurl.2.2 Φ₀ hΦ₀_test
  exact ⟨hu_univ, hg_univ, hcurl_univ, hlu, hlg⟩

/-! ### Orthogonal Matrix Algebra and Affine Isometry Pullback for $\mathbf{H}(\mathrm{curl})$ -/

private noncomputable def orthMat (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ Q (EuclideanSpace.single j 1) i

private lemma euclid3_eq_sum_single (x : Euclid3) :
    x = ∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [PiLp.smul_apply, EuclideanSpace.single]

private lemma inner_single_left_euclid3 (i : Fin 3) (v : Euclid3) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ = v i := by
  rw [PiLp.inner_apply]
  simp [EuclideanSpace.single]

private lemma orthMat_symm (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) :
    orthMat Q.symm = (orthMat Q)ᵀ := by
  ext i j
  change Q.symm (EuclideanSpace.single j 1) i = Q (EuclideanSpace.single i 1) j
  rw [← inner_single_left_euclid3 i, ← inner_single_left_euclid3 j]
  have h := Q.inner_map_map (EuclideanSpace.single i 1) (Q.symm (EuclideanSpace.single j 1))
  rw [Q.apply_symm_apply, real_inner_comm] at h
  exact h.symm

private lemma orthMat_transpose_mul (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) :
    (orthMat Q)ᵀ * orthMat Q = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := Q.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [PiLp.inner_apply, inner_single_left_euclid3] at h
  have hsum : (∑ k : Fin 3, (orthMat Q)ᵀ i k * orthMat Q k j) =
      ∑ k : Fin 3, inner ℝ (Q (EuclideanSpace.single i 1) k) (Q (EuclideanSpace.single j 1) k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [orthMat, mul_comm]
  rw [hsum, h]
  simp [EuclideanSpace.single]

private lemma orthMat_det_sq (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) : (orthMat Q).det ^ 2 = 1 := by
  have h := congrArg Matrix.det (orthMat_transpose_mul Q)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  linarith [sq (orthMat Q).det]

private lemma orthMat_abs_det (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) : |(orthMat Q).det| = 1 := by
  have hsq : |(orthMat Q).det| ^ 2 = 1 := by rw [sq_abs, orthMat_det_sq]
  nlinarith [abs_nonneg (orthMat Q).det]

private lemma orthMat_adjugate (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) :
    (orthMat Q).adjugate = (orthMat Q).det • (orthMat Q)ᵀ := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (orthMat Q)ᵀ * M)
    (Matrix.mul_adjugate (orthMat Q))
  rw [← Matrix.mul_assoc, orthMat_transpose_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one] at h
  exact h

private lemma realMatrixActVec3C_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3C) :
    realMatrixActVec3C (M * N) v = realMatrixActVec3C M (realMatrixActVec3C N v) := by
  ext i
  simp only [realMatrixActVec3C_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma realMatrixActVec3C_one (v : Vec3C) :
    realMatrixActVec3C (1 : Matrix (Fin 3) (Fin 3) ℝ) v = v := by
  ext i
  rw [realMatrixActVec3C_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma realMatrixActVec3C_smul_matrix (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3C) :
    realMatrixActVec3C (c • M) v = (c : ℂ) • realMatrixActVec3C M v := by
  ext i
  simp only [realMatrixActVec3C_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    PiLp.smul_apply, Finset.mul_sum, mul_assoc]

private lemma norm_realMatrixActVec3C_orthMat (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (v : Vec3C) :
    ‖realMatrixActVec3C (orthMat Q) v‖ = ‖v‖ := by
  have hsq : ‖realMatrixActVec3C (orthMat Q) v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : (‖realMatrixActVec3C (orthMat Q) v‖ ^ 2 : ℂ) =
        ⟪realMatrixActVec3C (orthMat Q) v, realMatrixActVec3C (orthMat Q) v⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have h2 : (‖v‖ ^ 2 : ℂ) = ⟪v, v⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have h3 : ⟪realMatrixActVec3C (orthMat Q) v, realMatrixActVec3C (orthMat Q) v⟫_ℂ =
        ⟪v, v⟫_ℂ := by
      rw [realMatrixActVec3C_inner_right, ← realMatrixActVec3C_mul, orthMat_transpose_mul,
        realMatrixActVec3C_one]
    exact_mod_cast (h1.trans h3).trans h2.symm
  nlinarith [norm_nonneg (realMatrixActVec3C (orthMat Q) v), norm_nonneg v]

private lemma continuous_realMatrixActVec3C (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (realMatrixActVec3C M) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp (continuous_pi fun i ↦ ?_)
  have hterm (j : Fin 3) : Continuous (fun v : Vec3C ↦ (M i j : ℂ) * v j) :=
    continuous_const.mul (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).continuous
  have hsum : (fun v : Vec3C ↦ ∑ j : Fin 3, (M i j : ℂ) * v j) =
      ((fun v ↦ (M i 0 : ℂ) * v 0) + fun v ↦ (M i 1 : ℂ) * v 1) +
        fun v ↦ (M i 2 : ℂ) * v 2 :=
    funext fun v ↦ Fin.sum_univ_three _
  rw [hsum]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

private lemma classicalCurlVec3C_pullback_affineIsom (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (b : Euclid3)
    {Φ : Euclid3 → Vec3C} (hΦ : ContDiff ℝ ∞ Φ) (x : Euclid3) :
    classicalCurlVec3C (fun y ↦ realMatrixActVec3C (orthMat Q)ᵀ (Φ (Q y + b))) x =
      ((orthMat Q).det : ℂ) •
        realMatrixActVec3C (orthMat Q)ᵀ (classicalCurlVec3C Φ (Q x + b)) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := orthMat Q
  let T : Euclid3 → Euclid3 := fun y ↦ Q y + b
  have hT_fderiv : HasFDerivAt T (Q.toContinuousLinearEquiv.toContinuousLinearMap) x :=
    Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const b
  have hcomp_pd (k r : Fin 3) :
      partialDerivComplex k (fun y ↦ Φ (T y) r) x =
        ∑ m : Fin 3, (A m k : ℂ) * partialDerivComplex m (fun z ↦ Φ z r) (T x) := by
    have hΦr_d : DifferentiableAt ℝ (fun z ↦ Φ z r) (T x) :=
      (((EuclideanSpace.proj r : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp (T x)
        (hΦ.differentiable (by simp) (T x))
    have hc := hΦr_d.hasFDerivAt.comp x hT_fderiv
    have hfd := congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L (EuclideanSpace.single k 1)) hc.fderiv
    change fderiv ℝ ((fun z ↦ Φ z r) ∘ T) x (EuclideanSpace.single k 1) = _
    rw [hfd]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe]
    conv_lhs => rw [euclid3_eq_sum_single (Q (EuclideanSpace.single k 1))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, Complex.real_smul]
    rfl
  have hΨ_pd (k j : Fin 3) :
      partialDerivComplex k (fun y ↦ realMatrixActVec3C Aᵀ (Φ (T y)) j) x =
        ∑ r : Fin 3, (A r j : ℂ) *
          ∑ m : Fin 3, (A m k : ℂ) * partialDerivComplex m (fun z ↦ Φ z r) (T x) := by
    have hfun : (fun y ↦ realMatrixActVec3C Aᵀ (Φ (T y)) j) =
        fun y ↦ ∑ r : Fin 3, (A r j : ℂ) * Φ (T y) r := by
      ext y; simp [realMatrixActVec3C_apply, Matrix.transpose_apply]
    have hdiff (r : Fin 3) : DifferentiableAt ℝ (fun y ↦ Φ (T y) r) x :=
      ((((EuclideanSpace.proj r : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp (T x)
        (hΦ.differentiable (by simp) (T x))).comp x hT_fderiv.differentiableAt
    have hsum_fd : HasFDerivAt (fun y ↦ ∑ r : Fin 3, (A r j : ℂ) * Φ (T y) r)
        (∑ r : Fin 3, (A r j : ℂ) • fderiv ℝ (fun y ↦ Φ (T y) r) x) x :=
      HasFDerivAt.fun_sum fun r _ ↦ (hdiff r).hasFDerivAt.const_smul (A r j : ℂ)
    rw [partialDerivComplex_apply, hfun, hsum_fd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← partialDerivComplex_apply, hcomp_pd k r]
  have hadj : ((orthMat Q).det : ℂ) •
      realMatrixActVec3C (orthMat Q)ᵀ (classicalCurlVec3C Φ (T x)) =
      realMatrixActVec3C A.adjugate (classicalCurlVec3C Φ (T x)) := by
    rw [← realMatrixActVec3C_smul_matrix, ← orthMat_adjugate Q]
  rw [hadj]
  change classicalCurlVec3C (fun y ↦ realMatrixActVec3C Aᵀ (Φ (T y))) x =
    realMatrixActVec3C A.adjugate (classicalCurlVec3C Φ (T x))
  ext i
  fin_cases i
  · rw [Fin.zero_eta, classicalCurlVec3C_apply_zero, hΨ_pd 1 2, hΨ_pd 2 1]
    simp [Matrix.adjugate_fin_three, Fin.sum_univ_three]
    ring
  · rw [Fin.mk_one, classicalCurlVec3C_apply_one, hΨ_pd 2 0, hΨ_pd 0 2]
    simp [Matrix.adjugate_fin_three, Fin.sum_univ_three]
    ring
  · have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    rw [h2, classicalCurlVec3C_apply_two, hΨ_pd 0 1, hΨ_pd 1 0]
    simp [Matrix.adjugate_fin_three, Fin.sum_univ_three]
    ring

private lemma hasWeakCurlOn_pushforward_affineIsom (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (b : Euclid3)
    {U : Set Euclid3} (hU_meas : MeasurableSet U) {u w : Euclid3 → Vec3C}
    (hu : MemLp u 2 (volume.restrict U)) (hw : MemLp w 2 (volume.restrict U))
    (hcurl : HasWeakCurlOn U u w) :
    let T : Euclid3 → Euclid3 := fun x ↦ Q x + b
    let Tinv : Euclid3 → Euclid3 := fun y ↦ Q.symm (y - b)
    let V : Set Euclid3 := T '' U
    let u' : Euclid3 → Vec3C := fun y ↦ realMatrixActVec3C (orthMat Q) (u (Tinv y))
    let w' : Euclid3 → Vec3C :=
      fun y ↦ ((orthMat Q).det : ℂ) • realMatrixActVec3C (orthMat Q) (w (Tinv y))
    MemLp u' 2 (volume.restrict V) ∧ MemLp w' 2 (volume.restrict V) ∧
    HasWeakCurlOn V u' w' ∧
    lpNorm u' 2 (volume.restrict V) = lpNorm u 2 (volume.restrict U) ∧
    lpNorm w' 2 (volume.restrict V) = lpNorm w 2 (volume.restrict U) := by
  intro T Tinv V u' w'
  let eT : Euclid3 ≃ₜ Euclid3 :=
    Q.toHomeomorph.trans (Homeomorph.addRight b)
  have hT_mp : MeasurePreserving T volume volume :=
    (measurePreserving_add_right volume b).comp Q.measurePreserving
  have hTinv_mp : MeasurePreserving Tinv volume volume := by
    have h1 : MeasurePreserving (fun y : Euclid3 ↦ y - b) volume volume := by
      simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-b)
    exact Q.symm.measurePreserving.comp h1
  have hV_meas : MeasurableSet V := eT.measurableEmbedding.measurableSet_image.mpr hU_meas
  have hV_pre : Tinv ⁻¹' U = V := by
    ext y
    constructor
    · intro hy
      exact ⟨Tinv y, hy, by simp [T, Tinv]⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [T, Tinv] using hx
  have hT_mp_res : MeasurePreserving T (volume.restrict U) (volume.restrict V) := by
    have hpre : T ⁻¹' V = U := by
      ext x
      constructor
      · rintro ⟨x', hx', hxx'⟩
        have : x' = x := by
          have := congrArg Tinv hxx'
          simpa [T, Tinv] using this
        rwa [← this]
      · intro hx; exact ⟨x, hx, rfl⟩
    rw [← hpre]
    exact hT_mp.restrict_preimage hV_meas
  have hTinv_mp_res : MeasurePreserving Tinv (volume.restrict V) (volume.restrict U) := by
    rw [← hV_pre]
    exact hTinv_mp.restrict_preimage hU_meas
  have hu_comp : MemLp (u ∘ Tinv) 2 (volume.restrict V) := hu.comp_measurePreserving hTinv_mp_res
  have hw_comp : MemLp (w ∘ Tinv) 2 (volume.restrict V) := hw.comp_measurePreserving hTinv_mp_res
  have hu'_aem : AEStronglyMeasurable u' (volume.restrict V) :=
    (continuous_realMatrixActVec3C (orthMat Q)).comp_aestronglyMeasurable
      hu_comp.aestronglyMeasurable
  have hw'_aem : AEStronglyMeasurable w' (volume.restrict V) :=
    ((continuous_realMatrixActVec3C (orthMat Q)).comp_aestronglyMeasurable
      hw_comp.aestronglyMeasurable).const_smul ((orthMat Q).det : ℂ)
  have hu'_norm_eq (y : Euclid3) : ‖u' y‖ = ‖(u ∘ Tinv) y‖ :=
    norm_realMatrixActVec3C_orthMat Q (u (Tinv y))
  have hw'_norm_eq (y : Euclid3) : ‖w' y‖ = ‖(w ∘ Tinv) y‖ := by
    dsimp only [w', Function.comp_apply]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, orthMat_abs_det, one_mul,
      norm_realMatrixActVec3C_orthMat]
  have hu'_lp : MemLp u' 2 (volume.restrict V) :=
    hu_comp.mono hu'_aem (Eventually.of_forall fun y ↦ (hu'_norm_eq y).le)
  have hw'_lp : MemLp w' 2 (volume.restrict V) :=
    hw_comp.mono hw'_aem (Eventually.of_forall fun y ↦ (hw'_norm_eq y).le)
  have hlu : lpNorm u' 2 (volume.restrict V) = lpNorm u 2 (volume.restrict U) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    congr 1
    calc eLpNorm u' 2 (volume.restrict V)
        = eLpNorm (u ∘ Tinv) 2 (volume.restrict V) :=
          le_antisymm (eLpNorm_mono hu'_aem fun y ↦ (hu'_norm_eq y).le)
            (eLpNorm_mono hu_comp.aestronglyMeasurable fun y ↦ (hu'_norm_eq y).ge)
      _ = eLpNorm u 2 (volume.restrict U) :=
          eLpNorm_comp_measurePreserving hu.aestronglyMeasurable hTinv_mp_res
  have hlg : lpNorm w' 2 (volume.restrict V) = lpNorm w 2 (volume.restrict U) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    congr 1
    calc eLpNorm w' 2 (volume.restrict V)
        = eLpNorm (w ∘ Tinv) 2 (volume.restrict V) :=
          le_antisymm (eLpNorm_mono hw'_aem fun y ↦ (hw'_norm_eq y).le)
            (eLpNorm_mono hw_comp.aestronglyMeasurable fun y ↦ (hw'_norm_eq y).ge)
      _ = eLpNorm w 2 (volume.restrict U) :=
          eLpNorm_comp_measurePreserving hw.aestronglyMeasurable hTinv_mp_res
  have hcurl' : HasWeakCurlOn V u' w' := by
    refine ⟨locallyIntegrableOn_of_memLp hu'_lp, locallyIntegrableOn_of_memLp hw'_lp,
      fun Φ hΦ ↦ ?_⟩
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      contDiff_piLp' 2 fun j ↦ contDiff_of_isSmoothCompactComplexTestOn (hΦ j)
    have hT_cd : ContDiff ℝ ∞ T :=
      Q.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add contDiff_const
    let Ψ : Euclid3 → Vec3C := fun x ↦ realMatrixActVec3C (orthMat Q)ᵀ (Φ (T x))
    have hΨ_test : IsSmoothCompactVec3TestOn U Ψ := by
      intro i
      have hcomp_test (j : Fin 3) (f : Euclid3 → ℝ) (hf : IsSmoothCompactSupportedOn V f) :
          IsSmoothCompactSupportedOn U (fun x ↦ f (T x)) := by
        have htsupp : tsupport (f ∘ eT) = eT ⁻¹' tsupport f := by
          rw [tsupport, tsupport, Function.support_comp_eq_preimage, eT.preimage_closure]
        have hsub : tsupport (fun x ↦ f (T x)) ⊆ U := by
          change tsupport (f ∘ eT) ⊆ U
          rw [htsupp]
          intro x hx
          have hVx : T x ∈ V := hf.2.2 hx
          rcases hVx with ⟨x', hx', hxx'⟩
          have : x' = x := by
            have := congrArg Tinv hxx'
            simpa [T, Tinv] using this
          rwa [← this]
        have hcs : HasCompactSupport (fun x ↦ f (T x)) := by
          change HasCompactSupport (f ∘ eT)
          rw [HasCompactSupport, htsupp]
          have : eT ⁻¹' tsupport f = eT.symm '' tsupport f := by
            ext x
            exact ⟨fun hx ↦ ⟨eT x, hx, eT.symm_apply_apply x⟩,
              fun ⟨y, hy, hyx⟩ ↦ by rw [mem_preimage, ← hyx, eT.apply_symm_apply]; exact hy⟩
          rw [this]
          exact hf.1.isCompact.image eT.symm.continuous
        exact ⟨hcs, hf.2.1.comp hT_cd, hsub⟩
      have hlin (f : Fin 3 → Euclid3 → ℝ) (hf : ∀ j, IsSmoothCompactSupportedOn U (f j))
          (c : Fin 3 → ℝ) :
          IsSmoothCompactSupportedOn U (fun x ↦ ∑ j : Fin 3, c j * f j x) := by
        have hK : IsCompact (⋃ j : Fin 3, tsupport (f j)) :=
          isCompact_iUnion fun j ↦ (hf j).1.isCompact
        have htsupp : tsupport (fun x ↦ ∑ j : Fin 3, c j * f j x) ⊆
            ⋃ j : Fin 3, tsupport (f j) :=
          closure_minimal (fun x hx ↦ by
            by_contra hnot
            apply hx
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have h0 : f j x = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion.mpr ⟨j, hm⟩)
            simp [h0]) hK.isClosed
        refine ⟨HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans htsupp),
          ContDiff.sum fun j _ ↦ contDiff_const.mul (hf j).2.1,
          htsupp.trans (iUnion_subset fun j ↦ (hf j).2.2)⟩
      have hre : (fun x ↦ (Ψ x i).re) = fun x ↦ ∑ j : Fin 3, orthMat Q j i * (Φ (T x) j).re := by
        ext x
        simp [Ψ, realMatrixActVec3C_apply, Matrix.transpose_apply]
      have him : (fun x ↦ (Ψ x i).im) = fun x ↦ ∑ j : Fin 3, orthMat Q j i * (Φ (T x) j).im := by
        ext x
        simp [Ψ, realMatrixActVec3C_apply, Matrix.transpose_apply]
      rw [isSmoothCompactComplexTestOn_iff, hre, him]
      exact ⟨hlin (fun j x ↦ (Φ (T x) j).re) (fun j ↦ hcomp_test j _ (hΦ j).1) _,
        hlin (fun j x ↦ (Φ (T x) j).im) (fun j ↦ hcomp_test j _ (hΦ j).2) _⟩
    have hl : (∫ y in V, ⟪u' y, classicalCurlVec3C Φ y⟫_ℂ) =
        ((orthMat Q).det : ℂ) * ∫ x in U, ⟪u x, classicalCurlVec3C Ψ x⟫_ℂ := by
      rw [← hT_mp_res.integral_comp eT.measurableEmbedding, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply, u']
      have hTinvT : Tinv (T x) = x := by simp [T, Tinv]
      have hinner : ⟪realMatrixActVec3C (orthMat Q) (u x), classicalCurlVec3C Φ (T x)⟫_ℂ =
          ⟪u x, realMatrixActVec3C (orthMat Q)ᵀ (classicalCurlVec3C Φ (T x))⟫_ℂ := by
        conv_lhs => rw [← Matrix.transpose_transpose (orthMat Q)]
        exact (realMatrixActVec3C_inner_right _ _ _).symm
      rw [hTinvT, hinner, classicalCurlVec3C_pullback_affineIsom Q b hΦ_cd x,
        inner_smul_right, ← mul_assoc]
      have hdet2 : ((orthMat Q).det : ℂ) * ((orthMat Q).det : ℂ) = 1 := by
        exact_mod_cast (by linarith [orthMat_det_sq Q, sq (orthMat Q).det] :
          (orthMat Q).det * (orthMat Q).det = 1)
      rw [hdet2, one_mul]
    have hr : (∫ y in V, ⟪w' y, Φ y⟫_ℂ) =
        ((orthMat Q).det : ℂ) * ∫ x in U, ⟪w x, Ψ x⟫_ℂ := by
      rw [← hT_mp_res.integral_comp eT.measurableEmbedding, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply, w', Ψ]
      have hTinvT : Tinv (T x) = x := by simp [T, Tinv]
      rw [hTinvT, inner_smul_left, Complex.conj_ofReal, realMatrixActVec3C_inner_right,
        Matrix.transpose_transpose]
    rw [hl, hr, hcurl.2.2 Ψ hΨ_test]
  exact ⟨hu'_lp, hw'_lp, hcurl', hlu, hlg⟩

/-! ### Global $\mathbf{H}(\mathrm{curl})$ Extension Theorem on Bounded Lipschitz Domains -/

/-- **Global $\mathbf{H}(\mathrm{curl})$ extension theorem on bounded Lipschitz domains**:
for every bounded Lipschitz domain $\Omega \subset \mathbb{R}^3$, there exists a constant
$C_{\mathrm{ext}} \ge 0$ (depending only on $\Omega$) such that every $(v, w) \in L^2(\Omega)^2$
with weak curl $\nabla \times v = w$ on $\Omega$ extends to $(v_{\mathrm{ext}}, w_{\mathrm{ext}})
\in L^2(\mathbb{R}^3)^2$ with weak curl on $\mathbb{R}^3$, agreeing pointwise with $v$ on $\Omega$,
and satisfying $\|v_{\mathrm{ext}}\|_{L^2(\mathbb{R}^3)} + \|w_{\mathrm{ext}}\|_{L^2(\mathbb{R}^3)}
\le C_{\mathrm{ext}} (\|v\|_{L^2(\Omega)} + \|w\|_{L^2(\Omega)})$. -/
theorem exists_hCurl_extension {Ω : Set Euclid3} (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C_ext : ℝ, 0 ≤ C_ext ∧
      ∀ (v w : Euclid3 → Vec3C),
        MemLp v 2 (volume.restrict Ω) → MemLp w 2 (volume.restrict Ω) → HasWeakCurlOn Ω v w →
        ∃ (v_ext w_ext : Euclid3 → Vec3C),
          MemLp v_ext 2 (volume.restrict (univ : Set Euclid3)) ∧
          MemLp w_ext 2 (volume.restrict (univ : Set Euclid3)) ∧
          HasWeakCurlOn univ v_ext w_ext ∧
          (∀ x ∈ Ω, v_ext x = v x) ∧
          lpNorm v_ext 2 (volume.restrict (univ : Set Euclid3)) +
            lpNorm w_ext 2 (volume.restrict (univ : Set Euclid3)) ≤
            C_ext * (lpNorm v 2 (volume.restrict Ω) + lpNorm w 2 (volume.restrict Ω)) := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hΩ_bdd, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, hΩ_open, hcharts⟩
  -- Step 1: Compactness of `frontier Ω` gives a finite cover by balls of radius `r₀ / 8`.
  have hfr_cpt : IsCompact (frontier Ω) :=
    isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩ_bdd.closure.subset frontier_subset_closure)
  have hfr_cover : frontier Ω ⊆ ⋃ z ∈ frontier Ω, Metric.ball z (r₀ / 8) :=
    fun z hz ↦ mem_biUnion hz (Metric.mem_ball_self (by positivity))
  obtain ⟨t_set, ht_fr_set, ht_fin, ht_cover_set⟩ := hfr_cpt.elim_finite_subcover_image
    (fun z _ ↦ Metric.isOpen_ball) hfr_cover
  let t : Finset Euclid3 := ht_fin.toFinset
  have ht_fr : ∀ z ∈ t, z ∈ frontier Ω := fun z hz ↦ ht_fr_set (ht_fin.mem_toFinset.mp hz)
  have ht_cover : frontier Ω ⊆ ⋃ z ∈ t, Metric.ball z (r₀ / 8) := fun x hx ↦ by
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (ht_cover_set hx)
    exact mem_iUnion₂.mpr ⟨z, ht_fin.mem_toFinset.mpr hz, hxz⟩
  -- Step 2: Select a boundary graph chart for each center `z : t`.
  have hchart_sel (z : t) : ∃ C : BoundaryGraphChart 3,
      C.center = z.1 ∧ C.profile 0 = 0 ∧
      (∀ a b : Euclid2, |C.profile a - C.profile b| ≤ M * ‖a - b‖) ∧
      C.MatchesCylinder r₀ M Ω :=
    hcharts z.1 (ht_fr z.1 z.2)
  choose chart hcenter hprof0 hlip hmatch using hchart_sel
  -- Step 3: Build a smooth partition of unity on `closure Ω` subordinate to `Ω` and `B(z, r₀/8)`.
  let U : Option t → Set Euclid3 := fun i ↦ i.elim Ω fun z ↦ Metric.ball z.1 (r₀ / 8)
  have hUo : ∀ i, IsOpen (U i) := fun i ↦ by
    cases i with
    | none => exact hΩ_open
    | some z => exact Metric.isOpen_ball
  have hUb : ∀ i, Bornology.IsBounded (U i) := fun i ↦ by
    cases i with
    | none => exact hΩ_bdd
    | some z => exact Metric.isBounded_ball
  have hUc : closure Ω ⊆ ⋃ i, U i := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ_open.interior_eq]⟩
      obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cover hxfr)
      exact mem_iUnion.mpr ⟨some ⟨z, hzt⟩, hxz⟩
  obtain ⟨ρ, hρ⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Euclid3) isClosed_closure U hUo hUc
  have hρ_cd (i : Option t) : ContDiff ℝ ∞ (ρ i) := (ρ i).contMDiff.contDiff
  have hρ_cs (i : Option t) : HasCompactSupport (ρ i) :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hUb i).subset (hρ i))
  have hρ_abs (i : Option t) (x : Euclid3) : |ρ i x| ≤ 1 := by
    rw [abs_of_nonneg (ρ.nonneg i x)]
    exact ρ.le_one i x
  have hρ_sum {x : Euclid3} (hx : x ∈ Ω) : ρ none x + ∑ z : t, ρ (some z) x = 1 := by
    have h1 := ρ.sum_eq_one (subset_closure hx)
    rwa [finsum_eq_sum_of_fintype, Fintype.sum_option] at h1
  -- Step 4: Uniform gradient bounds for each cutoff in the partition of unity.
  have hgrad_bd_exists (i : Option t) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Euclid3, ‖gradRealVec (ρ i) x‖ ≤ B :=
    exists_bound_of_continuous_hasCompactSupport (continuous_gradRealVec (hρ_cd i))
      (HasCompactSupport.of_support_subset_isCompact (hρ_cs i).isCompact fun x hx ↦ by
        by_contra hnot
        exact hx (gradRealVec_eq_zero_of_notMem_tsupport hnot))
  choose B hB_nonneg hB_le using hgrad_bd_exists
  -- Step 5: Assemble the domain-only extension constant `C_ext`.
  let C_ext : ℝ := (1 + B none) + ∑ z : t, (3 + 4 * M) * (1 + B (some z))
  have hC_ext_nonneg : 0 ≤ C_ext :=
    add_nonneg (by linarith [hB_nonneg none])
      (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by linarith) (by linarith [hB_nonneg (some z)]))
  refine ⟨C_ext, hC_ext_nonneg, fun v w hv hw hcurl ↦ ?_⟩
  -- Step 6: Interior piece `i = none` via zero extension from `Ω` to `ℝ³`.
  let v₀ : Euclid3 → Vec3C := fun x ↦ (ρ none x : ℂ) • v x
  let w₀ : Euclid3 → Vec3C :=
    fun x ↦ (ρ none x : ℂ) • w x + crossVec3C (realToVec3C (gradRealVec (ρ none) x)) (v x)
  obtain ⟨hv₀_Ω, hw₀_Ω, hcurl₀_Ω, hlv₀_Ω, hlw₀_Ω⟩ := hasWeakCurlOn_smul_real (hρ_cd none)
    zero_le_one (hB_nonneg none) (hρ_abs none) (hB_le none) hv hw hcurl
  have hv₀_zero : ∀ x, x ∉ tsupport (ρ none) → v₀ x = 0 := fun x hx ↦ by
    simp [v₀, image_eq_zero_of_notMem_tsupport hx]
  have hw₀_zero : ∀ x, x ∉ tsupport (ρ none) → w₀ x = 0 := fun x hx ↦ by
    simp [w₀, image_eq_zero_of_notMem_tsupport hx, gradRealVec_eq_zero_of_notMem_tsupport hx]
  obtain ⟨hv₀_univ, hw₀_univ, hcurl₀_univ, hlv₀_eq, hlw₀_eq⟩ := hasWeakCurlOn_zero_ext hΩ_open
    hv₀_Ω hw₀_Ω hcurl₀_Ω (hρ_cs none).isCompact (hρ none) hv₀_zero hw₀_zero
  have hnorm₀ : lpNorm v₀ 2 (volume.restrict (univ : Set Euclid3)) +
      lpNorm w₀ 2 (volume.restrict (univ : Set Euclid3)) ≤
      (1 + B none) * (lpNorm v 2 (volume.restrict Ω) + lpNorm w 2 (volume.restrict Ω)) := by
    rw [hlv₀_eq, hlw₀_eq]
    nlinarith [lpNorm_nonneg (f := v) (p := 2) (μ := volume.restrict Ω),
      lpNorm_nonneg (f := w) (p := 2) (μ := volume.restrict Ω), hB_nonneg none]
  -- Step 7: Boundary chart pieces `z : t` via pushforward, local reflection, and pullback.
  have hcyl_open : IsOpen (boundaryCylinder 3 r₀ M) := by
    rw [boundaryCylinder_def]
    exact (isOpen_lt (continuous_norm.comp tangentialCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_verticalCoord 3)) continuous_const)
  have hpiece (z : t) : ∃ V W : Euclid3 → Vec3C,
      MemLp V 2 (volume.restrict (univ : Set Euclid3)) ∧
      MemLp W 2 (volume.restrict (univ : Set Euclid3)) ∧
      HasWeakCurlOn univ V W ∧
      (∀ x ∈ Ω, V x = (ρ (some z) x : ℂ) • v x) ∧
      lpNorm V 2 (volume.restrict (univ : Set Euclid3)) +
        lpNorm W 2 (volume.restrict (univ : Set Euclid3)) ≤
        (3 + 4 * M) * (1 + B (some z)) *
          (lpNorm v 2 (volume.restrict Ω) + lpNorm w 2 (volume.restrict Ω)) := by
    let C := chart z
    let Q := C.rotation
    let b_fwd : Euclid3 := -Q C.center
    let v_z : Euclid3 → Vec3C := fun x ↦ (ρ (some z) x : ℂ) • v x
    let w_z : Euclid3 → Vec3C :=
      fun x ↦ (ρ (some z) x : ℂ) • w x + crossVec3C (realToVec3C (gradRealVec (ρ (some z)) x)) (v x)
    obtain ⟨hvz_Ω, hwz_Ω, hcurlz_Ω, hlvz_Ω, hlwz_Ω⟩ := hasWeakCurlOn_smul_real (hρ_cd (some z))
      zero_le_one (hB_nonneg (some z)) (hρ_abs (some z)) (hB_le (some z)) hv hw hcurl
    let Ω_z : Set Euclid3 := Ω ∩ C.toCoord ⁻¹' boundaryCylinder 3 r₀ M
    have hΩz_sub : Ω_z ⊆ Ω := inter_subset_left
    have htoCoord_eq (x : Euclid3) : C.toCoord x = Q x + b_fwd := by
      rw [BoundaryGraphChart.toCoord_apply, map_sub, sub_eq_add_neg]
    have hfromCoord_eq (y : Euclid3) : C.fromCoord y = Q.symm (y - b_fwd) := by
      rw [BoundaryGraphChart.fromCoord_apply, sub_neg_eq_add, map_add, Q.symm_apply_apply,
        add_comm]
    have hΩz_open : IsOpen Ω_z := hΩ_open.inter
      (hcyl_open.preimage ((Q.continuous.add continuous_const).congr fun x ↦ (htoCoord_eq x).symm))
    have hCpos_eq : (fun x ↦ Q x + b_fwd) '' Ω_z =
        {y : Euclid3 | y ∈ boundaryCylinder 3 r₀ M ∧
          C.profile (tangentialCoord y) < verticalCoord y} := by
      rw [← (BoundaryGraphChart.matchesCylinder_iff.mp (hmatch z)).1]
      ext y
      simp only [Ω_z, mem_image, mem_inter_iff, mem_preimage, ← htoCoord_eq]
      exact ⟨fun ⟨x, ⟨hxΩ, hxcyl⟩, hxy⟩ ↦ ⟨⟨x, hxΩ, hxy⟩, hxy ▸ hxcyl⟩,
        fun ⟨⟨x, hxΩ, hxy⟩, hycyl⟩ ↦ ⟨x, ⟨hxΩ, hxy.symm ▸ hycyl⟩, hxy⟩⟩
    have hvz_Ωz : MemLp v_z 2 (volume.restrict Ω_z) :=
      hvz_Ω.mono_measure (Measure.restrict_mono hΩz_sub le_rfl)
    have hwz_Ωz : MemLp w_z 2 (volume.restrict Ω_z) :=
      hwz_Ω.mono_measure (Measure.restrict_mono hΩz_sub le_rfl)
    have hcurlz_Ωz : HasWeakCurlOn Ω_z v_z w_z := hasWeakCurlOn_mono hΩz_sub hcurlz_Ω
    obtain ⟨u_z_lp, g_z_lp, hcurl_uz, hluz_eq, hlgz_eq⟩ :=
      hasWeakCurlOn_pushforward_affineIsom Q b_fwd hΩz_open.measurableSet hvz_Ωz hwz_Ωz hcurlz_Ωz
    rw [hCpos_eq] at u_z_lp g_z_lp hcurl_uz hluz_eq hlgz_eq
    have hnotball {y : Euclid3} (hy : y ∉ Metric.ball (0 : Euclid3) (r₀ / 8)) :
        Q.symm (y - b_fwd) ∉ tsupport (ρ (some z)) := fun hmem ↦ by
      have hb : Q.symm (y - b_fwd) ∈ Metric.ball z.1 (r₀ / 8) := hρ (some z) hmem
      rw [← hfromCoord_eq, ← hcenter z, Metric.mem_ball, dist_eq_norm,
        BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left, Q.symm.norm_map] at hb
      exact hy (by rwa [mem_ball_zero_iff])
    have hsupp_u : ∀ y : Euclid3, y ∉ Metric.ball (0 : Euclid3) (r₀ / 8) →
        realMatrixActVec3C (orthMat Q) (v_z (Q.symm (y - b_fwd))) = 0 := fun y hy ↦ by
      have h0 : ρ (some z) (Q.symm (y - b_fwd)) = 0 :=
        image_eq_zero_of_notMem_tsupport (hnotball hy)
      dsimp only [v_z]
      rw [h0]
      simp [realMatrixActVec3C_zero]
    have hsupp_g : ∀ y : Euclid3, y ∉ Metric.ball (0 : Euclid3) (r₀ / 8) →
        ((orthMat Q).det : ℂ) • realMatrixActVec3C (orthMat Q) (w_z (Q.symm (y - b_fwd))) = 0 :=
      fun y hy ↦ by
        have h0 : ρ (some z) (Q.symm (y - b_fwd)) = 0 :=
          image_eq_zero_of_notMem_tsupport (hnotball hy)
        have hg0 : gradRealVec (ρ (some z)) (Q.symm (y - b_fwd)) = 0 :=
          gradRealVec_eq_zero_of_notMem_tsupport (hnotball hy)
        dsimp only [w_z]
        rw [h0, hg0]
        simp [realMatrixActVec3C_zero]
    obtain ⟨u_ext, g_ext, hu_ext_lp, hg_ext_lp, hcurl_ext, hu_agree, hu_out, hlu_ext, hlg_ext⟩ :=
      exists_graph_hCurl_extension hr₀ hM (hprof0 z) (hlip z) u_z_lp g_z_lp hcurl_uz
        hsupp_u hsupp_g
    -- Pull back from chart coordinates to physical space along `y ↦ Q.symm y + C.center`.
    obtain ⟨hV_lp, hW_lp, hcurl_VW, hlV_eq, hlW_eq⟩ :=
      hasWeakCurlOn_pushforward_affineIsom Q.symm C.center MeasurableSet.univ
        hu_ext_lp hg_ext_lp hcurl_ext
    have himg_univ : (fun y : Euclid3 ↦ Q.symm y + C.center) '' univ = univ := by
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨C.toCoord x, trivial, by
        dsimp only
        rw [BoundaryGraphChart.toCoord_apply, Q.symm_apply_apply, sub_add_cancel]⟩⟩
    rw [himg_univ] at hV_lp hW_lp hcurl_VW hlV_eq hlW_eq
    have hinv_bwd (x : Euclid3) : Q.symm.symm (x - C.center) = C.toCoord x := by
      rw [BoundaryGraphChart.toCoord_apply]
      rfl
    refine ⟨_, _, hV_lp, hW_lp, hcurl_VW, fun x hxΩ ↦ ?_, ?_⟩
    · dsimp only
      rw [hinv_bwd]
      by_cases hcyl : C.toCoord x ∈ boundaryCylinder 3 r₀ M
      · have hgt : C.profile (tangentialCoord (C.toCoord x)) < verticalCoord (C.toCoord x) := by
          have hm : C.toCoord x ∈ C.toCoord '' Ω ∩ boundaryCylinder 3 r₀ M :=
            ⟨⟨x, hxΩ, rfl⟩, hcyl⟩
          rw [(BoundaryGraphChart.matchesCylinder_iff.mp (hmatch z)).1] at hm
          exact hm.2
        rw [hu_agree (C.toCoord x) hcyl hgt]
        dsimp only
        rw [← hfromCoord_eq, C.fromCoord_toCoord, ← realMatrixActVec3C_mul, orthMat_symm,
          orthMat_transpose_mul, realMatrixActVec3C_one]
      · rw [hu_out (C.toCoord x) hcyl, realMatrixActVec3C_zero]
        have hxnb : x ∉ Metric.ball z.1 (r₀ / 8) := fun hb ↦ hcyl <|
          C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le <| by
            rw [hcenter z]
            exact Metric.ball_subset_ball (by linarith) hb
        have h0 : ρ (some z) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hxnb (hρ (some z) hm)
        simp [h0]
    · have hlv_res : lpNorm v_z 2 (volume.restrict Ω_z) ≤ lpNorm v_z 2 (volume.restrict Ω) := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        exact ENNReal.toReal_mono hvz_Ω.eLpNorm_lt_top.ne
          (eLpNorm_mono_measure _ (Measure.restrict_mono hΩz_sub le_rfl))
      have hlw_res : lpNorm w_z 2 (volume.restrict Ω_z) ≤ lpNorm w_z 2 (volume.restrict Ω) := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        exact ENNReal.toReal_mono hwz_Ω.eLpNorm_lt_top.ne
          (eLpNorm_mono_measure _ (Measure.restrict_mono hΩz_sub le_rfl))
      rw [hlV_eq, hlW_eq]
      have hsum1 : lpNorm u_ext 2 (volume.restrict (univ : Set Euclid3)) +
          lpNorm g_ext 2 (volume.restrict (univ : Set Euclid3)) ≤
          (3 + 4 * M) * (lpNorm v_z 2 (volume.restrict Ω) + lpNorm w_z 2 (volume.restrict Ω)) := by
        have hu1 :=
          hlu_ext.trans (mul_le_mul_of_nonneg_left (hluz_eq.le.trans hlv_res) (by linarith))
        have hg1 :=
          hlg_ext.trans (mul_le_mul_of_nonneg_left (hlgz_eq.le.trans hlw_res) (by linarith))
        linarith
      have hsum2 : lpNorm v_z 2 (volume.restrict Ω) + lpNorm w_z 2 (volume.restrict Ω) ≤
          (1 + B (some z)) *
            (lpNorm v 2 (volume.restrict Ω) + lpNorm w 2 (volume.restrict Ω)) := by
        nlinarith [lpNorm_nonneg (f := v) (p := 2) (μ := volume.restrict Ω),
          lpNorm_nonneg (f := w) (p := 2) (μ := volume.restrict Ω), hB_nonneg (some z)]
      exact hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (by linarith)) |>.trans (by rw [mul_assoc])
  choose V W hV_lp hW_lp hcurl_VW hV_agree hVW_norm using hpiece
  -- Step 8: Sum the interior extension and all finite boundary chart extensions.
  obtain ⟨hsumV_lp, hsumW_lp, hcurl_sum, hlV_sum, hlW_sum⟩ :=
    hasWeakCurlOn_finset_sum Finset.univ V W (fun z _ ↦ hV_lp z) (fun z _ ↦ hW_lp z)
      (fun z _ ↦ hcurl_VW z)
  let v_ext : Euclid3 → Vec3C := fun x ↦ v₀ x + ∑ z : t, V z x
  let w_ext : Euclid3 → Vec3C := fun x ↦ w₀ x + ∑ z : t, W z x
  refine ⟨v_ext, w_ext, hv₀_univ.add hsumV_lp, hw₀_univ.add hsumW_lp,
    hasWeakCurlOn_add hv₀_univ hw₀_univ hsumV_lp hsumW_lp hcurl₀_univ hcurl_sum,
    fun x hxΩ ↦ ?_, ?_⟩
  · dsimp only [v_ext, v₀]
    have hsum_eq : (∑ z : t, V z x) = (∑ z : t, (ρ (some z) x : ℂ)) • v x := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun z _ ↦ hV_agree z x hxΩ
    rw [hsum_eq, ← add_smul]
    have h1 : (ρ none x : ℂ) + ∑ z : t, (ρ (some z) x : ℂ) = 1 := by
      exact_mod_cast hρ_sum hxΩ
    rw [h1, one_smul]
  · have hlv : lpNorm v_ext 2 (volume.restrict (univ : Set Euclid3)) ≤
        lpNorm v₀ 2 (volume.restrict (univ : Set Euclid3)) +
          ∑ z : t, lpNorm (V z) 2 (volume.restrict (univ : Set Euclid3)) :=
      (lpNorm_add_le_of_memLp hv₀_univ hsumV_lp).trans (add_le_add_right hlV_sum _)
    have hlw : lpNorm w_ext 2 (volume.restrict (univ : Set Euclid3)) ≤
        lpNorm w₀ 2 (volume.restrict (univ : Set Euclid3)) +
          ∑ z : t, lpNorm (W z) 2 (volume.restrict (univ : Set Euclid3)) :=
      (lpNorm_add_le_of_memLp hw₀_univ hsumW_lp).trans (add_le_add_right hlW_sum _)
    have hsum_bd :
        (∑ z : t, lpNorm (V z) 2 (volume.restrict (univ : Set Euclid3))) +
        (∑ z : t, lpNorm (W z) 2 (volume.restrict (univ : Set Euclid3))) ≤
        (∑ z : t, (3 + 4 * M) * (1 + B (some z))) *
          (lpNorm v 2 (volume.restrict Ω) + lpNorm w 2 (volume.restrict Ω)) := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_le_sum fun z _ ↦ hVW_norm z
    dsimp only [C_ext]
    rw [add_mul]
    linarith

end CurlExtension

end MeasureTheory
