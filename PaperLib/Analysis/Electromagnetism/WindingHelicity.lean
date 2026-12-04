module

public import PaperLib.Analysis.Electromagnetism.WindingGauge

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient

/-!
# Winding Helicity, Angular Winding-Rate Bridge, and Twisted Flux-Rope Witness

Reusable three-dimensional magnetic helicity infrastructure for the planar winding helicity $H^W$
on horizontal slabs $\mathbb{R}^2 \times (z_0, z_1)$, establishing its potential representation
$H^W_{S_1, S_2}(\mathbf{B}_1, \mathbf{B}_2) =
\int_{\Omega_1} \langle \mathbf{A}^W_{S_2}(\mathbf{B}_2), \mathbf{B}_1 \rangle$,
exchange symmetry, bilinearity, equivalence with the field-line angular winding rate
$\frac{\mathrm{d}\theta}{\mathrm{d}z} B_z(\mathbf{x}) B_z(\mathbf{y})$, and a smooth,
compactly supported, divergence-free twisted flux-rope witness with strictly positive winding
helicity.

## Main declarations

* Winding helicity and potential representation: `Electromagnetism.windingHelicityOn`,
  `Electromagnetism.windingHelicityMutual`, `Electromagnetism.windingHelicitySlab`,
  `Electromagnetism.slabDomain`,
  `Electromagnetism.integrableOn_windingKernel_slab_of_continuous_hasCompactSupport`,
  `Electromagnetism.windingHelicityMutual_eq_integral_windingPotential`.
* Symmetry, bilinearity, and $\frac{\mathrm{d}\theta}{\mathrm{d}z}$ bridge:
  `Electromagnetism.integral_inner_windingPotential_symm`,
  `Electromagnetism.windingHelicityMutual_add_left`,
  `Electromagnetism.windingHelicityMutual_add_right`,
  `Electromagnetism.windingHelicityMutual_smul_left`,
  `Electromagnetism.windingHelicityMutual_smul_right`,
  `Electromagnetism.fieldLineTangent`, `Electromagnetism.bz_smul_fieldLineTangent`,
  `Electromagnetism.inner_windingKernel_eq_planarAngleRate`,
  `Electromagnetism.windingHelicityMutual_eq_integral_planarAngleRate`,
  `Electromagnetism.windingHelicityMutual_eq_integral_fieldLineTangent`.
* Twisted flux-rope witness: `Electromagnetism.twistedFluxRopeField`,
  `Electromagnetism.contDiff_twistedFluxRopeField`,
  `Electromagnetism.spatialDiv_twistedFluxRopeField_eq_zero`,
  `Electromagnetism.exists_nontrivial_windingGauge_fluxRope`.
-/

@[expose] public section

noncomputable section

namespace Electromagnetism

open ContinuousLinearMap EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace
  MeasureTheory Metric PaperLib.PDE Set TauCeti TauCeti.PDE
open scoped ContDiff Convolution Laplacian RealInnerProductSpace Topology

private lemma exists_norm_bound_of_hasCompactSupport {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] {g : α → E} (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q, ‖g q‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hc.isCompact.bddAbove_image hg.norm.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun q ↦ ?_⟩
  by_cases hq : q ∈ tsupport g
  · exact (hM₀ (mem_image_of_mem _ hq)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hq, norm_zero]; exact le_max_right _ _

/-! ### Winding Helicity, Symmetry, Bilinearity, and Angular Rate Bridge -/

section WindingHelicity

/-- Winding helicity $H^W(\mathbf{B}_1, \mathbf{B}_2)$ on cross-sections $S(z) \subseteq \mathbb{C}$
over $z \in (z_0, z_1)$. -/
def windingHelicityOn (S : ℝ → Set ℂ) (z₀ z₁ : ℝ) (B₁ B₂ : Vec3 → Vec3) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ z in Set.Ioo z₀ z₁, ∫ p in S z ×ˢ S z,
    ⟪B₁ (slabVec p.1 z), windingKernel (B₂ (slabVec p.2 z)) p.1 p.2⟫_ℝ

lemma windingHelicityOn_def (S : ℝ → Set ℂ) (z₀ z₁ : ℝ) (B₁ B₂ : Vec3 → Vec3) :
    windingHelicityOn S z₀ z₁ B₁ B₂ =
      (2 * Real.pi)⁻¹ * ∫ z in Set.Ioo z₀ z₁, ∫ p in S z ×ˢ S z,
        ⟪B₁ (slabVec p.1 z), windingKernel (B₂ (slabVec p.2 z)) p.1 p.2⟫_ℝ := rfl

@[simp, grind =] lemma windingHelicityOn_apply (S : ℝ → Set ℂ) (z₀ z₁ : ℝ) (B₁ B₂ : Vec3 → Vec3) :
    windingHelicityOn S z₀ z₁ B₁ B₂ =
      (2 * Real.pi)⁻¹ * ∫ z in Set.Ioo z₀ z₁, ∫ p in S z ×ˢ S z,
        ⟪B₁ (slabVec p.1 z), windingKernel (B₂ (slabVec p.2 z)) p.1 p.2⟫_ℝ := rfl

/-- Mutual winding helicity between two cross-section families $S_1(z), S_2(z) \subseteq \mathbb{C}$
on the horizontal slab $z \in (z_0, z_1)$. -/
def windingHelicityMutual (S₁ S₂ : ℝ → Set ℂ) (z₀ z₁ : ℝ) (B₁ B₂ : Vec3 → Vec3) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ z in Set.Ioo z₀ z₁, ∫ p in S₁ z ×ˢ S₂ z,
    ⟪B₁ (slabVec p.1 z), windingKernel (B₂ (slabVec p.2 z)) p.1 p.2⟫_ℝ

lemma windingHelicityMutual_def (S₁ S₂ : ℝ → Set ℂ) (z₀ z₁ : ℝ) (B₁ B₂ : Vec3 → Vec3) :
    windingHelicityMutual S₁ S₂ z₀ z₁ B₁ B₂ =
      (2 * Real.pi)⁻¹ * ∫ z in Set.Ioo z₀ z₁, ∫ p in S₁ z ×ˢ S₂ z,
        ⟪B₁ (slabVec p.1 z), windingKernel (B₂ (slabVec p.2 z)) p.1 p.2⟫_ℝ := rfl

@[simp, grind =] lemma windingHelicityMutual_apply (S₁ S₂ : ℝ → Set ℂ) (z₀ z₁ : ℝ)
    (B₁ B₂ : Vec3 → Vec3) :
    windingHelicityMutual S₁ S₂ z₀ z₁ B₁ B₂ =
      (2 * Real.pi)⁻¹ * ∫ z in Set.Ioo z₀ z₁, ∫ p in S₁ z ×ˢ S₂ z,
        ⟪B₁ (slabVec p.1 z), windingKernel (B₂ (slabVec p.2 z)) p.1 p.2⟫_ℝ := rfl

lemma windingHelicityOn_eq_windingHelicityMutual (S : ℝ → Set ℂ) (z₀ z₁ : ℝ)
    (B₁ B₂ : Vec3 → Vec3) :
    windingHelicityOn S z₀ z₁ B₁ B₂ = windingHelicityMutual S S z₀ z₁ B₁ B₂ := rfl

/-- Full-slab winding helicity $H^W(\mathbf{B})$ on $\mathbb{R}^2 \times (z_0, z_1)$. -/
def windingHelicitySlab (z₀ z₁ : ℝ) (B : Vec3 → Vec3) : ℝ :=
  windingHelicityOn (fun _ ↦ Set.univ) z₀ z₁ B B

lemma windingHelicitySlab_def (z₀ z₁ : ℝ) (B : Vec3 → Vec3) :
    windingHelicitySlab z₀ z₁ B = windingHelicityOn (fun _ ↦ Set.univ) z₀ z₁ B B := rfl

@[simp, grind =] lemma windingHelicitySlab_apply (z₀ z₁ : ℝ) (B : Vec3 → Vec3) :
    windingHelicitySlab z₀ z₁ B =
      (2 * Real.pi)⁻¹ * ∫ z in Set.Ioo z₀ z₁, ∫ p in (Set.univ : Set ℂ) ×ˢ Set.univ,
        ⟪B (slabVec p.1 z), windingKernel (B (slabVec p.2 z)) p.1 p.2⟫_ℝ := rfl

/-- Three-dimensional slab region $\{\mathbf{x} \in \mathbb{R}^3 \mid \mathbf{x}_\perp \in S(x_2)
\wedge x_2 \in (z_0, z_1)\}$. -/
def slabDomain (S : ℝ → Set ℂ) (z₀ z₁ : ℝ) : Set Vec3 :=
  {x | horizProj x ∈ S (x 2) ∧ x 2 ∈ Set.Ioo z₀ z₁}

lemma slabDomain_def (S : ℝ → Set ℂ) (z₀ z₁ : ℝ) :
    slabDomain S z₀ z₁ = {x | horizProj x ∈ S (x 2) ∧ x 2 ∈ Set.Ioo z₀ z₁} := rfl

@[simp, grind =] lemma mem_slabDomain_iff (S : ℝ → Set ℂ) (z₀ z₁ : ℝ) (x : Vec3) :
    x ∈ slabDomain S z₀ z₁ ↔ horizProj x ∈ S (x 2) ∧ x 2 ∈ Set.Ioo z₀ z₁ := Iff.rfl

private def slabMeasEquiv : (ℂ × ℝ) ≃ᵐ Vec3 :=
  ((MeasurableEquiv.prodComm (α := ℂ) (β := ℝ)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivPi)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

private lemma slabMeasEquiv_apply (p : ℂ × ℝ) : slabMeasEquiv p = slabVec p.1 p.2 := by
  ext i; fin_cases i <;> rfl

private lemma volume_preserving_slabMeasEquiv : MeasurePreserving slabMeasEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.comp
      (((MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi).comp
        Measure.measurePreserving_swap))

private def tripleSlabMeasEquiv : (ℝ × ℂ × ℂ) ≃ᵐ ((ℂ × ℝ) × ℂ) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm (α := ℝ) (β := ℂ)).prodCongr (MeasurableEquiv.refl ℂ))

private lemma volume_preserving_tripleSlabMeasEquiv :
    MeasurePreserving tripleSlabMeasEquiv volume volume :=
  (MeasurePreserving.prod Measure.measurePreserving_swap (MeasurePreserving.id volume)).comp
    volume_preserving_prodAssoc.symm

private lemma measurableSet_slab_tuple {S₁ S₂ : ℝ → Set ℂ} {z₀ z₁ : ℝ}
    (hS₁ : MeasurableSet {(w, z) : ℂ × ℝ | w ∈ S₁ z})
    (hS₂ : MeasurableSet {(w, z) : ℂ × ℝ | w ∈ S₂ z}) :
    (∀ z, MeasurableSet (S₁ z)) ∧ (∀ z, MeasurableSet (S₂ z)) ∧
    MeasurableSet {u : ℂ × ℝ | u.1 ∈ S₁ u.2 ∧ u.2 ∈ Set.Ioo z₀ z₁} ∧
    MeasurableSet (slabDomain S₁ z₀ z₁) ∧
    MeasurableSet {q : ℝ × ℂ × ℂ | q.1 ∈ Set.Ioo z₀ z₁ ∧ q.2.1 ∈ S₁ q.1 ∧ q.2.2 ∈ S₂ q.1} := by
  have hs₁ : ∀ z, MeasurableSet (S₁ z) :=
    fun z ↦ hS₁.preimage (continuous_id.prodMk continuous_const).measurable
  have hs₂ : ∀ z, MeasurableSet (S₂ z) :=
    fun z ↦ hS₂.preimage (continuous_id.prodMk continuous_const).measurable
  have hD : MeasurableSet {u : ℂ × ℝ | u.1 ∈ S₁ u.2 ∧ u.2 ∈ Set.Ioo z₀ z₁} :=
    hS₁.inter (measurableSet_Ioo.preimage measurable_snd)
  have hDom : MeasurableSet (slabDomain S₁ z₀ z₁) :=
    hD.preimage slabVecCLE.symm.continuous.measurable
  have hT : MeasurableSet
      {q : ℝ × ℂ × ℂ | q.1 ∈ Set.Ioo z₀ z₁ ∧ q.2.1 ∈ S₁ q.1 ∧ q.2.2 ∈ S₂ q.1} := by
    have h0 : MeasurableSet {q : ℝ × ℂ × ℂ | q.1 ∈ Set.Ioo z₀ z₁} :=
      measurableSet_Ioo.preimage measurable_fst
    have h1 : MeasurableSet {q : ℝ × ℂ × ℂ | q.2.1 ∈ S₁ q.1} :=
      hS₁.preimage (measurable_snd.fst.prodMk measurable_fst)
    have h2 : MeasurableSet {q : ℝ × ℂ × ℂ | q.2.2 ∈ S₂ q.1} :=
      hS₂.preimage (measurable_snd.snd.prodMk measurable_fst)
    simpa only [Set.ofPred_and, Set.inter_assoc] using h0.inter (h1.inter h2)
  exact ⟨hs₁, hs₂, hD, hDom, hT⟩

private lemma continuous_crossProduct3D :
    Continuous (fun q : Vec3 × Vec3 ↦ crossProduct3D q.1 q.2) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
    (continuous_pi fun m ↦ ?_)
  fin_cases m
  · exact ((proj 1 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
      ((proj 2 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd) |>.sub
      (((proj 2 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
        ((proj 1 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd))
  · exact ((proj 2 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
      ((proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd) |>.sub
      (((proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
        ((proj 2 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd))
  · exact ((proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
      ((proj 1 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd) |>.sub
      (((proj 1 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
        ((proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd))

private lemma norm_crossProduct3D_le (u v : Vec3) : ‖crossProduct3D u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, crossProduct3D_apply_zero,
    crossProduct3D_apply_one, crossProduct3D_apply_two]
  nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]

private lemma norm_windingKernel_le (B_y : Vec3) (w₁ w₂ : ℂ) :
    ‖windingKernel B_y w₁ w₂‖ ≤
      2 * Real.pi * ‖B_y‖ * ‖fderiv ℝ planarNewtonianKernel (w₁ - w₂)‖ := by
  by_cases hw : w₁ = w₂
  · subst hw; simp [windingKernel_def]
  · have hpos : 0 < ‖w₁ - w₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    have hnorm_hv : ‖horizVec (w₁ - w₂)‖ = ‖w₁ - w₂‖ := by
      refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [horizVec_zero_coord, horizVec_one_coord, horizVec_two_coord, Real.norm_eq_abs,
        sq_abs]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hker : ‖w₁ - w₂‖⁻¹ = 2 * Real.pi * ‖fderiv ℝ planarNewtonianKernel (w₁ - w₂)‖ := by
      rw [norm_fderiv_planarNewtonianKernel]; have := Real.pi_pos; field_simp
    calc ‖windingKernel B_y w₁ w₂‖
        ≤ ‖B_y‖ * ‖(‖w₁ - w₂‖ ^ 2)⁻¹ • horizVec (w₁ - w₂)‖ := norm_crossProduct3D_le _ _
      _ = ‖B_y‖ * ((‖w₁ - w₂‖ ^ 2)⁻¹ * ‖w₁ - w₂‖) := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm_hv]
      _ = ‖B_y‖ * ‖w₁ - w₂‖⁻¹ := by field_simp
      _ = 2 * Real.pi * ‖B_y‖ * ‖fderiv ℝ planarNewtonianKernel (w₁ - w₂)‖ := by rw [hker]; ring

/-- For any two continuous compactly supported fields $\mathbf{B}_1, \mathbf{B}_2$, the winding
helicity integrand is jointly integrable on $\mathbb{R} \times \mathbb{C} \times \mathbb{C}$
(and hence on every slab domain) and the horizontal slice integral is integrable at every point. -/
theorem integrableOn_windingKernel_slab_of_continuous_hasCompactSupport
    {B₁ B₂ : Vec3 → Vec3} (hB₁ : Continuous B₁) (hc₁ : HasCompactSupport B₁)
    (hB₂ : Continuous B₂) (hc₂ : HasCompactSupport B₂)
    (S₁ S₂ : ℝ → Set ℂ) (z₀ z₁ : ℝ) :
    IntegrableOn
      (fun q : ℝ × ℂ × ℂ ↦
        ⟪B₁ (slabVec q.2.1 q.1), windingKernel (B₂ (slabVec q.2.2 q.1)) q.2.1 q.2.2⟫_ℝ)
      {q | q.1 ∈ Set.Ioo z₀ z₁ ∧ q.2.1 ∈ S₁ q.1 ∧ q.2.2 ∈ S₂ q.1} ∧
    (∀ x : Vec3,
      IntegrableOn (fun w₂ ↦ windingKernel (B₂ (slabVec w₂ (x 2))) (horizProj x) w₂)
        (S₂ (x 2))) := by
  have hB₂_comp : Continuous (fun p : ℂ × ℝ ↦ B₂ (slabVec p.1 p.2)) :=
    hB₂.comp slabVecCLE.continuous
  have hc₂_comp : HasCompactSupport (fun p : ℂ × ℝ ↦ B₂ (slabVec p.1 p.2)) :=
    hc₂.comp_homeomorph slabVecCLE.toHomeomorph
  refine ⟨?_, fun x ↦ (integrable_windingKernel_slice
    (hB₂_comp.comp (continuous_id.prodMk continuous_const))
    (hasCompactSupport_slice hc₂_comp (x 2)) (horizProj x)).integrableOn⟩
  obtain ⟨R₁, hR₁⟩ := hc₁.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hc₂.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M₁, hM1_nn, hM₁⟩ := exists_norm_bound_of_hasCompactSupport hB₁ hc₁
  obtain ⟨M₂, hM2_nn, hM₂⟩ := exists_norm_bound_of_hasCompactSupport hB₂ hc₂
  obtain ⟨R, hR0, hR1, hR2⟩ : ∃ R : ℝ, 0 ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R :=
    ⟨max (max R₁ R₂) 0, le_max_right _ _,
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  let hz : ℝ → ℝ := (Set.Icc (-R) R).indicator (fun _ ↦ (1 : ℝ))
  let hw₁ : ℂ → ℝ := (closedBall (0 : ℂ) R).indicator (fun _ ↦ (1 : ℝ))
  let gu : ℂ → ℝ := (closedBall (0 : ℂ) (2 * R)).indicator
    (fun u ↦ (2 * Real.pi * M₁ * M₂) * ‖fderiv ℝ planarNewtonianKernel u‖)
  have hhz : Integrable hz volume :=
    IntegrableOn.integrable_indicator (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne)
      measurableSet_Icc
  have hhw₁ : Integrable hw₁ volume :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne) measurableSet_closedBall
  have hgu : Integrable gu volume :=
    IntegrableOn.integrable_indicator
      ((locallyIntegrable_fderiv_planarNewtonianKernel.integrableOn_isCompact
        (isCompact_closedBall (0 : ℂ) (2 * R))).norm.const_mul (2 * Real.pi * M₁ * M₂))
      measurableSet_closedBall
  have h2d_meas : Measurable (fun p : ℂ × ℂ ↦ hw₁ p.1 * gu (p.1 - p.2)) :=
    ((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).mul
      (((measurable_const.mul (measurable_fderiv ℝ _).norm).indicator
        measurableSet_closedBall).comp (measurable_fst.sub measurable_snd))
  have h2d : Integrable (fun p : ℂ × ℂ ↦ hw₁ p.1 * gu (p.1 - p.2)) volume := by
    refine (integrable_prod_iff h2d_meas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun w₁ ↦ (hgu.comp_sub_left w₁).const_mul (hw₁ w₁), ?_⟩
    have hint_u : ∀ w₁ : ℂ, ∫ w₂ : ℂ, ‖hw₁ w₁ * gu (w₁ - w₂)‖ = hw₁ w₁ * ∫ u : ℂ, gu u :=
      fun w₁ ↦ by
        have hnn : ∀ w₂ : ℂ, ‖hw₁ w₁ * gu (w₁ - w₂)‖ = hw₁ w₁ * gu (w₁ - w₂) := fun w₂ ↦
          Real.norm_of_nonneg (mul_nonneg
            (indicator_nonneg (s := closedBall (0 : ℂ) R) (fun _ _ ↦ zero_le_one) w₁)
            (indicator_nonneg (s := closedBall (0 : ℂ) (2 * R)) (fun _ _ ↦ by positivity)
              (w₁ - w₂)))
        simp_rw [hnn, integral_const_mul, integral_sub_left_eq_self gu volume w₁]
    simp_rw [hint_u]; exact hhw₁.mul_const _
  have hdom : Integrable (fun q : ℝ × ℂ × ℂ ↦ hz q.1 * (hw₁ q.2.1 * gu (q.2.1 - q.2.2))) volume :=
    by simpa only [← Measure.volume_eq_prod] using hhz.mul_prod h2d
  have hker_meas : Measurable (fun q : ℝ × ℂ × ℂ ↦
      (‖q.2.1 - q.2.2‖ ^ 2)⁻¹ • horizVec (q.2.1 - q.2.2)) :=
    (((continuous_snd.fst.sub continuous_snd.snd).measurable.norm.pow_const 2).inv).smul
      ((slabVecCLE.continuous.comp (continuous_id.prodMk continuous_const)).comp
        (continuous_snd.fst.sub continuous_snd.snd)).measurable
  have haesm : AEStronglyMeasurable
      (fun q : ℝ × ℂ × ℂ ↦
        ⟪B₁ (slabVec q.2.1 q.1), windingKernel (B₂ (slabVec q.2.2 q.1)) q.2.1 q.2.2⟫_ℝ)
      volume :=
    (hB₁.comp (slabVecCLE.continuous.comp
      (continuous_snd.fst.prodMk continuous_fst))).aestronglyMeasurable.inner
      (continuous_crossProduct3D.comp_aestronglyMeasurable₂
        (hB₂.comp (slabVecCLE.continuous.comp
          (continuous_snd.snd.prodMk continuous_fst))).aestronglyMeasurable
        hker_meas.aestronglyMeasurable)
  have h_out_zero : ∀ {R₀ : ℝ} {B : Vec3 → Vec3} {w : ℂ} {z : ℝ},
      tsupport B ⊆ closedBall 0 R₀ → R₀ ≤ R →
      (z ∉ Set.Icc (-R) R ∨ w ∉ closedBall (0 : ℂ) R) → B (slabVec w z) = 0 := by
    intro R₀ B w z hsub hR₀ hor
    have hnorm_slab : ‖slabVec w z‖ ^ 2 = ‖w‖ ^ 2 + |z| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [slabVec_zero, slabVec_one, slabVec_two, Real.norm_eq_abs, sq_abs]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hR_lt : R < ‖slabVec w z‖ := by
      refine sq_lt_sq₀ hR0 (norm_nonneg _) |>.mp ?_
      rw [hnorm_slab]
      rcases hor with hz_not | hw_not
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz_not
        have hltz : R < |z| := lt_abs.mpr (Or.symm (by rcases hz_not with h | h <;>
          [left; right] <;> linarith))
        nlinarith [sq_nonneg ‖w‖, abs_nonneg z]
      · have hltw : R < ‖w‖ := by simpa [mem_closedBall_zero_iff, not_le] using hw_not
        nlinarith [sq_nonneg |z|, norm_nonneg w]
    exact image_eq_zero_of_notMem_tsupport
      fun hm ↦ (hR₀.trans_lt hR_lt).not_ge (mem_closedBall_zero_iff.mp (hsub hm))
  refine (hdom.mono haesm (Eventually.of_forall fun ⟨z, w₁, w₂⟩ ↦ ?_)).integrableOn
  by_cases hsupp : z ∈ Set.Icc (-R) R ∧ w₁ ∈ closedBall (0 : ℂ) R ∧ w₂ ∈ closedBall (0 : ℂ) R
  · rcases hsupp with ⟨hz_mem, hw1_mem, hw2_mem⟩
    have hsub_mem : w₁ - w₂ ∈ closedBall (0 : ℂ) (2 * R) := by
      rw [mem_closedBall_zero_iff] at hw1_mem hw2_mem ⊢
      calc ‖w₁ - w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_sub_le w₁ w₂
        _ ≤ R + R := add_le_add hw1_mem hw2_mem
        _ = 2 * R := by ring
    simp only [hz, hw₁, gu, indicator_of_mem hz_mem, indicator_of_mem hw1_mem,
      indicator_of_mem hsub_mem, one_mul]
    have hwk := (norm_windingKernel_le (B₂ (slabVec w₂ z)) w₁ w₂).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM₂ (slabVec w₂ z)) (by positivity)) (norm_nonneg _))
    refine le_trans (norm_inner_le_norm _ _) ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (hM₁ (slabVec w₁ z)) hwk (norm_nonneg _) hM1_nn).trans_eq (by ring)
  · have hzero : ⟪B₁ (slabVec w₁ z), windingKernel (B₂ (slabVec w₂ z)) w₁ w₂⟫_ℝ = 0 := by
      by_cases h1 : z ∉ Set.Icc (-R) R ∨ w₁ ∉ closedBall (0 : ℂ) R
      · simp [h_out_zero hR₁ hR1 h1]
      · push Not at h1
        have hw2 : w₂ ∉ closedBall (0 : ℂ) R := fun h ↦ hsupp ⟨h1.1, h1.2, h⟩
        simp [h_out_zero hR₂ hR2 (Or.inr hw2)]
    have h1 : 0 ≤ hz z := indicator_nonneg (fun _ _ ↦ zero_le_one) z
    have h2 : 0 ≤ hw₁ w₁ := indicator_nonneg (fun _ _ ↦ zero_le_one) w₁
    have h3 : 0 ≤ gu (w₁ - w₂) := indicator_nonneg (fun _ _ ↦ by positivity) (w₁ - w₂)
    dsimp only
    rw [hzero, norm_zero, Real.norm_of_nonneg (mul_nonneg h1 (mul_nonneg h2 h3))]
    exact mul_nonneg h1 (mul_nonneg h2 h3)

/-- **Potential representation of mutual winding helicity.** Under joint integrability on the
horizontal slab, mutual winding helicity equals the $L^2$ inner product of the slice winding vector
potential $\mathbf{A}^W_{S_2}(\mathbf{B}_2)$ against $\mathbf{B}_1$ over `slabDomain S₁ z₀ z₁`. -/
theorem windingHelicityMutual_eq_integral_windingPotential
    {S₁ S₂ : ℝ → Set ℂ} {z₀ z₁ : ℝ} {B₁ B₂ : Vec3 → Vec3}
    (hS₁ : MeasurableSet {(w, z) : ℂ × ℝ | w ∈ S₁ z})
    (hS₂ : MeasurableSet {(w, z) : ℂ × ℝ | w ∈ S₂ z})
    (hint : IntegrableOn
      (fun q : ℝ × ℂ × ℂ ↦
        ⟪B₁ (slabVec q.2.1 q.1), windingKernel (B₂ (slabVec q.2.2 q.1)) q.2.1 q.2.2⟫_ℝ)
      {q | q.1 ∈ Set.Ioo z₀ z₁ ∧ q.2.1 ∈ S₁ q.1 ∧ q.2.2 ∈ S₂ q.1})
    (hslice : ∀ x ∈ slabDomain S₁ z₀ z₁,
      IntegrableOn (fun w₂ ↦ windingKernel (B₂ (slabVec w₂ (x 2))) (horizProj x) w₂) (S₂ (x 2))) :
    windingHelicityMutual S₁ S₂ z₀ z₁ B₁ B₂ =
      ∫ x in slabDomain S₁ z₀ z₁, ⟪windingPotentialOn (S₂ (x 2)) B₂ x, B₁ x⟫_ℝ := by
  obtain ⟨hs₁, hs₂, hD, _, hT⟩ := measurableSet_slab_tuple (z₀ := z₀) (z₁ := z₁) hS₁ hS₂
  let T : Set (ℝ × ℂ × ℂ) :=
    {q | q.1 ∈ Set.Ioo z₀ z₁ ∧ q.2.1 ∈ S₁ q.1 ∧ q.2.2 ∈ S₂ q.1}
  let f : ℝ × ℂ × ℂ → ℝ := fun q ↦
    ⟪B₁ (slabVec q.2.1 q.1), windingKernel (B₂ (slabVec q.2.2 q.1)) q.2.1 q.2.2⟫_ℝ
  have hT_ind : Integrable (T.indicator f) := (integrable_indicator_iff hT).mpr hint
  have h_lhs : ∫ z in Set.Ioo z₀ z₁, ∫ p in S₁ z ×ˢ S₂ z, f (z, p) = ∫ q, T.indicator f q := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℂ × ℂ), integral_prod _ hT_ind,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Set.Ioo z₀ z₁
    · rw [indicator_of_mem hz, ← integral_indicator ((hs₁ z).prod (hs₂ z))]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      by_cases hp : p ∈ S₁ z ×ˢ S₂ z
      · rw [indicator_of_mem hp, indicator_of_mem (show (z, p) ∈ T from ⟨hz, hp.1, hp.2⟩)]
      · rw [indicator_of_notMem hp,
          indicator_of_notMem (fun h : (z, p) ∈ T ↦ hp ⟨h.2.1, h.2.2⟩)]
    · have hzero : ∀ p : ℂ × ℂ, T.indicator f (z, p) = 0 :=
        fun p ↦ indicator_of_notMem (fun h : (z, p) ∈ T ↦ hz h.1) _
      simp_rw [hzero]; simp [hz]
  have h_swap : ∫ q, T.indicator f q =
      ∫ r : (ℂ × ℝ) × ℂ, T.indicator f (tripleSlabMeasEquiv.symm r) := by
    simpa only [← Measure.volume_eq_prod] using
      (volume_preserving_tripleSlabMeasEquiv.symm.integral_comp
        tripleSlabMeasEquiv.symm.measurableEmbedding (T.indicator f)).symm
  have h_fub2 : ∫ r : (ℂ × ℝ) × ℂ, T.indicator f (tripleSlabMeasEquiv.symm r) =
      ∫ u : ℂ × ℝ, ∫ w₂ : ℂ, T.indicator f (u.2, u.1, w₂) := by
    have hint2 : Integrable (fun r : (ℂ × ℝ) × ℂ ↦ T.indicator f (tripleSlabMeasEquiv.symm r)) :=
      (volume_preserving_tripleSlabMeasEquiv.symm.integrable_comp_emb
        tripleSlabMeasEquiv.symm.measurableEmbedding).mpr hT_ind
    rw [Measure.volume_eq_prod, integral_prod _ hint2]; rfl
  let D : Set (ℂ × ℝ) := {u | u.1 ∈ S₁ u.2 ∧ u.2 ∈ Set.Ioo z₀ z₁}
  have h_inner_u : ∀ u : ℂ × ℝ, (∫ w₂ : ℂ, T.indicator f (u.2, u.1, w₂)) =
      D.indicator (fun u ↦ (2 * Real.pi) *
        ⟪windingPotentialOn (S₂ u.2) B₂ (slabVec u.1 u.2), B₁ (slabVec u.1 u.2)⟫_ℝ) u :=
    fun ⟨w₁, z⟩ ↦ by
      by_cases hu : (w₁, z) ∈ D
      · have hu' : w₁ ∈ S₁ z ∧ z ∈ Set.Ioo z₀ z₁ := by simpa [D] using hu
        have hx : slabVec w₁ z ∈ slabDomain S₁ z₀ z₁ := by simpa [slabDomain] using hu'
        have hslice_u := hslice (slabVec w₁ z) hx
        simp only [slabVec_two, horizProj_slabVec] at hslice_u
        have h_eq_ind : (fun w₂ : ℂ ↦ T.indicator f (z, w₁, w₂)) =
            (S₂ z).indicator (fun w₂ ↦ ⟪B₁ (slabVec w₁ z),
              windingKernel (B₂ (slabVec w₂ z)) w₁ w₂⟫_ℝ) := funext fun w₂ ↦ by
          by_cases hw₂ : w₂ ∈ S₂ z
          · rw [indicator_of_mem hw₂,
              indicator_of_mem (show (z, w₁, w₂) ∈ T from ⟨hu'.2, hu'.1, hw₂⟩)]
          · rw [indicator_of_notMem hw₂,
              indicator_of_notMem (fun h : (z, w₁, w₂) ∈ T ↦ hw₂ h.2.2)]
        rw [indicator_of_mem hu, h_eq_ind, integral_indicator (hs₂ z)]
        change (∫ w₂ in S₂ z, (innerSL ℝ (B₁ (slabVec w₁ z)))
          (windingKernel (B₂ (slabVec w₂ z)) w₁ w₂)) = _
        rw [(innerSL ℝ (B₁ (slabVec w₁ z))).integral_comp_comm hslice_u]
        dsimp only
        rw [innerSL_apply_apply, windingPotentialOn_apply, slabVec_two, horizProj_slabVec,
          inner_smul_left, real_inner_comm]
        simp only [conj_trivial]
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        field_simp
      · have hzero : ∀ w₂ : ℂ, T.indicator f (z, w₁, w₂) = 0 :=
          fun w₂ ↦ indicator_of_notMem (fun h : (z, w₁, w₂) ∈ T ↦ hu ⟨h.2.1, h.1⟩) _
        simp_rw [hzero]; simp [hu]
  have h_vec3 : ∫ u : ℂ × ℝ, D.indicator (fun u ↦ (2 * Real.pi) *
      ⟪windingPotentialOn (S₂ u.2) B₂ (slabVec u.1 u.2), B₁ (slabVec u.1 u.2)⟫_ℝ) u =
      (2 * Real.pi) * ∫ x in slabDomain S₁ z₀ z₁,
        ⟪windingPotentialOn (S₂ (x 2)) B₂ x, B₁ x⟫_ℝ := by
    have hpre : slabMeasEquiv ⁻¹' slabDomain S₁ z₀ z₁ = D := by
      ext ⟨w₁, z⟩; simp [D, slabDomain, slabMeasEquiv_apply]
    have h_emb := volume_preserving_slabMeasEquiv.setIntegral_preimage_emb
      slabMeasEquiv.measurableEmbedding
      (fun x ↦ ⟪windingPotentialOn (S₂ (x 2)) B₂ x, B₁ x⟫_ℝ) (slabDomain S₁ z₀ z₁)
    rw [hpre] at h_emb
    simp_rw [slabMeasEquiv_apply, slabVec_two] at h_emb
    rw [← h_emb, ← integral_const_mul, ← integral_indicator hD]
  rw [windingHelicityMutual_apply, h_lhs, h_swap, h_fub2]
  simp_rw [h_inner_u]
  rw [h_vec3, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Symmetry of mutual winding helicity under simultaneous exchange of the two fields and their
cross-section families: $H^W_{S_1, S_2}(\mathbf{B}_1, \mathbf{B}_2) =
H^W_{S_2, S_1}(\mathbf{B}_2, \mathbf{B}_1)$. -/
theorem integral_inner_windingPotential_symm (S₁ S₂ : ℝ → Set ℂ) (z₀ z₁ : ℝ)
    (B₁ B₂ : Vec3 → Vec3) :
    windingHelicityMutual S₁ S₂ z₀ z₁ B₁ B₂ = windingHelicityMutual S₂ S₁ z₀ z₁ B₂ B₁ := by
  rw [windingHelicityMutual_apply, windingHelicityMutual_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
  have hswap : (fun p : ℂ × ℂ ↦
      ⟪B₁ (slabVec p.1 z), windingKernel (B₂ (slabVec p.2 z)) p.1 p.2⟫_ℝ) =
      fun p : ℂ × ℂ ↦
        ⟪B₂ (slabVec p.swap.1 z), windingKernel (B₁ (slabVec p.swap.2 z)) p.swap.1 p.swap.2⟫_ℝ :=
    funext fun p ↦ inner_windingKernel_swap (B₁ (slabVec p.1 z)) (B₂ (slabVec p.2 z)) p.1 p.2
  rw [hswap, Measure.volume_eq_prod]
  exact setIntegral_prod_swap (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))
    (S₂ z) (S₁ z) (fun p : ℂ × ℂ ↦
      ⟪B₂ (slabVec p.1 z), windingKernel (B₁ (slabVec p.2 z)) p.1 p.2⟫_ℝ)

private lemma integrableOn_slice_and_outer_of_integrableOn_slab
    {S₁ S₂ : ℝ → Set ℂ} {z₀ z₁ : ℝ} {f : ℝ × ℂ × ℂ → ℝ}
    (hS₁ : MeasurableSet {(w, z) : ℂ × ℝ | w ∈ S₁ z})
    (hS₂ : MeasurableSet {(w, z) : ℂ × ℝ | w ∈ S₂ z})
    (hint : IntegrableOn f {q : ℝ × ℂ × ℂ | q.1 ∈ Set.Ioo z₀ z₁ ∧ q.2.1 ∈ S₁ q.1 ∧
      q.2.2 ∈ S₂ q.1}) :
    (∀ᵐ z ∂(volume.restrict (Set.Ioo z₀ z₁)),
      IntegrableOn (fun p : ℂ × ℂ ↦ f (z, p)) (S₁ z ×ˢ S₂ z)) ∧
    IntegrableOn (fun z : ℝ ↦ ∫ p in S₁ z ×ˢ S₂ z, f (z, p)) (Set.Ioo z₀ z₁) := by
  obtain ⟨hs₁, hs₂, -, -, hT⟩ := measurableSet_slab_tuple (z₀ := z₀) (z₁ := z₁) hS₁ hS₂
  let T : Set (ℝ × ℂ × ℂ) :=
    {q | q.1 ∈ Set.Ioo z₀ z₁ ∧ q.2.1 ∈ S₁ q.1 ∧ q.2.2 ∈ S₂ q.1}
  have hT_ind : Integrable (T.indicator f) := (integrable_indicator_iff hT).mpr hint
  have hT_prod : Integrable (T.indicator f) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using hT_ind
  have h_ae := hT_prod.prod_right_ae
  have h_out := hT_prod.integral_prod_left
  have hslice_eq : ∀ z ∈ Set.Ioo z₀ z₁,
      (fun p : ℂ × ℂ ↦ T.indicator f (z, p)) = (S₁ z ×ˢ S₂ z).indicator (fun p ↦ f (z, p)) :=
    fun z hz ↦ funext fun p ↦ by
      by_cases hp : p ∈ S₁ z ×ˢ S₂ z
      · rw [indicator_of_mem hp, indicator_of_mem (show (z, p) ∈ T from ⟨hz, hp.1, hp.2⟩)]
      · rw [indicator_of_notMem hp,
          indicator_of_notMem (fun h : (z, p) ∈ T ↦ hp ⟨h.2.1, h.2.2⟩)]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae h_ae, ae_restrict_mem measurableSet_Ioo] with z hz hzm
    have h1 : Integrable ((S₁ z ×ˢ S₂ z).indicator (fun p : ℂ × ℂ ↦ f (z, p))) := by
      simpa [hslice_eq z hzm] using hz
    exact (integrable_indicator_iff ((hs₁ z).prod (hs₂ z))).mp h1
  · have hout_eq : ∀ z : ℝ, (∫ p : ℂ × ℂ, T.indicator f (z, p)) =
        (Set.Ioo z₀ z₁).indicator (fun z ↦ ∫ p in S₁ z ×ˢ S₂ z, f (z, p)) z := fun z ↦ by
      by_cases hz : z ∈ Set.Ioo z₀ z₁
      · rw [indicator_of_mem hz,
          integral_congr_ae (Eventually.of_forall (congr_fun (hslice_eq z hz))),
          integral_indicator ((hs₁ z).prod (hs₂ z))]
      · have hzero : ∀ p : ℂ × ℂ, T.indicator f (z, p) = 0 := fun p ↦
          indicator_of_notMem (fun h ↦ hz (by simpa [T] using h.1)) _
        simp_rw [hzero]; simp [hz]
    simp_rw [hout_eq] at h_out
    exact (integrable_indicator_iff measurableSet_Ioo).mp h_out

/-- Additivity of mutual winding helicity in the first vector field argument. -/
theorem windingHelicityMutual_add_left {S₁ S₂ : ℝ → Set ℂ} {z₀ z₁ : ℝ}
    {B₁ B₁' B₂ : Vec3 → Vec3}
    (hS₁ : MeasurableSet {(w, z) : ℂ × ℝ | w ∈ S₁ z})
    (hS₂ : MeasurableSet {(w, z) : ℂ × ℝ | w ∈ S₂ z})
    (h₁ : IntegrableOn (fun q : ℝ × ℂ × ℂ ↦
      ⟪B₁ (slabVec q.2.1 q.1), windingKernel (B₂ (slabVec q.2.2 q.1)) q.2.1 q.2.2⟫_ℝ)
      {q | q.1 ∈ Set.Ioo z₀ z₁ ∧ q.2.1 ∈ S₁ q.1 ∧ q.2.2 ∈ S₂ q.1})
    (h₂ : IntegrableOn (fun q : ℝ × ℂ × ℂ ↦
      ⟪B₁' (slabVec q.2.1 q.1), windingKernel (B₂ (slabVec q.2.2 q.1)) q.2.1 q.2.2⟫_ℝ)
      {q | q.1 ∈ Set.Ioo z₀ z₁ ∧ q.2.1 ∈ S₁ q.1 ∧ q.2.2 ∈ S₂ q.1}) :
    windingHelicityMutual S₁ S₂ z₀ z₁ (B₁ + B₁') B₂ =
      windingHelicityMutual S₁ S₂ z₀ z₁ B₁ B₂ +
        windingHelicityMutual S₁ S₂ z₀ z₁ B₁' B₂ := by
  obtain ⟨ha1, ho1⟩ := integrableOn_slice_and_outer_of_integrableOn_slab hS₁ hS₂ h₁
  obtain ⟨ha2, ho2⟩ := integrableOn_slice_and_outer_of_integrableOn_slab hS₁ hS₂ h₂
  dsimp only at ha1 ha2 ho1 ho2
  rw [windingHelicityMutual_apply, windingHelicityMutual_apply, windingHelicityMutual_apply,
    ← mul_add, ← integral_add ho1 ho2]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp ha1,
    (ae_restrict_iff' measurableSet_Ioo).mp ha2] with z hz1 hz2 hzm
  simp only [Pi.add_apply, inner_add_left]
  exact integral_add (hz1 hzm) (hz2 hzm)

/-- Additivity of mutual winding helicity in the second vector field argument. -/
theorem windingHelicityMutual_add_right {S₁ S₂ : ℝ → Set ℂ} {z₀ z₁ : ℝ}
    {B₁ B₂ B₂' : Vec3 → Vec3}
    (hS₁ : MeasurableSet {(w, z) : ℂ × ℝ | w ∈ S₁ z})
    (hS₂ : MeasurableSet {(w, z) : ℂ × ℝ | w ∈ S₂ z})
    (h₁ : IntegrableOn (fun q : ℝ × ℂ × ℂ ↦
      ⟪B₁ (slabVec q.2.1 q.1), windingKernel (B₂ (slabVec q.2.2 q.1)) q.2.1 q.2.2⟫_ℝ)
      {q | q.1 ∈ Set.Ioo z₀ z₁ ∧ q.2.1 ∈ S₁ q.1 ∧ q.2.2 ∈ S₂ q.1})
    (h₂ : IntegrableOn (fun q : ℝ × ℂ × ℂ ↦
      ⟪B₁ (slabVec q.2.1 q.1), windingKernel (B₂' (slabVec q.2.2 q.1)) q.2.1 q.2.2⟫_ℝ)
      {q | q.1 ∈ Set.Ioo z₀ z₁ ∧ q.2.1 ∈ S₁ q.1 ∧ q.2.2 ∈ S₂ q.1}) :
    windingHelicityMutual S₁ S₂ z₀ z₁ B₁ (B₂ + B₂') =
      windingHelicityMutual S₁ S₂ z₀ z₁ B₁ B₂ +
        windingHelicityMutual S₁ S₂ z₀ z₁ B₁ B₂' := by
  obtain ⟨ha1, ho1⟩ := integrableOn_slice_and_outer_of_integrableOn_slab hS₁ hS₂ h₁
  obtain ⟨ha2, ho2⟩ := integrableOn_slice_and_outer_of_integrableOn_slab hS₁ hS₂ h₂
  dsimp only at ha1 ha2 ho1 ho2
  rw [windingHelicityMutual_apply, windingHelicityMutual_apply, windingHelicityMutual_apply,
    ← mul_add, ← integral_add ho1 ho2]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp ha1,
    (ae_restrict_iff' measurableSet_Ioo).mp ha2] with z hz1 hz2 hzm
  simp only [Pi.add_apply, windingKernel_add_left, inner_add_right]
  exact integral_add (hz1 hzm) (hz2 hzm)

/-- Scalar homogeneity of mutual winding helicity in the first vector field argument. -/
theorem windingHelicityMutual_smul_left (S₁ S₂ : ℝ → Set ℂ) (z₀ z₁ c : ℝ)
    (B₁ B₂ : Vec3 → Vec3) :
    windingHelicityMutual S₁ S₂ z₀ z₁ (c • B₁) B₂ =
      c * windingHelicityMutual S₁ S₂ z₀ z₁ B₁ B₂ := by
  simp only [windingHelicityMutual_apply, Pi.smul_apply, real_inner_smul_left,
    integral_const_mul]
  ring

/-- Scalar homogeneity of mutual winding helicity in the second vector field argument. -/
theorem windingHelicityMutual_smul_right (S₁ S₂ : ℝ → Set ℂ) (z₀ z₁ c : ℝ)
    (B₁ B₂ : Vec3 → Vec3) :
    windingHelicityMutual S₁ S₂ z₀ z₁ B₁ (c • B₂) =
      c * windingHelicityMutual S₁ S₂ z₀ z₁ B₁ B₂ := by
  rw [integral_inner_windingPotential_symm, windingHelicityMutual_smul_left,
    integral_inner_windingPotential_symm]

/-- Pointwise equivalence between the winding kernel pairing $\langle \mathbf{B}_1,
\mathbf{K}(\mathbf{B}_2; w_1, w_2)\rangle$ and the angular winding rate weighted by vertical
fluxes $\mathrm{planarAngleRate}(w_1, w_2, v_1, v_2) \cdot B_{1,z} B_{2,z}$. -/
theorem inner_windingKernel_eq_planarAngleRate {B₁ B₂ : Vec3} {w₁ w₂ v₁ v₂ : ℂ}
    (h₁ : B₁ 2 • v₁ = horizProj B₁) (h₂ : B₂ 2 • v₂ = horizProj B₂) :
    ⟪B₁, windingKernel B₂ w₁ w₂⟫_ℝ =
      planarAngleRate w₁ w₂ v₁ v₂ * (B₁ 2 * B₂ 2) := by
  have hb10 : B₁ 0 = B₁ 2 * v₁.re := by
    simpa [horizProj_def, Complex.real_smul] using congrArg Complex.re h₁.symm
  have hb11 : B₁ 1 = B₁ 2 * v₁.im := by
    simpa [horizProj_def, Complex.real_smul] using congrArg Complex.im h₁.symm
  have hb20 : B₂ 0 = B₂ 2 * v₂.re := by
    simpa [horizProj_def, Complex.real_smul] using congrArg Complex.re h₂.symm
  have hb21 : B₂ 1 = B₂ 2 * v₂.im := by
    simpa [horizProj_def, Complex.real_smul] using congrArg Complex.im h₂.symm
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, windingKernel_zero_coord,
    windingKernel_one_coord, windingKernel_two_coord, planarAngleRate_def]
  rw [hb10, hb11, hb20, hb21]
  ring

/-- Horizontal field-line tangent slope $\mathbf{B}_\perp(x) / B_z(x) \in \mathbb{C}$
(extended by $0$ where $B_z(x) = 0$ via Lean's totalized inverse). -/
def fieldLineTangent (B : Vec3 → Vec3) (x : Vec3) : ℂ :=
  (B x 2)⁻¹ • horizProj (B x)

lemma fieldLineTangent_def (B : Vec3 → Vec3) (x : Vec3) :
    fieldLineTangent B x = (B x 2)⁻¹ • horizProj (B x) := rfl

@[simp, grind =] lemma fieldLineTangent_apply (B : Vec3 → Vec3) (x : Vec3) :
    fieldLineTangent B x = (B x 2)⁻¹ • horizProj (B x) := rfl

/-- Recovering $\mathbf{B}_\perp(x) = B_z(x) \cdot \mathrm{fieldLineTangent}(\mathbf{B}, x)$
whenever $B_z(x) = 0 \implies \mathbf{B}_\perp(x) = 0$ (in particular, wherever $B_z(x) \neq 0$). -/
theorem bz_smul_fieldLineTangent {B : Vec3 → Vec3} {x : Vec3}
    (h : B x 2 = 0 → horizProj (B x) = 0) :
    B x 2 • fieldLineTangent B x = horizProj (B x) := by
  by_cases hBz : B x 2 = 0
  · simp [hBz, h hBz]
  · rw [fieldLineTangent_def, smul_smul, mul_inv_cancel₀ hBz, one_smul]

/-- **Winding-rate representation of winding helicity.** When field lines have horizontal velocity
$v(z, w)$ satisfying $B_z(w, z) v(z, w) = \mathbf{B}_\perp(w, z)$, mutual winding helicity equals
$$\frac{1}{2\pi} \int_{z_0}^{z_1} \int_{S_1(z) \times S_2(z)}
\frac{\mathrm{d}\theta}{\mathrm{d}z}(w_1, w_2) \, B_z(w_1, z) B_z(w_2, z) \, dw_1\,dw_2\,dz.$$ -/
theorem windingHelicityMutual_eq_integral_planarAngleRate
    (S₁ S₂ : ℝ → Set ℂ) (z₀ z₁ : ℝ) (B : Vec3 → Vec3) (v : ℝ → ℂ → ℂ)
    (hv : ∀ z w, B (slabVec w z) 2 • v z w = horizProj (B (slabVec w z))) :
    windingHelicityMutual S₁ S₂ z₀ z₁ B B =
      (2 * Real.pi)⁻¹ * ∫ z in Set.Ioo z₀ z₁, ∫ p in S₁ z ×ˢ S₂ z,
        planarAngleRate p.1 p.2 (v z p.1) (v z p.2) *
          (B (slabVec p.1 z) 2 * B (slabVec p.2 z) 2) := by
  simp_rw [windingHelicityMutual_apply, inner_windingKernel_eq_planarAngleRate (hv _ _) (hv _ _)]

/-- **Intrinsic field-line tangent winding-rate representation.** Whenever $S_1(z), S_2(z)$ are
measurable slices and $B_z(w, z) = 0 \implies \mathbf{B}_\perp(w, z) = 0$ on
$S_1(z) \cup S_2(z)$ for $z \in (z_0, z_1)$ (in particular, wherever $B_z \neq 0$ inside flux
tubes and $\mathbf{B} = 0$ outside), mutual winding helicity equals the flux-weighted integral of
`planarAngleRate` evaluated directly on `fieldLineTangent B`. -/
theorem windingHelicityMutual_eq_integral_fieldLineTangent
    {S₁ S₂ : ℝ → Set ℂ} {z₀ z₁ : ℝ} {B : Vec3 → Vec3}
    (hS₁ : ∀ z ∈ Set.Ioo z₀ z₁, MeasurableSet (S₁ z))
    (hS₂ : ∀ z ∈ Set.Ioo z₀ z₁, MeasurableSet (S₂ z))
    (hB : ∀ z ∈ Set.Ioo z₀ z₁, ∀ w, (w ∈ S₁ z ∨ w ∈ S₂ z) →
      B (slabVec w z) 2 = 0 → horizProj (B (slabVec w z)) = 0) :
    windingHelicityMutual S₁ S₂ z₀ z₁ B B =
      (2 * Real.pi)⁻¹ * ∫ z in Set.Ioo z₀ z₁, ∫ p in S₁ z ×ˢ S₂ z,
        planarAngleRate p.1 p.2
          (fieldLineTangent B (slabVec p.1 z)) (fieldLineTangent B (slabVec p.2 z)) *
          (B (slabVec p.1 z) 2 * B (slabVec p.2 z) 2) := by
  rw [windingHelicityMutual_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  refine setIntegral_congr_fun ((hS₁ z hz).prod (hS₂ z hz)) fun p hp ↦ ?_
  exact inner_windingKernel_eq_planarAngleRate
    (bz_smul_fieldLineTangent (hB z hz p.1 (Or.inl hp.1)))
    (bz_smul_fieldLineTangent (hB z hz p.2 (Or.inr hp.2)))

end WindingHelicity

/-! ### Twisted Flux-Rope Field and Non-Vacuity Witness -/

section TwistedFluxRope

/-- Axisymmetric twisted magnetic flux-rope field
$$\mathbf{B}(x_0, x_1, x_2) = \bigl(-x_1 c\,\chi(x_0^2 + x_1^2),\; x_0 c\,\chi(x_0^2 + x_1^2),\;
b\,\chi(x_0^2 + x_1^2)\bigr).$$ -/
def twistedFluxRopeField (c b : ℝ) (χ : ℝ → ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2
    ![-x 1 * (c * χ (x 0 ^ 2 + x 1 ^ 2)), x 0 * (c * χ (x 0 ^ 2 + x 1 ^ 2)),
      b * χ (x 0 ^ 2 + x 1 ^ 2)]

lemma twistedFluxRopeField_def (c b : ℝ) (χ : ℝ → ℝ) (x : Vec3) :
    twistedFluxRopeField c b χ x = WithLp.toLp 2
      ![-x 1 * (c * χ (x 0 ^ 2 + x 1 ^ 2)), x 0 * (c * χ (x 0 ^ 2 + x 1 ^ 2)),
        b * χ (x 0 ^ 2 + x 1 ^ 2)] := rfl

@[simp, grind =] lemma twistedFluxRopeField_zero_coord (c b : ℝ) (χ : ℝ → ℝ) (x : Vec3) :
    twistedFluxRopeField c b χ x 0 = -x 1 * (c * χ (x 0 ^ 2 + x 1 ^ 2)) := rfl

@[simp, grind =] lemma twistedFluxRopeField_one_coord (c b : ℝ) (χ : ℝ → ℝ) (x : Vec3) :
    twistedFluxRopeField c b χ x 1 = x 0 * (c * χ (x 0 ^ 2 + x 1 ^ 2)) := rfl

@[simp, grind =] lemma twistedFluxRopeField_two_coord (c b : ℝ) (χ : ℝ → ℝ) (x : Vec3) :
    twistedFluxRopeField c b χ x 2 = b * χ (x 0 ^ 2 + x 1 ^ 2) := rfl

lemma contDiff_twistedFluxRopeField (c b : ℝ) {n : WithTop ℕ∞} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ n χ) : ContDiff ℝ n (twistedFluxRopeField c b χ) := by
  have hr : ContDiff ℝ n (fun x : Vec3 ↦ x 0 ^ 2 + x 1 ^ 2) :=
    ((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.pow 2).add ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.pow 2)
  have hprof : ContDiff ℝ n (fun x : Vec3 ↦ χ (x 0 ^ 2 + x 1 ^ 2)) := hχ.comp hr
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun j ↦ ?_)
  fin_cases j
  · exact (proj 1 : Vec3 →L[ℝ] ℝ).contDiff.neg.mul (contDiff_const.mul hprof)
  · exact (proj 0 : Vec3 →L[ℝ] ℝ).contDiff.mul (contDiff_const.mul hprof)
  · exact contDiff_const.mul hprof

private lemma hasFDerivAt_twistedFluxRopeField_coords (c b : ℝ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (x : Vec3) :
    let r2 : Vec3 → ℝ := fun y ↦ y 0 ^ 2 + y 1 ^ 2
    let dr2 : Vec3 →L[ℝ] ℝ := (2 * x 0) • (proj 0 : Vec3 →L[ℝ] ℝ) +
      (2 * x 1) • (proj 1 : Vec3 →L[ℝ] ℝ)
    let dprof : Vec3 →L[ℝ] ℝ := deriv χ (r2 x) • dr2
    HasFDerivAt (fun y ↦ twistedFluxRopeField c b χ y 0)
      ((-(c * χ (r2 x))) • (proj 1 : Vec3 →L[ℝ] ℝ) + (-x 1 * c) • dprof) x ∧
    HasFDerivAt (fun y ↦ twistedFluxRopeField c b χ y 1)
      ((c * χ (r2 x)) • (proj 0 : Vec3 →L[ℝ] ℝ) + (x 0 * c) • dprof) x ∧
    HasFDerivAt (fun y ↦ twistedFluxRopeField c b χ y 2) (b • dprof) x := by
  intro r2 dr2 dprof
  have hdr2 : HasFDerivAt r2 dr2 x := by
    have h0 : HasFDerivAt (fun y : Vec3 ↦ y 0 ^ 2) ((2 * x 0) • (proj 0 : Vec3 →L[ℝ] ℝ)) x := by
      simpa [smul_smul, mul_comm] using (proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt.pow 2
    have h1 : HasFDerivAt (fun y : Vec3 ↦ y 1 ^ 2) ((2 * x 1) • (proj 1 : Vec3 →L[ℝ] ℝ)) x := by
      simpa [smul_smul, mul_comm] using (proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt.pow 2
    exact h0.add h1
  have hprof : HasFDerivAt (fun y ↦ χ (r2 y)) dprof x :=
    ((hχ.differentiable one_ne_zero (r2 x)).hasDerivAt).comp_hasFDerivAt x hdr2
  refine ⟨?_, ?_, ?_⟩
  · refine ((proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt.neg.mul (hprof.const_mul c)).congr_fderiv ?_
    ext v; simp [dprof, dr2, r2]; ring
  · refine ((proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt.mul (hprof.const_mul c)).congr_fderiv ?_
    ext v; simp [dprof, dr2, r2]; ring
  · exact hprof.const_mul b

/-- Every $C^1$ twisted flux-rope field $\mathbf{B}_{c,b,\chi}$ is divergence-free everywhere on
$\mathbb{R}^3$. -/
theorem spatialDiv_twistedFluxRopeField_eq_zero (c b : ℝ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (x : Vec3) :
    spatialDiv (twistedFluxRopeField c b χ) x = 0 := by
  obtain ⟨hd0, hd1, hd2⟩ := hasFDerivAt_twistedFluxRopeField_coords c b hχ x
  rw [spatialDiv_apply, Fin.sum_univ_three, hd0.fderiv, hd1.fderiv, hd2.fderiv]
  simp; ring

private lemma inner_twistedFluxRopeField_vecCurl (b c : ℝ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (x : Vec3) :
    ⟪twistedFluxRopeField b c χ x, vecCurl (twistedFluxRopeField b c χ) x⟫_ℝ =
      2 * b * c * χ (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
  obtain ⟨hd0, hd1, hd2⟩ := hasFDerivAt_twistedFluxRopeField_coords b c hχ x
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, vecCurl_apply, curlIndexPair_zero,
    curlIndexPair_one, curlIndexPair_two]
  rw [hd0.fderiv, hd1.fderiv, hd2.fderiv]
  simp; ring

private lemma planarConvolution_add {f g : ℂ → ℝ} (hf : Continuous f) (hcf : HasCompactSupport f)
    (hg : Continuous g) (hcg : HasCompactSupport g) :
    planarNewtonianKernel ⋆ (f + g) = (planarNewtonianKernel ⋆ f) + (planarNewtonianKernel ⋆ g) :=
  (hcf.convolutionExists_right (lsmul ℝ ℝ) locallyIntegrable_planarNewtonianKernel hf).distrib_add
    (hcg.convolutionExists_right (lsmul ℝ ℝ) locallyIntegrable_planarNewtonianKernel hg)

private lemma planarConvolution_neg (f : ℂ → ℝ) :
    planarNewtonianKernel ⋆ (-f) = -(planarNewtonianKernel ⋆ f) := by
  ext u
  simp only [convolution_def, lsmul_apply, smul_eq_mul, Pi.neg_apply, mul_neg, integral_neg]

private lemma planarConvolution_sub {f g : ℂ → ℝ} (hf : Continuous f) (hcf : HasCompactSupport f)
    (hg : Continuous g) (hcg : HasCompactSupport g) :
    planarNewtonianKernel ⋆ (f - g) =
      (planarNewtonianKernel ⋆ f) - (planarNewtonianKernel ⋆ g) := by
  rw [sub_eq_add_neg, planarConvolution_add hf hcf hg.neg hcg.neg, planarConvolution_neg,
    sub_eq_add_neg]

private lemma windingPotential_vecCurl_eq_of_slice {F : Vec3 → Vec3}
    (hF : ContDiff ℝ 2 F) (hcF : HasCompactSupport F) {z : ℝ}
    (hz0 : ∀ ζ : ℂ, fderiv ℝ (fun y ↦ F y 0) (slabVec ζ z) (single 2 1) = 0)
    (hz1 : ∀ ζ : ℂ, fderiv ℝ (fun y ↦ F y 1) (slabVec ζ z) (single 2 1) = 0)
    (hpdiv : ∀ ζ : ℂ, planarDiv F (slabVec ζ z) = 0) (w : ℂ) :
    windingPotential (vecCurl F) (slabVec w z) = F (slabVec w z) := by
  let B := vecCurl F
  have hB_comp : ContDiff ℝ 1 (fun p : ℂ × ℝ ↦ B (slabVec p.1 p.2)) :=
    (hF.vecCurl (by norm_num)).comp (slabVecCLE.contDiff (n := 1))
  have hcB_comp : HasCompactSupport (fun p : ℂ × ℝ ↦ B (slabVec p.1 p.2)) :=
    hcF.vecCurl.comp_homeomorph slabVecCLE.toHomeomorph
  obtain ⟨hw0, hw1, hw2⟩ := windingPotential_eq_newtonianDeriv
    (contDiff_slice hB_comp z) (hasCompactSupport_slice hcB_comp z) w
  have hF_comp : ContDiff ℝ 2 (fun p : ℂ × ℝ ↦ F (slabVec p.1 p.2)) :=
    hF.comp (slabVecCLE.contDiff (n := 2))
  have hcF_comp : HasCompactSupport (fun p : ℂ × ℝ ↦ F (slabVec p.1 p.2)) :=
    hcF.comp_homeomorph slabVecCLE.toHomeomorph
  let f : Fin 3 → ℂ → ℝ := fun i ζ ↦ F (slabVec ζ z) i
  have hf2 : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦
    contDiff_slice ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hF_comp) z
  have hcf : ∀ i, HasCompactSupport (f i) := fun i ↦
    hasCompactSupport_slice (hcF_comp.comp_left (map_zero (proj i : Vec3 →L[ℝ] ℝ))) z
  let v : Fin 3 → ℂ → ℝ := fun i ↦ planarNewtonianKernel ⋆ f i
  have hv2 : ∀ i, ContDiff ℝ 2 (v i) :=
    fun i ↦ contDiff_planarNewtonianKernel_convolution (hf2 i) (hcf i)
  have hd_f : ∀ (i : Fin 3) (ζ : ℂ) (d : ℂ),
      fderiv ℝ (f i) ζ d = fderiv ℝ (fun y ↦ F y i) (slabVec ζ z) (horizVec d) := fun i ζ d ↦ by
    have h1 : fderiv ℝ (f i) ζ d =
        fderiv ℝ (fun p : ℂ × ℝ ↦ F (slabVec p.1 p.2) i) (ζ, z) (d, 0) :=
      fderiv_slice_eq (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hF_comp).differentiable
        (by norm_num)) ζ d z
    have hd_Fi : DifferentiableAt ℝ (fun y ↦ F y i) (slabVec ζ z) :=
      ((proj i : Vec3 →L[ℝ] ℝ).differentiableAt).comp _
        (hF.differentiable (by norm_num) (slabVec ζ z))
    rw [h1, ← fderiv_comp_slabVecCLE hd_Fi (d, 0)]; rfl
  have hB0_eq : (fun ζ : ℂ ↦ B (slabVec ζ z) 0) = fun ζ ↦ fderiv ℝ (f 2) ζ Complex.I := by
    funext ζ
    rw [vecCurl_apply, curlIndexPair_zero, hd_f 2 ζ Complex.I, horizVec_I, hz1 ζ, sub_zero]
  have hB1_eq : (fun ζ : ℂ ↦ B (slabVec ζ z) 1) = -fun ζ ↦ fderiv ℝ (f 2) ζ 1 := by
    funext ζ
    rw [Pi.neg_apply, vecCurl_apply, curlIndexPair_one, hd_f 2 ζ 1, horizVec_one, hz0 ζ, zero_sub]
  have hB2_eq : (fun ζ : ℂ ↦ B (slabVec ζ z) 2) =
      (fun ζ ↦ fderiv ℝ (f 1) ζ 1) - (fun ζ ↦ fderiv ℝ (f 0) ζ Complex.I) := by
    funext ζ
    rw [Pi.sub_apply, vecCurl_apply, curlIndexPair_two, hd_f 1 ζ 1, hd_f 0 ζ Complex.I,
      horizVec_one, horizVec_I]
  have hdiv_f :
      (fun ζ : ℂ ↦ fderiv ℝ (f 0) ζ 1) + (fun ζ : ℂ ↦ fderiv ℝ (f 1) ζ Complex.I) = 0 := by
    funext ζ; have hp := hpdiv ζ
    rwa [planarDiv_apply, ← horizVec_one, ← horizVec_I, ← hd_f 0 ζ 1, ← hd_f 1 ζ Complex.I] at hp
  have hconv_d : ∀ (i : Fin 3) (d : ℂ) (u : ℂ),
      (planarNewtonianKernel ⋆ fun ζ : ℂ ↦ fderiv ℝ (f i) ζ d) u = fderiv ℝ (v i) u d :=
    fun i d u ↦ ((hcf i).fderiv_convolution_right_apply (lsmul ℝ ℝ)
      locallyIntegrable_planarNewtonianKernel ((hf2 i).of_le (by norm_num)) u d).symm
  have hcd_df : ∀ (i : Fin 3) (d : ℂ), Continuous (fun ζ : ℂ ↦ fderiv ℝ (f i) ζ d) :=
    fun i d ↦ ((hf2 i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcs_df : ∀ (i : Fin 3) (d : ℂ), HasCompactSupport (fun ζ : ℂ ↦ fderiv ℝ (f i) ζ d) :=
    fun i d ↦ HasCompactSupport.comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L d) ((hcf i).fderiv ℝ) rfl
  have hs0 : (fun u ↦ sliceNewtonianPotential B 0 u z) = fun u ↦ fderiv ℝ (v 2) u Complex.I := by
    funext u; rw [sliceNewtonianPotential_def, hB0_eq, hconv_d 2 Complex.I u]
  have hs1 : (fun u ↦ sliceNewtonianPotential B 1 u z) = -fun u ↦ fderiv ℝ (v 2) u 1 := by
    funext u; rw [Pi.neg_apply, sliceNewtonianPotential_def, hB1_eq, planarConvolution_neg,
      Pi.neg_apply, hconv_d 2 1 u]
  have hs2 : (fun u ↦ sliceNewtonianPotential B 2 u z) =
      (fun u ↦ fderiv ℝ (v 1) u 1) - (fun u ↦ fderiv ℝ (v 0) u Complex.I) := by
    funext u
    rw [Pi.sub_apply, sliceNewtonianPotential_def, hB2_eq,
      planarConvolution_sub (hcd_df 1 1) (hcs_df 1 1) (hcd_df 0 Complex.I) (hcs_df 0 Complex.I),
      Pi.sub_apply, hconv_d 1 1 u, hconv_d 0 Complex.I u]
  have hdiv_v : ∀ u : ℂ, fderiv ℝ (v 0) u 1 + fderiv ℝ (v 1) u Complex.I = 0 := fun u ↦ by
    have hadd := congrFun (planarConvolution_add (hcd_df 0 1) (hcs_df 0 1)
      (hcd_df 1 Complex.I) (hcs_df 1 Complex.I)) u
    rw [hdiv_f, convolution_zero, Pi.zero_apply, Pi.add_apply, hconv_d 0 1 u,
      hconv_d 1 Complex.I u] at hadd
    exact hadd.symm
  have hd_v : ∀ i : Fin 3, Differentiable ℝ (fderiv ℝ (v i)) := fun i u ↦
    ((hv2 i).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero u
  have hdv_dir : ∀ (i : Fin 3) (a : ℂ), Differentiable ℝ (fun u ↦ fderiv ℝ (v i) u a) :=
    fun i a u ↦ ((hv2 i).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const |>.differentiable one_ne_zero u
  have hsymm_v : ∀ (i : Fin 3) (a b : ℂ),
      fderiv ℝ (fun u ↦ fderiv ℝ (v i) u a) w b =
        fderiv ℝ (fun u ↦ fderiv ℝ (v i) u b) w a := fun i a b ↦ by
    rw [fderiv_clm_apply (hd_v i w) (differentiableAt_const _),
      fderiv_clm_apply (hd_v i w) (differentiableAt_const _)]
    simp only [fderiv_fun_const, Pi.zero_apply, comp_zero, zero_add, flip_apply]
    exact (hv2 i).contDiffAt.isSymmSndFDerivAt (by simp) b a
  have hlap_v : ∀ i : Fin 3,
      fderiv ℝ (fun u ↦ fderiv ℝ (v i) u 1) w 1 +
        fderiv ℝ (fun u ↦ fderiv ℝ (v i) u Complex.I) w Complex.I = -f i w := fun i ↦ by
    rw [← laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I (hd_v i w)]
    exact congrFun (laplacian_planarNewtonianKernel_convolution (hf2 i) (hcf i)) w
  have hs2_sub : fderiv ℝ (fun u ↦ sliceNewtonianPotential B 2 u z) w =
      fderiv ℝ (fun u ↦ fderiv ℝ (v 1) u 1) w -
        fderiv ℝ (fun u ↦ fderiv ℝ (v 0) u Complex.I) w := by
    rw [hs2]; exact ((hdv_dir 1 1 w).hasFDerivAt.sub (hdv_dir 0 Complex.I w).hasFDerivAt).fderiv
  have hs1_neg : fderiv ℝ (fun u ↦ sliceNewtonianPotential B 1 u z) w =
      -fderiv ℝ (fun u ↦ fderiv ℝ (v 2) u 1) w := by
    rw [hs1]; exact (hdv_dir 2 1 w).hasFDerivAt.neg.fderiv
  ext m
  fin_cases m <;> dsimp
  · rw [hw0, hs2_sub, sub_apply, hsymm_v 1 1 Complex.I,
      show (fun u ↦ fderiv ℝ (v 1) u Complex.I) = -fun u ↦ fderiv ℝ (v 0) u 1 from
        funext fun u ↦ eq_neg_of_add_eq_zero_right (hdiv_v u),
      (hdv_dir 0 1 w).hasFDerivAt.neg.fderiv, neg_apply]
    linear_combination -hlap_v 0
  · rw [hw1, hs2_sub, sub_apply, hsymm_v 0 Complex.I 1,
      show (fun u ↦ fderiv ℝ (v 0) u 1) = -fun u ↦ fderiv ℝ (v 1) u Complex.I from
        funext fun u ↦ eq_neg_of_add_eq_zero_left (hdiv_v u),
      (hdv_dir 1 Complex.I w).hasFDerivAt.neg.fderiv, neg_apply]
    linear_combination -hlap_v 1
  · rw [hw2, hs0, hs1_neg, neg_apply]
    linear_combination -hlap_v 2

/-- **Non-vacuity witness for the winding gauge and winding helicity.** For any $c, b, h > 0$,
there exists a smooth, compactly supported, divergence-free vector field $\mathbf{B} \in
C^\infty_c(\mathbb{R}^3; \mathbb{R}^3)$ whose planar winding potential $\mathbf{A}^W$ satisfies
$\nabla^\perp \cdot \mathbf{A}^W = 0$, $\nabla \times \mathbf{A}^W = \mathbf{B}$, and
$0 < H^W_{\mathbb{R}^2 \times (0, h)}(\mathbf{B})$. -/
theorem exists_nontrivial_windingGauge_fluxRope {c b h : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hh : 0 < h) :
    ∃ B : Vec3 → Vec3, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
      (∀ x, spatialDiv B x = 0) ∧ (∀ x, planarDiv (windingPotential B) x = 0) ∧
      (∀ x, vecCurl (windingPotential B) x = B x) ∧ 0 < windingHelicitySlab 0 h B := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let η : ContDiffBump (h / 2 : ℝ) := ⟨h / 2 + 1, h / 2 + 2, by positivity, by linarith⟩
  let F : Vec3 → Vec3 := fun x ↦ η (x 2) • twistedFluxRopeField b c χ x
  have hF_cd : ContDiff ℝ ∞ F :=
    (η.contDiff.comp (proj 2 : Vec3 →L[ℝ] ℝ).contDiff).smul
      (contDiff_twistedFluxRopeField b c χ.contDiff)
  have hF_cs : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Vec3) (1 + (h + 2))) fun x hx ↦ ?_
    by_contra hnot
    have hlt : 1 + (h + 2) < ‖x‖ := by simpa [mem_closedBall_zero_iff, not_le] using hnot
    have hsq : 1 + (h + 2) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      have h1 := sq_lt_sq₀ (by positivity) (norm_nonneg x) |>.mpr hlt
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      have h2 : (1 + (h + 2)) ^ 2 = 1 + (h + 2) ^ 2 + 2 * (h + 2) := by ring
      linarith
    rcases le_or_gt 1 (x 0 ^ 2 + x 1 ^ 2) with hr | hr
    · have hχ0 : χ (x 0 ^ 2 + x 1 ^ 2) = 0 := χ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; exact hr)
      have htw0 : twistedFluxRopeField b c χ x = 0 := by ext i; fin_cases i <;> simp [hχ0]
      exact hx (by simp [F, htw0])
    · have habs : h + 2 ≤ |x 2| := by nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
      have hη0 : η (x 2) = 0 := η.zero_of_le_dist (by
        rw [Real.dist_eq]; dsimp only [η]
        rcases le_abs.mp habs with hpos | hneg
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith)
      exact hx (by simp [F, hη0])
  let B : Vec3 → Vec3 := vecCurl F
  have hB_cd : ContDiff ℝ ∞ B := hF_cd.vecCurl (by simp)
  have hB_cs : HasCompactSupport B := hF_cs.vecCurl
  have hB_div : ∀ x, spatialDiv B x = 0 :=
    fun x ↦ spatialDiv_vecCurl_eq_zero (hF_cd.of_le (by norm_num)) x
  refine ⟨B, hB_cd, hB_cs, hB_div,
    fun x ↦ planarDiv_windingPotential_eq_zero (hB_cd.of_le (by norm_num)) hB_cs x,
    fun x ↦ vecCurl_windingPotential_eq_self (hB_cd.of_le (by norm_num)) hB_cs hB_div x, ?_⟩
  have hS_meas : MeasurableSet {(w, z) : ℂ × ℝ | w ∈ (Set.univ : Set ℂ)} := MeasurableSet.univ
  obtain ⟨hint, hslice⟩ := integrableOn_windingKernel_slab_of_continuous_hasCompactSupport
    hB_cd.continuous hB_cs hB_cd.continuous hB_cs (fun _ ↦ Set.univ) (fun _ ↦ Set.univ) 0 h
  rw [windingHelicitySlab_def, windingHelicityOn_eq_windingHelicityMutual,
    windingHelicityMutual_eq_integral_windingPotential hS_meas hS_meas hint
      (fun x _ ↦ hslice x)]
  simp_rw [← windingPotential_def]
  have hF_ev : F =ᶠ[𝓝ˢ {y : Vec3 | y 2 ∈ Set.Ioo (-1 / 2) (h + 1 / 2)}]
      twistedFluxRopeField b c χ := by
    refine eventually_nhdsSet_iff_exists.mpr
      ⟨{y : Vec3 | y 2 ∈ Set.Ioo (-1 / 2) (h + 1 / 2)},
        isOpen_Ioo.preimage (proj 2 : Vec3 →L[ℝ] ℝ).continuous, Subset.rfl, fun y hy ↦ ?_⟩
    have hmem : y 2 ∈ closedBall (h / 2 : ℝ) η.rIn := by
      rw [mem_closedBall, Real.dist_eq, abs_le]; dsimp only [η]
      constructor <;> linarith [hy.1, hy.2]
    simp [F, η.one_of_mem_closedBall hmem]
  have h_on_slab : ∀ x ∈ slabDomain (fun _ ↦ Set.univ) 0 h,
      ⟪windingPotential B x, B x⟫_ℝ = 2 * b * c * χ (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    intro x hx
    rw [mem_slabDomain_iff] at hx
    set z := x 2
    have hnhds : ∀ ζ : ℂ, F =ᶠ[𝓝 (slabVec ζ z)] twistedFluxRopeField b c χ := fun ζ ↦
      hF_ev.filter_mono (nhds_le_nhdsSet (by simp; constructor <;> linarith [hx.2.1, hx.2.2]))
    have hderiv_eq : ∀ (ζ : ℂ) (i : Fin 3),
        fderiv ℝ (fun y ↦ F y i) (slabVec ζ z) =
          fderiv ℝ (fun y ↦ twistedFluxRopeField b c χ y i) (slabVec ζ z) := fun ζ i ↦
      EventuallyEq.fderiv_eq ((hnhds ζ).mono fun y hy ↦ congrArg (fun v : Vec3 ↦ v i) hy)
    have hz0 : ∀ ζ : ℂ, fderiv ℝ (fun y ↦ F y 0) (slabVec ζ z) (single 2 1) = 0 := fun ζ ↦ by
      obtain ⟨hd0, -, -⟩ := hasFDerivAt_twistedFluxRopeField_coords b c
        (χ.contDiff.of_le (n := ∞) (by simp)) (slabVec ζ z)
      rw [hderiv_eq ζ 0, hd0.fderiv]; simp
    have hz1 : ∀ ζ : ℂ, fderiv ℝ (fun y ↦ F y 1) (slabVec ζ z) (single 2 1) = 0 := fun ζ ↦ by
      obtain ⟨-, hd1, -⟩ := hasFDerivAt_twistedFluxRopeField_coords b c
        (χ.contDiff.of_le (n := ∞) (by simp)) (slabVec ζ z)
      rw [hderiv_eq ζ 1, hd1.fderiv]; simp
    have hpdiv : ∀ ζ : ℂ, planarDiv F (slabVec ζ z) = 0 := fun ζ ↦ by
      obtain ⟨hd0, hd1, -⟩ := hasFDerivAt_twistedFluxRopeField_coords b c
        (χ.contDiff.of_le (n := ∞) (by simp)) (slabVec ζ z)
      rw [planarDiv_apply, hderiv_eq ζ 0, hderiv_eq ζ 1, hd0.fderiv, hd1.fderiv]; simp; ring
    have hA_eq : windingPotential B x = twistedFluxRopeField b c χ x := by
      have h1 := windingPotential_vecCurl_eq_of_slice (hF_cd.of_le (by norm_num)) hF_cs
        hz0 hz1 hpdiv (horizProj x)
      rw [slabVec_horizProj_two] at h1
      exact h1.trans ((hnhds (horizProj x)).self_of_nhds.trans (by rw [slabVec_horizProj_two]))
    have hB_eq : B x = vecCurl (twistedFluxRopeField b c χ) x := by
      ext m; simp only [B, vecCurl_apply]
      rw [← slabVec_horizProj_two x, hderiv_eq (horizProj x) _, hderiv_eq (horizProj x) _,
        slabVec_horizProj_two]
    rw [hA_eq, hB_eq]
    exact inner_twistedFluxRopeField_vecCurl b c (χ.contDiff.of_le (n := ∞) (by simp)) x
  let g : Vec3 → ℝ := fun x ↦ 2 * b * c * χ (x 0 ^ 2 + x 1 ^ 2) ^ 2
  have hg_cont : Continuous g :=
    continuous_const.mul ((χ.continuous.comp
      (((proj 0 : Vec3 →L[ℝ] ℝ).continuous.pow 2).add
        ((proj 1 : Vec3 →L[ℝ] ℝ).continuous.pow 2))).pow 2)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by positivity
  have hg_int : IntegrableOn g (slabDomain (fun _ ↦ Set.univ) 0 h) := by
    let K : Set Vec3 := closedBall 0 (1 + h)
    have hK_int : IntegrableOn g K :=
      hg_cont.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 (1 + h))
    have hsupp : Function.support ((slabDomain (fun _ ↦ Set.univ) 0 h).indicator g) ⊆ K := by
      classical
      intro x hx
      rw [Function.mem_support, indicator_apply] at hx
      split_ifs at hx with hdom
      · by_contra hxK
        have hlt : 1 + h < ‖x‖ := by simpa [K, mem_closedBall_zero_iff, not_le] using hxK
        have hsq : 1 + h ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
          have h1 := sq_lt_sq₀ (by positivity) (norm_nonneg x) |>.mpr hlt
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
          simp only [Real.norm_eq_abs, sq_abs] at h1
          have h2 : (1 + h) ^ 2 = 1 + h ^ 2 + 2 * h := by ring
          linarith
        have hz2 : x 2 ^ 2 ≤ h ^ 2 := by
          have h1 := (mem_slabDomain_iff _ _ _ _).mp hdom |>.2.1
          have h2 := (mem_slabDomain_iff _ _ _ _).mp hdom |>.2.2
          nlinarith
        have hχ0 : χ (x 0 ^ 2 + x 1 ^ 2) = 0 := χ.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; nlinarith)
        exact hx (by simp [g, hχ0])
      · exact (hx rfl).elim
    have hmeas_dom : MeasurableSet (slabDomain (fun _ ↦ Set.univ) 0 h) := by
      rw [show slabDomain (fun _ ↦ Set.univ) 0 h = (fun x : Vec3 ↦ x 2) ⁻¹' Set.Ioo 0 h from by
        ext x; simp [slabDomain]]
      exact measurableSet_Ioo.preimage (proj 2 : Vec3 →L[ℝ] ℝ).continuous.measurable
    have h1 : IntegrableOn ((slabDomain (fun _ ↦ Set.univ) 0 h).indicator g) K :=
      hK_int.indicator hmeas_dom
    exact (integrable_indicator_iff hmeas_dom).mp
      ((integrableOn_iff_integrable_of_support_subset hsupp).mp h1)
  have hDom_open : IsOpen (slabDomain (fun _ ↦ Set.univ) 0 h) := by
    rw [show slabDomain (fun _ ↦ Set.univ) 0 h = (fun x : Vec3 ↦ x 2) ⁻¹' Set.Ioo 0 h from by
      ext x; simp [slabDomain]]
    exact isOpen_Ioo.preimage (proj 2 : Vec3 →L[ℝ] ℝ).continuous
  rw [setIntegral_congr_fun hDom_open.measurableSet h_on_slab,
    setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hg_nonneg) hg_int]
  refine (hg_cont.isOpen_support.inter hDom_open).measure_pos volume ⟨slabVec 0 (h / 2), ?_, ?_⟩
  · have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    simp [g, hχ0, hb.ne', hc.ne']
  · simp [slabDomain, hh]

end TwistedFluxRope

end Electromagnetism

end
