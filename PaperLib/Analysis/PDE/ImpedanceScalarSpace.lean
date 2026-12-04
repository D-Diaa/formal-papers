module

public import PaperLib.Analysis.PDE.ImpedanceMaxwellSpace

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Scalar Impedance Sobolev Space $H^1_{\mathrm{imp}}$

Complex Hilbert space $H^1_{\mathrm{imp}}(\Omega, D) := \{\varphi \in H^1(\Omega; \mathbb{C}) \mid
\varphi|_\Gamma \in H^1(\Gamma; \mathbb{C})\}$ on bounded three-dimensional Gauss--Green domains,
together with component projections, continuous gradient embedding into
`MeasureTheory.impedanceMaxwellSubmodule`, wavenumber-weighted scalar impedance norms, the
pointwise membership predicate `MeasureTheory.MemImpedanceScalarSpace`, $C^\infty$ membership,
and non-constant positive and negative separation witnesses on the unit $3$-ball.

## Main declarations

* `MeasureTheory.ImpedanceScalarAmbient`, `MeasureTheory.impedanceScalarSubmodule`,
  `MeasureTheory.isClosed_impedanceScalarSubmodule`,
  `MeasureTheory.completeSpace_impedanceScalarSubmodule`:
  ambient $\ell^2$-product Hilbert space carrying quadruples
  $(\varphi, \nabla\varphi, \varphi_\Gamma, \nabla_\Gamma\varphi)$, closed scalar impedance
  submodule enforcing the interior weak gradient, scalar Gauss--Green boundary trace, and
  tangential surface gradient trace identity, and Hilbert completeness.
* `MeasureTheory.impedanceScalarValueCLM`, `MeasureTheory.impedanceScalarGradCLM`,
  `MeasureTheory.impedanceScalarTraceCLM`, `MeasureTheory.impedanceScalarSurfaceGradCLM`,
  `MeasureTheory.impedanceScalarGradToXImpCLM`, `MeasureTheory.impedanceScalarGradSubmodule`:
  continuous $\mathbb{C}$-linear component projections, gradient embedding
  $\varphi \mapsto (\nabla\varphi, 0, \nabla_\Gamma\varphi)$ into `impedanceMaxwellSubmodule`,
  and closed gradient subspace $\nabla H^1_{\mathrm{imp}}(\Omega, D) \le
  \mathbf{X}_{\mathrm{imp},0}(\Omega, D)$.
* `MeasureTheory.wavenumberScalarImpedanceNormSq`,
  `MeasureTheory.wavenumberScalarImpedanceNorm`:
  wavenumber-weighted scalar impedance norm
  $(|k| \|\nabla_\Gamma \varphi\|_{L^2(\Gamma)}^2 + k^2 \|\nabla \varphi\|_{L^2(\Omega)}^2 +
  k^2 \|\varphi\|_{L^2(\Omega)}^2)^{1/2}$.
* `MeasureTheory.MemImpedanceScalarSpace`:
  pointwise membership predicate $\varphi \in H^1_{\mathrm{imp}}(\Omega, D)$.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Ambient Product Space and Scalar Impedance Sobolev Submodule -/

section ImpedanceScalarSpace

/-- Ambient $\ell^2$-product Hilbert space carrying quadruples
$((\varphi, \nabla \varphi), (\varphi_\Gamma, \nabla_\Gamma \varphi))$ in
$(L^2(\Omega; \mathbb{C}) \oplus_2 L^2(\Omega; \mathbb{C}^3)) \oplus_2
(L^2(\partial\Omega, \sigma_D; \mathbb{C}) \oplus_2
L^2(\partial\Omega, \sigma_D; \mathbb{C}^3))$. -/
abbrev ImpedanceScalarAmbient (Ω : Set Euclid3) (D : GaussGreenBundle 3) : Type :=
  WithLp 2 (WithLp 2 (Lp ℂ 2 (volume.restrict Ω) × Lp Vec3C 2 (volume.restrict Ω)) ×
    WithLp 2 (Lp ℂ 2 (D.boundaryMeasure.restrict (frontier Ω)) ×
      Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))))

private lemma continuous_crossVec3C_scalar :
    Continuous (fun p : Vec3C × Vec3C ↦ crossVec3C p.1 p.2) := by
  change Continuous fun p : Vec3C × Vec3C ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ crossVec3C p.1 p.2 j)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  have hc1 (k : Fin 3) : Continuous (fun p : Vec3C × Vec3C ↦ p.1 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_fst
  have hc2 (k : Fin 3) : Continuous (fun p : Vec3C × Vec3C ↦ p.2 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_snd
  fin_cases j
  · exact ((hc1 1).mul (hc2 2)).sub ((hc1 2).mul (hc2 1))
  · exact ((hc1 2).mul (hc2 0)).sub ((hc1 0).mul (hc2 2))
  · exact ((hc1 0).mul (hc2 1)).sub ((hc1 1).mul (hc2 0))

private lemma measurable_realToVec3C_normal_scalar {D : GaussGreenBundle 3}
    (hmeas : Measurable D.outwardNormal) :
    Measurable fun x ↦ realToVec3C (D.outwardNormal x) :=
  ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 _ j))).measurable.comp hmeas

private lemma exists_bound_frontier_scalar {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {V : Type*} [NormedAddCommGroup V]
    {f : Euclid3 → V} (hf : Continuous f) :
    ∃ C : ℝ, ∀ x ∈ frontier Ω, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Euclid3)
  have hfr : frontier Ω ⊆ closedBall (0 : Euclid3) R :=
    frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall)
  obtain ⟨C, hC⟩ := (ProperSpace.isCompact_closedBall (0 : Euclid3) R).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨C, fun x hx ↦ hC x (hfr hx)⟩

private lemma memLp_frontier_scalar {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {V : Type*} [NormedAddCommGroup V] {f : Euclid3 → V} (hf : Continuous f) :
    MemLp f 2 (D.boundaryMeasure.restrict (frontier Ω)) := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, hfin, _, _, _, _⟩
  obtain ⟨C, hC⟩ := exists_bound_frontier_scalar hbdd hf
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem isClosed_frontier.measurableSet).mono hC)

private lemma memLp_frontier_normal_inner {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {Ψ : Euclid3 → Vec3C} (hΨ : Continuous Ψ) :
    MemLp (fun x ↦ ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ) 2
      (D.boundaryMeasure.restrict (frontier Ω)) := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, hfin, _, hmeas_ν, hunit_ν, _⟩
  obtain ⟨C, hC⟩ := exists_bound_frontier_scalar hbdd hΨ
  have hm : AEStronglyMeasurable (fun x ↦ ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ)
      (D.boundaryMeasure.restrict (frontier Ω)) :=
    ((measurable_realToVec3C_normal_scalar hmeas_ν).aestronglyMeasurable.inner
      hΨ.aestronglyMeasurable)
  refine MemLp.of_bound hm (max C 0) ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  calc ‖⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ‖
    _ ≤ ‖realToVec3C (D.outwardNormal x)‖ * ‖Ψ x‖ := norm_inner_le_norm _ _
    _ = ‖Ψ x‖ := by rw [norm_realToVec3C, hunit_ν x hx, one_mul]
    _ ≤ max C 0 := (hC x hx).trans (le_max_left C 0)

private lemma memLp_twistedTangential3C_normal_scalar {Ω : Set Euclid3}
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D)
    (v : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) :
    MemLp (fun x ↦ twistedTangential3C (D.outwardNormal x) (v x)) 2
      (D.boundaryMeasure.restrict (frontier Ω)) := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, _, _, hmeas_ν, hunit_ν, _⟩
  have hν_m := (measurable_realToVec3C_normal_scalar hmeas_ν).aestronglyMeasurable
    (μ := D.boundaryMeasure.restrict (frontier Ω))
  have hmeas_tw : AEStronglyMeasurable
      (fun x ↦ twistedTangential3C (D.outwardNormal x) (v x))
      (D.boundaryMeasure.restrict (frontier Ω)) := by
    simpa only [twistedTangential3C_apply] using
      continuous_crossVec3C_scalar.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable v).prodMk hν_m)
  refine (Lp.memLp v).mono hmeas_tw ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  rw [twistedTangential3C_apply]
  exact (norm_crossVec3C_le _ _).trans_eq (by rw [norm_realToVec3C, hunit_ν x hx, mul_one])

private def twistedTraceL2CLMScalar {Ω : Set Euclid3} {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D) :
    Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)) →L[ℂ]
      Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_twistedTangential3C_normal_scalar hGG v).toLp _
      map_add' := fun u v ↦ by
        ext1
        filter_upwards [(memLp_twistedTangential3C_normal_scalar hGG (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_twistedTangential3C_normal_scalar hGG u).toLp _)
            ((memLp_twistedTangential3C_normal_scalar hGG v).toLp _),
          (memLp_twistedTangential3C_normal_scalar hGG u).coeFn_toLp,
          (memLp_twistedTangential3C_normal_scalar hGG v).coeFn_toLp, Lp.coeFn_add u v] with
          x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, twistedTangential3C_add]
      map_smul' := fun c v ↦ by
        ext1
        filter_upwards [(memLp_twistedTangential3C_normal_scalar hGG (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_twistedTangential3C_normal_scalar hGG v).toLp _),
          (memLp_twistedTangential3C_normal_scalar hGG v).coeFn_toLp, Lp.coeFn_smul c v] with
          x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply,
          twistedTangential3C_smul] }
    1 (fun v ↦ by
      rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, _, _, _, hunit_ν, _⟩
      rw [one_mul]; change ‖(memLp_twistedTangential3C_normal_scalar hGG v).toLp _‖ ≤ ‖v‖
      rw [Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
        (eLpNorm_mono_ae (memLp_twistedTangential3C_normal_scalar hGG v).aestronglyMeasurable ?_)
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      rw [twistedTangential3C_apply]
      exact (norm_crossVec3C_le _ _).trans_eq (by rw [norm_realToVec3C, hunit_ν x hx, mul_one]))

private lemma integrableOn_inner_frontier_scalar {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {σ : Measure Euclid3} {g Φ : Euclid3 → Vec3C}
    (hg : IntegrableOn g (frontier Ω) σ) (hΦ : Continuous Φ) :
    IntegrableOn (fun x ↦ ⟪g x, Φ x⟫_ℂ) (frontier Ω) σ := by
  obtain ⟨C, hC⟩ := exists_bound_frontier_scalar hbdd hΦ
  refine Integrable.mono' (hg.norm.const_mul (max C 0))
    (hg.aestronglyMeasurable.inner hΦ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  calc ‖⟪g x, Φ x⟫_ℂ‖
    _ ≤ ‖g x‖ * ‖Φ x‖ := norm_inner_le_norm _ _
    _ ≤ ‖g x‖ * max C 0 := by gcongr; exact (hC x hx).trans (le_max_left C 0)
    _ = max C 0 * ‖g x‖ := mul_comm _ _

private lemma integral_inner_congr_ae_scalar {μ : Measure Euclid3} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {f g Ψ : Euclid3 → V}
    (h : f =ᵐ[μ] g) : ∫ x, ⟪f x, Ψ x⟫_ℂ ∂μ = ∫ x, ⟪g x, Ψ x⟫_ℂ ∂μ :=
  integral_congr_ae (h.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])

private lemma memLp_of_isSmoothCompactSupportedOn {Ω : Set Euclid3} {ψ : Euclid3 → ℝ}
    (hψ : IsSmoothCompactSupportedOn Ω ψ) : MemLp ψ 2 (volume.restrict Ω) :=
  (hψ.2.1.continuous.memLp_of_hasCompactSupport hψ.1).restrict Ω

private def lpReCLM (Ω : Set Euclid3) :
    Lp ℂ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  Complex.reCLM.compLpL 2 (volume.restrict Ω)

private def lpImCLM (Ω : Set Euclid3) :
    Lp ℂ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  Complex.imCLM.compLpL 2 (volume.restrict Ω)

private def lpVecReCLM (Ω : Set Euclid3) (k : Fin 3) :
    Lp Vec3C 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  (Complex.reCLM.comp ((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ)).compLpL
    2 (volume.restrict Ω)

private def lpVecImCLM (Ω : Set Euclid3) (k : Fin 3) :
    Lp Vec3C 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  (Complex.imCLM.comp ((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ)).compLpL
    2 (volume.restrict Ω)

private lemma lpReCLM_inner_eq {Ω : Set Euclid3}
    (φ : Lp ℂ 2 (volume.restrict Ω)) {g : Euclid3 → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
    ⟪lpReCLM Ω φ, hg.toLp g⟫_ℝ = ∫ x in Ω, (φ x).re * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Complex.reCLM.coeFn_compLp φ, hg.coeFn_toLp] with x h1 h2
  change ⟪(Complex.reCLM.compLp φ) x, (hg.toLp g) x⟫_ℝ = _
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]; rfl

private lemma lpImCLM_inner_eq {Ω : Set Euclid3}
    (φ : Lp ℂ 2 (volume.restrict Ω)) {g : Euclid3 → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
    ⟪lpImCLM Ω φ, hg.toLp g⟫_ℝ = ∫ x in Ω, (φ x).im * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Complex.imCLM.coeFn_compLp φ, hg.coeFn_toLp] with x h1 h2
  change ⟪(Complex.imCLM.compLp φ) x, (hg.toLp g) x⟫_ℝ = _
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]; rfl

private lemma lpVecReCLM_inner_eq {Ω : Set Euclid3} (k : Fin 3)
    (u : Lp Vec3C 2 (volume.restrict Ω)) {g : Euclid3 → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
    ⟪lpVecReCLM Ω k u, hg.toLp g⟫_ℝ = ∫ x in Ω, (u x k).re * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(Complex.reCLM.comp ((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars
    ℝ)).coeFn_compLp u, hg.coeFn_toLp] with x h1 h2
  change ⟪((Complex.reCLM.comp ((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars
    ℝ)).compLp u) x, (hg.toLp g) x⟫_ℝ = _
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]; rfl

private lemma lpVecImCLM_inner_eq {Ω : Set Euclid3} (k : Fin 3)
    (u : Lp Vec3C 2 (volume.restrict Ω)) {g : Euclid3 → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
    ⟪lpVecImCLM Ω k u, hg.toLp g⟫_ℝ = ∫ x in Ω, (u x k).im * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(Complex.imCLM.comp ((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars
    ℝ)).coeFn_compLp u, hg.coeFn_toLp] with x h1 h2
  change ⟪((Complex.imCLM.comp ((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars
    ℝ)).compLp u) x, (hg.toLp g) x⟫_ℝ = _
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]; rfl

private lemma hasWeakGradScalarOn_of_L2 {Ω : Set Euclid3}
    (φ : Lp ℂ 2 (volume.restrict Ω)) (Dφ : Lp Vec3C 2 (volume.restrict Ω))
    (h : ∀ (k : Fin 3) (ψ : Euclid3 → ℝ), (hψ : IsSmoothCompactSupportedOn Ω ψ) →
      ⟪lpReCLM Ω φ, (memLp_of_isSmoothCompactSupportedOn (hψ.partialDerivReal k)).toLp _⟫_ℝ =
        -⟪lpVecReCLM Ω k Dφ, (memLp_of_isSmoothCompactSupportedOn hψ).toLp _⟫_ℝ ∧
      ⟪lpImCLM Ω φ, (memLp_of_isSmoothCompactSupportedOn (hψ.partialDerivReal k)).toLp _⟫_ℝ =
        -⟪lpVecImCLM Ω k Dφ, (memLp_of_isSmoothCompactSupportedOn hψ).toLp _⟫_ℝ) :
    HasWeakGradScalarOn Ω (φ : Euclid3 → ℂ) (Dφ : Euclid3 → Vec3C) := by
  intro k
  have hre_loc : LocallyIntegrableOn (fun x ↦ (φ x).re) Ω volume :=
    Complex.reCLM.locallyIntegrableOn_comp (Lp.locallyIntegrableOn φ one_le_two)
  have him_loc : LocallyIntegrableOn (fun x ↦ (φ x).im) Ω volume :=
    Complex.imCLM.locallyIntegrableOn_comp (Lp.locallyIntegrableOn φ one_le_two)
  have hdre_loc : LocallyIntegrableOn (fun x ↦ (Dφ x k).re) Ω volume :=
    (Complex.reCLM.comp
      ((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ)).locallyIntegrableOn_comp
      (Lp.locallyIntegrableOn Dφ one_le_two)
  have hdim_loc : LocallyIntegrableOn (fun x ↦ (Dφ x k).im) Ω volume :=
    (Complex.imCLM.comp
      ((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ)).locallyIntegrableOn_comp
      (Lp.locallyIntegrableOn Dφ one_le_two)
  refine ⟨⟨hre_loc, hdre_loc, fun ψ hψ ↦ ?_⟩, ⟨him_loc, hdim_loc, fun ψ hψ ↦ ?_⟩⟩
  · have h1 := (h k ψ hψ).1
    rw [lpReCLM_inner_eq, lpVecReCLM_inner_eq] at h1
    rw [multiIndexPartialDeriv_unitMultiIndex, h1]
    rw [multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul]
  · have h2 := (h k ψ hψ).2
    rw [lpImCLM_inner_eq, lpVecImCLM_inner_eq] at h2
    rw [multiIndexPartialDeriv_unitMultiIndex, h2]
    rw [multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul]

private lemma l2_inner_eq_integral_hasWeakGradScalarOn {Ω : Set Euclid3}
    {φ : Lp ℂ 2 (volume.restrict Ω)} {Dφ : Lp Vec3C 2 (volume.restrict Ω)}
    (h : HasWeakGradScalarOn Ω (φ : Euclid3 → ℂ) (Dφ : Euclid3 → Vec3C))
    (k : Fin 3) {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn Ω ψ) :
    ⟪lpReCLM Ω φ, (memLp_of_isSmoothCompactSupportedOn (hψ.partialDerivReal k)).toLp _⟫_ℝ =
      -⟪lpVecReCLM Ω k Dφ, (memLp_of_isSmoothCompactSupportedOn hψ).toLp _⟫_ℝ ∧
    ⟪lpImCLM Ω φ, (memLp_of_isSmoothCompactSupportedOn (hψ.partialDerivReal k)).toLp _⟫_ℝ =
      -⟪lpVecImCLM Ω k Dφ, (memLp_of_isSmoothCompactSupportedOn hψ).toLp _⟫_ℝ := by
  have h1 := (h k).1.2.2 ψ hψ
  have h2 := (h k).2.2.2 ψ hψ
  rw [multiIndexPartialDeriv_unitMultiIndex] at h1 h2
  have habs : (-1 : ℝ) ^ multiIndexAbs (unitMultiIndex k) = -1 := by
    rw [multiIndexAbs_unitMultiIndex, pow_one]
  rw [habs, neg_one_mul] at h1 h2
  rw [lpReCLM_inner_eq, lpVecReCLM_inner_eq, lpImCLM_inner_eq, lpVecImCLM_inner_eq]
  exact ⟨h1, h2⟩

private lemma hasWeakCurlOn_of_L2_scalar {Ω : Set Euclid3} (u w : Lp Vec3C 2 (volume.restrict Ω))
    (h : ∀ Φ : Euclid3 → Vec3C, (hΦ : IsSmoothCompactVec3TestOn Ω Φ) →
      ⟪u, (memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ).toLp _⟫_ℂ =
        ⟪w, (memLp_of_isSmoothCompactVec3TestOn hΦ).toLp _⟫_ℂ) :
    HasWeakCurlOn Ω (u : Euclid3 → Vec3C) (w : Euclid3 → Vec3C) := by
  refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun Φ hΦ ↦ ?_⟩
  rw [← L2.inner_toLp _ (memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ),
    ← L2.inner_toLp _ (memLp_of_isSmoothCompactVec3TestOn hΦ)]
  exact h Φ hΦ

private lemma integrableOn_frontier_mul_normal {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D)
    (φΓ : Lp ℂ 2 (D.boundaryMeasure.restrict (frontier Ω)))
    {Ψ : Euclid3 → Vec3C} (hΨ : Continuous Ψ) :
    IntegrableOn (fun x ↦ star (φΓ x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ)
      (frontier Ω) D.boundaryMeasure := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, hfin, _, hmeas_ν, hunit_ν, _⟩
  obtain ⟨C, hC⟩ := exists_bound_frontier_scalar hbdd hΨ
  have hstar_mem : MemLp (fun x ↦ star (φΓ x)) 2 (D.boundaryMeasure.restrict (frontier Ω)) :=
    (Lp.memLp φΓ).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  have hm_n : AEStronglyMeasurable (fun x ↦ ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ)
      (D.boundaryMeasure.restrict (frontier Ω)) :=
    (measurable_realToVec3C_normal_scalar hmeas_ν).aestronglyMeasurable.inner
      hΨ.aestronglyMeasurable
  refine ((hstar_mem.integrable one_le_two).bdd_mul (c := max C 0) hm_n ?_).congr
    (Eventually.of_forall fun x ↦ mul_comm _ _)
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  calc ‖⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ‖
    _ ≤ ‖realToVec3C (D.outwardNormal x)‖ * ‖Ψ x‖ := norm_inner_le_norm _ _
    _ = ‖Ψ x‖ := by rw [norm_realToVec3C, hunit_ν x hx, one_mul]
    _ ≤ max C 0 := (hC x hx).trans (le_max_left C 0)

private lemma impedanceScalarSubmodule_add_mem {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {P Q : ImpedanceScalarAmbient Ω D}
    (hP : HasWeakGradScalarOn Ω (P.ofLp.1.ofLp.1 : Euclid3 → ℂ)
        (P.ofLp.1.ofLp.2 : Euclid3 → Vec3C) ∧
      (∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
        (∫ x in Ω, ⟪P.ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
            (∫ x in Ω, star (P.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
          ∫ x in frontier Ω,
            star (P.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
            ∂D.boundaryMeasure) ∧
      P.ofLp.2.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D ∧
      HasTangentialTraceOn Ω D.boundaryMeasure (P.ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0
        (fun x ↦ twistedTangential3C (D.outwardNormal x) (P.ofLp.2.ofLp.2 x)))
    (hQ : HasWeakGradScalarOn Ω (Q.ofLp.1.ofLp.1 : Euclid3 → ℂ)
        (Q.ofLp.1.ofLp.2 : Euclid3 → Vec3C) ∧
      (∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
        (∫ x in Ω, ⟪Q.ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
            (∫ x in Ω, star (Q.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
          ∫ x in frontier Ω,
            star (Q.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
            ∂D.boundaryMeasure) ∧
      Q.ofLp.2.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D ∧
      HasTangentialTraceOn Ω D.boundaryMeasure (Q.ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0
        (fun x ↦ twistedTangential3C (D.outwardNormal x) (Q.ofLp.2.ofLp.2 x))) :
    HasWeakGradScalarOn Ω ((P + Q).ofLp.1.ofLp.1 : Euclid3 → ℂ)
        ((P + Q).ofLp.1.ofLp.2 : Euclid3 → Vec3C) ∧
      (∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
        (∫ x in Ω, ⟪(P + Q).ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
            (∫ x in Ω, star ((P + Q).ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
          ∫ x in frontier Ω,
            star ((P + Q).ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
            ∂D.boundaryMeasure) ∧
      (P + Q).ofLp.2.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D ∧
      HasTangentialTraceOn Ω D.boundaryMeasure ((P + Q).ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0
        (fun x ↦ twistedTangential3C (D.outwardNormal x) ((P + Q).ofLp.2.ofLp.2 x)) := by
  rcases hP with ⟨hP_grad, hP_bd, hP_tan, ⟨hP_u, hP_w, hP_curl, hP_int, hP_tr⟩⟩
  rcases hQ with ⟨hQ_grad, hQ_bd, hQ_tan, ⟨hQ_u, hQ_w, hQ_curl, hQ_int, hQ_tr⟩⟩
  have hadd_φ : (P + Q).ofLp.1.ofLp.1 = P.ofLp.1.ofLp.1 + Q.ofLp.1.ofLp.1 := rfl
  have hadd_g : (P + Q).ofLp.1.ofLp.2 = P.ofLp.1.ofLp.2 + Q.ofLp.1.ofLp.2 := rfl
  have hadd_t : (P + Q).ofLp.2.ofLp.1 = P.ofLp.2.ofLp.1 + Q.ofLp.2.ofLp.1 := rfl
  have hadd_s : (P + Q).ofLp.2.ofLp.2 = P.ofLp.2.ofLp.2 + Q.ofLp.2.ofLp.2 := rfl
  have hgrad_add : HasWeakGradScalarOn Ω ((P + Q).ofLp.1.ofLp.1 : Euclid3 → ℂ)
      ((P + Q).ofLp.1.ofLp.2 : Euclid3 → Vec3C) := by
    refine hasWeakGradScalarOn_of_L2 _ _ fun k ψ hψ ↦ ?_
    have h1 := l2_inner_eq_integral_hasWeakGradScalarOn hP_grad k hψ
    have h2 := l2_inner_eq_integral_hasWeakGradScalarOn hQ_grad k hψ
    change ⟪lpReCLM Ω (P.ofLp.1.ofLp.1 + Q.ofLp.1.ofLp.1), _⟫_ℝ =
        -⟪lpVecReCLM Ω k (P.ofLp.1.ofLp.2 + Q.ofLp.1.ofLp.2), _⟫_ℝ ∧
      ⟪lpImCLM Ω (P.ofLp.1.ofLp.1 + Q.ofLp.1.ofLp.1), _⟫_ℝ =
        -⟪lpVecImCLM Ω k (P.ofLp.1.ofLp.2 + Q.ofLp.1.ofLp.2), _⟫_ℝ
    simp only [map_add, inner_add_left]
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hbd_add : ∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
      (∫ x in Ω, ⟪(P + Q).ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
          (∫ x in Ω, star ((P + Q).ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
        ∫ x in frontier Ω,
          star ((P + Q).ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
          ∂D.boundaryMeasure := by
    intro Ψ hΨ
    have hmΨ := memLp_two_of_continuous_on_bounded hbdd hΨ.continuous
    have hmd := memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalDivVec3C hΨ).continuous
    have h1_eq : (∫ x in Ω, ⟪(P + Q).ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) =
        (∫ x in Ω, ⟪P.ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
        (∫ x in Ω, ⟪Q.ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) := by
      rw [← L2.inner_toLp _ hmΨ, ← L2.inner_toLp _ hmΨ, ← L2.inner_toLp _ hmΨ, hadd_g,
        inner_add_left]
    have h2_ae : (fun x ↦ star ((P + Q).ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x)
        =ᵐ[volume.restrict Ω]
        (fun x ↦ star (P.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x +
          star (Q.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) := by
      filter_upwards [Lp.coeFn_add P.ofLp.1.ofLp.1 Q.ofLp.1.ofLp.1] with x hx
      rw [hadd_φ, hx, Pi.add_apply, star_add, add_mul]
    have hi_div (R : ImpedanceScalarAmbient Ω D) :
        IntegrableOn (fun x ↦ star (R.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) Ω volume :=
      ((hmd.integrable_mul ((Lp.memLp R.ofLp.1.ofLp.1).continuousLinearMap_comp
        Complex.conjCLE.toContinuousLinearMap))).congr
        (Eventually.of_forall fun x ↦ mul_comm _ _)
    have h2_eq : (∫ x in Ω, star ((P + Q).ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
        (∫ x in Ω, star (P.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) +
        (∫ x in Ω, star (Q.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) := by
      rw [integral_congr_ae h2_ae, integral_add (hi_div P) (hi_div Q)]
    have h3_ae : (fun x ↦ star ((P + Q).ofLp.2.ofLp.1 x) *
          ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ)
        =ᵐ[D.boundaryMeasure.restrict (frontier Ω)]
        (fun x ↦ star (P.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ +
          star (Q.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ) := by
      filter_upwards [Lp.coeFn_add P.ofLp.2.ofLp.1 Q.ofLp.2.ofLp.1] with x hx
      rw [hadd_t, hx, Pi.add_apply, star_add, add_mul]
    have h3_eq : (∫ x in frontier Ω,
          star ((P + Q).ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
          ∂D.boundaryMeasure) =
        (∫ x in frontier Ω,
          star (P.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
          ∂D.boundaryMeasure) +
        (∫ x in frontier Ω,
          star (Q.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
          ∂D.boundaryMeasure) := by
      rw [integral_congr_ae h3_ae,
        integral_add (integrableOn_frontier_mul_normal hbdd hGG P.ofLp.2.ofLp.1 hΨ.continuous)
          (integrableOn_frontier_mul_normal hbdd hGG Q.ofLp.2.ofLp.1 hΨ.continuous)]
    rw [h1_eq, h2_eq, h3_eq, ← hP_bd Ψ hΨ, ← hQ_bd Ψ hΨ]
    ring
  have hlam_ae : (fun x ↦ twistedTangential3C (D.outwardNormal x) ((P + Q).ofLp.2.ofLp.2 x))
      =ᵐ[D.boundaryMeasure.restrict (frontier Ω)]
      (fun x ↦ twistedTangential3C (D.outwardNormal x) (P.ofLp.2.ofLp.2 x) +
        twistedTangential3C (D.outwardNormal x) (Q.ofLp.2.ofLp.2 x)) := by
    filter_upwards [Lp.coeFn_add P.ofLp.2.ofLp.2 Q.ofLp.2.ofLp.2] with x hx
    rw [hadd_s, hx, Pi.add_apply, twistedTangential3C_add]
  have hcurl_add : HasWeakCurlOn Ω ((P + Q).ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0 := by
    refine ⟨Lp.locallyIntegrableOn _ one_le_two, locallyIntegrableOn_zero, fun Φ hΦ ↦ ?_⟩
    have hmc := memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ
    have h1 := hP_curl.2.2 Φ hΦ
    have h2 := hQ_curl.2.2 Φ hΦ
    have hz : (∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Φ x⟫_ℂ) = 0 := by simp
    rw [hz] at h1 h2 ⊢
    rw [← L2.inner_toLp _ hmc] at h1 h2 ⊢
    rw [hadd_g, inner_add_left, h1, h2, add_zero]
  have htr_add : HasTangentialTraceOn Ω D.boundaryMeasure
      ((P + Q).ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0
      (fun x ↦ twistedTangential3C (D.outwardNormal x) ((P + Q).ofLp.2.ofLp.2 x)) := by
    refine ⟨Lp.memLp _, MemLp.zero, hcurl_add,
      (hP_int.add hQ_int).congr hlam_ae.symm, fun Φ hΦ ↦ ?_⟩
    have hmc := memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalCurlVec3C hΦ).continuous
    have h1 := hP_tr Φ hΦ
    have h2 := hQ_tr Φ hΦ
    have hz : (∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Φ x⟫_ℂ) = 0 := by simp
    rw [hz, sub_zero] at h1 h2 ⊢
    rw [← L2.inner_toLp _ hmc] at h1 h2 ⊢
    rw [integral_inner_congr_ae_scalar hlam_ae]
    simp_rw [inner_add_left]
    rw [integral_add
      (integrableOn_inner_frontier_scalar hbdd hP_int hΦ.continuous)
      (integrableOn_inner_frontier_scalar hbdd hQ_int hΦ.continuous), ← h1, ← h2,
      hadd_g, inner_add_left]
  exact ⟨hgrad_add, hbd_add, (tangentialBoundaryL2Submodule Ω D).add_mem hP_tan hQ_tan,
    htr_add⟩

private lemma impedanceScalarSubmodule_smul_mem {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (_hGG : IsGaussGreenBoundaryDomain Ω D)
    (c : ℂ) {P : ImpedanceScalarAmbient Ω D}
    (hP : HasWeakGradScalarOn Ω (P.ofLp.1.ofLp.1 : Euclid3 → ℂ)
        (P.ofLp.1.ofLp.2 : Euclid3 → Vec3C) ∧
      (∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
        (∫ x in Ω, ⟪P.ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
            (∫ x in Ω, star (P.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
          ∫ x in frontier Ω,
            star (P.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
            ∂D.boundaryMeasure) ∧
      P.ofLp.2.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D ∧
      HasTangentialTraceOn Ω D.boundaryMeasure (P.ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0
        (fun x ↦ twistedTangential3C (D.outwardNormal x) (P.ofLp.2.ofLp.2 x))) :
    HasWeakGradScalarOn Ω ((c • P).ofLp.1.ofLp.1 : Euclid3 → ℂ)
        ((c • P).ofLp.1.ofLp.2 : Euclid3 → Vec3C) ∧
      (∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
        (∫ x in Ω, ⟪(c • P).ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
            (∫ x in Ω, star ((c • P).ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
          ∫ x in frontier Ω,
            star ((c • P).ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
            ∂D.boundaryMeasure) ∧
      (c • P).ofLp.2.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D ∧
      HasTangentialTraceOn Ω D.boundaryMeasure ((c • P).ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0
        (fun x ↦ twistedTangential3C (D.outwardNormal x) ((c • P).ofLp.2.ofLp.2 x)) := by
  rcases hP with ⟨hP_grad, hP_bd, hP_tan, ⟨hP_u, hP_w, hP_curl, hP_int, hP_tr⟩⟩
  have hsm_φ : (c • P).ofLp.1.ofLp.1 = c • P.ofLp.1.ofLp.1 := rfl
  have hsm_g : (c • P).ofLp.1.ofLp.2 = c • P.ofLp.1.ofLp.2 := rfl
  have hsm_t : (c • P).ofLp.2.ofLp.1 = c • P.ofLp.2.ofLp.1 := rfl
  have hsm_s : (c • P).ofLp.2.ofLp.2 = c • P.ofLp.2.ofLp.2 := rfl
  have hgrad_smul : HasWeakGradScalarOn Ω ((c • P).ofLp.1.ofLp.1 : Euclid3 → ℂ)
      ((c • P).ofLp.1.ofLp.2 : Euclid3 → Vec3C) := by
    intro k
    refine ((hP_grad k).smul c).congr_ae ?_ ?_
    · exact (Lp.coeFn_smul c P.ofLp.1.ofLp.1).symm
    · filter_upwards [Lp.coeFn_smul c P.ofLp.1.ofLp.2] with x hx
      change c • P.ofLp.1.ofLp.2 x k = ((c • P).ofLp.1.ofLp.2 : Euclid3 → Vec3C) x k
      rw [hsm_g, hx, Pi.smul_apply, PiLp.smul_apply]
  have hbd_smul : ∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
      (∫ x in Ω, ⟪(c • P).ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
          (∫ x in Ω, star ((c • P).ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
        ∫ x in frontier Ω,
          star ((c • P).ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
          ∂D.boundaryMeasure := by
    intro Ψ hΨ
    have hmΨ := memLp_two_of_continuous_on_bounded hbdd hΨ.continuous
    have h1_eq : (∫ x in Ω, ⟪(c • P).ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) =
        star c * ∫ x in Ω, ⟪P.ofLp.1.ofLp.2 x, Ψ x⟫_ℂ := by
      rw [← L2.inner_toLp _ hmΨ, ← L2.inner_toLp _ hmΨ, hsm_g, inner_smul_left]; rfl
    have h2_ae : (fun x ↦ star ((c • P).ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x)
        =ᵐ[volume.restrict Ω]
        (fun x ↦ star c * (star (P.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x)) := by
      filter_upwards [Lp.coeFn_smul c P.ofLp.1.ofLp.1] with x hx
      rw [hsm_φ, hx, Pi.smul_apply, smul_eq_mul, star_mul]
      ring
    have h2_eq : (∫ x in Ω, star ((c • P).ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
        star c * ∫ x in Ω, star (P.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x := by
      rw [integral_congr_ae h2_ae, integral_const_mul]
    have h3_ae : (fun x ↦ star ((c • P).ofLp.2.ofLp.1 x) *
          ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ)
        =ᵐ[D.boundaryMeasure.restrict (frontier Ω)]
        (fun x ↦ star c * (star (P.ofLp.2.ofLp.1 x) *
          ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ)) := by
      filter_upwards [Lp.coeFn_smul c P.ofLp.2.ofLp.1] with x hx
      rw [hsm_t, hx, Pi.smul_apply, smul_eq_mul, star_mul]
      ring
    have h3_eq : (∫ x in frontier Ω,
          star ((c • P).ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
          ∂D.boundaryMeasure) =
        star c * ∫ x in frontier Ω,
          star (P.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
          ∂D.boundaryMeasure := by
      rw [integral_congr_ae h3_ae, integral_const_mul]
    rw [h1_eq, h2_eq, h3_eq, ← mul_add]
    exact congrArg (star c * ·) (hP_bd Ψ hΨ)
  have hlam_ae : (fun x ↦ twistedTangential3C (D.outwardNormal x) ((c • P).ofLp.2.ofLp.2 x))
      =ᵐ[D.boundaryMeasure.restrict (frontier Ω)]
      (fun x ↦ c • twistedTangential3C (D.outwardNormal x) (P.ofLp.2.ofLp.2 x)) := by
    filter_upwards [Lp.coeFn_smul c P.ofLp.2.ofLp.2] with x hx
    rw [hsm_s, hx, Pi.smul_apply, twistedTangential3C_smul]
  have hcurl_smul : HasWeakCurlOn Ω ((c • P).ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0 := by
    refine ⟨Lp.locallyIntegrableOn _ one_le_two, locallyIntegrableOn_zero, fun Φ hΦ ↦ ?_⟩
    have hmc := memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ
    have h1 := hP_curl.2.2 Φ hΦ
    have hz : (∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Φ x⟫_ℂ) = 0 := by simp
    rw [hz] at h1 ⊢
    rw [← L2.inner_toLp _ hmc] at h1 ⊢
    rw [hsm_g, inner_smul_left, h1, mul_zero]
  have htr_smul : HasTangentialTraceOn Ω D.boundaryMeasure
      ((c • P).ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0
      (fun x ↦ twistedTangential3C (D.outwardNormal x) ((c • P).ofLp.2.ofLp.2 x)) := by
    refine ⟨Lp.memLp _, MemLp.zero, hcurl_smul,
      (hP_int.smul c).congr hlam_ae.symm, fun Φ hΦ ↦ ?_⟩
    have hmc := memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalCurlVec3C hΦ).continuous
    have h1 := hP_tr Φ hΦ
    have hz : (∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Φ x⟫_ℂ) = 0 := by simp
    rw [hz, sub_zero] at h1 ⊢
    rw [← L2.inner_toLp _ hmc] at h1 ⊢
    rw [integral_inner_congr_ae_scalar hlam_ae]
    simp_rw [inner_smul_left]
    rw [integral_const_mul, ← h1, hsm_g, inner_smul_left]
  exact ⟨hgrad_smul, hbd_smul, (tangentialBoundaryL2Submodule Ω D).smul_mem c hP_tan,
    htr_smul⟩


/-- Complex Hilbert scalar impedance Sobolev submodule
$H^1_{\mathrm{imp}}(\Omega, D) := \{\varphi \in H^1(\Omega; \mathbb{C}) \mid
\varphi|_\Gamma \in H^1(\Gamma; \mathbb{C})\}$ consisting of quadruples
$((\varphi, \nabla \varphi), (\varphi_\Gamma, \nabla_\Gamma \varphi))$ in
`ImpedanceScalarAmbient Ω D` where $\nabla \varphi \in L^2(\Omega; \mathbb{C}^3)$ is the weak
interior gradient of $\varphi$, $\varphi_\Gamma \in L^2(\partial\Omega, \sigma_D; \mathbb{C})$
satisfies the scalar Gauss--Green trace formula, and
$\nabla_\Gamma \varphi \in \mathbf{L}^2_T(\partial\Omega)$ satisfies
$\gamma_T(\nabla \varphi) = \nabla_\Gamma \varphi \times \nu_D$ on $\partial\Omega$. -/
def impedanceScalarSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    Submodule ℂ (ImpedanceScalarAmbient Ω D) where
  carrier := {Q |
    HasWeakGradScalarOn Ω (Q.ofLp.1.ofLp.1 : Euclid3 → ℂ) (Q.ofLp.1.ofLp.2 : Euclid3 → Vec3C) ∧
    (∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
      (∫ x in Ω, ⟪Q.ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
          (∫ x in Ω, star (Q.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
        ∫ x in frontier Ω,
          star (Q.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
          ∂D.boundaryMeasure) ∧
    Q.ofLp.2.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D ∧
    HasTangentialTraceOn Ω D.boundaryMeasure (Q.ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0
      (fun x ↦ twistedTangential3C (D.outwardNormal x) (Q.ofLp.2.ofLp.2 x))}
  zero_mem' := by
    have h0φ : (0 : ImpedanceScalarAmbient Ω D).ofLp.1.ofLp.1 = 0 := rfl
    have h0g : (0 : ImpedanceScalarAmbient Ω D).ofLp.1.ofLp.2 = 0 := rfl
    have h0t : (0 : ImpedanceScalarAmbient Ω D).ofLp.2.ofLp.1 = 0 := rfl
    have h0s : (0 : ImpedanceScalarAmbient Ω D).ofLp.2.ofLp.2 = 0 := rfl
    have hgrad0 : HasWeakGradScalarOn Ω
        ((0 : ImpedanceScalarAmbient Ω D).ofLp.1.ofLp.1 : Euclid3 → ℂ)
        ((0 : ImpedanceScalarAmbient Ω D).ofLp.1.ofLp.2 : Euclid3 → Vec3C) := by
      refine hasWeakGradScalarOn_of_L2 _ _ fun k ψ hψ ↦ ?_
      rw [h0φ, h0g, map_zero, map_zero, map_zero, map_zero]
      simp
    have hbd0 : ∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
        (∫ x in Ω, ⟪(0 : ImpedanceScalarAmbient Ω D).ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
            (∫ x in Ω, star ((0 : ImpedanceScalarAmbient Ω D).ofLp.1.ofLp.1 x) *
              classicalDivVec3C Ψ x) =
          ∫ x in frontier Ω,
            star ((0 : ImpedanceScalarAmbient Ω D).ofLp.2.ofLp.1 x) *
              ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ ∂D.boundaryMeasure := by
      intro Ψ _
      have h1 : (fun x ↦ ⟪(0 : ImpedanceScalarAmbient Ω D).ofLp.1.ofLp.2 x, Ψ x⟫_ℂ)
          =ᵐ[volume.restrict Ω] 0 := by
        filter_upwards [Lp.coeFn_zero Vec3C 2 (volume.restrict Ω)] with x hx
        change ⟪((0 : ImpedanceScalarAmbient Ω D).ofLp.1.ofLp.2 : Euclid3 → Vec3C) x, Ψ x⟫_ℂ = 0
        rw [h0g, hx, Pi.zero_apply, inner_zero_left]
      have h2 : (fun x ↦ star ((0 : ImpedanceScalarAmbient Ω D).ofLp.1.ofLp.1 x) *
          classicalDivVec3C Ψ x) =ᵐ[volume.restrict Ω] 0 := by
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx
        change star (((0 : ImpedanceScalarAmbient Ω D).ofLp.1.ofLp.1 : Euclid3 → ℂ) x) *
          classicalDivVec3C Ψ x = 0
        rw [h0φ, hx, Pi.zero_apply, star_zero, zero_mul]
      have h3 : (fun x ↦ star ((0 : ImpedanceScalarAmbient Ω D).ofLp.2.ofLp.1 x) *
          ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ)
          =ᵐ[D.boundaryMeasure.restrict (frontier Ω)] 0 := by
        filter_upwards [Lp.coeFn_zero ℂ 2 (D.boundaryMeasure.restrict (frontier Ω))] with x hx
        change star (((0 : ImpedanceScalarAmbient Ω D).ofLp.2.ofLp.1 : Euclid3 → ℂ) x) *
          ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ = 0
        rw [h0t, hx, Pi.zero_apply, star_zero, zero_mul]
      rw [integral_eq_zero_of_ae h1, integral_eq_zero_of_ae h2, integral_eq_zero_of_ae h3,
        add_zero]
    have hlam0 : (fun x ↦ twistedTangential3C (D.outwardNormal x)
        ((0 : ImpedanceScalarAmbient Ω D).ofLp.2.ofLp.2 x))
        =ᵐ[D.boundaryMeasure.restrict (frontier Ω)] 0 := by
      filter_upwards [Lp.coeFn_zero Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))] with x hx
      change twistedTangential3C (D.outwardNormal x)
        (((0 : ImpedanceScalarAmbient Ω D).ofLp.2.ofLp.2 : Euclid3 → Vec3C) x) = 0
      rw [h0s, hx, Pi.zero_apply, twistedTangential3C_zero]
    have hcurl0 : HasWeakCurlOn Ω
        ((0 : ImpedanceScalarAmbient Ω D).ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0 := by
      refine ⟨Lp.locallyIntegrableOn _ one_le_two, locallyIntegrableOn_zero, fun Φ hΦ ↦ ?_⟩
      have hmc := memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ
      rw [← L2.inner_toLp _ hmc, h0g, inner_zero_left]
      have hz : (∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Φ x⟫_ℂ) = 0 := by simp
      rw [hz]
    have htr0 : HasTangentialTraceOn Ω D.boundaryMeasure
        ((0 : ImpedanceScalarAmbient Ω D).ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0
        (fun x ↦ twistedTangential3C (D.outwardNormal x)
          ((0 : ImpedanceScalarAmbient Ω D).ofLp.2.ofLp.2 x)) := by
      refine ⟨Lp.memLp _, MemLp.zero, hcurl0, integrableOn_zero.congr hlam0.symm, fun Φ hΦ ↦ ?_⟩
      have hmc := memLp_two_of_continuous_on_bounded hbdd
        (contDiff_classicalCurlVec3C hΦ).continuous
      rw [← L2.inner_toLp _ hmc, h0g, inner_zero_left]
      have hz : (∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Φ x⟫_ℂ) = 0 := by simp
      rw [hz, sub_self]
      exact (integral_eq_zero_of_ae (hlam0.mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, Pi.zero_apply, inner_zero_left, Pi.zero_apply])).symm
    exact ⟨hgrad0, hbd0, (tangentialBoundaryL2Submodule Ω D).zero_mem, htr0⟩
  add_mem' := impedanceScalarSubmodule_add_mem hbdd hGG
  smul_mem' := impedanceScalarSubmodule_smul_mem hbdd hGG

/-- Carrier-set unfolding of `impedanceScalarSubmodule`. -/
lemma impedanceScalarSubmodule_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    (impedanceScalarSubmodule hbdd hGG : Set (ImpedanceScalarAmbient Ω D)) =
      {Q |
        HasWeakGradScalarOn Ω (Q.ofLp.1.ofLp.1 : Euclid3 → ℂ) (Q.ofLp.1.ofLp.2 : Euclid3 → Vec3C) ∧
        (∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
          (∫ x in Ω, ⟪Q.ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
              (∫ x in Ω, star (Q.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
            ∫ x in frontier Ω,
              star (Q.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
              ∂D.boundaryMeasure) ∧
        Q.ofLp.2.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D ∧
        HasTangentialTraceOn Ω D.boundaryMeasure (Q.ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0
          (fun x ↦ twistedTangential3C (D.outwardNormal x) (Q.ofLp.2.ofLp.2 x))} := by rfl

/-- Membership characterization for `impedanceScalarSubmodule`. -/
@[simp, grind =] lemma mem_impedanceScalarSubmodule_iff {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {hGG : IsGaussGreenBoundaryDomain Ω D} {Q : ImpedanceScalarAmbient Ω D} :
    Q ∈ impedanceScalarSubmodule hbdd hGG ↔
      HasWeakGradScalarOn Ω (Q.ofLp.1.ofLp.1 : Euclid3 → ℂ) (Q.ofLp.1.ofLp.2 : Euclid3 → Vec3C) ∧
      (∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
        (∫ x in Ω, ⟪Q.ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
            (∫ x in Ω, star (Q.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
          ∫ x in frontier Ω,
            star (Q.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
            ∂D.boundaryMeasure) ∧
      Q.ofLp.2.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D ∧
      HasTangentialTraceOn Ω D.boundaryMeasure (Q.ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0
        (fun x ↦ twistedTangential3C (D.outwardNormal x) (Q.ofLp.2.ofLp.2 x)) := by rfl

/-- Norm-closedness of `impedanceScalarSubmodule` on any bounded Gauss--Green domain. -/
theorem isClosed_impedanceScalarSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    IsClosed (impedanceScalarSubmodule hbdd hGG : Set (ImpedanceScalarAmbient Ω D)) := by
  have heq : (impedanceScalarSubmodule hbdd hGG : Set (ImpedanceScalarAmbient Ω D)) =
      (⋂ (k : Fin 3) (ψ : {ψ : Euclid3 → ℝ // IsSmoothCompactSupportedOn Ω ψ}),
        {Q : ImpedanceScalarAmbient Ω D |
          ⟪lpReCLM Ω Q.ofLp.1.ofLp.1,
              (memLp_of_isSmoothCompactSupportedOn (ψ.2.partialDerivReal k)).toLp _⟫_ℝ =
            -⟪lpVecReCLM Ω k Q.ofLp.1.ofLp.2,
              (memLp_of_isSmoothCompactSupportedOn ψ.2).toLp _⟫_ℝ ∧
          ⟪lpImCLM Ω Q.ofLp.1.ofLp.1,
              (memLp_of_isSmoothCompactSupportedOn (ψ.2.partialDerivReal k)).toLp _⟫_ℝ =
            -⟪lpVecImCLM Ω k Q.ofLp.1.ofLp.2,
              (memLp_of_isSmoothCompactSupportedOn ψ.2).toLp _⟫_ℝ}) ∩
      (⋂ Ψ : {Ψ : Euclid3 → Vec3C // ContDiff ℝ ∞ Ψ},
        {Q : ImpedanceScalarAmbient Ω D |
          (∫ x in Ω, ⟪Q.ofLp.1.ofLp.2 x, Ψ.1 x⟫_ℂ) +
              (∫ x in Ω, star (Q.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ.1 x) =
            ∫ x in frontier Ω,
              star (Q.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ.1 x⟫_ℂ
              ∂D.boundaryMeasure}) ∩
      {Q : ImpedanceScalarAmbient Ω D | Q.ofLp.2.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D} ∩
      (⋂ Φ : {Φ : Euclid3 → Vec3C // IsSmoothCompactVec3TestOn Ω Φ},
        {Q : ImpedanceScalarAmbient Ω D |
          ∫ x in Ω, ⟪Q.ofLp.1.ofLp.2 x, classicalCurlVec3C Φ.1 x⟫_ℂ = 0}) ∩
      (⋂ Φ : {Φ : Euclid3 → Vec3C // ContDiff ℝ ∞ Φ},
        {Q : ImpedanceScalarAmbient Ω D |
          ∫ x in Ω, ⟪Q.ofLp.1.ofLp.2 x, classicalCurlVec3C Φ.1 x⟫_ℂ =
            ∫ x in frontier Ω,
              ⟪twistedTangential3C (D.outwardNormal x) (Q.ofLp.2.ofLp.2 x), Φ.1 x⟫_ℂ
              ∂D.boundaryMeasure}) := by
    ext Q
    simp only [SetLike.mem_coe, mem_impedanceScalarSubmodule_iff, mem_inter_iff, mem_iInter,
      mem_ofPred_eq]
    constructor
    · rintro ⟨hgrad, hbd, htan, htr⟩
      refine ⟨⟨⟨⟨fun k ψ ↦ l2_inner_eq_integral_hasWeakGradScalarOn hgrad k ψ.2,
          fun Ψ ↦ hbd Ψ.1 Ψ.2⟩, htan⟩, fun Φ ↦ ?_⟩, fun Φ ↦ ?_⟩
      · have hc := htr.2.2.1.2.2 Φ.1 Φ.2
        have hz : (∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Φ.1 x⟫_ℂ) = 0 := by simp
        rwa [hz] at hc
      · have ht := htr.2.2.2.2 Φ.1 Φ.2
        have hz : (∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Φ.1 x⟫_ℂ) = 0 := by simp
        rwa [hz, sub_zero] at ht
    · rintro ⟨⟨⟨⟨hgrad, hbd⟩, htan⟩, hcurl⟩, htr⟩
      have hint_lam : IntegrableOn
          (fun x ↦ twistedTangential3C (D.outwardNormal x) (Q.ofLp.2.ofLp.2 x))
          (frontier Ω) D.boundaryMeasure := by
        rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, hfin, _, _, _, _⟩
        exact (memLp_twistedTangential3C_normal_scalar hGG Q.ofLp.2.ofLp.2).integrable one_le_two
      refine ⟨hasWeakGradScalarOn_of_L2 _ _ fun k ψ hψ ↦ hgrad k ⟨ψ, hψ⟩,
        fun Ψ hΨ ↦ hbd ⟨Ψ, hΨ⟩, htan, Lp.memLp _, MemLp.zero,
        ⟨Lp.locallyIntegrableOn _ one_le_two, locallyIntegrableOn_zero, fun Φ hΦ ↦ by
          have hz : (∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Φ x⟫_ℂ) = 0 := by simp
          rw [hz]
          exact hcurl ⟨Φ, hΦ⟩⟩,
        hint_lam,
        fun Φ hΦ ↦ ?_⟩
      have hz : (∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Φ x⟫_ℂ) = 0 := by simp
      rw [hz, sub_zero]
      exact htr ⟨Φ, hΦ⟩
  rw [heq]
  have hc_outer : Continuous (fun Q : ImpedanceScalarAmbient Ω D ↦ Q.ofLp) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).continuous
  have hc_left : Continuous (fun Q : ImpedanceScalarAmbient Ω D ↦ Q.ofLp.1.ofLp) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).continuous.comp hc_outer.fst
  have hc_right : Continuous (fun Q : ImpedanceScalarAmbient Ω D ↦ Q.ofLp.2.ofLp) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).continuous.comp hc_outer.snd
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun ψ ↦ ?_)
    (isClosed_iInter fun Ψ ↦ ?_))
    ((isClosed_tangentialBoundaryL2Submodule Ω D).preimage hc_right.snd))
    (isClosed_iInter fun Φ ↦ ?_))
    (isClosed_iInter fun Φ ↦ ?_)
  · exact IsClosed.and
      (isClosed_eq ((lpReCLM Ω).continuous.comp hc_left.fst |>.inner continuous_const)
        ((lpVecReCLM Ω k).continuous.comp hc_left.snd |>.inner continuous_const |>.neg))
      (isClosed_eq ((lpImCLM Ω).continuous.comp hc_left.fst |>.inner continuous_const)
        ((lpVecImCLM Ω k).continuous.comp hc_left.snd |>.inner continuous_const |>.neg))
  · have hmΨ := memLp_two_of_continuous_on_bounded hbdd Ψ.2.continuous
    have hmd := memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalDivVec3C Ψ.2).continuous
    have hm_bd := memLp_frontier_normal_inner hbdd hGG Ψ.2.continuous
    have h_div (Q : ImpedanceScalarAmbient Ω D) :
        (∫ x in Ω, star (Q.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ.1 x) =
          ⟪Q.ofLp.1.ofLp.1, hmd.toLp (classicalDivVec3C Ψ.1)⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmd.coeFn_toLp] with x hx
      rw [hx]; simp [RCLike.inner_apply, mul_comm]
    have h_bd (Q : ImpedanceScalarAmbient Ω D) :
        (∫ x in frontier Ω,
            star (Q.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ.1 x⟫_ℂ
            ∂D.boundaryMeasure) =
          ⟪Q.ofLp.2.ofLp.1, hm_bd.toLp _⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hm_bd.coeFn_toLp] with x hx
      rw [hx]; simp [RCLike.inner_apply, mul_comm]
    simp_rw [← L2.inner_toLp _ hmΨ, h_div, h_bd]
    exact isClosed_eq
      ((hc_left.snd.inner continuous_const).add (hc_left.fst.inner continuous_const))
      (hc_right.fst.inner continuous_const)
  · have hmc := memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn Φ.2
    simp_rw [← L2.inner_toLp _ hmc]
    exact isClosed_eq (hc_left.snd.inner continuous_const) continuous_const
  · have hmc := memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalCurlVec3C Φ.2).continuous
    have hmΦ_bd := memLp_frontier_scalar hbdd hGG Φ.2.continuous
    have h2 (Q : ImpedanceScalarAmbient Ω D) :
        ∫ x in frontier Ω,
            ⟪twistedTangential3C (D.outwardNormal x) (Q.ofLp.2.ofLp.2 x), Φ.1 x⟫_ℂ
            ∂D.boundaryMeasure =
          ⟪twistedTraceL2CLMScalar hGG Q.ofLp.2.ofLp.2, hmΦ_bd.toLp Φ.1⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_twistedTangential3C_normal_scalar hGG Q.ofLp.2.ofLp.2).coeFn_toLp,
        hmΦ_bd.coeFn_toLp] with x h1x h2x
      change ⟪twistedTangential3C (D.outwardNormal x) (Q.ofLp.2.ofLp.2 x), Φ.1 x⟫_ℂ =
        ⟪((memLp_twistedTangential3C_normal_scalar hGG Q.ofLp.2.ofLp.2).toLp _) x,
          (hmΦ_bd.toLp Φ.1) x⟫_ℂ
      rw [h1x, h2x]
    simp_rw [← L2.inner_toLp _ hmc, h2]
    exact isClosed_eq (hc_left.snd.inner continuous_const)
      (((twistedTraceL2CLMScalar hGG).continuous.comp hc_right.snd).inner continuous_const)

/-- Hilbert completeness of `impedanceScalarSubmodule` on a bounded Gauss--Green domain. -/
theorem completeSpace_impedanceScalarSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    CompleteSpace (impedanceScalarSubmodule hbdd hGG) :=
  (isClosed_impedanceScalarSubmodule hbdd hGG).completeSpace_coe

private def scalarLeftPairCLM (Ω : Set Euclid3) (D : GaussGreenBundle 3) :
    ImpedanceScalarAmbient Ω D →L[ℂ]
      Lp ℂ 2 (volume.restrict Ω) × Lp Vec3C 2 (volume.restrict Ω) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℂ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap)

private def scalarRightPairCLM (Ω : Set Euclid3) (D : GaussGreenBundle 3) :
    ImpedanceScalarAmbient Ω D →L[ℂ]
      Lp ℂ 2 (D.boundaryMeasure.restrict (frontier Ω)) ×
        Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℂ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap)

/-- Continuous $\mathbb{C}$-linear interior value projection
$((\varphi, \nabla\varphi), (\varphi_\Gamma, \nabla_\Gamma\varphi)) \mapsto \varphi$. -/
def impedanceScalarValueCLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    impedanceScalarSubmodule hbdd hGG →L[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  ((ContinuousLinearMap.fst ℂ _ _).comp (scalarLeftPairCLM Ω D)).comp
    (impedanceScalarSubmodule hbdd hGG).subtypeL

/-- Function-level unfolding of `impedanceScalarValueCLM`. -/
lemma impedanceScalarValueCLM_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    (impedanceScalarValueCLM hbdd hGG :
        impedanceScalarSubmodule hbdd hGG → Lp ℂ 2 (volume.restrict Ω)) =
      fun φ ↦ φ.1.ofLp.1.ofLp.1 := by rfl

/-- Pointwise evaluation of `impedanceScalarValueCLM`. -/
@[simp, grind =] lemma impedanceScalarValueCLM_apply {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {hGG : IsGaussGreenBoundaryDomain Ω D} (φ : impedanceScalarSubmodule hbdd hGG) :
    impedanceScalarValueCLM hbdd hGG φ = φ.1.ofLp.1.ofLp.1 := by rfl

/-- Continuous $\mathbb{C}$-linear weak interior gradient projection
$((\varphi, \nabla\varphi), (\varphi_\Gamma, \nabla_\Gamma\varphi)) \mapsto \nabla\varphi$. -/
def impedanceScalarGradCLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    impedanceScalarSubmodule hbdd hGG →L[ℂ] Lp Vec3C 2 (volume.restrict Ω) :=
  ((ContinuousLinearMap.snd ℂ _ _).comp (scalarLeftPairCLM Ω D)).comp
    (impedanceScalarSubmodule hbdd hGG).subtypeL

/-- Function-level unfolding of `impedanceScalarGradCLM`. -/
lemma impedanceScalarGradCLM_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    (impedanceScalarGradCLM hbdd hGG :
        impedanceScalarSubmodule hbdd hGG → Lp Vec3C 2 (volume.restrict Ω)) =
      fun φ ↦ φ.1.ofLp.1.ofLp.2 := by rfl

/-- Pointwise evaluation of `impedanceScalarGradCLM`. -/
@[simp, grind =] lemma impedanceScalarGradCLM_apply {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {hGG : IsGaussGreenBoundaryDomain Ω D} (φ : impedanceScalarSubmodule hbdd hGG) :
    impedanceScalarGradCLM hbdd hGG φ = φ.1.ofLp.1.ofLp.2 := by rfl

/-- Continuous $\mathbb{C}$-linear Dirichlet boundary trace projection
$((\varphi, \nabla\varphi), (\varphi_\Gamma, \nabla_\Gamma\varphi)) \mapsto \varphi_\Gamma$. -/
def impedanceScalarTraceCLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    impedanceScalarSubmodule hbdd hGG →L[ℂ]
      Lp ℂ 2 (D.boundaryMeasure.restrict (frontier Ω)) :=
  ((ContinuousLinearMap.fst ℂ _ _).comp (scalarRightPairCLM Ω D)).comp
    (impedanceScalarSubmodule hbdd hGG).subtypeL

/-- Function-level unfolding of `impedanceScalarTraceCLM`. -/
lemma impedanceScalarTraceCLM_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    (impedanceScalarTraceCLM hbdd hGG :
        impedanceScalarSubmodule hbdd hGG →
          Lp ℂ 2 (D.boundaryMeasure.restrict (frontier Ω))) =
      fun φ ↦ φ.1.ofLp.2.ofLp.1 := by rfl

/-- Pointwise evaluation of `impedanceScalarTraceCLM`. -/
@[simp, grind =] lemma impedanceScalarTraceCLM_apply {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {hGG : IsGaussGreenBoundaryDomain Ω D} (φ : impedanceScalarSubmodule hbdd hGG) :
    impedanceScalarTraceCLM hbdd hGG φ = φ.1.ofLp.2.ofLp.1 := by rfl

/-- Continuous $\mathbb{C}$-linear surface gradient projection
$((\varphi, \nabla\varphi), (\varphi_\Gamma, \nabla_\Gamma\varphi)) \mapsto
\nabla_\Gamma\varphi$. -/
def impedanceScalarSurfaceGradCLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    impedanceScalarSubmodule hbdd hGG →L[ℂ]
      Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)) :=
  ((ContinuousLinearMap.snd ℂ _ _).comp (scalarRightPairCLM Ω D)).comp
    (impedanceScalarSubmodule hbdd hGG).subtypeL

/-- Function-level unfolding of `impedanceScalarSurfaceGradCLM`. -/
lemma impedanceScalarSurfaceGradCLM_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    (impedanceScalarSurfaceGradCLM hbdd hGG :
        impedanceScalarSubmodule hbdd hGG →
          Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) =
      fun φ ↦ φ.1.ofLp.2.ofLp.2 := by rfl

/-- Pointwise evaluation of `impedanceScalarSurfaceGradCLM`. -/
@[simp, grind =] lemma impedanceScalarSurfaceGradCLM_apply {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {hGG : IsGaussGreenBoundaryDomain Ω D} (φ : impedanceScalarSubmodule hbdd hGG) :
    impedanceScalarSurfaceGradCLM hbdd hGG φ = φ.1.ofLp.2.ofLp.2 := by rfl

/-! ### 2. Gradient Embedding into $\mathbf{X}_{\mathrm{imp}}$ and Wavenumber Scalar Norm -/

private lemma hasTangentialTraceOn_coe_zero {Ω : Set Euclid3} {σ : Measure Euclid3}
    {u lam_tr : Euclid3 → Vec3C} (h : HasTangentialTraceOn Ω σ u 0 lam_tr) :
    HasTangentialTraceOn Ω σ u ((0 : Lp Vec3C 2 (volume.restrict Ω)) : Euclid3 → Vec3C)
      lam_tr := by
  rcases h with ⟨hu, _, hcurl, hint, htr⟩
  have h0 : ((0 : Lp Vec3C 2 (volume.restrict Ω)) : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] 0 :=
    Lp.coeFn_zero Vec3C 2 (volume.restrict Ω)
  refine ⟨hu, Lp.memLp 0, ⟨hcurl.1, Lp.locallyIntegrableOn 0 one_le_two, fun Φ hΦ ↦ ?_⟩, hint,
    fun Φ hΦ ↦ ?_⟩
  · rw [integral_inner_congr_ae_scalar h0]
    exact hcurl.2.2 Φ hΦ
  · rw [integral_inner_congr_ae_scalar h0]
    exact htr Φ hΦ

private def scalarGradLiftMap {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    impedanceScalarSubmodule hbdd hGG →ₗ[ℂ] impedanceMaxwellSubmodule hbdd D where
  toFun φ := ⟨WithLp.toLp 2 (WithLp.toLp 2 (φ.1.ofLp.1.ofLp.2, 0), φ.1.ofLp.2.ofLp.2),
    mem_impedanceMaxwellSubmodule_iff.mpr (by
      have hφ := (mem_impedanceScalarSubmodule_iff.mp φ.2).2.2
      simpa only [WithLp.ofLp_toLp] using ⟨hφ.1, hasTangentialTraceOn_coe_zero hφ.2⟩)⟩
  map_add' φ ψ := by
    refine Subtype.ext (WithLp.ofLp_injective 2
      (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl ?_)) rfl))
    exact (add_zero (0 : Lp Vec3C 2 (volume.restrict Ω))).symm
  map_smul' c φ := by
    refine Subtype.ext (WithLp.ofLp_injective 2
      (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl ?_)) rfl))
    exact (smul_zero c : c • (0 : Lp Vec3C 2 (volume.restrict Ω)) = 0).symm

/-- Continuous $\mathbb{C}$-linear gradient lifting
$\varphi \mapsto (\nabla\varphi, 0, \nabla_\Gamma\varphi)$ mapping
`impedanceScalarSubmodule hbdd hGG` into `impedanceMaxwellSubmodule hbdd D` (with norm at most
`1` since the ambient spaces carry $\ell^2$-product norms). -/
def impedanceScalarGradToXImpCLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    impedanceScalarSubmodule hbdd hGG →L[ℂ] impedanceMaxwellSubmodule hbdd D :=
  LinearMap.mkContinuous (scalarGradLiftMap hbdd hGG) 1 fun φ ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_impedanceMaxwell]
    simp only [scalarGradLiftMap, LinearMap.coe_mk, AddHom.coe_mk, impedanceMaxwellFieldCLM_apply,
      impedanceMaxwellCurlCLM_apply, impedanceMaxwellTraceCLM_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    change ‖φ.1.ofLp.1.ofLp.2‖ ^ 2 + ‖φ.1.ofLp.2.ofLp.2‖ ^ 2 ≤ ‖φ.1‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖φ.1.ofLp.1.ofLp.2‖ ^ 2 + ‖φ.1.ofLp.2.ofLp.2‖ ^ 2 ≤
      ‖φ.1.ofLp.1.ofLp.1‖ ^ 2 + ‖φ.1.ofLp.1.ofLp.2‖ ^ 2 +
        (‖φ.1.ofLp.2.ofLp.1‖ ^ 2 + ‖φ.1.ofLp.2.ofLp.2‖ ^ 2)
    linarith [sq_nonneg ‖φ.1.ofLp.1.ofLp.1‖, sq_nonneg ‖φ.1.ofLp.2.ofLp.1‖]

/-- Function-level unfolding of `impedanceScalarGradToXImpCLM`. -/
lemma impedanceScalarGradToXImpCLM_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    (impedanceScalarGradToXImpCLM hbdd hGG :
        impedanceScalarSubmodule hbdd hGG → impedanceMaxwellSubmodule hbdd D) =
      fun φ ↦
        ⟨WithLp.toLp 2 (WithLp.toLp 2 (φ.1.ofLp.1.ofLp.2, 0), φ.1.ofLp.2.ofLp.2),
          mem_impedanceMaxwellSubmodule_iff.mpr (by
            have hφ := (mem_impedanceScalarSubmodule_iff.mp φ.2).2.2
            simpa only [WithLp.ofLp_toLp] using
              ⟨hφ.1, hasTangentialTraceOn_coe_zero hφ.2⟩)⟩ := by rfl

/-- Pointwise evaluation of `impedanceScalarGradToXImpCLM`. -/
@[simp, grind =] lemma impedanceScalarGradToXImpCLM_apply {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {hGG : IsGaussGreenBoundaryDomain Ω D} (φ : impedanceScalarSubmodule hbdd hGG) :
    impedanceScalarGradToXImpCLM hbdd hGG φ =
      ⟨WithLp.toLp 2 (WithLp.toLp 2 (φ.1.ofLp.1.ofLp.2, 0), φ.1.ofLp.2.ofLp.2),
        mem_impedanceMaxwellSubmodule_iff.mpr (by
          have hφ := (mem_impedanceScalarSubmodule_iff.mp φ.2).2.2
          simpa only [WithLp.ofLp_toLp] using
            ⟨hφ.1, hasTangentialTraceOn_coe_zero hφ.2⟩)⟩ := by rfl

/-- Every lifted gradient `impedanceScalarGradToXImpCLM hbdd hGG φ` has zero curl and therefore
lies in the curl-free subspace `impedanceMaxwellCurlFreeSubmodule hbdd D`. -/
theorem impedanceScalarGradToXImpCLM_mem_curlFree {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {hGG : IsGaussGreenBoundaryDomain Ω D} (φ : impedanceScalarSubmodule hbdd hGG) :
    impedanceScalarGradToXImpCLM hbdd hGG φ ∈ impedanceMaxwellCurlFreeSubmodule hbdd D := by
  rw [mem_impedanceMaxwellCurlFreeSubmodule_iff, impedanceMaxwellCurlCLM_apply,
    impedanceScalarGradToXImpCLM_apply]

/-- Gradient subspace
$\nabla H^1_{\mathrm{imp}}(\Omega, D) \le \mathbf{X}_{\mathrm{imp}}(\Omega, D)$
consisting of lifted weak gradients $(\nabla\varphi, 0, \nabla_\Gamma\varphi)$ for
$\varphi \in H^1_{\mathrm{imp}}(\Omega, D)$. -/
def impedanceScalarGradSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    Submodule ℂ (impedanceMaxwellSubmodule hbdd D) :=
  LinearMap.range (impedanceScalarGradToXImpCLM hbdd hGG).toLinearMap

/-- Unfolding of `impedanceScalarGradSubmodule`. -/
lemma impedanceScalarGradSubmodule_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    impedanceScalarGradSubmodule hbdd hGG =
      LinearMap.range (impedanceScalarGradToXImpCLM hbdd hGG).toLinearMap := by rfl

/-- Membership characterization for `impedanceScalarGradSubmodule`. -/
@[simp, grind =] lemma mem_impedanceScalarGradSubmodule_iff {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {hGG : IsGaussGreenBoundaryDomain Ω D} {w : impedanceMaxwellSubmodule hbdd D} :
    w ∈ impedanceScalarGradSubmodule hbdd hGG ↔
      ∃ φ : impedanceScalarSubmodule hbdd hGG,
        impedanceScalarGradToXImpCLM hbdd hGG φ = w := by rfl

/-- Every element of `impedanceScalarGradSubmodule` has vanishing weak curl. -/
theorem impedanceScalarGradSubmodule_le_curlFree {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D) :
    impedanceScalarGradSubmodule hbdd hGG ≤ impedanceMaxwellCurlFreeSubmodule hbdd D := by
  rintro w hw
  rw [mem_impedanceScalarGradSubmodule_iff] at hw
  rcases hw with ⟨φ, rfl⟩
  exact impedanceScalarGradToXImpCLM_mem_curlFree φ

/-- Squared wavenumber-weighted scalar impedance norm
$\|\varphi\|_{H^1_{\mathrm{imp}}(\Omega), k}^2 :=
|k| \|\nabla_\Gamma \varphi\|_{L^2(\Gamma)}^2 +
k^2 \|\nabla \varphi\|_{L^2(\Omega)}^2 +
k^2 \|\varphi\|_{L^2(\Omega)}^2$. -/
def wavenumberScalarImpedanceNormSq {Ω : Set Euclid3} {hbdd : Bornology.IsBounded Ω}
    {D : GaussGreenBundle 3} {hGG : IsGaussGreenBoundaryDomain Ω D}
    (k : ℝ) (φ : impedanceScalarSubmodule hbdd hGG) : ℝ :=
  |k| * ‖impedanceScalarSurfaceGradCLM hbdd hGG φ‖ ^ 2 +
    k ^ 2 * ‖impedanceScalarGradCLM hbdd hGG φ‖ ^ 2 +
    k ^ 2 * ‖impedanceScalarValueCLM hbdd hGG φ‖ ^ 2

/-- Function-level unfolding of `wavenumberScalarImpedanceNormSq`. -/
lemma wavenumberScalarImpedanceNormSq_def {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D) (k : ℝ) :
    wavenumberScalarImpedanceNormSq (hbdd := hbdd) (hGG := hGG) k = fun φ ↦
      |k| * ‖impedanceScalarSurfaceGradCLM hbdd hGG φ‖ ^ 2 +
        k ^ 2 * ‖impedanceScalarGradCLM hbdd hGG φ‖ ^ 2 +
        k ^ 2 * ‖impedanceScalarValueCLM hbdd hGG φ‖ ^ 2 := by rfl

/-- Pointwise evaluation of `wavenumberScalarImpedanceNormSq`. -/
@[simp, grind =] lemma wavenumberScalarImpedanceNormSq_apply {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {hGG : IsGaussGreenBoundaryDomain Ω D} (k : ℝ) (φ : impedanceScalarSubmodule hbdd hGG) :
    wavenumberScalarImpedanceNormSq k φ =
      |k| * ‖impedanceScalarSurfaceGradCLM hbdd hGG φ‖ ^ 2 +
        k ^ 2 * ‖impedanceScalarGradCLM hbdd hGG φ‖ ^ 2 +
        k ^ 2 * ‖impedanceScalarValueCLM hbdd hGG φ‖ ^ 2 := by rfl

/-- Nonnegativity of `wavenumberScalarImpedanceNormSq`. -/
lemma wavenumberScalarImpedanceNormSq_nonneg {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {hGG : IsGaussGreenBoundaryDomain Ω D} (k : ℝ) (φ : impedanceScalarSubmodule hbdd hGG) :
    0 ≤ wavenumberScalarImpedanceNormSq k φ := by
  rw [wavenumberScalarImpedanceNormSq_apply]
  positivity

/-- Vanishing of `wavenumberScalarImpedanceNormSq` at zero. -/
lemma wavenumberScalarImpedanceNormSq_zero {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D) (k : ℝ) :
    wavenumberScalarImpedanceNormSq (hbdd := hbdd) (hGG := hGG) k 0 = 0 := by
  simp [wavenumberScalarImpedanceNormSq_apply]

/-- Wavenumber-weighted scalar impedance norm
$\|\varphi\|_{H^1_{\mathrm{imp}}(\Omega), k} =
(|k| \|\nabla_\Gamma \varphi\|_{L^2(\Gamma)}^2 +
k^2 \|\nabla \varphi\|_{L^2(\Omega)}^2 +
k^2 \|\varphi\|_{L^2(\Omega)}^2)^{1/2}$. -/
def wavenumberScalarImpedanceNorm {Ω : Set Euclid3} {hbdd : Bornology.IsBounded Ω}
    {D : GaussGreenBundle 3} {hGG : IsGaussGreenBoundaryDomain Ω D}
    (k : ℝ) (φ : impedanceScalarSubmodule hbdd hGG) : ℝ :=
  Real.sqrt (wavenumberScalarImpedanceNormSq k φ)

/-- Function-level unfolding of `wavenumberScalarImpedanceNorm`. -/
lemma wavenumberScalarImpedanceNorm_def {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D) (k : ℝ) :
    wavenumberScalarImpedanceNorm (hbdd := hbdd) (hGG := hGG) k = fun φ ↦
      Real.sqrt (wavenumberScalarImpedanceNormSq k φ) := by rfl

/-- Pointwise evaluation of `wavenumberScalarImpedanceNorm`. -/
@[simp, grind =] lemma wavenumberScalarImpedanceNorm_apply {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {hGG : IsGaussGreenBoundaryDomain Ω D} (k : ℝ) (φ : impedanceScalarSubmodule hbdd hGG) :
    wavenumberScalarImpedanceNorm k φ = Real.sqrt (wavenumberScalarImpedanceNormSq k φ) := by rfl

/-- Nonnegativity of `wavenumberScalarImpedanceNorm`. -/
lemma wavenumberScalarImpedanceNorm_nonneg {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {hGG : IsGaussGreenBoundaryDomain Ω D} (k : ℝ) (φ : impedanceScalarSubmodule hbdd hGG) :
    0 ≤ wavenumberScalarImpedanceNorm k φ :=
  Real.sqrt_nonneg _

/-- Pointwise membership predicate `MemImpedanceScalarSpace Ω D φ` asserting that a scalar
function `φ : Euclid3 → ℂ` belongs to $H^1_{\mathrm{imp}}(\Omega, D)$: `φ` admits a weak
interior gradient `Dφ ∈ L²(Ω; ℂ³)` and a tangential surface gradient
`gradΓ ∈ L²_T(∂Ω, σ_D)` satisfying the scalar Gauss--Green boundary identity and tangential
trace relation $\gamma_T(\nabla \varphi) = \nabla_\Gamma \varphi \times \nu_D$. -/
def MemImpedanceScalarSpace (Ω : Set Euclid3) (D : GaussGreenBundle 3)
    (φ : Euclid3 → ℂ) : Prop :=
  MemLp φ 2 (volume.restrict Ω) ∧
  MemLp φ 2 (D.boundaryMeasure.restrict (frontier Ω)) ∧
  ∃ (Dφ : Euclid3 → Vec3C) (gradΓ : Euclid3 → Vec3C),
    MemLp Dφ 2 (volume.restrict Ω) ∧
    MemLp gradΓ 2 (D.boundaryMeasure.restrict (frontier Ω)) ∧
    HasWeakGradScalarOn Ω φ Dφ ∧
    (∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
      (∫ x in Ω, ⟪Dφ x, Ψ x⟫_ℂ) +
          (∫ x in Ω, star (φ x) * classicalDivVec3C Ψ x) =
        ∫ x in frontier Ω,
          star (φ x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
          ∂D.boundaryMeasure) ∧
    (∀ᵐ x ∂D.boundaryMeasure.restrict (frontier Ω),
      ⟪realToVec3C (D.outwardNormal x), gradΓ x⟫_ℂ = 0) ∧
    HasTangentialTraceOn Ω D.boundaryMeasure Dφ 0
      (fun x ↦ twistedTangential3C (D.outwardNormal x) (gradΓ x))

/-- Unapplied definitional representation of `MemImpedanceScalarSpace`. -/
lemma memImpedanceScalarSpace_def (Ω : Set Euclid3) (D : GaussGreenBundle 3) :
    MemImpedanceScalarSpace Ω D = fun φ ↦
      MemLp φ 2 (volume.restrict Ω) ∧
      MemLp φ 2 (D.boundaryMeasure.restrict (frontier Ω)) ∧
      ∃ (Dφ : Euclid3 → Vec3C) (gradΓ : Euclid3 → Vec3C),
        MemLp Dφ 2 (volume.restrict Ω) ∧
        MemLp gradΓ 2 (D.boundaryMeasure.restrict (frontier Ω)) ∧
        HasWeakGradScalarOn Ω φ Dφ ∧
        (∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
          (∫ x in Ω, ⟪Dφ x, Ψ x⟫_ℂ) +
              (∫ x in Ω, star (φ x) * classicalDivVec3C Ψ x) =
            ∫ x in frontier Ω,
              star (φ x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
              ∂D.boundaryMeasure) ∧
        (∀ᵐ x ∂D.boundaryMeasure.restrict (frontier Ω),
          ⟪realToVec3C (D.outwardNormal x), gradΓ x⟫_ℂ = 0) ∧
        HasTangentialTraceOn Ω D.boundaryMeasure Dφ 0
          (fun x ↦ twistedTangential3C (D.outwardNormal x) (gradΓ x)) := by rfl

/-- Characterization of `MemImpedanceScalarSpace`. -/
@[simp, grind =] lemma memImpedanceScalarSpace_iff (Ω : Set Euclid3) (D : GaussGreenBundle 3)
    (φ : Euclid3 → ℂ) :
    MemImpedanceScalarSpace Ω D φ ↔
      MemLp φ 2 (volume.restrict Ω) ∧
      MemLp φ 2 (D.boundaryMeasure.restrict (frontier Ω)) ∧
      ∃ (Dφ : Euclid3 → Vec3C) (gradΓ : Euclid3 → Vec3C),
        MemLp Dφ 2 (volume.restrict Ω) ∧
        MemLp gradΓ 2 (D.boundaryMeasure.restrict (frontier Ω)) ∧
        HasWeakGradScalarOn Ω φ Dφ ∧
        (∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
          (∫ x in Ω, ⟪Dφ x, Ψ x⟫_ℂ) +
              (∫ x in Ω, star (φ x) * classicalDivVec3C Ψ x) =
            ∫ x in frontier Ω,
              star (φ x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
              ∂D.boundaryMeasure) ∧
        (∀ᵐ x ∂D.boundaryMeasure.restrict (frontier Ω),
          ⟪realToVec3C (D.outwardNormal x), gradΓ x⟫_ℂ = 0) ∧
        HasTangentialTraceOn Ω D.boundaryMeasure Dφ 0
          (fun x ↦ twistedTangential3C (D.outwardNormal x) (gradΓ x)) := by rfl

end ImpedanceScalarSpace

end MeasureTheory

