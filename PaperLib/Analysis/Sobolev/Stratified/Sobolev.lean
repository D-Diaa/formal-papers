module

public import PaperLib.Analysis.Sobolev.Stratified.HardyPoincare
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Basic

import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Folland–Stein Horizontal Sobolev Spaces on Stratified Carnot Groups

This module develops the Folland–Stein horizontal Sobolev spaces $S^{1,p}(D)$ and
$\mathring{S}^{1,p}(D)$, the horizontal Dirichlet energy functional $\mathcal{J}_p$, closedness
and Banach space completeness of $S^{1,p}(D)$ and $\mathring{S}^{1,p}(D)$, the canonical
embedding of $C_{\mathrm{c}}^1(D)$, and extension of the Ruzhansky–Suragan horizontal $L^p$
Poincaré inequality to $\mathring{S}^{1,p}(D)$ on arbitrary stratified Carnot groups.

## Main declarations

- `PaperLib.CarnotGroup.HorJet`, `PaperLib.CarnotGroup.IsWeakHorGrad`: horizontal 1-jet fiber `ℝ ×
  EuclideanSpace ℝ (Fin (horDim G))` and weak horizontal gradient predicate on open `D ⊆ G`.
- `PaperLib.CarnotGroup.weakHorPairingCLM`, `PaperLib.CarnotGroup.FollandSteinSobolev`,
  `PaperLib.CarnotGroup.mem_follandSteinSobolev_iff`,
  `PaperLib.CarnotGroup.isClosed_follandSteinSobolev`: continuous distributional weak-gradient
  functionals and Folland–Stein horizontal Sobolev space $S^{1,p}(D)$ as a closed `ℝ`-submodule of
  `Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D)`.
- `PaperLib.CarnotGroup.dirichletFunctional`, `PaperLib.CarnotGroup.dirichletFunctionalFn`,
  `PaperLib.CarnotGroup.dirichletFunctional_nonneg`,
  `PaperLib.CarnotGroup.dirichletFunctionalFn_nonneg`: horizontal Dirichlet functional
  $\mathcal{J}_p(w) = (\int_D \|\nabla_{\mathrm{H}}^{\mathrm{w}} w\|^p)^{1/p}$.
- `PaperLib.CarnotGroup.memLp_horJet_of_isC1CompactSupport`, `PaperLib.CarnotGroup.toHorJetLp`,
  `PaperLib.CarnotGroup.FollandSteinSobolevZero`,
  `PaperLib.CarnotGroup.toHorJetLp_mem_follandSteinSobolevZero`,
  `PaperLib.CarnotGroup.follandSteinSobolevZero_le_follandSteinSobolev`: canonical jet embedding
  of $C_{\mathrm{c}}^1(D)$ and homogeneous Dirichlet horizontal Sobolev space
  $\mathring{S}^{1,p}(D)$.
- `PaperLib.CarnotGroup.poincare_inv_horRadius_follandSteinSobolevZero`,
  `PaperLib.CarnotGroup.horizontal_poincare_follandSteinSobolevZero`: extension of the horizontal
  $L^p$ Poincaré inequalities from $C_{\mathrm{c}}^1(D)$ to $\mathring{S}^{1,p}(D)$.
-/

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

public section

namespace PaperLib.CarnotGroup

open _root_.CarnotGroup

section SupportBoundHelper

private lemma exists_bound_tsupport {G : Type*} [TopologicalSpace G] {ψ : G → ℝ}
    (hcont : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G, |ψ x| ≤ C := by
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
  refine ⟨max 0 C, le_max_left _ _, fun x ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC x).trans (le_max_right _ _)

end SupportBoundHelper

section CompactPairingHelpers

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private lemma isFiniteMeasure_restrict_compact {D K : Set G} (hK : IsCompact K) :
    IsFiniteMeasure (((HomogeneousGroup.haarMeasure G).restrict D).restrict K) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact (Measure.restrict_apply_le D K).trans_lt hK.measure_lt_top

private lemma integrable_lp_component_mul_compact {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {D : Set G} {f : G → ℝ} (hf : MemLp f p ((HomogeneousGroup.haarMeasure G).restrict D))
    {ψ : G → ℝ} (hcont : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Integrable (fun x ↦ f x * ψ x) ((HomogeneousGroup.haarMeasure G).restrict D) := by
  let μD := (HomogeneousGroup.haarMeasure G).restrict D
  let K := tsupport ψ
  have hK_comp : IsCompact K := hsupp
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  have instFinK : IsFiniteMeasure (μD.restrict K) := isFiniteMeasure_restrict_compact hK_comp
  have hf_intOn : IntegrableOn f K μD := (hf.restrict K).integrable hp.out
  obtain ⟨C, _, hC⟩ := exists_bound_tsupport hcont hsupp
  have hprod_intOn : IntegrableOn (fun x ↦ f x * ψ x) K μD := by
    refine (hf_intOn.norm.const_mul C).mono'
      (hf.aestronglyMeasurable.restrict.mul hcont.aestronglyMeasurable.restrict) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg (f x))
  rw [← integrableOn_univ]
  have huniv : (Set.univ : Set G) = K ∪ Kᶜ := (union_compl_self K).symm
  rw [huniv]
  refine hprod_intOn.union ?_
  refine (integrableOn_zero (μ := μD) (s := Kᶜ)).congr_fun (fun x hx ↦ ?_) hK_meas.compl
  simp [image_eq_zero_of_notMem_tsupport hx]

private lemma integral_norm_restrict_le_norm_lp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {D K : Set G} (hK : IsCompact K) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ f : Lp ℝ p ((HomogeneousGroup.haarMeasure G).restrict D),
      ∫ x in K, ‖f x‖ ∂((HomogeneousGroup.haarMeasure G).restrict D) ≤ C_K * ‖f‖ := by
  let μD := (HomogeneousGroup.haarMeasure G).restrict D
  have instFinK : IsFiniteMeasure (μD.restrict K) := isFiniteMeasure_restrict_compact hK
  have hfin_meas : μD.restrict K Set.univ ≠ ⊤ := measure_ne_top _ _
  have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
    by_cases htop : p = ⊤
    · simp [htop]
    · have hp1 : 1 ≤ p.toReal := ENNReal.toReal_mono htop hp.out
      have hdiv : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
  refine ⟨(μD.restrict K Set.univ).toReal ^ (1 - 1 / p.toReal), by positivity, fun f ↦ ?_⟩
  have hfK : MemLp f p (μD.restrict K) := (Lp.memLp f).restrict K
  have h_enn : ENNReal.ofReal (∫ x in K, ‖f x‖ ∂μD) ≤
      eLpNorm f p (μD.restrict K) * (μD.restrict K Set.univ) ^ (1 - 1 / p.toReal) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm (hfK.integrable hp.out),
      ← eLpNorm_one_eq_lintegral_eNorm hfK.aestronglyMeasurable]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μD.restrict K) hp.out
      hfK.aestronglyMeasurable).trans_eq ?_
    simp
  have hfin_rhs : eLpNorm f p (μD.restrict K) *
      (μD.restrict K Set.univ) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hfK.eLpNorm_lt_top.ne (ENNReal.rpow_ne_top_of_nonneg hexp_nn hfin_meas)
  have hreal := ENNReal.toReal_mono hfin_rhs h_enn
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, mul_comm] at hreal
  have h3 : ENNReal.toReal (eLpNorm f p (μD.restrict K)) ≤ ‖f‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  exact hreal.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

private lemma integral_lp_component_mul_compact_le {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (D : Set G) {ψ : G → ℝ} (hcont : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : Lp ℝ p ((HomogeneousGroup.haarMeasure G).restrict D),
      ‖∫ x in D, f x * ψ x ∂HomogeneousGroup.haarMeasure G‖ ≤ M * ‖f‖ := by
  let μD := (HomogeneousGroup.haarMeasure G).restrict D
  let K := tsupport ψ
  have hK_comp : IsCompact K := hsupp
  have instFinK : IsFiniteMeasure (μD.restrict K) := isFiniteMeasure_restrict_compact hK_comp
  obtain ⟨C, hC0, hC⟩ := exists_bound_tsupport hcont hsupp
  obtain ⟨C_K, hCK0, hCK⟩ := integral_norm_restrict_le_norm_lp (D := D) (p := p) hK_comp
  refine ⟨C * C_K, mul_nonneg hC0 hCK0, fun f ↦ ?_⟩
  have h_eq_K : ∫ x, f x * ψ x ∂μD = ∫ x in K, f x * ψ x ∂μD := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hfK : MemLp f p (μD.restrict K) := (Lp.memLp f).restrict K
  have h1 : ‖∫ x in K, f x * ψ x ∂μD‖ ≤ C * ∫ x in K, ‖f x‖ ∂μD := by
    calc ‖∫ x in K, f x * ψ x ∂μD‖
      _ ≤ ∫ x in K, ‖f x * ψ x‖ ∂μD := norm_integral_le_integral_norm _
      _ ≤ ∫ x in K, C * ‖f x‖ ∂μD := by
          refine setIntegral_mono_ae
            ((integrable_lp_component_mul_compact (Lp.memLp f) hcont hsupp).norm.integrableOn)
            ((hfK.integrable hp.out).norm.const_mul C) ?_
          filter_upwards with x
          rw [norm_mul, Real.norm_eq_abs, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg (f x))
      _ = C * ∫ x in K, ‖f x‖ ∂μD := integral_const_mul C _
  rw [h_eq_K]
  calc ‖∫ x in K, f x * ψ x ∂μD‖
    _ ≤ C * ∫ x in K, ‖f x‖ ∂μD := h1
    _ ≤ C * (C_K * ‖f‖) := mul_le_mul_of_nonneg_left (hCK f) hC0
    _ = (C * C_K) * ‖f‖ := by ring

end CompactPairingHelpers

section FollandSteinSobolev

/-- Horizontal 1-jet fiber `ℝ × EuclideanSpace ℝ (Fin (horDim G))` carrying function value and
horizontal gradient vector on a stratified Carnot group `G`. -/
abbrev HorJet (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] : Type :=
  ℝ × EuclideanSpace ℝ (Fin (horDim G))

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- `g : G → EuclideanSpace ℝ (Fin (horDim G))` is a **weak horizontal gradient** of `u : G → ℝ`
on `D ⊆ G` if `∫ x in D, (u x * horDeriv k φ x + g x k * φ x) ∂μ = 0` for all
`φ ∈ C_c^∞(D)` and all horizontal directions `k : Fin (horDim G)`. -/
def IsWeakHorGrad (D : Set G) (u : G → ℝ)
    (g : G → EuclideanSpace ℝ (Fin (horDim G))) : Prop :=
  ∀ φ : G → ℝ, IsSmoothCompactSupport D φ → ∀ k : Fin (horDim G),
    ∫ x in D, (u x * horDeriv k φ x + g x k * φ x) ∂HomogeneousGroup.haarMeasure G = 0

/-- Definitional unfolding of `PaperLib.CarnotGroup.IsWeakHorGrad`. -/
theorem isWeakHorGrad_def (D : Set G) (u : G → ℝ)
    (g : G → EuclideanSpace ℝ (Fin (horDim G))) :
    IsWeakHorGrad D u g =
      ∀ φ : G → ℝ, IsSmoothCompactSupport D φ → ∀ k : Fin (horDim G),
        ∫ x in D, (u x * horDeriv k φ x + g x k * φ x) ∂HomogeneousGroup.haarMeasure G = 0 := by rfl

private lemma memLp_fst_horJet {D : Set G} {p : ℝ≥0∞}
    (w : Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D)) :
    MemLp (fun x ↦ (w x).1) p ((HomogeneousGroup.haarMeasure G).restrict D) :=
  (Lp.memLp w).of_le_mul (c := 1)
    (continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)) <|
    Eventually.of_forall fun x ↦ by
      rw [one_mul]; exact norm_fst_le (w x)

private lemma memLp_snd_coord_horJet {D : Set G} {p : ℝ≥0∞}
    (w : Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D)) (k : Fin (horDim G)) :
    MemLp (fun x ↦ (w x).2 k) p ((HomogeneousGroup.haarMeasure G).restrict D) :=
  (Lp.memLp w).of_le_mul (c := 1)
    (((PiLp.continuous_apply 2 _ k).comp continuous_snd).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable w)) <|
    Eventually.of_forall fun x ↦ by
      rw [one_mul]
      exact (PiLp.norm_apply_le (w x).2 k).trans (norm_snd_le (w x))

private noncomputable def fstHorJetCLM (D : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D) →L[ℝ]
      Lp ℝ p ((HomogeneousGroup.haarMeasure G).restrict D) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memLp_fst_horJet w).toLp (fun x ↦ (w x).1)
      map_add' := fun w₁ w₂ ↦ by
        ext1
        filter_upwards [(memLp_fst_horJet (w₁ + w₂)).coeFn_toLp,
          (memLp_fst_horJet w₁).coeFn_toLp, (memLp_fst_horJet w₂).coeFn_toLp,
          Lp.coeFn_add w₁ w₂, Lp.coeFn_add ((memLp_fst_horJet w₁).toLp _)
            ((memLp_fst_horJet w₂).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, Prod.fst_add, h2, h3]
      map_smul' := fun c w ↦ by
        ext1
        filter_upwards [(memLp_fst_horJet (c • w)).coeFn_toLp,
          (memLp_fst_horJet w).coeFn_toLp, Lp.coeFn_smul c w,
          Lp.coeFn_smul c ((memLp_fst_horJet w).toLp _)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, h4, Pi.smul_apply, Pi.smul_apply, Prod.smul_fst, h2] }
    1 fun w ↦ by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(memLp_fst_horJet w).coeFn_toLp] with x hx
      change ‖((memLp_fst_horJet w).toLp _ x)‖ ≤ ‖w x‖
      rw [hx]; exact norm_fst_le (w x)

private noncomputable def sndCoordHorJetCLM (D : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : Fin (horDim G)) :
    Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D) →L[ℝ]
      Lp ℝ p ((HomogeneousGroup.haarMeasure G).restrict D) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memLp_snd_coord_horJet w k).toLp (fun x ↦ (w x).2 k)
      map_add' := fun w₁ w₂ ↦ by
        ext1
        filter_upwards [(memLp_snd_coord_horJet (w₁ + w₂) k).coeFn_toLp,
          (memLp_snd_coord_horJet w₁ k).coeFn_toLp, (memLp_snd_coord_horJet w₂ k).coeFn_toLp,
          Lp.coeFn_add w₁ w₂, Lp.coeFn_add ((memLp_snd_coord_horJet w₁ k).toLp _)
            ((memLp_snd_coord_horJet w₂ k).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, Prod.snd_add, PiLp.add_apply, h2, h3]
      map_smul' := fun c w ↦ by
        ext1
        filter_upwards [(memLp_snd_coord_horJet (c • w) k).coeFn_toLp,
          (memLp_snd_coord_horJet w k).coeFn_toLp, Lp.coeFn_smul c w,
          Lp.coeFn_smul c ((memLp_snd_coord_horJet w k).toLp _)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, h4, Pi.smul_apply, Pi.smul_apply, Prod.smul_snd,
          PiLp.smul_apply, h2] }
    1 fun w ↦ by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(memLp_snd_coord_horJet w k).coeFn_toLp] with x hx
      change ‖((memLp_snd_coord_horJet w k).toLp _ x)‖ ≤ ‖w x‖
      rw [hx]; exact (PiLp.norm_apply_le (w x).2 k).trans (norm_snd_le (w x))


/-- Continuous linear weak horizontal derivative pairing
`w ↦ ∫ x in D, ((w x).1 * horDeriv k φ x + (w x).2 k * φ x) ∂μ` on `Lp (HorJet G) p (μ.restrict D)`
for `1 ≤ p` and `φ ∈ C_c^∞(D)`. -/
noncomputable def weakHorPairingCLM (D : Set G) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]
    {φ : G → ℝ} (hφ : IsSmoothCompactSupport D φ) (k : Fin (horDim G)) :
    Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D) →L[ℝ] ℝ :=
  let μD := (HomogeneousGroup.haarMeasure G).restrict D
  let hφ_c1 := hφ.isC1CompactSupport
  let hφ_supp := (isC1CompactSupport_iff.mp hφ_c1).2.1
  let hd_c1 := hasCompactSupport_horDeriv k hφ_c1
  let L₁ : Lp ℝ p μD →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∫ x in D, u x * horDeriv k φ x ∂HomogeneousGroup.haarMeasure G
      map_add' := fun u₁ u₂ ↦ by
        have hint₁ := integrable_lp_component_mul_compact (Lp.memLp u₁) hd_c1.1 hd_c1.2.1
        have hint₂ := integrable_lp_component_mul_compact (Lp.memLp u₂) hd_c1.1 hd_c1.2.1
        rw [← integral_add hint₁ hint₂]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u₁ u₂] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with x hx
        simp [hx, smul_eq_mul, mul_assoc] }
  let L₂ : Lp ℝ p μD →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ x in D, g x * φ x ∂HomogeneousGroup.haarMeasure G
      map_add' := fun g₁ g₂ ↦ by
        have hint₁ := integrable_lp_component_mul_compact (Lp.memLp g₁) hφ_c1.continuous hφ_supp
        have hint₂ := integrable_lp_component_mul_compact (Lp.memLp g₂) hφ_c1.continuous hφ_supp
        rw [← integral_add hint₁ hint₂]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with x hx
        simp [hx, smul_eq_mul, mul_assoc] }
  let hbound₁ := integral_lp_component_mul_compact_le (p := p) D hd_c1.1 hd_c1.2.1
  let hbound₂ := integral_lp_component_mul_compact_le (p := p) D hφ_c1.continuous hφ_supp
  ((L₁.mkContinuous (Classical.choose hbound₁) (Classical.choose_spec hbound₁).2).comp
      (fstHorJetCLM D p)) +
    ((L₂.mkContinuous (Classical.choose hbound₂) (Classical.choose_spec hbound₂).2).comp
      (sndCoordHorJetCLM D p k))

/-- Evaluation formula for `PaperLib.CarnotGroup.weakHorPairingCLM`. -/
@[simp]
theorem weakHorPairingCLM_apply (D : Set G) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]
    {φ : G → ℝ} (hφ : IsSmoothCompactSupport D φ) (k : Fin (horDim G))
    (w : Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D)) :
    weakHorPairingCLM D p hφ k w =
      ∫ x in D, ((w x).1 * horDeriv k φ x + (w x).2 k * φ x) ∂HomogeneousGroup.haarMeasure G := by
  have hφ_c1 := hφ.isC1CompactSupport
  have hφ_supp := (isC1CompactSupport_iff.mp hφ_c1).2.1
  have hd_c1 := hasCompactSupport_horDeriv k hφ_c1
  have hint₁ := integrable_lp_component_mul_compact (memLp_fst_horJet w) hd_c1.1 hd_c1.2.1
  have hint₂ :=
    integrable_lp_component_mul_compact (memLp_snd_coord_horJet w k) hφ_c1.continuous hφ_supp
  have heq₁ : ∫ x in D, (fstHorJetCLM D p w x) * horDeriv k φ x
      ∂HomogeneousGroup.haarMeasure G =
      ∫ x in D, (w x).1 * horDeriv k φ x ∂HomogeneousGroup.haarMeasure G := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_fst_horJet w).coeFn_toLp] with x hx
    change ((memLp_fst_horJet w).toLp _ x) * horDeriv k φ x = (w x).1 * horDeriv k φ x
    rw [hx]
  have heq₂ : ∫ x in D, (sndCoordHorJetCLM D p k w x) * φ x
      ∂HomogeneousGroup.haarMeasure G =
      ∫ x in D, (w x).2 k * φ x ∂HomogeneousGroup.haarMeasure G := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_snd_coord_horJet w k).coeFn_toLp] with x hx
    change ((memLp_snd_coord_horJet w k).toLp _ x) * φ x = (w x).2 k * φ x
    rw [hx]
  have hunfold : weakHorPairingCLM D p hφ k w =
      (∫ x in D, (fstHorJetCLM D p w x) * horDeriv k φ x ∂HomogeneousGroup.haarMeasure G) +
      (∫ x in D, (sndCoordHorJetCLM D p k w x) * φ x ∂HomogeneousGroup.haarMeasure G) := by
    simp only [weakHorPairingCLM, add_apply, ContinuousLinearMap.comp_apply,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hunfold, heq₁, heq₂, ← integral_add hint₁ hint₂]

/-- The **Folland–Stein horizontal Sobolev space** `S^{1,p}(D)` realized as the closed
`ℝ`-submodule of weak horizontal 1-jets `w = (u, g) ∈ Lp (HorJet G) p (μ.restrict D)`. -/
noncomputable def FollandSteinSobolev (D : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D)) :=
  ⨅ (φ : {φ : G → ℝ // IsSmoothCompactSupport D φ}) (k : Fin (horDim G)),
    LinearMap.ker (weakHorPairingCLM D p φ.2 k).toLinearMap

/-- Membership characterization for `PaperLib.CarnotGroup.FollandSteinSobolev`. -/
@[simp]
theorem mem_follandSteinSobolev_iff {D : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D)} :
    w ∈ FollandSteinSobolev D p ↔ IsWeakHorGrad D (fun x ↦ (w x).1) (fun x ↦ (w x).2) := by
  simp only [FollandSteinSobolev, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, weakHorPairingCLM_apply, isWeakHorGrad_def, Subtype.forall]

/-- `PaperLib.CarnotGroup.FollandSteinSobolev D p` is a closed subspace of
`Lp (HorJet G) p (μ.restrict D)`
(and hence a complete Banach space for `1 ≤ p`). -/
theorem isClosed_follandSteinSobolev (D : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (FollandSteinSobolev D p :
      Set (Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D))) := by
  rw [FollandSteinSobolev, Submodule.coe_iInf]
  refine isClosed_iInter fun φ ↦ ?_
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun k ↦ (weakHorPairingCLM D p φ.2 k).isClosed_ker

/-- The **horizontal Dirichlet functional** `𝒥_p(w) = (∫ x in D, ‖(w x).2‖ ^ p ∂μ) ^ (1 / p)`
on horizontal 1-jets `w : G → HorJet G`. -/
noncomputable def dirichletFunctional (D : Set G) (p : ℝ) (w : G → HorJet G) : ℝ :=
  (∫ x in D, ‖(w x).2‖ ^ p ∂HomogeneousGroup.haarMeasure G) ^ (1 / p)

/-- Definitional unfolding of `PaperLib.CarnotGroup.dirichletFunctional`. -/
theorem dirichletFunctional_def (D : Set G) (p : ℝ) (w : G → HorJet G) :
    dirichletFunctional D p w =
      (∫ x in D, ‖(w x).2‖ ^ p ∂HomogeneousGroup.haarMeasure G) ^ (1 / p) := by rfl

/-- Nonnegativity of `PaperLib.CarnotGroup.dirichletFunctional`. -/
theorem dirichletFunctional_nonneg (D : Set G) (p : ℝ) (w : G → HorJet G) :
    0 ≤ dirichletFunctional D p w :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _

/-- Value of `PaperLib.CarnotGroup.dirichletFunctional` on `0` (`0 < p`). -/
@[simp]
theorem dirichletFunctional_zero (D : Set G) {p : ℝ} (hp : 0 < p) :
    dirichletFunctional D p 0 = 0 := by
  simp [dirichletFunctional_def, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- The **horizontal Dirichlet functional** `𝒥_p(u) = (∫ x in D, ‖horGrad u x‖ ^ p ∂μ) ^ (1 / p)`
for functions `u : G → ℝ`. -/
noncomputable def dirichletFunctionalFn (D : Set G) (p : ℝ) (u : G → ℝ) : ℝ :=
  (∫ x in D, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G) ^ (1 / p)

/-- Definitional unfolding of `PaperLib.CarnotGroup.dirichletFunctionalFn`. -/
theorem dirichletFunctionalFn_def (D : Set G) (p : ℝ) (u : G → ℝ) :
    dirichletFunctionalFn D p u =
      (∫ x in D, ‖horGrad u x‖ ^ p ∂HomogeneousGroup.haarMeasure G) ^ (1 / p) := by rfl

/-- Nonnegativity of `PaperLib.CarnotGroup.dirichletFunctionalFn`. -/
theorem dirichletFunctionalFn_nonneg (D : Set G) (p : ℝ) (u : G → ℝ) :
    0 ≤ dirichletFunctionalFn D p u :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _

/-- Value of `PaperLib.CarnotGroup.dirichletFunctionalFn` on `0` (`0 < p`). -/
@[simp]
theorem dirichletFunctionalFn_zero (D : Set G) {p : ℝ} (hp : 0 < p) :
    dirichletFunctionalFn D p 0 = 0 := by
  have hgrad : horGrad (0 : G → ℝ) = 0 := by
    ext x k
    simp [horGrad_apply, horDeriv_def]
  rw [dirichletFunctionalFn_def, hgrad]
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Every `φ ∈ C_c^1(D)` has horizontal 1-jet `x ↦ (φ x, horGrad φ x)` in
`MemLp _ p (μ.restrict D)`. -/
theorem memLp_horJet_of_isC1CompactSupport {D : Set G} {φ : G → ℝ}
    (hφ : IsC1CompactSupport D φ) (p : ℝ≥0∞) :
    MemLp (fun x ↦ (φ x, horGrad φ x) : G → HorJet G) p
      ((HomogeneousGroup.haarMeasure G).restrict D) := by
  have hφ_raw := isC1CompactSupport_iff.mp hφ
  have hgrad_cont : Continuous (horGrad φ) := by
    have hpi : Continuous (fun a k ↦ (horGrad φ a).ofLp k) :=
      continuous_pi fun k ↦ by
        simpa only [horGrad_apply] using continuous_horDeriv_of_contDiff_one k hφ_raw.1
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (horDim G) ↦ ℝ)).symm.continuous).comp hpi
  have hcont : Continuous (fun x ↦ (φ x, horGrad φ x) : G → HorJet G) :=
    hφ.continuous.prodMk hgrad_cont
  have hsupp : HasCompactSupport (fun x ↦ (φ x, horGrad φ x) : G → HorJet G) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_raw.2.1 fun x hx ↦ ?_
    by_contra hmem
    simp only [Function.mem_support, ne_eq, Prod.mk_eq_zero] at hx
    refine hx ⟨image_eq_zero_of_notMem_tsupport hmem, ?_⟩
    ext k
    simpa only [horGrad_apply, WithLp.ofLp_zero, Pi.zero_apply] using
      horDeriv_eq_zero_of_notMem_tsupport k hmem
  exact (hcont.memLp_of_hasCompactSupport hsupp).restrict D

/-- Canonical jet embedding `ι_{1,p}(φ) = (φ|_D, horGrad φ|_D)` of `φ ∈ C_c^1(D)` into
`PaperLib.CarnotGroup.FollandSteinSobolev D p` on any open set `D ⊆ G`. -/
noncomputable def toHorJetLp (D : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hD : IsOpen D) {φ : G → ℝ} (hφ : IsC1CompactSupport D φ) :
    FollandSteinSobolev D p := by
  refine ⟨(memLp_horJet_of_isC1CompactSupport hφ p).toLp _, ?_⟩
  rw [mem_follandSteinSobolev_iff]
  intro ψ hψ k
  have hφ_coords : IsC1OnCoords D φ :=
    isC1OnCoords_iff.mpr (isC1CompactSupport_iff.mp hφ).1.contDiffOn
  have heq : ∫ x in D, (((memLp_horJet_of_isC1CompactSupport hφ p).toLp _ x).1 * horDeriv k ψ x +
      ((memLp_horJet_of_isC1CompactSupport hφ p).toLp _ x).2 k * ψ x)
      ∂HomogeneousGroup.haarMeasure G =
      ∫ x in D, (φ x * horDeriv k ψ x + horDeriv k φ x * ψ x)
      ∂HomogeneousGroup.haarMeasure G := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_horJet_of_isC1CompactSupport hφ p).coeFn_toLp] with x hx
    simp [hx, horGrad_apply]
  have hint₁ : IntegrableOn (fun x ↦ φ x * horDeriv k ψ x) D (HomogeneousGroup.haarMeasure G) := by
    have hdψ := hasCompactSupport_horDeriv k hψ.isC1CompactSupport
    exact ((hφ.continuous.mul hdψ.1).integrable_of_hasCompactSupport
      (hdψ.2.1.mul_left)).integrableOn
  have hint₂ : IntegrableOn (fun x ↦ horDeriv k φ x * ψ x) D (HomogeneousGroup.haarMeasure G) := by
    have hdφ := hasCompactSupport_horDeriv k hφ
    exact ((hdφ.1.mul hψ.continuous).integrable_of_hasCompactSupport
      (hdφ.2.1.mul_right)).integrableOn
  rw [heq, integral_add hint₁ hint₂,
    setIntegral_mul_horDeriv_eq_neg k hD hφ_coords hψ.isC1CompactSupport, neg_add_cancel]

/-- The **homogeneous Dirichlet Folland–Stein Sobolev space** `\mathring{S}^{1,p}(D)` defined as
the norm closure in `Lp (HorJet G) p (μ.restrict D)` of the canonical horizontal 1-jets of
`C_c^1(D)` functions. -/
noncomputable def FollandSteinSobolevZero (D : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hD : IsOpen D) :
    Submodule ℝ (Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D)) :=
  (Submodule.span ℝ
    (Set.range fun φ : {φ : G → ℝ // IsC1CompactSupport D φ} ↦
      (toHorJetLp D p hD φ.2 :
        Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D)))).topologicalClosure

/-- Every `φ ∈ C_c^1(D)` has its horizontal 1-jet in
`PaperLib.CarnotGroup.FollandSteinSobolevZero`. -/
theorem toHorJetLp_mem_follandSteinSobolevZero (D : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hD : IsOpen D) {φ : G → ℝ} (hφ : IsC1CompactSupport D φ) :
    (toHorJetLp D p hD hφ :
      Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D)) ∈
      FollandSteinSobolevZero D p hD :=
  (Submodule.span ℝ _).le_topologicalClosure (Submodule.subset_span ⟨⟨φ, hφ⟩, rfl⟩)

/-- Inclusion `\mathring{S}^{1,p}(D) ≤ S^{1,p}(D)` on any open set `D ⊆ G`. -/
theorem follandSteinSobolevZero_le_follandSteinSobolev (D : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hD : IsOpen D) :
    FollandSteinSobolevZero D p hD ≤ FollandSteinSobolev D p :=
  Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (by rintro _ ⟨⟨φ, hφ⟩, rfl⟩; exact (toHorJetLp D p hD hφ).2))
    (isClosed_follandSteinSobolev D p)

private lemma span_toHorJetLp_eq_range {D : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hD : IsOpen D) :
    (Submodule.span ℝ
      (Set.range fun φ : {φ : G → ℝ // IsC1CompactSupport D φ} ↦
        (toHorJetLp D p hD φ.2 :
          Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D))) :
      Set (Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D))) =
      Set.range fun φ : {φ : G → ℝ // IsC1CompactSupport D φ} ↦
        (toHorJetLp D p hD φ.2 :
          Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D)) := by
  ext w
  refine ⟨fun hw ↦ ?_, fun hw ↦ Submodule.subset_span hw⟩
  induction hw using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨⟨0, isC1CompactSupport_zero D⟩, ?_⟩
    ext1
    filter_upwards [(memLp_horJet_of_isC1CompactSupport (isC1CompactSupport_zero D) p).coeFn_toLp,
      Lp.coeFn_zero (HorJet G) p _] with x hx1 hx2
    change ((memLp_horJet_of_isC1CompactSupport (isC1CompactSupport_zero D) p).toLp _ x) =
      (0 : Lp (HorJet G) p ((HomogeneousGroup.haarMeasure G).restrict D)) x
    rw [hx1, hx2, Pi.zero_apply]
    ext
    · rfl
    · simp [horDeriv_def]
  | add x y _ _ ihx ihy =>
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := ihx
    obtain ⟨⟨ψ, hψ⟩, rfl⟩ := ihy
    refine ⟨⟨fun z ↦ φ z + ψ z, hφ.add hψ⟩, ?_⟩
    ext1
    filter_upwards [(memLp_horJet_of_isC1CompactSupport (hφ.add hψ) p).coeFn_toLp,
      (memLp_horJet_of_isC1CompactSupport hφ p).coeFn_toLp,
      (memLp_horJet_of_isC1CompactSupport hψ p).coeFn_toLp,
      Lp.coeFn_add ((memLp_horJet_of_isC1CompactSupport hφ p).toLp _)
        ((memLp_horJet_of_isC1CompactSupport hψ p).toLp _)] with z h1 h2 h3 h4
    change (memLp_horJet_of_isC1CompactSupport (hφ.add hψ) p).toLp _ z =
      ((memLp_horJet_of_isC1CompactSupport hφ p).toLp _ +
        (memLp_horJet_of_isC1CompactSupport hψ p).toLp _) z
    rw [h1, h4, Pi.add_apply, h2, h3, Prod.mk_add_mk]
    ext
    · rfl
    · simp [horDeriv_add _ (differentiableAt_horFlow_zero _
        ((isC1CompactSupport_iff.mp hφ).1.differentiable one_ne_zero _))
        (differentiableAt_horFlow_zero _
        ((isC1CompactSupport_iff.mp hψ).1.differentiable one_ne_zero _))]
  | smul c x _ ihx =>
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := ihx
    refine ⟨⟨fun z ↦ c * φ z, hφ.smul c⟩, ?_⟩
    ext1
    filter_upwards [(memLp_horJet_of_isC1CompactSupport (hφ.smul c) p).coeFn_toLp,
      (memLp_horJet_of_isC1CompactSupport hφ p).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_horJet_of_isC1CompactSupport hφ p).toLp _)] with z h1 h2 h3
    change (memLp_horJet_of_isC1CompactSupport (hφ.smul c) p).toLp _ z =
      (c • (memLp_horJet_of_isC1CompactSupport hφ p).toLp _) z
    rw [h1, h3, Pi.smul_apply, h2, Prod.smul_mk, smul_eq_mul]
    ext
    · rfl
    · simp [horDeriv_def]

omit [Group G] [MetricSpace G] [IsTopologicalGroup G] [BorelSpace G] [CarnotGroup G] in
private lemma integral_rpow_norm_eq_norm_rpow {E : Type*} [NormedAddCommGroup E]
    {μ : Measure G} {p : ℝ} (hp : 1 ≤ p) (f : Lp E (ENNReal.ofReal p) μ) :
    ∫ x, ‖f x‖ ^ p ∂μ = ‖f‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have h_eLp := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (f := f)
    hp_ne0 ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable f)
  rw [ENNReal.toReal_ofReal hp0.le] at h_eLp
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ :=
    lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hint : Integrable (fun x ↦ ‖f x‖ ^ p) μ := by
    have hlt_top : eLpNorm f (ENNReal.ofReal p) μ < ⊤ := (Lp.memLp f).eLpNorm_lt_top
    rw [h_eLp] at hlt_top
    have hlt : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ < ⊤ := by
      have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le hlt_top.ne
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
      exact hpow.trans_eq' hlint
    exact ⟨Continuous.comp_aestronglyMeasurable Real.continuous_rpow_const
      (Lp.aestronglyMeasurable f).norm,
      by
        rw [hasFiniteIntegral_iff_norm]
        refine hlt.trans_eq' (lintegral_congr fun x ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]⟩
  have hI_nn : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [Lp.norm_def, h_eLp, hlint,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) p),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hI_nn,
    ← Real.rpow_mul hI_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]

private lemma continuous_integral_fst_rpow {D : Set G} {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    Continuous (fun w :
      Lp (HorJet G) (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict D) ↦
      ∫ x in D, |(w x).1| ^ p ∂HomogeneousGroup.haarMeasure G) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have heq : (fun w :
      Lp (HorJet G) (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict D) ↦
      ∫ x in D, |(w x).1| ^ p ∂HomogeneousGroup.haarMeasure G) =
      fun w ↦ ‖fstHorJetCLM D (ENNReal.ofReal p) w‖ ^ p := by
    ext w
    rw [← integral_rpow_norm_eq_norm_rpow hp (fstHorJetCLM D (ENNReal.ofReal p) w)]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_fst_horJet w).coeFn_toLp] with x hx
    change |(w x).1| ^ p = ‖(memLp_fst_horJet w).toLp _ x‖ ^ p
    rw [hx, Real.norm_eq_abs]
  rw [heq]
  exact (continuous_norm.comp (fstHorJetCLM D (ENNReal.ofReal p)).continuous).rpow_const
    fun _ ↦ Or.inr hp0.le

private lemma continuous_integral_snd_rpow {D : Set G} {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    Continuous (fun w :
      Lp (HorJet G) (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict D) ↦
      ∫ x in D, ‖(w x).2‖ ^ p ∂HomogeneousGroup.haarMeasure G) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let μD := (HomogeneousGroup.haarMeasure G).restrict D
  have hmem_snd : ∀ w : Lp (HorJet G) (ENNReal.ofReal p) μD,
      MemLp (fun x ↦ (w x).2) (ENNReal.ofReal p) μD := fun w ↦
    (Lp.memLp w).of_le_mul (c := 1)
      (continuous_snd.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)) <|
      Eventually.of_forall fun x ↦ by rw [one_mul]; exact norm_snd_le (w x)
  let P : Lp (HorJet G) (ENNReal.ofReal p) μD →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin (horDim G))) (ENNReal.ofReal p) μD :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ (hmem_snd w).toLp (fun x ↦ (w x).2)
        map_add' := fun w₁ w₂ ↦ by
          ext1
          filter_upwards [(hmem_snd (w₁ + w₂)).coeFn_toLp, (hmem_snd w₁).coeFn_toLp,
            (hmem_snd w₂).coeFn_toLp, Lp.coeFn_add w₁ w₂,
            Lp.coeFn_add ((hmem_snd w₁).toLp _) ((hmem_snd w₂).toLp _)] with x h1 h2 h3 h4 h5
          rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, Prod.snd_add, h2, h3]
        map_smul' := fun c w ↦ by
          ext1
          filter_upwards [(hmem_snd (c • w)).coeFn_toLp, (hmem_snd w).coeFn_toLp,
            Lp.coeFn_smul c w, Lp.coeFn_smul c ((hmem_snd w).toLp _)] with x h1 h2 h3 h4
          rw [RingHom.id_apply, h1, h3, h4, Pi.smul_apply, Pi.smul_apply, Prod.smul_snd, h2] }
      1 fun w ↦ by
        rw [one_mul]
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [(hmem_snd w).coeFn_toLp] with x hx
        change ‖(hmem_snd w).toLp _ x‖ ≤ ‖w x‖
        rw [hx]; exact norm_snd_le (w x)
  have heq : (fun w : Lp (HorJet G) (ENNReal.ofReal p) μD ↦
      ∫ x in D, ‖(w x).2‖ ^ p ∂HomogeneousGroup.haarMeasure G) =
      fun w ↦ ‖P w‖ ^ p := by
    ext w
    rw [← integral_rpow_norm_eq_norm_rpow hp (P w)]
    refine integral_congr_ae ?_
    filter_upwards [(hmem_snd w).coeFn_toLp] with x hx
    simp [P, hx]
  rw [heq]
  exact (continuous_norm.comp P.continuous).rpow_const fun _ ↦ Or.inr hp0.le

/-- **Horizontal $L^p$ Poincaré inequality on `\mathring{S}^{1,p}(D)`** with constant
`1 / horRadius D ^ p` valid for all `1 ≤ p` on any nonempty bounded open domain `D ⊆ G`. -/
theorem poincare_inv_horRadius_follandSteinSobolevZero {D : Set G} (hopen : IsOpen D)
    (hne : D.Nonempty) (hbdd : IsBounded D) {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {w : Lp (HorJet G) (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict D)}
    (hw : w ∈ FollandSteinSobolevZero D (ENNReal.ofReal p) hopen) :
    (1 / horRadius D ^ p) * ∫ x in D, |(w x).1| ^ p ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x in D, ‖(w x).2‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
  have hclosed : IsClosed
      {z : Lp (HorJet G) (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict D) |
        (1 / horRadius D ^ p) * ∫ x in D, |(z x).1| ^ p ∂HomogeneousGroup.haarMeasure G ≤
          ∫ x in D, ‖(z x).2‖ ^ p ∂HomogeneousGroup.haarMeasure G} :=
    isClosed_le (continuous_const.mul (continuous_integral_fst_rpow (D := D) hp))
      (continuous_integral_snd_rpow (D := D) hp)
  have hsub : (FollandSteinSobolevZero D (ENNReal.ofReal p) hopen :
      Set (Lp (HorJet G) (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict D))) ⊆
      {z | (1 / horRadius D ^ p) * ∫ x in D, |(z x).1| ^ p ∂HomogeneousGroup.haarMeasure G ≤
        ∫ x in D, ‖(z x).2‖ ^ p ∂HomogeneousGroup.haarMeasure G} := by
    rw [FollandSteinSobolevZero, Submodule.topologicalClosure_coe]
    refine hclosed.closure_subset_iff.mpr ?_
    rw [span_toHorJetLp_eq_range]
    rintro _ ⟨⟨φ, hφ⟩, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have h_ae := (memLp_horJet_of_isC1CompactSupport hφ (ENNReal.ofReal p)).coeFn_toLp
    have h1 :
        ∫ x in D, |((memLp_horJet_of_isC1CompactSupport hφ (ENNReal.ofReal p)).toLp _ x).1| ^ p
          ∂HomogeneousGroup.haarMeasure G =
        ∫ x in D, |φ x| ^ p ∂HomogeneousGroup.haarMeasure G := by
      refine integral_congr_ae ?_
      filter_upwards [h_ae] with x hx; simp [hx]
    have h2 :
        ∫ x in D, ‖((memLp_horJet_of_isC1CompactSupport hφ (ENNReal.ofReal p)).toLp _ x).2‖ ^ p
          ∂HomogeneousGroup.haarMeasure G =
        ∫ x in D, ‖horGrad φ x‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
      refine integral_congr_ae ?_
      filter_upwards [h_ae] with x hx; simp [hx]
    change (1 / horRadius D ^ p) *
        ∫ x in D, |((memLp_horJet_of_isC1CompactSupport hφ (ENNReal.ofReal p)).toLp _ x).1| ^ p
          ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x in D, ‖((memLp_horJet_of_isC1CompactSupport hφ (ENNReal.ofReal p)).toLp _ x).2‖ ^ p
        ∂HomogeneousGroup.haarMeasure G
    rw [h1, h2]
    exact poincare_inv_horRadius_c1CompactSupport hopen hne hbdd hp hφ
  exact hsub hw

/-- **Ruzhansky–Suragan horizontal $L^p$ Poincaré inequality on `\mathring{S}^{1,p}(D)`**:
for any nonempty bounded open domain `D ⊆ G`, `1 < p`, `p ≠ horDim G`, and every
`w ∈ FollandSteinSobolevZero D (ENNReal.ofReal p) hopen`,
`horPoincareConst (horDim G) p (horRadius D) * ∫ x in D, |(w x).1| ^ p ≤ ∫ x in D, ‖(w x).2‖ ^ p`.
-/
theorem horizontal_poincare_follandSteinSobolevZero {D : Set G} (hopen : IsOpen D)
    (hne : D.Nonempty) (hbdd : IsBounded D) {p : ℝ} (hp : 1 < p) (hne_p : p ≠ (horDim G : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)]
    {w : Lp (HorJet G) (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict D)}
    (hw : w ∈ FollandSteinSobolevZero D (ENNReal.ofReal p) hopen) :
    horPoincareConst (horDim G) p (horRadius D) *
        ∫ x in D, |(w x).1| ^ p ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x in D, ‖(w x).2‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
  have hclosed : IsClosed
      {z : Lp (HorJet G) (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict D) |
        horPoincareConst (horDim G) p (horRadius D) *
            ∫ x in D, |(z x).1| ^ p ∂HomogeneousGroup.haarMeasure G ≤
          ∫ x in D, ‖(z x).2‖ ^ p ∂HomogeneousGroup.haarMeasure G} :=
    isClosed_le (continuous_const.mul (continuous_integral_fst_rpow (D := D) hp.le))
      (continuous_integral_snd_rpow (D := D) hp.le)
  have hsub : (FollandSteinSobolevZero D (ENNReal.ofReal p) hopen :
      Set (Lp (HorJet G) (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict D))) ⊆
      {z | horPoincareConst (horDim G) p (horRadius D) *
          ∫ x in D, |(z x).1| ^ p ∂HomogeneousGroup.haarMeasure G ≤
        ∫ x in D, ‖(z x).2‖ ^ p ∂HomogeneousGroup.haarMeasure G} := by
    rw [FollandSteinSobolevZero, Submodule.topologicalClosure_coe]
    refine hclosed.closure_subset_iff.mpr ?_
    rw [span_toHorJetLp_eq_range]
    rintro _ ⟨⟨φ, hφ⟩, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have h_ae := (memLp_horJet_of_isC1CompactSupport hφ (ENNReal.ofReal p)).coeFn_toLp
    have h1 :
        ∫ x in D, |((memLp_horJet_of_isC1CompactSupport hφ (ENNReal.ofReal p)).toLp _ x).1| ^ p
          ∂HomogeneousGroup.haarMeasure G =
        ∫ x in D, |φ x| ^ p ∂HomogeneousGroup.haarMeasure G := by
      refine integral_congr_ae ?_
      filter_upwards [h_ae] with x hx; simp [hx]
    have h2 :
        ∫ x in D, ‖((memLp_horJet_of_isC1CompactSupport hφ (ENNReal.ofReal p)).toLp _ x).2‖ ^ p
          ∂HomogeneousGroup.haarMeasure G =
        ∫ x in D, ‖horGrad φ x‖ ^ p ∂HomogeneousGroup.haarMeasure G := by
      refine integral_congr_ae ?_
      filter_upwards [h_ae] with x hx; simp [hx]
    change horPoincareConst (horDim G) p (horRadius D) *
        ∫ x in D, |((memLp_horJet_of_isC1CompactSupport hφ (ENNReal.ofReal p)).toLp _ x).1| ^ p
          ∂HomogeneousGroup.haarMeasure G ≤
      ∫ x in D, ‖((memLp_horJet_of_isC1CompactSupport hφ (ENNReal.ofReal p)).toLp _ x).2‖ ^ p
        ∂HomogeneousGroup.haarMeasure G
    rw [h1, h2]
    exact horizontal_poincare_c1CompactSupport hopen hne hbdd hp hne_p hφ
  exact hsub hw

end FollandSteinSobolev

end PaperLib.CarnotGroup
