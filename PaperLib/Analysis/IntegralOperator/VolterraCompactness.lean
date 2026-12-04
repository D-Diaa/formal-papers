module

public import PaperLib.Analysis.IntegralOperator.VolterraLpBound
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Compactness and Quasinilpotence of Volterra Integral Operators

This module establishes compactness, trivial spectrum `{0}`, and quasinilpotence for Volterra
integral operators on `L^p[0, ℓ]` (`1 ≤ p ≤ ∞`) whose kernels lie in the intersection
`X₁,₀(ℓ) ∩ X∞,₀(ℓ)` of the closures of continuous kernels in the mixed-norm spaces `X₁(ℓ)` and
`X∞(ℓ)`.

## Main definitions and results

* `ContinuousLinearMap.IsVolterraOperator`: predicate asserting that a bounded endomorphism of a
  normed space is compact with spectrum contained in `{0}`.
* `MeasureTheory.isCompactOperator_volterraKernelOp`: compactness of `volterraKernelOp` on
  `L^p[0, ℓ]` (`1 ≤ p ≤ ∞`) for kernels in `X₁,₀(ℓ) ∩ X∞,₀(ℓ)`.
* `MeasureTheory.spectrum_volterraKernelOp_subset_zero` and
  `MeasureTheory.spectrum_volterraKernelOp_eq_zero`: absence of nonzero spectrum (and equality
  `spectrum ℂ ℛ = {0}` when `0 < ℓ`).
* `MeasureTheory.isVolterraOperator_volterraKernelOp`,
  `MeasureTheory.isQuasinilpotent_volterraKernelOp`,
  `MeasureTheory.isUnit_one_add_volterraKernelOp`, and
  `MeasureTheory.isUnit_one_sub_volterraKernelOp`: Volterra operator property, quasinilpotence,
  and invertibility of `1 ± ℛ`.
* `MeasureTheory.isVolterraOperator_const_one_unitIcc` and
  `MeasureTheory.not_isVolterraOperator_id_euclideanFin2`: positive and negative witnesses.

All results are proved under standard Lean axioms.
-/

open scoped ENNReal Topology

public section

namespace ContinuousLinearMap

/-- A bounded linear operator `T : E →L[𝕜] E` on a normed space is a *Volterra operator* if it is
compact and its spectrum is contained in `{0}`. -/
def IsVolterraOperator {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E →L[𝕜] E) : Prop :=
  IsCompactOperator T ∧ spectrum 𝕜 T ⊆ {0}

theorem isVolterraOperator_def {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : E →L[𝕜] E) :
    T.IsVolterraOperator ↔ IsCompactOperator T ∧ spectrum 𝕜 T ⊆ {0} := Iff.rfl

theorem isVolterraOperator_iff {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : E →L[𝕜] E) :
    T.IsVolterraOperator ↔ IsCompactOperator T ∧ spectrum 𝕜 T ⊆ {0} := Iff.rfl

theorem IsVolterraOperator.isCompactOperator {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {T : E →L[𝕜] E} (hT : T.IsVolterraOperator) :
    IsCompactOperator T := hT.1

theorem IsVolterraOperator.spectrum_subset_zero {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {T : E →L[𝕜] E}
    (hT : T.IsVolterraOperator) : spectrum 𝕜 T ⊆ {0} := hT.2

theorem IsVolterraOperator.isQuasinilpotent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : T.IsVolterraOperator) :
    IsQuasinilpotent T :=
  isQuasinilpotent_iff_spectrum_subset_singleton_zero.mpr hT.spectrum_subset_zero

end ContinuousLinearMap

namespace MeasureTheory

/-! ### Basic Helpers and Continuous Approximation in `X₁,₀` and `X∞,₀` -/

private theorem volterraKernelOp_eq_zero_of_nonpos {ℓ : ℝ} (hℓ : ℓ ≤ 0) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R) :
    volterraKernelOp ℓ p R hR₁ hRinf = 0 := by
  have hvol : volume (Set.Icc 0 ℓ) = 0 := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_of_nonpos (by linarith)
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  rw [Filter.EventuallyEq, ae_iff]; simp [Measure.restrict_eq_zero.mpr hvol]

private theorem measurable_volterraExtend (ℓ : ℝ) (g : C(volterraTriangle ℓ, ℂ)) :
    Measurable (volterraExtend ℓ g) := by
  classical
  have heq : volterraExtend ℓ g =
      fun p : ℝ × ℝ ↦ if hp : p ∈ volterraTriangle ℓ then g ⟨p, hp⟩ else 0 := by
    ext p; by_cases hp : p ∈ volterraTriangle ℓ
    · rw [volterraExtend_of_mem g hp, dite_eq_left_of_eq_true (eq_true hp)]
    · rw [volterraExtend_of_notMem g hp, dite_eq_right_of_eq_false (eq_false hp)]
  rw [heq]
  exact Measurable.dite g.continuous.measurable measurable_const (measurableSet_volterraTriangle ℓ)

private theorem aestronglyMeasurable_indicator_volterraTriangle {ℓ : ℝ} {R : ℝ × ℝ → ℂ}
    (hR : AEStronglyMeasurable R (volume.restrict (volterraTriangle ℓ))) :
    AEStronglyMeasurable ((volterraTriangle ℓ).indicator R) volume := by
  refine ⟨(volterraTriangle ℓ).indicator (hR.mk R),
    (hR.stronglyMeasurable_mk.measurable.indicator
      (measurableSet_volterraTriangle ℓ)).stronglyMeasurable, ?_⟩
  filter_upwards [(ae_restrict_iff' (measurableSet_volterraTriangle ℓ)).mp hR.ae_eq_mk] with p hp
  by_cases hpm : p ∈ volterraTriangle ℓ
  · rw [Set.indicator_of_mem hpm, Set.indicator_of_mem hpm, hp hpm]
  · rw [Set.indicator_of_notMem hpm, Set.indicator_of_notMem hpm]

private theorem integrable_indicator_volterraTriangle {ℓ : ℝ} {R : ℝ × ℝ → ℂ}
    (hR₁ : MemVolterraX1 ℓ R) : Integrable ((volterraTriangle ℓ).indicator R) volume := by
  have hR₁' := (memVolterraX1_iff ℓ R).mp hR₁
  refine ⟨aestronglyMeasurable_indicator_volterraTriangle hR₁'.1, ?_⟩
  change ∫⁻ p, ‖(volterraTriangle ℓ).indicator R p‖ₑ < ⊤
  have hcongr : (fun p ↦ ‖(volterraTriangle ℓ).indicator R p‖ₑ) =
      (volterraTriangle ℓ).indicator (fun p ↦ ‖R p‖ₑ) := by
    ext p; by_cases hp : p ∈ volterraTriangle ℓ <;> simp [hp]
  rw [hcongr, lintegral_indicator (measurableSet_volterraTriangle ℓ)]
  exact lt_of_le_of_lt (lintegral_volterraTriangle_le_volterraX1ENorm hR₁'.1)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR₁'.2)

private theorem exists_approx_continuous_x1 {ℓ : ℝ} {R : ℝ × ℝ → ℂ}
    (hR₁ : MemVolterraX1 ℓ R) (hR₁₀ : VolterraX1.mkOfMem hR₁ ∈ VolterraX1Zero ℓ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : C(volterraTriangle ℓ, ℂ), volterraX1Norm ℓ (R - volterraExtend ℓ g) < δ := by
  have hcl : VolterraX1.mkOfMem hR₁ ∈ closure (Set.range (VolterraX1.ofContinuous ℓ)) := by
    have h0 := hR₁₀; rw [VolterraX1Zero_def] at h0; exact h0
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp hcl δ hδ
  refine ⟨g, ?_⟩
  rw [dist_eq_norm, VolterraX1.norm_def] at hg
  have hae : ((VolterraX1.mkOfMem hR₁ - VolterraX1.ofContinuous ℓ g : VolterraX1 ℓ) :
      ℝ × ℝ → ℂ) =ᵐ[volume.restrict (volterraTriangle ℓ)] R - volterraExtend ℓ g := by
    filter_upwards [VolterraX1.coeFn_sub (VolterraX1.mkOfMem hR₁) (VolterraX1.ofContinuous ℓ g),
      VolterraX1.coeFn_mkOfMem hR₁, VolterraX1.coeFn_ofContinuous ℓ g] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  rwa [volterraX1Norm_congr_ae hae] at hg

private theorem exists_approx_continuous_xInfty {ℓ : ℝ} {R : ℝ × ℝ → ℂ}
    (hRinf : MemVolterraXInfty ℓ R) (hRinf₀ : VolterraXInfty.mkOfMem hRinf ∈ VolterraXInftyZero ℓ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : C(volterraTriangle ℓ, ℂ), volterraXInftyNorm ℓ (R - volterraExtend ℓ g) < δ := by
  have hcl : VolterraXInfty.mkOfMem hRinf ∈ closure (Set.range (VolterraXInfty.ofContinuous ℓ))
    := by
    have h0 := hRinf₀; rw [VolterraXInftyZero_def] at h0; exact h0
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp hcl δ hδ
  refine ⟨g, ?_⟩
  rw [dist_eq_norm, VolterraXInfty.norm_def] at hg
  have hae : ((VolterraXInfty.mkOfMem hRinf - VolterraXInfty.ofContinuous ℓ g : VolterraXInfty ℓ) :
      ℝ × ℝ → ℂ) =ᵐ[volume.restrict (volterraTriangle ℓ)] R - volterraExtend ℓ g := by
    filter_upwards [VolterraXInfty.coeFn_sub (VolterraXInfty.mkOfMem hRinf)
        (VolterraXInfty.ofContinuous ℓ g),
      VolterraXInfty.coeFn_mkOfMem hRinf, VolterraXInfty.coeFn_ofContinuous ℓ g] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  rwa [volterraXInftyNorm_congr_ae hae] at hg

/-! ### Simultaneous Continuous Approximation in `X₁ ∩ X∞` via Steklov Averaging -/

private noncomputable def steklovVolterra (ℓ : ℝ) (R : ℝ × ℝ → ℂ) (h : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((h ^ 2 : ℝ) : ℂ)⁻¹ *
    ∫ q in Set.Icc 0 h ×ˢ Set.Icc 0 h,
      (volterraTriangle ℓ).indicator R (p.1 - q.1, p.2 + q.2)

private theorem steklovVolterra_flip (ℓ : ℝ) (R : ℝ × ℝ → ℂ) (h : ℝ) (p : ℝ × ℝ) :
    steklovVolterra ℓ R h (volterraFlip ℓ p) = steklovVolterra ℓ (R ∘ volterraFlip ℓ) h p := by
  simp only [steklovVolterra, volterraFlip_apply]; congr 1
  have hpre : Prod.swap ⁻¹' (Set.Icc 0 h ×ˢ Set.Icc 0 h) = Set.Icc 0 h ×ˢ Set.Icc 0 h := by
    ext q; simp [and_comm]
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hswap := (hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
    (fun q : ℝ × ℝ ↦ (volterraTriangle ℓ).indicator R (ℓ - p.2 - q.1, ℓ - p.1 + q.2))
    (Set.Icc 0 h ×ˢ Set.Icc 0 h)).symm
  rw [hpre] at hswap
  refine hswap.trans (setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q _ ↦ ?_)
  have hpt : (ℓ - p.2 - q.swap.1, ℓ - p.1 + q.swap.2) =
      volterraFlip ℓ (p.1 - q.1, p.2 + q.2) := by ext <;> simp [volterraFlip_apply] <;> ring
  rw [hpt]
  by_cases hm : (p.1 - q.1, p.2 + q.2) ∈ volterraTriangle ℓ
  · rw [Set.indicator_of_mem (mem_volterraTriangle_flip.mpr hm), Set.indicator_of_mem hm]; rfl
  · rw [Set.indicator_of_notMem (fun h' ↦ hm (mem_volterraTriangle_flip.mp h')),
      Set.indicator_of_notMem hm]

private noncomputable def shiftBoxEquiv (p : ℝ × ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.subLeft p.1).prodCongr (MeasurableEquiv.addLeft p.2)

private theorem measurePreserving_shiftBoxEquiv (p : ℝ × ℝ) :
    MeasurePreserving (shiftBoxEquiv p) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) p.1).prod
    (measurePreserving_add_left (volume : Measure ℝ) p.2)

private theorem preimage_shiftBoxEquiv (p : ℝ × ℝ) (h : ℝ) :
    shiftBoxEquiv p ⁻¹' (Set.Icc (p.1 - h) p.1 ×ˢ Set.Icc p.2 (p.2 + h)) =
      Set.Icc 0 h ×ˢ Set.Icc 0 h := by
  ext q
  change (p.1 - q.1 ∈ Set.Icc (p.1 - h) p.1 ∧ p.2 + q.2 ∈ Set.Icc p.2 (p.2 + h)) ↔
    (q.1 ∈ Set.Icc 0 h ∧ q.2 ∈ Set.Icc 0 h)
  simp only [Set.mem_Icc]
  constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem continuous_steklovVolterra {ℓ h : ℝ} {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) :
    Continuous (steklovVolterra ℓ R h) := by
  let R₀ : ℝ × ℝ → ℂ := (volterraTriangle ℓ).indicator R
  have hR₀ : Integrable R₀ volume := integrable_indicator_volterraTriangle hR₁
  have heq : ∀ p : ℝ × ℝ, ∫ q in Set.Icc 0 h ×ˢ Set.Icc 0 h, R₀ (p.1 - q.1, p.2 + q.2) =
      ∫ w, (Set.Icc (p.1 - h) p.1 ×ˢ Set.Icc p.2 (p.2 + h)).indicator R₀ w := fun p ↦ by
    have h2 := (measurePreserving_shiftBoxEquiv p).setIntegral_preimage_emb
      (shiftBoxEquiv p).measurableEmbedding R₀
      (Set.Icc (p.1 - h) p.1 ×ˢ Set.Icc p.2 (p.2 + h))
    rw [preimage_shiftBoxEquiv] at h2
    exact h2.trans (integral_indicator (measurableSet_Icc.prod measurableSet_Icc)).symm
  have heq_fn : steklovVolterra ℓ R h = fun p : ℝ × ℝ ↦ ((h ^ 2 : ℝ) : ℂ)⁻¹ *
      ∫ w, (Set.Icc (p.1 - h) p.1 ×ˢ Set.Icc p.2 (p.2 + h)).indicator R₀ w := by
    ext p; exact congrArg (((h ^ 2 : ℝ) : ℂ)⁻¹ * ·) (heq p)
  rw [heq_fn]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun p₀ ↦ ?_)
  refine continuousAt_of_dominated (bound := fun w ↦ ‖R₀ w‖)
    (Filter.Eventually.of_forall fun p ↦
      hR₀.aestronglyMeasurable.indicator (measurableSet_Icc.prod measurableSet_Icc))
    (Filter.Eventually.of_forall fun p ↦
      Filter.Eventually.of_forall fun w ↦ norm_indicator_le_norm_self _ _) hR₀.norm ?_
  have hnull : volume {w : ℝ × ℝ |
      w.1 = p₀.1 - h ∨ w.1 = p₀.1 ∨ w.2 = p₀.2 ∨ w.2 = p₀.2 + h} = 0 := by
    have hline1 : ∀ c : ℝ, volume {w : ℝ × ℝ | w.1 = c} = 0 := fun c ↦ by
      rw [Measure.volume_eq_prod, show {w : ℝ × ℝ | w.1 = c} = {c} ×ˢ Set.univ by ext; simp,
        Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hline2 : ∀ c : ℝ, volume {w : ℝ × ℝ | w.2 = c} = 0 := fun c ↦ by
      rw [Measure.volume_eq_prod, show {w : ℝ × ℝ | w.2 = c} = Set.univ ×ˢ {c} by ext; simp,
        Measure.prod_prod, Real.volume_singleton, mul_zero]
    refine measure_mono_null (fun w hw ↦ hw) ?_
    simp only [Set.ofPred_or, measure_union_null_iff]
    exact ⟨hline1 _, hline1 _, hline2 _, hline2 _⟩
  filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hw
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
  let S : Set (ℝ × ℝ) := Set.Icc w.1 (w.1 + h) ×ˢ Set.Icc (w.2 - h) w.2
  have hiff : ∀ p : ℝ × ℝ, w ∈ Set.Icc (p.1 - h) p.1 ×ˢ Set.Icc p.2 (p.2 + h) ↔ p ∈ S := fun p ↦ by
    simp only [S, Set.mem_prod, Set.mem_Icc]
    constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  by_cases hp₀ : p₀ ∈ interior S
  · refine (continuousAt_const :
      ContinuousAt (fun _ : ℝ × ℝ ↦ R₀ w) p₀).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds hp₀] with p hp
    rw [Set.indicator_of_mem ((hiff p).mpr (interior_subset hp))]
  · have hnotS : p₀ ∉ S := fun hm ↦ hp₀ <| mem_interior.mpr
      ⟨_, Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self,
        isOpen_Ioo.prod isOpen_Ioo, by
        have hm' : p₀.1 ∈ Set.Icc w.1 (w.1 + h) ∧ p₀.2 ∈ Set.Icc (w.2 - h) w.2 := hm
        exact ⟨⟨lt_of_le_of_ne hm'.1.1 hw2,
          lt_of_le_of_ne hm'.1.2 (fun h' ↦ hw1 (by linarith))⟩,
          ⟨lt_of_le_of_ne hm'.2.1 (fun h' ↦ hw4 (by linarith)),
          lt_of_le_of_ne hm'.2.2 (Ne.symm hw3)⟩⟩⟩
    refine (continuousAt_const :
      ContinuousAt (fun _ : ℝ × ℝ ↦ (0 : ℂ)) p₀).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_Icc.prod isClosed_Icc : IsClosed S).compl_mem_nhds hnotS] with p hp
    rw [Set.indicator_of_notMem (fun hm ↦ hp ((hiff p).mp hm))]

private theorem volterraX1ENorm_sub_steklovVolterra_le {ℓ h : ℝ} (hℓ : 0 < ℓ) (hh : 0 < h)
    {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (g : C(volterraTriangle ℓ, ℂ)) {η : ℝ}
    (hη : 0 < η)
    (hunif : ∀ p q : volterraTriangle ℓ, dist p q < 3 * h → ‖g p - g q‖ < η) :
    volterraX1ENorm ℓ (R - steklovVolterra ℓ R h) ≤
      2 * volterraX1ENorm ℓ (R - volterraExtend ℓ g) +
        ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖) := by
  have hR₁' := (memVolterraX1_iff ℓ R).mp hR₁
  let R₀ : ℝ × ℝ → ℂ := (volterraTriangle ℓ).indicator R
  let G₀ : ℝ × ℝ → ℂ := volterraExtend ℓ g
  let E : ℝ × ℝ → ℂ := R₀ - G₀
  have hG_meas : Measurable G₀ := measurable_volterraExtend ℓ g
  have hE_meas : AEStronglyMeasurable E volume :=
    (integrable_indicator_volterraTriangle hR₁).aestronglyMeasurable.sub
      hG_meas.aestronglyMeasurable
  let Em : ℝ × ℝ → ℂ := (volterraTriangle ℓ).indicator (hE_meas.mk E)
  have hEm_meas : Measurable Em :=
    hE_meas.stronglyMeasurable_mk.measurable.indicator (measurableSet_volterraTriangle ℓ)
  have hEm_ae : E =ᵐ[volume] Em := by
    filter_upwards [hE_meas.ae_eq_mk] with p hp
    by_cases hpm : p ∈ volterraTriangle ℓ
    · dsimp [Em]; rw [Set.indicator_of_mem hpm, ← hp]
    · simp [Em, E, R₀, G₀, Set.indicator_of_notMem hpm, volterraExtend_of_notMem g hpm]
  have hvol_box : volume (Set.Icc 0 h ×ˢ Set.Icc 0 h) = ENNReal.ofReal (h ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul hh.le, sq]
  have hbox_toReal : volume.real (Set.Icc 0 h ×ˢ Set.Icc 0 h) = h ^ 2 := by
    rw [Measure.real, hvol_box, ENNReal.toReal_ofReal (sq_nonneg h)]
  have hpt_enorm : ∀ p ∈ volterraTriangle ℓ,
      ‖(R - steklovVolterra ℓ R h) p‖ₑ ≤
        ‖E p‖ₑ + ENNReal.ofReal (h ^ 2)⁻¹ *
          ∫⁻ q in Set.Icc 0 h ×ˢ Set.Icc 0 h,
            (‖Em (p.1 - q.1, p.2 + q.2)‖ₑ + ‖G₀ (p.1 - q.1, p.2 + q.2) - G₀ p‖ₑ) := fun p hp ↦ by
    have hR_eq : R p = ((h ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ _q in Set.Icc 0 h ×ˢ Set.Icc 0 h, R₀ p := by
      rw [setIntegral_const, hbox_toReal, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (sq_pos_of_pos hh).ne', Complex.ofReal_one, one_mul]
      exact (Set.indicator_of_mem hp R).symm
    have hshift_int : Integrable (fun q ↦ R₀ (p.1 - q.1, p.2 + q.2))
        (volume.restrict (Set.Icc 0 h ×ˢ Set.Icc 0 h)) :=
      (((measurePreserving_shiftBoxEquiv p).integrable_comp_emb
        (shiftBoxEquiv p).measurableEmbedding).mpr
        (integrable_indicator_volterraTriangle hR₁)).integrableOn
    have hdiff : (R - steklovVolterra ℓ R h) p = ((h ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ q in Set.Icc 0 h ×ˢ Set.Icc 0 h, (R₀ p - R₀ (p.1 - q.1, p.2 + q.2)) := by
      simp only [Pi.sub_apply, steklovVolterra]
      rw [hR_eq, ← mul_sub, ← integral_sub
        (integrableOn_const (by rw [hvol_box]; exact ENNReal.ofReal_ne_top)) hshift_int]
    have hae_q : ∀ᵐ q ∂(volume.restrict (Set.Icc 0 h ×ˢ Set.Icc 0 h)),
        E (p.1 - q.1, p.2 + q.2) = Em (p.1 - q.1, p.2 + q.2) :=
      ae_restrict_of_ae ((measurePreserving_shiftBoxEquiv p).quasiMeasurePreserving.ae hEm_ae)
    rw [hdiff, eNorm_mul, ← _root_.ofReal_norm, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    calc ENNReal.ofReal (h ^ 2)⁻¹ *
          ‖∫ q in Set.Icc 0 h ×ˢ Set.Icc 0 h, (R₀ p - R₀ (p.1 - q.1, p.2 + q.2))‖ₑ
        ≤ ENNReal.ofReal (h ^ 2)⁻¹ *
            ∫⁻ q in Set.Icc 0 h ×ˢ Set.Icc 0 h, ‖R₀ p - R₀ (p.1 - q.1, p.2 + q.2)‖ₑ :=
          mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
      _ ≤ ENNReal.ofReal (h ^ 2)⁻¹ *
            ∫⁻ q in Set.Icc 0 h ×ˢ Set.Icc 0 h,
              (‖E p‖ₑ + (‖Em (p.1 - q.1, p.2 + q.2)‖ₑ + ‖G₀ (p.1 - q.1, p.2 + q.2) - G₀ p‖ₑ)) := by
          refine mul_le_mul_right (lintegral_mono_ae (hae_q.mono fun q hq ↦ ?_)) _
          have hid : R₀ p - R₀ (p.1 - q.1, p.2 + q.2) =
              E p - E (p.1 - q.1, p.2 + q.2) - (G₀ (p.1 - q.1, p.2 + q.2) - G₀ p) := by
            simp only [E, Pi.sub_apply]; ring
          rw [hid, ← hq]
          calc ‖E p - E (p.1 - q.1, p.2 + q.2) - (G₀ (p.1 - q.1, p.2 + q.2) - G₀ p)‖ₑ
              ≤ ‖E p - E (p.1 - q.1, p.2 + q.2)‖ₑ + ‖G₀ (p.1 - q.1, p.2 + q.2) - G₀ p‖ₑ :=
                eNorm_sub_le
            _ ≤ (‖E p‖ₑ + ‖E (p.1 - q.1, p.2 + q.2)‖ₑ) + ‖G₀ (p.1 - q.1, p.2 + q.2) - G₀ p‖ₑ :=
                add_le_add_left eNorm_sub_le _
            _ = ‖E p‖ₑ + (‖E (p.1 - q.1, p.2 + q.2)‖ₑ + ‖G₀ (p.1 - q.1, p.2 + q.2) - G₀ p‖ₑ) :=
                add_assoc _ _ _
      _ = ‖E p‖ₑ + ENNReal.ofReal (h ^ 2)⁻¹ *
            ∫⁻ q in Set.Icc 0 h ×ˢ Set.Icc 0 h,
              (‖Em (p.1 - q.1, p.2 + q.2)‖ₑ + ‖G₀ (p.1 - q.1, p.2 + q.2) - G₀ p‖ₑ) := by
          rw [lintegral_add_left' aemeasurable_const, mul_add, setLIntegral_const, hvol_box,
            mul_left_comm (ENNReal.ofReal (h ^ 2)⁻¹) ‖E p‖ₑ,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg h)),
            inv_mul_cancel₀ (sq_pos_of_pos hh).ne', ENNReal.ofReal_one, mul_one]
  rw [volterraX1ENorm_def]; refine essSup_le_of_ae_le _ ?_
  have hEm_eq : volterraX1ENorm ℓ Em = volterraX1ENorm ℓ (R - volterraExtend ℓ g) := by
    refine volterraX1ENorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_volterraTriangle ℓ),
      ae_restrict_of_ae hEm_ae] with p hp hpe
    rw [← hpe]; simp [E, R₀, G₀, Set.indicator_of_mem hp]
  filter_upwards [ae_restrict_mem measurableSet_Icc, aestronglyMeasurable_slice_x1 hR₁'.1,
    ae_lintegral_le_volterraX1ENorm ℓ E] with t ht hR_slice htE
  have hswap_meas : Measurable
      (fun p : ℝ × (ℝ × ℝ) ↦
        ‖Em (p.1 - p.2.1, t + p.2.2)‖ₑ + ‖G₀ (p.1 - p.2.1, t + p.2.2) - G₀ (p.1, t)‖ₑ) := by
    have m1 : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ (p.1 - p.2.1, t + p.2.2)) :=
      (measurable_fst.sub (measurable_fst.comp measurable_snd)).prodMk
        (measurable_const.add (measurable_snd.comp measurable_snd))
    exact (hEm_meas.eNorm.comp m1).add
      ((hG_meas.comp m1).sub (hG_meas.comp (measurable_fst.prodMk measurable_const))).eNorm
  have hinner : ∀ q ∈ Set.Icc 0 h ×ˢ Set.Icc 0 h,
      (∫⁻ x in Set.Icc t ℓ, ‖Em (x - q.1, t + q.2)‖ₑ) ≤
        (if t + q.2 ≤ ℓ then ∫⁻ y in Set.Icc (t + q.2) ℓ, ‖Em (y, t + q.2)‖ₑ else 0) ∧
      (∫⁻ x in Set.Icc t ℓ, ‖G₀ (x - q.1, t + q.2) - G₀ (x, t)‖ₑ) ≤
        ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖) := fun q hq ↦ by
    refine ⟨?_, ?_⟩
    · split_ifs with htv
      · let P : Set ℝ := (fun x : ℝ ↦ x - q.1) ⁻¹' Set.Icc (t + q.2) ℓ
        have hP_meas : MeasurableSet P :=
          measurableSet_Icc.preimage (measurable_id.sub measurable_const)
        have h1 :=
          ((measurePreserving_sub_right (volume : Measure ℝ) q.1).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.subRight q.1).measurableEmbedding
            (fun y ↦ ‖Em (y, t + q.2)‖ₑ) (Set.Icc (t + q.2) ℓ)).symm
        calc ∫⁻ x in Set.Icc t ℓ, ‖Em (x - q.1, t + q.2)‖ₑ
            ≤ ∫⁻ x in Set.Icc t ℓ, P.indicator (fun x ↦ ‖Em (x - q.1, t + q.2)‖ₑ) x := by
              refine setLIntegral_mono' measurableSet_Icc fun x _ ↦ ?_
              by_cases hxp : x ∈ P
              · rw [Set.indicator_of_mem hxp]
              · have hnot : (x - q.1, t + q.2) ∉ volterraTriangle ℓ := fun hm ↦ by
                  have hm' := mem_volterraTriangle.mp hm
                  exact hxp ⟨hm'.2.1, hm'.2.2⟩
                simp [Em, Set.indicator_of_notMem hnot]
          _ ≤ ∫⁻ x, P.indicator (fun x ↦ ‖Em (x - q.1, t + q.2)‖ₑ) x :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ x in P, ‖Em (x - q.1, t + q.2)‖ₑ :=
              lintegral_indicator hP_meas (fun x ↦ ‖Em (x - q.1, t + q.2)‖ₑ)
          _ = ∫⁻ y in Set.Icc (t + q.2) ℓ, ‖Em (y, t + q.2)‖ₑ := h1.symm
      · have h0 : ∀ x ∈ Set.Icc t ℓ, ‖Em (x - q.1, t + q.2)‖ₑ = 0 := fun x hx ↦ by
          have hnot : (x - q.1, t + q.2) ∉ volterraTriangle ℓ := fun hm ↦ by
            have hm' := mem_volterraTriangle.mp hm; linarith [hx.2, hq.1.1, hm'.2.1]
          simp [Em, Set.indicator_of_notMem hnot]
        rw [setLIntegral_congr_fun measurableSet_Icc h0]; simp
    · calc ∫⁻ x in Set.Icc t ℓ, ‖G₀ (x - q.1, t + q.2) - G₀ (x, t)‖ₑ
          ≤ ∫⁻ x in Set.Icc t ℓ,
              ((Set.Icc t (t + 2 * h)).indicator (fun _ ↦ ENNReal.ofReal (2 * ‖g‖)) x +
                ENNReal.ofReal η) := by
            refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
            have hp_mem : (x, t) ∈ volterraTriangle ℓ := mem_volterraTriangle.mpr ⟨ht.1, hx.1, hx.2⟩
            by_cases hnear : x ∈ Set.Icc t (t + 2 * h)
            · rw [Set.indicator_of_mem hnear]
              refine le_trans eNorm_sub_le ?_
              have hG_le : ∀ w : ℝ × ℝ, ‖G₀ w‖ₑ ≤ ENNReal.ofReal ‖g‖ := fun w ↦ by
                by_cases hw : w ∈ volterraTriangle ℓ
                · simp only [G₀, volterraExtend_of_mem g hw, ← _root_.ofReal_norm]
                  exact ENNReal.ofReal_le_ofReal (g.norm_coe_le_norm _)
                · simp [G₀, volterraExtend_of_notMem g hw]
              calc ‖G₀ (x - q.1, t + q.2)‖ₑ + ‖G₀ (x, t)‖ₑ
                  ≤ ENNReal.ofReal ‖g‖ + ENNReal.ofReal ‖g‖ := add_le_add (hG_le _) (hG_le _)
                _ = ENNReal.ofReal (2 * ‖g‖) := by
                    rw [← ENNReal.ofReal_add (norm_nonneg g) (norm_nonneg g), two_mul]
                _ ≤ _ := le_self_add
            · rw [Set.indicator_of_notMem hnear, zero_add]
              have hx_gt : t + 2 * h < x := by by_contra hle; exact hnear ⟨hx.1, not_lt.mp hle⟩
              have hq_mem : (x - q.1, t + q.2) ∈ volterraTriangle ℓ :=
                mem_volterraTriangle.mpr ⟨by linarith [ht.1, hq.2.1],
                  by linarith [hq.1.2, hq.2.2], by linarith [hx.2, hq.1.1]⟩
              simp only [G₀, volterraExtend_of_mem g hq_mem, volterraExtend_of_mem g hp_mem,
                ← _root_.ofReal_norm]
              refine ENNReal.ofReal_le_ofReal (hunif ⟨(x - q.1, t + q.2), hq_mem⟩
                ⟨(x, t), hp_mem⟩ ?_).le
              rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
                abs_of_nonpos (by linarith [hq.1.1]), abs_of_nonneg (by linarith [hq.2.1])]
              exact ⟨by linarith [hq.1.2], by linarith [hq.2.2]⟩
        _ = (∫⁻ x in Set.Icc t ℓ,
              (Set.Icc t (t + 2 * h)).indicator (fun _ ↦ ENNReal.ofReal (2 * ‖g‖)) x) +
            ∫⁻ _x in Set.Icc t ℓ, ENNReal.ofReal η := lintegral_add_right' _ aemeasurable_const
        _ ≤ (∫⁻ _x in Set.Icc t (t + 2 * h), ENNReal.ofReal (2 * ‖g‖)) +
              ENNReal.ofReal (ℓ * η) := by
            refine add_le_add
              (le_trans (setLIntegral_le_lintegral _ _)
                (by rw [lintegral_indicator measurableSet_Icc])) ?_
            simp only [setLIntegral_const, Real.volume_Icc]
            rw [mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr ht.2)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hη.le)
        _ = ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖) := by
            simp only [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left]
            rw [mul_comm, ← ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_add (mul_nonneg hℓ.le hη.le) (by positivity), add_comm]
            congr 1; exact congrArg ENNReal.ofReal (by ring)
  have hae_v : ∀ᵐ v ∂(volume.restrict (Set.Icc 0 h)),
      (if t + v ≤ ℓ then ∫⁻ y in Set.Icc (t + v) ℓ, ‖Em (y, t + v)‖ₑ else 0) ≤
        volterraX1ENorm ℓ Em := by
    have hadd := ((measurePreserving_add_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Icc).mp (ae_lintegral_le_volterraX1ENorm ℓ Em)))
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hadd] with v hvp hv
    split_ifs with htv
    · exact hvp ⟨by linarith [ht.1, hv.1], htv⟩
    · exact bot_le
  have hq_bound : ENNReal.ofReal (h ^ 2)⁻¹ *
      ∫⁻ x in Set.Icc t ℓ, ∫⁻ q in Set.Icc 0 h ×ˢ Set.Icc 0 h,
        (‖Em (x - q.1, t + q.2)‖ₑ + ‖G₀ (x - q.1, t + q.2) - G₀ (x, t)‖ₑ) ≤
      volterraX1ENorm ℓ Em + ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖) := by
    rw [← lintegral_prod _ hswap_meas.aemeasurable, lintegral_prod_symm _ hswap_meas.aemeasurable]
    calc ENNReal.ofReal (h ^ 2)⁻¹ *
          ∫⁻ q in Set.Icc 0 h ×ˢ Set.Icc 0 h, ∫⁻ x in Set.Icc t ℓ,
            (‖Em (x - q.1, t + q.2)‖ₑ + ‖G₀ (x - q.1, t + q.2) - G₀ (x, t)‖ₑ)
        ≤ ENNReal.ofReal (h ^ 2)⁻¹ *
            ∫⁻ q in Set.Icc 0 h ×ˢ Set.Icc 0 h,
              ((if t + q.2 ≤ ℓ then ∫⁻ y in Set.Icc (t + q.2) ℓ, ‖Em (y, t + q.2)‖ₑ else 0) +
                ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖)) := by
          refine mul_le_mul_right (setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc)
            fun q hq ↦ ?_) _
          have hm_em : AEMeasurable (fun x ↦ ‖Em (x - q.1, t + q.2)‖ₑ)
              (volume.restrict (Set.Icc t ℓ)) :=
            (hEm_meas.comp
              ((measurable_id.sub measurable_const).prodMk measurable_const)).eNorm.aemeasurable
          rw [lintegral_add_left' hm_em (fun x ↦ ‖G₀ (x - q.1, t + q.2) - G₀ (x, t)‖ₑ)]
          exact add_le_add (hinner q hq).1 (hinner q hq).2
      _ ≤ ENNReal.ofReal (h ^ 2)⁻¹ *
            (ENNReal.ofReal (h ^ 2) *
              (volterraX1ENorm ℓ Em + ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖))) := by
          refine mul_le_mul_right ?_ _
          have hfv_meas : Measurable (fun v : ℝ ↦
              (if t + v ≤ ℓ then ∫⁻ y in Set.Icc (t + v) ℓ, ‖Em (y, t + v)‖ₑ else 0) +
                ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖)) := by
            have m_if : Measurable (fun v : ℝ ↦ ∫⁻ y in Set.Icc (t + v) ℓ, ‖Em (y, t + v)‖ₑ) := by
              have hrew : (fun v : ℝ ↦ ∫⁻ y in Set.Icc (t + v) ℓ, ‖Em (y, t + v)‖ₑ) =
                  fun v : ℝ ↦
                    ∫⁻ y : ℝ, (Set.Icc (t + v) ℓ).indicator (fun y ↦ ‖Em (y, t + v)‖ₑ) y := by
                ext v; exact (lintegral_indicator measurableSet_Icc (f :=
                  fun y ↦ ‖Em (y, t + v)‖ₑ)).symm
              rw [hrew]
              refine Measurable.lintegral_prod_left'
                (f := fun p : ℝ × ℝ ↦
                  (Set.Icc (t + p.2) ℓ).indicator (fun y ↦ ‖Em (y, t + p.2)‖ₑ) p.1) ?_
              have m_set : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc (t + p.2) ℓ} :=
                (isClosed_le (continuous_const.add continuous_snd)
                  continuous_fst).measurableSet.inter
                  (isClosed_le continuous_fst continuous_const).measurableSet
              exact (hEm_meas.eNorm.comp
                (measurable_fst.prodMk (measurable_const.add measurable_snd))).indicator m_set
            exact (Measurable.ite
              (isClosed_le (continuous_const.add continuous_id) continuous_const).measurableSet
              m_if measurable_const).add measurable_const
          have hconst :
              (fun _x : ℝ ↦
                ∫⁻ y in Set.Icc 0 h,
                  (if t + (_x, y).2 ≤ ℓ then ∫⁻ y₁ in Set.Icc (t + (_x, y).2) ℓ,
                    ‖Em (y₁, t + (_x, y).2)‖ₑ else 0) +
                    ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖)) =
              fun _ : ℝ ↦
                ∫⁻ v in Set.Icc 0 h,
                  (if t + v ≤ ℓ then ∫⁻ y in Set.Icc (t + v) ℓ, ‖Em (y, t + v)‖ₑ else 0) +
                    ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖) := rfl
          rw [Measure.volume_eq_prod,
            setLIntegral_prod (fun q : ℝ × ℝ ↦
              (if t + q.2 ≤ ℓ then ∫⁻ y in Set.Icc (t + q.2) ℓ, ‖Em (y, t + q.2)‖ₑ else 0) +
                ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖))
              (hfv_meas.comp measurable_snd).aemeasurable,
            hconst, setLIntegral_const, Real.volume_Icc, sub_zero]
          calc (∫⁻ v in Set.Icc 0 h,
                  (if t + v ≤ ℓ then ∫⁻ y in Set.Icc (t + v) ℓ, ‖Em (y, t + v)‖ₑ else 0) +
                    ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖)) * ENNReal.ofReal h
              ≤ (ENNReal.ofReal h *
                  (volterraX1ENorm ℓ Em + ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖))) *
                  ENNReal.ofReal h := by
                refine mul_le_mul_left ?_ _
                calc ∫⁻ v in Set.Icc 0 h,
                      ((if t + v ≤ ℓ then ∫⁻ y in Set.Icc (t + v) ℓ, ‖Em (y, t + v)‖ₑ else 0) +
                        ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖))
                    ≤ ∫⁻ _v in Set.Icc 0 h,
                        (volterraX1ENorm ℓ Em + ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖)) :=
                      lintegral_mono_ae (hae_v.mono fun _ hv ↦ add_le_add_left hv _)
                  _ = ENNReal.ofReal h * (volterraX1ENorm ℓ Em + ENNReal.ofReal (ℓ * η +
                    4 * h * ‖g‖)) := by
                      rw [setLIntegral_const, Real.volume_Icc, sub_zero,
                        mul_comm _ (ENNReal.ofReal h)]
            _ = ENNReal.ofReal (h ^ 2) *
                  (volterraX1ENorm ℓ Em + ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖)) := by
                rw [mul_assoc, mul_comm (volterraX1ENorm ℓ Em + _) _, ← mul_assoc,
                  ← ENNReal.ofReal_mul hh.le, sq]
      _ = volterraX1ENorm ℓ Em + ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg h)),
            inv_mul_cancel₀ (sq_pos_of_pos hh).ne', ENNReal.ofReal_one, one_mul]
  have hm1 : AEMeasurable (fun x ↦ ‖E (x, t)‖ₑ) (volume.restrict (Set.Icc t ℓ)) := by
    have hcongr : (fun x ↦ ‖E (x, t)‖ₑ) =ᶠ[ae (volume.restrict (Set.Icc t ℓ))]
        fun x ↦ ‖R (x, t) - G₀ (x, t)‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      simp only [E, R₀, Pi.sub_apply,
        Set.indicator_of_mem (mem_volterraTriangle (ℓ := ℓ) (p := (x, t)).mpr ⟨ht.1, hx.1, hx.2⟩)]
    exact ((hR_slice.sub
      (hG_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).eNorm).congr
      hcongr.symm
  calc ∫⁻ x in Set.Icc t ℓ, ‖(R - steklovVolterra ℓ R h) (x, t)‖ₑ
      ≤ ∫⁻ x in Set.Icc t ℓ,
          (‖E (x, t)‖ₑ + ENNReal.ofReal (h ^ 2)⁻¹ *
            ∫⁻ q in Set.Icc 0 h ×ˢ Set.Icc 0 h,
              (‖Em (x - q.1, t + q.2)‖ₑ + ‖G₀ (x - q.1, t + q.2) - G₀ (x, t)‖ₑ)) :=
        setLIntegral_mono' measurableSet_Icc fun x hx ↦
          hpt_enorm (x, t) (mem_volterraTriangle.mpr ⟨ht.1, hx.1, hx.2⟩)
    _ = (∫⁻ x in Set.Icc t ℓ, ‖E (x, t)‖ₑ) +
          ENNReal.ofReal (h ^ 2)⁻¹ *
            ∫⁻ x in Set.Icc t ℓ, ∫⁻ q in Set.Icc 0 h ×ˢ Set.Icc 0 h,
              (‖Em (x - q.1, t + q.2)‖ₑ + ‖G₀ (x - q.1, t + q.2) - G₀ (x, t)‖ₑ) := by
        rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
    _ ≤ volterraX1ENorm ℓ E + (volterraX1ENorm ℓ Em + ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖)) :=
        add_le_add htE hq_bound
    _ = 2 * volterraX1ENorm ℓ (R - volterraExtend ℓ g) +
          ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖) := by
        have hE_eq : volterraX1ENorm ℓ E = volterraX1ENorm ℓ (R - volterraExtend ℓ g) :=
          (volterraX1ENorm_congr_ae (ae_restrict_of_ae hEm_ae)).trans hEm_eq
        rw [hE_eq, hEm_eq, two_mul]; ring

private theorem volterraXInftyENorm_sub_steklovVolterra_le {ℓ h : ℝ} (hℓ : 0 < ℓ) (hh : 0 < h)
    {R : ℝ × ℝ → ℂ} (hRinf : MemVolterraXInfty ℓ R) (g : C(volterraTriangle ℓ, ℂ)) {η : ℝ}
    (hη : 0 < η)
    (hunif : ∀ p q : volterraTriangle ℓ, dist p q < 3 * h → ‖g p - g q‖ < η) :
    volterraXInftyENorm ℓ (R - steklovVolterra ℓ R h) ≤
      2 * volterraXInftyENorm ℓ (R - volterraExtend ℓ g) +
        ENNReal.ofReal (ℓ * η + 4 * h * ‖g‖) := by
  have hRinf' := (memVolterraXInfty_iff ℓ R).mp hRinf
  have hR1_flip : MemVolterraX1 ℓ (R ∘ volterraFlip ℓ) :=
    (memVolterraX1_iff _ _).mpr ⟨hRinf'.1.comp_quasiMeasurePreserving
      (measurePreserving_volterraFlip_restrict ℓ).quasiMeasurePreserving,
      by rw [← volterraXInftyENorm_eq_volterraX1ENorm_comp_flip]; exact hRinf'.2⟩
  have hflip_cont : Continuous (fun p : volterraTriangle ℓ ↦
      (⟨volterraFlip ℓ p.1, mem_volterraTriangle_flip.mpr p.2⟩ : volterraTriangle ℓ)) := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun p : volterraTriangle ℓ ↦ (ℓ - p.1.2, ℓ - p.1.1)) :=
      (continuous_const.sub (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_const.sub (continuous_fst.comp continuous_subtype_val))
    convert h1 using 1
    ext p <;> simp [volterraFlip_apply]
  let g_flip : C(volterraTriangle ℓ, ℂ) :=
    ⟨fun p ↦ g ⟨volterraFlip ℓ p.1, mem_volterraTriangle_flip.mpr p.2⟩,
      g.continuous.comp hflip_cont⟩
  have hg_norm : ‖g_flip‖ ≤ ‖g‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun p ↦ g.norm_coe_le_norm _
  have hunif_flip : ∀ p q : volterraTriangle ℓ, dist p q < 3 * h → ‖g_flip p - g_flip q‖ < η := by
    intro p q hpq; refine hunif _ _ ?_
    rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff] at hpq ⊢
    simp only [volterraFlip_apply, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
    exact ⟨hpq.2, hpq.1⟩
  have hcomp_eq : (R - steklovVolterra ℓ R h) ∘ volterraFlip ℓ =
      (R ∘ volterraFlip ℓ) - steklovVolterra ℓ (R ∘ volterraFlip ℓ) h := by
    ext p; dsimp [Function.comp, Pi.sub_apply]; rw [steklovVolterra_flip]
  have hflip_ext : volterraX1ENorm ℓ ((R ∘ volterraFlip ℓ) - volterraExtend ℓ g_flip) =
      volterraXInftyENorm ℓ (R - volterraExtend ℓ g) := by
    rw [volterraXInftyENorm_eq_volterraX1ENorm_comp_flip]
    refine volterraX1ENorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_volterraTriangle ℓ)] with p hp
    simp only [Pi.sub_apply, Function.comp_apply, volterraExtend_of_mem g_flip hp,
      volterraExtend_of_mem g (mem_volterraTriangle_flip.mpr hp), g_flip, ContinuousMap.coe_mk]
  rw [volterraXInftyENorm_eq_volterraX1ENorm_comp_flip, hcomp_eq]
  refine le_trans (volterraX1ENorm_sub_steklovVolterra_le hℓ hh hR1_flip g_flip hη hunif_flip) ?_
  rw [hflip_ext]; gcongr

private theorem exists_continuous_approx_both {ℓ : ℝ} (hℓ : 0 < ℓ) {R : ℝ × ℝ → ℂ}
    (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    (hR₁₀ : VolterraX1.mkOfMem hR₁ ∈ VolterraX1Zero ℓ)
    (hRinf₀ : VolterraXInfty.mkOfMem hRinf ∈ VolterraXInftyZero ℓ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : C(volterraTriangle ℓ, ℂ),
      volterraX1Norm ℓ (R - volterraExtend ℓ g) < δ ∧
      volterraXInftyNorm ℓ (R - volterraExtend ℓ g) < δ := by
  obtain ⟨g₁, hg₁⟩ := exists_approx_continuous_x1 hR₁ hR₁₀ (by positivity : 0 < δ / 4)
  obtain ⟨g₂, hg₂⟩ := exists_approx_continuous_xInfty hRinf hRinf₀ (by positivity : 0 < δ / 4)
  set η : ℝ := δ / (4 * ℓ)
  have hη : 0 < η := by positivity
  obtain ⟨d₁, hd₁, hunif₁⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g₁.continuous) η hη
  obtain ⟨d₂, hd₂, hunif₂⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g₂.continuous) η hη
  set M : ℝ := ‖g₁‖ + ‖g₂‖ + 1
  have hM : 0 < M := by positivity
  set h : ℝ := min (min (d₁ / 4) (d₂ / 4)) (δ / (16 * M))
  have hh : 0 < h := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let g : C(volterraTriangle ℓ, ℂ) :=
    ⟨fun p ↦ steklovVolterra ℓ R h p.1,
      (continuous_steklovVolterra hR₁).comp continuous_subtype_val⟩
  have hae_g :
      volterraExtend ℓ g =ᵐ[volume.restrict (volterraTriangle ℓ)] steklovVolterra ℓ R h := by
    filter_upwards [ae_restrict_mem (measurableSet_volterraTriangle ℓ)] with p hp
    exact volterraExtend_of_mem g hp
  have hterm1 : ℓ * η = δ / 4 := by dsimp [η]; field_simp [hℓ.ne']
  have hbound_h : ∀ (g₀ : C(volterraTriangle ℓ, ℂ)), ‖g₀‖ ≤ M → 4 * h * ‖g₀‖ ≤ δ / 4 := by
    intro g₀ hg₀
    have hhM : h ≤ δ / (16 * M) := min_le_right _ _
    calc 4 * h * ‖g₀‖ ≤ 4 * (δ / (16 * M)) * M := by nlinarith [norm_nonneg g₀]
      _ = δ / 4 := by field_simp [hM.ne']; norm_num
  refine ⟨g, ?_, ?_⟩
  · rw [volterraX1Norm_congr_ae (Filter.EventuallyEq.rfl.sub hae_g), volterraX1Norm_def]
    have hb := volterraX1ENorm_sub_steklovVolterra_le hℓ hh hR₁ g₁ hη fun p q hpq ↦ by
      rw [← dist_eq_norm]
      refine hunif₁ (lt_of_lt_of_le hpq ?_)
      have hle : h ≤ d₁ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hfin1 : volterraX1ENorm ℓ (R - volterraExtend ℓ g₁) ≠ ⊤ :=
      ((memVolterraX1_iff _ _).mp (hR₁.sub (memVolterraX1_volterraExtend ℓ g₁))).2.ne
    refine lt_of_le_of_lt (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin1,
        ENNReal.ofReal_ne_top⟩) hb) ?_
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin1) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← volterraX1Norm_def,
      ENNReal.toReal_ofReal (by positivity)]
    linarith [hbound_h g₁ (by dsimp [M]; linarith [norm_nonneg g₂])]
  · rw [volterraXInftyNorm_congr_ae (Filter.EventuallyEq.rfl.sub hae_g), volterraXInftyNorm_def]
    have hb := volterraXInftyENorm_sub_steklovVolterra_le hℓ hh hRinf g₂ hη fun p q hpq ↦ by
      rw [← dist_eq_norm]
      refine hunif₂ (lt_of_lt_of_le hpq ?_)
      have hle : h ≤ d₂ / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have hfin1 : volterraXInftyENorm ℓ (R - volterraExtend ℓ g₂) ≠ ⊤ :=
      ((memVolterraXInfty_iff _ _).mp (hRinf.sub (memVolterraXInfty_volterraExtend ℓ g₂))).2.ne
    refine lt_of_le_of_lt (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin1,
        ENNReal.ofReal_ne_top⟩) hb) ?_
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin1) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← volterraXInftyNorm_def,
      ENNReal.toReal_ofReal (by positivity)]
    linarith [hbound_h g₂ (by dsimp [M]; linarith [norm_nonneg g₁])]

/-! ### Finite-Rank Step Kernels for Continuous Kernels -/

private noncomputable def subIco (ℓ : ℝ) (N : ℕ) (j : Fin N) : Set ℝ :=
  Set.Ico ((j : ℝ) * (ℓ / N)) (((j : ℝ) + 1) * (ℓ / N))

private noncomputable def stepVolterraKernel (ℓ : ℝ) (g : C(volterraTriangle ℓ, ℂ)) (N : ℕ)
    (p : ℝ × ℝ) : ℂ :=
  ∑ j : Fin N, ∑ k : Fin N,
    if k < j then
      (subIco ℓ N j).indicator (fun _ ↦ (1 : ℂ)) p.1 *
        (subIco ℓ N k).indicator (fun _ ↦ (1 : ℂ)) p.2 *
        volterraExtend ℓ g ((j : ℝ) * (ℓ / N), (k : ℝ) * (ℓ / N))
    else 0

private theorem subIco_disjoint {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) :
    Disjoint (subIco ℓ N j₁) (subIco ℓ N j₂) := by
  have hh : 0 < ℓ / N := div_pos hℓ (Nat.cast_pos.mpr (Fin.pos j₁))
  rw [Set.disjoint_left]; intro x hx1 hx2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((j₁ : ℝ) + 1) ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hx1.2, hx2.1, mul_le_mul_of_nonneg_right hle hh.le]
  · have hle : ((j₂ : ℝ) + 1) ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hx2.2, hx1.1, mul_le_mul_of_nonneg_right hle hh.le]

private theorem stepVolterraKernel_apply_of_mem {ℓ : ℝ} (hℓ : 0 < ℓ)
    (g : C(volterraTriangle ℓ, ℂ)) (N : ℕ) {x t : ℝ} {j k : Fin N}
    (hx : x ∈ subIco ℓ N j) (ht : t ∈ subIco ℓ N k) :
    stepVolterraKernel ℓ g N (x, t) =
      if k < j then volterraExtend ℓ g ((j : ℝ) * (ℓ / N), (k : ℝ) * (ℓ / N)) else 0 := by
  simp only [stepVolterraKernel]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single k]
  · simp [Set.indicator_of_mem hx, Set.indicator_of_mem ht]
  · intro k' _ hne
    simp [Set.indicator_of_notMem (Set.disjoint_left.mp (subIco_disjoint hℓ N hne.symm) ht)]
  · intro h; exact absurd (Finset.mem_univ k) h
  · intro j' _ hne
    simp [Set.indicator_of_notMem (Set.disjoint_left.mp (subIco_disjoint hℓ N hne.symm) hx)]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem measurable_stepVolterraKernel (ℓ : ℝ) (g : C(volterraTriangle ℓ, ℂ)) (N : ℕ) :
    Measurable (stepVolterraKernel ℓ g N) := by
  refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
  split_ifs
  · exact ((measurable_const.indicator measurableSet_Ico).comp measurable_fst |>.mul
      ((measurable_const.indicator measurableSet_Ico).comp measurable_snd)).mul measurable_const
  · exact measurable_const

private theorem norm_stepVolterraKernel_le {ℓ : ℝ} (hℓ : 0 < ℓ) (g : C(volterraTriangle ℓ, ℂ))
    (N : ℕ) (p : ℝ × ℝ) : ‖stepVolterraKernel ℓ g N p‖ ≤ ‖g‖ := by
  by_cases hx : ∃ j : Fin N, p.1 ∈ subIco ℓ N j
  · obtain ⟨j, hj⟩ := hx
    by_cases ht : ∃ k : Fin N, p.2 ∈ subIco ℓ N k
    · obtain ⟨k, hk⟩ := ht
      rw [stepVolterraKernel_apply_of_mem hℓ g N hj hk]
      split_ifs with hkj
      · by_cases hm : ((j : ℝ) * (ℓ / N), (k : ℝ) * (ℓ / N)) ∈ volterraTriangle ℓ
        · rw [volterraExtend_of_mem g hm]; exact g.norm_coe_le_norm _
        · rw [volterraExtend_of_notMem g hm, norm_zero]; exact norm_nonneg g
      · rw [norm_zero]; exact norm_nonneg g
    · push Not at ht
      have h0 : stepVolterraKernel ℓ g N p = 0 := by
        simp only [stepVolterraKernel]
        refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
        split_ifs <;> simp [Set.indicator_of_notMem (ht k')]
      rw [h0, norm_zero]; exact norm_nonneg g
  · push Not at hx
    have h0 : stepVolterraKernel ℓ g N p = 0 := by
      simp only [stepVolterraKernel]
      refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
      split_ifs <;> simp [Set.indicator_of_notMem (hx j')]
    rw [h0, norm_zero]; exact norm_nonneg g

private theorem memVolterraX1_stepVolterraKernel {ℓ : ℝ} (hℓ : 0 < ℓ)
    (g : C(volterraTriangle ℓ, ℂ)) (N : ℕ) : MemVolterraX1 ℓ (stepVolterraKernel ℓ g N) :=
  (memVolterraX1_iff _ _).mpr ⟨(measurable_stepVolterraKernel ℓ g N).aestronglyMeasurable,
    lt_of_le_of_lt (volterraX1ENorm_le_of_bound (C := ‖g‖ₑ) fun p _ ↦ by
      rw [← _root_.ofReal_norm, ← _root_.ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_stepVolterraKernel_le hℓ g N p))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)⟩

private theorem memVolterraXInfty_stepVolterraKernel {ℓ : ℝ} (hℓ : 0 < ℓ)
    (g : C(volterraTriangle ℓ, ℂ)) (N : ℕ) : MemVolterraXInfty ℓ (stepVolterraKernel ℓ g N) :=
  (memVolterraXInfty_iff _ _).mpr ⟨(measurable_stepVolterraKernel ℓ g N).aestronglyMeasurable,
    lt_of_le_of_lt (volterraXInftyENorm_le_of_bound (C := ‖g‖ₑ) fun p _ ↦ by
      rw [← _root_.ofReal_norm, ← _root_.ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_stepVolterraKernel_le hℓ g N p))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)⟩

private theorem isCompactOperator_stepVolterraKernel {ℓ : ℝ} (hℓ : 0 < ℓ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (g : C(volterraTriangle ℓ, ℂ)) (N : ℕ) :
    IsCompactOperator (volterraKernelOp ℓ p (stepVolterraKernel ℓ g N)
      (memVolterraX1_stepVolterraKernel hℓ g N)
      (memVolterraXInfty_stepVolterraKernel hℓ g N)) := by
  let T := volterraKernelOp ℓ p (stepVolterraKernel ℓ g N)
    (memVolterraX1_stepVolterraKernel hℓ g N)
    (memVolterraXInfty_stepVolterraKernel hℓ g N)
  have hmem_ind : ∀ j : Fin N, MemLp ((subIco ℓ N j).indicator (fun _ ↦ (1 : ℂ))) p
      (volume.restrict (Set.Icc 0 ℓ)) := fun j ↦
    (memLp_const (1 : ℂ)).indicator
      (measurableSet_Ico : MeasurableSet (subIco ℓ N j)).nullMeasurableSet
  let φ : Fin N → Lp ℂ p (volume.restrict (Set.Icc 0 ℓ)) := fun j ↦ (hmem_ind j).toLp _
  have hrange : LinearMap.range T.toLinearMap ≤ Submodule.span ℂ (Set.range φ) := by
    rintro _ ⟨f, rfl⟩
    let c : Fin N → ℂ := fun j ↦ ∑ k : Fin N, if k < j then
      volterraExtend ℓ g ((j : ℝ) * (ℓ / N), (k : ℝ) * (ℓ / N)) *
        ∫ t in subIco ℓ N k, (f : ℝ → ℂ) t else 0
    have hTeq : T f = ∑ j : Fin N, c j • φ j := by
      refine Lp.ext ((coeFn_volterraKernelOp _ _ f).trans ?_)
      have hsum_ae : (∑ j : Fin N, c j • φ j : Lp ℂ p (volume.restrict (Set.Icc 0 ℓ)))
          =ᵐ[volume.restrict (Set.Icc 0 ℓ)]
          fun x ↦ ∑ j : Fin N, c j * (subIco ℓ N j).indicator (fun _ ↦ (1 : ℂ)) x := by
        induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ p (volume.restrict (Set.Icc 0 ℓ))] with x hx
          rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (c a • φ a) (∑ j ∈ s, c j • φ j),
            Lp.coeFn_smul (c a) (φ a), MemLp.coeFn_toLp (hmem_ind a), ih] with x h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
      refine Filter.EventuallyEq.trans ?_ hsum_ae.symm
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      simp only [volterraKernelOpFun_apply, stepVolterraKernel]
      have hsubIco_meas : ∀ k : Fin N, MeasurableSet (subIco ℓ N k) := fun _ ↦ measurableSet_Ico
      have hswap : ∀ k : Fin N, Integrable (fun t ↦
          (∑ j : Fin N, if k < j then
            (subIco ℓ N j).indicator (fun _ ↦ (1 : ℂ)) x *
              (subIco ℓ N k).indicator (fun _ ↦ (1 : ℂ)) t *
              volterraExtend ℓ g ((j : ℝ) * (ℓ / N), (k : ℝ) * (ℓ / N)) else 0) *
            (f : ℝ → ℂ) t) (volume.restrict (Set.Icc 0 x)) := fun k ↦ by
        have hf1 : IntegrableOn (f : ℝ → ℂ) (Set.Icc 0 x) :=
          IntegrableOn.mono_set
            (memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent Fact.out))
            (Set.Icc_subset_Icc_right hx.2)
        let Kx : ℂ := ∑ j : Fin N, if k < j then
          (subIco ℓ N j).indicator (fun _ ↦ (1 : ℂ)) x *
            volterraExtend ℓ g ((j : ℝ) * (ℓ / N), (k : ℝ) * (ℓ / N)) else 0
        refine Integrable.congr
          ((hf1.const_mul Kx).indicator (hsubIco_meas k))
          (Filter.Eventually.of_forall fun t ↦ ?_)
        by_cases htk : t ∈ subIco ℓ N k
        · rw [Set.indicator_of_mem htk]
          dsimp [Kx]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hkj
          · rw [Set.indicator_of_mem htk]; ring
          · rw [zero_mul]
        · rw [Set.indicator_of_notMem htk]
          symm
          refine mul_eq_zero.mpr (Or.inl (Finset.sum_eq_zero fun j _ ↦ ?_))
          split_ifs with hkj
          · rw [Set.indicator_of_notMem htk]; ring
          · rfl
      have hswap_j : ∀ (j k : Fin N), Integrable (fun t ↦
          (if k < j then
            (subIco ℓ N j).indicator (fun _ ↦ (1 : ℂ)) x *
              (subIco ℓ N k).indicator (fun _ ↦ (1 : ℂ)) t *
              volterraExtend ℓ g ((j : ℝ) * (ℓ / N), (k : ℝ) * (ℓ / N)) else 0) *
            (f : ℝ → ℂ) t) (volume.restrict (Set.Icc 0 x)) := fun j k ↦ by
        by_cases hkj : k < j
        · have hf1 : IntegrableOn (f : ℝ → ℂ) (Set.Icc 0 x) :=
            IntegrableOn.mono_set
              (memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent Fact.out))
              (Set.Icc_subset_Icc_right hx.2)
          let cjk : ℂ := (subIco ℓ N j).indicator (fun _ ↦ (1 : ℂ)) x *
            volterraExtend ℓ g ((j : ℝ) * (ℓ / N), (k : ℝ) * (ℓ / N))
          refine Integrable.congr
            ((hf1.const_mul cjk).indicator (hsubIco_meas k))
            (Filter.Eventually.of_forall fun t ↦ ?_)
          by_cases htk : t ∈ subIco ℓ N k
          · dsimp only
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hkj hn), Set.indicator_of_mem htk,
              Set.indicator_of_mem htk]
            dsimp [cjk]; ring
          · dsimp only
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hkj hn), Set.indicator_of_notMem htk,
              Set.indicator_of_notMem htk]
            ring
        · simp [hkj]
      have hint_fin : ∀ (s : Finset (Fin N)) (F : Fin N → ℝ → ℂ),
          (∀ i, Integrable (F i) (volume.restrict (Set.Icc 0 x))) →
          ∫ t in Set.Icc 0 x, ∑ i ∈ s, F i t =
            ∑ i ∈ s, ∫ t in Set.Icc 0 x, F i t := fun s F hF ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hsum_int : Integrable (fun t ↦ ∑ i ∈ s, F i t)
              (volume.restrict (Set.Icc 0 x)) := by
            clear ha ih
            induction s using Finset.induction_on with
            | empty => simp
            | insert b s' hb ih' =>
              simp only [Finset.sum_insert hb]
              exact (hF b).add ih'
          simp only [Finset.sum_insert ha]
          rw [integral_add (hF a) hsum_int, ih]
      let term : Fin N → Fin N → ℝ → ℂ := fun j k t ↦
        if k < j then
          (subIco ℓ N j).indicator (fun _ ↦ (1 : ℂ)) x *
            (subIco ℓ N k).indicator (fun _ ↦ (1 : ℂ)) t *
            volterraExtend ℓ g ((j : ℝ) * (ℓ / N), (k : ℝ) * (ℓ / N))
        else 0
      calc ∫ t in Set.Icc 0 x, (∑ j : Fin N, ∑ k : Fin N, term j k t) * (f : ℝ → ℂ) t
          = ∫ t in Set.Icc 0 x, ∑ k : Fin N, (∑ j : Fin N, term j k t) * (f : ℝ → ℂ) t := by
            refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
            rw [Finset.sum_comm, Finset.sum_mul]
        _ = ∑ k : Fin N, ∫ t in Set.Icc 0 x, (∑ j : Fin N, term j k t) * (f : ℝ → ℂ) t :=
            hint_fin Finset.univ (fun k t ↦ (∑ j : Fin N, term j k t) * (f : ℝ → ℂ) t) hswap
        _ = ∑ k : Fin N, ∑ j : Fin N, ∫ t in Set.Icc 0 x, term j k t * (f : ℝ → ℂ) t := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp_rw [Finset.sum_mul]
            exact hint_fin Finset.univ (fun j t ↦ term j k t * (f : ℝ → ℂ) t) fun j ↦ hswap_j j k
        _ = ∑ j : Fin N, c j * (subIco ℓ N j).indicator (fun _ ↦ (1 : ℂ)) x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hxj : x ∈ subIco ℓ N j
            · rw [Set.indicator_of_mem hxj, mul_one]
              dsimp [c, term]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              split_ifs with hkj
              · simp only [Set.indicator_of_mem hxj, one_mul]
                have hsub : subIco ℓ N k ⊆ Set.Icc 0 x := fun t ht ↦ by
                  have hh : 0 < ℓ / N := div_pos hℓ (Nat.cast_pos.mpr (Fin.pos j))
                  have hle : ((k : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkj
                  exact ⟨le_trans (by positivity) ht.1,
                    le_trans ht.2.le (le_trans (mul_le_mul_of_nonneg_right hle hh.le) hxj.1)⟩
                have hrew : (fun t ↦ (subIco ℓ N k).indicator (fun _ ↦ (1 : ℂ)) t *
                    volterraExtend ℓ g ((j : ℝ) * (ℓ / N), (k : ℝ) * (ℓ / N)) * (f : ℝ → ℂ) t) =
                    (subIco ℓ N k).indicator (fun t ↦
                      volterraExtend ℓ g ((j : ℝ) * (ℓ / N), (k : ℝ) * (ℓ / N)) *
                        (f : ℝ → ℂ) t) := by
                  ext t; by_cases htk : t ∈ subIco ℓ N k <;> simp [htk]
                rw [hrew, ← integral_indicator measurableSet_Icc,
                  Set.indicator_indicator, Set.inter_eq_right.mpr hsub,
                  integral_indicator (hsubIco_meas k), integral_const_mul]
              · simp
            · rw [Set.indicator_of_notMem hxj, mul_zero]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              dsimp [term]
              split_ifs <;> simp [Set.indicator_of_notMem hxj]
    change T f ∈ Submodule.span ℂ (Set.range φ)
    rw [hTeq]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let S := Submodule.span ℂ (Set.range φ)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range φ)
  have hfg_sub : ((LinearMap.range T.toLinearMap).comap S.subtype).FG := IsNoetherian.noetherian _
  have hfg : (LinearMap.range T.toLinearMap).FG := by
    convert hfg_sub.map S.subtype
    exact (Submodule.map_comap_eq_of_le (hrange.trans_eq (Submodule.range_subtype S).symm)).symm
  exact LinearMap.HasFiniteRange.isCompactOperator (LinearMap.hasFiniteRange_iff_range.mpr hfg)

private theorem exists_stepVolterraKernel_close {ℓ : ℝ} (hℓ : 0 < ℓ)
    (g : C(volterraTriangle ℓ, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧
      volterraX1Norm ℓ (volterraExtend ℓ g - stepVolterraKernel ℓ g N) < δ ∧
      volterraXInftyNorm ℓ (volterraExtend ℓ g - stepVolterraKernel ℓ g N) < δ := by
  set η : ℝ := δ / (2 * ℓ)
  have hη : 0 < η := by positivity
  obtain ⟨d, hd, hunif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * ℓ / d) (2 * ℓ * ‖g‖ / δ))
  have hNpos : 0 < N :=
    Nat.cast_pos.mp (lt_of_le_of_lt (le_trans (by positivity) (le_max_left _ _)) hN)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  set h : ℝ := ℓ / N
  have hh : 0 < h := div_pos hℓ hN_real
  have hh_d : 2 * h < d := by
    have h1 := (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_left _ _) hN)
    dsimp [h]; rw [mul_div_assoc', div_lt_iff₀ hN_real]; linarith
  have hh_g : h * ‖g‖ < δ / 2 := by
    have h2 := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hN)
    dsimp [h]; rw [div_mul_eq_mul_div, div_lt_iff₀ hN_real]; linarith
  have hidx : ∀ x ∈ Set.Ico 0 ℓ, ∃ j : Fin N, x ∈ subIco ℓ N j := fun x hx ↦ by
    have hq_nonneg : 0 ≤ x / h := div_nonneg hx.1 hh.le
    have hq_lt : x / h < N := by
      dsimp [h]; rw [div_div_eq_mul_div, div_lt_iff₀ hℓ]; nlinarith [hx.2]
    refine ⟨⟨Nat.floor (x / h), (Nat.floor_lt hq_nonneg).mpr hq_lt⟩, ?_⟩
    change ((Nat.floor (x / h) : ℕ) : ℝ) * h ≤ x ∧ x < (((Nat.floor (x / h) : ℕ) : ℝ) + 1) * h
    exact ⟨(le_div_iff₀ hh).mp (Nat.floor_le hq_nonneg),
      (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)⟩
  have hpt_bound : ∀ {x t : ℝ}, 0 ≤ t → t ≤ x → x < ℓ →
      ‖volterraExtend ℓ g (x, t) - stepVolterraKernel ℓ g N (x, t)‖ₑ ≤
        (if x < t + h then ENNReal.ofReal ‖g‖ else 0) + ENNReal.ofReal η :=
          fun {x t} ht0 htx hxℓ ↦ by
    obtain ⟨j, hj⟩ := hidx x ⟨le_trans ht0 htx, hxℓ⟩
    obtain ⟨k, hk⟩ := hidx t ⟨ht0, lt_of_le_of_lt htx hxℓ⟩
    rw [stepVolterraKernel_apply_of_mem hℓ g N hj hk]
    have hkj_le : k ≤ j := by
      by_contra hlt; push Not at hlt
      have hle : ((j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hj.2, hk.1, mul_le_mul_of_nonneg_right hle hh.le]
    rcases eq_or_lt_of_le hkj_le with rfl | hkj
    · simp only [lt_irrefl, ↓reduceIte, sub_zero]
      have hx_near : x < t + h := by linarith [hj.2, hk.1]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hx_near hn),
        volterraExtend_of_mem g (mem_volterraTriangle.mpr ⟨ht0, htx, hxℓ.le⟩), ← _root_.ofReal_norm]
      exact le_trans (ENNReal.ofReal_le_ofReal (g.norm_coe_le_norm _)) le_self_add
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hkj hn)]
      have hp_mem : (x, t) ∈ volterraTriangle ℓ := mem_volterraTriangle.mpr ⟨ht0, htx, hxℓ.le⟩
      have hjk_mem : ((j : ℝ) * h, (k : ℝ) * h) ∈ volterraTriangle ℓ :=
        mem_volterraTriangle.mpr ⟨by positivity,
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkj.le) hh.le,
          by dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hN_real, mul_comm]
             exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_lt j.2)) hℓ.le⟩
      rw [volterraExtend_of_mem g hp_mem, volterraExtend_of_mem g hjk_mem, ← _root_.ofReal_norm]
      have hdist : dist (⟨(x, t), hp_mem⟩ : volterraTriangle ℓ)
          ⟨((j : ℝ) * h, (k : ℝ) * h), hjk_mem⟩ < d := by
        rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr hj.1), abs_of_nonneg (sub_nonneg.mpr hk.1)]
        exact ⟨by linarith [hj.2], by linarith [hk.2]⟩
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
      rw [← dist_eq_norm]; exact (hunif hdist).le
  have hℓη : ℓ * η = δ / 2 := by dsimp [η]; field_simp [hℓ.ne']
  refine ⟨N, hNpos, ?_, ?_⟩
  · have he1 : volterraX1ENorm ℓ (volterraExtend ℓ g - stepVolterraKernel ℓ g N) ≤
        ENNReal.ofReal (h * ‖g‖ + ℓ * η) := by
      rw [volterraX1ENorm_def]; refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton ℓ))] with t ht htne
      calc ∫⁻ x in Set.Icc t ℓ, ‖(volterraExtend ℓ g - stepVolterraKernel ℓ g N) (x, t)‖ₑ
          ≤ ∫⁻ x in Set.Icc t ℓ,
              ((Set.Icc t (t + h)).indicator (fun _ ↦ ENNReal.ofReal ‖g‖) x +
                ENNReal.ofReal η) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc,
              ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton ℓ))] with x hx hxne
            refine le_trans (hpt_bound ht.1 hx.1 (lt_of_le_of_ne hx.2 hxne)) ?_
            split_ifs with hnear
            · rw [Set.indicator_of_mem (⟨hx.1, hnear.le⟩ : x ∈ Set.Icc t (t + h))]
            · simp
        _ = (∫⁻ x in Set.Icc t ℓ,
              (Set.Icc t (t + h)).indicator (fun _ ↦ ENNReal.ofReal ‖g‖) x) +
            ∫⁻ _x in Set.Icc t ℓ, ENNReal.ofReal η := lintegral_add_right' _ aemeasurable_const
        _ ≤ ENNReal.ofReal (h * ‖g‖) + ENNReal.ofReal (ℓ * η) := by
            refine add_le_add ?_ ?_
            · calc ∫⁻ x in Set.Icc t ℓ,
                    (Set.Icc t (t + h)).indicator (fun _ ↦ ENNReal.ofReal ‖g‖) x
                  ≤ ∫⁻ _x in Set.Icc t (t + h), ENNReal.ofReal ‖g‖ :=
                    le_trans (setLIntegral_le_lintegral _ _)
                      (by rw [lintegral_indicator measurableSet_Icc])
                _ = ENNReal.ofReal (h * ‖g‖) := by
                    simp only [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left]
                    rw [mul_comm, ← ENNReal.ofReal_mul hh.le]
            · simp only [setLIntegral_const, Real.volume_Icc]
              rw [mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr ht.2)]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                (by linarith [ht.1]) hη.le)
        _ = ENNReal.ofReal (h * ‖g‖ + ℓ * η) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    rw [volterraX1Norm_def]
    refine lt_of_le_of_lt (ENNReal.toReal_mono ENNReal.ofReal_ne_top he1) ?_
    rw [ENNReal.toReal_ofReal (by positivity)]; linarith
  · have heinf : volterraXInftyENorm ℓ (volterraExtend ℓ g - stepVolterraKernel ℓ g N) ≤
        ENNReal.ofReal (h * ‖g‖ + ℓ * η) := by
      rw [volterraXInftyENorm_def]; refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton ℓ))] with x hx hxne
      have hxℓ : x < ℓ := lt_of_le_of_ne hx.2 hxne
      calc ∫⁻ t in Set.Icc 0 x, ‖(volterraExtend ℓ g - stepVolterraKernel ℓ g N) (x, t)‖ₑ
          ≤ ∫⁻ t in Set.Icc 0 x,
              ((Set.Icc (x - h) x).indicator (fun _ ↦ ENNReal.ofReal ‖g‖) t +
                ENNReal.ofReal η) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            refine le_trans (hpt_bound ht.1 ht.2 hxℓ) ?_
            split_ifs with hnear
            · rw [Set.indicator_of_mem (⟨by linarith, ht.2⟩ : t ∈ Set.Icc (x - h) x)]
            · simp
        _ = (∫⁻ t in Set.Icc 0 x,
              (Set.Icc (x - h) x).indicator (fun _ ↦ ENNReal.ofReal ‖g‖) t) +
            ∫⁻ _t in Set.Icc 0 x, ENNReal.ofReal η := lintegral_add_right' _ aemeasurable_const
        _ ≤ ENNReal.ofReal (h * ‖g‖) + ENNReal.ofReal (ℓ * η) := by
            refine add_le_add ?_ ?_
            · calc ∫⁻ t in Set.Icc 0 x,
                    (Set.Icc (x - h) x).indicator (fun _ ↦ ENNReal.ofReal ‖g‖) t
                  ≤ ∫⁻ _t in Set.Icc (x - h) x, ENNReal.ofReal ‖g‖ :=
                    le_trans (setLIntegral_le_lintegral _ _)
                      (by rw [lintegral_indicator measurableSet_Icc])
                _ = ENNReal.ofReal (h * ‖g‖) := by
                    simp only [setLIntegral_const, Real.volume_Icc, sub_sub_cancel]
                    rw [mul_comm, ← ENNReal.ofReal_mul hh.le]
            · simp only [setLIntegral_const, Real.volume_Icc, sub_zero]
              rw [mul_comm, ← ENNReal.ofReal_mul hx.1]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx.2 hη.le)
        _ = ENNReal.ofReal (h * ‖g‖ + ℓ * η) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    rw [volterraXInftyNorm_def]
    refine lt_of_le_of_lt (ENNReal.toReal_mono ENNReal.ofReal_ne_top heinf) ?_
    rw [ENNReal.toReal_ofReal (by positivity)]; linarith

/-! ### Compactness of Volterra Integral Operators -/

private theorem volterraOp_norm_lt_of_x1_xInfty_lt {ℓ : ℝ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    {δ : ℝ} (hδ : 0 < δ) (h1 : volterraX1Norm ℓ R < δ) (hinf : volterraXInftyNorm ℓ R < δ) :
    ‖volterraKernelOp ℓ p R hR₁ hRinf‖ < δ := by
  refine lt_of_le_of_lt (norm_volterraKernelOp_le hR₁ hRinf) ?_
  have hθ0 : 0 ≤ 1 / p.toReal := by positivity
  have hθ1 : 0 ≤ 1 - 1 / p.toReal := by
    by_cases htop : p = ∞
    · simp [htop]
    · have hp1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp.out
      linarith [div_le_one_of_le₀ hp1 (by linarith)]
  by_cases hθ0_pos : 0 < 1 / p.toReal
  · have ha0 : 0 ≤ volterraX1Norm ℓ R ^ (1 / p.toReal) :=
      Real.rpow_nonneg (volterraX1Norm_nonneg ℓ R) _
    have hmul : volterraX1Norm ℓ R ^ (1 / p.toReal) * volterraXInftyNorm ℓ R ^ (1 - 1 / p.toReal) <
        δ ^ (1 / p.toReal) * δ ^ (1 - 1 / p.toReal) :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        (Real.rpow_lt_rpow (volterraX1Norm_nonneg ℓ R) h1 hθ0_pos)
        (Real.rpow_le_rpow (volterraXInftyNorm_nonneg ℓ R) hinf.le hθ1)
        ha0 (Real.rpow_pos_of_pos hδ _)
    rwa [← Real.rpow_add hδ, add_sub_cancel, Real.rpow_one] at hmul
  · have hθ0_eq : 1 / p.toReal = 0 := le_antisymm (not_lt.mp hθ0_pos) hθ0
    simp [hθ0_eq, hinf]

/-- A Volterra integral operator `volterraKernelOp ℓ p R hR₁ hRinf` on `L^p[0, ℓ]` (`1 ≤ p ≤ ∞`)
with kernel `R ∈ X₁,₀(ℓ) ∩ X∞,₀(ℓ)` is compact. -/
theorem isCompactOperator_volterraKernelOp {ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    (hR₁₀ : VolterraX1.mkOfMem hR₁ ∈ VolterraX1Zero ℓ)
    (hRinf₀ : VolterraXInfty.mkOfMem hRinf ∈ VolterraXInftyZero ℓ) :
    IsCompactOperator (volterraKernelOp ℓ p R hR₁ hRinf) := by
  by_cases hℓ : 0 < ℓ
  · change volterraKernelOp ℓ p R hR₁ hRinf ∈
      {T : Lp ℂ p (volume.restrict (Set.Icc 0 ℓ)) →L[ℂ] Lp ℂ p (volume.restrict (Set.Icc 0 ℓ)) |
        IsCompactOperator T}
    rw [← isClosed_setOfPred_isCompactOperator.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g, hg1, hginf⟩ := exists_continuous_approx_both hℓ hR₁ hRinf hR₁₀ hRinf₀ (half_pos hε)
    obtain ⟨N, _, hN1, hNinf⟩ := exists_stepVolterraKernel_close hℓ g (half_pos hε)
    let K := stepVolterraKernel ℓ g N
    have hK₁ : MemVolterraX1 ℓ K := memVolterraX1_stepVolterraKernel hℓ g N
    have hKinf : MemVolterraXInfty ℓ K := memVolterraXInfty_stepVolterraKernel hℓ g N
    have hsplit : R - K = (R - volterraExtend ℓ g) + (volterraExtend ℓ g - K) := by ext q; simp
    refine ⟨volterraKernelOp ℓ p K hK₁ hKinf, isCompactOperator_stepVolterraKernel hℓ p g N, ?_⟩
    rw [dist_eq_norm, ← volterraKernelOp_sub hR₁ hRinf hK₁ hKinf]
    refine volterraOp_norm_lt_of_x1_xInfty_lt (hR₁.sub hK₁) (hRinf.sub hKinf) hε ?_ ?_
    · rw [hsplit, volterraX1Norm_def]
      have h1 := ((memVolterraX1_iff _ _).mp (hR₁.sub (memVolterraX1_volterraExtend ℓ g))).2.ne
      have h2 := ((memVolterraX1_iff _ _).mp ((memVolterraX1_volterraExtend ℓ g).sub hK₁)).2.ne
      refine lt_of_le_of_lt (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
        (volterraX1ENorm_add_le
          ((memVolterraX1_iff _ _).mp (hR₁.sub (memVolterraX1_volterraExtend ℓ g))).1)) ?_
      rw [ENNReal.toReal_add h1 h2, ← volterraX1Norm_def, ← volterraX1Norm_def]; linarith
    · rw [hsplit, volterraXInftyNorm_def]
      have h1 := ((memVolterraXInfty_iff _ _).mp
        (hRinf.sub (memVolterraXInfty_volterraExtend ℓ g))).2.ne
      have h2 := ((memVolterraXInfty_iff _ _).mp
        ((memVolterraXInfty_volterraExtend ℓ g).sub hKinf)).2.ne
      refine lt_of_le_of_lt (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
        (volterraXInftyENorm_add_le
          ((memVolterraXInfty_iff _ _).mp
            (hRinf.sub (memVolterraXInfty_volterraExtend ℓ g))).1)) ?_
      rw [ENNReal.toReal_add h1 h2, ← volterraXInftyNorm_def, ← volterraXInftyNorm_def]; linarith
  · rw [volterraKernelOp_eq_zero_of_nonpos (not_lt.mp hℓ) p hR₁ hRinf]
    exact isCompactOperator_zero

/-! ### Spectrum, Quasinilpotence, and Invertibility of `1 ± ℛ` -/

private noncomputable def subIcc (ℓ : ℝ) (N : ℕ) (k : ℕ) : Set ℝ :=
  Set.Icc ((k : ℝ) * (ℓ / N)) (((k : ℝ) + 1) * (ℓ / N))

private theorem exists_partition_block_bound {ℓ : ℝ} (hℓ : 0 < ℓ) {R : ℝ × ℝ → ℂ}
    (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    (hR₁₀ : VolterraX1.mkOfMem hR₁ ∈ VolterraX1Zero ℓ)
    (hRinf₀ : VolterraXInfty.mkOfMem hRinf ∈ VolterraXInftyZero ℓ) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, k < N →
      volterraX1Norm ℓ ((subIcc ℓ N k ×ˢ subIcc ℓ N k).indicator R) < r ∧
      volterraXInftyNorm ℓ ((subIcc ℓ N k ×ˢ subIcc ℓ N k).indicator R) < r := by
  obtain ⟨g₁, hg₁⟩ := exists_approx_continuous_x1 hR₁ hR₁₀ (half_pos hr)
  obtain ⟨g₂, hg₂⟩ := exists_approx_continuous_xInfty hRinf hRinf₀ (half_pos hr)
  set M : ℝ := max ‖g₁‖ ‖g₂‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ℓ * M / r)
  have hNpos : 0 < N := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hN)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hstep : (ℓ / N) * M < r / 2 := by
    rw [div_lt_iff₀ hr] at hN; rw [div_mul_eq_mul_div, div_lt_iff₀ hN_real]; linarith
  have hsub_meas : ∀ k : ℕ, MeasurableSet (subIcc ℓ N k) := fun _ ↦ measurableSet_Icc
  refine ⟨N, hNpos, fun k _ ↦ ⟨?_, ?_⟩⟩
  · let S := subIcc ℓ N k ×ˢ subIcc ℓ N k
    have he1 : volterraX1ENorm ℓ (S.indicator R) ≤
        volterraX1ENorm ℓ (R - volterraExtend ℓ g₁) + ENNReal.ofReal ((ℓ / N) * M) := by
      rw [volterraX1ENorm_def]; refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_lintegral_le_volterraX1ENorm ℓ (R - volterraExtend ℓ g₁)] with t ht ht1
      calc ∫⁻ x in Set.Icc t ℓ, ‖S.indicator R (x, t)‖ₑ
          ≤ ∫⁻ x in Set.Icc t ℓ,
              (‖(R - volterraExtend ℓ g₁) (x, t)‖ₑ +
                (subIcc ℓ N k).indicator (fun _ ↦ ENNReal.ofReal M) x) := by
            refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
            by_cases hmem : (x, t) ∈ S
            · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1,
                show R (x, t) =
                  (R - volterraExtend ℓ g₁) (x, t) + volterraExtend ℓ g₁ (x, t) by simp]
              refine le_trans (eNorm_add_le _ _) (add_le_add_right ?_ _)
              rw [volterraExtend_of_mem g₁ (mem_volterraTriangle.mpr ⟨ht.1, hx.1, hx.2⟩),
                ← _root_.ofReal_norm]
              exact ENNReal.ofReal_le_ofReal
                (le_trans (g₁.norm_coe_le_norm _) (by dsimp [M]; linarith [le_max_left ‖g₁‖ ‖g₂‖]))
            · simp [Set.indicator_of_notMem hmem]
        _ = (∫⁻ x in Set.Icc t ℓ, ‖(R - volterraExtend ℓ g₁) (x, t)‖ₑ) +
              ∫⁻ x in Set.Icc t ℓ, (subIcc ℓ N k).indicator (fun _ ↦ ENNReal.ofReal M) x :=
            lintegral_add_right' _ (measurable_const.indicator (hsub_meas k)).aemeasurable
        _ ≤ volterraX1ENorm ℓ (R - volterraExtend ℓ g₁) + ENNReal.ofReal ((ℓ / N) * M) := by
            refine add_le_add ht1 ?_
            calc ∫⁻ x in Set.Icc t ℓ, (subIcc ℓ N k).indicator (fun _ ↦ ENNReal.ofReal M) x
                ≤ ∫⁻ _x in subIcc ℓ N k, ENNReal.ofReal M :=
                  le_trans (setLIntegral_le_lintegral _ _)
                    (by rw [lintegral_indicator (hsub_meas k) (f := fun _ ↦ ENNReal.ofReal M)])
              _ = ENNReal.ofReal ((ℓ / N) * M) := by
                  simp only [subIcc, setLIntegral_const, Real.volume_Icc]
                  rw [show ((k : ℝ) + 1) * (ℓ / N) - (k : ℝ) * (ℓ / N) = ℓ / N by ring,
                    mul_comm, ← ENNReal.ofReal_mul (div_nonneg hℓ.le hN_real.le)]
    rw [volterraX1Norm_def]
    have h1 := ((memVolterraX1_iff _ _).mp (hR₁.sub (memVolterraX1_volterraExtend ℓ g₁))).2.ne
    refine lt_of_le_of_lt (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨h1, ENNReal.ofReal_ne_top⟩) he1) ?_
    rw [ENNReal.toReal_add h1 ENNReal.ofReal_ne_top, ← volterraX1Norm_def,
      ENNReal.toReal_ofReal (by positivity)]; linarith
  · let S := subIcc ℓ N k ×ˢ subIcc ℓ N k
    have heinf : volterraXInftyENorm ℓ (S.indicator R) ≤
        volterraXInftyENorm ℓ (R - volterraExtend ℓ g₂) + ENNReal.ofReal ((ℓ / N) * M) := by
      rw [volterraXInftyENorm_def]; refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_lintegral_le_volterraXInftyENorm ℓ (R - volterraExtend ℓ g₂)] with x hx ht1
      calc ∫⁻ t in Set.Icc 0 x, ‖S.indicator R (x, t)‖ₑ
          ≤ ∫⁻ t in Set.Icc 0 x,
              (‖(R - volterraExtend ℓ g₂) (x, t)‖ₑ +
                (subIcc ℓ N k).indicator (fun _ ↦ ENNReal.ofReal M) t) := by
            refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
            by_cases hmem : (x, t) ∈ S
            · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.2,
                show R (x, t) =
                  (R - volterraExtend ℓ g₂) (x, t) + volterraExtend ℓ g₂ (x, t) by simp]
              refine le_trans (eNorm_add_le _ _) (add_le_add_right ?_ _)
              rw [volterraExtend_of_mem g₂ (mem_volterraTriangle.mpr ⟨ht.1, ht.2, hx.2⟩),
                ← _root_.ofReal_norm]
              exact ENNReal.ofReal_le_ofReal
                (le_trans (g₂.norm_coe_le_norm _) (by dsimp [M]; linarith [le_max_right ‖g₁‖ ‖g₂‖]))
            · simp [Set.indicator_of_notMem hmem]
        _ = (∫⁻ t in Set.Icc 0 x, ‖(R - volterraExtend ℓ g₂) (x, t)‖ₑ) +
              ∫⁻ t in Set.Icc 0 x, (subIcc ℓ N k).indicator (fun _ ↦ ENNReal.ofReal M) t :=
            lintegral_add_right' _ (measurable_const.indicator (hsub_meas k)).aemeasurable
        _ ≤ volterraXInftyENorm ℓ (R - volterraExtend ℓ g₂) + ENNReal.ofReal ((ℓ / N) * M) := by
            refine add_le_add ht1 ?_
            calc ∫⁻ t in Set.Icc 0 x, (subIcc ℓ N k).indicator (fun _ ↦ ENNReal.ofReal M) t
                ≤ ∫⁻ _t in subIcc ℓ N k, ENNReal.ofReal M :=
                  le_trans (setLIntegral_le_lintegral _ _)
                    (by rw [lintegral_indicator (hsub_meas k) (f := fun _ ↦ ENNReal.ofReal M)])
              _ = ENNReal.ofReal ((ℓ / N) * M) := by
                  simp only [subIcc, setLIntegral_const, Real.volume_Icc]
                  rw [show ((k : ℝ) + 1) * (ℓ / N) - (k : ℝ) * (ℓ / N) = ℓ / N by ring,
                    mul_comm, ← ENNReal.ofReal_mul (div_nonneg hℓ.le hN_real.le)]
    rw [volterraXInftyNorm_def]
    have h1 :=
      ((memVolterraXInfty_iff _ _).mp (hRinf.sub (memVolterraXInfty_volterraExtend ℓ g₂))).2.ne
    refine lt_of_le_of_lt (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨h1, ENNReal.ofReal_ne_top⟩) heinf) ?_
    rw [ENNReal.toReal_add h1 ENNReal.ofReal_ne_top, ← volterraXInftyNorm_def,
      ENNReal.toReal_ofReal (by positivity)]; linarith

private theorem eigenfunction_vanish_of_volterra {ℓ : ℝ} (hℓ : 0 < ℓ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    (hR₁₀ : VolterraX1.mkOfMem hR₁ ∈ VolterraX1Zero ℓ)
    (hRinf₀ : VolterraXInfty.mkOfMem hRinf ∈ VolterraXInftyZero ℓ)
    {μ : ℂ} (hμ : μ ≠ 0) {f : Lp ℂ p (volume.restrict (Set.Icc 0 ℓ))}
    (heig : volterraKernelOp ℓ p R hR₁ hRinf f = μ • f) : f = 0 := by
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  obtain ⟨N, hNpos, hN⟩ := exists_partition_block_bound hℓ hR₁ hRinf hR₁₀ hRinf₀ (half_pos hμ_pos)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  set h : ℝ := ℓ / N
  have hh : 0 < h := div_pos hℓ hN_real
  have hcoe_eig : volterraKernelOpFun R f =ᵐ[volume.restrict (Set.Icc 0 ℓ)]
      fun x ↦ μ * (f : ℝ → ℂ) x := by
    filter_upwards [coeFn_volterraKernelOp hR₁ hRinf f, Lp.coeFn_smul μ f] with x h1 h2
    rw [← h1, heig, h2, Pi.smul_apply, smul_eq_mul]
  have hind : ∀ k : ℕ, k ≤ N →
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 ((k : ℝ) * h))), (f : ℝ → ℂ) t = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hvol : volume (Set.Icc (0 : ℝ) ((0 : ℕ) * h)) = 0 := by
        rw [Nat.cast_zero, zero_mul, Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
      rw [ae_iff, Measure.restrict_eq_zero.mpr hvol]; rfl
    | succ k ih =>
      intro hkN
      have hk_lt : k < N := Nat.lt_of_succ_le hkN
      have ih_k := ih (Nat.le_of_lt hk_lt)
      have hkh_le_ℓ : ((k : ℝ) + 1) * h ≤ ℓ := by
        dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hN_real, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkN) hℓ.le
      let Ik : Set ℝ := subIcc ℓ N k
      let Sk : Set (ℝ × ℝ) := Ik ×ˢ Ik
      have hIk_meas : MeasurableSet Ik := measurableSet_Icc
      have hIk_sub : Ik ⊆ Set.Icc 0 ℓ := fun x hx ↦
        ⟨le_trans (by positivity) hx.1, le_trans hx.2 hkh_le_ℓ⟩
      have hSk₁ : MemVolterraX1 ℓ (Sk.indicator R) := by
        have hR₁' := (memVolterraX1_iff ℓ R).mp hR₁
        refine (memVolterraX1_iff _ _).mpr ⟨?_, lt_of_le_of_lt
          (volterraX1ENorm_mono fun p _ ↦ by by_cases hp : p ∈ Sk <;> simp [hp]) hR₁'.2⟩
        refine ⟨Sk.indicator (hR₁'.1.mk R),
          (hR₁'.1.stronglyMeasurable_mk.measurable.indicator
            (measurableSet_Icc.prod measurableSet_Icc)).stronglyMeasurable, ?_⟩
        filter_upwards [hR₁'.1.ae_eq_mk] with p hp
        by_cases hpS : p ∈ Sk <;> simp [hpS, hp]
      have hSkinf : MemVolterraXInfty ℓ (Sk.indicator R) := by
        have hRinf' := (memVolterraXInfty_iff ℓ R).mp hRinf
        refine (memVolterraXInfty_iff _ _).mpr ⟨?_, lt_of_le_of_lt
          (volterraXInftyENorm_mono fun p _ ↦ by by_cases hp : p ∈ Sk <;> simp [hp]) hRinf'.2⟩
        refine ⟨Sk.indicator (hRinf'.1.mk R),
          (hRinf'.1.stronglyMeasurable_mk.measurable.indicator
            (measurableSet_Icc.prod measurableSet_Icc)).stronglyMeasurable, ?_⟩
        filter_upwards [hRinf'.1.ae_eq_mk] with p hp
        by_cases hpS : p ∈ Sk <;> simp [hpS, hp]
      let fk : Lp ℂ p (volume.restrict (Set.Icc 0 ℓ)) :=
        ((Lp.memLp f).indicator hIk_meas.nullMeasurableSet).toLp (Ik.indicator (f : ℝ → ℂ))
      let Tk := volterraKernelOp ℓ p (Sk.indicator R) hSk₁ hSkinf
      have hTk_eq : Tk fk = μ • fk := by
        refine Lp.ext ((coeFn_volterraKernelOp hSk₁ hSkinf fk).trans ?_)
        refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul μ fk).symm
        filter_upwards [ae_restrict_mem measurableSet_Icc, hcoe_eig,
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hIk_meas.nullMeasurableSet)]
          with x hx hxe hfk
        rw [Pi.smul_apply, smul_eq_mul, hfk]
        by_cases hxIk : x ∈ Ik
        · rw [Set.indicator_of_mem hxIk, ← hxe, volterraKernelOpFun_apply,
          volterraKernelOpFun_apply]
          have hae_left : ∀ᵐ t ∂volume,
              t ∈ Set.Icc (0 : ℝ) ((k : ℝ) * h) → (f : ℝ → ℂ) t = 0 :=
            (ae_restrict_iff' measurableSet_Icc).mp ih_k
          have hae_fk : ∀ᵐ t ∂volume,
              t ∈ Set.Icc 0 ℓ → (fk : ℝ → ℂ) t = Ik.indicator (f : ℝ → ℂ) t :=
            (ae_restrict_iff' measurableSet_Icc).mp
              (MemLp.coeFn_toLp ((Lp.memLp f).indicator hIk_meas.nullMeasurableSet))
          refine setIntegral_congr_ae measurableSet_Icc ?_
          filter_upwards [hae_left, hae_fk] with t htl ht_fk htx
          rw [ht_fk ⟨htx.1, le_trans htx.2 hx.2⟩]
          by_cases ht_le : t ≤ (k : ℝ) * h
          · simp [htl ⟨htx.1, ht_le⟩]
          · push Not at ht_le
            have htIk : t ∈ Ik := ⟨ht_le.le, le_trans htx.2 hxIk.2⟩
            rw [Set.indicator_of_mem (Set.mk_mem_prod hxIk htIk), Set.indicator_of_mem htIk]
        · rw [Set.indicator_of_notMem hxIk, mul_zero, volterraKernelOpFun_apply]
          exact setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ by
            rw [Set.indicator_of_notMem (fun h : (x, t) ∈ Sk ↦ hxIk h.1), zero_mul]
      have hTk_norm : ‖Tk‖ < ‖μ‖ / 2 :=
        volterraOp_norm_lt_of_x1_xInfty_lt hSk₁ hSkinf (half_pos hμ_pos)
          (hN k hk_lt).1 (hN k hk_lt).2
      have hfk_zero : fk = 0 := by
        by_contra hfk_ne
        have hfk_pos : 0 < ‖fk‖ := norm_pos_iff.mpr hfk_ne
        have h1 : ‖μ‖ * ‖fk‖ ≤ ‖Tk‖ * ‖fk‖ := by
          calc ‖μ‖ * ‖fk‖ = ‖μ • fk‖ := (norm_smul μ fk).symm
            _ = ‖Tk fk‖ := by rw [hTk_eq]
            _ ≤ ‖Tk‖ * ‖fk‖ := Tk.le_opNorm fk
        nlinarith
      have hae_Ik : ∀ᵐ t ∂(volume.restrict Ik), (f : ℝ → ℂ) t = 0 := by
        have h1 : (fk : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 ℓ)] 0 := by
          rw [hfk_zero]; exact Lp.coeFn_zero ℂ p (volume.restrict (Set.Icc 0 ℓ))
        have h2 : (fk : ℝ → ℂ) =ᵐ[volume.restrict Ik] Ik.indicator (f : ℝ → ℂ) :=
          ae_mono (Measure.restrict_mono hIk_sub le_rfl)
            (MemLp.coeFn_toLp ((Lp.memLp f).indicator hIk_meas.nullMeasurableSet))
        have h3 : (fk : ℝ → ℂ) =ᵐ[volume.restrict Ik] 0 :=
          ae_mono (Measure.restrict_mono hIk_sub le_rfl) h1
        have h4 : Ik.indicator (f : ℝ → ℂ) =ᵐ[volume.restrict Ik] 0 := h2.symm.trans h3
        rw [Filter.EventuallyEq, ae_restrict_iff' hIk_meas] at h4
        rw [ae_restrict_iff' hIk_meas]
        filter_upwards [h4] with t ht htIk
        have := ht htIk; rwa [Set.indicator_of_mem htIk] at this
      have hunion : Set.Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) * h) =
          Set.Icc (0 : ℝ) ((k : ℝ) * h) ∪ Ik := by
        ext t; simp only [Nat.cast_add, Nat.cast_one, Set.mem_Icc, Set.mem_union, Ik, subIcc, h]
        constructor
        · rintro ⟨h0, h1⟩
          rcases le_total t ((k : ℝ) * (ℓ / N)) with hle | hge
          · exact Or.inl ⟨h0, hle⟩
          · exact Or.inr ⟨hge, h1⟩
        · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
          · exact ⟨h0, by linarith [mul_nonneg (Nat.cast_nonneg k) hh.le]⟩
          · exact ⟨le_trans (by positivity) h0, h1⟩
      rw [hunion, ae_restrict_union_iff (Set.Icc (0 : ℝ) ((k : ℝ) * h)) Ik]
      exact ⟨ih_k, hae_Ik⟩
  have hℓ_eq : (N : ℝ) * h = ℓ := by dsimp [h]; exact mul_div_cancel₀ ℓ hN_real.ne'
  have hall := hind N le_rfl
  rw [hℓ_eq] at hall
  change (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 ℓ)] 0 at hall
  exact Lp.ext (hall.trans (Lp.coeFn_zero ℂ p (volume.restrict (Set.Icc 0 ℓ))).symm)

/-- The spectrum of a Volterra integral operator `volterraKernelOp ℓ p R hR₁ hRinf` with kernel
`R ∈ X₁,₀(ℓ) ∩ X∞,₀(ℓ)` is contained in `{0}`. -/
theorem spectrum_volterraKernelOp_subset_zero {ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    (hR₁₀ : VolterraX1.mkOfMem hR₁ ∈ VolterraX1Zero ℓ)
    (hRinf₀ : VolterraXInfty.mkOfMem hRinf ∈ VolterraXInftyZero ℓ) :
    spectrum ℂ (volterraKernelOp ℓ p R hR₁ hRinf) ⊆ {0} := by
  intro μ hμ
  rw [Set.mem_singleton_iff]
  by_contra hμ0
  by_cases hℓ : 0 < ℓ
  · have hc : IsCompactOperator (volterraKernelOp ℓ p R hR₁ hRinf) :=
      isCompactOperator_volterraKernelOp (p := p) hR₁ hRinf hR₁₀ hRinf₀
    have hev := (hc.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hev
    obtain ⟨f, hf_mem, hf_ne⟩ := hev
    rw [Module.End.mem_eigenspace_iff] at hf_mem
    exact hf_ne (eigenfunction_vanish_of_volterra hℓ hR₁ hRinf hR₁₀ hRinf₀ hμ0 hf_mem)
  · rw [volterraKernelOp_eq_zero_of_nonpos (not_lt.mp hℓ) p hR₁ hRinf] at hμ
    rw [spectrum.mem_iff] at hμ
    have hsub : Subsingleton (Lp ℂ p (volume.restrict (Set.Icc 0 ℓ))) := by
      refine ⟨fun f g ↦ Lp.ext ?_⟩
      have hvol : volume (Set.Icc 0 ℓ) = 0 := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_of_nonpos (by linarith [not_lt.mp hℓ])
      rw [Filter.EventuallyEq, ae_iff]; simp [Measure.restrict_eq_zero.mpr hvol]
    have hsub_op : Subsingleton (Lp ℂ p (volume.restrict (Set.Icc 0 ℓ)) →L[ℂ]
        Lp ℂ p (volume.restrict (Set.Icc 0 ℓ))) :=
      ⟨fun A B ↦ ContinuousLinearMap.ext fun f ↦ Subsingleton.elim _ _⟩
    exact hμ ⟨⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩

/-- For `0 < ℓ`, the spectrum of `volterraKernelOp ℓ p R hR₁ hRinf` with kernel
`R ∈ X₁,₀(ℓ) ∩ X∞,₀(ℓ)` is equal to `{0}`. -/
theorem spectrum_volterraKernelOp_eq_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    (hR₁₀ : VolterraX1.mkOfMem hR₁ ∈ VolterraX1Zero ℓ)
    (hRinf₀ : VolterraXInfty.mkOfMem hRinf ∈ VolterraXInftyZero ℓ) :
    spectrum ℂ (volterraKernelOp ℓ p R hR₁ hRinf) = {0} := by
  have hsub := spectrum_volterraKernelOp_subset_zero (p := p) hR₁ hRinf hR₁₀ hRinf₀
  have h1_ne : (memLp_const (1 : ℂ)).toLp (fun _ : ℝ ↦ (1 : ℂ)) ≠
      (0 : Lp ℂ p (volume.restrict (Set.Icc 0 ℓ))) := by
    intro h0
    have hae : (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[volume.restrict (Set.Icc 0 ℓ)] 0 :=
      (MemLp.coeFn_toLp (memLp_const (1 : ℂ))).symm.trans
        (h0 ▸ Lp.coeFn_zero ℂ p (volume.restrict (Set.Icc 0 ℓ)))
    have hnull : volume (Set.Icc 0 ℓ) = 0 := by
      rw [Filter.EventuallyEq, ae_iff, show {a : ℝ | ¬(1 : ℂ) = (0 : ℝ → ℂ) a} = Set.univ by
        ext x; simp, Measure.restrict_apply_univ] at hae
      exact hae
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at hnull
    linarith
  have : Nontrivial (Lp ℂ p (volume.restrict (Set.Icc 0 ℓ))) := ⟨⟨_, 0, h1_ne⟩⟩
  exact Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨spectrum.nonempty (volterraKernelOp ℓ p R hR₁ hRinf),
      fun z hz ↦ Set.mem_singleton_iff.mp (hsub hz)⟩

/-- A Volterra integral operator with kernel in `X₁,₀(ℓ) ∩ X∞,₀(ℓ)` is a Volterra operator. -/
theorem isVolterraOperator_volterraKernelOp {ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    (hR₁₀ : VolterraX1.mkOfMem hR₁ ∈ VolterraX1Zero ℓ)
    (hRinf₀ : VolterraXInfty.mkOfMem hRinf ∈ VolterraXInftyZero ℓ) :
    (volterraKernelOp ℓ p R hR₁ hRinf).IsVolterraOperator :=
  ⟨isCompactOperator_volterraKernelOp (p := p) hR₁ hRinf hR₁₀ hRinf₀,
   spectrum_volterraKernelOp_subset_zero (p := p) hR₁ hRinf hR₁₀ hRinf₀⟩

/-- A Volterra integral operator with kernel in `X₁,₀(ℓ) ∩ X∞,₀(ℓ)` is quasinilpotent. -/
theorem isQuasinilpotent_volterraKernelOp {ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    (hR₁₀ : VolterraX1.mkOfMem hR₁ ∈ VolterraX1Zero ℓ)
    (hRinf₀ : VolterraXInfty.mkOfMem hRinf ∈ VolterraXInftyZero ℓ) :
    IsQuasinilpotent (volterraKernelOp ℓ p R hR₁ hRinf) :=
  (isVolterraOperator_volterraKernelOp (p := p) hR₁ hRinf hR₁₀ hRinf₀).isQuasinilpotent

/-- For any Volterra integral operator `ℛ` with kernel in `X₁,₀(ℓ) ∩ X∞,₀(ℓ)`, `1 + ℛ` is
invertible in `ℬ(L^p[0, ℓ])`. -/
theorem isUnit_one_add_volterraKernelOp {ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    (hR₁₀ : VolterraX1.mkOfMem hR₁ ∈ VolterraX1Zero ℓ)
    (hRinf₀ : VolterraXInfty.mkOfMem hRinf ∈ VolterraXInftyZero ℓ) :
    IsUnit (1 + volterraKernelOp ℓ p R hR₁ hRinf) := by
  have h := (isQuasinilpotent_volterraKernelOp (p := p) hR₁ hRinf hR₁₀ hRinf₀).neg.isUnit_one_sub
  rwa [sub_neg_eq_add] at h

/-- For any Volterra integral operator `ℛ` with kernel in `X₁,₀(ℓ) ∩ X∞,₀(ℓ)`, `1 - ℛ` is
invertible in `ℬ(L^p[0, ℓ])`. -/
theorem isUnit_one_sub_volterraKernelOp {ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ × ℝ → ℂ} (hR₁ : MemVolterraX1 ℓ R) (hRinf : MemVolterraXInfty ℓ R)
    (hR₁₀ : VolterraX1.mkOfMem hR₁ ∈ VolterraX1Zero ℓ)
    (hRinf₀ : VolterraXInfty.mkOfMem hRinf ∈ VolterraXInftyZero ℓ) :
    IsUnit (1 - volterraKernelOp ℓ p R hR₁ hRinf) :=
  (isQuasinilpotent_volterraKernelOp (p := p) hR₁ hRinf hR₁₀ hRinf₀).isUnit_one_sub

/-! ### Positive and Negative Witnesses -/

/-- The classical Volterra integration operator `(Vf)(x) = ∫_0^x f(t) dt` (constant kernel `1` on
`[0, 1]`) is a Volterra operator on `L^p[0, 1]` for every `1 ≤ p ≤ ∞`. -/
theorem isVolterraOperator_const_one_unitIcc (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (volterraKernelOp 1 p (volterraExtend 1 (ContinuousMap.const _ 1))
      (memVolterraX1_volterraExtend 1 (ContinuousMap.const _ 1))
      (memVolterraXInfty_volterraExtend 1 (ContinuousMap.const _ 1))).IsVolterraOperator := by
  have h1 : VolterraX1.mkOfMem (memVolterraX1_volterraExtend 1 (ContinuousMap.const _ 1)) =
      VolterraX1.ofContinuous 1 (ContinuousMap.const _ 1) :=
    VolterraX1.ext_ae
      ((VolterraX1.coeFn_mkOfMem _).trans (VolterraX1.coeFn_ofContinuous 1 _).symm)
  have hinf :
      VolterraXInfty.mkOfMem (memVolterraXInfty_volterraExtend 1 (ContinuousMap.const _ 1)) =
      VolterraXInfty.ofContinuous 1 (ContinuousMap.const _ 1) :=
    VolterraXInfty.ext_ae
      ((VolterraXInfty.coeFn_mkOfMem _).trans (VolterraXInfty.coeFn_ofContinuous 1 _).symm)
  exact isVolterraOperator_volterraKernelOp (p := p)
    (memVolterraX1_volterraExtend 1 (ContinuousMap.const _ 1))
    (memVolterraXInfty_volterraExtend 1 (ContinuousMap.const _ 1))
    (h1 ▸ const_mem_volterraX1Zero 1 1) (hinf ▸ const_mem_volterraXInftyZero 1 1)

/-- The identity operator on `EuclideanSpace ℂ (Fin 2)` has eigenvalue `1` and is therefore not a
Volterra operator. -/
theorem not_isVolterraOperator_id_euclideanFin2 :
    ¬ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).IsVolterraOperator := by
  intro h
  have h1 : (1 : ℂ) ∈ spectrum ℂ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [spectrum.mem_iff]; simp
  have h0 : (1 : ℂ) ∈ ({0} : Set ℂ) := h.spectrum_subset_zero h1
  simp at h0

end MeasureTheory
