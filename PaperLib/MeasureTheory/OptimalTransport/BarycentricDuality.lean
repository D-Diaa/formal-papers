module

public import PaperLib.MeasureTheory.OptimalTransport.WeakTransport
public import PaperLib.MeasureTheory.Measure.Barycenter
public import PaperLib.Probability.ConvexOrder.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Analysis.Convex.NonconvexEnvelope
import PaperLib.MeasureTheory.Constructions.FilippovSelection
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.Probability.Kernel.ProbabilityMeasure
import TauCeti.Topology.Semicontinuity.CompactInfimum
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sion
import Mathlib.Topology.TietzeExtension

/-!
# Barycentric Weak Transport Duality and Compact Strassen Equivalence

This module develops primal attainment, strong Kantorovich duality, barycentric norm duality, and
compact Strassen martingale coupling characterization for weak optimal transport on compact Polish
spaces and compact subsets of real normed spaces.
-/

public section

noncomputable section

open ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

namespace MeasureTheory

/-! ### Weak-dual embedding of probability measures and Jensen's inequality -/

section WeakDualAndJensen

private local instance instLocallyConvexSpaceWeakDual (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakBilin.locallyConvexSpace

private lemma nonempty_of_probabilityMeasure {Y : Type*} [MeasurableSpace Y]
    (ν : ProbabilityMeasure Y) : Nonempty Y := by
  by_contra h; rw [not_nonempty_iff] at h
  simpa [Set.univ_eq_empty_iff.2 h] using (measure_univ : (ν : Measure Y) Set.univ = 1)

private lemma continuous_integral_prob {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (ψ : Y →ᵇ ℝ) :
    Continuous fun p : ProbabilityMeasure Y ↦ ∫ y, ψ y ∂(p : Measure Y) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψ

private def toWeakDualBC {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (p : ProbabilityMeasure Y) : WeakDual ℝ (Y →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ y, f y ∂(p : Measure Y)
      map_add' := fun f g ↦ integral_add (f.integrable _) (g.integrable _)
      map_smul' := fun c f ↦ integral_const_mul c f }
    1 fun f ↦ by simpa [one_mul] using f.norm_integral_le_norm _

private lemma continuous_toWeakDualBC {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] : Continuous (toWeakDualBC (Y := Y)) :=
  WeakDual.continuous_of_continuous_eval continuous_integral_prob

private lemma injective_toWeakDualBC {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [HasOuterApproxClosed Y] [BorelSpace Y] :
    Function.Injective (toWeakDualBC (Y := Y)) := fun p q h ↦
  (ProbabilityMeasure.toFiniteMeasure_isEmbedding Y).injective <|
    FiniteMeasure.ext_of_forall_integral_eq fun f ↦ by
      simp only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
      exact congrArg (fun φ : WeakDual ℝ (Y →ᵇ ℝ) ↦ φ f) h

private def probMix {Y : Type*} [MeasurableSpace Y] (a b : ℝ≥0) (hab : a + b = 1)
    (p₁ p₂ : ProbabilityMeasure Y) : ProbabilityMeasure Y :=
  ⟨(a : ℝ≥0∞) • (p₁ : Measure Y) + (b : ℝ≥0∞) • (p₂ : Measure Y), ⟨by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]; exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hab⟩⟩

private lemma integral_probMix {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (a b : ℝ≥0) (p₁ p₂ : Measure Y) {g : Y → F} (hg₁ : Integrable g p₁)
    (hg₂ : Integrable g p₂) :
    ∫ y, g y ∂((a : ℝ≥0∞) • p₁ + (b : ℝ≥0∞) • p₂) =
      (a : ℝ) • ∫ y, g y ∂p₁ + (b : ℝ) • ∫ y, g y ∂p₂ := by
  rw [integral_add_measure (hg₁.smul_measure ENNReal.coe_ne_top)
    (hg₂.smul_measure ENNReal.coe_ne_top), integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.coe_toReal]

private lemma probMix_map_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : Measurable f) (a b : ℝ≥0) (hab : a + b = 1) {p₁ p₂ : ProbabilityMeasure X}
    {μ : ProbabilityMeasure Y} (h₁ : p₁.map f = μ) (h₂ : p₂.map f = μ) :
    (probMix a b hab p₁ p₂).map f = μ := ProbabilityMeasure.toMeasure_injective <| by
  ext s hs
  have hab' : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hab
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hs,
    show (probMix a b hab p₁ p₂ : Measure X) =
      (a : ℝ≥0∞) • (p₁ : Measure X) + (b : ℝ≥0∞) • (p₂ : Measure X) from rfl,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [← Measure.map_apply hf hs, ← ProbabilityMeasure.toMeasure_map, h₁,
    ← Measure.map_apply hf hs, ← ProbabilityMeasure.toMeasure_map, h₂, ← add_mul, hab', one_mul]

private lemma toWeakDualBC_probMix {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (a b : ℝ≥0) (hab : a + b = 1) (p₁ p₂ : ProbabilityMeasure Y) :
    toWeakDualBC (probMix a b hab p₁ p₂) =
      (a : ℝ) • toWeakDualBC p₁ + (b : ℝ) • toWeakDualBC p₂ :=
  DFunLike.ext _ _ fun f ↦ integral_probMix a b _ _ (f.integrable _) (f.integrable _)

private lemma clm_prod_split {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (L : (E × ℝ) →L[ℝ] ℝ) (z : E) (t : ℝ) :
    L (z, t) = L.comp (ContinuousLinearMap.inl ℝ E ℝ) z + L (0, 1) * t := by
  rw [show (z, t) = (z, 0) + t • ((0 : E), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, smul_eq_mul, mul_comm t _]; rfl

private lemma jensen_barycenterProbMeasure {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [MeasurableSpace Y] [HasOuterApproxClosed Y] [BorelSpace Y]
    [OpensMeasurableSpace (ProbabilityMeasure Y)] {f : ProbabilityMeasure Y → ℝ≥0∞}
    (hf_lsc : LowerSemicontinuous f)
    (hf_conv : ∀ (p₁ p₂ : ProbabilityMeasure Y) (a b : ℝ≥0) (hab : a + b = 1),
      f (probMix a b hab p₁ p₂) ≤ (a : ℝ≥0∞) * f p₁ + (b : ℝ≥0∞) * f p₂)
    (Γ : ProbabilityMeasure (ProbabilityMeasure Y)) :
    f (ProbabilityMeasure.barycenterProbMeasure Γ) ≤ ∫⁻ p, f p ∂(Γ : Measure _) := by
  by_cases htop : ∫⁻ p, f p ∂(Γ : Measure _) = ∞; · rw [htop]; exact le_top
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | _; · exact _root_.zero_le
  let epi : Set (WeakDual ℝ (Y →ᵇ ℝ) × ℝ) :=
    {z | ∃ p : ProbabilityMeasure Y, z.1 = toWeakDualBC p ∧ 0 ≤ z.2 ∧ f p ≤ ENNReal.ofReal z.2}
  have h_ae_lt := ae_lt_top hf_lsc.measurable htop
  have hepi_conv : Convex ℝ epi := fun ⟨_, t₁⟩ ⟨p₁, hp₁, _, hf₁⟩ ⟨_, t₂⟩ ⟨p₂, hp₂, _, hf₂⟩
      a b ha hb hab ↦ by
    let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
    refine ⟨probMix a' b' (Subtype.ext hab) p₁ p₂,
      by rw [toWeakDualBC_probMix a' b' (Subtype.ext hab) p₁ p₂, ← hp₁, ← hp₂]; rfl,
      by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; positivity,
      (hf_conv p₁ p₂ a' b' (Subtype.ext hab)).trans ?_⟩
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha,
      ENNReal.ofReal_mul hb]; gcongr <;> exact (ENNReal.ofReal_eq_coe_nnreal _).symm.le
  have hepi_closed : IsClosed epi := by
    have h_eq : epi = Prod.map toWeakDualBC id ''
        ({q : ProbabilityMeasure Y × ℝ | 0 ≤ q.2} ∩ {q | f q.1 ≤ ENNReal.ofReal q.2}) := by
      ext ⟨Λ, t⟩; exact ⟨fun ⟨p, h1, h2, h3⟩ ↦ ⟨(p, t), ⟨h2, h3⟩, Prod.ext h1.symm rfl⟩,
        fun ⟨⟨p, _⟩, ⟨h2, h3⟩, h⟩ ↦ by cases h; exact ⟨p, rfl, h2, h3⟩⟩
    have hcl : IsClosed ({q : ProbabilityMeasure Y × ℝ | 0 ≤ q.2} ∩
        {q | f q.1 ≤ ENNReal.ofReal q.2}) :=
      (isClosed_le continuous_const continuous_snd).inter <| isOpen_compl_iff.1 <|
        isOpen_iff_mem_nhds.2 fun ⟨p₀, t₀⟩ hnot ↦ by
          obtain ⟨r₀, htr₀, hr₀f⟩ := exists_between (lt_of_not_ge (show ¬ f p₀ ≤ _ from hnot))
          have hr₀_top : r₀ ≠ ∞ := (hr₀f.trans_le le_top).ne
          have ht₀_lt : t₀ < r₀.toReal := by
            by_contra! hle; exact htr₀.not_ge <|
              ENNReal.ofReal_toReal hr₀_top ▸ ENNReal.ofReal_le_ofReal hle
          exact Filter.mem_of_superset (prod_mem_nhds (hf_lsc p₀ r₀ hr₀f)
            (isOpen_Iio.mem_nhds ht₀_lt)) fun ⟨_, t⟩ ⟨hp, ht⟩ ↦ not_le_of_gt <|
              (ENNReal.ofReal_toReal hr₀_top ▸ ENNReal.ofReal_le_ofReal ht.le).trans_lt hp
    exact h_eq ▸ ((continuous_toWeakDualBC.isClosedEmbedding injective_toWeakDualBC).prodMap
      IsClosedEmbedding.id).isClosed_iff_image_isClosed.1 hcl
  have hr_top : r ≠ ∞ := (hr.trans_le le_top).ne
  obtain ⟨L, u, hLu, hLepi⟩ := geometric_hahn_banach_point_closed
    (x := (toWeakDualBC (ProbabilityMeasure.barycenterProbMeasure Γ), r.toReal))
    hepi_conv hepi_closed fun ⟨p, hp, _, hfp⟩ ↦ by
      rw [← injective_toWeakDualBC hp, ENNReal.ofReal_toReal hr_top] at hfp
      exact absurd (hr.trans_le hfp) (lt_irrefl _)
  let L₁ := L.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ (Y →ᵇ ℝ)) ℝ); let α := L (0, 1)
  obtain ⟨ψ, hψ⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ (Y →ᵇ ℝ)) L₁
  have hL₁_eq (p : ProbabilityMeasure Y) : L₁ (toWeakDualBC p) = ∫ y, ψ y ∂(p : Measure Y) := by
    rw [← hψ]; rfl
  have h_ineq (p : ProbabilityMeasure Y) {t : ℝ} (ht : 0 ≤ t) (hfp : f p ≤ ENNReal.ofReal t) :
      u < ∫ y, ψ y ∂(p : Measure Y) + α * t := by
    have h := hLepi (toWeakDualBC p, t) ⟨p, rfl, ht, hfp⟩; rwa [clm_prod_split, hL₁_eq] at h
  have hα_nonneg : 0 ≤ α := by
    by_contra! hα; obtain ⟨p₀, hp₀⟩ := h_ae_lt.exists
    let t₀ := max (f p₀).toReal ((u - ∫ y, ψ y ∂(p₀ : Measure Y) - 1) / α)
    have := h_ineq p₀ (t := t₀) (ENNReal.toReal_nonneg.trans (le_max_left _ _))
      ((ENNReal.ofReal_toReal hp₀.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    have := mul_comm α t₀ ▸ (div_le_iff_of_neg hα).1 (le_max_right _ _); linarith
  have h_bary := ProbabilityMeasure.integral_barycenterProbMeasure Γ ψ
  have h_int_ψ : Integrable (fun p : ProbabilityMeasure Y ↦ ∫ y, ψ y ∂(p : Measure Y))
      (Γ : Measure _) := Integrable.of_bound (continuous_integral_prob ψ).aestronglyMeasurable
    ‖ψ‖ (Eventually.of_forall fun p ↦ ψ.norm_integral_le_norm _)
  rcases hα_nonneg.eq_or_lt' with hα0 | hα_pos
  · have h_ge : u ≤ ∫ y, ψ y ∂(ProbabilityMeasure.barycenterProbMeasure Γ : Measure Y) := by
      rw [h_bary, ← show ∫ _ : ProbabilityMeasure Y, u ∂(Γ : Measure _) = u by simp]
      refine integral_mono_ae (integrable_const u) h_int_ψ (h_ae_lt.mono fun p hp ↦ ?_)
      have := h_ineq p ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hp.ne])
      rw [hα0, zero_mul, add_zero] at this; exact this.le
    dsimp only [α] at hα0; rw [clm_prod_split L, hL₁_eq, hα0, zero_mul, add_zero] at hLu; linarith
  · let g : ProbabilityMeasure Y → ℝ := fun p ↦ max 0 ((u - ∫ y, ψ y ∂(p : Measure Y)) / α)
    have hg_int : Integrable g (Γ : Measure _) := Integrable.of_bound (continuous_const.max
      ((continuous_const.sub (continuous_integral_prob ψ)).div_const α)).aestronglyMeasurable
      (max 0 ((u + ‖ψ‖) / α)) (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        have := neg_le_of_abs_le (ψ.norm_integral_le_norm (p : Measure Y))
        exact max_le (le_max_left _ _)
          ((div_le_div_of_nonneg_right (by linarith) hα_pos.le).trans (le_max_right _ _)))
    have hr_lt_int : r.toReal < ∫ p : ProbabilityMeasure Y, g p ∂(Γ : Measure _) := by
      rw [clm_prod_split L, hL₁_eq] at hLu
      have h_eq : (u - ∫ y, ψ y ∂(ProbabilityMeasure.barycenterProbMeasure Γ : Measure Y)) / α =
          ∫ p : ProbabilityMeasure Y, (u - ∫ y, ψ y ∂(p : Measure Y)) / α ∂(Γ : Measure _) := by
        rw [h_bary, integral_div, integral_sub (integrable_const u) h_int_ψ, integral_const]; simp
      exact (h_eq ▸ ((lt_div_iff₀' hα_pos).2 (by linarith))).trans_le <| integral_mono_ae
        (((integrable_const u).sub h_int_ψ).div_const α) hg_int (Eventually.of_forall fun _ ↦
          le_max_right _ _)
    calc r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr_top).symm
      _ ≤ ENNReal.ofReal (∫ p, g p ∂(Γ : Measure _)) := ENNReal.ofReal_le_ofReal hr_lt_int.le
      _ = ∫⁻ p, ENNReal.ofReal (g p) ∂(Γ : Measure _) :=
          ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ ↦ le_max_left _ _)
      _ ≤ ∫⁻ p, f p ∂(Γ : Measure _) := lintegral_mono fun p ↦ by
          by_cases hp : f p = ∞; · rw [hp]; exact le_top
          have := h_ineq p ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hp])
          exact (ENNReal.ofReal_le_ofReal (max_le ENNReal.toReal_nonneg
            ((div_le_iff₀' hα_pos).2 (by linarith)))).trans (ENNReal.ofReal_toReal hp).le

end WeakDualAndJensen

/-! ### Primal attainment for weak optimal transport on compact Polish spaces -/

section PrimalAttainment

/-- Convexity of a weak transport cost functional $C : X \to \mathcal{M}_+(Y) \to [0, \infty]$
in its probability-measure argument. -/
def IsWeakCostConvex {X Y : Type*} [MeasurableSpace Y] (C : X → Measure Y → ℝ≥0∞) : Prop :=
  ∀ (x : X) (p₁ p₂ : Measure Y), IsProbabilityMeasure p₁ → IsProbabilityMeasure p₂ →
    ∀ (a b : ℝ≥0), a + b = 1 →
      C x ((a : ℝ≥0∞) • p₁ + (b : ℝ≥0∞) • p₂) ≤ (a : ℝ≥0∞) * C x p₁ + (b : ℝ≥0∞) * C x p₂

/-- Defining universal quantification formula for `MeasureTheory.IsWeakCostConvex`. -/
theorem isWeakCostConvex_def {X Y : Type*} [MeasurableSpace Y] (C : X → Measure Y → ℝ≥0∞) :
    IsWeakCostConvex C = (∀ (x : X) (p₁ p₂ : Measure Y), IsProbabilityMeasure p₁ →
      IsProbabilityMeasure p₂ → ∀ (a b : ℝ≥0), a + b = 1 →
        C x ((a : ℝ≥0∞) • p₁ + (b : ℝ≥0∞) • p₂) ≤ (a : ℝ≥0∞) * C x p₁ + (b : ℝ≥0∞) * C x p₂) :=
  by rfl

/-- Logical equivalence characterization of `MeasureTheory.IsWeakCostConvex`. -/
@[simp, grind =]
theorem isWeakCostConvex_iff {X Y : Type*} [MeasurableSpace Y] {C : X → Measure Y → ℝ≥0∞} :
    IsWeakCostConvex C ↔ ∀ (x : X) (p₁ p₂ : Measure Y), IsProbabilityMeasure p₁ →
      IsProbabilityMeasure p₂ → ∀ (a b : ℝ≥0), a + b = 1 →
        C x ((a : ℝ≥0∞) • p₁ + (b : ℝ≥0∞) • p₂) ≤ (a : ℝ≥0∞) * C x p₁ + (b : ℝ≥0∞) * C x p₂ :=
  by exact Iff.rfl

private lemma samplingKernel_comp_eq_barycenterMeasure {Y : Type*} [MeasurableSpace Y]
    (Γ : Measure (ProbabilityMeasure Y)) :
    TauCeti.Probability.samplingKernel Y ∘ₘ Γ = Measure.barycenterMeasure Γ := by
  ext s hs; rw [Measure.bind_apply hs (TauCeti.Probability.samplingKernel Y).aemeasurable,
    Measure.barycenterMeasure_apply Γ hs]; simp only [TauCeti.Probability.samplingKernel_apply]

section CompactPolish
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [PolishSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]

private lemma exists_isMarkovKernel_le_of_barycenterProbMeasure {C : X → Measure Y → ℝ≥0∞}
    (hC_lsc : LowerSemicontinuous (fun q : X × ProbabilityMeasure Y ↦ C q.1 (q.2 : Measure Y)))
    (hC_conv : IsWeakCostConvex C) {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (M : ProbabilityMeasure (X × ProbabilityMeasure Y)) (hfst : M.map Prod.fst = μ)
    (hbary : ProbabilityMeasure.barycenterProbMeasure (M.map Prod.snd) = ν) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ κ ∘ₘ (μ : Measure X) = (ν : Measure Y) ∧
      ∫⁻ x, C x (κ x) ∂(μ : Measure X) ≤
        ∫⁻ q : X × ProbabilityMeasure Y, C q.1 (q.2 : Measure Y) ∂(M : Measure _) := by
  have _ : Nonempty (ProbabilityMeasure Y) := ⟨ν⟩
  let γ : Kernel X (ProbabilityMeasure Y) := (M : Measure _).condKernel
  have hM_coup : TauCeti.IsCoupling (M : Measure _) (μ : Measure X) (M.map Prod.snd).toMeasure :=
    ⟨by rw [Measure.fst, ← ProbabilityMeasure.toMeasure_map M, hfst],
     by rw [Measure.snd, ProbabilityMeasure.toMeasure_map]⟩
  let κ : Kernel X Y := TauCeti.Probability.samplingKernel Y ∘ₖ γ
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · rw [← Measure.comp_assoc, hM_coup.condKernel_comp, samplingKernel_comp_eq_barycenterMeasure,
      ← ProbabilityMeasure.coe_barycenterProbMeasure, hbary]
  · calc ∫⁻ x, C x (κ x) ∂(μ : Measure X)
        ≤ ∫⁻ x, (∫⁻ p : ProbabilityMeasure Y, C x (p : Measure Y) ∂(γ x)) ∂(μ : Measure X) :=
          lintegral_mono fun x ↦ by
            let Γx : ProbabilityMeasure (ProbabilityMeasure Y) := ⟨γ x, inferInstance⟩
            have hκx : κ x = (ProbabilityMeasure.barycenterProbMeasure Γx : Measure Y) := by
              change TauCeti.Probability.samplingKernel Y ∘ₘ γ x = _
              rw [samplingKernel_comp_eq_barycenterMeasure,
                ProbabilityMeasure.coe_barycenterProbMeasure]; rfl
            exact hκx ▸ jensen_barycenterProbMeasure (hC_lsc.comp (continuous_const.prodMk
              continuous_id)) (fun p₁ p₂ a b hab ↦ hC_conv x _ _ inferInstance inferInstance a b
                hab) Γx
      _ = ∫⁻ q : X × ProbabilityMeasure Y, C q.1 (q.2 : Measure Y) ∂((μ : Measure X) ⊗ₘ γ) :=
          (Measure.lintegral_compProd hC_lsc.measurable).symm
      _ = ∫⁻ q : X × ProbabilityMeasure Y, C q.1 (q.2 : Measure Y) ∂(M : Measure _) := by
          rw [hM_coup.compProd_condKernel]

/-- Lifted variational representation over probability measures on $X \times \mathcal{P}(Y)$ with
first marginal $\mu$ and barycenter $\nu$. -/
theorem weakTransportCost_eq_iInf_barycenterProbMeasure {C : X → Measure Y → ℝ≥0∞}
    (hC_lsc : LowerSemicontinuous (fun q : X × ProbabilityMeasure Y ↦ C q.1 (q.2 : Measure Y)))
    (hC_conv : IsWeakCostConvex C) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    weakTransportCost C (μ : Measure X) (ν : Measure Y) =
      ⨅ (M : ProbabilityMeasure (X × ProbabilityMeasure Y)) (_ : M.map Prod.fst = μ)
        (_ : ProbabilityMeasure.barycenterProbMeasure (M.map Prod.snd) = ν),
        ∫⁻ q : X × ProbabilityMeasure Y, C q.1 (q.2 : Measure Y) ∂(M : Measure _) := by
  have _ : Nonempty (ProbabilityMeasure Y) := ⟨ν⟩
  refine le_antisymm (le_iInf fun M ↦ le_iInf fun hfst ↦ le_iInf fun hbary ↦ ?_)
    (le_weakTransportCost fun κ hM hκ ↦ ?_)
  · obtain ⟨κ, _, hκ, hle⟩ :=
      exists_isMarkovKernel_le_of_barycenterProbMeasure hC_lsc hC_conv M hfst hbary
    exact (weakTransportCost_le_lintegral κ hκ C).trans hle
  · let _ := hM; let Φ : X → X × ProbabilityMeasure Y := fun x ↦ (x, Kernel.probabilityMeasure κ x)
    have hΦ : Measurable Φ := measurable_id.prodMk (Kernel.measurable_probabilityMeasure κ)
    let M : ProbabilityMeasure (X × ProbabilityMeasure Y) := μ.map Φ
    have hfst : M.map Prod.fst = μ := ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map measurable_fst hΦ]; simp [Φ, Function.comp_def]
    have hbary : ProbabilityMeasure.barycenterProbMeasure (M.map Prod.snd) = ν := by
      refine ProbabilityMeasure.toMeasure_injective ?_; ext s hs
      rw [ProbabilityMeasure.coe_barycenterProbMeasure, ← samplingKernel_comp_eq_barycenterMeasure,
        ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map measurable_snd hΦ,
        Measure.bind_apply hs (TauCeti.Probability.samplingKernel Y).aemeasurable,
        lintegral_map ((TauCeti.Probability.samplingKernel Y).measurable_coe hs)
          (measurable_snd.comp hΦ), ← hκ, Measure.bind_apply hs κ.aemeasurable]
      exact lintegral_congr_ae (Eventually.of_forall fun x ↦ by
        simp [Φ, TauCeti.Probability.samplingKernel_apply, Kernel.probabilityMeasure_toMeasure])
    have hcost : ∫⁻ q : X × ProbabilityMeasure Y, C q.1 (q.2 : Measure Y) ∂(M : Measure _) =
        ∫⁻ x, C x (κ x) ∂(μ : Measure X) := by
      rw [ProbabilityMeasure.toMeasure_map, lintegral_map hC_lsc.measurable hΦ]
      exact lintegral_congr_ae (Eventually.of_forall fun x ↦ by
        simp [Φ, Kernel.probabilityMeasure_toMeasure])
    exact (iInf_le_of_le M <| iInf_le_of_le hfst <| iInf_le _ hbary).trans_eq hcost

/-- Primal attainment for weak optimal transport on compact Polish spaces. -/
theorem exists_isMarkovKernel_weakTransportCost_eq {C : X → Measure Y → ℝ≥0∞}
    (hC_lsc : LowerSemicontinuous (fun q : X × ProbabilityMeasure Y ↦ C q.1 (q.2 : Measure Y)))
    (hC_conv : IsWeakCostConvex C) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ κ ∘ₘ (μ : Measure X) = (ν : Measure Y) ∧
      ∫⁻ x, C x (κ x) ∂(μ : Measure X) = weakTransportCost C (μ : Measure X) (ν : Measure Y) := by
  have _ : Nonempty (ProbabilityMeasure Y) := ⟨ν⟩
  let S : Set (ProbabilityMeasure (X × ProbabilityMeasure Y)) :=
    {M | M.map Prod.fst = μ ∧ ProbabilityMeasure.barycenterProbMeasure (M.map Prod.snd) = ν}
  have hS_ne : S.Nonempty := ⟨μ.prod (diracProba ν),
    ProbabilityMeasure.toMeasure_injective (by
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]; simp),
    by rw [show (μ.prod (diracProba ν)).map Prod.snd = diracProba ν from
        ProbabilityMeasure.toMeasure_injective (by
          rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]; simp),
        ProbabilityMeasure.barycenterProbMeasure_dirac]⟩
  have hS_compact : IsCompact S := ((isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst)
    continuous_const).inter (isClosed_eq (ProbabilityMeasure.continuous_barycenterProbMeasure.comp
      (ProbabilityMeasure.continuous_map continuous_snd)) continuous_const)).isCompact
  let _ : MetricSpace (X × ProbabilityMeasure Y) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨M, hM_mem, hM_min⟩ := TauCeti.exists_lintegral_eq_iInf hS_ne hS_compact hC_lsc
  have hM_eq : ∫⁻ q : X × ProbabilityMeasure Y, C q.1 (q.2 : Measure Y) ∂(M : Measure _) =
      weakTransportCost C (μ : Measure X) (ν : Measure Y) := by
    rw [weakTransportCost_eq_iInf_barycenterProbMeasure hC_lsc hC_conv μ ν, hM_min]
    exact le_antisymm (le_iInf fun M' ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ iInf_le _ (⟨M', h1, h2⟩ :
      S)) (le_iInf fun M' ↦ iInf_le_of_le M'.1 <| iInf_le_of_le M'.2.1 <| iInf_le _ M'.2.2)
  obtain ⟨κ, hM_k, hκ_comp, hle⟩ :=
    exists_isMarkovKernel_le_of_barycenterProbMeasure hC_lsc hC_conv M hM_mem.1 hM_mem.2
  exact ⟨κ, hM_k, hκ_comp,
    le_antisymm (hle.trans_eq hM_eq) (weakTransportCost_le_lintegral κ hκ_comp C)⟩

/-- Coupling-disintegration attainment for weak optimal transport on compact Polish spaces. -/
theorem exists_isCoupling_weakTransportCost_eq [Nonempty Y] {C : X → Measure Y → ℝ≥0∞}
    (hC_lsc : LowerSemicontinuous (fun q : X × ProbabilityMeasure Y ↦ C q.1 (q.2 : Measure Y)))
    (hC_conv : IsWeakCostConvex C) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    ∃ (π : Measure (X × Y)) (hπ : TauCeti.IsCoupling π (μ : Measure X) (ν : Measure Y)),
      ∫⁻ x, C x (@Measure.condKernel _ _ _ _ _ _ π hπ.isFiniteMeasure x) ∂(μ : Measure X) =
        weakTransportCost C (μ : Measure X) (ν : Measure Y) := by
  obtain ⟨κ, hM, hκ, hopt⟩ := exists_isMarkovKernel_weakTransportCost_eq hC_lsc hC_conv μ ν
  let _ := hM
  have hπ : TauCeti.IsCoupling ((μ : Measure X) ⊗ₘ κ) (μ : Measure X) (ν : Measure Y) :=
    (TauCeti.isCoupling_compProd_iff (μ : Measure X) κ).2 hκ
  exact ⟨(μ : Measure X) ⊗ₘ κ, hπ, (lintegral_congr_ae ((((hπ.ae_eq_condKernel_iff_compProd_eq
    κ).2 rfl).symm).mono fun x hx ↦ congrArg (C x) hx)).trans hopt⟩

end CompactPolish

end PrimalAttainment

/-! ### Strong Kantorovich duality via Sion's minimax theorem -/

section StrongDuality

private lemma lowerSemicontinuous_ereal_add_coe {α : Type*} [TopologicalSpace α]
    {f : α → EReal} {g : α → ℝ} (hf : LowerSemicontinuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hg : Continuous g) : LowerSemicontinuous fun x ↦ f x + (g x : EReal) := fun x r hr ↦ by
  cases r with
  | bot => exact Eventually.of_forall fun y ↦ (EReal.bot_lt_coe _).trans_le (le_add_of_nonneg_left
      (hf_nn y))
  | top => exact absurd hr (not_lt_of_ge le_top)
  | coe r₀ =>
    obtain ⟨s, hs₁, hs₂⟩ : ∃ s : ℝ, r₀ - g x < s ∧ (s : EReal) < f x := by
      by_cases htop : f x = ⊤
      · exact ⟨r₀ - g x + 1, by linarith, htop ▸ EReal.coe_lt_top _⟩
      · have hfx := (EReal.coe_toReal htop (lt_of_lt_of_le (EReal.bot_lt_coe 0)
          (hf_nn x)).ne').symm
        dsimp only at hr; rw [gt_iff_lt, hfx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hr
        exact ⟨(r₀ - g x + (f x).toReal) / 2, by linarith,
          hfx ▸ EReal.coe_lt_coe_iff.2 (by rw [EReal.toReal_coe] at *; linarith)⟩
    filter_upwards [hf x s hs₂, (isOpen_lt (continuous_const (y := r₀ - s)) hg).mem_nhds
      (sub_lt_iff_lt_add'.2 (by linarith))] with y hy₁ hy₂
    exact ((EReal.coe_lt_coe_iff.2 (sub_lt_iff_lt_add'.1 hy₂)).trans_eq
      (EReal.coe_add s (g y))).trans_le (add_le_add hy₁.le le_rfl)

private lemma coe_ennreal_iSup {ι : Type*} [Nonempty ι] (f : ι → ℝ≥0∞) :
    ((⨆ i, f i : ℝ≥0∞) : EReal) = ⨆ i, (f i : EReal) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 (le_iSup _ i))
  by_contra! hlt
  have h0 : (0 : EReal) ≤ ⨆ i, (f i : EReal) :=
    (EReal.coe_ennreal_nonneg _).trans (le_iSup (fun i ↦ (f i : EReal)) (Classical.arbitrary ι))
  have h_eq : (⨆ i, (f i : EReal)) = (ENNReal.ofReal (⨆ i, (f i : EReal)).toReal : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (EReal.toReal_nonneg h0),
      EReal.coe_toReal hlt.ne_top (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0).ne']
  exact absurd (EReal.coe_ennreal_le_coe_ennreal_iff.2 <| iSup_le fun i ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.1 <| h_eq ▸ le_iSup (fun j ↦ (f j : EReal)) i)
    (not_le_of_gt (h_eq ▸ hlt))

private lemma exists_lt_coe_ennreal_iSup_add {A : ℕ → ℝ≥0∞} {r : ℝ≥0∞} (hr : r ≠ ∞) {b : ℝ}
    (hlt : (r : EReal) < ((⨆ n, A n : ℝ≥0∞) : EReal) + (b : EReal)) :
    ∃ n : ℕ, (r : EReal) < ((A n : ℝ≥0∞) : EReal) + (b : EReal) := by
  by_cases hneg : r.toReal - b < 0
  · exact ⟨0, lt_of_lt_of_le (by
      rw [← EReal.coe_ennreal_toReal hr, ← EReal.coe_zero, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith) (add_le_add (EReal.coe_ennreal_nonneg (A 0)) le_rfl)⟩
  · push Not at hneg
    have hlt' : ENNReal.ofReal (r.toReal - b) < ⨆ n, A n := by
      by_contra! hle; have h2 := EReal.coe_ennreal_le_coe_ennreal_iff.2 hle
      rw [EReal.coe_ennreal_ofReal, max_eq_left hneg, EReal.coe_sub, EReal.le_sub_iff_add_le
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
        EReal.coe_ennreal_toReal hr] at h2; exact absurd h2 (not_le_of_gt hlt)
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt'; refine ⟨n, ?_⟩
    by_cases hAn : A n = ∞
    · rw [hAn, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact EReal.coe_ennreal_toReal hr ▸ EReal.coe_lt_top r.toReal
    · have := (ENNReal.ofReal_lt_iff_lt_toReal hneg hAn).1 hn
      rw [← EReal.coe_ennreal_toReal hr, ← EReal.coe_ennreal_toReal hAn, ← EReal.coe_add,
        EReal.coe_lt_coe_iff]; linarith

private def lscApproxReal {Ω : Type*} [PseudoMetricSpace Ω] (f : Ω → ℝ≥0∞) (n : ℕ) : Ω →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (TauCeti.lscApproxAux f n)
    (TauCeti.continuous_lscApproxAux f n) n fun x ↦
      (Real.norm_of_nonneg (TauCeti.lscApproxAux_nonneg f n x)).symm ▸
        TauCeti.lscApproxAux_le_natCast f n x

private lemma lscApproxReal_integral_eq {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (f : Ω → ℝ≥0∞) (n : ℕ) (μ : Measure Ω) :
    (∫⁻ x, (TauCeti.lscApprox f n x : ℝ≥0∞) ∂μ).toReal = ∫ x, (lscApproxReal f n) x ∂μ := by
  rw [BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change ((TauCeti.lscApprox f n x : ℝ≥0) : ℝ) = TauCeti.lscApproxAux f n x
  rw [TauCeti.lscApprox_apply, Real.coe_toNNReal _ (TauCeti.lscApproxAux_nonneg _ _ _)]

private lemma lscApproxReal_lintegral_ne_top {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    (f : Ω → ℝ≥0∞) (n : ℕ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∫⁻ x, (TauCeti.lscApprox f n x : ℝ≥0∞) ∂μ ≠ ∞ :=
  ((lintegral_mono fun x ↦ (TauCeti.coe_lscApprox_apply f n x).symm ▸
    (ENNReal.ofReal_le_ofReal (TauCeti.lscApproxAux_le_natCast _ _ _)).trans_eq (by simp)).trans_eq
    (lintegral_const _)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_lt_top _ _)) |>.ne

private def shiftedWeakCTransform {X Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (C : X → Measure Y → ℝ≥0∞) (ψ : Y →ᵇ ℝ) (x : X) : ℝ≥0∞ :=
  ⨅ p : ProbabilityMeasure Y, C x (p : Measure Y) + ENNReal.ofReal (‖ψ‖ - ∫ y, ψ y ∂(p : Measure Y))

private lemma coe_shiftedWeakCTransform {X Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (C : X → Measure Y → ℝ≥0∞) (ψ : Y →ᵇ ℝ) (x : X) :
    (shiftedWeakCTransform C ψ x : EReal) = weakCTransform C ψ x + (‖ψ‖ : EReal) := by
  have hw_eq : weakCTransform C ψ x = ⨅ p : ProbabilityMeasure Y,
      (C x (p : Measure Y) : EReal) - ((∫ y, ψ y ∂(p : Measure Y) : ℝ) : EReal) :=
    (weakCTransform_apply C ψ x).trans <| le_antisymm
      (le_iInf fun p ↦ iInf_le_of_le (p : Measure Y) <| iInf_le_of_le inferInstance <| iInf_le _
        (ψ.integrable _))
      (le_iInf fun p ↦ le_iInf fun hp ↦ le_iInf fun _ ↦ iInf_le _ (⟨p, hp⟩ : ProbabilityMeasure Y))
  have h_sub_neg (z : EReal) : z - ((-‖ψ‖ : ℝ) : EReal) = z + (‖ψ‖ : EReal) := by
    cases z <;> simp [sub_eq_add_neg]
  rw [shiftedWeakCTransform, EReal.coe_ennreal_iInf, hw_eq, ← h_sub_neg, ← EReal.iInf_sub_coe]
  refine iInf_congr fun p ↦ ?_
  have hnn : 0 ≤ ‖ψ‖ - ∫ y, ψ y ∂(p : Measure Y) := by
    linarith [le_trans (le_abs_self _) (ψ.norm_integral_le_norm (p : Measure Y))]
  by_cases htop : C x (p : Measure Y) = ∞
  · simp [htop, sub_eq_add_neg, EReal.top_add_of_ne_bot]
  · rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hnn,
      ← EReal.coe_ennreal_toReal htop, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1; ring

private lemma lowerSemicontinuous_shiftedCost {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {C : X → Measure Y → ℝ≥0∞}
    (hC_lsc : LowerSemicontinuous (fun q : X × ProbabilityMeasure Y ↦ C q.1 (q.2 : Measure Y)))
    (ψ : Y →ᵇ ℝ) : LowerSemicontinuous fun q : X × ProbabilityMeasure Y ↦
      C q.1 (q.2 : Measure Y) + ENNReal.ofReal (‖ψ‖ - ∫ y, ψ y ∂(q.2 : Measure Y)) :=
  hC_lsc.add (ENNReal.continuous_ofReal.comp
    (continuous_const.sub ((continuous_integral_prob ψ).comp continuous_snd))).lowerSemicontinuous

private lemma lowerSemicontinuous_shiftedWeakCTransform {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {C : X → Measure Y → ℝ≥0∞}
    (hC_lsc : LowerSemicontinuous (fun q : X × ProbabilityMeasure Y ↦ C q.1 (q.2 : Measure Y)))
    (ψ : Y →ᵇ ℝ) : LowerSemicontinuous (shiftedWeakCTransform C ψ) :=
  ((lowerSemicontinuous_shiftedCost hC_lsc ψ).comp continuous_swap).iInf_of_compactSpace

private lemma exists_measurable_ae_shiftedWeakCTransform_eq {X Y : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] {C : X → Measure Y → ℝ≥0∞}
    (hC_lsc : LowerSemicontinuous (fun q : X × ProbabilityMeasure Y ↦ C q.1 (q.2 : Measure Y)))
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (ψ : Y →ᵇ ℝ) :
    ∃ γ : X → ProbabilityMeasure Y, Measurable γ ∧
      ∀ᵐ x ∂(μ : Measure X), shiftedWeakCTransform C ψ x =
        C x (γ x : Measure Y) + ENNReal.ofReal (‖ψ‖ - ∫ y, ψ y ∂(γ x : Measure Y)) := by
  have _ := nonempty_of_probabilityMeasure ν; have _ : Nonempty (ProbabilityMeasure Y) := ⟨ν⟩
  have hG_lsc := lowerSemicontinuous_shiftedCost hC_lsc ψ
  obtain ⟨γ, hm, hae⟩ := exists_measurable_ae_mem_of_measurableSet_graph (μ : Measure X)
    (Φ := fun x ↦ {p : ProbabilityMeasure Y |
      C x (p : Measure Y) + ENNReal.ofReal (‖ψ‖ - ∫ y, ψ y ∂(p : Measure Y)) ≤
        shiftedWeakCTransform C ψ x})
    (measurableSet_le hG_lsc.measurable
      ((lowerSemicontinuous_shiftedWeakCTransform hC_lsc ψ).measurable.comp measurable_fst))
    (Eventually.of_forall fun x ↦ by
      obtain ⟨p₀, _, hp₀⟩ := ((hG_lsc.comp ((continuous_const (y := x)).prodMk
        continuous_id)).lowerSemicontinuousOn univ).exists_isMinOn univ_nonempty isCompact_univ
      refine ⟨p₀, ?_⟩
      change C x (p₀ : Measure Y) + ENNReal.ofReal (‖ψ‖ - ∫ y, ψ y ∂(p₀ : Measure Y)) ≤
        shiftedWeakCTransform C ψ x
      rw [shiftedWeakCTransform]
      exact le_iInf fun p ↦ hp₀ (mem_univ p))
  exact ⟨γ, hm, hae.mono fun x hx ↦ le_antisymm (iInf_le _ (γ x)) hx⟩

private lemma lscApproxReal_sub_norm_admissible {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (C : X → Measure Y → ℝ≥0∞) (ψ : Y →ᵇ ℝ) (n : ℕ) (x : X) (p : Measure Y)
    [IsProbabilityMeasure p] (_ : Integrable ψ p) :
    ENNReal.ofReal ((lscApproxReal (shiftedWeakCTransform C ψ) n -
      BoundedContinuousFunction.const X ‖ψ‖) x + ∫ y, ψ y ∂p) ≤ C x p := by
  have hle_p := (TauCeti.ofReal_lscApproxAux_le (shiftedWeakCTransform C ψ) n x).trans
    (iInf_le _ (⟨p, ‹_›⟩ : ProbabilityMeasure Y))
  change ENNReal.ofReal _ ≤ C x p + ENNReal.ofReal (‖ψ‖ - ∫ y, ψ y ∂p) at hle_p
  by_cases hCtop : C x p = ∞; · rw [hCtop]; exact le_top
  have hnn : 0 ≤ ‖ψ‖ - ∫ y, ψ y ∂p := by
    linarith [le_trans (le_abs_self _) (ψ.norm_integral_le_norm p)]
  rw [← ENNReal.ofReal_toReal hCtop, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hnn,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hnn)] at hle_p
  rw [← ENNReal.ofReal_toReal hCtop, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
  change TauCeti.lscApproxAux (shiftedWeakCTransform C ψ) n x - ‖ψ‖ + ∫ y, ψ y ∂p ≤
    (C x p).toReal; linarith

private lemma lscApproxReal_sub_norm_sum_eq {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    (C : X → Measure Y → ℝ≥0∞) (ψ : Y →ᵇ ℝ) (n : ℕ)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    ((∫⁻ x, (TauCeti.lscApprox (shiftedWeakCTransform C ψ) n x : ℝ≥0∞)
        ∂(μ : Measure X) : ℝ≥0∞) : EReal) + ((∫ y, ψ y ∂(ν : Measure Y) - ‖ψ‖ : ℝ) : EReal) =
    ((∫ x, (lscApproxReal (shiftedWeakCTransform C ψ) n -
        BoundedContinuousFunction.const X ‖ψ‖) x ∂(μ : Measure X) +
      ∫ y, ψ y ∂(ν : Measure Y) : ℝ) : EReal) := by
  let g := lscApproxReal (shiftedWeakCTransform C ψ) n
  let c := BoundedContinuousFunction.const X ‖ψ‖
  have hint_g : ∫ x, (g - c) x ∂(μ : Measure X) =
      (∫⁻ x, (TauCeti.lscApprox (shiftedWeakCTransform C ψ) n x : ℝ≥0∞)
        ∂(μ : Measure X)).toReal - ‖ψ‖ := by
    change ∫ x, (g x - c x) ∂(μ : Measure X) = _
    rw [integral_sub (g.integrable _) (c.integrable _)]
    change (∫ x, g x ∂(μ : Measure X)) - ∫ x, c x ∂(μ : Measure X) = _
    rw [← lscApproxReal_integral_eq (shiftedWeakCTransform C ψ) n (μ : Measure X)]; simp [c]
  rw [← EReal.coe_ennreal_toReal (lscApproxReal_lintegral_ne_top _ n (μ : Measure X)),
    ← EReal.coe_add, hint_g]; congr 1; ring

section StrongDualityCompactPolish
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [PolishSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- Strong Kantorovich duality for weak optimal transport in weak $C$-transform form on compact
Polish spaces. -/
theorem weakTransportCost_eq_sSup_weakCTransform {C : X → Measure Y → ℝ≥0∞}
    (hC_lsc : LowerSemicontinuous (fun q : X × ProbabilityMeasure Y ↦ C q.1 (q.2 : Measure Y)))
    (hC_conv : IsWeakCostConvex C) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    (weakTransportCost C (μ : Measure X) (ν : Measure Y) : EReal) =
      ⨆ (ψ : Y →ᵇ ℝ),
        ((∫⁻ x, (weakCTransform C ψ x + (‖ψ‖ : EReal)).toENNReal ∂(μ : Measure X) : ℝ≥0∞) :
          EReal) + ((∫ y, ψ y ∂(ν : Measure Y) - ‖ψ‖ : ℝ) : EReal) := by
  have _ := nonempty_of_probabilityMeasure ν; have _ : Nonempty (ProbabilityMeasure Y) := ⟨ν⟩
  let Z := X × ProbabilityMeasure Y
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hRHS_eq (ψ : Y →ᵇ ℝ) :
      (fun x ↦ (weakCTransform C ψ x + (‖ψ‖ : EReal)).toENNReal) = shiftedWeakCTransform C ψ :=
    funext fun x ↦ by rw [← coe_shiftedWeakCTransform C ψ x, EReal.toENNReal_coe]
  refine le_antisymm ?_ (iSup_le fun ψ ↦ by
    rw [hRHS_eq ψ, TauCeti.lintegral_eq_iSup_lintegral_lscApprox
      (lowerSemicontinuous_shiftedWeakCTransform hC_lsc ψ) (μ : Measure X), coe_ennreal_iSup,
      ← EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    refine iSup_le fun n ↦ ?_
    rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
      lscApproxReal_sub_norm_sum_eq C ψ n μ ν]
    let φ := lscApproxReal (shiftedWeakCTransform C ψ) n - BoundedContinuousFunction.const X ‖ψ‖
    have hweak := ofReal_add_integral_le_weakTransportCost (φ.integrable (μ : Measure X))
      (ψ.integrable (ν : Measure Y)) fun x p _ hψp ↦ lscApproxReal_sub_norm_admissible C ψ n x p hψp
    by_cases hneg : ∫ x, φ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y) ≤ 0
    · exact (EReal.coe_le_coe_iff.2 hneg).trans (EReal.coe_ennreal_nonneg _)
    · push Not at hneg; have h' := EReal.coe_ennreal_le_coe_ennreal_iff.2 hweak
      rwa [EReal.coe_ennreal_ofReal, max_eq_left (le_of_lt hneg)] at h')
  let cFun : Z → ℝ≥0∞ := fun q ↦ C q.1 (q.2 : Measure Y)
  let bn : ℕ → (Z →ᵇ ℝ) := fun n ↦ lscApproxReal cFun n
  let J : (Y →ᵇ ℝ) →L[ℝ] (Z →ᵇ ℝ) := LinearMap.mkContinuous
    ({ toFun := fun ψ ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun q : Z ↦ ∫ y, ψ y ∂(q.2 : Measure Y)) ((continuous_integral_prob ψ).comp continuous_snd)
        ‖ψ‖ fun q ↦ ψ.norm_integral_le_norm (q.2 : Measure Y)
       map_add' := fun ψ₁ ψ₂ ↦ by ext q; simp [integral_add (ψ₁.integrable _) (ψ₂.integrable _)]
       map_smul' := fun c ψ ↦ by ext q; simp [integral_const_mul c ψ] } : (Y →ᵇ ℝ) →ₗ[ℝ] (Z →ᵇ ℝ))
    1 fun ψ ↦ by rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg ψ)]; exact fun q ↦
      ψ.norm_integral_le_norm (q.2 : Measure Y)
  let L : WeakDual ℝ (Z →ᵇ ℝ) → (Y →ᵇ ℝ) → EReal := fun Λ ψ ↦
    (⨆ n : ℕ, ((max 0 (Λ (bn n)) : ℝ) : EReal)) +
      ((∫ y, ψ y ∂(ν : Measure Y) - Λ (J ψ) : ℝ) : EReal)
  let Kμ : Set (ProbabilityMeasure Z) := {M | M.map Prod.fst = μ}
  let Xset : Set (WeakDual ℝ (Z →ᵇ ℝ)) := toWeakDualBC '' Kμ
  have hKμ_ne : Kμ.Nonempty := ⟨μ.prod (diracProba ν),
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
      exact Measure.fst_prod⟩
  have hX_compact : IsCompact Xset := (isClosed_eq (ProbabilityMeasure.continuous_map
    continuous_fst) continuous_const).isCompact.image continuous_toWeakDualBC
  have hX_conv : Convex ℝ Xset := by
    rintro _ ⟨M₁, hM₁, rfl⟩ _ ⟨M₂, hM₂, rfl⟩ a b ha hb hab
    exact ⟨probMix ⟨a, ha⟩ ⟨b, hb⟩ (Subtype.ext hab) M₁ M₂,
      probMix_map_eq measurable_fst _ _ _ hM₁ hM₂, toWeakDualBC_probMix _ _ _ _ _⟩
  have h_lsc_X : ∀ ψ ∈ (Set.univ : Set (Y →ᵇ ℝ)), LowerSemicontinuousOn (fun Λ ↦ L Λ ψ) Xset :=
    fun ψ _ ↦ (lowerSemicontinuous_ereal_add_coe (lowerSemicontinuous_iSup fun n ↦
      (continuous_coe_real_ereal.comp (continuous_const.max
        (WeakDual.eval_continuous (bn n)))).lowerSemicontinuous) (fun _ ↦ le_iSup_of_le 0 (by simp))
      (continuous_const.sub (WeakDual.eval_continuous (J ψ)))).lowerSemicontinuousOn Xset
  have h_qcv_X : ∀ ψ ∈ (Set.univ : Set (Y →ᵇ ℝ)), QuasiconvexOn ℝ Xset (fun Λ ↦ L Λ ψ) := by
    intro ψ _ r Λ₁ ⟨hΛ₁, hr₁⟩ Λ₂ ⟨hΛ₂, hr₂⟩ a b ha hb hab; refine ⟨hX_conv hΛ₁ hΛ₂ ha hb hab, ?_⟩
    cases r with
    | bot =>
      have h0 : ((∫ y, ψ y ∂(ν : Measure Y) - Λ₁ (J ψ) : ℝ) : EReal) ≤ L Λ₁ ψ :=
        le_add_of_nonneg_left (le_iSup_of_le 0 (by simp))
      exact absurd (lt_of_lt_of_le (EReal.bot_lt_coe _) (h0.trans hr₁)) (lt_irrefl _)
    | top => exact le_top
    | coe r₀ =>
      rw [← EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
      refine iSup_le fun n ↦ ?_
      rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
      have h1 := (add_le_add (le_iSup _ n) le_rfl).trans hr₁
      have h2 := (add_le_add (le_iSup _ n) le_rfl).trans hr₂
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2 ⊢
      have hmax : max 0 ((a • Λ₁ + b • Λ₂) (bn n)) ≤
          a * max 0 (Λ₁ (bn n)) + b * max 0 (Λ₂ (bn n)) := max_le (by positivity)
        (by change a * Λ₁ (bn n) + b * Λ₂ (bn n) ≤ _
            nlinarith [le_max_right (0 : ℝ) (Λ₁ (bn n)), le_max_right (0 : ℝ) (Λ₂ (bn n))])
      have hJ : (a • Λ₁ + b • Λ₂) (J ψ) = a * Λ₁ (J ψ) + b * Λ₂ (J ψ) := rfl
      rw [hJ]
      nlinarith [show r₀ = (a + b) * r₀ by rw [hab, one_mul],
        show ∫ y, ψ y ∂(ν : Measure Y) = (a + b) * ∫ y, ψ y ∂(ν : Measure Y) by rw [hab, one_mul]]
  have hSup_split (Λ : WeakDual ℝ (Z →ᵇ ℝ)) :
      (⨆ n : ℕ, ((max 0 (Λ (bn n)) : ℝ) : EReal)) = ⊤ ∨
        ∃ c : ℝ, (⨆ n : ℕ, ((max 0 (Λ (bn n)) : ℝ) : EReal)) = (c : EReal) :=
    (em _).elim Or.inl fun h ↦ Or.inr ⟨_, (EReal.coe_toReal h
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) (le_iSup_of_le 0 (by simp))).ne').symm⟩
  have h_usc_Y : ∀ Λ ∈ Xset, UpperSemicontinuousOn (fun ψ ↦ L Λ ψ) Set.univ := fun Λ _ ↦ by
    rcases hSup_split Λ with htop | ⟨c, hceq⟩
    · simp only [L, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact upperSemicontinuousOn_const
    · have hInt := ContinuousLinearMap.continuous (toWeakDualBC ν : StrongDual ℝ (Y →ᵇ ℝ))
      exact (show (fun ψ : Y →ᵇ ℝ ↦ L Λ ψ) = fun ψ ↦ ((c + (∫ y, ψ y ∂(ν : Measure Y) -
          Λ (J ψ)) : ℝ) : EReal) from funext fun ψ ↦ by
        dsimp only [L]; rw [hceq, ← EReal.coe_add]).symm ▸ (continuous_coe_real_ereal.comp
          (continuous_const.add (hInt.sub (Λ.continuous.comp
            J.continuous)))).continuousOn.upperSemicontinuousOn
  have h_qcc_Y : ∀ Λ ∈ Xset, QuasiconcaveOn ℝ (Set.univ : Set (Y →ᵇ ℝ)) (fun ψ ↦ L Λ ψ) := by
    rintro Λ _ r ψ₁ ⟨-, hr₁⟩ ψ₂ ⟨-, hr₂⟩ a b ha hb hab; refine ⟨mem_univ _, ?_⟩
    rcases hSup_split Λ with htop | ⟨c, hceq⟩
    · simp only [L, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hr₁ ⊢; exact hr₁
    · have haff : ∫ y, (a • ψ₁ + b • ψ₂) y ∂(ν : Measure Y) - Λ (J (a • ψ₁ + b • ψ₂)) =
          a * (∫ y, ψ₁ y ∂(ν : Measure Y) - Λ (J ψ₁)) +
            b * (∫ y, ψ₂ y ∂(ν : Measure Y) - Λ (J ψ₂)) := by
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          map_add, map_smul]
        rw [integral_add ((ψ₁.integrable _).const_mul a) ((ψ₂.integrable _).const_mul b),
          integral_const_mul, integral_const_mul]; ring
      simp only [L, hceq, ← EReal.coe_add] at hr₁ hr₂ ⊢
      cases r with
      | bot => exact bot_le
      | top => exact absurd hr₁ (not_le_of_gt (EReal.coe_lt_top _))
      | coe r₀ =>
        rw [EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
        nlinarith [show c = (a + b) * c by rw [hab, one_mul],
          show r₀ = (a + b) * r₀ by rw [hab, one_mul]]
  have hSion := Sion.minimax' (hKμ_ne.image toWeakDualBC) hX_conv hX_compact h_lsc_X h_qcv_X
    convex_univ h_usc_Y h_qcc_Y
  have hL_eval (M : ProbabilityMeasure Z) (ψ : Y →ᵇ ℝ) :
      L (toWeakDualBC M) ψ = ((∫⁻ q : Z, cFun q ∂(M : Measure Z) : ℝ≥0∞) : EReal) +
        ((∫ y, ψ y ∂(ν : Measure Y) -
          ∫ q : Z, (∫ y, ψ y ∂(q.2 : Measure Y)) ∂(M : Measure Z) : ℝ) : EReal) := by
    dsimp only [L]
    rw [TauCeti.lintegral_eq_iSup_lintegral_lscApprox hC_lsc (M : Measure Z), coe_ennreal_iSup]
    congr 1; refine iSup_congr fun n ↦ ?_
    change ((max 0 (∫ q : Z, (lscApproxReal cFun n) q ∂(M : Measure Z)) : ℝ) : EReal) = _
    rw [max_eq_right (integral_nonneg fun q ↦ TauCeti.lscApproxAux_nonneg _ n q),
      ← lscApproxReal_integral_eq cFun n (M : Measure Z),
      EReal.coe_ennreal_toReal (lscApproxReal_lintegral_ne_top cFun n (M : Measure Z))]
  have h_primal : (weakTransportCost C (μ : Measure X) (ν : Measure Y) : EReal) ≤
      ⨅ Λ ∈ Xset, ⨆ ψ ∈ (Set.univ : Set (Y →ᵇ ℝ)), L Λ ψ := by
    refine le_iInf fun Λ ↦ le_iInf fun ⟨M, hM_mem, hΛ_eq⟩ ↦ ?_; rw [← hΛ_eq]
    by_cases hbary : ProbabilityMeasure.barycenterProbMeasure (M.map Prod.snd) = ν
    · have h0 : L (toWeakDualBC M) 0 = ((∫⁻ q : Z, cFun q ∂(M : Measure Z) : ℝ≥0∞) : EReal) :=
        by rw [hL_eval M 0]; simp
      have hcost : weakTransportCost C (μ : Measure X) (ν : Measure Y) ≤
          ∫⁻ q : Z, cFun q ∂(M : Measure Z) := by
        rw [weakTransportCost_eq_iInf_barycenterProbMeasure hC_lsc hC_conv μ ν]
        exact iInf_le_of_le M <| iInf_le_of_le hM_mem <| iInf_le _ hbary
      exact (EReal.coe_ennreal_le_coe_ennreal_iff.2 hcost).trans
        (h0 ▸ le_biSup (fun ψ ↦ L (toWeakDualBC M) ψ) (mem_univ (0 : Y →ᵇ ℝ)))
    · obtain ⟨ψ₀, hψ₀_pos⟩ : ∃ ψ₀ : Y →ᵇ ℝ, 0 < ∫ y, ψ₀ y ∂(ν : Measure Y) -
          ∫ y, ψ₀ y ∂(ProbabilityMeasure.barycenterProbMeasure (M.map Prod.snd) : Measure Y) := by
        by_contra! hle; apply hbary
        refine (ProbabilityMeasure.toFiniteMeasure_isEmbedding Y).injective <|
          FiniteMeasure.ext_of_forall_integral_eq fun ψ ↦ ?_
        have h1 := hle ψ; have h2 := hle (-ψ)
        simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg] at h2
        simpa only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using
          (by linarith : ∫ y, ψ y ∂(ProbabilityMeasure.barycenterProbMeasure (M.map Prod.snd) :
            Measure Y) = ∫ y, ψ y ∂(ν : Measure Y))
      have h_iter (ψ : Y →ᵇ ℝ) : ∫ q : Z, (∫ y, ψ y ∂(q.2 : Measure Y)) ∂(M : Measure Z) =
          ∫ y, ψ y ∂(ProbabilityMeasure.barycenterProbMeasure (M.map Prod.snd) : Measure Y) := by
        rw [ProbabilityMeasure.integral_barycenterProbMeasure (M.map Prod.snd) ψ,
          ProbabilityMeasure.toMeasure_map, integral_map continuous_snd.aemeasurable
            (continuous_integral_prob ψ).aestronglyMeasurable]
      have htop_sup : ⨆ ψ ∈ (Set.univ : Set (Y →ᵇ ℝ)), L (toWeakDualBC M) ψ = ⊤ :=
        (EReal.eq_top_iff_forall_lt _).2 fun r ↦ by
          let ρ := ProbabilityMeasure.barycenterProbMeasure (M.map Prod.snd)
          obtain ⟨k : ℕ, hk⟩ := exists_nat_gt ((r + 1) /
            (∫ y, ψ₀ y ∂(ν : Measure Y) - ∫ y, ψ₀ y ∂(ρ : Measure Y)))
          have hval : ∫ y, ((k : ℝ) • ψ₀) y ∂(ν : Measure Y) -
              ∫ y, ((k : ℝ) • ψ₀) y ∂(ρ : Measure Y) =
              (k : ℝ) * (∫ y, ψ₀ y ∂(ν : Measure Y) - ∫ y, ψ₀ y ∂(ρ : Measure Y)) := by
            simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]; ring
          have hL_ge : ((r + 1 : ℝ) : EReal) ≤ L (toWeakDualBC M) ((k : ℝ) • ψ₀) := by
            rw [hL_eval, h_iter]
            exact (EReal.coe_le_coe_iff.2 (hval ▸ (div_lt_iff₀ hψ₀_pos).1 hk).le).trans
              (le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _))
          exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le
            (hL_ge.trans (le_biSup (fun ψ ↦ L (toWeakDualBC M) ψ) (mem_univ ((k : ℝ) • ψ₀))))
      rw [htop_sup]; exact le_top
  have h_dual : ⨆ ψ ∈ (Set.univ : Set (Y →ᵇ ℝ)), ⨅ Λ ∈ Xset, L Λ ψ ≤
      ⨆ ψ : Y →ᵇ ℝ, ((∫⁻ x, shiftedWeakCTransform C ψ x ∂(μ : Measure X) : ℝ≥0∞) : EReal) +
        ((∫ y, ψ y ∂(ν : Measure Y) - ‖ψ‖ : ℝ) : EReal) := by
    refine iSup_le fun ψ ↦ iSup_le fun _ ↦ ?_
    obtain ⟨γ, hγ_meas, hγ_ae⟩ := exists_measurable_ae_shiftedWeakCTransform_eq hC_lsc μ ν ψ
    let Φ : X → Z := fun x ↦ (x, γ x); have hΦ_meas : Measurable Φ := measurable_id.prodMk hγ_meas
    let M : ProbabilityMeasure Z := μ.map Φ
    have hM_coe : (M : Measure Z) = (μ : Measure X).map Φ := ProbabilityMeasure.toMeasure_map _
    have hM_mem : M ∈ Kμ := ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, hM_coe, Measure.map_map measurable_fst hΦ_meas]
      simp [Φ, Function.comp_def]
    have h_int_eq : ∫ q : Z, (∫ y, ψ y ∂(q.2 : Measure Y)) ∂(M : Measure Z) =
        ∫ x, (∫ y, ψ y ∂(γ x : Measure Y)) ∂(μ : Measure X) :=
      hM_coe ▸ integral_map hΦ_meas.aemeasurable
        ((continuous_integral_prob ψ).comp continuous_snd).aestronglyMeasurable
    have h_c_eq : ∫⁻ q : Z, cFun q ∂(M : Measure Z) =
        ∫⁻ x, C x (γ x : Measure Y) ∂(μ : Measure X) :=
      hM_coe ▸ lintegral_map hC_lsc.measurable hΦ_meas
    have h_g_int : Integrable (fun x ↦ ∫ y, ψ y ∂(γ x : Measure Y)) (μ : Measure X) :=
      Integrable.of_bound ((continuous_integral_prob ψ).aestronglyMeasurable.comp_measurable
        hγ_meas) ‖ψ‖ (Eventually.of_forall fun x ↦ ψ.norm_integral_le_norm _)
    have h_rem_eq : ∫⁻ x, ENNReal.ofReal (‖ψ‖ - ∫ y, ψ y ∂(γ x : Measure Y)) ∂(μ : Measure X) =
        ENNReal.ofReal (‖ψ‖ - ∫ x, ∫ y, ψ y ∂(γ x : Measure Y) ∂(μ : Measure X)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ ‖ψ‖ - ∫ y, ψ y ∂(γ x : Measure Y))
          ((integrable_const _).sub h_g_int) (Eventually.of_forall fun x ↦
            sub_nonneg.2 ((le_abs_self _).trans (ψ.norm_integral_le_norm _))),
        integral_sub (integrable_const _) h_g_int]; simp
    have hL_M : L (toWeakDualBC M) ψ =
        ((∫⁻ x, shiftedWeakCTransform C ψ x ∂(μ : Measure X) : ℝ≥0∞) : EReal) +
          ((∫ y, ψ y ∂(ν : Measure Y) - ‖ψ‖ : ℝ) : EReal) := by
      rw [hL_eval M ψ, h_int_eq, h_c_eq, lintegral_congr_ae hγ_ae]
      have h_sub_nn : 0 ≤ ‖ψ‖ - ∫ x, ∫ y, ψ y ∂(γ x : Measure Y) ∂(μ : Measure X) :=
        sub_nonneg.2 ((le_abs_self _).trans <| by
          simpa using norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
            (Eventually.of_forall fun x ↦ ψ.norm_integral_le_norm (γ x : Measure Y)))
      rw [show ((∫⁻ x, C x (γ x : Measure Y) +
          ENNReal.ofReal (‖ψ‖ - ∫ y, ψ y ∂(γ x : Measure Y)) ∂(μ : Measure X) : ℝ≥0∞) : EReal) =
          ((∫⁻ x, C x (γ x : Measure Y) ∂(μ : Measure X) : ℝ≥0∞) : EReal) +
            ((∫⁻ x, ENNReal.ofReal (‖ψ‖ - ∫ y, ψ y ∂(γ x : Measure Y)) ∂(μ : Measure X) :
              ℝ≥0∞) : EReal) by
          rw [lintegral_add_left (f := fun x ↦ C x (γ x : Measure Y))
            (hC_lsc.measurable.comp hΦ_meas) _, EReal.coe_ennreal_add],
        h_rem_eq, EReal.coe_ennreal_ofReal, max_eq_left h_sub_nn, add_assoc, ← EReal.coe_add]
      congr 2; ring
    exact (iInf_le_of_le (toWeakDualBC M) (iInf_le _ (mem_image_of_mem _ hM_mem))).trans_eq
      hL_M |>.trans (le_iSup (fun φ : Y →ᵇ ℝ ↦
        ((∫⁻ x, shiftedWeakCTransform C φ x ∂(μ : Measure X) : ℝ≥0∞) : EReal) +
          ((∫ y, φ y ∂(ν : Measure Y) - ‖φ‖ : ℝ) : EReal)) ψ)
  calc (weakTransportCost C (μ : Measure X) (ν : Measure Y) : EReal)
      ≤ ⨅ Λ ∈ Xset, ⨆ ψ ∈ (Set.univ : Set (Y →ᵇ ℝ)), L Λ ψ := h_primal
    _ = ⨆ ψ ∈ (Set.univ : Set (Y →ᵇ ℝ)), ⨅ Λ ∈ Xset, L Λ ψ := hSion
    _ ≤ ⨆ ψ : Y →ᵇ ℝ, ((∫⁻ x, shiftedWeakCTransform C ψ x ∂(μ : Measure X) : ℝ≥0∞) : EReal) +
          ((∫ y, ψ y ∂(ν : Measure Y) - ‖ψ‖ : ℝ) : EReal) := h_dual
    _ = ⨆ ψ : Y →ᵇ ℝ, ((∫⁻ x, (weakCTransform C ψ x + (‖ψ‖ : EReal)).toENNReal
          ∂(μ : Measure X) : ℝ≥0∞) : EReal) + ((∫ y, ψ y ∂(ν : Measure Y) - ‖ψ‖ : ℝ) : EReal) :=
        by simp only [hRHS_eq]

/-- Strong Kantorovich duality for weak optimal transport over bounded continuous potentials
$\varphi \in C_b(X)$ and $\psi \in C_b(Y)$ on compact Polish spaces. -/
theorem weakTransportCost_eq_sSup_boundedContinuous {C : X → Measure Y → ℝ≥0∞}
    (hC_lsc : LowerSemicontinuous (fun q : X × ProbabilityMeasure Y ↦ C q.1 (q.2 : Measure Y)))
    (hC_conv : IsWeakCostConvex C) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    weakTransportCost C (μ : Measure X) (ν : Measure Y) =
      ⨆ (φ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ) (_ : ∀ (x : X) (p : ProbabilityMeasure Y),
          ENNReal.ofReal (φ x + ∫ y, ψ y ∂(p : Measure Y)) ≤ C x (p : Measure Y)),
        ENNReal.ofReal (∫ x, φ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y)) := by
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_)
    (iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun hadm ↦ ofReal_add_integral_le_weakTransportCost
      (φ.integrable (μ : Measure X)) (ψ.integrable (ν : Measure Y)) fun x p hp _ ↦ hadm x ⟨p, hp⟩)
  have hr_ereal : (r : EReal) < (weakTransportCost C (μ : Measure X) (ν : Measure Y) : EReal) :=
    EReal.coe_ennreal_lt_coe_ennreal_iff.2 hr
  rw [weakTransportCost_eq_sSup_weakCTransform hC_lsc hC_conv μ ν] at hr_ereal
  obtain ⟨ψ, hψ_lt⟩ := lt_iSup_iff.1 hr_ereal
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hsh (x : X) : (weakCTransform C ψ x + (‖ψ‖ : EReal)).toENNReal =
      shiftedWeakCTransform C ψ x := by rw [← coe_shiftedWeakCTransform C ψ x, EReal.toENNReal_coe]
  simp_rw [hsh, TauCeti.lintegral_eq_iSup_lintegral_lscApprox
    (lowerSemicontinuous_shiftedWeakCTransform hC_lsc ψ) (μ : Measure X)] at hψ_lt
  obtain ⟨n, hn⟩ := exists_lt_coe_ennreal_iSup_add hr.ne_top hψ_lt
  rw [lscApproxReal_sub_norm_sum_eq C ψ n μ ν] at hn
  let φ := lscApproxReal (shiftedWeakCTransform C ψ) n - BoundedContinuousFunction.const X ‖ψ‖
  have hr_le : r ≤ ENNReal.ofReal (∫ x, φ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y)) := by
    by_cases hr0 : r = 0; · rw [hr0]; exact _root_.zero_le
    rw [← EReal.coe_ennreal_toReal hr.ne_top, EReal.coe_lt_coe_iff] at hn
    simpa only [ENNReal.ofReal_toReal hr.ne_top] using ENNReal.ofReal_le_ofReal hn.le
  exact hr_le.trans (le_iSup_of_le φ <| le_iSup_of_le ψ <|
    le_iSup (fun _ ↦ ENNReal.ofReal (∫ x, φ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y)))
      fun x p ↦ lscApproxReal_sub_norm_admissible C ψ n x (p : Measure Y) (ψ.integrable _))

end StrongDualityCompactPolish

end StrongDuality

/-! ### Shared compact support helpers -/

section CompactHelpers

section BasicCompact
variable {E : Type*} [MeasurableSpace E] {K : Set E}

private lemma ae_mem_of_compl_eq_zero {μ : Measure E} (hμK : μ Kᶜ = 0) : ∀ᵐ x ∂μ, x ∈ K :=
  ae_iff.2 hμK

private def compactRetract (K : Set E) (y₀ : K) (x : E) : K :=
  have := Classical.propDecidable (x ∈ K); if _ : x ∈ K then ⟨x, ‹_›⟩ else y₀

omit [MeasurableSpace E] in
private lemma compactRetract_val_eq_of_mem (y₀ : K) {x : E} (hx : x ∈ K) :
    (compactRetract K y₀ x : E) = x := by classical dsimp only [compactRetract]; split_ifs; rfl

private lemma measurable_compactRetract (hK : MeasurableSet K) (y₀ : K) :
    Measurable (compactRetract K y₀) := by
  classical
  refine Measurable.subtype_mk (f := fun x ↦ (compactRetract K y₀ x : E)) ?_
  rw [show (fun x ↦ (compactRetract K y₀ x : E)) = fun x ↦ if x ∈ K then x else (y₀ : E) from
    funext fun x ↦ by dsimp only [compactRetract]; split_ifs <;> rfl]
  exact Measurable.ite hK measurable_id measurable_const

private def toCompactProb (_ : MeasurableSet K) (y₀ : K) (μ : Measure E)
    [IsProbabilityMeasure μ] : ProbabilityMeasure K := ⟨μ.map (compactRetract K y₀), inferInstance⟩

private lemma map_val_toCompactProb (hK : MeasurableSet K) (y₀ : K) {μ : Measure E}
    [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0) :
    ((toCompactProb hK y₀ μ : ProbabilityMeasure K) : Measure K).map Subtype.val = μ := by
  change (μ.map (compactRetract K y₀)).map Subtype.val = μ
  rw [Measure.map_map measurable_subtype_coe (measurable_compactRetract hK y₀)]
  exact (Measure.map_congr ((ae_mem_of_compl_eq_zero hμK).mono fun x hx ↦
    compactRetract_val_eq_of_mem y₀ hx)).trans Measure.map_id

private lemma nonempty_of_compl_eq_zero {μ : Measure E} [IsProbabilityMeasure μ]
    (hμK : μ Kᶜ = 0) : K.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hμK

private lemma liftKernelCompact_comp (hK : MeasurableSet K) (y₀ : K) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνK : ν Kᶜ = 0) (κK : Kernel K K)
    (hκ : κK ∘ₘ (toCompactProb hK y₀ μ : Measure K) = (toCompactProb hK y₀ ν : Measure K)) :
    ((κK.map Subtype.val).comap (compactRetract K y₀) (measurable_compactRetract hK y₀)) ∘ₘ μ =
      ν := by
  have hm := measurable_compactRetract hK y₀
  have h1 : ((κK.map Subtype.val).comap (compactRetract K y₀) hm) ∘ₘ μ =
      (κK ∘ₘ (toCompactProb hK y₀ μ : Measure K)).map Subtype.val := by
    ext s hs
    rw [Measure.bind_apply hs ((κK.map Subtype.val).comap _ hm).aemeasurable,
      Measure.map_apply measurable_subtype_coe hs,
      Measure.bind_apply (measurable_subtype_coe hs) κK.aemeasurable]
    simp only [Kernel.comap_apply, Kernel.map_apply _ measurable_subtype_coe,
      Measure.map_apply measurable_subtype_coe hs, toCompactProb, ProbabilityMeasure.coe_mk]
    exact (lintegral_map (κK.measurable_coe (measurable_subtype_coe hs)) hm).symm
  rw [h1, hκ, map_val_toCompactProb hK y₀ hνK]

private lemma restrictKernelCompact_comp (hK : MeasurableSet K) (y₀ : K) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμK : μ Kᶜ = 0) (κ : Kernel E E)
    (hκ : κ ∘ₘ μ = ν) :
    ((κ.comap (Subtype.val : K → E) measurable_subtype_coe).map (compactRetract K y₀)) ∘ₘ
      (toCompactProb hK y₀ μ : Measure K) = (toCompactProb hK y₀ ν : Measure K) := by
  have hm := measurable_compactRetract hK y₀; ext B hB
  rw [Measure.bind_apply hB ((κ.comap _ measurable_subtype_coe).map _).aemeasurable]
  simp only [Kernel.map_apply _ hm, Kernel.comap_apply, toCompactProb, ProbabilityMeasure.coe_mk]
  have h0 : Measurable fun a : K ↦ Measure.map (compactRetract K y₀) (κ a) B := by
    simp_rw [← Kernel.map_apply _ hm]
    exact ((κ.map (compactRetract K y₀)).measurable_coe hB).comp measurable_subtype_coe
  rw [lintegral_map h0 hm, Measure.map_apply hm hB, ← hκ, Measure.bind_apply (hm hB) κ.aemeasurable]
  exact lintegral_congr_ae ((ae_mem_of_compl_eq_zero hμK).mono fun x hx ↦ by
    dsimp only; rw [compactRetract_val_eq_of_mem y₀ hx, Measure.map_apply hm hB])

private lemma ae_map_val_restrictKernelCompact (hK : MeasurableSet K) (y₀ : K) {μ ν : Measure E}
    (hνK : ν Kᶜ = 0) (κ : Kernel E E) (hκ : κ ∘ₘ μ = ν) :
    ∀ᵐ x ∂μ, ((κ x).map (compactRetract K y₀)).map Subtype.val = κ x := by
  have hm := measurable_compactRetract hK y₀
  have hzero : ∫⁻ x, (κ x) Kᶜ ∂μ = 0 := by
    rw [← Measure.bind_apply hK.compl κ.aemeasurable, hκ, hνK]
  refine ((lintegral_eq_zero_iff (κ.measurable_coe hK.compl)).1 hzero).mono fun x hx ↦ ?_
  rw [Measure.map_map measurable_subtype_coe hm]
  exact (Measure.map_congr ((ae_mem_of_compl_eq_zero hx).mono fun y hy ↦
    compactRetract_val_eq_of_mem y₀ hy)).trans Measure.map_id

private lemma weakTransportCost_restrict_compact (hK : MeasurableSet K) (y₀ : K)
    {C : E → Measure E → ℝ≥0∞} {CK : K → Measure K → ℝ≥0∞}
    (hCK_meas : ∀ (κK : Kernel K K) [IsMarkovKernel κK], Measurable fun y ↦ CK y (κK y))
    (hC_eq : ∀ (y : K) (p : Measure K), IsProbabilityMeasure p →
      C (y : E) (p.map Subtype.val) = CK y p)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμK : μ Kᶜ = 0) (hνK : ν Kᶜ = 0) :
    weakTransportCost C μ ν =
      weakTransportCost CK (toCompactProb hK y₀ μ) (toCompactProb hK y₀ ν) := by
  have hm := measurable_compactRetract hK y₀
  refine le_antisymm (le_weakTransportCost fun κK hMK hκK ↦ ?_)
    (le_weakTransportCost fun κ hM hκ ↦ ?_)
  · let _ := hMK; let _ := Kernel.IsMarkovKernel.map κK measurable_subtype_coe
    let κ := (κK.map Subtype.val).comap (compactRetract K y₀) hm
    refine (weakTransportCost_le_lintegral κ (liftKernelCompact_comp hK y₀ hνK κK hκK) C).trans_eq
      ?_
    rw [lintegral_congr_ae ((ae_mem_of_compl_eq_zero hμK).mono fun x hx ↦ by
      simp only [κ, Kernel.comap_apply, Kernel.map_apply _ measurable_subtype_coe]
      calc C x (Measure.map Subtype.val (κK (compactRetract K y₀ x)))
          = C (compactRetract K y₀ x : E)
              (Measure.map Subtype.val (κK (compactRetract K y₀ x))) := by
            rw [compactRetract_val_eq_of_mem y₀ hx]
        _ = CK (compactRetract K y₀ x) (κK (compactRetract K y₀ x)) := hC_eq _ _ inferInstance)]
    exact (lintegral_map (hCK_meas κK) hm).symm
  · let _ := hM
    let κK := (κ.comap (Subtype.val : K → E) measurable_subtype_coe).map (compactRetract K y₀)
    let _ := Kernel.IsMarkovKernel.map (κ.comap (Subtype.val : K → E) measurable_subtype_coe) hm
    refine (weakTransportCost_le_lintegral κK (restrictKernelCompact_comp hK y₀ hμK κ hκ)
      CK).trans_eq ?_
    change ∫⁻ y : K, CK y (κK y) ∂(μ.map (compactRetract K y₀)) = _
    rw [lintegral_map (hCK_meas κK) hm]
    refine lintegral_congr_ae (((ae_mem_of_compl_eq_zero hμK).and
      (ae_map_val_restrictKernelCompact hK y₀ hνK κ hκ)).mono fun x ⟨hxK, hxm⟩ ↦ ?_)
    have hκK_eq : ((κK (compactRetract K y₀ x) : Measure K)).map Subtype.val = κ x := by
      simpa only [κK, Kernel.map_apply _ hm, Kernel.comap_apply,
        compactRetract_val_eq_of_mem y₀ hxK] using hxm
    dsimp only; rw [← hC_eq _ _ inferInstance, hκK_eq, compactRetract_val_eq_of_mem y₀ hxK]

end BasicCompact

private lemma integrable_of_continuousOn_compact {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {K : Set E} (hK : IsCompact K) {μ : Measure E}
    [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : ContinuousOn f K) : Integrable f μ :=
  Measure.restrict_eq_self_of_ae_mem (ae_mem_of_compl_eq_zero hμK) ▸ hf.integrableOn_compact hK

private lemma integrable_continuous_compact {α F : Type*} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α] [NormedAddCommGroup F]
    (q : Measure α) [IsFiniteMeasure q] {f : α → F} (hf : Continuous f) : Integrable f q :=
  Measure.restrict_univ (μ := q) ▸ hf.continuousOn.integrableOn_compact isCompact_univ

private lemma continuous_integral_continuousMap_compact {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] {g : α → ℝ} (hg : Continuous g) :
    Continuous fun p : ProbabilityMeasure α ↦ ∫ y, g y ∂(p : Measure α) :=
  continuous_integral_prob (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)

private lemma continuous_integral_val_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {K : Set E} [CompactSpace K] :
    Continuous fun p : ProbabilityMeasure K ↦ ∫ y : K, (y : E) ∂(p : Measure K) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  by_cases hKne : IsEmpty K
  · exact False.elim (hKne.false (nonempty_of_probabilityMeasure p₀).some)
  have _ : Nonempty K := not_isEmpty_iff.1 hKne
  let δ := ε / 3; have hδ : 0 < δ := div_pos hε three_pos
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i : K ↦ Metric.ball i δ)
    (fun _ ↦ Metric.isOpen_ball) fun y _ ↦ mem_iUnion.2 ⟨y, Metric.mem_ball_self hδ⟩
  let η : K → K → ℝ := fun i y ↦ max 0 (δ - dist y i)
  have hη (i : K) : Continuous (η i) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hden (y : K) : 0 < ∑ i ∈ s, η i y :=
    let ⟨i, his, hyi⟩ := mem_iUnion₂.1 (hs (mem_univ y))
    Finset.sum_pos' (fun _ _ ↦ le_max_left _ _)
      ⟨i, his, lt_max_of_lt_right (sub_pos.2 (Metric.mem_ball.1 hyi))⟩
  let w : K → K → ℝ := fun i y ↦ η i y / ∑ j ∈ s, η j y
  have hw (i : K) : Continuous (w i) :=
    (hη i).div (continuous_finsetSum s fun j _ ↦ hη j) fun y ↦ (hden y).ne'
  have hw0 (i y : K) : 0 ≤ w i y :=
    div_nonneg (le_max_left _ _) (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  have hw1 (y : K) : ∑ i ∈ s, w i y = 1 := by rw [← Finset.sum_div, div_self (hden y).ne']
  let g : K → E := fun y ↦ ∑ i ∈ s, w i y • (i : E)
  have hg_cont : Continuous g := continuous_finsetSum s fun i _ ↦ (hw i).smul continuous_const
  have hg_close (y : K) : ‖(y : E) - g y‖ ≤ δ := by
    rw [show (y : E) - g y = ∑ i ∈ s, w i y • ((y : E) - (i : E)) by
      simp only [g, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]]
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, hw1, one_mul] : ∑ i ∈ s, w i y * δ = δ)
    rw [norm_smul, Real.norm_of_nonneg (hw0 i y)]
    by_cases hwi : w i y = 0; · simp [hwi]
    have hpos : 0 < η i y := lt_of_le_of_ne (le_max_left _ _) fun h0 ↦ hwi (by simp [w, ← h0])
    have hle : dist y i ≤ δ := by
      by_contra! hgt; simp [η, max_eq_left (by linarith : δ - dist y i ≤ 0)] at hpos
    exact mul_le_mul_of_nonneg_left (dist_eq_norm (y : E) (i : E) ▸ hle) (hw0 i y)
  have hp_g_cont : Continuous fun p : ProbabilityMeasure K ↦ ∫ y, g y ∂(p : Measure K) := by
    rw [show (fun p : ProbabilityMeasure K ↦ ∫ y, g y ∂(p : Measure K)) =
        fun p : ProbabilityMeasure K ↦ ∑ i ∈ s, (∫ y, w i y ∂(p : Measure K)) • (i : E) from
      funext fun p ↦ (integral_finsetSum s fun i _ ↦ integrable_continuous_compact _
        ((hw i).smul continuous_const)).trans (Finset.sum_congr rfl fun i _ ↦
          integral_smul_const _ _)]
    exact continuous_finsetSum s fun i _ ↦
      (continuous_integral_continuousMap_compact (hw i)).smul continuous_const
  have hint_err (q : ProbabilityMeasure K) :
      ‖∫ y : K, (y : E) ∂(q : Measure K) - ∫ y, g y ∂(q : Measure K)‖ ≤ δ := by
    rw [← integral_sub (integrable_continuous_compact _ continuous_subtype_val)
      (integrable_continuous_compact _ hg_cont)]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hg_close)).trans_eq (by simp)
  filter_upwards [Metric.tendsto_nhds.1 hp_g_cont.continuousAt δ hδ] with p hp
  have h2 : ‖∫ y, g y ∂(p : Measure K) - ∫ y, g y ∂(p₀ : Measure K)‖ < δ := by rwa [← dist_eq_norm]
  rw [dist_eq_norm]
  have htri₁ := norm_sub_le_norm_sub_add_norm_sub (∫ y : K, (y : E) ∂(p : Measure K))
    (∫ y, g y ∂(p : Measure K)) (∫ y : K, (y : E) ∂(p₀ : Measure K))
  have htri₂ := norm_sub_le_norm_sub_add_norm_sub (∫ y, g y ∂(p : Measure K))
    (∫ y, g y ∂(p₀ : Measure K)) (∫ y : K, (y : E) ∂(p₀ : Measure K))
  rw [norm_sub_rev (∫ y, g y ∂(p₀ : Measure K)) (∫ y : K, (y : E) ∂(p₀ : Measure K))] at htri₂
  linarith [hint_err p, hint_err p₀, show 3 * δ = ε by dsimp [δ]; ring]

end CompactHelpers

/-! ### Barycentric norm duality and compact Strassen theorem -/

section BarycentricNormDuality

/-- Norm-barycentric weak transport cost $(x, p) \mapsto \|x - \int y \, dp(y)\|_+$ guarded
by `Integrable id p`. -/
def barycentricNormCost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (x : E) (p : Measure E) : ℝ≥0∞ :=
  barycentricWeakCost (fun z ↦ ENNReal.ofReal ‖z‖) x p

/-- Definitional formula for `MeasureTheory.barycentricNormCost`. -/
theorem barycentricNormCost_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (x : E) (p : Measure E) :
    barycentricNormCost x p = barycentricWeakCost (fun z ↦ ENNReal.ofReal ‖z‖) x p := by rfl

/-- Evaluation formula for `MeasureTheory.barycentricNormCost`. -/
@[simp, grind =]
theorem barycentricNormCost_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (x : E) (p : Measure E) :
    barycentricNormCost x p = barycentricWeakCost (fun z ↦ ENNReal.ofReal ‖z‖) x p := by rfl

/-- Barycentric norm weak-transport distance between measures on a normed space $E$. -/
def barycentricNormDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ ν : Measure E) : ℝ≥0∞ :=
  weakTransportCost barycentricNormCost μ ν

/-- Definitional formula for `MeasureTheory.barycentricNormDist`. -/
theorem barycentricNormDist_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ ν : Measure E) :
    barycentricNormDist μ ν = weakTransportCost barycentricNormCost μ ν := by rfl

/-- Evaluation formula for `MeasureTheory.barycentricNormDist`. -/
@[simp, grind =]
theorem barycentricNormDist_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ ν : Measure E) :
    barycentricNormDist μ ν = weakTransportCost barycentricNormCost μ ν := by rfl

/-- Disintegration representation of `MeasureTheory.barycentricNormDist` over couplings. -/
theorem barycentricNormDist_eq_iInf_isCoupling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {μ : Measure E} [IsFiniteMeasure μ]
    (ν : Measure E) :
    barycentricNormDist μ ν = ⨅ (π : Measure (E × E)) (hπ : TauCeti.IsCoupling π μ ν),
      ∫⁻ x, barycentricNormCost x (@Measure.condKernel _ _ _ _ _ _ π hπ.isFiniteMeasure x) ∂μ :=
  weakTransportCost_eq_iInf_isCoupling barycentricNormCost ν

/-- Weak Kantorovich lower bound for `MeasureTheory.barycentricNormDist`. -/
theorem ofReal_sub_integral_le_barycentricNormDist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LipschitzWith 1 f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ y, f y ∂ν) ≤ barycentricNormDist μ ν := by
  rw [barycentricNormDist_def, sub_eq_add_neg, ← integral_neg f]
  refine ofReal_add_integral_le_weakTransportCost hfμ hfν.neg fun x p hp _ ↦ ?_
  by_cases hid : Integrable id p
  · rw [barycentricNormCost_apply, barycentricWeakCost_of_integrable _ _ hid]
    have hj := hf_conv.map_integral_le hf_lip.continuous.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) hid
      (integrable_of_lipschitzWith_of_integrable_id hid hf_lip)
    dsimp only [id_eq] at hj
    have hl : f x - f (∫ y, y ∂p) ≤ ‖x - ∫ y, y ∂p‖ := (le_abs_self _).trans <| by
      simpa [Real.norm_eq_abs, dist_eq_norm] using hf_lip.dist_le_mul x (∫ y, y ∂p)
    change ENNReal.ofReal (f x + ∫ y, -f y ∂p) ≤ _; rw [integral_neg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [barycentricNormCost_apply, barycentricWeakCost_of_not_integrable _ _ hid]; exact le_top

private def compactNormWeakCost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (K : Set E) (x : K) (p : Measure K) : ℝ≥0∞ :=
  ENNReal.ofReal ‖(x : E) - ∫ y : K, (y : E) ∂p‖

private lemma compactNormWeakCost_lsc_conv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {K : Set E} [CompactSpace K] :
    LowerSemicontinuous
      (fun q : K × ProbabilityMeasure K ↦ compactNormWeakCost K q.1 (q.2 : Measure K)) ∧
      IsWeakCostConvex (compactNormWeakCost K) := by
  refine ⟨(ENNReal.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_integral_val_compact.comp continuous_snd)).norm).lowerSemicontinuous,
    fun x p₁ p₂ _ _ a b hab ↦ ?_⟩
  have hv (q : Measure K) [IsFiniteMeasure q] :=
    integrable_continuous_compact q (continuous_subtype_val : Continuous fun y : K ↦ (y : E))
  have habr : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ) hab
  have hn : ‖(x : E) - ∫ y : K, (y : E) ∂((a : ℝ≥0∞) • p₁ + (b : ℝ≥0∞) • p₂)‖ ≤
      (a : ℝ) * ‖(x : E) - ∫ y : K, (y : E) ∂p₁‖ + (b : ℝ) * ‖(x : E) - ∫ y : K, (y : E) ∂p₂‖ := by
    rw [integral_probMix a b p₁ p₂ (hv p₁) (hv p₂), show (x : E) - ((a : ℝ) • ∫ y : K, (y : E) ∂p₁
        + (b : ℝ) • ∫ y : K, (y : E) ∂p₂) = (a : ℝ) • ((x : E) - ∫ y : K, (y : E) ∂p₁) +
        (b : ℝ) • ((x : E) - ∫ y : K, (y : E) ∂p₂) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, habr, one_smul]]
    exact (norm_add_le _ _).trans_eq <| by simp [norm_smul]
  refine (ENNReal.ofReal_le_ofReal hn).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul a.coe_nonneg,
    ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]; rfl

private lemma measurable_compactNormWeakCost_kernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    [CompactSpace K] (κK : Kernel K K) [IsMarkovKernel κK] :
    Measurable fun y : K ↦ compactNormWeakCost K y (κK y) := by
  simpa only [Function.comp_def, id_eq, Kernel.probabilityMeasure_toMeasure] using
    compactNormWeakCost_lsc_conv.1.measurable.comp
      (measurable_id.prodMk (Kernel.measurable_probabilityMeasure κK))

private lemma barycentricNormCost_map_val_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} [CompactSpace K]
    (y : K) (p : Measure K) [IsProbabilityMeasure p] :
    barycentricNormCost (y : E) (p.map Subtype.val) = compactNormWeakCost K y p := by
  have hv :=
    integrable_continuous_compact p (continuous_subtype_val : Continuous fun z : K ↦ (z : E))
  have hm := hv.aestronglyMeasurable.aestronglyMeasurable_id_map
  rw [barycentricNormCost_apply, barycentricWeakCost_of_integrable _ _
    ((integrable_map_measure hm measurable_subtype_coe.aemeasurable).2 hv),
    show ∫ z, z ∂(p.map Subtype.val) = ∫ z, id z ∂(p.map Subtype.val) from rfl,
    integral_map measurable_subtype_coe.aemeasurable hm]; rfl

private lemma hahn_banach_barycentric_minorant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    [CompactSpace K] (φ₀ ψ₀ : K →ᵇ ℝ) (hadm : ∀ (x : K) (p : ProbabilityMeasure K),
      φ₀ x + ∫ y, ψ₀ y ∂(p : Measure K) ≤ ‖(x : E) - ∫ y : K, (y : E) ∂(p : Measure K)‖)
    (x₀ : K) {ε : ℝ} (hε : 0 < ε) : ∃ (L : StrongDual ℝ E) (c : ℝ), ‖L‖ ≤ 1 ∧
      (∀ y : K, L (y : E) + c ≤ -ψ₀ y) ∧ φ₀ x₀ - ε ≤ L (x₀ : E) + c := by
  let A : Set (E × ℝ) := {q | q.2 < φ₀ x₀ - ‖q.1 - (x₀ : E)‖ - ε}
  let B : Set (E × ℝ) := {q | ∃ p : ProbabilityMeasure K,
    q.1 = ∫ y : K, (y : E) ∂(p : Measure K) ∧ ∫ y, (-ψ₀ y) ∂(p : Measure K) ≤ q.2}
  have hA : Convex ℝ A := fun ⟨z₁, t₁⟩ h1 ⟨z₂, t₂⟩ h2 a b ha hb hab ↦ by
    have hn : ‖(a • z₁ + b • z₂) - (x₀ : E)‖ ≤ a * ‖z₁ - (x₀ : E)‖ + b * ‖z₂ - (x₀ : E)‖ := by
      rw [show (a • z₁ + b • z₂) - (x₀ : E) = a • (z₁ - (x₀ : E)) + b • (z₂ - (x₀ : E)) by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]]
      exact (norm_add_le _ _).trans_eq <| by
        simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    dsimp only [A, Set.mem_ofPred_eq] at h1 h2 ⊢
    rcases ha.eq_or_lt' with rfl | h0
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · change a * t₁ + b * t₂ < φ₀ x₀ - ‖a • z₁ + b • z₂ - (x₀ : E)‖ - ε
      nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left h2.le hb,
        show a * φ₀ x₀ + b * φ₀ x₀ = φ₀ x₀ by rw [← add_mul, hab, one_mul],
        show a * ε + b * ε = ε by rw [← add_mul, hab, one_mul]]
  have hB : Convex ℝ B := fun ⟨_, t₁⟩ ⟨p₁, hz₁, hp₁⟩ ⟨_, t₂⟩ ⟨p₂, hz₂, hp₂⟩ a b ha hb hab ↦ by
    let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
    have hv (q : ProbabilityMeasure K) := integrable_continuous_compact (q : Measure K)
      (continuous_subtype_val : Continuous fun y : K ↦ (y : E))
    refine ⟨probMix a' b' (NNReal.eq hab) p₁ p₂, ?_, ?_⟩
    · change _ = ∫ y : K, (y : E)
        ∂((a' : ℝ≥0∞) • (p₁ : Measure K) + (b' : ℝ≥0∞) • (p₂ : Measure K))
      rw [integral_probMix a' b' _ _ (hv p₁) (hv p₂)]; dsimp only at hz₁ hz₂; rw [hz₁, hz₂]; rfl
    · change ∫ y : K, (fun z : K ↦ -ψ₀ z) y
        ∂((a' : ℝ≥0∞) • (p₁ : Measure K) + (b' : ℝ≥0∞) • (p₂ : Measure K)) ≤ _
      rw [integral_probMix a' b' _ _ (g := fun z ↦ -ψ₀ z) (ψ₀.integrable _).neg
        (ψ₀.integrable _).neg]
      exact add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)
  have hD : Disjoint A B := Set.disjoint_left.2 fun ⟨z, t⟩ hA ⟨p, hz, hpt⟩ ↦ by
    have had := hadm x₀ p; have : ∫ y, -ψ₀ y ∂(p : Measure K) = -∫ y, ψ₀ y ∂(p : Measure K) :=
      integral_neg _
    dsimp only at hz hpt; rw [← hz, norm_sub_rev (x₀ : E) z] at had
    linarith [show t < φ₀ x₀ - ‖z - (x₀ : E)‖ - ε from hA]
  obtain ⟨Λ, u, hΛA, hΛB⟩ := geometric_hahn_banach_open hA (isOpen_lt continuous_snd
    ((continuous_const.sub (continuous_fst.sub continuous_const).norm).sub continuous_const)) hB hD
  let Λ₁ : StrongDual ℝ E := Λ.comp (ContinuousLinearMap.inl ℝ E ℝ); let α : ℝ := Λ (0, 1)
  have hα : 0 < α := by
    have hB0 : u ≤ Λ₁ (x₀ : E) + α * (-ψ₀ x₀) := clm_prod_split Λ _ _ ▸
      hΛB _ ⟨diracProba x₀, by simp [diracProba], by simp [diracProba]⟩
    have hAt (t : ℝ) (ht : t < φ₀ x₀ - ε) : Λ₁ (x₀ : E) + α * t < u :=
      clm_prod_split Λ _ _ ▸ hΛA _ (show t < φ₀ x₀ - ‖(x₀ : E) - (x₀ : E)‖ - ε by simpa)
    by_contra! hle; rcases hle.eq_or_lt' with h0 | hneg
    · rw [← h0] at hB0 hAt; linarith [hB0, hAt (φ₀ x₀ - ε - 1) (by linarith)]
    · let t₁ := min (φ₀ x₀ - ε - 1) ((u - Λ₁ (x₀ : E) + 1) / α)
      have := mul_comm t₁ α ▸ (le_div_iff_of_neg hneg).1 (min_le_right _ _)
      linarith [hAt t₁ (min_lt_of_left_lt (by linarith))]
  let L : StrongDual ℝ E := (-α⁻¹) • Λ₁; let c : ℝ := u / α
  have hbal (z : E) : Λ₁ z + α * (L z + c) = u := by
    simp only [L, c, smul_apply, smul_eq_mul]; field_simp; ring
  have hAi (z : E) : φ₀ x₀ - ‖z - (x₀ : E)‖ - ε ≤ L z + c := by
    by_contra! hlt
    have := clm_prod_split Λ _ _ ▸ hΛA _ (show (φ₀ x₀ - ‖z - (x₀ : E)‖ - ε + (L z + c)) / 2 <
      φ₀ x₀ - ‖z - (x₀ : E)‖ - ε by linarith); nlinarith [hbal z]
  refine ⟨L, c, ContinuousLinearMap.opNorm_le_bound L zero_le_one fun v ↦ ?_, fun y ↦ ?_, ?_⟩
  · have hn (w : E) : -L w ≤ ‖w‖ := by
      by_contra! hgt; let r := max 1 ((L (x₀ : E) + c - φ₀ x₀ + ε) / (-L w - ‖w‖) + 1)
      have hr0 : 0 < r := by positivity
      have hin := hAi ((x₀ : E) + r • w)
      simp only [add_sub_cancel_left, map_add, map_smul, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg hr0.le] at hin
      have := (div_lt_iff₀ (by linarith : 0 < -L w - ‖w‖)).1
        (lt_max_of_lt_right (lt_add_one _) : _ < r); linarith
    have hp := hn (-v); simp only [map_neg, neg_neg, norm_neg] at hp
    rw [one_mul, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hn v], hp⟩
  · have := clm_prod_split Λ (y : E) (-ψ₀ y) ▸
      hΛB ((y : E), -ψ₀ y) ⟨diracProba y, by simp [diracProba], by simp [diracProba]⟩
    nlinarith [hbal (y : E)]
  · simpa using hAi (x₀ : E)

/-- **Barycentric norm duality on compact sets**. -/
theorem barycentricNormDist_eq_sSup_convex_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    (hK : IsCompact K) {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμK : μ Kᶜ = 0) (hνK : ν Kᶜ = 0) :
    barycentricNormDist μ ν = ⨆ (f : E → ℝ) (_ : ConvexOn ℝ Set.univ f) (_ : LipschitzWith 1 f),
      ENNReal.ofReal (∫ x, f x ∂μ - ∫ y, f y ∂ν) := by
  refine le_antisymm ?_ (iSup_le fun f ↦ iSup_le fun hc ↦ iSup_le fun hl ↦
    ofReal_sub_integral_le_barycentricNormDist hc hl
      (integrable_of_continuousOn_compact hK hμK hl.continuous.continuousOn)
      (integrable_of_continuousOn_compact hK hνK hl.continuous.continuousOn))
  obtain ⟨z₀, hz₀⟩ := nonempty_of_compl_eq_zero hμK; let y₀ : K := ⟨z₀, hz₀⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  let μK := toCompactProb hKm y₀ μ; let νK := toCompactProb hKm y₀ ν
  rw [barycentricNormDist_def, weakTransportCost_restrict_compact hKm y₀
    (fun κK _ ↦ measurable_compactNormWeakCost_kernel κK) barycentricNormCost_map_val_eq hμK hνK,
    weakTransportCost_eq_sSup_boundedContinuous compactNormWeakCost_lsc_conv.1
      compactNormWeakCost_lsc_conv.2 μK νK]
  refine iSup_le fun φ₀ ↦ iSup_le fun ψ₀ ↦ iSup_le fun hadm ↦ ?_
  have hadm' (x : K) (p : ProbabilityMeasure K) :
      φ₀ x + ∫ y, ψ₀ y ∂(p : Measure K) ≤ ‖(x : E) - ∫ y : K, (y : E) ∂(p : Measure K)‖ :=
    (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 (hadm x p)
  let S := {a : StrongDual ℝ E × ℝ // ‖a.1‖ ≤ 1 ∧ ∀ y : K, a.1 (y : E) + a.2 ≤ -ψ₀ y}
  have _ : Nonempty S := ⟨⟨(0, -‖ψ₀‖), by simp, fun y ↦ by
    simpa [neg_le_neg_iff] using
      (le_abs_self _).trans (Real.norm_eq_abs _ ▸ ψ₀.norm_coe_le_norm y)⟩⟩
  let f : E → ℝ := fun z ↦ ⨆ a : S, a.1.1 z + a.1.2
  have hSb (z : E) : BddAbove (Set.range fun a : S ↦ a.1.1 z + a.1.2) :=
    ⟨‖z - (y₀ : E)‖ - ψ₀ y₀, Set.forall_mem_range.2 fun a ↦ by
      have := (map_sub a.1.1 z (y₀ : E)) ▸ (le_abs_self _).trans
        ((a.1.1.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) a.2.1))
      linarith [a.2.2 y₀]⟩
  have hf_c : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ciSup_le fun s ↦ by
    have : s.1.1 (a • x + b • y) + s.1.2 = a * (s.1.1 x + s.1.2) + b * (s.1.1 y + s.1.2) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith [show s.1.2 = (a + b) * s.1.2 by rw [hab, one_mul]]
    rw [this, smul_eq_mul, smul_eq_mul]; exact add_le_add
      (mul_le_mul_of_nonneg_left (le_ciSup (hSb x) s) ha)
      (mul_le_mul_of_nonneg_left (le_ciSup (hSb y) s) hb)⟩
  have hf_l : LipschitzWith 1 f := LipschitzWith.of_le_add_mul _ fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]; refine ciSup_le fun s ↦ ?_
    have := (map_sub s.1.1 x y) ▸ (le_abs_self _).trans
      ((s.1.1.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) s.2.1))
    linarith [le_ciSup (hSb y) s]
  have hφ_f (x₀ : K) : φ₀ x₀ ≤ f (x₀ : E) := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨L, c, hLn, hB, _⟩ := hahn_banach_barycentric_minorant φ₀ ψ₀ hadm' x₀ hε
    linarith [le_ciSup (hSb (x₀ : E)) ⟨(L, c), hLn, hB⟩]
  have hmap (ρ : Measure E) [IsProbabilityMeasure ρ] (hρK : ρ Kᶜ = 0) :
      ∫ y : K, f (y : E) ∂(toCompactProb hKm y₀ ρ : Measure K) = ∫ x, f x ∂ρ := by
    change ∫ y : K, (f ∘ Subtype.val) y ∂(ρ.map (compactRetract K y₀)) = _
    rw [integral_map (measurable_compactRetract hKm y₀).aemeasurable
      (hf_l.continuous.comp continuous_subtype_val).aestronglyMeasurable]
    exact integral_congr_ae ((ae_mem_of_compl_eq_zero hρK).mono fun x hx ↦
      congrArg f (compactRetract_val_eq_of_mem y₀ hx))
  have hfK : Continuous fun y : K ↦ f (y : E) := hf_l.continuous.comp continuous_subtype_val
  have h1 := (integral_mono (φ₀.integrable _) (integrable_continuous_compact (μK : Measure K) hfK)
    hφ_f).trans_eq (hmap μ hμK)
  have h2 := (hmap ν hνK).symm.trans_le (integral_mono
    (integrable_continuous_compact (νK : Measure K) hfK) ((-ψ₀).integrable _)
    fun y ↦ ciSup_le fun s ↦ s.2.2 y)
  have h2' : ∫ y, (-ψ₀) y ∂(νK : Measure K) = -∫ y, ψ₀ y ∂(νK : Measure K) := integral_neg _
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (le_iSup_of_le f <| le_iSup_of_le hf_c <|
    le_iSup (fun _ : LipschitzWith 1 f ↦ ENNReal.ofReal (∫ x, f x ∂μ - ∫ y, f y ∂ν)) hf_l)

/-- **Convex-$1$-Lipschitz-on-$K$ barycentric norm duality**. -/
theorem barycentricNormDist_eq_sSup_convexOn_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμK : μ Kᶜ = 0) (hνK : ν Kᶜ = 0) :
    barycentricNormDist μ ν = ⨆ (f : E → ℝ) (_ : ConvexOn ℝ K f) (_ : LipschitzOnWith 1 f K),
      ENNReal.ofReal (∫ x, f x ∂μ - ∫ y, f y ∂ν) := by
  refine le_antisymm ?_ (iSup_le fun f ↦ iSup_le fun hfc ↦ iSup_le fun hfl ↦ ?_)
  · rw [barycentricNormDist_eq_sSup_convex_lipschitz hK hμK hνK]
    exact iSup_le fun f ↦ iSup_le fun hc ↦ iSup_le fun hl ↦ le_iSup_of_le f <|
      le_iSup_of_le (hc.subset (subset_univ K) hKc) <| le_iSup (fun _ : LipschitzOnWith 1 f K ↦ _)
        (hl.lipschitzOnWith : LipschitzOnWith 1 f K)
  · obtain ⟨z₀, hz₀⟩ := nonempty_of_compl_eq_zero hμK; let _ : Nonempty K := ⟨⟨z₀, hz₀⟩⟩
    let F : E → ℝ := fun z ↦ ⨅ y : K, f y + ‖z - (y : E)‖
    have hFb (z : E) : BddBelow (Set.range fun y : K ↦ f y + ‖z - (y : E)‖) :=
      ⟨f z₀ - ‖z - z₀‖, Set.forall_mem_range.2 fun y ↦ by
        have hd : f z₀ - f y ≤ ‖z₀ - (y : E)‖ := (le_abs_self _).trans <| by
          simpa [Real.norm_eq_abs, dist_eq_norm] using hfl.dist_le_mul z₀ hz₀ y y.2
        have := (norm_sub_le_norm_sub_add_norm_sub z₀ z (y : E)).trans_eq (by rw [norm_sub_rev])
        linarith⟩
    have hFeq {x : E} (hx : x ∈ K) : F x = f x :=
      le_antisymm ((ciInf_le (hFb x) ⟨x, hx⟩).trans_eq (by simp)) (le_ciInf fun y ↦ by
        have hd : f x - f y ≤ ‖x - (y : E)‖ := (le_abs_self _).trans <| by
          simpa [Real.norm_eq_abs, dist_eq_norm] using hfl.dist_le_mul x hx y y.2
        linarith)
    have hFc : ConvexOn ℝ Set.univ F := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
      le_of_forall_pos_lt_add fun ε hε ↦ by
        obtain ⟨y₁, hy₁⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (F x) (half_pos hε))
        obtain ⟨y₂, hy₂⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (F y) (half_pos hε))
        let y₀ : K := ⟨a • (y₁ : E) + b • (y₂ : E), hKc y₁.2 y₂.2 ha hb hab⟩
        have hn : ‖(a • x + b • y) - (y₀ : E)‖ ≤ a * ‖x - (y₁ : E)‖ + b * ‖y - (y₂ : E)‖ := by
          rw [show (a • x + b • y) - (y₀ : E) = a • (x - (y₁ : E)) + b • (y - (y₂ : E)) by
            dsimp only [y₀]; rw [smul_sub, smul_sub]; abel]
          exact (norm_add_le _ _).trans_eq <| by
            simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        have hf_ab := hfc.2 y₁.2 y₂.2 ha hb hab; simp only [smul_eq_mul] at hf_ab
        have heps : a * (ε / 2) + b * (ε / 2) = ε / 2 := by rw [← add_mul, hab, one_mul]
        calc F (a • x + b • y) ≤ f (y₀ : E) + ‖(a • x + b • y) - (y₀ : E)‖ := ciInf_le (hFb _) y₀
          _ ≤ a * (f y₁ + ‖x - (y₁ : E)‖) + b * (f y₂ + ‖y - (y₂ : E)‖) := by linarith
          _ ≤ a * (F x + ε / 2) + b * (F y + ε / 2) := by gcongr
          _ < a * F x + b * F y + ε := by linarith⟩
    have hFl : LipschitzWith 1 F := LipschitzWith.of_le_add_mul _ fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm]; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (F y) hε)
      have := (norm_sub_le_norm_sub_add_norm_sub x y z).trans_eq (add_comm _ _)
      exact (ciInf_le (hFb x) z).trans_lt (by linarith)
    rw [integral_congr_ae ((ae_mem_of_compl_eq_zero hμK).mono fun x hx ↦ (hFeq hx).symm),
      integral_congr_ae ((ae_mem_of_compl_eq_zero hνK).mono fun y hy ↦ (hFeq hy).symm)]
    exact ofReal_sub_integral_le_barycentricNormDist hFc hFl
      (integrable_of_continuousOn_compact hK hμK hFl.continuous.continuousOn)
      (integrable_of_continuousOn_compact hK hνK hFl.continuous.continuousOn)

/-- Primal Markov-kernel attainment for `MeasureTheory.barycentricNormDist`. -/
theorem exists_isMarkovKernel_barycentricNormDist_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    (hK : IsCompact K) {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμK : μ Kᶜ = 0) (hνK : ν Kᶜ = 0) :
    ∃ κ : Kernel E E, IsMarkovKernel κ ∧ κ ∘ₘ μ = ν ∧
      ∫⁻ x, barycentricNormCost x (κ x) ∂μ = barycentricNormDist μ ν := by
  obtain ⟨z₀, hz₀⟩ := nonempty_of_compl_eq_zero hμK; let y₀ : K := ⟨z₀, hz₀⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hm := measurable_compactRetract hKm y₀
  obtain ⟨κK, hMK, hκK, hoptK⟩ := exists_isMarkovKernel_weakTransportCost_eq
    compactNormWeakCost_lsc_conv.1 compactNormWeakCost_lsc_conv.2
    (toCompactProb hKm y₀ μ) (toCompactProb hKm y₀ ν)
  let _ := hMK; let _ := Kernel.IsMarkovKernel.map κK measurable_subtype_coe
  let κ := (κK.map Subtype.val).comap (compactRetract K y₀) hm
  refine ⟨κ, inferInstance, liftKernelCompact_comp hKm y₀ hνK κK hκK, ?_⟩
  rw [barycentricNormDist_def, weakTransportCost_restrict_compact hKm y₀
    (fun κ' _ ↦ measurable_compactNormWeakCost_kernel κ') barycentricNormCost_map_val_eq hμK hνK,
    ← hoptK]
  change ∫⁻ x, barycentricNormCost x (κ x) ∂μ =
    ∫⁻ x : K, compactNormWeakCost K x (κK x) ∂(μ.map (compactRetract K y₀))
  rw [lintegral_map (measurable_compactNormWeakCost_kernel κK) hm]
  exact lintegral_congr_ae <| (ae_mem_of_compl_eq_zero hμK).mono fun x hx ↦ by
    simp only [κ, Kernel.comap_apply, Kernel.map_apply _ measurable_subtype_coe]
    exact (congrArg (fun z ↦ barycentricNormCost z _)
      (compactRetract_val_eq_of_mem y₀ hx).symm).trans (barycentricNormCost_map_val_eq _ _)

/-- Coupling-disintegration attainment for `MeasureTheory.barycentricNormDist`. -/
theorem exists_isCoupling_barycentricNormDist_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {K : Set E} (hK : IsCompact K) {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμK : μ Kᶜ = 0) (hνK : ν Kᶜ = 0) :
    ∃ (π : Measure (E × E)) (hπ : TauCeti.IsCoupling π μ ν),
      ∫⁻ x, barycentricNormCost x (@Measure.condKernel _ _ _ _ _ _ π hπ.isFiniteMeasure x) ∂μ =
        barycentricNormDist μ ν := by
  have _ : Nonempty E := ⟨(nonempty_of_compl_eq_zero hμK).some⟩
  obtain ⟨κ, hM, hκ, hopt⟩ := exists_isMarkovKernel_barycentricNormDist_eq hK hμK hνK; let _ := hM
  have hπ : TauCeti.IsCoupling (μ ⊗ₘ κ) μ ν := (TauCeti.isCoupling_compProd_iff μ κ).2 hκ
  exact ⟨μ ⊗ₘ κ, hπ, (lintegral_congr_ae ((((hπ.ae_eq_condKernel_iff_compProd_eq κ).2
    rfl).symm).mono fun x hx ↦ congrArg (barycentricNormCost x) hx)).trans hopt⟩

/-- **Strassen's theorem for compactly supported measures**. -/
theorem exists_isMartingaleCouplingMeasure_iff_convexOrder_of_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsCompact K) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμK : μ Kᶜ = 0) (hνK : ν Kᶜ = 0) :
    (∃ π : Measure (E × E), IsMartingaleCouplingMeasure π μ ν) ↔ ConvexOrder μ ν := by
  refine ⟨fun ⟨π, hπ⟩ ↦ hπ.convexOrder, fun hcx ↦ ?_⟩
  have hdist0 : barycentricNormDist μ ν = 0 := by
    rw [barycentricNormDist_eq_sSup_convex_lipschitz hK hμK hνK]
    refine nonpos_iff_eq_zero.1 <| iSup_le fun f ↦ iSup_le fun hfc ↦ iSup_le fun hfl ↦ ?_
    have hle := hcx.integral_le hfc hfl.continuous
      (integrable_of_continuousOn_compact hK hμK hfl.continuous.continuousOn)
      (integrable_of_continuousOn_compact hK hνK hfl.continuous.continuousOn)
    rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]; linarith
  have _ : Nonempty E := ⟨(nonempty_of_compl_eq_zero hμK).some⟩
  obtain ⟨π, hπ, hopt⟩ := exists_isCoupling_barycentricNormDist_eq hK hμK hνK
  rw [hdist0] at hopt; let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hμ_int := integrable_of_continuousOn_compact hK hμK (continuousOn_id : ContinuousOn id K)
  have hν_int := integrable_of_continuousOn_compact hK hνK (continuousOn_id : ContinuousOn id K)
  have hκ_int := Measure.ae_integrable_of_integrable_comp (hπ.condKernel_comp.symm ▸ hν_int)
  let g : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ‖x - ∫ y, y ∂(π.condKernel x)‖
  have hg_meas : Measurable g := ENNReal.continuous_ofReal.measurable.comp
    (measurable_id.sub measurable_id.stronglyMeasurable.integral_kernel.measurable).norm
  have hae_eq : (fun x ↦ barycentricNormCost x (π.condKernel x)) =ᵐ[μ] g := hκ_int.mono fun x hx ↦
    by change barycentricNormCost x (π.condKernel x) = g x
       rw [barycentricNormCost_apply, barycentricWeakCost_of_integrable _ _ hx]
  have hae_mean : ∀ᵐ x ∂μ, ∫ y, y ∂(π.condKernel x) = x :=
    ((lintegral_eq_zero_iff hg_meas).1 ((lintegral_congr_ae hae_eq).symm.trans hopt)).mono
      fun x hx ↦ (sub_eq_zero.1 (norm_le_zero_iff.1 (ENNReal.ofReal_eq_zero.1 hx))).symm
  exact ⟨π, isMartingaleCouplingMeasure_iff_condKernel.2 ⟨hπ, hμ_int, hν_int, hae_mean⟩⟩

end BarycentricNormDuality

end MeasureTheory
