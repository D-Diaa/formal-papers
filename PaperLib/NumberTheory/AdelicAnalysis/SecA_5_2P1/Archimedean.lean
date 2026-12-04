/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Operations
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Topology.Algebra.IsOpenUnits

/-!
# Archimedean $D'$- and $D''$-Sequences

This module establishes open symmetric $D'$- and $D''$-sequences (with auxiliary sets open,
symmetric, and containing the identity) on the standard archimedean locally compact groups:
finite-dimensional real normed spaces, positive reals `ℝ≥0ˣ`, real units `ℝˣ`, the additive circle
`AddCircle T` ($T > 0$), the unit circle `Circle`, complex units `ℂˣ`, and archimedean completions
`w.Completion`, their unit groups `(w.Completion)ˣ`, and their unit spheres `completionUnitSphere w`
for any infinite place `w` of a field `K`.

## Main declarations

- `MeasureTheory.isAddDPrimeSequence_ball`, `MeasureTheory.isAddDDoublePrimeSequence_ball`,
  `MeasureTheory.exists_open_symmetric_isAddDPrimeSequence_finiteDimensional`,
  `MeasureTheory.exists_open_symmetric_isAddDDoublePrimeSequence_finiteDimensional`:
  open symmetric additive $D'$- and $D''$-sequences on finite-dimensional real normed spaces.
- `MeasureTheory.expContinuousMulEquiv`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_nnrealUnits`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_nnrealUnits`:
  exponential isomorphism and open symmetric $D'$- and $D''$-sequences on `ℝ≥0ˣ`.
- `MeasureTheory.posRealUnits`, `MeasureTheory.posRealUnitsContinuousMulEquiv`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_realUnits`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_realUnits`:
  positive real units open subgroup and open symmetric $D'$- and $D''$-sequences on `ℝˣ`.
- `MeasureTheory.exists_open_symmetric_isAddDPrimeSequence_addCircle`,
  `MeasureTheory.exists_open_symmetric_isAddDDoublePrimeSequence_addCircle`,
  `MeasureTheory.addCircleContinuousMulEquivCircle`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_circle`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_circle`:
  open symmetric $D'$- and $D''$-sequences on `AddCircle T` and `Circle`.
- `MeasureTheory.complexUnitsPolarEquiv`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_complexUnits`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_complexUnits`:
  polar isomorphism and open symmetric $D'$- and $D''$-sequences on `ℂˣ`.
- `MeasureTheory.completionUnitSphere`, `MeasureTheory.completionUnitsPolarEquiv`,
  `MeasureTheory.exists_open_symmetric_isAddDPrimeSequence_infinitePlaceCompletion`,
  `MeasureTheory.exists_open_symmetric_isAddDDoublePrimeSequence_infinitePlaceCompletion`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_infinitePlaceCompletion_units`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_infinitePlaceCompletion_units`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_completionUnitSphere`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_completionUnitSphere`:
  polar splitting and open symmetric $D'$- and $D''$-sequences on archimedean completions, their
  unit groups, and their unit spheres.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### Helper lemmas -/

section Helpers

private lemma neg_ball_zero {E : Type*} [SeminormedAddCommGroup E] (r : ℝ) :
    -(Metric.ball (0 : E) r) = Metric.ball (0 : E) r := by
  ext x; simp [Metric.mem_ball, dist_zero_right]

private lemma ball_zero_add_neg_subset {E : Type*} [SeminormedAddCommGroup E] (r : ℝ) :
    Metric.ball (0 : E) r + -(Metric.ball (0 : E) r) ⊆ Metric.ball (0 : E) (2 * r) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [Set.mem_neg, Metric.mem_ball, dist_zero_right, norm_neg] at hb
  rw [Metric.mem_ball, dist_zero_right] at ha ⊢
  calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    _ < r + r := add_lt_add ha hb
    _ = 2 * r := (two_mul r).symm

private lemma borelSpace_units {M : Type*} [GroupWithZero M] [TopologicalSpace M]
    [ContinuousInv₀ M] [T1Space M] [MeasurableSpace M] [BorelSpace M] : BorelSpace Mˣ := by
  have hE : IsOpenEmbedding (Units.val : Mˣ → M) := IsOpenUnits.isOpenEmbedding_unitsVal
  refine (⟨Units.val_injective, MeasurableSpace.le_map_comap, fun s ⟨t, ht, hts⟩ ↦ by
    rw [← hts, Set.image_preimage_eq_inter_range]
    exact ht.inter hE.isOpen_range.measurableSet⟩ : MeasurableEmbedding (Units.val : Mˣ → M))
    |>.borelSpace hE.isInducing

private lemma secondCountable_units {M : Type*} [GroupWithZero M] [TopologicalSpace M]
    [ContinuousInv₀ M] [SecondCountableTopology M] : SecondCountableTopology Mˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

private lemma isHaarMeasure_map_ofAdd {G : Type*} [AddGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] :
    (μ.map Multiplicative.ofAdd).IsHaarMeasure := by
  have hEq : μ.map Multiplicative.ofAdd = (μ : Measure (Multiplicative G)) := by
    ext s hs; have hm : Measurable (Multiplicative.ofAdd : G → Multiplicative G) := fun _ h ↦ h
    rw [Measure.map_apply hm hs]; rfl
  rw [hEq]; exact TauCeti.instIsHaarMeasureMultiplicative μ

private lemma exists_ddp_multiplicative {G : Type*} [AddGroup G]
    [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)
    (hG : ∃ U V : ℕ → Set G, IsAddDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, -U k = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, -V k = V k) ∧ ∀ k, (0 : G) ∈ V k) :
    ∃ U' V' : ℕ → Set (Multiplicative G),
      IsDDoublePrimeSequence (μ.map Multiplicative.ofAdd) U' V' ∧
      (∀ k, IsOpen (U' k)) ∧ (∀ k, (U' k)⁻¹ = U' k) ∧
      (∀ k, IsOpen (V' k)) ∧ (∀ k, (V' k)⁻¹ = V' k) ∧ ∀ k, (1 : Multiplicative G) ∈ V' k := by
  obtain ⟨U, V, hUV, hoU, hsU, hoV, hsV, h0V⟩ := hG
  refine ⟨fun k ↦ Multiplicative.toAdd ⁻¹' U k, fun k ↦ Multiplicative.toAdd ⁻¹' V k,
    isDDoublePrimeSequence_multiplicative_iff.mpr hUV, hoU, fun k ↦ ?_, hoV, fun k ↦ ?_, h0V⟩
  · ext x; simp only [Set.mem_inv, Set.mem_preimage]
    simpa [Set.mem_neg] using congrArg (fun s : Set G ↦ Multiplicative.toAdd x ∈ s) (hsU k)
  · ext x; simp only [Set.mem_inv, Set.mem_preimage]
    simpa [Set.mem_neg] using congrArg (fun s : Set G ↦ Multiplicative.toAdd x ∈ s) (hsV k)

@[to_additive exists_addDDP_of_continuousAddEquiv]
private lemma exists_ddp_of_continuousMulEquiv
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    (e : G ≃ₜ* H) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (hG : ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k) :
    ∃ U' V' : ℕ → Set H, IsDDoublePrimeSequence ν U' V' ∧
      (∀ k, IsOpen (U' k)) ∧ (∀ k, (U' k)⁻¹ = U' k) ∧
      (∀ k, IsOpen (V' k)) ∧ (∀ k, (V' k)⁻¹ = V' k) ∧ ∀ k, (1 : H) ∈ V' k := by
  obtain ⟨U, V, hUV, hoU, hsU, hoV, hsV, h1V⟩ := hG
  have _ : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have himg_inv : ∀ s : Set G, (e '' s)⁻¹ = e '' s⁻¹ := fun s ↦ by
    ext y; simp only [Set.mem_inv, Set.mem_image]
    exact ⟨fun ⟨a, ha, hae⟩ ↦ ⟨a⁻¹, Set.inv_mem_inv.mpr ha, by rw [map_inv, hae, inv_inv]⟩,
      fun ⟨a, ha, hae⟩ ↦ ⟨a⁻¹, ha, by rw [map_inv, hae]⟩⟩
  refine ⟨fun k ↦ e '' U k, fun k ↦ e '' V k,
    (isDDoublePrimeSequence_iff_of_isHaarMeasure (μ.map e) ν).mpr (hUV.map_continuousMulEquiv e),
    fun k ↦ e.toHomeomorph.isOpenMap _ (hoU k), fun k ↦ by rw [himg_inv, hsU k],
    fun k ↦ e.toHomeomorph.isOpenMap _ (hoV k), fun k ↦ by rw [himg_inv, hsV k],
    fun k ↦ ⟨1, h1V k, map_one e⟩⟩

private lemma exists_ddp_prod
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [MeasurableSpace G₁] [MeasurableSpace G₂]
    [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
    [SecondCountableTopology G₁] [BorelSpace G₁]
    [TopologicalSpace G₂] [IsTopologicalGroup G₂] [LocallyCompactSpace G₂]
    [SecondCountableTopology G₂] [BorelSpace G₂] [BorelSpace (G₁ × G₂)]
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μ₂ : Measure G₂) [μ₂.IsHaarMeasure]
    (ν : Measure (G₁ × G₂)) [ν.IsHaarMeasure]
    (h₁ : ∃ U₁ V₁ : ℕ → Set G₁, IsDDoublePrimeSequence μ₁ U₁ V₁ ∧
      (∀ k, IsOpen (U₁ k)) ∧ (∀ k, (U₁ k)⁻¹ = U₁ k) ∧
      (∀ k, IsOpen (V₁ k)) ∧ (∀ k, (V₁ k)⁻¹ = V₁ k) ∧ ∀ k, (1 : G₁) ∈ V₁ k)
    (h₂ : ∃ U₂ V₂ : ℕ → Set G₂, IsDDoublePrimeSequence μ₂ U₂ V₂ ∧
      (∀ k, IsOpen (U₂ k)) ∧ (∀ k, (U₂ k)⁻¹ = U₂ k) ∧
      (∀ k, IsOpen (V₂ k)) ∧ (∀ k, (V₂ k)⁻¹ = V₂ k) ∧ ∀ k, (1 : G₂) ∈ V₂ k) :
    ∃ U V : ℕ → Set (G₁ × G₂), IsDDoublePrimeSequence ν U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G₁ × G₂) ∈ V k := by
  obtain ⟨U₁, V₁, hUV₁, hoU₁, hsU₁, hoV₁, hsV₁, h1V₁⟩ := h₁
  obtain ⟨U₂, V₂, hUV₂, hoU₂, hsU₂, hoV₂, hsV₂, h1V₂⟩ := h₂
  have hinv : ∀ (s₁ : Set G₁) (s₂ : Set G₂), (s₁ ×ˢ s₂)⁻¹ = s₁⁻¹ ×ˢ s₂⁻¹ := fun _ _ ↦ by
    ext ⟨_, _⟩; simp
  refine ⟨fun k ↦ U₁ k ×ˢ U₂ k, fun k ↦ V₁ k ×ˢ V₂ k,
    (isDDoublePrimeSequence_iff_of_isHaarMeasure (μ₁.prod μ₂) ν).mpr (hUV₁.prod hUV₂),
    fun k ↦ (hoU₁ k).prod (hoU₂ k), fun k ↦ by rw [hinv, hsU₁ k, hsU₂ k],
    fun k ↦ (hoV₁ k).prod (hoV₂ k), fun k ↦ by rw [hinv, hsV₁ k, hsV₂ k],
    fun k ↦ ⟨h1V₁ k, h1V₂ k⟩⟩

@[to_additive exists_addDPrime_of_addDDoublePrime]
private lemma exists_dPrime_of_dDoublePrime {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {μ : Measure G}
    (h : ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k) :
    ∃ U : ℕ → Set G, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  obtain ⟨U, _, hUV, hoU, hsU, _, _, _⟩ := h
  exact ⟨U, hUV.isDPrimeSequence, hoU, hsU⟩

end Helpers

/-! ### 1. Finite-dimensional real normed spaces -/

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a finite-dimensional real normed space equipped with any additive Haar measure `μ`, any
antitone sequence of positive radii `r k → 0` yields an additive $D'$-sequence of open balls
`Metric.ball 0 (r k)`. -/
theorem isAddDPrimeSequence_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : ℕ → ℝ} (hrpos : ∀ k, 0 < r k) (hranti : Antitone r) (hr0 : Tendsto r atTop (𝓝 0)) :
    IsAddDPrimeSequence μ (fun k ↦ Metric.ball (0 : E) (r k)) := by
  have hcast : ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) =
      (((2 : ℝ≥0) ^ Module.finrank ℝ E : ℝ≥0) : ℝ≥0∞) := by
    rw [← NNReal.coe_ofNat, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  refine ⟨(isAddDSequence_iff_le).mpr ⟨fun k ↦ Metric.mem_ball_self (hrpos k),
    fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    fun k ↦ Metric.measure_ball_pos μ (0 : E) (hrpos k), fun _ ↦ measure_ball_lt_top,
    fun _ _ h ↦ Metric.ball_subset_ball (hranti h),
    ⟨(2 : ℝ≥0) ^ Module.finrank ℝ E, pow_pos (by norm_num) _, fun k ↦ ?_⟩⟩, fun W hW ↦ ?_⟩
  · calc μ (Metric.ball (0 : E) (r k) + -Metric.ball (0 : E) (r k))
        ≤ μ (Metric.ball (0 : E) (2 * r k)) := measure_mono (ball_zero_add_neg_subset (r k))
      _ = (((2 : ℝ≥0) ^ Module.finrank ℝ E : ℝ≥0) : ℝ≥0∞) * μ (Metric.ball (0 : E) (r k)) := by
        rw [Measure.addHaar_ball_mul_of_pos μ (0 : E) (by norm_num : (0 : ℝ) < 2) (r k), hcast]
  · obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hW
    obtain ⟨k, hk⟩ := (hr0.eventually (Iio_mem_nhds hεpos)).exists
    exact ⟨k, (Metric.ball_subset_ball (le_of_lt hk)).trans hε⟩

/-- On a finite-dimensional real normed space equipped with any additive Haar measure `μ`, any
antitone sequence of positive radii `r k → 0` yields an additive $D''$-sequence given by
`U k = Metric.ball 0 (r k)` and `V k = Metric.ball 0 (r k / 2)`. -/
theorem isAddDDoublePrimeSequence_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : ℕ → ℝ} (hrpos : ∀ k, 0 < r k) (hranti : Antitone r) (hr0 : Tendsto r atTop (𝓝 0)) :
    IsAddDDoublePrimeSequence μ (fun k ↦ Metric.ball (0 : E) (r k))
      (fun k ↦ Metric.ball (0 : E) (r k / 2)) := by
  have hcast : ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) =
      (((2 : ℝ≥0) ^ Module.finrank ℝ E : ℝ≥0) : ℝ≥0∞) := by
    rw [← NNReal.coe_ofNat, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  refine ⟨isAddDPrimeSequence_ball μ hrpos hranti hr0,
    fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    fun k ↦ by
      simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
        ball_zero_add_neg_subset (E := E) (r k / 2),
    ⟨(2 : ℝ≥0) ^ Module.finrank ℝ E, pow_pos (by norm_num) _, fun k ↦ ?_⟩⟩
  dsimp only
  have hEq : μ (Metric.ball (0 : E) (r k)) =
      (((2 : ℝ≥0) ^ Module.finrank ℝ E : ℝ≥0) : ℝ≥0∞) * μ (Metric.ball (0 : E) (r k / 2)) := by
    conv_lhs => rw [show r k = 2 * (r k / 2) by ring]
    rw [Measure.addHaar_ball_mul_of_pos μ (0 : E) (by norm_num : (0 : ℝ) < 2) (r k / 2), hcast]
  exact hEq.le

/-- Every finite-dimensional real normed space admits an open symmetric additive $D''$-sequence
whose auxiliary sets are open, symmetric, and contain `0`, for any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDDoublePrimeSequence_finiteDimensional
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ U V : ℕ → Set E, IsAddDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, -U k = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, -V k = V k) ∧ ∀ k, (0 : E) ∈ V k := by
  let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hrpos : ∀ k, 0 < r k := fun _ ↦ by positivity
  have hranti : Antitone r := fun _ _ hmn ↦ one_div_le_one_div_of_le (by positivity) (by gcongr)
  exact ⟨fun k ↦ Metric.ball (0 : E) (r k), fun k ↦ Metric.ball (0 : E) (r k / 2),
    isAddDDoublePrimeSequence_ball μ hrpos hranti tendsto_one_div_add_atTop_nhds_zero_nat,
    fun _ ↦ Metric.isOpen_ball, fun k ↦ neg_ball_zero (r k),
    fun _ ↦ Metric.isOpen_ball, fun k ↦ neg_ball_zero (r k / 2),
    fun k ↦ Metric.mem_ball_self (half_pos (hrpos k))⟩

/-- Every finite-dimensional real normed space admits an open symmetric additive $D'$-sequence for
any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDPrimeSequence_finiteDimensional
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set E, IsAddDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, -U k = U k :=
  exists_addDPrime_of_addDDoublePrime
    (exists_open_symmetric_isAddDDoublePrimeSequence_finiteDimensional μ)

end FiniteDimensional

/-! ### 2. Positive reals `ℝ≥0ˣ` -/

section NNRealUnits

/-- The exponential continuous group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ`, sending
`Multiplicative.ofAdd x` to `Real.exp x` as a unit of `ℝ≥0`, with inverse `Real.log`. -/
noncomputable def expContinuousMulEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ :=
  let e : Multiplicative ℝ ≃* ℝ≥0ˣ :=
    { toFun := fun x ↦ Units.mk0 ⟨Real.exp (Multiplicative.toAdd x), (Real.exp_pos _).le⟩
        (NNReal.coe_ne_zero.mp (Real.exp_pos _).ne')
      invFun := fun u ↦ Multiplicative.ofAdd (Real.log ((u : ℝ≥0) : ℝ))
      left_inv := fun x ↦ by
        change Multiplicative.ofAdd (Real.log (Real.exp (Multiplicative.toAdd x))) = x
        rw [Real.log_exp]; rfl
      right_inv := fun u ↦ Units.ext <| NNReal.eq <|
        Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt u))
      map_mul' := fun x y ↦ Units.ext <| NNReal.eq <|
        Real.exp_add (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  { toMulEquiv := e
    continuous_toFun := Continuous.of_coeHom_comp (f := e.toMonoidHom) <|
      Continuous.subtype_mk (Real.continuous_exp.comp continuous_id) _
    continuous_invFun := Real.continuousOn_log.comp_continuous
      (NNReal.continuous_coe.comp Units.continuous_val)
      fun u ↦ (NNReal.coe_pos.mpr (Units.zero_lt u)).ne' }

/-- Evaluating `expContinuousMulEquiv` on `x` yields `Real.exp (Multiplicative.toAdd x)` in `ℝ`. -/
@[simp]
theorem coe_expContinuousMulEquiv_apply (x : Multiplicative ℝ) :
    ((expContinuousMulEquiv x : ℝ≥0) : ℝ) = Real.exp (Multiplicative.toAdd x) :=
  rfl

/-- Evaluating the inverse of `expContinuousMulEquiv` on `u : ℝ≥0ˣ` yields
`Multiplicative.ofAdd (Real.log u)`. -/
@[simp]
theorem expContinuousMulEquiv_symm_apply (u : ℝ≥0ˣ) :
    expContinuousMulEquiv.symm u = Multiplicative.ofAdd (Real.log ((u : ℝ≥0) : ℝ)) :=
  rfl

/-- `ℝ≥0ˣ` admits an open symmetric $D''$-sequence whose auxiliary sets are open, symmetric, and
contain `1`, for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_nnrealUnits
    (μ : Measure ℝ≥0ˣ) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set ℝ≥0ˣ, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : ℝ≥0ˣ) ∈ V k := by
  let _ : BorelSpace ℝ≥0ˣ := borelSpace_units
  let _ : SecondCountableTopology ℝ≥0ˣ := secondCountable_units
  have _ : ((volume : Measure ℝ).map Multiplicative.ofAdd).IsHaarMeasure :=
    isHaarMeasure_map_ofAdd (volume : Measure ℝ)
  exact exists_ddp_of_continuousMulEquiv expContinuousMulEquiv
    ((volume : Measure ℝ).map Multiplicative.ofAdd) μ
    (exists_ddp_multiplicative (volume : Measure ℝ)
      (exists_open_symmetric_isAddDDoublePrimeSequence_finiteDimensional (volume : Measure ℝ)))

/-- `ℝ≥0ˣ` admits an open symmetric $D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_nnrealUnits (μ : Measure ℝ≥0ˣ) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set ℝ≥0ˣ, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime (exists_open_symmetric_isDDoublePrimeSequence_nnrealUnits μ)

end NNRealUnits

/-! ### 3. Real units `ℝˣ` -/

section RealUnits

/-- The open subgroup of strictly positive real units inside `ℝˣ`. -/
def posRealUnits : OpenSubgroup ℝˣ where
  carrier := {x : ℝˣ | (0 : ℝ) < (x : ℝ)}
  mul_mem' {a b} ha hb := show (0 : ℝ) < ((a * b : ℝˣ) : ℝ) by
    rw [Units.val_mul]; exact mul_pos ha hb
  one_mem' := show (0 : ℝ) < ((1 : ℝˣ) : ℝ) by norm_num
  inv_mem' {x} hx := show (0 : ℝ) < ((x⁻¹ : ℝˣ) : ℝ) by
    rw [Units.val_inv_eq_inv_val]; exact inv_pos.mpr hx
  isOpen' := isOpen_lt continuous_const Units.continuous_val

/-- Membership characterization for `posRealUnits`. -/
@[simp]
theorem mem_posRealUnits (x : ℝˣ) : x ∈ posRealUnits ↔ (0 : ℝ) < (x : ℝ) :=
  Iff.rfl

/-- Continuous group isomorphism between the open subgroup `posRealUnits` of `ℝˣ` and `ℝ≥0ˣ`. -/
noncomputable def posRealUnitsContinuousMulEquiv : posRealUnits ≃ₜ* ℝ≥0ˣ :=
  let e : posRealUnits ≃* ℝ≥0ˣ :=
    { toFun := fun x ↦ Units.mk0 ⟨(x.1 : ℝ), (mem_posRealUnits x.1 |>.mp x.2).le⟩
        (NNReal.coe_ne_zero.mp (mem_posRealUnits x.1 |>.mp x.2).ne')
      invFun := fun u ↦ ⟨Units.mk0 ((u : ℝ≥0) : ℝ) (NNReal.coe_pos.mpr (Units.zero_lt u)).ne',
        (mem_posRealUnits _).mpr (NNReal.coe_pos.mpr (Units.zero_lt u))⟩
      left_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun _ ↦ Units.ext (NNReal.eq rfl)
      map_mul' := fun _ _ ↦ Units.ext (NNReal.eq rfl) }
  { toMulEquiv := e
    continuous_toFun := Continuous.of_coeHom_comp (f := e.toMonoidHom) <|
      Continuous.subtype_mk (Units.continuous_val.comp continuous_subtype_val) _
    continuous_invFun := continuous_induced_rng.mpr <|
      Continuous.of_coeHom_comp (f := (SubgroupClass.subtype posRealUnits).comp
        e.symm.toMonoidHom) (NNReal.continuous_coe.comp Units.continuous_val) }

/-- Forward evaluation of `posRealUnitsContinuousMulEquiv` on the underlying real number. -/
@[simp]
theorem coe_posRealUnitsContinuousMulEquiv_apply (x : posRealUnits) :
    ((posRealUnitsContinuousMulEquiv x : ℝ≥0) : ℝ) = (x.1 : ℝ) :=
  rfl

/-- Inverse evaluation of `posRealUnitsContinuousMulEquiv` on the underlying real number. -/
@[simp]
theorem coe_posRealUnitsContinuousMulEquiv_symm_apply (u : ℝ≥0ˣ) :
    ((posRealUnitsContinuousMulEquiv.symm u : ℝˣ) : ℝ) = ((u : ℝ≥0) : ℝ) :=
  rfl

/-- `ℝˣ` admits an open symmetric $D''$-sequence whose auxiliary sets are open, symmetric, and
contain `1`, for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_realUnits (μ : Measure ℝˣ) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set ℝˣ, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : ℝˣ) ∈ V k := by
  let _ : BorelSpace ℝˣ := borelSpace_units
  let _ : SecondCountableTopology ℝˣ := secondCountable_units
  let _ : SecondCountableTopology posRealUnits :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing ((↑) : posRealUnits → ℝˣ))
      |>.secondCountableTopology
  let _ : BorelSpace ℝ≥0ˣ := borelSpace_units
  let _ : SecondCountableTopology ℝ≥0ˣ := secondCountable_units
  let μpos : Measure posRealUnits := μ.comap ((↑) : posRealUnits → ℝˣ)
  let ν : Measure ℝ≥0ˣ := μpos.map posRealUnitsContinuousMulEquiv
  have _ : ν.IsHaarMeasure := posRealUnitsContinuousMulEquiv.isHaarMeasure_map μpos
  exact (exists_open_symmetric_isDDoublePrimeSequence_openSubgroup_iff posRealUnits μ).mpr <|
    exists_ddp_of_continuousMulEquiv posRealUnitsContinuousMulEquiv.symm ν μpos
      (exists_open_symmetric_isDDoublePrimeSequence_nnrealUnits ν)

/-- `ℝˣ` admits an open symmetric $D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_realUnits (μ : Measure ℝˣ) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set ℝˣ, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime (exists_open_symmetric_isDDoublePrimeSequence_realUnits μ)

end RealUnits

/-! ### 4. `AddCircle T` and `Circle` -/

section AddCircleAndCircle

private lemma volume_ball_addCircle {T : ℝ} [hT : Fact (0 < T)] {r : ℝ} (hrT : 2 * r ≤ T) :
    (volume : Measure (AddCircle T)) (Metric.ball (0 : AddCircle T) r) =
      ENNReal.ofReal (2 * r) := by
  rw [← measure_congr (AddCircle.closedBall_ae_eq_ball (T := T) (x := 0) (ε := r)),
    AddCircle.volume_closedBall, min_eq_right hrT]

/-- For `T > 0`, `AddCircle T` admits an open symmetric additive $D''$-sequence whose auxiliary
sets are open, symmetric, and contain `0`, for any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDDoublePrimeSequence_addCircle {T : ℝ} [hT : Fact (0 < T)]
    (μ : Measure (AddCircle T)) [μ.IsAddHaarMeasure] :
    ∃ U V : ℕ → Set (AddCircle T), IsAddDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, -U k = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, -V k = V k) ∧ ∀ k, (0 : AddCircle T) ∈ V k := by
  let r : ℕ → ℝ := fun k ↦ T / (8 * ((k : ℝ) + 1))
  have hTpos : 0 < T := hT.out
  have hrpos : ∀ k, 0 < r k := fun _ ↦ by positivity
  have hr4 : ∀ k, 4 * r k ≤ T := fun k ↦ by
    have h1 : r k ≤ T / 8 := div_le_div_of_nonneg_left hTpos.le (by norm_num) (by linarith)
    linarith
  have hr2 : ∀ k, 2 * r k ≤ T := fun k ↦ by linarith [hrpos k, hr4 k]
  have hranti : Antitone r := fun _ _ hmn ↦
    div_le_div_of_nonneg_left hTpos.le (by positivity) (by gcongr)
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have hEq : r = fun k : ℕ ↦ (T / 8) * (1 / ((k : ℝ) + 1)) := by
      funext k; dsimp only [r]; rw [div_mul_div_comm, mul_one]
    rw [hEq]; simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (T / 8))
  have hDDvol : IsAddDDoublePrimeSequence (volume : Measure (AddCircle T))
      (fun k ↦ Metric.ball (0 : AddCircle T) (r k))
      (fun k ↦ Metric.ball (0 : AddCircle T) (r k / 2)) := by
    refine ⟨⟨(isAddDSequence_iff_le).mpr ⟨fun k ↦ Metric.mem_ball_self (hrpos k),
      fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet,
      fun k ↦ by
        rw [volume_ball_addCircle (hr2 k)]
        exact ENNReal.ofReal_pos.mpr (by linarith [hrpos k]),
      fun k ↦ by rw [volume_ball_addCircle (hr2 k)]; exact ENNReal.ofReal_lt_top,
      fun _ _ h ↦ Metric.ball_subset_ball (hranti h), ⟨2, by norm_num, fun k ↦ ?_⟩⟩,
      fun W hW ↦ ?_⟩, fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet,
      fun k ↦ by
        simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
          ball_zero_add_neg_subset (E := AddCircle T) (r k / 2),
      ⟨2, by norm_num, fun k ↦ ?_⟩⟩
    · calc volume (Metric.ball (0 : AddCircle T) (r k) + -Metric.ball (0 : AddCircle T) (r k))
          ≤ volume (Metric.ball (0 : AddCircle T) (2 * r k)) :=
            measure_mono (ball_zero_add_neg_subset (r k))
        _ = ENNReal.ofReal (2 * (2 * r k)) := volume_ball_addCircle (by linarith [hr4 k])
        _ = ((2 : ℝ≥0) : ℝ≥0∞) * volume (Metric.ball (0 : AddCircle T) (r k)) := by
          rw [volume_ball_addCircle (hr2 k), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
    · obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hW
      obtain ⟨k, hk⟩ := (hr0.eventually (Iio_mem_nhds hεpos)).exists
      exact ⟨k, (Metric.ball_subset_ball (le_of_lt hk)).trans hε⟩
    · dsimp only
      rw [volume_ball_addCircle (hr2 k), volume_ball_addCircle (by linarith [hrpos k, hr2 k]),
        show (2 * r k : ℝ) = 2 * (2 * (r k / 2)) by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
  exact ⟨fun k ↦ Metric.ball (0 : AddCircle T) (r k),
    fun k ↦ Metric.ball (0 : AddCircle T) (r k / 2),
    (isAddDDoublePrimeSequence_iff_of_isAddHaarMeasure (volume : Measure (AddCircle T)) μ).mpr
      hDDvol,
    fun _ ↦ Metric.isOpen_ball, fun k ↦ neg_ball_zero (r k),
    fun _ ↦ Metric.isOpen_ball, fun k ↦ neg_ball_zero (r k / 2),
    fun k ↦ Metric.mem_ball_self (half_pos (hrpos k))⟩

/-- For `T > 0`, `AddCircle T` admits an open symmetric additive $D'$-sequence for any additive
Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDPrimeSequence_addCircle {T : ℝ} [hT : Fact (0 < T)]
    (μ : Measure (AddCircle T)) [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set (AddCircle T),
      IsAddDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, -U k = U k :=
  exists_addDPrime_of_addDDoublePrime (exists_open_symmetric_isAddDDoublePrimeSequence_addCircle μ)

/-- Continuous group isomorphism `Multiplicative (AddCircle (2 * Real.pi)) ≃ₜ* Circle` induced by
`AddCircle.homeomorphCircle'`. -/
noncomputable def addCircleContinuousMulEquivCircle :
    Multiplicative (AddCircle (2 * Real.pi)) ≃ₜ* Circle where
  toFun x := AddCircle.homeomorphCircle' (Multiplicative.toAdd x)
  invFun z := Multiplicative.ofAdd (AddCircle.homeomorphCircle'.symm z)
  left_inv x := by
    change Multiplicative.ofAdd
      (AddCircle.homeomorphCircle'.symm (AddCircle.homeomorphCircle' (Multiplicative.toAdd x))) = x
    rw [AddCircle.homeomorphCircle'.symm_apply_apply]; rfl
  right_inv z := AddCircle.homeomorphCircle'.apply_symm_apply z
  map_mul' x y := Real.Angle.toCircle_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  continuous_toFun := AddCircle.homeomorphCircle'.continuous
  continuous_invFun := AddCircle.homeomorphCircle'.symm.continuous

/-- Forward evaluation of `addCircleContinuousMulEquivCircle`. -/
@[simp]
theorem addCircleContinuousMulEquivCircle_apply (x : Multiplicative (AddCircle (2 * Real.pi))) :
    addCircleContinuousMulEquivCircle x = AddCircle.homeomorphCircle' (Multiplicative.toAdd x) :=
  rfl

/-- Inverse evaluation of `addCircleContinuousMulEquivCircle`. -/
@[simp]
theorem addCircleContinuousMulEquivCircle_symm_apply (z : Circle) :
    addCircleContinuousMulEquivCircle.symm z =
      Multiplicative.ofAdd (AddCircle.homeomorphCircle'.symm z) :=
  rfl

/-- The multiplicative unit circle `Circle` admits an open symmetric $D''$-sequence whose auxiliary
sets are open, symmetric, and contain `1`, for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_circle (μ : Measure Circle)
    [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set Circle, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : Circle) ∈ V k := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have _ : ((volume : Measure (AddCircle (2 * Real.pi))).map Multiplicative.ofAdd).IsHaarMeasure :=
    isHaarMeasure_map_ofAdd (volume : Measure (AddCircle (2 * Real.pi)))
  exact exists_ddp_of_continuousMulEquiv addCircleContinuousMulEquivCircle
    ((volume : Measure (AddCircle (2 * Real.pi))).map Multiplicative.ofAdd) μ
    (exists_ddp_multiplicative (volume : Measure (AddCircle (2 * Real.pi)))
      (exists_open_symmetric_isAddDDoublePrimeSequence_addCircle
        (volume : Measure (AddCircle (2 * Real.pi)))))

/-- The multiplicative unit circle `Circle` admits an open symmetric $D'$-sequence for any Haar
measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_circle (μ : Measure Circle) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set Circle, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime (exists_open_symmetric_isDDoublePrimeSequence_circle μ)

end AddCircleAndCircle

/-! ### 5. Complex units `ℂˣ` -/

section ComplexUnits

/-- Polar decomposition continuous group isomorphism `ℂˣ ≃ₜ* ℝ≥0ˣ × Circle`, sending `z` to
`(‖z‖₊, z / ‖z‖)`. -/
noncomputable def complexUnitsPolarEquiv : ℂˣ ≃ₜ* ℝ≥0ˣ × Circle :=
  let e : ℂˣ ≃* ℝ≥0ˣ × Circle :=
    { toFun := fun z ↦
        (Units.mk0 ‖(z : ℂ)‖₊ (nnNorm_ne_zero_iff.mpr z.ne_zero),
          ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
            change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
            rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
              Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr z.ne_zero)]⟩)
      invFun := fun p ↦ Units.mk0 (((p.1 : ℝ≥0) : ℝ) * (p.2 : ℂ))
        (mul_ne_zero (by exact_mod_cast (NNReal.coe_pos.mpr (Units.zero_lt p.1)).ne')
          p.2.coe_ne_zero)
      left_inv := fun z ↦ Units.ext <| by
        have hz : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr z.ne_zero)
        change (((‖(z : ℂ)‖₊ : ℝ) : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ))) = (z : ℂ)
        simp [mul_div_cancel₀ _ hz]
      right_inv := fun p ↦ Prod.ext
        (Units.ext <| NNReal.eq <| by
          change ‖((((p.1 : ℝ≥0) : ℝ) : ℂ) * (p.2 : ℂ))‖ = ((p.1 : ℝ≥0) : ℝ)
          simp [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)])
        (Subtype.ext <| by
          have hp : (((p.1 : ℝ≥0) : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (NNReal.coe_pos.mpr (Units.zero_lt p.1)).ne'
          change ((((p.1 : ℝ≥0) : ℝ) : ℂ) * (p.2 : ℂ)) /
            (‖((((p.1 : ℝ≥0) : ℝ) : ℂ) * (p.2 : ℂ))‖ : ℂ) = (p.2 : ℂ)
          simp [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _),
            mul_div_cancel_left₀ _ hp])
      map_mul' := fun z w ↦ Prod.ext (Units.ext <| NNReal.eq <| by simp)
        (Subtype.ext <| by
          change ((z * w : ℂˣ) : ℂ) / (‖((z * w : ℂˣ) : ℂ)‖ : ℂ) =
            ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ))
          simp only [Units.val_mul, norm_mul, Complex.ofReal_mul]; ring) }
  { toMulEquiv := e
    continuous_toFun := Continuous.prodMk
      (Continuous.of_coeHom_comp (f := (MonoidHom.fst ℝ≥0ˣ Circle).comp e.toMonoidHom)
        (continuous_nnNorm.comp Units.continuous_val))
      (continuous_induced_rng.mpr <| Units.continuous_val.div
        (Complex.continuous_ofReal.comp (continuous_norm.comp Units.continuous_val))
        fun z ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))
    continuous_invFun := Continuous.of_coeHom_comp (f := e.symm.toMonoidHom) <|
      (Complex.continuous_ofReal.comp
        (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd) }

/-- Radial component of `complexUnitsPolarEquiv`. -/
@[simp]
theorem complexUnitsPolarEquiv_fst_coe (z : ℂˣ) :
    ((complexUnitsPolarEquiv z).1 : ℝ≥0) = ‖(z : ℂ)‖₊ :=
  rfl

/-- Angular component of `complexUnitsPolarEquiv`. -/
@[simp]
theorem complexUnitsPolarEquiv_snd_coe (z : ℂˣ) :
    ((complexUnitsPolarEquiv z).2 : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ) :=
  rfl

/-- Inverse evaluation of `complexUnitsPolarEquiv`. -/
@[simp]
theorem complexUnitsPolarEquiv_symm_coe (p : ℝ≥0ˣ × Circle) :
    ((complexUnitsPolarEquiv.symm p : ℂˣ) : ℂ) = (((p.1 : ℝ≥0) : ℝ) : ℂ) * (p.2 : ℂ) :=
  rfl

/-- `ℂˣ` admits an open symmetric $D''$-sequence whose auxiliary sets are open, symmetric, and
contain `1`, for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_complexUnits
    (μ : Measure ℂˣ) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set ℂˣ, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : ℂˣ) ∈ V k := by
  let _ : BorelSpace ℂˣ := borelSpace_units
  let _ : SecondCountableTopology ℂˣ := secondCountable_units
  let _ : BorelSpace ℝ≥0ˣ := borelSpace_units
  let _ : SecondCountableTopology ℝ≥0ˣ := secondCountable_units
  have _ : ((volume : Measure ℝ).map Multiplicative.ofAdd).IsHaarMeasure :=
    isHaarMeasure_map_ofAdd (volume : Measure ℝ)
  let μ₁ : Measure ℝ≥0ˣ := ((volume : Measure ℝ).map Multiplicative.ofAdd).map expContinuousMulEquiv
  have _ : μ₁.IsHaarMeasure := expContinuousMulEquiv.isHaarMeasure_map _
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have _ : ((volume : Measure (AddCircle (2 * Real.pi))).map Multiplicative.ofAdd).IsHaarMeasure :=
    isHaarMeasure_map_ofAdd (volume : Measure (AddCircle (2 * Real.pi)))
  let μ₂ : Measure Circle :=
    ((volume : Measure (AddCircle (2 * Real.pi))).map Multiplicative.ofAdd).map
      addCircleContinuousMulEquivCircle
  have _ : μ₂.IsHaarMeasure := addCircleContinuousMulEquivCircle.isHaarMeasure_map _
  exact exists_ddp_of_continuousMulEquiv complexUnitsPolarEquiv.symm (μ₁.prod μ₂) μ <|
    exists_ddp_prod μ₁ μ₂ (μ₁.prod μ₂)
      (exists_open_symmetric_isDDoublePrimeSequence_nnrealUnits μ₁)
      (exists_open_symmetric_isDDoublePrimeSequence_circle μ₂)

/-- `ℂˣ` admits an open symmetric $D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_complexUnits (μ : Measure ℂˣ) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set ℂˣ, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime (exists_open_symmetric_isDDoublePrimeSequence_complexUnits μ)

end ComplexUnits

/-! ### 6. Archimedean completions `w.Completion`, `(w.Completion)ˣ`, and unit spheres -/

section InfinitePlaceCompletion

open NumberField NumberField.InfinitePlace

variable {K : Type*} [Field K]

private lemma secondCountable_infinitePlaceCompletion (w : InfinitePlace K) :
    SecondCountableTopology w.Completion := by
  rcases isReal_or_isComplex w with hw | hw
  · exact ((Completion.isometryEquivRealOfIsReal hw).toHomeomorph |>.isEmbedding)
      |>.secondCountableTopology
  · exact ((Completion.isometryEquivComplexOfIsComplex hw).toHomeomorph |>.isEmbedding)
      |>.secondCountableTopology

/-- The archimedean completion `w.Completion` at any infinite place `w` admits an open symmetric
additive $D''$-sequence whose auxiliary sets are open, symmetric, and contain `0`, for any additive
Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDDoublePrimeSequence_infinitePlaceCompletion
    (w : InfinitePlace K) [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    (μ : Measure w.Completion) [μ.IsAddHaarMeasure] :
    ∃ U V : ℕ → Set w.Completion, IsAddDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, -U k = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, -V k = V k) ∧ ∀ k, (0 : w.Completion) ∈ V k := by
  let _ : SecondCountableTopology w.Completion := secondCountable_infinitePlaceCompletion w
  rcases isReal_or_isComplex w with hw | hw
  · let e : w.Completion ≃ₜ+ ℝ :=
      { toAddEquiv := (Completion.ringEquivRealOfIsReal hw).toAddEquiv
        continuous_toFun := (Completion.isometryEquivRealOfIsReal hw).continuous
        continuous_invFun := (Completion.isometryEquivRealOfIsReal hw).symm.continuous }
    exact exists_addDDP_of_continuousAddEquiv e.symm (volume : Measure ℝ) μ
      (exists_open_symmetric_isAddDDoublePrimeSequence_finiteDimensional (volume : Measure ℝ))
  · let e : w.Completion ≃ₜ+ ℂ :=
      { toAddEquiv := (Completion.ringEquivComplexOfIsComplex hw).toAddEquiv
        continuous_toFun := (Completion.isometryEquivComplexOfIsComplex hw).continuous
        continuous_invFun := (Completion.isometryEquivComplexOfIsComplex hw).symm.continuous }
    exact exists_addDDP_of_continuousAddEquiv e.symm (volume : Measure ℂ) μ
      (exists_open_symmetric_isAddDDoublePrimeSequence_finiteDimensional (volume : Measure ℂ))

/-- The archimedean completion `w.Completion` at any infinite place `w` admits an open symmetric
additive $D'$-sequence for any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDPrimeSequence_infinitePlaceCompletion
    (w : InfinitePlace K) [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    (μ : Measure w.Completion) [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set w.Completion,
      IsAddDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, -U k = U k :=
  exists_addDPrime_of_addDDoublePrime
    (exists_open_symmetric_isAddDDoublePrimeSequence_infinitePlaceCompletion w μ)

/-- The unit group `(w.Completion)ˣ` at any infinite place `w` admits an open symmetric
$D''$-sequence whose auxiliary sets are open, symmetric, and contain `1`, for any Haar measure
`μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_infinitePlaceCompletion_units
    (w : InfinitePlace K) [MeasurableSpace (w.Completion)ˣ]
    [BorelSpace (w.Completion)ˣ] (μ : Measure (w.Completion)ˣ) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (w.Completion)ˣ, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : (w.Completion)ˣ) ∈ V k := by
  let _ : SecondCountableTopology w.Completion := secondCountable_infinitePlaceCompletion w
  let _ : SecondCountableTopology (w.Completion)ˣ := secondCountable_units
  rcases isReal_or_isComplex w with hw | hw
  · let _ : BorelSpace ℝˣ := borelSpace_units
    let _ : SecondCountableTopology ℝˣ := secondCountable_units
    let e : (w.Completion)ˣ ≃ₜ* ℝˣ := Units.mapContinuousMulEquiv
      { toMulEquiv := (Completion.ringEquivRealOfIsReal hw).toMulEquiv
        continuous_toFun := (Completion.isometryEquivRealOfIsReal hw).continuous
        continuous_invFun := (Completion.isometryEquivRealOfIsReal hw).symm.continuous }
    let ν : Measure ℝˣ := μ.map e
    have _ : ν.IsHaarMeasure := e.isHaarMeasure_map μ
    exact exists_ddp_of_continuousMulEquiv e.symm ν μ
      (exists_open_symmetric_isDDoublePrimeSequence_realUnits ν)
  · let _ : BorelSpace ℂˣ := borelSpace_units
    let _ : SecondCountableTopology ℂˣ := secondCountable_units
    let e : (w.Completion)ˣ ≃ₜ* ℂˣ := Units.mapContinuousMulEquiv
      { toMulEquiv := (Completion.ringEquivComplexOfIsComplex hw).toMulEquiv
        continuous_toFun := (Completion.isometryEquivComplexOfIsComplex hw).continuous
        continuous_invFun := (Completion.isometryEquivComplexOfIsComplex hw).symm.continuous }
    let ν : Measure ℂˣ := μ.map e
    have _ : ν.IsHaarMeasure := e.isHaarMeasure_map μ
    exact exists_ddp_of_continuousMulEquiv e.symm ν μ
      (exists_open_symmetric_isDDoublePrimeSequence_complexUnits ν)

/-- The unit group `(w.Completion)ˣ` at any infinite place `w` admits an open symmetric
$D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_infinitePlaceCompletion_units
    (w : InfinitePlace K) [MeasurableSpace (w.Completion)ˣ]
    [BorelSpace (w.Completion)ˣ] (μ : Measure (w.Completion)ˣ) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (w.Completion)ˣ,
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime
    (exists_open_symmetric_isDDoublePrimeSequence_infinitePlaceCompletion_units w μ)

/-- The norm-$1$ subgroup (unit sphere) `{u : (w.Completion)ˣ | ‖(u : w.Completion)‖ = 1}` of the
unit group of the archimedean completion at an infinite place `w`. -/
def completionUnitSphere (w : InfinitePlace K) : Subgroup (w.Completion)ˣ where
  carrier := {u : (w.Completion)ˣ | ‖(u : w.Completion)‖ = 1}
  mul_mem' {u v} hu hv := show ‖((u * v : (w.Completion)ˣ) : w.Completion)‖ = 1 by
    rw [Units.val_mul, norm_mul, hu, hv, mul_one]
  one_mem' := show ‖((1 : (w.Completion)ˣ) : w.Completion)‖ = 1 by rw [Units.val_one, norm_one]
  inv_mem' {u} hu := show ‖((u⁻¹ : (w.Completion)ˣ) : w.Completion)‖ = 1 by
    rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]

/-- Membership characterization for `completionUnitSphere w`. -/
@[simp]
theorem mem_completionUnitSphere (w : InfinitePlace K) (u : (w.Completion)ˣ) :
    u ∈ completionUnitSphere w ↔ ‖(u : w.Completion)‖ = 1 :=
  Iff.rfl

/-- The real embedding of a positive real unit into `w.Completion` is nonzero. -/
theorem ofReal_unit_ne_zero (w : InfinitePlace K) (r : ℝ≥0ˣ) :
    Completion.ofReal w ((r : ℝ≥0) : ℝ) ≠ 0 := by
  intro h
  have hnorm : ‖Completion.ofReal w ((r : ℝ≥0) : ℝ)‖ = 0 := by rw [h, norm_zero]
  rw [Completion.norm_ofReal, abs_of_nonneg (NNReal.coe_nonneg _)] at hnorm
  exact (NNReal.coe_pos.mpr (Units.zero_lt r)).ne' hnorm

/-- The canonical polar splitting `(w.Completion)ˣ ≃ₜ* ℝ≥0ˣ × completionUnitSphere w` for any
infinite place `w`, sending `u` to `(‖u‖₊, u / ofReal w ‖u‖)`. -/
noncomputable def completionUnitsPolarEquiv (w : InfinitePlace K) :
    (w.Completion)ˣ ≃ₜ* ℝ≥0ˣ × completionUnitSphere w :=
  let e : (w.Completion)ˣ ≃* ℝ≥0ˣ × completionUnitSphere w :=
    { toFun := fun u ↦
        let r : ℝ≥0ˣ := Units.mk0 ‖(u : w.Completion)‖₊ (nnNorm_ne_zero_iff.mpr u.ne_zero)
        (r, ⟨u * (Units.mk0 (Completion.ofReal w ((r : ℝ≥0) : ℝ)) (ofReal_unit_ne_zero w r))⁻¹, by
          change ‖((u * (Units.mk0 (Completion.ofReal w ((r : ℝ≥0) : ℝ))
            (ofReal_unit_ne_zero w r))⁻¹ : (w.Completion)ˣ) : w.Completion)‖ = 1
          rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, norm_mul, norm_inv,
            Completion.norm_ofReal, abs_of_nonneg (NNReal.coe_nonneg _)]
          exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr u.ne_zero)⟩)
      invFun := fun p ↦
        Units.mk0 (Completion.ofReal w ((p.1 : ℝ≥0) : ℝ)) (ofReal_unit_ne_zero w p.1) * p.2.1
      left_inv := fun u ↦ Units.ext <| by
        have hne : Completion.ofReal w ‖(u : w.Completion)‖ ≠ 0 :=
          ofReal_unit_ne_zero w (Units.mk0 ‖(u : w.Completion)‖₊ (nnNorm_ne_zero_iff.mpr u.ne_zero))
        change Completion.ofReal w ‖(u : w.Completion)‖ *
          ((u : w.Completion) * (Completion.ofReal w ‖(u : w.Completion)‖)⁻¹) = (u : w.Completion)
        rw [mul_comm (Completion.ofReal w ‖(u : w.Completion)‖), mul_assoc, inv_mul_cancel₀ hne,
          mul_one]
      right_inv := fun p ↦ by
        have hnorm : ‖((Units.mk0 (Completion.ofReal w ((p.1 : ℝ≥0) : ℝ))
            (ofReal_unit_ne_zero w p.1) * p.2.1 : (w.Completion)ˣ) : w.Completion)‖ =
            ((p.1 : ℝ≥0) : ℝ) := by
          have hp2 : ‖(p.2.1 : w.Completion)‖ = 1 := (mem_completionUnitSphere w p.2.1).mp p.2.2
          rw [Units.val_mul, Units.val_mk0, norm_mul, Completion.norm_ofReal,
            abs_of_nonneg (NNReal.coe_nonneg _), hp2, mul_one]
        refine Prod.ext (Units.ext (NNReal.eq hnorm)) (Subtype.ext <| Units.ext ?_)
        change (Completion.ofReal w ((p.1 : ℝ≥0) : ℝ) * (p.2.1 : w.Completion)) *
          (Completion.ofReal w ‖((Units.mk0 (Completion.ofReal w ((p.1 : ℝ≥0) : ℝ))
              (ofReal_unit_ne_zero w p.1) * p.2.1 : (w.Completion)ˣ) : w.Completion)‖)⁻¹ =
          (p.2.1 : w.Completion)
        rw [hnorm, mul_comm (Completion.ofReal w ((p.1 : ℝ≥0) : ℝ)), mul_assoc,
          mul_inv_cancel₀ (ofReal_unit_ne_zero w p.1), mul_one]
      map_mul' := fun u v ↦ Prod.ext (Units.ext <| NNReal.eq <| by simp)
        (Subtype.ext <| Units.ext <| by
          change ((u * v : (w.Completion)ˣ) : w.Completion) *
            (Completion.ofReal w ‖((u * v : (w.Completion)ˣ) : w.Completion)‖)⁻¹ =
            ((u : w.Completion) * (Completion.ofReal w ‖(u : w.Completion)‖)⁻¹) *
            ((v : w.Completion) * (Completion.ofReal w ‖(v : w.Completion)‖)⁻¹)
          rw [Units.val_mul, norm_mul, map_mul, mul_inv]; ring) }
  { toMulEquiv := e
    continuous_toFun := Continuous.prodMk
      (Continuous.of_coeHom_comp (f := (MonoidHom.fst ℝ≥0ˣ (completionUnitSphere w)).comp
        e.toMonoidHom) (continuous_nnNorm.comp Units.continuous_val))
      (continuous_induced_rng.mpr <| Continuous.of_coeHom_comp
        (f := (SubgroupClass.subtype (completionUnitSphere w)).comp
          ((MonoidHom.snd ℝ≥0ˣ (completionUnitSphere w)).comp e.toMonoidHom)) <|
        (Units.continuous_val.mul ((Completion.continuous_ofReal w).comp
          (continuous_norm.comp Units.continuous_coe_inv))).congr fun u ↦ by
          change (u : w.Completion) * Completion.ofReal w ‖((u⁻¹ : (w.Completion)ˣ) : w.Completion)‖
            = (u : w.Completion) * (Completion.ofReal w ‖(u : w.Completion)‖)⁻¹
          rw [Units.val_inv_eq_inv_val, norm_inv, map_inv₀])
    continuous_invFun := Continuous.of_coeHom_comp (f := e.symm.toMonoidHom) <|
      ((Completion.continuous_ofReal w).comp
        (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_fst))).mul
        (Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd)) }

/-- Radial component of `completionUnitsPolarEquiv w`. -/
@[simp]
theorem completionUnitsPolarEquiv_fst_coe (w : InfinitePlace K) (u : (w.Completion)ˣ) :
    ((completionUnitsPolarEquiv w u).1 : ℝ≥0) = ‖(u : w.Completion)‖₊ :=
  rfl

/-- Inverse evaluation of `completionUnitsPolarEquiv w`. -/
@[simp]
theorem completionUnitsPolarEquiv_symm_coe (w : InfinitePlace K)
    (p : ℝ≥0ˣ × completionUnitSphere w) :
    ((completionUnitsPolarEquiv w).symm p : w.Completion) =
      Completion.ofReal w ((p.1 : ℝ≥0) : ℝ) * (p.2.1 : w.Completion) :=
  rfl

private noncomputable def completionUnitSphereEquivCircle {w : InfinitePlace K}
    (hw : w.IsComplex) : completionUnitSphere w ≃ₜ* Circle :=
  let e : completionUnitSphere w ≃* Circle :=
    { toFun := fun u ↦ ⟨Completion.ringEquivComplexOfIsComplex hw (u.1 : w.Completion), by
        change Completion.ringEquivComplexOfIsComplex hw (u.1 : w.Completion) ∈ Metric.sphere 0 1
        rw [mem_sphere_zero_iff_norm, ← (mem_completionUnitSphere w u.1).mp u.2]
        exact (Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
          (map_zero _) (u.1 : w.Completion)⟩
      invFun := fun z ↦ ⟨Units.mk0 ((Completion.ringEquivComplexOfIsComplex hw).symm (z : ℂ))
          (fun h ↦ z.coe_ne_zero <| by
            have h0 := congrArg (Completion.ringEquivComplexOfIsComplex hw) h
            rwa [RingEquiv.apply_symm_apply, map_zero] at h0), by
        change ‖(Completion.ringEquivComplexOfIsComplex hw).symm (z : ℂ)‖ = 1
        have hiso := (Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)
          ((Completion.ringEquivComplexOfIsComplex hw).symm (z : ℂ))
        rw [← hiso, ← Completion.ringEquivComplexOfIsComplex_apply hw, RingEquiv.apply_symm_apply]
        exact z.norm_coe⟩
      left_inv := fun _ ↦ Subtype.ext (Units.ext
        ((Completion.ringEquivComplexOfIsComplex hw).symm_apply_apply _))
      right_inv := fun _ ↦ Subtype.ext
        ((Completion.ringEquivComplexOfIsComplex hw).apply_symm_apply _)
      map_mul' := fun u v ↦ Subtype.ext (map_mul (Completion.ringEquivComplexOfIsComplex hw)
        (u.1 : w.Completion) (v.1 : w.Completion)) }
  { toMulEquiv := e
    continuous_toFun := continuous_induced_rng.mpr <|
      (Completion.isometryEquivComplexOfIsComplex hw).continuous.comp
        (Units.continuous_val.comp continuous_subtype_val)
    continuous_invFun := continuous_induced_rng.mpr <| Continuous.of_coeHom_comp
      (f := (SubgroupClass.subtype (completionUnitSphere w)).comp e.symm.toMonoidHom)
      (((Completion.isometryEquivComplexOfIsComplex hw).symm |>.continuous).comp
        continuous_subtype_val) }

private lemma finite_completionUnitSphere_of_isReal {w : InfinitePlace K} (hw : w.IsReal) :
    Finite (completionUnitSphere w) := by
  let e := Completion.ringEquivRealOfIsReal hw
  let f : completionUnitSphere w → Bool := fun u ↦ decide (0 ≤ e (u.1 : w.Completion))
  refine Finite.of_injective f fun u v huv ↦ ?_
  have hnorm_eq : ∀ x : completionUnitSphere w, |e (x.1 : w.Completion)| = 1 := fun x ↦ by
    have h := (Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
      (map_zero _) (x.1 : w.Completion)
    have hx : ‖(x.1 : w.Completion)‖ = 1 := (mem_completionUnitSphere w x.1).mp x.2
    rw [hx, Real.norm_eq_abs] at h; exact h
  have heq : e (u.1 : w.Completion) = e (v.1 : w.Completion) := by
    rcases eq_or_eq_neg_of_abs_eq (hnorm_eq u) with hu | hu <;>
      rcases eq_or_eq_neg_of_abs_eq (hnorm_eq v) with hv | hv
    · rw [hu, hv]
    · exfalso; dsimp only [f] at huv; rw [hu, hv] at huv; norm_num at huv
    · exfalso; dsimp only [f] at huv; rw [hu, hv] at huv; norm_num at huv
    · rw [hu, hv]
  exact Subtype.ext (Units.ext (e.injective heq))

/-- The norm-$1$ subgroup `completionUnitSphere w` of `(w.Completion)ˣ` admits an open symmetric
$D''$-sequence whose auxiliary sets are open, symmetric, and contain `1`, for any Haar measure
`μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_completionUnitSphere
    (w : InfinitePlace K) [MeasurableSpace (completionUnitSphere w)]
    [BorelSpace (completionUnitSphere w)] (μ : Measure (completionUnitSphere w))
    [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (completionUnitSphere w), IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧
      ∀ k, (1 : completionUnitSphere w) ∈ V k := by
  let _ : SecondCountableTopology w.Completion := secondCountable_infinitePlaceCompletion w
  let _ : SecondCountableTopology (w.Completion)ˣ := secondCountable_units
  let _ : SecondCountableTopology (completionUnitSphere w) :=
    (Topology.IsInducing.subtypeVal :
      Topology.IsInducing ((↑) : completionUnitSphere w → (w.Completion)ˣ)).secondCountableTopology
  rcases isReal_or_isComplex w with hw | hw
  · have _ : Finite (completionUnitSphere w) := finite_completionUnitSphere_of_isReal hw
    let _ : DiscreteTopology (completionUnitSphere w) := Finite.instDiscreteTopology
    have hmul : ({1} : Set (completionUnitSphere w)) * ({1} : Set (completionUnitSphere w))⁻¹ =
        {1} := by ext x; simp
    have hD : IsDPrimeSequence μ (fun _ ↦ ({1} : Set (completionUnitSphere w))) :=
      ⟨(isDSequence_iff_le).mpr ⟨fun _ ↦ rfl,
        fun _ ↦ (isOpen_discrete _).measurableSet.nullMeasurableSet,
        fun _ ↦ (isOpen_discrete _).measure_pos μ (Set.singleton_nonempty 1),
        fun _ ↦ isCompact_singleton.measure_lt_top,
        fun _ _ _ ↦ Subset.rfl, ⟨1, one_pos, fun _ ↦ by rw [hmul]; simp⟩⟩,
        fun W hW ↦ ⟨0, Set.singleton_subset_iff.mpr (mem_of_mem_nhds hW)⟩⟩
    exact ⟨fun _ ↦ {1}, fun _ ↦ {1},
      ⟨hD, fun _ ↦ (isOpen_discrete _).measurableSet.nullMeasurableSet,
        fun _ ↦ by rw [hmul], ⟨1, one_pos, fun _ ↦ by simp⟩⟩,
      fun _ ↦ isOpen_discrete _, fun _ ↦ by ext x; simp,
      fun _ ↦ isOpen_discrete _, fun _ ↦ by ext x; simp, fun _ ↦ rfl⟩
  · let _ : CompactSpace (completionUnitSphere w) :=
      (completionUnitSphereEquivCircle hw).symm.toHomeomorph.compactSpace
    let ν : Measure Circle := μ.map (completionUnitSphereEquivCircle hw)
    have _ : ν.IsHaarMeasure := (completionUnitSphereEquivCircle hw).isHaarMeasure_map μ
    exact exists_ddp_of_continuousMulEquiv (completionUnitSphereEquivCircle hw).symm ν μ
      (exists_open_symmetric_isDDoublePrimeSequence_circle ν)

/-- The norm-$1$ subgroup `completionUnitSphere w` of `(w.Completion)ˣ` admits an open symmetric
$D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_completionUnitSphere
    (w : InfinitePlace K) [MeasurableSpace (completionUnitSphere w)]
    [BorelSpace (completionUnitSphere w)] (μ : Measure (completionUnitSphere w))
    [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (completionUnitSphere w),
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime
    (exists_open_symmetric_isDDoublePrimeSequence_completionUnitSphere w μ)

end InfinitePlaceCompletion

end MeasureTheory
