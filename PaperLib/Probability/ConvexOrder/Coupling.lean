module

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.ConvexOrder.Dilation
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Conditional Jensen Contraction and One-Step Martingale Couplings

This module develops random-variable and measure-level (transport-plan) one-step martingale
couplings on real normed and Banach Borel spaces, connecting Mathlib's conditional Jensen inequality
and `TauCeti`'s transport-plan coupling (`TauCeti.IsCoupling`) and kernel disintegration
infrastructure to the convex stochastic orders `ProbabilityTheory.ConvexOrder`,
`ProbabilityTheory.IsConvexOrderLe`, and `ProbabilityTheory.IsCallConvexOrder`, as well as Markov
dilation kernels (`ProbabilityTheory.IsDilationKernel`). We establish cylinder set-integral
characterizations, conditional Jensen contraction on Banach, finite-dimensional, and one-dimensional
spaces, Strassen coupling necessity and pushforward plans, semi-direct product and regular
conditional kernel characterizations, call-option and potential bridges for dilation kernels, and
non-vacuity / non-tautology witnesses.

## Main declarations

* `ProbabilityTheory.IsMartingaleCoupling`: random-variable one-step martingale coupling `(X, Y)`
  under a finite measure `P` via `P[Y | MeasurableSpace.comap X _] =ᵐ[P] X`.
* `ProbabilityTheory.IsMartingaleCouplingMeasure`: transport-plan one-step martingale coupling `π`
  between `μ` and `ν`, combining `TauCeti.IsCoupling π μ ν` with
  `IsMartingaleCoupling Prod.fst Prod.snd π`.
* `ProbabilityTheory.convexOrder_map_of_condExp_eq`, `ProbabilityTheory.convexOrder_map_condExp`:
  conditional Jensen contraction for `ProbabilityTheory.ConvexOrder` on real Banach Borel spaces.
* `ProbabilityTheory.isConvexOrderLe_map_of_condExp_eq`,
  `ProbabilityTheory.isConvexOrderLe_map_condExp`,
  `ProbabilityTheory.callPriceMeasure_map_condExp_le`,
  `ProbabilityTheory.measurePotential_map_condExp_le`,
  `ProbabilityTheory.isCallConvexOrder_map_condExp`: conditional Jensen contraction for
  `ProbabilityTheory.IsConvexOrderLe`, call-option prices, potential transforms, and
  `ProbabilityTheory.IsCallConvexOrder` over finite measure spaces.
* `ProbabilityTheory.IsMartingaleCoupling.isMartingaleCouplingMeasure_map`,
  `ProbabilityTheory.IsMartingaleCoupling.isCallConvexOrder`: joint pushforward plan and
  call-option order necessity for random-variable martingale couplings.
* `ProbabilityTheory.IsMartingaleCouplingMeasure.convexOrder`,
  `ProbabilityTheory.IsMartingaleCouplingMeasure.isConvexOrderLe`,
  `ProbabilityTheory.IsMartingaleCouplingMeasure.isCallConvexOrder`: necessity of convex and
  call-option orders for transport-plan martingale couplings.
* `ProbabilityTheory.isMartingaleCouplingMeasure_compProd_of_ae`,
  `ProbabilityTheory.isMartingaleCouplingMeasure_compProd`,
  `ProbabilityTheory.IsDilationKernel.isMartingaleCouplingMeasure_compProd`,
  `ProbabilityTheory.isMartingaleCouplingMeasure_iff_condKernel`: semi-direct product and regular
  conditional kernel disintegration characterizations of transport-plan martingale couplings.
* `ProbabilityTheory.IsDilationKernel.callPayoff_le_callPriceMeasure`,
  `ProbabilityTheory.IsDilationKernel.abs_sub_le_measurePotential`,
  `ProbabilityTheory.IsDilationKernel.isCallConvexOrder_comp`: call-option price, potential, and
  `ProbabilityTheory.IsCallConvexOrder` pushforward dominance for
  `ProbabilityTheory.IsDilationKernel`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace ProbabilityTheory

section Helpers

private lemma aestronglyMeasurable_comap_of_integrable {Ω E : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {X : Ω → E}
    (hX_meas : Measurable X) (hX_int : Integrable X P) :
    AEStronglyMeasurable[MeasurableSpace.comap X ‹MeasurableSpace E›] X P := by
  refine AEStronglyMeasurable.of_trim hX_meas.comap_le ?_
  rw [aestronglyMeasurable_iff_aemeasurable_separable]
  refine ⟨(@comap_measurable Ω E ‹MeasurableSpace E› X).aemeasurable, ?_⟩
  obtain ⟨t, ht_sep, ht_ae⟩ := hX_int.aestronglyMeasurable.isSeparable_ae_range
  refine ⟨closure t, ht_sep.closure, ?_⟩
  have hmeas_compl : MeasurableSet[MeasurableSpace.comap X ‹MeasurableSpace E›]
      {ω | X ω ∉ closure t} := ⟨(closure t)ᶜ, isClosed_closure.measurableSet.compl, rfl⟩
  rw [ae_iff, trim_measurableSet_eq hX_meas.comap_le hmeas_compl, ← ae_iff]
  exact ht_ae.mono fun _ hω ↦ subset_closure hω

private lemma integrable_id_map_of_integrable {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {X : Ω → E}
    (hX : Integrable X P) : Integrable (id : E → E) (P.map X) :=
  (integrable_map_measure hX.aestronglyMeasurable.aestronglyMeasurable_id_map
    hX.aemeasurable).mpr hX

end Helpers

/-! ### Random-variable one-step martingale couplings -/

section IsMartingaleCoupling

variable {Ω E : Type*} [m₀ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Random variables `X, Y : Ω → E` valued in a measurable real normed space `E` form a
**random-variable one-step martingale coupling** under a measure `P` on `(Ω, m₀)` if `P` is a
finite measure, `X` is measurable, both `X` and `Y` are Bochner integrable under `P`, and
`P[Y | MeasurableSpace.comap X ‹MeasurableSpace E›] =ᵐ[P] X`. -/
def IsMartingaleCoupling (X Y : Ω → E) (P : Measure Ω) : Prop :=
  IsFiniteMeasure P ∧ Measurable X ∧ Integrable X P ∧ Integrable Y P ∧
    P[Y | MeasurableSpace.comap X ‹MeasurableSpace E›] =ᵐ[P] X

/-- Definitional unfolding of `ProbabilityTheory.IsMartingaleCoupling`. -/
lemma isMartingaleCoupling_def (X Y : Ω → E) (P : Measure Ω) :
    IsMartingaleCoupling X Y P =
      (IsFiniteMeasure P ∧ Measurable X ∧ Integrable X P ∧ Integrable Y P ∧
        P[Y | MeasurableSpace.comap X ‹MeasurableSpace E›] =ᵐ[P] X) := by rfl

/-- Characterization of `ProbabilityTheory.IsMartingaleCoupling` in terms of finiteness,
measurability, integrability, and the conditional-expectation identity `P[Y | σ(X)] =ᵐ[P] X`. -/
@[simp, grind =]
lemma isMartingaleCoupling_iff {X Y : Ω → E} {P : Measure Ω} :
    IsMartingaleCoupling X Y P ↔
      IsFiniteMeasure P ∧ Measurable X ∧ Integrable X P ∧ Integrable Y P ∧
        P[Y | MeasurableSpace.comap X ‹MeasurableSpace E›] =ᵐ[P] X := by rfl

/-- The ambient measure of a martingale coupling is finite. -/
lemma IsMartingaleCoupling.isFiniteMeasure {X Y : Ω → E} {P : Measure Ω}
    (h : IsMartingaleCoupling X Y P) : IsFiniteMeasure P := h.1

/-- The first component `X` of a martingale coupling `(X, Y)` is measurable. -/
lemma IsMartingaleCoupling.measurable_left {X Y : Ω → E} {P : Measure Ω}
    (h : IsMartingaleCoupling X Y P) : Measurable X := h.2.1

/-- The first component `X` of a martingale coupling `(X, Y)` is integrable. -/
lemma IsMartingaleCoupling.integrable_left {X Y : Ω → E} {P : Measure Ω}
    (h : IsMartingaleCoupling X Y P) : Integrable X P := h.2.2.1

/-- The second component `Y` of a martingale coupling `(X, Y)` is integrable. -/
lemma IsMartingaleCoupling.integrable_right {X Y : Ω → E} {P : Measure Ω}
    (h : IsMartingaleCoupling X Y P) : Integrable Y P := h.2.2.2.1

/-- Almost-everywhere martingale condition `P[Y | σ(X)] =ᵐ[P] X` of a martingale coupling. -/
lemma IsMartingaleCoupling.condExp_ae_eq {X Y : Ω → E} {P : Measure Ω}
    (h : IsMartingaleCoupling X Y P) :
    P[Y | MeasurableSpace.comap X ‹MeasurableSpace E›] =ᵐ[P] X := h.2.2.2.2

/-- Under a random-variable martingale coupling `(X, Y)` valued in a Banach space `E`, `X` and `Y`
have equal Bochner set integrals over `X ⁻¹' s` for every measurable set `s ⊆ E`. -/
theorem IsMartingaleCoupling.setIntegral_eq [CompleteSpace E] {X Y : Ω → E} {P : Measure Ω}
    (h : IsMartingaleCoupling X Y P) {s : Set E} (hs : MeasurableSet s) :
    ∫ ω in X ⁻¹' s, X ω ∂P = ∫ ω in X ⁻¹' s, Y ω ∂P := by
  have : IsFiniteMeasure P := h.isFiniteMeasure
  have hpre : MeasurableSet[MeasurableSpace.comap X ‹MeasurableSpace E›] (X ⁻¹' s) := ⟨s, hs, rfl⟩
  calc ∫ ω in X ⁻¹' s, X ω ∂P
      = ∫ ω in X ⁻¹' s, P[Y | MeasurableSpace.comap X ‹MeasurableSpace E›] ω ∂P :=
        setIntegral_congr_ae (h.measurable_left hs) (h.condExp_ae_eq.symm.mono fun _ hω _ ↦ hω)
    _ = ∫ ω in X ⁻¹' s, Y ω ∂P :=
        setIntegral_condExp h.measurable_left.comap_le h.integrable_right hpre

/-- Under a random-variable martingale coupling `(X, Y)` valued in a Banach space `E`, `X` and `Y`
have equal Bochner expectations `∫ ω, X ω ∂P = ∫ ω, Y ω ∂P`. -/
theorem IsMartingaleCoupling.integral_eq [CompleteSpace E] {X Y : Ω → E} {P : Measure Ω}
    (h : IsMartingaleCoupling X Y P) : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P := by
  have : IsFiniteMeasure P := h.isFiniteMeasure
  exact (integral_congr_ae h.condExp_ae_eq.symm).trans
    (integral_condExp h.measurable_left.comap_le)

/-- Characterization of `ProbabilityTheory.IsMartingaleCoupling` on a real Banach Borel space via
equality of Bochner set integrals over preimages `X ⁻¹' s` of measurable sets `s ⊆ E`. -/
theorem isMartingaleCoupling_iff_forall_setIntegral_eq [CompleteSpace E] [BorelSpace E]
    {X Y : Ω → E} {P : Measure Ω} :
    IsMartingaleCoupling X Y P ↔
      IsFiniteMeasure P ∧ Measurable X ∧ Integrable X P ∧ Integrable Y P ∧
        ∀ s : Set E, MeasurableSet s → ∫ ω in X ⁻¹' s, X ω ∂P = ∫ ω in X ⁻¹' s, Y ω ∂P := by
  refine ⟨fun h ↦ ⟨h.isFiniteMeasure, h.measurable_left, h.integrable_left, h.integrable_right,
    fun _ hs ↦ h.setIntegral_eq hs⟩, ?_⟩
  rintro ⟨hfin, hX_meas, hX_int, hY_int, hset⟩
  refine ⟨hfin, hX_meas, hX_int, hY_int, ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hX_meas.comap_le hY_int
    (fun _ _ _ ↦ hX_int.integrableOn) (fun u hu _ ↦ ?_)
    (aestronglyMeasurable_comap_of_integrable hX_meas hX_int)
  rcases hu with ⟨s, hs, rfl⟩
  exact hset s hs

/-- Any measurable integrable random variable `X : Ω → E` into a real Banach Borel space on a
finite measure space `(Ω, P)` forms a one-step martingale coupling `(X, X)` with itself. -/
theorem isMartingaleCoupling_self [CompleteSpace E] [BorelSpace E] {X : Ω → E} {P : Measure Ω}
    [IsFiniteMeasure P] (hX_meas : Measurable X) (hX_int : Integrable X P) :
    IsMartingaleCoupling X X P :=
  isMartingaleCoupling_iff_forall_setIntegral_eq.mpr ⟨inferInstance, hX_meas, hX_int, hX_int,
    fun _ _ ↦ rfl⟩

end IsMartingaleCoupling

/-! ### Measure-level (transport-plan) one-step martingale couplings -/

section IsMartingaleCouplingMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- A measure `π` on `E × E` is a **transport-plan one-step martingale coupling** between measures
`μ` and `ν` on `E` if `π` is a coupling of `μ` and `ν` (`TauCeti.IsCoupling π μ ν`) and the
coordinate projections `(Prod.fst, Prod.snd)` form a random-variable one-step martingale coupling
under `π`. -/
def IsMartingaleCouplingMeasure (π : Measure (E × E)) (μ ν : Measure E) : Prop :=
  TauCeti.IsCoupling π μ ν ∧ IsMartingaleCoupling Prod.fst Prod.snd π

/-- Definitional unfolding of `ProbabilityTheory.IsMartingaleCouplingMeasure`. -/
lemma isMartingaleCouplingMeasure_def (π : Measure (E × E)) (μ ν : Measure E) :
    IsMartingaleCouplingMeasure π μ ν =
      (TauCeti.IsCoupling π μ ν ∧ IsMartingaleCoupling Prod.fst Prod.snd π) := by rfl

/-- Characterization of `ProbabilityTheory.IsMartingaleCouplingMeasure` as a coupling of `μ` and
`ν` whose coordinate projections form a martingale coupling. -/
@[simp, grind =]
lemma isMartingaleCouplingMeasure_iff {π : Measure (E × E)} {μ ν : Measure E} :
    IsMartingaleCouplingMeasure π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧ IsMartingaleCoupling Prod.fst Prod.snd π := by rfl

/-- Unpacked characterization of `ProbabilityTheory.IsMartingaleCouplingMeasure`, discharging
measurability of the first coordinate projection `Prod.fst : E × E → E`. -/
theorem isMartingaleCouplingMeasure_iff' {π : Measure (E × E)} {μ ν : Measure E} :
    IsMartingaleCouplingMeasure π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧ IsFiniteMeasure π ∧
        Integrable (Prod.fst : E × E → E) π ∧ Integrable (Prod.snd : E × E → E) π ∧
        π[Prod.snd | MeasurableSpace.comap Prod.fst ‹MeasurableSpace E›] =ᵐ[π] Prod.fst := by
  rw [isMartingaleCouplingMeasure_iff, isMartingaleCoupling_iff]
  exact and_congr_right' ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, measurable_fst, h.2⟩⟩

/-- A martingale coupling measure is a coupling of its marginals. -/
lemma IsMartingaleCouplingMeasure.isCoupling {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMartingaleCouplingMeasure π μ ν) : TauCeti.IsCoupling π μ ν := h.1

/-- Coordinate projections under a martingale coupling measure form a martingale coupling. -/
lemma IsMartingaleCouplingMeasure.isMartingaleCoupling {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMartingaleCouplingMeasure π μ ν) : IsMartingaleCoupling Prod.fst Prod.snd π := h.2

/-- The first marginal of a martingale coupling measure `π` equals `μ`. -/
lemma IsMartingaleCouplingMeasure.fst_eq {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMartingaleCouplingMeasure π μ ν) : π.fst = μ := h.isCoupling.fst_eq

/-- The second marginal of a martingale coupling measure `π` equals `ν`. -/
lemma IsMartingaleCouplingMeasure.snd_eq {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMartingaleCouplingMeasure π μ ν) : π.snd = ν := h.isCoupling.snd_eq

/-- A martingale coupling measure is a finite measure. -/
lemma IsMartingaleCouplingMeasure.isFiniteMeasure {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMartingaleCouplingMeasure π μ ν) : IsFiniteMeasure π :=
  h.isMartingaleCoupling.isFiniteMeasure

/-- The left marginal of a martingale coupling measure is a finite measure. -/
lemma IsMartingaleCouplingMeasure.isFiniteMeasure_left {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMartingaleCouplingMeasure π μ ν) : IsFiniteMeasure μ := by
  have : IsFiniteMeasure π := h.isFiniteMeasure
  rw [← h.fst_eq]; infer_instance

/-- The right marginal of a martingale coupling measure is a finite measure. -/
lemma IsMartingaleCouplingMeasure.isFiniteMeasure_right {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMartingaleCouplingMeasure π μ ν) : IsFiniteMeasure ν := by
  have : IsFiniteMeasure π := h.isFiniteMeasure
  rw [← h.snd_eq]; infer_instance

/-- The first coordinate projection is integrable under a martingale coupling measure. -/
lemma IsMartingaleCouplingMeasure.integrable_fst {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMartingaleCouplingMeasure π μ ν) : Integrable (Prod.fst : E × E → E) π :=
  h.isMartingaleCoupling.integrable_left

/-- The second coordinate projection is integrable under a martingale coupling measure. -/
lemma IsMartingaleCouplingMeasure.integrable_snd {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMartingaleCouplingMeasure π μ ν) : Integrable (Prod.snd : E × E → E) π :=
  h.isMartingaleCoupling.integrable_right

/-- The identity map is integrable under the left marginal of a martingale coupling measure. -/
lemma IsMartingaleCouplingMeasure.integrable_id_left [BorelSpace E] {π : Measure (E × E)}
    {μ ν : Measure E} (h : IsMartingaleCouplingMeasure π μ ν) : Integrable (id : E → E) μ := by
  rw [← h.isCoupling.measurePreserving_fst.map_eq]
  exact integrable_id_map_of_integrable h.integrable_fst

/-- The identity map is integrable under the right marginal of a martingale coupling measure. -/
lemma IsMartingaleCouplingMeasure.integrable_id_right [BorelSpace E] {π : Measure (E × E)}
    {μ ν : Measure E} (h : IsMartingaleCouplingMeasure π μ ν) : Integrable (id : E → E) ν := by
  rw [← h.isCoupling.measurePreserving_snd.map_eq]
  exact integrable_id_map_of_integrable h.integrable_snd

/-- Almost-everywhere martingale condition `π[Prod.snd | σ(Prod.fst)] =ᵐ[π] Prod.fst`. -/
lemma IsMartingaleCouplingMeasure.condExp_snd_ae_eq {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMartingaleCouplingMeasure π μ ν) :
    π[Prod.snd | MeasurableSpace.comap Prod.fst ‹MeasurableSpace E›] =ᵐ[π] Prod.fst :=
  h.isMartingaleCoupling.condExp_ae_eq

/-- On a real Banach Borel space `E`, any transport-plan martingale coupling between `μ` and `ν`
certifies equality of Bochner barycenters `∫ x, x ∂μ = ∫ y, y ∂ν`. -/
theorem IsMartingaleCouplingMeasure.integral_id_eq [CompleteSpace E] [BorelSpace E]
    {π : Measure (E × E)} {μ ν : Measure E} (h : IsMartingaleCouplingMeasure π μ ν) :
    ∫ x, x ∂μ = ∫ y, y ∂ν := by
  rw [← h.isCoupling.integral_comp_fst (f := fun x ↦ x) h.integrable_id_left.aestronglyMeasurable,
    ← h.isCoupling.integral_comp_snd (f := fun y ↦ y) h.integrable_id_right.aestronglyMeasurable]
  exact h.isMartingaleCoupling.integral_eq

/-- Cylinder set-integral characterization of `ProbabilityTheory.IsMartingaleCouplingMeasure` on a
real Banach Borel space `E`. -/
theorem isMartingaleCouplingMeasure_iff_forall_setIntegral_eq [CompleteSpace E] [BorelSpace E]
    {π : Measure (E × E)} {μ ν : Measure E} :
    IsMartingaleCouplingMeasure π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧ IsFiniteMeasure μ ∧
        Integrable (id : E → E) μ ∧ Integrable (id : E → E) ν ∧
        ∀ s : Set E, MeasurableSet s → ∫ z in s ×ˢ Set.univ, z.2 ∂π = ∫ x in s, x ∂μ := by
  have hfst_set : ∀ (hπ : TauCeti.IsCoupling π μ ν), Integrable (id : E → E) μ →
      ∀ {s : Set E}, MeasurableSet s → ∫ z in Prod.fst ⁻¹' s, z.1 ∂π = ∫ x in s, x ∂μ := by
    intro hπ hμ s hs
    have hμ' : AEStronglyMeasurable (fun x ↦ x) (π.map Prod.fst) := by
      rw [hπ.measurePreserving_fst.map_eq]; exact hμ.aestronglyMeasurable
    rw [← hπ.measurePreserving_fst.map_eq, setIntegral_map hs hμ' measurable_fst.aemeasurable]
  refine ⟨fun h ↦ ⟨h.isCoupling, h.isFiniteMeasure_left, h.integrable_id_left,
    h.integrable_id_right, fun s hs ↦ ?_⟩, ?_⟩
  · rw [Set.prod_univ, ← hfst_set h.isCoupling h.integrable_id_left hs]
    exact (h.isMartingaleCoupling.setIntegral_eq hs).symm
  · rintro ⟨hπ, hfin_μ, hμ, hν, hset⟩
    have : IsFiniteMeasure π := hπ.isFiniteMeasure
    refine ⟨hπ, isMartingaleCoupling_iff_forall_setIntegral_eq.mpr
      ⟨this, measurable_fst, hπ.integrable_comp_fst hμ, hπ.integrable_comp_snd hν, fun s hs ↦ ?_⟩⟩
    have hsnd := hset s hs
    rw [Set.prod_univ] at hsnd
    exact (hfst_set hπ hμ hs).trans hsnd.symm

end IsMartingaleCouplingMeasure

/-! ### Conditional Jensen contraction -/

section ConditionalJensen

/-- **Conditional Jensen contraction (`ConvexOrder`)**: on a real Banach Borel space `E`, if
`X, Y : Ω → E` are Bochner integrable on a probability space `(Ω, m₀, P)` and `P[Y | m] =ᵐ[P] X`
for a sub-σ-algebra `m ≤ m₀`, then `ConvexOrder (P.map X) (P.map Y)` holds. -/
theorem convexOrder_map_of_condExp_eq {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀)
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : Integrable X P) (hY : Integrable Y P) (hcond : P[Y | m] =ᵐ[P] X) :
    ConvexOrder (P.map X) (P.map Y) := by
  rw [convexOrder_iff, hasFiniteFirstMoment_iff, hasFiniteFirstMoment_iff]
  refine ⟨⟨(Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance,
      integrable_id_map_of_integrable hX⟩,
    ⟨(Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance,
      integrable_id_map_of_integrable hY⟩,
    fun f hf hfc hfX hfY ↦ ?_⟩
  have hfX' : Integrable (f ∘ X) P :=
    (integrable_map_measure hfc.aestronglyMeasurable hX.aemeasurable).mp hfX
  have hfY' : Integrable (f ∘ Y) P :=
    (integrable_map_measure hfc.aestronglyMeasurable hY.aemeasurable).mp hfY
  rw [integral_map hX.aemeasurable hfc.aestronglyMeasurable,
    integral_map hY.aemeasurable hfc.aestronglyMeasurable]
  have h_ae : (f ∘ X) ≤ᵐ[P] P[f ∘ Y | m] := by
    filter_upwards [hcond, hf.map_condExp_le_univ hm hfc.lowerSemicontinuous hY hfY'] with ω h1 h2
    simpa only [Function.comp_apply, h1] using h2
  exact (integral_mono_ae hfX' integrable_condExp h_ae).trans_eq (integral_condExp hm)

/-- For any Bochner integrable random variable `X : Ω → E` on a probability space `(Ω, m₀, P)`
valued in a real Banach Borel space `E` and any sub-σ-algebra `m ≤ m₀`, the law of `P[X | m]`
precedes the law of `X` in `ProbabilityTheory.ConvexOrder`. -/
theorem convexOrder_map_condExp {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : Integrable X P) :
    ConvexOrder (P.map (P[X | m])) (P.map X) :=
  convexOrder_map_of_condExp_eq hm integrable_condExp hX EventuallyEq.rfl

/-- **Finite-dimensional conditional Jensen contraction (`IsConvexOrderLe`)**: on a
finite-dimensional real normed Borel space `E`, if `X, Y : Ω → E` are Bochner integrable on any
finite measure space `(Ω, m₀, P)` and `P[Y | m] =ᵐ[P] X` for a sub-σ-algebra `m ≤ m₀`, then
`IsConvexOrderLe (P.map X) (P.map Y)` holds. -/
theorem isConvexOrderLe_map_of_condExp_eq {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀)
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → E}
    (hX : Integrable X P) (hY : Integrable Y P) (hcond : P[Y | m] =ᵐ[P] X) :
    IsConvexOrderLe (P.map X) (P.map Y) := by
  rw [isConvexOrderLe_iff]
  refine ⟨integrable_id_map_of_integrable hX, integrable_id_map_of_integrable hY,
    fun f hf hfX hfY ↦ ?_⟩
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hfX' : Integrable (f ∘ X) P :=
    (integrable_map_measure hfc.aestronglyMeasurable hX.aemeasurable).mp hfX
  have hfY' : Integrable (f ∘ Y) P :=
    (integrable_map_measure hfc.aestronglyMeasurable hY.aemeasurable).mp hfY
  rw [integral_map hX.aemeasurable hfc.aestronglyMeasurable,
    integral_map hY.aemeasurable hfc.aestronglyMeasurable]
  have h_ae : (f ∘ X) ≤ᵐ[P] P[f ∘ Y | m] := by
    filter_upwards [hcond, hf.map_condExp_le_of_finiteDimensional hm hY hfY'] with ω h1 h2
    simpa only [Function.comp_apply, h1] using h2
  exact (integral_mono_ae hfX' integrable_condExp h_ae).trans_eq (integral_condExp hm)

/-- For any Bochner integrable random vector `X : Ω → E` in a finite-dimensional real normed Borel
space `E` on a finite measure space `(Ω, m₀, P)` and any sub-σ-algebra `m ≤ m₀`, the pushforward
laws satisfy `IsConvexOrderLe (P.map (P[X | m])) (P.map X)`. -/
theorem isConvexOrderLe_map_condExp {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (P : @Measure Ω m₀) [IsFiniteMeasure P]
    {X : Ω → E} (hX : Integrable X P) :
    IsConvexOrderLe (P.map (P[X | m])) (P.map X) :=
  isConvexOrderLe_map_of_condExp_eq hm integrable_condExp hX EventuallyEq.rfl

end ConditionalJensen

/-! ### Strassen coupling necessity and pushforward plans -/

section StrassenNecessity

/-- Every random-variable one-step martingale coupling `(X, Y)` on a probability space `(Ω, m₀, P)`
valued in a real Banach Borel space `E` satisfies `ConvexOrder (P.map X) (P.map Y)`. -/
theorem IsMartingaleCoupling.convexOrder {Ω E : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] (h : IsMartingaleCoupling X Y P) :
    ConvexOrder (P.map X) (P.map Y) :=
  convexOrder_map_of_condExp_eq h.measurable_left.comap_le h.integrable_left h.integrable_right
    h.condExp_ae_eq

/-- Every random-variable one-step martingale coupling `(X, Y)` on a finite measure space
`(Ω, m₀, P)` valued in a finite-dimensional real normed Borel space `E` satisfies
`IsConvexOrderLe (P.map X) (P.map Y)`. -/
theorem IsMartingaleCoupling.isConvexOrderLe {Ω E : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} {P : Measure Ω} (h : IsMartingaleCoupling X Y P) :
    IsConvexOrderLe (P.map X) (P.map Y) := by
  have : IsFiniteMeasure P := h.isFiniteMeasure
  exact isConvexOrderLe_map_of_condExp_eq h.measurable_left.comap_le h.integrable_left
    h.integrable_right h.condExp_ae_eq

/-- If `(X, Y)` is a random-variable one-step martingale coupling on `(Ω, m₀, P)` valued in a real
Banach Borel space `E`, then the joint pushforward law `P.map (fun ω ↦ (X ω, Y ω))` on `E × E` is
a transport-plan martingale coupling between `P.map X` and `P.map Y`. -/
theorem IsMartingaleCoupling.isMartingaleCouplingMeasure_map {Ω E : Type*}
    [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} {P : Measure Ω} (h : IsMartingaleCoupling X Y P) :
    IsMartingaleCouplingMeasure (P.map fun ω ↦ (X ω, Y ω)) (P.map X) (P.map Y) := by
  have : IsFiniteMeasure P := h.isFiniteMeasure
  have hX_ae : AEMeasurable X P := h.measurable_left.aemeasurable
  have hY_ae : AEMeasurable Y P := h.integrable_right.aemeasurable
  have hXY_ae : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX_ae.prodMk hY_ae
  have hπ : TauCeti.IsCoupling (P.map fun ω ↦ (X ω, Y ω)) (P.map X) (P.map Y) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hX_ae hY_ae rfl rfl
  have hX_id : Integrable (id : E → E) (P.map X) :=
    integrable_id_map_of_integrable h.integrable_left
  have hY_id : Integrable (id : E → E) (P.map Y) :=
    integrable_id_map_of_integrable h.integrable_right
  refine isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr
    ⟨hπ, inferInstance, hX_id, hY_id, fun s hs ↦ ?_⟩
  have hsnd_int : Integrable (Prod.snd : E × E → E) (P.map fun ω ↦ (X ω, Y ω)) :=
    hπ.integrable_comp_snd hY_id
  have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ Set.univ) = X ⁻¹' s := by ext; simp
  calc ∫ z in s ×ˢ Set.univ, z.2 ∂(P.map fun ω ↦ (X ω, Y ω))
      = ∫ ω in (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ Set.univ), Y ω ∂P :=
        setIntegral_map (hs.prod MeasurableSet.univ) hsnd_int.aestronglyMeasurable hXY_ae
    _ = ∫ ω in X ⁻¹' s, Y ω ∂P := by rw [hpre]
    _ = ∫ ω in X ⁻¹' s, X ω ∂P := (h.setIntegral_eq hs).symm
    _ = ∫ x in s, x ∂(P.map X) :=
        (setIntegral_map hs hX_id.aestronglyMeasurable hX_ae).symm

/-- Every transport-plan one-step martingale coupling `π` on a real Banach Borel space `E` with a
probability source marginal `μ` certifies `ConvexOrder μ ν`. -/
theorem IsMartingaleCouplingMeasure.convexOrder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {π : Measure (E × E)} {μ ν : Measure E} [IsProbabilityMeasure μ]
    (h : IsMartingaleCouplingMeasure π μ ν) : ConvexOrder μ ν := by
  have : IsProbabilityMeasure π := h.isCoupling.isProbabilityMeasure
  rw [← h.isCoupling.measurePreserving_fst.map_eq, ← h.isCoupling.measurePreserving_snd.map_eq]
  exact h.isMartingaleCoupling.convexOrder

/-- Every probability transport-plan one-step martingale coupling `π` on a real Banach Borel space
`E` certifies `ConvexOrder μ ν`. -/
theorem IsMartingaleCouplingMeasure.convexOrder_of_isProbabilityMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {π : Measure (E × E)} {μ ν : Measure E} [IsProbabilityMeasure π]
    (h : IsMartingaleCouplingMeasure π μ ν) : ConvexOrder μ ν := by
  have : IsProbabilityMeasure μ := by
    rw [← h.isCoupling.measurePreserving_fst.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  exact h.convexOrder

/-- Every transport-plan one-step martingale coupling `π` on a finite-dimensional real normed Borel
space `E` certifies `IsConvexOrderLe μ ν`. -/
theorem IsMartingaleCouplingMeasure.isConvexOrderLe {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {π : Measure (E × E)} {μ ν : Measure E} (h : IsMartingaleCouplingMeasure π μ ν) :
    IsConvexOrderLe μ ν := by
  rw [← h.isCoupling.measurePreserving_fst.map_eq, ← h.isCoupling.measurePreserving_snd.map_eq]
  exact h.isMartingaleCoupling.isConvexOrderLe

end StrassenNecessity

/-! ### Kernel disintegration and semi-direct product bridges -/

section KernelDisintegration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `μ` is a finite measure on a real Banach Borel space `E` with integrable identity,
`κ : Kernel E E` is a Markov kernel satisfying `∫ y, y ∂(κ x) = x` for `μ`-almost every `x`, and
the composed measure `κ ∘ₘ μ` has integrable identity, then the semi-direct product `μ ⊗ₘ κ` is a
transport-plan one-step martingale coupling between `μ` and `κ ∘ₘ μ`. -/
theorem isMartingaleCouplingMeasure_compProd_of_ae {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : Integrable (id : E → E) μ) (κ : Kernel E E) [IsMarkovKernel κ]
    (hκ_mean : ∀ᵐ x ∂μ, ∫ y, y ∂(κ x) = x) (hcomp : Integrable (id : E → E) (κ ∘ₘ μ)) :
    IsMartingaleCouplingMeasure (μ ⊗ₘ κ) μ (κ ∘ₘ μ) := by
  have hπ : TauCeti.IsCoupling (μ ⊗ₘ κ) μ (κ ∘ₘ μ) := TauCeti.isCoupling_compProd μ κ
  have hsnd_int : Integrable (Prod.snd : E × E → E) (μ ⊗ₘ κ) := hπ.integrable_comp_snd hcomp
  refine isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr ⟨hπ, inferInstance, hμ, hcomp,
    fun s hs ↦ ?_⟩
  rw [Measure.setIntegral_compProd hs MeasurableSet.univ hsnd_int.integrableOn]
  simp only [Measure.restrict_univ]
  exact setIntegral_congr_ae hs (hκ_mean.mono fun x hx _ ↦ hx)

/-- **Disintegration bridge for Markov dilation kernels**: if `μ` has a finite first moment on a
real Banach Borel space `E`, `κ : Kernel E E` is a Markov kernel with barycenter
`∫ y, y ∂(κ x) = x` for every `x ∈ E`, and `κ ∘ₘ μ` has integrable identity, then `μ ⊗ₘ κ` is a
transport-plan one-step martingale coupling between `μ` and `κ ∘ₘ μ`. -/
theorem isMartingaleCouplingMeasure_compProd {μ : Measure E} (hμ : HasFiniteFirstMoment μ)
    (κ : Kernel E E) [IsMarkovKernel κ] (hκ_mean : ∀ x, ∫ y, y ∂(κ x) = x)
    (hcomp : Integrable (id : E → E) (κ ∘ₘ μ)) :
    IsMartingaleCouplingMeasure (μ ⊗ₘ κ) μ (κ ∘ₘ μ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact isMartingaleCouplingMeasure_compProd_of_ae hμ.integrable_id κ (ae_of_all μ hκ_mean) hcomp

/-- On a standard Borel real Banach space `E`, any finite transport-plan martingale coupling `π`
between `μ` and `ν` disintegrates via `π.condKernel` with `μ`-almost everywhere barycenter
`∫ y, y ∂(π.condKernel x) = x`. -/
theorem IsMartingaleCouplingMeasure.ae_integral_condKernel_eq [StandardBorelSpace E]
    {π : Measure (E × E)} [IsFiniteMeasure π] {μ ν : Measure E}
    (h : IsMartingaleCouplingMeasure π μ ν) :
    ∀ᵐ x ∂μ, ∫ y, y ∂(π.condKernel x) = x := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure_left
  have hcond_int : Integrable (fun x ↦ ∫ y, y ∂(π.condKernel x)) μ := by
    rw [← h.fst_eq]
    exact h.integrable_snd.integral_condKernel
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ ↦ hcond_int.integrableOn) (fun _ _ _ ↦ h.integrable_id_left.integrableOn)
    fun s hs _ ↦ ?_
  have hset := (isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mp h).2.2.2.2 s hs
  rw [← Measure.setIntegral_condKernel_univ_right hs h.integrable_snd.integrableOn,
    h.fst_eq] at hset
  exact hset

/-- Regular conditional kernel characterization of `ProbabilityTheory.IsMartingaleCouplingMeasure`
for finite plans on a standard Borel real Banach space `E`. -/
theorem isMartingaleCouplingMeasure_iff_condKernel [StandardBorelSpace E]
    {π : Measure (E × E)} [IsFiniteMeasure π] {μ ν : Measure E} :
    IsMartingaleCouplingMeasure π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧ Integrable (id : E → E) μ ∧ Integrable (id : E → E) ν ∧
        ∀ᵐ x ∂μ, ∫ y, y ∂(π.condKernel x) = x := by
  refine ⟨fun h ↦ ⟨h.isCoupling, h.integrable_id_left, h.integrable_id_right,
    h.ae_integral_condKernel_eq⟩, ?_⟩
  rintro ⟨hπ, hμ, hν, hmean⟩
  have : IsFiniteMeasure μ := by rw [← hπ.fst_eq]; infer_instance
  rw [← hπ.compProd_condKernel, ← hπ.condKernel_comp]
  rw [← hπ.condKernel_comp] at hν
  exact isMartingaleCouplingMeasure_compProd_of_ae hμ π.condKernel hmean hν

end KernelDisintegration

/-! ### Diagonal, balayage, non-vacuity, and non-tautology witnesses -/

section Witnesses

/-- For any finite measure `μ` with integrable identity on a real Banach Borel space `E`, the
diagonal coupling `μ.diagonalCoupling` is a transport-plan one-step martingale coupling of `μ` with
itself. -/
theorem isMartingaleCouplingMeasure_diagonalCoupling {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : Integrable (id : E → E) μ) :
    IsMartingaleCouplingMeasure μ.diagonalCoupling μ μ := by
  have h := (isMartingaleCoupling_self (fun ⦃_⦄ a ↦ a) hμ).isMartingaleCouplingMeasure_map
  simpa only [id_eq, μ.measurePreserving_diagonal.map_eq, Measure.map_id'] using h

/-- On `ℝ`, the diagonal Dirac measure `Measure.dirac (0, 0)` is a transport-plan one-step
martingale coupling between `Measure.dirac 0` and `Measure.dirac 0`. -/
theorem isMartingaleCouplingMeasure_dirac_zero :
    IsMartingaleCouplingMeasure (Measure.dirac ((0 : ℝ), (0 : ℝ)))
      (Measure.dirac 0) (Measure.dirac 0) := by
  rw [← (Measure.dirac (0 : ℝ)).isCoupling_diagonalCoupling.eq_dirac]
  exact isMartingaleCouplingMeasure_diagonalCoupling (hasFiniteFirstMoment_dirac 0).integrable_id

/-- For `a < b` and `x ∈ [a, b]` in `ℝ`, the constant random variable `fun _ ↦ x` and the identity
map `id` form a random-variable one-step martingale coupling under
`barycentricBalayageMeasure a x b`. -/
theorem isMartingaleCoupling_const_id_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) :
    IsMartingaleCoupling (fun _ : ℝ ↦ x) id (barycentricBalayageMeasure a x b) := by
  have : IsProbabilityMeasure (barycentricBalayageMeasure a x b) :=
    isProbabilityMeasure_barycentricBalayageMeasure hab hax hxb
  refine isMartingaleCoupling_iff_forall_setIntegral_eq.mpr
    ⟨inferInstance, measurable_const, integrable_const x,
      integrable_barycentricBalayageMeasure a x b id, fun s _ ↦ ?_⟩
  by_cases hxs : x ∈ s
  · have hpre : (fun _ : ℝ ↦ x) ⁻¹' s = Set.univ := Set.preimage_const_of_mem hxs
    rw [hpre, Measure.restrict_univ, integral_const, probReal_univ, one_smul]
    exact (integral_id_barycentricBalayageMeasure hab hax hxb).symm
  · have hpre : (fun _ : ℝ ↦ x) ⁻¹' s = ∅ := Set.preimage_const_of_notMem hxs
    simp [hpre]

/-- For `a < b` and `x ∈ [a, b]` in `ℝ`, the product plan
`(Measure.dirac x).prod (barycentricBalayageMeasure a x b)` is a transport-plan one-step martingale
coupling between `Measure.dirac x` and `barycentricBalayageMeasure a x b`. -/
theorem isMartingaleCouplingMeasure_dirac_prod_barycentricBalayageMeasure {a x b : ℝ}
    (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    IsMartingaleCouplingMeasure ((Measure.dirac x).prod (barycentricBalayageMeasure a x b))
      (Measure.dirac x) (barycentricBalayageMeasure a x b) := by
  have : IsProbabilityMeasure (barycentricBalayageMeasure a x b) :=
    isProbabilityMeasure_barycentricBalayageMeasure hab hax hxb
  have hmap :=
    (isMartingaleCoupling_const_id_barycentricBalayageMeasure hab hax hxb
      ).isMartingaleCouplingMeasure_map
  have hprod : (Measure.dirac x).prod (barycentricBalayageMeasure a x b) =
      (barycentricBalayageMeasure a x b).map (fun y ↦ (x, y)) :=
    (TauCeti.isCoupling_prod (Measure.dirac x) (barycentricBalayageMeasure a x b)).eq_map_prodMk
  have hconst : (barycentricBalayageMeasure a x b).map (fun _ : ℝ ↦ x) = Measure.dirac x := by
    simp [Measure.map_const, measure_univ]
  rw [Measure.map_id] at hmap
  simp only [id_eq] at hmap
  rwa [← hprod, hconst] at hmap

/-- Strict non-vacuity witness for `ProbabilityTheory.IsMartingaleCoupling`: on `Ω = ℝ` under the
symmetric two-point probability measure `barycentricBalayageMeasure (-1) 0 1`, `X = 0` and `Y = id`
satisfy `X ≠ Y` and `IsMartingaleCoupling X Y P`. -/
theorem exists_ne_isMartingaleCoupling :
    ∃ (X Y : ℝ → ℝ) (P : Measure ℝ),
      IsProbabilityMeasure P ∧ X ≠ Y ∧ IsMartingaleCoupling X Y P :=
  ⟨fun _ ↦ 0, id, barycentricBalayageMeasure (-1) 0 1,
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num),
    fun h ↦ zero_ne_one (congrFun h 1),
    isMartingaleCoupling_const_id_barycentricBalayageMeasure
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-tautology witness for `ProbabilityTheory.IsMartingaleCoupling`: constant maps `0` and `1`
on `ℝ` do not form a martingale coupling under `Measure.dirac 0`. -/
theorem not_isMartingaleCoupling_const_zero_one :
    ¬ IsMartingaleCoupling (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) (Measure.dirac (0 : ℝ)) := by
  intro h
  have heq := h.integral_eq
  simp only [integral_dirac] at heq
  exact zero_ne_one heq

/-- Existential non-tautology witness for `ProbabilityTheory.IsMartingaleCoupling` on `Ω = ℝ`. -/
theorem exists_not_isMartingaleCoupling :
    ∃ (X Y : ℝ → ℝ) (P : Measure ℝ), IsProbabilityMeasure P ∧ ¬ IsMartingaleCoupling X Y P :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, Measure.dirac 0, inferInstance, not_isMartingaleCoupling_const_zero_one⟩

/-- Strict non-vacuity witness for `ProbabilityTheory.IsMartingaleCouplingMeasure`: there exist
distinct probability measures `μ ≠ ν` on `ℝ` coupled by a transport-plan martingale coupling `π`. -/
theorem exists_ne_isMartingaleCouplingMeasure :
    ∃ (π : Measure (ℝ × ℝ)) (μ ν : Measure ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        IsMartingaleCouplingMeasure π μ ν := by
  let ν := barycentricBalayageMeasure (-1) 0 1
  have hne : Measure.dirac (0 : ℝ) ≠ ν := by
    intro heq
    have hval := congrArg (fun m : Measure ℝ ↦ m ({0} : Set ℝ)) heq
    rw [Measure.dirac_apply' 0 (measurableSet_singleton (0 : ℝ)),
      Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)), Pi.one_apply,
      barycentricBalayageMeasure_zero_singleton] at hval
    exact one_ne_zero hval
  exact ⟨(Measure.dirac 0).prod ν, Measure.dirac 0, ν, inferInstance,
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num),
    hne, isMartingaleCouplingMeasure_dirac_prod_barycentricBalayageMeasure
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- On `ℝ`, the off-diagonal Dirac plan `Measure.dirac (0, 1)` is not a transport-plan martingale
coupling between `Measure.dirac 0` and `Measure.dirac 1`. -/
theorem not_isMartingaleCouplingMeasure_dirac_zero_one :
    ¬ IsMartingaleCouplingMeasure (Measure.dirac ((0 : ℝ), (1 : ℝ)))
      (Measure.dirac 0) (Measure.dirac 1) := by
  intro h
  have heq := h.integral_id_eq
  simp only [integral_dirac] at heq
  exact zero_ne_one heq

/-- Existential non-tautology witness for `ProbabilityTheory.IsMartingaleCouplingMeasure`: there
exists a probability coupling `π` of probability measures `μ` and `ν` on `ℝ` that is not a
transport-plan martingale coupling. -/
theorem exists_not_isMartingaleCouplingMeasure :
    ∃ (π : Measure (ℝ × ℝ)) (μ ν : Measure ℝ),
      IsProbabilityMeasure π ∧ TauCeti.IsCoupling π μ ν ∧
        ¬ IsMartingaleCouplingMeasure π μ ν :=
  ⟨Measure.dirac (0, 1), Measure.dirac 0, Measure.dirac 1, inferInstance,
    TauCeti.isCoupling_dirac_dirac 0 1, not_isMartingaleCouplingMeasure_dirac_zero_one⟩

end Witnesses

/-! ### Call-option, potential, and dilation-kernel bridges -/

section CallOptionAndDilationBridges

/-- For any integrable real random variable `X : Ω → ℝ` on a finite measure space `(Ω, m₀, P)`,
any sub-σ-algebra `m ≤ m₀`, and any strike `K : ℝ`, conditional expectation contracts the
call-option price transform:
`callPriceMeasure (P.map (P[X | m])) K ≤ callPriceMeasure (P.map X) K`. -/
theorem callPriceMeasure_map_condExp_le {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (P : @Measure Ω m₀) [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (K : ℝ) :
    callPriceMeasure (P.map (P[X | m])) K ≤ callPriceMeasure (P.map X) K :=
  (isConvexOrderLe_map_condExp hm P hX).callPriceMeasure_le K

/-- For any integrable real random variable `X : Ω → ℝ` on a finite measure space `(Ω, m₀, P)`,
any sub-σ-algebra `m ≤ m₀`, and any `x : ℝ`, conditional expectation contracts the one-dimensional
potential function:
`measurePotential (P.map (P[X | m])) x ≤ measurePotential (P.map X) x`. -/
theorem measurePotential_map_condExp_le {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (P : @Measure Ω m₀) [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (x : ℝ) :
    measurePotential (P.map (P[X | m])) x ≤ measurePotential (P.map X) x :=
  (isConvexOrderLe_map_condExp hm P hX).measurePotential_le x

/-- For any integrable real random variable `X : Ω → ℝ` on a finite measure space `(Ω, m₀, P)` and
any sub-σ-algebra `m ≤ m₀`, the pushforward laws satisfy
`IsCallConvexOrder (P.map (P[X | m])) (P.map X)`. -/
theorem isCallConvexOrder_map_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (P : @Measure Ω m₀) [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P) :
    IsCallConvexOrder (P.map (P[X | m])) (P.map X) :=
  (isConvexOrderLe_map_condExp hm P hX).isCallConvexOrder

/-- Every real random-variable one-step martingale coupling `(X, Y)` on `(Ω, m₀, P)` satisfies
`IsCallConvexOrder (P.map X) (P.map Y)`. -/
theorem IsMartingaleCoupling.isCallConvexOrder {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsMartingaleCoupling X Y P) :
    IsCallConvexOrder (P.map X) (P.map Y) := by
  have : IsFiniteMeasure P := h.isFiniteMeasure
  exact h.isConvexOrderLe.isCallConvexOrder

/-- Every transport-plan one-step martingale coupling `π` on `ℝ` between `μ` and `ν` certifies
`IsCallConvexOrder μ ν`. -/
theorem IsMartingaleCouplingMeasure.isCallConvexOrder {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (h : IsMartingaleCouplingMeasure π μ ν) : IsCallConvexOrder μ ν := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure_left
  have : IsFiniteMeasure ν := h.isFiniteMeasure_right
  exact h.isConvexOrderLe.isCallConvexOrder

/-- For any dilation kernel `κ : Kernel ℝ ℝ`, starting state `x : ℝ`, and strike `K : ℝ`, the
stop-loss call payoff is bounded above by the call-option price transform of `κ x`:
`callPayoff K x ≤ callPriceMeasure (κ x) K`. -/
theorem IsDilationKernel.callPayoff_le_callPriceMeasure {κ : Kernel ℝ ℝ} (hκ : IsDilationKernel κ)
    (x K : ℝ) : callPayoff K x ≤ callPriceMeasure (κ x) K := by
  rw [callPayoff_apply, callPriceMeasure_apply]
  simpa only [callPayoff_apply] using hκ.callPayoff_le x K

/-- For any dilation kernel `κ : Kernel ℝ ℝ` and `x z : ℝ`, `|x - z|` is bounded above by the
one-dimensional potential `measurePotential (κ x) z` of `κ x`. -/
theorem IsDilationKernel.abs_sub_le_measurePotential {κ : Kernel ℝ ℝ} (hκ : IsDilationKernel κ)
    (x z : ℝ) : |x - z| ≤ measurePotential (κ x) z := by
  rw [measurePotential_apply]
  exact hκ.abs_sub_le x z

/-- If `μ` has a finite first moment on `ℝ`, `κ : Kernel ℝ ℝ` is a dilation kernel, and the
composed measure `κ ∘ₘ μ` has integrable identity, then `IsCallConvexOrder μ (κ ∘ₘ μ)`. -/
theorem IsDilationKernel.isCallConvexOrder_comp {μ : Measure ℝ} {κ : Kernel ℝ ℝ}
    (hμ : HasFiniteFirstMoment μ) (hκ : IsDilationKernel κ)
    (h_int : Integrable (id : ℝ → ℝ) (κ ∘ₘ μ)) :
    IsCallConvexOrder μ (κ ∘ₘ μ) :=
  (hκ.convexOrder_comp hμ h_int).isCallConvexOrder

/-- On a real Banach Borel space `E`, if `μ` has a finite first moment, `κ : Kernel E E` is a
dilation kernel, and `κ ∘ₘ μ` has integrable identity, then the semi-direct product `μ ⊗ₘ κ` is a
transport-plan one-step martingale coupling between `μ` and `κ ∘ₘ μ`. -/
theorem IsDilationKernel.isMartingaleCouplingMeasure_compProd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : HasFiniteFirstMoment μ) {κ : Kernel E E} (hκ : IsDilationKernel κ)
    (hcomp : Integrable (id : E → E) (κ ∘ₘ μ)) :
    IsMartingaleCouplingMeasure (μ ⊗ₘ κ) μ (κ ∘ₘ μ) := by
  have : IsMarkovKernel κ := hκ.isMarkovKernel
  exact ProbabilityTheory.isMartingaleCouplingMeasure_compProd hμ κ hκ.integral_id_eq hcomp

end CallOptionAndDilationBridges

end ProbabilityTheory
