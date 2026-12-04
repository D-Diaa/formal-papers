module

public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.PassiveScalarTransport.Operators

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Admissible Velocity Spaces, Weak Energy Advection-Diffusion, and Anomalous Dissipation

Spacetime velocity regularity classes, time-reversal gluing across $t = T / 2$, weak transport and
weak energy advection-diffusion PDE formulations, anomalous dissipation, and the exact trigonometric
heat-mode base case on `UnitAddTorus (Fin d)`.

## Main declarations

- `UnitAddTorus.MemL1Holder`, `UnitAddTorus.MemLinftySpacetime`,
  `UnitAddTorus.MemLinftyHalfSpacetime`, `UnitAddTorus.SmoothOffSingularTime`,
  `UnitAddTorus.SmoothOnHalfInterval`, `UnitAddTorus.IsAdmissibleSingularVelocity`,
  `UnitAddTorus.IsAdmissibleHalfTimeVelocity`, `UnitAddTorus.timeReversedVelocity`,
  `UnitAddTorus.isAdmissibleSingularVelocity_timeReversedVelocity`: spacetime velocity regularity
  classes and time-reversal admissibility gluing across $t = T / 2$.
- `UnitAddTorus.timeDeriv`, `UnitAddTorus.IsMacroTestFunction`,
  `UnitAddTorus.IsStrongAdvectionDiffusionSolution`, `UnitAddTorus.IsWeakTransportSolution`,
  `UnitAddTorus.IsWeakAdvectionDiffusionSolution`,
  `UnitAddTorus.IsWeakEnergyAdvectionDiffusionSolution`,
  `UnitAddTorus.IsWeakRenormalizedSolution`, `UnitAddTorus.cumulativeDissipation`,
  `UnitAddTorus.HasAnomalousDissipation`, `UnitAddTorus.heatCosMode`,
  `UnitAddTorus.cumulativeDissipation_heatCosMode_eq`,
  `UnitAddTorus.isWeakEnergyAdvectionDiffusionSolution_heatCosMode`,
  `UnitAddTorus.not_hasAnomalousDissipation_of_energy_bound`,
  `UnitAddTorus.not_hasAnomalousDissipation_dim_zero`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace UnitAddTorus

variable {d : ℕ}

private lemma integrable_of_continuous' {f : UnitAddTorus (Fin d) → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### Admissible velocity regularity classes and time-reversal gluing -/

/-- Velocity regularity $L^1([0, T]; C^\alpha(\mathbb{T}^d))$ on `UnitAddTorus (Fin d)`. -/
def MemL1Holder (T : ℝ) (α : ℝ≥0) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) : Prop :=
  ∃ K : ℝ → ℝ≥0,
    IntegrableOn (fun t ↦ (K t : ℝ)) (Set.Icc 0 T) volume ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      HolderWith (K t) α (u t) ∧ ∀ x : UnitAddTorus (Fin d), ‖u t x‖ ≤ (K t : ℝ)

@[simp] lemma memL1Holder_iff {T : ℝ} {α : ℝ≥0} {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} :
    MemL1Holder T α u ↔
      ∃ K : ℝ → ℝ≥0,
        IntegrableOn (fun t ↦ (K t : ℝ)) (Set.Icc 0 T) volume ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
          HolderWith (K t) α (u t) ∧ ∀ x : UnitAddTorus (Fin d), ‖u t x‖ ≤ (K t : ℝ) := Iff.rfl

/-- Spacetime boundedness $L^\infty([0, T) \times \mathbb{T}^d)$ on `UnitAddTorus (Fin d)`. -/
def MemLinftySpacetime (T : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) : Prop :=
  MemLp (Function.uncurry u) (⊤ : ℝ≥0∞) ((volume.restrict (Set.Ico 0 T)).prod volume)

/-- Half-interval boundedness $L^\infty([0, T/2] \times \mathbb{T}^d)$ on `UnitAddTorus (Fin d)`. -/
def MemLinftyHalfSpacetime (T : ℝ) (uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) : Prop :=
  MemLp (Function.uncurry uStar) (⊤ : ℝ≥0∞) ((volume.restrict (Set.Icc 0 (T / 2))).prod volume)

@[simp] lemma memLinftySpacetime_iff {T : ℝ} {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} :
    MemLinftySpacetime T u ↔
      MemLp (Function.uncurry u) (⊤ : ℝ≥0∞) ((volume.restrict (Set.Ico 0 T)).prod volume) := Iff.rfl

@[simp] lemma memLinftyHalfSpacetime_iff {T : ℝ} {uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} :
    MemLinftyHalfSpacetime T uStar ↔
      MemLp (Function.uncurry uStar) (⊤ : ℝ≥0∞)
        ((volume.restrict (Set.Icc 0 (T / 2))).prod volume) :=
  Iff.rfl

lemma MemLinftySpacetime.exists_ae_norm_le {T : ℝ} {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu : MemLinftySpacetime T u) :
    ∃ U ≥ 0,
      ∀ᵐ p ∂((volume.restrict (Set.Ico 0 T)).prod (volume : Measure (UnitAddTorus (Fin d)))),
        ‖u p.1 p.2‖ ≤ U := by
  let μ : Measure (ℝ × UnitAddTorus (Fin d)) := (volume.restrict (Set.Ico 0 T)).prod volume
  have htop : eLpNormEssSup (Function.uncurry u) μ ≠ (⊤ : ℝ≥0∞) := by
    simpa only [eLpNorm_exponent_top hu.aestronglyMeasurable] using hu.eLpNorm_ne_top
  refine ⟨(eLpNormEssSup (Function.uncurry u) μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := Function.uncurry u) (μ := μ)] with p hp
  rw [← ofReal_norm] at hp
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hp

lemma MemLinftySpacetime.exists_ae_ae_norm_le {T : ℝ} {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu : MemLinftySpacetime T u) :
    ∃ U ≥ 0,
      ∀ᵐ t ∂volume.restrict (Set.Ico 0 T), ∀ᵐ x : UnitAddTorus (Fin d), ‖u t x‖ ≤ U := by
  obtain ⟨U, hU, hae⟩ := hu.exists_ae_norm_le
  exact ⟨U, hU, Measure.ae_ae_of_ae_prod hae⟩

/-- Smoothness $C^\infty(([0, \tau) \cup (\tau, T)) \times \mathbb{T}^d)$ away from singular time
$\tau$. -/
def SmoothOffSingularTime (τ T : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) : Prop :=
  (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i)
    (Set.Ico 0 τ ×ˢ Set.univ)) ∧
  (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i)
    (Set.Ioo τ T ×ˢ Set.univ))

@[simp] lemma smoothOffSingularTime_iff {τ T : ℝ} {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} :
    SmoothOffSingularTime τ T u ↔
      (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i)
        (Set.Ico 0 τ ×ˢ Set.univ)) ∧
      (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i)
        (Set.Ioo τ T ×ˢ Set.univ)) := Iff.rfl

/-- Smoothness $C^\infty([0, T/2) \times \mathbb{T}^d)$ on the half-interval $[0, T/2)$. -/
def SmoothOnHalfInterval (T : ℝ) (uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) : Prop :=
  ∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ uStar p.1 (mk p.2) i)
    (Set.Ico 0 (T / 2) ×ˢ Set.univ)

@[simp] lemma smoothOnHalfInterval_iff {T : ℝ} {uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} :
    SmoothOnHalfInterval T uStar ↔
      ∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ uStar p.1 (mk p.2) i)
        (Set.Ico 0 (T / 2) ×ˢ Set.univ) := Iff.rfl

/-- Admissible velocity on $[0, T)$ with interior singular time $\tau$. -/
def IsAdmissibleSingularVelocity (τ T : ℝ) (α : ℝ≥0)
    (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) : Prop :=
  (∀ t ∈ Set.Ico 0 τ ∪ Set.Ioo τ T, IsDivergenceFree (u t)) ∧
    SmoothOffSingularTime τ T u ∧ MemL1Holder T α u ∧ MemLinftySpacetime T u

@[simp] lemma isAdmissibleSingularVelocity_iff {τ T : ℝ} {α : ℝ≥0}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} :
    IsAdmissibleSingularVelocity τ T α u ↔
      (∀ t ∈ Set.Ico 0 τ ∪ Set.Ioo τ T, IsDivergenceFree (u t)) ∧
        SmoothOffSingularTime τ T u ∧ MemL1Holder T α u ∧ MemLinftySpacetime T u := Iff.rfl

/-- Admissible half-interval velocity on $[0, T / 2)$. -/
def IsAdmissibleHalfTimeVelocity (T : ℝ) (α : ℝ≥0)
    (uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) : Prop :=
  (∀ t ∈ Set.Ico 0 (T / 2), IsDivergenceFree (uStar t)) ∧
    SmoothOnHalfInterval T uStar ∧ MemL1Holder (T / 2) α uStar ∧ MemLinftyHalfSpacetime T uStar

@[simp] lemma isAdmissibleHalfTimeVelocity_iff {T : ℝ} {α : ℝ≥0}
    {uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} :
    IsAdmissibleHalfTimeVelocity T α uStar ↔
      (∀ t ∈ Set.Ico 0 (T / 2), IsDivergenceFree (uStar t)) ∧
        SmoothOnHalfInterval T uStar ∧ MemL1Holder (T / 2) α uStar ∧
        MemLinftyHalfSpacetime T uStar := Iff.rfl

/-- Time-reflected extension of `uStar` from $[0, T / 2)$ to $[0, T]$:
$u_{\mathrm{rev}}(t, x) = u_*(t, x)$ for $t < T / 2$ and $-u_*(T - t, x)$ for $t \ge T / 2$. -/
noncomputable def timeReversedVelocity (T : ℝ) (uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  if t < T / 2 then uStar t x else -uStar (T - t) x

lemma timeReversedVelocity_def (T : ℝ) (uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) :
    timeReversedVelocity T uStar t x = if t < T / 2 then uStar t x else -uStar (T - t) x := rfl

@[simp] lemma timeReversedVelocity_of_lt {T : ℝ} {uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {t : ℝ} (ht : t < T / 2) (x : UnitAddTorus (Fin d)) :
    timeReversedVelocity T uStar t x = uStar t x := by simp [timeReversedVelocity_def, ht]

@[simp] lemma timeReversedVelocity_of_le {T : ℝ} {uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {t : ℝ} (ht : T / 2 ≤ t) (x : UnitAddTorus (Fin d)) :
    timeReversedVelocity T uStar t x = -uStar (T - t) x := by
  simp [timeReversedVelocity_def, not_lt.mpr ht]

private lemma measurePreserving_sub_left_Ioo (T : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ T - t)
      (volume.restrict (Set.Ioo (T / 2) T)) (volume.restrict (Set.Ioo 0 (T / 2))) := by
  have hmeas : Measurable (fun t : ℝ ↦ T - t) := measurable_const.sub measurable_id
  have hpre : (fun t : ℝ ↦ T - t) ⁻¹' Set.Ioo 0 (T / 2) = Set.Ioo (T / 2) T := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hs.preimage hmeas),
    Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter]
  exact (Measure.measurePreserving_sub_left volume T).measure_preimage
    (hs.inter measurableSet_Ioo).nullMeasurableSet

private lemma volume_restrict_Ico_split {T : ℝ} (hT : 0 < T) :
    volume.restrict (Set.Ico 0 T) =
      volume.restrict (Set.Ico 0 (T / 2)) + volume.restrict (Set.Ioo (T / 2) T) := by
  have hunion : Set.Ico 0 T = Set.Ico 0 (T / 2) ∪ Set.Ico (T / 2) T :=
    (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
  have hdisj : Disjoint (Set.Ico 0 (T / 2)) (Set.Ico (T / 2) T) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [hunion, Measure.restrict_union hdisj measurableSet_Ico,
    Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := T / 2) (b := T)).symm]

/-- Time-reversal admissibility gluing: extending an admissible half-interval velocity `uStar` on
$[0, T / 2)$ via `timeReversedVelocity T uStar` yields an admissible singular velocity on $[0, T)$
with singular time $\tau = T / 2$. -/
lemma isAdmissibleSingularVelocity_timeReversedVelocity {T : ℝ} {α : ℝ≥0}
    {uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu : IsAdmissibleHalfTimeVelocity T α uStar) :
    IsAdmissibleSingularVelocity (T / 2) T α (timeReversedVelocity T uStar) := by
  rcases hu with ⟨hdiv, hsmooth, ⟨K, hK_int, hK_hold⟩, hbound⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases ht with ht1 | ht2
    · rw [show timeReversedVelocity T uStar t = uStar t from
        funext fun y ↦ timeReversedVelocity_of_lt ht1.2 y]
      exact hdiv t ht1
    · have hle : T / 2 ≤ t := le_of_lt ht2.1
      have ht_refl : T - t ∈ Set.Ico 0 (T / 2) := ⟨by linarith [ht2.2], by linarith [ht2.1]⟩
      refine isDivergenceFree_iff.mpr ⟨fun i ↦ ?_, fun x ↦ ?_⟩
      · rw [show (fun y : UnitAddTorus (Fin d) ↦ timeReversedVelocity T uStar t y i) =
            fun y : UnitAddTorus (Fin d) ↦ -(uStar (T - t) y i) from funext fun y ↦ by
              rw [timeReversedVelocity_of_le hle y, Pi.neg_apply]]
        exact fun x ↦ ((isDivergenceFree_iff.mp (hdiv (T - t) ht_refl)).1 i x).neg
      · have hsum : div (timeReversedVelocity T uStar t) x = -div (uStar (T - t)) x := by
          rw [div_def, div_def, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : (fun y : UnitAddTorus (Fin d) ↦ timeReversedVelocity T uStar t y i) =
              fun y : UnitAddTorus (Fin d) ↦ -(uStar (T - t) y i) := funext fun y ↦ by
            rw [timeReversedVelocity_of_le hle y, Pi.neg_apply]
          rw [hi, coordPartialDeriv_neg]
        rw [hsum, (isDivergenceFree_iff.mp (hdiv (T - t) ht_refl)).2 x, neg_zero]
  · refine ⟨fun i ↦ (hsmooth i).congr fun p hp ↦ by simp [timeReversedVelocity_of_lt hp.1.2],
      fun i ↦ ?_⟩
    have hrefl : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ (T - p.1, p.2)) :=
      (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    have hmaps : Set.MapsTo (fun p : ℝ × (Fin d → ℝ) ↦ (T - p.1, p.2))
        (Set.Ioo (T / 2) T ×ˢ Set.univ) (Set.Ico 0 (T / 2) ×ˢ Set.univ) :=
      fun p hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, Set.mem_univ _⟩
    exact (((hsmooth i).comp hrefl.contDiffOn hmaps).neg).congr fun p hp ↦ by
      simp [timeReversedVelocity_of_le (le_of_lt hp.1.1)]
  · let K₀ : ℝ → ℝ≥0 := Set.indicator (Set.Icc 0 (T / 2)) K
    have hK₀_coe : (fun t : ℝ ↦ (K₀ t : ℝ)) =
        Set.indicator (Set.Icc 0 (T / 2)) (fun t ↦ (K t : ℝ)) := by
      ext t; by_cases ht : t ∈ Set.Icc 0 (T / 2) <;> simp [K₀, ht]
    have hK₀_int : Integrable (fun t : ℝ ↦ (K₀ t : ℝ)) volume := by
      rw [hK₀_coe]; exact (integrable_indicator_iff measurableSet_Icc).mpr hK_int
    refine ⟨fun t ↦ K₀ t + K₀ (T - t), ?_, ?_⟩
    · rw [show (fun t : ℝ ↦ ((K₀ t + K₀ (T - t) : ℝ≥0) : ℝ)) =
          (fun t : ℝ ↦ (K₀ t : ℝ)) + (fun t : ℝ ↦ (K₀ (T - t) : ℝ)) from
        funext fun _ ↦ NNReal.coe_add _ _]
      exact (hK₀_int.add (hK₀_int.comp_sub_left T)).integrableOn
    · by_cases hT : T ≤ 0
      · rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (a := (0 : ℝ)) (b := T)),
          Set.Ico_eq_empty_of_le hT]; simp
      · push Not at hT
        rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (a := (0 : ℝ)) (b := T)),
          volume_restrict_Ico_split hT, ae_add_measure_iff]
        refine ⟨?_, ?_⟩
        · have hle : volume.restrict (Set.Ico 0 (T / 2)) ≤ volume.restrict (Set.Icc 0 (T / 2)) :=
            Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl
          filter_upwards [ae_mono hle hK_hold, ae_restrict_mem measurableSet_Ico] with t ht ht_mem
          have ht_half : t ∈ Set.Icc 0 (T / 2) := Set.Ico_subset_Icc_self ht_mem
          have hleK : K t ≤ K₀ t + K₀ (T - t) := by simp [K₀, ht_half]
          rw [show timeReversedVelocity T uStar t = uStar t from
            funext fun x ↦ timeReversedVelocity_of_lt ht_mem.2 x]
          exact ⟨ht.1.mono hleK, fun x ↦ (ht.2 x).trans (by exact_mod_cast hleK)⟩
        · have hle : volume.restrict (Set.Ioo 0 (T / 2)) ≤ volume.restrict (Set.Icc 0 (T / 2)) :=
            Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl
          filter_upwards [(measurePreserving_sub_left_Ioo T).quasiMeasurePreserving.ae
            (ae_mono hle hK_hold), ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
          have hle_t : T / 2 ≤ t := le_of_lt ht_mem.1
          have ht_refl : T - t ∈ Set.Icc 0 (T / 2) :=
            ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
          have hleK : K (T - t) ≤ K₀ t + K₀ (T - t) := by simp [K₀, ht_refl]
          have hneg : HolderWith (K (T - t)) α (fun x ↦ -uStar (T - t) x) :=
            fun x y ↦ by simpa [edist_neg_neg] using ht.1 x y
          rw [show timeReversedVelocity T uStar t = fun x ↦ -uStar (T - t) x from
            funext fun x ↦ timeReversedVelocity_of_le hle_t x]
          exact ⟨hneg.mono hleK,
            fun x ↦ by rw [norm_neg]; exact (ht.2 x).trans (by exact_mod_cast hleK)⟩
  · rw [memLinftySpacetime_iff]; rw [memLinftyHalfSpacetime_iff] at hbound
    by_cases hT : T ≤ 0
    · simp [Set.Ico_eq_empty_of_le hT]
    · push Not at hT
      rw [volume_restrict_Ico_split hT, Measure.add_prod, memLp_add_measure]
      refine ⟨?_, ?_⟩
      · have hle : (volume.restrict (Set.Ico 0 (T / 2))).prod
            (volume : Measure (UnitAddTorus (Fin d))) ≤
            (volume.restrict (Set.Icc 0 (T / 2))).prod volume :=
          Measure.prod_mono (Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl) le_rfl
        refine (hbound.mono_measure hle).ae_eq ?_
        exact (Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem measurableSet_Ico)).mono fun p hp ↦
            (timeReversedVelocity_of_lt hp.2 p.2).symm
      · have hle : (volume.restrict (Set.Ioo 0 (T / 2))).prod
            (volume : Measure (UnitAddTorus (Fin d))) ≤
            (volume.restrict (Set.Icc 0 (T / 2))).prod volume :=
          Measure.prod_mono (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl) le_rfl
        have hmp : MeasurePreserving
            (Prod.map (fun t : ℝ ↦ T - t) (id : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)))
            ((volume.restrict (Set.Ioo (T / 2) T)).prod volume)
            ((volume.restrict (Set.Ioo 0 (T / 2))).prod volume) :=
          (measurePreserving_sub_left_Ioo T).prod (MeasurePreserving.id volume)
        refine ((hbound.mono_measure hle).neg.comp_measurePreserving hmp).ae_eq ?_
        exact (Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem measurableSet_Ioo)).mono fun p hp ↦
            (timeReversedVelocity_of_le (le_of_lt hp.1) p.2).symm

/-! ### Weak transport, weak energy advection-diffusion, and anomalous dissipation -/

/-- Partial time derivative $\partial_t \theta(t, x)$ at `(t, x)`. -/
noncomputable def timeDeriv (θ : ℝ → UnitAddTorus (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  deriv (fun s : ℝ ↦ θ s x) t

lemma timeDeriv_def (θ : ℝ → UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) :
    timeDeriv θ t x = deriv (fun s : ℝ ↦ θ s x) t := rfl

lemma continuous_uncurry_of_continuous_lift {ψ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (h : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ ψ p.1 (mk p.2))) :
    Continuous (Function.uncurry ψ) :=
  (IsOpenQuotientMap.prodMap IsOpenQuotientMap.id isOpenQuotientMap_mk).continuous_comp_iff.mp h

lemma differentiableAt_time_of_contDiff_lift {ψ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (h : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ ψ p.1 (mk p.2)))
    (t : ℝ) (x : UnitAddTorus (Fin d)) : DifferentiableAt ℝ (fun s ↦ ψ s x) t := by
  obtain ⟨y, rfl⟩ := surjective_mk x
  exact (h.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t

lemma contDiff_lift_timeDeriv {ψ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (h : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ ψ p.1 (mk p.2))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ timeDeriv ψ p.1 (mk p.2)) := by
  let Ψ : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ ψ p.1 (mk p.2)
  have hderiv : (fun p : ℝ × (Fin d → ℝ) ↦ timeDeriv ψ p.1 (mk p.2)) =
      fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ Ψ p (1, 0) := by
    ext p
    have hpath : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((h.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv
  rw [hderiv]; exact (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma contDiff_lift_coordPartialDeriv {ψ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (h : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ ψ p.1 (mk p.2))) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ coordPartialDeriv i (ψ p.1) (mk p.2)) := by
  let Ψ : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ ψ p.1 (mk p.2)
  have hderiv : (fun p : ℝ × (Fin d → ℝ) ↦ coordPartialDeriv i (ψ p.1) (mk p.2)) =
      fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ Ψ p (0, Pi.single i 1) := by
    ext p
    have hF : HasFDerivAt Ψ (fderiv ℝ Ψ (p.1, p.2 + (0 : ℝ) • Pi.single i (1 : ℝ)))
        (p.1, p.2 + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
      simpa using (h.differentiable (by simp) p).hasFDerivAt
    have hpath2 : HasDerivAt (fun s : ℝ ↦ p.2 + s • Pi.single i (1 : ℝ))
        (Pi.single i (1 : ℝ)) 0 := by
      simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) p.2).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)))
    have hpath : HasDerivAt (fun s : ℝ ↦ (p.1, p.2 + s • Pi.single i (1 : ℝ)))
        (0, Pi.single i (1 : ℝ)) 0 := (hasDerivAt_const (0 : ℝ) p.1).prodMk hpath2
    have heq : (fun s : ℝ ↦ ψ p.1 (coordTranslate (mk p.2) i s)) =
        fun s : ℝ ↦ Ψ (p.1, p.2 + s • Pi.single i (1 : ℝ)) := by
      ext s
      have hsingle : s • Pi.single i (1 : ℝ) = Pi.single i s := by ext j; simp [Pi.single_apply]
      simp [Ψ, coordTranslate_mk, hsingle]
    simpa [coordPartialDeriv_def, heq, Function.comp_def] using (hF.comp_hasDerivAt 0 hpath).deriv
  rw [hderiv]; exact (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- Smooth periodic spacetime test function on $[0, T] \times \mathbb{T}^d$ vanishing near $T$. -/
def IsMacroTestFunction (T : ℝ) (ψ : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ ψ p.1 (mk p.2)) ∧
    ∃ τ < T, ∀ t ≥ τ, ∀ x : UnitAddTorus (Fin d), ψ t x = 0

@[simp] lemma isMacroTestFunction_iff {T : ℝ} {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsMacroTestFunction T ψ ↔
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ ψ p.1 (mk p.2)) ∧
        ∃ τ < T, ∀ t ≥ τ, ∀ x : UnitAddTorus (Fin d), ψ t x = 0 := Iff.rfl

lemma IsMacroTestFunction.isSmoothTorus_slice {T : ℝ} {ψ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hψ : IsMacroTestFunction T ψ) (t : ℝ) : IsSmoothTorus (⊤ : ℕ∞) (ψ t) :=
  hψ.1.comp (contDiff_const.prodMk contDiff_id)

lemma IsMacroTestFunction.apply_terminal_eq_zero {T : ℝ} {ψ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hψ : IsMacroTestFunction T ψ) (x : UnitAddTorus (Fin d)) : ψ T x = 0 := by
  rcases hψ.2 with ⟨τ, hτ, hvanish⟩; exact hvanish T (le_of_lt hτ) x

/-- Classical strong solution of $\partial_t \theta + u \cdot \nabla \theta = \kappa \Delta \theta$
on $[0, T] \times \mathbb{T}^d$. -/
def IsStrongAdvectionDiffusionSolution (T κ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  (∀ x : UnitAddTorus (Fin d), θ 0 x = θ₀ x) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x : UnitAddTorus (Fin d), DifferentiableAt ℝ (fun s ↦ θ s x) t) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, DifferentiableCoord i (θ t)) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, DifferentiableCoord i (coordPartialDeriv i (θ t))) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x : UnitAddTorus (Fin d),
      timeDeriv θ t x + dotGrad (u t) (θ t) x = κ * laplacian (θ t) x)

@[simp] lemma isStrongAdvectionDiffusionSolution_iff {T κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsStrongAdvectionDiffusionSolution T κ u θ₀ θ ↔
      (∀ x : UnitAddTorus (Fin d), θ 0 x = θ₀ x) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x : UnitAddTorus (Fin d), DifferentiableAt ℝ (fun s ↦ θ s x) t) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, DifferentiableCoord i (θ t)) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, DifferentiableCoord i (coordPartialDeriv i (θ t))) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x : UnitAddTorus (Fin d),
          timeDeriv θ t x + dotGrad (u t) (θ t) x = κ * laplacian (θ t) x) := Iff.rfl

/-- Weak distributional solution of passive scalar transport
$\partial_t \theta + u \cdot \nabla \theta = 0$ on $[0, T] \times \mathbb{T}^d$. -/
def IsWeakTransportSolution (T : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  ∀ ψ : ℝ → UnitAddTorus (Fin d) → ℝ, IsMacroTestFunction T ψ →
    (∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), Integrable (fun x : UnitAddTorus (Fin d) ↦
        θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x) volume) ∧
      IntervalIntegrable (fun t : ℝ ↦ ∫ x : UnitAddTorus (Fin d),
        (θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x)) volume 0 T ∧
      Integrable (fun x : UnitAddTorus (Fin d) ↦ θ₀ x * ψ 0 x) volume ∧
      (∫ t in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
        (θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x)) +
        (∫ x : UnitAddTorus (Fin d), θ₀ x * ψ 0 x) = 0

@[simp] lemma isWeakTransportSolution_iff {T : ℝ} {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsWeakTransportSolution T u θ₀ θ ↔
      ∀ ψ : ℝ → UnitAddTorus (Fin d) → ℝ, IsMacroTestFunction T ψ →
        (∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), Integrable (fun x : UnitAddTorus (Fin d) ↦
            θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x) volume) ∧
          IntervalIntegrable (fun t : ℝ ↦ ∫ x : UnitAddTorus (Fin d),
            (θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x)) volume 0 T ∧
          Integrable (fun x : UnitAddTorus (Fin d) ↦ θ₀ x * ψ 0 x) volume ∧
          (∫ t in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
            (θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x)) +
            (∫ x : UnitAddTorus (Fin d), θ₀ x * ψ 0 x) = 0 := Iff.rfl

/-- Weak distributional solution of advection-diffusion
$\partial_t \theta + u \cdot \nabla \theta = \kappa \Delta \theta$ on
$[0, T] \times \mathbb{T}^d$. -/
def IsWeakAdvectionDiffusionSolution (T κ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  ∀ ψ : ℝ → UnitAddTorus (Fin d) → ℝ, IsMacroTestFunction T ψ →
    (∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), Integrable (fun x : UnitAddTorus (Fin d) ↦
        θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x +
          κ * θ t x * laplacian (ψ t) x) volume) ∧
      IntervalIntegrable (fun t : ℝ ↦ ∫ x : UnitAddTorus (Fin d), (θ t x * timeDeriv ψ t x +
        θ t x * dotGrad (u t) (ψ t) x + κ * θ t x * laplacian (ψ t) x)) volume 0 T ∧
      Integrable (fun x : UnitAddTorus (Fin d) ↦ θ₀ x * ψ 0 x) volume ∧
      (∫ t in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d), (θ t x * timeDeriv ψ t x +
        θ t x * dotGrad (u t) (ψ t) x + κ * θ t x * laplacian (ψ t) x)) +
        (∫ x : UnitAddTorus (Fin d), θ₀ x * ψ 0 x) = 0

@[simp] lemma isWeakAdvectionDiffusionSolution_iff {T κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsWeakAdvectionDiffusionSolution T κ u θ₀ θ ↔
      ∀ ψ : ℝ → UnitAddTorus (Fin d) → ℝ, IsMacroTestFunction T ψ →
        (∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), Integrable (fun x : UnitAddTorus (Fin d) ↦
            θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x +
              κ * θ t x * laplacian (ψ t) x) volume) ∧
          IntervalIntegrable (fun t : ℝ ↦ ∫ x : UnitAddTorus (Fin d), (θ t x * timeDeriv ψ t x +
            θ t x * dotGrad (u t) (ψ t) x + κ * θ t x * laplacian (ψ t) x)) volume 0 T ∧
          Integrable (fun x : UnitAddTorus (Fin d) ↦ θ₀ x * ψ 0 x) volume ∧
          (∫ t in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d), (θ t x * timeDeriv ψ t x +
            θ t x * dotGrad (u t) (ψ t) x + κ * θ t x * laplacian (ψ t) x)) +
            (∫ x : UnitAddTorus (Fin d), θ₀ x * ψ 0 x) = 0 := Iff.rfl

/-- Weak energy solution of advection-diffusion in
$L^\infty(0, T; L^2(\mathbb{T}^d)) \cap L^2(0, T; H^1(\mathbb{T}^d))$: a distributional weak
solution `θ` strongly measurable on $(0, T] \times \mathbb{T}^d$, essentially bounded in
$L^2(\mathbb{T}^d)$ across time, with coordinate partial derivatives in
$L^2((0, T] \times \mathbb{T}^d)$ satisfying spatial integration by parts against all $C^\infty$
periodic test functions at almost every time. -/
def IsWeakEnergyAdvectionDiffusionSolution (T κ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  IsWeakAdvectionDiffusionSolution T κ u θ₀ θ ∧
    AEStronglyMeasurable (Function.uncurry θ) ((volume.restrict (Set.Ioc 0 T)).prod volume) ∧
    (∃ E₀ ≥ 0, ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      MemLp (θ t) 2 volume ∧ (∫ x : UnitAddTorus (Fin d), (θ t x) ^ 2) ≤ E₀) ∧
    (∀ i : Fin d, MemLp (Function.uncurry fun t x ↦ coordPartialDeriv i (θ t) x) 2
      ((volume.restrict (Set.Ioc 0 T)).prod volume)) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      ∀ (i : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothTorus (⊤ : ℕ∞) φ →
        (∫ x : UnitAddTorus (Fin d), θ t x * coordPartialDeriv i φ x) =
          - ∫ x : UnitAddTorus (Fin d), coordPartialDeriv i (θ t) x * φ x)

@[simp] lemma isWeakEnergyAdvectionDiffusionSolution_iff {T κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ ↔
      IsWeakAdvectionDiffusionSolution T κ u θ₀ θ ∧
        AEStronglyMeasurable (Function.uncurry θ) ((volume.restrict (Set.Ioc 0 T)).prod volume) ∧
        (∃ E₀ ≥ 0, ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
          MemLp (θ t) 2 volume ∧ (∫ x : UnitAddTorus (Fin d), (θ t x) ^ 2) ≤ E₀) ∧
        (∀ i : Fin d, MemLp (Function.uncurry fun t x ↦ coordPartialDeriv i (θ t) x) 2
          ((volume.restrict (Set.Ioc 0 T)).prod volume)) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
          ∀ (i : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothTorus (⊤ : ℕ∞) φ →
            (∫ x : UnitAddTorus (Fin d), θ t x * coordPartialDeriv i φ x) =
              - ∫ x : UnitAddTorus (Fin d), coordPartialDeriv i (θ t) x * φ x) := Iff.rfl

/-- Every weak energy advection-diffusion solution has spacetime-$L^2$ integrability on
$(0, T] \times \mathbb{T}^d$. -/
lemma IsWeakEnergyAdvectionDiffusionSolution.memLp_two_spacetime {T κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    MemLp (Function.uncurry θ) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume) := by
  obtain ⟨_, hmeas, ⟨E₀, _, haeE⟩, _, _⟩ := hsol
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsq_meas : AEStronglyMeasurable
      (Function.uncurry fun t (x : UnitAddTorus (Fin d)) ↦ (θ t x) ^ 2)
      ((volume.restrict (Set.Ioc 0 T)).prod volume) := hmeas.pow 2
  change Integrable (Function.uncurry fun t (x : UnitAddTorus (Fin d)) ↦ (θ t x) ^ 2) _
  rw [integrable_prod_iff hsq_meas]
  refine ⟨haeE.mono fun t ht ↦ (memLp_two_iff_integrable_sq ht.1.aestronglyMeasurable).mp ht.1, ?_⟩
  have hdom : Integrable (fun _ : ℝ ↦ E₀) (volume.restrict (Set.Ioc 0 T)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine hdom.mono' hsq_meas.norm.integral_prod_right' (haeE.mono fun t ht ↦ ?_)
  have hnorm_sq : (∫ y : UnitAddTorus (Fin d), ‖(θ t y) ^ 2‖) =
      ∫ y : UnitAddTorus (Fin d), (θ t y) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun y ↦ Real.norm_of_nonneg (sq_nonneg (θ t y)))
  change ‖∫ y : UnitAddTorus (Fin d), ‖(θ t y) ^ 2‖‖ ≤ E₀
  rw [hnorm_sq, Real.norm_of_nonneg (integral_nonneg fun x ↦ sq_nonneg (θ t x))]
  exact ht.2

/-- Every weak energy advection-diffusion solution automatically has `Integrable (gradNormSq (θ t))`
at almost every $t \in (0, T]$ and `IntervalIntegrable (fun t ↦ dirichletEnergy (θ t)) volume 0 T`
when $0 \le T$. -/
lemma IsWeakEnergyAdvectionDiffusionSolution.ae_dirichletEnergy_integrable
    {T κ : ℝ} (hT : 0 ≤ T) {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), Integrable (gradNormSq (θ t)) volume) ∧
      IntervalIntegrable (fun t : ℝ ↦ dirichletEnergy (θ t)) volume 0 T := by
  have hgrad_prod : Integrable (Function.uncurry fun t (x : UnitAddTorus (Fin d)) ↦
      gradNormSq (θ t) x) ((volume.restrict (Set.Ioc 0 T)).prod volume) := by
    have hsum : (Function.uncurry fun t (x : UnitAddTorus (Fin d)) ↦ gradNormSq (θ t) x) =
        fun p : ℝ × UnitAddTorus (Fin d) ↦ ∑ i : Fin d, (coordPartialDeriv i (θ p.1) p.2) ^ 2 := by
      ext ⟨t, x⟩; simp [gradNormSq_def]
    rw [hsum]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (memLp_two_iff_integrable_sq (hsol.2.2.2.1 i).aestronglyMeasurable).mp (hsol.2.2.2.1 i)
  refine ⟨hgrad_prod.prod_right_ae, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact hgrad_prod.integral_prod_left

/-- Weak renormalized solution of advection-diffusion for $\Phi : \mathbb{R} \to \mathbb{R}$. -/
def IsWeakRenormalizedSolution (T κ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (Φ : ℝ → ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  ∀ ψ : ℝ → UnitAddTorus (Fin d) → ℝ, IsMacroTestFunction T ψ →
    (∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), Integrable (fun x : UnitAddTorus (Fin d) ↦
        Φ (θ t x) * timeDeriv ψ t x + Φ (θ t x) * dotGrad (u t) (ψ t) x +
          κ * Φ (θ t x) * laplacian (ψ t) x -
          κ * deriv (deriv Φ) (θ t x) * gradNormSq (θ t) x * ψ t x) volume) ∧
      IntervalIntegrable (fun t : ℝ ↦ ∫ x : UnitAddTorus (Fin d),
        (Φ (θ t x) * timeDeriv ψ t x + Φ (θ t x) * dotGrad (u t) (ψ t) x +
          κ * Φ (θ t x) * laplacian (ψ t) x -
          κ * deriv (deriv Φ) (θ t x) * gradNormSq (θ t) x * ψ t x)) volume 0 T ∧
      Integrable (fun x : UnitAddTorus (Fin d) ↦ Φ (θ₀ x) * ψ 0 x) volume ∧
      (∫ t in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
        (Φ (θ t x) * timeDeriv ψ t x + Φ (θ t x) * dotGrad (u t) (ψ t) x +
          κ * Φ (θ t x) * laplacian (ψ t) x -
          κ * deriv (deriv Φ) (θ t x) * gradNormSq (θ t) x * ψ t x)) +
        (∫ x : UnitAddTorus (Fin d), Φ (θ₀ x) * ψ 0 x) = 0

@[simp] lemma isWeakRenormalizedSolution_iff {T κ : ℝ} {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {Φ : ℝ → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsWeakRenormalizedSolution T κ u θ₀ Φ θ ↔
      ∀ ψ : ℝ → UnitAddTorus (Fin d) → ℝ, IsMacroTestFunction T ψ →
        (∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), Integrable (fun x : UnitAddTorus (Fin d) ↦
            Φ (θ t x) * timeDeriv ψ t x + Φ (θ t x) * dotGrad (u t) (ψ t) x +
              κ * Φ (θ t x) * laplacian (ψ t) x -
              κ * deriv (deriv Φ) (θ t x) * gradNormSq (θ t) x * ψ t x) volume) ∧
          IntervalIntegrable (fun t : ℝ ↦ ∫ x : UnitAddTorus (Fin d),
            (Φ (θ t x) * timeDeriv ψ t x + Φ (θ t x) * dotGrad (u t) (ψ t) x +
              κ * Φ (θ t x) * laplacian (ψ t) x -
              κ * deriv (deriv Φ) (θ t x) * gradNormSq (θ t) x * ψ t x)) volume 0 T ∧
          Integrable (fun x : UnitAddTorus (Fin d) ↦ Φ (θ₀ x) * ψ 0 x) volume ∧
          (∫ t in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
            (Φ (θ t x) * timeDeriv ψ t x + Φ (θ t x) * dotGrad (u t) (ψ t) x +
              κ * Φ (θ t x) * laplacian (ψ t) x -
              κ * deriv (deriv Φ) (θ t x) * gradNormSq (θ t) x * ψ t x)) +
            (∫ x : UnitAddTorus (Fin d), Φ (θ₀ x) * ψ 0 x) = 0 := Iff.rfl

/-- Cumulative viscous dissipation $\kappa \int_0^t \mathcal{E}(\theta(s)) \, ds$. -/
noncomputable def cumulativeDissipation (κ t : ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ) : ℝ :=
  κ * ∫ s in (0 : ℝ)..t, dirichletEnergy (θ s)

lemma cumulativeDissipation_def (κ t : ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ) :
    cumulativeDissipation κ t θ = κ * ∫ s in (0 : ℝ)..t, dirichletEnergy (θ s) := rfl

lemma cumulativeDissipation_nonneg {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (θ : ℝ → UnitAddTorus (Fin d) → ℝ) : 0 ≤ cumulativeDissipation κ t θ :=
  mul_nonneg hκ (intervalIntegral.integral_nonneg ht fun s _ ↦ dirichletEnergy_nonneg (θ s))

/-- Anomalous dissipation on $[0, \tau]$ with positive constant $c > 0$. -/
def HasAnomalousDissipation (τ c : ℝ) (θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  0 < c ∧ ∀ κ > 0, c ≤ cumulativeDissipation κ τ (θFam κ)

@[simp] lemma hasAnomalousDissipation_iff {τ c : ℝ} {θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ} :
    HasAnomalousDissipation τ c θFam ↔
      0 < c ∧ ∀ κ > 0, c ≤ cumulativeDissipation κ τ (θFam κ) := Iff.rfl

/-- Under any $\kappa$-uniform Dirichlet energy bound $\int_0^\tau \mathcal{E}(\theta^\kappa(s))
\, ds \le C$ ($0 \le \tau$), the cumulative dissipation tends to $0$ as $\kappa \to 0^+$. -/
lemma tendsto_cumulativeDissipation_zero_of_energy_bound {τ C : ℝ} (hτ : 0 ≤ τ)
    {θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ}
    (hbound : ∀ κ > 0, (∫ s in (0 : ℝ)..τ, dirichletEnergy (θFam κ s)) ≤ C) :
    Tendsto (fun κ : ℝ ↦ cumulativeDissipation κ τ (θFam κ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hupper : Tendsto (fun κ : ℝ ↦ max C 0 * κ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun κ : ℝ ↦ max C 0 * κ) (nhds 0) (nhds (max C 0 * 0)) :=
      tendsto_id.const_mul (max C 0)
    simpa only [mul_zero] using h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact cumulativeDissipation_nonneg (le_of_lt hκ) hτ (θFam κ)
  · filter_upwards [self_mem_nhdsWithin] with κ hκ
    rw [cumulativeDissipation_def, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hbound κ hκ).trans (le_max_left C 0)) (le_of_lt hκ)

/-- A uniform Dirichlet energy bound on $[0, \tau]$ ($0 \le \tau$) rules out anomalous dissipation
for every constant $c \in \mathbb{R}$. -/
lemma not_hasAnomalousDissipation_of_energy_bound {τ C : ℝ} (hτ : 0 ≤ τ)
    {θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ}
    (hbound : ∀ κ > 0, (∫ s in (0 : ℝ)..τ, dirichletEnergy (θFam κ s)) ≤ C) (c : ℝ) :
    ¬ HasAnomalousDissipation τ c θFam := by
  rintro ⟨hc, hano⟩
  have hlim := tendsto_cumulativeDissipation_zero_of_energy_bound hτ hbound
  have hle : c ≤ 0 := ge_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun κ hκ ↦ hano κ hκ)
  linarith

/-- Dimension-$0$ sharpness: on $\mathbb{T}^0$, `gradNormSq` vanishes identically so no family can
exhibit anomalous dissipation for any $\tau, c \in \mathbb{R}$. -/
theorem not_hasAnomalousDissipation_dim_zero (τ c : ℝ)
    (θFam : ℝ → ℝ → UnitAddTorus (Fin 0) → ℝ) :
    ¬ HasAnomalousDissipation τ c θFam := by
  rintro ⟨hc, hano⟩
  have h1 := hano 1 zero_lt_one
  have hzero : cumulativeDissipation 1 τ (θFam 1) = 0 := by
    simp [cumulativeDissipation_def, dirichletEnergy_def, gradNormSq_def]
  linarith

/-! ### Exact trigonometric heat-mode weak energy solution base case -/

/-- Exact decaying cosine-mode solution $e^{-4\pi^2 \kappa t} \cos(2\pi x_i)$ of the periodic heat
equation $\partial_t \theta = \kappa \Delta \theta$. -/
noncomputable def heatCosMode (i : Fin d) (κ t : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  Real.exp (-(4 * Real.pi ^ 2 * κ) * t) * cosMode i x

lemma heatCosMode_def (i : Fin d) (κ t : ℝ) (x : UnitAddTorus (Fin d)) :
    heatCosMode i κ t x = Real.exp (-(4 * Real.pi ^ 2 * κ) * t) * cosMode i x := rfl

private lemma isSmoothTorus_heatCosMode (i : Fin d) (κ t : ℝ) :
    IsSmoothTorus (⊤ : ℕ∞) (heatCosMode i κ t) := by
  rw [isSmoothTorus_iff, show heatCosMode i κ t ∘ mk =
      fun y ↦ Real.exp (-(4 * Real.pi ^ 2 * κ) * t) * (cosMode i ∘ mk) y from
    funext fun y ↦ heatCosMode_def i κ t (mk y)]
  exact contDiff_const.mul (isSmoothTorus_cosMode (⊤ : ℕ∞) i)

private lemma continuous_uncurry_heatCosMode (i : Fin d) (κ : ℝ) :
    Continuous (Function.uncurry (heatCosMode i κ)) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
    ((isSmoothTorus_cosMode (⊤ : ℕ∞) i).continuous.comp continuous_snd)

private lemma laplacian_smul_fun (c : ℝ) (f : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    laplacian (fun y ↦ c * f y) x = c * laplacian f x := by
  rw [laplacian_def, laplacian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show coordPartialDeriv j (fun y ↦ c * f y) = _ from funext (coordPartialDeriv_smul j c f),
    coordPartialDeriv_smul]

lemma dirichletEnergy_heatCosMode (i : Fin d) (κ t : ℝ) :
    dirichletEnergy (heatCosMode i κ t) =
      Real.exp (-(8 * Real.pi ^ 2 * κ) * t) * (2 * Real.pi ^ 2) := by
  have hgrad : ∀ x : UnitAddTorus (Fin d), gradNormSq (heatCosMode i κ t) x =
      Real.exp (-(8 * Real.pi ^ 2 * κ) * t) * gradNormSq (cosMode i) x := fun x ↦ by
    simp only [gradNormSq_def, show heatCosMode i κ t = _ from funext (heatCosMode_def i κ t),
      coordPartialDeriv_smul]
    have hexp_sq : Real.exp (-(4 * Real.pi ^ 2 * κ) * t) ^ 2 =
        Real.exp (-(8 * Real.pi ^ 2 * κ) * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    simp_rw [mul_pow, hexp_sq, ← Finset.mul_sum]
  rw [dirichletEnergy_def, ← dirichletEnergy_cosMode_eq i, dirichletEnergy_def,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall hgrad)

/-- Exact finite-viscosity cumulative dissipation of `heatCosMode i κ` on $[0, T]$:
$\kappa \int_0^T \mathcal{E}(\theta^{\kappa}_{\mathrm{heat}}(t)) \, dt =
(1 - e^{-8\pi^2 \kappa T}) / 4$ for $\kappa > 0$. -/
theorem cumulativeDissipation_heatCosMode_eq (i : Fin d) {κ : ℝ} (hκ : 0 < κ) (T : ℝ) :
    cumulativeDissipation κ T (heatCosMode i κ) =
      (1 - Real.exp (-(8 * Real.pi ^ 2 * κ) * T)) / 4 := by
  rw [cumulativeDissipation_def]
  simp_rw [dirichletEnergy_heatCosMode]
  let a : ℝ := -(8 * Real.pi ^ 2 * κ)
  have ha_ne : a ≠ 0 := neg_ne_zero.mpr (by positivity)
  let F : ℝ → ℝ := fun t ↦ (2 * Real.pi ^ 2 / a) * Real.exp (a * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F (Real.exp (a * t) * (2 * Real.pi ^ 2)) t := fun t _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    convert (hd.exp.const_mul (2 * Real.pi ^ 2 / a)) using 1
    field_simp [ha_ne]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (a * t) * (2 * Real.pi ^ 2)) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F, a]
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity
  have hκ_ne : κ ≠ 0 := hκ.ne'
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp [hpi, hκ_ne]
  ring

private lemma heatCosMode_hasDerivAt_time (i : Fin d) (κ t : ℝ) (x : UnitAddTorus (Fin d)) :
    HasDerivAt (fun s ↦ heatCosMode i κ s x)
      (-(4 * Real.pi ^ 2 * κ) * heatCosMode i κ t x) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(4 * Real.pi ^ 2 * κ) * s) (-(4 * Real.pi ^ 2 * κ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2 * κ))
  convert hlin.exp.mul_const (cosMode i x) using 1
  · ext s; rw [heatCosMode_def]
  · rw [heatCosMode_def]; ring

private lemma heatCosMode_pde (i : Fin d) (κ t : ℝ) (x : UnitAddTorus (Fin d)) :
    timeDeriv (heatCosMode i κ) t x = κ * laplacian (heatCosMode i κ t) x := by
  rw [timeDeriv_def, (heatCosMode_hasDerivAt_time i κ t x).deriv,
    show heatCosMode i κ t = fun y ↦ Real.exp (-(4 * Real.pi ^ 2 * κ) * t) * cosMode i y from
      funext (heatCosMode_def i κ t),
    laplacian_smul_fun, laplacian_cosMode]
  ring

private lemma heatCosMode_weak_test (i : Fin d) {T κ : ℝ} (hT : 0 ≤ T)
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ) :
    (∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), Integrable (fun x : UnitAddTorus (Fin d) ↦
        heatCosMode i κ t x * timeDeriv ψ t x +
          heatCosMode i κ t x * dotGrad ((fun _ _ _ ↦ (0 : ℝ)) t) (ψ t) x +
          κ * heatCosMode i κ t x * laplacian (ψ t) x) volume) ∧
      IntervalIntegrable (fun t : ℝ ↦ ∫ x : UnitAddTorus (Fin d),
        (heatCosMode i κ t x * timeDeriv ψ t x +
          heatCosMode i κ t x * dotGrad ((fun _ _ _ ↦ (0 : ℝ)) t) (ψ t) x +
          κ * heatCosMode i κ t x * laplacian (ψ t) x)) volume 0 T ∧
      Integrable (fun x : UnitAddTorus (Fin d) ↦ cosMode i x * ψ 0 x) volume ∧
      (∫ t in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
        (heatCosMode i κ t x * timeDeriv ψ t x +
          heatCosMode i κ t x * dotGrad ((fun _ _ _ ↦ (0 : ℝ)) t) (ψ t) x +
          κ * heatCosMode i κ t x * laplacian (ψ t) x)) +
        (∫ x : UnitAddTorus (Fin d), cosMode i x * ψ 0 x) = 0 := by
  have hψ_cont := continuous_uncurry_of_continuous_lift hψ.1.continuous
  have htψ_cont := continuous_uncurry_of_continuous_lift (contDiff_lift_timeDeriv hψ.1).continuous
  let F : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦
    heatCosMode i κ t x * timeDeriv ψ t x +
      heatCosMode i κ t x * dotGrad ((fun _ _ _ ↦ (0 : ℝ)) t) (ψ t) x +
      κ * heatCosMode i κ t x * laplacian (ψ t) x
  have hF_eq : F = fun t x ↦ heatCosMode i κ t x * timeDeriv ψ t x +
      κ * (heatCosMode i κ t x * laplacian (ψ t) x) := by
    ext t x; dsimp [F]; simp [dotGrad_def]; ring
  have hF_cont : Continuous (Function.uncurry F) := by
    have hlap_cont : Continuous (Function.uncurry fun t x ↦ laplacian (ψ t) x) := by
      rw [show (Function.uncurry fun t x ↦ laplacian (ψ t) x) =
          fun p : ℝ × UnitAddTorus (Fin d) ↦
            ∑ j : Fin d, coordPartialDeriv j (coordPartialDeriv j (ψ p.1)) p.2 from
        funext fun p ↦ laplacian_def (ψ p.1) p.2]
      refine continuous_finsetSum _ fun j _ ↦ continuous_uncurry_of_continuous_lift
        (ψ := fun s y ↦ coordPartialDeriv j (coordPartialDeriv j (ψ s)) y) ?_
      have hcd1 := contDiff_lift_coordPartialDeriv (ψ := ψ) hψ.1 j
      exact (contDiff_lift_coordPartialDeriv
        (ψ := fun s y ↦ coordPartialDeriv j (ψ s) y) hcd1 j).continuous
    rw [hF_eq]
    exact ((continuous_uncurry_heatCosMode i κ).mul htψ_cont).add
      (continuous_const.mul ((continuous_uncurry_heatCosMode i κ).mul hlap_cont))
  have hslice : ∀ t : ℝ, (∫ x : UnitAddTorus (Fin d), F t x) =
      ∫ x : UnitAddTorus (Fin d),
        (timeDeriv (heatCosMode i κ) t x * ψ t x + heatCosMode i κ t x * timeDeriv ψ t x) := by
    intro t
    have hθt := isSmoothTorus_heatCosMode i κ t
    have hψt := hψ.isSmoothTorus_slice t
    have hlap := integral_mul_laplacian hθt.continuous hψt.continuous
      (fun j ↦ (hθt.coordPartialDeriv j).differentiableCoord j)
      (fun j ↦ (hψt.coordPartialDeriv j).differentiableCoord j)
      hθt.differentiableCoord hψt.differentiableCoord
      (fun j ↦ (hθt.coordPartialDeriv j).continuous) (fun j ↦ (hψt.coordPartialDeriv j).continuous)
      (fun j ↦ ((hθt.coordPartialDeriv j).coordPartialDeriv j).continuous)
      (fun j ↦ ((hψt.coordPartialDeriv j).coordPartialDeriv j).continuous)
    have h1 : (∫ x : UnitAddTorus (Fin d), F t x) =
        (∫ x : UnitAddTorus (Fin d), heatCosMode i κ t x * timeDeriv ψ t x) +
          κ * ∫ x : UnitAddTorus (Fin d), heatCosMode i κ t x * laplacian (ψ t) x := by
      rw [congr_fun hF_eq t, integral_add (f := fun x ↦ heatCosMode i κ t x * timeDeriv ψ t x)
        (g := fun x ↦ κ * (heatCosMode i κ t x * laplacian (ψ t) x))
        (integrable_of_continuous' (hθt.continuous.mul
          (htψ_cont.comp (continuous_const.prodMk continuous_id))))
        (integrable_of_continuous' (continuous_const.mul (hθt.continuous.mul
          (continuous_finsetSum _ fun j _ ↦
            ((hψt.coordPartialDeriv j).coordPartialDeriv j).continuous)))),
        integral_const_mul]
    rw [h1, hlap, ← integral_const_mul]
    have hpde_t : (fun x ↦ κ * (laplacian (heatCosMode i κ t) x * ψ t x)) =
        fun x ↦ timeDeriv (heatCosMode i κ) t x * ψ t x := by
      ext x; rw [← mul_assoc, ← heatCosMode_pde i κ t x]
    have htθ_slice_cont : Continuous (fun x ↦ timeDeriv (heatCosMode i κ) t x) := by
      rw [show (fun x ↦ timeDeriv (heatCosMode i κ) t x) =
          fun x ↦ -(4 * Real.pi ^ 2 * κ) * heatCosMode i κ t x from
        funext fun x ↦ by rw [timeDeriv_def, (heatCosMode_hasDerivAt_time i κ t x).deriv]]
      exact continuous_const.mul hθt.continuous
    rw [hpde_t, ← integral_add (f := fun x ↦ heatCosMode i κ t x * timeDeriv ψ t x)
      (g := fun x ↦ timeDeriv (heatCosMode i κ) t x * ψ t x)
      (integrable_of_continuous' (hθt.continuous.mul
        (htψ_cont.comp (continuous_const.prodMk continuous_id))))
      (integrable_of_continuous' (htθ_slice_cont.mul hψt.continuous))]
    congr 1; ext x; ring
  have hG_cont : Continuous (Function.uncurry fun t (x : UnitAddTorus (Fin d)) ↦
      timeDeriv (heatCosMode i κ) t x * ψ t x + heatCosMode i κ t x * timeDeriv ψ t x) := by
    have htθ_cont : Continuous (Function.uncurry (timeDeriv (heatCosMode i κ))) := by
      rw [show Function.uncurry (timeDeriv (heatCosMode i κ)) =
          fun p ↦ -(4 * Real.pi ^ 2 * κ) * heatCosMode i κ p.1 p.2 from
        funext fun ⟨t, x⟩ ↦ by rw [Function.uncurry_apply_pair, timeDeriv_def,
          (heatCosMode_hasDerivAt_time i κ t x).deriv]]
      exact continuous_const.mul (continuous_uncurry_heatCosMode i κ)
    exact (htθ_cont.mul hψ_cont).add ((continuous_uncurry_heatCosMode i κ).mul htψ_cont)
  refine ⟨Eventually.of_forall fun t ↦ integrable_of_continuous'
      (hF_cont.comp (continuous_const.prodMk continuous_id)),
    ?_, integrable_of_continuous'
      ((isSmoothTorus_cosMode (⊤ : ℕ∞) i).continuous.mul (hψ.isSmoothTorus_slice 0).continuous), ?_⟩
  · obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (s := Set.Icc 0 T ×ˢ Set.univ) hF_cont.continuousOn
    have hcont_int : ContinuousOn (fun t : ℝ ↦ ∫ x : UnitAddTorus (Fin d), F t x)
        (Set.Icc 0 T) :=
      continuousOn_of_dominated
        (fun t _ ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun t ht ↦ Eventually.of_forall fun x ↦ hC (t, x) ⟨ht, Set.mem_univ x⟩)
        (integrable_const C)
        (Eventually.of_forall fun x ↦
          (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
    exact hcont_int.intervalIntegrable_of_Icc hT
  · rw [intervalIntegral.integral_congr fun t _ ↦ hslice t]
    let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
    let G₀ : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦
      timeDeriv (heatCosMode i κ) (Set.projIcc 0 T hT t) x * ψ (Set.projIcc 0 T hT t) x +
        heatCosMode i κ (Set.projIcc 0 T hT t) x * timeDeriv ψ (Set.projIcc 0 T hT t) x
    have hproj : Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦ (Set.projIcc 0 T hT p.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    have hG₀ : Continuous (Function.uncurry G₀) := hG_cont.comp (hproj.prodMk continuous_snd)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (s := Set.Icc 0 T ×ˢ Set.univ) hG_cont.continuousOn
    have hswap := MeasureTheory.integral_integral_swap
      ((integrable_const B).mono' hG₀.aestronglyMeasurable (Eventually.of_forall fun p ↦
        hB (Set.projIcc 0 T hT p.1, p.2) ⟨(Set.projIcc 0 T hT p.1).2, Set.mem_univ p.2⟩) :
        Integrable (Function.uncurry G₀) (μI.prod volume))
    have hswap1 : (∫ t in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
        (timeDeriv (heatCosMode i κ) t x * ψ t x + heatCosMode i κ t x * timeDeriv ψ t x)) =
        ∫ t, (∫ x : UnitAddTorus (Fin d), G₀ t x) ∂μI := by
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        congr 1; ext x; simp [G₀, Set.projIcc_of_mem hT ⟨le_of_lt ht.1, ht.2⟩]
    have hswap2 : (∫ x : UnitAddTorus (Fin d), ∫ t, G₀ t x ∂μI) =
        - ∫ x : UnitAddTorus (Fin d), cosMode i x * ψ 0 x := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have eq_int : (∫ t, G₀ t x ∂μI) = ∫ t in (0 : ℝ)..T,
          (timeDeriv (heatCosMode i κ) t x * ψ t x + heatCosMode i κ t x * timeDeriv ψ t x) := by
        rw [intervalIntegral.integral_of_le hT]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          simp [G₀, Set.projIcc_of_mem hT ⟨le_of_lt ht.1, ht.2⟩]
      rw [eq_int]
      have hd_prod : ∀ t ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun s ↦ heatCosMode i κ s x * ψ s x)
            (timeDeriv (heatCosMode i κ) t x * ψ t x +
              heatCosMode i κ t x * timeDeriv ψ t x) t := fun t _ ↦
        (heatCosMode_hasDerivAt_time i κ t x).differentiableAt.hasDerivAt.mul
          (differentiableAt_time_of_contDiff_lift hψ.1 t x).hasDerivAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod
        ((hG_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 T),
        hψ.apply_terminal_eq_zero x, mul_zero, zero_sub, heatCosMode_def, mul_zero,
        Real.exp_zero, one_mul]
    linarith

private lemma heatCosMode_memLp_grad (i : Fin d) {T κ : ℝ} (j : Fin d) :
    MemLp (Function.uncurry fun t x ↦ coordPartialDeriv j (heatCosMode i κ t) x) 2
      ((volume.restrict (Set.Ioc 0 T)).prod volume) := by
  have hcont : Continuous
      (Function.uncurry fun t x ↦ coordPartialDeriv j (heatCosMode i κ t) x) := by
    by_cases hji : j = i
    · subst hji
      have heq : (Function.uncurry fun t x ↦ coordPartialDeriv j (heatCosMode j κ t) x) =
          fun p : ℝ × UnitAddTorus (Fin d) ↦
            -(2 * Real.pi) * Real.exp (-(4 * Real.pi ^ 2 * κ) * p.1) * sinMode j p.2 := by
        ext p
        rw [Function.uncurry_apply_pair,
          show heatCosMode j κ p.1 = _ from funext (heatCosMode_def j κ p.1),
          coordPartialDeriv_smul, coordPartialDeriv_cosMode_same]; ring
      rw [heq]
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))).mul
        ((isSmoothTorus_sinMode (⊤ : ℕ∞) j).continuous.comp continuous_snd)
    · have heq : (Function.uncurry fun t x ↦ coordPartialDeriv j (heatCosMode i κ t) x) = 0 := by
        ext p
        rw [Function.uncurry_apply_pair,
          show heatCosMode i κ p.1 = _ from funext (heatCosMode_def i κ p.1),
          coordPartialDeriv_smul, coordPartialDeriv_cosMode_of_ne hji, mul_zero]; rfl
      rw [heq]; exact continuous_zero
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Set.Icc 0 T ×ˢ Set.univ) hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp
  exact hC p ⟨⟨le_of_lt hp.1, hp.2⟩, Set.mem_univ p.2⟩

/-- Base-case witness: for every $T \ge 0$ and $\kappa \ge 0$, `heatCosMode i κ` is a genuine
non-constant weak energy advection-diffusion solution on $[0, T] \times \mathbb{T}^d$ with zero
drift and initial datum `cosMode i`. -/
theorem isWeakEnergyAdvectionDiffusionSolution_heatCosMode (i : Fin d) {T κ : ℝ}
    (hT : 0 ≤ T) (hκ : 0 ≤ κ) :
    IsWeakEnergyAdvectionDiffusionSolution T κ (fun _ _ _ ↦ 0) (cosMode i) (heatCosMode i κ) := by
  refine ⟨fun _ hψ ↦ heatCosMode_weak_test i hT hψ,
    (continuous_uncurry_heatCosMode i κ).aestronglyMeasurable, ⟨1, zero_le_one, ?_⟩,
    fun j ↦ heatCosMode_memLp_grad i j, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine ⟨(isSmoothTorus_heatCosMode i κ t).memLp 2, ?_⟩
    have hexp : Real.exp (-(4 * Real.pi ^ 2 * κ) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (le_of_lt ht.1))
    calc (∫ x : UnitAddTorus (Fin d), (heatCosMode i κ t x) ^ 2)
        ≤ ∫ _ : UnitAddTorus (Fin d), (1 : ℝ) := by
          refine integral_mono (integrable_of_continuous'
            ((isSmoothTorus_heatCosMode i κ t).continuous.pow 2)) (integrable_const 1) fun x ↦ ?_
          have habs : |heatCosMode i κ t x| ≤ 1 := by
            rw [heatCosMode_def, abs_mul, abs_of_pos (Real.exp_pos _)]
            nlinarith [Real.exp_pos (-(4 * Real.pi ^ 2 * κ) * t),
              abs_nonneg (cosMode i x), abs_cosMode_le_one i x]
          rw [← sq_abs]
          nlinarith [abs_nonneg (heatCosMode i κ t x)]
      _ = 1 := by simp
  · refine Eventually.of_forall fun t j φ hφ ↦ ?_
    have hθt := isSmoothTorus_heatCosMode i κ t
    linarith [integral_coordPartialDeriv_mul hθt.continuous hφ.continuous
      (hθt.differentiableCoord j) (hφ.differentiableCoord j)
      (hθt.coordPartialDeriv j).continuous (hφ.coordPartialDeriv j).continuous]

end UnitAddTorus
