module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import PaperLib.Probability.BorelCantelli.Conditional

/-!
# Stationary Sequences, Open Support, and the Burchard–Fortier Ball-Hitting Criterion

This module provides foundational ergodic and Borel–Cantelli infrastructure for random sequences
taking values in topological and metric spaces, with emphasis on the Burchard–Fortier divergence
criterion for adapted random ball hitting:

1. **Shift-stationary random sequences** (`PaperLib.MeasureTheory.IsStationarySeq`): a sequence
   `U : ℕ → Ω → S` is stationary under `P : Measure Ω` if every shift `ω ↦ (n ↦ U (k + n) ω)` has
   the same path law as `ω ↦ (n ↦ U n ω)`. We provide `_def`, `_iff`, shift-invariance, marginal law
   and event-probability invariance, and nontrivial positive and negative witnesses on `Bool`.
2. **Open-support measures and compactness uniform ball bounds**
   (`PaperLib.MeasureTheory.HasOpenSupport`): a measure `μ` on a topological space has open support
   if `(interior μ.support).Nonempty` (i.e., `μ.support` contains a nonempty open set). On a compact
   metric space, full support (`μ.support = Set.univ`) yields a uniform positive lower bound on
   `μ.real (Metric.ball x r)` for every `r > 0`, and any nonempty open `V ⊆ μ.support` yields
   uniform positive lower bounds on compact subsets of `V`. We also include nontrivial positive and
   negative witnesses on `ℝ`.
3. **Burchard–Fortier divergence condition**
   (`PaperLib.ProbabilityTheory.SatisfiesBurchardFortier`): a sequence `U : ℕ → Ω → S` satisfies
   the Burchard–Fortier condition if for every radius `r > 0` and every deterministic center
   sequence `v : ℕ → S`, `∑' n : ℕ, P {ω | U n ω ∈ Metric.ball (v n) r} = ∞`. We establish
   equivalence with non-summability of `P.real {ω | U n ω ∈ Metric.ball (v n) r}` on finite measure
   spaces, sufficient criteria from full-support identical distributions, nontrivial positive and
   negative witnesses, and the compact-metric uniform infimum divergence theorem.
4. **Adapted conditional Borel–Cantelli ball-hitting theorem**
   (`PaperLib.ProbabilityTheory.ae_frequently_mem_ball_of_iIndepFun_of_satisfiesBurchardFortier`):
   for an independent measurable sequence `U` satisfying `SatisfiesBurchardFortier P U` in a compact
   metric space `S` and any adapted target sequence `V : ℕ → Ω → S`, almost surely
   `U n ω ∈ Metric.ball (V n ω) r` for infinitely many `n`, together with the deterministic-target
   and natural-filtration corollaries.

## Main definitions

* `PaperLib.MeasureTheory.IsStationarySeq`: shift-stationary random sequences.
* `PaperLib.MeasureTheory.HasOpenSupport`: measures whose topological support has nonempty interior.
* `PaperLib.ProbabilityTheory.SatisfiesBurchardFortier`: divergence of ball-hitting probabilities
  along every deterministic center sequence.

## Main results

* `PaperLib.MeasureTheory.IsStationarySeq.shift`,
  `PaperLib.MeasureTheory.IsStationarySeq.map_apply_eq`,
  `PaperLib.MeasureTheory.IsStationarySeq.measure_preimage_eq`,
  `PaperLib.MeasureTheory.IsStationarySeq.measure_shift_preimage_eq`,
  `PaperLib.MeasureTheory.IsStationarySeq.identDistrib`.
* `PaperLib.MeasureTheory.hasOpenSupport_iff_exists_isOpen`,
  `PaperLib.MeasureTheory.exists_pos_le_measureReal_ball_of_support_univ`,
  `PaperLib.MeasureTheory.exists_pos_le_measureReal_ball_subset`.
* `PaperLib.ProbabilityTheory.satisfiesBurchardFortier_iff_not_summable_real`,
  `PaperLib.ProbabilityTheory.SatisfiesBurchardFortier.shift`,
  `PaperLib.ProbabilityTheory.satisfiesBurchardFortier_of_support_eq_univ`,
  `PaperLib.ProbabilityTheory.satisfiesBurchardFortier_of_isStationarySeq_of_support_eq_univ`,
  `PaperLib.ProbabilityTheory.tsum_iInf_ball_eq_top_of_satisfiesBurchardFortier`,
  `PaperLib.ProbabilityTheory.satisfiesBurchardFortier_iff_not_summable_iInf`.
* `PaperLib.ProbabilityTheory.ae_frequently_mem_ball_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.ae_frequently_mem_ball_of_iIndepFun_of_satisfiesBurchardFortier`, and
  the natural-filtration corollary
  `ae_frequently_mem_ball_of_iIndepFun_natural_of_satisfiesBurchardFortier`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021.
  DOI: `10.1007/978-3-030-61871-1`.
* S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer-Verlag, London,
  1993. DOI: `10.1007/978-1-4471-3267-7`.
* F. Brock and A. Yu. Solynin, *An approach to symmetrization via polarization*, Trans. Amer. Math.
  Soc., 2000. DOI: `10.1090/s0002-9947-99-02558-1`.
* J. Van Schaftingen, *Universal approximation of symmetrizations by polarizations*, Proc. Amer.
  Math. Soc., 2005. DOI: `10.1090/s0002-9939-05-08325-5`.
* A. Volčič, *Random Steiner symmetrizations of sets and functions*, Calc. Var. Partial
  Differential Equations, 2012. DOI: `10.1007/s00526-012-0493-4`.
-/

public section

open Filter Metric MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Shift-stationary random sequences -/

section StationarySeq

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

/-- A sequence of random variables `U : ℕ → Ω → S` is *shift-stationary* with respect to a measure
`P : Measure Ω` if for every lag `k : ℕ`, the shifted trajectory `ω ↦ (n ↦ U (k + n) ω)` has the
same pushforward law as `ω ↦ (n ↦ U n ω)`. -/
def IsStationarySeq (P : Measure Ω) (U : ℕ → Ω → S) : Prop :=
  ∀ k : ℕ, P.map (fun ω n ↦ U (k + n) ω) = P.map (fun ω n ↦ U n ω)

/-- Definitional unfolding of `IsStationarySeq`. -/
theorem isStationarySeq_def (P : Measure Ω) (U : ℕ → Ω → S) :
    IsStationarySeq P U =
      ∀ k : ℕ, P.map (fun ω n ↦ U (k + n) ω) = P.map (fun ω n ↦ U n ω) := by
  rw [IsStationarySeq]

/-- Equational characterization of `IsStationarySeq`. -/
@[grind =]
theorem isStationarySeq_iff (P : Measure Ω) (U : ℕ → Ω → S) :
    IsStationarySeq P U ↔
      ∀ k : ℕ, P.map (fun ω n ↦ U (k + n) ω) = P.map (fun ω n ↦ U n ω) := Iff.rfl

/-- Shifting a stationary sequence by a fixed offset `m : ℕ` preserves stationarity. -/
theorem IsStationarySeq.shift {P : Measure Ω} {U : ℕ → Ω → S}
    (hU : IsStationarySeq P U) (m : ℕ) :
    IsStationarySeq P (fun n ↦ U (m + n)) := by
  intro k
  have h1 : P.map (fun ω n ↦ U (m + (k + n)) ω) = P.map (fun ω n ↦ U n ω) := by
    have heq : (fun ω n ↦ U (m + (k + n)) ω) = (fun ω n ↦ U ((m + k) + n) ω) := by
      funext ω n; rw [Nat.add_assoc]
    rw [heq, hU (m + k)]
  rw [h1, (hU m).symm]

/-- Any constant-in-time measurable sequence is stationary. -/
theorem isStationarySeq_const (P : Measure Ω) (X : Ω → S) :
    IsStationarySeq P (fun _ ↦ X) := fun _ ↦ rfl

/-- Every coordinate `U k` of a measurable stationary sequence has the same distribution as
`U 0`. -/
theorem IsStationarySeq.map_apply_eq {P : Measure Ω} {U : ℕ → Ω → S}
    (hU : IsStationarySeq P U) (hmeas : ∀ n, Measurable (U n)) (k : ℕ) :
    P.map (U k) = P.map (U 0) := by
  have hpath : Measurable (fun ω (n : ℕ) ↦ U n ω) := Measurable.of_eval hmeas
  have hpath_shift : Measurable (fun ω (n : ℕ) ↦ U (k + n) ω) :=
    Measurable.of_eval fun n ↦ hmeas (k + n)
  have heval : Measurable (fun x : ℕ → S ↦ x 0) := measurable_pi_apply 0
  have h1 : P.map (U k) = (P.map (fun ω n ↦ U (k + n) ω)).map (fun x ↦ x 0) := by
    rw [Measure.map_map heval hpath_shift]
    rfl
  have h2 : P.map (U 0) = (P.map (fun ω n ↦ U n ω)).map (fun x ↦ x 0) := by
    rw [Measure.map_map heval hpath]
    rfl
  rw [h1, hU k, ← h2]

/-- For a measurable stationary sequence, the marginal probability `P (U k ⁻¹' A)` is independent of
`k : ℕ` for every measurable set `A : Set S`. -/
theorem IsStationarySeq.measure_preimage_eq {P : Measure Ω} {U : ℕ → Ω → S}
    (hU : IsStationarySeq P U) (hmeas : ∀ n, Measurable (U n))
    {A : Set S} (hA : MeasurableSet A) (k : ℕ) :
    P (U k ⁻¹' A) = P (U 0 ⁻¹' A) := by
  rw [← Measure.map_apply (hmeas k) hA, hU.map_apply_eq hmeas k, Measure.map_apply (hmeas 0) hA]

/-- For a measurable stationary sequence, the event probability of any measurable path event is
invariant under time shifts. -/
theorem IsStationarySeq.measure_shift_preimage_eq {P : Measure Ω} {U : ℕ → Ω → S}
    (hU : IsStationarySeq P U) (hmeas : ∀ n, Measurable (U n))
    {E : Set (ℕ → S)} (hE : MeasurableSet E) (k : ℕ) :
    P ((fun ω n ↦ U (k + n) ω) ⁻¹' E) = P ((fun ω n ↦ U n ω) ⁻¹' E) := by
  have hpath : Measurable (fun ω (n : ℕ) ↦ U n ω) := Measurable.of_eval hmeas
  have hpath_shift : Measurable (fun ω (n : ℕ) ↦ U (k + n) ω) :=
    Measurable.of_eval fun n ↦ hmeas (k + n)
  rw [← Measure.map_apply hpath_shift hE, hU k, Measure.map_apply hpath hE]

/-- Every coordinate of a measurable stationary sequence is identically distributed with `U 0`. -/
theorem IsStationarySeq.identDistrib {P : Measure Ω} {U : ℕ → Ω → S}
    (hU : IsStationarySeq P U) (hmeas : ∀ n, Measurable (U n)) (k : ℕ) :
    IdentDistrib (U k) (U 0) P P :=
  ⟨(hmeas k).aemeasurable, (hmeas 0).aemeasurable, hU.map_apply_eq hmeas k⟩

/-- Nontrivial positive witness for `IsStationarySeq` on `Bool` under a uniform probability
measure. -/
theorem exists_nontrivial_isStationarySeq :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (U : ℕ → Bool → Bool),
      (∀ n, Measurable (U n)) ∧ IsStationarySeq P U := by
  let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem,
      Set.mem_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two
  exact ⟨P, hP, fun _ b ↦ b, fun _ ↦ measurable_id, isStationarySeq_const P id⟩

/-- Nontrivial negative witness for `IsStationarySeq`: a deterministic impulse sequence on `Bool`
is not stationary under a probability measure. -/
theorem exists_nontrivial_not_isStationarySeq :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (U : ℕ → Bool → Bool),
      (∀ n, Measurable (U n)) ∧ ¬ IsStationarySeq P U := by
  let P : Measure Bool := Measure.dirac true
  let U : ℕ → Bool → Bool := fun n _ ↦ decide (n = 0)
  have hmeas : ∀ n, Measurable (U n) := fun _ ↦ measurable_const
  refine ⟨P, inferInstance, U, hmeas, fun hstat ↦ ?_⟩
  have heq := hstat.measure_preimage_eq hmeas (MeasurableSet.singleton true) 1
  simp [P, U] at heq

end StationarySeq

/-! ### Open-support measures and compactness uniform ball bounds -/

section OpenSupport

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- A measure `μ` on a topological measurable space has *open support* if the interior of its
support `μ.support` is nonempty (equivalently, `μ.support` contains a nonempty open set). -/
def HasOpenSupport (μ : Measure S) : Prop :=
  (interior μ.support).Nonempty

/-- Definitional unfolding of `HasOpenSupport`. -/
theorem hasOpenSupport_def (μ : Measure S) :
    HasOpenSupport μ = (interior μ.support).Nonempty := by
  rw [HasOpenSupport]

/-- Equational characterization of `HasOpenSupport`. -/
@[simp, grind =]
theorem hasOpenSupport_iff (μ : Measure S) :
    HasOpenSupport μ ↔ (interior μ.support).Nonempty := Iff.rfl

/-- `HasOpenSupport μ` holds if and only if there exists a nonempty open set `V ⊆ μ.support`. -/
theorem hasOpenSupport_iff_exists_isOpen (μ : Measure S) :
    HasOpenSupport μ ↔ ∃ V : Set S, IsOpen V ∧ V.Nonempty ∧ V ⊆ μ.support := by
  refine ⟨fun h ↦ ⟨interior μ.support, isOpen_interior, h, interior_subset⟩, ?_⟩
  rintro ⟨V, hV_open, ⟨x, hxV⟩, hV_sub⟩
  exact ⟨x, interior_maximal hV_sub hV_open hxV⟩

/-- Any measure with full support on a nonempty space has open support. -/
theorem hasOpenSupport_of_support_eq_univ [Nonempty S] {μ : Measure S}
    (hsupp : μ.support = Set.univ) : HasOpenSupport μ := by
  rw [hasOpenSupport_iff, hsupp, interior_univ]
  exact Set.univ_nonempty

/-- Any open-positive measure on a nonempty space has open support. -/
theorem hasOpenSupport_of_isOpenPosMeasure [Nonempty S] (μ : Measure S) [μ.IsOpenPosMeasure] :
    HasOpenSupport μ :=
  hasOpenSupport_of_support_eq_univ Measure.support_eq_univ

private lemma ball_half_subset_ball {X : Type*} [PseudoMetricSpace X] {x y : X} {r : ℝ}
    (hxy : x ∈ Metric.ball y (r / 2)) : Metric.ball y (r / 2) ⊆ Metric.ball x r := by
  intro z hz
  rw [Metric.mem_ball] at hxy hz ⊢
  calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
    _ = dist z y + dist x y := by rw [dist_comm y x]
    _ < r / 2 + r / 2 := add_lt_add hz hxy
    _ = r := add_halves r

/-- On a compact metric space, if a finite measure `μ` satisfies `μ.support = Set.univ`, then for
every radius `r > 0` there is a uniform constant `c > 0` such that `c ≤ μ.real (Metric.ball x r)`
for all `x : S`. -/
theorem exists_pos_le_measureReal_ball_of_support_univ
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hsupp : μ.support = Set.univ)
    {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∀ x : X, c ≤ μ.real (Metric.ball x r) := by
  by_cases hne : Nonempty X
  · have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (r / 2) := fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hr)⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x (r / 2))
      (fun _ ↦ Metric.isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      obtain ⟨x₀⟩ := hne
      obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x₀))
      exact ⟨y, hy⟩
    have hpos : ∀ y ∈ t, 0 < μ.real (Metric.ball y (r / 2)) := by
      intro y _
      have hy_supp : y ∈ μ.support := hsupp.symm ▸ Set.mem_univ y
      have hμ_pos : 0 < μ (Metric.ball y (r / 2)) :=
        (Measure.mem_support_iff_forall y).mp hy_supp _ (Metric.ball_mem_nhds y (half_pos hr))
      exact ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ _)
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      t.exists_min_image (fun y ↦ μ.real (Metric.ball y (r / 2))) ht_ne
    refine ⟨μ.real (Metric.ball y₀ (r / 2)), hpos y₀ hy₀_mem, fun x ↦ ?_⟩
    obtain ⟨y, hy_mem, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact (hy₀_min y hy_mem).trans (measureReal_mono (ball_half_subset_ball hxy))
  · exact ⟨1, one_pos, fun x ↦ (hne ⟨x⟩).elim⟩

/-- On a metric space, if `V ⊆ μ.support` is a subset and `K ⊆ V` is compact, then for
every `r > 0` there is a uniform constant `c > 0` such that `c ≤ μ.real (Metric.ball x r)` for all
`x ∈ K`. -/
theorem exists_pos_le_measureReal_ball_subset
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {V K : Set X}
    (hV_sub : V ⊆ μ.support) (hK : IsCompact K) (hKV : K ⊆ V)
    {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∀ x ∈ K, c ≤ μ.real (Metric.ball x r) := by
  by_cases hKne : K.Nonempty
  · have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (r / 2) := fun x hx ↦
      Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos hr)⟩
    obtain ⟨t, htK, ht_fin, ht⟩ := hK.elim_finite_subcover_image
      (fun x _ ↦ Metric.isOpen_ball (x := x) (ε := r / 2)) hcov
    have ht_ne : t.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne
      obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (ht hx₀)
      exact ⟨y, hy⟩
    have hpos : ∀ y ∈ t, 0 < μ.real (Metric.ball y (r / 2)) := by
      intro y hy
      have hy_supp : y ∈ μ.support := hV_sub (hKV (htK hy))
      have hμ_pos : 0 < μ (Metric.ball y (r / 2)) :=
        (Measure.mem_support_iff_forall y).mp hy_supp _ (Metric.ball_mem_nhds y (half_pos hr))
      exact ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ _)
    let t_finset : Finset X := ht_fin.toFinset
    have ht_fs_ne : t_finset.Nonempty := by
      obtain ⟨y, hy⟩ := ht_ne
      exact ⟨y, ht_fin.mem_toFinset.mpr hy⟩
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      t_finset.exists_min_image (fun y ↦ μ.real (Metric.ball y (r / 2))) ht_fs_ne
    refine ⟨μ.real (Metric.ball y₀ (r / 2)), hpos y₀ (ht_fin.mem_toFinset.mp hy₀_mem),
      fun x hx ↦ ?_⟩
    obtain ⟨y, hy_mem, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact (hy₀_min y (ht_fin.mem_toFinset.mpr hy_mem)).trans
      (measureReal_mono (ball_half_subset_ball hxy))
  · exact ⟨1, one_pos, fun x hx ↦ (hKne ⟨x, hx⟩).elim⟩

/-- Nontrivial positive witness for `HasOpenSupport`: Lebesgue measure on `ℝ` has full (hence open)
support. -/
theorem exists_nontrivial_hasOpenSupport :
    ∃ μ : Measure ℝ, μ ≠ 0 ∧ HasOpenSupport μ := by
  refine ⟨volume, ?_, hasOpenSupport_of_isOpenPosMeasure (volume : Measure ℝ)⟩
  intro h0
  have h1 : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  rw [h0] at h1
  simp at h1

/-- Nontrivial negative witness for `HasOpenSupport`: the Dirac probability measure
`Measure.dirac 0` on `ℝ` has singleton support `{0}` with empty interior. -/
theorem exists_nontrivial_not_hasOpenSupport :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ), ¬ HasOpenSupport μ := by
  refine ⟨Measure.dirac 0, inferInstance, ?_⟩
  rw [hasOpenSupport_iff]
  rintro ⟨x, hx⟩
  have hsub : (Measure.dirac (0 : ℝ)).support ⊆ ({0} : Set ℝ) :=
    Measure.support_subset_of_isClosed isClosed_singleton (by simp)
  have hx_int : x ∈ interior ({0} : Set ℝ) := interior_mono hsub hx
  have hopen : IsOpen (interior ({0} : Set ℝ)) := isOpen_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx_int
  have h0 : x = 0 := Set.mem_singleton_iff.mp (interior_subset hx_int)
  have hmem : x + ε / 2 ∈ ({0} : Set ℝ) :=
    interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith))
  rw [Set.mem_singleton_iff, h0, zero_add] at hmem
  linarith

end OpenSupport

end PaperLib.MeasureTheory

namespace PaperLib.ProbabilityTheory

/-! ### Burchard–Fortier divergence criterion -/

section BurchardFortierDefs

variable {S Ω : Type*} [PseudoMetricSpace S] [MeasurableSpace Ω]

/-- A sequence of random variables `U : ℕ → Ω → S` satisfies the *Burchard–Fortier condition* under
`P : Measure Ω` if for every radius `r > 0` and every deterministic sequence of centers
`v : ℕ → S`, the series of ball-hitting probabilities diverges in `ℝ≥0∞`:
`∑' n : ℕ, P {ω | U n ω ∈ Metric.ball (v n) r} = ∞`. -/
def SatisfiesBurchardFortier (P : Measure Ω) (U : ℕ → Ω → S) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (v : ℕ → S), ∑' n : ℕ, P {ω | U n ω ∈ Metric.ball (v n) r} = ∞

/-- Definitional unfolding of `SatisfiesBurchardFortier`. -/
theorem satisfiesBurchardFortier_def (P : Measure Ω) (U : ℕ → Ω → S) :
    SatisfiesBurchardFortier P U =
      ∀ (r : ℝ), 0 < r → ∀ (v : ℕ → S), ∑' n : ℕ, P {ω | U n ω ∈ Metric.ball (v n) r} = ∞ := by
  rw [SatisfiesBurchardFortier]

/-- Equational characterization of `SatisfiesBurchardFortier`. -/
@[grind =]
theorem satisfiesBurchardFortier_iff (P : Measure Ω) (U : ℕ → Ω → S) :
    SatisfiesBurchardFortier P U ↔
      ∀ (r : ℝ), 0 < r → ∀ (v : ℕ → S), ∑' n : ℕ, P {ω | U n ω ∈ Metric.ball (v n) r} = ∞ :=
  Iff.rfl

/-- On a finite measure space, `SatisfiesBurchardFortier P U` is equivalent to non-summability in
`ℝ` of `fun n ↦ P.real {ω | U n ω ∈ Metric.ball (v n) r}` for every `r > 0` and `v : ℕ → S`. -/
theorem satisfiesBurchardFortier_iff_not_summable_real {P : Measure Ω} [IsFiniteMeasure P]
    {U : ℕ → Ω → S} :
    SatisfiesBurchardFortier P U ↔
      ∀ (r : ℝ), 0 < r → ∀ (v : ℕ → S),
        ¬ Summable (fun n : ℕ ↦ P.real {ω | U n ω ∈ Metric.ball (v n) r}) := by
  constructor
  · intro h r hr v hsum
    have hfin : ∑' n : ℕ, P {ω | U n ω ∈ Metric.ball (v n) r} ≠ ∞ := by
      have hnn : Summable (fun n : ℕ ↦ (P {ω | U n ω ∈ Metric.ball (v n) r}).toNNReal) :=
        NNReal.summable_coe.mp hsum
      have hcoe : (fun n : ℕ ↦ P {ω | U n ω ∈ Metric.ball (v n) r}) =
          fun n ↦ ((P {ω | U n ω ∈ Metric.ball (v n) r}).toNNReal : ℝ≥0∞) := by
        funext n
        exact (ENNReal.coe_toNNReal (measure_ne_top P _)).symm
      rw [hcoe, ← ENNReal.coe_tsum hnn]
      exact ENNReal.coe_ne_top
    exact hfin (h r hr v)
  · intro h r hr v
    by_contra hne
    have hsum : Summable (fun n : ℕ ↦ P.real {ω | U n ω ∈ Metric.ball (v n) r}) := by
      simpa [Measure.real] using ENNReal.summable_toReal hne
    exact h r hr v hsum

/-- Shifting a sequence by a fixed offset preserves `SatisfiesBurchardFortier` on finite measure
spaces. -/
theorem SatisfiesBurchardFortier.shift {P : Measure Ω} [IsFiniteMeasure P]
    {U : ℕ → Ω → S} (hU : SatisfiesBurchardFortier P U) (k : ℕ) :
    SatisfiesBurchardFortier P (fun n ↦ U (k + n)) := by
  rw [satisfiesBurchardFortier_iff_not_summable_real] at hU ⊢
  intro r hr v hsum
  let v' : ℕ → S := fun n ↦ if k ≤ n then v (n - k) else v 0
  have hsum' : Summable (fun n : ℕ ↦ P.real {ω | U n ω ∈ Metric.ball (v' n) r}) := by
    rw [← summable_nat_add_iff k]
    refine hsum.congr fun n ↦ ?_
    have hk : k ≤ n + k := Nat.le_add_left k n
    have hv : v' (n + k) = v n := by simp [v', hk]
    rw [hv, Nat.add_comm n k]
  exact hU r hr v' hsum'

/-- Sufficient criterion for `SatisfiesBurchardFortier`: if for every `r > 0` there exists a uniform
positive lower bound `c > 0` on `P.real {ω | U n ω ∈ Metric.ball x r}` across all `n` and `x`,
then `U` satisfies the Burchard–Fortier condition. -/
theorem satisfiesBurchardFortier_of_exists_pos_le_measureReal_ball
    {P : Measure Ω} [IsFiniteMeasure P] {U : ℕ → Ω → S}
    (h : ∀ r : ℝ, 0 < r → ∃ c > 0, ∀ (n : ℕ) (x : S),
      c ≤ P.real {ω | U n ω ∈ Metric.ball x r}) :
    SatisfiesBurchardFortier P U := by
  rw [satisfiesBurchardFortier_iff_not_summable_real]
  intro r hr v hsum
  obtain ⟨c, hc, hle⟩ := h r hr
  have htend : Tendsto (fun n : ℕ ↦ P.real {ω | U n ω ∈ Metric.ball (v n) r}) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (c / 2) (half_pos hc)
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
  linarith [hle N (v N)]

/-- On a compact metric space, if each `U n` has the same full-support law `μ` (`μ.support = univ`),
then `U` satisfies the Burchard–Fortier condition. -/
theorem satisfiesBurchardFortier_of_support_eq_univ
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {U : ℕ → Ω → X} {μ : Measure X} [IsFiniteMeasure μ]
    (hmeas : ∀ n, Measurable (U n)) (hlaw : ∀ n, P.map (U n) = μ)
    (hsupp : μ.support = Set.univ) :
    SatisfiesBurchardFortier P U := by
  refine satisfiesBurchardFortier_of_exists_pos_le_measureReal_ball fun r hr ↦ ?_
  obtain ⟨c, hc, hle⟩ :=
    PaperLib.MeasureTheory.exists_pos_le_measureReal_ball_of_support_univ hsupp hr
  refine ⟨c, hc, fun n x ↦ ?_⟩
  have hmap : P.real {ω | U n ω ∈ Metric.ball x r} = μ.real (Metric.ball x r) := by
    rw [← hlaw n, Measure.real_def, Measure.real_def,
      Measure.map_apply (hmeas n) Metric.isOpen_ball.measurableSet]
    rfl
  rw [hmap]
  exact hle x

/-- A stationary measurable sequence in a compact metric space whose marginal law `P.map (U 0)` has
full support satisfies `SatisfiesBurchardFortier P U`. -/
theorem satisfiesBurchardFortier_of_isStationarySeq_of_support_eq_univ
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {U : ℕ → Ω → X}
    (hstat : PaperLib.MeasureTheory.IsStationarySeq P U) (hmeas : ∀ n, Measurable (U n))
    (hsupp : (P.map (U 0)).support = Set.univ) :
    SatisfiesBurchardFortier P U :=
  have : IsFiniteMeasure (P.map (U 0)) := Measure.isFiniteMeasure_map P (U 0)
  satisfiesBurchardFortier_of_support_eq_univ hmeas (hstat.map_apply_eq hmeas) hsupp

/-- **Compact-metric uniform infimum divergence theorem**: on a compact metric space `S`, if `U`
satisfies `SatisfiesBurchardFortier P U`, then for every radius `r > 0`, the uniform spatial
infimum series diverges:
`∑' n : ℕ, ⨅ x : S, P {ω | U n ω ∈ Metric.ball x r} = ∞`. -/
theorem tsum_iInf_ball_eq_top_of_satisfiesBurchardFortier
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {P : Measure Ω} {U : ℕ → Ω → X}
    (hU : SatisfiesBurchardFortier P U) {r : ℝ} (hr : 0 < r) :
    ∑' n : ℕ, ⨅ x : X, P {ω | U n ω ∈ Metric.ball x r} = ∞ := by
  by_cases hne : Nonempty X
  · have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (r / 2) := fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hr)⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x (r / 2))
      (fun _ ↦ Metric.isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      obtain ⟨x₀⟩ := hne
      obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x₀))
      exact ⟨y, hy⟩
    have hmin_exists : ∀ n : ℕ,
        ∃ y ∈ t, ∀ z ∈ t,
          P {ω | U n ω ∈ Metric.ball y (r / 2)} ≤ P {ω | U n ω ∈ Metric.ball z (r / 2)} :=
      fun n ↦ t.exists_min_image (fun y ↦ P {ω | U n ω ∈ Metric.ball y (r / 2)}) ht_ne
    choose v _ hv_min using hmin_exists
    have hpoint_le : ∀ (n : ℕ) (x : X),
        P {ω | U n ω ∈ Metric.ball (v n) (r / 2)} ≤ P {ω | U n ω ∈ Metric.ball x r} := by
      intro n x
      obtain ⟨y, hy_mem, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      exact (hv_min n y hy_mem).trans
        (measure_mono fun ω hω ↦ PaperLib.MeasureTheory.ball_half_subset_ball hxy hω)
    have hle_iInf : ∀ n : ℕ,
        P {ω | U n ω ∈ Metric.ball (v n) (r / 2)} ≤ ⨅ x : X, P {ω | U n ω ∈ Metric.ball x r} :=
      fun n ↦ le_iInf (hpoint_le n)
    have hsum_le : ∑' n : ℕ, P {ω | U n ω ∈ Metric.ball (v n) (r / 2)} ≤
        ∑' n : ℕ, ⨅ x : X, P {ω | U n ω ∈ Metric.ball x r} :=
      tsum_le_tsum hle_iInf
    rw [hU (r / 2) (half_pos hr) v] at hsum_le
    exact top_le_iff.mp hsum_le
  · have : IsEmpty X := not_nonempty_iff.mp hne
    have htop : ∀ n : ℕ, (⨅ x : X, P {ω | U n ω ∈ Metric.ball x r}) = ∞ := fun _ ↦ iInf_of_empty _
    simp only [htop]
    exact ENNReal.tsum_top

/-- On a compact metric space with a finite measure `P`, `SatisfiesBurchardFortier P U` holds if
and only if for every `r > 0`, the real spatial infimum sequence
`fun n ↦ (⨅ x : X, P {ω | U n ω ∈ Metric.ball x r}).toReal` is not summable. -/
theorem satisfiesBurchardFortier_iff_not_summable_iInf
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {P : Measure Ω} [IsFiniteMeasure P] {U : ℕ → Ω → X} :
    SatisfiesBurchardFortier P U ↔
      ∀ (r : ℝ), 0 < r →
        ¬ Summable (fun n : ℕ ↦ (⨅ x : X, P {ω | U n ω ∈ Metric.ball x r}).toReal) := by
  constructor
  · intro hU r hr hsum
    have hne_top : ∀ n : ℕ, (⨅ x : X, P {ω | U n ω ∈ Metric.ball x r}) ≠ ∞ := by
      intro n
      obtain ⟨x₀⟩ := ‹Nonempty X›
      exact ((iInf_le (fun x : X ↦ P {ω | U n ω ∈ Metric.ball x r}) x₀).trans_lt
        (measure_lt_top P _)).ne
    have hnn : Summable (fun n : ℕ ↦ (⨅ x : X, P {ω | U n ω ∈ Metric.ball x r}).toNNReal) :=
      NNReal.summable_coe.mp hsum
    have hcoe : (fun n : ℕ ↦ ⨅ x : X, P {ω | U n ω ∈ Metric.ball x r}) =
        fun n ↦ ((⨅ x : X, P {ω | U n ω ∈ Metric.ball x r}).toNNReal : ℝ≥0∞) := by
      funext n
      exact (ENNReal.coe_toNNReal (hne_top n)).symm
    have hfin : ∑' n : ℕ, ⨅ x : X, P {ω | U n ω ∈ Metric.ball x r} ≠ ∞ := by
      rw [hcoe, ← ENNReal.coe_tsum hnn]
      exact ENNReal.coe_ne_top
    exact hfin (tsum_iInf_ball_eq_top_of_satisfiesBurchardFortier hU hr)
  · intro h r hr v
    by_contra hne_top
    have hsum_v : Summable (fun n : ℕ ↦ P.real {ω | U n ω ∈ Metric.ball (v n) r}) := by
      simpa [Measure.real] using ENNReal.summable_toReal hne_top
    have hle : ∀ n : ℕ, (⨅ x : X, P {ω | U n ω ∈ Metric.ball x r}).toReal ≤
        P.real {ω | U n ω ∈ Metric.ball (v n) r} := fun n ↦
      ENNReal.toReal_mono (measure_ne_top P _)
        (iInf_le (fun x : X ↦ P {ω | U n ω ∈ Metric.ball x r}) (v n))
    exact h r hr (Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) hle hsum_v)

/-- Nontrivial positive witness for `SatisfiesBurchardFortier`: on the compact metric interval
`Set.Icc (0 : ℝ) 1` with the uniform probability measure `volume.comap Subtype.val`, the identity
sequence satisfies `SatisfiesBurchardFortier`. -/
theorem exists_nontrivial_satisfiesBurchardFortier :
    ∃ (P : Measure (Set.Icc (0 : ℝ) 1)) (_ : IsProbabilityMeasure P)
      (U : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      (∀ n, Measurable (U n)) ∧ SatisfiesBurchardFortier P U := by
  let S₀ := Set.Icc (0 : ℝ) 1
  let P : Measure S₀ := (volume : Measure ℝ).comap Subtype.val
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hemb : MeasurableEmbedding (Subtype.val : S₀ → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [Measure.comap_apply _ Subtype.val_injective hemb.measurableSet_image' _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe_subtype]
    change volume (Set.Icc (0 : ℝ) 1) = 1
    simp [Real.volume_Icc]
  have hsupp : P.support = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hball)
    have hemb : MeasurableEmbedding (Subtype.val : S₀ → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [Measure.comap_apply _ Subtype.val_injective hemb.measurableSet_image' _
      Metric.isOpen_ball.measurableSet]
    have hsub : Set.Ioo (max 0 (x.1 - r)) (min 1 (x.1 + r)) ⊆
        Subtype.val '' Metric.ball x r := by
      intro y hy
      have hy0 : 0 ≤ y := (le_max_left 0 _).trans hy.1.le
      have hy1 : y ≤ 1 := hy.2.le.trans (min_le_left 1 _)
      refine ⟨⟨y, hy0, hy1⟩, ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : x.1 - r < y := lt_of_le_of_lt (le_max_right 0 _) hy.1
      have h2 : y < x.1 + r := lt_of_lt_of_le hy.2 (min_le_right 1 _)
      exact ⟨by linarith, by linarith⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]
    have hlt : max 0 (x.1 - r) < min 1 (x.1 + r) := by
      have hx0 : 0 ≤ x.1 := x.2.1
      have hx1 : x.1 ≤ 1 := x.2.2
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  exact ⟨P, hP, fun _ x ↦ x, fun _ ↦ measurable_id,
    satisfiesBurchardFortier_of_support_eq_univ (fun _ ↦ measurable_id)
      (fun _ ↦ Measure.map_id) hsupp⟩

/-- Nontrivial negative witness for `SatisfiesBurchardFortier`: a constant deterministic sequence on
`ℝ` fails `SatisfiesBurchardFortier` at a distant center. -/
theorem exists_nontrivial_not_satisfiesBurchardFortier :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (U : ℕ → ℝ → ℝ),
      (∀ n, Measurable (U n)) ∧ ¬ SatisfiesBurchardFortier P U := by
  refine ⟨Measure.dirac 0, inferInstance, fun _ _ ↦ 0, fun _ ↦ measurable_const, ?_⟩
  intro h
  have htop := h (1 / 2) (by norm_num) (fun _ ↦ 1)
  have hzero : ∀ _ : ℕ,
      Measure.dirac (0 : ℝ) {ω : ℝ | (0 : ℝ) ∈ Metric.ball (1 : ℝ) (1 / 2)} = 0 := by
    intro _
    have hemp : {ω : ℝ | (0 : ℝ) ∈ Metric.ball (1 : ℝ) (1 / 2)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq, Set.mem_empty_iff_false,
        iff_false, not_lt]
      norm_num
    rw [hemp, measure_empty]
  have hsum0 : (∑' _ : ℕ,
      Measure.dirac (0 : ℝ) {ω : ℝ | (0 : ℝ) ∈ Metric.ball (1 : ℝ) (1 / 2)}) = 0 := by
    rw [tsum_congr hzero, tsum_zero]
  rw [hsum0] at htop
  exact ENNReal.zero_ne_top htop

end BurchardFortierDefs

/-! ### Conditional Borel–Cantelli infinite ball-hitting theorems -/

section BallHitting

/-- Deterministic-target infinite ball-hitting theorem: if `U : ℕ → Ω → S` is a mutually
independent measurable sequence satisfying `SatisfiesBurchardFortier P U`, then for every radius
`r > 0` and every deterministic sequence `v : ℕ → S`, almost surely `U n ω ∈ Metric.ball (v n) r`
for infinitely many `n`. -/
theorem ae_frequently_mem_ball_of_iIndepFun
    {S Ω : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → S}
    (hmeas : ∀ n, Measurable (U n)) (hindep : iIndepFun U P)
    (hBF : SatisfiesBurchardFortier P U) {r : ℝ} (hr : 0 < r) (v : ℕ → S) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, U n ω ∈ Metric.ball (v n) r := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let s : ℕ → Set Ω := fun n ↦ {ω | U n ω ∈ Metric.ball (v n) r}
  have hs_meas : ∀ n, MeasurableSet (s n) := fun n ↦
    (hmeas n) Metric.isOpen_ball.measurableSet
  have hs_indep : iIndepSet s P := by
    rw [iIndepSet_iff_meas_biInter hs_meas]
    intro S'
    have hfun := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep) S'
      (sets := fun n ↦ Metric.ball (v n) r) (fun n _ ↦ Metric.isOpen_ball.measurableSet)
    simpa [s, Set.preimage] using hfun
  have hlim_one : P (limsup s atTop) = 1 :=
    measure_limsup_eq_one hs_meas hs_indep (hBF r hr v)
  have hlim_meas : MeasurableSet (limsup s atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ hs_meas k
  have hcompl_zero : P (limsup s atTop)ᶜ = 0 := by
    rw [measure_compl hlim_meas (measure_ne_top P _), measure_univ, hlim_one, tsub_self]
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
    rw [ae_iff]
    exact hcompl_zero
  filter_upwards [hae] with ω hω
  exact (mem_limsup_iff_frequently_mem.mp hω)

/-- **Adapted conditional Borel–Cantelli ball-hitting theorem**: let `U : ℕ → Ω → S` be a
measurable sequence in a compact metric space `S` satisfying `SatisfiesBurchardFortier P U`, and
let `ℱ : Filtration ℕ m0` be a filtration such that for every `k : ℕ`,
- `U (k + 1)` is `ℱ (k + 1)`-measurable, and
- `MeasurableSpace.comap (U (k + 1)) ‹MeasurableSpace S›` is independent of `ℱ k` under `P`.
Then for every predictable target process `V : ℕ → Ω → S` with `∀ k, Measurable[ℱ k] (V (k + 1))`
and every radius `r > 0`, almost surely `U n ω ∈ Metric.ball (V n ω) r` for infinitely many `n`. -/
theorem ae_frequently_mem_ball_of_iIndepFun_of_satisfiesBurchardFortier
    {S Ω : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {U V : ℕ → Ω → S}
    (hU_meas : ∀ n, Measurable[ℱ n] (U n))
    (hV_pred : ∀ k, Measurable[ℱ k] (V (k + 1)))
    (hindep : ∀ k, Indep (MeasurableSpace.comap (U (k + 1)) ‹MeasurableSpace S›) (ℱ k) P)
    (hBF : SatisfiesBurchardFortier P U) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, U n ω ∈ Metric.ball (V n ω) r := by
  classical
  by_cases hne : Nonempty S
  · have hcov : (Set.univ : Set S) ⊆ ⋃ x : S, Metric.ball x (r / 2) := fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hr)⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : S ↦ Metric.ball x (r / 2))
      (fun _ ↦ Metric.isOpen_ball) hcov
    let s : ℕ → Set Ω := fun n ↦ if n = 0 then ∅ else {ω | U n ω ∈ Metric.ball (V n ω) r}
    have hs_meas : ∀ n, MeasurableSet[ℱ n] (s n) := by
      intro n
      cases n with
      | zero => simp [s]
      | succ k =>
        simp only [s, Nat.succ_ne_zero, ↓reduceIte]
        have hV_k1 : Measurable[ℱ (k + 1)] (V (k + 1)) :=
          (hV_pred k).mono (ℱ.mono (Nat.le_succ k)) le_rfl
        have hpair : Measurable[ℱ (k + 1)] (fun ω ↦ (U (k + 1) ω, V (k + 1) ω)) :=
          (hU_meas (k + 1)).prodMk hV_k1
        have hdist : Measurable[ℱ (k + 1)] (fun ω ↦ dist (U (k + 1) ω) (V (k + 1) ω)) :=
          continuous_dist.measurable.comp hpair
        exact hdist measurableSet_Iio
    let p_inf : ℕ → ℝ := fun k ↦ (⨅ x : S, P {ω | U (k + 1) ω ∈ Metric.ball x (r / 2)}).toReal
    have hp_inf_nn : ∀ k, 0 ≤ p_inf k := fun _ ↦ ENNReal.toReal_nonneg
    have hp_inf_nsum : ¬ Summable p_inf := by
      have hBF_shift := hBF.shift 1
      have hnsum := (satisfiesBurchardFortier_iff_not_summable_iInf (X := S)
        (P := P) (U := fun k ↦ U (1 + k))).mp hBF_shift (r / 2) (half_pos hr)
      intro hsum
      apply hnsum
      refine hsum.congr fun k ↦ ?_
      simp only [p_inf, Nat.add_comm 1 k]
    have hcond_ge : ∀ k : ℕ, ∀ᵐ ω ∂P, p_inf k ≤ condEventProb ℱ P s k ω := by
      intro k
      let B_set : S → Set Ω := fun y ↦ {ω | V (k + 1) ω ∈ Metric.ball y (r / 2)}
      let A_set : S → Set Ω := fun y ↦ {ω | U (k + 1) ω ∈ Metric.ball y (r / 2)}
      have hB_meas : ∀ y : S, MeasurableSet[ℱ k] (B_set y) :=
        fun y ↦ (hV_pred k) Metric.isOpen_ball.measurableSet
      have hA_meas : ∀ y : S, MeasurableSet[MeasurableSpace.comap (U (k + 1)) ‹MeasurableSpace S›]
          (A_set y) := fun y ↦ ⟨Metric.ball y (r / 2), Metric.isOpen_ball.measurableSet, rfl⟩
      have hA_indep : ∀ y : S,
          P[(A_set y).indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[P] fun _ ↦ P.real (A_set y) := by
        intro y
        have hU_m0 : Measurable (U (k + 1)) := (hU_meas (k + 1)).mono (ℱ.le (k + 1)) le_rfl
        have hA_m0 : MeasurableSet (A_set y) := hU_m0 Metric.isOpen_ball.measurableSet
        have hsm : StronglyMeasurable[MeasurableSpace.comap (U (k + 1)) ‹MeasurableSpace S›]
            ((A_set y).indicator (1 : Ω → ℝ)) :=
          stronglyMeasurable_one.indicator (hA_meas y)
        refine (condExp_indep_eq hU_m0.comap_le (ℱ.le k) hsm (hindep k)).trans ?_
        filter_upwards with _
        change ∫ ω, (A_set y).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (A_set y)
        rw [integral_indicator_const _ hA_m0, smul_eq_mul, mul_one]
      have h_sub_indicator : ∀ y : S,
          (B_set y).indicator (1 : Ω → ℝ) * (A_set y).indicator (1 : Ω → ℝ) ≤
            (s (k + 1)).indicator (1 : Ω → ℝ) := by
        intro y ω
        simp only [Pi.mul_apply, s, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hBy : ω ∈ B_set y
        · by_cases hAy : ω ∈ A_set y
          · have hBy' : dist (V (k + 1) ω) y < r / 2 := Metric.mem_ball.mp hBy
            have hAy' : dist (U (k + 1) ω) y < r / 2 := Metric.mem_ball.mp hAy
            have hmem : ω ∈ {ω' | U (k + 1) ω' ∈ Metric.ball (V (k + 1) ω') r} := by
              change dist (U (k + 1) ω) (V (k + 1) ω) < r
              calc dist (U (k + 1) ω) (V (k + 1) ω)
                _ ≤ dist (U (k + 1) ω) y + dist y (V (k + 1) ω) := dist_triangle _ _ _
                _ = dist (U (k + 1) ω) y + dist (V (k + 1) ω) y := by rw [dist_comm y]
                _ < r / 2 + r / 2 := add_lt_add hAy' hBy'
                _ = r := add_halves r
            rw [Set.indicator_of_mem hBy, Set.indicator_of_mem hAy, Set.indicator_of_mem hmem]
            simp
          · simp [hBy, hAy, Set.indicator_apply_nonneg]
        · simp [hBy, Set.indicator_apply_nonneg]
      have h_each : ∀ y ∈ t, ∀ᵐ ω ∂P,
          ω ∈ B_set y → p_inf k ≤ condEventProb ℱ P s k ω := by
        intro y _
        have hU_m0 : Measurable (U (k + 1)) := (hU_meas (k + 1)).mono (ℱ.le (k + 1)) le_rfl
        have hA_m0 : MeasurableSet (A_set y) := hU_m0 Metric.isOpen_ball.measurableSet
        have hB_m0 : MeasurableSet (B_set y) := ℱ.le k _ (hB_meas y)
        have hA_int : Integrable ((A_set y).indicator (1 : Ω → ℝ)) P :=
          (integrable_const (1 : ℝ)).indicator hA_m0
        have hs_int : Integrable ((s (k + 1)).indicator (1 : Ω → ℝ)) P :=
          (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hs_meas (k + 1)))
        have hBA_int : Integrable
            ((B_set y).indicator (1 : Ω → ℝ) * (A_set y).indicator (1 : Ω → ℝ)) P := by
          have heq : (B_set y).indicator (1 : Ω → ℝ) * (A_set y).indicator (1 : Ω → ℝ) =
              (B_set y ∩ A_set y).indicator (1 : Ω → ℝ) := by
            ext ω
            by_cases h1 : ω ∈ B_set y <;> by_cases h2 : ω ∈ A_set y <;> simp [h1, h2]
          rw [heq]
          exact (integrable_const (1 : ℝ)).indicator (hB_m0.inter hA_m0)
        have hmono :
            P[(B_set y).indicator (1 : Ω → ℝ) * (A_set y).indicator (1 : Ω → ℝ) | ℱ k] ≤ᵐ[P]
              P[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] :=
          condExp_mono hBA_int hs_int (ae_of_all P (h_sub_indicator y))
        have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ k)
          (stronglyMeasurable_one.indicator (hB_meas y)) hBA_int hA_int
        filter_upwards [hmono, hpull, hA_indep y] with ω hm hp ha hBy
        rw [condEventProb_apply]
        have h1 : P.real (A_set y) ≤ P[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω := by
          have h2 := hm
          rw [hp, Pi.mul_apply, ha, Set.indicator_of_mem hBy, Pi.one_apply, one_mul] at h2
          exact h2
        have hinf : p_inf k ≤ P.real (A_set y) :=
          ENNReal.toReal_mono (measure_ne_top P _)
            (iInf_le (fun x : S ↦ P {ω | U (k + 1) ω ∈ Metric.ball x (r / 2)}) y)
        exact hinf.trans h1
      have h_all : ∀ᵐ ω ∂P, ∀ y ∈ t,
          ω ∈ B_set y → p_inf k ≤ condEventProb ℱ P s k ω :=
        (ae_ball_iff t.countable_toSet).mpr h_each
      filter_upwards [h_all] with ω hω
      obtain ⟨y, hy_mem, hy_ball⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (V (k + 1) ω)))
      exact hω y hy_mem hy_ball
    have hdiff_zero : P (Set.univ \ limsup s atTop) = 0 := by
      refine measure_diff_limsup_eq_zero_of_le_condEventProb (ℱ := ℱ) (μ := P)
        hs_meas (G := Set.univ) (r := fun k _ ↦ p_inf k) ?_
      filter_upwards [ae_all_iff.mpr hcond_ge] with ω hω _
      exact ⟨fun k ↦ ⟨hp_inf_nn k, hω k⟩, hp_inf_nsum⟩
    have hae : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
      rw [ae_iff]
      have hset : {a : Ω | a ∉ limsup s atTop} = Set.univ \ limsup s atTop := by
        ext a; simp
      rw [hset]
      exact hdiff_zero
    filter_upwards [hae] with ω hω
    have hfreq := mem_limsup_iff_frequently_mem.mp hω
    refine hfreq.mono fun n hn ↦ ?_
    cases n with
    | zero => simp [s] at hn
    | succ k => simpa [s] using hn
  · exact ae_of_all P fun ω ↦ (hne ⟨U 0 ω⟩).elim

/-- Specialization of `ae_frequently_mem_ball_of_iIndepFun_of_satisfiesBurchardFortier` to the
natural filtration of a mutually independent sequence `U : ℕ → Ω → S`: for any predictable target
sequence `V : ℕ → Ω → S` where `V (k + 1)` is measurable with respect to
`⨆ j ≤ k, MeasurableSpace.comap (U j) ‹MeasurableSpace S›`, almost surely
`U n ω ∈ Metric.ball (V n ω) r` for infinitely many `n`. -/
theorem ae_frequently_mem_ball_of_iIndepFun_natural_of_satisfiesBurchardFortier
    {S Ω : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    {m0 : MeasurableSpace Ω} {P : Measure Ω} {U V : ℕ → Ω → S}
    (hmeas : ∀ n, Measurable (U n)) (hindep : iIndepFun U P)
    (hV_pred : ∀ k, Measurable[⨆ j ≤ k, MeasurableSpace.comap (U j) ‹MeasurableSpace S›]
      (V (k + 1)))
    (hBF : SatisfiesBurchardFortier P U) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, U n ω ∈ Metric.ball (V n ω) r := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let ℱ : Filtration ℕ m0 :=
    { seq := fun n ↦ ⨆ j ≤ n, MeasurableSpace.comap (U j) ‹MeasurableSpace S›
      mono' := fun i j hij ↦
        iSup₂_le fun k (hki : k ≤ i) ↦
          le_iSup₂_of_le k (le_trans hki hij) le_rfl
      le' := fun n ↦ iSup₂_le fun j _ ↦ (hmeas j).comap_le }
  have hU_adp : ∀ n, Measurable[ℱ n] (U n) := by
    intro n s hs
    have hmem : MeasurableSet[MeasurableSpace.comap (U n) ‹MeasurableSpace S›] (U n ⁻¹' s) :=
      ⟨s, hs, rfl⟩
    exact (le_iSup₂_of_le n le_rfl le_rfl :
      MeasurableSpace.comap (U n) ‹MeasurableSpace S› ≤ ℱ n) _ hmem
  have hindep_step :
      ∀ k, Indep (MeasurableSpace.comap (U (k + 1)) ‹MeasurableSpace S›) (ℱ k) P := by
    intro k
    have hdisj : Disjoint ({k + 1} : Set ℕ) {j : ℕ | j ≤ k} := by
      simp [Set.disjoint_singleton_left]
    have h := indep_iSup_of_disjoint (fun j ↦ (hmeas j).comap_le) hindep hdisj
    simpa [ℱ, iSup_singleton] using h
  exact ae_frequently_mem_ball_of_iIndepFun_of_satisfiesBurchardFortier
    (ℱ := ℱ) hU_adp hV_pred hindep_step hBF hr

end BallHitting

end PaperLib.ProbabilityTheory
