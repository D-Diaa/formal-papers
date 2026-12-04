module

public import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Topological.AlmostWeakSpecification

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Periodic Specification Property and Sigmund's Density Theorem

This module formalizes the periodic specification property on pseudometric spaces, proves that for
a surjective map it implies metric specification and topological mixing, develops periodic-orbit
empirical measures (`Dynamics.periodicOrbitMeasure`, `Dynamics.periodicOrbitProbMeasure`) with
invariance and ergodicity, and proves Sigmund's density theorem: for a continuous map on a compact
nonempty Borel metric space with periodic specification, periodic-orbit probability measures (and
hence ergodic invariant measures) are weakly dense in all invariant Borel probability measures.

## Main declarations

- `Dynamics.HasPeriodicSpecification`, `hasPeriodicSpecification_def`,
  `hasPeriodicSpecification_iff`, `hasPeriodicSpecification_iff_two_le`,
  `HasPeriodicSpecification.hasSpecification`, `HasPeriodicSpecification.isTopologicallyMixing`,
  `HasPeriodicSpecification.surjective_of_compact`
- `Dynamics.periodicOrbitMeasure`, `Dynamics.periodicOrbitProbMeasure`,
  `isProbabilityMeasure_periodicOrbitMeasure`, `isInvariant_periodicOrbitMeasure`,
  `measurePreserving_periodicOrbitMeasure`, `ergodic_periodicOrbitMeasure`
- `Dynamics.HasPeriodicSpecification.dense_periodicOrbit_measures`,
  `Dynamics.HasPeriodicSpecification.invariant_subset_closure_periodicOrbit_measures`,
  `Dynamics.HasPeriodicSpecification.dense_ergodic_measures`,
  `Dynamics.HasPeriodicSpecification.invariant_subset_closure_ergodic_measures`
- `Dynamics.hasPeriodicSpecification_twoSidedShift_weighted`,
  `Dynamics.hasPeriodicSpecification_twoSidedShift_bool_weighted`,
  `Dynamics.not_hasPeriodicSpecification_id`
-/

public section

namespace Dynamics

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Periodic specification property -/

section PeriodicSpecificationDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- The periodic specification property for `T : X → X` on a pseudometric space: for every
`ε > 0`, there exists a gap length `k : ℕ` such that any finite family of orbit segments `x j` on
`[a j, b j)` with `a 0 = 0`, `a j < b j`, and `b j + k ≤ a (j + 1)` is `ε`-shadowed on each
`[a j, b j)` by a periodic point `y` of period `b (n - 1) + k`. -/
@[expose]
def HasPeriodicSpecification (T : X → X) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ (n : ℕ) (hn : 0 < n), ∀ (x : Fin n → X) (a b : Fin n → ℕ),
    a ⟨0, hn⟩ = 0 → (∀ j : Fin n, a j < b j) →
    (∀ (j : ℕ) (hj : j + 1 < n), b ⟨j, Nat.lt_of_succ_lt hj⟩ + k ≤ a ⟨j + 1, hj⟩) →
    ∃ y : X, T^[b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + k] y = y ∧
      ∀ (j : Fin n) (i : ℕ), a j ≤ i → i < b j → dist (T^[i] y) (T^[i] (x j)) ≤ ε

/-- Definitional unfolding of `Dynamics.HasPeriodicSpecification`. -/
lemma hasPeriodicSpecification_def (T : X → X) :
    HasPeriodicSpecification T =
      (∀ ε > 0, ∃ k : ℕ, ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → X) (a b : Fin n → ℕ),
        a ⟨0, hn⟩ = 0 → (∀ j : Fin n, a j < b j) →
        (∀ (j : ℕ) (hj : j + 1 < n),
          b ⟨j, Nat.lt_of_succ_lt hj⟩ + k ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, T^[b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + k] y = y ∧
          ∀ (j : Fin n) (i : ℕ),
            a j ≤ i → i < b j → dist (T^[i] y) (T^[i] (x j)) ≤ ε) :=
  rfl

/-- Characterization of `Dynamics.HasPeriodicSpecification`. -/
lemma hasPeriodicSpecification_iff {T : X → X} :
    HasPeriodicSpecification T ↔
      ∀ ε > 0, ∃ k : ℕ, ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → X) (a b : Fin n → ℕ),
        a ⟨0, hn⟩ = 0 → (∀ j : Fin n, a j < b j) →
        (∀ (j : ℕ) (hj : j + 1 < n),
          b ⟨j, Nat.lt_of_succ_lt hj⟩ + k ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, T^[b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + k] y = y ∧
          ∀ (j : Fin n) (i : ℕ),
            a j ≤ i → i < b j → dist (T^[i] y) (T^[i] (x j)) ≤ ε :=
  Iff.rfl

/-- Characterization of `Dynamics.HasPeriodicSpecification` requiring at least two orbit
segments (`2 ≤ n`). -/
theorem hasPeriodicSpecification_iff_two_le {T : X → X} :
    HasPeriodicSpecification T ↔
      ∀ ε > 0, ∃ k : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → X) (a b : Fin n → ℕ),
        a ⟨0, by omega⟩ = 0 → (∀ j : Fin n, a j < b j) →
        (∀ (j : ℕ) (hj : j + 1 < n),
          b ⟨j, Nat.lt_of_succ_lt hj⟩ + k ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, T^[b ⟨n - 1, by omega⟩ + k] y = y ∧
          ∀ (j : Fin n) (i : ℕ),
            a j ≤ i → i < b j → dist (T^[i] y) (T^[i] (x j)) ≤ ε := by
  refine ⟨fun h ε hε ↦ let ⟨k, hk⟩ := h ε hε; ⟨k, fun n hn ↦ hk n (by omega)⟩,
    fun h ε hε ↦ ?_⟩
  obtain ⟨k₂, hk₂⟩ := h ε hε
  refine ⟨2 * k₂ + 1, fun n hn x a b ha0 hab hgap ↦ ?_⟩
  let last : ℕ := b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let x' : Fin (n + 1) → X := fun j ↦ if hj : j.1 < n then x ⟨j.1, hj⟩ else x ⟨0, hn⟩
  let a' : Fin (n + 1) → ℕ := fun j ↦ if hj : j.1 < n then a ⟨j.1, hj⟩ else last + k₂
  let b' : Fin (n + 1) → ℕ :=
    fun j ↦ if hj : j.1 < n then b ⟨j.1, hj⟩ else last + k₂ + 1
  have ha'0 : a' ⟨0, by omega⟩ = 0 := by simpa only [a', dite_eq_left hn] using ha0
  have ha'b' : ∀ j : Fin (n + 1), a' j < b' j := fun j ↦ by
    dsimp only [a', b']; split_ifs with hj; exacts [hab ⟨j.1, hj⟩, by omega]
  have hgap' : ∀ (j : ℕ) (hj : j + 1 < n + 1),
      b' ⟨j, Nat.lt_of_succ_lt hj⟩ + k₂ ≤ a' ⟨j + 1, hj⟩ := fun j hj ↦ by
    have hj0 : j < n := by omega
    dsimp only [a', b']; rw [dite_eq_left hj0]
    by_cases hj1 : j + 1 < n
    · rw [dite_eq_left hj1]; exact le_trans (by omega) (hgap j hj1)
    · rw [dite_eq_right hj1]
      have hlast : (⟨j, hj0⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
        Fin.ext (by dsimp only; omega)
      simp only [last, hlast, le_rfl]
  obtain ⟨y, hy_per, hy_shad⟩ := hk₂ (n + 1) (by omega) x' a' b' ha'0 ha'b' hgap'
  have hy_per' : T^[last + (2 * k₂ + 1)] y = y := by
    rwa [show b' ⟨n + 1 - 1, by omega⟩ + k₂ = last + (2 * k₂ + 1) by
      dsimp only [b']; rw [dite_eq_right (by omega)]; omega] at hy_per
  refine ⟨y, hy_per', fun j i hi1 hi2 ↦ by
    simpa only [x', dite_eq_left j.2] using hy_shad ⟨j.1, Nat.lt_succ_of_lt j.2⟩ i
      (by simpa only [a', dite_eq_left j.2] using hi1)
      (by simpa only [b', dite_eq_left j.2] using hi2)⟩

private lemma start_le_of_gap {n k : ℕ} (hn : 0 < n) {a b : Fin n → ℕ}
    (hab : ∀ j : Fin n, a j ≤ b j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < n),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + k ≤ a ⟨j + 1, hj⟩) :
    ∀ j : Fin n, a ⟨0, hn⟩ ≤ a j := fun j ↦ by
  have hmono : ∀ m hm, a ⟨0, hn⟩ ≤ a ⟨m, hm⟩ := fun m ↦ by
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm; have := ih (Nat.lt_of_succ_lt hm); have := hab ⟨m, Nat.lt_of_succ_lt hm⟩
      have := hgap m hm; omega
  exact hmono j.1 j.2

/-- A surjective map `T : X → X` with the periodic specification property satisfies the metric
specification property `Dynamics.HasSpecification`. -/
theorem HasPeriodicSpecification.hasSpecification {T : X → X}
    (hspec : HasPeriodicSpecification T) (hsurj : Function.Surjective T) :
    HasSpecification T := by
  rw [hasSpecification_iff_exists_gap]; intro ε hε
  obtain ⟨k, hk⟩ := hspec (ε / 2) (half_pos hε)
  refine ⟨k + 1, fun n hn x a b hab hgap ↦ ?_⟩
  let s₀ : ℕ := a ⟨0, hn⟩
  have hle : ∀ j : Fin n, s₀ ≤ a j := start_le_of_gap hn hab hgap
  let a' : Fin n → ℕ := fun j ↦ a j - s₀; let b' : Fin n → ℕ := fun j ↦ b j + 1 - s₀
  have ha'b' : ∀ j : Fin n, a' j < b' j := fun j ↦ by
    have := hle j; have := hab j; dsimp only [a', b']; omega
  have hgap' : ∀ (j : ℕ) (hj : j + 1 < n),
      b' ⟨j, Nat.lt_of_succ_lt hj⟩ + k ≤ a' ⟨j + 1, hj⟩ := fun j hj ↦ by
    have := hle ⟨j, Nat.lt_of_succ_lt hj⟩; have := hab ⟨j, Nat.lt_of_succ_lt hj⟩
    have := hgap j hj; dsimp only [a', b']; omega
  choose x' hx'_eq using fun j : Fin n ↦ hsurj.iterate (a' j) (x j)
  obtain ⟨y', _, hy'⟩ := hk n hn x' a' b' (Nat.sub_self s₀) ha'b' hgap'
  obtain ⟨y, hy_eq⟩ := hsurj.iterate s₀ y'
  refine ⟨y, fun j i hi1 hi2 ↦ ?_⟩
  have := hle j
  have hstep := hy' j (i - s₀) (by dsimp only [a']; omega) (by dsimp only [b']; omega)
  have hleft : T^[i] y = T^[i - s₀] y' := by
    conv_lhs => rw [show i = (i - s₀) + s₀ by omega, Function.iterate_add_apply, hy_eq]
  have hright : T^[i - s₀] (x' j) = T^[i - a j] (x j) := by
    rw [show i - s₀ = (i - a j) + a' j by dsimp only [a']; omega,
      Function.iterate_add_apply, hx'_eq j]
  rw [hleft, ← hright]; exact lt_of_le_of_lt hstep (half_lt_self hε)

/-- Every surjective map `T : X → X` on a pseudometric space with the periodic specification
property is topologically mixing. -/
theorem HasPeriodicSpecification.isTopologicallyMixing {T : X → X}
    (hspec : HasPeriodicSpecification T) (hsurj : Function.Surjective T) :
    IsTopologicallyMixing T := by
  rw [isTopologicallyMixing_iff]; intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU u hu
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hV v hv
  let ε : ℝ := min (r₁ / 2) (r₂ / 2)
  obtain ⟨k, hk⟩ := hspec ε (lt_min (half_pos hr₁) (half_pos hr₂))
  refine ⟨1 + k, fun n hn ↦ ?_⟩
  obtain ⟨x₁, hx₁⟩ := hsurj.iterate n v
  let x : Fin 2 → X := ![u, x₁]; let a : Fin 2 → ℕ := ![0, n]
  let b : Fin 2 → ℕ := ![1, n + 1]
  have hab : ∀ j : Fin 2, a j < b j := fun j ↦ by fin_cases j <;> simp [a, b]
  have hgap : ∀ (j : ℕ) (hj : j + 1 < 2),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + k ≤ a ⟨j + 1, hj⟩ := fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    simpa [b, a] using hn
  obtain ⟨y, _, hy⟩ := hk 2 (by omega) x a b rfl hab hgap
  have h0 : dist y u ≤ ε := by simpa [x, a, b] using hy 0 0 (by simp [a]) (by simp [b])
  have h1 : dist (T^[n] y) v ≤ ε := by
    simpa [x, a, b, hx₁] using hy 1 n (by simp [a]) (by simp [b])
  exact ⟨T^[n] y,
    ⟨y, hball₁ (lt_of_le_of_lt h0 ((min_le_left _ _).trans_lt (half_lt_self hr₁))), rfl⟩,
    hball₂ (lt_of_le_of_lt h1 ((min_le_right _ _).trans_lt (half_lt_self hr₂)))⟩

end PeriodicSpecificationDefs

/-- Every continuous map `T : X → X` on a compact metric space satisfying the periodic
specification property is surjective. -/
theorem HasPeriodicSpecification.surjective_of_compact {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (hspec : HasPeriodicSpecification T) :
    Function.Surjective T := by
  intro z
  have hz : z ∈ closure (Set.range T) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨k, hk⟩ := hspec (ε / 2) (half_pos hε)
    obtain ⟨y, hy_per, hy_shad⟩ := hk 1 zero_lt_one (fun _ ↦ z) (fun _ ↦ 0) (fun _ ↦ 1)
      rfl (fun _ ↦ zero_lt_one) (fun _ hj ↦ absurd hj (by omega))
    exact ⟨y, ⟨T^[k] y, by
      rw [← Function.iterate_succ_apply' T k y, Nat.succ_eq_add_one, add_comm k 1, hy_per]⟩,
      lt_of_le_of_lt (by
        simpa only [dist_comm z y, Function.iterate_zero_apply] using
          hy_shad 0 0 le_rfl zero_lt_one) (half_lt_self hε)⟩
  rw [(isCompact_range hT).isClosed.closure_eq] at hz; exact hz

/-! ### Periodic-orbit empirical measures -/

section PeriodicOrbitMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The periodic-orbit empirical measure
$\frac{1}{p} \sum_{k=0}^{p-1} \delta_{T^k x}$ supported along the orbit segment of length $p$
starting at $x$. Equal to `0` when $p = 0$. -/
@[expose]
noncomputable def periodicOrbitMeasure (T : X → X) (x : X) (p : ℕ) : Measure X :=
  MeasureTheory.occupationMeasure (fun k ↦ T^[k] x) p

/-- Definitional unfolding of `Dynamics.periodicOrbitMeasure`. -/
lemma periodicOrbitMeasure_def (T : X → X) (x : X) (p : ℕ) :
    periodicOrbitMeasure T x p = MeasureTheory.occupationMeasure (fun k ↦ T^[k] x) p := rfl

/-- At horizon `p = 0`, `Dynamics.periodicOrbitMeasure` is the zero measure. -/
@[simp, grind =]
lemma periodicOrbitMeasure_zero (T : X → X) (x : X) : periodicOrbitMeasure T x 0 = 0 :=
  MeasureTheory.occupationMeasure_zero _

/-- At horizon `p = 1`, `Dynamics.periodicOrbitMeasure` is the Dirac mass at `x`. -/
@[simp, grind =]
lemma periodicOrbitMeasure_one (T : X → X) (x : X) :
    periodicOrbitMeasure T x 1 = Measure.dirac x :=
  MeasureTheory.occupationMeasure_one _

/-- For every `p ≠ 0`, `Dynamics.periodicOrbitMeasure T x p` is a probability measure. -/
lemma isProbabilityMeasure_periodicOrbitMeasure (T : X → X) (x : X) {p : ℕ} (hp : p ≠ 0) :
    IsProbabilityMeasure (periodicOrbitMeasure T x p) :=
  MeasureTheory.isProbabilityMeasure_occupationMeasure _ hp

/-- Typeclass instance witnessing that `Dynamics.periodicOrbitMeasure T x p` is a probability
measure whenever `[NeZero p]`. -/
instance instIsProbabilityMeasurePeriodicOrbitMeasure (T : X → X) (x : X) (p : ℕ) [NeZero p] :
    IsProbabilityMeasure (periodicOrbitMeasure T x p) :=
  isProbabilityMeasure_periodicOrbitMeasure T x (NeZero.ne p)

/-- Bundled `ProbabilityMeasure X` given by the periodic-orbit empirical measure along
`{x, T x, ..., T^[p - 1] x}` for `0 < p`. -/
@[expose]
noncomputable def periodicOrbitProbMeasure (T : X → X) (x : X) (p : ℕ) (hp : 0 < p) :
    ProbabilityMeasure X :=
  ⟨periodicOrbitMeasure T x p, isProbabilityMeasure_periodicOrbitMeasure T x hp.ne'⟩

/-- Definitional unfolding of `Dynamics.periodicOrbitProbMeasure`. -/
lemma periodicOrbitProbMeasure_def (T : X → X) (x : X) (p : ℕ) (hp : 0 < p) :
    periodicOrbitProbMeasure T x p hp =
      ⟨periodicOrbitMeasure T x p, isProbabilityMeasure_periodicOrbitMeasure T x hp.ne'⟩ := rfl

/-- Coercion of `Dynamics.periodicOrbitProbMeasure` to `Measure X`. -/
@[simp, grind =]
lemma coe_periodicOrbitProbMeasure (T : X → X) (x : X) (p : ℕ) (hp : 0 < p) :
    (periodicOrbitProbMeasure T x p hp : Measure X) = periodicOrbitMeasure T x p := rfl

/-- Evaluation of `Dynamics.periodicOrbitProbMeasure` on a set `s : Set X`. -/
@[simp, grind =]
lemma periodicOrbitProbMeasure_apply (T : X → X) (x : X) (p : ℕ) (hp : 0 < p) (s : Set X) :
    periodicOrbitProbMeasure T x p hp s = (periodicOrbitMeasure T x p s).toNNReal := rfl

private lemma measure_map_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure X)
    {T : X → X} (hT : Measurable T) : (∑ i ∈ s, μ i).map T = ∑ i ∈ s, (μ i).map T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.map_add _ _ hT, ih]

/-- If `T` is measurable and `T^[p] x = x`, then `Dynamics.periodicOrbitMeasure T x p` is
`T`-invariant: `(periodicOrbitMeasure T x p).map T = periodicOrbitMeasure T x p`. -/
theorem isInvariant_periodicOrbitMeasure {T : X → X} {x : X} {p : ℕ}
    (hT : Measurable T) (hper : T^[p] x = x) :
    (periodicOrbitMeasure T x p).map T = periodicOrbitMeasure T x p := by
  rcases p with _ | m
  · simp
  · rw [periodicOrbitMeasure_def, MeasureTheory.occupationMeasure_def,
      Measure.map_smul, measure_map_finset_sum _ _ hT]
    · congr 1
      have hdirac : ∀ k : ℕ, (Measure.dirac (T^[k] x)).map T = Measure.dirac (T^[k + 1] x) :=
        fun k ↦ by rw [Measure.map_dirac' hT, Function.iterate_succ_apply']
      simp_rw [hdirac]
      rw [Finset.sum_range_succ, hper, Finset.sum_range_succ', Function.iterate_zero_apply,
        add_comm]
    · exact hT.aemeasurable

/-- If `T` is measurable and `T^[p] x = x`, then `T` is measure-preserving with respect to
`Dynamics.periodicOrbitMeasure T x p`. -/
theorem measurePreserving_periodicOrbitMeasure {T : X → X} {x : X} {p : ℕ}
    (hT : Measurable T) (hper : T^[p] x = x) :
    MeasurePreserving T (periodicOrbitMeasure T x p) (periodicOrbitMeasure T x p) :=
  ⟨hT, isInvariant_periodicOrbitMeasure hT hper⟩

/-- If `T` is measurable and `T^[p] x = x`, then `Dynamics.periodicOrbitMeasure T x p` is ergodic
with respect to `T`. -/
theorem ergodic_periodicOrbitMeasure {T : X → X} {x : X} {p : ℕ}
    (hT : Measurable T) (hper : T^[p] x = x) : Ergodic T (periodicOrbitMeasure T x p) := by
  refine Ergodic.of_preimage_eq (measurePreserving_periodicOrbitMeasure hT hper) ?_
  intro s hs hpre
  have hiter : ∀ k : ℕ, T^[k] x ∈ s ↔ x ∈ s := fun k ↦ Nat.rec Iff.rfl (fun k ih ↦ by
    rw [Function.iterate_succ_apply']
    have hstep : T (T^[k] x) ∈ s ↔ T^[k] x ∈ s := by
      change T^[k] x ∈ T ⁻¹' s ↔ _; rw [hpre]
    exact hstep.trans ih) k
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hx : x ∈ s
  · right; rw [Filter.eventuallyEqSet_univ, mem_ae_iff, periodicOrbitMeasure_def,
      MeasureTheory.occupationMeasure_apply _ _ hs.compl]
    simp [Finset.sum_eq_zero fun k _ ↦
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ((hiter k).mpr hx)) _]
  · left; rw [Filter.eventuallyEqSet_empty, ae_iff, show {a | ¬ a ∉ s} = s by ext; simp,
      periodicOrbitMeasure_def, MeasureTheory.occupationMeasure_apply _ _ hs]
    simp [Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (mt (hiter k).mp hx) _]

end PeriodicOrbitMeasure

/-! ### Sigmund's density theorem -/

section SigmundDensity

private noncomputable def toWeak {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : ProbabilityMeasure X) :
    WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun f : C(X, ℝ) ↦ ∫ x, f x ∂(ν : Measure X)
      map_add' := fun f g ↦ integral_add
        ((BoundedContinuousFunction.mkOfCompact f).integrable (ν : Measure X))
        ((BoundedContinuousFunction.mkOfCompact g).integrable (ν : Measure X))
      map_smul' := fun c f ↦ integral_const_mul c fun x ↦ f x } 1 fun f ↦
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono ((BoundedContinuousFunction.mkOfCompact f).integrable _).norm
        (integrable_const _) (fun x ↦ ContinuousMap.norm_coe_le_norm f x)).trans (by simp)

private lemma toWeak_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : ProbabilityMeasure X) (f : C(X, ℝ)) :
    toWeak ν f = ∫ x, f x ∂(ν : Measure X) := by simp [toWeak, StrongDual.toWeakDual_apply]

private lemma toWeak_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] : Continuous (toWeak (X := X)) :=
  WeakBilin.continuous_of_continuous_eval _ fun f ↦
    (ProbabilityMeasure.continuous_integral_continuousMap (X := X) f).congr
      fun ν ↦ (toWeak_apply ν f).symm

private lemma toWeak_injective {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] : Function.Injective (toWeak (X := X)) := fun _ _ h ↦
  ProbabilityMeasure.eq_of_forall_integral_eq fun f ↦ by
    have hf := congrArg (fun φ : WeakDual ℝ C(X, ℝ) ↦ φ f.toContinuousMap) h
    rwa [toWeak_apply, toWeak_apply] at hf

private lemma toWeak_isClosedEmbedding {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] : Topology.IsClosedEmbedding (toWeak (X := X)) :=
  toWeak_continuous.isClosedEmbedding toWeak_injective

private lemma integral_convex_combination {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν₁ ν₂ : ProbabilityMeasure X}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let m := ENNReal.ofReal a • (ν₁ : Measure X) + ENNReal.ofReal b • (ν₂ : Measure X)
    IsProbabilityMeasure m ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂m =
      a * ∫ x, f x ∂(ν₁ : Measure X) + b * ∫ x, f x ∂(ν₂ : Measure X) := by
  intro m
  refine ⟨⟨by simp [m, ← ENNReal.ofReal_add ha hb, hab]⟩, fun f ↦ ?_⟩
  have h1 : Integrable (fun x ↦ f x) (ENNReal.ofReal a • (ν₁ : Measure X)) :=
    ((BoundedContinuousFunction.mkOfCompact f).integrable _).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x ↦ f x) (ENNReal.ofReal b • (ν₂ : Measure X)) :=
    ((BoundedContinuousFunction.mkOfCompact f).integrable _).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

private lemma isClosed_invariantProbMeasures {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) :
    IsClosed {ν : ProbabilityMeasure X | (ν : Measure X).map T = ν} := by
  have heq : {ν : ProbabilityMeasure X | (ν : Measure X).map T = ν} = ⋂ f : C(X, ℝ),
      {ν : ProbabilityMeasure X |
        ∫ x, f (T x) ∂(ν : Measure X) = ∫ x, f x ∂(ν : Measure X)} := by
    ext ν; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h f ↦ ?_, fun h ↦ ?_⟩
    · conv_rhs => rw [← h]
      rw [integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    · have hp := (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).mpr
        (inferInstance : IsProbabilityMeasure (ν : Measure X))
      exact congrArg (fun η : ProbabilityMeasure X ↦ (η : Measure X))
        (ProbabilityMeasure.eq_of_forall_integral_eq
          (ν₁ := ⟨(ν : Measure X).map T, hp⟩) (ν₂ := ν) fun g ↦ by
            change ∫ x, g x ∂((ν : Measure X).map T) = ∫ x, g x ∂(ν : Measure X)
            rw [integral_map hT.measurable.aemeasurable g.continuous.aestronglyMeasurable]
            exact h g.toContinuousMap)
  rw [heq]; exact isClosed_iInter fun f ↦ isClosed_eq
    (ProbabilityMeasure.continuous_integral_continuousMap (f.comp ⟨T, hT⟩))
    (ProbabilityMeasure.continuous_integral_continuousMap f)

private lemma convex_image_invariantProbMeasures {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {T : X → X} (hTm : Measurable T) :
    Convex ℝ (toWeak '' {ν : ProbabilityMeasure X | (ν : Measure X).map T = ν}) := by
  rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
  obtain ⟨hmp, hmi⟩ := integral_convex_combination (ν₁ := ν₁) (ν₂ := ν₂) ha hb hab
  let m := ENNReal.ofReal a • (ν₁ : Measure X) + ENNReal.ofReal b • (ν₂ : Measure X)
  refine ⟨⟨m, hmp⟩, ?_, DFunLike.ext _ _ fun f ↦ ?_⟩
  · change m.map T = m
    rw [Measure.map_add _ _ hTm, Measure.map_smul, Measure.map_smul, hν₁, hν₂] <;>
      exact hTm.aemeasurable
  · change toWeak ⟨m, hmp⟩ f = a * toWeak ν₁ f + b * toWeak ν₂ f
    simp only [toWeak_apply]; exact hmi f

private lemma ergodic_of_mem_extremePoints_image {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {w : WeakDual ℝ C(X, ℝ)}
    (hw : w ∈
      (toWeak '' {ν : ProbabilityMeasure X | (ν : Measure X).map T = ν}).extremePoints ℝ) :
    ∃ ν : ProbabilityMeasure X, (ν : Measure X).map T = ν ∧ Ergodic T (ν : Measure X) ∧
      toWeak ν = w := by
  obtain ⟨ν, hν, rfl⟩ := extremePoints_subset hw
  refine ⟨ν, hν, Ergodic.of_mem_extremePoints
    ⟨⟨⟨hT.measurable, hν⟩, inferInstance⟩, ?_⟩, rfl⟩
  rintro m₁ hm₁ m₂ hm₂ ⟨a, b, ha, hb, hab, hcomb⟩
  have ha_lt : a ≠ ⊤ := fun htop ↦ absurd (by simpa [htop] using hab.symm) ENNReal.one_ne_top
  have hb_lt : b ≠ ⊤ := fun htop ↦ absurd (by simpa [htop] using hab.symm) ENNReal.one_ne_top
  have ha_r : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_lt
  have hb_r : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hb_lt
  have hab_r : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha_lt hb_lt, hab, ENNReal.toReal_one]
  let ν₁ : ProbabilityMeasure X := ⟨m₁, hm₁.2⟩
  let ν₂ : ProbabilityMeasure X := ⟨m₂, hm₂.2⟩
  obtain ⟨_, hmi⟩ := integral_convex_combination
    (ν₁ := ν₁) (ν₂ := ν₂) ha_r.le hb_r.le hab_r
  have hcomb_real : ENNReal.ofReal a.toReal • (ν₁ : Measure X) +
      ENNReal.ofReal b.toReal • (ν₂ : Measure X) = (ν : Measure X) := by
    have hcomb' : a • (ν₁ : Measure X) + b • (ν₂ : Measure X) = (ν : Measure X) := hcomb
    simpa only [ENNReal.ofReal_toReal ha_lt, ENNReal.ofReal_toReal hb_lt] using hcomb'
  have hseg : toWeak ν ∈ openSegment ℝ (toWeak ν₁) (toWeak ν₂) := by
    refine ⟨a.toReal, b.toReal, ha_r, hb_r, hab_r, DFunLike.ext _ _ fun f ↦ ?_⟩
    change a.toReal * toWeak ν₁ f + b.toReal * toWeak ν₂ f = toWeak ν f
    simp only [toWeak_apply]; exact (hmi f).symm.trans (congrArg (∫ x, f x ∂·) hcomb_real)
  exact congrArg (fun η : ProbabilityMeasure X ↦ (η : Measure X))
    (toWeak_injective (hw.2 ⟨ν₁, hm₁.1.map_eq, rfl⟩ ⟨ν₂, hm₂.1.map_eq, rfl⟩ hseg))

private lemma exists_finset_nhds_of_mem_nhds_prob {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : ProbabilityMeasure X}
    {U : Set (ProbabilityMeasure X)} (hU : U ∈ 𝓝 μ) :
    ∃ (I : Finset C(X, ℝ)) (δ : ℝ), 0 < δ ∧ ∀ η : ProbabilityMeasure X,
      (∀ f ∈ I, |∫ x, f x ∂(η : Measure X) - ∫ x, f x ∂(μ : Measure X)| < δ) →
      η ∈ U := by
  have hcomap : U ∈ Filter.comap (toWeak (X := X)) (𝓝 (toWeak μ)) := by
    rwa [← toWeak_isClosedEmbedding.isEmbedding.nhds_eq_comap]
  obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp hcomap
  change W ∈ @nhds (WeakDual ℝ C(X, ℝ)) (TopologicalSpace.induced
    (fun (φ : WeakDual ℝ C(X, ℝ)) (f : C(X, ℝ)) ↦ φ f) Pi.topologicalSpace) (toWeak μ)
    at hW
  rw [nhds_induced, Filter.mem_comap] at hW
  obtain ⟨V, hV, hVW⟩ := hW
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hIfin, t, ht, htV⟩ := hV
  choose r hr_pos hr_sub using fun f : C(X, ℝ) ↦ Metric.mem_nhds_iff.mp (ht f)
  let I' : Finset C(X, ℝ) := hIfin.toFinset
  by_cases hI : I'.Nonempty
  · refine ⟨I', I'.inf' hI r, (Finset.lt_inf'_iff hI).mpr fun f _ ↦ hr_pos f,
      fun η hη ↦ hWU (hVW (htV fun f hf ↦ hr_sub f ?_))⟩
    have hf' : f ∈ I' := hIfin.mem_toFinset.mpr hf
    rw [Metric.mem_ball, Real.dist_eq]
    simpa only [toWeak_apply] using lt_of_lt_of_le (hη f hf') (Finset.inf'_le r hf')
  · exact ⟨∅, 1, zero_lt_one, fun η _ ↦ hWU (hVW (htV fun f hf ↦
      False.elim (hI ⟨f, hIfin.mem_toFinset.mpr hf⟩)))⟩

private lemma exists_uniform_average_approx {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {ψ : E} (hψ : ψ ∈ convexHull ℝ P) (I : Finset (E →ₗ[ℝ] ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 0 < M) (v : Fin M → E), (∀ j : Fin M, v j ∈ P) ∧
      ∀ f ∈ I, |((M : ℝ)⁻¹ * ∑ j : Fin M, f (v j)) - f ψ| < ε := by
  rw [mem_convexHull_iff_exists_fintype] at hψ
  obtain ⟨ι, hι_fin, w, z, hw0, hw1, hz, hsum⟩ := hψ
  let _ : Fintype ι := hι_fin
  have hk_pos : 0 < Fintype.card ι := Nat.pos_of_ne_zero fun h0 ↦ by
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp [Finset.sum_eq_zero (fun i _ ↦ isEmptyElim i)] at hw1
  let k : ℕ := Fintype.card ι; let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let w' : Fin k → ℝ := fun i ↦ w (e i); let z' : Fin k → E := fun i ↦ z (e i)
  have hw'0 : ∀ i, 0 ≤ w' i := fun i ↦ hw0 (e i)
  have hw'1 : ∑ i : Fin k, w' i = 1 := (Equiv.sum_comp e w).trans hw1
  have hz' : ∀ i, z' i ∈ P := fun i ↦ hz (e i)
  have hsum' : ∑ i : Fin k, w' i • z' i = ψ :=
    (Equiv.sum_comp e (fun i ↦ w i • z i)).trans hsum
  let rowSum : Fin k → ℝ := fun i ↦ ∑ f ∈ I, |f (z' i)|
  have hrow_nn : ∀ i : Fin k, 0 ≤ rowSum i :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let B : ℝ := 1 + ∑ i : Fin k, rowSum i
  have hB_pos : 0 < B := by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hrow_nn i]
  have hB_ge : ∀ i, ∀ f ∈ I, |f (z' i)| ≤ B := fun i f hf ↦ by
    have h1 := Finset.single_le_sum (fun g _ ↦ abs_nonneg (g (z' i))) hf
    have h2 := Finset.single_le_sum (fun j _ ↦ hrow_nn j) (Finset.mem_univ i)
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (k : ℝ) * B / ε)
  let N : ℕ := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_gt : 2 * (k : ℝ) * B / ε < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left N₀ 1))
  let i₀ : Fin k := ⟨0, hk_pos⟩
  let q : Fin k → ℕ := fun i ↦
    if i = i₀ then N - ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * w' j)
    else Nat.floor ((N : ℝ) * w' i)
  have hq_le : ∑ j ∈ Finset.univ.erase i₀, Nat.floor ((N : ℝ) * w' j) ≤ N := by
    rw [← @Nat.cast_le ℝ, Nat.cast_sum]
    calc ∑ j ∈ Finset.univ.erase i₀, (Nat.floor ((N : ℝ) * w' j) : ℝ)
        ≤ ∑ j ∈ Finset.univ.erase i₀, (N : ℝ) * w' j :=
          Finset.sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg hN_r.le (hw'0 j))
      _ ≤ ∑ j : Fin k, (N : ℝ) * w' j := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun j _ _ ↦ mul_nonneg hN_r.le (hw'0 j)
      _ = (N : ℝ) := by rw [← Finset.mul_sum, hw'1, mul_one]
  have hq_sum : ∑ i : Fin k, q i = N := by
    rw [← Finset.add_sum_erase Finset.univ q (Finset.mem_univ i₀)]; dsimp only [q]
    rw [ite_eq_left rfl, Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj),
      Nat.sub_add_cancel hq_le]
  have hdne : ∀ i : Fin k, i ≠ i₀ → |((q i : ℝ) / N) - w' i| ≤ 1 / N := fun i hi ↦ by
    have hmul : |(q i : ℝ) - (N : ℝ) * w' i| ≤ 1 := by
      dsimp only [q]; rw [ite_eq_right hi]
      exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one ((N : ℝ) * w' i)],
        by linarith [Nat.floor_le (mul_nonneg hN_r.le (hw'0 i))]⟩
    rw [show ((q i : ℝ) / N) - w' i = ((q i : ℝ) - (N : ℝ) * w' i) / N by
      field_simp [hN_r.ne'], abs_div, abs_of_pos hN_r]
    exact div_le_div_of_nonneg_right hmul hN_r.le
  have hrest_le :
      ∑ i ∈ Finset.univ.erase i₀, |((q i : ℝ) / N) - w' i| ≤ ((k : ℝ) - 1) / N :=
    (Finset.sum_le_sum fun i hi ↦ hdne i (Finset.ne_of_mem_erase hi)).trans_eq
      (by simp [Finset.card_erase_of_mem, Nat.cast_sub hk_pos, k]; ring)
  have hdiff_zero : |((q i₀ : ℝ) / N) - w' i₀| ≤ ((k : ℝ) - 1) / N := by
    have hq_sum_real : ∑ i : Fin k, ((q i : ℝ) / N) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, hq_sum, div_self hN_r.ne']
    have hsum_diff : ((q i₀ : ℝ) / N) - w' i₀ =
        ∑ i ∈ Finset.univ.erase i₀, (w' i - (q i : ℝ) / N) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (q i : ℝ) / N) (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ w' (Finset.mem_univ i₀)
      rw [hq_sum_real] at h1; rw [hw'1] at h2; rw [Finset.sum_sub_distrib]; linarith
    rw [hsum_diff]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _)).trans hrest_le
  have hdiff_total : ∑ i : Fin k, |((q i : ℝ) / N) - w' i| ≤ 2 * (k : ℝ) / N := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ |((q i : ℝ) / N) - w' i|)
      (Finset.mem_univ i₀)]
    exact (add_le_add hdiff_zero hrest_le).trans
      (by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hN_r.le)
  let eN : Fin N ≃ Σ i : Fin k, Fin (q i) := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sigma]; simpa only [Fintype.card_fin] using hq_sum)).symm
  refine ⟨N, hN_pos, fun m ↦ z' (eN m).1, fun m ↦ hz' (eN m).1, fun f hf ↦ ?_⟩
  have hsum_v : ∑ m : Fin N, f (z' (eN m).1) = ∑ i : Fin k, (q i : ℝ) * f (z' i) :=
    (Equiv.sum_comp eN (fun p ↦ f (z' p.1))).trans <| (Fintype.sum_sigma _).trans <|
      Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
  have hfψ : f ψ = ∑ i : Fin k, w' i * f (z' i) := by
    rw [← hsum', map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
  calc |((N : ℝ)⁻¹ * ∑ m : Fin N, f (z' (eN m).1)) - f ψ|
      = |∑ i : Fin k, (((q i : ℝ) / N) - w' i) * f (z' i)| := by
        rw [hsum_v, hfψ, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i : Fin k, |((q i : ℝ) / N) - w' i| * B := ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)).trans
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hB_ge i f hf) (abs_nonneg _))
    _ ≤ (2 * (k : ℝ) / N) * B := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hdiff_total hB_pos.le
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hN_r]; nlinarith [(div_lt_iff₀ hε).mp hN_gt]

private lemma exists_uniform_delta_finset {X : Type*} [MetricSpace X] [CompactSpace X]
    (I : Finset C(X, ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ f ∈ I, ∀ ⦃u v : X⦄, dist u v ≤ ε → |f u - f v| ≤ η := by
  classical
  have huc : ∀ f : C(X, ℝ), ∃ r > 0, ∀ ⦃u v : X⦄, dist u v < r → |f u - f v| < η :=
    fun f ↦ by
      obtain ⟨r, hr, hsub⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous f.continuous) η hη
      exact ⟨r, hr, fun _ _ h ↦ by simpa only [Real.dist_eq] using hsub h⟩
  choose r hr_pos hr_bound using huc
  by_cases hI : I.Nonempty
  · have hpos : 0 < I.inf' hI r := (Finset.lt_inf'_iff hI).mpr fun f _ ↦ hr_pos f
    exact ⟨(I.inf' hI r) / 2, half_pos hpos, fun f hf _ _ huv ↦ (hr_bound f (lt_of_le_of_lt huv
      (lt_of_lt_of_le (half_lt_self hpos) (Finset.inf'_le r hf)))).le⟩
  · exact ⟨1, zero_lt_one, fun f hf ↦ False.elim (hI ⟨f, hf⟩)⟩

private lemma exists_large_block_length {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {M : ℕ} {T : X → X} (x : Fin M → X)
    (η : Fin M → ProbabilityMeasure X)
    (hconv : ∀ (j : Fin M) (g : X →ᵇ ℝ),
      Tendsto (fun L ↦ ∫ z, g z ∂(occupationMeasure (fun t ↦ T^[t] (x j)) L))
        atTop (𝓝 (∫ z, g z ∂(η j : Measure X))))
    (I : Finset C(X, ℝ)) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (B : ℝ) :
    ∃ L : ℕ, 0 < L ∧ 2 * B * (k : ℝ) / ((L : ℝ) + (k : ℝ)) < δ / 8 ∧
      ∀ (j : Fin M), ∀ f ∈ I,
        |((L : ℝ)⁻¹ * ∑ t ∈ Finset.range L, f (T^[t] (x j))) -
          ∫ z, f z ∂(η j : Measure X)| < δ / 8 := by
  classical
  let S : Finset (Fin M × C(X, ℝ)) := (Finset.univ : Finset (Fin M)) ×ˢ I
  have htend : ∀ p ∈ S, ∃ N₀ : ℕ, ∀ L ≥ N₀,
      |((L : ℝ)⁻¹ * ∑ t ∈ Finset.range L, p.2 (T^[t] (x p.1))) -
        ∫ z, p.2 z ∂(η p.1 : Measure X)| < δ / 8 := fun p _ ↦ by
    have hlim' : Tendsto
        (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ t ∈ Finset.range L, p.2 (T^[t] (x p.1)))
        atTop (𝓝 (∫ z, p.2 z ∂(η p.1 : Measure X))) :=
      (hconv p.1 (BoundedContinuousFunction.mkOfCompact p.2)).congr fun L ↦ by
        rw [integral_occupationMeasure_of_stronglyMeasurable _ L
          (BoundedContinuousFunction.mkOfCompact p.2).continuous.stronglyMeasurable, smul_eq_mul]
        rfl
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim' (δ / 8) (by positivity)
    exact ⟨N₀, fun L hL ↦ by simpa only [Real.dist_eq] using hN₀ L hL⟩
  choose N_fn hN_fn using htend
  let N₁ : ℕ := S.sup fun p ↦ if hp : p ∈ S then N_fn p hp else 0
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (16 * B * (k : ℝ) / δ)
  let L : ℕ := max (max N₁ N₂) 1
  refine ⟨L, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_, fun j f hf ↦ ?_⟩
  · have hmul : 16 * B * (k : ℝ) < (L : ℝ) * δ := (div_lt_iff₀ hδ).mp
      (lt_of_lt_of_le hN₂ (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (le_max_left _ 1))))
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < L + k) (by norm_num : (0 : ℝ) < 8)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have hp : (j, f) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_univ j, hf⟩
    have hle : N_fn (j, f) hp ≤ N₁ := by
      simpa only [dite_eq_left hp] using
        Finset.le_sup (f := fun p ↦ if hp : p ∈ S then N_fn p hp else 0) hp
    exact hN_fn (j, f) hp L (hle.trans ((le_max_left N₁ N₂).trans (le_max_left _ 1)))

private lemma sum_range_mul_blocks (g : ℕ → ℝ) (M q : ℕ) :
    ∑ j : Fin M, ∑ r ∈ Finset.range q, g (j.1 * q + r) =
      ∑ s ∈ Finset.range (M * q), g s := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ r ∈ Finset.range q, g (j * q + r))]
  induction M with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

private lemma periodicOrbitMeasure_error_bound {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X}
    {M L k : ℕ} (hM : 0 < M) (hL : 0 < L) {y : X} {x : Fin M → X}
    {f : C(X, ℝ)} {δ B : ℝ} (hB : ∀ z : X, |f z| ≤ B)
    (hshad : ∀ (j : Fin M) (t : ℕ), t < L →
      |f (T^[j.1 * (L + k) + t] y) - f (T^[t] (x j))| ≤ δ / 8)
    (hgap_bound : 2 * B * (k : ℝ) / ((L : ℝ) + (k : ℝ)) < δ / 8) :
    |∫ z, f z ∂(periodicOrbitMeasure T y (M * (L + k))) - (M : ℝ)⁻¹ * ∑ j : Fin M,
      ((L : ℝ)⁻¹ * ∑ t ∈ Finset.range L, f (T^[t] (x j)))| < δ / 4 := by
  let p : ℕ := M * (L + k)
  have hp_r : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.mul_pos hM (Nat.add_pos_left hL k))
  have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hL_r : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hLk_r : (0 : ℝ) < (L : ℝ) + (k : ℝ) := by positivity
  have hp_cast : (p : ℝ) = (M : ℝ) * ((L : ℝ) + (k : ℝ)) := by dsimp [p]; push_cast; rfl
  have hML_le_p : (M : ℝ) * (L : ℝ) ≤ (p : ℝ) := hp_cast ▸
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg k)) hM_r.le
  rw [periodicOrbitMeasure_def,
    integral_occupationMeasure_of_stronglyMeasurable _ p f.continuous.stronglyMeasurable,
    smul_eq_mul]
  let A_main : ℝ := ∑ j : Fin M, ∑ t ∈ Finset.range L, f (T^[j.1 * (L + k) + t] y)
  let A_gap : ℝ := ∑ j : Fin M, ∑ t ∈ Finset.Ico L (L + k), f (T^[j.1 * (L + k) + t] y)
  let A_exact : ℝ := ∑ j : Fin M, ∑ t ∈ Finset.range L, f (T^[t] (x j))
  have hsplit : ∑ s ∈ Finset.range p, f (T^[s] y) = A_main + A_gap := by
    rw [← sum_range_mul_blocks (fun s ↦ f (T^[s] y)) M (L + k)]
    dsimp only [A_main, A_gap]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_range_add_sum_Ico
      (fun r ↦ f (T^[j.1 * (L + k) + r] y)) (Nat.le_add_right L k)).symm
  have hexact :
      (M : ℝ)⁻¹ * ∑ j : Fin M, ((L : ℝ)⁻¹ * ∑ t ∈ Finset.range L, f (T^[t] (x j))) =
      ((M : ℝ) * (L : ℝ))⁻¹ * A_exact := by rw [← Finset.mul_sum, ← mul_assoc, mul_inv]
  have h1 : |(p : ℝ)⁻¹ * A_main - (p : ℝ)⁻¹ * A_exact| ≤ δ / 8 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp_r.le)]
    have hdiff : |A_main - A_exact| ≤ (M : ℝ) * (L : ℝ) * (δ / 8) := by
      dsimp only [A_main, A_exact]; rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ (L : ℝ) * (δ / 8)) fun j _ ↦ ?_).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])
      rw [← Finset.sum_sub_distrib]
      exact ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun t ht ↦ hshad j t (Finset.mem_range.mp ht))).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hδ_nn : 0 ≤ δ / 8 := by
      have := le_trans (abs_nonneg _) (hB y)
      linarith [show (0 : ℝ) ≤ 2 * B * (k : ℝ) / ((L : ℝ) + (k : ℝ)) by positivity]
    exact (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hp_r.le)).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hML_le_p hδ_nn)
        (inv_nonneg.mpr hp_r.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hp_r.ne', one_mul])
  have hAe : |A_exact| ≤ (M : ℝ) * (L : ℝ) * B := ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ hB _))).trans_eq (by simp [nsmul_eq_mul, mul_assoc])
  have hAg : |A_gap| ≤ (M : ℝ) * (k : ℝ) * B := ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ hB _))).trans_eq (by simp [nsmul_eq_mul, mul_assoc])
  have h2 : |(p : ℝ)⁻¹ * A_exact - ((M : ℝ) * (L : ℝ))⁻¹ * A_exact| ≤
      B * (k : ℝ) / ((L : ℝ) + (k : ℝ)) := by
    have hinv_diff : |(p : ℝ)⁻¹ - ((M : ℝ) * (L : ℝ))⁻¹| =
        (k : ℝ) / ((M : ℝ) * (L : ℝ) * ((L : ℝ) + (k : ℝ))) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        ((inv_le_inv₀ hp_r (mul_pos hM_r hL_r)).mpr hML_le_p)), hp_cast]
      field_simp [hM_r.ne', hL_r.ne', hLk_r.ne']; ring
    rw [← sub_mul, abs_mul, hinv_diff]
    exact (mul_le_mul_of_nonneg_left hAe (by positivity)).trans_eq
      (by field_simp [hM_r.ne', hL_r.ne', hLk_r.ne'])
  have h3 : |(p : ℝ)⁻¹ * A_gap| ≤ B * (k : ℝ) / ((L : ℝ) + (k : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hp_r.le)]
    exact (mul_le_mul_of_nonneg_left hAg (inv_nonneg.mpr hp_r.le)).trans_eq
      (by rw [hp_cast]; field_simp [hM_r.ne', hLk_r.ne'])
  have h13 : |(p : ℝ)⁻¹ * (A_main + A_gap) - (p : ℝ)⁻¹ * A_exact| ≤
      |(p : ℝ)⁻¹ * A_main - (p : ℝ)⁻¹ * A_exact| + |(p : ℝ)⁻¹ * A_gap| := by
    simpa only [mul_add, add_sub_right_comm] using
      abs_add_le ((p : ℝ)⁻¹ * A_main - (p : ℝ)⁻¹ * A_exact) ((p : ℝ)⁻¹ * A_gap)
  have htri := (abs_sub_le ((p : ℝ)⁻¹ * (A_main + A_gap)) ((p : ℝ)⁻¹ * A_exact)
    (((M : ℝ) * (L : ℝ))⁻¹ * A_exact)).trans (add_le_add h13 le_rfl)
  rw [hsplit, hexact]; linarith [show
    B * (k : ℝ) / ((L : ℝ) + (k : ℝ)) + B * (k : ℝ) / ((L : ℝ) + (k : ℝ)) =
      2 * B * (k : ℝ) / ((L : ℝ) + (k : ℝ)) by ring]

/-- **Sigmund's density theorem (periodic-orbit measures)**: for a continuous map `T : X → X` on
a compact Borel metric space satisfying the periodic specification property, every
`T`-invariant Borel probability measure lies in the weak closure of the periodic-orbit probability
measures. -/
theorem HasPeriodicSpecification.dense_periodicOrbit_measures {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (hspec : HasPeriodicSpecification T)
    {μ : ProbabilityMeasure X} (hμ : (μ : Measure X).map T = μ)
    {U : Set (ProbabilityMeasure X)} (hU : U ∈ 𝓝 μ) : ∃ (y : X) (p : ℕ) (hp : 0 < p),
      T^[p] y = y ∧ periodicOrbitProbMeasure T y p hp ∈ U := by
  have hsurj : Function.Surjective T := hspec.surjective_of_compact hT
  obtain ⟨I, δ, hδ, hI_mem⟩ := exists_finset_nhds_of_mem_nhds_prob hU
  let S : Set (WeakDual ℝ C(X, ℝ)) :=
    toWeak '' {ν : ProbabilityMeasure X | (ν : Measure X).map T = ν}
  have hkm : closure (convexHull ℝ (S.extremePoints ℝ)) = S := closure_convexHull_extremePoints
    ((isClosed_invariantProbMeasures hT).isCompact.image toWeak_continuous)
    (convex_image_invariantProbMeasures hT.measurable)
  have hμS : toWeak μ ∈ S := ⟨μ, hμ, rfl⟩
  rw [← hkm] at hμS
  let W₀ : Set (WeakDual ℝ C(X, ℝ)) :=
    ⋂ f ∈ I, {φ : WeakDual ℝ C(X, ℝ) | |φ f - toWeak μ f| < δ / 4}
  have hW₀_open : IsOpen W₀ := isOpen_biInter_finset fun f _ ↦
    isOpen_lt ((WeakBilin.eval_continuous _ f).sub continuous_const).abs continuous_const
  have hW₀_mem : toWeak μ ∈ W₀ := Set.mem_iInter₂.mpr fun _ _ ↦ by
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero]; positivity
  obtain ⟨ψ, hψ_W₀, hψ_conv⟩ := mem_closure_iff.mp hμS W₀ hW₀_open hW₀_mem
  have hψ_bound : ∀ f ∈ I, |ψ f - toWeak μ f| < δ / 4 :=
    fun f hf ↦ by simpa only [Set.mem_ofPred_eq] using Set.mem_iInter₂.mp hψ_W₀ f hf
  let evalLin : C(X, ℝ) → (WeakDual ℝ C(X, ℝ)) →ₗ[ℝ] ℝ := fun f ↦
    { toFun := fun φ ↦ φ f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  classical
  obtain ⟨M, hM, w, hw_ext, hw_approx⟩ :=
    exists_uniform_average_approx hψ_conv (I.image evalLin) (by positivity : 0 < δ / 4)
  choose η _ hη_erg hη_eq using fun j ↦ ergodic_of_mem_extremePoints_image hT (hw_ext j)
  have havg_bound : ∀ f ∈ I,
      |((M : ℝ)⁻¹ * ∑ j : Fin M, ∫ z, f z ∂(η j : Measure X)) -
        ∫ z, f z ∂(μ : Measure X)| < δ / 2 := fun f hf ↦ by
    have h1 := hw_approx (evalLin f) (Finset.mem_image_of_mem evalLin hf)
    rw [show ((M : ℝ)⁻¹ * ∑ j : Fin M, evalLin f (w j)) =
        (M : ℝ)⁻¹ * ∑ j : Fin M, ∫ z, f z ∂(η j : Measure X) from
      congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ by
        change w j f = _; rw [← hη_eq j, toWeak_apply])] at h1
    have h2 := hψ_bound f hf; rw [toWeak_apply] at h2
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (by ring))
  have hx_exists : ∀ j : Fin M, ∃ x : X, ∀ g : X →ᵇ ℝ,
      Tendsto (fun L ↦ ∫ z, g z ∂(occupationMeasure (fun t ↦ T^[t] x) L))
        atTop (𝓝 (∫ z, g z ∂(η j : Measure X))) := fun j ↦
    let ⟨x, _, hx⟩ := (ae_tendsto_occupationMeasure_map_of_ergodic (hη_erg j)
      (K := Set.univ) isCompact_univ measurable_id
      (Eventually.of_forall fun _ ↦ Set.mem_univ _)).exists
    ⟨x, fun g ↦ by simpa [Measure.map_id] using hx g⟩
  choose x hconv using hx_exists
  obtain ⟨ε₁, hε₁, huc⟩ := exists_uniform_delta_finset I (by positivity : 0 < δ / 8)
  obtain ⟨k, hk⟩ := hspec ε₁ hε₁
  let B : ℝ := 1 + ∑ f ∈ I, ‖f‖
  have hB : ∀ f ∈ I, ∀ z : X, |f z| ≤ B := fun f hf z ↦ by
    have hf1 : |f z| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f z
    linarith [Finset.single_le_sum (fun g _ ↦ norm_nonneg g) hf]
  obtain ⟨L, hL, hgap_bound, hL_conv⟩ := exists_large_block_length x η hconv I hδ k B
  let a : Fin M → ℕ := fun j ↦ j.1 * (L + k)
  let b : Fin M → ℕ := fun j ↦ j.1 * (L + k) + L
  have hab : ∀ j : Fin M, a j < b j := fun j ↦ by dsimp only [a, b]; omega
  have hgap : ∀ (j : ℕ) (hj : j + 1 < M),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + k ≤ a ⟨j + 1, hj⟩ :=
    fun j hj ↦ by dsimp only [a, b]; rw [Nat.add_mul, one_mul]; omega
  choose x' hx'_eq using fun j : Fin M ↦ hsurj.iterate (a j) (x j)
  obtain ⟨y, hy_per, hy_shad⟩ := hk M hM x' a b (by simp [a]) hab hgap
  rw [show b ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ + k = M * (L + k) by
    dsimp only [b]; rw [add_assoc, ← Nat.add_one_mul]; congr 1; omega] at hy_per
  refine ⟨y, M * (L + k), Nat.mul_pos hM (Nat.add_pos_left hL k), hy_per, ?_⟩
  refine hI_mem _ fun f hf ↦ ?_
  have hshad : ∀ (j : Fin M) (t : ℕ), t < L →
      |f (T^[j.1 * (L + k) + t] y) - f (T^[t] (x j))| ≤ δ / 8 := fun j t ht ↦ by
    have hstep := hy_shad j (a j + t) (Nat.le_add_right _ _) (by dsimp only [a, b]; omega)
    rw [show T^[a j + t] (x' j) = T^[t] (x j) by
      rw [add_comm, Function.iterate_add_apply, hx'_eq j]] at hstep
    exact huc f hf hstep
  have hper_err := periodicOrbitMeasure_error_bound hM hL (hB f hf) hshad hgap_bound
  have hL_err : |((M : ℝ)⁻¹ * ∑ j : Fin M,
        ((L : ℝ)⁻¹ * ∑ t ∈ Finset.range L, f (T^[t] (x j)))) -
      ((M : ℝ)⁻¹ * ∑ j : Fin M, ∫ z, f z ∂(η j : Measure X))| < δ / 8 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))]
    have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hM_r.le)).trans_lt <| (mul_lt_mul_of_pos_left
        (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hL_conv j f hf)
        (inv_pos.mpr hM_r)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hM_r.ne'])
  change |∫ z, f z ∂(periodicOrbitMeasure T y (M * (L + k))) -
    ∫ z, f z ∂(μ : Measure X)| < δ
  calc |∫ z, f z ∂(periodicOrbitMeasure T y (M * (L + k))) - ∫ z, f z ∂(μ : Measure X)|
      < δ / 4 + δ / 8 + δ / 2 :=
        (abs_sub_le _ ((M : ℝ)⁻¹ * ∑ j : Fin M, ∫ z, f z ∂(η j : Measure X)) _).trans_lt
          (add_lt_add ((abs_sub_le _ ((M : ℝ)⁻¹ * ∑ j : Fin M, ((L : ℝ)⁻¹ *
            ∑ t ∈ Finset.range L, f (T^[t] (x j)))) _).trans_lt
            (add_lt_add hper_err hL_err)) (havg_bound f hf))
    _ < δ := by linarith

/-- Inclusion form of Sigmund's density theorem: every `T`-invariant Borel probability measure
belongs to the weak closure of the set of periodic-orbit probability measures. -/
theorem HasPeriodicSpecification.invariant_subset_closure_periodicOrbit_measures {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (hspec : HasPeriodicSpecification T) :
    {μ : ProbabilityMeasure X | (μ : Measure X).map T = μ} ⊆
      closure {ν : ProbabilityMeasure X | ∃ (y : X) (p : ℕ) (hp : 0 < p),
        T^[p] y = y ∧ ν = periodicOrbitProbMeasure T y p hp} :=
  fun _ hμ ↦ mem_closure_iff_nhds.mpr fun _ hU ↦
    let ⟨y, p, hp, hper, hmem⟩ := hspec.dense_periodicOrbit_measures hT hμ hU
    ⟨periodicOrbitProbMeasure T y p hp, hmem, y, p, hp, hper, rfl⟩

/-- **Sigmund's density theorem (ergodic measures)**: for a continuous map `T : X → X` on a
compact Borel metric space satisfying the periodic specification property, every
neighborhood of a `T`-invariant Borel probability measure contains an ergodic `T`-invariant Borel
probability measure. -/
theorem HasPeriodicSpecification.dense_ergodic_measures {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (hspec : HasPeriodicSpecification T)
    {μ : ProbabilityMeasure X} (hμ : (μ : Measure X).map T = μ)
    {U : Set (ProbabilityMeasure X)} (hU : U ∈ 𝓝 μ) : ∃ ν : ProbabilityMeasure X,
      (ν : Measure X).map T = ν ∧ Ergodic T (ν : Measure X) ∧ ν ∈ U := by
  obtain ⟨y, p, hp, hper, hmem⟩ := hspec.dense_periodicOrbit_measures hT hμ hU
  exact ⟨periodicOrbitProbMeasure T y p hp, isInvariant_periodicOrbitMeasure hT.measurable hper,
    ergodic_periodicOrbitMeasure hT.measurable hper, hmem⟩

/-- Closure-inclusion form of Sigmund's density theorem: the set of ergodic `T`-invariant Borel
probability measures is weakly dense in the set of all `T`-invariant Borel probability measures. -/
theorem HasPeriodicSpecification.invariant_subset_closure_ergodic_measures {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (hspec : HasPeriodicSpecification T) :
    {μ : ProbabilityMeasure X | (μ : Measure X).map T = μ} ⊆
      closure {ν : ProbabilityMeasure X |
        (ν : Measure X).map T = ν ∧ Ergodic T (ν : Measure X)} :=
  fun _ hμ ↦ mem_closure_iff_nhds.mpr fun _ hU ↦
    let ⟨ν, hinv, herg, hmem⟩ := hspec.dense_ergodic_measures hT hμ hU
    ⟨ν, hmem, hinv, herg⟩

end SigmundDensity

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

private lemma exists_nat_diam_tail_le (K : Type*) [PseudoMetricSpace K] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N) ≤ ε := by
  have htend : Tendsto (fun N : ℕ ↦ Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul
      (Metric.diam (Set.univ : Set K) * 2)).congr
      (fun N ↦ by rw [one_div, inv_pow]; ring)
  exact ⟨_, ((tendsto_order.mp htend).2 ε hε).exists.choose_spec.le⟩

private lemma int_intervals_disjoint_of_gap {n N : ℕ} {a b : Fin n → ℕ}
    (hab : ∀ j : Fin n, a j < b j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < n),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + (2 * N + 1) ≤ a ⟨j + 1, hj⟩)
    {j₁ j₂ : Fin n} (hlt : j₁ < j₂) :
    (b j₁ : ℤ) + (N : ℤ) < (a j₂ : ℤ) - (N : ℤ) := by
  have hstep : ∀ d : ℕ, ∀ (h : j₁.1 + d + 1 < n),
      b j₁ + (2 * N + 1) ≤ a ⟨j₁.1 + d + 1, h⟩ := fun d ↦ by
    induction d with
    | zero => exact hgap j₁.1
    | succ d ih =>
      intro h; have hprev : j₁.1 + d + 1 < n := by omega
      exact (ih hprev).trans <| (hab ⟨j₁.1 + d + 1, hprev⟩).le.trans <|
        (Nat.le_add_right _ _).trans
          ((hgap (j₁.1 + d + 1) (by omega)).trans_eq (congrArg a (Fin.ext (by dsimp; omega))))
  have hbound : b j₁ + (2 * N + 1) ≤ a j₂ :=
    (hstep (j₂.1 - j₁.1 - 1) (by omega)).trans_eq (congrArg a (Fin.ext (by dsimp only; omega)))
  have hlt' : j₁.1 < j₂.1 := hlt; omega

private lemma le_last_of_gap {n k : ℕ} (hn : 0 < n) {a b : Fin n → ℕ}
    (hab : ∀ j : Fin n, a j < b j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < n),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + k ≤ a ⟨j + 1, hj⟩)
    (j : Fin n) : b j ≤ b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  have hstep : ∀ d : ℕ, ∀ (h : j.1 + d < n), b j ≤ b ⟨j.1 + d, h⟩ := fun d ↦ by
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro h; have hprev : j.1 + d < n := by omega
      exact (ih hprev).trans <| (((Nat.le_add_right _ k).trans (hgap (j.1 + d) h)).trans_eq
        (congrArg a (Fin.ext rfl))).trans (hab ⟨j.1 + (d + 1), h⟩).le
  exact (hstep (n - 1 - j.1) (by omega)).trans_eq (congrArg b (Fin.ext (by dsimp only; omega)))

section WeightedShiftWitness

variable (K : Type*) [PseudoMetricSpace K] [BoundedSpace K]

attribute [local instance] shiftWeightedPseudoMetricSpace

/-- Over any bounded pseudometric space `K`, the two-sided full shift `Dynamics.twoSidedShift K`
equipped with `Dynamics.shiftWeightedPseudoMetricSpace K` satisfies the periodic specification
property. -/
theorem hasPeriodicSpecification_twoSidedShift_weighted :
    HasPeriodicSpecification ⇑(twoSidedShift K) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_diam_tail_le K hε
  refine ⟨2 * N + 1, fun n hn x a b ha0 hab hgap ↦ ?_⟩
  classical
  let P : ℕ := b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + (2 * N + 1)
  let rem : ℤ → ℤ := fun m ↦ (m + (N : ℤ)) % (P : ℤ) - (N : ℤ)
  let y₀ : ℤ → K := fun m ↦
    if h : ∃ j : Fin n, (a j : ℤ) - (N : ℤ) ≤ m ∧ m ≤ (b j : ℤ) + (N : ℤ) then
      x h.choose m
    else x ⟨0, hn⟩ 0
  let y : ℤ → K := fun m ↦ y₀ (rem m)
  have hy_per : (⇑(twoSidedShift K))^[P] y = y := funext fun m ↦ by
    rw [twoSidedShift_iterate_apply]; simp only [y, rem, add_right_comm, Int.add_emod_right]
  have hy₀_eq : ∀ (j : Fin n) (m : ℤ),
      (a j : ℤ) - (N : ℤ) ≤ m → m ≤ (b j : ℤ) + (N : ℤ) → y₀ m = x j m :=
      fun j m hm1 hm2 ↦ by
    have hex : ∃ j' : Fin n, (a j' : ℤ) - (N : ℤ) ≤ m ∧ m ≤ (b j' : ℤ) + (N : ℤ) :=
      ⟨j, hm1, hm2⟩
    simp only [y₀, dite_eq_left hex]
    have hchoose : hex.choose = j := by
      rcases lt_trichotomy hex.choose j with hlt | heq | hgt
      · linarith [int_intervals_disjoint_of_gap hab hgap hlt, hex.choose_spec.2]
      · exact heq
      · linarith [int_intervals_disjoint_of_gap hab hgap hgt, hex.choose_spec.1]
    rw [hchoose]
  have hle_last := le_last_of_gap hn hab hgap
  refine ⟨y, hy_per, fun j i hi1 hi2 ↦
    le_trans (shiftWeightedDist_le_of_eq_on_Icc (N := N) fun r hr ↦ ?_) hN⟩
  rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
  have hrem_id : rem (r + (i : ℤ)) = r + (i : ℤ) := by
    have hbj := hle_last j
    have hbounds : 0 ≤ r + (i : ℤ) + (N : ℤ) ∧ r + (i : ℤ) + (N : ℤ) < (P : ℤ) := by
      dsimp only [P]; omega
    dsimp only [rem]; rw [Int.emod_eq_of_lt hbounds.1 hbounds.2]; omega
  simp only [y, hrem_id]; exact hy₀_eq j (r + (i : ℤ)) (by omega) (by omega)

end WeightedShiftWitness

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with the dyadically weighted
metric `Dynamics.shiftWeightedMetricSpace Bool` satisfies the periodic specification property. -/
theorem hasPeriodicSpecification_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    HasPeriodicSpecification ⇑(twoSidedShift Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  hasPeriodicSpecification_twoSidedShift_weighted Bool

/-- **Negative witness**: on any nontrivial metric space `X`, the identity map `id : X → X` does
not satisfy the periodic specification property. -/
theorem not_hasPeriodicSpecification_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasPeriodicSpecification (id : X → X) :=
  fun h ↦ not_hasSpecification_id (h.hasSpecification Function.surjective_id)

end Witnesses

end Dynamics
