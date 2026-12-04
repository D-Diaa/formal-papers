/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Random.RandomAttractor.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Random Dynamical Skew Products, Tempered Universes, and Crauel–Flandoli Attractors

This module develops continuous- and discrete-time random dynamical skew products, tempered random
universes, the Crauel–Flandoli random pullback attractor theorem, and the Banach pullback
fixed-point theorem for discrete random contraction cocycles. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.Random.rdsSkewProduct`, `PaperLib.Dynamics.Random.discreteSkewProduct`,
  `PaperLib.Dynamics.Random.fiberGraph`: continuous- and discrete-time skew-product maps and fiber
  graphs of random sets.
* `PaperLib.Dynamics.Random.IsTemperedRadius`,
  `PaperLib.Dynamics.Random.temperedRandomUniverse`,
  `PaperLib.Dynamics.Random.temperedRandomFamilyUniverse`: subexponentially growing random radii
  and the induced tempered attraction universes.
* `PaperLib.Dynamics.Random.rdsPullbackOmegaLimit`: pullback random $\omega$-limit set for a
  one-parameter random dynamical system.
* `PaperLib.Dynamics.Random.forcedAffineCocycle`,
  `PaperLib.Dynamics.Random.contractionPullbackPoint`,
  `PaperLib.Dynamics.Random.affineContractionCocycle`: forced affine contraction cocycles and
  pullback limit points of discrete random contractions.

## Main results

* `PaperLib.Dynamics.Random.rdsSkewProduct_zero`, `PaperLib.Dynamics.Random.rdsSkewProduct_add`,
  `PaperLib.Dynamics.Random.discreteSkewProduct_iterate`,
  `PaperLib.Dynamics.Random.measurable_rdsSkewProduct`,
  `PaperLib.Dynamics.Random.measurable_discreteSkewProduct`,
  `PaperLib.Dynamics.Random.invariant_fibers_iff_skewProduct_graph_invariant`: semiflow, iterate,
  measurability, and fiber/graph invariance equivalences for skew products.
* `PaperLib.Dynamics.Random.isNonemptyFamily_of_mem_temperedRandomFamilyUniverse`,
  `PaperLib.Dynamics.Random.isInclusionClosed_temperedRandomUniverse`,
  `PaperLib.Dynamics.Random.isTemperedRadius_const`,
  `PaperLib.Dynamics.Random.not_isTemperedRadius_exp`: structural properties and separation
  examples for tempered random universes.
* `PaperLib.Dynamics.Random.crauelFlandoli_omegaLimit_randomPullbackAttr`,
  `PaperLib.Dynamics.Random.crauelFlandoli_omegaLimit_of_isCompact_absorbing`: Crauel–Flandoli
  random pullback attractor theorem (existence, compactness, null-measurability, strict and
  skew-product graph invariance, minimality, and uniqueness) and its compact-absorption
  specialization.
* `PaperLib.Dynamics.Random.existsUnique_temperedPullbackAttractor_forcedAffine`,
  `PaperLib.Dynamics.Random.not_exists_pullbackAttractor_expExpanding`: non-constant tempered
  pullback attractor and exponential-expansion nonexistence examples.
* `PaperLib.Dynamics.Random.randomContractionCocycle_uniqueStationaryPt`,
  `PaperLib.Dynamics.Random.randomContractionCocycle_uniqueStationaryPt_of_bounded`: Banach
  pullback fixed-point theorem for discrete random contraction cocycles and its uniformly bounded
  specialization, together with nontrivial and rate-one sharpness examples.

## References

* L. Arnold, *Random Dynamical Systems*, Springer Monographs in Mathematics, Springer-Verlag,
  Berlin, 1998, `doi:10.1007/978-3-662-12878-7`.
* H. Crauel, A. Debussche, and F. Flandoli, *Random attractors*, J. Dynam. Differential Equations
  **9** (1997), no. 2, 307–341, `doi:10.1007/BF02219225`.
* H. Crauel and F. Flandoli, *Attractors for random dynamical systems*, Probab. Theory Related
  Fields **100** (1994), no. 3, 365–393, `doi:10.1007/BF01193705`.
* Y. Kifer, *Ergodic Theory of Random Transformations*, Progress in Probability and Statistics,
  vol. 10, Birkhäuser Boston, 1986, ISBN 978-1-4684-9177-7, `doi:10.1007/978-1-4684-9175-3`.
* P. E. Kloeden and M. Rasmussen, *Nonautonomous Dynamical Systems*, Mathematical Surveys and
  Monographs, vol. 176, American Mathematical Society, 2011, ISBN 978-0-8218-6871-3,
  `doi:10.1090/surv/176`.
* B. Wang, *Sufficient and necessary criteria for existence of pullback attractors for non-compact
  random dynamical systems*, J. Differential Equations **253** (2012), no. 5, 1544–1583,
  `doi:10.1016/j.jde.2012.05.015`.

## Tags

random dynamical system, skew product, tempered universe, pullback attractor, Crauel-Flandoli,
random contraction cocycle
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Dynamics.Random

/-! ### 1. Measurable RDS Skew Products and Tempered Random Universes -/

section SkewProduct

variable {Ω X : Type*}

/-- Continuous-time skew-product map `Θ_t (ω, x) = (θ t ω, φ t ω x)`. -/
def rdsSkewProduct (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → X → X) (t : ℝ≥0) (p : Ω × X) : Ω × X :=
  (θ (t : ℝ) p.1, φ t p.1 p.2)

/-- Definitional equality unfolding `rdsSkewProduct`. -/
lemma rdsSkewProduct_def (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → X → X) (t : ℝ≥0) :
    rdsSkewProduct θ φ t = fun p ↦ (θ (t : ℝ) p.1, φ t p.1 p.2) := by rfl

/-- Evaluation of `rdsSkewProduct` at a pair `p : Ω × X`. -/
lemma rdsSkewProduct_apply (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → X → X) (t : ℝ≥0) (p : Ω × X) :
    rdsSkewProduct θ φ t p = (θ (t : ℝ) p.1, φ t p.1 p.2) := by rfl

/-- Discrete-time skew-product map `Θ (ω, x) = (θ ω, φ 1 ω x)`. -/
def discreteSkewProduct (θ : Ω → Ω) (φ : ℕ → Ω → X → X) (p : Ω × X) : Ω × X :=
  (θ p.1, φ 1 p.1 p.2)

/-- Definitional equality unfolding `discreteSkewProduct`. -/
lemma discreteSkewProduct_def (θ : Ω → Ω) (φ : ℕ → Ω → X → X) :
    discreteSkewProduct θ φ = fun p ↦ (θ p.1, φ 1 p.1 p.2) := by rfl

/-- Evaluation of `discreteSkewProduct` at a pair `p : Ω × X`. -/
lemma discreteSkewProduct_apply (θ : Ω → Ω) (φ : ℕ → Ω → X → X) (p : Ω × X) :
    discreteSkewProduct θ φ p = (θ p.1, φ 1 p.1 p.2) := by rfl

/-- Identity law at `t = 0` for `rdsSkewProduct`. -/
theorem rdsSkewProduct_zero {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → X → X}
    (hθ : PaperLib.Dynamics.IsParametricFlow θ) (hφ0 : ∀ ω x, φ 0 ω x = x) (p : Ω × X) :
    rdsSkewProduct θ φ 0 p = p := by
  ext <;> simp [rdsSkewProduct_apply, hθ.map_zero, hφ0]

/-- Semiflow composition law for `rdsSkewProduct`. -/
theorem rdsSkewProduct_add {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → X → X}
    (hθ : PaperLib.Dynamics.IsParametricFlow θ)
    (hφadd : ∀ (t τ : ℝ≥0) (ω : Ω) (x : X), φ (t + τ) ω x = φ t (θ (τ : ℝ) ω) (φ τ ω x))
    (t τ : ℝ≥0) (p : Ω × X) :
    rdsSkewProduct θ φ (t + τ) p = rdsSkewProduct θ φ t (rdsSkewProduct θ φ τ p) := by
  ext <;> simp only [rdsSkewProduct_apply, NNReal.coe_add, add_comm (t : ℝ) (τ : ℝ), hθ.map_add,
    hφadd]

/-- Iterate formula for `discreteSkewProduct` over a discrete cocycle. -/
theorem discreteSkewProduct_iterate {θ : Ω → Ω} {φ : ℕ → Ω → X → X}
    (hφ0 : ∀ ω x, φ 0 ω x = x) (hφadd : ∀ n m ω x, φ (n + m) ω x = φ n (θ^[m] ω) (φ m ω x))
    (n : ℕ) (p : Ω × X) : (discreteSkewProduct θ φ)^[n] p = (θ^[n] p.1, φ n p.1 p.2) := by
  induction n with
  | zero => ext <;> simp [hφ0]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, discreteSkewProduct_apply, Function.iterate_succ_apply']
    ext <;> [rfl; exact (Nat.add_comm n 1 ▸ hφadd 1 n p.1 p.2).symm]

/-- Joint measurability of `(t, p) ↦ rdsSkewProduct θ φ t p`. -/
@[fun_prop]
theorem measurable_rdsSkewProduct [MeasurableSpace Ω] [MeasurableSpace X]
    {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → X → X} (hθ : Measurable (Function.uncurry θ))
    (hφ : Measurable (fun p : ℝ≥0 × Ω × X ↦ φ p.1 p.2.1 p.2.2)) :
    Measurable (fun q : ℝ≥0 × (Ω × X) ↦ rdsSkewProduct θ φ q.1 q.2) :=
  (hθ.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).prodMk (hφ.comp (measurable_fst.prodMk measurable_snd))

/-- Measurability of `discreteSkewProduct θ φ`. -/
@[fun_prop]
theorem measurable_discreteSkewProduct [MeasurableSpace Ω] [MeasurableSpace X]
    {θ : Ω → Ω} {φ : ℕ → Ω → X → X} (hθ : Measurable θ)
    (hφ : Measurable (fun p : Ω × X ↦ φ 1 p.1 p.2)) : Measurable (discreteSkewProduct θ φ) :=
  (hθ.comp measurable_fst).prodMk hφ

/-- The graph `{(ω, x) | x ∈ A ω}` associated with a random set `A : Ω → Set X`. -/
def fiberGraph (A : Ω → Set X) : Set (Ω × X) := {p | p.2 ∈ A p.1}

/-- Definitional equality unfolding `fiberGraph`. -/
lemma fiberGraph_def (A : Ω → Set X) : fiberGraph A = {p : Ω × X | p.2 ∈ A p.1} := by rfl

/-- Membership characterization for `fiberGraph`. -/
@[simp, grind =]
lemma mem_fiberGraph_iff {A : Ω → Set X} {p : Ω × X} : p ∈ fiberGraph A ↔ p.2 ∈ A p.1 := by
  exact Iff.rfl

/-- Fiberwise strict invariance `φ t ω '' A ω = A (θ t ω)` iff `rdsSkewProduct θ φ t` leaves
`fiberGraph A` invariant when `θ` is a parametric flow. -/
theorem invariant_fibers_iff_skewProduct_graph_invariant {θ : ℝ → Ω → Ω}
    {φ : ℝ≥0 → Ω → X → X} (hθ : PaperLib.Dynamics.IsParametricFlow θ) (A : Ω → Set X) :
    (∀ (t : ℝ≥0) (ω : Ω), φ t ω '' A ω = A (θ (t : ℝ) ω)) ↔
      ∀ t : ℝ≥0, rdsSkewProduct θ φ t '' fiberGraph A = fiberGraph A := by
  refine ⟨fun h t ↦ ?_, fun h t ω ↦ ?_⟩
  · ext ⟨ω', y⟩; simp only [Set.mem_image, mem_fiberGraph_iff, Prod.exists, rdsSkewProduct_apply]
    refine ⟨fun ⟨ω, x, hx, hω⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rcases Prod.ext_iff.mp hω with ⟨rfl, rfl⟩; rw [← h t ω]; exact ⟨x, hx, rfl⟩
    · have hω' := hθ.map_neg_cancel (t : ℝ) ω'
      obtain ⟨x, hx, rfl⟩ := (h t (θ (-(t : ℝ)) ω')).symm ▸ hω'.symm ▸ hy
      exact ⟨θ (-(t : ℝ)) ω', x, hx, Prod.ext hω' rfl⟩
  · ext y
    refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
    · have hmem : rdsSkewProduct θ φ t (ω, x) ∈ fiberGraph A :=
        h t ▸ ⟨(ω, x), mem_fiberGraph_iff.mpr hx, rfl⟩
      simpa [mem_fiberGraph_iff, rdsSkewProduct_apply, hy] using hmem
    · have hmem : (θ (t : ℝ) ω, y) ∈ rdsSkewProduct θ φ t '' fiberGraph A :=
        (h t).symm ▸ mem_fiberGraph_iff.mpr hy
      obtain ⟨⟨ω', x⟩, hx, h_eq⟩ := hmem
      have hω' : ω' = ω := (hθ.cancel_neg (t : ℝ) ω').symm.trans
        ((by simpa [rdsSkewProduct_apply] using congrArg Prod.fst h_eq) ▸ hθ.cancel_neg (t : ℝ) ω)
      subst hω'
      exact ⟨x, mem_fiberGraph_iff.mp hx,
        by simpa [rdsSkewProduct_apply] using congrArg Prod.snd h_eq⟩

end SkewProduct

section TemperedUniverse

variable {Ω X : Type*}

/-- Subexponential growth along forward and backward orbits of `θ`. -/
def IsTemperedRadius (θ : ℝ → Ω → Ω) (r : Ω → ℝ) : Prop :=
  ∀ (ω : Ω) (ε : ℝ), 0 < ε →
    Tendsto (fun t : ℝ ↦ Real.exp (-ε * |t|) * |r (θ t ω)|) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (-ε * |t|) * |r (θ t ω)|) atBot (𝓝 0)

/-- Definitional equality unfolding `IsTemperedRadius`. -/
lemma isTemperedRadius_def (θ : ℝ → Ω → Ω) (r : Ω → ℝ) :
    IsTemperedRadius θ r = (∀ (ω : Ω) (ε : ℝ), 0 < ε →
      Tendsto (fun t : ℝ ↦ Real.exp (-ε * |t|) * |r (θ t ω)|) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ Real.exp (-ε * |t|) * |r (θ t ω)|) atBot (𝓝 0)) := by rfl

/-- Logical characterization of `IsTemperedRadius`. -/
lemma isTemperedRadius_iff {θ : ℝ → Ω → Ω} {r : Ω → ℝ} :
    IsTemperedRadius θ r ↔ ∀ (ω : Ω) (ε : ℝ), 0 < ε →
      Tendsto (fun t : ℝ ↦ Real.exp (-ε * |t|) * |r (θ t ω)|) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ Real.exp (-ε * |t|) * |r (θ t ω)|) atBot (𝓝 0) := by exact Iff.rfl

/-- Universe of nonempty random sets dominated by a tempered random radius around `x₀`. -/
def temperedRandomUniverse [PseudoMetricSpace X] (θ : ℝ → Ω → Ω) (x₀ : X) : Set (Ω → Set X) :=
  {D | (∀ ω, (D ω).Nonempty) ∧
    ∃ r : Ω → ℝ, IsTemperedRadius θ r ∧ ∀ ω, D ω ⊆ Metric.closedBall x₀ (r ω)}

/-- Definitional equality unfolding `temperedRandomUniverse`. -/
lemma temperedRandomUniverse_def [PseudoMetricSpace X] (θ : ℝ → Ω → Ω) (x₀ : X) :
    temperedRandomUniverse θ x₀ = {D | (∀ ω, (D ω).Nonempty) ∧
      ∃ r : Ω → ℝ, IsTemperedRadius θ r ∧ ∀ ω, D ω ⊆ Metric.closedBall x₀ (r ω)} := by rfl

/-- Membership characterization for `temperedRandomUniverse`. -/
lemma mem_temperedRandomUniverse_iff [PseudoMetricSpace X] {θ : ℝ → Ω → Ω} {x₀ : X}
    {D : Ω → Set X} : D ∈ temperedRandomUniverse θ x₀ ↔ (∀ ω, (D ω).Nonempty) ∧
      ∃ r : Ω → ℝ, IsTemperedRadius θ r ∧ ∀ ω, D ω ⊆ Metric.closedBall x₀ (r ω) := by
  exact Iff.rfl

/-- Two-parameter adapter of `temperedRandomUniverse` into `Set (Unit → Ω → Set X)`. -/
def temperedRandomFamilyUniverse [PseudoMetricSpace X] (θ : ℝ → Ω → Ω) (x₀ : X) :
    Set (Unit → Ω → Set X) := {D | (fun ω ↦ D () ω) ∈ temperedRandomUniverse θ x₀}

/-- Definitional equality unfolding `temperedRandomFamilyUniverse`. -/
lemma temperedRandomFamilyUniverse_def [PseudoMetricSpace X] (θ : ℝ → Ω → Ω) (x₀ : X) :
    temperedRandomFamilyUniverse θ x₀ =
      {D | (fun ω ↦ D () ω) ∈ temperedRandomUniverse θ x₀} := by rfl

/-- Membership characterization for `temperedRandomFamilyUniverse`. -/
@[simp, grind =]
lemma mem_temperedRandomFamilyUniverse_iff [PseudoMetricSpace X] {θ : ℝ → Ω → Ω} {x₀ : X}
    {D : Unit → Ω → Set X} : D ∈ temperedRandomFamilyUniverse θ x₀ ↔
      (fun ω ↦ D () ω) ∈ temperedRandomUniverse θ x₀ := by exact Iff.rfl

/-- Every family in `temperedRandomFamilyUniverse θ x₀` is a nonempty family. -/
theorem isNonemptyFamily_of_mem_temperedRandomFamilyUniverse [PseudoMetricSpace X]
    {θ : ℝ → Ω → Ω} {x₀ : X} {D : Unit → Ω → Set X}
    (hD : D ∈ temperedRandomFamilyUniverse θ x₀) : PaperLib.Dynamics.IsNonemptyFamily D :=
  fun _ ω ↦ (mem_temperedRandomUniverse_iff.mp (mem_temperedRandomFamilyUniverse_iff.mp hD)).1 ω

/-- The tempered random universe `temperedRandomFamilyUniverse θ x₀` is inclusion-closed. -/
theorem isInclusionClosed_temperedRandomUniverse [PseudoMetricSpace X]
    (θ : ℝ → Ω → Ω) (x₀ : X) :
    PaperLib.Dynamics.IsInclusionClosed (temperedRandomFamilyUniverse θ x₀) :=
  fun _ hD _ hD'_ne hsub ↦
    let ⟨_, r, hr_t, hr_s⟩ :=
      mem_temperedRandomUniverse_iff.mp (mem_temperedRandomFamilyUniverse_iff.mp hD)
    mem_temperedRandomFamilyUniverse_iff.mpr
      ⟨fun ω ↦ hD'_ne () ω, r, hr_t, fun ω ↦ (hsub () ω).trans (hr_s ω)⟩

/-- Positive witness: every constant radius `c : ℝ` is tempered under any flow `θ`. -/
theorem isTemperedRadius_const (θ : ℝ → Ω → Ω) (c : ℝ) : IsTemperedRadius θ (fun _ ↦ c) := by
  intro _ ε hε
  have hbot : Tendsto (fun t : ℝ ↦ -ε * t) atTop atBot := Filter.tendsto_atBot.mpr fun M ↦
    eventually_atTop.mpr ⟨-M / ε, fun t ht ↦ by
      nlinarith [mul_le_mul_of_nonneg_left ht hε.le, mul_div_cancel₀ (-M) hε.ne']⟩
  have h_pos : Tendsto (fun t : ℝ ↦ Real.exp (-ε * t) * |c|) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hbot).mul_const |c|
  exact ⟨h_pos.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp; rw [abs_of_nonneg ht]),
    (h_pos.comp tendsto_neg_atBot_atTop).congr'
      ((eventually_le_atBot (0 : ℝ)).mono fun t ht ↦ by dsimp; rw [abs_of_nonpos ht])⟩

/-- Negative witness: `r ω = Real.exp ω` along translation `θ t ω = ω + t` is not tempered. -/
theorem not_isTemperedRadius_exp : ¬ IsTemperedRadius (fun t (ω : ℝ) ↦ ω + t) Real.exp := by
  intro h
  have heq : (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * |t|) * |Real.exp (0 + t)|) =ᶠ[atTop]
      fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * t) := (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
    dsimp only
    rw [zero_add, abs_of_nonneg ht, abs_of_pos (Real.exp_pos t), ← Real.exp_add]; congr 1; ring
  have hge1 : (1 : ℝ) ≤ 0 := ge_of_tendsto ((h 0 (1 / 2) (by norm_num)).1.congr' heq)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ _ ↦ Real.one_le_exp (by positivity))
  norm_num at hge1

end TemperedUniverse

/-! ### 2. Crauel–Flandoli Random Pullback Attractor Theorem -/

section CrauelFlandoli

variable {Ω X : Type*}

/-- Pullback random $\omega$-limit set
`⋂ s ≥ 0, closure (⋃ t ≥ s, φ t (θ (-t) ω) '' B (θ (-t) ω))`. -/
def rdsPullbackOmegaLimit [TopologicalSpace X] (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → X → X)
    (B : Ω → Set X) (ω : Ω) : Set X :=
  ⋂ s : ℝ≥0, closure (⋃ (t : ℝ≥0) (_ : s ≤ t), φ t (θ (-(t : ℝ)) ω) '' B (θ (-(t : ℝ)) ω))

/-- Definitional equality unfolding `rdsPullbackOmegaLimit`. -/
lemma rdsPullbackOmegaLimit_def [TopologicalSpace X] (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → X → X)
    (B : Ω → Set X) (ω : Ω) : rdsPullbackOmegaLimit θ φ B ω = ⋂ s : ℝ≥0, closure
      (⋃ (t : ℝ≥0) (_ : s ≤ t), φ t (θ (-(t : ℝ)) ω) '' B (θ (-(t : ℝ)) ω)) := by rfl

/-- Bridge identifying `rdsPullbackOmegaLimit` with
`PaperLib.Dynamics.pullbackRandomOmegaLimit`. -/
theorem rdsPullbackOmegaLimit_eq_pullbackRandomOmegaLimit [TopologicalSpace X]
    (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → X → X) (B : Ω → Set X) (ω : Ω) :
    rdsPullbackOmegaLimit θ φ B ω = PaperLib.Dynamics.pullbackRandomOmegaLimit
      (fun (_ : ℝ) (u : Unit) ↦ u) θ (fun t _ ω' x ↦ φ t ω' x) (fun _ ↦ B) () ω := by rfl

/-- Closure-based membership characterization for `rdsPullbackOmegaLimit`. -/
lemma mem_rdsPullbackOmegaLimit_iff [TopologicalSpace X] {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → X → X}
    {B : Ω → Set X} {ω : Ω} {y : X} : y ∈ rdsPullbackOmegaLimit θ φ B ω ↔ ∀ s : ℝ≥0,
      y ∈ closure (⋃ (t : ℝ≥0) (_ : s ≤ t), φ t (θ (-(t : ℝ)) ω) '' B (θ (-(t : ℝ)) ω)) := by
  simp only [rdsPullbackOmegaLimit_def, Set.mem_iInter]

/-- Sequential characterization of `rdsPullbackOmegaLimit` in metric spaces. -/
theorem mem_rdsPullbackOmegaLimit_iff_seq [MetricSpace X] {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → X → X}
    {B : Ω → Set X} {ω : Ω} {y : X} : y ∈ rdsPullbackOmegaLimit θ φ B ω ↔
      ∃ t : ℕ → ℝ≥0, Tendsto t atTop atTop ∧ ∃ x : ℕ → X, (∀ n, x n ∈ B (θ (-(t n : ℝ)) ω)) ∧
        Tendsto (fun n ↦ φ (t n) (θ (-(t n : ℝ)) ω) (x n)) atTop (𝓝 y) := by
  rw [rdsPullbackOmegaLimit_eq_pullbackRandomOmegaLimit]
  exact PaperLib.Dynamics.mem_pullbackRandomOmegaLimit_iff_seq

/-- Every fiber of `rdsPullbackOmegaLimit` is closed. -/
theorem isClosed_rdsPullbackOmegaLimit [TopologicalSpace X] (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → X → X)
    (B : Ω → Set X) (ω : Ω) : IsClosed (rdsPullbackOmegaLimit θ φ B ω) :=
  isClosed_iInter fun _ ↦ isClosed_closure

/-- Monotonicity of `rdsPullbackOmegaLimit` with respect to set inclusion in `B`. -/
@[gcongr]
theorem rdsPullbackOmegaLimit_mono [TopologicalSpace X] (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → X → X)
    {B₁ B₂ : Ω → Set X} (hB : ∀ ω, B₁ ω ⊆ B₂ ω) (ω : Ω) :
    rdsPullbackOmegaLimit θ φ B₁ ω ⊆ rdsPullbackOmegaLimit θ φ B₂ ω := fun _ hy ↦
  mem_rdsPullbackOmegaLimit_iff.mpr fun s ↦ closure_mono
    (Set.iUnion₂_mono fun _ _ ↦ Set.image_mono (hB _)) (mem_rdsPullbackOmegaLimit_iff.mp hy s)

/-- Compact pullback absorption implies pullback asymptotic compactness. -/
theorem isPullbackAsymptoticallyCompact_of_isCompact_absorbing [MetricSpace X]
    {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → X → X} {𝒟 : Set (Unit → Ω → Set X)} {B : Ω → Set X}
    (hB_cpt : ∀ ω, IsCompact (B ω)) (hB_abs : PaperLib.Dynamics.IsPullbackAbsorbing
      (fun (_ : ℝ) (u : Unit) ↦ u) θ (fun t _ ω x ↦ φ t ω x) 𝒟 (fun _ ↦ B)) :
    PaperLib.Dynamics.IsPullbackAsymptoticallyCompact
      (fun (_ : ℝ) (u : Unit) ↦ u) θ (fun t _ ω x ↦ φ t ω x) 𝒟 := by
  intro _ ω D hD t ht x hx; obtain ⟨T, _, hT⟩ := hB_abs.absorbs () ω hD
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop T))
  obtain ⟨a, _, ψ, hψ_mono, ha_lim⟩ := (hB_cpt ω).tendsto_subseq fun n ↦
    hT (t (n + N)) (hN (n + N) (Nat.le_add_left N n)) ⟨x (n + N), hx (n + N), rfl⟩
  exact ⟨a, fun n ↦ ψ n + N, fun _ _ hmn ↦ Nat.add_lt_add_right (hψ_mono hmn) N, ha_lim⟩

private lemma rdsPullbackOmegaLimit_minimal [MetricSpace X] {θ : ℝ → Ω → Ω}
    {φ : ℝ≥0 → Ω → X → X} {B C : Ω → Set X} (hC_closed : ∀ ω, IsClosed (C ω))
    (hC_att : ∀ ω, Tendsto (fun t : ℝ≥0 ↦ Metric.hausdorffESemidist
      (φ t (θ (-(t : ℝ)) ω) '' B (θ (-(t : ℝ)) ω)) (C ω)) atTop (𝓝 0)) :
    ∀ ω, rdsPullbackOmegaLimit θ φ B ω ⊆ C ω := fun ω y hy ↦ by
  rcases mem_rdsPullbackOmegaLimit_iff_seq.mp hy with ⟨t, ht, x, hx, hy_lim⟩
  have hinf := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((hC_att ω).comp ht)
    (Filter.Eventually.of_forall fun _ ↦ zero_le)
    (Filter.Eventually.of_forall fun n ↦ Metric.infEDist_le_hausdorffESemidist ⟨x n, hx n, rfl⟩)
  have hsum : Tendsto (fun n ↦ edist y (φ (t n) (θ (-(t n : ℝ)) ω) (x n)) +
      Metric.infEDist (φ (t n) (θ (-(t n : ℝ)) ω) (x n)) (C ω)) atTop (𝓝 0) := by
    simpa [edist_self] using ((tendsto_const_nhds (x := y)).edist hy_lim).add hinf
  exact (Metric.mem_iff_infEDist_zero_of_closed (hC_closed ω)).mpr <| le_antisymm
    (ge_of_tendsto hsum
      (Filter.Eventually.of_forall fun _ ↦ Metric.infEDist_le_edist_add_infEDist)) bot_le

/-- **Crauel–Flandoli Random Pullback Attractor Theorem**: for a continuous 1-parameter RDS `(θ, φ)`
on a Polish space `X` with measurable pullback-absorbing set `B` and asymptotic compactness in an
inclusion-closed universe `𝒟`, `A ω = rdsPullbackOmegaLimit θ φ B ω` is compact, nonempty,
null-measurable, strictly `φ`-invariant, skew-product graph-invariant, minimal among closed
attracting random sets, and unique. -/
theorem crauelFlandoli_omegaLimit_randomPullbackAttr
    {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → X → X}
    {𝒟 : Set (Unit → Ω → Set X)} {B : Ω → Set X}
    (hθ : PaperLib.Dynamics.IsMeasurableParametricFlow θ P)
    (hφ : PaperLib.Dynamics.IsContinuousCocycle
      (fun (_ : ℝ) (u : Unit) ↦ u) θ (fun t _ ω x ↦ φ t ω x))
    (h𝒟_closed : PaperLib.Dynamics.IsInclusionClosed 𝒟)
    (h𝒟_ne : ∀ D ∈ 𝒟, PaperLib.Dynamics.IsNonemptyFamily D)
    (hB_abs : PaperLib.Dynamics.IsPullbackAbsorbing (fun (_ : ℝ) (u : Unit) ↦ u) θ
      (fun t _ ω x ↦ φ t ω x) 𝒟 (fun _ ↦ B))
    (hB_meas : PaperLib.Dynamics.IsNullMeasurableRandomSet P (fun (_ : Unit) ↦ B))
    (h𝒟_ac : PaperLib.Dynamics.IsPullbackAsymptoticallyCompact (fun (_ : ℝ) (u : Unit) ↦ u) θ
      (fun t _ ω x ↦ φ t ω x) 𝒟) :
    let A : Ω → Set X := rdsPullbackOmegaLimit θ φ B
    PaperLib.Dynamics.IsPullbackAttractor P (fun (_ : ℝ) (u : Unit) ↦ u) θ
      (fun t _ ω x ↦ φ t ω x) 𝒟 (fun _ ↦ A) ∧
    (∀ ω, IsCompact (A ω)) ∧ (∀ ω, (A ω).Nonempty) ∧
    PaperLib.Dynamics.IsNullMeasurableRandomSet P (fun (_ : Unit) ↦ A) ∧
    (∀ (t : ℝ≥0) (ω : Ω), φ t ω '' A ω = A (θ (t : ℝ) ω)) ∧
    (∀ t : ℝ≥0, rdsSkewProduct θ φ t '' fiberGraph A = fiberGraph A) ∧
    (∀ (C : Ω → Set X), (∀ ω, IsClosed (C ω)) →
      (∀ ω, Tendsto (fun t : ℝ≥0 ↦ Metric.hausdorffESemidist
        (φ t (θ (-(t : ℝ)) ω) '' B (θ (-(t : ℝ)) ω)) (C ω)) atTop (𝓝 0)) → ∀ ω, A ω ⊆ C ω) ∧
    (∀ (A' : Ω → Set X), PaperLib.Dynamics.IsPullbackAttractor P (fun (_ : ℝ) (u : Unit) ↦ u) θ
      (fun t _ ω x ↦ φ t ω x) 𝒟 (fun _ ↦ A') → A' = A) := by
  intro A
  have hA_eq : (fun (_ : Unit) ↦ A) = PaperLib.Dynamics.pullbackRandomOmegaLimit
      (fun (_ : ℝ) (u : Unit) ↦ u) θ (fun t _ ω x ↦ φ t ω x) (fun _ ↦ B) :=
    funext fun _ ↦ funext fun ω ↦ rdsPullbackOmegaLimit_eq_pullbackRandomOmegaLimit θ φ B ω
  have hA_attr : PaperLib.Dynamics.IsPullbackAttractor P (fun (_ : ℝ) (u : Unit) ↦ u) θ
      (fun t _ ω x ↦ φ t ω x) 𝒟 (fun _ ↦ A) := hA_eq ▸
    PaperLib.Dynamics.isPullbackAttractor_pullbackRandomOmegaLimit
      (PaperLib.Dynamics.isParametricFlow_id Unit) hθ hφ h𝒟_closed h𝒟_ne hB_abs hB_meas h𝒟_ac
  have hA_inv : ∀ (t : ℝ≥0) (ω : Ω), φ t ω '' A ω = A (θ (t : ℝ) ω) :=
    fun t ω ↦ hA_attr.invariant t () ω
  exact ⟨hA_attr, fun ω ↦ hA_attr.isCompact () ω,
    fun ω ↦ hA_attr.isNullMeasurableRandomSet.nonempty () ω, hA_attr.isNullMeasurableRandomSet,
    hA_inv, (invariant_fibers_iff_skewProduct_graph_invariant hθ.isParametricFlow A).mp hA_inv,
    fun _ hC hC_att ↦ rdsPullbackOmegaLimit_minimal hC hC_att, fun A' hA' ↦ congr_fun
      (hA'.eq_of_isPullbackAttractor (PaperLib.Dynamics.isParametricFlow_id Unit)
        hθ.isParametricFlow hA_attr) ()⟩

/-- Compact-absorption specialization of `crauelFlandoli_omegaLimit_randomPullbackAttr`. -/
theorem crauelFlandoli_omegaLimit_of_isCompact_absorbing
    {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → X → X}
    {𝒟 : Set (Unit → Ω → Set X)} {B : Ω → Set X}
    (hθ : PaperLib.Dynamics.IsMeasurableParametricFlow θ P)
    (hφ : PaperLib.Dynamics.IsContinuousCocycle
      (fun (_ : ℝ) (u : Unit) ↦ u) θ (fun t _ ω x ↦ φ t ω x))
    (h𝒟_closed : PaperLib.Dynamics.IsInclusionClosed 𝒟)
    (h𝒟_ne : ∀ D ∈ 𝒟, PaperLib.Dynamics.IsNonemptyFamily D)
    (hB_cpt : ∀ ω, IsCompact (B ω))
    (hB_abs : PaperLib.Dynamics.IsPullbackAbsorbing (fun (_ : ℝ) (u : Unit) ↦ u) θ
      (fun t _ ω x ↦ φ t ω x) 𝒟 (fun _ ↦ B))
    (hB_meas : PaperLib.Dynamics.IsNullMeasurableRandomSet P (fun (_ : Unit) ↦ B)) :
    let A : Ω → Set X := rdsPullbackOmegaLimit θ φ B
    PaperLib.Dynamics.IsPullbackAttractor P (fun (_ : ℝ) (u : Unit) ↦ u) θ
      (fun t _ ω x ↦ φ t ω x) 𝒟 (fun _ ↦ A) ∧
    (∀ (t : ℝ≥0) (ω : Ω), φ t ω '' A ω = A (θ (t : ℝ) ω)) ∧
    (∀ (A' : Ω → Set X), PaperLib.Dynamics.IsPullbackAttractor P (fun (_ : ℝ) (u : Unit) ↦ u) θ
      (fun t _ ω x ↦ φ t ω x) 𝒟 (fun _ ↦ A') → A' = A) :=
  let h := crauelFlandoli_omegaLimit_randomPullbackAttr hθ hφ h𝒟_closed h𝒟_ne hB_abs hB_meas
    (isPullbackAsymptoticallyCompact_of_isCompact_absorbing hB_cpt hB_abs)
  ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Forced affine contraction cocycle on `ℝ` driven by `θ` and bounded forcing `g`. -/
noncomputable def forcedAffineCocycle (θ : ℝ → Ω → Ω) (g : Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (x : ℝ) : ℝ := Real.exp (-(t : ℝ)) * (x - g ω) + g (θ (t : ℝ) ω)

/-- Definitional equality unfolding `forcedAffineCocycle`. -/
lemma forcedAffineCocycle_def (θ : ℝ → Ω → Ω) (g : Ω → ℝ) :
    forcedAffineCocycle θ g = fun (t : ℝ≥0) (ω : Ω) (x : ℝ) ↦
      Real.exp (-(t : ℝ)) * (x - g ω) + g (θ (t : ℝ) ω) := by rfl

/-- Evaluation of `forcedAffineCocycle`. -/
lemma forcedAffineCocycle_apply (θ : ℝ → Ω → Ω) (g : Ω → ℝ) (t : ℝ≥0) (ω : Ω) (x : ℝ) :
    forcedAffineCocycle θ g t ω x = Real.exp (-(t : ℝ)) * (x - g ω) + g (θ (t : ℝ) ω) := by rfl

private lemma tendsto_tempered_pullback_bound (r : ℝ → ℝ) (ω : ℝ)
    (hr : IsTemperedRadius (fun t ω' ↦ ω' + t) r) :
    Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * |r (ω + -(t : ℝ))| + Real.exp (-(t : ℝ)))
      atTop (𝓝 0) := by
  have hneg := tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have h1 : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * |r (ω + -(t : ℝ))|) atTop (𝓝 0) :=
    ((hr ω 1 zero_lt_one).2.comp hneg).congr fun t ↦ by
      dsimp; rw [abs_neg, abs_of_nonneg t.coe_nonneg, neg_one_mul]
  simpa using h1.add (Real.tendsto_exp_atBot.comp hneg)

private lemma infDist_closedBall_unit_real (x c : ℝ) :
    max (|x - c| - 1) 0 = Metric.infDist x (Metric.closedBall c 1) := by
  by_cases hle : |x - c| ≤ 1
  · rw [Metric.infDist_zero_of_mem (by simpa [Metric.mem_closedBall, Real.dist_eq] using hle),
      max_eq_right (sub_nonpos.mpr hle)]
  · push Not at hle; rw [max_eq_left (by linarith)]
    refine le_antisymm ((Metric.le_infDist ⟨c, Metric.mem_closedBall_self zero_le_one⟩).mpr
      fun y hy ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq] at hy
        rw [Real.dist_eq]; linarith [abs_sub_le x y c]) ?_
    rcases le_total c x with hcx | hcx
    · have hmem : c + 1 ∈ Metric.closedBall c 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq]; norm_num
      refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
      rw [Real.dist_eq]; rw [abs_of_nonneg (sub_nonneg.mpr hcx)] at hle ⊢
      rw [abs_of_nonneg (by linarith)]; ring
    · have hmem : c - 1 ∈ Metric.closedBall c 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq]; norm_num
      refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
      rw [Real.dist_eq]; rw [abs_of_nonpos (sub_nonpos.mpr hcx)] at hle ⊢
      rw [abs_of_nonpos (by linarith)]; ring

/-- Positive continuous-time witness: on `(ℝ, volume)` with translation flow `θ t ω = ω + t` and
non-constant forcing `g ω = ω / (1 + |ω|)`, Crauel–Flandoli yields a unique non-constant tempered
random pullback attractor `{g ω}`. -/
theorem existsUnique_temperedPullbackAttractor_forcedAffine :
    let θ : ℝ → ℝ → ℝ := fun t ω ↦ ω + t
    let g : ℝ → ℝ := fun ω ↦ ω / (1 + |ω|)
    let φ : ℝ≥0 → ℝ → ℝ → ℝ := forcedAffineCocycle θ g
    let 𝒟 : Set (Unit → ℝ → Set ℝ) := temperedRandomFamilyUniverse θ (0 : ℝ)
    let B : ℝ → Set ℝ := fun ω ↦ Metric.closedBall (g ω) 1
    PaperLib.Dynamics.IsPullbackAttractor volume (fun (_ : ℝ) (u : Unit) ↦ u) θ
      (fun t _ ω x ↦ φ t ω x) 𝒟 (fun _ ω ↦ {g ω}) ∧
    (∀ A' : Unit → ℝ → Set ℝ,
      PaperLib.Dynamics.IsPullbackAttractor volume (fun (_ : ℝ) (u : Unit) ↦ u) θ
        (fun t _ ω x ↦ φ t ω x) 𝒟 A' → A' = fun _ ω ↦ {g ω}) ∧
    rdsPullbackOmegaLimit θ φ B = (fun ω ↦ {g ω}) ∧
    (∃ ω₁ ω₂ : ℝ, ({g ω₁} : Set ℝ) ≠ {g ω₂}) := by
  intro θ g φ 𝒟 B
  -- Step 1: Verify regularity of `g`, flow `θ`, continuous cocycle `φ`, and pullback contraction.
  have hg_cont : Continuous g :=
    continuous_id.div (continuous_const.add continuous_abs) fun _ ↦ by positivity
  have hg_abs (ω : ℝ) : |g ω| ≤ 1 := by
    have hpos : 0 < 1 + |ω| := by positivity
    rw [abs_div, abs_of_pos hpos]; exact (div_le_one hpos).mpr (le_add_of_nonneg_left zero_le_one)
  have hθ : PaperLib.Dynamics.IsMeasurableParametricFlow θ volume :=
    ⟨⟨by ext ω; simp [θ], fun s t ω ↦ by dsimp [θ]; ring⟩,
      (continuous_snd.add continuous_fst).measurable, fun t ↦ measurePreserving_add_right volume t⟩
  have hφ : PaperLib.Dynamics.IsContinuousCocycle
      (fun (_ : ℝ) (u : Unit) ↦ u) θ (fun t _ ω x ↦ φ t ω x) :=
    ⟨fun _ ↦ (((Real.continuous_exp.comp (NNReal.continuous_coe.comp continuous_fst).neg).mul
        ((continuous_snd.comp continuous_snd).sub
          (hg_cont.comp (continuous_fst.comp continuous_snd)))).add
        (hg_cont.comp ((continuous_fst.comp continuous_snd).add
          (NNReal.continuous_coe.comp continuous_fst)))).measurable,
      fun _ ω x ↦ by simp [φ, forcedAffineCocycle_apply, θ], fun t τ _ ω x ↦ by
        simp only [φ, forcedAffineCocycle_apply, NNReal.coe_add]
        rw [show θ ((t : ℝ) + (τ : ℝ)) ω = θ (t : ℝ) (θ (τ : ℝ) ω) by dsimp [θ]; ring,
          neg_add, Real.exp_add]; ring,
      fun t _ ω ↦ (continuous_const.mul (continuous_id.sub continuous_const)).add continuous_const⟩
  have hpt_bound {r : ℝ → ℝ} {ω : ℝ} {t : ℝ≥0} {x : ℝ}
      (hx : x ∈ Metric.closedBall 0 (r (θ (-(t : ℝ)) ω))) : |φ t (θ (-(t : ℝ)) ω) x - g ω| ≤
        Real.exp (-(t : ℝ)) * |r (θ (-(t : ℝ)) ω)| + Real.exp (-(t : ℝ)) := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx; dsimp only [φ]
    rw [forcedAffineCocycle_apply, hθ.isParametricFlow.map_neg_cancel, add_sub_cancel_right,
      abs_mul, abs_of_pos (Real.exp_pos _), ← mul_add_one]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (hx.trans (le_abs_self _)) (hg_abs _))) (Real.exp_pos _).le
  -- Step 2: Show `B ω = closedBall (g ω) 1` is compact, null-measurable, and pullback-absorbing.
  have hB_abs : PaperLib.Dynamics.IsPullbackAbsorbing (fun (_ : ℝ) (u : Unit) ↦ u) θ
      (fun t _ ω x ↦ φ t ω x) 𝒟 (fun _ ↦ B) := by
    refine ⟨mem_temperedRandomFamilyUniverse_iff.mpr ⟨fun ω ↦ ⟨g ω,
        Metric.mem_closedBall_self zero_le_one⟩, fun _ ↦ 2, isTemperedRadius_const θ 2,
        fun ω x hx ↦ by
          simp only [B, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx ⊢
          linarith [abs_sub_abs_le_abs_sub x (g ω), hg_abs ω]⟩, fun _ ω D hD ↦ ?_⟩
    rcases mem_temperedRandomUniverse_iff.mp (mem_temperedRandomFamilyUniverse_iff.mp hD) with
      ⟨_, r, hr_temp, hr_sub⟩
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp
      (tendsto_tempered_pullback_bound r ω hr_temp)) 1 zero_lt_one)
    refine ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), fun t ht y hy ↦ ?_⟩
    rcases hy with ⟨x, hx, rfl⟩
    have hbd := hT t (le_trans (le_max_left T 1) ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbd
    dsimp only
    rw [show B ω = Metric.closedBall (g ω) 1 from rfl, Metric.mem_closedBall, Real.dist_eq]
    exact (hpt_bound (hr_sub _ hx)).trans hbd.le
  have hB_meas : PaperLib.Dynamics.IsNullMeasurableRandomSet volume (fun (_ : Unit) ↦ B) :=
    ⟨fun _ ω ↦ ⟨Metric.isClosed_closedBall, ⟨g ω, Metric.mem_closedBall_self zero_le_one⟩⟩,
      fun x _ ↦ ((((continuous_const.sub hg_cont).abs).sub continuous_const).max
        continuous_const |>.congr
          fun ω ↦ infDist_closedBall_unit_real x (g ω)).measurable.nullMeasurable⟩
  -- Step 3: Verify `{g ω}` is a tempered pullback attractor and apply Crauel–Flandoli uniqueness.
  have hA_attr : PaperLib.Dynamics.IsPullbackAttractor volume (fun (_ : ℝ) (u : Unit) ↦ u) θ
      (fun t _ ω x ↦ φ t ω x) 𝒟 (fun _ ω ↦ {g ω}) := by
    refine ⟨mem_temperedRandomFamilyUniverse_iff.mpr ⟨fun ω ↦ singleton_nonempty (g ω),
        fun _ ↦ 1, isTemperedRadius_const θ 1, fun ω x hx ↦ by
          rw [mem_singleton_iff.mp hx, Metric.mem_closedBall, Real.dist_eq, sub_zero]
          exact hg_abs ω⟩,
      ⟨fun _ ω ↦ ⟨isClosed_singleton, singleton_nonempty (g ω)⟩, fun x _ ↦ by
        simpa [Metric.infDist_singleton] using
          (continuous_const.dist hg_cont).measurable.nullMeasurable⟩,
      fun _ _ ↦ isCompact_singleton, fun t _ ω ↦ by ext y; simp [φ, forcedAffineCocycle_apply],
      fun D hD _ ω ↦ ?_⟩
    rcases mem_temperedRandomUniverse_iff.mp (mem_temperedRandomFamilyUniverse_iff.mp hD) with
      ⟨_, r, hr_temp, hr_sub⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ENNReal.ofReal_zero ▸
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_tempered_pullback_bound r ω hr_temp))
      (Filter.Eventually.of_forall fun _ ↦ zero_le) (Filter.Eventually.of_forall fun t ↦
        Metric.hausdorffESemidist_le_iff.mpr fun _ ⟨x, hx, hx_eq⟩ ↦ by
          subst hx_eq; rw [Metric.infEDist_singleton, edist_dist, Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal (hpt_bound (hr_sub _ hx)))
  have hcf := crauelFlandoli_omegaLimit_of_isCompact_absorbing hθ hφ
    (isInclusionClosed_temperedRandomUniverse θ 0)
    (fun _ hD ↦ isNonemptyFamily_of_mem_temperedRandomFamilyUniverse hD)
    (fun ω ↦ isCompact_closedBall (g ω) 1) hB_abs hB_meas
  -- Step 4: Conclude uniqueness, omega-limit equality, and non-constancy (`g 0 ≠ g 1`).
  refine ⟨hA_attr, fun A' hA' ↦ hA'.eq_of_isPullbackAttractor
      (PaperLib.Dynamics.isParametricFlow_id Unit) hθ.isParametricFlow hA_attr,
    (hcf.2.2 (fun ω ↦ {g ω}) hA_attr).symm, ⟨0, 1, fun heq ↦ ?_⟩⟩
  have hmem : g 1 ∈ ({g 0} : Set ℝ) := heq ▸ mem_singleton (g 1)
  rw [mem_singleton_iff] at hmem; norm_num [g] at hmem

/-- Negative continuous-time witness: `φ t ω x = Real.exp t * x` admits no pullback attractor. -/
theorem not_exists_pullbackAttractor_expExpanding :
    let θ : ℝ → Unit → Unit := fun _ ω ↦ ω
    let φ : ℝ≥0 → Unit → ℝ → ℝ := fun t _ x ↦ Real.exp (t : ℝ) * x
    let 𝒟 : Set (Unit → Unit → Set ℝ) := temperedRandomFamilyUniverse θ (0 : ℝ)
    ¬ ∃ A : Unit → Unit → Set ℝ, PaperLib.Dynamics.IsPullbackAttractor (Measure.dirac ())
      (fun (_ : ℝ) (u : Unit) ↦ u) θ (fun t _ ω x ↦ φ t ω x) 𝒟 A := by
  intro θ φ 𝒟 ⟨A, hA⟩
  let D : Unit → Unit → Set ℝ := fun _ _ ↦ ({0, 1} : Set ℝ)
  have hD_mem : D ∈ 𝒟 := mem_temperedRandomFamilyUniverse_iff.mpr
    ⟨fun _ ↦ ⟨0, by simp [D]⟩, fun _ ↦ 1, isTemperedRadius_const θ 1, fun _ x hx ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; rcases hx with rfl | rfl <;> norm_num⟩
  obtain ⟨R, hR⟩ := (hA.isCompact () ()).isBounded.subset_closedBall 0
  have h_lb (t : ℝ≥0) : ENNReal.ofReal (Real.exp (t : ℝ) - R) ≤
      Metric.hausdorffESemidist (φ t () '' D () ()) (A () ()) := le_trans (Metric.le_infEDist.mpr
    fun a ha ↦ by rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal (by
      have haR : |a| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR ha
      linarith [le_abs_self (Real.exp (t : ℝ) - a), le_abs_self a]))
    (Metric.infEDist_le_hausdorffESemidist ⟨1, by simp [D], by simp [φ]⟩)
  obtain ⟨t, ht⟩ := ((ENNReal.tendsto_nhds_zero.mp (hA.attracts hD_mem () ()) 1 zero_lt_one).and
    (eventually_ge_atTop (⟨max (Real.log (R + 2)) 0, le_max_right _ _⟩ : ℝ≥0))).exists
  have h0 : (0 : ℝ) ≤ R := let ⟨a, ha⟩ := hA.isNullMeasurableRandomSet.nonempty () ()
    (abs_nonneg a).trans (by simpa [Metric.mem_closedBall, Real.dist_eq] using hR ha)
  have hexp : R + 2 ≤ Real.exp (t : ℝ) := by
    simpa [Real.exp_log (by linarith : 0 < R + 2)] using
      Real.exp_le_exp.mpr (le_trans (le_max_left _ _) (NNReal.coe_le_coe.mpr ht.2))
  exact not_lt_of_ge ((h_lb t).trans ht.1)
    (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))

end CrauelFlandoli

/-! ### 3. Random Contraction Cocycle Unique Stationary Point -/

section RandomContraction

variable {Ω X : Type*}

/-- Pullback limit point `x*(ω) = lim_{n → ∞} φ n (θ⁻¹^[n] ω) x₀`. -/
noncomputable def contractionPullbackPoint [MeasurableSpace Ω] [TopologicalSpace X] [Nonempty X]
    (θ : Ω ≃ᵐ Ω) (φ : ℕ → Ω → X → X) (x₀ : X) (ω : Ω) : X :=
  limUnder atTop (fun n : ℕ ↦ φ n (θ.symm^[n] ω) x₀)

/-- Definitional equality unfolding `contractionPullbackPoint`. -/
lemma contractionPullbackPoint_def [MeasurableSpace Ω] [TopologicalSpace X] [Nonempty X]
    (θ : Ω ≃ᵐ Ω) (φ : ℕ → Ω → X → X) (x₀ : X) (ω : Ω) :
    contractionPullbackPoint θ φ x₀ ω =
      limUnder atTop (fun n : ℕ ↦ φ n (θ.symm^[n] ω) x₀) := by rfl

private lemma iterate_contraction_dist_le [PseudoMetricSpace X] (θ : Ω → Ω) (φ : ℕ → Ω → X → X)
    (h0 : ∀ ω x, φ 0 ω x = x) (hadd : ∀ n m ω x, φ (n + m) ω x = φ n (θ^[m] ω) (φ m ω x))
    {r : ℝ} (hr0 : 0 ≤ r) (hcontr : ∀ ω x y, dist (φ 1 ω x) (φ 1 ω y) ≤ r * dist x y)
    (n : ℕ) (ω : Ω) (x y : X) : dist (φ n ω x) (φ n ω y) ≤ r ^ n * dist x y := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hstep (z : X) : φ (n + 1) ω z = φ 1 (θ^[n] ω) (φ n ω z) := by
      simpa [Nat.add_comm] using hadd 1 n ω z
    rw [hstep x, hstep y, pow_succ', mul_assoc]
    exact (hcontr (θ^[n] ω) (φ n ω x) (φ n ω y)).trans (mul_le_mul_of_nonneg_left ih hr0)

private lemma iterate_apply_symm_cancel [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) (n : ℕ) (ω : Ω) :
    θ^[n] (θ.symm^[n] ω) = ω := by
  induction n generalizing ω with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, θ.apply_symm_apply]

private lemma cocycle_stat_iterate (θ : Ω → Ω) (φ : ℕ → Ω → X → X)
    (h0 : ∀ ω x, φ 0 ω x = x) (hadd : ∀ n m ω x, φ (n + m) ω x = φ n (θ^[m] ω) (φ m ω x))
    {u : Ω → X} (hu : ∀ ω, u (θ ω) = φ 1 ω (u ω)) (n : ℕ) (ω : Ω) :
    φ n ω (u ω) = u (θ^[n] ω) := by
  induction n with
  | zero => exact h0 ω (u ω)
  | succ n ih =>
    rw [show n + 1 = 1 + n by omega, hadd 1 n ω (u ω), ih, ← hu (θ^[n] ω), Nat.add_comm 1 n,
      Function.iterate_succ_apply']

/-- **Banach Pullback Fixed-Point Theorem for Random Contraction Cocycles** on general measurable
automorphisms `θ : Ω ≃ᵐ Ω` and nonempty complete metric Borel spaces `X`. -/
theorem randomContractionCocycle_uniqueStationaryPt
    {Ω X : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [CompleteSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (θ : Ω ≃ᵐ Ω) (φ : ℕ → Ω → X → X)
    (h0 : ∀ ω x, φ 0 ω x = x) (hadd : ∀ n m ω x, φ (n + m) ω x = φ n (θ^[m] ω) (φ m ω x))
    (hmeas : ∀ n x, Measurable (fun ω ↦ φ n ω x)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontr : ∀ ω x y, dist (φ 1 ω x) (φ 1 ω y) ≤ r * dist x y) (x₀ : X)
    (hsummable : ∀ ω, Summable (fun n : ℕ ↦ r ^ n * dist x₀ (φ 1 (θ.symm^[n + 1] ω) x₀))) :
    let xStar : Ω → X := contractionPullbackPoint θ φ x₀
    (∀ (ω : Ω) (x : X), Tendsto (fun n : ℕ ↦ φ n (θ.symm^[n] ω) x) atTop (𝓝 (xStar ω))) ∧
    Measurable xStar ∧ (∀ ω, xStar (θ ω) = φ 1 ω (xStar ω)) ∧
    (∀ (n : ℕ) (ω : Ω), φ n ω (xStar ω) = xStar (θ^[n] ω)) ∧
    (∀ ω, Tendsto (fun n : ℕ ↦ r ^ n * dist (xStar (θ.symm^[n] ω)) x₀) atTop (𝓝 0)) ∧
    (∀ u : Ω → X, (∀ ω, u (θ ω) = φ 1 ω (u ω)) →
      (∀ ω, Tendsto (fun n : ℕ ↦ r ^ n * dist (u (θ.symm^[n] ω)) x₀) atTop (𝓝 0)) → u = xStar) ∧
    (∀ ω, IsCompact ({xStar ω} : Set X) ∧ ({xStar ω} : Set X).Nonempty) ∧
    (∀ (n : ℕ) (ω : Ω), φ n ω '' ({xStar ω} : Set X) = {xStar (θ^[n] ω)}) ∧
    (∀ (ω : Ω) (B : Set X), B.Nonempty → Bornology.IsBounded B →
      Tendsto (fun n ↦ Metric.hausdorffESemidist
        (φ n (θ.symm^[n] ω) '' B) ({xStar ω} : Set X)) atTop (𝓝 0)) ∧
    (∀ (A : Ω → Set X), (∀ ω, (A ω).Nonempty) → (∀ ω, φ 1 ω '' A ω = A (θ ω)) →
      (∀ ω, ∃ b : ℕ → ℝ, (∀ n, ∀ y ∈ A (θ.symm^[n] ω), dist y x₀ ≤ b n) ∧
        Tendsto (fun n ↦ r ^ n * b n) atTop (𝓝 0)) → ∀ ω, A ω = {xStar ω}) := by
  intro xStar
  -- Step 1: Establish pullback Cauchy convergence from `x₀` and arbitrary starting point `x`.
  have hcn := iterate_contraction_dist_le θ φ h0 hadd hr0 hcontr
  have hstep_dist (ω : Ω) (n : ℕ) :
      dist (φ n (θ.symm^[n] ω) x₀) (φ (n + 1) (θ.symm^[n + 1] ω) x₀) ≤
        r ^ n * dist x₀ (φ 1 (θ.symm^[n + 1] ω) x₀) := by
    rw [hadd n 1 (θ.symm^[n + 1] ω) x₀, show θ^[1] (θ.symm^[n + 1] ω) = θ.symm^[n] ω by
      simp [Function.iterate_succ_apply', θ.apply_symm_apply]]
    exact hcn n (θ.symm^[n] ω) x₀ _
  have hx0_lim (ω : Ω) : Tendsto (fun n : ℕ ↦ φ n (θ.symm^[n] ω) x₀) atTop (𝓝 (xStar ω)) := by
    obtain ⟨_, hy⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable _ (hstep_dist ω) (hsummable ω))
    dsimp [xStar]; rwa [contractionPullbackPoint_def, hy.limUnder_eq]
  have hx_lim (ω : Ω) (x : X) :
      Tendsto (fun n : ℕ ↦ φ n (θ.symm^[n] ω) x) atTop (𝓝 (xStar ω)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_triangle _ (φ n (θ.symm^[n] ω) x₀) _) (by
        have hrn := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (dist x x₀)
        simpa using (squeeze_zero (fun _ ↦ dist_nonneg)
          (fun n ↦ hcn n (θ.symm^[n] ω) x x₀) (by simpa using hrn)).add
          (tendsto_iff_dist_tendsto_zero.mp (hx0_lim ω))))
  -- Step 2: Deduce stationarity `xStar (θ ω) = φ 1 ω (xStar ω)` and its iterates.
  have hstat (ω : Ω) : xStar (θ ω) = φ 1 ω (xStar ω) := by
    let r' : ℝ≥0 := ⟨r, hr0⟩
    have hlip : LipschitzWith r' (φ 1 ω) := fun x y ↦ by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul r'.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (hcontr ω x y)
    refine tendsto_nhds_unique ((hx0_lim (θ ω)).comp (tendsto_add_atTop_nat 1))
      (((hlip.continuous.tendsto _).comp (hx0_lim ω)).congr fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Function.iterate_succ_apply, θ.symm_apply_apply, show n + 1 = 1 + n by omega,
      hadd 1 n (θ.symm^[n] ω) x₀, iterate_apply_symm_cancel]
  have hstat_n := cocycle_stat_iterate θ φ h0 hadd hstat
  -- Step 3: Prove tempered growth and uniqueness among tempered stationary points.
  have htempered (ω : Ω) :
      Tendsto (fun n ↦ r ^ n * dist (xStar (θ.symm^[n] ω)) x₀) atTop (𝓝 0) := by
    let f : ℕ → ℝ := fun m ↦ r ^ m * dist x₀ (φ 1 (θ.symm^[m + 1] ω) x₀)
    have hle (k : ℕ) : r ^ k * dist (xStar (θ.symm^[k] ω)) x₀ ≤ ∑' m : ℕ, f (m + k) := by
      have hts := dist_le_tsum_of_dist_le_of_tendsto₀ _ (hstep_dist (θ.symm^[k] ω)) (hsummable _)
        (hx0_lim _)
      simp only [h0] at hts; rw [dist_comm]
      refine (mul_le_mul_of_nonneg_left hts (pow_nonneg hr0 k)).trans_eq
        (tsum_mul_left.symm.trans (tsum_congr fun m ↦ ?_))
      have hiter : θ.symm^[m] (θ.symm (θ.symm^[k] ω)) = θ.symm^[m + k] (θ.symm ω) := by
        rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply,
          show m + 1 + k = m + k + 1 by omega, Function.iterate_succ_apply]
      dsimp [f]; rw [hiter, ← mul_assoc, pow_add, mul_comm (r ^ m) (r ^ k)]
    refine squeeze_zero (fun k ↦ mul_nonneg (pow_nonneg hr0 k) dist_nonneg) hle ?_
    rw [show (fun k ↦ ∑' m, f (m + k)) = fun k ↦ (∑' m, f m) - ∑ m ∈ Finset.range k, f m from
      funext fun k ↦ eq_sub_of_add_eq' ((hsummable ω).sum_add_tsum_nat_add k)]
    simpa only [sub_self, f] using
      (tendsto_const_nhds (x := ∑' m, f m)).sub (hsummable ω).hasSum.tendsto_sum_nat
  have huniq_pt (u : Ω → X) (hu_stat : ∀ ω, u (θ ω) = φ 1 ω (u ω))
      (hu_temp : ∀ ω, Tendsto (fun n ↦ r ^ n * dist (u (θ.symm^[n] ω)) x₀) atTop (𝓝 0)) :
      u = xStar := funext fun ω ↦ tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.mpr (by
    simpa [dist_comm] using squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by
      conv_lhs => arg 1; rw [← iterate_apply_symm_cancel θ n ω,
        ← cocycle_stat_iterate θ φ h0 hadd hu_stat n (θ.symm^[n] ω)]
      exact hcn n _ _ x₀) (hu_temp ω))) (hx0_lim ω)
  -- Step 4: Prove pullback attraction of bounded sets and uniqueness of tempered invariant sets.
  have hattr (ω : Ω) (B : Set X) (_ : B.Nonempty) (hBbdd : Bornology.IsBounded B) :
      Tendsto (fun n ↦ Metric.hausdorffESemidist (φ n (θ.symm^[n] ω) '' B)
        ({xStar ω} : Set X)) atTop (𝓝 0) := by
    obtain ⟨R, hR⟩ := hBbdd.subset_closedBall x₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp (by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (max R 0)).add
          (tendsto_iff_dist_tendsto_zero.mp (hx0_lim ω))))
      (Filter.Eventually.of_forall fun _ ↦ zero_le)
      (Filter.Eventually.of_forall fun n ↦
        Metric.hausdorffESemidist_le_iff.mpr fun _ ⟨y, hy, hy_eq⟩ ↦ by
          subst hy_eq; rw [Metric.infEDist_singleton, edist_dist]
          refine ENNReal.ofReal_le_ofReal ((dist_triangle _ (φ n (θ.symm^[n] ω) x₀) _).trans ?_)
          exact add_le_add ((hcn n _ y x₀).trans (mul_le_mul_of_nonneg_left
            ((Metric.mem_closedBall.mp (hR hy)).trans (le_max_left R 0)) (pow_nonneg hr0 n)))
            le_rfl)
  have huniq_set (A : Ω → Set X) (hAne : ∀ ω, (A ω).Nonempty)
      (hAinv : ∀ ω, φ 1 ω '' A ω = A (θ ω))
      (hAtemp : ∀ ω, ∃ b : ℕ → ℝ, (∀ n, ∀ y ∈ A (θ.symm^[n] ω), dist y x₀ ≤ b n) ∧
        Tendsto (fun n ↦ r ^ n * b n) atTop (𝓝 0)) (ω : Ω) : A ω = {xStar ω} := by
    have hAinv_n (n : ℕ) (ω' : Ω) : φ n ω' '' A ω' = A (θ^[n] ω') := by
      induction n generalizing ω' with
      | zero => ext y; simp [h0]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← hAinv _, ← ih ω', ← Set.image_comp]
        exact Set.image_congr fun z _ ↦ by simpa [Nat.add_comm] using hadd 1 n ω' z
    obtain ⟨b, hb_bound, hb_lim⟩ := hAtemp ω
    have hall (z : X) (hz : z ∈ A ω) : z = xStar ω := tendsto_nhds_unique
      (tendsto_iff_dist_tendsto_zero.mpr (by
        simpa [dist_comm] using squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by
          have hz' : z ∈ φ n (θ.symm^[n] ω) '' A (θ.symm^[n] ω) := by
            rw [hAinv_n, iterate_apply_symm_cancel]; exact hz
          obtain ⟨y, hyA, rfl⟩ := hz'
          exact (hcn n _ y x₀).trans (mul_le_mul_of_nonneg_left (hb_bound n y hyA)
            (pow_nonneg hr0 n))) hb_lim)) (hx0_lim ω)
    obtain ⟨z, hz⟩ := hAne ω
    exact Set.Subset.antisymm (fun y hy ↦ (hall y hy) ▸ Set.mem_singleton (xStar ω))
      (fun y hy ↦ Set.mem_singleton_iff.mp hy ▸ (hall z hz) ▸ hz)
  -- Step 5: Assemble all ten properties, including measurability as a pointwise limit.
  exact ⟨hx_lim, measurable_of_tendsto_metrizable
      (fun n ↦ (hmeas n x₀).comp (θ.symm.measurable.iterate n)) (tendsto_pi_nhds.mpr hx0_lim),
    hstat, hstat_n, htempered, huniq_pt, fun ω ↦ ⟨isCompact_singleton, singleton_nonempty _⟩,
    fun n ω ↦ by simp [hstat_n n ω], hattr, huniq_set⟩

/-- Bounded one-step displacement case of `randomContractionCocycle_uniqueStationaryPt`. -/
theorem randomContractionCocycle_uniqueStationaryPt_of_bounded
    {Ω X : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [CompleteSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (θ : Ω ≃ᵐ Ω) (φ : ℕ → Ω → X → X)
    (h0 : ∀ ω x, φ 0 ω x = x) (hadd : ∀ n m ω x, φ (n + m) ω x = φ n (θ^[m] ω) (φ m ω x))
    (hmeas : ∀ n x, Measurable (fun ω ↦ φ n ω x)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontr : ∀ ω x y, dist (φ 1 ω x) (φ 1 ω y) ≤ r * dist x y)
    (x₀ : X) {C : ℝ} (hbdd : ∀ ω, dist x₀ (φ 1 ω x₀) ≤ C) :
    let xStar : Ω → X := contractionPullbackPoint θ φ x₀
    (∀ ω, xStar (θ ω) = φ 1 ω (xStar ω)) ∧ Measurable xStar ∧
    (∀ u : Ω → X, (∀ ω, u (θ ω) = φ 1 ω (u ω)) → (∃ M : ℝ, ∀ ω, dist (u ω) x₀ ≤ M) →
      u = xStar) := by
  have hmain := randomContractionCocycle_uniqueStationaryPt θ φ h0 hadd hmeas hr0 hr1 hcontr x₀
    fun ω ↦ Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hr0 n) dist_nonneg)
      (fun n ↦ mul_le_mul_of_nonneg_left (hbdd _) (pow_nonneg hr0 n))
      ((summable_geometric_of_lt_one hr0 hr1).mul_right C)
  exact ⟨hmain.2.2.1, hmain.2.1, fun u hu ⟨M, hM⟩ ↦ hmain.2.2.2.2.2.1 u hu fun ω ↦
    squeeze_zero (fun n ↦ mul_nonneg (pow_nonneg hr0 n) dist_nonneg)
      (fun n ↦ mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left M 0)) (pow_nonneg hr0 n))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (max M 0))⟩

/-- Discrete affine contraction cocycle `φ (n + 1) ω x = r * φ n ω x + f (θ^[n] ω)`. -/
def affineContractionCocycle (θ : Ω → Ω) (f : Ω → ℝ) (r : ℝ) : ℕ → Ω → ℝ → ℝ
  | 0, _, x => x
  | n + 1, ω, x => r * affineContractionCocycle θ f r n ω x + f (θ^[n] ω)

/-- Base case `n = 0` of `affineContractionCocycle`. -/
@[simp, grind =]
lemma affineContractionCocycle_zero (θ : Ω → Ω) (f : Ω → ℝ) (r : ℝ) (ω : Ω) (x : ℝ) :
    affineContractionCocycle θ f r 0 ω x = x := by rfl

/-- Step identity for `affineContractionCocycle`. -/
@[simp, grind =]
lemma affineContractionCocycle_succ (θ : Ω → Ω) (f : Ω → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) (x : ℝ) :
    affineContractionCocycle θ f r (n + 1) ω x =
      r * affineContractionCocycle θ f r n ω x + f (θ^[n] ω) := by rfl

private lemma affineContractionCocycle_add (θ : Ω → Ω) (f : Ω → ℝ) (r : ℝ) (n m : ℕ)
    (ω : Ω) (x : ℝ) : affineContractionCocycle θ f r (n + m) ω x =
      affineContractionCocycle θ f r n (θ^[m] ω) (affineContractionCocycle θ f r m ω x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, affineContractionCocycle_succ, ih, affineContractionCocycle_succ,
      Function.iterate_add_apply]

/-- Positive nontrivial witness: over the integer shift `θ = (· + 1)` on `ℤ` with bounded
forcing `f n = if 0 ≤ n then 1 else 0` and contraction rate `1 / 2`, `x* (-1) = 0 ≠ 1 = x* 1`. -/
theorem exists_nontrivial_randomContractionCocycle_stationaryPt :
    let θ : ℤ ≃ᵐ ℤ := { toEquiv := Equiv.addRight (1 : ℤ)
                        measurable_toFun := fun _ _ ↦ MeasurableSet.of_discrete
                        measurable_invFun := fun _ _ ↦ MeasurableSet.of_discrete }
    let f : ℤ → ℝ := fun n ↦ if 0 ≤ n then 1 else 0
    let φ : ℕ → ℤ → ℝ → ℝ := affineContractionCocycle θ f (1 / 2)
    let xStar : ℤ → ℝ := contractionPullbackPoint θ φ 0
    (∀ n, xStar (θ n) = φ 1 n (xStar n)) ∧ xStar (-1) = 0 ∧ xStar 1 = 1 := by
  intro θ f φ xStar
  have hcontr (n : ℤ) (x y : ℝ) : dist (φ 1 n x) (φ 1 n y) ≤ (1 / 2 : ℝ) * dist x y := by
    simp [φ, Real.dist_eq, ← mul_sub, abs_mul]
  have hbdd (n : ℤ) : dist (0 : ℝ) (φ 1 n 0) ≤ 1 := by
    simp only [φ, affineContractionCocycle_succ, affineContractionCocycle_zero, mul_zero, zero_add,
      Function.iterate_zero, id_eq, Real.dist_eq, zero_sub, abs_neg]
    dsimp [f]; split_ifs <;> norm_num
  have hsymm_k : ∀ (k : ℕ) (n : ℤ), θ.symm^[k] n = n - k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      intro n; rw [Function.iterate_succ_apply', ih]; change (n - k) - 1 = _; omega
  have hfwd_k : ∀ (k : ℕ) (n : ℤ), θ^[k] n = n + k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      intro n; rw [Function.iterate_succ_apply', ih]; change (n + k) + 1 = _; omega
  have hzero_aux (m : ℕ) (n : ℤ) (hn : n + (m : ℤ) ≤ 0) :
      affineContractionCocycle θ f (1 / 2) m n 0 = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [affineContractionCocycle_succ, ih (by omega), mul_zero, zero_add, hfwd_k]
      dsimp [f]; rw [ite_eq_right_iff.mpr fun _ ↦ by omega]
  have hmain := randomContractionCocycle_uniqueStationaryPt θ φ (fun _ _ ↦ rfl)
    (affineContractionCocycle_add θ f (1 / 2)) (fun _ _ _ _ ↦ MeasurableSet.of_discrete)
    (by norm_num) (by norm_num) hcontr 0 fun _ ↦
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) dist_nonneg)
        (fun _ ↦ mul_le_mul_of_nonneg_left (hbdd _) (by positivity))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right 1)
  have hxneg : xStar (-1) = 0 := tendsto_nhds_unique (hmain.1 (-1) 0)
    (tendsto_const_nhds.congr fun k ↦ (hzero_aux k (θ.symm^[k] (-1)) (by rw [hsymm_k]; omega)).symm)
  have hxpos : xStar 1 = 1 := tendsto_nhds_unique ((hmain.1 1 0).comp (tendsto_add_atTop_nat 1))
    (tendsto_const_nhds.congr fun k ↦ by
      have hprev := hzero_aux k (θ.symm^[k + 1] 1) (by rw [hsymm_k]; omega)
      change _ = affineContractionCocycle θ f (1 / 2) (k + 1) (θ.symm^[k + 1] 1) 0
      rw [affineContractionCocycle_succ, hprev, mul_zero, zero_add, hfwd_k, hsymm_k]
      dsimp [f]; rw [ite_eq_left_iff.mpr fun _ ↦ by omega])
  exact ⟨hmain.2.2.1, hxneg, hxpos⟩

/-- Negative witness when `r = 1`: `φ n ω x = x` admits distinct bounded stationary points. -/
theorem not_unique_stationaryPt_of_rate_one :
    let θ : Unit ≃ᵐ Unit := MeasurableEquiv.refl Unit
    let φ : ℕ → Unit → ℝ → ℝ := fun _ _ x ↦ x
    (∀ ω x y, dist (φ 1 ω x) (φ 1 ω y) ≤ (1 : ℝ) * dist x y) ∧
    ∃ u₁ u₂ : Unit → ℝ, Measurable u₁ ∧ Measurable u₂ ∧
      (∀ ω, u₁ (θ ω) = φ 1 ω (u₁ ω)) ∧ (∀ ω, u₂ (θ ω) = φ 1 ω (u₂ ω)) ∧ u₁ ≠ u₂ :=
  ⟨fun _ x y ↦ by simp, fun _ ↦ 0, fun _ ↦ 1, measurable_const, measurable_const,
    fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ zero_ne_one (congr_fun h ())⟩

end RandomContraction

end PaperLib.Dynamics.Random
