/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicDirichlet.Defs
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Diffusion.PathSpaceDuhamel
public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import PaperLib.Probability.RandomMatrixUniversality.BulkCorrelation
public import PaperLib.Probability.RandomMeasure.VagueConvergence

import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dyson Diffusion State Spaces, $\varepsilon$-Chambers, Labeling Maps, and Sine$_2$ Point Fields

Canonical standard Lean axioms carriers, measurable projections, chamber geometry, labeling
equivalences, and determinantal point-field predicates for infinite-dimensional Dyson Brownian
motion on the real line:

1. **Ordered $\mathbb{Z}$-configurations and finite-particle/tail splits**:
   `PaperLib.ProbabilityTheory.OrderedZSeq` ($\mathbb{R}_<^\mathbb{Z}$, proved Polish and
   standard Borel), finite inner indices `PaperLib.ProbabilityTheory.InnerIdx m`, outer tail
   indices `PaperLib.ProbabilityTheory.OuterIdx m`, ordered inner Euclidean chamber
   `PaperLib.ProbabilityTheory.InnerOrdered m` (open and convex inside
   `EuclideanSpace ℝ (InnerIdx m)`), conditional chamber
   `PaperLib.ProbabilityTheory.innerChamber m y`, canonical time-0 sign chamber
   `PaperLib.ProbabilityTheory.labelZeroChamber m`, and
   `PaperLib.ProbabilityTheory.OuterOrdered m`.
2. **Continuous path spaces, coordinate projections, and $\varepsilon$-chambers**:
   Polish path spaces `PaperLib.ProbabilityTheory.OrderedZPath`,
   `PaperLib.ProbabilityTheory.InnerOrderedPath m`, and
   `PaperLib.ProbabilityTheory.OuterOrderedPath m`, coordinate projections (`pathInnerProj`,
   `pathOuterProj`, `pathInnerEval`, `pathOuterEval`, `pathOuterFinEval`), closed
   $\varepsilon$-chambers `PaperLib.ProbabilityTheory.epsChamber`, open bounded smoothed-time
   extensions `PaperLib.ProbabilityTheory.epsChamberOpen`, convex-slice forward-path reachability
   inside `epsChamberOpen`, and monotone exhaustion of `innerChamber` as $\varepsilon \downarrow 0$.
3. **Unlabeled configurations, canonical $\mathbb{Z}$-labeling, and $\mathrm{sine}_2$ point
   fields** (in companion modules): two-sided infinite simple configurations
   `PaperLib.ProbabilityTheory.twoSidedInfiniteConfig`, locally finite ordered sequences,
   measurable bijection `PaperLib.ProbabilityTheory.canonicalLabel` /
   `PaperLib.ProbabilityTheory.unlabelConfig` (with partial unlabeling
   `PaperLib.ProbabilityTheory.partialUnlabel` and
   `PaperLib.ProbabilityTheory.partialUnlabelPath`), density-box exhaustion
   `PaperLib.ProbabilityTheory.configDensityBox`, and the $\theta$-scaled sine kernel
   `PaperLib.ProbabilityTheory.sineKernelScaled` (specializing to `BulkCorrelation.sineKernel` at
   `θ = π / √2`) and `PaperLib.ProbabilityTheory.IsSine2PointField θ μ`.

## Main declarations

* `PaperLib.ProbabilityTheory.OrderedZSeq`, `PaperLib.ProbabilityTheory.InnerIdx`,
  `PaperLib.ProbabilityTheory.OuterIdx`, `PaperLib.ProbabilityTheory.innerRestrict`,
  `PaperLib.ProbabilityTheory.outerRestrict`, `PaperLib.ProbabilityTheory.InnerOrdered`,
  `PaperLib.ProbabilityTheory.OuterOrdered`, `PaperLib.ProbabilityTheory.innerChamber`,
  `PaperLib.ProbabilityTheory.labelZeroChamber`.
* `PaperLib.ProbabilityTheory.OrderedZPath`, `PaperLib.ProbabilityTheory.InnerOrderedPath`,
  `PaperLib.ProbabilityTheory.OuterOrderedPath`, `PaperLib.ProbabilityTheory.pathInnerProj`,
  `PaperLib.ProbabilityTheory.pathOuterProj`, `PaperLib.ProbabilityTheory.pathInnerEval`,
  `PaperLib.ProbabilityTheory.pathOuterEval`, `PaperLib.ProbabilityTheory.pathOuterFinEval`,
  `PaperLib.ProbabilityTheory.epsChamber`, `PaperLib.ProbabilityTheory.epsChamberOpen`.

## References

* F. J. Dyson, *A Brownian-Motion Model for the Eigenvalues of a Random Matrix*, J. Math. Phys.
  **3** (1962), 1191–1198, DOI: `10.1063/1.1703862`.
* H. Osada, *Infinite-dimensional stochastic differential equations related to random matrices*,
  Probab. Theory Relat. Fields **153** (2012), 471–509, DOI: `10.1007/s00440-011-0352-9`.
* H. Osada, *Interacting Brownian motions in infinite dimensions with logarithmic interaction
  potentials*, Ann. Probab. **41** (2013), 1–49, DOI: `10.1214/11-aop736`.
* G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2009), DOI: `10.1017/cbo9780511801334`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti.PDE
  TopologicalSpace Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Ordered $\mathbb{Z}$-Configurations, Inner/Outer Splitting, and Chambers -/

section OrderedSequences

/-- Space `\mathbb{R}_<^\mathbb{Z}` of strictly increasing bi-infinite real sequences. -/
abbrev OrderedZSeq : Type := { s : ℤ → ℝ // StrictMono s }

/-- Extensionality for `OrderedZSeq`. -/
@[ext]
theorem OrderedZSeq.ext {s₁ s₂ : OrderedZSeq} (h : ∀ i : ℤ, s₁.1 i = s₂.1 i) : s₁ = s₂ :=
  Subtype.ext (funext h)

private lemma strictMono_int_iff_lt_succ {s : ℤ → ℝ} :
    StrictMono s ↔ ∀ i : ℤ, s i < s (i + 1) := by
  refine ⟨fun h i ↦ h (Int.lt_add_one_iff.mpr le_rfl), fun h i j hij ↦ ?_⟩
  obtain ⟨k, hk⟩ := Int.exists_add_of_le (Int.add_one_le_iff.mpr hij)
  have hj : j = i + 1 + (k : ℤ) := by omega
  rw [hj]
  clear hij hk hj
  induction k with
  | zero => simpa using h i
  | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (h (i + 1 + n))

/-- `{s : ℤ → ℝ | StrictMono s}` is a `Gδ` subset of `ℤ → ℝ`. -/
theorem isGδ_strictMono_int : IsGδ { s : ℤ → ℝ | StrictMono s } := by
  have heq : { s : ℤ → ℝ | StrictMono s } = ⋂ i : ℤ, { s : ℤ → ℝ | s i < s (i + 1) } := by
    ext s
    simp [strictMono_int_iff_lt_succ]
  rw [heq]
  refine IsGδ.iInter fun i ↦ ?_
  exact (isOpen_lt (continuous_apply i) (continuous_apply (i + 1))).isGδ

/-- `OrderedZSeq` is a Polish space under the product topology inherited from `ℤ → ℝ`. -/
instance instPolishSpaceOrderedZSeq : PolishSpace OrderedZSeq :=
  isGδ_strictMono_int.polishSpace

/-- `OrderedZSeq` is a standard Borel space. -/
instance instStandardBorelSpaceOrderedZSeq : StandardBorelSpace OrderedZSeq :=
  inferInstance

/-- Finite index set `{ i : ℤ // |i| < m }` of inner particles. -/
abbrev InnerIdx (m : ℕ) : Type := { i : ℤ // |i| < (m : ℤ) }

/-- Cofinite index set `{ i : ℤ // m ≤ |i| }` of exterior particles. -/
abbrev OuterIdx (m : ℕ) : Type := { i : ℤ // (m : ℤ) ≤ |i| }

/-- Explicit `Fintype` instance on `InnerIdx m` via `Finset.Ioo (-m) m`. -/
instance instFintypeInnerIdx (m : ℕ) : Fintype (InnerIdx m) :=
  Fintype.subtype (Finset.Ioo (-(m : ℤ)) (m : ℤ)) fun i ↦ by
    simp only [Finset.mem_Ioo, abs_lt]

/-- `InnerIdx m` is nonempty whenever `1 ≤ m`. -/
theorem nonempty_innerIdx {m : ℕ} (hm : 1 ≤ m) : Nonempty (InnerIdx m) :=
  ⟨⟨0, by simp; omega⟩⟩

/-- Inner coordinate restriction `(x^i)_{|i| < m}` into `EuclideanSpace ℝ (InnerIdx m)`. -/
@[expose] def innerRestrict (m : ℕ) (x : ℤ → ℝ) : EuclideanSpace ℝ (InnerIdx m) :=
  WithLp.toLp 2 fun i ↦ x i.1

/-- Definitional unfolding of `innerRestrict`. -/
theorem innerRestrict_def (m : ℕ) (x : ℤ → ℝ) :
    innerRestrict m x = WithLp.toLp 2 fun i ↦ x i.1 := rfl

/-- Coordinate evaluation of `innerRestrict`. -/
@[simp, grind =]
theorem innerRestrict_apply (m : ℕ) (x : ℤ → ℝ) (i : InnerIdx m) :
    innerRestrict m x i = x i.1 := rfl

/-- Continuity of `innerRestrict m : (ℤ → ℝ) → EuclideanSpace ℝ (InnerIdx m)`. -/
@[fun_prop]
theorem continuous_innerRestrict (m : ℕ) : Continuous (innerRestrict m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : InnerIdx m ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_apply i.1)

/-- Measurability of `innerRestrict m`. -/
@[fun_prop]
theorem measurable_innerRestrict (m : ℕ) : Measurable (innerRestrict m) :=
  (continuous_innerRestrict m).measurable

/-- Outer coordinate restriction `(x^i)_{|i| ≥ m}` into `OuterIdx m → ℝ`. -/
@[expose] def outerRestrict (m : ℕ) (x : ℤ → ℝ) : OuterIdx m → ℝ :=
  fun i ↦ x i.1

/-- Definitional unfolding of `outerRestrict`. -/
theorem outerRestrict_def (m : ℕ) (x : ℤ → ℝ) :
    outerRestrict m x = fun i ↦ x i.1 := rfl

/-- Coordinate evaluation of `outerRestrict`. -/
@[simp, grind =]
theorem outerRestrict_apply (m : ℕ) (x : ℤ → ℝ) (i : OuterIdx m) :
    outerRestrict m x i = x i.1 := rfl

/-- Continuity of `outerRestrict m : (ℤ → ℝ) → (OuterIdx m → ℝ)`. -/
@[fun_prop]
theorem continuous_outerRestrict (m : ℕ) : Continuous (outerRestrict m) :=
  continuous_pi fun i ↦ continuous_apply i.1

/-- Measurability of `outerRestrict m`. -/
@[fun_prop]
theorem measurable_outerRestrict (m : ℕ) : Measurable (outerRestrict m) :=
  (continuous_outerRestrict m).measurable

/-- Strictly ordered inner Weyl chamber `\mathbb{R}_<^m ⊆ EuclideanSpace ℝ (InnerIdx m)`. -/
@[expose] def InnerOrdered (m : ℕ) : Set (EuclideanSpace ℝ (InnerIdx m)) :=
  { x | ∀ i j : InnerIdx m, i.1 < j.1 → x i < x j }

/-- Definitional unfolding of `InnerOrdered`. -/
theorem innerOrdered_def (m : ℕ) :
    InnerOrdered m =
      { x : EuclideanSpace ℝ (InnerIdx m) | ∀ i j : InnerIdx m, i.1 < j.1 → x i < x j } :=
  rfl

/-- Membership characterization for `InnerOrdered m`. -/
@[grind =]
theorem mem_innerOrdered_iff {m : ℕ} {x : EuclideanSpace ℝ (InnerIdx m)} :
    x ∈ InnerOrdered m ↔ ∀ i j : InnerIdx m, i.1 < j.1 → x i < x j := Iff.rfl

/-- `InnerOrdered m` is open in `EuclideanSpace ℝ (InnerIdx m)`. -/
theorem isOpen_innerOrdered (m : ℕ) : IsOpen (InnerOrdered m) := by
  have heq : InnerOrdered m =
      ⋂ p : { p : InnerIdx m × InnerIdx m // p.1.1 < p.2.1 },
        { x : EuclideanSpace ℝ (InnerIdx m) | x p.1.1 < x p.1.2 } := by
    ext x
    simp [InnerOrdered]
  rw [heq]
  refine isOpen_iInter_of_finite fun p ↦ isOpen_lt ?_ ?_ <;>
    exact (EuclideanSpace.proj _).continuous

/-- `InnerOrdered m` is convex in `EuclideanSpace ℝ (InnerIdx m)`. -/
theorem convex_innerOrdered (m : ℕ) : Convex ℝ (InnerOrdered m) := by
  intro x hx y hy a b ha hb hab i j hij
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy i j hij
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hx i j hij
    · exact add_lt_add (mul_lt_mul_of_pos_left (hx i j hij) ha_pos)
        (mul_lt_mul_of_pos_left (hy i j hij) hb_pos)

/-- `{x // x ∈ InnerOrdered m}` is a Polish space. -/
instance instPolishSpaceInnerOrdered (m : ℕ) :
    PolishSpace { x : EuclideanSpace ℝ (InnerIdx m) // x ∈ InnerOrdered m } :=
  (isOpen_innerOrdered m).polishSpace

/-- `{x // x ∈ InnerOrdered m}` is a standard Borel space. -/
instance instStandardBorelSpaceInnerOrdered (m : ℕ) :
    StandardBorelSpace { x : EuclideanSpace ℝ (InnerIdx m) // x ∈ InnerOrdered m } :=
  inferInstance

/-- Strictly ordered outer configuration set `\mathbb{R}_<^{m*} ⊆ OuterIdx m → ℝ`. -/
@[expose] def OuterOrdered (m : ℕ) : Set (OuterIdx m → ℝ) :=
  { y | ∀ i j : OuterIdx m, i.1 < j.1 → y i < y j }

/-- Definitional unfolding of `OuterOrdered`. -/
theorem outerOrdered_def (m : ℕ) :
    OuterOrdered m = { y : OuterIdx m → ℝ | ∀ i j : OuterIdx m, i.1 < j.1 → y i < y j } := rfl

/-- Membership characterization for `OuterOrdered m`. -/
@[grind =]
theorem mem_outerOrdered_iff {m : ℕ} {y : OuterIdx m → ℝ} :
    y ∈ OuterOrdered m ↔ ∀ i j : OuterIdx m, i.1 < j.1 → y i < y j := Iff.rfl

/-- `OuterOrdered m` is a `Gδ` subset of `OuterIdx m → ℝ`. -/
theorem isGδ_outerOrdered (m : ℕ) : IsGδ (OuterOrdered m) := by
  have heq : OuterOrdered m =
      ⋂ p : { p : OuterIdx m × OuterIdx m // p.1.1 < p.2.1 },
        { y : OuterIdx m → ℝ | y p.1.1 < y p.1.2 } := by
    ext y
    simp [OuterOrdered]
  rw [heq]
  exact IsGδ.iInter fun p ↦ (isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2)).isGδ

/-- `{y // y ∈ OuterOrdered m}` is a Polish space. -/
instance instPolishSpaceOuterOrdered (m : ℕ) :
    PolishSpace { y : OuterIdx m → ℝ // y ∈ OuterOrdered m } :=
  (isGδ_outerOrdered m).polishSpace

/-- `{y // y ∈ OuterOrdered m}` is a standard Borel space. -/
instance instStandardBorelSpaceOuterOrdered (m : ℕ) :
    StandardBorelSpace { y : OuterIdx m → ℝ // y ∈ OuterOrdered m } :=
  inferInstance

/-- Conditional open chamber `\mathbb{R}_<^m(y)` of inner particle configurations strictly between
the outer boundary coordinates `y(-m)` and `y(m)`. -/
@[expose] def innerChamber (m : ℕ) (y : OuterIdx m → ℝ) : Set (EuclideanSpace ℝ (InnerIdx m)) :=
  InnerOrdered m ∩
    if hm : 1 ≤ m then
      { x | y ⟨-(m : ℤ), by simp⟩ < x ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ ∧
        x ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ < y ⟨(m : ℤ), by simp⟩ }
    else Set.univ

/-- Definitional unfolding of `innerChamber`. -/
theorem innerChamber_def (m : ℕ) (y : OuterIdx m → ℝ) :
    innerChamber m y = InnerOrdered m ∩
      if hm : 1 ≤ m then
        { x | y ⟨-(m : ℤ), by simp⟩ < x ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ ∧
          x ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ < y ⟨(m : ℤ), by simp⟩ }
      else Set.univ := rfl

/-- Characterization of `innerChamber m y` when `1 ≤ m`. -/
@[grind =]
theorem mem_innerChamber_iff {m : ℕ} (hm : 1 ≤ m) {y : OuterIdx m → ℝ}
    {x : EuclideanSpace ℝ (InnerIdx m)} :
    x ∈ innerChamber m y ↔
      x ∈ InnerOrdered m ∧
        y ⟨-(m : ℤ), by simp⟩ < x ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ ∧
        x ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ < y ⟨(m : ℤ), by simp⟩ := by
  simp [innerChamber, hm]

/-- `innerChamber m y` is open in `EuclideanSpace ℝ (InnerIdx m)`. -/
theorem isOpen_innerChamber (m : ℕ) (y : OuterIdx m → ℝ) :
    IsOpen (innerChamber m y) := by
  by_cases hm : 1 ≤ m
  · have heq : innerChamber m y = InnerOrdered m ∩
        ({ x : EuclideanSpace ℝ (InnerIdx m) |
            y ⟨-(m : ℤ), by simp⟩ < x ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ } ∩
         { x : EuclideanSpace ℝ (InnerIdx m) |
            x ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ < y ⟨(m : ℤ), by simp⟩ }) := by
      ext x
      simp [mem_innerChamber_iff hm]
    rw [heq]
    exact (isOpen_innerOrdered m).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj _).continuous).inter
        (isOpen_lt (EuclideanSpace.proj _).continuous continuous_const))
  · simp [innerChamber, hm, isOpen_innerOrdered]

/-- `innerChamber m y` is convex in `EuclideanSpace ℝ (InnerIdx m)`. -/
theorem convex_innerChamber (m : ℕ) (y : OuterIdx m → ℝ) :
    Convex ℝ (innerChamber m y) := by
  by_cases hm : 1 ≤ m
  · have hbox : Convex ℝ
        { x : EuclideanSpace ℝ (InnerIdx m) |
          y ⟨-(m : ℤ), by simp⟩ < x ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ ∧
          x ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ < y ⟨(m : ℤ), by simp⟩ } := by
      intro x hx u hu a b ha hb hab
      rcases hx with ⟨hx1, hx2⟩
      rcases hu with ⟨hu1, hu2⟩
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using ⟨hu1, hu2⟩
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1
          simpa using ⟨hx1, hx2⟩
        · change y ⟨-(m : ℤ), by simp⟩ < (a • x + b • u) _ ∧
            (a • x + b • u) _ < y ⟨(m : ℤ), by simp⟩
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [show y ⟨-(m : ℤ), by simp⟩ = a * y ⟨-(m : ℤ), by simp⟩ + b * y ⟨-(m : ℤ), by simp⟩ by
              rw [← add_mul, hab, one_mul],
            show y ⟨(m : ℤ), by simp⟩ = a * y ⟨(m : ℤ), by simp⟩ + b * y ⟨(m : ℤ), by simp⟩ by
              rw [← add_mul, hab, one_mul]]
          exact ⟨add_lt_add (mul_lt_mul_of_pos_left hx1 ha_pos) (mul_lt_mul_of_pos_left hu1 hb_pos),
            add_lt_add (mul_lt_mul_of_pos_left hx2 ha_pos) (mul_lt_mul_of_pos_left hu2 hb_pos)⟩
    simp only [innerChamber, hm, dite_true]
    exact (convex_innerOrdered m).inter hbox
  · simp [innerChamber, hm, convex_innerOrdered]

/-- For every `s : OrderedZSeq`, `innerRestrict m s.1` belongs to
`innerChamber m (outerRestrict m s.1)`. -/
theorem innerRestrict_mem_innerChamber (m : ℕ) (s : OrderedZSeq) :
    innerRestrict m s.1 ∈ innerChamber m (outerRestrict m s.1) := by
  by_cases hm : 1 ≤ m
  · rw [mem_innerChamber_iff hm]
    refine ⟨fun i j hij ↦ s.2 hij, ?_, ?_⟩
    · exact s.2 (show (-(m : ℤ)) < -(m : ℤ) + 1 by omega)
    · exact s.2 (show (m : ℤ) - 1 < (m : ℤ) by omega)
  · refine ⟨fun i j hij ↦ s.2 hij, ?_⟩
    simp [hm]

/-- Every conditional chamber `innerChamber m (outerRestrict m s.1)` has strictly positive
Lebesgue measure. -/
theorem volume_innerChamber_pos (m : ℕ) (s : OrderedZSeq) :
    0 < volume (innerChamber m (outerRestrict m s.1)) :=
  (isOpen_innerChamber m (outerRestrict m s.1)).measure_pos volume
    ⟨innerRestrict m s.1, innerRestrict_mem_innerChamber m s⟩

/-- Canonical time-`0` labeling sign chamber `\mathbb{R}_{<,0}^m = \{ x \in \mathbb{R}^{I_m} \mid
x^{-1} < 0 \le x^0 \}` induced by `\mathfrak{l}^0(\omega) = \inf(\omega \cap [0, \infty))`. -/
@[expose] def labelZeroChamber (m : ℕ) : Set (EuclideanSpace ℝ (InnerIdx m)) :=
  { x | (∀ _hm : 1 ≤ m, 0 ≤ x ⟨0, by rw [abs_lt]; omega⟩) ∧
    (∀ _hm : 2 ≤ m, x ⟨-1, by rw [abs_lt]; omega⟩ < 0) }

/-- Definitional unfolding of `labelZeroChamber`. -/
theorem labelZeroChamber_def (m : ℕ) :
    labelZeroChamber m =
      { x : EuclideanSpace ℝ (InnerIdx m) |
        (∀ _hm : 1 ≤ m, 0 ≤ x ⟨0, by rw [abs_lt]; omega⟩) ∧
        (∀ _hm : 2 ≤ m, x ⟨-1, by rw [abs_lt]; omega⟩ < 0) } := rfl

/-- Membership characterization for `labelZeroChamber m`. -/
@[grind =]
theorem mem_labelZeroChamber_iff {m : ℕ} {x : EuclideanSpace ℝ (InnerIdx m)} :
    x ∈ labelZeroChamber m ↔
      (∀ _hm : 1 ≤ m, 0 ≤ x ⟨0, by rw [abs_lt]; omega⟩) ∧
      (∀ _hm : 2 ≤ m, x ⟨-1, by rw [abs_lt]; omega⟩ < 0) := Iff.rfl

/-- `labelZeroChamber 0 = Set.univ`. -/
@[simp]
theorem labelZeroChamber_zero : labelZeroChamber 0 = Set.univ := by
  ext x; simp [labelZeroChamber_def]

/-- `labelZeroChamber m` is Borel measurable in `EuclideanSpace ℝ (InnerIdx m)`. -/
theorem measurableSet_labelZeroChamber (m : ℕ) : MeasurableSet (labelZeroChamber m) := by
  by_cases hm1 : 1 ≤ m
  · have h1 : MeasurableSet { x : EuclideanSpace ℝ (InnerIdx m) |
        0 ≤ x ⟨0, by rw [abs_lt]; omega⟩ } :=
      measurableSet_le measurable_const
        ((EuclideanSpace.proj (⟨0, by rw [abs_lt]; omega⟩ : InnerIdx m)).continuous.measurable)
    by_cases hm2 : 2 ≤ m
    · have heq : labelZeroChamber m =
          { x : EuclideanSpace ℝ (InnerIdx m) | 0 ≤ x ⟨0, by rw [abs_lt]; omega⟩ } ∩
          { x : EuclideanSpace ℝ (InnerIdx m) | x ⟨-1, by rw [abs_lt]; omega⟩ < 0 } := by
        ext x; simp [mem_labelZeroChamber_iff, hm1, hm2]
      have h2 : MeasurableSet { x : EuclideanSpace ℝ (InnerIdx m) |
          x ⟨-1, by rw [abs_lt]; omega⟩ < 0 } :=
        measurableSet_lt
          ((EuclideanSpace.proj (⟨-1, by rw [abs_lt]; omega⟩ : InnerIdx m)).continuous.measurable)
          measurable_const
      rw [heq]
      exact h1.inter h2
    · have heq : labelZeroChamber m =
          { x : EuclideanSpace ℝ (InnerIdx m) | 0 ≤ x ⟨0, by rw [abs_lt]; omega⟩ } := by
        ext x; simp [mem_labelZeroChamber_iff, hm1, hm2]
      rw [heq]
      exact h1
  · have hm0 : m = 0 := by omega
    subst hm0
    simp

/-- When `s : OrderedZSeq` satisfies the canonical time-`0` sign conditions (`0 ≤ s.1 0` and
`s.1 (-1) < 0`), `innerChamber m (outerRestrict m s.1) ∩ labelZeroChamber m` has strictly positive
Lebesgue measure. -/
theorem volume_innerChamber_inter_labelZeroChamber_pos (m : ℕ) {s : OrderedZSeq}
    (hs0 : 0 ≤ s.1 0) (hsneg : s.1 (-1) < 0) :
    0 < volume (innerChamber m (outerRestrict m s.1) ∩ labelZeroChamber m) := by
  let U : Set (EuclideanSpace ℝ (InnerIdx m)) :=
    innerChamber m (outerRestrict m s.1) ∩
      { x | (∀ _hm : 1 ≤ m, 0 < x ⟨0, by rw [abs_lt]; omega⟩) ∧
        (∀ _hm : 2 ≤ m, x ⟨-1, by rw [abs_lt]; omega⟩ < 0) }
  have hU_open : IsOpen U := by
    refine (isOpen_innerChamber m (outerRestrict m s.1)).inter ?_
    by_cases hm1 : 1 ≤ m
    · have h1 : IsOpen { x : EuclideanSpace ℝ (InnerIdx m) |
          0 < x ⟨0, by rw [abs_lt]; omega⟩ } :=
        isOpen_lt continuous_const (EuclideanSpace.proj _).continuous
      by_cases hm2 : 2 ≤ m
      · have h2 : IsOpen { x : EuclideanSpace ℝ (InnerIdx m) |
            x ⟨-1, by rw [abs_lt]; omega⟩ < 0 } :=
          isOpen_lt (EuclideanSpace.proj _).continuous continuous_const
        have heq : { x : EuclideanSpace ℝ (InnerIdx m) |
            (∀ _hm : 1 ≤ m, 0 < x ⟨0, by rw [abs_lt]; omega⟩) ∧
            (∀ _hm : 2 ≤ m, x ⟨-1, by rw [abs_lt]; omega⟩ < 0) } =
            { x : EuclideanSpace ℝ (InnerIdx m) | 0 < x ⟨0, by rw [abs_lt]; omega⟩ } ∩
            { x : EuclideanSpace ℝ (InnerIdx m) | x ⟨-1, by rw [abs_lt]; omega⟩ < 0 } := by
          ext x; simp [hm1, hm2]
        rw [heq]
        exact h1.inter h2
      · have heq : { x : EuclideanSpace ℝ (InnerIdx m) |
            (∀ _hm : 1 ≤ m, 0 < x ⟨0, by rw [abs_lt]; omega⟩) ∧
            (∀ _hm : 2 ≤ m, x ⟨-1, by rw [abs_lt]; omega⟩ < 0) } =
            { x : EuclideanSpace ℝ (InnerIdx m) | 0 < x ⟨0, by rw [abs_lt]; omega⟩ } := by
          ext x; simp [hm1, hm2]
        rw [heq]
        exact h1
    · have hm0 : m = 0 := by omega
      subst hm0
      have heq : { x : EuclideanSpace ℝ (InnerIdx 0) |
          (∀ _hm : 1 ≤ 0, 0 < x ⟨0, by rw [abs_lt]; omega⟩) ∧
          (∀ _hm : 2 ≤ 0, x ⟨-1, by rw [abs_lt]; omega⟩ < 0) } = Set.univ := by
        ext x; simp
      rw [heq]
      exact isOpen_univ
  have hU_sub : U ⊆ innerChamber m (outerRestrict m s.1) ∩ labelZeroChamber m := by
    intro x ⟨hx1, hx2⟩
    exact ⟨hx1, fun hm1 ↦ (hx2.1 hm1).le, hx2.2⟩
  let mid : ℝ := (s.1 0 + s.1 1) / 2
  have h01 : s.1 0 < s.1 1 := s.2 (by omega : (0 : ℤ) < 1)
  have hmid_lo : s.1 0 < mid := by dsimp only [mid]; linarith
  have hmid_hi : mid < s.1 1 := by dsimp only [mid]; linarith
  let x₀ : EuclideanSpace ℝ (InnerIdx m) :=
    WithLp.toLp 2 fun i : InnerIdx m ↦ if i.1 = 0 then mid else s.1 i.1
  have hx₀_ord : x₀ ∈ InnerOrdered m := fun i j hij ↦ by
    change (if i.1 = 0 then mid else s.1 i.1) < if j.1 = 0 then mid else s.1 j.1
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · omega
    · simp only [hi, hj, ite_true, ite_false]
      have hj1 : (1 : ℤ) ≤ j.1 := by omega
      exact hmid_hi.trans_le (s.2.monotone hj1)
    · simp only [hi, hj, ite_true, ite_false]
      have him1 : i.1 ≤ -1 := by omega
      exact lt_of_le_of_lt (s.2.monotone him1) ((s.2 (by omega : (-1 : ℤ) < 0)).trans hmid_lo)
    · simp only [hi, hj, ite_false]
      exact s.2 hij
  have hx₀_in : x₀ ∈ U := by
    refine ⟨?_, ?_, ?_⟩
    · by_cases hm1 : 1 ≤ m
      · rw [mem_innerChamber_iff hm1]
        refine ⟨hx₀_ord, ?_, ?_⟩
        · change (outerRestrict m s.1) ⟨-(m : ℤ), _⟩ <
              (if -(m : ℤ) + 1 = 0 then mid else s.1 (-(m : ℤ) + 1))
          rw [outerRestrict_apply]
          by_cases hneg : -(m : ℤ) + 1 = 0
          · simp only [hneg, ite_true]
            exact (s.2 (by omega : -(m : ℤ) < 0)).trans hmid_lo
          · simp only [hneg, ite_false]
            exact s.2 (by omega)
        · change (if (m : ℤ) - 1 = 0 then mid else s.1 ((m : ℤ) - 1)) <
              (outerRestrict m s.1) ⟨(m : ℤ), _⟩
          rw [outerRestrict_apply]
          by_cases hpos : (m : ℤ) - 1 = 0
          · simp only [hpos, ite_true]
            have hm_eq : (m : ℤ) = 1 := by omega
            simpa [hm_eq] using hmid_hi
          · simp only [hpos, ite_false]
            exact s.2 (by omega)
      · refine ⟨hx₀_ord, ?_⟩
        simp [hm1]
    · intro _hm1
      change 0 < (if (0 : ℤ) = 0 then mid else s.1 0)
      simp only [ite_true]
      exact hs0.trans_lt hmid_lo
    · intro _hm2
      change (if (-1 : ℤ) = 0 then mid else s.1 (-1)) < 0
      simp only [show (-1 : ℤ) ≠ 0 by omega, ite_false]
      exact hsneg
  exact (hU_open.measure_pos volume ⟨x₀, hx₀_in⟩).trans_le (measure_mono hU_sub)

end OrderedSequences

/-! ### 2. Continuous Path Spaces, Coordinate Projections, and $\varepsilon$-Chambers -/

section PathSpacesAndChambers

/-- Continuous `ℝ_ <^ℤ`-valued path space `W = C(ℝ≥0, OrderedZSeq)`. -/
abbrev OrderedZPath : Type := C(ℝ≥0, OrderedZSeq)

/-- Continuous inner-particle path space `W^m = C(ℝ≥0, {x // x ∈ InnerOrdered m})`. -/
abbrev InnerOrderedPath (m : ℕ) : Type :=
  C(ℝ≥0, { x : EuclideanSpace ℝ (InnerIdx m) // x ∈ InnerOrdered m })

/-- Continuous outer-particle path space `W^{m*} = C(ℝ≥0, {y // y ∈ OuterOrdered m})`. -/
abbrev OuterOrderedPath (m : ℕ) : Type :=
  C(ℝ≥0, { y : OuterIdx m → ℝ // y ∈ OuterOrdered m })

/-- `OrderedZPath` is a Polish space. -/
instance instPolishSpaceOrderedZPath : PolishSpace OrderedZPath := inferInstance

/-- `InnerOrderedPath m` is a Polish space. -/
instance instPolishSpaceInnerOrderedPath (m : ℕ) : PolishSpace (InnerOrderedPath m) := inferInstance

/-- `OuterOrderedPath m` is a Polish space. -/
instance instPolishSpaceOuterOrderedPath (m : ℕ) : PolishSpace (OuterOrderedPath m) := inferInstance

/-- `OrderedZPath` is a standard Borel space. -/
instance instStandardBorelSpaceOrderedZPath : StandardBorelSpace OrderedZPath := inferInstance

/-- `InnerOrderedPath m` is a standard Borel space. -/
instance instStandardBorelSpaceInnerOrderedPath (m : ℕ) :
    StandardBorelSpace (InnerOrderedPath m) := inferInstance

/-- `OuterOrderedPath m` is a standard Borel space. -/
instance instStandardBorelSpaceOuterOrderedPath (m : ℕ) :
    StandardBorelSpace (OuterOrderedPath m) := inferInstance

/-- Projection `\varpi^m : W → W^m` onto the inner coordinates `|i| < m`. -/
@[expose] def pathInnerProj (m : ℕ) (w : OrderedZPath) : InnerOrderedPath m :=
  ⟨fun t ↦ ⟨innerRestrict m (w t).1, fun _ _ hij ↦ (w t).2 hij⟩,
    Continuous.subtype_mk
      ((continuous_innerRestrict m).comp (continuous_subtype_val.comp w.continuous)) _⟩

/-- Definitional unfolding of `pathInnerProj`. -/
theorem pathInnerProj_def (m : ℕ) (w : OrderedZPath) :
    pathInnerProj m w =
      ⟨fun t ↦ ⟨innerRestrict m (w t).1, fun _ _ hij ↦ (w t).2 hij⟩,
        Continuous.subtype_mk
          ((continuous_innerRestrict m).comp (continuous_subtype_val.comp w.continuous)) _⟩ := rfl

/-- Evaluation of `pathInnerProj m w` at time `t`. -/
@[simp, grind =]
theorem pathInnerProj_apply (m : ℕ) (w : OrderedZPath) (t : ℝ≥0) :
    ((pathInnerProj m w t : { x : EuclideanSpace ℝ (InnerIdx m) // x ∈ InnerOrdered m }) :
      EuclideanSpace ℝ (InnerIdx m)) = innerRestrict m (w t).1 := rfl

/-- Continuity of `pathInnerProj m`. -/
@[fun_prop]
theorem continuous_pathInnerProj (m : ℕ) : Continuous (pathInnerProj m) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine Continuous.subtype_mk ?_ _
  exact (continuous_innerRestrict m).comp (continuous_subtype_val.comp continuous_eval)

/-- Measurability of `pathInnerProj m`. -/
@[fun_prop]
theorem measurable_pathInnerProj (m : ℕ) : Measurable (pathInnerProj m) :=
  (continuous_pathInnerProj m).measurable

/-- Projection `\varpi^{m*} : W → W^{m*}` onto the outer coordinates `m ≤ |i|`. -/
@[expose] def pathOuterProj (m : ℕ) (w : OrderedZPath) : OuterOrderedPath m :=
  ⟨fun t ↦ ⟨outerRestrict m (w t).1, fun _ _ hij ↦ (w t).2 hij⟩,
    Continuous.subtype_mk
      ((continuous_outerRestrict m).comp (continuous_subtype_val.comp w.continuous)) _⟩

/-- Definitional unfolding of `pathOuterProj`. -/
theorem pathOuterProj_def (m : ℕ) (w : OrderedZPath) :
    pathOuterProj m w =
      ⟨fun t ↦ ⟨outerRestrict m (w t).1, fun _ _ hij ↦ (w t).2 hij⟩,
        Continuous.subtype_mk
          ((continuous_outerRestrict m).comp (continuous_subtype_val.comp w.continuous)) _⟩ := rfl

/-- Evaluation of `pathOuterProj m w` at time `t`. -/
@[simp, grind =]
theorem pathOuterProj_apply (m : ℕ) (w : OrderedZPath) (t : ℝ≥0) :
    ((pathOuterProj m w t : { y : OuterIdx m → ℝ // y ∈ OuterOrdered m }) : OuterIdx m → ℝ) =
      outerRestrict m (w t).1 := rfl

/-- Continuity of `pathOuterProj m`. -/
@[fun_prop]
theorem continuous_pathOuterProj (m : ℕ) : Continuous (pathOuterProj m) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine Continuous.subtype_mk ?_ _
  exact (continuous_outerRestrict m).comp (continuous_subtype_val.comp continuous_eval)

/-- Measurability of `pathOuterProj m`. -/
@[fun_prop]
theorem measurable_pathOuterProj (m : ℕ) : Measurable (pathOuterProj m) :=
  (continuous_pathOuterProj m).measurable

/-- Time-`t` inner coordinate evaluation `\varpi_t^m : W → EuclideanSpace ℝ (InnerIdx m)`. -/
@[expose] def pathInnerEval (m : ℕ) (t : ℝ≥0) (w : OrderedZPath) :
    EuclideanSpace ℝ (InnerIdx m) :=
  innerRestrict m (w t).1

/-- Definitional unfolding of `pathInnerEval`. -/
theorem pathInnerEval_def (m : ℕ) (t : ℝ≥0) (w : OrderedZPath) :
    pathInnerEval m t w = innerRestrict m (w t).1 := rfl

/-- Evaluation of `pathInnerEval m t w`. -/
@[simp, grind =]
theorem pathInnerEval_apply (m : ℕ) (t : ℝ≥0) (w : OrderedZPath) :
    pathInnerEval m t w = innerRestrict m (w t).1 := rfl

/-- Time-`t` outer coordinate evaluation `\varpi_t^{m*} : W → (OuterIdx m → ℝ)`. -/
@[expose] def pathOuterEval (m : ℕ) (t : ℝ≥0) (w : OrderedZPath) : OuterIdx m → ℝ :=
  outerRestrict m (w t).1

/-- Definitional unfolding of `pathOuterEval`. -/
theorem pathOuterEval_def (m : ℕ) (t : ℝ≥0) (w : OrderedZPath) :
    pathOuterEval m t w = outerRestrict m (w t).1 := rfl

/-- Evaluation of `pathOuterEval m t w`. -/
@[simp, grind =]
theorem pathOuterEval_apply (m : ℕ) (t : ℝ≥0) (w : OrderedZPath) :
    pathOuterEval m t w = outerRestrict m (w t).1 := rfl

/-- Multi-time outer evaluation `\varpi_{\mathbf{t}}^{m*} : W → (Fin l → OuterIdx m → ℝ)`. -/
@[expose] def pathOuterFinEval (m : ℕ) {l : ℕ} (t : Fin l → ℝ≥0) (w : OrderedZPath) :
    Fin l → OuterIdx m → ℝ :=
  fun k ↦ pathOuterEval m (t k) w

/-- Definitional unfolding of `pathOuterFinEval`. -/
theorem pathOuterFinEval_def (m : ℕ) {l : ℕ} (t : Fin l → ℝ≥0) (w : OrderedZPath) :
    pathOuterFinEval m t w = fun k ↦ pathOuterEval m (t k) w := rfl

/-- Coordinate evaluation of `pathOuterFinEval m t w` at `k`. -/
@[simp, grind =]
theorem pathOuterFinEval_apply (m : ℕ) {l : ℕ} (t : Fin l → ℝ≥0) (w : OrderedZPath) (k : Fin l) :
    pathOuterFinEval m t w k = pathOuterEval m (t k) w := rfl

/-- Continuity of `pathInnerEval m t`. -/
@[fun_prop]
theorem continuous_pathInnerEval (m : ℕ) (t : ℝ≥0) : Continuous (pathInnerEval m t) :=
  (continuous_innerRestrict m).comp
    (continuous_subtype_val.comp (continuous_eval_const t))

/-- Measurability of `pathInnerEval m t`. -/
@[fun_prop]
theorem measurable_pathInnerEval (m : ℕ) (t : ℝ≥0) : Measurable (pathInnerEval m t) :=
  (continuous_pathInnerEval m t).measurable

/-- Continuity of `pathOuterEval m t`. -/
@[fun_prop]
theorem continuous_pathOuterEval (m : ℕ) (t : ℝ≥0) : Continuous (pathOuterEval m t) :=
  (continuous_outerRestrict m).comp
    (continuous_subtype_val.comp (continuous_eval_const t))

/-- Measurability of `pathOuterEval m t`. -/
@[fun_prop]
theorem measurable_pathOuterEval (m : ℕ) (t : ℝ≥0) : Measurable (pathOuterEval m t) :=
  (continuous_pathOuterEval m t).measurable

/-- Continuity of `pathOuterFinEval m t`. -/
@[fun_prop]
theorem continuous_pathOuterFinEval (m : ℕ) {l : ℕ} (t : Fin l → ℝ≥0) :
    Continuous (pathOuterFinEval m t) :=
  continuous_pi fun k ↦ continuous_pathOuterEval m (t k)

/-- Measurability of `pathOuterFinEval m t`. -/
@[fun_prop]
theorem measurable_pathOuterFinEval (m : ℕ) {l : ℕ} (t : Fin l → ℝ≥0) :
    Measurable (pathOuterFinEval m t) :=
  (continuous_pathOuterFinEval m t).measurable

/-- Continuous time clamping `ℝ → ℝ≥0` projecting `t ↦ max 0 (min t T)` onto `[0, T]`. -/
@[expose] def clampNNReal (T t : ℝ) : ℝ≥0 :=
  Real.toNNReal (min t T)

/-- Definitional unfolding of `clampNNReal`. -/
theorem clampNNReal_def (T t : ℝ) : clampNNReal T t = Real.toNNReal (min t T) := rfl

/-- Continuity of `clampNNReal T`. -/
@[fun_prop]
theorem continuous_clampNNReal (T : ℝ) : Continuous (clampNNReal T) :=
  continuous_real_toNNReal.comp (continuous_id.min continuous_const)

/-- For `t ∈ [0, T]`, `((clampNNReal T t : ℝ≥0) : ℝ) = t`. -/
@[simp]
theorem coe_clampNNReal_of_mem {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ((clampNNReal T t : ℝ≥0) : ℝ) = t := by
  simp [clampNNReal, min_eq_left htT, Real.coe_toNNReal _ ht0]

/-- For `t ∈ [0, T]`, `clampNNReal T t = ⟨t, ht0⟩`. -/
theorem clampNNReal_of_mem {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    clampNNReal T t = ⟨t, ht0⟩ :=
  Subtype.ext (coe_clampNNReal_of_mem ht0 htT)

/-- Time-dependent closed-horizon `\varepsilon`-chamber `\mathscr{O}_{T,w}^{m,\varepsilon}`
for `m ≥ 1`. -/
@[expose] def epsChamber (m : ℕ) (T ε : ℝ) (w : OrderedZPath) :
    Set (ℝ × EuclideanSpace ℝ (InnerIdx m)) :=
  { q | q.1 ∈ Icc 0 T ∧ q.2 ∈ InnerOrdered m ∧
    ∀ hm : 1 ≤ m,
      (∀ (i : ℤ) (hi₁ : -(m : ℤ) < i) (hi₂ : i < (m : ℤ) - 1),
        ε < q.2 ⟨i + 1, by rw [abs_lt]; omega⟩ - q.2 ⟨i, by rw [abs_lt]; omega⟩) ∧
      ε < q.2 ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ -
        (w (clampNNReal T q.1)).1 (-(m : ℤ)) ∧
      ε < (w (clampNNReal T q.1)).1 (m : ℤ) -
        q.2 ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ }

/-- Definitional unfolding of `epsChamber`. -/
theorem epsChamber_def (m : ℕ) (T ε : ℝ) (w : OrderedZPath) :
    epsChamber m T ε w =
      { q | q.1 ∈ Icc 0 T ∧ q.2 ∈ InnerOrdered m ∧
        ∀ hm : 1 ≤ m,
          (∀ (i : ℤ) (hi₁ : -(m : ℤ) < i) (hi₂ : i < (m : ℤ) - 1),
            ε < q.2 ⟨i + 1, by rw [abs_lt]; omega⟩ - q.2 ⟨i, by rw [abs_lt]; omega⟩) ∧
          ε < q.2 ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ -
            (w (clampNNReal T q.1)).1 (-(m : ℤ)) ∧
          ε < (w (clampNNReal T q.1)).1 (m : ℤ) -
            q.2 ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ } := rfl

/-- Membership characterization for `epsChamber m T ε w`. -/
@[grind =]
theorem mem_epsChamber_iff {m : ℕ} {T ε : ℝ} {w : OrderedZPath}
    {q : ℝ × EuclideanSpace ℝ (InnerIdx m)} :
    q ∈ epsChamber m T ε w ↔
      q.1 ∈ Icc 0 T ∧ q.2 ∈ InnerOrdered m ∧
        ∀ hm : 1 ≤ m,
          (∀ (i : ℤ) (hi₁ : -(m : ℤ) < i) (hi₂ : i < (m : ℤ) - 1),
            ε < q.2 ⟨i + 1, by rw [abs_lt]; omega⟩ - q.2 ⟨i, by rw [abs_lt]; omega⟩) ∧
          ε < q.2 ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ -
            (w (clampNNReal T q.1)).1 (-(m : ℤ)) ∧
          ε < (w (clampNNReal T q.1)).1 (m : ℤ) -
            q.2 ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ := Iff.rfl

/-- Bounded open space-time extension of `epsChamber m T ε w` on `t ∈ (-1, T + 1)`. -/
@[expose] def epsChamberOpen (m : ℕ) (T ε : ℝ) (w : OrderedZPath) :
    Set (ℝ × EuclideanSpace ℝ (InnerIdx m)) :=
  { q | q.1 ∈ Ioo (-1) (T + 1) ∧ q.2 ∈ InnerOrdered m ∧
    ∀ hm : 1 ≤ m,
      (∀ (i : ℤ) (hi₁ : -(m : ℤ) < i) (hi₂ : i < (m : ℤ) - 1),
        ε < q.2 ⟨i + 1, by rw [abs_lt]; omega⟩ - q.2 ⟨i, by rw [abs_lt]; omega⟩) ∧
      ε < q.2 ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ -
        (w (clampNNReal T q.1)).1 (-(m : ℤ)) ∧
      ε < (w (clampNNReal T q.1)).1 (m : ℤ) -
        q.2 ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ }

/-- Definitional unfolding of `epsChamberOpen`. -/
theorem epsChamberOpen_def (m : ℕ) (T ε : ℝ) (w : OrderedZPath) :
    epsChamberOpen m T ε w =
      { q | q.1 ∈ Ioo (-1) (T + 1) ∧ q.2 ∈ InnerOrdered m ∧
        ∀ hm : 1 ≤ m,
          (∀ (i : ℤ) (hi₁ : -(m : ℤ) < i) (hi₂ : i < (m : ℤ) - 1),
            ε < q.2 ⟨i + 1, by rw [abs_lt]; omega⟩ - q.2 ⟨i, by rw [abs_lt]; omega⟩) ∧
          ε < q.2 ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ -
            (w (clampNNReal T q.1)).1 (-(m : ℤ)) ∧
          ε < (w (clampNNReal T q.1)).1 (m : ℤ) -
            q.2 ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ } := rfl

/-- Membership characterization for `epsChamberOpen m T ε w`. -/
@[grind =]
theorem mem_epsChamberOpen_iff {m : ℕ} {T ε : ℝ} {w : OrderedZPath}
    {q : ℝ × EuclideanSpace ℝ (InnerIdx m)} :
    q ∈ epsChamberOpen m T ε w ↔
      q.1 ∈ Ioo (-1) (T + 1) ∧ q.2 ∈ InnerOrdered m ∧
        ∀ hm : 1 ≤ m,
          (∀ (i : ℤ) (hi₁ : -(m : ℤ) < i) (hi₂ : i < (m : ℤ) - 1),
            ε < q.2 ⟨i + 1, by rw [abs_lt]; omega⟩ - q.2 ⟨i, by rw [abs_lt]; omega⟩) ∧
          ε < q.2 ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ -
            (w (clampNNReal T q.1)).1 (-(m : ℤ)) ∧
          ε < (w (clampNNReal T q.1)).1 (m : ℤ) -
            q.2 ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ := Iff.rfl

/-- `epsChamber m T ε w` is contained in `epsChamberOpen m T ε w`. -/
theorem epsChamber_subset_epsChamberOpen (m : ℕ) (T ε : ℝ) (w : OrderedZPath) :
    epsChamber m T ε w ⊆ epsChamberOpen m T ε w := by
  rintro ⟨t, x⟩ ⟨ht, hx, hgap⟩
  exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hx, hgap⟩

/-- Antimonotonicity of `epsChamberOpen m T ε w` in `ε`. -/
theorem epsChamberOpen_anti {m : ℕ} {T ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (w : OrderedZPath) :
    epsChamberOpen m T ε₂ w ⊆ epsChamberOpen m T ε₁ w := by
  rintro ⟨t, x⟩ ⟨ht, hx, hgap⟩
  refine ⟨ht, hx, fun hm ↦ ?_⟩
  obtain ⟨hg₁, hg₂, hg₃⟩ := hgap hm
  exact ⟨fun i hi₁ hi₂ ↦ hε.trans_lt (hg₁ i hi₁ hi₂), hε.trans_lt hg₂, hε.trans_lt hg₃⟩

/-- `epsChamberOpen m T ε w` is a bounded open space-time set. -/
theorem isBoundedOpenSpaceTime_epsChamberOpen (m : ℕ) (T ε : ℝ)
    (w : OrderedZPath) : IsBoundedOpenSpaceTime (epsChamberOpen m T ε w) := by
  have heval_w : ∀ j : ℤ, Continuous (fun t : ℝ ↦ (w (clampNNReal T t)).1 j) := fun j ↦
    (continuous_apply j).comp (continuous_subtype_val.comp
      (w.continuous.comp (continuous_clampNNReal T)))
  have hopen : IsOpen (epsChamberOpen m T ε w) := by
    have hset0 : epsChamberOpen m T ε w =
        (Prod.fst ⁻¹' Ioo (-1 : ℝ) (T + 1)) ∩
          ((Prod.snd ⁻¹' InnerOrdered m) ∩
            { q : ℝ × EuclideanSpace ℝ (InnerIdx m) | ∀ hm : 1 ≤ m,
              (∀ (i : ℤ) (hi₁ : -(m : ℤ) < i) (hi₂ : i < (m : ℤ) - 1),
                ε < q.2 ⟨i + 1, by rw [abs_lt]; omega⟩ - q.2 ⟨i, by rw [abs_lt]; omega⟩) ∧
              ε < q.2 ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ -
                (w (clampNNReal T q.1)).1 (-(m : ℤ)) ∧
              ε < (w (clampNNReal T q.1)).1 (m : ℤ) -
                q.2 ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ }) := rfl
    rw [hset0]
    refine (isOpen_Ioo.preimage continuous_fst).inter
      (((isOpen_innerOrdered m).preimage continuous_snd).inter ?_)
    by_cases hm : 1 ≤ m
    · have hset :
          { q : ℝ × EuclideanSpace ℝ (InnerIdx m) | ∀ _ : 1 ≤ m,
            (∀ (i : ℤ) (hi₁ : -(m : ℤ) < i) (hi₂ : i < (m : ℤ) - 1),
              ε < q.2 ⟨i + 1, by rw [abs_lt]; omega⟩ - q.2 ⟨i, by rw [abs_lt]; omega⟩) ∧
            ε < q.2 ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ -
              (w (clampNNReal T q.1)).1 (-(m : ℤ)) ∧
            ε < (w (clampNNReal T q.1)).1 (m : ℤ) -
              q.2 ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ } =
          (⋂ p : { i : ℤ // -(m : ℤ) < i ∧ i < (m : ℤ) - 1 },
            { q : ℝ × EuclideanSpace ℝ (InnerIdx m) |
              ε < q.2 ⟨p.1 + 1, by rw [abs_lt]; omega⟩ - q.2 ⟨p.1, by rw [abs_lt]; omega⟩ }) ∩
          ({ q : ℝ × EuclideanSpace ℝ (InnerIdx m) |
              ε < q.2 ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ -
                (w (clampNNReal T q.1)).1 (-(m : ℤ)) } ∩
           { q : ℝ × EuclideanSpace ℝ (InnerIdx m) |
              ε < (w (clampNNReal T q.1)).1 (m : ℤ) -
                q.2 ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ }) := by
        ext q
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall]
        refine ⟨fun h ↦ let ⟨h₁, h₂, h₃⟩ := h hm; ⟨fun i hi ↦ h₁ i hi.1 hi.2, h₂, h₃⟩, ?_⟩
        rintro ⟨h₁, h₂, h₃⟩ _
        exact ⟨fun i hi₁ hi₂ ↦ h₁ i ⟨hi₁, hi₂⟩, h₂, h₃⟩
      have : Finite { i : ℤ // -(m : ℤ) < i ∧ i < (m : ℤ) - 1 } :=
        (Set.finite_Ioo (-(m : ℤ)) ((m : ℤ) - 1)).to_subtype
      rw [hset]
      refine (isOpen_iInter_of_finite fun p ↦ isOpen_lt continuous_const ?_).inter
        ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_))
      · exact ((EuclideanSpace.proj _).continuous.comp continuous_snd).sub
          ((EuclideanSpace.proj _).continuous.comp continuous_snd)
      · exact ((EuclideanSpace.proj _).continuous.comp continuous_snd).sub
          ((heval_w (-(m : ℤ))).comp continuous_fst)
      · exact ((heval_w (m : ℤ)).comp continuous_fst).sub
          ((EuclideanSpace.proj _).continuous.comp continuous_snd)
    · have huniv :
          { q : ℝ × EuclideanSpace ℝ (InnerIdx m) | ∀ hm' : 1 ≤ m,
            (∀ (i : ℤ) (hi₁ : -(m : ℤ) < i) (hi₂ : i < (m : ℤ) - 1),
              ε < q.2 ⟨i + 1, by rw [abs_lt]; omega⟩ - q.2 ⟨i, by rw [abs_lt]; omega⟩) ∧
            ε < q.2 ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ -
              (w (clampNNReal T q.1)).1 (-(m : ℤ)) ∧
            ε < (w (clampNNReal T q.1)).1 (m : ℤ) -
              q.2 ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ } = Set.univ := by
        ext q; simp [hm]
      rw [huniv]
      exact isOpen_univ
  refine ⟨hopen, ?_⟩
  have hcomp_t : IsCompact (Icc (-1 : ℝ) (T + 1)) := isCompact_Icc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t ∈ Ioo (-1 : ℝ) (T + 1),
      |(w (clampNNReal T t)).1 (-(m : ℤ))| ≤ M ∧ |(w (clampNNReal T t)).1 (m : ℤ)| ≤ M := by
    have hlo := (hcomp_t.image (heval_w (-(m : ℤ)))).isBounded.subset_closedBall (0 : ℝ)
    have hhi := (hcomp_t.image (heval_w (m : ℤ))).isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨M₁, hM₁⟩ := hlo
    obtain ⟨M₂, hM₂⟩ := hhi
    refine ⟨max M₁ M₂, fun t ht ↦ ⟨?_, ?_⟩⟩
    · have ht' : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨ht.1.le, ht.2.le⟩
      have hb := hM₁ (mem_image_of_mem _ ht')
      simpa [Real.dist_eq] using hb.trans (le_max_left M₁ M₂)
    · have ht' : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨ht.1.le, ht.2.le⟩
      have hb := hM₂ (mem_image_of_mem _ ht')
      simpa [Real.dist_eq] using hb.trans (le_max_right M₁ M₂)
  let R : ℝ := ((Fintype.card (InnerIdx m) : ℝ) + 1) * (|M| + |ε| + 1) + 1
  have hR_pos : 0 < R := by positivity
  have hsub : epsChamberOpen m T ε w ⊆
      Ioo (-1 : ℝ) (T + 1) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (InnerIdx m)) R := by
    rintro ⟨t, x⟩ ⟨ht, hx, hgap⟩
    refine ⟨ht, Metric.mem_ball.mpr ?_⟩
    by_cases hm : 1 ≤ m
    · obtain ⟨_, hg_lo, hg_hi⟩ := hgap hm
      obtain ⟨hM_lo, hM_hi⟩ := hM t ht
      have hcoord : ∀ i : InnerIdx m, |x i| ≤ |M| + |ε| + 1 := fun i ↦ by
        have hlo_i : (w (clampNNReal T t)).1 (-(m : ℤ)) + ε < x i := by
          have h1 : (w (clampNNReal T t)).1 (-(m : ℤ)) + ε <
              x ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ := by linarith
          refine h1.trans_le ?_
          by_cases hi_eq : i.1 = -(m : ℤ) + 1
          · exact le_of_eq (congrArg x (Subtype.ext hi_eq.symm))
          · have hlt : -(m : ℤ) + 1 < i.1 := by
              have := abs_lt.mp i.2; omega
            exact (hx ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ i hlt).le
        have hhi_i : x i < (w (clampNNReal T t)).1 (m : ℤ) - ε := by
          have h1 : x ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ <
              (w (clampNNReal T t)).1 (m : ℤ) - ε := by linarith
          refine lt_of_le_of_lt ?_ h1
          by_cases hi_eq : i.1 = (m : ℤ) - 1
          · exact le_of_eq (congrArg x (Subtype.ext hi_eq))
          · have hlt : i.1 < (m : ℤ) - 1 := by
              have := abs_lt.mp i.2; omega
            exact (hx i ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ hlt).le
        rw [abs_le]
        have h1 : -(|M| + |ε| + 1) ≤ (w (clampNNReal T t)).1 (-(m : ℤ)) + ε := by
          linarith [(abs_le.mp hM_lo).1, le_abs_self M, neg_le_abs M, neg_abs_le ε]
        have h2 : (w (clampNNReal T t)).1 (m : ℤ) - ε ≤ |M| + |ε| + 1 := by
          linarith [(abs_le.mp hM_hi).2, le_abs_self M, neg_abs_le ε]
        exact ⟨h1.trans hlo_i.le, hhi_i.le.trans h2⟩
      rw [dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (Fintype.card (InnerIdx m) : ℝ) * (|M| + |ε| + 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : InnerIdx m, ‖x i‖ ^ 2
            ≤ ∑ _i : InnerIdx m, (|M| + |ε| + 1) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [Real.norm_eq_abs, sq_abs]
                have hci := abs_le.mp (hcoord i)
                exact sq_le_sq' hci.1 hci.2
          _ = (Fintype.card (InnerIdx m) : ℝ) * (|M| + |ε| + 1) ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]
      have hsq_lt : ‖x‖ ^ 2 < R ^ 2 := by
        have hcard_le :
            (Fintype.card (InnerIdx m) : ℝ) ≤ ((Fintype.card (InnerIdx m) : ℝ) + 1) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (InnerIdx m))]
        have hmul_le : (Fintype.card (InnerIdx m) : ℝ) * (|M| + |ε| + 1) ^ 2 ≤
            (((Fintype.card (InnerIdx m) : ℝ) + 1) * (|M| + |ε| + 1)) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
        have hR_lt : (((Fintype.card (InnerIdx m) : ℝ) + 1) * (|M| + |ε| + 1)) ^ 2 < R ^ 2 := by
          dsimp only [R]
          nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (InnerIdx m)),
            abs_nonneg M, abs_nonneg ε]
        exact hsq.trans_lt (hmul_le.trans_lt hR_lt)
      exact lt_of_pow_lt_pow_left₀ 2 hR_pos.le hsq_lt
    · have : IsEmpty (InnerIdx m) := by
        refine ⟨fun ⟨i, hi⟩ ↦ ?_⟩
        have hm0 : (m : ℤ) = 0 := by omega
        rw [hm0] at hi
        exact absurd hi (not_lt.mpr (abs_nonneg i))
      have hx0 : x = 0 := by ext i; exact IsEmpty.elim this i
      simpa [hx0] using hR_pos
  exact (Bornology.IsBounded.prod (isBounded_Ioo (-1) (T + 1)) isBounded_ball).subset hsub

/-- Every time slice `spaceTimeSlice (epsChamberOpen m T ε w) t` is convex. -/
theorem convex_spaceTimeSlice_epsChamberOpen (m : ℕ) (T ε : ℝ) (w : OrderedZPath) (t : ℝ) :
    Convex ℝ (spaceTimeSlice (epsChamberOpen m T ε w) t) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_spaceTimeSlice, epsChamberOpen, mem_ofPred_eq] at hx hy ⊢
  refine ⟨hx.1, convex_innerOrdered m hx.2.1 hy.2.1 ha hb hab, fun hm ↦ ?_⟩
  obtain ⟨hx1, hx2, hx3⟩ := hx.2.2 hm
  obtain ⟨hy1, hy2, hy3⟩ := hy.2.2 hm
  refine ⟨fun i hi₁ hi₂ ↦ ?_, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show a * x ⟨i + 1, _⟩ + b * y ⟨i + 1, _⟩ - (a * x ⟨i, _⟩ + b * y ⟨i, _⟩) =
        a * (x ⟨i + 1, _⟩ - x ⟨i, _⟩) + b * (y ⟨i + 1, _⟩ - y ⟨i, _⟩) by ring]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy1 i hi₁ hi₂
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hx1 i hi₁ hi₂
      · rw [show ε = a * ε + b * ε by rw [← add_mul, hab, one_mul]]
        exact add_lt_add (mul_lt_mul_of_pos_left (hx1 i hi₁ hi₂) ha_pos)
          (mul_lt_mul_of_pos_left (hy1 i hi₁ hi₂) hb_pos)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show ε = a * ε + b * ε by rw [← add_mul, hab, one_mul],
      show a * x ⟨-(m : ℤ) + 1, _⟩ + b * y ⟨-(m : ℤ) + 1, _⟩ - (w (clampNNReal T t)).1 (-(m : ℤ)) =
        a * (x ⟨-(m : ℤ) + 1, _⟩ - (w (clampNNReal T t)).1 (-(m : ℤ))) +
        b * (y ⟨-(m : ℤ) + 1, _⟩ - (w (clampNNReal T t)).1 (-(m : ℤ))) by
        linear_combination (w (clampNNReal T t)).1 (-(m : ℤ)) * hab]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy2
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hx2
      · exact add_lt_add (mul_lt_mul_of_pos_left hx2 ha_pos) (mul_lt_mul_of_pos_left hy2 hb_pos)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show ε = a * ε + b * ε by rw [← add_mul, hab, one_mul],
      show (w (clampNNReal T t)).1 (m : ℤ) - (a * x ⟨(m : ℤ) - 1, _⟩ + b * y ⟨(m : ℤ) - 1, _⟩) =
        a * ((w (clampNNReal T t)).1 (m : ℤ) - x ⟨(m : ℤ) - 1, _⟩) +
        b * ((w (clampNNReal T t)).1 (m : ℤ) - y ⟨(m : ℤ) - 1, _⟩) by
        linear_combination -(w (clampNNReal T t)).1 (m : ℤ) * hab]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy3
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hx3
      · exact add_lt_add (mul_lt_mul_of_pos_left hx3 ha_pos) (mul_lt_mul_of_pos_left hy3 hb_pos)

/-- Monotone exhaustion of `innerChamber m (outerRestrict m (w ⟨t, ht⟩).1)` by the
time slices of `epsChamberOpen m T (1 / (k + 1 : ℝ)) w`. -/
theorem iUnion_spaceTimeSlice_epsChamberOpen_inv_nat {m : ℕ} (hm : 1 ≤ m) {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (w : OrderedZPath) :
    (⋃ k : ℕ, spaceTimeSlice (epsChamberOpen m T (1 / (k + 1 : ℝ)) w) t) =
      innerChamber m (outerRestrict m (w ⟨t, ht0⟩).1) := by
  have hclamp : clampNNReal T t = ⟨t, ht0⟩ := Subtype.ext (coe_clampNNReal_of_mem ht0 htT)
  ext x
  simp only [mem_iUnion, mem_spaceTimeSlice, epsChamberOpen, mem_ofPred_eq,
    mem_innerChamber_iff hm, outerRestrict_apply, hclamp]
  constructor
  · rintro ⟨k, _, hx, hgap⟩
    obtain ⟨_, hg_lo, hg_hi⟩ := hgap hm
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨hx, by linarith, by linarith⟩
  · rintro ⟨hx, hlo, hhi⟩
    have hlo' : (w ⟨t, ht0⟩).1 (-(m : ℤ)) < x ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ := hlo
    have hhi' : x ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ < (w ⟨t, ht0⟩).1 (m : ℤ) := hhi
    let gaps : Finset ℤ := Finset.Ioo (-(m : ℤ)) ((m : ℤ) - 1)
    let δ₁ : ℝ := x ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ - (w ⟨t, ht0⟩).1 (-(m : ℤ))
    let δ₂ : ℝ := (w ⟨t, ht0⟩).1 (m : ℤ) - x ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩
    let δ : ℝ := min (min δ₁ δ₂)
      (if hne : gaps.Nonempty then gaps.inf' hne fun i ↦
        if hi : -(m : ℤ) < i ∧ i < (m : ℤ) - 1 then
          x ⟨i + 1, by rw [abs_lt]; omega⟩ - x ⟨i, by rw [abs_lt]; omega⟩
        else 1
      else 1)
    have hδ_pos : 0 < δ := by
      refine lt_min (lt_min (sub_pos.mpr hlo') (sub_pos.mpr hhi')) ?_
      split_ifs with hne
      · rw [Finset.lt_inf'_iff]
        intro i hi
        have hi' : -(m : ℤ) < i ∧ i < (m : ℤ) - 1 := Finset.mem_Ioo.mp hi
        split_ifs
        exact sub_pos.mpr (hx ⟨i, by rw [abs_lt]; omega⟩ ⟨i + 1, by rw [abs_lt]; omega⟩
          (show i < i + 1 by omega))
      · exact zero_lt_one
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨k, ⟨by linarith, by linarith⟩, hx, fun _ ↦ ?_⟩
    refine ⟨fun i hi₁ hi₂ ↦ ?_, ?_, ?_⟩
    · have hi_mem : i ∈ gaps := Finset.mem_Ioo.mpr ⟨hi₁, hi₂⟩
      have hne : gaps.Nonempty := ⟨i, hi_mem⟩
      have hi' : -(m : ℤ) < i ∧ i < (m : ℤ) - 1 := ⟨hi₁, hi₂⟩
      have hle : δ ≤ x ⟨i + 1, by rw [abs_lt]; omega⟩ - x ⟨i, by rw [abs_lt]; omega⟩ := by
        refine (min_le_right _ _).trans ?_
        split_ifs
        calc gaps.inf' hne _ ≤ _ := Finset.inf'_le _ hi_mem
          _ = _ := by split_ifs; rfl
      exact hk.trans_le hle
    · have hle : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
      exact hk.trans_le hle
    · have hle : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
      exact hk.trans_le hle

/-- **Continuous spine positivity inside `epsChamberOpen`**: for any `1 ≤ m`, `0 < T`, and
`w : OrderedZPath`, there exists `δ > 0` such that the path's own inner particle configuration
`s ↦ innerRestrict m (w (clampNNReal T s)).1` lies inside `epsChamberOpen m T ε w` for all
`s ∈ [0, T]` and all `ε < δ`. -/
theorem exists_pos_spine_mem_epsChamberOpen {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T)
    (w : OrderedZPath) :
    ∃ δ > 0, ∀ ⦃ε : ℝ⦄, ε < δ → ∀ ⦃s : ℝ⦄, s ∈ Icc 0 T →
      (s, innerRestrict m (w (clampNNReal T s)).1) ∈ epsChamberOpen m T ε w := by
  let idx : Finset ℤ := Finset.Ico (-(m : ℤ)) (m : ℤ)
  have hidx_ne : idx.Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hcont_gap : ∀ i : ℤ, Continuous (fun s : ℝ ↦
      (w (clampNNReal T s)).1 (i + 1) - (w (clampNNReal T s)).1 i) := fun i ↦
    ((continuous_apply (i + 1)).comp (continuous_subtype_val.comp
      (w.continuous.comp (continuous_clampNNReal T)))).sub
      ((continuous_apply i).comp (continuous_subtype_val.comp
        (w.continuous.comp (continuous_clampNNReal T))))
  have hmin : ∀ i ∈ idx, ∃ δ_i > 0, ∀ s ∈ Icc 0 T,
      δ_i ≤ (w (clampNNReal T s)).1 (i + 1) - (w (clampNNReal T s)).1 i := fun i _ ↦ by
    obtain ⟨s₀, hs₀, hle⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, ⟨le_rfl, hT.le⟩⟩ (hcont_gap i).continuousOn
    refine ⟨(w (clampNNReal T s₀)).1 (i + 1) - (w (clampNNReal T s₀)).1 i,
      sub_pos.mpr ((w (clampNNReal T s₀)).2 (by omega)), fun s hs ↦ hle hs⟩
  choose δ_fn hδ_pos hδ_le using hmin
  let δ : ℝ := idx.inf' hidx_ne fun i ↦ if hi : i ∈ idx then δ_fn i hi else 1
  have hδ : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    split_ifs
    exact hδ_pos i hi
  refine ⟨δ, hδ, fun ε hε s hs ↦ ?_⟩
  refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, fun i j hij ↦ (w _).2 hij, fun _ ↦ ?_⟩
  have hgap_all : ∀ i ∈ idx, ε < (w (clampNNReal T s)).1 (i + 1) - (w (clampNNReal T s)).1 i := by
    intro i hi
    have hle_δ : δ ≤ δ_fn i hi := by
      calc δ ≤ _ := Finset.inf'_le _ hi
        _ = _ := by split_ifs; rfl
    exact hε.trans_le (hle_δ.trans (hδ_le i hi s hs))
  refine ⟨fun i hi₁ hi₂ ↦ ?_, ?_, ?_⟩
  · simpa using hgap_all i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  · simpa using hgap_all (-(m : ℤ)) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  · have hm_mem : (m : ℤ) - 1 ∈ idx := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simpa [sub_add_cancel] using hgap_all ((m : ℤ) - 1) hm_mem

/-- **Chamber forward-path existence**: for any `1 ≤ m`, `0 ≤ t < u ≤ T`, `w : OrderedZPath`, and
points `x ∈ innerChamber m (outerRestrict m (w ⟨t, ht⟩).1)` and
`y ∈ innerChamber m (outerRestrict m (w ⟨u, hu⟩).1)`, there exists `k : ℕ` (and any larger `k'`)
such that `HasForwardPathIn (epsChamberOpen m T (1 / (k' + 1 : ℝ)) w) t x u y` holds. -/
theorem exists_forwardPathIn_epsChamberOpen_of_mem {m : ℕ} (hm : 1 ≤ m) {T t u : ℝ}
    (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ T) (w : OrderedZPath)
    {x y : EuclideanSpace ℝ (InnerIdx m)}
    (hx : x ∈ innerChamber m (outerRestrict m (w ⟨t, ht⟩).1))
    (hy : y ∈ innerChamber m (outerRestrict m (w ⟨u, ht.trans htu.le⟩).1)) :
    ∃ K : ℕ, ∀ k ≥ K,
      HasForwardPathIn (epsChamberOpen m T (1 / (k + 1 : ℝ)) w) t x u y := by
  have hT : 0 < T := by linarith
  obtain ⟨δ, hδ_pos, hspine⟩ := exists_pos_spine_mem_epsChamberOpen hm hT w
  rw [← iUnion_spaceTimeSlice_epsChamberOpen_inv_nat hm ht (htu.le.trans hu) w] at hx
  rw [← iUnion_spaceTimeSlice_epsChamberOpen_inv_nat hm (ht.trans htu.le) hu w] at hy
  obtain ⟨k₁, hk₁⟩ := mem_iUnion.mp hx
  obtain ⟨k₂, hk₂⟩ := mem_iUnion.mp hy
  obtain ⟨k₃, hk₃⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨max (max k₁ k₂) k₃, fun k hk ↦ ?_⟩
  have hk₁' : k₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk₂' : k₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk₃' : k₃ ≤ k := (le_max_right _ _).trans hk
  have hinv₁ : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) := by
    gcongr
  have hinv₂ : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((k₂ : ℝ) + 1) := by
    gcongr
  have hinv₃ : (1 : ℝ) / ((k : ℝ) + 1) < δ := by
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((k₃ : ℝ) + 1) := by gcongr
    exact hle.trans_lt hk₃
  let Q := epsChamberOpen m T (1 / ((k : ℝ) + 1)) w
  have hxQ : (t, x) ∈ Q := epsChamberOpen_anti hinv₁ w hk₁
  have hyQ : (u, y) ∈ Q := epsChamberOpen_anti hinv₂ w hk₂
  let σ : ℝ → EuclideanSpace ℝ (InnerIdx m) := fun s ↦ innerRestrict m (w (clampNNReal T s)).1
  have hσ_cont : ContinuousOn σ (Icc t u) :=
    ((continuous_innerRestrict m).comp (continuous_subtype_val.comp
      (w.continuous.comp (continuous_clampNNReal T)))).continuousOn
  have hσ_in : ∀ s ∈ Icc t u, (s, σ s) ∈ Q := fun s hs ↦
    hspine hinv₃ ⟨ht.trans hs.1, hs.2.trans hu⟩
  exact exists_forward_path_of_convex_slices
    (isBoundedOpenSpaceTime_epsChamberOpen m T _ w).isOpen htu hxQ hyQ
    (convex_spaceTimeSlice_epsChamberOpen m T _ w t)
    (convex_spaceTimeSlice_epsChamberOpen m T _ w u)
    hσ_cont hσ_in

end PathSpacesAndChambers

end PaperLib.ProbabilityTheory
