module

public import PaperLib.Probability.BrownianMotion.BrownianSheet
public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Probability.Gaussian.ContinuousModification
import PaperLib.Probability.Gaussian.WienerSpace.Isonormal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Multiparameter Increments, Brownian Sheet, Donsker, and Kac–Stroock Kernels

Foundational definitions, analytic identities, and canonical realizations for multiparameter
integration, multiparameter stochastic processes, and kernel-based approximations on parameter
boxes $[0, T] \subset \mathbb{R}_+^d$:

1. **Parameter box, rectangular increments, and $L^2([0, T])$ indicators**
   (`namespace MeasureTheory`):
   the $d$-dimensional parameter box $[0, T] = \prod_{i=1}^d [0, T_i]$ (`MeasureTheory.paramBox`),
   half-open rectangles $(s, t]$ (`MeasureTheory.openClosedRect`), restricted Lebesgue measure
   (`MeasureTheory.boxMeasure`), inclusion–exclusion rectangular increments $\Delta_s X(t)$
   (`MeasureTheory.rectIncrement`), axis-vanishing functions (`MeasureTheory.VanishesOnAxes`),
   $L^2([0, T])$ indicators (`MeasureTheory.boxIndicatorLp`, `MeasureTheory.rectIndicatorLp`,
   `MeasureTheory.mulBoxIndicatorLp`), and shifted lattice cubes and index grids
   (`MeasureTheory.latticeUnitCube`, `MeasureTheory.boxIndexSet`).
2. **Isonormal Brownian sheet and Wiener integral processes** (`namespace ProbabilityTheory`):
   `ProbabilityTheory.IsIsonormalBrownianSheet` and `ProbabilityTheory.IsWienerIntegralProcess`
   over $H = L^2([0, T])$, mean-zero and covariance formulas bridging to
   `ProbabilityTheory.IsBrownianSheet`, general existence via Hilbert-space embedding and
   Kolmogorov–Chentsov continuous modification, and negative sharpness benchmarks.
3. **Multiparameter Donsker kernels and random walks** (`namespace ProbabilityTheory`):
   `ProbabilityTheory.multiparameterDonskerKernel` and
   `ProbabilityTheory.multiparameterDonskerWalk` with axis-vanishing and rectangular-increment
   formulas.
4. **Multiparameter Poisson processes and Kac–Stroock kernels** (`namespace ProbabilityTheory`):
   the Cairoli–Walsh coordinate-supremum filtration (`ProbabilityTheory.coordSupFiltration`),
   multiparameter Poisson processes (`ProbabilityTheory.IsMultiparameterPoissonProcess`), canonical
   realizations at arbitrary intensity $\mu \ge 0$ via Poisson configuration measures
   (`ProbabilityTheory.isMultiparameterPoissonProcess_poissonConfigMeasure`), negative sharpness
   counterexamples, and Kac–Stroock kernels and primitives (`ProbabilityTheory.kacStroockKernel`,
   `ProbabilityTheory.kacStroockWalk`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Parameter Box, Rectangles, and Rectangular Increments -/

section BoxAndIncrements

variable {d : ℕ}

/-- The $d$-dimensional parameter box $[0, T] = \prod_{i=1}^d [0, T_i] \subset \mathbb{R}^d$. -/
def paramBox (T : Fin d → ℝ) : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) T

/-- Definitional expansion of `paramBox`. -/
theorem paramBox_def (T : Fin d → ℝ) : paramBox T = Set.Icc (0 : Fin d → ℝ) T := rfl

/-- Membership characterization for `paramBox`. -/
@[simp, grind =]
theorem mem_paramBox_iff {T x : Fin d → ℝ} :
    x ∈ paramBox T ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ T i := by
  simp only [paramBox, Set.mem_Icc, Pi.le_def, Pi.zero_apply]; exact forall_and.symm

/-- `paramBox T` equals the Cartesian product $\prod_{i=1}^d [0, T_i]$. -/
theorem paramBox_eq_univ_pi (T : Fin d → ℝ) :
    paramBox T = Set.univ.pi fun i : Fin d ↦ Set.Icc 0 (T i) := by
  ext x; simp only [paramBox, Set.mem_Icc, Set.mem_univ_pi, Pi.le_def, Pi.zero_apply, forall_and]

/-- Compactness of `paramBox T`. -/
theorem isCompact_paramBox (T : Fin d → ℝ) : IsCompact (paramBox T) := isCompact_Icc

/-- Measurability of `paramBox T`. -/
theorem measurableSet_paramBox (T : Fin d → ℝ) : MeasurableSet (paramBox T) := measurableSet_Icc

/-- The $d$-dimensional half-open rectangle $(s, t] = \prod_{i=1}^d (s_i, t_i]$. -/
def openClosedRect (s t : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i : Fin d ↦ Set.Ioc (s i) (t i)

/-- Definitional expansion of `openClosedRect`. -/
theorem openClosedRect_def (s t : Fin d → ℝ) :
    openClosedRect s t = Set.univ.pi fun i : Fin d ↦ Set.Ioc (s i) (t i) := rfl

/-- Membership characterization for `openClosedRect`. -/
@[simp, grind =]
theorem mem_openClosedRect_iff {s t x : Fin d → ℝ} :
    x ∈ openClosedRect s t ↔ ∀ i : Fin d, s i < x i ∧ x i ≤ t i := by simp [openClosedRect]

/-- Measurability of `openClosedRect s t`. -/
theorem measurableSet_openClosedRect (s t : Fin d → ℝ) :
    MeasurableSet (openClosedRect s t) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

/-- Volume of `openClosedRect s t`. -/
theorem volume_openClosedRect (s t : Fin d → ℝ) :
    volume (openClosedRect s t) = ∏ i : Fin d, ENNReal.ofReal (t i - s i) := by
  rw [openClosedRect_def]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ Real.volume_Ioc

/-- Lebesgue measure restricted to the parameter box $[0, T]$. -/
def boxMeasure (T : Fin d → ℝ) : Measure (Fin d → ℝ) := volume.restrict (paramBox T)

/-- Definitional expansion of `boxMeasure`. -/
theorem boxMeasure_def (T : Fin d → ℝ) : boxMeasure T = volume.restrict (paramBox T) := rfl

/-- `boxMeasure T` is a finite measure on $\mathbb{R}^d$. -/
instance isFiniteMeasure_boxMeasure (T : Fin d → ℝ) : IsFiniteMeasure (boxMeasure T) := by
  rw [boxMeasure_def, paramBox_eq_univ_pi]
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ < ∞
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top fun i _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

/-- Total volume of `paramBox T`. -/
theorem boxMeasure_univ (T : Fin d → ℝ) :
    boxMeasure T Set.univ = ∏ i : Fin d, ENNReal.ofReal (T i) := by
  rw [boxMeasure_def, paramBox_eq_univ_pi, Measure.restrict_apply_univ]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.volume_Icc, sub_zero]

/-- The corner of the rectangle $[s, t]$ obtained by choosing `s i` for `i ∈ J` and `t i`
otherwise. -/
def rectCorner (s t : Fin d → ℝ) (J : Finset (Fin d)) : Fin d → ℝ :=
  fun i ↦ if i ∈ J then s i else t i

/-- Definitional expansion of `rectCorner`. -/
theorem rectCorner_def (s t : Fin d → ℝ) (J : Finset (Fin d)) :
    rectCorner s t J = fun i ↦ if i ∈ J then s i else t i := rfl

/-- Coordinate evaluation of `rectCorner`. -/
@[simp, grind =]
theorem rectCorner_apply (s t : Fin d → ℝ) (J : Finset (Fin d)) (i : Fin d) :
    rectCorner s t J i = if i ∈ J then s i else t i := rfl

/-- `rectCorner s t ∅` equals `t`. -/
@[simp, grind =]
theorem rectCorner_empty (s t : Fin d → ℝ) : rectCorner s t ∅ = t := by ext i; simp

/-- When `s ≤ t`, every corner `rectCorner s t J` lies in `Set.Icc s t`. -/
theorem rectCorner_mem_Icc {s t : Fin d → ℝ} (hst : s ≤ t) (J : Finset (Fin d)) :
    rectCorner s t J ∈ Set.Icc s t := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> dsimp only [rectCorner] <;> split_ifs
  · exact le_rfl
  · exact hst i
  · exact hst i
  · exact le_rfl

/-- The $d$-dimensional rectangular increment $\Delta_s X(t)$ of
$X : (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$ over $(s, t]$, defined by
inclusion–exclusion over corners of $[s, t]$. -/
def rectIncrement (X : (Fin d → ℝ) → ℝ) (s t : Fin d → ℝ) : ℝ :=
  ∑ J : Finset (Fin d), (-1 : ℝ) ^ J.card * X (rectCorner s t J)

/-- Definitional expansion of `rectIncrement`. -/
theorem rectIncrement_def (X : (Fin d → ℝ) → ℝ) (s t : Fin d → ℝ) :
    rectIncrement X s t = ∑ J : Finset (Fin d), (-1 : ℝ) ^ J.card * X (rectCorner s t J) := rfl

/-- Linearity of `rectIncrement` in `X`. -/
theorem rectIncrement_add (X Y : (Fin d → ℝ) → ℝ) (s t : Fin d → ℝ) :
    rectIncrement (X + Y) s t = rectIncrement X s t + rectIncrement Y s t := by
  simp [rectIncrement, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `rectIncrement` in `X`. -/
theorem rectIncrement_smul (c : ℝ) (X : (Fin d → ℝ) → ℝ) (s t : Fin d → ℝ) :
    rectIncrement (c • X) s t = c * rectIncrement X s t := by
  simp only [rectIncrement, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun J _ ↦ by ring

private lemma sum_rectCorner_indicator_prod {s t u : Fin d → ℝ} (a b : Fin d → Set ℝ)
    (hfactor : ∀ J : Finset (Fin d),
      (Set.univ.pi fun i : Fin d ↦ if i ∈ J then a i else b i).indicator (fun _ ↦ (1 : ℝ)) u =
        ∏ i : Fin d, (if i ∈ J then a i else b i).indicator (fun _ ↦ (1 : ℝ)) (u i))
    (hcoord : ∀ i : Fin d,
      (-(a i).indicator (fun _ ↦ (1 : ℝ)) (u i) + (b i).indicator (fun _ ↦ (1 : ℝ)) (u i)) =
        (Set.Ioc (s i) (t i)).indicator (fun _ ↦ (1 : ℝ)) (u i)) :
    ∑ J : Finset (Fin d),
      (-1 : ℝ) ^ J.card *
        (Set.univ.pi fun i : Fin d ↦ if i ∈ J then a i else b i).indicator (fun _ ↦ (1 : ℝ)) u =
      (openClosedRect s t).indicator (fun _ ↦ (1 : ℝ)) u := by
  have hterm (J : Finset (Fin d)) :
      (-1 : ℝ) ^ J.card *
          (Set.univ.pi fun i : Fin d ↦ if i ∈ J then a i else b i).indicator (fun _ ↦ (1 : ℝ)) u =
        ∏ i : Fin d, if i ∈ J then -(a i).indicator (fun _ ↦ (1 : ℝ)) (u i)
          else (b i).indicator (fun _ ↦ (1 : ℝ)) (u i) := by
    rw [hfactor J]
    have hcard : (-1 : ℝ) ^ J.card = ∏ i : Fin d, if i ∈ J then (-1 : ℝ) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hcard, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ J <;> simp [hi]
  simp_rw [hterm]
  have hprod_add :
      ∏ i : Fin d, (-(a i).indicator (fun _ ↦ (1 : ℝ)) (u i) +
        (b i).indicator (fun _ ↦ (1 : ℝ)) (u i)) =
      ∑ J ∈ (Finset.univ : Finset (Fin d)).powerset,
        ∏ i : Fin d, if i ∈ J then -(a i).indicator (fun _ ↦ (1 : ℝ)) (u i)
          else (b i).indicator (fun _ ↦ (1 : ℝ)) (u i) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.prod_ite]
    congr 1 <;> congr 1 <;> ext i <;> simp
  rw [Finset.powerset_univ] at hprod_add
  rw [← hprod_add]
  simp_rw [hcoord]
  by_cases hmem : u ∈ openClosedRect s t
  · rw [Set.indicator_of_mem hmem]
    exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem ((mem_openClosedRect_iff.mp hmem) i) _
  · rw [Set.indicator_of_notMem hmem]
    rw [mem_openClosedRect_iff, not_forall] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

private lemma indicator_univ_pi_ite_eq_prod {u : Fin d → ℝ} (a b : Fin d → Set ℝ)
    (J : Finset (Fin d)) :
    (Set.univ.pi fun i : Fin d ↦ if i ∈ J then a i else b i).indicator (fun _ ↦ (1 : ℝ)) u =
      ∏ i : Fin d, (if i ∈ J then a i else b i).indicator (fun _ ↦ (1 : ℝ)) (u i) := by
  by_cases hmem : u ∈ Set.univ.pi fun i : Fin d ↦ if i ∈ J then a i else b i
  · rw [Set.indicator_of_mem hmem]
    exact (Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hmem i (Set.mem_univ i)) _).symm
  · rw [Set.indicator_of_notMem hmem]
    simp only [Set.mem_univ_pi, not_forall] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

/-- Inclusion–exclusion factorization of rectangle indicators on $\mathbb{R}_+^d$:
for $s \leq t$ and $u \geq 0$,
$\sum_{J \subseteq \mathrm{Fin}\, d} (-1)^{|J|} \mathbf{1}_{[0, c(s,t,J)]}(u) =
\mathbf{1}_{(s, t]}(u)$. -/
theorem sum_rectCorner_indicator_Icc {s t u : Fin d → ℝ}
    (hst : s ≤ t) (hu : 0 ≤ u) :
    ∑ J : Finset (Fin d),
      (-1 : ℝ) ^ J.card *
        (Set.Icc (0 : Fin d → ℝ) (rectCorner s t J)).indicator (fun _ ↦ (1 : ℝ)) u =
      (openClosedRect s t).indicator (fun _ ↦ (1 : ℝ)) u := by
  have hpi (J : Finset (Fin d)) :
      Set.Icc (0 : Fin d → ℝ) (rectCorner s t J) =
        Set.univ.pi fun i : Fin d ↦ if i ∈ J then Set.Icc 0 (s i) else Set.Icc 0 (t i) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_univ_pi, Pi.le_def, Pi.zero_apply, rectCorner_apply,
      ← forall_and]
    exact forall_congr' fun i ↦ by split_ifs <;> simp
  simp_rw [hpi]
  refine sum_rectCorner_indicator_prod (fun i ↦ Set.Icc 0 (s i)) (fun i ↦ Set.Icc 0 (t i))
    (indicator_univ_pi_ite_eq_prod _ _) fun i ↦ ?_
  have hui : 0 ≤ u i := hu i
  have hsti : s i ≤ t i := hst i
  by_cases h1 : u i ≤ s i
  · simp [hui, h1, h1.trans hsti]
  · push Not at h1
    by_cases h2 : u i ≤ t i <;> simp [hui, h1, h2, not_le.mpr h1]

/-- Inclusion–exclusion factorization for half-open boxes $(0, c(s, t, J)]$:
for $0 \leq s \leq t$ and all $u \in \mathbb{R}^d$,
$\sum_{J \subseteq \mathrm{Fin}\, d} (-1)^{|J|} \mathbf{1}_{(0, c(s,t,J)]}(u) =
\mathbf{1}_{(s, t]}(u)$. -/
theorem sum_rectCorner_indicator_openClosedRect_zero {s t : Fin d → ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (u : Fin d → ℝ) :
    ∑ J : Finset (Fin d),
      (-1 : ℝ) ^ J.card *
        (openClosedRect 0 (rectCorner s t J)).indicator (fun _ ↦ (1 : ℝ)) u =
      (openClosedRect s t).indicator (fun _ ↦ (1 : ℝ)) u := by
  have hpi (J : Finset (Fin d)) :
      openClosedRect 0 (rectCorner s t J) =
        Set.univ.pi fun i : Fin d ↦ if i ∈ J then Set.Ioc 0 (s i) else Set.Ioc 0 (t i) := by
    ext x
    simp only [mem_openClosedRect_iff, Pi.zero_apply, rectCorner_apply, Set.mem_univ_pi]
    exact forall_congr' fun i ↦ by split_ifs <;> simp
  simp_rw [hpi]
  refine sum_rectCorner_indicator_prod (fun i ↦ Set.Ioc 0 (s i)) (fun i ↦ Set.Ioc 0 (t i))
    (indicator_univ_pi_ite_eq_prod _ _) fun i ↦ ?_
  have hsi : 0 ≤ s i := hs i
  have hsti : s i ≤ t i := hst i
  by_cases h0 : 0 < u i
  · by_cases h1 : u i ≤ s i
    · simp [h0, h1, h1.trans hsti]
    · push Not at h1
      by_cases h2 : u i ≤ t i <;> simp [h0, h1, h2, not_le.mpr h1]
  · push Not at h0
    simp [not_lt.mpr h0, not_lt.mpr (h0.trans hsi)]

/-- For any integrable function $\varphi$ on $[0, T]$, the cumulative integral
$X(x) = \int_{[0, x]} \varphi(u)\, du$ has rectangular increment
$\Delta_s X(t) = \int_{(s, t]} \varphi(u)\, du$ for all $0 \leq s \leq t \leq T$. -/
theorem rectIncrement_integral_Icc {T s t : Fin d → ℝ} {φ : (Fin d → ℝ) → ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hφ : IntegrableOn φ (paramBox T) volume) :
    rectIncrement (fun x ↦ ∫ u in Set.Icc (0 : Fin d → ℝ) x, φ u) s t =
      ∫ u in openClosedRect s t, φ u := by
  have hint_corner (J : Finset (Fin d)) :
      ∫ u in Set.Icc (0 : Fin d → ℝ) (rectCorner s t J), φ u =
        ∫ u in paramBox T,
          (Set.Icc (0 : Fin d → ℝ) (rectCorner s t J)).indicator (fun _ ↦ (1 : ℝ)) u * φ u := by
    have hsub : Set.Icc (0 : Fin d → ℝ) (rectCorner s t J) ⊆ paramBox T := fun u hu ↦
      ⟨hu.1, hu.2.trans ((rectCorner_mem_Icc hst J).2.trans htT)⟩
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator (measurableSet_paramBox T)]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    by_cases huT : u ∈ paramBox T
    · rw [Set.indicator_of_mem huT]
      by_cases hu : u ∈ Set.Icc (0 : Fin d → ℝ) (rectCorner s t J) <;> simp [hu]
    · rw [Set.indicator_of_notMem huT, Set.indicator_of_notMem (fun h ↦ huT (hsub h))]
  rw [rectIncrement_def]
  simp_rw [hint_corner, ← integral_const_mul]
  rw [← MeasureTheory.integral_finsetSum]
  · have hsub_ioc : openClosedRect s t ⊆ paramBox T := fun u hu ↦
      ⟨fun i ↦ (hs i).trans ((mem_openClosedRect_iff.mp hu) i).1.le,
        fun i ↦ ((mem_openClosedRect_iff.mp hu) i).2.trans (htT i)⟩
    have hrhs : ∫ u in openClosedRect s t, φ u =
        ∫ u in paramBox T, (openClosedRect s t).indicator φ u := by
      rw [← MeasureTheory.integral_indicator (measurableSet_openClosedRect s t),
        ← MeasureTheory.integral_indicator (measurableSet_paramBox T)]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases huT : u ∈ paramBox T
      · rw [Set.indicator_of_mem huT]
      · rw [Set.indicator_of_notMem huT, Set.indicator_of_notMem (fun h ↦ huT (hsub_ioc h))]
    rw [hrhs]
    refine setIntegral_congr_fun (measurableSet_paramBox T) fun u hu ↦ ?_
    have hmul := congrArg (· * φ u) (sum_rectCorner_indicator_Icc hst hu.1)
    by_cases hmem : u ∈ openClosedRect s t <;>
      simpa [Finset.sum_mul, mul_assoc, hmem] using hmul
  · intro J _
    have hsub : Set.Icc (0 : Fin d → ℝ) (rectCorner s t J) ⊆ paramBox T := fun u hu ↦
      ⟨hu.1, hu.2.trans ((rectCorner_mem_Icc hst J).2.trans htT)⟩
    have heq : Set.EqOn
        ((Set.Icc (0 : Fin d → ℝ) (rectCorner s t J)).indicator (fun _ ↦ (1 : ℝ)) * φ)
        ((Set.Icc (0 : Fin d → ℝ) (rectCorner s t J)).indicator φ) (paramBox T) := fun u _ ↦ by
      by_cases hu : u ∈ Set.Icc (0 : Fin d → ℝ) (rectCorner s t J) <;> simp [hu]
    exact (IntegrableOn.congr_fun
      ((hφ.mono_set hsub).integrable_indicator measurableSet_Icc).integrableOn
      heq.symm (measurableSet_paramBox T)).const_mul _

/-- Predicate asserting that $X : (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$ vanishes along
the coordinate axes (whenever at least one coordinate is zero). -/
def VanishesOnAxes (X : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x : Fin d → ℝ, (∃ i : Fin d, x i = 0) → X x = 0

/-- Definitional characterization of `VanishesOnAxes`. -/
@[simp, grind =]
theorem vanishesOnAxes_iff {X : (Fin d → ℝ) → ℝ} :
    VanishesOnAxes X ↔ ∀ x : Fin d → ℝ, (∃ i : Fin d, x i = 0) → X x = 0 := Iff.rfl

/-- Positive benchmark: the coordinate product $x \mapsto \prod_i x_i$ vanishes on all axes. -/
theorem vanishesOnAxes_prod (d : ℕ) :
    VanishesOnAxes (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) := fun _ ⟨i, hi⟩ ↦
  Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- Negative benchmark: the constant function $1$ fails `VanishesOnAxes` in dimension $\ge 1$. -/
theorem not_vanishesOnAxes_const_one (d : ℕ) :
    ¬ VanishesOnAxes (fun _ : Fin (d + 1) → ℝ ↦ (1 : ℝ)) := by
  intro h
  have h0 : (1 : ℝ) = 0 := h 0 ⟨0, rfl⟩
  norm_num at h0

/-- If `X` vanishes along the axes, then $\Delta_0 X(t) = X(t)$. -/
theorem rectIncrement_zero_left_of_vanishesOnAxes {X : (Fin d → ℝ) → ℝ}
    (hX : VanishesOnAxes X) (t : Fin d → ℝ) : rectIncrement X 0 t = X t := by
  rw [rectIncrement_def, Finset.sum_eq_single ∅]
  · simp
  · intro J _ hJ
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
    simp [hX (rectCorner 0 t J) ⟨i, by simp [hi]⟩]
  · intro h; exact absurd (Finset.mem_univ ∅) h

/-- If $s_i = t_i$ for some coordinate $i$, then $\Delta_s X(t) = 0$. -/
theorem rectIncrement_eq_zero_of_coord_eq (X : (Fin d → ℝ) → ℝ) {s t : Fin d → ℝ}
    {i : Fin d} (hst : s i = t i) : rectIncrement X s t = 0 := by
  rw [rectIncrement_def]
  refine Finset.sum_involution (fun J _ ↦ symmDiff J {i}) (fun J _ ↦ ?_)
    (fun J _ _ h ↦ Finset.singleton_ne_empty i (symmDiff_eq_left.mp h))
    (fun _ _ ↦ Finset.mem_univ _) (fun J _ ↦ symmDiff_symmDiff_cancel_right {i} J)
  have hcorner : rectCorner s t (symmDiff J {i}) = rectCorner s t J := by
    ext j; by_cases hj : j = i
    · subst hj; by_cases hmem : j ∈ J <;> simp [hmem, hst]
    · simp [rectCorner, Finset.mem_symmDiff, hj]
  rw [hcorner]
  by_cases hmem : i ∈ J
  · have hcard : (symmDiff J {i}).card + 1 = J.card := by
      rw [show symmDiff J {i} = J.erase i from by
        ext j; by_cases hji : j = i <;> simp [Finset.mem_symmDiff, hji, hmem]]
      exact Finset.card_erase_add_one hmem
    rw [← hcard, pow_succ]; ring
  · have hcard : (symmDiff J {i}).card = J.card + 1 := by
      rw [show symmDiff J {i} = insert i J from by
        ext j; by_cases hji : j = i <;> simp [Finset.mem_symmDiff, hji, hmem]]
      exact Finset.card_insert_of_notMem hmem
    rw [hcard, pow_succ]; ring

end BoxAndIncrements

/-! ### 2. $L^2([0, T])$ Box and Rectangle Indicators and Lattice Cubes -/

section BoxLpAndLattice

variable {d : ℕ}

/-- The indicator $\mathbf{1}_{[0, t]}$ viewed in $L^2([0, T])$. -/
def boxIndicatorLp (T t : Fin d → ℝ) : Lp ℝ 2 (boxMeasure T) :=
  indicatorConstLp 2 (s := Set.Icc (0 : Fin d → ℝ) t) measurableSet_Icc
    (measure_ne_top (boxMeasure T) _) (1 : ℝ)

/-- Almost-everywhere evaluation of `boxIndicatorLp`. -/
theorem coeFn_boxIndicatorLp (T t : Fin d → ℝ) :
    ⇑(boxIndicatorLp T t) =ᵐ[boxMeasure T]
      (Set.Icc (0 : Fin d → ℝ) t).indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn

/-- The rectangular indicator $\mathbf{1}_{(s, t]}$ viewed in $L^2([0, T])$. -/
def rectIndicatorLp (T s t : Fin d → ℝ) : Lp ℝ 2 (boxMeasure T) :=
  indicatorConstLp 2 (s := openClosedRect s t) (measurableSet_openClosedRect s t)
    (measure_ne_top (boxMeasure T) _) (1 : ℝ)

/-- Almost-everywhere evaluation of `rectIndicatorLp`. -/
theorem coeFn_rectIndicatorLp (T s t : Fin d → ℝ) :
    ⇑(rectIndicatorLp T s t) =ᵐ[boxMeasure T]
      (openClosedRect s t).indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn

/-- Pointwise multiplication $f \cdot \mathbf{1}_{[0, t]}$ in $L^2([0, T])$. -/
def mulBoxIndicatorLp {T : Fin d → ℝ} (f : Lp ℝ 2 (boxMeasure T)) (t : Fin d → ℝ) :
    Lp ℝ 2 (boxMeasure T) :=
  MemLp.toLp ((Set.Icc (0 : Fin d → ℝ) t).indicator ⇑f)
    (MemLp.indicator (measurableSet_Icc (α := Fin d → ℝ)).nullMeasurableSet (Lp.memLp f))

/-- Almost-everywhere evaluation of `mulBoxIndicatorLp`. -/
theorem coeFn_mulBoxIndicatorLp {T : Fin d → ℝ} (f : Lp ℝ 2 (boxMeasure T)) (t : Fin d → ℝ) :
    ⇑(mulBoxIndicatorLp f t) =ᵐ[boxMeasure T] (Set.Icc (0 : Fin d → ℝ) t).indicator ⇑f :=
  MemLp.coeFn_toLp _

/-- Truncating the zero function in $L^2([0, T])$ yields zero. -/
@[simp]
theorem mulBoxIndicatorLp_zero (T t : Fin d → ℝ) :
    mulBoxIndicatorLp (0 : Lp ℝ 2 (boxMeasure T)) t = 0 := by
  refine Lp.ext (EventuallyEq.trans (coeFn_mulBoxIndicatorLp _ t) ?_)
  filter_upwards [Lp.coeFn_zero ℝ 2 (boxMeasure T)] with u hu
  rw [Set.indicator_apply, hu]
  split_ifs <;> simp

/-- Truncating $\mathbf{1}_{[0, T]}$ by $\mathbf{1}_{[0, t]}$ for $t \in [0, T]$ recovers
$\mathbf{1}_{[0, t]}$ in $L^2([0, T])$. -/
theorem mulBoxIndicatorLp_boxIndicatorLp {T t : Fin d → ℝ} (ht : t ∈ paramBox T) :
    mulBoxIndicatorLp (boxIndicatorLp T T) t = boxIndicatorLp T t := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulBoxIndicatorLp (boxIndicatorLp T T) t, coeFn_boxIndicatorLp T T,
    coeFn_boxIndicatorLp T t] with u hu1 huT hut
  rw [hu1, hut]
  by_cases hum : u ∈ Set.Icc (0 : Fin d → ℝ) t
  · have huT_mem : u ∈ Set.Icc (0 : Fin d → ℝ) T := ⟨hum.1, hum.2.trans ht.2⟩
    rw [Set.indicator_of_mem hum, huT, Set.indicator_of_mem huT_mem, Set.indicator_of_mem hum]
  · simp [hum]

/-- Covariance inner product of two box indicators in $L^2([0, T])$:
$\langle \mathbf{1}_{[0, s]}, \mathbf{1}_{[0, t]} \rangle_{L^2([0, T])} =
\prod_{i=1}^d (s_i \wedge t_i)$ for $0 \leq s \leq T$ and $0 \leq t$. -/
theorem inner_boxIndicatorLp {T s t : Fin d → ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hsT : s ≤ T) :
    inner ℝ (boxIndicatorLp T s) (boxIndicatorLp T t) = ∏ i : Fin d, min (s i) (t i) := by
  rw [L2.inner_def]
  have hcongr :
      (fun u ↦ inner ℝ ((boxIndicatorLp T s) u) ((boxIndicatorLp T t) u)) =ᵐ[boxMeasure T]
        (Set.Icc (0 : Fin d → ℝ) (fun i ↦ min (s i) (t i))).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [coeFn_boxIndicatorLp T s, coeFn_boxIndicatorLp T t] with u hus hut
    rw [hus, hut, RCLike.inner_apply, conj_trivial]
    have hmin : u ∈ Set.Icc (0 : Fin d → ℝ) (fun i ↦ min (s i) (t i)) ↔
        u ∈ Set.Icc (0 : Fin d → ℝ) s ∧ u ∈ Set.Icc (0 : Fin d → ℝ) t := by
      simp only [Set.mem_Icc, Pi.le_def, le_min_iff, forall_and]; tauto
    by_cases hs_m : u ∈ Set.Icc (0 : Fin d → ℝ) s <;>
      by_cases ht_m : u ∈ Set.Icc (0 : Fin d → ℝ) t <;>
      simp [hs_m, ht_m, hmin]
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Icc, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real]
  have hsub : Set.Icc (0 : Fin d → ℝ) (fun i ↦ min (s i) (t i)) ⊆ paramBox T := fun u hu ↦
    ⟨hu.1, fun i ↦ (hu.2 i).trans ((min_le_left _ _).trans (hsT i))⟩
  rw [boxMeasure_def, Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub]
  have hpi : Set.Icc (0 : Fin d → ℝ) (fun i ↦ min (s i) (t i)) =
      Set.univ.pi fun i : Fin d ↦ Set.Icc 0 (min (s i) (t i)) := by ext x; simp [Pi.le_def]
  rw [hpi]
  change ((Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _).toReal = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_min (hs i) (ht i))]

/-- The shifted half-open unit cube $[k, k + 1) = \prod_{i=1}^d [k_i, k_i + 1) \subset \mathbb{R}^d$
anchored at the integer multi-index $k \in \mathbb{N}^d$. -/
def latticeUnitCube (k : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i : Fin d ↦ Set.Ico (k i : ℝ) ((k i : ℝ) + 1)

/-- Definitional expansion of `latticeUnitCube`. -/
theorem latticeUnitCube_def (k : Fin d → ℕ) :
    latticeUnitCube k = Set.univ.pi fun i : Fin d ↦ Set.Ico (k i : ℝ) ((k i : ℝ) + 1) := rfl

/-- Membership characterization for `latticeUnitCube`. -/
@[simp, grind =]
theorem mem_latticeUnitCube_iff {k : Fin d → ℕ} {x : Fin d → ℝ} :
    x ∈ latticeUnitCube k ↔ ∀ i : Fin d, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1 := by
  simp [latticeUnitCube]

/-- Measurability of `latticeUnitCube k`. -/
theorem measurableSet_latticeUnitCube (k : Fin d → ℕ) : MeasurableSet (latticeUnitCube k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- Finite grid of multi-indices covering $[0, n T]$. -/
def boxIndexSet (n : ℕ) (T : Fin d → ℝ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (⌊(n : ℝ) * T i⌋₊ + 1)

/-- Membership characterization for `boxIndexSet`. -/
theorem mem_boxIndexSet_iff {n : ℕ} {T : Fin d → ℝ} {k : Fin d → ℕ} :
    k ∈ boxIndexSet n T ↔ ∀ i : Fin d, k i ≤ ⌊(n : ℝ) * T i⌋₊ := by simp [boxIndexSet]

/-- For $u \leq n \cdot T$, the floor multi-index $k_i = \lfloor u_i \rfloor_+$
belongs to `boxIndexSet n T`. -/
theorem floor_mem_boxIndexSet {n : ℕ} {T u : Fin d → ℝ} (huT : u ≤ (n : ℝ) • T) :
    (fun i ↦ ⌊u i⌋₊) ∈ boxIndexSet n T :=
  mem_boxIndexSet_iff.mpr fun i ↦ Nat.floor_mono (huT i)

end BoxLpAndLattice

end MeasureTheory

namespace ProbabilityTheory

/-! ### 3. Isonormal Brownian Sheet and Wiener Integral Processes -/

section BrownianSheetAndWienerIntegral

variable {d : ℕ}

/-- A continuous process $\tilde{W} : \Omega' \to C([0, T], \mathbb{R})$ on a nonnegative box
$[0, T]$ ($0 \le T$) is an **isonormal Brownian sheet** associated with an isonormal Gaussian
process $W$ over $L^2([0, T])$ if $\tilde{W}(t) =^{\text{a.s.}} W(\mathbf{1}_{[0, t]})$ for every
$t \in [0, T]$. -/
def IsIsonormalBrownianSheet {Ω' : Type*} [MeasurableSpace Ω'] {T : Fin d → ℝ}
    (W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)) (P' : Measure Ω')
    (Wtilde : Ω' → C(paramBox T, ℝ)) : Prop :=
  0 ≤ T ∧ IsIsonormalProcess W P' ∧
    ∀ t : paramBox T, (fun ω ↦ Wtilde ω t) =ᵐ[P'] W (boxIndicatorLp T t.1)

/-- Characterization of `IsIsonormalBrownianSheet`. -/
theorem isIsonormalBrownianSheet_iff {Ω' : Type*} [MeasurableSpace Ω'] {T : Fin d → ℝ}
    {W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)} {P' : Measure Ω'}
    {Wtilde : Ω' → C(paramBox T, ℝ)} :
    IsIsonormalBrownianSheet W P' Wtilde ↔
      0 ≤ T ∧ IsIsonormalProcess W P' ∧
        ∀ t : paramBox T, (fun ω ↦ Wtilde ω t) =ᵐ[P'] W (boxIndicatorLp T t.1) := Iff.rfl

namespace IsIsonormalBrownianSheet

variable {Ω' : Type*} [MeasurableSpace Ω'] {T : Fin d → ℝ}
  {W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)} {P' : Measure Ω'}
  {Wtilde : Ω' → C(paramBox T, ℝ)}

/-- The upper corner $T$ of an `IsIsonormalBrownianSheet` is nonnegative. -/
theorem box_nonneg (hW : IsIsonormalBrownianSheet W P' Wtilde) : 0 ≤ T := hW.1

/-- Underlying isonormal Gaussian process of an `IsIsonormalBrownianSheet`. -/
theorem isIsonormalProcess (hW : IsIsonormalBrownianSheet W P' Wtilde) :
    IsIsonormalProcess W P' := hW.2.1

/-- Underlying probability measure of an `IsIsonormalBrownianSheet`. -/
theorem isProbabilityMeasure (hW : IsIsonormalBrownianSheet W P' Wtilde) :
    IsProbabilityMeasure P' := hW.isIsonormalProcess.isProbabilityMeasure

/-- Almost-everywhere measurability of coordinate evaluations of `IsIsonormalBrownianSheet`. -/
theorem aemeasurable_eval (hW : IsIsonormalBrownianSheet W P' Wtilde) (t : paramBox T) :
    AEMeasurable (fun ω ↦ Wtilde ω t) P' :=
  (hW.isIsonormalProcess.measurable (boxIndicatorLp T t.1)).aemeasurable.congr (hW.2.2 t).symm

/-- Every coordinate evaluation of an `IsIsonormalBrownianSheet` has expectation zero. -/
theorem integral_eval_eq_zero (hW : IsIsonormalBrownianSheet W P' Wtilde) (t : paramBox T) :
    ∫ ω, Wtilde ω t ∂P' = 0 := by
  rw [integral_congr_ae (hW.2.2 t)]; exact hW.isIsonormalProcess.integral_eq_zero _

/-- Covariance of an `IsIsonormalBrownianSheet`:
$\mathrm{Cov}(\tilde{W}(s), \tilde{W}(t)) = \prod_{i=1}^d \min(s_i, t_i)$ for
$s, t \in [0, T]$. -/
theorem covariance_eval (hW : IsIsonormalBrownianSheet W P' Wtilde) (s t : paramBox T) :
    cov[fun ω ↦ Wtilde ω s, fun ω ↦ Wtilde ω t; P'] = ∏ i : Fin d, min (s.1 i) (t.1 i) := by
  have _ : IsProbabilityMeasure P' := hW.isProbabilityMeasure
  have hcongr :
      cov[fun ω ↦ Wtilde ω s, fun ω ↦ Wtilde ω t; P'] =
        cov[W (boxIndicatorLp T s.1), W (boxIndicatorLp T t.1); P'] := by
    simp only [covariance, integral_congr_ae (hW.2.2 s), integral_congr_ae (hW.2.2 t)]
    exact integral_congr_ae ((hW.2.2 s).mp ((hW.2.2 t).mono fun ω htω hsω ↦ by
      dsimp only at hsω htω ⊢; rw [hsω, htω]))
  rw [hcongr, covariance_eq_sub
    (hW.isIsonormalProcess.memLp _ (by norm_num))
    (hW.isIsonormalProcess.memLp _ (by norm_num)),
    hW.isIsonormalProcess.integral_eq_zero _, hW.isIsonormalProcess.integral_eq_zero _,
    mul_zero, sub_zero]
  exact (hW.isIsonormalProcess.integral_mul _ _).trans (inner_boxIndicatorLp s.2.1 t.2.1 s.2.2)

/-- An `IsIsonormalBrownianSheet` vanishes almost surely along every coordinate hyperplane
$t_i = 0$. -/
theorem ae_eq_zero_of_coord_zero (hW : IsIsonormalBrownianSheet W P' Wtilde)
    {t : paramBox T} {i : Fin d} (hti : t.1 i = 0) :
    ∀ᵐ ω ∂P', Wtilde ω t = 0 := by
  have _ : IsProbabilityMeasure P' := hW.isProbabilityMeasure
  have hnorm : ‖boxIndicatorLp T t.1‖ = 0 := sq_eq_zero_iff.mp <| by
    rw [← real_inner_self_eq_norm_sq, inner_boxIndicatorLp t.2.1 t.2.1 t.2.2]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hti])
  have hdirac : P'.map (W (boxIndicatorLp T t.1)) = Measure.dirac 0 := by
    have hnn : ‖boxIndicatorLp T t.1‖₊ = 0 := Subtype.ext hnorm
    rw [(hW.isIsonormalProcess.hasLaw (boxIndicatorLp T t.1)).map_eq, hnn]; simp
  have hzero : P' ((W (boxIndicatorLp T t.1)) ⁻¹' ({0}ᶜ : Set ℝ)) = 0 := by
    rw [← Measure.map_apply (hW.isIsonormalProcess.measurable _)
      (measurableSet_singleton (0 : ℝ)).compl, hdirac]
    simp
  have hae : ∀ᵐ ω ∂P', W (boxIndicatorLp T t.1) ω = 0 := by
    rw [ae_iff]; exact hzero
  filter_upwards [hW.2.2 t, hae] with ω h1 h2 using h1.trans h2

end IsIsonormalBrownianSheet

private lemma isGaussianProcess_isonormal {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {T : Type*} (f : T → H) :
    IsGaussianProcess (fun t ω ↦ W (f t) ω) P where
  hasGaussianLaw I := by
    classical
    have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
    refine ⟨AEMeasurable.of_eval fun i ↦ (hW.measurable (f i.1)).aemeasurable, ?_⟩
    refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
    let hL : H := ∑ i : I, L (Pi.single i 1) • f i.1
    have hcomp : (fun x : I → ℝ ↦ L x) ∘ (fun ω (i : I) ↦ W (f i.1) ω) = W hL := by
      ext ω
      have hx : (fun i : I ↦ W (f i.1) ω) = ∑ i : I, W (f i.1) ω • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      calc
        L (fun i : I ↦ W (f i.1) ω)
            = L (∑ i : I, W (f i.1) ω • Pi.single i (1 : ℝ)) := by rw [← hx]
        _ = ∑ i : I, L (Pi.single i 1) * W (f i.1) ω := by
            simp only [map_sum, map_smul, smul_eq_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = W hL ω := by
            dsimp [hL]; simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine ⟨0, ‖hL‖₊ ^ 2, ?_⟩
    change Measure.map (⇑L) (Measure.map (fun ω (i : I) ↦ W (f i.1) ω) P) = _
    rw [Measure.map_map L.continuous.measurable (Measurable.of_eval fun i ↦
      hW.measurable (f i.1)), hcomp]
    exact (hW.hasLaw hL).map_eq

/-- Restricting an `IsIsonormalBrownianSheet` on $[0, 1]^p$ to `Cube01 p` yields a canonical
`ProbabilityTheory.IsBrownianSheet`. -/
theorem IsIsonormalBrownianSheet.isBrownianSheet {p : ℕ} {Ω' : Type*} [MeasurableSpace Ω']
    {W : Lp ℝ 2 (boxMeasure (fun _ : Fin p ↦ (1 : ℝ))) →ₗ[ℝ] (Ω' → ℝ)}
    {P' : Measure Ω'} {Wtilde : Ω' → C(paramBox (fun _ : Fin p ↦ (1 : ℝ)), ℝ)}
    (hW : IsIsonormalBrownianSheet W P' Wtilde) :
    IsBrownianSheet p
      (fun (t : Cube01 p) ω ↦ Wtilde ω ⟨fun i ↦ (t i : ℝ),
        fun i ↦ (t i).2.1, fun i ↦ (t i).2.2⟩) P' := by
  let emb : Cube01 p → paramBox (fun _ : Fin p ↦ (1 : ℝ)) :=
    fun t ↦ ⟨fun i ↦ (t i : ℝ), fun i ↦ (t i).2.1, fun i ↦ (t i).2.2⟩
  have hgp : IsGaussianProcess (fun t : Cube01 p ↦ W (boxIndicatorLp _ (emb t).1)) P' :=
    isGaussianProcess_isonormal hW.isIsonormalProcess (fun t ↦ boxIndicatorLp _ (emb t).1)
  rw [isBrownianSheet_iff]
  refine ⟨hgp.congr fun t ↦ (hW.2.2 (emb t)).symm, fun t ↦ hW.integral_eval_eq_zero (emb t),
    fun s t ↦ ?_⟩
  rw [hW.covariance_eval (emb s) (emb t), brownianSheetCov_def]

/-- A continuous process $X : \Omega' \to C([0, T], \mathbb{R})$ on a nonnegative box $[0, T]$
($0 \le T$) is the **Wiener integral process** $X(t) = \int_{[0, t]} f(u)\, W(du)$ of
$f \in L^2([0, T])$ if $X(t) =^{\text{a.s.}} W(f \cdot \mathbf{1}_{[0, t]})$ for every
$t \in [0, T]$. -/
def IsWienerIntegralProcess {Ω' : Type*} [MeasurableSpace Ω'] {T : Fin d → ℝ}
    (W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)) (P' : Measure Ω')
    (f : Lp ℝ 2 (boxMeasure T)) (X : Ω' → C(paramBox T, ℝ)) : Prop :=
  0 ≤ T ∧ IsIsonormalProcess W P' ∧
    ∀ t : paramBox T, (fun ω ↦ X ω t) =ᵐ[P'] W (mulBoxIndicatorLp f t.1)

/-- Characterization of `IsWienerIntegralProcess`. -/
theorem isWienerIntegralProcess_iff {Ω' : Type*} [MeasurableSpace Ω'] {T : Fin d → ℝ}
    {W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)} {P' : Measure Ω'}
    {f : Lp ℝ 2 (boxMeasure T)} {X : Ω' → C(paramBox T, ℝ)} :
    IsWienerIntegralProcess W P' f X ↔
      0 ≤ T ∧ IsIsonormalProcess W P' ∧
        ∀ t : paramBox T, (fun ω ↦ X ω t) =ᵐ[P'] W (mulBoxIndicatorLp f t.1) := Iff.rfl

namespace IsWienerIntegralProcess

variable {Ω' : Type*} [MeasurableSpace Ω'] {T : Fin d → ℝ}
  {W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)} {P' : Measure Ω'}
  {f : Lp ℝ 2 (boxMeasure T)} {X : Ω' → C(paramBox T, ℝ)}

/-- The upper corner $T$ of an `IsWienerIntegralProcess` is nonnegative. -/
theorem box_nonneg (hX : IsWienerIntegralProcess W P' f X) : 0 ≤ T := hX.1

/-- Underlying isonormal Gaussian process of an `IsWienerIntegralProcess`. -/
theorem isIsonormalProcess (hX : IsWienerIntegralProcess W P' f X) : IsIsonormalProcess W P' :=
  hX.2.1

/-- Underlying probability measure of an `IsWienerIntegralProcess`. -/
theorem isProbabilityMeasure (hX : IsWienerIntegralProcess W P' f X) : IsProbabilityMeasure P' :=
  hX.isIsonormalProcess.isProbabilityMeasure

/-- For any finite linear combination of Wiener integrals at $t_1, \dots, t_k \in [0, T]$,
$\sum_{j=1}^k a_j X(t_j)$ agrees $P'$-a.s. with
$W(\sum_{j=1}^k a_j (f \cdot \mathbf{1}_{[0, t_j]}))$. -/
theorem ae_eq_linear_comb (hX : IsWienerIntegralProcess W P' f X) {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (t : ι → paramBox T) :
    (fun ω ↦ ∑ j ∈ s, a j * X ω (t j)) =ᵐ[P']
      W (∑ j ∈ s, a j • mulBoxIndicatorLp f (t j).1) := by
  have hall : ∀ᵐ ω ∂P', ∀ j ∈ s, X ω (t j) = W (mulBoxIndicatorLp f (t j).1) ω :=
    (Filter.eventually_all_finset s).mpr fun j _ ↦ hX.2.2 (t j)
  filter_upwards [hall] with ω hω
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, hω j hj]

/-- Every coordinate evaluation of an `IsWienerIntegralProcess` has expectation zero. -/
theorem integral_eval_eq_zero (hX : IsWienerIntegralProcess W P' f X) (t : paramBox T) :
    ∫ ω, X ω t ∂P' = 0 := by
  rw [integral_congr_ae (hX.2.2 t)]; exact hX.isIsonormalProcess.integral_eq_zero _

end IsWienerIntegralProcess

/-- Every `IsIsonormalBrownianSheet` is the Wiener integral process of $\mathbf{1}_{[0, T]}$. -/
theorem IsIsonormalBrownianSheet.isWienerIntegralProcess {Ω' : Type*} [MeasurableSpace Ω']
    {T : Fin d → ℝ} {W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)} {P' : Measure Ω'}
    {Wtilde : Ω' → C(paramBox T, ℝ)} (hW : IsIsonormalBrownianSheet W P' Wtilde) :
    IsWienerIntegralProcess W P' (boxIndicatorLp T T) Wtilde :=
  ⟨hW.box_nonneg, hW.isIsonormalProcess, fun t ↦ by
    rw [mulBoxIndicatorLp_boxIndicatorLp t.2]; exact hW.2.2 t⟩

/-- Equivalence between `IsIsonormalBrownianSheet` and `IsWienerIntegralProcess` for
$f = \mathbf{1}_{[0, T]}$. -/
theorem isIsonormalBrownianSheet_iff_isWienerIntegralProcess_boxIndicatorLp {Ω' : Type*}
    [MeasurableSpace Ω'] {T : Fin d → ℝ} {W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)}
    {P' : Measure Ω'} {Wtilde : Ω' → C(paramBox T, ℝ)} :
    IsIsonormalBrownianSheet W P' Wtilde ↔
      IsWienerIntegralProcess W P' (boxIndicatorLp T T) Wtilde :=
  ⟨IsIsonormalBrownianSheet.isWienerIntegralProcess, fun hX ↦
    ⟨hX.box_nonneg, hX.isIsonormalProcess, fun t ↦ by
      rw [← mulBoxIndicatorLp_boxIndicatorLp t.2]; exact hX.2.2 t⟩⟩

private lemma separableSpace_lp_boxMeasure (T : Fin d → ℝ) :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 (boxMeasure T)) := by
  let K := paramBox T
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_paramBox T)
  let μK : Measure K := (volume : Measure (Fin d → ℝ)).comap Subtype.val
  have hmp : MeasurePreserving (Subtype.val : K → Fin d → ℝ) μK (boxMeasure T) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe (measurableSet_paramBox T) _⟩
  have _ : IsFiniteMeasure μK := ⟨by
    rw [← Set.preimage_univ (f := Subtype.val),
      hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
    exact (isFiniteMeasure_boxMeasure T).measure_univ_lt_top⟩
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) μK ℝ : C(K, ℝ) →L[ℝ] Lp ℝ 2 μK) :=
    ContinuousMap.toLp_denseRange ℝ μK (p := 2) ℝ (by norm_num)
  have _ : TopologicalSpace.SeparableSpace (Lp ℝ 2 μK) :=
    hdense.separableSpace (ContinuousMap.toLp (2 : ℝ≥0∞) μK ℝ).continuous
  have hisom : Isometry (Lp.compMeasurePreserving (E := ℝ) (p := 2) Subtype.val hmp) :=
    Lp.isometry_compMeasurePreserving hmp
  exact @TopologicalSpace.SecondCountableTopology.to_separableSpace _ _
    hisom.isUniformInducing.isInducing.secondCountableTopology

/-- Positive existence: for every dimension $d \in \mathbb{N}$ and box $T \in \mathbb{R}^d$,
there exists a probability space $(\Omega', P')$ carrying an isonormal Gaussian process over
$L^2([0, T])$. -/
theorem exists_isIsonormalProcess_boxMeasure (T : Fin d → ℝ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)), IsIsonormalProcess W P' := by
  classical
  have _ : TopologicalSpace.SeparableSpace (Lp ℝ 2 (boxMeasure T)) :=
    separableSpace_lp_boxMeasure T
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 (boxMeasure T))
  have hw : Countable w := by
    obtain ⟨s, hs_count, hs_dense⟩ :=
      TopologicalSpace.exists_countable_dense (Lp ℝ 2 (boxMeasure T))
    have hball (i : w) : ∃ x ∈ s, dist x (b i) < 1 / 2 := by
      obtain ⟨x, hxb, hxs⟩ := hs_dense.inter_open_nonempty _ Metric.isOpen_ball
        ⟨b i, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
      exact ⟨x, hxs, Metric.mem_ball.mp hxb⟩
    choose f hfs hfd using hball
    have hinj : Function.Injective fun i : w ↦ (⟨f i, hfs i⟩ : s) := by
      intro i j hij
      have hfij : f i = f j := congrArg Subtype.val hij
      by_contra hne
      have ho := orthonormal_iff_ite.mp b.orthonormal
      have hsq : dist (b i) (b j) ^ 2 = 2 := by
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          inner_sub_right, ho i i, ho j j, ho i j, ho j i]
        simp [hne, Ne.symm hne]
        norm_num
      have hlt : dist (b i) (b j) < 1 := calc
        dist (b i) (b j) ≤ dist (b i) (f i) + dist (f i) (b j) := dist_triangle _ _ _
        _ = dist (f i) (b i) + dist (f j) (b j) := by rw [dist_comm (b i), hfij]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hfd i) (hfd j)
        _ = 1 := by norm_num
      nlinarith [dist_nonneg (x := b i) (y := b j)]
    have _ : Countable s := hs_count.to_subtype
    exact hinj.countable
  let _ : Encodable w := Encodable.ofCountable w
  let u : w → PaperLib.ProbabilityTheory.WienerH :=
    fun i ↦ (TauCeti.hermiteHilbertBasis ℝ) (Encodable.encode i)
  have hu : Orthonormal ℝ u :=
    (TauCeti.hermiteHilbertBasis ℝ).orthonormal.comp Encodable.encode Encodable.encode_injective
  let emb : Lp ℝ 2 (boxMeasure T) →ₗᵢ[ℝ] PaperLib.ProbabilityTheory.WienerH :=
    hu.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  let W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (PaperLib.ProbabilityTheory.WienerOmega → ℝ) :=
    PaperLib.ProbabilityTheory.wienerIso.comp emb.toLinearMap
  refine ⟨PaperLib.ProbabilityTheory.WienerOmega, inferInstance,
    PaperLib.ProbabilityTheory.wienerSeqMeasure, inferInstance, W,
    ⟨inferInstance, fun h ↦
      ⟨PaperLib.ProbabilityTheory.isIsonormalProcess_wienerIso.measurable (emb h), ?_⟩⟩⟩
  have hnorm : ‖emb h‖₊ = ‖h‖₊ := Subtype.ext (emb.norm_map h)
  rw [← hnorm]
  exact PaperLib.ProbabilityTheory.isIsonormalProcess_wienerIso.hasLaw (emb h)

private lemma norm_sub_sq_boxIndicatorLp_clamp_le {T : Fin d → ℝ} (hT : 0 ≤ T)
    (u v : Fin d → ℝ) :
    let clamp : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ max 0 (min (x i) (T i))
    let K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
      fun x y ↦ inner ℝ (boxIndicatorLp T (clamp x)) (boxIndicatorLp T (clamp y))
    K u u + K v v - 2 * K u v ≤ (∑ i : Fin d, ∏ j ∈ Finset.univ.erase i, T j) * dist u v := by
  intro clamp K
  have hcb (x : Fin d → ℝ) : 0 ≤ clamp x ∧ clamp x ≤ T :=
    ⟨fun i ↦ le_max_left _ _, fun i ↦ max_le (hT i) (min_le_right _ _)⟩
  have hK (x y : Fin d → ℝ) : K x y = ∏ i : Fin d, min (clamp x i) (clamp y i) :=
    inner_boxIndicatorLp (hcb x).1 (hcb y).1 (hcb x).2
  have hdiff (a b : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ T i)
      (hb : ∀ i, 0 ≤ b i ∧ b i ≤ T i) (hab : ∀ i, b i ≤ a i) :
      ∏ i : Fin d, a i - ∏ i : Fin d, b i ≤
        ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, T j) * (a i - b i) := by
    have haux : ∀ s : Finset (Fin d),
        ∏ i ∈ s, a i - ∏ i ∈ s, b i ≤ ∑ i ∈ s, (∏ j ∈ s.erase i, T j) * (a i - b i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
          rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk,
            show a k * ∏ i ∈ s, a i - b k * ∏ i ∈ s, b i =
              (a k - b k) * ∏ i ∈ s, a i + b k * (∏ i ∈ s, a i - ∏ i ∈ s, b i) from by ring]
          have hp_a : ∏ i ∈ s, a i ≤ ∏ i ∈ s, T i :=
            Finset.prod_le_prod₀ (fun i _ ↦ (ha i).1) (fun i _ ↦ (ha i).2)
          have ht1 : (a k - b k) * ∏ i ∈ s, a i ≤
              (∏ j ∈ (insert k s).erase k, T j) * (a k - b k) := by
            rw [Finset.erase_insert hk, mul_comm]
            exact mul_le_mul_of_nonneg_right hp_a (sub_nonneg.mpr (hab k))
          have ht2 : b k * (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤
              ∑ i ∈ s, (∏ j ∈ (insert k s).erase i, T j) * (a i - b i) := by
            refine (mul_le_mul_of_nonneg_left ih (hb k).1).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
            rw [Finset.erase_insert_of_ne hki, Finset.prod_insert (by simp [hk]), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hb k).2 (Finset.prod_nonneg fun j _ ↦ hT j))
              (sub_nonneg.mpr (hab i))
          exact add_le_add ht1 ht2
    exact haux Finset.univ
  have h1 := hdiff (clamp u) (fun i ↦ min (clamp u i) (clamp v i))
    (fun i ↦ ⟨(hcb u).1 i, (hcb u).2 i⟩)
    (fun i ↦ ⟨le_min ((hcb u).1 i) ((hcb v).1 i), (min_le_left _ _).trans ((hcb u).2 i)⟩)
    (fun i ↦ min_le_left _ _)
  have h2 := hdiff (clamp v) (fun i ↦ min (clamp u i) (clamp v i))
    (fun i ↦ ⟨(hcb v).1 i, (hcb v).2 i⟩)
    (fun i ↦ ⟨le_min ((hcb u).1 i) ((hcb v).1 i), (min_le_right _ _).trans ((hcb v).2 i)⟩)
    (fun i ↦ min_le_right _ _)
  rw [hK u u, hK v v, hK u v]
  simp only [min_self]
  calc
    ∏ i, clamp u i + ∏ i, clamp v i - 2 * ∏ i, min (clamp u i) (clamp v i)
        = (∏ i, clamp u i - ∏ i, min (clamp u i) (clamp v i)) +
            (∏ i, clamp v i - ∏ i, min (clamp u i) (clamp v i)) := by ring
    _ ≤ ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, T j) * |clamp u i - clamp v i| := by
          refine (add_le_add h1 h2).trans_eq ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases le_total (clamp u i) (clamp v i) with h | h
          · simp [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
          · simp [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    _ ≤ (∑ i : Fin d, ∏ j ∈ Finset.univ.erase i, T j) * dist u v := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
            (Finset.prod_nonneg fun j _ ↦ hT j)
          have h0 : |max 0 (min (u i) (T i)) - max 0 (min (v i) (T i))| ≤
              |min (u i) (T i) - min (v i) (T i)| := by
            have h := abs_max_sub_max_le_abs (min (u i) (T i)) (min (v i) (T i)) 0
            rwa [max_comm (min (u i) (T i)) 0, max_comm (min (v i) (T i)) 0] at h
          have hmin : |min (u i) (T i) - min (v i) (T i)| ≤ |u i - v i| := by
            have h := abs_max_sub_max_le_abs (-u i) (-v i) (-T i)
            rwa [max_neg_neg, max_neg_neg, neg_sub_neg, neg_sub_neg,
              abs_sub_comm (min _ _), abs_sub_comm (v i)] at h
          exact (h0.trans hmin).trans ((Real.dist_eq (u i) (v i)) ▸ dist_le_pi_dist u v i)

/-- Positive existence: for every dimension $d \in \mathbb{N}$ and nonnegative box $0 \le T$,
there exists a probability space $(\Omega', P')$, an isonormal Gaussian process $W$ over
$L^2([0, T])$, and a continuous `IsIsonormalBrownianSheet` $\tilde{W}$ over $[0, T]$. -/
theorem exists_isIsonormalBrownianSheet {T : Fin d → ℝ} (hT : 0 ≤ T) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)) (Wtilde : Ω' → C(paramBox T, ℝ)),
      IsIsonormalBrownianSheet W P' Wtilde := by
  obtain ⟨Ω', mΩ', P', hP', W, hW⟩ := exists_isIsonormalProcess_boxMeasure T
  let clamp : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ max 0 (min (x i) (T i))
  let X : (Fin d → ℝ) → Ω' → ℝ := fun u ↦ W (boxIndicatorLp T (clamp u))
  let K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
    fun u v ↦ inner ℝ (boxIndicatorLp T (clamp u)) (boxIndicatorLp T (clamp v))
  have hX_mc : IsMeanCovGaussianProcess X 0 K P' := by
    refine ⟨isGaussianProcess_isonormal hW (fun u ↦ boxIndicatorLp T (clamp u)),
      fun u ↦ hW.integral_eq_zero _, fun u v ↦ ?_⟩
    rw [covariance_eq_sub (hW.memLp _ (by norm_num)) (hW.memLp _ (by norm_num)),
      hW.integral_eq_zero _, hW.integral_eq_zero _, mul_zero, sub_zero]
    exact hW.integral_mul _ _
  have hinc : ∀ R : ℕ, 1 ≤ R → ∃ C ≥ 0, ∀ u v : Fin d → ℝ,
      (∀ i, u i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      (∀ i, v i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      K u u + K v v - 2 * K u v ≤ C * dist u v := fun _ _ ↦
    ⟨∑ i : Fin d, ∏ j ∈ Finset.univ.erase i, T j,
      Finset.sum_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ hT j,
      fun u v _ _ ↦ norm_sub_sq_boxIndicatorLp_clamp_le hT u v⟩
  obtain ⟨Y, hY_mod, _, hY_cont, _⟩ :=
    exists_continuous_modification_pi_real_of_cov_increment hX_mc hinc
  let Wtilde : Ω' → C(paramBox T, ℝ) :=
    fun ω ↦ ⟨fun t ↦ Y t.1 ω, (hY_cont ω).comp continuous_subtype_val⟩
  refine ⟨Ω', mΩ', P', hP', W, Wtilde, hT, hW, fun t ↦ ?_⟩
  have hclamp_t : clamp t.1 = t.1 := by
    ext i
    have h0 : 0 ≤ t.1 i := (mem_paramBox_iff.mp t.2 i).1
    have h1 : t.1 i ≤ T i := (mem_paramBox_iff.mp t.2 i).2
    simp [clamp, min_eq_left h1, max_eq_right h0]
  simpa [X, hclamp_t, Wtilde] using (hY_mod t.1).symm

/-- Concrete non-degenerate 2D benchmark: on $[0, 1]^2$, there exist a probability space, an
isonormal Gaussian process $W$, a continuous Brownian sheet $\tilde{W}$, and a nonzero
$f \in L^2([0, 1]^2)$ yielding a nontrivial `IsWienerIntegralProcess`. -/
theorem exists_isIsonormalBrownianSheet_two_one :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (W : Lp ℝ 2 (boxMeasure (fun _ : Fin 2 ↦ (1 : ℝ))) →ₗ[ℝ] (Ω' → ℝ))
      (f : Lp ℝ 2 (boxMeasure (fun _ : Fin 2 ↦ (1 : ℝ))))
      (Wtilde : Ω' → C(paramBox (fun _ : Fin 2 ↦ (1 : ℝ)), ℝ)),
      f ≠ 0 ∧ IsIsonormalBrownianSheet W P' Wtilde ∧ IsWienerIntegralProcess W P' f Wtilde := by
  let T : Fin 2 → ℝ := fun _ ↦ 1
  have hT : 0 ≤ T := fun _ ↦ zero_le_one
  obtain ⟨Ω', mΩ', P', hP', W, Wtilde, hW⟩ := exists_isIsonormalBrownianSheet hT
  have hf_ne : boxIndicatorLp T T ≠ 0 := by
    intro h0
    have hinner := inner_boxIndicatorLp (T := T) hT hT le_rfl
    rw [h0, inner_zero_left] at hinner
    simp [T] at hinner
  exact ⟨Ω', mΩ', P', hP', W, boxIndicatorLp T T, Wtilde, hf_ne, hW, hW.isWienerIntegralProcess⟩

/-- Negative benchmark: the zero measure cannot support an `IsIsonormalBrownianSheet`. -/
theorem not_isIsonormalBrownianSheet_zero_measure (T : Fin d → ℝ)
    (W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Unit → ℝ)) (Wtilde : Unit → C(paramBox T, ℝ)) :
    ¬ IsIsonormalBrownianSheet W (0 : Measure Unit) Wtilde := by
  intro h
  have _ : IsProbabilityMeasure (0 : Measure Unit) := h.isProbabilityMeasure
  have h1 : (0 : Measure Unit) Set.univ = 1 := IsProbabilityMeasure.measure_univ
  simp at h1

/-- Negative benchmark: the identically zero path process is not an `IsIsonormalBrownianSheet`
on $[0, 1]^2$. -/
theorem not_isIsonormalBrownianSheet_const_zero {Ω' : Type*} [MeasurableSpace Ω']
    (W : Lp ℝ 2 (boxMeasure (fun _ : Fin 2 ↦ (1 : ℝ))) →ₗ[ℝ] (Ω' → ℝ))
    (P' : Measure Ω') :
    ¬ IsIsonormalBrownianSheet W P' (fun _ ↦ 0) := by
  intro h
  let T : Fin 2 → ℝ := fun _ ↦ 1
  have hcov := h.covariance_eval ⟨T, ⟨fun _ ↦ zero_le_one, le_rfl⟩⟩
    ⟨T, ⟨fun _ ↦ zero_le_one, le_rfl⟩⟩
  simp [T, covariance] at hcov

/-- Negative benchmark: the identically zero path process is not an `IsWienerIntegralProcess` for
$\mathbf{1}_{[0, 1]^2}$ on $[0, 1]^2$. -/
theorem not_isWienerIntegralProcess_const_zero {Ω' : Type*} [MeasurableSpace Ω']
    (W : Lp ℝ 2 (boxMeasure (fun _ : Fin 2 ↦ (1 : ℝ))) →ₗ[ℝ] (Ω' → ℝ))
    (P' : Measure Ω') :
    ¬ IsWienerIntegralProcess W P'
      (boxIndicatorLp (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))) (fun _ ↦ 0) :=
  fun h ↦ not_isIsonormalBrownianSheet_const_zero W P'
    (isIsonormalBrownianSheet_iff_isWienerIntegralProcess_boxIndicatorLp.mpr h)

end BrownianSheetAndWienerIntegral

/-! ### 4. Multiparameter Donsker Kernels and Random Walks -/

section DonskerDefs

variable {d : ℕ}

/-- The piecewise-constant multiparameter Donsker kernel
$\theta_n(t, \omega) = n^{d/2} \sum_k Z_k(\omega) \mathbf{1}_{[k, k+1)}(n t)$
over the multi-index grid covering $[0, n T]$. -/
def multiparameterDonskerKernel {Ω : Type*} (T : Fin d → ℝ) (Z : (Fin d → ℕ) → Ω → ℝ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ) ^ ((d : ℝ) / 2) *
    ∑ k ∈ boxIndexSet n T, Z k ω * (latticeUnitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • t)

/-- Definitional expansion of `multiparameterDonskerKernel`. -/
theorem multiparameterDonskerKernel_def {Ω : Type*} (T : Fin d → ℝ) (Z : (Fin d → ℕ) → Ω → ℝ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) :
    multiparameterDonskerKernel T Z n t ω = (n : ℝ) ^ ((d : ℝ) / 2) *
      ∑ k ∈ boxIndexSet n T,
        Z k ω * (latticeUnitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • t) := rfl

/-- The continuous multiparameter Donsker random walk
$\zeta_n(t, \omega) = \int_{[0, t]} \theta_n(u, \omega)\, du$. -/
def multiparameterDonskerWalk {Ω : Type*} (T : Fin d → ℝ) (Z : (Fin d → ℕ) → Ω → ℝ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) : ℝ :=
  ∫ u in Set.Icc (0 : Fin d → ℝ) t, multiparameterDonskerKernel T Z n u ω

/-- Definitional expansion of `multiparameterDonskerWalk`. -/
theorem multiparameterDonskerWalk_def {Ω : Type*} (T : Fin d → ℝ) (Z : (Fin d → ℕ) → Ω → ℝ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) :
    multiparameterDonskerWalk T Z n t ω =
      ∫ u in Set.Icc (0 : Fin d → ℝ) t, multiparameterDonskerKernel T Z n u ω := rfl

private lemma volume_Icc_zero_eq_zero_of_coord_eq_zero {x : Fin d → ℝ} {i : Fin d}
    (hx : x i = 0) : volume (Set.Icc (0 : Fin d → ℝ) x) = 0 := by
  have hpi : Set.Icc (0 : Fin d → ℝ) x = Set.univ.pi fun j : Fin d ↦ Set.Icc 0 (x j) := by
    ext u; simp [Pi.le_def]
  rw [hpi]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx])

/-- The multiparameter Donsker walk vanishes on the coordinate axes. -/
theorem vanishesOnAxes_multiparameterDonskerWalk {Ω : Type*} (T : Fin d → ℝ)
    (Z : (Fin d → ℕ) → Ω → ℝ) (n : ℕ) (ω : Ω) :
    VanishesOnAxes (fun t ↦ multiparameterDonskerWalk T Z n t ω) := fun _ ⟨_, hi⟩ ↦ by
  simp [multiparameterDonskerWalk,
    Measure.restrict_eq_zero.mpr (volume_Icc_zero_eq_zero_of_coord_eq_zero hi)]

/-- Rectangular increment of `multiparameterDonskerWalk` over $(s, t]$ when the kernel is
integrable on $[0, T]$. -/
theorem rectIncrement_multiparameterDonskerWalk {Ω : Type*} {T s t : Fin d → ℝ}
    {Z : (Fin d → ℕ) → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hInt : IntegrableOn (fun u ↦ multiparameterDonskerKernel T Z n u ω) (paramBox T) volume) :
    rectIncrement (fun x ↦ multiparameterDonskerWalk T Z n x ω) s t =
      ∫ u in openClosedRect s t, multiparameterDonskerKernel T Z n u ω :=
  rectIncrement_integral_Icc hs hst htT hInt

end DonskerDefs

/-! ### 5. Multiparameter Poisson Processes and Kac–Stroock Kernels -/

section KacStroockDefs

variable {d : ℕ}

/-- The Cairoli–Walsh coordinate-supremum filtration
$\mathscr{F}_t^T = \bigvee_{i=1}^d \mathscr{F}_{(T_1, \dots, t_i, \dots, T_d)}$
on the parameter box $[0, T]$. -/
@[instance_reducible]
def coordSupFiltration {Ω : Type*} (ℱ : (Fin d → ℝ) → MeasurableSpace Ω)
    (T t : Fin d → ℝ) : MeasurableSpace Ω :=
  ⨆ i : Fin d, ℱ (Function.update T i (t i))

/-- Definitional expansion of `coordSupFiltration`. -/
theorem coordSupFiltration_def {Ω : Type*} (ℱ : (Fin d → ℝ) → MeasurableSpace Ω)
    (T t : Fin d → ℝ) :
    coordSupFiltration ℱ T t = ⨆ i : Fin d, ℱ (Function.update T i (t i)) := rfl

/-- A $d$-parameter process $N_\mu : (\mathrm{Fin}\, d \to \mathbb{R}) \to \Omega \to \mathbb{N}$
is a **multiparameter Poisson process** with intensity $\mu \in \mathbb{R}_{\ge 0}$ on $[0, T]$
($0 \le T$) with respect to the filtration $\mathscr{F}$ on a probability space $(\Omega, P)$ if
$\mathscr{F}$ is monotone below the ambient $\sigma$-algebra, $N_\mu$ is adapted, jointly
measurable, and null on the coordinate axes, and for $0 \leq s \leq t \leq T$ the rectangular
increment $\Delta_s N_\mu(t)$ coincides with a measurable $\mathbb{N}$-valued random variable $M$
that is independent of $\mathscr{F}_s^T$ under $P$ with law
$\mathrm{Poisson}(\mu \prod_{i=1}^d (t_i - s_i))$. -/
structure IsMultiparameterPoissonProcess {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : (Fin d → ℝ) → MeasurableSpace Ω) (T : Fin d → ℝ) (μ : ℝ≥0)
    (N : (Fin d → ℝ) → Ω → ℕ) (P : Measure Ω) : Prop where
  /-- The underlying measure $P$ is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The parameter box upper corner $T$ is coordinatewise nonnegative. -/
  box_nonneg : 0 ≤ T
  /-- Each filtration $\sigma$-algebra $\mathscr{F}_t$ is bounded by the ambient
  $\sigma$-algebra. -/
  filtration_le : ∀ t ∈ paramBox T, ℱ t ≤ mΩ
  /-- The filtration $\mathscr{F}_t$ is monotone for the coordinatewise order on $[0, T]$. -/
  filtration_mono : ∀ ⦃s t : Fin d → ℝ⦄, s ∈ paramBox T → t ∈ paramBox T → s ≤ t → ℱ s ≤ ℱ t
  /-- The process $N_t$ is $\mathscr{F}_t$-measurable for every $t \in [0, T]$. -/
  adapted : ∀ t ∈ paramBox T, Measurable[ℱ t] (N t)
  /-- $(t, \omega) \mapsto N(t, \omega)$ is jointly measurable on $\mathbb{R}^d \times \Omega$. -/
  jointly_measurable : Measurable (Function.uncurry N)
  /-- $N(t, \omega) = 0$ whenever $t \in [0, T]$ lies on a coordinate axis $t_i = 0$. -/
  vanishes_axes : ∀ t ∈ paramBox T, (∃ i : Fin d, t i = 0) → ∀ ω : Ω, N t ω = 0
  /-- Every rectangular increment $\Delta_s N(t)$ ($0 \le s \le t \le T$) equals an
  $\mathbb{N}$-valued random variable independent of $\mathscr{F}_s^T$ with law
  $\mathrm{Poisson}(\mu \prod_{i=1}^d (t_i - s_i))$. -/
  rectIncrement_spec : ∀ ⦃s t : Fin d → ℝ⦄, s ∈ paramBox T → t ∈ paramBox T → ∀ hst : s ≤ t,
    ∃ M : Ω → ℕ,
      (∀ ω : Ω, rectIncrement (fun x ↦ (N x ω : ℝ)) s t = (M ω : ℝ)) ∧
      Measurable M ∧
      Indep (coordSupFiltration ℱ T s) (MeasurableSpace.comap M inferInstance) P ∧
      HasLaw M (poissonMeasure (μ * NNReal.mk (∏ i : Fin d, (t i - s i))
        (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hst i)))) P

/-- Zero-intensity benchmark: the identically zero process is a multiparameter Poisson process of
intensity $0$ on any nonnegative box $[0, T]$ with respect to the trivial filtration. -/
theorem isMultiparameterPoissonProcess_zero {Ω : Type*} [MeasurableSpace Ω]
    {T : Fin d → ℝ} (hT : 0 ≤ T) (P : Measure Ω) [hP : IsProbabilityMeasure P] :
    IsMultiparameterPoissonProcess (fun _ ↦ (⊥ : MeasurableSpace Ω)) T 0 (fun _ _ ↦ 0) P where
  isProbabilityMeasure := hP
  box_nonneg := hT
  filtration_le _ _ := bot_le
  filtration_mono _ _ _ _ _ := le_rfl
  adapted _ _ := measurable_const
  jointly_measurable := measurable_const
  vanishes_axes _ _ _ _ := rfl
  rectIncrement_spec s t _ _ hst := by
    refine ⟨fun _ ↦ 0, fun _ ↦ ?_, measurable_const, ?_, ?_⟩
    · simp [rectIncrement]
    · have hbot : coordSupFiltration (fun _ ↦ (⊥ : MeasurableSpace Ω)) T s = ⊥ := by
        rw [coordSupFiltration_def]; exact iSup_bot
      rw [hbot]; exact indep_bot_left _
    · let r : ℝ≥0 := NNReal.mk (∏ i : Fin d, (t i - s i))
        (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hst i))
      change HasLaw (fun _ ↦ (0 : ℕ)) (poissonMeasure (0 * r)) P
      rw [zero_mul, TauCeti.Probability.poissonMeasure_zero]
      exact ⟨measurable_const.aemeasurable, by simp [Measure.map_const]⟩

private lemma isBounded_openClosedRect (s t : Fin d → ℝ) :
    Bornology.IsBounded (openClosedRect s t) := by
  rw [openClosedRect_def, Bornology.isBounded_pi]
  exact Or.inr fun i ↦ Metric.isBounded_Ioc (s i) (t i)

private lemma measurable_uncurry_ncard_openClosedRect :
    Measurable (Function.uncurry fun (t : Fin d → ℝ) (ω : PointConfig (Fin d → ℝ)) ↦
      (ω.pts ∩ openClosedRect 0 t).ncard) := by
  let dyadicCeil : ℕ → (Fin d → ℝ) → (Fin d → ℝ) :=
    fun k t i ↦ ((⌈(2 : ℝ) ^ k * t i⌉ : ℤ) : ℝ) / (2 : ℝ) ^ k
  let approx : ℕ → (Fin d → ℝ) × PointConfig (Fin d → ℝ) → ℕ :=
    fun k p ↦ (p.2.pts ∩ openClosedRect 0 (dyadicCeil k p.1)).ncard
  have hmeas_approx (k : ℕ) : Measurable (approx k) := by
    let q : (Fin d → ℝ) → (Fin d → ℤ) := fun t i ↦ ⌈(2 : ℝ) ^ k * t i⌉
    have hq_meas : Measurable q := Measurable.of_eval fun i ↦ by fun_prop
    let rectZ : (Fin d → ℤ) → Set (Fin d → ℝ) :=
      fun z ↦ openClosedRect 0 fun i ↦ (z i : ℝ) / (2 : ℝ) ^ k
    let g : (Fin d → ℤ) × PointConfig (Fin d → ℝ) → ℕ :=
      fun p ↦ (p.2.pts ∩ rectZ p.1).ncard
    have hg_meas : Measurable g := by
      intro s hs
      have heq : g ⁻¹' s = ⋃ z : Fin d → ℤ, ({z} : Set (Fin d → ℤ)) ×ˢ
          ((fun ω : PointConfig (Fin d → ℝ) ↦ (ω.pts ∩ rectZ z).ncard) ⁻¹' s) := by
        ext ⟨z, ω⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, g]
        exact ⟨fun hz ↦ ⟨z, rfl, hz⟩, fun ⟨z', hzz', hz⟩ ↦ hzz' ▸ hz⟩
      rw [heq]
      refine MeasurableSet.iUnion fun z ↦ (measurableSet_singleton z).prod ?_
      exact (measurable_ncard_inter_pointConfig (measurableSet_openClosedRect _ _)) hs
    exact hg_meas.comp (hq_meas.prodMap measurable_id)
  refine measurable_of_tendsto_metrizable hmeas_approx (tendsto_pi_nhds.mpr fun ⟨t, ω⟩ ↦ ?_)
  have hfin : (ω.pts ∩ openClosedRect 0 (fun i ↦ t i + 1)).Finite :=
    (isLocallyFiniteSet_iff.mp ω.isLocallyFinite) (isBounded_openClosedRect _ _)
  let S : Finset (Fin d → ℝ) := hfin.toFinset
  have h2pow (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hceil_ge (k : ℕ) (i : Fin d) : t i ≤ dyadicCeil k t i := by
    dsimp only [dyadicCeil]; rw [le_div_iff₀ (h2pow k), mul_comm]; exact Int.le_ceil _
  have hceil_lt (k : ℕ) (i : Fin d) : dyadicCeil k t i < t i + (2⁻¹ : ℝ) ^ k := by
    have hlt : ((⌈(2 : ℝ) ^ k * t i⌉ : ℤ) : ℝ) < (2 : ℝ) ^ k * t i + 1 := Int.ceil_lt_add_one _
    dsimp only [dyadicCeil]
    rw [div_lt_iff₀ (h2pow k), add_mul, inv_pow, inv_mul_cancel₀ (h2pow k).ne']
    linarith
  let K_fn (p : (Fin d → ℝ) × Fin d) : ℕ :=
    if h : t p.2 < p.1 p.2 then
      Nat.find (exists_pow_lt_of_lt_one (sub_pos.mpr h) (by norm_num : (2⁻¹ : ℝ) < 1))
    else 0
  let K : ℕ := (S ×ˢ (Finset.univ : Finset (Fin d))).sup K_fn
  refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
  have heq_set : ω.pts ∩ openClosedRect 0 (dyadicCeil k t) = ω.pts ∩ openClosedRect 0 t := by
    refine Set.Subset.antisymm (fun x hx ↦ ⟨hx.1, mem_openClosedRect_iff.mpr fun i ↦ ?_⟩)
      (fun x hx ↦ ⟨hx.1, mem_openClosedRect_iff.mpr fun i ↦
        ⟨(mem_openClosedRect_iff.mp hx.2 i).1,
          (mem_openClosedRect_iff.mp hx.2 i).2.trans (hceil_ge k i)⟩⟩)
    have hxi := mem_openClosedRect_iff.mp hx.2 i
    have hpow1 : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hx_S : x ∈ S := hfin.mem_toFinset.mpr ⟨hx.1, mem_openClosedRect_iff.mpr fun j ↦
      ⟨(mem_openClosedRect_iff.mp hx.2 j).1,
        le_trans (mem_openClosedRect_iff.mp hx.2 j).2 (le_trans (hceil_lt k j).le (by linarith))⟩⟩
    refine ⟨hxi.1, ?_⟩
    by_contra hnot; push Not at hnot
    have hK_le : K_fn (x, i) ≤ K := Finset.le_sup (Finset.mem_product.mpr ⟨hx_S, Finset.mem_univ i⟩)
    have hspec : (2⁻¹ : ℝ) ^ K_fn (x, i) < x i - t i := by
      dsimp only [K_fn]; rw [dite_eq_left hnot]
      exact Nat.find_spec (exists_pow_lt_of_lt_one (sub_pos.mpr hnot) (by norm_num : (2⁻¹ : ℝ) < 1))
    have hpow_le : (2⁻¹ : ℝ) ^ k ≤ (2⁻¹ : ℝ) ^ K_fn (x, i) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hK_le.trans hk)
    linarith [hxi.2, hceil_lt k i]
  dsimp [approx]; rw [heq_set]

/-- Positive arbitrary-intensity realization: in positive dimension ($d \ge 1$) on
$\Omega = \mathrm{PointConfig}(\mathbb{R}^d)$ with
$P = \mathrm{poissonConfigMeasure}(\mu, \mathrm{boxMeasure}(T))$ ($0 \le T$, $\mu \ge 0$),
the counting process $N(t, \omega) = |\omega \cap (0, t]|$ with window filtration
$\mathscr{F}_t = \sigma(\omega|_{(0, t]})$ is a multiparameter Poisson process of
intensity $\mu$. -/
theorem isMultiparameterPoissonProcess_poissonConfigMeasure [NeZero d] {T : Fin d → ℝ}
    (hT : 0 ≤ T) (μ : ℝ≥0) :
    IsMultiparameterPoissonProcess
      (fun t ↦ MeasurableSpace.comap (PointConfig.window (openClosedRect 0 t)) inferInstance)
      T μ
      (fun t (ω : PointConfig (Fin d → ℝ)) ↦ (ω.pts ∩ openClosedRect 0 t).ncard)
      (poissonConfigMeasure μ (boxMeasure T)) := by
  classical
  have _ : NullSingletonClass (boxMeasure T) := ⟨fun x ↦ by
    rw [boxMeasure_def, Measure.restrict_apply (measurableSet_singleton x)]
    refine measure_mono_null Set.inter_subset_left ?_
    rw [show ({x} : Set (Fin d → ℝ)) = Set.univ.pi fun i ↦ {x i} from by ext y; simp [funext_iff]]
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = 0
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin d)) (by simp)⟩
  let ℱ : (Fin d → ℝ) → MeasurableSpace (PointConfig (Fin d → ℝ)) :=
    fun t ↦ MeasurableSpace.comap (PointConfig.window (openClosedRect 0 t)) inferInstance
  let N : (Fin d → ℝ) → PointConfig (Fin d → ℝ) → ℕ :=
    fun t ω ↦ (ω.pts ∩ openClosedRect 0 t).ncard
  let P := poissonConfigMeasure μ (boxMeasure T)
  refine ⟨inferInstance, hT, fun t _ ↦ ?_, fun s t _ _ hst ↦ ?_, fun t _ ↦ ?_, ?_, ?_, ?_⟩
  · exact (measurable_window_of_measurableSet (measurableSet_openClosedRect 0 t)).comap_le
  · have hsub : openClosedRect 0 s ⊆ openClosedRect 0 t := fun u hu ↦
      mem_openClosedRect_iff.mpr fun i ↦
        ⟨(mem_openClosedRect_iff.mp hu i).1, (mem_openClosedRect_iff.mp hu i).2.trans (hst i)⟩
    have hcomp : PointConfig.window (openClosedRect 0 s) =
        PointConfig.window (openClosedRect 0 s) ∘ PointConfig.window (openClosedRect 0 t) := by
      ext1 ω; rw [Function.comp_apply, PointConfig.window_window, Set.inter_eq_right.mpr hsub]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_window_of_measurableSet (measurableSet_openClosedRect 0 s)).comap_le
  · have heq : (fun ω ↦ (ω.pts ∩ openClosedRect 0 t).ncard) =
        (fun ω' : PointConfig (Fin d → ℝ) ↦
          (ω'.pts ∩ openClosedRect 0 t).ncard) ∘ PointConfig.window (openClosedRect 0 t) := by
      ext ω; simp [PointConfig.pts_window]
    rw [heq]
    exact (measurable_ncard_inter_pointConfig (measurableSet_openClosedRect 0 t)).comp
      (Measurable.of_comap_le le_rfl)
  · exact measurable_uncurry_ncard_openClosedRect
  · intro t _ ⟨i, hi⟩ ω
    have hempty : openClosedRect (0 : Fin d → ℝ) t = ∅ := by
      ext u; simp only [mem_openClosedRect_iff, Pi.zero_apply, Set.mem_empty_iff_false, iff_false,
        not_forall]
      exact ⟨i, fun h ↦ by linarith [h.1, h.2]⟩
    simp [hempty]
  · intro s t hs ht hst
    let M : PointConfig (Fin d → ℝ) → ℕ := fun ω ↦ (ω.pts ∩ openClosedRect s t).ncard
    refine ⟨M, fun ω ↦ ?_, measurable_ncard_inter_pointConfig (measurableSet_openClosedRect s t),
      ?_, ?_⟩
    · have hfinT : (ω.pts ∩ openClosedRect 0 T).Finite :=
        (isLocallyFiniteSet_iff.mp ω.isLocallyFinite) (isBounded_openClosedRect 0 T)
      let S : Finset (Fin d → ℝ) := hfinT.toFinset
      have hcard_sub (A : Set (Fin d → ℝ)) (hA : A ⊆ openClosedRect 0 T) :
          ((ω.pts ∩ A).ncard : ℝ) = ∑ p ∈ S, A.indicator (fun _ ↦ (1 : ℝ)) p := by
        have heq_set : ω.pts ∩ A = ↑(S.filter fun p ↦ p ∈ A) := by
          ext p; simp only [Finset.coe_filter, Set.mem_ofPred_eq, S, hfinT.mem_toFinset,
            Set.mem_inter_iff]
          exact ⟨fun ⟨hp, hpA⟩ ↦ ⟨⟨hp, hA hpA⟩, hpA⟩, fun ⟨⟨hp, _⟩, hpA⟩ ↦ ⟨hp, hpA⟩⟩
        rw [heq_set, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ A <;> simp [hp]
      have hsub_st : openClosedRect s t ⊆ openClosedRect 0 T := fun p hp ↦
        mem_openClosedRect_iff.mpr fun i ↦
          ⟨(hs.1 i).trans_lt (mem_openClosedRect_iff.mp hp i).1,
            (mem_openClosedRect_iff.mp hp i).2.trans (ht.2 i)⟩
      rw [rectIncrement_def]
      simp_rw [fun J ↦ hcard_sub (openClosedRect 0 (rectCorner s t J)) (fun p hp ↦
        mem_openClosedRect_iff.mpr fun i ↦ ⟨(mem_openClosedRect_iff.mp hp i).1,
          (mem_openClosedRect_iff.mp hp i).2.trans
            ((rectCorner_mem_Icc hst J).2.trans ht.2 i)⟩), Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [sum_rectCorner_indicator_openClosedRect_zero hs.1 hst]
      exact (hcard_sub (openClosedRect s t) hsub_st).symm
    · let Ws : Set (Fin d → ℝ) := ⋃ i : Fin d, openClosedRect 0 (Function.update T i (s i))
      have hWs_meas : MeasurableSet Ws :=
        MeasurableSet.iUnion fun _ ↦ measurableSet_openClosedRect _ _
      have hF_le : coordSupFiltration ℱ T s ≤
          MeasurableSpace.comap (PointConfig.window Ws) inferInstance := by
        rw [coordSupFiltration_def]
        refine iSup_le fun i ↦ ?_
        have hcomp : PointConfig.window (openClosedRect 0 (Function.update T i (s i))) =
            PointConfig.window (openClosedRect 0 (Function.update T i (s i))) ∘
              PointConfig.window Ws := by
          ext1 ω
          rw [Function.comp_apply, PointConfig.window_window,
            Set.inter_eq_right.mpr (Set.subset_iUnion _ i)]
        change MeasurableSpace.comap
            (PointConfig.window (openClosedRect 0 (Function.update T i (s i)))) inferInstance ≤
          MeasurableSpace.comap (PointConfig.window Ws) inferInstance
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (measurable_window_of_measurableSet (measurableSet_openClosedRect _ _)).comap_le
      have hdisj : Disjoint (openClosedRect s t) Ws := by
        rw [Set.disjoint_left]
        intro x hx hxs
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxs
        have hxi1 := (mem_openClosedRect_iff.mp hx i).1
        have hxi2 := (mem_openClosedRect_iff.mp hi i).2
        simp at hxi2; linarith
      have hM_eq : M = (fun ω' : PointConfig (Fin d → ℝ) ↦
          (ω'.pts ∩ openClosedRect s t).ncard) ∘ PointConfig.window Wsᶜ := by
        ext ω
        have hinter : Wsᶜ ∩ openClosedRect s t = openClosedRect s t :=
          Set.inter_eq_right.mpr hdisj.subset_compl_right
        simp only [M, Function.comp_apply, PointConfig.pts_window, Set.inter_assoc, hinter]
      have hM_le : MeasurableSpace.comap M inferInstance ≤
          MeasurableSpace.comap (PointConfig.window Wsᶜ) inferInstance := by
        rw [hM_eq, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (measurable_ncard_inter_pointConfig (measurableSet_openClosedRect s t)).comap_le
      exact indep_of_indep_of_le
        (indepFun_window_compl_poissonConfigMeasure μ (boxMeasure T) hWs_meas) hF_le hM_le
    · have hprm : TauCeti.Probability.IsPoissonRandomMeasure P PointConfig.toMeasure
          ((μ : ℝ≥0∞) • boxMeasure T) := by
        simpa [P] using isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (z := μ)
          (ν := boxMeasure T)
      have hsub : openClosedRect s t ⊆ paramBox T := fun u hu ↦
        ⟨fun i ↦ (hs.1 i).trans (mem_openClosedRect_iff.mp hu i).1.le,
          fun i ↦ (mem_openClosedRect_iff.mp hu i).2.trans (ht.2 i)⟩
      let v : ℝ≥0 := NNReal.mk (∏ i : Fin d, (t i - s i))
        (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hst i))
      let r : ℝ≥0 := μ * v
      have hmeas_rect : ((μ : ℝ≥0∞) • boxMeasure T) (openClosedRect s t) = (r : ℝ≥0∞) := by
        dsimp only [r]
        rw [smul_apply, smul_eq_mul, boxMeasure_def,
          Measure.restrict_apply (measurableSet_openClosedRect s t),
          Set.inter_eq_left.mpr hsub, volume_openClosedRect, ENNReal.coe_mul]
        dsimp only [v]
        rw [← ENNReal.ofReal_eq_coe_nnreal]
        congr 1
        exact (ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hst i))).symm
      have hlaw := hprm.hasLaw (measurableSet_openClosedRect s t) (hmeas_rect ▸ ENNReal.coe_lt_top)
      rw [hmeas_rect, ENNReal.toNNReal_coe] at hlaw
      have hcast_eq : (fun ω : PointConfig (Fin d → ℝ) ↦
          PointConfig.toMeasure ω (openClosedRect s t)) = fun ω ↦ (M ω : ℝ≥0∞) := by
        ext ω
        have hfin_rect := (isLocallyFiniteSet_iff.mp ω.isLocallyFinite)
          (isBounded_openClosedRect s t)
        rw [PointConfig.toMeasure_apply ω (measurableSet_openClosedRect s t),
          ← hfin_rect.cast_ncard_eq]
        rfl
      rw [hcast_eq] at hlaw
      refine ⟨(measurable_ncard_inter_pointConfig (measurableSet_openClosedRect s t)).aemeasurable,
        Measure.ext_of_singleton fun n ↦ ?_⟩
      have hmeas_cast : Measurable (Nat.cast : ℕ → ℝ≥0∞) := Measurable.of_discrete
      have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(n : ℝ≥0∞)} = ({n} : Set ℕ) := by ext k; simp
      have hmap_eq : (P.map (fun ω ↦ (M ω : ℝ≥0∞))) {(n : ℝ≥0∞)} =
          ((poissonMeasure r).map (Nat.cast : ℕ → ℝ≥0∞)) {(n : ℝ≥0∞)} := by
        rw [hlaw.map_eq]
      rw [show (fun ω ↦ (M ω : ℝ≥0∞)) = Nat.cast ∘ M from rfl,
        ← Measure.map_map hmeas_cast
          (measurable_ncard_inter_pointConfig (measurableSet_openClosedRect s t)),
        Measure.map_apply hmeas_cast (measurableSet_singleton _),
        Measure.map_apply hmeas_cast (measurableSet_singleton _), hpre] at hmap_eq
      exact hmap_eq

/-- Concrete positive-intensity multiparameter Poisson witness: on $[0, 1]^2$ with intensity
$\mu = 1 > 0$, there exists a genuine multiparameter Poisson process. -/
theorem exists_isMultiparameterPoissonProcess_pos :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℱ : (Fin 2 → ℝ) → MeasurableSpace Ω)
      (μ : ℝ≥0) (N : (Fin 2 → ℝ) → Ω → ℕ) (P : Measure Ω),
      0 < μ ∧ IsMultiparameterPoissonProcess ℱ (fun _ ↦ (1 : ℝ)) μ N P :=
  ⟨PointConfig (Fin 2 → ℝ), inferInstance,
    fun t ↦ MeasurableSpace.comap (PointConfig.window (openClosedRect 0 t)) inferInstance,
    1, fun t ω ↦ (ω.pts ∩ openClosedRect 0 t).ncard,
    poissonConfigMeasure 1 (boxMeasure (fun _ : Fin 2 ↦ (1 : ℝ))),
    zero_lt_one, isMultiparameterPoissonProcess_poissonConfigMeasure (fun _ ↦ zero_le_one) 1⟩

/-- Negative sharpness benchmark: the zero measure cannot satisfy `IsMultiparameterPoissonProcess`,
even when `paramBox T = ∅`. -/
theorem not_isMultiparameterPoissonProcess_zero_measure
    (ℱ : (Fin 1 → ℝ) → MeasurableSpace Unit) (N : (Fin 1 → ℝ) → Unit → ℕ) :
    ¬ IsMultiparameterPoissonProcess ℱ ![-1] 1 N (0 : Measure Unit) := fun h ↦ by
  have _ : IsProbabilityMeasure (0 : Measure Unit) := h.isProbabilityMeasure
  simpa using (IsProbabilityMeasure.measure_univ (μ := (0 : Measure Unit)))

/-- Negative sharpness benchmark: a parameter corner with a negative coordinate violates
`IsMultiparameterPoissonProcess` even on a probability space. -/
theorem not_isMultiparameterPoissonProcess_neg_coord
    (ℱ : (Fin 1 → ℝ) → MeasurableSpace Unit) (N : (Fin 1 → ℝ) → Unit → ℕ)
    (P : Measure Unit) : ¬ IsMultiparameterPoissonProcess ℱ ![-1] 0 N P := fun h ↦ by
  have h0 : (0 : ℝ) ≤ ![-1] 0 := h.box_nonneg 0; norm_num at h0

/-- Negative sharpness benchmark: the constant process $N \equiv 1$ violates `vanishes_axes`
on $[0, 1]^2$. -/
theorem not_isMultiparameterPoissonProcess_const_one {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : (Fin 2 → ℝ) → MeasurableSpace Ω) (μ : ℝ≥0) (P : Measure Ω) :
    ¬ IsMultiparameterPoissonProcess ℱ (fun _ ↦ 1) μ (fun _ _ ↦ 1) P := fun h ↦ by
  have hP := h.isProbabilityMeasure
  have ⟨ω⟩ : Nonempty Ω := by_contra fun hne ↦ by
    simpa [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)] using hP.measure_univ
  exact Nat.one_ne_zero (h.vanishes_axes 0 ⟨le_rfl, fun _ ↦ zero_le_one⟩ ⟨0, rfl⟩ ω)

/-- Negative sharpness benchmark: the identically zero process $N \equiv 0$ cannot be a
multiparameter Poisson process of positive intensity $\mu = 1$ on $[0, 1]^2$. -/
theorem not_isMultiparameterPoissonProcess_pos_intensity_const_zero {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : (Fin 2 → ℝ) → MeasurableSpace Ω) (P : Measure Ω) :
    ¬ IsMultiparameterPoissonProcess ℱ (fun _ ↦ 1) 1 (fun _ _ ↦ 0) P := by
  intro h
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨M, hM, _, _, hlaw⟩ := h.rectIncrement_spec ⟨le_rfl, fun _ ↦ zero_le_one⟩
    ⟨fun _ ↦ zero_le_one, le_rfl⟩ (fun _ ↦ zero_le_one)
  have hM0 : M = fun _ ↦ 0 := by
    ext ω; have heq := hM ω; simp [rectIncrement] at heq; exact_mod_cast heq.symm
  have hlaw1 : HasLaw (fun _ : Ω ↦ (0 : ℕ)) (poissonMeasure 1) P := by
    rw [← hM0]
    convert hlaw
    symm
    rw [one_mul]
    exact NNReal.eq (by simp)
  have hmass := congrArg (fun ν : Measure ℕ ↦ ν {0}) hlaw1.map_eq
  rw [Measure.map_const, smul_apply, smul_eq_mul, measure_univ, one_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton 0)] at hmass
  exact one_ne_zero (TauCeti.Probability.poissonMeasure_singleton_zero_eq_one_iff.mp hmass.symm)

/-- The multiparameter Kac–Stroock kernel
$\theta_n(t, \omega) = n^{d/2} \left(\prod_{i=1}^d t_i\right)^{(d-1)/2} (-1)^{N_n(t, \omega)}$. -/
def kacStroockKernel {Ω : Type*} (N : ℕ → (Fin d → ℝ) → Ω → ℕ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ) ^ ((d : ℝ) / 2) * (∏ i : Fin d, t i) ^ (((d : ℝ) - 1) / 2) * (-1 : ℝ) ^ (N n t ω)

/-- Definitional expansion of `kacStroockKernel`. -/
theorem kacStroockKernel_def {Ω : Type*} (N : ℕ → (Fin d → ℝ) → Ω → ℕ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) :
    kacStroockKernel N n t ω =
      (n : ℝ) ^ ((d : ℝ) / 2) * (∏ i : Fin d, t i) ^ (((d : ℝ) - 1) / 2) * (-1 : ℝ) ^ (N n t ω) :=
  rfl

/-- The continuous multiparameter Kac–Stroock process
$\zeta_n(t, \omega) = \int_{[0, t]} \theta_n(u, \omega)\, du$. -/
def kacStroockWalk {Ω : Type*} (N : ℕ → (Fin d → ℝ) → Ω → ℕ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) : ℝ :=
  ∫ u in Set.Icc (0 : Fin d → ℝ) t, kacStroockKernel N n u ω

/-- Definitional expansion of `kacStroockWalk`. -/
theorem kacStroockWalk_def {Ω : Type*} (N : ℕ → (Fin d → ℝ) → Ω → ℕ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) :
    kacStroockWalk N n t ω = ∫ u in Set.Icc (0 : Fin d → ℝ) t, kacStroockKernel N n u ω := rfl

/-- The multiparameter Kac–Stroock walk vanishes on the coordinate axes. -/
theorem vanishesOnAxes_kacStroockWalk {Ω : Type*} (N : ℕ → (Fin d → ℝ) → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    VanishesOnAxes (fun t ↦ kacStroockWalk N n t ω) := fun _ ⟨_, hi⟩ ↦ by
  simp [kacStroockWalk, Measure.restrict_eq_zero.mpr (volume_Icc_zero_eq_zero_of_coord_eq_zero hi)]

/-- Rectangular increment of `kacStroockWalk` over $(s, t]$ when the kernel is integrable on
$[0, T]$. -/
theorem rectIncrement_kacStroockWalk {Ω : Type*} {T s t : Fin d → ℝ}
    {N : ℕ → (Fin d → ℝ) → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hInt : IntegrableOn (fun u ↦ kacStroockKernel N n u ω) (paramBox T) volume) :
    rectIncrement (fun x ↦ kacStroockWalk N n x ω) s t =
      ∫ u in openClosedRect s t, kacStroockKernel N n u ω :=
  rectIncrement_integral_Icc hs hst htT hInt

end KacStroockDefs

end ProbabilityTheory
