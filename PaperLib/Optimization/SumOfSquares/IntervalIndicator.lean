module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import PaperLib.Optimization.SumOfSquares.MarkovLukacs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Univariate Interval SOS Indicator Optimization and Chebyshev-Moment Risk Bounds

Building on `MarkovLukacs` and `ChebyshevBasis`, this module develops: (1) exact Markov–Lukács
interval SOS upper indicators on $[-1, 1]$ for $[l, u] \cap [-1, 1]$ and
$[-1, 1] \setminus [l, u]$; (2) offline Lebesgue minimizers (existence via compactness in Chebyshev
coordinates, degree antitonicity, and $L^1([-1, 1])$ convergence via Weierstrass approximation);
and (3) Chebyshev-basis risk bounds, optimal SOS bounds, universal two-sided soundness, and
bounded-density convergence to $\mu([l, u])$.

## Main declarations

- `IsUpperIndicatorUnivariatePoly`, `upperIndicatorUnivariatePolySet`,
  `IsIntervalSOSUpperIndicator`, `isIntervalSOSUpperIndicator_iff_of_subset`,
  `IsIntervalSOSComplUpperIndicator`,
  `isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet`,
  `isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet`.
- `IsIntervalSOSLebesgueMinimizer`, `IsIntervalSOSComplLebesgueMinimizer`,
  `intervalSOSMinLebesgueIntegral`, `intervalSOSComplMinLebesgueIntegral`,
  `exists_isIntervalSOSLebesgueMinimizer`, `exists_isIntervalSOSComplLebesgueMinimizer`,
  `antitone_intervalSOSMinLebesgueIntegral`, `antitone_intervalSOSComplMinLebesgueIntegral`,
  `tendsto_setIntegral_of_isIntervalSOSLebesgueMinimizer`,
  `tendsto_setIntegral_of_isIntervalSOSComplLebesgueMinimizer`.
- `intervalChebyshevUpperBound`, `intervalChebyshevLowerBound`,
  `intervalChebyshevUpperBound_eq_integral`, `intervalChebyshevLowerBound_eq_one_sub_integral`,
  `measureReal_mem_Icc_intervalChebyshevBounds`, `optimalIntervalSOSUpperBound`,
  `optimalIntervalSOSLowerBound`, `optimalIntervalSOSLowerBound_le_measureReal`,
  `measureReal_le_optimalIntervalSOSUpperBound`, `monotone_optimalIntervalSOSLowerBound`,
  `antitone_optimalIntervalSOSUpperBound`,
  `tendsto_intervalChebyshevUpperBound_of_isLebesgueMinimizer`,
  `tendsto_intervalChebyshevLowerBound_of_isComplLebesgueMinimizer`,
  `tendsto_optimalIntervalSOSUpperBound_of_le_smul_volume`,
  `tendsto_optimalIntervalSOSLowerBound_of_le_smul_volume`.
-/

@[expose] public section

namespace Optimization.SumOfSquares

open MeasureTheory Polynomial
open scoped Polynomial

/-! ### Section 1: Univariate Upper-Indicator Polynomials & Exact Interval SOS Cones -/

/-- A polynomial $p \in \mathbb{R}[X]$ is an upper-indicator polynomial for $K$ over $B$ if
$p(z) \ge 1$ on $K$ and $p(z) \ge 0$ on $B$. -/
def IsUpperIndicatorUnivariatePoly (K B : Set ℝ) (p : ℝ[X]) : Prop :=
  (∀ z ∈ K, 1 ≤ p.eval z) ∧ (∀ z ∈ B, 0 ≤ p.eval z)

lemma isUpperIndicatorUnivariatePoly_def (K B : Set ℝ) (p : ℝ[X]) :
    IsUpperIndicatorUnivariatePoly K B p =
      ((∀ z ∈ K, 1 ≤ p.eval z) ∧ (∀ z ∈ B, 0 ≤ p.eval z)) := rfl

theorem isUpperIndicatorUnivariatePoly_iff {K B : Set ℝ} {p : ℝ[X]} :
    IsUpperIndicatorUnivariatePoly K B p ↔
      (∀ z ∈ K, 1 ≤ p.eval z) ∧ (∀ z ∈ B, 0 ≤ p.eval z) := Iff.rfl

@[simp] theorem IsUpperIndicatorUnivariatePoly.one (K B : Set ℝ) :
    IsUpperIndicatorUnivariatePoly K B 1 := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Any upper-indicator polynomial for $K$ over $B$ majorizes $\mathbf{1}_K$ on $B$. -/
theorem IsUpperIndicatorUnivariatePoly.indicator_le {K B : Set ℝ} {p : ℝ[X]}
    (hp : IsUpperIndicatorUnivariatePoly K B p) {z : ℝ} (hz : z ∈ B) :
    Set.indicator K (fun _ ↦ (1 : ℝ)) z ≤ p.eval z := by
  by_cases hzK : z ∈ K
  · simp [Set.indicator_of_mem hzK, hp.1 z hzK]
  · simp [Set.indicator_of_notMem hzK, hp.2 z hz]

/-- The set of degree-$\le d$ upper-indicator polynomials for $K$ over $B$. -/
def upperIndicatorUnivariatePolySet (K B : Set ℝ) (d : ℕ) : Set ℝ[X] :=
  {p : ℝ[X] | p.natDegree ≤ d ∧ IsUpperIndicatorUnivariatePoly K B p}

lemma upperIndicatorUnivariatePolySet_def (K B : Set ℝ) (d : ℕ) :
    upperIndicatorUnivariatePolySet K B d =
      {p : ℝ[X] | p.natDegree ≤ d ∧ IsUpperIndicatorUnivariatePoly K B p} := rfl

@[simp] theorem mem_upperIndicatorUnivariatePolySet_iff {K B : Set ℝ} {d : ℕ} {p : ℝ[X]} :
    p ∈ upperIndicatorUnivariatePolySet K B d ↔
      p.natDegree ≤ d ∧ IsUpperIndicatorUnivariatePoly K B p := Iff.rfl

/-- The constant polynomial `1` lies in `upperIndicatorUnivariatePolySet K B d`. -/
theorem one_mem_upperIndicatorUnivariatePolySet (K B : Set ℝ) (d : ℕ) :
    (1 : ℝ[X]) ∈ upperIndicatorUnivariatePolySet K B d := ⟨by simp, .one K B⟩

/-- Degree monotonicity of `upperIndicatorUnivariatePolySet`. -/
theorem upperIndicatorUnivariatePolySet_mono (K B : Set ℝ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    upperIndicatorUnivariatePolySet K B d₁ ⊆ upperIndicatorUnivariatePolySet K B d₂ :=
  fun _ ⟨hdeg, hind⟩ ↦ ⟨hdeg.trans hd, hind⟩

/-- Exact Markov–Lukács SOS upper-indicator predicate for $[l, u] \cap [-1, 1]$ on $[-1, 1]$. -/
def IsIntervalSOSUpperIndicator (l u : ℝ) (d : ℕ) (p : ℝ[X]) : Prop :=
  p ∈ intervalSOSCone (-1) 1 d ∧
    if max (-1) l < min 1 u then p - 1 ∈ intervalSOSCone (max (-1) l) (min 1 u) d
    else max (-1) l = min 1 u → 1 ≤ p.eval (max (-1) l)

lemma isIntervalSOSUpperIndicator_def (l u : ℝ) (d : ℕ) (p : ℝ[X]) :
    IsIntervalSOSUpperIndicator l u d p = (p ∈ intervalSOSCone (-1) 1 d ∧
      if max (-1) l < min 1 u then p - 1 ∈ intervalSOSCone (max (-1) l) (min 1 u) d
      else max (-1) l = min 1 u → 1 ≤ p.eval (max (-1) l)) := rfl

theorem isIntervalSOSUpperIndicator_iff_of_subset {l u : ℝ} (hl : -1 ≤ l) (hlu : l < u)
    (hu : u ≤ 1) (d : ℕ) (p : ℝ[X]) :
    IsIntervalSOSUpperIndicator l u d p ↔
      p ∈ intervalSOSCone (-1) 1 d ∧ p - 1 ∈ intervalSOSCone l u d := by
  simp [isIntervalSOSUpperIndicator_def, max_eq_right hl, min_eq_right hu, hlu]

/-- Exact Markov–Lukács SOS upper-indicator predicate for $[-1, 1] \setminus [l, u]$. -/
def IsIntervalSOSComplUpperIndicator (l u : ℝ) (d : ℕ) (pBar : ℝ[X]) : Prop :=
  pBar ∈ intervalSOSCone (-1) 1 d ∧
    (-1 < min 1 l → pBar - 1 ∈ intervalSOSCone (-1) (min 1 l) d) ∧
    (max (-1) u < 1 → pBar - 1 ∈ intervalSOSCone (max (-1) u) 1 d)

lemma isIntervalSOSComplUpperIndicator_def (l u : ℝ) (d : ℕ) (pBar : ℝ[X]) :
    IsIntervalSOSComplUpperIndicator l u d pBar = (pBar ∈ intervalSOSCone (-1) 1 d ∧
      (-1 < min 1 l → pBar - 1 ∈ intervalSOSCone (-1) (min 1 l) d) ∧
      (max (-1) u < 1 → pBar - 1 ∈ intervalSOSCone (max (-1) u) 1 d)) := rfl

/-- **Exact equivalence for interval SOS upper-indicator polynomials** ($l, u \in \mathbb{R}$). -/
theorem isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet
    (l u : ℝ) (d : ℕ) (p : ℝ[X]) :
    IsIntervalSOSUpperIndicator l u d p ↔
      p ∈ upperIndicatorUnivariatePolySet (Set.Icc l u ∩ Set.Icc (-1) 1) (Set.Icc (-1) 1) d := by
  rw [isIntervalSOSUpperIndicator_def, mem_upperIndicatorUnivariatePolySet_iff,
    isUpperIndicatorUnivariatePoly_iff, mem_intervalSOSCone_iff (by norm_num : (-1 : ℝ) < 1)]
  constructor
  · rintro ⟨⟨hdeg, hnn⟩, hcond⟩; refine ⟨hdeg, fun z hz ↦ ?_, hnn⟩
    have hlo : max (-1) l ≤ z := max_le hz.2.1 hz.1.1
    have hhi : z ≤ min 1 u := le_min hz.2.2 hz.1.2
    by_cases hlt : max (-1) l < min 1 u
    · simp only [hlt, ↓reduceIte] at hcond
      have hsub := ((mem_intervalSOSCone_iff hlt).mp hcond).2 z ⟨hlo, hhi⟩
      rw [eval_sub, eval_one] at hsub; linarith
    · simp only [hlt, ↓reduceIte] at hcond
      have heq : max (-1) l = min 1 u := le_antisymm (hlo.trans hhi) (not_lt.mp hlt)
      exact (le_antisymm (hhi.trans heq.symm.le) hlo) ▸ hcond heq
  · rintro ⟨hdeg, hK, hnn⟩; refine ⟨⟨hdeg, hnn⟩, ?_⟩
    split_ifs with hlt
    · rw [mem_intervalSOSCone_iff hlt]
      refine ⟨(natDegree_sub_le p 1).trans (by simp [hdeg]), fun z hz ↦ ?_⟩; rw [eval_sub, eval_one]
      linarith [hK z ⟨⟨(le_max_right (-1) l).trans hz.1, hz.2.trans (min_le_right 1 u)⟩,
        ⟨(le_max_left (-1) l).trans hz.1, hz.2.trans (min_le_left 1 u)⟩⟩]
    · exact fun heq ↦ hK (max (-1) l) ⟨⟨le_max_right (-1) l, heq.le.trans (min_le_right 1 u)⟩,
        ⟨le_max_left (-1) l, heq.le.trans (min_le_left 1 u)⟩⟩

/-- **Exact equivalence for complementary interval SOS upper-indicator polynomials**. -/
theorem isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet
    (l u : ℝ) (d : ℕ) (pBar : ℝ[X]) :
    IsIntervalSOSComplUpperIndicator l u d pBar ↔
      pBar ∈ upperIndicatorUnivariatePolySet (Set.Icc (-1) 1 \ Set.Icc l u) (Set.Icc (-1) 1) d := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  rw [isIntervalSOSComplUpperIndicator_def, mem_upperIndicatorUnivariatePolySet_iff,
    isUpperIndicatorUnivariatePoly_iff, mem_intervalSOSCone_iff h11]
  constructor
  · rintro ⟨⟨hdeg, hnn⟩, hL, hR⟩; refine ⟨hdeg, fun z ⟨⟨hz1, hz2⟩, hz_not⟩ ↦ ?_, hnn⟩
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz_not
    rcases hz_not with hzl | huz
    · have hmin : -1 < min 1 l := lt_min h11 (lt_of_le_of_lt hz1 hzl)
      have hsub := ((mem_intervalSOSCone_iff hmin).mp (hL hmin)).2 z ⟨hz1, le_min hz2 hzl.le⟩
      rw [eval_sub, eval_one] at hsub; linarith
    · have hmax : max (-1) u < 1 := max_lt h11 (lt_of_lt_of_le huz hz2)
      have hsub := ((mem_intervalSOSCone_iff hmax).mp (hR hmax)).2 z ⟨max_le hz1 huz.le, hz2⟩
      rw [eval_sub, eval_one] at hsub; linarith
  · rintro ⟨hdeg, hK, hnn⟩
    have hdeg_sub : (pBar - 1).natDegree ≤ d := (natDegree_sub_le pBar 1).trans (by simp [hdeg])
    refine ⟨⟨hdeg, hnn⟩, fun hL ↦ ?_, fun hR ↦ ?_⟩
    · have hiff : pBar - 1 ∈ intervalSOSCone (-1) (min 1 l) d ↔
          (pBar - 1).natDegree ≤ d ∧ ∀ z ∈ Set.Ioo (-1) (min 1 l), 0 ≤ (pBar - 1).eval z :=
        (mem_intervalSOSCone_tfae hL d (pBar - 1)).out 1 3
      refine hiff.mpr ⟨hdeg_sub, fun z hz ↦ ?_⟩; rw [eval_sub, eval_one]
      linarith [hK z ⟨⟨hz.1.le, (hz.2.trans_le (min_le_left 1 l)).le⟩,
        fun hlu ↦ not_lt_of_ge hlu.1 (hz.2.trans_le (min_le_right 1 l))⟩]
    · have hiff : pBar - 1 ∈ intervalSOSCone (max (-1) u) 1 d ↔
          (pBar - 1).natDegree ≤ d ∧ ∀ z ∈ Set.Ioo (max (-1) u) 1, 0 ≤ (pBar - 1).eval z :=
        (mem_intervalSOSCone_tfae hR d (pBar - 1)).out 1 3
      refine hiff.mpr ⟨hdeg_sub, fun z hz ↦ ?_⟩; rw [eval_sub, eval_one]
      linarith [hK z ⟨⟨((le_max_left (-1) u).trans_lt hz.1).le, hz.2.le⟩,
        fun hlu ↦ not_lt_of_ge hlu.2 ((le_max_right (-1) u).trans_lt hz.1)⟩]

@[simp] theorem IsIntervalSOSUpperIndicator.one (l u : ℝ) (d : ℕ) :
    IsIntervalSOSUpperIndicator l u d 1 :=
  (isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d 1).mpr
    (one_mem_upperIndicatorUnivariatePolySet _ _ d)

@[simp] theorem IsIntervalSOSComplUpperIndicator.one (l u : ℝ) (d : ℕ) :
    IsIntervalSOSComplUpperIndicator l u d 1 :=
  (isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d 1).mpr
    (one_mem_upperIndicatorUnivariatePolySet _ _ d)

/-- Degree monotonicity of `IsIntervalSOSUpperIndicator`. -/
theorem IsIntervalSOSUpperIndicator.mono {l u : ℝ} {d₁ d₂ : ℕ} {p : ℝ[X]} (hd : d₁ ≤ d₂)
    (hp : IsIntervalSOSUpperIndicator l u d₁ p) : IsIntervalSOSUpperIndicator l u d₂ p :=
  (isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d₂ p).mpr
    (upperIndicatorUnivariatePolySet_mono _ _ hd
      ((isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d₁ p).mp hp))

/-- Degree monotonicity of `IsIntervalSOSComplUpperIndicator`. -/
theorem IsIntervalSOSComplUpperIndicator.mono {l u : ℝ} {d₁ d₂ : ℕ} {pBar : ℝ[X]} (hd : d₁ ≤ d₂)
    (hpBar : IsIntervalSOSComplUpperIndicator l u d₁ pBar) :
    IsIntervalSOSComplUpperIndicator l u d₂ pBar :=
  (isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d₂ pBar).mpr
    (upperIndicatorUnivariatePolySet_mono _ _ hd
      ((isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d₁ pBar).mp
        hpBar))

/-- Membership of `IsIntervalSOSUpperIndicator` in `Polynomial.degreeLE ℝ d`. -/
theorem IsIntervalSOSUpperIndicator.mem_degreeLE {l u : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : IsIntervalSOSUpperIndicator l u d p) : p ∈ Polynomial.degreeLE ℝ d :=
  Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le
    ((isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d p).mp hp).1)

/-- Membership of `IsIntervalSOSComplUpperIndicator` in `Polynomial.degreeLE ℝ d`. -/
theorem IsIntervalSOSComplUpperIndicator.mem_degreeLE {l u : ℝ} {d : ℕ} {pBar : ℝ[X]}
    (hpBar : IsIntervalSOSComplUpperIndicator l u d pBar) : pBar ∈ Polynomial.degreeLE ℝ d :=
  Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le
    ((isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d pBar).mp
      hpBar).1)

/-- Positive linear witness: $1 - X$ satisfies `IsIntervalSOSUpperIndicator (-1) 0 1 (1 - X)`. -/
theorem one_sub_X_isIntervalSOSUpperIndicator : IsIntervalSOSUpperIndicator (-1) 0 1 (1 - X) := by
  rw [isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet]
  exact ⟨(natDegree_sub_le 1 X).trans (by simp),
    fun z hz ↦ by simp only [eval_sub, eval_one, eval_X]; linarith [hz.1.2],
    fun z hz ↦ by simp only [eval_sub, eval_one, eval_X]; linarith [hz.2]⟩

/-- Positive quadratic witness: $X^2 + 1$ satisfies `IsIntervalSOSUpperIndicator` ($d \ge 2$). -/
theorem X_sq_add_one_isIntervalSOSUpperIndicator (l u : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    IsIntervalSOSUpperIndicator l u d (X ^ 2 + 1) := by
  rw [isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet]
  exact ⟨(natDegree_add_le _ _).trans (by simp [hd]),
    fun z _ ↦ by simp only [eval_add, eval_pow, eval_X, eval_one]; nlinarith [sq_nonneg z],
    fun z _ ↦ by simp only [eval_add, eval_pow, eval_X, eval_one]; nlinarith [sq_nonneg z]⟩

/-- Negative witness: $-1$ never satisfies `IsIntervalSOSUpperIndicator`. -/
theorem neg_one_not_isIntervalSOSUpperIndicator (l u : ℝ) (d : ℕ) :
    ¬ IsIntervalSOSUpperIndicator l u d (-1) := fun h ↦ by
  have h0 := ((isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d _).mp
    h).2.2 0 (by norm_num); norm_num at h0

/-- Negative witness: $-1$ never satisfies `IsIntervalSOSComplUpperIndicator`. -/
theorem neg_one_not_isIntervalSOSComplUpperIndicator (l u : ℝ) (d : ℕ) :
    ¬ IsIntervalSOSComplUpperIndicator l u d (-1) := fun h ↦ by
  have h0 := ((isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d _).mp
    h).2.2 0 (by norm_num); norm_num at h0

/-- Negative witness: $0$ fails `IsIntervalSOSUpperIndicator l u d 0` when $[l, u] \cap [-1, 1]$
is nonempty. -/
theorem zero_not_isIntervalSOSUpperIndicator {l u : ℝ} (hlu : max (-1) l ≤ min 1 u) (d : ℕ) :
    ¬ IsIntervalSOSUpperIndicator l u d 0 := fun h ↦ by
  have h1 := ((isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d _).mp
    h).2.1 (max (-1) l) ⟨⟨le_max_right (-1) l, hlu.trans (min_le_right 1 u)⟩,
      ⟨le_max_left (-1) l, hlu.trans (min_le_left 1 u)⟩⟩; norm_num at h1

/-- Non-vacuity and non-tautology witnesses on $\mathbb{R}[X]$ for both SOS predicates. -/
theorem exists_nontrivial_and_not_isIntervalSOSIndicators (l u : ℝ) (d : ℕ) :
    ((∃ p : ℝ[X], p ≠ 0 ∧ IsIntervalSOSUpperIndicator l u d p) ∧
      (∃ p : ℝ[X], ¬ IsIntervalSOSUpperIndicator l u d p)) ∧
    ((∃ pBar : ℝ[X], pBar ≠ 0 ∧ IsIntervalSOSComplUpperIndicator l u d pBar) ∧
      (∃ pBar : ℝ[X], ¬ IsIntervalSOSComplUpperIndicator l u d pBar)) :=
  ⟨⟨⟨1, one_ne_zero, .one l u d⟩, ⟨-1, neg_one_not_isIntervalSOSUpperIndicator l u d⟩⟩,
    ⟨⟨1, one_ne_zero, .one l u d⟩, ⟨-1, neg_one_not_isIntervalSOSComplUpperIndicator l u d⟩⟩⟩

/-! ### Section 2: Offline Lebesgue Minimizers & $L^1([-1, 1])$ Convergence -/

/-- Degree-$d$ offline Lebesgue minimizer for $[l, u]$ on $[-1, 1]$. -/
def IsIntervalSOSLebesgueMinimizer (l u : ℝ) (d : ℕ) (p : ℝ[X]) : Prop :=
  IsIntervalSOSUpperIndicator l u d p ∧
    ∀ q : ℝ[X], IsIntervalSOSUpperIndicator l u d q →
      (∫ z in Set.Icc (-1 : ℝ) 1, p.eval z) ≤ ∫ z in Set.Icc (-1 : ℝ) 1, q.eval z

lemma isIntervalSOSLebesgueMinimizer_def (l u : ℝ) (d : ℕ) (p : ℝ[X]) :
    IsIntervalSOSLebesgueMinimizer l u d p = (IsIntervalSOSUpperIndicator l u d p ∧
      ∀ q : ℝ[X], IsIntervalSOSUpperIndicator l u d q →
        (∫ z in Set.Icc (-1 : ℝ) 1, p.eval z) ≤ ∫ z in Set.Icc (-1 : ℝ) 1, q.eval z) := rfl

/-- Degree-$d$ complementary offline Lebesgue minimizer for $[-1, 1] \setminus [l, u]$. -/
def IsIntervalSOSComplLebesgueMinimizer (l u : ℝ) (d : ℕ) (pBar : ℝ[X]) : Prop :=
  IsIntervalSOSComplUpperIndicator l u d pBar ∧
    ∀ q : ℝ[X], IsIntervalSOSComplUpperIndicator l u d q →
      (∫ z in Set.Icc (-1 : ℝ) 1, pBar.eval z) ≤ ∫ z in Set.Icc (-1 : ℝ) 1, q.eval z

lemma isIntervalSOSComplLebesgueMinimizer_def (l u : ℝ) (d : ℕ) (pBar : ℝ[X]) :
    IsIntervalSOSComplLebesgueMinimizer l u d pBar = (IsIntervalSOSComplUpperIndicator l u d pBar ∧
      ∀ q : ℝ[X], IsIntervalSOSComplUpperIndicator l u d q →
        (∫ z in Set.Icc (-1 : ℝ) 1, pBar.eval z) ≤ ∫ z in Set.Icc (-1 : ℝ) 1, q.eval z) := rfl

/-- Optimal degree-$d$ offline Lebesgue integral for $[l, u]$ on $[-1, 1]$. -/
noncomputable def intervalSOSMinLebesgueIntegral (l u : ℝ) (d : ℕ) : ℝ :=
  sInf ((fun p : ℝ[X] ↦ ∫ z in Set.Icc (-1 : ℝ) 1, p.eval z) ''
    {p : ℝ[X] | IsIntervalSOSUpperIndicator l u d p})

lemma intervalSOSMinLebesgueIntegral_def (l u : ℝ) (d : ℕ) :
    intervalSOSMinLebesgueIntegral l u d =
      sInf ((fun p : ℝ[X] ↦ ∫ z in Set.Icc (-1 : ℝ) 1, p.eval z) ''
        {p : ℝ[X] | IsIntervalSOSUpperIndicator l u d p}) := rfl

/-- Optimal degree-$d$ complementary offline Lebesgue integral for $[-1, 1] \setminus [l, u]$. -/
noncomputable def intervalSOSComplMinLebesgueIntegral (l u : ℝ) (d : ℕ) : ℝ :=
  sInf ((fun pBar : ℝ[X] ↦ ∫ z in Set.Icc (-1 : ℝ) 1, pBar.eval z) ''
    {pBar : ℝ[X] | IsIntervalSOSComplUpperIndicator l u d pBar})

lemma intervalSOSComplMinLebesgueIntegral_def (l u : ℝ) (d : ℕ) :
    intervalSOSComplMinLebesgueIntegral l u d =
      sInf ((fun pBar : ℝ[X] ↦ ∫ z in Set.Icc (-1 : ℝ) 1, pBar.eval z) ''
        {pBar : ℝ[X] | IsIntervalSOSComplUpperIndicator l u d pBar}) := rfl

private lemma volume_Icc_neg_one_one : (volume (Set.Icc (-1 : ℝ) 1)).toReal = 2 := by
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num

private noncomputable def chebyshevPolyOfCoeff (d : ℕ) (c : Fin (d + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.Chebyshev.T ℝ i

private lemma eval_chebyshevPolyOfCoeff (d : ℕ) (c : Fin (d + 1) → ℝ) (z : ℝ) :
    (chebyshevPolyOfCoeff d c).eval z =
      ∑ i : Fin (d + 1), c i * (Polynomial.Chebyshev.T ℝ i).eval z := by
  unfold chebyshevPolyOfCoeff; change evalRingHom z _ = _; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [evalRingHom]

private lemma chebyshevPolyOfCoeff_mem_degreeLE (d : ℕ) (c : Fin (d + 1) → ℝ) :
    chebyshevPolyOfCoeff d c ∈ Polynomial.degreeLE ℝ d :=
  Submodule.sum_mem _ fun i _ ↦ by
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Polynomial.Chebyshev.T_mem_degreeLE (Nat.le_of_lt_succ i.isLt))

private lemma continuous_integral_chebyshevPolyOfCoeff (d : ℕ) :
    Continuous (fun c : Fin (d + 1) → ℝ ↦
      ∫ z in Set.Icc (-1 : ℝ) 1, (chebyshevPolyOfCoeff d c).eval z) := by
  have hEq : (fun c : Fin (d + 1) → ℝ ↦
      ∫ z in Set.Icc (-1 : ℝ) 1, (chebyshevPolyOfCoeff d c).eval z) = fun c ↦
      ∑ i : Fin (d + 1), c i * ∫ z in Set.Icc (-1 : ℝ) 1, (Polynomial.Chebyshev.T ℝ i).eval z :=
    funext fun c ↦ by
      simp_rw [eval_chebyshevPolyOfCoeff]
      rw [integral_finsetSum Finset.univ
        (f := fun i z ↦ c i * (Polynomial.Chebyshev.T ℝ i).eval z) fun i _ ↦
        (continuous_const.mul (Polynomial.Chebyshev.T ℝ i).continuous).continuousOn
          |>.integrableOn_Icc]
      exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  exact hEq ▸ continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const

private lemma continuous_l1Norm_chebyshevPolyOfCoeff (d : ℕ) :
    Continuous (fun c : Fin (d + 1) → ℝ ↦
      ∫ z in Set.Icc (-1 : ℝ) 1, |(chebyshevPolyOfCoeff d c).eval z|) := by
  refine Metric.continuous_iff.mpr fun c ε hε ↦ ?_
  let M : ℝ := 2 * ((d : ℝ) + 1); have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun c' hc' ↦ ?_⟩
  have h1 : IntegrableOn (fun z ↦ |(chebyshevPolyOfCoeff d c').eval z|) (Set.Icc (-1 : ℝ) 1) :=
    (chebyshevPolyOfCoeff d c').continuous.abs.continuousOn.integrableOn_Icc
  have h2 : IntegrableOn (fun z ↦ |(chebyshevPolyOfCoeff d c).eval z|) (Set.Icc (-1 : ℝ) 1) :=
    (chebyshevPolyOfCoeff d c).continuous.abs.continuousOn.integrableOn_Icc
  have hpt : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      abs (|(chebyshevPolyOfCoeff d c').eval z| - |(chebyshevPolyOfCoeff d c).eval z|) ≤
        ((d : ℝ) + 1) * dist c' c := fun z hz ↦ (abs_abs_sub_abs_le_abs_sub _ _).trans <| by
    simp only [eval_chebyshevPolyOfCoeff, ← Finset.sum_sub_distrib, ← sub_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ dist c' c) fun i _ ↦ by
        rw [abs_mul]
        have hT := Polynomial.Chebyshev.abs_eval_T_real_le_one i (abs_le.mpr hz)
        have hci : |c' i - c i| ≤ dist c' c := Real.dist_eq (c' i) (c i) ▸ dist_le_pi_dist c' c i
        nlinarith [abs_nonneg (c' i - c i)]).trans_eq (by simp [Nat.cast_add])
  rw [Real.dist_eq, ← integral_sub h1 h2]
  exact abs_integral_le_integral_abs.trans_lt <|
    (setIntegral_mono_on (h1.sub h2).abs continuousOn_const.integrableOn_Icc
      measurableSet_Icc hpt).trans_lt <| by
    rw [setIntegral_const, Measure.real, volume_Icc_neg_one_one, smul_eq_mul]
    exact (show 2 * (((d : ℝ) + 1) * dist c' c) = M * dist c' c by dsimp [M]; ring).trans_lt
      ((mul_lt_mul_of_pos_left hc' hM).trans_eq (mul_div_cancel₀ ε hM.ne'))

private lemma l1Norm_chebyshevPolyOfCoeff_pos {d : ℕ} {c : Fin (d + 1) → ℝ} (hc : c ≠ 0) :
    0 < ∫ z in Set.Icc (-1 : ℝ) 1, |(chebyshevPolyOfCoeff d c).eval z| := by
  let p := chebyshevPolyOfCoeff d c
  have hp0 : p ≠ 0 := fun h0 ↦ hc <| funext fun i ↦
    (Polynomial.Chebyshev.chebyshevReprCoeff_eq_of_eq_sum
      (chebyshevPolyOfCoeff_mem_degreeLE d c) c rfl i).symm.trans <| by
      convert Polynomial.Chebyshev.chebyshevReprCoeff_zero (K := ℝ) d (Submodule.zero_mem _) i
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
    p.continuous.abs.continuousOn.integrableOn_Icc]
  have hfin : ({z : ℝ | p.eval z = 0}).Finite := p.roots.toFinset.finite_toSet.subset fun z hz ↦ by
    simpa [Polynomial.mem_roots hp0, Polynomial.IsRoot.def] using hz
  rw [show Function.support (fun z ↦ |p.eval z|) ∩ Set.Icc (-1 : ℝ) 1 =
      Set.Icc (-1 : ℝ) 1 \ {z : ℝ | p.eval z = 0} by ext z; simp [and_comm],
    measure_sdiff_null (hfin.measure_zero volume), Real.volume_Icc]; positivity

private lemma exists_lebesgue_minimizer_upperIndicator (K : Set ℝ) (d : ℕ) :
    ∃ p ∈ upperIndicatorUnivariatePolySet K (Set.Icc (-1) 1) d,
      ∀ q ∈ upperIndicatorUnivariatePolySet K (Set.Icc (-1) 1) d,
        (∫ z in Set.Icc (-1 : ℝ) 1, p.eval z) ≤ ∫ z in Set.Icc (-1 : ℝ) 1, q.eval z := by
  let J (c : Fin (d + 1) → ℝ) := ∫ z in Set.Icc (-1 : ℝ) 1, (chebyshevPolyOfCoeff d c).eval z
  let N (c : Fin (d + 1) → ℝ) := ∫ z in Set.Icc (-1 : ℝ) 1, |(chebyshevPolyOfCoeff d c).eval z|
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := (isCompact_sphere (0 : Fin (d + 1) → ℝ) 1).exists_isMinOn
    ⟨Pi.single 0 (1 : ℝ), by simp [Pi.norm_single]⟩
    (continuous_l1Norm_chebyshevPolyOfCoeff d).continuousOn
  have hm : 0 < N c₀ := l1Norm_chebyshevPolyOfCoeff_pos fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hc₀_mem; norm_num at hc₀_mem
  have hcoerc : ∀ c : Fin (d + 1) → ℝ, N c₀ * ‖c‖ ≤ N c := fun c ↦ by
    by_cases hc : c = 0
    · subst hc; simpa using setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
    · have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hmin : N c₀ ≤ N (‖c‖⁻¹ • c) := hc₀_min <| by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
      have hhom : N (‖c‖⁻¹ • c) = ‖c‖⁻¹ * N c := by
        simp only [N, ← integral_const_mul]; congr 1; ext z
        simp only [eval_chebyshevPolyOfCoeff, Pi.smul_apply, smul_eq_mul, mul_assoc,
          ← Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.mpr hn)]
      exact (mul_le_mul_of_nonneg_right (hhom ▸ hmin) hn.le).trans_eq (by field_simp [hn.ne'])
  have hce : ∀ z, Continuous (fun c : Fin (d + 1) → ℝ ↦ (chebyshevPolyOfCoeff d c).eval z) :=
    fun z ↦ by simp_rw [eval_chebyshevPolyOfCoeff]
               exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const
  let F : Set (Fin (d + 1) → ℝ) :=
    {c | IsUpperIndicatorUnivariatePoly K (Set.Icc (-1) 1) (chebyshevPolyOfCoeff d c)}
  have hF_cl : IsClosed F :=
    (show F = (⋂ z ∈ K, {c | (1 : ℝ) ≤ (chebyshevPolyOfCoeff d c).eval z}) ∩
        (⋂ z ∈ Set.Icc (-1 : ℝ) 1, {c | (0 : ℝ) ≤ (chebyshevPolyOfCoeff d c).eval z}) by
      ext c; simp [F, isUpperIndicatorUnivariatePoly_iff]) ▸
    (isClosed_biInter fun z _ ↦ isClosed_le continuous_const (hce z)).inter
      (isClosed_biInter fun z _ ↦ isClosed_le continuous_const (hce z))
  let c₁ : Fin (d + 1) → ℝ := Pi.single 0 1
  have hc₁_p : chebyshevPolyOfCoeff d c₁ = 1 := by
    unfold chebyshevPolyOfCoeff
    rw [Finset.sum_eq_single (0 : Fin (d + 1)) (fun i _ hi ↦ by simp [c₁, Pi.single_eq_of_ne hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [c₁]
  have hc₁_F : c₁ ∈ F := show IsUpperIndicatorUnivariatePoly K _ _ from hc₁_p ▸ .one K _
  have hJc₁ : J c₁ = 2 := by
    rw [show J c₁ = ∫ _z in Set.Icc (-1 : ℝ) 1, (1 : ℝ) by simp [J, hc₁_p],
      setIntegral_const, Measure.real, volume_Icc_neg_one_one, smul_eq_mul, mul_one]
  have hsub : F ∩ {c | J c ≤ 2} ⊆ Metric.closedBall 0 (2 / N c₀) := fun c ⟨hcF, hcJ⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hNJ : N c = J c :=
      setIntegral_congr_fun measurableSet_Icc fun z hz ↦ abs_of_nonneg (hcF.2 z hz)
    exact (le_div_iff₀' hm).mpr ((hcoerc c).trans (hNJ ▸ hcJ))
  obtain ⟨cStar, hcStar_mem, hcStar_min⟩ := ((isCompact_closedBall _ _).of_isClosed_subset
    (hF_cl.inter (isClosed_le (continuous_integral_chebyshevPolyOfCoeff d) continuous_const))
    hsub).exists_isMinOn ⟨c₁, hc₁_F, hJc₁.le⟩
    (continuous_integral_chebyshevPolyOfCoeff d).continuousOn
  refine ⟨chebyshevPolyOfCoeff d cStar, ⟨Polynomial.natDegree_le_of_degree_le
    (Polynomial.mem_degreeLE.mp (chebyshevPolyOfCoeff_mem_degreeLE d cStar)), hcStar_mem.1⟩,
    fun q hq ↦ ?_⟩
  let cq := Polynomial.Chebyshev.chebyshevReprCoeff d q
    (Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hq.1))
  have hcq_p : chebyshevPolyOfCoeff d cq = q :=
    (Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T _).symm
  have hcq_F : cq ∈ F := show IsUpperIndicatorUnivariatePoly K _ _ from hcq_p ▸ hq.2
  rw [← hcq_p]
  exact if hle2 : J cq ≤ 2 then hcStar_min ⟨hcq_F, hle2⟩
    else (hcStar_min ⟨hc₁_F, hJc₁.le⟩).trans (by linarith [hJc₁])

/-- **Existence of degree-$d$ offline Lebesgue minimizers** for $[l, u]$ on $[-1, 1]$. -/
theorem exists_isIntervalSOSLebesgueMinimizer (l u : ℝ) (d : ℕ) :
    ∃ p : ℝ[X], IsIntervalSOSLebesgueMinimizer l u d p := by
  obtain ⟨p, hp, hmin⟩ := exists_lebesgue_minimizer_upperIndicator (Set.Icc l u ∩ Set.Icc (-1) 1) d
  exact ⟨p, (isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d p).mpr hp,
    fun q hq ↦ hmin q
      ((isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d q).mp hq)⟩

/-- **Existence of degree-$d$ complementary offline Lebesgue minimizers** for
$[-1, 1] \setminus [l, u]$. -/
theorem exists_isIntervalSOSComplLebesgueMinimizer (l u : ℝ) (d : ℕ) :
    ∃ pBar : ℝ[X], IsIntervalSOSComplLebesgueMinimizer l u d pBar := by
  obtain ⟨pBar, hpBar, hmin⟩ :=
    exists_lebesgue_minimizer_upperIndicator (Set.Icc (-1) 1 \ Set.Icc l u) d
  exact ⟨pBar,
    (isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d pBar).mpr hpBar,
    fun q hq ↦ hmin q
      ((isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d q).mp hq)⟩

private lemma lebesgue_integral_lower_bound {K : Set ℝ} (hK_sub : K ⊆ Set.Icc (-1 : ℝ) 1)
    (hK_meas : MeasurableSet K) {p : ℝ[X]}
    (hp : IsUpperIndicatorUnivariatePoly K (Set.Icc (-1) 1) p) :
    (volume K).toReal ≤ ∫ z in Set.Icc (-1 : ℝ) 1, p.eval z := by
  rw [show (volume K).toReal = ∫ z in Set.Icc (-1 : ℝ) 1, Set.indicator K (fun _ ↦ (1 : ℝ)) z by
    rw [setIntegral_indicator hK_meas, Set.inter_eq_right.mpr hK_sub, setIntegral_const,
      Measure.real, smul_eq_mul, mul_one]]
  exact setIntegral_mono_on ((continuousOn_const.integrableOn_Icc (μ := volume)).indicator hK_meas)
    p.continuous.continuousOn.integrableOn_Icc measurableSet_Icc fun _ hz ↦ hp.indicator_le hz

/-- Lower bound on the Lebesgue integral of any interval SOS upper-indicator polynomial. -/
theorem volume_inter_le_setIntegral_of_isIntervalSOSUpperIndicator {l u : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : IsIntervalSOSUpperIndicator l u d p) :
    (volume (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1)).toReal ≤ ∫ z in Set.Icc (-1 : ℝ) 1, p.eval z :=
  lebesgue_integral_lower_bound Set.inter_subset_right (measurableSet_Icc.inter measurableSet_Icc)
    ((isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d p).mp hp).2

/-- Lower bound on the Lebesgue integral of any complementary interval SOS upper-indicator. -/
theorem volume_diff_le_setIntegral_of_isIntervalSOSComplUpperIndicator {l u : ℝ} {d : ℕ}
    {pBar : ℝ[X]} (hpBar : IsIntervalSOSComplUpperIndicator l u d pBar) :
    (volume (Set.Icc (-1 : ℝ) 1 \ Set.Icc l u)).toReal ≤ ∫ z in Set.Icc (-1 : ℝ) 1, pBar.eval z :=
  lebesgue_integral_lower_bound Set.sdiff_subset (measurableSet_Icc.diff measurableSet_Icc)
    ((isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d pBar).mp
      hpBar).2

/-- Any offline Lebesgue minimizer attains `intervalSOSMinLebesgueIntegral l u d`. -/
theorem IsIntervalSOSLebesgueMinimizer.setIntegral_eq {l u : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : IsIntervalSOSLebesgueMinimizer l u d p) :
    (∫ z in Set.Icc (-1 : ℝ) 1, p.eval z) = intervalSOSMinLebesgueIntegral l u d :=
  le_antisymm (le_csInf ⟨_, ⟨p, hp.1, rfl⟩⟩ fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hp.2 q hq)
    (csInf_le ⟨(volume (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1)).toReal, fun _ ⟨_, hq, hEq⟩ ↦
      hEq ▸ volume_inter_le_setIntegral_of_isIntervalSOSUpperIndicator hq⟩ ⟨p, hp.1, rfl⟩)

/-- Any complementary offline Lebesgue minimizer attains
`intervalSOSComplMinLebesgueIntegral l u d`. -/
theorem IsIntervalSOSComplLebesgueMinimizer.setIntegral_eq {l u : ℝ} {d : ℕ} {pBar : ℝ[X]}
    (hpBar : IsIntervalSOSComplLebesgueMinimizer l u d pBar) :
    (∫ z in Set.Icc (-1 : ℝ) 1, pBar.eval z) = intervalSOSComplMinLebesgueIntegral l u d :=
  le_antisymm (le_csInf ⟨_, ⟨pBar, hpBar.1, rfl⟩⟩ fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hpBar.2 q hq)
    (csInf_le ⟨(volume (Set.Icc (-1 : ℝ) 1 \ Set.Icc l u)).toReal, fun _ ⟨_, hq, hEq⟩ ↦
      hEq ▸ volume_diff_le_setIntegral_of_isIntervalSOSComplUpperIndicator hq⟩ ⟨pBar, hpBar.1, rfl⟩)

/-- Antitonicity of `intervalSOSMinLebesgueIntegral l u` in degree $d$. -/
theorem antitone_intervalSOSMinLebesgueIntegral (l u : ℝ) :
    Antitone (intervalSOSMinLebesgueIntegral l u) := fun d₁ _ hd ↦
  csInf_le_csInf ⟨(volume (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1)).toReal, fun _ ⟨_, hq, hEq⟩ ↦
      hEq ▸ volume_inter_le_setIntegral_of_isIntervalSOSUpperIndicator hq⟩
    ⟨_, ⟨1, .one l u d₁, rfl⟩⟩ fun _ ⟨p, hp, hEq⟩ ↦ ⟨p, hp.mono hd, hEq⟩

/-- Antitonicity of `intervalSOSComplMinLebesgueIntegral l u` in degree $d$. -/
theorem antitone_intervalSOSComplMinLebesgueIntegral (l u : ℝ) :
    Antitone (intervalSOSComplMinLebesgueIntegral l u) := fun d₁ _ hd ↦
  csInf_le_csInf ⟨(volume (Set.Icc (-1 : ℝ) 1 \ Set.Icc l u)).toReal, fun _ ⟨_, hq, hEq⟩ ↦
      hEq ▸ volume_diff_le_setIntegral_of_isIntervalSOSComplUpperIndicator hq⟩
    ⟨_, ⟨1, .one l u d₁, rfl⟩⟩ fun _ ⟨pBar, hpBar, hEq⟩ ↦ ⟨pBar, hpBar.mono hd, hEq⟩

private noncomputable def intervalTrapezoid (a b δ z : ℝ) : ℝ :=
  max 0 (min 1 (min ((z - (a - δ)) / δ) (((b + δ) - z) / δ)))

private lemma continuous_intervalTrapezoid (a b δ : ℝ) : Continuous (intervalTrapezoid a b δ) :=
  continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).div_const δ).min
      ((continuous_const.sub continuous_id).div_const δ)))

private lemma one_le_intervalTrapezoid {a b δ z : ℝ} (hδ : 0 < δ) (hz : z ∈ Set.Icc a b) :
    1 ≤ intervalTrapezoid a b δ z :=
  le_max_of_le_right (le_min le_rfl (le_min ((le_div_iff₀ hδ).mpr (by linarith [hz.1]))
    ((le_div_iff₀ hδ).mpr (by linarith [hz.2]))))

private lemma intervalTrapezoid_le_indicator {a b δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    intervalTrapezoid a b δ z ≤ Set.indicator (Set.Icc (a - δ) (b + δ)) (fun _ ↦ (1 : ℝ)) z := by
  by_cases hz : z ∈ Set.Icc (a - δ) (b + δ)
  · rw [Set.indicator_of_mem hz]; exact max_le (by norm_num) (min_le_left _ _)
  · rw [Set.indicator_of_notMem hz, Set.mem_Icc, not_and_or, not_le, not_le] at *
    exact max_le le_rfl (min_le_of_right_le <| hz.elim
      (fun _ ↦ min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
      (fun _ ↦ min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)))

private lemma exists_poly_upperIndicator_close_of_continuous {K : Set ℝ}
    (hK_sub : K ⊆ Set.Icc (-1 : ℝ) 1) (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_nn : ∀ z ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f z) (hf_ge : ∀ z ∈ K, 1 ≤ f z) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], IsUpperIndicatorUnivariatePoly K (Set.Icc (-1) 1) p ∧
      (∫ z in Set.Icc (-1 : ℝ) 1, p.eval z) ≤ (∫ z in Set.Icc (-1 : ℝ) 1, f z) + ε := by
  obtain ⟨q, hq⟩ :=
    exists_polynomial_near_of_continuousOn (-1) 1 f hf_cont.continuousOn (ε / 4) (by positivity)
  let p : ℝ[X] := q + Polynomial.C (ε / 4)
  have hp_ge : ∀ z ∈ Set.Icc (-1 : ℝ) 1, f z ≤ p.eval z := fun z hz ↦ by
    have h := (abs_lt.mp (hq z hz)).1; simp only [p, eval_add, eval_C]; linarith
  have hp_le : ∀ z ∈ Set.Icc (-1 : ℝ) 1, p.eval z ≤ f z + ε / 2 := fun z hz ↦ by
    have h := (abs_lt.mp (hq z hz)).2; simp only [p, eval_add, eval_C]; linarith
  have hint_f : IntegrableOn f (Set.Icc (-1 : ℝ) 1) := hf_cont.continuousOn.integrableOn_Icc
  refine ⟨p, ⟨fun z hz ↦ (hf_ge z hz).trans (hp_ge z (hK_sub hz)),
    fun z hz ↦ (hf_nn z hz).trans (hp_ge z hz)⟩,
    (setIntegral_mono_on p.continuous.continuousOn.integrableOn_Icc
      (hint_f.add (continuousOn_const.integrableOn_Icc (μ := volume))) measurableSet_Icc hp_le
      ).trans_eq ?_⟩
  change (∫ z in Set.Icc (-1 : ℝ) 1, (f z + ε / 2)) = _
  rw [integral_add hint_f (continuousOn_const.integrableOn_Icc (μ := volume)), setIntegral_const,
    Measure.real, volume_Icc_neg_one_one, smul_eq_mul]; ring

private lemma tendsto_minLebesgue_of_upper_approx {P : ℕ → ℝ[X] → Prop} {K : Set ℝ}
    (hP_iff : ∀ d p, P d p ↔ p ∈ upperIndicatorUnivariatePolySet K (Set.Icc (-1) 1) d)
    (hlb : ∀ d p, P d p → (volume K).toReal ≤ ∫ z in Set.Icc (-1 : ℝ) 1, p.eval z)
    (happrox : ∀ ε > 0, ∃ p : ℝ[X], IsUpperIndicatorUnivariatePoly K (Set.Icc (-1) 1) p ∧
      (∫ z in Set.Icc (-1 : ℝ) 1, p.eval z) < (volume K).toReal + ε) :
    Filter.Tendsto
      (fun d ↦ sInf ((fun p : ℝ[X] ↦ ∫ z in Set.Icc (-1 : ℝ) 1, p.eval z) '' {p | P d p}))
      Filter.atTop (nhds (volume K).toReal) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨p, hp, hp_int⟩ := happrox ε hε
  refine ⟨p.natDegree, fun d hd ↦ ?_⟩
  have h1 : (volume K).toReal ≤
      sInf ((fun q : ℝ[X] ↦ ∫ z in Set.Icc (-1 : ℝ) 1, q.eval z) '' {q | P d q}) :=
    le_csInf ⟨_, ⟨p, (hP_iff d p).mpr ⟨hd, hp⟩, rfl⟩⟩ fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hlb d q hq
  have h2 : sInf ((fun q : ℝ[X] ↦ ∫ z in Set.Icc (-1 : ℝ) 1, q.eval z) '' {q | P d q}) ≤
      ∫ z in Set.Icc (-1 : ℝ) 1, p.eval z :=
    csInf_le ⟨(volume K).toReal, fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hlb d q hq⟩
      ⟨p, (hP_iff d p).mpr ⟨hd, hp⟩, rfl⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith

private lemma Icc_inter_neg_one_one (l u : ℝ) :
    Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (max (-1) l) (min 1 u) := by
  ext z; simp [Set.mem_Icc, max_le_iff, le_min_iff]; tauto

/-- **$L^1([-1, 1])$ convergence of optimal offline Lebesgue integrals** for $[l, u]$. -/
theorem tendsto_intervalSOSMinLebesgueIntegral (l u : ℝ) :
    Filter.Tendsto (intervalSOSMinLebesgueIntegral l u) Filter.atTop
      (nhds (volume (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1)).toReal) := by
  refine tendsto_minLebesgue_of_upper_approx
    (fun d p ↦ isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d p)
    (fun _ _ hp ↦ volume_inter_le_setIntegral_of_isIntervalSOSUpperIndicator hp) fun ε hε ↦ ?_
  by_cases hle : max (-1) l ≤ min 1 u
  · let a := max (-1) l; let b := min 1 u; let δ : ℝ := ε / 8
    have hδ : 0 < δ := by positivity
    obtain ⟨p, hp, hp_int⟩ := exists_poly_upperIndicator_close_of_continuous Set.inter_subset_right
      (intervalTrapezoid a b δ) (continuous_intervalTrapezoid a b δ) (fun _ _ ↦ le_max_left _ _)
      (fun z hz ↦ one_le_intervalTrapezoid hδ (Icc_inter_neg_one_one l u ▸ hz))
      (show 0 < ε / 2 by positivity)
    have h1 : (∫ z in Set.Icc (-1 : ℝ) 1, intervalTrapezoid a b δ z) ≤
        ∫ z in Set.Icc (-1 : ℝ) 1, Set.indicator (Set.Icc (a - δ) (b + δ)) (fun _ ↦ (1 : ℝ)) z :=
      setIntegral_mono_on (continuous_intervalTrapezoid a b δ).continuousOn.integrableOn_Icc
        ((continuousOn_const.integrableOn_Icc (μ := volume)).indicator measurableSet_Icc)
        measurableSet_Icc fun z _ ↦ intervalTrapezoid_le_indicator hδ z
    rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
      smul_eq_mul, mul_one] at h1
    have h2 : (volume (Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (a - δ) (b + δ))).toReal ≤
        (volume (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1)).toReal + 2 * δ :=
      (ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono Set.inter_subset_right)).trans_eq <|
        by rw [Icc_inter_neg_one_one, Real.volume_Icc, Real.volume_Icc,
          ENNReal.toReal_ofReal (by dsimp [a, b]; linarith), ENNReal.toReal_ofReal (by linarith)]
           ring
    exact ⟨p, hp, by have : δ = ε / 8 := rfl; linarith⟩
  · have hK_empty : Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1 = ∅ := by
      rw [Icc_inter_neg_one_one, Set.Icc_eq_empty hle]
    exact ⟨0, ⟨fun z hz ↦ (hK_empty ▸ hz).elim, fun _ _ ↦ by simp⟩, by simp [hK_empty, hε]⟩

/-- **$L^1([-1, 1])$ convergence of any sequence of offline Lebesgue minimizers** for $[l, u]$. -/
theorem tendsto_setIntegral_of_isIntervalSOSLebesgueMinimizer (l u : ℝ) (pSeq : ℕ → ℝ[X])
    (hpSeq : ∀ d : ℕ, IsIntervalSOSLebesgueMinimizer l u d (pSeq d)) :
    Filter.Tendsto (fun d : ℕ ↦ ∫ z in Set.Icc (-1 : ℝ) 1, (pSeq d).eval z) Filter.atTop
      (nhds (volume (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1)).toReal) :=
  (funext fun d ↦ (hpSeq d).setIntegral_eq) ▸ tendsto_intervalSOSMinLebesgueIntegral l u

/-- **$L^1([-1, 1])$ convergence of optimal complementary offline Lebesgue integrals**. -/
theorem tendsto_intervalSOSComplMinLebesgueIntegral (l u : ℝ) :
    Filter.Tendsto (intervalSOSComplMinLebesgueIntegral l u) Filter.atTop
      (nhds (volume (Set.Icc (-1 : ℝ) 1 \ Set.Icc l u)).toReal) := by
  have hvol_sum : (volume (Set.Icc (-1 : ℝ) 1 \ Set.Icc l u)).toReal +
      (volume (Set.Icc (max (-1) l) (min 1 u))).toReal = 2 := by
    have hdisj : Disjoint (Set.Icc (-1 : ℝ) 1 \ Set.Icc l u) (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
    rw [← Icc_inter_neg_one_one, ← ENNReal.toReal_add
      (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono Set.sdiff_subset))
      (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono Set.inter_subset_right)),
      ← measure_union hdisj (measurableSet_Icc.inter measurableSet_Icc),
      show (Set.Icc (-1 : ℝ) 1 \ Set.Icc l u) ∪ (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1) =
        Set.Icc (-1 : ℝ) 1 by rw [Set.union_comm, Set.inter_comm, Set.inter_union_sdiff],
      volume_Icc_neg_one_one]
  refine tendsto_minLebesgue_of_upper_approx
    (fun d p ↦ isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d p)
    (fun _ _ hp ↦ volume_diff_le_setIntegral_of_isIntervalSOSComplUpperIndicator hp) fun ε hε ↦ ?_
  let a := max (-1) l; let b := min 1 u
  by_cases hab : a < b
  · let δ : ℝ := min (ε / 8) ((b - a) / 4)
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    have hδb : a + δ ≤ b - δ := by have : δ ≤ (b - a) / 4 := min_le_right _ _; linarith
    let g z := 1 - intervalTrapezoid (a + δ) (b - δ) δ z
    have hg_cont : Continuous g := continuous_const.sub (continuous_intervalTrapezoid _ _ _)
    obtain ⟨p, hp, hp_int⟩ := exists_poly_upperIndicator_close_of_continuous Set.sdiff_subset g
      hg_cont (fun _ _ ↦ sub_nonneg.mpr (max_le (by norm_num) (min_le_left _ _)))
      (fun z (hz : z ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc l u) ↦ by
        have hnot : z ∉ Set.Icc a b := fun h ↦
          hz.2 ⟨(le_max_right (-1) l).trans h.1, h.2.trans (min_le_right 1 u)⟩
        have hind := intervalTrapezoid_le_indicator (a := a + δ) (b := b - δ) hδ z
        rw [add_sub_cancel_right, sub_add_cancel, Set.indicator_of_notMem hnot] at hind
        dsimp [g]; linarith) (show 0 < ε / 2 by positivity)
    have hsub : Set.Icc (a + δ) (b - δ) ⊆ Set.Icc (-1 : ℝ) 1 := fun z hz ↦
      ⟨(le_max_left (-1) l).trans (by linarith [hz.1]),
        (by linarith [hz.2] : z ≤ b).trans (min_le_left 1 u)⟩
    have h1 : (∫ z in Set.Icc (-1 : ℝ) 1, g z) ≤ ∫ z in Set.Icc (-1 : ℝ) 1,
        (1 - Set.indicator (Set.Icc (a + δ) (b - δ)) (fun _ ↦ (1 : ℝ)) z) :=
      setIntegral_mono_on hg_cont.continuousOn.integrableOn_Icc
        ((continuousOn_const.integrableOn_Icc (μ := volume)).sub
          ((continuousOn_const.integrableOn_Icc (μ := volume)).indicator measurableSet_Icc))
        measurableSet_Icc fun z _ ↦ by
          dsimp [g]; by_cases hz : z ∈ Set.Icc (a + δ) (b - δ)
          · rw [Set.indicator_of_mem hz]; linarith [one_le_intervalTrapezoid hδ hz]
          · rw [Set.indicator_of_notMem hz]
            have h0 : 0 ≤ intervalTrapezoid (a + δ) (b - δ) δ z := le_max_left _ _; linarith
    rw [integral_sub (continuousOn_const.integrableOn_Icc (μ := volume))
      ((continuousOn_const.integrableOn_Icc (μ := volume)).indicator measurableSet_Icc),
      setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
      setIntegral_const, setIntegral_const, Measure.real, Measure.real, volume_Icc_neg_one_one,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at h1
    have hvol_ab : (volume (Set.Icc a b)).toReal = b - a := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    exact ⟨p, hp, by have : δ ≤ ε / 8 := min_le_left _ _; linarith⟩
  · have h0 : (volume (Set.Icc a b)).toReal = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero]
    refine ⟨1, .one _ _, ?_⟩
    simp only [eval_one, setIntegral_const, Measure.real, volume_Icc_neg_one_one, smul_eq_mul]
    linarith

/-- **$L^1([-1, 1])$ convergence of complementary offline Lebesgue minimizers**. -/
theorem tendsto_setIntegral_of_isIntervalSOSComplLebesgueMinimizer (l u : ℝ) (pBarSeq : ℕ → ℝ[X])
    (hpBarSeq : ∀ d : ℕ, IsIntervalSOSComplLebesgueMinimizer l u d (pBarSeq d)) :
    Filter.Tendsto (fun d : ℕ ↦ ∫ z in Set.Icc (-1 : ℝ) 1, (pBarSeq d).eval z) Filter.atTop
      (nhds (volume (Set.Icc (-1 : ℝ) 1 \ Set.Icc l u)).toReal) :=
  (funext fun d ↦ (hpBarSeq d).setIntegral_eq) ▸ tendsto_intervalSOSComplMinLebesgueIntegral l u

/-! ### Section 3: Chebyshev-Basis Risk Bounds, Optimal SOS Bounds & Bounded-Density Convergence -/

/-- Chebyshev-moment upper risk bound $\sum_{i=0}^{d} c_i(p) \int T_i(z)\,d\mu(z)$. -/
noncomputable def intervalChebyshevUpperBound (μ : Measure ℝ) (d : ℕ) (p : ℝ[X])
    (hp : p ∈ Polynomial.degreeLE ℝ d) : ℝ :=
  ∑ i : Fin (d + 1), Polynomial.Chebyshev.chebyshevReprCoeff d p hp i *
    (∫ z, (Polynomial.Chebyshev.T ℝ i).eval z ∂μ)

lemma intervalChebyshevUpperBound_def (μ : Measure ℝ) (d : ℕ) (p : ℝ[X])
    (hp : p ∈ Polynomial.degreeLE ℝ d) :
    intervalChebyshevUpperBound μ d p hp =
      ∑ i : Fin (d + 1), Polynomial.Chebyshev.chebyshevReprCoeff d p hp i *
        (∫ z, (Polynomial.Chebyshev.T ℝ i).eval z ∂μ) := rfl

/-- Chebyshev-moment lower risk bound $1 - \mathrm{intervalChebyshevUpperBound}\,\mu\,d$. -/
noncomputable def intervalChebyshevLowerBound (μ : Measure ℝ) (d : ℕ) (pBar : ℝ[X])
    (hpBar : pBar ∈ Polynomial.degreeLE ℝ d) : ℝ :=
  1 - intervalChebyshevUpperBound μ d pBar hpBar

lemma intervalChebyshevLowerBound_def (μ : Measure ℝ) (d : ℕ) (pBar : ℝ[X])
    (hpBar : pBar ∈ Polynomial.degreeLE ℝ d) :
    intervalChebyshevLowerBound μ d pBar hpBar =
      1 - intervalChebyshevUpperBound μ d pBar hpBar := rfl

private lemma integrable_eval_of_measure_compl_Icc_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (q : ℝ[X]) : Integrable (fun z ↦ q.eval z) μ := by
  have hint : IntegrableOn (fun z ↦ q.eval z) (Set.Icc (-1 : ℝ) 1) μ :=
    q.continuous.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ)] at hint

/-- For a finite measure $\mu$ on $[-1, 1]$, `intervalChebyshevUpperBound` equals $\int p\,d\mu$. -/
theorem intervalChebyshevUpperBound_eq_integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) :
    intervalChebyshevUpperBound μ d p hp = ∫ z, p.eval z ∂μ := by
  rw [intervalChebyshevUpperBound_def,
    show (fun z : ℝ ↦ p.eval z) = fun z ↦ ∑ i : Fin (d + 1),
      Polynomial.Chebyshev.chebyshevReprCoeff d p hp i * (Polynomial.Chebyshev.T ℝ i).eval z from
      funext fun z ↦ Polynomial.Chebyshev.eval_eq_sum_chebyshevReprCoeff_mul_eval_T hp z,
    integral_finsetSum Finset.univ
      (f := fun i z ↦ Polynomial.Chebyshev.chebyshevReprCoeff d p hp i *
        (Polynomial.Chebyshev.T ℝ i).eval z) fun i _ ↦
        (integrable_eval_of_measure_compl_Icc_eq_zero hμ
          (Polynomial.Chebyshev.T ℝ i)).const_mul _]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm

/-- For any finite measure $\mu$ on $[-1, 1]$, `intervalChebyshevLowerBound` is $1 - \int\bar p$. -/
theorem intervalChebyshevLowerBound_eq_one_sub_integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {d : ℕ} {pBar : ℝ[X]}
    (hpBar : pBar ∈ Polynomial.degreeLE ℝ d) :
    intervalChebyshevLowerBound μ d pBar hpBar = 1 - ∫ z, pBar.eval z ∂μ := by
  rw [intervalChebyshevLowerBound_def, intervalChebyshevUpperBound_eq_integral hμ hpBar]

private lemma measureReal_Icc_eq_inter {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (l u : ℝ) :
    μ.real (Set.Icc l u) = μ.real (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1) := by
  have hdisj : Disjoint (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1) (Set.Icc l u \ Set.Icc (-1 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  rw [← Set.inter_union_sdiff (Set.Icc l u) (Set.Icc (-1 : ℝ) 1),
    measureReal_union hdisj (measurableSet_Icc.diff measurableSet_Icc)]
  simp [Measure.real, measure_mono_null (Set.sdiff_subset_compl _ _) hμ]

private lemma measureReal_Icc_add_compl {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (l u : ℝ) :
    μ.real (Set.Icc l u) + μ.real (Set.Icc (-1 : ℝ) 1 \ Set.Icc l u) = 1 := by
  have hdisj : Disjoint (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1 \ Set.Icc l u) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
  rw [measureReal_Icc_eq_inter hμ l u,
    ← measureReal_union hdisj (measurableSet_Icc.diff measurableSet_Icc),
    show (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1) ∪ (Set.Icc (-1 : ℝ) 1 \ Set.Icc l u) =
      Set.Icc (-1 : ℝ) 1 by rw [Set.inter_comm, Set.inter_union_sdiff]]
  have hcompl : μ.real (Set.Icc (-1 : ℝ) 1) + μ.real (Set.Icc (-1 : ℝ) 1)ᶜ = μ.real Set.univ := by
    rw [← measureReal_union disjoint_compl_right measurableSet_Icc.compl, Set.union_compl_self]
  simp only [Measure.real, hμ, ENNReal.toReal_zero, add_zero, measure_univ,
    ENNReal.toReal_one] at hcompl; exact hcompl

private lemma measureReal_le_integral_of_upperIndicator {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {K : Set ℝ} (hK_meas : MeasurableSet K) {p : ℝ[X]}
    (hp : IsUpperIndicatorUnivariatePoly K (Set.Icc (-1) 1) p) :
    μ.real K ≤ ∫ z, p.eval z ∂μ := by
  rw [show μ.real K = ∫ z, Set.indicator K (fun _ ↦ (1 : ℝ)) z ∂μ by
    rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul, mul_one]]
  refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator hK_meas)
    (integrable_eval_of_measure_compl_Icc_eq_zero hμ p) ?_
  filter_upwards [show ∀ᵐ z ∂μ, z ∈ Set.Icc (-1 : ℝ) 1 by rw [ae_iff]; exact hμ] with _ hz
  exact hp.indicator_le hz

/-- One-sided upper soundness: $\mu([l, u]) \le \int p(z)\,d\mu(z)$. -/
theorem measureReal_le_integral_of_isIntervalSOSUpperIndicator {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {l u : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : IsIntervalSOSUpperIndicator l u d p) : μ.real (Set.Icc l u) ≤ ∫ z, p.eval z ∂μ := by
  rw [measureReal_Icc_eq_inter hμ l u]
  exact measureReal_le_integral_of_upperIndicator hμ (measurableSet_Icc.inter measurableSet_Icc)
    ((isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d p).mp hp).2

/-- One-sided lower soundness: $1 - \int \bar{p}(z)\,d\mu(z) \le \mu([l, u])$. -/
theorem one_sub_integral_le_measureReal_of_isIntervalSOSComplUpperIndicator {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {l u : ℝ} {d : ℕ} {pBar : ℝ[X]}
    (hpBar : IsIntervalSOSComplUpperIndicator l u d pBar) :
    1 - ∫ z, pBar.eval z ∂μ ≤ μ.real (Set.Icc l u) := by
  have hle := measureReal_le_integral_of_upperIndicator hμ
    (measurableSet_Icc.diff measurableSet_Icc)
    ((isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d pBar).mp
      hpBar).2
  linarith [measureReal_Icc_add_compl hμ l u]

/-- **Universal two-sided soundness of Chebyshev-moment interval risk bounds** on $[-1, 1]$. -/
theorem measureReal_mem_Icc_intervalChebyshevBounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {l u : ℝ} {d : ℕ} {p pBar : ℝ[X]}
    (hp : IsIntervalSOSUpperIndicator l u d p)
    (hpBar : IsIntervalSOSComplUpperIndicator l u d pBar) :
    μ.real (Set.Icc l u) ∈
      Set.Icc (intervalChebyshevLowerBound μ d pBar hpBar.mem_degreeLE)
        (intervalChebyshevUpperBound μ d p hp.mem_degreeLE) := by
  rw [Set.mem_Icc, intervalChebyshevLowerBound_eq_one_sub_integral hμ hpBar.mem_degreeLE,
    intervalChebyshevUpperBound_eq_integral hμ hp.mem_degreeLE]
  exact ⟨one_sub_integral_le_measureReal_of_isIntervalSOSComplUpperIndicator hμ hpBar,
    measureReal_le_integral_of_isIntervalSOSUpperIndicator hμ hp⟩

/-- Optimal degree-$d$ SOS upper bound on $\mu([l, u])$. -/
noncomputable def optimalIntervalSOSUpperBound (μ : Measure ℝ) (l u : ℝ) (d : ℕ) : ℝ :=
  sInf ((fun p : ℝ[X] ↦ ∫ z, p.eval z ∂μ) '' {p : ℝ[X] | IsIntervalSOSUpperIndicator l u d p})

lemma optimalIntervalSOSUpperBound_def (μ : Measure ℝ) (l u : ℝ) (d : ℕ) :
    optimalIntervalSOSUpperBound μ l u d = sInf ((fun p : ℝ[X] ↦ ∫ z, p.eval z ∂μ) ''
      {p : ℝ[X] | IsIntervalSOSUpperIndicator l u d p}) := rfl

/-- Optimal degree-$d$ SOS lower bound on $\mu([l, u])$. -/
noncomputable def optimalIntervalSOSLowerBound (μ : Measure ℝ) (l u : ℝ) (d : ℕ) : ℝ :=
  sSup ((fun pBar : ℝ[X] ↦ 1 - ∫ z, pBar.eval z ∂μ) ''
    {pBar : ℝ[X] | IsIntervalSOSComplUpperIndicator l u d pBar})

lemma optimalIntervalSOSLowerBound_def (μ : Measure ℝ) (l u : ℝ) (d : ℕ) :
    optimalIntervalSOSLowerBound μ l u d = sSup ((fun pBar : ℝ[X] ↦ 1 - ∫ z, pBar.eval z ∂μ) ''
      {pBar : ℝ[X] | IsIntervalSOSComplUpperIndicator l u d pBar}) := rfl

/-- Soundness of the optimal degree-$d$ SOS upper bound. -/
theorem measureReal_le_optimalIntervalSOSUpperBound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (l u : ℝ) (d : ℕ) :
    μ.real (Set.Icc l u) ≤ optimalIntervalSOSUpperBound μ l u d :=
  le_csInf ⟨_, ⟨1, .one l u d, rfl⟩⟩ fun _ ⟨_, hp, hEq⟩ ↦
    hEq ▸ measureReal_le_integral_of_isIntervalSOSUpperIndicator hμ hp

/-- Soundness of the optimal degree-$d$ SOS lower bound. -/
theorem optimalIntervalSOSLowerBound_le_measureReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (l u : ℝ) (d : ℕ) :
    optimalIntervalSOSLowerBound μ l u d ≤ μ.real (Set.Icc l u) :=
  csSup_le ⟨_, ⟨1, .one l u d, rfl⟩⟩ fun _ ⟨_, hpBar, hEq⟩ ↦
    hEq ▸ one_sub_integral_le_measureReal_of_isIntervalSOSComplUpperIndicator hμ hpBar

/-- Any feasible upper-indicator bounds `optimalIntervalSOSUpperBound` from above. -/
theorem optimalIntervalSOSUpperBound_le_of_isIntervalSOSUpperIndicator {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {l u : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : IsIntervalSOSUpperIndicator l u d p) :
    optimalIntervalSOSUpperBound μ l u d ≤ ∫ z, p.eval z ∂μ :=
  csInf_le ⟨μ.real (Set.Icc l u), fun _ ⟨_, hq, hEq⟩ ↦
    hEq ▸ measureReal_le_integral_of_isIntervalSOSUpperIndicator hμ hq⟩ ⟨p, hp, rfl⟩

/-- Any feasible complementary upper-indicator bounds `optimalIntervalSOSLowerBound` from below. -/
theorem le_optimalIntervalSOSLowerBound_of_isIntervalSOSComplUpperIndicator {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {l u : ℝ} {d : ℕ} {pBar : ℝ[X]}
    (hpBar : IsIntervalSOSComplUpperIndicator l u d pBar) :
    1 - ∫ z, pBar.eval z ∂μ ≤ optimalIntervalSOSLowerBound μ l u d :=
  le_csSup ⟨μ.real (Set.Icc l u), fun _ ⟨_, hq, hEq⟩ ↦
    hEq ▸ one_sub_integral_le_measureReal_of_isIntervalSOSComplUpperIndicator hμ hq⟩
    ⟨pBar, hpBar, rfl⟩

/-- Antitonicity of `optimalIntervalSOSUpperBound μ l u` in degree $d$. -/
theorem antitone_optimalIntervalSOSUpperBound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (l u : ℝ) :
    Antitone (optimalIntervalSOSUpperBound μ l u) := fun d₁ _ hd ↦
  csInf_le_csInf ⟨μ.real (Set.Icc l u), fun _ ⟨_, hq, hEq⟩ ↦
      hEq ▸ measureReal_le_integral_of_isIntervalSOSUpperIndicator hμ hq⟩
    ⟨_, ⟨1, .one l u d₁, rfl⟩⟩ fun _ ⟨p, hp, hEq⟩ ↦ ⟨p, hp.mono hd, hEq⟩

/-- Monotonicity of `optimalIntervalSOSLowerBound μ l u` in degree $d$. -/
theorem monotone_optimalIntervalSOSLowerBound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (l u : ℝ) :
    Monotone (optimalIntervalSOSLowerBound μ l u) := fun d₁ _ hd ↦
  csSup_le_csSup ⟨μ.real (Set.Icc l u), fun _ ⟨_, hq, hEq⟩ ↦
      hEq ▸ one_sub_integral_le_measureReal_of_isIntervalSOSComplUpperIndicator hμ hq⟩
    ⟨_, ⟨1, .one l u d₁, rfl⟩⟩ fun _ ⟨pBar, hpBar, hEq⟩ ↦ ⟨pBar, hpBar.mono hd, hEq⟩

private lemma integral_sub_measureReal_le_mul_lebesgue_gap {μ : Measure ℝ} [IsFiniteMeasure μ]
    {C : ℝ} (hC : 0 ≤ C) (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hdom : μ ≤ ENNReal.ofReal C • volume.restrict (Set.Icc (-1 : ℝ) 1))
    {K : Set ℝ} (hK_sub : K ⊆ Set.Icc (-1 : ℝ) 1) (hK_meas : MeasurableSet K) {p : ℝ[X]}
    (hp : IsUpperIndicatorUnivariatePoly K (Set.Icc (-1) 1) p) :
    (∫ z, p.eval z ∂μ) - μ.real K ≤
      C * ((∫ z in Set.Icc (-1 : ℝ) 1, p.eval z) - (volume K).toReal) := by
  have hp_v : IntegrableOn (fun z ↦ p.eval z) (Set.Icc (-1 : ℝ) 1) :=
    p.continuous.continuousOn.integrableOn_Icc
  have hi_v : IntegrableOn (Set.indicator K (fun _ ↦ (1 : ℝ))) (Set.Icc (-1 : ℝ) 1) :=
    (continuousOn_const.integrableOn_Icc (μ := volume)).indicator hK_meas
  rw [show (∫ z, p.eval z ∂μ) - μ.real K = ∫ z, (p.eval z - Set.indicator K (fun _ ↦ 1) z) ∂μ by
      rw [integral_sub (integrable_eval_of_measure_compl_Icc_eq_zero hμ p)
        ((integrable_const (1 : ℝ)).indicator hK_meas), integral_indicator hK_meas,
        setIntegral_const, smul_eq_mul, mul_one],
    show C * ((∫ z in Set.Icc (-1 : ℝ) 1, p.eval z) - (volume K).toReal) =
      ∫ z, (p.eval z - Set.indicator K (fun _ ↦ 1) z) ∂(ENNReal.ofReal C •
        volume.restrict (Set.Icc (-1 : ℝ) 1)) by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul, integral_sub hp_v hi_v,
        setIntegral_indicator hK_meas, Set.inter_eq_right.mpr hK_sub, setIntegral_const,
        Measure.real, smul_eq_mul, mul_one]]
  refine integral_mono_measure hdom (Measure.ae_smul_measure ?_ _)
    ((hp_v.sub hi_v).smul_measure ENNReal.ofReal_ne_top)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with _ hz
  exact sub_nonneg.mpr (hp.indicator_le hz)

/-- **Bounded-density convergence of offline Lebesgue-minimizer Chebyshev upper bounds**. -/
theorem tendsto_intervalChebyshevUpperBound_of_isLebesgueMinimizer {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C) (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hdom : μ ≤ ENNReal.ofReal C • volume.restrict (Set.Icc (-1 : ℝ) 1)) (l u : ℝ)
    (pSeq : ℕ → ℝ[X]) (hpSeq : ∀ d : ℕ, IsIntervalSOSLebesgueMinimizer l u d (pSeq d)) :
    Filter.Tendsto (fun d : ℕ ↦ intervalChebyshevUpperBound μ d (pSeq d) (hpSeq d).1.mem_degreeLE)
      Filter.atTop (nhds (μ.real (Set.Icc l u))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [sub_self, mul_zero, add_zero] using
      (tendsto_const_nhds (x := μ.real (Set.Icc l u))).add ((tendsto_const_nhds (x := C)).mul
        ((tendsto_setIntegral_of_isIntervalSOSLebesgueMinimizer l u pSeq hpSeq).sub
          (tendsto_const_nhds (x := (volume (Set.Icc l u ∩ Set.Icc (-1 : ℝ) 1)).toReal)))))
    (fun d ↦ by rw [intervalChebyshevUpperBound_eq_integral hμ (hpSeq d).1.mem_degreeLE]
                exact measureReal_le_integral_of_isIntervalSOSUpperIndicator hμ (hpSeq d).1)
    fun d ↦ by
      rw [intervalChebyshevUpperBound_eq_integral hμ (hpSeq d).1.mem_degreeLE]
      have hgap := integral_sub_measureReal_le_mul_lebesgue_gap hC hμ hdom Set.inter_subset_right
        (measurableSet_Icc.inter measurableSet_Icc)
        ((isIntervalSOSUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d (pSeq d)).mp
          (hpSeq d).1).2
      rw [← measureReal_Icc_eq_inter hμ l u] at hgap; linarith

/-- **Bounded-density convergence of complementary Lebesgue-minimizer Chebyshev lower bounds**. -/
theorem tendsto_intervalChebyshevLowerBound_of_isComplLebesgueMinimizer {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C) (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hdom : μ ≤ ENNReal.ofReal C • volume.restrict (Set.Icc (-1 : ℝ) 1)) (l u : ℝ)
    (pBarSeq : ℕ → ℝ[X])
    (hpBarSeq : ∀ d : ℕ, IsIntervalSOSComplLebesgueMinimizer l u d (pBarSeq d)) :
    Filter.Tendsto
      (fun d : ℕ ↦ intervalChebyshevLowerBound μ d (pBarSeq d) (hpBarSeq d).1.mem_degreeLE)
      Filter.atTop (nhds (μ.real (Set.Icc l u))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_self, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := μ.real (Set.Icc l u))).sub ((tendsto_const_nhds (x := C)).mul
        ((tendsto_setIntegral_of_isIntervalSOSComplLebesgueMinimizer l u pBarSeq hpBarSeq).sub
          (tendsto_const_nhds (x := (volume (Set.Icc (-1 : ℝ) 1 \ Set.Icc l u)).toReal)))))
    tendsto_const_nhds (fun d ↦ ?_) fun d ↦ by
      rw [intervalChebyshevLowerBound_eq_one_sub_integral hμ (hpBarSeq d).1.mem_degreeLE]
      exact one_sub_integral_le_measureReal_of_isIntervalSOSComplUpperIndicator hμ (hpBarSeq d).1
  rw [intervalChebyshevLowerBound_eq_one_sub_integral hμ (hpBarSeq d).1.mem_degreeLE]
  have hgap := integral_sub_measureReal_le_mul_lebesgue_gap hC hμ hdom Set.sdiff_subset
    (measurableSet_Icc.diff measurableSet_Icc)
    ((isIntervalSOSComplUpperIndicator_iff_mem_upperIndicatorUnivariatePolySet l u d
      (pBarSeq d)).mp (hpBarSeq d).1).2
  linarith [measureReal_Icc_add_compl hμ l u]

/-- **Bounded-density convergence of optimal degree-$d$ SOS upper bounds**. -/
theorem tendsto_optimalIntervalSOSUpperBound_of_le_smul_volume {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C) (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hdom : μ ≤ ENNReal.ofReal C • volume.restrict (Set.Icc (-1 : ℝ) 1)) (l u : ℝ) :
    Filter.Tendsto (optimalIntervalSOSUpperBound μ l u) Filter.atTop
      (nhds (μ.real (Set.Icc l u))) := by
  choose pSeq hpSeq using exists_isIntervalSOSLebesgueMinimizer l u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_intervalChebyshevUpperBound_of_isLebesgueMinimizer hC hμ hdom l u pSeq hpSeq)
    (fun d ↦ measureReal_le_optimalIntervalSOSUpperBound hμ l u d) fun d ↦ by
      rw [intervalChebyshevUpperBound_eq_integral hμ (hpSeq d).1.mem_degreeLE]
      exact optimalIntervalSOSUpperBound_le_of_isIntervalSOSUpperIndicator hμ (hpSeq d).1

/-- **Bounded-density convergence of optimal degree-$d$ SOS lower bounds**. -/
theorem tendsto_optimalIntervalSOSLowerBound_of_le_smul_volume {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C) (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hdom : μ ≤ ENNReal.ofReal C • volume.restrict (Set.Icc (-1 : ℝ) 1)) (l u : ℝ) :
    Filter.Tendsto (optimalIntervalSOSLowerBound μ l u) Filter.atTop
      (nhds (μ.real (Set.Icc l u))) := by
  choose pBarSeq hpBarSeq using exists_isIntervalSOSComplLebesgueMinimizer l u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_intervalChebyshevLowerBound_of_isComplLebesgueMinimizer hC hμ hdom l u pBarSeq
      hpBarSeq) tendsto_const_nhds
    (fun d ↦ by rw [intervalChebyshevLowerBound_eq_one_sub_integral hμ (hpBarSeq d).1.mem_degreeLE]
                exact le_optimalIntervalSOSLowerBound_of_isIntervalSOSComplUpperIndicator hμ
                  (hpBarSeq d).1)
    fun d ↦ optimalIntervalSOSLowerBound_le_measureReal hμ l u d

end Optimization.SumOfSquares
