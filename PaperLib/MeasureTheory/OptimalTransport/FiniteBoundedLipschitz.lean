module

public import PaperLib.MeasureTheory.Measure.Atomless
public import PaperLib.Topology.MetricSpace.BoundedLipschitz
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Lipschitz Metric on Finite Measures and Scaled Atomic Measures

This module develops the bounded-Lipschitz (Fortet–Mourier / Dudley) metric on spaces of finite
measures `MeasureTheory.FiniteMeasure X` over a pseudometric space $X$, together with the class
of $1/N$-scaled empirical / atomic measures `MeasureTheory.IsScaledAtomicMeasure`:

1. **Finite bounded-Lipschitz distance** (`finiteBoundedLipschitzDist`): supremum of
   $\lvert \int g \, d\mu - \int g \, d\nu \rvert$ over $g \in \mathrm{Lip}_1^1(X)$, with
   nonnegativity, vanishing on the diagonal, symmetry, boundedness above, total-mass deviation
   bounds, triangle inequality, Dirac–zero and Dirac–Dirac evaluations, and a strict positivity
   witness on $\mathbb{R}$.
2. **Scaled atomic measures** (`IsScaledAtomicMeasure`): measures of the form
   $\eta = \frac{1}{N} \sum_{x \in s} \delta_x$ for $N > 0$ and a finite multiset $s$ on $X$,
   establishing finiteness, pure atomicity (`MeasureTheory.IsPurelyAtomic`), exact total-mass and
   integration-by-summation formulas, additivity, scaled Dirac positive witnesses, and
   non-atomicity / Lebesgue counterexamples.

## Main declarations

* `MeasureTheory.finiteBoundedLipschitzDist`, `MeasureTheory.finiteBoundedLipschitzDist_nonneg`,
  `MeasureTheory.finiteBoundedLipschitzDist_self`, `MeasureTheory.finiteBoundedLipschitzDist_comm`,
  `MeasureTheory.finiteBoundedLipschitzDist_bddAbove`,
  `MeasureTheory.abs_integral_sub_le_finiteBoundedLipschitzDist`,
  `MeasureTheory.finiteBoundedLipschitzDist_le_totalMass_add`,
  `MeasureTheory.abs_totalMass_sub_le_finiteBoundedLipschitzDist`,
  `MeasureTheory.finiteBoundedLipschitzDist_triangle`.
* `MeasureTheory.finiteBoundedLipschitzDist_zero_dirac`,
  `MeasureTheory.finiteBoundedLipschitzDist_dirac_dirac_le`,
  `MeasureTheory.finiteBoundedLipschitzDist_dirac_zero_one_pos`.
* `MeasureTheory.IsScaledAtomicMeasure`, `MeasureTheory.isScaledAtomicMeasure_zero`,
  `MeasureTheory.IsScaledAtomicMeasure.isFiniteMeasure`,
  `MeasureTheory.IsScaledAtomicMeasure.isPurelyAtomic`,
  `MeasureTheory.IsScaledAtomicMeasure.totalMass_eq`,
  `MeasureTheory.IsScaledAtomicMeasure.integral_eq_sum`,
  `MeasureTheory.IsScaledAtomicMeasure.add`,
  `MeasureTheory.isScaledAtomicMeasure_inv_smul_dirac`,
  `MeasureTheory.not_isScaledAtomicMeasure_volume_real`,
  `MeasureTheory.not_isScaledAtomicMeasure_volume_Icc`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Bounded-Lipschitz Metric on Finite Measures -/

section FiniteBoundedLipschitzDist

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

omit [MeasurableSpace X] in
private lemma nonempty_lipschitzUnitSet : Nonempty (Metric.lipschitzUnitSet X) :=
  ⟨⟨0, Metric.zero_mem_lipschitzUnitSet⟩⟩

private lemma abs_integral_sub_le_totalMass_add (μ ν : FiniteMeasure X)
    {g : X → ℝ} (hg : g ∈ Metric.lipschitzUnitSet X) :
    |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)| ≤
      (μ : Measure X).real Set.univ + (ν : Measure X).real Set.univ := by
  have hg_bdd : ∀ x : X, ‖g x‖ ≤ 1 := fun x ↦ by
    simpa [Real.norm_eq_abs] using (Metric.mem_lipschitzUnitSet_iff.mp hg).1 x
  have hμ : |∫ x, g x ∂(μ : Measure X)| ≤ (μ : Measure X).real Set.univ := by
    calc |∫ x, g x ∂(μ : Measure X)|
        = ‖∫ x, g x ∂(μ : Measure X)‖ := (Real.norm_eq_abs _).symm
      _ ≤ 1 * (μ : Measure X).real Set.univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall hg_bdd)
      _ = (μ : Measure X).real Set.univ := one_mul _
  have hν : |∫ x, g x ∂(ν : Measure X)| ≤ (ν : Measure X).real Set.univ := by
    calc |∫ x, g x ∂(ν : Measure X)|
        = ‖∫ x, g x ∂(ν : Measure X)‖ := (Real.norm_eq_abs _).symm
      _ ≤ 1 * (ν : Measure X).real Set.univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall hg_bdd)
      _ = (ν : Measure X).real Set.univ := one_mul _
  exact (abs_sub _ _).trans (add_le_add hμ hν)

/-- Bounded-Lipschitz distance between finite measures $\mu, \nu \in \mathcal{M}_f(X)$:
$d_{\mathrm{BL}}(\mu, \nu) = \sup_{g \in \mathrm{Lip}_1^1(X)}
\lvert \int g \, d\mu - \int g \, d\nu \rvert$. -/
noncomputable def finiteBoundedLipschitzDist (μ ν : FiniteMeasure X) : ℝ :=
  sSup (Set.range fun g : Metric.lipschitzUnitSet X ↦
    |∫ x, g.1 x ∂(μ : Measure X) - ∫ x, g.1 x ∂(ν : Measure X)|)

/-- Function-level definitional equality for `MeasureTheory.finiteBoundedLipschitzDist`. -/
lemma finiteBoundedLipschitzDist_def :
    (finiteBoundedLipschitzDist : FiniteMeasure X → FiniteMeasure X → ℝ) =
      fun (μ ν : FiniteMeasure X) ↦
        sSup (Set.range fun g : Metric.lipschitzUnitSet X ↦
          |∫ x, g.1 x ∂(μ : Measure X) - ∫ x, g.1 x ∂(ν : Measure X)|) := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.finiteBoundedLipschitzDist`. -/
@[simp, grind =] lemma finiteBoundedLipschitzDist_apply (μ ν : FiniteMeasure X) :
    finiteBoundedLipschitzDist μ ν =
      sSup (Set.range fun g : Metric.lipschitzUnitSet X ↦
        |∫ x, g.1 x ∂(μ : Measure X) - ∫ x, g.1 x ∂(ν : Measure X)|) := by
  rfl

/-- Nonnegativity of `MeasureTheory.finiteBoundedLipschitzDist`. -/
theorem finiteBoundedLipschitzDist_nonneg (μ ν : FiniteMeasure X) :
    0 ≤ finiteBoundedLipschitzDist μ ν :=
  Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact abs_nonneg _)

/-- Self-distance vanishes for `MeasureTheory.finiteBoundedLipschitzDist`. -/
theorem finiteBoundedLipschitzDist_self (μ : FiniteMeasure X) :
    finiteBoundedLipschitzDist μ μ = 0 := by
  have : Nonempty (Metric.lipschitzUnitSet X) := nonempty_lipschitzUnitSet
  simp [finiteBoundedLipschitzDist_apply]

/-- Symmetry of `MeasureTheory.finiteBoundedLipschitzDist`. -/
theorem finiteBoundedLipschitzDist_comm (μ ν : FiniteMeasure X) :
    finiteBoundedLipschitzDist μ ν = finiteBoundedLipschitzDist ν μ := by
  simp only [finiteBoundedLipschitzDist_apply, abs_sub_comm]

/-- Boundedness above of the supremum defining `MeasureTheory.finiteBoundedLipschitzDist`. -/
theorem finiteBoundedLipschitzDist_bddAbove (μ ν : FiniteMeasure X) :
    BddAbove (Set.range fun g : Metric.lipschitzUnitSet X ↦
      |∫ x, g.1 x ∂(μ : Measure X) - ∫ x, g.1 x ∂(ν : Measure X)|) :=
  ⟨(μ : Measure X).real Set.univ + (ν : Measure X).real Set.univ, by
    rintro _ ⟨g, rfl⟩
    exact abs_integral_sub_le_totalMass_add μ ν g.2⟩

/-- Any $g \in \mathrm{Lip}_1^1(X)$ satisfies
$\lvert \int g \, d\mu - \int g \, d\nu \rvert \le d_{\mathrm{BL}}(\mu, \nu)$. -/
theorem abs_integral_sub_le_finiteBoundedLipschitzDist (μ ν : FiniteMeasure X)
    {g : X → ℝ} (hg : g ∈ Metric.lipschitzUnitSet X) :
    |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)| ≤
      finiteBoundedLipschitzDist μ ν :=
  le_csSup (finiteBoundedLipschitzDist_bddAbove μ ν) ⟨⟨g, hg⟩, rfl⟩

/-- Supremum upper bound: any uniform bound over $\mathrm{Lip}_1^1(X)$ bounds
`MeasureTheory.finiteBoundedLipschitzDist`. -/
theorem finiteBoundedLipschitzDist_le_of_forall_abs_integral_sub_le
    {μ ν : FiniteMeasure X} {C : ℝ}
    (hle : ∀ g ∈ Metric.lipschitzUnitSet X,
      |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)| ≤ C) :
    finiteBoundedLipschitzDist μ ν ≤ C := by
  have : Nonempty (Metric.lipschitzUnitSet X) := nonempty_lipschitzUnitSet
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨g, rfl⟩; exact hle g.1 g.2)

/-- Total-mass upper bound $d_{\mathrm{BL}}(\mu, \nu) \le \mu(X) + \nu(X)$. -/
theorem finiteBoundedLipschitzDist_le_totalMass_add (μ ν : FiniteMeasure X) :
    finiteBoundedLipschitzDist μ ν ≤
      (μ : Measure X).real Set.univ + (ν : Measure X).real Set.univ :=
  finiteBoundedLipschitzDist_le_of_forall_abs_integral_sub_le
    fun _ hg ↦ abs_integral_sub_le_totalMass_add μ ν hg

/-- Total-mass difference lower bound $\lvert \mu(X) - \nu(X) \rvert \le d_{\mathrm{BL}}(\mu, \nu)$
obtained by testing against the constant function $1 \in \mathrm{Lip}_1^1(X)$. -/
theorem abs_totalMass_sub_le_finiteBoundedLipschitzDist (μ ν : FiniteMeasure X) :
    |(μ : Measure X).real Set.univ - (ν : Measure X).real Set.univ| ≤
      finiteBoundedLipschitzDist μ ν := by
  have hone : (fun _ : X ↦ (1 : ℝ)) ∈ Metric.lipschitzUnitSet X := by
    rw [Metric.lipschitzUnitSet_def]
    exact Metric.const_mem_lipschitzBoundedBySet zero_le_one (by norm_num)
  have hle := abs_integral_sub_le_finiteBoundedLipschitzDist μ ν hone
  simpa using hle

/-- Triangle inequality for `MeasureTheory.finiteBoundedLipschitzDist`. -/
theorem finiteBoundedLipschitzDist_triangle (μ ρ ν : FiniteMeasure X) :
    finiteBoundedLipschitzDist μ ν ≤
      finiteBoundedLipschitzDist μ ρ + finiteBoundedLipschitzDist ρ ν := by
  refine finiteBoundedLipschitzDist_le_of_forall_abs_integral_sub_le fun g hg ↦ ?_
  calc |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)|
      ≤ |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ρ : Measure X)| +
          |∫ x, g x ∂(ρ : Measure X) - ∫ x, g x ∂(ν : Measure X)| := by
          simpa [sub_eq_add_neg, add_assoc] using abs_sub_le
            (∫ x, g x ∂(μ : Measure X))
            (∫ x, g x ∂(ρ : Measure X))
            (∫ x, g x ∂(ν : Measure X))
    _ ≤ finiteBoundedLipschitzDist μ ρ + finiteBoundedLipschitzDist ρ ν :=
        add_le_add (abs_integral_sub_le_finiteBoundedLipschitzDist μ ρ hg)
          (abs_integral_sub_le_finiteBoundedLipschitzDist ρ ν hg)

/-- Exact distance between the zero measure and a Dirac point mass:
$d_{\mathrm{BL}}(0, \delta_x) = 1$. -/
theorem finiteBoundedLipschitzDist_zero_dirac (x : X) :
    finiteBoundedLipschitzDist (0 : FiniteMeasure X)
      (⟨Measure.dirac x, inferInstance⟩ : FiniteMeasure X) = 1 := by
  refine le_antisymm ?_ ?_
  · have hup := finiteBoundedLipschitzDist_le_totalMass_add (0 : FiniteMeasure X)
      (⟨Measure.dirac x, inferInstance⟩ : FiniteMeasure X)
    simpa using hup
  · have hlo := abs_totalMass_sub_le_finiteBoundedLipschitzDist (0 : FiniteMeasure X)
      (⟨Measure.dirac x, inferInstance⟩ : FiniteMeasure X)
    simpa using hlo

/-- Upper bound $d_{\mathrm{BL}}(\delta_x, \delta_y) \le \min(\mathrm{dist}(x, y), 2)$ on an
`OpensMeasurableSpace`. -/
theorem finiteBoundedLipschitzDist_dirac_dirac_le [OpensMeasurableSpace X] (x y : X) :
    finiteBoundedLipschitzDist
      (⟨Measure.dirac x, inferInstance⟩ : FiniteMeasure X)
      (⟨Measure.dirac y, inferInstance⟩ : FiniteMeasure X) ≤ min (dist x y) 2 := by
  refine finiteBoundedLipschitzDist_le_of_forall_abs_integral_sub_le fun g hg ↦ ?_
  have hgm : Measurable g := (Metric.continuous_of_mem_lipschitzSet hg.2).measurable
  change |∫ z, g z ∂Measure.dirac x - ∫ z, g z ∂Measure.dirac y| ≤ min (dist x y) 2
  rw [integral_dirac' g _ hgm.stronglyMeasurable, integral_dirac' g _ hgm.stronglyMeasurable]
  have hmem := Metric.mem_lipschitzUnitSet_iff.mp hg
  exact le_min (hmem.2 x y) ((abs_sub _ _).trans (by linarith [hmem.1 x, hmem.1 y]))

/-- Positive separation witness on $\mathbb{R}$: $0 < d_{\mathrm{BL}}(\delta_0, \delta_1)$. -/
theorem finiteBoundedLipschitzDist_dirac_zero_one_pos :
    0 < finiteBoundedLipschitzDist
      (⟨Measure.dirac (0 : ℝ), inferInstance⟩ : FiniteMeasure ℝ)
      (⟨Measure.dirac (1 : ℝ), inferInstance⟩ : FiniteMeasure ℝ) := by
  have hmem : (Metric.clampedIdReal : ℝ → ℝ) ∈ Metric.lipschitzUnitSet ℝ :=
    Metric.clampedIdReal_mem_lipschitzUnitSet
  have hgm : Measurable (Metric.clampedIdReal : ℝ → ℝ) :=
    (Metric.continuous_of_mem_lipschitzSet hmem.2).measurable
  have hle : |∫ x, Metric.clampedIdReal x ∂Measure.dirac (0 : ℝ) -
      ∫ x, Metric.clampedIdReal x ∂Measure.dirac (1 : ℝ)| ≤
      finiteBoundedLipschitzDist
        (⟨Measure.dirac (0 : ℝ), inferInstance⟩ : FiniteMeasure ℝ)
        (⟨Measure.dirac (1 : ℝ), inferInstance⟩ : FiniteMeasure ℝ) :=
    abs_integral_sub_le_finiteBoundedLipschitzDist
      (⟨Measure.dirac (0 : ℝ), inferInstance⟩ : FiniteMeasure ℝ)
      (⟨Measure.dirac (1 : ℝ), inferInstance⟩ : FiniteMeasure ℝ) hmem
  have h0 : Metric.clampedIdReal 0 = 0 := by norm_num [Metric.clampedIdReal_def]
  rw [integral_dirac' _ _ hgm.stronglyMeasurable, integral_dirac' _ _ hgm.stronglyMeasurable,
    h0, Metric.clampedIdReal_one] at hle
  norm_num at hle
  linarith

end FiniteBoundedLipschitzDist

/-! ### 2. Scaled Atomic Measures -/

section ScaledAtomicMeasure

variable {X : Type*} [MeasurableSpace X]

/-- A measure $\eta$ on $X$ is $N$-scaled atomic if $N > 0$ and $\eta = \frac{1}{N} \sum_{x \in s}
\delta_x$ for a finite multiset $s$ of points in $X$. -/
def IsScaledAtomicMeasure (N : ℝ) (η : Measure X) : Prop :=
  0 < N ∧ ∃ s : Multiset X, η = (s.map fun x ↦ ENNReal.ofReal N⁻¹ • Measure.dirac x).sum

/-- Definitional characterization of `MeasureTheory.IsScaledAtomicMeasure`. -/
@[simp, grind =] lemma isScaledAtomicMeasure_iff (N : ℝ) (η : Measure X) :
    IsScaledAtomicMeasure N η ↔
      0 < N ∧ ∃ s : Multiset X,
        η = (s.map fun x ↦ ENNReal.ofReal N⁻¹ • Measure.dirac x).sum := by
  rfl

/-- The zero measure is $N$-scaled atomic (witnessed by the empty multiset) for any $N > 0$. -/
theorem isScaledAtomicMeasure_zero {N : ℝ} (hN : 0 < N) :
    IsScaledAtomicMeasure N (0 : Measure X) :=
  ⟨hN, 0, by simp⟩

private lemma isFiniteMeasure_sum_smul_dirac (c : ℝ≥0∞) (hc : c ≠ ⊤) (s : Multiset X) :
    IsFiniteMeasure (s.map fun x ↦ c • Measure.dirac x).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using MeasureTheory.isFiniteMeasureZero
  | cons a s ih =>
    have hdir : IsFiniteMeasure (c • Measure.dirac a) := by
      refine ⟨?_⟩
      simp [lt_top_iff_ne_top.mpr hc]
    simpa using @MeasureTheory.isFiniteMeasureAdd _ _ _ _ hdir ih

/-- Every $N$-scaled atomic measure is finite. -/
theorem IsScaledAtomicMeasure.isFiniteMeasure {N : ℝ} {η : Measure X}
    (h : IsScaledAtomicMeasure N η) : IsFiniteMeasure η := by
  rcases h with ⟨_, s, rfl⟩
  exact isFiniteMeasure_sum_smul_dirac (ENNReal.ofReal N⁻¹) ENNReal.ofReal_ne_top s

private lemma exists_mem_of_sum_smul_dirac_pos [MeasurableSingletonClass X]
    (c : ℝ≥0∞) (s : Multiset X)
    {A : Set X} (hpos : 0 < (s.map fun x ↦ c • Measure.dirac x).sum A) :
    ∃ x ∈ s, x ∈ A := by
  induction s using Multiset.induction_on with
  | empty =>
    simp at hpos
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_apply, smul_apply,
      smul_eq_mul] at hpos
    rcases lt_or_ge 0 (c * Measure.dirac a A) with ha | ha
    · refine ⟨a, Multiset.mem_cons_self a s, ?_⟩
      by_contra hna
      have h0 : Measure.dirac a A = 0 := by
        rw [Measure.dirac_apply a A, Set.indicator_of_notMem hna]
      rw [h0, mul_zero] at ha
      exact lt_irrefl 0 ha
    · have ha0 : c * Measure.dirac a A = 0 := le_antisymm ha bot_le
      rw [ha0, zero_add] at hpos
      obtain ⟨x, hxs, hxA⟩ := ih hpos
      exact ⟨x, Multiset.mem_cons_of_mem hxs, hxA⟩

/-- On a measurable space with measurable singletons, every $N$-scaled atomic measure is purely
atomic (`MeasureTheory.IsPurelyAtomic`). -/
theorem IsScaledAtomicMeasure.isPurelyAtomic [MeasurableSingletonClass X] {N : ℝ}
    {η : Measure X} (h : IsScaledAtomicMeasure N η) : IsPurelyAtomic η := by
  rcases h with ⟨hN, s, rfl⟩
  refine isPurelyAtomic_iff.mpr fun A _ hpos ↦ ?_
  obtain ⟨x, hxs, hxA⟩ := exists_mem_of_sum_smul_dirac_pos (ENNReal.ofReal N⁻¹) s hpos
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hxs
  refine ⟨{x}, Set.singleton_subset_iff.mpr hxA,
    ⟨measurableSet_singleton x, ?_, fun B hBx _ ↦ ?_⟩⟩
  · have hc_pos : 0 < ENNReal.ofReal N⁻¹ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hN)
    simp only [Multiset.map_cons, Multiset.sum_cons, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one]
    exact lt_of_lt_of_le hc_pos le_self_add
  · rcases Set.subset_singleton_iff_eq.mp hBx with rfl | rfl
    · exact Or.inl measure_empty
    · exact Or.inr rfl

private lemma totalMass_sum_smul_dirac {N : ℝ} (hN : 0 < N) (s : Multiset X) :
    ((s.map fun x ↦ ENNReal.ofReal N⁻¹ • Measure.dirac x).sum).real Set.univ =
      (s.card : ℝ) / N := by
  induction s using Multiset.induction_on with
  | empty =>
    simp
  | cons a s ih =>
    have hc : ENNReal.ofReal N⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdir : IsFiniteMeasure (ENNReal.ofReal N⁻¹ • Measure.dirac a) := by
      refine ⟨?_⟩
      simp [lt_top_iff_ne_top.mpr hc]
    have hrest : IsFiniteMeasure (s.map fun x ↦ ENNReal.ofReal N⁻¹ • Measure.dirac x).sum :=
      isFiniteMeasure_sum_smul_dirac (ENNReal.ofReal N⁻¹) hc s
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _), ih]
    have ha : (ENNReal.ofReal N⁻¹ • Measure.dirac a).real Set.univ = N⁻¹ := by
      simp [measureReal_def, ENNReal.toReal_ofReal (inv_nonneg.mpr hN.le)]
    rw [ha, div_eq_mul_inv]
    ring

/-- Exact total mass of an $N$-scaled atomic measure in terms of the multiset cardinality:
$\eta(X) = |s| / N$. -/
theorem IsScaledAtomicMeasure.totalMass_eq {N : ℝ} {η : Measure X} {s : Multiset X}
    (hN : 0 < N) (hη : η = (s.map fun x ↦ ENNReal.ofReal N⁻¹ • Measure.dirac x).sum) :
    η.real Set.univ = (s.card : ℝ) / N := by
  subst hη
  exact totalMass_sum_smul_dirac hN s

/-- Existential total-mass formula for `MeasureTheory.IsScaledAtomicMeasure`: there exists a
witnessing multiset $s$ with $\eta(X) = |s| / N$. -/
theorem IsScaledAtomicMeasure.exists_totalMass_eq {N : ℝ} {η : Measure X}
    (h : IsScaledAtomicMeasure N η) :
    ∃ s : Multiset X, η = (s.map fun x ↦ ENNReal.ofReal N⁻¹ • Measure.dirac x).sum ∧
      η.real Set.univ = (s.card : ℝ) / N := by
  rcases h with ⟨hN, s, hs⟩
  exact ⟨s, hs, IsScaledAtomicMeasure.totalMass_eq hN hs⟩

private lemma integrable_dirac_of_singleton [MeasurableSingletonClass X]
    (a : X) (f : X → ℝ) : Integrable f (Measure.dirac a) :=
  (integrable_const (f a)).congr (ae_eq_dirac f).symm

private lemma integrable_sum_smul_dirac [MeasurableSingletonClass X]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (s : Multiset X) (f : X → ℝ) :
    Integrable f (s.map fun x ↦ c • Measure.dirac x).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ((integrable_dirac_of_singleton a f).smul_measure hc).add_measure ih

private lemma integral_sum_smul_dirac [MeasurableSingletonClass X]
    {N : ℝ} (hN : 0 < N) (s : Multiset X) (f : X → ℝ) :
    ∫ x, f x ∂(s.map fun x ↦ ENNReal.ofReal N⁻¹ • Measure.dirac x).sum =
      N⁻¹ * (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp
  | cons a s ih =>
    have hc : ENNReal.ofReal N⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
    have ha_int : Integrable f (ENNReal.ofReal N⁻¹ • Measure.dirac a) :=
      (integrable_dirac_of_singleton a f).smul_measure hc
    have hs_int : Integrable f (s.map fun x ↦ ENNReal.ofReal N⁻¹ • Measure.dirac x).sum :=
      integrable_sum_smul_dirac (ENNReal.ofReal N⁻¹) hc s f
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [integral_add_measure ha_int hs_int, integral_smul_measure, integral_dirac, ih]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hN.le)]
    ring

/-- Exact integration-by-summation identity for an $N$-scaled atomic measure on a space with
measurable singletons: $\int f \, d\eta = N^{-1} \sum_{x \in s} f(x)$. -/
theorem IsScaledAtomicMeasure.integral_eq_sum [MeasurableSingletonClass X]
    {N : ℝ} {η : Measure X} {s : Multiset X} (hN : 0 < N)
    (hη : η = (s.map fun x ↦ ENNReal.ofReal N⁻¹ • Measure.dirac x).sum) (f : X → ℝ) :
    ∫ x, f x ∂η = N⁻¹ * (s.map f).sum := by
  subst hη
  exact integral_sum_smul_dirac hN s f

/-- Existential integration-by-summation identity for `MeasureTheory.IsScaledAtomicMeasure`. -/
theorem IsScaledAtomicMeasure.exists_integral_eq_sum [MeasurableSingletonClass X]
    {N : ℝ} {η : Measure X} (h : IsScaledAtomicMeasure N η) (f : X → ℝ) :
    ∃ s : Multiset X, η = (s.map fun x ↦ ENNReal.ofReal N⁻¹ • Measure.dirac x).sum ∧
      ∫ x, f x ∂η = N⁻¹ * (s.map f).sum := by
  rcases h with ⟨hN, s, hs⟩
  exact ⟨s, hs, IsScaledAtomicMeasure.integral_eq_sum hN hs f⟩

/-- Sum of two $N$-scaled atomic measures is $N$-scaled atomic. -/
theorem IsScaledAtomicMeasure.add {N : ℝ} {η₁ η₂ : Measure X}
    (h₁ : IsScaledAtomicMeasure N η₁) (h₂ : IsScaledAtomicMeasure N η₂) :
    IsScaledAtomicMeasure N (η₁ + η₂) := by
  rcases h₁ with ⟨hN, s₁, rfl⟩
  rcases h₂ with ⟨_, s₂, rfl⟩
  exact ⟨hN, s₁ + s₂, by simp [Multiset.map_add, Multiset.sum_add]⟩

/-- Positive witness: a single Dirac mass scaled by $N^{-1}$ is $N$-scaled atomic for any $N > 0$.
-/
theorem isScaledAtomicMeasure_inv_smul_dirac {N : ℝ} (hN : 0 < N) (x : X) :
    IsScaledAtomicMeasure N (ENNReal.ofReal N⁻¹ • Measure.dirac x) :=
  ⟨hN, {x}, by simp⟩

/-- Negative witness: Lebesgue measure on $\mathbb{R}$ is not $1$-scaled atomic. -/
theorem not_isScaledAtomicMeasure_volume_real :
    ¬ IsScaledAtomicMeasure 1 (volume : Measure ℝ) := fun h ↦
  not_isPurelyAtomic_volume_real h.isPurelyAtomic

/-- Sharp finite-measure negative witness: the restriction of Lebesgue measure to $[0, 1]$ is a
probability measure that is not $N$-scaled atomic for any $N \in \mathbb{R}$. -/
theorem not_isScaledAtomicMeasure_volume_Icc (N : ℝ) :
    ¬ IsScaledAtomicMeasure N ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
  intro h
  have : IsPurelyAtomic ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := h.isPurelyAtomic
  have : IsAtomless ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
    IsAtomless.restrict measurableSet_Icc
  have hzero : (volume : Measure ℝ).restrict (Set.Icc 0 1) = 0 :=
    eq_zero_of_isAtomless_of_isPurelyAtomic
  have h1 : ((volume : Measure ℝ).restrict (Set.Icc 0 1)) (Set.Icc 0 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
    norm_num
  rw [hzero, FunLike.coe_zero, Pi.zero_apply] at h1
  exact zero_ne_one h1

end ScaledAtomicMeasure

end MeasureTheory
