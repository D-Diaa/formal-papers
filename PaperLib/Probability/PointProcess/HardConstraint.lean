module

public import PaperLib.Geometry.Convex.StarKernel
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators

/-!
# Parametric Hard-Constraint Point Processes in Euclidean Space

Develops the measure-theoretic foundations for multi-type hard-constraint continuum point
processes on `EuclideanSpace ℝ (Fin d)` parameterized by an exclusion-radius matrix
`R : Matrix (Fin q) (Fin q) ℝ` and activity vector `lam : Fin q → ℝ`, together with their
finite-volume Gibbs probability measures, classical hard-sphere and Widom--Rowlinson
specializations, volume-exclusion matrices, discrete hard-core graph representations,
measurable space allocations and partitionings, intermediate continuous discretizations, and
canonical cubic box grids.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Hard-constraint point processes**: `hcValidIndicator`, `hcPointWeight`, `hcPointTerm`,
  `hcPointPartition`, `hcPointGibbsDensity`, `integrableOn_hcPointWeight`,
  `hcPointTerm_le_exp_term`, `summable_hcPointTerm`, `one_le_hcPointPartition`,
  `hcPointPartition_pos`, `hcPointPartition_le_exp`.
- **Labeled configuration Gibbs measure**: `LabeledConfig`, `labeledConfigRefMeasure`,
  `lintegral_labeledConfigRefMeasure`, `hcPointGibbsMeasure`,
  `isProbabilityMeasure_hcPointGibbsMeasure`, `probTvDist_withDensity_ofReal_le`.
- **Specializations and exclusion matrices**: `hardSphereInteraction`, `hardSpherePartition`,
  `hardSphereGibbsMeasure`, `widomRowlinsonInteraction`, `widomRowlinsonPartition`,
  `widomRowlinsonGibbsMeasure`, `volumeExclusionMatrix`, `matrixL1Norm`.
- **Discrete hard-core representation**: `hcRepGraph`, `hcRepGraph_adj_iff`,
  `hcRepGraph_adj_iff_of_isSymm`, `hcRepWeight`.
- **Allocations, partitionings, intermediate discretization, and canonical grid**:
  `IsAllocation`, `IsPartitioning`, `allocatedPartition`, `hcValidContinuous`,
  `hcWeightContinuous`, `hcTermContinuous`, `hcPartitionContinuous`,
  `hcGibbsContinuousDensity`, `hcGibbsContinuousMeasure`,
  `isProbabilityMeasure_hcGibbsContinuousMeasure`, `halfOpenBox`, `volume_real_halfOpenBox`,
  `isStarConvex_halfOpenBox`, `IsFeasibleResolution`, `canonicalPointSet`,
  `card_canonicalPointSet`, `canonicalAllocation`, `isAllocation_canonicalAllocation`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Parametric Hard-Constraint Point Processes on `EuclideanSpace ℝ (Fin d)` -/

section PointProcess

/-- Pairwise hard-constraint validity indicator for `k` points `x` with types `τ` under
exclusion-radius matrix `R`: `1` if `R (τ i) (τ j) ≤ dist (x i) (x j)` for all `i < j`,
and `0` otherwise. -/
noncomputable def hcValidIndicator {d q k : ℕ} (R : Matrix (Fin q) (Fin q) ℝ)
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  @ite ℝ (∀ i j : Fin k, i < j → R (τ i) (τ j) ≤ dist (x i) (x j))
    (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `hcValidIndicator`. -/
theorem hcValidIndicator_def {d q k : ℕ} (R : Matrix (Fin q) (Fin q) ℝ)
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    hcValidIndicator R τ x =
      @ite ℝ (∀ i j : Fin k, i < j → R (τ i) (τ j) ≤ dist (x i) (x j))
        (Classical.propDecidable _) 1 0 := (rfl)

/-- An empty configuration (`k = 0`) trivially satisfies all pairwise hard constraints. -/
@[simp, grind =]
theorem hcValidIndicator_zero {d q : ℕ} (R : Matrix (Fin q) (Fin q) ℝ)
    (τ : Fin 0 → Fin q) (x : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    hcValidIndicator R τ x = 1 := by
  rw [hcValidIndicator_def]
  split_ifs with h
  · rfl
  · exact False.elim (h fun i ↦ Fin.elim0 i)

/-- The validity indicator is nonnegative. -/
theorem hcValidIndicator_nonneg {d q k : ℕ} (R : Matrix (Fin q) (Fin q) ℝ)
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    0 ≤ hcValidIndicator R τ x := by
  rw [hcValidIndicator_def]; split_ifs <;> norm_num

/-- The validity indicator is at most `1`. -/
theorem hcValidIndicator_le_one {d q k : ℕ} (R : Matrix (Fin q) (Fin q) ℝ)
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    hcValidIndicator R τ x ≤ 1 := by
  rw [hcValidIndicator_def]; split_ifs <;> norm_num

/-- Product factorization of the hard-constraint validity indicator over ordered pairs `i < j`. -/
theorem hcValidIndicator_eq_prod {d q k : ℕ} (R : Matrix (Fin q) (Fin q) ℝ)
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    hcValidIndicator R τ x =
      ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (i < ·),
        @ite ℝ (R (τ i) (τ j) ≤ dist (x i) (x j)) (Classical.propDecidable _) 1 0 := by
  rw [hcValidIndicator_def]
  split_ifs with h
  · symm
    refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' (h i j hj))
  · push Not at h
    rcases h with ⟨i, j, hij, hlt⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩) ?_
    exact ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le_of_gt hlt) hle)

/-- The hard-constraint validity indicator is measurable in the point positions. -/
theorem measurable_hcValidIndicator {d q k : ℕ} (R : Matrix (Fin q) (Fin q) ℝ)
    (τ : Fin k → Fin q) : Measurable (hcValidIndicator (d := d) R τ) := by
  classical
  have hEq : hcValidIndicator (d := d) R τ =
      Set.indicator {x : Fin k → EuclideanSpace ℝ (Fin d) |
        ∀ i j : Fin k, i < j → R (τ i) (τ j) ≤ dist (x i) (x j)} (fun _ ↦ (1 : ℝ)) := by
    ext x; rw [hcValidIndicator_def, Set.indicator]; simp only [Set.mem_ofPred_eq]
  rw [hEq]
  refine measurable_const.indicator ?_
  have hSet :
      {x : Fin k → EuclideanSpace ℝ (Fin d) |
        ∀ i j : Fin k, i < j → R (τ i) (τ j) ≤ dist (x i) (x j)} =
      ⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i < j),
        {x : Fin k → EuclideanSpace ℝ (Fin d) | R (τ i) (τ j) ≤ dist (x i) (x j)} := by
    ext x; simp
  rw [hSet]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ ?_
  have hC : Continuous (fun x : Fin k → EuclideanSpace ℝ (Fin d) ↦ dist (x i) (x j)) :=
    (continuous_apply i).dist (continuous_apply j)
  exact (isClosed_le continuous_const hC).measurableSet

/-- Grand-canonical unnormalized configuration weight
`((k!)⁻¹) * (∏ i, lam (τ i)) * hcValidIndicator R τ x`. -/
noncomputable def hcPointWeight {d q k : ℕ} (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((k.factorial : ℝ)⁻¹) * (∏ i : Fin k, lam (τ i)) * hcValidIndicator R τ x

/-- Definitional unfolding of `hcPointWeight`. -/
theorem hcPointWeight_def {d q k : ℕ} (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    hcPointWeight R lam τ x =
      ((k.factorial : ℝ)⁻¹) * (∏ i : Fin k, lam (τ i)) * hcValidIndicator R τ x := (rfl)

/-- The empty configuration (`k = 0`) has weight `1`. -/
@[simp, grind =]
theorem hcPointWeight_zero {d q : ℕ} (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (τ : Fin 0 → Fin q) (x : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    hcPointWeight R lam τ x = 1 := by simp [hcPointWeight_def]

/-- Nonnegativity of `hcPointWeight` when all type activities are nonnegative. -/
theorem hcPointWeight_nonneg {d q k : ℕ} (R : Matrix (Fin q) (Fin q) ℝ) {lam : Fin q → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    0 ≤ hcPointWeight R lam τ x := by
  rw [hcPointWeight_def]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun i _ ↦ hlam (τ i))) (hcValidIndicator_nonneg R τ x)

/-- Upper bound on `hcPointWeight` obtained by dropping the hard constraint. -/
theorem hcPointWeight_le_noConstraint {d q k : ℕ} (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) (τ : Fin k → Fin q)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    hcPointWeight R lam τ x ≤ ((k.factorial : ℝ)⁻¹) * (∏ i : Fin k, lam (τ i)) := by
  rw [hcPointWeight_def]
  have hfac : 0 ≤ ((k.factorial : ℝ)⁻¹) * (∏ i : Fin k, lam (τ i)) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.prod_nonneg fun i _ ↦ hlam (τ i))
  simpa using mul_le_mul_of_nonneg_left (hcValidIndicator_le_one R τ x) hfac

/-- The configuration weight is measurable in the point positions. -/
theorem measurable_hcPointWeight {d q k : ℕ} (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (τ : Fin k → Fin q) : Measurable (hcPointWeight (d := d) R lam τ) := by
  have hEq : hcPointWeight (d := d) R lam τ =
      fun x ↦ (((k.factorial : ℝ)⁻¹) * (∏ i : Fin k, lam (τ i))) * hcValidIndicator R τ x := by
    ext x; exact hcPointWeight_def R lam τ x
  rw [hEq]; exact measurable_const.mul (measurable_hcValidIndicator R τ)

/-- The `k`-particle contribution to the grand-canonical partition function on region `V`. -/
noncomputable def hcPointTerm {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ) (k : ℕ) : ℝ :=
  ∑ τ : Fin k → Fin q,
    ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ V), hcPointWeight R lam τ x
      ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))

/-- Definitional unfolding of `hcPointTerm`. -/
theorem hcPointTerm_def {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ) (k : ℕ) :
    hcPointTerm V R lam k =
      ∑ τ : Fin k → Fin q,
        ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ V), hcPointWeight R lam τ x
          ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) := (rfl)

/-- The `0`-particle partition function term equals `1`. -/
@[simp, grind =]
theorem hcPointTerm_zero {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ) :
    hcPointTerm V R lam 0 = 1 := by
  rw [hcPointTerm_def]
  have hPi : Set.pi Set.univ (fun _ : Fin 0 ↦ V) = Set.univ := by ext x; simp
  simp only [hPi, hcPointWeight_zero, integral_const, smul_eq_mul, mul_one]
  rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin q)]
  · simp [Measure.real]
  · intro τ _ hne; exact False.elim (hne (Subsingleton.elim _ _))
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Each `k`-particle partition function term is nonnegative for nonnegative activities. -/
theorem hcPointTerm_nonneg {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) (k : ℕ) :
    0 ≤ hcPointTerm V R lam k := by
  rw [hcPointTerm_def]
  exact Finset.sum_nonneg fun τ _ ↦ integral_nonneg fun x ↦ hcPointWeight_nonneg R hlam τ x

private lemma pi_volume_pi_set_lt_top {d k : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hVb : Bornology.IsBounded V) :
    (Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Set.pi Set.univ (fun _ : Fin k ↦ V)) < ⊤ := by
  rw [Measure.pi_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ hVb.measure_lt_top

private lemma pi_volume_real_pi_set {d k : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))} :
    (Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).real
      (Set.pi Set.univ (fun _ : Fin k ↦ V)) = (volume.real V) ^ k := by
  simp only [Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]

/-- Integrability of `hcPointWeight R lam τ` on `V^k` for measurable bounded `V` and nonnegative
activities `lam`. -/
theorem integrableOn_hcPointWeight {d q k : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (_hV : MeasurableSet V) (hVb : Bornology.IsBounded V) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) (τ : Fin k → Fin q) :
    IntegrableOn (hcPointWeight R lam τ) (Set.pi Set.univ (fun _ : Fin k ↦ V))
      (Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have hfin := pi_volume_pi_set_lt_top (k := k) hVb
  refine Integrable.mono'
    (integrableOn_const (C := ((k.factorial : ℝ)⁻¹) * (∏ i, lam (τ i))) (hs := hfin.ne))
    (measurable_hcPointWeight R lam τ).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_of_nonneg (hcPointWeight_nonneg R hlam τ x)]
  exact hcPointWeight_le_noConstraint R hlam τ x

/-- Exponential-series upper bound on the `k`-particle partition function term. -/
theorem hcPointTerm_le_exp_term {d q : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) (k : ℕ) :
    hcPointTerm V R lam k ≤ ((∑ i, lam i) * volume.real V) ^ k / (k.factorial : ℝ) := by
  rw [hcPointTerm_def]
  set μk : Measure (Fin k → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))
  set Vk : Set (Fin k → EuclideanSpace ℝ (Fin d)) := Set.pi Set.univ (fun _ : Fin k ↦ V)
  have hfin : μk Vk < ⊤ := pi_volume_pi_set_lt_top hVb
  have hle : ∀ τ : Fin k → Fin q,
      ∫ x in Vk, hcPointWeight R lam τ x ∂μk ≤
        ((k.factorial : ℝ)⁻¹) * (∏ i : Fin k, lam (τ i)) * (volume.real V) ^ k := fun τ ↦ by
    have h1 := setIntegral_mono_on (integrableOn_hcPointWeight hV hVb R hlam τ)
      (integrableOn_const (C := ((k.factorial : ℝ)⁻¹) * (∏ i, lam (τ i))) (hs := hfin.ne))
      (MeasurableSet.univ_pi fun _ ↦ hV) (fun x _ ↦ hcPointWeight_le_noConstraint R hlam τ x)
    rw [setIntegral_const, smul_eq_mul, mul_comm (μk.real Vk), pi_volume_real_pi_set] at h1
    exact h1
  calc
    ∑ τ : Fin k → Fin q, ∫ x in Vk, hcPointWeight R lam τ x ∂μk
        ≤ ∑ τ : Fin k → Fin q,
            ((k.factorial : ℝ)⁻¹) * (∏ i : Fin k, lam (τ i)) * (volume.real V) ^ k :=
      Finset.sum_le_sum fun τ _ ↦ hle τ
    _ = ((k.factorial : ℝ)⁻¹) * (∑ τ : Fin k → Fin q, ∏ i : Fin k, lam (τ i)) *
          (volume.real V) ^ k := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ((k.factorial : ℝ)⁻¹) * (∑ j : Fin q, lam j) ^ k * (volume.real V) ^ k := by
      congr 2; simpa using (Fintype.prod_sum (fun (_ : Fin k) (j : Fin q) ↦ lam j)).symm
    _ = ((∑ i, lam i) * volume.real V) ^ k / (k.factorial : ℝ) := by
      rw [mul_pow, div_eq_inv_mul, mul_assoc]

/-- Summability of the grand-canonical partition function series on a measurable bounded region. -/
theorem summable_hcPointTerm {d q : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) : Summable (hcPointTerm V R lam) :=
  Summable.of_nonneg_of_le (fun k ↦ hcPointTerm_nonneg V R hlam k)
    (fun k ↦ hcPointTerm_le_exp_term hV hVb R hlam k)
    (Real.summable_pow_div_factorial ((∑ i, lam i) * volume.real V))

/-- Grand-canonical partition function `∑' k, hcPointTerm V R lam k`. -/
noncomputable def hcPointPartition {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ) : ℝ :=
  ∑' k : ℕ, hcPointTerm V R lam k

/-- Definitional unfolding of `hcPointPartition`. -/
theorem hcPointPartition_def {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ) :
    hcPointPartition V R lam = ∑' k : ℕ, hcPointTerm V R lam k := (rfl)

/-- The partition function is at least `1` (the empty configuration contribution). -/
theorem one_le_hcPointPartition {d q : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) : 1 ≤ hcPointPartition V R lam := by
  rw [hcPointPartition_def, ← hcPointTerm_zero V R lam]
  exact (summable_hcPointTerm hV hVb R hlam).le_tsum 0 fun k _ ↦ hcPointTerm_nonneg V R hlam k

/-- Positivity of the partition function on a measurable bounded region. -/
theorem hcPointPartition_pos {d q : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) : 0 < hcPointPartition V R lam :=
  lt_of_lt_of_le zero_lt_one (one_le_hcPointPartition hV hVb R hlam)

/-- Exponential upper bound `hcPointPartition V R lam ≤ Real.exp ((∑ i, lam i) * volume.real V)`. -/
theorem hcPointPartition_le_exp {d q : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    hcPointPartition V R lam ≤ Real.exp ((∑ i, lam i) * volume.real V) := by
  rw [hcPointPartition_def]
  have hExp : HasSum (fun k : ℕ ↦ ((∑ i, lam i) * volume.real V) ^ k / (k.factorial : ℝ))
      (Real.exp ((∑ i, lam i) * volume.real V)) := by
    simpa [Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp ((∑ i, lam i) * volume.real V)
  exact ((summable_hcPointTerm hV hVb R hlam).tsum_le_tsum
    (fun k ↦ hcPointTerm_le_exp_term hV hVb R hlam k) hExp.summable).trans_eq hExp.tsum_eq

/-- Normalized Gibbs probability density of a labeled `k`-point configuration `(x, τ)` in `V`. -/
noncomputable def hcPointGibbsDensity {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ) {k : ℕ}
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  hcPointWeight R lam τ x / hcPointPartition V R lam

/-- Definitional unfolding of `hcPointGibbsDensity`. -/
theorem hcPointGibbsDensity_def {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ) {k : ℕ}
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    hcPointGibbsDensity V R lam τ x = hcPointWeight R lam τ x / hcPointPartition V R lam := (rfl)

/-- Nonnegativity of `hcPointGibbsDensity`. -/
theorem hcPointGibbsDensity_nonneg {d q : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) {k : ℕ}
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    0 ≤ hcPointGibbsDensity V R lam τ x :=
  div_nonneg (hcPointWeight_nonneg R hlam τ x) (hcPointPartition_pos hV hVb R hlam).le

/-- Measurability of `hcPointGibbsDensity` in the point positions. -/
theorem measurable_hcPointGibbsDensity {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ) {k : ℕ} (τ : Fin k → Fin q) :
    Measurable (hcPointGibbsDensity V R lam τ) :=
  (measurable_hcPointWeight R lam τ).div_const _

end PointProcess

/-! ### 2. Genuine Gibbs Probability Measure on Labeled Configurations -/

section GibbsMeasure

/-- The measurable space of finite ordered labeled configurations in `EuclideanSpace ℝ (Fin d)`
with types in `Fin q`. -/
abbrev LabeledConfig (d q : ℕ) : Type :=
  Σ k : ℕ, (Fin k → EuclideanSpace ℝ (Fin d)) × (Fin k → Fin q)

private lemma measurable_sigma_mk_cfg {d q : ℕ} (k : ℕ) :
    Measurable (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × (Fin k → Fin q) ↦
      (⟨k, p⟩ : LabeledConfig d q)) :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs k

private lemma measurable_of_sigma_cfg {d q : ℕ} {β : Type*} [MeasurableSpace β]
    {f : LabeledConfig d q → β}
    (hf : ∀ k, Measurable (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × (Fin k → Fin q) ↦
      f ⟨k, p⟩)) : Measurable f :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun k ↦ hf k hs

/-- Reference measure on `LabeledConfig d q` restricted to a spatial region `V`. -/
noncomputable def labeledConfigRefMeasure {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (LabeledConfig d q) :=
  Measure.sum fun k : ℕ ↦
    ((Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict V).prod
      Measure.count).map (Sigma.mk k)

/-- Definitional unfolding of `labeledConfigRefMeasure`. -/
theorem labeledConfigRefMeasure_def {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d))) :
    labeledConfigRefMeasure (q := q) V =
      Measure.sum fun k : ℕ ↦
        ((Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict V).prod
          Measure.count).map (Sigma.mk k) := (rfl)

private lemma measure_pi_restrict_eq_restrict_pi {d k : ℕ} (V : Set (EuclideanSpace ℝ (Fin d))) :
    Measure.pi (fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict V) =
      (Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
        (Set.pi Set.univ (fun _ : Fin k ↦ V)) := by
  refine Measure.pi_eq (μ := fun _ : Fin k ↦
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict V) fun s hs ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs),
    show Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin k ↦ V) = Set.univ.pi (fun i ↦ s i ∩ V) by
      ext x; simp [forall_and],
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (hs i)).symm

/-- Evaluation of the Lebesgue integral against `labeledConfigRefMeasure V` as a series over
particle counts `k` and finite sums over type assignments `τ : Fin k → Fin q`. -/
theorem lintegral_labeledConfigRefMeasure {d q : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    {f : LabeledConfig d q → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ cfg, f cfg ∂(labeledConfigRefMeasure V) =
      ∑' k : ℕ, ∑ τ : Fin k → Fin q,
        ∫⁻ x in Set.pi Set.univ (fun _ : Fin k ↦ V), f ⟨k, x, τ⟩
          ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rw [labeledConfigRefMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_map hf (measurable_sigma_mk_cfg k)]
  have hf_k : Measurable (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × (Fin k → Fin q) ↦
      f ⟨k, p⟩) := hf.comp (measurable_sigma_mk_cfg k)
  rw [lintegral_prod_symm _ hf_k.aemeasurable, lintegral_count, tsum_fintype]
  exact Finset.sum_congr rfl fun τ _ ↦ by rw [measure_pi_restrict_eq_restrict_pi V]

/-- Grand-canonical Gibbs measure of the hard-constraint point process on `LabeledConfig d q`. -/
noncomputable def hcPointGibbsMeasure {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ) : Measure (LabeledConfig d q) :=
  (labeledConfigRefMeasure V).withDensity
    (fun cfg ↦ ENNReal.ofReal (hcPointGibbsDensity V R lam cfg.2.2 cfg.2.1))

/-- Definitional unfolding of `hcPointGibbsMeasure`. -/
theorem hcPointGibbsMeasure_def {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ) :
    hcPointGibbsMeasure V R lam =
      (labeledConfigRefMeasure V).withDensity
        (fun cfg ↦ ENNReal.ofReal (hcPointGibbsDensity V R lam cfg.2.2 cfg.2.1)) := (rfl)

/-- On a measurable bounded region `V` with nonnegative activities `lam`, `hcPointGibbsMeasure`
is a genuine probability measure on `LabeledConfig d q`. -/
theorem isProbabilityMeasure_hcPointGibbsMeasure {d q : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    IsProbabilityMeasure (hcPointGibbsMeasure V R lam) := by
  constructor
  rw [hcPointGibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hmeas : Measurable (fun cfg : LabeledConfig d q ↦
      ENNReal.ofReal (hcPointGibbsDensity V R lam cfg.2.2 cfg.2.1)) :=
    ENNReal.measurable_ofReal.comp (measurable_of_sigma_cfg fun k ↦
      measurable_from_prod_countable_left fun τ ↦ measurable_hcPointGibbsDensity V R lam τ)
  rw [lintegral_labeledConfigRefMeasure hmeas]
  have hZpos := hcPointPartition_pos hV hVb R hlam
  have hTerm : ∀ k : ℕ,
      (∑ τ : Fin k → Fin q,
        ∫⁻ x in Set.pi Set.univ (fun _ : Fin k ↦ V),
          ENNReal.ofReal (hcPointGibbsDensity V R lam τ x)
          ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))) =
      ENNReal.ofReal (hcPointTerm V R lam k / hcPointPartition V R lam) := fun k ↦ by
    have hEach : ∀ τ : Fin k → Fin q,
        (∫⁻ x in Set.pi Set.univ (fun _ : Fin k ↦ V),
          ENNReal.ofReal (hcPointGibbsDensity V R lam τ x)
          ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))) =
        ENNReal.ofReal
          ((∫ x in Set.pi Set.univ (fun _ : Fin k ↦ V), hcPointWeight R lam τ x
            ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))) /
            hcPointPartition V R lam) := fun τ ↦ by
      have hFun : hcPointGibbsDensity V R lam τ =
          fun x ↦ hcPointWeight R lam τ x / hcPointPartition V R lam := by
        ext x; exact hcPointGibbsDensity_def V R lam τ x
      have hint : IntegrableOn (hcPointGibbsDensity V R lam τ)
          (Set.pi Set.univ (fun _ : Fin k ↦ V))
          (Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
        rw [hFun]
        exact (integrableOn_hcPointWeight hV hVb R hlam τ).div_const (hcPointPartition V R lam)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun x ↦ hcPointGibbsDensity_nonneg hV hVb R hlam τ x)]
      congr 1; rw [hFun]; exact integral_div _ _
    simp_rw [hEach]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦
      div_nonneg (integral_nonneg fun x ↦ hcPointWeight_nonneg R hlam τ x) hZpos.le),
      ← Finset.sum_div, hcPointTerm_def]
  simp_rw [hTerm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ div_nonneg (hcPointTerm_nonneg V R hlam k) hZpos.le)
    ((summable_hcPointTerm hV hVb R hlam).div_const _),
    tsum_div_const, ← hcPointPartition_def, div_self hZpos.ne', ENNReal.ofReal_one]

/-- Scheffé-type upper bound on the normalized total-variation distance `probTvDist` between two
probability measures defined by nonnegative real densities with respect to a common measure `m`. -/
theorem probTvDist_withDensity_ofReal_le {E : Type*} [MeasurableSpace E] (m : Measure E)
    {f g : E → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    [IsProbabilityMeasure (m.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (m.withDensity fun x ↦ ENNReal.ofReal (g x))]
    (hfin : (∫⁻ x, ENNReal.ofReal |f x - g x| ∂m) ≠ ∞) :
    probTvDist (m.withDensity fun x ↦ ENNReal.ofReal (f x))
        (m.withDensity fun x ↦ ENNReal.ofReal (g x)) ≤
      (1 / 2 : ℝ) * (∫⁻ x, ENNReal.ofReal |f x - g x| ∂m).toReal := by
  set μ := m.withDensity fun x ↦ ENNReal.ofReal (f x)
  set ν := m.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hDiff : ∀ S : Set E, MeasurableSet S →
      |μ.real S - ν.real S| ≤ (∫⁻ x in S, ENNReal.ofReal |f x - g x| ∂m).toReal := fun S hS ↦ by
    have hSfin : (∫⁻ x in S, ENNReal.ofReal |f x - g x| ∂m) ≠ ∞ :=
      ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral S _)
    have hle1 : μ S ≤ ν S + ∫⁻ x in S, ENNReal.ofReal |f x - g x| ∂m := by
      rw [withDensity_apply _ hS, withDensity_apply _ hS,
        ← lintegral_add_left (f := fun x ↦ ENNReal.ofReal (g x))
          (ENNReal.measurable_ofReal.comp hg_meas)]
      refine lintegral_mono fun x ↦ ?_
      rw [← ENNReal.ofReal_add (hg x) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f x - g x)])
    have hle2 : ν S ≤ μ S + ∫⁻ x in S, ENNReal.ofReal |f x - g x| ∂m := by
      rw [withDensity_apply _ hS, withDensity_apply _ hS,
        ← lintegral_add_left (f := fun x ↦ ENNReal.ofReal (f x))
          (ENNReal.measurable_ofReal.comp hf_meas)]
      refine lintegral_mono fun x ↦ ?_
      rw [← ENNReal.ofReal_add (hf x) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (f x - g x)])
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν S, hSfin⟩) hle1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ S, hSfin⟩) hle2
    rw [ENNReal.toReal_add (measure_ne_top ν S) hSfin] at h1
    rw [ENNReal.toReal_add (measure_ne_top μ S) hSfin] at h2
    exact abs_le.mpr ⟨by simp only [Measure.real]; linarith, by simp only [Measure.real]; linarith⟩
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    have h1 := hDiff B hB
    have h2 := hDiff Bᶜ hB.compl
    have hComp : μ.real Bᶜ - ν.real Bᶜ = -(μ.real B - ν.real B) := by
      rw [probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hB]; ring
    rw [hComp, abs_neg] at h2
    have hBfin := ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral B _)
    have hBcfin := ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral Bᶜ _)
    have hSum : (∫⁻ x in B, ENNReal.ofReal |f x - g x| ∂m).toReal +
        (∫⁻ x in Bᶜ, ENNReal.ofReal |f x - g x| ∂m).toReal =
        (∫⁻ x, ENNReal.ofReal |f x - g x| ∂m).toReal := by
      rw [← ENNReal.toReal_add hBfin hBcfin, lintegral_add_compl _ hB]
    linarith
  · simp [hB]

end GibbsMeasure

/-! ### 3. Specializations and Volume Exclusion Matrix -/

section Specializations

/-- The `1 × 1` hard-sphere exclusion-radius matrix with sphere radius `r` (diameter `2 * r`). -/
def hardSphereInteraction (r : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 2 * r
/-- Definitional unfolding of `hardSphereInteraction`. -/
theorem hardSphereInteraction_def (r : ℝ) : hardSphereInteraction r = fun _ _ ↦ 2 * r := (rfl)
/-- Entrywise evaluation of `hardSphereInteraction`. -/
@[simp, grind =]
theorem hardSphereInteraction_apply (r : ℝ) (i j : Fin 1) :
    hardSphereInteraction r i j = 2 * r := (rfl)
/-- The hard-sphere interaction matrix is symmetric. -/
theorem isSymm_hardSphereInteraction (r : ℝ) : (hardSphereInteraction r).IsSymm := by
  ext i j; simp

/-- Partition function of the hard-sphere point process of radius `r` and activity `lam` on `V`. -/
noncomputable def hardSpherePartition {d : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (r lam : ℝ) : ℝ := hcPointPartition V (hardSphereInteraction r) (fun _ ↦ lam)
/-- Definitional unfolding of `hardSpherePartition`. -/
theorem hardSpherePartition_def {d : ℕ} (V : Set (EuclideanSpace ℝ (Fin d))) (r lam : ℝ) :
    hardSpherePartition V r lam = hcPointPartition V (hardSphereInteraction r) (fun _ ↦ lam) :=
  (rfl)

/-- Gibbs probability measure of the hard-sphere point process of radius `r` and activity `lam`. -/
noncomputable def hardSphereGibbsMeasure {d : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (r lam : ℝ) : Measure (LabeledConfig d 1) :=
  hcPointGibbsMeasure V (hardSphereInteraction r) (fun _ ↦ lam)
/-- Definitional unfolding of `hardSphereGibbsMeasure`. -/
theorem hardSphereGibbsMeasure_def {d : ℕ} (V : Set (EuclideanSpace ℝ (Fin d))) (r lam : ℝ) :
    hardSphereGibbsMeasure V r lam =
      hcPointGibbsMeasure V (hardSphereInteraction r) (fun _ ↦ lam) := (rfl)
/-- The hard-sphere Gibbs measure is a probability measure on measurable bounded `V`. -/
theorem isProbabilityMeasure_hardSphereGibbsMeasure {d : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : MeasurableSet V) (hVb : Bornology.IsBounded V)
    (r : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) : IsProbabilityMeasure (hardSphereGibbsMeasure V r lam) :=
  hardSphereGibbsMeasure_def V r lam ▸
    isProbabilityMeasure_hcPointGibbsMeasure hV hVb _ (fun _ ↦ hlam)

/-- The `q`-type Widom--Rowlinson exclusion-radius matrix with species radii `r : Fin q → ℝ`. -/
def widomRowlinsonInteraction {q : ℕ} (r : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j ↦ if i = j then 0 else r i + r j
/-- Definitional unfolding of `widomRowlinsonInteraction`. -/
theorem widomRowlinsonInteraction_def {q : ℕ} (r : Fin q → ℝ) :
    widomRowlinsonInteraction r = fun i j ↦ if i = j then 0 else r i + r j := (rfl)
/-- Entrywise evaluation of `widomRowlinsonInteraction`. -/
@[simp, grind =]
theorem widomRowlinsonInteraction_apply {q : ℕ} (r : Fin q → ℝ) (i j : Fin q) :
    widomRowlinsonInteraction r i j = if i = j then 0 else r i + r j := (rfl)
/-- The Widom--Rowlinson interaction matrix is symmetric. -/
theorem isSymm_widomRowlinsonInteraction {q : ℕ} (r : Fin q → ℝ) :
    (widomRowlinsonInteraction r).IsSymm := by
  ext i j; by_cases h : i = j <;> simp [h, eq_comm, add_comm]

/-- Partition function of the `q`-type Widom--Rowlinson process on `V`. -/
noncomputable def widomRowlinsonPartition {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (r lam : Fin q → ℝ) : ℝ := hcPointPartition V (widomRowlinsonInteraction r) lam
/-- Definitional unfolding of `widomRowlinsonPartition`. -/
theorem widomRowlinsonPartition_def {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (r lam : Fin q → ℝ) :
    widomRowlinsonPartition V r lam = hcPointPartition V (widomRowlinsonInteraction r) lam := (rfl)

/-- Gibbs probability measure of the `q`-type Widom--Rowlinson process on `V`. -/
noncomputable def widomRowlinsonGibbsMeasure {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (r lam : Fin q → ℝ) : Measure (LabeledConfig d q) :=
  hcPointGibbsMeasure V (widomRowlinsonInteraction r) lam
/-- Definitional unfolding of `widomRowlinsonGibbsMeasure`. -/
theorem widomRowlinsonGibbsMeasure_def {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (r lam : Fin q → ℝ) :
    widomRowlinsonGibbsMeasure V r lam =
      hcPointGibbsMeasure V (widomRowlinsonInteraction r) lam := (rfl)
/-- The Widom--Rowlinson Gibbs measure is a probability measure on measurable bounded `V`. -/
theorem isProbabilityMeasure_widomRowlinsonGibbsMeasure {d q : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : MeasurableSet V) (hVb : Bornology.IsBounded V)
    (r : Fin q → ℝ) {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    IsProbabilityMeasure (widomRowlinsonGibbsMeasure V r lam) :=
  widomRowlinsonGibbsMeasure_def V r lam ▸ isProbabilityMeasure_hcPointGibbsMeasure hV hVb _ hlam

/-- The `q × q` volume-exclusion matrix whose `(i, j)` entry is the `d`-dimensional Lebesgue
volume of the open Euclidean ball of radius `R i j`. -/
noncomputable def volumeExclusionMatrix (d : ℕ) {q : ℕ} (R : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  fun i j ↦ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R i j))
/-- Definitional unfolding of `volumeExclusionMatrix`. -/
theorem volumeExclusionMatrix_def (d : ℕ) {q : ℕ} (R : Matrix (Fin q) (Fin q) ℝ) :
    volumeExclusionMatrix d R =
      fun i j ↦ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R i j)) := (rfl)
/-- Entrywise evaluation of `volumeExclusionMatrix`. -/
@[simp, grind =]
theorem volumeExclusionMatrix_apply (d : ℕ) {q : ℕ} (R : Matrix (Fin q) (Fin q) ℝ) (i j : Fin q) :
    volumeExclusionMatrix d R i j =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R i j)) := (rfl)
/-- Every entry of the volume-exclusion matrix is nonnegative. -/
theorem volumeExclusionMatrix_nonneg (d : ℕ) {q : ℕ} (R : Matrix (Fin q) (Fin q) ℝ)
    (i j : Fin q) : 0 ≤ volumeExclusionMatrix d R i j := measureReal_nonneg
/-- The volume-exclusion matrix inherits symmetry from `R`. -/
theorem isSymm_volumeExclusionMatrix (d : ℕ) {q : ℕ} {R : Matrix (Fin q) (Fin q) ℝ}
    (hR : R.IsSymm) : (volumeExclusionMatrix d R).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, volumeExclusionMatrix_apply]
  rw [show R j i = R i j from congr_fun (congr_fun hR i) j]

/-- The induced `ℓ¹` (maximum absolute column sum) norm of a `q × q` real matrix (`0` when
`q = 0`). -/
def matrixL1Norm {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) : ℝ :=
  if h : 0 < q then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ ∑ i : Fin q, |M i j|)
  else 0
/-- Definitional unfolding of `matrixL1Norm`. -/
theorem matrixL1Norm_def {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) :
    matrixL1Norm M =
      if h : 0 < q then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ ∑ i : Fin q, |M i j|)
      else 0 := (rfl)
/-- The matrix `ℓ¹` norm is nonnegative. -/
theorem matrixL1Norm_nonneg {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) : 0 ≤ matrixL1Norm M := by
  rw [matrixL1Norm_def]
  split_ifs with h
  · exact le_trans (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
      (Finset.le_sup' (f := fun j ↦ ∑ i : Fin q, |M i j|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl
/-- Every absolute column sum of `M` is bounded above by `matrixL1Norm M`. -/
theorem sum_abs_le_matrixL1Norm {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (j : Fin q) :
    ∑ i : Fin q, |M i j| ≤ matrixL1Norm M := by
  have hq : 0 < q := Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨j⟩).ne'
  simp only [matrixL1Norm_def, hq, ↓reduceDIte]
  exact Finset.le_sup' (f := fun j ↦ ∑ i : Fin q, |M i j|) (Finset.mem_univ j)
/-- For symmetric `M` with `0 < q`, `matrixL1Norm M` equals the maximum absolute row sum. -/
theorem matrixL1Norm_eq_row_sup_of_isSymm {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsSymm) (hq : 0 < q) :
    matrixL1Norm M =
      Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩ (fun i ↦ ∑ j : Fin q, |M i j|) := by
  simp only [matrixL1Norm_def, hq, ↓reduceDIte]
  refine Finset.sup'_congr _ rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show M j i = M i j from congr_fun (congr_fun hM i) j]

end Specializations

/-! ### 4. Discrete Hard-Core Representation on a Finite Point Set -/

section DiscreteRep

/-- Discrete hard-core conflict graph on `↥X × Fin q` associated with a finite point set `X` and
exclusion-radius matrix `R`. -/
@[expose]
def hcRepGraph {d q : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) : SimpleGraph (↥X × Fin q) where
  Adj u v := u ≠ v ∧ dist u.1.1 v.1.1 < R u.2 v.2 ∧ dist v.1.1 u.1.1 < R v.2 u.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Adjacency characterization for `hcRepGraph`. -/
theorem hcRepGraph_adj_iff {d q : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (u v : ↥X × Fin q) :
    (hcRepGraph X R).Adj u v ↔
      u ≠ v ∧ dist u.1.1 v.1.1 < R u.2 v.2 ∧ dist v.1.1 u.1.1 < R v.2 u.2 := (Iff.rfl)
/-- Simplified adjacency characterization for `hcRepGraph` when `R` is symmetric. -/
theorem hcRepGraph_adj_iff_of_isSymm {d q : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    {R : Matrix (Fin q) (Fin q) ℝ} (hR : R.IsSymm) (u v : ↥X × Fin q) :
    (hcRepGraph X R).Adj u v ↔ u ≠ v ∧ dist u.1.1 v.1.1 < R u.2 v.2 := by
  rw [hcRepGraph_adj_iff, dist_comm v.1.1 u.1.1, show R v.2 u.2 = R u.2 v.2 from
    congr_fun (congr_fun hR u.2) v.2]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, h.2⟩⟩

/-- Vertex fugacity weights on `↥X × Fin q` for the discrete hard-core representation. -/
noncomputable def hcRepWeight {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (lam : Fin q → ℝ≥0) : ↥X × Fin q → ℝ≥0 :=
  fun u ↦ Real.toNNReal (volume.real V / (X.card : ℝ)) * lam u.2
/-- Definitional unfolding of `hcRepWeight`. -/
theorem hcRepWeight_def {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (lam : Fin q → ℝ≥0) :
    hcRepWeight V X lam =
      fun u ↦ Real.toNNReal (volume.real V / (X.card : ℝ)) * lam u.2 := (rfl)
/-- Pointwise evaluation of `hcRepWeight`. -/
@[simp, grind =]
theorem hcRepWeight_apply {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (lam : Fin q → ℝ≥0) (u : ↥X × Fin q) :
    hcRepWeight V X lam u = Real.toNNReal (volume.real V / (X.card : ℝ)) * lam u.2 := (rfl)
/-- Real coercion of `hcRepWeight`. -/
theorem coe_hcRepWeight {d q : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (lam : Fin q → ℝ≥0) (u : ↥X × Fin q) :
    ((hcRepWeight V X lam u : ℝ≥0) : ℝ) = (volume.real V / (X.card : ℝ)) * (lam u.2 : ℝ) := by
  rw [hcRepWeight_apply, NNReal.coe_mul,
    Real.coe_toNNReal _ (div_nonneg measureReal_nonneg (Nat.cast_nonneg _))]

end DiscreteRep

/-! ### 5. Allocations, Partitionings, Intermediate Discretization, and Canonical Grid -/

section Discretization

variable {d q k : ℕ}

/-- A `(δ, ε)`-allocation of `V` onto a finite point set `X`. -/
def IsAllocation (V : Set (EuclideanSpace ℝ (Fin d))) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (δ ε : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ y ∈ V, Φ y ∈ X) ∧
  (∀ x ∈ X, MeasurableSet (V ∩ Φ ⁻¹' {x})) ∧
  (∀ x ∈ X,
    (1 - δ) * (volume.real V / (X.card : ℝ)) ≤ volume.real (V ∩ Φ ⁻¹' {x}) ∧
    volume.real (V ∩ Φ ⁻¹' {x}) ≤ (1 + δ) * (volume.real V / (X.card : ℝ))) ∧
  (∀ x ∈ X, ∀ y ∈ V ∩ Φ ⁻¹' {x}, dist x y ≤ ε)
/-- Definitional unfolding of `IsAllocation`. -/
theorem isAllocation_def (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (δ ε : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsAllocation V X δ ε Φ =
      ((∀ y ∈ V, Φ y ∈ X) ∧ (∀ x ∈ X, MeasurableSet (V ∩ Φ ⁻¹' {x})) ∧
        (∀ x ∈ X,
          (1 - δ) * (volume.real V / (X.card : ℝ)) ≤ volume.real (V ∩ Φ ⁻¹' {x}) ∧
          volume.real (V ∩ Φ ⁻¹' {x}) ≤ (1 + δ) * (volume.real V / (X.card : ℝ))) ∧
        (∀ x ∈ X, ∀ y ∈ V ∩ Φ ⁻¹' {x}, dist x y ≤ ε)) := (rfl)
/-- Logical equivalence unfolding `IsAllocation`. -/
theorem isAllocation_iff (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (δ ε : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsAllocation V X δ ε Φ ↔
      (∀ y ∈ V, Φ y ∈ X) ∧ (∀ x ∈ X, MeasurableSet (V ∩ Φ ⁻¹' {x})) ∧
      (∀ x ∈ X,
        (1 - δ) * (volume.real V / (X.card : ℝ)) ≤ volume.real (V ∩ Φ ⁻¹' {x}) ∧
        volume.real (V ∩ Φ ⁻¹' {x}) ≤ (1 + δ) * (volume.real V / (X.card : ℝ))) ∧
      (∀ x ∈ X, ∀ y ∈ V ∩ Φ ⁻¹' {x}, dist x y ≤ ε) := (Iff.rfl)

/-- A `(δ, ε)`-partitioning of `V` into `m` pairwise disjoint measurable cells covering `V`. -/
def IsPartitioning (V : Set (EuclideanSpace ℝ (Fin d))) (δ ε : ℝ) (m : ℕ)
    (P : Fin m → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Pairwise (Disjoint on P) ∧ (⋃ j, P j) = V ∧
  (∀ j, MeasurableSet (P j) ∧ δ * (volume.real V / (m : ℝ)) ≤ volume.real (P j)) ∧
  (∀ j, ∀ x ∈ P j, ∀ y ∈ P j, dist x y ≤ ε)
/-- Definitional unfolding of `IsPartitioning`. -/
theorem isPartitioning_def (V : Set (EuclideanSpace ℝ (Fin d))) (δ ε : ℝ) (m : ℕ)
    (P : Fin m → Set (EuclideanSpace ℝ (Fin d))) :
    IsPartitioning V δ ε m P =
      (Pairwise (Disjoint on P) ∧ (⋃ j, P j) = V ∧
        (∀ j, MeasurableSet (P j) ∧ δ * (volume.real V / (m : ℝ)) ≤ volume.real (P j)) ∧
        (∀ j, ∀ x ∈ P j, ∀ y ∈ P j, dist x y ≤ ε)) := (rfl)
/-- Logical equivalence unfolding `IsPartitioning`. -/
theorem isPartitioning_iff (V : Set (EuclideanSpace ℝ (Fin d))) (δ ε : ℝ) (m : ℕ)
    (P : Fin m → Set (EuclideanSpace ℝ (Fin d))) :
    IsPartitioning V δ ε m P ↔
      Pairwise (Disjoint on P) ∧ (⋃ j, P j) = V ∧
      (∀ j, MeasurableSet (P j) ∧ δ * (volume.real V / (m : ℝ)) ≤ volume.real (P j)) ∧
      (∀ j, ∀ x ∈ P j, ∀ y ∈ P j, dist x y ≤ ε) := (Iff.rfl)

/-- Partition function evaluated at allocated point positions `Φ (x i)`. -/
noncomputable def allocatedPartition (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' m : ℕ, ∑ τ : Fin m → Fin q,
    ∫ x in Set.pi Set.univ (fun _ : Fin m ↦ V), hcPointWeight R lam τ (fun i ↦ Φ (x i))
      ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
/-- Definitional unfolding of `allocatedPartition`. -/
theorem allocatedPartition_def (V : Set (EuclideanSpace ℝ (Fin d)))
    (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    allocatedPartition V R lam Φ =
      ∑' m : ℕ, ∑ τ : Fin m → Fin q,
        ∫ x in Set.pi Set.univ (fun _ : Fin m ↦ V), hcPointWeight R lam τ (fun i ↦ Φ (x i))
          ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) := (rfl)

/-- Validity indicator for the intermediate continuous discretization. -/
noncomputable def hcValidContinuous (R : Matrix (Fin q) (Fin q) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  @ite ℝ (∀ i j : Fin k, i < j →
      ¬(Φ (x i) = Φ (x j) ∧ τ i = τ j) ∧ R (τ i) (τ j) ≤ dist (Φ (x i)) (Φ (x j)))
    (Classical.propDecidable _) 1 0
/-- Definitional unfolding of `hcValidContinuous`. -/
theorem hcValidContinuous_def (R : Matrix (Fin q) (Fin q) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    hcValidContinuous R Φ τ x =
      @ite ℝ (∀ i j : Fin k, i < j →
          ¬(Φ (x i) = Φ (x j) ∧ τ i = τ j) ∧ R (τ i) (τ j) ≤ dist (Φ (x i)) (Φ (x j)))
        (Classical.propDecidable _) 1 0 := (rfl)
/-- An empty configuration (`k = 0`) has intermediate continuous validity indicator `1`. -/
@[simp, grind =]
theorem hcValidContinuous_zero (R : Matrix (Fin q) (Fin q) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : Fin 0 → Fin q) (x : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    hcValidContinuous R Φ τ x = 1 := by
  rw [hcValidContinuous_def]
  split_ifs with h
  · rfl
  · exact False.elim (h fun i ↦ Fin.elim0 i)
/-- Nonnegativity of `hcValidContinuous`. -/
theorem hcValidContinuous_nonneg (R : Matrix (Fin q) (Fin q) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    0 ≤ hcValidContinuous R Φ τ x := by
  rw [hcValidContinuous_def]; split_ifs <;> norm_num
/-- Upper bound `hcValidContinuous R Φ τ x ≤ 1`. -/
theorem hcValidContinuous_le_one (R : Matrix (Fin q) (Fin q) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    hcValidContinuous R Φ τ x ≤ 1 := by
  rw [hcValidContinuous_def]; split_ifs <;> norm_num
/-- `hcValidContinuous` is bounded above by the allocated hard-constraint validity indicator. -/
theorem hcValidContinuous_le_hcValidIndicator (R : Matrix (Fin q) (Fin q) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    hcValidContinuous R Φ τ x ≤ hcValidIndicator R τ (fun i ↦ Φ (x i)) := by
  rw [hcValidContinuous_def, hcValidIndicator_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 fun i j hij ↦ (h1 i j hij).2)
  · norm_num
  · exact le_rfl

/-- Configuration weight of the intermediate continuous discretization. -/
noncomputable def hcWeightContinuous (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((k.factorial : ℝ)⁻¹) *
    (∏ i : Fin k,
      lam (τ i) * (volume.real V / (X.card : ℝ)) / volume.real (V ∩ Φ ⁻¹' {Φ (x i)})) *
    hcValidContinuous R Φ τ x
/-- Definitional unfolding of `hcWeightContinuous`. -/
theorem hcWeightContinuous_def (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    hcWeightContinuous V X R lam Φ τ x =
      ((k.factorial : ℝ)⁻¹) *
        (∏ i : Fin k,
          lam (τ i) * (volume.real V / (X.card : ℝ)) / volume.real (V ∩ Φ ⁻¹' {Φ (x i)})) *
        hcValidContinuous R Φ τ x := (rfl)
/-- An empty configuration (`k = 0`) has intermediate continuous weight `1`. -/
@[simp, grind =]
theorem hcWeightContinuous_zero (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : Fin 0 → Fin q) (x : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    hcWeightContinuous V X R lam Φ τ x = 1 := by simp [hcWeightContinuous_def]
/-- Nonnegativity of `hcWeightContinuous` for nonnegative activities `lam`. -/
theorem hcWeightContinuous_nonneg (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : Fin k → Fin q) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    0 ≤ hcWeightContinuous V X R lam Φ τ x := by
  rw [hcWeightContinuous_def]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun i _ ↦ div_nonneg
      (mul_nonneg (hlam (τ i)) (div_nonneg measureReal_nonneg (Nat.cast_nonneg _)))
      measureReal_nonneg))
    (hcValidContinuous_nonneg R Φ τ x)

/-- The `m`-particle term of the intermediate continuous discretization partition function. -/
noncomputable def hcTermContinuous (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (m : ℕ) : ℝ :=
  ∑ τ : Fin m → Fin q,
    ∫ x in Set.pi Set.univ (fun _ : Fin m ↦ V), hcWeightContinuous V X R lam Φ τ x
      ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
/-- Definitional unfolding of `hcTermContinuous`. -/
theorem hcTermContinuous_def (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    hcTermContinuous V X R lam Φ m =
      ∑ τ : Fin m → Fin q,
        ∫ x in Set.pi Set.univ (fun _ : Fin m ↦ V), hcWeightContinuous V X R lam Φ τ x
          ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) := (rfl)
/-- The `0`-particle term of the intermediate continuous discretization equals `1`. -/
@[simp, grind =]
theorem hcTermContinuous_zero (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    hcTermContinuous V X R lam Φ 0 = 1 := by
  rw [hcTermContinuous_def]
  have hPi : Set.pi Set.univ (fun _ : Fin 0 ↦ V) = Set.univ := by ext x; simp
  simp only [hPi, hcWeightContinuous_zero, integral_const, smul_eq_mul, mul_one]
  rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin q)]
  · simp [Measure.real]
  · intro τ _ hne; exact False.elim (hne (Subsingleton.elim _ _))
  · intro h; exact False.elim (h (Finset.mem_univ _))
/-- Nonnegativity of `hcTermContinuous`. -/
theorem hcTermContinuous_nonneg (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    0 ≤ hcTermContinuous V X R lam Φ m := by
  rw [hcTermContinuous_def]
  exact Finset.sum_nonneg fun τ _ ↦
    integral_nonneg fun x ↦ hcWeightContinuous_nonneg V X R hlam Φ τ x

/-- Partition function of the intermediate continuous discretization. -/
noncomputable def hcPartitionContinuous (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' m : ℕ, hcTermContinuous V X R lam Φ m
/-- Definitional unfolding of `hcPartitionContinuous`. -/
theorem hcPartitionContinuous_def (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    hcPartitionContinuous V X R lam Φ = ∑' m : ℕ, hcTermContinuous V X R lam Φ m := (rfl)

/-- Normalized Gibbs density of the intermediate continuous discretization. -/
noncomputable def hcGibbsContinuousDensity (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (τ : Fin m → Fin q) (x : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  hcWeightContinuous V X R lam Φ τ x / hcPartitionContinuous V X R lam Φ
/-- Definitional unfolding of `hcGibbsContinuousDensity`. -/
theorem hcGibbsContinuousDensity_def (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (τ : Fin m → Fin q) (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    hcGibbsContinuousDensity V X R lam Φ τ x =
      hcWeightContinuous V X R lam Φ τ x / hcPartitionContinuous V X R lam Φ := (rfl)

/-- Gibbs measure of the intermediate continuous discretization on `LabeledConfig d q`. -/
noncomputable def hcGibbsContinuousMeasure (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Measure (LabeledConfig d q) :=
  (labeledConfigRefMeasure V).withDensity
    (fun cfg ↦ ENNReal.ofReal (hcGibbsContinuousDensity V X R lam Φ cfg.2.2 cfg.2.1))
/-- Definitional unfolding of `hcGibbsContinuousMeasure`. -/
theorem hcGibbsContinuousMeasure_def (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    hcGibbsContinuousMeasure V X R lam Φ =
      (labeledConfigRefMeasure V).withDensity
        (fun cfg ↦ ENNReal.ofReal (hcGibbsContinuousDensity V X R lam Φ cfg.2.2 cfg.2.1)) := (rfl)

private noncomputable def hcWeightAtTuple (V : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : Fin k → Fin q) (g : Fin k → ↥X) : ℝ :=
  ((k.factorial : ℝ)⁻¹) *
    (∏ i : Fin k,
      lam (τ i) * (volume.real V / (X.card : ℝ)) / volume.real (V ∩ Φ ⁻¹' {(g i).1})) *
    @ite ℝ (∀ i j : Fin k, i < j →
        ¬((g i).1 = (g j).1 ∧ τ i = τ j) ∧ R (τ i) (τ j) ≤ dist (g i).1 (g j).1)
      (Classical.propDecidable _) 1 0

private lemma measurable_indicator_hcWeightContinuous {V : Set (EuclideanSpace ℝ (Fin d))}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {δ ε : ℝ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hAlloc : IsAllocation V X δ ε Φ) (R : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
    (τ : Fin k → Fin q) :
    Measurable ((Set.pi Set.univ (fun _ : Fin k ↦ V)).indicator
      (hcWeightContinuous V X R lam Φ τ)) := by
  classical
  have hEq : (Set.pi Set.univ (fun _ : Fin k ↦ V)).indicator
        (hcWeightContinuous V X R lam Φ τ) =
      fun x ↦ ∑ g : Fin k → ↥X,
        (Set.pi Set.univ (fun i : Fin k ↦ V ∩ Φ ⁻¹' {(g i).1})).indicator
          (fun _ ↦ hcWeightAtTuple V X R lam Φ τ g) x := by
    ext x
    by_cases hxV : x ∈ Set.pi Set.univ (fun _ : Fin k ↦ V)
    · rw [Set.indicator_of_mem hxV]
      let g₀ : Fin k → ↥X := fun i ↦ ⟨Φ (x i), hAlloc.1 (x i) (hxV i (Set.mem_univ i))⟩
      rw [Finset.sum_eq_single g₀]
      · have hxmem : x ∈ Set.pi Set.univ (fun i : Fin k ↦ V ∩ Φ ⁻¹' {(g₀ i).1}) :=
          fun i _ ↦ ⟨hxV i (Set.mem_univ i), rfl⟩
        rw [Set.indicator_of_mem hxmem]
        simp [hcWeightContinuous_def, hcValidContinuous_def, hcWeightAtTuple, g₀]
      · intro g _ hne
        refine Set.indicator_of_notMem (fun hx ↦ hne ?_) _
        funext i; apply Subtype.ext; exact (hx i (Set.mem_univ i)).2.symm
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [Set.indicator_of_notMem hxV]; symm
      exact Finset.sum_eq_zero fun g _ ↦ Set.indicator_of_notMem
        (fun hx ↦ hxV fun i _ ↦ (hx i (Set.mem_univ i)).1) _
  rw [hEq]
  refine Finset.measurable_sum Finset.univ fun g _ ↦ measurable_const.indicator ?_
  exact MeasurableSet.univ_pi fun i ↦ hAlloc.2.1 (g i).1 (g i).2

private lemma hcWeightContinuous_le_on_pi {V : Set (EuclideanSpace ℝ (Fin d))}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {δ ε : ℝ} (hδ : δ < 1)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hAlloc : IsAllocation V X δ ε Φ) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) (τ : Fin k → Fin q)
    {x : Fin k → EuclideanSpace ℝ (Fin d)} (hx : x ∈ Set.pi Set.univ (fun _ : Fin k ↦ V)) :
    hcWeightContinuous V X R lam Φ τ x ≤
      ((k.factorial : ℝ)⁻¹) * (∏ i : Fin k, lam (τ i) * (1 - δ)⁻¹) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hFactor : ∀ i : Fin k,
      lam (τ i) * (volume.real V / (X.card : ℝ)) / volume.real (V ∩ Φ ⁻¹' {Φ (x i)}) ≤
        lam (τ i) * (1 - δ)⁻¹ := fun i ↦ by
    set a := volume.real V / (X.card : ℝ)
    set b := volume.real (V ∩ Φ ⁻¹' {Φ (x i)})
    have ha : 0 ≤ a := div_nonneg measureReal_nonneg (Nat.cast_nonneg _)
    have hle : (1 - δ) * a ≤ b :=
      (hAlloc.2.2.1 (Φ (x i)) (hAlloc.1 (x i) (hx i (Set.mem_univ i)))).1
    have hdiv : a / b ≤ (1 - δ)⁻¹ := by
      by_cases ha0 : a = 0
      · simp [ha0, inv_nonneg.mpr h1δ.le]
      · have hbpos := lt_of_lt_of_le (mul_pos h1δ (lt_of_le_of_ne ha (Ne.symm ha0))) hle
        exact (div_le_iff₀ hbpos).mpr ((le_inv_mul_iff₀ h1δ).mpr hle)
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv (hlam (τ i))
  rw [hcWeightContinuous_def]
  have hProd : ∏ i : Fin k,
        lam (τ i) * (volume.real V / (X.card : ℝ)) / volume.real (V ∩ Φ ⁻¹' {Φ (x i)}) ≤
      ∏ i : Fin k, lam (τ i) * (1 - δ)⁻¹ :=
    Finset.prod_le_prod₀
      (fun i _ ↦ div_nonneg (mul_nonneg (hlam (τ i))
        (div_nonneg measureReal_nonneg (Nat.cast_nonneg _))) measureReal_nonneg)
      (fun i _ ↦ hFactor i)
  have hLeft : 0 ≤ ((k.factorial : ℝ)⁻¹) * (∏ i : Fin k, lam (τ i) * (1 - δ)⁻¹) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun i _ ↦ mul_nonneg (hlam (τ i)) (inv_nonneg.mpr h1δ.le))
  calc
    ((k.factorial : ℝ)⁻¹) *
        (∏ i : Fin k,
          lam (τ i) * (volume.real V / (X.card : ℝ)) / volume.real (V ∩ Φ ⁻¹' {Φ (x i)})) *
        hcValidContinuous R Φ τ x
        ≤ ((k.factorial : ℝ)⁻¹) * (∏ i : Fin k, lam (τ i) * (1 - δ)⁻¹) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hProd (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (hcValidContinuous_le_one R Φ τ x) (hcValidContinuous_nonneg R Φ τ x) hLeft
    _ = ((k.factorial : ℝ)⁻¹) * (∏ i : Fin k, lam (τ i) * (1 - δ)⁻¹) := mul_one _

/-- Integrability of `hcWeightContinuous` on `V^k` under a `(δ, ε)`-allocation with `δ < 1`. -/
theorem integrableOn_hcWeightContinuous {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {δ ε : ℝ} (hδ : δ < 1)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hAlloc : IsAllocation V X δ ε Φ) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) (τ : Fin k → Fin q) :
    IntegrableOn (hcWeightContinuous V X R lam Φ τ) (Set.pi Set.univ (fun _ : Fin k ↦ V))
      (Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  set Vk := Set.pi Set.univ (fun _ : Fin k ↦ V)
  set μk := Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hVk : MeasurableSet Vk := MeasurableSet.univ_pi fun _ ↦ hV
  have hAE : AEStronglyMeasurable (hcWeightContinuous V X R lam Φ τ) (μk.restrict Vk) := by
    refine ((measurable_indicator_hcWeightContinuous hAlloc R lam τ).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem hVk] with x hx; exact Set.indicator_of_mem hx _
  refine Integrable.mono'
    (integrableOn_const (C := ((k.factorial : ℝ)⁻¹) * (∏ i : Fin k, lam (τ i) * (1 - δ)⁻¹))
      (hs := (pi_volume_pi_set_lt_top (k := k) hVb).ne)) hAE ?_
  filter_upwards [ae_restrict_mem hVk] with x hx
  rw [Real.norm_of_nonneg (hcWeightContinuous_nonneg V X R hlam Φ τ x)]
  exact hcWeightContinuous_le_on_pi hδ hAlloc R hlam τ hx

/-- Exponential-series upper bound on `hcTermContinuous` under a `(δ, ε)`-allocation with
`δ < 1`. -/
theorem hcTermContinuous_le_exp_term {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {δ ε : ℝ} (hδ : δ < 1)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hAlloc : IsAllocation V X δ ε Φ) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) (m : ℕ) :
    hcTermContinuous V X R lam Φ m ≤
      ((∑ i, lam i) * (1 - δ)⁻¹ * volume.real V) ^ m / (m.factorial : ℝ) := by
  rw [hcTermContinuous_def]
  set μk : Measure (Fin m → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))
  set Vk : Set (Fin m → EuclideanSpace ℝ (Fin d)) := Set.pi Set.univ (fun _ : Fin m ↦ V)
  have hfin : μk Vk < ⊤ := pi_volume_pi_set_lt_top hVb
  have hle : ∀ τ : Fin m → Fin q,
      ∫ x in Vk, hcWeightContinuous V X R lam Φ τ x ∂μk ≤
        ((m.factorial : ℝ)⁻¹) * (∏ i : Fin m, lam (τ i) * (1 - δ)⁻¹) * (volume.real V) ^ m :=
    fun τ ↦ by
      have h1 := setIntegral_mono_on (integrableOn_hcWeightContinuous hV hVb hδ hAlloc R hlam τ)
        (integrableOn_const (C := ((m.factorial : ℝ)⁻¹) * (∏ i, lam (τ i) * (1 - δ)⁻¹))
          (hs := hfin.ne))
        (MeasurableSet.univ_pi fun _ ↦ hV)
        (fun x hx ↦ hcWeightContinuous_le_on_pi hδ hAlloc R hlam τ hx)
      rw [setIntegral_const, smul_eq_mul, mul_comm (μk.real Vk), pi_volume_real_pi_set] at h1
      exact h1
  calc
    ∑ τ : Fin m → Fin q, ∫ x in Vk, hcWeightContinuous V X R lam Φ τ x ∂μk
        ≤ ∑ τ : Fin m → Fin q,
            ((m.factorial : ℝ)⁻¹) * (∏ i : Fin m, lam (τ i) * (1 - δ)⁻¹) * (volume.real V) ^ m :=
      Finset.sum_le_sum fun τ _ ↦ hle τ
    _ = ((m.factorial : ℝ)⁻¹) * (∑ τ : Fin m → Fin q, ∏ i : Fin m, lam (τ i) * (1 - δ)⁻¹) *
          (volume.real V) ^ m := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ((m.factorial : ℝ)⁻¹) * (∑ j : Fin q, lam j * (1 - δ)⁻¹) ^ m * (volume.real V) ^ m := by
      congr 2
      simpa using (Fintype.prod_sum (fun (_ : Fin m) (j : Fin q) ↦ lam j * (1 - δ)⁻¹)).symm
    _ = ((∑ i, lam i) * (1 - δ)⁻¹ * volume.real V) ^ m / (m.factorial : ℝ) := by
      rw [← Finset.sum_mul, mul_pow, mul_pow, div_eq_inv_mul]; ring

/-- Summability of `hcTermContinuous` under a `(δ, ε)`-allocation with `δ < 1`. -/
theorem summable_hcTermContinuous {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {δ ε : ℝ} (hδ : δ < 1)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hAlloc : IsAllocation V X δ ε Φ) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) : Summable (hcTermContinuous V X R lam Φ) :=
  Summable.of_nonneg_of_le (fun m ↦ hcTermContinuous_nonneg V X R hlam Φ m)
    (fun m ↦ hcTermContinuous_le_exp_term hV hVb hδ hAlloc R hlam m)
    (Real.summable_pow_div_factorial ((∑ i, lam i) * (1 - δ)⁻¹ * volume.real V))

/-- The intermediate continuous partition function is at least `1` when `δ < 1`. -/
theorem one_le_hcPartitionContinuous {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {δ ε : ℝ} (hδ : δ < 1)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hAlloc : IsAllocation V X δ ε Φ) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) : 1 ≤ hcPartitionContinuous V X R lam Φ := by
  rw [hcPartitionContinuous_def, ← hcTermContinuous_zero V X R lam Φ]
  exact (summable_hcTermContinuous hV hVb hδ hAlloc R hlam).le_tsum 0
    fun m _ ↦ hcTermContinuous_nonneg V X R hlam Φ m

/-- Positivity of `hcPartitionContinuous` under a `(δ, ε)`-allocation with `δ < 1`. -/
theorem hcPartitionContinuous_pos {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {δ ε : ℝ} (hδ : δ < 1)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hAlloc : IsAllocation V X δ ε Φ) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) : 0 < hcPartitionContinuous V X R lam Φ :=
  lt_of_lt_of_le zero_lt_one (one_le_hcPartitionContinuous hV hVb hδ hAlloc R hlam)

/-- Under a `(δ, ε)`-allocation with `δ < 1`, `hcGibbsContinuousMeasure` is a probability
measure on `LabeledConfig d q`. -/
theorem isProbabilityMeasure_hcGibbsContinuousMeasure {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hVb : Bornology.IsBounded V)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {δ ε : ℝ} (hδ : δ < 1)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hAlloc : IsAllocation V X δ ε Φ) (R : Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin q → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    IsProbabilityMeasure (hcGibbsContinuousMeasure V X R lam Φ) := by
  constructor
  rw [hcGibbsContinuousMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set f₀ : LabeledConfig d q → ℝ≥0∞ := fun cfg ↦
    ENNReal.ofReal ((Set.pi Set.univ (fun _ : Fin cfg.1 ↦ V)).indicator
      (hcWeightContinuous V X R lam Φ cfg.2.2) cfg.2.1 / hcPartitionContinuous V X R lam Φ)
  have hf₀_meas : Measurable f₀ :=
    ENNReal.measurable_ofReal.comp (measurable_of_sigma_cfg fun m ↦
      measurable_from_prod_countable_left fun τ ↦
        (measurable_indicator_hcWeightContinuous hAlloc R lam τ).div_const _)
  have hAE : (fun cfg : LabeledConfig d q ↦
      ENNReal.ofReal (hcGibbsContinuousDensity V X R lam Φ cfg.2.2 cfg.2.1)) =ᵐ[
        labeledConfigRefMeasure V] f₀ := by
    rw [labeledConfigRefMeasure_def]
    refine Measure.ae_sum_iff.mpr fun m ↦ ?_
    have hVk : MeasurableSet (Set.pi Set.univ (fun _ : Fin m ↦ V)) :=
      MeasurableSet.univ_pi fun _ ↦ hV
    have hEvent : ∀ᵐ p ∂((Measure.pi fun _ : Fin m ↦
        (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict V).prod
          (Measure.count : Measure (Fin m → Fin q))),
        p.1 ∈ Set.pi Set.univ (fun _ : Fin m ↦ V) := by
      have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin m ↦
          (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict V),
          x ∈ Set.pi Set.univ (fun _ : Fin m ↦ V) := by
        rw [measure_pi_restrict_eq_restrict_pi V]; exact ae_restrict_mem hVk
      exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
    have hMap : ∀ᵐ (cfg : LabeledConfig d q) ∂(((Measure.pi fun _ : Fin m ↦
        (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict V).prod
          (Measure.count : Measure (Fin m → Fin q))).map
          (fun p ↦ (⟨m, p⟩ : LabeledConfig d q))),
        cfg.2.1 ∈ Set.pi Set.univ (fun _ : Fin cfg.1 ↦ V) := by
      rw [ae_map_iff (measurable_sigma_mk_cfg m).aemeasurable]
      · exact hEvent
      · exact MeasurableSpace.measurableSet_iInf.mpr fun n ↦
          (MeasurableSet.univ_pi fun _ ↦ hV).preimage measurable_fst
    filter_upwards [hMap] with cfg hcfg
    simp only [f₀, hcGibbsContinuousDensity_def, Set.indicator_of_mem hcfg]
  rw [lintegral_congr_ae hAE, lintegral_labeledConfigRefMeasure hf₀_meas]
  have hZpos := hcPartitionContinuous_pos hV hVb hδ hAlloc R hlam
  have hTerm : ∀ m : ℕ,
      (∑ τ : Fin m → Fin q,
        ∫⁻ x in Set.pi Set.univ (fun _ : Fin m ↦ V), f₀ ⟨m, x, τ⟩
          ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))) =
      ENNReal.ofReal (hcTermContinuous V X R lam Φ m / hcPartitionContinuous V X R lam Φ) :=
    fun m ↦ by
      have hVk : MeasurableSet (Set.pi Set.univ (fun _ : Fin m ↦ V)) :=
        MeasurableSet.univ_pi fun _ ↦ hV
      have hEach : ∀ τ : Fin m → Fin q,
          (∫⁻ x in Set.pi Set.univ (fun _ : Fin m ↦ V), f₀ ⟨m, x, τ⟩
            ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))) =
          ENNReal.ofReal
            ((∫ x in Set.pi Set.univ (fun _ : Fin m ↦ V), hcWeightContinuous V X R lam Φ τ x
              ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))) /
              hcPartitionContinuous V X R lam Φ) := fun τ ↦ by
        have hEqOn : (fun x ↦ f₀ ⟨m, x, τ⟩) =ᵐ[
            (Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
              (Set.pi Set.univ (fun _ : Fin m ↦ V))]
            (fun x ↦ ENNReal.ofReal
              (hcWeightContinuous V X R lam Φ τ x / hcPartitionContinuous V X R lam Φ)) := by
          filter_upwards [ae_restrict_mem hVk] with x hx
          simp only [f₀, Set.indicator_of_mem hx]
        rw [lintegral_congr_ae hEqOn]
        have hint := (integrableOn_hcWeightContinuous hV hVb hδ hAlloc R hlam τ).div_const
          (hcPartitionContinuous V X R lam Φ)
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun x ↦
            div_nonneg (hcWeightContinuous_nonneg V X R hlam Φ τ x) hZpos.le)]
        congr 1; exact integral_div _ _
      simp_rw [hEach]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦
        div_nonneg (integral_nonneg fun x ↦ hcWeightContinuous_nonneg V X R hlam Φ τ x) hZpos.le),
        ← Finset.sum_div, hcTermContinuous_def]
  simp_rw [hTerm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun m ↦ div_nonneg (hcTermContinuous_nonneg V X R hlam Φ m) hZpos.le)
    ((summable_hcTermContinuous hV hVb hδ hAlloc R hlam).div_const _),
    tsum_div_const, ← hcPartitionContinuous_def, div_self hZpos.ne', ENNReal.ofReal_one]

/-- The half-open axis-aligned cube `[0, ℓ)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def halfOpenBox (d : ℕ) (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, 0 ≤ x i ∧ x i < ℓ}
/-- Definitional unfolding of `halfOpenBox`. -/
theorem halfOpenBox_def (d : ℕ) (ℓ : ℝ) :
    halfOpenBox d ℓ = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, 0 ≤ x i ∧ x i < ℓ} := (rfl)
/-- Membership characterization of `halfOpenBox`. -/
@[simp, grind =]
theorem mem_halfOpenBox {ℓ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ halfOpenBox d ℓ ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i < ℓ := (Iff.rfl)

private lemma preimage_ofLp_pi_Ico_box (a b : Fin d → ℝ) :
    WithLp.ofLp ⁻¹' Set.pi Set.univ (fun i : Fin d ↦ Set.Ico (a i) (b i)) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i < b i} := by
  ext x; simp [Set.mem_Ico]

private lemma volume_box_Ico_real (a b : Fin d → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i < b i} =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  rw [← preimage_ofLp_pi_Ico_box,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    volume_pi_pi]
  exact Finset.prod_congr rfl fun _ _ ↦ Real.volume_Ico

/-- The half-open box `[0, ℓ)^d` is measurable. -/
theorem measurableSet_halfOpenBox (d : ℕ) (ℓ : ℝ) : MeasurableSet (halfOpenBox d ℓ) := by
  rw [halfOpenBox_def, ← preimage_ofLp_pi_Ico_box (fun _ ↦ 0) (fun _ ↦ ℓ)]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable

/-- The half-open box `[0, ℓ)^d` is bounded. -/
theorem isBounded_halfOpenBox (d : ℕ) (ℓ : ℝ) : Bornology.IsBounded (halfOpenBox d ℓ) := by
  have hSub : halfOpenBox d ℓ ⊆
      WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) ℓ) :=
    fun x hx i _ ↦ ⟨(hx i).1, (hx i).2.le⟩
  exact ((PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).isBounded.subset hSub

/-- Exact Lebesgue volume `volume (halfOpenBox d ℓ) = ENNReal.ofReal (ℓ ^ d)` for `0 ≤ ℓ`. -/
theorem volume_halfOpenBox (d : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    volume (halfOpenBox d ℓ) = ENNReal.ofReal (ℓ ^ d) := by
  rw [halfOpenBox_def, volume_box_Ico_real]
  simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow hℓ d).symm

/-- Exact real Lebesgue volume `volume.real (halfOpenBox d ℓ) = ℓ ^ d` for `0 ≤ ℓ`. -/
theorem volume_real_halfOpenBox (d : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    volume.real (halfOpenBox d ℓ) = ℓ ^ d := by
  rw [Measure.real, volume_halfOpenBox d hℓ, ENNReal.toReal_ofReal (pow_nonneg hℓ d)]

/-- The half-open box `[0, ℓ)^d` is convex. -/
theorem convex_halfOpenBox (d : ℕ) (ℓ : ℝ) : Convex ℝ (halfOpenBox d ℓ) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), ?_⟩
  have h1 : a * x i + b * y i < a * ℓ + b * ℓ := by
    rcases ha.eq_or_lt with rfl | ha'
    · have hb' : b = 1 := by linarith
      subst hb'; simpa using (hy i).2
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i).2 ha')
        (mul_le_mul_of_nonneg_left (hy i).2.le hb)
  linarith [show a * ℓ + b * ℓ = ℓ by rw [← add_mul, hab, one_mul]]

/-- The half-open box `[0, ℓ)^d` is star-convex. -/
theorem isStarConvex_halfOpenBox (d : ℕ) (ℓ : ℝ) :
    Convex.IsStarConvex (halfOpenBox d ℓ) :=
  Convex.isStarConvex_of_convex (convex_halfOpenBox d ℓ)

/-- A grid resolution `ρ` is feasible for box side length `ℓ` if `0 < ρ` and `ℓ * ρ ∈ ℕ₊`. -/
def IsFeasibleResolution (ℓ ρ : ℝ) : Prop := 0 < ρ ∧ ∃ m : ℕ, 0 < m ∧ ℓ * ρ = (m : ℝ)
/-- Definitional unfolding of `IsFeasibleResolution`. -/
theorem isFeasibleResolution_def (ℓ ρ : ℝ) :
    IsFeasibleResolution ℓ ρ = (0 < ρ ∧ ∃ m : ℕ, 0 < m ∧ ℓ * ρ = (m : ℝ)) := (rfl)
/-- Logical equivalence unfolding `IsFeasibleResolution`. -/
theorem isFeasibleResolution_iff (ℓ ρ : ℝ) :
    IsFeasibleResolution ℓ ρ ↔ 0 < ρ ∧ ∃ m : ℕ, 0 < m ∧ ℓ * ρ = (m : ℝ) := (Iff.rfl)

/-- Canonical cubic lattice point set in `[0, ℓ)^d` at resolution `ρ`. -/
noncomputable def canonicalPointSet (d : ℕ) (ℓ ρ : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.univ : Finset (Fin d → Fin (Nat.floor (ℓ * ρ)))).image
    (fun g ↦ WithLp.toLp 2 (fun i ↦ ((g i : ℕ) : ℝ) / ρ))
/-- Definitional unfolding of `canonicalPointSet`. -/
theorem canonicalPointSet_def (d : ℕ) (ℓ ρ : ℝ) :
    canonicalPointSet d ℓ ρ =
      (Finset.univ : Finset (Fin d → Fin (Nat.floor (ℓ * ρ)))).image
        (fun g ↦ WithLp.toLp 2 (fun i ↦ ((g i : ℕ) : ℝ) / ρ)) := (rfl)

/-- Cardinality of `canonicalPointSet d ℓ ρ` when `0 < ρ` and `ℓ * ρ = m`: it equals `m ^ d`. -/
theorem card_canonicalPointSet (d : ℕ) {ℓ ρ : ℝ} {m : ℕ} (hρ : 0 < ρ) (hℓρ : ℓ * ρ = (m : ℝ)) :
    (canonicalPointSet d ℓ ρ).card = m ^ d := by
  rw [canonicalPointSet_def]
  have hInj : Function.Injective
      (fun g : Fin d → Fin (Nat.floor (ℓ * ρ)) ↦
        WithLp.toLp 2 (fun i ↦ ((g i : ℕ) : ℝ) / ρ)) := fun g₁ g₂ hEq ↦ by
    ext i
    have hi : ((g₁ i : ℕ) : ℝ) / ρ = ((g₂ i : ℕ) : ℝ) / ρ := congr_arg (fun v ↦ v i) hEq
    exact_mod_cast (div_left_inj₀ hρ.ne').mp hi
  rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, hℓρ, Nat.floor_natCast]

/-- Every point of `canonicalPointSet d ℓ ρ` lies inside `halfOpenBox d ℓ` when `0 < ρ`. -/
theorem canonicalPointSet_subset_halfOpenBox (d : ℕ) {ℓ ρ : ℝ} (hρ : 0 < ρ) :
    ∀ x ∈ canonicalPointSet d ℓ ρ, x ∈ halfOpenBox d ℓ := by
  intro x hx
  rw [canonicalPointSet_def, Finset.mem_image] at hx
  rcases hx with ⟨g, _, rfl⟩
  intro i
  refine ⟨div_nonneg (Nat.cast_nonneg _) hρ.le, ?_⟩
  have hlt : (g i : ℕ) < Nat.floor (ℓ * ρ) := (g i).isLt
  have hle : (Nat.floor (ℓ * ρ) : ℝ) ≤ ℓ * ρ := by
    by_cases h0 : 0 ≤ ℓ * ρ
    · exact Nat.floor_le h0
    · have hfl := Nat.floor_eq_zero.mpr ((lt_of_not_ge h0).trans zero_lt_one); omega
  exact (div_lt_iff₀ hρ).mpr (lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hle)

/-- Canonical floor-grid allocation map sending `y ∈ ℝ^d` to `(⌊ρ * y i⌋ / ρ)_i`. -/
noncomputable def canonicalAllocation (d : ℕ) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (⌊ρ * y i⌋ : ℝ) / ρ)
/-- Definitional unfolding of `canonicalAllocation`. -/
theorem canonicalAllocation_def (d : ℕ) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    canonicalAllocation d ρ y = WithLp.toLp 2 (fun i ↦ (⌊ρ * y i⌋ : ℝ) / ρ) := (rfl)
/-- Coordinatewise evaluation of `canonicalAllocation`. -/
@[simp, grind =]
theorem canonicalAllocation_apply (d : ℕ) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    canonicalAllocation d ρ y i = (⌊ρ * y i⌋ : ℝ) / ρ := (rfl)

/-- For any feasible resolution `(ℓ, ρ)`, `canonicalAllocation d ρ` is a `(0, √d / ρ)`-allocation
of `halfOpenBox d ℓ` onto `canonicalPointSet d ℓ ρ`. -/
theorem isAllocation_canonicalAllocation (d : ℕ) {ℓ ρ : ℝ} (hRes : IsFeasibleResolution ℓ ρ) :
    IsAllocation (halfOpenBox d ℓ) (canonicalPointSet d ℓ ρ) 0 (Real.sqrt d / ρ)
      (canonicalAllocation d ρ) := by
  rcases hRes with ⟨hρ, m, hm, hℓρ⟩
  have hℓpos : 0 < ℓ := pos_of_mul_pos_left (by rw [hℓρ]; exact Nat.cast_pos.mpr hm) hρ.le
  have hCard : (canonicalPointSet d ℓ ρ).card = m ^ d := card_canonicalPointSet d hρ hℓρ
  have hVol : volume.real (halfOpenBox d ℓ) = ℓ ^ d := volume_real_halfOpenBox d hℓpos.le
  have hFloor : Nat.floor (ℓ * ρ) = m := by rw [hℓρ, Nat.floor_natCast]
  have hCellEq : ∀ g : Fin d → Fin (Nat.floor (ℓ * ρ)),
      halfOpenBox d ℓ ∩ (canonicalAllocation d ρ) ⁻¹'
        {WithLp.toLp 2 (fun i ↦ ((g i : ℕ) : ℝ) / ρ)} =
      {y : EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin d, ((g i : ℕ) : ℝ) / ρ ≤ y i ∧ y i < (((g i : ℕ) : ℝ) + 1) / ρ} := fun g ↦ by
    ext y
    simp only [Set.mem_inter_iff, mem_halfOpenBox, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hEq⟩ i
      have hi : (⌊ρ * y i⌋ : ℝ) / ρ = ((g i : ℕ) : ℝ) / ρ := congr_arg (fun v ↦ v i) hEq
      have hfl : (⌊ρ * y i⌋ : ℝ) = ((g i : ℕ) : ℝ) := (div_left_inj₀ hρ.ne').mp hi
      have h1 : ((g i : ℕ) : ℝ) ≤ ρ * y i := by rw [← hfl]; exact Int.floor_le (ρ * y i)
      have h2 : ρ * y i < ((g i : ℕ) : ℝ) + 1 := by
        rw [← hfl]; exact Int.lt_floor_add_one (ρ * y i)
      exact ⟨(div_le_iff₀ hρ).mpr (by linarith), (lt_div_iff₀ hρ).mpr (by linarith)⟩
    · intro hy
      refine ⟨fun i ↦ ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hρ.le) (hy i).1, ?_⟩, ?_⟩
      · have hgi : (g i : ℕ) + 1 ≤ m := by have := (g i).isLt; omega
        have hle : (((g i : ℕ) : ℝ) + 1) / ρ ≤ ℓ := by
          rw [div_le_iff₀ hρ]
          calc (((g i : ℕ) : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hgi
            _ = ℓ * ρ := hℓρ.symm
        exact lt_of_lt_of_le (hy i).2 hle
      · ext i; rw [canonicalAllocation_apply]
        have h1 : ((g i : ℕ) : ℝ) ≤ ρ * y i := by
          have := (div_le_iff₀ hρ).mp (hy i).1; linarith
        have h2 : ρ * y i < ((g i : ℕ) : ℝ) + 1 := by
          have := (lt_div_iff₀ hρ).mp (hy i).2; linarith
        have hflZ : ⌊ρ * y i⌋ = (g i : ℕ) := by
          rw [Int.floor_eq_iff]; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        simp [hflZ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [canonicalPointSet_def, Finset.mem_image]
    have hlt : ∀ i : Fin d, Int.toNat ⌊ρ * y i⌋ < Nat.floor (ℓ * ρ) := fun i ↦ by
      rw [hFloor]
      have h0 : 0 ≤ ⌊ρ * y i⌋ := Int.floor_nonneg.mpr (mul_nonneg hρ.le (hy i).1)
      have h1 : (⌊ρ * y i⌋ : ℝ) < (m : ℝ) :=
        lt_of_le_of_lt (Int.floor_le _) (by
          rw [← hℓρ, mul_comm ℓ ρ]; exact mul_lt_mul_of_pos_left (hy i).2 hρ)
      have h2 : ⌊ρ * y i⌋ < (m : ℤ) := by exact_mod_cast h1
      omega
    refine ⟨fun i ↦ ⟨Int.toNat ⌊ρ * y i⌋, hlt i⟩, Finset.mem_univ _, ?_⟩
    ext i; rw [canonicalAllocation_apply]
    have h0 : 0 ≤ ⌊ρ * y i⌋ := Int.floor_nonneg.mpr (mul_nonneg hρ.le (hy i).1)
    have hEq : ((Int.toNat ⌊ρ * y i⌋ : ℕ) : ℝ) = (⌊ρ * y i⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    simp [hEq]
  · intro x hx
    rw [canonicalPointSet_def, Finset.mem_image] at hx
    rcases hx with ⟨g, _, rfl⟩
    rw [hCellEq g, ← preimage_ofLp_pi_Ico_box]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  · intro x hx
    rw [canonicalPointSet_def, Finset.mem_image] at hx
    rcases hx with ⟨g, _, rfl⟩
    have hCellVol :
        volume.real (halfOpenBox d ℓ ∩ (canonicalAllocation d ρ) ⁻¹'
          {WithLp.toLp 2 (fun i ↦ ((g i : ℕ) : ℝ) / ρ)}) =
        volume.real (halfOpenBox d ℓ) / ((canonicalPointSet d ℓ ρ).card : ℝ) := by
      rw [hCellEq g, Measure.real, volume_box_Ico_real]
      have hsub : ∀ i : Fin d,
          (((g i : ℕ) : ℝ) + 1) / ρ - ((g i : ℕ) : ℝ) / ρ = 1 / ρ := fun i ↦ by ring
      simp_rw [hsub]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (div_nonneg zero_le_one hρ.le),
        ENNReal.toReal_ofReal (pow_nonneg (div_nonneg zero_le_one hρ.le) d),
        hVol, hCard, Nat.cast_pow, ← div_pow]
      congr 1
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hρ.ne', hm0]; linarith
    rw [hCellVol]; simp
  · intro x hx y hy
    rw [canonicalPointSet_def, Finset.mem_image] at hx
    rcases hx with ⟨g, _, rfl⟩
    rw [hCellEq g] at hy
    rw [EuclideanSpace.dist_eq]
    have hTerm : ∀ i : Fin d, dist (((g i : ℕ) : ℝ) / ρ) (y i) ^ 2 ≤ (1 / ρ) ^ 2 := fun i ↦ by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hy i).1), neg_sub]
      have h1 : 0 ≤ y i - ((g i : ℕ) : ℝ) / ρ := sub_nonneg.mpr (hy i).1
      have h2 : y i - ((g i : ℕ) : ℝ) / ρ ≤ 1 / ρ := by
        have := (hy i).2.le
        linarith [show (((g i : ℕ) : ℝ) + 1) / ρ - ((g i : ℕ) : ℝ) / ρ = 1 / ρ by ring]
      exact sq_le_sq' (by linarith) h2
    calc
      √(∑ i : Fin d, dist (((g i : ℕ) : ℝ) / ρ) (y i) ^ 2)
          ≤ √(∑ _ : Fin d, (1 / ρ) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hTerm i)
      _ = √((d : ℝ) * (1 / ρ) ^ 2) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = Real.sqrt d / ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (div_nonneg zero_le_one hρ.le),
          mul_one_div]

end Discretization

end ProbabilityTheory

end
