/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.AlgebraicModularForms
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanTraceComparison

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Split-Prime Satake Equidistribution on Definite Unitary Groups

Canonical textbook theory of split-prime Satake equidistribution for families of algebraic
modular forms on definite unitary groups `U(n)` as congruence level `N` or dominant archimedean
weight `λ` grows (Serre 1997; Gross 1999; Shin--Templier 2016).

## Main definitions and results

- `SplitSatakeEmpiricalDatum`, `algModFormEmpiricalDatum`, `satoTateDensity`, `satoTateExpect`
- `plancherelKernel`, `plancherelDensity`, `plancherelExpect`, `plancherelToSatoTateRate`
- `integral_satoTateDensity_eq_one`, `norm_plancherelExpect_sub_satoTateExpect_le`
- `plancherelNormConst_rankTwo`, `rankTwo_adjointChar_satoTate_and_plancherel`
- `archWeylDimRat_ge_pow_choose`, `definiteUnitary_satake_equidistribution_rate`

## References

- B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61--93, MR1729443.
- J.-P. Serre, *Répartition asymptotique des valeurs propres de l'opérateur de Hecke $T_p$*,
  J. Amer. Math. Soc. **10** (1997), no. 1, 75--102, MR1396897.
- S. W. Shin and N. Templier, *Sato--Tate theorem for families and low-lying zeros of automorphic
  L-functions*, Invent. Math. **203** (2016), no. 1, 1--177, MR3437868.
-/

public noncomputable section

open Complex MeasureTheory
open scoped BigOperators ComplexConjugate Function Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

private lemma prod_le_prod_of_nonneg {ι R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) {f g : ι → R}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (by simp)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (by simp)) (hfg a (by simp)))

/-! ### 1. Split-Prime Empirical Satake Datum and Algebraic Modular Form Bridge -/

/-- Data of a finite weighted empirical measure of split-prime Satake parameters on definite
`U(n)` with split-prime residue cardinality `primeNorm`, congruence level `level`, archimedean
highest weight `weight`, spectral multiplicities `mult`, and Satake tuples `satake`. -/
@[ext]
structure SplitSatakeEmpiricalMeasure (n : ℕ) (ι : Type*) where
  /-- Residue field cardinality `q` at the split place. -/
  primeNorm : ℕ
  /-- Congruence level `N`. -/
  level : ℕ
  /-- Archimedean highest weight `λ : Fin n → ℤ`. -/
  weight : Fin n → ℤ
  /-- Spectral multiplicity weight on the index type `ι`. -/
  mult : ι → ℝ
  /-- Split-place Satake parameter tuple attached to each constituent. -/
  satake : ι → Fin n → ℂ

/-- Public alias for `SplitSatakeEmpiricalMeasure`. -/
abbrev SplitSatakeEmpiricalDatum := SplitSatakeEmpiricalMeasure

/-- Total spectral weight `∑ j, mult j` of an empirical Satake measure. -/
@[expose] def SplitSatakeEmpiricalMeasure.totalWeight {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalMeasure n ι) : ℝ := ∑ j : ι, D.mult j

/-- Definitional expansion of `SplitSatakeEmpiricalMeasure.totalWeight`. -/
theorem SplitSatakeEmpiricalMeasure.totalWeight_eq {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalMeasure n ι) : D.totalWeight = ∑ j : ι, D.mult j := rfl

/-- Admissibility predicate: residue norm `≥ 2`, positive level, dominant (`Antitone`) archimedean
weight, non-negative spectral weights, and strictly positive total weight. -/
@[expose] def SplitSatakeEmpiricalMeasure.IsAdmissible {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalMeasure n ι) : Prop :=
  2 ≤ D.primeNorm ∧ 1 ≤ D.level ∧ Antitone D.weight ∧
    (∀ j : ι, 0 ≤ D.mult j) ∧ 0 < D.totalWeight

/-- Temperedness predicate: every Satake parameter lies on the unit circle `S¹ ⊂ ℂ`. -/
@[expose] def SplitSatakeEmpiricalMeasure.IsTempered {n : ℕ} {ι : Type*}
    (D : SplitSatakeEmpiricalMeasure n ι) : Prop := ∀ (j : ι) (k : Fin n), ‖D.satake j k‖ = 1

/-- Empirical Satake expectation `(∑ j, w_j)⁻¹ * ∑ j, w_j * f(α_j)` of a test function `f`. -/
@[expose] def SplitSatakeEmpiricalMeasure.empiricalExpect {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalMeasure n ι) (f : (Fin n → ℂ) → ℂ) : ℂ :=
  ((D.totalWeight : ℂ)⁻¹) * ∑ j : ι, (D.mult j : ℂ) * f (D.satake j)

/-- Definitional expansion of `SplitSatakeEmpiricalMeasure.empiricalExpect`. -/
theorem SplitSatakeEmpiricalMeasure.empiricalExpect_eq {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalMeasure n ι) (f : (Fin n → ℂ) → ℂ) :
    D.empiricalExpect f = ((D.totalWeight : ℂ)⁻¹) * ∑ j : ι, (D.mult j : ℂ) * f (D.satake j) :=
  rfl

/-- Normalization of `empiricalExpect` at the constant test function `1`. -/
theorem SplitSatakeEmpiricalMeasure.empiricalExpect_one {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalMeasure n ι) (hW : D.totalWeight ≠ 0) :
    D.empiricalExpect (fun _ => 1) = 1 := by
  unfold empiricalExpect totalWeight; simp only [mul_one, ← Complex.ofReal_sum]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hW)

/-- Linearity of `empiricalExpect` in the test function. -/
theorem SplitSatakeEmpiricalMeasure.empiricalExpect_linear {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalMeasure n ι) (c : ℂ) (f g : (Fin n → ℂ) → ℂ) :
    D.empiricalExpect (fun z => c * f z + g z) =
      c * D.empiricalExpect f + D.empiricalExpect g := by
  unfold empiricalExpect
  rw [show (∑ j : ι, (D.mult j : ℂ) * (c * f (D.satake j) + g (D.satake j))) =
      c * (∑ j : ι, (D.mult j : ℂ) * f (D.satake j)) +
        ∑ j : ι, (D.mult j : ℂ) * g (D.satake j) by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  ring

/-- Uniform supremum bound for `empiricalExpect`. -/
theorem SplitSatakeEmpiricalMeasure.norm_empiricalExpect_le {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalMeasure n ι) (hnonneg : ∀ j : ι, 0 ≤ D.mult j)
    (hW : 0 < D.totalWeight) {f : (Fin n → ℂ) → ℂ} {B : ℝ}
    (hf : ∀ j : ι, ‖f (D.satake j)‖ ≤ B) : ‖D.empiricalExpect f‖ ≤ B := by
  unfold empiricalExpect; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hW.le]
  have htri : ‖∑ j : ι, (D.mult j : ℂ) * f (D.satake j)‖ ≤ D.totalWeight * B := by
    rw [totalWeight, Finset.sum_mul]
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg j)]
      exact mul_le_mul_of_nonneg_left (hf j) (hnonneg j))
  exact le_trans (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hW.le))
    (inv_mul_cancel_left₀ hW.ne' B).le

/-- Positivity of `(D.empiricalExpect f).re` for test functions with non-negative real part. -/
theorem SplitSatakeEmpiricalMeasure.empiricalExpect_real_nonneg {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalMeasure n ι) (hnonneg : ∀ j : ι, 0 ≤ D.mult j)
    (hW : 0 < D.totalWeight) {f : (Fin n → ℂ) → ℂ}
    (hf : ∀ j : ι, 0 ≤ (f (D.satake j)).re) : 0 ≤ (D.empiricalExpect f).re := by
  unfold empiricalExpect; rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  exact mul_nonneg (inv_nonneg.mpr hW.le) (Finset.sum_nonneg fun j _ => by
    rw [Complex.re_ofReal_mul]; exact mul_nonneg (hnonneg j) (hf j))

/-- Empirical Satake datum built from the joint Hecke spectrum `heckeSpectrumFinset T` of an
`AlgModFormSpace I Γ ρ` together with a Satake parameter assignment `α`. -/
@[expose] def algModFormEmpiricalDatum {n : ℕ} {I : Type*} [Finite I] {Γ : I → Type*}
    [∀ i, Group (Γ i)] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} {ℋ : Type*}
    (T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ))
    (q N : ℕ) (lam : Fin n → ℤ) (α : (ℋ → ℂ) → Fin n → ℂ) :
    SplitSatakeEmpiricalDatum n (heckeSpectrumFinset T) :=
  ⟨q, N, lam, fun χ => (heckeJointMultiplicity T χ.1 : ℝ), fun χ => α χ.1⟩

/-- Total spectral weight of `algModFormEmpiricalDatum` equals `dim_ℂ (AlgModFormSpace I Γ ρ)`. -/
theorem algModFormEmpiricalDatum_totalWeight_eq_finrank {n : ℕ} {I : Type*} [Fintype I]
    {Γ : I → Type*} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} {ℋ : Type*}
    (T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ))
    (hSymm : ∀ h : ℋ, (T h).IsSymmetric) (hComm : Pairwise (Commute on T))
    (q N : ℕ) (lam : Fin n → ℤ) (α : (ℋ → ℂ) → Fin n → ℂ) :
    (algModFormEmpiricalDatum T q N lam α).totalWeight =
      (Module.finrank ℂ (AlgModFormSpace I Γ ρ) : ℝ) := by
  have htr := trace_eq_sum_heckeJointMultiplicity_of_scalar (I := I) (Γ := Γ) (ρ := ρ)
    (T := T) hSymm hComm LinearMap.id (fun _ => 1) (fun _ _ _ _ => by simp)
  rw [LinearMap.trace_id] at htr
  have hcard : ∑ χ ∈ heckeSpectrumFinset T, heckeJointMultiplicity T χ =
      Module.finrank ℂ (AlgModFormSpace I Γ ρ) :=
    Nat.cast_injective (R := ℂ) (by push_cast; simpa only [mul_one] using htr.symm)
  unfold SplitSatakeEmpiricalMeasure.totalWeight algModFormEmpiricalDatum; dsimp only
  rw [Finset.sum_coe_sort (heckeSpectrumFinset T) (fun χ => (heckeJointMultiplicity T χ : ℝ))]
  exact_mod_cast hcard

/-- Normalized Hecke trace identity for `algModFormEmpiricalDatum`. -/
theorem algModFormEmpiricalDatum_empiricalExpect_eq_norm_trace {n : ℕ} {I : Type*} [Fintype I]
    {Γ : I → Type*} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} {ℋ : Type*}
    (T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ))
    (hSymm : ∀ h : ℋ, (T h).IsSymmetric) (hComm : Pairwise (Commute on T))
    (q N : ℕ) (lam : Fin n → ℤ) (α : (ℋ → ℂ) → Fin n → ℂ)
    (h : ℋ) (f : (Fin n → ℂ) → ℂ) (hf : ∀ χ ∈ heckeSpectrumFinset T, χ h = f (α χ)) :
    (algModFormEmpiricalDatum T q N lam α).empiricalExpect f =
      ((Module.finrank ℂ (AlgModFormSpace I Γ ρ) : ℂ)⁻¹) *
        LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) (T h) := by
  unfold SplitSatakeEmpiricalMeasure.empiricalExpect
  rw [algModFormEmpiricalDatum_totalWeight_eq_finrank T hSymm hComm q N lam α,
    Complex.ofReal_natCast,
    trace_eq_sum_heckeJointMultiplicity (I := I) (Γ := Γ) (ρ := ρ) (T := T) hSymm hComm h]
  congr 1; dsimp only [algModFormEmpiricalDatum]
  rw [Finset.sum_coe_sort (heckeSpectrumFinset T)
    (fun χ => (((heckeJointMultiplicity T χ : ℝ) : ℂ) * f (α χ)))]
  exact Finset.sum_congr rfl fun χ hχ => by rw [Complex.ofReal_natCast, hf χ hχ]

/-! ### 2. Unramified Sato--Tate Measure and Weyl Alternator Orthogonality -/

/-- Unit-circle torus point `k ↦ exp(i * θ_k)` in `(S¹)^n ⊂ ℂ^n`. -/
@[expose] def torusUnitCircle (n : ℕ) (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun k => Complex.exp (Complex.I * (θ k : ℂ))

/-- Coordinate evaluation of `torusUnitCircle`. -/
theorem torusUnitCircle_apply (n : ℕ) (θ : Fin n → ℝ) (k : Fin n) :
    torusUnitCircle n θ k = Complex.exp (Complex.I * (θ k : ℂ)) := rfl
/-- Every coordinate of `torusUnitCircle n θ` has complex norm `1`. -/
@[simp] theorem norm_torusUnitCircle (n : ℕ) (θ : Fin n → ℝ) (k : Fin n) :
    ‖torusUnitCircle n θ k‖ = 1 := by
  rw [torusUnitCircle_apply, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
/-- Unit-group lift of `torusUnitCircle n θ` into `Fin n → ℂˣ`. -/
@[expose] def torusCircleUnits (n : ℕ) (θ : Fin n → ℝ) : Fin n → ℂˣ :=
  fun k => Units.mk0 (Complex.exp (Complex.I * (θ k : ℂ))) (Complex.exp_ne_zero _)
/-- Underlying complex value of `torusCircleUnits n θ k`. -/
@[simp] theorem torusCircleUnits_val (n : ℕ) (θ : Fin n → ℝ) (k : Fin n) :
    ((torusCircleUnits n θ k : ℂˣ) : ℂ) = torusUnitCircle n θ k := rfl
/-- The compact torus angle cube `[0, 2π]^n ⊂ ℝ^n`. -/
@[expose] def torusAngleCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi)
/-- Weyl staircase tuple `δ_n(k) = n - 1 - k` on `Fin n`. -/
@[expose] def torusWeylStaircase (n : ℕ) (k : Fin n) : ℤ := (Fin.rev k : ℕ)
/-- Coordinate evaluation of `torusWeylStaircase`. -/
@[simp] theorem torusWeylStaircase_apply (n : ℕ) (k : Fin n) :
    torusWeylStaircase n k = (Fin.rev k : ℕ) := rfl

/-- Explicit Weyl alternating exponential sum `A_e(e^{iθ})` on `ℝ^n`. -/
@[expose] def torusWeylAlternator {n : ℕ} (e : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ :=
  ∑ w : Equiv.Perm (Fin n), ((Equiv.Perm.sign w : ℤ) : ℂ) *
    ∏ k : Fin n, Complex.exp (Complex.I * (e (w k) : ℂ) * (θ k : ℂ))

/-- Formal Weyl character `χ_μ(e^{iθ}) = A_{μ + δ_n}(e^{iθ}) / A_{δ_n}(e^{iθ})` on `ℝ^n`. -/
@[expose] def torusWeylChar {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ :=
  torusWeylAlternator (fun i => μ i + torusWeylStaircase n i) θ /
    torusWeylAlternator (torusWeylStaircase n) θ

/-- Unramified Sato--Tate (Weyl integration) density `‖A_{δ_n}(e^{iθ})‖² / (n! (2π)^n)`. -/
@[expose] def satoTateDensity (n : ℕ) (θ : Fin n → ℝ) : ℝ :=
  ‖torusWeylAlternator (torusWeylStaircase n) θ‖ ^ 2 /
    ((Nat.factorial n : ℝ) * (2 * Real.pi) ^ n)

/-- Unramified Sato--Tate expectation `∫_{[0, 2π]^n} w_{ST, n}(θ) f(e^{iθ}) dθ`. -/
@[expose] def satoTateExpect (n : ℕ) (f : (Fin n → ℂ) → ℂ) : ℂ :=
  ∫ θ in torusAngleCube n, (satoTateDensity n θ : ℂ) * f (torusUnitCircle n θ)

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos

private lemma integrableOn_cube {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin n → ℝ) → E} (hf : Continuous f) : IntegrableOn f (torusAngleCube n) volume :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

private lemma continuous_torusUnitCircle (n : ℕ) : Continuous (torusUnitCircle n) :=
  continuous_pi fun k => Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k)))

private lemma continuous_finset_prod_aux {α β M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [CommMonoid M] [ContinuousMul M] (s : Finset β) (f : β → α → M)
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a => ∏ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
private lemma continuous_finset_sum_aux {α β M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset β) (f : β → α → M)
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a => ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
private lemma integrable_finset_sum_aux {α β E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset β) (f : β → α → E)
    (hf : ∀ b ∈ s, Integrable (f b) μ) : Integrable (fun a => ∑ b ∈ s, f b a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact integrable_zero α E μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
private lemma integral_finset_sum_aux {α β E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset β) (f : β → α → E)
    (hf : ∀ b ∈ s, Integrable (f b) μ) : ∫ a, (∑ b ∈ s, f b a) ∂μ = ∑ b ∈ s, ∫ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (by simp))
      (integrable_finset_sum_aux s f fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]
private lemma continuous_torusWeylAlternator {n : ℕ} (e : Fin n → ℤ) :
    Continuous (torusWeylAlternator e) :=
  continuous_finset_sum_aux Finset.univ _ fun _ _ => continuous_const.mul <|
    continuous_finset_prod_aux Finset.univ _ fun k _ => Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k)))
private lemma perm_apply_inv_self {α : Type*} (τ : Equiv.Perm α) (x : α) : τ (τ⁻¹ x) = x := by
  change (τ * τ⁻¹) x = x; rw [mul_inv_cancel, Equiv.Perm.one_apply]
private lemma perm_inv_apply_self {α : Type*} (τ : Equiv.Perm α) (x : α) : τ⁻¹ (τ x) = x := by
  change (τ⁻¹ * τ) x = x; rw [inv_mul_cancel, Equiv.Perm.one_apply]
private lemma norm_perm_sign_eq_one {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ‖((Equiv.Perm.sign w : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> simp [h]

private lemma norm_densityExpect_le (n : ℕ) {w : (Fin n → ℝ) → ℝ} (hwc : Continuous w)
    (hwnn : ∀ θ, 0 ≤ w θ) (hw1 : ∫ θ in torusAngleCube n, w θ = 1)
    {f : (Fin n → ℂ) → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ θ ∈ torusAngleCube n, ‖f (torusUnitCircle n θ)‖ ≤ B) :
    ‖∫ θ in torusAngleCube n, (w θ : ℂ) * f (torusUnitCircle n θ)‖ ≤ B := by
  have h1 : IntegrableOn (fun θ => ‖(w θ : ℂ) * f (torusUnitCircle n θ)‖) (torusAngleCube n)
      volume := integrableOn_cube (((Complex.continuous_ofReal.comp hwc).mul
        (hf.comp (continuous_torusUnitCircle n))).norm)
  have h2 : IntegrableOn (fun θ => w θ * B) (torusAngleCube n) volume :=
    integrableOn_cube (hwc.mul continuous_const)
  exact le_trans (MeasureTheory.norm_integral_le_integral_norm _) <| le_trans
    (MeasureTheory.setIntegral_mono_on h1 h2 measurableSet_Icc fun θ hθ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwnn θ)]
      exact mul_le_mul_of_nonneg_left (hB θ hθ) (hwnn θ))
    (by rw [MeasureTheory.integral_mul_const, hw1, one_mul])

/-- Vandermonde bridge: `torusWeylAlternator (torusWeylStaircase n) θ` coincides with
`archWeylAlternator (archWeylStaircase n) (torusCircleUnits n θ)`. -/
theorem torusWeylAlternator_staircase_eq_archWeylAlternator (n : ℕ) (θ : Fin n → ℝ) :
    torusWeylAlternator (torusWeylStaircase n) θ =
      archWeylAlternator (archWeylStaircase n) (torusCircleUnits n θ) := by
  rw [archWeylAlternator_staircase_eq_prod]
  let x : Fin n → ℂ := fun k => Complex.exp (Complex.I * (θ (Fin.rev k) : ℂ))
  have hdet : torusWeylAlternator (torusWeylStaircase n) θ = (Matrix.vandermonde x).det := by
    rw [Matrix.det_apply']; unfold torusWeylAlternator
    let eP : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := ⟨fun w => Fin.revPerm * w⁻¹ * Fin.revPerm,
      fun τ => Fin.revPerm * τ⁻¹ * Fin.revPerm, fun w => by ext k; simp, fun τ => by ext k; simp⟩
    refine Fintype.sum_equiv eP _ _ fun w => ?_
    rw [show Equiv.Perm.sign (eP w) = Equiv.Perm.sign w by
      change Equiv.Perm.sign (Fin.revPerm * w⁻¹ * Fin.revPerm) = Equiv.Perm.sign w
      rw [map_mul, map_mul, Equiv.Perm.sign_inv,
        mul_comm (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))), mul_assoc,
        Int.units_mul_self, mul_one]]
    congr 1
    let eI : Fin n ≃ Fin n := ⟨fun k => Fin.rev (w k), fun i => w⁻¹ (Fin.rev i),
      fun k => by simp [perm_inv_apply_self], fun i => by simp⟩
    refine Fintype.prod_equiv eI _ _ fun k => ?_
    simp only [eI, eP, Equiv.coe_fn_mk, Matrix.vandermonde_apply, x, torusWeylStaircase,
      Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev,
      perm_inv_apply_self, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hdet, Matrix.det_vandermonde, show (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) =
      ∏ p ∈ archStrictPairs n, (x p.2 - x p.1) by
    rw [(Finset.prod_sigma Finset.univ (fun i => Finset.Ioi i)
      (fun a : Σ _ : Fin n, Fin n => x a.2 - x a.1)).symm]
    exact Finset.prod_bij (fun a _ => (a.1, a.2)) (fun _ ha => mem_archStrictPairs.mpr
      (Finset.mem_Ioi.mp (Finset.mem_sigma.mp ha).2)) (fun a₁ _ a₂ _ h => by
        cases a₁; cases a₂; cases h; rfl) (fun p hp => ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (mem_archStrictPairs.mp hp)⟩, rfl⟩) (fun _ _ => rfl)]
  exact Finset.prod_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1))
    (fun _ hp => mem_archStrictPairs.mpr (Fin.rev_lt_rev.mpr (mem_archStrictPairs.mp hp)))
    (fun p₁ _ p₂ _ h => by
      rcases p₁ with ⟨_, _⟩; rcases p₂ with ⟨_, _⟩; simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.rev_injective h.2) (Fin.rev_injective h.1))
    (fun q hq => ⟨(Fin.rev q.2, Fin.rev q.1), mem_archStrictPairs.mpr (Fin.rev_lt_rev.mpr
      (mem_archStrictPairs.mp hq)), by simp [Fin.rev_rev]⟩) (fun _ _ => rfl)

/-- Non-negativity of `satoTateDensity`. -/
theorem satoTateDensity_nonneg (n : ℕ) (θ : Fin n → ℝ) : 0 ≤ satoTateDensity n θ := by
  unfold satoTateDensity; positivity

/-- Continuity of `satoTateDensity`. -/
@[fun_prop]
theorem continuous_satoTateDensity (n : ℕ) : Continuous (satoTateDensity n) :=
  (((continuous_torusWeylAlternator (torusWeylStaircase n)).norm.pow 2).div_const _)

/-- Weyl (`S_n`) permutation invariance of `satoTateDensity`. -/
theorem satoTateDensity_perm_invariant (n : ℕ) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    satoTateDensity n (θ ∘ σ) = satoTateDensity n θ := by
  unfold satoTateDensity
  rw [torusWeylAlternator_staircase_eq_archWeylAlternator,
    torusWeylAlternator_staircase_eq_archWeylAlternator]
  change ‖archWeylAlternator (archWeylStaircase n) (torusCircleUnits n θ ∘ σ)‖ ^ 2 / _ = _
  rw [(archWeylAlternator_laws (archWeylStaircase n) (torusCircleUnits n θ)).2.1 σ, norm_mul,
    norm_perm_sign_eq_one, one_mul]

private lemma integral_Icc_exp_int_mul_I (m : ℤ) :
    ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le two_pi_pos.le]
  by_cases hm : m = 0
  · subst hm; simp [intervalIntegral.integral_const, Complex.real_smul]
  · rw [ite_eq_right hm]; set c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun s : ℝ =>
        Complex.exp (c * (s : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := fun t _ => by
      simpa only [mul_div_cancel_right₀ _ hc] using (show HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t
        by simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          Complex.ofRealCLM.hasDerivAt.const_mul c).cexp.div_const c
    rw [show (fun t : ℝ => Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) =
        fun t : ℝ => Complex.exp (c * (t : ℂ)) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _),
      show c * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp only [c]; push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma integral_torusAngleCube_prod_exp_int {n : ℕ} (m : Fin n → ℤ) :
    ∫ θ in torusAngleCube n, (∏ k : Fin n, Complex.exp (Complex.I * (m k : ℂ) * (θ k : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) ^ n else 0 := by
  have hmeas : (volume : Measure (Fin n → ℝ)).restrict (torusAngleCube n) =
      Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) := by
    rw [show torusAngleCube n = Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) (2 * Real.pi)) from
      by ext θ; simp [torusAngleCube, Set.mem_Icc, Pi.le_def]]
    exact Measure.restrict_pi_pi (fun _ : Fin n => volume) _
  rw [hmeas, MeasureTheory.integral_fintype_prod_eq_prod
    (fun (k : Fin n) (t : ℝ) => Complex.exp (Complex.I * (m k : ℂ) * (t : ℂ)))]
  simp only [integral_Icc_exp_int_mul_I]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm]; obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hm
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hk₀)

private lemma eq_and_perm_eq_of_strictAnti_comp_eq {n : ℕ} {e₁ e₂ : Fin n → ℤ}
    (he₁ : StrictAnti e₁) (he₂ : StrictAnti e₂)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hcomp : e₁ ∘ σ₁ = e₂ ∘ σ₂) : e₁ = e₂ ∧ σ₁ = σ₂ := by
  let τ : Equiv.Perm (Fin n) := σ₁ * σ₂⁻¹
  have hτ_eq : ∀ k : Fin n, e₁ (τ k) = e₂ k := fun k => by
    simpa only [τ, Equiv.Perm.coe_mul, Function.comp_apply, perm_apply_inv_self] using
      congrFun hcomp (σ₂⁻¹ k)
  have hτ_m : StrictMono τ := fun i j hij => by
    by_contra h; exact (not_le_of_gt (by rw [hτ_eq i, hτ_eq j]; exact he₂ hij))
      (he₁.antitone (not_lt.mp h))
  have hid : ∀ f : Equiv.Perm (Fin n), StrictMono f → ∀ k (hk : k < n), k ≤ (f ⟨k, hk⟩).1 := by
    intro f hf k; induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih => intro hk; exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk))
        (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))
  have hτ_i : StrictMono (τ⁻¹ : Equiv.Perm (Fin n)) := fun a b hab => by
    by_contra h; have hle := hτ_m.monotone (not_lt.mp h)
    rw [perm_apply_inv_self, perm_apply_inv_self] at hle; exact (not_le_of_gt hab) hle
  have hτ1 : τ = 1 := by
    ext ⟨k, hk⟩; have h1 := hid τ hτ_m k hk; have h2 := hid τ⁻¹ hτ_i (τ ⟨k, hk⟩).1 (τ ⟨k, hk⟩).2
    rw [Fin.eta, perm_inv_apply_self] at h2; exact (le_antisymm h1 h2).symm
  exact ⟨funext fun k => by simpa only [hτ1, Equiv.Perm.one_apply] using hτ_eq k,
    mul_inv_eq_one.mp hτ1⟩

/-- Exact Fourier orthogonality of Weyl alternators on `[0, 2π]^n`. -/
theorem integral_torusAngleCube_weylAlternator_orthonormal {n : ℕ}
    {e₁ e₂ : Fin n → ℤ} (he₁ : StrictAnti e₁) (he₂ : StrictAnti e₂) :
    ∫ θ in torusAngleCube n, torusWeylAlternator e₁ θ * star (torusWeylAlternator e₂ θ) =
      if e₁ = e₂ then (Nat.factorial n : ℂ) * (2 * Real.pi : ℂ) ^ n else 0 := by
  let term : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → (Fin n → ℝ) → ℂ := fun σ₁ σ₂ θ =>
    (((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ)) *
      ∏ k : Fin n, Complex.exp (Complex.I * ((e₁ (σ₁ k) - e₂ (σ₂ k) : ℤ) : ℂ) * (θ k : ℂ))
  have hint : ∀ σ₁ σ₂, IntegrableOn (term σ₁ σ₂) (torusAngleCube n) volume := fun _ _ =>
    integrableOn_cube (continuous_const.mul (continuous_finset_prod_aux Finset.univ _ fun k _ =>
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply k)))))
  simp_rw [show ∀ θ, torusWeylAlternator e₁ θ * star (torusWeylAlternator e₂ θ) =
      ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n), term σ₁ σ₂ θ from fun θ => by
    unfold torusWeylAlternator; rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    rw [star_mul', star_intCast, star_prod]; dsimp only [term]
    rw [show (∏ k : Fin n, Complex.exp (Complex.I * ((e₁ (σ₁ k) - e₂ (σ₂ k) : ℤ) : ℂ) * (θ k : ℂ)))
        = (∏ k : Fin n, Complex.exp (Complex.I * (e₁ (σ₁ k) : ℂ) * (θ k : ℂ))) * (∏ k : Fin n,
          star (Complex.exp (Complex.I * (e₂ (σ₂ k) : ℂ) * (θ k : ℂ)))) by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ => ?_
      rw [Complex.star_def, ← Complex.exp_conj]; simp only [map_mul, Complex.conj_I,
        Complex.conj_ofReal, map_intCast]; rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring]
  rw [integral_finset_sum_aux Finset.univ _ fun σ₁ _ =>
    integrable_finset_sum_aux Finset.univ _ fun σ₂ _ => hint σ₁ σ₂]
  simp_rw [show ∀ σ₁ : Equiv.Perm (Fin n), (∫ θ in torusAngleCube n, ∑ σ₂, term σ₁ σ₂ θ) =
        ∑ σ₂ : Equiv.Perm (Fin n), if e₁ = e₂ ∧ σ₁ = σ₂ then (2 * Real.pi : ℂ) ^ n else 0 from
      fun σ₁ => by
    rw [integral_finset_sum_aux Finset.univ _ fun σ₂ _ => hint σ₁ σ₂]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_; dsimp only [term]
    rw [MeasureTheory.integral_const_mul,
      integral_torusAngleCube_prod_exp_int (fun k => e₁ (σ₁ k) - e₂ (σ₂ k))]
    by_cases h0 : (fun k => e₁ (σ₁ k) - e₂ (σ₂ k)) = 0
    · have heq := eq_and_perm_eq_of_strictAnti_comp_eq he₁ he₂
        (funext fun k => sub_eq_zero.mp (congrFun h0 k))
      rw [ite_eq_left h0, ite_eq_left heq, heq.2]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with h | h <;> simp [h]
    · rw [ite_eq_right h0, ite_eq_right (fun ⟨h1, h2⟩ => h0 (funext fun k => by
        rw [h1, h2, sub_self]; rfl)), mul_zero]]
  by_cases h : e₁ = e₂
  · subst h; simp [Fintype.card_perm]
  · rw [ite_eq_right h]; simp [h]

/-- Exact probability normalization of the unramified Sato--Tate density on `[0, 2π]^n`. -/
theorem integral_satoTateDensity_eq_one (n : ℕ) :
    ∫ θ in torusAngleCube n, satoTateDensity n θ = 1 := by
  have hst : StrictAnti (torusWeylStaircase n) := fun _ _ hij =>
    Int.ofNat_lt.mpr (Fin.rev_lt_rev.mpr hij)
  have horth := integral_torusAngleCube_weylAlternator_orthonormal hst hst
  rw [ite_eq_left rfl] at horth
  have hre : (∫ θ in torusAngleCube n, ‖torusWeylAlternator (torusWeylStaircase n) θ‖ ^ 2) =
      (Nat.factorial n : ℝ) * (2 * Real.pi) ^ n := by
    simp_rw [show ∀ θ, torusWeylAlternator (torusWeylStaircase n) θ *
        star (torusWeylAlternator (torusWeylStaircase n) θ) =
        ((‖torusWeylAlternator (torusWeylStaircase n) θ‖ ^ 2 : ℝ) : ℂ) from fun θ => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]] at horth
    rw [integral_complex_ofReal] at horth
    exact Complex.ofReal_injective (by push_cast; exact horth)
  unfold satoTateDensity; rw [integral_div, hre]; exact div_self (by positivity)

/-- Normalization `satoTateExpect n (fun _ => 1) = 1`. -/
theorem satoTateExpect_one (n : ℕ) : satoTateExpect n (fun _ => 1) = 1 := by
  unfold satoTateExpect; simp only [mul_one]
  rw [integral_complex_ofReal, integral_satoTateDensity_eq_one, Complex.ofReal_one]

/-- Linearity of `satoTateExpect` on continuous test functions. -/
theorem satoTateExpect_linear (n : ℕ) (c : ℂ) {f g : (Fin n → ℂ) → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    satoTateExpect n (fun z => c * f z + g z) = c * satoTateExpect n f + satoTateExpect n g := by
  unfold satoTateExpect
  have hc := Complex.continuous_ofReal.comp (continuous_satoTateDensity n)
  have h1 : IntegrableOn (fun θ => (satoTateDensity n θ : ℂ) * (c * f (torusUnitCircle n θ)))
      (torusAngleCube n) volume :=
    integrableOn_cube (hc.mul (continuous_const.mul (hf.comp (continuous_torusUnitCircle n))))
  have h2 : IntegrableOn (fun θ => (satoTateDensity n θ : ℂ) * g (torusUnitCircle n θ))
      (torusAngleCube n) volume :=
    integrableOn_cube (hc.mul (hg.comp (continuous_torusUnitCircle n)))
  rw [show (fun θ => (satoTateDensity n θ : ℂ) * (c * f (torusUnitCircle n θ) +
      g (torusUnitCircle n θ))) = fun θ => (satoTateDensity n θ : ℂ) *
      (c * f (torusUnitCircle n θ)) + (satoTateDensity n θ : ℂ) * g (torusUnitCircle n θ) from
      funext fun _ => mul_add _ _ _, MeasureTheory.integral_add h1 h2,
    show (fun θ => (satoTateDensity n θ : ℂ) * (c * f (torusUnitCircle n θ))) =
      fun θ => c * ((satoTateDensity n θ : ℂ) * f (torusUnitCircle n θ)) from
      funext fun _ => by ring, MeasureTheory.integral_const_mul]

/-- Uniform supremum bound for `satoTateExpect` on continuous test functions. -/
theorem norm_satoTateExpect_le (n : ℕ) {f : (Fin n → ℂ) → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ θ ∈ torusAngleCube n, ‖f (torusUnitCircle n θ)‖ ≤ B) : ‖satoTateExpect n f‖ ≤ B :=
  norm_densityExpect_le n (continuous_satoTateDensity n) (satoTateDensity_nonneg n)
    (integral_satoTateDensity_eq_one n) hf hB

/-- Weyl (`S_n`) permutation invariance of `satoTateExpect`. -/
theorem satoTateExpect_perm_invariant (n : ℕ) (f : (Fin n → ℂ) → ℂ) (σ : Equiv.Perm (Fin n)) :
    satoTateExpect n (fun z => f (z ∘ σ)) = satoTateExpect n f := by
  unfold satoTateExpect
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure ℝ)) σ.symm
  have he : ∀ θ : Fin n → ℝ, e θ = θ ∘ σ := fun _ => funext fun _ => by
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hpre : e ⁻¹' torusAngleCube n = torusAngleCube n := by
    ext θ; simp only [Set.mem_preimage, he, torusAngleCube, Set.mem_Icc, Pi.le_def,
      Function.comp_apply, Pi.zero_apply]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun k => by simpa [perm_apply_inv_self] using h1 (σ⁻¹ k),
        fun k => by simpa [perm_apply_inv_self] using h2 (σ⁻¹ k)⟩,
      fun ⟨h1, h2⟩ => ⟨fun k => h1 (σ k), fun k => h2 (σ k)⟩⟩
  have hchg := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun θ => (satoTateDensity n θ : ℂ) * f (torusUnitCircle n θ)) (torusAngleCube n)
  rw [hpre] at hchg; rw [← hchg]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun θ _ => by
    rw [he θ, satoTateDensity_perm_invariant]; rfl

/-! ### 3. Unramified `q`-Adic Macdonald--Plancherel Measure and Sato--Tate Convergence -/

/-- Single-root Macdonald `c`-function factor `‖1 - q⁻¹ e^{i φ}‖²`. -/
@[expose] def plancherelFactor (q : ℕ) (φ : ℝ) : ℝ :=
  ‖(1 : ℂ) - ((q : ℂ)⁻¹) * Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2

/-- Unnormalized rank-`n` Macdonald--Plancherel kernel `∏_{j < k} F_q(θ_j - θ_k)⁻¹`. -/
@[expose] def plancherelKernel (n q : ℕ) (θ : Fin n → ℝ) : ℝ :=
  ∏ p ∈ archStrictPairs n, (plancherelFactor q (θ p.1 - θ p.2))⁻¹

/-- Normalization constant `Z_n(q) = ∫_{[0, 2π]^n} w_{ST, n}(θ) K_{n, q}(θ) dθ`. -/
@[expose] def plancherelNormConst (n q : ℕ) : ℝ :=
  ∫ θ in torusAngleCube n, satoTateDensity n θ * plancherelKernel n q θ

/-- Normalized unramified `q`-adic Plancherel density on `[0, 2π]^n`. -/
@[expose] def plancherelDensity (n q : ℕ) (θ : Fin n → ℝ) : ℝ :=
  (plancherelNormConst n q)⁻¹ * satoTateDensity n θ * plancherelKernel n q θ

/-- Unramified `q`-adic Plancherel expectation `∫_{[0, 2π]^n} w^{Pl}_{n, q}(θ) f(e^{iθ}) dθ`. -/
@[expose] def plancherelExpect (n q : ℕ) (f : (Fin n → ℂ) → ℂ) : ℂ :=
  ∫ θ in torusAngleCube n, (plancherelDensity n q θ : ℂ) * f (torusUnitCircle n θ)

/-- Explicit quantitative Plancherel-to-Sato--Tate rate `((q + 1) / (q - 1))^{n(n-1)} - 1`. -/
@[expose] def plancherelToSatoTateRate (n q : ℕ) : ℝ :=
  (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ (n * (n - 1)) - 1

/-- In rank one, the Plancherel-to-Sato--Tate discrepancy rate vanishes identically. -/
@[simp] theorem plancherelToSatoTateRate_one (q : ℕ) : plancherelToSatoTateRate 1 q = 0 := by
  unfold plancherelToSatoTateRate; norm_num

private lemma card_archStrictPairs (n : ℕ) : (archStrictPairs n).card = n.choose 2 := by
  have hbij : (archStrictPairs n).card = ∑ j : Fin n, (Finset.Iio j).card := by
    rw [← Finset.card_sigma]
    exact Finset.card_bij (fun p _ => ⟨p.2, p.1⟩)
      (fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_Iio.mpr (mem_archStrictPairs.mp hp)⟩)
      (fun p₁ _ p₂ _ h => by rcases p₁ with ⟨_, _⟩; rcases p₂ with ⟨_, _⟩; cases h; rfl)
      (fun b hb => ⟨(b.2, b.1), mem_archStrictPairs.mpr (Finset.mem_Iio.mp
        (Finset.mem_sigma.mp hb).2), rfl⟩)
  rw [hbij, (Finset.sum_congr rfl fun j _ => Fin.card_Iio j).trans
    (Fin.sum_univ_eq_sum_range (fun j => j) n), Finset.sum_range_id, Nat.choose_two_right]
private lemma card_archStrictPairs_mul_two (n : ℕ) :
    2 * (archStrictPairs n).card = n * (n - 1) := by
  rw [card_archStrictPairs, Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
private lemma one_sub_inv_pos {q : ℕ} (hq : 2 ≤ q) : (0 : ℝ) < 1 - (q : ℝ)⁻¹ := by
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq_ge
  rw [inv_eq_one_div]; linarith

/-- Two-sided pointwise bounds and positivity for `plancherelFactor q φ` when `2 ≤ q`. -/
theorem plancherelFactor_bounds {q : ℕ} (hq : 2 ≤ q) (φ : ℝ) :
    (1 - (q : ℝ)⁻¹) ^ 2 ≤ plancherelFactor q φ ∧
      plancherelFactor q φ ≤ (1 + (q : ℝ)⁻¹) ^ 2 ∧ 0 < plancherelFactor q φ := by
  have h1 := one_sub_inv_pos hq
  have hexp : ‖((q : ℂ)⁻¹) * Complex.exp (Complex.I * (φ : ℂ))‖ = (q : ℝ)⁻¹ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlo : 1 - (q : ℝ)⁻¹ ≤ ‖(1 : ℂ) - ((q : ℂ)⁻¹) * Complex.exp (Complex.I * (φ : ℂ))‖ := by
    simpa only [norm_one, hexp] using
      norm_sub_norm_le (1 : ℂ) (((q : ℂ)⁻¹) * Complex.exp (Complex.I * (φ : ℂ)))
  have hhi : ‖(1 : ℂ) - ((q : ℂ)⁻¹) * Complex.exp (Complex.I * (φ : ℂ))‖ ≤ 1 + (q : ℝ)⁻¹ := by
    simpa only [norm_one, hexp] using
      norm_sub_le (1 : ℂ) (((q : ℂ)⁻¹) * Complex.exp (Complex.I * (φ : ℂ)))
  exact ⟨pow_le_pow_left₀ h1.le hlo 2, pow_le_pow_left₀ (norm_nonneg _) hhi 2,
    lt_of_lt_of_le (sq_pos_of_pos h1) (pow_le_pow_left₀ h1.le hlo 2)⟩

/-- Two-sided pointwise bounds for `plancherelKernel n q θ` when `2 ≤ q`. -/
theorem plancherelKernel_bounds (n : ℕ) {q : ℕ} (hq : 2 ≤ q) (θ : Fin n → ℝ) :
    ((1 + (q : ℝ)⁻¹) ^ (n * (n - 1)))⁻¹ ≤ plancherelKernel n q θ ∧
      plancherelKernel n q θ ≤ ((1 - (q : ℝ)⁻¹) ^ (n * (n - 1)))⁻¹ := by
  have hlo : (∏ _p ∈ archStrictPairs n, ((1 + (q : ℝ)⁻¹) ^ 2)⁻¹) ≤ plancherelKernel n q θ :=
    prod_le_prod_of_nonneg (archStrictPairs n) (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
      (fun _ _ => inv_anti₀ (plancherelFactor_bounds hq _).2.2 (plancherelFactor_bounds hq _).2.1)
  have hhi : plancherelKernel n q θ ≤ ∏ _p ∈ archStrictPairs n, ((1 - (q : ℝ)⁻¹) ^ 2)⁻¹ :=
    prod_le_prod_of_nonneg (archStrictPairs n)
      (fun _ _ => inv_nonneg.mpr (plancherelFactor_bounds hq _).2.2.le)
      (fun _ _ => inv_anti₀ (sq_pos_of_pos (one_sub_inv_pos hq)) (plancherelFactor_bounds hq _).1)
  rw [Finset.prod_const, ← inv_pow, ← pow_mul, card_archStrictPairs_mul_two, inv_pow] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Continuity of `plancherelKernel n q` for `2 ≤ q`. -/
@[fun_prop]
theorem continuous_plancherelKernel (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    Continuous (plancherelKernel n q) :=
  continuous_finset_prod_aux (archStrictPairs n) _ fun p _ => Continuous.inv₀
    (((continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_apply p.1).sub (continuous_apply p.2))))))).norm).pow 2)
    (fun θ => (plancherelFactor_bounds hq (θ p.1 - θ p.2)).2.2.ne')

/-- Two-sided bounds and strict positivity of `plancherelNormConst n q` for `2 ≤ q`. -/
theorem plancherelNormConst_bounds (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ((1 + (q : ℝ)⁻¹) ^ (n * (n - 1)))⁻¹ ≤ plancherelNormConst n q ∧
      plancherelNormConst n q ≤ ((1 - (q : ℝ)⁻¹) ^ (n * (n - 1)))⁻¹ ∧
      0 < plancherelNormConst n q := by
  have hm := integrableOn_cube
    ((continuous_satoTateDensity n).mul (continuous_plancherelKernel n hq))
  have hc : ∀ c : ℝ, IntegrableOn (fun θ => satoTateDensity n θ * c) (torusAngleCube n) volume :=
    fun _ => integrableOn_cube ((continuous_satoTateDensity n).mul continuous_const)
  have hconst : ∀ c : ℝ, c = ∫ θ in torusAngleCube n, satoTateDensity n θ * c := fun _ => by
    rw [MeasureTheory.integral_mul_const, integral_satoTateDensity_eq_one, one_mul]
  have hlo : ((1 + (q : ℝ)⁻¹) ^ (n * (n - 1)))⁻¹ ≤ plancherelNormConst n q := by
    rw [hconst ((1 + (q : ℝ)⁻¹) ^ (n * (n - 1)))⁻¹]
    exact MeasureTheory.setIntegral_mono_on (hc _) hm measurableSet_Icc fun θ _ =>
      mul_le_mul_of_nonneg_left (plancherelKernel_bounds n hq θ).1 (satoTateDensity_nonneg n θ)
  exact ⟨hlo, by rw [hconst ((1 - (q : ℝ)⁻¹) ^ (n * (n - 1)))⁻¹]; exact
    MeasureTheory.setIntegral_mono_on hm (hc _) measurableSet_Icc fun θ _ =>
      mul_le_mul_of_nonneg_left (plancherelKernel_bounds n hq θ).2 (satoTateDensity_nonneg n θ),
    lt_of_lt_of_le (inv_pos.mpr (pow_pos (by positivity) _)) hlo⟩

/-- Non-negativity of `plancherelDensity n q θ` for `2 ≤ q`. -/
theorem plancherelDensity_nonneg (n : ℕ) {q : ℕ} (hq : 2 ≤ q) (θ : Fin n → ℝ) :
    0 ≤ plancherelDensity n q θ :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr (plancherelNormConst_bounds n hq).2.2.le)
    (satoTateDensity_nonneg n θ))
    (le_trans (inv_nonneg.mpr (pow_nonneg (by positivity) _)) (plancherelKernel_bounds n hq θ).1)

/-- Exact probability normalization `∫_{[0, 2π]^n} w^{Pl}_{n, q}(θ) dθ = 1` for `2 ≤ q`. -/
theorem integral_plancherelDensity_eq_one (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∫ θ in torusAngleCube n, plancherelDensity n q θ = 1 := by
  unfold plancherelDensity
  rw [show (fun θ => (plancherelNormConst n q)⁻¹ * satoTateDensity n θ * plancherelKernel n q θ) =
      fun θ => (plancherelNormConst n q)⁻¹ * (satoTateDensity n θ * plancherelKernel n q θ) from
        funext fun _ => mul_assoc _ _ _, MeasureTheory.integral_const_mul]
  exact inv_mul_cancel₀ (plancherelNormConst_bounds n hq).2.2.ne'

/-- Normalization `plancherelExpect n q (fun _ => 1) = 1` for `2 ≤ q`. -/
theorem plancherelExpect_one (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    plancherelExpect n q (fun _ => 1) = 1 := by
  unfold plancherelExpect; simp only [mul_one]
  rw [integral_complex_ofReal, integral_plancherelDensity_eq_one n hq, Complex.ofReal_one]

/-- Uniform supremum bound for `plancherelExpect` on continuous test functions. -/
theorem norm_plancherelExpect_le (n : ℕ) {q : ℕ} (hq : 2 ≤ q) {f : (Fin n → ℂ) → ℂ}
    (hf : Continuous f) {B : ℝ}
    (hB : ∀ θ ∈ torusAngleCube n, ‖f (torusUnitCircle n θ)‖ ≤ B) : ‖plancherelExpect n q f‖ ≤ B :=
  norm_densityExpect_le n
    ((continuous_const.mul (continuous_satoTateDensity n)).mul (continuous_plancherelKernel n hq))
    (plancherelDensity_nonneg n hq) (integral_plancherelDensity_eq_one n hq) hf hB

/-- **Quantitative Macdonald--Plancherel to Sato--Tate convergence** (Serre 1997, §2;
Shin--Templier 2016, Prop. 3.3). -/
theorem norm_plancherelExpect_sub_satoTateExpect_le (n : ℕ) {q : ℕ} (hq : 2 ≤ q)
    {f : (Fin n → ℂ) → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ θ ∈ torusAngleCube n, ‖f (torusUnitCircle n θ)‖ ≤ B) :
    ‖plancherelExpect n q f - satoTateExpect n f‖ ≤ B * plancherelToSatoTateRate n q := by
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hrat_eq : (1 + (q : ℝ)⁻¹) / (1 - (q : ℝ)⁻¹) = ((q : ℝ) + 1) / ((q : ℝ) - 1) := by
    field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) - 1 ≠ 0 by linarith]
  have hpt : ∀ θ : Fin n → ℝ, |(plancherelNormConst n q)⁻¹ * plancherelKernel n q θ - 1| ≤
      plancherelToSatoTateRate n q := fun θ => by
    set L : ℝ := ((1 + (q : ℝ)⁻¹) ^ (n * (n - 1)))⁻¹
    set U : ℝ := ((1 - (q : ℝ)⁻¹) ^ (n * (n - 1)))⁻¹
    set r : ℝ := (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ (n * (n - 1))
    have hL : 0 < L := inv_pos.mpr (pow_pos (by positivity) _)
    have hK := plancherelKernel_bounds n hq θ; have hZ := plancherelNormConst_bounds n hq
    have hUL : U / L = r := by
      dsimp only [U, L, r]; rw [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv, ← div_pow,
        hrat_eq]
    have hup : (plancherelNormConst n q)⁻¹ * plancherelKernel n q θ ≤ r := by
      rw [← hUL, div_eq_mul_inv, mul_comm U]
      exact mul_le_mul (inv_anti₀ hL hZ.1) hK.2 (le_trans hL.le hK.1) (inv_nonneg.mpr hL.le)
    have hlo : r⁻¹ ≤ (plancherelNormConst n q)⁻¹ * plancherelKernel n q θ := by
      rw [← hUL, inv_div, div_eq_mul_inv, mul_comm L]
      exact mul_le_mul (inv_anti₀ hZ.2.2 hZ.2.1) hK.1 hL.le (inv_nonneg.mpr hZ.2.2.le)
    have hr1 : 1 ≤ r := one_le_pow₀ ((le_div_iff₀ (by linarith)).mpr (by linarith))
    have hrs : 1 - r⁻¹ ≤ r - 1 := le_of_mul_le_mul_right (by
      rw [sub_mul, inv_mul_cancel₀ (by linarith : r ≠ 0), one_mul]; nlinarith) (by linarith)
    rw [abs_le]; unfold plancherelToSatoTateRate; constructor <;> linarith
  have hcD : Continuous (plancherelDensity n q) :=
    (continuous_const.mul (continuous_satoTateDensity n)).mul (continuous_plancherelKernel n hq)
  have hi1 : IntegrableOn (fun θ => (plancherelDensity n q θ : ℂ) * f (torusUnitCircle n θ))
      (torusAngleCube n) volume := integrableOn_cube
    ((Complex.continuous_ofReal.comp hcD).mul (hf.comp (continuous_torusUnitCircle n)))
  have hi2 : IntegrableOn (fun θ => (satoTateDensity n θ : ℂ) * f (torusUnitCircle n θ))
      (torusAngleCube n) volume := integrableOn_cube
    ((Complex.continuous_ofReal.comp (continuous_satoTateDensity n)).mul
      (hf.comp (continuous_torusUnitCircle n)))
  rw [show plancherelExpect n q f - satoTateExpect n f = ∫ θ in torusAngleCube n,
      (((plancherelDensity n q θ - satoTateDensity n θ : ℝ) : ℂ) * f (torusUnitCircle n θ)) by
    unfold plancherelExpect satoTateExpect; rw [← MeasureTheory.integral_sub hi1 hi2]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun _ _ => by push_cast; ring]
  have h1 : IntegrableOn (fun θ => ‖(((plancherelDensity n q θ - satoTateDensity n θ : ℝ) : ℂ) *
      f (torusUnitCircle n θ))‖) (torusAngleCube n) volume := integrableOn_cube
    (((Complex.continuous_ofReal.comp (hcD.sub (continuous_satoTateDensity n))).mul
      (hf.comp (continuous_torusUnitCircle n))).norm)
  have h2 : IntegrableOn (fun θ => satoTateDensity n θ * (B * plancherelToSatoTateRate n q))
      (torusAngleCube n) volume :=
    integrableOn_cube ((continuous_satoTateDensity n).mul continuous_const)
  refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) <| le_trans
    (MeasureTheory.setIntegral_mono_on h1 h2 measurableSet_Icc fun θ hθ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show plancherelDensity n q θ - satoTateDensity n θ =
          satoTateDensity n θ * ((plancherelNormConst n q)⁻¹ * plancherelKernel n q θ - 1) from
            by unfold plancherelDensity; ring,
        abs_mul, abs_of_nonneg (satoTateDensity_nonneg n θ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (satoTateDensity_nonneg n θ)
      rw [mul_comm B]
      exact mul_le_mul (hpt θ) (hB θ hθ) (norm_nonneg _) (le_trans (abs_nonneg _) (hpt θ)))
    (by rw [MeasureTheory.integral_mul_const, integral_satoTateDensity_eq_one, one_mul])

/-- The Plancherel-to-Sato--Tate rate `plancherelToSatoTateRate n q` tends to `0` as `q → ∞`. -/
theorem tendsto_plancherelToSatoTateRate (n : ℕ) :
    Filter.Tendsto (fun q : ℕ => plancherelToSatoTateRate n q) Filter.atTop (𝓝 0) := by
  have hinv : Filter.Tendsto (fun q : ℕ => (q : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hdiv : Filter.Tendsto (fun q : ℕ => (1 + (q : ℝ)⁻¹) / (1 - (q : ℝ)⁻¹)) Filter.atTop (𝓝 1) :=
    by
      convert (show Filter.Tendsto (fun q : ℕ => (1 : ℝ) + (q : ℝ)⁻¹) Filter.atTop (𝓝 1) by
          simpa only [add_zero] using tendsto_const_nhds.add hinv).div
        (show Filter.Tendsto (fun q : ℕ => (1 : ℝ) - (q : ℝ)⁻¹) Filter.atTop (𝓝 1) by
          simpa only [sub_zero] using tendsto_const_nhds.sub hinv) one_ne_zero using 1
      norm_num
  have hpow : Filter.Tendsto
      (fun q : ℕ => ((1 + (q : ℝ)⁻¹) / (1 - (q : ℝ)⁻¹)) ^ (n * (n - 1)) - (1 : ℝ))
      Filter.atTop (𝓝 0) := by
    simpa only [one_pow, sub_self] using
      (hdiv.pow (n * (n - 1))).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine hpow.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with q hq
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  unfold plancherelToSatoTateRate; congr 2
  field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) - 1 ≠ 0 by linarith]

private lemma complex_poisson_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    HasSum (fun k : ℕ => ((r : ℂ) ^ k) * Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (φ : ℂ)) +
        ((r : ℂ) ^ (k + 1)) * Complex.exp (Complex.I * ((-((k + 1 : ℕ) : ℤ)) : ℂ) * (φ : ℂ)))
      (((1 - r ^ 2 : ℝ) : ℂ) /
        ((‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 : ℝ) : ℂ)) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  have hz : ‖z‖ = r := by
    dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsz : star z = (r : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) := by
    dsimp only [z]; rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal]; congr 2; ring
  have h1z : (1 : ℂ) - z ≠ 0 := fun h => by
    have : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith
  have h1sz : (1 : ℂ) - star z ≠ 0 := fun h => by
    have : ‖star z‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_star] at this; linarith
  have hzw : z * star z = (r : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; push_cast; rfl
  rw [show ((‖(1 : ℂ) - z‖ ^ 2 : ℝ) : ℂ) = (1 - z) * (1 - star z) by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one]; rfl,
    show ((1 - r ^ 2 : ℝ) : ℂ) = (1 - star z) + star z * (1 - z) by push_cast; rw [← hzw]; ring,
    add_div, div_mul_cancel_right₀ h1sz, mul_comm (star z) (1 - z),
    mul_div_mul_left (star z) (1 - star z) h1z, div_eq_mul_inv]
  refine ((hasSum_geometric_of_norm_lt_one (hz.symm ▸ hr1)).congr_fun fun k => ?_).add
    (((hasSum_geometric_of_norm_lt_one (by rwa [norm_star, hz])).mul_left (star z)).congr_fun
      fun k => ?_)
  · dsimp only [z]; rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  · rw [hsz, mul_pow, ← Complex.exp_nat_mul, pow_succ',
      show (r : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) * ((r : ℂ) ^ k *
        Complex.exp ((k : ℂ) * -(Complex.I * (φ : ℂ)))) = ((r : ℂ) * (r : ℂ) ^ k) *
        (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp ((k : ℂ) * -(Complex.I * (φ : ℂ))))
        by ring, ← Complex.exp_add]; congr 2; push_cast; ring

private def expDiff (m : ℤ) (θ : Fin 2 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (m : ℂ) * ((θ 0 : ℂ) - (θ 1 : ℂ)))
private lemma continuous_expDiff (m : ℤ) : Continuous (expDiff m) :=
  Complex.continuous_exp.comp (continuous_const.mul ((Complex.continuous_ofReal.comp
    (continuous_apply 0)).sub (Complex.continuous_ofReal.comp (continuous_apply 1))))
private lemma expDiff_mul (a b : ℤ) (θ : Fin 2 → ℝ) :
    expDiff a θ * expDiff b θ = expDiff (a + b) θ := by
  unfold expDiff; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma norm_expDiff (a : ℤ) (θ : Fin 2 → ℝ) : ‖expDiff a θ‖ = 1 := by
  unfold expDiff; rw [show Complex.I * (a : ℂ) * ((θ 0 : ℂ) - (θ 1 : ℂ)) =
    (((a : ℝ) * (θ 0 - θ 1) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
private lemma integral_torusAngleCube_two_expDiff (m : ℤ) :
    ∫ θ in torusAngleCube 2, expDiff m θ = if m = 0 then (2 * Real.pi : ℂ) ^ 2 else 0 := by
  rw [show expDiff m = fun θ : Fin 2 → ℝ => ∏ k : Fin 2, Complex.exp (Complex.I *
      ((![m, -m] k : ℤ) : ℂ) * (θ k : ℂ)) from funext fun θ => by
        unfold expDiff; rw [Fin.prod_univ_two, ← Complex.exp_add]; simp; ring,
    integral_torusAngleCube_prod_exp_int ![m, -m]]
  by_cases hm : m = 0
  · subst hm; rw [ite_eq_left (show (![(0 : ℤ), -0] : Fin 2 → ℤ) = 0 by
      ext i; fin_cases i <;> simp), ite_eq_left rfl]
  · rw [ite_eq_right (fun h => hm (by simpa using congrFun h 0)), ite_eq_right hm]
private lemma archStrictPairs_two : archStrictPairs 2 = {(0, 1)} := by
  ext ⟨a, b⟩; rw [mem_archStrictPairs, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> decide

private lemma satoTateDensity_rankTwo_complex (θ : Fin 2 → ℝ) :
    (satoTateDensity 2 θ : ℂ) =
      (((2 * Real.pi : ℂ) ^ 2)⁻¹ / 2) * (2 - expDiff 1 θ - expDiff (-1) θ) := by
  have h1 : torusWeylAlternator (torusWeylStaircase 2) θ =
      Complex.exp (Complex.I * (θ 0 : ℂ)) - Complex.exp (Complex.I * (θ 1 : ℂ)) := by
    rw [torusWeylAlternator_staircase_eq_archWeylAlternator, archWeylAlternator_staircase_eq_prod,
      archStrictPairs_two, Finset.prod_singleton]; rfl
  unfold satoTateDensity; rw [h1]; push_cast
  rw [show ((‖Complex.exp (Complex.I * (θ 0 : ℂ)) - Complex.exp (Complex.I * (θ 1 : ℂ))‖ : ℂ) ^ 2)
      = 2 - expDiff 1 θ - expDiff (-1) θ by
    rw [show ((‖Complex.exp (Complex.I * (θ 0 : ℂ)) - Complex.exp (Complex.I * (θ 1 : ℂ))‖ : ℂ)
        ^ 2) = ((‖Complex.exp (Complex.I * (θ 0 : ℂ)) - Complex.exp (Complex.I * (θ 1 : ℂ))‖ ^ 2
        : ℝ) : ℂ) by push_cast; rfl, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_sub, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hm : ∀ a b : ℝ, Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (b : ℂ)) =
        Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ))) := fun _ _ => by
      rw [← Complex.exp_add]; congr 1; ring
    rw [sub_mul, mul_sub, mul_sub, hm, hm, hm, hm]; unfold expDiff
    rw [show Complex.I * ((θ 1 : ℂ) - (θ 0 : ℂ)) = Complex.I * ((-1 : ℤ) : ℂ) * ((θ 0 : ℂ) -
        (θ 1 : ℂ)) by push_cast; ring, show Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ)) =
        Complex.I * ((1 : ℤ) : ℂ) * ((θ 0 : ℂ) - (θ 1 : ℂ)) by push_cast; ring]
    simp only [sub_self, mul_zero, Complex.exp_zero]; ring]
  norm_num [Nat.factorial]; ring

private def rankTwoPoissonShift (q : ℕ) (m : ℤ) (θ : Fin 2 → ℝ) : ℂ :=
  (((1 - ((q : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) * (plancherelKernel 2 q θ : ℂ)) * expDiff m θ

private lemma integrableOn_rankTwoPoissonShift {q : ℕ} (hq : 2 ≤ q) (m : ℤ) :
    IntegrableOn (rankTwoPoissonShift q m) (torusAngleCube 2) volume :=
  integrableOn_cube ((continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_plancherelKernel 2 hq))).mul (continuous_expDiff m))

private lemma integral_linearComb_three {g₀ g₁ g₂ : (Fin 2 → ℝ) → ℂ}
    (h₀ : IntegrableOn g₀ (torusAngleCube 2) volume)
    (h₁ : IntegrableOn g₁ (torusAngleCube 2) volume)
    (h₂ : IntegrableOn g₂ (torusAngleCube 2) volume) :
    ∫ θ in torusAngleCube 2, (2 * g₀ θ - g₁ θ - g₂ θ) =
      2 * (∫ θ in torusAngleCube 2, g₀ θ) - (∫ θ in torusAngleCube 2, g₁ θ) -
        ∫ θ in torusAngleCube 2, g₂ θ := by
  have h01 : IntegrableOn (fun θ => 2 * g₀ θ - g₁ θ) (torusAngleCube 2) volume :=
    (h₀.const_mul 2).sub h₁
  rw [MeasureTheory.integral_sub h01 h₂, MeasureTheory.integral_sub (h₀.const_mul 2) h₁,
    MeasureTheory.integral_const_mul]

private lemma integral_rankTwoPoissonShift {q : ℕ} (hq : 2 ≤ q) (m : ℤ) :
    ∫ θ in torusAngleCube 2, rankTwoPoissonShift q m θ =
      ((2 * Real.pi : ℂ) ^ 2) * (((q : ℂ)⁻¹) ^ m.natAbs) := by
  set r : ℝ := (q : ℝ)⁻¹
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hr0 : 0 ≤ r := inv_nonneg.mpr (by linarith)
  have hr1 : r < 1 := by rw [inv_lt_one_iff₀]; right; linarith
  let g₁ : ℕ → (Fin 2 → ℝ) → ℂ := fun k θ => ((r : ℂ) ^ k) * expDiff (k + m) θ
  let g₂ : ℕ → (Fin 2 → ℝ) → ℂ := fun k θ =>
    ((r : ℂ) ^ (k + 1)) * expDiff (-((k + 1 : ℕ) : ℤ) + m) θ
  have hlim : ∀ θ, HasSum (fun k => g₁ k θ + g₂ k θ) (rankTwoPoissonShift q m θ) := fun θ => by
    have hs := (complex_poisson_hasSum hr0 hr1 (θ 0 - θ 1)).mul_right (expDiff m θ)
    rw [show ((1 - r ^ 2 : ℝ) : ℂ) /
        ((‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * ((θ 0 - θ 1 : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) *
        expDiff m θ = rankTwoPoissonShift q m θ by
      unfold rankTwoPoissonShift plancherelKernel plancherelFactor
      rw [archStrictPairs_two, Finset.prod_singleton, div_eq_mul_inv]
      simp only [r, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sub]] at hs
    refine hs.congr_fun fun k => ?_; dsimp only [g₁, g₂]; unfold expDiff; symm
    rw [add_mul, mul_assoc ((r : ℂ) ^ k), mul_assoc ((r : ℂ) ^ (k + 1)),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> (congr 1; push_cast; ring)
  have hhas : HasSum (fun k => ∫ θ in torusAngleCube 2, (g₁ k θ + g₂ k θ))
      (∫ θ in torusAngleCube 2, rankTwoPoissonShift q m θ) := by
    have : IsFiniteMeasure (volume.restrict (torusAngleCube 2)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    refine MeasureTheory.hasSum_integral_of_dominated_convergence (fun k _ => r ^ k + r ^ (k + 1))
      (fun _ => ((continuous_const.mul (continuous_expDiff _)).add
        (continuous_const.mul (continuous_expDiff _))).aestronglyMeasurable)
      (fun _ => Filter.Eventually.of_forall fun _ => le_trans (norm_add_le _ _) (by
        dsimp only [g₁, g₂]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, norm_expDiff, mul_one,
          norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, norm_expDiff, mul_one]))
      (Filter.Eventually.of_forall fun _ => (summable_geometric_of_lt_one hr0 hr1).add
        ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective))
      (integrable_const _) (Filter.Eventually.of_forall hlim)
  let t : ℕ → ℂ := fun k =>
    (if (k : ℤ) + m = 0 then ((2 * Real.pi : ℂ) ^ 2) * (r : ℂ) ^ k else 0) +
    (if -((k + 1 : ℕ) : ℤ) + m = 0 then ((2 * Real.pi : ℂ) ^ 2) * (r : ℂ) ^ (k + 1) else 0)
  have hterm : ∀ k : ℕ, t k = ∫ θ in torusAngleCube 2, (g₁ k θ + g₂ k θ) := fun k => by
    symm
    have h1 : IntegrableOn (g₁ k) (torusAngleCube 2) volume :=
      integrableOn_cube (continuous_const.mul (continuous_expDiff _))
    have h2 : IntegrableOn (g₂ k) (torusAngleCube 2) volume :=
      integrableOn_cube (continuous_const.mul (continuous_expDiff _))
    rw [MeasureTheory.integral_add h1 h2]; dsimp only [t, g₁, g₂]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_torusAngleCube_two_expDiff, integral_torusAngleCube_two_expDiff]
    split_ifs <;> ring
  let a : ℕ := if 0 < m then (m - 1).toNat else (-m).toNat
  have ht : HasSum t (((2 * Real.pi : ℂ) ^ 2) * (((q : ℂ)⁻¹) ^ m.natAbs)) := by
    rw [show ((q : ℂ)⁻¹) = (r : ℂ) by simp [r]]
    have hs := hasSum_single (b := a) (f := t) fun k hk => by
      dsimp only [t, a] at hk ⊢; by_cases hm : 0 < m <;>
        (simp only [hm, ↓reduceIte] at hk; rw [ite_eq_right (by omega), ite_eq_right (by omega),
          add_zero])
    rwa [show t a = ((2 * Real.pi : ℂ) ^ 2) * (r : ℂ) ^ m.natAbs by
      dsimp only [t, a]; by_cases hm : 0 < m <;> simp only [hm, ↓reduceIte]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add,
          show (m - 1).toNat + 1 = m.natAbs by omega]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero,
          show (-m).toNat = m.natAbs by omega]] at hs
  exact (hhas.congr_fun hterm).unique ht

private lemma integral_rankTwo_satoTate_kernel_mul_exp {q : ℕ} (hq : 2 ≤ q) (m : ℤ) :
    ∫ θ in torusAngleCube 2, ((1 - ((q : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) * (satoTateDensity 2 θ : ℂ) *
        (plancherelKernel 2 q θ : ℂ) * expDiff m θ =
      (2 * ((q : ℂ)⁻¹) ^ m.natAbs - ((q : ℂ)⁻¹) ^ (m + 1).natAbs -
        ((q : ℂ)⁻¹) ^ (m - 1).natAbs) / 2 := by
  have h2pi : (2 * (Real.pi : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  simp_rw [show ∀ θ : Fin 2 → ℝ, ((1 - ((q : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) * (satoTateDensity 2 θ : ℂ) *
        (plancherelKernel 2 q θ : ℂ) * expDiff m θ =
      (((2 * Real.pi : ℂ) ^ 2)⁻¹ / 2) * (2 * rankTwoPoissonShift q m θ -
        rankTwoPoissonShift q (m + 1) θ - rankTwoPoissonShift q (m - 1) θ) from fun θ => by
    rw [satoTateDensity_rankTwo_complex]; unfold rankTwoPoissonShift
    rw [show expDiff (m + 1) θ = expDiff 1 θ * expDiff m θ by rw [expDiff_mul, add_comm],
      show expDiff (m - 1) θ = expDiff (-1) θ * expDiff m θ by rw [expDiff_mul]; congr 1; ring]
    ring]
  rw [MeasureTheory.integral_const_mul,
    integral_linearComb_three (integrableOn_rankTwoPoissonShift hq m)
      (integrableOn_rankTwoPoissonShift hq (m + 1)) (integrableOn_rankTwoPoissonShift hq (m - 1)),
    integral_rankTwoPoissonShift hq m, integral_rankTwoPoissonShift hq (m + 1),
    integral_rankTwoPoissonShift hq (m - 1)]
  field_simp [h2pi]

/-- Exact Macdonald--Serre rank-two Plancherel normalization constant `Z_2(q) = q / (q + 1)`. -/
theorem plancherelNormConst_rankTwo {q : ℕ} (hq : 2 ≤ q) :
    plancherelNormConst 2 q = (q : ℝ) / ((q : ℝ) + 1) := by
  set r : ℝ := (q : ℝ)⁻¹; have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1mr : 1 - r ≠ 0 := (one_sub_inv_pos hq).ne'
  have h0 := integral_rankTwo_satoTate_kernel_mul_exp hq 0
  simp only [expDiff, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Int.natAbs_zero,
    pow_zero, zero_add, Int.natAbs_one, pow_one, zero_sub, Int.natAbs_neg] at h0
  have hreal : (1 - r ^ 2) * plancherelNormConst 2 q = 1 - r := Complex.ofReal_injective <| by
    rw [Complex.ofReal_mul]; unfold plancherelNormConst
    rw [← integral_complex_ofReal, ← MeasureTheory.integral_const_mul,
      show (fun θ => ((1 - r ^ 2 : ℝ) : ℂ) * ((satoTateDensity 2 θ * plancherelKernel 2 q θ : ℝ)
        : ℂ)) = fun θ => ((1 - ((q : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) * (satoTateDensity 2 θ : ℂ) *
        (plancherelKernel 2 q θ : ℂ) from funext fun _ => by rw [Complex.ofReal_mul]; ring, h0]
    push_cast [r]; ring
  rw [eq_inv_of_mul_eq_one_right (mul_left_cancel₀ h1mr (by nlinarith : (1 - r) * ((1 + r) *
    plancherelNormConst 2 q) = (1 - r) * 1))]
  dsimp only [r]; field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) + 1 ≠ 0 by linarith]

/-- Exact rank-two Sato--Tate and Plancherel expectations of `f(z) = z 0 * star (z 1)`. -/
theorem rankTwo_adjointChar_satoTate_and_plancherel {q : ℕ} (hq : 2 ≤ q) :
    let f : (Fin 2 → ℂ) → ℂ := fun z => z 0 * star (z 1)
    satoTateExpect 2 f = -(1 / 2 : ℂ) ∧ plancherelExpect 2 q f = -((1 - ((q : ℂ)⁻¹)) / 2) ∧
      plancherelExpect 2 q f - satoTateExpect 2 f = (2 * (q : ℂ))⁻¹ := by
  intro f; set r : ℝ := (q : ℝ)⁻¹; have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast (show (q : ℝ) ≠ 0 by linarith)
  have h2pi : (2 * (Real.pi : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have hf_t : ∀ θ, f (torusUnitCircle 2 θ) = expDiff 1 θ := fun θ => by
    dsimp only [f, torusUnitCircle]; unfold expDiff
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]; congr 1; push_cast; ring
  have hST : satoTateExpect 2 f = -(1 / 2 : ℂ) := by
    unfold satoTateExpect
    simp_rw [show ∀ θ, (satoTateDensity 2 θ : ℂ) * f (torusUnitCircle 2 θ) =
        (((2 * Real.pi : ℂ) ^ 2)⁻¹ / 2) * (2 * expDiff 1 θ - expDiff 2 θ - expDiff 0 θ) from
        fun θ => by rw [satoTateDensity_rankTwo_complex, hf_t, show expDiff 2 θ = expDiff 1 θ *
        expDiff 1 θ by rw [expDiff_mul]; rfl, show expDiff 0 θ = expDiff (-1) θ * expDiff 1 θ
        by rw [expDiff_mul]; norm_num]; ring]
    rw [MeasureTheory.integral_const_mul, integral_linearComb_three
      (integrableOn_cube (continuous_expDiff 1)) (integrableOn_cube (continuous_expDiff 2))
      (integrableOn_cube (continuous_expDiff 0)), integral_torusAngleCube_two_expDiff 1,
      integral_torusAngleCube_two_expDiff 2, integral_torusAngleCube_two_expDiff 0]
    simp only [one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero]; field_simp [h2pi]; ring
  have hPl : plancherelExpect 2 q f = -((1 - ((q : ℂ)⁻¹)) / 2) := by
    have hZ_inv : ((plancherelNormConst 2 q)⁻¹ : ℝ) = 1 + r := by
      rw [plancherelNormConst_rankTwo hq]; dsimp only [r]
      field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) + 1 ≠ 0 by linarith]
    have h1 := integral_rankTwo_satoTate_kernel_mul_exp hq 1
    rw [show ((1 : ℤ) + 1).natAbs = 2 from rfl, show ((1 : ℤ) - 1).natAbs = 0 from rfl,
      Int.natAbs_one, pow_one, pow_zero] at h1
    have hmul : (1 - (r : ℂ)) * plancherelExpect 2 q f = (1 - (r : ℂ)) * (-((1 - (r : ℂ)) / 2)) :=
      by unfold plancherelExpect; rw [← MeasureTheory.integral_const_mul, show (fun θ =>
        (1 - (r : ℂ)) * ((plancherelDensity 2 q θ : ℂ) * f (torusUnitCircle 2 θ))) = fun θ =>
        ((1 - ((q : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) * (satoTateDensity 2 θ : ℂ) *
          (plancherelKernel 2 q θ : ℂ) * expDiff 1 θ from funext fun θ => by
            unfold plancherelDensity; rw [hZ_inv, hf_t]; push_cast [r]; ring, h1]
         push_cast [r]; ring
    simpa only [r, Complex.ofReal_inv, Complex.ofReal_natCast] using
      mul_left_cancel₀ (by exact_mod_cast (one_sub_inv_pos hq).ne') hmul
  exact ⟨hST, hPl, by rw [hST, hPl]; field_simp [hqc]; ring⟩

/-! ### 4. Archimedean Weyl Growth and Quantitative Split-Prime Satake Equidistribution -/

/-- Dominant weight wall-gap predicate: `μ i - μ j ≥ m * (j - i)` for all `i < j`. -/
@[expose] def IsWeightWallGap {n : ℕ} (μ : Fin n → ℤ) (m : ℕ) : Prop :=
  ∀ ⦃i j : Fin n⦄, i < j → (m : ℤ) * ((j : ℤ) - (i : ℤ)) ≤ μ i - μ j

/-- Quantitative Weyl dimension lower bound: `(m + 1)^(n.choose 2) ≤ archWeylDimRat μ`. -/
theorem archWeylDimRat_ge_pow_choose {n : ℕ} {μ : Fin n → ℤ} {m : ℕ}
    (hgap : IsWeightWallGap μ m) : ((m + 1 : ℚ) ^ (n.choose 2)) ≤ archWeylDimRat μ := by
  rw [(archWeylDimRat_forms μ).2, ← card_archStrictPairs n, ← Finset.prod_const]
  refine prod_le_prod_of_nonneg (archStrictPairs n) (fun _ _ => by positivity) fun p hp => ?_
  have hlt : p.1 < p.2 := mem_archStrictPairs.mp hp
  have hd : (0 : ℚ) < (p.2 : ℚ) - (p.1 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have hg : (m : ℚ) * ((p.2 : ℚ) - (p.1 : ℚ)) ≤ (μ p.1 - μ p.2 : ℚ) := by exact_mod_cast hgap hlt
  rw [le_div_iff₀ hd]; linarith

/-- Uniform Harish-Chandra / Weyl character bound on regular unit-circle torus elements:
`‖χ_μ(e^{iθ})‖ ≤ n! / ‖A_{δ_n}(e^{iθ})‖` independently of `μ`. -/
theorem norm_torusWeylChar_le_factorial_div_denom {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ)
    (hreg : torusWeylAlternator (torusWeylStaircase n) θ ≠ 0) :
    ‖torusWeylChar μ θ‖ ≤
      (Nat.factorial n : ℝ) / ‖torusWeylAlternator (torusWeylStaircase n) θ‖ := by
  unfold torusWeylChar; rw [norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_pos_iff.mpr hreg).le
  unfold torusWeylAlternator
  refine le_trans (norm_sum_le _ _) ?_
  have h1 : ∀ w : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign w : ℤ) : ℂ) * ∏ k : Fin n,
      Complex.exp (Complex.I * ((μ (w k) + torusWeylStaircase n (w k) : ℤ) : ℂ) * (θ k : ℂ))‖ = 1 :=
    fun w => by
      rw [norm_mul, norm_perm_sign_eq_one, one_mul, norm_prod]
      exact Finset.prod_eq_one fun k _ => by
        rw [show Complex.I * ((μ (w k) + torusWeylStaircase n (w k) : ℤ) : ℂ) * (θ k : ℂ) =
            ((((μ (w k) + torusWeylStaircase n (w k)) : ℝ) * θ k : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  simp_rw [h1]; simp [Fintype.card_perm]

/-- Quantitative archimedean character-to-dimension decay as wall gap `m` grows. -/
theorem norm_torusWeylChar_div_weylDim_le {n : ℕ} {μ : Fin n → ℤ} {m : ℕ}
    (hgap : IsWeightWallGap μ m) (θ : Fin n → ℝ)
    (hreg : torusWeylAlternator (torusWeylStaircase n) θ ≠ 0) :
    ‖torusWeylChar μ θ‖ / (archWeylDimRat μ : ℝ) ≤
      (Nat.factorial n : ℝ) /
        (‖torusWeylAlternator (torusWeylStaircase n) θ‖ * ((m + 1 : ℝ) ^ (n.choose 2))) := by
  have hdim_ge : ((m + 1 : ℝ) ^ (n.choose 2)) ≤ (archWeylDimRat μ : ℝ) := by
    exact_mod_cast archWeylDimRat_ge_pow_choose hgap
  have hpow : (0 : ℝ) < ((m + 1 : ℝ) ^ (n.choose 2)) := by positivity
  have hden : 0 < ‖torusWeylAlternator (torusWeylStaircase n) θ‖ := norm_pos_iff.mpr hreg
  refine le_trans (div_le_div_of_nonneg_right (norm_torusWeylChar_le_factorial_div_denom μ θ hreg)
    (lt_of_lt_of_le hpow hdim_ge).le) ?_
  rw [div_div]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hden hpow)
    (mul_le_mul_of_nonneg_left hdim_ge hden.le)

/-- Exact algebraic trace-formula discrepancy identity between empirical and Plancherel
expectations. -/
theorem empiricalExpect_sub_plancherelExpect_eq {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalDatum n ι) (hW : D.totalWeight ≠ 0) (f : (Fin n → ℂ) → ℂ)
    (M : ℝ) (E_f E_1 : ℂ) (hTf : ∑ j : ι, (D.mult j : ℂ) * f (D.satake j) =
      (M : ℂ) * plancherelExpect n D.primeNorm f + E_f)
    (hT1 : (D.totalWeight : ℂ) = (M : ℂ) + E_1) :
    D.empiricalExpect f - plancherelExpect n D.primeNorm f =
      (E_f - plancherelExpect n D.primeNorm f * E_1) / (D.totalWeight : ℂ) := by
  unfold SplitSatakeEmpiricalMeasure.empiricalExpect
  have hWc : (D.totalWeight : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW
  rw [hTf, show (M : ℂ) = (D.totalWeight : ℂ) - E_1 from eq_sub_of_add_eq hT1.symm]
  field_simp [hWc]; ring

/-- Quantitative Plancherel discrepancy bound from trace-formula orbital errors. -/
theorem norm_empiricalExpect_sub_plancherelExpect_le {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalDatum n ι) (hq : 2 ≤ D.primeNorm) (hW : 0 < D.totalWeight)
    {f : (Fin n → ℂ) → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ θ ∈ torusAngleCube n, ‖f (torusUnitCircle n θ)‖ ≤ B)
    (M : ℝ) (E_f E_1 : ℂ) {ε_f ε_1 : ℝ}
    (hTf : ∑ j : ι, (D.mult j : ℂ) * f (D.satake j) =
      (M : ℂ) * plancherelExpect n D.primeNorm f + E_f)
    (hT1 : (D.totalWeight : ℂ) = (M : ℂ) + E_1) (hEf : ‖E_f‖ ≤ ε_f) (hE1 : ‖E_1‖ ≤ ε_1) :
    ‖D.empiricalExpect f - plancherelExpect n D.primeNorm f‖ ≤ (ε_f + B * ε_1) / D.totalWeight := by
  rw [empiricalExpect_sub_plancherelExpect_eq D hW.ne' f M E_f E_1 hTf hT1, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hW.le]
  refine div_le_div_of_nonneg_right ?_ hW.le
  have hPlB := norm_plancherelExpect_le n hq hf hB
  exact le_trans (norm_sub_le _ _) (by
    rw [norm_mul]
    exact add_le_add hEf (mul_le_mul hPlB hE1 (norm_nonneg _) (le_trans (norm_nonneg _) hPlB)))

/-- **Quantitative Split-Prime Satake Equidistribution Rate on Definite `U(n)`** (Serre 1997;
Shin--Templier 2016). -/
theorem definiteUnitary_satake_equidistribution_rate {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalDatum n ι) (hAdm : D.IsAdmissible) {m : ℕ}
    (hgap : IsWeightWallGap D.weight m) {f : (Fin n → ℂ) → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ θ ∈ torusAngleCube n, ‖f (torusUnitCircle n θ)‖ ≤ B)
    {vol : ℝ} (hvol : 0 < vol) (E_f E_1 : ℂ) {ε_f ε_1 : ℝ}
    (hTf : ∑ j : ι, (D.mult j : ℂ) * f (D.satake j) =
      ((vol * (archWeylDimRat D.weight : ℝ) : ℝ) : ℂ) * plancherelExpect n D.primeNorm f + E_f)
    (hT1 : (D.totalWeight : ℂ) = ((vol * (archWeylDimRat D.weight : ℝ) : ℝ) : ℂ) + E_1)
    (hEf : ‖E_f‖ ≤ ε_f) (hE1 : ‖E_1‖ ≤ ε_1)
    (hdom : ε_1 < vol * ((m + 1 : ℝ) ^ (n.choose 2))) :
    ‖D.empiricalExpect f - plancherelExpect n D.primeNorm f‖ ≤
        (ε_f + B * ε_1) / (vol * ((m + 1 : ℝ) ^ (n.choose 2)) - ε_1) ∧
      ‖D.empiricalExpect f - satoTateExpect n f‖ ≤
        (ε_f + B * ε_1) / (vol * ((m + 1 : ℝ) ^ (n.choose 2)) - ε_1) +
          B * plancherelToSatoTateRate n D.primeNorm := by
  rcases hAdm with ⟨hq, _, _, _, hW_pos⟩
  have hdim_ge : ((m + 1 : ℝ) ^ (n.choose 2)) ≤ (archWeylDimRat D.weight : ℝ) := by
    exact_mod_cast archWeylDimRat_ge_pow_choose hgap
  have hW_ge : vol * ((m + 1 : ℝ) ^ (n.choose 2)) - ε_1 ≤ D.totalWeight := by
    have hre : D.totalWeight = vol * (archWeylDimRat D.weight : ℝ) + E_1.re := by
      simpa only [Complex.ofReal_re, Complex.add_re] using congrArg Complex.re hT1
    have hM := mul_le_mul_of_nonneg_left hdim_ge hvol.le
    have hE1_re : -ε_1 ≤ E_1.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm E_1)).1]
    linarith
  have hPl : ‖D.empiricalExpect f - plancherelExpect n D.primeNorm f‖ ≤
      (ε_f + B * ε_1) / (vol * ((m + 1 : ℝ) ^ (n.choose 2)) - ε_1) :=
    le_trans (norm_empiricalExpect_sub_plancherelExpect_le D hq hW_pos hf hB
        (vol * (archWeylDimRat D.weight : ℝ)) E_f E_1 hTf hT1 hEf hE1)
      (div_le_div_of_nonneg_left (add_nonneg (le_trans (norm_nonneg _) hEf)
        (mul_nonneg (le_trans (norm_nonneg _) (norm_plancherelExpect_le n hq hf hB))
          (le_trans (norm_nonneg _) hE1))) (sub_pos.mpr hdom) hW_ge)
  refine ⟨hPl, ?_⟩
  rw [show D.empiricalExpect f - satoTateExpect n f =
      (D.empiricalExpect f - plancherelExpect n D.primeNorm f) +
        (plancherelExpect n D.primeNorm f - satoTateExpect n f) by ring]
  exact le_trans (norm_add_le _ _)
    (add_le_add hPl (norm_plancherelExpect_sub_satoTateExpect_le n hq hf hB))

/-- Neat-level specialization of `definiteUnitary_satake_equidistribution_rate` (`E_1 = 0`). -/
theorem definiteUnitary_satake_equidistribution_neat_rate {n : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalDatum n ι) (hAdm : D.IsAdmissible) {m : ℕ}
    (hgap : IsWeightWallGap D.weight m) {f : (Fin n → ℂ) → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ θ ∈ torusAngleCube n, ‖f (torusUnitCircle n θ)‖ ≤ B)
    {vol : ℝ} (hvol : 0 < vol) (E_f : ℂ) {ε_f : ℝ}
    (hTf : ∑ j : ι, (D.mult j : ℂ) * f (D.satake j) =
      ((vol * (archWeylDimRat D.weight : ℝ) : ℝ) : ℂ) * plancherelExpect n D.primeNorm f + E_f)
    (hT1 : D.totalWeight = vol * (archWeylDimRat D.weight : ℝ)) (hEf : ‖E_f‖ ≤ ε_f) :
    ‖D.empiricalExpect f - plancherelExpect n D.primeNorm f‖ ≤
        ε_f / (vol * ((m + 1 : ℝ) ^ (n.choose 2))) ∧
      ‖D.empiricalExpect f - satoTateExpect n f‖ ≤
        ε_f / (vol * ((m + 1 : ℝ) ^ (n.choose 2))) +
          B * plancherelToSatoTateRate n D.primeNorm := by
  simpa only [mul_zero, add_zero, sub_zero] using
    definiteUnitary_satake_equidistribution_rate D hAdm hgap hf hB hvol E_f 0
      (ε_f := ε_f) (ε_1 := 0) hTf (by simp [hT1]) hEf (by simp) (by positivity)

/-- Asymptotic Plancherel equidistribution at fixed `q ≥ 2` as level or weight grows. -/
theorem definiteUnitary_satake_equidistribution_tendsto_plancherel {n q : ℕ}
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] (D : ∀ k, SplitSatakeEmpiricalDatum n (ι k))
    (hq_eq : ∀ k, (D k).primeNorm = q) (hAdm : ∀ k, (D k).IsAdmissible) (m : ℕ → ℕ)
    (hgap : ∀ k, IsWeightWallGap (D k).weight (m k)) {f : (Fin n → ℂ) → ℂ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ θ ∈ torusAngleCube n, ‖f (torusUnitCircle n θ)‖ ≤ B) (vol : ℕ → ℝ)
    (hvol : ∀ k, 0 < vol k) (E_f E_1 : ℕ → ℂ) (ε_f ε_1 : ℕ → ℝ)
    (hTf : ∀ k, ∑ j : ι k, ((D k).mult j : ℂ) * f ((D k).satake j) =
      ((vol k * (archWeylDimRat (D k).weight : ℝ) : ℝ) : ℂ) * plancherelExpect n q f + E_f k)
    (hT1 : ∀ k, ((D k).totalWeight : ℂ) = ((vol k * (archWeylDimRat (D k).weight : ℝ) : ℝ) : ℂ) +
      E_1 k) (hEf : ∀ k, ‖E_f k‖ ≤ ε_f k) (hE1 : ∀ k, ‖E_1 k‖ ≤ ε_1 k)
    (hdom : ∀ k, ε_1 k < vol k * ((m k + 1 : ℝ) ^ (n.choose 2)))
    (hrate : Filter.Tendsto (fun k => (ε_f k + B * ε_1 k) /
      (vol k * ((m k + 1 : ℝ) ^ (n.choose 2)) - ε_1 k)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => (D k).empiricalExpect f) Filter.atTop (𝓝 (plancherelExpect n q f)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _) (fun k => by
    simpa only [hq_eq k] using (definiteUnitary_satake_equidistribution_rate (D k) (hAdm k)
      (hgap k) hf hB (hvol k) (E_f k) (E_1 k) (by simpa only [hq_eq k] using hTf k) (hT1 k)
      (hEf k) (hE1 k) (hdom k)).1) hrate

/-- Joint asymptotic Sato--Tate equidistribution as level/weight grows and `q_k → ∞`. -/
theorem definiteUnitary_satake_equidistribution_tendsto_satoTate {n : ℕ}
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] (D : ∀ k, SplitSatakeEmpiricalDatum n (ι k))
    (hAdm : ∀ k, (D k).IsAdmissible) (m : ℕ → ℕ) (hgap : ∀ k, IsWeightWallGap (D k).weight (m k))
    {f : (Fin n → ℂ) → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ θ ∈ torusAngleCube n, ‖f (torusUnitCircle n θ)‖ ≤ B) (vol : ℕ → ℝ)
    (hvol : ∀ k, 0 < vol k) (E_f E_1 : ℕ → ℂ) (ε_f ε_1 : ℕ → ℝ)
    (hTf : ∀ k, ∑ j : ι k, ((D k).mult j : ℂ) * f ((D k).satake j) =
      ((vol k * (archWeylDimRat (D k).weight : ℝ) : ℝ) : ℂ) *
        plancherelExpect n (D k).primeNorm f + E_f k)
    (hT1 : ∀ k, ((D k).totalWeight : ℂ) = ((vol k * (archWeylDimRat (D k).weight : ℝ) : ℝ) : ℂ) +
      E_1 k) (hEf : ∀ k, ‖E_f k‖ ≤ ε_f k) (hE1 : ∀ k, ‖E_1 k‖ ≤ ε_1 k)
    (hdom : ∀ k, ε_1 k < vol k * ((m k + 1 : ℝ) ^ (n.choose 2)))
    (hrate : Filter.Tendsto (fun k => (ε_f k + B * ε_1 k) /
      (vol k * ((m k + 1 : ℝ) ^ (n.choose 2)) - ε_1 k)) Filter.atTop (𝓝 0))
    (hq_top : Filter.Tendsto (fun k => (D k).primeNorm) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k => (D k).empiricalExpect f) Filter.atTop (𝓝 (satoTateExpect n f)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _) (fun k =>
    (definiteUnitary_satake_equidistribution_rate (D k) (hAdm k) (hgap k) hf hB (hvol k)
      (E_f k) (E_1 k) (hTf k) (hT1 k) (hEf k) (hE1 k) (hdom k)).2)
    (by
      simpa only [Function.comp_apply, mul_zero, add_zero] using hrate.add
        ((tendsto_const_nhds (x := B)).mul ((tendsto_plancherelToSatoTateRate n).comp hq_top)))

/-! ### 5. Concrete Ground Evaluations and Drop-One Sharpness Counterexamples -/

/-- Rank-one evaluation: `satoTateDensity 1 θ = (2π)⁻¹`, `plancherelKernel 1 q θ = 1`,
`plancherelDensity 1 q θ = satoTateDensity 1 θ`, and `plancherelToSatoTateRate 1 q = 0`. -/
theorem rankOne_satoTate_eq_plancherel (q : ℕ) (θ : Fin 1 → ℝ) :
    satoTateDensity 1 θ = (2 * Real.pi)⁻¹ ∧ plancherelKernel 1 q θ = 1 ∧
      plancherelDensity 1 q θ = satoTateDensity 1 θ ∧ plancherelToSatoTateRate 1 q = 0 := by
  have hp : archStrictPairs 1 = ∅ := by
    ext ⟨a, b⟩; rw [mem_archStrictPairs]; fin_cases a; fin_cases b; decide
  have hK : ∀ φ : Fin 1 → ℝ, plancherelKernel 1 q φ = 1 := fun _ => by
    unfold plancherelKernel; rw [hp, Finset.prod_empty]
  have hZ : plancherelNormConst 1 q = 1 := by
    unfold plancherelNormConst; simp_rw [hK, mul_one]; exact integral_satoTateDensity_eq_one 1
  exact ⟨by unfold satoTateDensity; rw [torusWeylAlternator_staircase_eq_archWeylAlternator,
      archWeylAlternator_staircase_eq_prod, hp, Finset.prod_empty, norm_one, one_pow,
      Nat.factorial_one, Nat.cast_one, one_mul, pow_one, one_div],
    hK θ, by unfold plancherelDensity; rw [hZ, inv_one, one_mul, hK θ, mul_one],
    by unfold plancherelToSatoTateRate; norm_num⟩

/-- Rank-two closed evaluation: `Z_2(2) = 2/3`, `Z_2(3) = 3/4`, and `η_2(3) = 3`. -/
theorem rankTwo_plancherel_at_primeNorm_two :
    plancherelNormConst 2 2 = 2 / 3 ∧ plancherelNormConst 2 3 = 3 / 4 ∧
      plancherelToSatoTateRate 2 3 = 3 :=
  ⟨by rw [plancherelNormConst_rankTwo (by norm_num)]; norm_num,
   by rw [plancherelNormConst_rankTwo (by norm_num)]; norm_num,
   by unfold plancherelToSatoTateRate; norm_num⟩

/-- Rank-three staircase evaluation: `λ = (4, 2, 0)` attains `archWeylDimRat = 27 = 3^3`. -/
theorem rankThree_staircase_weylDim_eval :
    Antitone (![4, 2, 0] : Fin 3 → ℤ) ∧ IsWeightWallGap (![4, 2, 0] : Fin 3 → ℤ) 2 ∧
      archWeylDimRat (![4, 2, 0] : Fin 3 → ℤ) = 27 ∧ ((2 + 1 : ℚ) ^ (Nat.choose 3 2)) = 27 := by
  have hp : archStrictPairs 3 = {(0, 1), (0, 2), (1, 2)} := by
    ext ⟨a, b⟩; rw [mem_archStrictPairs]; fin_cases a <;> fin_cases b <;> decide
  exact ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all,
    by rw [(archWeylDimRat_forms _).2, hp]; norm_num, by norm_num [Nat.choose]⟩

/-- Closed rank-two tempered empirical Satake evaluation at `q = 3, N = 5, λ = (2, 0)`. -/
theorem rankTwo_twoPoint_empiricalExpect_eval :
    let D : SplitSatakeEmpiricalDatum 2 (Fin 2) :=
      ⟨3, 5, ![2, 0], fun _ => 3, ![![1, -1], ![Complex.I, -Complex.I]]⟩
    let f : (Fin 2 → ℂ) → ℂ := fun z => z 0 * star (z 1)
    D.IsAdmissible ∧ D.IsTempered ∧ D.totalWeight = 6 ∧ D.empiricalExpect f = -1 ∧
      ‖D.empiricalExpect f - plancherelExpect 2 3 f‖ = 2 / 3 ∧
      ‖D.empiricalExpect f - satoTateExpect 2 f‖ = 1 / 2 := by
  intro D f
  have hW : D.totalWeight = 6 := by rw [D.totalWeight_eq, Fin.sum_univ_two]; norm_num [D]
  have hemp : D.empiricalExpect f = -1 := by
    rw [D.empiricalExpect_eq, hW, Fin.sum_univ_two]; dsimp only [D, f]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_neg,
      Complex.star_def, Complex.conj_I]; norm_num [Complex.I_mul_I]
  have hpair := rankTwo_adjointChar_satoTate_and_plancherel (q := 3) (by norm_num)
  exact ⟨⟨by norm_num [D], by norm_num [D], fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [D], fun _ => by norm_num [D], by linarith⟩,
    fun j k => by fin_cases j <;> fin_cases k <;> simp [D], hW, hemp,
    by rw [hemp, hpair.2.1, show (-1 : ℂ) - -((1 - (((3 : ℕ) : ℂ)⁻¹)) / 2) = -((2 / 3 : ℝ) : ℂ) by
        push_cast; ring, norm_neg, Complex.norm_real, Real.norm_eq_abs]; norm_num,
    by rw [hemp, hpair.1, show (-1 : ℂ) - -(1 / 2 : ℂ) = -((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        norm_neg, Complex.norm_real, Real.norm_eq_abs]; norm_num⟩

/-- Drop-one sharpness (`2 ≤ q`): at `q = 1`, `plancherelFactor 1 0 = 0`. -/
theorem sharpness_plancherelFactor_vanishes_at_primeNorm_one : plancherelFactor 1 0 = 0 := by
  unfold plancherelFactor; simp

/-- Drop-one sharpness (`Antitone` dominance): `archWeylDimRat ![0, 1] = 0`. -/
theorem sharpness_nonDominant_weight_weylDim_zero :
    ¬ Antitone (![0, 1] : Fin 2 → ℤ) ∧ archWeylDimRat (![0, 1] : Fin 2 → ℤ) = 0 :=
  ⟨fun h => by have := h (show (0 : Fin 2) ≤ 1 by decide); norm_num at this,
   by rw [(archWeylDimRat_forms _).2, archStrictPairs_two, Finset.prod_singleton]; norm_num⟩

/-- Drop-one sharpness (`q → ∞`): for fixed `q ≥ 2`, `μ^{Pl}_{2, q}(f) ≠ μ_{ST, 2}(f)`. -/
theorem sharpness_fixed_primeNorm_plancherel_ne_satoTate {q : ℕ} (hq : 2 ≤ q) :
    let f : (Fin 2 → ℂ) → ℂ := fun z => z 0 * star (z 1)
    plancherelExpect 2 q f ≠ satoTateExpect 2 f ∧
      ‖plancherelExpect 2 q f - satoTateExpect 2 f‖ = (2 * (q : ℝ))⁻¹ := by
  intro f
  have hnorm : ‖plancherelExpect 2 q f - satoTateExpect 2 f‖ = (2 * (q : ℝ))⁻¹ := by
    rw [(rankTwo_adjointChar_satoTate_and_plancherel hq).2.2, norm_inv, norm_mul,
      Complex.norm_ofNat, Complex.norm_natCast]
  refine ⟨fun heq => ?_, hnorm⟩
  rw [heq, sub_self, norm_zero] at hnorm
  have : (0 : ℝ) < (2 * (q : ℝ))⁻¹ := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    positivity
  linarith

/-- Drop-one sharpness (`0 < D.totalWeight`): zero weights break `empiricalExpect 1 = 1`. -/
theorem sharpness_zero_totalWeight_empiricalExpect_ne_one (n : ℕ) :
    let D : SplitSatakeEmpiricalDatum n (Fin 1) := ⟨2, 1, 0, 0, fun _ _ => 1⟩
    D.totalWeight = 0 ∧ D.empiricalExpect (fun _ => 1) ≠ satoTateExpect n (fun _ => 1) := by
  intro D; have hW : D.totalWeight = 0 := by rw [D.totalWeight_eq]; simp [D]
  exact ⟨hW, by rw [satoTateExpect_one, D.empiricalExpect_eq, hW]; norm_num⟩

/-- Drop-one sharpness (orbital decay): Dirac mass keeps constant Sato--Tate gap `3 / 2`. -/
theorem sharpness_dirac_empirical_fails_satoTate (q N : ℕ) (lam : Fin 2 → ℤ) :
    let D : SplitSatakeEmpiricalDatum 2 (Fin 1) := ⟨q, N, lam, fun _ => 1, fun _ _ => 1⟩
    let f : (Fin 2 → ℂ) → ℂ := fun z => z 0 * star (z 1)
    ‖D.empiricalExpect f - satoTateExpect 2 f‖ = 3 / 2 := by
  intro D f
  have hemp : D.empiricalExpect f = 1 := by rw [D.empiricalExpect_eq, D.totalWeight_eq]; simp [D, f]
  rw [hemp, (rankTwo_adjointChar_satoTate_and_plancherel (q := 2) (by norm_num)).1,
    show (1 : ℂ) - -(1 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]; norm_num

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
