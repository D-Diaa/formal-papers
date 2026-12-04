module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Rational Dynamical Zeta Functions and Topological Entropy of Markov Shifts

Artin–Mazur periodic-point counts, formal logarithmic and dynamical zeta power series over
commutative `ℚ`-algebras, matrix trace logarithmic and zeta series, the formal Jacobi–Newton
identity, Bowen–Lanford rationality for two-sided topological Markov shifts, explicit full-shift
and golden-mean Fibonacci evaluations, and Parry's topological entropy theorem for irreducible
two-sided topological Markov shifts.

## Main declarations
- `Matrix.traceLogSeries`, `Matrix.traceZetaSeries`, `Matrix.mul_coe_charpolyRev_eq_neg_derivative`,
  `Matrix.logOf_coe_charpolyRev`, `Matrix.traceZetaSeries_mul_coe_charpolyRev`,
  `Matrix.coe_charpolyRev_mul_traceZetaSeries`, `Matrix.isUnit_coe_charpolyRev`.
- `Dynamics.HasFinitePeriodicOrbits`, `Dynamics.periodicOrbitCount`, `Dynamics.artinMazurLog`,
  `Dynamics.artinMazurZeta`, `Dynamics.periodicOrbitCount_congr`, `Dynamics.artinMazurLog_congr`,
  `Dynamics.artinMazurZeta_congr`.
- `Dynamics.artinMazurLog_twoSidedMarkovShift`, `Dynamics.artinMazurZeta_twoSidedMarkovShift`,
  `Dynamics.artinMazurZeta_twoSidedMarkovShift_mul_charpolyRev`,
  `Dynamics.artinMazurZeta_twoSidedMarkovShift_mul_int_charpolyRev`.
- `Dynamics.artinMazurZeta_twoSidedShift_mul`,
  `Dynamics.charpolyRev_transitionMatrix_goldenMeanRel`,
  `Dynamics.artinMazurZeta_goldenMeanRel_mul`, `Dynamics.coeff_artinMazurZeta_goldenMeanRel`.
- `Dynamics.card_isMarkovWord_eq_ruellePartitionFunction`,
  `Dynamics.tendsto_log_card_isMarkovWord_div`, `Dynamics.markovCylEntourage`,
  `Dynamics.hasBasis_uniformity_markovCylEntourage`,
  `Dynamics.coverMincard_markovCylEntourage_succ`,
  `Dynamics.coverEntropyEntourage_markovCylEntourage`,
  `Dynamics.coverEntropy_twoSidedMarkovShift_eq`,
  `Dynamics.coverEntropy_twoSidedMarkovShift_uniform_eq`,
  `Dynamics.coverEntropy_goldenMeanRel`, `Dynamics.coverEntropy_eq_fin_two`.
-/

@[expose] public section

open scoped Matrix PowerSeries Uniformity SetRel ENNReal

namespace Matrix

section TraceZeta

variable {ι κ R : Type*}

/-- The matrix trace logarithmic formal power series
`L^tr_M(X) = ∑_{n ≥ 1} (tr(M^n) / n) X^n ∈ R⟦X⟧` of a square matrix `M` over a commutative
`ℚ`-algebra `R`. -/
noncomputable def traceLogSeries [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (n : ℚ)⁻¹ • (M ^ n).trace

lemma traceLogSeries_def [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) :
    M.traceLogSeries = PowerSeries.mk fun n ↦ if n = 0 then 0 else (n : ℚ)⁻¹ • (M ^ n).trace :=
  rfl

@[simp, grind =]
lemma constantCoeff_traceLogSeries [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) :
    PowerSeries.constantCoeff M.traceLogSeries = 0 := by simp [traceLogSeries_def]

@[simp, grind =]
lemma coeff_traceLogSeries_zero [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) :
    PowerSeries.coeff 0 M.traceLogSeries = 0 := by simp [traceLogSeries_def]

@[simp, grind =]
lemma coeff_traceLogSeries_succ [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) (n : ℕ) :
    PowerSeries.coeff (n + 1) M.traceLogSeries =
      ((n + 1 : ℕ) : ℚ)⁻¹ • (M ^ (n + 1)).trace := by simp [traceLogSeries_def]

/-- Transposition leaves `Matrix.traceLogSeries` unchanged. -/
@[simp]
theorem traceLogSeries_transpose [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) :
    Mᵀ.traceLogSeries = M.traceLogSeries := by
  ext (_ | n)
  · simp
  · simp only [coeff_traceLogSeries_succ, ← Matrix.transpose_pow, Matrix.trace_transpose]

/-- Simultaneous row-and-column relabelling leaves `Matrix.traceLogSeries` unchanged. -/
theorem traceLogSeries_reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommRing R] [Algebra ℚ R] (e : ι ≃ κ) (M : Matrix ι ι R) :
    (Matrix.reindex e e M).traceLogSeries = M.traceLogSeries := by
  have hpow : ∀ n : ℕ, Matrix.reindex e e M ^ n = Matrix.reindex e e (M ^ n) := fun n ↦ by
    induction n with
    | zero => ext i j; simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  ext (_ | n)
  · simp
  · simp only [coeff_traceLogSeries_succ, hpow]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm fun i ↦ (M ^ (n + 1)) i i

/-- The zero matrix has vanishing trace logarithmic series. -/
@[simp]
theorem traceLogSeries_zero [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R] :
    (0 : Matrix ι ι R).traceLogSeries = 0 := by ext (_ | n) <;> simp

/-- The matrix trace zeta formal power series `ζ^tr_M(X) = exp(L^tr_M(X)) ∈ R⟦X⟧` of a square
matrix `M` over a commutative `ℚ`-algebra `R`. -/
noncomputable def traceZetaSeries [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) : R⟦X⟧ :=
  (PowerSeries.exp R).subst M.traceLogSeries

lemma traceZetaSeries_def [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) :
    M.traceZetaSeries = (PowerSeries.exp R).subst M.traceLogSeries := rfl

@[simp, grind =]
lemma constantCoeff_traceZetaSeries [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) :
    PowerSeries.constantCoeff M.traceZetaSeries = 1 :=
  PowerSeries.constantCoeff_subst_exp (constantCoeff_traceLogSeries M)

/-- The formal logarithm `PowerSeries.logOf` of `Matrix.traceZetaSeries M` recovers
`Matrix.traceLogSeries M`. -/
@[simp, grind =]
theorem logOf_traceZetaSeries [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) :
    PowerSeries.logOf M.traceZetaSeries = M.traceLogSeries :=
  PowerSeries.logOf_subst_exp (constantCoeff_traceLogSeries M)

/-- Every matrix trace zeta series `M.traceZetaSeries` has constant coefficient `1` and is
therefore a unit in `R⟦X⟧`. -/
theorem isUnit_traceZetaSeries [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) :
    IsUnit M.traceZetaSeries :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (constantCoeff_traceZetaSeries M ▸ isUnit_one)

/-- Transposition leaves `Matrix.traceZetaSeries` unchanged. -/
@[simp]
theorem traceZetaSeries_transpose [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) :
    Mᵀ.traceZetaSeries = M.traceZetaSeries := by
  rw [traceZetaSeries_def, traceLogSeries_transpose, ← traceZetaSeries_def]

/-- Simultaneous row-and-column relabelling leaves `Matrix.traceZetaSeries` unchanged. -/
theorem traceZetaSeries_reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommRing R] [Algebra ℚ R] (e : ι ≃ κ) (M : Matrix ι ι R) :
    (Matrix.reindex e e M).traceZetaSeries = M.traceZetaSeries := by
  rw [traceZetaSeries_def, traceLogSeries_reindex e M, ← traceZetaSeries_def]

/-- **Formal Logarithmic-Derivative Newton Identity**: for any square matrix `M` over a commutative
ring `R`, `(∑_{n ≥ 0} tr(M^{n+1}) X^n) · det(I - X M) = - d/dX det(I - X M)` in `R⟦X⟧`. -/
theorem mul_coe_charpolyRev_eq_neg_derivative [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) :
    (PowerSeries.mk fun n ↦ (M ^ (n + 1)).trace) * (M.charpolyRev : R⟦X⟧) =
      -PowerSeries.derivative (M.charpolyRev : R⟦X⟧) := by
  ext m
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    map_neg, PowerSeries.coeff_derivative]
  simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe]
  have hnewt := M.mul_coeff_charpolyRev_eq_neg_sum (m + 1)
  have hsum : ∑ x ∈ Finset.range (m + 1), (M ^ (x + 1)).trace * M.charpolyRev.coeff (m - x) =
      ∑ j ∈ Finset.range (m + 1), M.charpolyRev.coeff (m + 1 - (j + 1)) * (M ^ (j + 1)).trace :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ_eq_sub, mul_comm]
  change ∑ x ∈ Finset.range (m + 1), (M ^ (x + 1)).trace * M.charpolyRev.coeff (m - x) = _
  rw [hsum]
  rw [Nat.cast_add, Nat.cast_one] at hnewt
  linear_combination hnewt

/-- **Formal Jacobi Identity**: over any commutative `ℚ`-algebra `R`, the formal logarithm of the
reciprocal characteristic polynomial `det(I - X M)` equals `-M.traceLogSeries`. -/
theorem logOf_coe_charpolyRev [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (M : Matrix ι ι R) :
    PowerSeries.logOf (M.charpolyRev : R⟦X⟧) = -M.traceLogSeries := by
  have hc : PowerSeries.constantCoeff (M.charpolyRev : R⟦X⟧) = 1 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, eval_charpolyRev]
  have hmk : -M.traceLogSeries = PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • -(M ^ n).trace := by
    ext (_ | n) <;> simp [traceLogSeries_def]
  rw [hmk, PowerSeries.logOf_eq_mk_iff hc]
  have hneg : (PowerSeries.mk fun n ↦ -(M ^ (n + 1)).trace) =
      -(PowerSeries.mk fun n ↦ (M ^ (n + 1)).trace) := by ext n; simp
  rw [hneg, neg_mul, mul_coe_charpolyRev_eq_neg_derivative, neg_neg]

/-- **Matrix Bowen–Lanford Rationality Identity**: over any commutative `ℚ`-algebra `R`,
`M.traceZetaSeries * det(I - X M) = 1` in `R⟦X⟧`. -/
theorem traceZetaSeries_mul_coe_charpolyRev [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (M : Matrix ι ι R) :
    M.traceZetaSeries * (M.charpolyRev : R⟦X⟧) = 1 := by
  have hc1 : PowerSeries.constantCoeff M.traceZetaSeries = 1 := constantCoeff_traceZetaSeries M
  have hc2 : PowerSeries.constantCoeff (M.charpolyRev : R⟦X⟧) = 1 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, eval_charpolyRev]
  have hcmul : PowerSeries.constantCoeff (M.traceZetaSeries * (M.charpolyRev : R⟦X⟧)) = 1 := by
    rw [map_mul, hc1, hc2, one_mul]
  rw [← PowerSeries.logOf_inj hcmul (map_one _), PowerSeries.logOf_mul hc1 hc2,
    logOf_traceZetaSeries, logOf_coe_charpolyRev, add_neg_cancel, PowerSeries.logOf_one]

/-- Commuted form of `Matrix.traceZetaSeries_mul_coe_charpolyRev`:
`det(I - X M) * M.traceZetaSeries = 1` in `R⟦X⟧`. -/
theorem coe_charpolyRev_mul_traceZetaSeries [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (M : Matrix ι ι R) :
    (M.charpolyRev : R⟦X⟧) * M.traceZetaSeries = 1 := by
  rw [mul_comm, traceZetaSeries_mul_coe_charpolyRev]

/-- Over any commutative ring `R`, the reciprocal characteristic polynomial `det(I - X M)` coerced
into `R⟦X⟧` has constant coefficient `1` and is therefore a unit in `R⟦X⟧`. -/
theorem isUnit_coe_charpolyRev [Fintype ι] [DecidableEq ι] [CommRing R] (M : Matrix ι ι R) :
    IsUnit (M.charpolyRev : R⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, eval_charpolyRev]
  exact isUnit_one

/-- Over any commutative ring `R`, the reciprocal characteristic polynomial of the all-ones matrix
on a finite index type `ι` equals `1 - |ι| X`. -/
theorem charpolyRev_ones [Fintype ι] [DecidableEq ι] [CommRing R] :
    (Matrix.of (fun _ _ ↦ (1 : R)) : Matrix ι ι R).charpolyRev =
      1 - Polynomial.C (Fintype.card ι : R) * Polynomial.X := by
  let col : Matrix ι Unit R := Matrix.of fun _ _ ↦ 1
  let row : Matrix Unit ι R := Matrix.of fun _ _ ↦ 1
  have hmul1 : col * row = Matrix.of fun _ _ : ι ↦ (1 : R) := by
    ext i j; simp [col, row, Matrix.mul_apply]
  have hmul2 : row * col = Matrix.diagonal fun _ : Unit ↦ (Fintype.card ι : R) := by
    ext ⟨⟩ ⟨⟩; simp [col, row, Matrix.mul_apply]
  rw [← hmul1, Matrix.charpolyRev_mul_comm, hmul2, Matrix.charpolyRev_diagonal]
  simp

end TraceZeta

end Matrix

namespace Dynamics

section ArtinMazurDefs

variable {X Y : Type*}

private lemma semiconj_symm_of_equiv {g₁ : X → X} {g₂ : Y → Y} (e : X ≃ Y)
    (hconj : Function.Semiconj e g₁ g₂) : Function.Semiconj e.symm g₂ g₁ := fun z ↦
  e.injective (by rw [e.apply_symm_apply, hconj (e.symm z), e.apply_symm_apply])

private def isPeriodicPtEquiv {g₁ : X → X} {g₂ : Y → Y} (e : X ≃ Y)
    (hconj : Function.Semiconj e g₁ g₂) (n : ℕ) :
    {x : X | Function.IsPeriodicPt g₁ n x} ≃ {y : Y | Function.IsPeriodicPt g₂ n y} where
  toFun x := ⟨e x.1, x.2.map hconj⟩
  invFun y := ⟨e.symm y.1, y.2.map (semiconj_symm_of_equiv e hconj)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- A discrete-time dynamical system `g : X → X` has finite periodic-point loci at every positive
period `n > 0`. -/
def HasFinitePeriodicOrbits (g : X → X) : Prop :=
  ∀ n : ℕ, 0 < n → {x : X | Function.IsPeriodicPt g n x}.Finite

lemma hasFinitePeriodicOrbits_def (g : X → X) :
    HasFinitePeriodicOrbits g =
      (∀ n : ℕ, 0 < n → {x : X | Function.IsPeriodicPt g n x}.Finite) := rfl

@[simp, grind =]
lemma hasFinitePeriodicOrbits_iff {g : X → X} :
    HasFinitePeriodicOrbits g ↔
      ∀ n : ℕ, 0 < n → {x : X | Function.IsPeriodicPt g n x}.Finite := Iff.rfl

/-- Conjugacy invariance of `Dynamics.HasFinitePeriodicOrbits` along an equivalence `e : X ≃ Y`. -/
theorem HasFinitePeriodicOrbits.congr {g₁ : X → X} {g₂ : Y → Y} (e : X ≃ Y)
    (hconj : Function.Semiconj e g₁ g₂) (h : HasFinitePeriodicOrbits g₁) :
    HasFinitePeriodicOrbits g₂ := fun n hn ↦ by
  have : Finite {x : X | Function.IsPeriodicPt g₁ n x} := h n hn
  have : Finite {y : Y | Function.IsPeriodicPt g₂ n y} :=
    Finite.of_equiv _ (isPeriodicPtEquiv e hconj n)
  exact Set.toFinite _

/-- Equivalence characterization of `Dynamics.HasFinitePeriodicOrbits` under bijection conjugacy. -/
theorem hasFinitePeriodicOrbits_congr_iff {g₁ : X → X} {g₂ : Y → Y} (e : X ≃ Y)
    (hconj : Function.Semiconj e g₁ g₂) :
    HasFinitePeriodicOrbits g₁ ↔ HasFinitePeriodicOrbits g₂ :=
  ⟨fun h ↦ h.congr e hconj, fun h ↦ h.congr e.symm (semiconj_symm_of_equiv e hconj)⟩

/-- Every self-map of a finite type has finite periodic orbits of all positive periods. -/
theorem hasFinitePeriodicOrbits_of_finite [Finite X] (g : X → X) :
    HasFinitePeriodicOrbits g := fun _ _ ↦ Set.toFinite _

/-- On any infinite type `X`, the identity map does not satisfy `HasFinitePeriodicOrbits`. -/
theorem not_hasFinitePeriodicOrbits_id [Infinite X] :
    ¬ HasFinitePeriodicOrbits (id : X → X) := fun h ↦
  Set.infinite_univ (by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using h 1 zero_lt_one)

/-- Positive and negative non-vacuity witness for `Dynamics.HasFinitePeriodicOrbits` on the
nontrivial carrier `ℤ`: the translation `k ↦ k + 1` has finite (empty) positive-period loci, while
`id : ℤ → ℤ` has infinitely many fixed points. -/
theorem exists_hasFinitePeriodicOrbits_and_not_int :
    (∃ g : ℤ → ℤ, HasFinitePeriodicOrbits g) ∧
      (∃ g : ℤ → ℤ, ¬ HasFinitePeriodicOrbits g) :=
  ⟨⟨fun k ↦ k + 1, fun n hn ↦ by
      have hemp : {k : ℤ | Function.IsPeriodicPt (fun m : ℤ ↦ m + 1) n k} = ∅ := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hper
        have hiter : ∀ m : ℕ, (fun x : ℤ ↦ x + 1)^[m] k = k + (m : ℤ) := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih => rw [Function.iterate_succ_apply', ih]; omega
        have heq : k + (n : ℤ) = k := hiter n ▸ hper.eq
        omega
      rw [hemp]; exact Set.finite_empty⟩,
    ⟨id, not_hasFinitePeriodicOrbits_id⟩⟩

/-- The cardinality `N_n(g) = |{x ∈ X | g^[n] x = x}| ∈ ℕ` of the `n`-periodic locus of `g`
(`Nat.card`, taking value `0` if infinite). -/
noncomputable def periodicOrbitCount (g : X → X) (n : ℕ) : ℕ :=
  Nat.card {x : X | Function.IsPeriodicPt g n x}

lemma periodicOrbitCount_def (g : X → X) (n : ℕ) :
    periodicOrbitCount g n = Nat.card {x : X | Function.IsPeriodicPt g n x} := rfl

@[simp]
lemma periodicOrbitCount_zero (g : X → X) :
    periodicOrbitCount g 0 = Nat.card X :=
  Nat.card_congr ⟨fun x ↦ x.1, fun x ↦ ⟨x, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Conjugacy invariance of `Dynamics.periodicOrbitCount` under any bijection `e : X ≃ Y`
satisfying `Function.Semiconj e g₁ g₂`. -/
theorem periodicOrbitCount_congr {g₁ : X → X} {g₂ : Y → Y} (e : X ≃ Y)
    (hconj : Function.Semiconj e g₁ g₂) (n : ℕ) :
    periodicOrbitCount g₁ n = periodicOrbitCount g₂ n := by
  rw [periodicOrbitCount_def, periodicOrbitCount_def]
  exact Nat.card_congr (isPeriodicPtEquiv e hconj n)

/-- The Artin–Mazur logarithmic formal power series
`L_g(X) = ∑_{n ≥ 1} (N_n(g) / n) X^n ∈ R⟦X⟧` of `g : X → X` over a commutative `ℚ`-algebra `R`. -/
noncomputable def artinMazurLog (R : Type*) [CommRing R] [Algebra ℚ R] (g : X → X) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (n : ℚ)⁻¹ • (periodicOrbitCount g n : R)

lemma artinMazurLog_def (R : Type*) [CommRing R] [Algebra ℚ R] (g : X → X) :
    artinMazurLog R g =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else (n : ℚ)⁻¹ • (periodicOrbitCount g n : R) := rfl

@[simp, grind =]
lemma constantCoeff_artinMazurLog (R : Type*) [CommRing R] [Algebra ℚ R] (g : X → X) :
    PowerSeries.constantCoeff (artinMazurLog R g) = 0 := by simp [artinMazurLog_def]

@[simp, grind =]
lemma coeff_artinMazurLog_zero (R : Type*) [CommRing R] [Algebra ℚ R] (g : X → X) :
    PowerSeries.coeff 0 (artinMazurLog R g) = 0 := by simp [artinMazurLog_def]

@[simp, grind =]
lemma coeff_artinMazurLog_succ (R : Type*) [CommRing R] [Algebra ℚ R] (g : X → X) (n : ℕ) :
    PowerSeries.coeff (n + 1) (artinMazurLog R g) =
      ((n + 1 : ℕ) : ℚ)⁻¹ • (periodicOrbitCount g (n + 1) : R) := by simp [artinMazurLog_def]

/-- Conjugacy invariance of `Dynamics.artinMazurLog` under bijection semiconjugacy. -/
theorem artinMazurLog_congr (R : Type*) [CommRing R] [Algebra ℚ R] {g₁ : X → X} {g₂ : Y → Y}
    (e : X ≃ Y) (hconj : Function.Semiconj e g₁ g₂) :
    artinMazurLog R g₁ = artinMazurLog R g₂ := by
  ext (_ | n) <;> simp [periodicOrbitCount_congr e hconj]

/-- The Artin–Mazur dynamical zeta formal power series `ζ_g(X) = exp(L_g(X)) ∈ R⟦X⟧` of
`g : X → X` over a commutative `ℚ`-algebra `R`. -/
noncomputable def artinMazurZeta (R : Type*) [CommRing R] [Algebra ℚ R] (g : X → X) : R⟦X⟧ :=
  (PowerSeries.exp R).subst (artinMazurLog R g)

lemma artinMazurZeta_def (R : Type*) [CommRing R] [Algebra ℚ R] (g : X → X) :
    artinMazurZeta R g = (PowerSeries.exp R).subst (artinMazurLog R g) := rfl

@[simp, grind =]
lemma constantCoeff_artinMazurZeta (R : Type*) [CommRing R] [Algebra ℚ R] (g : X → X) :
    PowerSeries.constantCoeff (artinMazurZeta R g) = 1 :=
  PowerSeries.constantCoeff_subst_exp (constantCoeff_artinMazurLog R g)

/-- The formal logarithm `PowerSeries.logOf` of `Dynamics.artinMazurZeta R g` recovers
`Dynamics.artinMazurLog R g`. -/
@[simp, grind =]
theorem logOf_artinMazurZeta (R : Type*) [CommRing R] [Algebra ℚ R] (g : X → X) :
    PowerSeries.logOf (artinMazurZeta R g) = artinMazurLog R g :=
  PowerSeries.logOf_subst_exp (constantCoeff_artinMazurLog R g)

/-- Every Artin–Mazur dynamical zeta series has constant coefficient `1` and is therefore a unit in
`R⟦X⟧`. -/
theorem isUnit_artinMazurZeta (R : Type*) [CommRing R] [Algebra ℚ R] (g : X → X) :
    IsUnit (artinMazurZeta R g) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (constantCoeff_artinMazurZeta R g ▸ isUnit_one)

/-- Conjugacy invariance of `Dynamics.artinMazurZeta` under bijection semiconjugacy. -/
theorem artinMazurZeta_congr (R : Type*) [CommRing R] [Algebra ℚ R] {g₁ : X → X} {g₂ : Y → Y}
    (e : X ≃ Y) (hconj : Function.Semiconj e g₁ g₂) :
    artinMazurZeta R g₁ = artinMazurZeta R g₂ := by
  rw [artinMazurZeta_def, artinMazurZeta_def, artinMazurLog_congr R e hconj]

end ArtinMazurDefs

section ExpansivePeriodicFiniteness

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- On a compact pseudometric space, every continuous positively expansive self-map satisfies
`Dynamics.HasFinitePeriodicOrbits`. -/
theorem IsPositivelyExpansive.hasFinitePeriodicOrbits {g : X → X} (hg : Continuous g)
    (hexp : IsPositivelyExpansive g) :
    HasFinitePeriodicOrbits g :=
  fun _ hn ↦ hexp.finite_isPeriodicPt hg hn

/-- On a compact pseudometric space, every two-sided expansive homeomorphism satisfies
`Dynamics.HasFinitePeriodicOrbits`. -/
theorem IsTwoSidedExpansive.hasFinitePeriodicOrbits {g : X ≃ₜ X}
    (hexp : IsTwoSidedExpansive g) :
    HasFinitePeriodicOrbits ⇑g :=
  fun _ hn ↦ hexp.finite_isPeriodicPt hn

end ExpansivePeriodicFiniteness

section MarkovShiftRationality

/-- Over any finite alphabet `A`, the two-sided topological Markov shift `twoSidedMarkovShift T`
satisfies `Dynamics.HasFinitePeriodicOrbits`. -/
theorem hasFinitePeriodicOrbits_twoSidedMarkovShift {A : Type*} [Finite A] [TopologicalSpace A]
    (T : A → A → Prop) :
    HasFinitePeriodicOrbits ⇑(twoSidedMarkovShift T) := fun n hn ↦ by
  have : Finite {w : Fin n → A | IsMarkovPeriodicCycle T hn w} := inferInstance
  have : Finite {ω : TwoSidedMarkovSpace T | Function.IsPeriodicPt ⇑(twoSidedMarkovShift T) n ω} :=
    Finite.of_equiv _ (twoSidedMarkovPeriodicEquiv T hn).symm
  exact Set.toFinite _

/-- For every positive period `n > 0`, `periodicOrbitCount ⇑(twoSidedMarkovShift T) n` equals
`(Matrix.transitionMatrix ℕ T ^ n).trace`. -/
theorem periodicOrbitCount_twoSidedMarkovShift {ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace ι] (T : ι → ι → Prop) {n : ℕ} (hn : 0 < n) :
    periodicOrbitCount ⇑(twoSidedMarkovShift T) n =
      (Matrix.transitionMatrix ℕ T ^ n).trace := by
  rw [periodicOrbitCount_def, card_isPeriodicPt_twoSidedMarkovShift T hn]

/-- For a two-sided topological Markov shift over a finite alphabet `ι`, the Artin–Mazur
logarithmic series equals the matrix trace logarithmic series of `Matrix.transitionMatrix R T`. -/
@[simp]
theorem artinMazurLog_twoSidedMarkovShift {ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace ι] (R : Type*) [CommRing R] [Algebra ℚ R] (T : ι → ι → Prop) :
    artinMazurLog R ⇑(twoSidedMarkovShift T) = (Matrix.transitionMatrix R T).traceLogSeries := by
  ext (_ | n)
  · simp
  · rw [coeff_artinMazurLog_succ, Matrix.coeff_traceLogSeries_succ, periodicOrbitCount_def,
      natCast_card_isPeriodicPt_twoSidedMarkovShift R T (Nat.succ_pos n)]

/-- For a two-sided topological Markov shift over a finite alphabet `ι`, the Artin–Mazur dynamical
zeta series equals the matrix trace zeta series of `Matrix.transitionMatrix R T`. -/
@[simp]
theorem artinMazurZeta_twoSidedMarkovShift {ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace ι] (R : Type*) [CommRing R] [Algebra ℚ R] (T : ι → ι → Prop) :
    artinMazurZeta R ⇑(twoSidedMarkovShift T) = (Matrix.transitionMatrix R T).traceZetaSeries := by
  rw [artinMazurZeta_def, artinMazurLog_twoSidedMarkovShift, ← Matrix.traceZetaSeries_def]

/-- **Bowen–Lanford Rationality Theorem for Two-Sided Topological Markov Shifts**: over any
commutative `ℚ`-algebra `R`, `ζ_{σ_T}(X) · det(I - X M_T) = 1` in `R⟦X⟧`. -/
theorem artinMazurZeta_twoSidedMarkovShift_mul_charpolyRev {ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace ι] (R : Type*) [CommRing R] [Algebra ℚ R] (T : ι → ι → Prop) :
    artinMazurZeta R ⇑(twoSidedMarkovShift T) *
      ((Matrix.transitionMatrix R T).charpolyRev : R⟦X⟧) = 1 := by
  rw [artinMazurZeta_twoSidedMarkovShift, Matrix.traceZetaSeries_mul_coe_charpolyRev]

/-- Integer-polynomial lift form of Bowen–Lanford rationality: `ζ_{σ_T}(X)` is the multiplicative
inverse in `R⟦X⟧` of the integer polynomial `det(I - X M_T) ∈ ℤ[X]` mapped into `R[X]`. -/
theorem artinMazurZeta_twoSidedMarkovShift_mul_int_charpolyRev {ι : Type*} [Fintype ι]
    [DecidableEq ι] [TopologicalSpace ι] (R : Type*) [CommRing R] [Algebra ℚ R]
    (T : ι → ι → Prop) :
    artinMazurZeta R ⇑(twoSidedMarkovShift T) *
      (((Matrix.transitionMatrix ℤ T).charpolyRev.map (algebraMap ℤ R)) : R⟦X⟧) = 1 := by
  have hmap : ((Matrix.transitionMatrix ℤ T).charpolyRev.map (algebraMap ℤ R)) =
      (Matrix.transitionMatrix R T).charpolyRev := by
    rw [← Matrix.charpolyRev_map, Matrix.transitionMatrix_map]
  rw [hmap, artinMazurZeta_twoSidedMarkovShift_mul_charpolyRev]

/-- Explicit equivalence between `TwoSidedMarkovSpace` of the universal relation and `ℤ → A`. -/
def twoSidedFullMarkovEquiv (A : Type*) :
    TwoSidedMarkovSpace (fun _ _ ↦ True : A → A → Prop) ≃ (ℤ → A) where
  toFun ω := ω.1
  invFun ω := ⟨ω, fun _ ↦ trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma twoSidedFullMarkovEquiv_apply {A : Type*}
    (ω : TwoSidedMarkovSpace (fun _ _ ↦ True : A → A → Prop)) :
    twoSidedFullMarkovEquiv A ω = ω.1 := rfl

@[simp, grind =]
lemma coe_twoSidedFullMarkovEquiv_symm {A : Type*} (ω : ℤ → A) :
    ((twoSidedFullMarkovEquiv A).symm ω : ℤ → A) = ω := rfl

/-- `Dynamics.twoSidedFullMarkovEquiv A` conjugates the universal-relation Markov shift to the
bilateral full shift `twoSidedShift A`. -/
theorem semiconj_twoSidedFullMarkovEquiv (A : Type*) [TopologicalSpace A] :
    Function.Semiconj (twoSidedFullMarkovEquiv A)
      ⇑(twoSidedMarkovShift (fun _ _ ↦ True : A → A → Prop)) ⇑(twoSidedShift A) :=
  fun _ ↦ rfl

/-- For the universal relation `fun _ _ : ι ↦ True` on a finite alphabet `ι`,
`ζ_{σ_T}(X) · (1 - |ι| X) = 1` in `R⟦X⟧`. -/
theorem artinMazurZeta_twoSidedMarkovShift_true_mul {ι : Type*} [Fintype ι]
    [TopologicalSpace ι] (R : Type*) [CommRing R] [Algebra ℚ R] :
    artinMazurZeta R ⇑(twoSidedMarkovShift (fun _ _ ↦ True : ι → ι → Prop)) *
      (1 - PowerSeries.C (Fintype.card ι : R) * PowerSeries.X) = 1 := by
  classical
  have hones : Matrix.transitionMatrix R (fun _ _ : ι ↦ True) =
      Matrix.of fun _ _ : ι ↦ (1 : R) := by ext i j; simp
  have hpoly : (((Matrix.transitionMatrix R (fun _ _ : ι ↦ True)).charpolyRev : Polynomial R) :
      R⟦X⟧) = 1 - PowerSeries.C (Fintype.card ι : R) * PowerSeries.X := by
    rw [hones, Matrix.charpolyRev_ones]; push_cast; rfl
  rw [← hpoly, artinMazurZeta_twoSidedMarkovShift_mul_charpolyRev]

/-- Explicit Artin–Mazur zeta evaluation for the bilateral full shift `twoSidedShift ι` on a finite
alphabet `ι`: `ζ_{σ_ι}(X) · (1 - |ι| X) = 1` in `R⟦X⟧`. -/
theorem artinMazurZeta_twoSidedShift_mul (ι : Type*) [Fintype ι]
    [TopologicalSpace ι] (R : Type*) [CommRing R] [Algebra ℚ R] :
    artinMazurZeta R ⇑(twoSidedShift ι) *
      (1 - PowerSeries.C (Fintype.card ι : R) * PowerSeries.X) = 1 := by
  rw [← artinMazurZeta_congr R (twoSidedFullMarkovEquiv ι) (semiconj_twoSidedFullMarkovEquiv ι),
    artinMazurZeta_twoSidedMarkovShift_true_mul]

/-- The reciprocal characteristic polynomial of the golden-mean transition matrix over any
commutative ring `R` equals `1 - X - X^2`. -/
@[simp]
theorem charpolyRev_transitionMatrix_goldenMeanRel (R : Type*) [CommRing R] :
    (Matrix.transitionMatrix R GoldenMeanRel).charpolyRev =
      1 - Polynomial.X - Polynomial.X ^ 2 := by
  classical
  rw [Matrix.charpolyRev, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.transitionMatrix_apply, goldenMeanRel_iff, smul_eq_mul]
  norm_num
  ring

/-- Explicit rational Artin–Mazur zeta identity for the two-sided golden-mean shift:
`ζ_{σ_{T_G}}(X) · (1 - X - X^2) = 1` in `R⟦X⟧`. -/
theorem artinMazurZeta_goldenMeanRel_mul (R : Type*) [CommRing R] [Algebra ℚ R] :
    artinMazurZeta R ⇑(twoSidedMarkovShift GoldenMeanRel) *
      (1 - PowerSeries.X - PowerSeries.X ^ 2) = 1 := by
  have hpoly : (((Matrix.transitionMatrix R GoldenMeanRel).charpolyRev : Polynomial R) : R⟦X⟧) =
      1 - PowerSeries.X - PowerSeries.X ^ 2 := by
    rw [charpolyRev_transitionMatrix_goldenMeanRel]; push_cast; rfl
  rw [← hpoly, artinMazurZeta_twoSidedMarkovShift_mul_charpolyRev]

@[simp]
lemma coeff_traceZetaSeries_goldenMeanRel (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (Matrix.transitionMatrix R GoldenMeanRel).traceZetaSeries =
      (Nat.fib (n + 1) : R) := by
  set f : R⟦X⟧ := (Matrix.transitionMatrix R GoldenMeanRel).traceZetaSeries
  have hf : f * (1 - PowerSeries.X - PowerSeries.X ^ 2) = 1 := by
    dsimp [f]
    rw [← artinMazurZeta_twoSidedMarkovShift (ι := Fin 2), artinMazurZeta_goldenMeanRel_mul]
  have h0 : PowerSeries.coeff 0 f = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, Matrix.constantCoeff_traceZetaSeries]
  have h1 : PowerSeries.coeff 1 f = 1 := by
    have h := congrArg (PowerSeries.coeff 1) hf
    rw [mul_sub, mul_sub, mul_one, map_sub, map_sub, PowerSeries.coeff_one,
      ite_eq_right (by norm_num), PowerSeries.coeff_succ_mul_X, h0, sq, ← mul_assoc,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, mul_zero, sub_zero] at h
    linear_combination h
  have hrec : ∀ m : ℕ, PowerSeries.coeff (m + 2) f =
      PowerSeries.coeff m f + PowerSeries.coeff (m + 1) f := fun m ↦ by
    have h := congrArg (PowerSeries.coeff (m + 2)) hf
    rw [mul_sub, mul_sub, mul_one, map_sub, map_sub, PowerSeries.coeff_one,
      ite_eq_right (by omega), PowerSeries.coeff_succ_mul_X, sq, ← mul_assoc,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X] at h
    linear_combination h
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | m + 2 =>
      rw [hrec m, ih m (by omega), ih (m + 1) (by omega), ← Nat.cast_add, ← Nat.fib_add_two]

/-- **Golden-Mean Fibonacci Zeta Coefficient Theorem**: over any commutative `ℚ`-algebra `R`, the
`n`-th power-series coefficient of `artinMazurZeta R ⇑(twoSidedMarkovShift GoldenMeanRel)` equals
the Fibonacci number `F_{n+1}` (`1, 1, 2, 3, 5, ...`). -/
theorem coeff_artinMazurZeta_goldenMeanRel (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (artinMazurZeta R ⇑(twoSidedMarkovShift GoldenMeanRel)) =
      (Nat.fib (n + 1) : R) := by
  rw [artinMazurZeta_twoSidedMarkovShift, coeff_traceZetaSeries_goldenMeanRel]

end MarkovShiftRationality

section CylinderEntourages

variable {ι : Type*}

/-- The symmetric cylinder entourage `U_K` on `TwoSidedMarkovSpace T` requiring coordinatewise
agreement on the integer window `[-K, K]`. -/
def markovCylEntourage (T : ι → ι → Prop) (K : ℕ) :
    SetRel (TwoSidedMarkovSpace T) (TwoSidedMarkovSpace T) :=
  {p | ∀ k : ℤ, -(K : ℤ) ≤ k → k ≤ (K : ℤ) → p.1.1 k = p.2.1 k}

lemma markovCylEntourage_def (T : ι → ι → Prop) (K : ℕ) :
    markovCylEntourage T K =
      {p | ∀ k : ℤ, -(K : ℤ) ≤ k → k ≤ (K : ℤ) → p.1.1 k = p.2.1 k} := rfl

@[simp, grind =]
lemma mem_markovCylEntourage_iff {T : ι → ι → Prop} {K : ℕ} {ω ω' : TwoSidedMarkovSpace T} :
    (ω, ω') ∈ markovCylEntourage T K ↔
      ∀ k : ℤ, -(K : ℤ) ≤ k → k ≤ (K : ℤ) → ω.1 k = ω'.1 k := Iff.rfl

/-- Reflexivity of `Dynamics.markovCylEntourage T K`. -/
instance instIsReflMarkovCylEntourage (T : ι → ι → Prop) (K : ℕ) :
    (markovCylEntourage T K).IsRefl := ⟨fun _ _ _ _ ↦ rfl⟩

/-- Symmetry of `Dynamics.markovCylEntourage T K`. -/
instance instIsSymmMarkovCylEntourage (T : ι → ι → Prop) (K : ℕ) :
    (markovCylEntourage T K).IsSymm := ⟨fun {_ _} h k hk1 hk2 ↦ (h k hk1 hk2).symm⟩

/-- Transitive idempotence `U_K ○ U_K = U_K` of `Dynamics.markovCylEntourage T K`. -/
@[simp]
theorem markovCylEntourage_comp_self (T : ι → ι → Prop) (K : ℕ) :
    markovCylEntourage T K ○ markovCylEntourage T K = markovCylEntourage T K := by
  ext ⟨ω, ω'⟩; constructor
  · rintro ⟨ζ, h1, h2⟩ k hk1 hk2; exact (h1 k hk1 hk2).trans (h2 k hk1 hk2)
  · intro h; exact ⟨ω, fun _ _ _ ↦ rfl, h⟩

end CylinderEntourages

section ParryEntropy

/-- Under irreducibility of `Matrix.transitionMatrix ℝ T` on a nonempty finite alphabet `ι`, the
two-sided topological Markov space `TwoSidedMarkovSpace T` is nonempty. -/
theorem nonempty_twoSidedMarkovSpace_of_isIrreducible {ι : Type*} [Finite ι] [Nonempty ι]
    [TopologicalSpace ι] {T : ι → ι → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) :
    Nonempty (TwoSidedMarkovSpace T) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨_, ω, _, _, _⟩ := exists_isPeriodicPt_mem_markovWordCylinder_of_isIrreducible hirr 0
    (isMarkovWord_zero T fun _ ↦ i₀)
  exact ⟨ω⟩

/-- Real word-count bridge: the number of `T`-admissible words of step length `n` equals the
zero-potential Ruelle partition function `Z_n(M_T, 0)` of `Matrix.transitionMatrix ℝ T`. -/
theorem card_isMarkovWord_eq_ruellePartitionFunction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → ι → Prop) (n : ℕ) :
    (Nat.card {w : Fin (n + 1) → ι | IsMarkovWord T w} : ℝ) =
      Matrix.ruellePartitionFunction (Matrix.transitionMatrix ℝ T) 0 n := by
  rw [sum_pow_transitionMatrix_eq_card ℝ T n, Matrix.ruellePartitionFunction_def,
    Matrix.ruelleMatrix_zero_potential]

/-- Under irreducibility on a nonempty finite alphabet `ι`, every step-`n` admissible word count
is strictly positive (`1 ≤ W_n(T)`). -/
theorem card_isMarkovWord_pos_of_isIrreducible {ι : Type*} [Finite ι] [Nonempty ι]
    {T : ι → ι → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (n : ℕ) :
    0 < Nat.card {w : Fin (n + 1) → ι | IsMarkovWord T w} := by
  classical
  cases nonempty_fintype ι
  exact_mod_cast (card_isMarkovWord_eq_ruellePartitionFunction T n).symm ▸
    Matrix.ruellePartitionFunction_pos hirr 0 n

/-- Asymptotic exponential growth rate of `T`-admissible words for an irreducible transition matrix
on a nonempty finite alphabet: `log W_n(T) / n → spectralPressure hirr 0 = log λ_T`. -/
theorem tendsto_log_card_isMarkovWord_div {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : ι → ι → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ENNReal.log (Nat.card {w : Fin (n + 1) → ι | IsMarkovWord T w} : ℝ≥0∞) / (n : EReal))
      Filter.atTop (nhds (Matrix.spectralPressure hirr 0 : EReal)) := by
  classical
  have hcoe : Filter.Tendsto
      (fun n : ℕ ↦ ((Real.log (Matrix.ruellePartitionFunction (Matrix.transitionMatrix ℝ T) 0 n) /
        (n : ℝ) : ℝ) : EReal))
      Filter.atTop (nhds (Matrix.spectralPressure hirr 0 : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
      (Matrix.tendsto_log_ruellePartitionFunction_div hirr 0)
  refine hcoe.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hposR : 0 < (Nat.card {w : Fin (n + 1) → ι | IsMarkovWord T w} : ℝ) :=
    Nat.cast_pos.mpr (card_isMarkovWord_pos_of_isIrreducible hirr n)
  rw [← card_isMarkovWord_eq_ruellePartitionFunction T n,
    show (Nat.card {w : Fin (n + 1) → ι | IsMarkovWord T w} : ℝ≥0∞) =
      ENNReal.ofReal (Nat.card {w : Fin (n + 1) → ι | IsMarkovWord T w} : ℝ) by simp,
    ENNReal.log_ofReal_of_pos hposR, EReal.coe_div]
  rfl

section CoverMincard

variable {ι : Type*} [TopologicalSpace ι]

private lemma mem_dynEntourage_markovCylEntourage_iff {T : ι → ι → Prop} {K n : ℕ} (hn : 1 ≤ n)
    {ω ω' : TwoSidedMarkovSpace T} :
    (ω, ω') ∈ dynEntourage ⇑(twoSidedMarkovShift T) (markovCylEntourage T K) n ↔
      ∀ j : Fin (2 * K + n), ω.1 (-(K : ℤ) + (j : ℤ)) = ω'.1 (-(K : ℤ) + (j : ℤ)) := by
  rw [mem_dynEntourage]
  constructor
  · intro h ⟨j, hj⟩
    by_cases hjK : j ≤ 2 * K
    · simpa using h 0 hn (-(K : ℤ) + (j : ℤ)) (by omega) (by omega)
    · have hm := h (j - 2 * K) (by omega) (K : ℤ) (by omega) le_rfl
      simpa only [twoSidedMarkovShift_iterate_coe_apply,
        show (K : ℤ) + ((j - 2 * K : ℕ) : ℤ) = -(K : ℤ) + (j : ℤ) by omega] using hm
  · intro h m hm k hk1 hk2
    let idx : Fin (2 * K + n) := ⟨(k + (K : ℤ) + (m : ℤ)).toNat, by omega⟩
    simpa only [twoSidedMarkovShift_iterate_coe_apply,
      show -(K : ℤ) + (idx.1 : ℤ) = k + (m : ℤ) by dsimp [idx]; omega] using h idx

/-- Exact minimal dynamical cover cardinality on `TwoSidedMarkovSpace T` for an irreducible
transition matrix: for every radius `K : ℕ` and horizon `m + 1`, `coverMincard` equals the
admissible word count `W_{2K + m}(T)`. -/
theorem coverMincard_markovCylEntourage_succ [Finite ι] {T : ι → ι → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (K m : ℕ) :
    coverMincard ⇑(twoSidedMarkovShift T) Set.univ (markovCylEntourage T K) (m + 1) =
      Nat.card {w : Fin (2 * K + m + 1) → ι | IsMarkovWord T w} := by
  classical
  cases nonempty_fintype ι
  let L : ℕ := 2 * K + m
  have hne : ∀ w : {w : Fin (L + 1) → ι | IsMarkovWord T w},
      (markovWordCylinder T (-(K : ℤ)) w.1).Nonempty :=
    fun w ↦ (nonempty_markovWordCylinder_iff_of_isIrreducible hirr (-(K : ℤ))).mpr w.2
  choose rep hrep using hne
  have hrep_inj : Function.Injective rep := fun w₁ w₂ heq ↦ Subtype.ext <| funext fun j ↦ by
    rw [← hrep w₁ j, heq, hrep w₂ j]
  let s : Finset (TwoSidedMarkovSpace T) := Finset.univ.image rep
  have hcard : s.card = Nat.card {w : Fin (L + 1) → ι | IsMarkovWord T w} := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hcov : IsDynCoverOf ⇑(twoSidedMarkovShift T) Set.univ
      (markovCylEntourage T K) (m + 1) (s : Set (TwoSidedMarkovSpace T)) := by
    intro ω _
    let w₀ : {w : Fin (L + 1) → ι | IsMarkovWord T w} :=
      ⟨fun j ↦ ω.1 (-(K : ℤ) + (j : ℤ)), isMarkovWord_of_twoSidedMarkovSpace ω (-(K : ℤ)) L⟩
    refine ⟨rep w₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem rep (Finset.mem_univ w₀)), ?_⟩
    exact (mem_dynEntourage_markovCylEntourage_iff (Nat.succ_pos m)).mpr fun j ↦
      (hrep w₀ ⟨j.1, by dsimp [L]; omega⟩).symm
  have hnet : IsDynNetIn ⇑(twoSidedMarkovShift T) Set.univ
      (markovCylEntourage T K) (m + 1) (s : Set (TwoSidedMarkovSpace T)) := by
    refine ⟨Set.subset_univ _, fun x hx y hy hxy ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ hxy ?_⟩
    obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage_markovCylEntourage_iff (Nat.succ_pos m)]
      at hzx hzy
    congr 1; apply Subtype.ext; funext j
    have hj : j.1 < 2 * K + (m + 1) := by omega
    rw [← hrep w₁ j, hzx ⟨j.1, hj⟩, ← hzy ⟨j.1, hj⟩, hrep w₂ j]
  apply le_antisymm
  · exact hcov.coverMincard_le_card.trans_eq (by rw [hcard])
  · calc (Nat.card {w : Fin (L + 1) → ι | IsMarkovWord T w} : ℕ∞)
        = s.card := by rw [hcard]
      _ ≤ netMaxcard ⇑(twoSidedMarkovShift T) Set.univ (markovCylEntourage T K) (m + 1) :=
          hnet.card_le_netMaxcard
      _ ≤ coverMincard ⇑(twoSidedMarkovShift T) Set.univ (markovCylEntourage T K) (m + 1) :=
          netMaxcard_le_coverMincard _ _ _

/-- For every cylinder radius `K : ℕ`, the entourage cover entropy of `twoSidedMarkovShift T`
already equals `Matrix.spectralPressure hirr 0` (`= log λ_T`). -/
theorem coverEntropyEntourage_markovCylEntourage [Fintype ι] [Nonempty ι]
    {T : ι → ι → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (K : ℕ) :
    coverEntropyEntourage ⇑(twoSidedMarkovShift T) Set.univ (markovCylEntourage T K) =
      (Matrix.spectralPressure hirr 0 : EReal) := by
  classical
  let lam : ℝ := Matrix.ruelleEigenvalue hirr 0
  have hlam : 0 < lam := Matrix.ruelleEigenvalue_pos hirr 0
  let b : ℝ≥0∞ := ENNReal.ofReal lam
  let c₁ : ℝ := 1 / Finset.univ.sup' Finset.univ_nonempty (Matrix.ruelleRightEigenvector hirr 0)
  let c₂ : ℝ := (Fintype.card ι : ℝ) /
    Finset.univ.inf' Finset.univ_nonempty (Matrix.ruelleRightEigenvector hirr 0)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (Matrix.ruelleRightEigenvector hirr 0) :=
    (Matrix.ruelleRightEigenvector_pos hirr 0 i₀).trans_le
      (Finset.le_sup' (Matrix.ruelleRightEigenvector hirr 0) (Finset.mem_univ i₀))
  have hc₁ : 0 < c₁ := one_div_pos.mpr hsup_pos
  have hlog : ENNReal.log b = (Matrix.spectralPressure hirr 0 : EReal) := by
    rw [ENNReal.log_ofReal_of_pos hlam, Matrix.spectralPressure_def]
  rw [← hlog, ← ExpGrowth.expGrowthSup_pow, coverEntropyEntourage]
  apply le_antisymm
  · refine ExpGrowth.expGrowthSup_le_of_eventually_le
      (b := ENNReal.ofReal (c₂ * lam ^ (2 * K) / lam)) ENNReal.ofReal_ne_top ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [coverMincard_markovCylEntourage_succ hirr K m]
    have hub := Matrix.ruellePartitionFunction_le hirr 0 (2 * K + m)
    rw [← card_isMarkovWord_eq_ruellePartitionFunction T (2 * K + m)] at hub
    have heq_pow : c₂ * lam ^ (2 * K + m) = (c₂ * lam ^ (2 * K) / lam) * lam ^ (m + 1) := by
      rw [pow_add, pow_succ]; field_simp
    rw [heq_pow] at hub
    have hnn : 0 ≤ c₂ * lam ^ (2 * K) / lam := by
      have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
          (Matrix.ruelleRightEigenvector hirr 0) :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
          Matrix.ruelleRightEigenvector_pos hirr 0 i
      have hc₂ : 0 < c₂ := div_pos (Nat.cast_pos.mpr Fintype.card_pos) hinf_pos
      positivity
    calc ((Nat.card {w : Fin (2 * K + m + 1) → ι | IsMarkovWord T w} : ℕ∞)).toENNReal
        = ENNReal.ofReal (Nat.card {w : Fin (2 * K + m + 1) → ι | IsMarkovWord T w} : ℝ) := by
          rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((c₂ * lam ^ (2 * K) / lam) * lam ^ (m + 1)) :=
          ENNReal.ofReal_le_ofReal hub
      _ = ENNReal.ofReal (c₂ * lam ^ (2 * K) / lam) * b ^ (m + 1) := by
          rw [ENNReal.ofReal_mul hnn, ENNReal.ofReal_pow hlam.le]
  · refine ExpGrowth.expGrowthSup_of_eventually_ge
      (b := ENNReal.ofReal (c₁ * lam ^ (2 * K) / lam))
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [coverMincard_markovCylEntourage_succ hirr K m]
    have hlb := Matrix.ruellePartitionFunction_ge hirr 0 (2 * K + m)
    rw [← card_isMarkovWord_eq_ruellePartitionFunction T (2 * K + m)] at hlb
    have heq_pow : c₁ * lam ^ (2 * K + m) = (c₁ * lam ^ (2 * K) / lam) * lam ^ (m + 1) := by
      rw [pow_add, pow_succ]; field_simp
    rw [heq_pow] at hlb
    calc ENNReal.ofReal (c₁ * lam ^ (2 * K) / lam) * b ^ (m + 1)
        = ENNReal.ofReal ((c₁ * lam ^ (2 * K) / lam) * lam ^ (m + 1)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hlam.le]
      _ ≤ ENNReal.ofReal (Nat.card {w : Fin (2 * K + m + 1) → ι | IsMarkovWord T w} : ℝ) :=
          ENNReal.ofReal_le_ofReal hlb
      _ = ((Nat.card {w : Fin (2 * K + m + 1) → ι | IsMarkovWord T w} : ℕ∞)).toENNReal := by
          rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]

end CoverMincard

section MetricEntropy

variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]

attribute [local instance] twoSidedMarkovMetricSpace

/-- Over any discrete alphabet `ι`, the cylinder entourages `markovCylEntourage T K` (`K : ℕ`) form
a filter basis for the uniformity of `TwoSidedMarkovSpace T`. -/
theorem hasBasis_uniformity_markovCylEntourage (T : ι → ι → Prop) :
    (𝓤 (TwoSidedMarkovSpace T)).HasBasis (fun _ ↦ True) (markovCylEntourage T) := by
  let _ : MetricSpace (ℕ → ι) := oneSidedShiftMetricSpace ι
  refine Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun ⟨K, _, hKU⟩ ↦ ?_⟩
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hU
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε := exists_pow_lt_of_lt_one hε (by norm_num)
    let K : ℕ := (Finset.range N).sup fun m ↦ (intNatEquiv.symm m).natAbs
    refine ⟨K, trivial, fun p hp ↦ hsub (lt_of_le_of_lt ?_ hN)⟩
    change dist (fun m ↦ p.1.1 (intNatEquiv.symm m))
      (fun m ↦ p.2.1 (intNatEquiv.symm m)) ≤ (1 / 2 : ℝ) ^ N
    rw [dist_comm]
    refine PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr fun m hm ↦ ?_)
    have habs : (intNatEquiv.symm m).natAbs ≤ K :=
      Finset.le_sup (f := fun m ↦ (intNatEquiv.symm m).natAbs) (Finset.mem_range.mpr hm)
    have hbounds : -(K : ℤ) ≤ intNatEquiv.symm m ∧ intNatEquiv.symm m ≤ (K : ℤ) :=
      abs_le.mp (by rw [Int.abs_eq_natAbs]; omega)
    exact (hp _ hbounds.1 hbounds.2).symm
  · let M : ℕ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).sup intNatEquiv
    have hmem : {p : TwoSidedMarkovSpace T × TwoSidedMarkovSpace T |
        dist p.1 p.2 < (1 / 2 : ℝ) ^ M} ∈ 𝓤 (TwoSidedMarkovSpace T) :=
      Metric.mem_uniformity_dist.mpr ⟨(1 / 2 : ℝ) ^ M, by positivity, fun {_ _} h ↦ h⟩
    refine Filter.mem_of_superset hmem fun p hp ↦ hKU fun k hk1 hk2 ↦ ?_
    have hp' : dist (fun m ↦ p.1.1 (intNatEquiv.symm m))
        (fun m ↦ p.2.1 (intNatEquiv.symm m)) < (1 / 2 : ℝ) ^ M := hp
    have hkM : intNatEquiv k ≤ M :=
      Finset.le_sup (f := intNatEquiv) (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
    simpa only [Equiv.symm_apply_apply] using PiNat.apply_eq_of_dist_lt hp' hkM

/-- **Parry's Topological Entropy Theorem**: for any binary relation `T` on a nonempty finite
discrete alphabet `ι` whose real transition matrix `Matrix.transitionMatrix ℝ T` is irreducible,
the Bowen–Dinaburg topological entropy of `twoSidedMarkovShift T` equals the zero-potential
spectral pressure `Matrix.spectralPressure hirr 0` (`= log λ_T`). -/
theorem coverEntropy_twoSidedMarkovShift_eq [Fintype ι] [Nonempty ι]
    {T : ι → ι → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) :
    coverEntropy ⇑(twoSidedMarkovShift T) Set.univ =
      (Matrix.spectralPressure hirr 0 : EReal) := by
  rw [coverEntropy_eq_iSup_basis (hasBasis_uniformity_markovCylEntourage T)]
  simp only [coverEntropyEntourage_markovCylEntourage hirr, iSup_pos trivial, ciSup_const]

/-- Extended-logarithm form of Parry's topological entropy theorem:
`coverEntropy ⇑(twoSidedMarkovShift T) Set.univ = ENNReal.log (ENNReal.ofReal λ_T)`. -/
theorem coverEntropy_twoSidedMarkovShift_eq_log_ruelleEigenvalue [Fintype ι]
    [Nonempty ι] {T : ι → ι → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) :
    coverEntropy ⇑(twoSidedMarkovShift T) Set.univ =
      ENNReal.log (ENNReal.ofReal (Matrix.ruelleEigenvalue hirr 0)) := by
  rw [coverEntropy_twoSidedMarkovShift_eq hirr,
    ENNReal.log_ofReal_of_pos (Matrix.ruelleEigenvalue_pos hirr 0), Matrix.spectralPressure_def]

end MetricEntropy

section UniformEntropy

/-- When a finite alphabet `ι` carries a discrete uniformity, the subtype product uniformity on
`TwoSidedMarkovSpace T` coincides with `(twoSidedMarkovMetricSpace T).toUniformSpace`, so Parry's
topological entropy formula holds directly for the ambient uniform space instance as well. -/
theorem coverEntropy_twoSidedMarkovShift_uniform_eq {ι : Type*} [Fintype ι]
    [Nonempty ι] [UniformSpace ι] [DiscreteUniformity ι] {T : ι → ι → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) :
    coverEntropy ⇑(twoSidedMarkovShift T) Set.univ =
      (Matrix.spectralPressure hirr 0 : EReal) := by
  have heq : (inferInstance : UniformSpace (TwoSidedMarkovSpace T)) =
      (twoSidedMarkovMetricSpace T).toUniformSpace :=
    unique_uniformity_of_compact rfl (toTopologicalSpace_twoSidedMarkovMetricSpace T)
  rw [congrArg (fun u ↦ @coverEntropy _ u ⇑(twoSidedMarkovShift T) Set.univ) heq]
  exact coverEntropy_twoSidedMarkovShift_eq hirr

end UniformEntropy

section EntropyWitnesses

attribute [local instance] twoSidedMarkovMetricSpace

private lemma ruelleEigenvalue_transitionMatrix_goldenMeanRel :
    Matrix.ruelleEigenvalue isIrreducible_transitionMatrix_goldenMeanRel 0 =
      (1 + Real.sqrt 5) / 2 := by
  have h : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.IsIrreducible),
      M = Matrix.goldenMeanMatrix → Matrix.ruelleEigenvalue hM 0 = (1 + Real.sqrt 5) / 2 := by
    rintro _ hM rfl; exact Matrix.ruelleEigenvalue_goldenMeanMatrix_zero hM
  exact h _ _ transitionMatrix_real_goldenMeanRel

/-- Exact Bowen–Dinaburg topological entropy of the two-sided golden-mean shift:
`h_top(σ_{T_G}) = log ((1 + √5) / 2)`. -/
theorem coverEntropy_goldenMeanRel :
    coverEntropy ⇑(twoSidedMarkovShift GoldenMeanRel) Set.univ =
      ENNReal.log (ENNReal.ofReal ((1 + Real.sqrt 5) / 2)) := by
  rw [coverEntropy_twoSidedMarkovShift_eq_log_ruelleEigenvalue
    isIrreducible_transitionMatrix_goldenMeanRel, ruelleEigenvalue_transitionMatrix_goldenMeanRel]

/-- The topological entropy of the two-sided golden-mean shift lies strictly between `0` and
`ENNReal.log 2` (`= log 2`). -/
theorem coverEntropy_goldenMeanRel_mem_Ioo :
    coverEntropy ⇑(twoSidedMarkovShift GoldenMeanRel) Set.univ ∈
      Set.Ioo (0 : EReal) (ENNReal.log 2) := by
  have h : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.IsIrreducible),
      M = Matrix.goldenMeanMatrix → Matrix.spectralPressure hM 0 ∈ Set.Ioo (0 : ℝ) (Real.log 2) :=
    by rintro _ hM rfl; exact Matrix.spectralPressure_goldenMeanMatrix_zero_mem_Ioo hM
  have hmem := h _ isIrreducible_transitionMatrix_goldenMeanRel transitionMatrix_real_goldenMeanRel
  rw [coverEntropy_twoSidedMarkovShift_eq isIrreducible_transitionMatrix_goldenMeanRel,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.log_ofReal_of_pos zero_lt_two]
  exact ⟨EReal.coe_pos.mpr hmem.1, EReal.coe_lt_coe_iff.mpr hmem.2⟩

/-- Reducible zero-entropy separation witness: the two-point identity Markov shift
`twoSidedMarkovShift (@Eq (Fin 2))` on `Fin 2` has Bowen–Dinaburg topological entropy `0`
(separating reducible zero entropy from positive golden-mean entropy). -/
theorem coverEntropy_eq_fin_two :
    coverEntropy ⇑(twoSidedMarkovShift (@Eq (Fin 2))) Set.univ = 0 := by
  classical
  let ω₀ : TwoSidedMarkovSpace (@Eq (Fin 2)) := ⟨fun _ ↦ 0, fun _ ↦ rfl⟩
  let ω₁ : TwoSidedMarkovSpace (@Eq (Fin 2)) := ⟨fun _ ↦ 1, fun _ ↦ rfl⟩
  have htwo : ∀ ω : TwoSidedMarkovSpace (@Eq (Fin 2)), ω = ω₀ ∨ ω = ω₁ := fun ω ↦ by
    have hconst : ∀ k : ℤ, ω.1 k = ω.1 0 := fun k ↦ by
      cases k with
      | ofNat m =>
        induction m with
        | zero => rfl
        | succ m ih => exact (ω.2 (m : ℤ)).symm.trans ih
      | negSucc m =>
        induction m with
        | zero => exact ω.2 (-1)
        | succ m ih =>
          have hstep := ω.2 (Int.negSucc (m + 1))
          rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega] at hstep
          exact hstep.trans ih
    rcases Fin.exists_fin_two.mp ⟨ω.1 0, rfl⟩ with h0 | h1
    · exact Or.inl (Subtype.ext (funext fun k ↦ (hconst k).trans h0))
    · exact Or.inr (Subtype.ext (funext fun k ↦ (hconst k).trans h1))
  let s : Finset (TwoSidedMarkovSpace (@Eq (Fin 2))) := {ω₀, ω₁}
  have hne : (Set.univ : Set (TwoSidedMarkovSpace (@Eq (Fin 2)))).Nonempty := ⟨ω₀, trivial⟩
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_) (coverEntropy_nonneg _ hne)
  have hcov : ∀ n : ℕ, IsDynCoverOf ⇑(twoSidedMarkovShift (@Eq (Fin 2))) Set.univ U n
      (s : Set _) := fun n ω _ ↦
    ⟨ω, Finset.mem_coe.mpr (by rcases htwo ω with rfl | rfl <;> simp [s]),
      mem_dynEntourage.mpr fun _ _ ↦ refl_mem_uniformity hU⟩
  refine (ExpGrowth.expGrowthSup_le_of_eventually_le
    (b := (s.card : ℝ≥0∞)) (ENNReal.natCast_ne_top _) ?_).trans_eq
      (ExpGrowth.expGrowthSup_const one_ne_zero ENNReal.one_ne_top)
  filter_upwards with n
  rw [mul_one]
  exact mod_cast (hcov n).coverMincard_le_card

end EntropyWitnesses

end ParryEntropy

end Dynamics
