/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula.ChowlaSelbergPeriod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Archimedean Discrete-Series Theta-Jet Operator Norms and Bargmann–Fock Schur Orthogonality

For any finite archimedean place count `f : ℕ`, formal degree `d_π`, holomorphic jet order `a`,
archimedean weight profile `w : Fin f → ℕ`, Chowla–Selberg CM period `Ω_CS`, and imaginary
quadratic discriminant `dK`, this module defines the data-only carrier
`PaperLib.SiegelWeil.ArchimedeanThetaJetDatum` together with the standalone discrete-series Schur
orthogonality predicate `PaperLib.SiegelWeil.HasDiscreteSeriesSchurOrtho` and proves sharp
archimedean operator-norm bounds for discrete-series theta-jet lifts in the Bargmann–Fock model,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* **Section 1 (`ArchimedeanThetaJetDatum` & Bargmann–Fock / CM Period Factors)**:
  data-only `ArchimedeanThetaJetDatum`, canonical imaginary-quadratic constructor
  `ArchimedeanThetaJetDatum.ofImagQuad`, `archimedeanJetWeightTotal`, `archimedeanJetFactorial`,
  `archimedeanCmPeriodFactor`, `archimedeanThetaJetOpBound`, and exact logarithmic identities
  coupling to `ChowlaSelbergPeriod`.
* **Section 2 (Bargmann–Fock Multi-Index Jet Operator)**:
  explicit diagonal Bargmann–Fock differential jet operator `bargmannJetCLM` on the finite
  multi-index box `FockJetIndex D` with exact operator norm equality
  `opNorm_bargmannJetCLM_eq : ‖bargmannJetCLM D‖ = Real.sqrt (archimedeanJetFactorial D)`.
* **Section 3 (Discrete-Series Schur Orthogonality & Theta-Jet Operator Norm)**:
  standalone predicate `HasDiscreteSeriesSchurOrtho`, matrix-coefficient `L²`-norm and
  orthogonality identities, Bochner-integral lift `archimedeanThetaLift`, continuous linear
  theta-jet operator `archimedeanThetaJetCLM`, main theorem
  `discreteSeries_thetaJet_archimedean_opNorm_le`, canonical Bargmann–Fock specialization, and
  logarithmic norm upper bound.
* **Section 4 (Closed `0`-Binder Non-Abelian Ground Realization & Drop-One Sharpness)**:
  exact attainment on the irreducible `2`-dimensional representation of `D₄` paired with
  `ℚ(i)` (`dK = -4`) and `5`-mode non-degenerate drop-one sharpness counterexamples.

## References

* J.-S. Li, *Singular unitary representations of classical groups*, Invent. Math. **97** (1989),
  no. 2, 237–255.
* J.-S. Li, *Nonvanishing theorems for the cohomology of certain arithmetic quotients*,
  J. Reine Angew. Math. **428** (1992), 177–217.
* A. Paul, *Howe correspondence for real unitary groups*, J. Funct. Anal. **159** (1998), no. 2,
  384–431; A. Paul, *On the Howe correspondence for symplectic-orthogonal dual pairs*,
  J. Funct. Anal. **228** (2005), no. 2, 270–310.
* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  Part I*, Comm. Pure Appl. Math. **14** (1961), no. 3, 187–214.
* S. Chowla and A. Selberg, *On Epstein's zeta-function*, J. Reine Angew. Math. **227** (1967),
  86–110; P. Colmez, *Périodes des variétés abéliennes à multiplication complexe*,
  Ann. of Math. (2) **138** (1993), no. 3, 625–683.
-/

public section

open scoped BigOperators ComplexConjugate
open Finset MeasureTheory
open PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula

namespace PaperLib.SiegelWeil

/-! ## Section 1: Data-Only `ArchimedeanThetaJetDatum` and Canonical Factors -/

section DatumAndFactors

/-- Pure data parameter bundle for an archimedean discrete-series theta-jet configuration across
`f` archimedean places: formal degree `dPi`, holomorphic jet order `a`, weight profile
`w : Fin f → ℕ`, Chowla–Selberg CM period `omegaCS`, and imaginary quadratic discriminant `dK`.
This structure carries zero `Prop` fields; all analytic and representation-theoretic hypotheses
live in standalone predicates such as `HasDiscreteSeriesSchurOrtho`. -/
structure ArchimedeanThetaJetBundle (f : ℕ) where
  /-- Formal degree `d_π` of the archimedean discrete-series representation `π`. -/
  dPi : ℝ
  /-- Holomorphic differential jet order `a` at each archimedean place. -/
  a : ℕ
  /-- Archimedean lowest-`K`-type weight profile `w : Fin f → ℕ`. -/
  w : Fin f → ℕ
  /-- Chowla–Selberg CM period `Ω_CS` associated to the ambient imaginary quadratic field `K`. -/
  omegaCS : ℝ
  /-- Discriminant `dK` of the ambient imaginary quadratic field `K = ℚ(√dK)`. -/
  dK : ℤ

/-- Public alias `ArchimedeanThetaJetDatum` for the pure data parameter bundle
`ArchimedeanThetaJetBundle`. -/
abbrev ArchimedeanThetaJetDatum (f : ℕ) : Type := ArchimedeanThetaJetBundle f

/-- Canonical constructor for `ArchimedeanThetaJetDatum f` pairing `(dPi, a, w, dK)` with the
exact Chowla–Selberg CM period `chowlaSelbergPeriod dK`. -/
@[expose]
noncomputable def ArchimedeanThetaJetDatum.ofImagQuad {f : ℕ}
    (dPi : ℝ) (a : ℕ) (w : Fin f → ℕ) (dK : ℤ) : ArchimedeanThetaJetDatum f where
  dPi := dPi
  a := a
  w := w
  omegaCS := chowlaSelbergPeriod dK
  dK := dK

/-- Formal-degree projection of `ArchimedeanThetaJetDatum.ofImagQuad`. -/
@[simp]
theorem ArchimedeanThetaJetDatum.ofImagQuad_d_pi {f : ℕ}
    (dPi : ℝ) (a : ℕ) (w : Fin f → ℕ) (dK : ℤ) :
    (ArchimedeanThetaJetDatum.ofImagQuad dPi a w dK).dPi = dPi := rfl

/-- Jet-order projection of `ArchimedeanThetaJetDatum.ofImagQuad`. -/
@[simp]
theorem ArchimedeanThetaJetDatum.ofImagQuad_a {f : ℕ}
    (dPi : ℝ) (a : ℕ) (w : Fin f → ℕ) (dK : ℤ) :
    (ArchimedeanThetaJetDatum.ofImagQuad dPi a w dK).a = a := rfl

/-- Weight-profile projection of `ArchimedeanThetaJetDatum.ofImagQuad`. -/
@[simp]
theorem ArchimedeanThetaJetDatum.ofImagQuad_w {f : ℕ}
    (dPi : ℝ) (a : ℕ) (w : Fin f → ℕ) (dK : ℤ) :
    (ArchimedeanThetaJetDatum.ofImagQuad dPi a w dK).w = w := rfl

/-- Chowla–Selberg period projection of `ArchimedeanThetaJetDatum.ofImagQuad`. -/
@[simp]
theorem ArchimedeanThetaJetDatum.ofImagQuad_Omega_CS {f : ℕ}
    (dPi : ℝ) (a : ℕ) (w : Fin f → ℕ) (dK : ℤ) :
    (ArchimedeanThetaJetDatum.ofImagQuad dPi a w dK).omegaCS =
      chowlaSelbergPeriod dK := rfl

/-- Discriminant projection of `ArchimedeanThetaJetDatum.ofImagQuad`. -/
@[simp]
theorem ArchimedeanThetaJetDatum.ofImagQuad_d_K {f : ℕ}
    (dPi : ℝ) (a : ℕ) (w : Fin f → ℕ) (dK : ℤ) :
    (ArchimedeanThetaJetDatum.ofImagQuad dPi a w dK).dK = dK := rfl

/-- Total shifted archimedean jet weight `∑ i : Fin f, (D.w i + D.a)`. -/
@[expose]
def archimedeanJetWeightTotal {f : ℕ} (D : ArchimedeanThetaJetDatum f) : ℕ :=
  ∑ i : Fin f, (D.w i + D.a)

/-- Exact squared Bargmann–Fock differential jet factorial across all `f` archimedean places:
`∏ i : Fin f, ((D.w i + D.a)! / (D.w i)!)`. -/
@[expose]
noncomputable def archimedeanJetFactorial {f : ℕ} (D : ArchimedeanThetaJetDatum f) : ℝ :=
  ∏ i : Fin f, (((D.w i + D.a).factorial : ℝ) / ((D.w i).factorial : ℝ))

/-- Strict positivity of `archimedeanJetFactorial D` for every `ArchimedeanThetaJetDatum`. -/
theorem archimedeanJetFactorial_pos {f : ℕ} (D : ArchimedeanThetaJetDatum f) :
    0 < archimedeanJetFactorial D := by
  unfold archimedeanJetFactorial
  exact Finset.prod_pos fun i _ ↦
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- At zero jet order (`D.a = 0`), `archimedeanJetFactorial D = 1`. -/
@[simp]
theorem archimedeanJetFactorial_zero_jet {f : ℕ} (D : ArchimedeanThetaJetDatum f)
    (ha : D.a = 0) : archimedeanJetFactorial D = 1 := by
  unfold archimedeanJetFactorial
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [ha, add_zero, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- Falling-factorial representation of `archimedeanJetFactorial D`:
`∏ i : Fin f, ((D.w i + D.a).descFactorial D.a : ℝ)`. -/
theorem archimedeanJetFactorial_eq_prod_descFactorial {f : ℕ} (D : ArchimedeanThetaJetDatum f) :
    archimedeanJetFactorial D =
      ∏ i : Fin f, (((D.w i + D.a).descFactorial D.a : ℕ) : ℝ) := by
  unfold archimedeanJetFactorial
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfac : (D.w i + D.a).descFactorial D.a * (D.w i).factorial = (D.w i + D.a).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left D.a (D.w i))
    rw [Nat.add_sub_cancel] at hch
    linarith
  have hne : ((D.w i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hne]
  exact_mod_cast hfac.symm

/-- Binomial representation of `archimedeanJetFactorial D`:
`(D.a !)^f * ∏ i : Fin f, choose (D.w i + D.a) D.a`. -/
theorem archimedeanJetFactorial_eq_prod_choose {f : ℕ} (D : ArchimedeanThetaJetDatum f) :
    archimedeanJetFactorial D =
      ((D.a.factorial : ℝ) ^ f) *
        ∏ i : Fin f, (((D.w i + D.a).choose D.a : ℕ) : ℝ) := by
  rw [archimedeanJetFactorial_eq_prod_descFactorial]
  have hconst : ((D.a.factorial : ℝ) ^ f) = ∏ _i : Fin f, (D.a.factorial : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hconst, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hch := Nat.descFactorial_eq_factorial_mul_choose (D.w i + D.a) D.a
  exact_mod_cast hch

/-- Exact logarithm of `archimedeanJetFactorial D`:
`∑ i : Fin f, (log ((D.w i + D.a)!) - log ((D.w i)!))`. -/
theorem log_archimedeanJetFactorial {f : ℕ} (D : ArchimedeanThetaJetDatum f) :
    Real.log (archimedeanJetFactorial D) =
      ∑ i : Fin f, (Real.log (((D.w i + D.a).factorial : ℕ) : ℝ) -
        Real.log (((D.w i).factorial : ℕ) : ℝ)) := by
  unfold archimedeanJetFactorial
  rw [Real.log_prod fun i _ ↦ (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Real.log_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- CM period and discriminant renormalization factor for the archimedean theta-jet datum `D`:
`D.omegaCS ^ (2 * W_tot) * |D.dK| ^ (-W_tot / 2)` where `W_tot = archimedeanJetWeightTotal D`. -/
@[expose]
noncomputable def archimedeanCmPeriodFactor {f : ℕ} (D : ArchimedeanThetaJetDatum f) : ℝ :=
  D.omegaCS ^ (2 * archimedeanJetWeightTotal D) *
    ((D.dK.natAbs : ℝ) ^ (-((archimedeanJetWeightTotal D : ℝ) / 2)))

/-- Strict positivity of `archimedeanCmPeriodFactor D` whenever `0 < D.omegaCS` and `D.dK ≠ 0`. -/
theorem archimedeanCmPeriodFactor_pos {f : ℕ} (D : ArchimedeanThetaJetDatum f)
    (hΩ : 0 < D.omegaCS) (hd : D.dK ≠ 0) : 0 < archimedeanCmPeriodFactor D := by
  unfold archimedeanCmPeriodFactor
  have hd_pos : (0 : ℝ) < (D.dK.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd)
  exact mul_pos (pow_pos hΩ _) (Real.rpow_pos_of_pos hd_pos _)

/-- Exact logarithm of `archimedeanCmPeriodFactor D`:
`W_tot * (2 * log D.omegaCS - (1 / 2) * log |D.dK|)`. -/
theorem log_archimedeanCmPeriodFactor {f : ℕ} (D : ArchimedeanThetaJetDatum f)
    (hΩ : 0 < D.omegaCS) (hd : D.dK ≠ 0) :
    Real.log (archimedeanCmPeriodFactor D) =
      (archimedeanJetWeightTotal D : ℝ) *
        (2 * Real.log D.omegaCS - (1 / 2 : ℝ) * Real.log (D.dK.natAbs : ℝ)) := by
  unfold archimedeanCmPeriodFactor
  have hd_pos : (0 : ℝ) < (D.dK.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd)
  rw [Real.log_mul (pow_pos hΩ _).ne' (Real.rpow_pos_of_pos hd_pos _).ne',
    Real.log_pow, Real.log_rpow hd_pos]
  push_cast
  ring

/-- Chowla–Selberg logarithmic specialization of `archimedeanCmPeriodFactor`: when
`D.omegaCS = chowlaSelbergPeriod D.dK` for a fundamental discriminant `D.dK` with
`0 < quadDirichletLZero D.dK`, the `(1 / 2) * log |D.dK|` terms cancel identically, leaving
`W_tot * (quadLogDerivZero D.dK - log (2 * π))`. -/
theorem log_archimedeanCmPeriodFactor_ofImagQuad {f : ℕ} (D : ArchimedeanThetaJetDatum f)
    (hD : IsFundamentalDiscriminant D.dK) (hL0 : 0 < quadDirichletLZero D.dK)
    (hΩ : D.omegaCS = chowlaSelbergPeriod D.dK) :
    Real.log (archimedeanCmPeriodFactor D) =
      (archimedeanJetWeightTotal D : ℝ) *
        (quadLogDerivZero D.dK - Real.log (2 * Real.pi)) := by
  have hΩ_pos : 0 < D.omegaCS := hΩ ▸ chowlaSelbergPeriod_pos hD.ne_zero
  rw [log_archimedeanCmPeriodFactor D hΩ_pos hD.ne_zero, hΩ,
    log_chowlaSelbergPeriod_eq_logDeriv hD hL0]
  ring

/-- Explicit closed-form upper bound constant for the archimedean discrete-series theta-jet
operator norm with reference vector norm `vNorm` and kernel `L²`-energy `E_ker`. -/
@[expose]
noncomputable def archimedeanThetaJetOpBound {f : ℕ} (D : ArchimedeanThetaJetDatum f)
    (vNorm E_ker : ℝ) : ℝ :=
  |archimedeanCmPeriodFactor D| * Real.sqrt (archimedeanJetFactorial D) *
    vNorm * Real.sqrt E_ker / Real.sqrt D.dPi

end DatumAndFactors

/-! ## Section 2: Bargmann–Fock Multi-Index Jet Operator and Exact Operator Norm -/

section BargmannFockJetOperator

/-- Finite multi-index box `∏ i : Fin f, {0, ..., D.w i + D.a}` indexing the truncated
Bargmann–Fock polynomial subspace attached to `D : ArchimedeanThetaJetDatum f`. -/
abbrev FockJetIndex {f : ℕ} (D : ArchimedeanThetaJetDatum f) : Type :=
  ∀ i : Fin f, Fin (D.w i + D.a + 1)

/-- Top multi-index `i ↦ D.w i + D.a` in `FockJetIndex D`. -/
@[expose]
def fockJetTopIndex {f : ℕ} (D : ArchimedeanThetaJetDatum f) : FockJetIndex D :=
  fun i ↦ ⟨D.w i + D.a, Nat.lt_succ_self _⟩

/-- Bargmann–Fock differential jet singular value at multi-index `α : FockJetIndex D`:
`√(∏ i, (α i).descFactorial D.a)`, matching `‖∂_1^a ⋯ ∂_f^a (z^α / √(α!))‖_F`. -/
@[expose]
noncomputable def fockJetEigenvalue {f : ℕ} (D : ArchimedeanThetaJetDatum f)
    (α : FockJetIndex D) : ℝ :=
  Real.sqrt (∏ i : Fin f, (((α i : ℕ).descFactorial D.a : ℕ) : ℝ))

/-- Every singular value `fockJetEigenvalue D α` is nonnegative and bounded above by
`√(archimedeanJetFactorial D)`. -/
theorem fockJetEigenvalue_le_top {f : ℕ} (D : ArchimedeanThetaJetDatum f) (α : FockJetIndex D) :
    0 ≤ fockJetEigenvalue D α ∧
      fockJetEigenvalue D α ≤ Real.sqrt (archimedeanJetFactorial D) := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_⟩
  rw [archimedeanJetFactorial_eq_prod_descFactorial]
  gcongr with i _
  exact Nat.le_of_lt_succ (α i).isLt

/-- Exact attainment of the top singular value at `fockJetTopIndex D`. -/
@[simp]
theorem fockJetEigenvalue_top {f : ℕ} (D : ArchimedeanThetaJetDatum f) :
    fockJetEigenvalue D (fockJetTopIndex D) = Real.sqrt (archimedeanJetFactorial D) := by
  unfold fockJetEigenvalue
  rw [archimedeanJetFactorial_eq_prod_descFactorial]
  rfl

private noncomputable def bargmannJetLinearMap {f : ℕ} (D : ArchimedeanThetaJetDatum f) :
    EuclideanSpace ℂ (FockJetIndex D) →ₗ[ℂ] EuclideanSpace ℂ (FockJetIndex D) where
  toFun x := WithLp.toLp 2 (fun α ↦ (fockJetEigenvalue D α : ℂ) * x.ofLp α)
  map_add' x y := by ext α; simp [mul_add]
  map_smul' c x := by ext α; simp; ring

private lemma norm_bargmannJetLinearMap_le {f : ℕ} (D : ArchimedeanThetaJetDatum f)
    (x : EuclideanSpace ℂ (FockJetIndex D)) :
    ‖bargmannJetLinearMap D x‖ ≤ Real.sqrt (archimedeanJetFactorial D) * ‖x‖ := by
  have htop_nn : 0 ≤ Real.sqrt (archimedeanJetFactorial D) := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg htop_nn (norm_nonneg _))]
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  change ‖(fockJetEigenvalue D α : ℂ) * x.ofLp α‖ ^ 2 ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fockJetEigenvalue_le_top D α).1, mul_pow]
  have hsq : fockJetEigenvalue D α ^ 2 ≤ Real.sqrt (archimedeanJetFactorial D) ^ 2 :=
    pow_le_pow_left₀ (fockJetEigenvalue_le_top D α).1 (fockJetEigenvalue_le_top D α).2 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Canonical Bargmann–Fock differential jet operator on `EuclideanSpace ℂ (FockJetIndex D)`,
acting diagonally on orthonormal monomial coordinates by `fockJetEigenvalue D α`. -/
noncomputable def bargmannJetCLM {f : ℕ} (D : ArchimedeanThetaJetDatum f) :
    EuclideanSpace ℂ (FockJetIndex D) →L[ℂ] EuclideanSpace ℂ (FockJetIndex D) :=
  LinearMap.mkContinuous (bargmannJetLinearMap D) (Real.sqrt (archimedeanJetFactorial D))
    (norm_bargmannJetLinearMap_le D)

/-- Coordinate evaluation of `bargmannJetCLM D`. -/
@[simp]
theorem bargmannJetCLM_apply_ofLp {f : ℕ} (D : ArchimedeanThetaJetDatum f)
    (x : EuclideanSpace ℂ (FockJetIndex D)) (α : FockJetIndex D) :
    (bargmannJetCLM D x).ofLp α = (fockJetEigenvalue D α : ℂ) * x.ofLp α := by rfl

/-- Action of `bargmannJetCLM D` on the top-weight basis vector `EuclideanSpace.single`. -/
theorem bargmannJetCLM_single_top {f : ℕ} (D : ArchimedeanThetaJetDatum f) :
    bargmannJetCLM D (EuclideanSpace.single (fockJetTopIndex D) (1 : ℂ)) =
      (Real.sqrt (archimedeanJetFactorial D) : ℂ) •
        EuclideanSpace.single (fockJetTopIndex D) (1 : ℂ) := by
  ext α
  by_cases h : α = fockJetTopIndex D
  · subst h
    simp [bargmannJetCLM_apply_ofLp, EuclideanSpace.single, fockJetEigenvalue_top]
  · simp [bargmannJetCLM_apply_ofLp, EuclideanSpace.single, h]

/-- Pointwise norm bound `‖bargmannJetCLM D x‖ ≤ √(archimedeanJetFactorial D) * ‖x‖`. -/
theorem norm_bargmannJetCLM_apply_le {f : ℕ} (D : ArchimedeanThetaJetDatum f)
    (x : EuclideanSpace ℂ (FockJetIndex D)) :
    ‖bargmannJetCLM D x‖ ≤ Real.sqrt (archimedeanJetFactorial D) * ‖x‖ :=
  norm_bargmannJetLinearMap_le D x

/-- **Exact Operator Norm of the Bargmann–Fock Differential Jet Operator**:
`‖bargmannJetCLM D‖ = √(archimedeanJetFactorial D)`. -/
theorem opNorm_bargmannJetCLM_eq {f : ℕ} (D : ArchimedeanThetaJetDatum f) :
    ‖bargmannJetCLM D‖ = Real.sqrt (archimedeanJetFactorial D) := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      (norm_bargmannJetCLM_apply_le D)
  · let e := EuclideanSpace.single (fockJetTopIndex D) (1 : ℂ)
    have he : ‖e‖ = 1 := by simp [e]
    have hle := ContinuousLinearMap.le_opNorm (bargmannJetCLM D) e
    rw [bargmannJetCLM_single_top, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), he, mul_one, mul_one] at hle
    exact hle

end BargmannFockJetOperator

/-! ## Section 3: Discrete-Series Schur Orthogonality and Theta-Jet Operator Norm Bound -/

section DiscreteSeriesSchurOrtho

/-- **Discrete-Series Schur Orthogonality Predicate**: a family of operators `π : G → H → H` on a
complex inner product space `H` over a
measure space `(G, μ)` satisfies discrete-series Schur orthogonality with formal degree `D.dPi` if
`0 < D.dPi`, every product of matrix coefficients `g ↦ ⟪v₁, π g u₁⟫ * star ⟪v₂, π g u₂⟫` is
`μ`-integrable, and
`∫ g, ⟪v₁, π g u₁⟫ * star ⟪v₂, π g u₂⟫ ∂μ = (D.dPi : ℂ)⁻¹ * ⟪u₂, u₁⟫ * ⟪v₁, v₂⟫`. -/
@[expose]
def HasDiscreteSeriesSchurOrtho {f : ℕ} {G : Type*} [MeasurableSpace G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : ArchimedeanThetaJetDatum f) (μ : Measure G) (π : G → H → H) : Prop :=
  0 < D.dPi ∧
    (∀ u₁ u₂ v₁ v₂ : H,
      Integrable (fun g ↦ @inner ℂ H _ v₁ (π g u₁) * star (@inner ℂ H _ v₂ (π g u₂))) μ) ∧
    (∀ u₁ u₂ v₁ v₂ : H,
      ∫ g, (@inner ℂ H _ v₁ (π g u₁) * star (@inner ℂ H _ v₂ (π g u₂))) ∂μ =
        ((D.dPi : ℂ)⁻¹) * @inner ℂ H _ u₂ u₁ * @inner ℂ H _ v₁ v₂)

private lemma mul_star_self_eq_norm_sq_cast (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exact `L²`-norm of a discrete-series matrix coefficient deduced from
`HasDiscreteSeriesSchurOrtho`:
`∫ g, ‖⟪v, π g u⟫‖ ^ 2 ∂μ = D.dPi⁻¹ * ‖u‖ ^ 2 * ‖v‖ ^ 2`. -/
theorem HasDiscreteSeriesSchurOrtho.sq_norm_integral {f : ℕ} {G : Type*} [MeasurableSpace G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : ArchimedeanThetaJetDatum f} {μ : Measure G} {π : G → H → H}
    (hS : HasDiscreteSeriesSchurOrtho D μ π) (u v : H) :
    Integrable (fun g ↦ ‖@inner ℂ H _ v (π g u)‖ ^ 2) μ ∧
      ∫ g, ‖@inner ℂ H _ v (π g u)‖ ^ 2 ∂μ = D.dPi⁻¹ * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hintC := hS.2.1 u u v v
  have heqC := hS.2.2 u u v v
  have hfun : (fun g ↦ Complex.reCLM (@inner ℂ H _ v (π g u) * star (@inner ℂ H _ v (π g u)))) =
      fun g ↦ ‖@inner ℂ H _ v (π g u)‖ ^ 2 := by
    funext g
    rw [Complex.reCLM_apply, mul_star_self_eq_norm_sq_cast, Complex.ofReal_re]
  have hintR : Integrable (fun g ↦ ‖@inner ℂ H _ v (π g u)‖ ^ 2) μ := by
    rw [← hfun]
    exact Complex.reCLM.integrable_comp hintC
  have hre : ∫ g, ‖@inner ℂ H _ v (π g u)‖ ^ 2 ∂μ =
      (∫ g, (@inner ℂ H _ v (π g u) * star (@inner ℂ H _ v (π g u))) ∂μ).re := by
    rw [← hfun, ← Complex.reCLM_apply]
    exact Complex.reCLM.integral_comp_comm hintC
  rw [hre, heqC, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  refine ⟨hintR, ?_⟩
  rw [show (RCLike.ofReal (K := ℂ) ‖u‖) = (‖u‖ : ℂ) from rfl,
    show (RCLike.ofReal (K := ℂ) ‖v‖) = (‖v‖ : ℂ) from rfl,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Orthogonality of discrete-series matrix coefficients when either argument pair is orthogonal. -/
theorem HasDiscreteSeriesSchurOrtho.integral_eq_zero_of_ortho {f : ℕ} {G : Type*}
    [MeasurableSpace G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : ArchimedeanThetaJetDatum f} {μ : Measure G} {π : G → H → H}
    (hS : HasDiscreteSeriesSchurOrtho D μ π) {u₁ u₂ v₁ v₂ : H}
    (hortho : @inner ℂ H _ u₂ u₁ = 0 ∨ @inner ℂ H _ v₁ v₂ = 0) :
    ∫ g, (@inner ℂ H _ v₁ (π g u₁) * star (@inner ℂ H _ v₂ (π g u₂))) ∂μ = 0 := by
  rw [hS.2.2 u₁ u₂ v₁ v₂]
  rcases hortho with hu | hv
  · simp [hu]
  · simp [hv]

/-- Haar-measure rescaling law for `HasDiscreteSeriesSchurOrtho`: scaling `μ` by `c > 0` rescales
the formal degree `D.dPi` to `D.dPi / c`. -/
theorem HasDiscreteSeriesSchurOrtho.of_smul_measure {f : ℕ} {G : Type*} [MeasurableSpace G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : ArchimedeanThetaJetDatum f} {μ : Measure G} {π : G → H → H}
    (hS : HasDiscreteSeriesSchurOrtho D μ π) {c : ℝ} (hc : 0 < c) :
    HasDiscreteSeriesSchurOrtho { D with dPi := D.dPi / c } (ENNReal.ofReal c • μ) π := by
  refine ⟨div_pos hS.1 hc, fun u₁ u₂ v₁ v₂ ↦ ?_, fun u₁ u₂ v₁ v₂ ↦ ?_⟩
  · exact (hS.2.1 u₁ u₂ v₁ v₂).smul_measure ENNReal.ofReal_ne_top
  · rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, hS.2.2 u₁ u₂ v₁ v₂,
      Complex.real_smul]
    have hd_ne : (D.dPi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.1.ne'
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    push_cast
    field_simp [hd_ne, hc_ne]

/-- Measure-theoretic Cauchy–Schwarz inequality for real functions:
`∫ a * b ∂μ ≤ √(∫ a^2 ∂μ) * √(∫ b^2 ∂μ)`. -/
private lemma integral_mul_le_sqrt_mul_sqrt {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {a b : G → ℝ}
    (ha2 : Integrable (fun g ↦ a g ^ 2) μ) (hb2 : Integrable (fun g ↦ b g ^ 2) μ)
    (hab : Integrable (fun g ↦ a g * b g) μ) :
    ∫ g, a g * b g ∂μ ≤ Real.sqrt (∫ g, a g ^ 2 ∂μ) * Real.sqrt (∫ g, b g ^ 2 ∂μ) := by
  set I : ℝ := ∫ g, a g * b g ∂μ
  set A : ℝ := ∫ g, a g ^ 2 ∂μ
  set B : ℝ := ∫ g, b g ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun g ↦ sq_nonneg (a g)
  have hB_nn : 0 ≤ B := integral_nonneg fun g ↦ sq_nonneg (b g)
  have hquad : ∀ t : ℝ, 0 < t → 2 * I ≤ t * A + t⁻¹ * B := by
    intro t ht
    have hpt : ∀ g, 2 * (a g * b g) ≤ t * a g ^ 2 + t⁻¹ * b g ^ 2 := by
      intro g
      have hsq : 0 ≤ (Real.sqrt t * a g - (Real.sqrt t)⁻¹ * b g) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hsq' : (Real.sqrt t * a g - (Real.sqrt t)⁻¹ * b g) ^ 2 =
          t * a g ^ 2 + t⁻¹ * b g ^ 2 - 2 * (a g * b g) := by
        have h1 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        have h2 : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, h1]
        have h3 : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ hrt
        calc (Real.sqrt t * a g - (Real.sqrt t)⁻¹ * b g) ^ 2
            = Real.sqrt t ^ 2 * a g ^ 2 + ((Real.sqrt t)⁻¹) ^ 2 * b g ^ 2 -
                2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (a g * b g) := by ring
          _ = t * a g ^ 2 + t⁻¹ * b g ^ 2 - 2 * (a g * b g) := by rw [h1, h2, h3]; ring
      linarith
    have hsum : Integrable (fun g ↦ t * a g ^ 2 + t⁻¹ * b g ^ 2) μ :=
      (ha2.const_mul t).add (hb2.const_mul t⁻¹)
    have h1 := integral_mono (hab.const_mul 2) hsum hpt
    rw [integral_const_mul, integral_add (ha2.const_mul t) (hb2.const_mul t⁻¹),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  by_cases hA0 : A = 0
  · have hI0 : I ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have h := hquad ((B + 1) / I) (div_pos (by linarith) hpos)
      rw [hA0, mul_zero, zero_add] at h
      have hinv : ((B + 1) / I)⁻¹ * B = I * (B / (B + 1)) := by
        field_simp [hpos.ne', (show B + 1 ≠ 0 by linarith)]
      rw [hinv] at h
      have hlt : B / (B + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    rw [hA0, Real.sqrt_zero, zero_mul]
    exact hI0
  · by_cases hB0 : B = 0
    · have hI0 : I ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have h := hquad (I / (A + 1)) (div_pos hpos (by linarith))
        rw [hB0, mul_zero, add_zero] at h
        have hlt : A / (A + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have heq : I / (A + 1) * A = I * (A / (A + 1)) := by ring
        rw [heq] at h
        nlinarith
      rw [hB0, Real.sqrt_zero, mul_zero]
      exact hI0
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have ht_pos : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
      have h := hquad (Real.sqrt (B / A)) ht_pos
      have hsimp : Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B =
          2 * (Real.sqrt A * Real.sqrt B) := by
        rw [Real.sqrt_div hB_pos.le, inv_div]
        have h1 : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_pos.le
        have h2 : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_pos.le
        have hA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
        have hB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
        field_simp [hA_ne, hB_ne]
        nlinarith [h1, h2]
      linarith

/-- Raw archimedean discrete-series theta-lift Bochner integral (`ℂ`-linear in `u`):
`archimedeanThetaLift μ π v₀ Φ u = ∫ g, ⟪v₀, π g u⟫ • Φ g ∂μ`. -/
@[expose]
noncomputable def archimedeanThetaLift {G : Type*} [MeasurableSpace G]
    {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (μ : Measure G) (π : G → H → H) (v₀ : H) (Φ : G → F) (u : H) : F :=
  ∫ g, (@inner ℂ H _ v₀ (π g u)) • Φ g ∂μ

/-- CM-period-normalized archimedean theta-jet map applying a Bargmann–Fock jet operator
`J : F →L[ℂ] F'` and the CM period factor `archimedeanCmPeriodFactor D`. -/
@[expose]
noncomputable def archimedeanThetaJet {f : ℕ} {G : Type*} [MeasurableSpace G]
    {H F F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (D : ArchimedeanThetaJetDatum f) (μ : Measure G) (π : G → H → H)
    (v₀ : H) (Φ : G → F) (J : F →L[ℂ] F') (u : H) : F' :=
  (archimedeanCmPeriodFactor D : ℂ) • J (archimedeanThetaLift μ π v₀ Φ u)

/-- **Pointwise Schur-Orthogonality Bound on the Raw Archimedean Theta Lift** (J.-S. Li 1989):
`‖archimedeanThetaLift μ π v₀ Φ u‖ ≤ (‖v₀‖ * √(∫ ‖Φ g‖² ∂μ) / √D.dPi) * ‖u‖`. -/
theorem norm_archimedeanThetaLift_le {f : ℕ} {G : Type*} [MeasurableSpace G]
    {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D : ArchimedeanThetaJetDatum f} {μ : Measure G} {π : G → H → H}
    {v₀ : H} {Φ : G → F}
    (hS : HasDiscreteSeriesSchurOrtho D μ π)
    (hΦ : Integrable (fun g ↦ ‖Φ g‖ ^ 2) μ)
    {u : H} (hint : Integrable (fun g ↦ (@inner ℂ H _ v₀ (π g u)) • Φ g) μ) :
    ‖archimedeanThetaLift μ π v₀ Φ u‖ ≤
      (‖v₀‖ * Real.sqrt (∫ g, ‖Φ g‖ ^ 2 ∂μ) / Real.sqrt D.dPi) * ‖u‖ := by
  unfold archimedeanThetaLift
  have h1 : ‖∫ g, (@inner ℂ H _ v₀ (π g u)) • Φ g ∂μ‖ ≤
      ∫ g, ‖(@inner ℂ H _ v₀ (π g u)) • Φ g‖ ∂μ := norm_integral_le_integral_norm _
  have h2 : (fun g ↦ ‖(@inner ℂ H _ v₀ (π g u)) • Φ g‖) =
      fun g ↦ ‖@inner ℂ H _ v₀ (π g u)‖ * ‖Φ g‖ := by
    funext g; exact norm_smul _ _
  rw [h2] at h1
  have hab : Integrable (fun g ↦ ‖@inner ℂ H _ v₀ (π g u)‖ * ‖Φ g‖) μ := by
    simpa [h2] using hint.norm
  obtain ⟨ha2, hAeq⟩ := hS.sq_norm_integral u v₀
  have hcs := integral_mul_le_sqrt_mul_sqrt ha2 hΦ hab
  rw [hAeq] at hcs
  have hsqrtA : Real.sqrt (D.dPi⁻¹ * ‖u‖ ^ 2 * ‖v₀‖ ^ 2) =
      ‖v₀‖ * ‖u‖ / Real.sqrt D.dPi := by
    rw [Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hS.1.le) (sq_nonneg _)),
      Real.sqrt_mul (inv_nonneg.mpr hS.1.le), Real.sqrt_inv,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    ring
  rw [hsqrtA] at hcs
  exact h1.trans (hcs.trans_eq (by ring))

private noncomputable def archimedeanThetaJetLinearMap {f : ℕ} {G : Type*} [MeasurableSpace G]
    {H F F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (D : ArchimedeanThetaJetDatum f) (μ : Measure G) (π : G → H →ₗ[ℂ] H)
    (v₀ : H) (Φ : G → F) (J : F →L[ℂ] F')
    (hint : ∀ u : H, Integrable (fun g ↦ (@inner ℂ H _ v₀ (π g u)) • Φ g) μ) :
    H →ₗ[ℂ] F' where
  toFun u := archimedeanThetaJet D μ (fun g x ↦ π g x) v₀ Φ J u
  map_add' u₁ u₂ := by
    unfold archimedeanThetaJet archimedeanThetaLift
    have hadd : (fun g ↦ (@inner ℂ H _ v₀ (π g (u₁ + u₂))) • Φ g) =
        fun g ↦ (@inner ℂ H _ v₀ (π g u₁)) • Φ g + (@inner ℂ H _ v₀ (π g u₂)) • Φ g := by
      funext g
      rw [map_add, inner_add_right, add_smul]
    rw [hadd, integral_add (hint u₁) (hint u₂), map_add, smul_add]
  map_smul' c u := by
    unfold archimedeanThetaJet archimedeanThetaLift
    have hsmul : (fun g ↦ (@inner ℂ H _ v₀ (π g (c • u))) • Φ g) =
        fun g ↦ c • ((@inner ℂ H _ v₀ (π g u)) • Φ g) := by
      funext g
      rw [map_smul, inner_smul_right, mul_smul]
    rw [hsmul, integral_smul, map_smul, smul_comm, RingHom.id_apply]

private lemma norm_archimedeanThetaJetLinearMap_le {f : ℕ} {G : Type*} [MeasurableSpace G]
    {H F F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (D : ArchimedeanThetaJetDatum f) (μ : Measure G) (π : G → H →ₗ[ℂ] H)
    (v₀ : H) (Φ : G → F) (J : F →L[ℂ] F')
    (hS : HasDiscreteSeriesSchurOrtho D μ (fun g x ↦ π g x))
    (hΦ : Integrable (fun g ↦ ‖Φ g‖ ^ 2) μ)
    (hint : ∀ u : H, Integrable (fun g ↦ (@inner ℂ H _ v₀ (π g u)) • Φ g) μ) (u : H) :
    ‖archimedeanThetaJetLinearMap D μ π v₀ Φ J hint u‖ ≤
      (|archimedeanCmPeriodFactor D| * ‖J‖ * ‖v₀‖ *
        Real.sqrt (∫ g, ‖Φ g‖ ^ 2 ∂μ) / Real.sqrt D.dPi) * ‖u‖ := by
  change ‖(archimedeanCmPeriodFactor D : ℂ) •
      J (archimedeanThetaLift μ (fun g x ↦ π g x) v₀ Φ u)‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := J.le_opNorm (archimedeanThetaLift μ (fun g x ↦ π g x) v₀ Φ u)
  have h2 := norm_archimedeanThetaLift_le hS hΦ (hint u)
  have h3 := mul_le_mul_of_nonneg_left h2 (ContinuousLinearMap.opNorm_nonneg J)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (abs_nonneg (archimedeanCmPeriodFactor D))
  exact h4.trans_eq (by ring)

/-- Continuous linear archimedean discrete-series theta-jet operator `H →L[ℂ] F'` constructed
directly from `HasDiscreteSeriesSchurOrtho` via `LinearMap.mkContinuous`. -/
noncomputable def archimedeanThetaJetCLM {f : ℕ} {G : Type*} [MeasurableSpace G]
    {H F F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (D : ArchimedeanThetaJetDatum f) (μ : Measure G) (π : G → H →ₗ[ℂ] H)
    (v₀ : H) (Φ : G → F) (J : F →L[ℂ] F')
    (hS : HasDiscreteSeriesSchurOrtho D μ (fun g x ↦ π g x))
    (hΦ : Integrable (fun g ↦ ‖Φ g‖ ^ 2) μ)
    (hint : ∀ u : H, Integrable (fun g ↦ (@inner ℂ H _ v₀ (π g u)) • Φ g) μ) :
    H →L[ℂ] F' :=
  LinearMap.mkContinuous (archimedeanThetaJetLinearMap D μ π v₀ Φ J hint)
    (|archimedeanCmPeriodFactor D| * ‖J‖ * ‖v₀‖ *
      Real.sqrt (∫ g, ‖Φ g‖ ^ 2 ∂μ) / Real.sqrt D.dPi)
    (norm_archimedeanThetaJetLinearMap_le D μ π v₀ Φ J hS hΦ hint)

/-- Pointwise evaluation formula for `archimedeanThetaJetCLM`. -/
@[simp]
theorem archimedeanThetaJetCLM_apply {f : ℕ} {G : Type*} [MeasurableSpace G]
    {H F F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (D : ArchimedeanThetaJetDatum f) (μ : Measure G) (π : G → H →ₗ[ℂ] H)
    (v₀ : H) (Φ : G → F) (J : F →L[ℂ] F')
    (hS : HasDiscreteSeriesSchurOrtho D μ (fun g x ↦ π g x))
    (hΦ : Integrable (fun g ↦ ‖Φ g‖ ^ 2) μ)
    (hint : ∀ u : H, Integrable (fun g ↦ (@inner ℂ H _ v₀ (π g u)) • Φ g) μ) (u : H) :
    archimedeanThetaJetCLM D μ π v₀ Φ J hS hΦ hint u =
      archimedeanThetaJet D μ (fun g x ↦ π g x) v₀ Φ J u := by rfl

/-- **Archimedean Discrete-Series Theta-Jet Operator Norm Bound** (J.-S. Li 1989, 1992;
A. Paul 1998, 2005; V. Bargmann 1961): under `HasDiscreteSeriesSchurOrtho D μ π` and a
Bargmann–Fock jet operator bound `‖J‖ ≤ √(archimedeanJetFactorial D)`, the operator norm of
`archimedeanThetaJetCLM` satisfies
`‖archimedeanThetaJetCLM ...‖ ≤ |archimedeanCmPeriodFactor D| * √(archimedeanJetFactorial D) *`
`‖v₀‖ * √(∫ ‖Φ g‖² ∂μ) / √D.dPi`. -/
theorem discreteSeries_thetaJet_archimedean_opNorm_le {f : ℕ} {G : Type*} [MeasurableSpace G]
    {H F F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (D : ArchimedeanThetaJetDatum f) (μ : Measure G) (π : G → H →ₗ[ℂ] H)
    (v₀ : H) (Φ : G → F) (J : F →L[ℂ] F')
    (hS : HasDiscreteSeriesSchurOrtho D μ (fun g x ↦ π g x))
    (hΦ : Integrable (fun g ↦ ‖Φ g‖ ^ 2) μ)
    (hint : ∀ u : H, Integrable (fun g ↦ (@inner ℂ H _ v₀ (π g u)) • Φ g) μ)
    (hJ : ‖J‖ ≤ Real.sqrt (archimedeanJetFactorial D)) :
    ‖archimedeanThetaJetCLM D μ π v₀ Φ J hS hΦ hint‖ ≤
      archimedeanThetaJetOpBound D ‖v₀‖ (∫ g, ‖Φ g‖ ^ 2 ∂μ) := by
  have hbound_nn : 0 ≤ archimedeanThetaJetOpBound D ‖v₀‖ (∫ g, ‖Φ g‖ ^ 2 ∂μ) := by
    unfold archimedeanThetaJetOpBound
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nn fun u ↦ ?_
  have h1 := norm_archimedeanThetaJetLinearMap_le D μ π v₀ Φ J hS hΦ hint u
  have hJ_mul : |archimedeanCmPeriodFactor D| * ‖J‖ * ‖v₀‖ *
        Real.sqrt (∫ g, ‖Φ g‖ ^ 2 ∂μ) / Real.sqrt D.dPi ≤
      archimedeanThetaJetOpBound D ‖v₀‖ (∫ g, ‖Φ g‖ ^ 2 ∂μ) := by
    unfold archimedeanThetaJetOpBound
    gcongr
  exact h1.trans (mul_le_mul_of_nonneg_right hJ_mul (norm_nonneg u))

/-- Canonical Bargmann–Fock specialization of `discreteSeries_thetaJet_archimedean_opNorm_le`
with `J := bargmannJetCLM D`, discharging `hJ` unconditionally from `opNorm_bargmannJetCLM_eq`. -/
theorem discreteSeries_thetaJet_canonicalFock_opNorm_le {f : ℕ} {G : Type*} [MeasurableSpace G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : ArchimedeanThetaJetDatum f) (μ : Measure G) (π : G → H →ₗ[ℂ] H)
    (v₀ : H) (Φ : G → EuclideanSpace ℂ (FockJetIndex D))
    (hS : HasDiscreteSeriesSchurOrtho D μ (fun g x ↦ π g x))
    (hΦ : Integrable (fun g ↦ ‖Φ g‖ ^ 2) μ)
    (hint : ∀ u : H, Integrable (fun g ↦ (@inner ℂ H _ v₀ (π g u)) • Φ g) μ) :
    ‖archimedeanThetaJetCLM D μ π v₀ Φ (bargmannJetCLM D) hS hΦ hint‖ ≤
      archimedeanThetaJetOpBound D ‖v₀‖ (∫ g, ‖Φ g‖ ^ 2 ∂μ) :=
  discreteSeries_thetaJet_archimedean_opNorm_le D μ π v₀ Φ (bargmannJetCLM D) hS hΦ hint
    (opNorm_bargmannJetCLM_eq D).le

/-- **Logarithmic Form of `discreteSeries_thetaJet_archimedean_opNorm_le`**: splits the upper
bound into the Bargmann–Fock factorial log-ratio, the discrete-series formal-degree term
`-(1 / 2) log D.dPi`, the reference/kernel `L²`-norm logs, and the CM-period/discriminant term
`W_tot * (2 log D.omegaCS - (1 / 2) log |D.dK|)`. -/
theorem log_opNorm_discreteSeries_thetaJet_le {f : ℕ} {G : Type*} [MeasurableSpace G]
    {H F F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (D : ArchimedeanThetaJetDatum f) (μ : Measure G) (π : G → H →ₗ[ℂ] H)
    (v₀ : H) (Φ : G → F) (J : F →L[ℂ] F')
    (hS : HasDiscreteSeriesSchurOrtho D μ (fun g x ↦ π g x))
    (hΦ : Integrable (fun g ↦ ‖Φ g‖ ^ 2) μ)
    (hint : ∀ u : H, Integrable (fun g ↦ (@inner ℂ H _ v₀ (π g u)) • Φ g) μ)
    (hJ : ‖J‖ ≤ Real.sqrt (archimedeanJetFactorial D))
    (hΩ : 0 < D.omegaCS) (hd : D.dK ≠ 0)
    (hv₀ : 0 < ‖v₀‖) (hE : 0 < ∫ g, ‖Φ g‖ ^ 2 ∂μ)
    (hT : 0 < ‖archimedeanThetaJetCLM D μ π v₀ Φ J hS hΦ hint‖) :
    Real.log ‖archimedeanThetaJetCLM D μ π v₀ Φ J hS hΦ hint‖ ≤
      (1 / 2 : ℝ) * (∑ i : Fin f,
          (Real.log (((D.w i + D.a).factorial : ℕ) : ℝ) -
            Real.log (((D.w i).factorial : ℕ) : ℝ))) -
        (1 / 2 : ℝ) * Real.log D.dPi + Real.log ‖v₀‖ +
        (1 / 2 : ℝ) * Real.log (∫ g, ‖Φ g‖ ^ 2 ∂μ) +
        (archimedeanJetWeightTotal D : ℝ) *
          (2 * Real.log D.omegaCS - (1 / 2 : ℝ) * Real.log (D.dK.natAbs : ℝ)) := by
  have hle := discreteSeries_thetaJet_archimedean_opNorm_le D μ π v₀ Φ J hS hΦ hint hJ
  have hlog := Real.log_le_log hT hle
  have hcm_pos := archimedeanCmPeriodFactor_pos D hΩ hd
  have hfac_pos := archimedeanJetFactorial_pos D
  have hsqrt_fac : 0 < Real.sqrt (archimedeanJetFactorial D) := Real.sqrt_pos.mpr hfac_pos
  have hsqrt_E : 0 < Real.sqrt (∫ g, ‖Φ g‖ ^ 2 ∂μ) := Real.sqrt_pos.mpr hE
  have hsqrt_d : 0 < Real.sqrt D.dPi := Real.sqrt_pos.mpr hS.1
  have hrhs : Real.log (archimedeanThetaJetOpBound D ‖v₀‖ (∫ g, ‖Φ g‖ ^ 2 ∂μ)) =
      (1 / 2 : ℝ) * (∑ i : Fin f,
          (Real.log (((D.w i + D.a).factorial : ℕ) : ℝ) -
            Real.log (((D.w i).factorial : ℕ) : ℝ))) -
        (1 / 2 : ℝ) * Real.log D.dPi + Real.log ‖v₀‖ +
        (1 / 2 : ℝ) * Real.log (∫ g, ‖Φ g‖ ^ 2 ∂μ) +
        (archimedeanJetWeightTotal D : ℝ) *
          (2 * Real.log D.omegaCS - (1 / 2 : ℝ) * Real.log (D.dK.natAbs : ℝ)) := by
    unfold archimedeanThetaJetOpBound
    rw [abs_of_pos hcm_pos,
      Real.log_div (by positivity) hsqrt_d.ne',
      Real.log_mul (by positivity) hsqrt_E.ne',
      Real.log_mul (by positivity) hv₀.ne',
      Real.log_mul hcm_pos.ne' hsqrt_fac.ne',
      Real.log_sqrt hfac_pos.le, Real.log_sqrt hE.le, Real.log_sqrt hS.1.le,
      log_archimedeanJetFactorial D, log_archimedeanCmPeriodFactor D hΩ hd]
    ring
  linarith

end DiscreteSeriesSchurOrtho

/-! ## Section 4: Closed `0`-Binder Non-Abelian Realization & Drop-One Sharpness -/

section GroundWitnessAndSharpness

/-- Explicit irreducible `2`-dimensional unitary representation of the dihedral group `D₄`
(indexed by `Fin 4 × Bool`) on `EuclideanSpace ℂ (Fin 2)`: `(r, false)` acts by
`diag(i^r, (-i)^r)` and `(r, true)` acts by the anti-diagonal reflection
`[[0, i^r], [(-i)^r, 0]]`. -/
@[expose]
noncomputable def dihedral4Rep (g : Fin 4 × Bool) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x :=
    WithLp.toLp 2 (fun j : Fin 2 ↦
      if g.2 then
        if j = 0 then (Complex.I ^ g.1.val) * x.ofLp 1
        else ((-Complex.I) ^ g.1.val) * x.ofLp 0
      else
        if j = 0 then (Complex.I ^ g.1.val) * x.ofLp 0
        else ((-Complex.I) ^ g.1.val) * x.ofLp 1)
  map_add' x y := by
    ext j
    cases g.2 <;> fin_cases j <;> simp [mul_add]
  map_smul' c x := by
    ext j
    cases g.2 <;> fin_cases j <;> simp <;> ring

/-- Canonical `0`-binder ground datum over `ℚ(i)` (`dK = -4`) with `f = 1`, `w = ![2]`, `a = 1`,
and formal degree `dPi = 1 / 4` matching `dihedral4Rep` under counting measure. -/
@[expose]
noncomputable def dihedral4GroundDatum : ArchimedeanThetaJetDatum 1 :=
  ArchimedeanThetaJetDatum.ofImagQuad (1 / 4 : ℝ) 1 (fun _ ↦ 2) (-4)

/-- Discrete-series Schur orthogonality for the irreducible `2`-dimensional representation
`dihedral4Rep` of `D₄` under counting measure (`dPi = 1 / 4`). -/
theorem dihedral4Rep_schurOrtho :
    HasDiscreteSeriesSchurOrtho dihedral4GroundDatum
      (Measure.count : Measure (Fin 4 × Bool)) (fun g x ↦ dihedral4Rep g x) := by
  refine ⟨by unfold dihedral4GroundDatum ArchimedeanThetaJetDatum.ofImagQuad; norm_num,
    fun _ _ _ _ ↦ Integrable.of_finite, fun u₁ u₂ v₁ v₂ ↦ ?_⟩
  rw [MeasureTheory.integral_count, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.sum_univ_four]
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    dihedral4Rep, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.isValue, Bool.false_eq_true, ↓reduceIte, h10,
    dihedral4GroundDatum, ArchimedeanThetaJetDatum.ofImagQuad,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  have hv3 : (3 : Fin 4).val = 3 := by decide
  rw [hv3]
  have hI0 : (Complex.I : ℂ) ^ 0 = 1 := pow_zero _
  have hI1 : (Complex.I : ℂ) ^ 1 = Complex.I := pow_one _
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Complex.I_sq]; ring
  have hmI0 : (-Complex.I : ℂ) ^ 0 = 1 := pow_zero _
  have hmI1 : (-Complex.I : ℂ) ^ 1 = -Complex.I := pow_one _
  have hmI2 : (-Complex.I : ℂ) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have hmI3 : (-Complex.I : ℂ) ^ 3 = Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, neg_sq, Complex.I_sq]; ring
  rw [hI0, hI1, hI2, hI3, hmI0, hmI1, hmI2, hmI3]
  simp only [Pi.star_apply, Complex.star_def, map_add, map_mul, map_neg, map_one, Complex.conj_I,
    starRingEnd_self_apply]
  rw [show (((1 / 4 : ℝ) : ℂ)⁻¹) = (4 : ℂ) by push_cast; norm_num]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Canonical top-weight Bargmann–Fock oscillator kernel on `Fin 4 × Bool` attaining the
`D₄` discrete-series theta-jet operator norm bound. -/
@[expose]
noncomputable def dihedral4GroundPhi :
    (Fin 4 × Bool) → EuclideanSpace ℂ (FockJetIndex dihedral4GroundDatum) :=
  fun g ↦
    star (@inner ℂ (EuclideanSpace ℂ (Fin 2)) _
      (EuclideanSpace.single (0 : Fin 2) 1)
      (dihedral4Rep g (EuclideanSpace.single (0 : Fin 2) 1))) •
      EuclideanSpace.single (fockJetTopIndex dihedral4GroundDatum) (1 : ℂ)

/-- **Closed `0`-Binder Non-Abelian Ground Realization (`D₄` + `ℚ(i)`)**: verifies
`HasDiscreteSeriesSchurOrtho` for the irreducible `2`-dimensional representation `dihedral4Rep`,
exact Bargmann–Fock jet norm `‖bargmannJetCLM‖ = √3`, strict positivity of the `ℚ(i)` CM period
factor, and **exact attainment** of `discreteSeries_thetaJet_archimedean_opNorm_le`. -/
theorem dihedral4_thetaJet_ground_realization :
    let D := dihedral4GroundDatum
    let μ : Measure (Fin 4 × Bool) := Measure.count
    let v₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let Φ := dihedral4GroundPhi
    let hΦ : Integrable (fun g ↦ ‖Φ g‖ ^ 2) μ := Integrable.of_finite
    let hint : ∀ u, Integrable (fun g ↦ (@inner ℂ _ _ v₀ (dihedral4Rep g u)) • Φ g) μ :=
      fun _ ↦ Integrable.of_finite
    let T := archimedeanThetaJetCLM D μ dihedral4Rep v₀ Φ (bargmannJetCLM D)
      dihedral4Rep_schurOrtho hΦ hint
    HasDiscreteSeriesSchurOrtho D μ (fun g x ↦ dihedral4Rep g x) ∧
      archimedeanJetFactorial D = 3 ∧
      ‖bargmannJetCLM D‖ = Real.sqrt 3 ∧
      0 < archimedeanCmPeriodFactor D ∧
      ∫ g, ‖Φ g‖ ^ 2 ∂μ = 4 ∧
      ‖T‖ = archimedeanThetaJetOpBound D ‖v₀‖ (∫ g, ‖Φ g‖ ^ 2 ∂μ) ∧
      ‖T‖ = 4 * Real.sqrt 3 * archimedeanCmPeriodFactor D := by
  intro D μ v₀ Φ hΦ hint T
  have hfac : archimedeanJetFactorial D = 3 := by
    unfold archimedeanJetFactorial D dihedral4GroundDatum ArchimedeanThetaJetDatum.ofImagQuad
    simp [Nat.factorial]
    norm_num
  have hJ : ‖bargmannJetCLM D‖ = Real.sqrt 3 := by
    rw [opNorm_bargmannJetCLM_eq, hfac]
  have hcm_pos : 0 < archimedeanCmPeriodFactor D := by
    refine archimedeanCmPeriodFactor_pos D ?_ (by decide)
    exact chowlaSelbergPeriod_pos (by decide)
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
  have hE : ∫ g, ‖Φ g‖ ^ 2 ∂μ = 4 := by
    have hpt : (fun g ↦ ‖Φ g‖ ^ 2) =
        fun g ↦ ‖@inner ℂ (EuclideanSpace ℂ (Fin 2)) _ v₀ (dihedral4Rep g v₀)‖ ^ 2 := by
      funext g
      dsimp only [Φ, dihedral4GroundPhi]
      rw [norm_smul, norm_star, show ‖EuclideanSpace.single (fockJetTopIndex D) (1 : ℂ)‖ = 1
        by simp, mul_one]
    rw [hpt, (dihedral4Rep_schurOrtho.sq_norm_integral v₀ v₀).2, hv₀_norm]
    unfold dihedral4GroundDatum ArchimedeanThetaJetDatum.ofImagQuad
    norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsqrt14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hbound_val : archimedeanThetaJetOpBound D ‖v₀‖ (∫ g, ‖Φ g‖ ^ 2 ∂μ) =
      4 * Real.sqrt 3 * archimedeanCmPeriodFactor D := by
    unfold archimedeanThetaJetOpBound
    rw [abs_of_pos hcm_pos, hfac, hv₀_norm, hE]
    have hd : D.dPi = 1 / 4 := rfl
    rw [hd, hsqrt4, hsqrt14]
    ring
  have hTeval : T v₀ = ((4 * Real.sqrt 3 * archimedeanCmPeriodFactor D : ℝ) : ℂ) •
      EuclideanSpace.single (fockJetTopIndex D) (1 : ℂ) := by
    change (archimedeanCmPeriodFactor D : ℂ) •
      bargmannJetCLM D (∫ g, (@inner ℂ _ _ v₀ (dihedral4Rep g v₀)) • Φ g ∂μ) = _
    have hfun : (fun g ↦ (@inner ℂ _ _ v₀ (dihedral4Rep g v₀)) • Φ g) =
        fun g ↦ ((‖@inner ℂ _ _ v₀ (dihedral4Rep g v₀)‖ ^ 2 : ℝ) : ℂ) •
          EuclideanSpace.single (fockJetTopIndex D) (1 : ℂ) := by
      funext g
      dsimp only [Φ, dihedral4GroundPhi]
      rw [smul_smul, mul_star_self_eq_norm_sq_cast]
    rw [hfun, integral_smul_const]
    have hcoeff : ∫ g, ((‖@inner ℂ _ _ v₀ (dihedral4Rep g v₀)‖ ^ 2 : ℝ) : ℂ) ∂μ = (4 : ℂ) := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        (dihedral4Rep_schurOrtho.sq_norm_integral v₀ v₀).1
      have hreal : ∫ g, ‖@inner ℂ (EuclideanSpace ℂ (Fin 2)) _ v₀ (dihedral4Rep g v₀)‖ ^ 2 ∂μ =
          4 := by
        rw [(dihedral4Rep_schurOrtho.sq_norm_integral v₀ v₀).2, hv₀_norm]
        unfold dihedral4GroundDatum ArchimedeanThetaJetDatum.ofImagQuad
        norm_num
      change ∫ g, Complex.ofRealCLM
        (‖@inner ℂ (EuclideanSpace ℂ (Fin 2)) _ v₀ (dihedral4Rep g v₀)‖ ^ 2) ∂μ = (4 : ℂ)
      rw [hcomm, hreal]
      norm_num
    rw [hcoeff, map_smul, bargmannJetCLM_single_top, hfac, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hTnorm : ‖T‖ = 4 * Real.sqrt 3 * archimedeanCmPeriodFactor D := by
    apply le_antisymm
    · exact (discreteSeries_thetaJet_canonicalFock_opNorm_le D μ dihedral4Rep v₀ Φ
        dihedral4Rep_schurOrtho hΦ hint).trans_eq hbound_val
    · have hle := T.le_opNorm v₀
      rw [hTeval, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 4 * Real.sqrt 3 * archimedeanCmPeriodFactor D),
        show ‖EuclideanSpace.single (fockJetTopIndex D) (1 : ℂ)‖ = 1 by simp,
        hv₀_norm, mul_one, mul_one] at hle
      exact hle
  exact ⟨dihedral4Rep_schurOrtho, hfac, hJ, hcm_pos, hE, hTnorm.trans hbound_val.symm, hTnorm⟩

/-- **Closed `0`-Binder Drop-One Sharpness Suite**: proves necessity of each main
hypothesis in `discreteSeries_thetaJet_archimedean_opNorm_le` on strictly non-degenerate
positive parameters:
1. Inflating the formal degree `dPi` to any `d' > 1 / 4` strictly violates the operator-norm
   bound on the `D₄` ground realization;
2. Dropping the Bargmann–Fock jet order from `a = 1` to `a = 0` (keeping total weight `3`)
   strictly underestimates the operator norm (missing the factor `√3 > 1`);
3. Non-positive formal degree `dPi ≤ 0` rules out `HasDiscreteSeriesSchurOrtho` universally;
4. Increasing the nonzero discriminant magnitude from `|-4| = 4` to any `|d'| > 4` preserves
   `0 < archimedeanCmPeriodFactor` while strictly violating the operator-norm bound; and
5. Shrinking the positive CM period `Ω_CS` to `c * Ω_CS` (`0 < c < 1`) preserves
   `0 < archimedeanCmPeriodFactor` while strictly violating the operator-norm bound. -/
theorem discreteSeries_thetaJet_dropOne_sharpness :
    let D := dihedral4GroundDatum
    let μ : Measure (Fin 4 × Bool) := Measure.count
    let v₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let Φ := dihedral4GroundPhi
    let hΦ : Integrable (fun g ↦ ‖Φ g‖ ^ 2) μ := Integrable.of_finite
    let hint : ∀ u, Integrable (fun g ↦ (@inner ℂ _ _ v₀ (dihedral4Rep g u)) • Φ g) μ :=
      fun _ ↦ Integrable.of_finite
    let T := archimedeanThetaJetCLM D μ dihedral4Rep v₀ Φ (bargmannJetCLM D)
      dihedral4Rep_schurOrtho hΦ hint
    (∀ d' : ℝ, (1 / 4 : ℝ) < d' →
      archimedeanThetaJetOpBound { D with dPi := d' } ‖v₀‖ (∫ g, ‖Φ g‖ ^ 2 ∂μ) < ‖T‖) ∧
    (archimedeanThetaJetOpBound { D with a := 0, w := fun (_ : Fin 1) ↦ 3 }
        ‖v₀‖ (∫ g, ‖Φ g‖ ^ 2 ∂μ) < ‖T‖) ∧
    (∀ d₀ : ℝ, d₀ ≤ 0 →
      ¬ HasDiscreteSeriesSchurOrtho { D with dPi := d₀ } μ (fun g x ↦ dihedral4Rep g x)) ∧
    (∀ d' : ℤ, 4 < d'.natAbs →
      0 < archimedeanCmPeriodFactor { D with dK := d' } ∧
      archimedeanThetaJetOpBound { D with dK := d' } ‖v₀‖ (∫ g, ‖Φ g‖ ^ 2 ∂μ) < ‖T‖) ∧
    (∀ c : ℝ, 0 < c → c < 1 →
      0 < archimedeanCmPeriodFactor { D with omegaCS := c * D.omegaCS } ∧
      archimedeanThetaJetOpBound { D with omegaCS := c * D.omegaCS }
        ‖v₀‖ (∫ g, ‖Φ g‖ ^ 2 ∂μ) < ‖T‖) := by
  intro D μ v₀ Φ hΦ hint T
  obtain ⟨_, hfac, _, hcm_pos, hE, hT_eq_bound, hT_val⟩ := dihedral4_thetaJet_ground_realization
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsqrt14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hd_val : D.dPi = 1 / 4 := rfl
  have hΩ_pos : 0 < D.omegaCS := chowlaSelbergPeriod_pos (by decide)
  have htotD : archimedeanJetWeightTotal D = 3 := by
    unfold archimedeanJetWeightTotal D dihedral4GroundDatum ArchimedeanThetaJetDatum.ofImagQuad
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d' hd'
    rw [hT_eq_bound]
    unfold archimedeanThetaJetOpBound
    have hcm_eq : archimedeanCmPeriodFactor { D with dPi := d' } =
        archimedeanCmPeriodFactor D := rfl
    have hfac_eq : archimedeanJetFactorial { D with dPi := d' } =
        archimedeanJetFactorial D := rfl
    rw [hcm_eq, hfac_eq, abs_of_pos hcm_pos, hfac, hv₀_norm, hE]
    have hnum_pos : 0 < archimedeanCmPeriodFactor D * Real.sqrt 3 * 1 * Real.sqrt 4 := by
      positivity
    have hsqrt_lt : Real.sqrt D.dPi < Real.sqrt d' := by
      rw [hd_val]
      exact Real.sqrt_lt_sqrt (by norm_num) hd'
    have hsqrt_pos : 0 < Real.sqrt D.dPi := by
      rw [hd_val]
      exact Real.sqrt_pos.mpr (by norm_num)
    exact div_lt_div_of_pos_left hnum_pos hsqrt_pos hsqrt_lt
  · rw [hT_val]
    unfold archimedeanThetaJetOpBound
    have htot_eq : archimedeanJetWeightTotal { D with a := 0, w := fun (_ : Fin 1) ↦ 3 } =
        archimedeanJetWeightTotal D := by
      unfold archimedeanJetWeightTotal D dihedral4GroundDatum ArchimedeanThetaJetDatum.ofImagQuad
      simp
    have hcm_eq : archimedeanCmPeriodFactor { D with a := 0, w := fun (_ : Fin 1) ↦ 3 } =
        archimedeanCmPeriodFactor D := by
      unfold archimedeanCmPeriodFactor
      rw [htot_eq]
    have hfac0 : archimedeanJetFactorial { D with a := 0, w := fun (_ : Fin 1) ↦ 3 } = 1 :=
      archimedeanJetFactorial_zero_jet _ rfl
    rw [hcm_eq, hfac0, abs_of_pos hcm_pos, Real.sqrt_one, hv₀_norm, hE]
    have hd : ({ D with a := 0, w := fun (_ : Fin 1) ↦ 3 }).dPi = 1 / 4 := rfl
    rw [hd, hsqrt4, hsqrt14]
    have h1lt : (1 : ℝ) < Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  · intro d₀ hd₀ hS
    exact not_lt_of_ge hd₀ hS.1
  · intro d' hd'
    have hd'_ne : d' ≠ 0 := by intro h; subst h; simp at hd'
    have hcm'_pos : 0 < archimedeanCmPeriodFactor { D with dK := d' } :=
      archimedeanCmPeriodFactor_pos _ hΩ_pos hd'_ne
    have hcm_lt : archimedeanCmPeriodFactor { D with dK := d' } <
        archimedeanCmPeriodFactor D := by
      unfold archimedeanCmPeriodFactor
      have htot' : archimedeanJetWeightTotal { D with dK := d' } = 3 := htotD
      rw [htot', htotD]
      have hdD : ((D.dK.natAbs : ℕ) : ℝ) = 4 := by
        have h : D.dK.natAbs = 4 := by decide
        rw [h]; norm_num
      have hd'_lt : (4 : ℝ) < (d'.natAbs : ℝ) := by exact_mod_cast hd'
      have hrpow_lt : (d'.natAbs : ℝ) ^ (-((3 : ℝ) / 2)) < (4 : ℝ) ^ (-((3 : ℝ) / 2)) := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _)
          (Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 4) hd'_lt (by norm_num))
      change D.omegaCS ^ (2 * 3) * (d'.natAbs : ℝ) ^ (-(((3 : ℕ) : ℝ) / 2)) <
        D.omegaCS ^ (2 * 3) * (D.dK.natAbs : ℝ) ^ (-(((3 : ℕ) : ℝ) / 2))
      rw [hdD]
      push_cast
      exact mul_lt_mul_of_pos_left hrpow_lt (pow_pos hΩ_pos _)
    refine ⟨hcm'_pos, ?_⟩
    rw [hT_val]
    unfold archimedeanThetaJetOpBound
    have hfac' : archimedeanJetFactorial { D with dK := d' } = 3 := hfac
    rw [abs_of_pos hcm'_pos, hfac', hv₀_norm, hE]
    change archimedeanCmPeriodFactor { D with dK := d' } * Real.sqrt 3 * 1 * Real.sqrt 4 /
        Real.sqrt (1 / 4) < 4 * Real.sqrt 3 * archimedeanCmPeriodFactor D
    rw [hsqrt4, hsqrt14]
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  · intro c hc hc1
    have hd_ne : ({ D with omegaCS := c * D.omegaCS }).dK ≠ 0 := by
      change (-4 : ℤ) ≠ 0; decide
    have hcm'_pos : 0 < archimedeanCmPeriodFactor { D with omegaCS := c * D.omegaCS } :=
      archimedeanCmPeriodFactor_pos _ (mul_pos hc hΩ_pos) hd_ne
    have hcm_eq : archimedeanCmPeriodFactor { D with omegaCS := c * D.omegaCS } =
        c ^ 6 * archimedeanCmPeriodFactor D := by
      unfold archimedeanCmPeriodFactor
      have htot' : archimedeanJetWeightTotal { D with omegaCS := c * D.omegaCS } = 3 := htotD
      rw [htot', htotD]
      change (c * D.omegaCS) ^ (2 * 3) * (D.dK.natAbs : ℝ) ^ (-(((3 : ℕ) : ℝ) / 2)) =
        c ^ 6 * (D.omegaCS ^ (2 * 3) * (D.dK.natAbs : ℝ) ^ (-(((3 : ℕ) : ℝ) / 2)))
      rw [mul_pow]
      ring
    have hc6 : c ^ 6 < 1 := pow_lt_one₀ hc.le hc1 (by norm_num)
    have hcm_lt : archimedeanCmPeriodFactor { D with omegaCS := c * D.omegaCS } <
        archimedeanCmPeriodFactor D := by
      rw [hcm_eq]
      nlinarith
    refine ⟨hcm'_pos, ?_⟩
    rw [hT_val]
    unfold archimedeanThetaJetOpBound
    have hfac' : archimedeanJetFactorial { D with omegaCS := c * D.omegaCS } = 3 := hfac
    rw [abs_of_pos hcm'_pos, hfac', hv₀_norm, hE]
    change archimedeanCmPeriodFactor { D with omegaCS := c * D.omegaCS } * Real.sqrt 3 * 1 *
        Real.sqrt 4 / Real.sqrt (1 / 4) < 4 * Real.sqrt 3 * archimedeanCmPeriodFactor D
    rw [hsqrt4, hsqrt14]
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

end GroundWitnessAndSharpness

end PaperLib.SiegelWeil

end
