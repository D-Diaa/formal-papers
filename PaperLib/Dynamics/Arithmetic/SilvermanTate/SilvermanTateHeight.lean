/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.WeilHeightNorthcott.ProjectiveWeilNorthcott
public import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
public import PaperLib.NumberTheory.FaltingsMordell.CallSilverman
public import PaperLib.NumberTheory.Height.PolyEval

import PaperLib.NumberTheory.Height.ProjectiveNorthcott
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.MvPolynomial
import TauCeti.NumberTheory.Height.NumberField

/-!
# Silverman–Tate Canonical Heights, Algebraic Preperiodicity, Involution Pairs, and Family Variation

This module extends `Height.dynamicalHeight` with Cauchy rate bounds, Northcott nonnegativity,
and single-map preperiodicity characterizations; constructs the absolute Silverman–Tate canonical
height `Projectivization.absCanonicalAlgClosedHomogHeight` over arbitrary characteristic-zero
algebraic extensions (including `AlgebraicClosure ℚ`); develops Silverman's (1991) canonical
heights `Height.involutionPairPlusHeight` and `Height.involutionPairMinusHeight` for pairs of
non-commuting involutions; and establishes uniform family-variation bounds with concrete Markov
and quadratic-family witnesses under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Cauchy rate, Northcott nonnegativity, and preperiodicity for `Height.dynamicalHeight`**:
   `Height.abs_iterate_div_pow_sub_le`, `Height.dynamicalHeight_nonneg_of_northcott`,
   `Height.dynamicalHeight_eq_zero_iff_mem_singlePreperiodicSet`.
2. **Projective morphisms over algebraic extensions**:
   `Projectivization.absCanonicalAlgClosedHomogHeight`, `_def`,
   `Projectivization.isQuasiScalingHeight_absTupleHeight_algClosedHomogEvalMap`,
   `@[simp] Projectivization.absCanonicalAlgClosedHomogHeight_algClosedHomogEvalMap`,
   `Projectivization.absCanonicalAlgClosedHomogHeight_iterate`,
   `Projectivization.exists_abs_absCanonicalAlgClosedHomogHeight_sub_logTupleHeight_le`,
   `Projectivization.absCanonicalAlgClosedHomogHeight_nonneg`,
   `Projectivization.absCanonicalAlgClosedHomogHeight_eq_div_finrank`, and
   `Projectivization.absCanonicalAlgClosedHomogHeight_eq_zero_iff_preperiodic`.
3. **Pairs of non-commuting involutions (Silverman 1991)**:
   `Height.involutionPairEigenvalue` (with `_def`, `_one_lt`, `_sq_eq`, `_add_inv`),
   `Height.involutionPairPlusHeight` and `Height.involutionPairMinusHeight` (with `_def`,
   `_isQuasiScaling`, `_comp`, `_apply_snd`, `_apply_fst`, `_nonneg`),
   `Height.involutionPairHeight_eq_zero_iff_preperiodic`, and the concrete Markov involution-pair
   non-vacuity witness `Height.involutionPairHeight_markov_witness`.
4. **Family variation bounds and quadratic family witness**:
   `Height.canonicalHeightPair_familyVariation_bound`,
   `Projectivization.projectiveMorphism_familyVariation_bound`,
   `MvPolynomial.quadFamilyPoly` / `MvPolynomial.quadFamilyCofactor` (with full `_def`/evaluation
   APIs), and `Projectivization.absCanonicalAlgClosedHomogHeight_quadFamily_witness`.
-/

open scoped LinearAlgebra.Projectivization Topology

public section

open Filter MvPolynomial Projectivization

/-! ### 1. Cauchy rate, Northcott nonnegativity,
  and preperiodic locus for `Height.dynamicalHeight` -/

namespace Height

section DynamicalHeightExtensions

/-- Explicit Cauchy rate bound for normalized iterates `h (φ^[n] x) / d ^ n` under
quasi-scaling `|h (φ y) - d * h y| ≤ C` (`1 < d`). -/
theorem abs_iterate_div_pow_sub_le {X : Type*} {φ : X → X} {d C : ℝ} {h : X → ℝ}
    (hd : 1 < d) (hC : ∀ y : X, |h (φ y) - d * h y| ≤ C)
    (x : X) {m n : ℕ} (hmn : m ≤ n) :
    |h (φ^[n] x) / d ^ n - h (φ^[m] x) / d ^ m| ≤ 2 * C / ((d - 1) * d ^ m) := by
  have hd_pos : 0 < d := by linarith
  have hd_sub_pos : 0 < d - 1 := sub_pos.mpr hd
  have hm_pos : 0 < d ^ m := pow_pos hd_pos m
  have hpow_le : d ^ m ≤ d ^ n := pow_le_pow_right₀ hd.le hmn
  have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg _) (hC x)
  have hinv_le : C / ((d - 1) * d ^ n) ≤ C / ((d - 1) * d ^ m) := by gcongr
  have hn_bd := abs_div_pow_sub_dynamicalHeight_le hd hC x n
  have hm_bd := abs_div_pow_sub_dynamicalHeight_le hd hC x m
  have htri := abs_sub_le (h (φ^[n] x) / d ^ n) (dynamicalHeight φ d h x)
    (h (φ^[m] x) / d ^ m)
  rw [abs_sub_comm (dynamicalHeight φ d h x) (h (φ^[m] x) / d ^ m)] at htri
  calc |h (φ^[n] x) / d ^ n - h (φ^[m] x) / d ^ m|
      ≤ |h (φ^[n] x) / d ^ n - dynamicalHeight φ d h x| +
          |h (φ^[m] x) / d ^ m - dynamicalHeight φ d h x| := htri
    _ ≤ C / ((d - 1) * d ^ n) + C / ((d - 1) * d ^ m) := add_le_add hn_bd hm_bd
    _ ≤ C / ((d - 1) * d ^ m) + C / ((d - 1) * d ^ m) := add_le_add hinv_le le_rfl
    _ = 2 * C / ((d - 1) * d ^ m) := by ring

private lemma bddBelow_range_of_northcott {X : Type*} (h : X → ℝ) [Northcott h] :
    BddBelow (Set.range h) := by
  classical
  let S : Finset X := (Northcott.finite_le (h := h) (0 : ℝ)).toFinset
  by_cases hS : S.Nonempty
  · refine ⟨min 0 (S.inf' hS h), ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : h x ≤ 0
    · exact (min_le_right _ _).trans (Finset.inf'_le h
        ((Northcott.finite_le (h := h) (0 : ℝ)).mem_toFinset.mpr hx))
    · push Not at hx; exact (min_le_left _ _).trans hx.le
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_contra hx; push Not at hx
    exact hS ⟨x, (Northcott.finite_le (h := h) (0 : ℝ)).mem_toFinset.mpr hx.le⟩

/-- Nonnegativity of `Height.dynamicalHeight` under `[Northcott h]`. -/
theorem dynamicalHeight_nonneg_of_northcott {X : Type*} {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) [Northcott h] (x : X) :
    0 ≤ dynamicalHeight φ d h x :=
  dynamicalHeight_nonneg_of_bddBelow hh (bddBelow_range_of_northcott h) x

/-- **Single-map preperiodic set characterization** for `Height.dynamicalHeight` under
`[Northcott h]`: `dynamicalHeight φ d h x = 0 ↔ x ∈ Dynamics.singlePreperiodicSet φ`. -/
theorem dynamicalHeight_eq_zero_iff_mem_singlePreperiodicSet {X : Type*} {φ : X → X}
    {d : ℝ} {h : X → ℝ} (hh : IsQuasiScalingHeight φ d h) [Northcott h] (x : X) :
    dynamicalHeight φ d h x = 0 ↔ x ∈ Dynamics.singlePreperiodicSet φ := by
  rw [dynamicalHeight_eq_zero_iff_exists_iterate_eq hh x, Dynamics.mem_singlePreperiodicSet_iff]

end DynamicalHeightExtensions

end Height

/-! ### 2. Absolute Silverman–Tate height for projective morphisms over algebraic extensions -/

namespace Projectivization

section ProjectiveMorphismsOverExtensions

private lemma log_absTupleHeight_mk {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {ι : Type*} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    Real.log (TauCeti.absoluteProjectiveTupleHeight (mk F x hx).rep) =
      Real.log (TauCeti.absoluteProjectiveTupleHeight x) := by
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep F x hx
  rw [← hu, Units.smul_def]
  congr 1
  exact TauCeti.absoluteProjectiveTupleHeight_smul x u.ne_zero
    (Algebra.IsAlgebraic.isAlgebraic (u : F))

private lemma log_absTupleHeight_nonneg {F : Type*} [Field F] [CharZero F]
    {ι : Type*} [Finite ι] (p : ℙ F (ι → F)) :
    0 ≤ Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep) :=
  Real.log_nonneg (TauCeti.one_le_absoluteProjectiveTupleHeight p.rep)

private lemma log_absTupleHeight_eq_div_finrank {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Finite ι] (p : ℙ K (ι → K)) :
    Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep) =
      p.logHeight / (Module.finrank ℚ K : ℝ) := by
  rw [TauCeti.absoluteProjectiveTupleHeight_eq, Real.log_rpow (Height.mulHeight_pos _),
    ← Height.logHeight_eq_log_mulHeight, ← logHeight_mk p.rep_ne_zero, Projectivization.mk_rep,
    inv_mul_eq_div]

/-- **Absolute Silverman–Tate canonical height** for a geometrically basepoint-free homogeneous
polynomial endomorphism `P` of degree `d` over a field `K`, evaluated at projective points over any
characteristic-zero `K`-algebra `E` (canonical height convergence and bounds apply when
`[NumberField K]`, `2 ≤ d`, and `[Algebra.IsAlgebraic ℚ E]`). -/
noncomputable def absCanonicalAlgClosedHomogHeight {K L : Type*} [Field K]
    [Field L] [Algebra K L] [IsAlgClosed L] {ι : Type*} [Finite ι] {d : ℕ}
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    (E : Type*) [Field E] [CharZero E] [Algebra K E]
    (p : ℙ E (ι → E)) : ℝ :=
  Height.dynamicalHeight (algClosedHomogEvalMap (hP.map E)) (d : ℝ)
    (fun q : ℙ E (ι → E) ↦ Real.log (TauCeti.absoluteProjectiveTupleHeight q.rep)) p

/-- Definitional unfolding of `Projectivization.absCanonicalAlgClosedHomogHeight`. -/
theorem absCanonicalAlgClosedHomogHeight_def {K L : Type*} [Field K]
    [Field L] [Algebra K L] [IsAlgClosed L] {ι : Type*} [Finite ι] {d : ℕ}
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    (E : Type*) [Field E] [CharZero E] [Algebra K E]
    (p : ℙ E (ι → E)) :
    absCanonicalAlgClosedHomogHeight hP E p =
      Height.dynamicalHeight (algClosedHomogEvalMap (hP.map E)) (d : ℝ)
        (fun q : ℙ E (ι → E) ↦ Real.log (TauCeti.absoluteProjectiveTupleHeight q.rep)) p := by
  rw [absCanonicalAlgClosedHomogHeight]

/-- Uniform quasi-scaling property of the absolute logarithmic projective height under the
base-changed projective endomorphism over any algebraic extension `E / K`. -/
theorem isQuasiScalingHeight_absTupleHeight_algClosedHomogEvalMap
    {K L : Type*} [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsAlgClosed L] {ι : Type*} [Finite ι] {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    (E : Type*) [Field E] [CharZero E] [Algebra K E] [Algebra.IsAlgebraic ℚ E] :
    Height.IsQuasiScalingHeight (algClosedHomogEvalMap (hP.map E)) (d : ℝ)
      (fun q : ℙ E (ι → E) ↦ Real.log (TauCeti.absoluteProjectiveTupleHeight q.rep)) := by
  obtain ⟨C, _, hC⟩ := exists_abs_log_absoluteProjectiveTupleHeight_algClosedHomogEvalMap_sub_le hP
  have hd_real : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
  exact (Height.isQuasiScalingHeight_iff _ _ _).mpr ⟨hd_real, C, fun p ↦ hC E p⟩

/-- Functional equation for `Projectivization.absCanonicalAlgClosedHomogHeight` under `φ_E`. -/
@[simp] theorem absCanonicalAlgClosedHomogHeight_algClosedHomogEvalMap
    {K L : Type*} [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsAlgClosed L] {ι : Type*} [Finite ι] {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    (E : Type*) [Field E] [CharZero E] [Algebra K E] [Algebra.IsAlgebraic ℚ E]
    (p : ℙ E (ι → E)) :
    absCanonicalAlgClosedHomogHeight hP E (algClosedHomogEvalMap (hP.map E) p) =
      (d : ℝ) * absCanonicalAlgClosedHomogHeight hP E p := by
  rw [absCanonicalAlgClosedHomogHeight_def, absCanonicalAlgClosedHomogHeight_def]
  exact Height.dynamicalHeight_apply_map
    (isQuasiScalingHeight_absTupleHeight_algClosedHomogEvalMap hd hP E) p

/-- Iterate scaling law for `Projectivization.absCanonicalAlgClosedHomogHeight`. -/
theorem absCanonicalAlgClosedHomogHeight_iterate
    {K L : Type*} [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsAlgClosed L] {ι : Type*} [Finite ι] {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    (E : Type*) [Field E] [CharZero E] [Algebra K E] [Algebra.IsAlgebraic ℚ E]
    (n : ℕ) (p : ℙ E (ι → E)) :
    absCanonicalAlgClosedHomogHeight hP E ((algClosedHomogEvalMap (hP.map E))^[n] p) =
      (d : ℝ) ^ n * absCanonicalAlgClosedHomogHeight hP E p := by
  rw [absCanonicalAlgClosedHomogHeight_def, absCanonicalAlgClosedHomogHeight_def]
  exact Height.dynamicalHeight_iterate
    (isQuasiScalingHeight_absTupleHeight_algClosedHomogEvalMap hd hP E) n p

/-- Uniform bound between `absCanonicalAlgClosedHomogHeight` and
`log (TauCeti.absoluteProjectiveTupleHeight p.rep)` with constant independent of `E / K`. -/
theorem exists_abs_absCanonicalAlgClosedHomogHeight_sub_logTupleHeight_le
    {K L : Type*} [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsAlgClosed L] {ι : Type*} [Finite ι] {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (E : Type*) [Field E] [CharZero E] [Algebra K E] [Algebra.IsAlgebraic ℚ E]
        (p : ℙ E (ι → E)),
        |absCanonicalAlgClosedHomogHeight hP E p -
          Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep)| ≤ M := by
  obtain ⟨C, hC_nonneg, hC⟩ :=
    exists_abs_log_absoluteProjectiveTupleHeight_algClosedHomogEvalMap_sub_le hP
  have hd_real : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
  refine ⟨C / ((d : ℝ) - 1), div_nonneg hC_nonneg (sub_nonneg.mpr hd_real.le), ?_⟩
  intro E _ _ _ _ p
  rw [absCanonicalAlgClosedHomogHeight_def]
  exact Height.abs_dynamicalHeight_sub_le hd_real (fun q ↦ hC E q) p

/-- Nonnegativity of `Projectivization.absCanonicalAlgClosedHomogHeight` over every algebraic
extension `E / K`. -/
theorem absCanonicalAlgClosedHomogHeight_nonneg
    {K L : Type*} [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsAlgClosed L] {ι : Type*} [Finite ι] {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    (E : Type*) [Field E] [CharZero E] [Algebra K E] [Algebra.IsAlgebraic ℚ E]
    (p : ℙ E (ι → E)) : 0 ≤ absCanonicalAlgClosedHomogHeight hP E p := by
  rw [absCanonicalAlgClosedHomogHeight_def]
  exact Height.dynamicalHeight_nonneg_of_bddBelow
    (isQuasiScalingHeight_absTupleHeight_algClosedHomogEvalMap hd hP E)
    ⟨0, by rintro _ ⟨q, rfl⟩; exact log_absTupleHeight_nonneg q⟩ p

/-- Number-field comparison: over a number field `M / K`,
`absCanonicalAlgClosedHomogHeight hP M p` equals `canonicalAlgClosedHomogHeight` divided by
`[M : ℚ]`. -/
theorem absCanonicalAlgClosedHomogHeight_eq_div_finrank
    {K L : Type*} [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsAlgClosed L] {ι : Type*} [Finite ι] {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    (M : Type*) [Field M] [NumberField M] [Algebra K M]
    (p : ℙ M (ι → M)) :
    absCanonicalAlgClosedHomogHeight hP M p =
      canonicalAlgClosedHomogHeight (hP.map M) p / (Module.finrank ℚ M : ℝ) := by
  let hPM := hP.map M
  let H : ℙ M (ι → M) → ℝ :=
    fun q ↦ canonicalAlgClosedHomogHeight hPM q / (Module.finrank ℚ M : ℝ)
  have hfin_pos : (0 : ℝ) < (Module.finrank ℚ M : ℝ) := by exact_mod_cast Module.finrank_pos
  have hh := isQuasiScalingHeight_absTupleHeight_algClosedHomogEvalMap hd hP M
  obtain ⟨B, _, hB⟩ := exists_abs_canonicalAlgClosedHomogHeight_sub_logHeight_le hd hPM
  have heq : H = Height.dynamicalHeight (algClosedHomogEvalMap hPM) (d : ℝ)
      (fun q : ℙ M (ι → M) ↦ Real.log (TauCeti.absoluteProjectiveTupleHeight q.rep)) := by
    refine Height.eq_dynamicalHeight_of_map_eq_and_bdd hh (fun q ↦ ?_)
      ⟨B / (Module.finrank ℚ M : ℝ), fun q ↦ ?_⟩
    · dsimp only [H]
      rw [canonicalAlgClosedHomogHeight_algClosedHomogEvalMap hd hPM q]
      ring
    · dsimp only [H]
      rw [log_absTupleHeight_eq_div_finrank]
      rw [show canonicalAlgClosedHomogHeight hPM q / (Module.finrank ℚ M : ℝ) -
          q.logHeight / (Module.finrank ℚ M : ℝ) =
          (canonicalAlgClosedHomogHeight hPM q - q.logHeight) /
            (Module.finrank ℚ M : ℝ) by ring,
        abs_div, abs_of_pos hfin_pos]
      exact div_le_div_of_nonneg_right (hB q) hfin_pos.le
  rw [absCanonicalAlgClosedHomogHeight_def]
  exact congrFun heq.symm p

/-- **Universal preperiodicity theorem over arbitrary algebraic extensions** (including
`AlgebraicClosure ℚ`): a point `p ∈ ℙ E (ι → E)` has
`absCanonicalAlgClosedHomogHeight hP E p = 0` if and only if it is preperiodic under
`algClosedHomogEvalMap (hP.map E)`. -/
theorem absCanonicalAlgClosedHomogHeight_eq_zero_iff_preperiodic
    {K L : Type*} [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsAlgClosed L] {ι : Type*} [Finite ι] {d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsAlgClosedBasePointFreeHomogeneous K L d P)
    (E : Type*) [Field E] [CharZero E] [Algebra K E] [Algebra.IsAlgebraic ℚ E]
    (p : ℙ E (ι → E)) :
    absCanonicalAlgClosedHomogHeight hP E p = 0 ↔
      p ∈ Dynamics.singlePreperiodicSet (algClosedHomogEvalMap (hP.map E)) := by
  let hPE := hP.map E
  let φ := algClosedHomogEvalMap hPE
  have hd_real : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
  constructor
  · intro hp0
    obtain ⟨M, _, hM⟩ :=
      exists_abs_absCanonicalAlgClosedHomogHeight_sub_logTupleHeight_le hd hP
    have : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun q ↦ by simp
    let M₀ : IntermediateField K E := IntermediateField.adjoin K (Set.range p.rep)
    have hM₀_finK : FiniteDimensional K M₀ := IntermediateField.finiteDimensional_adjoin
      fun z _ ↦ IsIntegral.tower_top (R := ℚ) (Algebra.IsIntegral.isIntegral z)
    have hM₀_finQ : FiniteDimensional ℚ M₀ := Module.Finite.trans K M₀
    let M₀Q : IntermediateField ℚ E := M₀.restrictScalars ℚ
    have hM₀Q_fin : FiniteDimensional ℚ M₀Q := hM₀_finQ
    let D : ℕ := Module.finrank ℚ M₀Q
    have horbit_mem : ∀ k : ℕ, ∃ (y : ι → M₀) (hy : y ≠ 0),
        φ^[k] p = mk E (fun i ↦ (y i : E))
          (fun h0 ↦ hy (funext fun i ↦ Subtype.ext (congrFun h0 i))) := by
      intro k; induction k with
      | zero =>
        let y₀ : ι → M₀ := fun i ↦ ⟨p.rep i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
        have hy₀ : y₀ ≠ 0 := fun h0 ↦
          p.rep_ne_zero (funext fun i ↦ congrArg Subtype.val (congrFun h0 i))
        exact ⟨y₀, hy₀, p.mk_rep.symm⟩
      | succ k ih =>
        rcases ih with ⟨y, hy, hqk⟩
        have hyE : (fun i ↦ (y i : E)) ≠ 0 :=
          fun h0 ↦ hy (funext fun i ↦ Subtype.ext (congrFun h0 i))
        let y' : ι → M₀ := fun j ↦ MvPolynomial.eval y ((P j).map (algebraMap K M₀))
        have hy'val : ∀ j : ι,
            (y' j : E) = ((P j).map (algebraMap K E)).eval (fun i ↦ (y i : E)) := fun j ↦ by
          dsimp only [y']; rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
          have hsub : (algebraMap M₀ E).comp (algebraMap K M₀) = algebraMap K E :=
            IsScalarTower.algebraMap_eq K M₀ E
          simpa [hsub] using MvPolynomial.hom_eval₂ (P j) (algebraMap K M₀) (algebraMap M₀ E) y
        have hy'_ne : y' ≠ 0 := fun h0 ↦ hPE.eval_ne_zero hyE (funext fun j ↦ by
          have hj : y' j = 0 := congrFun h0 j
          rw [← hy'val j, hj, ZeroMemClass.coe_zero]; rfl)
        refine ⟨y', hy'_ne, ?_⟩
        rw [Function.iterate_succ_apply', hqk]
        dsimp only [φ]; rw [algClosedHomogEvalMap_mk hPE hyE]
        congr 1; exact funext fun j ↦ (hy'val j).symm
    have horbit_sub : Set.range (fun k : ℕ ↦ φ^[k] p) ⊆
        {q : ℙ E (ι → E) | IsBoundedFieldDegreePoint D q ∧
          Real.log (TauCeti.absoluteProjectiveTupleHeight q.rep) ≤ M} := by
      rintro q ⟨k, rfl⟩; rcases horbit_mem k with ⟨y, hy, hqk⟩
      refine ⟨(isBoundedFieldDegreePoint_iff D (φ^[k] p)).mpr ⟨M₀Q, hM₀Q_fin, le_rfl,
        fun i ↦ ⟨(y i : E), (y i).2⟩, fun h0 ↦
          hy (funext fun i ↦ Subtype.ext (congrArg Subtype.val (congrFun h0 i))), hqk⟩, ?_⟩
      have hcan : absCanonicalAlgClosedHomogHeight hP E (φ^[k] p) = 0 := by
        rw [absCanonicalAlgClosedHomogHeight_iterate hd hP E k p, hp0, mul_zero]
      have hsub := hM E (φ^[k] p)
      rw [hcan, zero_sub, abs_neg] at hsub
      exact (le_abs_self _).trans hsub
    exact (Dynamics.mem_singlePreperiodicSet_iff_finite_range φ p).mpr
      ((northcott_boundedDegreeHeight_finite (F := E) D M).subset horbit_sub)
  · intro hp_prep
    rcases (Dynamics.mem_singlePreperiodicSet_iff φ p).mp hp_prep with ⟨m, n, hmn, heq⟩
    have hm := absCanonicalAlgClosedHomogHeight_iterate hd hP E m p
    have hn := absCanonicalAlgClosedHomogHeight_iterate hd hP E n p
    have hdiff : ((d : ℝ) ^ n - (d : ℝ) ^ m) * absCanonicalAlgClosedHomogHeight hP E p = 0 := by
      have : (d : ℝ) ^ m * absCanonicalAlgClosedHomogHeight hP E p =
          (d : ℝ) ^ n * absCanonicalAlgClosedHomogHeight hP E p := by rw [← hm, ← hn, heq]
      linarith
    exact (mul_eq_zero.mp hdiff).resolve_left
      (sub_ne_zero.mpr (pow_lt_pow_right₀ hd_real hmn).ne')

end ProjectiveMorphismsOverExtensions

end Projectivization

/-! ### 3. Canonical heights for pairs of non-commuting involutions (Silverman 1991) -/

namespace Height

section InvolutionPairHeights

/-- Larger quadratic eigenvalue `λ > 1` solving `λ + λ⁻¹ = a * b - 2` when `a * b > 4`,
appearing in Silverman's (1991) canonical heights for pairs of non-commuting involutions. -/
noncomputable def involutionPairEigenvalue (a b : ℝ) : ℝ :=
  ((a * b - 2) + Real.sqrt ((a * b - 2) ^ 2 - 4)) / 2

/-- Definitional unfolding of `Height.involutionPairEigenvalue`. -/
theorem involutionPairEigenvalue_def (a b : ℝ) :
    involutionPairEigenvalue a b = ((a * b - 2) + Real.sqrt ((a * b - 2) ^ 2 - 4)) / 2 := by
  rw [involutionPairEigenvalue]

theorem involutionPairEigenvalue_one_lt {a b : ℝ} (hab : 4 < a * b) :
    1 < involutionPairEigenvalue a b := by
  rw [involutionPairEigenvalue_def]
  have hsqrt : 0 ≤ Real.sqrt ((a * b - 2) ^ 2 - 4) := Real.sqrt_nonneg _
  linarith

theorem involutionPairEigenvalue_sq_eq {a b : ℝ} (hab : 4 < a * b) :
    involutionPairEigenvalue a b ^ 2 - (a * b - 2) * involutionPairEigenvalue a b + 1 = 0 := by
  rw [involutionPairEigenvalue_def]
  have hs : 2 < a * b - 2 := by linarith
  have hdisc : 0 ≤ (a * b - 2) ^ 2 - 4 := by nlinarith
  have hsq : Real.sqrt ((a * b - 2) ^ 2 - 4) ^ 2 = (a * b - 2) ^ 2 - 4 := Real.sq_sqrt hdisc
  linarith [sq ((a * b - 2 + Real.sqrt ((a * b - 2) ^ 2 - 4)) / 2), hsq]

theorem involutionPairEigenvalue_add_inv {a b : ℝ} (hab : 4 < a * b) :
    involutionPairEigenvalue a b + (involutionPairEigenvalue a b)⁻¹ = a * b - 2 := by
  have hne : involutionPairEigenvalue a b ≠ 0 :=
    ne_of_gt (lt_trans zero_lt_one (involutionPairEigenvalue_one_lt hab))
  have hsq := involutionPairEigenvalue_sq_eq hab
  field_simp [hne]
  linarith

/-- Forward canonical height `ĥ₊` for a pair of non-commuting involutions `(σ₁, σ₂)` with
heights `(h₁, h₂)` and trace parameter `a * b > 4`, defined via Tate averaging of
`ψ₊ = (λ + 1) h₁ - a h₂` under `σ₁ ∘ σ₂`. -/
noncomputable def involutionPairPlusHeight {X : Type*} (σ₁ σ₂ : X → X)
    (h₁ h₂ : X → ℝ) (a b : ℝ) (x : X) : ℝ :=
  let lam := involutionPairEigenvalue a b
  dynamicalHeight (σ₁ ∘ σ₂) lam (fun y ↦ (lam + 1) * h₁ y - a * h₂ y) x

/-- Definitional unfolding of `Height.involutionPairPlusHeight`. -/
theorem involutionPairPlusHeight_def {X : Type*} (σ₁ σ₂ : X → X)
    (h₁ h₂ : X → ℝ) (a b : ℝ) (x : X) :
    involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b x =
      dynamicalHeight (σ₁ ∘ σ₂) (involutionPairEigenvalue a b)
        (fun y ↦ (involutionPairEigenvalue a b + 1) * h₁ y - a * h₂ y) x := by
  rw [involutionPairPlusHeight]

/-- Backward canonical height `ĥ₋` for a pair of non-commuting involutions `(σ₁, σ₂)` with
heights `(h₁, h₂)` and trace parameter `a * b > 4`, defined via Tate averaging of
`ψ₋ = a h₂ - (λ⁻¹ + 1) h₁` under `σ₂ ∘ σ₁`. -/
noncomputable def involutionPairMinusHeight {X : Type*} (σ₁ σ₂ : X → X)
    (h₁ h₂ : X → ℝ) (a b : ℝ) (x : X) : ℝ :=
  let lam := involutionPairEigenvalue a b
  dynamicalHeight (σ₂ ∘ σ₁) lam (fun y ↦ a * h₂ y - (lam⁻¹ + 1) * h₁ y) x

/-- Definitional unfolding of `Height.involutionPairMinusHeight`. -/
theorem involutionPairMinusHeight_def {X : Type*} (σ₁ σ₂ : X → X)
    (h₁ h₂ : X → ℝ) (a b : ℝ) (x : X) :
    involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b x =
      dynamicalHeight (σ₂ ∘ σ₁) (involutionPairEigenvalue a b)
        (fun y ↦ a * h₂ y - ((involutionPairEigenvalue a b)⁻¹ + 1) * h₁ y) x := by
  rw [involutionPairMinusHeight]

private lemma involutionPair_psi_bounds {X : Type*} {σ₁ σ₂ : X → X}
    {h₁ h₂ : X → ℝ} {a b C : ℝ} (hab : 4 < a * b)
    (hσ₂ : ∀ x, σ₂ (σ₂ x) = x)
    (h₂_σ₁ : ∀ x, |h₂ (σ₁ x) - h₂ x| ≤ C)
    (h₁_σ₁ : ∀ x, |h₁ (σ₁ x) + h₁ x - a * h₂ x| ≤ C)
    (h₁_σ₂ : ∀ x, |h₁ (σ₂ x) - h₁ x| ≤ C)
    (h₂_σ₂ : ∀ x, |h₂ (σ₂ x) + h₂ x - b * h₁ x| ≤ C) :
    let lam := involutionPairEigenvalue a b
    let psiPlus : X → ℝ := fun y ↦ (lam + 1) * h₁ y - a * h₂ y
    let psiMinus : X → ℝ := fun y ↦ a * h₂ y - (lam⁻¹ + 1) * h₁ y
    let K : ℝ := (lam + 1 + |a|) * max C 0
    (∀ x, |psiPlus (σ₂ x) - psiMinus x| ≤ K) ∧
    (∀ x, |psiMinus (σ₂ x) - psiPlus x| ≤ K) ∧
    (∀ x, |psiPlus (σ₁ x) - lam * psiMinus x| ≤ K) ∧
    (∀ x, |psiPlus ((σ₁ ∘ σ₂) x) - lam * psiPlus x| ≤ (1 + lam) * K) ∧
    (∀ x, |psiMinus ((σ₂ ∘ σ₁) x) - lam * psiMinus x| ≤ 2 * K) := by
  intro lam psiPlus psiMinus K
  have hlam : 1 < lam := involutionPairEigenvalue_one_lt hab
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hlam_inv : lam + lam⁻¹ = a * b - 2 := involutionPairEigenvalue_add_inv hab
  have hC0 : C ≤ max C 0 := le_max_left C 0
  have hstep1 : ∀ x, |psiPlus (σ₂ x) - psiMinus x| ≤ K := by
    intro x
    have hid : psiPlus (σ₂ x) - psiMinus x =
        (lam + 1) * (h₁ (σ₂ x) - h₁ x) - a * (h₂ (σ₂ x) + h₂ x - b * h₁ x) := by
      dsimp only [psiPlus, psiMinus]
      have : lam + 1 - a * b + (lam⁻¹ + 1) = 0 := by linarith
      linear_combination h₁ x * this
    rw [hid]
    calc |(lam + 1) * (h₁ (σ₂ x) - h₁ x) - a * (h₂ (σ₂ x) + h₂ x - b * h₁ x)|
        ≤ (lam + 1) * |h₁ (σ₂ x) - h₁ x| + |a| * |h₂ (σ₂ x) + h₂ x - b * h₁ x| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < lam + 1)])
      _ ≤ (lam + 1) * max C 0 + |a| * max C 0 := add_le_add
          (mul_le_mul_of_nonneg_left ((h₁_σ₂ x).trans hC0) (by linarith))
          (mul_le_mul_of_nonneg_left ((h₂_σ₂ x).trans hC0) (abs_nonneg _))
      _ = K := by ring
  have hstep2 : ∀ x, |psiMinus (σ₂ x) - psiPlus x| ≤ K := fun x ↦ by
    simpa [hσ₂ x, abs_sub_comm] using hstep1 (σ₂ x)
  have hstep3 : ∀ x, |psiPlus (σ₁ x) - lam * psiMinus x| ≤ K := by
    intro x
    have hid : psiPlus (σ₁ x) - lam * psiMinus x =
        (lam + 1) * (h₁ (σ₁ x) + h₁ x - a * h₂ x) - a * (h₂ (σ₁ x) - h₂ x) := by
      dsimp only [psiPlus, psiMinus]
      linear_combination h₁ x * (mul_inv_cancel₀ hlam_pos.ne' : lam * lam⁻¹ = 1)
    rw [hid]
    calc |(lam + 1) * (h₁ (σ₁ x) + h₁ x - a * h₂ x) - a * (h₂ (σ₁ x) - h₂ x)|
        ≤ (lam + 1) * |h₁ (σ₁ x) + h₁ x - a * h₂ x| + |a| * |h₂ (σ₁ x) - h₂ x| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < lam + 1)])
      _ ≤ (lam + 1) * max C 0 + |a| * max C 0 := add_le_add
          (mul_le_mul_of_nonneg_left ((h₁_σ₁ x).trans hC0) (by linarith))
          (mul_le_mul_of_nonneg_left ((h₂_σ₁ x).trans hC0) (abs_nonneg _))
      _ = K := by ring
  refine ⟨hstep1, hstep2, hstep3, fun x ↦ ?_, fun x ↦ ?_⟩
  · calc |psiPlus ((σ₁ ∘ σ₂) x) - lam * psiPlus x|
        = |(psiPlus (σ₁ (σ₂ x)) - lam * psiMinus (σ₂ x)) +
            lam * (psiMinus (σ₂ x) - psiPlus x)| := by simp only [Function.comp_apply]; ring_nf
      _ ≤ |psiPlus (σ₁ (σ₂ x)) - lam * psiMinus (σ₂ x)| +
            lam * |psiMinus (σ₂ x) - psiPlus x| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hlam_pos])
      _ ≤ K + lam * K := add_le_add (hstep3 (σ₂ x))
          (mul_le_mul_of_nonneg_left (hstep2 x) hlam_pos.le)
      _ = (1 + lam) * K := by ring
  · calc |psiMinus ((σ₂ ∘ σ₁) x) - lam * psiMinus x|
        = |(psiMinus (σ₂ (σ₁ x)) - psiPlus (σ₁ x)) +
            (psiPlus (σ₁ x) - lam * psiMinus x)| := by simp only [Function.comp_apply]; ring_nf
      _ ≤ K + K := (abs_add_le _ _).trans (add_le_add (hstep2 (σ₁ x)) (hstep3 x))
      _ = 2 * K := by ring

theorem involutionPairPlusHeight_isQuasiScaling {X : Type*} {σ₁ σ₂ : X → X}
    {h₁ h₂ : X → ℝ} {a b C : ℝ} (hab : 4 < a * b) (hσ₂ : ∀ x, σ₂ (σ₂ x) = x)
    (h₂_σ₁ : ∀ x, |h₂ (σ₁ x) - h₂ x| ≤ C)
    (h₁_σ₁ : ∀ x, |h₁ (σ₁ x) + h₁ x - a * h₂ x| ≤ C)
    (h₁_σ₂ : ∀ x, |h₁ (σ₂ x) - h₁ x| ≤ C)
    (h₂_σ₂ : ∀ x, |h₂ (σ₂ x) + h₂ x - b * h₁ x| ≤ C) :
    let lam := involutionPairEigenvalue a b
    IsQuasiScalingHeight (σ₁ ∘ σ₂) lam (fun y ↦ (lam + 1) * h₁ y - a * h₂ y) :=
  (isQuasiScalingHeight_iff _ _ _).mpr ⟨involutionPairEigenvalue_one_lt hab, _,
    (involutionPair_psi_bounds hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂).2.2.2.1⟩

theorem involutionPairMinusHeight_isQuasiScaling {X : Type*} {σ₁ σ₂ : X → X}
    {h₁ h₂ : X → ℝ} {a b C : ℝ} (hab : 4 < a * b) (hσ₂ : ∀ x, σ₂ (σ₂ x) = x)
    (h₂_σ₁ : ∀ x, |h₂ (σ₁ x) - h₂ x| ≤ C)
    (h₁_σ₁ : ∀ x, |h₁ (σ₁ x) + h₁ x - a * h₂ x| ≤ C)
    (h₁_σ₂ : ∀ x, |h₁ (σ₂ x) - h₁ x| ≤ C)
    (h₂_σ₂ : ∀ x, |h₂ (σ₂ x) + h₂ x - b * h₁ x| ≤ C) :
    let lam := involutionPairEigenvalue a b
    IsQuasiScalingHeight (σ₂ ∘ σ₁) lam (fun y ↦ a * h₂ y - (lam⁻¹ + 1) * h₁ y) :=
  (isQuasiScalingHeight_iff _ _ _).mpr ⟨involutionPairEigenvalue_one_lt hab, _,
    (involutionPair_psi_bounds hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂).2.2.2.2⟩

/-- Scaling law `ĥ₊ (σ₁ (σ₂ x)) = λ * ĥ₊ x` for the forward involution-pair height. -/
theorem involutionPairPlusHeight_comp {X : Type*} {σ₁ σ₂ : X → X}
    {h₁ h₂ : X → ℝ} {a b C : ℝ} (hab : 4 < a * b) (hσ₂ : ∀ x, σ₂ (σ₂ x) = x)
    (h₂_σ₁ : ∀ x, |h₂ (σ₁ x) - h₂ x| ≤ C)
    (h₁_σ₁ : ∀ x, |h₁ (σ₁ x) + h₁ x - a * h₂ x| ≤ C)
    (h₁_σ₂ : ∀ x, |h₁ (σ₂ x) - h₁ x| ≤ C)
    (h₂_σ₂ : ∀ x, |h₂ (σ₂ x) + h₂ x - b * h₁ x| ≤ C) (x : X) :
    involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b (σ₁ (σ₂ x)) =
      involutionPairEigenvalue a b * involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b x := by
  rw [involutionPairPlusHeight_def, involutionPairPlusHeight_def]
  exact dynamicalHeight_apply_map
    (involutionPairPlusHeight_isQuasiScaling hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂) x

/-- Scaling law `ĥ₋ (σ₂ (σ₁ x)) = λ * ĥ₋ x` for the backward involution-pair height. -/
theorem involutionPairMinusHeight_comp {X : Type*} {σ₁ σ₂ : X → X}
    {h₁ h₂ : X → ℝ} {a b C : ℝ} (hab : 4 < a * b) (hσ₂ : ∀ x, σ₂ (σ₂ x) = x)
    (h₂_σ₁ : ∀ x, |h₂ (σ₁ x) - h₂ x| ≤ C)
    (h₁_σ₁ : ∀ x, |h₁ (σ₁ x) + h₁ x - a * h₂ x| ≤ C)
    (h₁_σ₂ : ∀ x, |h₁ (σ₂ x) - h₁ x| ≤ C)
    (h₂_σ₂ : ∀ x, |h₂ (σ₂ x) + h₂ x - b * h₁ x| ≤ C) (x : X) :
    involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b (σ₂ (σ₁ x)) =
      involutionPairEigenvalue a b * involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b x := by
  rw [involutionPairMinusHeight_def, involutionPairMinusHeight_def]
  exact dynamicalHeight_apply_map
    (involutionPairMinusHeight_isQuasiScaling hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂) x

/-- Exact duality under the second involution: `ĥ₊ (σ₂ x) = ĥ₋ x`. -/
theorem involutionPairPlusHeight_apply_snd {X : Type*} {σ₁ σ₂ : X → X}
    {h₁ h₂ : X → ℝ} {a b C : ℝ} (hab : 4 < a * b) (hσ₂ : ∀ x, σ₂ (σ₂ x) = x)
    (h₂_σ₁ : ∀ x, |h₂ (σ₁ x) - h₂ x| ≤ C)
    (h₁_σ₁ : ∀ x, |h₁ (σ₁ x) + h₁ x - a * h₂ x| ≤ C)
    (h₁_σ₂ : ∀ x, |h₁ (σ₂ x) - h₁ x| ≤ C)
    (h₂_σ₂ : ∀ x, |h₂ (σ₂ x) + h₂ x - b * h₁ x| ≤ C) (x : X) :
    involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b (σ₂ x) =
      involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b x := by
  let lam := involutionPairEigenvalue a b
  let psiPlus : X → ℝ := fun y ↦ (lam + 1) * h₁ y - a * h₂ y
  let psiMinus : X → ℝ := fun y ↦ a * h₂ y - (lam⁻¹ + 1) * h₁ y
  have hlam : 1 < lam := involutionPairEigenvalue_one_lt hab
  have hqsMinus := involutionPairMinusHeight_isQuasiScaling hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂
  have hbounds := involutionPair_psi_bounds hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂
  have heq : (fun y ↦ involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b (σ₂ y)) =
      dynamicalHeight (σ₂ ∘ σ₁) lam psiMinus := by
    refine eq_dynamicalHeight_of_map_eq_and_bdd hqsMinus (fun y ↦ ?_)
      ⟨((1 + lam) * ((lam + 1 + |a|) * max C 0)) / (lam - 1) + (lam + 1 + |a|) * max C 0,
        fun y ↦ ?_⟩
    · dsimp only [Function.comp_apply]; rw [hσ₂]
      simpa [hσ₂ y] using involutionPairPlusHeight_comp hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂ (σ₂ y)
    · have hdiff := abs_dynamicalHeight_sub_le (h := psiPlus) hlam hbounds.2.2.2.1 (σ₂ y)
      rw [← involutionPairPlusHeight_def σ₁ σ₂ h₁ h₂ a b (σ₂ y)] at hdiff
      exact (abs_sub_le _ (psiPlus (σ₂ y)) _).trans (add_le_add hdiff (hbounds.1 y))
  rw [involutionPairMinusHeight_def]
  exact congrFun heq x

/-- Exact duality under the first involution: `ĥ₊ (σ₁ x) = λ * ĥ₋ x`. -/
theorem involutionPairPlusHeight_apply_fst {X : Type*} {σ₁ σ₂ : X → X}
    {h₁ h₂ : X → ℝ} {a b C : ℝ} (hab : 4 < a * b) (hσ₂ : ∀ x, σ₂ (σ₂ x) = x)
    (h₂_σ₁ : ∀ x, |h₂ (σ₁ x) - h₂ x| ≤ C)
    (h₁_σ₁ : ∀ x, |h₁ (σ₁ x) + h₁ x - a * h₂ x| ≤ C)
    (h₁_σ₂ : ∀ x, |h₁ (σ₂ x) - h₁ x| ≤ C)
    (h₂_σ₂ : ∀ x, |h₂ (σ₂ x) + h₂ x - b * h₁ x| ≤ C) (x : X) :
    involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b (σ₁ x) =
      involutionPairEigenvalue a b * involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b x := by
  have hcomp := involutionPairPlusHeight_comp hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂ (σ₂ x)
  rw [hσ₂ x] at hcomp
  rw [hcomp, involutionPairPlusHeight_apply_snd hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂ x]

/-- Nonnegativity of `Height.involutionPairPlusHeight` whenever `h₁` is bounded below. -/
theorem involutionPairPlusHeight_nonneg {X : Type*} {σ₁ σ₂ : X → X}
    {h₁ h₂ : X → ℝ} {a b C : ℝ} (hab : 4 < a * b)
    (hσ₁ : ∀ x, σ₁ (σ₁ x) = x) (hσ₂ : ∀ x, σ₂ (σ₂ x) = x)
    (h₂_σ₁ : ∀ x, |h₂ (σ₁ x) - h₂ x| ≤ C)
    (h₁_σ₁ : ∀ x, |h₁ (σ₁ x) + h₁ x - a * h₂ x| ≤ C)
    (h₁_σ₂ : ∀ x, |h₁ (σ₂ x) - h₁ x| ≤ C)
    (h₂_σ₂ : ∀ x, |h₂ (σ₂ x) + h₂ x - b * h₁ x| ≤ C)
    (hbdd : BddBelow (Set.range h₁)) (x : X) :
    0 ≤ involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b x := by
  let lam := involutionPairEigenvalue a b
  let hPlus := involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b
  let hMinus := involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b
  let psiPlus : X → ℝ := fun y ↦ (lam + 1) * h₁ y - a * h₂ y
  let psiMinus : X → ℝ := fun y ↦ a * h₂ y - (lam⁻¹ + 1) * h₁ y
  have hlam : 1 < lam := involutionPairEigenvalue_one_lt hab
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hlam_diff_pos : 0 < lam - lam⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hlam]
  have hqsPlus := involutionPairPlusHeight_isQuasiScaling hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂
  have hqsMinus := involutionPairMinusHeight_isQuasiScaling hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂
  obtain ⟨MPlus, _, hMPlus⟩ := exists_abs_dynamicalHeight_sub_le hqsPlus
  obtain ⟨MMinus, _, hMMinus⟩ := exists_abs_dynamicalHeight_sub_le hqsMinus
  rcases hbdd with ⟨B₀, hB₀⟩
  have hminus_step : ∀ y, hMinus ((σ₁ ∘ σ₂) y) = lam⁻¹ * hMinus y := fun y ↦ by
    have hcomp := involutionPairMinusHeight_comp hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂ ((σ₁ ∘ σ₂) y)
    dsimp only [Function.comp_apply] at hcomp; rw [hσ₁, hσ₂] at hcomp
    change hMinus y = lam * hMinus ((σ₁ ∘ σ₂) y) at hcomp
    rw [hcomp, inv_mul_cancel_left₀ hlam_pos.ne']
  have hminus_iter : ∀ n : ℕ, hMinus ((σ₁ ∘ σ₂)^[n] x) = lam⁻¹ ^ n * hMinus x := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hminus_step, ih]; ring
  have hineq : ∀ n : ℕ,
      ((lam - lam⁻¹) * B₀ - (MPlus + MMinus)) * lam⁻¹ ^ n -
        (lam⁻¹ ^ 2) ^ n * hMinus x ≤ hPlus x := by
    intro n; let y := (σ₁ ∘ σ₂)^[n] x
    have hy1 : B₀ ≤ h₁ y := hB₀ ⟨y, rfl⟩
    have h1 : psiPlus y ≤ hPlus y + MPlus := by
      have := (abs_le.mp (hMPlus y)).1; rw [← involutionPairPlusHeight_def] at this; linarith
    have h2 : psiMinus y ≤ hMinus y + MMinus := by
      have := (abs_le.mp (hMMinus y)).1; rw [← involutionPairMinusHeight_def] at this; linarith
    have hplus_iter : hPlus y = lam ^ n * hPlus x := by
      change involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b ((σ₁ ∘ σ₂)^[n] x) =
        lam ^ n * involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b x
      rw [involutionPairPlusHeight_def, involutionPairPlusHeight_def]
      exact dynamicalHeight_iterate hqsPlus n x
    have hsum : (lam - lam⁻¹) * B₀ - (MPlus + MMinus) ≤
        lam ^ n * hPlus x + lam⁻¹ ^ n * hMinus x := by
      have hdiff_id : psiPlus y + psiMinus y = (lam - lam⁻¹) * h₁ y := by
        dsimp [psiPlus, psiMinus]; ring
      have h_le : (lam - lam⁻¹) * B₀ ≤ (lam - lam⁻¹) * h₁ y :=
        mul_le_mul_of_nonneg_left hy1 hlam_diff_pos.le
      have hm := hminus_iter n
      change hMinus y = lam⁻¹ ^ n * hMinus x at hm
      linarith
    have hpow_pos : 0 < lam ^ n := pow_pos hlam_pos n
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hpow_pos).le
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul, ← inv_pow] at hmul
    rw [show (lam⁻¹ ^ 2) ^ n = lam⁻¹ ^ n * lam⁻¹ ^ n by ring]
    nlinarith
  have hinv_lt1 : |lam⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hlam_pos)]; exact inv_lt_one_of_one_lt₀ hlam
  have hsq_lt1 : |lam⁻¹ ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hinv_lt1 (by norm_num)
  have ht1 : Tendsto (fun n : ℕ ↦ ((lam - lam⁻¹) * B₀ - (MPlus + MMinus)) * lam⁻¹ ^ n)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hinv_lt1).const_mul
      ((lam - lam⁻¹) * B₀ - (MPlus + MMinus))
  have ht2 : Tendsto (fun n : ℕ ↦ (lam⁻¹ ^ 2) ^ n * hMinus x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hsq_lt1).mul_const (hMinus x)
  have ht := ht1.sub ht2
  rw [sub_zero] at ht
  exact le_of_tendsto ht (Eventually.of_forall hineq)

/-- Nonnegativity of `Height.involutionPairMinusHeight` whenever `h₁` is bounded below. -/
theorem involutionPairMinusHeight_nonneg {X : Type*} {σ₁ σ₂ : X → X}
    {h₁ h₂ : X → ℝ} {a b C : ℝ} (hab : 4 < a * b)
    (hσ₁ : ∀ x, σ₁ (σ₁ x) = x) (hσ₂ : ∀ x, σ₂ (σ₂ x) = x)
    (h₂_σ₁ : ∀ x, |h₂ (σ₁ x) - h₂ x| ≤ C)
    (h₁_σ₁ : ∀ x, |h₁ (σ₁ x) + h₁ x - a * h₂ x| ≤ C)
    (h₁_σ₂ : ∀ x, |h₁ (σ₂ x) - h₁ x| ≤ C)
    (h₂_σ₂ : ∀ x, |h₂ (σ₂ x) + h₂ x - b * h₁ x| ≤ C)
    (hbdd : BddBelow (Set.range h₁)) (x : X) :
    0 ≤ involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b x := by
  rw [← involutionPairPlusHeight_apply_snd hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂ x]
  exact involutionPairPlusHeight_nonneg hab hσ₁ hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂ hbdd (σ₂ x)

/-- **Preperiodicity for non-commuting involution pairs**: under `[Northcott h₁]`, a point
satisfies `ĥ₊ x = 0 ∧ ĥ₋ x = 0` if and only if `x` is preperiodic under `σ₁ ∘ σ₂`. -/
theorem involutionPairHeight_eq_zero_iff_preperiodic {X : Type*} {σ₁ σ₂ : X → X}
    {h₁ h₂ : X → ℝ} {a b C : ℝ} (hab : 4 < a * b)
    (hσ₁ : ∀ x, σ₁ (σ₁ x) = x) (hσ₂ : ∀ x, σ₂ (σ₂ x) = x)
    (h₂_σ₁ : ∀ x, |h₂ (σ₁ x) - h₂ x| ≤ C)
    (h₁_σ₁ : ∀ x, |h₁ (σ₁ x) + h₁ x - a * h₂ x| ≤ C)
    (h₁_σ₂ : ∀ x, |h₁ (σ₂ x) - h₁ x| ≤ C)
    (h₂_σ₂ : ∀ x, |h₂ (σ₂ x) + h₂ x - b * h₁ x| ≤ C)
    [Northcott h₁] (x : X) :
    (involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b x = 0 ∧
      involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b x = 0) ↔
      x ∈ Dynamics.singlePreperiodicSet (σ₁ ∘ σ₂) := by
  let lam := involutionPairEigenvalue a b
  have hlam : 1 < lam := involutionPairEigenvalue_one_lt hab
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hqsPlus := involutionPairPlusHeight_isQuasiScaling hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂
  have hqsMinus := involutionPairMinusHeight_isQuasiScaling hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂
  constructor
  · rintro ⟨hxPlus, hxMinus⟩
    obtain ⟨MPlus, _, hMPlus⟩ := exists_abs_dynamicalHeight_sub_le hqsPlus
    obtain ⟨MMinus, _, hMMinus⟩ := exists_abs_dynamicalHeight_sub_le hqsMinus
    have hlam_diff_pos : 0 < lam - lam⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hlam]
    have hminus_step : ∀ y, involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b ((σ₁ ∘ σ₂) y) =
        lam⁻¹ * involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b y := fun y ↦ by
      have hcomp := involutionPairMinusHeight_comp hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂ ((σ₁ ∘ σ₂) y)
      dsimp only [Function.comp_apply] at hcomp ⊢; rw [hσ₁, hσ₂] at hcomp
      rw [hcomp, inv_mul_cancel_left₀ hlam_pos.ne']
    have hkMinus_all : ∀ n : ℕ,
        involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b ((σ₁ ∘ σ₂)^[n] x) = 0 := by
      intro n; induction n with
      | zero => simpa using hxMinus
      | succ n ih => rw [Function.iterate_succ_apply', hminus_step, ih, mul_zero]
    have hsub : Set.range (fun k : ℕ ↦ (σ₁ ∘ σ₂)^[k] x) ⊆
        {y : X | h₁ y ≤ (MPlus + MMinus) / (lam - lam⁻¹)} := by
      rintro y ⟨k, rfl⟩
      have hkPlus : involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b ((σ₁ ∘ σ₂)^[k] x) = 0 := by
        rw [involutionPairPlusHeight_def, dynamicalHeight_iterate hqsPlus k x,
          ← involutionPairPlusHeight_def, hxPlus, mul_zero]
      have hkMinus := hkMinus_all k
      have h1 := (abs_le.mp (hMPlus ((σ₁ ∘ σ₂)^[k] x))).1
      have h2 := (abs_le.mp (hMMinus ((σ₁ ∘ σ₂)^[k] x))).1
      rw [← involutionPairPlusHeight_def] at h1; rw [← involutionPairMinusHeight_def] at h2
      rw [hkPlus, zero_sub] at h1; rw [hkMinus, zero_sub] at h2
      exact (le_div_iff₀ hlam_diff_pos).mpr (by linarith)
    exact (Dynamics.mem_singlePreperiodicSet_iff_finite_range _ x).mpr
      ((Northcott.finite_le (h := h₁) _).subset hsub)
  · intro hx_prep
    rcases (Dynamics.mem_singlePreperiodicSet_iff (σ₁ ∘ σ₂) x).mp hx_prep with ⟨m, n, hmn, heq⟩
    have hiter_p : ∀ k, involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b ((σ₁ ∘ σ₂)^[k] x) =
        lam ^ k * involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b x := fun k ↦ by
      rw [involutionPairPlusHeight_def, involutionPairPlusHeight_def]
      exact dynamicalHeight_iterate hqsPlus k x
    have hxPlus : involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b x = 0 := by
      have hm := hiter_p m; rw [heq, hiter_p n] at hm
      have hdiff : (lam ^ n - lam ^ m) * involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b x = 0 := by
        linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (pow_lt_pow_right₀ hlam hmn).ne')
    have h_iter : ∀ k y, (σ₂ ∘ σ₁)^[k] ((σ₁ ∘ σ₂)^[k] y) = y :=
      Nat.rec (fun _ ↦ rfl) fun k ih y ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply (σ₁ ∘ σ₂)]
        change σ₂ (σ₁ ((σ₂ ∘ σ₁)^[k] ((σ₁ ∘ σ₂)^[k] (σ₁ (σ₂ y))))) = y; rw [ih, hσ₁, hσ₂]
    have hperiod_minus : (σ₂ ∘ σ₁)^[n - m] x = x := by
      have hsplit : (σ₁ ∘ σ₂)^[n] x = (σ₁ ∘ σ₂)^[m] ((σ₁ ∘ σ₂)^[n - m] x) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hmn.le]
      have hcomp := congrArg ((σ₂ ∘ σ₁)^[m]) heq.symm
      rw [hsplit, h_iter m _, h_iter m x] at hcomp
      calc (σ₂ ∘ σ₁)^[n - m] x = (σ₂ ∘ σ₁)^[n - m] ((σ₁ ∘ σ₂)^[n - m] x) := by rw [hcomp]
        _ = x := h_iter (n - m) x
    have hxMinus : involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b x = 0 := by
      have hnMinus : involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b ((σ₂ ∘ σ₁)^[n - m] x) =
          lam ^ (n - m) * involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b x := by
        rw [involutionPairMinusHeight_def, involutionPairMinusHeight_def]
        exact dynamicalHeight_iterate hqsMinus (n - m) x
      have hdiff : (lam ^ (n - m) - 1) * involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b x = 0 := by
        rw [hperiod_minus] at hnMinus; linarith
      exact (mul_eq_zero.mp hdiff).resolve_left
        (sub_ne_zero.mpr (one_lt_pow₀ hlam (Nat.sub_pos_of_lt hmn).ne').ne')
    exact ⟨hxPlus, hxMinus⟩

private lemma abs_add_abs_eq_abs_add_of_mul_nonneg {x y : ℝ} (hxy : 0 ≤ x * y) :
    |x| + |y| = |x + y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
  · rcases mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonneg_of_nonpos hx hy) hxy) with
      rfl | rfl <;> simp
  · rcases mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonpos_of_nonneg hx hy) hxy) with
      rfl | rfl <;> simp
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy)]; ring

private lemma markov_vieta_step (u v : ℤ)
    (huv : u ^ 2 - 3 * u * v + v ^ 2 = 0 ∨ u ^ 2 - 3 * u * v + v ^ 2 = 1) :
    |(|((3 * v - u : ℤ) : ℝ)| + |(u : ℝ)| - 3 * |(v : ℝ)|)| ≤ 2 := by
  by_cases hv : v = 0
  · subst hv
    have hu_abs : |(u : ℝ)| ≤ 1 := by
      rcases show u ^ 2 = 0 ∨ u ^ 2 = 1 by simpa using huv with h0 | h1
      · simp [sq_eq_zero_iff.mp h0]
      · rcases sq_eq_one_iff.mp h1 with rfl | rfl <;> norm_num
    simp only [mul_zero, zero_sub, Int.cast_neg, abs_neg, Int.cast_zero, abs_zero, sub_zero]
    rw [← two_mul, abs_of_nonneg (by positivity)]; linarith
  · have hv_sq : 1 ≤ v ^ 2 := by nlinarith [sq_abs v, Int.one_le_abs hv]
    have hprod_real : 0 ≤ ((3 * v - u : ℤ) : ℝ) * (u : ℝ) := by
      exact_mod_cast show (0 : ℤ) ≤ (3 * v - u) * u by
        have : (3 * v - u) * u = v ^ 2 - (u ^ 2 - 3 * u * v + v ^ 2) := by ring
        rcases huv with h0 | h1 <;> linarith
    rw [abs_add_abs_eq_abs_add_of_mul_nonneg hprod_real,
      show ((3 * v - u : ℤ) : ℝ) + (u : ℝ) = 3 * (v : ℝ) by push_cast; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), sub_self, abs_zero]
    norm_num

/-- **Non-vacuity and sharpness witness for Silverman's involution-pair canonical heights**:
on the infinite Markov-type integer locus
`V = {(u, v) ∈ ℤ × ℤ | u² - 3 u v + v² ∈ {0, 1}}` with Vieta-jumping involutions
`σ₁(u, v) = (3 v - u, v)` and `σ₂(u, v) = (u, 3 u - v)`, heights `h₁(u, v) = |u|`, `h₂(u, v) = |v|`,
and parameters `a = b = 3`, `C = 2`: all 8 hypotheses of
`involutionPairHeight_eq_zero_iff_preperiodic` hold simultaneously, `σ₁` and `σ₂` do not commute,
`(0, 0)` is preperiodic with `ĥ₊ = ĥ₋ = 0`, and `(1, 0)` is non-preperiodic with `0 < ĥ₊(1, 0)`. -/
theorem involutionPairHeight_markov_witness :
    ∃ (X : Type) (_ : Infinite X) (σ₁ σ₂ : X → X) (h₁ h₂ : X → ℝ) (a b C : ℝ)
      (_ : 4 < a * b) (_ : ∀ x, σ₁ (σ₁ x) = x) (_ : ∀ x, σ₂ (σ₂ x) = x)
      (_ : ∀ x, |h₂ (σ₁ x) - h₂ x| ≤ C)
      (_ : ∀ x, |h₁ (σ₁ x) + h₁ x - a * h₂ x| ≤ C)
      (_ : ∀ x, |h₁ (σ₂ x) - h₁ x| ≤ C)
      (_ : ∀ x, |h₂ (σ₂ x) + h₂ x - b * h₁ x| ≤ C)
      (_ : Northcott h₁) (x₀ x₁ : X),
      σ₁ (σ₂ x₁) ≠ σ₂ (σ₁ x₁) ∧
      x₀ ∈ Dynamics.singlePreperiodicSet (σ₁ ∘ σ₂) ∧
      involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b x₀ = 0 ∧
      involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b x₀ = 0 ∧
      x₁ ∉ Dynamics.singlePreperiodicSet (σ₁ ∘ σ₂) ∧
      0 < involutionPairPlusHeight σ₁ σ₂ h₁ h₂ a b x₁ ∧
      0 ≤ involutionPairMinusHeight σ₁ σ₂ h₁ h₂ a b x₁ := by
  let V := {p : ℤ × ℤ //
    p.1 ^ 2 - 3 * p.1 * p.2 + p.2 ^ 2 = 0 ∨ p.1 ^ 2 - 3 * p.1 * p.2 + p.2 ^ 2 = 1}
  let σ₁ : V → V := fun p ↦ ⟨(3 * p.1.2 - p.1.1, p.1.2), by
    simpa [show (3 * p.1.2 - p.1.1) ^ 2 - 3 * (3 * p.1.2 - p.1.1) * p.1.2 + p.1.2 ^ 2 =
      p.1.1 ^ 2 - 3 * p.1.1 * p.1.2 + p.1.2 ^ 2 by ring] using p.2⟩
  let σ₂ : V → V := fun p ↦ ⟨(p.1.1, 3 * p.1.1 - p.1.2), by
    simpa [show p.1.1 ^ 2 - 3 * p.1.1 * (3 * p.1.1 - p.1.2) + (3 * p.1.1 - p.1.2) ^ 2 =
      p.1.1 ^ 2 - 3 * p.1.1 * p.1.2 + p.1.2 ^ 2 by ring] using p.2⟩
  let h₁ : V → ℝ := fun p ↦ |(p.1.1 : ℝ)|
  let h₂ : V → ℝ := fun p ↦ |(p.1.2 : ℝ)|
  have hab : (4 : ℝ) < (3 : ℝ) * 3 := by norm_num
  have hσ₁ : ∀ x : V, σ₁ (σ₁ x) = x := fun x ↦ Subtype.ext (Prod.ext (by dsimp [σ₁]; ring) rfl)
  have hσ₂ : ∀ x : V, σ₂ (σ₂ x) = x := fun x ↦ Subtype.ext (Prod.ext rfl (by dsimp [σ₂]; ring))
  have h₂_σ₁ : ∀ x : V, |h₂ (σ₁ x) - h₂ x| ≤ 2 := fun x ↦ by
    dsimp only [h₂, σ₁]; rw [sub_self, abs_zero]; norm_num
  have h₁_σ₂ : ∀ x : V, |h₁ (σ₂ x) - h₁ x| ≤ 2 := fun x ↦ by
    dsimp only [h₁, σ₂]; rw [sub_self, abs_zero]; norm_num
  have h₁_σ₁ : ∀ x : V, |h₁ (σ₁ x) + h₁ x - 3 * h₂ x| ≤ 2 := by
    rintro ⟨⟨u, v⟩, huv⟩; exact markov_vieta_step u v huv
  have h₂_σ₂ : ∀ x : V, |h₂ (σ₂ x) + h₂ x - 3 * h₁ x| ≤ 2 := by
    rintro ⟨⟨u, v⟩, huv⟩
    exact markov_vieta_step v u (by
      simpa [show v ^ 2 - 3 * v * u + u ^ 2 = u ^ 2 - 3 * u * v + v ^ 2 by ring] using huv)
  have hnorth : Northcott h₁ := by
    refine ⟨fun B ↦ ?_⟩
    let M₁ : ℤ := Int.ceil (max B 0)
    let M₂ : ℤ := Int.ceil (3 * max B 0 + 1)
    have hbox : ((Set.Icc (-M₁) M₁) ×ˢ (Set.Icc (-M₂) M₂)).Finite :=
      (Set.finite_Icc (-M₁) M₁).prod (Set.finite_Icc (-M₂) M₂)
    refine (hbox.preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨⟨u, v⟩, huv⟩ hp
    change |(u : ℝ)| ≤ B at hp
    have hu_le : |(u : ℝ)| ≤ max B 0 := hp.trans (le_max_left B 0)
    have hM₁ : |(u : ℝ)| ≤ (M₁ : ℝ) := hu_le.trans (Int.le_ceil _)
    have hv_sq : (2 * (v : ℝ) - 3 * (u : ℝ)) ^ 2 ≤ (3 * |(u : ℝ)| + 2) ^ 2 := by
      have hid_int : (2 * v - 3 * u) ^ 2 = 5 * u ^ 2 + 4 * (u ^ 2 - 3 * u * v + v ^ 2) := by ring
      have hle_real : (2 * (v : ℝ) - 3 * (u : ℝ)) ^ 2 ≤ 5 * (u : ℝ) ^ 2 + 4 := by
        exact_mod_cast (by rcases huv with h0 | h1 <;> linarith : (2 * v - 3 * u) ^ 2 ≤
          5 * u ^ 2 + 4)
      have hsq_abs : |(u : ℝ)| ^ 2 = (u : ℝ) ^ 2 := sq_abs _
      nlinarith [abs_nonneg (u : ℝ)]
    have hv_lin : |2 * (v : ℝ) - 3 * (u : ℝ)| ≤ 3 * |(u : ℝ)| + 2 :=
      abs_le.mpr (abs_le_of_sq_le_sq' hv_sq (by positivity))
    have htri : 2 * |(v : ℝ)| ≤ |2 * (v : ℝ) - 3 * (u : ℝ)| + 3 * |(u : ℝ)| := by
      have h1 := abs_add_le (2 * (v : ℝ) - 3 * (u : ℝ)) (3 * (u : ℝ))
      rw [show 2 * (v : ℝ) - 3 * (u : ℝ) + 3 * (u : ℝ) = 2 * (v : ℝ) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
      exact h1
    have hM₂ : |(v : ℝ)| ≤ (M₂ : ℝ) :=
      (show |(v : ℝ)| ≤ 3 * max B 0 + 1 by linarith).trans (Int.le_ceil _)
    rcases abs_le.mp hM₁ with ⟨h1l, h1r⟩; rcases abs_le.mp hM₂ with ⟨h2l, h2r⟩
    exact ⟨⟨by exact_mod_cast h1l, by exact_mod_cast h1r⟩,
      ⟨by exact_mod_cast h2l, by exact_mod_cast h2r⟩⟩
  let x₀ : V := ⟨(0, 0), Or.inl (by norm_num)⟩
  let x₁ : V := ⟨(1, 0), Or.inr (by norm_num)⟩
  have horb : ∀ n : ℕ, ((σ₁ ∘ σ₂)^[n] x₁).1.2 < ((σ₁ ∘ σ₂)^[n] x₁).1.1 ∧
      0 ≤ ((σ₁ ∘ σ₂)^[n] x₁).1.2 ∧
      ((σ₁ ∘ σ₂)^[n] x₁).1.1 + 1 ≤ ((σ₁ ∘ σ₂)^[n + 1] x₁).1.1 := by
    have step_inv : ∀ p : V, p.1.2 < p.1.1 → 0 ≤ p.1.2 →
        ((σ₁ ∘ σ₂) p).1.2 < ((σ₁ ∘ σ₂) p).1.1 ∧
        0 ≤ ((σ₁ ∘ σ₂) p).1.2 ∧ p.1.1 + 1 ≤ ((σ₁ ∘ σ₂) p).1.1 := by
      rintro ⟨⟨u, v⟩, huv⟩ hvu hv0; dsimp only at hvu hv0
      change 3 * u - v < 3 * (3 * u - v) - u ∧ 0 ≤ 3 * u - v ∧ u + 1 ≤ 3 * (3 * u - v) - u
      omega
    intro n; induction n with
    | zero =>
      refine ⟨by norm_num [x₁], by norm_num [x₁], ?_⟩
      change (1 : ℤ) + 1 ≤ 3 * (3 * 1 - 0) - 1; norm_num
    | succ n ih =>
      rcases ih with ⟨hvu, hv0, _⟩
      have hs := step_inv ((σ₁ ∘ σ₂)^[n] x₁) hvu hv0
      rw [Function.iterate_succ_apply']
      refine ⟨hs.1, hs.2.1, ?_⟩
      simpa only [Function.iterate_succ_apply'] using (step_inv _ hs.1 hs.2.1).2.2
  have hmono : StrictMono (fun n : ℕ ↦ ((σ₁ ∘ σ₂)^[n] x₁).1.1) :=
    strictMono_nat_of_lt_succ fun n ↦ by linarith [(horb n).2.2]
  have hinf : Infinite V := Infinite.of_injective (fun n : ℕ ↦ (σ₁ ∘ σ₂)^[n] x₁)
    (fun m n hmn ↦ hmono.injective (congrArg (fun p : V ↦ p.1.1) hmn))
  have hnoncomm : σ₁ (σ₂ x₁) ≠ σ₂ (σ₁ x₁) := fun h ↦ by
    have := congrArg (fun p : V ↦ p.1.1) h; simp [σ₁, σ₂, x₁] at this
  have hx₀_prep : x₀ ∈ Dynamics.singlePreperiodicSet (σ₁ ∘ σ₂) :=
    Dynamics.fixedPoints_subset_singlePreperiodicSet (σ₁ ∘ σ₂)
      (Subtype.ext (Prod.ext (by simp [σ₁, σ₂, x₀]) (by simp [σ₁, σ₂, x₀])))
  have hx₀_ht := (@involutionPairHeight_eq_zero_iff_preperiodic V σ₁ σ₂ h₁ h₂ 3 3 2
    hab hσ₁ hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂ hnorth x₀).mpr hx₀_prep
  have hx₁_not_prep : x₁ ∉ Dynamics.singlePreperiodicSet (σ₁ ∘ σ₂) := fun hp ↦ by
    rcases (Dynamics.mem_singlePreperiodicSet_iff (σ₁ ∘ σ₂) x₁).mp hp with ⟨m, n, hmn, heq⟩
    exact (hmono hmn).ne (congrArg (fun p : V ↦ p.1.1) heq)
  have hx₁_plus_pos : 0 < involutionPairPlusHeight σ₁ σ₂ h₁ h₂ 3 3 x₁ := by
    have hbdd : BddBelow (Set.range h₁) := ⟨0, by rintro _ ⟨p, rfl⟩; exact abs_nonneg _⟩
    refine lt_of_le_of_ne
      (involutionPairPlusHeight_nonneg hab hσ₁ hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂ hbdd x₁) fun h0 ↦ ?_
    have hqsPlus := involutionPairPlusHeight_isQuasiScaling hab hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂
    obtain ⟨MPlus, _, hMPlus⟩ := exists_abs_dynamicalHeight_sub_le hqsPlus
    have hlam_gt2 : 2 < involutionPairEigenvalue 3 3 := by
      rw [involutionPairEigenvalue_def, show ((3 : ℝ) * 3 - 2) ^ 2 - 4 = 45 by norm_num]
      have h6 : (6 : ℝ) < Real.sqrt 45 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      linarith
    have hu_ge_n : ∀ n : ℕ, (n : ℝ) ≤ ((σ₁ ∘ σ₂)^[n] x₁).1.1 := by
      intro n; induction n with
      | zero => norm_num [x₁]
      | succ n ih =>
        have hst : (((σ₁ ∘ σ₂)^[n] x₁).1.1 : ℝ) + 1 ≤ (((σ₁ ∘ σ₂)^[n + 1] x₁).1.1 : ℝ) := by
          exact_mod_cast (horb n).2.2
        push_cast; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (MPlus / (involutionPairEigenvalue 3 3 - 2))
    have hN_mul : MPlus < (involutionPairEigenvalue 3 3 - 2) * (N : ℝ) := by
      linarith [(div_lt_iff₀ (sub_pos.mpr hlam_gt2)).mp hN]
    have hiter0 : involutionPairPlusHeight σ₁ σ₂ h₁ h₂ 3 3 ((σ₁ ∘ σ₂)^[N] x₁) = 0 := by
      rw [involutionPairPlusHeight_def, dynamicalHeight_iterate hqsPlus N x₁,
        ← involutionPairPlusHeight_def, ← h0, mul_zero]
    have hbd := (abs_le.mp (hMPlus ((σ₁ ∘ σ₂)^[N] x₁))).1
    rw [← involutionPairPlusHeight_def, hiter0, zero_sub] at hbd
    have hvu_r : (((σ₁ ∘ σ₂)^[N] x₁).1.2 : ℝ) < (((σ₁ ∘ σ₂)^[N] x₁).1.1 : ℝ) := by
      exact_mod_cast (horb N).1
    have hv0_r : (0 : ℝ) ≤ (((σ₁ ∘ σ₂)^[N] x₁).1.2 : ℝ) := by exact_mod_cast (horb N).2.1
    have h₁N : h₁ ((σ₁ ∘ σ₂)^[N] x₁) = (((σ₁ ∘ σ₂)^[N] x₁).1.1 : ℝ) :=
      abs_of_nonneg (hv0_r.trans hvu_r.le)
    have h₂N : h₂ ((σ₁ ∘ σ₂)^[N] x₁) = (((σ₁ ∘ σ₂)^[N] x₁).1.2 : ℝ) := abs_of_nonneg hv0_r
    have hpsi_ge : (involutionPairEigenvalue 3 3 - 2) * (N : ℝ) ≤
        (involutionPairEigenvalue 3 3 + 1) * h₁ ((σ₁ ∘ σ₂)^[N] x₁) -
          3 * h₂ ((σ₁ ∘ σ₂)^[N] x₁) := by
      rw [h₁N, h₂N]; have := hu_ge_n N; nlinarith
    linarith
  have hx₁_minus_nonneg := involutionPairMinusHeight_nonneg hab hσ₁ hσ₂ h₂_σ₁ h₁_σ₁ h₁_σ₂ h₂_σ₂
    ⟨0, by rintro _ ⟨p, rfl⟩; exact abs_nonneg _⟩ x₁
  exact ⟨V, hinf, σ₁, σ₂, h₁, h₂, 3, 3, 2, hab, hσ₁, hσ₂, h₂_σ₁, h₁_σ₁, h₁_σ₂, h₂_σ₂, hnorth,
    x₀, x₁, hnoncomm, hx₀_prep, hx₀_ht.1, hx₀_ht.2, hx₁_not_prep, hx₁_plus_pos, hx₁_minus_nonneg⟩

end InvolutionPairHeights

/-! ### 4. Family variation bounds and quadratic family witness -/

section FamilyVariationBounds

/-- **Canonical height pair family variation bound**: across a parameterized family `t : T` with
base parameter height `hT : T → ℝ`, two canonical heights `ĥ₁,t = dynamicalHeight (φ₁ t) ...`
and `ĥ₂,t = dynamicalHeight (φ₂ t) ...` approximating a common base height `h₀` within
`A₀ * hT t + B₀` and quasi-scaling errors `Aᵢ * hT t + Bᵢ` satisfy uniform linear-in-`hT t`
variation bounds relative both to `h₀` and to each other. -/
theorem canonicalHeightPair_familyVariation_bound {X T : Type*} (hT : T → ℝ)
    (φ₁ φ₂ : T → X → X) (d₁ d₂ : T → ℝ) (h₁ h₂ : T → X → ℝ) (h₀ : X → ℝ)
    (A₁ B₁ A₂ B₂ A₀ B₀ : ℝ)
    (hd₁ : ∀ t : T, 1 < d₁ t) (hd₂ : ∀ t : T, 1 < d₂ t)
    (hq₁ : ∀ (t : T) (x : X), |h₁ t (φ₁ t x) - d₁ t * h₁ t x| ≤ A₁ * hT t + B₁)
    (hq₂ : ∀ (t : T) (x : X), |h₂ t (φ₂ t x) - d₂ t * h₂ t x| ≤ A₂ * hT t + B₂)
    (hb₁ : ∀ (t : T) (x : X), |h₁ t x - h₀ x| ≤ A₀ * hT t + B₀)
    (hb₂ : ∀ (t : T) (x : X), |h₂ t x - h₀ x| ≤ A₀ * hT t + B₀)
    (t : T) (x : X) :
    |dynamicalHeight (φ₁ t) (d₁ t) (h₁ t) x - h₀ x| ≤
      (A₁ * hT t + B₁) / (d₁ t - 1) + (A₀ * hT t + B₀) ∧
    |dynamicalHeight (φ₂ t) (d₂ t) (h₂ t) x - h₀ x| ≤
      (A₂ * hT t + B₂) / (d₂ t - 1) + (A₀ * hT t + B₀) ∧
    |dynamicalHeight (φ₁ t) (d₁ t) (h₁ t) x -
        dynamicalHeight (φ₂ t) (d₂ t) (h₂ t) x| ≤
      (A₁ * hT t + B₁) / (d₁ t - 1) + (A₂ * hT t + B₂) / (d₂ t - 1) +
        2 * (A₀ * hT t + B₀) := by
  have h1 : |dynamicalHeight (φ₁ t) (d₁ t) (h₁ t) x - h₀ x| ≤
      (A₁ * hT t + B₁) / (d₁ t - 1) + (A₀ * hT t + B₀) :=
    (abs_sub_le _ (h₁ t x) _).trans
      (add_le_add (abs_dynamicalHeight_sub_le (hd₁ t) (hq₁ t) x) (hb₁ t x))
  have h2 : |dynamicalHeight (φ₂ t) (d₂ t) (h₂ t) x - h₀ x| ≤
      (A₂ * hT t + B₂) / (d₂ t - 1) + (A₀ * hT t + B₀) :=
    (abs_sub_le _ (h₂ t x) _).trans
      (add_le_add (abs_dynamicalHeight_sub_le (hd₂ t) (hq₂ t) x) (hb₂ t x))
  refine ⟨h1, h2, ?_⟩
  have htri := abs_sub_le (dynamicalHeight (φ₁ t) (d₁ t) (h₁ t) x) (h₀ x)
    (dynamicalHeight (φ₂ t) (d₂ t) (h₂ t) x)
  rw [abs_sub_comm (h₀ x)] at htri
  linarith

end FamilyVariationBounds

end Height

namespace Projectivization

/-- **Projective algebraic family variation bound**: for any family of degree-`d` (`2 ≤ d`)
projective morphisms `P_t` over a number field `K` with Nullstellensatz cofactors `Q_t` whose
two-sided constant is bounded linearly by `A * hT t + B`,
`absCanonicalAlgClosedHomogHeight` varies from `log (TauCeti.absoluteProjectiveTupleHeight p.rep)`
by at most `(A * hT t + B) / (d - 1)` uniformly across all algebraic extensions `E / K` and
points `p`. -/
theorem projectiveMorphism_familyVariation_bound {K T : Type*} [Field K] [NumberField K]
    (hT : T → ℝ) {ι : Type*} [Fintype ι] {d : ℕ} (hd : 2 ≤ d)
    (m : T → ℕ) (P : T → ι → MvPolynomial ι K) (Q : T → ι × ι → MvPolynomial ι K)
    (hPhom : ∀ t j, (P t j).IsHomogeneous d)
    (hQhom : ∀ t a, (Q t a).IsHomogeneous (m t))
    (hPQ : ∀ t i, ∑ j, Q t (i, j) * P t j = X i ^ (m t + d))
    {A B : ℝ} (hconst : ∀ t, NumberField.mvPolyTwoSidedConst (P t) (Q t) ≤ A * hT t + B)
    (t : T)
    (E : Type*) [Field E] [CharZero E] [Algebra K E] [Algebra.IsAlgebraic ℚ E]
    (p : ℙ E (ι → E)) :
    let hPt := IsAlgClosedBasePointFreeHomogeneous.of_exists_homogeneous_nullstellensatz
      (L := AlgebraicClosure K) (hPhom t) (hPQ t)
    |absCanonicalAlgClosedHomogHeight hPt E p -
        Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep)| ≤
      (A * hT t + B) / ((d : ℝ) - 1) := by
  intro hPt
  have hd_real : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
  have hstep : ∀ q : ℙ E (ι → E),
      |Real.log (TauCeti.absoluteProjectiveTupleHeight
            (algClosedHomogEvalMap (hPt.map E) q).rep) -
          (d : ℝ) * Real.log (TauCeti.absoluteProjectiveTupleHeight q.rep)| ≤ A * hT t + B := by
    intro q
    induction q using Projectivization.ind with | h x hx =>
    have hxE : ∀ i, IsAlgebraic ℚ (x i) := fun i ↦ Algebra.IsAlgebraic.isAlgebraic (x i)
    have htwo := NumberField.abs_log_absoluteProjectiveTupleHeight_aeval_sub_le
      (hPhom t) (hQhom t) (hPQ t) hxE
    rw [algClosedHomogEvalMap_mk (hPt.map E) hx, log_absTupleHeight_mk, log_absTupleHeight_mk]
    have hfun : (fun j ↦ ((P t j).map (algebraMap K E)).eval x) = fun j ↦ aeval x (P t j) :=
      funext fun j ↦ by rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    rw [hfun]
    exact htwo.trans (hconst t)
  rw [absCanonicalAlgClosedHomogHeight_def]
  exact Height.abs_dynamicalHeight_sub_le hd_real hstep p

end Projectivization

namespace MvPolynomial

section QuadraticFamily

/-- Non-diagonal parameterized quadratic endomorphism family
`Φ_t([X₀ : X₁]) = [X₀² + t X₀ X₁ : X₁²]` over `ℚ`. -/
noncomputable def quadFamilyPoly (t : ℚ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![X 0 ^ 2 + MvPolynomial.C t * X 0 * X 1, X 1 ^ 2]

/-- Definitional unfolding of `MvPolynomial.quadFamilyPoly`. -/
theorem quadFamilyPoly_def (t : ℚ) :
    quadFamilyPoly t = ![X 0 ^ 2 + MvPolynomial.C t * X 0 * X 1, X 1 ^ 2] := by
  rw [quadFamilyPoly]

@[simp] theorem quadFamilyPoly_zero (t : ℚ) :
    quadFamilyPoly t 0 = X 0 ^ 2 + MvPolynomial.C t * X 0 * X 1 := by
  rw [quadFamilyPoly_def]; rfl

@[simp] theorem quadFamilyPoly_one (t : ℚ) :
    quadFamilyPoly t 1 = X 1 ^ 2 := by
  rw [quadFamilyPoly_def]; rfl

/-- Homogeneous Nullstellensatz cofactor matrix for `MvPolynomial.quadFamilyPoly t`. -/
noncomputable def quadFamilyCofactor (t : ℚ) : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ
  | (0, 0) => X 0 ^ 2 - MvPolynomial.C t * X 0 * X 1 + MvPolynomial.C (t ^ 2) * X 1 ^ 2
  | (0, 1) => -MvPolynomial.C (t ^ 3) * X 0 * X 1
  | (1, 0) => 0
  | (1, 1) => X 1 ^ 2

/-- Definitional unfolding of `MvPolynomial.quadFamilyCofactor`. -/
theorem quadFamilyCofactor_def (t : ℚ) (a : Fin 2 × Fin 2) :
    quadFamilyCofactor t a =
      match a with
      | (0, 0) => X 0 ^ 2 - MvPolynomial.C t * X 0 * X 1 + MvPolynomial.C (t ^ 2) * X 1 ^ 2
      | (0, 1) => -MvPolynomial.C (t ^ 3) * X 0 * X 1
      | (1, 0) => 0
      | (1, 1) => X 1 ^ 2 := by
  rcases a with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem quadFamilyCofactor_zero_zero (t : ℚ) :
    quadFamilyCofactor t (0, 0) =
      X 0 ^ 2 - MvPolynomial.C t * X 0 * X 1 + MvPolynomial.C (t ^ 2) * X 1 ^ 2 := by
  rw [quadFamilyCofactor_def]

@[simp] theorem quadFamilyCofactor_zero_one (t : ℚ) :
    quadFamilyCofactor t (0, 1) = -MvPolynomial.C (t ^ 3) * X 0 * X 1 := by
  rw [quadFamilyCofactor_def]

@[simp] theorem quadFamilyCofactor_one_zero (t : ℚ) :
    quadFamilyCofactor t (1, 0) = 0 := by
  rw [quadFamilyCofactor_def]

@[simp] theorem quadFamilyCofactor_one_one (t : ℚ) :
    quadFamilyCofactor t (1, 1) = X 1 ^ 2 := by
  rw [quadFamilyCofactor_def]

theorem quadFamilyPoly_isHomogeneous (t : ℚ) (j : Fin 2) :
    (quadFamilyPoly t j).IsHomogeneous 2 := by
  fin_cases j
  · change (quadFamilyPoly t 0).IsHomogeneous 2; rw [quadFamilyPoly_zero]
    refine IsHomogeneous.add (IsHomogeneous.pow (isHomogeneous_X ℚ 0) 2) ?_
    simpa [mul_assoc] using (MvPolynomial.isHomogeneous_C (σ := Fin 2) t).mul
      ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1))
  · change (quadFamilyPoly t 1).IsHomogeneous 2; rw [quadFamilyPoly_one]
    exact IsHomogeneous.pow (isHomogeneous_X ℚ 1) 2

private lemma quadFamilyCofactor_homog (t : ℚ) (a : Fin 2 × Fin 2) :
    (quadFamilyCofactor t a).IsHomogeneous 2 := by
  rcases a with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · change (quadFamilyCofactor t (0, 0)).IsHomogeneous 2; rw [quadFamilyCofactor_zero_zero]
    refine IsHomogeneous.add (IsHomogeneous.sub (IsHomogeneous.pow (isHomogeneous_X ℚ 0) 2) ?_) ?_
    · simpa [mul_assoc] using (MvPolynomial.isHomogeneous_C (σ := Fin 2) t).mul
        ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1))
    · simpa only [zero_add, one_mul] using
        (MvPolynomial.isHomogeneous_C (σ := Fin 2) (t ^ 2)).mul
          (IsHomogeneous.pow (isHomogeneous_X ℚ 1) 2)
  · change (quadFamilyCofactor t (0, 1)).IsHomogeneous 2; rw [quadFamilyCofactor_zero_one]
    simpa only [zero_add, neg_mul, mul_assoc] using
      ((MvPolynomial.isHomogeneous_C (σ := Fin 2) (t ^ 3)).mul
        ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1))).neg
  · change (quadFamilyCofactor t (1, 0)).IsHomogeneous 2; rw [quadFamilyCofactor_one_zero]
    exact isHomogeneous_zero _ _ 2
  · change (quadFamilyCofactor t (1, 1)).IsHomogeneous 2; rw [quadFamilyCofactor_one_one]
    exact IsHomogeneous.pow (isHomogeneous_X ℚ 1) 2

theorem quadFamily_nullstellensatz (t : ℚ) (i : Fin 2) :
    ∑ j : Fin 2, quadFamilyCofactor t (i, j) * quadFamilyPoly t j = X i ^ (2 + 2) := by
  fin_cases i <;> simp [Fin.sum_univ_two] <;> ring

/-- Geometric basepoint-freeness of `MvPolynomial.quadFamilyPoly t` for every `t : ℚ`. -/
theorem quadFamily_isAlgClosedBasePointFree (t : ℚ) :
    IsAlgClosedBasePointFreeHomogeneous ℚ (AlgebraicClosure ℚ) 2 (quadFamilyPoly t) :=
  IsAlgClosedBasePointFreeHomogeneous.of_exists_homogeneous_nullstellensatz
    (quadFamilyPoly_isHomogeneous t) (quadFamily_nullstellensatz t)

end QuadraticFamily

end MvPolynomial

namespace Projectivization

section ConcreteWitness

private lemma quadFamily_heightStep (t : ℚ) (E : Type*) [Field E] [CharZero E]
    [Algebra.IsAlgebraic ℚ E] (p : ℙ E (Fin 2 → E)) :
    |Real.log (TauCeti.absoluteProjectiveTupleHeight
          (algClosedHomogEvalMap ((quadFamily_isAlgClosedBasePointFree t).map E) p).rep) -
      2 * Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep)| ≤
        4 * NumberField.absLogHeight₁ t + 7 * Real.log 2 := by
  induction p using Projectivization.ind with | h x hx =>
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ht_nonneg : 0 ≤ NumberField.absLogHeight₁ t :=
    Real.log_nonneg (NumberField.one_le_absMulHeight₁ t)
  have hC_nonneg : 0 ≤ 4 * NumberField.absLogHeight₁ t + 7 * Real.log 2 := by linarith
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, hx1])
    have hmk : mk E x hx = mk E (![1, 0] : Fin 2 → E) (by simp) :=
      (mk_eq_mk_iff' E x ![1, 0] hx (by simp)).mpr
        ⟨x 0, funext fun i ↦ by fin_cases i <;> simp [hx1]⟩
    have heval : (fun j : Fin 2 ↦
        ((quadFamilyPoly t j).map (algebraMap ℚ E)).eval ![1, 0]) = ![1, 0] := by
      ext j; fin_cases j <;> simp
    rw [hmk, algClosedHomogEvalMap_mk ((quadFamily_isAlgClosedBasePointFree t).map E)]
    simp only [heval, log_absTupleHeight_mk]
    have hht0 : TauCeti.absoluteProjectiveTupleHeight (![1, 0] : Fin 2 → E) = 1 := by
      have h1 : TauCeti.absoluteProjectiveTupleHeight (![1, 0] : Fin 2 → E) ≤ 1 := by
        have hle := TauCeti.absoluteProjectiveTupleHeight_comp_le
          (fun i ↦ Algebra.IsAlgebraic.isAlgebraic (![(0 : E), 1] i)) (Equiv.swap 0 1)
        rwa [← show (![1, 0] : Fin 2 → E) = ![0, 1] ∘ Equiv.swap 0 1 from funext fun i ↦ by
            fin_cases i <;> rfl,
          ← TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight (0 : E),
          NumberField.absMulHeight₁_zero] at hle
      have h2 : 1 ≤ TauCeti.absoluteProjectiveTupleHeight (![1, 0] : Fin 2 → E) := by
        have hle := TauCeti.absoluteProjectiveTupleHeight_comp_le
          (fun i ↦ Algebra.IsAlgebraic.isAlgebraic (![(1 : E), 0] i)) (Equiv.swap 0 1)
        rwa [← show (![(0 : E), 1] : Fin 2 → E) = ![1, 0] ∘ Equiv.swap 0 1 from funext fun i ↦ by
            fin_cases i <;> rfl,
          ← TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight (0 : E),
          NumberField.absMulHeight₁_zero] at hle
      exact le_antisymm h1 h2
    simpa [hht0] using hC_nonneg
  · let z : E := x 0 / x 1
    let tE : E := algebraMap ℚ E t
    have ht_eq : NumberField.absLogHeight₁ tE = NumberField.absLogHeight₁ t := by
      change Real.log (NumberField.absMulHeight₁ (algebraMap ℚ E t)) =
        Real.log (NumberField.absMulHeight₁ t)
      rw [TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight,
        TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight,
        show ![algebraMap ℚ E t, (1 : E)] = algebraMap ℚ E ∘ ![t, 1] from
          funext fun i ↦ by fin_cases i <;> simp,
        TauCeti.absoluteProjectiveTupleHeight_comp (algebraMap ℚ E) ![t, 1]]
    have hmk : mk E x hx = mk E ![z, 1] (by simp) :=
      (mk_eq_mk_iff' E x ![z, 1] hx (by simp)).mpr
        ⟨x 1, funext fun i ↦ by fin_cases i <;> simp [z, mul_div_cancel₀ _ hx1]⟩
    have heval : (fun j : Fin 2 ↦
        ((quadFamilyPoly t j).map (algebraMap ℚ E)).eval ![z, 1]) = ![z ^ 2 + tE * z, 1] := by
      ext j; fin_cases j <;> simp [tE, mul_assoc]
    have hp_ht : Real.log (TauCeti.absoluteProjectiveTupleHeight (mk E x hx).rep) =
        NumberField.absLogHeight₁ z := by
      rw [hmk, log_absTupleHeight_mk,
        ← TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight z]; rfl
    have hfp_ht :
        Real.log (TauCeti.absoluteProjectiveTupleHeight
          (algClosedHomogEvalMap ((quadFamily_isAlgClosedBasePointFree t).map E)
            (mk E x hx)).rep) = NumberField.absLogHeight₁ (z ^ 2 + tE * z) := by
      rw [hmk, algClosedHomogEvalMap_mk ((quadFamily_isAlgClosedBasePointFree t).map E)]
      simp only [heval, log_absTupleHeight_mk,
        ← TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight]; rfl
    rw [hp_ht, hfp_ht]
    have hz_alg : IsAlgebraic ℚ z := Algebra.IsAlgebraic.isAlgebraic z
    have htE_alg : IsAlgebraic ℚ tE := Algebra.IsAlgebraic.isAlgebraic tE
    have hupper : NumberField.absLogHeight₁ (z ^ 2 + tE * z) ≤
        2 * NumberField.absLogHeight₁ z + NumberField.absLogHeight₁ tE + Real.log 2 := by
      rw [show z ^ 2 + tE * z = z * (z + tE) by ring]
      have hm := NumberField.absLogHeight₁_mul_le hz_alg (hz_alg.add htE_alg)
      have ha := NumberField.absLogHeight₁_add_le hz_alg htE_alg
      linarith
    have h2z_bound : NumberField.absLogHeight₁ ((2 * z + tE) ^ 2) ≤
        Real.log 2 + Real.log 4 + NumberField.absLogHeight₁ (z ^ 2 + tE * z) +
          2 * NumberField.absLogHeight₁ tE := by
      rw [show (2 * z + tE) ^ 2 = 4 * (z ^ 2 + tE * z) + tE ^ 2 by ring]
      have ha := NumberField.absLogHeight₁_add_le
        ((Algebra.IsAlgebraic.isAlgebraic (4 : E)).mul ((hz_alg.pow 2).add (htE_alg.mul hz_alg)))
        (htE_alg.pow 2)
      have hm := NumberField.absLogHeight₁_mul_le
        (Algebra.IsAlgebraic.isAlgebraic (4 : E)) ((hz_alg.pow 2).add (htE_alg.mul hz_alg))
      have h4 : NumberField.absLogHeight₁ (4 : E) = Real.log 4 := by
        simpa using NumberField.absLogHeight₁_natCast (F := E) 4
      have ht2 : NumberField.absLogHeight₁ (tE ^ 2) = 2 * NumberField.absLogHeight₁ tE := by
        simpa using NumberField.absLogHeight₁_pow tE 2
      linarith
    have hpow_2zt : NumberField.absLogHeight₁ ((2 * z + tE) ^ 2) =
        2 * NumberField.absLogHeight₁ (2 * z + tE) := by
      simpa using NumberField.absLogHeight₁_pow (2 * z + tE) 2
    have h2z_sub : NumberField.absLogHeight₁ (2 * z) ≤
        Real.log 2 + NumberField.absLogHeight₁ (2 * z + tE) + NumberField.absLogHeight₁ tE := by
      have hsub := NumberField.absLogHeight₁_sub_le
        (((Algebra.IsAlgebraic.isAlgebraic (2 : E)).mul hz_alg).add htE_alg) htE_alg
      rwa [← show (2 * z : E) = (2 * z + tE) - tE by ring] at hsub
    have hz_le_2z : NumberField.absLogHeight₁ z ≤
        Real.log 2 + NumberField.absLogHeight₁ (2 * z) := by
      have hm := NumberField.absLogHeight₁_mul_le (Algebra.IsAlgebraic.isAlgebraic (2 : E)⁻¹)
        ((Algebra.IsAlgebraic.isAlgebraic (2 : E)).mul hz_alg)
      have h2inv : NumberField.absLogHeight₁ (2 : E)⁻¹ = Real.log 2 := by
        rw [NumberField.absLogHeight₁_inv]; simpa using NumberField.absLogHeight₁_natCast (F := E) 2
      rwa [← (inv_mul_cancel_left₀ (by norm_num : (2 : E) ≠ 0) z).symm, h2inv] at hm
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [ht_eq] at hupper h2z_bound h2z_sub
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Non-vacuity and sharpness witness for Silverman–Tate height and family variation**:
for the parameterized quadratic endomorphism `Φ_t([X₀ : X₁]) = [X₀² + t X₀ X₁ : X₁²]` on `ℙ¹`:
1. For every `t ∈ ℚ`, every algebraic extension `E / ℚ`, and every `p ∈ ℙ¹(E)`,
   `|absCanonicalAlgClosedHomogHeight ... t E p - log H_abs(p.rep)| ≤ 4 h(t) + 7 log 2`.
2. Instantiates both `Height.canonicalHeightPair_familyVariation_bound` (comparing `Φ_t` with `Φ_0`)
   and `Projectivization.projectiveMorphism_familyVariation_bound` on `quadFamilyPoly`.
3. At `t = 1` over `ℚ`, `[0 : 1]` is preperiodic with canonical height `0`, whereas `[1 : 1]` is
   non-preperiodic with strictly positive canonical height. -/
theorem absCanonicalAlgClosedHomogHeight_quadFamily_witness :
    (∀ (t : ℚ) (E : Type*) [Field E] [CharZero E] [Algebra.IsAlgebraic ℚ E]
        (p : ℙ E (Fin 2 → E)),
      |absCanonicalAlgClosedHomogHeight (quadFamily_isAlgClosedBasePointFree t) E p -
          Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep)| ≤
        4 * NumberField.absLogHeight₁ t + 7 * Real.log 2) ∧
    (∀ (t : ℚ) (p : ℙ ℚ (Fin 2 → ℚ)),
      |absCanonicalAlgClosedHomogHeight (quadFamily_isAlgClosedBasePointFree t) ℚ p -
        absCanonicalAlgClosedHomogHeight (quadFamily_isAlgClosedBasePointFree 0) ℚ p| ≤
        (4 * NumberField.absLogHeight₁ t + 7 * Real.log 2) + 7 * Real.log 2) ∧
    (∀ (b : Bool) (p : ℙ ℚ (Fin 2 → ℚ)),
      let P : Bool → Fin 2 → MvPolynomial (Fin 2) ℚ :=
        fun s ↦ quadFamilyPoly (if s then 1 else 0)
      let Q : Bool → Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ :=
        fun s ↦ quadFamilyCofactor (if s then 1 else 0)
      let hPt := IsAlgClosedBasePointFreeHomogeneous.of_exists_homogeneous_nullstellensatz
        (L := AlgebraicClosure ℚ) (P := P b) (Q := Q b)
        (fun j ↦ quadFamilyPoly_isHomogeneous (if b then 1 else 0) j)
        (fun i ↦ quadFamily_nullstellensatz (if b then 1 else 0) i)
      |absCanonicalAlgClosedHomogHeight hPt ℚ p -
          Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep)| ≤
        (NumberField.mvPolyTwoSidedConst (P true) (Q true) * (if b then 1 else 0) +
          NumberField.mvPolyTwoSidedConst (P false) (Q false)) / ((2 : ℝ) - 1)) ∧
    (absCanonicalAlgClosedHomogHeight (quadFamily_isAlgClosedBasePointFree 1) ℚ
        (mk ℚ (![0, 1] : Fin 2 → ℚ) (by simp)) = 0 ∧
      mk ℚ (![0, 1] : Fin 2 → ℚ) (by simp) ∈ Dynamics.singlePreperiodicSet
        (algClosedHomogEvalMap ((quadFamily_isAlgClosedBasePointFree 1).map ℚ))) ∧
    (0 < absCanonicalAlgClosedHomogHeight (quadFamily_isAlgClosedBasePointFree 1) ℚ
        (mk ℚ (![1, 1] : Fin 2 → ℚ) (by simp)) ∧
      mk ℚ (![1, 1] : Fin 2 → ℚ) (by simp) ∉ Dynamics.singlePreperiodicSet
        (algClosedHomogEvalMap ((quadFamily_isAlgClosedBasePointFree 1).map ℚ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t E _ _ _ p
    have hb := Height.abs_dynamicalHeight_sub_le
      (h := fun q : ℙ E (Fin 2 → E) ↦ Real.log (TauCeti.absoluteProjectiveTupleHeight q.rep))
      (by norm_num : (1 : ℝ) < (2 : ℝ)) (quadFamily_heightStep t E) p
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hb
    rw [absCanonicalAlgClosedHomogHeight_def]; simpa [Nat.cast_ofNat] using hb
  · intro t p
    let baseHt : ℙ ℚ (Fin 2 → ℚ) → ℝ :=
      fun q ↦ Real.log (TauCeti.absoluteProjectiveTupleHeight q.rep)
    have hpair := Height.canonicalHeightPair_familyVariation_bound NumberField.absLogHeight₁
      (fun t ↦ algClosedHomogEvalMap ((quadFamily_isAlgClosedBasePointFree t).map ℚ))
      (fun _ ↦ algClosedHomogEvalMap ((quadFamily_isAlgClosedBasePointFree 0).map ℚ))
      (fun _ ↦ (2 : ℝ)) (fun _ ↦ (2 : ℝ)) (fun _ ↦ baseHt) (fun _ ↦ baseHt) baseHt
      4 (7 * Real.log 2) 0 (7 * Real.log 2) 0 0 (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun s q ↦ quadFamily_heightStep s ℚ q)
      (fun _ q ↦ by simpa [baseHt] using quadFamily_heightStep 0 ℚ q)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) t p
    have h3 := hpair.2.2; rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h3
    rw [absCanonicalAlgClosedHomogHeight_def, absCanonicalAlgClosedHomogHeight_def]
    simpa [Nat.cast_ofNat, baseHt] using h3
  · intro b p
    let hT : Bool → ℝ := fun s ↦ if s then 1 else 0
    let P : Bool → Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun s ↦ quadFamilyPoly (if s then 1 else 0)
    let Q : Bool → Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun s ↦ quadFamilyCofactor (if s then 1 else 0)
    have hconst : ∀ s : Bool, NumberField.mvPolyTwoSidedConst (P s) (Q s) ≤
        NumberField.mvPolyTwoSidedConst (P true) (Q true) * hT s +
          NumberField.mvPolyTwoSidedConst (P false) (Q false) := fun s ↦ by
      have h0 := NumberField.mvPolyTwoSidedConst_nonneg (P true) (Q true)
      have h1 := NumberField.mvPolyTwoSidedConst_nonneg (P false) (Q false)
      cases s <;> simp [hT]; linarith
    exact projectiveMorphism_familyVariation_bound hT (by decide : 2 ≤ 2) (fun _ ↦ 2) P Q
      (fun s j ↦ quadFamilyPoly_isHomogeneous _ j) (fun s a ↦ quadFamilyCofactor_homog _ a)
      (fun s i ↦ quadFamily_nullstellensatz _ i) hconst b ℚ p
  · let φ₁ := algClosedHomogEvalMap ((quadFamily_isAlgClosedBasePointFree 1).map ℚ)
    let p₀ := mk ℚ (![0, 1] : Fin 2 → ℚ) (by simp)
    have hfix : φ₁ p₀ = p₀ := by
      dsimp only [φ₁, p₀]; rw [algClosedHomogEvalMap_mk]; congr 1; ext j; fin_cases j <;> simp
    have hp₀_prep := Dynamics.fixedPoints_subset_singlePreperiodicSet φ₁ hfix
    exact ⟨(absCanonicalAlgClosedHomogHeight_eq_zero_iff_preperiodic (by decide)
      (quadFamily_isAlgClosedBasePointFree 1) ℚ p₀).mpr hp₀_prep, hp₀_prep⟩
  · let φ₁ := algClosedHomogEvalMap ((quadFamily_isAlgClosedBasePointFree 1).map ℚ)
    let p₁ := mk ℚ (![1, 1] : Fin 2 → ℚ) (by simp)
    let a : ℕ → ℚ := Nat.rec 1 (fun _ v ↦ v ^ 2 + v)
    have ha_pos : ∀ k : ℕ, 1 ≤ a k := Nat.rec (by norm_num [a]) fun k ih ↦ by
      have : a (k + 1) = a k ^ 2 + a k := rfl; nlinarith
    have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun k ↦ by
      have : a (k + 1) = a k ^ 2 + a k := rfl; have hk := ha_pos k; nlinarith
    have horbit : ∀ k : ℕ, φ₁^[k] p₁ = mk ℚ (![a k, 1] : Fin 2 → ℚ) (by simp) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]; dsimp only [φ₁]; rw [algClosedHomogEvalMap_mk]
        congr 1; ext j; fin_cases j <;> simp [a]
    have hnot_prep : p₁ ∉ Dynamics.singlePreperiodicSet φ₁ := fun hp ↦ by
      rcases (Dynamics.mem_singlePreperiodicSet_iff φ₁ p₁).mp hp with ⟨m, n, hmn, heq⟩
      rw [horbit m, horbit n] at heq
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℚ _ _ _ _).mp heq
      have h1 : c * 1 = 1 := by simpa [Units.smul_def, smul_eq_mul] using congrFun hc 1
      have h0 : c * a n = a m := by simpa [Units.smul_def, smul_eq_mul] using congrFun hc 0
      rw [mul_one] at h1; rw [h1, one_mul] at h0; exact (ha_strict hmn).ne h0.symm
    have hne0 : absCanonicalAlgClosedHomogHeight
        (quadFamily_isAlgClosedBasePointFree 1) ℚ p₁ ≠ 0 := fun h0 ↦
      hnot_prep ((absCanonicalAlgClosedHomogHeight_eq_zero_iff_preperiodic (by decide)
        (quadFamily_isAlgClosedBasePointFree 1) ℚ p₁).mp h0)
    exact ⟨lt_of_le_of_ne (absCanonicalAlgClosedHomogHeight_nonneg (by decide)
      (quadFamily_isAlgClosedBasePointFree 1) ℚ p₁) hne0.symm, hnot_prep⟩

end ConcreteWitness

end Projectivization

end
