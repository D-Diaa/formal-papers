/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArchimedeanGreenPairing
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsGreenHeight
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryBallTheta

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Regularized Borcherds–Kudla Green Function Integrals and CM Heights on the Complex Ball `B_d`

This module develops concrete regularized Borcherds–Kudla automorphic Green function integrals on
the complex unit ball `B_d = {z ∈ ℂ^d | ∑_{i < d} ‖z_i‖² < 1}` (`U(d, 1) / (U(d) × U(1))`) via
the exponential-integral `E₁` Schwinger representation, proving Mellin `s → 0⁺` regularization
convergence and incomplete-Gamma identification, exact logarithmic singularity behavior along
analytic special divisors `Z(v)` on `B_d`, infinite lattice Green-series convergence, and exact
archimedean height evaluation at interior CM points connecting directly to
`ArchimedeanGreenPairing`, `BorcherdsGreenHeight`, and `UnitaryBallTheta`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Concrete Schwinger / Exponential-Integral Green Integrals on `B_d` (`ballDivisorDistSq`,
   `ballKudlaGreenIntegral`, `ballBorcherdsMellinGreen`)**:
   Defines the ball transverse distance squared
   `ballDivisorDistSq v z = ‖⟨ballLift z, v⟩‖² / ballBoundaryGap z`, the Schwinger integral
   `ballKudlaGreenIntegral v y z = ∫_{1}^{∞} exp(-2π y R_b(v, z) t) / t dt`, and its Mellin
   regularization `ballBorcherdsMellinGreen v y s z = ∫_{1}^{∞} exp(-2π y R_b t) t^{-(1+s)} dt`.
   Proves exact identification with `expIntegralOne` and `specialKudlaGreen`, exact bridge to the
   non-holomorphic theta kernel of `UnitaryBallTheta.ballThetaTerm`, exact `U(d, 1)`-invariance
   under `ballAction`, exact `a^s Γ(-s, a)` identification with
   `ArchimedeanGreenPairing.upperIncompleteGamma`, Lebesgue dominated convergence as `s → 0⁺`,
   two-sided `E₁` decay sandwich, and `y`-derivative heat equation.
2. **Logarithmic Singularity Along Analytic Special Divisors `Z(v)` and Infinite Lattice Green
   Convergence (`regBallKudlaGreen`, `ballDivisorGreenIntegral`)**:
   Defines the singularity-subtracted Green integral
   `regBallKudlaGreen v y z = ballKudlaGreenIntegral v y z + 2 log ‖⟨ballLift z, v⟩‖`, proving
   exact linear remainder brackets via `ArchimedeanGreenPairing.regExpIntegral_sub_const_bounds`,
   the multivariable punctured-neighborhood limit
   `regBallKudlaGreen v y z → kudlaEulerConst - log(2π y) + log(1 - |z₀|²)` as `z → z₀ ∈ Z(v)`
   in `B_d`, weighted special-divisor singularity decomposition and limit, and absolute summability
   of infinite lattice Borcherds–Kudla Green sums away from special divisors via `E₁` decay and
   `UnitaryBallTheta` majorant coercivity.
3. **Exact Archimedean Height Evaluation at Interior CM Points on `B_d` (`ballArchGreenPairing`,
   `ballBorcherdsGreenFn`)**:
   Evaluates weighted divisor Green integrals and Borcherds Green functions on interior CM
   zero-cycles `pts : κ → Fin d → ℂ` in `B_d`, proving exact matching with
   `ArchimedeanGreenPairing.kudlaArchPairingY`, `kudlaArchPairing`, and
   `BorcherdsGreenHeight.borcherdsGreenCMAvg`, `U(d, 1)`-invariance, heat-equation `y`-derivative,
   the unconditional Bruinier–Yang / BHKRY CM height formula with `-deriv (siegelProductL f) 0`,
   uniform exponential `O(e^{-T₀} / T₀)` CM-average decay bounds, and Hecke eigen-scaling.

## Main definitions

* `ballDivisorDistSq`: `U(d, 1)`-invariant transverse squared distance
  `‖hermForm (ballLift z) v‖² / ballBoundaryGap z` to the special divisor `Z(v)` on `B_d`.
* `ballKudlaGreenIntegral`: concrete Schwinger Green integral
  `∫ t in Set.Ioi 1, exp (-(2π y * ballDivisorDistSq v z * t)) / t` on `B_d`.
* `ballBorcherdsMellinGreen`: Mellin-regularized `s`-deformed Borcherds–Kudla Green integral
  `∫ t in Set.Ioi 1, exp (-(2π y * ballDivisorDistSq v z * t)) * t ^ (-(1 + s))`.
* `regBallKudlaGreen`: singularity-subtracted ball Green integral
  `ballKudlaGreenIntegral v y z + 2 log ‖hermForm (ballLift z) v‖`.
* `ballDivisorGreenIntegral`: weighted finite special-divisor Green integral on `B_d`.
* `ballArchGreenPairing`: archimedean height pairing of `ballDivisorGreenIntegral` against an
  interior CM zero-cycle on `B_d`.
* `ballBorcherdsGreenFn`: Borcherds Green function assembled from a weakly holomorphic input
  `f : ℤ →₀ ℝ` and ball divisor Green integrals.

## Main results

* `ballKudlaGreenIntegral_eq_expIntegralOne`, `ballKudlaGreenIntegral_one_eq_specialKudlaGreen`,
  `ballKudlaGreenIntegral_eq_thetaRatio_integral`, `ballKudlaGreenIntegral_ballAction`.
* `ballBorcherdsMellinGreen_eq_upperIncompleteGamma`, `tendsto_ballBorcherdsMellinGreen_zero`,
  `ballKudlaGreenIntegral_sandwich`, `hasDerivAt_ballKudlaGreenIntegral_y`.
* `regBallKudlaGreen_sub_limit_bounds`, `tendsto_regBallKudlaGreen_divisor`,
  `tendsto_ballDivisorGreenIntegral_add_log`, `summable_lattice_ballKudlaGreen`.
* `ballArchGreenPairing_eq_kudlaArchPairingY`, `ballArchGreenPairing_ballAction`,
  `hasDerivAt_ballArchGreenPairing_y`, `ballBorcherdsCMHeight_eq_siegelDeriv_add_ballGreen`,
  `ballBorcherdsCMAvg_le_exp_of_sep`, `ballBorcherdsCMAvg_hecke_eigen`.

## References

* R. E. Borcherds, *Automorphic forms with singularities on Grassmannians*, Invent. Math. **132**
  (1998), no. 3, 491–562, doi:10.1007/s002220050232.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646, doi:10.2307/2952456.
* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002), doi:10.1007/b83278.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), no. 3, 631–681, doi:10.1007/s00222-009-0192-8.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125,
  doi:10.24033/ast.1126.

## Tags

Borcherds Green function, Kudla Green integral, exponential integral, complex unit ball,
logarithmic singularity, special divisor, archimedean height, CM zero-cycle
-/

public noncomputable section

open Complex Filter Finset Matrix MeasureTheory Set Topology UpperHalfPlane
open PaperLib.ArchimedeanGreenPairing
open PaperLib.BorcherdsGreenHeight
open PaperLib.BorcherdsSingularLift
open PaperLib.HeckeSpecialDivisor
open PaperLib.KudlaMillsonTheta
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryBallTheta
open PaperLib.SpecialDivisorGreen
open scoped BigOperators ComplexConjugate Matrix Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsGreenIntegral

private lemma sigInner_eq_hermForm' {d : ℕ} (x y : Fin (d + 1) → ℂ) :
    sigInner x y = hermForm x y :=
  rfl

private lemma isSigUnitary_iff_isUnitarySig' {d : ℕ}
    (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    IsSigUnitary d g ↔ IsUnitarySig d g :=
  Iff.rfl

private lemma expIntegralOne_eq_int (t : ℝ) :
    expIntegralOne t = ∫ u in Set.Ioi (1 : ℝ), Real.exp (-(t * u)) / u :=
  rfl

private lemma regExpIntegral_eq_add_log (t : ℝ) :
    regExpIntegral t = expIntegralOne t + Real.log t :=
  rfl

private lemma divisorKudlaGreen_eq_sum' {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin (d + 1) → ℂ) :
    divisorKudlaGreen S wt vec z = ∑ i ∈ S, wt i * specialKudlaGreen (vec i) z :=
  rfl

private lemma borcherdsGreenFn_eq_ct {α : Type*} (f : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ) (z : α) :
    borcherdsGreenFn f Φ z = borcherdsConstTerm (polarPart f) (natExt fun m ↦ Φ m z) :=
  rfl

private lemma neg_of_mem_polarPart_supp {R : Type*} [CommRing R] {f : ℤ →₀ R} {n : ℤ}
    (hn : n ∈ (polarPart f).support) : n < 0 := by
  by_contra hge
  exact Finsupp.mem_support_iff.mp hn (polarPart_apply_of_nonneg f (not_lt.mp hge))

private lemma polarPart_add' {R : Type*} [CommRing R] (f₁ f₂ : ℤ →₀ R) :
    polarPart (f₁ + f₂) = polarPart f₁ + polarPart f₂ := by
  ext n
  by_cases hn : n < 0
  · obtain ⟨k, hk0, rfl⟩ : ∃ k : ℕ, 0 < k ∧ n = -(k : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
    rw [Finsupp.add_apply, polarPart_apply_of_neg _ hk0, polarPart_apply_of_neg _ hk0,
      polarPart_apply_of_neg _ hk0, Finsupp.add_apply]
  · have hge : 0 ≤ n := not_lt.mp hn
    rw [Finsupp.add_apply, polarPart_apply_of_nonneg _ hge, polarPart_apply_of_nonneg _ hge,
      polarPart_apply_of_nonneg _ hge, add_zero]

private lemma polarPart_single_neg' {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (c : R) :
    polarPart (Finsupp.single (-(m : ℤ)) c) = Finsupp.single (-(m : ℤ)) c := by
  ext n
  by_cases hn : n < 0
  · obtain ⟨k, hk0, rfl⟩ : ∃ k : ℕ, 0 < k ∧ n = -(k : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
    exact polarPart_apply_of_neg _ hk0
  · have hge : 0 ≤ n := not_lt.mp hn
    rw [polarPart_apply_of_nonneg _ hge]
    symm
    exact Finsupp.single_eq_of_ne (by omega)

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α}
    (S : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x : α ↦ ∑ i ∈ S, f i x) l (𝓝 (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
  | insert i t hit ih =>
    simp only [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_ballSqNorm' (d : ℕ) : Continuous (ballSqNorm (d := d)) := by
  have hfun : ballSqNorm (d := d) = fun z : Fin d → ℂ ↦ ∑ i : Fin d, ‖z i‖ ^ 2 :=
    funext fun z ↦ ballSqNorm_def z
  rw [hfun]
  fun_prop

private lemma continuous_ballBoundaryGap' (d : ℕ) : Continuous (ballBoundaryGap (d := d)) := by
  have hfun : ballBoundaryGap (d := d) = fun z : Fin d → ℂ ↦ 1 - ballSqNorm z :=
    funext fun z ↦ ballBoundaryGap_def z
  rw [hfun]
  exact continuous_const.sub (continuous_ballSqNorm' d)

private lemma continuous_hermForm_ballLift {d : ℕ} (v : Fin (d + 1) → ℂ) :
    Continuous (fun z : Fin d → ℂ ↦ hermForm (ballLift z) v) := by
  have hfun : (fun z : Fin d → ℂ ↦ hermForm (ballLift z) v) =
      fun z ↦ (∑ i : Fin d, starRingEnd ℂ (z i) * v i.castSucc) - v (Fin.last d) := by
    ext z
    change (∑ i : Fin d, starRingEnd ℂ (ballLift z i.castSucc) * v i.castSucc) -
      starRingEnd ℂ (ballLift z (Fin.last d)) * v (Fin.last d) = _
    have hcast : ∀ i : Fin d, ballLift z i.castSucc = z i := fun i ↦
      Fin.snoc_castSucc (α := fun _ ↦ ℂ) (1 : ℂ) z i
    have hlast : ballLift z (Fin.last d) = 1 :=
      Fin.snoc_last (α := fun _ ↦ ℂ) (1 : ℂ) z
    simp only [hcast, hlast, map_one, one_mul]
  rw [hfun]
  fun_prop

/-! ### Section 1: Concrete Schwinger & Mellin Borcherds–Kudla Green Integrals on `B_d` -/

section SchwingerGreenIntegral

/-- Transverse squared Hermitian distance `R_b(v, z) = ‖⟨ballLift z, v⟩‖² / ballBoundaryGap z`
from a point `z ∈ B_d` to the analytic special divisor `Z(v) = {z ∈ B_d | ⟨ballLift z, v⟩ = 0}`.
-/
@[expose]
def ballDivisorDistSq {d : ℕ} (v : Fin (d + 1) → ℂ) (z : Fin d → ℂ) : ℝ :=
  ‖hermForm (ballLift z) v‖ ^ 2 / ballBoundaryGap z

/-- Defining formula for `ballDivisorDistSq`. -/
theorem ballDivisorDistSq_def {d : ℕ} (v : Fin (d + 1) → ℂ) (z : Fin d → ℂ) :
    ballDivisorDistSq v z = ‖hermForm (ballLift z) v‖ ^ 2 / ballBoundaryGap z :=
  rfl

/-- Non-negativity of `ballDivisorDistSq v z` for every `z ∈ B_d`. -/
theorem ballDivisorDistSq_nonneg {d : ℕ} (v : Fin (d + 1) → ℂ) {z : Fin d → ℂ}
    (hz : IsInUnitBall z) : 0 ≤ ballDivisorDistSq v z := by
  rw [ballDivisorDistSq_def]
  exact div_nonneg (sq_nonneg _) ((isInUnitBall_iff_ballBoundaryGap_pos z).mp hz).le

/-- Special-divisor vanishing characterization: `ballDivisorDistSq v z = 0 ↔ ⟨ballLift z, v⟩ = 0`
for every `z ∈ B_d`. -/
theorem ballDivisorDistSq_eq_zero_iff {d : ℕ} (v : Fin (d + 1) → ℂ) {z : Fin d → ℂ}
    (hz : IsInUnitBall z) :
    ballDivisorDistSq v z = 0 ↔ hermForm (ballLift z) v = 0 := by
  rw [ballDivisorDistSq_def, div_eq_zero_iff,
    or_iff_left ((isInUnitBall_iff_ballBoundaryGap_pos z).mp hz).ne']
  simp

/-- Strict positivity `0 < ballDivisorDistSq v z` for `z ∈ B_d \ Z(v)`. -/
theorem ballDivisorDistSq_pos {d : ℕ} {v : Fin (d + 1) → ℂ} {z : Fin d → ℂ}
    (hz : IsInUnitBall z) (hne : hermForm (ballLift z) v ≠ 0) :
    0 < ballDivisorDistSq v z := by
  rw [ballDivisorDistSq_def]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne))
    ((isInUnitBall_iff_ballBoundaryGap_pos z).mp hz)

/-- Exact identity relating `ballDivisorDistSq` to `SpecialDivisorGreen.specialCycleParam`:
`ballDivisorDistSq v z = hermNormSq v * specialCycleParam v (ballLift z)` when `hermNormSq v ≠ 0`.
-/
theorem ballDivisorDistSq_eq_norm_mul_param {d : ℕ} {v : Fin (d + 1) → ℂ}
    (hv : hermNormSq v ≠ 0) (z : Fin d → ℂ) :
    ballDivisorDistSq v z = hermNormSq v * specialCycleParam v (ballLift z) := by
  rw [ballDivisorDistSq_def, specialCycleParam_ballLift_eq]
  field_simp [hv]

/-- Exact majorant relation `ballMajorant z v = sigQuad v + 2 * ballDivisorDistSq v z`. -/
theorem ballMajorant_eq_sigQuad_add_two_distSq {d : ℕ} {z : Fin d → ℂ} (hz : IsInUnitBall z)
    (v : Fin (d + 1) → ℂ) :
    ballMajorant z v = sigQuad v + 2 * ballDivisorDistSq v z := by
  rw [ballMajorant_eq hz, ballDivisorDistSq_def, sigInner_eq_hermForm']

/-- Exact coordinate evaluation for a standard hyperplane `Z(stdPosVec i)` on `B_d`. -/
theorem ballDivisorDistSq_stdPosVec {d : ℕ} (i : Fin d) (z : Fin d → ℂ) :
    ballDivisorDistSq (stdPosVec i) z = ‖z i‖ ^ 2 / ballBoundaryGap z := by
  have hv : hermNormSq (stdPosVec i) ≠ 0 := by rw [hermNormSq_stdPosVec]; norm_num
  rw [ballDivisorDistSq_eq_norm_mul_param hv, hermNormSq_stdPosVec, one_mul,
    specialCycleParam_stdPosVec_ballLift, ballBoundaryGap_def, ballSqNorm_def]

/-- Zero-vector evaluation `ballDivisorDistSq 0 z = 0`. -/
@[simp]
theorem ballDivisorDistSq_zero_vec {d : ℕ} (z : Fin d → ℂ) :
    ballDivisorDistSq (0 : Fin (d + 1) → ℂ) z = 0 := by
  have h0 : hermForm (ballLift z) (0 : Fin (d + 1) → ℂ) = 0 := by
    rw [← smul_zero (0 : ℂ), hermForm_smul_right, zero_mul]
  rw [ballDivisorDistSq_def, h0, norm_zero, zero_pow two_ne_zero, zero_div]

/-- Exact `U(d, 1)`-invariance of `ballDivisorDistSq` under `ballAction`. -/
theorem ballDivisorDistSq_ballAction {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) {z : Fin d → ℂ} (hz : IsInUnitBall z) (v : Fin (d + 1) → ℂ) :
    ballDivisorDistSq (g *ᵥ v) (ballAction g z) = ballDivisorDistSq v z := by
  rw [ballDivisorDistSq_def, ballDivisorDistSq_def, ballLift_ballAction hg hz, hermForm_smul_left,
    hermForm_mulVec_of_isUnitarySig ((isSigUnitary_iff_isUnitarySig' g).mp hg), norm_mul,
    Complex.norm_conj, norm_inv, mul_pow, inv_pow, ballBoundaryGap_ballAction hg hz]
  have hj : ‖ballAutomorphyFactor g z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ballAutomorphyFactor_ne_zero hg hz)
  field_simp [hj]

/-- Concrete Schwinger / Borcherds–Kudla Green function integral on the complex unit ball `B_d`:
`ballKudlaGreenIntegral v y z = ∫ t in Set.Ioi 1, exp (-(2π y * ballDivisorDistSq v z * t)) / t`.
-/
@[expose]
def ballKudlaGreenIntegral {d : ℕ} (v : Fin (d + 1) → ℂ) (y : ℝ) (z : Fin d → ℂ) : ℝ :=
  ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(2 * Real.pi * y * ballDivisorDistSq v z * t)) / t

/-- Mellin `s`-regularized Borcherds–Kudla Green integral on `B_d`:
`∫ t in Set.Ioi 1, exp (-(2π y * ballDivisorDistSq v z * t)) * t ^ (-(1 + s))`. -/
@[expose]
def ballBorcherdsMellinGreen {d : ℕ} (v : Fin (d + 1) → ℂ) (y s : ℝ) (z : Fin d → ℂ) : ℝ :=
  ∫ t in Set.Ioi (1 : ℝ),
    Real.exp (-(2 * Real.pi * y * ballDivisorDistSq v z * t)) * t ^ (-(1 + s))

/-- Defining integral formula for `ballKudlaGreenIntegral`. -/
theorem ballKudlaGreenIntegral_def {d : ℕ} (v : Fin (d + 1) → ℂ) (y : ℝ) (z : Fin d → ℂ) :
    ballKudlaGreenIntegral v y z =
      ∫ t in Set.Ioi (1 : ℝ),
        Real.exp (-(2 * Real.pi * y * ballDivisorDistSq v z * t)) / t :=
  rfl

/-- Lebesgue integrability of the Schwinger Green kernel on `Set.Ioi 1` away from `Z(v)`. -/
theorem integrableOn_ballKudlaGreenIntegral {d : ℕ} {v : Fin (d + 1) → ℂ} {y : ℝ}
    (hy : 0 < y) {z : Fin d → ℂ} (hz : IsInUnitBall z) (hne : hermForm (ballLift z) v ≠ 0) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(2 * Real.pi * y * ballDivisorDistSq v z * t)) / t)
      (Set.Ioi 1) := by
  have ha : 0 < 2 * Real.pi * y * ballDivisorDistSq v z :=
    mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hy) (ballDivisorDistSq_pos hz hne)
  exact integrableOn_expIntegralOne_integrand ha

/-- **Exact Schwinger-to-`E₁` Identification on `B_d`**:
`ballKudlaGreenIntegral v y z = expIntegralOne (2π y * ballDivisorDistSq v z)`. -/
theorem ballKudlaGreenIntegral_eq_expIntegralOne {d : ℕ} (v : Fin (d + 1) → ℂ) (y : ℝ)
    (z : Fin d → ℂ) :
    ballKudlaGreenIntegral v y z =
      expIntegralOne (2 * Real.pi * y * ballDivisorDistSq v z) := by
  rw [ballKudlaGreenIntegral_def, expIntegralOne_eq_int]

/-- At `y = 1` and `hermNormSq v > 0`, `ballKudlaGreenIntegral v 1 z` coincides identically with
`SpecialDivisorGreen.specialKudlaGreen v (ballLift z)`. -/
theorem ballKudlaGreenIntegral_one_eq_specialKudlaGreen {d : ℕ} {v : Fin (d + 1) → ℂ}
    (hv : 0 < hermNormSq v) (z : Fin d → ℂ) :
    ballKudlaGreenIntegral v 1 z = specialKudlaGreen v (ballLift z) := by
  rw [ballKudlaGreenIntegral_eq_expIntegralOne, specialKudlaGreen_eq_expIntegralOne_div hv,
    ballDivisorDistSq_def, neg_hermNormSq_ballLift_eq_boundaryGap]
  congr 1
  ring

/-- Non-negativity of `ballKudlaGreenIntegral v y z`. -/
theorem ballKudlaGreenIntegral_nonneg {d : ℕ} (v : Fin (d + 1) → ℂ) (y : ℝ) (z : Fin d → ℂ) :
    0 ≤ ballKudlaGreenIntegral v y z := by
  rw [ballKudlaGreenIntegral_eq_expIntegralOne]
  exact expIntegralOne_nonneg _

/-- Strict positivity `0 < ballKudlaGreenIntegral v y z` for `y > 0` and `z ∈ B_d \ Z(v)`. -/
theorem ballKudlaGreenIntegral_pos {d : ℕ} {v : Fin (d + 1) → ℂ} {y : ℝ} (hy : 0 < y)
    {z : Fin d → ℂ} (hz : IsInUnitBall z) (hne : hermForm (ballLift z) v ≠ 0) :
    0 < ballKudlaGreenIntegral v y z := by
  rw [ballKudlaGreenIntegral_eq_expIntegralOne]
  exact expIntegralOne_pos
    (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hy) (ballDivisorDistSq_pos hz hne))

/-- Exact `U(d, 1)`-invariance of `ballKudlaGreenIntegral` under `ballAction`. -/
theorem ballKudlaGreenIntegral_ballAction {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) {z : Fin d → ℂ} (hz : IsInUnitBall z) (v : Fin (d + 1) → ℂ)
    (y : ℝ) :
    ballKudlaGreenIntegral (g *ᵥ v) y (ballAction g z) = ballKudlaGreenIntegral v y z := by
  rw [ballKudlaGreenIntegral_eq_expIntegralOne, ballKudlaGreenIntegral_eq_expIntegralOne,
    ballDivisorDistSq_ballAction hg hz]

/-- **Exact Theta-Kernel Schwinger Bridge to `UnitaryBallTheta.ballThetaTerm`**: for `y > 0` and
`z ∈ B_d`, the integrand of `ballKudlaGreenIntegral v y z` equals the `t⁻¹`-weighted ratio of
`‖ballThetaTerm (i y t) z v‖` to its holomorphic modulus `exp(-π y t Q(v))`. -/
theorem ballKudlaGreenIntegral_eq_thetaRatio_integral {d : ℕ} (v : Fin (d + 1) → ℂ) {y : ℝ}
    (hy : 0 < y) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    ballKudlaGreenIntegral v y z =
      ∫ t in Set.Ioi (1 : ℝ),
        (‖ballThetaTerm
            ⟨((y * max t 1 : ℝ) : ℂ) * Complex.I, by
              simpa using mul_pos hy (lt_of_lt_of_le zero_lt_one (le_max_right t 1))⟩
            z v‖ *
          Real.exp (Real.pi * y * t * sigQuad v)) / t := by
  rw [ballKudlaGreenIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  rw [norm_ballThetaTerm]
  have him : (⟨((y * max t 1 : ℝ) : ℂ) * Complex.I, by
      simpa using mul_pos hy (lt_of_lt_of_le zero_lt_one (le_max_right t 1))⟩ : ℍ).im =
      y * t := by
    simp [max_eq_left ht1]
  rw [him, ballMajorant_eq_sigQuad_add_two_distSq hz, ← Real.exp_add]
  congr 2
  ring

/-- **Sharp Two-Sided `E₁` Exponential-Decay Sandwich on `B_d`**: for `y > 0` and `z ∈ B_d \ Z(v)`,
setting `a = 2π y * ballDivisorDistSq v z`, we have
`exp(-a) / (a + 1) ≤ ballKudlaGreenIntegral v y z ≤ exp(-a) / a`. -/
theorem ballKudlaGreenIntegral_sandwich {d : ℕ} {v : Fin (d + 1) → ℂ} {y : ℝ} (hy : 0 < y)
    {z : Fin d → ℂ} (hz : IsInUnitBall z) (hne : hermForm (ballLift z) v ≠ 0) :
    Real.exp (-(2 * Real.pi * y * ballDivisorDistSq v z)) /
        (2 * Real.pi * y * ballDivisorDistSq v z + 1) ≤ ballKudlaGreenIntegral v y z ∧
      ballKudlaGreenIntegral v y z ≤
        Real.exp (-(2 * Real.pi * y * ballDivisorDistSq v z)) /
          (2 * Real.pi * y * ballDivisorDistSq v z) := by
  rw [ballKudlaGreenIntegral_eq_expIntegralOne]
  exact expIntegralOne_sandwich
    (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hy) (ballDivisorDistSq_pos hz hne))

/-- **Exact `y`-Derivative Heat Equation on `B_d`**: differentiating
`y ↦ ballKudlaGreenIntegral v y z` yields `-(exp(-2π y * ballDivisorDistSq v z) / y)`. -/
theorem hasDerivAt_ballKudlaGreenIntegral_y {d : ℕ} {v : Fin (d + 1) → ℂ} {y : ℝ} (hy : 0 < y)
    {z : Fin d → ℂ} (hz : IsInUnitBall z) (hne : hermForm (ballLift z) v ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ballKudlaGreenIntegral v t z)
      (-(Real.exp (-(2 * Real.pi * y * ballDivisorDistSq v z)) / y)) y := by
  set c : ℝ := 2 * Real.pi * ballDivisorDistSq v z
  have hc : 0 < c := mul_pos (mul_pos two_pos Real.pi_pos) (ballDivisorDistSq_pos hz hne)
  have hcy : 0 < c * y := mul_pos hc hy
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c y := by
    simpa using (hasDerivAt_id y).const_mul c
  have hcomp := (hasDerivAt_expIntegralOne hcy).comp y hlin
  have hfun : (fun t : ℝ ↦ ballKudlaGreenIntegral v t z) =
      expIntegralOne ∘ (fun t : ℝ ↦ c * t) := by
    ext t
    rw [ballKudlaGreenIntegral_eq_expIntegralOne, Function.comp_apply]
    congr 1
    dsimp only [c]
    ring
  rw [hfun]
  convert hcomp using 1
  dsimp only [c]
  have h1 : 2 * Real.pi * ballDivisorDistSq v z * y = 2 * Real.pi * y * ballDivisorDistSq v z := by
    ring
  have hd_ne : ballDivisorDistSq v z ≠ 0 := (ballDivisorDistSq_pos hz hne).ne'
  rw [h1]
  field_simp [hc.ne', hy.ne', hd_ne]

/-- Strict antitonicity of `y ↦ ballKudlaGreenIntegral v y z` on `(0, ∞)` away from `Z(v)`. -/
theorem ballKudlaGreenIntegral_strictAntiOn_y {d : ℕ} {v : Fin (d + 1) → ℂ}
    {z : Fin d → ℂ} (hz : IsInUnitBall z) (hne : hermForm (ballLift z) v ≠ 0) :
    StrictAntiOn (fun y : ℝ ↦ ballKudlaGreenIntegral v y z) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro y hy
    exact (hasDerivAt_ballKudlaGreenIntegral_y hy hz hne).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    rw [(hasDerivAt_ballKudlaGreenIntegral_y hy hz hne).deriv]
    have hy0 : 0 < y := hy
    have hpos : 0 < Real.exp (-(2 * Real.pi * y * ballDivisorDistSq v z)) / y := by positivity
    linarith

/-- Exact evaluation at `s = 0`: `ballBorcherdsMellinGreen v y 0 z = ballKudlaGreenIntegral v y z`.
-/
@[simp]
theorem ballBorcherdsMellinGreen_zero {d : ℕ} (v : Fin (d + 1) → ℂ) (y : ℝ) (z : Fin d → ℂ) :
    ballBorcherdsMellinGreen v y 0 z = ballKudlaGreenIntegral v y z := by
  rw [ballBorcherdsMellinGreen, ballKudlaGreenIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [add_zero, Real.rpow_neg_one, div_eq_mul_inv]

/-- **Exact Incomplete-Gamma Identification of the Mellin-Regularized Green Integral**: for `y > 0`,
`z ∈ B_d \ Z(v)`, and `a = 2π y * ballDivisorDistSq v z`,
`ballBorcherdsMellinGreen v y s z = a^s * upperIncompleteGamma (-s) a`. -/
theorem ballBorcherdsMellinGreen_eq_upperIncompleteGamma {d : ℕ} {v : Fin (d + 1) → ℂ} {y : ℝ}
    (hy : 0 < y) {z : Fin d → ℂ} (hz : IsInUnitBall z) (hne : hermForm (ballLift z) v ≠ 0)
    (s : ℝ) :
    ballBorcherdsMellinGreen v y s z =
      (2 * Real.pi * y * ballDivisorDistSq v z) ^ s *
        upperIncompleteGamma (-s) (2 * Real.pi * y * ballDivisorDistSq v z) := by
  set a : ℝ := 2 * Real.pi * y * ballDivisorDistSq v z
  have ha : 0 < a := mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hy)
    (ballDivisorDistSq_pos hz hne)
  rw [ballBorcherdsMellinGreen, upperIncompleteGamma_eq_integral]
  have hcomp := integral_comp_mul_left_Ioi' (fun u : ℝ ↦ u ^ (-s - 1) * Real.exp (-u)) (1 : ℝ) ha
  rw [mul_one, smul_eq_mul, ← integral_const_mul] at hcomp
  rw [← hcomp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : (0 : ℝ) < t := lt_trans zero_lt_one ht
  have hpow : (a * t) ^ (-s - 1) = a ^ (-s - 1) * t ^ (-s - 1) :=
    Real.mul_rpow ha.le ht_pos.le
  have hexp_eq : -(1 + s) = -s - 1 := by ring
  have ha_cancel : a ^ s * (a * a ^ (-s - 1)) = 1 := by
    calc a ^ s * (a * a ^ (-s - 1))
        = a ^ s * (a ^ (1 : ℝ) * a ^ (-s - 1)) := by rw [Real.rpow_one]
      _ = a ^ s * a ^ (1 + (-s - 1)) := by rw [← Real.rpow_add ha]
      _ = a ^ (s + (1 + (-s - 1))) := by rw [← Real.rpow_add ha]
      _ = a ^ (0 : ℝ) := by congr 1; ring
      _ = 1 := Real.rpow_zero a
  rw [hpow, hexp_eq]
  calc Real.exp (-(a * t)) * t ^ (-s - 1)
      = (a ^ s * (a * a ^ (-s - 1))) * (Real.exp (-(a * t)) * t ^ (-s - 1)) := by
          rw [ha_cancel, one_mul]
    _ = a ^ s * (a * (a ^ (-s - 1) * t ^ (-s - 1) * Real.exp (-(a * t)))) := by ring

/-- **Mellin `s → 0⁺` Regularization Limit on `B_d`**: by Lebesgue dominated convergence on
`(1, ∞)` against `exp(-2π y R_b t) / t`, `ballBorcherdsMellinGreen v y s z` converges to
`ballKudlaGreenIntegral v y z` as `s → 0⁺`. -/
theorem tendsto_ballBorcherdsMellinGreen_zero {d : ℕ} {v : Fin (d + 1) → ℂ} {y : ℝ} (hy : 0 < y)
    {z : Fin d → ℂ} (hz : IsInUnitBall z) (hne : hermForm (ballLift z) v ≠ 0) :
    Tendsto (fun s : ℝ ↦ ballBorcherdsMellinGreen v y s z) (𝓝[≥] 0)
      (𝓝 (ballKudlaGreenIntegral v y z)) := by
  set a : ℝ := 2 * Real.pi * y * ballDivisorDistSq v z
  have ha : 0 < a := mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hy)
    (ballDivisorDistSq_pos hz hne)
  have hdom : Integrable (fun t : ℝ ↦ Real.exp (-(a * t)) / t) (volume.restrict (Set.Ioi 1)) :=
    integrableOn_expIntegralOne_integrand ha
  refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ Real.exp (-(a * t)) / t)
    ?_ ?_ hdom ?_
  · refine Eventually.of_forall fun s ↦ ?_
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-(a * t)) * t ^ (-(1 + s))) (Set.Ioi 1) := by
      refine ContinuousOn.mul (by fun_prop) ?_
      refine ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_
      exact Or.inl (lt_trans zero_lt_one ht).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht_pos : (0 : ℝ) < t := lt_trans zero_lt_one ht1
    have hs0 : (0 : ℝ) ≤ s := hs
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht_pos _))]
    have hpow : t ^ (-(1 + s)) ≤ t ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    rw [Real.rpow_neg_one] at hpow
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hrpow : ContinuousAt (fun s : ℝ ↦ t ^ (-(1 + s))) 0 := by
      have hexp : ContinuousAt (fun s : ℝ ↦ -(1 + s)) 0 := by fun_prop
      exact ContinuousAt.rpow continuousAt_const hexp (Or.inl ht_pos.ne')
    have htend : Tendsto (fun s : ℝ ↦ Real.exp (-(a * t)) * t ^ (-(1 + s))) (𝓝[≥] 0)
        (𝓝 (Real.exp (-(a * t)) * t ^ (-(1 + (0 : ℝ))))) :=
      ((tendsto_const_nhds (x := Real.exp (-(a * t)))).mul
        (hrpow.tendsto.mono_left nhdsWithin_le_nhds))
    simpa only [add_zero, Real.rpow_neg_one, ← div_eq_mul_inv] using htend

end SchwingerGreenIntegral

/-! ### Section 2: Logarithmic Singularity Along `Z(v)` & Infinite Lattice Green Convergence -/

section SingularityAndConvergence

/-- Singularity-subtracted single-vector Borcherds–Kudla Green integral on `B_d`:
`regBallKudlaGreen v y z = ballKudlaGreenIntegral v y z + 2 * log ‖hermForm (ballLift z) v‖`. -/
@[expose]
def regBallKudlaGreen {d : ℕ} (v : Fin (d + 1) → ℂ) (y : ℝ) (z : Fin d → ℂ) : ℝ :=
  ballKudlaGreenIntegral v y z + 2 * Real.log ‖hermForm (ballLift z) v‖

/-- Defining formula for `regBallKudlaGreen`. -/
theorem regBallKudlaGreen_def {d : ℕ} (v : Fin (d + 1) → ℂ) (y : ℝ) (z : Fin d → ℂ) :
    regBallKudlaGreen v y z =
      ballKudlaGreenIntegral v y z + 2 * Real.log ‖hermForm (ballLift z) v‖ :=
  rfl

/-- Exact identification of `regBallKudlaGreen` via `ArchimedeanGreenPairing.regExpIntegral`:
`regBallKudlaGreen v y z = regExpIntegral (2π y R_b) - log(2π y) + log(1 - |z|²)`. -/
theorem regBallKudlaGreen_eq_regExpIntegral {d : ℕ} {v : Fin (d + 1) → ℂ} {y : ℝ} (hy : 0 < y)
    {z : Fin d → ℂ} (hz : IsInUnitBall z) (hne : hermForm (ballLift z) v ≠ 0) :
    regBallKudlaGreen v y z =
      regExpIntegral (2 * Real.pi * y * ballDivisorDistSq v z) -
        Real.log (2 * Real.pi * y) + Real.log (ballBoundaryGap z) := by
  have hpiy : 0 < 2 * Real.pi * y := mul_pos (mul_pos two_pos Real.pi_pos) hy
  have hnorm : 0 < ‖hermForm (ballLift z) v‖ := norm_pos_iff.mpr hne
  have hgap : 0 < ballBoundaryGap z := (isInUnitBall_iff_ballBoundaryGap_pos z).mp hz
  have hlog : Real.log (2 * Real.pi * y * ballDivisorDistSq v z) =
      Real.log (2 * Real.pi * y) + 2 * Real.log ‖hermForm (ballLift z) v‖ -
        Real.log (ballBoundaryGap z) := by
    rw [ballDivisorDistSq_def, Real.log_mul hpiy.ne' (div_pos (sq_pos_of_pos hnorm) hgap).ne',
      Real.log_div (sq_pos_of_pos hnorm).ne' hgap.ne', Real.log_pow]
    push_cast
    ring
  rw [regBallKudlaGreen_def, ballKudlaGreenIntegral_eq_expIntegralOne, regExpIntegral_eq_add_log,
    hlog]
  ring

/-- **Quantitative Linear Singularity Remainder Bracket Along `Z(v)` on `B_d`**: whenever `y > 0`,
`z ∈ B_d \ Z(v)`, and `2π y * ballDivisorDistSq v z ≤ 1`,
`0 ≤ regBallKudlaGreen v y z - (kudlaEulerConst - log(2π y) + log(ballBoundaryGap z)) ≤ 2π y R_b`.
-/
theorem regBallKudlaGreen_sub_limit_bounds {d : ℕ} {v : Fin (d + 1) → ℂ} {y : ℝ} (hy : 0 < y)
    {z : Fin d → ℂ} (hz : IsInUnitBall z) (hne : hermForm (ballLift z) v ≠ 0)
    (hle : 2 * Real.pi * y * ballDivisorDistSq v z ≤ 1) :
    0 ≤ regBallKudlaGreen v y z -
        (kudlaEulerConst - Real.log (2 * Real.pi * y) + Real.log (ballBoundaryGap z)) ∧
      regBallKudlaGreen v y z -
        (kudlaEulerConst - Real.log (2 * Real.pi * y) + Real.log (ballBoundaryGap z)) ≤
        2 * Real.pi * y * ballDivisorDistSq v z := by
  have ha : 0 < 2 * Real.pi * y * ballDivisorDistSq v z :=
    mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hy) (ballDivisorDistSq_pos hz hne)
  have hbd := regExpIntegral_sub_const_bounds ha hle
  rw [regBallKudlaGreen_eq_regExpIntegral hy hz hne]
  constructor <;> linarith

/-- **Exact Multivariable Logarithmic Singularity Limit Along Analytic Special Divisors `Z(v)`
on `B_d`**: for every interior point `z₀ ∈ Z(v) ∩ B_d` (`hermForm (ballLift z₀) v = 0`), as
`z → z₀` avoiding `Z(v)`, `ballKudlaGreenIntegral v y z + 2 log ‖⟨ballLift z, v⟩‖` converges to
`kudlaEulerConst - log(2π y) + log(1 - |z₀|²)`. -/
theorem tendsto_regBallKudlaGreen_divisor {d : ℕ} {v : Fin (d + 1) → ℂ} {y : ℝ} (hy : 0 < y)
    {z₀ : Fin d → ℂ} (hz₀ : IsInUnitBall z₀) (horth : hermForm (ballLift z₀) v = 0) :
    Tendsto (regBallKudlaGreen v y)
      (𝓝[{z : Fin d → ℂ | hermForm (ballLift z) v ≠ 0}] z₀)
      (𝓝 (kudlaEulerConst - Real.log (2 * Real.pi * y) + Real.log (ballBoundaryGap z₀))) := by
  set S : Set (Fin d → ℂ) := {z : Fin d → ℂ | hermForm (ballLift z) v ≠ 0}
  have hopen_ball : IsOpen {z : Fin d → ℂ | 0 < ballBoundaryGap z} :=
    isOpen_lt continuous_const (continuous_ballBoundaryGap' d)
  have hball_mem : {z : Fin d → ℂ | 0 < ballBoundaryGap z} ∈ 𝓝[S] z₀ :=
    nhdsWithin_le_nhds (hopen_ball.mem_nhds ((isInUnitBall_iff_ballBoundaryGap_pos z₀).mp hz₀))
  have hev_eq : regBallKudlaGreen v y =ᶠ[𝓝[S] z₀]
      fun z : Fin d → ℂ ↦
        regExpIntegral (2 * Real.pi * y * ballDivisorDistSq v z) -
          Real.log (2 * Real.pi * y) + Real.log (ballBoundaryGap z) := by
    filter_upwards [hball_mem, self_mem_nhdsWithin] with z hz_gap hz_ne
    exact regBallKudlaGreen_eq_regExpIntegral hy
      ((isInUnitBall_iff_ballBoundaryGap_pos z).mpr hz_gap) hz_ne
  refine Tendsto.congr' hev_eq.symm ?_
  have hgap_pos : 0 < ballBoundaryGap z₀ := (isInUnitBall_iff_ballBoundaryGap_pos z₀).mp hz₀
  have hgap_tend : Tendsto (ballBoundaryGap (d := d)) (𝓝[S] z₀) (𝓝 (ballBoundaryGap z₀)) :=
    (continuous_ballBoundaryGap' d).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlog_gap : Tendsto (fun z : Fin d → ℂ ↦ Real.log (ballBoundaryGap z)) (𝓝[S] z₀)
      (𝓝 (Real.log (ballBoundaryGap z₀))) :=
    (Real.continuousAt_log hgap_pos.ne').tendsto.comp hgap_tend
  have harg_zero : Tendsto (fun z : Fin d → ℂ ↦ 2 * Real.pi * y * ballDivisorDistSq v z)
      (𝓝[S] z₀) (𝓝 0) := by
    have hnum : Tendsto (fun z : Fin d → ℂ ↦ ‖hermForm (ballLift z) v‖ ^ 2) (𝓝[S] z₀) (𝓝 0) := by
      have hc : Continuous (fun z : Fin d → ℂ ↦ ‖hermForm (ballLift z) v‖ ^ 2) :=
        (continuous_hermForm_ballLift v).norm.pow 2
      have h0 : Tendsto (fun z : Fin d → ℂ ↦ ‖hermForm (ballLift z) v‖ ^ 2) (𝓝[S] z₀)
          (𝓝 (‖hermForm (ballLift z₀) v‖ ^ 2)) :=
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [horth, norm_zero, zero_pow two_ne_zero] using h0
    have hdiv : Tendsto (ballDivisorDistSq v) (𝓝[S] z₀) (𝓝 (0 / ballBoundaryGap z₀)) :=
      hnum.div hgap_tend hgap_pos.ne'
    rw [zero_div] at hdiv
    simpa only [mul_zero] using hdiv.const_mul (2 * Real.pi * y)
  have harg_gt : Tendsto (fun z : Fin d → ℂ ↦ 2 * Real.pi * y * ballDivisorDistSq v z)
      (𝓝[S] z₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_zero ?_
    filter_upwards [hball_mem, self_mem_nhdsWithin] with z hz_gap hz_ne
    exact mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hy)
      (ballDivisorDistSq_pos ((isInUnitBall_iff_ballBoundaryGap_pos z).mpr hz_gap) hz_ne)
  have hreg_tend : Tendsto (fun z : Fin d → ℂ ↦
      regExpIntegral (2 * Real.pi * y * ballDivisorDistSq v z)) (𝓝[S] z₀) (𝓝 kudlaEulerConst) :=
    tendsto_regExpIntegral_zero.comp harg_gt
  exact (hreg_tend.sub tendsto_const_nhds).add hlog_gap

/-- Continuity of `z ↦ ballKudlaGreenIntegral v y z` at every point `z₀ ∈ B_d \ Z(v)` away from
the special divisor `Z(v)`. -/
theorem continuousAt_ballKudlaGreenIntegral {d : ℕ} {v : Fin (d + 1) → ℂ} {y : ℝ} (hy : 0 < y)
    {z₀ : Fin d → ℂ} (hz₀ : IsInUnitBall z₀) (hne : hermForm (ballLift z₀) v ≠ 0) :
    ContinuousAt (ballKudlaGreenIntegral v y) z₀ := by
  have ha : 0 < 2 * Real.pi * y * ballDivisorDistSq v z₀ :=
    mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hy) (ballDivisorDistSq_pos hz₀ hne)
  have hgap_ne : ballBoundaryGap z₀ ≠ 0 := ((isInUnitBall_iff_ballBoundaryGap_pos z₀).mp hz₀).ne'
  have hdist_cont : ContinuousAt (ballDivisorDistSq v) z₀ :=
    (((continuous_hermForm_ballLift v).norm.pow 2).continuousAt.div
      (continuous_ballBoundaryGap' d).continuousAt hgap_ne)
  have harg_cont : ContinuousAt (fun z : Fin d → ℂ ↦ 2 * Real.pi * y * ballDivisorDistSq v z) z₀ :=
    continuousAt_const.mul hdist_cont
  have he1_cont : ContinuousAt expIntegralOne (2 * Real.pi * y * ballDivisorDistSq v z₀) :=
    (hasDerivAt_expIntegralOne ha).continuousAt
  have hfun : ballKudlaGreenIntegral v y =
      fun z : Fin d → ℂ ↦ expIntegralOne (2 * Real.pi * y * ballDivisorDistSq v z) :=
    funext fun z ↦ ballKudlaGreenIntegral_eq_expIntegralOne v y z
  rw [hfun]
  exact ContinuousAt.comp
    (f := fun z : Fin d → ℂ ↦ 2 * Real.pi * y * ballDivisorDistSq v z)
    (g := expIntegralOne) he1_cont harg_cont

/-- Weighted finite special-divisor Borcherds–Kudla Green integral on `B_d`:
`ballDivisorGreenIntegral S wt vec y z = ∑ i ∈ S, wt i * ballKudlaGreenIntegral (vec i) y z`. -/
@[expose]
def ballDivisorGreenIntegral {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (y : ℝ) (z : Fin d → ℂ) : ℝ :=
  ∑ i ∈ S, wt i * ballKudlaGreenIntegral (vec i) y z

/-- Defining sum expansion of `ballDivisorGreenIntegral`. -/
theorem ballDivisorGreenIntegral_def {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (y : ℝ) (z : Fin d → ℂ) :
    ballDivisorGreenIntegral S wt vec y z =
      ∑ i ∈ S, wt i * ballKudlaGreenIntegral (vec i) y z :=
  rfl

/-- Empty-divisor evaluation `ballDivisorGreenIntegral ∅ wt vec y z = 0`. -/
@[simp]
theorem ballDivisorGreenIntegral_empty {ι : Type*} {d : ℕ} (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (y : ℝ) (z : Fin d → ℂ) :
    ballDivisorGreenIntegral (∅ : Finset ι) wt vec y z = 0 := by
  simp [ballDivisorGreenIntegral]

/-- At `y = 1`, `ballDivisorGreenIntegral S wt vec 1 z` equals
`divisorKudlaGreen S wt vec (ballLift z)` for positive-norm divisor vectors. -/
theorem ballDivisorGreenIntegral_one_eq_divisorKudlaGreen {ι : Type*} {d : ℕ} (S : Finset ι)
    (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ) (hv : ∀ i ∈ S, 0 < hermNormSq (vec i))
    (z : Fin d → ℂ) :
    ballDivisorGreenIntegral S wt vec 1 z = divisorKudlaGreen S wt vec (ballLift z) := by
  rw [ballDivisorGreenIntegral_def, divisorKudlaGreen_eq_sum']
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [ballKudlaGreenIntegral_one_eq_specialKudlaGreen (hv i hi)]

/-- Exact `U(d, 1)`-invariance of `ballDivisorGreenIntegral` under `ballAction`. -/
theorem ballDivisorGreenIntegral_ballAction {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) {z : Fin d → ℂ} (hz : IsInUnitBall z) (y : ℝ) :
    ballDivisorGreenIntegral S wt (fun i ↦ g *ᵥ vec i) y (ballAction g z) =
      ballDivisorGreenIntegral S wt vec y z := by
  rw [ballDivisorGreenIntegral_def, ballDivisorGreenIntegral_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ballKudlaGreenIntegral_ballAction hg hz]

/-- **Weighted Divisor Logarithmic Singularity Limit on `B_d`**: splitting `S` into singular
components `S_sing ⊆ S` passing through `z₀ ∈ B_d` and regular components `S \ S_sing` avoiding
`z₀`, adding `∑_{i ∈ S_sing} 2 wt_i log ‖⟨ballLift z, vec i⟩‖` cancels every logarithmic pole with
exact continuous limit `(∑_{i ∈ S_sing} wt_i) (kudlaEulerConst - log(2π y) + log(1 - |z₀|²)) +
ballDivisorGreenIntegral (S \ S_sing) wt vec y z₀`. -/
theorem tendsto_ballDivisorGreenIntegral_add_log {ι : Type*} [DecidableEq ι] {d : ℕ}
    (S S_sing : Finset ι) (hsub : S_sing ⊆ S) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ)
    {y : ℝ} (hy : 0 < y) {z₀ : Fin d → ℂ} (hz₀ : IsInUnitBall z₀)
    (hsing : ∀ i ∈ S_sing, hermForm (ballLift z₀) (vec i) = 0)
    (hreg : ∀ i ∈ S \ S_sing, hermForm (ballLift z₀) (vec i) ≠ 0) :
    Tendsto
      (fun z : Fin d → ℂ ↦
        ballDivisorGreenIntegral S wt vec y z +
          ∑ i ∈ S_sing, wt i * (2 * Real.log ‖hermForm (ballLift z) (vec i)‖))
      (𝓝[{z : Fin d → ℂ | ∀ i ∈ S_sing, hermForm (ballLift z) (vec i) ≠ 0}] z₀)
      (𝓝 ((∑ i ∈ S_sing, wt i) *
          (kudlaEulerConst - Real.log (2 * Real.pi * y) + Real.log (ballBoundaryGap z₀)) +
        ballDivisorGreenIntegral (S \ S_sing) wt vec y z₀)) := by
  set U : Set (Fin d → ℂ) := {z : Fin d → ℂ | ∀ i ∈ S_sing, hermForm (ballLift z) (vec i) ≠ 0}
  have hdecomp :
      (fun z : Fin d → ℂ ↦
        ballDivisorGreenIntegral S wt vec y z +
          ∑ i ∈ S_sing, wt i * (2 * Real.log ‖hermForm (ballLift z) (vec i)‖)) =
      fun z : Fin d → ℂ ↦
        (∑ i ∈ S_sing, wt i * regBallKudlaGreen (vec i) y z) +
          ballDivisorGreenIntegral (S \ S_sing) wt vec y z := by
    ext z
    rw [ballDivisorGreenIntegral_def, ballDivisorGreenIntegral_def]
    have hsplit : ∑ i ∈ S, wt i * ballKudlaGreenIntegral (vec i) y z =
        (∑ i ∈ S_sing, wt i * ballKudlaGreenIntegral (vec i) y z) +
          ∑ i ∈ S \ S_sing, wt i * ballKudlaGreenIntegral (vec i) y z := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hsub]
      exact Finset.sum_union disjoint_sdiff
    have hadd : (∑ i ∈ S_sing, wt i * ballKudlaGreenIntegral (vec i) y z) +
        (∑ i ∈ S_sing, wt i * (2 * Real.log ‖hermForm (ballLift z) (vec i)‖)) =
        ∑ i ∈ S_sing, wt i * regBallKudlaGreen (vec i) y z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [regBallKudlaGreen_def]
      ring
    linarith
  rw [hdecomp, Finset.sum_mul]
  refine Tendsto.add ?_ ?_
  · refine tendsto_finset_sum_real S_sing fun i hi ↦ ?_
    have hsub_u : U ⊆ {z : Fin d → ℂ | hermForm (ballLift z) (vec i) ≠ 0} :=
      fun z hz ↦ hz i hi
    have hi_tend := (tendsto_regBallKudlaGreen_divisor hy hz₀ (hsing i hi)).mono_left
      (nhdsWithin_mono z₀ hsub_u)
    exact hi_tend.const_mul (wt i)
  · have hreg_tend : Tendsto (ballDivisorGreenIntegral (S \ S_sing) wt vec y) (𝓝 z₀)
        (𝓝 (ballDivisorGreenIntegral (S \ S_sing) wt vec y z₀)) := by
      rw [show ballDivisorGreenIntegral (S \ S_sing) wt vec y =
          fun z ↦ ∑ i ∈ S \ S_sing, wt i * ballKudlaGreenIntegral (vec i) y z from
        funext fun z ↦ ballDivisorGreenIntegral_def _ _ _ _ z]
      refine tendsto_finset_sum_real (S \ S_sing) fun i hi ↦ ?_
      exact (continuousAt_ballKudlaGreenIntegral hy hz₀ (hreg i hi)).tendsto.const_mul (wt i)
    exact hreg_tend.mono_left nhdsWithin_le_nhds

/-- **Absolute Summability of the Infinite Lattice Borcherds–Kudla Green Series on `B_d`**:
combining the `E₁` upper bound `ballKudlaGreenIntegral (L v) y z ≤ exp(-2π y R_b) / (2π y R_b)`
with `UnitaryBallTheta` majorant coercivity proves that for any coercive lattice `L`, `y > 0`,
`z ∈ B_d`, and separation threshold `δ > 0`, the infinite lattice Green series weighted by
`exp(-π y Q(L v))` over all lattice vectors with `ballDivisorDistSq (L v) z ≥ δ` is summable. -/
theorem summable_lattice_ballKudlaGreen {d r : ℕ} (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin r → ℤ, c * (∑ j : Fin r, (v j : ℝ) ^ 2) ≤ euclidNormSq (L v))
    {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    Summable (fun v : Fin r → ℤ ↦
      if δ ≤ ballDivisorDistSq (L v) z then
        Real.exp (-Real.pi * y * sigQuad (L v)) * ballKudlaGreenIntegral (L v) y z
      else 0) := by
  let τ : ℍ := ⟨(y : ℂ) * Complex.I, by simpa using hy⟩
  have hdom : Summable (fun v : Fin r → ℤ ↦
      (1 / (2 * Real.pi * y * δ)) * ‖ballThetaTerm τ z (L v)‖) :=
    (summable_ballThetaTerm L hc hcoerc τ hz).norm.mul_left _
  refine hdom.of_nonneg_of_le (fun v ↦ ?_) (fun v ↦ ?_)
  · split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (ballKudlaGreenIntegral_nonneg _ _ _)
    · exact le_rfl
  · split_ifs with hsep
    · have hne : hermForm (ballLift z) (L v) ≠ 0 := by
        intro h0
        have hzero := (ballDivisorDistSq_eq_zero_iff (L v) hz).mpr h0
        linarith
      have hup := (ballKudlaGreenIntegral_sandwich hy hz hne).2
      have hden_le : 2 * Real.pi * y * δ ≤ 2 * Real.pi * y * ballDivisorDistSq (L v) z :=
        mul_le_mul_of_nonneg_left hsep (by positivity)
      have hinv : Real.exp (-(2 * Real.pi * y * ballDivisorDistSq (L v) z)) /
            (2 * Real.pi * y * ballDivisorDistSq (L v) z) ≤
          (1 / (2 * Real.pi * y * δ)) *
            Real.exp (-(2 * Real.pi * y * ballDivisorDistSq (L v) z)) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_le
      have hprod : Real.exp (-Real.pi * y * sigQuad (L v)) * ballKudlaGreenIntegral (L v) y z ≤
          (1 / (2 * Real.pi * y * δ)) *
            (Real.exp (-Real.pi * y * sigQuad (L v)) *
              Real.exp (-(2 * Real.pi * y * ballDivisorDistSq (L v) z))) := by
        calc _ ≤ Real.exp (-Real.pi * y * sigQuad (L v)) *
              ((1 / (2 * Real.pi * y * δ)) *
                Real.exp (-(2 * Real.pi * y * ballDivisorDistSq (L v) z))) :=
              mul_le_mul_of_nonneg_left (le_trans hup hinv) (Real.exp_pos _).le
          _ = _ := by ring
      have hnorm_eq : ‖ballThetaTerm τ z (L v)‖ =
          Real.exp (-Real.pi * y * sigQuad (L v)) *
            Real.exp (-(2 * Real.pi * y * ballDivisorDistSq (L v) z)) := by
        rw [norm_ballThetaTerm, show τ.im = y by simp [τ],
          ballMajorant_eq_sigQuad_add_two_distSq hz, ← Real.exp_add]
        congr 1
        ring
      rwa [← hnorm_eq] at hprod
    · exact mul_nonneg (by positivity) (norm_nonneg _)

/-- Corollary: for every fixed Hermitian norm `m : ℤ` and separation `δ > 0`, the infinite
norm-`m` lattice special-divisor Green series converges absolutely on `B_d`. -/
theorem summable_lattice_ballKudlaGreen_shell {d r : ℕ} (L : (Fin r → ℤ) → (Fin (d + 1) → ℂ))
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin r → ℤ, c * (∑ j : Fin r, (v j : ℝ) ^ 2) ≤ euclidNormSq (L v))
    (m : ℤ) {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) {z : Fin d → ℂ} (hz : IsInUnitBall z) :
    Summable (fun v : Fin r → ℤ ↦
      if sigQuad (L v) = (m : ℝ) ∧ δ ≤ ballDivisorDistSq (L v) z then
        ballKudlaGreenIntegral (L v) y z
      else 0) := by
  have hbase := (summable_lattice_ballKudlaGreen L hc hcoerc hy hδ hz).mul_left
    (Real.exp (Real.pi * y * (m : ℝ)))
  refine hbase.of_nonneg_of_le (fun v ↦ ?_) (fun v ↦ ?_)
  · split_ifs
    · exact ballKudlaGreenIntegral_nonneg _ _ _
    · exact le_rfl
  · split_ifs with h1 h2
    · rw [h1.1, ← mul_assoc, ← Real.exp_add, show Real.pi * y * (m : ℝ) + -Real.pi * y * (m : ℝ) =
        0 by ring, Real.exp_zero, one_mul]
    · exact absurd h1.2 h2
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
        (ballKudlaGreenIntegral_nonneg _ _ _))
    · simp

end SingularityAndConvergence

/-! ### Section 3: Exact Archimedean Height Evaluation at Interior CM Points on `B_d` -/

section InteriorCMHeights

/-- Archimedean height pairing of a weighted special-divisor Green integral
`ballDivisorGreenIntegral S wt vec y` against an interior CM zero-cycle `(C, degWt, pts)` on
the complex unit ball `B_d`. -/
@[expose]
def ballArchGreenPairing {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin d → ℂ) (S : Finset ι) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ)
    (y : ℝ) : ℝ :=
  archGreenPairing C degWt pts (ballDivisorGreenIntegral S wt vec y)

/-- Defining formula for `ballArchGreenPairing`. -/
theorem ballArchGreenPairing_def {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin d → ℂ) (S : Finset ι) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ)
    (y : ℝ) :
    ballArchGreenPairing C degWt pts S wt vec y =
      archGreenPairing C degWt pts (ballDivisorGreenIntegral S wt vec y) :=
  rfl

/-- Empty CM-cycle evaluation `ballArchGreenPairing ∅ degWt pts S wt vec y = 0`. -/
@[simp]
theorem ballArchGreenPairing_empty {κ ι : Type*} {d : ℕ} (degWt : κ → ℝ)
    (pts : κ → Fin d → ℂ) (S : Finset ι) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ)
    (y : ℝ) :
    ballArchGreenPairing (∅ : Finset κ) degWt pts S wt vec y = 0 := by
  rw [ballArchGreenPairing_def, archGreenPairing_empty]

/-- **Exact Identification with `ArchimedeanGreenPairing.kudlaArchPairingY`**: for positive-norm
special divisor vectors, `ballArchGreenPairing` on `pts : κ → Fin d → ℂ` coincides identically with
`kudlaArchPairingY` on the lifted negative-cone CM points `x ↦ ballLift (pts x)`. -/
theorem ballArchGreenPairing_eq_kudlaArchPairingY {κ ι : Type*} {d : ℕ} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → Fin d → ℂ) (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (hv : ∀ i ∈ S, 0 < hermNormSq (vec i)) (y : ℝ) :
    ballArchGreenPairing C degWt pts S wt vec y =
      kudlaArchPairingY C degWt (fun x ↦ ballLift (pts x)) S wt vec y := by
  rw [ballArchGreenPairing_def, kudlaArchPairingY_eq, archGreenPairing_eq, archGreenPairing_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  rw [ballDivisorGreenIntegral_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [ballKudlaGreenIntegral_eq_expIntegralOne,
    ballDivisorDistSq_eq_norm_mul_param (hv i hi).ne']
  congr 2
  ring

/-- At `y = 1`, `ballArchGreenPairing` coincides identically with
`ArchimedeanGreenPairing.kudlaArchPairing`. -/
theorem ballArchGreenPairing_one_eq_kudlaArchPairing {κ ι : Type*} {d : ℕ} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → Fin d → ℂ) (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (hv : ∀ i ∈ S, 0 < hermNormSq (vec i)) :
    ballArchGreenPairing C degWt pts S wt vec 1 =
      kudlaArchPairing C degWt (fun x ↦ ballLift (pts x)) S wt vec := by
  rw [ballArchGreenPairing_eq_kudlaArchPairingY C degWt pts S wt vec hv 1,
    kudlaArchPairingY_one]

/-- Exact `U(d, 1)`-invariance of `ballArchGreenPairing` under `ballAction`. -/
theorem ballArchGreenPairing_ballAction {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin d → ℂ) (S : Finset ι) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ)
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsSigUnitary d g)
    (hpts : ∀ x ∈ C, IsInUnitBall (pts x)) (y : ℝ) :
    ballArchGreenPairing C degWt (fun x ↦ ballAction g (pts x)) S wt (fun i ↦ g *ᵥ vec i) y =
      ballArchGreenPairing C degWt pts S wt vec y := by
  rw [ballArchGreenPairing_def, ballArchGreenPairing_def, archGreenPairing_eq, archGreenPairing_eq]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [ballDivisorGreenIntegral_ballAction S wt vec hg (hpts x hx)]

/-- **Exact `y`-Derivative Heat Equation for `ballArchGreenPairing`**: differentiating in `y > 0`
yields the exact negative Gaussian theta-pairing over the interior CM cycle `(C, degWt, pts)`. -/
theorem hasDerivAt_ballArchGreenPairing_y {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin d → ℂ) (S : Finset ι) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ)
    {y : ℝ} (hy : 0 < y) (hpts : ∀ x ∈ C, IsInUnitBall (pts x))
    (hdisj : ∀ x ∈ C, ∀ i ∈ S, hermForm (ballLift (pts x)) (vec i) ≠ 0) :
    HasDerivAt (ballArchGreenPairing C degWt pts S wt vec)
      (-(1 / (2 * y)) * ∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
        Real.exp (-(2 * Real.pi * y * ballDivisorDistSq (vec i) (pts x)))) y := by
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
          ballKudlaGreenIntegral (vec i) t (pts x))
        (∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
          (-(Real.exp (-(2 * Real.pi * y * ballDivisorDistSq (vec i) (pts x))) / y))) y := by
    refine HasDerivAt.fun_sum fun x hx ↦ ?_
    refine (HasDerivAt.fun_sum fun i hi ↦ ?_).const_mul (degWt x)
    exact (hasDerivAt_ballKudlaGreenIntegral_y hy (hpts x hx) (hdisj x hx i hi)).const_mul (wt i)
  have hfn : ballArchGreenPairing C degWt pts S wt vec =
      fun t : ℝ ↦ (1 / 2 : ℝ) * ∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
        ballKudlaGreenIntegral (vec i) t (pts x) :=
    funext fun t ↦ by rw [ballArchGreenPairing_def, archGreenPairing_eq]; rfl
  rw [hfn]
  convert hsum.const_mul (1 / 2 : ℝ) using 1
  have hpull :
      ∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
        (-(Real.exp (-(2 * Real.pi * y * ballDivisorDistSq (vec i) (pts x))) / y)) =
      -(1 / y) * ∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
        Real.exp (-(2 * Real.pi * y * ballDivisorDistSq (vec i) (pts x))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hinner :
        ∑ i ∈ S, wt i * (-(Real.exp (-(2 * Real.pi * y * ballDivisorDistSq (vec i) (pts x))) /
          y)) =
        -(1 / y) * ∑ i ∈ S, wt i *
          Real.exp (-(2 * Real.pi * y * ballDivisorDistSq (vec i) (pts x))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hinner]
    ring
  rw [hpull]
  ring

/-- Borcherds Green function on `B_d` assembled from a weakly holomorphic principal-part input
`f : ℤ →₀ ℝ` and a family `(S, wt, vec)` of special divisors via `ballDivisorGreenIntegral`. -/
@[expose]
def ballBorcherdsGreenFn {ι : Type*} {d : ℕ} (f : ℤ →₀ ℝ) (S : ℕ → Finset ι)
    (wt : ℕ → ι → ℝ) (vec : ℕ → ι → Fin (d + 1) → ℂ) (y : ℝ) (z : Fin d → ℂ) : ℝ :=
  borcherdsGreenFn f (fun m w ↦ ballDivisorGreenIntegral (S m) (wt m) (vec m) y w) z

/-- Zero-input evaluation `ballBorcherdsGreenFn 0 S wt vec y z = 0`. -/
@[simp]
theorem ballBorcherdsGreenFn_zero_left {ι : Type*} {d : ℕ} (S : ℕ → Finset ι)
    (wt : ℕ → ι → ℝ) (vec : ℕ → ι → Fin (d + 1) → ℂ) (y : ℝ) (z : Fin d → ℂ) :
    ballBorcherdsGreenFn (0 : ℤ →₀ ℝ) S wt vec y z = 0 := by
  rw [ballBorcherdsGreenFn, borcherdsGreenFn_zero_left]

/-- Exact `U(d, 1)`-invariance of `ballBorcherdsGreenFn` under `ballAction`. -/
theorem ballBorcherdsGreenFn_ballAction {ι : Type*} {d : ℕ} (f : ℤ →₀ ℝ) (S : ℕ → Finset ι)
    (wt : ℕ → ι → ℝ) (vec : ℕ → ι → Fin (d + 1) → ℂ)
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsSigUnitary d g)
    {z : Fin d → ℂ} (hz : IsInUnitBall z) (y : ℝ) :
    ballBorcherdsGreenFn f S wt (fun m i ↦ g *ᵥ vec m i) y (ballAction g z) =
      ballBorcherdsGreenFn f S wt vec y z := by
  rw [ballBorcherdsGreenFn, ballBorcherdsGreenFn, borcherdsGreenFn_eq_ct,
    borcherdsGreenFn_eq_ct, borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := neg_of_mem_polarPart_supp hn
  set m : ℕ := (-n).toNat
  have hm_eq : -n = (m : ℤ) := by omega
  rw [hm_eq, natExt_natCast, natExt_natCast, ballDivisorGreenIntegral_ballAction (S m) (wt m)
    (vec m) hg hz]

/-- **Exact Bridge to `BorcherdsGreenHeight.borcherdsGreenCMAvg` at `y = 1`**: for positive-norm
special divisor families, the CM average of `ballDivisorGreenIntegral ... 1` over interior CM
points `pts : κ → Fin d → ℂ` coincides identically with the CM average of `divisorKudlaGreen` on
`ballLift (pts x)`. -/
theorem ballBorcherdsCMAvg_one_eq_kudla {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin d → ℂ) (f : ℤ →₀ ℝ) (S : ℕ → Finset ι) (wt : ℕ → ι → ℝ)
    (vec : ℕ → ι → Fin (d + 1) → ℂ)
    (hv : ∀ n ∈ (polarPart f).support, ∀ i ∈ S (-n).toNat, 0 < hermNormSq (vec (-n).toNat i)) :
    borcherdsGreenCMAvg C degWt pts f
        (fun m ↦ ballDivisorGreenIntegral (S m) (wt m) (vec m) 1) =
      borcherdsGreenCMAvg C degWt (fun x ↦ ballLift (pts x)) f
        (fun m ↦ divisorKudlaGreen (S m) (wt m) (vec m)) := by
  rw [borcherdsGreenCMAvg_eq_constTerm, borcherdsGreenCMAvg_eq_constTerm,
    borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := neg_of_mem_polarPart_supp hn
  set m : ℕ := (-n).toNat
  have hm_eq : -n = (m : ℤ) := by omega
  rw [hm_eq, natExt_natCast, natExt_natCast]
  congr 1
  rw [cmCycleAvg_eq_div, cmCycleAvg_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ballDivisorGreenIntegral_one_eq_divisorKudlaGreen (S m) (wt m) (vec m) (hv n hn) (pts x)]

/-- Exact formula expressing `borcherdsGreenCMAvg` on `B_d` in terms of `ballArchGreenPairing`:
`borcherdsGreenCMAvg = CT⟨polarPart f, m ↦ (2 / deg(C)) * ballArchGreenPairing ... m y⟩`. -/
theorem ballBorcherdsCMAvg_eq_constTerm_archPairing {κ ι : Type*} {d : ℕ} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → Fin d → ℂ) (f : ℤ →₀ ℝ) (S : ℕ → Finset ι) (wt : ℕ → ι → ℝ)
    (vec : ℕ → ι → Fin (d + 1) → ℂ) (y : ℝ) :
    borcherdsGreenCMAvg C degWt pts f
        (fun m ↦ ballDivisorGreenIntegral (S m) (wt m) (vec m) y) =
      borcherdsConstTerm (polarPart f)
        (natExt fun m ↦ (2 * ballArchGreenPairing C degWt pts (S m) (wt m) (vec m) y) /
          cmCycleDegree C degWt) := by
  rw [borcherdsGreenCMAvg_eq_constTerm, borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := neg_of_mem_polarPart_supp hn
  set m : ℕ := (-n).toNat
  have hm_eq : -n = (m : ℤ) := by omega
  rw [hm_eq, natExt_natCast, natExt_natCast, ballArchGreenPairing_def, archGreenPairing_eq,
    cmCycleAvg_eq_div]
  ring

/-- **Exact Interior CM-Point Archimedean Height Evaluation (Bruinier–Yang / BHKRY Formula on
`B_d`)**: for every nonzero-degree interior CM zero-cycle `(C, degWt, pts)` on `B_d`, weakly
holomorphic input `f : ℤ →₀ ℝ`, constant `c₀`, and positive-norm special-divisor family,
`borcherdsGreenCMHeight` equals
`f(0) c₀ - deriv (siegelProductL f) 0 + borcherdsGreenCMAvg (ballLift ∘ pts) f divisorKudlaGreen`.
-/
theorem ballBorcherdsCMHeight_eq_siegelDeriv_add_ballGreen {κ ι : Type*} {d : ℕ} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → Fin d → ℂ) (hdeg : cmCycleDegree C degWt ≠ 0) (f : ℤ →₀ ℝ)
    (c₀ : ℝ) (S : ℕ → Finset ι) (wt : ℕ → ι → ℝ) (vec : ℕ → ι → Fin (d + 1) → ℂ)
    (hv : ∀ n ∈ (polarPart f).support, ∀ i ∈ S (-n).toNat, 0 < hermNormSq (vec (-n).toNat i)) :
    borcherdsGreenCMHeight C degWt pts f c₀ krInertFiniteDegree
        (fun m ↦ ballDivisorGreenIntegral (S m) (wt m) (vec m) 1) =
      f 0 * c₀ - deriv (siegelProductL f) 0 +
        borcherdsGreenCMAvg C degWt (fun x ↦ ballLift (pts x)) f
          (fun m ↦ divisorKudlaGreen (S m) (wt m) (vec m)) := by
  rw [borcherdsGreenCMHeight_eq_cmCycleAvg C degWt pts hdeg,
    borcherdsCMValue_inert_eq_siegelDeriv_add_green C degWt pts hdeg,
    ballBorcherdsCMAvg_one_eq_kudla C degWt pts f S wt vec hv]

/-- **Uniform Exponential `O(e^{-T₀} / T₀)` CM-Average Decay Bound at Interior CM Points on
`B_d`**: whenever `f` has non-negative polar coefficients and every interior CM point satisfies
`2π * ballDivisorDistSq (vec m i) (pts x) ≥ T₀ > 0`,
`borcherdsGreenCMAvg ≤ CT⟨polarPart f, m ↦ ∑_{i ∈ S m} wt m i⟩ * (exp (-T₀) / T₀)`. -/
theorem ballBorcherdsCMAvg_le_exp_of_sep {κ ι : Type*} {d : ℕ} (C : Finset κ) {degWt : κ → ℝ}
    (pts : κ → Fin d → ℂ) (S : ℕ → Finset ι) {wt : ℕ → ι → ℝ} (vec : ℕ → ι → Fin (d + 1) → ℂ)
    {f : ℤ →₀ ℝ} {T₀ : ℝ} (hdeg : 0 < cmCycleDegree C degWt) (hw : ∀ x ∈ C, 0 ≤ degWt x)
    (hf : ∀ n : ℤ, n < 0 → 0 ≤ f n) (hwt : ∀ m : ℕ, ∀ i ∈ S m, 0 ≤ wt m i) (hT₀ : 0 < T₀)
    (hv : ∀ n ∈ (polarPart f).support, ∀ i ∈ S (-n).toNat, 0 < hermNormSq (vec (-n).toNat i))
    (hge : ∀ n ∈ (polarPart f).support, ∀ x ∈ C, ∀ i ∈ S (-n).toNat,
      T₀ ≤ 2 * Real.pi * ballDivisorDistSq (vec (-n).toNat i) (pts x)) :
    borcherdsGreenCMAvg C degWt pts f
        (fun m ↦ ballDivisorGreenIntegral (S m) (wt m) (vec m) 1) ≤
      borcherdsConstTerm (polarPart f) (natExt fun m ↦ ∑ i ∈ S m, wt m i) *
        (Real.exp (-T₀) / T₀) := by
  rw [ballBorcherdsCMAvg_one_eq_kudla C degWt pts f S wt vec hv]
  refine borcherdsGreenCMAvg_kudla_le_exp C (fun x ↦ ballLift (pts x)) S vec hdeg hw hf hwt hT₀ ?_
  intro n hn x hx i hi
  have h1 := hge n hn x hx i hi
  rw [ballDivisorDistSq_eq_norm_mul_param (hv n hn i hi).ne'] at h1
  linarith

/-- **Hecke Eigen-Scaling of Interior CM Borcherds Green Averages on `B_d`**: whenever the CM
averages of `ballDivisorGreenIntegral ... y` form a `T_p`-eigenfunction with eigenvalue `μ`,
applying `heckePolarOp χ r p` scales `borcherdsGreenCMAvg` by `μ`. -/
theorem ballBorcherdsCMAvg_hecke_eigen {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin d → ℂ) (χ : ℕ →* ℝ) (r : ℕ) {p : ℕ} (hp : p.Prime) (f : ℤ →₀ ℝ)
    (S : ℕ → Finset ι) (wt : ℕ → ι → ℝ) (vec : ℕ → ι → Fin (d + 1) → ℂ) (y μ : ℝ)
    (heig : ∀ m : ℕ, m ≠ 0 →
      heckeSeqOp χ r p (fun k ↦ cmCycleAvg C degWt pts
        (ballDivisorGreenIntegral (S k) (wt k) (vec k) y)) m =
        μ * cmCycleAvg C degWt pts (ballDivisorGreenIntegral (S m) (wt m) (vec m) y)) :
    borcherdsGreenCMAvg C degWt pts (heckePolarOp χ r p f)
        (fun m ↦ ballDivisorGreenIntegral (S m) (wt m) (vec m) y) =
      μ * borcherdsGreenCMAvg C degWt pts f
        (fun m ↦ ballDivisorGreenIntegral (S m) (wt m) (vec m) y) :=
  borcherdsGreenCMAvg_hecke_eigen C degWt pts χ r hp f
    (fun m ↦ ballDivisorGreenIntegral (S m) (wt m) (vec m) y) heig

end InteriorCMHeights

/-! ### Section 4: Closed Concrete Non-Vacuity Witness on `B_2` (`U(2, 1)`) -/

section ConcreteWitnesses

/-- Closed `0`-binder non-vacuity witness on the Picard complex 2-ball `B_2` (`U(2, 1)`):
verifies transverse distance `ballDivisorDistSq (stdPosVec 0) (1/2, 0) = 1 / 3`, exact
Schwinger-to-`specialKudlaGreen` matching and `E₁` sandwich, exact multivariable logarithmic
singularity limit at `(0, 1/2) ∈ Z(stdPosVec 0) ∩ B_2`, and exact interior CM height evaluation
at `f = q^{-6} + 2` matching `6 + (4 log 2 + 5 log 3) + ballKudlaGreenIntegral`. -/
private theorem borcherdsGreenIntegral_witness :
    let z₀ : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), 0]
    let z_sing : Fin 2 → ℂ := ![0, ((1 / 2 : ℝ) : ℂ)]
    let v₀ : Fin 3 → ℂ := stdPosVec (0 : Fin 2)
    let f : ℤ →₀ ℝ := Finsupp.single (-6 : ℤ) (1 : ℝ) + Finsupp.single (0 : ℤ) (2 : ℝ)
    let C : Finset Unit := {()}
    let degWt : Unit → ℝ := fun _ ↦ 1
    let pts : Unit → Fin 2 → ℂ := fun _ ↦ z₀
    let S : ℕ → Finset Unit := fun _ ↦ {()}
    let wt : ℕ → Unit → ℝ := fun _ _ ↦ 1
    let vec : ℕ → Unit → Fin 3 → ℂ := fun _ _ ↦ v₀
    ballDivisorDistSq v₀ z₀ = 1 / 3 ∧
      ballKudlaGreenIntegral v₀ 1 z₀ = specialKudlaGreen v₀ (ballLift z₀) ∧
      0 < ballKudlaGreenIntegral v₀ 1 z₀ ∧
      Real.exp (-(2 * Real.pi / 3)) / (2 * Real.pi / 3 + 1) ≤ ballKudlaGreenIntegral v₀ 1 z₀ ∧
      ballKudlaGreenIntegral v₀ 1 z₀ ≤ Real.exp (-(2 * Real.pi / 3)) / (2 * Real.pi / 3) ∧
      Tendsto (regBallKudlaGreen v₀ 1)
        (𝓝[{z : Fin 2 → ℂ | hermForm (ballLift z) v₀ ≠ 0}] z_sing)
        (𝓝 (kudlaEulerConst - Real.log (2 * Real.pi) + Real.log (3 / 4))) ∧
      borcherdsGreenCMHeight C degWt pts f 3 krInertFiniteDegree
        (fun m ↦ ballDivisorGreenIntegral (S m) (wt m) (vec m) 1) =
        6 + (4 * Real.log 2 + 5 * Real.log 3) + ballKudlaGreenIntegral v₀ 1 z₀ := by
  intro z₀ z_sing v₀ f C degWt pts S wt vec
  have hsq0 : ballSqNorm z₀ = 1 / 4 := by
    rw [ballSqNorm_def, Fin.sum_univ_two]
    simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hz₀ : IsInUnitBall z₀ := by rw [isInUnitBall_iff, hsq0]; norm_num
  have hgap0 : ballBoundaryGap z₀ = 3 / 4 := by rw [ballBoundaryGap_def, hsq0]; norm_num
  have hdist : ballDivisorDistSq v₀ z₀ = 1 / 3 := by
    dsimp only [v₀]
    rw [ballDivisorDistSq_stdPosVec, hgap0]
    simp only [z₀, Matrix.cons_val_zero, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hv0 : 0 < hermNormSq v₀ := by dsimp only [v₀]; rw [hermNormSq_stdPosVec]; norm_num
  have hne0 : hermForm (ballLift z₀) v₀ ≠ 0 := by
    intro h0
    have hz_eq := (ballDivisorDistSq_eq_zero_iff v₀ hz₀).mpr h0
    linarith
  have heq_sk := ballKudlaGreenIntegral_one_eq_specialKudlaGreen hv0 z₀
  have hpos := ballKudlaGreenIntegral_pos one_pos hz₀ hne0
  have hsand := ballKudlaGreenIntegral_sandwich one_pos hz₀ hne0
  rw [hdist, mul_one, show 2 * Real.pi * (1 / 3 : ℝ) = 2 * Real.pi / 3 by ring] at hsand
  have hsq_s : ballSqNorm z_sing = 1 / 4 := by
    rw [ballSqNorm_def, Fin.sum_univ_two]
    simp only [z_sing, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hz_s : IsInUnitBall z_sing := by rw [isInUnitBall_iff, hsq_s]; norm_num
  have hgap_s : ballBoundaryGap z_sing = 3 / 4 := by rw [ballBoundaryGap_def, hsq_s]; norm_num
  have horth_s : hermForm (ballLift z_sing) v₀ = 0 := by
    refine (ballDivisorDistSq_eq_zero_iff v₀ hz_s).mp ?_
    dsimp only [v₀]
    rw [ballDivisorDistSq_stdPosVec]
    simp [z_sing]
  have htend := tendsto_regBallKudlaGreen_divisor (v := v₀) one_pos hz_s horth_s
  rw [mul_one, hgap_s] at htend
  have hdeg : cmCycleDegree C degWt = 1 := by
    rw [cmCycleDegree_eq_sum]; simp [C, degWt]
  have hdeg_ne : cmCycleDegree C degWt ≠ 0 := by rw [hdeg]; norm_num
  have hpol_f : polarPart f = Finsupp.single (-6 : ℤ) (1 : ℝ) := by
    have hpol0 : polarPart (Finsupp.single (0 : ℤ) (2 : ℝ)) = 0 := by
      ext n
      by_cases hn : n < 0
      · obtain ⟨k, hk0, rfl⟩ : ∃ k : ℕ, 0 < k ∧ n = -(k : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
        rw [polarPart_apply_of_neg _ hk0]
        exact Finsupp.single_eq_of_ne (by omega)
      · rw [polarPart_apply_of_nonneg _ (not_lt.mp hn)]; rfl
    change polarPart (Finsupp.single (-((6 : ℕ) : ℤ)) (1 : ℝ) + Finsupp.single (0 : ℤ) (2 : ℝ)) = _
    rw [polarPart_add', polarPart_single_neg' (m := 6) (by omega), hpol0, add_zero]; rfl
  have hf0 : f 0 = 2 := by
    change (Finsupp.single (-6 : ℤ) (1 : ℝ) + Finsupp.single (0 : ℤ) (2 : ℝ)) 0 = 2
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same, zero_add]
  have hderiv : -deriv (siegelProductL f) 0 = 4 * Real.log 2 + 5 * Real.log 3 := by
    rw [neg_deriv_siegelProductL_zero_eq_krInertPairing, hpol_f, borcherdsConstTerm_single]
    change 1 * natExt krInertFiniteDegree ((6 : ℕ) : ℤ) = 4 * Real.log 2 + 5 * Real.log 3
    rw [natExt_natCast, one_mul, krInertFiniteDegree_six]
  have hcm := ballBorcherdsCMHeight_eq_siegelDeriv_add_ballGreen C degWt pts hdeg_ne f 3 S wt vec
    (fun _ _ _ _ ↦ hv0)
  have havg : borcherdsGreenCMAvg C degWt (fun x ↦ ballLift (pts x)) f
      (fun m ↦ divisorKudlaGreen (S m) (wt m) (vec m)) = ballKudlaGreenIntegral v₀ 1 z₀ := by
    rw [borcherdsGreenCMAvg_eq_constTerm, hpol_f, borcherdsConstTerm_single]
    change 1 * natExt (fun m ↦ cmCycleAvg C degWt (fun x ↦ ballLift (pts x))
      (divisorKudlaGreen (S m) (wt m) (vec m))) ((6 : ℕ) : ℤ) = _
    rw [natExt_natCast, one_mul, cmCycleAvg_eq_div, hdeg, div_one]
    simp only [C, degWt, pts, S, wt, vec, Finset.sum_singleton, one_mul,
      divisorKudlaGreen_eq_sum']
    exact heq_sk.symm
  rw [hf0, havg] at hcm
  exact ⟨hdist, heq_sk, hpos, hsand.1, hsand.2, htend, by linarith⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsGreenIntegral
