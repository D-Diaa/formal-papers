/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Compact.TorusUnitary.RationalSpectrum
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Bochner.DiscreteGroup

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Action
import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness

/-!
# Multivariable Mean Ergodic Theorem, Bochner Spectral Measures, and Koopman Actions

This module establishes three core analytic pillars for unitary `ℤ^N`-representations:

1. **Multivariable von Neumann mean ergodic theorem on `ℤ^N`**: box averages
   `PaperLib.UnitaryZNRep.boxAvg` over `[0, n)^N` converge strongly to `invariantProj`, twisted
   box averages converge to `charEigenspaceProj χ`, and sublattice-scaled box averages converge to
   `latticeFixedProj m`.
2. **Bochner spectral measures on `PaperLib.TorusChar N`**: positive definiteness of matrix
   coefficients `a ↦ ⟪v, π a v⟫_ℂ`, existence and uniqueness of the finite Borel spectral measure
   `PaperLib.UnitaryZNRep.bochnerMeasure` via `TauCeti`'s discrete Bochner theorem, the spectral
   $L^2$ isometry for finite linear combinations, and the atom-mass identity
   `(π.bochnerMeasure v).real {χ} = ‖π.charEigenspaceProj χ v‖ ^ 2`.
3. **Koopman unitary `ℤ^N`-representations on `L^2(X, ν)`**: the canonical Koopman action
   `PaperLib.MeasureTheory.koopmanZNRep`, constancy of invariant functions under `ErgodicVAdd`,
   preservation of integrals and closed convex ranges under `latticeFixedProj` and `rationalProj`,
   power closure of bounded rational-spectrum functions, and moment inequalities for
   `rationalProj`.

## Main definitions

* `PaperLib.UnitaryZNRep.nonnegBox` and `PaperLib.UnitaryZNRep.boxAvg`: nonnegative integer cubes
  `[0, n)^N` and box averages over them.
* `PaperLib.UnitaryZNRep.bochnerMeasure`: the unique finite Borel Bochner spectral measure of a
  vector `v` under a unitary `ℤ^N`-representation.
* `PaperLib.MeasureTheory.koopmanZNRep`: canonical unitary Koopman `ℤ^N`-representation on
  `L^2(X, ν)`.

## Main results

* `PaperLib.UnitaryZNRep.tendsto_boxAvg_invariantProj`,
  `PaperLib.UnitaryZNRep.tendsto_boxAvg_twist_charEigenspaceProj`, and
  `PaperLib.UnitaryZNRep.tendsto_boxAvg_latticeFixedProj`: multivariable von Neumann mean ergodic
  theorems.
* `PaperLib.UnitaryZNRep.isPositiveDefiniteSub_matrixCoeff`,
  `PaperLib.UnitaryZNRep.exists_bochnerMeasure`, `PaperLib.UnitaryZNRep.bochnerMeasure_unique`,
  `PaperLib.UnitaryZNRep.inner_eq_integral_bochnerMeasure`, and
  `PaperLib.UnitaryZNRep.norm_sum_smul_sq_eq_integral_bochnerMeasure`: Bochner spectral measures
  and spectral $L^2$ isometry.
* `PaperLib.UnitaryZNRep.bochnerMeasure_singleton_real`,
  `PaperLib.UnitaryZNRep.bochnerMeasure_singleton`,
  `PaperLib.UnitaryZNRep.bochnerMeasure_setOf_isRational_eq_zero_of_mem_orthogonal`, and
  `PaperLib.UnitaryZNRep.ae_not_isRational_bochnerMeasure_of_mem_orthogonal`: atom-mass formula
  and vanishing of rational spectrum on `(π.rationalSubspace)ᗮ`.
* `PaperLib.MeasureTheory.invariantProj_koopmanZNRep_eq_const`,
  `PaperLib.MeasureTheory.integral_rationalProj_koopmanZNRep`,
  `PaperLib.MeasureTheory.ae_mem_rationalProj_koopmanZNRep_of_convex_isClosed`,
  `PaperLib.MeasureTheory.rationalProj_koopmanZNRep_unitInterval`,
  `PaperLib.MeasureTheory.pow_rationalProj_mem_rationalSubspace`,
  `PaperLib.MeasureTheory.integral_pow_rationalProj_mul_eq`, and
  `PaperLib.MeasureTheory.pow_integral_re_le_integral_pow_re_rationalProj`: Koopman representation
  and Markov/moment properties of `P_rat`.

## References

* U. Krengel, *Ergodic Theorems*, Walter de Gruyter, Berlin, 1985, doi:10.1515/9783110844641.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**, Springer,
  New York, 1982, doi:10.1007/978-1-4612-5775-2.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics, Vol. I: Functional Analysis*,
  Academic Press, New York, 1972, doi:10.1016/b978-0-12-585001-8.x5001-6.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, Boca Raton, FL,
  2015, doi:10.1201/b19172.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace

namespace PaperLib

/-! ### Multivariable von Neumann Mean Ergodic Theorem on `ℤ^N` -/

namespace UnitaryZNRep

section BoxAvgBasic

variable {N : ℕ} {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]

/-- The nonnegative integer box `[0, n)^N ⊂ ℤ^N` used for multivariable ergodic averages. -/
def nonnegBox (N n : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun _ : Fin N ↦ Finset.Ico (0 : ℤ) (n : ℤ)

/-- Definitional formula for `UnitaryZNRep.nonnegBox`. -/
theorem nonnegBox_def (N n : ℕ) :
    nonnegBox N n = Fintype.piFinset fun _ : Fin N ↦ Finset.Ico (0 : ℤ) (n : ℤ) := by rfl

@[grind =]
theorem mem_nonnegBox_iff {a : Fin N → ℤ} {n : ℕ} :
    a ∈ nonnegBox N n ↔ ∀ i : Fin N, 0 ≤ a i ∧ a i < (n : ℤ) := by
  simp [nonnegBox_def, Fintype.mem_piFinset, Finset.mem_Ico]

@[simp, grind =]
theorem card_nonnegBox (N n : ℕ) : (nonnegBox N n).card = n ^ N := by
  rw [nonnegBox_def, Fintype.card_piFinset_const, Int.card_Ico, sub_zero, Int.toNat_natCast]

/-- The box average `(n ^ N)⁻¹ • ∑_{a ∈ [0, n)^N} π a v` of a unitary `ℤ^N`-representation `π`
over the nonnegative cube `[0, n)^N`. -/
def boxAvg (π : UnitaryZNRep N H) (n : ℕ) (v : H) : H :=
  ((n : ℂ) ^ N)⁻¹ • ∑ a ∈ nonnegBox N n, π a v

/-- Definitional formula for `UnitaryZNRep.boxAvg`. -/
theorem boxAvg_def (π : UnitaryZNRep N H) (n : ℕ) (v : H) :
    π.boxAvg n v = ((n : ℂ) ^ N)⁻¹ • ∑ a ∈ nonnegBox N n, π a v := by rfl

@[simp, grind =]
theorem boxAvg_zero_vec (π : UnitaryZNRep N H) (n : ℕ) : π.boxAvg n 0 = 0 := by
  simp [boxAvg_def]

@[simp, grind =]
theorem boxAvg_add (π : UnitaryZNRep N H) (n : ℕ) (u v : H) :
    π.boxAvg n (u + v) = π.boxAvg n u + π.boxAvg n v := by
  simp [boxAvg_def, map_add, Finset.sum_add_distrib, smul_add]

@[simp, grind =]
theorem boxAvg_smul (π : UnitaryZNRep N H) (n : ℕ) (c : ℂ) (v : H) :
    π.boxAvg n (c • v) = c • π.boxAvg n v := by
  rw [boxAvg_def, boxAvg_def]
  simp_rw [map_smul]
  rw [← Finset.smul_sum, smul_comm]

/-- Box averages are contractions: `‖π.boxAvg n v‖ ≤ ‖v‖` for all `n` and `v`. -/
theorem norm_boxAvg_le (π : UnitaryZNRep N H) (n : ℕ) (v : H) : ‖π.boxAvg n v‖ ≤ ‖v‖ := by
  rw [boxAvg_def, norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
  rcases eq_or_ne ((n : ℝ) ^ N) 0 with h0 | hne
  · rw [h0, inv_zero, zero_mul]; exact norm_nonneg v
  · calc
      ((n : ℝ) ^ N)⁻¹ * ‖∑ a ∈ nonnegBox N n, π a v‖
          ≤ ((n : ℝ) ^ N)⁻¹ * ∑ a ∈ nonnegBox N n, ‖π a v‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ((n : ℝ) ^ N)⁻¹ * ((n : ℝ) ^ N * ‖v‖) := by
            simp only [π.norm_apply, Finset.sum_const, card_nonnegBox, nsmul_eq_mul, Nat.cast_pow]
      _ = ‖v‖ := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- The box average of a twisted representation `π.twist χ` weights each term `π a v` by
`(χ.eval a : ℂ)`. -/
theorem boxAvg_twist (π : UnitaryZNRep N H) (χ : TorusChar N) (n : ℕ) (v : H) :
    (π.twist χ).boxAvg n v =
      ((n : ℂ) ^ N)⁻¹ • ∑ a ∈ nonnegBox N n, (χ.eval a : ℂ) • π a v := by
  simp [boxAvg_def, twist_apply]

/-- Box averages commute with every representation operator `π b`. -/
theorem apply_boxAvg (π : UnitaryZNRep N H) (b : Fin N → ℤ) (n : ℕ) (v : H) :
    π b (π.boxAvg n v) = π.boxAvg n (π b v) := by
  simp only [boxAvg_def, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (π b * π a) v = (π a * π b) v
  rw [← π.apply_add, ← π.apply_add, add_comm]

end BoxAvgBasic

section MeanErgodic

variable {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coordinatewise partial box average over a subset `s : Finset (Fin N)` of directions. -/
private def subBoxAvg (π : UnitaryZNRep N H) (s : Finset (Fin N)) (n : ℕ) (v : H) : H := by
  classical
  exact ((n : ℂ) ^ s.card)⁻¹ •
    ∑ a ∈ Fintype.piFinset (fun i : Fin N ↦ if i ∈ s then Finset.Ico (0 : ℤ) (n : ℤ) else {0}),
      π a v

/-- The coordinatewise fixed subspace `⋂_{i ∈ s} Fix(π(e_i))`. -/
private def coordFixedSubspace (π : UnitaryZNRep N H) (s : Finset (Fin N)) : Submodule ℂ H :=
  ⨅ i ∈ s, (π.toContinuousLinearMap (Pi.single i 1)).eqLocus 1

private theorem mem_coordFixedSubspace_iff (π : UnitaryZNRep N H) (s : Finset (Fin N)) (v : H) :
    v ∈ coordFixedSubspace π s ↔ ∀ i ∈ s, π (Pi.single i 1) v = v := by
  simp [coordFixedSubspace, LinearMap.mem_eqLocus]

private theorem isClosed_coordFixedSubspace (π : UnitaryZNRep N H) (s : Finset (Fin N)) :
    IsClosed (coordFixedSubspace π s : Set H) := by
  have hset : (coordFixedSubspace π s : Set H) =
      ⋂ i ∈ s, {v : H | π (Pi.single i 1) v = v} := by
    ext v; simp [mem_coordFixedSubspace_iff]
  rw [hset]
  exact isClosed_biInter fun i _ ↦ isClosed_eq (π (Pi.single i 1)).continuous continuous_id

private theorem coordFixedSubspace_univ (π : UnitaryZNRep N H) :
    coordFixedSubspace π Finset.univ = π.invariantSubspace := by
  ext v
  rw [mem_coordFixedSubspace_iff, mem_invariantSubspace_iff]
  refine ⟨fun h a ↦ ?_, fun h i _ ↦ h (Pi.single i 1)⟩
  have hsingle : ∀ (i : Fin N) (k : ℤ), π (Pi.single i k) v = v := fun i k ↦ by
    have h1 : π (Pi.single i (1 : ℤ)) v = v := h i (Finset.mem_univ i)
    have hsmul : (Pi.single i k : Fin N → ℤ) = k • (Pi.single i (1 : ℤ) : Fin N → ℤ) := by
      ext j; simp [Pi.single_apply]
    rw [hsmul, π.apply_zsmul]
    clear hsmul
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
        rw [zpow_add, zpow_one, LinearIsometryEquiv.coe_mul, Function.comp_apply, h1]
        exact ih
    | pred m ih =>
        have hinv : (π (Pi.single i (1 : ℤ)))⁻¹ v = v := by
          have := congrArg (fun x ↦ (π (Pi.single i (1 : ℤ)))⁻¹ x) h1
          simpa using this.symm
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, LinearIsometryEquiv.coe_mul,
          Function.comp_apply, hinv]
        exact ih
  rw [← Finset.univ_sum_single a]
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      rw [Finset.sum_insert hi, π.apply_add, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        ih, hsingle]

private theorem subBoxAvg_empty (π : UnitaryZNRep N H) (n : ℕ) (v : H) :
    subBoxAvg π ∅ n v = v := by
  classical
  simp only [subBoxAvg, Finset.card_empty, pow_zero, inv_one, one_smul, Finset.notMem_empty,
    ↓reduceIte]
  have hpi : Fintype.piFinset (fun _ : Fin N ↦ ({0} : Finset ℤ)) = {0} := by
    ext a; simp [funext_iff]
  rw [hpi, Finset.sum_singleton, π.apply_zero, LinearIsometryEquiv.coe_one, id_eq]

private theorem subBoxAvg_univ (π : UnitaryZNRep N H) (n : ℕ) (v : H) :
    subBoxAvg π Finset.univ n v = π.boxAvg n v := by
  classical
  simp [subBoxAvg, boxAvg_def, nonnegBox_def]

private theorem iterate_toContinuousLinearMap_single (π : UnitaryZNRep N H) (i : Fin N) (k : ℕ)
    (v : H) :
    (π.toContinuousLinearMap (Pi.single i 1))^[k] v = π (Pi.single i (k : ℤ)) v := by
  induction k with
  | zero => simp [Pi.single_zero]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, toContinuousLinearMap_apply]
      change (π (Pi.single i 1) * π (Pi.single i (k : ℤ))) v = _
      rw [← π.apply_add, ← Pi.single_add, show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by
        push_cast; ring]

private theorem norm_birkhoffAverage_le (π : UnitaryZNRep N H) (i : Fin N) (n : ℕ) (v : H) :
    ‖birkhoffAverage ℂ (π.toContinuousLinearMap (Pi.single i 1)) id n v‖ ≤ ‖v‖ := by
  rw [birkhoffAverage, birkhoffSum, norm_smul, norm_inv, Complex.norm_natCast]
  rcases eq_or_ne (n : ℝ) 0 with h0 | hne
  · rw [h0, inv_zero, zero_mul]; exact norm_nonneg v
  · calc
      (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, (π.toContinuousLinearMap (Pi.single i 1))^[k] v‖
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              ‖(π.toContinuousLinearMap (Pi.single i 1))^[k] v‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (n : ℝ)⁻¹ * ((n : ℝ) * ‖v‖) := by
            simp only [iterate_toContinuousLinearMap_single, π.norm_apply, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
      _ = ‖v‖ := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private theorem subBoxAvg_insert (π : UnitaryZNRep N H) {i : Fin N} {s : Finset (Fin N)}
    (hi : i ∉ s) (n : ℕ) (v : H) :
    subBoxAvg π (insert i s) n v =
      birkhoffAverage ℂ (π.toContinuousLinearMap (Pi.single i 1)) id n (subBoxAvg π s n v) := by
  classical
  let T := π.toContinuousLinearMap (Pi.single i 1)
  let B_s : Finset (Fin N → ℤ) :=
    Fintype.piFinset fun j : Fin N ↦ if j ∈ s then Finset.Ico (0 : ℤ) (n : ℤ) else {0}
  let B_is : Finset (Fin N → ℤ) :=
    Fintype.piFinset fun j : Fin N ↦ if j ∈ insert i s then Finset.Ico (0 : ℤ) (n : ℤ) else {0}
  have hsum : ∑ a ∈ B_is, π a v =
      ∑ k ∈ Finset.range n, ∑ a ∈ B_s, π (Pi.single i (k : ℤ) + a) v := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun a _ ↦ ((a i).toNat, Function.update a i 0)) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_product, Finset.mem_range]
      simp only [B_is, B_s, Fintype.mem_piFinset] at ha ⊢
      have hai := ha i
      simp only [Finset.mem_insert_self, ↓reduceIte, Finset.mem_Ico] at hai
      refine ⟨by omega, fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp [hi]
      · have haj := ha j
        simp only [Finset.mem_insert, hj, false_or] at haj
        simpa [Function.update_of_ne hj] using haj
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Prod.mk.injEq] at heq
      simp only [B_is, Fintype.mem_piFinset] at ha₁ ha₂
      have h1 := ha₁ i; have h2 := ha₂ i
      simp only [Finset.mem_insert_self, ↓reduceIte, Finset.mem_Ico] at h1 h2
      funext j
      by_cases hj : j = i
      · subst hj; omega
      · simpa [Function.update_of_ne hj] using congrFun heq.2 j
    · rintro ⟨k, a⟩ hka
      rw [Finset.mem_product, Finset.mem_range] at hka
      simp only [B_s, Fintype.mem_piFinset] at hka
      refine ⟨Pi.single i (k : ℤ) + a, ?_, ?_⟩
      · simp only [B_is, Fintype.mem_piFinset]
        intro j
        by_cases hj : j = i
        · subst hj
          have hai := hka.2 j
          simp only [hi, ↓reduceIte, Finset.mem_singleton] at hai
          simp only [Finset.mem_insert_self, ↓reduceIte, Finset.mem_Ico, Pi.add_apply,
            Pi.single_eq_same, hai, add_zero]
          exact ⟨Int.natCast_nonneg k, Int.ofNat_lt.mpr hka.1⟩
        · have haj := hka.2 j
          simp only [Finset.mem_insert, hj, false_or, Pi.add_apply, Pi.single_eq_of_ne hj,
            zero_add]
          exact haj
      · have hai := hka.2 i
        simp only [hi, ↓reduceIte, Finset.mem_singleton] at hai
        refine Prod.ext (by simp [hai]) ?_
        funext j
        by_cases hj : j = i
        · subst hj; simp [hai]
        · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    · intro a ha
      simp only [B_is, Fintype.mem_piFinset] at ha
      have hai := ha i
      simp only [Finset.mem_insert_self, ↓reduceIte, Finset.mem_Ico] at hai
      have hvec : a = Pi.single i ((a i).toNat : ℤ) + Function.update a i 0 := by
        funext j
        by_cases hj : j = i
        · subst hj; simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self, add_zero]
          omega
        · simp [Pi.single_eq_of_ne hj, Function.update_of_ne hj]
      exact congrArg (fun x ↦ π x v) hvec
  have hRHS : birkhoffAverage ℂ T id n (subBoxAvg π s n v) =
      ((n : ℂ)⁻¹ * ((n : ℂ) ^ s.card)⁻¹) •
        ∑ k ∈ Finset.range n, ∑ a ∈ B_s, π (Pi.single i (k : ℤ) + a) v := by
    rw [birkhoffAverage, birkhoffSum, subBoxAvg, ← smul_smul]
    congr 1
    have hstep :
        ∑ k ∈ Finset.range n, T^[k] (((n : ℂ) ^ s.card)⁻¹ • ∑ a ∈ B_s, π a v) =
          ∑ k ∈ Finset.range n, ((n : ℂ) ^ s.card)⁻¹ •
            ∑ a ∈ B_s, π (Pi.single i (k : ℤ) + a) v := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [T]
      rw [iterate_toContinuousLinearMap_single, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change (π (Pi.single i (k : ℤ)) * π a) v = _
      rw [← π.apply_add]
    simpa only [id_eq, Finset.smul_sum] using hstep
  rw [hRHS, ← hsum]
  simp only [subBoxAvg, Finset.card_insert_of_notMem hi, pow_succ', mul_inv, B_is]

private theorem opNorm_toContinuousLinearMap_le_one (π : UnitaryZNRep N H) (a : Fin N → ℤ) :
    ‖π.toContinuousLinearMap a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [toContinuousLinearMap_apply, π.norm_apply, one_mul]

private theorem apply_mem_coordFixedSubspace (π : UnitaryZNRep N H) (s : Finset (Fin N))
    (a : Fin N → ℤ) {v : H} (hv : v ∈ coordFixedSubspace π s) :
    π a v ∈ coordFixedSubspace π s := by
  rw [mem_coordFixedSubspace_iff] at hv ⊢
  intro j hj
  have hcomm : π (Pi.single j 1) (π a v) = π a (π (Pi.single j 1) v) := by
    change (π (Pi.single j 1) * π a) v = (π a * π (Pi.single j 1)) v
    rw [← π.apply_add, ← π.apply_add, add_comm]
  rw [hcomm, hv j hj]

variable [CompleteSpace H]

private instance instHasOrthogonalProjectionCoordFixedSubspace (π : UnitaryZNRep N H)
    (s : Finset (Fin N)) : (coordFixedSubspace π s).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ H _ _ _ (coordFixedSubspace π s)
    (isClosed_coordFixedSubspace π s).completeSpace_coe

private theorem tendsto_birkhoffAverage_starProjection (π : UnitaryZNRep N H) (i : Fin N) (v : H) :
    Tendsto (fun n ↦ birkhoffAverage ℂ (π.toContinuousLinearMap (Pi.single i 1)) id n v)
      atTop (𝓝 (((π.toContinuousLinearMap (Pi.single i 1)).eqLocus
        (1 : H →L[ℂ] H)).starProjection v)) := by
  have h1 := ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection
    (π.toContinuousLinearMap (Pi.single i 1)) (opNorm_toContinuousLinearMap_le_one π _) v
  simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using h1

private theorem starProjection_coordFixedSubspace_comm (π : UnitaryZNRep N H)
    (s : Finset (Fin N)) (a : Fin N → ℤ) (v : H) :
    π a ((coordFixedSubspace π s).starProjection v) =
      (coordFixedSubspace π s).starProjection (π a v) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (apply_mem_coordFixedSubspace π s a (Submodule.starProjection_apply_mem _ v))
    fun u hu ↦ ?_).symm
  rw [← (π a).map_sub, π.inner_apply_left]
  exact Submodule.starProjection_inner_eq_zero v _ (apply_mem_coordFixedSubspace π s (-a) hu)

private theorem tendsto_subBoxAvg (π : UnitaryZNRep N H) (s : Finset (Fin N)) (v : H) :
    Tendsto (fun n ↦ subBoxAvg π s n v) atTop (𝓝 ((coordFixedSubspace π s).starProjection v)) := by
  induction s using Finset.induction_on with
  | empty =>
      have htop : coordFixedSubspace π ∅ = ⊤ := by simp [coordFixedSubspace]
      have hproj : (coordFixedSubspace π ∅).starProjection v = v :=
        Submodule.starProjection_eq_self_iff.mpr (by rw [htop]; trivial)
      simpa only [subBoxAvg_empty, hproj] using tendsto_const_nhds (x := v)
  | @insert i s hi ih =>
      let T := π.toContinuousLinearMap (Pi.single i 1)
      let K_i : Submodule ℂ H := T.eqLocus (1 : H →L[ℂ] H)
      let P_s := (coordFixedSubspace π s).starProjection
      let P_i := K_i.starProjection
      have hcomm_iter : ∀ k w, P_s (T^[k] w) = T^[k] (P_s w) := fun k w ↦ by
        simp only [T, iterate_toContinuousLinearMap_single]
        exact (starProjection_coordFixedSubspace_comm π s (Pi.single i (k : ℤ)) w).symm
      have hcomm_avg : ∀ n w, P_s (birkhoffAverage ℂ T id n w) =
          birkhoffAverage ℂ T id n (P_s w) := fun n w ↦ by
        simp only [birkhoffAverage, birkhoffSum, map_smul, map_sum, id_eq, hcomm_iter]
      have hcomm_proj : P_s (P_i v) = P_i (P_s v) := by
        have h1 : Tendsto (fun n ↦ P_s (birkhoffAverage ℂ T id n v)) atTop (𝓝 (P_s (P_i v))) :=
          P_s.continuous.continuousAt.tendsto.comp (tendsto_birkhoffAverage_starProjection π i v)
        have h2 : Tendsto (fun n ↦ birkhoffAverage ℂ T id n (P_s v)) atTop (𝓝 (P_i (P_s v))) :=
          tendsto_birkhoffAverage_starProjection π i (P_s v)
        simp_rw [hcomm_avg] at h1
        exact tendsto_nhds_unique h1 h2
      have hproj_eq : P_i (P_s v) = (coordFixedSubspace π (insert i s)).starProjection v := by
        refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun u hu ↦ ?_).symm
        · rw [mem_coordFixedSubspace_iff]
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · have hmem : P_i (P_s v) ∈ K_i := Submodule.starProjection_apply_mem K_i (P_s v)
            change T (P_i (P_s v)) = P_i (P_s v) at hmem
            simpa [T, toContinuousLinearMap_apply] using hmem
          · rw [← hcomm_proj]
            exact (mem_coordFixedSubspace_iff π s _).mp
              (Submodule.starProjection_apply_mem _ (P_i v)) j hjs
        · have hu_i : u ∈ K_i := by
            change T u = u
            simpa [T, toContinuousLinearMap_apply] using
              (mem_coordFixedSubspace_iff π (insert i s) u).mp hu i (Finset.mem_insert_self i s)
          have hu_s : u ∈ coordFixedSubspace π s :=
            (mem_coordFixedSubspace_iff π s u).mpr fun j hj ↦
              (mem_coordFixedSubspace_iff π (insert i s) u).mp hu j (Finset.mem_insert_of_mem hj)
          rw [show v - P_i (P_s v) = (v - P_s v) + (P_s v - P_i (P_s v)) by abel,
            inner_add_left, Submodule.starProjection_inner_eq_zero v u hu_s,
            Submodule.starProjection_inner_eq_zero (P_s v) u hu_i, add_zero]
      rw [← hproj_eq]
      simp_rw [subBoxAvg_insert π hi]
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ih (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
        (tendsto_birkhoffAverage_starProjection π i (P_s v)) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hdiff : birkhoffAverage ℂ T id n (subBoxAvg π s n v) -
          birkhoffAverage ℂ T id n (P_s v) =
          birkhoffAverage ℂ T id n (subBoxAvg π s n v - P_s v) := by
        simp only [birkhoffAverage, birkhoffSum, id_eq, T, iterate_toContinuousLinearMap_single]
        rw [← smul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ (map_sub _ _ _).symm
      calc
        dist (birkhoffAverage ℂ T id n (subBoxAvg π s n v)) (P_i (P_s v))
            ≤ dist (birkhoffAverage ℂ T id n (subBoxAvg π s n v))
                (birkhoffAverage ℂ T id n (P_s v)) +
              dist (birkhoffAverage ℂ T id n (P_s v)) (P_i (P_s v)) := dist_triangle _ _ _
        _ = ‖birkhoffAverage ℂ T id n (subBoxAvg π s n v - P_s v)‖ +
              dist (birkhoffAverage ℂ T id n (P_s v)) (P_i (P_s v)) := by
              rw [dist_eq_norm, hdiff]
        _ ≤ ‖subBoxAvg π s n v - P_s v‖ +
              dist (birkhoffAverage ℂ T id n (P_s v)) (P_i (P_s v)) :=
              add_le_add_left (norm_birkhoffAverage_le π i n _) _
        _ < ε / 2 + ε / 2 :=
              add_lt_add (by simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn))
                (hN₂ n (le_of_max_le_right hn))
        _ = ε := add_halves ε

/-- **Multivariable von Neumann Mean Ergodic Theorem on `ℤ^N`**: for every unitary
`ℤ^N`-representation `π` on a complex Hilbert space `H` and every `v : H`, the box averages
`π.boxAvg n v` over `[0, n)^N` converge in norm to `π.invariantProj v`. -/
theorem tendsto_boxAvg_invariantProj (π : UnitaryZNRep N H) (v : H) :
    Tendsto (fun n : ℕ ↦ π.boxAvg n v) atTop (𝓝 (π.invariantProj v)) := by
  have ht := tendsto_subBoxAvg π Finset.univ v
  have hproj : (coordFixedSubspace π Finset.univ).starProjection v = π.invariantProj v := by
    rw [invariantProj_def]
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [coordFixedSubspace_univ]; exact Submodule.starProjection_apply_mem _ v
    · rw [coordFixedSubspace_univ]; exact Submodule.sub_starProjection_mem_orthogonal v
  simpa only [subBoxAvg_univ, hproj] using ht

/-- **Twisted multivariable von Neumann Mean Ergodic Theorem**: twisting by `χ⁻¹` produces box
averages converging in norm to the character-eigenspace projection `π.charEigenspaceProj χ v`. -/
theorem tendsto_boxAvg_twist_charEigenspaceProj (π : UnitaryZNRep N H) (χ : TorusChar N) (v : H) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℂ) ^ N)⁻¹ • ∑ a ∈ nonnegBox N n, ((χ.eval a : ℂ)⁻¹) • π a v)
      atTop (𝓝 (π.charEigenspaceProj χ v)) := by
  have ht := tendsto_boxAvg_invariantProj (π.twist χ⁻¹) v
  have hproj : (π.twist χ⁻¹).invariantProj v = π.charEigenspaceProj χ v := by
    rw [invariantProj_def, charEigenspaceProj_def]
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [invariantSubspace_def, charEigenspace_twist_inv_one]
      exact Submodule.starProjection_apply_mem _ v
    · rw [invariantSubspace_def, charEigenspace_twist_inv_one]
      exact Submodule.sub_starProjection_mem_orthogonal v
  have hfun : (fun n : ℕ ↦ (π.twist χ⁻¹).boxAvg n v) =
      fun n : ℕ ↦ ((n : ℂ) ^ N)⁻¹ • ∑ a ∈ nonnegBox N n, ((χ.eval a : ℂ)⁻¹) • π a v := by
    funext n; simp [boxAvg_twist, TorusChar.inv_eval, Circle.coe_inv]
  rwa [hfun, hproj] at ht

/-- **Sublattice-scaled multivariable von Neumann Mean Ergodic Theorem**: averaging along the
sublattice `m • ℤ^N` converges in norm to the sublattice fixed projection `π.latticeFixedProj m v`.
-/
theorem tendsto_boxAvg_latticeFixedProj (π : UnitaryZNRep N H) (m : ℕ) (v : H) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℂ) ^ N)⁻¹ • ∑ a ∈ nonnegBox N n, π ((m : ℤ) • a) v)
      atTop (𝓝 (π.latticeFixedProj m v)) := by
  let φ : (Fin N → ℤ) →+ (Fin N → ℤ) :=
    { toFun := fun a ↦ (m : ℤ) • a
      map_zero' := smul_zero _
      map_add' := fun a b ↦ smul_add _ a b }
  have ht := tendsto_boxAvg_invariantProj (π.comap φ) v
  have hsub : (π.comap φ).invariantSubspace = π.latticeFixedSubspace m := by
    ext w; simp [mem_invariantSubspace_iff, mem_latticeFixedSubspace_iff, φ]
  have hproj : (π.comap φ).invariantProj v = π.latticeFixedProj m v := by
    rw [invariantProj_def, latticeFixedProj_def]
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [hsub]; exact Submodule.starProjection_apply_mem _ v
    · rw [hsub]; exact Submodule.sub_starProjection_mem_orthogonal v
  have hfun : (fun n : ℕ ↦ (π.comap φ).boxAvg n v) =
      fun n : ℕ ↦ ((n : ℂ) ^ N)⁻¹ • ∑ a ∈ nonnegBox N n, π ((m : ℤ) • a) v := by
    funext n; simp [boxAvg_def, comap_apply, φ]
  rwa [hfun, hproj] at ht

end MeanErgodic

/-! ### Bochner Spectral Measures on `TorusChar N` -/

section Bochner

variable {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every matrix coefficient `a ↦ ⟪v, π a v⟫_ℂ` of a unitary `ℤ^N`-representation is positive
definite in the additive subtraction form `TauCeti.IsPositiveDefiniteSub`. -/
theorem isPositiveDefiniteSub_matrixCoeff (π : UnitaryZNRep N H) (v : H) :
    TauCeti.IsPositiveDefiniteSub (fun a : Fin N → ℤ ↦ ⟪v, π a v⟫_ℂ) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c a
  have heq : ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * ⟪v, π (a i - a j) v⟫_ℂ =
      ⟪∑ j : Fin n, c j • π (a j) v, ∑ i : Fin n, c i • π (a i) v⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hact : π (-(a j)) (π (a i) v) = π (a i - a j) v := by
      change (π (-(a j)) * π (a i)) v = _
      rw [← π.apply_add, show -(a j) + a i = a i - a j by abel]
    rw [inner_smul_left, inner_smul_right, π.inner_apply_left, hact]
    ring
  rw [heq, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- **Existence of the Bochner spectral measure on `TorusChar N`**: for every vector `v : H`,
there exists a finite Borel measure `η` on `TorusChar N` of total mass `‖v‖ ^ 2` whose
Fourier–Stieltjes transform reproduces `⟪v, π a v⟫_ℂ = ∫ χ, (χ.eval a : ℂ) ∂η`. -/
theorem exists_bochnerMeasure (π : UnitaryZNRep N H) (v : H) :
    ∃ η : Measure (TorusChar N), IsFiniteMeasure η ∧
      η Set.univ = ENNReal.ofReal (‖v‖ ^ 2) ∧
      ∀ a : Fin N → ℤ, ⟪v, π a v⟫_ℂ = ∫ χ : TorusChar N, (χ.eval a : ℂ) ∂η := by
  borelize (PontryaginDual (Multiplicative (Fin N → ℤ)))
  obtain ⟨μ, _, hμ⟩ :=
    (TauCeti.isPositiveDefiniteSub_iff_exists_pontryaginMeasureTransform_eq _).mp
      (π.isPositiveDefiniteSub_matrixCoeff v)
  let e := TorusChar.equivPontryaginDual (N := N)
  let η : Measure (TorusChar N) := μ.toMeasure.map e.symm
  have hfin : IsFiniteMeasure η := Measure.isFiniteMeasure_map μ.toMeasure e.symm
  have hrep : ∀ a : Fin N → ℤ, ⟪v, π a v⟫_ℂ = ∫ χ : TorusChar N, (χ.eval a : ℂ) ∂η := fun a ↦ by
    have hμa := congrFun hμ a
    rw [FiniteMeasure.pontryaginMeasureTransform_apply] at hμa
    rw [← hμa]
    symm
    have hmap : ∫ χ : TorusChar N, (χ.eval a : ℂ) ∂(μ.toMeasure.map (⇑e.symm)) =
        ∫ φ, ((e.symm φ).eval a : ℂ) ∂μ.toMeasure :=
      integral_map (f := fun χ : TorusChar N ↦ (χ.eval a : ℂ))
        e.symm.continuous.aemeasurable (TorusChar.continuous_coe_eval a).aestronglyMeasurable
    rw [show η = μ.toMeasure.map (⇑e.symm) from rfl, hmap]
    refine integral_congr_ae (.of_forall fun φ ↦ ?_)
    have hev : (e.symm φ).eval a = φ (Multiplicative.ofAdd a) :=
      (TorusChar.equivPontryaginDual_apply_apply (e.symm φ) (Multiplicative.ofAdd a)).symm.trans
        (congrArg (fun ψ ↦ ψ (Multiplicative.ofAdd a)) (e.apply_symm_apply φ))
    exact congrArg (fun z : Circle ↦ (z : ℂ)) hev
  have huniv : η Set.univ = ENNReal.ofReal (‖v‖ ^ 2) := by
    have h0 := hrep 0
    simp only [π.apply_zero, LinearIsometryEquiv.coe_one, id_eq, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      TorusChar.eval_zero, Circle.coe_one, integral_const, mul_one, Complex.real_smul] at h0
    have hreal : ‖v‖ ^ 2 = η.real Set.univ := Complex.ofReal_injective h0
    rw [hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top η Set.univ)]
  exact ⟨η, hfin, huniv, hrep⟩

/-- The canonical Bochner spectral measure `η_v` on `TorusChar N` attached to a unitary
`ℤ^N`-representation `π` and vector `v : H`, satisfying
`⟪v, π a v⟫_ℂ = ∫ χ, (χ.eval a : ℂ) ∂(π.bochnerMeasure v)`. -/
def bochnerMeasure (π : UnitaryZNRep N H) (v : H) : Measure (TorusChar N) :=
  (π.exists_bochnerMeasure v).choose

/-- The Bochner spectral measure `π.bochnerMeasure v` is a finite Borel measure. -/
instance instIsFiniteMeasureBochnerMeasure (π : UnitaryZNRep N H) (v : H) :
    IsFiniteMeasure (π.bochnerMeasure v) :=
  (π.exists_bochnerMeasure v).choose_spec.1

/-- Total mass of the Bochner spectral measure: `(π.bochnerMeasure v) Set.univ = ‖v‖ ^ 2`. -/
@[simp]
theorem bochnerMeasure_univ (π : UnitaryZNRep N H) (v : H) :
    π.bochnerMeasure v Set.univ = ENNReal.ofReal (‖v‖ ^ 2) :=
  (π.exists_bochnerMeasure v).choose_spec.2.1

/-- Real total mass of the Bochner spectral measure. -/
@[simp]
theorem bochnerMeasure_real_univ (π : UnitaryZNRep N H) (v : H) :
    (π.bochnerMeasure v).real Set.univ = ‖v‖ ^ 2 := by
  rw [measureReal_def, bochnerMeasure_univ, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- When `‖v‖ = 1`, the Bochner spectral measure `π.bochnerMeasure v` is a probability measure. -/
theorem isProbabilityMeasure_bochnerMeasure (π : UnitaryZNRep N H) {v : H} (hv : ‖v‖ = 1) :
    IsProbabilityMeasure (π.bochnerMeasure v) :=
  ⟨by rw [bochnerMeasure_univ, hv, one_pow, ENNReal.ofReal_one]⟩

/-- **Bochner representation identity**:
`⟪v, π a v⟫_ℂ = ∫ χ, (χ.eval a : ℂ) ∂(π.bochnerMeasure v)`. -/
theorem inner_eq_integral_bochnerMeasure (π : UnitaryZNRep N H) (v : H) (a : Fin N → ℤ) :
    ⟪v, π a v⟫_ℂ = ∫ χ : TorusChar N, (χ.eval a : ℂ) ∂(π.bochnerMeasure v) :=
  (π.exists_bochnerMeasure v).choose_spec.2.2 a

/-- Conjugate Bochner representation identity:
`⟪π a v, v⟫_ℂ = ∫ χ, ((χ.eval a)⁻¹ : ℂ) ∂(π.bochnerMeasure v)`. -/
theorem inner_left_eq_integral_bochnerMeasure (π : UnitaryZNRep N H) (v : H) (a : Fin N → ℤ) :
    ⟪π a v, v⟫_ℂ = ∫ χ : TorusChar N, ((χ.eval a)⁻¹ : ℂ) ∂(π.bochnerMeasure v) := by
  rw [π.inner_apply_left, π.inner_eq_integral_bochnerMeasure v (-a)]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  exact congrArg (fun z : Circle ↦ (z : ℂ)) (TorusChar.eval_neg χ a)

/-- **Uniqueness of the Bochner spectral measure**: any finite Borel measure on `TorusChar N`
whose Fourier–Stieltjes transform equals `a ↦ ⟪v, π a v⟫_ℂ` coincides with `π.bochnerMeasure v`. -/
theorem bochnerMeasure_unique (π : UnitaryZNRep N H) (v : H) (η : Measure (TorusChar N))
    [IsFiniteMeasure η]
    (hη : ∀ a : Fin N → ℤ, ⟪v, π a v⟫_ℂ = ∫ χ : TorusChar N, (χ.eval a : ℂ) ∂η) :
    η = π.bochnerMeasure v := by
  borelize (PontryaginDual (Multiplicative (Fin N → ℤ)))
  let e := TorusChar.equivPontryaginDual (N := N)
  let P : FiniteMeasure (PontryaginDual (Multiplicative (Fin N → ℤ))) :=
    ⟨η.map (⇑e), Measure.isFiniteMeasure_map η (⇑e)⟩
  let Q : FiniteMeasure (PontryaginDual (Multiplicative (Fin N → ℤ))) :=
    ⟨(π.bochnerMeasure v).map (⇑e), Measure.isFiniteMeasure_map (π.bochnerMeasure v) (⇑e)⟩
  have hPQ : P = Q := by
    refine FiniteMeasure.ext_of_forall_pontryaginMeasureTransform_eq fun a ↦ ?_
    rw [FiniteMeasure.pontryaginMeasureTransform_apply,
      FiniteMeasure.pontryaginMeasureTransform_apply]
    have hmap : ∀ (ρ : Measure (TorusChar N)),
        ∫ φ : PontryaginDual (Multiplicative (Fin N → ℤ)),
            (φ (Multiplicative.ofAdd a) : ℂ) ∂(ρ.map (⇑e)) =
          ∫ χ : TorusChar N, (χ.eval a : ℂ) ∂ρ := fun ρ ↦
      (integral_map (μ := ρ)
        (f := fun φ : PontryaginDual (Multiplicative (Fin N → ℤ)) ↦
          (φ (Multiplicative.ofAdd a) : ℂ))
        e.continuous.aemeasurable
        (TauCeti.PontryaginDual.continuous_coe_eval_const _).aestronglyMeasurable).trans
        (integral_congr_ae (.of_forall fun χ ↦
          congrArg (fun z : Circle ↦ (z : ℂ))
            (TorusChar.equivPontryaginDual_apply_apply χ (Multiplicative.ofAdd a))))
    change ∫ φ, (φ (Multiplicative.ofAdd a) : ℂ) ∂(η.map (⇑e)) =
      ∫ φ, (φ (Multiplicative.ofAdd a) : ℂ) ∂((π.bochnerMeasure v).map (⇑e))
    rw [hmap η, hmap (π.bochnerMeasure v), ← hη a, π.inner_eq_integral_bochnerMeasure v a]
  have hmap : η.map (⇑e) = (π.bochnerMeasure v).map (⇑e) := congrArg FiniteMeasure.toMeasure hPQ
  have hmeas_e : Measurable (⇑e) := e.continuous.measurable
  have hmeas_symm : Measurable (⇑e.symm) := e.symm.continuous.measurable
  have hcomp : (⇑e.symm) ∘ (⇑e) = (id : TorusChar N → TorusChar N) :=
    funext fun χ ↦ e.symm_apply_apply χ
  calc
    η = η.map id := Measure.map_id.symm
    _ = (η.map (⇑e)).map (⇑e.symm) := by rw [Measure.map_map hmeas_symm hmeas_e, hcomp]
    _ = ((π.bochnerMeasure v).map (⇑e)).map (⇑e.symm) := congrArg (Measure.map (⇑e.symm)) hmap
    _ = (π.bochnerMeasure v).map id := by rw [Measure.map_map hmeas_symm hmeas_e, hcomp]
    _ = π.bochnerMeasure v := Measure.map_id

/-- **Spectral $L^2$ isometry for finite linear combinations**: for any finite family of vectors
`g : ι → Fin N → ℤ` and complex scalars `c : ι → ℂ`,
`‖∑ i ∈ s, c i • π (g i) v‖ ^ 2 = ∫ χ, ‖∑ i ∈ s, c i * (χ.eval (g i) : ℂ)‖ ^ 2 ∂η_v`. -/
theorem norm_sum_smul_sq_eq_integral_bochnerMeasure {ι : Type*} (π : UnitaryZNRep N H) (v : H)
    (s : Finset ι) (c : ι → ℂ) (g : ι → Fin N → ℤ) :
    ‖∑ i ∈ s, c i • π (g i) v‖ ^ 2 =
      ∫ χ : TorusChar N, ‖∑ i ∈ s, c i * (χ.eval (g i) : ℂ)‖ ^ 2 ∂(π.bochnerMeasure v) := by
  have hint_pair : ∀ i j : ι,
      Integrable (fun χ : TorusChar N ↦
        conj (c j) * c i * (χ.eval (g i - g j) : ℂ)) (π.bochnerMeasure v) := fun i j ↦
    (TorusChar.integrable_coe_eval (g i - g j) (π.bochnerMeasure v)).const_mul _
  have hC : ((‖∑ i ∈ s, c i • π (g i) v‖ ^ 2 : ℝ) : ℂ) =
      ∫ χ : TorusChar N, ((‖∑ i ∈ s, c i * (χ.eval (g i) : ℂ)‖ ^ 2 : ℝ) : ℂ)
        ∂(π.bochnerMeasure v) := by
    calc
      ((‖∑ i ∈ s, c i • π (g i) v‖ ^ 2 : ℝ) : ℂ)
          = ⟪∑ j ∈ s, c j • π (g j) v, ∑ i ∈ s, c i • π (g i) v⟫_ℂ := by
            rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
      _ = ∑ j ∈ s, ∑ i ∈ s, conj (c j) * c i * ⟪v, π (g i - g j) v⟫_ℂ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hact : π (-(g j)) (π (g i) v) = π (g i - g j) v := by
              change (π (-(g j)) * π (g i)) v = _
              rw [← π.apply_add, show -(g j) + g i = g i - g j by abel]
            rw [inner_smul_left, inner_smul_right, π.inner_apply_left, hact]
            ring
      _ = ∑ j ∈ s, ∑ i ∈ s, ∫ χ : TorusChar N,
            conj (c j) * c i * (χ.eval (g i - g j) : ℂ) ∂(π.bochnerMeasure v) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [π.inner_eq_integral_bochnerMeasure v (g i - g j), integral_const_mul]
      _ = ∫ χ : TorusChar N,
            ∑ j ∈ s, ∑ i ∈ s, conj (c j) * c i * (χ.eval (g i - g j) : ℂ)
              ∂(π.bochnerMeasure v) := by
            have hstep : ∀ j ∈ s,
                ∑ i ∈ s, ∫ χ : TorusChar N, conj (c j) * c i * (χ.eval (g i - g j) : ℂ)
                    ∂(π.bochnerMeasure v) =
                  ∫ χ : TorusChar N, ∑ i ∈ s, conj (c j) * c i * (χ.eval (g i - g j) : ℂ)
                    ∂(π.bochnerMeasure v) := fun j _ ↦
              (integral_finsetSum s
                (f := fun i (χ : TorusChar N) ↦ conj (c j) * c i * (χ.eval (g i - g j) : ℂ))
                fun i _ ↦ hint_pair i j).symm
            rw [Finset.sum_congr rfl hstep]
            exact (integral_finsetSum s
              (f := fun j (χ : TorusChar N) ↦
                ∑ i ∈ s, conj (c j) * c i * (χ.eval (g i - g j) : ℂ))
              fun j _ ↦ integrable_finsetSum s fun i _ ↦ hint_pair i j).symm
      _ = ∫ χ : TorusChar N, ((‖∑ i ∈ s, c i * (χ.eval (g i) : ℂ)‖ ^ 2 : ℝ) : ℂ)
            ∂(π.bochnerMeasure v) := by
            refine integral_congr_ae (.of_forall fun χ ↦ ?_)
            dsimp only
            rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
            refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hsub : (χ.eval (g i - g j) : ℂ) =
                (χ.eval (g i) : ℂ) * conj (χ.eval (g j) : ℂ) := by
              rw [TorusChar.eval_sub, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
            rw [hsub, map_mul]
            ring
  have hofReal :
      ∫ χ : TorusChar N, ((‖∑ i ∈ s, c i * (χ.eval (g i) : ℂ)‖ ^ 2 : ℝ) : ℂ)
          ∂(π.bochnerMeasure v) =
        ((∫ χ : TorusChar N, ‖∑ i ∈ s, c i * (χ.eval (g i) : ℂ)‖ ^ 2
          ∂(π.bochnerMeasure v) : ℝ) : ℂ) :=
    integral_ofReal
  exact Complex.ofReal_injective (hC.trans hofReal)

/-- Spectral $L^2$ isometry in `Finset (Fin N → ℤ)` form. -/
theorem norm_sum_smul_sq_eq_integral_bochnerMeasure' (π : UnitaryZNRep N H) (v : H)
    (s : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ) :
    ‖∑ a ∈ s, c a • π a v‖ ^ 2 =
      ∫ χ : TorusChar N, ‖∑ a ∈ s, c a * (χ.eval a : ℂ)‖ ^ 2 ∂(π.bochnerMeasure v) :=
  π.norm_sum_smul_sq_eq_integral_bochnerMeasure v s c id

/-! #### Atom Mass Formula via Multivariable Mean Ergodic Theorem -/

private theorem tendsto_geom_avg_circle [DecidableEq Circle] (z : Circle) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (z : ℂ) ^ k)
      atTop (𝓝 (if z = 1 then (1 : ℂ) else 0)) := by
  by_cases hz : z = 1
  · subst hz
    simp only [↓reduceIte, Circle.coe_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hn)).symm
  · simp only [hz, ↓reduceIte]
    refine squeeze_zero_norm (a := fun n : ℕ ↦ (2 / ‖(z : ℂ) - 1‖) / (n : ℝ)) (fun n ↦ ?_) ?_
    · rw [geom_sum_eq (mt Circle.coe_eq_one.mp hz), norm_mul, norm_inv, Complex.norm_natCast,
        norm_div, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) n)
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      calc
        ‖(z : ℂ) ^ n - 1‖ ≤ ‖(z : ℂ) ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, Circle.norm_coe, one_pow, norm_one]; norm_num
    · exact tendsto_const_div_atTop_nhds_zero_nat _

private theorem prod_geom_avg_eq_box_sum (ψ : TorusChar N) (n : ℕ) :
    ((n : ℂ) ^ N)⁻¹ * ∑ a ∈ nonnegBox N n, (ψ.eval a : ℂ) =
      ∏ i : Fin N, ((n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (ψ i : ℂ) ^ k) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]
  congr 1
  have hprod_sum :
      ∏ i : Fin N, ∑ k ∈ Finset.range n, (ψ i : ℂ) ^ k =
        ∑ b ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.range n),
          ∏ i : Fin N, (ψ i : ℂ) ^ (b i) :=
    Finset.prod_univ_sum (fun _ : Fin N ↦ Finset.range n) (fun i k ↦ (ψ i : ℂ) ^ k)
  rw [hprod_sum]
  refine Finset.sum_bij (fun a _ i ↦ (a i).toNat) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Fintype.mem_piFinset]
    intro i
    have hai := (mem_nonnegBox_iff.mp ha) i
    rw [Finset.mem_range]; omega
  · intro a₁ ha₁ a₂ ha₂ heq
    funext i
    have h1 := (mem_nonnegBox_iff.mp ha₁) i
    have h2 := (mem_nonnegBox_iff.mp ha₂) i
    have hi := congrFun heq i
    omega
  · intro b hb
    rw [Fintype.mem_piFinset] at hb
    refine ⟨fun i ↦ (b i : ℤ), mem_nonnegBox_iff.mpr fun i ↦ ?_, funext fun i ↦ by simp⟩
    have hbi := Finset.mem_range.mp (hb i)
    omega
  · intro a ha
    rw [TorusChar.eval_def]
    change Circle.coeHom (∏ i : Fin N, ψ i ^ a i) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hai := (mem_nonnegBox_iff.mp ha) i
    change ((ψ i ^ a i : Circle) : ℂ) = (ψ i : ℂ) ^ (a i).toNat
    rw [← Circle.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hai.1]

private theorem tendsto_box_sum_eval [DecidableEq (TorusChar N)] (ψ : TorusChar N) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ) ^ N)⁻¹ * ∑ a ∈ nonnegBox N n, (ψ.eval a : ℂ))
      atTop (𝓝 (if ψ = 1 then (1 : ℂ) else 0)) := by
  classical
  simp_rw [prod_geom_avg_eq_box_sum]
  have hprod :
      Tendsto (fun n : ℕ ↦ ∏ i : Fin N, ((n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (ψ i : ℂ) ^ k))
        atTop (𝓝 (∏ i : Fin N, if ψ i = 1 then (1 : ℂ) else 0)) :=
    tendsto_finsetProd Finset.univ fun i _ ↦ tendsto_geom_avg_circle (ψ i)
  have hval : (∏ i : Fin N, if ψ i = 1 then (1 : ℂ) else 0) = if ψ = 1 then 1 else 0 := by
    by_cases hψ : ψ = 1
    · subst hψ; simp
    · simp only [hψ, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, ψ i ≠ 1 := Function.ne_iff.mp hψ
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rwa [hval] at hprod

private theorem norm_box_sum_eval_le_one (ψ : TorusChar N) (n : ℕ) :
    ‖((n : ℂ) ^ N)⁻¹ * ∑ a ∈ nonnegBox N n, (ψ.eval a : ℂ)‖ ≤ 1 := by
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  rcases eq_or_ne ((n : ℝ) ^ N) 0 with h0 | hne
  · rw [h0, inv_zero, zero_mul]; exact zero_le_one
  · calc
      ((n : ℝ) ^ N)⁻¹ * ‖∑ a ∈ nonnegBox N n, (ψ.eval a : ℂ)‖
          ≤ ((n : ℝ) ^ N)⁻¹ * ∑ a ∈ nonnegBox N n, ‖(ψ.eval a : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ((n : ℝ) ^ N)⁻¹ * ((n : ℝ) ^ N) := by
            simp only [Circle.norm_coe, Finset.sum_const, card_nonnegBox, nsmul_eq_mul, mul_one,
              Nat.cast_pow]
      _ = 1 := inv_mul_cancel₀ hne

variable [CompleteSpace H]

/-- **Atom mass formula for the Bochner spectral measure** (real-valued form): for every character
`χ : TorusChar N` and vector `v : H`,
`(π.bochnerMeasure v).real {χ} = ‖π.charEigenspaceProj χ v‖ ^ 2`. -/
theorem bochnerMeasure_singleton_real (π : UnitaryZNRep N H) (v : H) (χ : TorusChar N) :
    (π.bochnerMeasure v).real {χ} = ‖π.charEigenspaceProj χ v‖ ^ 2 := by
  classical
  let F : ℕ → TorusChar N → ℂ := fun n ψ ↦
    ((n : ℂ) ^ N)⁻¹ * ∑ a ∈ nonnegBox N n, ((χ⁻¹ * ψ).eval a : ℂ)
  have hLHS :
      Tendsto (fun n ↦ ∫ ψ : TorusChar N, F n ψ ∂(π.bochnerMeasure v))
        atTop (𝓝 ((‖π.charEigenspaceProj χ v‖ ^ 2 : ℝ) : ℂ)) := by
    have hinner :
        Tendsto (fun n : ℕ ↦ ⟪v, ((n : ℂ) ^ N)⁻¹ •
            ∑ a ∈ nonnegBox N n, ((χ.eval a : ℂ)⁻¹) • π a v⟫_ℂ)
          atTop (𝓝 ⟪v, π.charEigenspaceProj χ v⟫_ℂ) :=
      ((innerSL ℂ v).continuous.tendsto _).comp (π.tendsto_boxAvg_twist_charEigenspaceProj χ v)
    have hproj_inner : ⟪v, π.charEigenspaceProj χ v⟫_ℂ =
        ((‖π.charEigenspaceProj χ v‖ ^ 2 : ℝ) : ℂ) := by
      have horth : ⟪v - π.charEigenspaceProj χ v, π.charEigenspaceProj χ v⟫_ℂ = 0 := by
        rw [charEigenspaceProj_def]
        exact Submodule.starProjection_inner_eq_zero v _
          (Submodule.starProjection_apply_mem (π.charEigenspace χ) v)
      rw [inner_sub_left, sub_eq_zero] at horth
      rw [horth, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    rw [hproj_inner] at hinner
    refine hinner.congr fun n ↦ ?_
    rw [inner_smul_right, inner_sum]
    have hsum_int :
        ∑ a ∈ nonnegBox N n, ⟪v, ((χ.eval a : ℂ)⁻¹) • π a v⟫_ℂ =
          ∫ ψ : TorusChar N, ∑ a ∈ nonnegBox N n, ((χ⁻¹ * ψ).eval a : ℂ)
            ∂(π.bochnerMeasure v) := by
      rw [integral_finsetSum _ fun a _ ↦
        (TorusChar.integrable_coe_eval a (π.bochnerMeasure v)).const_mul ((χ.eval a : ℂ)⁻¹) |>.congr
          (.of_forall fun ψ ↦ by
            simp only [TorusChar.mul_eval, TorusChar.inv_eval, Circle.coe_mul, Circle.coe_inv])]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [inner_smul_right, π.inner_eq_integral_bochnerMeasure v a, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ψ ↦ ?_)
      simp only [TorusChar.mul_eval, TorusChar.inv_eval, Circle.coe_mul, Circle.coe_inv]
    rw [hsum_int, ← integral_const_mul]
  have hRHS :
      Tendsto (fun n ↦ ∫ ψ : TorusChar N, F n ψ ∂(π.bochnerMeasure v))
        atTop (𝓝 (((π.bochnerMeasure v).real {χ} : ℝ) : ℂ)) := by
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ : TorusChar N ↦ (1 : ℝ))
      (F := F) (f := fun ψ : TorusChar N ↦ if ψ = χ then (1 : ℂ) else 0)
      (μ := π.bochnerMeasure v)
      (fun n ↦ (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
        (TorusChar.continuous_coe_eval a).comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun n ↦ .of_forall fun ψ ↦ norm_box_sum_eval_le_one (χ⁻¹ * ψ) n)
      (.of_forall fun ψ ↦ by
        have hEq : (χ⁻¹ * ψ = 1) ↔ ψ = χ := by rw [inv_mul_eq_one, eq_comm]
        simpa only [F, hEq] using tendsto_box_sum_eval (χ⁻¹ * ψ))
    have hind :
        ∫ ψ : TorusChar N, (if ψ = χ then (1 : ℂ) else 0) ∂(π.bochnerMeasure v) =
          (((π.bochnerMeasure v).real {χ} : ℝ) : ℂ) := by
      have hfun : (fun ψ : TorusChar N ↦ if ψ = χ then (1 : ℂ) else 0) =
          Set.indicator ({χ} : Set (TorusChar N)) (fun _ ↦ (1 : ℂ)) := by
        funext ψ; simp [Set.indicator]
      rw [hfun, integral_indicator (measurableSet_singleton χ), setIntegral_const,
        Complex.real_smul, mul_one]
    rwa [hind] at hdom
  exact Complex.ofReal_injective (tendsto_nhds_unique hRHS hLHS)

/-- **Atom mass formula for the Bochner spectral measure** (`ℝ≥0∞`-valued form). -/
theorem bochnerMeasure_singleton (π : UnitaryZNRep N H) (v : H) (χ : TorusChar N) :
    π.bochnerMeasure v {χ} = ENNReal.ofReal (‖π.charEigenspaceProj χ v‖ ^ 2) := by
  rw [← bochnerMeasure_singleton_real, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top (π.bochnerMeasure v) {χ})]

/-- If `v ∈ (π.rationalSubspace)ᗮ`, then `π.bochnerMeasure v` has zero mass at every rational
character `χ`. -/
theorem bochnerMeasure_singleton_eq_zero_of_mem_orthogonal (π : UnitaryZNRep N H) {v : H}
    (hv : v ∈ (π.rationalSubspace)ᗮ) {χ : TorusChar N} (hχ : χ.IsRational) :
    π.bochnerMeasure v {χ} = 0 := by
  rw [bochnerMeasure_singleton, (π.mem_orthogonal_rationalSubspace_iff v).mp hv χ hχ,
    norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]

/-- If `v ∈ (π.rationalSubspace)ᗮ`, then the countable set of rational characters is null for
`π.bochnerMeasure v`. -/
theorem bochnerMeasure_setOf_isRational_eq_zero_of_mem_orthogonal (π : UnitaryZNRep N H) {v : H}
    (hv : v ∈ (π.rationalSubspace)ᗮ) :
    π.bochnerMeasure v {χ : TorusChar N | χ.IsRational} = 0 := by
  have hUnion : {χ : TorusChar N | χ.IsRational} =
      ⋃ χ : {χ : TorusChar N // χ.IsRational}, ({χ.1} : Set (TorusChar N)) := by
    ext χ; simp
  have : Countable {χ : TorusChar N // χ.IsRational} :=
    Set.countable_coe_iff.mpr TorusChar.countable_setOf_isRational
  rw [hUnion]
  exact measure_iUnion_null fun χ ↦ π.bochnerMeasure_singleton_eq_zero_of_mem_orthogonal hv χ.2

/-- If `v ∈ (π.rationalSubspace)ᗮ`, then `π.bochnerMeasure v`-almost every character is irrational.
-/
theorem ae_not_isRational_bochnerMeasure_of_mem_orthogonal (π : UnitaryZNRep N H) {v : H}
    (hv : v ∈ (π.rationalSubspace)ᗮ) :
    ∀ᵐ χ ∂(π.bochnerMeasure v), ¬ χ.IsRational := by
  rw [ae_iff]
  simpa only [not_not] using π.bochnerMeasure_setOf_isRational_eq_zero_of_mem_orthogonal hv

end Bochner

end UnitaryZNRep

/-! ### Koopman Unitary `ℤ^N`-Representation on `L^2(X, ν)` -/

namespace MeasureTheory

section Koopman

variable (N : ℕ) (X : Type*) [MeasurableSpace X] [AddAction (Fin N → ℤ) X]
  [MeasurableConstVAdd (Fin N → ℤ) X] (ν : Measure X) [VAddInvariantMeasure (Fin N → ℤ) X ν]

/-- The Koopman unitary `ℤ^N`-representation on `Lp ℂ 2 ν` associated to a measure-preserving
`ℤ^N`-action on `(X, ν)`, acting by `(koopmanZNRep N X ν a f)(x) = f((-a) +ᵥ x)`. -/
def koopmanZNRep : UnitaryZNRep N (Lp ℂ 2 ν) where
  toMonoidHom :=
    { toFun := fun a ↦
        { toLinearMap :=
            (Lp.compMeasurePreservingₗᵢ (p := 2) ℂ (fun x : X ↦ (-a.toAdd) +ᵥ x)
              (measurePreserving_vadd (-a.toAdd) ν)).toLinearMap
          invFun :=
            Lp.compMeasurePreservingₗᵢ (p := 2) ℂ (fun x : X ↦ a.toAdd +ᵥ x)
              (measurePreserving_vadd a.toAdd ν)
          left_inv := fun f ↦ by
            change Lp.compMeasurePreserving (fun x : X ↦ a.toAdd +ᵥ x)
                (measurePreserving_vadd a.toAdd ν)
                (Lp.compMeasurePreserving (fun x : X ↦ (-a.toAdd) +ᵥ x)
                  (measurePreserving_vadd (-a.toAdd) ν) f) = f
            rw [← Lp.compMeasurePreserving_comp_apply]
            have hcomp : ((fun x : X ↦ (-a.toAdd) +ᵥ x) ∘ (fun x : X ↦ a.toAdd +ᵥ x)) = id :=
              funext fun x ↦ by
                change (-a.toAdd) +ᵥ (a.toAdd +ᵥ x) = x
                rw [vadd_vadd, neg_add_cancel, zero_vadd]
            simpa only [hcomp] using Lp.compMeasurePreserving_id_apply f
          right_inv := fun f ↦ by
            change Lp.compMeasurePreserving (fun x : X ↦ (-a.toAdd) +ᵥ x)
                (measurePreserving_vadd (-a.toAdd) ν)
                (Lp.compMeasurePreserving (fun x : X ↦ a.toAdd +ᵥ x)
                  (measurePreserving_vadd a.toAdd ν) f) = f
            rw [← Lp.compMeasurePreserving_comp_apply]
            have hcomp : ((fun x : X ↦ a.toAdd +ᵥ x) ∘ (fun x : X ↦ (-a.toAdd) +ᵥ x)) = id :=
              funext fun x ↦ by
                change a.toAdd +ᵥ ((-a.toAdd) +ᵥ x) = x
                rw [vadd_vadd, add_neg_cancel, zero_vadd]
            simpa only [hcomp] using Lp.compMeasurePreserving_id_apply f
          norm_map' := fun f ↦ Lp.norm_compMeasurePreserving f _ }
      map_one' := LinearIsometryEquiv.ext fun f ↦ by
        change Lp.compMeasurePreserving
            (fun x : X ↦ (-((1 : Multiplicative (Fin N → ℤ)).toAdd)) +ᵥ x) _ f = f
        have hid : (fun x : X ↦ (-((1 : Multiplicative (Fin N → ℤ)).toAdd)) +ᵥ x) = id :=
          funext fun x ↦ by simp [toAdd_one]
        simpa only [hid] using Lp.compMeasurePreserving_id_apply f
      map_mul' := fun a b ↦ LinearIsometryEquiv.ext fun f ↦ by
        change Lp.compMeasurePreserving (fun x : X ↦ (-(a * b).toAdd) +ᵥ x) _ f =
          Lp.compMeasurePreserving (fun x : X ↦ (-a.toAdd) +ᵥ x) _
            (Lp.compMeasurePreserving (fun x : X ↦ (-b.toAdd) +ᵥ x) _ f)
        rw [← Lp.compMeasurePreserving_comp_apply]
        have hcomp : (fun x : X ↦ (-b.toAdd) +ᵥ x) ∘ (fun x : X ↦ (-a.toAdd) +ᵥ x) =
            fun x : X ↦ (-(a * b).toAdd) +ᵥ x :=
          funext fun x ↦ by simp [vadd_vadd, toAdd_mul, neg_add_rev, add_comm]
        simp_rw [hcomp] }

variable {N X ν}

/-- Almost-everywhere formula for the Koopman representation:
`(koopmanZNRep N X ν a f) x = f ((-a) +ᵥ x)` for `ν`-a.e. `x`. -/
theorem koopmanZNRep_apply_ae (a : Fin N → ℤ) (f : Lp ℂ 2 ν) :
    (koopmanZNRep N X ν a f : X → ℂ) =ᵐ[ν] fun x ↦ f ((-a) +ᵥ x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_vadd (-a) ν)

/-- Pointwise a.e. formula for the `m`-sublattice box average of the Koopman representation. -/
private theorem koopmanZNRep_sublattice_boxAvg_ae (m n : ℕ) (f : Lp ℂ 2 ν) :
    (((n : ℂ) ^ N)⁻¹ • ∑ a ∈ UnitaryZNRep.nonnegBox N n,
        koopmanZNRep N X ν ((m : ℤ) • a) f : Lp ℂ 2 ν) =ᵐ[ν]
      fun x ↦ ((n : ℂ) ^ N)⁻¹ *
        ∑ a ∈ UnitaryZNRep.nonnegBox N n, f ((-(m : ℤ) • a) +ᵥ x) := by
  have hsum : (∑ a ∈ UnitaryZNRep.nonnegBox N n, koopmanZNRep N X ν ((m : ℤ) • a) f : Lp ℂ 2 ν)
      =ᵐ[ν] fun x ↦ ∑ a ∈ UnitaryZNRep.nonnegBox N n, f ((-(m : ℤ) • a) +ᵥ x) := by
    refine (Lp.coeFn_finsetSum (UnitaryZNRep.nonnegBox N n) _).trans ?_
    have hall : ∀ᵐ x ∂ν, ∀ a ∈ UnitaryZNRep.nonnegBox N n,
        (koopmanZNRep N X ν ((m : ℤ) • a) f) x = f ((-(m : ℤ) • a) +ᵥ x) :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun a _ ↦
        (koopmanZNRep_apply_ae (N := N) (X := X) (ν := ν) ((m : ℤ) • a) f).mono fun x hx ↦ by
          simpa only [neg_smul] using hx
    filter_upwards [hall] with x hx
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun a ha ↦ hx a ha
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [hsum] with x hx
  simp only [Pi.smul_apply, smul_eq_mul, hx]

/-- **Closed convex range preservation under `latticeFixedProj`**: if `S ⊆ ℂ` is closed and
`ℝ`-convex and `f x ∈ S` a.e., then `(latticeFixedProj m f) x ∈ S` a.e. -/
theorem ae_mem_latticeFixedProj_koopmanZNRep_of_convex_isClosed {S : Set ℂ} (hconv : Convex ℝ S)
    (hclosed : IsClosed S) (m : ℕ) {f : Lp ℂ 2 ν} (hf : ∀ᵐ x ∂ν, f x ∈ S) :
    ∀ᵐ x ∂ν, (koopmanZNRep N X ν).latticeFixedProj m f x ∈ S := by
  let g : ℕ → Lp ℂ 2 ν := fun n ↦
    ((n : ℂ) ^ N)⁻¹ • ∑ a ∈ UnitaryZNRep.nonnegBox N n, koopmanZNRep N X ν ((m : ℤ) • a) f
  have htend : Tendsto g atTop (𝓝 ((koopmanZNRep N X ν).latticeFixedProj m f)) :=
    (koopmanZNRep N X ν).tendsto_boxAvg_latticeFixedProj m f
  obtain ⟨ns, hns, hae_lim⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  have hmem_g : ∀ n : ℕ, 0 < n → ∀ᵐ x ∂ν, g n x ∈ S := fun n hn ↦ by
    have hall : ∀ᵐ x ∂ν, ∀ a ∈ UnitaryZNRep.nonnegBox N n, f ((-(m : ℤ) • a) +ᵥ x) ∈ S :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun a _ ↦
        (tendsto_vadd_ae ν (-(m : ℤ) • a)).eventually hf
    filter_upwards [koopmanZNRep_sublattice_boxAvg_ae (N := N) (X := X) (ν := ν) m n f, hall]
      with x hgx hfx
    rw [hgx]
    have hcard_pos : (0 : ℝ) < ((n : ℝ) ^ N) := by positivity
    have hrew : ((n : ℂ) ^ N)⁻¹ * ∑ a ∈ UnitaryZNRep.nonnegBox N n, f ((-(m : ℤ) • a) +ᵥ x) =
        ∑ a ∈ UnitaryZNRep.nonnegBox N n, (((n : ℝ) ^ N)⁻¹ : ℝ) • f ((-(m : ℤ) • a) +ᵥ x) := by
      rw [← Finset.smul_sum, Complex.real_smul]; push_cast; rfl
    rw [hrew]
    refine hconv.sum_mem (fun _ _ ↦ by positivity) ?_ fun a ha ↦ hfx a ha
    rw [Finset.sum_const, UnitaryZNRep.card_nonnegBox, nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel₀ hcard_pos.ne']
  have hall_ns : ∀ᵐ x ∂ν, ∀ k : ℕ, 0 < ns k → g (ns k) x ∈ S :=
    ae_all_iff.mpr fun k ↦ by
      by_cases hk : 0 < ns k
      · exact (hmem_g (ns k) hk).mono fun _ hx _ ↦ hx
      · exact .of_forall fun _ hpos ↦ (hk hpos).elim
  filter_upwards [hae_lim, hall_ns] with x hx_lim hx_mem
  exact hclosed.mem_of_tendsto hx_lim <|
    (hns.tendsto_atTop.eventually (eventually_gt_atTop 0)).mono fun k hk ↦ hx_mem k hk

/-- **Closed convex range preservation under `rationalProj`**: if `S ⊆ ℂ` is closed and `ℝ`-convex
and `f x ∈ S` a.e., then `(rationalProj f) x ∈ S` a.e. -/
theorem ae_mem_rationalProj_koopmanZNRep_of_convex_isClosed {S : Set ℂ} (hconv : Convex ℝ S)
    (hclosed : IsClosed S) {f : Lp ℂ 2 ν} (hf : ∀ᵐ x ∂ν, f x ∈ S) :
    ∀ᵐ x ∂ν, (koopmanZNRep N X ν).rationalProj f x ∈ S := by
  have htend := (koopmanZNRep N X ν).tendsto_latticeFixedProj_factorial_rationalProj f
  obtain ⟨ns, _, hae_lim⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂ν, ∀ k : ℕ,
      (koopmanZNRep N X ν).latticeFixedProj (Nat.factorial (ns k + 1)) f x ∈ S :=
    ae_all_iff.mpr fun k ↦
      ae_mem_latticeFixedProj_koopmanZNRep_of_convex_isClosed (N := N) hconv hclosed _ hf
  filter_upwards [hae_lim, hall] with x hx_lim hx_mem
  exact hclosed.mem_of_tendsto hx_lim (.of_forall hx_mem)

/-- **Unit-interval Markov property of `rationalProj`**: if `f : Lp ℂ 2 ν` is real-valued with
`0 ≤ f ≤ 1` a.e., then `rationalProj f` is also real-valued with `0 ≤ rationalProj f ≤ 1` a.e. -/
theorem rationalProj_koopmanZNRep_unitInterval {f : Lp ℂ 2 ν}
    (hf : ∀ᵐ x ∂ν, (f x).im = 0 ∧ 0 ≤ (f x).re ∧ (f x).re ≤ 1) :
    ∀ᵐ x ∂ν, ((koopmanZNRep N X ν).rationalProj f x).im = 0 ∧
      0 ≤ ((koopmanZNRep N X ν).rationalProj f x).re ∧
      ((koopmanZNRep N X ν).rationalProj f x).re ≤ 1 := by
  let S : Set ℂ := {z : ℂ | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1}
  have hconv : Convex ℝ S := by
    rintro z₁ ⟨h1i, h10, h11⟩ z₂ ⟨h2i, h20, h21⟩ a b ha hb hab
    refine ⟨by simp [h1i, h2i], ?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; nlinarith
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; nlinarith
  have hclosed : IsClosed S :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const))
  exact ae_mem_rationalProj_koopmanZNRep_of_convex_isClosed (N := N) hconv hclosed hf

/-- Pointwise `L^∞` contractivity of `rationalProj`: `‖f x‖ ≤ C` a.e. implies
`‖(rationalProj f) x‖ ≤ C` a.e. -/
theorem ae_norm_rationalProj_koopmanZNRep_le {C : ℝ} {f : Lp ℂ 2 ν}
    (hf : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) :
    ∀ᵐ x ∂ν, ‖(koopmanZNRep N X ν).rationalProj f x‖ ≤ C := by
  have hmem : ∀ᵐ x ∂ν, f x ∈ Metric.closedBall (0 : ℂ) C :=
    hf.mono fun _ hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  filter_upwards [ae_mem_rationalProj_koopmanZNRep_of_convex_isClosed (N := N)
    (convex_closedBall (0 : ℂ) C) Metric.isClosed_closedBall hmem] with x hx
  simpa [Metric.mem_closedBall, dist_zero_right] using hx

section FiniteMeasure

variable [IsFiniteMeasure ν]

/-- Constant functions are fixed by every Koopman operator. -/
@[simp]
theorem koopmanZNRep_const (a : Fin N → ℤ) (c : ℂ) :
    koopmanZNRep N X ν a (Lp.const 2 ν c) = Lp.const 2 ν c := by
  ext1
  refine (koopmanZNRep_apply_ae a (Lp.const 2 ν c)).trans ?_
  have hshift : (fun x : X ↦ (Lp.const 2 ν c) ((-a) +ᵥ x)) =ᵐ[ν] Function.const X c :=
    (tendsto_vadd_ae ν (-a)).eventually (Lp.coeFn_const 2 ν c)
  exact hshift.trans (Lp.coeFn_const 2 ν c).symm

/-- Every constant function belongs to the invariant subspace of `koopmanZNRep N X ν`. -/
theorem mem_invariantSubspace_koopmanZNRep_const (c : ℂ) :
    Lp.const 2 ν c ∈ (koopmanZNRep N X ν).invariantSubspace :=
  (UnitaryZNRep.mem_invariantSubspace_iff _ _).mpr fun a ↦ koopmanZNRep_const a c

/-- The `L^2` inner product with the constant function `1` is the integral `∫ x, f x ∂ν`. -/
private theorem inner_const_one_eq_integral (f : Lp ℂ 2 ν) :
    ⟪Lp.const 2 ν (1 : ℂ), f⟫_ℂ = ∫ x, f x ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 ν (1 : ℂ)] with x hx
  rw [hx]; simp

/-- Every orthogonal projection onto a closed subspace containing constants preserves integrals. -/
private theorem integral_starProjection_eq_of_const_mem {K : Submodule ℂ (Lp ℂ 2 ν)}
    [K.HasOrthogonalProjection] (hK : Lp.const 2 ν (1 : ℂ) ∈ K) (f : Lp ℂ 2 ν) :
    ∫ x, K.starProjection f x ∂ν = ∫ x, f x ∂ν := by
  rw [← inner_const_one_eq_integral, ← inner_const_one_eq_integral,
    ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hK]

/-- The invariant projection `invariantProj` of a Koopman action preserves integrals. -/
theorem integral_invariantProj_koopmanZNRep (f : Lp ℂ 2 ν) :
    ∫ x, (koopmanZNRep N X ν).invariantProj f x ∂ν = ∫ x, f x ∂ν := by
  rw [UnitaryZNRep.invariantProj_def]
  exact integral_starProjection_eq_of_const_mem (mem_invariantSubspace_koopmanZNRep_const 1) f

/-- Every sublattice fixed projection `latticeFixedProj m` of a Koopman action preserves integrals.
-/
theorem integral_latticeFixedProj_koopmanZNRep (m : ℕ) (f : Lp ℂ 2 ν) :
    ∫ x, (koopmanZNRep N X ν).latticeFixedProj m f x ∂ν = ∫ x, f x ∂ν := by
  rw [UnitaryZNRep.latticeFixedProj_def]
  exact integral_starProjection_eq_of_const_mem
    ((UnitaryZNRep.mem_latticeFixedSubspace_iff _ _ _).mpr fun a ↦ koopmanZNRep_const _ 1) f

/-- The rational projection `rationalProj` of a Koopman action preserves integrals. -/
theorem integral_rationalProj_koopmanZNRep (f : Lp ℂ 2 ν) :
    ∫ x, (koopmanZNRep N X ν).rationalProj f x ∂ν = ∫ x, f x ∂ν := by
  rw [UnitaryZNRep.rationalProj_def]
  have h1 : Lp.const 2 ν (1 : ℂ) ∈ (koopmanZNRep N X ν).charEigenspace 1 := by
    rw [← UnitaryZNRep.invariantSubspace_def]
    exact mem_invariantSubspace_koopmanZNRep_const 1
  exact integral_starProjection_eq_of_const_mem
    ((koopmanZNRep N X ν).charEigenspace_one_le_rationalSubspace h1) f

/-- **Power closure of `rationalSubspace` for bounded functions**: if `f : Lp ℂ 2 ν` is
essentially bounded (`∀ᵐ x ∂ν, ‖f x‖ ≤ C`), then every natural power `(rationalProj f) ^ k`
belongs to `(koopmanZNRep N X ν).rationalSubspace`. -/
theorem pow_rationalProj_mem_rationalSubspace {C : ℝ} (hC : 0 ≤ C) {f : Lp ℂ 2 ν}
    (hf : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) (k : ℕ)
    (hf_pow : MemLp (fun x ↦ ((koopmanZNRep N X ν).rationalProj f x) ^ k) 2 ν) :
    hf_pow.toLp (fun x ↦ ((koopmanZNRep N X ν).rationalProj f x) ^ k) ∈
      (koopmanZNRep N X ν).rationalSubspace := by
  let π := koopmanZNRep N X ν
  let f_rat : Lp ℂ 2 ν := π.rationalProj f
  let g : ℕ → Lp ℂ 2 ν := fun n ↦ π.latticeFixedProj (Nat.factorial (n + 1)) f
  have hmem_ball : ∀ᵐ x ∂ν, f x ∈ Metric.closedBall (0 : ℂ) C :=
    hf.mono fun _ hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hg_bdd : ∀ n : ℕ, ∀ᵐ x ∂ν, ‖g n x‖ ≤ C := fun n ↦
    (ae_mem_latticeFixedProj_koopmanZNRep_of_convex_isClosed (N := N) (convex_closedBall (0 : ℂ) C)
      Metric.isClosed_closedBall _ hmem_ball).mono fun _ hx ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hfrat_bdd : ∀ᵐ x ∂ν, ‖f_rat x‖ ≤ C := ae_norm_rationalProj_koopmanZNRep_le hf
  have hgp_memLp : ∀ n : ℕ, MemLp (fun x ↦ (g n x) ^ k) 2 ν := fun n ↦
    MemLp.of_bound ((Lp.aestronglyMeasurable (g n)).pow k) (C ^ k)
      ((hg_bdd n).mono fun x hx ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx k)
  let gp : ℕ → Lp ℂ 2 ν := fun n ↦ (hgp_memLp n).toLp (fun x ↦ (g n x) ^ k)
  have hgp_rat : ∀ n : ℕ, gp n ∈ π.rationalSubspace := fun n ↦ by
    refine π.latticeFixedSubspace_le_rationalSubspace (Nat.factorial_pos (n + 1)) ?_
    rw [UnitaryZNRep.mem_latticeFixedSubspace_iff]
    intro a
    have hg_fix : π ((Nat.factorial (n + 1) : ℤ) • a) (g n) = g n :=
      (UnitaryZNRep.mem_latticeFixedSubspace_iff _ _ _).mp (π.latticeFixedProj_mem _ f) a
    ext1
    refine (koopmanZNRep_apply_ae _ (gp n)).trans ?_
    have hcomp_gp : (fun x ↦ (gp n) ((-((Nat.factorial (n + 1) : ℤ) • a)) +ᵥ x)) =ᵐ[ν]
        fun x ↦ (g n ((-((Nat.factorial (n + 1) : ℤ) • a)) +ᵥ x)) ^ k :=
      (tendsto_vadd_ae ν (-((Nat.factorial (n + 1) : ℤ) • a))).eventually (hgp_memLp n).coeFn_toLp
    have hcomp_g : (fun x ↦ g n ((-((Nat.factorial (n + 1) : ℤ) • a)) +ᵥ x)) =ᵐ[ν] g n := by
      have hae := koopmanZNRep_apply_ae ((Nat.factorial (n + 1) : ℤ) • a) (g n)
      rw [hg_fix] at hae; exact hae.symm
    refine hcomp_gp.trans ?_
    filter_upwards [hcomp_g, (hgp_memLp n).coeFn_toLp] with x hxg hgp_x
    rw [hxg, hgp_x]
  have hpow_diff : ∀ z w : ℂ, ‖z‖ ≤ C → ‖w‖ ≤ C →
      ‖z ^ k - w ^ k‖ ≤ ((k : ℝ) * C ^ (k - 1)) * ‖z - w‖ := fun z w hz hw ↦ by
    cases k with
    | zero => simp
    | succ m =>
        rw [← geom_sum₂_mul z w (m + 1), Nat.add_sub_cancel, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc
          ‖∑ j ∈ Finset.range (m + 1), z ^ j * w ^ (m - j)‖
              ≤ ∑ j ∈ Finset.range (m + 1), ‖z ^ j * w ^ (m - j)‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ Finset.range (m + 1), C ^ m := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                rw [norm_mul, norm_pow, norm_pow]
                calc
                  ‖z‖ ^ j * ‖w‖ ^ (m - j) ≤ C ^ j * C ^ (m - j) :=
                    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz j)
                      (pow_le_pow_left₀ (norm_nonneg _) hw (m - j)) (by positivity) (by positivity)
                  _ = C ^ m := by rw [← pow_add, Nat.add_sub_of_le hjm]
          _ = ((m + 1 : ℕ) : ℝ) * C ^ m := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htend_gp : Tendsto gp atTop (𝓝 (hf_pow.toLp (fun x ↦ (f_rat x) ^ k))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let L : ℝ := (k : ℝ) * C ^ (k - 1) + 1
    have hLpos : 0 < L := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp
      (π.tendsto_latticeFixedProj_factorial_rationalProj f) (ε / L) (div_pos hε hLpos)
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖gp n - hf_pow.toLp (fun x ↦ (f_rat x) ^ k)‖ ≤
        ((k : ℝ) * C ^ (k - 1)) * ‖g n - f_rat‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul (c := (k : ℝ) * C ^ (k - 1)) ?_
      filter_upwards [Lp.coeFn_sub (gp n) (hf_pow.toLp _), (hgp_memLp n).coeFn_toLp,
        hf_pow.coeFn_toLp, Lp.coeFn_sub (g n) f_rat, hg_bdd n, hfrat_bdd]
        with x hsub hgp_x hf_x hg_sub hgn_c hfr_c
      have hLHS_x : (gp n - hf_pow.toLp (fun x ↦ (f_rat x) ^ k)) x = (g n x) ^ k - (f_rat x) ^ k :=
        by rw [hsub, Pi.sub_apply, hgp_x, hf_x]
      rw [hLHS_x, hg_sub, Pi.sub_apply]
      exact hpow_diff (g n x) (f_rat x) hgn_c hfr_c
    have hgn : ‖g n - f_rat‖ < ε / L := by simpa [dist_eq_norm] using hM n hn
    calc
      ‖gp n - hf_pow.toLp (fun x ↦ (f_rat x) ^ k)‖
          ≤ ((k : ℝ) * C ^ (k - 1)) * ‖g n - f_rat‖ := hle
      _ ≤ L * ‖g n - f_rat‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (norm_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hgn hLpos
      _ = ε := mul_div_cancel₀ ε hLpos.ne'
  exact π.isClosed_rationalSubspace.mem_of_tendsto htend_gp (.of_forall hgp_rat)

/-- **Self-adjointness moment identity for `rationalProj`**: for a real-valued `f : Lp ℂ 2 ν`
satisfying `0 ≤ f ≤ 1` a.e. and `f_rat = (koopmanZNRep N X ν).rationalProj f`,
`∫ x, (f_rat x).re ^ k * (f x).re ∂ν = ∫ x, (f_rat x).re ^ (k + 1) ∂ν`. -/
theorem integral_pow_rationalProj_mul_eq {f : Lp ℂ 2 ν}
    (hf : ∀ᵐ x ∂ν, (f x).im = 0 ∧ 0 ≤ (f x).re ∧ (f x).re ≤ 1) (k : ℕ) :
    ∫ x, ((koopmanZNRep N X ν).rationalProj f x).re ^ k * (f x).re ∂ν =
      ∫ x, ((koopmanZNRep N X ν).rationalProj f x).re ^ (k + 1) ∂ν := by
  let π := koopmanZNRep N X ν
  let f_rat : Lp ℂ 2 ν := π.rationalProj f
  have hfr : ∀ᵐ x ∂ν, (f_rat x).im = 0 ∧ 0 ≤ (f_rat x).re ∧ (f_rat x).re ≤ 1 :=
    rationalProj_koopmanZNRep_unitInterval hf
  have hf_bdd : ∀ᵐ x ∂ν, ‖f x‖ ≤ 1 := hf.mono fun x ⟨him, h0, h1⟩ ↦ by
    have hre : f x = ((f x).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hre, Complex.norm_real, Real.norm_of_nonneg h0]; exact h1
  have hfr_bdd : ∀ᵐ x ∂ν, ‖f_rat x‖ ≤ 1 := ae_norm_rationalProj_koopmanZNRep_le hf_bdd
  have hpow_memLp : MemLp (fun x ↦ (f_rat x) ^ k) 2 ν :=
    MemLp.of_bound ((Lp.aestronglyMeasurable f_rat).pow k) 1
      (hfr_bdd.mono fun x hx ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx)
  let h : Lp ℂ 2 ν := hpow_memLp.toLp (fun x ↦ (f_rat x) ^ k)
  have hh_mem : h ∈ π.rationalSubspace :=
    pow_rationalProj_mem_rationalSubspace zero_le_one hf_bdd k hpow_memLp
  have hinner : ⟪h, f⟫_ℂ = ⟪h, f_rat⟫_ℂ := by
    rw [show f_rat = π.rationalProj f from rfl, π.inner_rationalProj_right,
      π.rationalProj_eq_self_iff.mpr hh_mem]
  have hre_inner := congrArg RCLike.re hinner
  rw [L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner h f),
    ← integral_re (L2.integrable_inner h f_rat)] at hre_inner
  have hLHS : (fun x ↦ RCLike.re ⟪h x, f x⟫_ℂ) =ᵐ[ν] fun x ↦ (f_rat x).re ^ k * (f x).re := by
    filter_upwards [hpow_memLp.coeFn_toLp, hfr, hf] with x hx ⟨hfr_im, _, _⟩ ⟨hf_im, _, _⟩
    have hfr_eq : f_rat x = ((f_rat x).re : ℂ) := Complex.ext rfl (by simp [hfr_im])
    have hf_eq : f x = ((f x).re : ℂ) := Complex.ext rfl (by simp [hf_im])
    rw [hx, hfr_eq, hf_eq, RCLike.inner_apply, ← Complex.ofReal_pow, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    change (((f x).re * (f_rat x).re ^ k : ℝ) : ℂ).re = _
    simp only [Complex.ofReal_re, mul_comm]
  have hRHS : (fun x ↦ RCLike.re ⟪h x, f_rat x⟫_ℂ) =ᵐ[ν] fun x ↦ (f_rat x).re ^ (k + 1) := by
    filter_upwards [hpow_memLp.coeFn_toLp, hfr] with x hx ⟨hfr_im, _, _⟩
    have hfr_eq : f_rat x = ((f_rat x).re : ℂ) := Complex.ext rfl (by simp [hfr_im])
    rw [hx, hfr_eq, RCLike.inner_apply, ← Complex.ofReal_pow, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    change (((f_rat x).re * (f_rat x).re ^ k : ℝ) : ℂ).re = _
    simp only [Complex.ofReal_re, mul_comm, pow_succ]
  rw [integral_congr_ae hLHS, integral_congr_ae hRHS] at hre_inner
  exact hre_inner

end FiniteMeasure

section ProbabilityMeasure

variable [IsProbabilityMeasure ν]

/-- **Jensen / Hölder lower bound for powers of `rationalProj`**: on a probability space, for
`f : Lp ℂ 2 ν` satisfying `0 ≤ f ≤ 1` a.e.,
`(∫ x, (f x).re ∂ν) ^ m ≤ ∫ x, ((koopmanZNRep N X ν).rationalProj f x).re ^ m ∂ν`. -/
theorem pow_integral_re_le_integral_pow_re_rationalProj {f : Lp ℂ 2 ν}
    (hf : ∀ᵐ x ∂ν, (f x).im = 0 ∧ 0 ≤ (f x).re ∧ (f x).re ≤ 1) (m : ℕ) :
    (∫ x, (f x).re ∂ν) ^ m ≤
      ∫ x, ((koopmanZNRep N X ν).rationalProj f x).re ^ m ∂ν := by
  let f_rat : Lp ℂ 2 ν := (koopmanZNRep N X ν).rationalProj f
  have hfr : ∀ᵐ x ∂ν, (f_rat x).im = 0 ∧ 0 ≤ (f_rat x).re ∧ (f_rat x).re ≤ 1 :=
    rationalProj_koopmanZNRep_unitInterval hf
  have hint_f : Integrable (fun x ↦ f x) ν := (Lp.memLp f).integrable one_le_two
  have hint_fr : Integrable (fun x ↦ f_rat x) ν := (Lp.memLp f_rat).integrable one_le_two
  have hint_eq : ∫ x, (f x).re ∂ν = ∫ x, (f_rat x).re ∂ν := by
    change ∫ x, RCLike.re (f x) ∂ν = ∫ x, RCLike.re (f_rat x) ∂ν
    rw [integral_re hint_f, integral_re hint_fr, integral_rationalProj_koopmanZNRep f]
  have hint_re : Integrable (fun x ↦ (f_rat x).re) ν := hint_fr.re
  have hint_pow : Integrable (fun x ↦ (f_rat x).re ^ m) ν :=
    (integrable_const (1 : ℝ)).mono' ((hint_re.aestronglyMeasurable).pow m)
      (hfr.mono fun x ⟨_, h0, h1⟩ ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg h0 m)]
        exact pow_le_one₀ h0 h1)
  rw [hint_eq]
  exact (convexOn_pow m).map_integral_le (continuous_pow m).continuousOn isClosed_Ici
    (hfr.mono fun _ h ↦ h.2.1) hint_re hint_pow

end ProbabilityMeasure

end Koopman

section ErgodicKoopman

variable {N : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin N → ℤ) X]
  [MeasurableConstVAdd (Fin N → ℤ) X] {ν : Measure X} [IsProbabilityMeasure ν]
  [ErgodicVAdd (Fin N → ℤ) X ν]

/-- **Ergodic constancy of invariant `L^2` functions**: if `ν` is an ergodic `ℤ^N`-invariant
probability measure on `X`, then every `f ∈ (koopmanZNRep N X ν).invariantSubspace` is equal to
the constant function `Lp.const 2 ν (∫ x, f x ∂ν)`. -/
theorem eq_const_of_mem_invariantSubspace_koopmanZNRep
    {f : Lp ℂ 2 ν} (hf : f ∈ (koopmanZNRep N X ν).invariantSubspace) :
    f = Lp.const 2 ν (∫ x, f x ∂ν) := by
  have hinv : ∀ a : Fin N → ℤ, (f : X → ℂ) ∘ (a +ᵥ ·) =ᵐ[ν] (f : X → ℂ) := fun a ↦ by
    have ha := (UnitaryZNRep.mem_invariantSubspace_iff _ _).mp hf (-a)
    have hae := koopmanZNRep_apply_ae (-a) f
    rw [ha, neg_neg] at hae
    exact hae.symm
  obtain ⟨c, hc⟩ : ∃ c : ℂ, (f : X → ℂ) =ᵐ[ν] Function.const X c :=
    exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ by
      have hconst := MeasureTheory.aeconst_of_forall_preimage_vadd_ae_eq (Fin N → ℤ) (μ := ν)
        (s := (f : X → ℂ) ⁻¹' U) ((Lp.aestronglyMeasurable f).aemeasurable.nullMeasurable hU)
        fun a ↦ by rw [← Set.preimage_comp]; exact (hinv a).preimage U
      exact eventuallyEmptyOrUniv_iff.mp hconst
  have hc_eq : ∫ x, f x ∂ν = c := by
    rw [integral_congr_ae hc]
    change ∫ _ : X, c ∂ν = c
    rw [integral_const, probReal_univ, one_smul]
  rw [hc_eq]
  ext1
  exact hc.trans (Lp.coeFn_const 2 ν c).symm

/-- **Ergodic invariant projection**: for an ergodic `ℤ^N`-invariant probability measure `ν`, the
orthogonal projection onto invariant vectors sends every `f : Lp ℂ 2 ν` to the constant function
`Lp.const 2 ν (∫ x, f x ∂ν)`. -/
theorem invariantProj_koopmanZNRep_eq_const (f : Lp ℂ 2 ν) :
    (koopmanZNRep N X ν).invariantProj f = Lp.const 2 ν (∫ x, f x ∂ν) := by
  have hmem : (koopmanZNRep N X ν).invariantProj f ∈ (koopmanZNRep N X ν).invariantSubspace := by
    rw [UnitaryZNRep.invariantProj_def]
    exact Submodule.starProjection_apply_mem _ f
  have hconst := eq_const_of_mem_invariantSubspace_koopmanZNRep hmem
  rwa [integral_invariantProj_koopmanZNRep f] at hconst

end ErgodicKoopman

end MeasureTheory

/-! ### Nontriviality and Separation Witnesses -/

section Witnesses

/-- Exact Bochner spectral measure of the trivial representation `UnitaryZNRep.trivial N ℂ` at
`v : ℂ`: a point mass of weight `‖v‖ ^ 2` at the trivial character `1 : TorusChar N`. -/
theorem bochnerMeasure_trivial (N : ℕ) (v : ℂ) :
    (UnitaryZNRep.trivial N ℂ).bochnerMeasure v =
      ENNReal.ofReal (‖v‖ ^ 2) • Measure.dirac (1 : TorusChar N) := by
  have : IsFiniteMeasure (ENNReal.ofReal (‖v‖ ^ 2) • Measure.dirac (1 : TorusChar N)) :=
    ⟨by simp⟩
  symm
  refine (UnitaryZNRep.trivial N ℂ).bochnerMeasure_unique v _ fun a ↦ ?_
  rw [UnitaryZNRep.trivial_apply, LinearIsometryEquiv.coe_one, id_eq, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, integral_smul_measure,
    integral_dirac' _ _ (TorusChar.continuous_coe_eval a).stronglyMeasurable,
    TorusChar.one_eval, Circle.coe_one, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul,
    mul_one, Complex.ofReal_pow]

/-- Exact Bochner spectral measure of a character twist `(UnitaryZNRep.trivial N ℂ).twist χ` at
`v : ℂ`: a point mass of weight `‖v‖ ^ 2` at `χ`. -/
theorem bochnerMeasure_twist_trivial (N : ℕ) (χ : TorusChar N) (v : ℂ) :
    ((UnitaryZNRep.trivial N ℂ).twist χ).bochnerMeasure v =
      ENNReal.ofReal (‖v‖ ^ 2) • Measure.dirac χ := by
  have : IsFiniteMeasure (ENNReal.ofReal (‖v‖ ^ 2) • Measure.dirac χ) := ⟨by simp⟩
  symm
  refine ((UnitaryZNRep.trivial N ℂ).twist χ).bochnerMeasure_unique v _ fun a ↦ ?_
  rw [UnitaryZNRep.twist_apply, UnitaryZNRep.trivial_apply, LinearIsometryEquiv.coe_one, id_eq,
    inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    integral_smul_measure, integral_dirac' _ _ (TorusChar.continuous_coe_eval a).stronglyMeasurable,
    ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm, Complex.ofReal_pow]

/-- Separation witness for Bochner spectral measures on the nontrivial Hilbert space `ℂ`:
for `N ≥ 1`, `trivial N ℂ` has a probability spectral measure concentrated at `1` (full rational
mass `1`), whereas twisting by a non-rational character `χ` gives a probability spectral measure
concentrated at `χ` with zero mass on all rational characters. -/
theorem exists_bochnerMeasure_rational_vs_irrational (N : ℕ) [NeZero N] :
    ∃ χ : TorusChar N, ¬ χ.IsRational ∧
      (UnitaryZNRep.trivial N ℂ).bochnerMeasure (1 : ℂ) {1} = 1 ∧
      ((UnitaryZNRep.trivial N ℂ).twist χ).bochnerMeasure (1 : ℂ) {χ} = 1 ∧
      ((UnitaryZNRep.trivial N ℂ).twist χ).bochnerMeasure (1 : ℂ)
        {ψ : TorusChar N | ψ.IsRational} = 0 := by
  obtain ⟨χ, hχ⟩ := exists_not_isRational N
  refine ⟨χ, hχ, ?_, ?_, ?_⟩
  · rw [bochnerMeasure_trivial, norm_one, one_pow, ENNReal.ofReal_one, one_smul,
      Measure.dirac_apply' _ (measurableSet_singleton 1)]
    simp
  · rw [bochnerMeasure_twist_trivial, norm_one, one_pow, ENNReal.ofReal_one, one_smul,
      Measure.dirac_apply' _ (measurableSet_singleton χ)]
    simp
  · rw [bochnerMeasure_twist_trivial, norm_one, one_pow, ENNReal.ofReal_one, one_smul,
      Measure.dirac_apply' _ TorusChar.countable_setOf_isRational.measurableSet]
    exact Set.indicator_of_notMem hχ _

end Witnesses

end PaperLib

end
