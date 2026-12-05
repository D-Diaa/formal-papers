/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.OptimalDesign.AOptimal
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import PaperLib.Statistics.OptimalDesign.CaratheodorySupport
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Pukelsheim Matrix Means, Elfving's `c`-Optimality Theorem, and Whittle's Equivalence Theorem

Develops the convex-analytic foundations of optimal experimental design in
`PaperLib.Statistics.ExperimentalDesign`.

## Main definitions

* `pukelsheimPhiP`, `minEigenvalue`, `pukelsheimPhiE`, `IsPhiPOptimal`: Pukelsheim matrix means
  `Φ_p` (`p ∈ ℝ`), `E`-optimality criterion `Φ_{-∞}`, and `Φ_p`-optimal discrete designs.
* `elfvingSet`, `IsCOptimalDesign`: symmetrized convex hull `conv(f(X) ∪ -f(X))` and `c`-optimal
  discrete designs.

## Main results

* `pukelsheimPhiP_mono`, `pukelsheimPhiE_mono`, `pukelsheimPhiP_tendsto_zero`,
  `pukelsheimPhiP_tendsto_atBot`, `pukelsheimPhiP_informationMean_concavity`,
  `pukelsheimPhiE_concavity`, `exists_isPhiPOptimal_support_card_le`: Loewner monotonicity, limits
  (`p → 0`, `p → -∞`), concavity for `p ≤ 1`, and Carathéodory support bounds.
* `gauge_elfvingSet_sq_le_inv_quadForm`, `elfvingTheorem_cOptimalDesign_polarNormBoundary`,
  `exists_isCOptimalDesign_of_compact`, `exists_isCOptimalDesign_support_card_le`: Elfving's
  geometric characterization of `c`-optimal designs and sharp `≤ |ι|` support reduction.
* `generalEquivalence_frechetDirectional_optimal`, `dOptimality_equivalence_of_generalEquivalence`,
  `aOptimality_equivalence_of_generalEquivalence`, `tOptimality_equivalence_of_generalEquivalence`:
  Whittle's directional-derivative general equivalence theorem and `D`-, `A`-, `T`-optimality.

## References

* F. Pukelsheim, *Optimal Design of Experiments*,
  SIAM, Philadelphia, 2006 (orig. 1993), doi:10.1137/1.9780898719109.
* G. Elfving, *Optimum Allocation in Linear Regression Theory*,
  Ann. Math. Statist. 23 (1952), no. 2, 255–262, doi:10.1214/aoms/1177729442.
* P. Whittle, *Some General Points in the Theory of Optimal Experimental Design*,
  J. Roy. Statist. Soc. Ser. B 35 (1973), no. 1, 123–130, doi:10.1111/j.2517-6161.1973.tb00944.x.

## Tags

experimental design, Pukelsheim matrix mean, Elfving theorem, c-optimality, Whittle equivalence
-/

public section
noncomputable section
open Filter ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder
namespace PaperLib.Statistics.ExperimentalDesign
/-! ### 1. Pukelsheim Matrix Means `Φ_p` and `E`-Optimality -/
section PukelsheimPhiP
variable {ι : Type*}
/-- Pukelsheim's matrix mean `Φ_p(M)` on real `ι × ι` matrices: equals `M.det ^ (|ι|⁻¹)` for
`p = 0` and `(|ι|⁻¹ * (M ^ p).trace) ^ p⁻¹` for `p ≠ 0`. -/
def pukelsheimPhiP [Fintype ι] [DecidableEq ι] (p : ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  if p = 0 then M.det ^ ((Fintype.card ι : ℝ)⁻¹)
  else ((Fintype.card ι : ℝ)⁻¹ * (M ^ p).trace) ^ p⁻¹

theorem pukelsheimPhiP_def [Fintype ι] [DecidableEq ι] (p : ℝ) (M : Matrix ι ι ℝ) :
    pukelsheimPhiP p M = if p = 0 then M.det ^ ((Fintype.card ι : ℝ)⁻¹)
      else ((Fintype.card ι : ℝ)⁻¹ * (M ^ p).trace) ^ p⁻¹ := by rfl

theorem pukelsheimPhiP_zero [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    pukelsheimPhiP 0 M = M.det ^ ((Fintype.card ι : ℝ)⁻¹) := by simp [pukelsheimPhiP_def]

theorem pukelsheimPhiP_of_ne_zero [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : p ≠ 0)
    (M : Matrix ι ι ℝ) : pukelsheimPhiP p M = ((Fintype.card ι : ℝ)⁻¹ * (M ^ p).trace) ^ p⁻¹ := by
  simp [pukelsheimPhiP_def, hp]

/-- Minimum Rayleigh quotient (minimum eigenvalue for Hermitian matrices) `minEigenvalue M`. -/
def minEigenvalue [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧ r = v ⬝ᵥ (M *ᵥ v)}

theorem minEigenvalue_def [Fintype ι] (M : Matrix ι ι ℝ) :
    minEigenvalue M = sInf {r : ℝ | ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧ r = v ⬝ᵥ (M *ᵥ v)} := by rfl

/-- Pukelsheim's `E`-optimality criterion `Φ_{-∞}(M) = minEigenvalue M`. -/
def pukelsheimPhiE [Fintype ι] (M : Matrix ι ι ℝ) : ℝ := minEigenvalue M

theorem pukelsheimPhiE_def [Fintype ι] (M : Matrix ι ι ℝ) :
    pukelsheimPhiE M = minEigenvalue M := by rfl

theorem pukelsheimPhiE_apply [Fintype ι] (M : Matrix ι ι ℝ) :
    pukelsheimPhiE M = minEigenvalue M := by rfl

section Helpers
private lemma rayleigh_le_of_unit [Fintype ι] (M : Matrix ι ι ℝ) {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) :
    -(∑ i : ι, ∑ j : ι, |M i j|) ≤ v ⬝ᵥ (M *ᵥ v) := by
  have hvi : ∀ i : ι, |v i| ≤ 1 := fun i ↦ abs_le.mpr <| by
    have hsq : v i ^ 2 ≤ 1 := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j))
      (Finset.mem_univ i)).trans_eq (by simpa [dotProduct, sq] using hv)
    exact ⟨by nlinarith, by nlinarith⟩
  refine neg_le_of_abs_le ?_; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [abs_mul, abs_mul]; simpa using mul_le_mul (hvi i)
    (mul_le_mul_of_nonneg_left (hvi j) (abs_nonneg _)) (by positivity) zero_le_one

private lemma bddBelow_rayleigh [Fintype ι] (M : Matrix ι ι ℝ) :
    BddBelow {r : ℝ | ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧ r = v ⬝ᵥ (M *ᵥ v)} :=
  ⟨-(∑ i : ι, ∑ j : ι, |M i j|), fun _ ⟨_, hv, hr⟩ ↦ hr ▸ rayleigh_le_of_unit M hv⟩

private lemma trace_rpow_eq_sum_eigenvalues [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (p : ℝ) : (M ^ p).trace = ∑ i : ι, (hM.isHermitian.eigenvalues i) ^ p := by
  rw [CFC.rpow_eq_cfc_real hM.posSemidef.nonneg, hM.isHermitian.trace_cfc]; simp

private lemma sum_eigenvalues_rpow_pos [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (p : ℝ) : 0 < ∑ i : ι, (hM.isHermitian.eigenvalues i) ^ p :=
  Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hM.eigenvalues_pos i) p) Finset.univ_nonempty

private lemma trace_rpow_pos [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (p : ℝ) : 0 < (M ^ p).trace :=
  (trace_rpow_eq_sum_eigenvalues hM p).symm ▸ sum_eigenvalues_rpow_pos hM p
end Helpers

section BasicProperties
variable [Fintype ι] [DecidableEq ι]
/-- Eigenvalue representation of `pukelsheimPhiP p M` for positive-definite `M` and `p ≠ 0`. -/
theorem pukelsheimPhiP_eq_eigenvalues {p : ℝ} (hp : p ≠ 0) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    pukelsheimPhiP p M =
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (hM.isHermitian.eigenvalues i) ^ p) ^ p⁻¹ := by
  rw [pukelsheimPhiP_of_ne_zero hp, trace_rpow_eq_sum_eigenvalues hM p]

/-- On a nonempty finite index type, `pukelsheimPhiP p M` is strictly positive for positive-definite
`M` and all `p : ℝ`. -/
theorem pukelsheimPhiP_pos [Nonempty ι] (p : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    0 < pukelsheimPhiP p M := by
  by_cases hp : p = 0
  · subst hp; rw [pukelsheimPhiP_zero]; exact Real.rpow_pos_of_pos hM.det_pos _
  · rw [pukelsheimPhiP_of_ne_zero hp]
    exact Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      (trace_rpow_pos hM p)) _

/-- Positive homogeneity of degree `1`: `Φ_p(c • M) = c * Φ_p(M)` for `c > 0` and `M.PosDef`. -/
theorem pukelsheimPhiP_smul [Nonempty ι] (p : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : pukelsheimPhiP p (c • M) = c * pukelsheimPhiP p M := by
  by_cases hp : p = 0
  · subst hp; rw [pukelsheimPhiP_zero, pukelsheimPhiP_zero, Matrix.det_smul, Real.mul_rpow
      (pow_nonneg hc.le _) hM.det_pos.le, ← Real.rpow_natCast c (Fintype.card ι),
      ← Real.rpow_mul hc.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      Real.rpow_one]
  · rw [pukelsheimPhiP_of_ne_zero hp, pukelsheimPhiP_of_ne_zero hp, hM.smul_rpow hc p,
      Matrix.trace_smul, smul_eq_mul]
    have htr : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * (M ^ p).trace :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (trace_rpow_pos hM p).le
    rw [show (Fintype.card ι : ℝ)⁻¹ * (c ^ p * (M ^ p).trace) =
        c ^ p * ((Fintype.card ι : ℝ)⁻¹ * (M ^ p).trace) by ring,
      Real.mul_rpow (Real.rpow_nonneg hc.le p) htr, ← Real.rpow_mul hc.le,
      mul_inv_cancel₀ hp, Real.rpow_one]

/-- Normalization at the identity matrix: `Φ_p(1) = 1` for `[Nonempty ι]` and all `p : ℝ`. -/
theorem pukelsheimPhiP_one [Nonempty ι] (p : ℝ) : pukelsheimPhiP p (1 : Matrix ι ι ℝ) = 1 := by
  by_cases hp : p = 0
  · subst hp; simp [pukelsheimPhiP_zero]
  · rw [pukelsheimPhiP_of_ne_zero hp, CFC.one_rpow, Matrix.trace_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.one_rpow]

/-- Exact specialization at `p = 1` (`T`-optimality): `Φ_1(M) = |ι|⁻¹ * M.trace` for `M ≥ 0`. -/
theorem pukelsheimPhiP_one_eq_trace {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    pukelsheimPhiP 1 M = (Fintype.card ι : ℝ)⁻¹ * M.trace := by
  rw [pukelsheimPhiP_of_ne_zero one_ne_zero, inv_one, Real.rpow_one, CFC.rpow_one M hM.nonneg]

/-- Exact specialization at `p = -1` (`A`-optimality): `Φ_{-1}(M) = (|ι|⁻¹ * M⁻¹.trace)⁻¹`
for positive-definite `M`. -/
theorem pukelsheimPhiP_neg_one_eq_trace_inv {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    pukelsheimPhiP (-1) M = ((Fintype.card ι : ℝ)⁻¹ * M⁻¹.trace)⁻¹ := by
  rw [pukelsheimPhiP_of_ne_zero (by norm_num), show (-1 : ℝ)⁻¹ = -1 by norm_num,
    Real.rpow_neg_one, hM.rpow_neg 1, CFC.rpow_one M⁻¹ hM.inv.posSemidef.nonneg]
end BasicProperties

section MinEigenvalueAndLoewner
/-- Rayleigh-quotient upper bound for `minEigenvalue`: `minEigenvalue M ≤ v ⬝ᵥ (M *ᵥ v)`
for any unit vector `v` (`v ⬝ᵥ v = 1`). -/
theorem minEigenvalue_le_dotProduct [Fintype ι] (M : Matrix ι ι ℝ) {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) :
    minEigenvalue M ≤ v ⬝ᵥ (M *ᵥ v) := csInf_le (bddBelow_rayleigh M) ⟨v, hv, rfl⟩

/-- On a nonempty finite index type, `minEigenvalue M` equals the last sorted eigenvalue
`hM.eigenvalues₀ ⟨Fintype.card ι - 1, _⟩` for every Hermitian matrix `M`. -/
theorem minEigenvalue_eq_eigenvalues₀_last [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : minEigenvalue M =
      hM.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  set idxMin : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let u : EuclideanSpace ℝ ι := hM.eigenvectorBasis (e idxMin)
  have hu_norm : ‖u‖ = 1 := hM.eigenvectorBasis.norm_eq_one (e idxMin)
  have hdot_norm : ∀ w : EuclideanSpace ℝ ι, w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := fun w ↦ by
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, ← pow_two] using (EuclideanSpace.norm_sq_eq w).symm
  have hinner : ∀ w : EuclideanSpace ℝ ι, ⟪w, M.toEuclideanLin w⟫_ℝ = w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) :=
    fun w ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by rw [hdot_norm, hu_norm, one_pow]
  have hu_eig : u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) = hM.eigenvalues₀ idxMin := by
    rw [← hinner u, show M.toEuclideanLin u = hM.eigenvalues₀ idxMin • u by
        rw [← hM.eigenvalues_apply_equivOfCardEq idxMin]
        exact hM.toEuclideanLin_eigenvectorBasis _,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  refine le_antisymm (hu_eig ▸ minEigenvalue_le_dotProduct M hu_dot)
    (le_csInf ⟨hM.eigenvalues₀ idxMin, ⟨u.ofLp, hu_dot, hu_eig.symm⟩⟩ fun _ ⟨v, hv, hveq⟩ ↦ ?_)
  subst hveq; let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hlow := hM.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin x
  rwa [← hdot_norm x, show x.ofLp = v from rfl, hv, mul_one, hinner x] at hlow

/-- `minEigenvalue M` equals `⨅ i : ι, hM.eigenvalues i` for Hermitian `M` on `[Nonempty ι]`. -/
theorem minEigenvalue_eq_ciInf_eigenvalues [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : minEigenvalue M = ⨅ i : ι, hM.eigenvalues i := by
  rw [minEigenvalue_eq_eigenvalues₀_last hM]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  set idxMin : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  refine le_antisymm (le_ciInf fun i ↦ ?_) ?_
  · rw [← e.apply_symm_apply i, hM.eigenvalues_apply_equivOfCardEq]
    exact hM.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp [idxMin]; omega)
  · rw [← hM.eigenvalues_apply_equivOfCardEq idxMin]
    exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) (e idxMin)

/-- Positivity of `minEigenvalue` (and `pukelsheimPhiE`) on positive-definite matrices. -/
theorem minEigenvalue_pos_of_posDef [Fintype ι] [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    0 < minEigenvalue M := by
  classical
  rw [minEigenvalue_eq_eigenvalues₀_last hM.isHermitian,
    ← hM.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hM.eigenvalues_pos _

/-- Positive homogeneity of `minEigenvalue`: `minEigenvalue (c • M) = c * minEigenvalue M`
for `c > 0`. -/
theorem minEigenvalue_smul [Fintype ι] {M : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c) :
    minEigenvalue (c • M) = c * minEigenvalue M := by
  classical
  rw [minEigenvalue_def, minEigenvalue_def, show {r : ℝ | ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧
      r = v ⬝ᵥ ((c • M) *ᵥ v)} = (fun r ↦ c * r) '' {r : ℝ | ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧
      r = v ⬝ᵥ (M *ᵥ v)} by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨v, hv, hr⟩ ↦ ⟨_, ⟨v, hv, rfl⟩, by
        rw [hr, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]⟩,
      fun ⟨_, ⟨v, hv, hr⟩, hr'⟩ ↦ ⟨v, hv, by
        rw [← hr', hr, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]⟩⟩]
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show {r : ℝ | ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧ r = v ⬝ᵥ (M *ᵥ v)} = ∅ by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨v, hv, _⟩; simp [dotProduct] at hv,
      Set.image_empty, Real.sInf_empty, mul_zero]
  | inr _ => exact (Real.sInf_smul_of_nonneg hc.le _).symm ▸ by simp [smul_eq_mul]

/-- Normalization of `minEigenvalue` at the identity matrix. -/
theorem minEigenvalue_one [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    minEigenvalue (1 : Matrix ι ι ℝ) = 1 := by
  have h1 : (1 : Matrix ι ι ℝ).IsHermitian := Matrix.isHermitian_one
  rw [minEigenvalue_eq_ciInf_eigenvalues h1]
  simp_rw [fun i : ι ↦ by
    have hsq := EuclideanSpace.norm_sq_eq (h1.eigenvectorBasis i)
    rw [h1.eigenvectorBasis.norm_eq_one i, one_pow] at hsq
    have hdot : (h1.eigenvectorBasis i).ofLp ⬝ᵥ (h1.eigenvectorBasis i).ofLp = 1 := by
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, ← pow_two] using hsq.symm
    simpa [Matrix.one_mulVec, RCLike.re_to_real, star_trivial, hdot] using h1.eigenvalues_eq i]
  exact ciInf_const

private lemma eigenvalues₀_le_of_le [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  have hle : ∀ x : EuclideanSpace ℝ ι,
      RCLike.re ⟪A.toEuclideanLin x, x⟫_ℝ ≤ RCLike.re ⟪B.toEuclideanLin x, x⟫_ℝ := fun x ↦ by
    have hsub := (Matrix.le_iff.mp hAB).re_dotProduct_nonneg x.ofLp
    have hinner : ∀ M : Matrix ι ι ℝ,
        RCLike.re ⟪M.toEuclideanLin x, x⟫_ℝ = RCLike.re (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) := fun M ↦ by
      simp only [RCLike.re_to_real, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.inner_eq_star_dotProduct]
    rw [hinner A, hinner B, ← sub_nonneg]; simpa [Matrix.sub_mulVec, dotProduct_sub] using hsub
  simpa only [Matrix.IsHermitian.eigenvalues₀] using (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    hA).eigenvalue_mono (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB)
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := ι)) hle k

/-- Lower spectral bound: `minEigenvalue M ≤ pukelsheimPhiP p M` for all `p : ℝ` and positive
definite `M` on `[Nonempty ι]`. -/
theorem minEigenvalue_le_pukelsheimPhiP [Fintype ι] [DecidableEq ι] [Nonempty ι] (p : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : minEigenvalue M ≤ pukelsheimPhiP p M := by
  set μ := minEigenvalue M; have hμ_pos : 0 < μ := minEigenvalue_pos_of_posDef hM
  have hμ_le : ∀ i : ι, μ ≤ hM.isHermitian.eigenvalues i := fun i ↦ by
    rw [show μ = ⨅ j : ι, hM.isHermitian.eigenvalues j from
      minEigenvalue_eq_ciInf_eigenvalues hM.isHermitian]
    exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hrpow_id : ∀ q : ℝ, q ≠ 0 → (μ ^ q) ^ q⁻¹ = μ := fun q hq ↦ by
    rw [← Real.rpow_mul hμ_pos.le, mul_inv_cancel₀ hq, Real.rpow_one]
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · rw [pukelsheimPhiP_eq_eigenvalues hp.ne hM]
    have havg_le : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (hM.isHermitian.eigenvalues i) ^ p ≤ μ ^ p :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow_of_nonpos hμ_pos
        (hμ_le i) hp.le) (inv_nonneg.mpr hcard.le)).trans_eq (by simp [hcard.ne'])
    exact (hrpow_id p hp.ne).symm.trans_le (Real.rpow_le_rpow_of_nonpos
      (mul_pos (inv_pos.mpr hcard) (sum_eigenvalues_rpow_pos hM p)) havg_le (inv_nonpos.mpr hp.le))
  · rw [pukelsheimPhiP_zero]
    have hdet : μ ^ Fintype.card ι ≤ M.det := by
      rw [show M.det = ∏ i : ι, hM.isHermitian.eigenvalues i by
        simpa using hM.isHermitian.det_eq_prod_eigenvalues, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hμ_pos.le) fun i _ ↦ hμ_le i
    rw [show μ = (μ ^ Fintype.card ι) ^ (Fintype.card ι : ℝ)⁻¹ by
      rw [← Real.rpow_natCast μ (Fintype.card ι), ← Real.rpow_mul hμ_pos.le,
        mul_inv_cancel₀ hcard.ne', Real.rpow_one]]
    exact Real.rpow_le_rpow (pow_nonneg hμ_pos.le _) hdet (inv_nonneg.mpr hcard.le)
  · rw [pukelsheimPhiP_eq_eigenvalues hp.ne' hM]
    have havg_ge : μ ^ p ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (hM.isHermitian.eigenvalues i) ^ p :=
      (by simp [hcard.ne'] : μ ^ p = (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, μ ^ p).trans_le
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          Real.rpow_le_rpow hμ_pos.le (hμ_le i) hp.le) (inv_nonneg.mpr hcard.le))
    exact (hrpow_id p hp.ne').symm.trans_le
      (Real.rpow_le_rpow (Real.rpow_nonneg hμ_pos.le p) havg_ge (inv_nonneg.mpr hp.le))

/-- **Loewner monotonicity of `pukelsheimPhiP`**: for every `p : ℝ` and positive-definite `A ≤ B`,
`Φ_p(A) ≤ Φ_p(B)`. -/
theorem pukelsheimPhiP_mono [Fintype ι] [DecidableEq ι] [Nonempty ι] (p : ℝ) {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAB : A ≤ B) : pukelsheimPhiP p A ≤ pukelsheimPhiP p B := by
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hAB)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have heig := eigenvalues₀_le_of_le hA.isHermitian hB.isHermitian hAB
  have heig_pos : ∀ {M : Matrix ι ι ℝ} (hM : M.PosDef) k, 0 < hM.isHermitian.eigenvalues₀ k :=
    fun hM k ↦ by
      rw [← hM.isHermitian.eigenvalues_apply_equivOfCardEq k]; exact hM.eigenvalues_pos _
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_eq : ∀ {M : Matrix ι ι ℝ} (hM : M.PosDef), ∑ i : ι, (hM.isHermitian.eigenvalues i) ^ p =
      ∑ k : Fin (Fintype.card ι), (hM.isHermitian.eigenvalues₀ k) ^ p := fun hM ↦ by
    rw [← e.sum_comp (fun i ↦ (hM.isHermitian.eigenvalues i) ^ p)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hM.isHermitian.eigenvalues_apply_equivOfCardEq]
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · rw [pukelsheimPhiP_eq_eigenvalues hp.ne hA, pukelsheimPhiP_eq_eigenvalues hp.ne hB,
      hsum_eq hA, hsum_eq hB]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hcard) (Finset.sum_pos (fun k _ ↦
        Real.rpow_pos_of_pos (heig_pos hB k) p) Finset.univ_nonempty))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
        Real.rpow_le_rpow_of_nonpos (heig_pos hA k) (heig k) hp.le) (inv_nonneg.mpr hcard.le))
      (inv_nonpos.mpr hp.le)
  · rw [pukelsheimPhiP_zero, pukelsheimPhiP_zero]
    have hdet_eq : ∀ {M : Matrix ι ι ℝ} (hM : M.PosDef),
        M.det = ∏ k : Fin (Fintype.card ι), hM.isHermitian.eigenvalues₀ k := fun {M} hM ↦ by
      rw [show M.det = ∏ i : ι, hM.isHermitian.eigenvalues i by
        simpa using hM.isHermitian.det_eq_prod_eigenvalues, ← e.prod_comp]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [hM.isHermitian.eigenvalues_apply_equivOfCardEq]
    rw [hdet_eq hA, hdet_eq hB]
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun k _ ↦ (heig_pos hA k).le)
      (Finset.prod_le_prod₀ (fun k _ ↦ (heig_pos hA k).le) fun k _ ↦ heig k)
      (inv_nonneg.mpr hcard.le)
  · rw [pukelsheimPhiP_eq_eigenvalues hp.ne' hA, pukelsheimPhiP_eq_eigenvalues hp.ne' hB,
      hsum_eq hA, hsum_eq hB]
    exact Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hcard.le)
        (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (heig_pos hA k).le p))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
        Real.rpow_le_rpow (heig_pos hA k).le (heig k) hp.le) (inv_nonneg.mpr hcard.le))
      (inv_nonneg.mpr hp.le)

/-- **Loewner monotonicity of `pukelsheimPhiE`**: if `A ≤ B`, then
`pukelsheimPhiE A ≤ pukelsheimPhiE B`. -/
theorem pukelsheimPhiE_mono [Fintype ι] [Nonempty ι] {A B : Matrix ι ι ℝ} (hAB : A ≤ B) :
    pukelsheimPhiE A ≤ pukelsheimPhiE B := by
  classical
  rw [pukelsheimPhiE_apply, pukelsheimPhiE_apply, minEigenvalue_def, minEigenvalue_def]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine le_csInf ⟨_, ⟨Pi.single i₀ 1, by simp [dotProduct, Pi.single_apply], rfl⟩⟩
    fun _ ⟨v, hv, hr⟩ ↦ ?_
  have hdiff : 0 ≤ v ⬝ᵥ ((B - A) *ᵥ v) := by
    simpa [star_trivial] using (Matrix.le_iff.mp hAB).re_dotProduct_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hdiff
  exact hr ▸ (csInf_le (bddBelow_rayleigh A) ⟨v, hv, rfl⟩).trans hdiff
end MinEigenvalueAndLoewner
section Limits
variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
/-- **Limit `p → 0`**: `pukelsheimPhiP p M → pukelsheimPhiP 0 M` as `p → 0` for positive-definite
`M`. -/
theorem pukelsheimPhiP_tendsto_zero {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    Tendsto (fun p : ℝ ↦ pukelsheimPhiP p M) (𝓝 0) (𝓝 (pukelsheimPhiP 0 M)) := by
  set d : ℝ := (Fintype.card ι : ℝ); have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set lam := hM.isHermitian.eigenvalues
  let g : ℝ → ℝ := fun p ↦ d⁻¹ * ∑ i : ι, Real.exp (p * Real.log (lam i))
  have hg0 : g 0 = 1 := by simp [g, d]
  have hg_deriv : HasDerivAt g (d⁻¹ * ∑ i : ι, Real.log (lam i)) 0 := by
    have hterm : ∀ i : ι, HasDerivAt (fun p : ℝ ↦ Real.exp (p * Real.log (lam i)))
        (Real.log (lam i)) 0 := fun i ↦ by
      have hc := (Real.hasDerivAt_exp (0 * Real.log (lam i))).comp (0 : ℝ) (by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.log (lam i)))
      rwa [zero_mul, Real.exp_zero, one_mul] at hc
    simpa [g] using (HasDerivAt.sum fun i _ ↦ hterm i).const_mul d⁻¹
  have hL_deriv : HasDerivAt (fun p ↦ Real.log (g p)) (d⁻¹ * ∑ i : ι, Real.log (lam i)) 0 := by
    simpa [hg0, Function.comp_def] using
      (Real.hasDerivAt_log (show g 0 ≠ 0 by rw [hg0]; exact one_ne_zero)).comp 0 hg_deriv
  have hslope : Tendsto (fun p : ℝ ↦ p⁻¹ * Real.log (g p)) (𝓝[≠] 0)
      (𝓝 (d⁻¹ * ∑ i : ι, Real.log (lam i))) :=
    hasDerivAt_iff_tendsto_slope.mp hL_deriv |>.congr' (Eventually.of_forall fun p ↦ by
      simp [slope_def_field, hg0, div_eq_inv_mul])
  have hdet_log : ∑ i : ι, Real.log (lam i) = Real.log M.det := by
    rw [show M.det = ∏ i : ι, lam i by simpa using hM.isHermitian.det_eq_prod_eigenvalues,
      Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne']
  have hexp : Tendsto (fun p : ℝ ↦ Real.exp (p⁻¹ * Real.log (g p))) (𝓝[≠] 0)
      (𝓝 (pukelsheimPhiP 0 M)) :=
    (show Real.exp (d⁻¹ * ∑ i : ι, Real.log (lam i)) = pukelsheimPhiP 0 M by
      rw [hdet_log, pukelsheimPhiP_zero, Real.rpow_def_of_pos hM.det_pos, mul_comm]) ▸
      (Real.continuous_exp.tendsto _).comp hslope
  have hcongr : ∀ᶠ p in 𝓝[≠] (0 : ℝ), Real.exp (p⁻¹ * Real.log (g p)) = pukelsheimPhiP p M := by
    filter_upwards [self_mem_nhdsWithin] with p (hp : p ≠ 0)
    rw [pukelsheimPhiP_eq_eigenvalues hp hM]
    have hg_eq : g p = d⁻¹ * ∑ i : ι, (lam i) ^ p := congrArg (d⁻¹ * ·) (Finset.sum_congr rfl
      fun i _ ↦ by rw [Real.rpow_def_of_pos (hM.eigenvalues_pos i), mul_comm])
    rw [← hg_eq, Real.rpow_def_of_pos
      (hg_eq.symm ▸ mul_pos (inv_pos.mpr hd) (sum_eigenvalues_rpow_pos hM p)), mul_comm]
  rw [← nhdsNE_sup_pure (0 : ℝ), tendsto_sup]
  exact ⟨hexp.congr' hcongr, tendsto_pure_left.mpr fun _ h ↦ mem_of_mem_nhds h⟩

/-- **Limit `p → -∞`**: `pukelsheimPhiP p M → pukelsheimPhiE M` as `p → -∞` (`atBot`) for
positive-definite `M`. -/
theorem pukelsheimPhiP_tendsto_atBot {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    Tendsto (fun p : ℝ ↦ pukelsheimPhiP p M) atBot (𝓝 (pukelsheimPhiE M)) := by
  rw [pukelsheimPhiE_apply]
  set μ := minEigenvalue M; have hμ_pos : 0 < μ := minEigenvalue_pos_of_posDef hM
  set d : ℝ := (Fintype.card ι : ℝ); have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hM.isHermitian.eigenvalues
    Finset.univ_nonempty
  have hμ_eq : μ = hM.isHermitian.eigenvalues i₀ := by
    rw [show μ = ⨅ j : ι, hM.isHermitian.eigenvalues j from
      minEigenvalue_eq_ciInf_eigenvalues hM.isHermitian]
    exact le_antisymm (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i₀)
      (le_ciInf fun j ↦ hi₀ j (Finset.mem_univ j))
  have hupp : ∀ᶠ p : ℝ in atBot, pukelsheimPhiP p M ≤ d ^ (-p⁻¹) * μ := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with p (hp : p < 0)
    rw [pukelsheimPhiP_eq_eigenvalues hp.ne hM]
    have hsum_ge : μ ^ p ≤ ∑ i : ι, (hM.isHermitian.eigenvalues i) ^ p := hμ_eq ▸
      Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hM.eigenvalues_pos i).le p)
        (Finset.mem_univ i₀)
    refine (Real.rpow_le_rpow_of_nonpos
      (mul_pos (inv_pos.mpr hd) (Real.rpow_pos_of_pos hμ_pos p))
      (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hd.le)) (inv_nonpos.mpr hp.le)).trans_eq ?_
    rw [Real.mul_rpow (inv_nonneg.mpr hd.le) (Real.rpow_nonneg hμ_pos.le p),
      ← Real.rpow_neg_one d, ← Real.rpow_mul hd.le, ← Real.rpow_mul hμ_pos.le,
      mul_inv_cancel₀ hp.ne, Real.rpow_one, neg_one_mul]
  have hlim_upp : Tendsto (fun p : ℝ ↦ d ^ (-p⁻¹) * μ) atBot (𝓝 μ) := by
    have h1 : Tendsto (fun p : ℝ ↦ d ^ (-p⁻¹)) atBot (𝓝 (d ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hd.ne').tendsto.comp
        (by simpa using (tendsto_inv_atBot_zero : Tendsto Inv.inv atBot (𝓝 (0 : ℝ))).neg)
    rw [Real.rpow_zero] at h1; simpa only [one_mul] using h1.mul_const μ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upp
    (Eventually.of_forall fun p ↦ minEigenvalue_le_pukelsheimPhiP p hM) hupp
end Limits
section Concavity
private lemma trace_cfc_convexOn_of_convexOn [Fintype ι] [DecidableEq ι] {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Ioi 0) g) :
    ConvexOn ℝ {M : Matrix ι ι ℝ | M.PosDef} (fun M ↦ (cfc g M).trace) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB a b ha hb hab ↦ ?_⟩
  dsimp only; set C := a • A + b • B
  have hC : C.PosDef := by simpa [C] using TauCeti.convex_setOfPred_posDef hA hB ha hb hab
  rw [hC.isHermitian.trace_cfc, hA.isHermitian.trace_cfc, hB.isHermitian.trace_cfc]
  simp only [smul_eq_mul, Finset.mul_sum]
  let u := hC.isHermitian.eigenvectorBasis; let v := hA.isHermitian.eigenvectorBasis
  let w := hB.isHermitian.eigenvectorBasis
  have hinner_C : ∀ k : ι, hC.isHermitian.eigenvalues k =
      a * ⟪u k, A.toEuclideanLin (u k)⟫_ℝ + b * ⟪u k, B.toEuclideanLin (u k)⟫_ℝ := fun k ↦ by
    have hlin : C.toEuclideanLin (u k) =
        a • A.toEuclideanLin (u k) + b • B.toEuclideanLin (u k) := by
      apply WithLp.ofLp_injective 2
      simp only [C, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [← (by rw [hC.isHermitian.toEuclideanLin_eigenvectorBasis k, real_inner_smul_right,
        real_inner_self_eq_norm_sq, u.norm_eq_one k, one_pow, mul_one]; rfl :
        ⟪u k, C.toEuclideanLin (u k)⟫_ℝ = hC.isHermitian.eigenvalues k),
      hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hjensen : ∀ {M : Matrix ι ι ℝ} (hM : M.PosDef) (k : ι),
      0 < ⟪u k, M.toEuclideanLin (u k)⟫_ℝ ∧ g ⟪u k, M.toEuclideanLin (u k)⟫_ℝ ≤
        ∑ i : ι, ‖⟪hM.isHermitian.eigenvectorBasis i, u k⟫_ℝ‖ ^ 2 *
          g (hM.isHermitian.eigenvalues i) := fun {M} hM k ↦ by
    have huk_ne : (u k).ofLp ≠ 0 := fun h0 ↦ by
      have hn := u.norm_eq_one k
      rw [show u k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn; norm_num at hn
    have hpos : 0 < ⟪u k, M.toEuclideanLin (u k)⟫_ℝ := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 huk_ne
    have hexp : ⟪u k, M.toEuclideanLin (u k)⟫_ℝ = ∑ i : ι,
        ‖⟪hM.isHermitian.eigenvectorBasis i, u k⟫_ℝ‖ ^ 2 • hM.isHermitian.eigenvalues i := by
      conv_lhs => rw [(hM.isHermitian.eigenvectorBasis.sum_repr' (u k)).symm]
      simpa [Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_comm] using
        hM.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis
          (fun i ↦ ⟪hM.isHermitian.eigenvectorBasis i, u k⟫_ℝ)
    have hsum1 : ∑ i : ι, ‖⟪hM.isHermitian.eigenvectorBasis i, u k⟫_ℝ‖ ^ 2 = 1 := by
      rw [hM.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right (u k), u.norm_eq_one k, one_pow]
    exact ⟨hpos, hexp ▸ hg.map_sum_le (fun _ _ ↦ sq_nonneg _) hsum1
      (fun i _ ↦ hM.eigenvalues_pos i)⟩
  calc ∑ k : ι, g (hC.isHermitian.eigenvalues k)
      ≤ ∑ k : ι, (a * (∑ i : ι, ‖⟪v i, u k⟫_ℝ‖ ^ 2 * g (hA.isHermitian.eigenvalues i)) +
          b * (∑ j : ι, ‖⟪w j, u k⟫_ℝ‖ ^ 2 * g (hB.isHermitian.eigenvalues j))) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [hinner_C k]
          exact (hg.2 (hjensen hA k).1 (hjensen hB k).1 ha hb hab).trans (add_le_add
            (mul_le_mul_of_nonneg_left (hjensen hA k).2 ha)
            (mul_le_mul_of_nonneg_left (hjensen hB k).2 hb))
    _ = ∑ i : ι, a * ((∑ k : ι, ‖⟪v i, u k⟫_ℝ‖ ^ 2) * g (hA.isHermitian.eigenvalues i)) +
          ∑ j : ι, b * ((∑ k : ι, ‖⟪w j, u k⟫_ℝ‖ ^ 2) * g (hB.isHermitian.eigenvalues j)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm,
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun k j ↦ ‖⟪w j, u k⟫_ℝ‖ ^ 2 * g (hB.isHermitian.eigenvalues j)),
          Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul]
    _ = ∑ i : ι, a * g (hA.isHermitian.eigenvalues i) +
          ∑ j : ι, b * g (hB.isHermitian.eigenvalues j) := by
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
          first | rw [u.sum_sq_norm_inner_left (v i), v.norm_eq_one i, one_pow, one_mul]
                | rw [u.sum_sq_norm_inner_left (w i), w.norm_eq_one i, one_pow, one_mul]

private lemma convexOn_rpow_Ioi_of_neg {p : ℝ} (hp : p < 0) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := by
  have hneg_log : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ (-p) * (-Real.log x)) :=
    (strictConcaveOn_log_Ioi.concaveOn.neg).smul (by linarith)
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩; dsimp only
  have hcomb : 0 < a • x + b • y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [show b = 1 by linarith, zero_smul, zero_add, one_smul]; exact hy
    · exact add_pos_of_pos_of_nonneg (smul_pos ha_pos hx) (smul_nonneg hb hy.le)
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hcomb]
  have hcv := convexOn_exp.2 (Set.mem_univ ((-p) * (-Real.log x)))
    (Set.mem_univ ((-p) * (-Real.log y))) ha hb hab
  exact (Real.exp_le_exp.mpr (by
    simpa [smul_eq_mul, mul_comm p] using hneg_log.2 hx hy ha hb hab)).trans
    (by simpa [smul_eq_mul, mul_comm p] using hcv)

private lemma trace_rpow_convexOn_of_neg [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : p < 0) :
    ConvexOn ℝ {M : Matrix ι ι ℝ | M.PosDef} (fun M ↦ (M ^ p).trace) :=
  (trace_cfc_convexOn_of_convexOn (convexOn_rpow_Ioi_of_neg hp)).congr fun M hM ↦ by
    dsimp only; rw [CFC.rpow_eq_cfc_real hM.posSemidef.nonneg]

private lemma trace_rpow_concaveOn_of_mem_Ioc [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) : ConcaveOn ℝ {M : Matrix ι ι ℝ | M.PosDef} (fun M ↦ (M ^ p).trace) := by
  have hconc := (Real.concaveOn_rpow hp.le hp1).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  refine (trace_cfc_convexOn_of_convexOn (ι := ι) hconc.neg).neg.congr fun M hM ↦ ?_
  change -(cfc (-fun x : ℝ ↦ x ^ p) M).trace = (M ^ p).trace
  rw [show cfc (-fun x : ℝ ↦ x ^ p) M = -cfc (fun x : ℝ ↦ x ^ p) M by
    simpa [Pi.neg_def] using cfc_neg (fun x : ℝ ↦ x ^ p) M, Matrix.trace_neg, neg_neg,
    ← CFC.rpow_eq_cfc_real hM.posSemidef.nonneg]

private lemma concaveOn_of_pos_homog_convex_superlevel {Φ : Matrix ι ι ℝ → ℝ}
    (hpos : ∀ M : Matrix ι ι ℝ, M.PosDef → 0 < Φ M)
    (hhom : ∀ (c : ℝ) (M : Matrix ι ι ℝ), 0 < c → M.PosDef → Φ (c • M) = c * Φ M)
    (hsuper : Convex ℝ {M : Matrix ι ι ℝ | M.PosDef ∧ 1 ≤ Φ M}) :
    ConcaveOn ℝ {M : Matrix ι ι ℝ | M.PosDef} Φ := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB a b ha hb hab ↦ ?_⟩
  set u := Φ A; set v := Φ B; set w := a * u + b * v
  have hu := hpos A hA; have hv := hpos B hB
  have hw : 0 < w := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · dsimp [w]; rw [show b = 1 by linarith, zero_mul, zero_add, one_mul]; exact hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu) (mul_nonneg hb hv.le)
  have hmem : ∀ {M : Matrix ι ι ℝ}, M.PosDef → (Φ M)⁻¹ • M ∈
      {M : Matrix ι ι ℝ | M.PosDef ∧ 1 ≤ Φ M} := fun hM ↦ ⟨hM.smul (inv_pos.mpr (hpos _ hM)),
    by rw [hhom _ _ (inv_pos.mpr (hpos _ hM)) hM, inv_mul_cancel₀ (hpos _ hM).ne']⟩
  have hcomb_mem := hsuper (hmem hA) (hmem hB) (div_nonneg (mul_nonneg ha hu.le) hw.le)
    (div_nonneg (mul_nonneg hb hv.le) hw.le) (by rw [← add_div, div_self hw.ne'])
  have hcomb_eq : (a * u / w) • (u⁻¹ • A) + (b * v / w) • (v⁻¹ • B) = w⁻¹ • (a • A + b • B) := by
    have hs : ∀ x c : ℝ, x ≠ 0 → c * x / w * x⁻¹ = w⁻¹ * c := fun x c hx ↦ by
      field_simp [hx, hw.ne']
    rw [smul_smul, smul_smul, smul_add, smul_smul, smul_smul, hs u a hu.ne', hs v b hv.ne']
  have hAB_pos : (a • A + b • B).PosDef := by
    simpa using TauCeti.convex_setOfPred_posDef hA hB ha hb hab
  have hge := (hcomb_eq ▸ hcomb_mem).2
  rw [hhom w⁻¹ (a • A + b • B) (inv_pos.mpr hw) hAB_pos, inv_mul_eq_div, one_le_div hw] at hge
  simpa only [smul_eq_mul, w, u, v] using hge

/-- **Pukelsheim's Matrix Mean Concavity Theorem**: for every `p ≤ 1` (covering `p < 0`, `p = 0`,
and `0 < p ≤ 1`), `pukelsheimPhiP p` is concave on the positive-definite cone `{M | M.PosDef}`. -/
theorem pukelsheimPhiP_informationMean_concavity [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : p ≤ 1) :
    ConcaveOn ℝ {M : Matrix ι ι ℝ | M.PosDef} (pukelsheimPhiP p) := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    refine ⟨TauCeti.convex_setOfPred_posDef, fun A _ B _ a b _ _ hab ↦ ?_⟩
    rw [Subsingleton.elim B A, show a • A + b • A = A by rw [← add_smul, hab, one_smul]]
    simp only [smul_eq_mul, ← add_mul, hab, one_mul, le_rfl]
  | inr _ =>
    set d : ℝ := (Fintype.card ι : ℝ); have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    refine concaveOn_of_pos_homog_convex_superlevel
      (fun M hM ↦ pukelsheimPhiP_pos p hM) (fun c M hc hM ↦ pukelsheimPhiP_smul p hM hc) ?_
    rcases lt_trichotomy p 0 with hp0 | rfl | hp0
    · rw [show {M : Matrix ι ι ℝ | M.PosDef ∧ 1 ≤ pukelsheimPhiP p M} =
          {M : Matrix ι ι ℝ | M.PosDef ∧ (M ^ p).trace ≤ d} by
        ext M; refine and_congr_right fun hM ↦ ?_; rw [pukelsheimPhiP_of_ne_zero hp0.ne]
        have hpos : 0 < d⁻¹ * (M ^ p).trace := mul_pos (inv_pos.mpr hd) (trace_rpow_pos hM p)
        rw [Real.rpow_def_of_pos hpos, Real.one_le_exp_iff, ← inv_mul_le_one₀ hd]
        exact ⟨fun h ↦ (Real.log_nonpos_iff hpos.le).mp
            (nonpos_of_mul_nonneg_left h (inv_lt_zero.mpr hp0)),
          fun h ↦ mul_nonneg_of_nonpos_of_nonpos ((Real.log_nonpos_iff hpos.le).mpr h)
            (inv_nonpos.mpr hp0.le)⟩]
      refine fun A hA B hB a b ha hb hab ↦ ⟨TauCeti.convex_setOfPred_posDef hA.1 hB.1 ha hb hab, ?_⟩
      calc ((a • A + b • B) ^ p).trace ≤ a • (A ^ p).trace + b • (B ^ p).trace :=
            (trace_rpow_convexOn_of_neg (ι := ι) hp0).2 hA.1 hB.1 ha hb hab
        _ ≤ a * d + b * d :=
            add_le_add (mul_le_mul_of_nonneg_left hA.2 ha) (mul_le_mul_of_nonneg_left hB.2 hb)
        _ = d := by rw [← add_mul, hab, one_mul]
    · rw [show {M : Matrix ι ι ℝ | M.PosDef ∧ 1 ≤ pukelsheimPhiP 0 M} =
          {M : Matrix ι ι ℝ | M.PosDef ∧ 0 ≤ Real.log M.det} by
        ext M; refine and_congr_right fun hM ↦ ?_
        rw [pukelsheimPhiP_zero, Real.rpow_def_of_pos hM.det_pos, Real.one_le_exp_iff]
        exact mul_nonneg_iff_of_pos_right (inv_pos.mpr hd)]
      refine fun A hA B hB a b ha hb hab ↦ ⟨TauCeti.convex_setOfPred_posDef hA.1 hB.1 ha hb hab, ?_⟩
      have hcv := Matrix.concaveOn_log_det_posDef.2 hA.1 hB.1 ha hb hab; dsimp only at hcv
      exact (by linarith [mul_nonneg ha hA.2, mul_nonneg hb hB.2] :
        (0 : ℝ) ≤ a * Real.log A.det + b * Real.log B.det).trans hcv
    · rw [show {M : Matrix ι ι ℝ | M.PosDef ∧ 1 ≤ pukelsheimPhiP p M} =
          {M : Matrix ι ι ℝ | M.PosDef ∧ d ≤ (M ^ p).trace} by
        ext M; refine and_congr_right fun hM ↦ ?_; rw [pukelsheimPhiP_of_ne_zero hp0.ne']
        have hpos : 0 < d⁻¹ * (M ^ p).trace := mul_pos (inv_pos.mpr hd) (trace_rpow_pos hM p)
        rw [Real.rpow_def_of_pos hpos, Real.one_le_exp_iff, ← one_le_inv_mul₀ hd]
        exact ⟨fun h ↦ (Real.log_nonneg_iff hpos).mp
            (nonneg_of_mul_nonneg_left h (inv_pos.mpr hp0)),
          fun h ↦ mul_nonneg ((Real.log_nonneg_iff hpos).mpr h) (inv_nonneg.mpr hp0.le)⟩]
      refine fun A hA B hB a b ha hb hab ↦ ⟨TauCeti.convex_setOfPred_posDef hA.1 hB.1 ha hb hab, ?_⟩
      calc d = a * d + b * d := by rw [← add_mul, hab, one_mul]
        _ ≤ a • (A ^ p).trace + b • (B ^ p).trace :=
            add_le_add (mul_le_mul_of_nonneg_left hA.2 ha) (mul_le_mul_of_nonneg_left hB.2 hb)
        _ ≤ ((a • A + b • B) ^ p).trace :=
            (trace_rpow_concaveOn_of_mem_Ioc (ι := ι) hp0 hp).2 hA.1 hB.1 ha hb hab

/-- Concavity of `pukelsheimPhiE` (`minEigenvalue`) on all real `ι × ι` matrices. -/
theorem pukelsheimPhiE_concavity [Fintype ι] [Nonempty ι] :
    ConcaveOn ℝ Set.univ (pukelsheimPhiE : Matrix ι ι ℝ → ℝ) := by
  classical
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  simp only [pukelsheimPhiE_apply, minEigenvalue_def, smul_eq_mul]; obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine le_csInf ⟨_, ⟨Pi.single i₀ 1, by simp [dotProduct, Pi.single_apply], rfl⟩⟩
    fun r ⟨v, hv, hr⟩ ↦ hr ▸ ?_
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (csInf_le (bddBelow_rayleigh A) ⟨v, hv, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (csInf_le (bddBelow_rayleigh B) ⟨v, hv, rfl⟩) hb)
end Concavity
section PhiPOptimalDesign
variable {X ι : Type*}
/-- A discrete design `ξ_star` is `Φ_p`-optimal for `f : X → ι → ℝ` if
`(infoMatrix f ξ_star).PosDef` and `pukelsheimPhiP p (infoMatrix f ξ_star)` maximizes
`pukelsheimPhiP p (infoMatrix f ξ)` over all discrete designs `ξ` with positive-definite
information matrix. -/
def IsPhiPOptimal [Fintype ι] [DecidableEq ι] (p : ℝ) (f : X → ι → ℝ)
    (ξ_star : DiscreteDesign X) : Prop :=
  (infoMatrix f ξ_star).PosDef ∧
    ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
      pukelsheimPhiP p (infoMatrix f ξ) ≤ pukelsheimPhiP p (infoMatrix f ξ_star)

theorem isPhiPOptimal_def [Fintype ι] [DecidableEq ι] (p : ℝ) (f : X → ι → ℝ)
    (ξ_star : DiscreteDesign X) : IsPhiPOptimal p f ξ_star ↔ (infoMatrix f ξ_star).PosDef ∧
      ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
        pukelsheimPhiP p (infoMatrix f ξ) ≤ pukelsheimPhiP p (infoMatrix f ξ_star) := by rfl

theorem isPhiPOptimal_iff [Fintype ι] [DecidableEq ι] (p : ℝ) (f : X → ι → ℝ)
    (ξ_star : DiscreteDesign X) : IsPhiPOptimal p f ξ_star ↔ (infoMatrix f ξ_star).PosDef ∧
      ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
        pukelsheimPhiP p (infoMatrix f ξ) ≤ pukelsheimPhiP p (infoMatrix f ξ_star) := by rfl

/-- **Carathéodory support reduction for `Φ_p`-optimal designs**: every `Φ_p`-optimal design
`ξ_star` admits an equivalent `Φ_p`-optimal sub-design `ξ'` supported in `ξ_star.support` with
`infoMatrix f ξ' = infoMatrix f ξ_star` and at most `|ι| * (|ι| + 1) / 2 + 1` support points. -/
theorem exists_isPhiPOptimal_support_card_le [Fintype ι] [DecidableEq ι] (p : ℝ)
    (f : X → ι → ℝ) {ξ_star : DiscreteDesign X} (hopt : IsPhiPOptimal p f ξ_star) :
    ∃ ξ' : DiscreteDesign X, ξ'.support ⊆ ξ_star.support ∧
      infoMatrix f ξ' = infoMatrix f ξ_star ∧ IsPhiPOptimal p f ξ' ∧
      ξ'.support.card ≤ Fintype.card ι * (Fintype.card ι + 1) / 2 + 1 := by
  obtain ⟨ξ', hsub, hMeq, hcard⟩ := ProbabilityTheory.exists_infoMatrix_eq_card_le f ξ_star
  refine ⟨ξ', hsub, hMeq, ?_, hcard⟩
  rw [isPhiPOptimal_iff, hMeq]; exact hopt
end PhiPOptimalDesign
end PukelsheimPhiP
/-! ### 2. Elfving's Geometric `c`-Optimality Theorem -/
section ElfvingCOptimal
variable {X ι : Type*}
/-- The Elfving set `convexHull ℝ (range f ∪ range (-f))` associated to a regression map
`f : X → ι → ℝ`. -/
def elfvingSet (f : X → ι → ℝ) : Set (ι → ℝ) :=
  convexHull ℝ (Set.range f ∪ Set.range (fun x ↦ -f x))

theorem elfvingSet_def (f : X → ι → ℝ) :
    elfvingSet f = convexHull ℝ (Set.range f ∪ Set.range (fun x ↦ -f x)) := by rfl

theorem mem_elfvingSet_of_mem (f : X → ι → ℝ) (x : X) : f x ∈ elfvingSet f :=
  subset_convexHull ℝ _ (Or.inl ⟨x, rfl⟩)

theorem neg_mem_elfvingSet_of_mem (f : X → ι → ℝ) (x : X) : -f x ∈ elfvingSet f :=
  subset_convexHull ℝ _ (Or.inr ⟨x, rfl⟩)

theorem convex_elfvingSet (f : X → ι → ℝ) : Convex ℝ (elfvingSet f) := convex_convexHull ℝ _

theorem neg_mem_elfvingSet (f : X → ι → ℝ) {v : ι → ℝ} (hv : v ∈ elfvingSet f) :
    -v ∈ elfvingSet f := by
  have hconv : Convex ℝ {w : ι → ℝ | -w ∈ elfvingSet f} := fun u hu w hw a b ha hb hab ↦ by
    dsimp only [Set.mem_ofPred_eq] at hu hw ⊢
    rw [neg_add, ← smul_neg, ← smul_neg]; exact convex_elfvingSet f hu hw ha hb hab
  refine convexHull_min ?_ hconv hv
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact neg_mem_elfvingSet_of_mem f x
  · dsimp only [Set.mem_ofPred_eq]; rw [neg_neg]; exact mem_elfvingSet_of_mem f x

theorem zero_mem_elfvingSet [Nonempty X] (f : X → ι → ℝ) : (0 : ι → ℝ) ∈ elfvingSet f := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  simpa [smul_neg] using (convex_elfvingSet f) (mem_elfvingSet_of_mem f x₀)
    (neg_mem_elfvingSet_of_mem f x₀) (by norm_num) (by norm_num) (by norm_num : (1/2 : ℝ) + 1/2 = 1)

theorem balanced_elfvingSet [Nonempty X] (f : X → ι → ℝ) : Balanced ℝ (elfvingSet f) := by
  rintro a ha _ ⟨y, hy, rfl⟩; rw [Real.norm_eq_abs, abs_le] at ha
  by_cases ha0 : 0 ≤ a
  · exact (convex_elfvingSet f).smul_mem_of_zero_mem (zero_mem_elfvingSet f) hy ⟨ha0, ha.2⟩
  · have hmem : (-a) • (-y) ∈ elfvingSet f :=
      (convex_elfvingSet f).smul_mem_of_zero_mem (zero_mem_elfvingSet f)
        (neg_mem_elfvingSet f hy) ⟨by linarith, by linarith⟩
    simpa [neg_smul, smul_neg] using hmem

theorem isCompact_elfvingSet [TopologicalSpace X] [CompactSpace X] [Finite ι] (f : X → ι → ℝ)
    (hf : Continuous f) : IsCompact (elfvingSet f) :=
  ((isCompact_range hf).union (isCompact_range hf.neg)).convexHull

theorem elfvingSet_mem_nhds_zero [Nonempty X] [Finite ι] (f : X → ι → ℝ)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) : elfvingSet f ∈ 𝓝 (0 : ι → ℝ) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range f)
  have hs_top : Submodule.span ℝ (Set.range ((↑) : s → ι → ℝ)) = ⊤ := by
    simpa [Subtype.range_coe] using hs_span.trans hspan
  let b : Module.Basis s ℝ (ι → ℝ) := Module.Basis.mk hs_li (le_of_eq hs_top.symm)
  have _ : Finite s := Module.Finite.finite_basis b; let _ : Fintype s := Fintype.ofFinite s
  let L : (ι → ℝ) → ℝ := fun v ↦ ∑ k : s, |b.coord k v|
  refine Filter.mem_of_superset ((isOpen_lt (continuous_finsetSum Finset.univ fun k _ ↦
    continuous_abs.comp (b.coord k).continuous_of_finiteDimensional) continuous_const).mem_nhds
      (by simp)) fun v (hv : L v < 1) ↦ ?_
  have hb_mem : ∀ k : s, b k ∈ elfvingSet f := fun k ↦ by
    obtain ⟨x, hx⟩ := hs_sub k.2; rw [show b k = (k : ι → ℝ) by simp [b], ← hx]
    exact mem_elfvingSet_of_mem f x
  let w : Option s → ℝ := fun | none => 1 - L v | some k => |b.repr v k|
  let pts : Option s → ι → ℝ :=
    fun | none => 0 | some k => if 0 ≤ b.repr v k then b k else -b k
  rw [show v = ∑ j : Option s, w j • pts j by
    rw [Fintype.sum_option]; dsimp [w, pts]; rw [smul_zero, zero_add]
    refine (b.sum_repr v).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    by_cases hk : 0 ≤ b.repr v k
    · simp [hk, abs_of_nonneg hk]
    · simp [hk, abs_of_neg (lt_of_not_ge hk), smul_neg, neg_smul]]
  refine (convex_elfvingSet f).sum_mem (fun j _ ↦ by
    cases j with | none => exact sub_nonneg.mpr hv.le | some _ => exact abs_nonneg _)
    (by rw [Fintype.sum_option]; dsimp [w, L]; simp [Module.Basis.coord_apply]) ?_
  rintro (_ | k) _ <;> [exact zero_mem_elfvingSet f;
    (dsimp [pts]; split_ifs <;> [exact hb_mem k; exact neg_mem_elfvingSet f (hb_mem k)])]

theorem absorbent_elfvingSet [Nonempty X] [Finite ι] (f : X → ι → ℝ)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) : Absorbent ℝ (elfvingSet f) :=
  absorbent_nhds_zero (elfvingSet_mem_nhds_zero f hspan)

/-- A discrete design `ξ_star` is `c`-optimal for `f : X → ι → ℝ` and `c : ι → ℝ` if there
exists `w_star` with `infoMatrix f ξ_star *ᵥ w_star = c` minimizing the estimable variance
`w ⬝ᵥ (infoMatrix f ξ *ᵥ w)` over all discrete designs `ξ` and vectors `w` with
`infoMatrix f ξ *ᵥ w = c`. -/
def IsCOptimalDesign [Fintype ι] (c : ι → ℝ) (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) : Prop :=
  ∃ w_star : ι → ℝ, infoMatrix f ξ_star *ᵥ w_star = c ∧
    ∀ (ξ : DiscreteDesign X) (w : ι → ℝ), infoMatrix f ξ *ᵥ w = c →
      w_star ⬝ᵥ (infoMatrix f ξ_star *ᵥ w_star) ≤ w ⬝ᵥ (infoMatrix f ξ *ᵥ w)

theorem isCOptimalDesign_def [Fintype ι] (c : ι → ℝ) (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    IsCOptimalDesign c f ξ_star ↔
      ∃ w_star : ι → ℝ, infoMatrix f ξ_star *ᵥ w_star = c ∧
        ∀ (ξ : DiscreteDesign X) (w : ι → ℝ), infoMatrix f ξ *ᵥ w = c →
          w_star ⬝ᵥ (infoMatrix f ξ_star *ᵥ w_star) ≤ w ⬝ᵥ (infoMatrix f ξ *ᵥ w) := by rfl

theorem isCOptimalDesign_iff [Fintype ι] (c : ι → ℝ) (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    IsCOptimalDesign c f ξ_star ↔
      ∃ w_star : ι → ℝ, infoMatrix f ξ_star *ᵥ w_star = c ∧
        ∀ (ξ : DiscreteDesign X) (w : ι → ℝ), infoMatrix f ξ *ᵥ w = c →
          w_star ⬝ᵥ (infoMatrix f ξ_star *ᵥ w_star) ≤ w ⬝ᵥ (infoMatrix f ξ *ᵥ w) := by rfl

private lemma mulVec_inv_mulVec_eq [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (c : ι → ℝ) : M *ᵥ (M⁻¹ *ᵥ c) = c := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    Matrix.one_mulVec]

/-- When `infoMatrix f ξ_star` is positive definite, `IsCOptimalDesign c f ξ_star` implies local
`c`-optimality `cᵀ M(ξ_star)⁻¹ c ≤ cᵀ M(ξ)⁻¹ c` over all positive-definite designs `ξ`. -/
theorem IsCOptimalDesign.c_dotProduct_inv_le [Fintype ι] [DecidableEq ι] {c : ι → ℝ}
    {f : X → ι → ℝ} {ξ_star : DiscreteDesign X} (hpos_star : (infoMatrix f ξ_star).PosDef)
    (hopt : IsCOptimalDesign c f ξ_star) : ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
      c ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ c) ≤ c ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ c) := by
  obtain ⟨w_star, hw_star, hmin⟩ := (isCOptimalDesign_iff c f ξ_star).mp hopt
  have hw_eq : w_star = (infoMatrix f ξ_star)⁻¹ *ᵥ c := by
    rw [← hw_star, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos_star.det_pos.ne'), Matrix.one_mulVec]
  intro ξ hpos
  have h1 : w_star ⬝ᵥ (infoMatrix f ξ_star *ᵥ w_star) = c ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ c) := by
    rw [hw_star, hw_eq, dotProduct_comm]
  have hmul := mulVec_inv_mulVec_eq hpos c
  simpa only [h1, hmul, dotProduct_comm] using hmin ξ ((infoMatrix f ξ)⁻¹ *ᵥ c) hmul

/-- Any dual vector `h` satisfying `|h ⬝ᵥ f x| ≤ 1` for all `x` satisfies `|h ⬝ᵥ v| ≤ 1` on the
entire Elfving set `elfvingSet f`. -/
theorem abs_dotProduct_le_one_of_mem_elfvingSet [Fintype ι] {f : X → ι → ℝ} {h : ι → ℝ}
    (hh : ∀ x : X, |h ⬝ᵥ f x| ≤ 1) {v : ι → ℝ} (hv : v ∈ elfvingSet f) : |h ⬝ᵥ v| ≤ 1 := by
  have hconv : Convex ℝ {w : ι → ℝ | |h ⬝ᵥ w| ≤ 1} := fun u hu w hw a b ha hb hab ↦ by
    dsimp only [Set.mem_ofPred_eq] at hu hw ⊢
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith
  refine convexHull_min ?_ hconv hv
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> [exact hh x; simpa [dotProduct_neg, abs_neg] using hh x]

/-- **Weak duality for Elfving's gauge**: for any discrete design `ξ` and any `w` with
`infoMatrix f ξ *ᵥ w = c`, `(gauge (elfvingSet f) c) ^ 2 ≤ w ⬝ᵥ (infoMatrix f ξ *ᵥ w)`. -/
theorem gauge_elfvingSet_sq_le_quadForm [Fintype ι] (f : X → ι → ℝ) {c w : ι → ℝ}
    {ξ : DiscreteDesign X} (hw : infoMatrix f ξ *ᵥ w = c) :
    (gauge (elfvingSet f) c) ^ 2 ≤ w ⬝ᵥ (infoMatrix f ξ *ᵥ w) := by
  classical
  have hc_sum : c = ∑ x ∈ ξ.support, (ξ x * (w ⬝ᵥ f x)) • f x := by
    rw [← hw, infoMatrix_def, Matrix.sum_mulVec]; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Matrix.smul_mulVec, elemInfoMatrix_mulVec, smul_smul, dotProduct_comm (f x) w]
  set S : ℝ := ∑ x ∈ ξ.support, ξ x * |w ⬝ᵥ f x|
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun x _ ↦
      mul_nonneg (ξ.apply_nonneg x) (abs_nonneg (w ⬝ᵥ f x))) with hS0 | hS_pos
  · have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (ξ.apply_nonneg x) (abs_nonneg (w ⬝ᵥ f x))).mp hS0.symm
    have hc0 : c = 0 := by
      rw [hc_sum]; refine Finset.sum_eq_zero fun x hx ↦ ?_
      rcases mul_eq_zero.mp (hterm0 x hx) with h0 | h0 <;> [simp [h0]; simp [abs_eq_zero.mp h0]]
    rw [hc0, gauge_zero, sq, zero_mul]
    simpa [star_trivial] using (infoMatrix_posSemidef f ξ).re_dotProduct_nonneg w
  · have hmem : S⁻¹ • c ∈ elfvingSet f := by
      rw [show S⁻¹ • c = ∑ x ∈ ξ.support, (ξ x * |w ⬝ᵥ f x| / S) •
          (if 0 ≤ w ⬝ᵥ f x then f x else -f x) by
        rw [hc_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [smul_smul]; by_cases hwx : 0 ≤ w ⬝ᵥ f x
        · simp only [hwx, ↓reduceIte, abs_of_nonneg hwx]; congr 1; ring
        · push Not at hwx
          simp only [not_le.mpr hwx, ↓reduceIte, abs_of_neg hwx, mul_neg, neg_div, neg_smul,
            smul_neg, neg_neg]; congr 1; ring]
      refine (convex_elfvingSet f).sum_mem
        (fun x _ ↦ div_nonneg (mul_nonneg (ξ.apply_nonneg x) (abs_nonneg _)) hS_pos.le)
        (by rw [← Finset.sum_div, div_self hS_pos.ne']) fun x _ ↦ ?_
      split_ifs <;> [exact mem_elfvingSet_of_mem f x; exact neg_mem_elfvingSet_of_mem f x]
    have hgauge_le : gauge (elfvingSet f) c ≤ S := gauge_le_of_mem hS_pos.le
      ((Set.mem_smul_set_iff_inv_smul_mem₀ hS_pos.ne' (elfvingSet f) c).mpr hmem)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq ξ.support
      (fun x ↦ Real.sqrt (ξ x)) (fun x ↦ Real.sqrt (ξ x) * |w ⬝ᵥ f x|)
    rw [show (∑ x ∈ ξ.support, Real.sqrt (ξ x) * (Real.sqrt (ξ x) * |w ⬝ᵥ f x|)) = S from
        Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (ξ.apply_nonneg x)],
      (Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (ξ.apply_nonneg x)).trans ξ.sum_support_eq_one,
      show ∑ x ∈ ξ.support, (Real.sqrt (ξ x) * |w ⬝ᵥ f x|) ^ 2 = w ⬝ᵥ (infoMatrix f ξ *ᵥ w) by
        rw [dotProduct_infoMatrix_mulVec]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [mul_pow, Real.sq_sqrt (ξ.apply_nonneg x), sq_abs],
      one_mul] at hcs
    exact (pow_le_pow_left₀ (gauge_nonneg _) hgauge_le 2).trans hcs

/-- **Weak duality corollary for positive-definite designs**: if `(infoMatrix f ξ).PosDef`, then
`(gauge (elfvingSet f) c) ^ 2 ≤ c ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ c)`. -/
theorem gauge_elfvingSet_sq_le_inv_quadForm [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (c : ι → ℝ) {ξ : DiscreteDesign X} (hpos : (infoMatrix f ξ).PosDef) :
    (gauge (elfvingSet f) c) ^ 2 ≤ c ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ c) := by
  have hmul := mulVec_inv_mulVec_eq hpos c
  simpa only [hmul, dotProduct_comm] using gauge_elfvingSet_sq_le_quadForm f hmul

private lemma polar_face_match [Fintype ι] {f : X → ι → ℝ} {h u : ι → ℝ}
    (hh_bound : ∀ x : X, |h ⬝ᵥ f x| ≤ 1) (hh_u : h ⬝ᵥ u = 1)
    {κ : Type*} [Fintype κ] {p : κ → ℝ} {z : κ → ι → ℝ}
    (hp0 : ∀ k : κ, 0 ≤ p k) (hp1 : ∑ k : κ, p k = 1)
    (hz : ∀ k : κ, z k ∈ Set.range f ∪ Set.range (fun x ↦ -f x))
    (hz_eq : ∑ k : κ, p k • z k = u) (k : κ) : p k * (1 - h ⬝ᵥ z k) = 0 := by
  have hterm_nn : ∀ j : κ, 0 ≤ p j * (1 - h ⬝ᵥ z j) := fun j ↦ by
    refine mul_nonneg (hp0 j) (sub_nonneg.mpr (abs_le.mp ?_).2)
    rcases hz j with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
      [simpa [hx] using hh_bound x; simpa [← hx, dotProduct_neg, abs_neg] using hh_bound x]
  have hsum0 : ∑ j : κ, p j * (1 - h ⬝ᵥ z j) = 0 := by
    have hdot : h ⬝ᵥ (∑ j : κ, p j • z j) = ∑ j : κ, p j * (h ⬝ᵥ z j) := by
      rw [dotProduct_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_smul, smul_eq_mul]
    calc ∑ j : κ, p j * (1 - h ⬝ᵥ z j) = ∑ j : κ, p j - ∑ j : κ, p j * (h ⬝ᵥ z j) := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = 1 - h ⬝ᵥ u := by rw [hp1, ← hdot, hz_eq]
      _ = 0 := by rw [hh_u, sub_self]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hsum0 k (Finset.mem_univ k)

private lemma realization_of_polar_face [Fintype ι] (f : X → ι → ℝ) {c h : ι → ℝ} {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hh_bound : ∀ x : X, |h ⬝ᵥ f x| ≤ 1) (hh_c : h ⬝ᵥ c = ρ)
    {κ : Type*} [Fintype κ] (p : κ → ℝ) (z : κ → ι → ℝ) (hp0 : ∀ k : κ, 0 ≤ p k)
    (hp1 : ∑ k : κ, p k = 1) (hz : ∀ k : κ, z k ∈ Set.range f ∪ Set.range (fun x ↦ -f x))
    (hz_eq : ∑ k : κ, p k • z k = ρ⁻¹ • c) :
    ∃ (ξ : DiscreteDesign X), infoMatrix f ξ *ᵥ (ρ • h) = c ∧
      (ρ • h) ⬝ᵥ (infoMatrix f ξ *ᵥ (ρ • h)) = ρ ^ 2 ∧ ξ.support.card ≤ Fintype.card κ := by
  classical
  have hbranch : ∀ k : κ, ∃ x : X, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ z k = ε • f x := fun k ↦ by
    rcases hz k with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
      [exact ⟨x, 1, Or.inl rfl, by simp [hx]⟩; exact ⟨x, -1, Or.inr rfl, by simp [hx]⟩]
  choose x ε hε hz_rep using hbranch
  have hh_u : h ⬝ᵥ (ρ⁻¹ • c) = 1 := by
    rw [dotProduct_smul, smul_eq_mul, hh_c, inv_mul_cancel₀ hρ_pos.ne']
  have hmatch : ∀ k : κ, p k * (h ⬝ᵥ f (x k)) = p k * ε k := fun k ↦ by
    have hk0 := polar_face_match hh_bound hh_u hp0 hp1 hz hz_eq k
    rw [hz_rep k, dotProduct_smul, smul_eq_mul] at hk0
    have hε2 : ε k * ε k = 1 := by rcases hε k with h1 | h1 <;> rw [h1] <;> norm_num
    have hcalc := congrArg (ε k * ·) hk0
    rw [mul_zero, mul_left_comm (ε k) (p k), mul_sub, mul_one, ← mul_assoc (ε k), hε2,
      one_mul] at hcalc; linarith
  let ξ := DiscreteDesign.finsetComb Finset.univ p (fun k ↦ DiscreteDesign.dirac (x k))
    (fun k _ ↦ hp0 k) hp1
  have hξw : infoMatrix f ξ *ᵥ (ρ • h) = c := by
    rw [infoMatrix_finsetComb, Matrix.sum_mulVec,
      Finset.sum_congr rfl fun k _ ↦ show (p k • infoMatrix f (DiscreteDesign.dirac (x k))) *ᵥ
          (ρ • h) = ρ • (p k • z k) by
        rw [infoMatrix_dirac, Matrix.smul_mulVec, elemInfoMatrix_mulVec, smul_smul, hz_rep k,
          smul_smul, smul_smul]; congr 1; rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
        calc p k * (ρ * (h ⬝ᵥ f (x k))) = ρ * (p k * (h ⬝ᵥ f (x k))) := by ring
          _ = ρ * (p k * ε k) := by rw [hmatch k]
          _ = ρ * p k * ε k := by ring,
      ← Finset.smul_sum, hz_eq, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
  have hsupp : ξ.support.card ≤ Fintype.card κ := (Finset.card_le_card fun y hy ↦ by
    rw [DiscreteDesign.mem_support_iff, DiscreteDesign.finsetComb_apply] at hy
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hyx : y = x k := by
      by_contra hne; exact right_ne_zero_of_mul hk (DiscreteDesign.dirac_apply_ne (Ne.symm hne))
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hyx.symm⟩).trans
      (Finset.card_image_le.trans (by simp))
  exact ⟨ξ, hξw, by rw [hξw, smul_dotProduct, smul_eq_mul, hh_c, sq], hsupp⟩

private lemma gauge_elfvingSet_pos_and_unit_mem [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [Finite ι] {f : X → ι → ℝ} (hf : Continuous f)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) {c : ι → ℝ} (hc_ne : c ≠ 0) :
    0 < gauge (elfvingSet f) c ∧ gauge (elfvingSet f) ((gauge (elfvingSet f) c)⁻¹ • c) = 1 ∧
      (gauge (elfvingSet f) c)⁻¹ • c ∈ elfvingSet f := by
  have hρ_pos : 0 < gauge (elfvingSet f) c :=
    (gauge_pos (absorbent_elfvingSet f hspan)
      ((isCompact_elfvingSet f hf).isVonNBounded ℝ)).mpr hc_ne
  have hu_g : gauge (elfvingSet f) ((gauge (elfvingSet f) c)⁻¹ • c) = 1 := by
    rw [gauge_smul (balanced_elfvingSet f), Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le),
      inv_mul_cancel₀ hρ_pos.ne']
  have hu_cl : (gauge (elfvingSet f) c)⁻¹ • c ∈ closure (elfvingSet f) :=
    (gauge_le_one_iff_mem_closure (convex_elfvingSet f) (elfvingSet_mem_nhds_zero f hspan)).mp
      hu_g.le
  exact ⟨hρ_pos, hu_g, (isCompact_elfvingSet f hf).isClosed.closure_subset hu_cl⟩

/-- **Elfving's `c`-Optimality Theorem (Polar Norm and Boundary Attainment)**:
on a nonempty compact design space `X` with continuous spanning regression map `f : X → ι → ℝ`
and target vector `c : ι → ℝ`:
(i) `gauge (elfvingSet f) c` equals the polar supremum `sSup {h ⬝ᵥ c | ∀ x, |h ⬝ᵥ f x| ≤ 1}`,
    attained by a supporting linear functional `h`;
(ii) there exist a finite-support discrete design `ξ` and vector `w` satisfying
    `infoMatrix f ξ *ᵥ w = c` and `w ⬝ᵥ (infoMatrix f ξ *ᵥ w) = (gauge (elfvingSet f) c) ^ 2`,
    realizing the global minimum over all discrete designs (`IsLeast`). -/
theorem elfvingTheorem_cOptimalDesign_polarNormBoundary [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [Fintype ι] (f : X → ι → ℝ) (hf : Continuous f)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) (c : ι → ℝ) : (gauge (elfvingSet f) c =
        sSup {r : ℝ | ∃ h : ι → ℝ, (∀ x : X, |h ⬝ᵥ f x| ≤ 1) ∧ r = h ⬝ᵥ c} ∧
      ∃ h : ι → ℝ, (∀ x : X, |h ⬝ᵥ f x| ≤ 1) ∧ h ⬝ᵥ c = gauge (elfvingSet f) c) ∧
    (∃ (ξ : DiscreteDesign X) (w : ι → ℝ),
      infoMatrix f ξ *ᵥ w = c ∧ w ⬝ᵥ (infoMatrix f ξ *ᵥ w) = (gauge (elfvingSet f) c) ^ 2) ∧
    IsLeast {v : ℝ | ∃ (ξ : DiscreteDesign X) (w : ι → ℝ),
      infoMatrix f ξ *ᵥ w = c ∧ v = w ⬝ᵥ (infoMatrix f ξ *ᵥ w)}
      ((gauge (elfvingSet f) c) ^ 2) := by
  classical
  have hE_conv := convex_elfvingSet f; have hE_nhds := elfvingSet_mem_nhds_zero f hspan
  have hE_bal := balanced_elfvingSet f
  rcases eq_or_ne c 0 with rfl | hc_ne
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hξ0 : infoMatrix f (DiscreteDesign.dirac x₀) *ᵥ (0 : ι → ℝ) = 0 := by simp
    refine ⟨⟨by rw [gauge_zero, show {r : ℝ | ∃ h : ι → ℝ, (∀ x : X, |h ⬝ᵥ f x| ≤ 1) ∧
        r = h ⬝ᵥ (0 : ι → ℝ)} = {0} by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, dotProduct_zero]
          exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨0, fun _ ↦ by simp, hr⟩⟩, csSup_singleton],
      ⟨0, fun _ ↦ by simp, by simp⟩⟩, ⟨DiscreteDesign.dirac x₀, 0, hξ0, by simp⟩,
      ⟨DiscreteDesign.dirac x₀, 0, hξ0, by simp⟩, fun v ⟨ξ, w, hw, hveq⟩ ↦ ?_⟩
    simpa [hveq, gauge_zero] using gauge_elfvingSet_sq_le_quadForm f hw
  · set ρ := gauge (elfvingSet f) c; set u := ρ⁻¹ • c
    obtain ⟨hρ_pos, hu_gauge, hu_mem⟩ := gauge_elfvingSet_pos_and_unit_mem hf hspan hc_ne
    let T : Set (ι → ℝ) := {v : ι → ℝ | gauge (elfvingSet f) v < 1}
    have hT_eq : T = interior (elfvingSet f) := setOfPred_gauge_lt_one_eq_interior hE_conv hE_nhds
    have hu_not_T : u ∉ T := by
      change ¬ gauge (elfvingSet f) (ρ⁻¹ • c) < 1; rw [hu_gauge]; exact lt_irrefl 1
    obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open (hT_eq ▸ hE_conv.interior)
      (hT_eq ▸ isOpen_interior) hu_not_T
    have hφ_neg : φ u < 0 := by simpa using hφ 0 (by simp [T, gauge_zero])
    let α := -φ u; have hα_pos : 0 < α := by dsimp [α]; linarith
    let h : ι → ℝ := fun i ↦ α⁻¹ * (-φ (Pi.single i 1))
    have hh_eval : ∀ v : ι → ℝ, h ⬝ᵥ v = α⁻¹ * (-φ v) := fun v ↦ by
      conv_rhs => rw [show v = ∑ i : ι, v i • Pi.single i (1 : ℝ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, h]
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hh_c : h ⬝ᵥ c = ρ := by
      have hhu : h ⬝ᵥ u = 1 := by rw [hh_eval u, show -φ u = α from rfl, inv_mul_cancel₀ hα_pos.ne']
      calc h ⬝ᵥ c = ρ * (h ⬝ᵥ u) := by
            dsimp only [u]; rw [dotProduct_smul, smul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ hρ_pos.ne', one_mul]
        _ = ρ := by rw [hhu, mul_one]
    have hh_bound : ∀ x : X, |h ⬝ᵥ f x| ≤ 1 := fun x ↦ by
      by_contra hlt; push Not at hlt; set r := |h ⬝ᵥ f x|; let t := (1 + r) / (2 * r)
      have ht_nn : 0 ≤ t := by positivity
      have ht_lt : t < 1 := (div_lt_one (by positivity : 0 < 2 * r)).mpr (by linarith)
      have hg_fx : gauge (elfvingSet f) (f x) ≤ 1 := gauge_le_one_of_mem (mem_elfvingSet_of_mem f x)
      have hlt_b : ∀ b ∈ T, h ⬝ᵥ b < 1 := fun b hb ↦ by
        rw [hh_eval b, show (1 : ℝ) = α⁻¹ * α by rw [inv_mul_cancel₀ hα_pos.ne']]
        exact mul_lt_mul_of_pos_left (neg_lt_neg (hφ b hb)) (inv_pos.mpr hα_pos)
      have ht_pos : t • f x ∈ T := by
        change gauge (elfvingSet f) (t • f x) < 1
        rw [gauge_smul hE_bal, Real.norm_of_nonneg ht_nn]
        calc t * gauge (elfvingSet f) (f x) ≤ t * 1 := mul_le_mul_of_nonneg_left hg_fx ht_nn
          _ < 1 := by linarith
      have ht_neg : -(t • f x) ∈ T := by
        change gauge (elfvingSet f) (-(t • f x)) < 1
        rw [gauge_neg (fun y hy ↦ neg_mem_elfvingSet f hy)]; exact ht_pos
      have h1 : t * (h ⬝ᵥ f x) < 1 := by simpa [dotProduct_smul, smul_eq_mul] using hlt_b _ ht_pos
      have h2 : -(t * (h ⬝ᵥ f x)) < 1 := by
        simpa [dotProduct_neg, dotProduct_smul, smul_eq_mul] using hlt_b _ ht_neg
      have htr_val : t * r = (1 + r) / 2 := by dsimp [t]; field_simp [hlt.ne']
      rcases le_or_gt 0 (h ⬝ᵥ f x) with hx0 | hx0 <;>
        [rw [show r = h ⬝ᵥ f x from abs_of_nonneg hx0] at htr_val hlt;
         rw [show r = -(h ⬝ᵥ f x) from abs_of_neg hx0] at htr_val hlt] <;> linarith
    have hsSup_eq :
        ρ = sSup {r : ℝ | ∃ h' : ι → ℝ, (∀ x : X, |h' ⬝ᵥ f x| ≤ 1) ∧ r = h' ⬝ᵥ c} := by
      have hupper :
          ∀ r ∈ {r : ℝ | ∃ h' : ι → ℝ, (∀ x : X, |h' ⬝ᵥ f x| ≤ 1) ∧ r = h' ⬝ᵥ c}, r ≤ ρ := by
        rintro _ ⟨h', hh', rfl⟩
        have hle := (abs_le.mp (abs_dotProduct_le_one_of_mem_elfvingSet hh' hu_mem)).2
        rw [dotProduct_smul, smul_eq_mul] at hle
        exact (inv_mul_le_iff₀ hρ_pos).mp hle |>.trans_eq (mul_one ρ)
      exact le_antisymm (le_csSup ⟨ρ, hupper⟩ ⟨h, hh_bound, hh_c.symm⟩)
        (csSup_le ⟨ρ, ⟨h, hh_bound, hh_c.symm⟩⟩ hupper)
    obtain ⟨κ, _, p, z, hp0, hp1, hz, hz_eq⟩ :=
      (mem_convexHull_iff_exists_fintype (R := ℝ)).mp hu_mem
    obtain ⟨ξ, hξw, hvar, _⟩ :=
      realization_of_polar_face f hρ_pos hh_bound hh_c p z hp0 hp1 hz hz_eq
    refine ⟨⟨hsSup_eq, ⟨h, hh_bound, hh_c⟩⟩, ⟨ξ, ρ • h, hξw, hvar⟩,
      ⟨ξ, ρ • h, hξw, hvar.symm⟩, fun v ⟨ξ', w', hw', hveq⟩ ↦ ?_⟩
    simpa [hveq] using gauge_elfvingSet_sq_le_quadForm f hw'

/-- Existence of a `c`-optimal discrete design on compact spanning regression models. -/
theorem exists_isCOptimalDesign_of_compact [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [Fintype ι] (f : X → ι → ℝ) (hf : Continuous f)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) (c : ι → ℝ) :
    ∃ ξ_star : DiscreteDesign X, IsCOptimalDesign c f ξ_star := by
  obtain ⟨_, ⟨ξ, w, hξw, hvar⟩, _, hmin⟩ :=
    elfvingTheorem_cOptimalDesign_polarNormBoundary f hf hspan c
  exact ⟨ξ, w, hξw, fun ξ' w' hξw' ↦ hvar ▸ hmin ⟨ξ', w', hξw', rfl⟩⟩

/-- **Carathéodory support bound for Elfving `c`-optimal designs**: on compact spanning models
with `[Nonempty ι]`, there exists a `c`-optimal discrete design supported on at most
`Fintype.card ι` points. -/
theorem exists_isCOptimalDesign_support_card_le [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] (f : X → ι → ℝ) (hf : Continuous f)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) (c : ι → ℝ) :
    ∃ ξ_star : DiscreteDesign X, IsCOptimalDesign c f ξ_star ∧
      ξ_star.support.card ≤ Fintype.card ι := by
  classical
  rcases eq_or_ne c 0 with rfl | hc_ne
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨DiscreteDesign.dirac x₀, ⟨0, by simp, fun ξ' w' _ ↦ by
      simpa [star_trivial] using (infoMatrix_posSemidef f ξ').re_dotProduct_nonneg w'⟩,
      by simpa using Nat.succ_le_of_lt Fintype.card_pos⟩
  · obtain ⟨⟨_, ⟨h, hh_bound, hh_c⟩⟩, _, _, hleast⟩ :=
      elfvingTheorem_cOptimalDesign_polarNormBoundary f hf hspan c
    set ρ := gauge (elfvingSet f) c; set u := ρ⁻¹ • c
    obtain ⟨hρ_pos, _, hu_mem⟩ := gauge_elfvingSet_pos_and_unit_mem hf hspan hc_ne
    obtain ⟨κ₀, _, p₀, z₀, hp₀, hp₀1, hz₀, hz₀_eq⟩ :=
      (mem_convexHull_iff_exists_fintype (R := ℝ)).mp hu_mem
    have hh_u : h ⬝ᵥ u = 1 := by rw [dotProduct_smul, smul_eq_mul, hh_c, inv_mul_cancel₀ hρ_pos.ne']
    let S_face : Set (ι → ℝ) := (Set.range f ∪ Set.range (fun x ↦ -f x)) ∩ {v | h ⬝ᵥ v = 1}
    have hu_face : u ∈ convexHull ℝ S_face := by
      let t₀ : Finset κ₀ := Finset.univ.filter (fun k ↦ p₀ k ≠ 0)
      have hsum_t₀ : ∑ k ∈ t₀, p₀ k = 1 := hp₀1 ▸
        Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun k _ hk ↦ by simpa [t₀] using hk
      have hz_t₀ : ∑ k ∈ t₀, p₀ k • z₀ k = u := by
        rw [show u = (gauge (elfvingSet f) c)⁻¹ • c from rfl, ← hz₀_eq]
        exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun k _ hk ↦ by
          simp [show p₀ k = 0 by simpa [t₀] using hk]
      rw [← hz_t₀]
      refine (convex_convexHull ℝ S_face).sum_mem (fun k _ ↦ hp₀ k) hsum_t₀ fun k hk ↦
        subset_convexHull ℝ S_face ⟨hz₀ k, ?_⟩
      change h ⬝ᵥ z₀ k = 1
      linarith [(mul_eq_zero.mp (polar_face_match hh_bound hh_u hp₀ hp₀1 hz₀ hz₀_eq k)).resolve_left
        (Finset.mem_filter.mp hk).2]
    obtain ⟨κ, _, z, p, hz_mem, hz_indep, hp_pos, hp1, hz_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hu_face
    have hκ_ne : Nonempty κ := by by_contra hne; have _ := not_nonempty_iff.mp hne; simp at hp1
    obtain ⟨k₀⟩ := hκ_ne
    let φ : (ι → ℝ) →ₗ[ℝ] ℝ :=
      ⟨⟨fun v ↦ h ⬝ᵥ v, fun u v ↦ dotProduct_add h u v⟩, fun r v ↦ dotProduct_smul r h v⟩
    have hφ_surj : Function.Surjective φ := fun r ↦ by
      have hne0 : h ≠ 0 := fun h0 ↦ by rw [h0, zero_dotProduct] at hh_c; linarith
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne0; refine ⟨(r / h i₀) • Pi.single i₀ 1, ?_⟩
      change h ⬝ᵥ ((r / h i₀) • Pi.single i₀ (1 : ℝ)) = r
      rw [dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one, div_mul_cancel₀ r hi₀]
    have hker_dim : Module.finrank ℝ (LinearMap.ker φ) + 1 = Fintype.card ι := by
      have hrank := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
        Module.finrank_fintype_fun_eq_card] at hrank; omega
    have hsub_li := (affineIndependent_iff_linearIndependent_vsub ℝ z k₀).mp hz_indep
    have hsub_le : Fintype.card {k : κ // k ≠ k₀} ≤ Module.finrank ℝ (LinearMap.ker φ) := by
      let z' : {k : κ // k ≠ k₀} → LinearMap.ker φ := fun k ↦ ⟨z k.1 - z k₀, by
        rw [LinearMap.mem_ker]; change h ⬝ᵥ (z k.1 - z k₀) = 0
        rw [dotProduct_sub, (hz_mem ⟨k.1, rfl⟩).2, (hz_mem ⟨k₀, rfl⟩).2, sub_self]⟩
      have hz'_li : LinearIndependent ℝ z' :=
        LinearIndependent.of_comp (LinearMap.ker φ).subtype hsub_li
      exact hz'_li.fintype_card_le_finrank
    have hκ_le : Fintype.card κ ≤ Fintype.card ι := by
      have hc : Fintype.card {k : κ // k ≠ k₀} =
          Fintype.card κ - Fintype.card {k : κ // k = k₀} :=
        Fintype.card_subtype_compl (fun k : κ ↦ k = k₀)
      have h1 : Fintype.card {k : κ // k = k₀} = 1 := by
        rw [Fintype.card_eq_one_iff]; exact ⟨⟨k₀, rfl⟩, fun ⟨a, ha⟩ ↦ Subtype.ext ha⟩
      have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨k₀⟩; omega
    obtain ⟨ξ_star, hξw, hvar, hsupp_le⟩ := realization_of_polar_face f hρ_pos hh_bound hh_c p z
      (fun k ↦ (hp_pos k).le) hp1 (fun k ↦ (hz_mem ⟨k, rfl⟩).1) hz_eq
    exact ⟨ξ_star, ⟨ρ • h, hξw, fun ξ' w' hw' ↦ hvar ▸ hleast ⟨ξ', w', hw', rfl⟩⟩,
      hsupp_le.trans hκ_le⟩
end ElfvingCOptimal
/-! ### 3. Whittle's Directional-Derivative General Equivalence Theorem -/
section WhittleEquivalence
variable {X ι : Type*}
private lemma line_hasDerivAt [Finite ι] (M₀ M : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) • M₀ + t • M) (M - M₀) 0 := by
  let _ := Fintype.ofFinite ι
  let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  let _ := Matrix.linftyOpNormedSpace (R := ℝ) (m := ι) (n := ι) (α := ℝ)
  rw [show (fun t : ℝ ↦ (1 - t) • M₀ + t • M) = fun t ↦ M₀ + t • (M - M₀) by ext t i j; simp; ring]
  exact HasDerivAt.const_add M₀
    (by simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const (M - M₀))

private lemma inv_mulVec_of_mulVec [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {w c : ι → ℝ} (hw : M *ᵥ w = c) : M⁻¹ *ᵥ c = w := by
  rw [← hw, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), Matrix.one_mulVec]

/-- **Whittle's General Equivalence Theorem (Fréchet directional derivative form)**: for any
concave criterion `Φ` on `{M : Matrix ι ι ℝ | M.PosDef}` differentiable at `infoMatrix f ξ_star`
with `(infoMatrix f ξ_star).PosDef`, global optimality of `ξ_star`, nonpositivity of the Fréchet
directional derivative toward every design `ξ`, and nonpositivity toward every Dirac vertex `f x`
are mutually equivalent. -/
theorem generalEquivalence_frechetDirectional_optimal [Finite ι]
    {Φ : Matrix ι ι ℝ → ℝ} (hconc : ConcaveOn ℝ {M : Matrix ι ι ℝ | M.PosDef} Φ)
    (f : X → ι → ℝ) {ξ_star : DiscreteDesign X} (hpos_star : (infoMatrix f ξ_star).PosDef)
    (hdiff : DifferentiableAt ℝ Φ (infoMatrix f ξ_star)) :
    ((∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
        Φ (infoMatrix f ξ) ≤ Φ (infoMatrix f ξ_star)) ↔
      (∀ ξ : DiscreteDesign X,
        fderiv ℝ Φ (infoMatrix f ξ_star) (infoMatrix f ξ - infoMatrix f ξ_star) ≤ 0)) ∧
    ((∀ ξ : DiscreteDesign X,
        fderiv ℝ Φ (infoMatrix f ξ_star) (infoMatrix f ξ - infoMatrix f ξ_star) ≤ 0) ↔
      (∀ x : X,
        fderiv ℝ Φ (infoMatrix f ξ_star) (elemInfoMatrix (f x) - infoMatrix f ξ_star) ≤ 0)) ∧
    ((∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
        Φ (infoMatrix f ξ) ≤ Φ (infoMatrix f ξ_star)) ↔
      (∀ x : X,
        fderiv ℝ Φ (infoMatrix f ξ_star) (elemInfoMatrix (f x) - infoMatrix f ξ_star) ≤ 0)) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  let _ := Matrix.linftyOpNormedSpace (R := ℝ) (m := ι) (n := ι) (α := ℝ)
  set M₀ := infoMatrix f ξ_star
  have hseg_tendsto : ∀ M : Matrix ι ι ℝ,
      Tendsto (slope (fun t : ℝ ↦ Φ ((1 - t) • M₀ + t • M)) 0) (𝓝[>] 0)
        (𝓝 (fderiv ℝ Φ M₀ (M - M₀))) := fun M ↦
    ((by simpa using hdiff.hasFDerivAt : HasFDerivAt Φ (fderiv ℝ Φ M₀)
        ((1 - (0 : ℝ)) • M₀ + (0 : ℝ) • M)).comp_hasDerivAt 0
      (line_hasDerivAt M₀ M)).tendsto_slope.mono_left
        (nhdsWithin_mono _ fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ (Set.mem_Ioi.mp hx).ne')
  have h12 : (∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef → Φ (infoMatrix f ξ) ≤ Φ M₀) →
      (∀ ξ : DiscreteDesign X, fderiv ℝ Φ M₀ (infoMatrix f ξ - M₀) ≤ 0) := fun h1 ξ ↦ by
    refine le_of_tendsto (hseg_tendsto (infoMatrix f ξ))
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    have hle := h1 (ξ_star.mix ξ ht.1.le ht.2.le) (by
      rw [infoMatrix_mix]
      exact (hpos_star.smul (sub_pos.mpr ht.2)).add_posSemidef
        ((infoMatrix_posSemidef f ξ).smul ht.1.le))
    rw [infoMatrix_mix] at hle
    simp only [slope_def_field, sub_zero, one_smul, zero_smul, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) ht.1.le
  have h23 : (∀ ξ : DiscreteDesign X, fderiv ℝ Φ M₀ (infoMatrix f ξ - M₀) ≤ 0) →
      (∀ x : X, fderiv ℝ Φ M₀ (elemInfoMatrix (f x) - M₀) ≤ 0) := fun h2 x ↦ by
    simpa [infoMatrix_dirac] using h2 (DiscreteDesign.dirac x)
  have h32 : (∀ x : X, fderiv ℝ Φ M₀ (elemInfoMatrix (f x) - M₀) ≤ 0) →
      (∀ ξ : DiscreteDesign X, fderiv ℝ Φ M₀ (infoMatrix f ξ - M₀) ≤ 0) := fun h3 ξ ↦ by
    rw [show infoMatrix f ξ - M₀ = ∑ x ∈ ξ.support, ξ x • (elemInfoMatrix (f x) - M₀) by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← infoMatrix_def, ← Finset.sum_smul, ξ.sum_support_eq_one,
        one_smul], map_sum]
    exact Finset.sum_nonpos fun x _ ↦ by
      rw [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (ξ.apply_nonneg x) (h3 x)
  have h21 : (∀ ξ : DiscreteDesign X, fderiv ℝ Φ M₀ (infoMatrix f ξ - M₀) ≤ 0) →
      (∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef → Φ (infoMatrix f ξ) ≤ Φ M₀) :=
    fun h2 ξ hpos ↦ by
      have hbound : Φ (infoMatrix f ξ) - Φ M₀ ≤ fderiv ℝ Φ M₀ (infoMatrix f ξ - M₀) := by
        refine ge_of_tendsto (hseg_tendsto (infoMatrix f ξ))
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
        have hcv := hconc.2 hpos_star hpos (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
        simp only [smul_eq_mul, slope_def_field, sub_zero, one_smul, zero_smul, add_zero,
          le_div_iff₀ ht.1] at hcv ⊢; linarith
      linarith [h2 ξ]
  exact ⟨⟨h12, h21⟩, ⟨h23, h32⟩, ⟨fun h1 ↦ h23 (h12 h1), fun h3 ↦ h21 (h32 h3)⟩⟩

/-- **`D`-optimality equivalence corollary** derived from
`generalEquivalence_frechetDirectional_optimal` for `Φ(M) = Real.log M.det`. -/
theorem dOptimality_equivalence_of_generalEquivalence [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) {ξ_star : DiscreteDesign X} (hpos_star : (infoMatrix f ξ_star).PosDef) :
    (∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
      Real.log (infoMatrix f ξ).det ≤ Real.log (infoMatrix f ξ_star).det) ↔
    (∀ x : X, f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x) ≤ Fintype.card ι) :=
  ((generalEquivalence_frechetDirectional_optimal Matrix.concaveOn_log_det_posDef f
    hpos_star (Matrix.hasFDerivAt_log_det_of_posDef hpos_star).differentiableAt).2.2).trans
    (forall_congr' fun x ↦ by
      rw [Matrix.fderiv_log_det_apply_of_posDef hpos_star,
        Matrix.trace_inv_mul_sub_self hpos_star.det_pos.ne',
        ProbabilityTheory.trace_mul_elemInfoMatrix, sub_nonpos])

private lemma differentiableAt_neg_trace_inv [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    DifferentiableAt ℝ (fun M : Matrix ι ι ℝ ↦ -M⁻¹.trace) A := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  let _ := Matrix.linftyOpNormedSpace (R := ℝ) (m := ι) (n := ι) (α := ℝ)
  let e : ι → ι → (Matrix ι ι ℝ →L[ℝ] ℝ) := fun r c ↦
    ⟨⟨⟨fun M ↦ M r c, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      (continuous_apply c).comp (continuous_apply r)⟩
  have hentry : ∀ (i k l : ι), Differentiable ℝ
      (fun M : Matrix ι ι ℝ ↦ (M.updateRow i (Pi.single i 1)) k l) := fun i k l ↦ by
    by_cases hk : k = i
    · simp [Matrix.updateRow_apply, hk]
    · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]; exact (e k l).differentiable
  have hdiff_adj : Differentiable ℝ
      (fun M : Matrix ι ι ℝ ↦ ∑ i : ι, (M.updateRow i (Pi.single i 1)).det) :=
    Differentiable.fun_sum fun i _ ↦ by
      simp only [Matrix.det_apply']
      exact Differentiable.fun_sum fun σ _ ↦ Differentiable.const_mul (fun M ↦
        (HasFDerivAt.finsetProd fun k _ ↦ (hentry i (σ k) k M).hasFDerivAt).differentiableAt) _
  have hdetA := (Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hA.det_pos.ne')).differentiableAt
  have heq : (fun M : Matrix ι ι ℝ ↦ -M⁻¹.trace) =ᶠ[𝓝 A]
      fun M ↦ -((M.det)⁻¹ * ∑ i : ι, (M.updateRow i (Pi.single i 1)).det) := by
    filter_upwards [(isOpen_ne.preimage continuous_id.matrix_det).mem_nhds hA.det_pos.ne'] with M _
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.trace_smul, smul_eq_mul]
    congr 2; rw [Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa [Matrix.diag] using Matrix.adjugate_apply M i i
  exact ((hdetA.inv hA.det_pos.ne').mul hdiff_adj.differentiableAt).neg.congr_of_eventuallyEq heq

/-- **`A`-optimality equivalence corollary** derived from
`generalEquivalence_frechetDirectional_optimal` for `Φ(M) = -M⁻¹.trace` (and matching
`IsLocallyAOptimal`). -/
theorem aOptimality_equivalence_of_generalEquivalence [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) {ξ_star : DiscreteDesign X} (hpos_star : (infoMatrix f ξ_star).PosDef) :
    (IsLocallyAOptimal f ξ_star ↔
      ∀ x : X, f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x)) ≤
        (infoMatrix f ξ_star)⁻¹.trace) ∧
    ((∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
        (infoMatrix f ξ_star)⁻¹.trace ≤ (infoMatrix f ξ)⁻¹.trace) ↔
      ∀ x : X, f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x)) ≤
        (infoMatrix f ξ_star)⁻¹.trace) := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  let _ := Matrix.linftyOpNormedSpace (R := ℝ) (m := ι) (n := ι) (α := ℝ)
  set M₀ := infoMatrix f ξ_star; have hdiff := differentiableAt_neg_trace_inv hpos_star
  have heq := (generalEquivalence_frechetDirectional_optimal (Matrix.convexOn_trace_inv_posDef.neg)
    f hpos_star hdiff).2.2
  have hmain : (∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
      M₀⁻¹.trace ≤ (infoMatrix f ξ)⁻¹.trace) ↔
      ∀ x : X, f x ⬝ᵥ (M₀⁻¹ *ᵥ (M₀⁻¹ *ᵥ f x)) ≤ M₀⁻¹.trace := by
    refine (forall₂_congr fun _ _ ↦ neg_le_neg_iff.symm).trans
      (heq.trans (forall_congr' fun x ↦ ?_))
    have hcomp := (by simpa using hdiff.hasFDerivAt :
      HasFDerivAt (fun M : Matrix ι ι ℝ ↦ -M⁻¹.trace)
        (fderiv ℝ (fun M : Matrix ι ι ℝ ↦ -M⁻¹.trace) M₀)
        ((1 - (0 : ℝ)) • M₀ + (0 : ℝ) • elemInfoMatrix (f x))).comp_hasDerivAt 0
      (line_hasDerivAt M₀ (elemInfoMatrix (f x)))
    have hfd := hcomp.unique (hpos_star.hasDerivAt_trace_inv_segment (elemInfoMatrix (f x))).neg
    rw [neg_neg] at hfd
    have htr : (M₀⁻¹ * (elemInfoMatrix (f x) - M₀) * M₀⁻¹).trace =
        f x ⬝ᵥ (M₀⁻¹ *ᵥ (M₀⁻¹ *ᵥ f x)) - M₀⁻¹.trace := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_cycle,
        trace_mul_elemInfoMatrix, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos_star.det_pos.ne'), Matrix.one_mul]
    have hfd' : (fderiv ℝ (-fun A : Matrix ι ι ℝ ↦ A⁻¹.trace) (infoMatrix f ξ_star))
        (elemInfoMatrix (f x) - infoMatrix f ξ_star) =
        (M₀⁻¹ * (elemInfoMatrix (f x) - M₀) * M₀⁻¹).trace := by convert hfd
    rw [hfd', htr, sub_nonpos]
  exact ⟨(isLocallyAOptimal_iff f ξ_star).trans (by simp [hpos_star, M₀, hmain]), hmain⟩

/-- **`T`-optimality equivalence corollary** derived from
`generalEquivalence_frechetDirectional_optimal` for `Φ(M) = M.trace`. -/
theorem tOptimality_equivalence_of_generalEquivalence [Fintype ι]
    (f : X → ι → ℝ) {ξ_star : DiscreteDesign X} (hpos_star : (infoMatrix f ξ_star).PosDef) :
    (∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
      (infoMatrix f ξ).trace ≤ (infoMatrix f ξ_star).trace) ↔
    (∀ x : X, f x ⬝ᵥ f x ≤ (infoMatrix f ξ_star).trace) := by
  let T : Matrix ι ι ℝ →L[ℝ] ℝ := ⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩
  have hconc : ConcaveOn ℝ {M : Matrix ι ι ℝ | M.PosDef} (fun M : Matrix ι ι ℝ ↦ M.trace) :=
    ⟨TauCeti.convex_setOfPred_posDef, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]⟩
  refine ((generalEquivalence_frechetDirectional_optimal hconc f hpos_star
    T.differentiableAt).2.2).trans (forall_congr' fun x ↦ ?_)
  have hfderiv : fderiv ℝ (fun M : Matrix ι ι ℝ ↦ M.trace) (infoMatrix f ξ_star) = T :=
    T.hasFDerivAt.fderiv
  rw [hfderiv]; change (elemInfoMatrix (f x) - infoMatrix f ξ_star).trace ≤ 0 ↔ _
  rw [Matrix.trace_sub, sub_nonpos, show (elemInfoMatrix (f x)).trace = f x ⬝ᵥ f x by
    simp [elemInfoMatrix_apply, Matrix.trace, dotProduct]]
end WhittleEquivalence
/-! ### 4. Non-Degenerate Witnesses and Chebyshev Extrapolation -/
section OptimalDesignWitnesses
private lemma quad3_posDef {X : Type*} (f : X → Fin 3 → ℝ) (ξ : DiscreteDesign X)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hquad : ∀ v : Fin 3 → ℝ, v ⬝ᵥ (infoMatrix f ξ *ᵥ v) =
      a * (v 0 - v 1 + v 2) ^ 2 + b * v 0 ^ 2 + c * (v 0 + v 1 + v 2) ^ 2) :
    (infoMatrix f ξ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨infoMatrix_isHermitian f ξ, fun v hv ↦ ?_⟩
  rw [star_trivial, hquad v]; by_contra hle; push Not at hle
  have hsqz : ∀ x y : ℝ, 0 < x → x * y ^ 2 = 0 → y = 0 :=
    fun _ _ hx h ↦ sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hx.ne')
  have ha0 : 0 ≤ a * (v 0 - v 1 + v 2) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have hb0 : 0 ≤ b * v 0 ^ 2 := mul_nonneg hb.le (sq_nonneg _)
  have hc0 : 0 ≤ c * (v 0 + v 1 + v 2) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have h0 : v 0 = 0 := hsqz b (v 0) hb (by linarith)
  have hm := hsqz a _ ha (by linarith : a * (v 0 - v 1 + v 2) ^ 2 = 0)
  have hp := hsqz c _ hc (by linarith : c * (v 0 + v 1 + v 2) ^ 2 = 0)
  exact hv (by ext i; fin_cases i <;> simp <;> linarith)

-- Non-vacuity witness for `pukelsheimPhiP` showing exact values, strict ordering
-- `Φ_{-1} < Φ_0 < Φ_1`, and strict concavity of `pukelsheimPhiP 0` on `Fin 2` diagonal matrices.
private theorem pukelsheimPhiP_strictOrdering_and_concavity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    A.PosDef ∧ B.PosDef ∧ pukelsheimPhiP (-1) A = 8 / 5 ∧ pukelsheimPhiP 0 A = 2 ∧
      pukelsheimPhiP 1 A = 5 / 2 ∧ pukelsheimPhiP 0 B = 2 ∧
      (1 / 2 : ℝ) * pukelsheimPhiP 0 A + (1 / 2 : ℝ) * pukelsheimPhiP 0 B = 2 ∧
      pukelsheimPhiP 0 ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) = 5 / 2 ∧
      pukelsheimPhiP (-1) A < pukelsheimPhiP 0 A ∧ pukelsheimPhiP 0 A < pukelsheimPhiP 1 A ∧
      (1 / 2 : ℝ) * pukelsheimPhiP 0 A + (1 / 2 : ℝ) * pukelsheimPhiP 0 B <
        pukelsheimPhiP 0 ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) := by
  intro A B
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hPhi_neg1 : pukelsheimPhiP (-1) A = 8 / 5 := by
    rw [pukelsheimPhiP_neg_one_eq_trace_inv hA, show A⁻¹ = Matrix.diagonal ![1, (4 : ℝ)⁻¹] from
      Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A])]
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  have hphi0_eq : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det = 4 → pukelsheimPhiP 0 M = 2 :=
    fun M hd ↦ by
      rw [pukelsheimPhiP_zero, hd, show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num,
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
  have hPhi_0A := hphi0_eq A (by simp [A]); have hPhi_0B := hphi0_eq B (by simp [B])
  have hPhi_1 : pukelsheimPhiP 1 A = 5 / 2 := by
    rw [pukelsheimPhiP_one_eq_trace hA.posSemidef]
    simp [A, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hPhi_mid : pukelsheimPhiP 0 ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) = 5 / 2 := by
    rw [show (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B],
      pukelsheimPhiP_smul 0 Matrix.PosDef.one (by norm_num), pukelsheimPhiP_one, mul_one]
  refine ⟨hA, hB, hPhi_neg1, hPhi_0A, hPhi_1, hPhi_0B, by linarith, hPhi_mid,
    ?_, ?_, ?_⟩ <;> linarith

-- Chebyshev Extrapolation `c`-Optimality Witness: for quadratic regression
-- `f(x) = (1, x, x^2)` on `[-1, 1]` and any extrapolation point `x₀ > 1` with `c = (1, x₀, x₀^2)`,
-- the 3-point Chebyshev design `ξ_opt` on `{-1, 0, 1}` has positive-definite information matrix,
-- achieves exact Elfving gauge `2 * x₀ ^ 2 - 1` (`T₂(x₀)`), achieves minimum `c`-variance
-- `(2 * x₀ ^ 2 - 1) ^ 2`, and strictly beats the uniform design `ξ_unif` on `{-1, 0, 1}`.
private theorem chebyshevNodes_cOptimalExtrap_witness {x₀ : ℝ} (hx₀ : 1 < x₀) :
    let f : Set.Icc (-1 : ℝ) 1 → Fin 3 → ℝ := fun x ↦ ![1, (x : ℝ), (x : ℝ) ^ 2]
    let c : Fin 3 → ℝ := ![1, x₀, x₀ ^ 2]
    let xNeg : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
    let xZero : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    let xPos : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
    ∃ ξ_opt ξ_unif : DiscreteDesign (Set.Icc (-1 : ℝ) 1),
      (infoMatrix f ξ_opt).PosDef ∧ ξ_opt.support = {xNeg, xZero, xPos} ∧
      ξ_opt xNeg = (x₀ ^ 2 - x₀) / (2 * (2 * x₀ ^ 2 - 1)) ∧
      ξ_opt xZero = (x₀ ^ 2 - 1) / (2 * x₀ ^ 2 - 1) ∧
      ξ_opt xPos = (x₀ ^ 2 + x₀) / (2 * (2 * x₀ ^ 2 - 1)) ∧
      gauge (elfvingSet f) c = 2 * x₀ ^ 2 - 1 ∧ IsCOptimalDesign c f ξ_opt ∧
      c ⬝ᵥ ((infoMatrix f ξ_opt)⁻¹ *ᵥ c) = (2 * x₀ ^ 2 - 1) ^ 2 ∧
      (infoMatrix f ξ_unif).PosDef ∧ ξ_unif.support = {xNeg, xZero, xPos} ∧
      ξ_unif xNeg = 1 / 3 ∧ ξ_unif xZero = 1 / 3 ∧ ξ_unif xPos = 1 / 3 ∧
      c ⬝ᵥ ((infoMatrix f ξ_opt)⁻¹ *ᵥ c) < c ⬝ᵥ ((infoMatrix f ξ_unif)⁻¹ *ᵥ c) ∧
      ¬ IsCOptimalDesign c f ξ_unif := by
  classical
  intro f c xNeg xZero xPos; set D : ℝ := 2 * x₀ ^ 2 - 1; have hD : 0 < D := by nlinarith
  let nodes : Fin 3 → Set.Icc (-1 : ℝ) 1 := ![xNeg, xZero, xPos]
  let p : Fin 3 → ℝ := ![(x₀ ^ 2 - x₀) / (2 * D), (x₀ ^ 2 - 1) / D, (x₀ ^ 2 + x₀) / (2 * D)]
  have hp_pos : ∀ i : Fin 3, 0 < p i := fun i ↦ by
    fin_cases i <;> dsimp [p] <;> exact div_pos (by nlinarith) (by linarith)
  have hp1 : ∑ i : Fin 3, p i = 1 := by simp [Fin.sum_univ_three, p]; field_simp [hD.ne']; ring
  let ξ_opt := DiscreteDesign.finsetComb Finset.univ p (fun i ↦ DiscreteDesign.dirac (nodes i))
    (fun i _ ↦ (hp_pos i).le) hp1
  let ξ_unif := DiscreteDesign.empiricalFin (by norm_num : 0 < 3) nodes
  have hne01 : xNeg ≠ xZero := fun h ↦ by linarith [congrArg Subtype.val h]
  have hne02 : xNeg ≠ xPos := fun h ↦ by linarith [congrArg Subtype.val h]
  have hne12 : xZero ≠ xPos := fun h ↦ by linarith [congrArg Subtype.val h]
  have hξ_eq : ∀ i : Fin 3, ξ_opt (nodes i) = p i := fun i ↦ by
    fin_cases i <;> simp [ξ_opt, DiscreteDesign.finsetComb_apply, Fin.sum_univ_three, nodes,
      hne01, hne01.symm, hne02, hne02.symm, hne12, hne12.symm]
  have hξu_eq : ∀ i : Fin 3, ξ_unif (nodes i) = 1 / 3 := fun i ↦ by
    fin_cases i <;> simp [ξ_unif, DiscreteDesign.empiricalFin_apply, Fin.sum_univ_three, nodes,
      hne01, hne01.symm, hne02, hne02.symm, hne12, hne12.symm]
  have hsupp_unif : ξ_unif.support = {xNeg, xZero, xPos} := by
    rw [DiscreteDesign.empiricalFin_support]; ext y; simp [nodes, Fin.exists_fin_succ]; tauto
  have hsupp : ξ_opt.support = {xNeg, xZero, xPos} := by
    ext y; simp only [DiscreteDesign.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · rw [DiscreteDesign.finsetComb_apply] at hy
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      have hyi : y = nodes i := by
        by_contra hne; exact right_ne_zero_of_mul hi (DiscreteDesign.dirac_apply_ne (Ne.symm hne))
      fin_cases i <;> simp_all [nodes]
    · rintro (rfl | rfl | rfl) <;> [exact hξ_eq 0 ▸ (hp_pos 0).ne';
        exact hξ_eq 1 ▸ (hp_pos 1).ne'; exact hξ_eq 2 ▸ (hp_pos 2).ne']
  have hM_opt : infoMatrix f ξ_opt = ∑ i : Fin 3, p i • elemInfoMatrix (f (nodes i)) := by
    rw [infoMatrix_finsetComb]; exact Finset.sum_congr rfl fun i _ ↦ by rw [infoMatrix_dirac]
  have hM_unif : infoMatrix f ξ_unif = (3 : ℝ)⁻¹ • ∑ i : Fin 3, elemInfoMatrix (f (nodes i)) := by
    simpa [ξ_unif] using infoMatrix_empiricalFin (by norm_num : 0 < 3) f nodes
  have hpos_opt : (infoMatrix f ξ_opt).PosDef :=
    quad3_posDef f ξ_opt (p 0) (p 1) (p 2) (hp_pos 0) (hp_pos 1) (hp_pos 2) fun v ↦ by
      rw [hM_opt, Matrix.sum_mulVec, dotProduct_sum]; simp [Fin.sum_univ_three,
        Matrix.smul_mulVec, elemInfoMatrix_mulVec, nodes, f, xNeg, xZero, xPos, dotProduct]; ring
  have hpos_unif : (infoMatrix f ξ_unif).PosDef :=
    quad3_posDef f ξ_unif 3⁻¹ 3⁻¹ 3⁻¹ (by norm_num) (by norm_num) (by norm_num) fun v ↦ by
      rw [hM_unif, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
        dotProduct_sum]
      simp [Fin.sum_univ_three, elemInfoMatrix_mulVec, nodes, f, xNeg, xZero, xPos, dotProduct]
      ring
  let h : Fin 3 → ℝ := ![-1, 0, 2]; let ε : Fin 3 → ℝ := ![1, -1, 1]
  have hh_bound : ∀ x : Set.Icc (-1 : ℝ) 1, |h ⬝ᵥ f x| ≤ 1 := fun x ↦ by
    rw [show h ⬝ᵥ f x = -1 + 2 * (x : ℝ) ^ 2 by simp [h, f, dotProduct, Fin.sum_univ_three], abs_le]
    have hx2 : (x : ℝ) ^ 2 ≤ 1 := by nlinarith [x.2.1, x.2.2]
    exact ⟨by nlinarith [sq_nonneg (x : ℝ)], by nlinarith⟩
  have hh_c : h ⬝ᵥ c = D := by simp [h, c, dotProduct, Fin.sum_univ_three, D]; ring
  have hmem_E : D⁻¹ • c ∈ elfvingSet f := by
    rw [show D⁻¹ • c = ∑ i : Fin 3, p i • (ε i • f (nodes i)) by
      ext j; fin_cases j <;> simp [Fin.sum_univ_three, p, ε, nodes, f, c, xNeg, xZero, xPos] <;>
        field_simp [hD.ne'] <;> ring]
    refine (convex_elfvingSet f).sum_mem (fun i _ ↦ (hp_pos i).le) hp1 fun i _ ↦ ?_
    fin_cases i <;> [simpa [ε] using mem_elfvingSet_of_mem f (nodes 0);
      simpa [ε] using neg_mem_elfvingSet_of_mem f (nodes 1);
      simpa [ε] using mem_elfvingSet_of_mem f (nodes 2)]
  have hgauge_eq : gauge (elfvingSet f) c = D := le_antisymm (gauge_le_of_mem hD.le
    ((Set.mem_smul_set_iff_inv_smul_mem₀ hD.ne' (elfvingSet f) c).mpr hmem_E)) (by
      rw [gauge_def]; refine le_csInf ⟨D, hD, (Set.mem_smul_set_iff_inv_smul_mem₀ hD.ne'
        (elfvingSet f) c).mpr hmem_E⟩ fun r ⟨hr0, v, hv, hrv⟩ ↦ ?_
      have hbd := (abs_le.mp (abs_dotProduct_le_one_of_mem_elfvingSet hh_bound hv)).2
      change r • v = c at hrv; rw [← hh_c, ← hrv, dotProduct_smul, smul_eq_mul]
      nlinarith [Set.mem_Ioi.mp hr0])
  have hw_opt : infoMatrix f ξ_opt *ᵥ (D • h) = c := by
    rw [hM_opt, Matrix.sum_mulVec]; ext j; fin_cases j <;> simp [Fin.sum_univ_three,
      Matrix.smul_mulVec, elemInfoMatrix_mulVec, nodes, f, p, h, c, xNeg, xZero, xPos] <;>
      field_simp [hD.ne'] <;> ring
  have hvar_opt : (D • h) ⬝ᵥ (infoMatrix f ξ_opt *ᵥ (D • h)) = D ^ 2 := by
    rw [hw_opt, smul_dotProduct, smul_eq_mul, hh_c, sq]
  have hcopt : IsCOptimalDesign c f ξ_opt := ⟨D • h, hw_opt, fun ξ' w' hw' ↦ by
    rw [hvar_opt, ← hgauge_eq]; exact gauge_elfvingSet_sq_le_quadForm f hw'⟩
  have hinv_opt : c ⬝ᵥ ((infoMatrix f ξ_opt)⁻¹ *ᵥ c) = D ^ 2 := by
    rw [inv_mulVec_of_mulVec hpos_opt hw_opt, dotProduct_comm, ← hvar_opt, hw_opt]
  let w_unif : Fin 3 → ℝ := ![3 - 3 * x₀ ^ 2, (3 / 2 : ℝ) * x₀, (9 / 2 : ℝ) * x₀ ^ 2 - 3]
  have hw_unif : infoMatrix f ξ_unif *ᵥ w_unif = c := by
    rw [hM_unif, Matrix.smul_mulVec, Matrix.sum_mulVec]; ext j; fin_cases j <;>
      simp [Fin.sum_univ_three, elemInfoMatrix_mulVec, nodes, f, c, w_unif, xNeg, xZero, xPos,
        dotProduct] <;> ring
  have hinv_unif : c ⬝ᵥ ((infoMatrix f ξ_unif)⁻¹ *ᵥ c) =
      (9 / 2 : ℝ) * x₀ ^ 4 - (9 / 2 : ℝ) * x₀ ^ 2 + 3 := by
    rw [inv_mulVec_of_mulVec hpos_unif hw_unif]
    simp [c, w_unif, dotProduct, Fin.sum_univ_three]; ring
  have hlt_unif : c ⬝ᵥ ((infoMatrix f ξ_opt)⁻¹ *ᵥ c) < c ⬝ᵥ ((infoMatrix f ξ_unif)⁻¹ *ᵥ c) := by
    rw [hinv_opt, hinv_unif]; dsimp [D]; nlinarith [sq_nonneg (x₀ ^ 2 - 1 / 2)]
  exact ⟨ξ_opt, ξ_unif, hpos_opt, hsupp, hξ_eq 0, hξ_eq 1, hξ_eq 2, hgauge_eq, hcopt, hinv_opt,
    hpos_unif, hsupp_unif, hξu_eq 0, hξu_eq 1, hξu_eq 2, hlt_unif, fun hu ↦
    absurd (hu.c_dotProduct_inv_le hpos_unif ξ_opt hpos_opt) (not_le.mpr hlt_unif)⟩
end OptimalDesignWitnesses
end PaperLib.Statistics.ExperimentalDesign
