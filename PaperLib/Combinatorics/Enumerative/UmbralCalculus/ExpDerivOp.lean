/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.EntireOperators.PolyInverse
public import PaperLib.Analysis.Fourier.GeneralizedHeatKernel
public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Probability.GaussianConvolution.HermiteHeat
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Exponential Polynomial Differential Operators and Generalized Heat-Kernel Action

This module defines the locally nilpotent exponential polynomial differential operator
`PaperLib.Polynomial.expPolyDerivOp W = exp(W(∂))` on `Polynomial ℂ`, relates it to formal umbral
operators `PaperLib.PowerSeries.umbralAct`, and proves the generalized heat-kernel integral
identity
`(expPolyDerivOp w P).eval x = ∫ y, Fourier.genHeatKernel1D w (x - y) * P.eval y` for every
univariate rapid-decay symbol `w : Polynomial ℂ` (specializing at `w = t • X^2` to the standard
heat kernel `TauCeti.heatKernel (E := ℝ)`), under standard Lean axioms:

1. `PaperLib.Polynomial.polyDerivOp` and `PaperLib.Polynomial.degree_polyDerivOp_lt`: evaluation
   of `W` at `Polynomial.derivative`, strictly lowering degree when `W.coeff 0 = 0`.
2. `PaperLib.Polynomial.expPolyDerivOp`, `PaperLib.Polynomial.expPolyDerivOp_add`,
   `PaperLib.Polynomial.expPolyDerivOp_eq_umbralAct`: semigroup law and exact identification with
   `PaperLib.PowerSeries.umbralAct` of the formal exponential composition
   `exp(W.coeff 0) • exp(W₀)`.
3. `PaperLib.Polynomial.eval_expPolyDerivOp_smul_X_sq_eq_integral_heatKernel` and
   `PaperLib.Polynomial.eval_expPolyDerivOp_eq_integral_genHeatKernel1D`: exact bridges to
   standard and generalized 1D heat kernels.

## Main declarations

* `PaperLib.Polynomial.polyDerivOp`, `PaperLib.Polynomial.polyDerivOp_def`,
  `PaperLib.Polynomial.degree_polyDerivOp_lt`.
* `PaperLib.Polynomial.expPolyDerivOp`, `PaperLib.Polynomial.expPolyDerivOp_def`,
  `PaperLib.Polynomial.expPolyDerivOp_eq_seriesPolyEval`,
  `PaperLib.Polynomial.expPolyDerivOp_eq_cexp_smul`,
  `PaperLib.Polynomial.expPolyDerivOp_zero`, `PaperLib.Polynomial.expPolyDerivOp_C`,
  `PaperLib.Polynomial.expPolyDerivOp_add`, `PaperLib.Polynomial.expPolyDerivOp_smul_X_sq`,
  `PaperLib.Polynomial.expPolyDerivOp_eq_umbralAct`.
* `PaperLib.Polynomial.eval_expPolyDerivOp_smul_X_sq_eq_integral_heatKernel`,
  `PaperLib.Polynomial.eval_expPolyDerivOp_eq_integral_genHeatKernel1D`.

## References

* G.-C. Rota, D. Kahaner, and A. Odlyzko, *On the foundations of combinatorial theory. VIII.
  Finite operator calculus*, J. Math. Anal. Appl. **42** (1973), 684–760.
  `doi:10.1016/0022-247X(73)90172-8`
* S. Roman, *The theory of the umbral calculus. I*, J. Math. Anal. Appl. **87** (1982), 58–115.
  `doi:10.1016/0022-247X(82)90154-8`
* S. Roman, *The theory of the umbral calculus II*, J. Math. Anal. Appl. **89** (1982), 290–314.
  `doi:10.1016/0022-247X(82)90103-2`
* H. S. Wilf, *generatingfunctionology*, 2nd ed., Academic Press, 1994.
  `doi:10.1016/C2009-0-02369-1`
* I. M. Gessel, *Applications of the classical umbral calculus*, Algebra Universalis **49** (2003),
  397–434. `doi:10.1007/s00012-003-1813-5`
* F. A. Costabile, *Modern Umbral Calculus*, De Gruyter, 2019.
  `doi:10.1515/9783110652925`
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped BigOperators ContDiff ENNReal FourierTransform Nat NNReal

namespace PaperLib.Polynomial

open _root_.Polynomial

section ExpPolyDerivOp

/-- The polynomial differential operator `W(∂) = aeval Polynomial.derivative W` on `ℂ[X]`. -/
noncomputable def polyDerivOp (W : Polynomial ℂ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  aeval (derivative : Module.End ℂ (Polynomial ℂ)) W

/-- Definitional unfolding of `PaperLib.Polynomial.polyDerivOp`. -/
theorem polyDerivOp_def (W : Polynomial ℂ) :
    polyDerivOp W = aeval (derivative : Module.End ℂ (Polynomial ℂ)) W := by rfl

private lemma derivative_end_pow (k : ℕ) (P : Polynomial ℂ) :
    ((derivative : Module.End ℂ (Polynomial ℂ)) ^ k) P = derivative^[k] P := by
  induction k generalizing P with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']

private lemma degree_derivative_iterate_lt {P : Polynomial ℂ} (hP : P ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) : (derivative^[k] P).degree < P.degree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing P with
  | zero => simpa using degree_derivative_lt hP
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 by omega, Function.iterate_succ_apply']
    exact degree_derivative_le.trans_lt (ih hP (by omega))

/-- When `W.coeff 0 = 0`, `polyDerivOp W` strictly lowers polynomial degree. -/
theorem degree_polyDerivOp_lt {W : Polynomial ℂ} (hW : W.coeff 0 = 0) {P : Polynomial ℂ}
    (hP : P ≠ 0) : (polyDerivOp W P).degree < P.degree := by
  have hsum : W = ∑ k ∈ Finset.Ico 1 (W.natDegree + 1), C (W.coeff k) * X ^ k := by
    conv_lhs => rw [as_sum_range' W (W.natDegree + 1) (Nat.lt_succ_self _)]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
    simp [hW, ← C_mul_X_pow_eq_monomial]
  have hop : polyDerivOp W P = ∑ k ∈ Finset.Ico 1 (W.natDegree + 1),
      W.coeff k • derivative^[k] P := by
    rw [polyDerivOp_def]; conv_lhs => rw [hsum]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply, derivative_end_pow]
  rw [hop]
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hP))]
  intro k hk
  exact (degree_smul_le _ _).trans_lt
    (degree_derivative_iterate_lt hP (Finset.mem_Ico.mp hk).1)

/-- The exponential differential operator `exp (W(∂))` on `Polynomial ℂ`, defined via
`TauCeti.HolomorphicFunctions.seriesPolyEval` at `PowerSeries.exp ℂ` for `W - C (W.coeff 0)`
scaled by `Complex.exp (W.coeff 0)`. -/
noncomputable def expPolyDerivOp (W : Polynomial ℂ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  Complex.exp (W.coeff 0) •
    TauCeti.HolomorphicFunctions.seriesPolyEval (polyDerivOp (W - C (W.coeff 0)))
      (fun _ hP ↦ degree_polyDerivOp_lt (by simp) hP) (PowerSeries.exp ℂ)

/-- Definitional unfolding of `PaperLib.Polynomial.expPolyDerivOp`. -/
theorem expPolyDerivOp_def (W : Polynomial ℂ) :
    expPolyDerivOp W = Complex.exp (W.coeff 0) •
      TauCeti.HolomorphicFunctions.seriesPolyEval (polyDerivOp (W - C (W.coeff 0)))
        (fun _ hP ↦ degree_polyDerivOp_lt (by simp) hP) (PowerSeries.exp ℂ) := by rfl

/-- When `W.coeff 0 = 0`, `expPolyDerivOp W` reduces directly to `seriesPolyEval`. -/
theorem expPolyDerivOp_eq_seriesPolyEval {W : Polynomial ℂ} (hW : W.coeff 0 = 0) :
    expPolyDerivOp W = TauCeti.HolomorphicFunctions.seriesPolyEval (polyDerivOp W)
      (fun _ hP ↦ degree_polyDerivOp_lt hW hP) (PowerSeries.exp ℂ) := by
  simp [expPolyDerivOp_def, hW]

/-- Factorization `expPolyDerivOp W = exp (W.coeff 0) • expPolyDerivOp (W - C (W.coeff 0))`. -/
theorem expPolyDerivOp_eq_cexp_smul (W : Polynomial ℂ) :
    expPolyDerivOp W = Complex.exp (W.coeff 0) • expPolyDerivOp (W - C (W.coeff 0)) := by
  rw [expPolyDerivOp_def, expPolyDerivOp_eq_seriesPolyEval (by simp)]

/-- `expPolyDerivOp 0 = LinearMap.id`. -/
@[simp]
theorem expPolyDerivOp_zero : expPolyDerivOp 0 = LinearMap.id := by
  refine LinearMap.ext fun P ↦ ?_
  have hpoly : polyDerivOp 0 = 0 := by simp [polyDerivOp_def]
  rw [expPolyDerivOp_eq_seriesPolyEval (by simp : (0 : Polynomial ℂ).coeff 0 = 0),
    TauCeti.HolomorphicFunctions.seriesPolyEval_eq_sum_of_natDegree_le _ _ _ le_rfl,
    Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hpoly, zero_pow hk]) (fun h ↦ by simp at h)]
  simp

/-- `expPolyDerivOp (Polynomial.C c) = Complex.exp c • LinearMap.id`. -/
@[simp]
theorem expPolyDerivOp_C (c : ℂ) :
    expPolyDerivOp (C c) = Complex.exp c • LinearMap.id := by
  refine LinearMap.ext fun P ↦ ?_
  have h0 : polyDerivOp (0 : Polynomial ℂ) = 0 := by simp [polyDerivOp_def]
  rw [expPolyDerivOp_def, LinearMap.smul_apply]
  simp only [coeff_C_zero, sub_self]
  rw [TauCeti.HolomorphicFunctions.seriesPolyEval_eq_sum_of_natDegree_le _ _ _ le_rfl,
    Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [h0, zero_pow hk]) (fun h ↦ by simp at h)]
  simp

private lemma natDegree_add_le_of_degree_lt {H : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ}
    (hH : ∀ q : Polynomial ℂ, q ≠ 0 → (H q).degree < q.degree) (j : ℕ) (p : Polynomial ℂ) :
    (H ^ j) p = 0 ∨ ((H ^ j) p).natDegree + j ≤ p.natDegree := by
  induction j with
  | zero => exact Or.inr (by simp)
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    rcases ih with h0 | hdeg
    · exact Or.inl (by simp [h0])
    · by_cases hcur : H ((H ^ j) p) = 0
      · exact Or.inl hcur
      · have hne : (H ^ j) p ≠ 0 := fun hz ↦ hcur (by simp [hz])
        exact Or.inr (by have := natDegree_lt_natDegree hcur (hH _ hne); omega)

private lemma comp_pow_eq_zero_of_natDegree_lt {H₁ H₂ : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ}
    (hH₁ : ∀ q : Polynomial ℂ, q ≠ 0 → (H₁ q).degree < q.degree)
    (hH₂ : ∀ q : Polynomial ℂ, q ≠ 0 → (H₂ q).degree < q.degree)
    {p : Polynomial ℂ} {i j : ℕ} (hij : p.natDegree < i + j) :
    (H₁ ^ i) ((H₂ ^ j) p) = 0 := by
  rcases natDegree_add_le_of_degree_lt hH₂ j p with h0 | hdeg
  · simp [h0]
  · exact TauCeti.HolomorphicFunctions.pow_eq_zero_of_natDegree_lt hH₁ (by omega)

private lemma expPolyDerivOp_add_of_coeff_zero {U₁ U₂ : Polynomial ℂ}
    (hU₁ : U₁.coeff 0 = 0) (hU₂ : U₂.coeff 0 = 0) :
    expPolyDerivOp (U₁ + U₂) = (expPolyDerivOp U₁).comp (expPolyDerivOp U₂) := by
  have hU₁₂ : (U₁ + U₂).coeff 0 = 0 := by simp [hU₁, hU₂]
  rw [expPolyDerivOp_eq_seriesPolyEval hU₁₂, expPolyDerivOp_eq_seriesPolyEval hU₁,
    expPolyDerivOp_eq_seriesPolyEval hU₂]
  refine LinearMap.ext fun P ↦ ?_
  let m := P.natDegree; let G₁ := polyDerivOp U₁; let G₂ := polyDerivOp U₂
  have hG₁ : ∀ q : Polynomial ℂ, q ≠ 0 → (G₁ q).degree < q.degree :=
    fun _ hq ↦ degree_polyDerivOp_lt hU₁ hq
  have hG₂ : ∀ q : Polynomial ℂ, q ≠ 0 → (G₂ q).degree < q.degree :=
    fun _ hq ↦ degree_polyDerivOp_lt hU₂ hq
  have hG₁₂ : polyDerivOp (U₁ + U₂) = G₁ + G₂ := by
    dsimp only [G₁, G₂]; simp only [polyDerivOp_def, map_add]
  have hcomm : Commute G₁ G₂ := by
    dsimp only [G₁, G₂]
    simp only [polyDerivOp_def, Commute, SemiconjBy, ← map_mul, mul_comm]
  rw [LinearMap.comp_apply,
    TauCeti.HolomorphicFunctions.seriesPolyEval_eq_sum_of_natDegree_le G₁ hG₁
      (PowerSeries.exp ℂ) (TauCeti.HolomorphicFunctions.natDegree_seriesPolyEval_le G₂ hG₂
        (PowerSeries.exp ℂ) P),
    TauCeti.HolomorphicFunctions.seriesPolyEval_eq_sum_of_natDegree_le G₂ hG₂
      (PowerSeries.exp ℂ) le_rfl,
    TauCeti.HolomorphicFunctions.seriesPolyEval_eq_sum_of_natDegree_le _ _
      (PowerSeries.exp ℂ) le_rfl]
  simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (PowerSeries.coeff k (PowerSeries.exp ℂ)) • ((polyDerivOp (U₁ + U₂) ^ k) P) =
        ∑ i ∈ Finset.range (k + 1), ((PowerSeries.coeff i (PowerSeries.exp ℂ)) *
          (PowerSeries.coeff (k - i) (PowerSeries.exp ℂ))) •
            ((G₁ ^ i) ((G₂ ^ (k - i)) P)) :=
    fun k _ ↦ by
      rw [hG₁₂, hcomm.add_pow, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_apply_eq_comp, mul_apply_eq_comp,
        show (↑(k.choose i) : Module.End ℂ (Polynomial ℂ)) P = (k.choose i) • P from rfl,
        ← Nat.cast_smul_eq_nsmul ℂ, map_smul, map_smul, smul_smul,
        PowerSeries.coeff_exp, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
      congr 1
      have hch : (k.choose i : ℂ) * (i ! : ℂ) * ((k - i)! : ℂ) = (k ! : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
      have hk0 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hi0 : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hki0 : ((k - i)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
      simp only [eq_ratCast, one_div, Rat.cast_inv, Rat.cast_natCast]
      field_simp; exact hch
  rw [Finset.sum_congr rfl hterm]
  let f : ℕ × ℕ → Polynomial ℂ := fun p ↦ (PowerSeries.coeff p.1 (PowerSeries.exp ℂ) *
    PowerSeries.coeff p.2 (PowerSeries.exp ℂ)) • (G₁ ^ p.1) ((G₂ ^ p.2) P)
  have hanti : ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (k + 1), f (i, k - i) =
      ∑ x ∈ (Finset.range (m + 1)).sigma fun k ↦ Finset.HasAntidiagonal.antidiagonal k,
        f x.2 := by
    conv_rhs => rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f (i, j)) k]
  rw [hanti]; symm
  rw [← Finset.sum_product']
  rw [show ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), f p =
      ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p ↦ p.1 + p.2 ≤ m), f p
    from (Finset.sum_filter_of_ne fun p _ hne ↦ by
      contrapose! hne
      simp only [f, comp_pow_eq_zero_of_natDegree_lt hG₁ hG₂ (show m < p.1 + p.2 by omega),
        smul_zero]).symm]
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 + p.2, p⟩) (fun q _ ↦ q.2)
    (fun p hp ↦ by have := (Finset.mem_filter.mp hp).2
                   simp [Finset.mem_sigma, Finset.mem_range,
                     Finset.HasAntidiagonal.mem_antidiagonal]; omega)
    (fun q hq ↦ by have hq' := Finset.mem_sigma.mp hq
                   have h1 := Finset.mem_range.mp hq'.1
                   have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'.2
                   simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
                   exact ⟨⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)
    (fun q hq ↦ by rcases q with ⟨k, p⟩
                   simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
                   have h2 := (Finset.mem_sigma.mp hq).2
                   dsimp only at h2
                   exact Finset.HasAntidiagonal.mem_antidiagonal.mp h2)
    (fun _ _ ↦ rfl)

/-- Semigroup law for `expPolyDerivOp`. -/
theorem expPolyDerivOp_add (W₁ W₂ : Polynomial ℂ) :
    expPolyDerivOp (W₁ + W₂) = (expPolyDerivOp W₁).comp (expPolyDerivOp W₂) := by
  let U₁ := W₁ - C (W₁.coeff 0)
  let U₂ := W₂ - C (W₂.coeff 0)
  have hU₁₂ : (W₁ + W₂) - C ((W₁ + W₂).coeff 0) = U₁ + U₂ := by
    simp only [U₁, U₂, coeff_add, map_add]; abel
  rw [expPolyDerivOp_eq_cexp_smul (W₁ + W₂), hU₁₂,
    expPolyDerivOp_add_of_coeff_zero (by simp [U₁]) (by simp [U₂]),
    coeff_add, Complex.exp_add, expPolyDerivOp_eq_cexp_smul W₁,
    expPolyDerivOp_eq_cexp_smul W₂, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]

/-- Explicit expansion of `expPolyDerivOp (t • Polynomial.X ^ 2) P`. -/
theorem expPolyDerivOp_smul_X_sq (t : ℂ) (P : Polynomial ℂ) :
    expPolyDerivOp (t • X ^ 2) P =
      ∑ k ∈ Finset.range (P.natDegree / 2 + 1),
        (t ^ k / (k ! : ℂ)) • (derivative^[2 * k] P) := by
  have hW0 : (t • (X ^ 2 : Polynomial ℂ)).coeff 0 = 0 := by simp
  rw [expPolyDerivOp_eq_seriesPolyEval hW0,
    TauCeti.HolomorphicFunctions.seriesPolyEval_eq_sum_of_natDegree_le _ _ _ le_rfl]
  have hop : polyDerivOp (t • (X ^ 2 : Polynomial ℂ)) =
      t • (derivative : Module.End ℂ (Polynomial ℂ)) ^ 2 := by
    simp [polyDerivOp_def]
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      (PowerSeries.coeff k (PowerSeries.exp ℂ)) • ((polyDerivOp (t • X ^ 2) ^ k) P) =
        (t ^ k / (k ! : ℂ)) • (derivative^[2 * k] P) := fun k _ ↦ by
    rw [hop, _root_.smul_pow, LinearMap.smul_apply, ← pow_mul, derivative_end_pow,
      smul_smul, PowerSeries.coeff_exp]
    simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast, mul_one, div_eq_mul_inv, mul_comm]
  rw [Finset.sum_congr rfl hterm]; symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  simp only [Finset.mem_range, not_lt] at hk
  rw [iterate_derivative_eq_zero (by omega), smul_zero]

private lemma polyDerivOp_eq_umbralOp (W : Polynomial ℂ) :
    polyDerivOp W = PaperLib.PowerSeries.umbralOp (W : PowerSeries ℂ) := by
  induction W using _root_.Polynomial.induction_on' with
  | add P Q hP hQ => rw [polyDerivOp_def, map_add, ← polyDerivOp_def, ← polyDerivOp_def,
      coe_add, map_add, hP, hQ]
  | monomial n a =>
    refine LinearMap.ext fun P ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, polyDerivOp_def, map_mul, aeval_C, map_pow, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
      pow_apply_eq_iterate, coe_mul, coe_C, coe_pow, coe_X,
      PaperLib.PowerSeries.umbralOp_apply, PaperLib.PowerSeries.umbralAct_mul,
      PaperLib.PowerSeries.umbralAct_C, PaperLib.PowerSeries.umbralAct_X_pow]

private lemma coeff_pow_eq_zero_of_coeff_zero {f : PowerSeries ℂ}
    (hf : PowerSeries.coeff 0 f = 0) {k m : ℕ} (hm : m < k) :
    PowerSeries.coeff m (f ^ k) = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rcases eq_or_ne p.2 0 with h0 | hne
    · rw [h0, hf, mul_zero]
    · rw [ih (by omega), zero_mul]

/-- Exact algebraic equivalence between `expPolyDerivOp w` and the formal umbral operator
`Complex.exp (w.coeff 0) • PaperLib.PowerSeries.umbralAct` applied to
`PowerSeries.subst W₀ (PowerSeries.exp ℂ)`, where `W₀ = w - C (w.coeff 0)`. -/
theorem expPolyDerivOp_eq_umbralAct (w P : Polynomial ℂ) :
    expPolyDerivOp w P = Complex.exp (w.coeff 0) •
      PaperLib.PowerSeries.umbralAct
        (PowerSeries.subst ((w - C (w.coeff 0) : Polynomial ℂ) : PowerSeries ℂ)
          (PowerSeries.exp ℂ)) P := by
  let w₀ : Polynomial ℂ := w - C (w.coeff 0)
  have hw₀ : w₀.coeff 0 = 0 := by simp [w₀]
  have hW₀0 : PowerSeries.coeff 0 (w₀ : PowerSeries ℂ) = 0 := by
    simpa [coeff_coe] using hw₀
  have hW₀0' : PowerSeries.constantCoeff (w₀ : PowerSeries ℂ) = 0 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hW₀0
  have hsub : PowerSeries.HasSubst (w₀ : PowerSeries ℂ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hW₀0'
  rw [expPolyDerivOp_def]
  change Complex.exp (w.coeff 0) • TauCeti.HolomorphicFunctions.seriesPolyEval
      (polyDerivOp w₀) _ (PowerSeries.exp ℂ) P =
    Complex.exp (w.coeff 0) •
      PaperLib.PowerSeries.umbralAct
        (PowerSeries.subst (w₀ : PowerSeries ℂ) (PowerSeries.exp ℂ)) P
  congr 1
  rw [TauCeti.HolomorphicFunctions.seriesPolyEval_eq_sum_of_natDegree_le _ _ _ le_rfl,
    PaperLib.PowerSeries.umbralAct_def]
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      (PowerSeries.coeff k (PowerSeries.exp ℂ)) • ((polyDerivOp w₀ ^ k) P) =
        PaperLib.PowerSeries.umbralAct
          ((PowerSeries.coeff k (PowerSeries.exp ℂ)) • (w₀ : PowerSeries ℂ) ^ k) P := by
    intro k _
    rw [PaperLib.PowerSeries.umbralAct_smul_left, ← PaperLib.PowerSeries.umbralOp_apply, map_pow,
      polyDerivOp_eq_umbralOp]
  rw [Finset.sum_congr rfl hterm,
    show ∑ k ∈ Finset.range (P.natDegree + 1),
        PaperLib.PowerSeries.umbralAct
          ((PowerSeries.coeff k (PowerSeries.exp ℂ)) • (w₀ : PowerSeries ℂ) ^ k) P =
      PaperLib.PowerSeries.umbralAct
        (∑ k ∈ Finset.range (P.natDegree + 1),
          (PowerSeries.coeff k (PowerSeries.exp ℂ)) • (w₀ : PowerSeries ℂ) ^ k) P from by
      induction (Finset.range (P.natDegree + 1)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih,
          PaperLib.PowerSeries.umbralAct_add_left],
    PaperLib.PowerSeries.umbralAct_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  congr 1
  rw [PowerSeries.coeff_subst' hsub, map_sum]
  exact (finsum_eq_sum_of_support_subset _ fun k hk ↦ by
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hk ⊢
    by_contra hlt
    rw [not_lt] at hlt
    exact hk (by
      rw [PowerSeries.coeff_smul, coeff_pow_eq_zero_of_coeff_zero hW₀0 (by omega),
        smul_zero])).symm

/-- Bridge between `expPolyDerivOp` and `TauCeti.heatKernel (E := ℝ)`: for `0 < t`,
`P : Polynomial ℂ`, `x : ℝ`,
`(expPolyDerivOp ((t : ℂ) • X ^ 2) P).eval x = ∫ y, TauCeti.heatKernel t (x - y) * P(y)`. -/
theorem eval_expPolyDerivOp_smul_X_sq_eq_integral_heatKernel {t : ℝ} (ht : 0 < t)
    (P : Polynomial ℂ) (x : ℝ) :
    (expPolyDerivOp ((t : ℂ) • X ^ 2) P).eval (x : ℂ) =
      ∫ y : ℝ, (TauCeti.heatKernel (E := ℝ) t (x - y) : ℂ) * P.eval (y : ℂ) := by
  rw [expPolyDerivOp_smul_X_sq,
    ProbabilityTheory.integral_heatKernel_mul_poly_eval_complex P x ht,
    ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_poly_eval]

private lemma derivative_coe_powerSeries (q : Polynomial ℂ) :
    PowerSeries.derivative (q : PowerSeries ℂ) =
      ((derivative q : Polynomial ℂ) : PowerSeries ℂ) := by
  ext n; simp [PowerSeries.coeff_derivative, coeff_derivative, mul_comm]

private lemma derivative_subst_exp_of_coeff_zero {w₀ : Polynomial ℂ} (hw₀ : w₀.coeff 0 = 0) :
    PowerSeries.derivative
        (PowerSeries.subst (w₀ : PowerSeries ℂ) (PowerSeries.exp ℂ)) =
      ((derivative w₀ : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.subst (w₀ : PowerSeries ℂ) (PowerSeries.exp ℂ) := by
  have hW₀0 : PowerSeries.coeff 0 (w₀ : PowerSeries ℂ) = 0 := by
    simpa [coeff_coe] using hw₀
  have hW₀0' : PowerSeries.constantCoeff (w₀ : PowerSeries ℂ) = 0 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hW₀0
  have hsub : PowerSeries.HasSubst (w₀ : PowerSeries ℂ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hW₀0'
  ext k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_subst' hsub, PowerSeries.coeff_mul]
  have hL :
      (∑ᶠ d : ℕ, PowerSeries.coeff d (PowerSeries.exp ℂ) •
          PowerSeries.coeff (k + 1) ((w₀ : PowerSeries ℂ) ^ d)) =
        ∑ d ∈ Finset.range (k + 2), PowerSeries.coeff d (PowerSeries.exp ℂ) *
          PowerSeries.coeff (k + 1) ((w₀ : PowerSeries ℂ) ^ d) :=
    finsum_eq_sum_of_support_subset _ fun d hd ↦ by
      simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hd ⊢
      by_contra hlt; rw [not_lt] at hlt
      exact hd (by rw [coeff_pow_eq_zero_of_coeff_zero hW₀0 (by omega), smul_zero])
  rw [hL, Finset.sum_range_succ']
  simp only [pow_zero, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, mul_zero, add_zero, Finset.sum_mul]
  have hder : ∀ m : ℕ,
      PowerSeries.coeff (k + 1) ((w₀ : PowerSeries ℂ) ^ (m + 1)) * (k + 1 : ℂ) =
        ((m + 1 : ℕ) : ℂ) *
          PowerSeries.coeff k (PowerSeries.derivative (w₀ : PowerSeries ℂ) *
            (w₀ : PowerSeries ℂ) ^ m) := fun m ↦ by
    rw [← PowerSeries.coeff_derivative, PowerSeries.derivative_pow, Nat.add_sub_cancel]
    have hmul : (((m + 1 : ℕ) : PowerSeries ℂ) *
        (w₀ : PowerSeries ℂ) ^ m * PowerSeries.derivative (w₀ : PowerSeries ℂ)) =
        ((m + 1 : ℕ) : ℂ) •
          (PowerSeries.derivative (w₀ : PowerSeries ℂ) * (w₀ : PowerSeries ℂ) ^ m) := by
      simp [Algebra.smul_def]; ring
    rw [hmul, PowerSeries.coeff_smul, smul_eq_mul]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      PowerSeries.coeff (m + 1) (PowerSeries.exp ℂ) *
          PowerSeries.coeff (k + 1) ((w₀ : PowerSeries ℂ) ^ (m + 1)) * (k + 1 : ℂ) =
        PowerSeries.coeff m (PowerSeries.exp ℂ) *
          PowerSeries.coeff k (((derivative w₀ : Polynomial ℂ) : PowerSeries ℂ) *
            (w₀ : PowerSeries ℂ) ^ m) := fun m _ ↦ by
    rw [mul_assoc, hder m, ← mul_assoc, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
    simp only [eq_ratCast, one_div, Rat.cast_inv, Rat.cast_natCast, Nat.factorial_succ,
      Nat.cast_mul]
    have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [derivative_coe_powerSeries]; push_cast; field_simp [hm0]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [PowerSeries.coeff_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  simp_rw [mul_left_comm (PowerSeries.coeff _ (PowerSeries.exp ℂ))
    (PowerSeries.coeff ij.1 _)]
  rw [← Finset.mul_sum, PowerSeries.coeff_subst' hsub]
  congr 1
  exact (finsum_eq_sum_of_support_subset _ fun m hm ↦ by
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hm ⊢
    by_contra hlt; rw [not_lt] at hlt
    exact hm (by rw [coeff_pow_eq_zero_of_coeff_zero hW₀0 (by omega), mul_zero])).symm

private lemma factorial_mul_coeff_exp_subst (w : Polynomial ℂ) (k : ℕ) :
    (k ! : ℂ) * PowerSeries.coeff k (Complex.exp (w.coeff 0) •
        PowerSeries.subst ((w - C (w.coeff 0) : Polynomial ℂ) : PowerSeries ℂ)
          (PowerSeries.exp ℂ)) =
      iteratedDeriv k (fun z : ℂ ↦ Complex.exp (w.eval z)) 0 := by
  let w₀ : Polynomial ℂ := w - C (w.coeff 0)
  let S : PowerSeries ℂ := Complex.exp (w.coeff 0) •
    PowerSeries.subst (w₀ : PowerSeries ℂ) (PowerSeries.exp ℂ)
  change (k ! : ℂ) * PowerSeries.coeff k S = _
  have hw₀ : w₀.coeff 0 = 0 := by simp [w₀]
  have hdS : PowerSeries.derivative S =
      ((derivative w : Polynomial ℂ) : PowerSeries ℂ) * S := by
    dsimp only [S]
    rw [PowerSeries.smul_eq_C_mul, Derivation.leibniz, PowerSeries.derivative_C,
      smul_zero, add_zero, smul_eq_mul, derivative_subst_exp_of_coeff_zero hw₀]
    simp only [w₀, derivative_sub, derivative_C, sub_zero]
    ring
  have hcd (p : Polynomial ℂ) : ContDiff ℂ ∞ (fun z : ℂ ↦ p.eval z) := by
    rw [show (fun z : ℂ ↦ p.eval z) = fun z ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * z ^ i from _root_.funext fun z ↦ eval_eq_sum_range z]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
  have hcexp_cd : ContDiff ℂ ∞ (fun z : ℂ ↦ Complex.exp (w.eval z)) :=
    (Complex.contDiff_exp (𝕜 := ℂ)).comp (hcd w)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · have h0 : PowerSeries.coeff 0 (PowerSeries.subst (w₀ : PowerSeries ℂ)
          (PowerSeries.exp ℂ)) = 1 := by
        have hW₀0 : PowerSeries.coeff 0 (w₀ : PowerSeries ℂ) = 0 := by
          simpa [coeff_coe] using hw₀
        have hW₀0' : PowerSeries.constantCoeff (w₀ : PowerSeries ℂ) = 0 := by
          simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hW₀0
        rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hW₀0'),
          finsum_eq_single _ 0 (fun n hn ↦ by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
            rw [coeff_pow_eq_zero_of_coeff_zero hW₀0 (Nat.succ_pos m), smul_zero])]
        simp
      simp [S, h0, ← coeff_zero_eq_eval_zero]
    · have hL : ((k + 1)! : ℂ) * PowerSeries.coeff (k + 1) S =
          (k ! : ℂ) * PowerSeries.coeff k (((derivative w : Polynomial ℂ) : PowerSeries ℂ) *
            S) := by
        have h' : ((k + 1)! : ℂ) * PowerSeries.coeff (k + 1) S =
            (k ! : ℂ) * (PowerSeries.coeff (k + 1) S * ((k : ℂ) + 1)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
        rw [h', ← PowerSeries.coeff_derivative, hdS]
      rw [hL, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i ((derivative w : Polynomial ℂ) : PowerSeries ℂ) *
          PowerSeries.coeff j S), Finset.mul_sum]
      have hderiv : deriv (fun z : ℂ ↦ Complex.exp (w.eval z)) =
          fun z : ℂ ↦ (derivative w).eval z * Complex.exp (w.eval z) :=
        _root_.funext fun z ↦ by
          simpa [mul_comm] using ((w.hasDerivAt z).cexp).deriv
      have hle : ((k : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
        le_of_lt (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
      rw [iteratedDeriv_succ', hderiv,
        show (fun z : ℂ ↦ (derivative w).eval z * Complex.exp (w.eval z)) =
          (fun z : ℂ ↦ (derivative w).eval z) * (fun z : ℂ ↦ Complex.exp (w.eval z)) from rfl,
        iteratedDeriv_mul ((hcd (derivative w)).contDiffAt.of_le hle)
          (hcexp_cd.contDiffAt.of_le hle)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← ih (k - i) (by omega), iteratedDeriv_poly_eval, coeff_coe,
        ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
        nsmul_eq_mul]
      have hch : (k.choose i : ℂ) * (i ! : ℂ) * ((k - i)! : ℂ) = (k ! : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
      rw [← hch]; ring

private lemma iteratedDeriv_comp_const_mul_ofReal (c : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℂ ∞ f)
    (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun ξ : ℝ ↦ f (c * (ξ : ℂ))) x =
      c ^ k * iteratedDeriv k f (c * (x : ℂ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, _root_.funext ih]
    have hcd : Differentiable ℂ (iteratedDeriv k f) :=
      hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    have hhd : HasDerivAt (fun ξ : ℝ ↦ c ^ k * iteratedDeriv k f (c * (ξ : ℂ)))
        (c ^ k * (deriv (iteratedDeriv k f) (c * (x : ℂ)) * c)) x := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c)
      simpa using ((hcd.differentiableAt.hasDerivAt.comp x h1).const_mul (c ^ k))
    rw [hhd.deriv, ← iteratedDeriv_succ, pow_succ']; ring

private lemma integral_genHeatKernel1D_mul_neg_pow {w : Polynomial ℂ}
    (hw : Fourier.IsRapidDecaySymbol1D w) (k : ℕ) :
    ∫ u : ℝ, Fourier.genHeatKernel1D w u * (-(u : ℂ)) ^ k =
      iteratedDeriv k (fun z : ℂ ↦ Complex.exp (w.eval z)) 0 := by
  have hint : ∀ (n : ℕ), (n : ℕ∞) ≤ (k : ℕ∞) →
      Integrable (fun u : ℝ ↦ u ^ n • Fourier.genHeatKernel1D w u) volume := fun n _ ↦ by
    refine (Fourier.integrable_abs_pow_mul_genHeatKernel1D hw n).mono' ?_
      (ae_of_all _ fun u ↦ ?_)
    · exact ((continuous_pow n).smul
        (Fourier.contDiff_genHeatKernel1D hw).continuous).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_pow]
  have hf := congrFun (Real.iteratedDeriv_fourier (N := (k : ℕ∞)) hint le_rfl) 0
  rw [Real.fourier_eq] at hf
  simp only [Real.fourierChar_apply, neg_zero, inner_zero_right, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, Circle.smul_def, smul_eq_mul,
    one_mul] at hf
  have hL : iteratedDeriv k (𝓕 (Fourier.genHeatKernel1D w)) 0 =
      iteratedDeriv k (fun ξ : ℝ ↦ Complex.exp (w.eval (2 * Real.pi * Complex.I * (ξ : ℂ)))) 0 :=
    congrFun (congrArg (iteratedDeriv k) (_root_.funext (Fourier.fourier_genHeatKernel1D hw))) 0
  have hcd : ContDiff ℂ ∞ (fun z : ℂ ↦ Complex.exp (w.eval z)) := by
    have hwcd : ContDiff ℂ ∞ (fun z : ℂ ↦ w.eval z) := by
      rw [show (fun z : ℂ ↦ w.eval z) = fun z ↦ ∑ i ∈ Finset.range (w.natDegree + 1),
          w.coeff i * z ^ i from _root_.funext fun z ↦ eval_eq_sum_range z]
      exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
    exact (Complex.contDiff_exp (𝕜 := ℂ)).comp hwcd
  have hc0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hL' : iteratedDeriv k (𝓕 (Fourier.genHeatKernel1D w)) 0 =
      (2 * Real.pi * Complex.I) ^ k *
        iteratedDeriv k (fun z : ℂ ↦ Complex.exp (w.eval z)) 0 := by
    rw [hL, iteratedDeriv_comp_const_mul_ofReal _ hcd k 0]; simp
  have hR : ∫ u : ℝ, (-2 * Real.pi * Complex.I * (u : ℂ)) ^ k * Fourier.genHeatKernel1D w u =
      (2 * Real.pi * Complex.I) ^ k *
        ∫ u : ℝ, Fourier.genHeatKernel1D w u * (-(u : ℂ)) ^ k := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hring : (-2 * Real.pi * Complex.I * (u : ℂ)) ^ k * Fourier.genHeatKernel1D w u =
        (2 * Real.pi * Complex.I) ^ k * (Fourier.genHeatKernel1D w u * (-(u : ℂ)) ^ k) := by
      rw [show (-2 * Real.pi * Complex.I * (u : ℂ)) =
          (2 * Real.pi * Complex.I) * (-(u : ℂ)) by ring, mul_pow]
      ring
    exact hring
  rw [hf, hR] at hL'
  exact mul_left_cancel₀ (pow_ne_zero k hc0) hL'

/-- Exact generalized heat-kernel integral representation for `expPolyDerivOp w P`:
for every univariate rapid-decay symbol `w : Polynomial ℂ`, `P : Polynomial ℂ`, and `x : ℝ`,
`(expPolyDerivOp w P).eval x = ∫ y, Fourier.genHeatKernel1D w (x - y) * P.eval y`. -/
theorem eval_expPolyDerivOp_eq_integral_genHeatKernel1D {w : Polynomial ℂ}
    (hw : Fourier.IsRapidDecaySymbol1D w) (P : Polynomial ℂ) (x : ℝ) :
    (expPolyDerivOp w P).eval (x : ℂ) =
      ∫ y : ℝ, Fourier.genHeatKernel1D w (x - y) * P.eval (y : ℂ) := by
  let S : PowerSeries ℂ := Complex.exp (w.coeff 0) •
    PowerSeries.subst ((w - C (w.coeff 0) : Polynomial ℂ) : PowerSeries ℂ) (PowerSeries.exp ℂ)
  have hL : (expPolyDerivOp w P).eval (x : ℂ) =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        PowerSeries.coeff k S * (derivative^[k] P).eval (x : ℂ) := by
    rw [expPolyDerivOp_eq_umbralAct, eval_smul, smul_eq_mul, PaperLib.PowerSeries.umbralAct_def,
      ← coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [coe_evalRingHom, eval_smul, smul_eq_mul, S, PowerSeries.coeff_smul]; ring
  have hsub : ∫ y : ℝ, Fourier.genHeatKernel1D w (x - y) * P.eval (y : ℂ) =
      ∫ u : ℝ, Fourier.genHeatKernel1D w u * P.eval ((x : ℂ) - (u : ℂ)) := by
    rw [← MeasureTheory.integral_sub_left_eq_self
      (fun y : ℝ ↦ Fourier.genHeatKernel1D w y * P.eval ((x : ℂ) - (y : ℂ))) volume x]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [sub_sub_cancel]
  have htay (u : ℝ) : P.eval ((x : ℂ) - (u : ℂ)) =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        (taylor (x : ℂ) P).coeff k * (-(u : ℂ)) ^ k := by
    rw [show (x : ℂ) - (u : ℂ) = -(u : ℂ) + (x : ℂ) by ring, ← taylor_eval (x : ℂ) P,
      eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq (natDegree_taylor P (x : ℂ))))]
  have hint (k : ℕ) : Integrable (fun u : ℝ ↦
      (taylor (x : ℂ) P).coeff k * (Fourier.genHeatKernel1D w u * (-(u : ℂ)) ^ k)) volume := by
    refine ((Fourier.integrable_abs_pow_mul_genHeatKernel1D hw k).const_mul
      ‖(taylor (x : ℂ) P).coeff k‖).mono' ?_ (ae_of_all _ fun u ↦ ?_)
    · exact Continuous.aestronglyMeasurable (by
        have hcont := (Fourier.contDiff_genHeatKernel1D hw).continuous
        fun_prop)
    · rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact le_of_eq (by ring)
  rw [hL, hsub]
  simp_rw [htay, Finset.mul_sum, mul_left_comm (Fourier.genHeatKernel1D w _)]
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd : (k ! : ℂ) * (hasseDeriv k P).eval (x : ℂ) = (derivative^[k] P).eval (x : ℂ) := by
    have h := congrArg (fun q : Polynomial ℂ ↦ q.eval (x : ℂ))
      (congrFun (factorial_smul_hasseDeriv (R := ℂ) k) P)
    simpa [nsmul_eq_mul] using h
  rw [integral_const_mul, integral_genHeatKernel1D_mul_neg_pow hw k,
    ← factorial_mul_coeff_exp_subst w k, taylor_coeff, ← hd]
  dsimp only [S]; ring

end ExpPolyDerivOp

section Witnesses

/-- Concrete witness for `expPolyDerivOp` and `TauCeti.heatKernel (E := ℝ)`:
at `t = 1 / 2` and `P = X ^ 2`, both equal `x ^ 2 + 1`. -/
private theorem expPolyDerivOp_one_half_X_sq_witness (x : ℝ) :
    (expPolyDerivOp ((1 / 2 : ℂ) • X ^ 2) (X ^ 2)).eval (x : ℂ) = (x : ℂ) ^ 2 + 1 ∧
    ∫ y : ℝ, (TauCeti.heatKernel (E := ℝ) (1 / 2) (x - y) : ℂ) * ((y : ℂ) ^ 2) =
      (x : ℂ) ^ 2 + 1 := by
  have h1 : (expPolyDerivOp ((1 / 2 : ℂ) • X ^ 2) (X ^ 2)).eval (x : ℂ) = (x : ℂ) ^ 2 + 1 := by
    rw [expPolyDerivOp_smul_X_sq, natDegree_X_pow]
    simp [Finset.sum_range_succ]; ring
  have h2 := eval_expPolyDerivOp_smul_X_sq_eq_integral_heatKernel
    (by norm_num : (0 : ℝ) < 1 / 2) (X ^ 2) x
  simp only [eval_pow, eval_X, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h2
  exact ⟨h1, h2.symm.trans h1⟩

/-- Concrete witness for `Polynomial.scaledHermitePoly` at `c = 2`, `n = 2`. -/
private theorem scaledHermitePoly_two_two_witness (y : ℝ) :
    scaledHermitePoly 2 2 = X ^ 2 - C (2⁻¹ : ℝ) ∧
    (scaledHermitePoly 2 2).Monic ∧
    (scaledHermitePoly 2 2).natDegree = 2 ∧
    iteratedDeriv 2 (fun x : ℝ ↦ Real.exp (-2 * (x - y) ^ 2 / 2)) 0 =
      (4 * y ^ 2 - 2) * Real.exp (-y ^ 2) := by
  refine ⟨scaledHermitePoly_two 2, scaledHermitePoly_monic 2 2,
    natDegree_scaledHermitePoly 2 2, ?_⟩
  rw [iteratedDeriv_two_exp_neg_mul_sq_sub_zero]
  rw [show ((2 : ℝ) ^ 2 * y ^ 2 - 2) = 4 * y ^ 2 - 2 by ring,
    show -2 * y ^ 2 / 2 = -y ^ 2 by ring]

end Witnesses

end PaperLib.Polynomial
