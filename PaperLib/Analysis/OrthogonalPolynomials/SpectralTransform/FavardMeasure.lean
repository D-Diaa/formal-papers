/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Moments.Hamburger
public import PaperLib.Analysis.OrthogonalPolynomials.FormalFavard

import TauCeti.MeasureTheory.Function.PolynomialMemLp

/-!
# Positive-Definite Favard–Hamburger Measure Theorem

This module bridges the algebraic Favard moment functional
(`PaperLib.Polynomial.formalFavardFunctional`)
with Hamburger's moment theorem on `ℝ`
(`MeasureTheory.exists_representsHamburgerMoment_of_isHankelPosSemidef`), establishing the
positive-definite Favard–Hamburger representation theorem and sharpness witnesses over `ℝ`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `Polynomial.momentLinearMap_eq_momentFunctional`, `Polynomial.isHankelPosSemidef_iff_sq_nonneg`,
  `Polynomial.isHankelPosSemidef_formalFavardFunctional`: bridge between
  `formalFavardFunctional` and `MeasureTheory.IsHankelPosSemidef`.
* `Polynomial.integrable_and_integral_eval_of_representsHamburgerMoment`,
  `Polynomial.memLp_two_eval_of_representsHamburgerMoment`,
  `Polynomial.exists_measure_formalFavardFunctional`,
  `Polynomial.formalFavardFunctional_monicThreeTerm_sq_pos`,
  `Polynomial.exists_measure_isOrthogonal_monicThreeTerm`,
  `PaperLib.Polynomial.IsOrthogonalFamily.eq_formalFavardFunctional`,
  `PaperLib.Polynomial.IsOrthogonalFamily.apply_sq_pos`,
  `Polynomial.isHankelPosSemidef_of_isOrthogonalFamily_pos`,
  `Polynomial.exists_measure_of_isOrthogonalFamily_pos`: positive-definite Favard–Hamburger
  measure representation theorems for `formalFavardFunctional`, `monicThreeTerm`, and arbitrary
  monic orthogonal polynomial families with positive recurrence coefficients.
* `Polynomial.exists_measure_monicThreeTerm_const_one`,
  `Polynomial.not_exists_isOrthogonalFamily_monicThreeTerm_of_beta_eq_zero`,
  `Polynomial.not_exists_isOrthogonalFamily_monicThreeTerm_zero_beta`,
  `Polynomial.not_exists_measure_isOrthogonal_of_beta_eq_zero`,
  `Polynomial.not_exists_pos_norm_measure_of_zero_beta`,
  `Polynomial.not_exists_measure_representing_zero_beta`: positive and negative sharpness
  witnesses over `ℝ`.

## References

* H. Hamburger (1920), *Über eine Erweiterung des Stieltjesschen Momentenproblems*,
  Mathematische Annalen **82**, 120–164, doi:10.1007/bf01457982.
* N. I. Akhiezer (2020), *The Classical Moment Problem and Some Related Questions in Analysis*,
  SIAM, doi:10.1137/1.9781611976397.
* M. G. Krein and A. A. Nudelman (1977), *The Markov Moment Problem and Extremal Problems*,
  American Mathematical Society, doi:10.1090/mmono/050.
* A. J. Durán (1993), *A Generalization of Favard's Theorem for Polynomials Satisfying a
  Recurrence Relation*, Journal of Approximation Theory, doi:10.1006/jath.1993.1055.
* F. Marcellán and R. Álvarez-Nodarse (2001), *On the 'Favard theorem' and its extensions*,
  Journal of Computational and Applied Mathematics, doi:10.1016/s0377-0427(00)00497-0.
-/

public section

open PaperLib.Polynomial

namespace Polynomial

open MeasureTheory hiding hankelMatrix

/-! ### 1. Moment-Functional Bridge and Hankel Positivity -/

section Bridge

/-- The real polynomial moment functional `momentLinearMap s` coincides with
`PaperLib.Polynomial.momentFunctional s`. -/
theorem momentLinearMap_eq_momentFunctional (s : ℕ → ℝ) :
    _root_.momentLinearMap s = momentFunctional s :=
  linearMap_ext_X_pow.mpr fun n ↦
    (_root_.momentLinearMap_X_pow s n).trans (momentFunctional_X_pow s n).symm

/-- The moment sequence `(L (X ^ m))_{m ≥ 0}` of a linear functional `L : ℝ[X] →ₗ[ℝ] ℝ` is
Hankel positive semidefinite if and only if `0 ≤ L (q ^ 2)` for every `q : ℝ[X]`. -/
theorem isHankelPosSemidef_iff_sq_nonneg {L : ℝ[X] →ₗ[ℝ] ℝ} :
    IsHankelPosSemidef (fun m ↦ L (X ^ m)) ↔ ∀ q : ℝ[X], 0 ≤ L (q ^ 2) := by
  rw [isHankelPosSemidef_iff_momentLinearMap_sq_nonneg]
  simp_rw [momentLinearMap_eq_momentFunctional, ← apply_eq_momentFunctional]

/-- If `0 ≤ μ₀` and `0 ≤ β k` for all `k ≥ 1`, then the moment sequence of
`formalFavardFunctional α β μ₀` is Hankel positive semidefinite. -/
theorem isHankelPosSemidef_formalFavardFunctional (α β : ℕ → ℝ) {μ₀ : ℝ}
    (hμ : 0 ≤ μ₀) (hβ : ∀ k, 1 ≤ k → 0 ≤ β k) :
    IsHankelPosSemidef (fun m ↦ formalFavardFunctional α β μ₀ (X ^ m)) :=
  isHankelPosSemidef_iff_sq_nonneg.mpr (formalFavardFunctional_sq_nonneg α β hμ hβ)

end Bridge

/-! ### 2. Positive-Definite Favard–Hamburger Theorem -/

section FavardMeasure

/-- If a Borel measure `μ` on `ℝ` represents the moment sequence `(L (X ^ m))_{m ≥ 0}` of
`L : ℝ[X] →ₗ[ℝ] ℝ`, then every `q : ℝ[X]` is `μ`-integrable with `∫ x, q.eval x ∂μ = L q`. -/
theorem integrable_and_integral_eval_of_representsHamburgerMoment
    {μ : Measure ℝ} {L : ℝ[X] →ₗ[ℝ] ℝ}
    (hμ : RepresentsHamburgerMoment μ fun m ↦ L (X ^ m)) (q : ℝ[X]) :
    Integrable (fun x ↦ q.eval x) μ ∧ ∫ x, q.eval x ∂μ = L q := by
  refine ⟨TauCeti.integrable_eval_of_forall_integrable_pow hμ.integrable_pow q, ?_⟩
  rw [TauCeti.integral_eval_eq_sum_range fun k _ ↦ hμ.integrable_pow k]
  simp_rw [hμ.integral_pow_eq]
  conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- If a Borel measure `μ` on `ℝ` represents a Hamburger moment sequence `s : ℕ → ℝ`, then
every polynomial `q : ℝ[X]` belongs to `L²(ℝ, μ)` (`MeasureTheory.MemLp _ 2 μ`). -/
theorem memLp_two_eval_of_representsHamburgerMoment
    {μ : Measure ℝ} {s : ℕ → ℝ} (hμ : RepresentsHamburgerMoment μ s) (q : ℝ[X]) :
    MemLp (fun x ↦ q.eval x) 2 μ :=
  TauCeti.memLp_two_eval_of_forall_integrable_pow hμ.integrable_pow q

private theorem measure_univ_eq_ofReal_apply_one {μ : Measure ℝ} [IsFiniteMeasure μ]
    {L : ℝ[X] →ₗ[ℝ] ℝ} (h1 : ∫ x, (1 : ℝ[X]).eval x ∂μ = L 1) :
    μ Set.univ = ENNReal.ofReal (L 1) := by
  rw [← h1]
  simp [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]

private noncomputable def evalIntegralLinearMap (μ : Measure ℝ)
    (hint : ∀ q : ℝ[X], Integrable (fun x ↦ q.eval x) μ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun q := ∫ x, q.eval x ∂μ
  map_add' p q := by
    simp_rw [eval_add]
    exact integral_add (hint p) (hint q)
  map_smul' c p := by
    simp_rw [eval_smul, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

/-- **Positive-Definite Favard–Hamburger Theorem (functional form)**: given `α β : ℕ → ℝ` and
`μ₀ : ℝ` with `0 ≤ μ₀` and `0 ≤ β k` for all `k ≥ 1`, there exists a finite Borel measure `μ` on
`ℝ` of total mass `ENNReal.ofReal μ₀` integrating every polynomial `q : ℝ[X]` with
`∫ x, q.eval x ∂μ = formalFavardFunctional α β μ₀ q`. -/
theorem exists_measure_formalFavardFunctional (α β : ℕ → ℝ) {μ₀ : ℝ}
    (hμ : 0 ≤ μ₀) (hβ : ∀ k, 1 ≤ k → 0 ≤ β k) :
    ∃ μ : Measure ℝ,
      IsFiniteMeasure μ ∧
        (∀ q : ℝ[X], Integrable (fun x ↦ q.eval x) μ ∧
          ∫ x, q.eval x ∂μ = formalFavardFunctional α β μ₀ q) ∧
        μ Set.univ = ENNReal.ofReal μ₀ := by
  obtain ⟨μ, hrep⟩ := exists_representsHamburgerMoment_of_isHankelPosSemidef
    (isHankelPosSemidef_formalFavardFunctional α β hμ hβ)
  have hfin := hrep.isFiniteMeasure
  have hint : ∀ q : ℝ[X], Integrable (fun x ↦ q.eval x) μ ∧
      ∫ x, q.eval x ∂μ = formalFavardFunctional α β μ₀ q :=
    integrable_and_integral_eval_of_representsHamburgerMoment hrep
  refine ⟨μ, hfin, hint, ?_⟩
  simpa [formalFavardFunctional_one] using measure_univ_eq_ofReal_apply_one (hint 1).2

/-- Under `0 < μ₀` and `0 < β k` for all `k ≥ 1`, the formal squared norm of
`monicThreeTerm α β i` under `formalFavardFunctional α β μ₀` is strictly positive. -/
theorem formalFavardFunctional_monicThreeTerm_sq_pos (α β : ℕ → ℝ) {μ₀ : ℝ}
    (hμ : 0 < μ₀) (hβ : ∀ k, 1 ≤ k → 0 < β k) (i : ℕ) :
    0 < formalFavardFunctional α β μ₀ (monicThreeTerm α β i ^ 2) := by
  rw [formalFavardFunctional_monicThreeTerm_sq]
  exact mul_pos hμ (Finset.prod_pos fun k _ ↦ hβ (k + 1) (Nat.succ_pos k))

/-- **Positive-Definite Favard–Hamburger Theorem (three-term orthogonal basis form)**: given
`α β : ℕ → ℝ` and `μ₀ : ℝ` with `0 < μ₀` and `0 < β k` for all `k ≥ 1`, there exists a finite
Borel measure `μ` on `ℝ` of total mass `ENNReal.ofReal μ₀` integrating every polynomial `q : ℝ[X]`
such that `monicThreeTerm α β` is pairwise orthogonal with strictly positive squared norms
`μ₀ * ∏ k ∈ Finset.range i, β (k + 1)`. -/
theorem exists_measure_isOrthogonal_monicThreeTerm (α β : ℕ → ℝ) {μ₀ : ℝ}
    (hμ : 0 < μ₀) (hβ : ∀ k, 1 ≤ k → 0 < β k) :
    ∃ μ : Measure ℝ,
      IsFiniteMeasure μ ∧
        μ Set.univ = ENNReal.ofReal μ₀ ∧
        (∀ q : ℝ[X], Integrable (fun x ↦ q.eval x) μ) ∧
        (∀ i j : ℕ,
          ∫ x, (monicThreeTerm α β i).eval x * (monicThreeTerm α β j).eval x ∂μ =
            if i = j then μ₀ * ∏ k ∈ Finset.range i, β (k + 1) else 0) ∧
        (∀ i : ℕ, 0 < ∫ x, (monicThreeTerm α β i).eval x ^ 2 ∂μ) := by
  obtain ⟨μ, hfin, hint, huniv⟩ :=
    exists_measure_formalFavardFunctional α β hμ.le fun k hk ↦ (hβ k hk).le
  have horth : ∀ i j : ℕ,
      ∫ x, (monicThreeTerm α β i).eval x * (monicThreeTerm α β j).eval x ∂μ =
        if i = j then μ₀ * ∏ k ∈ Finset.range i, β (k + 1) else 0 := by
    intro i j
    simp_rw [← eval_mul]
    rw [(hint _).2]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ← sq, formalFavardFunctional_monicThreeTerm_sq]
    · rw [ite_eq_right hij, formalFavardFunctional_monicThreeTerm_mul_eq_zero α β μ₀ hij]
  refine ⟨μ, hfin, huniv, fun q ↦ (hint q).1, horth, fun i ↦ ?_⟩
  simp_rw [← eval_pow]
  rw [(hint _).2]
  exact formalFavardFunctional_monicThreeTerm_sq_pos α β hμ hβ i

/-- Every monic formal orthogonal polynomial family `P` for `L` identifies `L` with
`formalFavardFunctional (monicRecDiag L P) (monicRecSub L P) (L 1)`. -/
theorem IsOrthogonalFamily.eq_formalFavardFunctional {K : Type*} [Field K]
    {L : K[X] →ₗ[K] K} {P : ℕ → K[X]} (hO : IsOrthogonalFamily L P)
    (hmon : ∀ n, (P n).Monic) :
    L = formalFavardFunctional (monicRecDiag L P) (monicRecSub L P) (L 1) :=
  eq_formalFavardFunctional_of_isOrthogonal rfl fun _ _ hij ↦ by
    rw [← hO.eq_monicThreeTerm hmon, ← hO.eq_monicThreeTerm hmon]
    exact hO.apply_mul_eq_zero hij

/-- Over a strict ordered field, if `0 < L 1` and `0 < monicRecSub L P n` for all `n ≥ 1`, then
every squared norm `L (P i ^ 2)` of a monic formal orthogonal family `P` is strictly positive. -/
theorem IsOrthogonalFamily.apply_sq_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ n, (P n).Monic)
    (h0 : 0 < L 1) (hsub : ∀ n, 1 ≤ n → 0 < monicRecSub L P n) (i : ℕ) :
    0 < L (P i ^ 2) := by
  rw [hO.apply_sq_eq_prod_monicRecSub hmon i]
  refine Finset.prod_pos fun k _ ↦ ?_
  rcases k with _ | m
  · simpa using h0
  · exact hsub (m + 1) (Nat.succ_pos m)

/-- If `P` is a monic formal orthogonal polynomial family for `L : ℝ[X] →ₗ[ℝ] ℝ` with `0 < L 1`
and `0 < monicRecSub L P n` for all `n ≥ 1`, then `(L (X ^ m))_{m ≥ 0}` is Hankel positive
semidefinite. -/
theorem isHankelPosSemidef_of_isOrthogonalFamily_pos {L : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ n, (P n).Monic)
    (h0 : 0 < L 1) (hsub : ∀ n, 1 ≤ n → 0 < monicRecSub L P n) :
    IsHankelPosSemidef fun m ↦ L (X ^ m) := by
  rw [IsOrthogonalFamily.eq_formalFavardFunctional hO hmon]
  exact isHankelPosSemidef_formalFavardFunctional _ _ h0.le fun n hn ↦ (hsub n hn).le

/-- **Positive-Definite Favard–Hamburger Theorem (general orthogonal-family form)**: given any
monic formal orthogonal polynomial family `P` for `L : ℝ[X] →ₗ[ℝ] ℝ` with `0 < L 1` and
`0 < monicRecSub L P n` for all `n ≥ 1`, there exists a finite Borel measure `μ` on `ℝ`
integrating every `q : ℝ[X]` with `∫ x, q.eval x ∂μ = L q` and making `P` pairwise orthogonal
with squared norms `L (P i ^ 2)`. -/
theorem exists_measure_of_isOrthogonalFamily_pos {L : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ n, (P n).Monic)
    (h0 : 0 < L 1) (hsub : ∀ n, 1 ≤ n → 0 < monicRecSub L P n) :
    ∃ μ : Measure ℝ,
      IsFiniteMeasure μ ∧
        (∀ q : ℝ[X], Integrable (fun x ↦ q.eval x) μ ∧ ∫ x, q.eval x ∂μ = L q) ∧
        ∀ i j : ℕ, ∫ x, (P i).eval x * (P j).eval x ∂μ = if i = j then L (P i ^ 2) else 0 := by
  have hL : L = formalFavardFunctional (monicRecDiag L P) (monicRecSub L P) (L 1) :=
    IsOrthogonalFamily.eq_formalFavardFunctional hO hmon
  obtain ⟨μ, hfin, hint, _⟩ :=
    exists_measure_formalFavardFunctional (monicRecDiag L P) (monicRecSub L P) h0.le
      fun n hn ↦ (hsub n hn).le
  have hint' : ∀ q : ℝ[X], Integrable (fun x ↦ q.eval x) μ ∧ ∫ x, q.eval x ∂μ = L q := fun q ↦ by
    simpa [← hL] using hint q
  refine ⟨μ, hfin, hint', fun i j ↦ ?_⟩
  simp_rw [← eval_mul]
  rw [(hint' _).2]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ← sq]
  · rw [ite_eq_right hij, hO.apply_mul_eq_zero hij]

end FavardMeasure

/-! ### 3. Non-Vacuity Positive and Negative Witnesses over `ℝ` -/

section Witnesses

/-- Positive witness over `ℝ`: for `α = 0`, `β = 1`, `μ₀ = 1`, there exists a Borel probability
measure `μ` on `ℝ` integrating every polynomial and making `monicThreeTerm 0 1` orthonormal. -/
theorem exists_measure_monicThreeTerm_const_one :
    ∃ μ : Measure ℝ,
      IsProbabilityMeasure μ ∧
        (∀ q : ℝ[X], Integrable (fun x ↦ q.eval x) μ) ∧
        ∀ i j : ℕ,
          ∫ x, (monicThreeTerm (0 : ℕ → ℝ) 1 i).eval x *
              (monicThreeTerm (0 : ℕ → ℝ) 1 j).eval x ∂μ =
            if i = j then 1 else 0 := by
  obtain ⟨μ, _, huniv, hint, horth, _⟩ :=
    exists_measure_isOrthogonal_monicThreeTerm (0 : ℕ → ℝ) 1 zero_lt_one fun _ _ ↦ zero_lt_one
  refine ⟨μ, ⟨huniv.trans ENNReal.ofReal_one⟩, hint, fun i j ↦ ?_⟩
  simpa using horth i j

/-- Algebraic degeneracy converse over any field: if `β k = 0` for some `k ≥ 1`, then no linear
functional `L : K[X] →ₗ[K] K` can make `monicThreeTerm α β` a formal orthogonal family. -/
theorem not_exists_isOrthogonalFamily_monicThreeTerm_of_beta_eq_zero {K : Type*} [Field K]
    (α β : ℕ → K) {k : ℕ} (hk : 1 ≤ k) (hβ : β k = 0) :
    ¬ ∃ L : K[X] →ₗ[K] K, IsOrthogonalFamily L (monicThreeTerm α β) := by
  rintro ⟨L, hO⟩
  have hsq := apply_sq_monicThreeTerm
    (fun _ _ hji ↦ hO.apply_X_pow_mul_eq_zero_of_lt hji) hk
  rw [hβ, zero_mul] at hsq
  exact hO.apply_sq_ne_zero k hsq

/-- Negative witness over `ℝ`: when `α = 0` and `β = 0`, no linear functional `L : ℝ[X] →ₗ[ℝ] ℝ`
can make `monicThreeTerm 0 0` a formal orthogonal family. -/
theorem not_exists_isOrthogonalFamily_monicThreeTerm_zero_beta :
    ¬ ∃ L : ℝ[X] →ₗ[ℝ] ℝ, IsOrthogonalFamily L (monicThreeTerm (0 : ℕ → ℝ) 0) :=
  not_exists_isOrthogonalFamily_monicThreeTerm_of_beta_eq_zero (0 : ℕ → ℝ) 0 le_rfl rfl

/-- Measure-theoretic degeneracy converse: if `β k = 0` for some `k ≥ 1`, then no Borel measure
`μ` on `ℝ` integrating all polynomials can make `monicThreeTerm α β` pairwise orthogonal with a
strictly positive squared norm at index `k`. -/
theorem not_exists_measure_isOrthogonal_of_beta_eq_zero (α β : ℕ → ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hβ : β k = 0) :
    ¬ ∃ μ : Measure ℝ,
      (∀ q : ℝ[X], Integrable (fun x ↦ q.eval x) μ) ∧
      (∀ i j : ℕ, i ≠ j →
        ∫ x, (monicThreeTerm α β i).eval x * (monicThreeTerm α β j).eval x ∂μ = 0) ∧
      0 < ∫ x, (monicThreeTerm α β k).eval x ^ 2 ∂μ := by
  rintro ⟨μ, hint, horth, hpos⟩
  let L : ℝ[X] →ₗ[ℝ] ℝ := evalIntegralLinearMap μ hint
  have hX : ∀ i j : ℕ, j < i → L (X ^ j * monicThreeTerm α β i) = 0 := by
    intro i j hji
    obtain ⟨a, ha, -⟩ := existsUnique_sum_eq_of_monic (monic_monicThreeTerm α β)
      (natDegree_monicThreeTerm α β) (f := X ^ j) (d := j) (natDegree_X_pow_le j)
    rw [ha, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    have hL0 : L (monicThreeTerm α β m * monicThreeTerm α β i) = 0 := by
      change ∫ x, (monicThreeTerm α β m * monicThreeTerm α β i).eval x ∂μ = 0
      simp_rw [eval_mul]
      exact horth m i (by omega)
    rw [hL0, mul_zero]
  have hsq := apply_sq_monicThreeTerm hX hk
  rw [hβ, zero_mul] at hsq
  change ∫ x, (monicThreeTerm α β k ^ 2).eval x ∂μ = 0 at hsq
  simp_rw [eval_pow] at hsq
  exact hpos.ne' hsq

/-- Negative sharpness witness over `ℝ`: when `α = 0` and `β = 0`, no Borel measure `μ` on `ℝ`
can satisfy pairwise orthogonality of `monicThreeTerm 0 0` together with
`0 < ∫ x, (monicThreeTerm 0 0 1).eval x ^ 2 ∂μ`. -/
theorem not_exists_pos_norm_measure_of_zero_beta :
    ¬ ∃ μ : Measure ℝ,
      (∀ i j : ℕ, i ≠ j →
        ∫ x, (monicThreeTerm (0 : ℕ → ℝ) 0 i).eval x *
          (monicThreeTerm (0 : ℕ → ℝ) 0 j).eval x ∂μ = 0) ∧
      0 < ∫ x, (monicThreeTerm (0 : ℕ → ℝ) 0 1).eval x ^ 2 ∂μ := by
  rintro ⟨μ, horth, hpos⟩
  have h20 := horth 2 0 (by decide)
  have heq :
      (fun x : ℝ ↦ (monicThreeTerm (0 : ℕ → ℝ) 0 2).eval x *
          (monicThreeTerm (0 : ℕ → ℝ) 0 0).eval x) =
        fun x : ℝ ↦ (monicThreeTerm (0 : ℕ → ℝ) 0 1).eval x ^ 2 := by
    ext x
    simp [monicThreeTerm_add_two, monicThreeTerm_one, monicThreeTerm_zero, sq]
  rw [heq] at h20
  linarith

/-- Negative representation witness over `ℝ`: no Borel measure `μ` on `ℝ` representing
`formalFavardFunctional (0 : ℕ → ℝ) 0 1` on `ℝ[X]` can satisfy
`0 < ∫ x, (monicThreeTerm (0 : ℕ → ℝ) 0 1).eval x ^ 2 ∂μ`. -/
theorem not_exists_measure_representing_zero_beta :
    ¬ ∃ μ : Measure ℝ,
      (∀ q : ℝ[X], ∫ x, q.eval x ∂μ = formalFavardFunctional (0 : ℕ → ℝ) 0 1 q) ∧
      0 < ∫ x, (monicThreeTerm (0 : ℕ → ℝ) 0 1).eval x ^ 2 ∂μ := by
  rintro ⟨μ, hrep, hpos⟩
  simp_rw [← eval_pow] at hpos
  rw [hrep, formalFavardFunctional_monicThreeTerm_sq, Finset.prod_range_one] at hpos
  simp at hpos

end Witnesses

end Polynomial
