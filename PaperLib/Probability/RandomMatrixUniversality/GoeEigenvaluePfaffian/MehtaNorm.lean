/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.OrderedDensity

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.Dirichlet.Density

/-!
# Closed-Form Selberg--Mehta Normalization Constant for the Real Symmetric GOE

Evaluation under standard Lean axioms of the Weyl-chamber and full-space Selberg--Mehta partition
functions and normalization constant for the `N × N` real symmetric Gaussian Orthogonal Ensemble
(`N ≥ 1`), derived by combining the Dumitriu--Edelman `β = 1` tridiagonal simplex factorization
(from `GoeEigenvaluePfaffian.OrderedDensity`) with the unit-mass normalization of the symmetric
half-integer Dirichlet chart density (`TauCeti.Probability.lintegral_dirichletChartPDF_eq_one` at
concentration `(1 / 2, ..., 1 / 2)`).

## Main declarations

* `ProbabilityTheory.goeMehtaConst`, `ProbabilityTheory.goeMehtaConst_def`,
  `ProbabilityTheory.goeMehtaConst_zero`, `ProbabilityTheory.goeMehtaConst_succ`,
  `ProbabilityTheory.goeMehtaConst_pos`, `ProbabilityTheory.goeMehtaConst_ne_zero`:
  the Selberg--Mehta Weyl-chamber partition constant
  `2 ^ (N / 2) * ∏ i : Fin N, Real.Gamma ((i + 1) / 2)`, its step recurrence, and strict
  positivity.
* `ProbabilityTheory.goeMehtaConst_one`, `ProbabilityTheory.goeMehtaConst_two`,
  `ProbabilityTheory.goeMehtaConst_three`, `ProbabilityTheory.goeMehtaConst_four`:
  explicit closed forms `√(2π)`, `2 √π`, `√2 · π`, and `2π` for `1 ≤ N ≤ 4`.
* `ProbabilityTheory.goeRescaledNormConst_eq_inv_goeMehtaConst`,
  `ProbabilityTheory.inv_goeRescaledNormConst_eq_goeMehtaConst`,
  `ProbabilityTheory.setIntegral_goeRescaledWeight_eq_goeMehtaConst`,
  `ProbabilityTheory.integral_goeRescaledSymmWeight_eq_factorial_mul_goeMehtaConst`,
  `ProbabilityTheory.goeRescaledOrderedDensity_eq_div_goeMehtaConst`:
  closed-form evaluations of `goeRescaledNormConst N`, the Weyl-chamber integral of
  `goeRescaledWeight`, the full-space integral of `goeRescaledSymmWeight`, and
  `goeRescaledOrderedDensity N` for all `N ≥ 1`.
* `ProbabilityTheory.goeRescaledOrderedDensity_one`,
  `ProbabilityTheory.goeRescaledOrderedDensity_two`,
  `ProbabilityTheory.goeRescaledOrderedDensity_two_one_neg_one`,
  `ProbabilityTheory.goeRescaledOrderedDensity_two_neg_one_one`:
  explicit `N = 1` and `N = 2` ordered eigenvalue density formulas and concrete sign witnesses
  inside (`![1, -1]`) and outside (`![-1, 1]`) the decreasing Weyl chamber.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Selberg--Mehta partition constant and low-dimensional evaluations -/

/-- Closed-form Selberg--Mehta Weyl-chamber partition constant
`2 ^ (N / 2) * ∏ i : Fin N, Real.Gamma ((i + 1) / 2)` for the Hermite-rescaled `N × N` GOE
eigenvalue weight `goeRescaledWeight` on `{x : Fin N → ℝ | StrictAnti x}`. -/
def goeMehtaConst (N : ℕ) : ℝ :=
  (2 : ℝ) ^ ((N : ℝ) / 2) * ∏ i : Fin N, Real.Gamma (((i.1 : ℝ) + 1) / 2)

/-- Definitional expansion of `ProbabilityTheory.goeMehtaConst`. -/
theorem goeMehtaConst_def (N : ℕ) :
    goeMehtaConst N =
      (2 : ℝ) ^ ((N : ℝ) / 2) * ∏ i : Fin N, Real.Gamma (((i.1 : ℝ) + 1) / 2) := by
  rfl

/-- At `N = 0`, `goeMehtaConst 0` equals `1`. -/
@[simp, grind =]
theorem goeMehtaConst_zero : goeMehtaConst 0 = 1 := by
  simp [goeMehtaConst]

/-- Multiplicative step recurrence for `goeMehtaConst`: advancing `N` to `N + 1` multiplies by
`√2 * Γ((N + 1) / 2)`. -/
theorem goeMehtaConst_succ (N : ℕ) :
    goeMehtaConst (N + 1) =
      Real.sqrt 2 * Real.Gamma (((N : ℝ) + 1) / 2) * goeMehtaConst N := by
  rw [goeMehtaConst_def, goeMehtaConst_def, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
  rw [show ((N : ℝ) + 1) / 2 = (N : ℝ) / 2 + (1 : ℝ) / 2 by ring,
    Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]
  ring

/-- `goeMehtaConst N` is strictly positive for every `N : ℕ`. -/
theorem goeMehtaConst_pos (N : ℕ) : 0 < goeMehtaConst N := by
  rw [goeMehtaConst_def]
  refine mul_pos (Real.rpow_pos_of_pos two_pos _) (Finset.prod_pos fun i _ ↦ ?_)
  exact Real.Gamma_pos_of_pos (by positivity)

/-- `goeMehtaConst N` is nonzero for every `N : ℕ`. -/
theorem goeMehtaConst_ne_zero (N : ℕ) : goeMehtaConst N ≠ 0 :=
  (goeMehtaConst_pos N).ne'

/-- Explicit closed form at `N = 1`: `goeMehtaConst 1 = √(2π)`. -/
theorem goeMehtaConst_one : goeMehtaConst 1 = Real.sqrt (2 * Real.pi) := by
  rw [goeMehtaConst_succ 0, goeMehtaConst_zero]
  simp only [Nat.cast_zero, zero_add, mul_one, Real.Gamma_one_half_eq]
  rw [← Real.sqrt_mul two_pos.le]

/-- Explicit closed form at `N = 2`: `goeMehtaConst 2 = 2 * √π`. -/
theorem goeMehtaConst_two : goeMehtaConst 2 = 2 * Real.sqrt Real.pi := by
  rw [goeMehtaConst_succ 1, goeMehtaConst_one]
  have h1 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h1, Real.Gamma_one, mul_one, Real.sqrt_mul two_pos.le, ← mul_assoc,
    Real.mul_self_sqrt two_pos.le]

/-- Explicit closed form at `N = 3`: `goeMehtaConst 3 = √2 * π`. -/
theorem goeMehtaConst_three : goeMehtaConst 3 = Real.sqrt 2 * Real.pi := by
  rw [goeMehtaConst_succ 2, goeMehtaConst_two]
  have h32 : (((2 : ℕ) : ℝ) + 1) / 2 = (1 : ℝ) / 2 + 1 := by norm_num
  rw [h32, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
  calc
    Real.sqrt 2 * (1 / 2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi)
      = Real.sqrt 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
    _ = Real.sqrt 2 * Real.pi := by rw [Real.mul_self_sqrt Real.pi_pos.le]

/-- Explicit closed form at `N = 4`: `goeMehtaConst 4 = 2 * π`. -/
theorem goeMehtaConst_four : goeMehtaConst 4 = 2 * Real.pi := by
  rw [goeMehtaConst_succ 3, goeMehtaConst_three]
  have h2 : (((3 : ℕ) : ℝ) + 1) / 2 = (1 : ℝ) + 1 := by norm_num
  rw [h2, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one, ← mul_assoc,
    Real.mul_self_sqrt two_pos.le]

/-! ### Dirichlet `(1 / 2, ..., 1 / 2)` simplex integral -/

private lemma prod_sqrt_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, Real.sqrt (f i) = Real.sqrt (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ← Real.sqrt_mul (hf a (Finset.mem_cons_self a t))]

/-- Exact evaluation of the Dumitriu--Edelman `β = 1` simplex integral via the unit-mass
normalization of the symmetric `Dirichlet(1 / 2, ..., 1 / 2)` chart density. -/
theorem lintegral_openSimplex_inv_sqrt_prod_fullWeights (m : ℕ) :
    ∫⁻ w' in openSimplex m,
        ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) ∂volume =
      ENNReal.ofReal
        ((Real.sqrt Real.pi) ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2)) := by
  let i₀ : Fin (m + 1) := Fin.last m
  let a : Fin (m + 1) → ℝ := fun _ ↦ 1 / 2
  have ha : ∀ i : Fin (m + 1), 0 < a i := fun _ ↦ by positivity
  let σ : {i : Fin (m + 1) // i ≠ i₀} ≃ Fin m :=
    { toFun := fun j ↦ ⟨j.1.1, by
        have hj1 := j.1.2
        have hj2 : j.1.1 ≠ m := fun h ↦ j.2 (Fin.ext h)
        omega⟩
      invFun := fun k ↦ ⟨k.castSucc, Fin.castSucc_ne_last k⟩
      left_inv := fun j ↦ by ext; rfl
      right_inv := fun k ↦ by ext; rfl }
  let e : (Fin m → ℝ) ≃ᵐ ({i : Fin (m + 1) // i ≠ i₀} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {i : Fin (m + 1) // i ≠ i₀} ↦ ℝ) σ.symm
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : {i : Fin (m + 1) // i ≠ i₀} ↦ ℝ) σ.symm
  have he_apply (w' : Fin m → ℝ) (k : Fin m) : e w' (σ.symm k) = w' k := by
    change Equiv.piCongrLeft (fun _ : {i : Fin (m + 1) // i ≠ i₀} ↦ ℝ) σ.symm w' (σ.symm k) =
      w' k
    exact Equiv.piCongrLeft_apply_apply (fun _ : {i : Fin (m + 1) // i ≠ i₀} ↦ ℝ) σ.symm w' k
  have he_sum (w' : Fin m → ℝ) : ∑ j : {i : Fin (m + 1) // i ≠ i₀}, e w' j = ∑ k : Fin m, w' k := by
    rw [← σ.symm.sum_comp (fun j ↦ e w' j)]
    exact Finset.sum_congr rfl fun k _ ↦ he_apply w' k
  have he_mem (w' : Fin m → ℝ) : e w' ∈ dirichletChartRegion i₀ ↔ w' ∈ openSimplex m := by
    rw [mem_dirichletChartRegion_iff, mem_openSimplex, he_sum]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h k
      simpa [he_apply w' k] using h (σ.symm k)
    · intro h j
      obtain ⟨k, rfl⟩ := σ.symm.surjective j
      simpa [he_apply w' k] using h k
  let C : ℝ := Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) / (Real.sqrt Real.pi) ^ (m + 1)
  have hΓ_pos : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hπ_pos : 0 < (Real.sqrt Real.pi) ^ (m + 1) := pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _
  have hC_pos : 0 < C := div_pos hΓ_pos hπ_pos
  have hpdf_eq : ∀ w' ∈ openSimplex m,
      dirichletChartPDF a i₀ (e w') =
        ENNReal.ofReal C *
          ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) := by
    intro w' hw'
    rw [dirichletChartPDF_of_mem a ((he_mem w').mpr hw')]
    have hconst :
        Real.Gamma (∑ i : Fin (m + 1), a i) / ∏ i : Fin (m + 1), Real.Gamma (a i) = C := by
      simp only [a, Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Real.Gamma_one_half_eq, C]
      rw [show ((m + 1 : ℕ) : ℝ) * (1 / 2) = ((m + 1 : ℕ) : ℝ) / 2 by ring]
    have hprod_j : ∏ j : {i : Fin (m + 1) // i ≠ i₀}, (e w' j) ^ (a j - 1) =
        ∏ k : Fin m, (fullWeights w' k.castSucc) ^ (-(1 / 2 : ℝ)) := by
      rw [← σ.symm.prod_comp (fun j ↦ (e w' j) ^ (a j - 1))]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [he_apply w' k, fullWeights_castSucc]
      simp only [a]
      norm_num
    have hlast : (1 - ∑ j : {i : Fin (m + 1) // i ≠ i₀}, e w' j) ^ (a i₀ - 1) =
        (fullWeights w' (Fin.last m)) ^ (-(1 / 2 : ℝ)) := by
      rw [he_sum w', fullWeights_last]
      simp only [a]
      norm_num
    have hweights :
        (∏ k : Fin m, (fullWeights w' k.castSucc) ^ (-(1 / 2 : ℝ))) *
          (fullWeights w' (Fin.last m)) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹ := by
      rw [← Fin.prod_univ_castSucc (fun r : Fin (m + 1) ↦ (fullWeights w' r) ^ (-(1 / 2 : ℝ)))]
      have hterm : ∀ r : Fin (m + 1),
          (fullWeights w' r) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (fullWeights w' r))⁻¹ := fun r ↦ by
        have hr_pos := fullWeights_pos hw' r
        rw [Real.rpow_neg hr_pos.le, Real.sqrt_eq_rpow]
      simp_rw [hterm]
      rw [Finset.prod_inv_distrib,
        prod_sqrt_nonneg Finset.univ _ (fun r _ ↦ (fullWeights_pos hw' r).le)]
    rw [hconst, hprod_j, hlast, mul_assoc C, hweights, ENNReal.ofReal_mul hC_pos.le]
  have hone : ∫⁻ x : {i : Fin (m + 1) // i ≠ i₀} → ℝ, dirichletChartPDF a i₀ x ∂volume = 1 :=
    lintegral_dirichletChartPDF_eq_one ha i₀
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding] at hone
  have hind : (fun w' : Fin m → ℝ ↦ dirichletChartPDF a i₀ (e w')) =
      (openSimplex m).indicator
        (fun w' ↦ ENNReal.ofReal C *
          ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹)) := by
    ext w'
    by_cases hw' : w' ∈ openSimplex m
    · rw [Set.indicator_of_mem hw', hpdf_eq w' hw']
    · rw [Set.indicator_of_notMem hw', dirichletChartPDF_of_notMem a (mt (he_mem w').mp hw')]
  rw [hind, lintegral_indicator (measurableSet_openSimplex m), lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top] at hone
  have hmul := congrArg (ENNReal.ofReal C⁻¹ * ·) hone
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le),
    inv_mul_cancel₀ hC_pos.ne', ENNReal.ofReal_one, one_mul, mul_one] at hmul
  rw [hmul]
  simp only [C, inv_div]

/-! ### Exact cancellation and Selberg--Mehta partition function theorems -/

private lemma sum_fin_succ_eq_choose_two (m : ℕ) :
    ∑ j : Fin m, ((j.1 : ℝ) + 1) = (((m + 1).choose 2 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    push_cast
    ring

private lemma goeRescaledNormConst_succ_algebra (m : ℕ) :
    ((Real.sqrt 2) ^ ((m + 1) + (m + 1).choose 2) *
      ((((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) *
        ∏ j : Fin m, ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) /
          Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2))) / 2 ^ m)) *
      ((Real.sqrt Real.pi) ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2)) =
      (goeMehtaConst (m + 1))⁻¹ := by
  let revEquiv : Fin m ≃ Fin m :=
    { toFun := Fin.rev
      invFun := Fin.rev
      left_inv := Fin.rev_rev
      right_inv := Fin.rev_rev }
  have hrev :
      ∏ j : Fin m, ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) /
          Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2)) =
        (∏ j : Fin m, (2 : ℝ) ^ (1 - ((j.1 : ℝ) + 1) / 2)) /
          ∏ j : Fin m, Real.Gamma (((j.1 : ℝ) + 1) / 2) := by
    rw [← revEquiv.prod_comp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hsub : m - (revEquiv j).1 = j.1 + 1 := by
      have hj := j.2
      change m - (Fin.rev j).1 = j.1 + 1
      rw [Fin.val_rev]
      omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
  have hpow2_prod :
      ∏ j : Fin m, (2 : ℝ) ^ (1 - ((j.1 : ℝ) + 1) / 2) =
        (2 : ℝ) ^ ((m : ℝ) - (((m + 1).choose 2 : ℕ) : ℝ) / 2) := by
    have hsum_rpow : ∀ s : Finset (Fin m),
        ∏ j ∈ s, (2 : ℝ) ^ (1 - ((j.1 : ℝ) + 1) / 2) =
          (2 : ℝ) ^ (∑ j ∈ s, (1 - ((j.1 : ℝ) + 1) / 2)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t hat ih =>
        rw [Finset.prod_cons, Finset.sum_cons, Real.rpow_add two_pos, ih]
    rw [hsum_rpow Finset.univ]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.sum_div, sum_fin_succ_eq_choose_two]
  have hsqrt4pi : Real.sqrt (2 * Real.pi * 2) = 2 * Real.sqrt Real.pi := by
    rw [show 2 * Real.pi * 2 = (2 : ℝ) ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
  have hpi_ne : (Real.sqrt Real.pi) ^ (m + 1) ≠ 0 :=
    pow_ne_zero _ (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi_cancel :
      ((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) * (Real.sqrt Real.pi) ^ (m + 1) =
        ((2 : ℝ) ^ (m + 1))⁻¹ := by
    rw [hsqrt4pi, mul_inv, mul_pow, mul_assoc, inv_pow, inv_pow, inv_mul_cancel₀ hpi_ne, mul_one]
  have hgamma_prod :
      (∏ j : Fin m, Real.Gamma (((j.1 : ℝ) + 1) / 2)) *
          Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) =
        ∏ i : Fin (m + 1), Real.Gamma (((i.1 : ℝ) + 1) / 2) := by
    rw [Fin.prod_univ_castSucc]
    simp [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
  have hs2_pow :
      (Real.sqrt 2) ^ ((m + 1) + (m + 1).choose 2) =
        (2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) + (((m + 1).choose 2 : ℕ) : ℝ)) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 1
    push_cast
    ring
  have htwo_combine :
      (2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) + (((m + 1).choose 2 : ℕ) : ℝ)) / 2) *
        ((2 : ℝ) ^ (m + 1))⁻¹ *
        (2 : ℝ) ^ ((m : ℝ) - (((m + 1).choose 2 : ℕ) : ℝ) / 2) / (2 : ℝ) ^ m =
        ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_natCast 2 (m + 1), ← Real.rpow_natCast 2 m, ← Real.rpow_neg two_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_neg two_pos.le]
    congr 1
    ring
  rw [hrev, hs2_pow, goeMehtaConst_def, mul_inv]
  calc
    (2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) + (((m + 1).choose 2 : ℕ) : ℝ)) / 2) *
        ((((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) *
          ((∏ j : Fin m, (2 : ℝ) ^ (1 - ((j.1 : ℝ) + 1) / 2)) /
            ∏ j : Fin m, Real.Gamma (((j.1 : ℝ) + 1) / 2))) / 2 ^ m) *
        ((Real.sqrt Real.pi) ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2))
      = ((2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) + (((m + 1).choose 2 : ℕ) : ℝ)) / 2) *
          (((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) * (Real.sqrt Real.pi) ^ (m + 1)) *
          (∏ j : Fin m, (2 : ℝ) ^ (1 - ((j.1 : ℝ) + 1) / 2)) / (2 : ℝ) ^ m) *
          ((∏ j : Fin m, Real.Gamma (((j.1 : ℝ) + 1) / 2)) *
            Real.Gamma (((m + 1 : ℕ) : ℝ) / 2))⁻¹ := by
        rw [div_eq_mul_inv (∏ j : Fin m, _), div_eq_mul_inv ((Real.sqrt Real.pi) ^ (m + 1)),
          div_eq_mul_inv _ ((2 : ℝ) ^ m), div_eq_mul_inv _ ((2 : ℝ) ^ m), mul_inv]
        ring
    _ = ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2))⁻¹ *
          (∏ i : Fin (m + 1), Real.Gamma (((i.1 : ℝ) + 1) / 2))⁻¹ := by
        rw [hpi_cancel, hpow2_prod, hgamma_prod, htwo_combine]

section SimplexFactorization

open Complex Filter Matrix
open scoped Topology

private lemma measurableSet_strictAnti (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | StrictAnti x} := by
  have hEq : {x : Fin n → ℝ | StrictAnti x} =
      ⋂ i : Fin n, ⋂ j : Fin n, if i < j then {x | x j < x i} else Set.univ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j ↦ by split_ifs with hij; exacts [h hij, Set.mem_univ _],
      fun h i j hij ↦ by simpa [hij] using h i j⟩
  rw [hEq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  split_ifs
  · exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  · exact MeasurableSet.univ

private lemma lintegral_fin_prod {n : ℕ} (g : Fin n → ℝ → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, g i (x i) ∂volume =
      ∏ i : Fin n, ∫⁻ t : ℝ, g i t ∂volume := by
  induction n with
  | zero =>
    change ∫⁻ _ : Fin 0 → ℝ, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) = 1
    simp
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hcomp : ∫⁻ x : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), g i (x i) ∂volume =
        ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) ∂volume := by
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      exact lintegral_congr fun p ↦ by simp [e, Fin.prod_univ_succ]
    rw [hcomp]
    have hmeas_tail : Measurable (fun y : Fin n → ℝ ↦ ∏ j : Fin n, g j.succ (y j)) :=
      Finset.measurable_prod Finset.univ fun (j : Fin n) _ ↦
        (hg j.succ).comp (measurable_pi_apply j)
    have hprod_mul := lintegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin n → ℝ))) (hg 0).aemeasurable hmeas_tail.aemeasurable
    change ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j)
        ∂(volume.prod volume) = _
    rw [hprod_mul, ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ), Fin.prod_univ_succ]

private lemma pi_withDensity_eq_withDensity_prod {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hprob : ∀ i, IsProbabilityMeasure (volume.withDensity (f i))) :
    Measure.pi (fun i ↦ volume.withDensity (f i)) =
      volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i : Fin n, f i (x i)) := by
  refine Measure.pi_eq (μ := fun i ↦ volume.withDensity (f i)) fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun y ↦ ∏ i : Fin n, f i (y i)) x =
        ∏ i : Fin n, (s i).indicator (f i) (x i) := fun x ↦ by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp_rw [hind]
  rw [lintegral_fin_prod (fun i ↦ (s i).indicator (f i)) fun i ↦ (hf i).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

private def goeTriConst (m : ℕ) : ℝ :=
  ((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) *
    ∏ j : Fin m, ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) /
      Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2))

private lemma goeTriConst_pos (m : ℕ) : 0 < goeTriConst m := by
  unfold goeTriConst
  refine mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) _) ?_
  refine Finset.prod_pos fun j _ ↦ div_pos (Real.rpow_pos_of_pos two_pos _) ?_
  refine Real.Gamma_pos_of_pos ?_
  have : 0 < m - j.1 := Nat.sub_pos_of_lt j.2
  positivity

private def goeTridiagDensityReal (m : ℕ) (v : Fin (2 * m + 1) → ℝ) : ℝ :=
  let a := ((packTri m).symm v).1
  let b := ((packTri m).symm v).2
  goeTriConst m * (∏ j : Fin m, b j ^ (m - j.1 - 1)) *
    Real.exp (-((∑ i : Fin (m + 1), a i ^ 2) + 2 * ∑ j : Fin m, b j ^ 2) / 4)

private lemma prod_gaussian_chi_eq_goeTridiagDensityReal (m : ℕ) {v : Fin (2 * m + 1) → ℝ}
    (hv : v ∈ triDomain m) :
    (∏ i : Fin (m + 1), gaussianPDFReal 0 2 (((packTri m).symm v).1 i)) *
      (∏ j : Fin m, chiPDFReal ((m - j.1 : ℕ) : ℝ) 1 (((packTri m).symm v).2 j)) =
      goeTridiagDensityReal m v := by
  set a := ((packTri m).symm v).1
  set b := ((packTri m).symm v).2
  have hb : ∀ j : Fin m, 0 < b j := mem_triDomain.mp hv
  have hgauss : ∏ i : Fin (m + 1), gaussianPDFReal 0 2 (a i) =
      ((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) *
        Real.exp (-(∑ i : Fin (m + 1), a i ^ 2) / 4) := by
    have hterm (i : Fin (m + 1)) :
        gaussianPDFReal 0 2 (a i) =
          (Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-(a i ^ 2) / 4) := by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_ofNat, sub_zero]
      congr 2; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hchi : ∏ j : Fin m, chiPDFReal ((m - j.1 : ℕ) : ℝ) 1 (b j) =
      (∏ j : Fin m, ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) /
        Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2))) *
        (∏ j : Fin m, b j ^ (m - j.1 - 1)) * Real.exp (-(∑ j : Fin m, b j ^ 2) / 2) := by
    have hterm (j : Fin m) :
        chiPDFReal ((m - j.1 : ℕ) : ℝ) 1 (b j) =
          ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) / Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2)) *
            b j ^ (m - j.1 - 1) * Real.exp (-(b j ^ 2) / 2) := by
      have hk_pos : (0 : ℝ) < ((m - j.1 : ℕ) : ℝ) := by
        have : 0 < m - j.1 := Nat.sub_pos_of_lt j.2; positivity
      rw [chiPDFReal_of_pos hk_pos zero_lt_one (hb j)]
      simp only [div_one]
      have hrpow : b j ^ (((m - j.1 : ℕ) : ℝ) - 1) = b j ^ (m - j.1 - 1) := by
        rw [← Real.rpow_natCast]
        congr 1
        have h1 : 1 ≤ m - j.1 := by omega
        rw [Nat.cast_sub h1, Nat.cast_one]
      rw [hrpow]
    simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_div,
      ← Finset.sum_neg_distrib]
  rw [hgauss, hchi]
  unfold goeTridiagDensityReal goeTriConst
  dsimp only [a, b]
  have hexp : Real.exp (-(∑ i : Fin (m + 1), a i ^ 2) / 4) *
        Real.exp (-(∑ j : Fin m, b j ^ 2) / 2) =
      Real.exp (-((∑ i : Fin (m + 1), a i ^ 2) + 2 * ∑ j : Fin m, b j ^ 2) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) *
        Real.exp (-(∑ i : Fin (m + 1), a i ^ 2) / 4) *
        ((∏ j : Fin m, ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) /
          Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2))) *
          (∏ j : Fin m, b j ^ (m - j.1 - 1)) * Real.exp (-(∑ j : Fin m, b j ^ 2) / 2))
      = ((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) *
          (∏ j : Fin m, ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) /
            Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2))) *
          (∏ j : Fin m, b j ^ (m - j.1 - 1)) *
          (Real.exp (-(∑ i : Fin (m + 1), a i ^ 2) / 4) *
            Real.exp (-(∑ j : Fin m, b j ^ 2) / 2)) := by ring
    _ = _ := by rw [hexp]

private lemma map_packTri_goeTridiagMeasure (m : ℕ) :
    (goeTridiagMeasure (m + 1)).map (packTri m) =
      volume.withDensity (fun v ↦
        (triDomain m).indicator (fun v ↦ ENNReal.ofReal (goeTridiagDensityReal m v)) v) := by
  have htwo_ne : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hG : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 2) =
      volume.withDensity (fun a : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), gaussianPDF 0 2 (a i)) := by
    have hfun : (fun _ : Fin (m + 1) ↦ gaussianReal 0 2) =
        fun _ ↦ volume.withDensity (gaussianPDF 0 2) :=
      funext fun _ ↦ gaussianReal_of_var_ne_zero 0 htwo_ne
    rw [hfun]
    exact pi_withDensity_eq_withDensity_prod (fun _ ↦ gaussianPDF 0 2)
      (fun _ ↦ measurable_gaussianPDF 0 2)
      (fun _ ↦ by rw [← gaussianReal_of_var_ne_zero 0 htwo_ne]; infer_instance)
  have hC : (Measure.pi fun j : Fin m ↦ chiMeasure ((m - j.1 : ℕ) : ℝ) 1) =
      volume.withDensity (fun b : Fin m → ℝ ↦
        ∏ j : Fin m, chiPDF ((m - j.1 : ℕ) : ℝ) 1 (b j)) := by
    have hfun : (fun j : Fin m ↦ chiMeasure ((m - j.1 : ℕ) : ℝ) 1) =
        fun j ↦ volume.withDensity (chiPDF ((m - j.1 : ℕ) : ℝ) 1) :=
      funext fun j ↦ chiMeasure_eq_withDensity
        (by have : 0 < m - j.1 := Nat.sub_pos_of_lt j.2; positivity)
    rw [hfun]
    refine pi_withDensity_eq_withDensity_prod _
      (fun j ↦ measurable_chiPDF _ _) (fun j ↦ ?_)
    rw [← congrFun hfun j]
    exact isProbabilityMeasure_chiMeasure
      (by have : 0 < m - j.1 := Nat.sub_pos_of_lt j.2; positivity) zero_lt_one
  have hprod : goeTridiagMeasure (m + 1) =
      volume.withDensity (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
        (∏ i : Fin (m + 1), gaussianPDF 0 2 (p.1 i)) *
          (∏ j : Fin m, chiPDF ((m - j.1 : ℕ) : ℝ) 1 (p.2 j))) := by
    have hdef : goeTridiagMeasure (m + 1) =
        (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 2).prod
          (Measure.pi fun j : Fin m ↦ chiMeasure ((m - j.1 : ℕ) : ℝ) 1) := by
      simpa [Nat.add_sub_cancel] using goeTridiagMeasure_def (m + 1)
    have hmf1 : Measurable (fun a : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), gaussianPDF 0 2 (a i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_gaussianPDF 0 2).comp (measurable_pi_apply i)
    have hmf2 : Measurable (fun b : Fin m → ℝ ↦
        ∏ j : Fin m, chiPDF ((m - j.1 : ℕ) : ℝ) 1 (b j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (measurable_chiPDF _ _).comp (measurable_pi_apply j)
    rw [hdef, hG, hC, prod_withDensity hmf1 hmf2]
    rfl
  rw [hprod]
  let φ : (Fin (m + 1) → ℝ) × (Fin m → ℝ) → ℝ≥0∞ := fun p ↦
    (∏ i : Fin (m + 1), gaussianPDF 0 2 (p.1 i)) *
      (∏ j : Fin m, chiPDF ((m - j.1 : ℕ) : ℝ) 1 (p.2 j))
  have hmp := volume_preserving_packTri m
  ext s hs
  rw [Measure.map_apply (packTri m).measurable hs,
    withDensity_apply _ ((packTri m).measurable hs),
    withDensity_apply _ hs]
  have hchange : ∫⁻ p in (packTri m) ⁻¹' s, φ p ∂volume =
      ∫⁻ v in s, φ ((packTri m).symm v) ∂volume := by
    rw [← lintegral_indicator ((packTri m).measurable hs), ← lintegral_indicator hs,
      ← hmp.lintegral_comp_emb (packTri m).measurableEmbedding]
    exact lintegral_congr fun p ↦ by by_cases hp : packTri m p ∈ s <;> simp [hp]
  rw [hchange]
  refine setLIntegral_congr_fun hs fun v _ ↦ ?_
  by_cases hv : v ∈ triDomain m
  · rw [Set.indicator_of_mem hv]
    simp only [φ, gaussianPDF_def, chiPDF_eq_ofReal]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg 0 2 _),
      ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ chiPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 2 _),
      prod_gaussian_chi_eq_goeTridiagDensityReal m hv]
  · rw [Set.indicator_of_notMem hv]
    simp only [mem_triDomain, not_forall, not_lt] at hv
    rcases hv with ⟨j₀, hj₀⟩
    have h0 : chiPDF ((m - j₀.1 : ℕ) : ℝ) 1 (((packTri m).symm v).2 j₀) = 0 :=
      chiPDF_of_nonpos hj₀
    simp only [φ]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0, mul_zero]

private lemma eigenvalues₀_realTridiagMatrix_eq_triEigenvalues (m : ℕ)
    (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) (i : Fin (m + 1)) :
    (isHermitian_realTridiagMatrix (m + 1) a b).eigenvalues₀
        (finCongr (Fintype.card_fin (m + 1)).symm i) =
      triEigenvalues m (packTri m (a, b)) i := by
  have hmat : realTridiagMatrixReal (m + 1) a b = triMat m (packTri m (a, b)) := by
    ext r c
    rw [realTridiagMatrixReal_apply, triMat_apply]
    by_cases hrc : r = c
    · subst hrc
      have hv : packTri m (a, b) ⟨2 * r.1, by omega⟩ = a r := by
        rw [← packTri_symm_fst m (packTri m (a, b)) r, MeasurableEquiv.symm_apply_apply]
      simp [hv]
    · rw [ite_eq_right hrc, ite_eq_right hrc]
      by_cases h1 : r.1 + 1 = c.1
      · rw [dite_eq_left h1, dite_eq_left h1]
        have hv : packTri m (a, b) ⟨2 * r.1 + 1, by omega⟩ = b ⟨r.1, by omega⟩ := by
          rw [← packTri_symm_snd m (packTri m (a, b)) ⟨r.1, by omega⟩,
            MeasurableEquiv.symm_apply_apply]
        exact hv.symm
      · rw [dite_eq_right h1, dite_eq_right h1]
        by_cases h2 : c.1 + 1 = r.1
        · rw [dite_eq_left h2, dite_eq_left h2]
          have hv : packTri m (a, b) ⟨2 * c.1 + 1, by omega⟩ = b ⟨c.1, by omega⟩ := by
            rw [← packTri_symm_snd m (packTri m (a, b)) ⟨c.1, by omega⟩,
              MeasurableEquiv.symm_apply_apply]
          exact hv.symm
        · rw [dite_eq_right h2, dite_eq_right h2]
  set A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := triMat m (packTri m (a, b))
  have hA : A.IsHermitian := isHermitian_triMat m (packTri m (a, b))
  have hmatℂ : realTridiagMatrix (m + 1) a b = A.map Complex.ofReal := by
    ext r c; rw [realTridiagMatrix_apply, Matrix.map_apply, hmat]
  have hAℂ : (A.map Complex.ofReal).IsHermitian :=
    hmatℂ ▸ isHermitian_realTridiagMatrix (m + 1) a b
  have hcp_eq : (A.map Complex.ofReal).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
    simpa [Complex.coe_algebraMap] using Matrix.charpoly_map A (algebraMap ℝ ℂ)
  have hroots : (A.map Complex.ofReal).charpoly.roots =
      (Finset.univ.val.map fun k ↦ (hA.eigenvalues₀ k : ℂ)) := by
    rw [hcp_eq, hA.charpoly_eq, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RCLike.ofReal_real_eq_id,
      id_eq, Complex.coe_algebraMap]
    rw [Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have heq : (Finset.univ.val.map hA.eigenvalues) = Finset.univ.val.map hA.eigenvalues₀ := by
        simpa [RCLike.ofReal_real_eq_id] using
          hA.roots_charpoly_eq_eigenvalues.symm.trans hA.roots_charpoly_eq_eigenvalues₀
      calc Finset.univ.val.map (fun k ↦ (hA.eigenvalues k : ℂ))
          = (Finset.univ.val.map hA.eigenvalues).map Complex.ofReal := by
              rw [Multiset.map_map]; rfl
        _ = (Finset.univ.val.map hA.eigenvalues₀).map Complex.ofReal := by rw [heq]
        _ = Finset.univ.val.map (fun k ↦ (hA.eigenvalues₀ k : ℂ)) := by
              rw [Multiset.map_map]; rfl
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _
  have hms : (Finset.univ.val.map hAℂ.eigenvalues₀) = Finset.univ.val.map hA.eigenvalues₀ := by
    have h1 := hAℂ.roots_charpoly_eq_eigenvalues₀
    rw [hroots] at h1
    have h2 : (Finset.univ.val.map hAℂ.eigenvalues₀).map Complex.ofReal =
        (Finset.univ.val.map hA.eigenvalues₀).map Complex.ofReal := by
      simpa [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h1.symm
    exact Multiset.map_injective Complex.ofReal_injective h2
  have hev0 : hAℂ.eigenvalues₀ = hA.eigenvalues₀ := by
    have hsort (f : Fin (Fintype.card (Fin (m + 1))) → ℝ) (hf : Antitone f) :
        (Finset.univ.val.map f).sort (· ≥ ·) = List.ofFn f := by
      rw [Fin.univ_val_map, Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hf.sortedGE_ofFn
    exact List.ofFn_inj.mp ((hsort hAℂ.eigenvalues₀ hAℂ.eigenvalues₀_antitone).symm.trans
      ((congrArg (fun s : Multiset ℝ ↦ s.sort (· ≥ ·)) hms).trans
        (hsort hA.eigenvalues₀ hA.eigenvalues₀_antitone)))
  have hcongr : (isHermitian_realTridiagMatrix (m + 1) a b).eigenvalues₀ = hAℂ.eigenvalues₀ :=
    eigenvalues₀_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hmatℂ)
  rw [hcongr, hev0, triEigenvalues_apply]

private def goeUnscaledWeight (n : ℕ) (lam : Fin n → ℝ) : ℝ :=
  Real.exp (-(∑ r : Fin n, lam r ^ 2) / 4) * tmVdmProd lam

private lemma measurable_goeUnscaledWeight (n : ℕ) : Measurable (goeUnscaledWeight n) := by
  unfold goeUnscaledWeight
  exact (Real.continuous_exp.measurable.comp
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2).neg).div_const 4)).mul
    (continuous_tm_vdmProd n).measurable

private lemma measurable_simplexHalfWeight (m : ℕ) :
    Measurable (fun w' : Fin m → ℝ ↦
      ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹)) := by
  refine ENNReal.measurable_ofReal.comp ((Real.continuous_sqrt.measurable.comp ?_).inv)
  refine Finset.measurable_prod Finset.univ fun r _ ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) r
  · simp only [fullWeights_last]
    exact measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  · simp only [fullWeights_castSucc]; exact measurable_pi_apply j

private lemma goe_moment_tri_cancel (m : ℕ) {v : Fin (2 * m + 1) → ℝ} (hv : v ∈ triDomain m)
    {w' : Fin m → ℝ} (hw' : w' ∈ openSimplex m) (hlam : StrictAnti (triEigenvalues m v))
    (hkrylov : ∏ j : Fin m, ((packTri m).symm v).2 j ^ (2 * (m - j.1)) =
      (∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd (triEigenvalues m v)) ^ 2)
    (htrace : ∑ i : Fin (m + 1), ((packTri m).symm v).1 i ^ 2 +
        2 * ∑ j : Fin m, ((packTri m).symm v).2 j ^ 2 =
      ∑ r : Fin (m + 1), (triEigenvalues m v r) ^ 2) :
    |(fderiv ℝ (triMomentMap m) v).det| *
      ((goeTriConst m / 2 ^ m) *
        Real.exp (-(∑ r : Fin (m + 1), (triEigenvalues m v r) ^ 2) / 4) *
        ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹ ^ 3 *
          (tmVdmProd (triEigenvalues m v))⁻¹ ^ 3)) =
    goeTridiagDensityReal m v := by
  rw [abs_det_fderiv_triMomentMap m hv]
  set b := ((packTri m).symm v).2
  have hb : ∀ j : Fin m, 0 < b j := mem_triDomain.mp hv
  have hw_pos : 0 < ∏ r : Fin (m + 1), fullWeights w' r :=
    Finset.prod_pos fun r _ ↦ fullWeights_pos hw' r
  have hkrylov_sqrt :
      (∏ j : Fin m, b j ^ (m - j.1)) =
        Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r) * tmVdmProd (triEigenvalues m v) := by
    have hsq : (∏ j : Fin m, b j ^ (m - j.1)) ^ 2 =
        (Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r) *
          tmVdmProd (triEigenvalues m v)) ^ 2 := by
      calc (∏ j : Fin m, b j ^ (m - j.1)) ^ 2
          = ∏ j : Fin m, b j ^ (2 * (m - j.1)) := by
              rw [← Finset.prod_pow]
              exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
        _ = (∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd (triEigenvalues m v)) ^ 2 :=
              hkrylov
        _ = (Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r) *
              tmVdmProd (triEigenvalues m v)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hw_pos.le]
    have hlhs_nn : 0 ≤ ∏ j : Fin m, b j ^ (m - j.1) :=
      Finset.prod_nonneg fun j _ ↦ pow_nonneg (hb j).le _
    have hrhs_nn : 0 ≤ Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r) *
        tmVdmProd (triEigenvalues m v) :=
      mul_nonneg (Real.sqrt_nonneg _) (vandermondeProd_pos_of_strictAnti hlam).le
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq hlhs_nn, Real.sqrt_sq hrhs_nn] at h
  have hinv3 :
      (Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹ ^ 3 *
        (tmVdmProd (triEigenvalues m v))⁻¹ ^ 3 =
      (∏ j : Fin m, b j ^ (m - j.1))⁻¹ ^ 3 := by
    rw [← mul_pow, ← mul_inv, hkrylov_sqrt]
  rw [hinv3, ← htrace]
  unfold goeTridiagDensityReal
  have hpow_cancel :
      (∏ j : Fin m, b j ^ (4 * (m - j.1) - 1)) * (∏ j : Fin m, b j ^ (m - j.1))⁻¹ ^ 3 =
        ∏ j : Fin m, b j ^ (m - j.1 - 1) := by
    rw [inv_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hbj : b j ≠ 0 := (hb j).ne'
    have hadd : 4 * (m - j.1) - 1 = (m - j.1 - 1) + (m - j.1) * 3 := by omega
    rw [hadd, pow_add, ← pow_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hbj), mul_one]
  have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  calc (2 : ℝ) ^ m * (∏ j : Fin m, b j ^ (4 * (m - j.1) - 1)) *
        (goeTriConst m / 2 ^ m *
          Real.exp (-((∑ i : Fin (m + 1), ((packTri m).symm v).1 i ^ 2) +
            2 * ∑ j : Fin m, b j ^ 2) / 4) *
          (∏ j : Fin m, b j ^ (m - j.1))⁻¹ ^ 3)
      = (2 ^ m * (goeTriConst m / 2 ^ m)) *
          ((∏ j : Fin m, b j ^ (4 * (m - j.1) - 1)) * (∏ j : Fin m, b j ^ (m - j.1))⁻¹ ^ 3) *
          Real.exp (-((∑ i : Fin (m + 1), ((packTri m).symm v).1 i ^ 2) +
            2 * ∑ j : Fin m, b j ^ 2) / 4) := by ring
    _ = goeTriConst m * (∏ j : Fin m, b j ^ (m - j.1 - 1)) *
          Real.exp (-((∑ i : Fin (m + 1), ((packTri m).symm v).1 i ^ 2) +
            2 * ∑ j : Fin m, b j ^ 2) / 4) := by
        rw [mul_div_cancel₀ _ h2ne, hpow_cancel]

private lemma goe_moment_spec_cancel (m : ℕ) {u : Fin (2 * m + 1) → ℝ} (hu : u ∈ specDomain m) :
    let lam := ((packSpec m).symm u).1
    let w' := ((packSpec m).symm u).2
    |(fderiv ℝ (specMomentMap m) u).det| *
      ((goeTriConst m / 2 ^ m) * Real.exp (-(∑ r : Fin (m + 1), lam r ^ 2) / 4) *
        ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹ ^ 3 * (tmVdmProd lam)⁻¹ ^ 3)) =
    ((goeTriConst m / 2 ^ m) * (Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) *
      goeUnscaledWeight (m + 1) lam := by
  intro lam w'
  rw [abs_det_fderiv_specMomentMap m hu]
  have hus := mem_specDomain.mp hu
  have hw_pos : 0 < ∏ r : Fin (m + 1), fullWeights w' r :=
    Finset.prod_pos fun r _ ↦ fullWeights_pos hus.2 r
  set S : ℝ := Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r)
  set V : ℝ := tmVdmProd lam
  have hS : S ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
  have hV : V ≠ 0 := (vandermondeProd_pos_of_strictAnti hus.1).ne'
  have hprod_w : ∏ r : Fin (m + 1), fullWeights w' r = S ^ 2 :=
    (Real.sq_sqrt hw_pos.le).symm
  change (∏ r : Fin (m + 1), fullWeights w' r) * V ^ 4 *
      ((goeTriConst m / 2 ^ m) * Real.exp (-(∑ r : Fin (m + 1), lam r ^ 2) / 4) *
        (S⁻¹ ^ 3 * V⁻¹ ^ 3)) =
    ((goeTriConst m / 2 ^ m) * S⁻¹) * (Real.exp (-(∑ r : Fin (m + 1), lam r ^ 2) / 4) * V)
  rw [hprod_w]
  field_simp [hS, hV]

private lemma lintegral_goeTridiagMeasure_eigenvalues_aux (m : ℕ)
    {F : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (triEigenvalues m (packTri m p)) ∂(goeTridiagMeasure (m + 1)) =
      (ENNReal.ofReal (goeTriConst m / 2 ^ m) *
        ∫⁻ w' in openSimplex m,
          ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) ∂volume) *
      ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
        ENNReal.ofReal (goeUnscaledWeight (m + 1) lam) * F lam ∂volume := by
  have hmeas_eig : Measurable (triEigenvalues m) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hfn : (fun v ↦ triEigenvalues m v i) = fun v ↦
        (isHermitian_triMat m v).eigenvalues₀ (finCongr (Fintype.card_fin (m + 1)).symm i) :=
      funext fun v ↦ triEigenvalues_apply m v i
    rw [hfn]
    have hcont_mat : Continuous (triMat m) := by
      refine continuous_matrix fun r c ↦ ?_
      simp only [triMat_apply]; split_ifs <;> fun_prop
    exact ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
      (Continuous.subtype_mk (f := triMat m) hcont_mat (isHermitian_triMat m)))).measurable
  change ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
      (F ∘ triEigenvalues m) (packTri m p) ∂(goeTridiagMeasure (m + 1)) = _
  rw [← lintegral_map (hF.comp hmeas_eig) (packTri m).measurable, map_packTri_goeTridiagMeasure m,
    lintegral_withDensity_eq_lintegral_mul₀
      (Measurable.aemeasurable (Measurable.indicator
        (by unfold goeTridiagDensityReal; fun_prop) (measurableSet_triDomain m)))
      (hF.comp hmeas_eig).aemeasurable]
  have hind : (fun v ↦ (triDomain m).indicator
        (fun v ↦ ENNReal.ofReal (goeTridiagDensityReal m v)) v * F (triEigenvalues m v)) =
      (triDomain m).indicator
        (fun v ↦ ENNReal.ofReal (goeTridiagDensityReal m v) * F (triEigenvalues m v)) := by
    funext v; by_cases hv : v ∈ triDomain m <;> simp [hv]
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [hind, lintegral_indicator (measurableSet_triDomain m)]
  let G : (Fin (2 * m + 1) → ℝ) → ℝ≥0∞ := fun y ↦
    @dite _ (∃ u ∈ specDomain m, specMomentMap m u = y) (Classical.propDecidable _)
      (fun h ↦
        let u := Classical.choose h
        let lam := ((packSpec m).symm u).1
        let w' := ((packSpec m).symm u).2
        ENNReal.ofReal ((goeTriConst m / 2 ^ m) *
          Real.exp (-(∑ r : Fin (m + 1), lam r ^ 2) / 4) *
          ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹ ^ 3 *
            (tmVdmProd lam)⁻¹ ^ 3)) * F lam)
      (fun _ ↦ 0)
  have hG_at_spec {u : Fin (2 * m + 1) → ℝ} (hu : u ∈ specDomain m) :
      G (specMomentMap m u) =
        ENNReal.ofReal ((goeTriConst m / 2 ^ m) *
          Real.exp (-(∑ r : Fin (m + 1), ((packSpec m).symm u).1 r ^ 2) / 4) *
          ((Real.sqrt (∏ r : Fin (m + 1), fullWeights ((packSpec m).symm u).2 r))⁻¹ ^ 3 *
            (tmVdmProd ((packSpec m).symm u).1)⁻¹ ^ 3)) *
        F ((packSpec m).symm u).1 := by
    have hex : ∃ u' ∈ specDomain m, specMomentMap m u' = specMomentMap m u := ⟨u, hu, rfl⟩
    have hch_eq : Classical.choose hex = u :=
      injOn_specMomentMap m (Classical.choose_spec hex).1 hu (Classical.choose_spec hex).2
    simp only [G, dite_eq_left hex, hch_eq]
  have htri_side :
      ∫⁻ y in triMomentMap m '' triDomain m, G y ∂volume =
        ∫⁻ v in triDomain m,
          ENNReal.ofReal (goeTridiagDensityReal m v) * F (triEigenvalues m v) ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_triDomain m)
      (fun v _ ↦ (differentiable_triMomentMap m v).hasFDerivAt.hasFDerivWithinAt)
      (injOn_triMomentMap m) G]
    refine setLIntegral_congr_fun (measurableSet_triDomain m) fun v hv ↦ ?_
    rcases exists_specDomain_of_triDomain m hv with ⟨w', hu, hmom, hkrylov, htrace⟩
    set u := packSpec m (triEigenvalues m v, w')
    have hus := mem_specDomain.mp hu
    have hlam_anti : StrictAnti (triEigenvalues m v) := by simpa [u] using hus.1
    have hw' : w' ∈ openSimplex m := by simpa [u] using hus.2
    rw [← hmom, hG_at_spec hu]
    simp only [u, MeasurableEquiv.symm_apply_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
      goe_moment_tri_cancel m hv hw' hlam_anti hkrylov htrace]
  have hspec_side :
      ∫⁻ y in specMomentMap m '' specDomain m, G y ∂volume =
        (ENNReal.ofReal (goeTriConst m / 2 ^ m) *
          ∫⁻ w' in openSimplex m,
            ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) ∂volume) *
        ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
          ENNReal.ofReal (goeUnscaledWeight (m + 1) lam) * F lam ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_specDomain m)
      (fun u _ ↦ (differentiable_specMomentMap m u).hasFDerivAt.hasFDerivWithinAt)
      (injOn_specMomentMap m) G]
    let fW : (Fin m → ℝ) → ℝ≥0∞ := fun w' ↦
      ENNReal.ofReal (goeTriConst m / 2 ^ m) *
        ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹)
    let fL : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun lam ↦
      ENNReal.ofReal (goeUnscaledWeight (m + 1) lam) * F lam
    have hcongr :
        ∫⁻ u in specDomain m,
          ENNReal.ofReal |(fderiv ℝ (specMomentMap m) u).det| * G (specMomentMap m u) ∂volume =
        ∫⁻ u in specDomain m,
          fW ((packSpec m).symm u).2 * fL ((packSpec m).symm u).1 ∂volume := by
      refine setLIntegral_congr_fun (measurableSet_specDomain m) fun u hu ↦ ?_
      have hnn_c : 0 ≤ goeTriConst m / 2 ^ m := div_nonneg (goeTriConst_pos m).le (by positivity)
      have hnn_sw :
          0 ≤ (Real.sqrt (∏ r : Fin (m + 1), fullWeights ((packSpec m).symm u).2 r))⁻¹ :=
        inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [hG_at_spec hu, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
        goe_moment_spec_cancel m hu, ENNReal.ofReal_mul (mul_nonneg hnn_c hnn_sw),
        ENNReal.ofReal_mul hnn_c, mul_assoc]
    rw [hcongr]
    let S_lam : Set (Fin (m + 1) → ℝ) := {lam | StrictAnti lam}
    have hS_lam_meas : MeasurableSet S_lam := measurableSet_strictAnti (m + 1)
    have hmp := volume_preserving_packSpec m
    rw [← lintegral_indicator (measurableSet_specDomain m),
      ← hmp.lintegral_comp_emb (packSpec m).measurableEmbedding]
    have hind2 : ∀ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
        (specDomain m).indicator (fun u ↦
          fW ((packSpec m).symm u).2 * fL ((packSpec m).symm u).1) (packSpec m p) =
        (S_lam.indicator fL p.1) * ((openSimplex m).indicator fW p.2) := by
      rintro ⟨lam, w'⟩
      by_cases hp : packSpec m (lam, w') ∈ specDomain m
      · have hp' : lam ∈ S_lam ∧ w' ∈ openSimplex m := by
          have := mem_specDomain.mp hp; simpa [S_lam] using this
        simp only [hp, hp'.1, hp'.2, Set.indicator_of_mem, MeasurableEquiv.symm_apply_apply,
          mul_comm]
      · have hp' : ¬ (lam ∈ S_lam ∧ w' ∈ openSimplex m) := fun h ↦
          hp (mem_specDomain.mpr (by simpa [S_lam] using h))
        by_cases h1 : lam ∈ S_lam
        · have h2 : w' ∉ openSimplex m := fun h ↦ hp' ⟨h1, h⟩
          simp [hp, h1, h2]
        · simp [hp, h1]
    simp_rw [hind2]
    change ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
        (S_lam.indicator fL p.1) * ((openSimplex m).indicator fW p.2) ∂(volume.prod volume) = _
    have hmeasL : Measurable (S_lam.indicator fL) :=
      ((ENNReal.measurable_ofReal.comp (measurable_goeUnscaledWeight (m + 1))).mul hF).indicator
        hS_lam_meas
    have hmeasW : Measurable ((openSimplex m).indicator fW) :=
      (measurable_const.mul (measurable_simplexHalfWeight m)).indicator
        (measurableSet_openSimplex m)
    rw [lintegral_prod_mul hmeasL.aemeasurable hmeasW.aemeasurable,
      lintegral_indicator hS_lam_meas, lintegral_indicator (measurableSet_openSimplex m),
      lintegral_const_mul _ (measurable_simplexHalfWeight m), mul_comm]
  rw [← htri_side, image_triMomentMap_eq_image_specMomentMap m, hspec_side]

private lemma goeRescaledNormConst_succ_eq_simplex_lintegral (m : ℕ) :
    ENNReal.ofReal (goeRescaledNormConst (m + 1)) =
      ENNReal.ofReal
        ((Real.sqrt 2) ^ ((m + 1) + (m + 1).choose 2) *
          ((((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) *
            ∏ j : Fin m, ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) /
              Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2))) / 2 ^ m)) *
        ∫⁻ w' in openSimplex m,
          ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) ∂volume := by
  set Z := ∫⁻ x in {x : Fin (m + 1) → ℝ | StrictAnti x},
    ENNReal.ofReal (goeRescaledWeight x) ∂volume
  have hS := measurableSet_strictAnti (m + 1)
  have hnn : 0 ≤ᵐ[volume.restrict {x : Fin (m + 1) → ℝ | StrictAnti x}]
      goeRescaledWeight (N := m + 1) :=
    (ae_restrict_iff' hS).mpr
      (.of_forall fun _ hx ↦ (goeRescaledWeight_pos_of_strictAnti hx).le)
  have hZ_top : Z ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (measurable_goeRescaledWeight (m + 1)).aestronglyMeasurable hnn).mpr
      (integrableOn_goeRescaledWeight (m + 1) (Nat.succ_pos m))
  have hZ_pos : 0 < Z := by
    have hpos : 0 < ∫ x in {x : Fin (m + 1) → ℝ | StrictAnti x},
        goeRescaledWeight x ∂volume :=
      setIntegral_goeRescaledWeight_pos (m + 1) (Nat.succ_pos m)
    rw [integral_eq_lintegral_of_nonneg_ae hnn
      (measurable_goeRescaledWeight (m + 1)).aestronglyMeasurable] at hpos
    exact pos_iff_ne_zero.mpr fun h0 ↦ by
      have h0' : (∫⁻ x in {x : Fin (m + 1) → ℝ | StrictAnti x},
          ENNReal.ofReal (goeRescaledWeight x) ∂volume) = 0 := h0
      simp [h0'] at hpos
  have hZ_inv : ENNReal.ofReal (goeRescaledNormConst (m + 1)) = Z⁻¹ := by
    rw [goeRescaledNormConst_def,
      integral_eq_lintegral_of_nonneg_ae hnn
        (measurable_goeRescaledWeight (m + 1)).aestronglyMeasurable,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hZ_pos.ne' hZ_top),
      ENNReal.ofReal_toReal hZ_top]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x ↦ Real.sqrt 2 • x
  have hf_fderiv : ∀ x : Fin (m + 1) → ℝ,
      HasFDerivAt f (Real.sqrt 2 • ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ)) x :=
    fun x ↦ (hasFDerivAt_id x).const_smul (Real.sqrt 2)
  have hf_det :
      (Real.sqrt 2 • ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ)).det =
        (Real.sqrt 2) ^ (m + 1) := by
    change LinearMap.det (Real.sqrt 2 • LinearMap.id (R := ℝ) (M := Fin (m + 1) → ℝ)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  have hf_inj : Function.Injective f := fun x y h ↦ by
    ext i; exact mul_left_cancel₀ hs2.ne' (by simpa [f] using congrFun h i)
  have himg_chamber :
      f '' {x : Fin (m + 1) → ℝ | StrictAnti x} = {lam : Fin (m + 1) → ℝ | StrictAnti lam} := by
    ext lam; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx, hxlam⟩ i j hij ↦ hxlam ▸ mul_lt_mul_of_pos_left (hx hij) hs2,
      fun hlam ↦ ⟨fun i ↦ (Real.sqrt 2)⁻¹ * lam i,
        fun i j hij ↦ mul_lt_mul_of_pos_left (hlam hij) (inv_pos.mpr hs2),
        by ext i; simp [f, hs2.ne']⟩⟩
  let K : ℝ := (Real.sqrt 2) ^ ((m + 1) + (m + 1).choose 2)
  have hK_pos : 0 < K := pow_pos hs2 _
  have hZu_eq : ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
      ENNReal.ofReal (goeUnscaledWeight (m + 1) lam) ∂volume = ENNReal.ofReal K * Z := by
    nth_rw 1 [← himg_chamber]
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
        (fun x _ ↦ (hf_fderiv x).hasFDerivWithinAt) hf_inj.injOn,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hS fun x _ ↦ ?_
    rw [hf_det, abs_of_pos (pow_pos hs2 (m + 1)),
      ← ENNReal.ofReal_mul (pow_nonneg hs2.le _), ← ENNReal.ofReal_mul hK_pos.le]
    congr 1
    rw [goeRescaledWeight_def]
    unfold goeUnscaledWeight
    have hfx : f x = fun i ↦ Real.sqrt 2 * x i := rfl
    have hsum : -(∑ r : Fin (m + 1), (f x r) ^ 2) / 4 = -(∑ r : Fin (m + 1), x r ^ 2) / 2 := by
      have hterm : ∀ r : Fin (m + 1), (f x r) ^ 2 = 2 * x r ^ 2 := fun r ↦ by
        simp [f, mul_pow, Real.sq_sqrt two_pos.le]
      simp_rw [hterm, ← Finset.mul_sum]; ring
    rw [hsum, hfx, vandermondeProd_smul]
    simp only [K, pow_add]; ring
  have h1 := lintegral_goeTridiagMeasure_eigenvalues_aux m (F := fun _ ↦ 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h1
  change 1 = (ENNReal.ofReal (goeTriConst m / 2 ^ m) *
    ∫⁻ w' in openSimplex m,
      ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) ∂volume) *
    ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
      ENNReal.ofReal (goeUnscaledWeight (m + 1) lam) ∂volume at h1
  rw [hZu_eq] at h1
  have hinv := congrArg (· * Z⁻¹) h1.symm
  rw [← mul_assoc _ (ENNReal.ofReal K) Z, mul_assoc _ Z Z⁻¹,
    ENNReal.mul_inv_cancel hZ_pos.ne' hZ_top, mul_one, one_mul] at hinv
  rw [hZ_inv, ← hinv]
  rw [show (ENNReal.ofReal (goeTriConst m / 2 ^ m) *
      ∫⁻ w' in openSimplex m,
        ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) ∂volume) *
      ENNReal.ofReal K =
      (ENNReal.ofReal K * ENNReal.ofReal (goeTriConst m / 2 ^ m)) *
      ∫⁻ w' in openSimplex m,
        ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) ∂volume by ring,
    ← ENNReal.ofReal_mul hK_pos.le]
  rfl

end SimplexFactorization

/-- **Closed-form GOE normalization constant**: for every `N ≥ 1`, `goeRescaledNormConst N` equals
`(goeMehtaConst N)⁻¹`. -/
theorem goeRescaledNormConst_eq_inv_goeMehtaConst (N : ℕ) (hN : 1 ≤ N) :
    goeRescaledNormConst N = (goeMehtaConst N)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hlin := goeRescaledNormConst_succ_eq_simplex_lintegral m
  rw [lintegral_openSimplex_inv_sqrt_prod_fullWeights m] at hlin
  have hpref_nonneg :
      0 ≤ (Real.sqrt 2) ^ ((m + 1) + (m + 1).choose 2) *
        ((((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) *
          ∏ j : Fin m, ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) /
            Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2))) / 2 ^ m) := by
    refine mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (div_nonneg (mul_nonneg ?_ ?_) (by positivity))
    · exact pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
    · refine Finset.prod_nonneg fun j _ ↦ div_nonneg (Real.rpow_nonneg two_pos.le _) ?_
      have hpos : 0 < ((m - j.1 : ℕ) : ℝ) / 2 := by
        have hj := j.2
        have hsub : 0 < m - j.1 := by omega
        positivity
      exact (Real.Gamma_pos_of_pos hpos).le
  rw [← ENNReal.ofReal_mul hpref_nonneg, goeRescaledNormConst_succ_algebra m] at hlin
  have h1 := (goeRescaledNormConst_pos (m + 1) (by omega)).le
  have h2 := inv_nonneg.mpr (goeMehtaConst_pos (m + 1)).le
  have htoR := congrArg ENNReal.toReal hlin
  rwa [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] at htoR

/-- Inverse form of `goeRescaledNormConst_eq_inv_goeMehtaConst`: for every `N ≥ 1`,
`(goeRescaledNormConst N)⁻¹ = goeMehtaConst N`. -/
theorem inv_goeRescaledNormConst_eq_goeMehtaConst (N : ℕ) (hN : 1 ≤ N) :
    (goeRescaledNormConst N)⁻¹ = goeMehtaConst N := by
  rw [goeRescaledNormConst_eq_inv_goeMehtaConst N hN, inv_inv]

/-- **Selberg--Mehta Weyl-chamber partition function of the GOE**: for every `N ≥ 1`, the integral
of `goeRescaledWeight` over `{x : Fin N → ℝ | StrictAnti x}` equals `goeMehtaConst N`. -/
theorem setIntegral_goeRescaledWeight_eq_goeMehtaConst (N : ℕ) (hN : 1 ≤ N) :
    (∫ x in {x : Fin N → ℝ | StrictAnti x}, goeRescaledWeight x ∂volume) = goeMehtaConst N := by
  have h := inv_goeRescaledNormConst_eq_goeMehtaConst N hN
  rwa [goeRescaledNormConst_def, inv_inv] at h

/-- **Full-space Selberg--Mehta partition function of the GOE**: for every `N ≥ 1`, the integral of
`goeRescaledSymmWeight` over `ℝ^N` equals `N! * goeMehtaConst N`. -/
theorem integral_goeRescaledSymmWeight_eq_factorial_mul_goeMehtaConst (N : ℕ) (hN : 1 ≤ N) :
    (∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume) = (N.factorial : ℝ) * goeMehtaConst N := by
  rw [integral_goeRescaledSymmWeight_eq N hN, setIntegral_goeRescaledWeight_eq_goeMehtaConst N hN]

/-- **Explicit normalized ordered GOE eigenvalue density**: for every `N ≥ 1` and `x : Fin N → ℝ`,
`goeRescaledOrderedDensity N x = goeRescaledWeight x / goeMehtaConst N`. -/
theorem goeRescaledOrderedDensity_eq_div_goeMehtaConst (N : ℕ) (hN : 1 ≤ N) (x : Fin N → ℝ) :
    goeRescaledOrderedDensity N x = goeRescaledWeight x / goeMehtaConst N := by
  rw [goeRescaledOrderedDensity_def, goeRescaledNormConst_eq_inv_goeMehtaConst N hN, inv_mul_eq_div]

/-! ### Explicit `N = 1` and `N = 2` ordered eigenvalue densities and concrete witnesses -/

/-- For `N = 1`, `goeRescaledOrderedDensity 1` coincides with the standard normal density
`exp (-x 0 ^ 2 / 2) / √(2π)`. -/
theorem goeRescaledOrderedDensity_one (x : Fin 1 → ℝ) :
    goeRescaledOrderedDensity 1 x = Real.exp (-x 0 ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  rw [goeRescaledOrderedDensity_eq_div_goeMehtaConst 1 le_rfl, goeRescaledWeight_one_card,
    goeMehtaConst_one]

/-- For `N = 2`, `goeRescaledOrderedDensity 2 x` equals
`exp (-(x 0 ^ 2 + x 1 ^ 2) / 2) * (x 0 - x 1) / (2 * √π)`. -/
theorem goeRescaledOrderedDensity_two (x : Fin 2 → ℝ) :
    goeRescaledOrderedDensity 2 x =
      Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2) * (x 0 - x 1) / (2 * Real.sqrt Real.pi) := by
  rw [goeRescaledOrderedDensity_eq_div_goeMehtaConst 2 (by omega), goeRescaledWeight_def,
    goeMehtaConst_two, Fin.sum_univ_two, vandermondeProd_eq_prod_Ioi, Fin.prod_univ_two]
  have h0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  rw [h0, h1]
  simp

/-- Positive non-vacuity witness inside the `N = 2` open Weyl chamber: `![1, -1]` is strictly
decreasing and has ordered GOE density `exp (-1) / √π > 0`. -/
theorem goeRescaledOrderedDensity_two_one_neg_one :
    StrictAnti (![1, -1] : Fin 2 → ℝ) ∧
      goeRescaledOrderedDensity 2 ![1, -1] = Real.exp (-1) / Real.sqrt Real.pi ∧
      0 < goeRescaledOrderedDensity 2 ![1, -1] := by
  have hsa : StrictAnti (![1, -1] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hval : goeRescaledOrderedDensity 2 ![1, -1] = Real.exp (-1) / Real.sqrt Real.pi := by
    rw [goeRescaledOrderedDensity_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hexp : -((1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) / 2 = -1 := by norm_num
    rw [hexp]
    ring
  refine ⟨hsa, hval, ?_⟩
  rw [hval]
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos)

/-- Negative witness outside the `N = 2` open Weyl chamber: `![-1, 1]` is not strictly decreasing
and the un-truncated algebraic formula `goeRescaledOrderedDensity 2 ![-1, 1]` evaluates to
`-exp (-1) / √π < 0`. -/
theorem goeRescaledOrderedDensity_two_neg_one_one :
    ¬ StrictAnti (![-1, 1] : Fin 2 → ℝ) ∧
      goeRescaledOrderedDensity 2 ![-1, 1] = -Real.exp (-1) / Real.sqrt Real.pi ∧
      goeRescaledOrderedDensity 2 ![-1, 1] < 0 := by
  have hnsa : ¬ StrictAnti (![-1, 1] : Fin 2 → ℝ) := by
    intro h
    have h01 := h (show (0 : Fin 2) < 1 by decide)
    norm_num at h01
  have hval : goeRescaledOrderedDensity 2 ![-1, 1] = -Real.exp (-1) / Real.sqrt Real.pi := by
    rw [goeRescaledOrderedDensity_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hexp : -((-1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / 2 = -1 := by norm_num
    rw [hexp]
    ring
  refine ⟨hnsa, hval, ?_⟩
  rw [hval, neg_div]
  exact neg_lt_zero.mpr (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos))

end ProbabilityTheory
