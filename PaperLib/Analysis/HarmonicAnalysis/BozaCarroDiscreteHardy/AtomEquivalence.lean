/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomicHardy

import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.CubeProjections
import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.ExponentEquivalence
import Mathlib.LinearAlgebra.Lagrange

/-!
# Moment-Order `s`-Independence and Full `(q, s)`-Equivalence on `ℤ^n`

Moment-order independence `(p, ∞, s₀) → (p, ∞, s₁)` and full `(q, s)` equivalence for discrete
atomic Hardy spaces `H^{p, q, s}_{at}(ℤ^n)` (`1 ≤ n`, `0 < p ≤ 1`, `1 ≤ q ≤ ∞`, `p < q`,
`discreteHardyOrder n p ≤ s`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Shifted multivariate Taylor-coefficient Markov and polynomial tail bounds**:
   `PaperLib.BozaCarroDiscreteHardy.exists_poly_taylorCoeff_markov_le` and
   `PaperLib.BozaCarroDiscreteHardy.exists_poly_tail_le_of_subset` via Lagrange interpolation and
   discrete
   Markov inequality.
2. **Moment-order `s`-independence (`(p, ∞, s₀) → (p, ∞, s₁)`)**:
   upward dyadic telescoping of `discreteCubePolyProj` proving
   `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_le_of_atom_order` and
   `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_le_mul_of_order`.
3. **Full `(q, s)` equivalence**:
   `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_equiv_of_admissible` and
   `PaperLib.BozaCarroDiscreteHardy.memDiscreteAtomicHardy_iff_of_admissible`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.exists_poly_taylorCoeff_markov_le`,
  `PaperLib.BozaCarroDiscreteHardy.exists_poly_tail_le_of_subset`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_le_of_atom_order`,
  `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_le_mul_of_order`,
  `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_equiv_of_admissible`,
  `PaperLib.BozaCarroDiscreteHardy.memDiscreteAtomicHardy_iff_of_admissible`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

section MomentSIndependence

private lemma polyIdxFinset_zero {n : ℕ} : polyIdxFinset n 0 = {0} := by
  ext β; simp only [mem_polyIdxFinset, Finset.mem_singleton, Nat.le_zero]
  exact ⟨fun h ↦ funext fun l ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans h.le),
    fun h ↦ by simp [h]⟩

private lemma star_mem_polySubmodule {n d : ℕ} {P : (Fin n → ℤ) → ℂ}
    (hP : P ∈ polySubmodule n d) : (fun j ↦ star (P j)) ∈ polySubmodule n d := by
  obtain ⟨c, rfl⟩ := isPolyOfDeg_iff.mp ((isPolyOfDeg_def d P).mp hP)
  have hfun : (fun j : Fin n → ℤ ↦ star (∑ β ∈ polyIdxFinset n d, c β * multiPow j β)) =
      ∑ β ∈ polyIdxFinset n d, star (c β) • fun j : Fin n → ℤ ↦ multiPow j β := by
    ext j; simp only [star_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_mul',
      multiPow_def, star_prod, star_pow, Complex.star_def, map_intCast]
  rw [hfun]; exact Submodule.sum_mem _ fun β hβ ↦
    Submodule.smul_mem _ _ (multiPow_mem_polySubmodule (mem_polyIdxFinset.mp hβ))

private lemma norm_int_sub_cube_le {n : ℕ} {a j : Fin n → ℤ} {L : ℕ}
    (hj : j ∈ discreteCube a L) (l : Fin n) : ‖((j - a) l : ℂ)‖ ≤ (L : ℝ) := by
  have hl := (mem_discreteCube.mp hj) l
  rw [Pi.sub_apply, Complex.norm_intCast, abs_le]
  exact ⟨by exact_mod_cast (by omega : -(L : ℤ) ≤ j l - a l),
    by exact_mod_cast (by omega : j l - a l ≤ L)⟩

private lemma rpow_neg_inv_mul_self {x p : ℝ} (hx : 0 < x) (hp : p ≠ 0) :
    (x ^ (-p⁻¹)) ^ p * x = 1 := by
  rw [← Real.rpow_mul hx.le, neg_mul, inv_mul_cancel₀ hp, Real.rpow_neg_one, inv_mul_cancel₀ hx.ne']

/-- Shifted multivariate Taylor-coefficient Markov bound on discrete cubes: for `s + 1 ≤ L`,
every degree-`≤ s` polynomial `P` expands in shifted monomials `multiPow (j - a) β` with
coefficients bounded by `C * L^{-|β|} * √(L^{-n} ∑_{i ∈ Q_{a,L}} ‖P i‖^2)`. -/
theorem exists_poly_taylorCoeff_markov_le (n s : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Fin n → ℤ) (L : ℕ), s + 1 ≤ L →
      ∀ (P : (Fin n → ℤ) → ℂ), IsPolyOfDeg s P →
      ∃ c : (Fin n → ℕ) → ℂ,
        (∀ j : Fin n → ℤ, P j = ∑ β ∈ polyIdxFinset n s, c β * multiPow (j - a) β) ∧
        (∀ β ∈ polyIdxFinset n s,
          ‖c β‖ * (L : ℝ) ^ (∑ l : Fin n, β l) ≤
            C * √(((L ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a L, ‖P i‖ ^ 2)) := by
  obtain ⟨Cm, hCm, hmarkov⟩ := exists_discrete_poly_markov n s
  let lagCoeff : ℕ → ℕ → ℂ := fun u k ↦
    (Lagrange.basis (Finset.range (s + 1)) (Nat.cast : ℕ → ℂ) u).coeff k
  let Clag : ℝ := ∑ β ∈ polyIdxFinset n s,
    ∑ m : Fin n → Fin (s + 1), ∏ l : Fin n, ‖lagCoeff (m l) (β l)‖ + 1
  have hClag : 0 < Clag := by
    have : 0 ≤ ∑ β ∈ polyIdxFinset n s,
        ∑ m : Fin n → Fin (s + 1), ∏ l : Fin n, ‖lagCoeff (m l) (β l)‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let C : ℝ := Cm * (max 1 (2 * s : ℝ)) ^ s * Clag
  have hC : 0 < C :=
    mul_pos (mul_pos hCm (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)) hClag
  refine ⟨C, hC, fun a L hL P hP ↦ ?_⟩
  let P_shift : (Fin n → ℤ) → ℂ := fun j ↦ P (j + a)
  have hP_shift : IsPolyOfDeg s P_shift :=
    (isPolyOfDeg_def s P_shift).mpr (translate_mem_polySubmodule ((isPolyOfDeg_def s P).mp hP) a)
  obtain ⟨c, hc_eq⟩ := isPolyOfDeg_iff.mp hP_shift
  have hc_sub : ∀ j : Fin n → ℤ, P j = ∑ β ∈ polyIdxFinset n s, c β * multiPow (j - a) β :=
    fun j ↦ by simpa [P_shift, sub_add_cancel] using congrFun hc_eq (j - a)
  have hL2 : ∑ i ∈ discreteCube (0 : Fin n → ℤ) L, ‖P_shift i‖ ^ 2 =
      ∑ i ∈ discreteCube a L, ‖P i‖ ^ 2 := by
    refine Finset.sum_bij (fun i _ ↦ i + a) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun j hj ↦ ⟨j - a, ?_, sub_add_cancel j a⟩) (fun _ _ ↦ rfl)
    · rw [mem_discreteCube] at hi ⊢; intro l; have hl := hi l
      simp only [Pi.zero_apply, zero_add] at hl; simp only [Pi.add_apply]; omega
    · rw [mem_discreteCube] at hj ⊢; intro l; have hl := hj l
      simp only [Pi.zero_apply, zero_add, Pi.sub_apply]; omega
  refine ⟨c, hc_sub, fun β hβ ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
  · obtain rfl : β = 0 := Finset.mem_singleton.mp (polyIdxFinset_zero ▸ hβ)
    have h0_mem : (0 : Fin n → ℤ) ∈ discreteCube (0 : Fin n → ℤ) L := by
      rw [mem_discreteCube]; intro l; simp; omega
    have hP0 : P_shift 0 = c 0 := by rw [hc_eq]; simp [polyIdxFinset_zero, multiPow_zero_exp]
    have hm := hmarkov L hL P_shift hP_shift 0 h0_mem; rw [hP0, hL2] at hm
    have hCle : Cm ≤ C := by
      dsimp only [C, Clag]; rw [pow_zero, mul_one]; exact le_mul_of_one_le_right hCm.le (by
        have hnn : 0 ≤ ∑ β ∈ polyIdxFinset n 0, ∑ m : Fin n → Fin (0 + 1),
            ∏ l : Fin n, ‖lagCoeff (m l) (β l)‖ :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        linarith)
    simpa using hm.trans (mul_le_mul_of_nonneg_right hCle (Real.sqrt_nonneg _))
  · let step : ℕ := (L - 1) / s
    have hstep_pos : 1 ≤ step := Nat.div_pos (by omega) hs_pos
    have hstep_ub : s * step ≤ L - 1 := Nat.mul_div_le (L - 1) s
    have hL_le_step : (L : ℝ) ≤ (2 * s : ℝ) * (step : ℝ) := by
      have hlt := Nat.lt_mul_div_succ (L - 1) hs_pos
      have hlt' : L ≤ s * (step + 1) := by dsimp only [step]; omega
      exact_mod_cast (by nlinarith : L ≤ 2 * s * step)
    have h1d : ∀ d ≤ s, ∀ k : ℕ,
        ∑ u ∈ Finset.range (s + 1), (u : ℂ) ^ d * lagCoeff u k = if k = d then 1 else 0 := by
      intro d hd k
      have hinj : Set.InjOn (Nat.cast : ℕ → ℂ) (Finset.range (s + 1)) := fun _ _ _ _ h ↦
        Nat.cast_injective h
      have hdeg : (Polynomial.X ^ d : Polynomial ℂ).degree <
          ((Finset.range (s + 1)).card : WithBot ℕ) := by
        rw [Finset.card_range]
        exact (Polynomial.degree_X_pow_le d).trans_lt (Nat.cast_lt.mpr (by omega))
      have hint := Lagrange.eq_interpolate hinj hdeg
      rw [Lagrange.interpolate_apply] at hint
      have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hint
      simp only [Polynomial.coeff_X_pow, Polynomial.eval_X_pow] at hcoeff
      have hsum_c : (∑ u ∈ Finset.range (s + 1), Polynomial.C ((u : ℂ) ^ d) *
            Lagrange.basis (Finset.range (s + 1)) Nat.cast u).coeff k =
          ∑ u ∈ Finset.range (s + 1), (u : ℂ) ^ d * lagCoeff u k := by
        change (Polynomial.lcoeff ℂ k) (∑ u ∈ Finset.range (s + 1),
          Polynomial.C ((u : ℂ) ^ d) * Lagrange.basis (Finset.range (s + 1)) Nat.cast u) = _
        rw [map_sum]; exact Finset.sum_congr rfl fun u _ ↦ by
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
      rw [← hsum_c, ← hcoeff]
    have hortho : ∀ γ ∈ polyIdxFinset n s,
        (∑ m : Fin n → Fin (s + 1),
          multiPow (fun l ↦ (m l : ℤ)) γ * ∏ l : Fin n, lagCoeff (m l) (β l)) =
          if β = γ then (1 : ℂ) else 0 := fun γ hγ ↦ by
      have hsum_prod : (∑ m : Fin n → Fin (s + 1),
          multiPow (fun l ↦ (m l : ℤ)) γ * ∏ l : Fin n, lagCoeff (m l) (β l)) =
          ∏ l : Fin n, ∑ u : Fin (s + 1), (u : ℂ) ^ (γ l) * lagCoeff u (β l) := by
        rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
          simp only [multiPow_def, Int.cast_natCast, Finset.prod_mul_distrib]
      have hfac : ∀ l : Fin n, ∑ u : Fin (s + 1), (u : ℂ) ^ (γ l) * lagCoeff u (β l) =
          if β l = γ l then (1 : ℂ) else 0 := fun l ↦ by
        rw [Fin.sum_univ_eq_sum_range (fun u : ℕ ↦ (u : ℂ) ^ (γ l) * lagCoeff u (β l)) (s + 1)]
        exact h1d (γ l) ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans
          (mem_polyIdxFinset.mp hγ)) (β l)
      rw [hsum_prod]; simp_rw [hfac]
      by_cases h : β = γ
      · subst h; simp
      · obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp h
        rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]
        exact Finset.prod_eq_zero (Finset.mem_univ l₀)
          (ite_eq_right_iff.mpr fun h' ↦ False.elim (hl₀ h'))
    let x : (Fin n → Fin (s + 1)) → Fin n → ℤ := fun m l ↦ (m l : ℤ) * (step : ℤ)
    have hx_mem : ∀ m : Fin n → Fin (s + 1), x m ∈ discreteCube (0 : Fin n → ℤ) L := fun m ↦ by
      rw [mem_discreteCube]; intro l; simp only [x, Pi.zero_apply, zero_add]
      have h1 : (m l : ℕ) * step ≤ s * step :=
        Nat.mul_le_mul_right step (Nat.lt_succ_iff.mp (m l).isLt)
      exact ⟨mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        by exact_mod_cast (by omega : _ < L)⟩
    have hcoeff_sum : ∑ m : Fin n → Fin (s + 1),
        P_shift (x m) * ∏ l : Fin n, lagCoeff (m l) (β l) =
        c β * (step : ℂ) ^ (∑ l : Fin n, β l) := by
      have h1 : ∀ m, P_shift (x m) * ∏ l : Fin n, lagCoeff (m l) (β l) =
          ∑ γ ∈ polyIdxFinset n s, c γ * (step : ℂ) ^ (∑ l : Fin n, γ l) *
            (multiPow (fun l ↦ (m l : ℤ)) γ * ∏ l : Fin n, lagCoeff (m l) (β l)) := fun m ↦ by
        rw [hc_eq, Finset.sum_mul]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
        have hmp : multiPow (x m) γ =
            (step : ℂ) ^ (∑ l : Fin n, γ l) * multiPow (fun l ↦ (m l : ℤ)) γ := by
          simp only [multiPow_def, x, Int.cast_mul, Int.cast_natCast, mul_pow,
            Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_comm]
        rw [hmp]; ring
      simp_rw [h1]; rw [Finset.sum_comm]
      have h2 : ∑ γ ∈ polyIdxFinset n s, ∑ m : Fin n → Fin (s + 1),
          c γ * (step : ℂ) ^ (∑ l : Fin n, γ l) *
            (multiPow (fun l ↦ (m l : ℤ)) γ * ∏ l : Fin n, lagCoeff (m l) (β l)) =
          ∑ γ ∈ polyIdxFinset n s, c γ * (step : ℂ) ^ (∑ l : Fin n, γ l) *
            (if β = γ then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl fun γ hγ ↦ by rw [← Finset.mul_sum, hortho γ hγ]
      rw [h2, Finset.sum_eq_single β (fun γ _ hne ↦ by simp [hne.symm]) (fun hnot ↦ absurd hβ hnot)]
      simp
    have hstep_bd : ‖c β‖ * (step : ℝ) ^ (∑ l : Fin n, β l) ≤
        Clag * (Cm * √(((L ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a L, ‖P i‖ ^ 2)) := by
      have hnorm_eq : ‖c β * (step : ℂ) ^ (∑ l : Fin n, β l)‖ =
          ‖c β‖ * (step : ℝ) ^ (∑ l : Fin n, β l) := by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
      rw [← hnorm_eq, ← hcoeff_sum]
      refine (norm_sum_le _ _).trans ?_
      have hle_sum : ∑ m : Fin n → Fin (s + 1),
            ‖P_shift (x m) * ∏ l : Fin n, lagCoeff (m l) (β l)‖ ≤
          (∑ m : Fin n → Fin (s + 1), ∏ l : Fin n, ‖lagCoeff (m l) (β l)‖) *
            (Cm * √(((L ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a L, ‖P i‖ ^ 2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [norm_mul, norm_prod, mul_comm (∏ l, ‖lagCoeff (m l) (β l)‖)]
        exact mul_le_mul_of_nonneg_right
          (by simpa [hL2] using hmarkov L hL P_shift hP_shift (x m) (hx_mem m))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      refine hle_sum.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCm.le (Real.sqrt_nonneg _)))
      have hle1 := Finset.single_le_sum (f := fun β' ↦
        ∑ m : Fin n → Fin (s + 1), ∏ l : Fin n, ‖lagCoeff (m l) (β' l)‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hβ
      dsimp only [Clag]; linarith
    have hL_pow : (L : ℝ) ^ (∑ l : Fin n, β l) ≤
        (max 1 (2 * s : ℝ)) ^ s * (step : ℝ) ^ (∑ l : Fin n, β l) :=
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (hL_le_step.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))) _).trans_eq
        (mul_pow _ _ _)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_max_left _ _) (mem_polyIdxFinset.mp hβ))
        (pow_nonneg (Nat.cast_nonneg _) _))
    calc
      ‖c β‖ * (L : ℝ) ^ (∑ l : Fin n, β l)
        ≤ (max 1 (2 * s : ℝ)) ^ s * (‖c β‖ * (step : ℝ) ^ (∑ l : Fin n, β l)) := by
          nlinarith [mul_le_mul_of_nonneg_left hL_pow (norm_nonneg (c β))]
      _ ≤ (max 1 (2 * s : ℝ)) ^ s *
            (Clag * (Cm * √(((L ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a L, ‖P i‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hstep_bd (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
      _ = C * √(((L ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a L, ‖P i‖ ^ 2) := by
          dsimp only [C]; ring

private lemma multiPow_sub_eq_sum_binom {n : ℕ} (j a₀ a₁ : Fin n → ℤ) (γ : Fin n → ℕ) :
    multiPow (j - a₁) γ =
      ∑ α ∈ Fintype.piFinset (fun l : Fin n ↦ Finset.range (γ l + 1)),
        (∏ l : Fin n, ((γ l).choose (α l) : ℂ)) * multiPow (j - a₀) α *
          multiPow (a₀ - a₁) (γ - α) := by
  have hsub_add : ∀ l : Fin n, ((j - a₁) l : ℂ) = ((j - a₀) l : ℂ) + ((a₀ - a₁) l : ℂ) :=
    fun l ↦ by simp only [Pi.sub_apply]; push_cast; ring
  have hprod : multiPow (j - a₁) γ = ∏ l : Fin n, ∑ k : Fin (γ l + 1),
      ((γ l).choose (k : ℕ) : ℂ) * ((j - a₀) l : ℂ) ^ (k : ℕ) *
        ((a₀ - a₁) l : ℂ) ^ (γ l - (k : ℕ)) := by
    rw [multiPow_def]; refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [hsub_add l, add_pow, ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ((j - a₀) l : ℂ) ^ k * ((a₀ - a₁) l : ℂ) ^ (γ l - k) * ((γ l).choose k : ℂ)) (γ l + 1)]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_bij (fun α _ l ↦ (α l : ℕ))
    (fun α _ ↦ Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (α l).isLt)
    (fun _ _ _ _ h ↦ funext fun l ↦ Fin.ext (congrFun h l))
    (fun α hα ↦ ⟨fun l ↦ ⟨α l, Finset.mem_range.mp (Fintype.mem_piFinset.mp hα l)⟩,
      Finset.mem_univ _, rfl⟩)
    (fun α _ ↦ by simp only [multiPow_def, Finset.prod_mul_distrib, Pi.sub_apply])

private lemma polySubmodule_shift_smul_mem {n s₀ : ℕ} (a₀ : Fin n → ℤ) (w : ℂ)
    {α : Fin n → ℕ} (hα : ∑ l : Fin n, α l ≤ s₀) :
    (w • fun j : Fin n → ℤ ↦ multiPow (j - a₀) α) ∈ polySubmodule n s₀ :=
  Submodule.smul_mem _ w (by
    simpa only [sub_eq_add_neg] using translate_mem_polySubmodule (multiPow_mem_polySubmodule hα)
      (-a₀))

/-- Polynomial Taylor tail estimate on nested discrete cubes `Q_{a₀, L₀} ⊆ Q_{a₁, L₁}`
(`1 ≤ n`, `1 ≤ L₀`, `s₁ + 1 ≤ L₁`): every `P ∈ polySubmodule n s₁` decomposes as
`P_lo + (P - P_lo)` with `P_lo ∈ polySubmodule n s₀` and
`‖P j - P_lo j‖ ≤ C * (L₀ / L₁)^{s₀ + 1} * √(L₁^{-n} ∑ |P|^2)` uniformly for `j ∈ Q_{a₀, L₀}`.
-/
theorem exists_poly_tail_le_of_subset (n s₀ s₁ : ℕ) (hn : 1 ≤ n) :
    ∃ C > (0 : ℝ), ∀ (a₀ a₁ : Fin n → ℤ) (L₀ L₁ : ℕ),
      1 ≤ L₀ → s₁ + 1 ≤ L₁ → discreteCube a₀ L₀ ⊆ discreteCube a₁ L₁ →
      ∀ (P : (Fin n → ℤ) → ℂ), P ∈ polySubmodule n s₁ →
      ∃ P_lo ∈ polySubmodule n s₀, ∀ j ∈ discreteCube a₀ L₀,
        ‖P j - P_lo j‖ ≤
          C * ((L₀ : ℝ) / L₁) ^ (s₀ + 1) *
            √(((L₁ ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a₁ L₁, ‖P i‖ ^ 2) := by
  obtain ⟨Ct, hCt, htaylor⟩ := exists_poly_taylorCoeff_markov_le n s₁
  let B : (Fin n → ℕ) → Finset (Fin n → ℕ) := fun γ ↦
    Fintype.piFinset fun l : Fin n ↦ Finset.range (γ l + 1)
  let Ccomb : ℝ := ∑ γ ∈ polyIdxFinset n s₁, ∑ α ∈ B γ,
    ∏ l : Fin n, ((γ l).choose (α l) : ℝ) + 1
  have hCcomb : 0 < Ccomb := by
    have : 0 ≤ ∑ γ ∈ polyIdxFinset n s₁, ∑ α ∈ B γ,
        ∏ l : Fin n, ((γ l).choose (α l) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  refine ⟨Ct * Ccomb, mul_pos hCt hCcomb, fun a₀ a₁ L₀ L₁ hL₀ hL₁ hsub P hP ↦ ?_⟩
  obtain ⟨c, hc_eq, hc_bd⟩ := htaylor a₁ L₁ hL₁ P ((isPolyOfDeg_def s₁ P).mpr hP)
  let P_lo : (Fin n → ℤ) → ℂ := ∑ γ ∈ polyIdxFinset n s₁,
    ∑ α ∈ (B γ).filter (fun α ↦ ∑ l : Fin n, α l ≤ s₀),
      (c γ * (∏ l : Fin n, ((γ l).choose (α l) : ℂ)) * multiPow (a₀ - a₁) (γ - α)) •
        fun j : Fin n → ℤ ↦ multiPow (j - a₀) α
  have hP_lo_mem : P_lo ∈ polySubmodule n s₀ :=
    Submodule.sum_mem _ fun γ _ ↦ Submodule.sum_mem _ fun α hα ↦
      polySubmodule_shift_smul_mem a₀ _ (Finset.mem_filter.mp hα).2
  have hP_lo_apply : ∀ j : Fin n → ℤ, P_lo j = ∑ γ ∈ polyIdxFinset n s₁,
      c γ * ∑ α ∈ (B γ).filter (fun α ↦ ∑ l : Fin n, α l ≤ s₀),
        (∏ l : Fin n, ((γ l).choose (α l) : ℂ)) * multiPow (j - a₀) α *
          multiPow (a₀ - a₁) (γ - α) := fun j ↦ by
    dsimp only [P_lo]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
  have hdiff_eq : ∀ j : Fin n → ℤ, P j - P_lo j = ∑ γ ∈ polyIdxFinset n s₁,
      c γ * ∑ α ∈ (B γ).filter (fun α ↦ s₀ + 1 ≤ ∑ l : Fin n, α l),
        (∏ l : Fin n, ((γ l).choose (α l) : ℂ)) * multiPow (j - a₀) α *
          multiPow (a₀ - a₁) (γ - α) := fun j ↦ by
    rw [hc_eq j, hP_lo_apply j]
    simp_rw [multiPow_sub_eq_sum_binom j a₀ a₁, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun γ _ ↦ congrArg (c γ * ·) ?_
    have hsplit := Finset.sum_filter_add_sum_filter_not (B γ) (fun α ↦ ∑ l : Fin n, α l ≤ s₀)
      (fun α ↦ (∏ l : Fin n, ((γ l).choose (α l) : ℂ)) *
        multiPow (j - a₀) α * multiPow (a₀ - a₁) (γ - α))
    dsimp only [B] at hsplit ⊢; rw [← hsplit, add_sub_cancel_left]
    exact Finset.sum_congr (by ext α; simp only [Finset.mem_filter, not_le, Nat.lt_iff_add_one_le])
      fun _ _ ↦ rfl
  have ha₀_mem : a₀ ∈ discreteCube a₁ L₁ := hsub (by rw [mem_discreteCube]; intro l; omega)
  have hL₀_le_L₁ : L₀ ≤ L₁ := by
    let jtop : Fin n → ℤ := fun i ↦ a₀ i + (L₀ - 1 : ℕ)
    have h1 := (mem_discreteCube.mp ha₀_mem) ⟨0, hn⟩
    have hjtop_mem : jtop ∈ discreteCube a₀ L₀ :=
      mem_discreteCube.mpr fun i ↦ by dsimp only [jtop]; omega
    have h2 := (mem_discreteCube.mp (hsub hjtop_mem)) ⟨0, hn⟩
    have h2val : jtop ⟨0, hn⟩ = a₀ ⟨0, hn⟩ + (L₀ - 1 : ℕ) := rfl
    rw [h2val] at h2
    omega
  have hratio_le : (L₀ : ℝ) / L₁ ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hL₀_le_L₁) (Nat.cast_nonneg _)
  have hL₁_pos : (0 : ℝ) < L₁ := by exact_mod_cast (by omega : 0 < L₁)
  refine ⟨P_lo, hP_lo_mem, fun j hj ↦ ?_⟩
  rw [hdiff_eq j]
  set E := √(((L₁ ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a₁ L₁, ‖P i‖ ^ 2)
  have hterm : ∀ γ ∈ polyIdxFinset n s₁,
      ‖c γ * ∑ α ∈ (B γ).filter (fun α ↦ s₀ + 1 ≤ ∑ l : Fin n, α l),
        (∏ l : Fin n, ((γ l).choose (α l) : ℂ)) * multiPow (j - a₀) α *
          multiPow (a₀ - a₁) (γ - α)‖ ≤
        (Ct * ((L₀ : ℝ) / L₁) ^ (s₀ + 1) * E) *
          ∑ α ∈ B γ, ∏ l : Fin n, ((γ l).choose (α l) : ℝ) := fun γ hγ ↦ by
    have hinner : ‖∑ α ∈ (B γ).filter (fun α ↦ s₀ + 1 ≤ ∑ l : Fin n, α l),
          (∏ l : Fin n, ((γ l).choose (α l) : ℂ)) * multiPow (j - a₀) α *
            multiPow (a₀ - a₁) (γ - α)‖ ≤
        ∑ α ∈ (B γ).filter (fun α ↦ s₀ + 1 ≤ ∑ l : Fin n, α l),
          (∏ l : Fin n, ((γ l).choose (α l) : ℝ)) *
            ((L₀ : ℝ) ^ (∑ l : Fin n, α l) * (L₁ : ℝ) ^ (∑ l : Fin n, (γ l - α l))) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
      rw [norm_mul, norm_mul, norm_prod, show ∏ l : Fin n, ‖((γ l).choose (α l) : ℂ)‖ =
        ∏ l : Fin n, ((γ l).choose (α l) : ℝ) from Finset.prod_congr rfl fun _ _ ↦ by simp,
          mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _)
        (pow_nonneg (Nat.cast_nonneg _) _)) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      · rw [multiPow_def, norm_prod, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_int_sub_cube_le hj l) _
      · rw [multiPow_def, norm_prod, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_int_sub_cube_le ha₀_mem l) _
    have hpow_le : ∀ α ∈ (B γ).filter (fun α ↦ s₀ + 1 ≤ ∑ l : Fin n, α l),
        ‖c γ‖ * ((L₀ : ℝ) ^ (∑ l : Fin n, α l) * (L₁ : ℝ) ^ (∑ l : Fin n, (γ l - α l))) ≤
          Ct * ((L₀ : ℝ) / L₁) ^ (s₀ + 1) * E := fun α hα ↦ by
      have hsum_eq : ∑ l : Fin n, α l + ∑ l : Fin n, (γ l - α l) = ∑ l : Fin n, γ l := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ ↦
          Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp
            ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hα).1) l)))
      have hdiv_eq : (L₀ : ℝ) ^ (∑ l : Fin n, α l) * (L₁ : ℝ) ^ (∑ l : Fin n, (γ l - α l)) =
          ((L₀ : ℝ) / L₁) ^ (∑ l : Fin n, α l) * (L₁ : ℝ) ^ (∑ l : Fin n, γ l) := by
        rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hL₁_pos.ne'), mul_assoc,
          ← pow_add, add_comm (∑ l, (γ l - α l)), hsum_eq]
      rw [hdiv_eq, mul_left_comm]
      have hratio_pow := pow_le_pow_of_le_one (div_nonneg (Nat.cast_nonneg _) hL₁_pos.le)
        hratio_le (Finset.mem_filter.mp hα).2
      exact (mul_le_mul hratio_pow (hc_bd γ hγ)
        (mul_nonneg (norm_nonneg _) (pow_nonneg hL₁_pos.le _))
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hL₁_pos.le) _)).trans_eq (by ring)
    rw [norm_mul]
    calc
      ‖c γ‖ * ‖∑ α ∈ (B γ).filter (fun α ↦ s₀ + 1 ≤ ∑ l : Fin n, α l),
          (∏ l : Fin n, ((γ l).choose (α l) : ℂ)) * multiPow (j - a₀) α *
            multiPow (a₀ - a₁) (γ - α)‖
        ≤ ∑ α ∈ (B γ).filter (fun α ↦ s₀ + 1 ≤ ∑ l : Fin n, α l),
            (∏ l : Fin n, ((γ l).choose (α l) : ℝ)) *
              (‖c γ‖ * ((L₀ : ℝ) ^ (∑ l : Fin n, α l) * (L₁ : ℝ) ^ (∑ l : Fin n, (γ l -
                α l)))) := by
          refine (mul_le_mul_of_nonneg_left hinner (norm_nonneg _)).trans_eq ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ α ∈ (B γ).filter (fun α ↦ s₀ + 1 ≤ ∑ l : Fin n, α l),
            (∏ l : Fin n, ((γ l).choose (α l) : ℝ)) * (Ct * ((L₀ : ℝ) / L₁) ^ (s₀ + 1) * E) :=
          Finset.sum_le_sum fun α hα ↦ mul_le_mul_of_nonneg_left (hpow_le α hα)
            (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      _ ≤ (Ct * ((L₀ : ℝ) / L₁) ^ (s₀ + 1) * E) *
            ∑ α ∈ B γ, ∏ l : Fin n, ((γ l).choose (α l) : ℝ) := by
          rw [← Finset.sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg hCt.le
              (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hL₁_pos.le) _)) (Real.sqrt_nonneg _))
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans ?_
  rw [← Finset.mul_sum]
  have hCcomb_le : (∑ γ ∈ polyIdxFinset n s₁, ∑ α ∈ B γ, ∏ l : Fin n,
      ((γ l).choose (α l) : ℝ)) ≤ Ccomb := by dsimp only [Ccomb]; linarith
  exact (mul_le_mul_of_nonneg_left hCcomb_le
    (mul_nonneg (mul_nonneg hCt.le (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hL₁_pos.le) _))
      (Real.sqrt_nonneg _))).trans_eq (by ring)

private lemma discreteAtomicHardyEPow_top_le_of_tsum_bound {n : ℕ} {p : ℝ} (hp₀ : 0 < p) {s : ℕ}
    {Q : ℕ → Finset (Fin n → ℤ)} (hQ : ∀ k : ℕ, IsDiscreteCube (Q k))
    {g : ℕ → (Fin n → ℤ) → ℂ} (hsupp : ∀ k j, j ∉ Q k → g k j = 0)
    (hmom : ∀ k (β : Fin n → ℕ), (∑ l : Fin n, β l) ≤ s → ∑ j ∈ Q k, multiPow j β * g k j = 0)
    {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k) (hnorm : ∀ k j, ‖g k j‖ ≤ B k)
    (hsumB : Summable B) (hsumE : Summable fun k : ℕ ↦ B k ^ p * ((Q k).card : ℝ))
    {f : (Fin n → ℤ) → ℂ}
    (htend : ∀ j : Fin n → ℤ, Tendsto (fun K ↦ ∑ k ∈ Finset.range K, g k j) atTop (𝓝 (f j))) :
    discreteAtomicHardyEPow n p ∞ s f ≤ ENNReal.ofReal (∑' k : ℕ, B k ^ p * ((Q k).card : ℝ)) := by
  let lam : ℕ → ℂ := fun k ↦ if B k = 0 then 0 else ((B k * ((Q k).card : ℝ) ^ p⁻¹ : ℝ) : ℂ)
  let atom : ℕ → (Fin n → ℤ) → ℂ := fun k ↦
    if B k = 0 then 0 else ((((B k * ((Q k).card : ℝ) ^ p⁻¹)⁻¹ : ℝ) : ℂ) • g k)
  have hlam_rpow : ∀ k, ‖lam k‖ ^ p = B k ^ p * ((Q k).card : ℝ) := fun k ↦ by
    dsimp only [lam]; split_ifs with hk
    · simp [hk, Real.zero_rpow hp₀.ne']
    · have hBk : 0 < B k := lt_of_le_of_ne (hB k) (Ne.symm hk)
      have hQk : (0 : ℝ) < ((Q k).card : ℝ) := Nat.cast_pos.mpr (hQ k).card_pos
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos hBk (Real.rpow_pos_of_pos hQk _)),
        Real.mul_rpow hBk.le (Real.rpow_nonneg hQk.le _), ← Real.rpow_mul hQk.le,
        inv_mul_cancel₀ hp₀.ne', Real.rpow_one]
  have hdec : IsDiscreteAtomicDecomp p ∞ s f lam Q atom :=
    { atom := fun k ↦ by
        dsimp only [atom]; split_ifs with hk
        · exact isDiscretePQAtom_zero p ∞ s (hQ k)
        · refine isDiscretePQAtom_top_iff.mpr
            ⟨hQ k, fun j hj ↦ by simp [hsupp k j hj], fun j ↦ ?_, fun β hβ ↦ ?_⟩
          · have hBk : 0 < B k := lt_of_le_of_ne (hB k) (Ne.symm hk)
            have hQk : (0 : ℝ) < ((Q k).card : ℝ) := Nat.cast_pos.mpr (hQ k).card_pos
            let c : ℝ := (B k * ((Q k).card : ℝ) ^ p⁻¹)⁻¹
            have hc : 0 < c := inv_pos.mpr (mul_pos hBk (Real.rpow_pos_of_pos hQk _))
            change ‖(c : ℂ) * g k j‖ ≤ ((Q k).card : ℝ) ^ (-p⁻¹)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
            calc
              c * ‖g k j‖ ≤ c * B k := mul_le_mul_of_nonneg_left (hnorm k j) hc.le
              _ = (((Q k).card : ℝ) ^ p⁻¹)⁻¹ := by dsimp only [c]; field_simp [hBk.ne']
              _ = ((Q k).card : ℝ) ^ (-p⁻¹) := (Real.rpow_neg hQk.le _).symm
          · change ∑ j ∈ Q k, multiPow j β *
                ((((B k * ((Q k).card : ℝ) ^ p⁻¹)⁻¹ : ℝ) : ℂ) * g k j) = 0
            simp_rw [mul_left_comm _ (((B k * ((Q k).card : ℝ) ^ p⁻¹)⁻¹ : ℝ) : ℂ),
              ← Finset.mul_sum, hmom k β hβ, mul_zero]
      summable_rpow := by simp_rw [hlam_rpow]; exact hsumE
      hasSum := fun j ↦ by
        have hpt : ∀ k, lam k * atom k j = g k j := fun k ↦ by
          dsimp only [lam, atom]; split_ifs with hk
          · rw [norm_le_zero_iff.mp ((hnorm k j).trans hk.le), zero_mul]
          · have hmul : 0 < B k * ((Q k).card : ℝ) ^ p⁻¹ := mul_pos
              (lt_of_le_of_ne (hB k) (Ne.symm hk))
              (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hQ k).card_pos) _)
            rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
              mul_inv_cancel₀ hmul.ne', Complex.ofReal_one, one_mul]
        simp_rw [hpt]; exact (hasSum_iff_tendsto_nat_of_summable_norm
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun k ↦ hnorm k j) hsumB)).mpr (htend j) }
  refine (discreteAtomicHardyEPow_le_of_decomp hdec).trans_eq ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Real.rpow_nonneg (hB k) p)
    (Nat.cast_nonneg _)) hsumE]
  exact tsum_congr fun k ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le, hlam_rpow]

/-- Uniform `(p, ∞, s₁)` energy bound for every `(p, ∞, s₀)`-atom when `1 ≤ n`, `0 < p`,
and `discreteHardyOrder n p ≤ s₀`. -/
theorem exists_discreteAtomicHardyEPow_le_of_atom_order {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp₀ : 0 < p) {s₀ s₁ : ℕ} (hs₀ : discreteHardyOrder n p ≤ s₀) :
    ∃ C > (0 : ℝ), ∀ (Q : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ),
      IsDiscretePQAtom p ∞ s₀ Q a → discreteAtomicHardyEPow n p ∞ s₁ a ≤ ENNReal.ofReal C := by
  obtain ⟨Cm, hCm, hmarkov⟩ := exists_discrete_poly_markov n s₁
  obtain ⟨Ctail, hCtail, htail⟩ := exists_poly_tail_le_of_subset n s₀ s₁ hn
  let CP : ℝ := Cm * Ctail * ((s₁ + 1 : ℝ) ^ (n + s₀ + 1))⁻¹
  have hCP : 0 < CP := mul_pos (mul_pos hCm hCtail)
    (inv_pos.mpr (pow_pos (by exact_mod_cast Nat.succ_pos s₁) _))
  let r_E : ℝ := (2 : ℝ) ^ ((n : ℝ) - p * ((n + s₀ + 1 : ℕ) : ℝ))
  have hexp_neg : (n : ℝ) - p * ((n + s₀ + 1 : ℕ) : ℝ) < 0 := by
    have hs_lt : (n : ℝ) * (p⁻¹ - 1) < (s₀ : ℝ) + 1 :=
      (lt_discreteHardyOrder_add_one n p).trans_le (add_le_add (by exact_mod_cast hs₀) le_rfl)
    have hmul := mul_lt_mul_of_pos_left hs_lt hp₀
    rw [← mul_assoc, mul_comm p (n : ℝ), mul_assoc, mul_sub, mul_inv_cancel₀ hp₀.ne', mul_one]
      at hmul
    push_cast; linarith
  have hr_E_pos : 0 < r_E := Real.rpow_pos_of_pos (by norm_num) _
  have hr_E_lt : r_E < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp_neg
  let C : ℝ := (1 + CP) ^ p * (s₁ + 1 : ℝ) ^ n +
    (2 * CP) ^ p * ((2 : ℝ) ^ n * (s₁ + 1 : ℝ) ^ n) * (1 - r_E)⁻¹
  refine ⟨C, by positivity, fun Q a ha ↦ ?_⟩
  obtain ⟨a₀, L₀, hL₀, rfl⟩ := ha.isDiscreteCube
  let a' : (Fin n → ℤ) → ℂ := fun j ↦ a (j + a₀)
  have ha'_eq : a' = fun j ↦ a (j - (-a₀)) := funext fun j ↦ by simp [a', sub_neg_eq_add]
  have himg : (discreteCube a₀ L₀).image (· + (-a₀)) = discreteCube (0 : Fin n → ℤ) L₀ := by
    ext j; simp only [Finset.mem_image, mem_discreteCube, Pi.zero_apply, zero_add]
    exact ⟨by rintro ⟨x, hx, rfl⟩ l; have hl := hx l; simp only [Pi.add_apply, Pi.neg_apply]; omega,
      fun hj ↦ ⟨j + a₀, fun l ↦ by have hl := hj l; simp only [Pi.add_apply]; omega,
        by ext l; simp⟩⟩
  have ha'_atom : IsDiscretePQAtom p ∞ s₀ (discreteCube (0 : Fin n → ℤ) L₀) a' := by
    rw [ha'_eq, ← himg]; exact ha.translate (-a₀)
  rw [← discreteAtomicHardyEPow_translate p ∞ s₁ a (-a₀), ← ha'_eq]
  let Q₀ := discreteCube (0 : Fin n → ℤ) L₀
  have hQ₀_cube : IsDiscreteCube Q₀ := isDiscreteCube_discreteCube 0 hL₀
  have hQ₀_pos : (0 : ℝ) < (Q₀.card : ℝ) := Nat.cast_pos.mpr hQ₀_cube.card_pos
  have hQ₀_card : (Q₀.card : ℝ) = (L₀ : ℝ) ^ n := by rw [card_discreteCube]; push_cast; rfl
  let L : ℕ → ℕ := fun k ↦ 2 ^ k * (s₁ + 1) * L₀
  let D : ℕ → Finset (Fin n → ℤ) := fun k ↦ discreteCube (0 : Fin n → ℤ) (L k)
  let P : ℕ → (Fin n → ℤ) → ℂ := fun k ↦ discreteCubePolyProj (0 : Fin n → ℤ) (L k) s₁ a'
  have hL_ge : ∀ k : ℕ, s₁ + 1 ≤ L k := fun k ↦
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)).trans (Nat.le_mul_of_pos_right _ hL₀)
  have hD_cube : ∀ k : ℕ, IsDiscreteCube (D k) := fun k ↦
    isDiscreteCube_discreteCube 0 (by have := hL_ge k; omega)
  have hL_le : ∀ k : ℕ, L₀ ≤ L k := fun k ↦
    Nat.le_mul_of_pos_left L₀ (Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos s₁))
  have hQ₀_sub : ∀ k : ℕ, Q₀ ⊆ D k := fun k j hj ↦ by
    rw [mem_discreteCube] at hj ⊢; intro l; have hl := hj l; have := hL_le k; omega
  have hD_mono : ∀ k : ℕ, D k ⊆ D (k + 1) := fun k j hj ↦ by
    rw [mem_discreteCube] at hj ⊢; intro l; have hl := hj l
    have hLk : L k ≤ L (k + 1) := by
      dsimp only [L]; rw [pow_succ]
      calc
        2 ^ k * (s₁ + 1) * L₀ ≤ 2 * (2 ^ k * (s₁ + 1) * L₀) := by omega
        _ = 2 ^ k * 2 * (s₁ + 1) * L₀ := by ring
    omega
  have hsum_l1 : ∑ i ∈ Q₀, ‖a' i‖ ≤ (Q₀.card : ℝ) ^ (1 - 1 / p) := by
    have hts := ha'_atom.tsum_norm_rpow_le zero_lt_one (by simp)
    rw [tsum_eq_sum (s := Q₀) fun j hj ↦ by simp [ha'_atom.eq_zero_of_notMem j hj]] at hts
    simpa only [Real.rpow_one] using hts
  let r_P : ℝ := ((2 ^ (n + s₀ + 1) : ℝ)⁻¹)
  have hr_P_pos : 0 < r_P := inv_pos.mpr (pow_pos (by norm_num) _)
  have hr_P_lt : r_P < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast one_lt_pow₀ (by norm_num : 1 < 2) (by omega))
  have hP_bd : ∀ k : ℕ, ∀ j ∈ D k, ‖P k j‖ ≤ CP * r_P ^ k * (Q₀.card : ℝ) ^ (-p⁻¹) :=
    fun k j hj ↦ by
    let R : (Fin n → ℤ) → ℂ := fun i ↦ star (P k i)
    have hR_mem : R ∈ polySubmodule n s₁ :=
      star_mem_polySubmodule (discreteCubePolyProj_mem_polySubmodule 0 (L k) s₁ a')
    obtain ⟨R_lo, hR_lo_mem, htail_bd⟩ := htail 0 0 L₀ (L k) hL₀ (hL_ge k) (hQ₀_sub k) R hR_mem
    have hR_lo_mom : ∑ i ∈ Q₀, R_lo i * a' i = 0 :=
      ha'_atom.sum_of_isPolyOfDeg_eq_zero le_rfl ((isPolyOfDeg_def s₀ R_lo).mpr hR_lo_mem)
    have horth := sum_mul_sub_discreteCubePolyProj_eq_zero 0 (L k) s₁ a'
      ((isPolyOfDeg_def s₁ R).mpr hR_mem)
    have hL2_eq : ((∑ i ∈ D k, ‖P k i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ Q₀, (R i - R_lo i) * a' i := by
      have h1 : ((∑ i ∈ D k, ‖P k i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ D k, R i * P k i := by
        rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [R]; rw [Complex.star_def, mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
      have h2 : ∑ i ∈ D k, R i * P k i = ∑ i ∈ D k, R i * a' i :=
        (sub_eq_zero.mp (by simpa [mul_sub, Finset.sum_sub_distrib] using horth)).symm
      have h3 : ∑ i ∈ D k, R i * a' i = ∑ i ∈ Q₀, R i * a' i :=
        (Finset.sum_subset (hQ₀_sub k) fun i _ hi ↦ by
          simp [ha'_atom.eq_zero_of_notMem i hi]).symm
      rw [h1, h2, h3, ← sub_zero (∑ i ∈ Q₀, R i * a' i), ← hR_lo_mom, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    let invL : ℝ := (((L k ^ n : ℕ) : ℝ)⁻¹)
    let S : ℝ := √(∑ i ∈ D k, ‖P k i‖ ^ 2)
    have hL2_R : ∑ i ∈ D k, ‖R i‖ ^ 2 = ∑ i ∈ D k, ‖P k i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [R]
    have hS_sq : S ^ 2 ≤
        (Ctail * ((L₀ : ℝ) / L k) ^ (s₀ + 1) * √invL * ∑ i ∈ Q₀, ‖a' i‖) * S := by
      have hsq : S ^ 2 = ‖((∑ i ∈ D k, ‖P k i‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [hsq, hL2_eq]
      calc
        ‖∑ i ∈ Q₀, (R i - R_lo i) * a' i‖ ≤ ∑ i ∈ Q₀, ‖R i - R_lo i‖ * ‖a' i‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_mul _ _).le)
        _ ≤ ∑ i ∈ Q₀, (Ctail * ((L₀ : ℝ) / L k) ^ (s₀ + 1) * √(invL * ∑ m ∈ D k, ‖P k m‖ ^ 2)) *
              ‖a' i‖ :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
            (by dsimp only [D] at hL2_R ⊢; simpa [invL, hL2_R] using htail_bd i hi) (norm_nonneg _)
        _ = (Ctail * ((L₀ : ℝ) / L k) ^ (s₀ + 1) * √invL * ∑ i ∈ Q₀, ‖a' i‖) * S := by
          rw [← Finset.mul_sum, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
          dsimp only [S]; ring
    have hS_le : S ≤ Ctail * ((L₀ : ℝ) / L k) ^ (s₀ + 1) * √invL * ∑ i ∈ Q₀, ‖a' i‖ := by
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ i ∈ D k, ‖P k i‖ ^ 2)) with hS0 | hSpos
      · dsimp only [S]; rw [← hS0]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCtail.le
          (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _))
          (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      · have hsq' := hS_sq; rw [sq] at hsq'; exact le_of_mul_le_mul_right hsq' hSpos
    have hmk : ‖P k j‖ ≤ Cm * √invL * S := by
      simpa [invL, S, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_assoc] using
        hmarkov (L k) (hL_ge k) (P k) (isPolyOfDeg_discreteCubePolyProj _ _ _ _) j hj
    have hLk_pos : (0 : ℝ) < L k := by exact_mod_cast (by have := hL_ge k; omega : 0 < L k)
    have hL₀_pos : (0 : ℝ) < L₀ := by exact_mod_cast hL₀
    have hfac_eq : ((L₀ : ℝ) / L k) ^ (s₀ + 1) * invL * (Q₀.card : ℝ) ^ (1 - 1 / p) =
        ((s₁ + 1 : ℝ) ^ (n + s₀ + 1))⁻¹ * r_P ^ k * (Q₀.card : ℝ) ^ (-p⁻¹) := by
      have hLk_r : (L k : ℝ) = (2 : ℝ) ^ k * (s₁ + 1 : ℝ) * (L₀ : ℝ) := by
        dsimp only [L]; push_cast; ring
      have hinvL_eq : invL = ((2 : ℝ) ^ k)⁻¹ ^ n * ((s₁ + 1 : ℝ)⁻¹ ^ n) * (Q₀.card : ℝ)⁻¹ := by
        dsimp only [invL]; rw [hQ₀_card]; push_cast [hLk_r]; rw [mul_pow, mul_pow, inv_pow, inv_pow]
        field_simp [hL₀_pos.ne']
      have hratio_eq : ((L₀ : ℝ) / L k) ^ (s₀ + 1) =
          ((2 : ℝ) ^ k)⁻¹ ^ (s₀ + 1) * ((s₁ + 1 : ℝ)⁻¹ ^ (s₀ + 1)) := by
        rw [hLk_r, div_eq_mul_inv, mul_inv, mul_inv, mul_pow, mul_pow, mul_pow]
        have hcancel : (L₀ : ℝ) ^ (s₀ + 1) * ((L₀ : ℝ)⁻¹) ^ (s₀ + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hL₀_pos.ne', one_pow]
        calc
          (L₀ : ℝ) ^ (s₀ + 1) * (((2 : ℝ) ^ k)⁻¹ ^ (s₀ + 1) * (s₁ + 1 : ℝ)⁻¹ ^ (s₀ + 1) *
              (L₀ : ℝ)⁻¹ ^ (s₀ + 1))
            = ((L₀ : ℝ) ^ (s₀ + 1) * (L₀ : ℝ)⁻¹ ^ (s₀ + 1)) *
                (((2 : ℝ) ^ k)⁻¹ ^ (s₀ + 1) * (s₁ + 1 : ℝ)⁻¹ ^ (s₀ + 1)) := by ring
          _ = _ := by rw [hcancel, one_mul]
      have hcard_p : (Q₀.card : ℝ)⁻¹ * (Q₀.card : ℝ) ^ (1 - 1 / p) = (Q₀.card : ℝ) ^ (-p⁻¹) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hQ₀_pos, one_div]; congr 1; ring
      rw [hratio_eq, hinvL_eq]
      calc
        (((2 : ℝ) ^ k)⁻¹ ^ (s₀ + 1) * (s₁ + 1 : ℝ)⁻¹ ^ (s₀ + 1)) *
            (((2 : ℝ) ^ k)⁻¹ ^ n * (s₁ + 1 : ℝ)⁻¹ ^ n * (Q₀.card : ℝ)⁻¹) *
            (Q₀.card : ℝ) ^ (1 - 1 / p)
          = ((s₁ + 1 : ℝ)⁻¹ ^ n * (s₁ + 1 : ℝ)⁻¹ ^ (s₀ + 1)) *
              (((2 : ℝ) ^ k)⁻¹ ^ n * ((2 : ℝ) ^ k)⁻¹ ^ (s₀ + 1)) *
              ((Q₀.card : ℝ)⁻¹ * (Q₀.card : ℝ) ^ (1 - 1 / p)) := by ring
        _ = ((s₁ + 1 : ℝ) ^ (n + s₀ + 1))⁻¹ * r_P ^ k * (Q₀.card : ℝ) ^ (-p⁻¹) := by
            rw [← pow_add, ← pow_add, inv_pow, inv_pow, hcard_p]; congr 2; dsimp only [r_P]
            rw [inv_pow]; congr 1; rw [← pow_mul, ← pow_mul, mul_comm k, add_assoc]
    have hsq_invL : Cm * √invL * (Ctail * ((L₀ : ℝ) / L k) ^ (s₀ + 1) * √invL * ∑ i ∈ Q₀, ‖a' i‖) =
        Cm * Ctail * (((L₀ : ℝ) / L k) ^ (s₀ + 1) * invL * ∑ i ∈ Q₀, ‖a' i‖) := by
      have hsq' := Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg (L k ^ n)))
      dsimp only [invL] at hsq' ⊢
      calc
        Cm * √((↑(L k ^ n))⁻¹) *
            (Ctail * (↑L₀ / ↑(L k)) ^ (s₀ + 1) * √((↑(L k ^ n))⁻¹) * ∑ i ∈ Q₀, ‖a' i‖)
          = Cm * Ctail * ((↑L₀ / ↑(L k)) ^ (s₀ + 1) *
              (√((↑(L k ^ n))⁻¹) * √((↑(L k ^ n))⁻¹)) * ∑ i ∈ Q₀, ‖a' i‖) := by ring
        _ = _ := by rw [hsq']
    calc
      ‖P k j‖ ≤ Cm * √invL * (Ctail * ((L₀ : ℝ) / L k) ^ (s₀ + 1) * √invL * ∑ i ∈ Q₀, ‖a' i‖) :=
        hmk.trans (mul_le_mul_of_nonneg_left hS_le (mul_nonneg hCm.le (Real.sqrt_nonneg _)))
      _ = Cm * Ctail * (((L₀ : ℝ) / L k) ^ (s₀ + 1) * invL * ∑ i ∈ Q₀, ‖a' i‖) := hsq_invL
      _ ≤ Cm * Ctail * (((L₀ : ℝ) / L k) ^ (s₀ + 1) * invL * (Q₀.card : ℝ) ^ (1 - 1 / p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_l1
            (mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hLk_pos.le) _)
              (inv_nonneg.mpr (Nat.cast_nonneg _)))) (mul_nonneg hCm.le hCtail.le)
      _ = CP * r_P ^ k * (Q₀.card : ℝ) ^ (-p⁻¹) := by rw [hfac_eq]; dsimp only [CP]; ring
  let g : ℕ → (Fin n → ℤ) → ℂ := fun k j ↦ match k with
    | 0 => if j ∈ D 0 then a' j - P 0 j else 0
    | k + 1 => (if j ∈ D k then P k j else 0) - (if j ∈ D (k + 1) then P (k + 1) j else 0)
  let B_seq : ℕ → ℝ := fun k ↦ match k with
    | 0 => (1 + CP) * (Q₀.card : ℝ) ^ (-p⁻¹)
    | k + 1 => (2 * CP) * r_P ^ k * (Q₀.card : ℝ) ^ (-p⁻¹)
  have hsupp_seq : ∀ k j, j ∉ D k → g k j = 0 := fun k ↦ match k with
    | 0 => fun j hj ↦ by
      change (if j ∈ D 0 then a' j - P 0 j else 0) =
        0; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj
    | k + 1 => fun j hj ↦ by
      change (if j ∈ D k then P k j else 0) - (if j ∈ D (k + 1) then P (k + 1) j else 0) = 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (hD_mono k h) hj,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj, sub_zero]
  have hmom_seq : ∀ k (β : Fin n → ℕ), (∑ l : Fin n, β l) ≤ s₁ →
      ∑ j ∈ D k, multiPow j β * g k j = 0 := fun k β hβ ↦ by
    have hP_mom : ∀ m, ∑ j ∈ D m, multiPow j β * P m j = ∑ j ∈ Q₀, multiPow j β * a' j :=
      fun m ↦ by
        have h0 :=
          sum_mul_sub_discreteCubePolyProj_eq_zero 0 (L m) s₁ a' (multiPow_mem_polySubmodule hβ)
        have hm := (sub_eq_zero.mp (by simpa [mul_sub, Finset.sum_sub_distrib] using h0)).symm
        exact hm.trans (Finset.sum_subset (hQ₀_sub m) fun j _ hj ↦ by
          simp [ha'_atom.eq_zero_of_notMem j hj]).symm
    cases k with
    | zero =>
      change ∑ j ∈ D 0, multiPow j β * (if j ∈ D 0 then a' j - P 0 j else 0) = 0
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]]
      exact sum_mul_sub_discreteCubePolyProj_eq_zero 0 (L 0) s₁ a' (multiPow_mem_polySubmodule hβ)
    | succ k =>
      change ∑ j ∈ D (k + 1), multiPow j β *
        ((if j ∈ D k then P k j else 0) - (if j ∈ D (k + 1) then P (k + 1) j else 0)) = 0
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : (∑ j ∈ D (k + 1), multiPow j β * if j ∈ D k then P k j else 0) =
          ∑ j ∈ Q₀, multiPow j β * a' j := by
        rw [← Finset.sum_subset (hD_mono k) fun j _ hj ↦ by simp [hj]]
        exact (Finset.sum_congr rfl fun j hj ↦ by simp [hj]).trans (hP_mom k)
      have h2 : (∑ j ∈ D (k + 1), multiPow j β * if j ∈ D (k + 1) then P (k + 1) j else 0) =
          ∑ j ∈ Q₀, multiPow j β * a' j :=
        (Finset.sum_congr rfl fun j hj ↦ by simp [hj]).trans (hP_mom (k + 1))
      rw [h1, h2, sub_self]
  have hB_nn : ∀ k, 0 ≤ B_seq k := fun k ↦ match k with
    | 0 => mul_nonneg (by positivity) (Real.rpow_nonneg hQ₀_pos.le _)
    | k + 1 => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr_P_pos.le _))
        (Real.rpow_nonneg hQ₀_pos.le _)
  have hnorm_seq : ∀ k j, ‖g k j‖ ≤ B_seq k := fun k ↦ match k with
    | 0 => fun j ↦ by
      dsimp only [g, B_seq]; split_ifs with hj
      · have h2 := hP_bd 0 j hj; rw [pow_zero, mul_one] at h2
        exact ((norm_sub_le _ _).trans (add_le_add (ha'_atom.norm_le_card_top j) h2)).trans_eq
          (by ring)
      · rw [norm_zero]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hQ₀_pos.le _)
    | k + 1 => fun j ↦ by
      dsimp only [g, B_seq]
      have h1 : ‖if j ∈ D k then P k j else 0‖ ≤ CP * r_P ^ k * (Q₀.card : ℝ) ^ (-p⁻¹) := by
        split_ifs with hj; exacts [hP_bd k j hj, by rw [norm_zero]; positivity]
      have h2 : ‖if j ∈ D (k + 1) then P (k + 1) j else 0‖ ≤
          CP * r_P ^ k * (Q₀.card : ℝ) ^ (-p⁻¹) := by
        split_ifs with hj
        · refine (hP_bd (k + 1) j hj).trans ?_
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (pow_nonneg hr_P_pos.le _) hr_P_lt.le) hCP.le)
            (Real.rpow_nonneg hQ₀_pos.le _)
        · rw [norm_zero]; positivity
      linarith [norm_sub_le (if j ∈ D k then P k j else 0) (if j ∈ D (k + 1) then P (k +
        1) j else 0)]
  have hsum_B : Summable B_seq := by
    rw [← summable_nat_add_iff 1]
    have hg_rP : Summable fun k : ℕ ↦ (2 * CP) * r_P ^ k * (Q₀.card : ℝ) ^ (-p⁻¹) := by
      simp_rw [mul_right_comm (2 * CP) (r_P ^ _) _]
      exact (summable_geometric_of_lt_one hr_P_pos.le hr_P_lt).mul_left _
    simpa [B_seq] using hg_rP
  have hQ_cancel : ((Q₀.card : ℝ) ^ (-p⁻¹)) ^ p * (Q₀.card : ℝ) = 1 :=
    rpow_neg_inv_mul_self hQ₀_pos hp₀.ne'
  have hE_eq : ∀ k : ℕ, B_seq (k + 1) ^ p * ((D (k + 1)).card : ℝ) =
      ((2 * CP) ^ p * ((2 : ℝ) ^ n * (s₁ + 1 : ℝ) ^ n)) * r_E ^ k := fun k ↦ by
    dsimp only [B_seq, D, L]
    have hcard_k : ((discreteCube (0 : Fin n → ℤ) (2 ^ (k + 1) * (s₁ + 1) * L₀)).card : ℝ) =
        ((2 : ℝ) ^ n) ^ (k + 1) * (s₁ + 1 : ℝ) ^ n * (Q₀.card : ℝ) := by
      rw [card_discreteCube, hQ₀_card]; push_cast; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm (k + 1) n, pow_mul]
    have hr_pow : (r_P ^ k) ^ p * ((2 : ℝ) ^ n) ^ k = r_E ^ k := by
      have h1 : (r_P ^ k) ^ p = ((2 : ℝ) ^ (-p * ((n + s₀ + 1 : ℕ) : ℝ))) ^ k := by
        rw [← Real.rpow_natCast r_P k, ← Real.rpow_mul hr_P_pos.le, mul_comm (k : ℝ) p,
          Real.rpow_mul hr_P_pos.le, Real.rpow_natCast]
        congr 1; dsimp only [r_P]
        rw [← Real.rpow_natCast (2 : ℝ) (n + s₀ + 1), ← Real.rpow_neg (by norm_num),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), neg_mul, mul_comm _ p, neg_mul]
      rw [h1, ← Real.rpow_natCast (2 : ℝ) n, ← mul_pow, ← Real.rpow_add (by norm_num)]
      congr 2; ring
    rw [hcard_k, Real.mul_rpow (mul_nonneg (by positivity) (pow_nonneg hr_P_pos.le _))
      (Real.rpow_nonneg hQ₀_pos.le _), Real.mul_rpow (by positivity) (pow_nonneg hr_P_pos.le _),
      pow_succ ((2 : ℝ) ^ n) k]
    calc
      (2 * CP) ^ p * (r_P ^ k) ^ p * ((Q₀.card : ℝ) ^ (-p⁻¹)) ^ p *
          (((2 : ℝ) ^ n) ^ k * (2 : ℝ) ^ n * (s₁ + 1 : ℝ) ^ n * (Q₀.card : ℝ))
        = (2 * CP) ^ p * ((2 : ℝ) ^ n * (s₁ + 1 : ℝ) ^ n) *
            ((r_P ^ k) ^ p * ((2 : ℝ) ^ n) ^ k) *
            (((Q₀.card : ℝ) ^ (-p⁻¹)) ^ p * (Q₀.card : ℝ)) := by ring
      _ = _ := by rw [hr_pow, hQ_cancel, mul_one]
  have hsum_E : Summable fun k : ℕ ↦ B_seq k ^ p * ((D k).card : ℝ) := by
    rw [← summable_nat_add_iff 1]; simp_rw [hE_eq]
    exact (summable_geometric_of_lt_one hr_E_pos.le hr_E_lt).mul_left _
  have htend : ∀ j : Fin n → ℤ,
      Tendsto (fun K ↦ ∑ k ∈ Finset.range K, g k j) atTop (𝓝 (a' j)) := fun j ↦ by
    have htele : ∀ K : ℕ, ∑ k ∈ Finset.range (K + 1), g k j =
        a' j - (if j ∈ D K then P K j else 0) := fun K ↦ by
      rw [Finset.sum_range_succ']
      have hsum_sub : ∑ k ∈ Finset.range K, g (k + 1) j =
          (if j ∈ D 0 then P 0 j else 0) - (if j ∈ D K then P K j else 0) := by
        simpa [g] using Finset.sum_range_sub' (fun k ↦ if j ∈ D k then P k j else 0) K
      rw [hsum_sub]; dsimp only [g]
      by_cases hj : j ∈ D 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, ite_eq_left_iff.mpr fun h ↦ absurd hj h]; ring
      · have hja : a' j = 0 := ha'_atom.eq_zero_of_notMem j fun h ↦ hj (hQ₀_sub 0 h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj, hja]; ring
    have hlimP : Tendsto (fun K : ℕ ↦ if j ∈ D K then P K j else 0) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (g := fun K ↦ CP * r_P ^ K * (Q₀.card : ℝ) ^ (-p⁻¹))
          (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) ?_)
      · split_ifs with hj; exacts [hP_bd K j hj, by rw [norm_zero]; positivity]
      · have h0 : Tendsto (fun K : ℕ ↦ (CP * (Q₀.card : ℝ) ^ (-p⁻¹)) * r_P ^ K) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_P_pos.le hr_P_lt).const_mul _
        exact h0.congr fun K ↦ by ring
    exact (tendsto_add_atTop_iff_nat 1).mp (by simpa [htele] using tendsto_const_nhds.sub hlimP)
  refine (discreteAtomicHardyEPow_top_le_of_tsum_bound hp₀ hD_cube hsupp_seq hmom_seq hB_nn
    hnorm_seq hsum_B hsum_E htend).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hsum_E.tsum_eq_zero_add]
  simp_rw [hE_eq, tsum_mul_left, tsum_geometric_of_lt_one hr_E_pos.le hr_E_lt]
  have h0_eq : B_seq 0 ^ p * ((D 0).card : ℝ) = (1 + CP) ^ p * (s₁ + 1 : ℝ) ^ n := by
    dsimp only [B_seq, D, L]
    have hcard0 : ((discreteCube (0 : Fin n → ℤ) (2 ^ 0 * (s₁ + 1) * L₀)).card : ℝ) =
        (s₁ + 1 : ℝ) ^ n * (Q₀.card : ℝ) := by
      rw [card_discreteCube, hQ₀_card, pow_zero, one_mul]; push_cast; rw [mul_pow]
    rw [hcard0, Real.mul_rpow (by positivity) (Real.rpow_nonneg hQ₀_pos.le _)]
    calc
      (1 + CP) ^ p * ((Q₀.card : ℝ) ^ (-p⁻¹)) ^ p * ((s₁ + 1 : ℝ) ^ n * (Q₀.card : ℝ))
        = (1 + CP) ^ p * (s₁ + 1 : ℝ) ^ n * (((Q₀.card : ℝ) ^ (-p⁻¹)) ^ p * (Q₀.card : ℝ)) := by
          ring
      _ = _ := by rw [hQ_cancel, mul_one]
  rw [h0_eq, ← mul_assoc]; exact le_of_eq (by dsimp only [C]; ring)

/-- Quasinorm comparison `H^{p, ∞, s₀}_{at}(ℤ^n) ↪ H^{p, ∞, s₁}_{at}(ℤ^n)` for
`discreteHardyOrder n p ≤ s₀`. -/
theorem discreteAtomicHardyEPow_le_mul_of_order {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {s₀ : ℕ} (hs₀ : discreteHardyOrder n p ≤ s₀) (s₁ : ℕ) :
    ∃ C > (0 : ℝ), ∀ f : (Fin n → ℤ) → ℂ,
      discreteAtomicHardyEPow n p ∞ s₁ f ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n p ∞ s₀ f := by
  obtain ⟨C, hC, hbound⟩ := exists_discreteAtomicHardyEPow_le_of_atom_order hn hp₀ hs₀ (s₁ := s₁)
  exact ⟨C, hC, discreteAtomicHardyEPow_le_mul_of_atoms hp₀ hp₁ le_top hC hbound⟩

private lemma discreteAtomicHardyEPow_le_mul_of_admissible {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hpq₂ : ENNReal.ofReal p < q₂) {s₁ s₂ : ℕ} (hs₂ : discreteHardyOrder n p ≤ s₂) :
    ∃ C > (0 : ℝ), ∀ f : (Fin n → ℤ) → ℂ,
      discreteAtomicHardyEPow n p q₁ s₁ f ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n p q₂ s₂ f := by
  obtain ⟨Cs, hCs, hs_mul⟩ := discreteAtomicHardyEPow_le_mul_of_order hn hp₀ hp₁ le_rfl s₁
  obtain ⟨Cq, hCq, hq_mul⟩ := discreteAtomicHardyEPow_top_le_mul hn hp₀ hp₁ hq₂ hpq₂ s₂
  refine ⟨Cs * Cq, mul_pos hCs hCq, fun f ↦ ?_⟩
  calc
    discreteAtomicHardyEPow n p q₁ s₁ f
      ≤ discreteAtomicHardyEPow n p ∞ s₁ f :=
        discreteAtomicHardyEPow_le_of_le p hq₁ le_top le_rfl f
    _ ≤ ENNReal.ofReal Cs * discreteAtomicHardyEPow n p ∞ (discreteHardyOrder n p) f := hs_mul f
    _ ≤ ENNReal.ofReal Cs * discreteAtomicHardyEPow n p ∞ s₂ f :=
        mul_le_mul_of_nonneg_left (discreteAtomicHardyEPow_le_of_le p le_top le_rfl hs₂ f) bot_le
    _ ≤ ENNReal.ofReal Cs * (ENNReal.ofReal Cq * discreteAtomicHardyEPow n p q₂ s₂ f) :=
        mul_le_mul_of_nonneg_left (hq_mul f) bot_le
    _ = ENNReal.ofReal (Cs * Cq) * discreteAtomicHardyEPow n p q₂ s₂ f := by
        rw [← mul_assoc, ENNReal.ofReal_mul hCs.le]

/-- Full `(q, s)` quasinorm equivalence for discrete atomic Hardy spaces: whenever `1 ≤ n`,
`0 < p ≤ 1`, `1 ≤ q₁, q₂ ≤ ∞` with `p < q₁, q₂`, and `discreteHardyOrder n p ≤ s₁, s₂`,
`H^{p, q₁, s₁}_{at}(ℤ^n)` and `H^{p, q₂, s₂}_{at}(ℤ^n)` have equivalent `p`-energies. -/
theorem discreteAtomicHardyEPow_equiv_of_admissible {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hpq₁ : ENNReal.ofReal p < q₁) (hq₂ : 1 ≤ q₂)
    (hpq₂ : ENNReal.ofReal p < q₂) {s₁ s₂ : ℕ} (hs₁ : discreteHardyOrder n p ≤ s₁)
    (hs₂ : discreteHardyOrder n p ≤ s₂) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ f : (Fin n → ℤ) → ℂ,
      discreteAtomicHardyEPow n p q₁ s₁ f ≤
          ENNReal.ofReal C₁ * discreteAtomicHardyEPow n p q₂ s₂ f ∧
        discreteAtomicHardyEPow n p q₂ s₂ f ≤
          ENNReal.ofReal C₂ * discreteAtomicHardyEPow n p q₁ s₁ f := by
  obtain ⟨C₁, hC₁, h1⟩ := discreteAtomicHardyEPow_le_mul_of_admissible hn hp₀ hp₁ hq₁ hq₂ hpq₂ hs₂
  obtain ⟨C₂, hC₂, h2⟩ := discreteAtomicHardyEPow_le_mul_of_admissible hn hp₀ hp₁ hq₂ hq₁ hpq₁ hs₁
  exact ⟨C₁, hC₁, C₂, hC₂, fun f ↦ ⟨h1 f, h2 f⟩⟩

/-- Full `(q, s)` space equality `H^{p, q₁, s₁}_{at}(ℤ^n) = H^{p, q₂, s₂}_{at}(ℤ^n)` under the
admissibility conditions `1 ≤ n`, `0 < p ≤ 1`, `1 ≤ q₁, q₂ ≤ ∞`, `p < q₁, q₂`, and
`discreteHardyOrder n p ≤ s₁, s₂`. -/
theorem memDiscreteAtomicHardy_iff_of_admissible {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hpq₁ : ENNReal.ofReal p < q₁) (hq₂ : 1 ≤ q₂)
    (hpq₂ : ENNReal.ofReal p < q₂) {s₁ s₂ : ℕ} (hs₁ : discreteHardyOrder n p ≤ s₁)
    (hs₂ : discreteHardyOrder n p ≤ s₂) (f : (Fin n → ℤ) → ℂ) :
    MemDiscreteAtomicHardy n p q₁ s₁ f ↔ MemDiscreteAtomicHardy n p q₂ s₂ f := by
  obtain ⟨_, _, _, _, h⟩ :=
    discreteAtomicHardyEPow_equiv_of_admissible hn hp₀ hp₁ hq₁ hpq₁ hq₂ hpq₂ hs₁ hs₂
  exact ⟨fun hf ↦ (h f).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf),
    fun hf ↦ (h f).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)⟩

/-- Non-vacuity and non-degeneracy witness for `(q, s)`-equivalence: for every admissible
parameter tuple `(n, p, q₁, s₁, q₂, s₂)`, there exists a nonzero function simultaneously belonging
to both `H^{p, q₁, s₁}_{at}(ℤ^n)` and `H^{p, q₂, s₂}_{at}(ℤ^n)` with strictly positive
energies. -/
private theorem exists_nonzero_memDiscreteAtomicHardy_equiv_witness {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hpq₁ : ENNReal.ofReal p < q₁)
    (hq₂ : 1 ≤ q₂) (hpq₂ : ENNReal.ofReal p < q₂) {s₁ s₂ : ℕ} (hs₁ : discreteHardyOrder n p ≤ s₁)
    (hs₂ : discreteHardyOrder n p ≤ s₂) :
    ∃ f : (Fin n → ℤ) → ℂ, f ≠ 0 ∧
      MemDiscreteAtomicHardy n p q₁ s₁ f ∧ MemDiscreteAtomicHardy n p q₂ s₂ f ∧
      0 < discreteAtomicHardyEPow n p q₁ s₁ f ∧ 0 < discreteAtomicHardyEPow n p q₂ s₂ f := by
  obtain ⟨f, hne, hf₁⟩ := exists_nonzero_memDiscreteAtomicHardy hn hp₀ hp₁ hq₁ s₁
  have hf₂ :=
    (memDiscreteAtomicHardy_iff_of_admissible hn hp₀ hp₁ hq₁ hpq₁ hq₂ hpq₂ hs₁ hs₂ f).mp hf₁
  exact ⟨f, hne, hf₁, hf₂,
    pos_iff_ne_zero.mpr (mt (discreteAtomicHardyEPow_eq_zero_iff hp₀ hp₁ hq₁ s₁).mp hne),
    pos_iff_ne_zero.mpr (mt (discreteAtomicHardyEPow_eq_zero_iff hp₀ hp₁ hq₂ s₂).mp hne)⟩

end MomentSIndependence

end PaperLib.BozaCarroDiscreteHardy
