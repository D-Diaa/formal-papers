/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.ZonalLocalization.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import PaperLib.Analysis.OrthogonalPolynomials.ZonalLocalization.GeneralOrder
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Parity-Projected Spherical Zonal Kernels and Concrete `d = 1, 2` Witnesses

Defines `Polynomial.sphereParityZonalKernel`, establishes its finite-sum truncation and
parity-averaging identity, proves the uniform $W^{K,1}$ localization bound
`Polynomial.abs_sphereParityZonalKernel_le` on `[-1, 1]` under standard Lean axioms, and provides
concrete `d = 1` and `d = 2` positive and sharpness witnesses.

## Main definitions

* `Polynomial.sphereParityZonalKernel`: parity-projected spherical zonal kernel on `[-1, 1]`.

## Main results

* `Polynomial.sphereParityZonalKernel_eq_sum`, `Polynomial.sphereParityZonalKernel_eq_average`:
  finite-sum truncation and parity-averaging identity for compactly supported cutoffs.
* `Polynomial.abs_sphereParityZonalKernel_le`: uniform $W^{K,1}$ localized zonal kernel bound on
  `[-1, 1]` for `1 ≤ d`, `1 ≤ K`, and `I ≤ 1`.
* `Polynomial.sphereZonalPoly_one_eval_cos`, `Polynomial.sphereZonalPoly_two_eval_one`,
  `Polynomial.sphereZonalPoly_two_two`, `Polynomial.zonalHarmonic_fin_three_two_witness`:
  explicit `d = 1` and `d = 2` evaluations.
* `Polynomial.exists_cutoff_sphereParityZonalKernel_one_pos_sharp`,
  `Polynomial.exists_cutoff_sphereParityZonalKernel_two_pos_sharp`,
  `Polynomial.not_abs_sphereZonalPoly_le_eval_one_zero`,
  `Polynomial.not_abs_sphereZonalPoly_le_eval_one_outside_Icc`,
  `Polynomial.not_sum_abs_fwdDiff_one_comp_div_le_zero`: rate and hypothesis sharpness
  witnesses.

## References

* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*, Springer
  Monographs in Mathematics, 2013, Chapter 2.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ContDiff Nat RealInnerProductSpace

namespace Polynomial

section ParityProjectedKernel

/-- Parity-projected spherical zonal kernel on `[-1, 1]` corresponding to sphere dimension
`1 ≤ d` ($\mathbb{S}^d \subset \mathbb{R}^{d+1}$), parity `I ∈ {0, 1}`, cutoff `η`, and scale `N`:
`∑' m : ℕ, η ((2 * m + I : ℝ) / N) * sphereZonalPoly d (2 * m + I) t`. -/
@[expose]
def sphereParityZonalKernel (d I : ℕ) (η : ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑' m : ℕ, η ((2 * (m : ℝ) + (I : ℝ)) / (N : ℝ)) * sphereZonalPoly d (2 * m + I) t

/-- Definitional formula for `Polynomial.sphereParityZonalKernel`. -/
theorem sphereParityZonalKernel_def (d I : ℕ) (η : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    sphereParityZonalKernel d I η N t =
      ∑' m : ℕ, η ((2 * (m : ℝ) + (I : ℝ)) / (N : ℝ)) * sphereZonalPoly d (2 * m + I) t := rfl

/-- Finite-sum truncation of `sphereParityZonalKernel d I η N t` when `η` vanishes on `[B, ∞)`
and `1 ≤ N`. -/
theorem sphereParityZonalKernel_eq_sum {d I : ℕ} {B : ℝ} {η : ℝ → ℝ} (hηB : ∀ t ≥ B, η t = 0)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    sphereParityZonalKernel d I η N t =
      ∑ m ∈ range (Nat.ceil (max B 0 * (N : ℝ)) + 1),
        η ((2 * (m : ℝ) + (I : ℝ)) / (N : ℝ)) * sphereZonalPoly d (2 * m + I) t := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [sphereParityZonalKernel_def]
  refine tsum_eq_sum fun m hm ↦ ?_
  have hm_ge : Nat.ceil (max B 0 * (N : ℝ)) ≤ m := by rw [mem_range, not_lt] at hm; omega
  have hm_le : B ≤ (2 * (m : ℝ) + (I : ℝ)) / (N : ℝ) := (le_div_iff₀ hNpos).mpr <| by
    have h1 : B * (N : ℝ) ≤ max B 0 * (N : ℝ) := by gcongr; exact le_max_left B 0
    have h2 : max B 0 * (N : ℝ) ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm_ge)
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) I]
  rw [hηB _ hm_le, zero_mul]

/-- Parity-averaging identity: for `I ≤ 1`, `1 ≤ N`, and `η` vanishing on `[B, ∞)`,
`sphereParityZonalKernel d I η N t` equals half of `S(t) + (-1)^I * S(-t)`. -/
theorem sphereParityZonalKernel_eq_average {d I : ℕ} (hI : I ≤ 1) {B : ℝ} {η : ℝ → ℝ}
    (hηB : ∀ t ≥ B, η t = 0) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    sphereParityZonalKernel d I η N t =
      (1 / 2 : ℝ) *
        ((∑' n : ℕ, η ((n : ℝ) / (N : ℝ)) * sphereZonalPoly d n t) +
          (-1 : ℝ) ^ I * ∑' n : ℕ, η ((n : ℝ) / (N : ℝ)) * sphereZonalPoly d n (-t)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let M : ℕ := Nat.ceil (max B 0 * (N : ℝ)) + 1
  have hzero : ∀ n ≥ M, η ((n : ℝ) / (N : ℝ)) = 0 := fun n hn ↦ hηB _ <| (le_div_iff₀ hNpos).mpr <|
    (by gcongr; exact le_max_left B 0 : B * (N : ℝ) ≤ max B 0 * (N : ℝ)).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (max B 0 * (N : ℝ)) ≤ n)))
  have hsum_n : ∀ s : ℝ,
      ∑' n : ℕ, η ((n : ℝ) / (N : ℝ)) * sphereZonalPoly d n s =
        ∑ n ∈ range (2 * M), η ((n : ℝ) / (N : ℝ)) * sphereZonalPoly d n s := fun s ↦
    tsum_eq_sum fun n hn ↦ by
      rw [hzero n (by rw [mem_range, not_lt] at hn; omega), zero_mul]
  rw [sphereParityZonalKernel_eq_sum hηB hN t, hsum_n t, hsum_n (-t), mul_sum, ← sum_add_distrib]
  have hpair : ∀ (f : ℕ → ℝ) (k : ℕ),
      ∑ n ∈ range (2 * k), f n = ∑ m ∈ range k, (f (2 * m) + f (2 * m + 1)) := fun f k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, sum_range_succ, sum_range_succ, sum_range_succ, ih]; ring
  have hcomb : ∑ n ∈ range (2 * M),
      (η ((n : ℝ) / (N : ℝ)) * sphereZonalPoly d n t +
        (-1 : ℝ) ^ I * (η ((n : ℝ) / (N : ℝ)) * sphereZonalPoly d n (-t))) =
      2 * ∑ m ∈ range M, η ((2 * (m : ℝ) + (I : ℝ)) / (N : ℝ)) *
        sphereZonalPoly d (2 * m + I) t := by
    rw [hpair, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [sphereZonalPoly_neg d (2 * m) t, sphereZonalPoly_neg d (2 * m + 1) t]
    have hev : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, hev, one_mul]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI with rfl | rfl
    · simp only [Nat.cast_zero, add_zero, pow_zero, one_mul, hev, hodd]
      push_cast; ring
    · simp only [Nat.cast_one, pow_one, hev, hodd, neg_mul]
      push_cast; ring
  rw [hcomb]; ring

/-- **Parity-projected $W^{K,1}$ localized zonal kernel bound on `[-1, 1]`**: for `1 ≤ d`,
`1 ≤ K`, `0 < δ < B`, and `I ≤ 1`, there exists `C > 0` depending only on `d, K, δ, B` such that
for all `N ≥ 1`, all `η ∈ C^K(ℝ)` vanishing outside `(δ, B)`, and all `t ∈ [-1, 1]`,
`|sphereParityZonalKernel d I η N t| ≤ C * (sup_{β ≤ K} ‖η^{(β)}‖_{L^1}) * N^d /
(1 + N √(1 - t^2))^K`. -/
theorem abs_sphereParityZonalKernel_le {d I : ℕ} (hd : 1 ≤ d) (hI : I ≤ 1) {δ B : ℝ}
    (hδ : 0 < δ) (hδB : δ < B) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ η : ℝ → ℝ, ContDiff ℝ K η →
      (∀ u ≤ δ, η u = 0) → (∀ u ≥ B, η u = 0) → ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |sphereParityZonalKernel d I η N t| ≤
        C * ((range (K + 1)).sup' nonempty_range_add_one
          fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) *
          (N : ℝ) ^ d / (1 + (N : ℝ) * Real.sqrt (1 - t ^ 2)) ^ K := by
  obtain ⟨C, hCpos, hC⟩ := abs_tsum_sphereZonalPoly_le hd hδ hδB hK
  refine ⟨C, hCpos, fun N hN η hη hη₀ hηB t ht ↦ ?_⟩
  let θ : ℝ := Real.arccos t
  let θ' : ℝ := Real.arccos (-t)
  have hW_nn : 0 ≤ (range (K + 1)).sup' nonempty_range_add_one
      fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u| :=
    (integral_nonneg fun _ ↦ abs_nonneg _).trans
      (le_sup' (fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) (mem_range.mpr (Nat.zero_lt_succ K)))
  have hbd : ∀ (s θs : ℝ), θs ∈ Set.Icc 0 Real.pi → Real.cos θs = s →
      Real.sqrt (1 - t ^ 2) ≤ θs →
      |∑' n : ℕ, η ((n : ℝ) / (N : ℝ)) * sphereZonalPoly d n s| ≤
        C * ((range (K + 1)).sup' nonempty_range_add_one
          fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) *
          (N : ℝ) ^ d / (1 + (N : ℝ) * Real.sqrt (1 - t ^ 2)) ^ K := by
    intro s θs hθs hcos_s hsin_s
    have h1 := hC N hN η hη hη₀ hηB θs hθs
    rw [hcos_s] at h1
    exact h1.trans (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg hCpos.le hW_nn) (by positivity))
      (by positivity) (pow_le_pow_left₀ (by positivity) (by gcongr) K))
  have hbd1 := hbd t θ ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩
    (Real.cos_arccos ht.1 ht.2)
    (by rw [← Real.sin_arccos t]; exact Real.sin_le (Real.arccos_nonneg t))
  have hbd2 := hbd (-t) θ' ⟨Real.arccos_nonneg (-t), Real.arccos_le_pi (-t)⟩
    (Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1]))
    (by
      rw [show 1 - t ^ 2 = 1 - (-t) ^ 2 by ring, ← Real.sin_arccos (-t)]
      exact Real.sin_le (Real.arccos_nonneg (-t)))
  rw [sphereParityZonalKernel_eq_average hI hηB hN t, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri : |(∑' n : ℕ, η ((n : ℝ) / (N : ℝ)) * sphereZonalPoly d n t) +
      (-1 : ℝ) ^ I * ∑' n : ℕ, η ((n : ℝ) / (N : ℝ)) * sphereZonalPoly d n (-t)| ≤
      |∑' n : ℕ, η ((n : ℝ) / (N : ℝ)) * sphereZonalPoly d n t| +
        |∑' n : ℕ, η ((n : ℝ) / (N : ℝ)) * sphereZonalPoly d n (-t)| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  linarith

end ParityProjectedKernel

section ConcreteWitnesses

/-- Concrete `d = 1` trigonometric evaluation:
`sphereZonalPoly 1 m (cos θ) = (if m = 0 then 1 else 2) * cos (m * θ)`. -/
theorem sphereZonalPoly_one_eval_cos (m : ℕ) (θ : ℝ) :
    sphereZonalPoly 1 m (Real.cos θ) =
      (if m = 0 then 1 else 2) * Real.cos ((m : ℝ) * θ) := by
  rw [sphereZonalPoly_one, Chebyshev.T_real_cos]; simp

/-- Concrete `d = 2` (Legendre) pole evaluation: `sphereZonalPoly 2 m 1 = 2 * m + 1`. -/
theorem sphereZonalPoly_two_eval_one (m : ℕ) :
    sphereZonalPoly 2 m 1 = 2 * (m : ℝ) + 1 := by
  rw [sphereZonalPoly_of_two_le le_rfl]
  have hlam : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  rw [hlam, eval_one_gegenbauerPoly]
  have hcho : Ring.choose ((m : ℝ) + 2 * (1 / 2 : ℝ) - 1) m = 1 := by
    rw [show (m : ℝ) + 2 * (1 / 2 : ℝ) - 1 = (m : ℝ) by ring, Ring.choose_natCast,
      Nat.choose_self, Nat.cast_one]
  rw [hcho, mul_one]; norm_num; ring

/-- Concrete `d = 2`, degree `m = 2` formula:
`sphereZonalPoly 2 2 t = 5 * ((3 / 2) * t ^ 2 - 1 / 2)`. -/
theorem sphereZonalPoly_two_two (t : ℝ) :
    sphereZonalPoly 2 2 t = 5 * ((3 / 2 : ℝ) * t ^ 2 - 1 / 2) := by
  rw [sphereZonalPoly_of_two_le le_rfl]
  have hlam : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  rw [hlam, gegenbauerPoly_half_two]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  norm_num

/-- Concrete `d = 2` ($\mathbb{S}^2 \subset \mathbb{R}^3$) degree-`2` zonal harmonic formula:
`zonalHarmonic 2 ξ η = 5 * ((3 / 2) * ⟪ξ, η⟫ ^ 2 - 1 / 2)`. -/
theorem zonalHarmonic_fin_three_two_witness
    (ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (MvPolynomial.zonalHarmonic 2 ξ :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) η =
      5 * ((3 / 2 : ℝ) *
        ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (η : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 - 1 / 2) := by
  rw [zonalHarmonic_eq_sphereZonalPoly (d := 2) (by omega) 2 ξ η, sphereZonalPoly_two_two]

private lemma parityPlateau_Icc_card_le {N : ℕ} (hN : 8 ≤ N) :
    (N : ℝ) ≤ 4 * ((Finset.Icc (N / 2) (3 * N / 4)).card : ℝ) := by
  have h1 : N ≤ 4 * (Finset.Icc (N / 2) (3 * N / 4)).card := by
    rw [Nat.card_Icc]; have := hN; omega
  exact_mod_cast h1

private lemma parityPlateau_Icc_subset (N : ℕ) :
    Finset.Icc (N / 2) (3 * N / 4) ⊆ range (Nat.ceil (max (2 : ℝ) 0 * (N : ℝ)) + 1) := by
  intro m hm
  rw [Finset.mem_Icc] at hm
  rw [mem_range]
  have hceil : 2 * N ≤ Nat.ceil (max (2 : ℝ) 0 * (N : ℝ)) := by
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2)]
    exact_mod_cast Nat.le_ceil ((2 : ℝ) * (N : ℝ))
  omega

private lemma div_mem_parityPlateau_Icc {N m : ℕ} (hN : 8 ≤ N)
    (hm : m ∈ Finset.Icc (N / 2) (3 * N / 4)) :
    (2 * (m : ℝ) + ((0 : ℕ) : ℝ)) / (N : ℝ) ∈ Set.Icc ((1 / 2 : ℝ) + 1 / 4) (2 - 1 / 4) := by
  rw [Finset.mem_Icc] at hm
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hloR : (3 : ℝ) * (N : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast (by omega : 3 * N ≤ 8 * m)
  have hhiR : 8 * (m : ℝ) ≤ 7 * (N : ℝ) := by exact_mod_cast (by omega : 8 * m ≤ 7 * N)
  exact ⟨(le_div_iff₀ hNpos).mpr (by linarith), (div_le_iff₀ hNpos).mpr (by linarith)⟩

/-- Positive & rate-sharpness witness in dimension `d = 1`: there exists an explicit smooth
plateau `η ∈ C^∞(ℝ)` vanishing outside `(1 / 2, 2)` such that
`sphereParityZonalKernel 1 0 η N (±1) ≥ (1 / 4) * N` for all `N ≥ 8`, demonstrating both
`N^1` rate sharpness and why `√(1 - t^2)` cannot be replaced by `arccos t` at `t = -1`. -/
theorem exists_cutoff_sphereParityZonalKernel_one_pos_sharp :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ t ≤ (1 / 2 : ℝ), η t = 0) ∧
      (∀ t ≥ (2 : ℝ), η t = 0) ∧
      ∀ N : ℕ, 8 ≤ N →
        (1 / 4 : ℝ) * (N : ℝ) ≤ sphereParityZonalKernel 1 0 η N 1 ∧
        (1 / 4 : ℝ) * (N : ℝ) ≤ sphereParityZonalKernel 1 0 η N (-1) := by
  obtain ⟨η, hη_cd, hη_nn, _, hη_out, hη_one, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := 1 / 2) (b := 2) (δ := 1 / 4) (by norm_num)
  have hη₀ : ∀ t ≤ (1 / 2 : ℝ), η t = 0 := fun t ht ↦ hη_out t fun h ↦ by linarith [h.1]
  have hηB : ∀ t ≥ (2 : ℝ), η t = 0 := fun t ht ↦ hη_out t fun h ↦ by linarith [h.2]
  refine ⟨η, hη_cd, hη₀, hηB, fun N hN ↦ ?_⟩
  have hcard := parityPlateau_Icc_card_le hN
  have hsub := parityPlateau_Icc_subset N
  have hlow : (1 / 4 : ℝ) * (N : ℝ) ≤ sphereParityZonalKernel 1 0 η N 1 := by
    rw [sphereParityZonalKernel_eq_sum hηB (by omega : 1 ≤ N) 1]
    have hsum_Icc : ∑ m ∈ Finset.Icc (N / 2) (3 * N / 4),
        η ((2 * (m : ℝ) + ((0 : ℕ) : ℝ)) / (N : ℝ)) * sphereZonalPoly 1 (2 * m + 0) 1 =
        2 * ((Finset.Icc (N / 2) (3 * N / 4)).card : ℝ) := by
      rw [show (2 : ℝ) * ((Finset.Icc (N / 2) (3 * N / 4)).card : ℝ) =
          ∑ _m ∈ Finset.Icc (N / 2) (3 * N / 4), (2 : ℝ) by
        rw [sum_const, nsmul_eq_mul, mul_comm]]
      refine sum_congr rfl fun m hm ↦ ?_
      have hm' := hm
      rw [Finset.mem_Icc] at hm'
      have hm_ne : 2 * m + 0 ≠ 0 := by omega
      rw [hη_one _ (div_mem_parityPlateau_Icc hN hm), one_mul, sphereZonalPoly_one,
        ite_eq_right hm_ne, Chebyshev.T_eval_one, mul_one]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
      mul_nonneg (hη_nn _) (sphereZonalPoly_eval_one_pos le_rfl _).le)
    linarith [hsum_Icc]
  have heq_neg : sphereParityZonalKernel 1 0 η N (-1) = sphereParityZonalKernel 1 0 η N 1 := by
    rw [sphereParityZonalKernel_eq_sum hηB (by omega) (-1),
      sphereParityZonalKernel_eq_sum hηB (by omega) 1]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [add_zero, sphereZonalPoly_neg, show (-1 : ℝ) ^ (2 * m) = 1 by
      rw [pow_mul, neg_one_sq, one_pow], one_mul]
  exact ⟨hlow, heq_neg ▸ hlow⟩

/-- Positive & rate-sharpness witness in dimension `d = 2`: there exists an explicit smooth
plateau `η ∈ C^∞(ℝ)` vanishing outside `(1 / 2, 2)` such that
`sphereParityZonalKernel 2 0 η N 1 ≥ (1 / 4) * N^2` for all `N ≥ 8`, demonstrating `N^2` rate
sharpness. -/
theorem exists_cutoff_sphereParityZonalKernel_two_pos_sharp :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ t ≤ (1 / 2 : ℝ), η t = 0) ∧
      (∀ t ≥ (2 : ℝ), η t = 0) ∧
      ∀ N : ℕ, 8 ≤ N → (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ sphereParityZonalKernel 2 0 η N 1 := by
  obtain ⟨η, hη_cd, hη_nn, _, hη_out, hη_one, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := 1 / 2) (b := 2) (δ := 1 / 4) (by norm_num)
  have hη₀ : ∀ t ≤ (1 / 2 : ℝ), η t = 0 := fun t ht ↦ hη_out t fun h ↦ by linarith [h.1]
  have hηB : ∀ t ≥ (2 : ℝ), η t = 0 := fun t ht ↦ hη_out t fun h ↦ by linarith [h.2]
  refine ⟨η, hη_cd, hη₀, hηB, fun N hN ↦ ?_⟩
  have hcard := parityPlateau_Icc_card_le hN
  have hsub := parityPlateau_Icc_subset N
  rw [sphereParityZonalKernel_eq_sum hηB (by omega : 1 ≤ N) 1]
  have hsum_Icc : (N : ℝ) * ((Finset.Icc (N / 2) (3 * N / 4)).card : ℝ) ≤
      ∑ m ∈ Finset.Icc (N / 2) (3 * N / 4),
        η ((2 * (m : ℝ) + ((0 : ℕ) : ℝ)) / (N : ℝ)) * sphereZonalPoly 2 (2 * m + 0) 1 := by
    rw [show (N : ℝ) * ((Finset.Icc (N / 2) (3 * N / 4)).card : ℝ) =
        ∑ _m ∈ Finset.Icc (N / 2) (3 * N / 4), (N : ℝ) by
      rw [sum_const, nsmul_eq_mul, mul_comm]]
    refine sum_le_sum fun m hm ↦ ?_
    have hm' := hm
    rw [Finset.mem_Icc] at hm'
    rw [hη_one _ (div_mem_parityPlateau_Icc hN hm), one_mul, add_zero, sphereZonalPoly_two_eval_one]
    have hgeR : (N : ℝ) ≤ 4 * (m : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ 4 * m + 1)
    push_cast; linarith [hgeR]
  have hsq : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤
      (N : ℝ) * ((Finset.Icc (N / 2) (3 * N / 4)).card : ℝ) := by nlinarith
  refine (hsq.trans hsum_Icc).trans (sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
    mul_nonneg (hη_nn _) (sphereZonalPoly_eval_one_pos (by omega : 1 ≤ 2) _).le)

/-- Sharpness witness for `1 ≤ d` in `abs_sphereZonalPoly_le_eval_one`: at `d = 0`, `m = 2`,
`t = 0`, one has `sphereZonalPoly 0 2 0 = -3 / 2` and `sphereZonalPoly 0 2 1 = 0`, so
`|sphereZonalPoly 0 2 0| > sphereZonalPoly 0 2 1`. -/
theorem not_abs_sphereZonalPoly_le_eval_one_zero :
    sphereZonalPoly 0 2 1 < |sphereZonalPoly 0 2 0| := by
  rw [sphereZonalPoly_def, ite_eq_right (by omega : ¬(0 = 1)),
    sphereZonalPoly_def, ite_eq_right (by omega : ¬(0 = 1)),
    gegenbauerPoly_add_two, gegenbauerPoly_one, gegenbauerPoly_zero]
  norm_num

/-- Sharpness witness for `t ∈ Set.Icc (-1) 1` in `abs_sphereZonalPoly_le_eval_one`: outside
`[-1, 1]`, at `t = 2`, both `d = 1` and `d = 2` exceed their pole values at `t = 1`. -/
theorem not_abs_sphereZonalPoly_le_eval_one_outside_Icc :
    sphereZonalPoly 1 1 1 < |sphereZonalPoly 1 1 2| ∧
      sphereZonalPoly 2 1 1 < |sphereZonalPoly 2 1 2| := by
  constructor
  · rw [sphereZonalPoly_one, sphereZonalPoly_one, Nat.cast_one, Chebyshev.T_one]
    simp only [one_ne_zero, ↓reduceIte, eval_X]
    norm_num
  · rw [sphereZonalPoly_of_two_le le_rfl, sphereZonalPoly_of_two_le le_rfl, gegenbauerPoly_one]
    simp only [Nat.cast_one, Nat.cast_ofNat, eval_mul, eval_C, eval_X]
    norm_num

/-- Sharpness witness for `1 ≤ j` in `sum_abs_fwdDiff_one_comp_div_le`: at `j = 0`, the bound
with exponent `-(0 - 1) = 0` (`1 * ∫ |η|`) fails for a smooth plateau on `(0, 1)` at `N = 4`,
`M = 4`. -/
theorem not_sum_abs_fwdDiff_one_comp_div_le_zero :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ Integrable η ∧
      (4 : ℝ) ^ (-((0 - 1 : ℕ) : ℝ)) * (∫ t : ℝ, |η t|) <
        ∑ m ∈ range 4, |(fwdDiff (1 : ℕ))^[0] (fun k : ℕ ↦ η ((k : ℝ) / (4 : ℝ))) m| := by
  obtain ⟨η, hη_cd, hη_nn, hη_le1, hη_out, hη_one, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := 0) (b := 1) (δ := 1 / 4) (by norm_num)
  have hη_int : Integrable η :=
    hη_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
        fun t ht ↦ by
          by_contra hnt
          exact ht (hη_out t fun ho ↦ hnt ⟨ho.1.le, ho.2.le⟩))
  have hL1 : ∫ t : ℝ, |η t| ≤ 1 := by
    have hsupp : Function.support (fun t ↦ |η t|) ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht ↦ by
      by_contra hnt
      have hno : t ∉ Set.Ioo (0 : ℝ) 1 := fun ho ↦ hnt ⟨ho.1, ho.2.le⟩
      exact ht (by simp [hη_out t hno])
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
    calc ∫ t in (0 : ℝ)..1, |η t| ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one
            (hη_cd.continuous.abs.intervalIntegrable _ _) intervalIntegrable_const
            fun t _ ↦ by rw [abs_of_nonneg (hη_nn t)]; exact hη_le1 t
      _ = 1 := by simp
  have hsum : (3 : ℝ) ≤
      ∑ m ∈ range 4, |(fwdDiff (1 : ℕ))^[0] (fun k : ℕ ↦ η ((k : ℝ) / (4 : ℝ))) m| := by
    simp only [Function.iterate_zero_apply, sum_range_succ, range_zero, sum_empty, zero_add]
    have h0 : 0 ≤ |η (((0 : ℕ) : ℝ) / 4)| := abs_nonneg _
    have h1 : η (((1 : ℕ) : ℝ) / 4) = 1 := hη_one _ ⟨by norm_num, by norm_num⟩
    have h2 : η (((2 : ℕ) : ℝ) / 4) = 1 := hη_one _ ⟨by norm_num, by norm_num⟩
    have h3 : η (((3 : ℕ) : ℝ) / 4) = 1 := hη_one _ ⟨by norm_num, by norm_num⟩
    rw [h1, h2, h3]; norm_num; linarith [h0]
  refine ⟨η, hη_cd, hη_int, ?_⟩
  simp only [Nat.zero_sub, Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul]
  linarith

end ConcreteWitnesses

end Polynomial
