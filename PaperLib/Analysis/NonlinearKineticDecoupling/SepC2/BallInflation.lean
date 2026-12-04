/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.SubcubeInflation

import PaperLib.Analysis.MeanInequalities.ENNRealInequalities

/-!
# Bourgain–Demeter $\ell^2$ Ball Inflation and Global Multilinear Averaging

This module establishes the general Bourgain–Demeter $\ell^2$ ball-inflation theorem from an
$\ell^q$ ball-inflation input (`ballInflation_l2_of_lq`), specializes it to `(k + 1)`-dimensional
separable model phases (`ballInflation_step`), and develops global multilinear spatial averaging
(`globalMultilinAvg` and its log-convexity, monotonicity, $L^p$, and one-step inflation bounds),
building on the discrete `ℝ≥0∞` inequalities in
`PaperLib.Analysis.MeanInequalities.ENNRealInequalities` (all proved under standard Lean axioms).

## Main declarations

* `PaperLib.MeasureTheory.ballInflation_l2_of_lq`: general Bourgain–Demeter $\ell^2$ ball
  inflation from an $\ell^q$ ball-inflation input (`2 < q`, `p = q * (k + 2) / (k + 1)`).
* `PaperLib.MeasureTheory.ballInflation_step`: specialization of `ballInflation_l2_of_lq` and
  `ballInflation_q_pow` to `(k + 1)`-dimensional separable model phases `modelPhase η σ`.
* `PaperLib.MeasureTheory.globalMultilinAvg`, `PaperLib.MeasureTheory.globalMultilinAvg_apply`:
  global multilinear averages over side-`R` grid cubes `sepGridCtr R m` in `ℝ^{k + 2}` and their
  defining formula.
* `PaperLib.MeasureTheory.globalMultilinAvg_logConvex`,
  `PaperLib.MeasureTheory.globalMultilinAvg_mono_exp`,
  `PaperLib.MeasureTheory.globalMultilinAvg_p_le`,
  `PaperLib.MeasureTheory.globalMultilinAvg_inflate`: exact constant-`1` log-convexity, exponent
  monotonicity, global $L^p$ evaluation, and one-step inflation.

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, *Ann. of Math.* 182
  (2015), 351–389, doi:10.4007/annals.2015.182.1.9.
* C. Demeter, *Fourier Restriction, Decoupling, and Applications*, Cambridge Univ. Press, 2019,
  doi:10.1017/9781108584401.
-/

public section

open MeasureTheory FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Section 1: Dyadic Pigeonholing and the $\ell^2$ Ball Inflation Step -/

section BallInflationStep

/-- **Abstract Bourgain–Demeter $\ell^2$ Ball Inflation**: given an $\ell^q$ ball-inflation input
(`2 < q`, `p = q * (k + 2) / (k + 1)`) uniform over subsets `S j ⊆ Θ j` with loss `C_q * N ^ ε₁`
and cardinality bound `((Θ j).card : ℝ) ≤ C_card * N ^ d_card`, dyadic pigeonholing yields the
$\ell^2$ multilinear ball-inflation bound at exponent `p` with loss `C * N ^ (ε₁ + ε₂)` for every
`ε₂ > 0`. -/
theorem ballInflation_l2_of_lq {ι : Type*} (k : ℕ)
    {E q p ε₁ ε₂ C_card d_card C_q : ℝ}
    (hE : 0 ≤ E) (hq : 2 < q) (hp : p = q * (k + 2 : ℝ) / (k + 1 : ℝ))
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 < ε₂)
    (hC_card : 0 < C_card) (_hd_card : 0 ≤ d_card) (hC_q : 0 < C_q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 0 < N →
        ∀ (Θ : Fin (k + 2) → Finset ι),
          (∀ j, ((Θ j).card : ℝ) ≤ C_card * (N : ℝ) ^ d_card) →
          ∀ (f : Fin (k + 2) → ι → EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
            (c_Q : EuclideanSpace ℝ (Fin (k + 2))),
            (∀ S : Fin (k + 2) → Finset ι, (∀ j, S j ⊆ Θ j) →
              ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
                ∑ b : Fin (k + 2) → Fin N,
                  ∏ j : Fin (k + 2),
                    (∑ θ ∈ S j,
                      weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q) ^
                      (1 / (k + 1 : ℝ)) ≤
              ENNReal.ofReal (C_q * (N : ℝ) ^ ε₁) *
                ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
                  ∏ j : Fin (k + 2),
                    (∑ θ ∈ S j,
                      weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^
                      (1 / (k + 1 : ℝ))) →
            ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
              ∑ b : Fin (k + 2) → Fin N,
                ∏ j : Fin (k + 2),
                  (∑ θ ∈ Θ j,
                    weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ (2 : ℝ)) ^
                    (p / (2 * (k + 2 : ℝ))) ≤
            ENNReal.ofReal (C * (N : ℝ) ^ (ε₁ + ε₂)) *
              ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
                ∏ j : Fin (k + 2),
                  (∑ θ ∈ Θ j,
                    weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ (2 : ℝ)) ^
                    (p / (2 * (k + 2 : ℝ))) := by
  classical
  let β : ℝ := p / (2 * (k + 2 : ℝ))
  let α : ℝ := 1 / (k + 1 : ℝ)
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by rw [hp]; positivity
  have hβ_pos : 0 < β := by positivity
  have hα_pos : 0 < α := by positivity
  have h2β_div_q : 2 * β / q = α := by
    dsimp [β, α]
    rw [hp]
    field_simp
  have hq_mul_α : q * α = 2 * β := by
    have h := h2β_div_q
    rw [div_eq_iff hq_pos.ne'] at h
    linarith
  let γ : ℝ := (k + 2 : ℝ) * (1 + β)
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨C_log, hC_log, hclog⟩ := clog_add_one_le_rpow (ε := ε₂ / (2 * γ)) (by positivity)
  let C_sub : ℝ := (1 + Real.sqrt (k + 2 : ℕ)) ^ E
  let C_low : ℝ := (C_sub ^ (2 / q)) ^ (p / 2)
  let C_hi : ℝ := C_q * (2 : ℝ) ^ p
  let M_c : ℕ := Nat.clog 2 ⌈C_card⌉₊
  let D_c : ℕ := ⌈d_card⌉₊
  let C_K : ℝ := (M_c : ℝ) + (D_c : ℝ) + (k + 2 : ℝ) ^ 2 + 2
  let C : ℝ := (C_K * C_log) ^ γ * max C_hi C_low
  have hCK_pos : 0 < C_K := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N hN Θ hΘ_card f c_Q hBI_q ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_eps12_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (ε₁ + ε₂ / 2) :=
    Real.one_le_rpow hN_ge1 (by linarith)
  have hN_eps_le : (N : ℝ) ^ ε₁ ≤ (N : ℝ) ^ (ε₁ + ε₂ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  let A_B : (Fin (k + 2) → Fin N) → Fin (k + 2) → ι → ℝ≥0∞ := fun b j θ ↦
    weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ)
  let A_Q : Fin (k + 2) → ι → ℝ≥0∞ := fun j θ ↦
    weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ)
  have hA_sub : ∀ b j θ, A_B b j θ ^ (2 : ℝ) ≤
      ENNReal.ofReal (C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) * A_Q j θ ^ (2 : ℝ) := by
    intro b j θ
    have h1 := weightedCubeAvg_subcube_le (n := k + 2) hE hN_pos
      (by nlinarith : (N : ℝ) ≤ (N : ℝ) ^ 2) hq_pos (subGridCenter_mem_cube c_Q b) (f j θ)
    have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 2 / q)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show q * (2 / q) = 2 by field_simp [hq_pos.ne'],
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at h2
    refine h2.trans_eq ?_
    congr 2
    rw [show (N : ℝ) ^ 2 / (N : ℝ) = (N : ℝ) by field_simp [hN_pos.ne'],
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (N : ℝ) (k + 2), ← Real.rpow_mul hN_pos.le]
    congr 2; push_cast; ring
  let M_j : Fin (k + 2) → ℝ≥0∞ := fun j ↦ (Θ j).sup (A_Q j)
  -- Trivial case: if `M_j j₀ = 0` for some `j₀`, then the LHS is `0`.
  by_cases hzero : ∃ j₀ : Fin (k + 2), M_j j₀ = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hLHS0 : ∀ b : Fin (k + 2) → Fin N,
        ∏ j : Fin (k + 2), (∑ θ ∈ Θ j, A_B b j θ ^ (2 : ℝ)) ^ β = 0 := fun b ↦ by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have hsum0 : ∑ θ ∈ Θ j₀, A_B b j₀ θ ^ (2 : ℝ) = 0 :=
        Finset.sum_eq_zero fun θ hθ ↦ by
          have hAQ0 : A_Q j₀ θ = 0 := le_antisymm ((Finset.le_sup hθ).trans_eq hj₀) zero_le
          have hAB0 : A_B b j₀ θ ^ (2 : ℝ) ≤ 0 := by
            simpa [hAQ0, ENNReal.zero_rpow_of_pos zero_lt_two] using hA_sub b j₀ θ
          exact le_antisymm hAB0 zero_le
      rw [hsum0, ENNReal.zero_rpow_of_pos hβ_pos]
    have hsum0 : ∑ b : Fin (k + 2) → Fin N,
        ∏ j : Fin (k + 2), (∑ θ ∈ Θ j, A_B b j θ ^ (2 : ℝ)) ^ β = 0 :=
      Finset.sum_eq_zero fun b _ ↦ hLHS0 b
    change ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
        (∑ b : Fin (k + 2) → Fin N,
          ∏ j : Fin (k + 2), (∑ θ ∈ Θ j, A_B b j θ ^ (2 : ℝ)) ^ β) ≤ _
    rw [hsum0, mul_zero]
    exact zero_le
  push Not at hzero
  have hΘ_ne : ∀ j, (Θ j).Nonempty := fun j ↦ by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hzero j (by simp [M_j, hemp])
  have hM_sq_le : ∀ j, M_j j ^ (2 : ℝ) ≤ ∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ) := fun j ↦ by
    obtain ⟨θ₀, hθ₀, heq⟩ := Finset.exists_mem_eq_sup (Θ j) (hΘ_ne j) (A_Q j)
    rw [show M_j j = A_Q j θ₀ from heq]
    exact Finset.single_le_sum (f := fun θ ↦ A_Q j θ ^ (2 : ℝ)) (fun _ _ ↦ zero_le) hθ₀
  -- Infinite case: if `M_j j₀ = ⊤`, every RHS factor is nonzero and `j₀` is `⊤`.
  by_cases htop : ∃ j₀ : Fin (k + 2), M_j j₀ = ⊤
  · obtain ⟨j₀, hj₀⟩ := htop
    have hsum_top : (∑ θ ∈ Θ j₀, A_Q j₀ θ ^ (2 : ℝ)) ^ β = ⊤ := by
      have h1 : (⊤ : ℝ≥0∞) ≤ ∑ θ ∈ Θ j₀, A_Q j₀ θ ^ (2 : ℝ) := by
        calc (⊤ : ℝ≥0∞) = M_j j₀ ^ (2 : ℝ) := by
              rw [hj₀, ENNReal.top_rpow_of_pos zero_lt_two]
          _ ≤ ∑ θ ∈ Θ j₀, A_Q j₀ θ ^ (2 : ℝ) := hM_sq_le j₀
      rw [top_le_iff.mp h1, ENNReal.top_rpow_of_pos hβ_pos]
    have hfac_ne0 : ∀ j : Fin (k + 2),
        (∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ)) ^ β ≠ 0 := fun j ↦ by
      have hMsq_ne0 : M_j j ^ (2 : ℝ) ≠ 0 := by
        rw [ne_eq, ENNReal.rpow_eq_zero_iff]
        rintro (⟨hM0, _⟩ | ⟨_, h2neg⟩)
        · exact hzero j hM0
        · linarith
      have hsum_ne0 : ∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ) ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hMsq_ne0) (hM_sq_le j))
      rw [ne_eq, ENNReal.rpow_eq_zero_iff]
      rintro (⟨hs0, _⟩ | ⟨_, hbneg⟩)
      · exact hsum_ne0 hs0
      · linarith
    have hprod_top :
        ∏ j : Fin (k + 2), (∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ)) ^ β = ⊤ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hsum_top]
      exact ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_ne0 j)
    have hpre1 : ENNReal.ofReal (C * (N : ℝ) ^ (ε₁ + ε₂)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    have hpre2 : ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    change _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (ε₁ + ε₂)) *
      ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
        ∏ j : Fin (k + 2), (∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ)) ^ β
    rw [hprod_top, ENNReal.mul_top (mul_ne_zero hpre1 hpre2)]
    exact le_top
  push Not at htop
  have hM_ne_top : ∀ j, M_j j ≠ ⊤ := htop
  let m_real : Fin (k + 2) → ℝ := fun j ↦ (M_j j).toReal
  have hm_pos : ∀ j, 0 < m_real j := fun j ↦ ENNReal.toReal_pos (hzero j) (hM_ne_top j)
  have hM_eq : ∀ j, M_j j = ENNReal.ofReal (m_real j) := fun j ↦
    (ENNReal.ofReal_toReal (hM_ne_top j)).symm
  -- Dyadic depth `K_depth` chosen uniformly across `j`.
  let K_depth : ℕ := M_c + D_c * Nat.clog 2 N + (k + 2) ^ 2 * Nat.clog 2 N + 1
  have hpow2_K : ∀ j : Fin (k + 2),
      ((Θ j).card : ℝ) * (N : ℝ) ^ ((k + 2) ^ 2) ≤ (2 : ℝ) ^ K_depth := fun j ↦ by
    have hC_ceil : C_card ≤ (2 : ℝ) ^ M_c := by
      have h1 : C_card ≤ (⌈C_card⌉₊ : ℝ) := Nat.le_ceil C_card
      have h2 : (⌈C_card⌉₊ : ℝ) ≤ (2 : ℝ) ^ M_c := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈C_card⌉₊
      exact h1.trans h2
    have hN_clog : (N : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 N := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
    have hNd_le : (N : ℝ) ^ d_card ≤ (2 : ℝ) ^ (D_c * Nat.clog 2 N) := by
      calc (N : ℝ) ^ d_card
          ≤ (N : ℝ) ^ (D_c : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (Nat.le_ceil d_card)
        _ = (N : ℝ) ^ D_c := Real.rpow_natCast (N : ℝ) D_c
        _ ≤ ((2 : ℝ) ^ Nat.clog 2 N) ^ D_c :=
            pow_le_pow_left₀ hN_pos.le hN_clog D_c
        _ = (2 : ℝ) ^ (D_c * Nat.clog 2 N) := by
            rw [← pow_mul, mul_comm (Nat.clog 2 N) D_c]
    have hcard_le : ((Θ j).card : ℝ) ≤ (2 : ℝ) ^ M_c * (2 : ℝ) ^ (D_c * Nat.clog 2 N) := by
      calc ((Θ j).card : ℝ)
          ≤ C_card * (N : ℝ) ^ d_card := hΘ_card j
        _ ≤ C_card * (2 : ℝ) ^ (D_c * Nat.clog 2 N) :=
            mul_le_mul_of_nonneg_left hNd_le hC_card.le
        _ ≤ (2 : ℝ) ^ M_c * (2 : ℝ) ^ (D_c * Nat.clog 2 N) :=
            mul_le_mul_of_nonneg_right hC_ceil (by positivity)
    calc ((Θ j).card : ℝ) * (N : ℝ) ^ ((k + 2) ^ 2)
        ≤ ((2 : ℝ) ^ M_c * (2 : ℝ) ^ (D_c * Nat.clog 2 N)) *
            ((2 : ℝ) ^ Nat.clog 2 N) ^ ((k + 2) ^ 2) :=
          mul_le_mul hcard_le (pow_le_pow_left₀ hN_pos.le hN_clog _) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (M_c + D_c * Nat.clog 2 N + (k + 2) ^ 2 * Nat.clog 2 N) := by
          rw [← pow_mul, mul_comm (Nat.clog 2 N), ← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ K_depth :=
          pow_le_pow_right₀ (by norm_num) (by dsimp [K_depth]; omega)
  have hK_poly : ((K_depth + 1 : ℕ) : ℝ) ^ γ ≤ (C_K * C_log) ^ γ * (N : ℝ) ^ (ε₂ / 2) := by
    have hK_le : ((K_depth + 1 : ℕ) : ℝ) ≤ C_K * ((Nat.clog 2 N : ℝ) + 1) := by
      have hcn : (0 : ℝ) ≤ (Nat.clog 2 N : ℝ) := Nat.cast_nonneg _
      dsimp [K_depth, C_K]; push_cast; nlinarith
    have hlog : (Nat.clog 2 N : ℝ) + 1 ≤ C_log * (N : ℝ) ^ (ε₂ / (2 * γ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using hclog N hN
    calc ((K_depth + 1 : ℕ) : ℝ) ^ γ
        ≤ (C_K * (C_log * (N : ℝ) ^ (ε₂ / (2 * γ)))) ^ γ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _)
            (hK_le.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) hγ_pos.le
      _ = (C_K * C_log) ^ γ * ((N : ℝ) ^ (ε₂ / (2 * γ))) ^ γ := by
          rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
      _ = (C_K * C_log) ^ γ * (N : ℝ) ^ (ε₂ / 2) := by
          rw [← Real.rpow_mul hN_pos.le]; congr 2; field_simp [hγ_pos.ne']
  have h2neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) := zpow_pos zero_lt_two _
  -- Define dyadic bands `band j o` for `o : Option (Fin K_depth)`.
  let band : Fin (k + 2) → Option (Fin K_depth) → Finset ι := fun j o ↦
    match o with
    | none => (Θ j).filter fun θ ↦
        A_Q j θ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(K_depth : ℤ)) * m_real j)
    | some d => (Θ j).filter fun θ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-((d.val + 1 : ℕ) : ℤ)) * m_real j) < A_Q j θ ∧
        A_Q j θ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(d.val : ℤ)) * m_real j)
  have hband_sub : ∀ j o, band j o ⊆ Θ j := fun j o ↦ by
    cases o <;> exact Finset.filter_subset _ _
  have hband_cov : ∀ j, ∀ θ ∈ Θ j, ∃ o : Option (Fin K_depth), θ ∈ band j o := fun j θ hθ ↦ by
    have hAQ_le : A_Q j θ ≤ M_j j := Finset.le_sup hθ
    have hAQ_ne_top : A_Q j θ ≠ ⊤ := ne_top_of_le_ne_top (hM_ne_top j) hAQ_le
    have hreal_le : (A_Q j θ).toReal ≤ m_real j :=
      ENNReal.toReal_mono (hM_ne_top j) hAQ_le
    have hAQ_eq : A_Q j θ = ENNReal.ofReal (A_Q j θ).toReal :=
      (ENNReal.ofReal_toReal hAQ_ne_top).symm
    rcases PaperLib.Analysis.MeanInequalities.dyadic_band_exists (K := K_depth) hreal_le with
      hlow | ⟨d, hd1, hd2⟩
    · refine ⟨none, Finset.mem_filter.mpr ⟨hθ, ?_⟩⟩
      rw [hAQ_eq]; exact ENNReal.ofReal_le_ofReal hlow
    · refine ⟨some d, Finset.mem_filter.mpr ⟨hθ, ?_, ?_⟩⟩
      · rw [hAQ_eq]
        have hpos_d : 0 < (2 : ℝ) ^ (-((d.val + 1 : ℕ) : ℤ)) * m_real j :=
          mul_pos (zpow_pos zero_lt_two _) (hm_pos j)
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hpos_d hd1)).mpr hd1
      · rw [hAQ_eq]; exact ENNReal.ofReal_le_ofReal hd2
  -- Uniform RHS abbreviation
  let RHS_prod : ℝ≥0∞ :=
    ∏ j : Fin (k + 2), (∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ)) ^ β
  -- Bound on each fixed tuple `φ : Fin (k + 2) → Option (Fin K_depth)`.
  have hφ_bd : ∀ φ : Fin (k + 2) → Option (Fin K_depth),
      ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
        ∑ b : Fin (k + 2) → Fin N,
          ∏ j : Fin (k + 2), (∑ θ ∈ band j (φ j), A_B b j θ ^ (2 : ℝ)) ^ β ≤
      ENNReal.ofReal (max C_hi C_low * (N : ℝ) ^ (ε₁ + ε₂ / 2)) *
        ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := fun φ ↦ by
    by_cases hlow_case : ∃ j₀ : Fin (k + 2), φ j₀ = none
    · -- Case A: at least one `j₀` is in the negligible low band `none`.
      obtain ⟨j₀, hj₀⟩ := hlow_case
      have hterm_j₀ : ∀ b : Fin (k + 2) → Fin N,
          ∑ θ ∈ band j₀ none, A_B b j₀ θ ^ (2 : ℝ) ≤
            ENNReal.ofReal (((Θ j₀).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) *
              (C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q))) *
              ∑ θ ∈ Θ j₀, A_Q j₀ θ ^ (2 : ℝ) := fun b ↦ by
        have hpt : ∀ θ ∈ band j₀ none,
            A_B b j₀ θ ^ (2 : ℝ) ≤
              ENNReal.ofReal (C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) *
                (ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (K_depth : ℤ)))) * M_j j₀ ^ (2 : ℝ)) := by
          intro θ hθ
          have hle := (Finset.mem_filter.mp hθ).2
          have hsq : A_Q j₀ θ ^ (2 : ℝ) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (K_depth : ℤ)))) * M_j j₀ ^ (2 : ℝ) := by
            have h1 := ENNReal.rpow_le_rpow hle (by positivity : (0 : ℝ) ≤ 2)
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← hM_eq j₀, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at h1
            refine h1.trans_eq ?_
            congr 2
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← zpow_natCast,
              ← zpow_mul]
            congr 1; ring
          exact (hA_sub b j₀ θ).trans (mul_le_mul_right hsq _)
        have hcard_le : ((band j₀ none).card : ℝ) ≤ ((Θ j₀).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (hband_sub j₀ none)
        calc ∑ θ ∈ band j₀ none, A_B b j₀ θ ^ (2 : ℝ)
            ≤ ∑ _ ∈ band j₀ none,
                ENNReal.ofReal (C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) *
                  (ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (K_depth : ℤ)))) * M_j j₀ ^ (2 : ℝ)) :=
              Finset.sum_le_sum hpt
          _ = ENNReal.ofReal (((band j₀ none).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) *
                (C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q))) * M_j j₀ ^ (2 : ℝ) := by
              have hX_nn : 0 ≤ C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q) :=
                mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _)
                  (Real.rpow_nonneg hN_pos.le _)
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← mul_assoc, ← mul_assoc,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hX_nn)]
              congr 2; ring
          _ ≤ ENNReal.ofReal (((Θ j₀).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) *
                (C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q))) *
                ∑ θ ∈ Θ j₀, A_Q j₀ θ ^ (2 : ℝ) := by
              have hX_nn : 0 ≤ C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q) :=
                mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _)
                  (Real.rpow_nonneg hN_pos.le _)
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hM_sq_le j₀)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcard_le h2neg_pos.le) hX_nn
      have hterm_other : ∀ b j,
          ∑ θ ∈ band j (φ j), A_B b j θ ^ (2 : ℝ) ≤
            ENNReal.ofReal (C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) *
              ∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ) := fun b j ↦ by
        calc ∑ θ ∈ band j (φ j), A_B b j θ ^ (2 : ℝ)
            ≤ ∑ θ ∈ band j (φ j),
                ENNReal.ofReal (C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) *
                  A_Q j θ ^ (2 : ℝ) := Finset.sum_le_sum fun θ _ ↦ hA_sub b j θ
          _ = ENNReal.ofReal (C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) *
                ∑ θ ∈ band j (φ j), A_Q j θ ^ (2 : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ ENNReal.ofReal (C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) *
                ∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ) :=
              mul_le_mul_right (Finset.sum_le_sum_of_subset (hband_sub j (φ j))) _
      have hkill : ((Θ j₀).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) *
          ((N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) ^ (k + 2) ≤ 1 := by
        have h1 := hpow2_K j₀
        have hcard1 : (1 : ℝ) ≤ ((Θ j₀).card : ℝ) := by
          exact_mod_cast (hΘ_ne j₀).card_pos
        have hN_exp : ((N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) ^ (k + 2) ≤
            ((N : ℝ) ^ ((k + 2) ^ 2)) ^ 2 := by
          rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hN_pos.le,
            ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_natCast (N : ℝ) ((k + 2) ^ 2),
            ← Real.rpow_mul hN_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
          have hdiv : 2 * (k + 2 : ℝ) / q ≤ (k + 2 : ℝ) := by
            rw [div_le_iff₀ hq_pos]; nlinarith
          push_cast; nlinarith
        have hsq_le : ((Θ j₀).card : ℝ) * ((N : ℝ) ^ ((k + 2) ^ 2)) ^ 2 ≤
            (2 : ℝ) ^ (2 * K_depth) := by
          have h2 : (((Θ j₀).card : ℝ) * (N : ℝ) ^ ((k + 2) ^ 2)) ^ 2 ≤
              ((2 : ℝ) ^ K_depth) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hN_pos.le _)) h1 2
          rw [mul_pow, ← pow_mul (2 : ℝ), mul_comm K_depth 2] at h2
          have hsq_card : ((Θ j₀).card : ℝ) ≤ ((Θ j₀).card : ℝ) ^ 2 := by nlinarith
          have hnn : 0 ≤ ((N : ℝ) ^ ((k + 2) ^ 2)) ^ 2 := pow_nonneg (pow_nonneg hN_pos.le _) 2
          nlinarith
        have h2neg : (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) = ((2 : ℝ) ^ (2 * K_depth))⁻¹ := by
          rw [zpow_neg, show (2 : ℤ) * (K_depth : ℤ) = ((2 * K_depth : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast]
        have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * K_depth))⁻¹ :=
          inv_nonneg.mpr (pow_nonneg zero_le_two _)
        rw [h2neg]
        calc ((Θ j₀).card : ℝ) * ((2 : ℝ) ^ (2 * K_depth))⁻¹ *
                ((N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) ^ (k + 2)
            = (((Θ j₀).card : ℝ) * ((N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) ^ (k + 2)) *
                ((2 : ℝ) ^ (2 * K_depth))⁻¹ := by ring
          _ ≤ (((Θ j₀).card : ℝ) * ((N : ℝ) ^ ((k + 2) ^ 2)) ^ 2) *
                ((2 : ℝ) ^ (2 * K_depth))⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hN_exp (Nat.cast_nonneg _)) hinv_nn
          _ ≤ (2 : ℝ) ^ (2 * K_depth) * ((2 : ℝ) ^ (2 * K_depth))⁻¹ :=
              mul_le_mul_of_nonneg_right hsq_le hinv_nn
          _ = 1 := mul_inv_cancel₀ (pow_pos zero_lt_two _).ne'
      have hprod_b : ∀ b : Fin (k + 2) → Fin N,
          ∏ j : Fin (k + 2), (∑ θ ∈ band j (φ j), A_B b j θ ^ (2 : ℝ)) ^ β ≤
            ENNReal.ofReal C_low * RHS_prod := fun b ↦ by
        let X : ℝ := C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q)
        have hX_nn : 0 ≤ X := mul_nonneg
          (Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _)
          (Real.rpow_nonneg hN_pos.le _)
        have hY_nn : 0 ≤ ((Θ j₀).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) * X :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h2neg_pos.le) hX_nn
        have hfac : ∀ j : Fin (k + 2),
            (∑ θ ∈ band j (φ j), A_B b j θ ^ (2 : ℝ)) ^ β ≤
              (if j = j₀ then
                ENNReal.ofReal ((((Θ j₀).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) * X) ^ β)
               else ENNReal.ofReal (X ^ β)) *
              (∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ)) ^ β := fun j ↦ by
          split_ifs with hjj
          · subst hjj; rw [hj₀]
            calc (∑ θ ∈ band j none, A_B b j θ ^ (2 : ℝ)) ^ β
                ≤ (ENNReal.ofReal (((Θ j).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) * X) *
                    ∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ)) ^ β :=
                  ENNReal.rpow_le_rpow (hterm_j₀ b) hβ_pos.le
              _ = _ := by
                  rw [ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le,
                    ENNReal.ofReal_rpow_of_nonneg hY_nn hβ_pos.le]
          · calc (∑ θ ∈ band j (φ j), A_B b j θ ^ (2 : ℝ)) ^ β
                ≤ (ENNReal.ofReal X * ∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ)) ^ β :=
                  ENNReal.rpow_le_rpow (hterm_other b j) hβ_pos.le
              _ = _ := by
                  rw [ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le,
                    ENNReal.ofReal_rpow_of_nonneg hX_nn hβ_pos.le]
        have hcoef : ∏ j : Fin (k + 2),
              (if j = j₀ then
                ENNReal.ofReal ((((Θ j₀).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) * X) ^ β)
               else ENNReal.ofReal (X ^ β)) ≤
            ENNReal.ofReal C_low := by
          simp only [Finset.prod_ite, Finset.filter_eq' _ j₀, Finset.mem_univ, ↓reduceIte,
            Finset.prod_const, Finset.card_singleton, pow_one]
          have hcard_ne :
              (Finset.univ.filter (fun j : Fin (k + 2) ↦ ¬j = j₀)).card = k + 1 := by
            rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ j₀),
              Finset.card_univ, Fintype.card_fin]
            omega
          rw [hcard_ne, ← ENNReal.ofReal_pow (Real.rpow_nonneg hX_nn _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hY_nn _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.rpow_natCast (X ^ β) (k + 1), ← Real.rpow_mul hX_nn,
            mul_comm β ((k + 1 : ℕ) : ℝ), Real.rpow_mul hX_nn,
            Real.rpow_natCast, ← Real.mul_rpow hY_nn (pow_nonneg hX_nn _)]
          have hinside : ((Θ j₀).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) * X *
              X ^ (k + 1) ≤ (C_sub ^ (2 / q)) ^ (k + 2) := by
            have hpow_merge : X * X ^ (k + 1) =
                (C_sub ^ (2 / q)) ^ (k + 2) * ((N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) ^ (k + 2) := by
              dsimp [X]; rw [← pow_succ', mul_pow]
            calc ((Θ j₀).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) * X * X ^ (k + 1)
                = ((Θ j₀).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) * (X * X ^ (k + 1)) := by
                  ring
              _ = (((Θ j₀).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) *
                    ((N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) ^ (k + 2)) *
                    (C_sub ^ (2 / q)) ^ (k + 2) := by rw [hpow_merge]; ring
              _ ≤ 1 * (C_sub ^ (2 / q)) ^ (k + 2) :=
                    mul_le_mul_of_nonneg_right hkill
                      (pow_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _) _)
              _ = (C_sub ^ (2 / q)) ^ (k + 2) := one_mul _
          calc (((Θ j₀).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) * X * X ^ (k + 1)) ^ β
              ≤ ((C_sub ^ (2 / q)) ^ (k + 2)) ^ β :=
                Real.rpow_le_rpow (mul_nonneg hY_nn (pow_nonneg hX_nn _)) hinside hβ_pos.le
            _ = C_low := by
                rw [← Real.rpow_natCast (C_sub ^ (2 / q)) (k + 2),
                  ← Real.rpow_mul (by positivity)]
                congr 1; dsimp [β]; push_cast; field_simp
        calc ∏ j : Fin (k + 2), (∑ θ ∈ band j (φ j), A_B b j θ ^ (2 : ℝ)) ^ β
            ≤ ∏ j : Fin (k + 2),
                ((if j = j₀ then
                  ENNReal.ofReal ((((Θ j₀).card : ℝ) * (2 : ℝ) ^ (-(2 * (K_depth : ℤ))) *
                    (C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q))) ^ β)
                 else
                  ENNReal.ofReal ((C_sub ^ (2 / q) * (N : ℝ) ^ (2 * (k + 2 : ℝ) / q)) ^ β)) *
                (∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ)) ^ β) :=
              Finset.prod_le_prod fun j _ ↦ hfac j
          _ = (∏ j : Fin (k + 2), _) * RHS_prod := Finset.prod_mul_distrib
          _ ≤ ENNReal.ofReal C_low * RHS_prod := mul_le_mul_left hcoef _
      have hcard_b : (Fintype.card (Fin (k + 2) → Fin N) : ℝ≥0∞) =
          ENNReal.ofReal ((N : ℝ) ^ (k + 2)) := by
        simp [Fintype.card_pi, ENNReal.ofReal_pow hN_pos.le]
      have hvol_eq : ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * ENNReal.ofReal ((N : ℝ) ^ (k + 2)) =
          ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      have hClow_le : C_low ≤ max C_hi C_low * (N : ℝ) ^ (ε₁ + ε₂ / 2) :=
        (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hN_eps12_ge1)
      calc ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
              ∑ b : Fin (k + 2) → Fin N,
                ∏ j : Fin (k + 2), (∑ θ ∈ band j (φ j), A_B b j θ ^ (2 : ℝ)) ^ β
          ≤ ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
              ∑ _ : Fin (k + 2) → Fin N, ENNReal.ofReal C_low * RHS_prod :=
            mul_le_mul_right (Finset.sum_le_sum fun b _ ↦ hprod_b b) _
        _ = ENNReal.ofReal C_low * ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_b, ← hvol_eq]; ring
        _ ≤ ENNReal.ofReal (max C_hi C_low * (N : ℝ) ^ (ε₁ + ε₂ / 2)) *
              ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod :=
            mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hClow_le) _) _
    · -- Case B: all `φ j = some (d j)` are dyadically constant bands; apply `hBI_q`.
      push Not at hlow_case
      let S : Fin (k + 2) → Finset ι := fun j ↦ band j (φ j)
      have hS_sub : ∀ j, S j ⊆ Θ j := fun j ↦ hband_sub j (φ j)
      have hholder_b : ∀ b : Fin (k + 2) → Fin N,
          ∏ j : Fin (k + 2), (∑ θ ∈ S j, A_B b j θ ^ (2 : ℝ)) ^ β ≤
            (∏ j : Fin (k + 2),
              ENNReal.ofReal (((S j).card : ℝ) ^ ((1 / 2 - 1 / q) * (2 * β)))) *
            ∏ j : Fin (k + 2), (∑ θ ∈ S j, A_B b j θ ^ q) ^ α := fun b ↦ by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod fun j _ ↦ ?_
        simpa [h2β_div_q] using PaperLib.Analysis.MeanInequalities.ennreal_finset_l2_le_lq
          (S j) (A_B b j) hq.le hβ_pos.le
      have hBI_app := hBI_q S hS_sub
      have hdyad_j : ∀ j : Fin (k + 2),
          ENNReal.ofReal (((S j).card : ℝ) ^ ((1 / 2 - 1 / q) * (2 * β))) *
              (∑ θ ∈ S j, A_Q j θ ^ q) ^ α ≤
            ENNReal.ofReal ((2 : ℝ) ^ (2 * β)) * (∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ)) ^ β := fun j ↦ by
        obtain ⟨d, hd⟩ : ∃ d : Fin K_depth, φ j = some d := by
          cases hφj : φ j with
          | none => exact absurd hφj (hlow_case j)
          | some d => exact ⟨d, rfl⟩
        let lam : ℝ := (2 : ℝ) ^ (-(d.val : ℤ)) * m_real j
        have hlam_pos : 0 < lam := by have := hm_pos j; positivity
        have hup : ∀ θ ∈ S j, A_Q j θ ≤ ENNReal.ofReal lam := fun θ hθ ↦ by
          dsimp [S] at hθ; rw [hd] at hθ; exact (Finset.mem_filter.mp hθ).2.2
        have hlo : ∀ θ ∈ S j, ENNReal.ofReal (lam / 2) ≤ A_Q j θ := fun θ hθ ↦ by
          dsimp [S] at hθ; rw [hd] at hθ
          have hlt := (Finset.mem_filter.mp hθ).2.1
          have heq : (2 : ℝ) ^ (-((d.val + 1 : ℕ) : ℤ)) * m_real j = lam / 2 := by
            dsimp [lam]
            have hexp : -((d.val : ℤ) + 1) = -(d.val : ℤ) - 1 := by ring
            rw [hexp, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
            ring
          rw [← heq]; exact hlt.le
        have hsum_up : ∑ θ ∈ S j, A_Q j θ ^ q ≤
            ENNReal.ofReal ((S j).card : ℝ) * ENNReal.ofReal lam ^ q := by
          calc ∑ θ ∈ S j, A_Q j θ ^ q
              ≤ ∑ _ ∈ S j, ENNReal.ofReal lam ^ q :=
                Finset.sum_le_sum fun θ hθ ↦ ENNReal.rpow_le_rpow (hup θ hθ) hq_pos.le
            _ = ENNReal.ofReal ((S j).card : ℝ) * ENNReal.ofReal lam ^ q := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
        have hsum_lo : ENNReal.ofReal ((S j).card : ℝ) * ENNReal.ofReal lam ^ (2 : ℝ) ≤
            ENNReal.ofReal 4 * ∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ) := by
          have hpt_lo : ∀ θ ∈ S j, ENNReal.ofReal lam ^ (2 : ℝ) ≤
              ENNReal.ofReal 4 * A_Q j θ ^ (2 : ℝ) := fun θ hθ ↦ by
            have h1 : ENNReal.ofReal lam ≤ ENNReal.ofReal 2 * A_Q j θ := by
              calc ENNReal.ofReal lam
                  = ENNReal.ofReal 2 * ENNReal.ofReal (lam / 2) := by
                    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
                _ ≤ ENNReal.ofReal 2 * A_Q j θ := mul_le_mul_right (hlo θ hθ) _
            have h2 := ENNReal.rpow_le_rpow h1 zero_le_two
            have h2sq : (2 : ℝ) ^ (2 : ℝ) = 4 := by rw [Real.rpow_two]; norm_num
            rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
              ENNReal.ofReal_rpow_of_nonneg zero_le_two zero_le_two, h2sq] at h2
            exact h2
          calc ENNReal.ofReal ((S j).card : ℝ) * ENNReal.ofReal lam ^ (2 : ℝ)
              = ∑ _ ∈ S j, ENNReal.ofReal lam ^ (2 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
            _ ≤ ∑ θ ∈ S j, ENNReal.ofReal 4 * A_Q j θ ^ (2 : ℝ) := Finset.sum_le_sum hpt_lo
            _ = ENNReal.ofReal 4 * ∑ θ ∈ S j, A_Q j θ ^ (2 : ℝ) := (Finset.mul_sum _ _ _).symm
            _ ≤ ENNReal.ofReal 4 * ∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ) :=
                mul_le_mul_right (Finset.sum_le_sum_of_subset (hS_sub j)) _
        have hexp_card : (1 / 2 - 1 / q) * (2 * β) + α = β := by
          rw [← h2β_div_q]; ring
        calc ENNReal.ofReal (((S j).card : ℝ) ^ ((1 / 2 - 1 / q) * (2 * β))) *
                (∑ θ ∈ S j, A_Q j θ ^ q) ^ α
            ≤ ENNReal.ofReal (((S j).card : ℝ) ^ ((1 / 2 - 1 / q) * (2 * β))) *
                (ENNReal.ofReal ((S j).card : ℝ) * ENNReal.ofReal lam ^ q) ^ α :=
              mul_le_mul_right (ENNReal.rpow_le_rpow hsum_up hα_pos.le) _
          _ = ENNReal.ofReal (((S j).card : ℝ) ^ ((1 / 2 - 1 / q) * (2 * β))) *
                ENNReal.ofReal (((S j).card : ℝ) ^ α) *
                (ENNReal.ofReal lam ^ (2 : ℝ)) ^ β := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hα_pos.le,
                ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hα_pos.le,
                ← ENNReal.rpow_mul, hq_mul_α, ← ENNReal.rpow_mul, mul_comm 2 β, ← mul_assoc]
          _ = (ENNReal.ofReal ((S j).card : ℝ) * ENNReal.ofReal lam ^ (2 : ℝ)) ^ β := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le,
                ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hβ_pos.le]
              congr 1
              rcases Nat.eq_zero_or_pos (S j).card with h0 | hpos
              · have hsub_pos : 0 < (1 / 2 - 1 / q) * (2 * β) := by
                  have h1 : 0 < 1 / 2 - 1 / q := by
                    rw [sub_pos, div_lt_div_iff₀ hq_pos zero_lt_two]; linarith
                  positivity
                rw [h0, Nat.cast_zero, Real.zero_rpow hsub_pos.ne',
                  Real.zero_rpow hα_pos.ne', Real.zero_rpow hβ_pos.ne', ENNReal.ofReal_zero,
                  mul_zero]
              · have hc_pos : (0 : ℝ) < ((S j).card : ℝ) := Nat.cast_pos.mpr hpos
                rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _),
                  ← Real.rpow_add hc_pos, hexp_card]
          _ ≤ (ENNReal.ofReal 4 * ∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ)) ^ β :=
              ENNReal.rpow_le_rpow hsum_lo hβ_pos.le
          _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * β)) * (∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ)) ^ β := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le,
                ENNReal.ofReal_rpow_of_nonneg (by norm_num) hβ_pos.le]
              congr 2
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      have hChi_le : C_hi * (N : ℝ) ^ ε₁ ≤ max C_hi C_low * (N : ℝ) ^ (ε₁ + ε₂ / 2) :=
        mul_le_mul (le_max_left _ _) hN_eps_le (by positivity) (by positivity)
      calc ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
              ∑ b : Fin (k + 2) → Fin N,
                ∏ j : Fin (k + 2), (∑ θ ∈ S j, A_B b j θ ^ (2 : ℝ)) ^ β
          ≤ ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
              ∑ b : Fin (k + 2) → Fin N,
                (∏ j : Fin (k + 2),
                  ENNReal.ofReal (((S j).card : ℝ) ^ ((1 / 2 - 1 / q) * (2 * β)))) *
                ∏ j : Fin (k + 2), (∑ θ ∈ S j, A_B b j θ ^ q) ^ α :=
            mul_le_mul_right (Finset.sum_le_sum fun b _ ↦ hholder_b b) _
        _ = (∏ j : Fin (k + 2),
              ENNReal.ofReal (((S j).card : ℝ) ^ ((1 / 2 - 1 / q) * (2 * β)))) *
            (ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
              ∑ b : Fin (k + 2) → Fin N,
                ∏ j : Fin (k + 2), (∑ θ ∈ S j, A_B b j θ ^ q) ^ α) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (∏ j : Fin (k + 2),
              ENNReal.ofReal (((S j).card : ℝ) ^ ((1 / 2 - 1 / q) * (2 * β)))) *
            (ENNReal.ofReal (C_q * (N : ℝ) ^ ε₁) *
              ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
              ∏ j : Fin (k + 2), (∑ θ ∈ S j, A_Q j θ ^ q) ^ α) :=
            mul_le_mul_right hBI_app _
        _ = ENNReal.ofReal (C_q * (N : ℝ) ^ ε₁) *
              ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
              ∏ j : Fin (k + 2),
                (ENNReal.ofReal (((S j).card : ℝ) ^ ((1 / 2 - 1 / q) * (2 * β))) *
                  (∑ θ ∈ S j, A_Q j θ ^ q) ^ α) := by
            rw [Finset.prod_mul_distrib]; ring
        _ ≤ ENNReal.ofReal (C_q * (N : ℝ) ^ ε₁) *
              ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
              ∏ j : Fin (k + 2),
                (ENNReal.ofReal ((2 : ℝ) ^ (2 * β)) * (∑ θ ∈ Θ j, A_Q j θ ^ (2 : ℝ)) ^ β) :=
            mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ hdyad_j j) _
        _ = ENNReal.ofReal (C_hi * (N : ℝ) ^ ε₁) *
              ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by
            have h2pow : ((2 : ℝ) ^ (2 * β)) ^ (k + 2) = (2 : ℝ) ^ p := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * β)) (k + 2),
                ← Real.rpow_mul zero_le_two]
              congr 1; dsimp [β]; push_cast; field_simp
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_two _), h2pow]
            calc ENNReal.ofReal (C_q * (N : ℝ) ^ ε₁) *
                    ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
                    (ENNReal.ofReal ((2 : ℝ) ^ p) * RHS_prod)
                = (ENNReal.ofReal (C_q * (N : ℝ) ^ ε₁) * ENNReal.ofReal ((2 : ℝ) ^ p)) *
                    ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by ring
              _ = ENNReal.ofReal (C_hi * (N : ℝ) ^ ε₁) *
                    ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by
                  rw [← ENNReal.ofReal_mul (mul_nonneg hC_q.le (Real.rpow_nonneg hN_pos.le _))]
                  congr 3; dsimp [C_hi]; ring
        _ ≤ ENNReal.ofReal (max C_hi C_low * (N : ℝ) ^ (ε₁ + ε₂ / 2)) *
              ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod :=
            mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hChi_le) _) _
  -- Assemble over all `b : Fin (k + 2) → Fin N` and `φ : Fin (k + 2) → Option (Fin K_depth)`.
  have hcover_b : ∀ b : Fin (k + 2) → Fin N,
      ∏ j : Fin (k + 2), (∑ θ ∈ Θ j, A_B b j θ ^ (2 : ℝ)) ^ β ≤
        ENNReal.ofReal ((((K_depth + 1 : ℕ) : ℝ) ^ β) ^ (k + 2)) *
          ∑ φ : Fin (k + 2) → Option (Fin K_depth),
            ∏ j : Fin (k + 2), (∑ θ ∈ band j (φ j), A_B b j θ ^ (2 : ℝ)) ^ β := fun b ↦ by
    have hsplit_j : ∀ j : Fin (k + 2),
        (∑ θ ∈ Θ j, A_B b j θ ^ (2 : ℝ)) ^ β ≤
          ENNReal.ofReal (((K_depth + 1 : ℕ) : ℝ) ^ β) *
            ∑ o : Option (Fin K_depth), (∑ θ ∈ band j o, A_B b j θ ^ (2 : ℝ)) ^ β := fun j ↦ by
      have hcov_sum : ∑ θ ∈ Θ j, A_B b j θ ^ (2 : ℝ) ≤
          ∑ o : Option (Fin K_depth), ∑ θ ∈ band j o, A_B b j θ ^ (2 : ℝ) := by
        calc ∑ θ ∈ Θ j, A_B b j θ ^ (2 : ℝ)
            ≤ ∑ θ ∈ Θ j, ∑ o : Option (Fin K_depth),
                if θ ∈ band j o then A_B b j θ ^ (2 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun θ hθ ↦ ?_
              obtain ⟨o, ho⟩ := hband_cov j θ hθ
              have hsingle := Finset.single_le_sum
                (f := fun o : Option (Fin K_depth) ↦
                  if θ ∈ band j o then A_B b j θ ^ (2 : ℝ) else 0)
                (fun _ _ ↦ zero_le) (Finset.mem_univ o)
              simpa [ho] using hsingle
          _ = ∑ o : Option (Fin K_depth), ∑ θ ∈ Θ j,
                if θ ∈ band j o then A_B b j θ ^ (2 : ℝ) else 0 := Finset.sum_comm
          _ = ∑ o : Option (Fin K_depth), ∑ θ ∈ band j o, A_B b j θ ^ (2 : ℝ) := by
              refine Finset.sum_congr rfl fun o _ ↦ ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext θ; simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun h ↦ hband_sub j o h
      have hcard_opt : (Finset.univ : Finset (Option (Fin K_depth))).card = K_depth + 1 := by
        simp
      calc (∑ θ ∈ Θ j, A_B b j θ ^ (2 : ℝ)) ^ β
          ≤ (∑ o : Option (Fin K_depth), ∑ θ ∈ band j o, A_B b j θ ^ (2 : ℝ)) ^ β :=
            ENNReal.rpow_le_rpow hcov_sum hβ_pos.le
        _ ≤ ENNReal.ofReal (((K_depth + 1 : ℕ) : ℝ) ^ β) *
              ∑ o : Option (Fin K_depth), (∑ θ ∈ band j o, A_B b j θ ^ (2 : ℝ)) ^ β := by
            simpa [hcard_opt] using ennreal_finset_sum_rpow_le
              (Finset.univ : Finset (Option (Fin K_depth)))
              (fun o ↦ ∑ θ ∈ band j o, A_B b j θ ^ (2 : ℝ)) hβ_pos
    calc ∏ j : Fin (k + 2), (∑ θ ∈ Θ j, A_B b j θ ^ (2 : ℝ)) ^ β
        ≤ ∏ j : Fin (k + 2),
            (ENNReal.ofReal (((K_depth + 1 : ℕ) : ℝ) ^ β) *
              ∑ o : Option (Fin K_depth), (∑ θ ∈ band j o, A_B b j θ ^ (2 : ℝ)) ^ β) :=
          Finset.prod_le_prod fun j _ ↦ hsplit_j j
      _ = ENNReal.ofReal ((((K_depth + 1 : ℕ) : ℝ) ^ β) ^ (k + 2)) *
            ∏ j : Fin (k + 2),
              ∑ o : Option (Fin K_depth), (∑ θ ∈ band j o, A_B b j θ ^ (2 : ℝ)) ^ β := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity)]
      _ = ENNReal.ofReal ((((K_depth + 1 : ℕ) : ℝ) ^ β) ^ (k + 2)) *
            ∑ φ : Fin (k + 2) → Option (Fin K_depth),
              ∏ j : Fin (k + 2), (∑ θ ∈ band j (φ j), A_B b j θ ^ (2 : ℝ)) ^ β := by
          congr 1; exact Fintype.prod_sum _
  have hcard_φ : (Fintype.card (Fin (k + 2) → Option (Fin K_depth)) : ℝ≥0∞) =
      ENNReal.ofReal (((K_depth + 1 : ℕ) : ℝ) ^ (k + 2)) := by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
      ← ENNReal.ofReal_natCast, Nat.cast_pow]
  have hfinal_const : ((((K_depth + 1 : ℕ) : ℝ) ^ β) ^ (k + 2)) *
      (((K_depth + 1 : ℕ) : ℝ) ^ (k + 2)) * (max C_hi C_low * (N : ℝ) ^ (ε₁ + ε₂ / 2)) ≤
      C * (N : ℝ) ^ (ε₁ + ε₂) := by
    have hK_pos : (0 : ℝ) < ((K_depth + 1 : ℕ) : ℝ) := by positivity
    have hK_merge : ((((K_depth + 1 : ℕ) : ℝ) ^ β) ^ (k + 2)) *
        (((K_depth + 1 : ℕ) : ℝ) ^ (k + 2)) = ((K_depth + 1 : ℕ) : ℝ) ^ γ := by
      rw [← Real.rpow_natCast (_ ^ β), ← Real.rpow_mul hK_pos.le,
        ← Real.rpow_natCast ((K_depth + 1 : ℕ) : ℝ) (k + 2), ← Real.rpow_add hK_pos]
      congr 1; dsimp [γ]; push_cast; ring
    have hN_merge : (N : ℝ) ^ (ε₂ / 2) * (N : ℝ) ^ (ε₁ + ε₂ / 2) = (N : ℝ) ^ (ε₁ + ε₂) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    rw [hK_merge]
    calc ((K_depth + 1 : ℕ) : ℝ) ^ γ * (max C_hi C_low * (N : ℝ) ^ (ε₁ + ε₂ / 2))
        ≤ ((C_K * C_log) ^ γ * (N : ℝ) ^ (ε₂ / 2)) *
            (max C_hi C_low * (N : ℝ) ^ (ε₁ + ε₂ / 2)) :=
          mul_le_mul_of_nonneg_right hK_poly (by positivity)
      _ = C * ((N : ℝ) ^ (ε₂ / 2) * (N : ℝ) ^ (ε₁ + ε₂ / 2)) := by dsimp [C]; ring
      _ = C * (N : ℝ) ^ (ε₁ + ε₂) := by rw [hN_merge]
  calc ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
          ∑ b : Fin (k + 2) → Fin N, ∏ j : Fin (k + 2), (∑ θ ∈ Θ j, A_B b j θ ^ (2 : ℝ)) ^ β
      ≤ ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
          ∑ b : Fin (k + 2) → Fin N,
            ENNReal.ofReal ((((K_depth + 1 : ℕ) : ℝ) ^ β) ^ (k + 2)) *
              ∑ φ : Fin (k + 2) → Option (Fin K_depth),
                ∏ j : Fin (k + 2), (∑ θ ∈ band j (φ j), A_B b j θ ^ (2 : ℝ)) ^ β :=
        mul_le_mul_right (Finset.sum_le_sum fun b _ ↦ hcover_b b) _
    _ = ENNReal.ofReal ((((K_depth + 1 : ℕ) : ℝ) ^ β) ^ (k + 2)) *
          ∑ φ : Fin (k + 2) → Option (Fin K_depth),
            ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
              ∑ b : Fin (k + 2) → Fin N,
                ∏ j : Fin (k + 2), (∑ θ ∈ band j (φ j), A_B b j θ ^ (2 : ℝ)) ^ β := by
        rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((((K_depth + 1 : ℕ) : ℝ) ^ β) ^ (k + 2)) *
          ∑ _ : Fin (k + 2) → Option (Fin K_depth),
            ENNReal.ofReal (max C_hi C_low * (N : ℝ) ^ (ε₁ + ε₂ / 2)) *
              ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod :=
        mul_le_mul_right (Finset.sum_le_sum fun φ _ ↦ hφ_bd φ) _
    _ = ENNReal.ofReal (((((K_depth + 1 : ℕ) : ℝ) ^ β) ^ (k + 2)) *
          (((K_depth + 1 : ℕ) : ℝ) ^ (k + 2)) * (max C_hi C_low * (N : ℝ) ^ (ε₁ + ε₂ / 2))) *
          ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by
        have h1_nn : 0 ≤ (((K_depth + 1 : ℕ) : ℝ) ^ β) ^ (k + 2) :=
          pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
        have h2_nn : 0 ≤ ((K_depth + 1 : ℕ) : ℝ) ^ (k + 2) :=
          pow_nonneg (Nat.cast_nonneg _) _
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_φ,
          ← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul h1_nn,
          ← ENNReal.ofReal_mul (mul_nonneg h1_nn h2_nn)]
    _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (ε₁ + ε₂)) *
          ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod :=
        mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hfinal_const) _) _

/-- **Bourgain–Demeter $\ell^2$ Ball Inflation Step**:
for a transverse family of `(k + 2)` partial `N⁻¹`-tilings `Θ j` and cap-supported Schwartz
functions `f j θ`, the `midExp k`-average of the `ℓ²` multilinear expression inflates from scale
`N` to scale `N^2` with loss `C * N ^ ε`. -/
theorem ballInflation_step (k : ℕ) {ε M c_eta A ν : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hc : 0 < c_eta) (hA : 1 ≤ A) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 0 < N →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin k → ℝ), IsSignTuple σ →
            ∀ (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1)))),
              (∀ j, IsPartialCubeTiling (k + 1) (N : ℝ)⁻¹ (Θ j)) →
              (∀ θ : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)),
                (∀ j, θ j ∈ Θ j) →
                ν ≤ |(Matrix.of fun i j ↦ modelUnitNormal η σ (θ j) i).det|) →
              ∀ (f : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
                𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
                (∀ j, ∀ θ ∈ Θ j,
                  tsupport (𝓕 (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                    hypersurfaceVerticalNbhd (modelPhase η σ) ((N : ℝ)⁻¹ ^ 2)
                      (hypersurfaceCube θ (A * (N : ℝ)⁻¹))) →
                ∀ c_Q : EuclideanSpace ℝ (Fin (k + 2)),
                  ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
                    ∑ b : Fin (k + 2) → Fin N,
                      ∏ j : Fin (k + 2),
                        (∑ θ ∈ Θ j,
                          weightedCubeAvg (ballDecayExp k) (subGridCenter c_Q N b) (N : ℝ)
                            (midExp k) (f j θ) ^ (2 : ℝ)) ^
                          (critExp k / (2 * (k + 2 : ℝ))) ≤
                  ENNReal.ofReal (C * (N : ℝ) ^ ε) *
                    ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
                      ∏ j : Fin (k + 2),
                        (∑ θ ∈ Θ j,
                          weightedCubeAvg (ballDecayExp k) c_Q ((N : ℝ) ^ 2)
                            (midExp k) (f j θ) ^ (2 : ℝ)) ^
                          (critExp k / (2 * (k + 2 : ℝ))) := by
  obtain ⟨C_q, hC_q, hBI_q⟩ := ballInflation_q_pow k (ε := ε / 2) (by linarith) hM hc hA hν
  have hp : critExp k = midExp k * (k + 2 : ℝ) / (k + 1 : ℝ) := by
    rw [critExp_def, midExp_def]
    field_simp
    ring
  obtain ⟨C, hC, hstep⟩ := ballInflation_l2_of_lq (ι := EuclideanSpace ℝ (Fin (k + 1))) k
    (ballDecayExp_pos k).le (midExp_gt_two k) hp (by linarith : 0 ≤ ε / 2)
    (by linarith : 0 < ε / 2) (by positivity : (0 : ℝ) < 4 ^ (k + 1))
    (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ)) hC_q
  refine ⟨C, hC, fun N hN η hη σ hσ Θ hΘ hdet f hsupp c_Q ↦ ?_⟩
  have hcard : ∀ j, ((Θ j).card : ℝ) ≤ (4 : ℝ) ^ (k + 1) * (N : ℝ) ^ (k + 1 : ℝ) := fun j ↦ by
    have h1 := (hΘ j).card_le_four_div_pow
    rw [div_inv_eq_mul, mul_pow, ← Real.rpow_natCast (N : ℝ) (k + 1),
      Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hS : ∀ S : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))), (∀ j, S j ⊆ Θ j) →
      ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
        ∑ b : Fin (k + 2) → Fin N,
          ∏ j : Fin (k + 2),
            (∑ θ ∈ S j,
              weightedCubeAvg (ballDecayExp k) (subGridCenter c_Q N b) (N : ℝ) (midExp k)
                (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ) ^ midExp k) ^
              (1 / (k + 1 : ℝ)) ≤
      ENNReal.ofReal (C_q * (N : ℝ) ^ (ε / 2)) *
        ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
          ∏ j : Fin (k + 2),
            (∑ θ ∈ S j,
              weightedCubeAvg (ballDecayExp k) c_Q ((N : ℝ) ^ 2) (midExp k)
                (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ) ^ midExp k) ^
              (1 / (k + 1 : ℝ)) := fun S hS_sub ↦
    hBI_q N hN η hη σ hσ S (fun j ↦ (hΘ j).subset (hS_sub j))
      (fun θ hθ ↦ hdet θ fun j ↦ hS_sub j (hθ j)) f
      (fun j θ hθ ↦ hsupp j θ (hS_sub j hθ)) c_Q
  simpa only [add_halves] using hstep N hN Θ hcard (fun j θ ↦ (f j θ : _ → ℂ)) c_Q hS

-- Non-vacuity witness for `ballInflation_l2_of_lq` at `k = 0`, `E = 4`, `q = 3`, `p = 6`, `N = 1`.
example :
    let Θ : Fin 2 → Finset (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ {0}
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun _ _ _ ↦ (1 : ℂ)
    let c_Q : EuclideanSpace ℝ (Fin 2) := 0
    let A_Q : ℝ≥0∞ := weightedCubeAvg 4 c_Q ((1 : ℝ) ^ 2) 3 (f 0 0)
    0 < A_Q ∧ A_Q < ⊤ ∧
      ∃ C : ℝ, 0 < C ∧
        ENNReal.ofReal ((1 : ℝ) ^ (0 + 2)) *
          ∑ b : Fin (0 + 2) → Fin 1,
            ∏ j : Fin (0 + 2),
              (∑ θ ∈ Θ j,
                weightedCubeAvg 4 (subGridCenter c_Q 1 b) (1 : ℝ) 3 (f j θ) ^ (2 : ℝ)) ^
                ((6 : ℝ) / (2 * (0 + 2 : ℝ))) ≤
          ENNReal.ofReal (C * (1 : ℝ) ^ (0 + 1 : ℝ)) *
            ENNReal.ofReal (((1 : ℝ) ^ 2) ^ (0 + 2)) *
              ∏ j : Fin (0 + 2),
                (∑ θ ∈ Θ j,
                  weightedCubeAvg 4 c_Q ((1 : ℝ) ^ 2) 3 (f j θ) ^ (2 : ℝ)) ^
                  ((6 : ℝ) / (2 * (0 + 2 : ℝ))) := by
  intro Θ f c_Q A_Q
  have hAQ_pow : A_Q ^ (3 : ℝ) = ∫⁻ x, ENNReal.ofReal (sepPolyWt 4 c_Q 1 x) := by
    dsimp only [A_Q, f]
    rw [weightedCubeAvg_rpow 4 c_Q ((1 : ℝ) ^ 2) (by norm_num)]
    norm_num
  have hAQ_pos : 0 < A_Q := by
    have hlow : ENNReal.ofReal (1 / 16 : ℝ) ≤ A_Q ^ (3 : ℝ) := by
      have hcube_vol : volume (hypersurfaceCube c_Q 1) = 1 := by
        rw [volume_hypersurfaceCube c_Q (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
      have hpt : ∀ x ∈ hypersurfaceCube c_Q 1,
          ENNReal.ofReal (1 / 16 : ℝ) ≤ ENNReal.ofReal (sepPolyWt 4 c_Q 1 x) := fun x hx ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have hnorm : ‖x - c_Q‖ ≤ Real.sqrt 2 * (1 / 2) := by
          simpa using norm_sub_le_sqrt_mul_half_of_mem_cube (by norm_num : (0 : ℝ) ≤ 1) hx
        have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hbase : 1 + ‖x - c_Q‖ / 1 ≤ 2 := by linarith
        calc (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) := by norm_num
          _ ≤ (1 + ‖x - c_Q‖ / 1) ^ (-4 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)
          _ = sepPolyWt 4 c_Q 1 x := rfl
      calc ENNReal.ofReal (1 / 16 : ℝ)
          = ∫⁻ _ in hypersurfaceCube c_Q 1, ENNReal.ofReal (1 / 16 : ℝ) := by
              rw [setLIntegral_const, hcube_vol, mul_one]
        _ ≤ ∫⁻ x in hypersurfaceCube c_Q 1, ENNReal.ofReal (sepPolyWt 4 c_Q 1 x) :=
              setLIntegral_mono' (isClosed_hypersurfaceCube c_Q 1).measurableSet hpt
        _ ≤ ∫⁻ x, ENNReal.ofReal (sepPolyWt 4 c_Q 1 x) := setLIntegral_le_lintegral _ _
        _ = A_Q ^ (3 : ℝ) := hAQ_pow.symm
    have hpow_pos : 0 < A_Q ^ (3 : ℝ) := lt_of_lt_of_le (by norm_num) hlow
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    simp [h0] at hpow_pos
  have hAQ_top : A_Q < ⊤ := by
    obtain ⟨C_w, _, hCw⟩ := linteg_sepPolyWt_le (n := 2) (E := 4) (by norm_num : ((2 : ℕ) : ℝ) < 4)
    have hbd : A_Q ^ (3 : ℝ) ≤ ENNReal.ofReal C_w := by
      have h1 := hCw c_Q (R := 1) (by norm_num)
      simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
      rwa [hAQ_pow]
    have hne_top : A_Q ^ (3 : ℝ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    simp [htop] at hne_top
  obtain ⟨C, hC, hstep⟩ := ballInflation_l2_of_lq (ι := EuclideanSpace ℝ (Fin 1)) 0
    (E := 4) (q := 3) (p := 6) (ε₁ := 0) (ε₂ := 1) (C_card := 1) (d_card := 0) (C_q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hS_ex : ∀ S : Fin (0 + 2) → Finset (EuclideanSpace ℝ (Fin (0 + 1))), (∀ j, S j ⊆ Θ j) →
      ENNReal.ofReal (((1 : ℕ) : ℝ) ^ (0 + 2)) *
        ∑ b : Fin (0 + 2) → Fin 1,
          ∏ j : Fin (0 + 2),
            (∑ θ ∈ S j,
              weightedCubeAvg 4 (subGridCenter c_Q 1 b) ((1 : ℕ) : ℝ) 3 (f j θ) ^ (3 : ℝ)) ^
              (1 / ((0 : ℕ) + 1 : ℝ)) ≤
      ENNReal.ofReal (1 * ((1 : ℕ) : ℝ) ^ (0 : ℝ)) *
        ENNReal.ofReal ((((1 : ℕ) : ℝ) ^ 2) ^ (0 + 2)) *
          ∏ j : Fin (0 + 2),
            (∑ θ ∈ S j,
              weightedCubeAvg 4 c_Q (((1 : ℕ) : ℝ) ^ 2) 3 (f j θ) ^ (3 : ℝ)) ^
              (1 / ((0 : ℕ) + 1 : ℝ)) := fun S _ ↦ by
    have hsub_ctr : ∀ b : Fin 2 → Fin 1, subGridCenter c_Q 1 b = c_Q := fun b ↦ by
      ext i
      simp [subGridCenter_apply, Fin.eq_zero (b i)]
    simp only [Nat.cast_one, Nat.cast_zero, one_pow, zero_add, Real.rpow_zero, mul_one,
      ENNReal.ofReal_one, one_mul, hsub_ctr, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, nsmul_eq_mul]
    exact le_rfl
  refine ⟨hAQ_pos, hAQ_top, C, hC, ?_⟩
  simpa only [Nat.cast_one, Nat.cast_zero] using hstep 1 (by norm_num) Θ
    (fun _ ↦ by simp [Θ]) f c_Q hS_ex

end BallInflationStep

/-! ### Section 2: Global Multilinear Averages -/

section GlobalMultilin

/-- Global multilinear average over all side-`R` grid cubes `sepGridCtr R m` in `ℝ^{k+2}`:
`R^{k+2} * ∑'_m ∏_{j : Fin (k+2)} (∑_{θ ∈ Θ j} weightedCubeAvg E (sepGridCtr R m) R r (f j θ)^2)
  ^ (critExp k / (2 * (k + 2)))`. -/
noncomputable def globalMultilinAvg {k : ℕ} (R r : ℝ)
    (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (f : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
      𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) : ℝ≥0∞ :=
  ENNReal.ofReal (R ^ (k + 2)) *
    ∑' m : Fin (k + 2) → ℤ,
      ∏ j : Fin (k + 2),
        (∑ θ ∈ Θ j,
          weightedCubeAvg (ballDecayExp k) (sepGridCtr R m) R r (f j θ) ^ (2 : ℝ)) ^
          (critExp k / (2 * (k + 2 : ℝ)))

/-- Evaluation formula for `globalMultilinAvg R r Θ f` as the `R ^ (k + 2)`-scaled lattice sum over
`m : Fin (k + 2) → ℤ` of the `(k + 2)`-fold product of `ℓ²`-aggregated weighted cube averages. -/
@[grind =]
lemma globalMultilinAvg_apply {k : ℕ} (R r : ℝ)
    (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (f : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
      𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) :
    globalMultilinAvg R r Θ f =
      ENNReal.ofReal (R ^ (k + 2)) *
        ∑' m : Fin (k + 2) → ℤ,
          ∏ j : Fin (k + 2),
            (∑ θ ∈ Θ j,
              weightedCubeAvg (ballDecayExp k) (sepGridCtr R m) R r (f j θ) ^ (2 : ℝ)) ^
              (critExp k / (2 * (k + 2 : ℝ))) := by rfl

/-- Exact constant-`1` log-convexity of `globalMultilinAvg` at `midExp k` between `2` and
`critExp k`. -/
theorem globalMultilinAvg_logConvex {k : ℕ} {R : ℝ} (hR : 0 < R)
    (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (f : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
      𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) :
    globalMultilinAvg R (midExp k) Θ f ≤
      globalMultilinAvg R 2 Θ f ^ ((1 : ℝ) / 2) *
        globalMultilinAvg R (critExp k) Θ f ^ ((1 : ℝ) / 2) := by
  let E : ℝ := ballDecayExp k
  let β : ℝ := critExp k / (2 * (k + 2 : ℝ))
  have hβ : 0 < β := by have := critExp_pos k; positivity
  have hterm : ∀ m : Fin (k + 2) → ℤ,
      ∏ j : Fin (k + 2),
          (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R (midExp k) (f j θ) ^ (2 : ℝ)) ^ β ≤
        (∏ j : Fin (k + 2),
          (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R 2 (f j θ) ^ (2 : ℝ)) ^ β) ^
            ((1 : ℝ) / 2) *
        (∏ j : Fin (k + 2),
          (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R (critExp k) (f j θ) ^ (2 : ℝ)) ^ β) ^
            ((1 : ℝ) / 2) := fun m ↦ by
    rw [sepC2_finset_prod_rpow _ _ (by positivity), sepC2_finset_prod_rpow _ _ (by positivity),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    have hsum_le : ∑ θ ∈ Θ j,
          weightedCubeAvg E (sepGridCtr R m) R (midExp k) (f j θ) ^ (2 : ℝ) ≤
        (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R 2 (f j θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
        (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R (critExp k) (f j θ) ^ (2 : ℝ)) ^
          ((1 : ℝ) / 2) := by
      calc ∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R (midExp k) (f j θ) ^ (2 : ℝ)
          ≤ ∑ θ ∈ Θ j,
              weightedCubeAvg E (sepGridCtr R m) R 2 (f j θ) *
                weightedCubeAvg E (sepGridCtr R m) R (critExp k) (f j θ) := by
            refine Finset.sum_le_sum fun θ _ ↦ ?_
            have h1 := ENNReal.rpow_le_rpow
              (weightedCubeAvg_midExp_le E (sepGridCtr R m) hR (f j θ)
                (f j θ).continuous.measurable)
              (by positivity : (0 : ℝ) ≤ 2)
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at h1
            exact h1
        _ ≤ _ := PaperLib.Analysis.MeanInequalities.ennreal_finset_mul_le_l2 (Θ j) _ _
    calc (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R (midExp k) (f j θ) ^ (2 : ℝ)) ^ β
        ≤ ((∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R 2 (f j θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
            (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R (critExp k) (f j θ) ^ (2 : ℝ)) ^
              ((1 : ℝ) / 2)) ^ β := ENNReal.rpow_le_rpow hsum_le hβ.le
      _ = ((∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R 2 (f j θ) ^ (2 : ℝ)) ^ β) ^
              ((1 : ℝ) / 2) *
          ((∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R (critExp k) (f j θ) ^ (2 : ℝ)) ^ β) ^
              ((1 : ℝ) / 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hβ.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm β]
  let S₂ : ℝ≥0∞ := ∑' m : Fin (k + 2) → ℤ,
    ∏ j : Fin (k + 2),
      (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R 2 (f j θ) ^ (2 : ℝ)) ^ β
  let S_p : ℝ≥0∞ := ∑' m : Fin (k + 2) → ℤ,
    ∏ j : Fin (k + 2),
      (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R (critExp k) (f j θ) ^ (2 : ℝ)) ^ β
  have htsum : ∑' m : Fin (k + 2) → ℤ,
        ∏ j : Fin (k + 2),
          (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R (midExp k) (f j θ) ^ (2 : ℝ)) ^ β ≤
      S₂ ^ ((1 : ℝ) / 2) * S_p ^ ((1 : ℝ) / 2) := by
    refine (tsum_le_tsum hterm).trans ?_
    have hcs := ennreal_tsum_mul_le_l2
      (fun m ↦ (∏ j : Fin (k + 2),
        (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R 2 (f j θ) ^ (2 : ℝ)) ^ β) ^
          ((1 : ℝ) / 2))
      (fun m ↦ (∏ j : Fin (k + 2),
        (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R (critExp k) (f j θ) ^ (2 : ℝ)) ^ β) ^
          ((1 : ℝ) / 2))
    refine hcs.trans_eq ?_
    congr 2 <;> refine tsum_congr fun m ↦ by
      rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one]
  let V : ℝ≥0∞ := ENNReal.ofReal (R ^ (k + 2))
  have hV_split : V = V ^ ((1 : ℝ) / 2) * V ^ ((1 : ℝ) / 2) := by
    rw [← ENNReal.rpow_add_of_nonneg (y := (1 : ℝ) / 2) (z := (1 : ℝ) / 2)
      (by positivity) (by positivity), show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  calc globalMultilinAvg R (midExp k) Θ f
      ≤ V * (S₂ ^ ((1 : ℝ) / 2) * S_p ^ ((1 : ℝ) / 2)) := mul_le_mul_right htsum V
    _ = (V ^ ((1 : ℝ) / 2) * S₂ ^ ((1 : ℝ) / 2)) *
          (V ^ ((1 : ℝ) / 2) * S_p ^ ((1 : ℝ) / 2)) := by
        conv_lhs => rw [hV_split]
        ring
    _ = globalMultilinAvg R 2 Θ f ^ ((1 : ℝ) / 2) *
          globalMultilinAvg R (critExp k) Θ f ^ ((1 : ℝ) / 2) := by
        rw [globalMultilinAvg_apply, globalMultilinAvg_apply,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

/-- Exponent monotonicity of `globalMultilinAvg`: for `0 < r₁ ≤ r₂`, there exists `C(k, r₁, r₂) > 0`
independent of `R > 0`, `Θ`, and `f`. -/
theorem globalMultilinAvg_mono_exp (k : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R →
      ∀ (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))))
        (f : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
          𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
        globalMultilinAvg R r₁ Θ f ≤ ENNReal.ofReal C * globalMultilinAvg R r₂ Θ f := by
  obtain ⟨C₀, hC₀, hmono⟩ := weightedCubeAvg_mono_exp (n := k + 2)
    (by simpa using dim_lt_ballDecayExp k) hr₁ hle
  let p : ℝ := critExp k
  let β : ℝ := p / (2 * (k + 2 : ℝ))
  have hp_pos : 0 < p := critExp_pos k
  have hβ_pos : 0 < β := by positivity
  refine ⟨C₀ ^ p, Real.rpow_pos_of_pos hC₀ p, fun {R} hR Θ f ↦ ?_⟩
  have hterm : ∀ m : Fin (k + 2) → ℤ,
      ∏ j : Fin (k + 2),
          (∑ θ ∈ Θ j, weightedCubeAvg (ballDecayExp k) (sepGridCtr R m) R r₁ (f j θ) ^ (2 : ℝ)) ^
            β ≤
        ENNReal.ofReal (C₀ ^ p) *
          ∏ j : Fin (k + 2),
            (∑ θ ∈ Θ j, weightedCubeAvg (ballDecayExp k) (sepGridCtr R m) R r₂ (f j θ) ^ (2 : ℝ)) ^
              β := fun m ↦ by
    have hj : ∀ j : Fin (k + 2),
        (∑ θ ∈ Θ j, weightedCubeAvg (ballDecayExp k) (sepGridCtr R m) R r₁ (f j θ) ^ (2 : ℝ)) ^ β ≤
          ENNReal.ofReal (C₀ ^ (2 * β)) *
            (∑ θ ∈ Θ j, weightedCubeAvg (ballDecayExp k) (sepGridCtr R m) R r₂ (f j θ) ^ (2 : ℝ)) ^
              β := fun j ↦ by
      have hsum : ∑ θ ∈ Θ j,
            weightedCubeAvg (ballDecayExp k) (sepGridCtr R m) R r₁ (f j θ) ^ (2 : ℝ) ≤
          ENNReal.ofReal (C₀ ^ (2 : ℝ)) *
            ∑ θ ∈ Θ j,
              weightedCubeAvg (ballDecayExp k) (sepGridCtr R m) R r₂ (f j θ) ^ (2 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun θ _ ↦ ?_
        have h1 := ENNReal.rpow_le_rpow
          (hmono (sepGridCtr R m) hR (f j θ) (f j θ).continuous.measurable)
          (by positivity : (0 : ℝ) ≤ 2)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos hC₀] at h1
        exact h1
      calc (∑ θ ∈ Θ j, weightedCubeAvg (ballDecayExp k) (sepGridCtr R m) R r₁ (f j θ) ^ (2 : ℝ)) ^ β
          ≤ (ENNReal.ofReal (C₀ ^ (2 : ℝ)) *
              ∑ θ ∈ Θ j, weightedCubeAvg (ballDecayExp k) (sepGridCtr R m) R r₂ (f j θ) ^ (2 : ℝ)) ^
                β := ENNReal.rpow_le_rpow hsum hβ_pos.le
        _ = ENNReal.ofReal (C₀ ^ (2 * β)) *
              (∑ θ ∈ Θ j,
                weightedCubeAvg (ballDecayExp k) (sepGridCtr R m) R r₂ (f j θ) ^ (2 : ℝ)) ^ β := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hβ_pos.le,
              ← Real.rpow_mul hC₀.le]
    calc ∏ j : Fin (k + 2), _
        ≤ ∏ j : Fin (k + 2), (ENNReal.ofReal (C₀ ^ (2 * β)) * _) :=
          Finset.prod_le_prod fun j _ ↦ hj j
      _ = ENNReal.ofReal (C₀ ^ p) * ∏ j : Fin (k + 2), _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast (C₀ ^ (2 * β)),
            ← Real.rpow_mul hC₀.le,
            show 2 * β * ((k + 2 : ℕ) : ℝ) = p by dsimp [β]; push_cast; field_simp]
  calc globalMultilinAvg R r₁ Θ f
      ≤ ENNReal.ofReal (R ^ (k + 2)) *
          ∑' m : Fin (k + 2) → ℤ, ENNReal.ofReal (C₀ ^ p) * _ :=
        mul_le_mul_right (tsum_le_tsum hterm) _
    _ = ENNReal.ofReal (C₀ ^ p) * globalMultilinAvg R r₂ Θ f := by
        rw [ENNReal.tsum_mul_left, globalMultilinAvg_apply]; ring

/-- Global $L^p$ evaluation of `globalMultilinAvg R (critExp k) Θ f`: the factor `R^{k+2}` cancels
identically via `ennreal_tsum_fin_prod_le`, Minkowski (`ennreal_tsum_finset_sum_rpow_le`), and
`tsum_polyWeight_grid_le`. -/
theorem globalMultilinAvg_p_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R →
      ∀ (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))))
        (f : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
          𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
        globalMultilinAvg R (critExp k) Θ f ≤
          ENNReal.ofReal C *
            ∏ j : Fin (k + 2),
              (∑ θ ∈ Θ j,
                eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
                  (ENNReal.ofReal (critExp k)) volume ^ (2 : ℝ)) ^
                (critExp k / (2 * (k + 2 : ℝ))) := by
  let E : ℝ := ballDecayExp k
  let p : ℝ := critExp k
  let β : ℝ := p / (2 * (k + 2 : ℝ))
  have hp_gt2 : 2 < p := critExp_gt_two k
  have hp_pos : 0 < p := critExp_pos k
  have hβ_pos : 0 < β := by positivity
  obtain ⟨C_grid, hC_grid, hgrid⟩ := tsum_polyWeight_grid_le (n := k + 2)
    (by simpa using dim_lt_ballDecayExp k)
  refine ⟨C_grid, hC_grid, fun {R} hR Θ f ↦ ?_⟩
  let c₀ : EuclideanSpace ℝ (Fin (k + 2)) := WithLp.toLp 2 fun _ ↦ R / 2
  have hcenter_eq : ∀ m : Fin (k + 2) → ℤ, sepGridCtr R m = c₀ + R • sepIV m := fun m ↦ by
    ext i; simp only [sepGridCtr_apply, c₀, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, sepIV_apply]; ring
  have htsum_avg : ∀ j (θ : EuclideanSpace ℝ (Fin (k + 1))),
      ∑' m : Fin (k + 2) → ℤ, weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ p ≤
        ENNReal.ofReal (C_grid * R ^ (-((k + 2 : ℕ) : ℝ))) *
          eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
            (ENNReal.ofReal p) volume ^ p := fun j θ ↦ by
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
    have hnorm_p : ∫⁻ x, ‖f j θ x‖ₑ ^ p =
        eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ) (ENNReal.ofReal p) volume ^ p := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
        (f j θ).continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hmt : ∀ m : Fin (k + 2) → ℤ, AEMeasurable (fun x ↦
        ‖f j θ x‖ₑ ^ p * ENNReal.ofReal (sepPolyWt E (sepGridCtr R m) R x)) volume := fun m ↦
      (((f j θ).continuous.eNorm.measurable.pow_const p).mul
        (measurable_ofReal_polyWeight hR (sepGridCtr R m))).aemeasurable
    calc ∑' m : Fin (k + 2) → ℤ, weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ p
        = ENNReal.ofReal (R ^ (-((k + 2 : ℕ) : ℝ))) *
            ∑' m : Fin (k + 2) → ℤ,
              ∫⁻ x, ‖f j θ x‖ₑ ^ p * ENNReal.ofReal (sepPolyWt E (sepGridCtr R m) R x) := by
          simp_rw [weightedCubeAvg_rpow E _ R hp_pos]
          rw [ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal (R ^ (-((k + 2 : ℕ) : ℝ))) *
            ∫⁻ x, ‖f j θ x‖ₑ ^ p *
              ∑' m : Fin (k + 2) → ℤ, ENNReal.ofReal (sepPolyWt E (sepGridCtr R m) R x) := by
          congr 1
          rw [← lintegral_tsum hmt]
          exact lintegral_congr fun x ↦ ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (R ^ (-((k + 2 : ℕ) : ℝ))) *
            ∫⁻ x, ‖f j θ x‖ₑ ^ p * ENNReal.ofReal C_grid := by
          refine mul_le_mul_right (lintegral_mono fun x ↦ mul_le_mul_right ?_ _) _
          simpa only [hcenter_eq] using hgrid c₀ x hR
      _ = ENNReal.ofReal (C_grid * R ^ (-((k + 2 : ℕ) : ℝ))) *
            eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
              (ENNReal.ofReal p) volume ^ p := by
          rw [← hnorm_p, ENNReal.ofReal_mul hC_grid.le, mul_comm (ENNReal.ofReal C_grid), mul_assoc]
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun x ↦ mul_comm _ _
  have hmink_j : ∀ j : Fin (k + 2),
      (∑' m : Fin (k + 2) → ℤ,
          ((∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ (2 : ℝ)) ^ β) ^
            ((k + 2 : ℕ) : ℝ)) ^ (1 / ((k + 2 : ℕ) : ℝ)) ≤
        ENNReal.ofReal (C_grid * R ^ (-((k + 2 : ℕ) : ℝ))) ^ (1 / ((k + 2 : ℕ) : ℝ)) *
          (∑ θ ∈ Θ j,
            eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ β := fun j ↦ by
    have hpow_eq : ∀ m : Fin (k + 2) → ℤ,
        ((∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ (2 : ℝ)) ^ β) ^
            ((k + 2 : ℕ) : ℝ) =
          (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ (2 : ℝ)) ^ (p / 2) :=
      fun m ↦ by
        rw [← ENNReal.rpow_mul]; congr 1; dsimp [β]; push_cast; field_simp
    have hMink := ennreal_tsum_finset_sum_rpow_le (Θ j)
      (fun θ m ↦ weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ (2 : ℝ))
      (by linarith : 1 ≤ p / 2)
    have h1 := ENNReal.rpow_le_rpow hMink hβ_pos.le
    rw [← ENNReal.rpow_mul,
      show (1 / (p / 2)) * β = 1 / ((k + 2 : ℕ) : ℝ) by
        dsimp [β]; push_cast; field_simp [hp_pos.ne']] at h1
    simp_rw [hpow_eq]
    refine h1.trans ?_
    have hsum_θ : ∑ θ ∈ Θ j,
          (∑' m : Fin (k + 2) → ℤ,
            (weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ (2 : ℝ)) ^ (p / 2)) ^
              (1 / (p / 2)) ≤
        ENNReal.ofReal (C_grid * R ^ (-((k + 2 : ℕ) : ℝ))) ^ (2 / p) *
          ∑ θ ∈ Θ j,
            eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun θ _ ↦ ?_
      have heq_m : ∀ m, (weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ (2 : ℝ)) ^ (p / 2) =
          weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ p := fun m ↦ by
        rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
      simp_rw [heq_m, show (1 : ℝ) / (p / 2) = 2 / p by field_simp [hp_pos.ne']]
      calc (∑' m : Fin (k + 2) → ℤ, weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ p) ^ (2 / p)
          ≤ (ENNReal.ofReal (C_grid * R ^ (-((k + 2 : ℕ) : ℝ))) *
              eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
                (ENNReal.ofReal p) volume ^ p) ^ (2 / p) :=
            ENNReal.rpow_le_rpow (htsum_avg j θ) (by positivity)
        _ = ENNReal.ofReal (C_grid * R ^ (-((k + 2 : ℕ) : ℝ))) ^ (2 / p) *
              eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              show p * (2 / p) = 2 by field_simp [hp_pos.ne']]
    calc (∑ θ ∈ Θ j,
            (∑' m : Fin (k + 2) → ℤ,
              (weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ (2 : ℝ)) ^ (p / 2)) ^
                (1 / (p / 2))) ^ β
        ≤ (ENNReal.ofReal (C_grid * R ^ (-((k + 2 : ℕ) : ℝ))) ^ (2 / p) *
            ∑ θ ∈ Θ j, eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ β :=
          ENNReal.rpow_le_rpow hsum_θ hβ_pos.le
      _ = ENNReal.ofReal (C_grid * R ^ (-((k + 2 : ℕ) : ℝ))) ^ (1 / ((k + 2 : ℕ) : ℝ)) *
            (∑ θ ∈ Θ j, eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ β := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le, ← ENNReal.rpow_mul,
            show (2 / p) * β = 1 / ((k + 2 : ℕ) : ℝ) by
              dsimp [β]; push_cast; field_simp [hp_pos.ne']]
  have hvol_cancel : ENNReal.ofReal (R ^ (k + 2)) *
      ENNReal.ofReal (C_grid * R ^ (-((k + 2 : ℕ) : ℝ))) = ENNReal.ofReal C_grid := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_natCast R (k + 2)]
    calc R ^ ((k + 2 : ℕ) : ℝ) * (C_grid * R ^ (-((k + 2 : ℕ) : ℝ)))
        = C_grid * (R ^ ((k + 2 : ℕ) : ℝ) * R ^ (-((k + 2 : ℕ) : ℝ))) := by ring
      _ = C_grid := by rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, mul_one]
  calc globalMultilinAvg R p Θ f
      = ENNReal.ofReal (R ^ (k + 2)) *
          ∑' m : Fin (k + 2) → ℤ,
            ∏ j : Fin (k + 2),
              (∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ (2 : ℝ)) ^ β := rfl
    _ ≤ ENNReal.ofReal (R ^ (k + 2)) *
          ∏ j : Fin (k + 2),
            (∑' m : Fin (k + 2) → ℤ,
              ((∑ θ ∈ Θ j, weightedCubeAvg E (sepGridCtr R m) R p (f j θ) ^ (2 : ℝ)) ^ β) ^
                ((k + 2 : ℕ) : ℝ)) ^ (1 / ((k + 2 : ℕ) : ℝ)) :=
        mul_le_mul_right (ennreal_tsum_fin_prod_le (Nat.succ_pos _) _) _
    _ ≤ ENNReal.ofReal (R ^ (k + 2)) *
          ∏ j : Fin (k + 2),
            (ENNReal.ofReal (C_grid * R ^ (-((k + 2 : ℕ) : ℝ))) ^ (1 / ((k + 2 : ℕ) : ℝ)) *
              (∑ θ ∈ Θ j, eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ β) :=
        mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ hmink_j j) _
    _ = ENNReal.ofReal (R ^ (k + 2)) *
          ENNReal.ofReal (C_grid * R ^ (-((k + 2 : ℕ) : ℝ))) *
          ∏ j : Fin (k + 2),
            (∑ θ ∈ Θ j, eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ β := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul,
          one_div_mul_cancel (by positivity : ((k + 2 : ℕ) : ℝ) ≠ 0), ENNReal.rpow_one, mul_assoc]
    _ = ENNReal.ofReal C_grid *
          ∏ j : Fin (k + 2),
            (∑ θ ∈ Θ j, eLpNorm (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ β := by rw [hvol_cancel]

/-- Global one-step ball inflation: summing `ballInflation_step` over all coarse grid cubes
`M : Fin (k + 2) → ℤ` via `subGridEquiv`. -/
theorem globalMultilinAvg_inflate (k : ℕ) {ε M c_eta A ν : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hc : 0 < c_eta) (hA : 1 ≤ A) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 0 < N →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin k → ℝ), IsSignTuple σ →
            ∀ (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1)))),
              (∀ j, IsPartialCubeTiling (k + 1) (N : ℝ)⁻¹ (Θ j)) →
              (∀ θ : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)),
                (∀ j, θ j ∈ Θ j) →
                ν ≤ |(Matrix.of fun i j ↦ modelUnitNormal η σ (θ j) i).det|) →
              ∀ (f : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
                𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
                (∀ j, ∀ θ ∈ Θ j,
                  tsupport (𝓕 (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                    hypersurfaceVerticalNbhd (modelPhase η σ) ((N : ℝ)⁻¹ ^ 2)
                      (hypersurfaceCube θ (A * (N : ℝ)⁻¹))) →
                globalMultilinAvg (N : ℝ) (midExp k) Θ f ≤
                  ENNReal.ofReal (C * (N : ℝ) ^ ε) *
                    globalMultilinAvg ((N : ℝ) ^ 2) (midExp k) Θ f := by
  obtain ⟨C, hC, hstep⟩ := ballInflation_step k hε hM hc hA hν
  refine ⟨C, hC, fun N hN η hη σ hσ Θ hΘ hdet f hsupp ↦ ?_⟩
  let E : ℝ := ballDecayExp k
  let β : ℝ := critExp k / (2 * (k + 2 : ℝ))
  calc globalMultilinAvg (N : ℝ) (midExp k) Θ f
      = ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
          ∑' p : (Fin (k + 2) → ℤ) × (Fin (k + 2) → Fin N),
            ∏ j : Fin (k + 2),
              (∑ θ ∈ Θ j,
                weightedCubeAvg E (sepGridCtr (N : ℝ) (subGridEquiv (k + 2) N hN p)) (N : ℝ)
                  (midExp k) (f j θ) ^ (2 : ℝ)) ^ β := by
        rw [globalMultilinAvg_apply]
        congr 1
        exact (Equiv.tsum_eq (subGridEquiv (k + 2) N hN) _).symm
    _ = ∑' M : Fin (k + 2) → ℤ,
          ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
            ∑ b : Fin (k + 2) → Fin N,
              ∏ j : Fin (k + 2),
                (∑ θ ∈ Θ j,
                  weightedCubeAvg E (subGridCenter (sepGridCtr ((N : ℝ) ^ 2) M) N b) (N : ℝ)
                    (midExp k) (f j θ) ^ (2 : ℝ)) ^ β := by
        rw [tsum_prod', ← ENNReal.tsum_mul_left]
        refine tsum_congr fun M ↦ ?_
        rw [tsum_fintype]
        congr 1
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [gridCenter_subGridEquiv]
    _ ≤ ∑' M : Fin (k + 2) → ℤ,
          ENNReal.ofReal (C * (N : ℝ) ^ ε) *
            ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
              ∏ j : Fin (k + 2),
                (∑ θ ∈ Θ j,
                  weightedCubeAvg E (sepGridCtr ((N : ℝ) ^ 2) M) ((N : ℝ) ^ 2)
                    (midExp k) (f j θ) ^ (2 : ℝ)) ^ β :=
        tsum_le_tsum fun M ↦ hstep N hN η hη σ hσ Θ hΘ hdet f hsupp (sepGridCtr ((N : ℝ) ^ 2) M)
    _ = ENNReal.ofReal (C * (N : ℝ) ^ ε) * globalMultilinAvg ((N : ℝ) ^ 2) (midExp k) Θ f := by
        rw [ENNReal.tsum_mul_left, globalMultilinAvg_apply, mul_assoc]

end GlobalMultilin

end PaperLib.MeasureTheory
