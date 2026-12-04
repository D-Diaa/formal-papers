/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.BandlimitedPoisson
public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.WhitneyProjection

import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Grand-Maximal Weighted Moment Bounds on Whitney Cubes

Provides the three core quantitative lemmas needed for the discrete Calderón–Zygmund
atomic decomposition in `PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.WhitneyAtomic`:
1. `PaperLib.exists_whitney_weighted_moment_bound`: uniform bound on smooth-weighted polynomial
   moments on a Whitney cube `Q ∈ whitneyCubes d Ω` controlled by the discrete grand maximal
   function outside `Ω`.
2. `PaperLib.norm_moment_le_of_pointwise_bound`: direct moment bound from a pointwise `ℓ^∞`
   bound on `supportCube d Q`.
3. `PaperLib.tsum_dyadic_level_le`: dyadic geometric-series bound for level-set distribution
   sums.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Metric Set Finset

namespace PaperLib

/-! ### 1. Unified Grand-Maximal Test-Function Moment Bound -/

section TestMomentBound

/-- Smooth multivariate monomial `y ↦ ∏ l, (y l)^{β l}` on `ℝ^n`. -/
private noncomputable def monomialBase {n : ℕ} (β : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ l : Fin n, (y.ofLp l) ^ β l

private lemma contDiff_monomialBase {n : ℕ} (β : Fin n → ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (monomialBase β) :=
  contDiff_prod fun l _ ↦
    ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).pow (β l)

/-- Uniform `C^N` derivative bound for `monomialBase β` (`|β| ≤ d`) on `closedBall 0 (√n + 1)`. -/
private lemma exists_norm_iteratedFDeriv_monomialBase_le (n d N : ℕ) :
    ∃ M > (0 : ℝ), ∀ β ∈ polyIndexSet n d, ∀ m ≤ N,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ) + 1),
        ‖iteratedFDeriv ℝ m (monomialBase β) y‖ ≤ M := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (√(n : ℝ) + 1)
  have hK_cpt : IsCompact K := isCompact_closedBall 0 _
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hbd : ∀ (β : Fin n → ℕ) (m : ℕ), ∃ C > (0 : ℝ),
      ∀ y ∈ K, ‖iteratedFDeriv ℝ m (monomialBase β) y‖ ≤ C := fun β m ↦ by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖iteratedFDeriv ℝ m (monomialBase β) y‖) :=
      ((contDiff_monomialBase β).continuous_iteratedFDeriv (m := m)
        (by exact_mod_cast le_top)).norm
    obtain ⟨y₀, _, hy₀⟩ := hK_cpt.exists_isMaxOn hK_ne hcont.continuousOn
    refine ⟨‖iteratedFDeriv ℝ m (monomialBase β) y₀‖ + 1, by positivity, fun y hy ↦ ?_⟩
    have hle : ‖iteratedFDeriv ℝ m (monomialBase β) y‖ ≤
        ‖iteratedFDeriv ℝ m (monomialBase β) y₀‖ := hy₀ hy
    linarith
  choose Cbm hCbm_pos hCbm using hbd
  let M : ℝ :=
    (∑ β ∈ polyIndexSet n d, ∑ m ∈ Finset.range (N + 1), Cbm β m) + 1
  have hM_pos : 0 < M := by
    have hnn : (0 : ℝ) ≤ ∑ β ∈ polyIndexSet n d, ∑ m ∈ Finset.range (N + 1), Cbm β m :=
      Finset.sum_nonneg fun β _ ↦ Finset.sum_nonneg fun m _ ↦ (hCbm_pos β m).le
    linarith
  refine ⟨M, hM_pos, fun β hβ m hm y hy ↦ ?_⟩
  have h1 : Cbm β m ≤ ∑ k ∈ Finset.range (N + 1), Cbm β k :=
    Finset.single_le_sum (fun k _ ↦ (hCbm_pos β k).le) (Finset.mem_range.mpr (by omega))
  have h2 : ∑ k ∈ Finset.range (N + 1), Cbm β k ≤
      ∑ γ ∈ polyIndexSet n d, ∑ k ∈ Finset.range (N + 1), Cbm γ k :=
    Finset.single_le_sum
      (fun γ _ ↦ Finset.sum_nonneg fun k _ ↦ (hCbm_pos γ k).le) hβ
  linarith [hCbm β m y hy]

/-- Smooth rescaled monomial agreeing with `rescaledMonomial d Q β` on lattice sites. -/
private noncomputable def rescaledMonomialCont {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    (β : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  monomialBase β ((dyadicSide d Q.2 : ℝ)⁻¹ • (x - dyadicCenter d Q.1 Q.2))

private lemma rescaledMonomialCont_lattice {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    (β : Fin n → ℕ) (j : Fin n → ℤ) :
    rescaledMonomialCont d Q β (MeasureTheory.latticeToEuclid j) = rescaledMonomial d Q β j := by
  rw [rescaledMonomial_def]
  dsimp only [rescaledMonomialCont, monomialBase]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  simp [MeasureTheory.latticeToEuclid_apply, inv_mul_eq_div]

private lemma contDiff_rescaledMonomialCont {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    (β : Fin n → ℕ) : ContDiff ℝ (⊤ : ℕ∞) (rescaledMonomialCont d Q β) := by
  have haff : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (dyadicSide d Q.2 : ℝ)⁻¹ • (x - dyadicCenter d Q.1 Q.2)) :=
    (contDiff_const (c := (dyadicSide d Q.2 : ℝ)⁻¹)).smul (contDiff_id.sub contDiff_const)
  exact (contDiff_monomialBase β).comp haff

private lemma norm_iteratedFDeriv_rescaledMonomialCont_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (d : ℕ) (Q : (Fin n → ℤ) × ℕ) (β : Fin n → ℕ) (m : ℕ)
    (hM_bd : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ) + 1),
      ‖iteratedFDeriv ℝ m (monomialBase β) y‖ ≤ M)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ l : Fin n, |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| ≤ (dyadicSide d Q.2 : ℝ)) :
    ‖iteratedFDeriv ℝ m (rescaledMonomialCont d Q β) x‖ ≤
      M * (dyadicSide d Q.2 : ℝ) ^ (-(m : ℝ)) := by
  let L : ℝ := (dyadicSide d Q.2 : ℝ)
  have hL_pos : 0 < L := by
    dsimp only [L]
    exact_mod_cast (by linarith [dyadicSide_pos d Q.2] : 0 < dyadicSide d Q.2)
  let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    L⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  let sh : EuclideanSpace ℝ (Fin n) := -(L⁻¹ • dyadicCenter d Q.1 Q.2)
  have hrew : rescaledMonomialCont d Q β = (fun z ↦ monomialBase β (z + sh)) ∘ S := by
    funext w; simp [rescaledMonomialCont, S, sh, L, sub_eq_add_neg]
  have hcd_sh : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : EuclideanSpace ℝ (Fin n) ↦ monomialBase β (z + sh)) :=
    (contDiff_monomialBase β).comp (contDiff_id.add contDiff_const)
  rw [hrew, S.iteratedFDeriv_comp_right hcd_sh x (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right m sh (S x)]
  have hop := (iteratedFDeriv ℝ m (monomialBase β) (S x + sh)).norm_compContinuousLinearMap_le
    (fun _ : Fin m ↦ S)
  have hS_norm : ‖S‖ ≤ L⁻¹ := by
    dsimp only [S]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hL_pos.le)
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)))
  have hprod : ∏ _i : Fin m, ‖S‖ ≤ L ^ (-(m : ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      ‖S‖ ^ m ≤ (L⁻¹) ^ m := pow_le_pow_left₀ (norm_nonneg _) hS_norm m
      _ = L ^ (-(m : ℝ)) := by
          rw [inv_pow, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
  have hy_mem : S x + sh ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ) + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy_eq : S x + sh = L⁻¹ • (x - dyadicCenter d Q.1 Q.2) := by
      simp [S, sh, sub_eq_add_neg]
    rw [hy_eq]
    have hnorm_le : ‖L⁻¹ • (x - dyadicCenter d Q.1 Q.2)‖ ≤ √(n : ℝ) := by
      rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      calc
        ∑ l : Fin n, ‖(L⁻¹ • (x - dyadicCenter d Q.1 Q.2)).ofLp l‖ ^ 2
          ≤ ∑ _l : Fin n, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ by
            simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Real.norm_eq_abs,
              inv_mul_eq_div, abs_div, abs_of_pos hL_pos]
            have h1 : |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| / L ≤ 1 :=
              (div_le_one hL_pos).mpr (hx l)
            have h0 : 0 ≤ |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| / L := by positivity
            nlinarith
        _ = (n : ℝ) := by simp
    linarith
  exact hop.trans (mul_le_mul (hM_bd _ hy_mem) hprod
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM)

/-- Unified grand-maximal moment bound on `Q ∈ whitneyCubes d Ω`: if `g : ℝ^n → ℝ` is `C^∞` with
`‖D^m g(x)‖ ≤ B_g * L(Q)^{-m}` for `m ≤ N`, and `M_N^d f(u) ≤ M₀` for all `u ∉ Ω`, then every
rescaled moment `(#Q)⁻¹ ∑_{j ∈ supportCube d Q} f(j) η_Q(j) g(j) e_β^Q(j)` (`|β| ≤ d`) has norm
at most `C * B_g * M₀` for a constant `C` depending only on `n, d, N`. -/
public theorem exists_whitney_weighted_moment_bound (n d N : ℕ) (hn : 1 ≤ n) :
    ∃ C > (0 : ℝ), ∀ (Ω : Finset (Fin n → ℤ)) (Q : (Fin n → ℤ) × ℕ),
      Q ∈ whitneyCubes d Ω →
      ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) (Bg : ℝ), 0 ≤ Bg →
        ContDiff ℝ (⊤ : ℕ∞) g →
        (∀ m ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ m g x‖ ≤ Bg * (dyadicSide d Q.2 : ℝ) ^ (-(m : ℝ))) →
        ∀ (f : (Fin n → ℤ) → ℂ) (M₀ : ℝ), 0 ≤ M₀ →
          (∀ u : Fin n → ℤ, u ∉ Ω → discreteGrandMaximalENorm N f u ≤ ENNReal.ofReal M₀) →
          ∀ β ∈ polyIndexSet n d,
            ‖(((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ : ℂ) *
              ∑ j ∈ supportCube d Q,
                (f j * (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ) *
                  (g (MeasureTheory.latticeToEuclid j) : ℂ)) *
                  (rescaledMonomial d Q β j : ℂ)‖ ≤ C * Bg * M₀ := by
  obtain ⟨Cw, hCw_pos, hCw⟩ := exists_norm_iteratedFDeriv_whitneyWeight_le n N hn
  obtain ⟨Mmon, hMmon_pos, hMmon⟩ := exists_norm_iteratedFDeriv_monomialBase_le n d N
  let K_prod : ℝ := (2 : ℝ) ^ N * ((2 : ℝ) ^ N * Cw * Mmon)
  have hKp_pos : 0 < K_prod := by positivity
  let Rscale : ℝ := 13 * √(n : ℝ)
  have hRn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt this
  have hRs_ge1 : 1 ≤ Rscale := by dsimp only [Rscale]; linarith
  let A₀ : ℝ := Rscale ^ N * K_prod + 1
  have hA₀_pos : 0 < A₀ := by positivity
  let C : ℝ := Rscale ^ n * A₀ + 1
  refine ⟨C, by positivity, fun Ω Q hQ g Bg hBg hg_cd hg_bd f M₀ hM₀ hf_bd β hβ ↦ ?_⟩
  by_cases hBg0 : Bg = 0
  · have hg0 : ∀ x, g x = 0 := fun x ↦ by
      have h0 := hg_bd 0 (Nat.zero_le N) x
      rw [norm_iteratedFDeriv_zero, hBg0, zero_mul] at h0
      exact norm_le_zero_iff.mp h0
    simp [hg0, hBg0]
  have hBg_pos : 0 < Bg := lt_of_le_of_ne hBg (Ne.symm hBg0)
  let L : ℝ := (dyadicSide d Q.2 : ℝ)
  have hL_pos : 0 < L := by
    dsimp only [L]
    exact_mod_cast (by linarith [dyadicSide_pos d Q.2] : 0 < dyadicSide d Q.2)
  have hL_ge4 : 4 ≤ L := by dsimp only [L]; exact_mod_cast dyadicSide_pos d Q.2
  let w_mon : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    whitneyWeight d Ω Q x * rescaledMonomialCont d Q β x
  let Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ w_mon x * g x
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) (whitneyWeight d Ω Q) := contDiff_whitneyWeight d Ω Q
  have hmon_cd : ContDiff ℝ (⊤ : ℕ∞) (rescaledMonomialCont d Q β) :=
    contDiff_rescaledMonomialCont d Q β
  have hwm_cd : ContDiff ℝ (⊤ : ℕ∞) w_mon := hw_cd.mul hmon_cd
  have hΨ_cd : ContDiff ℝ (⊤ : ℕ∞) Ψ := hwm_cd.mul hg_cd
  have hΨ_deriv : ∀ m ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ m Ψ x‖ ≤ K_prod * Bg * L ^ (-(m : ℝ)) := fun m hm x ↦ by
    by_cases hx_in : ∀ l : Fin n, |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| ≤ L
    · have hwm_bd : ∀ j ≤ N,
          ‖iteratedFDeriv ℝ j w_mon x‖ ≤ ((2 : ℝ) ^ N * Cw * Mmon) * L ^ (-(j : ℝ)) :=
        fun j hj ↦ by
          have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := j)
            (hw_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤)))
            (hmon_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))) (x := x)
          calc
            ‖iteratedFDeriv ℝ j w_mon x‖
              ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                  ‖iteratedFDeriv ℝ i (whitneyWeight d Ω Q) x‖ *
                  ‖iteratedFDeriv ℝ (j - i) (rescaledMonomialCont d Q β) x‖ := hleib le_rfl
            _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                  (Cw * L ^ (-(i : ℝ))) * (Mmon * L ^ (-((j - i : ℕ) : ℝ))) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have h1 := hCw d Ω Q hQ i (hi_le.trans hj) x
                have h2 := norm_iteratedFDeriv_rescaledMonomialCont_le hMmon_pos.le d Q β (j - i)
                  (hMmon β hβ (j - i) (by omega)) hx_in
                have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                calc
                  (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (whitneyWeight d Ω Q) x‖ *
                      ‖iteratedFDeriv ℝ (j - i) (rescaledMonomialCont d Q β) x‖
                    = (j.choose i : ℝ) * (‖iteratedFDeriv ℝ i (whitneyWeight d Ω Q) x‖ *
                        ‖iteratedFDeriv ℝ (j - i) (rescaledMonomialCont d Q β) x‖) := by ring
                  _ ≤ (j.choose i : ℝ) * ((Cw * L ^ (-(i : ℝ))) *
                        (Mmon * L ^ (-((j - i : ℕ) : ℝ)))) :=
                      mul_le_mul_of_nonneg_left hmul (by positivity)
                  _ = (j.choose i : ℝ) * (Cw * L ^ (-(i : ℝ))) *
                        (Mmon * L ^ (-((j - i : ℕ) : ℝ))) := by ring
            _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (Cw * Mmon * L ^ (-(j : ℝ))) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have hpow : L ^ (-(i : ℝ)) * L ^ (-((j - i : ℕ) : ℝ)) = L ^ (-(j : ℝ)) := by
                  rw [← Real.rpow_add hL_pos]
                  congr 1
                  have hsub : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hi_le
                  linarith
                calc
                  (j.choose i : ℝ) * (Cw * L ^ (-(i : ℝ))) * (Mmon * L ^ (-((j - i : ℕ) : ℝ)))
                    = (j.choose i : ℝ) * (Cw * Mmon * (L ^ (-(i : ℝ)) *
                        L ^ (-((j - i : ℕ) : ℝ)))) := by ring
                  _ = (j.choose i : ℝ) * (Cw * Mmon * L ^ (-(j : ℝ))) := by rw [hpow]
            _ = (2 : ℝ) ^ j * (Cw * Mmon * L ^ (-(j : ℝ))) := by
                congr 1; exact_mod_cast Nat.sum_range_choose j
            _ ≤ (2 : ℝ) ^ N * (Cw * Mmon * L ^ (-(j : ℝ))) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact pow_le_pow_right₀ (by norm_num) hj
            _ = ((2 : ℝ) ^ N * Cw * Mmon) * L ^ (-(j : ℝ)) := by ring
      have hleib2 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := m)
        (hwm_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))
        (hg_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))) (x := x)
      calc
        ‖iteratedFDeriv ℝ m Ψ x‖
          ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i w_mon x‖ * ‖iteratedFDeriv ℝ (m - i) g x‖ := hleib2 le_rfl
        _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              (((2 : ℝ) ^ N * Cw * Mmon) * L ^ (-(i : ℝ))) *
              (Bg * L ^ (-((m - i : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 := hwm_bd i (hi_le.trans hm)
            have h2 := hg_bd (m - i) (by omega) x
            have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            calc
              (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i w_mon x‖ * ‖iteratedFDeriv ℝ (m - i) g x‖
                = (m.choose i : ℝ) * (‖iteratedFDeriv ℝ i w_mon x‖ *
                    ‖iteratedFDeriv ℝ (m - i) g x‖) := by ring
              _ ≤ (m.choose i : ℝ) * ((((2 : ℝ) ^ N * Cw * Mmon) * L ^ (-(i : ℝ))) *
                    (Bg * L ^ (-((m - i : ℕ) : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hmul (by positivity)
              _ = (m.choose i : ℝ) * (((2 : ℝ) ^ N * Cw * Mmon) * L ^ (-(i : ℝ))) *
                    (Bg * L ^ (-((m - i : ℕ) : ℝ))) := by ring
        _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) *
              (((2 : ℝ) ^ N * Cw * Mmon) * Bg * L ^ (-(m : ℝ))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hpow : L ^ (-(i : ℝ)) * L ^ (-((m - i : ℕ) : ℝ)) = L ^ (-(m : ℝ)) := by
              rw [← Real.rpow_add hL_pos]
              congr 1
              have hsub : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := Nat.cast_sub hi_le
              linarith
            calc
              (m.choose i : ℝ) * (((2 : ℝ) ^ N * Cw * Mmon) * L ^ (-(i : ℝ))) *
                  (Bg * L ^ (-((m - i : ℕ) : ℝ)))
                = (m.choose i : ℝ) * (((2 : ℝ) ^ N * Cw * Mmon) * Bg *
                    (L ^ (-(i : ℝ)) * L ^ (-((m - i : ℕ) : ℝ)))) := by ring
              _ = (m.choose i : ℝ) * (((2 : ℝ) ^ N * Cw * Mmon) * Bg * L ^ (-(m : ℝ))) := by
                  rw [hpow]
        _ = (2 : ℝ) ^ m * (((2 : ℝ) ^ N * Cw * Mmon) * Bg * L ^ (-(m : ℝ))) := by
            congr 1; exact_mod_cast Nat.sum_range_choose m
        _ ≤ (2 : ℝ) ^ N * (((2 : ℝ) ^ N * Cw * Mmon) * Bg * L ^ (-(m : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact pow_le_pow_right₀ (by norm_num) hm
        _ = K_prod * Bg * L ^ (-(m : ℝ)) := by dsimp only [K_prod]; ring
    · push Not at hx_in
      obtain ⟨l₀, hl₀⟩ := hx_in
      have hev : Ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) |
            (5 / 8 : ℝ) * L < |y.ofLp l₀ - (dyadicCenter d Q.1 Q.2).ofLp l₀|} :=
          isOpen_lt continuous_const
            ((((EuclideanSpace.proj l₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous).sub
              continuous_const).abs)
        filter_upwards [hopen.mem_nhds (by change (5 / 8 : ℝ) * L < _; linarith)] with y hy
        have hwy : whitneyWeight d Ω Q y = 0 :=
          whitneyWeight_eq_zero_of_ge d Ω Q (l := l₀)
            (by linarith [show (5 / 8 : ℝ) * L < _ from hy])
        simp [Ψ, w_mon, hwy]
      have hzero : iteratedFDeriv ℝ m Ψ x = 0 := by
        rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
        rcases m with _ | m
        · ext v; simp
        · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
      rw [hzero, norm_zero]; positivity
  obtain ⟨u, hu_not, hu_dist⟩ := exists_outside_near_whitneyCube hn d Ω hQ
  let t : ℝ := 12 * √(n : ℝ) * L + 1
  have ht_ge1 : 1 ≤ t := by dsimp only [t]; linarith [show 0 ≤ 12 * √(n : ℝ) * L by positivity]
  have ht_pos : 0 < t := by linarith
  have ht_le : t ≤ Rscale * L := by
    dsimp only [t, Rscale]
    have h1 : 1 ≤ √(n : ℝ) * L := by nlinarith
    linarith
  let A : ℝ := A₀ * Bg
  have hA_pos : 0 < A := mul_pos hA₀_pos hBg_pos
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    A⁻¹ * Ψ (MeasureTheory.latticeToEuclid u - t • z)
  have hφ_test : IsGrandMaxTestFunc n N φ := by
    rw [isGrandMaxTestFunc_iff]
    refine ⟨?_, ?_, ?_⟩
    · have haff : ContDiff ℝ (⊤ : ℕ∞)
          (fun z : EuclideanSpace ℝ (Fin n) ↦ MeasureTheory.latticeToEuclid u - t • z) :=
        contDiff_const.sub ((contDiff_const (c := t)).smul contDiff_id)
      exact (contDiff_const.mul (hΨ_cd.comp haff)).of_le (by exact_mod_cast le_top)
    · intro z hz
      by_contra hne
      have hw_ne : whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid u - t • z) ≠ 0 := by
        intro hw0; exact hne (by simp [φ, Ψ, w_mon, hw0])
      have hcoord : ∀ l : Fin n, t * |z.ofLp l| < 12 * L := fun l ↦ by
        have h1 := coord_lt_of_whitneyWeight_ne_zero d Ω Q hw_ne l
        have h2 := hu_dist l
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          MeasureTheory.latticeToEuclid_apply] at h1
        have h1a := abs_le.mp h1.le
        have h2a := abs_le.mp h2
        have htz : |t * z.ofLp l| ≤ 11 * L + (5 / 8 : ℝ) * L := by
          rw [abs_le]; constructor <;> linarith
        rw [abs_mul, abs_of_pos ht_pos] at htz
        linarith
      have hnorm_tz : t * ‖z‖ < t := by
        have hsq : (t * ‖z‖) ^ 2 < (12 * √(n : ℝ) * L) ^ 2 := by
          have h1 : (t * ‖z‖) ^ 2 = ∑ l : Fin n, (t * |z.ofLp l|) ^ 2 := by
            rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by
              rw [Real.norm_eq_abs, mul_pow]
          rw [h1]
          have h2 : (12 * √(n : ℝ) * L) ^ 2 = ∑ _l : Fin n, (12 * L) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hsqn : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
            calc
              (12 * √(n : ℝ) * L) ^ 2 = √(n : ℝ) ^ 2 * (12 * L) ^ 2 := by ring
              _ = (n : ℝ) * (12 * L) ^ 2 := by rw [hsqn]
          rw [h2]
          refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
            ⟨⟨0, by omega⟩⟩) fun l _ ↦ ?_
          exact pow_lt_pow_left₀ (hcoord l) (by positivity) (by norm_num)
        have hlt1 : t * ‖z‖ < 12 * √(n : ℝ) * L := by
          nlinarith [norm_nonneg z, show 0 ≤ 12 * √(n : ℝ) * L by positivity]
        dsimp only [t]; linarith
      have hz_lt : ‖z‖ < 1 := by nlinarith
      linarith
    · intro m hm z
      let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (-t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
      let sh : EuclideanSpace ℝ (Fin n) := MeasureTheory.latticeToEuclid u
      have hrew : φ = fun w ↦ A⁻¹ * ((fun y ↦ Ψ (y + sh)) ∘ T) w := by
        funext w
        simp [φ, T, sh, sub_eq_add_neg, neg_smul, add_comm]
      have hcd_sh : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ Ψ (y + sh)) :=
        hΨ_cd.comp (contDiff_id.add contDiff_const)
      have hcd_comp : ContDiff ℝ (⊤ : ℕ∞) ((fun y : EuclideanSpace ℝ (Fin n) ↦ Ψ (y + sh)) ∘ T) :=
        hcd_sh.comp T.contDiff
      have hsmul_eq : (fun w ↦ A⁻¹ * ((fun y ↦ Ψ (y + sh)) ∘ T) w) =
          A⁻¹ • ((fun y : EuclideanSpace ℝ (Fin n) ↦ Ψ (y + sh)) ∘ T) := rfl
      rw [hrew, hsmul_eq,
        iteratedFDeriv_const_smul_apply (hcd_comp.contDiffAt.of_le (by exact_mod_cast le_top)),
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA_pos),
        T.iteratedFDeriv_comp_right hcd_sh z (by exact_mod_cast le_top),
        iteratedFDeriv_comp_add_right m sh (T z)]
      have hop := (iteratedFDeriv ℝ m Ψ (T z + sh)).norm_compContinuousLinearMap_le
        (fun _ : Fin m ↦ T)
      have hT_norm : ‖T‖ ≤ t := by
        dsimp only [T]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
        exact mul_le_of_le_one_right ht_pos.le
          (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)))
      have hprod : ∏ _i : Fin m, ‖T‖ ≤ t ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (norm_nonneg _) hT_norm m
      have htm : t ^ m * L ^ (-(m : ℝ)) ≤ Rscale ^ N := by
        calc
          t ^ m * L ^ (-(m : ℝ))
            ≤ (Rscale * L) ^ m * L ^ (-(m : ℝ)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht_pos.le ht_le m) (by positivity)
          _ = Rscale ^ m * (L ^ (m : ℝ) * L ^ (-(m : ℝ))) := by
              rw [mul_pow, Real.rpow_natCast]; ring
          _ = Rscale ^ m := by
              rw [← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero, mul_one]
          _ ≤ Rscale ^ N := pow_le_pow_right₀ hRs_ge1 hm
      have hnum : ‖iteratedFDeriv ℝ m Ψ (T z + sh)‖ * ∏ _i : Fin m, ‖T‖ ≤ A := by
        calc
          ‖iteratedFDeriv ℝ m Ψ (T z + sh)‖ * ∏ _i : Fin m, ‖T‖
            ≤ (K_prod * Bg * L ^ (-(m : ℝ))) * t ^ m :=
              mul_le_mul (hΨ_deriv m hm _) hprod
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
          _ = K_prod * Bg * (t ^ m * L ^ (-(m : ℝ))) := by ring
          _ ≤ K_prod * Bg * Rscale ^ N :=
              mul_le_mul_of_nonneg_left htm (by positivity)
          _ ≤ A := by dsimp only [A, A₀]; nlinarith
      calc
        A⁻¹ * ‖(iteratedFDeriv ℝ m Ψ (T z + sh)).compContinuousLinearMap fun _ ↦ T‖
          ≤ A⁻¹ * (‖iteratedFDeriv ℝ m Ψ (T z + sh)‖ * ∏ _i : Fin m, ‖T‖) :=
            mul_le_mul_of_nonneg_left hop (inv_nonneg.mpr hA_pos.le)
        _ ≤ A⁻¹ * A := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hA_pos.le)
        _ = 1 := inv_mul_cancel₀ hA_pos.ne'
  have hconv := (testConv_le_discreteGrandMaximalENorm N f u hφ_test ht_ge1).trans (hf_bd u hu_not)
  have hterm : ∀ j : Fin n → ℤ,
      ((t ^ (-(n : ℝ)) * φ (t⁻¹ • MeasureTheory.latticeToEuclid (u - j)) : ℝ) : ℂ) * f j =
        ((t ^ (-(n : ℝ)) * A⁻¹ : ℝ) : ℂ) *
          ((f j * (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ) *
            (g (MeasureTheory.latticeToEuclid j) : ℂ)) * (rescaledMonomial d Q β j : ℂ)) :=
    fun j ↦ by
      have harg : MeasureTheory.latticeToEuclid u -
          t • (t⁻¹ • MeasureTheory.latticeToEuclid (u - j)) = MeasureTheory.latticeToEuclid j := by
        rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
        ext l
        simp [MeasureTheory.latticeToEuclid_apply]
      dsimp only [φ]
      rw [harg]
      dsimp only [Ψ, w_mon]
      rw [rescaledMonomialCont_lattice]
      push_cast; ring
  have htsum_eq : (∑' j : Fin n → ℤ,
      ((t ^ (-(n : ℝ)) * φ (t⁻¹ • MeasureTheory.latticeToEuclid (u - j)) : ℝ) : ℂ) * f j) =
      ((t ^ (-(n : ℝ)) * A⁻¹ : ℝ) : ℂ) *
        ∑ j ∈ supportCube d Q,
          (f j * (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ) *
            (g (MeasureTheory.latticeToEuclid j) : ℂ)) * (rescaledMonomial d Q β j : ℂ) := by
    simp_rw [hterm]
    rw [tsum_eq_sum (s := supportCube d Q) fun j hj ↦ ?_, Finset.mul_sum]
    have hw0 : whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) = 0 := by
      by_contra hne
      exact hj (mem_supportCube_of_whitneyWeight_ne_zero d Ω Q hne)
    simp [hw0]
  rw [htsum_eq] at hconv
  have hnorm_le : ‖((t ^ (-(n : ℝ)) * A⁻¹ : ℝ) : ℂ) *
      ∑ j ∈ supportCube d Q,
        (f j * (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ) *
          (g (MeasureTheory.latticeToEuclid j) : ℂ)) * (rescaledMonomial d Q β j : ℂ)‖ ≤ M₀ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hM₀, ofReal_norm]
    exact hconv
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hnorm_le
  have hsum_le : ‖∑ j ∈ supportCube d Q,
        (f j * (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ) *
          (g (MeasureTheory.latticeToEuclid j) : ℂ)) * (rescaledMonomial d Q β j : ℂ)‖ ≤
      t ^ n * A * M₀ := by
    have hinv : (t ^ (-(n : ℝ)) * A⁻¹)⁻¹ = t ^ n * A := by
      rw [mul_inv, inv_inv, Real.rpow_neg ht_pos.le, Real.rpow_natCast, inv_inv]
    have hmul := mul_le_mul_of_nonneg_left hnorm_le (show 0 ≤ t ^ n * A by positivity)
    rw [← mul_assoc, ← hinv, inv_mul_cancel₀ (by positivity), one_mul, hinv] at hmul
    exact hmul
  have hcard_eq : ((dyadicCube d Q.1 Q.2).card : ℝ) = L ^ n := by
    rw [card_dyadicCube]; simp [L]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    hcard_eq]
  have hratio : (L ^ n)⁻¹ * (t ^ n * A * M₀) ≤ Rscale ^ n * A₀ * Bg * M₀ := by
    have htn : (L ^ n)⁻¹ * t ^ n ≤ Rscale ^ n := by
      rw [← div_eq_inv_mul, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hL_pos).mpr ht_le) n
    calc
      (L ^ n)⁻¹ * (t ^ n * A * M₀)
        = ((L ^ n)⁻¹ * t ^ n) * (A * M₀) := by ring
      _ ≤ Rscale ^ n * (A * M₀) :=
          mul_le_mul_of_nonneg_right htn (by positivity)
      _ = Rscale ^ n * A₀ * Bg * M₀ := by dsimp only [A]; ring
  calc
    (L ^ n)⁻¹ * ‖∑ j ∈ supportCube d Q,
        (f j * (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ) *
          (g (MeasureTheory.latticeToEuclid j) : ℂ)) * (rescaledMonomial d Q β j : ℂ)‖
      ≤ (L ^ n)⁻¹ * (t ^ n * A * M₀) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ Rscale ^ n * A₀ * Bg * M₀ := hratio
    _ ≤ C * Bg * M₀ := by dsimp only [C]; nlinarith

end TestMomentBound

/-! ### 2. Direct Pointwise Moment Bound & Dyadic Level-Sum Inequality -/

section AuxBounds

/-- Direct moment bound when the summand `h` is pointwise bounded by `M` on `supportCube d Q`. -/
public theorem norm_moment_le_of_pointwise_bound {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    {h : (Fin n → ℤ) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ j ∈ supportCube d Q, ‖h j‖ ≤ M)
    {β : Fin n → ℕ} (hβ : β ∈ polyIndexSet n d) :
    ‖(((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ : ℂ) *
      ∑ j ∈ supportCube d Q, h j * (rescaledMonomial d Q β j : ℂ)‖ ≤
      (3 : ℝ) ^ n * (2 : ℝ) ^ d * M := by
  have hL_pos : (0 : ℝ) < (dyadicSide d Q.2 : ℝ) := by
    exact_mod_cast (by linarith [dyadicSide_pos d Q.2] : 0 < dyadicSide d Q.2)
  have hres_bd : ∀ j ∈ supportCube d Q, |rescaledMonomial d Q β j| ≤ (2 : ℝ) ^ d := fun j hj ↦ by
    rw [rescaledMonomial_def, Finset.abs_prod]
    have hcoord : ∀ l : Fin n,
        |((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) / (dyadicSide d Q.2 : ℝ)| ≤ 2 :=
      fun l ↦ by
        have hjl := MeasureTheory.mem_discreteSymmCube_iff_abs.mp (supportCube_def d Q ▸ hj) l
        have hhalf : ((dyadicSide d Q.2 / 2 : ℕ) : ℝ) = (dyadicSide d Q.2 : ℝ) / 2 := by
          have : (2 : ℝ) * ((dyadicSide d Q.2 / 2 : ℕ) : ℝ) = (dyadicSide d Q.2 : ℝ) := by
            exact_mod_cast dyadicSide_even d Q.2
          linarith
        have habs_r : |(j l : ℝ) - (supportCenter d Q l : ℝ)| ≤ (dyadicSide d Q.2 : ℝ) := by
          exact_mod_cast hjl
        rw [dyadicCenter_apply, abs_div, abs_of_pos hL_pos]
        refine (div_le_iff₀ hL_pos).mpr ?_
        simp only [supportCenter_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, hhalf]
          at habs_r
        linarith
    calc
      ∏ l : Fin n, |(((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) /
          (dyadicSide d Q.2 : ℝ)) ^ β l|
        = ∏ l : Fin n, |((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) /
            (dyadicSide d Q.2 : ℝ)| ^ β l := Finset.prod_congr rfl fun l _ ↦ abs_pow _ _
      _ ≤ ∏ l : Fin n, (2 : ℝ) ^ β l := by
          refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hcoord a) _) ih
            (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (2 : ℝ) ^ (∑ l : Fin n, β l) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (mem_polyIndexSet_iff.mp hβ)
  have hcard_ratio : ((supportCube d Q).card : ℝ) ≤
      (3 : ℝ) ^ n * ((dyadicCube d Q.1 Q.2).card : ℝ) := by
    rw [supportCube_def, MeasureTheory.card_discreteSymmCube, card_dyadicCube]
    push_cast
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have h4 : (4 : ℝ) ≤ (dyadicSide d Q.2 : ℝ) := by exact_mod_cast dyadicSide_pos d Q.2
    linarith
  have hcard_pos : (0 : ℝ) < ((dyadicCube d Q.1 Q.2).card : ℝ) := by
    rw [card_dyadicCube]; push_cast; positivity
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ *
        ‖∑ j ∈ supportCube d Q, h j * (rescaledMonomial d Q β j : ℂ)‖
      ≤ ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ *
          ∑ j ∈ supportCube d Q, ‖h j * (rescaledMonomial d Q β j : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ *
          ∑ _j ∈ supportCube d Q, (M * (2 : ℝ) ^ d) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hh j hj) (hres_bd j hj) (abs_nonneg _) hM
    _ = ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ * ((supportCube d Q).card : ℝ) *
          (M * (2 : ℝ) ^ d) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ *
          ((3 : ℝ) ^ n * ((dyadicCube d Q.1 Q.2).card : ℝ)) * (M * (2 : ℝ) ^ d) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard_ratio (by positivity)) (by positivity)
    _ = (3 : ℝ) ^ n * (2 : ℝ) ^ d * M := by
        field_simp [hcard_pos.ne']

/-- Auxiliary geometric-series bound for dyadic level sums: for any `y : ℝ≥0∞`, `p > 0`, and
`K_max : ℤ`, `∑' m : ℕ, (if 2^(K_max - 1 - m) < y then (2^(K_max - 1 - m))^p else 0) ≤
(1 - 2^(-p))⁻¹ * y^p`. -/
public theorem tsum_dyadic_level_le {p : ℝ} (hp₀ : 0 < p) (K_max : ℤ) (y : ℝ≥0∞) :
    (∑' m : ℕ, if ENNReal.ofReal ((2 : ℝ) ^ (K_max - 1 - (m : ℤ))) < y then
        ENNReal.ofReal ((2 : ℝ) ^ (K_max - 1 - (m : ℤ))) ^ p else 0) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * y ^ p := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  by_cases hy_top : y = ⊤
  · subst hy_top
    rw [ENNReal.top_rpow_of_pos hp₀]
    have hpos : (0 : ℝ) < (1 - (2 : ℝ) ^ (-p))⁻¹ := by
      have hlt : (2 : ℝ) ^ (-p) < 1 := by
        rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
        exact Or.inr (Real.one_lt_rpow (by norm_num) hp₀)
      exact inv_pos.mpr (by linarith)
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top
  have hy_pos : 0 < y.toReal := ENNReal.toReal_pos hy0 hy_top
  have h2p_lt1 : (2 : ℝ) ^ (-p) < 1 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by norm_num) hp₀)
  let k₀ : ℤ := ⌈Real.log y.toReal / Real.log 2⌉ - 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk₀_lt : (2 : ℝ) ^ k₀ < y.toReal := by
    have h1 : (k₀ : ℝ) < Real.log y.toReal / Real.log 2 := by
      have hlt := Int.ceil_lt_add_one (Real.log y.toReal / Real.log 2)
      dsimp only [k₀]; push_cast; linarith
    have h2 : (k₀ : ℝ) * Real.log 2 < Real.log y.toReal := (lt_div_iff₀ hlog2).mp h1
    have h3 : Real.exp ((k₀ : ℝ) * Real.log 2) < Real.exp (Real.log y.toReal) :=
      Real.exp_lt_exp.mpr h2
    rw [Real.exp_log hy_pos, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_intCast] at h3
    exact h3
  have hy_le : y.toReal ≤ (2 : ℝ) ^ (k₀ + 1) := by
    have h1 : Real.log y.toReal / Real.log 2 ≤ ((k₀ + 1 : ℤ) : ℝ) := by
      have hle := Int.le_ceil (Real.log y.toReal / Real.log 2)
      dsimp only [k₀]; push_cast; linarith
    have h2 : Real.log y.toReal ≤ ((k₀ + 1 : ℤ) : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp h1
    have h3 : Real.exp (Real.log y.toReal) ≤ Real.exp (((k₀ + 1 : ℤ) : ℝ) * Real.log 2) :=
      Real.exp_le_exp.mpr h2
    rw [Real.exp_log hy_pos, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_intCast] at h3
    exact h3
  have hle_k0 : ∀ m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (K_max - 1 - (m : ℤ))) < y →
      K_max - 1 - (m : ℤ) ≤ k₀ := fun m hm ↦ by
    rw [← ENNReal.ofReal_toReal hy_top, ENNReal.ofReal_lt_ofReal_iff hy_pos] at hm
    by_contra hgt; push Not at hgt
    have hpow : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ (K_max - 1 - (m : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  let f_src : ℕ → ℝ≥0∞ := fun m ↦
    if ENNReal.ofReal ((2 : ℝ) ^ (K_max - 1 - (m : ℤ))) < y then
      ENNReal.ofReal ((2 : ℝ) ^ (K_max - 1 - (m : ℤ))) ^ p else 0
  let f_dst : ℕ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (((2 : ℝ) ^ (k₀ - (r : ℤ))) ^ p)
  have hsum_le : (∑' m : ℕ, f_src m) ≤ ∑' r : ℕ, f_dst r := by
    refine ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_
    let s : Finset ℕ :=
      (Finset.range M).filter fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (K_max - 1 - (m : ℤ))) < y
    have hs_eq : ∑ m ∈ Finset.range M, f_src m = ∑ m ∈ s, f_src m := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hnot ↦ ?_
      have hcond : ¬ ENNReal.ofReal ((2 : ℝ) ^ (K_max - 1 - (m : ℤ))) < y := by
        intro hc; exact hnot (Finset.mem_filter.mpr ⟨‹_›, hc⟩)
      simp [f_src, hcond]
    rw [hs_eq]
    let g_idx : ℕ → ℕ := fun m ↦ Int.toNat (k₀ - (K_max - 1 - (m : ℤ)))
    have hg_inj : Set.InjOn g_idx (s : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ hEq
      have h1 := hle_k0 m₁ (Finset.mem_filter.mp hm₁).2
      have h2 := hle_k0 m₂ (Finset.mem_filter.mp hm₂).2
      dsimp only [g_idx] at hEq
      have hcast : ((Int.toNat (k₀ - (K_max - 1 - (m₁ : ℤ))) : ℤ)) =
          ((Int.toNat (k₀ - (K_max - 1 - (m₂ : ℤ))) : ℤ)) := by exact_mod_cast hEq
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hcast
      omega
    calc
      ∑ m ∈ s, f_src m
        = ∑ m ∈ s, f_dst (g_idx m) := Finset.sum_congr rfl fun m hm ↦ by
            have hcond := (Finset.mem_filter.mp hm).2
            have hle := hle_k0 m hcond
            have hsub : k₀ - (g_idx m : ℤ) = K_max - 1 - (m : ℤ) := by
              dsimp only [g_idx]; rw [Int.toNat_of_nonneg (by omega)]; omega
            simp only [f_src, hcond, ↓reduceIte, f_dst, hsub]
            exact ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le
      _ = ∑ r ∈ s.image g_idx, f_dst r := (Finset.sum_image fun _ h₁ _ h₂ h ↦ hg_inj h₁ h₂ h).symm
      _ ≤ ∑' r : ℕ, f_dst r := sum_le_tsum _
  have hgeo : (∑' r : ℕ, f_dst r) =
      ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹) := by
    have hterm : ∀ r : ℕ, f_dst r =
        ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ p * ((2 : ℝ) ^ (-p)) ^ r) := fun r ↦ by
      dsimp only [f_dst]; congr 1
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv,
        Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (r : ℝ) * (-p) = (-p) * (r : ℝ) by ring,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simp_rw [hterm]
    have hsumm : Summable (fun r : ℕ ↦ ((2 : ℝ) ^ k₀) ^ p * ((2 : ℝ) ^ (-p)) ^ r) :=
      (summable_geometric_of_lt_one (by positivity) h2p_lt1).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm,
      tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h2p_lt1]
  calc
    (∑' m : ℕ, f_src m)
      ≤ ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹) :=
        hsum_le.trans_eq hgeo
    _ ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹ * y.toReal ^ p) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hk₀_lt.le hp₀.le)
          (inv_nonneg.mpr (by linarith))
    _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * y ^ p := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)),
          ← ENNReal.ofReal_rpow_of_nonneg hy_pos.le hp₀.le,
          ENNReal.ofReal_toReal hy_top]

end AuxBounds

end PaperLib
