module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceFluctuationStage
public import PaperLib.Probability.RandomMatrixUniversality.SilversteinResolvent
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Strong Local Marchenko--Pastur Law for Sample Covariance Matrices

Pure-formalization under standard Lean axioms of the strong local Marchenko--Pastur law
(Pillai--Yin 2014 /
Bloemendal--Erdős--Knowles--Yau--Yin 2014, isotropic case `Σ = I_p`) for general independent-entry
sample covariance data ensembles `X : Ω_n → Matrix (Fin (pDim n)) (Fin n) ℂ` with aspect ratio
`pDim n / n ∈ [γMin, γMax]`, centered entries of variance `n⁻¹`, and finite rescaled moments of
all orders.

## Main Definitions & Theorems

* `ProbabilityTheory.mpSpectralDomain`: spectral domain
  `{w ∈ ℂ₊ | τ ≤ ‖w‖ ≤ τ⁻¹, n⁻¹⁺τ ≤ Im w ≤ τ⁻¹}`.
* `ProbabilityTheory.mpCompanionStieltjesScaled`: companion Stieltjes transform
  `m_c(w) = γ m(w) - (1 - γ) w⁻¹` of `Xᴴ X`.
* `ProbabilityTheory.companionTrace_sub_mpCompanionStieltjesScaled`: exact trace-error relation
  `n⁻¹ Tr (Xᴴ X - w I_n)⁻¹ - m_c(w) = (p / n) (p⁻¹ Tr (X Xᴴ - w I_p)⁻¹ - m(w))`.
* `ProbabilityTheory.product_entry_local_marchenko_pastur_law`: finite-stage fluctuation-averaging
  iteration on product entry measures `Measure.pi (entryRowMeasure ν)`, yielding simultaneous
  entrywise (`Ψ`), averaged (`(n Im w)⁻¹`), companion-averaged (`(n Im w)⁻¹`), and
  outside-the-spectrum (`Ψ² / d`) bounds with failure probability `≤ n⁻ᴰ`.
* `ProbabilityTheory.sampleCovariance_local_marchenko_pastur_law`: the full strong local
  Marchenko--Pastur law for any `IsSampleCovarianceDataEnsemble` with aspect ratio in
  `[γMin, γMax]`, transferred via the product-law pushforward identity.
* `ProbabilityTheory.sampleCovariance_entrywise_local_marchenko_pastur_domination`,
  `ProbabilityTheory.sampleCovariance_averaged_local_marchenko_pastur_domination`,
  `ProbabilityTheory.sampleCovariance_companion_local_marchenko_pastur_domination`:
  uniform `IsAsymptoticallyDominated` stochastic-domination formulations.
-/

public section
noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

section LocalMarchenkoPastur

/-- Spectral domain for the local Marchenko--Pastur law at scale parameter `τ ∈ (0, 1)`:
`w ∈ ℂ` with `0 < Im w`, `τ ≤ ‖w‖ ≤ τ⁻¹`, and `n ^ (-1 + τ) ≤ Im w ≤ τ⁻¹`. -/
def mpSpectralDomain (n : ℕ) (τ : ℝ) : Set ℂ :=
  {w : ℂ | 0 < w.im ∧ τ ≤ ‖w‖ ∧ ‖w‖ ≤ τ⁻¹ ∧ (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ w.im ∧ w.im ≤ τ⁻¹}

/-- Definitional expansion of `ProbabilityTheory.mpSpectralDomain`. -/
theorem mpSpectralDomain_def (n : ℕ) (τ : ℝ) (w : ℂ) :
    w ∈ mpSpectralDomain n τ ↔
      0 < w.im ∧ τ ≤ ‖w‖ ∧ ‖w‖ ≤ τ⁻¹ ∧ (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ w.im ∧ w.im ≤ τ⁻¹ :=
  Iff.rfl

/-- Companion Marchenko--Pastur Stieltjes transform `m_c(w) = γ m(w) - (1 - γ) w⁻¹` corresponding
to the `n × n` Gram matrix `Xᴴ X`. -/
def mpCompanionStieltjesScaled (σ γ : ℝ) (w : ℂ) : ℂ :=
  (γ : ℂ) * mpStieltjesScaled σ γ w - (1 - (γ : ℂ)) * w⁻¹

/-- Definitional expansion of `ProbabilityTheory.mpCompanionStieltjesScaled`. -/
theorem mpCompanionStieltjesScaled_def (σ γ : ℝ) (w : ℂ) :
    mpCompanionStieltjesScaled σ γ w =
      (γ : ℂ) * mpStieltjesScaled σ γ w - (1 - (γ : ℂ)) * w⁻¹ := (rfl)

/-- Exact algebraic relation between the companion trace error and the sample-covariance trace
error: `n⁻¹ Tr (Xᴴ X - w I_n)⁻¹ - m_c(w) = (p / n) * (p⁻¹ Tr (X Xᴴ - w I_p)⁻¹ - m(w))`. -/
theorem companionTrace_sub_mpCompanionStieltjesScaled {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (X : Matrix (Fin p) (Fin n) ℂ) {w : ℂ} (hw : w.im ≠ 0) :
    ((n : ℂ)⁻¹) * (companionResolvent X w).trace -
      mpCompanionStieltjesScaled 1 ((p : ℝ) / n) w =
    (((p : ℝ) / n : ℝ) : ℂ) *
      (((p : ℂ)⁻¹) * (sampleCovResolvent X w).trace - mpStieltjesScaled 1 ((p : ℝ) / n) w) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_ne : w ≠ 0 := fun h ↦ hw (by simp [h])
  have htr := mul_sub_trace_sampleCovResolvent_companionResolvent X hw
  have hcomp : (companionResolvent X w).trace =
      (sampleCovResolvent X w).trace - ((n : ℂ) - p) * w⁻¹ := by
    have h1 := congrArg (w⁻¹ * ·) htr
    rw [← mul_assoc, inv_mul_cancel₀ hw_ne, one_mul, mul_comm w⁻¹] at h1
    linear_combination -h1
  rw [mpCompanionStieltjesScaled_def, hcomp]
  push_cast
  field_simp [hp_ne, hn_ne, hw_ne]
  ring

/-- Recursive exponent schedule for `m` stages of fluctuation-averaging self-improvement. -/
private def stageExponent (D ε₀ : ℝ) : ℕ → ℝ
  | 0 => D
  | m + 1 =>
    let d := stageExponent D ε₀ m
    let q : ℕ := Nat.ceil ((d + 10) / (ε₀ / 2)) + 1
    4 * (q : ℝ) ^ 2 + 14 * (q : ℝ) + 2 * d + 20

private lemma stageExponent_pos {D ε₀ : ℝ} (hD : 0 < D) (m : ℕ) :
    0 < stageExponent D ε₀ m := by
  induction m with
  | zero => exact hD
  | succ m ih =>
    dsimp only [stageExponent]
    positivity

/-- Finite-stage induction on vertical lattices: starting from `weak_local_law_vertical_grid`
(`r = 2`), applies `strong_local_law_stage_step` `k` times to reach excess exponent `2 / 2 ^ k`
with failure probability `≤ n ^ (-stageExponent D ε₀ (L - k))`. -/
private lemma product_vertical_grid_stage_iter {γMin γMax τ ε₀ D : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ τ / 32) (hD : 0 < D) (μ : ℕ → ℝ) (L : ℕ) :
    ∀ k ≤ L, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      let P := Measure.pi (entryRowMeasure ν)
      let K := mpVerticalSteps γMax τ n
      let w_g := mpVerticalGrid w.re w.im γMax τ n
      let γ : ℝ := (p : ℝ) / n
      P.real {X : Fin p → Fin n → ℂ |
        ∀ j ≤ K, ∀ a b : Fin p,
          ‖linearizedResolvent (Matrix.of X) (w_g j) (Sum.inl a) (Sum.inl b) -
            (if a = b then mpStieltjesScaled 1 γ (w_g j) else 0)‖ ≤
            min ((n : ℝ) ^ (-τ / 8))
              ((n : ℝ) ^ (ε₀ + 2 / (2 : ℝ) ^ k) * mpControl 1 γ n (w_g j))}ᶜ ≤
        (n : ℝ) ^ (-stageExponent D ε₀ (L - k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨N_w, hN_w, hweak⟩ := weak_local_law_vertical_grid (D := stageExponent D ε₀ L)
      hγMin hγ_le hτ μ
    obtain ⟨N_top, _, hN_top⟩ := exists_nat_const_mul_rpow_neg_le_one
      (C := mpTopIm γMax τ) (α := 1) one_pos
    refine ⟨max N_w N_top, le_trans hN_w (le_max_left _ _),
      fun n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom w hw ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h1 := hweak n p (le_trans (le_max_left _ _) hn) hp hγ_lo hγ_hi ν hmean hvar hmom
      hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2
    have htop_le_n : mpTopIm γMax τ ≤ (n : ℝ) := by
      have h := hN_top n (le_trans (le_max_right _ _) hn)
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hn_pos] at h; exact h
    have hsub : {X : Fin p → Fin n → ℂ |
        ∀ j ≤ mpVerticalSteps γMax τ n, ∀ a b : Fin p,
          ‖linearizedResolvent (Matrix.of X) (mpVerticalGrid w.re w.im γMax τ n j)
              (Sum.inl a) (Sum.inl b) -
            (if a = b then mpStieltjesScaled 1 ((p : ℝ) / n)
              (mpVerticalGrid w.re w.im γMax τ n j) else 0)‖ ≤
            min ((n : ℝ) ^ (-τ / 8))
              ((n : ℝ) ^ (ε₀ + 2 / (2 : ℝ) ^ (0 : ℕ)) *
                mpControl 1 ((p : ℝ) / n) n (mpVerticalGrid w.re w.im γMax τ n j))}ᶜ ⊆
        {X : Fin p → Fin n → ℂ |
        ∀ j ≤ mpVerticalSteps γMax τ n, ∀ a b : Fin p,
          ‖linearizedResolvent (Matrix.of X) (mpVerticalGrid w.re w.im γMax τ n j)
              (Sum.inl a) (Sum.inl b) -
            (if a = b then mpStieltjesScaled 1 ((p : ℝ) / n)
              (mpVerticalGrid w.re w.im γMax τ n j) else 0)‖ ≤
            (n : ℝ) ^ (-τ / 8)}ᶜ := by
      intro X hX hgood; refine hX fun j hj a b ↦ ?_
      have hE : |w.re| ≤ τ⁻¹ := (Complex.abs_re_le_norm w).trans hw.2.2.1
      have hw_eq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
      have hgrid := mpVerticalGrid_props (hγMin.trans_le hγ_le) hτ hn1
        hE hw.2.2.2.1 hw.2.2.2.2 (by rw [hw_eq]; exact hw.2.1)
      have hgj := hgrid.2.2.1 j hj
      have him_pos : 0 < (mpVerticalGrid w.re w.im γMax τ n j).im :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) (hw.2.2.2.1.trans hgj.1)
      have hdom := mpDomainBounds hγMin hγ_lo hγ_hi hτ hn1 him_pos hgj.2.2.1 hgj.2.2.2
      have hmin : (n : ℝ) ^ (-τ / 8) ≤ (n : ℝ) ^ (ε₀ + 2 / (2 : ℝ) ^ (0 : ℕ)) *
          mpControl 1 ((p : ℝ) / n) n (mpVerticalGrid w.re w.im γMax τ n j) := by
        have hprod : (n : ℝ) * (mpVerticalGrid w.re w.im γMax τ n j).im ≤ (n : ℝ) ^ (2 : ℝ) := by
          rw [Real.rpow_two, sq]
          exact mul_le_mul_of_nonneg_left (hgj.2.1.trans htop_le_n) hn_pos.le
        have hinv : (n : ℝ) ^ (-(2 : ℝ)) ≤
            ((n : ℝ) * (mpVerticalGrid w.re w.im γMax τ n j).im)⁻¹ := by
          rw [Real.rpow_neg hn_pos.le]
          exact inv_anti₀ (mul_pos hn_pos him_pos) hprod
        have h1le : (n : ℝ) ^ (-τ / 8) ≤ (n : ℝ) ^ (ε₀ + 2 / (2 : ℝ) ^ (0 : ℕ)) *
            (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]
          refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
          norm_num; linarith [hτ.1]
        exact h1le.trans (mul_le_mul_of_nonneg_left (hinv.trans hdom.2.2.2.2.2.2.1)
          (Real.rpow_nonneg hn_pos.le _))
      rw [min_eq_left hmin]; exact hgood j hj a b
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (by simpa using h1)
  | succ k ih =>
    intro hkL
    obtain ⟨N_prev, hN_prev, hprev⟩ := ih (Nat.le_of_succ_le hkL)
    have hD_out_pos : 0 < stageExponent D ε₀ (L - (k + 1)) := stageExponent_pos hD _
    obtain ⟨N_step, hN_step, hstep⟩ := strong_local_law_stage_step hγMin hγ_le hτ hε₀ hε₀_le
      (by positivity : 0 ≤ 2 / (2 : ℝ) ^ k) hD_out_pos μ
    refine ⟨max N_prev N_step, le_trans hN_prev (le_max_left _ _),
      fun n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom w hw ↦ ?_⟩
    have hEq_sub : L - k = (L - (k + 1)) + 1 := by omega
    have hprev_k := hprev n p (le_trans (le_max_left _ _) hn) hp hγ_lo hγ_hi ν hmean hvar hmom hw
    rw [hEq_sub] at hprev_k
    have hstep_k := hstep n p (le_trans (le_max_right _ _) hn) hp hγ_lo hγ_hi ν hmean hvar hmom
      hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hprev_k
    have hr_half : (2 / (2 : ℝ) ^ k) / 2 = 2 / (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hstep_k
    intro X hX hAll; refine hX fun j hj a b ↦ ?_
    rw [← hr_half]; exact (hAll j hj).1 a b

/-- **Strong Local Marchenko--Pastur Law on Product Entry Measures.**
For `X ~ Measure.pi (entryRowMeasure ν)` with independent centered entries of variance `n⁻¹` and
uniform rescaled moment bounds `μ`, and every `w ∈ mpSpectralDomain n τ`, proves simultaneously
with failure probability `≤ n⁻ᴰ`:
1. Entrywise local law: `∀ i j, ‖(X Xᴴ - w I)⁻¹_{ij} - δ_{ij} m(w)‖ ≤ n ^ ε * Ψ(w)`,
2. Averaged local law: `‖p⁻¹ Tr (X Xᴴ - w I)⁻¹ - m(w)‖ ≤ n ^ ε / (n Im w)`,
3. Companion averaged local law: `‖n⁻¹ Tr (Xᴴ X - w I)⁻¹ - m_c(w)‖ ≤ n ^ ε / (n Im w)`,
4. Outside-the-spectrum / stability-weighted averaged law:
   `n ^ (ε / 2) * Ψ(w) ≤ d → ‖p⁻¹ Tr (X Xᴴ - w I)⁻¹ - m(w)‖ ≤ n ^ ε * Ψ(w)² / d`
   where `d = ‖mpStabilityDenom 1 γ w‖`. -/
theorem product_entry_local_marchenko_pastur_law {γMin γMax τ ε D : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      let P := Measure.pi (entryRowMeasure ν)
      let γ : ℝ := (p : ℝ) / n
      let m := mpStieltjesScaled 1 γ w
      let m_c := mpCompanionStieltjesScaled 1 γ w
      let Ψ := mpControl 1 γ n w
      let d := ‖mpStabilityDenom 1 γ w‖
      P.real {X : Fin p → Fin n → ℂ |
        (∀ i j : Fin p,
          ‖sampleCovResolvent (Matrix.of X) w i j - (if i = j then m else 0)‖ ≤
            (n : ℝ) ^ ε * Ψ) ∧
        ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace - m‖ ≤
          (n : ℝ) ^ ε / ((n : ℝ) * w.im) ∧
        ‖((n : ℂ)⁻¹) * (companionResolvent (Matrix.of X) w).trace - m_c‖ ≤
          (n : ℝ) ^ ε / ((n : ℝ) * w.im) ∧
        ((n : ℝ) ^ (ε / 2) * Ψ ≤ d →
          ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace - m‖ ≤
            (n : ℝ) ^ ε * Ψ ^ 2 / d)}ᶜ ≤ (n : ℝ) ^ (-D) := by
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  set ε₀ : ℝ := min (ε / 6) (τ / 32)
  have hε₀ : 0 < ε₀ := lt_min (by linarith) (by linarith [hτ.1])
  have hε₀_le : ε₀ ≤ τ / 32 := min_le_right _ _
  have hε₀_eps : ε₀ ≤ ε / 6 := min_le_left _ _
  set L : ℕ := Nat.ceil (2 / ε₀) + 1
  have hrL_le : 2 / (2 : ℝ) ^ L ≤ ε₀ := by
    have hL_ge : 2 / ε₀ ≤ (L : ℝ) := by
      dsimp only [L]; push_cast; linarith [Nat.le_ceil (2 / ε₀)]
    have h2L : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    have h2L_ge : 2 / ε₀ ≤ (2 : ℝ) ^ L := hL_ge.trans h2L
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)]
    have h := (div_le_iff₀ hε₀).mp h2L_ge
    linarith
  obtain ⟨N_iter, hN_iter, hiter⟩ := product_vertical_grid_stage_iter hγMin hγ_le hτ hε₀ hε₀_le
    (stageExponent_pos hD 1) μ L L le_rfl
  obtain ⟨N_fin, hN_fin, hfin⟩ := strong_local_law_stage_step hγMin hγ_le hτ hε₀ hε₀_le
    (by positivity : 0 ≤ 2 / (2 : ℝ) ^ L) hD μ
  set W := mpMaxNorm γMax τ
  set C_m := mpMaxStieltjes γMin τ
  set c_m := mpMinStieltjes γMax τ
  set C_tr := (2 / c_m) * ((c_m⁻¹ ^ 2 / γMin) * (C_m + 1) + W)
  set C_e := W * (2 * C_m * (C_tr + 1) + 8 * C_m ^ 2 * (C_tr + 1))
  obtain ⟨N_γ, _, hN_γ⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := γMax) (α := ε / 2) (by linarith)
  obtain ⟨N_sep, _, hN_sep⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 25 * γMax * C_e) (α := ε / 2) (by linarith)
  refine ⟨max (max N_iter N_fin) (max N_γ N_sep),
    le_trans hN_iter (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom w hw ↦ ?_⟩
  intro P γ m m_c Ψ d
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hiter_n := hiter n p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    hp hγ_lo hγ_hi ν hmean hvar hmom hw
  simp only [Nat.sub_self] at hiter_n
  have hfin_n := hfin n p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    hp hγ_lo hγ_hi ν hmean hvar hmom hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hiter_n
  have hE : |w.re| ≤ τ⁻¹ := (Complex.abs_re_le_norm w).trans hw.2.2.1
  have hw_eq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
  have hgrid := mpVerticalGrid_props hγMax hτ hn1 hE hw.2.2.2.1 hw.2.2.2.2
    (by rw [hw_eq]; exact hw.2.1)
  have hwK : mpVerticalGrid w.re w.im γMax τ n (mpVerticalSteps γMax τ n) = w := by
    rw [hgrid.2.1, hw_eq]
  have hNγ := hN_γ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hNsep := hN_sep n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hfin_n
  intro X hX hAll; refine hX ?_
  have hK := hAll (mpVerticalSteps γMax τ n) le_rfl
  rw [hwK] at hK
  have hw_im : 0 < w.im := hw.1
  have hΨ_nn : 0 ≤ Ψ := by dsimp only [Ψ]; rw [mpControl_def]; positivity
  have hd_nn : 0 ≤ d := norm_nonneg _
  have h1 : ∀ i j : Fin p,
      ‖sampleCovResolvent (Matrix.of X) w i j - (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ := by
    intro i j
    have hij := (hK.1 i j).trans (min_le_right _ _)
    rw [linearizedResolvent_inl_inl (Matrix.of X) hw.1.ne'] at hij
    exact hij.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) hΨ_nn)
  have havg_half : ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace - m‖ ≤
      (n : ℝ) ^ (ε / 2) / ((n : ℝ) * w.im) :=
    hK.2.1.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (mul_pos hn_pos hw.1).le)
  have h2 : ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace - m‖ ≤
      (n : ℝ) ^ ε / ((n : ℝ) * w.im) :=
    havg_half.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (mul_pos hn_pos hw.1).le)
  have h3 : ‖((n : ℂ)⁻¹) * (companionResolvent (Matrix.of X) w).trace - m_c‖ ≤
      (n : ℝ) ^ ε / ((n : ℝ) * w.im) := by
    rw [show m_c = mpCompanionStieltjesScaled 1 ((p : ℝ) / n) w from rfl,
      companionTrace_sub_mpCompanionStieltjesScaled hp hn1 (Matrix.of X) hw.1.ne',
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hmul : ((p : ℝ) / n) * ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace - m‖ ≤
        γMax * ((n : ℝ) ^ (ε / 2) / ((n : ℝ) * w.im)) :=
      mul_le_mul hγ_hi havg_half (norm_nonneg _) hγMax.le
    refine hmul.trans ?_
    have hrew : γMax * ((n : ℝ) ^ (ε / 2) / ((n : ℝ) * w.im)) =
        (γMax * (n : ℝ) ^ (-(ε / 2))) * ((n : ℝ) ^ ε / ((n : ℝ) * w.im)) := by
      have hadd : (n : ℝ) ^ (-(ε / 2)) * (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [← hadd]; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right hNγ (by positivity)).trans_eq (one_mul _)
  have h4 : (n : ℝ) ^ (ε / 2) * Ψ ≤ d →
      ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace - m‖ ≤
        (n : ℝ) ^ ε * Ψ ^ 2 / d := by
    intro hd_ge
    have hd_sq : (n : ℝ) ^ ε * Ψ ^ 2 ≤ d ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hd_ge 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (ε / 2)), ← Real.rpow_mul hn_pos.le] at hsq
      simpa only [Nat.cast_ofNat, div_mul_cancel₀ ε two_ne_zero] using hsq
    have hsep : 25 * γ * (C_e * (n : ℝ) ^ (3 * ε₀ / 2 + 2 / (2 : ℝ) ^ L) * Ψ ^ 2) ≤ d ^ 2 := by
      have hCe_nn : 0 ≤ C_e := by
        have : 0 < W := mpMaxNorm_pos hγMax hτ.1
        have : 0 < C_m := mpMaxStieltjes_pos hγMin hτ.1
        have : 0 < c_m := mpMinStieltjes_pos hγMax hτ.1
        dsimp only [C_e, C_tr]; positivity
      have hexp : (n : ℝ) ^ (3 * ε₀ / 2 + 2 / (2 : ℝ) ^ L) ≤ (n : ℝ) ^ (ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have h1' : 25 * γ * (C_e * (n : ℝ) ^ (3 * ε₀ / 2 + 2 / (2 : ℝ) ^ L) * Ψ ^ 2) ≤
          (25 * γMax * C_e) * (n : ℝ) ^ (ε / 2) * Ψ ^ 2 := by
        have ha : 25 * γ ≤ 25 * γMax := by linarith
        have hb : C_e * (n : ℝ) ^ (3 * ε₀ / 2 + 2 / (2 : ℝ) ^ L) * Ψ ^ 2 ≤
            C_e * (n : ℝ) ^ (ε / 2) * Ψ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hCe_nn) (sq_nonneg _)
        exact (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (by ring)
      have hrew : (25 * γMax * C_e) * (n : ℝ) ^ (ε / 2) * Ψ ^ 2 =
          (25 * γMax * C_e * (n : ℝ) ^ (-(ε / 2))) * ((n : ℝ) ^ ε * Ψ ^ 2) := by
        have hadd : (n : ℝ) ^ (-(ε / 2)) * (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        rw [← hadd]; ring
      refine h1'.trans ?_
      rw [hrew]
      exact ((mul_le_mul_of_nonneg_right hNsep (by positivity)).trans_eq (one_mul _)).trans hd_sq
    exact (hK.2.2 hsep).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
        (sq_nonneg _)) hd_nn)
  exact ⟨h1, h2, h3, h4⟩

/-- Pushforward of `Measure.pi (entryRowMeasure ν)` under uncurrying equals the flat product
measure `Measure.pi (fun idx : Fin p × Fin n ↦ ν idx.1 idx.2)`. -/
private lemma map_uncurry_pi_entryRowMeasure {p n : ℕ} (ν : Fin p → Fin n → Measure ℂ)
    [∀ i j, IsProbabilityMeasure (ν i j)] :
    (Measure.pi (entryRowMeasure ν)).map
      (fun (Y : Fin p → Fin n → ℂ) (idx : Fin p × Fin n) ↦ Y idx.1 idx.2) =
    Measure.pi (fun idx : Fin p × Fin n ↦ ν idx.1 idx.2) := by
  let g : (Fin p → Fin n → ℂ) → (Fin p × Fin n → ℂ) := fun Y idx ↦ Y idx.1 idx.2
  have hg_meas : Measurable g :=
    measurable_pi_iff.mpr fun idx ↦ (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hg_meas (MeasurableSet.univ_pi hs)]
  have hpre : g ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin p ↦ Set.univ.pi (fun j : Fin n ↦ s (i, j))) := by
    ext Y; simp [g, Set.mem_pi]
  have hpi_eq : entryRowMeasure ν = fun i ↦ Measure.pi (ν i) :=
    funext fun i ↦ entryRowMeasure_def ν i
  rw [hpre, hpi_eq, Measure.pi_pi]
  simp_rw [Measure.pi_pi, Fintype.prod_prod_type]

/-- Pushforward of an independent-entry matrix `X : Ω → Matrix (Fin p) (Fin n) ℂ` under a
probability measure `P` equals the nested product measure `Measure.pi (entryRowMeasure ν)` where
`ν i j := P.map (fun ω ↦ X ω i j)`. -/
private lemma map_dataMatrix_eq_pi_entryRowMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p n : ℕ}
    (X : Ω → Matrix (Fin p) (Fin n) ℂ)
    (haem : ∀ i j, AEMeasurable (fun ω ↦ X ω i j) P)
    (hind : iIndepFun (fun idx : Fin p × Fin n ↦ fun ω ↦ X ω idx.1 idx.2) P) :
    let ν : Fin p → Fin n → Measure ℂ := fun i j ↦ P.map (fun ω ↦ X ω i j)
    P.map (fun ω (i : Fin p) (j : Fin n) ↦ X ω i j) = Measure.pi (entryRowMeasure ν) := by
  intro ν
  let e : (Fin p × Fin n → ℂ) → (Fin p → Fin n → ℂ) := fun f i j ↦ f (i, j)
  let g : (Fin p → Fin n → ℂ) → (Fin p × Fin n → ℂ) := fun Y idx ↦ Y idx.1 idx.2
  have he_meas : Measurable e :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
  have hg_meas : Measurable g :=
    measurable_pi_iff.mpr fun idx ↦ (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)
  have hpi_prod : P.map (fun ω (idx : Fin p × Fin n) ↦ X ω idx.1 idx.2) =
      Measure.pi (fun idx : Fin p × Fin n ↦ ν idx.1 idx.2) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun idx : Fin p × Fin n ↦ haem idx.1 idx.2)).mp hind
  have hg_map : (Measure.pi (entryRowMeasure ν)).map g =
      Measure.pi (fun idx : Fin p × Fin n ↦ ν idx.1 idx.2) :=
    @map_uncurry_pi_entryRowMeasure p n ν
      (fun i j ↦ (Measure.isProbabilityMeasure_map_iff (haem i j)).mpr inferInstance)
  have hX_aem : AEMeasurable (fun ω (idx : Fin p × Fin n) ↦ X ω idx.1 idx.2) P :=
    aemeasurable_pi_iff.mpr fun idx ↦ haem idx.1 idx.2
  calc P.map (fun ω (i : Fin p) (j : Fin n) ↦ X ω i j)
      = P.map (e ∘ fun ω (idx : Fin p × Fin n) ↦ X ω idx.1 idx.2) := rfl
    _ = (P.map (fun ω (idx : Fin p × Fin n) ↦ X ω idx.1 idx.2)).map e :=
          (AEMeasurable.map_map_of_aemeasurable he_meas.aemeasurable hX_aem).symm
    _ = (Measure.pi (fun idx : Fin p × Fin n ↦ ν idx.1 idx.2)).map e := by rw [hpi_prod]
    _ = ((Measure.pi (entryRowMeasure ν)).map g).map e := by rw [hg_map]
    _ = (Measure.pi (entryRowMeasure ν)).map (e ∘ g) := Measure.map_map he_meas hg_meas
    _ = Measure.pi (entryRowMeasure ν) := by
          have heg : e ∘ g = id := by ext Y i j; rfl
          rw [heg, Measure.map_id]

/-- **Strong Local Marchenko--Pastur Law for General Sample Covariance Ensembles.**
For any `IsSampleCovarianceDataEnsemble P pDim X μ` with probability measures `P n` and aspect
ratio `pDim n / n ∈ [γMin, γMax]`, and any `τ ∈ (0, 1)`, `ε > 0`, `D > 0`, there exists `N₀ ≥ 1`
such that for all `n ≥ N₀` and all `w ∈ mpSpectralDomain n τ`, the event on which all four sharp
local bounds hold simultaneously—entrywise (`n ^ ε * Ψ(w)`), averaged (`n ^ ε / (n Im w)`),
companion-averaged (`n ^ ε / (n Im w)`), and outside-the-spectrum (`n ^ ε * Ψ(w)² / d(w)`)—has
complement probability `≤ n⁻ᴰ`. -/
theorem sampleCovariance_local_marchenko_pastur_law {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {γMin γMax τ ε D : ℝ} {μ : ℕ → ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hdata : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      let γ : ℝ := (pDim n : ℝ) / n
      let m := mpStieltjesScaled 1 γ w
      let m_c := mpCompanionStieltjesScaled 1 γ w
      let Ψ := mpControl 1 γ n w
      let d := ‖mpStabilityDenom 1 γ w‖
      (P n).real {ω : Ω n |
        (∀ i j : Fin (pDim n),
          ‖sampleCovResolvent (X n ω) w i j - (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
        ‖((pDim n : ℂ)⁻¹) * (sampleCovResolvent (X n ω) w).trace - m‖ ≤
          (n : ℝ) ^ ε / ((n : ℝ) * w.im) ∧
        ‖((n : ℂ)⁻¹) * (companionResolvent (X n ω) w).trace - m_c‖ ≤
          (n : ℝ) ^ ε / ((n : ℝ) * w.im) ∧
        ((n : ℝ) ^ (ε / 2) * Ψ ≤ d →
          ‖((pDim n : ℂ)⁻¹) * (sampleCovResolvent (X n ω) w).trace - m‖ ≤
            (n : ℝ) ^ ε * Ψ ^ 2 / d)}ᶜ ≤ (n : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀, hprod⟩ := product_entry_local_marchenko_pastur_law hγMin hγ_le hτ hε hD μ
  refine ⟨N₀, hN₀, fun n hn w hw ↦ ?_⟩
  intro γ m m_c Ψ d
  have hn1 : 1 ≤ n := le_trans hN₀ hn
  obtain ⟨hp, haem, hind, hmean, hvar, hmom⟩ :=
    (isSampleCovarianceDataEnsemble_def P pDim X μ).mp hdata n hn1
  obtain ⟨hγ_lo, hγ_hi⟩ := hγ_bounds n hn1
  let ν : Fin (pDim n) → Fin n → Measure ℂ := fun i j ↦ (P n).map (fun ω ↦ X n ω i j)
  have hmean_ν (i : Fin (pDim n)) (j : Fin n) : ∫ z, z ∂(ν i j) = 0 := by
    change ∫ z, id z ∂((P n).map (fun ω ↦ X n ω i j)) = 0
    rw [integral_map (haem i j) aestronglyMeasurable_id]; exact hmean i j
  have hvar_ν (i : Fin (pDim n)) (j : Fin n) : ∫ z, ‖z‖ ^ 2 ∂(ν i j) = (n : ℝ)⁻¹ := by
    dsimp only [ν]
    have hc : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
    rw [integral_map (haem i j) hc.aestronglyMeasurable]; exact hvar i j
  have hmom_ν (i : Fin (pDim n)) (j : Fin n) (r : ℕ) (hr : 1 ≤ r) :
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i j) ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i j) ≤ μ r := by
    obtain ⟨_, hmem_r⟩ := hmom r hr
    have hcont : Continuous (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) :=
      ((continuous_const.mul continuous_id).norm).pow r
    have hint_P : Integrable (fun ω ↦ ‖((Real.sqrt n : ℝ) : ℂ) * X n ω i j‖ ^ r) (P n) :=
      (hmem_r i j).1.integrable_norm_pow'
    have hint_map : Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i j) :=
      (integrable_map_measure hcont.aestronglyMeasurable (haem i j)).mpr hint_P
    refine ⟨hint_map, ?_⟩
    dsimp only [ν]
    rw [integral_map (haem i j) hcont.aestronglyMeasurable]
    exact (hmem_r i j).2
  have hlaw := @hprod n (pDim n) hn hp hγ_lo hγ_hi ν
    (fun i j ↦ (Measure.isProbabilityMeasure_map_iff (haem i j)).mpr inferInstance)
    hmean_ν hvar_ν hmom_ν w hw
  let Φ : Ω n → Fin (pDim n) → Fin n → ℂ := fun ω i j ↦ X n ω i j
  have hΦ_aem : AEMeasurable Φ (P n) :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ haem i j
  have hmap_eq : (P n).map Φ = Measure.pi (entryRowMeasure ν) :=
    map_dataMatrix_eq_pi_entryRowMeasure (P n) (X n) haem hind
  let S : Set (Fin (pDim n) → Fin n → ℂ) := {Y |
    (∀ i j : Fin (pDim n),
      ‖sampleCovResolvent (Matrix.of Y) w i j - (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
    ‖((pDim n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
      (n : ℝ) ^ ε / ((n : ℝ) * w.im) ∧
    ‖((n : ℂ)⁻¹) * (companionResolvent (Matrix.of Y) w).trace - m_c‖ ≤
      (n : ℝ) ^ ε / ((n : ℝ) * w.im) ∧
    ((n : ℝ) ^ (ε / 2) * Ψ ≤ d →
      ‖((pDim n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
        (n : ℝ) ^ ε * Ψ ^ 2 / d)}
  have hS_meas : MeasurableSet S := by
    have hcont_G (i j : Fin (pDim n)) :
        Continuous (fun Y : Fin (pDim n) → Fin n → ℂ ↦ sampleCovResolvent (Matrix.of Y) w i j) := by
      have hrew : (fun Y : Fin (pDim n) → Fin n → ℂ ↦ sampleCovResolvent (Matrix.of Y) w i j) =
          fun Y ↦ linearizedResolvent (zeroRows (Matrix.of Y) ∅) w (Sum.inl i) (Sum.inl j) := by
        ext Y; rw [zeroRows_empty, linearizedResolvent_inl_inl _ hw.1.ne']
      rw [hrew]
      exact continuous_linearizedResolvent_entry hw.1.ne' ∅ (Sum.inl i) (Sum.inl j)
    have hcont_tr1 : Continuous (fun Y : Fin (pDim n) → Fin n → ℂ ↦
        ((pDim n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace) := by
      have hrew : (fun Y : Fin (pDim n) → Fin n → ℂ ↦
          ((pDim n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace) =
          fun Y ↦ ((pDim n : ℂ)⁻¹) *
            ∑ i : Fin (pDim n), sampleCovResolvent (Matrix.of Y) w i i := by
        ext Y; simp [Matrix.trace]
      rw [hrew]
      refine continuous_const.mul ?_
      have hsum (s : Finset (Fin (pDim n))) :
          Continuous (fun Y : Fin (pDim n) → Fin n → ℂ ↦
            ∑ i ∈ s, sampleCovResolvent (Matrix.of Y) w i i) := by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]; exact (hcont_G a a).add ih
      exact hsum Finset.univ
    have hcont_tr2 : Continuous (fun Y : Fin (pDim n) → Fin n → ℂ ↦
        ((n : ℂ)⁻¹) * (companionResolvent (Matrix.of Y) w).trace - m_c) := by
      have hrew : (fun Y : Fin (pDim n) → Fin n → ℂ ↦
          ((n : ℂ)⁻¹) * (companionResolvent (Matrix.of Y) w).trace - m_c) =
          fun Y ↦ (((pDim n : ℝ) / n : ℝ) : ℂ) *
            (((pDim n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m) := by
        ext Y
        exact companionTrace_sub_mpCompanionStieltjesScaled hp hn1 (Matrix.of Y) hw.1.ne'
      rw [hrew]; exact continuous_const.mul (hcont_tr1.sub continuous_const)
    have h1 : MeasurableSet {Y : Fin (pDim n) → Fin n → ℂ | ∀ i j : Fin (pDim n),
        ‖sampleCovResolvent (Matrix.of Y) w i j - (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ} := by
      have heq : {Y : Fin (pDim n) → Fin n → ℂ | ∀ i j : Fin (pDim n),
          ‖sampleCovResolvent (Matrix.of Y) w i j - (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ} =
          ⋂ i : Fin (pDim n), ⋂ j : Fin (pDim n),
            {Y | ‖sampleCovResolvent (Matrix.of Y) w i j - (if i = j then m else 0)‖ ≤
              (n : ℝ) ^ ε * Ψ} := by ext Y; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        (isClosed_le ((hcont_G i j).sub continuous_const).norm continuous_const).measurableSet
    have h2 : MeasurableSet {Y : Fin (pDim n) → Fin n → ℂ |
        ‖((pDim n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
          (n : ℝ) ^ ε / ((n : ℝ) * w.im)} :=
      (isClosed_le (hcont_tr1.sub continuous_const).norm continuous_const).measurableSet
    have h3 : MeasurableSet {Y : Fin (pDim n) → Fin n → ℂ |
        ‖((n : ℂ)⁻¹) * (companionResolvent (Matrix.of Y) w).trace - m_c‖ ≤
          (n : ℝ) ^ ε / ((n : ℝ) * w.im)} :=
      (isClosed_le hcont_tr2.norm continuous_const).measurableSet
    have h4 : MeasurableSet {Y : Fin (pDim n) → Fin n → ℂ |
        (n : ℝ) ^ (ε / 2) * Ψ ≤ d →
        ‖((pDim n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
          (n : ℝ) ^ ε * Ψ ^ 2 / d} := by
      by_cases hcond : (n : ℝ) ^ (ε / 2) * Ψ ≤ d
      · have heq : {Y : Fin (pDim n) → Fin n → ℂ | (n : ℝ) ^ (ε / 2) * Ψ ≤ d →
            ‖((pDim n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
              (n : ℝ) ^ ε * Ψ ^ 2 / d} =
            {Y | ‖((pDim n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
              (n : ℝ) ^ ε * Ψ ^ 2 / d} := by ext Y; simp [hcond]
        rw [heq]
        exact (isClosed_le (hcont_tr1.sub continuous_const).norm continuous_const).measurableSet
      · have heq : {Y : Fin (pDim n) → Fin n → ℂ | (n : ℝ) ^ (ε / 2) * Ψ ≤ d →
            ‖((pDim n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
              (n : ℝ) ^ ε * Ψ ^ 2 / d} = Set.univ := by ext Y; simp [hcond]
        rw [heq]; exact MeasurableSet.univ
    exact h1.inter (h2.inter (h3.inter h4))
  have hpre : {ω : Ω n |
      (∀ i j : Fin (pDim n),
        ‖sampleCovResolvent (X n ω) w i j - (if i = j then m else 0)‖ ≤ (n : ℝ) ^ ε * Ψ) ∧
      ‖((pDim n : ℂ)⁻¹) * (sampleCovResolvent (X n ω) w).trace - m‖ ≤
        (n : ℝ) ^ ε / ((n : ℝ) * w.im) ∧
      ‖((n : ℂ)⁻¹) * (companionResolvent (X n ω) w).trace - m_c‖ ≤
        (n : ℝ) ^ ε / ((n : ℝ) * w.im) ∧
      ((n : ℝ) ^ (ε / 2) * Ψ ≤ d →
        ‖((pDim n : ℂ)⁻¹) * (sampleCovResolvent (X n ω) w).trace - m‖ ≤
          (n : ℝ) ^ ε * Ψ ^ 2 / d)}ᶜ = Φ ⁻¹' Sᶜ := by
    ext ω
    have hof : Matrix.of (Φ ω) = X n ω := rfl
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, S, hof]
  rw [hpre]
  have hmeas_eq : (P n).real (Φ ⁻¹' Sᶜ) = (Measure.pi (entryRowMeasure ν)).real Sᶜ := by
    rw [← hmap_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hΦ_aem hS_meas.compl]
  rw [hmeas_eq]
  exact hlaw

/-- Stochastic domination form of the entrywise local Marchenko--Pastur law:
`sampleCovResolvent (X n) w i j - δ_{ij} m(w) ≺ Ψ(w)` uniformly over `(i, j, w)` with
`w ∈ mpSpectralDomain n τ`. -/
theorem sampleCovariance_entrywise_local_marchenko_pastur_domination {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {γMin γMax τ : ℝ} {μ : ℕ → ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hdata : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAsymptoticallyDominated P
      (fun n ↦ (Set.univ : Set (Fin (pDim n) × Fin (pDim n))) ×ˢ mpSpectralDomain n τ)
      (fun n u ω ↦ sampleCovResolvent (X n ω) u.2 u.1.1 u.1.2 -
        (if u.1.1 = u.1.2 then mpStieltjesScaled 1 ((pDim n : ℝ) / n) u.2 else 0))
      (fun n u _ ↦ mpControl 1 ((pDim n : ℝ) / n) n u.2) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  obtain ⟨N₀, _, hlaw⟩ := sampleCovariance_local_marchenko_pastur_law hγMin hγ_le hdata hγ_bounds
    hτ hε hD
  refine ⟨N₀, fun n hn u hu ↦ ?_⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hlaw n hn hu.2)
  intro ω hω hAll; exact not_le.mpr (Set.mem_ofPred.mp hω) (hAll.1 u.1.1 u.1.2)

/-- Stochastic domination form of the averaged local Marchenko--Pastur law:
`p⁻¹ Tr (X Xᴴ - w I_p)⁻¹ - m(w) ≺ (n Im w)⁻¹` uniformly over `w ∈ mpSpectralDomain n τ`. -/
theorem sampleCovariance_averaged_local_marchenko_pastur_domination {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {γMin γMax τ : ℝ} {μ : ℕ → ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hdata : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAsymptoticallyDominated P (fun n ↦ mpSpectralDomain n τ)
      (fun n w ω ↦ ((pDim n : ℂ)⁻¹) * (sampleCovResolvent (X n ω) w).trace -
        mpStieltjesScaled 1 ((pDim n : ℝ) / n) w)
      (fun n w _ ↦ ((n : ℝ) * w.im)⁻¹) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  obtain ⟨N₀, _, hlaw⟩ := sampleCovariance_local_marchenko_pastur_law hγMin hγ_le hdata hγ_bounds
    hτ hε hD
  refine ⟨N₀, fun n hn w hw ↦ ?_⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hlaw n hn hw)
  intro ω hω hAll
  have hlt : (n : ℝ) ^ ε / ((n : ℝ) * w.im) <
      ‖((pDim n : ℂ)⁻¹) * (sampleCovResolvent (X n ω) w).trace -
        mpStieltjesScaled 1 ((pDim n : ℝ) / n) w‖ := by
    rw [div_eq_mul_inv]; exact Set.mem_ofPred.mp hω
  exact not_le.mpr hlt hAll.2.1

/-- Stochastic domination form of the companion averaged local Marchenko--Pastur law:
`n⁻¹ Tr (Xᴴ X - w I_n)⁻¹ - m_c(w) ≺ (n Im w)⁻¹` uniformly over `w ∈ mpSpectralDomain n τ`. -/
theorem sampleCovariance_companion_local_marchenko_pastur_domination {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {γMin γMax τ : ℝ} {μ : ℕ → ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hdata : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAsymptoticallyDominated P (fun n ↦ mpSpectralDomain n τ)
      (fun n w ω ↦ ((n : ℂ)⁻¹) * (companionResolvent (X n ω) w).trace -
        mpCompanionStieltjesScaled 1 ((pDim n : ℝ) / n) w)
      (fun n w _ ↦ ((n : ℝ) * w.im)⁻¹) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  obtain ⟨N₀, _, hlaw⟩ := sampleCovariance_local_marchenko_pastur_law hγMin hγ_le hdata hγ_bounds
    hτ hε hD
  refine ⟨N₀, fun n hn w hw ↦ ?_⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hlaw n hn hw)
  intro ω hω hAll
  have hlt : (n : ℝ) ^ ε / ((n : ℝ) * w.im) <
      ‖((n : ℂ)⁻¹) * (companionResolvent (X n ω) w).trace -
        mpCompanionStieltjesScaled 1 ((pDim n : ℝ) / n) w‖ := by
    rw [div_eq_mul_inv]; exact Set.mem_ofPred.mp hω
  exact not_le.mpr hlt hAll.2.2.1

end LocalMarchenkoPastur

end ProbabilityTheory
