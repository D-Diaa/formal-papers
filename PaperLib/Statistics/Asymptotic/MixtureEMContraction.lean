module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Statistics.Asymptotic.MixtureEMGram
import PaperLib.Statistics.Asymptotic.MixtureEMScore
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Local Finite-Sample EM Contraction for Symmetric Two-Component Gaussian Mixtures

This module assembles the sub-Gaussian true-parameter score concentration
(`PaperLib.Statistics.Asymptotic.MixtureEMScore`) and uniform sparse Gram / local derivative
contraction bounds (`PaperLib.Statistics.Asymptotic.MixtureEMGram`) to prove the finite-sample
EM contraction guarantee of Balakrishnan, Wainwright, and Yu (*Ann. Statist.* **45** (2017),
77–120, Corollary 2) under standard Lean axioms.

## Main results

- `PaperLib.Statistics.symTwoGmm_em_local_contraction_unit`: unit-scale finite-sample EM
  contraction under standard Gaussian noise.
- `PaperLib.Statistics.symTwoGmm_em_local_contraction`: scale-general finite-sample EM
  contraction for symmetric two-component isotropic Gaussian mixtures.

## References

- S. Balakrishnan, M. J. Wainwright, and B. Yu, *Statistical guarantees for the EM algorithm:
  From population to sample-based analysis*, Ann. Statist. **45** (2017), no. 1, 77–120,
  doi:10.1214/16-AOS1435.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PaperLib.Statistics

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.lt_log_iff_exp_lt two_pos).mpr hexp

private lemma log_two_lt_three_quarters : Real.log 2 < 3 / 4 := by
  have h16 : (2 : ℝ) ^ 4 < Real.exp 3 := by
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; nlinarith [sq_nonneg (Real.exp 1)]
  have hlog : Real.log ((2 : ℝ) ^ 4) < 3 := (Real.log_lt_iff_lt_exp (by positivity)).mpr h16
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_sixteen_lt_three : Real.log 16 < 3 := by
  have h : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
  rw [h, Real.log_pow]
  push_cast
  linarith [log_two_lt_three_quarters]

private lemma measure_pi_symTwoGmm_eq_gaussian {d n : ℕ}
    (θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {G : Set (Fin n → EuclideanSpace ℝ (Fin d))} (hG : MeasurableSet G)
    (hinv : ∀ (b : Fin n → Bool) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      (fun i ↦ if b i then x i else -x i) ∈ G ↔ x ∈ G) :
    (Measure.pi fun _ : Fin n ↦
        (2⁻¹ : ℝ≥0∞) •
            multivariateGaussian θStar ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          (2⁻¹ : ℝ≥0∞) •
            multivariateGaussian (-θStar) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) G =
      (Measure.pi fun _ : Fin n ↦
        multivariateGaussian θStar ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) G := by
  set Ppos := multivariateGaussian θStar ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  let β : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hβ_prob : IsProbabilityMeasure β := ⟨by simp [β, ENNReal.inv_two_add_inv_two]⟩
  let ψ : Bool × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ if p.1 then p.2 else -p.2
  have hψ_meas : Measurable ψ :=
    Measurable.ite (measurableSet_singleton true |>.preimage measurable_fst)
      measurable_snd measurable_snd.neg
  have hneg_map : Ppos.map Neg.neg =
      multivariateGaussian (-θStar) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have hPSD : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg σ)
    simpa [Ppos] using TauCeti.Probability.map_add_smul_multivariateGaussian θStar hPSD 0 (-1)
  have hmp_coord : MeasurePreserving ψ (β.prod Ppos)
      ((2⁻¹ : ℝ≥0∞) • Ppos +
        (2⁻¹ : ℝ≥0∞) •
          multivariateGaussian (-θStar) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    refine ⟨hψ_meas, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hψ_meas hs, Measure.prod_apply (hψ_meas hs)]
    have hm_fib : Measurable fun b : Bool ↦ Ppos (Prod.mk b ⁻¹' (ψ ⁻¹' s)) :=
      Measurable.of_discrete
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm_fib, lintegral_dirac' _ hm_fib]
    have htrue : Prod.mk true ⁻¹' (ψ ⁻¹' s) = s := rfl
    have hfalse : Ppos (Prod.mk false ⁻¹' (ψ ⁻¹' s)) =
        (multivariateGaussian (-θStar) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) s := by
      rw [← hneg_map, Measure.map_apply measurable_neg hs]; rfl
    rw [htrue, hfalse]; simp [Ppos, smul_eq_mul]
  have : IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Ppos +
        (2⁻¹ : ℝ≥0∞) •
          multivariateGaussian (-θStar) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    ⟨by simp [Ppos, ENNReal.inv_two_add_inv_two]⟩
  have hmp_ψ := measurePreserving_pi _ _ (fun _ : Fin n ↦ hmp_coord)
  have hmp_snd :=
    measurePreserving_pi _ _ (fun _ : Fin n ↦ measurePreserving_snd (μ := β) (ν := Ppos))
  rw [← hmp_ψ.measure_preimage hG.nullMeasurableSet,
    ← hmp_snd.measure_preimage hG.nullMeasurableSet]
  congr 1; ext w
  exact hinv (fun i ↦ (w i).1) (fun i ↦ (w i).2)

private def emIterAux {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | t + 1 =>
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        Real.tanh (inner ℝ (emIterAux σ x θ₀ t) (x i) / σ ^ 2) • x i

private lemma continuous_emIterAux {d n : ℕ} (σ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    Continuous fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ emIterAux σ x θ₀ T := by
  induction T with
  | zero => exact continuous_const
  | succ k ih =>
      have htanh : Continuous Real.tanh := by
        have h : Real.tanh = fun u ↦ Real.sinh u / Real.cosh u := funext Real.tanh_eq_sinh_div_cosh
        rw [h]
        exact Real.continuous_sinh.div Real.continuous_cosh fun u ↦ (Real.cosh_pos u).ne'
      have hsum : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin n, Real.tanh (inner ℝ (emIterAux σ x θ₀ k) (x i) / σ ^ 2) • x i := by
        fun_prop
      exact hsum.const_smul ((n : ℝ)⁻¹)

private lemma emIterAux_unique {d n : ℕ} {σ : ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {θSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hTraj : ∀ t : ℕ, θSeq (t + 1) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Real.tanh (inner ℝ (θSeq t) (x i) / σ ^ 2) • x i)
    (h₀ : θSeq 0 = θ₀) (T : ℕ) :
    θSeq T = emIterAux σ x θ₀ T := by
  induction T with
  | zero => exact h₀
  | succ k ih => rw [hTraj k, ih, emIterAux]

/-- **Unit-scale finite-sample EM contraction under standard Gaussian noise**:
for every `d ≥ 1`, `n ≥ 1`, `δ ∈ (0, 1)` with `60000 * d * log(1 / δ) ≤ n`, true location
`100 ≤ ‖θStar‖`, and local initializer `‖θ₀ - θStar‖ ≤ ‖θStar‖ / 4`, under `n` i.i.d. standard
Gaussian noise vectors `z_1, ..., z_n ~ N(0, I_d)` with probability at least `1 - δ`, every
unit-scale EM trajectory for `x_i = θStar + z_i` starting at `θ₀` satisfies
`‖θSeq T - θStar‖ ≤ (1 / 2) ^ T * ‖θ₀ - θStar‖ + 33000 * √(d * log(8 / δ) / n)` for all `T`. -/
theorem symTwoGmm_em_local_contraction_unit {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hn_cond : 60000 * (d : ℝ) * Real.log (1 / δ) ≤ (n : ℝ))
    (θStar θ₀ : EuclideanSpace ℝ (Fin d))
    (hsnr : 100 ≤ ‖θStar‖) (hinit : ‖θ₀ - θStar‖ ≤ ‖θStar‖ / 4) :
    ENNReal.ofReal (1 - δ) ≤
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          (1 : Matrix (Fin d) (Fin d) ℝ))
        {z : Fin n → EuclideanSpace ℝ (Fin d) |
          ∀ (θSeq : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ),
            (∀ t : ℕ, θSeq (t + 1) = (n : ℝ)⁻¹ • ∑ i : Fin n,
              Real.tanh (inner ℝ (θSeq t) (θStar + z i)) • (θStar + z i)) →
            θSeq 0 = θ₀ →
            ‖θSeq T - θStar‖ ≤
              (1 / 2 : ℝ) ^ T * ‖θ₀ - θStar‖ +
                33000 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ))} := by
  set γn := Measure.pi fun _ : Fin n ↦
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  set G : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {z | ∀ (θSeq : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ),
      (∀ t : ℕ, θSeq (t + 1) = (n : ℝ)⁻¹ • ∑ i : Fin n,
        Real.tanh (inner ℝ (θSeq t) (θStar + z i)) • (θStar + z i)) →
      θSeq 0 = θ₀ →
      ‖θSeq T - θStar‖ ≤
        (1 / 2 : ℝ) ^ T * ‖θ₀ - θStar‖ +
          33000 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ))}
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hreal_to_enn : 1 - δ ≤ γn.real G → ENNReal.ofReal (1 - δ) ≤ γn G := fun h ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top γn G)]
    exact ENNReal.ofReal_le_ofReal h
  apply hreal_to_enn
  by_cases hbig : 30000 * (d : ℝ) ≤ (n : ℝ)
  · set δ' : ℝ := min δ (1 / 2)
    have hδ'0 : 0 < δ' := lt_min hδ₀ (by norm_num)
    have hδ'_half : δ' ≤ 1 / 2 := min_le_right _ _
    have hδ'1 : δ' < 1 := lt_of_le_of_lt hδ'_half (by norm_num)
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    have hn_large : 40000 * (d : ℝ) * Real.log (1 / δ') ≤ (n : ℝ) := by
      rcases le_total δ (1 / 2) with hle | hge
      · have hEq : δ' = δ := min_eq_left hle
        rw [hEq]
        have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ₀]; linarith)
        nlinarith [hlog_nn]
      · have hEq : δ' = 1 / 2 := min_eq_right hge
        rw [hEq, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
        nlinarith [log_two_lt_three_quarters, hd_pos]
    have hrad_le :
        32 * Real.sqrt ((d : ℝ) * Real.log (8 / δ') / (n : ℝ)) ≤
          33000 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)) := by
      have hlog_le : Real.log (8 / δ') ≤ 2 * Real.log (8 / δ) := by
        rcases le_total δ (1 / 2) with hle | hge
        · have hEq : δ' = δ := min_eq_left hle
          rw [hEq]
          have hpos : 0 ≤ Real.log (8 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ₀]; linarith)
          linarith
        · have hEq : δ' = 1 / 2 := min_eq_right hge
          rw [hEq, show (8 : ℝ) / (1 / 2 : ℝ) = 16 by norm_num]
          have h8 : Real.log 8 ≤ Real.log (8 / δ) :=
            Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ₀]; linarith)
          have h16_8 : Real.log 16 ≤ 2 * Real.log 8 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num,
              Real.log_pow, Real.log_pow]
            push_cast; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
          linarith
      have hsqrt_le : Real.sqrt ((d : ℝ) * Real.log (8 / δ') / (n : ℝ)) ≤
          2 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)) := by
        have h1 : (d : ℝ) * Real.log (8 / δ') / (n : ℝ) ≤
            4 * ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)) := by
          have hlog_nn : 0 ≤ Real.log (8 / δ) :=
            Real.log_nonneg (by rw [le_div_iff₀ hδ₀]; linarith)
          have hmul : (d : ℝ) * Real.log (8 / δ') ≤ 4 * ((d : ℝ) * Real.log (8 / δ)) := by
            nlinarith
          have hdiv := div_le_div_of_nonneg_right hmul hn_pos.le
          simpa [mul_div_assoc] using hdiv
        calc Real.sqrt ((d : ℝ) * Real.log (8 / δ') / (n : ℝ))
            ≤ Real.sqrt (4 * ((d : ℝ) * Real.log (8 / δ) / (n : ℝ))) := Real.sqrt_le_sqrt h1
          _ = 2 * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hnn : 0 ≤ Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ)) := Real.sqrt_nonneg _
      linarith
    set Bad₁ : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
      {z | 16 * Real.sqrt ((d : ℝ) * Real.log (8 / δ') / (n : ℝ)) <
        ‖(n : ℝ)⁻¹ • (∑ i : Fin n,
          Real.tanh (inner ℝ θStar (θStar + z i)) • (θStar + z i)) - θStar‖}
    set Bad₂ : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
      {z | ¬ ∀ (S : Finset (Fin n)), S.Nonempty →
        ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
          ∑ i ∈ S, inner ℝ v (z i) ^ 2 ≤
            8 * (3 * (d : ℝ) + (S.card : ℝ) * (3 + Real.log ((n : ℝ) / (S.card : ℝ))) +
              Real.log (8 / δ'))}
    have hBad₁ : γn.real Bad₁ ≤ δ' / 4 :=
      symTwoGmmEmStep_at_true_concentration hd hn hδ'0 hδ'1 θStar
    have hBad₂ : γn.real Bad₂ ≤ δ' / 8 :=
      uniform_sparse_gram_gaussian_bound hn hδ'0
    have huniv : Set.univ ⊆ G ∪ (Bad₁ ∪ Bad₂) := fun z _ ↦ by
      by_cases hz : z ∈ Bad₁ ∪ Bad₂
      · exact Or.inr hz
      · refine Or.inl fun θSeq T hTraj hθ₀ ↦ ?_
        have hScore : ‖(n : ℝ)⁻¹ • (∑ i : Fin n,
              Real.tanh (inner ℝ θStar (θStar + z i)) • (θStar + z i)) - θStar‖ ≤
            16 * Real.sqrt ((d : ℝ) * Real.log (8 / δ') / (n : ℝ)) :=
          not_lt.mp fun hlt ↦ hz (Or.inl hlt)
        have hGram : ∀ (S : Finset (Fin n)), S.Nonempty →
            ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
              ∑ i ∈ S, inner ℝ v (z i) ^ 2 ≤
                8 * (3 * (d : ℝ) + (S.card : ℝ) * (3 + Real.log ((n : ℝ) / (S.card : ℝ))) +
                  Real.log (8 / δ')) := by
          by_contra hnot
          exact hz (Or.inr hnot)
        have hdet := em_unit_contraction_of_sparse_gram_and_score hd hn hδ'0 hδ'_half hn_large
          hsnr hinit hScore hGram hTraj hθ₀ T
        linarith
    have h1 : 1 ≤ γn.real G + γn.real (Bad₁ ∪ Bad₂) :=
      (probReal_univ (μ := γn)).symm.le.trans
        ((measureReal_mono huniv).trans (measureReal_union_le _ _))
    have hbad : γn.real (Bad₁ ∪ Bad₂) ≤ δ :=
      (measureReal_union_le _ _).trans (by linarith)
    linarith
  · push Not at hbig
    have hδ_gt_half : 1 / 2 < δ := by
      have hlog_lt : Real.log (1 / δ) < 1 / 2 := by nlinarith [hd_pos]
      have hlt2 : Real.log (1 / δ) < Real.log 2 := hlog_lt.trans log_two_gt_half
      have hdiv_lt : 1 / δ < 2 := (Real.log_lt_log_iff (by positivity) two_pos).mp hlt2
      rw [div_lt_iff₀ hδ₀] at hdiv_lt
      linarith
    set Bad₂ : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
      {z | ¬ ∀ (S : Finset (Fin n)), S.Nonempty →
        ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
          ∑ i ∈ S, inner ℝ v (z i) ^ 2 ≤
            8 * (3 * (d : ℝ) + (S.card : ℝ) * (3 + Real.log ((n : ℝ) / (S.card : ℝ))) +
              Real.log (8 / (1 / 2 : ℝ)))}
    have hBad₂ : γn.real Bad₂ ≤ (1 / 2 : ℝ) / 8 :=
      uniform_sparse_gram_gaussian_bound hn (by norm_num)
    have huniv : Set.univ ⊆ G ∪ Bad₂ := fun z _ ↦ by
      by_cases hz : z ∈ Bad₂
      · exact Or.inr hz
      · refine Or.inl fun θSeq T hTraj hθ₀ ↦ ?_
        have hGram : ∀ (S : Finset (Fin n)), S.Nonempty →
            ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
              ∑ i ∈ S, inner ℝ v (z i) ^ 2 ≤
                8 * (3 * (d : ℝ) + (S.card : ℝ) * (3 + Real.log ((n : ℝ) / (S.card : ℝ))) +
                  Real.log (8 / (1 / 2 : ℝ))) := by
          by_contra hnot; exact hz hnot
        have hFullGram : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
            ∑ i : Fin n, inner ℝ v (z i) ^ 2 ≤ 1000 ^ 2 * (d : ℝ) := fun v hv ↦ by
          have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          have hu := hGram Finset.univ hne v hv
          simp only [Finset.card_univ, Fintype.card_fin, div_self hn_pos.ne', Real.log_one,
            add_zero, show (8 : ℝ) / (1 / 2 : ℝ) = 16 by norm_num] at hu
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hlog16 : Real.log 16 < 3 * (d : ℝ) := by nlinarith [log_sixteen_lt_three]
          nlinarith
        exact em_unit_one_step_of_full_gram hd hn hbig hδ₀ hδ₁ hinit hFullGram hTraj hθ₀ T
    have h1 : 1 ≤ γn.real G + γn.real Bad₂ :=
      (probReal_univ (μ := γn)).symm.le.trans
        ((measureReal_mono huniv).trans (measureReal_union_le _ _))
    linarith

/-- **Finite-Sample EM Contraction for Symmetric Two-Component Isotropic Gaussian Mixtures**
(S. Balakrishnan, M. J. Wainwright, and B. Yu, *Ann. Statist.* **45** (2017), no. 1, 77–120,
Corollary 2), proved unconditionally under standard Lean axioms. -/
theorem symTwoGmm_em_local_contraction :
    ∃ η₀ > (0 : ℝ), ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (1 : ℝ),
        ∀ {d n : ℕ} {σ δ : ℝ} (θStar θ₀ : EuclideanSpace ℝ (Fin d)),
          1 ≤ d → 0 < σ → η₀ * σ ≤ ‖θStar‖ →
          ‖θ₀ - θStar‖ ≤ ‖θStar‖ / 4 →
          0 < δ → δ < 1 →
          c₁ * (d : ℝ) * Real.log (1 / δ) ≤ (n : ℝ) →
          ENNReal.ofReal (1 - δ) ≤
            (Measure.pi fun _ : Fin n ↦
              (2⁻¹ : ℝ≥0∞) •
                  multivariateGaussian θStar ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
                (2⁻¹ : ℝ≥0∞) •
                  multivariateGaussian (-θStar) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
              {x : Fin n → EuclideanSpace ℝ (Fin d) |
                ∀ (θSeq : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ),
                  (∀ t : ℕ, θSeq (t + 1) = (n : ℝ)⁻¹ • ∑ i : Fin n,
                    Real.tanh (inner ℝ (θSeq t) (x i) / σ ^ 2) • x i) →
                  θSeq 0 = θ₀ →
                  ‖θSeq T - θStar‖ ≤
                    κ ^ T * ‖θ₀ - θStar‖ +
                      c₂ * σ * Real.sqrt ((d : ℝ) * Real.log (c₃ / δ) / (n : ℝ))} := by
  refine ⟨100, by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩,
    60000, by norm_num, 33000, by norm_num, 8, by norm_num, ?_⟩
  intro d n σ δ θStar θ₀ hd hσ hsnr hinit hδ₀ hδ₁ hn_cond
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ₀).mpr hδ₁)
  have hn_pos_real : (0 : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hd_pos) hlog_pos) hn_cond
  have hn : 1 ≤ n := by
    have h0 : 0 < n := by exact_mod_cast hn_pos_real
    omega
  set G : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ (θSeq : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ),
      (∀ t : ℕ, θSeq (t + 1) = (n : ℝ)⁻¹ • ∑ i : Fin n,
        Real.tanh (inner ℝ (θSeq t) (x i) / σ ^ 2) • x i) →
      θSeq 0 = θ₀ →
      ‖θSeq T - θStar‖ ≤
        (1 / 2 : ℝ) ^ T * ‖θ₀ - θStar‖ +
          33000 * σ * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ))}
  have hG_eq : G = ⋂ T : ℕ, {x : Fin n → EuclideanSpace ℝ (Fin d) |
      ‖emIterAux σ x θ₀ T - θStar‖ ≤
        (1 / 2 : ℝ) ^ T * ‖θ₀ - θStar‖ +
          33000 * σ * Real.sqrt ((d : ℝ) * Real.log (8 / δ) / (n : ℝ))} := by
    ext x
    simp only [G, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hx T
      exact hx (emIterAux σ x θ₀) T (fun _ ↦ rfl) rfl
    · intro hx θSeq T hTraj hθ₀
      rw [emIterAux_unique hTraj hθ₀ T]
      exact hx T
  have hG_meas : MeasurableSet G := by
    rw [hG_eq]
    refine MeasurableSet.iInter fun T ↦ measurableSet_le ?_ measurable_const
    exact (((continuous_emIterAux σ θ₀ T).sub continuous_const).norm).measurable
  have hG_sign : ∀ (b : Fin n → Bool) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      (fun i ↦ if b i then x i else -x i) ∈ G ↔ x ∈ G := fun b x ↦ by
    have hstep : ∀ θ : EuclideanSpace ℝ (Fin d),
        ((n : ℝ)⁻¹ • ∑ i : Fin n,
          Real.tanh (inner ℝ θ (if b i then x i else -x i) / σ ^ 2) •
            (if b i then x i else -x i)) =
          (n : ℝ)⁻¹ • ∑ i : Fin n, Real.tanh (inner ℝ θ (x i) / σ ^ 2) • x i := fun θ ↦ by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases b i
      · simp [inner_neg_right, neg_div, Real.tanh_neg]
      · rfl
    simp only [G, Set.mem_ofPred_eq, hstep]
  rw [measure_pi_symTwoGmm_eq_gaussian θStar σ hG_meas hG_sign]
  set γn := Measure.pi fun _ : Fin n ↦
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  have hmp_aff : MeasurePreserving
      (fun (z : Fin n → EuclideanSpace ℝ (Fin d)) i ↦ θStar + σ • z i) γn
      (Measure.pi fun _ : Fin n ↦
        multivariateGaussian θStar ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    have hmp_one : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ θStar + σ • z)
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
        (multivariateGaussian θStar ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
      refine ⟨((continuous_const (y := θStar)).add (continuous_id.const_smul σ)).measurable, ?_⟩
      simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one θStar σ
    exact measurePreserving_pi _ _ fun _ ↦ hmp_one
  rw [← hmp_aff.measure_preimage hG_meas.nullMeasurableSet]
  set θStar' : EuclideanSpace ℝ (Fin d) := σ⁻¹ • θStar
  set θ₀' : EuclideanSpace ℝ (Fin d) := σ⁻¹ • θ₀
  have hsnr' : 100 ≤ ‖θStar'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ), inv_mul_eq_div,
      le_div_iff₀ hσ]
    exact hsnr
  have hinit' : ‖θ₀' - θStar'‖ ≤ ‖θStar'‖ / 4 := by
    rw [← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hinit (inv_nonneg.mpr hσ.le)
  refine (symTwoGmm_em_local_contraction_unit hd hn hδ₀ hδ₁ hn_cond θStar' θ₀' hsnr' hinit').trans
    (measure_mono fun z hz ↦ ?_)
  intro θSeq T hTraj hθ₀
  let θSeq' : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ σ⁻¹ • θSeq t
  have hTraj' : ∀ t : ℕ, θSeq' (t + 1) = (n : ℝ)⁻¹ • ∑ i : Fin n,
      Real.tanh (inner ℝ (θSeq' t) (θStar' + z i)) • (θStar' + z i) := fun t ↦ by
    dsimp only [θSeq']
    rw [hTraj t, smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have harg : inner ℝ (θSeq t) (θStar + σ • z i) / σ ^ 2 =
        inner ℝ (σ⁻¹ • θSeq t) (θStar' + z i) := by
      rw [real_inner_smul_left, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      field_simp [hσ.ne']
    rw [harg, smul_comm, smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
  have hθ₀' : θSeq' 0 = θ₀' := by dsimp [θSeq', θ₀']; rw [hθ₀]
  have hunit := hz θSeq' T hTraj' hθ₀'
  have hscale_lhs : ‖θSeq T - θStar‖ = σ * ‖θSeq' T - θStar'‖ := by
    have hEq : θSeq T - θStar = σ • (θSeq' T - θStar') := by
      dsimp only [θSeq', θStar']
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, one_smul]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
  have hscale_init : ‖θ₀ - θStar‖ = σ * ‖θ₀' - θStar'‖ := by
    have hEq : θ₀ - θStar = σ • (θ₀' - θStar') := by
      dsimp only [θ₀', θStar']
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, one_smul]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
  rw [hscale_lhs, hscale_init]
  have hmul := mul_le_mul_of_nonneg_left hunit hσ.le
  linarith

end PaperLib.Statistics
end
