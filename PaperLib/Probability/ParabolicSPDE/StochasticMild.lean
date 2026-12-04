module

public import PaperLib.Probability.ParabolicSPDE.PredictableApprox

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import PaperLib.Probability.ParabolicSPDE.StochasticLimit
import PaperLib.Probability.SPDE.StochasticPairing

/-!
# Stochastic Convolution `L^p` Limit and Universal Test-Function Pairing

Constructs the mild stochastic convolution limit `g ∈ L^p(Ω × (0, T] × ℝ^d)` of the Bessel-lifted
stopped noise `1_{(0, τ]} J_δ σ` from dyadic elementary approximations `elemStochConv`, with a
deterministic Calderón–Zygmund–BDG `L^p` bound and universal a.e.-`t` `L²(P)` test-function pairing
against `Φ_{δ, ε, ψ}`.

## Main declarations

* `ProbabilityTheory.exists_stochasticConvol_lp_and_pairing`
-/

@[expose] public section

open MeasureTheory Filter Finset Topology TauCeti
open PaperLib.Probability
open scoped NNReal ENNReal Real Convolution Laplacian

namespace ProbabilityTheory

section StochasticMildLimit

variable {d : ℕ} {Ω : Type*}

/-- Helper: given any `η > 0`, construct a single smoothed dyadic spatial elementary approximation
tuple `(ε₀, L, m, K, h, S, a)` for `1_{(0, τ]} J_δ σ` with time-mesh refined so that both
`T / 2^m ≤ ε₀` and `(L * (T / 2^m))^p * T^(p/2) ≤ min 1 η`. -/
private theorem exists_dyadic_elemApprox_step
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    {T : ℝ≥0} (hT : 0 < T) {p δ : ℝ} (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      IsCylindricalWienerIntegral ℱ P T β (fun r ω k => ∫ x, σ r ω k x * φ x) (I φ))
    (hσ_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ r ≤ T, ∀ ω, ∀ k : ℕ, Integrable (fun x => σ r ω k x * φ x) volume)
    (hG_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hG_sec : ∀ r ω k, AEStronglyMeasurable (besselPotentialOp δ (σ r ω k)) volume)
    (hG_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
      ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ⊤)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
        Integrable (fun y => besselKernel δ (x - y) * σ r ω k y) volume)
    {η : ℝ} (hη : 0 < η) :
    let F : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun r ω k x =>
      (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun r => besselPotentialOp δ (σ r ω k) x) r
    ∃ (ε₀ L : ℝ) (m K : ℕ) (h : ℝ) (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ),
      0 < ε₀ ∧ ε₀ ≤ η ∧ 0 < L ∧ 0 < h ∧
      (∀ j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m j)] (fun ω => a j ω k α)) ∧
      (∃ M : ℝ, ∀ j ω k α, |a j ω k α| ≤ M) ∧ (T : ℝ) / (2 : ℝ) ^ m ≤ ε₀ ∧
      (L * ((T : ℝ) / (2 : ℝ) ^ m)) ^ p * (T : ℝ) ^ (p / 2) ≤ min 1 η ∧
      (∀ a' b' : ℝ, ε₀ ≤ a' → ε₀ ≤ b' → |b' - a'| ≤ ε₀ → ∫ z : EuclideanSpace ℝ (Fin d),
          |stochasticHalfKernel d b' z - stochasticHalfKernel d a' z| ≤ L * |b' - a'|) ∧
      (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖(heatKernel ε₀ ⋆ F r ω k) y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
          ∂volume ∂nnvolume ∂P < ENNReal.ofReal η) ∧
      (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a r ω k y -
          F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P < ENNReal.ofReal η) := by
  intro F
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hp0 : 0 < p := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  have hF_prop := fun k => stopped_besselPotential_lp_props hp hτ hτT hG_joint hG_sec hG_fin k
  have hF_fin_all : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖F r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) hG_fin
    have hsub : Set.Ioc (0 : ℝ≥0) (τ ω) ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_right (hτT ω)
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r => ?_
    by_cases hrτ : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
    · simp only [Set.indicator_of_mem hrτ, Set.indicator_of_mem (hsub hrτ), F]
    · by_cases hrT : r ∈ Set.Ioc (0 : ℝ≥0) T
      · simp only [Set.indicator_of_mem hrT, Set.indicator_of_notMem hrτ, F, eNorm_zero,
          ENNReal.zero_rpow_of_pos two_pos, tsum_zero, ENNReal.zero_rpow_of_pos hp2_pos,
          lintegral_zero]
      · simp only [Set.indicator_of_notMem hrT, Set.indicator_of_notMem hrτ]
  obtain ⟨ε₀, hε₀, hε₀_le, hsm_lt⟩ := exists_heatKernel_conv_ell2_sub_lt hp hF_prop hF_fin_all hη
  obtain ⟨L, hL, hLip⟩ := exists_integral_abs_stochasticHalfKernel_sub_time_le d hε₀
  obtain ⟨m₀, K, h, S, a₀, hh, ha₀_sm, ha₀_bdd, happ_lt⟩ :=
    exists_spatialElemField_approx_stopped_besselPotential hT hp hδ0 hδ1 hτ hτT hβ hβ_cont
      hI hσ_loc hG_joint hG_sec hG_fin hσ_ae hη
  set θ : ℝ := min ε₀ ((min 1 η / (T : ℝ) ^ (p / 2)) ^ (1 / p) / L)
  have hθ_pos : 0 < θ := by
    have hmin_pos : 0 < min 1 η := lt_min zero_lt_one hη
    exact lt_min hε₀ (by positivity)
  obtain ⟨r, hr⟩ := exists_nat_gt ((T : ℝ) / θ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_trans (by positivity) hr
  have hdt_le : (T : ℝ) / (2 : ℝ) ^ (m₀ + r) ≤ θ := by
    have h2r : (r : ℝ) ≤ (2 : ℝ) ^ (m₀ + r) := by
      calc (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
        _ ≤ (2 : ℝ) ^ (m₀ + r) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left r m₀)
    have h1 : (T : ℝ) / (2 : ℝ) ^ (m₀ + r) ≤ (T : ℝ) / (r : ℝ) :=
      div_le_div_of_nonneg_left hT_pos.le hr_pos h2r
    have h2 : (T : ℝ) / (r : ℝ) ≤ θ := (div_le_iff₀ hr_pos).mpr
      (((div_lt_iff₀ hθ_pos).mp hr).le.trans_eq (mul_comm _ _))
    exact h1.trans h2
  let a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ := fun j ω k α => a₀ (j / 2 ^ r) ω k α
  have ha_sm (j k : ℕ) (α : Fin d → ℤ) :
      StronglyMeasurable[ℱ (dyadicTimeGrid T (m₀ + r) j)] (fun ω => a j ω k α) :=
    (ha₀_sm (j / 2 ^ r) k α).mono (ℱ.mono (dyadicTimeGrid_div_le T m₀ r j))
  obtain ⟨Ma, hMa⟩ := ha₀_bdd
  have hmesh : (T : ℝ) / (2 : ℝ) ^ (m₀ + r) ≤ ε₀ := hdt_le.trans (min_le_left _ _)
  have hdisc : (L * ((T : ℝ) / (2 : ℝ) ^ (m₀ + r))) ^ p * (T : ℝ) ^ (p / 2) ≤ min 1 η := by
    have hmin_pos : 0 < min 1 η := lt_min zero_lt_one hη
    have hLdt : L * ((T : ℝ) / (2 : ℝ) ^ (m₀ + r)) ≤ (min 1 η / (T : ℝ) ^ (p / 2)) ^ (1 / p) := by
      calc L * ((T : ℝ) / (2 : ℝ) ^ (m₀ + r)) ≤ L * ((min 1 η / (T : ℝ) ^ (p / 2)) ^ (1 / p) / L) :=
            mul_le_mul_of_nonneg_left (hdt_le.trans (min_le_right _ _)) hL.le
        _ = (min 1 η / (T : ℝ) ^ (p / 2)) ^ (1 / p) := mul_div_cancel₀ _ hL.ne'
    have hpow : (L * ((T : ℝ) / (2 : ℝ) ^ (m₀ + r))) ^ p ≤ min 1 η / (T : ℝ) ^ (p / 2) := by
      calc (L * ((T : ℝ) / (2 : ℝ) ^ (m₀ + r))) ^ p
          ≤ ((min 1 η / (T : ℝ) ^ (p / 2)) ^ (1 / p)) ^ p :=
            Real.rpow_le_rpow (by positivity) hLdt hp0.le
        _ = min 1 η / (T : ℝ) ^ (p / 2) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have href := spatialElemField_dyadic_refine T m₀ r K h S a₀
  refine ⟨ε₀, L, m₀ + r, K, h, S, a, hε₀, hε₀_le, hL, hh, ha_sm,
    ⟨Ma, fun j ω k α => hMa (j / 2 ^ r) ω k α⟩, hmesh, hdisc, hLip, hsm_lt, ?_⟩
  simpa only [a, href] using happ_lt

/-- Helper: `L^p(Ω × (0, T] × ℝ^d; ℓ²)` bound on the difference of heat-smoothed fields
`K_{ε₁} ⋆ H₁ - K_{ε₂} ⋆ H₂` in terms of approximation and smoothing errors against a target `F`. -/
private theorem lintegral_heatKernel_conv_ell2_sub_bound
    {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {T : ℝ≥0} {p ε₁ ε₂ η₁ η₂ : ℝ} (hp : 2 ≤ p) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) {F H₁ H₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_j : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hF_s : ∀ r ω k, AEStronglyMeasurable (F r ω k) volume)
    (hH₁_sm : ∀ k, StronglyMeasurable (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      H₁ q.1.2 q.1.1 k q.2))
    (hH₂_sm : ∀ k, StronglyMeasurable (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      H₂ q.1.2 q.1.1 k q.2))
    (hsm₁ : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ F r ω k) y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ENNReal.ofReal η₁)
    (hsm₂ : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖(heatKernel ε₂ ⋆ F r ω k) y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ENNReal.ofReal η₂)
    (happ₁ : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖H₁ r ω k y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P <
        ENNReal.ofReal η₁)
    (happ₂ : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖H₂ r ω k y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P <
        ENNReal.ofReal η₂)
    (hae_lp : ∀ᵐ p' : Ω × ℝ≥0 ∂(P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))),
      (∀ k : ℕ, ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖F p'.2 p'.1 k x‖ₑ ^ p ∂volume < ⊤) ∧
      (∀ k : ℕ, ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖H₁ p'.2 p'.1 k x‖ₑ ^ p ∂volume < ⊤) ∧
      (∀ k : ℕ, ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖H₂ p'.2 p'.1 k x‖ₑ ^ p ∂volume < ⊤)) :
    ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ r ω k) y - (heatKernel ε₂ ⋆ H₂ r ω k) y‖ₑ ^ (2 : ℝ)) ^
        (p / 2) ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 * p + 1) * (η₁ + η₂)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let μAll : Measure ((Ω × ℝ≥0) × E) := (P.prod μT).prod volume
  have hqm := quasiMeasurePreserving_swap_assoc (d := d) (P := P) (μ := μT) Measure.restrict_le_self
  have hH₁_sec (r : ℝ≥0) (ω : Ω) (k : ℕ) : AEStronglyMeasurable (H₁ r ω k) volume :=
    ((hH₁_sm k).comp_measurable
      ((measurable_const (a := (ω, r))).prodMk measurable_id)).aestronglyMeasurable
  have hH₂_sec (r : ℝ≥0) (ω : Ω) (k : ℕ) : AEStronglyMeasurable (H₂ r ω k) volume :=
    ((hH₂_sm k).comp_measurable
      ((measurable_const (a := (ω, r))).prodMk measurable_id)).aestronglyMeasurable
  have hK_H1 (k : ℕ) : AEStronglyMeasurable (fun q : (Ω × ℝ≥0) × E =>
      (heatKernel ε₁ ⋆ H₁ q.1.2 q.1.1 k) q.2) μAll :=
    aestronglyMeasurable_heatKernel_conv_joint (P := P) (T := T) ε₁ (F := fun r ω x => H₁ r ω k x)
      ((hH₁_sm k).comp_measurable
        (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))).aestronglyMeasurable
  have hK_H2 (k : ℕ) : AEStronglyMeasurable (fun q : (Ω × ℝ≥0) × E =>
      (heatKernel ε₂ ⋆ H₂ q.1.2 q.1.1 k) q.2) μAll :=
    aestronglyMeasurable_heatKernel_conv_joint (P := P) (T := T) ε₂ (F := fun r ω x => H₂ r ω k x)
      ((hH₂_sm k).comp_measurable
        (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))).aestronglyMeasurable
  have hm_mid : AEMeasurable (fun q : (Ω × ℝ≥0) × E =>
      (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ q.1.2 q.1.1 k) q.2 -
        (heatKernel ε₂ ⋆ H₂ q.1.2 q.1.1 k) q.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) μAll :=
    (AEMeasurable.tsum fun k => ((hK_H1 k).sub (hK_H2 k)).eNorm.pow_const (2 : ℝ)).pow_const _
  rw [← lintegral_prod _ hm_mid.lintegral_prod_right']
  have hslice : ∀ᵐ p' : Ω × ℝ≥0 ∂(P.prod μT),
      (∫⁻ y : E, (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ p'.2 p'.1 k) y -
          (heatKernel ε₂ ⋆ H₂ p'.2 p'.1 k) y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 * p)) *
        ((∫⁻ y : E, (∑' k : ℕ, ‖H₁ p'.2 p'.1 k y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume) +
          (∫⁻ y : E, (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y‖ₑ ^
            (2 : ℝ)) ^ (p / 2) ∂volume) +
          (∫⁻ y : E, (∑' k : ℕ, ‖H₂ p'.2 p'.1 k y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^
            (p / 2) ∂volume) +
          (∫⁻ y : E, (∑' k : ℕ, ‖(heatKernel ε₂ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y‖ₑ ^
            (2 : ℝ)) ^ (p / 2) ∂volume)) := by
    filter_upwards [hae_lp] with p' ⟨hFp, hHp1, hHp2⟩
    have hdecomp (k : ℕ) (y : E) :
        (heatKernel ε₁ ⋆ H₁ p'.2 p'.1 k) y - (heatKernel ε₂ ⋆ H₂ p'.2 p'.1 k) y =
        ((heatKernel ε₁ ⋆ (H₁ p'.2 p'.1 k - F p'.2 p'.1 k)) y +
          ((heatKernel ε₁ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y)) -
        ((heatKernel ε₂ ⋆ (H₂ p'.2 p'.1 k - F p'.2 p'.1 k)) y +
          ((heatKernel ε₂ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y)) := by
      have hc1 := heatKernel_conv_sub_eq hp1 hε₁ (hH₁_sec p'.2 p'.1 k) (hF_s p'.2 p'.1 k)
        (hHp1 k) (hFp k) y
      have hc2 := heatKernel_conv_sub_eq hp1 hε₂ (hH₂_sec p'.2 p'.1 k) (hF_s p'.2 p'.1 k)
        (hHp2 k) (hFp k) y
      linarith
    have hpt (y : E) : (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ p'.2 p'.1 k) y -
          (heatKernel ε₂ ⋆ H₂ p'.2 p'.1 k) y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (3 * p)) *
          ((∑' k : ℕ, ‖(heatKernel ε₁ ⋆ (H₁ p'.2 p'.1 k - F p'.2 p'.1 k)) y‖ₑ ^ (2 : ℝ)) ^ (p / 2) +
            (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) +
            ((∑' k : ℕ, ‖(heatKernel ε₂ ⋆ (H₂ p'.2 p'.1 k - F p'.2 p'.1 k)) y‖ₑ ^ (2 : ℝ)) ^
              (p / 2) +
            (∑' k : ℕ, ‖(heatKernel ε₂ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^
              (p / 2))) := by
      simp_rw [hdecomp]
      refine (tsum_sub_enorm_sq_rpow_le hp0.le _ _).trans ?_
      have h1 := tsum_add_enorm_sq_rpow_le hp0.le
        (fun k => (heatKernel ε₁ ⋆ (H₁ p'.2 p'.1 k - F p'.2 p'.1 k)) y)
        (fun k => (heatKernel ε₁ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y)
      have h2 := tsum_add_enorm_sq_rpow_le hp0.le
        (fun k => (heatKernel ε₂ ⋆ (H₂ p'.2 p'.1 k - F p'.2 p'.1 k)) y)
        (fun k => (heatKernel ε₂ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y)
      refine (mul_le_mul_right (add_le_add h1 h2) _).trans_eq ?_
      rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add zero_lt_two, show 3 * p / 2 + 3 * p / 2 = 3 * p by ring]
    have hconv_am (ε : ℝ) {f : E → ℝ} (hf : AEStronglyMeasurable f volume) :
        AEStronglyMeasurable (heatKernel ε ⋆ f) volume := by
      have heq : (heatKernel ε ⋆ f) = fun x => ∫ y : E, heatKernel ε (x - y) * f y := by
        ext x; rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
      rw [heq]
      exact (((contDiff_heatKernel (k := ⊤) ε).continuous.comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).integral_prod_right'
    have hm_s1 : AEMeasurable (fun y : E =>
        (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ (H₁ p'.2 p'.1 k - F p'.2 p'.1 k)) y‖ₑ ^ (2 : ℝ)) ^
          (p / 2)) volume :=
      (AEMeasurable.tsum fun k => (hconv_am ε₁
        ((hH₁_sec p'.2 p'.1 k).sub (hF_s p'.2 p'.1 k))).eNorm.pow_const (2 : ℝ)).pow_const _
    have hm_f1 : AEMeasurable (fun y : E =>
        (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^
          (p / 2)) volume :=
      (AEMeasurable.tsum fun k => ((hconv_am ε₁
        (hF_s p'.2 p'.1 k)).sub (hF_s p'.2 p'.1 k)).eNorm.pow_const (2 : ℝ)).pow_const _
    have hm_s2 : AEMeasurable (fun y : E =>
        (∑' k : ℕ, ‖(heatKernel ε₂ ⋆ (H₂ p'.2 p'.1 k - F p'.2 p'.1 k)) y‖ₑ ^ (2 : ℝ)) ^
          (p / 2)) volume :=
      (AEMeasurable.tsum fun k => (hconv_am ε₂
        ((hH₂_sec p'.2 p'.1 k).sub (hF_s p'.2 p'.1 k))).eNorm.pow_const (2 : ℝ)).pow_const _
    have hm_1 : AEMeasurable (fun y : E =>
        (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ (H₁ p'.2 p'.1 k - F p'.2 p'.1 k)) y‖ₑ ^ (2 : ℝ)) ^ (p / 2) +
        (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^
          (p / 2)) volume := hm_s1.add hm_f1
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left' hm_1, lintegral_add_left' hm_s1, lintegral_add_left' hm_s2]
    refine mul_le_mul_right ?_ _
    have hc1 := lintegral_heatKernel_conv_ell2_rpow_le hε₁ hp
      (fun k => (hH₁_sec p'.2 p'.1 k).sub (hF_s p'.2 p'.1 k))
    have hc2 := lintegral_heatKernel_conv_ell2_rpow_le hε₂ hp
      (fun k => (hH₂_sec p'.2 p'.1 k).sub (hF_s p'.2 p'.1 k))
    rw [← add_assoc]
    exact add_le_add (add_le_add (add_le_add hc1 le_rfl) hc2) le_rfl
  have hm_app1 : AEMeasurable (fun p' : Ω × ℝ≥0 =>
      ∫⁻ y : E, (∑' k : ℕ, ‖H₁ p'.2 p'.1 k y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^
        (p / 2) ∂volume) (P.prod μT) :=
    ((AEMeasurable.tsum fun k => ((hH₁_sm k).aestronglyMeasurable.sub
      ((hF_j k).comp_quasiMeasurePreserving hqm)).eNorm.pow_const (2 : ℝ)).pow_const _
      ).lintegral_prod_right'
  have hm_app2 : AEMeasurable (fun p' : Ω × ℝ≥0 =>
      ∫⁻ y : E, (∑' k : ℕ, ‖H₂ p'.2 p'.1 k y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^
        (p / 2) ∂volume) (P.prod μT) :=
    ((AEMeasurable.tsum fun k => ((hH₂_sm k).aestronglyMeasurable.sub
      ((hF_j k).comp_quasiMeasurePreserving hqm)).eNorm.pow_const (2 : ℝ)).pow_const _
      ).lintegral_prod_right'
  have hm_sm1 : AEMeasurable (fun p' : Ω × ℝ≥0 =>
      ∫⁻ y : E, (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y‖ₑ ^
        (2 : ℝ)) ^ (p / 2) ∂volume) (P.prod μT) :=
    ((AEMeasurable.tsum fun k => ((aestronglyMeasurable_heatKernel_conv_joint (P := P) (T := T) ε₁
        (F := fun r ω x => F r ω k x) (hF_j k)).sub
        ((hF_j k).comp_quasiMeasurePreserving hqm)).eNorm.pow_const (2 : ℝ)).pow_const _
      ).lintegral_prod_right'
  have hm_sm2 : AEMeasurable (fun p' : Ω × ℝ≥0 =>
      ∫⁻ y : E, (∑' k : ℕ, ‖(heatKernel ε₂ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y‖ₑ ^
        (2 : ℝ)) ^ (p / 2) ∂volume) (P.prod μT) :=
    ((AEMeasurable.tsum fun k => ((aestronglyMeasurable_heatKernel_conv_joint (P := P) (T := T) ε₂
        (F := fun r ω x => F r ω k x) (hF_j k)).sub
        ((hF_j k).comp_quasiMeasurePreserving hqm)).eNorm.pow_const (2 : ℝ)).pow_const _
      ).lintegral_prod_right'
  have hm_12 : AEMeasurable (fun p' : Ω × ℝ≥0 =>
      (∫⁻ y : E, (∑' k : ℕ, ‖H₁ p'.2 p'.1 k y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume) +
      (∫⁻ y : E, (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^
        (p / 2) ∂volume)) (P.prod μT) := hm_app1.add hm_sm1
  have hm_123 : AEMeasurable (fun p' : Ω × ℝ≥0 =>
      ((∫⁻ y : E, (∑' k : ℕ, ‖H₁ p'.2 p'.1 k y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume) +
      (∫⁻ y : E, (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ F p'.2 p'.1 k) y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^
        (p / 2) ∂volume)) +
      (∫⁻ y : E, (∑' k : ℕ, ‖H₂ p'.2 p'.1 k y - F p'.2 p'.1 k y‖ₑ ^ (2 : ℝ)) ^
        (p / 2) ∂volume)) (P.prod μT) := hm_12.add hm_app2
  refine (lintegral_mono_ae hslice).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left' hm_123, lintegral_add_left' hm_12, lintegral_add_left' hm_app1,
    lintegral_prod _ hm_app1, lintegral_prod _ hm_sm1,
    lintegral_prod _ hm_app2, lintegral_prod _ hm_sm2]
  calc ENNReal.ofReal ((2 : ℝ) ^ (3 * p)) * _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 * p)) *
          (ENNReal.ofReal η₁ + ENNReal.ofReal η₁ + ENNReal.ofReal η₂ + ENNReal.ofReal η₂) :=
        mul_le_mul_right (add_le_add (add_le_add (add_le_add happ₁.le hsm₁.le) happ₂.le) hsm₂.le) _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (3 * p + 1) * (η₁ + η₂)) := by
        rw [← ENNReal.ofReal_add hη₁.le hη₁.le, ← ENNReal.ofReal_add (by positivity) hη₂.le,
          ← ENNReal.ofReal_add (by positivity) hη₂.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring

/-- Helper: pairwise `L^p(Ω × (0, T] × ℝ^d)` Cauchy estimate for two smoothed dyadic spatial
elementary convolutions approximating the same target field `F`. -/
private theorem elemStochConv_sub_lp_bound
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    {T : ℝ≥0} (hT : 0 < T) {p C_sq M_F : ℝ} (hp : 2 ≤ p) (hCsq_pos : 0 < C_sq) (hMF_pos : 0 < M_F)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    (hSq : ∀ {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}, (∀ k, AEStronglyMeasurable (H k) volume) →
      ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), eStochasticSquareOp d (T : ℝ) H z ^ p ≤
        ENNReal.ofReal (C_sq * ((T : ℝ) ^ (p / 2) + 1)) *
          ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), seqL2ENorm H z ^ p)
    {F : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hF_j : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hF_s : ∀ r ω k, AEStronglyMeasurable (F r ω k) volume)
    {ε₁ ε₂ L₁ L₂ h₁ h₂ η₁ η₂ : ℝ} {m₁ m₂ K₁ K₂ : ℕ}
    {S₁ S₂ : Finset (Fin d → ℤ)} {a₁ a₂ : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₁_le : η₁ ≤ 1) (hη₂_le : η₂ ≤ 1)
    (ha₁_sm : ∀ j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m₁ j)] (fun ω => a₁ j ω k α))
    (ha₂_sm : ∀ j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m₂ j)] (fun ω => a₂ j ω k α))
    (ha₁_bdd : ∃ M : ℝ, ∀ j ω k α, |a₁ j ω k α| ≤ M)
    (ha₂_bdd : ∃ M : ℝ, ∀ j ω k α, |a₂ j ω k α| ≤ M)
    (hmesh₁ : (T : ℝ) / (2 : ℝ) ^ m₁ ≤ ε₁) (hmesh₂ : (T : ℝ) / (2 : ℝ) ^ m₂ ≤ ε₂)
    (hdisc₁ : (L₁ * ((T : ℝ) / (2 : ℝ) ^ m₁)) ^ p * (T : ℝ) ^ (p / 2) ≤ min 1 η₁)
    (hdisc₂ : (L₂ * ((T : ℝ) / (2 : ℝ) ^ m₂)) ^ p * (T : ℝ) ^ (p / 2) ≤ min 1 η₂)
    (hLip₁ : ∀ a' b' : ℝ, ε₁ ≤ a' → ε₁ ≤ b' → |b' - a'| ≤ ε₁ → ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticHalfKernel d b' z - stochasticHalfKernel d a' z| ≤ L₁ * |b' - a'|)
    (hLip₂ : ∀ a' b' : ℝ, ε₂ ≤ a' → ε₂ ≤ b' → |b' - a'| ≤ ε₂ → ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticHalfKernel d b' z - stochasticHalfKernel d a' z| ≤ L₂ * |b' - a'|)
    (hH₁_sm : ∀ k, StronglyMeasurable (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      spatialElemField (dyadicTimeGrid T m₁) (2 ^ m₁) K₁ h₁ S₁ a₁ q.1.2 q.1.1 k q.2))
    (hH₂_sm : ∀ k, StronglyMeasurable (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      spatialElemField (dyadicTimeGrid T m₂) (2 ^ m₂) K₂ h₂ S₂ a₂ q.1.2 q.1.1 k q.2))
    (hH₁_norm : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T m₁) (2 ^ m₁) K₁ h₁ S₁ a₁ r ω k y‖ₑ ^
        (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal η₁ + ENNReal.ofReal M_F))
    (hH₂_norm : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T m₂) (2 ^ m₂) K₂ h₂ S₂ a₂ r ω k y‖ₑ ^
        (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal η₂ + ENNReal.ofReal M_F))
    (hsm₁ : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ F r ω k) y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ENNReal.ofReal η₁)
    (hsm₂ : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖(heatKernel ε₂ ⋆ F r ω k) y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ENNReal.ofReal η₂)
    (happ₁ : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T m₁) (2 ^ m₁) K₁ h₁ S₁ a₁ r ω k y -
        F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P < ENNReal.ofReal η₁)
    (happ₂ : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T m₂) (2 ^ m₂) K₂ h₂ S₂ a₂ r ω k y -
        F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P < ENNReal.ofReal η₂)
    (hae_lp : ∀ᵐ p' : Ω × ℝ≥0 ∂(P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))),
      (∀ k : ℕ, ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖F p'.2 p'.1 k x‖ₑ ^ p ∂volume < ⊤) ∧
      (∀ k : ℕ, ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖spatialElemField (dyadicTimeGrid T m₁) (2 ^ m₁) K₁ h₁ S₁ a₁ p'.2 p'.1 k x‖ₑ ^ p
          ∂volume < ⊤) ∧
      (∀ k : ℕ, ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖spatialElemField (dyadicTimeGrid T m₂) (2 ^ m₂) K₂ h₂ S₂ a₂ p'.2 p'.1 k x‖ₑ ^ p
          ∂volume < ⊤)) :
    ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖elemStochConv d β T m₁ K₁ h₁ S₁ a₁ ε₁ t ω x -
          elemStochConv d β T m₂ K₂ h₂ S₂ a₂ ε₂ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2) * ((2 : ℝ) ^ (3 * p / 2) * (1 + M_F) +
          C_sq * ((T : ℝ) ^ (p / 2) + 1) * (2 : ℝ) ^ (3 * p + 1)) * (η₁ + η₂)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hp0 : 0 < p := by linarith
  have hsub := lintegral_enorm_elemStochConv_sub_rpow_le (K₁ := K₁) (K₂ := K₂) (S₁ := S₁)
    (S₂ := S₂) hT hβ hβ_cont hp hε₁ hε₂ hL₁ hL₂ hh₁ hh₂
    hSq ha₁_sm ha₂_sm ha₁_bdd ha₂_bdd hmesh₁ hmesh₂ hLip₁ hLip₂
  have hdisc_bd1 : ENNReal.ofReal ((L₁ * ((T : ℝ) / (2 : ℝ) ^ m₁)) ^ p * (T : ℝ) ^ (p / 2)) *
          ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
            (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T m₁) (2 ^ m₁) K₁ h₁ S₁ a₁ r ω k y‖ₑ ^
              (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P ≤
        ENNReal.ofReal (η₁ * ((2 : ℝ) ^ (3 * p / 2) * (1 + M_F))) := by
    calc _ ≤ ENNReal.ofReal η₁ *
            (ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal 1 + ENNReal.ofReal M_F)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (hdisc₁.trans (min_le_right _ _))) (hH₁_norm.trans
              (mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal hη₁_le) le_rfl) _))
      _ = ENNReal.ofReal (η₁ * ((2 : ℝ) ^ (3 * p / 2) * (1 + M_F))) := by
          rw [← ENNReal.ofReal_add zero_le_one hMF_pos.le,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hη₁.le]
  have hdisc_bd2 : ENNReal.ofReal ((L₂ * ((T : ℝ) / (2 : ℝ) ^ m₂)) ^ p * (T : ℝ) ^ (p / 2)) *
          ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
            (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T m₂) (2 ^ m₂) K₂ h₂ S₂ a₂ r ω k y‖ₑ ^
              (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P ≤
        ENNReal.ofReal (η₂ * ((2 : ℝ) ^ (3 * p / 2) * (1 + M_F))) := by
    calc _ ≤ ENNReal.ofReal η₂ *
            (ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal 1 + ENNReal.ofReal M_F)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (hdisc₂.trans (min_le_right _ _))) (hH₂_norm.trans
              (mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal hη₂_le) le_rfl) _))
      _ = ENNReal.ofReal (η₂ * ((2 : ℝ) ^ (3 * p / 2) * (1 + M_F))) := by
          rw [← ENNReal.ofReal_add zero_le_one hMF_pos.le,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hη₂.le]
  have hmid := lintegral_heatKernel_conv_ell2_sub_bound hp hε₁ hε₂ hη₁ hη₂ hF_j hF_s
    hH₁_sm hH₂_sm hsm₁ hsm₂ happ₁ happ₂ hae_lp
  refine hsub.trans ?_
  calc ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2)) * _
      ≤ ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2)) *
          (ENNReal.ofReal (η₁ * ((2 : ℝ) ^ (3 * p / 2) * (1 + M_F))) +
            ENNReal.ofReal (C_sq * ((T : ℝ) ^ (p / 2) + 1)) *
              ENNReal.ofReal ((2 : ℝ) ^ (3 * p + 1) * (η₁ + η₂)) +
            ENNReal.ofReal (η₂ * ((2 : ℝ) ^ (3 * p / 2) * (1 + M_F)))) :=
        mul_le_mul_right (add_le_add (add_le_add hdisc_bd1 (mul_le_mul_right hmid _)) hdisc_bd2) _
    _ = ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2) * ((2 : ℝ) ^ (3 * p / 2) * (1 + M_F) +
            C_sq * ((T : ℝ) ^ (p / 2) + 1) * (2 : ℝ) ^ (3 * p + 1)) * (η₁ + η₂)) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by have := bdgConst_pos p; positivity)]
        congr 1; ring

/-- Helper: given a Cauchy sequence `U : ℕ → (Ω × ℝ≥0) × E → ℝ` in `L^p(P × μT × volume)` with
uniform norm bound `≤ C * (η n + I_F)` and pairwise difference bound `≤ D * (η n₁ + η n₂)`, extract
a jointly `StronglyMeasurable` limit `g`, its `L^p` norm bound `≤ C * I_F`, and a strictly
increasing subsequence `φ` converging in `L^p(P × volume)` at a.e. `t ∈ (0, T]`. -/
private theorem exists_lp_limit_and_ae_time_conv
    {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {T : ℝ≥0} {p C D : ℝ} {I_F : ℝ≥0∞} {η : ℕ → ℝ} (hp : 1 ≤ p) (hD_pos : 0 < D) (hIF_fin : I_F < ⊤)
    (hη_pos : ∀ n, 0 < η n) (hη_anti : Antitone η) (hη_lim : Tendsto η atTop (𝓝 0))
    {U : ℕ → (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) → ℝ} (hU_sm : ∀ n, StronglyMeasurable (U n))
    (hU_lp_bd : ∀ n, ∫⁻ z, ‖U n z‖ₑ ^ p
      ∂((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (η n) + I_F))
    (hU_sub_bd : ∀ n₁ n₂, ∫⁻ z, ‖U n₁ z - U n₂ z‖ₑ ^ p
      ∂((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume) ≤
        ENNReal.ofReal (D * (η n₁ + η n₂))) :
    ∃ (g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      StronglyMeasurable (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => g q.1.2 q.1.1 q.2) ∧
      (∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖g t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P ≤ ENNReal.ofReal C * I_F) ∧
      ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)), t ∈ Set.Ioc (0 : ℝ≥0) T ∧
        (∫⁻ ω, ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g t ω x‖ₑ ^ p ∂volume ∂P < ⊤) ∧
        (∀ k : ℕ, ∫⁻ ω, ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖U (φ k) ((ω, t), x)‖ₑ ^ p ∂volume ∂P < ⊤) ∧
        Tendsto (fun k => ∫⁻ ω, ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖g t ω x - U (φ k) ((ω, t), x)‖ₑ ^ p ∂volume ∂P) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let μAll : Measure ((Ω × ℝ≥0) × E) := (P.prod μT).prod volume
  have hp0 : 0 < p := by linarith
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq1 : 1 ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hq1⟩
  have hU_memLp (n : ℕ) : MemLp (U n) (ENNReal.ofReal p) μAll := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
      (hU_sm n).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      ((hU_lp_bd n).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hIF_fin⟩))).ne
  let uLp : ℕ → Lp ℝ (ENNReal.ofReal p) μAll := fun n => (hU_memLp n).toLp (U n)
  have hcauchy : CauchySeq uLp := by
    have hdist_le (n₁ n₂ : ℕ) : dist (uLp n₁) (uLp n₂) ≤ (D * (η n₁ + η n₂)) ^ (1 / p) := by
      have hpos : 0 < D * (η n₁ + η n₂) := by have := hη_pos n₁; have := hη_pos n₂; positivity
      have hed : edist (uLp n₁) (uLp n₂) ≤ ENNReal.ofReal ((D * (η n₁ + η n₂)) ^ (1 / p)) := by
        rw [Lp.edist_def]
        have hcongr : eLpNorm ((uLp n₁ : (Ω × ℝ≥0) × E → ℝ) - (uLp n₂ : (Ω × ℝ≥0) × E → ℝ))
            (ENNReal.ofReal p) μAll = eLpNorm (U n₁ - U n₂) (ENNReal.ofReal p) μAll := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [(hU_memLp n₁).coeFn_toLp, (hU_memLp n₂).coeFn_toLp] with z h1 h2
          simp only [Pi.sub_apply]
          rw [h1, h2]
        rw [hcongr, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
          ((hU_sm n₁).sub (hU_sm n₂)).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
        calc (∫⁻ z, ‖U n₁ z - U n₂ z‖ₑ ^ p ∂μAll) ^ (1 / p)
            ≤ (ENNReal.ofReal (D * (η n₁ + η n₂))) ^ (1 / p) :=
              ENNReal.rpow_le_rpow (hU_sub_bd n₁ n₂) (by positivity)
          _ = ENNReal.ofReal ((D * (η n₁ + η n₂)) ^ (1 / p)) := ENNReal.ofReal_rpow_of_pos hpos
      rw [dist_edist]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    rw [Metric.cauchySeq_iff]
    intro ε' hε'
    have hlim_rhs : Tendsto (fun n => (D * (η n + η n)) ^ (1 / p)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => D * (η n + η n)) atTop (𝓝 0) := by
        simpa using (hη_lim.add hη_lim).const_mul D
      simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hp0).ne'] using
        (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto.comp h1
    obtain ⟨N, hN⟩ := (hlim_rhs.eventually (gt_mem_nhds hε')).exists
    refine ⟨N, fun n₁ hn₁ n₂ hn₂ => ?_⟩
    calc dist (uLp n₁) (uLp n₂) ≤ (D * (η n₁ + η n₂)) ^ (1 / p) := hdist_le n₁ n₂
      _ ≤ (D * (η N + η N)) ^ (1 / p) :=
          Real.rpow_le_rpow (by have := hη_pos n₁; have := hη_pos n₂; positivity)
            (mul_le_mul_of_nonneg_left (add_le_add (hη_anti hn₁) (hη_anti hn₂)) hD_pos.le)
            (by positivity)
      _ < ε' := hN
  obtain ⟨gLp, hgLp⟩ := cauchySeq_tendsto_of_complete hcauchy
  let g' : (Ω × ℝ≥0) × E → ℝ := (Lp.aestronglyMeasurable gLp).mk gLp
  have hg'_sm : StronglyMeasurable g' := (Lp.aestronglyMeasurable gLp).stronglyMeasurable_mk
  have hg'_ae : (gLp : (Ω × ℝ≥0) × E → ℝ) =ᵐ[μAll] g' := (Lp.aestronglyMeasurable gLp).ae_eq_mk
  let g : ℝ≥0 → Ω → E → ℝ := fun t ω x => g' ((ω, t), x)
  have hconv_lp : Tendsto (fun n => ∫⁻ z, ‖U n z - g' z‖ₑ ^ p ∂μAll) atTop (𝓝 0) := by
    have hed : Tendsto (fun n => edist (uLp n) gLp) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ← edist_dist, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_iff_dist_tendsto_zero.1 hgLp)
    have hpow := (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hed
    simp only [Function.comp_def, ENNReal.zero_rpow_of_pos hp0] at hpow
    refine hpow.congr fun n => ?_
    rw [Lp.edist_def]
    have hcongr : eLpNorm ((uLp n : (Ω × ℝ≥0) × E → ℝ) - (gLp : (Ω × ℝ≥0) × E → ℝ))
        (ENNReal.ofReal p) μAll = eLpNorm (U n - g') (ENNReal.ofReal p) μAll := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hU_memLp n).coeFn_toLp, hg'_ae] with z h1 h2
      simp only [Pi.sub_apply]
      rw [h1, h2]
    rw [hcongr, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
      ((hU_sm n).sub hg'_sm).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rfl
  have hg_lp_bd : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ‖g t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P ≤
        ENNReal.ofReal C * I_F := by
    have hm := (hg'_sm.eNorm.pow_const p).aemeasurable (μ := μAll)
    rw [← lintegral_prod _ hm.lintegral_prod_right', ← lintegral_prod _ hm]
    have hnorm_lim : Tendsto (fun n => ∫⁻ z, ‖U n z‖ₑ ^ p ∂μAll) atTop
        (𝓝 (∫⁻ z, ‖g' z‖ₑ ^ p ∂μAll)) := by
      have hten : Tendsto (fun n => ENNReal.ofReal ‖uLp n‖ ^ p) atTop
          (𝓝 (ENNReal.ofReal ‖gLp‖ ^ p)) :=
        ((ENNReal.continuous_rpow_const (y := p)).comp
          ENNReal.continuous_ofReal).continuousAt.tendsto.comp hgLp.norm
      have hlhs (n : ℕ) : ENNReal.ofReal ‖uLp n‖ ^ p = ∫⁻ z, ‖U n z‖ₑ ^ p ∂μAll := by
        rw [Lp.norm_def, eLpNorm_congr_ae (hU_memLp n).coeFn_toLp,
          ENNReal.ofReal_toReal (hU_memLp n).eLpNorm_ne_top,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
            (hU_sm n).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      have hrhs : ENNReal.ofReal ‖gLp‖ ^ p = ∫⁻ z, ‖g' z‖ₑ ^ p ∂μAll := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp gLp).eLpNorm_ne_top,
          eLpNorm_congr_ae hg'_ae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
            hg'_sm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      simpa only [hlhs, hrhs] using hten
    have hrhs_lim : Tendsto (fun n => ENNReal.ofReal C * (ENNReal.ofReal (η n) + I_F))
        atTop (𝓝 (ENNReal.ofReal C * I_F)) := by
      have h0 : Tendsto (fun n => ENNReal.ofReal (η n)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hη_lim
      have h1 : Tendsto (fun n => ENNReal.ofReal (η n) + I_F) atTop (𝓝 I_F) := by
        simpa only [zero_add] using h0.add tendsto_const_nhds
      exact ENNReal.Tendsto.const_mul h1 (.inr ENNReal.ofReal_ne_top)
    exact le_of_tendsto_of_tendsto hnorm_lim hrhs_lim (.of_forall hU_lp_bd)
  have hex_fast : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∫⁻ z, ‖U n z - g' z‖ₑ ^ p ∂μAll < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k =>
    Filter.eventually_atTop.mp (hconv_lp.eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))))
  choose N_fast hN_fast using hex_fast
  let φ : ℕ → ℕ := Nat.rec (N_fast 0) fun k prev => max (prev + 1) (N_fast (k + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hφ_lt (k : ℕ) : ∫⁻ z, ‖U (φ k) z - g' z‖ₑ ^ p ∂μAll < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    apply hN_fast k (φ k)
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  refine ⟨g, φ, hφ_strict, hg'_sm, hg_lp_bd, ?_⟩
  have ht_mem : ∀ᵐ t ∂μT, t ∈ Set.Ioc (0 : ℝ≥0) T := ae_restrict_mem measurableSet_Ioc
  have htsum_fin : ∫⁻ t, ∑' k : ℕ, ∫⁻ ω, ∫⁻ x : E,
      ‖g t ω x - U (φ k) ((ω, t), x)‖ₑ ^ p ∂volume ∂P ∂μT < ⊤ := by
    have hm_k (k : ℕ) : Measurable (fun t : ℝ≥0 =>
        ∫⁻ ω, ∫⁻ x : E, ‖g t ω x - U (φ k) ((ω, t), x)‖ₑ ^ p ∂volume ∂P) :=
      (((hg'_sm.sub (hU_sm (φ k))).eNorm.pow_const p).lintegral_prod_right').lintegral_prod_left'
    rw [lintegral_tsum fun k => (hm_k k).aemeasurable]
    have hterm_eq (k : ℕ) : (∫⁻ t, ∫⁻ ω, ∫⁻ x : E,
        ‖g t ω x - U (φ k) ((ω, t), x)‖ₑ ^ p ∂volume ∂P ∂μT) =
        ∫⁻ z, ‖U (φ k) z - g' z‖ₑ ^ p ∂μAll := by
      have hm : Measurable (fun z : (Ω × ℝ≥0) × E => ‖g z.1.2 z.1.1 z.2 - U (φ k) z‖ₑ ^ p) :=
        (hg'_sm.sub (hU_sm (φ k))).eNorm.pow_const p
      rw [← lintegral_prod_symm _ hm.lintegral_prod_right'.aemeasurable,
        ← lintegral_prod _ hm.aemeasurable]
      exact lintegral_congr fun z => by rw [← eNorm_neg (g' z - U (φ k) z), neg_sub]
    simp_rw [hterm_eq]
    calc ∑' k : ℕ, ∫⁻ z, ‖U (φ k) z - g' z‖ₑ ^ p ∂μAll
        ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := tsum_le_tsum fun k => (hφ_lt k).le
      _ = ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have ht_diff : ∀ᵐ t ∂μT, Tendsto (fun k => ∫⁻ ω, ∫⁻ x : E,
      ‖g t ω x - U (φ k) ((ω, t), x)‖ₑ ^ p ∂volume ∂P) atTop (𝓝 0) := by
    have hm_all : AEMeasurable (fun t : ℝ≥0 => ∑' k : ℕ, ∫⁻ ω, ∫⁻ x : E,
        ‖g t ω x - U (φ k) ((ω, t), x)‖ₑ ^ p ∂volume ∂P) μT :=
      AEMeasurable.tsum fun k =>
        (((hg'_sm.sub (hU_sm (φ k))).eNorm.pow_const p).lintegral_prod_right'
          ).lintegral_prod_left'.aemeasurable
    filter_upwards [ae_lt_top' hm_all htsum_fin.ne] with t ht
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne
  have ht_g : ∀ᵐ t ∂μT, ∫⁻ ω, ∫⁻ x : E, ‖g t ω x‖ₑ ^ p ∂volume ∂P < ⊤ := by
    have hm : Measurable (fun z : (Ω × ℝ≥0) × E => ‖g z.1.2 z.1.1 z.2‖ₑ ^ p) :=
      hg'_sm.eNorm.pow_const p
    have hfin : ∫⁻ t, ∫⁻ ω, ∫⁻ x : E, ‖g t ω x‖ₑ ^ p ∂volume ∂P ∂μT ≠ ⊤ := by
      rw [← lintegral_prod_symm _ hm.lintegral_prod_right'.aemeasurable,
        lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
      exact (hg_lp_bd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIF_fin)).ne
    exact ae_lt_top' hm.lintegral_prod_right'.lintegral_prod_left'.aemeasurable hfin
  have ht_U : ∀ᵐ t ∂μT, ∀ k : ℕ, ∫⁻ ω, ∫⁻ x : E, ‖U (φ k) ((ω, t), x)‖ₑ ^ p ∂volume ∂P < ⊤ := by
    rw [ae_all_iff]; intro k
    have hm : Measurable (fun z : (Ω × ℝ≥0) × E => ‖U (φ k) z‖ₑ ^ p) :=
      (hU_sm (φ k)).eNorm.pow_const p
    have hfin : ∫⁻ t, ∫⁻ ω, ∫⁻ x : E, ‖U (φ k) ((ω, t), x)‖ₑ ^ p ∂volume ∂P ∂μT ≠ ⊤ := by
      rw [← lintegral_prod_symm _ hm.lintegral_prod_right'.aemeasurable,
        ← lintegral_prod _ hm.aemeasurable]
      exact ((hU_lp_bd (φ k)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hIF_fin⟩))).ne
    exact ae_lt_top' hm.lintegral_prod_right'.lintegral_prod_left'.aemeasurable hfin
  filter_upwards [ht_mem, ht_g, ht_U, ht_diff] with t h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- `L²(P)` time-shift bound dropping `+ ε₀` from the test kernel (`0 < ε₀ ≤ ε / 2`). -/
private theorem exists_lintegral_enorm_cylElemIntegral_shift_sq_le (d : ℕ) {T : ℝ≥0}
    {p δ ε : ℝ} (hT : 0 < T) (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∃ C_sh : ℝ, 0 < C_sh ∧ ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {P : @Measure Ω mΩ} {β : ℕ → ℝ≥0 → Ω → ℝ}, IsCylindricalPreBrownian ℱ β P →
      (∀ k ω, Continuous (fun r => β k r ω)) → ∀ {m K : ℕ} {h ε₀ : ℝ} {S : Finset (Fin d → ℤ)}
      {a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}, 0 < h → 0 < ε₀ → ε₀ ≤ ε / 2 →
      (∀ j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m j)] (fun ω => a j ω k α)) →
      (∃ M : ℝ, ∀ j ω k α, |a j ω k α| ≤ M) → ∀ t ≤ T,
      ∫⁻ ω, ‖cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K (fun i ω k =>
          ∫ y : EuclideanSpace ℝ (Fin d),
            (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
              (besselDualityKernel δ ⋆ (heatKernel
                (max ((t : ℝ) - (dyadicTimeGrid T m i : ℝ)) 0 + ε₀ + ε) ⋆
                  fun z => 2 * ψ z - Δ ψ z)) y) t ω -
        cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K (fun i ω k =>
          ∫ y : EuclideanSpace ℝ (Fin d),
            (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
              (besselDualityKernel δ ⋆ (heatKernel
                (max ((t : ℝ) - (dyadicTimeGrid T m i : ℝ)) 0 + ε) ⋆
                  fun z => 2 * ψ z - Δ ψ z)) y) t ω‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal (C_sh * ε₀ ^ 2) *
          (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
            (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a s ω k y‖ₑ ^
              (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P) ^ (2 / p) := by
  let E := EuclideanSpace ℝ (Fin d); have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hε2 : 0 < ε / 2 := half_pos hε; have hp0 : 0 < p := by linarith
  obtain ⟨L, hL_pos, hLip⟩ := exists_integral_abs_stochasticHalfKernel_sub_time_le d hε2
  set Φ : E → ℝ := if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel (ε / 2) ⋆ ψ)
    else heatKernel (ε / 2) ⋆ ψ
  obtain ⟨hΦ_int, MΦ, hMΦ_nn, hΦ_bdd⟩ := testPhi_integrable_and_bdd (δ := δ) hε2 hψ.continuous hc
  set K₁ : ℝ := max (L * ∫ x : E, |Φ x|) 1; set K₂ : ℝ := max (L * MΦ) 1
  set C_sh : ℝ := bdgConst 2 * K₁ * ((T : ℝ) * K₁) ^ (1 - 2 / p) * K₂ ^ (2 / p)
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hK₂_pos : 0 < K₂ := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C_sh, by have := bdgConst_pos 2; positivity, fun {Ω mΩ ℱ P β} hβ hβ_cont
      {m K h ε₀ S a} _ hε₀ hε₀_le ha_sm ⟨Ma, hMa⟩ t htT => ?_⟩
  let u := dyadicTimeGrid T m; let v₀ (i : ℕ) : ℝ := max ((t : ℝ) - (u i : ℝ)) 0 + ε / 2
  let Ndiff (i : ℕ) (z : E) : ℝ :=
    stochasticHalfKernel d (v₀ i + ε₀) z - stochasticHalfKernel d (v₀ i) z
  let g₂ : E → ℝ := fun z => 2 * ψ z - Δ ψ z
  let D (i : ℕ) (y : E) : ℝ := (besselDualityKernel δ ⋆ (heatKernel (v₀ i + ε₀ + ε / 2) ⋆ g₂)) y -
    (besselDualityKernel δ ⋆ (heatKernel (v₀ i + ε / 2) ⋆ g₂)) y
  let f (i : ℕ) (ω : Ω) (k : ℕ) (y : E) : ℝ :=
    ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y
  have hv₀ (i : ℕ) : ε / 2 ≤ v₀ i := by dsimp [v₀]; linarith [le_max_right ((t : ℝ) - u i) 0]
  have hv_pos (i : ℕ) : 0 < v₀ i := lt_of_lt_of_le hε2 (hv₀ i)
  have hv₁_pos (i : ℕ) : 0 < v₀ i + ε₀ := add_pos (hv_pos i) hε₀
  have hNint (i : ℕ) : Integrable (Ndiff i) volume :=
    (integrable_stochasticHalfKernel (d := d) (hv₁_pos i)).sub
      (integrable_stochasticHalfKernel (d := d) (hv_pos i))
  have hLip_i (i : ℕ) : ∫ z : E, |Ndiff i z| ≤ L * ε₀ := by
    simpa [Ndiff, abs_of_pos hε₀] using hLip (v₀ i) (v₀ i + ε₀) (hv₀ i)
      (le_add_of_le_of_nonneg (hv₀ i) hε₀.le)
      (by rw [add_sub_cancel_left, abs_of_pos hε₀]; exact hε₀_le)
  have hD_eq (i : ℕ) (y : E) : D i y = ∫ z : E, Ndiff i z * Φ (y - z) := by
    have hm (v : ℝ) (hv : 0 < v) : Integrable (fun z : E =>
        stochasticHalfKernel d v z * Φ (y - z)) volume := by
      simpa [mul_comm] using (integrable_stochasticHalfKernel (d := d) hv).bdd_mul
        (hΦ_int.comp_sub_left y).aestronglyMeasurable
        (.of_forall fun z => by simpa [Real.norm_eq_abs] using hΦ_bdd (y - z))
    dsimp only [D, Ndiff, g₂]
    rw [← stochasticHalfKernel_conv_testPhi hδ0 hδ1 (hv₁_pos i) hε2 hψ hc y,
      ← stochasticHalfKernel_conv_testPhi hδ0 hδ1 (hv_pos i) hε2 hψ hc y,
      convolution_def, convolution_def]
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_mul, Φ] using
      (integral_sub (hm _ (hv₁_pos i)) (hm _ (hv_pos i))).symm
  have hD_bdd (i : ℕ) (y : E) : |D i y| ≤ K₂ * ε₀ := by
    rw [hD_eq]
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (.of_forall fun _ =>
      abs_nonneg _) ((hNint i).norm.mul_const MΦ) (.of_forall fun z => by
        dsimp; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦ_bdd _) (abs_nonneg _))).trans ?_)
    rw [integral_mul_const]; refine (mul_le_mul_of_nonneg_right (hLip_i i) hMΦ_nn).trans ?_
    rw [mul_assoc, mul_comm ε₀, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε₀.le
  have hD_L1 (i : ℕ) : ∫⁻ y : E, ‖D i y‖ₑ ∂volume ≤ ENNReal.ofReal (K₁ * ε₀) := by
    have hpm : AEMeasurable (fun p : E × E => ‖Ndiff i p.2‖ₑ * ‖Φ (p.1 - p.2)‖ₑ)
        (volume.prod volume) := ((hNint i).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).eNorm.mul (hΦ_int.aestronglyMeasurable
      |>.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant
        (volume : Measure E) volume)).eNorm
    calc ∫⁻ y, ‖D i y‖ₑ ≤ ∫⁻ y, ∫⁻ z, ‖Ndiff i z‖ₑ * ‖Φ (y - z)‖ₑ := lintegral_mono fun y => by
          rw [hD_eq]; exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
            (lintegral_congr fun z => eNorm_mul _ _)
      _ = (∫⁻ z, ‖Ndiff i z‖ₑ) * ∫⁻ y, ‖Φ y‖ₑ := by
          rw [lintegral_lintegral_swap hpm]; simp_rw [lintegral_const_mul' _ _ eNorm_ne_top,
            lintegral_sub_right_eq_self (fun y => ‖Φ y‖ₑ)]
          exact lintegral_mul_const' _ _ hΦ_int.hasFiniteIntegral.ne
      _ ≤ ENNReal.ofReal (L * ε₀) * ENNReal.ofReal (∫ x : E, |Φ x|) := by
          simp_rw [Real.eNorm_eq_ofReal_abs]
          have hNabs : Integrable (fun z : E => |Ndiff i z|) volume := by
            simpa [Real.norm_eq_abs] using (hNint i).norm
          have hΦabs : Integrable (fun x : E => |Φ x|) volume := by
            simpa [Real.norm_eq_abs] using hΦ_int.norm
          rw [← ofReal_integral_eq_lintegral_ofReal hNabs (.of_forall fun _ => abs_nonneg _),
            ← ofReal_integral_eq_lintegral_ofReal hΦabs (.of_forall fun _ => abs_nonneg _)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hLip_i i)) le_rfl
      _ ≤ ENNReal.ofReal (K₁ * ε₀) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm (L * ε₀), ← mul_assoc, mul_comm (∫ x : E, |Φ x|)]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε₀.le
  have hg₂ : Integrable g₂ volume := ((continuous_const.mul hψ.continuous).sub
    hψ.continuous_laplacian).integrable_of_hasCompactSupport (hc.mul_left.sub hc.laplacian)
  have hDv (v : ℝ) (hv : 0 < v) : Integrable (besselDualityKernel δ ⋆ (heatKernel v ⋆ g₂)) volume :=
    integrable_convolution_real (integrable_besselDualityKernel (E := E) hδ0 (by linarith))
      (integrable_convolution_real (integrable_heatKernel (E := E) hv) hg₂)
  have hf_bdd_pt (i : ℕ) (ω : Ω) (k : ℕ) (y : E) : |f i ω k y| ≤ (S.card : ℝ) * Ma := by
    have hMa0 : 0 ≤ Ma := (abs_nonneg (a 0 ω 0 (fun _ => 0))).trans (hMa 0 ω 0 (fun _ => 0))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ α ∈ S, |(spatialBox h α).indicator (fun _ => a i ω k α) y|
        ≤ ∑ _α ∈ S, Ma := Finset.sum_le_sum fun α _ => by
          by_cases hy : y ∈ spatialBox h α <;> simp [hy, hMa i ω k α, hMa0]
      _ = (S.card : ℝ) * Ma := by simp
  have hmul (i : ℕ) (ω : Ω) (k : ℕ) (v : ℝ) (hv : 0 < v) : Integrable (fun y : E =>
      f i ω k y * (besselDualityKernel δ ⋆ (heatKernel v ⋆ g₂)) y) volume :=
    (hDv v hv).bdd_mul (Finset.stronglyMeasurable_fun_sum S fun α _ =>
      stronglyMeasurable_const.indicator (measurableSet_spatialBox h α)).aestronglyMeasurable
      (.of_forall fun y => by simpa [Real.norm_eq_abs] using hf_bdd_pt i ω k y)
  have hc_eq : (fun i ω k => (∫ y : E, f i ω k y *
      (besselDualityKernel δ ⋆ (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀ + ε) ⋆ g₂)) y) -
      (∫ y : E, f i ω k y * (besselDualityKernel δ ⋆
        (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε) ⋆ g₂)) y)) =
      fun i ω k => ∫ y : E, f i ω k y * D i y := by
    ext i ω k
    rw [show max ((t : ℝ) - (u i : ℝ)) 0 + ε₀ + ε = v₀ i + ε₀ + ε / 2 by dsimp [v₀]; ring,
      show max ((t : ℝ) - (u i : ℝ)) 0 + ε = v₀ i + ε / 2 by dsimp [v₀]; ring,
      ← integral_sub (hmul i ω k _ (add_pos (hv₁_pos i) hε2))
        (hmul i ω k _ (add_pos (hv_pos i) hε2))]
    exact integral_congr_ae (.of_forall fun y => by simp [D, mul_sub])
  have hf_sm (i : ℕ) (_ : i < 2 ^ m) (k : ℕ) (_ : k < K) :
      StronglyMeasurable[(ℱ (u i)).prod inferInstance] (fun q : Ω × E => f i q.1 k q.2) :=
    Finset.stronglyMeasurable_fun_sum S fun α _ =>
      ((ha_sm i k α).comp_measurable (@measurable_fst Ω E (ℱ (u i)) inferInstance)).indicator
        ((@measurable_snd Ω E (ℱ (u i)) inferInstance) (measurableSet_spatialBox h α))
  have hker := lintegral_enorm_cylElemIntegral_kernel_pair_sq_le (μ := (volume : Measure E))
    (T := T) (u := u) (n := 2 ^ m) (K := K) (K₁ := K₁ * ε₀) (K₂ := K₂ * ε₀) (f := f) (D := D)
    hp ((dyadicTimeGrid_monotone T m).monotoneOn _) hβ hβ_cont hf_sm
    (fun _ _ _ _ => ⟨(S.card : ℝ) * Ma, fun ω y => hf_bdd_pt _ ω _ y⟩)
    (fun i _ => ((hDv _ (add_pos (hv₁_pos i) hε2)).sub
      (hDv _ (add_pos (hv_pos i) hε2))).aestronglyMeasurable)
    (fun i _ => hD_L1 i) (fun i _ => hD_bdd i) htT
  have hsp (s : ℝ≥0) (ω : Ω) (k : ℕ) (y : E) :
      cylElemIntegrand u (2 ^ m) K (fun i ω k => f i ω k y) s ω k =
        spatialElemField u (2 ^ m) K h S a s ω k y :=
    (spatialElemField_eq_cylElemIntegrand _ _ _ h S a s ω k y).symm
  dsimp only [E, u, f, g₂] at hc_eq
  simp_rw [hsp] at hker; dsimp only [E, u, f] at hker
  simp_rw [← cylElemIntegral_sub]; simp_rw [hc_eq]; refine hker.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc, ← mul_assoc]
  have hbdg2 : 0 < bdgConst 2 := bdgConst_pos 2
  have h1 : ENNReal.ofReal ((T : ℝ) * (K₁ * ε₀)) ^ (p / 2 - 1) * ENNReal.ofReal (K₂ * ε₀) =
      ENNReal.ofReal (((T : ℝ) * (K₁ * ε₀)) ^ (p / 2 - 1) * (K₂ * ε₀)) := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [h1, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul hbdg2.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp only [C_sh]
  rw [show (T : ℝ) * (K₁ * ε₀) = ((T : ℝ) * K₁) * ε₀ by ring, Real.mul_rpow (by positivity) hε₀.le,
    show (((T : ℝ) * K₁) ^ (p / 2 - 1) * ε₀ ^ (p / 2 - 1)) * (K₂ * ε₀) =
      ((T : ℝ) * K₁) ^ (p / 2 - 1) * K₂ * (ε₀ ^ (p / 2 - 1) * ε₀ ^ (1 : ℝ)) by
      rw [Real.rpow_one]; ring, ← Real.rpow_add hε₀, show p / 2 - 1 + 1 = p / 2 by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hK₂_pos.le,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hε₀.le,
    show (p / 2 - 1) * (2 / p) = 1 - 2 / p by field_simp,
    show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
  ring

/-- Helper: for a fixed time `t ∈ (0, T]` where the subsequence `U_k(·, t, ·)` converges to
`g(t, ·, ·)` in `L^p(P × volume)`, the spatial pairing of `g(t)` against `Φ_{δ, ε, ψ}` is the
`L²(P)` limit of the elementary cylindrical integrals with unshifted time
`max(t - u_{k, i}, 0) + ε`. -/
private theorem elemStochConv_pairing_at_time
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    {T : ℝ≥0} (hT : 0 < T) {p δ : ℝ} (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω)) {I_F : ℝ≥0∞} (hIF_fin : I_F < ⊤)
    {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ} (hg_sm : StronglyMeasurable
      (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => g q.1.2 q.1.1 q.2))
    {ε₀ h : ℕ → ℝ} {m K : ℕ → ℕ} {S : ℕ → Finset (Fin d → ℤ)} {a : ℕ → ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    (hε₀ : ∀ k, 0 < ε₀ k) (hε₀_lim : Tendsto ε₀ atTop (𝓝 0)) (hh : ∀ k, 0 < h k)
    (ha_sm : ∀ k j i α, StronglyMeasurable[ℱ (dyadicTimeGrid T (m k) j)] (fun ω => a k j ω i α))
    (ha_bdd : ∀ k, ∃ M : ℝ, ∀ j ω i α, |a k j ω i α| ≤ M)
    (hU_sm : ∀ k, StronglyMeasurable (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      elemStochConv d β T (m k) (K k) (h k) (S k) (a k) (ε₀ k) q.1.2 q.1.1 q.2))
    (hH_norm : ∀ k, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' i : ℕ, ‖spatialElemField (dyadicTimeGrid T (m k)) (2 ^ (m k)) (K k) (h k) (S k) (a k)
        r ω i y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal 1 + I_F))
    {t : ℝ≥0} (htT : t ≤ T)
    (hgt_fin : ∫⁻ ω, ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g t ω x‖ₑ ^ p ∂volume ∂P < ⊤)
    (hUt_fin : ∀ k : ℕ, ∫⁻ ω, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖elemStochConv d β T (m k) (K k) (h k) (S k) (a k) (ε₀ k) t ω x‖ₑ ^ p ∂volume ∂P < ⊤)
    (hdiff_lim : Tendsto (fun k => ∫⁻ ω, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖g t ω x - elemStochConv d β T (m k) (K k) (h k) (S k) (a k) (ε₀ k) t ω x‖ₑ ^ p
        ∂volume ∂P) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun k => ∫⁻ ω, ‖(∫ x : EuclideanSpace ℝ (Fin d), g t ω x *
          (if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ) else heatKernel ε ⋆ ψ) x) -
        cylElemIntegral β (dyadicTimeGrid T (m k)) (2 ^ (m k)) (K k)
          (fun i ω j => ∫ y : EuclideanSpace ℝ (Fin d),
            (∑ α ∈ S k, (spatialBox (h k) α).indicator (fun _ => a k i ω j α) y) *
              (besselDualityKernel δ ⋆ (heatKernel
                (max ((t : ℝ) - (dyadicTimeGrid T (m k) i : ℝ)) 0 + ε) ⋆
                  fun z => 2 * ψ z - Δ ψ z)) y) t ω‖ₑ ^ (2 : ℝ) ∂P) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  set Φ : E → ℝ := if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ) else heatKernel ε ⋆ ψ
  obtain ⟨hΦ_int, MΦ, _hMΦ0, hΦ_bdd⟩ := testPhi_integrable_and_bdd (δ := δ) hε hψ.continuous hc
  obtain ⟨C_sh, hCsh_pos, hshift⟩ :=
    exists_lintegral_enorm_cylElemIntegral_shift_sq_le d hT hp hδ0 hδ1 hε hψ hc
  let U : ℕ → (Ω × ℝ≥0) × E → ℝ := fun k q =>
    elemStochConv d β T (m k) (K k) (h k) (S k) (a k) (ε₀ k) q.1.2 q.1.1 q.2
  let Jsh : ℕ → Ω → ℝ := fun k ω => cylElemIntegral β (dyadicTimeGrid T (m k)) (2 ^ (m k)) (K k)
      (fun i ω j => ∫ y : E, (∑ α ∈ S k, (spatialBox (h k) α).indicator (fun _ => a k i ω j α) y) *
          (besselDualityKernel δ ⋆ (heatKernel
            (max ((t : ℝ) - (dyadicTimeGrid T (m k) i : ℝ)) 0 + ε₀ k + ε) ⋆
              fun z => 2 * ψ z - Δ ψ z)) y) t ω
  let Jun : ℕ → Ω → ℝ := fun k ω => cylElemIntegral β (dyadicTimeGrid T (m k)) (2 ^ (m k)) (K k)
      (fun i ω j => ∫ y : E, (∑ α ∈ S k, (spatialBox (h k) α).indicator (fun _ => a k i ω j α) y) *
          (besselDualityKernel δ ⋆ (heatKernel
            (max ((t : ℝ) - (dyadicTimeGrid T (m k) i : ℝ)) 0 + ε) ⋆
              fun z => 2 * ψ z - Δ ψ z)) y) t ω
  have hω_fin : ∀ᵐ ω ∂P, (∫⁻ x : E, ‖g t ω x‖ₑ ^ p ∂volume < ⊤) ∧
      (∀ k : ℕ, ∫⁻ x : E, ‖U k ((ω, t), x)‖ₑ ^ p ∂volume < ⊤) := by
    have h1 : ∀ᵐ ω ∂P, ∫⁻ x : E, ‖g t ω x‖ₑ ^ p ∂volume < ⊤ := ae_lt_top' ((hg_sm.comp_measurable
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).eNorm.pow_const p
        ).lintegral_prod_right'.aemeasurable hgt_fin.ne
    have h2 : ∀ᵐ ω ∂P, ∀ k : ℕ, ∫⁻ x : E, ‖U k ((ω, t), x)‖ₑ ^ p ∂volume < ⊤ := by
      rw [ae_all_iff]; intro k
      exact ae_lt_top' (((hU_sm k).comp_measurable
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).eNorm.pow_const p
        ).lintegral_prod_right'.aemeasurable (hUt_fin k).ne
    exact h1.and h2
  have hpart1 : Tendsto (fun k => ∫⁻ ω, ‖(∫ x : E, g t ω x * Φ x) - Jsh k ω‖ₑ ^ (2 : ℝ) ∂P)
      atTop (𝓝 0) := by
    have hbd (k : ℕ) : (∫⁻ ω, ‖(∫ x : E, g t ω x * Φ x) - Jsh k ω‖ₑ ^ (2 : ℝ) ∂P) ≤
        (∫⁻ x : E, ‖Φ x‖ₑ ∂volume) * ((∫⁻ x : E, ‖Φ x‖ₑ ∂volume) ^ (p / 2 - 1) * ENNReal.ofReal MΦ *
            ∫⁻ ω, ∫⁻ x : E, ‖g t ω x - U k ((ω, t), x)‖ₑ ^ p ∂volume ∂P) ^ (2 / p) := by
      have hcongr : (∫⁻ ω, ‖(∫ x : E, g t ω x * Φ x) - Jsh k ω‖ₑ ^ (2 : ℝ) ∂P) =
          ∫⁻ ω, ‖∫ x : E, (g t ω x - U k ((ω, t), x)) * Φ x‖ₑ ^ (2 : ℝ) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hω_fin] with ω ⟨hgω, hUω⟩
        dsimp only [Jsh]
        rw [← integral_elemStochConv_mul_eq_cylElemIntegral (hh k) hδ0 hδ1 (hε₀ k) hε hψ hc t ω]
        have hg_int : Integrable (fun x : E => g t ω x * Φ x) volume :=
          integrable_mul_of_lintegral_rpow_lt_top₁ hp1 (hg_sm.comp_measurable
              ((measurable_const (a := (ω, t))).prodMk measurable_id)).aestronglyMeasurable
            hgω hΦ_int hΦ_bdd
        have hU_int : Integrable (fun x : E => U k ((ω, t), x) * Φ x) volume :=
          integrable_mul_of_lintegral_rpow_lt_top₁ hp1 ((hU_sm k).comp_measurable
              ((measurable_const (a := (ω, t))).prodMk measurable_id)).aestronglyMeasurable
            (hUω k) hΦ_int hΦ_bdd
        rw [← integral_sub hg_int hU_int]
        congr 2; refine integral_congr_ae (.of_forall fun x => ?_); ring
      rw [hcongr]
      have hdiff_sm : AEStronglyMeasurable (fun q : Ω × E =>
          g t q.1 q.2 - U k ((q.1, t), q.2)) (P.prod volume) :=
        ((hg_sm.sub (hU_sm k)).comp_measurable
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
      exact lintegral_enorm_integral_mul_sq_le hp hΦ_int hΦ_bdd hdiff_sm
    have hlim_rhs : Tendsto (fun k => (∫⁻ x : E, ‖Φ x‖ₑ ∂volume) *
        ((∫⁻ x : E, ‖Φ x‖ₑ ∂volume) ^ (p / 2 - 1) * ENNReal.ofReal MΦ *
          ∫⁻ ω, ∫⁻ x : E, ‖g t ω x - U k ((ω, t), x)‖ₑ ^ p ∂volume ∂P) ^ (2 / p))
        atTop (𝓝 0) := by
      have hIΦ_ne : (∫⁻ x : E, ‖Φ x‖ₑ ∂volume) ≠ ⊤ := hΦ_int.hasFiniteIntegral.ne
      have hc1_ne : (∫⁻ x : E, ‖Φ x‖ₑ ∂volume) ^ (p / 2 - 1) * ENNReal.ofReal MΦ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hIΦ_ne)
          ENNReal.ofReal_ne_top
      have h1 : Tendsto (fun k => (∫⁻ x : E, ‖Φ x‖ₑ ∂volume) ^ (p / 2 - 1) * ENNReal.ofReal MΦ *
          ∫⁻ ω, ∫⁻ x : E, ‖g t ω x - U k ((ω, t), x)‖ₑ ^ p ∂volume ∂P) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul hdiff_lim (.inr hc1_ne)
      have h2 := (ENNReal.continuous_rpow_const (y := 2 / p)).continuousAt.tendsto.comp h1
      simp only [Function.comp_def,
        ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 2 / p)] at h2
      simpa using ENNReal.Tendsto.const_mul h2 (.inr hIΦ_ne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ => bot_le) hbd
  have hpart2 : Tendsto (fun k => ∫⁻ ω, ‖Jsh k ω - Jun k ω‖ₑ ^ (2 : ℝ) ∂P) atTop (𝓝 0) := by
    have hev_le : ∀ᶠ k : ℕ in atTop, (∫⁻ ω, ‖Jsh k ω - Jun k ω‖ₑ ^ (2 : ℝ) ∂P) ≤
        ENNReal.ofReal (C_sh * (ε₀ k) ^ 2) *
          (ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal 1 + I_F)) ^ (2 / p) := by
      filter_upwards [hε₀_lim.eventually (ge_mem_nhds (half_pos hε))] with k hk
      refine (hshift hβ hβ_cont (hh k) (hε₀ k) hk (ha_sm k) (ha_bdd k) t htT).trans ?_
      exact mul_le_mul_right (ENNReal.rpow_le_rpow (hH_norm k) (by positivity)) _
    have hlim_rhs : Tendsto (fun k => ENNReal.ofReal (C_sh * (ε₀ k) ^ 2) *
        (ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal 1 + I_F)) ^ (2 / p))
        atTop (𝓝 0) := by
      have hB_ne : (ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) *
          (ENNReal.ofReal 1 + I_F)) ^ (2 / p) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
            ⟨ENNReal.ofReal_ne_top, hIF_fin.ne⟩))
      have hsq_lim : Tendsto (fun k => ENNReal.ofReal (C_sh * (ε₀ k) ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => C_sh * (ε₀ k) ^ 2) atTop (𝓝 0) := by
          simpa using (hε₀_lim.pow 2).const_mul C_sh
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      simpa using ENNReal.Tendsto.mul_const hsq_lim (.inr hB_ne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (.of_forall fun _ => bot_le) hev_le
  have hsum_lim : Tendsto (fun k => ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ)) *
      ((∫⁻ ω, ‖(∫ x : E, g t ω x * Φ x) - Jsh k ω‖ₑ ^ (2 : ℝ) ∂P) +
        (∫⁻ ω, ‖Jsh k ω - Jun k ω‖ₑ ^ (2 : ℝ) ∂P))) atTop (𝓝 0) := by
    have hadd : Tendsto (fun k => (∫⁻ ω, ‖(∫ x : E, g t ω x * Φ x) - Jsh k ω‖ₑ ^ (2 : ℝ) ∂P) +
        (∫⁻ ω, ‖Jsh k ω - Jun k ω‖ₑ ^ (2 : ℝ) ∂P)) atTop (𝓝 0) := by
      simpa only [add_zero] using hpart1.add hpart2
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ))) hadd
        (.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun _ => bot_le) fun k => ?_
  have hpt (ω : Ω) : ‖(∫ x : E, g t ω x * Φ x) - Jun k ω‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ)) * (‖(∫ x : E, g t ω x * Φ x) - Jsh k ω‖ₑ ^ (2 : ℝ) +
          ‖Jsh k ω - Jun k ω‖ₑ ^ (2 : ℝ)) := by
    refine (ENNReal.rpow_le_rpow ?_ zero_le_two).trans (add_two_rpow_le zero_le_two)
    calc ‖(∫ x : E, g t ω x * Φ x) - Jun k ω‖ₑ
        = ‖((∫ x : E, g t ω x * Φ x) - Jsh k ω) + (Jsh k ω - Jun k ω)‖ₑ := by congr 1; ring
      _ ≤ _ := eNorm_add_le _ _
  let Φ' : E → ℝ := hΦ_int.aestronglyMeasurable.mk Φ
  have hΦ'_sm : StronglyMeasurable Φ' := hΦ_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hΦ'_ae : Φ =ᵐ[volume] Φ' := hΦ_int.aestronglyMeasurable.ae_eq_mk
  have hm_int_fn {f : Ω × E → ℝ} (hf : StronglyMeasurable f) :
      StronglyMeasurable (fun ω => ∫ x : E, f (ω, x) * Φ x) := by
    have heq : (fun ω => ∫ x : E, f (ω, x) * Φ x) = fun ω => ∫ x : E, f (ω, x) * Φ' x :=
      funext fun ω => integral_congr_ae (hΦ'_ae.mono fun x hx => by dsimp only; rw [hx])
    rw [heq]
    exact (hf.mul (hΦ'_sm.comp_measurable measurable_snd)).integral_prod_right'
  have hm_first : AEMeasurable (fun ω => ‖(∫ x : E, g t ω x * Φ x) - Jsh k ω‖ₑ ^ (2 : ℝ)) P := by
    have heq : (fun ω => (∫ x : E, g t ω x * Φ x) - Jsh k ω) =
        fun ω => (∫ x : E, g t ω x * Φ x) - ∫ x : E, U k ((ω, t), x) * Φ x :=
      funext fun ω => by
        dsimp only [Jsh]
        rw [integral_elemStochConv_mul_eq_cylElemIntegral (hh k) hδ0 hδ1 (hε₀ k) hε hψ hc t ω]
    rw [show (fun ω => ‖(∫ x : E, g t ω x * Φ x) - Jsh k ω‖ₑ ^ (2 : ℝ)) = fun ω =>
        ‖(∫ x : E, g t ω x * Φ x) - ∫ x : E, U k ((ω, t), x) * Φ x‖ₑ ^ (2 : ℝ) from
      funext fun ω => congrArg (fun r : ℝ => ‖r‖ₑ ^ (2 : ℝ)) (congrFun heq ω)]
    have h1 := hm_int_fn (hg_sm.comp_measurable
      ((measurable_fst.prodMk (measurable_const (a := t))).prodMk measurable_snd))
    have h2 := hm_int_fn ((hU_sm k).comp_measurable
      ((measurable_fst.prodMk (measurable_const (a := t))).prodMk measurable_snd))
    exact (h1.sub h2).aestronglyMeasurable.eNorm.pow_const (2 : ℝ)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lintegral_add_left' hm_first _).le _

/-- Helper: joint strong measurability of `spatialElemField` on `(Ω × ℝ≥0) × ℝ^d`. -/
private theorem stronglyMeasurable_spatialElemField_prod
    {mΩ : MeasurableSpace Ω} {T : ℝ≥0} {m K : ℕ} {h : ℝ} {S : Finset (Fin d → ℤ)}
    {a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    (ha_sm : ∀ j k α, StronglyMeasurable (fun ω => a j ω k α)) (k : ℕ) :
    StronglyMeasurable (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a q.1.2 q.1.1 k q.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  by_cases hk : k < K
  · have heq : (fun q : (Ω × ℝ≥0) × E =>
        spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a q.1.2 q.1.1 k q.2) = fun q =>
        ∑ i ∈ range (2 ^ m), {r : (Ω × ℝ≥0) × E |
          r.1.2 ∈ Set.Ioc (dyadicTimeGrid T m i) (dyadicTimeGrid T m (i + 1))}.indicator
            (fun r => ∑ α ∈ S, {w : (Ω × ℝ≥0) × E | w.2 ∈ spatialBox h α}.indicator
              (fun w => a i w.1.1 k α) r) q := by
      ext q
      rw [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def, ite_eq_left hk]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : q.1.2 ∈ Set.Ioc (dyadicTimeGrid T m i) (dyadicTimeGrid T m (i + 1))
      · rw [Set.indicator_of_mem hi, Set.indicator_of_mem (show q ∈ _ from hi)]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases hy : q.2 ∈ spatialBox h α
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show q ∈ _ from hy)]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show q ∉ _ from hy)]
      · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem (show q ∉ _ from hi)]
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum (range (2 ^ m)) fun i _ => ?_
    refine (Finset.stronglyMeasurable_fun_sum S fun α _ => ?_).indicator
      (measurableSet_Ioc.preimage (measurable_snd.comp measurable_fst))
    exact (ha_sm i k α).comp_measurable (measurable_fst.comp measurable_fst)
      |>.indicator ((measurableSet_spatialBox h α).preimage measurable_snd)
  · have h0 : (fun q : (Ω × ℝ≥0) × E =>
        spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a q.1.2 q.1.1 k q.2) = 0 :=
      funext fun q => spatialElemField_of_ge _ _ _ _ _ _ _ _ (not_lt.mp hk) _
    rw [h0]; exact stronglyMeasurable_const

/-- Helper: `L^p(ℓ²)` norm triangle bound `‖H‖^p ≤ 2^{3p/2} (‖H - F‖^p + ‖F‖^p)`. -/
private theorem lintegral_ell2_rpow_le_of_sub_lt
    {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {T : ℝ≥0} {p η : ℝ} {I_F : ℝ≥0∞} (hp0 : 0 < p)
    {H F : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : ∀ k, StronglyMeasurable (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      H q.1.2 q.1.1 k q.2))
    (hF_j : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hIF_eq : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖F r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P = I_F)
    (happ : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖H r ω k y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P <
        ENNReal.ofReal η) :
    ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖H r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P ≤
    ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal η + I_F) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let μAll : Measure ((Ω × ℝ≥0) × E) := (P.prod μT).prod volume
  have hqm := quasiMeasurePreserving_swap_assoc (d := d) (P := P) (μ := μT) Measure.restrict_le_self
  have hm1 : AEMeasurable (fun q : (Ω × ℝ≥0) × E =>
      (∑' k : ℕ, ‖H q.1.2 q.1.1 k q.2 - F q.1.2 q.1.1 k q.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) μAll :=
    (AEMeasurable.tsum fun k => ((hH_sm k).aestronglyMeasurable.sub
        ((hF_j k).comp_quasiMeasurePreserving hqm)).eNorm.pow_const (2 : ℝ)).pow_const _
  have hm2 : AEMeasurable (fun q : (Ω × ℝ≥0) × E =>
      (∑' k : ℕ, ‖F q.1.2 q.1.1 k q.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) μAll :=
    (AEMeasurable.tsum fun k =>
      ((hF_j k).comp_quasiMeasurePreserving hqm).eNorm.pow_const (2 : ℝ)).pow_const _
  calc ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
          (∑' k : ℕ, ‖H r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P
      ≤ ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E, ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) *
            ((∑' k : ℕ, ‖H r ω k y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) +
              (∑' k : ℕ, ‖F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ∂volume ∂nnvolume ∂P := by
        refine lintegral_mono fun ω => lintegral_mono fun r => lintegral_mono fun y => ?_
        simpa only [sub_add_cancel] using tsum_add_enorm_sq_rpow_le hp0.le
          (fun k => H r ω k y - F r ω k y) (fun k => F r ω k y)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * ((∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              (∑' k : ℕ, ‖H r ω k y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P) +
            I_F) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [lintegral_triple_add_prod hm1 hm2, hIF_eq]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal η + I_F) :=
        mul_le_mul_right (add_le_add happ.le le_rfl) _

/-- Helper: construct a dyadic elementary approximation sequence at tolerances `η n`. -/
private theorem exists_dyadic_elemApprox_seq
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    {T : ℝ≥0} (hT : 0 < T) {p δ : ℝ} (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      IsCylindricalWienerIntegral ℱ P T β (fun r ω k => ∫ x, σ r ω k x * φ x) (I φ))
    (hσ_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ r ≤ T, ∀ ω, ∀ k : ℕ, Integrable (fun x => σ r ω k x * φ x) volume)
    (hG_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hG_sec : ∀ r ω k, AEStronglyMeasurable (besselPotentialOp δ (σ r ω k)) volume)
    (hG_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
      ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ⊤)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
        Integrable (fun y => besselKernel δ (x - y) * σ r ω k y) volume)
    {η : ℕ → ℝ} (hη_pos : ∀ n, 0 < η n) :
    ∃ (ε₀ L : ℕ → ℝ) (m K : ℕ → ℕ) (h : ℕ → ℝ) (S : ℕ → Finset (Fin d → ℤ))
      (a : ℕ → ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ),
      (∀ n, 0 < ε₀ n) ∧ (∀ n, ε₀ n ≤ η n) ∧ (∀ n, 0 < L n) ∧ (∀ n, 0 < h n) ∧
      (∀ n j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T (m n) j)] (fun ω => a n j ω k α)) ∧
      (∀ n, ∃ M : ℝ, ∀ j ω k α, |a n j ω k α| ≤ M) ∧ (∀ n, (T : ℝ) / (2 : ℝ) ^ (m n) ≤ ε₀ n) ∧
      (∀ n, (L n * ((T : ℝ) / (2 : ℝ) ^ (m n))) ^ p * (T : ℝ) ^ (p / 2) ≤ min 1 (η n)) ∧
      (∀ (n : ℕ) (a' b' : ℝ), ε₀ n ≤ a' → ε₀ n ≤ b' → |b' - a'| ≤ ε₀ n →
        ∫ z : EuclideanSpace ℝ (Fin d),
          |stochasticHalfKernel d b' z - stochasticHalfKernel d a' z| ≤ L n * |b' - a'|) ∧
      (∀ n, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖(heatKernel (ε₀ n) ⋆ (fun y => (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
            (fun r => besselPotentialOp δ (σ r ω k) y) r)) y -
          (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
            (fun r => besselPotentialOp δ (σ r ω k) y) r‖ₑ ^ (2 : ℝ)) ^ (p / 2)
          ∂volume ∂nnvolume ∂P < ENNReal.ofReal (η n)) ∧
      (∀ n, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n) (S n) (a n)
          r ω k y -
          (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
            (fun r => besselPotentialOp δ (σ r ω k) y) r‖ₑ ^ (2 : ℝ)) ^ (p / 2)
          ∂volume ∂nnvolume ∂P < ENNReal.ofReal (η n)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : ℝ≥0 → Ω → ℕ → E → ℝ := fun r ω k x =>
    (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun r => besselPotentialOp δ (σ r ω k) x) r
  have hstep_tup (n : ℕ) : ∃ tup : ℝ × ℝ × ℕ × ℕ × ℝ × Finset (Fin d → ℤ) ×
      (ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ), 0 < tup.1 ∧ tup.1 ≤ η n ∧ 0 < tup.2.1 ∧ 0 < tup.2.2.2.2.1 ∧
      (∀ j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T tup.2.2.1 j)]
        (fun ω => tup.2.2.2.2.2.2 j ω k α)) ∧
      (∃ M : ℝ, ∀ j ω k α, |tup.2.2.2.2.2.2 j ω k α| ≤ M) ∧ (T : ℝ) / (2 : ℝ) ^ tup.2.2.1 ≤ tup.1 ∧
      (tup.2.1 * ((T : ℝ) / (2 : ℝ) ^ tup.2.2.1)) ^ p * (T : ℝ) ^ (p / 2) ≤ min 1 (η n) ∧
      (∀ a' b' : ℝ, tup.1 ≤ a' → tup.1 ≤ b' → |b' - a'| ≤ tup.1 →
        ∫ z : E, |stochasticHalfKernel d b' z - stochasticHalfKernel d a' z| ≤
          tup.2.1 * |b' - a'|) ∧
      (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
        (∑' k : ℕ, ‖(heatKernel tup.1 ⋆ F r ω k) y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
          ∂volume ∂nnvolume ∂P < ENNReal.ofReal (η n)) ∧
      (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
        (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T tup.2.2.1) (2 ^ tup.2.2.1)
          tup.2.2.2.1 tup.2.2.2.2.1 tup.2.2.2.2.2.1 tup.2.2.2.2.2.2 r ω k y - F r ω k y‖ₑ ^
          (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P < ENNReal.ofReal (η n)) := by
    obtain ⟨ε₀, L, m, K, h, S, a, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      exists_dyadic_elemApprox_step hT hp hδ0 hδ1 hτ hτT hβ hβ_cont hI hσ_loc
        hG_joint hG_sec hG_fin hσ_ae (hη_pos n)
    exact ⟨(ε₀, L, m, K, h, S, a), h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact ⟨fun n => (hstep_tup n).choose.1, fun n => (hstep_tup n).choose.2.1,
    fun n => (hstep_tup n).choose.2.2.1, fun n => (hstep_tup n).choose.2.2.2.1,
    fun n => (hstep_tup n).choose.2.2.2.2.1, fun n => (hstep_tup n).choose.2.2.2.2.2.1,
    fun n => (hstep_tup n).choose.2.2.2.2.2.2, fun n => (hstep_tup n).choose_spec.1,
    fun n => (hstep_tup n).choose_spec.2.1, fun n => (hstep_tup n).choose_spec.2.2.1,
    fun n => (hstep_tup n).choose_spec.2.2.2.1, fun n => (hstep_tup n).choose_spec.2.2.2.2.1,
    fun n => (hstep_tup n).choose_spec.2.2.2.2.2.1,
    fun n => (hstep_tup n).choose_spec.2.2.2.2.2.2.1,
    fun n => (hstep_tup n).choose_spec.2.2.2.2.2.2.2.1,
    fun n => (hstep_tup n).choose_spec.2.2.2.2.2.2.2.2.1,
    fun n => (hstep_tup n).choose_spec.2.2.2.2.2.2.2.2.2.1,
    fun n => (hstep_tup n).choose_spec.2.2.2.2.2.2.2.2.2.2⟩

/-- Helper: if the `L^p(ℓ²)` norm of `H` is bounded by `B < ∞`, then for `(P × μT)`-a.e. `(ω, r)`,
every coordinate `H r ω k` has finite spatial `L^p` integral. -/
private theorem ae_lintegral_rpow_lt_top_of_ell2 {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {T : ℝ≥0} {p : ℝ} (hp : 2 ≤ p) {H : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ≥0∞}
    (hB : B < ⊤) (hH_sm : ∀ k, StronglyMeasurable (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      H q.1.2 q.1.1 k q.2))
    (hH_bd : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖H r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P ≤ B) :
    ∀ᵐ p' : Ω × ℝ≥0 ∂(P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))),
      ∀ k : ℕ, ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖H p'.2 p'.1 k x‖ₑ ^ p ∂volume < ⊤ := by
  let E := EuclideanSpace ℝ (Fin d)
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  have hp2_pos : 0 < p / 2 := by linarith
  rw [ae_all_iff]; intro k
  have hm : AEMeasurable (fun q : (Ω × ℝ≥0) × E => ‖H q.1.2 q.1.1 k q.2‖ₑ ^ p)
      ((P.prod μT).prod volume) :=
    (hH_sm k).aestronglyMeasurable.eNorm.pow_const p
  have hpt (ω : Ω) (r : ℝ≥0) (x : E) :
      ‖H r ω k x‖ₑ ^ p ≤ (∑' j : ℕ, ‖H r ω j x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
    have hrp := ENNReal.rpow_le_rpow
      (le_tsum (f := fun j : ℕ => ‖H r ω j x‖ₑ ^ (2 : ℝ)) k) hp2_pos.le
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] at hrp
  have hfin_le : ∫⁻ p' : Ω × ℝ≥0, ∫⁻ x : E, ‖H p'.2 p'.1 k x‖ₑ ^ p ∂volume ∂(P.prod μT) ≤ B := by
    rw [lintegral_prod _ hm.lintegral_prod_right']
    exact (lintegral_mono fun ω => lintegral_mono fun r => lintegral_mono fun x => hpt ω r x).trans
      hH_bd
  exact ae_lt_top' hm.lintegral_prod_right' (hfin_le.trans_lt hB).ne

/-- Helper: uniform `L^p` bound and pairwise Cauchy bound for `elemStochConv` along a dyadic
approximation sequence. -/
private theorem elemStochConv_seq_lp_and_cauchy_bounds
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    {T : ℝ≥0} (hT : 0 < T) {p C_sq : ℝ} (hp : 2 ≤ p) (hCsq_pos : 0 < C_sq)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    (hSq : ∀ {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}, (∀ k, AEStronglyMeasurable (H k) volume) →
      ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), eStochasticSquareOp d (T : ℝ) H z ^ p ≤
        ENNReal.ofReal (C_sq * ((T : ℝ) ^ (p / 2) + 1)) *
          ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), seqL2ENorm H z ^ p)
    {F : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {I_F : ℝ≥0∞} (hIF_fin : I_F < ⊤)
    (hIF_eq : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖F r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P = I_F)
    (hF_j : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hF_s : ∀ r ω k, AEStronglyMeasurable (F r ω k) volume)
    (hF_fin : ∀ k, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖F r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤)
    {η ε₀ L h : ℕ → ℝ} {m K : ℕ → ℕ} {S : ℕ → Finset (Fin d → ℤ)}
    {a : ℕ → ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ} (hη_pos : ∀ n, 0 < η n) (hη_le1 : ∀ n, η n ≤ 1)
    (hε₀ : ∀ n, 0 < ε₀ n) (hL : ∀ n, 0 < L n) (hh : ∀ n, 0 < h n)
    (ha_sm : ∀ n j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T (m n) j)] (fun ω => a n j ω k α))
    (ha_bdd : ∀ n, ∃ M : ℝ, ∀ j ω k α, |a n j ω k α| ≤ M)
    (hmesh : ∀ n, (T : ℝ) / (2 : ℝ) ^ (m n) ≤ ε₀ n)
    (hdisc : ∀ n, (L n * ((T : ℝ) / (2 : ℝ) ^ (m n))) ^ p * (T : ℝ) ^ (p / 2) ≤ min 1 (η n))
    (hLip : ∀ (n : ℕ) (a' b' : ℝ), ε₀ n ≤ a' → ε₀ n ≤ b' → |b' - a'| ≤ ε₀ n →
      ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticHalfKernel d b' z - stochasticHalfKernel d a' z| ≤ L n * |b' - a'|)
    (hsm_lt : ∀ n, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖(heatKernel (ε₀ n) ⋆ F r ω k) y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ENNReal.ofReal (η n))
    (happ_lt : ∀ n, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n) (S n) (a n)
        r ω k y - F r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P <
        ENNReal.ofReal (η n)) :
    let μAll : Measure ((Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d)) :=
      (P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume
    let C₀ : ℝ := bdgConst p * (3 : ℝ) ^ (3 * p / 2) * (1 + C_sq * ((T : ℝ) ^ (p / 2) + 1))
    let C : ℝ := C₀ * (2 : ℝ) ^ (3 * p / 2)
    let M_F : ℝ := I_F.toReal + 1
    let D : ℝ := bdgConst p * (3 : ℝ) ^ (3 * p / 2) *
      ((2 : ℝ) ^ (3 * p / 2) * (1 + M_F) + C_sq * ((T : ℝ) ^ (p / 2) + 1) * (2 : ℝ) ^ (3 * p + 1))
    (∀ n, StronglyMeasurable (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      elemStochConv d β T (m n) (K n) (h n) (S n) (a n) (ε₀ n) q.1.2 q.1.1 q.2)) ∧
    (∀ n, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n) (S n) (a n)
        r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal (η n) + I_F)) ∧
    (∀ n, ∫⁻ z, ‖elemStochConv d β T (m n) (K n) (h n) (S n) (a n) (ε₀ n) z.1.2 z.1.1 z.2‖ₑ ^ p
      ∂μAll ≤ ENNReal.ofReal C * (ENNReal.ofReal (η n) + I_F)) ∧
    (∀ n₁ n₂, ∫⁻ z,
      ‖elemStochConv d β T (m n₁) (K n₁) (h n₁) (S n₁) (a n₁) (ε₀ n₁) z.1.2 z.1.1 z.2 -
        elemStochConv d β T (m n₂) (K n₂) (h n₂) (S n₂) (a n₂) (ε₀ n₂) z.1.2 z.1.1 z.2‖ₑ ^ p
      ∂μAll ≤ ENNReal.ofReal (D * (η n₁ + η n₂))) := by
  intro μAll C₀ C M_F D
  let E := EuclideanSpace ℝ (Fin d)
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hC₀_pos : 0 < C₀ := by have := bdgConst_pos p; positivity
  have hqm := quasiMeasurePreserving_swap_assoc (d := d) (P := P) (μ := μT) Measure.restrict_le_self
  have hβ_sm : ∀ k t, StronglyMeasurable (fun ω => β k t ω) := fun k t =>
    (hβ.stronglyAdapted k t).mono (ℱ.le t)
  have hswap : Measurable (fun q : (Ω × ℝ≥0) × E => (q.1.2, (q.1.1, q.2))) :=
    (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hU_sm (n : ℕ) : StronglyMeasurable (fun q : (Ω × ℝ≥0) × E =>
      elemStochConv d β T (m n) (K n) (h n) (S n) (a n) (ε₀ n) q.1.2 q.1.1 q.2) := by
    have h1 := stronglyMeasurable_elemStochConv (d := d) (T := T) (m := m n) (K := K n)
      (h := h n) (S := S n) (a := a n) (ε₀ := ε₀ n) (hε₀ n) hβ_sm hβ_cont
      (fun j k α => (ha_sm n j k α).mono (ℱ.le _))
    simpa only [Function.comp_def] using h1.comp_measurable hswap
  have hH_sm (n k : ℕ) : StronglyMeasurable (fun q : (Ω × ℝ≥0) × E =>
      spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n) (S n) (a n)
        q.1.2 q.1.1 k q.2) :=
    stronglyMeasurable_spatialElemField_prod (fun j k α => (ha_sm n j k α).mono (ℱ.le _)) k
  have hH_norm (n : ℕ) := lintegral_ell2_rpow_le_of_sub_lt hp0 (hH_sm n) hF_j hIF_eq (happ_lt n)
  have hU_lp_bd (n : ℕ) :
      ∫⁻ z, ‖elemStochConv d β T (m n) (K n) (h n) (S n) (a n) (ε₀ n) z.1.2 z.1.1 z.2‖ₑ ^ p
        ∂μAll ≤ ENNReal.ofReal C * (ENNReal.ofReal (η n) + I_F) := by
    have hm := (hU_sm n).eNorm.pow_const p |>.aemeasurable (μ := μAll)
    rw [lintegral_prod _ hm, lintegral_prod _ hm.lintegral_prod_right']
    have h1 := lintegral_enorm_elemStochConv_rpow_le (m₀ := m n) (K₀ := K n) (S₀ := S n)
      hT hβ hβ_cont hp hCsq_pos.le (hε₀ n) (hL n) (hh n) hSq (ha_sm n) (ha_bdd n) (hmesh n) (hLip n)
    dsimp only at h1
    have hc_le : bdgConst p * (3 : ℝ) ^ (3 * p / 2) *
        ((L n * ((T : ℝ) / (2 : ℝ) ^ (m n))) ^ p * (T : ℝ) ^ (p / 2) +
          C_sq * ((T : ℝ) ^ (p / 2) + 1)) ≤ C₀ := by
      have := bdgConst_pos p
      exact mul_le_mul_of_nonneg_left
        (add_le_add ((hdisc n).trans (min_le_left _ _)) le_rfl) (by positivity)
    have h2 : ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2) *
          ((L n * ((T : ℝ) / (2 : ℝ) ^ (m n))) ^ p * (T : ℝ) ^ (p / 2) +
            C_sq * ((T : ℝ) ^ (p / 2) + 1))) *
          (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
            (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n) (S n)
              (a n) r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P) ≤
        ENNReal.ofReal C₀ *
          (ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal (η n) + I_F)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hc_le) (hH_norm n)
    have h3 : ENNReal.ofReal C₀ *
          (ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal (η n) + I_F)) =
        ENNReal.ofReal C * (ENNReal.ofReal (η n) + I_F) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀_pos.le]
    exact (h1.trans h2).trans_eq h3
  have hae_lp : ∀ᵐ p' : Ω × ℝ≥0 ∂(P.prod μT),
      (∀ k : ℕ, ∫⁻ x : E, ‖F p'.2 p'.1 k x‖ₑ ^ p ∂volume < ⊤) ∧ (∀ n k : ℕ, ∫⁻ x : E,
        ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n) (S n) (a n)
          p'.2 p'.1 k x‖ₑ ^ p ∂volume < ⊤) := by
    have hF_ae : ∀ᵐ p' : Ω × ℝ≥0 ∂(P.prod μT),
        ∀ k : ℕ, ∫⁻ x : E, ‖F p'.2 p'.1 k x‖ₑ ^ p ∂volume < ⊤ := by
      rw [ae_all_iff]; intro k
      have hm : AEMeasurable (fun q : (Ω × ℝ≥0) × E => ‖F q.1.2 q.1.1 k q.2‖ₑ ^ p) μAll :=
        ((hF_j k).comp_quasiMeasurePreserving hqm).eNorm.pow_const p
      have hfin : ∫⁻ p' : Ω × ℝ≥0, ∫⁻ x : E, ‖F p'.2 p'.1 k x‖ₑ ^ p ∂volume ∂(P.prod μT) ≠ ⊤ := by
        rw [lintegral_prod _ hm.lintegral_prod_right']; exact (hF_fin k).ne
      exact ae_lt_top' hm.lintegral_prod_right' hfin
    have hH_ae : ∀ᵐ p' : Ω × ℝ≥0 ∂(P.prod μT), ∀ n k : ℕ, ∫⁻ x : E,
        ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n) (S n) (a n)
          p'.2 p'.1 k x‖ₑ ^ p ∂volume < ⊤ := by
      rw [ae_all_iff]; intro n
      exact ae_lintegral_rpow_lt_top_of_ell2 hp (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hIF_fin⟩))
        (hH_sm n) (hH_norm n)
    exact hF_ae.and hH_ae
  have hIF_le : I_F ≤ ENNReal.ofReal M_F := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hIF_fin.ne]
    exact le_self_add
  have hMF_pos : 0 < M_F := by dsimp only [M_F]; linarith [ENNReal.toReal_nonneg (a := I_F)]
  have hH_bd (n : ℕ) : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
      (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n) (S n) (a n)
        r ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (ENNReal.ofReal (η n) + ENNReal.ofReal M_F) :=
    (hH_norm n).trans (mul_le_mul_right (add_le_add le_rfl hIF_le) _)
  have hU_sub (n₁ n₂ : ℕ) : ∫⁻ z,
      ‖elemStochConv d β T (m n₁) (K n₁) (h n₁) (S n₁) (a n₁) (ε₀ n₁) z.1.2 z.1.1 z.2 -
        elemStochConv d β T (m n₂) (K n₂) (h n₂) (S n₂) (a n₂) (ε₀ n₂) z.1.2 z.1.1 z.2‖ₑ ^ p
      ∂μAll ≤ ENNReal.ofReal (D * (η n₁ + η n₂)) := by
    have hm : AEMeasurable (fun z : (Ω × ℝ≥0) × E =>
        ‖elemStochConv d β T (m n₁) (K n₁) (h n₁) (S n₁) (a n₁) (ε₀ n₁) z.1.2 z.1.1 z.2 -
          elemStochConv d β T (m n₂) (K n₂) (h n₂) (S n₂) (a n₂) (ε₀ n₂) z.1.2 z.1.1 z.2‖ₑ ^ p)
        μAll := ((hU_sm n₁).sub (hU_sm n₂)).eNorm.pow_const p |>.aemeasurable
    rw [lintegral_prod _ hm, lintegral_prod _ hm.lintegral_prod_right']
    have hae_pair : ∀ᵐ p' : Ω × ℝ≥0 ∂(P.prod μT),
        (∀ k : ℕ, ∫⁻ x : E, ‖F p'.2 p'.1 k x‖ₑ ^ p ∂volume < ⊤) ∧ (∀ k : ℕ, ∫⁻ x : E,
          ‖spatialElemField (dyadicTimeGrid T (m n₁)) (2 ^ (m n₁)) (K n₁) (h n₁) (S n₁) (a n₁)
            p'.2 p'.1 k x‖ₑ ^ p ∂volume < ⊤) ∧
        (∀ k : ℕ, ∫⁻ x : E,
          ‖spatialElemField (dyadicTimeGrid T (m n₂)) (2 ^ (m n₂)) (K n₂) (h n₂) (S n₂) (a n₂)
            p'.2 p'.1 k x‖ₑ ^ p ∂volume < ⊤) :=
      hae_lp.mono fun p' ⟨h1, h2⟩ => ⟨h1, h2 n₁, h2 n₂⟩
    have hres := elemStochConv_sub_lp_bound (m₁ := m n₁) (m₂ := m n₂) (K₁ := K n₁) (K₂ := K n₂)
      (S₁ := S n₁) (S₂ := S n₂) (a₁ := a n₁) (a₂ := a n₂) hT hp hCsq_pos hMF_pos hβ hβ_cont hSq
      hF_j hF_s (hε₀ n₁) (hε₀ n₂) (hL n₁) (hL n₂) (hh n₁) (hh n₂)
      (hη_pos n₁) (hη_pos n₂) (hη_le1 n₁) (hη_le1 n₂) (ha_sm n₁) (ha_sm n₂) (ha_bdd n₁)
      (ha_bdd n₂) (hmesh n₁) (hmesh n₂) (hdisc n₁) (hdisc n₂) (hLip n₁) (hLip n₂)
      (hH_sm n₁) (hH_sm n₂) (hH_bd n₁) (hH_bd n₂)
      (hsm_lt n₁) (hsm_lt n₂) (happ_lt n₁) (happ_lt n₂) hae_pair
    exact hres
  exact ⟨hU_sm, hH_norm, hU_lp_bd, hU_sub⟩

/-- **Stochastic convolution `L^p` limit and universal a.e.-`t` pairing**: for `p ≥ 2`, `0 < δ ≤ 1`,
and `0 < T`, there exists a deterministic constant `C(d, p, T) > 0` such that for any stopped
Bessel-lifted cylindrical noise `1_{(0, τ]} J_δ σ ∈ L^p(τ; ℓ²)`, there exist a jointly
`StronglyMeasurable` field `g ∈ L^p(Ω × (0, T] × ℝ^d)` and a sequence of bounded adapted dyadic
spatial elementary approximations `(m_n, K_n, h_n, S_n, a_n)` converging to `1_{(0, τ]} J_δ σ` in
`L^p(ℓ²)` with mesh `T / 2^{m_n} → 0` such that:
1. `‖g‖_{L^p(Ω × (0, T] × ℝ^d)}^p ≤ C · ‖J_δ σ‖_{L^p(τ; ℓ²)}^p`, and
2. for a.e. `t ∈ (0, T]`, for every `ε > 0` and `ψ ∈ C_c²(ℝ^d)`, the spatial pairing
   `∫ x, g t ω x * Φ_{δ, ε, ψ} x` is the `L²(P)` limit of the corresponding elementary cylindrical
   stochastic integrals against `R_δ ⋆ (K_{max(t - u_{n,i}, 0) + ε} ⋆ (2ψ - Δψ))`. -/
theorem exists_stochasticConvol_lp_and_pairing (d : ℕ) {T : ℝ≥0} {p δ : ℝ}
    (hT : 0 < T) (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
        {τ : Ω → ℝ≥0}, IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ T) →
        ∀ {β : ℕ → ℝ≥0 → Ω → ℝ}, IsCylindricalPreBrownian ℱ β P →
        (∀ k ω, Continuous (fun r => β k r ω)) → ∀ {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
          {I : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ},
        (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          IsCylindricalWienerIntegral ℱ P T β (fun r ω k => ∫ x, σ r ω k x * φ x) (I φ)) →
        (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          ∀ r ≤ T, ∀ ω, ∀ k : ℕ, Integrable (fun x => σ r ω k x * φ x) volume) →
        (∀ k, AEStronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) =>
            besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
          (nnvolume.prod (P.prod volume))) →
        (∀ r ω k, AEStronglyMeasurable (besselPotentialOp δ (σ r ω k)) volume) →
        (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
          ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
            ∂volume ∂nnvolume ∂P < ⊤) →
        (∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
          ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
            Integrable (fun y => besselKernel δ (x - y) * σ r ω k y) volume) →
        ∃ (g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ)
          (m K : ℕ → ℕ) (h : ℕ → ℝ) (S : ℕ → Finset (Fin d → ℤ))
          (a : ℕ → ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ), StronglyMeasurable
            (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => g q.1 q.2.1 q.2.2) ∧
          (∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
              ‖g t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P ≤
            ENNReal.ofReal C *
              ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : EuclideanSpace ℝ (Fin d),
                (∑' k : ℕ, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                  ∂volume ∂nnvolume ∂P) ∧
          (∀ n, 0 < h n) ∧ (∀ n j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T (m n) j)]
            (fun ω => a n j ω k α)) ∧
          (∀ n, ∃ M : ℝ, ∀ j ω k α, |a n j ω k α| ≤ M) ∧
          Tendsto (fun n => (T : ℝ) / (2 : ℝ) ^ (m n)) atTop (𝓝 0) ∧
          Tendsto (fun n => ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
            (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n)
              (S n) (a n) r ω k y -
              (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
                (fun r => besselPotentialOp δ (σ r ω k) y) r‖ₑ ^ (2 : ℝ)) ^ (p / 2)
              ∂volume ∂nnvolume ∂P) atTop (𝓝 0) ∧
          ∀ᵐ t ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
            ∀ {ε : ℝ}, 0 < ε → ∀ {ψ : EuclideanSpace ℝ (Fin d) → ℝ},
              ContDiff ℝ 2 ψ → HasCompactSupport ψ → Tendsto (fun n => ∫⁻ ω,
                ‖(∫ x : EuclideanSpace ℝ (Fin d), g t ω x *
                    (if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ)
                      else heatKernel ε ⋆ ψ) x) -
                  cylElemIntegral β (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n)
                    (fun i ω k => ∫ y : EuclideanSpace ℝ (Fin d),
                      (∑ α ∈ S n, (spatialBox (h n) α).indicator (fun _ => a n i ω k α) y) *
                        (besselDualityKernel δ ⋆ (heatKernel
                          (max ((t : ℝ) - (dyadicTimeGrid T (m n) i : ℝ)) 0 + ε) ⋆
                            fun z => 2 * ψ z - Δ ψ z)) y) t ω‖ₑ ^ (2 : ℝ) ∂P)
                atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hp1 : 1 ≤ p := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  obtain ⟨C_sq, hCsq_pos, hSq_all⟩ := exists_lintegral_eStochasticSquareOp_rpow_le d hp
  have hSq := fun {H : ℕ → ℝ × E → ℝ} (hH : ∀ k, AEStronglyMeasurable (H k) volume) =>
    hSq_all hT_pos hH
  set C₀ : ℝ := bdgConst p * (3 : ℝ) ^ (3 * p / 2) * (1 + C_sq * ((T : ℝ) ^ (p / 2) + 1))
  set C : ℝ := C₀ * (2 : ℝ) ^ (3 * p / 2)
  have hC_pos : 0 < C := by have := bdgConst_pos p; positivity
  refine ⟨C, hC_pos, fun {Ω} {mΩ} {ℱ} {P} {τ} hτ hτT {β} hβ hβ_cont {σ} {I} hI hσ_loc
      hG_joint hG_sec hG_fin hσ_ae => ?_⟩
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let F : ℝ≥0 → Ω → ℕ → E → ℝ := fun r ω k x =>
    (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun r => besselPotentialOp δ (σ r ω k) x) r
  let I_F : ℝ≥0∞ := ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ x : E,
    (∑' k : ℕ, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P
  have hIF_eq : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
      (∑' k : ℕ, ‖F r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P = I_F := by
    refine lintegral_congr fun ω => ?_
    have hsub : Set.Ioc (0 : ℝ≥0) (τ ω) ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_right (hτT ω)
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r => ?_
    by_cases hrτ : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
    · simp only [Set.indicator_of_mem hrτ, Set.indicator_of_mem (hsub hrτ), F]
    · by_cases hrT : r ∈ Set.Ioc (0 : ℝ≥0) T
      · simp only [Set.indicator_of_mem hrT, Set.indicator_of_notMem hrτ, F, eNorm_zero,
          ENNReal.zero_rpow_of_pos two_pos, tsum_zero, ENNReal.zero_rpow_of_pos hp2_pos,
          lintegral_zero]
      · simp only [Set.indicator_of_notMem hrT, Set.indicator_of_notMem hrτ]
  have hF_prop := fun k => stopped_besselPotential_lp_props hp hτ hτT hG_joint hG_sec hG_fin k
  let η : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  have hη_pos (n : ℕ) : 0 < η n := by dsimp only [η]; positivity
  have hη_le1 (n : ℕ) : η n ≤ 1 := by dsimp only [η]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hη_anti : Antitone η := fun i j hij =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hij 1)
  have hη_lim : Tendsto η atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨ε₀, L, m, K, h, S, a, hε₀, hε₀_le, hL, hh, ha_sm, ha_bdd, hmesh, hdisc, hLip,
      hsm_lt, happ_lt⟩ :=
    exists_dyadic_elemApprox_seq hT hp hδ0 hδ1 hτ hτT hβ hβ_cont hI hσ_loc
      hG_joint hG_sec hG_fin hσ_ae hη_pos
  obtain ⟨hU_sm, hH_norm, hU_lp_bd, hU_sub_bd⟩ :=
    elemStochConv_seq_lp_and_cauchy_bounds hT hp hCsq_pos hβ hβ_cont hSq hG_fin hIF_eq
      (fun k => (hF_prop k).1) (fun r ω k => (hF_prop k).2.1 r ω) (fun k => (hF_prop k).2.2)
      hη_pos hη_le1 hε₀ hL hh ha_sm ha_bdd hmesh hdisc hLip hsm_lt happ_lt
  have hD_pos : 0 < bdgConst p * (3 : ℝ) ^ (3 * p / 2) *
      ((2 : ℝ) ^ (3 * p / 2) * (1 + (I_F.toReal + 1)) +
        C_sq * ((T : ℝ) ^ (p / 2) + 1) * (2 : ℝ) ^ (3 * p + 1)) := by
    have := bdgConst_pos p; have := ENNReal.toReal_nonneg (a := I_F); positivity
  obtain ⟨g, φ, hφ_strict, hg_sm, hg_lp_bd, ht_ae⟩ :=
    exists_lp_limit_and_ae_time_conv hp1 hD_pos hG_fin hη_pos hη_anti hη_lim
      hU_sm hU_lp_bd hU_sub_bd
  have hg_joint_sm : StronglyMeasurable (fun q : ℝ≥0 × Ω × E => g q.1 q.2.1 q.2.2) :=
    hg_sm.comp_measurable (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
  refine ⟨g, fun k => m (φ k), fun k => K (φ k), fun k => h (φ k), fun k => S (φ k),
    fun k => a (φ k), hg_joint_sm, hg_lp_bd, fun k => hh (φ k), fun k => ha_sm (φ k),
    fun k => ha_bdd (φ k), ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hη_lim.comp hφ_strict.tendsto_atTop) (fun _ => by positivity)
      fun k => (hmesh (φ k)).trans (hε₀_le (φ k))
  · have hηφ_enn : Tendsto (fun k => ENNReal.ofReal (η (φ k))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hη_lim.comp hφ_strict.tendsto_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hηφ_enn
      (fun _ => bot_le) fun k => (happ_lt (φ k)).le
  · filter_upwards [ht_ae] with t ⟨ht_mem, hgt_fin, hUt_fin, hdiff_lim⟩
    intro ε hε ψ hψ hc
    have hε₀_lim : Tendsto (fun k => ε₀ (φ k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hη_lim.comp hφ_strict.tendsto_atTop) (fun k => (hε₀ (φ k)).le) (fun k => hε₀_le (φ k))
    have hH_bd1 (k : ℕ) := (hH_norm (φ k)).trans (mul_le_mul_right
      (add_le_add (ENNReal.ofReal_le_ofReal (hη_le1 (φ k))) le_rfl) _)
    exact elemStochConv_pairing_at_time (m := fun k => m (φ k)) (K := fun k => K (φ k))
      (S := fun k => S (φ k)) (a := fun k => a (φ k)) hT hp hδ0 hδ1 hβ hβ_cont hG_fin hg_sm
      (fun k => hε₀ (φ k)) hε₀_lim (fun k => hh (φ k)) (fun k => ha_sm (φ k))
      (fun k => ha_bdd (φ k)) (fun k => hU_sm (φ k)) hH_bd1 ht_mem.2 hgt_fin hUt_fin
      hdiff_lim hε hψ hc

end StochasticMildLimit

end ProbabilityTheory
