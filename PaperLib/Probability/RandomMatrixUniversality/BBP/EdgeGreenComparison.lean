module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedEnsemble

import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceBlockLaw
import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceEdgeBound
import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceLocalLaw
import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeCutoffSqueeze
import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeBoundDecay
import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeGreenDerivative
import PaperLib.Probability.RandomMatrixUniversality.BBP.FredholmKernel
import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreDeterminantal

/-!
# Unspiked Tracy--Widom Edge Universality via Green Function Comparison

This module completes the unspiked soft-edge Tracy--Widom universality proof for general sample
covariance data ensembles (`IsSampleCovarianceDataEnsemble`) in both real (`β = 1`, GOE) and
complex (`β = 2`, GUE) symmetry classes:

* `ProbabilityTheory.exists_aspectRatio_bounds_of_tendsto`: uniform positive aspect-ratio bounds
  `0 < γMin ≤ pDim n / n ≤ γMax` for convergent aspect ratios.
* `ProbabilityTheory.tendsto_sampleCov_bbpRescaled_tracyWidomGOE`: unspiked Tracy--Widom `F₁`
  convergence for real sample covariance ensembles.
* `ProbabilityTheory.tendsto_sampleCov_bbpRescaled_tracyWidomGUE`: unspiked Tracy--Widom `F₂`
  convergence for complex sample covariance ensembles.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Aspect-ratio bounds and deterministic MP edge estimates -/

section Helpers

/-- Any convergent positive sequence of aspect ratios `pDim n / n → γ > 0` with `1 ≤ pDim n`
for all `n ≥ 1` admits uniform positive bounds `0 < γMin ≤ γ ≤ γMax` with
`γMin ≤ pDim n / n ≤ γMax` for every `n ≥ 1`. -/
theorem exists_aspectRatio_bounds_of_tendsto {pDim : ℕ → ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    (hp : ∀ n ≥ 1, 1 ≤ pDim n) :
    ∃ γMin γMax : ℝ, 0 < γMin ∧ γMin ≤ γ ∧ γ ≤ γMax ∧
      ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax := by
  have hev : ∀ᶠ n : ℕ in atTop, (pDim n : ℝ) / n ∈ Set.Ioo (γ / 2) (2 * γ) :=
    hratio.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let N : ℕ := max N₀ 2
  have hne : (Finset.Ico 1 N).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let γMin : ℝ := min (γ / 2) ((Finset.Ico 1 N).inf' hne fun k ↦ (pDim k : ℝ) / k)
  let γMax : ℝ := max (2 * γ) ((Finset.Ico 1 N).sup' hne fun k ↦ (pDim k : ℝ) / k)
  have hγMin_pos : 0 < γMin := by
    refine lt_min (by linarith) ((Finset.lt_inf'_iff hne).mpr fun k hk ↦ ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    exact div_pos (Nat.cast_pos.mpr (hp k hk1)) (Nat.cast_pos.mpr hk1)
  refine ⟨γMin, γMax, hγMin_pos, (min_le_left _ _).trans (show γ / 2 ≤ γ by linarith),
    (show γ ≤ 2 * γ by linarith).trans (le_max_left _ _), fun n hn1 ↦ ?_⟩
  by_cases hn : n < N
  · have hmem : n ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hn1, hn⟩
    exact ⟨(min_le_right _ _).trans (Finset.inf'_le _ hmem),
      (Finset.le_sup' (fun k ↦ (pDim k : ℝ) / k) hmem).trans (le_max_right _ _)⟩
  · have hmem := hN₀ n (le_trans (le_max_left _ _) (not_lt.mp hn))
    exact ⟨(min_le_left _ _).trans hmem.1.le, hmem.2.le.trans (le_max_left _ _)⟩

private lemma tendsto_natCast_rpow_neg {α : ℝ} (hα : α < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (neg_pos.mpr hα)).comp tendsto_natCast_atTop_atTop |>.congr fun n ↦ by
    rw [Function.comp_apply, neg_neg]

private lemma tendsto_const_mul_rpow_neg (C : ℝ) {α : ℝ} (hα : α < 0) :
    Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ α) atTop (nhds 0) := by
  simpa only [mul_zero] using (tendsto_natCast_rpow_neg hα).const_mul C

private lemma rpow_le_of_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    (n : ℝ) ^ a ≤ (n : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab

private lemma rpow_mul_rpow {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ (a + b) :=
  (Real.rpow_add (Nat.cast_pos.mpr hn) a b).symm

private lemma rpow_pow_nat {n : ℕ} (hn : 1 ≤ n) (a : ℝ) (k : ℕ) :
    ((n : ℝ) ^ a) ^ k = (n : ℝ) ^ ((k : ℝ) * a) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_natCast ((n : ℝ) ^ a) k, ← Real.rpow_mul hn0.le, mul_comm]

private lemma sqrt_mul_rpow {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) (a : ℝ) :
    Real.sqrt (C * (n : ℝ) ^ a) = Real.sqrt C * (n : ℝ) ^ (a / 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow ((n : ℝ) ^ a), ← Real.rpow_mul hn0.le,
    show a * (1 / 2) = a / 2 by ring]

private lemma norm_ofReal_add_mul_I_le {E η : ℝ} (hE : 0 ≤ E) (hη : 0 ≤ η) :
    ‖(E : ℂ) + (η : ℂ) * I‖ ≤ E + η := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg hE, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hη, Complex.norm_I, mul_one]

private lemma mp_edge_deterministic_bounds {γMin γMax γn E η : ℝ}
    (hγMin : 0 < γMin) (hγ_lo : γMin ≤ γn) (hγ_hi : γn ≤ γMax)
    (hE_lo : (1 : ℝ) / 2 ≤ E) (hE_hi : E ≤ marchenkoPasturUpperEdge γMax + 1)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) :
    let aUmax := marchenkoPasturUpperEdge γMax
    let C₀ := max 1 (max (2 * (1 + (Real.sqrt γMin)⁻¹)) (1 + Real.sqrt γMax))
    let w : ℂ := (E : ℂ) + (η : ℂ) * I
    ‖mpStieltjesScaled 1 γn w‖ ≤ C₀ ∧
    ‖w * mpCompanionScaled 1 γn w‖ ≤ C₀ ∧
    0 < (mpStieltjesScaled 1 γn w).im ∧
    (mpStieltjesScaled 1 γn w).im ≤
      C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * (|E - marchenkoPasturUpperEdge γn| + η)) ∧
    0 < (w * mpCompanionScaled 1 γn w).im ∧
    (w * mpCompanionScaled 1 γn w).im ≤
      (aUmax + 3 + Real.sqrt γMax) ^ 2 * (mpStieltjesScaled 1 γn w).im := by
  intro aUmax C₀ w
  have hγn_pos : 0 < γn := hγMin.trans_le hγ_lo
  have hw_im : w.im = η := by simp [w]
  have hw_im_pos : 0 < w.im := by rw [hw_im]; exact hη_pos
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_im_pos
  have hw_ge : (1 : ℝ) / 2 ≤ ‖w‖ := by
    have := Complex.re_le_norm w
    have hre : w.re = E := by simp [w]
    linarith
  have hw_le : ‖w‖ ≤ aUmax + 2 :=
    (norm_ofReal_add_mul_I_le (by linarith) hη_pos.le).trans (by linarith)
  have hsqrt_le : Real.sqrt γn ≤ Real.sqrt γMax := Real.sqrt_le_sqrt hγ_hi
  have hinv_sqrt_le : (Real.sqrt γn)⁻¹ ≤ (Real.sqrt γMin)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hγMin) (Real.sqrt_le_sqrt hγ_lo)
  have hm_norm : ‖mpStieltjesScaled 1 γn w‖ ≤ C₀ := by
    have h1 := norm_mpStieltjesScaled_le zero_lt_one hγn_pos hw_im_pos
    have h2 : (1 + (Real.sqrt γn)⁻¹) / ‖w‖ ≤ 2 * (1 + (Real.sqrt γMin)⁻¹) := by
      calc (1 + (Real.sqrt γn)⁻¹) / ‖w‖
          ≤ (1 + (Real.sqrt γMin)⁻¹) / ((1 : ℝ) / 2) :=
            div_le_div₀ (by positivity) (by linarith) (by norm_num) hw_ge
        _ = 2 * (1 + (Real.sqrt γMin)⁻¹) := by ring
    exact h1.trans (h2.trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hmc_norm : ‖w * mpCompanionScaled 1 γn w‖ ≤ C₀ :=
    (norm_mul_mpCompanionScaled_le zero_lt_one hγn_pos hw_im_pos).trans
      ((by linarith : 1 + Real.sqrt γn ≤ 1 + Real.sqrt γMax).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  have hm_im_pos : 0 < (mpStieltjesScaled 1 γn w).im :=
    im_mpStieltjesScaled_pos zero_lt_one hw_im_pos
  have hm_im_le : (mpStieltjesScaled 1 γn w).im ≤
      C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * (|E - marchenkoPasturUpperEdge γn| + η)) := by
    have h1 := im_mpStieltjesScaled_le_mul_norm_denom zero_lt_one hγn_pos.le hw_im_pos
    rw [norm_mpStabilityDenom zero_lt_one hγn_pos.le hw_im_pos] at h1
    simp only [one_pow, one_mul] at h1
    have haL_le : marchenkoPasturLowerEdge γn ≤ aUmax := by
      have h1' : marchenkoPasturLowerEdge γn ≤ marchenkoPasturUpperEdge γn := by
        rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
        nlinarith [Real.sqrt_nonneg γn]
      have h2' : marchenkoPasturUpperEdge γn ≤ aUmax := by
        dsimp only [aUmax]; rw [marchenkoPasturUpperEdge_def, marchenkoPasturUpperEdge_def]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      exact h1'.trans h2'
    have hnormL : ‖w - (marchenkoPasturLowerEdge γn : ℂ)‖ ≤ 2 * aUmax + 2 := by
      calc ‖w - (marchenkoPasturLowerEdge γn : ℂ)‖
          ≤ ‖w‖ + ‖(marchenkoPasturLowerEdge γn : ℂ)‖ := norm_sub_le _ _
        _ = ‖w‖ + marchenkoPasturLowerEdge γn := by
              rw [Complex.norm_real, Real.norm_of_nonneg (marchenkoPasturLowerEdge_nonneg γn)]
        _ ≤ 2 * aUmax + 2 := by linarith
    have hnormU : ‖w - (marchenkoPasturUpperEdge γn : ℂ)‖ ≤
        |E - marchenkoPasturUpperEdge γn| + η := by
      have hrew : w - (marchenkoPasturUpperEdge γn : ℂ) =
          ((E - marchenkoPasturUpperEdge γn : ℝ) : ℂ) + (η : ℂ) * I := by
        dsimp only [w]; push_cast; ring
      rw [hrew]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hη_pos.le, Complex.norm_I, mul_one]
    have hsqrt_prod := Real.sqrt_le_sqrt (mul_le_mul hnormL hnormU (norm_nonneg _)
      (by linarith [marchenkoPasturUpperEdge_pos γMax]))
    exact h1.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm_norm 2) hsqrt_prod
      (Real.sqrt_nonneg _) (sq_nonneg C₀))
  have hmc_im_eq : (w * mpCompanionScaled 1 γn w).im =
      γn * (1 + w * mpStieltjesScaled 1 γn w).im := by
    rw [mul_mpCompanionScaled_eq hw_ne, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.im_ofReal_mul]
  have hmc_im_pos : 0 < (w * mpCompanionScaled 1 γn w).im := by
    rw [hmc_im_eq]
    exact mul_pos hγn_pos (im_one_add_mul_mpStieltjesScaled_pos zero_lt_one hγn_pos.le hw_im_pos)
  have hmc_im_le : (w * mpCompanionScaled 1 γn w).im ≤
      (aUmax + 3 + Real.sqrt γMax) ^ 2 * (mpStieltjesScaled 1 γn w).im := by
    rw [hmc_im_eq]
    have h1 := im_one_add_mul_mpStieltjesScaled_le zero_lt_one hγn_pos.le hw_im_pos
    simp only [one_pow, one_mul] at h1
    have h2 : ‖(mpStieltjesScaled 1 γn w)⁻¹‖ ≤ aUmax + 3 + Real.sqrt γMax := by
      have hinv := norm_inv_mpStieltjesScaled_le zero_lt_one hγn_pos hw_im_pos
      simp only [one_pow, one_mul] at hinv; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) h2 2) hm_im_pos.le)
  exact ⟨hm_norm, hmc_norm, hm_im_pos, hm_im_le, hmc_im_pos, hmc_im_le⟩

/-! ### Section 2: Uniform-in-`θ` local-law pushforward -/

private lemma measurableSet_allBlocks_good {p n : ℕ} {w : ℂ} (hw : w.im ≠ 0) (m mc : ℂ) (B : ℝ) :
    MeasurableSet {Y : Fin p → Fin n → ℂ |
      (∀ i j : Fin p,
        ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl j) -
          (if i = j then m else 0)‖ ≤ B) ∧
      (∀ μ₁ ν₁ : Fin n,
        ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inr ν₁) -
          (if μ₁ = ν₁ then mc else 0)‖ ≤ B) ∧
      (∀ (i : Fin p) (μ₁ : Fin n),
        ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ B ∧
        ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ B)} := by
  have hcont (a b : Fin p ⊕ Fin n) : Continuous (fun Y : Fin p → Fin n → ℂ ↦
      Matrix.linearizedResolvent (Matrix.of Y) w a b) :=
    Matrix.continuous_linearizedResolvent_matrix hw a b
  have hcl (a b : Fin p ⊕ Fin n) (c : ℂ) : MeasurableSet {Y : Fin p → Fin n → ℂ |
      ‖Matrix.linearizedResolvent (Matrix.of Y) w a b - c‖ ≤ B} :=
    (isClosed_le ((hcont a b).sub continuous_const).norm continuous_const).measurableSet
  have h1 : MeasurableSet {Y : Fin p → Fin n → ℂ | ∀ i j : Fin p,
      ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl j) -
        (if i = j then m else 0)‖ ≤ B} := by
    convert MeasurableSet.iInter fun i : Fin p ↦ MeasurableSet.iInter fun j : Fin p ↦
      hcl (Sum.inl i) (Sum.inl j) (if i = j then m else 0) using 1; ext Y; simp
  have h2 : MeasurableSet {Y : Fin p → Fin n → ℂ | ∀ μ₁ ν₁ : Fin n,
      ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inr ν₁) -
        (if μ₁ = ν₁ then mc else 0)‖ ≤ B} := by
    convert MeasurableSet.iInter fun μ₁ : Fin n ↦ MeasurableSet.iInter fun ν₁ : Fin n ↦
      hcl (Sum.inr μ₁) (Sum.inr ν₁) (if μ₁ = ν₁ then mc else 0) using 1; ext Y; simp
  have h3 : MeasurableSet {Y : Fin p → Fin n → ℂ | ∀ (i : Fin p) (μ₁ : Fin n),
      ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ B ∧
      ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ B} := by
    convert MeasurableSet.iInter fun i : Fin p ↦ MeasurableSet.iInter fun μ₁ : Fin n ↦
      (hcl (Sum.inl i) (Sum.inr μ₁) 0).inter (hcl (Sum.inr μ₁) (Sum.inl i) 0) using 1; ext Y; simp
  exact h1.inter (h2.inter h3)

/-- Transfers `product_entry_linearizedResolvent_local_law` (with a fixed `θ`-independent `N₀`)
to `ResolventLocalGood` for any `IsSampleCovarianceDataEnsemble` with moment bound `μ_t`. -/
private lemma real_compl_resolventLocalGood_le_of_product {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} {τ ε D : ℝ} {μ_t : ℕ → ℝ}
    {A : Ω → Matrix (Fin p) (Fin n) ℂ}
    (haem : ∀ i j, AEMeasurable (fun ω ↦ A ω i j) P)
    (hind : iIndepFun (fun (idx : Fin p × Fin n) ω ↦ A ω idx.1 idx.2) P)
    (hmean : ∀ i j, ∫ ω, A ω i j ∂P = 0)
    (hvar : ∀ i j, ∫ ω, ‖A ω i j‖ ^ 2 ∂P = (n : ℝ)⁻¹)
    (hmom : ∀ k ≥ 1, 0 < μ_t k ∧ ∀ i j,
      MemLp (fun ω ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * A ω i j) k P ∧
      ∫ ω, ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * A ω i j‖ ^ k ∂P ≤ μ_t k)
    (hprod : ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ_t r) →
      ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      (Measure.pi (entryRowMeasure ν)).real {Y : Fin p → Fin n → ℂ |
        (∀ i j : Fin p,
          ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl j) -
            (if i = j then mpStieltjesScaled 1 ((p : ℝ) / n) w else 0)‖ ≤
            (n : ℝ) ^ ε * mpControl 1 ((p : ℝ) / n) n w) ∧
        (∀ μ₁ ν₁ : Fin n,
          ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inr ν₁) -
            (if μ₁ = ν₁ then w * mpCompanionStieltjesScaled 1 ((p : ℝ) / n) w else 0)‖ ≤
            (n : ℝ) ^ ε * mpControl 1 ((p : ℝ) / n) n w) ∧
        (∀ (i : Fin p) (μ₁ : Fin n),
          ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inr μ₁)‖ ≤
            (n : ℝ) ^ ε * mpControl 1 ((p : ℝ) / n) n w ∧
          ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inl i)‖ ≤
            (n : ℝ) ^ ε * mpControl 1 ((p : ℝ) / n) n w)}ᶜ ≤ (n : ℝ) ^ (-D))
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ mpSpectralDomain n τ) (hw₂ : w₂ ∈ mpSpectralDomain n τ)
    {Ψ : ℝ} (hΨ₁ : (n : ℝ) ^ ε * mpControl 1 ((p : ℝ) / n) n w₁ ≤ Ψ)
    (hΨ₂ : (n : ℝ) ^ ε * mpControl 1 ((p : ℝ) / n) n w₂ ≤ Ψ) :
    let γn : ℝ := (p : ℝ) / n
    P.real {ω | ¬Matrix.ResolventLocalGood (A ω) w₁ w₂
      (mpStieltjesScaled 1 γn w₁) (mpStieltjesScaled 1 γn w₂)
      (w₁ * mpCompanionScaled 1 γn w₁) (w₂ * mpCompanionScaled 1 γn w₂) Ψ} ≤
      2 * (n : ℝ) ^ (-D) := by
  intro γn
  let ν : Fin p → Fin n → Measure ℂ := fun i j ↦ P.map (fun ω ↦ A ω i j)
  have hmean_ν (i : Fin p) (j : Fin n) : ∫ z, z ∂(ν i j) = 0 := by
    change ∫ z, id z ∂(P.map (fun ω ↦ A ω i j)) = 0
    rw [integral_map (haem i j) aestronglyMeasurable_id]; exact hmean i j
  have hvar_ν (i : Fin p) (j : Fin n) : ∫ z, ‖z‖ ^ 2 ∂(ν i j) = (n : ℝ)⁻¹ := by
    have hc : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
    dsimp only [ν]; rw [integral_map (haem i j) hc.aestronglyMeasurable]; exact hvar i j
  have hmom_ν (i : Fin p) (j : Fin n) (r : ℕ) (hr : 1 ≤ r) :
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i j) ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i j) ≤ μ_t r := by
    obtain ⟨_, hmem_r⟩ := hmom r hr
    have hcont : Continuous (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) :=
      ((continuous_const.mul continuous_id).norm).pow r
    have hint_P : Integrable (fun ω ↦ ‖((Real.sqrt n : ℝ) : ℂ) * A ω i j‖ ^ r) P :=
      (hmem_r i j).1.integrable_norm_pow (Nat.cast_ne_zero.mpr (by omega))
    refine ⟨(integrable_map_measure hcont.aestronglyMeasurable (haem i j)).mpr hint_P, ?_⟩
    dsimp only [ν]; rw [integral_map (haem i j) hcont.aestronglyMeasurable]
    exact (hmem_r i j).2
  let Φ : Ω → Fin p → Fin n → ℂ := fun ω i j ↦ A ω i j
  have hΦ_aem : AEMeasurable Φ P :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ haem i j
  have hmap_eq : P.map Φ = Measure.pi (entryRowMeasure ν) := by
    refine @eq_pi_entryRowMeasure_of_map_uncurry p n _ ν
      (fun i j ↦ (Measure.isProbabilityMeasure_map_iff (haem i j)).mpr inferInstance) ?_
    let g : (Fin p → Fin n → ℂ) → (Fin p × Fin n → ℂ) := fun Y idx ↦ Y idx.1 idx.2
    have hg : Measurable g :=
      measurable_pi_iff.mpr fun idx ↦ (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)
    rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hΦ_aem]
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun idx : Fin p × Fin n ↦
      haem idx.1 idx.2)).mp hind
  let E_of : ℂ → Set Ω := fun w ↦ {ω |
    (∀ i j : Fin p,
      ‖Matrix.linearizedResolvent (A ω) w (Sum.inl i) (Sum.inl j) -
        (if i = j then mpStieltjesScaled 1 γn w else 0)‖ ≤
        (n : ℝ) ^ ε * mpControl 1 γn n w) ∧
    (∀ μ₁ ν₁ : Fin n,
      ‖Matrix.linearizedResolvent (A ω) w (Sum.inr μ₁) (Sum.inr ν₁) -
        (if μ₁ = ν₁ then w * mpCompanionScaled 1 γn w else 0)‖ ≤
        (n : ℝ) ^ ε * mpControl 1 γn n w) ∧
    (∀ (i : Fin p) (μ₁ : Fin n),
      ‖Matrix.linearizedResolvent (A ω) w (Sum.inl i) (Sum.inr μ₁)‖ ≤
        (n : ℝ) ^ ε * mpControl 1 γn n w ∧
      ‖Matrix.linearizedResolvent (A ω) w (Sum.inr μ₁) (Sum.inl i)‖ ≤
        (n : ℝ) ^ ε * mpControl 1 γn n w)}
  have hbound_w : ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ → P.real (E_of w)ᶜ ≤ (n : ℝ) ^ (-D) := by
    intro w hw
    have hlaw := @hprod ν
      (fun i j ↦ (Measure.isProbabilityMeasure_map_iff (haem i j)).mpr inferInstance)
      hmean_ν hvar_ν hmom_ν w hw
    let S : Set (Fin p → Fin n → ℂ) := {Y |
      (∀ i j : Fin p,
        ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl j) -
          (if i = j then mpStieltjesScaled 1 γn w else 0)‖ ≤
          (n : ℝ) ^ ε * mpControl 1 γn n w) ∧
      (∀ μ₁ ν₁ : Fin n,
        ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inr ν₁) -
          (if μ₁ = ν₁ then w * mpCompanionScaled 1 γn w else 0)‖ ≤
          (n : ℝ) ^ ε * mpControl 1 γn n w) ∧
      (∀ (i : Fin p) (μ₁ : Fin n),
        ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inr μ₁)‖ ≤
          (n : ℝ) ^ ε * mpControl 1 γn n w ∧
        ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inl i)‖ ≤
          (n : ℝ) ^ ε * mpControl 1 γn n w)}
    have hS_meas : MeasurableSet S :=
      measurableSet_allBlocks_good ((mpSpectralDomain_def n τ w).mp hw).1.ne' _ _ _
    have hpre : (E_of w)ᶜ = Φ ⁻¹' Sᶜ := by
      ext ω; have hof : Matrix.of (Φ ω) = A ω := rfl
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, E_of, S, hof]
    rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ_aem hS_meas.compl, hmap_eq,
      ← measureReal_def]
    have hmc_eq : mpCompanionScaled 1 γn w = mpCompanionStieltjesScaled 1 γn w := by
      rw [mpCompanionScaled_def, mpCompanionStieltjesScaled_def]
    dsimp only [S]; simpa only [hmc_eq] using hlaw
  have hsub : {ω | ¬Matrix.ResolventLocalGood (A ω) w₁ w₂
      (mpStieltjesScaled 1 γn w₁) (mpStieltjesScaled 1 γn w₂)
      (w₁ * mpCompanionScaled 1 γn w₁) (w₂ * mpCompanionScaled 1 γn w₂) Ψ} ⊆
      (E_of w₁)ᶜ ∪ (E_of w₂)ᶜ := by
    intro ω hω; by_contra hmem
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hmem
    obtain ⟨h1, h2⟩ := hmem
    apply hω; rw [Matrix.resolventLocalGood_def]
    refine ⟨fun i ↦ ⟨by simpa using (h1.1 i i).trans hΨ₁, by simpa using (h2.1 i i).trans hΨ₂⟩,
      fun μ₁ ↦ ⟨by simpa using (h1.2.1 μ₁ μ₁).trans hΨ₁, by simpa using (h2.2.1 μ₁ μ₁).trans hΨ₂⟩,
      fun a b hab ↦ ⟨?_, ?_⟩⟩
    · rcases a with i | μ₁ <;> rcases b with j | ν₁
      · have hij : i ≠ j := fun h ↦ hab (congrArg Sum.inl h)
        simpa only [hij, ↓reduceIte, sub_zero] using (h1.1 i j).trans hΨ₁
      · exact (h1.2.2 i ν₁).1.trans hΨ₁
      · exact (h1.2.2 j μ₁).2.trans hΨ₁
      · have hμν : μ₁ ≠ ν₁ := fun h ↦ hab (congrArg Sum.inr h)
        simpa only [hμν, ↓reduceIte, sub_zero] using (h1.2.1 μ₁ ν₁).trans hΨ₁
    · rcases a with i | μ₁ <;> rcases b with j | ν₁
      · have hij : i ≠ j := fun h ↦ hab (congrArg Sum.inl h)
        simpa only [hij, ↓reduceIte, sub_zero] using (h2.1 i j).trans hΨ₂
      · exact (h2.2.2 i ν₁).1.trans hΨ₂
      · exact (h2.2.2 j μ₁).2.trans hΨ₂
      · have hμν : μ₁ ≠ ν₁ := fun h ↦ hab (congrArg Sum.inr h)
        simpa only [hμν, ↓reduceIte, sub_zero] using (h2.2.1 μ₁ ν₁).trans hΨ₂
  calc P.real _ ≤ P.real ((E_of w₁)ᶜ ∪ (E_of w₂)ᶜ) := measureReal_mono hsub
    _ ≤ P.real (E_of w₁)ᶜ + P.real (E_of w₂)ᶜ := measureReal_union_le _ _
    _ ≤ (n : ℝ) ^ (-D) + (n : ℝ) ^ (-D) := add_le_add (hbound_w hw₁) (hbound_w hw₂)
    _ = 2 * (n : ℝ) ^ (-D) := by ring

/-! ### Section 4: Local-law hypotheses and squeezing parameter verification -/

private lemma tendsto_upperEdge_rigid_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    {γMin γMax : ℝ} (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hX : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ∃ hp : 0 < pDim n,
      marchenkoPasturUpperEdge ((pDim n : ℝ) / n) + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) / 2 <
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩}) atTop (nhds 0) := by
  obtain ⟨N₀, hN₀, hbd⟩ := sampleCovariance_upperEdge_eigenvalue_bound hγMin hγ_le hX hγ_bounds
    (show (0 : ℝ) < 1 / 240 by norm_num) (show (0 : ℝ) < 2 by norm_num)
  have h240 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 240) ≤
        (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) / 2 := by
    have h0 := (tendsto_natCast_rpow_neg (show -(1 : ℝ) / 240 < 0 by norm_num)).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [eventually_ge_atTop 1, h0] with n hn1 hlt
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsplit : (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 240) =
        (n : ℝ) ^ (-(1 : ℝ) / 240) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := by
      rw [rpow_mul_rpow hn1]; congr 1; ring
    rw [hsplit]
    have hp : 0 ≤ (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := Real.rpow_nonneg hn0.le _
    nlinarith
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    (tendsto_natCast_rpow_neg (show -(2 : ℝ) < 0 by norm_num))
  filter_upwards [eventually_ge_atTop N₀, h240] with n hn hle
  refine (measureReal_mono ?_).trans (hbd n hn)
  rintro ω ⟨hp, hgt⟩; exact ⟨hp, by linarith⟩

private lemma tendsto_im_trace_bad_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    {γ γMin γMax : ℝ} (hγ : 0 < γ) (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    (hX : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax) (s : ℝ) :
    let E₁ : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
      s * marchenkoPasturEdgeScale ((pDim n : ℝ) / n) * (n : ℝ) ^ (-(2 : ℝ) / 3)
    let E₂ : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
      (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120)
    let ℓ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 120)
    let η : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 - (5 : ℝ) / 120)
    Tendsto (fun n : ℕ ↦ (P n).real {ω | (1 : ℝ) / 3 <
      (2 / Real.pi) * (η n / ℓ n) * (E₂ n - E₁ n) *
        ((Matrix.sampleCovResolvent (X n ω) ((E₁ n : ℂ) + (ℓ n : ℂ) * I)).trace).im})
      atTop (nhds 0) := by
  intro E₁ E₂ ℓ η
  set aUmax : ℝ := marchenkoPasturUpperEdge γMax
  set C₀ : ℝ := max 1 (max (2 * (1 + (Real.sqrt γMin)⁻¹)) (1 + Real.sqrt γMax))
  set τ_dom : ℝ := min ((1 : ℝ) / 4) ((aUmax + 3)⁻¹)
  have haU_ge1 : 1 ≤ aUmax := one_le_marchenkoPasturUpperEdge γMax
  have hτ_pos : 0 < τ_dom := lt_min (by norm_num) (inv_pos.mpr (by linarith))
  have hτ_lt1 : τ_dom < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hτ_inv : aUmax + 3 ≤ τ_dom⁻¹ := by
    rw [← inv_inv (aUmax + 3)]; exact inv_anti₀ hτ_pos (min_le_right _ _)
  obtain ⟨N₀, hN₀, hlaw⟩ := sampleCovariance_local_marchenko_pastur_law hγMin hγ_le hX hγ_bounds
    ⟨hτ_pos, hτ_lt1⟩ (show (0 : ℝ) < 1 / 240 by norm_num) (show (0 : ℝ) < 2 by norm_num)
  have hσ_lim : Tendsto (fun n : ℕ ↦ marchenkoPasturEdgeScale ((pDim n : ℝ) / n)) atTop
      (nhds (marchenkoPasturEdgeScale γ)) :=
    (continuousOn_marchenkoPasturEdgeScale.continuousAt (Ioi_mem_nhds hγ)).tendsto.comp hratio
  set S_bd : ℝ := (|s| + 1) * (marchenkoPasturEdgeScale γ + 1) + 1
  have hS_pos : 0 < S_bd := by have := marchenkoPasturEdgeScale_pos hγ; positivity
  have hσ_ev : ∀ᶠ n : ℕ in atTop,
      0 < marchenkoPasturEdgeScale ((pDim n : ℝ) / n) ∧
      marchenkoPasturEdgeScale ((pDim n : ℝ) / n) ≤ marchenkoPasturEdgeScale γ + 1 := by
    filter_upwards [hσ_lim.eventually (Ioo_mem_nhds (by linarith [marchenkoPasturEdgeScale_pos hγ] :
      (0 : ℝ) < marchenkoPasturEdgeScale γ) (by linarith :
      marchenkoPasturEdgeScale γ < marchenkoPasturEdgeScale γ + 1))] with n hn
    exact ⟨hn.1, hn.2.le⟩
  have hshift_small : ∀ᶠ n : ℕ in atTop,
      S_bd * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 2 ∧ S_bd * (n : ℝ) ^ (-(1 : ℝ) / 120) ≤ 1 := by
    have h1 := (tendsto_const_mul_rpow_neg S_bd (show -(2 : ℝ) / 3 < 0 by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have h2 := (tendsto_const_mul_rpow_neg S_bd (show -(1 : ℝ) / 120 < 0 by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h1, h2] with n ha hb using ⟨ha.le, hb.le⟩
  set C_tr : ℝ := (2 / Real.pi) * 2 * γMax * (C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * S_bd) + 1)
  have htr_small : ∀ᶠ n : ℕ in atTop, C_tr * (n : ℝ) ^ (-(3 : ℝ) / 240) ≤ 1 / 3 := by
    have ht := tendsto_const_mul_rpow_neg C_tr (show -(3 : ℝ) / 240 < 0 by norm_num)
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with n hn
      using hn.le
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    (tendsto_natCast_rpow_neg (show -(2 : ℝ) < 0 by norm_num))
  filter_upwards [eventually_ge_atTop N₀, hσ_ev, hshift_small, htr_small] with n hn ⟨hσp, hσ_le⟩
    ⟨hsh1, hsh2⟩ htr
  have hn1 : 1 ≤ n := le_trans hN₀ hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hγn := hγ_bounds n hn1
  have hp_pos : (0 : ℝ) < pDim n := by
    have := (le_div_iff₀ hn0).mp hγn.1; linarith [mul_pos hγMin hn0]
  have hp_le : (pDim n : ℝ) ≤ γMax * n := (div_le_iff₀ hn0).mp hγn.2
  have hℓ_pos : 0 < ℓ n := Real.rpow_pos_of_pos hn0 _
  have hℓ_le1 : ℓ n ≤ 1 :=
    (rpow_le_of_le hn1 (by norm_num : -(2 : ℝ) / 3 - 1 / 120 ≤ 0)).trans_eq (Real.rpow_zero _)
  have haU_ge : 1 ≤ marchenkoPasturUpperEdge ((pDim n : ℝ) / n) :=
    one_le_marchenkoPasturUpperEdge _
  have haU_le : marchenkoPasturUpperEdge ((pDim n : ℝ) / n) ≤ aUmax := by
    dsimp only [aUmax]; rw [marchenkoPasturUpperEdge_def, marchenkoPasturUpperEdge_def]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_sqrt hγn.2]) 2
  have hE1_diff : |E₁ n - marchenkoPasturUpperEdge ((pDim n : ℝ) / n)| ≤
      (S_bd - 1) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    dsimp only [E₁]; rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hσp,
      abs_of_pos (Real.rpow_pos_of_pos hn0 _)]
    exact mul_le_mul_of_nonneg_right (by dsimp only [S_bd]; nlinarith [abs_nonneg s])
      (Real.rpow_nonneg hn0.le _)
  have hE1_lo : (1 : ℝ) / 2 ≤ E₁ n := by
    have h1 := (abs_le.mp hE1_diff).1
    have h2 := mul_le_mul_of_nonneg_right (by linarith : S_bd - 1 ≤ S_bd)
      (Real.rpow_nonneg hn0.le (-(2 : ℝ) / 3))
    linarith
  have hE1_hi : E₁ n ≤ aUmax + 1 := by
    have h1 := (abs_le.mp hE1_diff).2
    have h2 := mul_le_mul_of_nonneg_right (by linarith : S_bd - 1 ≤ S_bd)
      (Real.rpow_nonneg hn0.le (-(2 : ℝ) / 3))
    linarith
  set wℓ : ℂ := (E₁ n : ℂ) + (ℓ n : ℂ) * I
  have hwℓ_mem : wℓ ∈ mpSpectralDomain n τ_dom := by
    rw [mpSpectralDomain_def]
    have him : wℓ.im = ℓ n := by simp [wℓ]
    have hre : wℓ.re = E₁ n := by simp [wℓ]
    have hnw_lo : E₁ n ≤ ‖wℓ‖ := hre ▸ Complex.re_le_norm wℓ
    have hnw_hi : ‖wℓ‖ ≤ E₁ n + ℓ n := norm_ofReal_add_mul_I_le (by linarith) hℓ_pos.le
    have hτ14 : τ_dom ≤ 1 / 4 := min_le_left _ _
    refine ⟨by rw [him]; exact hℓ_pos, (hτ14.trans (by linarith)).trans hnw_lo,
      hnw_hi.trans (by linarith), ?_, by rw [him]; linarith⟩
    rw [him]; dsimp only [ℓ]; exact rpow_le_of_le hn1 (by linarith)
  have hmp := mp_edge_deterministic_bounds hγMin hγn.1 hγn.2 hE1_lo hE1_hi hℓ_pos hℓ_le1
  have hℓ_le_23 : ℓ n ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) := rpow_le_of_le hn1 (by norm_num)
  have hm_im_bd : (mpStieltjesScaled 1 ((pDim n : ℝ) / n) wℓ).im ≤
      C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * S_bd) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    have h1 : (2 * aUmax + 2) * (|E₁ n - marchenkoPasturUpperEdge ((pDim n : ℝ) / n)| + ℓ n) ≤
        ((2 * aUmax + 2) * S_bd) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      have hsum : |E₁ n - marchenkoPasturUpperEdge ((pDim n : ℝ) / n)| + ℓ n ≤
          S_bd * (n : ℝ) ^ (-(2 : ℝ) / 3) := by linarith
      have := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ 2 * aUmax + 2); linarith
    have h2 : Real.sqrt (((2 * aUmax + 2) * S_bd) * (n : ℝ) ^ (-(2 : ℝ) / 3)) =
        Real.sqrt ((2 * aUmax + 2) * S_bd) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [sqrt_mul_rpow hn1 (by positivity)]; congr 2; norm_num
    calc (mpStieltjesScaled 1 ((pDim n : ℝ) / n) wℓ).im
        ≤ C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) *
            (|E₁ n - marchenkoPasturUpperEdge ((pDim n : ℝ) / n)| + ℓ n)) := hmp.2.2.2.1
      _ ≤ C₀ ^ 2 * Real.sqrt (((2 * aUmax + 2) * S_bd) * (n : ℝ) ^ (-(2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (sq_nonneg _)
      _ = _ := by rw [h2]; ring
  have hS_le_E2 : (S_bd - 1) * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
      (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := by
    have hsplit : (n : ℝ) ^ (-(2 : ℝ) / 3) =
        (n : ℝ) ^ (-(1 : ℝ) / 120) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := by
      rw [rpow_mul_rpow hn1]; congr 1; ring
    rw [hsplit]
    have hcoef : (S_bd - 1) * (n : ℝ) ^ (-(1 : ℝ) / 120) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (by linarith : S_bd - 1 ≤ S_bd)
        (Real.rpow_nonneg hn0.le (-(1 : ℝ) / 120))
      linarith
    have hnn := Real.rpow_nonneg hn0.le (-(2 : ℝ) / 3 + (1 : ℝ) / 120)
    linarith [mul_le_mul_of_nonneg_right hcoef hnn]
  have hE21_nn : 0 ≤ E₂ n - E₁ n := by dsimp only [E₂]; linarith [(abs_le.mp hE1_diff).2]
  have hE21_le : E₂ n - E₁ n ≤ 2 * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := by
    dsimp only [E₂]; linarith [(abs_le.mp hE1_diff).1]
  have hηℓ : η n / ℓ n = (n : ℝ) ^ (-(4 : ℝ) / 120) := by
    dsimp only [η, ℓ]; rw [← Real.rpow_sub hn0]; congr 1; norm_num
  have herr_pow : (n : ℝ) ^ ((1 : ℝ) / 240) / ((n : ℝ) * ℓ n) = (n : ℝ) ^ (-(77 : ℝ) / 240) := by
    dsimp only [ℓ]
    rw [← Real.rpow_one_add' hn0.le (by norm_num), ← Real.rpow_sub hn0]; congr 1; norm_num
  have hll := hlaw n hn hwℓ_mem
  refine (measureReal_mono ?_).trans hll
  intro ω hω hGood
  have havg := (Complex.abs_im_le_norm _).trans hGood.2.1
  rw [Complex.sub_im] at havg
  have htr_im : ((Matrix.sampleCovResolvent (X n ω) wℓ).trace).im ≤
      (pDim n : ℝ) * ((mpStieltjesScaled 1 ((pDim n : ℝ) / n) wℓ).im +
        (n : ℝ) ^ (-(77 : ℝ) / 240)) := by
    have him_eq : (((pDim n : ℂ)⁻¹) * (Matrix.sampleCovResolvent (X n ω) wℓ).trace).im =
        (pDim n : ℝ)⁻¹ * ((Matrix.sampleCovResolvent (X n ω) wℓ).trace).im := by
      rw [show ((pDim n : ℂ)⁻¹) = (((pDim n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.im_ofReal_mul]
    rw [him_eq, show wℓ.im = ℓ n by simp [wℓ], herr_pow] at havg
    have hmul := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp havg).2] :
        (pDim n : ℝ)⁻¹ * ((Matrix.sampleCovResolvent (X n ω) wℓ).trace).im ≤
          (mpStieltjesScaled 1 ((pDim n : ℝ) / n) wℓ).im + (n : ℝ) ^ (-(77 : ℝ) / 240)) hp_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul] at hmul
  have hsum_le : (mpStieltjesScaled 1 ((pDim n : ℝ) / n) wℓ).im + (n : ℝ) ^ (-(77 : ℝ) / 240) ≤
      (C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * S_bd) + 1) * (n : ℝ) ^ (-(77 : ℝ) / 240) := by
    have h1 := rpow_le_of_le hn1 (show -(1 : ℝ) / 3 ≤ -(77 : ℝ) / 240 by norm_num)
    have hc : 0 ≤ C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * S_bd) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hc]
  have hpref_nn : 0 ≤ (2 / Real.pi) * (η n / ℓ n) * (E₂ n - E₁ n) := by
    have hηp : 0 < η n := Real.rpow_pos_of_pos hn0 _; positivity
  have htot : (2 / Real.pi) * (η n / ℓ n) * (E₂ n - E₁ n) *
      ((Matrix.sampleCovResolvent (X n ω) wℓ).trace).im ≤ C_tr * (n : ℝ) ^ (-(3 : ℝ) / 240) := by
    calc (2 / Real.pi) * (η n / ℓ n) * (E₂ n - E₁ n) *
          ((Matrix.sampleCovResolvent (X n ω) wℓ).trace).im
        ≤ (2 / Real.pi) * (η n / ℓ n) * (E₂ n - E₁ n) *
            ((pDim n : ℝ) * ((C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * S_bd) + 1) *
              (n : ℝ) ^ (-(77 : ℝ) / 240))) :=
          mul_le_mul_of_nonneg_left (htr_im.trans (mul_le_mul_of_nonneg_left hsum_le hp_pos.le))
            hpref_nn
      _ ≤ (2 / Real.pi) * (n : ℝ) ^ (-(4 : ℝ) / 120) *
            (2 * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120)) *
            ((γMax * (n : ℝ)) * ((C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * S_bd) + 1) *
              (n : ℝ) ^ (-(77 : ℝ) / 240))) := by
          rw [hηℓ]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hE21_le (by positivity))
            (mul_le_mul_of_nonneg_right hp_le (by positivity)) (by positivity) (by positivity)
      _ = C_tr * ((n : ℝ) ^ (-(4 : ℝ) / 120) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) *
            (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(77 : ℝ) / 240)) := by
          dsimp only [C_tr]; rw [Real.rpow_one]; ring
      _ = C_tr * (n : ℝ) ^ (-(3 : ℝ) / 240) := by
          rw [rpow_mul_rpow hn1, rpow_mul_rpow hn1, rpow_mul_rpow hn1]; congr 2; norm_num
  have hω' : (1 : ℝ) / 3 < (2 / Real.pi) * (η n / ℓ n) * (E₂ n - E₁ n) *
      ((Matrix.sampleCovResolvent (X n ω) wℓ).trace).im := hω
  linarith

private lemma eventually_edgeComparison_params {pDim : ℕ → ℕ} {γ γMin γMax : ℝ}
    (hγ : 0 < γ) (hγMin : 0 < γMin)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax) (s : ℝ) :
    let aUmax : ℝ := marchenkoPasturUpperEdge γMax
    let C₀ : ℝ := max 1 (max (2 * (1 + (Real.sqrt γMin)⁻¹)) (1 + Real.sqrt γMax))
    let τ_dom : ℝ := min ((1 : ℝ) / 4) ((aUmax + 3)⁻¹)
    let E₁ : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
      s * marchenkoPasturEdgeScale ((pDim n : ℝ) / n) * (n : ℝ) ^ (-(2 : ℝ) / 3)
    let E₂ : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
      (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120)
    let η : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 - (5 : ℝ) / 120)
    let Ψ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(34 : ℝ) / 120)
    let τ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(50 : ℝ) / 120)
    ∀ᶠ n : ℕ in atTop,
      let γn : ℝ := (pDim n : ℝ) / n
      let w₁ : ℂ := (E₁ n : ℂ) + (η n : ℂ) * I
      let w₂ : ℂ := (E₂ n : ℂ) + (η n : ℂ) * I
      1 ≤ n ∧
      (0 : ℝ) ≤ E₁ n ∧ E₁ n ≤ aUmax + 1 ∧ (0 : ℝ) ≤ E₂ n ∧ E₂ n ≤ aUmax + 1 ∧
      4 * Ψ n ≤ C₀ ∧ τ n ≤ (8 * C₀)⁻¹ ∧ 16 * C₀ ^ 2 * τ n ≤ Ψ n ∧
      w₁ ∈ mpSpectralDomain n τ_dom ∧ w₂ ∈ mpSpectralDomain n τ_dom ∧
      (n : ℝ) ^ ((1 : ℝ) / 240) * mpControl 1 γn n w₁ ≤ Ψ n ∧
      (n : ℝ) ^ ((1 : ℝ) / 240) * mpControl 1 γn n w₂ ≤ Ψ n ∧
      (‖mpStieltjesScaled 1 γn w₁‖ ≤ C₀ ∧ ‖mpStieltjesScaled 1 γn w₂‖ ≤ C₀ ∧
        ‖w₁ * mpCompanionScaled 1 γn w₁‖ ≤ C₀ ∧ ‖w₂ * mpCompanionScaled 1 γn w₂‖ ≤ C₀) ∧
      (|(mpStieltjesScaled 1 γn w₁).im| ≤ Ψ n ∧ |(mpStieltjesScaled 1 γn w₂).im| ≤ Ψ n ∧
        |(w₁ * mpCompanionScaled 1 γn w₁).im| ≤ Ψ n ∧
        |(w₂ * mpCompanionScaled 1 γn w₂).im| ≤ Ψ n) := by
  intro aUmax C₀ τ_dom E₁ E₂ η Ψ τ
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  have haU_ge1 : 1 ≤ aUmax := one_le_marchenkoPasturUpperEdge γMax
  have hτ_pos : 0 < τ_dom := lt_min (by norm_num) (inv_pos.mpr (by linarith))
  have hτ_inv : aUmax + 3 ≤ τ_dom⁻¹ := by
    rw [← inv_inv (aUmax + 3)]; exact inv_anti₀ hτ_pos (min_le_right _ _)
  have hσ_lim : Tendsto (fun n : ℕ ↦ marchenkoPasturEdgeScale ((pDim n : ℝ) / n)) atTop
      (nhds (marchenkoPasturEdgeScale γ)) :=
    (continuousOn_marchenkoPasturEdgeScale.continuousAt (Ioi_mem_nhds hγ)).tendsto.comp hratio
  set S_bd : ℝ := (|s| + 1) * (marchenkoPasturEdgeScale γ + 1) + 1
  set C_im : ℝ := max 1 ((aUmax + 3 + Real.sqrt γMax) ^ 2) *
    (C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * 2))
  have hCim_pos : 0 < C_im := by positivity
  have hσ_ev : ∀ᶠ n : ℕ in atTop,
      0 < marchenkoPasturEdgeScale ((pDim n : ℝ) / n) ∧
      marchenkoPasturEdgeScale ((pDim n : ℝ) / n) ≤ marchenkoPasturEdgeScale γ + 1 := by
    filter_upwards [hσ_lim.eventually (Ioo_mem_nhds (by linarith [marchenkoPasturEdgeScale_pos hγ] :
      (0 : ℝ) < marchenkoPasturEdgeScale γ) (by linarith :
      marchenkoPasturEdgeScale γ < marchenkoPasturEdgeScale γ + 1))] with n hn
    exact ⟨hn.1, hn.2.le⟩
  have h1 : ∀ᶠ n : ℕ in atTop, S_bd * (n : ℝ) ^ (-(1 : ℝ) / 120) ≤ 1 := by
    have ht := tendsto_const_mul_rpow_neg S_bd (show -(1 : ℝ) / 120 < 0 by norm_num)
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n h using h.le
  have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) ≤ 1 / 2 := by
    filter_upwards [(tendsto_natCast_rpow_neg
      (show -(2 : ℝ) / 3 + (1 : ℝ) / 120 < 0 by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n h using h.le
  have h3 : ∀ᶠ n : ℕ in atTop, 4 * Ψ n ≤ C₀ := by
    filter_upwards [(tendsto_const_mul_rpow_neg 4 (show -(34 : ℝ) / 120 < 0 by norm_num)).eventually
      (Iio_mem_nhds (by linarith : (0 : ℝ) < C₀))] with n h using h.le
  have h4 : ∀ᶠ n : ℕ in atTop, τ n ≤ (8 * C₀)⁻¹ := by
    filter_upwards [(tendsto_natCast_rpow_neg (show -(50 : ℝ) / 120 < 0 by norm_num)).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < (8 * C₀)⁻¹))] with n h using h.le
  have h5 : ∀ᶠ n : ℕ in atTop, 16 * C₀ ^ 2 * (n : ℝ) ^ (-(16 : ℝ) / 120) ≤ 1 := by
    filter_upwards [(tendsto_const_mul_rpow_neg (16 * C₀ ^ 2)
      (show -(16 : ℝ) / 120 < 0 by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n h using h.le
  have h6 : ∀ᶠ n : ℕ in atTop, C_im * (n : ℝ) ^ (-(11 : ℝ) / 240) ≤ 1 := by
    filter_upwards [(tendsto_const_mul_rpow_neg C_im
      (show -(11 : ℝ) / 240 < 0 by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n h using h.le
  have h7 : ∀ᶠ n : ℕ in atTop,
      Real.sqrt C_im * (n : ℝ) ^ (-(11 : ℝ) / 480) ≤ 1 / 2 ∧
      (n : ℝ) ^ (-(2 : ℝ) / 480) ≤ 1 / 2 := by
    have ha := (tendsto_const_mul_rpow_neg (Real.sqrt C_im)
      (show -(11 : ℝ) / 480 < 0 by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hb := (tendsto_natCast_rpow_neg (show -(2 : ℝ) / 480 < 0 by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [ha, hb] with n a b using ⟨a.le, b.le⟩
  filter_upwards [eventually_ge_atTop 1, hσ_ev, h1, h2, h3, h4, h5, h6, h7] with n hn1
    ⟨hσp, hσ_le⟩ hS1 hE2_half h4Ψ hτ8 h16τ hCim_le ⟨hctrl1, hctrl2⟩
  intro γn w₁ w₂
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hγn := hγ_bounds n hn1
  have hη_pos : 0 < η n := Real.rpow_pos_of_pos hn0 _
  have hη_le1 : η n ≤ 1 :=
    (rpow_le_of_le hn1 (by norm_num : -(2 : ℝ) / 3 - 5 / 120 ≤ 0)).trans_eq (Real.rpow_zero _)
  have haU_ge : 1 ≤ marchenkoPasturUpperEdge γn := one_le_marchenkoPasturUpperEdge γn
  have haU_le : marchenkoPasturUpperEdge γn ≤ aUmax := by
    dsimp only [aUmax]; rw [marchenkoPasturUpperEdge_def, marchenkoPasturUpperEdge_def]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_sqrt hγn.2]) 2
  have hE1_abs :
      |E₁ n - marchenkoPasturUpperEdge γn| ≤ (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := by
    dsimp only [E₁]; rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hσp,
      abs_of_pos (Real.rpow_pos_of_pos hn0 _)]
    have hsplit : (n : ℝ) ^ (-(2 : ℝ) / 3) =
        (n : ℝ) ^ (-(1 : ℝ) / 120) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := by
      rw [rpow_mul_rpow hn1]; congr 1; ring
    rw [hsplit]
    have hcoef : |s| * marchenkoPasturEdgeScale γn * (n : ℝ) ^ (-(1 : ℝ) / 120) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by dsimp only [S_bd]; nlinarith [abs_nonneg s])
        (Real.rpow_nonneg hn0.le _)).trans hS1
    have hnn := Real.rpow_nonneg hn0.le (-(2 : ℝ) / 3 + (1 : ℝ) / 120)
    linarith [mul_le_mul_of_nonneg_right hcoef hnn]
  have hE1_lo : (1 : ℝ) / 2 ≤ E₁ n := by linarith [(abs_le.mp hE1_abs).1]
  have hE1_hi : E₁ n ≤ aUmax + 1 := by linarith [(abs_le.mp hE1_abs).2]
  have hE2_lo : (1 : ℝ) / 2 ≤ E₂ n := by
    dsimp only [E₂]; linarith [Real.rpow_nonneg hn0.le (-(2 : ℝ) / 3 + (1 : ℝ) / 120)]
  have hE2_hi : E₂ n ≤ aUmax + 1 := by dsimp only [E₂]; linarith
  have hτ2 : 16 * C₀ ^ 2 * τ n ≤ Ψ n := by
    have hsplit : τ n = (n : ℝ) ^ (-(16 : ℝ) / 120) * Ψ n := by
      dsimp only [τ, Ψ]; rw [rpow_mul_rpow hn1]; congr 1; norm_num
    rw [hsplit]
    have := mul_le_mul_of_nonneg_right h16τ (Real.rpow_nonneg hn0.le (-(34 : ℝ) / 120))
    dsimp only [Ψ] at this ⊢; linarith
  have hmem_dom : ∀ {E : ℝ}, (1 : ℝ) / 2 ≤ E → E ≤ aUmax + 1 →
      ((E : ℂ) + (η n : ℂ) * I) ∈ mpSpectralDomain n τ_dom := fun {E} hEl hEh ↦ by
    rw [mpSpectralDomain_def]
    set w : ℂ := (E : ℂ) + (η n : ℂ) * I
    have him : w.im = η n := by simp [w]
    have hre : w.re = E := by simp [w]
    have hnw_lo : E ≤ ‖w‖ := hre ▸ Complex.re_le_norm w
    have hnw_hi : ‖w‖ ≤ E + η n := norm_ofReal_add_mul_I_le (by linarith) hη_pos.le
    have hτ14 : τ_dom ≤ 1 / 4 := min_le_left _ _
    refine ⟨by rw [him]; exact hη_pos, (hτ14.trans (by linarith)).trans hnw_lo,
      hnw_hi.trans (by linarith), ?_, by rw [him]; linarith⟩
    rw [him]; dsimp only [η]; exact rpow_le_of_le hn1 (by linarith)
  have hmp1 := mp_edge_deterministic_bounds hγMin hγn.1 hγn.2 hE1_lo hE1_hi hη_pos hη_le1
  have hmp2 := mp_edge_deterministic_bounds hγMin hγn.1 hγn.2 hE2_lo hE2_hi hη_pos hη_le1
  have hη_le_79 : η n ≤ (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := rpow_le_of_le hn1 (by norm_num)
  have hE2_abs :
      |E₂ n - marchenkoPasturUpperEdge γn| ≤ (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) := by
    dsimp only [E₂]; rw [add_sub_cancel_left, abs_of_nonneg (Real.rpow_nonneg hn0.le _)]
  have him_and_ctrl : ∀ {E : ℝ}, (1 : ℝ) / 2 ≤ E → E ≤ aUmax + 1 →
      |E - marchenkoPasturUpperEdge γn| ≤ (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) →
      let w : ℂ := (E : ℂ) + (η n : ℂ) * I
      |(mpStieltjesScaled 1 γn w).im| ≤ Ψ n ∧
      |(w * mpCompanionScaled 1 γn w).im| ≤ Ψ n ∧
      (n : ℝ) ^ ((1 : ℝ) / 240) * mpControl 1 γn n w ≤ Ψ n := by
    intro E hEl hEh hEd w
    have hmp := mp_edge_deterministic_bounds hγMin hγn.1 hγn.2 hEl hEh hη_pos hη_le1
    have hrad : (2 * aUmax + 2) * (|E - marchenkoPasturUpperEdge γn| + η n) ≤
        ((2 * aUmax + 2) * 2) * (n : ℝ) ^ (-(79 : ℝ) / 120) := by
      have h79 : (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 120) = (n : ℝ) ^ (-(79 : ℝ) / 120) := by
        congr 1; norm_num
      have := mul_le_mul_of_nonneg_left (by linarith :
        |E - marchenkoPasturUpperEdge γn| + η n ≤ 2 * (n : ℝ) ^ (-(79 : ℝ) / 120))
        (by linarith : 0 ≤ 2 * aUmax + 2)
      linarith
    have hsq : Real.sqrt (((2 * aUmax + 2) * 2) * (n : ℝ) ^ (-(79 : ℝ) / 120)) =
        Real.sqrt ((2 * aUmax + 2) * 2) * (n : ℝ) ^ (-(79 : ℝ) / 240) := by
      rw [sqrt_mul_rpow hn1 (by linarith)]; congr 2; norm_num
    have hm_base : (mpStieltjesScaled 1 γn w).im ≤
        C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * 2) * (n : ℝ) ^ (-(79 : ℝ) / 240) := by
      calc (mpStieltjesScaled 1 γn w).im
          ≤ C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * (|E - marchenkoPasturUpperEdge γn| + η n)) :=
            hmp.2.2.2.1
        _ ≤ C₀ ^ 2 * Real.sqrt (((2 * aUmax + 2) * 2) * (n : ℝ) ^ (-(79 : ℝ) / 120)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (sq_nonneg _)
        _ = _ := by rw [hsq]; ring
    have hm_im79 : (mpStieltjesScaled 1 γn w).im ≤ C_im * (n : ℝ) ^ (-(79 : ℝ) / 240) := by
      have hle : C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * 2) ≤ C_im := by
        dsimp only [C_im]
        calc C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * 2)
            = 1 * (C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * 2)) := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      exact hm_base.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn0.le _))
    have hmc_im79 : (w * mpCompanionScaled 1 γn w).im ≤ C_im * (n : ℝ) ^ (-(79 : ℝ) / 240) := by
      have h1 := hmp.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left hm_base (sq_nonneg _))
      have hle : (aUmax + 3 + Real.sqrt γMax) ^ 2 * (C₀ ^ 2 * Real.sqrt ((2 * aUmax + 2) * 2)) ≤
          C_im := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn0.le (-(79 : ℝ) / 240))
      linarith
    have h79_le_Ψ : C_im * (n : ℝ) ^ (-(79 : ℝ) / 240) ≤ Ψ n := by
      have hsplit : (n : ℝ) ^ (-(79 : ℝ) / 240) = (n : ℝ) ^ (-(11 : ℝ) / 240) * Ψ n := by
        dsimp only [Ψ]; rw [rpow_mul_rpow hn1]; congr 1; norm_num
      rw [hsplit]
      have := mul_le_mul_of_nonneg_right hCim_le (Real.rpow_nonneg hn0.le (-(34 : ℝ) / 120))
      dsimp only [Ψ] at this ⊢; linarith
    have hctrl : (n : ℝ) ^ ((1 : ℝ) / 240) * mpControl 1 γn n w ≤ Ψ n := by
      rw [mpControl_def, show w.im = η n by simp [w]]
      have hnη : (n : ℝ) * η n = (n : ℝ) ^ ((35 : ℝ) / 120) := by
        dsimp only [η]; rw [← Real.rpow_one_add' hn0.le (by norm_num)]; congr 1; norm_num
      rw [hnη]
      have ht1 : (n : ℝ) ^ ((1 : ℝ) / 240) *
          Real.sqrt ((mpStieltjesScaled 1 γn w).im / (n : ℝ) ^ ((35 : ℝ) / 120)) ≤ Ψ n / 2 := by
        have hdiv : (mpStieltjesScaled 1 γn w).im / (n : ℝ) ^ ((35 : ℝ) / 120) ≤
            C_im * (n : ℝ) ^ (-(149 : ℝ) / 240) := by
          calc (mpStieltjesScaled 1 γn w).im / (n : ℝ) ^ ((35 : ℝ) / 120)
              ≤ (C_im * (n : ℝ) ^ (-(79 : ℝ) / 240)) / (n : ℝ) ^ ((35 : ℝ) / 120) :=
                div_le_div_of_nonneg_right hm_im79 (Real.rpow_nonneg hn0.le _)
            _ = C_im * ((n : ℝ) ^ (-(79 : ℝ) / 240) / (n : ℝ) ^ ((35 : ℝ) / 120)) := by ring
            _ = C_im * (n : ℝ) ^ (-(149 : ℝ) / 240) := by
                rw [← Real.rpow_sub hn0]; congr 2; norm_num
        have hsq' : Real.sqrt (C_im * (n : ℝ) ^ (-(149 : ℝ) / 240)) =
            Real.sqrt C_im * (n : ℝ) ^ (-(149 : ℝ) / 480) := by
          rw [sqrt_mul_rpow hn1 hCim_pos.le]; congr 2; norm_num
        calc (n : ℝ) ^ ((1 : ℝ) / 240) *
              Real.sqrt ((mpStieltjesScaled 1 γn w).im / (n : ℝ) ^ ((35 : ℝ) / 120))
            ≤ (n : ℝ) ^ ((1 : ℝ) / 240) * (Real.sqrt C_im * (n : ℝ) ^ (-(149 : ℝ) / 480)) :=
              mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hdiv).trans_eq hsq')
                (Real.rpow_nonneg hn0.le _)
          _ = (Real.sqrt C_im * (n : ℝ) ^ (-(11 : ℝ) / 480)) * Ψ n := by
              dsimp only [Ψ]; rw [mul_left_comm, rpow_mul_rpow hn1, mul_assoc, rpow_mul_rpow hn1]
              congr 2; norm_num
          _ ≤ (1 / 2) * Ψ n := mul_le_mul_of_nonneg_right hctrl1 (Real.rpow_nonneg hn0.le _)
          _ = Ψ n / 2 := by ring
      have ht2 : (n : ℝ) ^ ((1 : ℝ) / 240) * ((n : ℝ) ^ ((35 : ℝ) / 120))⁻¹ ≤ Ψ n / 2 := by
        rw [← Real.rpow_neg hn0.le, rpow_mul_rpow hn1]
        have hsplit : (n : ℝ) ^ ((1 : ℝ) / 240 + -((35 : ℝ) / 120)) =
            (n : ℝ) ^ (-(2 : ℝ) / 480) * Ψ n := by
          dsimp only [Ψ]; rw [rpow_mul_rpow hn1]; congr 1; norm_num
        rw [hsplit]
        have := mul_le_mul_of_nonneg_right hctrl2 (Real.rpow_nonneg hn0.le (-(34 : ℝ) / 120))
        dsimp only [Ψ] at this ⊢; linarith
      rw [mul_add]; linarith
    exact ⟨by rw [abs_of_pos hmp.2.2.1]; exact hm_im79.trans h79_le_Ψ,
      by rw [abs_of_pos hmp.2.2.2.2.1]; exact hmc_im79.trans h79_le_Ψ, hctrl⟩
  have h1c := him_and_ctrl hE1_lo hE1_hi hE1_abs
  have h2c := him_and_ctrl hE2_lo hE2_hi hE2_abs
  exact ⟨hn1, by linarith, hE1_hi, by linarith, hE2_hi, h4Ψ, hτ8, hτ2,
    hmem_dom hE1_lo hE1_hi, hmem_dom hE2_lo hE2_hi, h1c.2.2, h2c.2.2,
    ⟨hmp1.1, hmp2.1, hmp1.2.1, hmp2.2.1⟩, ⟨h1c.1, h2c.1, h1c.2.1, h2c.2.1⟩⟩

end Helpers

/-! ### Section 5: Unspiked Tracy--Widom `F₁` (GOE) and `F₂` (GUE) edge universality -/

section UnspikedUniversality

private lemma tendsto_sampleCov_bbpRescaled_of_gaussian_match
    {Ω ΩG : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (ΩG n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {PG : ∀ n, Measure (ΩG n)} [∀ n, IsProbabilityMeasure (PG n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {G : ∀ n, ΩG n → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hG : IsSampleCovarianceDataEnsemble PG pDim G gaussianMomentBound)
    {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    {F_lim : ℝ → ℝ} (hF_cont : Continuous F_lim)
    (hG_lim : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (PG n).real {ω |
      bbpRescaledTopEigenvalue n (G n ω * (G n ω)ᴴ)
        (Matrix.isHermitian_mul_conjTranspose_self (G n ω)) ≤ t}) atTop (nhds (F_lim t)))
    (hstep : ∀ {γMin γMax τ_dom : ℝ}, 0 < γMin → γMin ≤ γMax →
      (∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax) →
      ∀ {n : ℕ}, 1 ≤ n → ∀ {E₁ E₂ η C₀ Ψ τ CF : ℝ},
      0 < η → 1 ≤ C₀ → 0 < Ψ → 4 * Ψ ≤ C₀ → 0 < τ → τ ≤ (8 * C₀)⁻¹ → 16 * C₀ ^ 2 * τ ≤ Ψ →
      1 ≤ CF → (∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF) →
      (∀ (ν : Fin (pDim n) → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
        (∀ i μ', ∫ z, z ∂(ν i μ') = 0) → (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
        (∀ i μ' (r : ℕ), 1 ≤ r →
          Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
          ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤
            trigInterpMomentBound μ gaussianMomentBound r) →
        ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ_dom →
        (Measure.pi (entryRowMeasure ν)).real {Y : Fin (pDim n) → Fin n → ℂ |
          (∀ i j : Fin (pDim n),
            ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl j) -
              (if i = j then mpStieltjesScaled 1 ((pDim n : ℝ) / n) w else 0)‖ ≤
              (n : ℝ) ^ ((1 : ℝ) / 240) * mpControl 1 ((pDim n : ℝ) / n) n w) ∧
          (∀ μ₁ ν₁ : Fin n,
            ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inr ν₁) -
              (if μ₁ = ν₁ then w * mpCompanionStieltjesScaled 1 ((pDim n : ℝ) / n) w else 0)‖ ≤
              (n : ℝ) ^ ((1 : ℝ) / 240) * mpControl 1 ((pDim n : ℝ) / n) n w) ∧
          (∀ (i : Fin (pDim n)) (μ₁ : Fin n),
            ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inr μ₁)‖ ≤
              (n : ℝ) ^ ((1 : ℝ) / 240) * mpControl 1 ((pDim n : ℝ) / n) n w ∧
            ‖Matrix.linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inl i)‖ ≤
              (n : ℝ) ^ ((1 : ℝ) / 240) * mpControl 1 ((pDim n : ℝ) / n) n w)}ᶜ ≤
          (n : ℝ) ^ (-(12 : ℝ))) →
      ((E₁ : ℂ) + (η : ℂ) * I) ∈ mpSpectralDomain n τ_dom →
      ((E₂ : ℂ) + (η : ℂ) * I) ∈ mpSpectralDomain n τ_dom →
      (n : ℝ) ^ ((1 : ℝ) / 240) * mpControl 1 ((pDim n : ℝ) / n) n ((E₁ : ℂ) + (η : ℂ) * I) ≤ Ψ →
      (n : ℝ) ^ ((1 : ℝ) / 240) * mpControl 1 ((pDim n : ℝ) / n) n ((E₂ : ℂ) + (η : ℂ) * I) ≤ Ψ →
      (‖mpStieltjesScaled 1 ((pDim n : ℝ) / n) ((E₁ : ℂ) + (η : ℂ) * I)‖ ≤ C₀ ∧
        ‖mpStieltjesScaled 1 ((pDim n : ℝ) / n) ((E₂ : ℂ) + (η : ℂ) * I)‖ ≤ C₀ ∧
        ‖((E₁ : ℂ) + (η : ℂ) * I) *
          mpCompanionScaled 1 ((pDim n : ℝ) / n) ((E₁ : ℂ) + (η : ℂ) * I)‖ ≤ C₀ ∧
        ‖((E₂ : ℂ) + (η : ℂ) * I) *
          mpCompanionScaled 1 ((pDim n : ℝ) / n) ((E₂ : ℂ) + (η : ℂ) * I)‖ ≤ C₀) →
      (|(mpStieltjesScaled 1 ((pDim n : ℝ) / n) ((E₁ : ℂ) + (η : ℂ) * I)).im| ≤ Ψ ∧
        |(mpStieltjesScaled 1 ((pDim n : ℝ) / n) ((E₂ : ℂ) + (η : ℂ) * I)).im| ≤ Ψ ∧
        |(((E₁ : ℂ) + (η : ℂ) * I) *
          mpCompanionScaled 1 ((pDim n : ℝ) / n) ((E₁ : ℂ) + (η : ℂ) * I)).im| ≤ Ψ ∧
        |(((E₂ : ℂ) + (η : ℂ) * I) *
          mpCompanionScaled 1 ((pDim n : ℝ) / n) ((E₂ : ℂ) + (η : ℂ) * I)).im| ≤ Ψ) →
      |∫ ω, bbpECutoff (Matrix.resolventEdgeIntegral (X n ω) E₁ E₂ η) ∂(P n) -
        ∫ g, bbpECutoff (Matrix.resolventEdgeIntegral (G n g) E₁ E₂ η) ∂(PG n)| ≤
        edgeGreenComparisonBound (pDim n) n 180 μ E₁ E₂ η C₀ Ψ τ CF (2 * (n : ℝ) ^ (-(12 : ℝ))))
    (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω |
      bbpRescaledTopEigenvalue n (X n ω * (X n ω)ᴴ)
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)) ≤ s}) atTop (nhds (F_lim s)) := by
  have hp1 : ∀ n ≥ 1, 1 ≤ pDim n := fun n hn ↦
    ((isSampleCovarianceDataEnsemble_def P pDim X μ).mp hX n hn).1
  obtain ⟨γMin, γMax, hγMin, hγMin_le, hγ_le_Max, hγ_bounds⟩ :=
    exists_aspectRatio_bounds_of_tendsto hγ hratio hp1
  have hγ_le : γMin ≤ γMax := hγMin_le.trans hγ_le_Max
  have hμ_pos : ∀ k ≥ 1, 0 < μ k := fun k hk ↦
    (((isSampleCovarianceDataEnsemble_def P pDim X μ).mp hX 1 le_rfl).2.2.2.2.2 k hk).1
  have hXm : ∀ n ≥ 1, AEMeasurable (X n) (P n) := fun n hn ↦
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦
      ((isSampleCovarianceDataEnsemble_def P pDim X μ).mp hX n hn).2.1 i j
  have hGm : ∀ n ≥ 1, AEMeasurable (G n) (PG n) := fun n hn ↦
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦
      ((isSampleCovarianceDataEnsemble_def PG pDim G gaussianMomentBound).mp hG n hn).2.1 i j
  set aUmax : ℝ := marchenkoPasturUpperEdge γMax
  set C₀ : ℝ := max 1 (max (2 * (1 + (Real.sqrt γMin)⁻¹)) (1 + Real.sqrt γMax))
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  set τ_dom : ℝ := min ((1 : ℝ) / 4) ((aUmax + 3)⁻¹)
  have hτ_pos : 0 < τ_dom :=
    lt_min (by norm_num) (inv_pos.mpr (by linarith [one_le_marchenkoPasturUpperEdge γMax]))
  have hτ_lt1 : τ_dom < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨CF₀, _, hCF₀⟩ := bbp_exists_bd_itDeriv_eCut 5
  set CF : ℝ := max 1 CF₀
  have hCF : 1 ≤ CF := le_max_left _ _
  have hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF := fun k hk x ↦
    (hCF₀ k hk x).trans (le_max_right _ _)
  obtain ⟨N₀, hN₀, hprod⟩ := product_entry_linearizedResolvent_local_law hγMin hγ_le
    ⟨hτ_pos, hτ_lt1⟩ (show (0 : ℝ) < 1 / 240 by norm_num) (show (0 : ℝ) < 12 by norm_num)
    (trigInterpMomentBound μ gaussianMomentBound)
  have hsq := PaperLib.ProbabilityTheory.tendsto_unspiked_bbpRescaled_of_edgeCutoff_comparison
    P PG hγ hratio X hXm G hGm
    hF_cont
    (fun t ↦ by simpa only [bbpRescaledTopEigenvalue_def, spikedTopEigenvalue_def] using hG_lim t)
    (tendsto_upperEdge_rigid_zero hγMin hγ_le hX hγ_bounds)
    (tendsto_upperEdge_rigid_zero hγMin hγ_le hG hγ_bounds)
    (fun t ↦ tendsto_im_trace_bad_zero hγ hγMin hγ_le hratio hX hγ_bounds t)
    (fun t ↦ tendsto_im_trace_bad_zero hγ hγMin hγ_le hratio hG hγ_bounds t)
    (fun t ↦ by
      intro E₁ E₂ η
      have hpar := eventually_edgeComparison_params hγ hγMin hratio hγ_bounds t
      have hE_bd : ∀ᶠ n : ℕ in atTop,
          (0 : ℝ) ≤ E₁ n ∧ E₁ n ≤ aUmax + 1 ∧ (0 : ℝ) ≤ E₂ n ∧ E₂ n ≤ aUmax + 1 := by
        filter_upwards [hpar] with n h using ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
        (tendsto_edgeGreenComparisonBound_zero hγMin hγ_bounds hμ_pos hC₀ hCF hE_bd)
      filter_upwards [eventually_ge_atTop N₀, hpar] with n hn h
      obtain ⟨hn1, _, _, _, _, h4Ψ, hτ8, hτ2, hw1, hw2, hΨ1, hΨ2, hmn, hmi⟩ := h
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hγn := hγ_bounds n hn1
      exact hstep (τ_dom := τ_dom) hγMin hγ_le hγ_bounds hn1 (Real.rpow_pos_of_pos hn0 _) hC₀
        (Real.rpow_pos_of_pos hn0 _) h4Ψ (Real.rpow_pos_of_pos hn0 _) hτ8 hτ2 hCF hF
        (fun ν _ h1 h2 h3 w hw ↦ hprod n (pDim n) hn (hp1 n hn1) hγn.1 hγn.2 ν h1 h2 h3 hw)
        hw1 hw2 hΨ1 hΨ2 hmn hmi) s
  simpa only [bbpRescaledTopEigenvalue_def, spikedTopEigenvalue_def] using hsq

/-- **Unspiked Tracy--Widom `F₁` (GOE) edge universality for real sample covariance ensembles**:
for any `IsSampleCovarianceDataEnsemble` satisfying `IsRealDataEnsemble` with `pDim n / n → γ > 0`,
the BBP-rescaled largest eigenvalue converges in distribution to `tracyWidomGOECdf`. -/
theorem tendsto_sampleCov_bbpRescaled_tracyWidomGOE
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble P pDim X μ) (hR : IsRealDataEnsemble pDim X)
    {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ)) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω |
      bbpRescaledTopEigenvalue n (X n ω * (X n ω)ᴴ)
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)) ≤ s})
      atTop (nhds (tracyWidomGOECdf s)) := by
  have hp1 : ∀ n ≥ 1, 1 ≤ pDim n := fun n hn ↦
    ((isSampleCovarianceDataEnsemble_def P pDim X μ).mp hX n hn).1
  refine tendsto_sampleCov_bbpRescaled_of_gaussian_match hX
    (isSampleCovarianceDataEnsemble_realGaussianDataMatrix hp1) hγ hratio
    continuous_tracyWidomGOECdf_zfc
    (fun t ↦ tendsto_realGaussianDataMatrix_bbpRescaled_tracyWidomGOE hγ hratio t) ?_ s
  intro γMin γMax τ_dom _ _ _ n hn1 E₁ E₂ η C₀ Ψ τ CF hη hC₀ hΨ h4Ψ hτ hτ8 hτ2 hCF hF hprod
    hw1 hw2 hΨ1 hΨ2 hmn hmi
  refine abs_integral_edgeCutoff_sub_realGaussian_le hX hR hn1 hη hC₀ hΨ h4Ψ hτ hτ8 hτ2 hCF hF
    (q := 180) (by positivity) hmn hmi (fun θ _ ↦ ?_)
  obtain ⟨_, haem, hind, hmean, hvar, hmom⟩ :=
    (isSampleCovarianceDataEnsemble_def
      (fun k ↦ (P k).prod (stdRealMatrixMeasure (pDim k) k)) pDim
      (fun k q ↦ trigInterpMatrix θ (X k q.1) (realGaussianDataMatrix (pDim k) k q.2))
      (trigInterpMomentBound μ gaussianMomentBound)).mp
      (isSampleCovarianceDataEnsemble_trigInterpRealGaussian hX θ) n hn1
  exact real_compl_resolventLocalGood_le_of_product haem hind hmean hvar hmom hprod hw1 hw2 hΨ1 hΨ2

/-- **Unspiked Tracy--Widom `F₂` (GUE) edge universality for complex sample covariance ensembles**:
for any `IsSampleCovarianceDataEnsemble` satisfying `IsComplexDataEnsemble` with
`pDim n / n → γ > 0`, the BBP-rescaled largest eigenvalue converges in distribution to
`tracyWidomGUECdf`. -/
theorem tendsto_sampleCov_bbpRescaled_tracyWidomGUE
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble P pDim X μ) (hC : IsComplexDataEnsemble P pDim X)
    {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ)) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω |
      bbpRescaledTopEigenvalue n (X n ω * (X n ω)ᴴ)
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)) ≤ s})
      atTop (nhds (tracyWidomGUECdf s)) := by
  have hp1 : ∀ n ≥ 1, 1 ≤ pDim n := fun n hn ↦
    ((isSampleCovarianceDataEnsemble_def P pDim X μ).mp hX n hn).1
  refine tendsto_sampleCov_bbpRescaled_of_gaussian_match hX
    (isSampleCovarianceDataEnsemble_complexGaussianDataMatrix hp1) hγ hratio
    continuous_tracyWidomGUECdf_zfc
    (fun t ↦ tendsto_complexGaussianDataMatrix_bbpRescaled_tracyWidomGUE hγ hratio t) ?_ s
  intro γMin γMax τ_dom _ _ _ n hn1 E₁ E₂ η C₀ Ψ τ CF hη hC₀ hΨ h4Ψ hτ hτ8 hτ2 hCF hF hprod
    hw1 hw2 hΨ1 hΨ2 hmn hmi
  refine abs_integral_edgeCutoff_sub_complexGaussian_le hX hC hn1 hη hC₀ hΨ h4Ψ hτ hτ8 hτ2 hCF hF
    (q := 180) (by positivity) hmn hmi (fun θ _ ↦ ?_)
  obtain ⟨_, haem, hind, hmean, hvar, hmom⟩ :=
    (isSampleCovarianceDataEnsemble_def
      (fun k ↦ (P k).prod (stdComplexMatrixMeasure (pDim k) k)) pDim
      (fun k q ↦ trigInterpMatrix θ (X k q.1) (complexGaussianDataMatrix (pDim k) k q.2))
      (trigInterpMomentBound μ gaussianMomentBound)).mp
      (isSampleCovarianceDataEnsemble_trigInterpComplexGaussian hX θ) n hn1
  exact real_compl_resolventLocalGood_le_of_product haem hind hmean hvar hmom hprod hw1 hw2 hΨ1 hΨ2

end UnspikedUniversality

end ProbabilityTheory
