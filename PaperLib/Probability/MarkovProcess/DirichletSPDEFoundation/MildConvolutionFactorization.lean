module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.FactorizationFubini

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovKL
import PaperLib.Probability.StochasticPartialDifferentialEquation.ConvolutionCompactness
import PaperLib.Probability.VariationalSPDE.CylindricalElem
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Da Prato–Zabczyk Continuous Stochastic Factorization and Stopping-Time Localization

Unconditional proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Da Prato–Zabczyk continuous stochastic factorization identity
(`mildConvFactorization_of_aestronglyMeasurable_prod`,
`mildConvFactorization_of_isStronglyProgressiveOn`,
`mildConvFactorization_of_isSpectralEmbedding`) and the full combined singular BDG, factorization,
and stopping-time localization package (`mildConvFactorizationStop_of_isSpectralEmbedding`).

## Main declarations

- `PaperLib.ProbabilityTheory.isMildStochasticConv_ae_eq_stopped`: stopping-time localization for
  continuous mild stochastic convolutions up to bounded stopping times `τ ≤ T`.
- `PaperLib.ProbabilityTheory.mildConvFactorization_of_aestronglyMeasurable_prod`: Da Prato–Zabczyk
  continuous stochastic factorization identity via `L^2(P)` stochastic Fubini and Tonelli.
- `PaperLib.ProbabilityTheory.mildConvFactorization_of_isStronglyProgressiveOn`: factorization
  theorem when the singular mild convolution `Z` is strongly progressive on `[0, T]`.
- `PaperLib.ProbabilityTheory.mildConvFactorization_of_isSpectralEmbedding`: unconditional
  realization of the Da Prato–Zabczyk factorization interface under standard Lean axioms.
- `PaperLib.ProbabilityTheory.mildConvFactorizationStop_of_isSpectralEmbedding`: unconditional
  combined singular BDG, continuous mild factorization, and stopping-time localization theorem.
-/

public section

noncomputable section

universe u v

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Stopping-Time Localization for Continuous Mild Stochastic Convolutions -/

section StoppingLocalization

/-- Stopping-time localization for continuous mild stochastic convolutions: if `Γ` solves the mild
stochastic convolution for `Φ` and `Iτ` solves it for the stopped integrand
`1_{s ≤ T} 1_{s ≤ τ} Φ(s)` with `τ ≤ T` a bounded stopping time, then `Γ t ω = Iτ t ω` for all
`t ≤ τ ω`, `P`-almost surely. -/
theorem isMildStochasticConv_ae_eq_stopped {Ω H H₀ : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {e₀ : ℕ → H₀} {lam T : ℝ} (hT : 0 < T)
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {Γ Iτ : ℝ≥0 → Ω → H} {τ : Ω → ℝ≥0}
    (hτ_le : ∀ ω, τ ω ≤ T.toNNReal)
    (hτ_meas : ∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t})
    (hΓ : IsMildStochasticConv ℱ P β b ev e₀ lam Φ Γ)
    (hIτ : IsMildStochasticConv ℱ P β b ev e₀ lam
      (fun s ω ↦ if (s : ℝ) ≤ T then (if s ≤ τ ω then Φ s ω else 0) else 0) Iτ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω → Γ t ω = Iτ t ω := by
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  have hpt : ∀ (t : ℝ≥0) (k : ℕ), t ≤ T.toNNReal →
      ∀ᵐ ω ∂P, t ≤ τ ω → ⟪Γ t ω, b k⟫_ℝ = ⟪Iτ t ω, b k⟫_ℝ := fun t k htT ↦ by
    obtain ⟨J₁, hJ₁, hae₁⟩ := (isMildStochasticConv_iff.mp hΓ).2.2.2 t k
    obtain ⟨J₂, hJ₂, hae₂⟩ := (isMildStochasticConv_iff.mp hIτ).2.2.2 t k
    have hτ_t_stop : ∀ s ≤ t, MeasurableSet[ℱ s] {ω | min t (τ ω) ≤ s} := fun s hs ↦ by
      by_cases hst : t ≤ s
      · have huniv : {ω | min t (τ ω) ≤ s} = Set.univ :=
          Set.eq_univ_of_forall fun _ ↦ (min_le_left _ _).trans hst
        rw [huniv]; exact @MeasurableSet.univ _ (ℱ s)
      · have heq : {ω | min t (τ ω) ≤ s} = {ω | τ ω ≤ s} := by
          ext ω; simp only [mem_ofPred_eq, min_le_iff]
          exact ⟨fun h ↦ h.resolve_left hst, fun h ↦ Or.inr h⟩
        rw [heq]; exact hτ_meas s (hs.trans htT)
    have hJ₁_stop := hJ₁.stopped hβ (fun _ ↦ min_le_left _ _) hτ_t_stop
    have hJ₂_stop := hJ₂.stopped hβ (fun _ ↦ min_le_left _ _) hτ_t_stop
    have hae_J := hJ₁_stop.ae_forall_eq_of_ae_eq hβ hJ₂_stop (Eventually.of_forall fun ω ↦ by
      refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_
      have hs_T : s ≤ T := hs.2.trans ((NNReal.coe_le_coe.mpr htT).trans_eq hT_coe)
      by_cases hs_τ : s.toNNReal ≤ min t (τ ω)
      · simp [hs_τ, hs_T, hT.le, hs_τ.trans (min_le_right _ _)]
      · simp [hs_τ])
    filter_upwards [hae₁, hae₂, hae_J] with ω hω₁ hω₂ hωJ ht_τ
    have hJeq := hωJ t le_rfl
    simp only [min_eq_left ht_τ, min_self] at hJeq
    rw [hω₁, hω₂, hJeq]
  have hpt_vec : ∀ t : ℝ≥0, t ≤ T.toNNReal → ∀ᵐ ω ∂P, t ≤ τ ω → Γ t ω = Iτ t ω :=
    fun t htT ↦ by
      filter_upwards [ae_all_iff.mpr fun k ↦ hpt t k htT] with ω hω ht_τ
      apply b.repr.injective; ext k
      rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm, hω k ht_τ, real_inner_comm]
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ).toNNReal ≤ τ ω →
      Γ (q : ℝ).toNNReal ω = Iτ (q : ℝ).toNNReal ω :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : (q : ℝ).toNNReal ≤ T.toNNReal
      · exact hpt_vec _ hq
      · exact Eventually.of_forall fun ω hle ↦ absurd (hle.trans (hτ_le ω)) hq
  filter_upwards [hrat] with ω hω t ht
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | ht_pos
  · have ht0 : t = 0 := h0.symm; subst ht0
    rw [(isMildStochasticConv_iff.mp hΓ).2.2.1 ω, (isMildStochasticConv_iff.mp hIτ).2.2.1 ω]
  · have hex : ∀ n : ℕ, ∃ q : ℚ,
        max 0 ((t : ℝ) - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < t := fun n ↦
      exists_rat_btwn (max_lt (NNReal.coe_pos.mpr ht_pos) (sub_lt_self _ (by positivity)))
    choose q hq1 hq2 using hex
    let s : ℕ → ℝ≥0 := fun n ↦ ((q n : ℝ)).toNNReal
    have hs_le : ∀ n, s n ≤ t := fun n ↦ Real.toNNReal_le_iff_le_coe.mpr (hq2 n).le
    have hlo_lim : Tendsto (fun n : ℕ ↦ (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hs_lim : Tendsto s atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds
        (fun n ↦ ?_) (fun n ↦ NNReal.coe_le_coe.mpr (hs_le n))
      rw [show (s n : ℝ) = (q n : ℝ) from
        Real.coe_toNNReal _ ((le_max_left _ _).trans_lt (hq1 n)).le]
      exact ((le_max_right _ _).trans_lt (hq1 n)).le
    exact tendsto_nhds_unique (((isMildStochasticConv_iff.mp hΓ).2.1 ω).tendsto t |>.comp hs_lim)
      ((((isMildStochasticConv_iff.mp hIτ).2.1 ω).tendsto t |>.comp hs_lim).congr
        fun n ↦ (hω (q n) ((hs_le n).trans ht)).symm)

end StoppingLocalization

/-! ### 2. Continuous Stochastic Factorization Identity -/

section StochasticFactorization

/-- **Da Prato–Zabczyk continuous stochastic factorization theorem** for any jointly
`AEStronglyMeasurable` singular mild stochastic convolution `Z` with `1 / p < α < η₀ / 2` and
`p ≥ 2`, proved unconditionally under standard Lean axioms. -/
theorem mildConvFactorization_of_aestronglyMeasurable_prod {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P)
    {α lam T : ℝ} (hα : α ∈ Ioo (1 / p) (η₀ / 2)) (hlam : 0 ≤ lam) (hT : 0 < T)
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ} {Z : ℝ≥0 → Ω → H}
    (hprog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j)))
    (hsymm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω))
    (hM_nn : ∀ ω, 0 ≤ M_Φ ω) (hM_int : Integrable (fun ω ↦ M_Φ ω ^ p) P)
    (hΦ_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω)
    (hZ_conv : IsSingularMildStochasticConv ℱ P β b ev e₀ α lam
      (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) Z)
    (hZ_prod_meas : AEStronglyMeasurable (fun q : ℝ × Ω ↦ Z q.1.toNNReal q.2)
      ((volume.restrict (Ioo 0 T)).prod P)) :
    ∃ I : ℝ≥0 → Ω → H,
      IsMildStochasticConv ℱ P β b ev e₀ lam
        (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) I ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
        I t.toNNReal ω = (Real.sin (α * Real.pi) / Real.pi) •
          factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at α lam
            (fun s ↦ Z s.toNNReal ω) t := by
  classical
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hgap := (isSpectralEmbedding_iff.mp hemb).1
  have hev := hgap.nonneg_at
  have hη₀_lt1 : η₀ < 1 := (hasSpectralSummabilityGap_iff ev c η₀).mp hgap |>.2.2.1
  have hα_pos : 0 < α := lt_trans (by positivity) hα.1
  have hα_ico : α ∈ Ioo (0 : ℝ) (η₀ / 2) := ⟨hα_pos, hα.2⟩
  have hα_lt1 : α < 1 := by linarith [hα.2, hη₀_lt1]
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  obtain ⟨Z₀, hZ₀_prog, hZ₀_conv, hZ₀_s_meas, hZ₀_ae_int, hZ₀_prod_int, _⟩ :=
    exists_stronglyProgressive_singularMildStochasticConv_bdg hemb hp hβ hα_ico hlam hT
      hprog hsymm hM_nn hM_int hΦ_bd
  have hZZ₀ :=
    ae_eq_of_isSingularMildStochasticConv_of_aestronglyMeasurable_prod hβ hZ_conv hZ₀_conv
      hZ_prod_meas (isStronglyProgressiveOn_aestronglyMeasurable_prod hZ₀_prog).1
  have hM_meas : AEStronglyMeasurable M_Φ P := by
    have heq : M_Φ = fun ω ↦ (M_Φ ω ^ p) ^ (1 / p) := by
      ext ω; rw [← Real.rpow_mul (hM_nn ω), mul_one_div_cancel (by linarith), Real.rpow_one]
    rw [heq]; exact (hM_int.aemeasurable.pow_const (1 / p)).aestronglyMeasurable
  have hM_sq_int : Integrable (fun ω ↦ M_Φ ω ^ 2) P :=
    integrable_sq_of_nonneg_integrable_rpow hM_nn hp hM_meas hM_int
  have hgood_ae : ∀ᵐ ω ∂P, (∀ s ∈ Ioc (0 : ℝ) T, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω) ∧
      IntegrableOn (fun s : ℝ ↦ ‖Z₀ s.toNNReal ω‖ ^ p) (Ioo 0 T) volume :=
    hΦ_bd.and hZ₀_ae_int
  obtain ⟨G₀, hG₀_meas, hG₀_ae, hG₀_spec⟩ :=
    exists_null_mask_set hgood_ae (fun ⦃N⦄ hN hPN ↦ hβ.measurableSet_zero_of_null hN hPN)
  let Φ_mask : ℝ≥0 → Ω → (H₀ →L[ℝ] H) := fun s ω ↦
    if ω ∈ G₀ then (if (s : ℝ) ≤ T then Φ s ω else 0) else 0
  let Z_mask : ℝ≥0 → Ω → H := fun s ω ↦ if ω ∈ G₀ then Z₀ s ω else 0
  have hΦm_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ_mask s ω (e₀ j)) :=
    fun j u hu ↦ by
      classical
      have hG_set : @MeasurableSet (Iic u × Ω) (Subtype.instMeasurableSpace.prod (ℱ u))
          {q : Iic u × Ω | q.2 ∈ G₀} :=
        (@measurable_snd (Iic u) Ω Subtype.instMeasurableSpace (ℱ u))
          (ℱ.mono (bot_le : 0 ≤ u) G₀ hG₀_meas)
      have hsm : @StronglyMeasurable (Iic u × Ω) H _ (Subtype.instMeasurableSpace.prod (ℱ u))
          (fun q : Iic u × Ω ↦ if q.2 ∈ G₀ then Φ q.1.1 q.2 (e₀ j) else 0) :=
        StronglyMeasurable.ite hG_set (hprog j u hu) (stronglyMeasurable_const (b := (0 : H)))
      rw [show (fun q : Iic u × Ω ↦ Φ_mask q.1 q.2 (e₀ j)) =
          (fun q : Iic u × Ω ↦ if q.2 ∈ G₀ then Φ q.1 q.2 (e₀ j) else 0) from funext fun q ↦ by
        have hq : (q.1 : ℝ) ≤ T := (NNReal.coe_le_coe.mpr (q.1.2.trans hu)).trans_eq hT_coe
        by_cases hG : q.2 ∈ G₀ <;> simp [Φ_mask, hq, hG]]
      exact hsm
  have hΦm_bd : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → ‖Φ_mask s ω‖ ≤ M_Φ ω :=
    fun s ω hs0 hsT ↦ by
      by_cases hG : ω ∈ G₀
      · simp only [Φ_mask, hG, ↓reduceIte, hsT]
        simpa [Real.toNNReal_coe] using (hG₀_spec ω hG).1 (s : ℝ) ⟨hs0, hsT⟩
      · simpa [Φ_mask, hG] using hM_nn ω
  have hΦm_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Φ_mask s ω = if (s : ℝ) ≤ T then Φ s ω else 0 :=
    hG₀_ae.mono fun ω hG s ↦ by simp [Φ_mask, hG]
  have hZm_prog : IsStronglyProgressiveOn ℱ T.toNNReal Z_mask := fun u hu ↦ by
    have hG_set : @MeasurableSet (Iic u × Ω) (Subtype.instMeasurableSpace.prod (ℱ u))
        {q : Iic u × Ω | q.2 ∈ G₀} :=
      (@measurable_snd (Iic u) Ω Subtype.instMeasurableSpace (ℱ u))
        (ℱ.mono (bot_le : 0 ≤ u) G₀ hG₀_meas)
    exact StronglyMeasurable.ite hG_set (hZ₀_prog u hu) stronglyMeasurable_const
  have hZm_s_meas : ∀ ω,
      AEStronglyMeasurable (fun s : ℝ ↦ Z_mask s.toNNReal ω) (volume.restrict (Ioo 0 T)) :=
    fun ω ↦ by
      by_cases hG : ω ∈ G₀
      · simp only [Z_mask, hG, ↓reduceIte]; exact hZ₀_s_meas ω
      · simp only [Z_mask, hG, ↓reduceIte]; exact aestronglyMeasurable_const
  have hZm_int_all : ∀ ω,
      IntegrableOn (fun s : ℝ ↦ ‖Z_mask s.toNNReal ω‖ ^ p) (Ioo 0 T) volume := fun ω ↦ by
    by_cases hG : ω ∈ G₀
    · simp only [Z_mask, hG, ↓reduceIte]; exact (hG₀_spec ω hG).2
    · simp only [Z_mask, hG, ↓reduceIte, norm_zero, Real.zero_rpow (by linarith : p ≠ 0)]
      exact integrableOn_zero
  have hZm_prod_int : Integrable (fun q : ℝ × Ω ↦ ‖Z_mask q.1.toNNReal q.2‖ ^ p)
      ((volume.restrict (Ioo 0 T)).prod P) := by
    have hsm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ ‖Z_mask q.1.toNNReal q.2‖ ^ p)
        ((volume.restrict (Ioo 0 T)).prod P) :=
      ((isStronglyProgressiveOn_aestronglyMeasurable_prod hZm_prog).1.norm.aemeasurable.pow_const
        p).aestronglyMeasurable
    refine hZ₀_prod_int.mono' hsm (Eventually.of_forall fun q ↦ ?_)
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hG : q.2 ∈ G₀
    · simp [Z_mask, hG]
    · simp only [Z_mask, hG, ↓reduceIte, norm_zero, Real.zero_rpow (by linarith : p ≠ 0)]
      exact Real.rpow_nonneg (norm_nonneg _) _
  have hZm_ae_eq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Z_mask s ω = Z₀ s ω :=
    hG₀_ae.mono fun ω hG s ↦ by simp [Z_mask, hG]
  let c_α : ℝ := Real.sin (α * Real.pi) / Real.pi
  let I_le : ℝ → Ω → H := fun t ω ↦
    c_α • factorizationOp b ev hev α lam (fun s ↦ Z_mask s.toNNReal ω) t
  let I_real : ℝ → Ω → H := fun t ω ↦
    if t ≤ T then I_le t ω
    else Real.exp (-lam * (t - T)) • b.spectralSemigroupOp ev hev (t - T) (I_le T ω)
  let I : ℝ≥0 → Ω → H := fun t ω ↦ I_real (t : ℝ) ω
  have hI_zero : ∀ ω, I 0 ω = 0 := fun ω ↦ by
    simp [I, I_real, I_le, hT.le, factorizationOp_def]
  have hI_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ I t ω) := fun ω ↦ by
    have hcont_le : ContinuousOn (fun t : ℝ ↦ I_le t ω) (Icc 0 T) :=
      (@continuousOn_factorizationOp H _ _ _ b ev hev hgap.tendsto_atTop p α T lam
        (by linarith) hα.1 (by linarith) hT hlam (fun s ↦ Z_mask s.toNNReal ω)
        (hZm_s_meas ω) (hZm_int_all ω)).const_smul c_α
    have hcont_ge : Continuous (fun t : ℝ ↦
        Real.exp (-lam * (t - T)) • b.spectralSemigroupOp ev hev (t - T) (I_le T ω)) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul
        ((b.continuous_spectralSemigroupOp_real_apply ev hev (I_le T ω)).comp
          (continuous_id.sub continuous_const))
    have hpiece : ContinuousOn (fun t : ℝ ↦ I_real t ω) (Ici 0) := by
      have hpw : (Iic T).piecewise (fun t ↦ I_le t ω)
          (fun t ↦ Real.exp (-lam * (t - T)) • b.spectralSemigroupOp ev hev (t - T) (I_le T ω)) =
          fun t ↦ I_real t ω := by
        ext t; simp [Set.piecewise, I_real, mem_Iic]
      rw [← hpw]
      refine ContinuousOn.piecewise (fun a ha ↦ ?_) ?_ ?_
      · rw [frontier_Iic] at ha
        rcases ha with ⟨_, ha_eq⟩; rw [mem_singleton_iff] at ha_eq; subst ha_eq
        simp [sub_self, b.spectralSemigroupOp_zero]
      · rw [closure_Iic, show Ici (0 : ℝ) ∩ Iic T = Icc 0 T from rfl]; exact hcont_le
      · exact hcont_ge.continuousOn
    exact hpiece.comp_continuous NNReal.continuous_coe fun t ↦ t.2
  have hI_le_adapt : ∀ t : ℝ≥0, (t : ℝ) ≤ T → StronglyMeasurable[ℱ t] (fun ω ↦ I_le (t : ℝ) ω) :=
    fun t htT ↦ by
      have hle_T : t ≤ T.toNNReal := NNReal.coe_le_coe.mp (htT.trans_eq hT_coe.symm)
      let μt := volume.restrict (Ioo (0 : ℝ) (t : ℝ))
      have _ : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
      let mH : MeasurableSpace H := borel H
      have _ : BorelSpace H := ⟨rfl⟩
      let mProd : MeasurableSpace (ℝ × Ω) := (inferInstance : MeasurableSpace ℝ).prod (ℱ t)
      let ψ_t : ℝ × Ω → Iic t × Ω := fun q ↦ (⟨min q.1.toNNReal t, min_le_right _ _⟩, q.2)
      have hψ_meas : @Measurable (ℝ × Ω) (Iic t × Ω) mProd
          (Subtype.instMeasurableSpace.prod (ℱ t)) ψ_t :=
        @Measurable.prodMk (ℝ × Ω) mProd (Iic t) Ω
          Subtype.instMeasurableSpace (ℱ t) _ _
          (((continuous_real_toNNReal.measurable.min measurable_const).comp
            (@measurable_fst ℝ Ω inferInstance (ℱ t))).subtype_mk)
          (@measurable_snd ℝ Ω inferInstance (ℱ t))
      have hZ_cut : @StronglyMeasurable (ℝ × Ω) H _ mProd
          (fun q : ℝ × Ω ↦ Z_mask (min q.1.toNNReal t) q.2) :=
        (hZm_prog t hle_T).comp_measurable hψ_meas
      have hpair : @Measurable (ℝ × Ω) (ℝ × H) mProd ((inferInstance : MeasurableSpace ℝ).prod mH)
          (fun q : ℝ × Ω ↦ ((t : ℝ) - q.1, Z_mask (min q.1.toNNReal t) q.2)) :=
        ((continuous_const.sub continuous_id).measurable.comp
          (@measurable_fst ℝ Ω inferInstance (ℱ t))).prodMk hZ_cut.measurable
      have hker_sm : @StronglyMeasurable (ℝ × Ω) H _ mProd
          (fun q : ℝ × Ω ↦ ((t : ℝ) - q.1) ^ (α - 1) • Real.exp (-lam * ((t : ℝ) - q.1)) •
            b.spectralSemigroupOp ev hev ((t : ℝ) - q.1) (Z_mask (min q.1.toNNReal t) q.2)) := by
        have hsc1 : @StronglyMeasurable (ℝ × Ω) ℝ _ mProd
            (fun q : ℝ × Ω ↦ ((t : ℝ) - q.1) ^ (α - 1)) :=
          (((measurable_const.sub measurable_id).pow_const (α - 1)).comp
            (@measurable_fst ℝ Ω inferInstance (ℱ t))).stronglyMeasurable
        have hsc2 : @StronglyMeasurable (ℝ × Ω) ℝ _ mProd
            (fun q : ℝ × Ω ↦ Real.exp (-lam * ((t : ℝ) - q.1))) :=
          ((Real.measurable_exp.comp
              (measurable_const.mul (measurable_const.sub measurable_id))).comp
            (@measurable_fst ℝ Ω inferInstance (ℱ t))).stronglyMeasurable
        have hop_sm : @StronglyMeasurable (ℝ × Ω) H _ mProd
            (fun q : ℝ × Ω ↦ b.spectralSemigroupOp ev hev ((t : ℝ) - q.1)
              (Z_mask (min q.1.toNNReal t) q.2)) :=
          ((continuous_spectralSemigroupOp_joint b ev hev).measurable.comp
            hpair).stronglyMeasurable
        exact hsc1.smul (hsc2.smul hop_sm)
      have hint_sm : StronglyMeasurable[ℱ t] (fun ω ↦ c_α • ∫ s in Ioo 0 (t : ℝ),
          ((t : ℝ) - s) ^ (α - 1) • Real.exp (-lam * ((t : ℝ) - s)) •
            b.spectralSemigroupOp ev hev ((t : ℝ) - s) (Z_mask (min s.toNNReal t) ω)) :=
        (@MeasureTheory.StronglyMeasurable.integral_prod_left' ℝ Ω H inferInstance (ℱ t) μt
          inferInstance inferInstance inferInstance _ hker_sm).const_smul c_α
      have heq_I : (fun ω ↦ I_le (t : ℝ) ω) = fun ω ↦ c_α • ∫ s in Ioo 0 (t : ℝ),
          ((t : ℝ) - s) ^ (α - 1) • Real.exp (-lam * ((t : ℝ) - s)) •
            b.spectralSemigroupOp ev hev ((t : ℝ) - s) (Z_mask (min s.toNNReal t) ω) := by
        ext ω; dsimp [I_le]; rw [factorizationOp_def]; congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hle : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2.le
        rw [min_eq_left hle]
      rw [heq_I]; exact hint_sm
  have hI_adapt : StronglyAdapted ℱ I := fun t ↦ by
    by_cases htT : (t : ℝ) ≤ T
    · rw [show I t = fun ω ↦ I_le (t : ℝ) ω from funext fun ω ↦ by simp [I, I_real, htT]]
      exact hI_le_adapt t htT
    · have hTt : T.toNNReal ≤ t :=
        NNReal.coe_le_coe.mp (hT_coe.symm ▸ (le_of_not_ge htT))
      rw [show I t = fun ω ↦ Real.exp (-lam * ((t : ℝ) - T)) •
          b.spectralSemigroupOp ev hev ((t : ℝ) - T) (I_le T ω) from
        funext fun ω ↦ by simp [I, I_real, htT]]
      have hT_sm : StronglyMeasurable[ℱ t] (fun ω ↦ I_le (T.toNNReal : ℝ) ω) :=
        (hI_le_adapt T.toNNReal (by rw [hT_coe])).mono (ℱ.mono hTt)
      rw [hT_coe] at hT_sm
      exact (((b.spectralSemigroupOp ev hev ((t : ℝ) - T)).continuous.comp_stronglyMeasurable
        hT_sm)).const_smul _
  have hI_coord : ∀ (t : ℝ≥0) (k : ℕ), ∃ J : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P β b t
        (fun s ω ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ))) •
          innerSL ℝ ((if (s : ℝ) ≤ T then Φ s ω else 0) (e₀ k))) J ∧
      (∀ᵐ ω ∂P, ⟪I t ω, b k⟫_ℝ = J t ω) := fun t k ↦ by
    by_cases ht0 : (t : ℝ) = 0
    · have htz : t = 0 := NNReal.coe_eq_zero.mp ht0; subst htz
      let Ψ0 : ℝ≥0 → Ω → (H →L[ℝ] ℝ) := fun s ω ↦
        Real.exp (-(ev k + lam) * ((0 : ℝ≥0) - (s : ℝ))) •
          innerSL ℝ ((if (s : ℝ) ≤ T then Φ s ω else 0) (e₀ k))
      have hΨ0_prog : IsStronglyProgressiveOn ℱ 0 Ψ0 := fun u hu ↦ by
        have huz : u = 0 := le_antisymm hu bot_le; subst huz
        let mU : MeasurableSpace (Iic (0 : ℝ≥0) × Ω) := Subtype.instMeasurableSpace.prod (ℱ 0)
        have hΦ0 : StronglyMeasurable[mU] (fun q : Iic (0 : ℝ≥0) × Ω ↦ Φ q.1.1 q.2 (e₀ k)) :=
          hprog k 0 bot_le
        have heq_f : (fun q : Iic (0 : ℝ≥0) × Ω ↦ Ψ0 q.1.1 q.2) =
            fun q : Iic (0 : ℝ≥0) × Ω ↦
              Real.exp (-(ev k + lam) * (0 - (q.1.1 : ℝ))) • innerSL ℝ (Φ q.1.1 q.2 (e₀ k)) :=
          funext fun q ↦ by
            have hq0 : q.1.1 = 0 := le_antisymm q.1.2 bot_le
            simp [Ψ0, hq0, hT.le]
        rw [heq_f]
        have hsc : StronglyMeasurable[mU]
            (fun q : Iic (0 : ℝ≥0) × Ω ↦ Real.exp (-(ev k + lam) * (0 - (q.1.1 : ℝ)))) :=
          ((Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub
            NNReal.continuous_coe.measurable))).comp
            (continuous_subtype_val.measurable.comp
              (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ 0)))).stronglyMeasurable
        exact hsc.smul ((innerSL ℝ (E := H)).continuous.comp_stronglyMeasurable hΦ0)
      have hΨ0_hs : ∀ s ≤ (0 : ℝ≥0), ∀ ω, (Ψ0 s ω).IsHilbertSchmidt := fun s _ ω ↦
        (isHilbertSchmidt_innerSL _).smul _
      have hΨ0_ae : ∀ ω, IntegrableOn (fun s : ℝ ↦ (Ψ0 s.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (Icc 0 (0 : ℝ)) volume := fun ω ↦ by
        simp [IntegrableOn, Measure.restrict_singleton]
      have hΨ0_int : Integrable (fun ω ↦ ∫ s in Icc 0 ((0 : ℝ≥0) : ℝ),
          (Ψ0 s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
        rw [show (fun ω ↦ ∫ s in Icc 0 ((0 : ℝ≥0) : ℝ),
            (Ψ0 s.toNNReal ω).hilbertSchmidtNorm ^ 2) = 0 from by
          ext ω; simp [Measure.restrict_singleton]]
        exact integrable_zero _ _ P
      obtain ⟨J0, hJ0, _⟩ := hβ.exists_isCylindricalHSWienerIntegral b 0 hΨ0_prog hΨ0_hs
        (Eventually.of_forall hΨ0_ae) hΨ0_int
      refine ⟨J0, hJ0, Eventually.of_forall fun ω ↦ ?_⟩
      rw [hI_zero ω, inner_zero_left, hJ0.eval_zero ω]
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.coe_nonneg (Ne.symm ht0)
      by_cases htT : (t : ℝ) ≤ T
      · obtain ⟨J, hJ, hae⟩ := factorizationOp_inner_eq_wienerIntegral hemb hp hβ hα.1 hα.2 hlam hT
          hprog hΦm_prog hM_nn hΦm_bd hM_sq_int hΦm_ae hZ₀_conv hZm_prog hZm_s_meas
          hZm_int_all hZm_prod_int hZm_ae_eq ht_pos htT k
        refine ⟨J, hJ, hae.mono fun ω hω ↦ ?_⟩
        simpa [I, I_real, I_le, c_α, htT] using hω
      · have hTt : T.toNNReal ≤ t :=
          NNReal.coe_le_coe.mp (hT_coe.symm ▸ (le_of_not_ge htT))
        obtain ⟨JT, hJT, haeT⟩ :=
          factorizationOp_inner_eq_wienerIntegral hemb hp hβ hα.1 hα.2 hlam hT
          hprog hΦm_prog hM_nn hΦm_bd hM_sq_int hΦm_ae hZ₀_conv hZm_prog hZm_s_meas
          hZm_int_all hZm_prod_int hZm_ae_eq (hT_coe.symm ▸ hT) (le_of_eq hT_coe) k
        let sc_t : ℝ≥0 → ℝ := fun s ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))
        have hsc_t_meas : Measurable sc_t :=
          Real.measurable_exp.comp
            (measurable_const.mul (measurable_const.sub NNReal.continuous_coe.measurable))
        let F_mask : ℝ≥0 → Ω → H := fun s ω ↦ if 0 < (s : ℝ) then Φ_mask s ω (e₀ k) else 0
        have hFm_prog : IsStronglyProgressiveOn ℱ T.toNNReal F_mask := fun u hu ↦ by
          let mU : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ u)
          have hset : @MeasurableSet (Iic u × Ω) mU {q : Iic u × Ω | 0 < (q.1.1 : ℝ)} :=
            ((NNReal.continuous_coe.measurable.comp continuous_subtype_val.measurable).comp
              (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u))) measurableSet_Ioi
          exact StronglyMeasurable.ite hset (hΦm_prog k u hu) stronglyMeasurable_const
        let Ψt : ℝ≥0 → Ω → (H →L[ℝ] ℝ) := fun s ω ↦
          sc_t s • innerSL ℝ ((if (s : ℝ) ≤ T then Φ s ω else 0) (e₀ k))
        let Ψt_mask : ℝ≥0 → Ω → (H →L[ℝ] ℝ) := fun s ω ↦
          sc_t s • innerSL ℝ (F_mask s ω)
        have hΨ_prog_aux : ∀ (F : ℝ≥0 → Ω → H)
            (_ : IsStronglyProgressiveOn ℱ T.toNNReal F)
            (_ : ∀ (s : ℝ≥0) ω, ¬ (s : ℝ) ≤ T → F s ω = 0),
            IsStronglyProgressiveOn ℱ t (fun s ω ↦ sc_t s • innerSL ℝ (F s ω)) :=
          fun F hF hF0 u hu ↦ by
            let mU : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ u)
            have hcoe_mU : @Measurable (Iic u × Ω) ℝ mU inferInstance
                (fun q : Iic u × Ω ↦ (q.1 : ℝ)) :=
              (NNReal.continuous_coe.measurable.comp continuous_subtype_val.measurable).comp
                (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u))
            have hF_cut : StronglyMeasurable[mU]
                (fun q : Iic u × Ω ↦ if (q.1 : ℝ) ≤ T then F (min q.1.1 T.toNNReal) q.2 else 0) :=
              by
                refine StronglyMeasurable.ite (hcoe_mU measurableSet_Iic) ?_
                  stronglyMeasurable_const
                by_cases huT : u ≤ T.toNNReal
                · rw [show (fun q : Iic u × Ω ↦ F (min q.1.1 T.toNNReal) q.2) =
                      (fun q : Iic u × Ω ↦ F q.1.1 q.2) from funext fun q ↦ by
                    congr 2; exact min_eq_left (q.1.2.trans huT)]
                  exact hF u huT
                · let ψ : Iic u × Ω → Iic T.toNNReal × Ω :=
                    fun q ↦ (⟨min q.1.1 T.toNNReal, min_le_right _ _⟩, q.2)
                  have hψ : @Measurable (Iic u × Ω) (Iic T.toNNReal × Ω) mU
                      (Subtype.instMeasurableSpace.prod (ℱ T.toNNReal)) ψ := by
                    refine @Measurable.prodMk (Iic u × Ω) mU (Iic T.toNNReal) Ω
                      Subtype.instMeasurableSpace (ℱ T.toNNReal) _ _ ?_ ?_
                    · exact ((continuous_subtype_val.measurable.min measurable_const).comp
                        (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u))).subtype_mk
                    · exact (@measurable_snd (Iic u) Ω Subtype.instMeasurableSpace
                        (ℱ T.toNNReal)).mono
                        (MeasurableSpace.prod_mono le_rfl (ℱ.mono (le_of_not_ge huT))) le_rfl
                  exact (hF T.toNNReal le_rfl).comp_measurable hψ
            have heq_f : (fun q : Iic u × Ω ↦ sc_t q.1.1 • innerSL ℝ (F q.1.1 q.2)) =
                fun q : Iic u × Ω ↦ sc_t q.1.1 • innerSL ℝ
                  (if (q.1 : ℝ) ≤ T then F (min q.1.1 T.toNNReal) q.2 else 0) :=
              funext fun q ↦ by
                by_cases hq : (q.1 : ℝ) ≤ T
                · have hle : q.1.1 ≤ T.toNNReal := NNReal.coe_le_coe.mp (hq.trans_eq hT_coe.symm)
                  simp [hq, min_eq_left hle]
                · simp [hq, hF0 q.1.1 q.2 hq]
            rw [heq_f]
            exact ((hsc_t_meas.comp (continuous_subtype_val.measurable.comp
              (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u)))).stronglyMeasurable).smul
                ((innerSL ℝ (E := H)).continuous.comp_stronglyMeasurable hF_cut)
        have hΨt_prog : IsStronglyProgressiveOn ℱ t Ψt :=
          hΨ_prog_aux (fun s ω ↦ (if (s : ℝ) ≤ T then Φ s ω else 0) (e₀ k))
            (fun u hu ↦ by
              rw [show (fun q : Iic u × Ω ↦
                  (if (q.1 : ℝ) ≤ T then Φ q.1.1 q.2 else 0) (e₀ k)) =
                  fun q : Iic u × Ω ↦ Φ q.1.1 q.2 (e₀ k) from funext fun q ↦ by
                have hq : (q.1 : ℝ) ≤ T := (NNReal.coe_le_coe.mpr (q.1.2.trans hu)).trans_eq hT_coe
                simp [hq]]
              exact hprog k u hu)
            (fun s ω hs ↦ by simp [hs])
        have hΨtm_prog : IsStronglyProgressiveOn ℱ t Ψt_mask :=
          hΨ_prog_aux F_mask hFm_prog (fun s ω hs ↦ by simp [F_mask, Φ_mask, hs])
        have hΨt_hs : ∀ s ≤ t, ∀ ω, (Ψt s ω).IsHilbertSchmidt := fun s _ ω ↦
          (isHilbertSchmidt_innerSL _).smul (sc_t s)
        have hΨtm_hs : ∀ s ≤ t, ∀ ω, (Ψt_mask s ω).IsHilbertSchmidt := fun s _ ω ↦
          (isHilbertSchmidt_innerSL _).smul (sc_t s)
        have hM₀_pos : 0 < M₀ := (isSpectralEmbedding_iff.mp hemb).2.2.1
        have hbd_m : ∀ s ≤ t, ∀ ω, (Ψt_mask s ω).hilbertSchmidtNorm ^ 2 ≤
            M₀ ^ 2 * M_Φ ω ^ 2 := fun s hs ω ↦ by
          rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow, hilbertSchmidtNorm_innerSL_sq,
            Real.norm_eq_abs, sq_abs]
          have hsc1 : sc_t s ^ 2 ≤ 1 := by
            have he : Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, NNReal.coe_le_coe.mpr hs])
            nlinarith [Real.exp_pos (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))]
          have hnorm : ‖F_mask s ω‖ ≤ M_Φ ω * M₀ := by
            by_cases hs0 : 0 < (s : ℝ)
            · by_cases hsT : (s : ℝ) ≤ T
              · simp only [F_mask, hs0, ↓reduceIte]
                calc ‖Φ_mask s ω (e₀ k)‖ ≤ ‖Φ_mask s ω‖ * ‖e₀ k‖ :=
                  ContinuousLinearMap.le_opNorm _ _
                  _ ≤ M_Φ ω * M₀ := mul_le_mul (hΦm_bd s ω hs0 hsT)
                      ((isSpectralEmbedding_iff.mp hemb).2.2.2.2 k) (norm_nonneg _) (hM_nn ω)
              · simp only [F_mask, Φ_mask, hsT, ↓reduceIte, zero_apply, ite_self, norm_zero]
                exact mul_nonneg (hM_nn ω) hM₀_pos.le
            · simp only [F_mask, hs0, ↓reduceIte, norm_zero]
              exact mul_nonneg (hM_nn ω) hM₀_pos.le
          have hnsq : ‖F_mask s ω‖ ^ 2 ≤ M₀ ^ 2 * M_Φ ω ^ 2 := by
            nlinarith [norm_nonneg (F_mask s ω), mul_nonneg (hM_nn ω) hM₀_pos.le]
          exact mul_le_of_le_one_left (sq_nonneg _) hsc1 |>.trans hnsq
        have hΨtm_ae : ∀ ω, IntegrableOn (fun s : ℝ ↦ (Ψt_mask s.toNNReal ω).hilbertSchmidtNorm ^ 2)
            (Icc 0 (t : ℝ)) volume := fun ω ↦ by
          have hp_raw := isStronglyProgressiveOn_hilbertSchmidtNorm_sq b hΨtm_prog hΨtm_hs
          have hp_prog : IsStronglyProgressiveOn ℱ (t : ℝ).toNNReal
              (fun s ω ↦ (Ψt_mask s ω).hilbertSchmidtNorm ^ 2) := fun u hu ↦ by
            rw [Real.toNNReal_coe] at hu; exact hp_raw u hu
          have hsm := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hp_prog).2 ω
          have hint_Ioo : IntegrableOn (fun s : ℝ ↦ (Ψt_mask s.toNNReal ω).hilbertSchmidtNorm ^ 2)
              (Ioo 0 (t : ℝ)) volume := by
            refine ((integrableOn_const (C := M₀ ^ 2 * M_Φ ω ^ 2)
                (hs := measure_Ioo_lt_top.ne)).mono'
              hsm ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_))
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact hbd_m s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2.le) ω
          exact (hint_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm).congr_set_ae Ioc_ae_eq_Icc.symm
        have hΨtm_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) (t : ℝ),
            (Ψt_mask s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
          have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in Icc (0 : ℝ) (t : ℝ),
              (Ψt_mask s.toNNReal ω).hilbertSchmidtNorm ^ 2) :=
            (isStronglyProgressiveOn_hilbertSchmidtNorm_sq b hΨtm_prog
              hΨtm_hs).stronglyMeasurable_setIntegral_Icc le_rfl
          refine (hM_sq_int.const_mul ((t : ℝ) * M₀ ^ 2)).mono'
            (hsm.mono (ℱ.le t)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
          have hmono := setIntegral_mono_on (hΨtm_ae ω)
            (integrableOn_const (C := M₀ ^ 2 * M_Φ ω ^ 2)
              (hs := isCompact_Icc.measure_lt_top.ne))
            measurableSet_Icc fun s hs ↦ hbd_m s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le t.coe_nonneg, sub_zero]
            at hmono
          refine hmono.trans_eq ?_; ring
        obtain ⟨Jt, hJt_m, _, _, _⟩ := hβ.exists_isCylindricalHSWienerIntegral b t hΨtm_prog
          hΨtm_hs (Eventually.of_forall hΨtm_ae) hΨtm_int
        have hne0 : ∀ᵐ s : ℝ ∂(volume.restrict (Icc 0 (t : ℝ))), s ≠ 0 :=
          ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
        have hae_m_orig : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc 0 (t : ℝ))),
            Ψt_mask s.toNNReal ω = Ψt s.toNNReal ω := by
          filter_upwards [hΦm_ae] with ω hω
          filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with s hs hs0
          have hs_pos : 0 < (s.toNNReal : ℝ) := by
            rw [Real.coe_toNNReal s hs.1]; exact lt_of_le_of_ne hs.1 hs0.symm
          simp only [Ψt_mask, F_mask, hs_pos, ↓reduceIte, hω s.toNNReal, Ψt]
        have hJt : IsCylindricalHSWienerIntegral ℱ P β b t Ψt Jt :=
          hJt_m.congr_integrand_ae hΨt_prog hΨt_hs hae_m_orig
        have hstop_T : ∀ u ≤ t, MeasurableSet[ℱ u] {ω | T.toNNReal ≤ u} := fun u _ ↦ by
          by_cases h : T.toNNReal ≤ u
          · rw [show {ω : Ω | T.toNNReal ≤ u} = Set.univ from by ext; simp [h]]
            exact @MeasurableSet.univ _ (ℱ u)
          · rw [show {ω : Ω | T.toNNReal ≤ u} = ∅ from by ext; simp [h]]
            exact @MeasurableSet.empty _ (ℱ u)
        have hJt_stop := hJt.stopped hβ (fun _ ↦ hTt) hstop_T
        have hJt_t_T : ∀ᵐ ω ∂P, Jt T.toNNReal ω = Jt t ω := by
          have hcongr : ∀ s ≤ t, ∀ ω, (if s ≤ T.toNNReal then Ψt s ω else 0) = Ψt s ω :=
            fun s _ ω ↦ by
              by_cases hsT : s ≤ T.toNNReal
              · simp [hsT]
              · have hgt : ¬ (s : ℝ) ≤ T :=
                fun h ↦ hsT (NNReal.coe_le_coe.mp (h.trans_eq hT_coe.symm))
                simp [hsT, Ψt, hgt]
          have hae := (hJt_stop.congr_integrand hcongr).ae_forall_eq_of_ae_eq hβ hJt
            (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
          filter_upwards [hae] with ω hω
          simpa [min_eq_right hTt] using hω t le_rfl
        let c_t : ℝ := Real.exp (-(ev k + lam) * ((t : ℝ) - T))
        have hJt_T_eq : ∀ᵐ ω ∂P, Jt T.toNNReal ω = c_t * JT T.toNNReal ω := by
          have hJt_sub := isCylindricalHSWienerIntegral_mono_horizon hTt hJt
          have hJT_smul := hJT.wSmul hβ c_t
          have hcongr_T : ∀ s ≤ T.toNNReal, ∀ ω,
              c_t • (Real.exp (-(ev k + lam) * ((T.toNNReal : ℝ) - (s : ℝ))) •
                innerSL ℝ ((if (s : ℝ) ≤ T then Φ s ω else 0) (e₀ k))) = Ψt s ω :=
            fun s _ ω ↦ by
              dsimp [Ψt, sc_t, c_t]
              rw [smul_smul, ← Real.exp_add, max_eq_left hT.le]
              congr 2; ring
          have hae := hJt_sub.ae_forall_eq_of_ae_eq hβ (hJT_smul.congr_integrand hcongr_T)
            (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
          exact hae.mono fun ω hω ↦ hω T.toNNReal le_rfl
        refine ⟨Jt, hJt, ?_⟩
        filter_upwards [haeT, hJt_t_T, hJt_T_eq] with ω hωT hωtT hωJT
        have hI_eq : I t ω = Real.exp (-lam * ((t : ℝ) - T)) •
            b.spectralSemigroupOp ev hev ((t : ℝ) - T) (I_le T ω) := by
          simp [I, I_real, htT]
        have hsa :=
          ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
            (b.isSelfAdjoint_spectralSemigroupOp ev hev ((t : ℝ) - T))
        have hT_nonneg : 0 ≤ (t : ℝ) - T := sub_nonneg.mpr (le_of_not_ge htT)
        have hsa_eq := hsa (I_le T ω) (b k)
        change ⟪b.spectralSemigroupOp ev hev ((t : ℝ) - T) (I_le T ω), b k⟫_ℝ =
            ⟪I_le T ω, b.spectralSemigroupOp ev hev ((t : ℝ) - T) (b k)⟫_ℝ at hsa_eq
        rw [hI_eq, real_inner_smul_left, hsa_eq, real_inner_comm,
          b.spectralSemigroupOp_apply_basis, max_eq_left hT_nonneg, inner_smul_left,
          starRingEnd_apply, star_trivial, real_inner_comm (I_le T ω) (b k)]
        have hωT' : ⟪I_le T ω, b k⟫_ℝ = JT T.toNNReal ω := by
          simpa [I_le, hT_coe] using hωT
        rw [hωT', ← hωtT, hωJT]
        dsimp [c_t]
        have hexp : Real.exp (-(ev k + lam) * ((t : ℝ) - T)) =
            Real.exp (-lam * ((t : ℝ) - T)) * Real.exp (-ev k * ((t : ℝ) - T)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
  refine ⟨I, isMildStochasticConv_iff.mpr ⟨hI_adapt, hI_cont, hI_zero, hI_coord⟩, ?_⟩
  filter_upwards [hZm_ae_eq, hZZ₀] with ω hωm hωZ t ht
  have htc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
  have hI_eq : I t.toNNReal ω = I_le t ω := by
    simp only [I, I_real, htc, ht.2, ↓reduceIte]
  rw [hI_eq]
  dsimp [I_le, c_α]
  congr 1
  rw [factorizationOp_def, factorizationOp_def]
  have hae_s : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), Z_mask s.toNNReal ω = Z s.toNNReal ω :=
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hωZ).mono fun s hs ↦ by
      rw [hωm s.toNNReal, hs]
  refine integral_congr_ae (hae_s.mono fun s hs ↦ by dsimp only; rw [hs])

/-- Continuous stochastic factorization theorem when the singular mild stochastic convolution `Z`
is strongly progressive on `[0, T]`. -/
theorem mildConvFactorization_of_isStronglyProgressiveOn {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P)
    {α lam T : ℝ} (hα : α ∈ Ioo (1 / p) (η₀ / 2)) (hlam : 0 ≤ lam) (hT : 0 < T)
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ} {Z : ℝ≥0 → Ω → H}
    (hprog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j)))
    (hsymm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω))
    (hM_nn : ∀ ω, 0 ≤ M_Φ ω) (hM_int : Integrable (fun ω ↦ M_Φ ω ^ p) P)
    (hΦ_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω)
    (hZ_prog : IsStronglyProgressiveOn ℱ T.toNNReal Z)
    (hZ_conv : IsSingularMildStochasticConv ℱ P β b ev e₀ α lam
      (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) Z) :
    ∃ I : ℝ≥0 → Ω → H,
      IsMildStochasticConv ℱ P β b ev e₀ lam
        (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) I ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
        I t.toNNReal ω = (Real.sin (α * Real.pi) / Real.pi) •
          factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at α lam
            (fun s ↦ Z s.toNNReal ω) t :=
  mildConvFactorization_of_aestronglyMeasurable_prod hemb hp hβ hα hlam hT hprog hsymm hM_nn
    hM_int hΦ_bd hZ_conv (isStronglyProgressiveOn_aestronglyMeasurable_prod hZ_prog).1

/-- Unconditional realization of the Da Prato–Zabczyk stochastic factorization theorem under
standard
Lean axioms: given an admissible factorization exponent `1 / p < α < η₀ / 2` with `p ≥ 2`, there
exist a continuous mild stochastic convolution `I` and a strongly progressive singular mild
stochastic convolution `Z` satisfying the factorization identity `I_t = (sin(α π)/π) R_α Z_t`. -/
theorem mildConvFactorization_of_isSpectralEmbedding {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {p : ℝ} (hp : 2 ≤ p) :
    ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
      {β : ℕ → ℝ≥0 → Ω → ℝ}, IsNormalCylindricalBrownian ℱ β P →
      ∀ {α lam T : ℝ}, 1 / p < α → α < η₀ / 2 → 0 ≤ lam → 0 < T →
      ∀ {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ},
        (∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j))) →
        (∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω)) →
        (∀ ω, 0 ≤ M_Φ ω) → Integrable (fun ω ↦ M_Φ ω ^ p) P →
        (∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω) →
        ∃ (I Z : ℝ≥0 → Ω → H),
          IsMildStochasticConv ℱ P β b ev e₀ lam
            (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) I ∧
          IsSingularMildStochasticConv ℱ P β b ev e₀ α lam
            (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) Z ∧
          IsStronglyProgressiveOn ℱ T.toNNReal Z ∧
          (∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z s.toNNReal ω) (volume.restrict (Ioo 0 T))) ∧
          (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Z s.toNNReal ω‖ ^ p) (Ioo 0 T) volume) ∧
          Integrable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p)
            ((volume.restrict (Ioo 0 T)).prod P) ∧
          ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
            I t.toNNReal ω = (Real.sin (α * Real.pi) / Real.pi) •
              factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at α lam
                (fun s ↦ Z s.toNNReal ω) t := by
  intro Ω mΩ ℱ P β hβ α lam T hα1 hα2 hlam hT Φ M_Φ hprog hsymm hM_nn hM_int hΦ_bd
  have hα_pos : α ∈ Ioo (0 : ℝ) (η₀ / 2) := ⟨lt_trans (by positivity) hα1, hα2⟩
  obtain ⟨Z, hZ_prog, hZ_conv, hZ_s_meas, hZ_ae_int, hZ_prod_int, _⟩ :=
    exists_stronglyProgressive_singularMildStochasticConv_bdg hemb hp hβ hα_pos hlam hT
      hprog hsymm hM_nn hM_int hΦ_bd
  obtain ⟨I, hI_conv, hI_fac⟩ :=
    mildConvFactorization_of_isStronglyProgressiveOn hemb hp hβ ⟨hα1, hα2⟩ hlam hT
      hprog hsymm hM_nn hM_int hΦ_bd hZ_prog hZ_conv
  exact ⟨I, Z, hI_conv, hZ_conv, hZ_prog, hZ_s_meas, hZ_ae_int, hZ_prod_int, hI_fac⟩

/-- Unconditional combined singular BDG, continuous stochastic factorization, and stopping-time
localization theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
realizing the full Da Prato–Zabczyk factorization-BDG-stopping package with explicit constant
`hilbertBdgConst p`. -/
theorem mildConvFactorizationStop_of_isSpectralEmbedding {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_bdg : ℝ, 0 < C_bdg ∧
      ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {β : ℕ → ℝ≥0 → Ω → ℝ}, IsNormalCylindricalBrownian ℱ β P →
        ∀ {α lam T : ℝ}, 1 / p < α → α < η₀ / 2 → 0 ≤ lam → 0 < T →
        ∀ {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ},
          (∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j))) →
          (∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω)) →
          (∀ ω, 0 ≤ M_Φ ω) → Integrable (fun ω ↦ M_Φ ω ^ p) P →
          (∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω) →
          (∃ (I Z : ℝ≥0 → Ω → H),
            IsMildStochasticConv ℱ P β b ev e₀ lam
              (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) I ∧
            IsSingularMildStochasticConv ℱ P β b ev e₀ α lam
              (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) Z ∧
            (∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z s.toNNReal ω)
              (volume.restrict (Ioo 0 T))) ∧
            (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Z s.toNNReal ω‖ ^ p) (Ioo 0 T) volume) ∧
            Integrable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p)
              ((volume.restrict (Ioo 0 T)).prod P) ∧
            (∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
              I t.toNNReal ω = (Real.sin (α * Real.pi) / Real.pi) •
                factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at α lam
                  (fun s ↦ Z s.toNNReal ω) t) ∧
            (∀ t ∈ Icc (0 : ℝ) T,
              Integrable (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
                ∑' j, ‖Real.exp (-lam * (t - s)) •
                  b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                    (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) P ∧
              ∫ ω, ‖Z t.toNNReal ω‖ ^ p ∂P ≤ C_bdg *
                ∫ ω, (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
                  ∑' j, ‖Real.exp (-lam * (t - s)) •
                    b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                      (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P)) ∧
          (∀ {Γ Iτ : ℝ≥0 → Ω → H} {τ : Ω → ℝ≥0},
            (∀ ω, τ ω ≤ T.toNNReal) →
            (∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) →
            IsMildStochasticConv ℱ P β b ev e₀ lam Φ Γ →
            IsMildStochasticConv ℱ P β b ev e₀ lam
              (fun s ω ↦ if (s : ℝ) ≤ T then (if s ≤ τ ω then Φ s ω else 0) else 0) Iτ →
            ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω → Γ t ω = Iτ t ω) := by
  refine ⟨hilbertBdgConst p, hilbertBdgConst_pos p, ?_⟩
  intro Ω mΩ ℱ P β hβ α lam T hα1 hα2 hlam hT Φ M_Φ hprog hsymm hM_nn hM_int hΦ_bd
  refine ⟨?_, fun hτ_le hτ_meas hΓ hIτ ↦
    isMildStochasticConv_ae_eq_stopped hβ hT hτ_le hτ_meas hΓ hIτ⟩
  have hα_pos : α ∈ Ioo (0 : ℝ) (η₀ / 2) := ⟨lt_trans (by positivity) hα1, hα2⟩
  obtain ⟨Z, hZ_prog, hZ_conv, hZ_s_meas, hZ_ae_int, hZ_prod_int, hZ_bdg⟩ :=
    exists_stronglyProgressive_singularMildStochasticConv_bdg hemb hp hβ hα_pos hlam hT
      hprog hsymm hM_nn hM_int hΦ_bd
  obtain ⟨I, hI_conv, hI_fac⟩ :=
    mildConvFactorization_of_isStronglyProgressiveOn hemb hp hβ ⟨hα1, hα2⟩ hlam hT
      hprog hsymm hM_nn hM_int hΦ_bd hZ_prog hZ_conv
  exact ⟨I, Z, hI_conv, hZ_conv, hZ_s_meas, hZ_ae_int, hZ_prod_int, hI_fac,
    fun t ht ↦ ⟨(hZ_bdg t ht).2.1, (hZ_bdg t ht).2.2⟩⟩

/-- Nontrivial $\ell^2(\mathbb{N}, \mathbb{R})$ positive witness for
`mildConvFactorization_of_isSpectralEmbedding` with strictly positive $L^2$ mild convolution
energy. -/
private theorem witness_mildConvolutionFactorization_l2 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : Nontrivial H) (b : HilbertBasis ℕ ℝ H),
      let ev := fun k : ℕ ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
      ∃ (hemb : IsSpectralEmbedding b ev (Real.pi ^ 2) (1 / 2)
          (ContinuousLinearMap.id ℝ H) (fun k ↦ b k) 1)
        (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
        (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℕ → ℝ≥0 → Ω → ℝ)
        (_ : IsNormalCylindricalBrownian ℱ β P) (I Z : ℝ≥0 → Ω → H),
        IsMildStochasticConv ℱ P β b ev (fun k ↦ b k) 0
          (fun s _ ↦ if (s : ℝ) ≤ 1 then ContinuousLinearMap.id ℝ H else 0) I ∧
        IsSingularMildStochasticConv ℱ P β b ev (fun k ↦ b k) (3 / 16) 0
          (fun s _ ↦ if (s : ℝ) ≤ 1 then ContinuousLinearMap.id ℝ H else 0) Z ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) 1,
          I t.toNNReal ω = (Real.sin ((3 / 16 : ℝ) * Real.pi) / Real.pi) •
            factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (3 / 16) 0
              (fun s ↦ Z s.toNNReal ω) t) ∧
        0 < ∫ ω, ⟪I 1 ω, b 0⟫_ℝ ^ 2 ∂P := by
  obtain ⟨H, inst1, inst2, inst3, instN, b, hemb⟩ := isSpectralEmbedding_dirichlet_l2
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian.{0} ℕ
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hprog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ (1 : ℝ).toNNReal
      (fun _ (_ : Ω) ↦ (ContinuousLinearMap.id ℝ H) (b j)) := fun j u _ ↦
    stronglyMeasurable_const
  have hsymm : ∀ (s : ℝ≥0) (_ : Ω), 0 < (s : ℝ) → (s : ℝ) ≤ 1 →
      IsSymmetricOnBasis b (fun k ↦ b k) (ContinuousLinearMap.id ℝ H) := by
    intro _ _ _ _
    simp [isSymmetricOnBasis_iff]
  obtain ⟨I, Z, hI_conv, hZ_conv, _, _, _, _, hI_fac⟩ :=
    mildConvFactorization_of_isSpectralEmbedding hemb (p := 8) (by norm_num) hβ
      (α := 3 / 16) (lam := 0) (T := 1) (by norm_num) (by norm_num) le_rfl one_pos
      (Φ := fun _ _ ↦ ContinuousLinearMap.id ℝ H) (M_Φ := fun _ ↦ 1)
      hprog hsymm (fun _ ↦ zero_le_one) (integrable_const _)
      (Eventually.of_forall fun _ _ _ ↦ ContinuousLinearMap.norm_id_le)
  have hI_orig : IsMildStochasticConv ℱ P β b
      (fun k : ℕ ↦ (((k : ℝ) + 1) * Real.pi) ^ 2) (fun k ↦ b k) 0
      (fun s _ ↦ if (s : ℝ) ≤ 1 then ContinuousLinearMap.id ℝ H else 0) I := hI_conv
  obtain ⟨J, hJ, hae⟩ := (isMildStochasticConv_iff.mp hI_orig).2.2.2 1 0
  have hiso := hJ.integral_norm_sq_eq le_rfl
  have heq_sq : ∫ ω, ⟪I 1 ω, b 0⟫_ℝ ^ 2 ∂P =
      ∫ s in Icc (0 : ℝ) 1, (if (s.toNNReal : ℝ) ≤ 1 then
        Real.exp (-((((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * (1 - (s.toNNReal : ℝ))) ^ 2 else 0) := by
    have heq_lhs : (fun ω ↦ ⟪I 1 ω, b 0⟫_ℝ ^ 2) =ᵐ[P] fun ω ↦ ‖J 1 ω‖ ^ 2 :=
      hae.mono fun ω hω ↦ by simp [hω, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae heq_lhs, hiso]
    trans ∫ (_ : Ω), (∫ s in Icc (0 : ℝ) 1, (if (s.toNNReal : ℝ) ≤ 1 then
        Real.exp (-((((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 *
          (1 - (s.toNNReal : ℝ))) ^ 2 else 0)) ∂P
    · congr 1; ext ω
      rw [NNReal.coe_one]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
      have hle1 : (s.toNNReal : ℝ) ≤ 1 := by rw [hsc]; exact hs.2
      simp only [hle1, ↓reduceIte, add_zero, ContinuousLinearMap.id_apply]
      rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow, hilbertSchmidtNorm_innerSL_sq,
        b.orthonormal.norm_eq_one 0, one_pow, mul_one, Real.norm_eq_abs, sq_abs]
    · rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  have hpos : 0 < ∫ ω, ⟪I 1 ω, b 0⟫_ℝ ^ 2 ∂P := by
    rw [heq_sq, integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
    have hlow : ∀ s ∈ Ioo (0 : ℝ) 1, Real.exp (-2 * Real.pi ^ 2) ≤
        if (s.toNNReal : ℝ) ≤ 1 then
          Real.exp (-((((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * (1 - (s.toNNReal : ℝ))) ^ 2
        else 0 := fun s hs ↦ by
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
      have hle1 : s ≤ 1 := hs.2.le
      simp only [hsc, hle1, ↓reduceIte, Nat.cast_zero, zero_add, one_mul]
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      simp only [Nat.cast_ofNat]
      nlinarith [Real.pi_pos, hs.1]
    have hint_f : IntegrableOn (fun s : ℝ ↦ if (s.toNNReal : ℝ) ≤ 1 then
        Real.exp (-((((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * (1 - (s.toNNReal : ℝ))) ^ 2
      else 0) (Ioo 0 1) volume := by
      have hsm : AEStronglyMeasurable (fun s : ℝ ↦ if (s.toNNReal : ℝ) ≤ 1 then
          Real.exp (-((((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * (1 - (s.toNNReal : ℝ))) ^ 2
        else 0) (volume.restrict (Ioo 0 1)) := by
        refine Measurable.aestronglyMeasurable ?_
        refine Measurable.ite
          ((NNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable)
            measurableSet_Iic)
          ?_ measurable_const
        exact ((Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub
          (NNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable)))).pow_const
          2)
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono' hsm
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
      have hle1 : s ≤ 1 := hs.2.le
      simp only [hsc, hle1, ↓reduceIte, Nat.cast_zero, zero_add, one_mul,
        Real.norm_of_nonneg (sq_nonneg _)]
      have hexp1 : Real.exp (-Real.pi ^ 2 * (1 - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hs.2])
      nlinarith [Real.exp_pos (-Real.pi ^ 2 * (1 - s))]
    have hmono := setIntegral_mono_on
      (integrableOn_const (C := Real.exp (-2 * Real.pi ^ 2)) (hs := measure_Ioo_lt_top.ne))
      hint_f measurableSet_Ioo hlow
    have hc_pos : 0 < ∫ _ in Ioo (0 : ℝ) 1, Real.exp (-2 * Real.pi ^ 2) := by
      simp [Real.exp_pos]
    exact lt_of_lt_of_le hc_pos hmono
  exact ⟨H, inst1, inst2, inst3, instN, b, hemb, Ω, mΩ, hNontriv, ℱ, P, β, hβ, I, Z, hI_conv,
    hZ_conv, hI_fac, hpos⟩

end StochasticFactorization

end PaperLib.ProbabilityTheory

end

