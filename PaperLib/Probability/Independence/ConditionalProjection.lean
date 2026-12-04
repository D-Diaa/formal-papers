module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Conditional Expectation Projections under Conditional Independence

General Banach-valued $L^1$ conditional expectation projection theorems for conditionally
independent $\sigma$-algebras (`ProbabilityTheory.CondIndep`) and random variables
(`ProbabilityTheory.CondIndepFun`):

If $\mathcal{F} \perp\!\!\!\perp_{\mathcal{G}} \mathcal{H}$ on a standard Borel finite measure
space $(\Omega, \mathcal{F}_\Omega, \mu)$, then for any $\mu$-integrable Banach-valued
observable $f \colon \Omega \to E$ that is $\mathcal{H}$-measurable (or a.e.
$\mathcal{H}$-measurable),
\[
  \mu[f \mid \mathcal{F} \sqcup \mathcal{G}] = \mu[f \mid \mathcal{G}] \qquad \mu\text{-a.e.}
\]
Similarly, if $Z \perp\!\!\!\perp_W X$, then $\mu[f \circ Z \mid W, X] = \mu[f \circ Z \mid W]$
and $\mu[(g \circ Z) \cdot (h \circ X) \mid W] = \mu[g \circ Z \mid W] \cdot \mu[h \circ X \mid W]$
almost everywhere under integrability.

## Main declarations

- `ProbabilityTheory.condExp_sup_eq_of_condIndep`: $L^1$ Banach-valued projection for
  `StronglyMeasurable[mH]` integrable functions under `CondIndep mG mF mH hmG μ`.
- `ProbabilityTheory.condExp_sup_eq_of_condIndep_ae`: extension to functions a.e. equal to a
  `StronglyMeasurable[mH]` function.
- `ProbabilityTheory.condExp_sup_right_eq_of_condIndep`: symmetric $\mathcal{G} \sqcup \mathcal{F}$
  form.
- `ProbabilityTheory.CondIndep.condExp_sup_eq_right` and
  `ProbabilityTheory.CondIndep.condExp_sup_eq_left`: dot-notation forms.
- `ProbabilityTheory.CondIndepFun.condExp_comp_prodMk_eq`,
  `ProbabilityTheory.CondIndepFun.condExp_comp_prodMk_eq'`, and
  `ProbabilityTheory.CondIndepFun.condExp_id_prodMk_eq`: projection for random variables
  satisfying `CondIndepFun`.
- `ProbabilityTheory.CondIndepFun.condExp_mul_eq_mul_of_condIndepFun`: conditional factorization
  `μ[(g ∘ Z) * (h ∘ X) | W] =ᵐ[μ] μ[g ∘ Z | W] * μ[h ∘ X | W]`.
- `ProbabilityTheory.condExp_sup_eq_of_condIndep_coinPairWitness` and
  `ProbabilityTheory.exists_condExp_sup_ne_of_not_condIndep`: non-vacuity and sharpness witnesses on
  the uniform coin-pair space.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace ProbabilityTheory

section ConditionalProjectionCore

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma condExp_indicator_const_sup_eq_of_condIndep
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {mF mG mH : MeasurableSpace Ω}
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ)
    {H : Set Ω} (hH : MeasurableSet[mH] H) (c : E) :
    μ[H.indicator (fun _ ↦ c) | mF ⊔ mG] =ᵐ[μ] μ[H.indicator (fun _ ↦ c) | mG] := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ c
  have h1_int : Integrable (H.indicator fun _ ↦ (1 : ℝ)) μ :=
    Integrable.indicator (integrable_const (1 : ℝ)) (hmH _ hH)
  have hL_eq : L ∘ H.indicator (fun _ ↦ (1 : ℝ)) = H.indicator (fun _ ↦ c) := by
    ext ω
    by_cases hω : ω ∈ H <;> simp [L, hω]
  have hsup := (L.comp_condExp_comm h1_int (m := mF ⊔ mG)).symm
  have hG := (L.comp_condExp_comm h1_int (m := mG)).symm
  rw [hL_eq] at hsup hG
  refine hsup.trans (EventuallyEq.trans ?_ hG.symm)
  filter_upwards [TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmF hmG hmH hCI hH]
    with ω hω
  simp [hω]

private lemma condExp_simpleFunc_sup_eq_of_condIndep
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {mF mG mH : MeasurableSpace Ω}
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ)
    (f : @SimpleFunc Ω mH E) :
    μ[f | mF ⊔ mG] =ᵐ[μ] μ[f | mG] := by
  refine @SimpleFunc.induction _ _ mH _ (fun g ↦ μ[g | mF ⊔ mG] =ᵐ[μ] μ[g | mG])
    (fun c s hs ↦ ?_) (fun g₁ g₂ _ h₁ h₂ ↦ ?_) f
  · change μ[s.indicator fun _ ↦ c | mF ⊔ mG] =ᵐ[μ] μ[s.indicator fun _ ↦ c | mG]
    exact condExp_indicator_const_sup_eq_of_condIndep hmF hmG hmH hCI hs c
  · obtain ⟨C₁, hC₁⟩ := @SimpleFunc.exists_forall_norm_le _ _ mH _ g₁
    obtain ⟨C₂, hC₂⟩ := @SimpleFunc.exists_forall_norm_le _ _ mH _ g₂
    have hg₁ : Integrable g₁ μ := Integrable.of_bound
      ((g₁.stronglyMeasurable.mono hmH).aestronglyMeasurable) C₁ (ae_of_all _ hC₁)
    have hg₂ : Integrable g₂ μ := Integrable.of_bound
      ((g₂.stronglyMeasurable.mono hmH).aestronglyMeasurable) C₂ (ae_of_all _ hC₂)
    exact (condExp_add hg₁ hg₂ (mF ⊔ mG)).trans
      ((h₁.add h₂).trans (condExp_add hg₁ hg₂ mG).symm)

private lemma condExp_ae_eq_condExp_of_tendsto_integral_norm
    {μ : @Measure Ω mΩ} {m₁ m₂ : MeasurableSpace Ω}
    {Xlim : Ω → E} {Xn : ℕ → Ω → E}
    (hXlim_int : Integrable Xlim μ) (hXn_int : ∀ n, Integrable (Xn n) μ)
    (h_eq : ∀ n, μ[Xn n | m₁] =ᵐ[μ] μ[Xn n | m₂])
    (hL1 : Tendsto (fun n ↦ ∫ ω, ‖Xlim ω - Xn n ω‖ ∂μ) atTop (𝓝 0)) :
    μ[Xlim | m₁] =ᵐ[μ] μ[Xlim | m₂] := by
  have h_bound (n : ℕ) :
      eLpNorm (μ[Xlim | m₁] - μ[Xlim | m₂]) 1 μ ≤ 2 * eLpNorm (Xlim - Xn n) 1 μ := by
    have hsplit : μ[Xlim | m₁] - μ[Xlim | m₂] =ᵐ[μ]
        (μ[Xlim | m₁] - μ[Xn n | m₁]) + (μ[Xn n | m₂] - μ[Xlim | m₂]) := by
      filter_upwards [h_eq n] with ω hω
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [hω, sub_add_sub_cancel]
    have htri : eLpNorm (μ[Xlim | m₁] - μ[Xlim | m₂]) 1 μ ≤
        eLpNorm (μ[Xlim | m₁] - μ[Xn n | m₁]) 1 μ +
          eLpNorm (μ[Xn n | m₂] - μ[Xlim | m₂]) 1 μ :=
      (eLpNorm_congr_ae hsplit).trans_le (eLpNorm_add_le le_rfl)
    have h1 : eLpNorm (μ[Xlim | m₁] - μ[Xn n | m₁]) 1 μ ≤ eLpNorm (Xlim - Xn n) 1 μ :=
      (eLpNorm_congr_ae (condExp_sub hXlim_int (hXn_int n) m₁).symm).trans_le
        (eLpNorm_condExp_le_eLpNorm _ le_rfl)
    have h2 : eLpNorm (μ[Xn n | m₂] - μ[Xlim | m₂]) 1 μ ≤ eLpNorm (Xlim - Xn n) 1 μ := by
      refine (eLpNorm_congr_ae (condExp_sub (hXn_int n) hXlim_int m₂).symm).trans_le ?_
      refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans_eq ?_
      have hneg : Xn n - Xlim = -(Xlim - Xn n) := by ext ω; simp [neg_sub]
      rw [hneg, eLpNorm_neg]
    exact htri.trans (by rw [two_mul]; exact add_le_add h1 h2)
  have h_eLp_tendsto : Tendsto (fun n ↦ eLpNorm (Xlim - Xn n) 1 μ) atTop (𝓝 0) := by
    have heq : (fun n ↦ eLpNorm (Xlim - Xn n) 1 μ) =
        fun n ↦ ENNReal.ofReal (∫ ω, ‖Xlim ω - Xn n ω‖ ∂μ) := by
      funext n
      have hsub := hXlim_int.sub (hXn_int n)
      rw [eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hsub]
      rfl
    rw [heq, ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL1
  have h2_tendsto :
      Tendsto (fun n ↦ (2 : ℝ≥0∞) * eLpNorm (Xlim - Xn n) 1 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul h_eLp_tendsto (Or.inr ENNReal.ofNat_ne_top)
  have h_zero : eLpNorm (μ[Xlim | m₁] - μ[Xlim | m₂]) 1 μ = 0 :=
    le_antisymm (ge_of_tendsto' h2_tendsto h_bound) bot_le
  filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp h_zero] with ω hω
  exact sub_eq_zero.mp hω

private lemma condExp_sup_eq_of_condIndep_bounded
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {mF mG mH : MeasurableSpace Ω}
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ)
    {f : Ω → E} (hf : StronglyMeasurable[mH] f) {c : ℝ} (hc : 0 ≤ c) (hf_le : ∀ ω, ‖f ω‖ ≤ c) :
    μ[f | mF ⊔ mG] =ᵐ[μ] μ[f | mG] := by
  let fs : ℕ → @SimpleFunc Ω mH E := hf.approxBounded c
  have hf_int : Integrable f μ :=
    Integrable.of_bound (hf.mono hmH).aestronglyMeasurable c (ae_of_all _ hf_le)
  have hfs_int (n : ℕ) : Integrable (fs n) μ :=
    Integrable.of_bound ((fs n).stronglyMeasurable.mono hmH).aestronglyMeasurable c
      (ae_of_all _ fun ω ↦ hf.norm_approxBounded_le hc n ω)
  have hL1 : Tendsto (fun n ↦ ∫ ω, ‖f ω - fs n ω‖ ∂μ) atTop (𝓝 0) := by
    have hpt : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ‖f ω - fs n ω‖) atTop (𝓝 0) :=
      ae_of_all _ fun ω ↦ by
        have ht : Tendsto (fun n ↦ f ω - fs n ω) atTop (𝓝 (f ω - f ω)) :=
          tendsto_const_nhds.sub (hf.tendsto_approxBounded_of_norm_le (hf_le ω))
        rw [sub_self] at ht
        simpa only [norm_zero] using ht.norm
    have hbound : ∀ n, ∀ᵐ ω ∂μ, ‖‖f ω - fs n ω‖‖ ≤ 2 * c := fun n ↦
      ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖f ω - fs n ω‖ ≤ ‖f ω‖ + ‖fs n ω‖ := norm_sub_le _ _
          _ ≤ c + c := add_le_add (hf_le ω) (hf.norm_approxBounded_le hc n ω)
          _ = 2 * c := by ring
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * c)
      (fun n ↦ ((hf_int.sub (hfs_int n)).aestronglyMeasurable).norm)
      (integrable_const _) hbound hpt
  exact condExp_ae_eq_condExp_of_tendsto_integral_norm hf_int hfs_int
    (fun n ↦ condExp_simpleFunc_sup_eq_of_condIndep hmF hmG hmH hCI (fs n)) hL1

/-- **$L^1$ conditional expectation projection under conditional independence**: if
`CondIndep mG mF mH hmG μ` holds on a standard Borel finite measure space, then for every
`μ`-integrable Banach-valued observable `f` that is `mH`-strongly measurable,
`μ[f | mF ⊔ mG] =ᵐ[μ] μ[f | mG]`. -/
theorem condExp_sup_eq_of_condIndep
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {mF mG mH : MeasurableSpace Ω}
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ)
    {f : Ω → E} (hf : StronglyMeasurable[mH] f) (hint : Integrable f μ) :
    μ[f | mF ⊔ mG] =ᵐ[μ] μ[f | mG] := by
  let S : ℕ → Set Ω := fun n ↦ {ω | ‖f ω‖ ≤ (n : ℝ)}
  let fn : ℕ → Ω → E := fun n ↦ (S n).indicator f
  have hS_meas (n : ℕ) : MeasurableSet[mH] (S n) :=
    (hf.norm.measurable) measurableSet_Iic
  have hfn_sm (n : ℕ) : StronglyMeasurable[mH] (fn n) := hf.indicator (hS_meas n)
  have hfn_le (n : ℕ) (ω : Ω) : ‖fn n ω‖ ≤ (n : ℝ) := by
    by_cases hω : ω ∈ S n
    · dsimp only [fn]; rw [Set.indicator_of_mem hω]; exact Set.mem_ofPred_eq.mp hω
    · simp [fn, Set.indicator_of_notMem hω]
  have hfn_int (n : ℕ) : Integrable (fn n) μ := hint.indicator (hmH _ (hS_meas n))
  have hL1 : Tendsto (fun n ↦ ∫ ω, ‖f ω - fn n ω‖ ∂μ) atTop (𝓝 0) := by
    have hpt : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ‖f ω - fn n ω‖) atTop (𝓝 0) :=
      ae_of_all _ fun ω ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖f ω‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hmem : ω ∈ S n := hN.trans (Nat.cast_le.mpr hn)
        simp [fn, Set.indicator_of_mem hmem]
    have hbound : ∀ n, ∀ᵐ ω ∂μ, ‖‖f ω - fn n ω‖‖ ≤ ‖f ω‖ := fun n ↦
      ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        by_cases hω : ω ∈ S n <;> simp [fn, hω]
    simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖)
      (fun n ↦ ((hint.sub (hfn_int n)).aestronglyMeasurable).norm)
      hint.norm hbound hpt
  exact condExp_ae_eq_condExp_of_tendsto_integral_norm hint hfn_int
    (fun n ↦ condExp_sup_eq_of_condIndep_bounded hmF hmG hmH hCI (hfn_sm n)
      (Nat.cast_nonneg n) (hfn_le n)) hL1

/-- Extension of `condExp_sup_eq_of_condIndep` to observables `μ`-a.e. equal to an
`mH`-strongly measurable function. -/
theorem condExp_sup_eq_of_condIndep_ae
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {mF mG mH : MeasurableSpace Ω}
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ)
    {f : Ω → E} (hf : ∃ g, StronglyMeasurable[mH] g ∧ f =ᵐ[μ] g) (hint : Integrable f μ) :
    μ[f | mF ⊔ mG] =ᵐ[μ] μ[f | mG] := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hg_int : Integrable g μ := hint.congr hfg
  exact (condExp_congr_ae hfg).trans
    ((condExp_sup_eq_of_condIndep hmF hmG hmH hCI hg hg_int).trans
      (condExp_congr_ae hfg.symm))

/-- Symmetric `mG ⊔ mF` projection form of `condExp_sup_eq_of_condIndep`. -/
theorem condExp_sup_right_eq_of_condIndep
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {mF mG mH : MeasurableSpace Ω}
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ)
    {f : Ω → E} (hf : StronglyMeasurable[mH] f) (hint : Integrable f μ) :
    μ[f | mG ⊔ mF] =ᵐ[μ] μ[f | mG] := by
  rw [sup_comm]
  exact condExp_sup_eq_of_condIndep hmF hmG hmH hCI hf hint

/-- Dot-notation projection from `CondIndep mG mF mH hmG μ` for `mH`-measurable observables. -/
theorem CondIndep.condExp_sup_eq_right
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {mF mG mH : MeasurableSpace Ω}
    {hmF : mF ≤ mΩ} {hmG : mG ≤ mΩ} {hmH : mH ≤ mΩ}
    (hCI : CondIndep mG mF mH hmG μ)
    {f : Ω → E} (hf : StronglyMeasurable[mH] f) (hint : Integrable f μ) :
    μ[f | mF ⊔ mG] =ᵐ[μ] μ[f | mG] :=
  condExp_sup_eq_of_condIndep hmF hmG hmH hCI hf hint

/-- Dot-notation projection from `CondIndep mG mF mH hmG μ` for `mF`-measurable observables. -/
theorem CondIndep.condExp_sup_eq_left
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {mF mG mH : MeasurableSpace Ω}
    {hmF : mF ≤ mΩ} {hmG : mG ≤ mΩ} {hmH : mH ≤ mΩ}
    (hCI : CondIndep mG mF mH hmG μ)
    {f : Ω → E} (hf : StronglyMeasurable[mF] f) (hint : Integrable f μ) :
    μ[f | mH ⊔ mG] =ᵐ[μ] μ[f | mG] :=
  condExp_sup_eq_of_condIndep hmH hmG hmF hCI.symm hf hint

end ConditionalProjectionCore

section CondIndepFunProjection

variable {Ω α β γ E : Type*} {mΩ : MeasurableSpace Ω}
  [mα : MeasurableSpace α] [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Projection for `CondIndepFun`**: if `Z ⟂ᵢ[W, hW; μ] X` on a standard Borel finite measure
space, then for any measurable `f : β → E` with `Integrable (f ∘ Z) μ`,
`μ[f ∘ Z | comap (W, X)] =ᵐ[μ] μ[f ∘ Z | comap W]`. -/
theorem CondIndepFun.condExp_comp_prodMk_eq
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {X : Ω → α} {Z : Ω → β} {W : Ω → γ}
    (hX : Measurable X) (hZ : Measurable Z) (hW : Measurable W)
    (hCI : Z ⟂ᵢ[W, hW; μ] X) {f : β → E} (hf : StronglyMeasurable f)
    (hint : Integrable (f ∘ Z) μ) :
    μ[f ∘ Z | MeasurableSpace.comap (fun ω ↦ (W ω, X ω)) inferInstance] =ᵐ[μ]
      μ[f ∘ Z | MeasurableSpace.comap W inferInstance] := by
  have hcomap : (mγ.prod mα).comap (fun ω ↦ (W ω, X ω)) = mα.comap X ⊔ mγ.comap W := by
    rw [MeasurableSpace.comap_prodMk, sup_comm]
  change μ[f ∘ Z | (mγ.prod mα).comap (fun ω ↦ (W ω, X ω))] =ᵐ[μ] μ[f ∘ Z | mγ.comap W]
  rw [hcomap]
  exact condExp_sup_eq_of_condIndep hX.comap_le hW.comap_le hZ.comap_le hCI.symm
    (hf.comp_measurable (comap_measurable Z)) hint

/-- Reordered `(X, W)` variant of `CondIndepFun.condExp_comp_prodMk_eq`. -/
theorem CondIndepFun.condExp_comp_prodMk_eq'
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {X : Ω → α} {Z : Ω → β} {W : Ω → γ}
    (hX : Measurable X) (hZ : Measurable Z) (hW : Measurable W)
    (hCI : Z ⟂ᵢ[W, hW; μ] X) {f : β → E} (hf : StronglyMeasurable f)
    (hint : Integrable (f ∘ Z) μ) :
    μ[f ∘ Z | MeasurableSpace.comap (fun ω ↦ (X ω, W ω)) inferInstance] =ᵐ[μ]
      μ[f ∘ Z | MeasurableSpace.comap W inferInstance] := by
  have hcomap : (mα.prod mγ).comap (fun ω ↦ (X ω, W ω)) = mα.comap X ⊔ mγ.comap W :=
    MeasurableSpace.comap_prodMk X W
  change μ[f ∘ Z | (mα.prod mγ).comap (fun ω ↦ (X ω, W ω))] =ᵐ[μ] μ[f ∘ Z | mγ.comap W]
  rw [hcomap]
  exact condExp_sup_eq_of_condIndep hX.comap_le hW.comap_le hZ.comap_le hCI.symm
    (hf.comp_measurable (comap_measurable Z)) hint

/-- Identity specialization of `CondIndepFun.condExp_comp_prodMk_eq` when the target variable `Z`
itself takes values in a separable Banach space `E` (such as `ℝ`). -/
theorem CondIndepFun.condExp_id_prodMk_eq
    [StandardBorelSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {X : Ω → α} {Z : Ω → E} {W : Ω → γ}
    (hX : Measurable X) (hZ : Measurable Z) (hW : Measurable W)
    (hCI : Z ⟂ᵢ[W, hW; μ] X) (hint : Integrable Z μ) :
    μ[Z | MeasurableSpace.comap (fun ω ↦ (W ω, X ω)) inferInstance] =ᵐ[μ]
      μ[Z | MeasurableSpace.comap W inferInstance] :=
  hCI.condExp_comp_prodMk_eq hX hZ hW stronglyMeasurable_id hint

/-- **Conditional expectation factorization under `CondIndepFun`**: if `Z ⟂ᵢ[W, hW; μ] X` and
`g : β → ℝ`, `h : α → ℝ` are measurable with `g ∘ Z`, `h ∘ X`, and `(g ∘ Z) * (h ∘ X)` integrable,
then `μ[fun ω ↦ g (Z ω) * h (X ω) | comap W] =ᵐ[μ] μ[g ∘ Z | comap W] * μ[h ∘ X | comap W]`. -/
theorem CondIndepFun.condExp_mul_eq_mul_of_condIndepFun
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {X : Ω → α} {Z : Ω → β} {W : Ω → γ}
    (hX : Measurable X) (hZ : Measurable Z) (hW : Measurable W)
    (hCI : Z ⟂ᵢ[W, hW; μ] X) {g : β → ℝ} {h : α → ℝ}
    (hg : Measurable g) (hh : Measurable h)
    (hg_int : Integrable (g ∘ Z) μ)
    (hh_int : Integrable (h ∘ X) μ)
    (hprod_int : Integrable (fun ω ↦ g (Z ω) * h (X ω)) μ)
    (hce_int : Integrable (fun ω ↦ μ[g ∘ Z | MeasurableSpace.comap W inferInstance] ω * h (X ω))
      μ) :
    μ[fun ω ↦ g (Z ω) * h (X ω) | MeasurableSpace.comap W inferInstance] =ᵐ[μ]
      fun ω ↦ μ[g ∘ Z | MeasurableSpace.comap W inferInstance] ω *
        μ[h ∘ X | MeasurableSpace.comap W inferInstance] ω := by
  let mW : MeasurableSpace Ω := mγ.comap W
  let mX : MeasurableSpace Ω := mα.comap X
  have hmWX : mW ⊔ mX ≤ mΩ := sup_le hW.comap_le hX.comap_le
  have hh_sm : StronglyMeasurable[mW ⊔ mX] (h ∘ X) :=
    (hh.stronglyMeasurable.comp_measurable (comap_measurable X)).mono le_sup_right
  have h_tower : μ[fun ω ↦ g (Z ω) * h (X ω) | mW] =ᵐ[μ]
      μ[μ[fun ω ↦ g (Z ω) * h (X ω) | mW ⊔ mX] | mW] :=
    (condExp_condExp_of_le le_sup_left hmWX).symm
  have h_pull1 : μ[fun ω ↦ g (Z ω) * h (X ω) | mW ⊔ mX] =ᵐ[μ]
      fun ω ↦ h (X ω) * μ[g ∘ Z | mW ⊔ mX] ω := by
    have heq : (fun ω ↦ g (Z ω) * h (X ω)) = (h ∘ X) * (g ∘ Z) := by
      ext ω; exact mul_comm _ _
    have hmul_int : Integrable ((h ∘ X) * (g ∘ Z)) μ := by
      rw [← heq]; exact hprod_int
    rw [heq]
    exact condExp_mul_of_stronglyMeasurable_left hh_sm hmul_int hg_int
  have h_proj : μ[g ∘ Z | mW ⊔ mX] =ᵐ[μ] μ[g ∘ Z | mW] := by
    rw [sup_comm]
    exact condExp_sup_eq_of_condIndep hX.comap_le hW.comap_le hZ.comap_le hCI.symm
      (hg.stronglyMeasurable.comp_measurable (comap_measurable Z)) hg_int
  have h_step2 : μ[μ[fun ω ↦ g (Z ω) * h (X ω) | mW ⊔ mX] | mW] =ᵐ[μ]
      μ[fun ω ↦ μ[g ∘ Z | mW] ω * h (X ω) | mW] := by
    refine condExp_congr_ae ?_
    filter_upwards [h_pull1, h_proj] with ω hω1 hω2
    rw [hω1, hω2, mul_comm]
  have hce_sm : StronglyMeasurable[mW] (μ[g ∘ Z | mW]) := stronglyMeasurable_condExp
  have h_pull2 : μ[fun ω ↦ μ[g ∘ Z | mW] ω * h (X ω) | mW] =ᵐ[μ]
      fun ω ↦ μ[g ∘ Z | mW] ω * μ[h ∘ X | mW] ω :=
    condExp_mul_of_stronglyMeasurable_left hce_sm hce_int hh_int
  exact h_tower.trans (h_step2.trans h_pull2)

end CondIndepFunProjection

/-! ### Non-vacuity and sharpness witnesses -/

section ConditionalProjectionWitnesses

private noncomputable def uniformCoinPairMeasure : Measure (Bool × Bool) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
    Measure.dirac (false, true) + Measure.dirac (false, false))

private lemma uniformCoinPairMeasure_apply (A : Set (Bool × Bool)) :
    uniformCoinPairMeasure A = (1 / 4 : ℝ≥0∞) * ∑ x : Bool × Bool, A.indicator 1 x := by
  simp only [uniformCoinPairMeasure, smul_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul, Fintype.sum_prod_type,
    Fintype.sum_bool, add_assoc]

private instance instIsProbabilityMeasureUniformCoinPair :
    IsProbabilityMeasure uniformCoinPairMeasure where
  measure_univ := by
    rw [uniformCoinPairMeasure_apply]
    simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, mul_one]
    norm_num [ENNReal.inv_mul_cancel]

private theorem uniformCoinPair_condIndep :
    CondIndep (⊥ : MeasurableSpace (Bool × Bool))
      (MeasurableSpace.comap Prod.fst inferInstance)
      (MeasurableSpace.comap Prod.snd inferInstance) bot_le uniformCoinPairMeasure := by
  classical
  refine (condIndep_iff ⊥ (MeasurableSpace.comap Prod.fst inferInstance)
    (MeasurableSpace.comap Prod.snd inferInstance) bot_le measurable_fst.comap_le
    measurable_snd.comap_le uniformCoinPairMeasure).mpr fun F H hF hH ↦ ?_
  rcases hF with ⟨sF, _, rfl⟩
  rcases hH with ⟨sH, _, rfl⟩
  have hreal (A : Set (Bool × Bool)) :
      uniformCoinPairMeasure⟦A | ⊥⟧ =ᵐ[uniformCoinPairMeasure]
        fun _ ↦ uniformCoinPairMeasure.real A := by
    have hbot := condExp_bot' (μ := uniformCoinPairMeasure) (A.indicator fun _ ↦ (1 : ℝ))
    refine EventuallyEq.of_eq (hbot.trans (funext fun _ ↦ ?_))
    rw [probReal_univ, inv_one, one_smul, integral_indicator MeasurableSet.of_discrete]
    simp
  have heval (A : Set (Bool × Bool)) : uniformCoinPairMeasure.real A =
      (1 / 4 : ℝ) * ∑ x : Bool × Bool, if x ∈ A then (1 : ℝ) else 0 := by
    rw [Measure.real, uniformCoinPairMeasure_apply, ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun x _ ↦ by
        simp only [Set.indicator_apply, Pi.one_apply]
        split_ifs <;> simp)]
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Set.indicator_apply,
      Pi.one_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero]
  have h_real_eq : uniformCoinPairMeasure.real (Prod.fst ⁻¹' sF ∩ Prod.snd ⁻¹' sH) =
      uniformCoinPairMeasure.real (Prod.fst ⁻¹' sF) *
        uniformCoinPairMeasure.real (Prod.snd ⁻¹' sH) := by
    rw [heval, heval, heval]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Set.mem_inter_iff, Set.mem_preimage]
    by_cases h1 : true ∈ sF <;> by_cases h2 : false ∈ sF <;>
      by_cases h3 : true ∈ sH <;> by_cases h4 : false ∈ sH <;>
      simp [h1, h2, h3, h4] <;> ring
  filter_upwards [hreal (Prod.fst ⁻¹' sF ∩ Prod.snd ⁻¹' sH), hreal (Prod.fst ⁻¹' sF),
    hreal (Prod.snd ⁻¹' sH)] with ω h12 h1 h2
  simp only [Pi.mul_apply]
  rw [h12, h1, h2, h_real_eq]

/-- **Non-vacuity witness for `condExp_sup_eq_of_condIndep`**: on the uniform coin-pair space
`Bool × Bool`, the two projections `Prod.fst` and `Prod.snd` are conditionally independent given
`⊥`, and conditioning `f(b₁, b₂) = if b₂ then 1 else -1` on `comap Prod.fst ⊔ ⊥` agrees almost
everywhere with conditioning on `⊥`. -/
theorem condExp_sup_eq_of_condIndep_coinPairWitness :
    let μ : Measure (Bool × Bool) :=
      (1 / 4 : ℝ≥0∞) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
        Measure.dirac (false, true) + Measure.dirac (false, false))
    let mF : MeasurableSpace (Bool × Bool) := MeasurableSpace.comap Prod.fst inferInstance
    let f : Bool × Bool → ℝ := fun p ↦ if p.2 then 1 else -1
    μ[f | mF ⊔ ⊥] =ᵐ[μ] μ[f | ⊥] := by
  intro μ mF f
  change uniformCoinPairMeasure[f | mF ⊔ ⊥] =ᵐ[uniformCoinPairMeasure]
    uniformCoinPairMeasure[f | ⊥]
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hfg : f = g ∘ Prod.snd := rfl
  have hf_sm : StronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance] f := by
    rw [hfg]
    exact (Measurable.of_discrete : Measurable g).stronglyMeasurable.comp_measurable
      (comap_measurable Prod.snd)
  exact condExp_sup_eq_of_condIndep measurable_fst.comap_le bot_le measurable_snd.comap_le
    uniformCoinPair_condIndep hf_sm (.of_finite)

/-- **Sharpness witness when conditional independence fails**: on the uniform coin-pair space
`Bool × Bool`, taking `mF = mH = comap Prod.fst` and `f(b₁, b₂) = if b₁ then 1 else -1` breaks
conditional independence given `⊥` and makes `μ[f | mF ⊔ ⊥]` differ from `μ[f | ⊥]` everywhere. -/
theorem exists_condExp_sup_ne_of_not_condIndep :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (mF mG mH : MeasurableSpace (Bool × Bool)) (f : Bool × Bool → ℝ),
      mF ≤ Prod.instMeasurableSpace ∧
      mG ≤ Prod.instMeasurableSpace ∧
      mH ≤ Prod.instMeasurableSpace ∧
      StronglyMeasurable[mH] f ∧ Integrable f μ ∧
      ¬ (μ[f | mF ⊔ mG] =ᵐ[μ] μ[f | mG]) := by
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  let f : Bool × Bool → ℝ := fun p ↦ if p.1 then 1 else -1
  have hfg : f = g ∘ Prod.fst := rfl
  have hf_sm : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] f := by
    rw [hfg]
    exact (Measurable.of_discrete : Measurable g).stronglyMeasurable.comp_measurable
      (comap_measurable Prod.fst)
  refine ⟨uniformCoinPairMeasure, inferInstance,
    MeasurableSpace.comap Prod.fst inferInstance, ⊥,
    MeasurableSpace.comap Prod.fst inferInstance, f,
    measurable_fst.comap_le, bot_le, measurable_fst.comap_le, hf_sm, .of_finite, ?_⟩
  intro hae
  have h1 : uniformCoinPairMeasure[f | MeasurableSpace.comap Prod.fst inferInstance ⊔ ⊥] = f :=
    condExp_of_stronglyMeasurable (sup_le measurable_fst.comap_le bot_le)
      (hf_sm.mono le_sup_left) (.of_finite)
  have h0 : uniformCoinPairMeasure[f | ⊥] = fun _ ↦ ∫ x, f x ∂uniformCoinPairMeasure := by
    rw [condExp_bot' f, probReal_univ, inv_one, one_smul]
  have hint_f : ∫ x, f x ∂uniformCoinPairMeasure = 0 := by
    rw [integral_fintype (.of_finite)]
    have hsm (x : Bool × Bool) : (uniformCoinPairMeasure.real {x}) = 1 / 4 := by
      rw [Measure.real, uniformCoinPairMeasure_apply, ENNReal.toReal_mul]
      simp [ENNReal.toReal_inv, ENNReal.toReal_ofNat, Set.indicator_apply]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, hsm]
    norm_num [f]
  have hpos : 0 < uniformCoinPairMeasure {(true, true)} := by
    rw [uniformCoinPairMeasure_apply]
    simp [Set.indicator_apply]
  have hex : ∃ p ∈ ({(true, true)} : Set (Bool × Bool)),
      uniformCoinPairMeasure[f | MeasurableSpace.comap Prod.fst inferInstance ⊔ ⊥] p =
        uniformCoinPairMeasure[f | ⊥] p := by
    by_contra! hnot
    have hnull : uniformCoinPairMeasure {(true, true)} = 0 :=
      measure_mono_null (fun p hp ↦ hnot p hp) (ae_iff.mp hae)
    exact hpos.ne' hnull
  obtain ⟨p, hp, hpeq⟩ := hex
  rw [Set.mem_singleton_iff] at hp
  rw [h1, h0, hint_f, hp] at hpeq
  simp [f] at hpeq

end ConditionalProjectionWitnesses

end ProbabilityTheory
end
