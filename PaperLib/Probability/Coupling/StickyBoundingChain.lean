module

public import PaperLib.Probability.Coupling.StickyCouplingKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Sticky Bounding Chain for Discrete-Time Gaussian Couplings

This module constructs the one-dimensional sticky bounding chain kernel dominating the separation
norm of `ProbabilityTheory.stickyCouplingKernel` for a general measurable drift-bound function
`a : ℝ → ℝ` and noise scale `σ : ℝ`, and proves the multi-step stochastic domination (bounding-chain
reduction) theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **One-dimensional sticky norm step** (`PaperLib.Probability.stickyNormStep`): deterministic
   update `a w` when `σ = 0`, and sticky reflection-or-coalescence update for `σ ≠ 0`, together
   with joint and noise-variable measurability, nonnegativity, antitone acceptance probability,
   and monotonicity on `[0, ∞)`.
2. **Sticky bounding-chain Markov kernel and survival**
   (`PaperLib.Probability.stickyBoundingChainKernel`,
   `PaperLib.Probability.stickyChainSurvival`): Markov kernel pushing `stdGaussian ℝ` and the
   uniform law on `[0, 1]` through `stickyNormStep` with nonnegatively clamped state `max 0 w`,
   deterministic `σ = 0` specialization, almost-sure nonnegativity, absorbing-zero criterion when
   `a 0 = 0`, one-step and multi-step stochastic monotonicity on upper tail events `(r, ∞)`,
   Gaussian tail domination for `r > 0`, and the Chapman–Kolmogorov recurrence for `n`-step
   survival on `(0, ∞)`.
3. **Sticky bounding-chain reduction**
   (`PaperLib.Probability.stickyCouplingKernel_norm_le_stickyBoundingChainKernel`,
   `PaperLib.Probability.stickyCouplingKernel_pow_norm_le_stickyBoundingChainKernel_pow`,
   `PaperLib.Probability.stickyCouplingKernel_pow_survival_le_stickyChainSurvival`): genuine
   one-step and `n`-step stochastic domination of the Euclidean separation `‖X_n - Y_n‖` under
   `ProbabilityTheory.stickyCouplingKernel` by `stickyBoundingChainKernel` whenever `σ ≠ 0` and
   `‖driftY y - driftX x‖ ≤ a ‖x - y‖`.

## References

* A. Eberle and R. Zimmer, *Sticky couplings of multidimensional diffusions with different drifts*,
  Ann. Inst. Henri Poincaré Probab. Stat. 55 (2019), no. 4, 2370–2394
  (DOI: `10.1214/18-aihp951`).
* N. M. Bou-Rabee, A. Eberle, and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*,
  Ann. Appl. Probab. 30 (2020), no. 3, 1209–1250 (DOI: `10.1214/19-aap1528`).
* H. Þórisson, *Coupling, Stationarity, and Regeneration*, Springer, 2000
  (DOI: `10.1007/978-1-4612-1236-2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Probability

private lemma measurable_map_of_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure β) [SFinite μ] (f : α → β → γ)
    (hf : Measurable (fun p : α × β ↦ f p.1 p.2)) : Measurable (fun a ↦ μ.map (f a)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hpair : Measurable (fun p : α × β ↦ s.indicator (1 : γ → ℝ≥0∞) (f p.1 p.2)) :=
    (measurable_const.indicator hs).comp hf
  have hmap : (fun a ↦ (μ.map (f a)) s) =
      fun a ↦ ∫⁻ b, s.indicator (1 : γ → ℝ≥0∞) (f a b) ∂μ := by
    ext a
    have hfa : Measurable (f a) := hf.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hfa hs, ← lintegral_indicator_one (hfa hs)]; rfl
  rw [hmap]
  exact hpair.lintegral_prod_right'

private lemma isProbabilityMeasure_unitInterval :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private lemma unitInterval_snd_ae {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    ∀ᵐ gu : α × ℝ ∂(μ.prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))),
      gu.2 ∈ Icc (0 : ℝ) 1 :=
  (Measure.quasiMeasurePreserving_snd (μ := μ)
    (ν := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).ae (ae_restrict_mem measurableSet_Icc)

private lemma lintegral_mono_of_Ioi_le {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : ∀ᵐ x ∂μ₁, 0 ≤ x) (hμ₂ : ∀ᵐ x ∂μ₂, 0 ≤ x)
    (hIoi : ∀ r : ℝ, μ₁ (Ioi r) ≤ μ₂ (Ioi r))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hf_le : ∀ x, f x ≤ 1)
    (hf_mono : MonotoneOn f (Ici 0)) :
    ∫⁻ x, f x ∂μ₁ ≤ ∫⁻ x, f x ∂μ₂ := by
  let g : ℝ → ℝ := fun x ↦ (f x).toReal
  have hg_meas : Measurable g := hf.ennreal_toReal
  have hg_eq : ∀ x, ENNReal.ofReal (g x) = f x := fun x ↦
    ENNReal.ofReal_toReal ((hf_le x).trans_lt ENNReal.one_lt_top).ne
  have hg_mono : MonotoneOn g (Ici 0) := fun x hx y hy hxy ↦
    ENNReal.toReal_mono ((hf_le y).trans_lt ENNReal.one_lt_top).ne (hf_mono hx hy hxy)
  simp_rw [← hg_eq]
  rw [lintegral_eq_lintegral_meas_lt μ₁ (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      hg_meas.aemeasurable,
    lintegral_eq_lintegral_meas_lt μ₂ (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      hg_meas.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  have hmeas_inter : ∀ {μ : Measure ℝ}, (∀ᵐ x ∂μ, 0 ≤ x) →
      μ {x | t < g x} = μ ({x | t < g x} ∩ Ici 0) := fun {μ} hμ ↦ by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc μ {x | t < g x}
        ≤ μ ({x | t < g x} ∩ Ici 0) + μ (Ici (0 : ℝ))ᶜ := by
          refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
          by_cases hx0 : x ∈ Ici (0 : ℝ)
          · exact Or.inl ⟨hx, hx0⟩
          · exact Or.inr hx0
      _ = μ ({x | t < g x} ∩ Ici 0) := by
          have hnull : μ (Ici (0 : ℝ))ᶜ = 0 := ae_iff.mp hμ
          rw [hnull, add_zero]
  rw [hmeas_inter hμ₁, hmeas_inter hμ₂]
  set S : Set ℝ := {x | t < g x} ∩ Ici 0
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.2⟩
    set c : ℝ := sInf S
    have hc_le : ∀ x ∈ S, c ≤ x := fun x hx ↦ csInf_le hbdd hx
    have hIoi_sub : Ioi c ⊆ S := by
      intro y hy
      rcases exists_lt_of_csInf_lt hS hy with ⟨x, hxS, hxy⟩
      have hy0 : 0 ≤ y := hxS.2.trans hxy.le
      exact ⟨hxS.1.trans_le (hg_mono hxS.2 hy0 hxy.le), hy0⟩
    by_cases hcS : c ∈ S
    · have hS_eq : S = Ici c :=
        Subset.antisymm hc_le fun y hy ↦ (eq_or_lt_of_le hy).elim (fun h ↦ h ▸ hcS)
          fun h ↦ hIoi_sub h
      rw [hS_eq]
      let U : ℕ → Set ℝ := fun k ↦ Ioi (c - 1 / ((k : ℝ) + 1))
      have hU_eq : Ici c = ⋂ k : ℕ, U k := by
        ext y
        simp only [mem_Ici, mem_iInter, mem_Ioi, U]
        constructor
        · intro hy k
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        · intro hy
          by_contra hlt
          push Not at hlt
          rcases exists_nat_one_div_lt (sub_pos.mpr hlt) with ⟨k, hk⟩
          have hk' := hy k
          linarith
      have hU_anti : Antitone U := fun m n hmn y hy ↦ by
        simp only [U, mem_Ioi] at hy ⊢
        have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        linarith
      rw [hU_eq,
        hU_anti.measure_iInter (fun _ ↦ measurableSet_Ioi.nullMeasurableSet)
          ⟨0, measure_ne_top μ₁ _⟩,
        hU_anti.measure_iInter (fun _ ↦ measurableSet_Ioi.nullMeasurableSet)
          ⟨0, measure_ne_top μ₂ _⟩]
      exact iInf_mono fun k ↦ hIoi _
    · have hS_eq : S = Ioi c :=
        Subset.antisymm (fun y hy ↦ lt_of_le_of_ne (hc_le y hy) fun h ↦ hcS (h ▸ hy)) hIoi_sub
      rw [hS_eq]
      exact hIoi c

/-! ### 1. One-Dimensional Sticky Norm Update and Monotonicity -/

section StickyNormStep

/-- One-step update map of the one-dimensional sticky bounding chain for a drift-bound function
`a : ℝ → ℝ` and noise scale `σ : ℝ`. When `σ = 0`, the step is deterministic (`a w`); when
`σ ≠ 0`, it coalesces to `0` if `u ≤ p` and reflects to `a w - 2 * |σ| * g` otherwise. Using
`u ≤ p` rather than `u < p` differs only on the Lebesgue-null boundary `u = p` while preserving
nonnegativity and monotonicity for all `u ≤ 1` including `u = 1`. -/
def stickyNormStep (a : ℝ → ℝ) (σ w g u : ℝ) : ℝ :=
  if σ = 0 then a w
  else
    let p := min 1 (gaussianPDFReal 0 1 (|σ|⁻¹ * a w - g) / gaussianPDFReal 0 1 g)
    if u ≤ p then 0 else a w - 2 * |σ| * g

/-- Pointwise evaluation of `PaperLib.Probability.stickyNormStep`. -/
@[simp, grind =]
theorem stickyNormStep_apply (a : ℝ → ℝ) (σ w g u : ℝ) :
    stickyNormStep a σ w g u =
      if σ = 0 then a w
      else
        let p := min 1 (gaussianPDFReal 0 1 (|σ|⁻¹ * a w - g) / gaussianPDFReal 0 1 g)
        if u ≤ p then 0 else a w - 2 * |σ| * g := by
  rw [stickyNormStep]

/-- Joint measurability of `stickyNormStep` when `a` is measurable. -/
theorem measurable_stickyNormStep (a : ℝ → ℝ) (ha : Measurable a) (σ : ℝ) :
    Measurable (fun q : ℝ × (ℝ × ℝ) ↦ stickyNormStep a σ q.1 q.2.1 q.2.2) := by
  simp_rw [stickyNormStep_apply]
  by_cases hσ : σ = 0
  · simp only [hσ, ↓reduceIte]; exact ha.comp measurable_fst
  · simp only [hσ, ↓reduceIte]
    have ha' : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ a q.1) := ha.comp measurable_fst
    have hp : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
        min 1 (gaussianPDFReal 0 1 (|σ|⁻¹ * a q.1 - q.2.1) / gaussianPDFReal 0 1 q.2.1)) :=
      measurable_const.min (((measurable_gaussianPDFReal 0 1).comp
        ((ha'.const_mul |σ|⁻¹).sub (measurable_fst.comp measurable_snd))).div
        ((measurable_gaussianPDFReal 0 1).comp (measurable_fst.comp measurable_snd)))
    exact Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd) hp) measurable_const
      (ha'.sub ((measurable_fst.comp measurable_snd).const_mul (2 * |σ|)))

/-- Noise-variable measurability of `stickyNormStep` for any fixed state `w : ℝ`. -/
theorem measurable_stickyNormStep_noise (a : ℝ → ℝ) (σ w : ℝ) :
    Measurable (fun gu : ℝ × ℝ ↦ stickyNormStep a σ w gu.1 gu.2) := by
  simp_rw [stickyNormStep_apply]
  by_cases hσ : σ = 0
  · simp only [hσ, ↓reduceIte]; exact measurable_const
  · simp only [hσ, ↓reduceIte]
    have hp : Measurable (fun gu : ℝ × ℝ ↦
        min 1 (gaussianPDFReal 0 1 (|σ|⁻¹ * a w - gu.1) / gaussianPDFReal 0 1 gu.1)) :=
      measurable_const.min (((measurable_gaussianPDFReal 0 1).comp
        (measurable_const.sub measurable_fst)).div
        ((measurable_gaussianPDFReal 0 1).comp measurable_fst))
    exact Measurable.ite (measurableSet_le measurable_snd hp) measurable_const
      (measurable_const.sub (measurable_fst.const_mul (2 * |σ|)))

/-- Nonnegativity of `stickyNormStep` whenever `0 ≤ a w` and `u ≤ 1`. -/
theorem stickyNormStep_nonneg {a : ℝ → ℝ} {σ w g u : ℝ} (ha : 0 ≤ a w) (hu : u ≤ 1) :
    0 ≤ stickyNormStep a σ w g u := by
  rw [stickyNormStep_apply]
  by_cases hσ : σ = 0
  · simp only [hσ, ↓reduceIte, ha]
  · simp only [hσ, ↓reduceIte]
    split_ifs with hup
    · exact le_rfl
    · have hdiv : gaussianPDFReal 0 1 (|σ|⁻¹ * a w - g) / gaussianPDFReal 0 1 g < 1 := by
        simpa [min_lt_iff] using (lt_of_not_ge hup).trans_le hu
      have hpg := (div_lt_one (gaussianPDFReal_pos 0 1 g one_ne_zero)).mp hdiv
      rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one] at hpg
      have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      have hexp := Real.exp_lt_exp.mp ((mul_lt_mul_iff_right₀ hc).mp hpg)
      have hsq : g ^ 2 < (|σ|⁻¹ * a w - g) ^ 2 := by linarith
      have hfact : 0 < (|σ|⁻¹ * a w) * (|σ|⁻¹ * a w - 2 * g) := by nlinarith
      have hpos_a : 0 < |σ|⁻¹ * a w :=
        (mul_nonneg (inv_nonneg.mpr (abs_nonneg σ)) ha).lt_of_ne'
          fun h ↦ by rw [h, zero_mul] at hfact; exact lt_irrefl _ hfact
      have hmul := mul_pos (abs_pos.mpr hσ) (pos_of_mul_pos_right hfact hpos_a.le)
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hσ), one_mul] at hmul
      linarith

/-- For any nonzero noise scale `σ ≠ 0` and `g : ℝ`, the 1D sticky acceptance probability
`b ↦ min 1 (φ₁(|σ|⁻¹ * b - g) / φ₁(g))` is antitone on `[0, ∞)`. -/
theorem antitoneOn_acceptProb_oneD {σ : ℝ} (hσ : σ ≠ 0) (g : ℝ) :
    AntitoneOn
      (fun b : ℝ ↦ min 1 (gaussianPDFReal 0 1 (|σ|⁻¹ * b - g) / gaussianPDFReal 0 1 g))
      (Ici 0) := by
  intro b₁ hb₁ b₂ hb₂ hb
  dsimp only
  have hinv : 0 < |σ|⁻¹ := inv_pos.mpr (abs_pos.mpr hσ)
  have hx1 : 0 ≤ |σ|⁻¹ * b₁ := mul_nonneg hinv.le hb₁
  have hx12 : |σ|⁻¹ * b₁ ≤ |σ|⁻¹ * b₂ := mul_le_mul_of_nonneg_left hb hinv.le
  by_cases h2g : |σ|⁻¹ * b₁ ≤ 2 * g
  · have hsq : (|σ|⁻¹ * b₁ - g) ^ 2 ≤ g ^ 2 := by nlinarith
    have hge1 : 1 ≤ gaussianPDFReal 0 1 (|σ|⁻¹ * b₁ - g) / gaussianPDFReal 0 1 g := by
      rw [one_le_div (gaussianPDFReal_pos 0 1 g one_ne_zero),
        gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    rw [min_eq_left hge1]; exact min_le_left _ _
  · have h2g' : 2 * g < |σ|⁻¹ * b₁ := lt_of_not_ge h2g
    have hsq : (|σ|⁻¹ * b₁ - g) ^ 2 ≤ (|σ|⁻¹ * b₂ - g) ^ 2 := by nlinarith
    have hle :
        gaussianPDFReal 0 1 (|σ|⁻¹ * b₂ - g) ≤ gaussianPDFReal 0 1 (|σ|⁻¹ * b₁ - g) := by
      rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    exact min_le_min le_rfl (div_le_div_of_nonneg_right hle
      (gaussianPDFReal_pos 0 1 g one_ne_zero).le)

/-- Monotonicity of `stickyNormStep` in `w ∈ [0, ∞)` for every `g : ℝ` and every `u ≤ 1`. -/
theorem monotoneOn_stickyNormStep {a : ℝ → ℝ} (σ g u : ℝ)
    (ha_mono : MonotoneOn a (Ici 0)) (ha_nn : ∀ w ≥ 0, 0 ≤ a w) (hu : u ≤ 1) :
    MonotoneOn (fun w ↦ stickyNormStep a σ w g u) (Ici 0) := by
  intro w₁ hw₁ w₂ hw₂ hw12
  dsimp only
  by_cases hσ : σ = 0
  · simp only [stickyNormStep_apply, hσ, ↓reduceIte]
    exact ha_mono hw₁ hw₂ hw12
  · have hp21 := antitoneOn_acceptProb_oneD hσ g (ha_nn w₁ hw₁) (ha_nn w₂ hw₂)
      (ha_mono hw₁ hw₂ hw12)
    rw [stickyNormStep_apply, stickyNormStep_apply]
    simp only [hσ, ↓reduceIte]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have hnn := stickyNormStep_nonneg (σ := σ) (g := g) (ha_nn w₂ hw₂) hu
      rw [stickyNormStep_apply] at hnn
      simp only [hσ, ↓reduceIte] at hnn
      rwa [ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hnn
    · exact absurd (h2.trans hp21) h1
    · linarith [ha_mono hw₁ hw₂ hw12]

end StickyNormStep

/-! ### 2. Sticky Bounding Chain Markov Kernel and Survival Probability -/

section StickyBoundingChainKernel

/-- One-dimensional sticky bounding chain Markov kernel on `ℝ`, clamping negatives via `max 0 w`. -/
def stickyBoundingChainKernel (a : ℝ → ℝ) (ha : Measurable a) (σ : ℝ) : Kernel ℝ ℝ where
  toFun w := ((stdGaussian ℝ).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).map
    (fun gu ↦ stickyNormStep a σ (max 0 w) gu.1 gu.2)
  measurable' := by
    have := isProbabilityMeasure_unitInterval
    exact measurable_map_of_prod _ _ ((measurable_stickyNormStep a ha σ).comp
      ((measurable_const.max measurable_fst).prodMk measurable_snd))

/-- Pointwise evaluation of `PaperLib.Probability.stickyBoundingChainKernel`. -/
@[simp, grind =]
theorem stickyBoundingChainKernel_apply (a : ℝ → ℝ) (ha : Measurable a) (σ w : ℝ) :
    stickyBoundingChainKernel a ha σ w =
      ((stdGaussian ℝ).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).map
        (fun gu ↦ stickyNormStep a σ (max 0 w) gu.1 gu.2) := by
  rw [stickyBoundingChainKernel]; rfl

/-- `stickyBoundingChainKernel` is a Markov kernel. -/
instance isMarkovKernel_stickyBoundingChainKernel (a : ℝ → ℝ) (ha : Measurable a) (σ : ℝ) :
    IsMarkovKernel (stickyBoundingChainKernel a ha σ) :=
  ⟨fun w ↦ by
    have := isProbabilityMeasure_unitInterval
    rw [stickyBoundingChainKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_stickyNormStep_noise a σ (max 0 w)).aemeasurable).mpr
      inferInstance⟩

/-- At `σ = 0`, `stickyBoundingChainKernel` reduces to the deterministic step `δ_{a (max 0 w)}`. -/
theorem stickyBoundingChainKernel_zero_sigma (a : ℝ → ℝ) (ha : Measurable a) (w : ℝ) :
    stickyBoundingChainKernel a ha 0 w = Measure.dirac (a (max 0 w)) := by
  have := isProbabilityMeasure_unitInterval
  rw [stickyBoundingChainKernel_apply]
  have hconst : (fun gu : ℝ × ℝ ↦ stickyNormStep a 0 (max 0 w) gu.1 gu.2) =
      fun _ ↦ a (max 0 w) := by
    ext gu; simp only [stickyNormStep_apply, ↓reduceIte]
  rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- Almost every state reached in one step of `stickyBoundingChainKernel` is nonnegative. -/
theorem ae_nonneg_stickyBoundingChainKernel {a : ℝ → ℝ} (ha : Measurable a) {σ : ℝ}
    (ha_nn : ∀ w ≥ 0, 0 ≤ a w) (w : ℝ) :
    ∀ᵐ w' ∂stickyBoundingChainKernel a ha σ w, 0 ≤ w' := by
  have := isProbabilityMeasure_unitInterval
  rw [stickyBoundingChainKernel_apply, ae_map_iff
    (measurable_stickyNormStep_noise a σ (max 0 w)).aemeasurable measurableSet_Ici]
  filter_upwards [unitInterval_snd_ae (stdGaussian ℝ)] with gu hgu
  exact stickyNormStep_nonneg (ha_nn (max 0 w) (le_max_left 0 w)) hgu.2

/-- When `a 0 = 0`, `0` is an absorbing state of `stickyBoundingChainKernel`. -/
theorem stickyBoundingChainKernel_zero_of_zero {a : ℝ → ℝ} (ha : Measurable a) {σ : ℝ}
    (hzero : a 0 = 0) :
    stickyBoundingChainKernel a ha σ 0 = Measure.dirac 0 := by
  have := isProbabilityMeasure_unitInterval
  have hae : ∀ᵐ gu : ℝ × ℝ ∂((stdGaussian ℝ).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))),
      stickyNormStep a σ (max 0 0) gu.1 gu.2 = 0 := by
    filter_upwards [unitInterval_snd_ae (stdGaussian ℝ)] with gu hgu
    by_cases hσ : σ = 0
    · simp only [stickyNormStep_apply, hσ, ↓reduceIte, max_self, hzero]
    · simp only [stickyNormStep_apply, hσ, ↓reduceIte, max_self, hzero, mul_zero, zero_sub,
        gaussianPDFReal_zero_neg, div_self (gaussianPDFReal_pos 0 1 gu.1 one_ne_zero).ne',
        min_self]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hgu.2 hnot
  rw [stickyBoundingChainKernel_apply, Measure.map_congr hae, Measure.map_const, measure_univ,
    one_smul]

/-- Stochastic monotonicity of `stickyBoundingChainKernel` on `[0, ∞)` for upper tail events. -/
theorem monotoneOn_stickyBoundingChainKernel_Ioi {a : ℝ → ℝ} (ha : Measurable a) {σ : ℝ}
    (ha_mono : MonotoneOn a (Ici 0)) (ha_nn : ∀ w ≥ 0, 0 ≤ a w)
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw12 : w₁ ≤ w₂) (r : ℝ) :
    stickyBoundingChainKernel a ha σ w₁ (Ioi r) ≤
      stickyBoundingChainKernel a ha σ w₂ (Ioi r) := by
  classical
  have := isProbabilityMeasure_unitInterval
  have hm₁ := measurable_stickyNormStep_noise a σ (max 0 w₁)
  have hm₂ := measurable_stickyNormStep_noise a σ (max 0 w₂)
  rw [stickyBoundingChainKernel_apply, stickyBoundingChainKernel_apply,
    Measure.map_apply hm₁ measurableSet_Ioi, Measure.map_apply hm₂ measurableSet_Ioi,
    ← lintegral_indicator_one (hm₁ measurableSet_Ioi),
    ← lintegral_indicator_one (hm₂ measurableSet_Ioi)]
  refine lintegral_mono_ae ?_
  filter_upwards [unitInterval_snd_ae (stdGaussian ℝ)] with gu hgu
  have hw₂ := hw₁.trans hw12
  have hle := monotoneOn_stickyNormStep σ gu.1 gu.2 ha_mono ha_nn hgu.2 hw₁ hw₂ hw12
  simp only [max_eq_right hw₁, max_eq_right hw₂, indicator_apply, mem_preimage, mem_Ioi,
    Pi.one_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hle) h2
  · exact zero_le
  · exact le_rfl

/-- Multi-step stochastic monotonicity of `stickyBoundingChainKernel ^ n` on `[0, ∞)` for upper tail
events `(r, ∞)`. -/
theorem monotoneOn_stickyBoundingChainKernel_pow_Ioi {a : ℝ → ℝ} (ha : Measurable a) {σ : ℝ}
    (ha_mono : MonotoneOn a (Ici 0)) (ha_nn : ∀ w ≥ 0, 0 ≤ a w) (n : ℕ) (r : ℝ) :
    MonotoneOn (fun w ↦ (stickyBoundingChainKernel a ha σ ^ n) w (Ioi r)) (Ici 0) := by
  induction n with
  | zero =>
    intro w₁ _ w₂ _ hw12
    classical
    simp only [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ measurableSet_Ioi, indicator_apply, mem_Ioi, Pi.one_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hw12) h2
    · exact zero_le
    · exact le_rfl
  | succ n ih =>
    intro w₁ hw₁ w₂ hw₂ hw12
    dsimp only
    have h1 : ((stickyBoundingChainKernel a ha σ ^ (n + 1)) w₁) (Ioi r) =
        ∫⁻ y, ((stickyBoundingChainKernel a ha σ ^ n) y) (Ioi r)
          ∂(stickyBoundingChainKernel a ha σ w₁) := by
      rw [pow_succ]; exact Kernel.comp_apply' _ _ _ measurableSet_Ioi
    have h2 : ((stickyBoundingChainKernel a ha σ ^ (n + 1)) w₂) (Ioi r) =
        ∫⁻ y, ((stickyBoundingChainKernel a ha σ ^ n) y) (Ioi r)
          ∂(stickyBoundingChainKernel a ha σ w₂) := by
      rw [pow_succ]; exact Kernel.comp_apply' _ _ _ measurableSet_Ioi
    rw [h1, h2]
    exact lintegral_mono_of_Ioi_le
      (ae_nonneg_stickyBoundingChainKernel ha ha_nn w₁)
      (ae_nonneg_stickyBoundingChainKernel ha ha_nn w₂)
      (fun t ↦ monotoneOn_stickyBoundingChainKernel_Ioi ha ha_mono ha_nn hw₁ hw12 t)
      (Kernel.measurable_coe _ measurableSet_Ioi)
      (fun y ↦ prob_le_one)
      ih

/-- One-step tail bound for `stickyBoundingChainKernel` when `r > 0`. -/
theorem stickyBoundingChainKernel_tail_le (a : ℝ → ℝ) (ha : Measurable a) (σ w : ℝ)
    {r : ℝ} (hr : 0 < r) :
    stickyBoundingChainKernel a ha σ w (Ioi r) ≤
      stdGaussian ℝ {g : ℝ | r < a (max 0 w) - 2 * |σ| * g} := by
  have := isProbabilityMeasure_unitInterval
  let S : Set ℝ := {g : ℝ | r < a (max 0 w) - 2 * |σ| * g}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_const.sub (measurable_id.const_mul (2 * |σ|)))
  have hm := measurable_stickyNormStep_noise a σ (max 0 w)
  rw [stickyBoundingChainKernel_apply, Measure.map_apply hm measurableSet_Ioi]
  have hmono :
      ((stdGaussian ℝ).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)))
          ((fun gu : ℝ × ℝ ↦ stickyNormStep a σ (max 0 w) gu.1 gu.2) ⁻¹' Ioi r) ≤
        ((stdGaussian ℝ).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)))
          (Prod.fst ⁻¹' S) := by
    refine measure_mono fun gu hgu ↦ ?_
    simp only [mem_preimage, mem_Ioi, stickyNormStep_apply] at hgu ⊢
    by_cases hσ : σ = 0
    · simpa [S, hσ] using hgu
    · simp only [hσ, ↓reduceIte] at hgu
      by_cases hup : gu.2 ≤ min 1 (gaussianPDFReal 0 1
          (|σ|⁻¹ * a (max 0 w) - gu.1) / gaussianPDFReal 0 1 gu.1)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hup h] at hgu; exact absurd hgu hr.asymm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hup] at hgu; exact hgu
  refine hmono.trans_eq ?_
  rw [← Measure.map_apply measurable_fst hS, ← Measure.fst, Measure.fst_prod]

/-- `n`-step survival probability `((κ ^ n) w) (Ioi 0)` of a 1D kernel `κ` on `ℝ`. -/
def stickyChainSurvival (κ : Kernel ℝ ℝ) (n : ℕ) (w : ℝ) : ℝ≥0∞ := ((κ ^ n) w) (Ioi 0)

/-- At `n = 0`, `stickyChainSurvival` equals the indicator of `0 < w`. -/
@[simp, grind =]
theorem stickyChainSurvival_zero (κ : Kernel ℝ ℝ) (w : ℝ) :
    stickyChainSurvival κ 0 w = if 0 < w then 1 else 0 := by
  classical
  rw [stickyChainSurvival, pow_zero, Kernel.one_def, Kernel.id_apply,
    Measure.dirac_apply' _ measurableSet_Ioi, indicator_apply]
  simp [mem_Ioi]

/-- Chapman–Kolmogorov recurrence for `stickyChainSurvival`. -/
theorem stickyChainSurvival_succ (κ : Kernel ℝ ℝ) (n : ℕ) (w : ℝ) :
    stickyChainSurvival κ (n + 1) w = ∫⁻ y, stickyChainSurvival κ n y ∂(κ w) := by
  rw [stickyChainSurvival, pow_succ]
  exact Kernel.comp_apply' (κ ^ n) κ w measurableSet_Ioi

end StickyBoundingChainKernel

/-! ### 3. Sticky Bounding-Chain Stochastic Domination Theorem -/

section StickyBoundingChainReduction

private lemma stdGaussian_map_inner_eq {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ inner ℝ g u) = stdGaussian ℝ := by
  have hproj : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ inner ℝ g u) :=
    (continuous_id.inner continuous_const).measurable
  have : IsProbabilityMeasure
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ inner ℝ g u)) :=
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply_real,
    integral_map hproj.aemeasurable (by fun_prop : Continuous (fun x : ℝ ↦
      Complex.exp (↑t * ↑x * Complex.I))).aestronglyMeasurable]
  have hinner : ∀ g : EuclideanSpace ℝ (Fin d),
      Complex.exp ((t : ℂ) * (inner ℝ g u : ℂ) * Complex.I) =
        Complex.exp ((inner ℝ g (t • u) : ℂ) * Complex.I) := fun g ↦ by
    rw [real_inner_smul_right, Complex.ofReal_mul]
  simp_rw [hinner, ← charFun_apply, charFun_stdGaussian, norm_smul, hu, mul_one]

private lemma stickyCouplingStep_norm_le {d : ℕ}
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : σ ≠ 0) (x y : EuclideanSpace ℝ (Fin d))
    (hv : discreteDiffVec driftX driftY x y ≠ 0)
    (g : EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : u ≤ 1) :
    let v := discreteDiffVec driftX driftY x y
    let x' := driftX x + σ • g
    let y' := if u ≤ gaussianStickyAcceptProb σ v g then x'
      else driftY y + σ • mirrorMap LinearIsometry.id v g
    let s : ℝ := if 0 ≤ σ then 1 else -1
    ‖x' - y'‖ = stickyNormStep id σ ‖v‖ (inner ℝ g (s • normalizedDiffVec v)) u := by
  intro v x' y' s
  set e : EuclideanSpace ℝ (Fin d) := normalizedDiffVec v
  set g₁ : ℝ := inner ℝ g (s • e)
  have he_norm : ‖e‖ = 1 := norm_normalizedDiffVec_eq_one hv
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hs_g1 : g₁ = s * inner ℝ g e := by
    simpa [g₁] using real_inner_smul_right g e s
  have hprob : gaussianStickyAcceptProb σ v g =
      min 1 (gaussianPDFReal 0 1 (|σ|⁻¹ * ‖v‖ - g₁) / gaussianPDFReal 0 1 g₁) := by
    rw [gaussianStickyAcceptProb_eq_min_oneD, hs_g1]
    by_cases h0 : 0 ≤ σ
    · simp only [s, h0, ↓reduceIte, one_mul, abs_of_nonneg h0, e]
    · have hlt : σ < 0 := lt_of_not_ge h0
      simp only [s, h0, ↓reduceIte, neg_mul, one_mul, abs_of_neg hlt, inv_neg,
        gaussianPDFReal_zero_neg]
      have harg : -(σ⁻¹ * ‖v‖) - -inner ℝ g e = -(σ⁻¹ * ‖v‖ - inner ℝ g e) := by ring
      rw [harg, gaussianPDFReal_zero_neg]
  rw [stickyNormStep_apply]
  simp only [hσ, ↓reduceIte, id_eq]
  change ‖x' - (if u ≤ gaussianStickyAcceptProb σ v g then x'
      else driftY y + σ • mirrorMap LinearIsometry.id v g)‖ = _
  rw [hprob]
  split_ifs with hup
  · simp
  · have hdiff_mirror : g - mirrorMap LinearIsometry.id v g = (2 * inner ℝ g e) • e := by
      rw [mirrorMap_apply_eq, LinearIsometry.id_apply, sub_sub_cancel]
      have hinner_eq : inner ℝ v g = ‖v‖ * inner ℝ g e := by
        rw [real_inner_comm, norm_mul_inner_normalizedDiffVec]
      rw [hinner_eq]
      conv_lhs => arg 2; rw [← smul_normalizedDiffVec v]
      rw [smul_smul]
      congr 1
      field_simp [hv_pos.ne']
    have hxy : x' - (driftY y + σ • mirrorMap LinearIsometry.id v g) =
        (2 * |σ| * g₁ - ‖v‖) • e := by
      have h1 : x' - (driftY y + σ • mirrorMap LinearIsometry.id v g) =
          -v + σ • (g - mirrorMap LinearIsometry.id v g) := by
        simp only [x', v, discreteDiffVec_apply, smul_sub]
        abel
      rw [h1, hdiff_mirror, smul_smul]
      conv_lhs => rw [← smul_normalizedDiffVec v]
      rw [← neg_smul, ← add_smul]
      congr 1
      have hsσ : σ * inner ℝ g e = |σ| * g₁ := by
        rw [hs_g1]
        by_cases h0 : 0 ≤ σ
        · simp [s, h0, abs_of_nonneg h0]
        · simp [s, h0, abs_of_neg (lt_of_not_ge h0)]
      linarith
    rw [hxy, norm_smul, he_norm, mul_one, Real.norm_eq_abs]
    have hnn := stickyNormStep_nonneg (a := id) (σ := σ) (w := ‖v‖) (g := g₁) (u := u)
      (norm_nonneg v) hu
    rw [stickyNormStep_apply] at hnn
    simp only [hσ, ↓reduceIte, id_eq, hup, ↓reduceIte] at hnn
    rw [abs_of_nonpos (by linarith)]
    ring

/-- **One-step sticky bounding-chain reduction.** For any nonzero noise scale `σ ≠ 0` and any
measurable drift bound `a : ℝ → ℝ` that is nonnegative and nondecreasing on `[0, ∞)` with
`‖driftY y - driftX x‖ ≤ a ‖x - y‖`, the Euclidean separation after one step of
`stickyCouplingKernel` is stochastically dominated by `stickyBoundingChainKernel a ha σ w`
whenever `‖x - y‖ ≤ w`. -/
theorem stickyCouplingKernel_norm_le_stickyBoundingChainKernel
    {d : ℕ} (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY)
    {a : ℝ → ℝ} (ha : Measurable a) (ha_mono : MonotoneOn a (Ici 0))
    (ha_nn : ∀ w ≥ 0, 0 ≤ a w)
    (hbound : ∀ x y, ‖discreteDiffVec driftX driftY x y‖ ≤ a ‖x - y‖)
    {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) {w : ℝ} (hw : ‖x - y‖ ≤ w) (r : ℝ) :
    stickyCouplingKernel d driftX driftY hx hy σ (x, y) {z | r < ‖z.1 - z.2‖} ≤
      stickyBoundingChainKernel a ha σ w (Ioi r) := by
  classical
  have := isProbabilityMeasure_unitInterval
  let E := EuclideanSpace ℝ (Fin d)
  let v := discreteDiffVec driftX driftY x y
  have hw0 : 0 ≤ w := (norm_nonneg (x - y)).trans hw
  have hv_le : ‖v‖ ≤ a w := (hbound x y).trans (ha_mono (norm_nonneg _) hw0 hw)
  have hS : MeasurableSet {z : E × E | r < ‖z.1 - z.2‖} :=
    measurableSet_lt measurable_const (continuous_fst.sub continuous_snd).norm.measurable
  let step : E × ℝ → E × E := fun gu ↦
    let x' := driftX x + σ • gu.1
    (x', if gu.2 ≤ gaussianStickyAcceptProb σ v gu.1 then x'
      else driftY y + σ • mirrorMap LinearIsometry.id v gu.1)
  have hstep_meas : Measurable step := by
    have hx' : Measurable (fun gu : E × ℝ ↦ driftX x + σ • gu.1) :=
      measurable_const.add (measurable_fst.const_smul σ)
    have hmir : Measurable (fun g : E ↦ mirrorMap LinearIsometry.id v g) := by
      have : (fun g : E ↦ mirrorMap LinearIsometry.id v g) =
          fun g ↦ g - (2 * inner ℝ v g / ‖v‖ ^ 2) • v :=
        funext fun g ↦ by rw [mirrorMap_apply_eq, LinearIsometry.id_apply]
      rw [this]
      have hinner : Measurable (fun g : E ↦ inner ℝ v g) :=
        (continuous_const.inner continuous_id).measurable
      fun_prop
    have hyr : Measurable (fun gu : E × ℝ ↦ driftY y + σ • mirrorMap LinearIsometry.id v gu.1) :=
      measurable_const.add ((hmir.comp measurable_fst).const_smul σ)
    have hp : Measurable (fun gu : E × ℝ ↦ gaussianStickyAcceptProb σ v gu.1) :=
      (measurable_gaussianStickyAcceptProb_right σ v).comp measurable_fst
    exact hx'.prodMk (Measurable.ite (measurableSet_le measurable_snd hp) hx' hyr)
  rw [stickyCouplingKernel_apply]
  change ((stdGaussian E).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).map step
      {z : E × E | r < ‖z.1 - z.2‖} ≤ _
  rw [Measure.map_apply hstep_meas hS]
  by_cases hv : v = 0
  · have hae_zero : ∀ᵐ gu : E × ℝ ∂((stdGaussian E).prod
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))),
        ‖(step gu).1 - (step gu).2‖ = 0 := by
      filter_upwards [unitInterval_snd_ae (stdGaussian E)] with gu hgu
      simp only [step, hv, gaussianStickyAcceptProb_zero_vec, hgu.2, ↓reduceIte, sub_self,
        norm_zero]
    by_cases hr : r < 0
    · calc ((stdGaussian E).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)))
            (step ⁻¹' {z : E × E | r < ‖z.1 - z.2‖})
          ≤ 1 := prob_le_one
        _ = stickyBoundingChainKernel a ha σ w (Ioi r) := by
            symm
            rw [← measure_univ (μ := stickyBoundingChainKernel a ha σ w)]
            refine measure_eq_measure_of_null_sdiff (subset_univ _) ?_
            have hsub : ∀ᵐ w' ∂stickyBoundingChainKernel a ha σ w, w' ∈ Ioi r := by
              filter_upwards [ae_nonneg_stickyBoundingChainKernel ha ha_nn w] with w' hw'
              exact hr.trans_le hw'
            have hcompl : stickyBoundingChainKernel a ha σ w (Ioi r)ᶜ = 0 := ae_iff.mp hsub
            rwa [← compl_eq_univ_sdiff]
    · have hnull : ((stdGaussian E).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)))
          (step ⁻¹' {z : E × E | r < ‖z.1 - z.2‖}) = 0 := by
        have hae : ∀ᵐ gu : E × ℝ ∂((stdGaussian E).prod
            ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))),
            ¬ (gu ∈ step ⁻¹' {z : E × E | r < ‖z.1 - z.2‖}) := by
          filter_upwards [hae_zero] with gu hgu
          simp only [mem_preimage, mem_ofPred_eq, hgu, not_lt]
          exact le_of_not_gt hr
        simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hae
      rw [hnull]; exact zero_le
  · let s : ℝ := if 0 ≤ σ then 1 else -1
    let u₀ : E := s • normalizedDiffVec v
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, norm_normalizedDiffVec_eq_one hv, mul_one, Real.norm_eq_abs]
      by_cases h0 : 0 ≤ σ <;> simp [s, h0]
    let proj : E → ℝ := fun g ↦ inner ℝ g u₀
    have hproj_meas : Measurable proj := (continuous_id.inner continuous_const).measurable
    have hproj_law : (stdGaussian E).map proj = stdGaussian ℝ := stdGaussian_map_inner_eq hu₀
    have hprod_law :
        ((stdGaussian E).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).map
            (Prod.map proj id) =
          (stdGaussian ℝ).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
      rw [← Measure.map_prod_map _ _ hproj_meas measurable_id, hproj_law, Measure.map_id]
    have hbn_meas := measurable_stickyNormStep_noise a σ (max 0 w)
    rw [stickyBoundingChainKernel_apply, Measure.map_apply hbn_meas measurableSet_Ioi, ← hprod_law,
      Measure.map_apply (hproj_meas.prodMap measurable_id) (hbn_meas measurableSet_Ioi),
      ← lintegral_indicator_one (hstep_meas hS),
      ← lintegral_indicator_one ((hproj_meas.prodMap measurable_id) (hbn_meas measurableSet_Ioi))]
    refine lintegral_mono_ae ?_
    filter_upwards [unitInterval_snd_ae (stdGaussian E)] with gu hgu
    have hnorm_eq : ‖(step gu).1 - (step gu).2‖ = stickyNormStep id σ ‖v‖ (proj gu.1) gu.2 :=
      stickyCouplingStep_norm_le driftX driftY hσ x y hv gu.1 hgu.2
    have hnorm_le : stickyNormStep id σ ‖v‖ (proj gu.1) gu.2 ≤
        stickyNormStep a σ (max 0 w) (proj gu.1) gu.2 := by
      have hmono := monotoneOn_stickyNormStep (a := id) σ (proj gu.1) gu.2 monotoneOn_id
        (fun _ h ↦ h) hgu.2 (norm_nonneg v) (ha_nn w hw0) hv_le
      simpa only [stickyNormStep_apply, max_eq_right hw0, id_eq] using hmono
    simp only [indicator_apply, mem_preimage, mem_ofPred_eq, mem_Ioi, Pi.one_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans_le (hnorm_eq.le.trans hnorm_le)) h2
    · exact zero_le
    · exact le_rfl

/-- **Multi-step sticky bounding-chain reduction.** Under the drift-bound and monotonicity
hypotheses of `stickyCouplingKernel_norm_le_stickyBoundingChainKernel` with `σ ≠ 0`, the `n`-step
Euclidean separation `‖X_n - Y_n‖` under `stickyCouplingKernel ^ n` is stochastically dominated by
`stickyBoundingChainKernel a ha σ ^ n` started from any `w ≥ ‖x - y‖`. -/
theorem stickyCouplingKernel_pow_norm_le_stickyBoundingChainKernel_pow
    {d : ℕ} (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY)
    {a : ℝ → ℝ} (ha : Measurable a) (ha_mono : MonotoneOn a (Ici 0))
    (ha_nn : ∀ w ≥ 0, 0 ≤ a w)
    (hbound : ∀ x y, ‖discreteDiffVec driftX driftY x y‖ ≤ a ‖x - y‖)
    {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) (w r : ℝ), ‖x - y‖ ≤ w →
      ((stickyCouplingKernel d driftX driftY hx hy σ ^ n) (x, y)) {z | r < ‖z.1 - z.2‖} ≤
        (stickyBoundingChainKernel a ha σ ^ n) w (Ioi r) := by
  intro n
  induction n with
  | zero =>
    intro x y w r hw
    classical
    have hS : MeasurableSet
        {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | r < ‖z.1 - z.2‖} :=
      measurableSet_lt measurable_const (continuous_fst.sub continuous_snd).norm.measurable
    simp only [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' _ hS,
      Measure.dirac_apply' _ measurableSet_Ioi, indicator_apply, mem_ofPred_eq, mem_Ioi,
      Pi.one_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hw) h2
    · exact zero_le
    · exact le_rfl
  | succ n ih =>
    intro x y w r hw
    have hS : MeasurableSet
        {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | r < ‖z.1 - z.2‖} :=
      measurableSet_lt measurable_const (continuous_fst.sub continuous_snd).norm.measurable
    have hnorm_meas :
        Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖z.1 - z.2‖) :=
      (continuous_fst.sub continuous_snd).norm.measurable
    let κ_c := stickyCouplingKernel d driftX driftY hx hy σ
    let κ_b := stickyBoundingChainKernel a ha σ
    have hkc_succ : ((κ_c ^ (n + 1)) (x, y)) {z | r < ‖z.1 - z.2‖} =
        ∫⁻ z, ((κ_c ^ n) z) {z | r < ‖z.1 - z.2‖} ∂(κ_c (x, y)) := by
      rw [pow_succ]; exact Kernel.comp_apply' (κ_c ^ n) κ_c (x, y) hS
    have hkb_succ : ((κ_b ^ (n + 1)) w) (Ioi r) =
        ∫⁻ w', ((κ_b ^ n) w') (Ioi r) ∂(κ_b w) := by
      rw [pow_succ]; exact Kernel.comp_apply' (κ_b ^ n) κ_b w measurableSet_Ioi
    have hstep :
        ((κ_c ^ (n + 1)) (x, y)) {z | r < ‖z.1 - z.2‖} ≤
          ∫⁻ z, ((κ_b ^ n) ‖z.1 - z.2‖) (Ioi r) ∂(κ_c (x, y)) := by
      rw [hkc_succ]
      exact lintegral_mono fun z ↦ ih z.1 z.2 ‖z.1 - z.2‖ r le_rfl
    have hmap_eq :
        (∫⁻ z, ((κ_b ^ n) ‖z.1 - z.2‖) (Ioi r) ∂(κ_c (x, y))) =
          ∫⁻ y', ((κ_b ^ n) y') (Ioi r) ∂((κ_c (x, y)).map (fun z ↦ ‖z.1 - z.2‖)) := by
      rw [lintegral_map (Kernel.measurable_coe (κ_b ^ n) measurableSet_Ioi) hnorm_meas]
    have : IsProbabilityMeasure ((κ_c (x, y)).map (fun z ↦ ‖z.1 - z.2‖)) :=
      (Measure.isProbabilityMeasure_map_iff hnorm_meas.aemeasurable).mpr inferInstance
    have hdom :
        (∫⁻ y', ((κ_b ^ n) y') (Ioi r) ∂((κ_c (x, y)).map (fun z ↦ ‖z.1 - z.2‖))) ≤
          ∫⁻ w', ((κ_b ^ n) w') (Ioi r) ∂(κ_b w) := by
      refine lintegral_mono_of_Ioi_le ?_ (ae_nonneg_stickyBoundingChainKernel ha ha_nn w)
        (fun t ↦ ?_) (Kernel.measurable_coe (κ_b ^ n) measurableSet_Ioi)
        (fun _ ↦ prob_le_one)
        (monotoneOn_stickyBoundingChainKernel_pow_Ioi ha ha_mono ha_nn n r)
      · rw [ae_map_iff hnorm_meas.aemeasurable measurableSet_Ici]
        exact ae_of_all _ fun z ↦ norm_nonneg (z.1 - z.2)
      · rw [Measure.map_apply hnorm_meas measurableSet_Ioi]
        exact stickyCouplingKernel_norm_le_stickyBoundingChainKernel driftX driftY hx hy ha
          ha_mono ha_nn hbound hσ x y hw t
    calc ((κ_c ^ (n + 1)) (x, y)) {z | r < ‖z.1 - z.2‖}
        ≤ ∫⁻ z, ((κ_b ^ n) ‖z.1 - z.2‖) (Ioi r) ∂(κ_c (x, y)) := hstep
      _ = ∫⁻ y', ((κ_b ^ n) y') (Ioi r) ∂((κ_c (x, y)).map (fun z ↦ ‖z.1 - z.2‖)) := hmap_eq
      _ ≤ ∫⁻ w', ((κ_b ^ n) w') (Ioi r) ∂(κ_b w) := hdom
      _ = ((κ_b ^ (n + 1)) w) (Ioi r) := hkb_succ.symm

/-- **Multi-step non-coalescence survival domination.** Specializing
`stickyCouplingKernel_pow_norm_le_stickyBoundingChainKernel_pow` to `r = 0` bounds the `n`-step
non-coalescence probability `P(X_n ≠ Y_n)` by `stickyChainSurvival`. -/
theorem stickyCouplingKernel_pow_survival_le_stickyChainSurvival
    {d : ℕ} (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY)
    {a : ℝ → ℝ} (ha : Measurable a) (ha_mono : MonotoneOn a (Ici 0))
    (ha_nn : ∀ w ≥ 0, 0 ≤ a w)
    (hbound : ∀ x y, ‖discreteDiffVec driftX driftY x y‖ ≤ a ‖x - y‖)
    {σ : ℝ} (hσ : σ ≠ 0)
    (n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) {w : ℝ} (hw : ‖x - y‖ ≤ w) :
    ((stickyCouplingKernel d driftX driftY hx hy σ ^ n) (x, y)) {z | z.1 ≠ z.2} ≤
      stickyChainSurvival (stickyBoundingChainKernel a ha σ) n w := by
  have hset : {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | z.1 ≠ z.2} =
      {z | (0 : ℝ) < ‖z.1 - z.2‖} := by
    ext z
    simp only [mem_ofPred_eq, norm_pos_iff, sub_ne_zero]
  rw [hset, stickyChainSurvival]
  exact stickyCouplingKernel_pow_norm_le_stickyBoundingChainKernel_pow driftX driftY hx hy ha
    ha_mono ha_nn hbound hσ n x y w 0 hw

-- Non-vacuity witness on a non-degenerate 1D linear contraction (`drift = (1 / 2) • id`, `σ = 1`).
example (n : ℕ) :
    ((stickyCouplingKernel 1
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (2⁻¹ : ℝ) • x)
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ (2⁻¹ : ℝ) • y)
        (continuous_const_smul _).measurable (continuous_const_smul _).measurable 1 ^ n)
        (0, WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))) {z | z.1 ≠ z.2} ≤
      stickyChainSurvival
        (stickyBoundingChainKernel (fun w ↦ 2⁻¹ * w)
          (continuous_const_mul _).measurable 1) n 1 := by
  refine stickyCouplingKernel_pow_survival_le_stickyChainSurvival _ _ _ _ _
    (fun w₁ _ w₂ _ h ↦ mul_le_mul_of_nonneg_left h (by norm_num))
    (fun w hw ↦ mul_nonneg (by norm_num) hw) (fun x y ↦ ?_) one_ne_zero n _ _ ?_
  · rw [discreteDiffVec_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_sub_rev]
  · simp [EuclideanSpace.norm_eq]

end StickyBoundingChainReduction

end PaperLib.Probability
