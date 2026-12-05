/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Smooth Dyadic Regularization and Logarithmic Equi-Integrability

This module develops the real-variable dyadic smoothing machinery for positive even continuous
functions that are antitone on `[0, ∞)`:

1. **Tame weight functions (`Real.IsTame`)**: even, strictly positive, antitone on `[0, ∞)`,
   globally `C²` functions satisfying the asymptotic decay conditions `m x → 0`,
   `|x * deriv m x| → 0`, and `x ^ 2 * |iteratedDeriv 2 m x| → 0` along `Filter.cocompact ℝ`,
   that are constant on `[-1, 1]` and on each dyadic plateau
   `[2 ^ k - 2 ^ (k - 3), 2 ^ k + 2 ^ (k - 2)]` (`k ≥ 3`).
2. **Equi-convergence and equi-divergence of the negative logarithmic integral**: equivalence of
   `IntegrableOn (fun x ↦ Real.posLog ((m x)⁻¹) / (1 + x ^ 2)) Set.univ volume`,
   `IntegrableOn (fun x ↦ Real.posLog ((m x)⁻¹) / x ^ 2) (Set.Ici 1) volume`, and dyadic
   summability `Summable (fun k : ℕ ↦ Real.posLog ((m ((2 : ℝ) ^ k))⁻¹) / (2 : ℝ) ^ k)`,
   together with decay `Tendsto m atTop (𝓝 0)` whenever the logarithmic integral diverges.
3. **Quintic Hermite step and smooth dyadic interpolation (`Real.quinticHermiteStep`,
   `Real.dyadicSmooth`)**: the globally `C²`, monotone quintic Hermite polynomial transition
   `10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5` on `[0, 1]` and the associated locally finite dyadic
   telescoping interpolation transforming any positive antitone sequence tending to `0` into a tame
   function.
4. **Existence of tame minorants and majorants**: construction of a tame minorant `m_* ≤ m`
   preserving convergence of the logarithmic integral and a tame majorant `m ≤ m^*` preserving
   divergence of the logarithmic integral.

## Main declarations

* `Real.IsTame`, `Real.isTame_def`, `Real.isTame_iff`, `Real.not_isTame_const`,
  `Real.not_isTame_const_one`: tame weight predicate, projections, and constant counterexample.
* `Real.integrable_posLog_inv_div_sq_iff_div_one_add_sq`,
  `Real.integrable_posLog_inv_div_sq_iff_summable_dyadic`,
  `Real.tendsto_zero_of_not_integrable_posLog_inv_div_sq`: logarithmic integral equivalences and
  asymptotic vanishing in the divergent regime.
* `Real.quinticHermiteStep`, `Real.contDiff_quinticHermiteStep`, `Real.monotone_quinticHermiteStep`,
  `Real.dyadicSmooth`, `Real.isTame_dyadicSmooth`, `Real.tameWitness`, `Real.isTame_tameWitness`:
  quintic Hermite transition, smooth dyadic interpolation, and concrete positive tame witness.
* `Real.exists_tame_minorant_of_integrable_logNeg`,
  `Real.exists_tame_majorant_of_not_integrable_logNeg`: existence of tame minorants and majorants
  preserving convergence or divergence of the negative logarithmic integral.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Real

/-! ### Part 1: Tame Weight Functions -/

section IsTame

/-- A function `m : ℝ → ℝ` is *tame* if it is even, strictly positive everywhere, antitone on
`[0, ∞)`, globally `C²`, satisfies `m x → 0`, `|x * deriv m x| → 0`, and
`x ^ 2 * |iteratedDeriv 2 m x| → 0` along `Filter.cocompact ℝ`, is constant on `[-1, 1]`, and is
constant on `[2 ^ k - 2 ^ (k - 3), 2 ^ k + 2 ^ (k - 2)]` for every `k ≥ 3`. -/
def IsTame (m : ℝ → ℝ) : Prop :=
  Function.Even m ∧ (∀ x, 0 < m x) ∧ AntitoneOn m (Set.Ici 0) ∧ ContDiff ℝ 2 m ∧
  Tendsto m (cocompact ℝ) (𝓝 0) ∧
  Tendsto (fun x ↦ |x * deriv m x|) (cocompact ℝ) (𝓝 0) ∧
  Tendsto (fun x ↦ x ^ 2 * |iteratedDeriv 2 m x|) (cocompact ℝ) (𝓝 0) ∧
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, m x = m 0) ∧
  (∀ k : ℕ, 3 ≤ k →
    ∀ x ∈ Set.Icc ((2 : ℝ) ^ k - 2 ^ (k - 3)) ((2 : ℝ) ^ k + 2 ^ (k - 2)),
      m x = m ((2 : ℝ) ^ k))

/-- Definitional equality for `Real.IsTame`. -/
theorem isTame_def (m : ℝ → ℝ) :
    IsTame m =
      (Function.Even m ∧ (∀ x, 0 < m x) ∧ AntitoneOn m (Set.Ici 0) ∧ ContDiff ℝ 2 m ∧
      Tendsto m (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun x ↦ |x * deriv m x|) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun x ↦ x ^ 2 * |iteratedDeriv 2 m x|) (cocompact ℝ) (𝓝 0) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, m x = m 0) ∧
      (∀ k : ℕ, 3 ≤ k →
        ∀ x ∈ Set.Icc ((2 : ℝ) ^ k - 2 ^ (k - 3)) ((2 : ℝ) ^ k + 2 ^ (k - 2)),
          m x = m ((2 : ℝ) ^ k))) := by
  rw [IsTame]

/-- Characterization of `Real.IsTame m` as the conjunction of its defining properties. -/
theorem isTame_iff (m : ℝ → ℝ) :
    IsTame m ↔
      Function.Even m ∧ (∀ x, 0 < m x) ∧ AntitoneOn m (Set.Ici 0) ∧ ContDiff ℝ 2 m ∧
      Tendsto m (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun x ↦ |x * deriv m x|) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun x ↦ x ^ 2 * |iteratedDeriv 2 m x|) (cocompact ℝ) (𝓝 0) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, m x = m 0) ∧
      (∀ k : ℕ, 3 ≤ k →
        ∀ x ∈ Set.Icc ((2 : ℝ) ^ k - 2 ^ (k - 3)) ((2 : ℝ) ^ k + 2 ^ (k - 2)),
          m x = m ((2 : ℝ) ^ k)) := by
  rw [isTame_def]

/-- A tame function is even. -/
theorem IsTame.even {m : ℝ → ℝ} (hm : IsTame m) : Function.Even m := ((isTame_iff m).mp hm).1

/-- A tame function is everywhere strictly positive. -/
theorem IsTame.pos {m : ℝ → ℝ} (hm : IsTame m) (x : ℝ) : 0 < m x := ((isTame_iff m).mp hm).2.1 x

/-- A tame function is everywhere nonnegative. -/
theorem IsTame.nonneg {m : ℝ → ℝ} (hm : IsTame m) (x : ℝ) : 0 ≤ m x := (hm.pos x).le

/-- A tame function is everywhere nonzero. -/
theorem IsTame.ne_zero {m : ℝ → ℝ} (hm : IsTame m) (x : ℝ) : m x ≠ 0 := (hm.pos x).ne'

/-- A tame function is antitone on `[0, ∞)`. -/
theorem IsTame.antitoneOn {m : ℝ → ℝ} (hm : IsTame m) : AntitoneOn m (Set.Ici 0) :=
  ((isTame_iff m).mp hm).2.2.1

/-- A tame function satisfies `m y ≤ m x` whenever `|x| ≤ |y|`. -/
theorem IsTame.le_of_abs_le {m : ℝ → ℝ} (hm : IsTame m) {x y : ℝ} (hxy : |x| ≤ |y|) :
    m y ≤ m x := by
  have hmem : ∀ z : ℝ, m |z| = m z := fun z ↦ by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz, hm.even z]
  rw [← hmem x, ← hmem y]
  exact hm.antitoneOn (abs_nonneg x) (abs_nonneg y) hxy

/-- A tame function is twice continuously differentiable on `ℝ`. -/
theorem IsTame.contDiff {m : ℝ → ℝ} (hm : IsTame m) : ContDiff ℝ 2 m :=
  ((isTame_iff m).mp hm).2.2.2.1

/-- A tame function is continuous on `ℝ`. -/
theorem IsTame.continuous {m : ℝ → ℝ} (hm : IsTame m) : Continuous m := hm.contDiff.continuous

/-- A tame function tends to `0` along `Filter.cocompact ℝ`. -/
theorem IsTame.tendsto_zero {m : ℝ → ℝ} (hm : IsTame m) : Tendsto m (cocompact ℝ) (𝓝 0) :=
  ((isTame_iff m).mp hm).2.2.2.2.1

/-- For a tame function `m`, `|x * deriv m x|` tends to `0` along `Filter.cocompact ℝ`. -/
theorem IsTame.tendsto_mul_deriv {m : ℝ → ℝ} (hm : IsTame m) :
    Tendsto (fun x ↦ |x * deriv m x|) (cocompact ℝ) (𝓝 0) :=
  ((isTame_iff m).mp hm).2.2.2.2.2.1

/-- For a tame function `m`, `x ^ 2 * |iteratedDeriv 2 m x|` tends to `0` along
`Filter.cocompact ℝ`. -/
theorem IsTame.tendsto_sq_iteratedDeriv {m : ℝ → ℝ} (hm : IsTame m) :
    Tendsto (fun x ↦ x ^ 2 * |iteratedDeriv 2 m x|) (cocompact ℝ) (𝓝 0) :=
  ((isTame_iff m).mp hm).2.2.2.2.2.2.1

/-- A tame function is constant on `[-1, 1]`. -/
theorem IsTame.const_on_Icc_one {m : ℝ → ℝ} (hm : IsTame m) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : m x = m 0 :=
  ((isTame_iff m).mp hm).2.2.2.2.2.2.2.1 x hx

/-- A tame function is constant on each positive dyadic plateau
`[2 ^ k - 2 ^ (k - 3), 2 ^ k + 2 ^ (k - 2)]` for `k ≥ 3`. -/
theorem IsTame.const_on_dyadic {m : ℝ → ℝ} (hm : IsTame m) {k : ℕ} (hk : 3 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc ((2 : ℝ) ^ k - 2 ^ (k - 3)) ((2 : ℝ) ^ k + 2 ^ (k - 2))) :
    m x = m ((2 : ℝ) ^ k) :=
  ((isTame_iff m).mp hm).2.2.2.2.2.2.2.2 k hk x hx

/-- By evenness, a tame function is constant on each negative dyadic plateau
`[-(2 ^ k + 2 ^ (k - 2)), -(2 ^ k - 2 ^ (k - 3))]` for `k ≥ 3`. -/
theorem IsTame.const_on_dyadic_neg {m : ℝ → ℝ} (hm : IsTame m) {k : ℕ} (hk : 3 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (-((2 : ℝ) ^ k + 2 ^ (k - 2))) (-((2 : ℝ) ^ k - 2 ^ (k - 3)))) :
    m x = m ((2 : ℝ) ^ k) := by
  rw [← hm.even x]
  exact hm.const_on_dyadic hk ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- No constant function is tame. -/
theorem not_isTame_const (c : ℝ) : ¬ IsTame (fun _ : ℝ ↦ c) := by
  intro h
  have hc_pos : 0 < c := h.pos 0
  have hne : (cocompact ℝ : Filter ℝ).NeBot :=
    atTop_neBot.mono (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
  have hc0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds h.tendsto_zero
  linarith

/-- Negative witness: the constant function `1` is not tame. -/
theorem not_isTame_const_one : ¬ IsTame (fun _ : ℝ ↦ (1 : ℝ)) := not_isTame_const 1

end IsTame

/-! ### Part 2: Equi-Integrability of the Negative Logarithmic Integral -/

section LogNegIntegrable

/-- For an even positive continuous function `m : ℝ → ℝ`, `posLog ((m x)⁻¹) / (1 + x ^ 2)` is
integrable on `ℝ` if and only if `posLog ((m x)⁻¹) / x ^ 2` is integrable on `[1, ∞)`. -/
theorem integrable_posLog_inv_div_sq_iff_div_one_add_sq {m : ℝ → ℝ}
    (hm_even : Function.Even m) (hm_pos : ∀ x, 0 < m x) (hm_cont : Continuous m) :
    IntegrableOn (fun x ↦ Real.posLog ((m x)⁻¹) / (1 + x ^ 2)) Set.univ volume ↔
      IntegrableOn (fun x ↦ Real.posLog ((m x)⁻¹) / x ^ 2) (Set.Ici 1) volume := by
  let f : ℝ → ℝ := fun x ↦ Real.posLog ((m x)⁻¹) / (1 + x ^ 2)
  let g : ℝ → ℝ := fun x ↦ Real.posLog ((m x)⁻¹) / x ^ 2
  have hf_cont : Continuous f :=
    (Real.continuous_posLog.comp (hm_cont.inv₀ fun x ↦ (hm_pos x).ne')).div
      (continuous_const.add (continuous_pow 2)) (fun x ↦ by positivity)
  have hg_cont : ContinuousOn g (Set.Ici 1) :=
    (Real.continuous_posLog.comp (hm_cont.inv₀ fun x ↦ (hm_pos x).ne')).continuousOn.div
      (continuous_pow 2).continuousOn (fun x (hx : 1 ≤ x) ↦ by positivity)
  have hf_even : Function.Even f := fun x ↦ by dsimp only [f]; rw [hm_even x, neg_sq]
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ div_nonneg Real.posLog_nonneg (by positivity)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg Real.posLog_nonneg (sq_nonneg x)
  have huniv_Ici0 : IntegrableOn f Set.univ volume ↔ IntegrableOn f (Set.Ici 0) volume := by
    refine ⟨fun h ↦ h.mono_set (Set.subset_univ _), fun h ↦ ?_⟩
    have hIic : IntegrableOn f (Set.Iic 0) volume := by
      rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
      have hpre : (Homeomorph.neg ℝ) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext x; simp
      change IntegrableOn (f ∘ Neg.neg) ((Homeomorph.neg ℝ) ⁻¹' Set.Iic (0 : ℝ)) volume
      rw [hpre]
      exact h.congr_fun (fun x _ ↦ (hf_even x).symm) measurableSet_Ici
    rw [← Set.Iic_union_Ici]
    exact hIic.union h
  have hIci0_Ici1 : IntegrableOn f (Set.Ici 0) volume ↔ IntegrableOn f (Set.Ici 1) volume := by
    have hIco : IntegrableOn f (Set.Ico 0 1) volume :=
      (hf_cont.continuousOn.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    refine ⟨fun h ↦ h.mono_set (Set.Ici_subset_Ici.mpr zero_le_one), fun h ↦ ?_⟩
    rw [← Set.Ico_union_Ici_eq_Ici zero_le_one]
    exact hIco.union h
  have hIci1_fg : IntegrableOn f (Set.Ici 1) volume ↔ IntegrableOn g (Set.Ici 1) volume := by
    constructor
    · intro hf_int
      refine (hf_int.const_mul 2).mono' (hg_cont.aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
      rw [Real.norm_of_nonneg (hg_nonneg x)]
      have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
      have hnum : 0 ≤ Real.posLog ((m x)⁻¹) := Real.posLog_nonneg
      dsimp only [f, g]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · intro hg_int
      refine hg_int.mono' (hf_cont.continuousOn.aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
      rw [Real.norm_of_nonneg (hf_nonneg x)]
      have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
      exact div_le_div_of_nonneg_left Real.posLog_nonneg (by positivity) (by linarith)
  exact huniv_Ici0.trans (hIci0_Ici1.trans hIci1_fg)

private lemma iUnion_Ico_two_pow :
    (⋃ k : ℕ, Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) = Set.Ici (1 : ℝ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]
  constructor
  · rintro ⟨k, hk, _⟩; exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hk
  · intro hx
    have hex : ∃ k : ℕ, x < (2 : ℝ) ^ (k + 1) := by
      obtain ⟨k, hk⟩ := exists_nat_gt x
      refine ⟨k, hk.trans ?_⟩
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).trans
        (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
    classical
    let k := Nat.find hex
    refine ⟨k, ?_, Nat.find_spec hex⟩
    rcases eq_or_ne k 0 with hk0 | hk0
    · simpa [hk0] using hx
    · have hmin := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)
      push Not at hmin
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at hmin

private lemma pairwise_disjoint_Ico_two_pow :
    Pairwise fun i j : ℕ ↦
      Disjoint (Set.Ico ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)))
        (Set.Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))) := by
  intro i j hij
  rw [Set.disjoint_iff]
  rintro x ⟨hxi, hxj⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hlt
    linarith [hxi.2, hxj.1]
  · have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hgt
    linarith [hxj.2, hxi.1]

/-- For a function `m : ℝ → ℝ` that is positive, continuous, and antitone on `[0, ∞)`,
`posLog ((m x)⁻¹) / x ^ 2` is integrable on `[1, ∞)` if and only if the dyadic series
`∑ k, posLog ((m (2 ^ k))⁻¹) / 2 ^ k` converges. -/
theorem integrable_posLog_inv_div_sq_iff_summable_dyadic {m : ℝ → ℝ}
    (hm_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < m x)
    (hm_cont : ContinuousOn m (Set.Ici 0))
    (hm_anti : AntitoneOn m (Set.Ici 0)) :
    IntegrableOn (fun x ↦ Real.posLog ((m x)⁻¹) / x ^ 2) (Set.Ici 1) volume ↔
      Summable (fun k : ℕ ↦ Real.posLog ((m ((2 : ℝ) ^ k))⁻¹) / (2 : ℝ) ^ k) := by
  let φ : ℝ → ℝ := fun x ↦ Real.posLog ((m x)⁻¹)
  let g : ℝ → ℝ := fun x ↦ φ x / x ^ 2
  let I : ℕ → Set ℝ := fun k ↦ Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun _ ↦ Real.posLog_nonneg
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (hφ_nonneg x) (sq_nonneg x)
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := fun x hx y hy hxy ↦
    Real.posLog_le_posLog (by linarith [inv_pos.mpr (hm_pos x hx)])
      (inv_anti₀ (hm_pos y hy) (hm_anti hx hy hxy))
  have hg_int_piece : ∀ k : ℕ, IntegrableOn g (I k) volume := fun k ↦ by
    have hsub : Set.Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ⊆ Set.Ici 0 := fun x hx ↦
      (pow_nonneg zero_le_two k).trans hx.1
    have hcont_g : ContinuousOn g (Set.Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := by
      refine (Real.continuous_posLog.comp_continuousOn
        ((hm_cont.mono hsub).inv₀ fun x hx ↦ (hm_pos x (hsub hx)).ne')).div
        (continuous_pow 2).continuousOn ?_
      intro x hx; have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1; positivity
    exact hcont_g.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hI_meas : ∀ k : ℕ, volume.real (I k) = (2 : ℝ) ^ k := fun k ↦ by
    rw [Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (by
      have : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k])]
    ring
  have hlow : ∀ k : ℕ, (1 / 4 : ℝ) * (φ ((2 : ℝ) ^ k) / (2 : ℝ) ^ k) ≤ ∫ x in I k, g x := by
    intro k
    let c : ℝ := φ ((2 : ℝ) ^ k) / ((2 : ℝ) ^ (k + 1)) ^ 2
    have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (I k) volume :=
      integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)
    have hmono : ∫ x in I k, c ≤ ∫ x in I k, g x := by
      refine setIntegral_mono_on hc_int (hg_int_piece k) measurableSet_Ico fun x hx ↦ ?_
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      have hφ_le := hφ_mono (pow_nonneg zero_le_two k) hx_pos.le hx.1
      have hx2_le : x ^ 2 ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 := by nlinarith [hx.2]
      exact (div_le_div_of_nonneg_right hφ_le (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (hφ_nonneg x) (sq_pos_of_pos hx_pos) hx2_le)
    rw [setIntegral_const, smul_eq_mul, hI_meas k] at hmono
    refine le_trans ?_ hmono
    dsimp only [c]
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [show ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * ((2 : ℝ) ^ k) ^ 2 by ring]
    field_simp [h2k_ne]; ring_nf; exact le_rfl
  have hupp : ∀ k : ℕ,
      ∫ x in I k, g x ≤ 2 * (φ ((2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1)) := by
    intro k
    let c : ℝ := φ ((2 : ℝ) ^ (k + 1)) / ((2 : ℝ) ^ k) ^ 2
    have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (I k) volume :=
      integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)
    have hmono : ∫ x in I k, g x ≤ ∫ x in I k, c := by
      refine setIntegral_mono_on (hg_int_piece k) hc_int measurableSet_Ico fun x hx ↦ ?_
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hφ_le := hφ_mono (h2k_pos.le.trans hx.1) (pow_nonneg zero_le_two (k + 1)) hx.2.le
      have h2k2_le : ((2 : ℝ) ^ k) ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
      exact (div_le_div_of_nonneg_right hφ_le (sq_nonneg x)).trans
        (div_le_div_of_nonneg_left (hφ_nonneg _) (sq_pos_of_pos h2k_pos) h2k2_le)
    rw [setIntegral_const, smul_eq_mul, hI_meas k] at hmono
    refine hmono.trans ?_
    dsimp only [c]
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
    field_simp [h2k_ne]; ring_nf; exact le_rfl
  constructor
  · intro hg_int
    have hg_norm_int : IntegrableOn (fun x ↦ ‖g x‖) (⋃ k : ℕ, I k) volume := by
      rw [iUnion_Ico_two_pow]; exact hg_int.norm
    have hhasSum : HasSum (fun k : ℕ ↦ ∫ x in I k, ‖g x‖) (∫ x in ⋃ k : ℕ, I k, ‖g x‖) :=
      hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) pairwise_disjoint_Ico_two_pow hg_norm_int
    have hsum_pieces : Summable (fun k : ℕ ↦ ∫ x in I k, g x) :=
      hhasSum.summable.congr fun k ↦
        setIntegral_congr_fun measurableSet_Ico fun x _ ↦ Real.norm_of_nonneg (hg_nonneg x)
    have hsum_quarter : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (φ ((2 : ℝ) ^ k) / (2 : ℝ) ^ k)) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by norm_num) (div_nonneg (hφ_nonneg _)
        (pow_nonneg zero_le_two k))) hlow hsum_pieces
    simpa [mul_assoc] using hsum_quarter.mul_left 4
  · intro hsum
    have hsum_shift : Summable (fun k : ℕ ↦ 2 * (φ ((2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1))) :=
      ((summable_nat_add_iff 1).mpr hsum).mul_left 2
    have hnorm_sum : Summable (fun k : ℕ ↦ ∫ x in I k, ‖g x‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) hsum_shift
      rw [setIntegral_congr_fun measurableSet_Ico fun x _ ↦ Real.norm_of_nonneg (hg_nonneg x)]
      exact hupp k
    have hg_union : IntegrableOn g (⋃ k : ℕ, I k) volume :=
      integrableOn_iUnion_of_summable_integral_norm hg_int_piece hnorm_sum
    rwa [iUnion_Ico_two_pow] at hg_union

/-- If a positive continuous antitone function `m` on `[0, ∞)` has a divergent logarithmic integral
`∫_{[1, ∞)} posLog ((m x)⁻¹) / x ^ 2 dx = ∞`, then `m x → 0` as `x → ∞`. -/
theorem tendsto_zero_of_not_integrable_posLog_inv_div_sq {m : ℝ → ℝ}
    (hm_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < m x)
    (hm_cont : ContinuousOn m (Set.Ici 0))
    (hm_anti : AntitoneOn m (Set.Ici 0))
    (hnot : ¬ IntegrableOn (fun x ↦ Real.posLog ((m x)⁻¹) / x ^ 2) (Set.Ici 1) volume) :
    Tendsto m atTop (𝓝 0) := by
  by_contra hnt
  have hbd : ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, 0 ≤ x → ε ≤ m x := by
    by_contra! hall
    apply hnt
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨x₀, hx₀, hx₀_le⟩ := hall (δ / 2) (half_pos hδ)
    refine ⟨x₀, fun x hx ↦ ?_⟩
    have hx_nonneg : 0 ≤ x := hx₀.trans hx
    rw [Real.dist_eq, sub_zero, abs_of_pos (hm_pos x hx_nonneg)]
    linarith [hm_anti hx₀ hx_nonneg hx]
  obtain ⟨ε, hε_pos, hε_le⟩ := hbd
  have hpow : IntegrableOn (fun x : ℝ ↦ Real.posLog ε⁻¹ * x ^ (-2 : ℝ)) (Set.Ici 1) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  apply hnot
  refine hpow.mono' ?_ ?_
  · have hm_cont1 : ContinuousOn m (Set.Ici 1) := hm_cont.mono (Set.Ici_subset_Ici.mpr zero_le_one)
    refine ((Real.continuous_posLog.comp_continuousOn
      (hm_cont1.inv₀ fun x hx ↦ (hm_pos x (zero_le_one.trans hx)).ne')).div
      (continuous_pow 2).continuousOn ?_).aestronglyMeasurable measurableSet_Ici
    intro x (hx : 1 ≤ x); positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
    have hx_nonneg : 0 ≤ x := zero_le_one.trans hx
    rw [Real.norm_of_nonneg (div_nonneg Real.posLog_nonneg (sq_nonneg x))]
    have hlog_le := Real.posLog_le_posLog (by linarith [inv_pos.mpr (hm_pos x hx_nonneg)])
      (inv_anti₀ hε_pos (hε_le x hx_nonneg))
    rw [Real.rpow_neg hx_nonneg, Real.rpow_two, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hlog_le (by positivity)

end LogNegIntegrable

/-! ### Part 3: Quintic Hermite Step and Dyadic Smooth Interpolation -/

section QuinticHermite

/-- The smooth clamped quintic Hermite step function equal to `0` for `t ≤ 0`, `1` for `t ≥ 1`,
and `10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5` for `0 < t < 1`. -/
def quinticHermiteStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5

/-- Definitional equality for `Real.quinticHermiteStep`. -/
theorem quinticHermiteStep_def (t : ℝ) :
    quinticHermiteStep t =
      if t ≤ 0 then 0 else if 1 ≤ t then 1 else 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 := by
  rw [quinticHermiteStep]

/-- `Real.quinticHermiteStep t = 0` for `t ≤ 0`. -/
@[simp]
theorem quinticHermiteStep_of_nonpos {t : ℝ} (ht : t ≤ 0) : quinticHermiteStep t = 0 := by
  rw [quinticHermiteStep_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- `Real.quinticHermiteStep t = 1` for `1 ≤ t`. -/
@[simp]
theorem quinticHermiteStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : quinticHermiteStep t = 1 := by
  rw [quinticHermiteStep_def, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- Evaluation of `Real.quinticHermiteStep` at `0`. -/
theorem quinticHermiteStep_zero : quinticHermiteStep 0 = 0 := quinticHermiteStep_of_nonpos le_rfl

/-- Evaluation of `Real.quinticHermiteStep` at `1`. -/
theorem quinticHermiteStep_one : quinticHermiteStep 1 = 1 := quinticHermiteStep_of_one_le le_rfl

/-- On `[0, 1]`, `quinticHermiteStep t` equals `10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5`. -/
theorem quinticHermiteStep_eq_poly_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quinticHermiteStep t = 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · norm_num
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · norm_num
  rw [quinticHermiteStep_def, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_right_iff.mpr fun h ↦ by linarith]

private lemma mem_clamped_eq_of_Icc {g : ℝ → ℝ} {c : ℝ} (h0 : g 0 = 0) (h1 : g 1 = c)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (if x ≤ 0 then (0 : ℝ) else if 1 ≤ x then c else g x) = g x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0; · simp [h0]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · split_ifs <;> [linarith; exact h1.symm; linarith]
  · split_ifs <;> [linarith; linarith; rfl]

private lemma continuous_clamped {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) (h1 : g 1 = 0) :
    Continuous (fun t : ℝ ↦ if t ≤ 0 then 0 else if 1 ≤ t then 0 else g t) := by
  refine continuous_if (fun x hx ↦ ?_) continuousOn_const ?_
  · have hx0 : x = 0 := by
      have : x ∈ frontier (Set.Iic (0 : ℝ)) := hx
      simpa [frontier_Iic] using this
    subst hx0; simp [h0]
  · refine Continuous.continuousOn
      (continuous_if (fun x hx ↦ ?_) continuousOn_const hg.continuousOn)
    have hx1 : x = 1 := by
      have : x ∈ frontier (Set.Ici (1 : ℝ)) := hx
      simpa [frontier_Ici] using this
    subst hx1; exact h1.symm

private lemma hasDerivAt_clamped {g g' : ℝ → ℝ} {c : ℝ}
    (hderiv : ∀ t, HasDerivAt g (g' t) t) (hg0 : g 0 = 0) (hg1 : g 1 = c)
    (hg'0 : g' 0 = 0) (hg'1 : g' 1 = 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ if x ≤ 0 then 0 else if 1 ≤ x then c else g x)
      (if t ≤ 0 then 0 else if 1 ≤ t then 0 else g' t) t := by
  let F : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else if 1 ≤ x then c else g x
  change HasDerivAt F _ t
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hcongr : F =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem (Iio_mem_nhds ht0)
      fun x (hx : x < 0) ↦ by dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0.le h]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hcongr
  · have hleft : HasDerivWithinAt F 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
        (fun x (hx : x ≤ 0) ↦ by dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h])
        (by dsimp only [F]; simp)
    have hright : HasDerivWithinAt F 0 (Set.Ico 0 1) 0 :=
      ((hderiv 0).hasDerivWithinAt.congr_deriv hg'0).congr
        (fun x hx ↦ mem_clamped_eq_of_Icc hg0 hg1 ⟨hx.1, hx.2.le⟩)
        (mem_clamped_eq_of_Icc hg0 hg1 ⟨le_rfl, zero_le_one⟩)
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ico 0 1 = Set.Iio 1 := by
      ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ico, Set.mem_Iio]
      exact ⟨by rintro (h | h) <;> linarith, fun h ↦ by
        by_cases hx : x ≤ 0; · exact Or.inl hx
        exact Or.inr ⟨le_of_not_ge hx, h⟩⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hcomb := hleft.union hright; rw [hunion] at hcomb
    exact hcomb.hasDerivAt (Iio_mem_nhds zero_lt_one)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hcongr : F =ᶠ[𝓝 t] g := Filter.eventually_of_mem (Ioo_mem_nhds ht0 ht1)
        fun x hx ↦ mem_clamped_eq_of_Icc hg0 hg1 ⟨hx.1.le, hx.2.le⟩
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith]
      exact (hderiv t).congr_of_eventuallyEq hcongr
    · have hleft : HasDerivWithinAt F 0 (Set.Ioc 0 1) 1 :=
        ((hderiv 1).hasDerivWithinAt.congr_deriv hg'1).congr
          (fun x hx ↦ mem_clamped_eq_of_Icc hg0 hg1 ⟨hx.1.le, hx.2⟩)
          (mem_clamped_eq_of_Icc hg0 hg1 ⟨zero_le_one, le_rfl⟩)
      have hright : HasDerivWithinAt F 0 (Set.Ici 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) c).congr
          (fun x (hx : 1 ≤ x) ↦ by dsimp only [F]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
            ite_eq_left_iff.mpr fun h ↦ absurd hx h])
          (by dsimp only [F]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
            ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h])
      have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ici 1 = Set.Ioi 0 := by
        ext x; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ici, Set.mem_Ioi]
        exact ⟨by rintro (h | h) <;> linarith, fun h ↦ by
          by_cases hx : x ≤ 1; · exact Or.inl ⟨h, hx⟩
          exact Or.inr (le_of_not_ge hx)⟩
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      have hcomb := hleft.union hright; rw [hunion] at hcomb
      exact hcomb.hasDerivAt (Ioi_mem_nhds zero_lt_one)
    · have hcongr : F =ᶠ[𝓝 t] fun _ ↦ c := Filter.eventually_of_mem (Ioi_mem_nhds ht1)
        fun x (hx : 1 < x) ↦ by dsimp only [F]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
          ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_left_iff.mpr fun h ↦ absurd ht1.le h]
      exact (hasDerivAt_const t c).congr_of_eventuallyEq hcongr

private def quinticHermiteStepDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 30 * t ^ 2 * (1 - t) ^ 2

private def quinticHermiteStepDeriv2 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 60 * t * (1 - t) * (1 - 2 * t)

private lemma hasDerivAt_quinticPoly (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5)
      (30 * t ^ 2 * (1 - t) ^ 2) t := by
  have h1 := ((hasDerivAt_pow 3 t).const_mul (10 : ℝ))
  have h2 := ((hasDerivAt_pow 4 t).const_mul (15 : ℝ))
  have h3 := ((hasDerivAt_pow 5 t).const_mul (6 : ℝ))
  exact ((h1.sub h2).add h3).congr_deriv (by ring)

private lemma hasDerivAt_quinticDerivPoly (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 30 * x ^ 2 * (1 - x) ^ 2)
      (60 * t * (1 - t) * (1 - 2 * t)) t := by
  rw [show (fun x : ℝ ↦ 30 * x ^ 2 * (1 - x) ^ 2) =
    fun x : ℝ ↦ 30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4 from funext fun x ↦ by ring]
  have h1 := ((hasDerivAt_pow 2 t).const_mul (30 : ℝ))
  have h2 := ((hasDerivAt_pow 3 t).const_mul (60 : ℝ))
  have h3 := ((hasDerivAt_pow 4 t).const_mul (30 : ℝ))
  exact ((h1.sub h2).add h3).congr_deriv (by ring)

private lemma hasDerivAt_quinticHermiteStep (t : ℝ) :
    HasDerivAt quinticHermiteStep (quinticHermiteStepDeriv t) t := by
  change HasDerivAt (fun x ↦ if x ≤ 0 then 0 else if 1 ≤ x then 1 else
    10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5) _ t
  exact hasDerivAt_clamped hasDerivAt_quinticPoly
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

private lemma hasDerivAt_quinticHermiteStepDeriv (t : ℝ) :
    HasDerivAt quinticHermiteStepDeriv (quinticHermiteStepDeriv2 t) t := by
  change HasDerivAt (fun x ↦ if x ≤ 0 then 0 else if 1 ≤ x then 0 else
    30 * x ^ 2 * (1 - x) ^ 2) _ t
  exact hasDerivAt_clamped hasDerivAt_quinticDerivPoly
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

/-- `Real.quinticHermiteStep` is globally twice continuously differentiable on `ℝ`. -/
theorem contDiff_quinticHermiteStep : ContDiff ℝ 2 quinticHermiteStep := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_quinticHermiteStep t).differentiableAt,
    fun h ↦ absurd h (by simp), ?_⟩
  have hderiv_eq : deriv quinticHermiteStep = quinticHermiteStepDeriv :=
    funext fun t ↦ (hasDerivAt_quinticHermiteStep t).deriv
  rw [hderiv_eq, contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_quinticHermiteStepDeriv t).differentiableAt, ?_⟩
  have hderiv2_eq : deriv quinticHermiteStepDeriv = quinticHermiteStepDeriv2 :=
    funext fun t ↦ (hasDerivAt_quinticHermiteStepDeriv t).deriv
  rw [hderiv2_eq]
  exact continuous_clamped (by fun_prop) (by norm_num) (by norm_num)

/-- Exact formula for `deriv quinticHermiteStep`. -/
theorem deriv_quinticHermiteStep_eq (t : ℝ) :
    deriv quinticHermiteStep t =
      if t ≤ 0 then 0 else if 1 ≤ t then 0 else 30 * t ^ 2 * (1 - t) ^ 2 :=
  (hasDerivAt_quinticHermiteStep t).deriv

/-- Exact formula for `iteratedDeriv 2 quinticHermiteStep`. -/
theorem iteratedDeriv_two_quinticHermiteStep_eq (t : ℝ) :
    iteratedDeriv 2 quinticHermiteStep t =
      if t ≤ 0 then 0 else if 1 ≤ t then 0 else 60 * t * (1 - t) * (1 - 2 * t) := by
  rw [iteratedDeriv_eq_iterate]
  have h1 : deriv quinticHermiteStep = quinticHermiteStepDeriv :=
    funext fun x ↦ (hasDerivAt_quinticHermiteStep x).deriv
  change deriv (deriv quinticHermiteStep) t = _
  rw [h1]
  exact (hasDerivAt_quinticHermiteStepDeriv t).deriv

/-- `deriv quinticHermiteStep 0 = 0`. -/
@[simp] theorem deriv_quinticHermiteStep_zero : deriv quinticHermiteStep 0 = 0 := by
  simp [deriv_quinticHermiteStep_eq]

/-- `deriv quinticHermiteStep 1 = 0`. -/
@[simp] theorem deriv_quinticHermiteStep_one : deriv quinticHermiteStep 1 = 0 := by
  simp [deriv_quinticHermiteStep_eq]

/-- `iteratedDeriv 2 quinticHermiteStep 0 = 0`. -/
@[simp] theorem iteratedDeriv_two_quinticHermiteStep_zero :
    iteratedDeriv 2 quinticHermiteStep 0 = 0 := by
  simp [iteratedDeriv_two_quinticHermiteStep_eq]

/-- `iteratedDeriv 2 quinticHermiteStep 1 = 0`. -/
@[simp] theorem iteratedDeriv_two_quinticHermiteStep_one :
    iteratedDeriv 2 quinticHermiteStep 1 = 0 := by
  simp [iteratedDeriv_two_quinticHermiteStep_eq]

/-- `Real.quinticHermiteStep` is monotone on `ℝ`. -/
theorem monotone_quinticHermiteStep : Monotone quinticHermiteStep := by
  refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_quinticHermiteStep t).differentiableAt) ?_
  intro t; rw [deriv_quinticHermiteStep_eq]; split_ifs <;> positivity

/-- `Real.quinticHermiteStep` takes values in `[0, 1]`. -/
theorem quinticHermiteStep_mem_Icc (t : ℝ) : quinticHermiteStep t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · by_cases ht : t ≤ 0
    · rw [quinticHermiteStep_of_nonpos ht]
    · push Not at ht; simpa [quinticHermiteStep_zero] using monotone_quinticHermiteStep ht.le
  · by_cases ht : 1 ≤ t
    · rw [quinticHermiteStep_of_one_le ht]
    · push Not at ht; simpa [quinticHermiteStep_one] using monotone_quinticHermiteStep ht.le

/-- Global uniform derivative bound `|deriv quinticHermiteStep t| ≤ 15 / 8`. -/
theorem abs_deriv_quinticHermiteStep_le (t : ℝ) :
    |deriv quinticHermiteStep t| ≤ 15 / 8 := by
  rw [deriv_quinticHermiteStep_eq]
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    rw [abs_of_nonneg (by positivity)]
    have hquad : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hquad0 : 0 ≤ t * (1 - t) := mul_nonneg h0.le (by linarith)
    have hsq : (t * (1 - t)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    have heq : 30 * t ^ 2 * (1 - t) ^ 2 = 30 * (t * (1 - t)) ^ 2 := by ring
    linarith

/-- Global uniform second-derivative bound `|iteratedDeriv 2 quinticHermiteStep t| ≤ 60`. -/
theorem abs_iteratedDeriv_two_quinticHermiteStep_le (t : ℝ) :
    |iteratedDeriv 2 quinticHermiteStep t| ≤ 60 := by
  rw [iteratedDeriv_two_quinticHermiteStep_eq]
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith, h1.le⟩
    have h1t : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2t : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |60 * t * (1 - t) * (1 - 2 * t)|
        = 60 * |t| * |1 - t| * |1 - 2 * t| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60)]
      _ ≤ 60 * 1 * 1 * 1 := by gcongr
      _ = 60 := by norm_num

end QuinticHermite

section DyadicSmooth

private def dyadicGapA (n : ℕ) : ℝ := if n = 0 then 1 else 5 * (2 : ℝ) ^ n

private def dyadicGapB (n : ℕ) : ℝ := if n = 0 then 7 else 7 * (2 : ℝ) ^ n

private lemma dyadicGapA_lt_dyadicGapB (n : ℕ) : dyadicGapA n < dyadicGapB n := by
  dsimp only [dyadicGapA, dyadicGapB]
  split_ifs; · norm_num
  · have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith

private lemma dyadicGapB_lt_dyadicGapA_succ (n : ℕ) : dyadicGapB n < dyadicGapA (n + 1) := by
  rw [dyadicGapA, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
  dsimp only [dyadicGapB]
  split_ifs with hn
  · subst hn; norm_num
  · have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [pow_succ']; linarith

private lemma dyadicGapA_mono : StrictMono dyadicGapA :=
  strictMono_nat_of_lt_succ fun n ↦
    (dyadicGapA_lt_dyadicGapB n).trans (dyadicGapB_lt_dyadicGapA_succ n)

private lemma dyadicGapB_mono : StrictMono dyadicGapB :=
  strictMono_nat_of_lt_succ fun n ↦
    (dyadicGapB_lt_dyadicGapA_succ n).trans (dyadicGapA_lt_dyadicGapB (n + 1))

private lemma one_le_dyadicGapA (n : ℕ) : 1 ≤ dyadicGapA n := by
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num [dyadicGapA]
  · exact (by norm_num [dyadicGapA] : (1 : ℝ) ≤ dyadicGapA 0).trans
      (dyadicGapA_mono (Nat.pos_of_ne_zero hn)).le

private lemma dyadicGapB_sub_dyadicGapA (n : ℕ) :
    dyadicGapB n - dyadicGapA n = if n = 0 then 6 else (2 : ℝ) ^ (n + 1) := by
  dsimp only [dyadicGapA, dyadicGapB]
  split_ifs
  · norm_num
  · rw [pow_succ]; ring

private lemma exists_lt_dyadicGapA (x : ℝ) : ∃ N : ℕ, x < dyadicGapA N := by
  obtain ⟨k, hk⟩ := exists_nat_gt x
  refine ⟨k + 1, hk.trans ?_⟩
  have h1 : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).trans
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
  rw [dyadicGapA, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  linarith

private def dyadicStepTerm (v : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (v (n + 2) - v (n + 3)) *
    quinticHermiteStep ((x - dyadicGapA n) / (dyadicGapB n - dyadicGapA n))

private def dyadicSmoothPos (v : ℕ → ℝ) (x : ℝ) : ℝ :=
  v 2 - ∑' n : ℕ, dyadicStepTerm v n x

private lemma dyadicStepTerm_eq_zero_of_le {v : ℕ → ℝ} {n : ℕ} {x : ℝ}
    (hx : x ≤ dyadicGapA n) : dyadicStepTerm v n x = 0 := by
  have hlen : 0 < dyadicGapB n - dyadicGapA n := sub_pos.mpr (dyadicGapA_lt_dyadicGapB n)
  simp [dyadicStepTerm, quinticHermiteStep_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hlen.le)]

private lemma dyadicStepTerm_eq_diff_of_le {v : ℕ → ℝ} {n : ℕ} {x : ℝ}
    (hx : dyadicGapB n ≤ x) : dyadicStepTerm v n x = v (n + 2) - v (n + 3) := by
  have hlen : 0 < dyadicGapB n - dyadicGapA n := sub_pos.mpr (dyadicGapA_lt_dyadicGapB n)
  have hle : 1 ≤ (x - dyadicGapA n) / (dyadicGapB n - dyadicGapA n) := by
    rw [one_le_div hlen]; linarith
  simp [dyadicStepTerm, quinticHermiteStep_of_one_le hle]

private lemma sum_range_sub (v : ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range m, (v (n + 2) - v (n + 3)) = v 2 - v (m + 2) := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma dyadicSmoothPos_eq_sum (v : ℕ → ℝ) {N : ℕ} {x : ℝ}
    (hx : x ≤ dyadicGapA N) :
    dyadicSmoothPos v x = v 2 - ∑ n ∈ Finset.range N, dyadicStepTerm v n x := by
  dsimp only [dyadicSmoothPos]
  congr 1
  exact tsum_eq_sum fun n hn ↦ dyadicStepTerm_eq_zero_of_le
    (hx.trans (dyadicGapA_mono.monotone (not_lt.mp (by simpa using hn))))

private lemma dyadicSmoothPos_eq_of_le_one (v : ℕ → ℝ) {x : ℝ} (hx : x ≤ 1) :
    dyadicSmoothPos v x = v 2 := by
  rw [dyadicSmoothPos_eq_sum v (N := 0) (by simpa [dyadicGapA] using hx)]; simp

private lemma dyadicSmoothPos_eq_of_mem_dyadic (v : ℕ → ℝ) {k : ℕ} (hk : 3 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc ((2 : ℝ) ^ k - 2 ^ (k - 3)) ((2 : ℝ) ^ k + 2 ^ (k - 2))) :
    dyadicSmoothPos v x = v k := by
  have hupper : x ≤ dyadicGapA (k - 2) := by
    rw [dyadicGapA, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hk2 : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 2) := by
      conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
      ring
    linarith [hx.2]
  rw [dyadicSmoothPos_eq_sum v hupper]
  have hterms : ∀ n ∈ Finset.range (k - 2), dyadicStepTerm v n x = v (n + 2) - v (n + 3) := by
    intro n hn
    refine dyadicStepTerm_eq_diff_of_le ((dyadicGapB_mono.monotone
      (by simp at hn; omega : n ≤ k - 3)).trans (le_trans ?_ hx.1))
    by_cases hk3 : k = 3
    · subst hk3; norm_num [dyadicGapB]
    · rw [dyadicGapB, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      have hk3_pow : (2 : ℝ) ^ k = 8 * (2 : ℝ) ^ (k - 3) := by
        conv_lhs => rw [show k = (k - 3) + 3 by omega, pow_add]
        ring
      linarith
  rw [Finset.sum_congr rfl hterms, sum_range_sub, Nat.sub_add_cancel (by omega)]; ring

private lemma contDiff_dyadicStepTerm (v : ℕ → ℝ) (n : ℕ) :
    ContDiff ℝ 2 (dyadicStepTerm v n) :=
  contDiff_const.mul (contDiff_quinticHermiteStep.comp
    ((contDiff_id.sub contDiff_const).div_const _))

private lemma hasDerivAt_dyadicStepTerm (v : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (dyadicStepTerm v n)
      ((v (n + 2) - v (n + 3)) * (dyadicGapB n - dyadicGapA n)⁻¹ *
        deriv quinticHermiteStep ((x - dyadicGapA n) / (dyadicGapB n - dyadicGapA n))) x := by
  let L : ℝ := dyadicGapB n - dyadicGapA n
  have haff : HasDerivAt (fun y : ℝ ↦ (y - dyadicGapA n) / L) L⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id x).sub_const (dyadicGapA n)).div_const L
  have hcomp := ((hasDerivAt_quinticHermiteStep _).comp x haff).const_mul (v (n + 2) - v (n + 3))
  refine hcomp.congr_deriv ?_
  rw [(hasDerivAt_quinticHermiteStep _).deriv]; ring

private lemma hasDerivAt_deriv_dyadicStepTerm (v : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (dyadicStepTerm v n))
      ((v (n + 2) - v (n + 3)) * (dyadicGapB n - dyadicGapA n)⁻¹ ^ 2 *
        iteratedDeriv 2 quinticHermiteStep
          ((x - dyadicGapA n) / (dyadicGapB n - dyadicGapA n))) x := by
  let L : ℝ := dyadicGapB n - dyadicGapA n
  have hderiv_fun : deriv (dyadicStepTerm v n) = fun y ↦
      (v (n + 2) - v (n + 3)) * L⁻¹ * quinticHermiteStepDeriv ((y - dyadicGapA n) / L) := by
    ext y; rw [(hasDerivAt_dyadicStepTerm v n y).deriv, (hasDerivAt_quinticHermiteStep _).deriv]
  rw [hderiv_fun]
  have haff : HasDerivAt (fun y : ℝ ↦ (y - dyadicGapA n) / L) L⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id x).sub_const (dyadicGapA n)).div_const L
  have hcomp :=
    ((hasDerivAt_quinticHermiteStepDeriv _).comp x haff).const_mul ((v (n + 2) - v (n + 3)) * L⁻¹)
  refine hcomp.congr_deriv ?_
  rw [iteratedDeriv_two_quinticHermiteStep_eq, quinticHermiteStepDeriv2]; ring

private lemma not_mem_Ioo_gap_clamp {n : ℕ} {x : ℝ}
    (hx : x ∉ Set.Ioo (dyadicGapA n) (dyadicGapB n)) :
    (x - dyadicGapA n) / (dyadicGapB n - dyadicGapA n) ≤ 0 ∨
      1 ≤ (x - dyadicGapA n) / (dyadicGapB n - dyadicGapA n) := by
  have hlen : 0 < dyadicGapB n - dyadicGapA n := sub_pos.mpr (dyadicGapA_lt_dyadicGapB n)
  rcases le_or_gt x (dyadicGapA n) with hxA | hxA
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxA) hlen.le)
  · refine Or.inr ?_
    have hxB : dyadicGapB n ≤ x := by by_contra hlt; exact hx ⟨hxA, not_le.mp hlt⟩
    rw [one_le_div hlen]; linarith

private lemma deriv_dyadicStepTerm_eq_zero_of_not_mem_Ioo (v : ℕ → ℝ) {n : ℕ} {x : ℝ}
    (hx : x ∉ Set.Ioo (dyadicGapA n) (dyadicGapB n)) :
    deriv (dyadicStepTerm v n) x = 0 := by
  rw [(hasDerivAt_dyadicStepTerm v n x).deriv, deriv_quinticHermiteStep_eq]
  rcases not_mem_Ioo_gap_clamp hx with hle | hle
  · simp [hle]
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_left_iff.mpr fun h ↦ (h hle).elim,
      mul_zero]

private lemma iteratedDeriv_two_dyadicStepTerm_eq_zero_of_not_mem_Ioo (v : ℕ → ℝ) {n : ℕ} {x : ℝ}
    (hx : x ∉ Set.Ioo (dyadicGapA n) (dyadicGapB n)) :
    iteratedDeriv 2 (dyadicStepTerm v n) x = 0 := by
  rw [iteratedDeriv_eq_iterate]
  change deriv (deriv (dyadicStepTerm v n)) x = 0
  rw [(hasDerivAt_deriv_dyadicStepTerm v n x).deriv, iteratedDeriv_two_quinticHermiteStep_eq]
  rcases not_mem_Ioo_gap_clamp hx with hle | hle
  · simp [hle]
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_left_iff.mpr fun h ↦ (h hle).elim,
      mul_zero]

private lemma contDiff_dyadicSmoothPos (v : ℕ → ℝ) : ContDiff ℝ 2 (dyadicSmoothPos v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨N, hxN⟩ := exists_lt_dyadicGapA x
  have hfin : ContDiff ℝ 2 (fun y ↦ v 2 - ∑ n ∈ Finset.range N, dyadicStepTerm v n y) :=
    contDiff_const.sub (ContDiff.sum fun n _ ↦ contDiff_dyadicStepTerm v n)
  refine hfin.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hxN] with y hy
  exact dyadicSmoothPos_eq_sum v (le_of_lt hy)

private lemma deriv_dyadicSmoothPos_eq (v : ℕ → ℝ) {N : ℕ} {x : ℝ} (hx : x < dyadicGapA N) :
    deriv (dyadicSmoothPos v) x = - ∑ n ∈ Finset.range N, deriv (dyadicStepTerm v n) x := by
  have heq : dyadicSmoothPos v =ᶠ[𝓝 x]
      fun y ↦ v 2 - ∑ n ∈ Finset.range N, dyadicStepTerm v n y :=
    Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ dyadicSmoothPos_eq_sum v (le_of_lt hy)
  rw [heq.deriv_eq]
  have hsum := HasDerivAt.sum fun n (_ : n ∈ Finset.range N) ↦
    (hasDerivAt_dyadicStepTerm v n x).congr_deriv (hasDerivAt_dyadicStepTerm v n x).deriv.symm
  have hsum' : HasDerivAt (fun y ↦ ∑ n ∈ Finset.range N, dyadicStepTerm v n y)
      (∑ n ∈ Finset.range N, deriv (dyadicStepTerm v n) x) x := by
    rwa [show (fun y ↦ ∑ n ∈ Finset.range N, dyadicStepTerm v n y) =
      ∑ n ∈ Finset.range N, dyadicStepTerm v n from funext fun y ↦ (Finset.sum_apply y _ _).symm]
  exact ((hasDerivAt_const x (v 2)).sub hsum').congr_deriv (by ring) |>.deriv

private lemma iteratedDeriv_two_dyadicSmoothPos_eq (v : ℕ → ℝ) {N : ℕ} {x : ℝ}
    (hx : x < dyadicGapA N) :
    iteratedDeriv 2 (dyadicSmoothPos v) x =
      - ∑ n ∈ Finset.range N, iteratedDeriv 2 (dyadicStepTerm v n) x := by
  have heq : dyadicSmoothPos v =ᶠ[𝓝 x]
      fun y ↦ v 2 - ∑ n ∈ Finset.range N, dyadicStepTerm v n y :=
    Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ dyadicSmoothPos_eq_sum v (le_of_lt hy)
  rw [heq.iteratedDeriv_eq 2, iteratedDeriv_eq_iterate]
  have hderiv_fn : deriv (fun y ↦ v 2 - ∑ n ∈ Finset.range N, dyadicStepTerm v n y) =
      fun y ↦ - ∑ n ∈ Finset.range N, deriv (dyadicStepTerm v n) y := by
    ext y
    have hsum := HasDerivAt.sum fun n (_ : n ∈ Finset.range N) ↦
      (hasDerivAt_dyadicStepTerm v n y).congr_deriv (hasDerivAt_dyadicStepTerm v n y).deriv.symm
    have hsum' : HasDerivAt (fun z ↦ ∑ n ∈ Finset.range N, dyadicStepTerm v n z)
        (∑ n ∈ Finset.range N, deriv (dyadicStepTerm v n) y) y := by
      rwa [show (fun z ↦ ∑ n ∈ Finset.range N, dyadicStepTerm v n z) =
        ∑ n ∈ Finset.range N, dyadicStepTerm v n from
          funext fun z ↦ (Finset.sum_apply z _ _).symm]
    exact ((hasDerivAt_const y (v 2)).sub hsum').congr_deriv (by ring) |>.deriv
  change deriv (deriv (fun y ↦ v 2 - ∑ n ∈ Finset.range N, dyadicStepTerm v n y)) x = _
  rw [hderiv_fn]
  have hsum2 := HasDerivAt.sum fun n (_ : n ∈ Finset.range N) ↦ by
    have hd := hasDerivAt_deriv_dyadicStepTerm v n x
    have hiter : iteratedDeriv 2 (dyadicStepTerm v n) x =
        deriv (deriv (dyadicStepTerm v n)) x := by rw [iteratedDeriv_eq_iterate]; rfl
    exact hd.congr_deriv (hiter.trans hd.deriv).symm
  have hsum2' : HasDerivAt (fun y ↦ ∑ n ∈ Finset.range N, deriv (dyadicStepTerm v n) y)
      (∑ n ∈ Finset.range N, iteratedDeriv 2 (dyadicStepTerm v n) x) x := by
    rwa [show (fun y ↦ ∑ n ∈ Finset.range N, deriv (dyadicStepTerm v n) y) =
      ∑ n ∈ Finset.range N, deriv (dyadicStepTerm v n) from
        funext fun y ↦ (Finset.sum_apply y _ _).symm]
  exact hsum2'.neg.deriv

private lemma antitone_dyadicSmoothPos {v : ℕ → ℝ} (hv_anti : Antitone v) :
    Antitone (dyadicSmoothPos v) := by
  refine antitone_of_deriv_nonpos (fun x ↦ (contDiff_dyadicSmoothPos v).differentiable
    (by norm_num) x) fun x ↦ ?_
  obtain ⟨N, hxN⟩ := exists_lt_dyadicGapA x
  rw [deriv_dyadicSmoothPos_eq v hxN]
  refine neg_nonpos.mpr (Finset.sum_nonneg fun n _ ↦ ?_)
  rw [(hasDerivAt_dyadicStepTerm v n x).deriv]
  refine mul_nonneg (mul_nonneg (sub_nonneg.mpr (hv_anti (by omega)))
    (inv_nonneg.mpr (sub_pos.mpr (dyadicGapA_lt_dyadicGapB n)).le)) ?_
  rw [deriv_quinticHermiteStep_eq]; split_ifs <;> positivity

private lemma dyadicSmoothPos_pos {v : ℕ → ℝ} (hv_pos : ∀ k, 0 < v k) (hv_anti : Antitone v)
    (x : ℝ) : 0 < dyadicSmoothPos v x := by
  obtain ⟨N, hxN⟩ := exists_lt_dyadicGapA x
  rw [dyadicSmoothPos_eq_sum v (le_of_lt hxN)]
  have hle : ∑ n ∈ Finset.range N, dyadicStepTerm v n x ≤ v 2 - v (N + 2) := by
    have hterm : ∀ n ∈ Finset.range N, dyadicStepTerm v n x ≤ v (n + 2) - v (n + 3) := fun n _ ↦ by
      have hdiff : 0 ≤ v (n + 2) - v (n + 3) := sub_nonneg.mpr (hv_anti (by omega))
      simpa [dyadicStepTerm] using mul_le_of_le_one_right hdiff
        (quinticHermiteStep_mem_Icc ((x - dyadicGapA n) / (dyadicGapB n - dyadicGapA n))).2
    exact (Finset.sum_le_sum hterm).trans_eq (sum_range_sub v N)
  linarith [hv_pos (N + 2)]

/-- Smooth even dyadic interpolation `Real.dyadicSmooth v` associated with a sequence
`v : ℕ → ℝ`: it equals `v 2` on `[-1, 1]` and `v k` on `[2 ^ k - 2 ^ (k - 3), 2 ^ k + 2 ^ (k - 2)]`
for all `k ≥ 3`, transitioning via `Real.quinticHermiteStep` across the gaps. -/
def dyadicSmooth (v : ℕ → ℝ) (x : ℝ) : ℝ := dyadicSmoothPos v |x|

/-- `Real.dyadicSmooth v` is an even function. -/
@[simp]
theorem dyadicSmooth_neg (v : ℕ → ℝ) (x : ℝ) : dyadicSmooth v (-x) = dyadicSmooth v x := by
  rw [dyadicSmooth, dyadicSmooth, abs_neg]

/-- `Real.dyadicSmooth v` satisfies `Function.Even`. -/
theorem dyadicSmooth_even (v : ℕ → ℝ) : Function.Even (dyadicSmooth v) := dyadicSmooth_neg v

/-- `Real.dyadicSmooth v` equals `v 2` on `[-1, 1]`. -/
theorem dyadicSmooth_eq_of_abs_le_one {v : ℕ → ℝ} {x : ℝ} (hx : |x| ≤ 1) :
    dyadicSmooth v x = v 2 := by
  rw [dyadicSmooth]; exact dyadicSmoothPos_eq_of_le_one v hx

/-- Evaluation of `Real.dyadicSmooth v` at `0`. -/
@[simp]
theorem dyadicSmooth_zero (v : ℕ → ℝ) : dyadicSmooth v 0 = v 2 :=
  dyadicSmooth_eq_of_abs_le_one (by norm_num)

/-- `Real.dyadicSmooth v` equals `v k` on `[2 ^ k - 2 ^ (k - 3), 2 ^ k + 2 ^ (k - 2)]` for
`k ≥ 3`. -/
theorem dyadicSmooth_eq_of_mem_dyadic {v : ℕ → ℝ} {k : ℕ} (hk : 3 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc ((2 : ℝ) ^ k - 2 ^ (k - 3)) ((2 : ℝ) ^ k + 2 ^ (k - 2))) :
    dyadicSmooth v x = v k := by
  have hx0 : 0 ≤ x := by
    linarith [hx.1, pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k - 3 ≤ k)]
  rw [dyadicSmooth, abs_of_nonneg hx0]
  exact dyadicSmoothPos_eq_of_mem_dyadic v hk hx

/-- For `k ≥ 3`, `Real.dyadicSmooth v ((2 : ℝ) ^ k) = v k`. -/
theorem dyadicSmooth_two_pow {v : ℕ → ℝ} {k : ℕ} (hk : 3 ≤ k) :
    dyadicSmooth v ((2 : ℝ) ^ k) = v k :=
  dyadicSmooth_eq_of_mem_dyadic hk
    ⟨by linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (k - 3)],
      by linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (k - 2)]⟩

private lemma dyadicSmooth_of_nonneg (v : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    dyadicSmooth v x = dyadicSmoothPos v x := by
  rw [dyadicSmooth, abs_of_nonneg hx]

/-- `Real.dyadicSmooth v` is everywhere strictly positive when `v` is positive and antitone. -/
theorem dyadicSmooth_pos {v : ℕ → ℝ} (hv_pos : ∀ k, 0 < v k) (hv_anti : Antitone v) (x : ℝ) :
    0 < dyadicSmooth v x := by
  rw [dyadicSmooth]; exact dyadicSmoothPos_pos hv_pos hv_anti |x|

/-- `Real.dyadicSmooth v` is antitone on `[0, ∞)` when `v` is antitone. -/
theorem antitoneOn_dyadicSmooth {v : ℕ → ℝ} (hv_anti : Antitone v) :
    AntitoneOn (dyadicSmooth v) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [dyadicSmooth_of_nonneg v hx, dyadicSmooth_of_nonneg v hy]
  exact antitone_dyadicSmoothPos hv_anti hxy

/-- `Real.dyadicSmooth v` is globally twice continuously differentiable on `ℝ`. -/
theorem contDiff_dyadicSmooth (v : ℕ → ℝ) : ContDiff ℝ 2 (dyadicSmooth v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge (-1 : ℝ) x with hx | hx
  · refine (contDiff_dyadicSmoothPos v).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rcases le_or_gt 0 y with hy0 | hy0
    · exact dyadicSmooth_of_nonneg v hy0
    · rw [dyadicSmooth_eq_of_abs_le_one (abs_le.mpr ⟨by linarith [mem_Ioi.mp hy], by linarith⟩),
        dyadicSmoothPos_eq_of_le_one v (by linarith)]
  · have hneg : ContDiff ℝ 2 (fun y : ℝ ↦ dyadicSmoothPos v (-y)) :=
      (contDiff_dyadicSmoothPos v).comp contDiff_neg
    refine hneg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (by linarith : x < 1)] with y hy
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [dyadicSmooth, abs_of_nonpos hy0]
    · rw [dyadicSmooth_eq_of_abs_le_one (abs_le.mpr ⟨by linarith, by linarith [mem_Iio.mp hy]⟩),
        dyadicSmoothPos_eq_of_le_one v (by linarith)]

private lemma pairwise_disjoint_Ioo_gap :
    Pairwise fun i j : ℕ ↦
      Disjoint (Set.Ioo (dyadicGapA i) (dyadicGapB i)) (Set.Ioo (dyadicGapA j) (dyadicGapB j)) := by
  intro i j hij
  rw [Set.disjoint_iff]
  rintro x ⟨hxi, hxj⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle := (dyadicGapB_lt_dyadicGapA_succ i).le.trans (dyadicGapA_mono.monotone hlt)
    linarith [hxi.2, hxj.1]
  · have hle := (dyadicGapB_lt_dyadicGapA_succ j).le.trans (dyadicGapA_mono.monotone hgt)
    linarith [hxj.2, hxi.1]

private lemma sum_eq_single_or_zero_of_Ioo_gap {f : ℕ → ℝ → ℝ} {t : ℝ} {M N : ℕ}
    (ht : dyadicGapB M < t)
    (hzero : ∀ j, t ∉ Set.Ioo (dyadicGapA j) (dyadicGapB j) → f j t = 0) :
    (∑ j ∈ Finset.range N, f j t = 0) ∨
      ∃ n, M < n ∧ t ∈ Set.Ioo (dyadicGapA n) (dyadicGapB n) ∧
        ∑ j ∈ Finset.range N, f j t = f n t := by
  by_cases hex : ∃ n ∈ Finset.range N, t ∈ Set.Ioo (dyadicGapA n) (dyadicGapB n)
  · obtain ⟨n, hnN, htn⟩ := hex
    have hMn : M < n := by
      by_contra hle; push Not at hle; linarith [htn.2, dyadicGapB_mono.monotone hle]
    refine Or.inr ⟨n, hMn, htn, ?_⟩
    rw [← Finset.add_sum_erase _ _ hnN]
    have hrest : ∑ j ∈ (Finset.range N).erase n, f j t = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hzero j fun htj ↦
        (pairwise_disjoint_Ioo_gap (Finset.ne_of_mem_erase hj)).notMem_of_mem_left htj htn
    rw [hrest, add_zero]
  · push Not at hex
    exact Or.inl (Finset.sum_eq_zero fun n hn ↦ hzero n (hex n hn))

private lemma dyadicGap_active_bounds {v : ℕ → ℝ} (hv_pos : ∀ k, 0 < v k) (hv_anti : Antitone v)
    {M n : ℕ} (hM : 1 ≤ M) (hMn : M < n) {t : ℝ}
    (htn : t ∈ Set.Ioo (dyadicGapA n) (dyadicGapB n)) :
    dyadicGapB n - dyadicGapA n = (2 : ℝ) ^ (n + 1) ∧ t < 7 * (2 : ℝ) ^ n ∧ 0 ≤ t ∧
      0 ≤ v (n + 2) - v (n + 3) ∧ v (n + 2) - v (n + 3) ≤ v (M + 2) := by
  refine ⟨?_, ?_, zero_le_one.trans ((one_le_dyadicGapA n).trans htn.1.le),
      sub_nonneg.mpr (hv_anti (by omega)), ?_⟩
  · rw [dyadicGapB_sub_dyadicGapA, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  · have hB := htn.2
    dsimp only [dyadicGapB] at hB
    rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hB
  · have h1 : v (n + 2) ≤ v (M + 2) := hv_anti (by omega)
    linarith [hv_pos (n + 3)]

private lemma abs_mul_deriv_dyadicSmoothPos_le {v : ℕ → ℝ} (hv_pos : ∀ k, 0 < v k)
    (hv_anti : Antitone v) {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : dyadicGapB M < t) :
    |t * deriv (dyadicSmoothPos v) t| ≤ 7 * v (M + 2) := by
  obtain ⟨N, htN⟩ := exists_lt_dyadicGapA t
  rw [deriv_dyadicSmoothPos_eq v htN]
  rcases sum_eq_single_or_zero_of_Ioo_gap (N := N) ht
      (fun j hj ↦ deriv_dyadicStepTerm_eq_zero_of_not_mem_Ioo v hj) with h0 | ⟨n, hMn, htn, hsum⟩
  · rw [h0, neg_zero, mul_zero, abs_zero]; exact mul_nonneg (by norm_num) (hv_pos (M + 2)).le
  · rw [hsum, mul_neg, abs_neg, abs_mul]
    obtain ⟨hlen_eq, ht_lt, ht_pos, hdiff_nonneg, hdiff_le⟩ :=
      dyadicGap_active_bounds hv_pos hv_anti hM hMn htn
    have hderiv_abs :
        |deriv (dyadicStepTerm v n) t| ≤ v (M + 2) * ((2 : ℝ) ^ (n + 1))⁻¹ * (15 / 8) := by
      rw [(hasDerivAt_dyadicStepTerm v n t).deriv, hlen_eq, abs_mul, abs_mul,
        abs_of_nonneg hdiff_nonneg,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg zero_le_two (n + 1)))]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hdiff_le (by positivity))
        (abs_deriv_quinticHermiteStep_le _) (abs_nonneg _)
        (mul_nonneg (hv_pos (M + 2)).le (by positivity))
    calc |t| * |deriv (dyadicStepTerm v n) t|
        ≤ (7 * (2 : ℝ) ^ n) * (v (M + 2) * ((2 : ℝ) ^ (n + 1))⁻¹ * (15 / 8)) := by
          rw [abs_of_nonneg ht_pos]
          exact mul_le_mul ht_lt.le hderiv_abs (abs_nonneg _) (by positivity)
      _ = (105 / 16 : ℝ) * v (M + 2) := by
          have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
          rw [pow_succ']; field_simp [h2n_ne]; ring
      _ ≤ 7 * v (M + 2) := by linarith [hv_pos (M + 2)]

private lemma sq_mul_abs_iteratedDeriv_two_dyadicSmoothPos_le {v : ℕ → ℝ} (hv_pos : ∀ k, 0 < v k)
    (hv_anti : Antitone v) {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : dyadicGapB M < t) :
    t ^ 2 * |iteratedDeriv 2 (dyadicSmoothPos v) t| ≤ 735 * v (M + 2) := by
  obtain ⟨N, htN⟩ := exists_lt_dyadicGapA t
  rw [iteratedDeriv_two_dyadicSmoothPos_eq v htN]
  rcases sum_eq_single_or_zero_of_Ioo_gap (N := N) ht
      (fun j hj ↦ iteratedDeriv_two_dyadicStepTerm_eq_zero_of_not_mem_Ioo v hj) with
      h0 | ⟨n, hMn, htn, hsum⟩
  · rw [h0, neg_zero, abs_zero, mul_zero]; exact mul_nonneg (by norm_num) (hv_pos (M + 2)).le
  · rw [hsum, abs_neg, iteratedDeriv_eq_iterate]
    change t ^ 2 * |deriv (deriv (dyadicStepTerm v n)) t| ≤ 735 * v (M + 2)
    rw [(hasDerivAt_deriv_dyadicStepTerm v n t).deriv]
    obtain ⟨hlen_eq, ht_lt, ht_pos, hdiff_nonneg, hdiff_le⟩ :=
      dyadicGap_active_bounds hv_pos hv_anti hM hMn htn
    have ht2_le : t ^ 2 ≤ (7 * (2 : ℝ) ^ n) ^ 2 := by nlinarith
    have hderiv2_abs :
        |(v (n + 2) - v (n + 3)) * (dyadicGapB n - dyadicGapA n)⁻¹ ^ 2 *
          iteratedDeriv 2 quinticHermiteStep
            ((t - dyadicGapA n) / (dyadicGapB n - dyadicGapA n))| ≤
          v (M + 2) * ((2 : ℝ) ^ (n + 1))⁻¹ ^ 2 * 60 := by
      rw [hlen_eq, abs_mul, abs_mul, abs_of_nonneg hdiff_nonneg,
        abs_of_nonneg (sq_nonneg ((2 : ℝ) ^ (n + 1))⁻¹)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hdiff_le (by positivity))
        (abs_iteratedDeriv_two_quinticHermiteStep_le _) (abs_nonneg _)
        (mul_nonneg (hv_pos (M + 2)).le (by positivity))
    calc t ^ 2 * |(v (n + 2) - v (n + 3)) * (dyadicGapB n - dyadicGapA n)⁻¹ ^ 2 *
            iteratedDeriv 2 quinticHermiteStep
              ((t - dyadicGapA n) / (dyadicGapB n - dyadicGapA n))|
        ≤ (7 * (2 : ℝ) ^ n) ^ 2 * (v (M + 2) * ((2 : ℝ) ^ (n + 1))⁻¹ ^ 2 * 60) :=
          mul_le_mul ht2_le hderiv2_abs (abs_nonneg _) (by positivity)
      _ = 735 * v (M + 2) := by
          have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
          rw [pow_succ']; field_simp [h2n_ne]; ring

private lemma tendsto_cocompact_of_abs {f : ℝ → ℝ}
    (hf : ∀ ε > 0, ∃ R : ℝ, ∀ x : ℝ, R < |x| → |f x| < ε) :
    Tendsto f (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := hf ε hε
  refine Filter.mem_cocompact.mpr ⟨Set.Icc (-R) R, isCompact_Icc, fun x hx ↦ ?_⟩
  have hgt : R < |x| := by by_contra hle; exact hx (abs_le.mp (not_lt.mp hle))
  simpa [Real.dist_eq] using hR x hgt

private lemma deriv_dyadicSmooth_eq_pos (v : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (dyadicSmooth v) x = deriv (dyadicSmoothPos v) x := by
  have heq : dyadicSmooth v =ᶠ[𝓝 x] dyadicSmoothPos v :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ hy ↦ dyadicSmooth_of_nonneg v (le_of_lt hy)
  exact heq.deriv_eq

private lemma deriv_dyadicSmooth_eq_neg (v : ℕ → ℝ) {x : ℝ} (hx : x < 0) :
    deriv (dyadicSmooth v) x = -deriv (dyadicSmoothPos v) (-x) := by
  have heq : dyadicSmooth v =ᶠ[𝓝 x] fun y ↦ dyadicSmoothPos v (-y) :=
    Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ by
      rw [dyadicSmooth, abs_of_nonpos (le_of_lt hy)]
  rw [heq.deriv_eq]
  have hd : HasDerivAt (dyadicSmoothPos v) (deriv (dyadicSmoothPos v) (-x)) (-x) :=
    ((contDiff_dyadicSmoothPos v).differentiable (by norm_num) (-x)).hasDerivAt
  exact ((hd.comp x (hasDerivAt_neg x)).deriv).trans (by ring)

private lemma iteratedDeriv_two_dyadicSmooth_eq_pos (v : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (dyadicSmooth v) x = iteratedDeriv 2 (dyadicSmoothPos v) x := by
  have heq : dyadicSmooth v =ᶠ[𝓝 x] dyadicSmoothPos v :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ hy ↦ dyadicSmooth_of_nonneg v (le_of_lt hy)
  exact heq.iteratedDeriv_eq 2

private lemma iteratedDeriv_two_dyadicSmooth_eq_neg (v : ℕ → ℝ) {x : ℝ} (hx : x < 0) :
    iteratedDeriv 2 (dyadicSmooth v) x = iteratedDeriv 2 (dyadicSmoothPos v) (-x) := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
  have heq : deriv (dyadicSmooth v) =ᶠ[𝓝 x] fun y ↦ -deriv (dyadicSmoothPos v) (-y) :=
    Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ deriv_dyadicSmooth_eq_neg v hy
  change deriv (deriv (dyadicSmooth v)) x = deriv (deriv (dyadicSmoothPos v)) (-x)
  rw [heq.deriv_eq]
  have hdiff : DifferentiableAt ℝ (deriv (dyadicSmoothPos v)) (-x) :=
    (contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ ((1 : ℕ∞ω) + 1) (dyadicSmoothPos v) from
        contDiff_dyadicSmoothPos v)).2.2.differentiable (by norm_num) (-x)
  exact (((hdiff.hasDerivAt.comp x (hasDerivAt_neg x)).neg).deriv).trans (by ring)

/-- Any strictly positive antitone sequence `v : ℕ → ℝ` converging to `0` produces a tame smooth
dyadic interpolation `Real.dyadicSmooth v`. -/
theorem isTame_dyadicSmooth {v : ℕ → ℝ} (hv_pos : ∀ k, 0 < v k) (hv_anti : Antitone v)
    (hv_tendsto : Tendsto v atTop (𝓝 0)) :
    IsTame (dyadicSmooth v) := by
  refine ⟨dyadicSmooth_even v, dyadicSmooth_pos hv_pos hv_anti,
    antitoneOn_dyadicSmooth hv_anti, contDiff_dyadicSmooth v, ?_, ?_, ?_, ?_, ?_⟩
  · refine tendsto_cocompact_of_abs fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hv_tendsto) ε hε
    let k : ℕ := max 3 K
    refine ⟨(2 : ℝ) ^ k, fun x hx ↦ ?_⟩
    have hmem : (2 : ℝ) ^ k ∈
        Set.Icc ((2 : ℝ) ^ k - 2 ^ (k - 3)) ((2 : ℝ) ^ k + 2 ^ (k - 2)) :=
      ⟨by linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (k - 3)],
        by linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (k - 2)]⟩
    have hle : dyadicSmooth v x ≤ v k := by
      rw [dyadicSmooth, ← dyadicSmoothPos_eq_of_mem_dyadic v (le_max_left 3 K) hmem]
      exact antitone_dyadicSmoothPos hv_anti hx.le
    have hvk : v k < ε := by
      simpa [Real.dist_eq, abs_of_pos (hv_pos k)] using hK k (le_max_right 3 K)
    rw [abs_of_pos (dyadicSmooth_pos hv_pos hv_anti x)]
    exact hle.trans_lt hvk
  · refine tendsto_cocompact_of_abs fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hv_tendsto) (ε / 8) (by positivity)
    let M : ℕ := max 1 K
    refine ⟨dyadicGapB M, fun x hx ↦ ?_⟩
    have hx_pos : 0 < |x| := (by norm_num [dyadicGapB] : (0 : ℝ) < dyadicGapB 0).trans_le
      ((dyadicGapB_mono.monotone (Nat.zero_le M)).trans hx.le)
    have hsym : |x * deriv (dyadicSmooth v) x| = abs (|x| * deriv (dyadicSmoothPos v) |x|) := by
      rcases lt_or_gt_of_ne (abs_pos.mp hx_pos) with hxlt | hxgt
      · rw [abs_of_neg hxlt, deriv_dyadicSmooth_eq_neg v hxlt, mul_neg, abs_neg, neg_mul, abs_neg]
      · rw [abs_of_pos hxgt, deriv_dyadicSmooth_eq_pos v hxgt]
    rw [abs_abs, hsym]
    have hbound := abs_mul_deriv_dyadicSmoothPos_le hv_pos hv_anti (le_max_left 1 K) hx
    have hvM : v (M + 2) < ε / 8 := by
      simpa [Real.dist_eq, abs_of_pos (hv_pos (M + 2))] using
        hK (M + 2) ((le_max_right 1 K).trans (Nat.le_add_right M 2))
    linarith
  · refine tendsto_cocompact_of_abs fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hv_tendsto) (ε / 736) (by positivity)
    let M : ℕ := max 1 K
    refine ⟨dyadicGapB M, fun x hx ↦ ?_⟩
    have hx_pos : 0 < |x| := (by norm_num [dyadicGapB] : (0 : ℝ) < dyadicGapB 0).trans_le
      ((dyadicGapB_mono.monotone (Nat.zero_le M)).trans hx.le)
    have hsym : x ^ 2 * |iteratedDeriv 2 (dyadicSmooth v) x| =
        |x| ^ 2 * abs (iteratedDeriv 2 (dyadicSmoothPos v) |x|) := by
      rcases lt_or_gt_of_ne (abs_pos.mp hx_pos) with hxlt | hxgt
      · rw [abs_of_neg hxlt, iteratedDeriv_two_dyadicSmooth_eq_neg v hxlt, neg_sq]
      · rw [abs_of_pos hxgt, iteratedDeriv_two_dyadicSmooth_eq_pos v hxgt]
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg x) (abs_nonneg _)), hsym]
    have hbound := sq_mul_abs_iteratedDeriv_two_dyadicSmoothPos_le hv_pos hv_anti
      (le_max_left 1 K) hx
    have hvM : v (M + 2) < ε / 736 := by
      simpa [Real.dist_eq, abs_of_pos (hv_pos (M + 2))] using
        hK (M + 2) ((le_max_right 1 K).trans (Nat.le_add_right M 2))
    linarith
  · intro x hx; rw [dyadicSmooth_zero, dyadicSmooth_eq_of_abs_le_one (abs_le.mpr hx)]
  · intro k hk x hx; rw [dyadicSmooth_eq_of_mem_dyadic hk hx, dyadicSmooth_two_pow hk]

/-- Concrete positive tame witness `Real.dyadicSmooth (fun k ↦ (2 : ℝ)⁻¹ ^ (k + 3))`. -/
def tameWitness : ℝ → ℝ := dyadicSmooth (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 3))

/-- `Real.tameWitness` is a concrete tame function. -/
theorem isTame_tameWitness : IsTame tameWitness := by
  refine isTame_dyadicSmooth (fun k ↦ pow_pos (by norm_num) _) ?_ ?_
  · intro i j hij
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hij 3)
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 3)

end DyadicSmooth

/-! ### Part 4: Existence of Tame Minorants and Majorants -/

section MinorantMajorant

private lemma linear_add_three_le_four_mul_pow (k : ℕ) : (k : ℝ) + 3 ≤ 4 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ']; linarith

private lemma summable_posLog_two_pow_add_div (c : ℕ) :
    Summable (fun k : ℕ ↦ Real.posLog ((2 : ℝ) ^ (k + c)) / (2 : ℝ) ^ k) := by
  have hgeom : Summable (fun k : ℕ ↦ ((4 + c : ℝ) * Real.log 2) * (3 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg Real.posLog_nonneg (pow_nonneg zero_le_two k)) (fun k ↦ ?_) hgeom
  have h1 : (1 : ℝ) ≤ |(2 : ℝ) ^ (k + c)| := by
    rw [abs_of_nonneg (pow_nonneg zero_le_two _)]; exact one_le_pow₀ (by norm_num)
  rw [Real.posLog_eq_log h1, Real.log_pow]
  have hlin : ((k : ℝ) + c) ≤ (4 + c : ℝ) * (3 / 2 : ℝ) ^ k := by
    have hk3 := linear_add_three_le_four_mul_pow k
    have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc ((k + c : ℕ) : ℝ) * Real.log 2 / (2 : ℝ) ^ k
      = ((k : ℝ) + c) * Real.log 2 / (2 : ℝ) ^ k := by push_cast; ring
    _ ≤ ((4 + c : ℝ) * (3 / 2 : ℝ) ^ k) * Real.log 2 / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlin hlog2) (by positivity)
    _ = ((4 + c : ℝ) * Real.log 2) * (3 / 4 : ℝ) ^ k := by
        rw [show (3 / 4 : ℝ) ^ k = (3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k by rw [← div_pow]; norm_num]; ring

private lemma exists_two_pow_le_lt_of_eight_lt {y : ℝ} (hy : 8 < y) :
    ∃ k : ℕ, 3 ≤ k ∧ (2 : ℝ) ^ k ≤ y ∧ y < (2 : ℝ) ^ (k + 1) := by
  have hy_mem : y ∈ ⋃ k : ℕ, Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
    rw [iUnion_Ico_two_pow, Set.mem_Ici]; linarith
  obtain ⟨k, hky⟩ := by simpa only [Set.mem_iUnion, Set.mem_Ico] using hy_mem
  refine ⟨k, ?_, hky.1, hky.2⟩
  by_contra hlt; push Not at hlt
  have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [(by norm_num : (2 : ℝ) ^ 3 = 8), hky.2]

/-- **Existence of a tame minorant preserving convergence of the logarithmic integral.**
If `m : ℝ → ℝ` is even, positive, continuous, antitone on `[0, ∞)`, and satisfies
`∫_ℝ posLog ((m x)⁻¹) / (1 + x ^ 2) dx < ∞`, then there exists a tame minorant `m_* ≤ m`
for which `∫_ℝ posLog ((m_* x)⁻¹) / (1 + x ^ 2) dx < ∞` as well. -/
theorem exists_tame_minorant_of_integrable_logNeg {m : ℝ → ℝ}
    (hm_even : Function.Even m) (hm_pos : ∀ x, 0 < m x) (hm_cont : Continuous m)
    (hm_anti : AntitoneOn m (Set.Ici 0))
    (hm_int : IntegrableOn (fun x ↦ Real.posLog ((m x)⁻¹) / (1 + x ^ 2)) Set.univ volume) :
    ∃ m₀ : ℝ → ℝ, IsTame m₀ ∧ (∀ x, m₀ x ≤ m x) ∧
      IntegrableOn (fun x ↦ Real.posLog ((m₀ x)⁻¹) / (1 + x ^ 2)) Set.univ volume := by
  let v : ℕ → ℝ := fun k ↦
    if k ≤ 2 then m 8 else min (m ((2 : ℝ) ^ (k + 3))) ((2 : ℝ)⁻¹ ^ (k + 3))
  have hv_pos : ∀ k, 0 < v k := fun k ↦ by
    dsimp only [v]
    split_ifs
    · exact hm_pos 8
    · exact lt_min (hm_pos _) (pow_pos (by norm_num) _)
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [v]
    rcases lt_trichotomy k 2 with hk2 | rfl | hk2
    · simp [show k + 1 ≤ 2 by omega, show k ≤ 2 by omega]
    · simp only [show ¬ (3 ≤ 2) by omega, ite_false, show (2 ≤ 2) by omega, ite_true]
      exact (min_le_left _ _).trans (hm_anti (by norm_num) (pow_nonneg zero_le_two _) (by norm_num))
    · simp only [show ¬ (k + 1 ≤ 2) by omega, show ¬ (k ≤ 2) by omega, ite_false]
      exact le_min ((min_le_left _ _).trans (hm_anti (pow_nonneg zero_le_two _)
        (pow_nonneg zero_le_two _) (pow_le_pow_right₀ (by norm_num) (by omega))))
        ((min_le_right _ _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  have hv_tendsto : Tendsto v atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 3))
      (Eventually.of_forall fun k ↦ (hv_pos k).le) ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    dsimp only [v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; exact min_le_right _ _
  let m₀ : ℝ → ℝ := dyadicSmooth v
  have hm₀_tame : IsTame m₀ := isTame_dyadicSmooth hv_pos hv_anti hv_tendsto
  refine ⟨m₀, hm₀_tame, ?_, ?_⟩
  · intro x
    have hreduce : ∀ y : ℝ, 0 ≤ y → m₀ y ≤ m y := fun y hy ↦ by
      rcases le_or_gt y 1 with hy1 | hy1
      · have hm₀y : m₀ y = m 8 := by
          rw [show m₀ y = dyadicSmooth v y from rfl,
            dyadicSmooth_eq_of_abs_le_one (abs_le.mpr ⟨by linarith, hy1⟩)]
          simp [v]
        exact hm₀y ▸ hm_anti hy (by norm_num) (by linarith)
      · rcases le_or_gt y 8 with hy8 | hy8
        · have hm₀1 : m₀ 1 = m 8 := by
            rw [show m₀ 1 = dyadicSmooth v 1 from rfl, dyadicSmooth_eq_of_abs_le_one (by norm_num)]
            simp [v]
          exact (hm₀_tame.antitoneOn (by norm_num) hy hy1.le).trans
            (hm₀1 ▸ hm_anti hy (by norm_num) hy8)
        · obtain ⟨k, hk3, hky_lo, hky_hi⟩ := exists_two_pow_le_lt_of_eight_lt hy8
          have hm₀2k : m₀ ((2 : ℝ) ^ k) = v k := dyadicSmooth_two_pow hk3
          have hvk_le : v k ≤ m ((2 : ℝ) ^ (k + 3)) := by
            dsimp only [v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
            exact min_le_left _ _
          exact (hm₀_tame.antitoneOn (pow_nonneg zero_le_two k) hy hky_lo).trans
            (hm₀2k ▸ hvk_le.trans (hm_anti hy (pow_nonneg zero_le_two _)
              (hky_hi.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)))))
    rcases le_total 0 x with hx | hx
    · exact hreduce x hx
    · rw [← hm₀_tame.even x, ← hm_even x]; exact hreduce (-x) (neg_nonneg.mpr hx)
  · have hm_sum : Summable (fun k : ℕ ↦ Real.posLog ((m ((2 : ℝ) ^ k))⁻¹) / (2 : ℝ) ^ k) :=
      (integrable_posLog_inv_div_sq_iff_summable_dyadic (fun x _ ↦ hm_pos x)
        hm_cont.continuousOn hm_anti).mp
        ((integrable_posLog_inv_div_sq_iff_div_one_add_sq hm_even hm_pos hm_cont).mp hm_int)
    rw [integrable_posLog_inv_div_sq_iff_div_one_add_sq hm₀_tame.even hm₀_tame.pos
        hm₀_tame.continuous,
      integrable_posLog_inv_div_sq_iff_summable_dyadic (fun x _ ↦ hm₀_tame.pos x)
        hm₀_tame.continuous.continuousOn hm₀_tame.antitoneOn, ← summable_nat_add_iff 3]
    refine Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg Real.posLog_nonneg (pow_nonneg zero_le_two (k + 3)))
      (fun k ↦ ?_) ((((summable_nat_add_iff 6).mpr hm_sum).mul_left 8).add
        ((summable_posLog_two_pow_add_div 6).mul_left (1 / 8)))
    have hm₀2k : m₀ ((2 : ℝ) ^ (k + 3)) = min (m ((2 : ℝ) ^ (k + 6))) ((2 : ℝ)⁻¹ ^ (k + 6)) := by
      change dyadicSmooth v ((2 : ℝ) ^ (k + 3)) = _
      rw [dyadicSmooth_two_pow (by omega : 3 ≤ k + 3)]; dsimp only [v]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show k + 3 + 3 = k + 6 by ring]
    rw [hm₀2k]
    have hposLog_min :
        Real.posLog (min (m ((2 : ℝ) ^ (k + 6))) ((2 : ℝ)⁻¹ ^ (k + 6)))⁻¹ ≤
          Real.posLog (m ((2 : ℝ) ^ (k + 6)))⁻¹ + Real.posLog ((2 : ℝ) ^ (k + 6)) := by
      rcases min_cases (m ((2 : ℝ) ^ (k + 6))) ((2 : ℝ)⁻¹ ^ (k + 6)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]; exact le_add_of_nonneg_right Real.posLog_nonneg
      · rw [hmin, ← inv_pow, inv_inv]; exact le_add_of_nonneg_left Real.posLog_nonneg
    calc Real.posLog (min (m ((2 : ℝ) ^ (k + 6))) ((2 : ℝ)⁻¹ ^ (k + 6)))⁻¹ / (2 : ℝ) ^ (k + 3)
        ≤ (Real.posLog (m ((2 : ℝ) ^ (k + 6)))⁻¹ + Real.posLog ((2 : ℝ) ^ (k + 6))) /
            (2 : ℝ) ^ (k + 3) :=
          div_le_div_of_nonneg_right hposLog_min (pow_nonneg zero_le_two (k + 3))
      _ = 8 * (Real.posLog (m ((2 : ℝ) ^ (k + 6)))⁻¹ / (2 : ℝ) ^ (k + 6)) +
            (1 / 8 : ℝ) * (Real.posLog ((2 : ℝ) ^ (k + 6)) / (2 : ℝ) ^ k) := by
          have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
          rw [show (2 : ℝ) ^ (k + 3) = 8 * (2 : ℝ) ^ k by ring,
            show (2 : ℝ) ^ (k + 6) = 64 * (2 : ℝ) ^ k by ring]
          field_simp [h2k_ne]; ring

/-- **Existence of a tame majorant preserving divergence of the logarithmic integral.**
If `m : ℝ → ℝ` is even, positive, continuous, antitone on `[0, ∞)`, and satisfies
`∫_ℝ posLog ((m x)⁻¹) / (1 + x ^ 2) dx = ∞`, then there exists a tame majorant `m ≤ m^*`
for which `∫_ℝ posLog ((m^* x)⁻¹) / (1 + x ^ 2) dx = ∞` as well. -/
theorem exists_tame_majorant_of_not_integrable_logNeg {m : ℝ → ℝ}
    (hm_even : Function.Even m) (hm_pos : ∀ x, 0 < m x) (hm_cont : Continuous m)
    (hm_anti : AntitoneOn m (Set.Ici 0))
    (hm_not : ¬ IntegrableOn (fun x ↦ Real.posLog ((m x)⁻¹) / (1 + x ^ 2)) Set.univ volume) :
    ∃ m₁ : ℝ → ℝ, IsTame m₁ ∧ (∀ x, m x ≤ m₁ x) ∧
      ¬ IntegrableOn (fun x ↦ Real.posLog ((m₁ x)⁻¹) / (1 + x ^ 2)) Set.univ volume := by
  have hm_not_Ici1 :
      ¬ IntegrableOn (fun x ↦ Real.posLog ((m x)⁻¹) / x ^ 2) (Set.Ici 1) volume := by
    rwa [← integrable_posLog_inv_div_sq_iff_div_one_add_sq hm_even hm_pos hm_cont]
  have hm_tendsto : Tendsto m atTop (𝓝 0) :=
    tendsto_zero_of_not_integrable_posLog_inv_div_sq (fun x _ ↦ hm_pos x)
      hm_cont.continuousOn hm_anti hm_not_Ici1
  have hm_not_sum :
      ¬ Summable (fun k : ℕ ↦ Real.posLog ((m ((2 : ℝ) ^ k))⁻¹) / (2 : ℝ) ^ k) := by
    rwa [← integrable_posLog_inv_div_sq_iff_summable_dyadic (fun x _ ↦ hm_pos x)
      hm_cont.continuousOn hm_anti]
  let w : ℕ → ℝ := fun k ↦ if k ≤ 2 then m 0 else m ((2 : ℝ) ^ (k - 3))
  have hw_pos : ∀ k, 0 < w k := fun k ↦ by dsimp only [w]; split_ifs <;> exact hm_pos _
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [w]
    rcases lt_trichotomy k 2 with hk2 | rfl | hk2
    · simp [show k + 1 ≤ 2 by omega, show k ≤ 2 by omega]
    · simp only [show ¬ (3 ≤ 2) by omega, ite_false, show (2 ≤ 2) by omega, ite_true]
      exact hm_anti le_rfl (pow_nonneg zero_le_two _) (by norm_num)
    · simp only [show ¬ (k + 1 ≤ 2) by omega, show ¬ (k ≤ 2) by omega, ite_false]
      exact hm_anti (pow_nonneg zero_le_two _) (pow_nonneg zero_le_two _)
        (pow_le_pow_right₀ (by norm_num) (by omega))
  have hw_tendsto : Tendsto w atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k - 3)) atTop atTop := by
      refine (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp ?_
      rw [Filter.tendsto_atTop]; intro b; rw [eventually_atTop]
      exact ⟨b + 3, fun n hn ↦ by omega⟩
    refine (hm_tendsto.comp hpow).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    dsimp only [Function.comp_def, w]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  let m₁ : ℝ → ℝ := dyadicSmooth w
  have hm₁_tame : IsTame m₁ := isTame_dyadicSmooth hw_pos hw_anti hw_tendsto
  refine ⟨m₁, hm₁_tame, ?_, ?_⟩
  · intro x
    have hreduce : ∀ y : ℝ, 0 ≤ y → m y ≤ m₁ y := fun y hy ↦ by
      rcases le_or_gt y 1 with hy1 | hy1
      · have hm₁y : m₁ y = m 0 := by
          rw [show m₁ y = dyadicSmooth w y from rfl,
            dyadicSmooth_eq_of_abs_le_one (abs_le.mpr ⟨by linarith, hy1⟩)]; simp [w]
        exact hm₁y ▸ hm_anti le_rfl hy hy
      · rcases le_or_gt y 8 with hy8 | hy8
        · have hm₁8 : m₁ 8 = m 1 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]
            change dyadicSmooth w ((2 : ℝ) ^ 3) = m 1
            rw [dyadicSmooth_two_pow (by omega)]; simp [w]
          exact (hm_anti (by norm_num) hy hy1.le).trans
            (hm₁8 ▸ hm₁_tame.antitoneOn hy (by norm_num) hy8)
        · obtain ⟨k, hk3, hky_lo, hky_hi⟩ := exists_two_pow_le_lt_of_eight_lt hy8
          let R : ℝ := (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ ((k + 1) - 2)
          have hR_nonneg : 0 ≤ R := add_nonneg (pow_nonneg zero_le_two _) (pow_nonneg zero_le_two _)
          have hyR : y ≤ R := by
            have h2k2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((k + 1) - 2) := pow_nonneg zero_le_two _
            dsimp only [R]; linarith
          have hm₁R : m₁ R = m ((2 : ℝ) ^ (k - 2)) := by
            have hR_mem : R ∈ Set.Icc ((2 : ℝ) ^ (k + 1) - 2 ^ ((k + 1) - 3))
                ((2 : ℝ) ^ (k + 1) + 2 ^ ((k + 1) - 2)) := by
              have h2k3 : (0 : ℝ) ≤ (2 : ℝ) ^ ((k + 1) - 3) := pow_nonneg zero_le_two _
              have h2k2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((k + 1) - 2) := pow_nonneg zero_le_two _
              dsimp only [R]; exact ⟨by linarith, le_rfl⟩
            change dyadicSmooth w R = m ((2 : ℝ) ^ (k - 2))
            rw [dyadicSmooth_eq_of_mem_dyadic (by omega : 3 ≤ k + 1) hR_mem]; dsimp only [w]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show k + 1 - 3 = k - 2 by omega]
          have hpow_le : (2 : ℝ) ^ (k - 2) ≤ y :=
            (pow_le_pow_right₀ (by norm_num) (by omega : k - 2 ≤ k)).trans hky_lo
          exact (hm_anti (pow_nonneg zero_le_two _) hy hpow_le).trans
            (hm₁R ▸ hm₁_tame.antitoneOn hy hR_nonneg hyR)
    rcases le_total 0 x with hx | hx
    · exact hreduce x hx
    · rw [← hm₁_tame.even x, ← hm_even x]; exact hreduce (-x) (neg_nonneg.mpr hx)
  · intro hm₁_int
    have hm₁_sum : Summable (fun k : ℕ ↦ Real.posLog ((m₁ ((2 : ℝ) ^ k))⁻¹) / (2 : ℝ) ^ k) :=
      (integrable_posLog_inv_div_sq_iff_summable_dyadic (fun x _ ↦ hm₁_tame.pos x)
        hm₁_tame.continuous.continuousOn hm₁_tame.antitoneOn).mp
        ((integrable_posLog_inv_div_sq_iff_div_one_add_sq hm₁_tame.even hm₁_tame.pos
          hm₁_tame.continuous).mp hm₁_int)
    apply hm_not_sum
    refine (((summable_nat_add_iff 3).mpr hm₁_sum).mul_left 8).congr fun k ↦ ?_
    have hm₁2k : m₁ ((2 : ℝ) ^ (k + 3)) = m ((2 : ℝ) ^ k) := by
      change dyadicSmooth w ((2 : ℝ) ^ (k + 3)) = m ((2 : ℝ) ^ k)
      rw [dyadicSmooth_two_pow (by omega : 3 ≤ k + 3)]; dsimp only [w]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show k + 3 - 3 = k by omega]
    rw [hm₁2k, show (2 : ℝ) ^ (k + 3) = 8 * (2 : ℝ) ^ k by ring]
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2k_ne]

end MinorantMajorant

end Real
