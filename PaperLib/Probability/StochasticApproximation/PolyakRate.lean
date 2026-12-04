module

public import PaperLib.Probability.StochasticApproximation.StepSize

import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polyak Asymptotic Rate Lemmas and Geometric Convolution Vanishing

This module establishes Polyak's sharp-constant asymptotic convergence rate lemmas for perturbed
scalar contractions (Polyak 1987, Lemmas 2.4 and 2.5), Di Lorenzo–Scutari's geometric-convolution
vanishing lemma (2016, Lemma 7a), and a sharpness witness for the harmonic gain threshold:

1. **Subharmonic Polyak rate lemma** (`ProbabilityTheory.polyak_rate_subharmonic`,
   `ProbabilityTheory.polyak_rate_subharmonic_bigO`): if `0 ≤ u k` satisfies
   `u (k + 1) ≤ (1 - c / k ^ s) * u k + d / k ^ t` eventually with `0 < s < 1`, `s < t`, and
   `c, d > 0`, then `k ^ (t - s) * u k ≤ d / c + ε` eventually for every `ε > 0`, yielding
   `u k = O(k ^ (-(t - s)))` with exact asymptotic constant `d / c`.
2. **Harmonic Polyak rate lemma** (`ProbabilityTheory.polyak_rate_harmonic`,
   `ProbabilityTheory.polyak_rate_harmonic_bigO`): if `0 ≤ u k` satisfies
   `u (k + 1) ≤ (1 - c / k) * u k + d / k ^ (p + 1)` eventually with `p < c` and `d > 0`,
   then `k ^ p * u k ≤ d / (c - p) + ε` eventually for every `ε > 0`, yielding
   `u k = O(k ^ (-p))` with exact asymptotic constant `d / (c - p)`.
3. **Geometric convolution vanishing** (`ProbabilityTheory.geometric_convolution_tendsto_zero`,
   `ProbabilityTheory.geometric_convolution_succ_tendsto_zero`): for `0 ≤ ρ < 1` and `β k → 0`,
   the geometric convolutions `∑_{k < K} ρ ^ (K - 1 - k) * β k` and
   `∑_{k ≤ K} ρ ^ (K - k) * β k` converge to `0` as `K → ∞`.
4. **Sharpness of `c > p`** (`ProbabilityTheory.polyak_rate_harmonic_sharpness`): for `c = 1 / 4`
   and `p = 1 / 2`, the product sequence `u_k = ∏_{j < k} (1 - c / (j + 1))` satisfies the exact
   harmonic contraction yet `k ^ (1 / 2) * u_k → +∞`.

## Main declarations

* `ProbabilityTheory.polyak_rate_subharmonic`, `ProbabilityTheory.polyak_rate_subharmonic_bigO`.
* `ProbabilityTheory.polyak_rate_harmonic`, `ProbabilityTheory.polyak_rate_harmonic_bigO`.
* `ProbabilityTheory.geometric_convolution_tendsto_zero`,
  `ProbabilityTheory.geometric_convolution_succ_tendsto_zero`.
* `ProbabilityTheory.polyak_rate_harmonic_sharpness`.
-/

public section

open Filter Finset
open scoped Topology

namespace ProbabilityTheory

/-! ### Shared asymptotic contraction-damping helper -/

/-- If `0 ≤ α k`, `α` is not summable, `α k ≤ 1` eventually, and
`w (k + 1) ≤ (1 - α k) * w k + α k * M` eventually, then for every `ε > 0`, `w k ≤ M + ε`
eventually. -/
private lemma eventually_le_add_of_contraction_const {w α : ℕ → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hα_ns : ¬ Summable α) (hα_le : ∀ᶠ k in atTop, α k ≤ 1)
    {M : ℝ} (hrec : ∀ᶠ k in atTop, w (k + 1) ≤ (1 - α k) * w k + α k * M) :
    ∀ ε > 0, ∀ᶠ k in atTop, w k ≤ M + ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := (hα_le.and hrec).exists_forall_of_atTop
  let z : ℕ → ℝ := fun k ↦ max (w k - M) 0
  have hz_nn : ∀ k, 0 ≤ z k := fun _ ↦ le_max_right _ _
  have hz_rec : ∀ k ≥ N, z (k + 1) ≤ (1 - α k) * z k + 0 := by
    intro k hk
    have h1α : 0 ≤ 1 - α k := sub_nonneg.mpr (hN k hk).1
    have hstep : w (k + 1) - M ≤ (1 - α k) * z k := by
      calc
        w (k + 1) - M
          ≤ (1 - α k) * w k + α k * M - M := by linarith [(hN k hk).2]
        _ = (1 - α k) * (w k - M) := by ring
        _ ≤ (1 - α k) * z k := mul_le_mul_of_nonneg_left (le_max_left _ _) h1α
    rw [add_zero]
    exact max_le hstep (mul_nonneg h1α (hz_nn k))
  have hprod_zero : Tendsto (fun k ↦ ∏ j ∈ Finset.Ico N k, (1 - α j)) atTop (𝓝 0) := by
    have h := tendsto_prod_one_sub_mul_zero hα hα_ns one_pos (m := N)
      (fun j hj ↦ by simpa only [one_mul] using (hN j hj).1)
    simpa only [one_mul] using h
  have hzN_lim : Tendsto (fun k ↦ z N * ∏ j ∈ Finset.Ico N k, (1 - α j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hprod_zero.const_mul (z N)
  filter_upwards [eventually_ge_atTop N, hzN_lim.eventually (gt_mem_nhds hε)] with k hkN hlt
  have hgron := discrete_gronwall_prod_general hz_rec
    (fun j hj ↦ sub_nonneg.mpr (hN j hj).1) hkN
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at hgron
  have hzk : z k < ε := hgron.trans_lt hlt
  linarith [le_max_left (w k - M) 0]

/-! ### Subharmonic Polyak rate lemma -/

/-- **Subharmonic Polyak rate lemma (Polyak 1987, Lemma 2.5)**: if `u : ℕ → ℝ` is nonnegative,
`0 < s < 1`, `s < t`, `0 < c`, `0 < d`, and `u (k + 1) ≤ (1 - c / k ^ s) * u k + d / k ^ t`
eventually, then for every `ε > 0`, `(k : ℝ) ^ (t - s) * u k ≤ d / c + ε` eventually. -/
theorem polyak_rate_subharmonic {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) {s t c d : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (hc : 0 < c) (hd : 0 < d)
    (hrec : ∀ᶠ k in atTop, u (k + 1) ≤ (1 - c / (k : ℝ) ^ s) * u k + d / (k : ℝ) ^ t) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (t - s) * u k ≤ d / c + ε := by
  intro ε hε
  let q : ℝ := t - s
  have _ := hst
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      d * (1 + δ) / (c * (1 - δ)) ≤ d / c + ε / 2 := by
    have hcont : ContinuousAt (fun x : ℝ ↦ d * (1 + x) / (c * (1 - x))) 0 := by
      refine (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) ?_
      simp [hc.ne']
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), d * (1 + x) / (c * (1 - x)) < d / c + ε / 2 := by
      refine hcont.tendsto.eventually (gt_mem_nhds ?_)
      simp only [add_zero, mul_one, sub_zero]
      linarith
    obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨min (r / 2) (1 / 2), lt_min (half_pos hr0) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have hmem : min (r / 2) (1 / 2) ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hr0) (by norm_num))]
      exact (min_le_left _ _).trans_lt (half_lt_self hr0)
    exact (hr hmem).le
  obtain ⟨δ, hδ0, hδ1, hM_le⟩ := hδ_exists
  let M : ℝ := d * (1 + δ) / (c * (1 - δ))
  let c' : ℝ := c * (1 - δ)
  have hc' : 0 < c' := mul_pos hc (sub_pos.mpr hδ1)
  let α : ℕ → ℝ := fun k ↦ if k = 0 then 0 else c' / (k : ℝ) ^ s
  have hα_nn : ∀ k, 0 ≤ α k := fun k ↦ by
    by_cases hk : k = 0
    · simp [α, hk]
    · simp only [α, hk, ↓reduceIte]
      positivity
  have hα_eq : ∀ᶠ k in atTop, α k = c' / ((k : ℝ) ^ s) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [α, Nat.ne_of_gt hk]
  have hα_ns : ¬ Summable α := by
    intro hs_sum
    have hshift : Summable (fun k : ℕ ↦ α (k + 1)) := (summable_nat_add_iff 1).mpr hs_sum
    have heq_shift : (fun k : ℕ ↦ α (k + 1)) = polyStepSize c' 1 s := by
      ext k
      simp [α, polyStepSize_apply]
    rw [heq_shift, summable_polyStepSize_iff hc' zero_lt_one] at hshift
    linarith
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hratio_one : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)⁻¹) ^ q) atTop (𝓝 1) := by
    have hc_at : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ q) 0 := by
      refine ContinuousAt.rpow (continuousAt_const.add continuousAt_id) continuousAt_const
        (Or.inl (by norm_num))
    simpa [Function.comp_def] using hc_at.tendsto.comp hinv_zero
  have hks_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs0).comp htop
  have hα_le : ∀ᶠ k in atTop, α k ≤ 1 := by
    have hlim : Tendsto (fun k : ℕ ↦ c' * (k : ℝ) ^ (-s)) atTop (𝓝 0) := by
      simpa using hks_zero.const_mul c'
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds zero_lt_one)] with k hk hlt
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    simp only [α, Nat.ne_of_gt hk, ↓reduceIte]
    rw [div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
    exact hlt.le
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ q) q 0 := by
    have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using hadd.rpow_const (p := q) (Or.inl (by norm_num))
  have hks1_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (s - 1)) atTop (𝓝 0) := by
    have hneg : s - 1 = -(1 - s) := by ring
    rw [hneg]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hs1)).comp htop
  have hslope_lim : Tendsto (fun k : ℕ ↦ ((1 + (k : ℝ)⁻¹) ^ q - 1) / (k : ℝ)⁻¹) atTop (𝓝 q) := by
    have hnhds : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hinv_zero, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact inv_pos.mpr (Nat.cast_pos.mpr hk)
    have hcomp := hderiv.tendsto_slope_zero_right.comp hnhds
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [smul_eq_mul, div_eq_inv_mul]
  have hprod_slope :
      Tendsto (fun k : ℕ ↦ (((1 + (k : ℝ)⁻¹) ^ q - 1) / (k : ℝ)⁻¹) * (k : ℝ) ^ (s - 1))
        atTop (𝓝 (q * 0)) :=
    hslope_lim.mul hks1_zero
  rw [mul_zero] at hprod_slope
  have hmain_lim :
      Tendsto (fun k : ℕ ↦
        (1 - (1 + (k : ℝ)⁻¹) ^ q * (1 - c / (k : ℝ) ^ s)) * (k : ℝ) ^ s) atTop (𝓝 c) := by
    have hcomb :
        Tendsto (fun k : ℕ ↦
          c * (1 + (k : ℝ)⁻¹) ^ q -
            ((((1 + (k : ℝ)⁻¹) ^ q - 1) / (k : ℝ)⁻¹) * (k : ℝ) ^ (s - 1)))
          atTop (𝓝 (c * 1 - 0)) :=
      (hratio_one.const_mul c).sub hprod_slope
    rw [mul_one, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hks_pos : 0 < (k : ℝ) ^ s := Real.rpow_pos_of_pos hk_pos s
    rw [Real.rpow_sub hk_pos, Real.rpow_one]
    field_simp [hk_pos.ne', hks_pos.ne']
    ring
  have hmain_ev :
      ∀ᶠ k : ℕ in atTop,
        c' < (1 - (1 + (k : ℝ)⁻¹) ^ q * (1 - c / (k : ℝ) ^ s)) * (k : ℝ) ^ s :=
    hmain_lim.eventually (lt_mem_nhds (mul_lt_of_lt_one_right hc (by linarith)))
  have hratio_ev : ∀ᶠ k : ℕ in atTop, (1 + (k : ℝ)⁻¹) ^ q < 1 + δ :=
    hratio_one.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + δ))
  let w : ℕ → ℝ := fun k ↦ (k : ℝ) ^ q * u k
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) q) (hu k)
  have hw_rec : ∀ᶠ k in atTop, w (k + 1) ≤ (1 - α k) * w k + α k * M := by
    filter_upwards [eventually_ge_atTop 1, hrec, hα_eq, hmain_ev, hratio_ev]
      with k hk hk_rec hαk hmlt hrlt
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hks_pos : 0 < (k : ℝ) ^ s := Real.rpow_pos_of_pos hk_pos s
    have hkq_pos : 0 < (k : ℝ) ^ q := Real.rpow_pos_of_pos hk_pos q
    have hsplit : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + (k : ℝ)⁻¹) := by
      push_cast
      field_simp [hk_pos.ne']
    have hratio_q : ((k + 1 : ℕ) : ℝ) ^ q = (k : ℝ) ^ q * (1 + (k : ℝ)⁻¹) ^ q := by
      rw [hsplit, Real.mul_rpow hk_pos.le (by positivity)]
    have hcoeff_le : (1 + (k : ℝ)⁻¹) ^ q * (1 - c / (k : ℝ) ^ s) ≤ 1 - α k := by
      rw [hαk]
      have hdiv := div_lt_div_of_pos_right hmlt hks_pos
      rw [mul_div_cancel_right₀ _ hks_pos.ne'] at hdiv
      linarith
    have hstep := mul_le_mul_of_nonneg_left hk_rec (Real.rpow_nonneg hk1_pos.le q)
    have hterm1 : ((k + 1 : ℕ) : ℝ) ^ q * ((1 - c / (k : ℝ) ^ s) * u k) =
        ((1 + (k : ℝ)⁻¹) ^ q * (1 - c / (k : ℝ) ^ s)) * w k := by
      rw [hratio_q]
      dsimp [w]
      ring
    have hterm2 : ((k + 1 : ℕ) : ℝ) ^ q * (d / (k : ℝ) ^ t) =
        (1 + (k : ℝ)⁻¹) ^ q * d / (k : ℝ) ^ s := by
      rw [hratio_q]
      have hkt : (k : ℝ) ^ t = (k : ℝ) ^ q * (k : ℝ) ^ s := by
        rw [← Real.rpow_add hk_pos]
        congr 1
        dsimp [q]
        ring
      rw [hkt]
      field_simp [hkq_pos.ne', hks_pos.ne']
    have h1 : ((1 + (k : ℝ)⁻¹) ^ q * (1 - c / (k : ℝ) ^ s)) * w k ≤ (1 - α k) * w k :=
      mul_le_mul_of_nonneg_right hcoeff_le (hw_nn k)
    have h2 : (1 + (k : ℝ)⁻¹) ^ q * d / (k : ℝ) ^ s ≤ α k * M := by
      rw [hαk]
      have hnum : (1 + (k : ℝ)⁻¹) ^ q * d ≤ (1 + δ) * d :=
        mul_le_mul_of_nonneg_right hrlt.le hd.le
      have hrhs : (c' / (k : ℝ) ^ s) * M = d * (1 + δ) / (k : ℝ) ^ s := by
        dsimp [M, c']
        field_simp [hc.ne', (sub_pos.mpr hδ1).ne', hks_pos.ne']
      rw [hrhs]
      exact div_le_div_of_nonneg_right (by linarith) hks_pos.le
    calc
      w (k + 1)
        = ((k + 1 : ℕ) : ℝ) ^ q * u (k + 1) := rfl
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ q * ((1 - c / (k : ℝ) ^ s) * u k + d / (k : ℝ) ^ t) := hstep
      _ = ((1 + (k : ℝ)⁻¹) ^ q * (1 - c / (k : ℝ) ^ s)) * w k +
            (1 + (k : ℝ)⁻¹) ^ q * d / (k : ℝ) ^ s := by rw [mul_add, hterm1, hterm2]
      _ ≤ (1 - α k) * w k + α k * M := add_le_add h1 h2
  filter_upwards [eventually_le_add_of_contraction_const hα_nn hα_ns hα_le hw_rec
    (ε / 2) (half_pos hε)] with k hk
  exact hk.trans (by linarith)

/-- Big-O consequence of `ProbabilityTheory.polyak_rate_subharmonic`. -/
theorem polyak_rate_subharmonic_bigO {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) {s t c d : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (hc : 0 < c) (hd : 0 < d)
    (hrec : ∀ᶠ k in atTop, u (k + 1) ≤ (1 - c / (k : ℝ) ^ s) * u k + d / (k : ℝ) ^ t) :
    ∃ C ≥ 0, ∀ k ≥ 1, u k ≤ C / (k : ℝ) ^ (t - s) := by
  obtain ⟨N, hN⟩ :=
    (eventually_ge_atTop (1 : ℕ) |>.and
      (polyak_rate_subharmonic hu hs0 hs1 hst hc hd hrec 1 one_pos)).exists_forall_of_atTop
  let C0 : ℝ := d / c + 1
  let S : Finset ℝ :=
    (Finset.Ico (1 : ℕ) N).image (fun k : ℕ ↦ (k : ℝ) ^ (t - s) * u k) ∪ {C0}
  have hC0_mem : C0 ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self C0)
  let C : ℝ := S.max' ⟨C0, hC0_mem⟩
  have hC_nn : 0 ≤ C := by
    have h0 : 0 ≤ C0 := by dsimp [C0]; positivity
    exact h0.trans (Finset.le_max' S C0 hC0_mem)
  refine ⟨C, hC_nn, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_rpow : 0 < (k : ℝ) ^ (t - s) := Real.rpow_pos_of_pos hk_pos (t - s)
  rw [le_div_iff₀ hk_rpow, mul_comm]
  by_cases hkN : k < N
  · exact Finset.le_max' S _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk, hkN⟩, rfl⟩))
  · push Not at hkN
    exact (hN k hkN).2.trans (Finset.le_max' S C0 hC0_mem)

/-! ### Harmonic Polyak rate lemma -/

/-- **Harmonic Polyak rate lemma (Polyak 1987, Lemma 2.4)**: if `u : ℕ → ℝ` is nonnegative,
`p < c`, `0 < d`, and `u (k + 1) ≤ (1 - c / k) * u k + d / k ^ (p + 1)` eventually, then
for every `ε > 0`, `(k : ℝ) ^ p * u k ≤ d / (c - p) + ε` eventually. -/
theorem polyak_rate_harmonic {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) {p c d : ℝ}
    (hpc : p < c) (hd : 0 < d)
    (hrec : ∀ᶠ k in atTop, u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (p + 1)) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ p * u k ≤ d / (c - p) + ε := by
  intro ε hε
  have hcp : 0 < c - p := sub_pos.mpr hpc
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      d * (1 + δ) / ((c - p) * (1 - δ)) ≤ d / (c - p) + ε / 2 := by
    have hcont : ContinuousAt (fun x : ℝ ↦ d * (1 + x) / ((c - p) * (1 - x))) 0 := by
      refine (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) ?_
      simp [hcp.ne']
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), d * (1 + x) / ((c - p) * (1 - x)) < d / (c - p) + ε / 2 := by
      refine hcont.tendsto.eventually (gt_mem_nhds ?_)
      simp only [add_zero, mul_one, sub_zero]
      linarith
    obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨min (r / 2) (1 / 2), lt_min (half_pos hr0) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have hmem : min (r / 2) (1 / 2) ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hr0) (by norm_num))]
      exact (min_le_left _ _).trans_lt (half_lt_self hr0)
    exact (hr hmem).le
  obtain ⟨δ, hδ0, hδ1, hM_le⟩ := hδ_exists
  let M : ℝ := d * (1 + δ) / ((c - p) * (1 - δ))
  let c' : ℝ := (c - p) * (1 - δ)
  have hc' : 0 < c' := mul_pos hcp (sub_pos.mpr hδ1)
  let α : ℕ → ℝ := fun k ↦ if k = 0 then 0 else c' / (k : ℝ)
  have hα_nn : ∀ k, 0 ≤ α k := fun k ↦ by
    by_cases hk : k = 0
    · simp [α, hk]
    · simp only [α, hk, ↓reduceIte]
      positivity
  have hα_eq : ∀ᶠ k in atTop, α k = c' / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [α, Nat.ne_of_gt hk]
  have hα_ns : ¬ Summable α := by
    intro hs_sum
    have hshift : Summable (fun k : ℕ ↦ α (k + 1)) := (summable_nat_add_iff 1).mpr hs_sum
    have heq_shift : (fun k : ℕ ↦ α (k + 1)) = polyStepSize c' 1 1 := by
      ext k
      simp [α, polyStepSize_apply]
    rw [heq_shift, summable_polyStepSize_iff hc' zero_lt_one] at hshift
    linarith
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hratio_one : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)⁻¹) ^ p) atTop (𝓝 1) := by
    have hc_at : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ p) 0 := by
      refine ContinuousAt.rpow (continuousAt_const.add continuousAt_id) continuousAt_const
        (Or.inl (by norm_num))
    simpa [Function.comp_def] using hc_at.tendsto.comp hinv_zero
  have hα_le : ∀ᶠ k in atTop, α k ≤ 1 := by
    have hlim : Tendsto (fun k : ℕ ↦ c' * (k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hinv_zero.const_mul c'
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds zero_lt_one)] with k hk hlt
    simp only [α, Nat.ne_of_gt hk, ↓reduceIte]
    rw [div_eq_mul_inv]
    exact hlt.le
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) p 0 := by
    have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using hadd.rpow_const (p := p) (Or.inl (by norm_num))
  have hslope_lim : Tendsto (fun k : ℕ ↦ ((1 + (k : ℝ)⁻¹) ^ p - 1) / (k : ℝ)⁻¹) atTop (𝓝 p) := by
    have hnhds : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hinv_zero, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact inv_pos.mpr (Nat.cast_pos.mpr hk)
    have hcomp := hderiv.tendsto_slope_zero_right.comp hnhds
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [smul_eq_mul, div_eq_inv_mul]
  have hmain_lim :
      Tendsto (fun k : ℕ ↦
        (1 - (1 + (k : ℝ)⁻¹) ^ p * (1 - c / (k : ℝ))) * (k : ℝ)) atTop (𝓝 (c - p)) := by
    have hcomb :
        Tendsto (fun k : ℕ ↦
          c * (1 + (k : ℝ)⁻¹) ^ p - ((1 + (k : ℝ)⁻¹) ^ p - 1) / (k : ℝ)⁻¹)
          atTop (𝓝 (c * 1 - p)) :=
      (hratio_one.const_mul c).sub hslope_lim
    rw [mul_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    field_simp [hk_pos.ne']
    ring
  have hmain_ev :
      ∀ᶠ k : ℕ in atTop,
        c' < (1 - (1 + (k : ℝ)⁻¹) ^ p * (1 - c / (k : ℝ))) * (k : ℝ) :=
    hmain_lim.eventually (lt_mem_nhds (mul_lt_of_lt_one_right hcp (by linarith)))
  have hratio_ev : ∀ᶠ k : ℕ in atTop, (1 + (k : ℝ)⁻¹) ^ p < 1 + δ :=
    hratio_one.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + δ))
  let w : ℕ → ℝ := fun k ↦ (k : ℝ) ^ p * u k
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) p) (hu k)
  have hw_rec : ∀ᶠ k in atTop, w (k + 1) ≤ (1 - α k) * w k + α k * M := by
    filter_upwards [eventually_ge_atTop 1, hrec, hα_eq, hmain_ev, hratio_ev]
      with k hk hk_rec hαk hmlt hrlt
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hkp_pos : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos hk_pos p
    have hsplit : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + (k : ℝ)⁻¹) := by
      push_cast
      field_simp [hk_pos.ne']
    have hratio_p : ((k + 1 : ℕ) : ℝ) ^ p = (k : ℝ) ^ p * (1 + (k : ℝ)⁻¹) ^ p := by
      rw [hsplit, Real.mul_rpow hk_pos.le (by positivity)]
    have hcoeff_le : (1 + (k : ℝ)⁻¹) ^ p * (1 - c / (k : ℝ)) ≤ 1 - α k := by
      rw [hαk]
      have hdiv := div_lt_div_of_pos_right hmlt hk_pos
      rw [mul_div_cancel_right₀ _ hk_pos.ne'] at hdiv
      linarith
    have hstep := mul_le_mul_of_nonneg_left hk_rec (Real.rpow_nonneg hk1_pos.le p)
    have hterm1 : ((k + 1 : ℕ) : ℝ) ^ p * ((1 - c / (k : ℝ)) * u k) =
        ((1 + (k : ℝ)⁻¹) ^ p * (1 - c / (k : ℝ))) * w k := by
      rw [hratio_p]
      dsimp [w]
      ring
    have hterm2 : ((k + 1 : ℕ) : ℝ) ^ p * (d / (k : ℝ) ^ (p + 1)) =
        (1 + (k : ℝ)⁻¹) ^ p * d / (k : ℝ) := by
      rw [hratio_p, Real.rpow_add hk_pos, Real.rpow_one]
      field_simp [hkp_pos.ne', hk_pos.ne']
    have h1 : ((1 + (k : ℝ)⁻¹) ^ p * (1 - c / (k : ℝ))) * w k ≤ (1 - α k) * w k :=
      mul_le_mul_of_nonneg_right hcoeff_le (hw_nn k)
    have h2 : (1 + (k : ℝ)⁻¹) ^ p * d / (k : ℝ) ≤ α k * M := by
      rw [hαk]
      have hnum : (1 + (k : ℝ)⁻¹) ^ p * d ≤ (1 + δ) * d :=
        mul_le_mul_of_nonneg_right hrlt.le hd.le
      have hrhs : (c' / (k : ℝ)) * M = d * (1 + δ) / (k : ℝ) := by
        dsimp [M, c']
        field_simp [hcp.ne', (sub_pos.mpr hδ1).ne', hk_pos.ne']
      rw [hrhs]
      exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
    calc
      w (k + 1)
        = ((k + 1 : ℕ) : ℝ) ^ p * u (k + 1) := rfl
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ p * ((1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (p + 1)) := hstep
      _ = ((1 + (k : ℝ)⁻¹) ^ p * (1 - c / (k : ℝ))) * w k +
            (1 + (k : ℝ)⁻¹) ^ p * d / (k : ℝ) := by rw [mul_add, hterm1, hterm2]
      _ ≤ (1 - α k) * w k + α k * M := add_le_add h1 h2
  filter_upwards [eventually_le_add_of_contraction_const hα_nn hα_ns hα_le hw_rec
    (ε / 2) (half_pos hε)] with k hk
  exact hk.trans (by linarith)

/-- Big-O consequence of `ProbabilityTheory.polyak_rate_harmonic`. -/
theorem polyak_rate_harmonic_bigO {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) {p c d : ℝ}
    (hpc : p < c) (hd : 0 < d)
    (hrec : ∀ᶠ k in atTop, u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (p + 1)) :
    ∃ C ≥ 0, ∀ k ≥ 1, u k ≤ C / (k : ℝ) ^ p := by
  obtain ⟨N, hN⟩ :=
    (eventually_ge_atTop (1 : ℕ) |>.and
      (polyak_rate_harmonic hu hpc hd hrec 1 one_pos)).exists_forall_of_atTop
  let C0 : ℝ := d / (c - p) + 1
  let S : Finset ℝ :=
    (Finset.Ico (1 : ℕ) N).image (fun k : ℕ ↦ (k : ℝ) ^ p * u k) ∪ {C0}
  have hC0_mem : C0 ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self C0)
  let C : ℝ := S.max' ⟨C0, hC0_mem⟩
  have hC_nn : 0 ≤ C := by
    have h0 : 0 ≤ C0 := by dsimp [C0]; have : 0 < c - p := sub_pos.mpr hpc; positivity
    exact h0.trans (Finset.le_max' S C0 hC0_mem)
  refine ⟨C, hC_nn, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_rpow : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos hk_pos p
  rw [le_div_iff₀ hk_rpow, mul_comm]
  by_cases hkN : k < N
  · exact Finset.le_max' S _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk, hkN⟩, rfl⟩))
  · push Not at hkN
    exact (hN k hkN).2.trans (Finset.le_max' S C0 hC0_mem)

/-! ### Geometric convolution vanishing (Di Lorenzo–Scutari, Lemma 7a) -/

/-- **Geometric convolution vanishing (Di Lorenzo–Scutari 2016, Lemma 7a)**: if `0 ≤ ρ < 1` and
`β k → 0`, then `∑ k ∈ Finset.range K, ρ ^ (K - 1 - k) * β k → 0` as `K → ∞`. -/
theorem geometric_convolution_tendsto_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 0)) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ρ ^ (K - 1 - k) * β k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hβ_bd : ∃ B > 0, ∀ k, |β k| ≤ B := by
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hβ 1 one_pos
    let S : Finset ℝ := (Finset.range N0).image (fun k ↦ |β k|) ∪ {1}
    have h1_mem : (1 : ℝ) ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self 1)
    refine ⟨S.max' ⟨1, h1_mem⟩, lt_of_lt_of_le one_pos (Finset.le_max' S 1 h1_mem), fun k ↦ ?_⟩
    by_cases hk : k < N0
    · exact Finset.le_max' S _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
    · have hlt := hN0 k (not_lt.mp hk)
      rw [Real.dist_eq, sub_zero] at hlt
      exact hlt.le.trans (Finset.le_max' S 1 h1_mem)
  obtain ⟨B, hB_pos, hB⟩ := hβ_bd
  let δ : ℝ := ε * (1 - ρ) / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨K0, hK0⟩ := Metric.tendsto_atTop.mp hβ δ hδ
  have hpow_lim : Tendsto (fun K : ℕ ↦ ρ ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have htail_lim : Tendsto (fun K : ℕ ↦ (B / (1 - ρ)) * ρ ^ (K - K0)) atTop (𝓝 0) := by
    have hsh : Tendsto (fun K : ℕ ↦ ρ ^ (K - K0)) atTop (𝓝 0) :=
      hpow_lim.comp (tendsto_sub_atTop_nat K0)
    simpa only [mul_zero] using hsh.const_mul (B / (1 - ρ))
  obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
  refine ⟨max K0 K1, fun K hK ↦ ?_⟩
  have hKK0 : K0 ≤ K := le_trans (le_max_left _ _) hK
  have hKK1 : K1 ≤ K := le_trans (le_max_right _ _) hK
  rw [Real.dist_eq, sub_zero]
  have hsplit : ∑ k ∈ Finset.range K, ρ ^ (K - 1 - k) * β k =
      (∑ k ∈ Finset.range K0, ρ ^ (K - 1 - k) * β k) +
      (∑ k ∈ Finset.Ico K0 K, ρ ^ (K - 1 - k) * β k) := by
    rw [← Finset.sum_range_add_sum_Ico _ hKK0]
  have hhead : |∑ k ∈ Finset.range K0, ρ ^ (K - 1 - k) * β k| < ε / 2 := by
    have h1 : |∑ k ∈ Finset.range K0, ρ ^ (K - 1 - k) * β k| ≤
        ∑ k ∈ Finset.range K0, ρ ^ (K - 1 - k) * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hρ0 _)]
      exact mul_le_mul_of_nonneg_left (hB k) (pow_nonneg hρ0 _)
    have h2 : ∑ k ∈ Finset.range K0, ρ ^ (K - 1 - k) * B ≤ (B / (1 - ρ)) * ρ ^ (K - K0) := by
      rcases eq_or_lt_of_le (show 0 ≤ K0 from Nat.zero_le K0) with rfl | _
      · simp only [Finset.range_zero, Finset.sum_empty, tsub_zero]; positivity
      · have hsum_eq : ∑ k ∈ Finset.range K0, ρ ^ (K - 1 - k) * B =
            B * ρ ^ (K - K0) * ∑ j ∈ Finset.range K0, ρ ^ j := by
          have hrev := Finset.sum_range_reflect (fun j : ℕ ↦ ρ ^ (K - K0 + j) * B) K0
          have hcongr : ∑ k ∈ Finset.range K0, ρ ^ (K - 1 - k) * B =
              ∑ k ∈ Finset.range K0, ρ ^ (K - K0 + (K0 - 1 - k)) * B := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_lt : k < K0 := Finset.mem_range.mp hk
            congr 2
            omega
          rw [hcongr, hrev, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add]
          ring
        rw [hsum_eq]
        have hgeom : ∑ j ∈ Finset.range K0, ρ ^ j ≤ 1 / (1 - ρ) := by
          have hle : (∑ j ∈ Finset.range K0, ρ ^ j) * (1 - ρ) ≤ 1 := by
            rw [geom_sum_mul_neg]
            linarith [pow_nonneg hρ0 K0]
          exact (le_div_iff₀ h1ρ).mpr (by linarith)
        calc
          B * ρ ^ (K - K0) * ∑ j ∈ Finset.range K0, ρ ^ j
            ≤ B * ρ ^ (K - K0) * (1 / (1 - ρ)) :=
              mul_le_mul_of_nonneg_left hgeom (mul_nonneg hB_pos.le (pow_nonneg hρ0 _))
          _ = (B / (1 - ρ)) * ρ ^ (K - K0) := by ring
    have h3 := hK1 K hKK1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg hB_pos.le h1ρ.le)
      (pow_nonneg hρ0 _))] at h3
    linarith
  have htail : |∑ k ∈ Finset.Ico K0 K, ρ ^ (K - 1 - k) * β k| ≤ ε / 2 := by
    have h1 : |∑ k ∈ Finset.Ico K0 K, ρ ^ (K - 1 - k) * β k| ≤
        ∑ k ∈ Finset.Ico K0 K, ρ ^ (K - 1 - k) * δ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hρ0 _)]
      have hlt := hK0 k (Finset.mem_Ico.mp hk).1
      rw [Real.dist_eq, sub_zero] at hlt
      exact mul_le_mul_of_nonneg_left hlt.le (pow_nonneg hρ0 _)
    have h2 : ∑ k ∈ Finset.Ico K0 K, ρ ^ (K - 1 - k) * δ ≤ δ / (1 - ρ) := by
      rcases eq_or_lt_of_le hKK0 with rfl | _
      · simp only [le_refl, Finset.Ico_eq_empty_of_le, Finset.sum_empty]; positivity
      · have hsum_eq : ∑ k ∈ Finset.Ico K0 K, ρ ^ (K - 1 - k) * δ =
            δ * ∑ j ∈ Finset.range (K - K0), ρ ^ j := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hrev := Finset.sum_range_reflect (fun j : ℕ ↦ ρ ^ j * δ) (K - K0)
          have hcongr : ∑ x ∈ Finset.range (K - K0), ρ ^ (K - 1 - (K0 + x)) * δ =
              ∑ x ∈ Finset.range (K - K0), ρ ^ ((K - K0) - 1 - x) * δ := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hx_lt : x < K - K0 := Finset.mem_range.mp hx
            congr 2
            omega
          rw [hcongr, hrev, ← Finset.sum_mul, mul_comm]
        rw [hsum_eq]
        have hgeom : ∑ j ∈ Finset.range (K - K0), ρ ^ j ≤ 1 / (1 - ρ) := by
          have hle : (∑ j ∈ Finset.range (K - K0), ρ ^ j) * (1 - ρ) ≤ 1 := by
            rw [geom_sum_mul_neg]
            linarith [pow_nonneg hρ0 (K - K0)]
          exact (le_div_iff₀ h1ρ).mpr (by linarith)
        calc
          δ * ∑ j ∈ Finset.range (K - K0), ρ ^ j
            ≤ δ * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hgeom hδ.le
          _ = δ / (1 - ρ) := by ring
    have hδ_eq : δ / (1 - ρ) = ε / 2 := by
      dsimp [δ]
      field_simp [h1ρ.ne']
    linarith
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Variant of `ProbabilityTheory.geometric_convolution_tendsto_zero` indexed up to `K`
(`k ≤ K`). -/
theorem geometric_convolution_succ_tendsto_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 0)) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1), ρ ^ (K - k) * β k) atTop (𝓝 0) := by
  have h := geometric_convolution_tendsto_zero hρ0 hρ1 hβ
  have hcomp : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1), ρ ^ (K + 1 - 1 - k) * β k)
      atTop (𝓝 0) :=
    h.comp (tendsto_add_atTop_nat 1)
  exact hcomp.congr fun K ↦ by simp only [Nat.add_sub_cancel]

/-! ### Sharpness witness for the harmonic Polyak gain condition `c > p` -/

/-- **Sharpness of `c > p` in `ProbabilityTheory.polyak_rate_harmonic`**: for `c = 1 / 4` and
`p = 1 / 2`, the nonnegative sequence
`u k = ∏ j ∈ Finset.range k, (1 - (1 / 4 : ℝ) / ((j : ℝ) + 1))`
satisfies `u (k + 1) = (1 - (1 / 4) / (k + 1)) * u k` for all `k`, yet `(k : ℝ) ^ (1 / 2) * u k`
diverges to `+∞` as `k → ∞`. -/
theorem polyak_rate_harmonic_sharpness :
    let u : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, (1 - (1 / 4 : ℝ) / ((j : ℝ) + 1))
    (∀ k, 0 ≤ u k) ∧
      (∀ k, u (k + 1) = (1 - (1 / 4 : ℝ) / ((k : ℝ) + 1)) * u k) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 / 2 : ℝ) * u k) atTop atTop := by
  intro u
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦
    Finset.prod_nonneg fun j _ ↦ by
      have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hdiv : (1 / 4 : ℝ) / ((j : ℝ) + 1) ≤ 1 / 4 := div_le_self (by norm_num) hj
      linarith
  have hu_rec : ∀ k, u (k + 1) = (1 - (1 / 4 : ℝ) / ((k : ℝ) + 1)) * u k := fun k ↦ by
    dsimp [u]
    rw [Finset.prod_range_succ, mul_comm]
  have hstep_le : ∀ j : ℕ,
      (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ 3 ≤ (1 - (1 / 4 : ℝ) / ((j : ℝ) + 1)) ^ 7 := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hj1 : 0 < (j : ℝ) + 1 := by positivity
    have hj2 : 0 < (j : ℝ) + 2 := by positivity
    have hrew : (1 - (1 / 4 : ℝ) / ((j : ℝ) + 1)) ^ 7 =
        ((4 * (j : ℝ) + 3) / (4 * ((j : ℝ) + 1))) ^ 7 := by
      congr 1
      field_simp [hj1.ne']
      ring
    rw [hrew, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : ((j : ℝ) + 2) ^ 3 * (4 * (j : ℝ) + 3) ^ 7 -
        ((j : ℝ) + 1) ^ 3 * (4 * ((j : ℝ) + 1)) ^ 7 =
        1112 + 25700 * (j : ℝ) + 173970 * (j : ℝ) ^ 2 + 589875 * (j : ℝ) ^ 3 +
          1182300 * (j : ℝ) ^ 4 + 1492848 * (j : ℝ) ^ 5 + 1202880 * (j : ℝ) ^ 6 +
          600320 * (j : ℝ) ^ 7 + 168960 * (j : ℝ) ^ 8 + 20480 * (j : ℝ) ^ 9 := by
      ring
    have hpos : 0 ≤ 1112 + 25700 * (j : ℝ) + 173970 * (j : ℝ) ^ 2 + 589875 * (j : ℝ) ^ 3 +
        1182300 * (j : ℝ) ^ 4 + 1492848 * (j : ℝ) ^ 5 + 1202880 * (j : ℝ) ^ 6 +
        600320 * (j : ℝ) ^ 7 + 168960 * (j : ℝ) ^ 8 + 20480 * (j : ℝ) ^ 9 := by
      positivity
    linarith
  have hprod_ge : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 7 : ℝ) ≤ u k := by
    intro k
    have hpow_ge : (1 / ((k : ℝ) + 1)) ^ 3 ≤ u k ^ 7 := by
      have htele : 1 / ((k : ℝ) + 1) =
          ∏ j ∈ Finset.range k, ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, ← ih]
          push_cast
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
          field_simp [hm1, hm2]
          ring
      have hprod_pow : (∏ j ∈ Finset.range k, ((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ 3 =
          ∏ j ∈ Finset.range k, (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ 3 :=
        (Finset.prod_pow (Finset.range k) 3 (fun j : ℕ ↦ ((j : ℝ) + 1) / ((j : ℝ) + 2))).symm
      rw [htele, hprod_pow, show u k ^ 7 =
        ∏ j ∈ Finset.range k, (1 - (1 / 4 : ℝ) / ((j : ℝ) + 1)) ^ 7 by
        dsimp [u]; rw [Finset.prod_pow]]
      clear htele hprod_pow
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hprod_nn : 0 ≤ ∏ x ∈ Finset.range m, (1 - (1 / 4 : ℝ) / ((x : ℝ) + 1)) ^ 7 :=
          Finset.prod_nonneg fun x _ ↦ pow_nonneg (by
            have hx1 : (1 : ℝ) ≤ (x : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) x]
            have hdiv : (1 / 4 : ℝ) / ((x : ℝ) + 1) ≤ 1 / 4 := div_le_self (by norm_num) hx1
            linarith) 7
        exact mul_le_mul ih (hstep_le m) (by positivity) hprod_nn
    have hrpow := Real.rpow_le_rpow (by positivity) hpow_ge (by norm_num : (0 : ℝ) ≤ 1 / 7)
    have hlhs : ((1 / ((k : ℝ) + 1) : ℝ) ^ 3) ^ (1 / 7 : ℝ) =
        1 / ((k : ℝ) + 1) ^ (3 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
        Real.inv_rpow (by positivity), one_div]
      norm_num
    have hrhs : (u k ^ 7) ^ (1 / 7 : ℝ) = u k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hu_nn k)]
      norm_num
    rw [hlhs, hrhs] at hrpow
    exact hrpow
  have hdiv_ge : ∀ᶠ k : ℕ in atTop,
      2 ^ (-3 / 7 : ℝ) * (k : ℝ) ^ (1 / 14 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) * u k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
    have hpow_le : ((k : ℝ) + 1) ^ (3 / 7 : ℝ) ≤ (2 * (k : ℝ)) ^ (3 / 7 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hk1_le (by norm_num)
    have hinv_ge : (2 * (k : ℝ)) ^ (-3 / 7 : ℝ) ≤ 1 / ((k : ℝ) + 1) ^ (3 / 7 : ℝ) := by
      have hneg : (-3 / 7 : ℝ) = -(3 / 7 : ℝ) := by ring
      rw [hneg, Real.rpow_neg (by positivity), one_div]
      exact inv_anti₀ (by positivity) hpow_le
    have hsplit : (2 * (k : ℝ)) ^ (-3 / 7 : ℝ) =
        2 ^ (-3 / 7 : ℝ) * (k : ℝ) ^ (-3 / 7 : ℝ) :=
      Real.mul_rpow (by norm_num) hk_pos.le
    have hexp : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-3 / 7 : ℝ) = (k : ℝ) ^ (1 / 14 : ℝ) := by
      rw [← Real.rpow_add hk_pos]
      norm_num
    calc
      2 ^ (-3 / 7 : ℝ) * (k : ℝ) ^ (1 / 14 : ℝ)
        = (k : ℝ) ^ (1 / 2 : ℝ) * (2 * (k : ℝ)) ^ (-3 / 7 : ℝ) := by
          rw [hsplit, ← mul_assoc, mul_comm ((k : ℝ) ^ (1 / 2 : ℝ)) (2 ^ (-3 / 7 : ℝ)),
            mul_assoc, hexp]
      _ ≤ (k : ℝ) ^ (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1) ^ (3 / 7 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_ge (by positivity)
      _ ≤ (k : ℝ) ^ (1 / 2 : ℝ) * u k :=
          mul_le_mul_of_nonneg_left (hprod_ge k) (by positivity)
  have hlim : Tendsto (fun k : ℕ ↦ 2 ^ (-3 / 7 : ℝ) * (k : ℝ) ^ (1 / 14 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 14)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  exact ⟨hu_nn, hu_rec, tendsto_atTop_mono' atTop hdiv_ge hlim⟩

end ProbabilityTheory
