module

public import PaperLib.Analysis.Complex.BekolleBonami.DyadicOscillation

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dyadic Reverse Hölder Inequality and Self-Improvement for Békollé–Bonami Weights

This module develops the quantitative dyadic reverse Hölder inequality and self-improvement
theory on `Metric.ball (0 : ℂ) 1` for dyadic Békollé–Bonami weights satisfying almost-constancy on
dyadic $3/4$-top halves (equivalently, almost-everywhere dyadic bounded hyperbolic oscillation):

* Quantitative inclusion
  $B_{1,\mathcal{D}(\alpha),\Omega} \subseteq B_{p,\mathcal{D}(\alpha),\Omega}$ for every
  $p > 1$ (`[w]_{B_{p,\mathcal{D}(\alpha),\Omega}} \le [w]_{B_{1,\mathcal{D}(\alpha),\Omega}}$),
  and in particular $B_{1,\mathcal{D}(\alpha),\Omega} \subseteq B_{2,\mathcal{D}(\alpha),\Omega}$.
* Calderón–Zygmund stopping-time proof of the dyadic reverse Hölder inequality on
  `Metric.ball (0 : ℂ) 1`, with explicit exponent `Complex.dyadicReverseHolderExp` and constant
  `Complex.dyadicReverseHolderConst` depending solely on $p$, the Békollé–Bonami characteristic
  bound, and the oscillation constant (uniformly in $w$ and the grid rotation $\alpha$).
* Power self-improvement ($w^r \in B_{p,\mathcal{D}(\alpha)}$ for $r \in [1, q]$ with $q > 1$)
  and openness of the $B_{p,\mathcal{D}(\alpha)}$ condition
  ($w \in B_{p-\varepsilon,\mathcal{D}(\alpha)}$ for some $\varepsilon \in (0, p - 1)$ when
  $p > 1$).

## Main declarations

* `Complex.IsDyadicBekolleBonamiB1.dyadicBekolleBonamiChar_le`,
  `Complex.IsDyadicBekolleBonamiB1.isDyadicBekolleBonamiBp`,
  `Complex.IsDyadicBekolleBonamiB1.isDyadicBekolleBonamiBp_two`:
  quantitative $B_{1,\mathcal{D}(\alpha),\Omega} \subseteq B_{p,\mathcal{D}(\alpha),\Omega}$
  inclusion for $p > 1$.
* `Complex.dyadicReverseHolderExp`, `Complex.dyadicReverseHolderConst`,
  `Complex.IsDyadicBekolleBonamiBp.dyadicReverseHolder_of_isAlmostConstOnTopHalvesWith`,
  `Complex.IsDyadicBekolleBonamiB1.dyadicReverseHolder_of_isAlmostConstOnTopHalvesWith`,
  `Complex.IsDyadicBekolleBonami.dyadicReverseHolder_of_hasAEDyadicBddHypOscOnWith`,
  `Complex.IsDyadicBekolleBonami.exists_dyadicReverseHolder`:
  quantitative and qualitative dyadic reverse Hölder inequalities on `Metric.ball (0 : ℂ) 1`.
* `Complex.IsDyadicBekolleBonami.self_improve_exponent`,
  `Complex.IsDyadicBekolleBonami.forall_mem_Icc_isDyadicBekolleBonami_rpow`,
  `Complex.IsDyadicBekolleBonamiBp.exists_sub_lt`:
  power self-improvement and $B_{p-\varepsilon,\mathcal{D}(\alpha)}$ openness.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Auxiliary measure, dyadic square, and Hölder lemmas -/

private lemma diskArea_restrict_ball : diskArea.restrict (ball (0 : ℂ) 1) = diskArea := by
  rw [diskArea_def, Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]

private lemma diskArea_ball_eq_one : diskArea (ball (0 : ℂ) 1) = 1 := by
  rw [← carlesonSquare_len_one 0, diskArea_carlesonSquare zero_le_one le_rfl]; norm_num

private lemma dyadicSquare_zero_zero (α : ℝ) : dyadicSquare α 0 0 = ball (0 : ℂ) 1 := by
  rw [dyadicSquare_def]; simp [carlesonSquare_len_one]

private lemma dyadicSquare_inter_ball (α : ℝ) (n k : ℕ) :
    dyadicSquare α n k ∩ ball (0 : ℂ) 1 = dyadicSquare α n k :=
  Set.inter_eq_left.mpr carlesonSquare_subset_ball

private lemma ae_rpow_pos_lt_top {μ : Measure ℂ} {w : ℂ → ℝ≥0∞}
    (hw : ∀ᵐ z ∂μ, 0 < w z ∧ w z < ∞) (r : ℝ) :
    ∀ᵐ z ∂μ, 0 < w z ^ r ∧ w z ^ r < ∞ :=
  hw.mono fun z ⟨hz0, hztop⟩ ↦ ⟨ENNReal.rpow_pos hz0 hztop.ne, by
    rcases le_or_gt 0 r with hr | hr
    · exact ENNReal.rpow_lt_top_of_nonneg hr hztop.ne
    · rw [← neg_neg r, ENNReal.rpow_neg]
      exact ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos hz0 hztop.ne)⟩

private lemma two_le_two_rpow_mul {p B : ℝ} (hp : 1 ≤ p) (hB1 : 1 ≤ B) : (2 : ℝ) ≤ 2 ^ p * B := by
  simpa using mul_le_mul ((Real.rpow_one 2).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)) hB1 zero_le_one (by positivity)

private lemma diskArea_dyadicSquare_pos (α : ℝ) (n k : ℕ) : 0 < diskArea (dyadicSquare α n k) :=
  dyadicSquare_def α n k ▸
    diskArea_carlesonSquare_pos (by positivity) (pow_le_one₀ (by positivity) (by norm_num))

private lemma diskArea_dyadicTopHalf_pos (α : ℝ) (n k : ℕ) :
    0 < diskArea (dyadicTopHalf α (1 / 2) n k) := by
  have hS := diskArea_dyadicSquare_pos α n k
  have h4 := diskArea_carlesonSquare_le_four_mul_topHalf (a := α + (k : ℝ) / (2 : ℝ) ^ n)
    (len := (2 : ℝ)⁻¹ ^ n) (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
  rw [← dyadicSquare_def, ← dyadicTopHalf_def] at h4
  exact pos_iff_ne_zero.mpr fun h0 ↦ hS.ne' (nonpos_iff_eq_zero.mp (by rwa [h0, mul_zero] at h4))

private lemma dyadicSquare_subset_ancestor (α : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∀ k : ℕ, dyadicSquare α n k ⊆ dyadicSquare α m (k / 2 ^ (n - m)) := by
  induction n, hmn using Nat.le_induction with
  | base => intro k; simp
  | succ n _ ih =>
    intro k
    have hdiv : k / 2 / 2 ^ (n - m) = k / 2 ^ (n + 1 - m) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show n + 1 - m = n - m + 1 by omega]
    exact (dyadicSquare_subset_parent α n k).trans (by simpa [hdiv] using ih (k / 2))

private lemma diskArea_dyadicSquare_parent_le (α : ℝ) (m j : ℕ) :
    diskArea (dyadicSquare α m (j / 2)) ≤ 4 * diskArea (dyadicSquare α (m + 1) j) := by
  have hlen2 : 2 * (2 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ ^ m := by rw [pow_succ']; ring
  rw [dyadicSquare_def, dyadicSquare_def, ← hlen2]
  exact diskArea_carlesonSquare_two_mul_le _ _ (by positivity)
    (hlen2 ▸ pow_le_one₀ (by positivity) (by norm_num))

private lemma dyadicSquare_nested_or_disjoint {α : ℝ} {m₁ j₁ m₂ j₂ : ℕ}
    (hj₁ : j₁ < 2 ^ m₁) (hj₂ : j₂ < 2 ^ m₂) (hm : m₁ ≤ m₂)
    (hne : (dyadicSquare α m₁ j₁ ∩ dyadicSquare α m₂ j₂).Nonempty) :
    j₂ / 2 ^ (m₂ - m₁) = j₁ ∧ dyadicSquare α m₂ j₂ ⊆ dyadicSquare α m₁ j₁ := by
  obtain ⟨z, hz₁, hz₂⟩ := hne
  have hdiv_lt : j₂ / 2 ^ (m₂ - m₁) < 2 ^ m₁ := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hm]; exact hj₂
  have hjeq : j₂ / 2 ^ (m₂ - m₁) = j₁ := by
    by_contra hne_j
    exact Set.disjoint_left.mp (disjoint_dyadicArc α hdiv_lt hj₁ hne_j)
      (dyadicArc_subset_ancestor α hm j₂ hz₂.2.1) hz₁.2.1
  exact ⟨hjeq, by simpa [hjeq] using dyadicSquare_subset_ancestor α hm j₂⟩

private lemma dyadicGen_ge_of_mem_dyadicSquare {α : ℝ} {n₀ k₀ : ℕ} {z : ℂ}
    (hz : z ∈ dyadicSquare α n₀ k₀) : n₀ ≤ dyadicGen z := by
  obtain ⟨hzb, _, hzr⟩ := hz; obtain ⟨hr1, _⟩ := dyadicGen_radial_spec hzb; by_contra! hlt
  have hpow : (2 : ℝ)⁻¹ ^ n₀ ≤ (2 : ℝ)⁻¹ ^ (dyadicGen z + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
  rw [pow_succ'] at hpow; linarith

private lemma dyadicIdx_div_eq_of_mem_dyadicSquare {α : ℝ} {n₀ k₀ : ℕ} (hk₀ : k₀ < 2 ^ n₀)
    {z : ℂ} (hz : z ∈ dyadicSquare α n₀ k₀) :
    dyadicIdx α z / 2 ^ (dyadicGen z - n₀) = k₀ := by
  have hn₀ := dyadicGen_ge_of_mem_dyadicSquare hz
  have hdiv_lt : dyadicIdx α z / 2 ^ (dyadicGen z - n₀) < 2 ^ n₀ := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hn₀]
    exact dyadicIdx_lt_two_pow α z
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_dyadicArc α hdiv_lt hk₀ hne)
    (dyadicArc_subset_ancestor α hn₀ (dyadicIdx α z)
      (mem_dyadicTopHalf_dyadicGen_dyadicIdx α hz.1).2.1) hz.2.1

private lemma lintegral_pos_of_ae_pos {E : Set ℂ} (hE_pos : 0 < diskArea E)
    {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w diskArea) (hw_pos : ∀ᵐ z ∂diskArea, 0 < w z) :
    0 < ∫⁻ z in E, w z ∂diskArea := by
  by_contra! h0; rw [nonpos_iff_eq_zero] at h0
  have hfalse : ∀ᵐ z ∂diskArea.restrict E, False := by
    filter_upwards [(lintegral_eq_zero_iff' hw_meas.restrict).mp h0,
      ae_mono Measure.restrict_le_self hw_pos] with z hz0 hzpos using hzpos.ne' hz0
  exact hE_pos.ne' (by simpa [ae_iff] using hfalse)

private lemma lintegral_rpow_avg_mono {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {f : ℂ → ℝ≥0∞} (hf : AEMeasurable f μ) {q r : ℝ} (hq0 : 0 < q) (hqr : q ≤ r) :
    (∫⁻ z, f z ^ q ∂μ) ^ (1 / q) ≤ (∫⁻ z, f z ^ r ∂μ) ^ (1 / r) := by
  rcases eq_or_lt_of_le hqr with rfl | hlt; · rfl
  let a : ℝ := r / q
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (.conjExponent ((one_lt_div hq0).mpr hlt))
    (hf.pow_const q) (aemeasurable_const : AEMeasurable (fun _ : ℂ ↦ (1 : ℝ≥0∞)) μ)
  change _ ≤ _ * (∫⁻ _, (1 : ℝ≥0∞) ^ _ ∂μ) ^ (1 / _) at hholder
  simp only [Pi.mul_apply, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one] at hholder
  simp_rw [show ∀ z, (f z ^ q) ^ (r / q) = f z ^ r from fun z ↦ by
    rw [← ENNReal.rpow_mul]; congr 1; field_simp [hq0.ne']] at hholder
  have hle := ENNReal.rpow_le_rpow hholder (one_div_nonneg.mpr hq0.le)
  rwa [← ENNReal.rpow_mul, show (1 / a) * (1 / q) = 1 / r by
    dsimp [a]; field_simp [hq0.ne', (hq0.trans hlt).ne']] at hle

/-! ### Quantitative $B_1 \subseteq B_p$ inclusion -/

/-- For every measurable `Ω` and every `p > 1`, the dyadic $B_{p,\mathcal{D}(\alpha),\Omega}$
characteristic is bounded above by the dyadic $B_{1,\mathcal{D}(\alpha),\Omega}$ characteristic:
`dyadicBekolleBonamiChar α Ω p w ≤ dyadicBekolleBonamiB1Char α Ω w`. -/
theorem IsDyadicBekolleBonamiB1.dyadicBekolleBonamiChar_le {α : ℝ} {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ≥0∞}
    (hw : IsDyadicBekolleBonamiB1 α Ω w) :
    dyadicBekolleBonamiChar α Ω p w ≤ dyadicBekolleBonamiB1Char α Ω w := by
  rw [isDyadicBekolleBonamiB1_iff] at hw; rcases hw with ⟨hw_fin, hw_int, _⟩
  rw [dyadicBekolleBonamiB1Char_def]; refine le_sInf fun C hC ↦ ?_
  rcases eq_or_ne C ⊤ with rfl | hCtop; · exact le_top
  rw [dyadicBekolleBonamiChar_def]; refine iSup₂_le fun n k ↦ iSup_le fun hk ↦ ?_
  let S := dyadicSquare α n k; let avg : ℝ≥0∞ := (diskArea S)⁻¹ * ∫⁻ z in S ∩ Ω, w z ∂diskArea
  have hS_pos := diskArea_dyadicSquare_pos α n k; have hS_top := measure_lt_top diskArea S
  by_cases havg0 : avg = 0
  · change avg * _ ≤ _; rw [havg0, zero_mul]; exact zero_le
  · have havg_pos := pos_iff_ne_zero.mpr havg0
    have havg_top : avg < ∞ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hS_pos)
      ((lintegral_mono_set Set.inter_subset_right).trans_lt hw_int)
    have hsub : diskArea.restrict (S ∩ Ω) ≤ diskArea.restrict Ω :=
      Measure.restrict_mono Set.inter_subset_right le_rfl
    have hae_le : ∀ᵐ ζ ∂diskArea.restrict (S ∩ Ω),
        w ζ ^ (-1 / (p - 1)) ≤ (C * avg⁻¹) ^ (1 / (p - 1)) := by
      filter_upwards [ae_restrict_mem (measurableSet_carlesonSquare.inter hΩ),
        ae_mono hsub hw_fin, ae_mono hsub hC] with ζ hζ ⟨hw0, hwtop⟩ hmax
      have havg_le : avg ≤ C * w ζ := by
        refine le_trans ?_ hmax; rw [dyadicBekolleBonamiMaximal_def]
        exact le_iSup₂_of_le n k (le_iSup₂_of_le hk hζ le_rfl)
      have hinv : (w ζ)⁻¹ ≤ C * avg⁻¹ := calc
        (w ζ)⁻¹ = avg⁻¹ * (avg * (w ζ)⁻¹) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel havg_pos.ne' havg_top.ne, one_mul]
        _ ≤ avg⁻¹ * ((C * w ζ) * (w ζ)⁻¹) := mul_le_mul' le_rfl (mul_le_mul' havg_le le_rfl)
        _ = C * avg⁻¹ := by
          rw [mul_assoc C, ENNReal.mul_inv_cancel hw0.ne' hwtop.ne, mul_one, mul_comm]
      simpa only [← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul, neg_div] using
        ENNReal.rpow_le_rpow hinv (by positivity)
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp
    have hint_le : (diskArea S)⁻¹ * ∫⁻ ζ in S ∩ Ω, w ζ ^ (-1 / (p - 1)) ∂diskArea ≤
        (C * avg⁻¹) ^ (1 / (p - 1)) := by
      calc (diskArea S)⁻¹ * ∫⁻ ζ in S ∩ Ω, w ζ ^ (-1 / (p - 1)) ∂diskArea
          ≤ (diskArea S)⁻¹ * ((C * avg⁻¹) ^ (1 / (p - 1)) * diskArea (S ∩ Ω)) :=
            mul_le_mul' le_rfl ((lintegral_mono_ae hae_le).trans_eq (setLIntegral_const _ _))
        _ = ((diskArea S)⁻¹ * diskArea (S ∩ Ω)) * (C * avg⁻¹) ^ (1 / (p - 1)) := by ring
        _ ≤ 1 * (C * avg⁻¹) ^ (1 / (p - 1)) := mul_le_mul' ((mul_le_mul' le_rfl
            (measure_mono Set.inter_subset_left)).trans_eq
            (ENNReal.inv_mul_cancel hS_pos.ne' hS_top.ne)) le_rfl
        _ = _ := one_mul _
    have hrpow_le := (ENNReal.rpow_le_rpow hint_le hp_sub.le).trans_eq
      (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_sub.ne', ENNReal.rpow_one])
    exact (mul_le_mul' le_rfl hrpow_le).trans_eq (by
      rw [mul_comm C avg⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel havg_pos.ne' havg_top.ne, one_mul])

/-- Every $B_{1,\mathcal{D}(\alpha),\Omega}$ weight on a measurable set `Ω` belongs to
$B_{p,\mathcal{D}(\alpha),\Omega}$ for every `p > 1`. -/
theorem IsDyadicBekolleBonamiB1.isDyadicBekolleBonamiBp {α : ℝ} {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ≥0∞}
    (hw : IsDyadicBekolleBonamiB1 α Ω w) : IsDyadicBekolleBonamiBp α Ω p w :=
  ⟨hp, hw.1, hw.2.1,
    (hw.dyadicBekolleBonamiChar_le hΩ hp).trans_lt hw.dyadicBekolleBonamiB1Char_lt_top⟩

/-- Every $B_{1,\mathcal{D}(\alpha),\Omega}$ weight on a measurable set `Ω` belongs to
$B_{2,\mathcal{D}(\alpha),\Omega}$. -/
theorem IsDyadicBekolleBonamiB1.isDyadicBekolleBonamiBp_two {α : ℝ} {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) {w : ℂ → ℝ≥0∞} (hw : IsDyadicBekolleBonamiB1 α Ω w) :
    IsDyadicBekolleBonamiBp α Ω 2 w :=
  hw.isDyadicBekolleBonamiBp hΩ one_lt_two

private lemma measure_rpow_le_holder_prod {E : Set ℂ} {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞) :
    diskArea E ^ p ≤ (∫⁻ z in E, w z ∂diskArea) *
      (∫⁻ z in E, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) := by
  have hp_pos := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp
  have hE_ae : ∀ᵐ z ∂diskArea.restrict E, (1 : ℝ≥0∞) = w z ^ (1 / p) * w z ^ (-1 / p) := by
    filter_upwards [ae_mono Measure.restrict_le_self hw_fin] with z ⟨hz0, hztop⟩
    rw [← ENNReal.rpow_add _ _ hz0.ne' hztop.ne, show 1 / p + -1 / p = 0 by ring, ENNReal.rpow_zero]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskArea.restrict E) (.conjExponent hp)
    (hw_meas.restrict.pow_const (1 / p)) (hw_meas.restrict.pow_const (-1 / p))
  simp only [Pi.mul_apply] at hholder
  dsimp only [Real.conjExponent] at hholder
  simp_rw [show ∀ z, (w z ^ (1 / p)) ^ p = w z from fun z ↦ by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one],
    show ∀ z, (w z ^ (-1 / p)) ^ (p / (p - 1)) = w z ^ (-1 / (p - 1)) from fun z ↦ by
      rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp_pos.ne', hp1.ne']] at hholder
  rw [one_div_div] at hholder
  have hpow := ENNReal.rpow_le_rpow (((by rw [← setLIntegral_one]; exact lintegral_congr_ae hE_ae) :
    diskArea E = _).le.trans hholder) hp_pos.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, div_mul_cancel₀ _ hp_pos.ne'] at hpow

/-- On `ball 0 1`, any `IsDyadicBekolleBonamiBp` weight has characteristic at least `1`. -/
theorem one_le_dyadicBekolleBonamiChar_ball {α : ℝ} {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w) :
    1 ≤ dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w := by
  rw [isDyadicBekolleBonamiBp_iff, diskArea_restrict_ball] at hw
  have hpow := diskArea_ball_eq_one ▸
    measure_rpow_le_holder_prod (E := ball (0 : ℂ) 1) hw.1 hw_meas hw.2.1
  rw [ENNReal.one_rpow] at hpow
  refine hpow.trans ?_; rw [dyadicBekolleBonamiChar_def]
  refine le_iSup₂_of_le 0 0 (le_iSup_of_le (by norm_num) ?_)
  rw [dyadicSquare_zero_zero, diskArea_ball_eq_one, inv_one, one_mul, one_mul, Set.inter_self]

/-- On `ball 0 1`, any `IsDyadicBekolleBonamiB1` weight has characteristic at least `1`. -/
theorem one_le_dyadicBekolleBonamiB1Char_ball {α : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w) :
    1 ≤ dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w :=
  (one_le_dyadicBekolleBonamiChar_ball hw_meas
    (hw.isDyadicBekolleBonamiBp_two isOpen_ball.measurableSet)).trans
    (hw.dyadicBekolleBonamiChar_le isOpen_ball.measurableSet one_lt_two)

/-! ### Explicit Reverse Hölder constants and Calderón–Zygmund stopping-time machinery -/

/-- Explicit dyadic reverse Hölder exponent `1 + log (1 + (2 ^ p * B)⁻¹ / 2) / log 8`,
depending solely on `p` and the Békollé–Bonami characteristic bound `B`. -/
noncomputable def dyadicReverseHolderExp (p B : ℝ) : ℝ :=
  1 + Real.log (1 + (2 ^ p * B)⁻¹ / 2) / Real.log 8

lemma dyadicReverseHolderExp_def (p B : ℝ) :
    dyadicReverseHolderExp p B = 1 + Real.log (1 + (2 ^ p * B)⁻¹ / 2) / Real.log 8 := rfl

/-- Explicit dyadic reverse Hölder constant `8 * C * (1 + 4 * (2 ^ p * B))`, depending solely on
`p`, the Békollé–Bonami bound `B`, and the $3/4$-top-half constant `C`. -/
noncomputable def dyadicReverseHolderConst (p B : ℝ) (C : ℝ≥0) : ℝ :=
  8 * (C : ℝ) * (1 + 4 * (2 ^ p * B))

lemma dyadicReverseHolderConst_def (p B : ℝ) (C : ℝ≥0) :
    dyadicReverseHolderConst p B C = 8 * (C : ℝ) * (1 + 4 * (2 ^ p * B)) := rfl

lemma one_lt_dyadicReverseHolderExp (p : ℝ) {B : ℝ} (hB : 0 < B) :
    1 < dyadicReverseHolderExp p B := by
  rw [dyadicReverseHolderExp_def]
  have hD : 0 < 2 ^ p * B := mul_pos (Real.rpow_pos_of_pos (by norm_num) p) hB
  linarith [div_pos (Real.log_pos (by linarith [inv_pos.mpr hD] : 1 < 1 + (2 ^ p * B)⁻¹ / 2))
    (Real.log_pos (by norm_num : (1 : ℝ) < 8))]

lemma dyadicReverseHolderExp_lt_two {p B : ℝ} (hp : 0 ≤ p) (hB : 1 ≤ B) :
    dyadicReverseHolderExp p B < 2 := by
  rw [dyadicReverseHolderExp_def]
  have hD1 : 1 ≤ 2 ^ p * B :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hp) hB
  have hlog_lt := Real.log_lt_log (by linarith [inv_pos.mpr (zero_lt_one.trans_le hD1)])
    (by linarith [inv_le_one_of_one_le₀ hD1] : 1 + (2 ^ p * B)⁻¹ / 2 < 8)
  linarith [(div_lt_one (Real.log_pos (by norm_num : (1 : ℝ) < 8))).mpr hlog_lt]

lemma dyadicReverseHolderConst_pos (p : ℝ) {B : ℝ} (hB : 0 < B) {C : ℝ≥0} (hC : 1 ≤ C) :
    0 < dyadicReverseHolderConst p B C := by
  rw [dyadicReverseHolderConst_def]
  have hC_pos : (0 : ℝ) < (C : ℝ) := zero_lt_one.trans_le hC
  have hD : 0 < 2 ^ p * B := mul_pos (Real.rpow_pos_of_pos (by norm_num) p) hB; positivity

private noncomputable def dyadicAvg (α : ℝ) (w : ℂ → ℝ≥0∞) (m j : ℕ) : ℝ≥0∞ :=
  (diskArea (dyadicSquare α m j))⁻¹ * ∫⁻ z in dyadicSquare α m j, w z ∂diskArea

private lemma lintegral_dyadicSquare_eq (α : ℝ) (w : ℂ → ℝ≥0∞) (m j : ℕ) :
    ∫⁻ z in dyadicSquare α m j, w z ∂diskArea =
      dyadicAvg α w m j * diskArea (dyadicSquare α m j) := by
  dsimp [dyadicAvg]; rw [mul_comm, ← mul_assoc,
    ENNReal.mul_inv_cancel (diskArea_dyadicSquare_pos α m j).ne' (measure_lt_top diskArea _).ne,
    one_mul]

private noncomputable def QualSq (α : ℝ) (n₀ k₀ : ℕ) (w : ℂ → ℝ≥0∞) (t : ℝ≥0∞) (m j : ℕ) :
    Prop := n₀ ≤ m ∧ j < 2 ^ m ∧ j / 2 ^ (m - n₀) = k₀ ∧ t < dyadicAvg α w m j

private noncomputable def MaxQualSq (α : ℝ) (n₀ k₀ : ℕ) (w : ℂ → ℝ≥0∞) (t : ℝ≥0∞) (m j : ℕ) :
    Prop :=
  QualSq α n₀ k₀ w t m j ∧ ∀ m', n₀ ≤ m' → m' < m → ¬ QualSq α n₀ k₀ w t m' (j / 2 ^ (m - m'))

private noncomputable def stopSet (α : ℝ) (n₀ k₀ : ℕ) (w : ℂ → ℝ≥0∞) (t : ℝ≥0∞) : Set ℂ :=
  ⋃ (m : ℕ) (j : ℕ) (_ : QualSq α n₀ k₀ w t m j), dyadicSquare α m j

private lemma measurableSet_stopSet (α : ℝ) (n₀ k₀ : ℕ) (w : ℂ → ℝ≥0∞) (t : ℝ≥0∞) :
    MeasurableSet (stopSet α n₀ k₀ w t) :=
  MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_carlesonSquare

private lemma stopSet_subset (α : ℝ) (n₀ k₀ : ℕ) (w : ℂ → ℝ≥0∞) (t : ℝ≥0∞) :
    stopSet α n₀ k₀ w t ⊆ dyadicSquare α n₀ k₀ := by
  rintro z hz; simp only [stopSet, mem_iUnion, exists_prop] at hz
  rcases hz with ⟨m, j, ⟨hm, _, hdiv, _⟩, hzS⟩
  exact hdiv ▸ dyadicSquare_subset_ancestor α hm j hzS

private lemma stopSet_anti {α : ℝ} {n₀ k₀ : ℕ} {w : ℂ → ℝ≥0∞} {t₁ t₂ : ℝ≥0∞}
    (ht : t₁ ≤ t₂) : stopSet α n₀ k₀ w t₂ ⊆ stopSet α n₀ k₀ w t₁ := by
  rintro z hz; simp only [stopSet, mem_iUnion, exists_prop] at hz ⊢
  rcases hz with ⟨m, j, ⟨hm, hj, hdiv, havg⟩, hzS⟩
  exact ⟨m, j, ⟨hm, hj, hdiv, lt_of_le_of_lt ht havg⟩, hzS⟩

private lemma maxQualSq_disjoint (α : ℝ) (n₀ k₀ : ℕ) (w : ℂ → ℝ≥0∞) (t : ℝ≥0∞) :
    Pairwise (Function.onFun Disjoint fun p : ℕ × ℕ ↦
      @ite _ (MaxQualSq α n₀ k₀ w t p.1 p.2) (Classical.propDecidable _)
        (dyadicSquare α p.1 p.2) ∅) := by
  have hle : ∀ {m₁ j₁ m₂ j₂}, MaxQualSq α n₀ k₀ w t m₁ j₁ → MaxQualSq α n₀ k₀ w t m₂ j₂ →
      m₁ ≤ m₂ → (m₁, j₁) ≠ (m₂, j₂) → Disjoint (dyadicSquare α m₁ j₁) (dyadicSquare α m₂ j₂) := by
    intro m₁ j₁ m₂ j₂ h1 h2 hm hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
    obtain ⟨hdiv, _⟩ := dyadicSquare_nested_or_disjoint h1.1.2.1 h2.1.2.1 hm ⟨z, hz₁, hz₂⟩
    rcases eq_or_lt_of_le hm with rfl | hlt
    · simp only [Nat.sub_self, pow_zero, Nat.div_one] at hdiv; exact hne (Prod.ext rfl hdiv.symm)
    · exact h2.2 m₁ h1.1.1 hlt (hdiv ▸ h1.1)
  intro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ hne; dsimp only [Function.onFun]; split_ifs with h1 h2
  · rcases le_total m₁ m₂ with hm | hm
    exacts [hle h1 h2 hm hne, (hle h2 h1 hm hne.symm).symm]
  exacts [disjoint_bot_right, disjoint_bot_left, disjoint_bot_left]

private lemma stopSet_eq_iUnion_maxQualSq (α : ℝ) (n₀ k₀ : ℕ) (w : ℂ → ℝ≥0∞) (t : ℝ≥0∞) :
    stopSet α n₀ k₀ w t = ⋃ p : ℕ × ℕ,
      @ite _ (MaxQualSq α n₀ k₀ w t p.1 p.2) (Classical.propDecidable _)
        (dyadicSquare α p.1 p.2) ∅ := by
  classical
  ext z; constructor
  · intro hz; have hex : ∃ m j, QualSq α n₀ k₀ w t m j ∧ z ∈ dyadicSquare α m j := by
      simpa [stopSet] using hz
    obtain ⟨j₀, hq₀, hz₀⟩ := Nat.find_spec hex
    have hmax : MaxQualSq α n₀ k₀ w t (Nat.find hex) j₀ := ⟨hq₀, fun m' _ hlt hq' ↦
      Nat.find_min hex hlt ⟨j₀ / 2 ^ (Nat.find hex - m'), hq',
        dyadicSquare_subset_ancestor α hlt.le j₀ hz₀⟩⟩
    refine mem_iUnion.mpr ⟨(Nat.find hex, j₀), ?_⟩
    split_ifs with h <;> [exact hz₀; exact (h hmax).elim]
  · intro hz; obtain ⟨⟨m, j⟩, hz'⟩ := mem_iUnion.mp hz; dsimp only at hz'
    split_ifs at hz' with hmax
    · simp only [stopSet, mem_iUnion, exists_prop]; exact ⟨m, j, hmax.1, hz'⟩
    · exact (notMem_empty z hz').elim

private lemma dyadicAvg_le_four_mul_of_maxQualSq {α : ℝ} {n₀ k₀ : ℕ} {w : ℂ → ℝ≥0∞}
    {t : ℝ≥0∞} (ht : dyadicAvg α w n₀ k₀ ≤ t) {m j : ℕ} (hmax : MaxQualSq α n₀ k₀ w t m j) :
    dyadicAvg α w m j ≤ 4 * t := by
  rcases hmax with ⟨⟨hm, hj, hdiv, hgt⟩, hmin⟩
  have hmn₀ : n₀ < m := lt_of_le_of_ne hm (by
    rintro rfl; simp only [Nat.sub_self, pow_zero, Nat.div_one] at hdiv; subst hdiv
    exact (hgt.trans_le ht).false)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hm'n₀ : n₀ ≤ m' := by omega
  have hnot_par := hmin m' hm'n₀ (Nat.lt_succ_self m')
  rw [show m'.succ - m' = 1 by omega, pow_one] at hnot_par
  have hdiv_par : (j / 2) / 2 ^ (m' - n₀) = k₀ := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ', show m' - n₀ + 1 = m'.succ - n₀ by omega, hdiv]
  have havg_par : dyadicAvg α w m' (j / 2) ≤ t := by
    by_contra! hlt
    exact hnot_par ⟨hm'n₀, by rw [Nat.succ_eq_add_one, pow_succ'] at hj; omega, hdiv_par, hlt⟩
  have hS_pos := diskArea_dyadicSquare_pos α (m' + 1) j
  have hS_top := measure_lt_top diskArea (dyadicSquare α (m' + 1) j)
  calc dyadicAvg α w (m' + 1) j
      ≤ (diskArea (dyadicSquare α (m' + 1) j))⁻¹ *
          (dyadicAvg α w m' (j / 2) * diskArea (dyadicSquare α m' (j / 2))) := by
        rw [← lintegral_dyadicSquare_eq]
        exact mul_le_mul' le_rfl (lintegral_mono_set (dyadicSquare_subset_parent α m' j))
    _ ≤ (diskArea (dyadicSquare α (m' + 1) j))⁻¹ *
          (t * (4 * diskArea (dyadicSquare α (m' + 1) j))) :=
        mul_le_mul' le_rfl (mul_le_mul' havg_par (diskArea_dyadicSquare_parent_le α m' j))
    _ = ((diskArea (dyadicSquare α (m' + 1) j))⁻¹ * diskArea (dyadicSquare α (m' + 1) j)) *
          (4 * t) := by ring
    _ = 4 * t := by rw [ENNReal.inv_mul_cancel hS_pos.ne' hS_top.ne, one_mul]

private lemma ae_le_four_mul_const_mul_avg {α : ℝ} {C : ℝ≥0} {w : ℂ → ℝ≥0∞}
    (hw_const : IsAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w) :
    ∀ᵐ z ∂diskArea, w z ≤ 4 * (C : ℝ≥0∞) * dyadicAvg α w (dyadicGen z) (dyadicIdx α z) := by
  rw [isAlmostConstOnTopHalvesWith_iff] at hw_const; rcases hw_const with ⟨_, _, halm⟩
  have hae_tile : ∀ p : ℕ × ℕ, ∀ᵐ z ∂diskArea, z ∈ dyadicTopHalf α (1 / 2) p.1 p.2 →
      p.2 < 2 ^ p.1 → w z ≤ 4 * (C : ℝ≥0∞) * dyadicAvg α w p.1 p.2 := fun ⟨n, k⟩ ↦ by
    by_cases hk : k < 2 ^ n
    · let T := dyadicTopHalf α (1 / 2) n k; let S := dyadicSquare α n k
      have hT_pos := diskArea_dyadicTopHalf_pos α n k; have hT_top := measure_lt_top diskArea T
      have hT_sub : T ⊆ dyadicTopHalf α (3 / 4) n k ∩ ball (0 : ℂ) 1 := Set.subset_inter
        (by dsimp [T]; rw [dyadicTopHalf_def, dyadicTopHalf_def]
            exact carlesonTopHalf_mono (by norm_num) (by positivity))
        (carlesonTopHalf_subset_carlesonSquare.trans carlesonSquare_subset_ball)
      have hsub := Measure.restrict_mono (μ := diskArea) hT_sub le_rfl
      have hrat : ∀ᵐ z ∂diskArea.restrict T, ∀ᵐ ζ ∂diskArea.restrict T, w z ≤ (C : ℝ≥0∞) * w ζ :=
        ae_mono hsub ((halm n k hk).mono fun z hz ↦ ae_mono hsub hz)
      have hae_T : ∀ᵐ z ∂diskArea.restrict T, w z ≤ 4 * (C : ℝ≥0∞) * dyadicAvg α w n k := by
        filter_upwards [hrat] with z hz
        refine (ENNReal.mul_le_mul_iff_left hT_pos.ne' hT_top.ne).mp ?_
        calc w z * diskArea T = ∫⁻ _ in T, w z ∂diskArea := by rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ ζ in T, (C : ℝ≥0∞) * w ζ ∂diskArea := lintegral_mono_ae hz
          _ = (C : ℝ≥0∞) * ∫⁻ ζ in T, w ζ ∂diskArea := lintegral_const_mul' _ _ (by simp)
          _ ≤ (C : ℝ≥0∞) * ∫⁻ ζ in S, w ζ ∂diskArea :=
              mul_le_mul' le_rfl (lintegral_mono_set carlesonTopHalf_subset_carlesonSquare)
          _ = (C : ℝ≥0∞) * (dyadicAvg α w n k * diskArea S) := by rw [lintegral_dyadicSquare_eq]
          _ ≤ (C : ℝ≥0∞) * (dyadicAvg α w n k * (4 * diskArea T)) := by
              refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
              dsimp [S, T]; rw [dyadicSquare_def, dyadicTopHalf_def]
              exact diskArea_carlesonSquare_le_four_mul_topHalf (by positivity)
                (pow_le_one₀ (by positivity) (by norm_num))
          _ = _ := by ring
      exact ((ae_restrict_iff' measurableSet_carlesonTopHalf).mp hae_T).mono fun z hz hzT _ ↦ hz hzT
    · exact Filter.Eventually.of_forall fun _ _ hlt ↦ (hk hlt).elim
  filter_upwards [diskArea_restrict_ball ▸ ae_restrict_mem isOpen_ball.measurableSet,
    ae_all_iff.mpr hae_tile] with z hzb hzall
  exact hzall (dyadicGen z, dyadicIdx α z)
    (mem_dyadicTopHalf_dyadicGen_dyadicIdx α hzb) (dyadicIdx_lt_two_pow α z)

private lemma ae_le_four_mul_const_mul_thresh_on_diff {α : ℝ} {C : ℝ≥0} {w : ℂ → ℝ≥0∞}
    (hw_const : IsAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w)
    {n₀ k₀ : ℕ} (hk₀ : k₀ < 2 ^ n₀) (t : ℝ≥0∞) :
    ∀ᵐ z ∂diskArea.restrict (dyadicSquare α n₀ k₀ \ stopSet α n₀ k₀ w t),
      w z ≤ 4 * (C : ℝ≥0∞) * t := by
  have hmeas : MeasurableSet (dyadicSquare α n₀ k₀ \ stopSet α n₀ k₀ w t) :=
    measurableSet_carlesonSquare.diff (measurableSet_stopSet α n₀ k₀ w t)
  filter_upwards [ae_restrict_mem hmeas,
    ae_mono Measure.restrict_le_self (ae_le_four_mul_const_mul_avg hw_const)] with z ⟨hzS, hzU⟩ hwz
  refine hwz.trans (mul_le_mul' le_rfl ?_); by_contra! hgt; apply hzU
  simp only [stopSet, mem_iUnion, exists_prop]
  exact ⟨dyadicGen z, dyadicIdx α z, ⟨dyadicGen_ge_of_mem_dyadicSquare hzS,
    dyadicIdx_lt_two_pow α z, dyadicIdx_div_eq_of_mem_dyadicSquare hk₀ hzS, hgt⟩,
    carlesonTopHalf_subset_carlesonSquare (mem_dyadicTopHalf_dyadicGen_dyadicIdx α hzS.1)⟩

private lemma square_char_le {α p : ℝ} {w : ℂ → ℝ≥0∞} {n k : ℕ} (hk : k < 2 ^ n) :
    ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k, w z ∂diskArea) *
      ((diskArea (dyadicSquare α n k))⁻¹ *
        ∫⁻ ζ in dyadicSquare α n k, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w := by
  rw [dyadicBekolleBonamiChar_def]
  exact le_iSup₂_of_le n k (le_iSup_of_le hk (by rw [dyadicSquare_inter_ball]))

private lemma dyadicSquare_measure_comparison {α p B : ℝ} (hp : 1 < p) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞)
    (hB : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ≤ ENNReal.ofReal B)
    {m j : ℕ} (hj : j < 2 ^ m) {E : Set ℂ} (hES : E ⊆ dyadicSquare α m j)
    (hSE : diskArea (dyadicSquare α m j) ≤ 2 * diskArea E) :
    ∫⁻ z in dyadicSquare α m j, w z ∂diskArea ≤
      ENNReal.ofReal (2 ^ p * B) * ∫⁻ z in E, w z ∂diskArea := by
  let S := dyadicSquare α m j
  have hS_pos := diskArea_dyadicSquare_pos α m j; have hS_top := measure_lt_top diskArea S
  have hp_pos := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp
  have hEp_le := (measure_rpow_le_holder_prod (E := E) hp hw_meas hw_fin).trans
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (lintegral_mono_set hES) hp1.le))
  have hS_pow_pos : 0 < (diskArea S) ^ p := ENNReal.rpow_pos hS_pos hS_top.ne
  have hS_pow_top : (diskArea S) ^ p < ∞ := ENNReal.rpow_lt_top_of_nonneg hp_pos.le hS_top.ne
  have hc : (diskArea S) ^ p * ((diskArea S)⁻¹ * ((diskArea S)⁻¹) ^ (p - 1)) = 1 := by
    have h1 : (diskArea S)⁻¹ * ((diskArea S)⁻¹) ^ (p - 1) = ((diskArea S) ^ p)⁻¹ := by
      conv_lhs => lhs; rw [← ENNReal.rpow_one (diskArea S)⁻¹]
      rw [← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.mpr hS_top.ne)
        (ENNReal.inv_lt_top.mpr hS_pos).ne, show (1 : ℝ) + (p - 1) = p by ring, ENNReal.inv_rpow]
    rw [h1, ENNReal.mul_inv_cancel hS_pow_pos.ne' hS_pow_top.ne]
  have hmul : (diskArea S) ^ p * ∫⁻ z in S, w z ∂diskArea ≤
      (diskArea S) ^ p * (ENNReal.ofReal (2 ^ p * B) * ∫⁻ z in E, w z ∂diskArea) := by
    calc (diskArea S) ^ p * ∫⁻ z in S, w z ∂diskArea
        ≤ ((2 : ℝ≥0∞) ^ p * diskArea E ^ p) * ∫⁻ z in S, w z ∂diskArea :=
          mul_le_mul' ((ENNReal.rpow_le_rpow hSE hp_pos.le).trans_eq
            (ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le)) le_rfl
      _ ≤ (2 : ℝ≥0∞) ^ p * ((∫⁻ z in E, w z ∂diskArea) *
            (∫⁻ z in S, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) * ∫⁻ z in S, w z ∂diskArea :=
          mul_le_mul' (mul_le_mul' le_rfl hEp_le) le_rfl
      _ = (diskArea S) ^ p * ((2 : ℝ≥0∞) ^ p *
            (((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) *
              ((diskArea S)⁻¹ * ∫⁻ z in S, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1))) *
            ∫⁻ z in E, w z ∂diskArea := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le]
          calc _ = ((diskArea S) ^ p * ((diskArea S)⁻¹ * ((diskArea S)⁻¹) ^ (p - 1))) *
                ((2 : ℝ≥0∞) ^ p * ((∫⁻ z in E, w z ∂diskArea) *
                  (∫⁻ z in S, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) *
                  ∫⁻ z in S, w z ∂diskArea) := by rw [hc, one_mul]
            _ = _ := by ring
      _ ≤ (diskArea S) ^ p * ((2 : ℝ≥0∞) ^ p * ENNReal.ofReal B) * ∫⁻ z in E, w z ∂diskArea :=
          mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' le_rfl ((square_char_le hj).trans hB))) le_rfl
      _ = _ := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) p),
            ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp_pos.le]; norm_num; ring
  exact (ENNReal.mul_le_mul_iff_right hS_pow_pos.ne' hS_pow_top.ne).mp hmul

private lemma lintegral_stopSet_piece_le {α p B : ℝ} (hp : 1 < p) (hB1 : 1 ≤ B)
    {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w diskArea)
    (hw_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞)
    (hB : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ≤ ENNReal.ofReal B)
    {n₀ k₀ : ℕ} (hw_int : ∫⁻ z in dyadicSquare α n₀ k₀, w z ∂diskArea < ∞)
    {t : ℝ≥0∞} (ht0 : 0 < t) (httop : t < ∞) (ht_avg : dyadicAvg α w n₀ k₀ ≤ t)
    {m j : ℕ} (hmax : MaxQualSq α n₀ k₀ w t m j) :
    ∫⁻ z in dyadicSquare α m j ∩ stopSet α n₀ k₀ w (8 * t), w z ∂diskArea ≤
      ENNReal.ofReal (1 - (2 ^ p * B)⁻¹) * ∫⁻ z in dyadicSquare α m j, w z ∂diskArea := by
  classical
  let S' := stopSet α n₀ k₀ w (8 * t); let K := dyadicSquare α m j
  have hS'_meas := measurableSet_stopSet α n₀ k₀ w (8 * t)
  have hK_meas : MeasurableSet K := measurableSet_carlesonSquare
  let D : ℝ := 2 ^ p * B; have hD2 : 2 ≤ D := two_le_two_rpow_mul hp.le hB1
  have hD_pos : 0 < D := by linarith
  let fsub : ℕ × ℕ → Set ℂ := fun q ↦
    if MaxQualSq α n₀ k₀ w (8 * t) q.1 q.2 ∧ dyadicSquare α q.1 q.2 ⊆ K then
      dyadicSquare α q.1 q.2 else ∅
  have hfsub_meas : ∀ q, MeasurableSet (fsub q) := fun q ↦ by
    dsimp [fsub]; split_ifs <;> [exact measurableSet_carlesonSquare; exact MeasurableSet.empty]
  have hfsub_disj : Pairwise (Function.onFun Disjoint fsub) := fun q₁ q₂ hne ↦
    (maxQualSq_disjoint α n₀ k₀ w (8 * t) hne).mono
      (by dsimp [fsub]; split_ifs with h1 h2 <;>
        first | exact le_rfl | exact empty_subset _ | exact (h2 h1.1).elim)
      (by dsimp [fsub]; split_ifs with h1 h2 <;>
        first | exact le_rfl | exact empty_subset _ | exact (h2 h1.1).elim)
  have hKS'_sub : K ∩ S' ⊆ ⋃ q : ℕ × ℕ, fsub q := by
    intro z ⟨hzK, hzS'⟩; dsimp [S'] at hzS'; rw [stopSet_eq_iUnion_maxQualSq] at hzS'
    obtain ⟨⟨m', j'⟩, hz'⟩ := mem_iUnion.mp hzS'; dsimp only at hz'; split_ifs at hz' with hmax'
    · have hlt_m : m < m' := by
        by_contra! hm_le
        obtain ⟨hdiv, _⟩ :=
          dyadicSquare_nested_or_disjoint hmax'.1.2.1 hmax.1.2.1 hm_le ⟨z, hz', hzK⟩
        rcases eq_or_lt_of_le hm_le with rfl | hm_lt
        · simp only [Nat.sub_self, pow_zero, Nat.div_one] at hdiv; subst hdiv
          exact (hmax'.1.2.2.2.trans_le (dyadicAvg_le_four_mul_of_maxQualSq ht_avg hmax)).not_gt
            ((ENNReal.mul_lt_mul_iff_left ht0.ne' httop.ne).mpr (by norm_num))
        · exact hmax.2 m' hmax'.1.1 hm_lt (hdiv ▸ ⟨hmax'.1.1, hmax'.1.2.1, hmax'.1.2.2.1,
            lt_of_le_of_lt (le_mul_of_one_le_left zero_le (by norm_num)) hmax'.1.2.2.2⟩)
      refine mem_iUnion.mpr ⟨(m', j'), ?_⟩; dsimp [fsub]; split_ifs with h
      exacts [hz', (h ⟨hmax',
        (dyadicSquare_nested_or_disjoint hmax.1.2.1 hmax'.1.2.1 hlt_m.le ⟨z, hzK, hz'⟩).2⟩).elim]
    · exact (notMem_empty z hz').elim
  have h8_area : 8 * t * diskArea (K ∩ S') ≤ 4 * t * diskArea K := by
    calc 8 * t * diskArea (K ∩ S') ≤ 8 * t * diskArea (⋃ q, fsub q) :=
          mul_le_mul' le_rfl (measure_mono hKS'_sub)
      _ ≤ 8 * t * ∑' q, diskArea (fsub q) := mul_le_mul' le_rfl (measure_iUnion_le fsub)
      _ = ∑' q, 8 * t * diskArea (fsub q) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' q, ∫⁻ z in fsub q, w z ∂diskArea := tsum_le_tsum fun q ↦ by
          dsimp [fsub]; split_ifs with hq
          · rw [lintegral_dyadicSquare_eq]; exact mul_le_mul' hq.1.1.2.2.2.le le_rfl
          · simp
      _ = ∫⁻ z in ⋃ q, fsub q, w z ∂diskArea := (lintegral_iUnion hfsub_meas hfsub_disj w).symm
      _ ≤ ∫⁻ z in K, w z ∂diskArea := lintegral_mono_set (iUnion_subset fun q ↦ by
          dsimp [fsub]; split_ifs with hq <;> [exact hq.2; exact empty_subset _])
      _ = dyadicAvg α w m j * diskArea K := lintegral_dyadicSquare_eq α w m j
      _ ≤ 4 * t * diskArea K := mul_le_mul' (dyadicAvg_le_four_mul_of_maxQualSq ht_avg hmax) le_rfl
  have hK_le_diff : diskArea K ≤ 2 * diskArea (K \ S') := by
    have h8_le : 8 * diskArea (K ∩ S') ≤ 4 * diskArea K :=
      (ENNReal.mul_le_mul_iff_left ht0.ne' httop.ne).mp
        ((by ring : _ = 8 * t * diskArea (K ∩ S')).trans_le (h8_area.trans_eq (by ring)))
    have h2_area : 2 * diskArea (K ∩ S') ≤ diskArea K :=
      (ENNReal.mul_le_mul_iff_right (a := (4 : ℝ≥0∞)) (by norm_num) (by norm_num)).mp
        ((by ring : 4 * (2 * diskArea (K ∩ S')) = 8 * diskArea (K ∩ S')).trans_le h8_le)
    have h2eq : diskArea K + diskArea K = 2 * diskArea (K ∩ S') + 2 * diskArea (K \ S') := by
      rw [← two_mul, ← measure_inter_add_sdiff K hS'_meas]; ring
    exact (ENNReal.add_le_add_iff_left (measure_lt_top diskArea K).ne).mp
      (h2eq ▸ add_le_add h2_area le_rfl)
  have hcomp :=
    dyadicSquare_measure_comparison hp hw_meas hw_fin hB hmax.1.2.1 sdiff_subset hK_le_diff
  have hwK_top : ∫⁻ z in K, w z ∂diskArea < ∞ := (lintegral_mono_set
    (hmax.1.2.2.1 ▸ dyadicSquare_subset_ancestor α hmax.1.1 j)).trans_lt hw_int
  have hw_part : ∫⁻ z in K ∩ S', w z ∂diskArea + ∫⁻ z in K \ S', w z ∂diskArea =
      ∫⁻ z in K, w z ∂diskArea := by
    simpa only [withDensity_apply w (hK_meas.inter hS'_meas),
      withDensity_apply w (hK_meas.diff hS'_meas), withDensity_apply w hK_meas] using
      measure_inter_add_sdiff (μ := diskArea.withDensity w) K hS'_meas
  have hD_le : ENNReal.ofReal D * ∫⁻ z in K ∩ S', w z ∂diskArea ≤
      ENNReal.ofReal (D - 1) * ∫⁻ z in K, w z ∂diskArea := by
    refine (ENNReal.add_le_add_iff_right hwK_top.ne).mp ?_
    calc ENNReal.ofReal D * ∫⁻ z in K ∩ S', w z ∂diskArea + ∫⁻ z in K, w z ∂diskArea
        ≤ ENNReal.ofReal D * (∫⁻ z in K ∩ S', w z ∂diskArea + ∫⁻ z in K \ S', w z ∂diskArea) := by
          rw [mul_add]; exact add_le_add le_rfl hcomp
      _ = (ENNReal.ofReal (D - 1) + ENNReal.ofReal 1) * ∫⁻ z in K, w z ∂diskArea := by
          rw [hw_part, ← ENNReal.ofReal_add (by linarith) zero_le_one, sub_add_cancel]
      _ = _ := by rw [ENNReal.ofReal_one]; ring
  calc ∫⁻ z in K ∩ S', w z ∂diskArea
      = ENNReal.ofReal D⁻¹ * (ENNReal.ofReal D * ∫⁻ z in K ∩ S', w z ∂diskArea) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hD_pos.le),
          inv_mul_cancel₀ hD_pos.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal D⁻¹ * (ENNReal.ofReal (D - 1) * ∫⁻ z in K, w z ∂diskArea) :=
        mul_le_mul' le_rfl hD_le
    _ = ENNReal.ofReal (1 - D⁻¹) * ∫⁻ z in K, w z ∂diskArea := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hD_pos.le)]; congr 2; field_simp

private lemma lintegral_stopSet_iter_le {α p B : ℝ} (hp : 1 < p) (hB1 : 1 ≤ B)
    {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w diskArea)
    (hw_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞)
    (hB : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ≤ ENNReal.ofReal B)
    {n₀ k₀ : ℕ} (hw_int : ∫⁻ z in dyadicSquare α n₀ k₀, w z ∂diskArea < ∞)
    (hA0_pos : 0 < dyadicAvg α w n₀ k₀) :
    ∀ r : ℕ, ∫⁻ z in stopSet α n₀ k₀ w (8 ^ r * (2 * dyadicAvg α w n₀ k₀)), w z ∂diskArea ≤
      (ENNReal.ofReal (1 - (2 ^ p * B)⁻¹)) ^ r *
        ∫⁻ z in dyadicSquare α n₀ k₀, w z ∂diskArea := by
  classical
  let A₀ := dyadicAvg α w n₀ k₀
  have hA0_top : A₀ < ∞ :=
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (diskArea_dyadicSquare_pos α n₀ k₀)) hw_int
  intro r; induction r with
  | zero => simp only [pow_zero, one_mul]; exact lintegral_mono_set (stopSet_subset α n₀ k₀ w _)
  | succ r ih =>
    let t := 8 ^ r * (2 * A₀)
    have ht0 : 0 < t := ENNReal.mul_pos (pow_ne_zero r (by norm_num : (8 : ℝ≥0∞) ≠ 0))
      (ENNReal.mul_pos (by norm_num : (2 : ℝ≥0∞) ≠ 0) hA0_pos.ne').ne'
    have httop : t < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
      (ENNReal.mul_lt_top (by norm_num) hA0_top)
    have ht_avg : A₀ ≤ t := (one_mul A₀).symm.trans_le
      (mul_le_mul' (one_le_pow₀ (by norm_num)) (le_mul_of_one_le_left zero_le (by norm_num)))
    let S' := stopSet α n₀ k₀ w (8 * t); let S := stopSet α n₀ k₀ w t
    let g : ℕ × ℕ → Set ℂ := fun q ↦
      if MaxQualSq α n₀ k₀ w t q.1 q.2 then dyadicSquare α q.1 q.2 else ∅
    have hg_meas : ∀ q, MeasurableSet (g q) := fun q ↦ by
      dsimp [g]; split_ifs <;> [exact measurableSet_carlesonSquare; exact MeasurableSet.empty]
    have hg_disj := maxQualSq_disjoint α n₀ k₀ w t
    have hS'_eq : S' = ⋃ q, (g q ∩ S') := by
      rw [← iUnion_inter, ← stopSet_eq_iUnion_maxQualSq]
      exact (inter_eq_right.mpr (stopSet_anti (le_mul_of_one_le_left zero_le (by norm_num)))).symm
    have hstep : ∫⁻ z in S', w z ∂diskArea ≤
        ENNReal.ofReal (1 - (2 ^ p * B)⁻¹) * ∫⁻ z in S, w z ∂diskArea := by
      calc ∫⁻ z in S', w z ∂diskArea = ∑' q, ∫⁻ z in g q ∩ S', w z ∂diskArea := by
            conv_lhs => rw [hS'_eq]
            exact lintegral_iUnion
              (fun q ↦ (hg_meas q).inter (measurableSet_stopSet α n₀ k₀ w (8 * t)))
              (fun _ _ hne ↦ (hg_disj hne).mono inter_subset_left inter_subset_left) w
        _ ≤ ∑' q, ENNReal.ofReal (1 - (2 ^ p * B)⁻¹) * ∫⁻ z in g q, w z ∂diskArea :=
            tsum_le_tsum fun q ↦ by
              dsimp [g]; split_ifs with hq
              · exact lintegral_stopSet_piece_le hp hB1 hw_meas hw_fin hB hw_int ht0 httop ht_avg hq
              · simp
        _ = ENNReal.ofReal (1 - (2 ^ p * B)⁻¹) * ∫⁻ z in S, w z ∂diskArea := by
            rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hg_meas hg_disj w,
              ← stopSet_eq_iUnion_maxQualSq]
    rw [show 8 ^ (r + 1) * (2 * A₀) = 8 * t by dsimp [t]; rw [pow_succ']; ring]
    exact hstep.trans ((mul_le_mul' le_rfl ih).trans_eq (by rw [pow_succ', mul_assoc]))

private lemma lintegral_rpow_split_stopSet {α : ℝ} {n₀ k₀ : ℕ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞)
    (hwS₀_int : ∫⁻ z in dyadicSquare α n₀ k₀, w z ∂diskArea < ∞)
    {D q : ℝ} (hD2 : 2 ≤ D) {A₀ : ℝ≥0∞}
    (hU_decay : ∀ r : ℕ, ∫⁻ z in stopSet α n₀ k₀ w (8 ^ r * (2 * A₀)), w z ∂diskArea ≤
      (ENNReal.ofReal (1 - D⁻¹)) ^ r * ∫⁻ z in dyadicSquare α n₀ k₀, w z ∂diskArea) :
    ∫⁻ z in dyadicSquare α n₀ k₀, w z ^ q ∂diskArea =
      ∫⁻ z in dyadicSquare α n₀ k₀ \ stopSet α n₀ k₀ w (8 ^ 0 * (2 * A₀)), w z ^ q ∂diskArea +
        ∑' r : ℕ, ∫⁻ z in stopSet α n₀ k₀ w (8 ^ r * (2 * A₀)) \
          stopSet α n₀ k₀ w (8 ^ (r + 1) * (2 * A₀)), w z ^ q ∂diskArea := by
  classical
  let S₀ := dyadicSquare α n₀ k₀; let t : ℕ → ℝ≥0∞ := fun r ↦ 8 ^ r * (2 * A₀)
  let U : ℕ → Set ℂ := fun r ↦ stopSet α n₀ k₀ w (t r); let N : Set ℂ := ⋂ r : ℕ, U r
  let E₀ : Set ℂ := S₀ \ U 0; let E : ℕ → Set ℂ := fun r ↦ U r \ U (r + 1)
  have hU_meas : ∀ r, MeasurableSet (U r) := fun r ↦ measurableSet_stopSet α n₀ k₀ w (t r)
  have hU_anti : ∀ {a b : ℕ}, a ≤ b → U b ⊆ U a := fun {a b} hab ↦ by
    induction b, hab using Nat.le_induction with
    | base => exact Subset.rfl
    | succ b _ ih => exact (stopSet_anti (by
        dsimp [t]; rw [pow_succ', mul_assoc]
        exact le_mul_of_one_le_left zero_le (by norm_num))).trans ih
  have hN_zero : diskArea N = 0 := by
    have hwN_zero : ∫⁻ z in N, w z ∂diskArea = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le; rw [zero_add]
      have h1η_nn : 0 ≤ 1 - D⁻¹ := by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ D)]
      have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one h1η_nn
        (by linarith [inv_pos.mpr (by linarith : 0 < D)] : 1 - D⁻¹ < 1)).mul_const
        (∫⁻ z in S₀, w z ∂diskArea).toReal
      rw [zero_mul] at htend
      obtain ⟨r, hr⟩ := (htend.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hε))).exists
      refine ((lintegral_mono_set (iInter_subset U r)).trans (hU_decay r)).trans ?_
      rw [← ENNReal.ofReal_pow h1η_nn, ← ENNReal.ofReal_toReal hwS₀_int.ne,
        ← ENNReal.ofReal_mul (pow_nonneg h1η_nn r), ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hr.le
    by_contra hN_ne
    exact (lintegral_pos_of_ae_pos (pos_iff_ne_zero.mpr hN_ne) hw_meas
      (hw_fin.mono fun _ h ↦ h.1)).ne' hwN_zero
  have hS₀_cover : S₀ = N ∪ (E₀ ∪ ⋃ r : ℕ, E r) := by
    ext z; refine ⟨fun hz ↦ ?_, ?_⟩
    · by_cases hzN : z ∈ N; · exact Or.inl hzN
      · by_cases hz0 : z ∈ U 0
        · refine Or.inr (Or.inr ?_); have hex : ∃ r : ℕ, z ∉ U r := by simpa [N] using hzN
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
            (show Nat.find hex ≠ 0 from fun h0 ↦ Nat.find_spec hex (h0 ▸ hz0))
          have hspec := Nat.find_spec hex; rw [hr] at hspec
          exact mem_iUnion.mpr ⟨r, not_not.mp (Nat.find_min hex (by omega)), hspec⟩
        · exact Or.inr (Or.inl ⟨hz, hz0⟩)
    · rintro (hzN | hzE₀ | hzU)
      exacts [(iInter_subset U 0 |>.trans (stopSet_subset α n₀ k₀ w (t 0))) hzN, hzE₀.1,
        let ⟨r, hzEr⟩ := mem_iUnion.mp hzU; stopSet_subset α n₀ k₀ w (t r) hzEr.1]
  have hE₀_meas : MeasurableSet E₀ := measurableSet_carlesonSquare.diff (hU_meas 0)
  have hE_meas : ∀ r, MeasurableSet (E r) := fun r ↦ (hU_meas r).diff (hU_meas (r + 1))
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun _ _ hne ↦ by
    rcases lt_or_gt_of_ne hne with h | h
    exacts [Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 (hU_anti h h₂.1),
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 (hU_anti h h₁.1)]
  have hN_disj : Disjoint N (E₀ ∪ ⋃ r : ℕ, E r) := Set.disjoint_left.mpr fun _ hzN ↦ by
    rintro (hzE₀ | hzU)
    · exact hzE₀.2 (mem_iInter.mp hzN 0)
    · obtain ⟨r, hzEr⟩ := mem_iUnion.mp hzU; exact hzEr.2 (mem_iInter.mp hzN (r + 1))
  have hE₀_disj : Disjoint E₀ (⋃ r : ℕ, E r) := Set.disjoint_left.mpr fun _ hzE₀ hzU ↦
    let ⟨r, hzEr⟩ := mem_iUnion.mp hzU; hzE₀.2 (hU_anti (Nat.zero_le r) hzEr.1)
  change ∫⁻ z in S₀, w z ^ q ∂diskArea = _
  rw [hS₀_cover, lintegral_union (hE₀_meas.union (MeasurableSet.iUnion hE_meas)) hN_disj,
    Measure.restrict_eq_zero.mpr hN_zero, lintegral_zero_measure, zero_add,
    lintegral_union (MeasurableSet.iUnion hE_meas) hE₀_disj, lintegral_iUnion hE_meas hE_disj]

private lemma lintegral_rpow_le_of_stopSet_decay {α : ℝ} {C : ℝ≥0} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞)
    (hw_const : IsAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w)
    {n₀ k₀ : ℕ} (hk₀ : k₀ < 2 ^ n₀)
    (hwS₀_int : ∫⁻ z in dyadicSquare α n₀ k₀, w z ∂diskArea < ∞)
    (hA₀_pos : 0 < dyadicAvg α w n₀ k₀) {p B : ℝ} (hp : 1 < p) (hB1 : 1 ≤ B)
    (hU_decay : ∀ r : ℕ,
      ∫⁻ z in stopSet α n₀ k₀ w (8 ^ r * (2 * dyadicAvg α w n₀ k₀)), w z ∂diskArea ≤
        (ENNReal.ofReal (1 - (2 ^ p * B)⁻¹)) ^ r *
          ∫⁻ z in dyadicSquare α n₀ k₀, w z ∂diskArea) :
    (diskArea (dyadicSquare α n₀ k₀))⁻¹ *
        ∫⁻ z in dyadicSquare α n₀ k₀, w z ^ dyadicReverseHolderExp p B ∂diskArea ≤
      ((8 * (C : ℝ≥0∞)) ^ (dyadicReverseHolderExp p B - 1) *
          ENNReal.ofReal (1 + 4 * (2 ^ p * B))) *
        dyadicAvg α w n₀ k₀ ^ dyadicReverseHolderExp p B := by
  let S₀ := dyadicSquare α n₀ k₀; let A₀ := dyadicAvg α w n₀ k₀
  have hS₀_pos := diskArea_dyadicSquare_pos α n₀ k₀; have hS₀_top := measure_lt_top diskArea S₀
  have hA₀_top : A₀ < ∞ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hS₀_pos) hwS₀_int
  let q := dyadicReverseHolderExp p B
  have hq1 := one_lt_dyadicReverseHolderExp p (zero_lt_one.trans_le hB1)
  have hq_sub := sub_pos.mpr hq1; let D : ℝ := 2 ^ p * B
  have hD2 : 2 ≤ D := two_le_two_rpow_mul hp.le hB1; have hD_pos : 0 < D := by linarith
  have hpiece : ∀ {E : Set ℂ} {M : ℝ≥0∞}, (∀ᵐ z ∂diskArea.restrict E, w z ≤ M) → M < ∞ →
      ∫⁻ z in E, w z ^ q ∂diskArea ≤ M ^ (q - 1) * ∫⁻ z in E, w z ∂diskArea := by
    intro E M hM hM_top
    refine (lintegral_mono_ae ?_).trans_eq
      (lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq_sub.le hM_top.ne).ne)
    filter_upwards [hM, ae_mono Measure.restrict_le_self hw_fin] with z hz ⟨hz0, hztop⟩
    calc w z ^ q = w z ^ (q - 1) * w z := by
          conv_lhs =>
            rw [show q = (q - 1) + 1 by ring, ENNReal.rpow_add _ _ hz0.ne' hztop.ne,
              ENNReal.rpow_one]
      _ ≤ M ^ (q - 1) * w z := mul_le_mul' (ENNReal.rpow_le_rpow hz hq_sub.le) le_rfl
  have h8CA_top : 8 * (C : ℝ≥0∞) * A₀ < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top) hA₀_top
  have hE₀_bound : ∫⁻ z in S₀ \ stopSet α n₀ k₀ w (8 ^ 0 * (2 * A₀)), w z ^ q ∂diskArea ≤
      (8 * (C : ℝ≥0∞) * A₀) ^ (q - 1) * ∫⁻ z in S₀, w z ∂diskArea :=
    (hpiece ((ae_le_four_mul_const_mul_thresh_on_diff hw_const hk₀ _).mono fun z hz ↦
      hz.trans_eq (by ring)) h8CA_top).trans (mul_le_mul' le_rfl (lintegral_mono_set sdiff_subset))
  have h8_rpow : (8 : ℝ≥0∞) ^ (q - 1) = ENNReal.ofReal (1 + D⁻¹ / 2) := by
    have hlog : (q - 1) * Real.log 8 = Real.log (1 + D⁻¹ / 2) := by
      dsimp [q, dyadicReverseHolderExp]
      rw [show (2 : ℝ) ^ p * B = D from rfl, add_sub_cancel_left,
        div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 8)).ne']
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
      ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 8), Real.rpow_def_of_pos (by norm_num),
      mul_comm (Real.log 8) (q - 1), hlog, Real.exp_log (by linarith [inv_pos.mpr hD_pos])]
  have hθ_le : ENNReal.ofReal (1 + D⁻¹ / 2) * ENNReal.ofReal (1 - D⁻¹) ≤
      ENNReal.ofReal (1 - D⁻¹ / 2) :=
    (ENNReal.ofReal_mul (by linarith [inv_nonneg.mpr hD_pos.le])).symm.trans_le
      (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg D⁻¹]))
  have hE_bound : ∀ r : ℕ, ∫⁻ z in stopSet α n₀ k₀ w (8 ^ r * (2 * A₀)) \
      stopSet α n₀ k₀ w (8 ^ (r + 1) * (2 * A₀)), w z ^ q ∂diskArea ≤
      ((8 * (C : ℝ≥0∞) * A₀) ^ (q - 1) * ENNReal.ofReal (1 + D⁻¹ / 2) *
        ∫⁻ z in S₀, w z ∂diskArea) * (ENNReal.ofReal (1 - D⁻¹ / 2)) ^ r := fun r ↦ by
    let U := fun k : ℕ ↦ stopSet α n₀ k₀ w (8 ^ k * (2 * A₀))
    have hae_diff : ∀ᵐ z ∂diskArea.restrict (U r \ U (r + 1)),
        w z ≤ (8 * (C : ℝ≥0∞) * A₀) * 8 ^ (r + 1) :=
      Filter.Eventually.mono (ae_mono (Measure.restrict_mono (μ := diskArea)
          (Set.sdiff_subset_sdiff_left (stopSet_subset α n₀ k₀ w (8 ^ r * (2 * A₀)))) le_rfl)
        (ae_le_four_mul_const_mul_thresh_on_diff hw_const hk₀ (8 ^ (r + 1) * (2 * A₀))))
        fun _ hz ↦ hz.trans_eq (by ring)
    have hrpow_r : ((8 : ℝ≥0∞) ^ (r + 1)) ^ (q - 1) =
        ENNReal.ofReal (1 + D⁻¹ / 2) * (ENNReal.ofReal (1 + D⁻¹ / 2)) ^ r := by
      rw [pow_succ', ENNReal.mul_rpow_of_nonneg _ _ hq_sub.le, h8_rpow, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, mul_comm (r : ℝ), ENNReal.rpow_mul, ENNReal.rpow_natCast, h8_rpow]
    calc ∫⁻ z in U r \ U (r + 1), w z ^ q ∂diskArea
        ≤ ((8 * (C : ℝ≥0∞) * A₀) * 8 ^ (r + 1)) ^ (q - 1) *
            ∫⁻ z in U r \ U (r + 1), w z ∂diskArea :=
          hpiece hae_diff (ENNReal.mul_lt_top h8CA_top (ENNReal.pow_lt_top (by norm_num)))
      _ ≤ ((8 * (C : ℝ≥0∞) * A₀) ^ (q - 1) * (ENNReal.ofReal (1 + D⁻¹ / 2) *
            (ENNReal.ofReal (1 + D⁻¹ / 2)) ^ r)) *
            ((ENNReal.ofReal (1 - D⁻¹)) ^ r * ∫⁻ z in S₀, w z ∂diskArea) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_sub.le, hrpow_r]
          exact mul_le_mul' le_rfl ((lintegral_mono_set sdiff_subset).trans (hU_decay r))
      _ = ((8 * (C : ℝ≥0∞) * A₀) ^ (q - 1) * ENNReal.ofReal (1 + D⁻¹ / 2) *
            ∫⁻ z in S₀, w z ∂diskArea) *
            (ENNReal.ofReal (1 + D⁻¹ / 2) * ENNReal.ofReal (1 - D⁻¹)) ^ r := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hθ_le r)
  have htsum_geom : ∑' r : ℕ, (ENNReal.ofReal (1 - D⁻¹ / 2)) ^ r = ENNReal.ofReal (2 * D) := by
    rw [ENNReal.tsum_geometric, show 1 - ENNReal.ofReal (1 - D⁻¹ / 2) = ENNReal.ofReal (D⁻¹ / 2) by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _
        (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ D)])]; congr 1; ring,
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1; field_simp
  have hfac_le : 1 + ENNReal.ofReal (1 + D⁻¹ / 2) * ENNReal.ofReal (2 * D) ≤
      ENNReal.ofReal (1 + 4 * D) := by
    calc (1 : ℝ≥0∞) + ENNReal.ofReal (1 + D⁻¹ / 2) * ENNReal.ofReal (2 * D)
        ≤ ENNReal.ofReal 1 + ENNReal.ofReal 2 * ENNReal.ofReal (2 * D) :=
          add_le_add (by simp) (mul_le_mul' (ENNReal.ofReal_le_ofReal
            (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ D)])) le_rfl)
      _ = ENNReal.ofReal (1 + 4 * D) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add zero_le_one (by positivity)]
          congr 1; ring
  have hsum_le : ∫⁻ z in S₀, w z ^ q ∂diskArea ≤
      ((8 * (C : ℝ≥0∞)) ^ (q - 1) * ENNReal.ofReal (1 + 4 * D)) * A₀ ^ q * diskArea S₀ := by
    calc ∫⁻ z in S₀, w z ^ q ∂diskArea ≤ (8 * (C : ℝ≥0∞) * A₀) ^ (q - 1) *
            (1 + ENNReal.ofReal (1 + D⁻¹ / 2) * ENNReal.ofReal (2 * D)) *
            ∫⁻ z in S₀, w z ∂diskArea := by
          rw [lintegral_rpow_split_stopSet (q := q) hw_meas hw_fin hwS₀_int hD2 hU_decay]
          have hts := (tsum_le_tsum hE_bound).trans_eq (by rw [ENNReal.tsum_mul_left, htsum_geom])
          exact (add_le_add hE₀_bound hts).trans_eq (by ring)
      _ ≤ (8 * (C : ℝ≥0∞) * A₀) ^ (q - 1) * ENNReal.ofReal (1 + 4 * D) * (A₀ * diskArea S₀) := by
          rw [lintegral_dyadicSquare_eq]; exact mul_le_mul' (mul_le_mul' le_rfl hfac_le) le_rfl
      _ = ((8 * (C : ℝ≥0∞)) ^ (q - 1) * ENNReal.ofReal (1 + 4 * D)) *
            (A₀ ^ (q - 1) * A₀ ^ (1 : ℝ)) * diskArea S₀ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_sub.le, ENNReal.rpow_one]; ring
      _ = _ := by rw [← ENNReal.rpow_add _ _ hA₀_pos.ne' hA₀_top.ne, sub_add_cancel]
  exact (mul_le_mul' le_rfl hsum_le).trans_eq (by
    rw [mul_comm _ (diskArea S₀), ← mul_assoc, ← mul_assoc,
      ENNReal.inv_mul_cancel hS₀_pos.ne' hS₀_top.ne, one_mul])

/-! ### Main dyadic Reverse Hölder inequalities -/

/-- Quantitative dyadic reverse Hölder inequality for `1 < p` under almost-constancy on
dyadic $3/4$-top halves (`\label{thm:dyadic-reverse-holder}`(i), `\label{ReverseHolder}`), with
exponent `dyadicReverseHolderExp p B` and constant `dyadicReverseHolderConst p B C` independent
of `w` and `α` given any uniform bound `B` on `dyadicBekolleBonamiChar α (ball 0 1) p w`. -/
theorem IsDyadicBekolleBonamiBp.dyadicReverseHolder_of_isAlmostConstOnTopHalvesWith
    {α : ℝ} {p B : ℝ} {C : ℝ≥0} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hwBp : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w)
    (hB1 : 1 ≤ B) (hB : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ≤ ENNReal.ofReal B)
    (hw_const : IsAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w) :
    ∀ n k : ℕ, k < 2 ^ n →
      ((diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ z in dyadicSquare α n k, w z ^ dyadicReverseHolderExp p B ∂diskArea) ^
          (1 / dyadicReverseHolderExp p B) ≤
        ENNReal.ofReal (dyadicReverseHolderConst p B C) *
          ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k, w z ∂diskArea) := by
  have hp := hwBp.1
  have hw_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞ := by
    rw [isDyadicBekolleBonamiBp_iff, diskArea_restrict_ball] at hwBp; exact hwBp.2.1
  have hC1 : 1 ≤ C := by rw [isAlmostConstOnTopHalvesWith_iff] at hw_const; exact hw_const.1
  intro n₀ k₀ hk₀; let S₀ := dyadicSquare α n₀ k₀; let A₀ := dyadicAvg α w n₀ k₀
  have hS₀_pos := diskArea_dyadicSquare_pos α n₀ k₀; have hS₀_top := measure_lt_top diskArea S₀
  have hwS₀_int : ∫⁻ z in S₀, w z ∂diskArea < ∞ :=
    (lintegral_mono_set carlesonSquare_subset_ball).trans_lt hwBp.2.2.1
  have hA₀_pos : 0 < A₀ := ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hS₀_top.ne)
    (lintegral_pos_of_ae_pos hS₀_pos hw_meas (hw_fin.mono fun _ h ↦ h.1)).ne'
  let q := dyadicReverseHolderExp p B
  have hq1 := one_lt_dyadicReverseHolderExp p (zero_lt_one.trans_le hB1)
  have hq2 := dyadicReverseHolderExp_lt_two (by linarith : 0 ≤ p) hB1
  have hq_pos := zero_lt_one.trans hq1; let D : ℝ := 2 ^ p * B
  have htot_q := lintegral_rpow_le_of_stopSet_decay hw_meas hw_fin hw_const hk₀ hwS₀_int hA₀_pos hp
    hB1 (lintegral_stopSet_iter_le hp hB1 hw_meas hw_fin hB hwS₀_int hA₀_pos)
  have hrhs_le : ((8 * (C : ℝ≥0∞)) ^ (q - 1) * ENNReal.ofReal (1 + 4 * D)) ^ (1 / q) ≤
      ENNReal.ofReal (dyadicReverseHolderConst p B C) := by
    have h8C1 : (1 : ℝ≥0∞) ≤ 8 * (C : ℝ≥0∞) :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast hC1)
    have hprod1 : (1 : ℝ≥0∞) ≤ (8 * (C : ℝ≥0∞)) * ENNReal.ofReal (1 + 4 * D) :=
      one_le_mul_of_one_le_of_one_le h8C1 (ENNReal.ofReal_one ▸
        ENNReal.ofReal_le_ofReal (by linarith [two_le_two_rpow_mul hp.le hB1]))
    have hpow1 := (ENNReal.rpow_le_rpow_of_exponent_le hprod1
      ((div_le_one hq_pos).mpr hq1.le)).trans_eq (ENNReal.rpow_one _)
    refine ((ENNReal.rpow_le_rpow (mul_le_mul' ((ENNReal.rpow_le_rpow_of_exponent_le h8C1
      (by linarith)).trans_eq (ENNReal.rpow_one _)) le_rfl)
      (one_div_nonneg.mpr hq_pos.le)).trans hpow1).trans_eq ?_
    rw [dyadicReverseHolderConst_def, ← ENNReal.ofReal_coe_nnreal,
      show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  calc ((diskArea S₀)⁻¹ * ∫⁻ z in S₀, w z ^ q ∂diskArea) ^ (1 / q)
      ≤ (((8 * (C : ℝ≥0∞)) ^ (q - 1) * ENNReal.ofReal (1 + 4 * D)) * A₀ ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow htot_q (one_div_nonneg.mpr hq_pos.le)
    _ = ((8 * (C : ℝ≥0∞)) ^ (q - 1) * ENNReal.ofReal (1 + 4 * D)) ^ (1 / q) * A₀ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (dyadicReverseHolderConst p B C) * A₀ := mul_le_mul' hrhs_le le_rfl

/-- Monotonicity of the dyadic reverse Hölder inequality to any exponent `r ∈ [1, q]`. -/
lemma dyadicReverseHolder_of_rpow_le {α : ℝ} {q r R : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hr1 : 1 ≤ r) (hrq : r ≤ q)
    (hRH : ∀ n k : ℕ, k < 2 ^ n →
      ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k, w z ^ q ∂diskArea) ^
          (1 / q) ≤
        ENNReal.ofReal R *
          ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k, w z ∂diskArea)) :
    ∀ n k : ℕ, k < 2 ^ n →
      ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k, w z ^ r ∂diskArea) ^
          (1 / r) ≤
        ENNReal.ofReal R *
          ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k, w z ∂diskArea) := by
  intro n k hk; let S := dyadicSquare α n k
  have hS_pos := diskArea_dyadicSquare_pos α n k; have hS_top := measure_lt_top diskArea S
  let μ : Measure ℂ := (diskArea S)⁻¹ • diskArea.restrict S
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp [μ]; rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hS_pos.ne' hS_top.ne]⟩
  have hmono := lintegral_rpow_avg_mono (μ := μ)
    (hw_meas.mono_ac
      (Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous))
    (zero_lt_one.trans_le hr1) hrq
  dsimp [μ] at hmono; simp only [lintegral_smul_measure] at hmono; exact hmono.trans (hRH n k hk)

/-- Quantitative dyadic reverse Hölder inequality for `1 < p` under almost-everywhere dyadic
bounded hyperbolic oscillation (`\label{thm:dyadic-reverse-holder}`(i), `\label{ReverseHolder}`). -/
theorem IsDyadicBekolleBonamiBp.dyadicReverseHolder_of_hasAEDyadicBddHypOscOnWith
    {α : ℝ} {p B L : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hwBp : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w)
    (hB1 : 1 ≤ B) (hB : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ≤ ENNReal.ofReal B)
    (hw_osc : HasAEDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L w) :
    ∀ n k : ℕ, k < 2 ^ n →
      ((diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ z in dyadicSquare α n k, w z ^ dyadicReverseHolderExp p B ∂diskArea) ^
          (1 / dyadicReverseHolderExp p B) ≤
        ENNReal.ofReal (dyadicReverseHolderConst p B (Real.exp (3 * L)).toNNReal) *
          ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k, w z ∂diskArea) :=
  hwBp.dyadicReverseHolder_of_isAlmostConstOnTopHalvesWith hw_meas hB1 hB
    hw_osc.isAlmostConstOnTopHalvesWith

/-- Quantitative dyadic reverse Hölder inequality for `p = 1` under almost-constancy on dyadic
$3/4$-top halves (`\label{thm:dyadic-reverse-holder}`(i), `\label{ReverseHolder}`). -/
theorem IsDyadicBekolleBonamiB1.dyadicReverseHolder_of_isAlmostConstOnTopHalvesWith
    {α : ℝ} {B₁ : ℝ} {C : ℝ≥0} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hwB1 : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w)
    (hB1 : 1 ≤ B₁) (hB : dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w ≤ ENNReal.ofReal B₁)
    (hw_const : IsAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w) :
    ∀ n k : ℕ, k < 2 ^ n →
      ((diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ z in dyadicSquare α n k, w z ^ dyadicReverseHolderExp 2 B₁ ∂diskArea) ^
          (1 / dyadicReverseHolderExp 2 B₁) ≤
        ENNReal.ofReal (dyadicReverseHolderConst 2 B₁ C) *
          ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k, w z ∂diskArea) :=
  (hwB1.isDyadicBekolleBonamiBp_two
    isOpen_ball.measurableSet).dyadicReverseHolder_of_isAlmostConstOnTopHalvesWith hw_meas hB1
    ((hwB1.dyadicBekolleBonamiChar_le isOpen_ball.measurableSet one_lt_two).trans hB) hw_const

/-- Quantitative dyadic reverse Hölder inequality for `1 ≤ p < ∞` under almost-everywhere dyadic
bounded hyperbolic oscillation (`\label{thm:dyadic-reverse-holder}`(i), `\label{ReverseHolder}`),
with explicit exponent and constant depending solely on `p`, `B`, and `L`. -/
theorem IsDyadicBekolleBonami.dyadicReverseHolder_of_hasAEDyadicBddHypOscOnWith
    {α : ℝ} {p B L : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hw : IsDyadicBekolleBonami α (ball (0 : ℂ) 1) p w)
    (hB1 : 1 ≤ B)
    (hB : (if p = 1 then dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w
      else dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w) ≤ ENNReal.ofReal B)
    (hw_osc : HasAEDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L w) :
    let q := dyadicReverseHolderExp (max 2 p) B
    let R := dyadicReverseHolderConst (max 2 p) B (Real.exp (3 * L)).toNNReal
    1 < q ∧ 0 < R ∧ ∀ n k : ℕ, k < 2 ^ n →
      ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k, w z ^ q ∂diskArea) ^
          (1 / q) ≤
        ENNReal.ofReal R *
          ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k, w z ∂diskArea) := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hC1 : 1 ≤ (Real.exp (3 * L)).toNNReal := by
    rw [hasAEDyadicBddHypOscOnWith_iff] at hw_osc
    exact Real.one_le_toNNReal.mpr (Real.one_le_exp (mul_nonneg (by norm_num) hw_osc.1))
  refine ⟨one_lt_dyadicReverseHolderExp (max 2 p) hB0,
    dyadicReverseHolderConst_pos (max 2 p) hB0 hC1, ?_⟩
  rcases hw with ⟨hp1, hcases⟩; split_ifs at hcases hB with hp_eq
  · subst hp_eq; rw [show max (2 : ℝ) 1 = 2 by norm_num]
    exact hcases.dyadicReverseHolder_of_isAlmostConstOnTopHalvesWith hw_meas hB1 hB
      hw_osc.isAlmostConstOnTopHalvesWith
  · have h2p : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ max 2 p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right 2 p)
    have hq_le : dyadicReverseHolderExp (max 2 p) B ≤ dyadicReverseHolderExp p B := by
      rw [dyadicReverseHolderExp_def, dyadicReverseHolderExp_def]
      have hinv := inv_anti₀ (mul_pos (Real.rpow_pos_of_pos (by norm_num) p) hB0)
        (mul_le_mul_of_nonneg_right h2p hB0.le)
      have hlog_le := Real.log_le_log (by positivity)
        (by linarith : 1 + ((2 : ℝ) ^ max 2 p * B)⁻¹ / 2 ≤ 1 + ((2 : ℝ) ^ p * B)⁻¹ / 2)
      linarith [div_le_div_of_nonneg_right hlog_le (Real.log_pos (by norm_num : (1 : ℝ) < 8)).le]
    have hR_le : dyadicReverseHolderConst p B (Real.exp (3 * L)).toNNReal ≤
        dyadicReverseHolderConst (max 2 p) B (Real.exp (3 * L)).toNNReal := by
      rw [dyadicReverseHolderConst_def, dyadicReverseHolderConst_def]
      exact mul_le_mul_of_nonneg_left (by nlinarith [h2p, hB0.le])
        (mul_nonneg (by norm_num) (NNReal.coe_nonneg _))
    intro n k hk
    exact (dyadicReverseHolder_of_rpow_le hw_meas (one_lt_dyadicReverseHolderExp (max 2 p) hB0).le
      hq_le (hcases.dyadicReverseHolder_of_hasAEDyadicBddHypOscOnWith hw_meas hB1 hB hw_osc)
      n k hk).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hR_le) le_rfl)

private lemma b1Char_toReal_spec {α : ℝ} {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w diskArea)
    (hwB1 : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w) :
    1 ≤ (dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w).toReal ∧
      dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w ≤
        ENNReal.ofReal (dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w).toReal :=
  ⟨by simpa using
      ENNReal.toReal_mono hwB1.dyadicBekolleBonamiB1Char_lt_top.ne
        (one_le_dyadicBekolleBonamiB1Char_ball hw_meas hwB1),
   (ENNReal.ofReal_toReal hwB1.dyadicBekolleBonamiB1Char_lt_top.ne).ge⟩

private lemma char_toReal_spec {α p : ℝ} {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w diskArea)
    (hwBp : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w) :
    1 ≤ (dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w).toReal ∧
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ≤
        ENNReal.ofReal (dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w).toReal :=
  ⟨by simpa using
      ENNReal.toReal_mono hwBp.2.2.2.ne (one_le_dyadicBekolleBonamiChar_ball hw_meas hwBp),
   (ENNReal.ofReal_toReal hwBp.2.2.2.ne).ge⟩

/-- Qualitative dyadic reverse Hölder inequality for `1 ≤ p < ∞`
(`\label{thm:dyadic-reverse-holder}`(i), `\label{ReverseHolder}`). -/
theorem IsDyadicBekolleBonami.exists_dyadicReverseHolder {α : ℝ} {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hw : IsDyadicBekolleBonami α (ball (0 : ℂ) 1) p w)
    (hw_osc : HasAEDyadicBddHypOscOn α (ball (0 : ℂ) 1) w) :
    ∃ q : ℝ, 1 < q ∧ ∃ R : ℝ, 0 < R ∧ ∀ n k : ℕ, k < 2 ^ n →
      ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k, w z ^ q ∂diskArea) ^
          (1 / q) ≤
        ENNReal.ofReal R *
          ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ z in dyadicSquare α n k, w z ∂diskArea) := by
  obtain ⟨L, hL⟩ := hw_osc; by_cases hp1 : p = 1
  · subst hp1; have hwB1 : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w := by simpa using hw
    obtain ⟨hB1_le, hB1_eq⟩ := b1Char_toReal_spec hw_meas hwB1
    obtain ⟨hq, hR, h⟩ := hw.dyadicReverseHolder_of_hasAEDyadicBddHypOscOnWith hw_meas hB1_le
      (by simpa using hB1_eq) hL
    exact ⟨_, hq, _, hR, h⟩
  · have hwBp := (isDyadicBekolleBonami_of_one_lt_iff (lt_of_le_of_ne hw.1 (Ne.symm hp1))).mp hw
    obtain ⟨hB_le, hB_eq⟩ := char_toReal_spec hw_meas hwBp
    obtain ⟨hq, hR, h⟩ := hw.dyadicReverseHolder_of_hasAEDyadicBddHypOscOnWith hw_meas hB_le
      (by simp [hp1, hB_eq]) hL
    exact ⟨_, hq, _, hR, h⟩

/-! ### Self-improvement (`w^r ∈ B_{p, 𝒟(α)}`) and openness (`w ∈ B_{p-ε, 𝒟(α)}`) -/

private lemma isAlmostConstOnTopHalvesWith_rpow_neg_inv {α p : ℝ} (hp : 1 < p)
    {C : ℝ≥0} {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w diskArea)
    (hw_const : IsAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w) :
    IsAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) (C ^ (1 / (p - 1)))
      (fun z ↦ w z ^ (-1 / (p - 1))) := by
  rw [isAlmostConstOnTopHalvesWith_iff] at hw_const ⊢; rcases hw_const with ⟨hC1, hw_fin, halm⟩
  have hinv_pos : 0 < 1 / (p - 1) := div_pos one_pos (sub_pos.mpr hp)
  let w' := hw_meas.mk w; have hw_ae := hw_meas.ae_eq_mk
  refine ⟨NNReal.one_le_rpow hC1 hinv_pos.le, ae_rpow_pos_lt_top hw_fin _, fun n k hk ↦ ?_⟩
  let ν := diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ ball (0 : ℂ) 1)
  have hweq : w =ᵐ[ν] w' := ae_mono Measure.restrict_le_self hw_ae
  have hsw : ∀ᵐ z ∂ν, ∀ᵐ ζ ∂ν, w ζ ≤ (C : ℝ≥0∞) * w z := by
    have h' : ∀ᵐ z ∂ν, ∀ᵐ ζ ∂ν, w' z ≤ (C : ℝ≥0∞) * w' ζ := by
      filter_upwards [halm n k hk, hweq] with z hz hzw
      filter_upwards [hz, hweq] with ζ hζ hζw; rwa [← hzw, ← hζw]
    have hm : MeasurableSet {q : ℂ × ℂ | w' q.1 ≤ (C : ℝ≥0∞) * w' q.2} :=
      measurableSet_le (hw_meas.measurable_mk.comp measurable_fst)
        (measurable_const.mul (hw_meas.measurable_mk.comp measurable_snd))
    filter_upwards [(Measure.ae_ae_comm (μ := ν) (ν := ν) hm).mp h', hweq] with z hz hzw
    filter_upwards [hz, hweq] with ζ hζ hζw; rwa [hzw, hζw]
  have hfin_ν : ∀ᵐ z ∂ν, 0 < w z ∧ w z < ∞ :=
    ae_mono Measure.restrict_le_self (diskArea_restrict_ball ▸ hw_fin)
  have h1 : ∀ u : ℂ, 0 < w u → w u < ∞ → w u ^ (1 / (p - 1)) * w u ^ (-1 / (p - 1)) = 1 :=
    fun u hu0 hutop ↦ by
      rw [← ENNReal.rpow_add _ _ hu0.ne' hutop.ne, show 1 / (p - 1) + -1 / (p - 1) = 0 by ring,
        ENNReal.rpow_zero]
  filter_upwards [hsw, hfin_ν] with z hz ⟨hz0, hztop⟩
  filter_upwards [hz, hfin_ν] with ζ hζ ⟨hζ0, hζtop⟩
  have hpow := (ENNReal.rpow_le_rpow hζ hinv_pos.le).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ hinv_pos.le)
  calc w z ^ (-1 / (p - 1))
      = (w ζ ^ (-1 / (p - 1)) * w ζ ^ (1 / (p - 1))) * w z ^ (-1 / (p - 1)) := by
        rw [mul_comm (w ζ ^ _), h1 ζ hζ0 hζtop, one_mul]
    _ ≤ (w ζ ^ (-1 / (p - 1)) * ((C : ℝ≥0∞) ^ (1 / (p - 1)) * w z ^ (1 / (p - 1)))) *
          w z ^ (-1 / (p - 1)) := mul_le_mul' (mul_le_mul' le_rfl hpow) le_rfl
    _ = ↑(C ^ (1 / (p - 1))) * w ζ ^ (-1 / (p - 1)) := by
        rw [mul_assoc (w ζ ^ _), mul_assoc ((C : ℝ≥0∞) ^ _), h1 z hz0 hztop, mul_one, mul_comm,
          ENNReal.coe_rpow_of_nonneg _ hinv_pos.le]

private lemma isDyadicBekolleBonamiBp_dual {α p : ℝ} (hp : 1 < p) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hwBp : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w) :
    IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) (p / (p - 1)) (fun z ↦ w z ^ (-1 / (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞ := by
    rw [isDyadicBekolleBonamiBp_iff, diskArea_restrict_ball] at hwBp; exact hwBp.2.1
  have hσ_fin : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1),
      0 < w z ^ (-1 / (p - 1)) ∧ w z ^ (-1 / (p - 1)) < ∞ :=
    ae_mono Measure.restrict_le_self (ae_rpow_pos_lt_top hw_fin _)
  have hprod_lt : (∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea) *
      (∫⁻ z in ball (0 : ℂ) 1, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) < ∞ :=
    lt_of_le_of_lt (by
      simpa [dyadicSquare_zero_zero, diskArea_ball_eq_one] using
        square_char_le (α := α) (p := p) (w := w) (n := 0) (k := 0) (by norm_num))
      hwBp.2.2.2
  have hw_pos := lintegral_pos_of_ae_pos (diskArea_ball_eq_one ▸ zero_lt_one)
    hw_meas (hw_fin.mono fun _ h ↦ h.1)
  have hσ_pos := lintegral_pos_of_ae_pos (diskArea_ball_eq_one ▸ zero_lt_one)
    (hw_meas.pow_const _) (diskArea_restrict_ball ▸ hσ_fin.mono fun _ h ↦ h.1)
  have hσ_pow_ne0 : (∫⁻ z in ball (0 : ℂ) 1, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≠ 0 :=
    fun h0 ↦ by
      rw [ENNReal.rpow_eq_zero_iff] at h0
      rcases h0 with ⟨h0, _⟩ | ⟨_, hneg⟩; exacts [hσ_pos.ne' h0, by linarith]
  have hσ_pow_lt : (∫⁻ z in ball (0 : ℂ) 1, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) < ∞ :=
    ((ENNReal.mul_lt_top_iff.mp hprod_lt).resolve_right (not_or.mpr ⟨hw_pos.ne', hσ_pow_ne0⟩)).2
  have hσ_int : ∫⁻ z in ball (0 : ℂ) 1, w z ^ (-1 / (p - 1)) ∂diskArea < ∞ := by
    by_contra! htop; rw [top_le_iff] at htop; rw [htop, ENNReal.top_rpow_of_pos hp1] at hσ_pow_lt
    exact lt_irrefl ∞ hσ_pow_lt
  refine ⟨(one_lt_div hp1).mpr (by linarith), hσ_fin, hσ_int, ?_⟩
  rw [dyadicBekolleBonamiChar_dual α (ball (0 : ℂ) 1) hp w]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp1.le) hwBp.2.2.2.ne

private lemma dual_dyadicReverseHolder {α p B : ℝ} {C : ℝ≥0} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hwBp : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w)
    (hB1 : 1 ≤ B) (hB : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ≤ ENNReal.ofReal B)
    (hw_const : IsAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w) :
    let q' := dyadicReverseHolderExp (p / (p - 1)) (B ^ (1 / (p - 1)))
    let R₂ := dyadicReverseHolderConst (p / (p - 1)) (B ^ (1 / (p - 1))) (C ^ (1 / (p - 1)))
    1 < q' ∧ 0 < R₂ ∧ ∀ n k : ℕ, k < 2 ^ n →
      ((diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ z in dyadicSquare α n k, (w z ^ (-1 / (p - 1))) ^ q' ∂diskArea) ^ (1 / q') ≤
        ENNReal.ofReal R₂ * ((diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ z in dyadicSquare α n k, w z ^ (-1 / (p - 1)) ∂diskArea) := by
  have hp := hwBp.1; have hp1 := sub_pos.mpr hp
  have hB'1 : 1 ≤ B ^ (1 / (p - 1)) := Real.one_le_rpow hB1 (one_div_nonneg.mpr hp1.le)
  have hC1 : 1 ≤ C := by rw [isAlmostConstOnTopHalvesWith_iff] at hw_const; exact hw_const.1
  have hσ_B' : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) (p / (p - 1))
      (fun z ↦ w z ^ (-1 / (p - 1))) ≤ ENNReal.ofReal (B ^ (1 / (p - 1))) := by
    rw [dyadicBekolleBonamiChar_dual α (ball (0 : ℂ) 1) hp w,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp1.le)]
    exact ENNReal.rpow_le_rpow hB (one_div_nonneg.mpr hp1.le)
  exact ⟨one_lt_dyadicReverseHolderExp _ (zero_lt_one.trans_le hB'1),
    dyadicReverseHolderConst_pos _ (zero_lt_one.trans_le hB'1)
      (NNReal.one_le_rpow hC1 (one_div_nonneg.mpr hp1.le)),
    IsDyadicBekolleBonamiBp.dyadicReverseHolder_of_isAlmostConstOnTopHalvesWith
      (hw_meas.pow_const _) (isDyadicBekolleBonamiBp_dual hp hw_meas hwBp) hB'1 hσ_B'
      (isAlmostConstOnTopHalvesWith_rpow_neg_inv hp hw_meas hw_const)⟩

private lemma rpow_ball_integrable {α r R : ℝ} (hr : 0 < r) {w : ℂ → ℝ≥0∞}
    (hw_int : ∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea < ∞)
    (hRH0 : ((diskArea (dyadicSquare α 0 0))⁻¹ *
        ∫⁻ z in dyadicSquare α 0 0, w z ^ r ∂diskArea) ^ (1 / r) ≤
      ENNReal.ofReal R *
        ((diskArea (dyadicSquare α 0 0))⁻¹ * ∫⁻ z in dyadicSquare α 0 0, w z ∂diskArea)) :
    ∫⁻ z in ball (0 : ℂ) 1, w z ^ r ∂diskArea < ∞ := by
  have h0 := ENNReal.rpow_le_rpow hRH0 hr.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one,
    dyadicSquare_zero_zero, diskArea_ball_eq_one, inv_one, one_mul, one_mul] at h0
  exact h0.trans_lt (ENNReal.rpow_lt_top_of_nonneg hr.le
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw_int).ne)

/-- Quantitative self-improvement for `p = 1`: if `w ∈ B_{1, D(α)}` is almost constant on
$3/4$-top halves with constant `C`, then `w ^ r ∈ B_{1, D(α)}` for every
`r ∈ [1, dyadicReverseHolderExp 2 B₁]` with explicit bound on `dyadicBekolleBonamiB1Char`. -/
theorem IsDyadicBekolleBonamiB1.rpow_self_improve_of_isAlmostConstOnTopHalvesWith
    {α : ℝ} {B₁ : ℝ} {C : ℝ≥0} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hwB1 : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w)
    (hB1 : 1 ≤ B₁) (hB : dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w ≤ ENNReal.ofReal B₁)
    (hw_const : IsAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w)
    {r : ℝ} (hr1 : 1 ≤ r) (hrq : r ≤ dyadicReverseHolderExp 2 B₁) :
    IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) (fun z ↦ w z ^ r) ∧
      dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) (fun z ↦ w z ^ r) ≤
        (ENNReal.ofReal (dyadicReverseHolderConst 2 B₁ C) *
          dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w) ^ r := by
  let R := dyadicReverseHolderConst 2 B₁ C
  have hRH := dyadicReverseHolder_of_rpow_le hw_meas hr1 hrq
    (hwB1.dyadicReverseHolder_of_isAlmostConstOnTopHalvesWith hw_meas hB1 hB hw_const)
  have hr_pos := zero_lt_one.trans_le hr1
  have hC1 : 1 ≤ C := by rw [isAlmostConstOnTopHalvesWith_iff] at hw_const; exact hw_const.1
  have hR_pos := dyadicReverseHolderConst_pos 2 (zero_lt_one.trans_le hB1) hC1
  have hmax_of_bd : ∀ {K : ℝ≥0∞},
      (∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1),
        dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) w z ≤ K * w z) →
      ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1),
        dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (fun z ↦ w z ^ r) z ≤
          (ENNReal.ofReal R * K) ^ r * w z ^ r := fun {K} hK ↦ by
    filter_upwards [hK] with z hz; rw [dyadicBekolleBonamiMaximal_def]
    refine iSup₂_le fun n k ↦ iSup₂_le fun hk hzk ↦ ?_
    have hRH_pow := ENNReal.rpow_le_rpow (hRH n k hk) hr_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hRH_pow
    have hmax_z : (diskArea (dyadicSquare α n k))⁻¹ *
        ∫⁻ u in dyadicSquare α n k, w u ∂diskArea ≤ K * w z := by
      refine le_trans ?_ hz; rw [dyadicBekolleBonamiMaximal_def]
      exact le_iSup₂_of_le n k (le_iSup₂_of_le hk hzk (by rw [dyadicSquare_inter_ball]))
    rw [dyadicSquare_inter_ball]
    exact (hRH_pow.trans (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hmax_z) hr_pos.le)).trans_eq
      (by rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le])
  obtain ⟨K₀, hK₀⟩ := hwB1.2.2; let K_r : ℝ≥0 := (R.toNNReal * K₀) ^ r
  have hKR : (((R.toNNReal * K₀) ^ r : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal R * K₀) ^ r := by
    rw [ENNReal.coe_rpow_of_nonneg _ hr_pos.le, ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal R hR_pos.le]
  refine ⟨⟨ae_rpow_pos_lt_top hwB1.1 r,
    rpow_ball_integrable hr_pos hwB1.2.1 (hRH 0 0 (by norm_num)),
    K_r, (hmax_of_bd hK₀).mono fun _ hz ↦ hz.trans_eq (congrArg (· * _ ^ r) hKR.symm)⟩, ?_⟩
  have hpos_R : ENNReal.ofReal R ≠ 0 := (ENNReal.ofReal_pos.mpr hR_pos).ne'
  have hinv_le : (ENNReal.ofReal R)⁻¹ *
      (dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) (fun z ↦ w z ^ r)) ^ (1 / r) ≤
      dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w := by
    rw [dyadicBekolleBonamiB1Char_def]; refine le_sInf fun K hK ↦ ?_
    rw [ENNReal.inv_mul_le_iff hpos_R ENNReal.ofReal_ne_top, ← ENNReal.rpow_le_rpow_iff hr_pos,
      ← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
    exact sInf_le (hmax_of_bd hK)
  rw [← ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hr_pos), ← ENNReal.rpow_mul,
    mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
  exact (ENNReal.inv_mul_le_iff hpos_R ENNReal.ofReal_ne_top).mp hinv_le

/-- Quantitative self-improvement for `1 < p`: if `w ∈ B_{p, D(α)}` is almost constant on
$3/4$-top halves with constant `C`, then `w ^ r ∈ B_{p, D(α)}` for every
`r ∈ [1, min (dyadicReverseHolderExp p B) (dyadicReverseHolderExp (p/(p-1)) (B^(1/(p-1))))]`
with explicit characteristic bound. -/
theorem IsDyadicBekolleBonamiBp.rpow_self_improve_of_isAlmostConstOnTopHalvesWith
    {α : ℝ} {p B : ℝ} {C : ℝ≥0} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hwBp : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w)
    (hB1 : 1 ≤ B) (hB : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ≤ ENNReal.ofReal B)
    (hw_const : IsAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w)
    {r : ℝ} (hr1 : 1 ≤ r)
    (hrq : r ≤ min (dyadicReverseHolderExp p B)
      (dyadicReverseHolderExp (p / (p - 1)) (B ^ (1 / (p - 1))))) :
    let p' := p / (p - 1)
    let B' := B ^ (1 / (p - 1))
    let C' := C ^ (1 / (p - 1))
    let R₁ := dyadicReverseHolderConst p B C
    let R₂ := dyadicReverseHolderConst p' B' C'
    IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p (fun z ↦ w z ^ r) ∧
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p (fun z ↦ w z ^ r) ≤
        ENNReal.ofReal (R₁ ^ r * R₂ ^ (r * (p - 1))) *
          dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ^ r := by
  have hp := hwBp.1; have hp1 := sub_pos.mpr hp; have hr_pos := zero_lt_one.trans_le hr1
  have hC1 : 1 ≤ C := by rw [isAlmostConstOnTopHalvesWith_iff] at hw_const; exact hw_const.1
  let R₁ := dyadicReverseHolderConst p B C
  let R₂ := dyadicReverseHolderConst (p / (p - 1)) (B ^ (1 / (p - 1))) (C ^ (1 / (p - 1)))
  have hR₁_pos := dyadicReverseHolderConst_pos p (zero_lt_one.trans_le hB1) hC1
  obtain ⟨_, hR₂_pos, hdual⟩ := dual_dyadicReverseHolder hw_meas hwBp hB1 hB hw_const
  have hRH₁ := dyadicReverseHolder_of_rpow_le hw_meas hr1 (hrq.trans (min_le_left _ _))
    (hwBp.dyadicReverseHolder_of_isAlmostConstOnTopHalvesWith hw_meas hB1 hB hw_const)
  have hRH₂ := dyadicReverseHolder_of_rpow_le (hw_meas.pow_const _) hr1
    (hrq.trans (min_le_right _ _)) hdual
  have hchar_le : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p (fun z ↦ w z ^ r) ≤
      ENNReal.ofReal (R₁ ^ r * R₂ ^ (r * (p - 1))) *
        dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ^ r := by
    rw [dyadicBekolleBonamiChar_def]; refine iSup₂_le fun n k ↦ iSup_le fun hk ↦ ?_
    let S := dyadicSquare α n k
    have h1 := (ENNReal.rpow_le_rpow (hRH₁ n k hk) hr_pos.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at h1
    have h2 := (ENNReal.rpow_le_rpow (hRH₂ n k hk) (mul_pos hr_pos hp1).le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ (mul_pos hr_pos hp1).le)
    rw [← ENNReal.rpow_mul, show (1 / r) * (r * (p - 1)) = p - 1 by field_simp [hr_pos.ne']] at h2
    have h2' : ((diskArea S)⁻¹ * ∫⁻ ζ in S, (w ζ ^ r) ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
        (ENNReal.ofReal R₂) ^ (r * (p - 1)) *
          ((diskArea S)⁻¹ * ∫⁻ ζ in S, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (r * (p - 1)) := by
      simpa only [← ENNReal.rpow_mul, mul_comm r (-1 / (p - 1))] using h2
    rw [dyadicSquare_inter_ball]
    calc ((diskArea S)⁻¹ * ∫⁻ z in S, w z ^ r ∂diskArea) *
          ((diskArea S)⁻¹ * ∫⁻ ζ in S, (w ζ ^ r) ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)
        ≤ (ENNReal.ofReal R₁ ^ r * ((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) ^ r) *
            (ENNReal.ofReal R₂ ^ (r * (p - 1)) *
              ((diskArea S)⁻¹ * ∫⁻ ζ in S, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (r * (p - 1))) :=
          mul_le_mul' h1 h2'
      _ = (ENNReal.ofReal R₁ ^ r * ENNReal.ofReal R₂ ^ (r * (p - 1))) *
            (((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) *
              ((diskArea S)⁻¹ * ∫⁻ ζ in S, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) ^ r := by
          simp only [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul,
            mul_comm (p - 1) r]; ring
      _ ≤ ENNReal.ofReal (R₁ ^ r * R₂ ^ (r * (p - 1))) *
            dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ^ r := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR₁_pos.le r),
            ENNReal.ofReal_rpow_of_nonneg hR₁_pos.le hr_pos.le,
            ENNReal.ofReal_rpow_of_nonneg hR₂_pos.le (mul_pos hr_pos hp1).le]
          exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (square_char_le hk) hr_pos.le)
  exact ⟨⟨hp, ae_rpow_pos_lt_top hwBp.2.1 r,
    rpow_ball_integrable hr_pos hwBp.2.2.1 (hRH₁ 0 0 (by norm_num)),
    hchar_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hr_pos.le hwBp.2.2.2.ne))⟩, hchar_le⟩

/-- Self-improvement over an entire interval `[1, q]` (`\label{thm:dyadic-reverse-holder}`(i)):
for `1 ≤ p < ∞`, any dyadic $B_{p,\mathcal{D}(\alpha)}$ weight `w` of almost-everywhere dyadic
bounded hyperbolic oscillation satisfies `w ^ r ∈ B_{p,\mathcal{D}(\alpha)}` for all `r ∈ [1, q]`
for some `q > 1`. -/
theorem IsDyadicBekolleBonami.forall_mem_Icc_isDyadicBekolleBonami_rpow
    {α : ℝ} {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hw : IsDyadicBekolleBonami α (ball (0 : ℂ) 1) p w)
    (hw_osc : HasAEDyadicBddHypOscOn α (ball (0 : ℂ) 1) w) :
    ∃ q : ℝ, 1 < q ∧ ∀ r ∈ Set.Icc (1 : ℝ) q,
      IsDyadicBekolleBonami α (ball (0 : ℂ) 1) p (fun z ↦ w z ^ r) := by
  obtain ⟨C, hC⟩ := hw_osc.isAlmostConstOnTopHalves; by_cases hp1 : p = 1
  · subst hp1; have hwB1 : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w := by simpa using hw
    obtain ⟨hB1_le, hB1_eq⟩ := b1Char_toReal_spec hw_meas hwB1
    refine ⟨dyadicReverseHolderExp 2 _, one_lt_dyadicReverseHolderExp 2 (by linarith),
      fun r hr ↦ by simpa using (hwB1.rpow_self_improve_of_isAlmostConstOnTopHalvesWith
        hw_meas hB1_le hB1_eq hC hr.1 hr.2).1⟩
  · have hp_gt := lt_of_le_of_ne hw.1 (Ne.symm hp1)
    have hwBp := (isDyadicBekolleBonami_of_one_lt_iff hp_gt).mp hw
    obtain ⟨hB_le, hB_eq⟩ := char_toReal_spec hw_meas hwBp
    let B := (dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w).toReal
    refine ⟨min (dyadicReverseHolderExp p B)
        (dyadicReverseHolderExp (p / (p - 1)) (B ^ (1 / (p - 1)))),
      lt_min (one_lt_dyadicReverseHolderExp p (by linarith))
        (one_lt_dyadicReverseHolderExp _ (Real.rpow_pos_of_pos (by linarith) _)),
      fun r hr ↦ (isDyadicBekolleBonami_of_one_lt_iff hp_gt).mpr
        (hwBp.rpow_self_improve_of_isAlmostConstOnTopHalvesWith
          hw_meas hB_le hB_eq hC hr.1 hr.2).1⟩

/-- Self-improvement exponent property (`\label{rem:selfimprov}`): for `1 ≤ p < ∞`, if `w` is a
dyadic $B_{p,\mathcal{D}(\alpha)}$ weight of almost-everywhere dyadic bounded hyperbolic
oscillation on `ball 0 1`, then there exists `q > 1` such that
`w ^ q ∈ B_{p,\mathcal{D}(\alpha)}`. -/
theorem IsDyadicBekolleBonami.self_improve_exponent {α : ℝ} {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hw : IsDyadicBekolleBonami α (ball (0 : ℂ) 1) p w)
    (hw_osc : HasAEDyadicBddHypOscOn α (ball (0 : ℂ) 1) w) :
    ∃ q : ℝ, 1 < q ∧ IsDyadicBekolleBonami α (ball (0 : ℂ) 1) p (fun z ↦ w z ^ q) :=
  let ⟨q, hq1, hforall⟩ := hw.forall_mem_Icc_isDyadicBekolleBonami_rpow hw_meas hw_osc
  ⟨q, hq1, hforall q ⟨hq1.le, le_rfl⟩⟩

/-- Quantitative openness of $B_{p,\mathcal{D}(\alpha)}$ (`\label{thm:dyadic-reverse-holder}`(ii)):
for `1 < p`, under almost-constancy on $3/4$-top halves with constant `C` and characteristic
bound `B`, `w` belongs to $B_{p - \varepsilon, \mathcal{D}(\alpha)}$ for explicit
`ε = (p - 1) * (1 - 1 / q') ∈ (0, p - 1)`. -/
theorem IsDyadicBekolleBonamiBp.sub_lt_of_isAlmostConstOnTopHalvesWith
    {α : ℝ} {p B : ℝ} {C : ℝ≥0} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hwBp : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w)
    (hB1 : 1 ≤ B) (hB : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ≤ ENNReal.ofReal B)
    (hw_const : IsAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w) :
    let q' := dyadicReverseHolderExp (p / (p - 1)) (B ^ (1 / (p - 1)))
    let ε := (p - 1) * (1 - 1 / q')
    let R₂ := dyadicReverseHolderConst (p / (p - 1)) (B ^ (1 / (p - 1))) (C ^ (1 / (p - 1)))
    ε ∈ Set.Ioo 0 (p - 1) ∧
      IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) (p - ε) w ∧
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) (p - ε) w ≤
        ENNReal.ofReal (R₂ ^ (p - 1)) * dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w := by
  have hp := hwBp.1; have hp1 := sub_pos.mpr hp
  let q' := dyadicReverseHolderExp (p / (p - 1)) (B ^ (1 / (p - 1)))
  let ε := (p - 1) * (1 - 1 / q')
  let R₂ := dyadicReverseHolderConst (p / (p - 1)) (B ^ (1 / (p - 1))) (C ^ (1 / (p - 1)))
  obtain ⟨hq'1, hR₂_pos, hRH₂⟩ := dual_dyadicReverseHolder hw_meas hwBp hB1 hB hw_const
  have hq'_pos := zero_lt_one.trans hq'1
  have hε_mem : ε ∈ Set.Ioo 0 (p - 1) :=
    ⟨mul_pos hp1 (sub_pos.mpr ((div_lt_one hq'_pos).mpr hq'1)),
      by nlinarith [div_pos one_pos hq'_pos]⟩
  have hpε_sub : p - ε - 1 = (p - 1) / q' := by dsimp [ε]; field_simp [hq'_pos.ne']; ring
  have hchar_le : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) (p - ε) w ≤
      ENNReal.ofReal (R₂ ^ (p - 1)) * dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w := by
    rw [dyadicBekolleBonamiChar_def]; refine iSup₂_le fun n k ↦ iSup_le fun hk ↦ ?_
    let S := dyadicSquare α n k
    have hexp_eq : ∀ z, w z ^ (-1 / (p - ε - 1)) = (w z ^ (-1 / (p - 1))) ^ q' := fun z ↦ by
      rw [← ENNReal.rpow_mul, hpε_sub]; congr 1; field_simp [hp1.ne', hq'_pos.ne']
    have hpow := (ENNReal.rpow_le_rpow (hRH₂ n k hk) hp1.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ hp1.le)
    rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hR₂_pos.le hp1.le,
      show (1 / q') * (p - 1) = p - ε - 1 by rw [hpε_sub]; ring] at hpow
    rw [dyadicSquare_inter_ball]; simp_rw [hexp_eq]
    calc ((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) *
          ((diskArea S)⁻¹ * ∫⁻ ζ in S, (w ζ ^ (-1 / (p - 1))) ^ q' ∂diskArea) ^ (p - ε - 1)
        ≤ ((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) *
            (ENNReal.ofReal (R₂ ^ (p - 1)) *
              ((diskArea S)⁻¹ * ∫⁻ ζ in S, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) :=
          mul_le_mul' le_rfl hpow
      _ = ENNReal.ofReal (R₂ ^ (p - 1)) *
            (((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) *
              ((diskArea S)⁻¹ * ∫⁻ ζ in S, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (square_char_le hk)
  exact ⟨hε_mem, ⟨by linarith [hε_mem.2], hwBp.2.1, hwBp.2.2.1,
    hchar_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwBp.2.2.2)⟩, hchar_le⟩

/-- Openness of $B_{p,\mathcal{D}(\alpha)}$ (`\label{thm:dyadic-reverse-holder}`(ii)):
for `1 < p < ∞`, if `w` is a dyadic $B_{p,\mathcal{D}(\alpha)}$ weight of almost-everywhere
dyadic bounded hyperbolic oscillation on `ball 0 1`, then there exists `ε ∈ Set.Ioo 0 (p - 1)` such
that `w ∈ B_{p - ε, \mathcal{D}(\alpha)}`. -/
theorem IsDyadicBekolleBonamiBp.exists_sub_lt {α : ℝ} {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hwBp : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w)
    (hw_osc : HasAEDyadicBddHypOscOn α (ball (0 : ℂ) 1) w) :
    ∃ ε ∈ Set.Ioo 0 (p - 1), IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) (p - ε) w := by
  obtain ⟨C, hC⟩ := hw_osc.isAlmostConstOnTopHalves
  obtain ⟨hB_le, hB_eq⟩ := char_toReal_spec hw_meas hwBp
  have hsub := hwBp.sub_lt_of_isAlmostConstOnTopHalvesWith hw_meas hB_le hB_eq hC
  exact ⟨_, hsub.1, hsub.2.1⟩

end Complex
