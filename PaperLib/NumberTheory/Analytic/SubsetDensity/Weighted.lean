module

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Weighted Cesàro Means, Taylor's L'Hôpital Rule, Weighted Densities, and Logarithmic Density

Develops four pillars of analytic subset-density theory on `ℕ` under standard Lean axioms:
1. **Rajagopal's weighted Cesàro comparison theorem** (`PaperLib.Filter.weightedCesaroMean`,
   `PaperLib.Filter.limsup_weightedCesaroMean_le_of_antitoneOn_mul`,
   `PaperLib.Filter.liminf_weightedCesaroMean_le_of_antitoneOn_mul`,
   `PaperLib.Filter.rajagopal_weightedCesaroMean_ereal`,
   `PaperLib.Filter.rajagopal_weightedCesaroMean_real`).
2. **Taylor's `· / ∞` L'Hôpital rule** (`PaperLib.deriv.taylor_lhopital_atTop_ereal`,
   `PaperLib.deriv.taylor_lhopital_atTop_real`, `PaperLib.deriv.lhopital_atTop`,
   `PaperLib.deriv.lhopital_atTop_atTop`).
3. **Alexander–Rohrbach–Volkmann weighted `w`-densities** (`PaperLib.NumberTheory.IsWeightSeq`,
   `PaperLib.NumberTheory.lowerWeightedDensity`, `PaperLib.NumberTheory.upperWeightedDensity`,
   `PaperLib.NumberTheory.HasWeightedDensity`, `PaperLib.NumberTheory.weightedDensity`,
   `PaperLib.NumberTheory.weightedDensity_bounds_of_antitoneOn_div`).
4. **Logarithmic density, Halberstam–Roth chain, and dyadic separation**
   (`PaperLib.NumberTheory.harmonicSubsetSum`, `PaperLib.NumberTheory.lowerLogDensity`,
   `PaperLib.NumberTheory.upperLogDensity`, `PaperLib.NumberTheory.HasLogDensity`,
   `PaperLib.NumberTheory.logDensity`, `PaperLib.NumberTheory.isEquivalent_sum_one_div_log`,
   `PaperLib.NumberTheory.asymptotic_log_density_bounds`,
   `PaperLib.NumberTheory.hasLogDensity_of_hasAsymptoticDensity`,
   `PaperLib.NumberTheory.dyadicBlockSet`).

## Main definitions

* `PaperLib.Filter.weightedCesaroMean`
* `PaperLib.NumberTheory.IsWeightSeq`, `PaperLib.NumberTheory.lowerWeightedDensity`,
  `PaperLib.NumberTheory.upperWeightedDensity`, `PaperLib.NumberTheory.HasWeightedDensity`,
  `PaperLib.NumberTheory.weightedDensity`
* `PaperLib.NumberTheory.harmonicSubsetSum`, `PaperLib.NumberTheory.lowerLogDensity`,
  `PaperLib.NumberTheory.upperLogDensity`, `PaperLib.NumberTheory.HasLogDensity`,
  `PaperLib.NumberTheory.logDensity`, `PaperLib.NumberTheory.dyadicBlockSet`

## Main results

* `PaperLib.Filter.weightedCesaroMean_neg`,
  `PaperLib.Filter.limsup_weightedCesaroMean_le_of_antitoneOn_mul`,
  `PaperLib.Filter.liminf_weightedCesaroMean_le_of_antitoneOn_mul`,
  `PaperLib.Filter.rajagopal_weightedCesaroMean_ereal`,
  `PaperLib.Filter.rajagopal_weightedCesaroMean_real`,
  `PaperLib.Filter.tendsto_weightedCesaroMean_of_antitoneOn_div`
* `PaperLib.deriv.limsup_div_le_limsup_deriv_div_ereal`,
  `PaperLib.deriv.liminf_deriv_div_le_liminf_div_ereal`,
  `PaperLib.deriv.taylor_lhopital_atTop_ereal`, `PaperLib.deriv.taylor_lhopital_atTop_real`,
  `PaperLib.deriv.lhopital_atTop`, `PaperLib.deriv.lhopital_atTop_atTop`
* `PaperLib.NumberTheory.upperWeightedDensity_compl_add_lowerWeightedDensity`,
  `PaperLib.NumberTheory.lowerWeightedDensity_compl_add_upperWeightedDensity`,
  `PaperLib.NumberTheory.HasWeightedDensity.compl`,
  `PaperLib.NumberTheory.IsWeightSeq.hasWeightedDensity_zero_of_finite`,
  `PaperLib.NumberTheory.weightedDensity_bounds_of_antitoneOn_div`,
  `PaperLib.NumberTheory.HasWeightedDensity.of_antitoneOn_div`,
  `PaperLib.NumberTheory.isWeightSeq_const_one`,
  `PaperLib.NumberTheory.lowerWeightedDensity_const_one`,
  `PaperLib.NumberTheory.upperWeightedDensity_const_one`,
  `PaperLib.NumberTheory.hasWeightedDensity_const_one_iff`
* `PaperLib.NumberTheory.isEquivalent_sum_one_div_log`,
  `PaperLib.NumberTheory.isWeightSeq_one_div`,
  `PaperLib.NumberTheory.lowerLogDensity_eq_lowerWeightedDensity`,
  `PaperLib.NumberTheory.upperLogDensity_eq_upperWeightedDensity`,
  `PaperLib.NumberTheory.hasLogDensity_iff_hasWeightedDensity`,
  `PaperLib.NumberTheory.hasLogDensity_iff_lower_eq_upper`,
  `PaperLib.NumberTheory.asymptotic_log_density_bounds`,
  `PaperLib.NumberTheory.hasLogDensity_of_hasAsymptoticDensity`,
  `PaperLib.NumberTheory.hasLogDensity_dyadicBlockSet`,
  `PaperLib.NumberTheory.lowerAsymptoticDensity_dyadicBlockSet`,
  `PaperLib.NumberTheory.upperNaturalDensity_dyadicBlockSet`,
  `PaperLib.NumberTheory.lowerAsymptoticDensity_dyadicBlockSet_le`,
  `PaperLib.NumberTheory.two_thirds_le_upperNaturalDensity_dyadicBlockSet`,
  `PaperLib.NumberTheory.not_exists_hasAsymptoticDensity_dyadicBlockSet`

## References

* R. Creighton Buck, *Generalized Asymptotic Density*, Amer. J. Math. **75** (1953), no. 2,
  335–346, doi:10.2307/2372456.
* Martin Kneser, *Abschätzung der asymptotischen Dichte von Summenmengen*, Math. Z. **58**
  (1953), no. 1, 459–484, doi:10.1007/bf01174162.
* A. E. Taylor, *L'Hospital's Rule*, Amer. Math. Monthly **59** (1952), no. 1, 20–24,
  doi:10.1080/00029890.1952.11988058.
* Heini Halberstam and Klaus F. Roth, *Sequences*, Springer, 1983, ISBN 978-0-387-90801-4,
  doi:10.1007/978-1-4613-8227-0.
* Gérald Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, AMS, GSM 163,
  2015, doi:10.1090/gsm/163.
* N. H. Bingham, C. M. Goldie, and J. L. Teugels, *Regular Variation*, Cambridge University
  Press, 1987, doi:10.1017/cbo9780511721434.
-/

public section

open Filter Set
open scoped Topology Asymptotics

section ERealHelpers

private lemma ereal_le_of_forall_real_gt_add_pos {X L : EReal}
    (h : ∀ M : ℝ, L < (M : EReal) → ∀ ε : ℝ, 0 < ε → X ≤ ((M + ε : ℝ) : EReal)) : X ≤ L := by
  by_contra! hlt
  obtain ⟨y, hy1, hy2⟩ := exists_between hlt
  obtain ⟨z, hz1, hz2⟩ := exists_between hy2
  lift y to ℝ using ⟨(hy2.trans_le le_top).ne, (bot_le.trans_lt hy1).ne'⟩
  lift z to ℝ using ⟨(hz2.trans_le le_top).ne, (bot_le.trans_lt (hy1.trans hz1)).ne'⟩
  have hle := h y hy1 (z - y) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hz1))
  rw [add_sub_cancel] at hle
  exact not_le_of_gt hz2 hle

private lemma coe_limsup_real_eq {α : Type*} {l : Filter α} [NeBot l] {u : α → ℝ}
    (hb_le : IsBoundedUnder (· ≤ ·) l u) (hb_ge : IsBoundedUnder (· ≥ ·) l u) :
    ((Filter.limsup u l : ℝ) : EReal) = Filter.limsup (fun x ↦ (u x : EReal)) l := by
  obtain ⟨m, hm⟩ := hb_ge
  have hm' : ∀ᶠ x in l, m ≤ u x := eventually_map.mp hm
  have hc_le : IsCoboundedUnder (· ≤ ·) l u := isCoboundedUnder_le_of_eventually_le l hm'
  have hm_er : (m : EReal) ≤ Filter.limsup (fun x ↦ (u x : EReal)) l :=
    le_limsup_of_frequently_le (hu := hm'.frequently.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx)
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨y, hy1, hy2⟩ := exists_between hlt
    lift y to ℝ using ⟨hy2.ne_top, ((EReal.bot_lt_coe m).trans_le hm_er |>.trans hy1).ne'⟩
    have hev : ∀ᶠ x in l, u x ≤ y :=
      (eventually_lt_of_limsup_lt hy1).mono fun _ hx ↦ (EReal.coe_lt_coe_iff.mp hx).le
    exact not_le_of_gt (EReal.coe_lt_coe_iff.mp hy2) (limsup_le_of_le hc_le hev)
  · refine ereal_le_of_forall_real_gt_add_pos fun M hM ε hε ↦ ?_
    have hev : ∀ᶠ x in l, u x < M :=
      eventually_lt_of_limsup_lt (EReal.coe_lt_coe_iff.mp hM) hb_le
    exact limsup_le_of_le (h := hev.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr (by linarith))

private lemma coe_liminf_real_eq {α : Type*} {l : Filter α} [NeBot l] {u : α → ℝ}
    (hb_le : IsBoundedUnder (· ≤ ·) l u) (hb_ge : IsBoundedUnder (· ≥ ·) l u) :
    ((Filter.liminf u l : ℝ) : EReal) = Filter.liminf (fun x ↦ (u x : EReal)) l := by
  obtain ⟨M, hM⟩ := hb_le
  have hM' : ∀ᶠ x in l, u x ≤ M := eventually_map.mp hM
  have hc_ge : IsCoboundedUnder (· ≥ ·) l u := isCoboundedUnder_ge_of_eventually_le l hM'
  have hM_er : Filter.liminf (fun x ↦ (u x : EReal)) l ≤ (M : EReal) :=
    liminf_le_of_frequently_le (hu := hM'.frequently.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx)
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨y, hy1, hy2⟩ := exists_between hlt
    lift y to ℝ using ⟨hy2.ne_top, (bot_le.trans_lt hy1).ne'⟩
    have hfreq : ∃ᶠ x in l, u x ≤ y :=
      (frequently_lt_of_liminf_lt (h := hy1)).mono fun _ hx ↦ (EReal.coe_lt_coe_iff.mp hx).le
    exact not_le_of_gt (EReal.coe_lt_coe_iff.mp hy2) (liminf_le_of_frequently_le hfreq hb_ge)
  · by_contra! hlt
    obtain ⟨y, hy1, hy2⟩ := exists_between hlt
    lift y to ℝ using ⟨(lt_trans (hy2.trans_le hM_er) (EReal.coe_lt_top M)).ne,
      ((EReal.bot_lt_coe _).trans hy1).ne'⟩
    have hev : ∀ᶠ x in l, y ≤ u x :=
      (eventually_lt_of_lt_liminf hy2).mono fun _ hx ↦ (EReal.coe_lt_coe_iff.mp hx).le
    exact not_le_of_gt (EReal.coe_lt_coe_iff.mp hy1) (le_liminf_of_le hc_ge hev)

private lemma real_bounds_of_ereal_sandwich {α : Type*} {l : Filter α} [NeBot l] {u v : α → ℝ}
    {c₁ c₂ : ℝ} (hv : ∀ᶠ x in l, v x ∈ Set.Icc c₁ c₂)
    (h1 : Filter.liminf (fun x ↦ (v x : EReal)) l ≤ Filter.liminf (fun x ↦ (u x : EReal)) l)
    (h2 : Filter.limsup (fun x ↦ (u x : EReal)) l ≤ Filter.limsup (fun x ↦ (v x : EReal)) l) :
    IsBoundedUnder (· ≤ ·) l u ∧ IsBoundedUnder (· ≥ ·) l u ∧
      c₁ ≤ Filter.liminf v l ∧ Filter.liminf v l ≤ Filter.liminf u l ∧
      Filter.liminf u l ≤ Filter.limsup u l ∧ Filter.limsup u l ≤ Filter.limsup v l ∧
      Filter.limsup v l ≤ c₂ := by
  have hv_le : IsBoundedUnder (· ≤ ·) l v := ⟨c₂, eventually_map.mpr (hv.mono fun _ hx ↦ hx.2)⟩
  have hv_ge : IsBoundedUnder (· ≥ ·) l v := ⟨c₁, eventually_map.mpr (hv.mono fun _ hx ↦ hx.1)⟩
  have hv_inf : (c₁ : EReal) ≤ Filter.liminf (fun x ↦ (v x : EReal)) l :=
    le_liminf_of_le (h := hv.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx.1)
  have hv_sup : Filter.limsup (fun x ↦ (v x : EReal)) l ≤ (c₂ : EReal) :=
    limsup_le_of_le (h := hv.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx.2)
  have hu_le : IsBoundedUnder (· ≤ ·) l u := by
    have hlt : Filter.limsup (fun x ↦ (u x : EReal)) l < ((c₂ + 1 : ℝ) : EReal) :=
      (h2.trans hv_sup).trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_one c₂))
    exact ⟨c₂ + 1, eventually_map.mpr <|
      (eventually_lt_of_limsup_lt hlt).mono fun _ hx ↦ (EReal.coe_lt_coe_iff.mp hx).le⟩
  have hu_ge : IsBoundedUnder (· ≥ ·) l u := by
    have hlt : ((c₁ - 1 : ℝ) : EReal) < Filter.liminf (fun x ↦ (u x : EReal)) l :=
      (EReal.coe_lt_coe_iff.mpr (sub_one_lt c₁)).trans_le (hv_inf.trans h1)
    exact ⟨c₁ - 1, eventually_map.mpr <|
      (eventually_lt_of_lt_liminf hlt).mono fun _ hx ↦ (EReal.coe_lt_coe_iff.mp hx).le⟩
  rw [← coe_liminf_real_eq hv_le hv_ge] at h1 hv_inf
  rw [← coe_liminf_real_eq hu_le hu_ge] at h1
  rw [← coe_limsup_real_eq hu_le hu_ge] at h2
  rw [← coe_limsup_real_eq hv_le hv_ge] at h2 hv_sup
  exact ⟨hu_le, hu_ge, EReal.coe_le_coe_iff.mp hv_inf, EReal.coe_le_coe_iff.mp h1,
    Filter.liminf_le_limsup hu_le hu_ge, EReal.coe_le_coe_iff.mp h2,
    EReal.coe_le_coe_iff.mp hv_sup⟩

private lemma limsup_and_liminf_le_of_tendsto_sub_zero {p q : ℕ → ℝ}
    (hq_le : IsBoundedUnder (· ≤ ·) atTop q) (hq_ge : IsBoundedUnder (· ≥ ·) atTop q)
    (hpq : Tendsto (fun n ↦ p n - q n) atTop (𝓝 0)) :
    IsBoundedUnder (· ≤ ·) atTop p ∧ IsBoundedUnder (· ≥ ·) atTop p ∧
      Filter.limsup p atTop ≤ Filter.limsup q atTop ∧
      Filter.liminf q atTop ≤ Filter.liminf p atTop := by
  have ⟨M, hM⟩ := hq_le
  have ⟨m, hm⟩ := hq_ge
  have hp_le_ev : ∀ᶠ n in atTop, p n ≤ M + 1 :=
    ((eventually_map.mp hM).and (hpq.eventually (gt_mem_nhds zero_lt_one))).mono
      fun _ ⟨h1, h2⟩ ↦ by linarith [h1, h2]
  have hp_ge_ev : ∀ᶠ n in atTop, m - 1 ≤ p n :=
    ((eventually_map.mp hm).and
      (hpq.eventually (lt_mem_nhds (neg_lt_zero.mpr zero_lt_one)))).mono
      fun _ ⟨h1, h2⟩ ↦ by linarith [h1, h2]
  have hc_le : IsCoboundedUnder (· ≤ ·) atTop p :=
    isCoboundedUnder_le_of_eventually_le atTop hp_ge_ev
  have hc_ge : IsCoboundedUnder (· ≥ ·) atTop p :=
    isCoboundedUnder_ge_of_eventually_le atTop hp_le_ev
  refine ⟨⟨M + 1, eventually_map.mpr hp_le_ev⟩, ⟨m - 1, eventually_map.mpr hp_ge_ev⟩,
    le_of_forall_pos_le_add fun δ hδ ↦ ?_, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  · have h1 := eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hδ)) hq_le
    have h2 := hpq.eventually (gt_mem_nhds (half_pos hδ))
    exact limsup_le_of_le hc_le ((h1.and h2).mono fun _ ⟨hq, hd⟩ ↦ by linarith [hq, hd])
  · have h1 := eventually_lt_of_lt_liminf (sub_lt_self _ (half_pos hδ)) hq_ge
    have h2 := hpq.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hδ)))
    have hle : Filter.liminf q atTop - δ ≤ Filter.liminf p atTop :=
      le_liminf_of_le hc_ge ((h1.and h2).mono fun _ ⟨hq, hd⟩ ↦ by linarith [hq, hd])
    linarith

private lemma liminf_and_limsup_eq_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (hv_le : IsBoundedUnder (· ≤ ·) atTop v) (hv_ge : IsBoundedUnder (· ≥ ·) atTop v)
    (hdiff : Tendsto (fun n ↦ u n - v n) atTop (𝓝 0)) :
    Filter.liminf u atTop = Filter.liminf v atTop ∧
      Filter.limsup u atTop = Filter.limsup v atTop := by
  have hdiff' : Tendsto (fun n ↦ v n - u n) atTop (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using hdiff.neg
  obtain ⟨hu_le, hu_ge, hsup1, hinf1⟩ := limsup_and_liminf_le_of_tendsto_sub_zero hv_le hv_ge hdiff
  obtain ⟨_, _, hsup2, hinf2⟩ := limsup_and_liminf_le_of_tendsto_sub_zero hu_le hu_ge hdiff'
  exact ⟨le_antisymm hinf2 hinf1, le_antisymm hsup1 hsup2⟩
end ERealHelpers

/-! ### Part 1: Rajagopal's weighted Cesàro comparison theorem (`namespace PaperLib.Filter`) -/

namespace PaperLib.Filter

/-- Weighted Cesàro mean $\frac{\sum_{k=1}^n w_k s_k}{\sum_{k=1}^n w_k}$ of $s : \mathbb{N} \to
\mathbb{R}$ with weights $w : \mathbb{N} \to \mathbb{R}$ over $\{1, \dots, n\}$ ($0$ when $n = 0$
or $\sum_{k=1}^n w_k = 0$). -/
noncomputable def weightedCesaroMean (w s : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, w k * s k) / (∑ k ∈ Finset.Icc 1 n, w k)

lemma weightedCesaroMean_def (w s : ℕ → ℝ) (n : ℕ) :
    weightedCesaroMean w s n =
      (∑ k ∈ Finset.Icc 1 n, w k * s k) / (∑ k ∈ Finset.Icc 1 n, w k) := by rfl
@[simp, grind =]
theorem weightedCesaroMean_zero (w s : ℕ → ℝ) : weightedCesaroMean w s 0 = 0 := by
  simp [weightedCesaroMean]
@[simp, grind =]
theorem weightedCesaroMean_zero_right (w : ℕ → ℝ) (n : ℕ) : weightedCesaroMean w 0 n = 0 := by
  simp [weightedCesaroMean]
@[simp]
theorem weightedCesaroMean_fun_zero (w : ℕ → ℝ) (n : ℕ) :
    weightedCesaroMean w (fun _ ↦ 0) n = 0 := by simp [weightedCesaroMean]
@[simp]
theorem weightedCesaroMean_const (w : ℕ → ℝ) (c : ℝ) {n : ℕ}
    (hw : ∑ k ∈ Finset.Icc 1 n, w k ≠ 0) : weightedCesaroMean w (fun _ ↦ c) n = c := by
  rw [weightedCesaroMean, ← Finset.sum_mul, mul_div_cancel_left₀ c hw]
@[simp, grind =]
theorem weightedCesaroMean_one (w : ℕ → ℝ) {n : ℕ} (hw : ∑ k ∈ Finset.Icc 1 n, w k ≠ 0) :
    weightedCesaroMean w 1 n = 1 := weightedCesaroMean_const w 1 hw
/-- Negating the sequence negates `PaperLib.Filter.weightedCesaroMean`. -/
theorem weightedCesaroMean_neg (w s : ℕ → ℝ) (n : ℕ) :
    weightedCesaroMean w (-s) n = -weightedCesaroMean w s n := by
  simp only [weightedCesaroMean, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_div]

private lemma sum_Icc_mul_weightedCesaroMean {b s : ℕ → ℝ} (hb : ∀ k ≥ 1, 0 ≤ b k) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 k, b j) * weightedCesaroMean b s k =
      ∑ j ∈ Finset.Icc 1 k, b j * s j := by
  set B := ∑ j ∈ Finset.Icc 1 k, b j
  by_cases hB : B = 0
  · have hb0 : ∀ j ∈ Finset.Icc 1 k, b j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ hb j (Finset.mem_Icc.mp hj).1).mp hB
    rw [hB, zero_mul, eq_comm]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hb0 j hj, zero_mul]
  · exact mul_div_cancel₀ _ hB

private lemma abel_sum_Icc_mul (w u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, w k * u k =
      (∑ k ∈ Finset.Icc 1 (n - 1), (w k - w (k + 1)) * ∑ j ∈ Finset.Icc 1 k, u j) +
        w n * ∑ j ∈ Finset.Icc 1 n, u j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1), ih (Nat.le_add_left 1 m)]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_Icc_succ_top (f := fun k ↦ (w k - w (k + 1)) * ∑ j ∈ Finset.Icc 1 k, u j)
      (by omega : 1 ≤ m + 1), Finset.sum_Icc_succ_top (f := u) (by omega : 1 ≤ m + 1 + 1)]
    ring

/-- **Abel-summation upper-limit comparison for weighted Cesàro means (`EReal`)**: if
$a_k = w_k b_k$ for $k \ge 1$ with $b_k \ge 0$, $w_k \ge 0$ antitone on $\{k \mid k \ge 1\}$, and
$\sum_{k=1}^n a_k \to +\infty$, then the upper limit in `EReal` of `weightedCesaroMean a s` is at
most that of `weightedCesaroMean b s` with no boundedness assumption on $s$. -/
theorem limsup_weightedCesaroMean_le_of_antitoneOn_mul {a b w s : ℕ → ℝ}
    (hb : ∀ k ≥ 1, 0 ≤ b k) (hw_nonneg : ∀ k ≥ 1, 0 ≤ w k)
    (hw_anti : AntitoneOn w (Set.Ici 1)) (haw : ∀ k ≥ 1, a k = w k * b k)
    (hA : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) atTop atTop) :
    _root_.Filter.limsup (fun n : ℕ ↦ (weightedCesaroMean a s n : EReal)) atTop ≤
      _root_.Filter.limsup (fun n : ℕ ↦ (weightedCesaroMean b s n : EReal)) atTop := by
  set A : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k
  set B : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, b j
  set τ : ℕ → ℝ := weightedCesaroMean b s
  have hB_nn (k : ℕ) : 0 ≤ B k := Finset.sum_nonneg fun j hj ↦ hb j (Finset.mem_Icc.mp hj).1
  have hcoeff_nn {k : ℕ} (hk : 1 ≤ k) : 0 ≤ (w k - w (k + 1)) * B k :=
    mul_nonneg (sub_nonneg.mpr <| hw_anti (Set.mem_Ici.mpr hk)
      (Set.mem_Ici.mpr (by omega)) (Nat.le_succ k)) (hB_nn k)
  refine ereal_le_of_forall_real_gt_add_pos fun M hM ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hM)
  set N := max 1 N₀
  have h1N : 1 ≤ N := le_max_left 1 N₀
  have hτ_le {k : ℕ} (hk : N + 1 ≤ k) : τ k ≤ M :=
    (EReal.coe_lt_coe_iff.mp (hN₀ k ((le_max_right 1 N₀).trans (by omega)))).le
  set P : ℝ := ∑ k ∈ Finset.Icc 1 N, (w k - w (k + 1)) * B k
  set Q : ℝ := ∑ k ∈ Finset.Icc 1 N, (w k - w (k + 1)) * B k * τ k
  have h_split (f : ℕ → ℝ) {n : ℕ} (hn : N + 1 ≤ n) :
      ∑ k ∈ Finset.Icc 1 (n - 1), f k =
        (∑ k ∈ Finset.Icc 1 N, f k) + ∑ k ∈ Finset.Icc (N + 1) (n - 1), f k := by
    have hu : Finset.Icc 1 (n - 1) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (n - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_Icc] at hk1 hk2; omega)]
  have h_bound {n : ℕ} (hn : N + 1 ≤ n) (hAn : 0 < A n) :
      weightedCesaroMean a s n ≤ M + (Q - M * P) / A n := by
    have hn1 : 1 ≤ n := by omega
    have h_num_eq : ∑ k ∈ Finset.Icc 1 n, a k * s k =
        (∑ k ∈ Finset.Icc 1 (n - 1), (w k - w (k + 1)) * B k * τ k) + w n * B n * τ n := by
      have h1 : ∑ k ∈ Finset.Icc 1 n, a k * s k = ∑ k ∈ Finset.Icc 1 n, w k * (b k * s k) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [haw k (Finset.mem_Icc.mp hk).1, mul_assoc]
      rw [h1, abel_sum_Icc_mul w (fun j ↦ b j * s j) hn1]
      simp_rw [← sum_Icc_mul_weightedCesaroMean hb, ← mul_assoc]; rfl
    have h_den_eq : A n = (∑ k ∈ Finset.Icc 1 (n - 1), (w k - w (k + 1)) * B k) + w n * B n := by
      rw [show A n = ∑ k ∈ Finset.Icc 1 n, w k * b k from
        Finset.sum_congr rfl fun k hk ↦ haw k (Finset.mem_Icc.mp hk).1, abel_sum_Icc_mul w b hn1]
    have h_tail_le : ∑ k ∈ Finset.Icc (N + 1) (n - 1), (w k - w (k + 1)) * B k * τ k ≤
        M * ∑ k ∈ Finset.Icc (N + 1) (n - 1), (w k - w (k + 1)) * B k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkN : N + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      nlinarith [hcoeff_nn (by omega : 1 ≤ k), hτ_le hkN]
    have h_top_le : w n * B n * τ n ≤ M * (w n * B n) := by
      nlinarith [mul_nonneg (hw_nonneg n hn1) (hB_nn n), hτ_le hn]
    have h_num_le : ∑ k ∈ Finset.Icc 1 n, a k * s k ≤ M * A n + (Q - M * P) := by
      rw [h_num_eq, h_split _ hn, h_den_eq, h_split _ hn]; dsimp only [P, Q]; linarith
    rw [weightedCesaroMean_def, div_le_iff₀ hAn, add_mul, div_mul_cancel₀ _ hAn.ne']
    exact h_num_le
  have h_err : Tendsto (fun n : ℕ ↦ (Q - M * P) / A n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hA
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop (N + 1), hA.eventually_gt_atTop 0,
    h_err.eventually (gt_mem_nhds hε)] with n hn hAn herr
  exact EReal.coe_le_coe_iff.mpr ((h_bound hn hAn).trans (by linarith))

/-- **Abel-summation lower-limit comparison for weighted Cesàro means (`EReal`)**: dual of
`PaperLib.Filter.limsup_weightedCesaroMean_le_of_antitoneOn_mul` obtained by negating $s$. -/
theorem liminf_weightedCesaroMean_le_of_antitoneOn_mul {a b w s : ℕ → ℝ}
    (hb : ∀ k ≥ 1, 0 ≤ b k) (hw_nonneg : ∀ k ≥ 1, 0 ≤ w k)
    (hw_anti : AntitoneOn w (Set.Ici 1)) (haw : ∀ k ≥ 1, a k = w k * b k)
    (hA : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) atTop atTop) :
    _root_.Filter.liminf (fun n : ℕ ↦ (weightedCesaroMean b s n : EReal)) atTop ≤
      _root_.Filter.liminf (fun n : ℕ ↦ (weightedCesaroMean a s n : EReal)) atTop := by
  have hsup := limsup_weightedCesaroMean_le_of_antitoneOn_mul (s := -s) hb hw_nonneg hw_anti haw hA
  simp only [weightedCesaroMean_neg, EReal.coe_neg] at hsup
  change _root_.Filter.limsup (-(fun n : ℕ ↦ (weightedCesaroMean a s n : EReal))) atTop ≤
    _root_.Filter.limsup (-(fun n : ℕ ↦ (weightedCesaroMean b s n : EReal))) atTop at hsup
  rwa [EReal.limsup_neg, EReal.limsup_neg, EReal.neg_le_neg_iff] at hsup

/-- **Rajagopal's weighted Cesàro comparison theorem in `EReal`**: if $a_k, b_k > 0$ for $k \ge 1$,
$\sum_{k=1}^n a_k \to +\infty$, and $a_k / b_k$ is antitone on $\{k \mid k \ge 1\}$, then in
`EReal` the `a`-weighted lower and upper Cesàro limits lie between the `b`-weighted limits. -/
theorem rajagopal_weightedCesaroMean_ereal {a b s : ℕ → ℝ}
    (ha : ∀ k ≥ 1, 0 < a k) (hb : ∀ k ≥ 1, 0 < b k)
    (hA : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) atTop atTop)
    (h_anti : AntitoneOn (fun k : ℕ ↦ a k / b k) (Set.Ici 1)) :
    _root_.Filter.liminf (fun n : ℕ ↦ (weightedCesaroMean b s n : EReal)) atTop ≤
      _root_.Filter.liminf (fun n : ℕ ↦ (weightedCesaroMean a s n : EReal)) atTop ∧
    _root_.Filter.liminf (fun n : ℕ ↦ (weightedCesaroMean a s n : EReal)) atTop ≤
      _root_.Filter.limsup (fun n : ℕ ↦ (weightedCesaroMean a s n : EReal)) atTop ∧
    _root_.Filter.limsup (fun n : ℕ ↦ (weightedCesaroMean a s n : EReal)) atTop ≤
      _root_.Filter.limsup (fun n : ℕ ↦ (weightedCesaroMean b s n : EReal)) atTop := by
  have hb' : ∀ k ≥ 1, 0 ≤ b k := fun k hk ↦ (hb k hk).le
  have hw_nn : ∀ k ≥ 1, 0 ≤ a k / b k := fun k hk ↦ div_nonneg (ha k hk).le (hb k hk).le
  have haw : ∀ k ≥ 1, a k = (a k / b k) * b k :=
    fun k hk ↦ (div_mul_cancel₀ (a k) (hb k hk).ne').symm
  exact ⟨liminf_weightedCesaroMean_le_of_antitoneOn_mul hb' hw_nn h_anti haw hA,
    _root_.Filter.liminf_le_limsup,
    limsup_weightedCesaroMean_le_of_antitoneOn_mul hb' hw_nn h_anti haw hA⟩

/-- **Rajagopal's weighted Cesàro comparison theorem on `ℝ`**: when `weightedCesaroMean b s` is
eventually in `[M₁, M₂]`, `weightedCesaroMean a s` is bounded above and below along `atTop` and
satisfies `M₁ ≤ liminf b ≤ liminf a ≤ limsup a ≤ limsup b ≤ M₂`. -/
theorem rajagopal_weightedCesaroMean_real {a b s : ℕ → ℝ} {M₁ M₂ : ℝ}
    (ha : ∀ k ≥ 1, 0 < a k) (hb : ∀ k ≥ 1, 0 < b k)
    (hA : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) atTop atTop)
    (h_anti : AntitoneOn (fun k : ℕ ↦ a k / b k) (Set.Ici 1))
    (hbd : ∀ᶠ n in atTop, weightedCesaroMean b s n ∈ Set.Icc M₁ M₂) :
    IsBoundedUnder (· ≤ ·) atTop (weightedCesaroMean a s) ∧
    IsBoundedUnder (· ≥ ·) atTop (weightedCesaroMean a s) ∧
    M₁ ≤ _root_.Filter.liminf (weightedCesaroMean b s) atTop ∧
    _root_.Filter.liminf (weightedCesaroMean b s) atTop ≤
      _root_.Filter.liminf (weightedCesaroMean a s) atTop ∧
    _root_.Filter.liminf (weightedCesaroMean a s) atTop ≤
      _root_.Filter.limsup (weightedCesaroMean a s) atTop ∧
    _root_.Filter.limsup (weightedCesaroMean a s) atTop ≤
      _root_.Filter.limsup (weightedCesaroMean b s) atTop ∧
    _root_.Filter.limsup (weightedCesaroMean b s) atTop ≤ M₂ := by
  obtain ⟨h1, _, h3⟩ := rajagopal_weightedCesaroMean_ereal (s := s) ha hb hA h_anti
  exact real_bounds_of_ereal_sandwich hbd h1 h3

/-- Regularity transfer for weighted Cesàro means under antitone weight ratios. -/
theorem tendsto_weightedCesaroMean_of_antitoneOn_div {a b s : ℕ → ℝ} {L : ℝ}
    (ha : ∀ k ≥ 1, 0 < a k) (hb : ∀ k ≥ 1, 0 < b k)
    (hA : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) atTop atTop)
    (h_anti : AntitoneOn (fun k : ℕ ↦ a k / b k) (Set.Ici 1))
    (hlim : Tendsto (weightedCesaroMean b s) atTop (𝓝 L)) :
    Tendsto (weightedCesaroMean a s) atTop (𝓝 L) := by
  have hbd : ∀ᶠ n in atTop, weightedCesaroMean b s n ∈ Set.Icc (L - 1) (L + 1) :=
    (hlim.eventually (Ioo_mem_nhds (sub_one_lt L) (lt_add_one L))).mono
      fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
  obtain ⟨hu_le, hu_ge, _, hinf, _, hsup, _⟩ :=
    rajagopal_weightedCesaroMean_real ha hb hA h_anti hbd
  rw [hlim.liminf_eq] at hinf; rw [hlim.limsup_eq] at hsup
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup hu_le hu_ge
end PaperLib.Filter

/-! ### Part 2: Taylor's `· / ∞` L'Hôpital rule (`namespace PaperLib.deriv`) -/

namespace PaperLib.deriv

/-- Upper-limit inequality of Taylor's `· / ∞` L'Hôpital rule in `EReal` when $g(x) \to +\infty$. -/
theorem limsup_div_le_limsup_deriv_div_ereal {f g : ℝ → ℝ}
    (hf : ∀ᶠ x in atTop, DifferentiableAt ℝ f x) (hg : ∀ᶠ x in atTop, DifferentiableAt ℝ g x)
    (hg' : ∀ᶠ x in atTop, _root_.deriv g x ≠ 0) (hg_top : Tendsto g atTop atTop) :
    Filter.limsup (fun x : ℝ ↦ (f x / g x : EReal)) atTop ≤
      Filter.limsup (fun x : ℝ ↦ (_root_.deriv f x / _root_.deriv g x : EReal)) atTop := by
  refine ereal_le_of_forall_real_gt_add_pos fun M hM ε hε ↦ ?_
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hf.and (hg.and (hg'.and (eventually_lt_of_limsup_lt hM))))
  set C : ℝ := f X - M * g X
  have herr : Tendsto (fun x : ℝ ↦ C / g x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hg_top
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_gt_atTop X, hg_top.eventually_gt_atTop (max (g X) 0),
    herr.eventually (gt_mem_nhds hε)] with x hXx hgx herr_x
  have hgx_pos : 0 < g x := (le_max_right (g X) 0).trans_lt hgx
  have hgx_sub : 0 < g x - g X := sub_pos.mpr ((le_max_left (g X) 0).trans_lt hgx)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_deriv_eq_ratio_slope f hXx
    (fun t ht ↦ (hX t ht.1).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hX t ht.1.le).1.differentiableWithinAt) g
    (fun t ht ↦ (hX t ht.1).2.1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hX t ht.1.le).2.1.differentiableWithinAt)
  have hgc_ne : _root_.deriv g c ≠ 0 := (hX c hc_mem.1.le).2.2.1
  have hc_er : ((_root_.deriv f c / _root_.deriv g c : ℝ) : EReal) < (M : EReal) := by
    rw [EReal.coe_div]; exact (hX c hc_mem.1.le).2.2.2
  have hc_lt : _root_.deriv f c / _root_.deriv g c < M := EReal.coe_lt_coe_iff.mp hc_er
  have hslope_eq : (f x - f X) / (g x - g X) = _root_.deriv f c / _root_.deriv g c := by
    rw [div_eq_div_iff hgx_sub.ne' hgc_ne]; linarith [hc_eq]
  have hfx_lt : f x < M * g x + C := by
    have h1 : f x - f X < M * (g x - g X) := (div_lt_iff₀ hgx_sub).mp (hslope_eq.trans_lt hc_lt)
    dsimp only [C]; linarith
  have hdiv_lt : f x / g x < M + C / g x := by
    rw [div_lt_iff₀ hgx_pos, add_mul, div_mul_cancel₀ _ hgx_pos.ne']; exact hfx_lt
  rw [← EReal.coe_div]
  exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Lower-limit inequality of Taylor's `· / ∞` L'Hôpital rule in `EReal`. -/
theorem liminf_deriv_div_le_liminf_div_ereal {f g : ℝ → ℝ}
    (hf : ∀ᶠ x in atTop, DifferentiableAt ℝ f x) (hg : ∀ᶠ x in atTop, DifferentiableAt ℝ g x)
    (hg' : ∀ᶠ x in atTop, _root_.deriv g x ≠ 0) (hg_top : Tendsto g atTop atTop) :
    Filter.liminf (fun x : ℝ ↦ (_root_.deriv f x / _root_.deriv g x : EReal)) atTop ≤
      Filter.liminf (fun x : ℝ ↦ (f x / g x : EReal)) atTop := by
  have hsup := limsup_div_le_limsup_deriv_div_ereal (f := -f) (hf.mono fun _ hx ↦ hx.neg)
    hg hg' hg_top
  simp_rw [← EReal.coe_div, Pi.neg_apply, _root_.deriv.neg, neg_div,
    EReal.coe_neg, EReal.coe_div] at hsup
  change Filter.limsup (-(fun x : ℝ ↦ (f x / g x : EReal))) atTop ≤
    Filter.limsup (-(fun x : ℝ ↦ (_root_.deriv f x / _root_.deriv g x : EReal))) atTop at hsup
  rwa [EReal.limsup_neg, EReal.limsup_neg, EReal.neg_le_neg_iff] at hsup

/-- **Taylor's `· / ∞` L'Hôpital rule in `EReal`**: if $f, g : \mathbb{R} \to \mathbb{R}$ are
eventually differentiable as $x \to +\infty$, $g'(x) \ne 0$ eventually, and $g(x) \to +\infty$,
then $\liminf (f' / g') \le \liminf (f / g) \le \limsup (f / g) \le \limsup (f' / g')$. -/
theorem taylor_lhopital_atTop_ereal {f g : ℝ → ℝ}
    (hf : ∀ᶠ x in atTop, DifferentiableAt ℝ f x) (hg : ∀ᶠ x in atTop, DifferentiableAt ℝ g x)
    (hg' : ∀ᶠ x in atTop, _root_.deriv g x ≠ 0) (hg_top : Tendsto g atTop atTop) :
    Filter.liminf (fun x : ℝ ↦ (_root_.deriv f x / _root_.deriv g x : EReal)) atTop ≤
      Filter.liminf (fun x : ℝ ↦ (f x / g x : EReal)) atTop ∧
    Filter.liminf (fun x : ℝ ↦ (f x / g x : EReal)) atTop ≤
      Filter.limsup (fun x : ℝ ↦ (f x / g x : EReal)) atTop ∧
    Filter.limsup (fun x : ℝ ↦ (f x / g x : EReal)) atTop ≤
      Filter.limsup (fun x : ℝ ↦ (_root_.deriv f x / _root_.deriv g x : EReal)) atTop :=
  ⟨liminf_deriv_div_le_liminf_div_ereal hf hg hg' hg_top, Filter.liminf_le_limsup,
    limsup_div_le_limsup_deriv_div_ereal hf hg hg' hg_top⟩

/-- **Taylor's `· / ∞` L'Hôpital rule on `ℝ`** when `deriv f x / deriv g x` is eventually in
`[c₁, c₂]`. -/
theorem taylor_lhopital_atTop_real {f g : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hf : ∀ᶠ x in atTop, DifferentiableAt ℝ f x) (hg : ∀ᶠ x in atTop, DifferentiableAt ℝ g x)
    (hg' : ∀ᶠ x in atTop, _root_.deriv g x ≠ 0) (hg_top : Tendsto g atTop atTop)
    (hbd : ∀ᶠ x in atTop, _root_.deriv f x / _root_.deriv g x ∈ Set.Icc c₁ c₂) :
    IsBoundedUnder (· ≤ ·) atTop (fun x ↦ f x / g x) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun x ↦ f x / g x) ∧
    c₁ ≤ Filter.liminf (fun x ↦ _root_.deriv f x / _root_.deriv g x) atTop ∧
    Filter.liminf (fun x ↦ _root_.deriv f x / _root_.deriv g x) atTop ≤
      Filter.liminf (fun x ↦ f x / g x) atTop ∧
    Filter.liminf (fun x ↦ f x / g x) atTop ≤ Filter.limsup (fun x ↦ f x / g x) atTop ∧
    Filter.limsup (fun x ↦ f x / g x) atTop ≤
      Filter.limsup (fun x ↦ _root_.deriv f x / _root_.deriv g x) atTop ∧
    Filter.limsup (fun x ↦ _root_.deriv f x / _root_.deriv g x) atTop ≤ c₂ := by
  obtain ⟨h1, _, h3⟩ := taylor_lhopital_atTop_ereal hf hg hg' hg_top
  simp_rw [← EReal.coe_div] at h1 h3
  exact real_bounds_of_ereal_sandwich hbd h1 h3

/-- **L'Hôpital's `· / ∞` rule at `+∞` for finite limits**. -/
theorem lhopital_atTop {f g : ℝ → ℝ} {c : ℝ}
    (hf : ∀ᶠ x in atTop, DifferentiableAt ℝ f x) (hg : ∀ᶠ x in atTop, DifferentiableAt ℝ g x)
    (hg' : ∀ᶠ x in atTop, _root_.deriv g x ≠ 0) (hg_top : Tendsto g atTop atTop)
    (hdiv : Tendsto (fun x ↦ _root_.deriv f x / _root_.deriv g x) atTop (𝓝 c)) :
    Tendsto (fun x ↦ f x / g x) atTop (𝓝 c) := by
  obtain ⟨h1, _, h3⟩ := taylor_lhopital_atTop_ereal hf hg hg' hg_top
  simp_rw [← EReal.coe_div] at h1 h3
  have hdiv_er :
      Tendsto (fun x : ℝ ↦ ((_root_.deriv f x / _root_.deriv g x : ℝ) : EReal))
        atTop (𝓝 (c : EReal)) :=
    EReal.tendsto_coe.mpr hdiv
  rw [hdiv_er.liminf_eq] at h1; rw [hdiv_er.limsup_eq] at h3
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le h1 h3)

/-- **L'Hôpital's `· / ∞` rule at `+∞` for `+∞` limits**. -/
theorem lhopital_atTop_atTop {f g : ℝ → ℝ}
    (hf : ∀ᶠ x in atTop, DifferentiableAt ℝ f x) (hg : ∀ᶠ x in atTop, DifferentiableAt ℝ g x)
    (hg' : ∀ᶠ x in atTop, _root_.deriv g x ≠ 0) (hg_top : Tendsto g atTop atTop)
    (hdiv : Tendsto (fun x ↦ _root_.deriv f x / _root_.deriv g x) atTop atTop) :
    Tendsto (fun x ↦ f x / g x) atTop atTop := by
  obtain ⟨h1, _, _⟩ := taylor_lhopital_atTop_ereal hf hg hg' hg_top
  simp_rw [← EReal.coe_div] at h1
  have hdiv_er :
      Tendsto (fun x : ℝ ↦ ((_root_.deriv f x / _root_.deriv g x : ℝ) : EReal)) atTop (𝓝 ⊤) :=
    EReal.tendsto_coe_nhds_top_iff.mpr hdiv
  rw [hdiv_er.liminf_eq] at h1
  exact EReal.tendsto_coe_nhds_top_iff.mp (tendsto_of_le_liminf_of_limsup_le h1 le_top)

end PaperLib.deriv

/-! ### Part 3: Alexander–Rohrbach–Volkmann weighted `$w$`-densities
(`namespace PaperLib.NumberTheory`) -/

namespace PaperLib.NumberTheory

/-- An Alexander–Rohrbach–Volkmann weight sequence $w : \mathbb{N} \to \mathbb{R}$ satisfies
$w_k > 0$ for $k \ge 1$, $\sum_{k=1}^n w_k \to +\infty$, and $w_n / \sum_{k=1}^n w_k \to 0$. -/
@[expose] def IsWeightSeq (w : ℕ → ℝ) : Prop :=
  (∀ k ≥ 1, 0 < w k) ∧ Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, w k) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ w n / ∑ k ∈ Finset.Icc 1 n, w k) atTop (𝓝 0)

lemma isWeightSeq_def (w : ℕ → ℝ) :
    IsWeightSeq w = ((∀ k ≥ 1, 0 < w k) ∧
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, w k) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ w n / ∑ k ∈ Finset.Icc 1 n, w k) atTop (𝓝 0)) := rfl

@[grind =]
theorem isWeightSeq_iff {w : ℕ → ℝ} :
    IsWeightSeq w ↔ (∀ k ≥ 1, 0 < w k) ∧
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, w k) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ w n / ∑ k ∈ Finset.Icc 1 n, w k) atTop (𝓝 0) := Iff.rfl

/-- Every term $w_k$ ($k \ge 1$) of a weight sequence is strictly positive. -/
theorem IsWeightSeq.pos {w : ℕ → ℝ} (hw : IsWeightSeq w) {k : ℕ} (hk : 1 ≤ k) : 0 < w k := hw.1 k hk
/-- Every term $w_k$ ($k \ge 1$) of a weight sequence is nonnegative. -/
theorem IsWeightSeq.nonneg {w : ℕ → ℝ} (hw : IsWeightSeq w) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ w k :=
  (hw.pos hk).le
/-- Every weight sequence admits a positive weight at $k = 1$. -/
theorem IsWeightSeq.exists_pos {w : ℕ → ℝ} (hw : IsWeightSeq w) : ∃ k ≥ 1, 0 < w k :=
  ⟨1, le_rfl, hw.pos le_rfl⟩
/-- Partial sums $\sum_{k=1}^n w_k$ of a weight sequence diverge to $+\infty$. -/
theorem IsWeightSeq.tendsto_sum_atTop {w : ℕ → ℝ} (hw : IsWeightSeq w) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, w k) atTop atTop := hw.2.1
/-- Relative last-term ratios $w_n / \sum_{k=1}^n w_k$ of a weight sequence tend to $0$. -/
theorem IsWeightSeq.tendsto_div_sum_zero {w : ℕ → ℝ} (hw : IsWeightSeq w) :
    Tendsto (fun n : ℕ ↦ w n / ∑ k ∈ Finset.Icc 1 n, w k) atTop (𝓝 0) := hw.2.2

/-- Lower $w$-weighted density $\underline{d}_w(A)$ of $A \subseteq \mathbb{N}$. -/
noncomputable def lowerWeightedDensity (w : ℕ → ℝ) (A : Set ℕ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n) atTop

lemma lowerWeightedDensity_def (w : ℕ → ℝ) (A : Set ℕ) :
    lowerWeightedDensity w A =
      Filter.liminf
        (fun n : ℕ ↦ PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n) atTop := by rfl

/-- Upper $w$-weighted density $\overline{d}_w(A)$ of $A \subseteq \mathbb{N}$. -/
noncomputable def upperWeightedDensity (w : ℕ → ℝ) (A : Set ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n) atTop

lemma upperWeightedDensity_def (w : ℕ → ℝ) (A : Set ℕ) :
    upperWeightedDensity w A =
      Filter.limsup
        (fun n : ℕ ↦ PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n) atTop := by rfl

/-- $A \subseteq \mathbb{N}$ has $w$-weighted density $d \in \mathbb{R}$ if both its lower and upper
$w$-weighted densities equal $d$. -/
@[expose] def HasWeightedDensity (w : ℕ → ℝ) (A : Set ℕ) (d : ℝ) : Prop :=
  lowerWeightedDensity w A = d ∧ upperWeightedDensity w A = d

lemma hasWeightedDensity_def (w : ℕ → ℝ) (A : Set ℕ) (d : ℝ) :
    HasWeightedDensity w A d = (lowerWeightedDensity w A = d ∧ upperWeightedDensity w A = d) := rfl

@[simp, grind =]
theorem hasWeightedDensity_iff {w : ℕ → ℝ} {A : Set ℕ} {d : ℝ} :
    HasWeightedDensity w A d ↔ lowerWeightedDensity w A = d ∧ upperWeightedDensity w A = d :=
  Iff.rfl

/-- Totalized $w$-weighted density of $A \subseteq \mathbb{N}$. -/
noncomputable def weightedDensity (w : ℕ → ℝ) (A : Set ℕ) : ℝ :=
  if lowerWeightedDensity w A = upperWeightedDensity w A then lowerWeightedDensity w A else 0

lemma weightedDensity_def (w : ℕ → ℝ) (A : Set ℕ) :
    weightedDensity w A =
      if lowerWeightedDensity w A = upperWeightedDensity w A then lowerWeightedDensity w A
      else 0 := by rfl

/-- When $w_k \ge 0$ ($k \ge 1$), every empirical $w$-weighted ratio of $A$ is nonnegative. -/
theorem weightedCesaroMean_indicator_nonneg {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) (A : Set ℕ)
    (n : ℕ) : 0 ≤ PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n :=
  div_nonneg (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hw k (Finset.mem_Icc.mp hk).1)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) k))
    (Finset.sum_nonneg fun k hk ↦ hw k (Finset.mem_Icc.mp hk).1)

/-- When $w_k \ge 0$ ($k \ge 1$), every empirical $w$-weighted ratio of $A$ is at most $1$. -/
theorem weightedCesaroMean_indicator_le_one {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) (A : Set ℕ)
    (n : ℕ) : PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n ≤ 1 := by
  rw [PaperLib.Filter.weightedCesaroMean_def]
  set W := ∑ k ∈ Finset.Icc 1 n, w k
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun k hk ↦ hw k (Finset.mem_Icc.mp hk).1
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · rw [← hW0, div_zero]; exact zero_le_one
  · rw [div_le_one hW_pos]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_of_le_one_right (hw k (Finset.mem_Icc.mp hk).1)
      (by by_cases hkA : k ∈ A <;> simp [hkA])

/-- Upper-boundedness guard for `Filter.limsup` of `weightedCesaroMean w (A.indicator 1)` on `ℝ`. -/
theorem isBoundedUnder_le_weightedCesaroMean_indicator {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k)
    (A : Set ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n) :=
  isBoundedUnder_of ⟨1, weightedCesaroMean_indicator_le_one hw A⟩
/-- Coboundedness guard for `Filter.limsup` of `weightedCesaroMean w (A.indicator 1)` on `ℝ`. -/
theorem isCoboundedUnder_le_weightedCesaroMean_indicator {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k)
    (A : Set ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun n ↦ PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n) :=
  isCoboundedUnder_le_of_le atTop (weightedCesaroMean_indicator_nonneg hw A)
/-- Lower-boundedness guard for `Filter.liminf` of `weightedCesaroMean w (A.indicator 1)` on `ℝ`. -/
theorem isBoundedUnder_ge_weightedCesaroMean_indicator {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k)
    (A : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n) :=
  isBoundedUnder_of ⟨0, weightedCesaroMean_indicator_nonneg hw A⟩
/-- Coboundedness guard for `Filter.liminf` of `weightedCesaroMean w (A.indicator 1)` on `ℝ`. -/
theorem isCoboundedUnder_ge_weightedCesaroMean_indicator {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k)
    (A : Set ℕ) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun n ↦ PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n) :=
  isCoboundedUnder_ge_of_le atTop (weightedCesaroMean_indicator_le_one hw A)

/-- For nonnegative weights $w_k \ge 0$ ($k \ge 1$), `0 ≤ lowerWeightedDensity w A`. -/
theorem lowerWeightedDensity_nonneg {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) (A : Set ℕ) :
    0 ≤ lowerWeightedDensity w A :=
  le_liminf_of_le (isCoboundedUnder_ge_weightedCesaroMean_indicator hw A)
    (Eventually.of_forall (weightedCesaroMean_indicator_nonneg hw A))
/-- For nonnegative weights $w_k \ge 0$ ($k \ge 1$),
`lowerWeightedDensity w A ≤ upperWeightedDensity w A`. -/
theorem lowerWeightedDensity_le_upperWeightedDensity {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k)
    (A : Set ℕ) : lowerWeightedDensity w A ≤ upperWeightedDensity w A :=
  Filter.liminf_le_limsup (isBoundedUnder_le_weightedCesaroMean_indicator hw A)
    (isBoundedUnder_ge_weightedCesaroMean_indicator hw A)
/-- For nonnegative weights $w_k \ge 0$ ($k \ge 1$), `upperWeightedDensity w A ≤ 1`. -/
theorem upperWeightedDensity_le_one {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) (A : Set ℕ) :
    upperWeightedDensity w A ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_le_weightedCesaroMean_indicator hw A)
    (Eventually.of_forall (weightedCesaroMean_indicator_le_one hw A))
/-- Unit-interval chain `0 ≤ lowerWeightedDensity w A ≤ upperWeightedDensity w A ≤ 1`. -/
theorem weightedDensity_bounds {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) (A : Set ℕ) :
    0 ≤ lowerWeightedDensity w A ∧ lowerWeightedDensity w A ≤ upperWeightedDensity w A ∧
      upperWeightedDensity w A ≤ 1 :=
  ⟨lowerWeightedDensity_nonneg hw A, lowerWeightedDensity_le_upperWeightedDensity hw A,
    upperWeightedDensity_le_one hw A⟩

private lemma weightedCesaroMean_indicator_mono {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) {A B : Set ℕ}
    (hAB : A ⊆ B) (n : ℕ) :
    PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n ≤
      PaperLib.Filter.weightedCesaroMean w (B.indicator 1) n := by
  rw [PaperLib.Filter.weightedCesaroMean_def, PaperLib.Filter.weightedCesaroMean_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k hk ↦ ?_)
    (Finset.sum_nonneg fun k hk ↦ hw k (Finset.mem_Icc.mp hk).1)
  refine mul_le_mul_of_nonneg_left ?_ (hw k (Finset.mem_Icc.mp hk).1)
  by_cases hkA : k ∈ A
  · simp [hkA, hAB hkA]
  · rw [Set.indicator_of_notMem hkA]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) k

/-- Monotonicity of `lowerWeightedDensity` under set inclusion for nonnegative weights. -/
theorem lowerWeightedDensity_mono {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) {A B : Set ℕ}
    (hAB : A ⊆ B) : lowerWeightedDensity w A ≤ lowerWeightedDensity w B :=
  Filter.liminf_le_liminf (Eventually.of_forall (weightedCesaroMean_indicator_mono hw hAB))
    (isBoundedUnder_ge_weightedCesaroMean_indicator hw A)
    (isCoboundedUnder_ge_weightedCesaroMean_indicator hw B)
/-- Monotonicity of `upperWeightedDensity` under set inclusion for nonnegative weights. -/
theorem upperWeightedDensity_mono {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) {A B : Set ℕ}
    (hAB : A ⊆ B) : upperWeightedDensity w A ≤ upperWeightedDensity w B :=
  Filter.limsup_le_limsup (Eventually.of_forall (weightedCesaroMean_indicator_mono hw hAB))
    (isCoboundedUnder_le_weightedCesaroMean_indicator hw A)
    (isBoundedUnder_le_weightedCesaroMean_indicator hw B)
/-- Characterization of `HasWeightedDensity w A d` as convergence of the empirical $w$-weighted
Cesàro means when $w_k \ge 0$ for $k \ge 1$. -/
theorem hasWeightedDensity_iff_tendsto {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) {A : Set ℕ} {d : ℝ} :
    HasWeightedDensity w A d ↔
      Tendsto (fun n : ℕ ↦ PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n) atTop (𝓝 d) :=
  ⟨fun ⟨hl, hu⟩ ↦ tendsto_of_le_liminf_of_limsup_le hl.symm.le hu.le
    (isBoundedUnder_le_weightedCesaroMean_indicator hw A)
    (isBoundedUnder_ge_weightedCesaroMean_indicator hw A), fun h ↦ ⟨h.liminf_eq, h.limsup_eq⟩⟩
/-- If $A$ has $w$-weighted density $d$, then `weightedDensity w A = d`. -/
theorem HasWeightedDensity.weightedDensity_eq {w : ℕ → ℝ} {A : Set ℕ} {d : ℝ}
    (h : HasWeightedDensity w A d) : weightedDensity w A = d := by
  simp [weightedDensity_def, h.1, h.2]
/-- For nonnegative weights, `weightedDensity w A ∈ [0, 1]`. -/
theorem weightedDensity_mem_Icc {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) (A : Set ℕ) :
    weightedDensity w A ∈ Set.Icc 0 1 := by
  rw [weightedDensity_def]; split_ifs with heq
  · exact ⟨lowerWeightedDensity_nonneg hw A, heq.trans_le (upperWeightedDensity_le_one hw A)⟩
  · exact ⟨le_rfl, zero_le_one⟩

@[simp, grind =]
theorem lowerWeightedDensity_empty (w : ℕ → ℝ) : lowerWeightedDensity w ∅ = 0 := by
  simp [lowerWeightedDensity_def]
@[simp, grind =]
theorem upperWeightedDensity_empty (w : ℕ → ℝ) : upperWeightedDensity w ∅ = 0 := by
  simp [upperWeightedDensity_def]
/-- The empty set has $w$-weighted density $0$ for every weight sequence $w$. -/
theorem hasWeightedDensity_empty (w : ℕ → ℝ) : HasWeightedDensity w ∅ 0 :=
  ⟨lowerWeightedDensity_empty w, upperWeightedDensity_empty w⟩
@[simp, grind =]
theorem weightedDensity_empty (w : ℕ → ℝ) : weightedDensity w ∅ = 0 :=
  (hasWeightedDensity_empty w).weightedDensity_eq

private lemma eventually_sum_Icc_pos {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k)
    (hpos : ∃ k ≥ 1, 0 < w k) : ∀ᶠ n : ℕ in atTop, 0 < ∑ k ∈ Finset.Icc 1 n, w k := by
  obtain ⟨k₀, hk₀1, hwk₀⟩ := hpos
  filter_upwards [eventually_ge_atTop k₀] with n hn
  exact hwk₀.trans_le (Finset.single_le_sum (fun k hk ↦ hw k (Finset.mem_Icc.mp hk).1)
    (Finset.mem_Icc.mpr ⟨hk₀1, hn⟩))

/-- When $w_k \ge 0$ ($k \ge 1$) and at least one weight is positive, `Set.univ` has $w$-weighted
density $1$. -/
theorem hasWeightedDensity_univ {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) (hpos : ∃ k ≥ 1, 0 < w k) :
    HasWeightedDensity w Set.univ 1 := by
  rw [hasWeightedDensity_iff_tendsto hw]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_sum_Icc_pos hw hpos] with n hn
  simp [Set.indicator_univ, hn.ne']

/-- When $w_k \ge 0$ ($k \ge 1$) and some $w_k > 0$, `lowerWeightedDensity w Set.univ = 1`. -/
theorem lowerWeightedDensity_univ {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) (hpos : ∃ k ≥ 1, 0 < w k) :
    lowerWeightedDensity w Set.univ = 1 := (hasWeightedDensity_univ hw hpos).1

/-- When $w_k \ge 0$ ($k \ge 1$) and some $w_k > 0$, `upperWeightedDensity w Set.univ = 1`. -/
theorem upperWeightedDensity_univ {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) (hpos : ∃ k ≥ 1, 0 < w k) :
    upperWeightedDensity w Set.univ = 1 := (hasWeightedDensity_univ hw hpos).2

/-- When $w_k \ge 0$ ($k \ge 1$) and some $w_k > 0$, `weightedDensity w Set.univ = 1`. -/
theorem weightedDensity_univ {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) (hpos : ∃ k ≥ 1, 0 < w k) :
    weightedDensity w Set.univ = 1 := (hasWeightedDensity_univ hw hpos).weightedDensity_eq

/-- Complement duality $\overline{d}_w(A^c) + \underline{d}_w(A) = 1$ for nonnegative weights with
at least one positive term. -/
theorem upperWeightedDensity_compl_add_lowerWeightedDensity {w : ℕ → ℝ}
    (hw : ∀ k ≥ 1, 0 ≤ w k) (hpos : ∃ k ≥ 1, 0 < w k) (A : Set ℕ) :
    upperWeightedDensity w Aᶜ + lowerWeightedDensity w A = 1 := by
  have hev : (fun n ↦ PaperLib.Filter.weightedCesaroMean w (Aᶜ.indicator 1) n) =ᶠ[atTop]
      fun n ↦ 1 - PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n := by
    filter_upwards [eventually_sum_Icc_pos hw hpos] with n hn
    rw [PaperLib.Filter.weightedCesaroMean_def, PaperLib.Filter.weightedCesaroMean_def,
      eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
    have hsum : ∑ x ∈ Finset.Icc 1 n, (w x * Aᶜ.indicator 1 x + w x * A.indicator 1 x) =
        ∑ x ∈ Finset.Icc 1 n, w x :=
      Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
    rw [hsum, div_self hn.ne']
  have hanti : Antitone (fun x : ℝ ↦ 1 - x) := fun _ _ h ↦ sub_le_sub_left h 1
  have h_compl : upperWeightedDensity w Aᶜ = 1 - lowerWeightedDensity w A := by
    rw [upperWeightedDensity_def, lowerWeightedDensity_def, Filter.limsup_congr hev]
    exact (hanti.map_limsInf_of_continuousAt
      (F := Filter.map (fun n ↦ PaperLib.Filter.weightedCesaroMean w (A.indicator 1) n) atTop)
      (continuous_sub_left (1 : ℝ)).continuousAt
      (isCoboundedUnder_ge_weightedCesaroMean_indicator hw A)
      (isBoundedUnder_ge_weightedCesaroMean_indicator hw A)).symm
  linarith

/-- Symmetric complement duality $\underline{d}_w(A^c) + \overline{d}_w(A) = 1$. -/
theorem lowerWeightedDensity_compl_add_upperWeightedDensity {w : ℕ → ℝ}
    (hw : ∀ k ≥ 1, 0 ≤ w k) (hpos : ∃ k ≥ 1, 0 < w k) (A : Set ℕ) :
    lowerWeightedDensity w Aᶜ + upperWeightedDensity w A = 1 := by
  have h := upperWeightedDensity_compl_add_lowerWeightedDensity hw hpos Aᶜ
  rw [compl_compl] at h; linarith

/-- Complement rule for `HasWeightedDensity`. -/
theorem HasWeightedDensity.compl {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k)
    (hpos : ∃ k ≥ 1, 0 < w k) {A : Set ℕ} {d : ℝ} (hA : HasWeightedDensity w A d) :
    HasWeightedDensity w Aᶜ (1 - d) :=
  ⟨by linarith [lowerWeightedDensity_compl_add_upperWeightedDensity hw hpos A, hA.2],
    by linarith [upperWeightedDensity_compl_add_lowerWeightedDensity hw hpos A, hA.1]⟩

/-- Every finite subset $A \subseteq \mathbb{N}$ has $w$-weighted density $0$ for any weight
sequence $w$. -/
theorem IsWeightSeq.hasWeightedDensity_zero_of_finite {w : ℕ → ℝ} (hw : IsWeightSeq w)
    {A : Set ℕ} (hA : A.Finite) : HasWeightedDensity w A 0 := by
  classical
  rw [hasWeightedDensity_iff_tendsto (fun k hk ↦ hw.nonneg hk)]
  set C : ℝ := ∑ k ∈ hA.toFinset.filter (1 ≤ ·), w k
  refine squeeze_zero (weightedCesaroMean_indicator_nonneg (fun k hk ↦ hw.nonneg hk) A)
    (fun n ↦ ?_) ((tendsto_const_nhds (x := C)).div_atTop hw.tendsto_sum_atTop)
  rw [PaperLib.Filter.weightedCesaroMean_def]
  refine div_le_div_of_nonneg_right ?_
    (Finset.sum_nonneg fun k hk ↦ hw.nonneg (Finset.mem_Icc.mp hk).1)
  calc ∑ k ∈ Finset.Icc 1 n, w k * A.indicator 1 k
      = ∑ k ∈ (Finset.Icc 1 n).filter (· ∈ A), w k := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ ↦ by by_cases hkA : k ∈ A <;> simp [hkA]
    _ ≤ C := Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ by
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          exact Finset.mem_filter.mpr ⟨hA.mem_toFinset.mpr hk.2, hk.1.1⟩)
        (fun k hk _ ↦ hw.nonneg (Finset.mem_filter.mp hk).2)

/-- **Rajagopal's monotone-ratio comparison for weighted densities**: if $f_k, g_k > 0$ ($k \ge 1$),
$\sum_{k=1}^n f_k \to +\infty$, and $f_k / g_k$ is antitone on $\{k \mid k \ge 1\}$, then
$0 \le \underline{d}_g(A) \le \underline{d}_f(A) \le \overline{d}_f(A) \le \overline{d}_g(A) \le 1$.
-/
theorem weightedDensity_bounds_of_antitoneOn_div {f g : ℕ → ℝ}
    (hf : ∀ k ≥ 1, 0 < f k) (hg : ∀ k ≥ 1, 0 < g k)
    (hF : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, f k) atTop atTop)
    (h_anti : AntitoneOn (fun k : ℕ ↦ f k / g k) (Set.Ici 1)) (A : Set ℕ) :
    0 ≤ lowerWeightedDensity g A ∧
      lowerWeightedDensity g A ≤ lowerWeightedDensity f A ∧
      lowerWeightedDensity f A ≤ upperWeightedDensity f A ∧
      upperWeightedDensity f A ≤ upperWeightedDensity g A ∧
      upperWeightedDensity g A ≤ 1 := by
  have hg_nn : ∀ k ≥ 1, 0 ≤ g k := fun k hk ↦ (hg k hk).le
  have hbd : ∀ᶠ n in atTop,
      PaperLib.Filter.weightedCesaroMean g (A.indicator 1) n ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun n ↦
      ⟨weightedCesaroMean_indicator_nonneg hg_nn A n, weightedCesaroMean_indicator_le_one hg_nn A n⟩
  obtain ⟨_, _, h1, h2, h3, h4, h5⟩ :=
    PaperLib.Filter.rajagopal_weightedCesaroMean_real hf hg hF h_anti hbd
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Transfer of `HasWeightedDensity` from $g$ to $f$ when $f_k / g_k$ is antitone and
$\sum_{k=1}^n f_k \to +\infty$. -/
theorem HasWeightedDensity.of_antitoneOn_div {f g : ℕ → ℝ} {A : Set ℕ} {d : ℝ}
    (hf : ∀ k ≥ 1, 0 < f k) (hg : ∀ k ≥ 1, 0 < g k)
    (hF : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, f k) atTop atTop)
    (h_anti : AntitoneOn (fun k : ℕ ↦ f k / g k) (Set.Ici 1))
    (hA : HasWeightedDensity g A d) : HasWeightedDensity f A d := by
  obtain ⟨_, hlo, hmid, hhi, _⟩ := weightedDensity_bounds_of_antitoneOn_div hf hg hF h_anti A
  exact ⟨by linarith [hA.1, hA.2], by linarith [hA.1, hA.2]⟩

/-- The constant sequence $w_k = 1$ is an Alexander–Rohrbach–Volkmann weight sequence. -/
theorem isWeightSeq_const_one : IsWeightSeq (fun _ : ℕ ↦ (1 : ℝ)) :=
  ⟨fun _ _ ↦ zero_lt_one, tendsto_natCast_atTop_atTop.congr fun _ ↦ by simp [Nat.card_Icc],
    tendsto_one_div_atTop_nhds_zero_nat.congr fun _ ↦ by simp [Nat.card_Icc]⟩

private lemma weightedCesaroMean_const_one_eq_prefixCardIcc (A : Set ℕ) (n : ℕ) :
    PaperLib.Filter.weightedCesaroMean (fun _ : ℕ ↦ (1 : ℝ)) (A.indicator 1) n =
      (Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ) := by
  classical
  rw [PaperLib.Filter.weightedCesaroMean_def, Dynamics.prefixCardIcc_eq_card_filter]
  have hden : (∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) = (n : ℝ) := by simp [Nat.card_Icc]
  have hnum : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) * A.indicator 1 k) =
      (((Finset.Icc 1 n).filter (· ∈ A)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hkA : k ∈ A <;> simp [hkA]
  rw [hnum, hden]

/-- Uniform-weight lower density equals `ProbabilityTheory.lowerAsymptoticDensity`. -/
theorem lowerWeightedDensity_const_one (A : Set ℕ) :
    lowerWeightedDensity (fun _ : ℕ ↦ (1 : ℝ)) A =
      ProbabilityTheory.lowerAsymptoticDensity A := by
  have hdiff : Tendsto (fun n : ℕ ↦
      PaperLib.Filter.weightedCesaroMean (fun _ : ℕ ↦ (1 : ℝ)) (A.indicator 1) n -
        ProbabilityTheory.natInitialDensity A n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_atTop_nhds_zero_nat
    have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, weightedCesaroMean_const_one_eq_prefixCardIcc,
      ProbabilityTheory.natInitialDensity_def,
      PaperLib.ProbabilityTheory.natInitialCount_eq_prefixCard,
      ← sub_div, abs_div, hn_abs, abs_sub_comm]
    exact div_le_div_of_nonneg_right (Dynamics.abs_prefixCard_sub_prefixCardIcc_le_one A n)
      (Nat.cast_nonneg n)
  exact (liminf_and_limsup_eq_of_tendsto_sub_zero
    (ProbabilityTheory.isBoundedUnder_le_natInitialDensity A)
    (ProbabilityTheory.isBoundedUnder_ge_natInitialDensity A) hdiff).1

/-- Uniform-weight upper density equals `Dynamics.upperNaturalDensity`. -/
theorem upperWeightedDensity_const_one (A : Set ℕ) :
    upperWeightedDensity (fun _ : ℕ ↦ (1 : ℝ)) A = Dynamics.upperNaturalDensity A := by
  rw [upperWeightedDensity_def, Dynamics.upperNaturalDensity_def]
  simp_rw [weightedCesaroMean_const_one_eq_prefixCardIcc]

/-- Uniform-weight density coincides with `ProbabilityTheory.HasAsymptoticDensity`. -/
theorem hasWeightedDensity_const_one_iff {A : Set ℕ} {d : ℝ} :
    HasWeightedDensity (fun _ : ℕ ↦ (1 : ℝ)) A d ↔ ProbabilityTheory.HasAsymptoticDensity A d := by
  rw [hasWeightedDensity_iff, lowerWeightedDensity_const_one, upperWeightedDensity_const_one,
    ProbabilityTheory.hasAsymptoticDensity_iff_lower_eq_upper]

/-! ### Part 4: Logarithmic density, Halberstam–Roth chain, and dyadic separation -/

/-- Harmonic partial sum $\sum_{k \in \{1, \dots, n\} \cap A} \frac{1}{k}$ of $A \subseteq
\mathbb{N}$ up to $n$. -/
noncomputable def harmonicSubsetSum (A : Set ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, A.indicator (fun k : ℕ ↦ (1 : ℝ) / k) k
lemma harmonicSubsetSum_def (A : Set ℕ) (n : ℕ) :
    harmonicSubsetSum A n =
      ∑ k ∈ Finset.Icc 1 n, A.indicator (fun k : ℕ ↦ (1 : ℝ) / k) k := by rfl
@[simp, grind =]
theorem harmonicSubsetSum_zero (A : Set ℕ) : harmonicSubsetSum A 0 = 0 := by
  simp [harmonicSubsetSum]
@[simp, grind =]
theorem harmonicSubsetSum_empty (n : ℕ) : harmonicSubsetSum ∅ n = 0 := by simp [harmonicSubsetSum]
/-- On `Set.univ`, `harmonicSubsetSum` equals $\sum_{k=1}^n 1 / k$. -/
theorem harmonicSubsetSum_univ (n : ℕ) :
    harmonicSubsetSum Set.univ n = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by simp [harmonicSubsetSum]
/-- `harmonicSubsetSum A n` equals $\sum_{k=1}^n (1 / k) \cdot \mathbf{1}_A(k)$. -/
theorem harmonicSubsetSum_eq_sum_mul_indicator (A : Set ℕ) (n : ℕ) :
    harmonicSubsetSum A n = ∑ k ∈ Finset.Icc 1 n, ((1 : ℝ) / k) * A.indicator 1 k :=
  Finset.sum_congr rfl fun k _ ↦ by by_cases hkA : k ∈ A <;> simp [hkA]

/-- Lower logarithmic density $\underline{\delta}(A) = \liminf_{n \to \infty}
(\mathrm{harmonicSubsetSum}\ A\ n) / \log n$. -/
noncomputable def lowerLogDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ harmonicSubsetSum A n / Real.log n) atTop
lemma lowerLogDensity_def (A : Set ℕ) :
    lowerLogDensity A =
      Filter.liminf (fun n : ℕ ↦ harmonicSubsetSum A n / Real.log n) atTop := by rfl

/-- Upper logarithmic density $\overline{\delta}(A) = \limsup_{n \to \infty}
(\mathrm{harmonicSubsetSum}\ A\ n) / \log n$. -/
noncomputable def upperLogDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ harmonicSubsetSum A n / Real.log n) atTop
lemma upperLogDensity_def (A : Set ℕ) :
    upperLogDensity A =
      Filter.limsup (fun n : ℕ ↦ harmonicSubsetSum A n / Real.log n) atTop := by rfl

/-- $A \subseteq \mathbb{N}$ has logarithmic density $d \in \mathbb{R}$ if
$(\mathrm{harmonicSubsetSum}\ A\ n) / \log n \to d$ as $n \to \infty$. -/
@[expose] def HasLogDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ harmonicSubsetSum A n / Real.log n) atTop (𝓝 d)
lemma hasLogDensity_def (A : Set ℕ) (d : ℝ) :
    HasLogDensity A d = Tendsto (fun n : ℕ ↦ harmonicSubsetSum A n / Real.log n) atTop (𝓝 d) := rfl
@[simp, grind =]
theorem hasLogDensity_iff {A : Set ℕ} {d : ℝ} :
    HasLogDensity A d ↔
      Tendsto (fun n : ℕ ↦ harmonicSubsetSum A n / Real.log n) atTop (𝓝 d) := Iff.rfl

/-- Totalized logarithmic density of $A \subseteq \mathbb{N}$. -/
noncomputable def logDensity (A : Set ℕ) : ℝ :=
  if lowerLogDensity A = upperLogDensity A then lowerLogDensity A else 0
lemma logDensity_def (A : Set ℕ) :
    logDensity A =
      if lowerLogDensity A = upperLogDensity A then lowerLogDensity A else 0 := by rfl

private lemma log_le_sum_one_div_and_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    Real.log n ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ∧
      (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) ≤ 1 + Real.log n := by
  have hcast : (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
    simp [harmonic_eq_sum_Icc, one_div]
  rw [← hcast]
  exact ⟨(Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (Nat.le_succ n))).trans
    (log_add_one_le_harmonic n), harmonic_le_one_add_log n⟩

private lemma tendsto_log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Asymptotic equivalence $\sum_{k=1}^n \frac{1}{k} \sim \log n$ as $n \to \infty$. -/
theorem isEquivalent_sum_one_div_log :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) ~[atTop] fun n : ℕ ↦ Real.log n := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_nat_atTop.eventually_ge_atTop (1 / c)] with n hn1 hlog
  obtain ⟨hlo, hhi⟩ := log_le_sum_one_div_and_le_one_add_log hn1
  have hlog_pos : 0 < Real.log n := (one_div_pos.mpr hc).trans_le hlog
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo),
    abs_of_pos hlog_pos]
  linarith [(div_le_iff₀ hc).mp hlog]

/-- The harmonic weight sequence $w_k = 1 / k$ is an Alexander–Rohrbach–Volkmann weight sequence. -/
theorem isWeightSeq_one_div : IsWeightSeq (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  refine ⟨fun k hk ↦ one_div_pos.mpr (Nat.cast_pos.mpr hk),
    isEquivalent_sum_one_div_log.symm.tendsto_atTop tendsto_log_nat_atTop, ?_⟩
  refine squeeze_zero' ?_ ?_ tendsto_one_div_atTop_nhds_zero_nat
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact div_nonneg (by positivity)
      (Finset.sum_nonneg fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hH1 : 1 ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
      have hsingle := Finset.single_le_sum (f := fun k : ℕ ↦ (1 : ℝ) / k)
        (fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; positivity)
        (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩ : (1 : ℕ) ∈ Finset.Icc 1 n)
      simpa using hsingle
    exact div_le_self (by positivity) hH1

private lemma tendsto_harmonicSubsetSum_div_log_sub_weightedCesaroMean (A : Set ℕ) :
    Tendsto (fun n : ℕ ↦ harmonicSubsetSum A n / Real.log n -
      PaperLib.Filter.weightedCesaroMean (fun k : ℕ ↦ 1 / (k : ℝ)) (A.indicator 1) n)
      atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_nat_atTop)
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  obtain ⟨hlo, hhi⟩ := log_le_sum_one_div_and_le_one_add_log (by omega : 1 ≤ n)
  set H := ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k
  have hH_pos : 0 < H := hlog_pos.trans_le hlo
  set v := PaperLib.Filter.weightedCesaroMean (fun k : ℕ ↦ 1 / (k : ℝ)) (A.indicator 1) n
  have hv_nn : 0 ≤ v :=
    weightedCesaroMean_indicator_nonneg (fun k hk ↦ isWeightSeq_one_div.nonneg hk) A n
  have hv_le : v ≤ 1 :=
    weightedCesaroMean_indicator_le_one (fun k hk ↦ isWeightSeq_one_div.nonneg hk) A n
  have hS_eq : harmonicSubsetSum A n = v * H := by
    rw [harmonicSubsetSum_eq_sum_mul_indicator, eq_comm]; dsimp only [v, H]
    rw [PaperLib.Filter.weightedCesaroMean_def, div_mul_cancel₀ _ hH_pos.ne']
  have hdiff_eq :
      harmonicSubsetSum A n / Real.log n - v = v * ((H - Real.log n) / Real.log n) := by
    rw [hS_eq]; field_simp [hlog_pos.ne']
  have hq_nn : 0 ≤ (H - Real.log n) / Real.log n := div_nonneg (sub_nonneg.mpr hlo) hlog_pos.le
  rw [Real.norm_eq_abs, abs_of_nonneg (hdiff_eq ▸ mul_nonneg hv_nn hq_nn), hdiff_eq]
  exact (mul_le_of_le_one_left hq_nn hv_le).trans
    (div_le_div_of_nonneg_right (by linarith) hlog_pos.le)

/-- Lower logarithmic density coincides with `(1 / k)`-weighted lower density. -/
theorem lowerLogDensity_eq_lowerWeightedDensity (A : Set ℕ) :
    lowerLogDensity A = lowerWeightedDensity (fun k : ℕ ↦ 1 / (k : ℝ)) A :=
  (liminf_and_limsup_eq_of_tendsto_sub_zero
    (isBoundedUnder_le_weightedCesaroMean_indicator (fun _ hk ↦ isWeightSeq_one_div.nonneg hk) A)
    (isBoundedUnder_ge_weightedCesaroMean_indicator (fun _ hk ↦ isWeightSeq_one_div.nonneg hk) A)
    (tendsto_harmonicSubsetSum_div_log_sub_weightedCesaroMean A)).1

/-- Upper logarithmic density coincides with `(1 / k)`-weighted upper density. -/
theorem upperLogDensity_eq_upperWeightedDensity (A : Set ℕ) :
    upperLogDensity A = upperWeightedDensity (fun k : ℕ ↦ 1 / (k : ℝ)) A :=
  (liminf_and_limsup_eq_of_tendsto_sub_zero
    (isBoundedUnder_le_weightedCesaroMean_indicator (fun _ hk ↦ isWeightSeq_one_div.nonneg hk) A)
    (isBoundedUnder_ge_weightedCesaroMean_indicator (fun _ hk ↦ isWeightSeq_one_div.nonneg hk) A)
    (tendsto_harmonicSubsetSum_div_log_sub_weightedCesaroMean A)).2

/-- `HasLogDensity A d` coincides with `HasWeightedDensity (fun k ↦ 1 / (k : ℝ)) A d`. -/
theorem hasLogDensity_iff_hasWeightedDensity {A : Set ℕ} {d : ℝ} :
    HasLogDensity A d ↔ HasWeightedDensity (fun k : ℕ ↦ 1 / (k : ℝ)) A d := by
  rw [hasLogDensity_iff, hasWeightedDensity_iff_tendsto
    (fun _ hk ↦ isWeightSeq_one_div.nonneg hk)]
  have hdiff := tendsto_harmonicSubsetSum_div_log_sub_weightedCesaroMean A
  exact ⟨fun h ↦ by simpa only [sub_zero, sub_sub_cancel] using h.sub hdiff,
    fun h ↦ by simpa only [add_zero, add_sub_cancel] using h.add hdiff⟩

/-- Characterization of `HasLogDensity A d` via equality of lower and upper logarithmic
densities. -/
theorem hasLogDensity_iff_lower_eq_upper {A : Set ℕ} {d : ℝ} :
    HasLogDensity A d ↔ lowerLogDensity A = d ∧ upperLogDensity A = d := by
  rw [hasLogDensity_iff_hasWeightedDensity, hasWeightedDensity_iff,
    lowerLogDensity_eq_lowerWeightedDensity, upperLogDensity_eq_upperWeightedDensity]

/-- If $A$ has logarithmic density $d$, then `logDensity A = d`. -/
theorem HasLogDensity.logDensity_eq {A : Set ℕ} {d : ℝ} (h : HasLogDensity A d) :
    logDensity A = d := by
  obtain ⟨hl, hu⟩ := hasLogDensity_iff_lower_eq_upper.mp h
  simp [logDensity_def, hl, hu]

@[simp, grind =]
theorem lowerLogDensity_empty : lowerLogDensity ∅ = 0 := by
  rw [lowerLogDensity_eq_lowerWeightedDensity, lowerWeightedDensity_empty]

@[simp, grind =]
theorem upperLogDensity_empty : upperLogDensity ∅ = 0 := by
  rw [upperLogDensity_eq_upperWeightedDensity, upperWeightedDensity_empty]

@[simp, grind =]
theorem lowerLogDensity_univ : lowerLogDensity Set.univ = 1 :=
  lowerLogDensity_eq_lowerWeightedDensity Set.univ ▸
    lowerWeightedDensity_univ (fun _ hk ↦ isWeightSeq_one_div.nonneg hk)
      isWeightSeq_one_div.exists_pos

@[simp, grind =]
theorem upperLogDensity_univ : upperLogDensity Set.univ = 1 :=
  upperLogDensity_eq_upperWeightedDensity Set.univ ▸
    upperWeightedDensity_univ (fun _ hk ↦ isWeightSeq_one_div.nonneg hk)
      isWeightSeq_one_div.exists_pos

/-- Complement duality $\overline{\delta}(A^c) + \underline{\delta}(A) = 1$ for logarithmic
densities. -/
theorem upperLogDensity_compl_add_lowerLogDensity (A : Set ℕ) :
    upperLogDensity Aᶜ + lowerLogDensity A = 1 := by
  rw [upperLogDensity_eq_upperWeightedDensity, lowerLogDensity_eq_lowerWeightedDensity]
  exact upperWeightedDensity_compl_add_lowerWeightedDensity
    (fun _ hk ↦ isWeightSeq_one_div.nonneg hk) isWeightSeq_one_div.exists_pos A

/-- **Halberstam–Roth inequality chain**: for every subset $A \subseteq \mathbb{N}$,
$0 \le \underline{d}(A) \le \underline{\delta}(A) \le \overline{\delta}(A) \le \overline{d}(A)
\le 1$. -/
theorem asymptotic_log_density_bounds (A : Set ℕ) :
    0 ≤ ProbabilityTheory.lowerAsymptoticDensity A ∧
      ProbabilityTheory.lowerAsymptoticDensity A ≤ lowerLogDensity A ∧
      lowerLogDensity A ≤ upperLogDensity A ∧
      upperLogDensity A ≤ Dynamics.upperNaturalDensity A ∧
      Dynamics.upperNaturalDensity A ≤ 1 := by
  have hanti : AntitoneOn (fun k : ℕ ↦ (1 / (k : ℝ)) / (1 : ℝ)) (Set.Ici 1) := fun i hi j _ hij ↦ by
    simp only [div_one]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Set.mem_Ici.mp hi)) (Nat.cast_le.mpr hij)
  have hb := weightedDensity_bounds_of_antitoneOn_div (fun _ hk ↦ isWeightSeq_one_div.pos hk)
    (fun _ _ ↦ zero_lt_one) isWeightSeq_one_div.tendsto_sum_atTop hanti A
  rwa [lowerWeightedDensity_const_one, upperWeightedDensity_const_one,
    ← lowerLogDensity_eq_lowerWeightedDensity, ← upperLogDensity_eq_upperWeightedDensity] at hb

/-- Every subset $A \subseteq \mathbb{N}$ with asymptotic natural density $d$ also has logarithmic
density $d$. -/
theorem hasLogDensity_of_hasAsymptoticDensity {A : Set ℕ} {d : ℝ}
    (hA : ProbabilityTheory.HasAsymptoticDensity A d) : HasLogDensity A d := by
  obtain ⟨_, h1, h2, h3, _⟩ := asymptotic_log_density_bounds A
  rw [hA.lowerAsymptoticDensity_eq] at h1; rw [hA.upperNaturalDensity_eq] at h3
  exact hasLogDensity_iff_lower_eq_upper.mpr ⟨by linarith, by linarith⟩

/-! #### Strict separation witness: alternating dyadic blocks -/

/-- Union $D = \bigcup_{m=0}^{\infty} [2^{2m}, 2^{2m+1}) \subseteq \mathbb{N}$ of even-exponent
dyadic intervals, which has logarithmic density $1 / 2$ while possessing no asymptotic natural
density. -/
@[expose] def dyadicBlockSet : Set ℕ := {k : ℕ | ∃ m : ℕ, 2 ^ (2 * m) ≤ k ∧ k < 2 ^ (2 * m + 1)}

lemma dyadicBlockSet_def :
    dyadicBlockSet = {k : ℕ | ∃ m : ℕ, 2 ^ (2 * m) ≤ k ∧ k < 2 ^ (2 * m + 1)} := rfl

@[grind =]
theorem mem_dyadicBlockSet_iff {k : ℕ} :
    k ∈ dyadicBlockSet ↔ ∃ m : ℕ, 2 ^ (2 * m) ≤ k ∧ k < 2 ^ (2 * m + 1) := Iff.rfl

private lemma mem_dyadicBlockSet_of_mem_even_Ico {m k : ℕ}
    (hk : k ∈ Finset.Ico (2 ^ (2 * m)) (2 ^ (2 * m + 1))) : k ∈ dyadicBlockSet :=
  ⟨m, Finset.mem_Ico.mp hk⟩

private lemma notMem_dyadicBlockSet_of_mem_odd_Ico {m k : ℕ}
    (hk : k ∈ Finset.Ico (2 ^ (2 * m + 1)) (2 ^ (2 * m + 2))) : k ∉ dyadicBlockSet := by
  rw [Finset.mem_Ico] at hk
  rintro ⟨j, hj1, hj2⟩
  rcases le_or_gt j m with hjm | hmj
  · have := Nat.pow_le_pow_right (n := 2) (by omega) (show 2 * j + 1 ≤ 2 * m + 1 by omega); omega
  · have := Nat.pow_le_pow_right (n := 2) (by omega) (show 2 * m + 2 ≤ 2 * j by omega); omega

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma sum_Ico_one_two_pow {M : Type*} [AddCommMonoid M] (f : ℕ → M) (R : ℕ) :
    ∑ k ∈ Finset.Ico 1 (2 ^ R), f k =
      ∑ r ∈ Finset.range R, ∑ k ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), f k := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Ico_consecutive f Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ R))]

private noncomputable def dyadicHarmonicBlock (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ), (1 : ℝ) / (k : ℝ)

private lemma dyadicHarmonicBlock_zero : dyadicHarmonicBlock 0 = 1 := by simp [dyadicHarmonicBlock]

private lemma dyadicHarmonicBlock_nonneg (r : ℕ) : 0 ≤ dyadicHarmonicBlock r :=
  Finset.sum_nonneg fun k hk ↦ by
    have : 1 ≤ k := Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hk).1; positivity

private lemma dyadicHarmonicBlock_le_one (r : ℕ) : dyadicHarmonicBlock r ≤ 1 := by
  have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos r
  calc dyadicHarmonicBlock r
      ≤ ∑ _k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ), (1 : ℝ) / ((2 ^ r : ℕ) : ℝ) :=
        Finset.sum_le_sum fun k hk ↦
          one_div_le_one_div_of_le h2r_pos (Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1)
    _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.pow_succ,
          show 2 ^ r * 2 - 2 ^ r = 2 ^ r by omega, mul_one_div_cancel h2r_pos.ne']

private lemma dyadicHarmonicBlock_antitone_step (r : ℕ) :
    dyadicHarmonicBlock (r + 1) ≤ dyadicHarmonicBlock r := by
  dsimp only [dyadicHarmonicBlock]
  have h1 : Finset.Ico (2 ^ (r + 1) : ℕ) (2 ^ (r + 2) : ℕ) =
      Finset.Ico (2 * 2 ^ r) (2 * 2 ^ r + 2 * 2 ^ r) := by congr 1 <;> ring
  have h2 : Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ) = Finset.Ico (2 ^ r) (2 ^ r + 2 ^ r) := by
    congr 1; ring
  rw [h1, h2, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, sum_range_two_mul]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  set k : ℕ := 2 ^ r + t
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.two_pow_pos r) (Nat.le_add_right _ _))
  have heq1 : ((2 * 2 ^ r + 2 * t : ℕ) : ℝ) = 2 * (k : ℝ) := by dsimp [k]; push_cast; ring
  have heq2 : ((2 * 2 ^ r + (2 * t + 1) : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
    dsimp [k]; push_cast; ring
  have heq3 : ((2 ^ r + t : ℕ) : ℝ) = (k : ℝ) := rfl
  change (1 : ℝ) / ((2 * 2 ^ r + 2 * t : ℕ) : ℝ) +
      1 / ((2 * 2 ^ r + (2 * t + 1) : ℕ) : ℝ) ≤ 1 / ((2 ^ r + t : ℕ) : ℝ)
  rw [heq1, heq2, heq3]
  have hle : (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ 1 / (2 * (k : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have htwo : (1 : ℝ) / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) := by
    field_simp [hk_pos.ne']; ring
  linarith

private lemma harmonicSubsetSum_dyadic_two_pow_pred (M : ℕ) :
    harmonicSubsetSum dyadicBlockSet (2 ^ (2 * M) - 1) =
      ∑ m ∈ Finset.range M, dyadicHarmonicBlock (2 * m) ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * M) - 1), (1 : ℝ) / (k : ℝ)) =
      ∑ m ∈ Finset.range M, (dyadicHarmonicBlock (2 * m) + dyadicHarmonicBlock (2 * m + 1)) := by
  have hIcc : Finset.Icc (1 : ℕ) (2 ^ (2 * M) - 1) = Finset.Ico (1 : ℕ) (2 ^ (2 * M)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; have := @Nat.one_le_two_pow (2 * M); omega
  refine ⟨?_, by rw [hIcc, sum_Ico_one_two_pow, sum_range_two_mul]; rfl⟩
  rw [harmonicSubsetSum_def, hIcc, sum_Ico_one_two_pow, sum_range_two_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have heven : (∑ k ∈ Finset.Ico (2 ^ (2 * m) : ℕ) (2 ^ (2 * m + 1) : ℕ),
      dyadicBlockSet.indicator (fun k : ℕ ↦ (1 : ℝ) / k) k) = dyadicHarmonicBlock (2 * m) :=
    Finset.sum_congr rfl fun k hk ↦
      Set.indicator_of_mem (mem_dyadicBlockSet_of_mem_even_Ico hk) (fun j : ℕ ↦ (1 : ℝ) / j)
  have hodd : (∑ k ∈ Finset.Ico (2 ^ (2 * m + 1) : ℕ) (2 ^ (2 * m + 2) : ℕ),
      dyadicBlockSet.indicator (fun k : ℕ ↦ (1 : ℝ) / k) k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      Set.indicator_of_notMem (notMem_dyadicBlockSet_of_mem_odd_Ico hk) (fun j : ℕ ↦ (1 : ℝ) / j)
  rw [heven, hodd, add_zero]

private lemma even_dyadic_block_sum_sandwich (M : ℕ) :
    (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * M) - 1), (1 : ℝ) / (k : ℝ)) ≤
        2 * harmonicSubsetSum dyadicBlockSet (2 ^ (2 * M) - 1) ∧
      2 * harmonicSubsetSum dyadicBlockSet (2 ^ (2 * M) - 1) ≤
        (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * M) - 1), (1 : ℝ) / (k : ℝ)) + 1 := by
  obtain ⟨hE, hH⟩ := harmonicSubsetSum_dyadic_two_pow_pred M
  rw [hE, hH, Finset.sum_add_distrib]
  have hO_le_E : (∑ m ∈ Finset.range M, dyadicHarmonicBlock (2 * m + 1)) ≤
      ∑ m ∈ Finset.range M, dyadicHarmonicBlock (2 * m) :=
    Finset.sum_le_sum fun m _ ↦ dyadicHarmonicBlock_antitone_step (2 * m)
  have hE_le_O : (∑ m ∈ Finset.range M, dyadicHarmonicBlock (2 * m)) ≤
      (∑ m ∈ Finset.range M, dyadicHarmonicBlock (2 * m + 1)) + 1 := by
    rcases M with _ | K
    · simp
    · rw [Finset.sum_range_succ' (fun m ↦ dyadicHarmonicBlock (2 * m)) K]
      simp only [Nat.mul_zero, dyadicHarmonicBlock_zero]
      have h1 : (∑ m ∈ Finset.range K, dyadicHarmonicBlock (2 * (m + 1))) ≤
          ∑ m ∈ Finset.range K, dyadicHarmonicBlock (2 * m + 1) :=
        Finset.sum_le_sum fun m _ ↦ by
          simpa [Nat.mul_add] using dyadicHarmonicBlock_antitone_step (2 * m + 1)
      rw [Finset.sum_range_succ]; linarith [dyadicHarmonicBlock_nonneg (2 * K + 1)]
  exact ⟨by linarith, by linarith⟩

private lemma exists_even_two_pow_pred_bracket (n : ℕ) :
    ∃ M : ℕ, 2 ^ (2 * M) - 1 ≤ n ∧ n ≤ 2 ^ (2 * (M + 1)) - 1 := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨M, hlo, hhi⟩ := ih
    by_cases hle : n + 1 ≤ 2 ^ (2 * (M + 1)) - 1
    · exact ⟨M, by omega, hle⟩
    · refine ⟨M + 1, by omega, ?_⟩
      have := @Nat.one_le_two_pow (2 * (M + 1))
      have : 2 ^ (2 * (M + 1 + 1)) = 4 * 2 ^ (2 * (M + 1)) := by ring
      omega

/-- The alternating dyadic block set `dyadicBlockSet` has logarithmic density $1 / 2$. -/
theorem hasLogDensity_dyadicBlockSet : HasLogDensity dyadicBlockSet (1 / 2) := by
  rw [hasLogDensity_iff]
  have hmono_S : Monotone (harmonicSubsetSum dyadicBlockSet) := fun a b hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab) fun k hk _ ↦
      Set.indicator_nonneg (fun _ _ ↦ by have := (Finset.mem_Icc.mp hk).1; positivity) k
  have hmono_H : Monotone (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 : ℝ) / (k : ℝ)) :=
    fun a b hab ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
      fun k hk _ ↦ by have := (Finset.mem_Icc.mp hk).1; positivity
  have h_sandwich (n : ℕ) :
      (∑ k ∈ Finset.Icc (1 : ℕ) n, (1 : ℝ) / (k : ℝ)) - 2 ≤ 2 * harmonicSubsetSum dyadicBlockSet n ∧
        2 * harmonicSubsetSum dyadicBlockSet n ≤
          (∑ k ∈ Finset.Icc (1 : ℕ) n, (1 : ℝ) / (k : ℝ)) + 3 := by
    obtain ⟨M, hlo, hhi⟩ := exists_even_two_pow_pred_bracket n
    obtain ⟨hEa, hHa⟩ := harmonicSubsetSum_dyadic_two_pow_pred M
    obtain ⟨hEb, hHb⟩ := harmonicSubsetSum_dyadic_two_pow_pred (M + 1)
    have hEb_step : harmonicSubsetSum dyadicBlockSet (2 ^ (2 * (M + 1)) - 1) ≤
        harmonicSubsetSum dyadicBlockSet (2 ^ (2 * M) - 1) + 1 := by
      rw [hEa, hEb, Finset.sum_range_succ]; linarith [dyadicHarmonicBlock_le_one (2 * M)]
    have hHb_step : (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * (M + 1)) - 1), (1 : ℝ) / (k : ℝ)) ≤
        (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * M) - 1), (1 : ℝ) / (k : ℝ)) + 2 := by
      rw [hHa, hHb, Finset.sum_range_succ]
      linarith [dyadicHarmonicBlock_le_one (2 * M), dyadicHarmonicBlock_le_one (2 * M + 1)]
    obtain ⟨hs1, hs2⟩ := even_dyadic_block_sum_sandwich M
    exact ⟨by linarith [hmono_S hlo, hmono_H hhi], by linarith [hmono_S hhi, hmono_H hlo]⟩
  have h_inv_log : Tendsto (fun n : ℕ ↦ 1 / Real.log n) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_nat_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub h_inv_log :
      Tendsto (fun n : ℕ ↦ 1 / 2 - 1 / Real.log n) atTop (𝓝 (1 / 2)))
    (by simpa using tendsto_const_nhds.add (h_inv_log.const_mul 2) :
      Tendsto (fun n : ℕ ↦ 1 / 2 + 2 * (1 / Real.log n)) atTop (𝓝 (1 / 2))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    rw [le_div_iff₀ hlog_pos, sub_mul, div_mul_cancel₀ _ hlog_pos.ne']
    linarith [(log_le_sum_one_div_and_le_one_add_log (by omega : 1 ≤ n)).1, (h_sandwich n).1]
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    rw [div_le_iff₀ hlog_pos, add_mul, mul_one_div, div_mul_cancel₀ _ hlog_pos.ne']
    linarith [(log_le_sum_one_div_and_le_one_add_log (by omega : 1 ≤ n)).2, (h_sandwich n).2]

private lemma three_mul_sum_four_pow (M : ℕ) :
    3 * (∑ m ∈ Finset.range M, 2 ^ (2 * m)) + 1 = 2 ^ (2 * M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have : 2 ^ (2 * (M + 1)) = 4 * 2 ^ (2 * M) := by ring
    omega

private lemma sum_indicator_even_dyadic_Ico (m : ℕ) :
    (∑ k ∈ Finset.Ico (2 ^ (2 * m)) (2 ^ (2 * m + 1)), dyadicBlockSet.indicator (1 : ℕ → ℕ) k) =
      2 ^ (2 * m) := by
  have hc : ∀ k ∈ Finset.Ico (2 ^ (2 * m)) (2 ^ (2 * m + 1)),
      dyadicBlockSet.indicator (1 : ℕ → ℕ) k = 1 :=
    fun k hk ↦ Set.indicator_of_mem (mem_dyadicBlockSet_of_mem_even_Ico hk) (1 : ℕ → ℕ)
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico, Nat.pow_succ]
  omega

private lemma three_mul_natInitialCount_dyadic_two_pow_even (M : ℕ) :
    3 * ProbabilityTheory.natInitialCount dyadicBlockSet (2 ^ (2 * M)) + 1 = 2 ^ (2 * M) := by
  have h0 : 0 ∉ dyadicBlockSet := by rintro ⟨m, _, _⟩; have := @Nat.one_le_two_pow (2 * m); omega
  have h_eq : ProbabilityTheory.natInitialCount dyadicBlockSet (2 ^ (2 * M)) =
      ∑ m ∈ Finset.range M, 2 ^ (2 * m) := by
    rw [ProbabilityTheory.natInitialCount_def, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.two_pow_pos (2 * M))
        (fun k ↦ dyadicBlockSet.indicator (1 : ℕ → ℕ) k),
      Set.indicator_of_notMem h0, zero_add, sum_Ico_one_two_pow, sum_range_two_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hod : (∑ k ∈ Finset.Ico (2 ^ (2 * m + 1)) (2 ^ (2 * m + 2)),
        dyadicBlockSet.indicator (1 : ℕ → ℕ) k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        Set.indicator_of_notMem (notMem_dyadicBlockSet_of_mem_odd_Ico hk) (1 : ℕ → ℕ)
    rw [sum_indicator_even_dyadic_Ico m, hod, add_zero]
  rw [h_eq, three_mul_sum_four_pow]

private lemma three_mul_natInitialCount_dyadic_two_pow_odd (M : ℕ) :
    3 * ProbabilityTheory.natInitialCount dyadicBlockSet (2 ^ (2 * M + 1)) + 1 =
      2 * 2 ^ (2 * M + 1) := by
  have hsplit : ProbabilityTheory.natInitialCount dyadicBlockSet (2 ^ (2 * M + 1)) =
      ProbabilityTheory.natInitialCount dyadicBlockSet (2 ^ (2 * M)) +
        ∑ k ∈ Finset.Ico (2 ^ (2 * M)) (2 ^ (2 * M + 1)), dyadicBlockSet.indicator 1 k := by
    simp only [ProbabilityTheory.natInitialCount_def, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _)
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))).symm
  rw [hsplit, sum_indicator_even_dyadic_Ico M]
  have := three_mul_natInitialCount_dyadic_two_pow_even M
  have : 2 ^ (2 * M + 1) = 2 * 2 ^ (2 * M) := by ring
  omega

private lemma natInitialDensity_dyadic_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / 3 - 1 / (3 * (n : ℝ)) ≤ ProbabilityTheory.natInitialDensity dyadicBlockSet n ∧
      ProbabilityTheory.natInitialDensity dyadicBlockSet n ≤ 2 / 3 := by
  obtain ⟨M, hlo, hhi⟩ := exists_even_two_pow_pred_bracket (n - 1)
  have hpow_lo := @Nat.one_le_two_pow (2 * M)
  have hpow_hi := @Nat.one_le_two_pow (2 * (M + 1))
  have h_range : 2 ^ (2 * M) ≤ n ∧ n ≤ 2 ^ (2 * (M + 1)) := ⟨by omega, by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  suffices h_nat : n ≤ 3 * ProbabilityTheory.natInitialCount dyadicBlockSet n + 1 ∧
      3 * ProbabilityTheory.natInitialCount dyadicBlockSet n ≤ 2 * n by
    have h1 : (n : ℝ) ≤ 3 * (ProbabilityTheory.natInitialCount dyadicBlockSet n : ℝ) + 1 := by
      exact_mod_cast h_nat.1
    have h2 : 3 * (ProbabilityTheory.natInitialCount dyadicBlockSet n : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast h_nat.2
    rw [ProbabilityTheory.natInitialDensity_def]
    refine ⟨?_, (div_le_iff₀ hn_pos).mpr (by linarith)⟩
    rw [le_div_iff₀ hn_pos]
    have h_alg : (1 / 3 - 1 / (3 * (n : ℝ))) * (n : ℝ) = ((n : ℝ) - 1) / 3 := by
      field_simp [hn_pos.ne']
    rw [h_alg]; linarith
  rcases le_or_gt n (2 ^ (2 * M + 1)) with hmid | hmid
  · have hstep : ProbabilityTheory.natInitialCount dyadicBlockSet n =
        ProbabilityTheory.natInitialCount dyadicBlockSet (2 ^ (2 * M)) + (n - 2 ^ (2 * M)) := by
      simp only [ProbabilityTheory.natInitialCount_def, Finset.range_eq_Ico]
      rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le _) h_range.1]; congr 1
      have hc : ∀ k ∈ Finset.Ico (2 ^ (2 * M)) n,
          dyadicBlockSet.indicator (1 : ℕ → ℕ) k = 1 := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        exact Set.indicator_of_mem (mem_dyadicBlockSet_iff.mpr ⟨M, hk.1, hk.2.trans_le hmid⟩)
          (1 : ℕ → ℕ)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico]
    have := three_mul_natInitialCount_dyadic_two_pow_even M
    have : 2 ^ (2 * M + 1) = 2 * 2 ^ (2 * M) := by ring
    omega
  · have hstep : ProbabilityTheory.natInitialCount dyadicBlockSet n =
        ProbabilityTheory.natInitialCount dyadicBlockSet (2 ^ (2 * M + 1)) := by
      simp only [ProbabilityTheory.natInitialCount_def, Finset.range_eq_Ico]
      rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le _) hmid.le]
      have hc : (∑ k ∈ Finset.Ico (2 ^ (2 * M + 1)) n,
          dyadicBlockSet.indicator (1 : ℕ → ℕ) k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          exact Set.indicator_of_notMem (notMem_dyadicBlockSet_of_mem_odd_Ico
            (Finset.mem_Ico.mpr ⟨hk.1, hk.2.trans_le h_range.2⟩)) (1 : ℕ → ℕ)
      rw [hc, add_zero]
    have := three_mul_natInitialCount_dyadic_two_pow_odd M
    have : 2 ^ (2 * (M + 1)) = 2 * 2 ^ (2 * M + 1) := by ring
    omega

private lemma tendsto_natInitialDensity_dyadic_subseq {seq : ℕ → ℕ} (hseq : StrictMono seq)
    (hpos_seq : ∀ M, 0 < seq M) {a : ℕ}
    (hcount : ∀ M, 3 * ProbabilityTheory.natInitialCount dyadicBlockSet (seq M) + 1 = a * seq M) :
    Tendsto (fun M : ℕ ↦ ProbabilityTheory.natInitialDensity dyadicBlockSet (seq M))
      atTop (𝓝 ((a : ℝ) / 3)) := by
  have h_inv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (3 * (seq M : ℝ))) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop.comp hseq.tendsto_atTop).const_mul_atTop (by norm_num))
  refine (show Tendsto (fun M : ℕ ↦ (a : ℝ) / 3 - 1 / (3 * (seq M : ℝ))) atTop
    (𝓝 ((a : ℝ) / 3)) by simpa using tendsto_const_nhds.sub h_inv).congr fun M ↦ ?_
  have hs_pos : (0 : ℝ) < (seq M : ℝ) := Nat.cast_pos.mpr (hpos_seq M)
  have hr : 3 * (ProbabilityTheory.natInitialCount dyadicBlockSet (seq M) : ℝ) + 1 =
      (a : ℝ) * (seq M : ℝ) := by exact_mod_cast hcount M
  rw [ProbabilityTheory.natInitialDensity_def]; field_simp [hs_pos.ne']; linarith

/-- The lower asymptotic natural density of `dyadicBlockSet` equals $1 / 3$. -/
theorem lowerAsymptoticDensity_dyadicBlockSet :
    ProbabilityTheory.lowerAsymptoticDensity dyadicBlockSet = 1 / 3 := by
  refine le_antisymm ?_ ?_
  · have hseq : StrictMono (fun M : ℕ ↦ 2 ^ (2 * M)) := fun _ _ hab ↦
      Nat.pow_lt_pow_right (by omega) (by omega)
    have hlim := tendsto_natInitialDensity_dyadic_subseq hseq (fun M ↦ Nat.two_pow_pos (2 * M))
      (a := 1) fun M ↦ by simpa using three_mul_natInitialCount_dyadic_two_pow_even M
    norm_num at hlim
    rw [ProbabilityTheory.lowerAsymptoticDensity_def, ← hlim.liminf_eq]
    exact hseq.tendsto_atTop.liminf_le_liminf_comp hlim.isCoboundedUnder_ge
      (ProbabilityTheory.isBoundedUnder_ge_natInitialDensity dyadicBlockSet)
  · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (3 * (n : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have h_lb : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 3 - 1 / (3 * (n : ℝ))) atTop (𝓝 (1 / 3)) := by
      simpa using tendsto_const_nhds.sub h0
    rw [ProbabilityTheory.lowerAsymptoticDensity_def, ← h_lb.liminf_eq]
    refine Filter.liminf_le_liminf ?_ h_lb.isBoundedUnder_ge
      (ProbabilityTheory.isCoboundedUnder_ge_natInitialDensity dyadicBlockSet)
    filter_upwards [eventually_ge_atTop 1] with n hn using (natInitialDensity_dyadic_bounds hn).1

/-- The upper asymptotic natural density of `dyadicBlockSet` equals $2 / 3$. -/
theorem upperNaturalDensity_dyadicBlockSet :
    Dynamics.upperNaturalDensity dyadicBlockSet = 2 / 3 := by
  rw [ProbabilityTheory.upperNaturalDensity_eq_limsup_natInitialDensity]
  refine le_antisymm ?_ ?_
  · refine limsup_le_of_le
      (ProbabilityTheory.isCoboundedUnder_le_natInitialDensity dyadicBlockSet) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using (natInitialDensity_dyadic_bounds hn).2
  · have hseq : StrictMono (fun M : ℕ ↦ 2 ^ (2 * M + 1)) := fun _ _ hab ↦
      Nat.pow_lt_pow_right (by omega) (by omega)
    have hlim := tendsto_natInitialDensity_dyadic_subseq hseq
      (fun M ↦ Nat.two_pow_pos (2 * M + 1)) (a := 2) three_mul_natInitialCount_dyadic_two_pow_odd
    norm_num at hlim; rw [← hlim.limsup_eq]
    exact hseq.tendsto_atTop.limsup_comp_le_limsup hlim.isCoboundedUnder_le
      (ProbabilityTheory.isBoundedUnder_le_natInitialDensity dyadicBlockSet)

/-- Upper bound $\underline{d}(\mathrm{dyadicBlockSet}) \le 1 / 3$ on the lower asymptotic density
of `dyadicBlockSet`. -/
theorem lowerAsymptoticDensity_dyadicBlockSet_le :
    ProbabilityTheory.lowerAsymptoticDensity dyadicBlockSet ≤ 1 / 3 :=
  lowerAsymptoticDensity_dyadicBlockSet.le

/-- Lower bound $2 / 3 \le \overline{d}(\mathrm{dyadicBlockSet})$ on the upper asymptotic density
of `dyadicBlockSet`. -/
theorem two_thirds_le_upperNaturalDensity_dyadicBlockSet :
    2 / 3 ≤ Dynamics.upperNaturalDensity dyadicBlockSet :=
  upperNaturalDensity_dyadicBlockSet.ge

/-- `dyadicBlockSet` possesses no asymptotic natural density, strictly separating logarithmic
density from asymptotic natural density. -/
theorem not_exists_hasAsymptoticDensity_dyadicBlockSet :
    ¬ ∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity dyadicBlockSet d := by
  rw [ProbabilityTheory.exists_hasAsymptoticDensity_iff_lower_eq_upper]
  linarith [lowerAsymptoticDensity_dyadicBlockSet_le,
    two_thirds_le_upperNaturalDensity_dyadicBlockSet]

end PaperLib.NumberTheory
