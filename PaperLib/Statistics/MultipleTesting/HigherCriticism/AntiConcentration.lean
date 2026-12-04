/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.MultipleTesting.HigherCriticism.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.Distributions.UniformSpacings.OrderRescaling
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Anti-Concentration and Null Upper Tail of the Higher Criticism Statistic

Under the global null $U_1, \dots, U_n \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}(0, 1)$,
this module proves finite-sample and asymptotic small-ball anti-concentration inequalities for the
Donoho--Jin Higher Criticism (HC) statistic $\mathrm{HC}_n^*(\gamma_0)$, together with its
logarithmic null upper tail bound.

For a single index block $[a, b) \subseteq \{0, \dots, m - 1\}$ with $m < n$ and
$4(m + 1) \le 3n$, the log-radial sensitivity bound `PaperLib.Statistics.hcScore_exp_mul_sub_ge`
provides a uniform radial slope lower bound $\sqrt{(a + 1)(1 - b / n)}$ on the block maximum as a
functional of the lower order statistics `PaperLib.ProbabilityTheory.lowerOrderStats`. Combining
this with the Beta-independent rescaling inequality
`PaperLib.ProbabilityTheory.measureReal_Ioc_lowerOrderStats_le` yields a single-block
anti-concentration bound of order $\sqrt{(b + 1) / (a + 1)} \, \varepsilon$.
Partitioning $\{0, \dots, \lfloor \gamma_0 n \rfloor - 1\}$ into $L$ geometric blocks yields
uniform small-ball anti-concentration $O(L n^{1 / (2L)} \varepsilon)$ across all thresholds,
and hence uniform vanishing on every polynomial scale $C n^{-\gamma}$ ($\gamma > 0$).

In addition, using the exact binomial representation of uniform order-statistic tail probabilities
together with Bennett and rational Bernstein multiplicative Chernoff bounds gives
$\mathbb{P}_0(\mathrm{HC}_n^*(\gamma_0) > A \sqrt{\log n}) \to 0$ for every $\gamma_0 \le 1 / 2$
and every $A > 2$.

## Main declarations

- `PaperLib.Statistics.measureReal_Ioc_hcBlockMax_le`,
  `PaperLib.Statistics.measureReal_Ioc_hcBlockMax_le_of_two_mul_le`: single-block small-ball
  anti-concentration inequalities for `hcBlockMax` under i.i.d. `uniformMeasure 0 1`.
- `PaperLib.Statistics.measureReal_Ioc_hcStat_le`,
  `PaperLib.Statistics.measureReal_abs_hcStat_sub_le`,
  `PaperLib.Statistics.measureReal_Ioc_hcStat_le_of_iid_uniformMeasure`,
  `PaperLib.Statistics.measureReal_abs_hcStat_sub_le_of_iid_uniformMeasure`: multi-scale
  geometric-block finite-sample anti-concentration bounds for `hcStat` on half-open and symmetric
  closed bands.
- `PaperLib.Statistics.tendsto_iSup_measureReal_Ioc_hcStat_poly`,
  `PaperLib.Statistics.tendsto_measureReal_Ioc_hcStat_poly`,
  `PaperLib.Statistics.forall_eventually_measureReal_Ioc_hcStat_le`,
  `PaperLib.Statistics.tendsto_iSup_measureReal_abs_hcStat_sub_poly`: polynomial-scale uniform
  anti-concentration corollaries for `hcStat`.
- `PaperLib.Statistics.tendsto_measureReal_hcStat_gt_sqrt_log`,
  `PaperLib.Statistics.tendsto_measureReal_hcStat_gt_sqrt_log_of_iid_uniformMeasure`: null upper
  tail bound `P₀(hcStat γ₀ > A √(log n)) → 0` for `γ₀ ≤ 1 / 2` and `2 < A`.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped Topology

namespace PaperLib.Statistics

/-! ### Single-block anti-concentration for Higher Criticism block maxima -/

section SingleBlock

private def hcBlockMaxPrefix (m n a b : ℕ) (w : Fin m → ℝ) : ℝ :=
  let S : Finset (Fin m) := Finset.univ.filter fun k ↦ a ≤ k.1 ∧ k.1 < b
  if hS : S.Nonempty then S.sup' hS (fun k ↦ hcScore n (((k : ℕ) + 1 : ℝ) / n) (w k)) else 0

private lemma measurable_hcBlockMaxPrefix (m n a b : ℕ) :
    Measurable (hcBlockMaxPrefix m n a b) := by
  let S : Finset (Fin m) := Finset.univ.filter fun k ↦ a ≤ k.1 ∧ k.1 < b
  by_cases hS : S.Nonempty
  · rw [show hcBlockMaxPrefix m n a b =
        S.sup' hS (fun k (w : Fin m → ℝ) ↦ hcScore n (((k : ℕ) + 1 : ℝ) / n) (w k)) from
      funext fun w ↦ by simp only [hcBlockMaxPrefix, S, hS, ↓reduceDIte, Finset.sup'_apply]]
    exact Finset.measurable_sup' hS fun k _ ↦ (measurable_hcScore n _).comp (measurable_pi_apply k)
  · rw [show hcBlockMaxPrefix m n a b = fun _ ↦ 0 from
      funext fun w ↦ by simp only [hcBlockMaxPrefix, S, hS, ↓reduceDIte]]
    exact measurable_const

private lemma hcBlockMaxPrefix_lowerOrderStats {m n a b : ℕ} (hab : a < b) (hbm : b ≤ m)
    (hmn : m < n) (x : Fin n → ℝ) :
    hcBlockMaxPrefix m n a b (lowerOrderStats m n hmn.le x) = hcBlockMax n a b x := by
  let Sm : Finset (Fin m) := Finset.univ.filter fun k ↦ a ≤ k.1 ∧ k.1 < b
  let Sn : Finset (Fin n) := Finset.univ.filter fun k ↦ a ≤ k.1 ∧ k.1 < b
  have hSm : Sm.Nonempty := ⟨⟨a, hab.trans_le hbm⟩, by simp [Sm, hab]⟩
  have hSn : Sn.Nonempty := ⟨⟨a, (hab.trans_le hbm).trans hmn⟩, by simp [Sn, hab]⟩
  rw [hcBlockMaxPrefix, dite_eq_left hSm, hcBlockMax_def, dite_eq_left hSn]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simpa only [lowerOrderStats_apply, hcIndexScore_def] using
      Finset.le_sup' (fun j : Fin n ↦ hcIndexScore n j x)
        (show (⟨k.1, k.2.trans hmn⟩ : Fin n) ∈ Sn by simp [Sn, hk])
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simpa only [lowerOrderStats_apply, hcIndexScore_def] using
      Finset.le_sup' (fun j : Fin m ↦ hcScore n (((j : ℕ) + 1 : ℝ) / n)
        (lowerOrderStats m n hmn.le x j))
        (show (⟨k.1, hk.2.trans_le hbm⟩ : Fin m) ∈ Sm by simp [Sm, hk])

private lemma hcBlockMaxPrefix_exp_mul_sub_ge {m n a b : ℕ} (hab : a < b) (hbm : b ≤ m)
    (hmn : m < n) {w : Fin m → ℝ} (hw : ∀ i, w i ∈ Ioo (0 : ℝ) 1) {z₁ z₂ : ℝ}
    (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ 0) :
    Real.sqrt (((a : ℝ) + 1) * (1 - (b : ℝ) / n)) * (z₂ - z₁) ≤
      hcBlockMaxPrefix m n a b (fun i ↦ Real.exp z₁ * w i) -
        hcBlockMaxPrefix m n a b (fun i ↦ Real.exp z₂ * w i) := by
  let S : Finset (Fin m) := Finset.univ.filter fun k ↦ a ≤ k.1 ∧ k.1 < b
  have hS : S.Nonempty := ⟨⟨a, hab.trans_le hbm⟩, by simp [S, hab]⟩
  rw [hcBlockMaxPrefix, dite_eq_left hS, hcBlockMaxPrefix, dite_eq_left hS]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  suffices hle_sub :
      S.sup' hS (fun k ↦ hcScore n (((k : ℕ) + 1 : ℝ) / n) (Real.exp z₂ * w k)) ≤
        S.sup' hS (fun k ↦ hcScore n (((k : ℕ) + 1 : ℝ) / n) (Real.exp z₁ * w k)) -
          Real.sqrt (((a : ℝ) + 1) * (1 - (b : ℝ) / n)) * (z₂ - z₁) by linarith
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hk_ab : a ≤ k.1 ∧ k.1 < b := (Finset.mem_filter.mp hk).2
  set c : ℝ := ((k : ℕ) + 1 : ℝ) / n
  have hc_mem : c ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (k.2.trans hmn))⟩
  have hscore := hcScore_exp_mul_sub_ge n hc_mem (hw k) hz₁₂ hz₂
  have ha_le : ((a : ℝ) + 1) / n ≤ c :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hk_ab.1 1) hn_pos.le
  have hb_le : c ≤ (b : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk_ab.2) hn_pos.le
  have h1b_pos : 0 < 1 - (b : ℝ) / n :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast hbm.trans_lt hmn))
  have hrad : ((a : ℝ) + 1) * (1 - (b : ℝ) / n) ≤ (n : ℝ) * c * (1 - c) := by
    have hmul : (((a : ℝ) + 1) / n) * (1 - (b : ℝ) / n) ≤ c * (1 - c) :=
      mul_le_mul ha_le (sub_le_sub_left hb_le 1) h1b_pos.le (by positivity)
    have hscaled := mul_le_mul_of_nonneg_left hmul hn_pos.le
    have hcancel : (n : ℝ) * ((((a : ℝ) + 1) / n) * (1 - (b : ℝ) / n)) =
        ((a : ℝ) + 1) * (1 - (b : ℝ) / n) := by field_simp [hn_pos.ne']
    linarith
  have hL_le := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrad) (sub_nonneg.mpr hz₁₂)
  have hsup := Finset.le_sup' (f := fun j : Fin m ↦
    hcScore n (((j : ℕ) + 1 : ℝ) / n) (Real.exp z₁ * w j)) hk
  linarith

/-- **Single-block anti-concentration for `hcBlockMax` under i.i.d. `uniformMeasure 0 1`.**
For any index block `[a, b)` contained in the first `m` order statistics with `m < n` and
`4 * (m + 1) ≤ 3 * n`, the probability that `hcBlockMax n a b x` falls in `(h - ε, h]` is at most
`√((m + 1) / ((a + 1) * (1 - b / n))) * ε`. -/
theorem measureReal_Ioc_hcBlockMax_le {m n a b : ℕ} (hab : a < b) (hbm : b ≤ m) (hmn : m < n)
    (hm4 : 4 * (m + 1) ≤ 3 * n) (h : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | hcBlockMax n a b x ∈ Ioc (h - ε) h} ≤
      Real.sqrt (((m : ℝ) + 1) / (((a : ℝ) + 1) * (1 - (b : ℝ) / n))) * ε := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1b_pos : 0 < 1 - (b : ℝ) / n :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast hbm.trans_lt hmn))
  have hL_pos : 0 < Real.sqrt (((a : ℝ) + 1) * (1 - (b : ℝ) / n)) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) h1b_pos)
  have hbound := measureReal_Ioc_lowerOrderStats_le hmn (Real.sqrt_nonneg _)
    (fun v _ ↦ mul_betaPDFReal_le_sqrt m n hmn hm4 v)
    (measurable_hcBlockMaxPrefix m n a b) hL_pos
    (fun w _ hw z₁ z₂ hz₁₂ hz₂ ↦ hcBlockMaxPrefix_exp_mul_sub_ge hab hbm hmn hw hz₁₂ hz₂.le) h hε
  have hset : {x : Fin n → ℝ | hcBlockMax n a b x ∈ Ioc (h - ε) h} =
      {x : Fin n → ℝ |
        hcBlockMaxPrefix m n a b (lowerOrderStats m n hmn.le x) ∈ Ioc (h - ε) h} := by
    ext x; simp only [Set.mem_ofPred_eq, hcBlockMaxPrefix_lowerOrderStats hab hbm hmn x]
  rw [hset, Real.sqrt_div (by positivity)]
  exact hbound

/-- **Half-sample single-block anti-concentration for `hcBlockMax`.**
Specializing `measureReal_Ioc_hcBlockMax_le` to `m = b` when `2 * b ≤ n` and `4 * (b + 1) ≤ 3 * n`
yields the explicit factor `√(2 * (b + 1) / (a + 1)) * ε`. -/
theorem measureReal_Ioc_hcBlockMax_le_of_two_mul_le {n a b : ℕ} (hab : a < b)
    (hbn : 2 * b ≤ n) (hb4 : 4 * (b + 1) ≤ 3 * n) (h : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | hcBlockMax n a b x ∈ Ioc (h - ε) h} ≤
      Real.sqrt (2 * (((b : ℝ) + 1) / ((a : ℝ) + 1))) * ε := by
  have hlt : b < n := by omega
  refine (measureReal_Ioc_hcBlockMax_le hab le_rfl hlt hb4 h hε).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hε)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le b).trans_lt hlt
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (b : ℝ) / n := by
    have hdiv : (b : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (show b * 2 ≤ 1 * n by omega)
    linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hden := mul_le_mul_of_nonneg_left hhalf ha_pos.le
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
    (by field_simp [ha_pos.ne'])

end SingleBlock

/-! ### Multi-scale geometric-block anti-concentration for `hcStat` -/

section MultiScale

private def geomCut (K L l : ℕ) : ℕ :=
  if l = 0 then 0 else Nat.floor ((K : ℝ) ^ ((l : ℝ) / L))

private lemma geomCut_zero (K L : ℕ) : geomCut K L 0 = 0 := by simp [geomCut]

private lemma geomCut_self {K L : ℕ} (hL : 1 ≤ L) : geomCut K L L = K := by
  have hL0 : L ≠ 0 := by omega
  simp [geomCut, hL0]

private lemma geomCut_mono {K L : ℕ} (hK : 1 ≤ K) : Monotone (geomCut K L) := by
  intro i j hij
  by_cases hi : i = 0
  · simp [geomCut, hi]
  · have hj : j ≠ 0 := by omega
    simp only [geomCut, hi, hj, ↓reduceIte]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg L)))

private lemma geomCut_le {K L l : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hl : l ≤ L) :
    geomCut K L l ≤ K := by
  simpa only [geomCut_self hL] using geomCut_mono (L := L) hK hl

private lemma geomCut_ratio_le {K L l : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    (((geomCut K L (l + 1) : ℝ) + 1) / ((geomCut K L l : ℝ) + 1)) ≤
      2 * (K : ℝ) ^ (1 / (L : ℝ)) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hK_one : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  set R : ℝ := (K : ℝ) ^ (1 / (L : ℝ))
  have hR_one : 1 ≤ R := Real.one_le_rpow hK_one (by positivity)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (geomCut K L l : ℝ) + 1)]
  by_cases hl : l = 0
  · subst hl
    simp only [geomCut, ↓reduceIte, Nat.cast_zero, zero_add, mul_one, one_ne_zero, Nat.cast_one]
    linarith [Nat.floor_le (a := R) (by positivity)]
  · simp only [geomCut, hl, Nat.succ_ne_zero l, ↓reduceIte]
    set y : ℝ := (K : ℝ) ^ ((l : ℝ) / L)
    have hy_lt : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
    have hpow : (K : ℝ) ^ (((l + 1 : ℕ) : ℝ) / L) = y * R := by
      rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add hK_pos]
    have hfl : (Nat.floor (y * R) : ℝ) ≤ y * R :=
      Nat.floor_le (mul_nonneg (Real.rpow_nonneg hK_pos.le _) (by positivity))
    rw [hpow]
    have hcl_one : (1 : ℝ) ≤ (Nat.floor y : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.floor y)]
    nlinarith

private lemma hcStat_Ioc_subset_biUnion_hcBlockMax {n L : ℕ} {γ₀ h ε : ℝ}
    (hcut : 1 ≤ hcCutoff γ₀ n) (hL : 1 ≤ L) :
    {x : Fin n → ℝ | hcStat γ₀ x ∈ Ioc (h - ε) h} ⊆
      ⋃ l ∈ (Finset.range L).filter (fun l ↦ geomCut (hcCutoff γ₀ n) L l <
          geomCut (hcCutoff γ₀ n) L (l + 1)),
        {x | hcBlockMax n (geomCut (hcCutoff γ₀ n) L l)
          (geomCut (hcCutoff γ₀ n) L (l + 1)) x ∈ Ioc (h - ε) h} := by
  set K := hcCutoff γ₀ n
  intro x hx
  have hKn : K ≤ n := hcCutoff_le γ₀ n
  have hK_pos : 0 < K := Nat.pos_of_ne_zero (by omega)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (by omega)
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ 0 ≤ k.1 ∧ k.1 < K
  have hS : S.Nonempty := ⟨⟨0, hK_pos.trans_le hKn⟩, by simp [S, hK_pos]⟩
  have hstat_eq : hcStat γ₀ x = S.sup' hS (fun k ↦ hcIndexScore n k x) := by
    rw [hcStat_def, hcBlockMax_def, dite_eq_left hS]
  obtain ⟨k₀, hk₀S, hk₀_eq⟩ := Finset.exists_mem_eq_sup' hS (fun k ↦ hcIndexScore n k x)
  have hk₀_lt : k₀.1 < K := (Finset.mem_filter.mp hk₀S).2.2
  let T : Finset ℕ := (Finset.range L).filter fun j ↦ geomCut K L j ≤ k₀.1
  have h0T : 0 ∈ T := by simp [T, hL_pos, geomCut_zero]
  let l : ℕ := T.max' ⟨0, h0T⟩
  have hlT : l ∈ T := Finset.max'_mem T ⟨0, h0T⟩
  have hl_lt : l < L := Finset.mem_range.mp (Finset.mem_filter.mp hlT).1
  have hl_le : geomCut K L l ≤ k₀.1 := (Finset.mem_filter.mp hlT).2
  have hk₀_lt_next : k₀.1 < geomCut K L (l + 1) := by
    by_cases hsucc : l + 1 = L
    · rwa [hsucc, geomCut_self hL]
    · by_contra hge
      have hmax := Finset.le_max' T (l + 1) (by simp [T, show l + 1 < L by omega, not_lt.mp hge])
      omega
  have hstrict : geomCut K L l < geomCut K L (l + 1) := hl_le.trans_lt hk₀_lt_next
  refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl_lt, hstrict⟩) ⟨?_, ?_⟩
  · calc
      h - ε < hcStat γ₀ x := hx.1
      _ = hcIndexScore n k₀ x := by rw [hstat_eq, hk₀_eq]
      _ ≤ hcBlockMax n (geomCut K L l) (geomCut K L (l + 1)) x :=
        hcIndexScore_le_hcBlockMax hl_le hk₀_lt_next x
  · have hnext_le : geomCut K L (l + 1) ≤ K := geomCut_le hcut hL (Nat.succ_le_of_lt hl_lt)
    rw [hcBlockMax_le_iff (lt_min (hstrict.trans_le (hnext_le.trans hKn)) hstrict)]
    exact fun k _ hkb ↦ (hcIndexScore_le_hcStat (hkb.trans_le hnext_le) x).trans hx.2

/-- **Multi-scale geometric-block anti-concentration for `hcStat` under i.i.d. uniform law.**
For any `γ₀ ≤ 1 / 2`, `4 ≤ n` with `1 ≤ hcCutoff γ₀ n`, any number of geometric scales `1 ≤ L`,
threshold `h`, and width `0 ≤ ε`,
`P₀(hcStat γ₀ ∈ (h - ε, h]) ≤ 2 * L * n ^ (1 / (2 * L)) * ε`. -/
theorem measureReal_Ioc_hcStat_le {n L : ℕ} {γ₀ : ℝ} (hγ₀ : γ₀ ≤ 1 / 2) (hn : 4 ≤ n)
    (hcut : 1 ≤ hcCutoff γ₀ n) (hL : 1 ≤ L) (h : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | hcStat γ₀ x ∈ Ioc (h - ε) h} ≤
      2 * (L : ℝ) * (n : ℝ) ^ (1 / (2 * (L : ℝ))) * ε := by
  let μn := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  set K := hcCutoff γ₀ n
  have hγ_pos : 0 < γ₀ := by
    by_contra hle
    have h0 : Nat.floor (γ₀ * n) = 0 := Nat.floor_eq_zero.mpr (by
      linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (Nat.cast_nonneg n)])
    have hK0 : K = 0 := by
      rw [show K = hcCutoff γ₀ n from rfl, hcCutoff_def, h0, min_eq_right (Nat.zero_le n)]
    omega
  have h2K : 2 * K ≤ n := by
    have hK_le : (K : ℝ) ≤ γ₀ * n :=
      (Nat.cast_le.mpr (hcCutoff_le_floor γ₀ n)).trans (Nat.floor_le (by positivity))
    exact_mod_cast (show (2 : ℝ) * K ≤ n by nlinarith)
  let F : Finset ℕ := (Finset.range L).filter fun l ↦ geomCut K L l < geomCut K L (l + 1)
  have hblock : ∀ l ∈ F,
      μn.real {x | hcBlockMax n (geomCut K L l) (geomCut K L (l + 1)) x ∈ Ioc (h - ε) h} ≤
        2 * (K : ℝ) ^ (1 / (2 * (L : ℝ))) * ε := by
    intro l hl
    have hl_lt : l < L := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    have hstrict : geomCut K L l < geomCut K L (l + 1) := (Finset.mem_filter.mp hl).2
    have hnext_le : geomCut K L (l + 1) ≤ K := geomCut_le hcut hL (Nat.succ_le_of_lt hl_lt)
    refine (measureReal_Ioc_hcBlockMax_le_of_two_mul_le hstrict (by omega) (by omega) h hε).trans
      (mul_le_mul_of_nonneg_right ?_ hε)
    have hrat := geomCut_ratio_le (l := l) hcut hL
    have hsqrt_eq : Real.sqrt (4 * (K : ℝ) ^ (1 / (L : ℝ))) =
        2 * (K : ℝ) ^ (1 / (2 * (L : ℝ))) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (Nat.cast_nonneg K)]
      congr 2; ring
    exact (Real.sqrt_le_sqrt (by linarith)).trans_eq hsqrt_eq
  have hsum : μn.real {x | hcStat γ₀ x ∈ Ioc (h - ε) h} ≤
      2 * (L : ℝ) * (K : ℝ) ^ (1 / (2 * (L : ℝ))) * ε := by
    calc
      μn.real {x | hcStat γ₀ x ∈ Ioc (h - ε) h}
          ≤ μn.real (⋃ l ∈ F, {x | hcBlockMax n (geomCut K L l)
              (geomCut K L (l + 1)) x ∈ Ioc (h - ε) h}) :=
        measureReal_mono (hcStat_Ioc_subset_biUnion_hcBlockMax hcut hL) (measure_ne_top μn _)
      _ ≤ ∑ l ∈ F, μn.real {x | hcBlockMax n (geomCut K L l)
            (geomCut K L (l + 1)) x ∈ Ioc (h - ε) h} := measureReal_biUnion_finset_le F _
      _ ≤ ∑ _l ∈ F, (2 * (K : ℝ) ^ (1 / (2 * (L : ℝ))) * ε) := Finset.sum_le_sum hblock
      _ = (F.card : ℝ) * (2 * (K : ℝ) ^ (1 / (2 * (L : ℝ))) * ε) := by simp [nsmul_eq_mul]
      _ ≤ (L : ℝ) * (2 * (K : ℝ) ^ (1 / (2 * (L : ℝ))) * ε) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range L)
      _ = 2 * (L : ℝ) * (K : ℝ) ^ (1 / (2 * (L : ℝ))) * ε := by ring
  refine hsum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hε)
  exact Real.rpow_le_rpow (Nat.cast_nonneg K) (Nat.cast_le.mpr (hcCutoff_le γ₀ n)) (by positivity)

/-- **Symmetric closed-band anti-concentration for `hcStat` under i.i.d. `uniformMeasure 0 1`.**
For any `γ₀ ≤ 1 / 2`, `4 ≤ n` with `1 ≤ hcCutoff γ₀ n`, `1 ≤ L`, center `t`, and radius `0 ≤ δ`,
`P₀(|hcStat γ₀ - t| ≤ δ) ≤ 4 * L * n ^ (1 / (2 * L)) * δ`. -/
theorem measureReal_abs_hcStat_sub_le {n L : ℕ} {γ₀ : ℝ} (hγ₀ : γ₀ ≤ 1 / 2) (hn : 4 ≤ n)
    (hcut : 1 ≤ hcCutoff γ₀ n) (hL : 1 ≤ L) (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | |hcStat γ₀ x - t| ≤ δ} ≤
      4 * (L : ℝ) * (n : ℝ) ^ (1 / (2 * (L : ℝ))) * δ := by
  set C : ℝ := 2 * (L : ℝ) * (n : ℝ) ^ (1 / (2 * (L : ℝ)))
  have hC_pos : 0 < C := by
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact mul_pos (mul_pos two_pos hL_pos) (Real.rpow_pos_of_pos hn_pos _)
  rw [show 4 * (L : ℝ) * (n : ℝ) ^ (1 / (2 * (L : ℝ))) * δ = C * (2 * δ) by simp only [C]; ring]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hsub : {x : Fin n → ℝ | |hcStat γ₀ x - t| ≤ δ} ⊆
      {x : Fin n → ℝ | hcStat γ₀ x ∈ Ioc ((t + δ) - (2 * δ + η / C)) (t + δ)} := fun x hx ↦ by
    have hbounds := abs_sub_le_iff.mp (show |hcStat γ₀ x - t| ≤ δ from hx)
    have hηC : 0 < η / C := div_pos hη hC_pos
    exact ⟨by linarith, by linarith⟩
  calc
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | |hcStat γ₀ x - t| ≤ δ}
        ≤ (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
            {x | hcStat γ₀ x ∈ Ioc ((t + δ) - (2 * δ + η / C)) (t + δ)} := measureReal_mono hsub
    _ ≤ C * (2 * δ + η / C) := measureReal_Ioc_hcStat_le hγ₀ hn hcut hL (t + δ) (by positivity)
    _ = C * (2 * δ) + η := by field_simp [hC_pos.ne']

/-- Random-variable form of `measureReal_Ioc_hcStat_le` for any independent `Fin n`-indexed family
of `uniformMeasure 0 1` random variables. -/
theorem measureReal_Ioc_hcStat_le_of_iid_uniformMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n L : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {γ₀ : ℝ} (hγ₀ : γ₀ ≤ 1 / 2) (hn : 4 ≤ n) (hcut : 1 ≤ hcCutoff γ₀ n)
    (hL : 1 ≤ L) (h : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | hcStat γ₀ (fun i ↦ X i ω) ∈ Ioc (h - ε) h} ≤
      2 * (L : ℝ) * (n : ℝ) ^ (1 / (2 * (L : ℝ))) * ε := by
  rw [(hindep.hasLaw_pi hX).measureReal_eq
    (p := fun x : Fin n → ℝ ↦ hcStat γ₀ x ∈ Ioc (h - ε) h)
    ((measurable_hcStat n γ₀) measurableSet_Ioc)]
  exact measureReal_Ioc_hcStat_le hγ₀ hn hcut hL h hε

/-- Random-variable form of `measureReal_abs_hcStat_sub_le` for any independent `Fin n`-indexed
family of `uniformMeasure 0 1` random variables. -/
theorem measureReal_abs_hcStat_sub_le_of_iid_uniformMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n L : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {γ₀ : ℝ} (hγ₀ : γ₀ ≤ 1 / 2) (hn : 4 ≤ n) (hcut : 1 ≤ hcCutoff γ₀ n)
    (hL : 1 ≤ L) (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | |hcStat γ₀ (fun i ↦ X i ω) - t| ≤ δ} ≤
      4 * (L : ℝ) * (n : ℝ) ^ (1 / (2 * (L : ℝ))) * δ := by
  have hm : MeasurableSet {x : Fin n → ℝ | |hcStat γ₀ x - t| ≤ δ} :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp
      (measurable_hcStat n γ₀)) measurableSet_Iic
  rw [(hindep.hasLaw_pi hX).measureReal_eq (p := fun x : Fin n → ℝ ↦ |hcStat γ₀ x - t| ≤ δ) hm]
  exact measureReal_abs_hcStat_sub_le hγ₀ hn hcut hL t hδ

private lemma eventually_one_le_hcCutoff {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ 1 ≤ hcCutoff γ₀ n := by
  have hlim : Tendsto (fun n : ℕ ↦ γ₀ * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hγ₀ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, hlim.eventually (eventually_ge_atTop (1 : ℝ))] with n hn h1
  exact ⟨hn, hcCutoff_pos (by omega) h1⟩

private lemma tendsto_const_mul_nat_rpow_neg {c y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (-y)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ c * ((fun x : ℝ ↦ x ^ (-y)) ∘ Nat.cast) n) atTop (𝓝 (c * 0)) :=
    ((tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop).const_mul c
  simpa only [Function.comp_apply, mul_zero] using h

private lemma tendsto_iSup_poly_of_scale_bound {γ₀ γ C c₀ : ℝ} (hγ₀ : 0 < γ₀) (hγ : 0 < γ)
    {E : ∀ n : ℕ, ℝ → Set (Fin n → ℝ)}
    (hbound : ∀ (n L : ℕ) (_ : 4 ≤ n) (_ : 1 ≤ hcCutoff γ₀ n) (_ : 1 ≤ L) (t : ℝ),
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real (E n t) ≤
        c₀ * (L : ℝ) * (n : ℝ) ^ (1 / (2 * (L : ℝ))) * (C * (n : ℝ) ^ (-γ))) :
    Tendsto (fun n : ℕ ↦ ⨆ t : ℝ,
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real (E n t))
      atTop (𝓝 0) := by
  let L : ℕ := Nat.floor (1 / (2 * γ)) + 1
  have hL : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have hL_gt : 1 / (2 * γ) < (L : ℝ) := by
    simpa only [L, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / (2 * γ))
  have hexp_pos : 0 < γ - 1 / (2 * (L : ℝ)) := by
    have hmul : 1 < (L : ℝ) * (2 * γ) := (div_lt_iff₀ (by positivity)).mp hL_gt
    have hdiv : 1 / (2 * (L : ℝ)) < γ := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_
    (tendsto_const_mul_nat_rpow_neg (c := c₀ * (L : ℝ) * C) hexp_pos)
  · have hbdd : BddAbove (range fun t : ℝ ↦
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real (E n t)) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact measureReal_le_one⟩
    exact measureReal_nonneg.trans (le_ciSup hbdd (0 : ℝ))
  · filter_upwards [eventually_one_le_hcCutoff hγ₀] with n ⟨hn, hcut⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine ciSup_le fun t ↦ (hbound n L hn hcut hL t).trans_eq ?_
    calc
      c₀ * (L : ℝ) * (n : ℝ) ^ (1 / (2 * (L : ℝ))) * (C * (n : ℝ) ^ (-γ))
          = c₀ * (L : ℝ) * C * ((n : ℝ) ^ (1 / (2 * (L : ℝ))) * (n : ℝ) ^ (-γ)) := by ring
      _ = c₀ * (L : ℝ) * C * (n : ℝ) ^ (1 / (2 * (L : ℝ)) + (-γ)) := by rw [← Real.rpow_add hn_pos]
      _ = c₀ * (L : ℝ) * C * (n : ℝ) ^ (-(γ - 1 / (2 * (L : ℝ)))) := by congr 2; ring

/-- **Polynomial-scale uniform anti-concentration (`iSup` over half-open intervals).**
For any `γ₀ ∈ (0, 1 / 2]`, `γ > 0`, and `C ≥ 0`, the supremum over all thresholds `h` of
`P₀(hcStat γ₀ ∈ (h - C n ^ (-γ), h])` converges to `0` as `n → ∞`. -/
theorem tendsto_iSup_measureReal_Ioc_hcStat_poly {γ₀ γ C : ℝ} (hγ₀ : 0 < γ₀)
    (hγ₁ : γ₀ ≤ 1 / 2) (hγ : 0 < γ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ ↦ ⨆ h : ℝ,
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | hcStat γ₀ x ∈ Ioc (h - C * (n : ℝ) ^ (-γ)) h}) atTop (𝓝 0) :=
  tendsto_iSup_poly_of_scale_bound hγ₀ hγ (c₀ := 2) fun n _ hn hcut hL h ↦
    measureReal_Ioc_hcStat_le hγ₁ hn hcut hL h
      (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-- **Polynomial-scale anti-concentration along any threshold sequence `h : ℕ → ℝ`.** -/
theorem tendsto_measureReal_Ioc_hcStat_poly {γ₀ γ C : ℝ} (hγ₀ : 0 < γ₀)
    (hγ₁ : γ₀ ≤ 1 / 2) (hγ : 0 < γ) (hC : 0 ≤ C) (h : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | hcStat γ₀ x ∈ Ioc (h n - C * (n : ℝ) ^ (-γ)) (h n)}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (tendsto_iSup_measureReal_Ioc_hcStat_poly hγ₀ hγ₁ hγ hC)
  have hbdd : BddAbove (range fun t : ℝ ↦
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | hcStat γ₀ x ∈ Ioc (t - C * (n : ℝ) ^ (-γ)) t}) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact measureReal_le_one⟩
  exact le_ciSup hbdd (h n)

/-- **Uniform eventual polynomial-scale anti-concentration bound for `hcStat`.**
For any `γ₀ ∈ (0, 1 / 2]`, `γ > 0`, `C ≥ 0`, and `δ > 0`, eventually for all `n` and all
thresholds `h : ℝ`, `P₀(hcStat γ₀ ∈ (h - C n ^ (-γ), h]) ≤ δ`. -/
theorem forall_eventually_measureReal_Ioc_hcStat_le {γ₀ γ C : ℝ} (hγ₀ : 0 < γ₀)
    (hγ₁ : γ₀ ≤ 1 / 2) (hγ : 0 < γ) (hC : 0 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ,
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | hcStat γ₀ x ∈ Ioc (h - C * (n : ℝ) ^ (-γ)) h} ≤ δ := by
  have hlim := tendsto_iSup_measureReal_Ioc_hcStat_poly hγ₀ hγ₁ hγ hC
  filter_upwards [hlim.eventually (ge_mem_nhds hδ)] with n hn h
  have hbdd : BddAbove (range fun t : ℝ ↦
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | hcStat γ₀ x ∈ Ioc (t - C * (n : ℝ) ^ (-γ)) t}) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact measureReal_le_one⟩
  exact (le_ciSup hbdd h).trans hn

/-- **Polynomial-scale uniform anti-concentration (`iSup` over symmetric closed bands).**
For any `γ₀ ∈ (0, 1 / 2]`, `γ > 0`, and `C ≥ 0`, the supremum over `t : ℝ` of
`P₀(|hcStat γ₀ - t| ≤ C n ^ (-γ))` converges to `0` as `n → ∞`, matching
`PaperLib.Statistics.isAsymptoticallyPowerless_of_coupling_and_iSup_antiConcentration`. -/
theorem tendsto_iSup_measureReal_abs_hcStat_sub_poly {γ₀ γ C : ℝ} (hγ₀ : 0 < γ₀)
    (hγ₁ : γ₀ ≤ 1 / 2) (hγ : 0 < γ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ ↦ ⨆ t : ℝ,
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | |hcStat γ₀ x - t| ≤ C * (n : ℝ) ^ (-γ)}) atTop (𝓝 0) :=
  tendsto_iSup_poly_of_scale_bound hγ₀ hγ (c₀ := 4) fun n _ hn hcut hL t ↦
    measureReal_abs_hcStat_sub_le hγ₁ hn hcut hL t
      (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg n) _))

end MultiScale

/-! ### Null upper tail bound for `hcStat` -/

section NullUpperTail

private def hcTailThreshold (c b : ℝ) : ℝ :=
  c + b / 2 - Real.sqrt (c * b + b ^ 2 / 4)

private lemma hcTailThreshold_pos {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    0 < hcTailThreshold c b := by
  rw [hcTailThreshold, sub_pos]
  exact (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)

private lemma hcTailThreshold_lt {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    hcTailThreshold c b < c := by
  rw [hcTailThreshold]
  linarith [(Real.lt_sqrt (by positivity)).mpr (by nlinarith : (b / 2) ^ 2 < c * b + b ^ 2 / 4)]

private lemma sub_hcTailThreshold_sq {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    (c - hcTailThreshold c b) ^ 2 = b * hcTailThreshold c b := by
  have hsq : Real.sqrt (c * b + b ^ 2 / 4) ^ 2 = c * b + b ^ 2 / 4 :=
    Real.sq_sqrt (by positivity)
  rw [hcTailThreshold]; nlinarith

private lemma hcScore_hcTailThreshold_lt {n : ℕ} {c M : ℝ} (hn : 1 ≤ n)
    (hc0 : 0 < c) (hc1 : c < 1) (hM : 0 < M) :
    hcScore n c (hcTailThreshold c (M ^ 2 * (1 - c) / n)) < M := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set b : ℝ := M ^ 2 * (1 - c) / n
  have hb : 0 < b := div_pos (mul_pos (pow_pos hM 2) (sub_pos.mpr hc1)) hn_pos
  set t : ℝ := hcTailThreshold c b
  have ht0 : 0 < t := hcTailThreshold_pos hc0 hb
  have htc : t < c := hcTailThreshold_lt hc0 hb
  have ht1 : t < 1 := htc.trans hc1
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hscore_pos : 0 < hcScore n c t := by
    rw [hcScore_def]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr hn_pos) (sub_pos.mpr htc)) (hcWeight_pos ⟨ht0, ht1⟩)
  have hsq_lt : (hcScore n c t) ^ 2 < M ^ 2 := by
    rw [hcScore_def, hcWeight_def, mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt hn_pos.le, Real.sq_sqrt (mul_pos ht0 h1t).le, sub_hcTailThreshold_sq hc0 hb]
    have hcalc : (n : ℝ) * (b * t) * (t * (1 - t))⁻¹ = M ^ 2 * ((1 - c) / (1 - t)) := by
      dsimp only [b]; field_simp [hn_pos.ne', ht0.ne', h1t.ne']
    rw [hcalc]
    have hfrac : (1 - c) / (1 - t) < 1 := (div_lt_one h1t).mpr (by linarith)
    nlinarith [pow_pos hM 2]
  nlinarith

private lemma ae_mem_Ioo_pi_uniformMeasure (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1),
      ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ u ∂(TauCeti.Probability.uniformMeasure 0 1), u ∈ Ioo (0 : ℝ) 1 := by
    have hne1 : ∀ᵐ u ∂(TauCeti.Probability.uniformMeasure 0 1), u ≠ 1 := by
      rw [ae_iff]; simp only [not_not]
      change TauCeti.Probability.uniformMeasure 0 1 ({1} : Set ℝ) = 0
      rw [TauCeti.Probability.uniformMeasure_apply,
        measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure, hne1] with u hu hne
    exact ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩
  exact ae_all_iff.mpr fun i ↦ Measure.tendsto_eval_ae_ae.eventually h1

private abbrev unifPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1

private def hcTailEvent (n : ℕ) (M : ℝ) (k : Fin n) : Set (Fin n → ℝ) :=
  let c : ℝ := ((k : ℕ) + 1 : ℝ) / n
  {x | TauCeti.orderStatistic k x ≤ hcTailThreshold c (M ^ 2 * (1 - c) / n)}

private lemma measureReal_orderStatistic_le_uniformMeasure_eq_binomial (n : ℕ) (k : Fin n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (unifPi n).real {x | TauCeti.orderStatistic k x ≤ t} =
      (binomial n ⟨t, ht0, ht1⟩).real {j : ℕ | ((k : ℕ) + 1 : ℝ) ≤ (j : ℝ)} := by
  have hcdf := TauCeti.Probability.cdf_map_orderStatistic_pi_eq_poissonBinomial
    (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) k t
  rw [cdf_eq_real, map_measureReal_apply (TauCeti.measurable_orderStatistic k) measurableSet_Iic,
    TauCeti.Probability.poissonBinomialMeasure_const, Fintype.card_fin] at hcdf
  have hcdf_u : cdf (TauCeti.Probability.uniformMeasure 0 1) t = t := by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one t]; split_ifs <;> linarith
  rw [show (⟨cdf (TauCeti.Probability.uniformMeasure 0 1) t,
      cdf_nonneg _ _, cdf_le_one _ _⟩ : unitInterval) = ⟨t, ht0, ht1⟩ from Subtype.ext hcdf_u]
    at hcdf
  have hset : (Ioi (k : ℕ) : Set ℕ) = {j : ℕ | ((k : ℕ) + 1 : ℝ) ≤ (j : ℝ)} := by
    ext j; simp only [Set.mem_Ioi, Set.mem_ofPred_eq]
    exact ⟨fun hj ↦ by exact_mod_cast Nat.succ_le_of_lt hj,
      fun hj ↦ by exact_mod_cast (by exact_mod_cast hj : (k : ℕ) + 1 ≤ j)⟩
  rwa [← hset]

private lemma card_filter_add_one_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.univ.filter fun k : Fin n ↦ ((k.1 : ℝ) + 1) ≤ R).card : ℝ) ≤ R := by
  have hcard : (Finset.univ.filter fun k : Fin n ↦ ((k.1 : ℝ) + 1) ≤ R).card ≤ Nat.floor R := by
    calc (Finset.univ.filter fun k : Fin n ↦ ((k.1 : ℝ) + 1) ≤ R).card
        ≤ (Finset.range (Nat.floor R)).card := by
          refine Finset.card_le_card_of_injOn (fun k : Fin n ↦ k.1) (fun k hk ↦ ?_)
            (fun _ _ _ _ h ↦ Fin.ext h)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hk ⊢
          have hle : k.1 + 1 ≤ Nat.floor R := Nat.le_floor (by exact_mod_cast hk)
          omega
      _ = Nat.floor R := Finset.card_range _
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hR)

private lemma measureReal_hcTailEvent_bounds {n : ℕ} (k : Fin n) {M B₀ : ℝ}
    (hB₀ : 0 < B₀) (h1c : B₀ ≤ M ^ 2 * (1 - ((k : ℕ) + 1 : ℝ) / n))
    (hc1 : ((k : ℕ) + 1 : ℝ) / n < 1) :
    let c : ℝ := ((k : ℕ) + 1 : ℝ) / n
    let t : ℝ := hcTailThreshold c (M ^ 2 * (1 - c) / n)
    let δ : ℝ := (c - t) / t
    0 < δ ∧ ((k.1 : ℝ) + 1) = M ^ 2 * (1 - c) * (1 + δ) / δ ^ 2 ∧
    (unifPi n).real (hcTailEvent n M k) ≤ Real.exp (-B₀ / (2 + 2 * δ / 3)) ∧
    (unifPi n).real (hcTailEvent n M k) ≤
      (Real.exp 1 * ((k : ℕ) + 1 : ℝ) / B₀) ^ ((k : ℕ) + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k.1).trans_lt k.2
  set c : ℝ := ((k : ℕ) + 1 : ℝ) / n
  have hc0 : 0 < c := by positivity
  set B : ℝ := M ^ 2 * (1 - c)
  have hB_pos : 0 < B := hB₀.trans_le h1c
  set b : ℝ := B / n
  have hb_pos : 0 < b := div_pos hB_pos hn_pos
  set t : ℝ := hcTailThreshold c b
  have ht0 : 0 < t := hcTailThreshold_pos hc0 hb_pos
  have htc : t < c := hcTailThreshold_lt hc0 hb_pos
  have ht1 : t < 1 := htc.trans hc1
  set δ : ℝ := (c - t) / t
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr htc) ht0
  have h1δ : 1 + δ = c / t := by dsimp only [δ]; field_simp [ht0.ne']; ring
  have hntδ2 : t * n * δ ^ 2 = B := by
    have h1 : t * δ ^ 2 = b := by
      dsimp only [δ]
      rw [div_pow, show t * ((c - t) ^ 2 / t ^ 2) = (c - t) ^ 2 / t by field_simp [ht0.ne'],
        sub_hcTailThreshold_sq hc0 hb_pos, mul_div_cancel_right₀ _ ht0.ne']
    calc t * n * δ ^ 2 = n * (t * δ ^ 2) := by ring
      _ = n * b := by rw [h1]
      _ = B := mul_div_cancel₀ B hn_pos.ne'
  have hr_eq : ((k.1 : ℝ) + 1) = B * (1 + δ) / δ ^ 2 := by
    have hnc : (n : ℝ) * c = ((k.1 : ℝ) + 1) := by dsimp only [c]; field_simp [hn_pos.ne']
    rw [← hnc, h1δ, ← hntδ2]; field_simp [ht0.ne', hδ_pos.ne']
  have hthresh : (1 + δ) * (t * n) = ((k : ℕ) + 1 : ℝ) := by
    rw [h1δ]; dsimp only [c]; field_simp [ht0.ne', hn_pos.ne']
  have hbin := measureReal_orderStatistic_le_uniformMeasure_eq_binomial n k ht0.le ht1.le
  set p : unitInterval := ⟨t, ht0.le, ht1.le⟩
  refine ⟨hδ_pos, hr_eq, ?_, ?_⟩
  · change (unifPi n).real {x | TauCeti.orderStatistic k x ≤ t} ≤ _
    rw [hbin]
    have hch := binomial_real_ge_one_add_mul_le_exp n p hδ_pos.le
    rw [show (p : ℝ) = t from rfl, hthresh] at hch
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    rw [show -(t * n) * δ ^ 2 = -(t * n * δ ^ 2) by ring, hntδ2]
    exact div_le_div_of_nonneg_right (neg_le_neg h1c) (by positivity)
  · change (unifPi n).real {x | TauCeti.orderStatistic k x ≤ t} ≤ _
    rw [hbin]
    have hch := binomial_real_ge_one_add_mul_le_exp_bennettRate n p hδ_pos.le
    rw [show (p : ℝ) = t from rfl, hthresh] at hch
    refine hch.trans ?_
    set r : ℕ := k.1 + 1
    have hr_cast : (r : ℝ) = ((k : ℕ) + 1 : ℝ) := by simp [r]
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast Nat.succ_pos k.1
    set m : ℝ := t * n
    have hm_pos : 0 < m := mul_pos ht0 hn_pos
    have hmr : m < r := by
      have hcn : c * n = (r : ℝ) := by rw [hr_cast]; dsimp only [c]; field_simp [hn_pos.ne']
      linarith [mul_lt_mul_of_pos_right htc hn_pos]
    have h1δ_eq : 1 + δ = (r : ℝ) / m := by rw [hr_cast, ← hthresh]; field_simp [hm_pos.ne']
    have hδ_eq : δ = ((r : ℝ) - m) / m := by
      linarith [show (r : ℝ) / m - 1 = ((r : ℝ) - m) / m by field_simp [hm_pos.ne']]
    have hB_lt : B / r < r / m := by
      have hBm : B * m = ((r : ℝ) - m) ^ 2 := by
        rw [← hntδ2, hδ_eq]; dsimp only [m]; field_simp [hm_pos.ne']
      rw [div_lt_div_iff₀ hr_pos hm_pos]; nlinarith
    have hexp_le : -m * bennettRate δ ≤ (r : ℝ) * Real.log (Real.exp 1 * (r : ℝ) / B₀) := by
      rw [bennettRate_def, h1δ_eq, hδ_eq]
      have hben_eq : m * ((r : ℝ) / m * Real.log ((r : ℝ) / m) - ((r : ℝ) - m) / m) =
          (r : ℝ) * Real.log ((r : ℝ) / m) - ((r : ℝ) - m) := by field_simp [hm_pos.ne']
      have hlog_mono := Real.log_le_log (div_pos hB₀ hr_pos)
        ((div_le_div_of_nonneg_right h1c hr_pos.le).trans hB_lt.le)
      have hlog_rew : Real.log (Real.exp 1 * (r : ℝ) / B₀) = 1 - Real.log (B₀ / r) := by
        rw [Real.log_div (mul_pos (Real.exp_pos 1) hr_pos).ne' hB₀.ne',
          Real.log_mul (Real.exp_pos 1).ne' hr_pos.ne', Real.log_exp,
          Real.log_div hB₀.ne' hr_pos.ne']
        ring
      rw [hlog_rew]; nlinarith
    calc Real.exp (-m * bennettRate δ)
        ≤ Real.exp ((r : ℝ) * Real.log (Real.exp 1 * (r : ℝ) / B₀)) := Real.exp_le_exp.mpr hexp_le
      _ = (Real.exp (Real.log (Real.exp 1 * (r : ℝ) / B₀))) ^ r := by rw [← Real.exp_nat_mul]
      _ = (Real.exp 1 * (r : ℝ) / B₀) ^ r := by rw [Real.exp_log (by positivity)]
      _ = (Real.exp 1 * ((k : ℕ) + 1 : ℝ) / B₀) ^ ((k : ℕ) + 1) := by simp [r]

private lemma sq_le_two_mul_two_pow : ∀ r : ℕ, r ^ 2 ≤ 2 * 2 ^ r
  | 0 | 1 | 2 | 3 => by decide
  | r + 4 => by
    have ih := sq_le_two_mul_two_pow (r + 3)
    have h1 : (r + 4) ^ 2 = r ^ 2 + 8 * r + 16 := by ring
    have h2 : 2 * (r + 3) ^ 2 = 2 * r ^ 2 + 12 * r + 18 := by ring
    have hpow : 2 * (2 * 2 ^ (r + 3)) = 2 * 2 ^ (r + 4) := by ring
    omega

private lemma sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s ∪ t, f i ≤ (∑ i ∈ s, f i) + ∑ i ∈ t, f i := by
  linarith [Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f),
    Finset.sum_nonneg (s := s ∩ t) fun i _ ↦ hf i]

private lemma delta_le_of_ge_mul {B B₂ δ δ₁ r : ℝ} (hB : 0 < B) (hB₂ : B ≤ B₂)
    (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hr : r = B * (1 + δ) / δ ^ 2)
    (hge : B₂ * (1 + δ₁) / δ₁ ^ 2 ≤ r) : δ ≤ δ₁ := by
  by_contra hgt
  have hlt : δ₁ < δ := not_le.mp hgt
  have hfrac : (1 + δ) / δ ^ 2 < (1 + δ₁) / δ₁ ^ 2 := by
    rw [div_lt_div_iff₀ (pow_pos hδ 2) (pow_pos hδ₁ 2)]
    have hdiff : (1 + δ₁) * δ ^ 2 - (1 + δ) * δ₁ ^ 2 = (δ - δ₁) * (δ + δ₁ + δ * δ₁) := by ring
    have hpos : 0 < (δ - δ₁) * (δ + δ₁ + δ * δ₁) := mul_pos (sub_pos.mpr hlt) (by positivity)
    linarith
  have hmul : B * ((1 + δ) / δ ^ 2) < B₂ * ((1 + δ₁) / δ₁ ^ 2) :=
    (mul_lt_mul_of_pos_left hfrac hB).trans_le (mul_le_mul_of_nonneg_right hB₂ (by positivity))
  rw [hr, mul_div_assoc] at hge; rw [mul_div_assoc] at hge; linarith

private lemma sum_filter_tail_small {n : ℕ} {M B₀ : ℝ} (hB₀_pos : 0 < B₀) {I : Finset (Fin n)}
    (hk_props : ∀ k ∈ I,
      B₀ ≤ M ^ 2 * (1 - ((k : ℕ) + 1 : ℝ) / n) ∧ ((k : ℕ) + 1 : ℝ) / n < 1) :
    ∑ k ∈ I.filter (fun k ↦ ((k.1 : ℝ) + 1) < B₀ / 6), (unifPi n).real (hcTailEvent n M k) ≤
      75 / B₀ := by
  have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  let J := I.filter fun k ↦ ((k.1 : ℝ) + 1) < B₀ / 6
  let J₀ := J.filter fun k ↦ k.1 = 0
  let J₁ := J.filter fun k ↦ 1 ≤ k.1
  have hJ_sub : J ⊆ J₀ ∪ J₁ := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hk1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hk0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hk1⟩)
  have hJ₀ : ∑ k ∈ J₀, (unifPi n).real (hcTailEvent n M k) ≤ 3 / B₀ := by
    have hpt : ∀ k ∈ J₀, (unifPi n).real (hcTailEvent n M k) ≤ 3 / B₀ := fun k hk ↦ by
      obtain ⟨h1c, hc1⟩ := hk_props k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
      obtain ⟨_, _, _, hben⟩ := measureReal_hcTailEvent_bounds k hB₀_pos h1c hc1
      refine hben.trans ?_
      simp only [(Finset.mem_filter.mp hk).2, Nat.cast_zero, zero_add, mul_one, pow_one]
      exact div_le_div_of_nonneg_right he_lt3.le hB₀_pos.le
    have hcard : (J₀.card : ℝ) ≤ 1 :=
      (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, by simp [(Finset.mem_filter.mp hk).2]⟩)).trans
        (card_filter_add_one_le n zero_le_one)
    calc ∑ k ∈ J₀, (unifPi n).real (hcTailEvent n M k) ≤ (J₀.card : ℝ) * (3 / B₀) := by
          simpa [nsmul_eq_mul] using Finset.sum_le_sum hpt
      _ ≤ 1 * (3 / B₀) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 / B₀ := one_mul _
  have hJ₁ : ∑ k ∈ J₁, (unifPi n).real (hcTailEvent n M k) ≤ 72 / B₀ := by
    have hpt : ∀ k ∈ J₁, (unifPi n).real (hcTailEvent n M k) ≤ 72 / B₀ ^ 2 := fun k hk ↦ by
      have hkJ := (Finset.mem_filter.mp hk).1
      have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
      have hlt6 : ((k.1 : ℝ) + 1) < B₀ / 6 := (Finset.mem_filter.mp hkJ).2
      obtain ⟨h1c, hc1⟩ := hk_props k (Finset.mem_filter.mp hkJ).1
      obtain ⟨_, _, _, hben⟩ := measureReal_hcTailEvent_bounds k hB₀_pos h1c hc1
      set r : ℕ := k.1 + 1
      have hr2 : 2 ≤ r := by omega
      have hbase1 : Real.exp 1 * (r : ℝ) / B₀ ≤ 3 * (r : ℝ) / B₀ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he_lt3.le (Nat.cast_nonneg r))
          hB₀_pos.le
      have hbase2 : 3 * (r : ℝ) / B₀ ≤ 1 / 2 := by
        rw [div_le_iff₀ hB₀_pos]; simp only [r]; push_cast; linarith
      have hr_sq : ((r : ℝ) ^ 2) / (2 : ℝ) ^ r ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; exact_mod_cast sq_le_two_mul_two_pow r
      have hhalf_pow : (1 / 2 : ℝ) ^ (r - 2) = 4 / (2 : ℝ) ^ r := by
        have h2 : (2 : ℝ) ^ r = 4 * (2 : ℝ) ^ (r - 2) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le hr2]
        rw [one_div_pow, h2]; field_simp
      refine hben.trans ?_
      rw [← (show (r : ℝ) = ((k : ℕ) + 1 : ℝ) by simp [r])]
      calc (Real.exp 1 * (r : ℝ) / B₀) ^ r
          ≤ (3 * (r : ℝ) / B₀) ^ r := pow_le_pow_left₀ (by positivity) hbase1 r
        _ = (3 * (r : ℝ) / B₀) ^ 2 * (3 * (r : ℝ) / B₀) ^ (r - 2) := by
            rw [← pow_add, Nat.add_sub_of_le hr2]
        _ ≤ (3 * (r : ℝ) / B₀) ^ 2 * (1 / 2 : ℝ) ^ (r - 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase2 _) (by positivity)
        _ = 36 / B₀ ^ 2 * ((r : ℝ) ^ 2 / (2 : ℝ) ^ r) := by rw [hhalf_pow]; ring
        _ ≤ 36 / B₀ ^ 2 * 2 := mul_le_mul_of_nonneg_left hr_sq (by positivity)
        _ = 72 / B₀ ^ 2 := by ring
    have hcard : (J₁.card : ℝ) ≤ B₀ :=
      (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ k,
          by linarith [(Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2]⟩)).trans
        (card_filter_add_one_le n hB₀_pos.le)
    calc ∑ k ∈ J₁, (unifPi n).real (hcTailEvent n M k) ≤ (J₁.card : ℝ) * (72 / B₀ ^ 2) := by
          simpa [nsmul_eq_mul] using Finset.sum_le_sum hpt
      _ ≤ B₀ * (72 / B₀ ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 72 / B₀ := by field_simp [hB₀_pos.ne']
  calc ∑ k ∈ J, (unifPi n).real (hcTailEvent n M k)
      ≤ ∑ k ∈ J₀ ∪ J₁, (unifPi n).real (hcTailEvent n M k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun _ _ _ ↦ measureReal_nonneg
    _ ≤ (∑ k ∈ J₀, (unifPi n).real (hcTailEvent n M k)) +
          ∑ k ∈ J₁, (unifPi n).real (hcTailEvent n M k) :=
        sum_union_le_of_nonneg fun _ ↦ measureReal_nonneg
    _ ≤ 3 / B₀ + 72 / B₀ := add_le_add hJ₀ hJ₁
    _ = 75 / B₀ := by ring

private lemma measureReal_hcStat_gt_le_sum_hcTailEvent {n : ℕ} {γ₀ M : ℝ}
    (hγ₁ : γ₀ ≤ 1 / 2) (hn1 : 1 ≤ n) (hM_pos : 0 < M) (hK_pos : 0 < hcCutoff γ₀ n) :
    let I : Finset (Fin n) := Finset.univ.filter fun k ↦ k.1 < hcCutoff γ₀ n
    (∀ k ∈ I, ((k : ℕ) + 1 : ℝ) / n ≤ 1 / 2) ∧
    (unifPi n).real {x | M < hcStat γ₀ x} ≤ ∑ k ∈ I, (unifPi n).real (hcTailEvent n M k) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hγ_pos : 0 < γ₀ := by
    by_contra hle
    have hfl0 : Nat.floor (γ₀ * n) = 0 := Nat.floor_eq_zero.mpr (by
      linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hn_pos.le])
    have : hcCutoff γ₀ n = 0 := by rw [hcCutoff_def, hfl0, min_eq_right (Nat.zero_le n)]
    omega
  let I : Finset (Fin n) := Finset.univ.filter fun k ↦ k.1 < hcCutoff γ₀ n
  have hc_half : ∀ k ∈ I, ((k : ℕ) + 1 : ℝ) / n ≤ 1 / 2 := fun k hk ↦ by
    have hnat : ((k.1 + 1 : ℕ) : ℝ) ≤ γ₀ * n :=
      (Nat.cast_le.mpr ((Nat.succ_le_of_lt (Finset.mem_filter.mp hk).2).trans
        (hcCutoff_le_floor γ₀ n))).trans (Nat.floor_le (by positivity))
    have hk1 : ((k : ℕ) + 1 : ℝ) ≤ γ₀ * n := by simpa only [Nat.cast_add, Nat.cast_one] using hnat
    exact (div_le_iff₀ hn_pos).mpr (by nlinarith)
  refine ⟨hc_half, ?_⟩
  have hunion_ae : ∀ᵐ x ∂(unifPi n),
      x ∈ {x | M < hcStat γ₀ x} → x ∈ ⋃ k ∈ I, hcTailEvent n M k := by
    filter_upwards [ae_mem_Ioo_pi_uniformMeasure n] with x hx hstat
    have hnot : ¬ hcStat γ₀ x ≤ M := not_le.mpr hstat
    rw [hcStat_le_iff hK_pos] at hnot; push Not at hnot
    obtain ⟨k, hkK, hk_gt⟩ := hnot
    have hkI : k ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkK⟩
    refine Set.mem_biUnion hkI ?_
    set c : ℝ := ((k : ℕ) + 1 : ℝ) / n
    have hc0 : 0 < c := by positivity
    have hc1 : c < 1 := (hc_half k hkI).trans_lt (by norm_num)
    have ht_lt := hcScore_hcTailThreshold_lt hn1 hc0 hc1 hM_pos
    have hu_mem : TauCeti.orderStatistic k x ∈ Ioo (0 : ℝ) 1 := by
      rw [TauCeti.orderStatistic_def]; exact hx (Tuple.sort x k)
    have hb_pos : 0 < M ^ 2 * (1 - c) / n :=
      div_pos (mul_pos (pow_pos hM_pos 2) (sub_pos.mpr hc1)) hn_pos
    have ht_mem : hcTailThreshold c (M ^ 2 * (1 - c) / n) ∈ Ioo (0 : ℝ) 1 :=
      ⟨hcTailThreshold_pos hc0 hb_pos, (hcTailThreshold_lt hc0 hb_pos).trans hc1⟩
    by_contra hgt
    have hanti := antitoneOn_hcScore n ⟨hc0.le, hc1.le⟩ ht_mem hu_mem (le_of_not_ge hgt)
    rw [hcIndexScore_def] at hk_gt; linarith
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hunion_ae)).trans
    (measureReal_biUnion_finset_le I _)

private lemma measureReal_hcStat_gt_sqrt_log_le {n : ℕ} {γ₀ A : ℝ}
    (hγ₁ : γ₀ ≤ 1 / 2) (hA : 2 < A) (hn2 : 2 ≤ n) :
    let B₀ : ℝ := A ^ 2 / 2 * Real.log n
    let δ₀ : ℝ := 3 / 8 * (A ^ 2 - 4)
    let q : ℝ := 2 * A ^ 2 / (A ^ 2 + 4)
    (unifPi n).real {x | A * Real.sqrt (Real.log n) < hcStat γ₀ x} ≤
      (n : ℝ) ^ (1 - q) +
        (2 * (1 + δ₀) / δ₀ ^ 2 * (A ^ 2 / 2) * 11) * (n : ℝ) ^ (-(1 / 11 : ℝ)) + 75 / B₀ := by
  set B₀ : ℝ := A ^ 2 / 2 * Real.log n with hB₀_def
  set δ₀ : ℝ := 3 / 8 * (A ^ 2 - 4)
  set q : ℝ := 2 * A ^ 2 / (A ^ 2 + 4)
  have hA2_gt : 4 < A ^ 2 := by nlinarith
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  have hq_gt1 : 1 < q := by dsimp only [q]; rw [one_lt_div (by positivity)]; linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hB₀_pos : 0 < B₀ := mul_pos (by positivity) hlog_pos
  set M : ℝ := A * Real.sqrt (Real.log n)
  have hM_pos : 0 < M := mul_pos (by linarith) (Real.sqrt_pos.mpr hlog_pos)
  by_cases hK0 : hcCutoff γ₀ n = 0
  · have hempty : {x : Fin n → ℝ | M < hcStat γ₀ x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hcStat_def, hK0, hcBlockMax_eq_zero_of_ge (by simp)]; exact hM_pos.le
    rw [hempty, measureReal_empty]; positivity
  obtain ⟨hc_half, hsum_le⟩ := measureReal_hcStat_gt_le_sum_hcTailEvent hγ₁ (by omega) hM_pos
    (Nat.pos_of_ne_zero hK0)
  let I : Finset (Fin n) := Finset.univ.filter fun k ↦ k.1 < hcCutoff γ₀ n
  have hk_props : ∀ k ∈ I, B₀ ≤ M ^ 2 * (1 - ((k : ℕ) + 1 : ℝ) / n) ∧
      M ^ 2 * (1 - ((k : ℕ) + 1 : ℝ) / n) ≤ 2 * B₀ ∧ ((k : ℕ) + 1 : ℝ) / n < 1 := fun k hk ↦ by
    have hB0_eq : 2 * B₀ = M ^ 2 := by
      dsimp only [M]; rw [hB₀_def, mul_pow, Real.sq_sqrt hlog_pos.le]; ring
    have hc := hc_half k hk
    exact ⟨by nlinarith, by nlinarith [show (0 : ℝ) ≤ ((k : ℕ) + 1 : ℝ) / n by positivity],
      by linarith⟩
  set R_hi : ℝ := 2 * B₀ * (1 + δ₀) / δ₀ ^ 2
  let I₁ := I.filter fun k ↦ R_hi ≤ ((k.1 : ℝ) + 1)
  let I₂ := I.filter fun k ↦ B₀ / 6 ≤ ((k.1 : ℝ) + 1) ∧ ((k.1 : ℝ) + 1) < R_hi
  let I₃ := I.filter fun k ↦ ((k.1 : ℝ) + 1) < B₀ / 6
  have hcover : I ⊆ (I₁ ∪ I₂) ∪ I₃ := fun k hk ↦ by
    by_cases h1 : R_hi ≤ ((k.1 : ℝ) + 1)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h1⟩))
    · by_cases h2 : B₀ / 6 ≤ ((k.1 : ℝ) + 1)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hk, h2, not_le.mp h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, not_le.mp h2⟩)
  have hsplit : ∑ k ∈ I, (unifPi n).real (hcTailEvent n M k) ≤
      (∑ k ∈ I₁, (unifPi n).real (hcTailEvent n M k)) +
        (∑ k ∈ I₂, (unifPi n).real (hcTailEvent n M k)) +
        (∑ k ∈ I₃, (unifPi n).real (hcTailEvent n M k)) := by
    calc ∑ k ∈ I, (unifPi n).real (hcTailEvent n M k)
        ≤ ∑ k ∈ (I₁ ∪ I₂) ∪ I₃, (unifPi n).real (hcTailEvent n M k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ measureReal_nonneg
      _ ≤ (∑ k ∈ I₁ ∪ I₂, (unifPi n).real (hcTailEvent n M k)) +
            ∑ k ∈ I₃, (unifPi n).real (hcTailEvent n M k) :=
          sum_union_le_of_nonneg fun _ ↦ measureReal_nonneg
      _ ≤ _ := by gcongr; exact sum_union_le_of_nonneg fun _ ↦ measureReal_nonneg
  have hS1 : ∑ k ∈ I₁, (unifPi n).real (hcTailEvent n M k) ≤ (n : ℝ) ^ (1 - q) := by
    have hpt : ∀ k ∈ I₁, (unifPi n).real (hcTailEvent n M k) ≤ (n : ℝ) ^ (-q) := fun k hk ↦ by
      obtain ⟨h1c, h2c, hc1⟩ := hk_props k (Finset.mem_filter.mp hk).1
      obtain ⟨hδ_pos, hr_eq, hrat, _⟩ := measureReal_hcTailEvent_bounds k hB₀_pos h1c hc1
      have hδ_le := delta_le_of_ge_mul (hB₀_pos.trans_le h1c) h2c hδ_pos hδ₀_pos hr_eq
        (Finset.mem_filter.mp hk).2
      have hexp_eq : -B₀ / (2 + 2 * δ₀ / 3) = -q * Real.log n := by
        rw [hB₀_def]; dsimp only [δ₀, q]
        have hden : (A ^ 2 + 4 : ℝ) ≠ 0 := by positivity
        field_simp [hden]; ring
      rw [Real.rpow_def_of_pos hn_pos, mul_comm, ← hexp_eq]
      refine hrat.trans (Real.exp_le_exp.mpr ?_)
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left hB₀_pos.le (by positivity) (by linarith))
    calc ∑ k ∈ I₁, (unifPi n).real (hcTailEvent n M k) ≤ (I₁.card : ℝ) * (n : ℝ) ^ (-q) := by
          simpa [nsmul_eq_mul] using Finset.sum_le_sum hpt
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-q) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ I₁).trans_eq (Fintype.card_fin n))
          (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (1 - q) := by
          rw [← Real.rpow_one_add' hn_pos.le (by linarith), sub_eq_add_neg]
  have hS2 : ∑ k ∈ I₂, (unifPi n).real (hcTailEvent n M k) ≤
      (2 * (1 + δ₀) / δ₀ ^ 2 * (A ^ 2 / 2) * 11) * (n : ℝ) ^ (-(1 / 11 : ℝ)) := by
    have hpt : ∀ k ∈ I₂, (unifPi n).real (hcTailEvent n M k) ≤ (n : ℝ) ^ (-(2 / 11 : ℝ)) :=
      fun k hk ↦ by
        obtain ⟨h1c, h2c, hc1⟩ := hk_props k (Finset.mem_filter.mp hk).1
        obtain ⟨hδ_pos, hr_eq, hrat, _⟩ := measureReal_hcTailEvent_bounds k hB₀_pos h1c hc1
        set c := ((k : ℕ) + 1 : ℝ) / n
        set t := hcTailThreshold c (M ^ 2 * (1 - c) / n)
        set δ := (c - t) / t
        have hδ_le : δ ≤ 13 := delta_le_of_ge_mul (hB₀_pos.trans_le h1c) h2c hδ_pos
          (by norm_num) hr_eq (by linarith [(Finset.mem_filter.mp hk).2.1])
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]
        refine hrat.trans (Real.exp_le_exp.mpr ?_)
        have h1 := div_le_div_of_nonneg_left hB₀_pos.le (by positivity)
          (show 2 + 2 * δ / 3 ≤ 11 by linarith)
        have h2 : (2 / 11 : ℝ) * Real.log n ≤ B₀ / 11 := by
          rw [hB₀_def]; nlinarith [hA2_gt, hlog_pos]
        rw [neg_div]; linarith
    have hcard : (I₂.card : ℝ) ≤ R_hi :=
      (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.2.le⟩)).trans
        (card_filter_add_one_le n (by positivity))
    have hlog_le : Real.log n ≤ 11 * (n : ℝ) ^ (1 / 11 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 11 : ℝ))
      rw [Real.log_rpow hn_pos] at h1; linarith
    have hrp : (n : ℝ) ^ (1 / 11 : ℝ) * (n : ℝ) ^ (-(2 / 11 : ℝ)) = (n : ℝ) ^ (-(1 / 11 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    calc ∑ k ∈ I₂, (unifPi n).real (hcTailEvent n M k)
        ≤ (I₂.card : ℝ) * (n : ℝ) ^ (-(2 / 11 : ℝ)) := by
          simpa [nsmul_eq_mul] using Finset.sum_le_sum hpt
      _ ≤ R_hi * (n : ℝ) ^ (-(2 / 11 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hn_pos.le _)
      _ = (2 * (1 + δ₀) / δ₀ ^ 2 * (A ^ 2 / 2)) * (Real.log n * (n : ℝ) ^ (-(2 / 11 : ℝ))) := by
          dsimp only [R_hi]; rw [hB₀_def]; ring
      _ ≤ (2 * (1 + δ₀) / δ₀ ^ 2 * (A ^ 2 / 2)) *
            ((11 * (n : ℝ) ^ (1 / 11 : ℝ)) * (n : ℝ) ^ (-(2 / 11 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hn_pos.le _)) (by positivity)
      _ = (2 * (1 + δ₀) / δ₀ ^ 2 * (A ^ 2 / 2) * 11) * (n : ℝ) ^ (-(1 / 11 : ℝ)) := by
          rw [← hrp]; ring
  have hS3 := sum_filter_tail_small hB₀_pos (fun k hk ↦ ⟨(hk_props k hk).1, (hk_props k hk).2.2⟩)
  exact hsum_le.trans (hsplit.trans (by linarith))

/-- **Null upper tail bound for `hcStat` under i.i.d. `uniformMeasure 0 1`.**
For any cutoff fraction `γ₀ ≤ 1 / 2` and any constant `A > 2`,
`P₀(hcStat γ₀ > A √(log n)) → 0` as `n → ∞`. -/
theorem tendsto_measureReal_hcStat_gt_sqrt_log {γ₀ A : ℝ} (hγ₁ : γ₀ ≤ 1 / 2) (hA : 2 < A) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | A * Real.sqrt (Real.log n) < hcStat γ₀ x}) atTop (𝓝 0) := by
  set δ₀ : ℝ := 3 / 8 * (A ^ 2 - 4)
  set q : ℝ := 2 * A ^ 2 / (A ^ 2 + 4)
  have hA2_gt : 4 < A ^ 2 := by nlinarith
  have hq_gt1 : 1 < q := by dsimp only [q]; rw [one_lt_div (by positivity)]; linarith
  have hB₀_top : Tendsto (fun n : ℕ ↦ A ^ 2 / 2 * Real.log n) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - q)) atTop (𝓝 0) := by
    simpa only [one_mul, neg_sub] using tendsto_const_mul_nat_rpow_neg (c := 1) (sub_pos.mpr hq_gt1)
  have h2 : Tendsto (fun n : ℕ ↦
      (2 * (1 + δ₀) / δ₀ ^ 2 * (A ^ 2 / 2) * 11) * (n : ℝ) ^ (-(1 / 11 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_mul_nat_rpow_neg (by norm_num : (0 : ℝ) < 1 / 11)
  have h3 : Tendsto (fun n : ℕ ↦ 75 / (A ^ 2 / 2 * Real.log n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ 75 * ((fun x : ℝ ↦ x⁻¹) ∘ fun k : ℕ ↦ A ^ 2 / 2 * Real.log k) n)
        atTop (𝓝 (75 * 0)) := (tendsto_inv_atTop_zero.comp hB₀_top).const_mul 75
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using h
  have hsum : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (1 - q) +
        (2 * (1 + δ₀) / δ₀ ^ 2 * (A ^ 2 / 2) * 11) * (n : ℝ) ^ (-(1 / 11 : ℝ)) +
        75 / (A ^ 2 / 2 * Real.log n)) atTop (𝓝 0) := by
    simpa only [add_zero] using (h1.add h2).add h3
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact measureReal_hcStat_gt_sqrt_log_le hγ₁ hA hn

/-- Random-variable form of `tendsto_measureReal_hcStat_gt_sqrt_log` for any sequence of i.i.d.
`uniformMeasure 0 1` samples. -/
theorem tendsto_measureReal_hcStat_gt_sqrt_log_of_iid_uniformMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Fin n → Ω n → ℝ} (hindep : ∀ n, iIndepFun (X n) (P n))
    (hX : ∀ n i, HasLaw (X n i) (TauCeti.Probability.uniformMeasure 0 1) (P n))
    {γ₀ A : ℝ} (hγ₁ : γ₀ ≤ 1 / 2) (hA : 2 < A) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | A * Real.sqrt (Real.log n) < hcStat γ₀ (fun i ↦ X n i ω)}) atTop (𝓝 0) := by
  refine (tendsto_measureReal_hcStat_gt_sqrt_log hγ₁ hA).congr fun n ↦ ?_
  exact ((hindep n).hasLaw_pi (hX n) |>.measureReal_eq
    (p := fun x : Fin n → ℝ ↦ A * Real.sqrt (Real.log n) < hcStat γ₀ x)
    ((measurable_hcStat n γ₀) measurableSet_Ioi)).symm

end NullUpperTail

/-! ### Non-vacuity witness -/

section Witness

-- Non-vacuity witness for `measureReal_Ioc_hcStat_le` at `n = 8`, `γ₀ = 1 / 4`, `L = 1`, and
-- `ε = 1 / 100`: the cutoff is `2` and the small-ball probability is uniformly bounded by
-- `√8 / 50 < 1 / 10`.
private theorem hcStat_antiConcentration_witness (h : ℝ) :
    hcCutoff (1 / 4) 8 = 2 ∧
      (Measure.pi fun _ : Fin 8 ↦ TauCeti.Probability.uniformMeasure 0 1).real
          {x | hcStat (1 / 4) x ∈ Ioc (h - 1 / 100) h} ≤ Real.sqrt 8 / 50 ∧
      Real.sqrt 8 / 50 < 1 / 10 := by
  have hcut : hcCutoff (1 / 4) 8 = 2 := by
    rw [hcCutoff_def, show Nat.floor ((1 / 4 : ℝ) * (8 : ℕ)) = 2 by norm_num]; norm_num
  have hbound := measureReal_Ioc_hcStat_le (n := 8) (L := 1) (γ₀ := 1 / 4) (by norm_num)
    (by omega) (by omega) le_rfl h (ε := 1 / 100) (by norm_num)
  have hrhs : 2 * ((1 : ℕ) : ℝ) * ((8 : ℕ) : ℝ) ^ (1 / (2 * ((1 : ℕ) : ℝ))) * (1 / 100 : ℝ) =
      Real.sqrt 8 / 50 := by
    rw [Nat.cast_one, Nat.cast_ofNat, mul_one, ← Real.sqrt_eq_rpow]; ring
  rw [hrhs] at hbound
  have hlt : Real.sqrt 8 / 50 < 1 / 10 := by
    have hsq : Real.sqrt 8 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  exact ⟨hcut, hbound, hlt⟩

end Witness

end PaperLib.Statistics
