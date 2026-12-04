module

public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceLandscape.Diagram
public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceLandscape.Space

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.List.GetD
import TauCeti.Data.Multiset.Sort

/-!
# Tent Functions, Descending Order Statistics, and the Persistence Landscape Embedding

This module develops piecewise-linear tent functions `PaperLib.AlgebraicTopology.tentFun` in
$C_c(\mathbb{R}, \mathbb{R})$, descending order statistics
`PaperLib.AlgebraicTopology.descOrderStat` on finite multisets of reals (variational max-min
formula, $1$-Lipschitz perturbation bound, zero-padding invariance, and element peeling), and the
persistence landscape embedding `PaperLib.AlgebraicTopology.PersistenceDiagram.landscape` into
`PaperLib.AlgebraicTopology.PersistenceLandscapeSpace`.

## Main declarations

- `PaperLib.AlgebraicTopology.tentFun`, `PaperLib.AlgebraicTopology.tentFun_def`,
  `PaperLib.AlgebraicTopology.tentFun_apply`, `PaperLib.AlgebraicTopology.lipschitzWith_tentFun`,
  `PaperLib.AlgebraicTopology.abs_tentFun_sub_tentFun_le`,
  `PaperLib.AlgebraicTopology.integral_abs_tentFun_rpow`,
  `PaperLib.AlgebraicTopology.integral_tentFun_sq`:
  compactly supported tent functions, $1$-Lipschitz bounds, and exact $L^p$ and $L^2$ integrals.
- `PaperLib.AlgebraicTopology.descOrderStat`, `PaperLib.AlgebraicTopology.descOrderStat_def`,
  `PaperLib.AlgebraicTopology.descOrderStat_map_eq_sup'_inf'`,
  `PaperLib.AlgebraicTopology.abs_descOrderStat_sub_le`,
  `PaperLib.AlgebraicTopology.descOrderStat_add_replicate_zero`,
  `PaperLib.AlgebraicTopology.descOrderStat_erase`:
  descending order statistics, variational max-min formula, perturbation bound, zero-padding
  invariance, and element peeling.
- `PaperLib.AlgebraicTopology.PersistenceDiagram.layerFun`,
  `PaperLib.AlgebraicTopology.PersistenceDiagram.landscape`,
  `PaperLib.AlgebraicTopology.PersistenceDiagram.isPersistenceLandscape_landscape`,
  `PaperLib.AlgebraicTopology.PersistenceDiagram.lipschitzWith_landscape_layer`,
  `PaperLib.AlgebraicTopology.PersistenceDiagram.supNorm_landscape_eq_bottleneckDist_empty`,
  `PaperLib.AlgebraicTopology.PersistenceDiagram.mem_support_landscape_one_iff`,
  `PaperLib.AlgebraicTopology.PersistenceDiagram.landscape_injective`,
  `PaperLib.AlgebraicTopology.PersistenceDiagram.eq_one_of_landscape_eq_smul`,
  `PaperLib.AlgebraicTopology.PersistenceDiagram.inner_landscape_eq_norm_mul_norm_iff`:
  persistence landscape embedding, cone/Lipschitz properties, supremum norm, support, injectivity,
  and slope-$1$ scaling rigidity.
-/

public section

open MeasureTheory
open scoped CompactlySupported InnerProductSpace Interval

namespace PaperLib.AlgebraicTopology

/-! ### Tent functions -/

section TentFunctions

private lemma abs_max_zero_min_sub_le {a₁ b₁ a₂ b₂ c : ℝ} (hc : 0 ≤ c)
    (ha : |a₁ - a₂| ≤ c) (hb : |b₁ - b₂| ≤ c) :
    |max 0 (min a₁ b₁) - max 0 (min a₂ b₂)| ≤ c := by
  rcases abs_sub_le_iff.mp ha with ⟨ha1, ha2⟩
  rcases abs_sub_le_iff.mp hb with ⟨hb1, hb2⟩
  have h1 : min a₁ b₁ ≤ min a₂ b₂ + c := by
    rw [min_add]
    exact le_min (by linarith [min_le_left a₁ b₁]) (by linarith [min_le_right a₁ b₁])
  have h2 : min a₂ b₂ ≤ min a₁ b₁ + c := by
    rw [min_add]
    exact le_min (by linarith [min_le_left a₂ b₂]) (by linarith [min_le_right a₂ b₂])
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left 0 (min a₂ b₂)])
      (by linarith [le_max_right 0 (min a₂ b₂)])),
    sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left 0 (min a₁ b₁)])
      (by linarith [le_max_right 0 (min a₁ b₁)]))⟩

/-- Piecewise-linear tent function $g_{(b, d)}(t) = \max(0, \min(t - b, d - t))$ in
$C_c(\mathbb{R}, \mathbb{R})$, supported inside $[b, d]$. -/
@[expose] noncomputable def tentFun (p : ℝ × ℝ) : C_c(ℝ, ℝ) where
  toFun t := max 0 (min (t - p.1) (p.2 - t))
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.intro (isCompact_Icc (a := p.1) (b := p.2)) fun t ht ↦ ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with hlt | hgt
    · exact max_eq_left ((min_le_left _ _).trans (by linarith))
    · exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Definitional unfolding of `tentFun`. -/
theorem tentFun_def (p : ℝ × ℝ) :
    (tentFun p : ℝ → ℝ) = fun t ↦ max 0 (min (t - p.1) (p.2 - t)) := rfl

/-- Pointwise evaluation of `tentFun`. -/
@[simp, grind =]
theorem tentFun_apply (p : ℝ × ℝ) (t : ℝ) :
    tentFun p t = max 0 (min (t - p.1) (p.2 - t)) := rfl

/-- Pointwise nonnegativity of `tentFun`. -/
theorem tentFun_nonneg (p : ℝ × ℝ) (t : ℝ) : 0 ≤ tentFun p t := le_max_left _ _

/-- `tentFun p` vanishes at and below `p.1`. -/
theorem tentFun_eq_zero_of_le_fst {p : ℝ × ℝ} {t : ℝ} (ht : t ≤ p.1) : tentFun p t = 0 :=
  max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr ht))

/-- `tentFun p` vanishes at and above `p.2`. -/
theorem tentFun_eq_zero_of_snd_le {p : ℝ × ℝ} {t : ℝ} (ht : p.2 ≤ t) : tentFun p t = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht))

/-- Left-ramp formula: on $[p_1, (p_1 + p_2)/2]$, `tentFun p t = t - p.1`. -/
theorem tentFun_eq_sub_left {p : ℝ × ℝ} {t : ℝ} (h1 : p.1 ≤ t) (h2 : t ≤ (p.1 + p.2) / 2) :
    tentFun p t = t - p.1 := by
  rw [tentFun_apply, min_eq_left (by linarith), max_eq_right (sub_nonneg.mpr h1)]

/-- Right-ramp formula: on $[(p_1 + p_2)/2, p_2]$, `tentFun p t = p.2 - t`. -/
theorem tentFun_eq_sub_right {p : ℝ × ℝ} {t : ℝ} (h1 : (p.1 + p.2) / 2 ≤ t) (h2 : t ≤ p.2) :
    tentFun p t = p.2 - t := by
  rw [tentFun_apply, min_eq_right (by linarith), max_eq_right (sub_nonneg.mpr h2)]

/-- Whenever `p.2 ≤ p.1`, `tentFun p` vanishes identically. -/
theorem tentFun_eq_zero_of_snd_le_fst {p : ℝ × ℝ} (hp : p.2 ≤ p.1) : tentFun p = 0 := by
  ext t
  rcases le_total t p.1 with h | h
  · exact tentFun_eq_zero_of_le_fst h
  · exact tentFun_eq_zero_of_snd_le (hp.trans h)

/-- Any diagonal point `(b, b)` induces the zero tent function. -/
theorem tentFun_eq_zero_of_diag {p : ℝ × ℝ} (hp : p.1 = p.2) : tentFun p = 0 :=
  tentFun_eq_zero_of_snd_le_fst hp.ge

/-- Any point on `Set.diagonal ℝ` induces the zero tent function. -/
theorem tentFun_eq_zero_of_mem_diagonal {p : ℝ × ℝ} (hp : p ∈ Set.diagonal ℝ) : tentFun p = 0 :=
  tentFun_eq_zero_of_diag hp

/-- Open-support characterization of `tentFun p`: `0 < tentFun p t` iff `p.1 < t ∧ t < p.2`. -/
theorem tentFun_pos_iff {p : ℝ × ℝ} {t : ℝ} : 0 < tentFun p t ↔ p.1 < t ∧ t < p.2 := by
  rw [tentFun_apply, lt_max_iff]
  simp only [lt_irrefl, lt_min_iff, sub_pos, false_or]

/-- Midpoint peak value of `tentFun p` when `p.1 ≤ p.2`. -/
theorem tentFun_midpoint {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    tentFun p ((p.1 + p.2) / 2) = (p.2 - p.1) / 2 := by
  rw [tentFun_eq_sub_left (by linarith) le_rfl]; ring

/-- Upper bound `tentFun p t ≤ (p.2 - p.1) / 2` for any birth-death pair `p.1 ≤ p.2`. -/
theorem tentFun_le_half_lifespan {p : ℝ × ℝ} (hp : p.1 ≤ p.2) (t : ℝ) :
    tentFun p t ≤ (p.2 - p.1) / 2 :=
  max_le (div_nonneg (sub_nonneg.mpr hp) zero_le_two)
    (by linarith [min_le_left (t - p.1) (p.2 - t), min_le_right (t - p.1) (p.2 - t)])

/-- Each tent function `tentFun p` is `1`-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_tentFun (p : ℝ × ℝ) : LipschitzWith 1 (tentFun p) := by
  refine LipschitzWith.of_dist_le_mul fun t s ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, tentFun_apply, tentFun_apply]
  exact abs_max_zero_min_sub_le (abs_nonneg (t - s))
    (by rw [show t - p.1 - (s - p.1) = t - s by ring])
    (by rw [show p.2 - t - (p.2 - s) = -(t - s) by ring, abs_neg])

/-- `tentFun p t` is `1`-Lipschitz in the planar parameter `p` with respect to the $L^\infty$
product metric on $\mathbb{R} \times \mathbb{R}$. -/
theorem abs_tentFun_sub_tentFun_le (p q : ℝ × ℝ) (t : ℝ) :
    |tentFun p t - tentFun q t| ≤ dist p q := by
  have hd : max |p.1 - q.1| |p.2 - q.2| = dist p q := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [tentFun_apply, tentFun_apply]
  exact abs_max_zero_min_sub_le dist_nonneg
    (by rw [show t - p.1 - (t - q.1) = -(p.1 - q.1) by ring, abs_neg]; exact hd ▸ le_max_left _ _)
    (by rw [show p.2 - t - (q.2 - t) = p.2 - q.2 by ring]; exact hd ▸ le_max_right _ _)

/-- Exact $L^p$-integral of a tent function for `b ≤ d` and `0 < p`:
$\int_{\mathbb{R}} |g_{(b, d)}(t)|^p\, dt = \frac{2}{p + 1}\left(\frac{d - b}{2}\right)^{p + 1}$.
-/
theorem integral_abs_tentFun_rpow {b d p : ℝ} (hbd : b ≤ d) (hp : 0 < p) :
    ∫ t : ℝ, |tentFun (b, d) t| ^ p = (2 / (p + 1)) * ((d - b) / 2) ^ (p + 1) := by
  rcases eq_or_lt_of_le hbd with rfl | _hlt
  · simp [tentFun_eq_zero_of_diag (p := (b, b)) rfl, Real.zero_rpow hp.ne',
      Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · set m : ℝ := (b + d) / 2; set h : ℝ := (d - b) / 2
    have hcompl : ∀ t : ℝ, t ∉ Set.Icc b d → |tentFun (b, d) t| ^ p = 0 := fun t ht ↦ by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · rw [tentFun_eq_zero_of_le_fst hlt.le, abs_zero, Real.zero_rpow hp.ne']
      · rw [tentFun_eq_zero_of_snd_le hgt.le, abs_zero, Real.zero_rpow hp.ne']
    have hint_full :
        (∫ t : ℝ, |tentFun (b, d) t| ^ p) = ∫ t in b..d, |tentFun (b, d) t| ^ p := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hbd]
    have hcont : Continuous (fun t : ℝ ↦ |tentFun (b, d) t| ^ p) :=
      (tentFun (b, d)).continuous.abs.rpow_const fun _ ↦ Or.inr hp.le
    have hint_split : (∫ t in b..d, |tentFun (b, d) t| ^ p) =
        (∫ t in b..m, |tentFun (b, d) t| ^ p) + ∫ t in m..d, |tentFun (b, d) t| ^ p :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable b m) (hcont.intervalIntegrable m d)).symm
    have hleft : (∫ t in b..m, |tentFun (b, d) t| ^ p) = h ^ (p + 1) / (p + 1) := by
      have hcongr : (∫ t in b..m, |tentFun (b, d) t| ^ p) = ∫ t in b..m, (t - b) ^ p :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by dsimp [m]; linarith), Set.mem_Icc] at ht
          rw [tentFun_eq_sub_left ht.1 ht.2, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ p) b, sub_self,
        show m - b = h by dsimp [m, h]; ring,
        integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
    have hright : (∫ t in m..d, |tentFun (b, d) t| ^ p) = h ^ (p + 1) / (p + 1) := by
      have hcongr : (∫ t in m..d, |tentFun (b, d) t| ^ p) = ∫ t in m..d, (d - t) ^ p :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by dsimp [m]; linarith), Set.mem_Icc] at ht
          rw [tentFun_eq_sub_right ht.1 ht.2, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ p) d, sub_self,
        show d - m = h by dsimp [m, h]; ring,
        integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
    rw [hint_full, hint_split, hleft, hright]; ring

/-- Exact squared $L^2$-integral of a tent function for `b ≤ d`:
$\int_{\mathbb{R}} g_{(b, d)}(t)^2\, dt = \frac{(d - b)^3}{12}$. -/
theorem integral_tentFun_sq {b d : ℝ} (hbd : b ≤ d) :
    ∫ t : ℝ, tentFun (b, d) t ^ 2 = (d - b) ^ 3 / 12 := by
  have hsq : (fun t : ℝ ↦ tentFun (b, d) t ^ 2) = fun t : ℝ ↦ |tentFun (b, d) t| ^ (2 : ℝ) := by
    ext t; rw [Real.rpow_two, sq_abs]
  have h3 : ((d - b) / 2) ^ ((2 : ℝ) + 1) = ((d - b) / 2) ^ (3 : ℕ) := by
    rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hsq, integral_abs_tentFun_rpow hbd (by norm_num), h3]; ring

end TentFunctions

/-! ### Descending order statistics on finite multisets of reals -/

section DescendingOrderStatistics

/-- The $j$-th largest element ($j \in \mathbb{N}_+$) of a finite multiset `s : Multiset ℝ`,
padded by `0` when `s.card < j`. -/
@[expose] noncomputable def descOrderStat (s : Multiset ℝ) (j : ℕ+) : ℝ := by
  classical exact (s.sort (· ≥ ·)).getD ((j : ℕ) - 1) 0

/-- Definitional unfolding of `descOrderStat`. -/
theorem descOrderStat_def (s : Multiset ℝ) (j : ℕ+) [DecidableRel (· ≥ · : ℝ → ℝ → Prop)] :
    descOrderStat s j = (s.sort (· ≥ ·)).getD ((j : ℕ) - 1) 0 := by
  classical
  exact congrArg (fun inst : DecidableRel (· ≥ · : ℝ → ℝ → Prop) ↦
    (@Multiset.sort ℝ s (· ≥ ·) inst _ _ _).getD ((j : ℕ) - 1) 0) (Subsingleton.elim _ _)

/-- Every descending order statistic of the empty multiset is `0`. -/
@[simp, grind =]
theorem descOrderStat_zero (j : ℕ+) : descOrderStat 0 j = 0 := by
  classical simp [descOrderStat_def]

/-- When `s.card < (j : ℕ)`, `descOrderStat s j` defaults to `0`. -/
theorem descOrderStat_eq_zero_of_card_lt {s : Multiset ℝ} {j : ℕ+}
    (hj : s.card < (j : ℕ)) : descOrderStat s j = 0 := by
  classical
  rw [descOrderStat_def,
    List.getD_eq_default _ _ (by rw [Multiset.length_sort]; have := j.pos; omega)]

/-- Index-access formula for `descOrderStat s j` when `(j : ℕ) ≤ s.card`. -/
theorem descOrderStat_eq_getElem {s : Multiset ℝ} {j : ℕ+}
    [DecidableRel (· ≥ · : ℝ → ℝ → Prop)] (hj : (j : ℕ) ≤ s.card) :
    descOrderStat s j =
      (s.sort (· ≥ ·))[(j : ℕ) - 1]'(by rw [Multiset.length_sort]; have := j.pos; omega) := by
  rw [descOrderStat_def, List.getD_eq_getElem]

/-- Whenever `(j : ℕ) ≤ s.card`, `descOrderStat s j` belongs to `s`. -/
theorem descOrderStat_mem {s : Multiset ℝ} {j : ℕ+} (hj : (j : ℕ) ≤ s.card) :
    descOrderStat s j ∈ s := by
  classical
  rw [descOrderStat_eq_getElem hj, ← Multiset.mem_sort (· ≥ ·)]
  exact List.getElem_mem _

/-- If every element of `s` is nonnegative, then `0 ≤ descOrderStat s j`. -/
theorem descOrderStat_nonneg {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) (j : ℕ+) :
    0 ≤ descOrderStat s j := by
  by_cases hj : (j : ℕ) ≤ s.card
  · exact hs _ (descOrderStat_mem hj)
  · rw [descOrderStat_eq_zero_of_card_lt (lt_of_not_ge hj)]

/-- If `0 ≤ C` and every element of `s` is at most `C`, then `descOrderStat s j ≤ C`. -/
theorem descOrderStat_le_of_forall_le {s : Multiset ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ x ∈ s, x ≤ C) (j : ℕ+) : descOrderStat s j ≤ C := by
  by_cases hj : (j : ℕ) ≤ s.card
  · exact hs _ (descOrderStat_mem hj)
  · rwa [descOrderStat_eq_zero_of_card_lt (lt_of_not_ge hj)]

private lemma le_getElem_sort_iff {s : Multiset ℝ} [DecidableRel (· ≥ · : ℝ → ℝ → Prop)]
    (P : ℝ → Prop) [DecidablePred P] (hP : ∀ {a b : ℝ}, a ≤ b → P a → P b)
    {k : ℕ} (hk : k < (s.sort (· ≥ ·)).length) :
    P ((s.sort (· ≥ ·))[k]'hk) ↔ k < s.countP P := by
  set l : List ℝ := s.sort (· ≥ ·)
  have hpair : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort s (· ≥ ·)
  have hperm : s.countP P = l.countP P := by
    have hs : (l : Multiset ℝ) = s := Multiset.sort_eq s (· ≥ ·)
    rw [← hs, Multiset.coe_countP]
  rw [hperm]
  constructor
  · intro hPk
    have htake : ∀ y ∈ l.take (k + 1), P y := fun y hy ↦ by
      rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
      rw [List.getElem_take]
      have hik : i ≤ k := by rw [List.length_take] at hi; omega
      rcases eq_or_lt_of_le hik with rfl | hlt
      · exact hPk
      · exact hP ((List.pairwise_iff_getElem.mp hpair) i k (hlt.trans hk) hk hlt) hPk
    have hsplit : l.countP P = (l.take (k + 1)).countP P + (l.drop (k + 1)).countP P := by
      rw [← List.countP_append, List.take_append_drop]
    have hlen : (l.take (k + 1)).countP P = k + 1 := by
      rw [List.countP_eq_length.mpr (fun y hy ↦ decide_eq_true (htake y hy)),
        List.length_take_of_le hk]
    omega
  · intro hlt
    by_contra hnot
    have hdrop : ∀ y ∈ l.drop k, ¬ P y := fun y hy ↦ by
      rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
      rw [List.getElem_drop]
      have hki : k + i < l.length := by rw [List.length_drop] at hi; omega
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simpa using hnot
      · exact fun hyP ↦ hnot (hP ((List.pairwise_iff_getElem.mp hpair) k (k + i) hk hki
          (Nat.lt_add_of_pos_right hipos)) hyP)
    have hsplit : l.countP P = (l.take k).countP P + (l.drop k).countP P := by
      rw [← List.countP_append, List.take_append_drop]
    have hzero : (l.drop k).countP P = 0 :=
      List.countP_eq_zero.mpr fun y hy ↦ by simpa using hdrop y hy
    have hle : (l.take k).countP P ≤ k :=
      (List.countP_le_length).trans_eq (List.length_take_of_le hk.le)
    omega

/-- Superlevel counting characterization: when `(j : ℕ) ≤ s.card`, `x ≤ descOrderStat s j` holds
if and only if at least `j` elements of `s` are at least `x`. -/
theorem le_descOrderStat_iff {s : Multiset ℝ} {j : ℕ+} (hj : (j : ℕ) ≤ s.card) (x : ℝ) :
    x ≤ descOrderStat s j ↔ (j : ℕ) ≤ s.countP (x ≤ ·) := by
  classical
  have hk : (j : ℕ) - 1 < (s.sort (· ≥ ·)).length := by
    rw [Multiset.length_sort]; have := j.pos; omega
  rw [descOrderStat_eq_getElem hj, le_getElem_sort_iff (x ≤ ·) (fun hab hxa ↦ hxa.trans hab) hk]
  have := j.pos; omega

/-- Strict superlevel counting characterization: when `(j : ℕ) ≤ s.card`, `x < descOrderStat s j`
holds if and only if at least `j` elements of `s` strictly exceed `x`. -/
theorem lt_descOrderStat_iff {s : Multiset ℝ} {j : ℕ+} (hj : (j : ℕ) ≤ s.card) (x : ℝ) :
    x < descOrderStat s j ↔ (j : ℕ) ≤ s.countP (x < ·) := by
  classical
  have hk : (j : ℕ) - 1 < (s.sort (· ≥ ·)).length := by
    rw [Multiset.length_sort]; have := j.pos; omega
  rw [descOrderStat_eq_getElem hj, le_getElem_sort_iff (x < ·) (fun hab hxa ↦ hxa.trans_le hab) hk]
  have := j.pos; omega

/-- Monotone index decay of `descOrderStat` within `1..s.card`: if `j₁ ≤ j₂ ≤ s.card`, then
`descOrderStat s j₂ ≤ descOrderStat s j₁`. -/
theorem descOrderStat_antitone_of_le_card {s : Multiset ℝ} {j₁ j₂ : ℕ+}
    (hj₂ : (j₂ : ℕ) ≤ s.card) (h : j₁ ≤ j₂) : descOrderStat s j₂ ≤ descOrderStat s j₁ := by
  rw [le_descOrderStat_iff (le_trans h hj₂)]
  exact le_trans h ((le_descOrderStat_iff hj₂ _).mp le_rfl)

/-- For a multiset of nonnegative reals, `descOrderStat s` is antitone across all `j : ℕ+`. -/
theorem descOrderStat_antitone {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x)
    {j₁ j₂ : ℕ+} (h : j₁ ≤ j₂) : descOrderStat s j₂ ≤ descOrderStat s j₁ := by
  by_cases hj₂ : (j₂ : ℕ) ≤ s.card
  · exact descOrderStat_antitone_of_le_card hj₂ h
  · rw [descOrderStat_eq_zero_of_card_lt (lt_of_not_ge hj₂)]; exact descOrderStat_nonneg hs j₁

/-- Strict positivity of `descOrderStat s 1`: `0 < descOrderStat s 1` iff `s` has a positive
element. -/
theorem pos_descOrderStat_one_iff {s : Multiset ℝ} :
    0 < descOrderStat s 1 ↔ ∃ x ∈ s, 0 < x := by
  by_cases hs : s = 0
  · subst hs; simp
  · have h1 : ((1 : ℕ+) : ℕ) ≤ s.card := by
      simpa using Nat.succ_le_of_lt (Multiset.card_pos.mpr hs)
    rw [lt_descOrderStat_iff h1, PNat.val_ofNat, Nat.one_le_iff_ne_zero, ne_eq,
      Multiset.countP_eq_zero]
    push Not; rfl

/-- Every member of `s` is at most `descOrderStat s 1`. -/
theorem le_descOrderStat_one_of_mem {s : Multiset ℝ} {x : ℝ} (hx : x ∈ s) :
    x ≤ descOrderStat s 1 := by
  have h1 : ((1 : ℕ+) : ℕ) ≤ s.card :=
    Nat.succ_le_of_lt (Multiset.card_pos.mpr fun h0 ↦ by simp [h0] at hx)
  rw [le_descOrderStat_iff h1, PNat.val_ofNat, Nat.one_le_iff_ne_zero, ne_eq,
    Multiset.countP_eq_zero]
  push Not; exact ⟨x, hx, le_rfl⟩

/-- Every nonempty multiset `s` attains `descOrderStat s 1` at some `x ∈ s`. -/
theorem exists_mem_eq_descOrderStat_one {s : Multiset ℝ} (hs : s ≠ 0) :
    ∃ x ∈ s, x = descOrderStat s 1 :=
  ⟨descOrderStat s 1, descOrderStat_mem (j := 1) (Nat.succ_le_of_lt (Multiset.card_pos.mpr hs)),
    rfl⟩

/-- For any nonempty multiset `s`, `descOrderStat s 1` equals `s.toFinset.max'`. -/
theorem descOrderStat_one_eq_max' {s : Multiset ℝ} [DecidableEq ℝ] (hs : s ≠ 0) :
    descOrderStat s 1 = s.toFinset.max' (Multiset.toFinset_nonempty.mpr hs) :=
  le_antisymm
    (Finset.le_max' _ _ (Multiset.mem_toFinset.mpr
      (descOrderStat_mem (j := 1) (Nat.succ_le_of_lt (Multiset.card_pos.mpr hs)))))
    (Finset.max'_le _ _ _ fun _ hx ↦ le_descOrderStat_one_of_mem (Multiset.mem_toFinset.mp hx))

/-- On any nonempty finite type `ι`, `descOrderStat (Finset.univ.val.map f) 1` equals
`Finset.univ.sup' Finset.univ_nonempty f`. -/
theorem descOrderStat_map_one_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    descOrderStat (Finset.univ.val.map f) 1 = Finset.univ.sup' Finset.univ_nonempty f := by
  classical
  have hs : Finset.univ.val.map f ≠ 0 := fun h0 ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hmem : f i₀ ∈ Finset.univ.val.map f := Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩
    simp [h0] at hmem
  rw [descOrderStat_one_eq_max' hs]
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
    ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ Finset.le_max' _ _ (Multiset.mem_toFinset.mpr
      (Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
  rcases Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx) with ⟨i, _, rfl⟩
  exact Finset.le_sup' f (Finset.mem_univ i)

/-- **Variational max-min formula for order statistics**: for `f : ι → ℝ` on a finite type `ι`
and `1 ≤ j ≤ Fintype.card ι`, `descOrderStat (Finset.univ.val.map f) j` equals the maximum over
all `j`-element subsets `S ⊆ Finset.univ` of `S.inf' _ f`. -/
theorem descOrderStat_map_eq_sup'_inf' {ι : Type*} [Fintype ι] (f : ι → ℝ) {j : ℕ+}
    (hj : (j : ℕ) ≤ Fintype.card ι) :
    descOrderStat (Finset.univ.val.map f) j =
      ((Finset.univ : Finset ι).powersetCard (j : ℕ)).attach.sup'
        (Finset.attach_nonempty_iff.mpr
          (Finset.powersetCard_nonempty.mpr (by simpa using hj)))
        fun S ↦ S.1.inf'
          (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.2).2]; exact j.pos)) f := by
  classical
  refine eq_of_forall_le_iff fun x ↦ ?_
  rw [le_descOrderStat_iff (by simpa using hj), Multiset.countP_map]
  have hfilter : (Finset.univ.val.filter fun i : ι ↦ x ≤ f i).card =
      (Finset.univ.filter fun i : ι ↦ x ≤ f i).card := rfl
  rw [hfilter, Finset.le_sup'_iff]
  constructor
  · intro hcard
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩, Finset.mem_attach _ _,
      (Finset.le_inf'_iff _ _).mpr fun i hi ↦ (Finset.mem_filter.mp (hSsub hi)).2⟩
  · rintro ⟨S, -, hSle⟩
    rw [Finset.le_inf'_iff] at hSle
    rw [← (Finset.mem_powersetCard.mp S.2).2]
    exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSle i hi⟩

private lemma countP_le_countP_of_mem {α : Type*} (s : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ s, p x → q x) :
    s.countP p ≤ s.countP q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.countP_cons]
    have ha : (if p a then 1 else 0) ≤ if q a then 1 else 0 := by
      split_ifs with hp hq
      · exact le_rfl
      · exact absurd (h a (Multiset.mem_cons_self a s) hp) hq
      · exact Nat.zero_le _
      · exact le_rfl
    exact add_le_add (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)) ha

/-- Pointwise perturbation bound for descending order statistics on a multiset: if
`|f x - g x| ≤ C` (`0 ≤ C`) for all `x ∈ s`, then
`|descOrderStat (s.map f) j - descOrderStat (s.map g) j| ≤ C`. -/
theorem abs_descOrderStat_sub_le {α : Type*} (s : Multiset α) (f g : α → ℝ) (j : ℕ+)
    {C : ℝ} (hC : 0 ≤ C) (hfg : ∀ x ∈ s, |f x - g x| ≤ C) :
    |descOrderStat (s.map f) j - descOrderStat (s.map g) j| ≤ C := by
  classical
  by_cases hj : (j : ℕ) ≤ s.card
  · have hstep : ∀ (u v : α → ℝ), (∀ x ∈ s, u x - v x ≤ C) →
        descOrderStat (s.map u) j - C ≤ descOrderStat (s.map v) j := by
      intro u v huv
      rw [le_descOrderStat_iff (by simpa using hj), Multiset.countP_map,
        ← Multiset.countP_eq_card_filter]
      have hle : (j : ℕ) ≤ s.countP (fun x ↦ descOrderStat (s.map u) j ≤ u x) := by
        rw [Multiset.countP_eq_card_filter, ← Multiset.countP_map]
        exact (le_descOrderStat_iff (by simpa using hj) _).mp le_rfl
      exact hle.trans (countP_le_countP_of_mem s _ _ fun x hx hux ↦ by linarith [huv x hx])
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hstep f g fun x hx ↦ (abs_sub_le_iff.mp (hfg x hx)).1],
      by linarith [hstep g f fun x hx ↦ (abs_sub_le_iff.mp (hfg x hx)).2]⟩
  · rw [descOrderStat_eq_zero_of_card_lt (by simpa using lt_of_not_ge hj),
      descOrderStat_eq_zero_of_card_lt (by simpa using lt_of_not_ge hj), sub_self, abs_zero]
    exact hC

/-- Perturbation bound for descending order statistics of finite families `f g : ι → ℝ`. -/
theorem abs_descOrderStat_map_sub_le {ι : Type*} [Fintype ι] (f g : ι → ℝ) (j : ℕ+)
    {C : ℝ} (hC : 0 ≤ C) (hfg : ∀ i, |f i - g i| ≤ C) :
    |descOrderStat (Finset.univ.val.map f) j - descOrderStat (Finset.univ.val.map g) j| ≤ C :=
  abs_descOrderStat_sub_le Finset.univ.val f g j hC fun i _ ↦ hfg i

/-- Uniform-norm perturbation bound for descending order statistics on a nonempty finite type. -/
theorem abs_descOrderStat_map_sub_le_sup' {ι : Type*} [Fintype ι] [Nonempty ι]
    (f g : ι → ℝ) (j : ℕ+) :
    |descOrderStat (Finset.univ.val.map f) j - descOrderStat (Finset.univ.val.map g) j| ≤
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ |f i - g i| := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hC : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ |f i - g i| :=
    (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |f i - g i|) (Finset.mem_univ i₀))
  exact abs_descOrderStat_map_sub_le f g j hC fun i ↦
    Finset.le_sup' (fun k ↦ |f k - g k|) (Finset.mem_univ i)

/-- Padding a multiset of nonnegative reals with `k` copies of `0` leaves every descending order
statistic unchanged. -/
theorem descOrderStat_add_replicate_zero {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) (k : ℕ)
    (j : ℕ+) : descOrderStat (s + Multiset.replicate k 0) j = descOrderStat s j := by
  classical
  have hsort_rep : (Multiset.replicate k (0 : ℝ)).sort (· ≥ ·) = List.replicate k 0 := by
    symm; rw [Multiset.eq_sort_iff]
    exact ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), Multiset.coe_replicate k (0 : ℝ)⟩
  have hsort_add : (s + Multiset.replicate k 0).sort (· ≥ ·) =
      s.sort (· ≥ ·) ++ (Multiset.replicate k (0 : ℝ)).sort (· ≥ ·) :=
    Multiset.sort_add (· ≥ ·) fun a ha b hb ↦ by
      rw [Multiset.mem_replicate] at hb; exact hb.2 ▸ hs a ha
  rw [descOrderStat_def, descOrderStat_def, hsort_add, hsort_rep]
  set m : ℕ := (j : ℕ) - 1
  set l : List ℝ := s.sort (· ≥ ·)
  by_cases hm : m < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [hm.trans_le (Nat.le_add_right _ _)]),
      List.getD_eq_getElem _ _ hm, List.getElem_append_left hm]
  · rw [List.getD_eq_default _ _ (not_lt.mp hm)]
    by_cases hm2 : m < (l ++ List.replicate k (0 : ℝ)).length
    · rw [List.getD_eq_getElem _ _ hm2, List.getElem_append_right (not_lt.mp hm),
        List.getElem_replicate]
    · rw [List.getD_eq_default _ _ (not_lt.mp hm2)]

private lemma list_erase_eq_eraseIdx_idxOf {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    l.erase a = l.eraseIdx (l.idxOf a) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = a
    · subst hx; simp
    · simp only [List.erase_cons, beq_false_of_ne hx, ih]
      rw [List.idxOf_cons_ne xs hx, List.eraseIdx_cons_succ]; simp

private lemma list_eraseIdx_getD {l : List ℝ} {idx m : ℕ} (hidx : idx < l.length) :
    (l.eraseIdx idx).getD m 0 = if m < idx then l.getD m 0 else l.getD (m + 1) 0 := by
  split_ifs with hm
  · have hm' : m < (l.eraseIdx idx).length := by rw [List.length_eraseIdx_of_lt hidx]; omega
    rw [List.getD_eq_getElem _ _ hm', List.getD_eq_getElem _ _ (hm.trans hidx),
      List.getElem_eraseIdx_of_lt hm' hm]
  · have hge : idx ≤ m := not_lt.mp hm
    by_cases hm1 : m + 1 < l.length
    · have hm' : m < (l.eraseIdx idx).length := by rw [List.length_eraseIdx_of_lt hidx]; omega
      rw [List.getD_eq_getElem _ _ hm', List.getD_eq_getElem _ _ hm1,
        List.getElem_eraseIdx_of_ge hm' hge]
    · have hm' : (l.eraseIdx idx).length ≤ m := by rw [List.length_eraseIdx_of_lt hidx]; omega
      rw [List.getD_eq_default _ _ hm', List.getD_eq_default _ _ (not_lt.mp hm1)]

private lemma idxOf_le_of_getElem_eq {α : Type*} [DecidableEq α] {l : List α} {a : α}
    {i : ℕ} (hi : i < l.length) (h : l[i] = a) : l.idxOf a ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp_all
    | succ m =>
      by_cases hx : x = a
      · subst hx; simp
      · rw [List.idxOf_cons_ne xs hx]; exact Nat.succ_le_succ (ih (by simpa using hi) h)

/-- Erasing one occurrence of `a` commutes with sorting in descending order. -/
theorem sort_erase_eq (s : Multiset ℝ) (a : ℝ) [DecidableEq ℝ]
    [DecidableRel (· ≥ · : ℝ → ℝ → Prop)] :
    (s.erase a).sort (· ≥ ·) = (s.sort (· ≥ ·)).erase a := by
  symm; rw [Multiset.eq_sort_iff]
  refine ⟨(Multiset.pairwise_sort s (· ≥ ·)).sublist List.erase_sublist, ?_⟩
  rw [← Multiset.coe_erase, Multiset.sort_eq]

/-- Peeling formula for `descOrderStat`: removing one occurrence of `a ∈ s` drops the element at
position `idx := (s.sort (· ≥ ·)).idxOf a` and shifts all subsequent entries left by `1`. -/
theorem descOrderStat_erase {s : Multiset ℝ} {a : ℝ} [DecidableEq ℝ]
    [DecidableRel (· ≥ · : ℝ → ℝ → Prop)] (ha : a ∈ s) (j : ℕ+) :
    descOrderStat (s.erase a) j =
      if (j : ℕ) ≤ (s.sort (· ≥ ·)).idxOf a then descOrderStat s j
      else descOrderStat s (j + 1) := by
  rw [descOrderStat_def, sort_erase_eq s a, list_erase_eq_eraseIdx_idxOf]
  have hidx : (s.sort (· ≥ ·)).idxOf a < (s.sort (· ≥ ·)).length :=
    List.idxOf_lt_length_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr ha)
  rw [list_eraseIdx_getD hidx, descOrderStat_def, descOrderStat_def]
  have hjpos : 0 < (j : ℕ) := j.pos
  have hlt : (j : ℕ) - 1 < (s.sort (· ≥ ·)).idxOf a ↔ (j : ℕ) ≤ (s.sort (· ≥ ·)).idxOf a := by
    omega
  simp only [hlt, PNat.add_coe, PNat.val_ofNat, Nat.sub_add_cancel hjpos, Nat.add_sub_cancel]

/-- Two multisets containing `a` with identical `descOrderStat` sequences have the same index of
first occurrence of `a` in their descending sortings. -/
theorem idxOf_sort_eq_of_descOrderStat_eq {s₁ s₂ : Multiset ℝ} {a : ℝ} [DecidableEq ℝ]
    [DecidableRel (· ≥ · : ℝ → ℝ → Prop)] (h₁ : a ∈ s₁) (h₂ : a ∈ s₂)
    (h : ∀ j : ℕ+, descOrderStat s₁ j = descOrderStat s₂ j) :
    (s₁.sort (· ≥ ·)).idxOf a = (s₂.sort (· ≥ ·)).idxOf a := by
  have helper : ∀ (u₁ u₂ : Multiset ℝ), a ∈ u₁ → a ∈ u₂ →
      (∀ j : ℕ+, descOrderStat u₁ j = descOrderStat u₂ j) →
      (u₁.sort (· ≥ ·)).idxOf a ≤ (u₂.sort (· ≥ ·)).idxOf a := by
    intro u₁ u₂ hu₁ hu₂ hu
    by_contra hlt; push Not at hlt
    set i₂ := (u₂.sort (· ≥ ·)).idxOf a
    let k : ℕ+ := ⟨i₂ + 1, Nat.succ_pos i₂⟩
    have hi₂_len : i₂ < (u₂.sort (· ≥ ·)).length :=
      List.idxOf_lt_length_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hu₂)
    have hk₂_card : (k : ℕ) ≤ u₂.card := by rwa [← Multiset.length_sort (· ≥ ·) (s := u₂)]
    have hk₁_card : (k : ℕ) ≤ u₁.card := by
      have hi₁_len := List.idxOf_lt_length_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hu₁)
      rw [Multiset.length_sort] at hi₁_len; change i₂ + 1 ≤ u₁.card; omega
    have hne₁ : descOrderStat u₁ k ≠ a := by
      rw [descOrderStat_eq_getElem hk₁_card]
      intro heq
      have hle := idxOf_le_of_getElem_eq (by rw [Multiset.length_sort]; exact hk₁_card) heq
      change i₂ < (u₁.sort (· ≥ ·)).idxOf a at hlt
      change (u₁.sort (· ≥ ·)).idxOf a ≤ i₂ at hle
      omega
    exact hne₁ ((hu k).trans (by
      rw [descOrderStat_eq_getElem hk₂_card]; exact List.getElem_idxOf hi₂_len))
  exact le_antisymm (helper s₁ s₂ h₁ h₂ h) (helper s₂ s₁ h₂ h₁ fun j ↦ (h j).symm)

/-- Equal descending order statistics are preserved upon erasing a common element `a`. -/
theorem descOrderStat_erase_eq_of_eq {s₁ s₂ : Multiset ℝ} {a : ℝ} [DecidableEq ℝ]
    (h₁ : a ∈ s₁) (h₂ : a ∈ s₂) (h : ∀ j : ℕ+, descOrderStat s₁ j = descOrderStat s₂ j)
    (j : ℕ+) :
    descOrderStat (s₁.erase a) j = descOrderStat (s₂.erase a) j := by
  classical
  rw [descOrderStat_erase h₁, descOrderStat_erase h₂, idxOf_sort_eq_of_descOrderStat_eq h₁ h₂ h,
    h j, h (j + 1)]

end DescendingOrderStatistics

/-! ### Persistence landscape embedding, support, injectivity, and scaling rigidity -/

namespace PersistenceDiagram

section LandscapeMap

/-- The $j$-th persistence landscape layer function $\lambda_j(D) \in C_c(\mathbb{R}, \mathbb{R})$
of a finite persistence diagram `D`. -/
@[expose] noncomputable def layerFun (D : PersistenceDiagram) (j : ℕ+) : C_c(ℝ, ℝ) where
  toFun t := descOrderStat (D.points.map fun p ↦ tentFun p t) j
  continuous_toFun := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun t s ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    refine abs_descOrderStat_sub_le D.points (fun p ↦ tentFun p t) (fun p ↦ tentFun p s) j
      (abs_nonneg (t - s)) fun p _ ↦ ?_
    simpa [Real.dist_eq] using (lipschitzWith_tentFun p).dist_le_mul t s
  hasCompactSupport' := by
    let R : ℝ := (D.points.map fun p ↦ max |p.1| |p.2|).sum
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun t ht ↦ ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    have hzero : ∀ p ∈ D.points, tentFun p t = 0 := fun p hp ↦ by
      have hleR : max |p.1| |p.2| ≤ R :=
        Multiset.single_le_sum (fun x hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨q, _, rfl⟩
          exact le_max_of_le_left (abs_nonneg q.1)) (max |p.1| |p.2|)
          (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)
      rcases ht with hlt | hgt
      · exact tentFun_eq_zero_of_le_fst (by linarith [(abs_le.mp ((le_max_left _ _).trans hleR)).1])
      · exact tentFun_eq_zero_of_snd_le
          (by linarith [(abs_le.mp ((le_max_right _ _).trans hleR)).2])
    refine le_antisymm (descOrderStat_le_of_forall_le le_rfl (fun x hx ↦ ?_) j)
      (descOrderStat_nonneg (fun x hx ↦ ?_) j)
    · rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩; exact (hzero p hp).le
    · rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩; exact tentFun_nonneg p t

/-- Definitional unfolding of `PersistenceDiagram.layerFun`. -/
theorem layerFun_def (D : PersistenceDiagram) (j : ℕ+) :
    (D.layerFun j : ℝ → ℝ) = fun t ↦ descOrderStat (D.points.map fun p ↦ tentFun p t) j := rfl

/-- Pointwise evaluation of `PersistenceDiagram.layerFun`. -/
@[simp, grind =]
theorem layerFun_apply (D : PersistenceDiagram) (j : ℕ+) (t : ℝ) :
    D.layerFun j t = descOrderStat (D.points.map fun p ↦ tentFun p t) j := rfl

/-- Layers beyond `D.card` vanish identically. -/
theorem layerFun_eq_zero_of_card_lt {D : PersistenceDiagram} {j : ℕ+}
    (hj : D.card < (j : ℕ)) : D.layerFun j = 0 := by
  ext t; rw [layerFun_apply, CompactlySupportedContinuousMap.zero_apply]
  exact descOrderStat_eq_zero_of_card_lt (by simpa [card_def] using hj)

/-- Each layer function `D.layerFun j` is `1`-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_layerFun (D : PersistenceDiagram) (j : ℕ+) :
    LipschitzWith 1 (D.layerFun j) := by
  refine LipschitzWith.of_dist_le_mul fun t s ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, layerFun_apply, layerFun_apply]
  refine abs_descOrderStat_sub_le D.points (fun p ↦ tentFun p t) (fun p ↦ tentFun p s) j
    (abs_nonneg (t - s)) fun p _ ↦ ?_
  simpa [Real.dist_eq] using (lipschitzWith_tentFun p).dist_le_mul t s

/-- The persistence landscape embedding $\varphi : \mathcal{D} \to \mathcal{L}_c$, sending a
finite persistence diagram `D` to its sequence of descending tent-value layers. -/
@[expose] noncomputable def landscape (D : PersistenceDiagram) : PersistenceLandscapeSpace :=
  PersistenceLandscapeSpace.ofFinsupp
    (Finsupp.onFinset
      ((Finset.range (D.card + 1)).image fun n : ℕ ↦ (⟨n + 1, Nat.succ_pos n⟩ : ℕ+))
      D.layerFun fun j hj ↦ Finset.mem_image.mpr ⟨(j : ℕ) - 1,
        Finset.mem_range.mpr (by
          have hle : (j : ℕ) ≤ D.card := not_lt.mp fun hlt ↦ hj (layerFun_eq_zero_of_card_lt hlt)
          omega),
        PNat.eq (by have := j.pos; dsimp; omega)⟩)

/-- Definitional unfolding of `PersistenceDiagram.landscape`. -/
theorem landscape_def (D : PersistenceDiagram) :
    D.landscape = PersistenceLandscapeSpace.ofFinsupp
      (Finsupp.onFinset
        ((Finset.range (D.card + 1)).image fun n : ℕ ↦ (⟨n + 1, Nat.succ_pos n⟩ : ℕ+))
        D.layerFun fun j hj ↦ Finset.mem_image.mpr ⟨(j : ℕ) - 1,
          Finset.mem_range.mpr (by
            have hle : (j : ℕ) ≤ D.card :=
              not_lt.mp fun hlt ↦ hj (layerFun_eq_zero_of_card_lt hlt)
            omega),
          PNat.eq (by have := j.pos; dsimp; omega)⟩) := rfl

/-- The $j$-th layer of `D.landscape` equals `D.layerFun j`. -/
theorem layer_landscape (D : PersistenceDiagram) (j : ℕ+) :
    D.landscape.layer j = D.layerFun j := by
  rw [landscape_def, PersistenceLandscapeSpace.layer_ofFinsupp, Finsupp.onFinset_apply]

/-- Pointwise evaluation of the $j$-th layer of `D.landscape`. -/
@[simp, grind =]
theorem landscape_layer_apply (D : PersistenceDiagram) (j : ℕ+) (t : ℝ) :
    D.landscape.layer j t = descOrderStat (D.points.map fun p ↦ tentFun p t) j := rfl

/-- Any layer of `D.landscape` with index strictly exceeding `D.card` vanishes identically. -/
theorem landscape_layer_eq_zero_of_card_lt {D : PersistenceDiagram} {j : ℕ+}
    (hj : D.card < (j : ℕ)) : D.landscape.layer j = 0 := by
  rw [layer_landscape]; exact layerFun_eq_zero_of_card_lt hj

/-- Every `D.landscape` lies in the persistence landscape cone `IsPersistenceLandscape`. -/
theorem isPersistenceLandscape_landscape (D : PersistenceDiagram) :
    IsPersistenceLandscape D.landscape := by
  rw [isPersistenceLandscape_iff]
  refine ⟨fun j t ↦ descOrderStat_nonneg (fun x hx ↦ ?_) j,
    fun j₁ j₂ h t ↦ descOrderStat_antitone (fun x hx ↦ ?_) h⟩
  · rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩; exact tentFun_nonneg p t
  · rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩; exact tentFun_nonneg p t

/-- Every layer `D.landscape.layer j` is `1`-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_landscape_layer (D : PersistenceDiagram) (j : ℕ+) :
    LipschitzWith 1 (D.landscape.layer j) := by
  rw [layer_landscape]; exact lipschitzWith_layerFun D j

/-- If every point of `D` lies in $[b, d] \times [b, d]$, then every layer `D.landscape.layer j`
vanishes outside `Set.Icc b d`. -/
theorem landscape_layer_eq_zero_of_forall_mem_Icc {D : PersistenceDiagram} {b d : ℝ}
    (hbd : ∀ p ∈ D, b ≤ p.1 ∧ p.2 ≤ d) (j : ℕ+) {t : ℝ} (ht : t ∉ Set.Icc b d) :
    D.landscape.layer j t = 0 := by
  rw [landscape_layer_apply]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  refine le_antisymm (descOrderStat_le_of_forall_le le_rfl (fun x hx ↦ ?_) j)
    (descOrderStat_nonneg (fun x hx ↦ ?_) j)
  · rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
    have hpbd := hbd p ((D.mem_iff).mpr hp)
    rcases ht with hlt | hgt
    · exact (tentFun_eq_zero_of_le_fst (hlt.le.trans hpbd.1)).le
    · exact (tentFun_eq_zero_of_snd_le (hpbd.2.trans hgt.le)).le
  · rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩; exact tentFun_nonneg p t

/-- For nonempty `D`, every layer `D.landscape.layer j` vanishes outside `[b_min, d_max]`, where
`b_min` and `d_max` are the minimum birth and maximum death times across `D`. -/
theorem landscape_layer_eq_zero_of_notMem_Icc {D : PersistenceDiagram} (hD : D.Nonempty)
    (j : ℕ+) {t : ℝ}
    (ht : t ∉ Set.Icc
      (Finset.univ.inf' ⟨⟨0, (D.card_pos_iff_nonempty).mpr hD⟩, Finset.mem_univ _⟩
        fun i ↦ (D.toFamily i).1)
      (Finset.univ.sup' ⟨⟨0, (D.card_pos_iff_nonempty).mpr hD⟩, Finset.mem_univ _⟩
        fun i ↦ (D.toFamily i).2)) :
    D.landscape.layer j t = 0 := by
  refine landscape_layer_eq_zero_of_forall_mem_Icc (fun p hp ↦ ?_) j ht
  obtain ⟨i, rfl⟩ := D.exists_mem_toFamily_eq hp
  exact ⟨Finset.inf'_le (fun k ↦ (D.toFamily k).1) (Finset.mem_univ i),
    Finset.le_sup' (fun k ↦ (D.toFamily k).2) (Finset.mem_univ i)⟩

/-- The persistence landscape of the empty diagram is `0`. -/
@[simp, grind =]
theorem landscape_empty : (∅ : PersistenceDiagram).landscape = 0 := by
  ext j t
  rw [landscape_layer_apply, empty_points, Multiset.map_zero, descOrderStat_zero,
    PersistenceLandscapeSpace.layer_zero, CompactlySupportedContinuousMap.zero_apply]

/-- Exact supremum-norm identity: `‖φ(D)‖_∞ = W_∞(D, ∅)`. -/
theorem supNorm_landscape_eq_bottleneckDist_empty (D : PersistenceDiagram) :
    D.landscape.supNorm = bottleneckDist D ∅ := by
  by_cases hD : D.Nonempty
  · apply le_antisymm
    · rw [PersistenceLandscapeSpace.supNorm_le_iff (bottleneckDist_nonneg D ∅)]
      intro j t
      rw [abs_of_nonneg ((isPersistenceLandscape_landscape D).1 j t), landscape_layer_apply]
      refine descOrderStat_le_of_forall_le (bottleneckDist_nonneg D ∅) (fun x hx ↦ ?_) j
      rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
      have hpD : p ∈ D := (D.mem_iff).mpr hp
      exact (tentFun_le_half_lifespan (D.fst_lt_snd_of_mem hpD).le t).trans
        (le_bottleneckDist_empty_right_of_mem hpD)
    · obtain ⟨p, hpD, hpb⟩ := exists_mem_eq_bottleneckDist_empty_right hD
      rw [← hpb, ← tentFun_midpoint (D.fst_lt_snd_of_mem hpD).le]
      have hle : tentFun p ((p.1 + p.2) / 2) ≤ D.landscape.layer 1 ((p.1 + p.2) / 2) := by
        rw [landscape_layer_apply]
        exact le_descOrderStat_one_of_mem (Multiset.mem_map.mpr ⟨p, (D.mem_iff).mp hpD, rfl⟩)
      exact hle.trans ((abs_of_nonneg ((isPersistenceLandscape_landscape D).1 1 _)) ▸
        D.landscape.abs_layer_le_supNorm 1 ((p.1 + p.2) / 2))
  · rw [not_not.mp ((D.nonempty_iff_ne_empty).not.mp hD), landscape_empty,
      PersistenceLandscapeSpace.supNorm_zero, bottleneckDist_self]

/-- Open-support membership characterization for the first layer `D.landscape.layer 1`. -/
theorem mem_support_landscape_one_iff (D : PersistenceDiagram) (t : ℝ) :
    0 < D.landscape.layer 1 t ↔ ∃ p ∈ D, p.1 < t ∧ t < p.2 := by
  rw [landscape_layer_apply, pos_descOrderStat_one_iff]
  constructor
  · rintro ⟨x, hx, hxpos⟩
    rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact ⟨p, (D.mem_iff).mpr hp, tentFun_pos_iff.mp hxpos⟩
  · rintro ⟨p, hp, hpt⟩
    exact ⟨tentFun p t, Multiset.mem_map.mpr ⟨p, (D.mem_iff).mp hp, rfl⟩,
      tentFun_pos_iff.mpr hpt⟩

/-- Open support of `D.landscape.layer 1` equals the union of open birth-death intervals
$\bigcup_{(b, d) \in D} (b, d)$. -/
theorem setOf_pos_landscape_layer_one (D : PersistenceDiagram) :
    {t : ℝ | 0 < D.landscape.layer 1 t} = ⋃ p ∈ D, Set.Ioo p.1 p.2 := by
  ext t; simp only [Set.mem_ofPred_eq, mem_support_landscape_one_iff, Set.mem_iUnion, Set.mem_Ioo,
    exists_prop]

/-- Function support of `D.landscape.layer 1` equals $\bigcup_{(b, d) \in D} (b, d)$. -/
theorem support_landscape_layer_one_eq (D : PersistenceDiagram) :
    Function.support (D.landscape.layer 1) = ⋃ p ∈ D, Set.Ioo p.1 p.2 := by
  rw [← setOf_pos_landscape_layer_one]
  ext t; simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq]
  have hnn : 0 ≤ D.landscape.layer 1 t := (isPersistenceLandscape_landscape D).1 1 t
  exact ⟨fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne), ne_of_gt⟩

/-- The support of every higher layer `D.landscape.layer j` is contained in the support of the
first layer `D.landscape.layer 1`. -/
theorem support_landscape_layer_subset (D : PersistenceDiagram) (j : ℕ+) :
    Function.support (D.landscape.layer j) ⊆ Function.support (D.landscape.layer 1) := by
  intro t ht h1
  rw [Function.mem_support] at ht
  have hcone := isPersistenceLandscape_landscape D
  exact ht (le_antisymm (h1 ▸ hcone.2 1 j one_le t) (hcone.1 j t))

/-- `D.landscape = 0` holds if and only if `D = ∅`. -/
@[simp, grind =]
theorem landscape_eq_zero_iff {D : PersistenceDiagram} : D.landscape = 0 ↔ D = ∅ := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact landscape_empty⟩
  by_contra hne
  obtain ⟨p, hp⟩ := (D.nonempty_iff_exists_mem).mp ((D.nonempty_iff_ne_empty).mpr hne)
  have hlt := D.fst_lt_snd_of_mem hp
  have hpos : 0 < D.landscape.layer 1 ((p.1 + p.2) / 2) :=
    (mem_support_landscape_one_iff D _).mpr ⟨p, hp, by linarith, by linarith⟩
  rw [h, PersistenceLandscapeSpace.layer_zero, CompactlySupportedContinuousMap.zero_apply] at hpos
  exact lt_irrefl 0 hpos

/-- `‖D.landscape‖ = 0` holds if and only if `D = ∅`. -/
theorem norm_landscape_eq_zero_iff {D : PersistenceDiagram} : ‖D.landscape‖ = 0 ↔ D = ∅ :=
  norm_eq_zero.trans landscape_eq_zero_iff

/-- `0 < ‖D.landscape‖` holds if and only if `D.Nonempty`. -/
theorem norm_landscape_pos_iff {D : PersistenceDiagram} : 0 < ‖D.landscape‖ ↔ D.Nonempty :=
  norm_pos_iff.trans ((not_congr landscape_eq_zero_iff).trans (D.nonempty_iff_ne_empty).symm)

private lemma exists_mem_erase_eq_landscape_of_landscape_eq {D₁ D₂ : PersistenceDiagram}
    (h₁ : D₁.Nonempty) (h : D₁.landscape = D₂.landscape) :
    ∃ p : ℝ × ℝ, p ∈ D₁.points ∧ p ∈ D₂.points ∧
      (⟨D₁.points.erase p, fun q hq ↦ D₁.lt_of_mem q (Multiset.mem_of_mem_erase hq)⟩ :
        PersistenceDiagram).landscape =
      (⟨D₂.points.erase p, fun q hq ↦ D₂.lt_of_mem q (Multiset.mem_of_mem_erase hq)⟩ :
        PersistenceDiagram).landscape := by
  classical
  have h₂ : D₂.Nonempty := by
    by_contra hnot
    have hE₂ : D₂ = ∅ := not_not.mp ((D₂.nonempty_iff_ne_empty).not.mp hnot)
    rw [hE₂, landscape_empty, landscape_eq_zero_iff] at h
    exact (D₁.nonempty_iff_ne_empty).mp h₁ h
  obtain ⟨p, hp₁D, hpb⟩ := exists_mem_eq_bottleneckDist_empty_right h₁
  let hsup : ℝ := D₁.landscape.supNorm
  have hh_eq₁ : (p.2 - p.1) / 2 = hsup :=
    hpb.trans (supNorm_landscape_eq_bottleneckDist_empty D₁).symm
  have hh_eq₂ : bottleneckDist D₂ ∅ = hsup := by
    rw [← supNorm_landscape_eq_bottleneckDist_empty D₂, ← h]
  have hsup_pos : 0 < hsup := by rw [← hh_eq₁]; linarith [D₁.fst_lt_snd_of_mem hp₁D]
  let t₀ : ℝ := (p.1 + p.2) / 2
  have ht₀_layer₁ : D₁.landscape.layer 1 t₀ = hsup := by
    refine le_antisymm ((abs_of_nonneg ((isPersistenceLandscape_landscape D₁).1 1 t₀)) ▸
      D₁.landscape.abs_layer_le_supNorm 1 t₀) ?_
    rw [← hh_eq₁, ← tentFun_midpoint (D₁.fst_lt_snd_of_mem hp₁D).le, landscape_layer_apply]
    exact le_descOrderStat_one_of_mem (Multiset.mem_map.mpr ⟨p, (D₁.mem_iff).mp hp₁D, rfl⟩)
  have hy_mem : hsup ∈ D₂.points.map (fun q ↦ tentFun q t₀) := by
    rw [← ht₀_layer₁, h, landscape_layer_apply]
    exact descOrderStat_mem (j := 1) (Nat.succ_le_of_lt (Multiset.card_pos.mpr
      fun h0 ↦ (D₂.nonempty_def).mp h₂ (Multiset.map_eq_zero.mp h0)))
  rcases Multiset.mem_map.mp hy_mem with ⟨q, hq₂, hqt⟩
  have hq_upper : (q.2 - q.1) / 2 ≤ hsup :=
    hh_eq₂ ▸ le_bottleneckDist_empty_right_of_mem ((D₂.mem_iff).mpr hq₂)
  have hq_pos : 0 < tentFun q t₀ := by rw [hqt]; exact hsup_pos
  have hq_min : min (t₀ - q.1) (q.2 - t₀) = hsup := by
    have hmin_pos : 0 < min (t₀ - q.1) (q.2 - t₀) := by
      rw [lt_min_iff, sub_pos, sub_pos]; exact tentFun_pos_iff.mp hq_pos
    rw [← max_eq_right hmin_pos.le, ← tentFun_apply q t₀, hqt]
  have hqp : q = p := by
    have hle1 : hsup ≤ t₀ - q.1 := hq_min ▸ min_le_left _ _
    have hle2 : hsup ≤ q.2 - t₀ := hq_min ▸ min_le_right _ _
    ext <;> dsimp [t₀] at hle1 hle2 <;> linarith [hh_eq₁, hq_upper]
  have hp₁ : p ∈ D₁.points := (D₁.mem_iff).mp hp₁D
  have hp₂ : p ∈ D₂.points := hqp ▸ hq₂
  have hmap_erase : ∀ (D : PersistenceDiagram) (_ : p ∈ D.points) (t : ℝ),
      (D.points.erase p).map (fun r ↦ tentFun r t) =
        (D.points.map fun r ↦ tentFun r t).erase (tentFun p t) := fun D hpD t ↦ by
    conv_rhs => rw [← Multiset.cons_erase hpD]
    rw [Multiset.map_cons, Multiset.erase_cons_head]
  refine ⟨p, hp₁, hp₂, ?_⟩
  ext j t
  rw [landscape_layer_apply, landscape_layer_apply, hmap_erase D₁ hp₁ t, hmap_erase D₂ hp₂ t]
  refine descOrderStat_erase_eq_of_eq (Multiset.mem_map.mpr ⟨p, hp₁, rfl⟩)
    (Multiset.mem_map.mpr ⟨p, hp₂, rfl⟩) (fun k ↦ ?_) j
  rw [← landscape_layer_apply D₁ k t, ← landscape_layer_apply D₂ k t, h]

/-- **Injectivity of the persistence landscape map**:
$\varphi(D_1) = \varphi(D_2) \implies D_1 = D_2$, proved by strong induction peeling
maximum-lifespan intervals. -/
theorem landscape_injective : Function.Injective PersistenceDiagram.landscape := by
  have haux : ∀ n : ℕ, ∀ D₁ D₂ : PersistenceDiagram,
      D₁.card = n → D₁.landscape = D₂.landscape → D₁ = D₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D₁ D₂ hcard h
      cases n with
      | zero =>
        have hE₁ : D₁ = ∅ := D₁.card_eq_zero_iff.mp hcard
        rw [hE₁, landscape_empty, eq_comm, landscape_eq_zero_iff] at h
        exact hE₁.trans h.symm
      | succ m =>
        have h₁ : D₁.Nonempty := (D₁.card_pos_iff_nonempty).mp (by omega)
        obtain ⟨p, hp₁, hp₂, hpeel⟩ := exists_mem_erase_eq_landscape_of_landscape_eq h₁ h
        let D₁' : PersistenceDiagram :=
          ⟨D₁.points.erase p, fun q hq ↦ D₁.lt_of_mem q (Multiset.mem_of_mem_erase hq)⟩
        let D₂' : PersistenceDiagram :=
          ⟨D₂.points.erase p, fun q hq ↦ D₂.lt_of_mem q (Multiset.mem_of_mem_erase hq)⟩
        have hcard' : D₁'.card = m := by
          change (D₁.points.erase p).card = m
          rw [Multiset.card_erase_of_mem hp₁, ← D₁.card_def, hcard]; simp
        have hpts : D₁'.points = D₂'.points :=
          congrArg PersistenceDiagram.points (ih m (Nat.lt_succ_self m) D₁' D₂' hcard' hpeel)
        apply PersistenceDiagram.ext
        rw [← Multiset.cons_erase hp₁, ← Multiset.cons_erase hp₂]
        exact congrArg (p ::ₘ ·) hpts
  exact fun D₁ D₂ h ↦ haux D₁.card D₁ D₂ rfl h

/-- Characterization of equality of persistence landscapes: `D₁.landscape = D₂.landscape ↔ D₁ = D₂`.
-/
theorem landscape_eq_iff {D₁ D₂ : PersistenceDiagram} :
    D₁.landscape = D₂.landscape ↔ D₁ = D₂ := landscape_injective.eq_iff

private lemma min_fst_le_of_supp_subset {A B : PersistenceDiagram} [DecidableEq (ℝ × ℝ)]
    (hneA : A.points.toFinset.Nonempty) (hneB : B.points.toFinset.Nonempty)
    (hAB : ∀ t : ℝ, (∃ p ∈ A, p.1 < t ∧ t < p.2) → (∃ q ∈ B, q.1 < t ∧ t < q.2)) :
    B.points.toFinset.inf' hneB Prod.fst ≤ A.points.toFinset.inf' hneA Prod.fst := by
  by_contra hlt; push Not at hlt
  obtain ⟨p, hp_mem, hp_fst⟩ := Finset.exists_mem_eq_inf' hneA Prod.fst
  have hpA : p ∈ A := (A.mem_iff).mpr (Multiset.mem_toFinset.mp hp_mem)
  let t : ℝ := (p.1 + min p.2 (B.points.toFinset.inf' hneB Prod.fst)) / 2
  have hlt_min : p.1 < min p.2 (B.points.toFinset.inf' hneB Prod.fst) :=
    lt_min (A.fst_lt_snd_of_mem hpA) (hp_fst ▸ hlt)
  obtain ⟨q, hqB, _, _⟩ := hAB t ⟨p, hpA, by dsimp [t]; linarith,
    by dsimp [t]; linarith [min_le_left p.2 (B.points.toFinset.inf' hneB Prod.fst)]⟩
  have hle_q : B.points.toFinset.inf' hneB Prod.fst ≤ q.1 :=
    Finset.inf'_le Prod.fst (Multiset.mem_toFinset.mpr ((B.mem_iff).mp hqB))
  have ht_lt : t < B.points.toFinset.inf' hneB Prod.fst := by
    dsimp [t]; linarith [min_le_right p.2 (B.points.toFinset.inf' hneB Prod.fst)]
  linarith

/-- **Slope-$1$ scaling rigidity**: if `D₁` is nonempty, `0 < α`, and
`D₂.landscape = α • D₁.landscape`, then `α = 1` and `D₁ = D₂`. -/
theorem eq_one_of_landscape_eq_smul {D₁ D₂ : PersistenceDiagram} {α : ℝ}
    (h₁ : D₁.Nonempty) (hα : 0 < α) (h : D₂.landscape = α • D₁.landscape) :
    α = 1 ∧ D₁ = D₂ := by
  classical
  have h₂ : D₂.Nonempty := by
    by_contra hnot
    have hE₂ : D₂ = ∅ := not_not.mp ((D₂.nonempty_iff_ne_empty).not.mp hnot)
    rw [hE₂, landscape_empty, eq_comm, smul_eq_zero] at h
    rcases h with rfl | h0
    · exact lt_irrefl 0 hα
    · exact (D₁.nonempty_iff_ne_empty).mp h₁ (landscape_eq_zero_iff.mp h0)
  have hsupp_eq : ∀ t : ℝ, (∃ p ∈ D₁, p.1 < t ∧ t < p.2) ↔ (∃ q ∈ D₂, q.1 < t ∧ t < q.2) := by
    intro t
    rw [← mem_support_landscape_one_iff D₁ t, ← mem_support_landscape_one_iff D₂ t, h,
      PersistenceLandscapeSpace.layer_smul, CompactlySupportedContinuousMap.smul_apply,
      smul_eq_mul, mul_pos_iff_of_pos_left hα]
  have hne₁ : D₁.points.toFinset.Nonempty :=
    Multiset.toFinset_nonempty.mpr ((D₁.nonempty_def).mp h₁)
  have hne₂ : D₂.points.toFinset.Nonempty :=
    Multiset.toFinset_nonempty.mpr ((D₂.nonempty_def).mp h₂)
  let b₀ : ℝ := D₁.points.toFinset.inf' hne₁ Prod.fst
  have hb₀_eq : b₀ = D₂.points.toFinset.inf' hne₂ Prod.fst := le_antisymm
    (min_fst_le_of_supp_subset hne₂ hne₁ fun t ht ↦ (hsupp_eq t).mpr ht)
    (min_fst_le_of_supp_subset hne₁ hne₂ fun t ht ↦ (hsupp_eq t).mp ht)
  let S : Finset (ℝ × ℝ) := D₁.points.toFinset ∪ D₂.points.toFinset
  have hS : S.Nonempty := hne₁.mono Finset.subset_union_left
  have hS_bd : ∀ p ∈ S, b₀ ≤ p.1 ∧ p.1 < p.2 := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · exact ⟨Finset.inf'_le Prod.fst hp₁,
        D₁.fst_lt_snd_of_mem ((D₁.mem_iff).mpr (Multiset.mem_toFinset.mp hp₁))⟩
    · refine ⟨?_, D₂.fst_lt_snd_of_mem ((D₂.mem_iff).mpr (Multiset.mem_toFinset.mp hp₂))⟩
      rw [show b₀ = D₂.points.toFinset.inf' hne₂ Prod.fst from hb₀_eq]
      exact Finset.inf'_le Prod.fst hp₂
  let stepVal : ℝ × ℝ → ℝ := fun p ↦ if b₀ < p.1 then p.1 else (b₀ + p.2) / 2
  let b₁ : ℝ := S.inf' hS stepVal
  have hb₀_lt_b₁ : b₀ < b₁ := (Finset.lt_inf'_iff hS).mpr fun p hp ↦ by
    obtain ⟨hle, hpd⟩ := hS_bd p hp
    dsimp [stepVal]; split_ifs with hlt
    · exact hlt
    · linarith [le_antisymm (not_lt.mp hlt) hle]
  let t : ℝ := (b₀ + b₁) / 2
  have hb₀_lt_t : b₀ < t := by dsimp [t]; linarith
  have ht_lt_b₁ : t < b₁ := by dsimp [t]; linarith
  have hlayer_eval : ∀ (D : PersistenceDiagram) (_ : D.points.toFinset ⊆ S)
      (hne : D.points.toFinset.Nonempty) (_ : D.points.toFinset.inf' hne Prod.fst = b₀),
      D.landscape.layer 1 t = t - b₀ := by
    intro D hsub hne hmin
    obtain ⟨p₀, hp₀_mem, hp₀_fst⟩ := Finset.exists_mem_eq_inf' hne Prod.fst
    have hp₀_fst_eq : p₀.1 = b₀ := hp₀_fst.symm.trans hmin
    have hb₁_le_p₀ : b₁ ≤ (b₀ + p₀.2) / 2 := by
      have h := Finset.inf'_le stepVal (hsub hp₀_mem)
      dsimp [stepVal] at h; rwa [ite_eq_right (by rw [hp₀_fst_eq]; exact lt_irrefl _)] at h
    have hall_le : ∀ x ∈ D.points.map (fun p ↦ tentFun p t), x ≤ t - b₀ := by
      rintro x hx; rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
      have hpS : p ∈ S := hsub (Multiset.mem_toFinset.mpr hp)
      obtain ⟨hle, _⟩ := hS_bd p hpS
      by_cases hgt : b₀ < p.1
      · have hb₁_le_p : b₁ ≤ p.1 := by
          have h := Finset.inf'_le stepVal hpS; dsimp [stepVal] at h; rwa [ite_eq_left hgt] at h
        rw [tentFun_eq_zero_of_le_fst (by linarith)]; linarith
      · have heq : p.1 = b₀ := le_antisymm (not_lt.mp hgt) hle
        have hb₁_le_p : b₁ ≤ (b₀ + p.2) / 2 := by
          have h := Finset.inf'_le stepVal hpS; dsimp [stepVal] at h; rwa [ite_eq_right hgt] at h
        rw [tentFun_eq_sub_left (by linarith) (by linarith), heq]
    rw [landscape_layer_apply]
    refine le_antisymm (descOrderStat_le_of_forall_le (sub_nonneg.mpr hb₀_lt_t.le) hall_le 1) ?_
    have htent_p₀ : tentFun p₀ t = t - b₀ := by
      rw [tentFun_eq_sub_left (by linarith) (by linarith), hp₀_fst_eq]
    rw [← htent_p₀]
    exact le_descOrderStat_one_of_mem
      (Multiset.mem_map.mpr ⟨p₀, Multiset.mem_toFinset.mp hp₀_mem, rfl⟩)
  have heval₁ : D₁.landscape.layer 1 t = t - b₀ :=
    hlayer_eval D₁ Finset.subset_union_left hne₁ rfl
  have heval₂ : D₂.landscape.layer 1 t = t - b₀ :=
    hlayer_eval D₂ Finset.subset_union_right hne₂ hb₀_eq.symm
  have heq_mul : t - b₀ = α * (t - b₀) := by
    calc t - b₀ = D₂.landscape.layer 1 t := heval₂.symm
      _ = α * D₁.landscape.layer 1 t := by
        rw [h, PersistenceLandscapeSpace.layer_smul, CompactlySupportedContinuousMap.smul_apply,
          smul_eq_mul]
      _ = α * (t - b₀) := by rw [heval₁]
  have hα_one : α = 1 := mul_left_cancel₀ (sub_ne_zero.mpr hb₀_lt_t.ne') (by linarith)
  exact ⟨hα_one, landscape_injective (by rw [h, hα_one, one_smul])⟩

/-- **Cauchy--Schwarz equality rigidity**: for nonempty persistence diagrams `D₁, D₂`,
$\langle \varphi(D_1), \varphi(D_2) \rangle = \|\varphi(D_1)\|_2 \, \|\varphi(D_2)\|_2$
holds if and only if `D₁ = D₂`. -/
theorem inner_landscape_eq_norm_mul_norm_iff {D₁ D₂ : PersistenceDiagram}
    (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty) :
    ⟪D₁.landscape, D₂.landscape⟫_ℝ = ‖D₁.landscape‖ * ‖D₂.landscape‖ ↔ D₁ = D₂ := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact real_inner_self_eq_norm_mul_norm _⟩
  rw [inner_eq_norm_mul_iff_real] at h
  have hn₁ : 0 < ‖D₁.landscape‖ := norm_landscape_pos_iff.mpr h₁
  have hn₂ : 0 < ‖D₂.landscape‖ := norm_landscape_pos_iff.mpr h₂
  have hsmul : D₂.landscape = (‖D₂.landscape‖ / ‖D₁.landscape‖) • D₁.landscape := by
    have hinv := congrArg (fun x : PersistenceLandscapeSpace ↦ ‖D₁.landscape‖⁻¹ • x) h
    simpa [smul_smul, hn₁.ne', div_eq_mul_inv, mul_comm] using hinv.symm
  exact (eq_one_of_landscape_eq_smul h₁ (div_pos hn₂ hn₁) hsmul).2

end LandscapeMap

end PersistenceDiagram

/-! ### Benchmark witnesses and non-vacuity checks -/

section Benchmarks

/-- Concrete tent-function benchmark: `tentFun (0, 4)` attains `2` at `t = 2` and has squared
$L^2$-integral `16 / 3`. -/
private theorem tentFun_zero_four_witness :
    tentFun (0, 4) 2 = 2 ∧ ∫ t : ℝ, tentFun (0, 4) t ^ 2 = 16 / 3 := by
  refine ⟨?_, by rw [integral_tentFun_sq (by norm_num)]; norm_num⟩
  have h := tentFun_midpoint (p := ((0 : ℝ), 4)) (by norm_num)
  rwa [show ((0 : ℝ) + 4) / 2 = 2 by norm_num, show ((4 : ℝ) - 0) / 2 = 2 by norm_num] at h

/-- Concrete two-point landscape witness on `D = {(0, 4), (1, 3)}`: computes layers `1, 2, 3`,
verifies `IsPersistenceLandscape`, evaluates `supNorm`, and exhibits strict separation in the
Cauchy--Schwarz inequality against `singleton (0, 4)`. -/
private theorem twoPoint_landscape_witness :
    let D₁ := PersistenceDiagram.ofList [(0, 4), (1, 3)] (fun _ hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp'
      · norm_num
      · rcases List.mem_singleton.mp hp' with rfl; norm_num)
    let D₂ := PersistenceDiagram.singleton (0, 4) (by norm_num)
    D₁.landscape.layer 1 2 = 2 ∧ D₁.landscape.layer 2 2 = 1 ∧ D₁.landscape.layer 3 = 0 ∧
      IsPersistenceLandscape D₁.landscape ∧ D₁.landscape.supNorm = 2 ∧
      D₁.landscape ≠ D₂.landscape ∧
      ⟪D₁.landscape, D₂.landscape⟫_ℝ < ‖D₁.landscape‖ * ‖D₂.landscape‖ := by
  intro D₁ D₂
  have hmap₂ : D₁.points.map (fun p ↦ tentFun p 2) = {2, 1} := by
    have hpts : D₁.points = ({(0, 4), (1, 3)} : Multiset (ℝ × ℝ)) := rfl
    have ht1 : tentFun ((0 : ℝ), 4) 2 = 2 := by
      have h := tentFun_midpoint (p := ((0 : ℝ), 4)) (by norm_num)
      rwa [show ((0 : ℝ) + 4) / 2 = 2 by norm_num, show ((4 : ℝ) - 0) / 2 = 2 by norm_num] at h
    have ht2 : tentFun ((1 : ℝ), 3) 2 = 1 := by
      have h := tentFun_midpoint (p := ((1 : ℝ), 3)) (by norm_num)
      rwa [show ((1 : ℝ) + 3) / 2 = 2 by norm_num, show ((3 : ℝ) - 1) / 2 = 1 by norm_num] at h
    rw [hpts, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, ht1, ht2]; rfl
  have hsort : ({(2 : ℝ), 1} : Multiset ℝ).sort (· ≥ ·) = [2, 1] := by
    classical
    symm; rw [Multiset.eq_sort_iff]
    exact ⟨List.pairwise_cons.mpr ⟨fun _ hx ↦ by simp at hx; norm_num [hx],
      List.pairwise_singleton _ _⟩, rfl⟩
  have hl1 : D₁.landscape.layer 1 2 = 2 := by
    classical
    rw [PersistenceDiagram.landscape_layer_apply, hmap₂, descOrderStat_def, hsort]; rfl
  have hl2 : D₁.landscape.layer 2 2 = 1 := by
    classical
    rw [PersistenceDiagram.landscape_layer_apply, hmap₂, descOrderStat_def, hsort]; rfl
  have hl3 : D₁.landscape.layer 3 = 0 :=
    PersistenceDiagram.landscape_layer_eq_zero_of_card_lt (by simp [D₁])
  have hsup : D₁.landscape.supNorm = 2 := by
    rw [PersistenceDiagram.supNorm_landscape_eq_bottleneckDist_empty]
    have hne : (Finset.univ : Finset (Fin D₁.card)).Nonempty :=
      ⟨⟨0, by simp [D₁]⟩, Finset.mem_univ _⟩
    rw [bottleneckDist_empty_right, dite_eq_left hne]
    refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_) ?_
    · have himem := (PersistenceDiagram.mem_ofList _).mp (D₁.toFamily_mem i)
      rcases List.mem_cons.mp himem with h | h
      · rw [h]; norm_num
      · rw [List.mem_singleton.mp h]; norm_num
    · have h04 : ((0 : ℝ), 4) ∈ D₁ := (PersistenceDiagram.mem_ofList _).mpr (by simp)
      obtain ⟨i, hi⟩ := D₁.exists_mem_toFamily_eq h04
      have hle := Finset.le_sup' (fun k : Fin D₁.card ↦ ((D₁.toFamily k).2 - (D₁.toFamily k).1) / 2)
        (Finset.mem_univ i)
      rw [hi] at hle; linarith
  have hne : D₁ ≠ D₂ := fun h ↦ by
    have hc := congrArg PersistenceDiagram.card h; simp [D₁, D₂] at hc
  have h₁ : D₁.Nonempty := (D₁.nonempty_iff_exists_mem).mpr
    ⟨(0, 4), (PersistenceDiagram.mem_ofList _).mpr (by simp)⟩
  have h₂ : D₂.Nonempty := PersistenceDiagram.singleton_nonempty _ (by norm_num)
  exact ⟨hl1, hl2, hl3, PersistenceDiagram.isPersistenceLandscape_landscape D₁, hsup,
    fun h ↦ hne (PersistenceDiagram.landscape_injective h),
    lt_of_le_of_ne (real_inner_le_norm _ _) fun heq ↦
      hne ((PersistenceDiagram.inner_landscape_eq_norm_mul_norm_iff h₁ h₂).mp heq)⟩

end Benchmarks

end PaperLib.AlgebraicTopology
