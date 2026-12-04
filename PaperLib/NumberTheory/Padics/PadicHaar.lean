/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.NumberTheory.Padics.PadicIntegers

import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Normalized Haar Measure, Ahlfors Regularity, and Hausdorff Dimension on `ℤ_[p]` and `ℤ_[p]^d`

This module develops the metric-measure geometry of the $p$-adic integers $\mathbb{Z}_p$ and their
finite products $\mathbb{Z}_p^d = (\mathrm{Fin}\, d \to \mathbb{Z}_p)$ equipped with the sup
ultrametric and normalized additive Haar measure $\mu$ ($\mu(\mathbb{Z}_p) = 1$).

Every closed ball of radius $p^{-m}$ in $\mathbb{Z}_p$ is a residue class modulo $p^m$, so
translation invariance partitions $\mathbb{Z}_p$ into $p^m$ disjoint congruent closed balls and
yields the exact scaling formulas $\mu(\overline{B}(x, p^{-m})) = p^{-m}$ and
$\mu(B(x, p^{-m})) = p^{-(m+1)}$. Consequently $\mu$ is Ahlfors $1$-regular with sharp constants
$C_1 = p^{-1}$ and $C_2 = 1$, and the product measure $\mu^{\otimes d}$ on $\mathbb{Z}_p^d$ is
Ahlfors $d$-regular with constants $C_1 = p^{-d}$ and $C_2 = 1$, yielding
$\dim_{\mathrm{H}}(\mathbb{Z}_p) = 1$ and $\dim_{\mathrm{H}}(\mathbb{Z}_p^d) = d$. We also record
rational-denominator $p$-adic approximation identities for integers coprime to $p$.

## Main definitions

* `PaperLib.PadicInt.haarMeasure`: normalized additive Haar probability measure on $\mathbb{Z}_p$.

## Main results

* `PaperLib.PadicInt.instIsAddHaarMeasure_haarMeasure`,
  `PaperLib.PadicInt.instIsProbabilityMeasure_haarMeasure`, `PaperLib.PadicInt.haarMeasure_univ`:
  Haar and probability-measure instances and unit mass of `PaperLib.PadicInt.haarMeasure`.
* `PaperLib.PadicInt.mem_closedBall_p_zpow_iff_toZModPow`,
  `PaperLib.PadicInt.measure_closedBall_p_zpow`, `PaperLib.PadicInt.measure_ball_p_zpow`,
  `PaperLib.PadicInt.ediam_univ_eq_one`: residue-class characterization of $p$-adic balls, exact
  ball volumes under any additive Haar probability measure, and unit extended diameter.
* `PaperLib.PadicInt.isAhlforsRegularWith_haarMeasure`,
  `PaperLib.PadicInt.isAhlforsRegular_haarMeasure`, `PaperLib.PadicInt.dimH_univ_eq_one`:
  Ahlfors $1$-regularity and Hausdorff dimension of $\mathbb{Z}_p$.
* `PaperLib.MeasureTheory.measure_closedBall_pi_padicInt_p_zpow`,
  `PaperLib.MeasureTheory.measure_ball_pi_padicInt_p_zpow`,
  `PaperLib.MeasureTheory.ediam_univ_pi_padicInt`,
  `PaperLib.MeasureTheory.isAhlforsRegularWith_pi_padicInt`,
  `PaperLib.MeasureTheory.isAhlforsRegular_pi_padicInt`,
  `PaperLib.MeasureTheory.dimH_univ_pi_padicInt`: product-measure ball volumes, extended diameter,
  Ahlfors $d$-regularity, and Hausdorff dimension of $\mathbb{Z}_p^d$.
* `PaperLib.PadicInt.norm_sub_div_intCast_eq`, `PaperLib.PadicInt.mem_padicInt_div_of_not_dvd`:
  $p$-adic approximation norm identity and integer-quotient lift when $p \nmid q_0$.

## Implementation notes

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* J.-i. Igusa, *An Introduction to the Theory of Local Zeta Functions*, AMS/IP Studies in Advanced
  Mathematics, Vol. 14, American Mathematical Society, 2000, `doi:10.1090/amsip/014`.
* V. S. Vladimirov, I. V. Volovich, and E. I. Zelenov, *$p$-Adic Analysis and Mathematical
  Physics*, World Scientific, 1994, `doi:10.1142/1581`.
* W. H. Schikhof, *Ultrametric Calculus*, Cambridge Studies in Advanced Mathematics, Cambridge
  University Press, 1984, `doi:10.1017/cbo9780511623844`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib

namespace PadicInt

open _root_.PadicInt

/-! ### 1. Normalized Haar Measure on `ℤ_[p]` -/

/-- The normalized additive Haar probability measure on `ℤ_[p]`, assigning measure `1` to
`ℤ_[p]`. -/
noncomputable def haarMeasure (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    Measure ℤ_[p] :=
  Measure.addHaarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- `PaperLib.PadicInt.haarMeasure p` is an additive Haar measure on `ℤ_[p]`. -/
instance instIsAddHaarMeasure_haarMeasure (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : (haarMeasure p).IsAddHaarMeasure := by
  rw [haarMeasure]
  infer_instance

/-- `PaperLib.PadicInt.haarMeasure p` assigns measure `1` to `Set.univ : Set ℤ_[p]`. -/
theorem haarMeasure_univ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    haarMeasure p univ = 1 := by
  rw [haarMeasure]
  exact Measure.addHaarMeasure_self

/-- `PaperLib.PadicInt.haarMeasure p` is a probability measure on `ℤ_[p]`. -/
instance instIsProbabilityMeasure_haarMeasure (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : IsProbabilityMeasure (haarMeasure p) :=
  ⟨haarMeasure_univ p⟩

/-! ### 2. Ball Characterization, Scaling, and Diameter -/

section BallScaling

variable {p : ℕ} [hp : Fact p.Prime]

/-- A `p`-adic integer `y` lies in `closedBall x (p ^ (-m))` if and only if `y` and `x` have the
same reduction modulo `p ^ m`. -/
theorem mem_closedBall_p_zpow_iff_toZModPow (x y : ℤ_[p]) (m : ℕ) :
    y ∈ closedBall x ((p : ℝ) ^ (-(m : ℤ))) ↔ toZModPow m y = toZModPow m x := by
  rw [mem_closedBall, dist_eq_norm, norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton,
    ← toZModPow_eq_iff_dvd_sub, eq_comm]

/-- In `ℤ_[p]`, the open ball of radius `p ^ (-m)` coincides with the closed ball of radius
`p ^ (-(m + 1))`. -/
private lemma ball_p_zpow_eq_closedBall (x : ℤ_[p]) (m : ℕ) :
    ball x ((p : ℝ) ^ (-(m : ℤ))) = closedBall x ((p : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) := by
  ext y
  rw [mem_ball, mem_closedBall, dist_eq_norm, norm_lt_pow_iff_norm_le_pow_sub_one]
  push_cast
  ring_nf

/-- Under any additive left-invariant Borel measure on `ℤ_[p]`, every closed ball has the same
measure as the closed ball of the same radius centered at `0`. -/
private lemma measure_closedBall_eq_zero_center [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddLeftInvariant] (x : ℤ_[p]) (r : ℝ) :
    μ (closedBall x r) = μ (closedBall (0 : ℤ_[p]) r) := by
  have hpre : (fun y : ℤ_[p] ↦ (-x) + y) ⁻¹' closedBall (0 : ℤ_[p]) r = closedBall x r := by
    ext y
    simp only [mem_preimage, mem_closedBall, dist_eq_norm, sub_zero, neg_add_eq_sub]
  rw [← hpre, measure_preimage_add]

/-- Every closed ball of radius `p ^ (-m)` in `ℤ_[p]` has measure `p ^ (-m)` under any additive
Haar probability measure `μ`. -/
theorem measure_closedBall_p_zpow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (μ : Measure ℤ_[p])
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (x : ℤ_[p]) (m : ℕ) :
    μ (closedBall x ((p : ℝ) ^ (-(m : ℤ)))) = (p : ℝ≥0∞) ^ (-(m : ℤ)) := by
  have hne : p ^ m ≠ 0 := pow_ne_zero m hp.out.ne_zero
  have : NeZero (p ^ m) := ⟨hne⟩
  let B : ZMod (p ^ m) → Set ℤ_[p] := fun a ↦
    closedBall (a.val : ℤ_[p]) ((p : ℝ) ^ (-(m : ℤ)))
  have hB_eq : ∀ a : ZMod (p ^ m), B a = toZModPow (p := p) m ⁻¹' {a} := fun a ↦ by
    ext y
    simp only [B, mem_closedBall_p_zpow_iff_toZModPow, mem_preimage, mem_singleton_iff,
      map_natCast, ZMod.natCast_zmod_val]
  have hdisj : Pairwise (Function.onFun Disjoint B) := fun a b hab ↦ by
    change Disjoint (B a) (B b)
    rw [hB_eq a, hB_eq b]
    exact (disjoint_singleton.mpr hab).preimage _
  have hunion : (⋃ a : ZMod (p ^ m), B a) = univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨toZModPow m y, by rw [hB_eq]; rfl⟩
  have hmeas : ∀ a : ZMod (p ^ m), MeasurableSet (B a) := fun a ↦
    isClosed_closedBall.measurableSet
  have hsum : (1 : ℝ≥0∞) = ((p : ℝ≥0∞) ^ m) * μ (closedBall x ((p : ℝ) ^ (-(m : ℤ)))) := by
    calc (1 : ℝ≥0∞)
      _ = μ univ := measure_univ.symm
      _ = μ (⋃ a : ZMod (p ^ m), B a) := by rw [hunion]
      _ = ∑ a : ZMod (p ^ m), μ (B a) := (measure_iUnion hdisj hmeas).trans (tsum_fintype _)
      _ = ∑ _a : ZMod (p ^ m), μ (closedBall x ((p : ℝ) ^ (-(m : ℤ)))) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [measure_closedBall_eq_zero_center μ (a.val : ℤ_[p]),
          measure_closedBall_eq_zero_center μ x]
      _ = ((Fintype.card (ZMod (p ^ m)) : ℕ) : ℝ≥0∞) *
            μ (closedBall x ((p : ℝ) ^ (-(m : ℤ)))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((p : ℝ≥0∞) ^ m) * μ (closedBall x ((p : ℝ) ^ (-(m : ℤ)))) := by
        rw [ZMod.card, Nat.cast_pow]
  have hp_ne_zero : (p : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hp_ne_top : (p : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  have hinv := congrArg (((p : ℝ≥0∞) ^ m)⁻¹ * ·) hsum
  simp only [mul_one, ← mul_assoc, ENNReal.inv_mul_cancel hp_ne_zero hp_ne_top, one_mul] at hinv
  rw [← hinv, ENNReal.zpow_neg, zpow_natCast]

/-- Every open ball of radius `p ^ (-m)` in `ℤ_[p]` has measure `p ^ (-(m + 1))` under any
additive Haar probability measure `μ`. -/
theorem measure_ball_p_zpow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (μ : Measure ℤ_[p])
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (x : ℤ_[p]) (m : ℕ) :
    μ (ball x ((p : ℝ) ^ (-(m : ℤ)))) = (p : ℝ≥0∞) ^ (-((m + 1 : ℕ) : ℤ)) := by
  rw [ball_p_zpow_eq_closedBall, measure_closedBall_p_zpow]

end BallScaling

/-- The extended diameter of `ℤ_[p]` equals `1`. -/
theorem ediam_univ_eq_one (p : ℕ) [Fact p.Prime] : ediam (univ : Set ℤ_[p]) = 1 := by
  refine le_antisymm ?_ ?_
  · refine ediam_le fun x _ y _ ↦ ?_
    rw [edist_dist, dist_eq_norm]
    exact (ENNReal.ofReal_le_ofReal (norm_le_one (x - y))).trans_eq ENNReal.ofReal_one
  · calc (1 : ℝ≥0∞)
      _ = ENNReal.ofReal ‖(1 : ℤ_[p]) - 0‖ := by simp
      _ = edist (1 : ℤ_[p]) 0 := by rw [edist_dist, dist_eq_norm]
      _ ≤ ediam (univ : Set ℤ_[p]) := edist_le_ediam_of_mem (mem_univ _) (mem_univ _)

/-! ### 3. Ahlfors Regularity and Hausdorff Dimension on `ℤ_[p]` (`thm:padics-haar-ahlfors`) -/

section AhlforsPadicInt

variable {p : ℕ} [hp : Fact p.Prime]

/-- For every radius `r ∈ (0, 1)`, there exists `m : ℕ` such that
`p ^ (-(m + 1)) ≤ r < p ^ (-m)`. -/
private lemma exists_p_zpow_bracket {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ m : ℕ, (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) ≤ r ∧ r < (p : ℝ) ^ (-(m : ℤ)) := by
  classical
  have hex : ∃ n : ℕ, (p : ℝ) ^ (-(n : ℤ)) ≤ r := by
    obtain ⟨n, hn⟩ := exists_pow_neg_lt p hr
    exact ⟨n, hn.le⟩
  let n : ℕ := Nat.find hex
  have hn_le : (p : ℝ) ^ (-(n : ℤ)) ≤ r := Nat.find_spec hex
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0] at hn_le
    simp only [Nat.cast_zero, neg_zero, zpow_zero] at hn_le
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  have hm_le : (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) ≤ r := by rwa [hm] at hn_le
  have hlt : m < n := by omega
  exact ⟨m, hm_le, not_le.mp (Nat.find_min hex hlt)⟩

/-- Conversion of `(p : ℝ≥0∞) ^ (-(k : ℤ))` to `ENNReal.ofReal ((p : ℝ) ^ (-(k : ℤ)))`. -/
private lemma ofReal_p_zpow_neg (k : ℕ) :
    ENNReal.ofReal ((p : ℝ) ^ (-(k : ℤ))) = (p : ℝ≥0∞) ^ (-(k : ℤ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [zpow_neg, zpow_natCast, ENNReal.zpow_neg, zpow_natCast,
    ENNReal.ofReal_inv_of_pos (pow_pos hp0 k), ENNReal.ofReal_pow hp0.le,
    ENNReal.ofReal_natCast]

/-- Every additive Haar probability measure `μ` on `ℤ_[p]` is Ahlfors `1`-regular with explicit
constants `C₁ = p⁻¹` and `C₂ = 1`. -/
theorem isAhlforsRegularWith_haarMeasure [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    IsAhlforsRegularWith 1 (p : ℝ≥0)⁻¹ 1 μ := by
  have hp_pos_nn : (0 : ℝ≥0) < p := by exact_mod_cast hp.out.pos
  have hp_ne_zero : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp_ne_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  refine ⟨⟨inv_pos.mpr hp_pos_nn, fun x r hr hdiam ↦ ?_⟩, ⟨one_pos, fun x r hr ↦ ?_⟩⟩
  · rw [ediam_univ_eq_one, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hdiam
    obtain ⟨m, hm_le, hm_lt⟩ := exists_p_zpow_bracket (p := p) hr hdiam
    rw [ENNReal.rpow_one, ENNReal.coe_inv hp_pos_nn.ne', ENNReal.coe_natCast]
    calc (p : ℝ≥0∞)⁻¹ * ENNReal.ofReal r
      _ ≤ (p : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((p : ℝ) ^ (-(m : ℤ))) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hm_lt.le) _
      _ = (p : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞) ^ (-(m : ℤ)) := by rw [ofReal_p_zpow_neg]
      _ = (p : ℝ≥0∞) ^ (-((m + 1 : ℕ) : ℤ)) := by
        rw [ENNReal.zpow_neg, zpow_natCast, ENNReal.zpow_neg, zpow_natCast, pow_succ',
          ENNReal.mul_inv (Or.inl hp_ne_zero) (Or.inl hp_ne_top)]
      _ = μ (closedBall x ((p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) :=
        (measure_closedBall_p_zpow μ x (m + 1)).symm
      _ ≤ μ (closedBall x r) := measure_mono (closedBall_subset_closedBall hm_le)
  · rw [ENNReal.coe_one, one_mul, ENNReal.rpow_one]
    by_cases hr1 : 1 ≤ r
    · calc μ (closedBall x r)
        _ ≤ μ univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hr1
    · push Not at hr1
      obtain ⟨m, hm_le, hm_lt⟩ := exists_p_zpow_bracket (p := p) hr hr1
      have hsub : closedBall x r ⊆ ball x ((p : ℝ) ^ (-(m : ℤ))) :=
        closedBall_subset_ball hm_lt
      calc μ (closedBall x r)
        _ ≤ μ (ball x ((p : ℝ) ^ (-(m : ℤ)))) := measure_mono hsub
        _ = (p : ℝ≥0∞) ^ (-((m + 1 : ℕ) : ℤ)) := measure_ball_p_zpow μ x m
        _ = ENNReal.ofReal ((p : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) := (ofReal_p_zpow_neg (m + 1)).symm
        _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hm_le

/-- Every additive Haar probability measure `μ` on `ℤ_[p]` is Ahlfors `1`-regular. -/
theorem isAhlforsRegular_haarMeasure [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    IsAhlforsRegular 1 μ :=
  (isAhlforsRegularWith_haarMeasure μ).isAhlforsRegular

end AhlforsPadicInt

/-- The Hausdorff dimension of `ℤ_[p]` equals `1`. -/
theorem dimH_univ_eq_one (p : ℕ) [Fact p.Prime] : dimH (univ : Set ℤ_[p]) = 1 := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  have : BorelSpace ℤ_[p] := ⟨rfl⟩
  have h := (isAhlforsRegularWith_haarMeasure (haarMeasure p)).dimH_univ_eq zero_le_one
    (Or.inl (by rw [ediam_univ_eq_one]; exact zero_lt_one))
  simpa using h

/-! ### 4. Rational-Denominator Approximation Lemmas (`lem:padics-haar-approx`) -/

section RationalApprox

variable {p : ℕ} [hp : Fact p.Prime]

/-- If `p` does not divide `q₀ : ℤ`, then multiplying by `q₀` preserves the `p`-adic distance
between `x : ℤ_[p]` and the rational number `q / q₀`. -/
theorem norm_sub_div_intCast_eq (x : ℤ_[p]) (q : ℤ) {q₀ : ℤ} (hq₀ : ¬ (p : ℤ) ∣ q₀) :
    ‖(x : ℚ_[p]) - (q : ℚ_[p]) / (q₀ : ℚ_[p])‖ = ‖(q₀ : ℚ_[p]) * (x : ℚ_[p]) - (q : ℚ_[p])‖ := by
  have hu : IsUnit (q₀ : ℤ_[p]) := isUnit_intCast_iff.mpr hq₀
  have hnorm_q₀ : ‖(q₀ : ℚ_[p])‖ = 1 := by
    rw [← norm_intCast_eq_padic_norm]
    exact isUnit_iff.mp hu
  have hq₀_ne : (q₀ : ℚ_[p]) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_q₀
    exact zero_ne_one hnorm_q₀
  calc ‖(x : ℚ_[p]) - (q : ℚ_[p]) / (q₀ : ℚ_[p])‖
    _ = ‖(q₀ : ℚ_[p])‖ * ‖(x : ℚ_[p]) - (q : ℚ_[p]) / (q₀ : ℚ_[p])‖ := by rw [hnorm_q₀, one_mul]
    _ = ‖(q₀ : ℚ_[p]) * ((x : ℚ_[p]) - (q : ℚ_[p]) / (q₀ : ℚ_[p]))‖ := (norm_mul _ _).symm
    _ = ‖(q₀ : ℚ_[p]) * (x : ℚ_[p]) - (q : ℚ_[p])‖ := by
      rw [mul_sub, mul_div_cancel₀ _ hq₀_ne]

/-- If `p` does not divide `q₀ : ℤ`, then the quotient `(q : ℚ_[p]) / (q₀ : ℚ_[p])` is the coercion
of the `p`-adic integer `(q : ℤ_[p]) * u⁻¹`, where `u` is the unit `(q₀ : ℤ_[p])`. -/
theorem mem_padicInt_div_of_not_dvd (q : ℤ) {q₀ : ℤ} (hq₀ : ¬ (p : ℤ) ∣ q₀) :
    (q : ℚ_[p]) / (q₀ : ℚ_[p]) =
      (((q : ℤ_[p]) * (((isUnit_intCast_iff (p := p)).mpr hq₀).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) :
        ℚ_[p]) := by
  set u : ℤ_[p]ˣ := ((isUnit_intCast_iff (p := p)).mpr hq₀).unit
  have hu_val : (u : ℤ_[p]) = (q₀ : ℤ_[p]) := ((isUnit_intCast_iff (p := p)).mpr hq₀).unit_spec
  have hq₀_ne : (q₀ : ℚ_[p]) ≠ 0 := by
    intro h0
    have h0' : (q₀ : ℤ_[p]) = 0 := coe_inj.mp h0
    have := u.ne_zero
    exact this (hu_val.trans h0')
  symm
  rw [eq_div_iff hq₀_ne]
  have hmul : ((q : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (q₀ : ℤ_[p]) = (q : ℤ_[p]) := by
    rw [← hu_val, mul_assoc, Units.inv_mul, mul_one]
  simpa using congrArg ((↑) : ℤ_[p] → ℚ_[p]) hmul

end RationalApprox

end PadicInt

/-! ### 5. Product Measure, Ahlfors Regularity, and Dimension on `Fin d → ℤ_[p]` -/

namespace MeasureTheory

/-- The extended diameter of `Fin d → ℤ_[p]` is `0` when `d = 0` and `1` when `d ≠ 0`. -/
theorem ediam_univ_pi_padicInt (p d : ℕ) [Fact p.Prime] :
    ediam (univ : Set (Fin d → ℤ_[p])) = if d = 0 then 0 else 1 := by
  split_ifs with hd
  · subst hd
    exact ediam_subsingleton (Set.subsingleton_of_subsingleton)
  · refine le_antisymm ?_ ?_
    · have hpi : (univ : Set (Fin d → ℤ_[p])) = Set.pi univ (fun _ : Fin d ↦ (univ : Set ℤ_[p])) :=
        by ext; simp
      rw [hpi]
      exact ediam_pi_le_of_le fun _ ↦ (PadicInt.ediam_univ_eq_one p).le
    · let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
      let e : Fin d → ℤ_[p] := fun _ ↦ 1
      calc (1 : ℝ≥0∞)
        _ = ENNReal.ofReal ‖(1 : ℤ_[p]) - 0‖ := by simp
        _ = edist (e i₀) ((0 : Fin d → ℤ_[p]) i₀) := by simp [e, edist_dist, dist_eq_norm]
        _ ≤ edist e 0 := edist_le_pi_edist e 0 i₀
        _ ≤ ediam (univ : Set (Fin d → ℤ_[p])) := edist_le_ediam_of_mem (mem_univ _) (mem_univ _)

section ProductPadicInt

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
private lemma zpow_neg_natCast_pow (d k : ℕ) :
    ((p : ℝ≥0∞) ^ (-(k : ℤ))) ^ d = (p : ℝ≥0∞) ^ (-((d * k : ℕ) : ℤ)) := by
  rw [ENNReal.zpow_neg, zpow_natCast, ENNReal.zpow_neg, zpow_natCast, ← ENNReal.inv_pow,
    ← pow_mul, mul_comm]

/-- Under the `d`-fold product of an additive Haar probability measure `μ` on `ℤ_[p]`, every
closed ball of radius `p ^ (-m)` in `Fin d → ℤ_[p]` has measure `p ^ (-(d * m))`. -/
theorem measure_closedBall_pi_padicInt_p_zpow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {d : ℕ}
    (x : Fin d → ℤ_[p]) (m : ℕ) :
    (Measure.pi fun _ : Fin d ↦ μ) (closedBall x ((p : ℝ) ^ (-(m : ℤ)))) =
      (p : ℝ≥0∞) ^ (-((d * m : ℕ) : ℤ)) := by
  have hr : 0 ≤ (p : ℝ) ^ (-(m : ℤ)) := zpow_nonneg (by positivity) _
  rw [Measure.pi_closedBall _ x hr]
  simp_rw [PadicInt.measure_closedBall_p_zpow μ _ m, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact zpow_neg_natCast_pow d m

/-- Under the `d`-fold product of an additive Haar probability measure `μ` on `ℤ_[p]`, every open
ball of radius `p ^ (-m)` in `Fin d → ℤ_[p]` has measure `p ^ (-(d * (m + 1)))`. -/
theorem measure_ball_pi_padicInt_p_zpow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {d : ℕ}
    (x : Fin d → ℤ_[p]) (m : ℕ) :
    (Measure.pi fun _ : Fin d ↦ μ) (ball x ((p : ℝ) ^ (-(m : ℤ)))) =
      (p : ℝ≥0∞) ^ (-((d * (m + 1) : ℕ) : ℤ)) := by
  have hr : 0 < (p : ℝ) ^ (-(m : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  rw [Measure.pi_ball _ x hr]
  simp_rw [PadicInt.measure_ball_p_zpow μ _ m, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact zpow_neg_natCast_pow d (m + 1)

/-- The `d`-fold product of any additive Haar probability measure `μ` on `ℤ_[p]` is Ahlfors
`d`-regular on `Fin d → ℤ_[p]` with explicit constants `C₁ = p⁻¹ ^ d` and `C₂ = 1`. -/
theorem isAhlforsRegularWith_pi_padicInt [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (d : ℕ) :
    IsAhlforsRegularWith (d : ℝ) ((p : ℝ≥0)⁻¹ ^ d) 1 (Measure.pi fun _ : Fin d ↦ μ) := by
  have h1 := PadicInt.isAhlforsRegularWith_haarMeasure μ
  have hp_pos_nn : (0 : ℝ≥0) < p := by exact_mod_cast hp.out.pos
  refine ⟨⟨pow_pos (inv_pos.mpr hp_pos_nn) d, fun x r hr hdiam ↦ ?_⟩,
    ⟨one_pos, fun x r hr ↦ ?_⟩⟩
  · by_cases hd : d = 0
    · exfalso
      rw [ediam_univ_pi_padicInt, ite_eq_left_iff.mpr fun h ↦ absurd hd h] at hdiam
      exact not_lt_zero hdiam
    · rw [ediam_univ_pi_padicInt, ite_eq_right_iff.mpr fun h ↦ absurd h hd] at hdiam
      have hdiam1 : ENNReal.ofReal r < ediam (univ : Set ℤ_[p]) := by
        rwa [PadicInt.ediam_univ_eq_one]
      rw [Measure.pi_closedBall _ x hr.le]
      calc (((p : ℝ≥0)⁻¹ ^ d : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ (d : ℝ)
        _ = ((((p : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ (1 : ℝ)) ^ d := by
          rw [ENNReal.coe_pow, ENNReal.rpow_natCast, ENNReal.rpow_one, mul_pow]
        _ = ∏ _i : Fin d, ((((p : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ (1 : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin d, μ (closedBall (x i) r) :=
          Finset.prod_le_prod fun i _ ↦ h1.le_measure_closedBall (x i) hr hdiam1
  · rw [Measure.pi_closedBall _ x hr.le, ENNReal.coe_one, one_mul, ENNReal.rpow_natCast]
    calc ∏ i : Fin d, μ (closedBall (x i) r)
      _ ≤ ∏ _i : Fin d, ((1 : ℝ≥0∞) * ENNReal.ofReal r ^ (1 : ℝ)) :=
        Finset.prod_le_prod fun i _ ↦ h1.measure_closedBall_le (x i) hr
      _ = ENNReal.ofReal r ^ d := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The `d`-fold product of any additive Haar probability measure `μ` on `ℤ_[p]` is Ahlfors
`d`-regular on `Fin d → ℤ_[p]`. -/
theorem isAhlforsRegular_pi_padicInt [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (d : ℕ) :
    IsAhlforsRegular (d : ℝ) (Measure.pi fun _ : Fin d ↦ μ) :=
  (isAhlforsRegularWith_pi_padicInt μ d).isAhlforsRegular

end ProductPadicInt

/-- The Hausdorff dimension of `Fin d → ℤ_[p]` equals `d`. -/
theorem dimH_univ_pi_padicInt (p d : ℕ) [Fact p.Prime] :
    dimH (univ : Set (Fin d → ℤ_[p])) = d := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  have : BorelSpace ℤ_[p] := ⟨rfl⟩
  have hdiam : 0 < ediam (univ : Set (Fin d → ℤ_[p])) ∨ (d : ℝ) = 0 := by
    by_cases hd : d = 0
    · exact Or.inr (by simp [hd])
    · refine Or.inl ?_
      rw [ediam_univ_pi_padicInt, ite_eq_right_iff.mpr fun h ↦ absurd h hd]
      exact zero_lt_one
  have h := (isAhlforsRegularWith_pi_padicInt (PadicInt.haarMeasure p) d).dimH_univ_eq
    (Nat.cast_nonneg d) hdiam
  simpa using h

end MeasureTheory

end PaperLib

end
