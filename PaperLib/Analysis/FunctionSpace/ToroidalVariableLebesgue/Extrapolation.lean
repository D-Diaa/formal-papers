/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.ToroidalVariableLebesgue.Defs
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import PaperLib.Analysis.FunctionSpace.ToroidalVariableLebesgue.Basic
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Stability
import PaperLib.Analysis.HarmonicAnalysis.RubioDeFrancia

/-!
# Muckenhoupt Power Weights and Rubio de Francia Extrapolation on $\mathbb{T}^n$

Toroidal Muckenhoupt power-weight characterizations, sharpness counterexamples, and Rubio de Francia
variable-exponent extrapolation on `UnitAddTorus (Fin n)`
($\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$), proved under standard Lean axioms:

- **Toroidal power weights and multi-center products**:
  divergence of $\int_{B(x_0, R)} d(x, x_0)^\gamma\,dx$ for $\gamma \le -n$, dyadic-shell upper
  bounds for $-n < \beta < 0$, necessary and sufficient exponent ranges for $d(\cdot, x_0)^\alpha$
  in $A_1(\mathbb{T}^n)$ ($-n < \alpha \le 0$) and $A_p(\mathbb{T}^n)$ ($-n < \alpha < n(p - 1)$),
  multi-center products $\prod_{k=1}^m d(\cdot, c_k)^{\beta_k} \in A_p(\mathbb{T}^n)$ at distinct
  centers, and endpoint counterexamples refuting uncompressed $w \in A_{\delta p + 1 - \delta}$.
- **Rubio de Francia variable-exponent extrapolation on $\mathbb{T}^n$**:
  extrapolation from weighted $L^{p_0}(w)$ ($w \in A_1(\mathbb{T}^n)$) inequalities to
  $L^{p(\cdot)}(\mathbb{T}^n)$ whenever $p_0 < p_-$ and $(p(\cdot)/p_0)' \in
  \mathcal{B}(\mathbb{T}^n)$, without a priori finiteness of $\|F\|_{L^{p(\cdot)}(\mathbb{T}^n)}$,
  together with complex-valued weighted modular and constant-exponent endpoint corollaries.

## Main declarations

- `PaperLib.UnitAddTorus.setLIntegral_torusPowerWeight_ball_eq_top`,
  `PaperLib.UnitAddTorus.setLIntegral_torusPowerWeight_ball_le`,
  `PaperLib.UnitAddTorus.isMuckenhouptOne_torusPowerWeight_iff`,
  `PaperLib.UnitAddTorus.isMuckenhouptWeight_torusPowerWeight_iff`,
  `PaperLib.UnitAddTorus.isMuckenhouptWeight_prod_torusPowerWeight_iff`,
  `PaperLib.UnitAddTorus.isMuckenhouptWeight_two_torusPowerWeight_half_dim`,
  `PaperLib.UnitAddTorus.not_isMuckenhouptWeight_five_fourths_torusPowerWeight_half_dim`,
  `PaperLib.UnitAddTorus.exists_isMuckenhouptWeight_not_compressed`.
- `PaperLib.UnitAddTorus.torus_extrapolation_of_conj_div_memTorusClassB`,
  `PaperLib.UnitAddTorus.torus_extrapolation_weighted_complex`,
  `PaperLib.UnitAddTorus.torus_extrapolation_const_endpoint`.

## References

- C. Muscalu and W. Schlag, *Classical and Multilinear Harmonic Analysis*,
  Cambridge University Press, 2013, doi:10.1017/cbo9781139047081.
- D. V. Cruz-Uribe, J. M. Martell, and C. Pérez,
  *Weights, Extrapolation and the Theory of Rubio de Francia*,
  Springer Basel, 2011, doi:10.1007/978-3-0348-0072-3.
- D. Cruz-Uribe, L. Diening, and P. Hästö, *The maximal operator on weighted variable Lebesgue
  spaces*, Fract. Calc. Appl. Anal. 14 (2011), no. 3, 361–374, doi:10.2478/s13540-011-0023-7.
- D. Cruz-Uribe and V. Naibo, *Kato-Ponce inequalities on weighted and variable Lebesgue spaces*,
  Differential Integral Equations 29 (2016), no. 9/10, 801–836, doi:10.57262/die/1465912605.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.UnitAddTorus

/-! ### 1. Toroidal Power Weights, Multi-Center Products, and Sharpness -/

section TorusPowerWeights

/-- Measurability and almost-everywhere positivity/finiteness of `torusPowerWeight x₀ α` when
$n \ge 1$. -/
lemma measurable_and_ae_pos_lt_top_torusPowerWeight {n : ℕ} (hn : 0 < n)
    (x₀ : UnitAddTorus (Fin n)) (α : ℝ) :
    Measurable (torusPowerWeight x₀ α) ∧
      ∀ᵐ x ∂volume, 0 < torusPowerWeight x₀ α x ∧ torusPowerWeight x₀ α x < ⊤ := by
  refine ⟨ENNReal.measurable_ofReal.comp
    ((continuous_id.dist continuous_const).measurable.pow_const α), ?_⟩
  have hnull : ∀ᵐ x ∂volume, x ≠ x₀ := by
    rw [ae_iff]; simpa [Classical.not_not] using volume_singleton_eq_zero hn x₀
  filter_upwards [hnull] with x hx
  exact ⟨ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (dist_pos.mpr hx) α), ENNReal.ofReal_lt_top⟩

/-- Every Muckenhoupt $A_p(\mathbb{T}^n)$ weight ($p > 1$) has finite global integral on
$\mathbb{T}^n$. -/
lemma lintegral_lt_top_of_isMuckenhouptWeight {n : ℕ} {p : ℝ} (hp : 1 < p)
    {w : UnitAddTorus (Fin n) → ℝ≥0∞} (hw : IsMuckenhouptWeight volume p w) :
    ∫⁻ x, w x < ⊤ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hball : Metric.ball (0 : UnitAddTorus (Fin n)) 1 = Set.univ :=
    ball_eq_univ_of_half_lt 0 (by norm_num)
  have hprod := (mul_rpow_setLAverage_le_muckenhouptConst volume p w 0 zero_lt_one).trans_lt hw.2.2
  rw [hball, setLAverage_eq, setLAverage_eq, Measure.restrict_univ, measure_univ, div_one,
    div_one] at hprod
  have hσ_pos : 0 < ∫⁻ y, w y ^ (-(1 / (p - 1))) := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hae0 : (fun y ↦ w y ^ (-(1 / (p - 1)))) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff' (hw.1.pow_const _)).mp h0
    have hae_pos : ∀ᵐ y ∂volume, 0 < w y ^ (-(1 / (p - 1))) :=
      hw.2.1.mono fun y hy ↦ ENNReal.rpow_pos hy.1 hy.2.ne
    have hbot : ∀ᵐ _ ∂volume, False :=
      (hae0.and hae_pos).mono fun _ ⟨h1, h2⟩ ↦ h2.ne' h1
    have hnull : volume (Set.univ : Set (UnitAddTorus (Fin n))) = 0 := by
      have h1 := ae_iff.mp hbot
      simp at h1
    exact one_ne_zero ((measure_univ (μ := (volume : Measure (UnitAddTorus (Fin n))))).symm.trans
      hnull)
  by_contra htop; rw [not_lt, top_le_iff] at htop
  have hrhs0 : (∫⁻ y, w y ^ (-(1 / (p - 1)))) ^ (p - 1) ≠ 0 := by
    intro hzero
    rw [ENNReal.rpow_eq_zero_iff] at hzero
    rcases hzero with ⟨h0, _⟩ | ⟨_, hneg⟩
    · exact hσ_pos.ne' h0
    · exact hneg.not_gt hp1
  rw [htop, ENNReal.top_mul hrhs0] at hprod
  exact lt_irrefl ⊤ hprod

/-- Divergence of $\int_{B(x_0, R)} d(x, x_0)^\gamma\,dx = \infty$ on $\mathbb{T}^n$ ($n \ge 1$)
whenever $\gamma \le -n$ and $R > 0$. -/
theorem setLIntegral_torusPowerWeight_ball_eq_top {n : ℕ} (hn : 0 < n)
    (x₀ : UnitAddTorus (Fin n)) {γ R : ℝ} (hγ : γ ≤ -(n : ℝ)) (hR : 0 < R) :
    ∫⁻ x in Metric.ball x₀ R, torusPowerWeight x₀ γ x = ⊤ := by
  let r₀ : ℝ := min R (1 / 4)
  have hr₀ : 0 < r₀ := lt_min hR (by positivity)
  have hr₀_q : r₀ ≤ 1 / 4 := min_le_right _ _
  let S : ℕ → Set (UnitAddTorus (Fin n)) :=
    fun k ↦ Metric.ball x₀ (r₀ / 2 ^ k) \ Metric.ball x₀ (r₀ / 2 ^ (k + 1))
  have hSm : ∀ k, MeasurableSet (S k) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hSdisj_pair : ∀ j k : ℕ, j ≠ k → Disjoint (S j) (S k) := fun j k hjk ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun x (hx₁ : x ∈ S j) (hx₂ : x ∈ S k) ↦
        hx₁.2 (Metric.ball_subset_ball (div_le_div_of_nonneg_left hr₀.le (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt))) hx₂.1)
    · exact absurd rfl hjk
    · exact (Set.disjoint_left.mpr fun x (hx₁ : x ∈ S k) (hx₂ : x ∈ S j) ↦
        hx₁.2 (Metric.ball_subset_ball (div_le_div_of_nonneg_left hr₀.le (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt))) hx₂.1)).symm
  have hSsub : ∀ k, S k ⊆ Metric.ball x₀ R := fun k x (hx : x ∈ S k) ↦
    Metric.ball_subset_ball ((div_le_self hr₀.le (one_le_pow₀ one_le_two)).trans (min_le_left _ _))
      hx.1
  let c₀ : ℝ := r₀ ^ n * r₀ ^ γ
  have hc₀ : 0 < c₀ := mul_pos (pow_pos hr₀ n) (Real.rpow_pos_of_pos hr₀ γ)
  have hshell : ∀ k, ENNReal.ofReal c₀ ≤ ∫⁻ x in S k, torusPowerWeight x₀ γ x := fun k ↦ by
    let ak : ℝ := r₀ / 2 ^ k
    have hak : 0 < ak := div_pos hr₀ (by positivity)
    have h2ak : 2 * ak ≤ 1 := by
      have : ak ≤ r₀ := div_le_self hr₀.le (one_le_pow₀ one_le_two)
      linarith
    have hvol_ge : ENNReal.ofReal (ak ^ n) ≤ volume (S k) := by
      have hunion : Metric.ball x₀ ak ⊆ S k ∪ Metric.ball x₀ (r₀ / 2 ^ (k + 1)) := fun x hx ↦
        em (x ∈ Metric.ball x₀ (r₀ / 2 ^ (k + 1))) |>.elim Or.inr fun hnot ↦ Or.inl ⟨hx, hnot⟩
      have hle := (measure_mono (μ := (volume : Measure (UnitAddTorus (Fin n)))) hunion).trans
        (measure_union_le _ _)
      have hhalf : 2 * (r₀ / 2 ^ (k + 1)) = ak := by dsimp [ak]; rw [pow_succ']; field_simp
      rw [volume_ball x₀ hak, volume_ball x₀ (div_pos hr₀ (by positivity)), hhalf,
        min_eq_right h2ak, min_eq_right (by linarith : ak ≤ 1),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hak.le] at hle
      have h2pow : ak ^ n + ak ^ n ≤ (2 * ak) ^ n := by
        rw [mul_pow, ← two_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show 2 ≤ 2 ^ n from
            (pow_le_pow_right₀ one_le_two hn).trans_eq' (pow_one 2))) (pow_nonneg hak.le n)
      have hadd := (ENNReal.ofReal_le_ofReal h2pow).trans hle
      rw [ENNReal.ofReal_add (pow_nonneg hak.le n) (pow_nonneg hak.le n)] at hadd
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (by rwa [add_comm] at hadd)
    have hlow : ∀ x ∈ S k,
        ENNReal.ofReal (r₀ ^ γ * ((2 : ℝ) ^ k) ^ n) ≤ torusPowerWeight x₀ γ x := fun x hx ↦ by
      have hdx_lt : dist x x₀ < ak := mem_ball.mp hx.1
      have hdx_pos : 0 < dist x x₀ :=
        (div_pos hr₀ (by positivity)).trans_le (not_lt.mp (mem_ball.not.mp hx.2))
      have hγ_neg : γ < 0 := hγ.trans_lt (neg_neg_of_pos (Nat.cast_pos.mpr hn))
      refine ENNReal.ofReal_le_ofReal ?_
      calc r₀ ^ γ * ((2 : ℝ) ^ k) ^ n
        _ = r₀ ^ γ * ((2 : ℝ) ^ k) ^ (n : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ r₀ ^ γ * ((2 : ℝ) ^ k) ^ (-γ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
            (one_le_pow₀ one_le_two) (by linarith)) (Real.rpow_nonneg hr₀.le _)
        _ = ak ^ γ := by
          dsimp [ak]; rw [div_eq_mul_inv, Real.mul_rpow hr₀.le (by positivity),
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
        _ ≤ dist x x₀ ^ γ := Real.rpow_le_rpow_of_nonpos hdx_pos hdx_lt.le hγ_neg.le
    calc ENNReal.ofReal c₀
      _ = ENNReal.ofReal (r₀ ^ γ * ((2 : ℝ) ^ k) ^ n) * ENNReal.ofReal (ak ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [c₀, ak]; rw [div_pow]; field_simp
      _ ≤ ENNReal.ofReal (r₀ ^ γ * ((2 : ℝ) ^ k) ^ n) * volume (S k) :=
        mul_le_mul_right hvol_ge _
      _ = ∫⁻ _ in S k, ENNReal.ofReal (r₀ ^ γ * ((2 : ℝ) ^ k) ^ n) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in S k, torusPowerWeight x₀ γ x :=
        setLIntegral_mono (measurable_and_ae_pos_lt_top_torusPowerWeight hn x₀ γ).1 hlow
  refine ENNReal.eq_top_of_forall_nnreal_le fun B ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((B : ℝ) / c₀)
  have hsum : (N : ℝ≥0∞) * ENNReal.ofReal c₀ ≤
      ∫⁻ x in Metric.ball x₀ R, torusPowerWeight x₀ γ x := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal c₀
      _ = ∑ _ ∈ Finset.range N, ENNReal.ofReal c₀ := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ x in S k, torusPowerWeight x₀ γ x :=
        Finset.sum_le_sum fun k _ ↦ hshell k
      _ = ∫⁻ x in ⋃ k ∈ Finset.range N, S k, torusPowerWeight x₀ γ x :=
        (lintegral_biUnion_finset (fun j _ k _ hjk ↦ hSdisj_pair j k hjk)
          (fun k _ ↦ hSm k) _).symm
      _ ≤ ∫⁻ x in Metric.ball x₀ R, torusPowerWeight x₀ γ x :=
        lintegral_mono' (Measure.restrict_mono (iUnion₂_subset fun k _ ↦ hSsub k) le_rfl) le_rfl
  refine (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal
    ((div_lt_iff₀ hc₀).mp hN).le).trans (hsum.trans' ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

/-- Dyadic shell upper bound for negative-exponent toroidal power weights when $-n < \beta < 0$:
$\int_{B(x_0, R)} d(x, x_0)^\beta\,dx \le C_{n, \beta} R^{n + \beta}$ for every $R > 0$. -/
theorem setLIntegral_torusPowerWeight_ball_le {n : ℕ} (hn : 0 < n)
    (x₀ : UnitAddTorus (Fin n)) {β : ℝ} (hβ_gt : -(n : ℝ) < β) (hβ_neg : β < 0)
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in Metric.ball x₀ R, torusPowerWeight x₀ β x ≤
      ENNReal.ofReal ((2 ^ ((n : ℝ) - β) / (1 - 2 ^ (-((n : ℝ) + β)))) *
        R ^ ((n : ℝ) + β)) := by
  let q : ℝ := 2 ^ (-((n : ℝ) + β))
  have hq0 : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let S : ℕ → Set (UnitAddTorus (Fin n)) :=
    fun k ↦ Metric.ball x₀ (R / 2 ^ k) \ Metric.ball x₀ (R / 2 ^ (k + 1))
  have hcover : Metric.ball x₀ R \ {x₀} ⊆ ⋃ k : ℕ, S k := fun x ⟨hxB, hx0⟩ ↦ by
    have hd0 : 0 < dist x x₀ := dist_pos.mpr hx0
    have hex : ∃ k : ℕ, R / 2 ^ (k + 1) ≤ dist x x₀ := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hd0 hR) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨k, (div_le_iff₀ (by positivity)).mpr ?_⟩
      have hk' : R * (1 / 2) ^ k < dist x x₀ := by
        have := mul_lt_mul_of_pos_left hk hR; rwa [mul_div_cancel₀ _ hR.ne'] at this
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at hk'
      exact hk'.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two k.le_succ) hd0.le)
    classical
    let k := Nat.find hex
    refine mem_iUnion.mpr ⟨k, ?_, mem_ball.not.mpr (not_lt.mpr (Nat.find_spec hex))⟩
    rcases eq_or_ne k 0 with hk0 | hk0
    · simpa [hk0] using hxB
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hlt : m < k := hm ▸ m.lt_succ_self
      exact mem_ball.mpr (by simpa [hm] using not_le.mp (Nat.find_min hex hlt))
  have hae_diff : (Metric.ball x₀ R : Set (UnitAddTorus (Fin n))) =ᵐ[volume]
      Metric.ball x₀ R \ {x₀} :=
    (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right
      (volume_singleton_eq_zero hn x₀))).symm
  have hshell : ∀ k : ℕ, ∫⁻ x in S k, torusPowerWeight x₀ β x ≤
      ENNReal.ofReal (2 ^ ((n : ℝ) - β) * R ^ ((n : ℝ) + β) * q ^ k) := fun k ↦ by
    have hrk : 0 < R / 2 ^ k := div_pos hR (by positivity)
    have hvol : volume (S k) ≤ ENNReal.ofReal ((2 * R) ^ n * ((2 : ℝ) ^ (-(n : ℝ))) ^ k) := by
      refine (measure_mono sdiff_subset).trans ?_
      rw [volume_ball x₀ hrk, ← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (min 1 (2 * (R / 2 ^ k))) ^ n
        _ ≤ (2 * (R / 2 ^ k)) ^ n :=
          pow_le_pow_left₀ (lt_min zero_lt_one (by positivity)).le (min_le_right _ _) n
        _ = (2 * R) ^ n * ((2 : ℝ) ^ (-(n : ℝ))) ^ k := by
          rw [← mul_div_assoc, div_pow, mul_pow 2 R n, div_eq_mul_inv]
          congr 1
          rw [inv_eq_one_div, ← one_div_pow, Real.rpow_neg zero_le_two, Real.rpow_natCast,
            inv_eq_one_div]
          ring
    have hup : ∀ x ∈ S k,
        torusPowerWeight x₀ β x ≤ ENNReal.ofReal ((R / 2) ^ β * ((2 : ℝ) ^ (-β)) ^ k) :=
      fun x hx ↦ ENNReal.ofReal_le_ofReal <|
        (Real.rpow_le_rpow_of_nonpos (div_pos hR (by positivity))
          (not_lt.mp (mem_ball.not.mp hx.2)) hβ_neg.le).trans_eq <| by
          rw [pow_succ', ← div_div, div_eq_mul_inv (R / 2),
            Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast _ k, ← Real.rpow_mul zero_le_two]
          ring_nf
    calc ∫⁻ x in S k, torusPowerWeight x₀ β x
      _ ≤ ∫⁻ _ in S k, ENNReal.ofReal ((R / 2) ^ β * ((2 : ℝ) ^ (-β)) ^ k) :=
        setLIntegral_mono measurable_const hup
      _ ≤ ENNReal.ofReal ((R / 2) ^ β * ((2 : ℝ) ^ (-β)) ^ k) *
            ENNReal.ofReal ((2 * R) ^ n * ((2 : ℝ) ^ (-(n : ℝ))) ^ k) := by
        rw [setLIntegral_const]; exact mul_le_mul_right hvol _
      _ = ENNReal.ofReal (2 ^ ((n : ℝ) - β) * R ^ ((n : ℝ) + β) * q ^ k) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [q]
        rw [div_eq_mul_inv R 2, Real.mul_rpow hR.le (by positivity), Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, mul_pow 2 R n, ← Real.rpow_natCast 2 n,
          ← Real.rpow_natCast R n, show ((R ^ β * 2 ^ (-β)) * (2 ^ (-β)) ^ k) *
            ((2 ^ (n : ℝ) * R ^ (n : ℝ)) * (2 ^ (-(n : ℝ))) ^ k) =
            (2 ^ (n : ℝ) * 2 ^ (-β)) * (R ^ (n : ℝ) * R ^ β) *
            (2 ^ (-(n : ℝ)) * 2 ^ (-β)) ^ k by rw [mul_pow]; ring,
          ← Real.rpow_add zero_lt_two, ← Real.rpow_add hR, ← Real.rpow_add zero_lt_two]
        ring_nf
  calc ∫⁻ x in Metric.ball x₀ R, torusPowerWeight x₀ β x
    _ ≤ ∑' k : ℕ, ∫⁻ x in S k, torusPowerWeight x₀ β x :=
      (setLIntegral_congr hae_diff).trans_le <|
        (lintegral_mono' (Measure.restrict_mono hcover le_rfl) le_rfl).trans
          (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 ^ ((n : ℝ) - β) * R ^ ((n : ℝ) + β) * q ^ k) := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
      exact iSup_mono fun M ↦ Finset.sum_le_sum fun k _ ↦ hshell k
    _ = ENNReal.ofReal ((2 ^ ((n : ℝ) - β) / (1 - q)) * R ^ ((n : ℝ) + β)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((summable_geometric_of_lt_one hq0.le hq1).mul_left _),
        tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
      congr 1; ring

private lemma setLAverage_torusPowerWeight_neg_le {n : ℕ} (hn : 0 < n)
    (x₀ : UnitAddTorus (Fin n)) {β : ℝ} (hβ_gt : -(n : ℝ) < β) (hβ_neg : β < 0) :
    ∃ C > 0, ∀ (x : UnitAddTorus (Fin n)) {r : ℝ}, 0 < r → r ≤ 1 / 2 →
      ⨍⁻ y in Metric.ball x r, torusPowerWeight x₀ β y ≤
        ENNReal.ofReal (C * max (dist x x₀) r ^ β) := by
  let C₁ : ℝ := 2 ^ ((n : ℝ) - β) / (1 - 2 ^ (-((n : ℝ) + β)))
  have hC₁ : 0 < C₁ := div_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
  let C : ℝ := max (2 ^ (-β)) (C₁ * 3 ^ ((n : ℝ) + β) * (2⁻¹ : ℝ) ^ n * max 1 (2 ^ (-β)))
  have hC : 0 < C := (Real.rpow_pos_of_pos zero_lt_two _).trans_le (le_max_left _ _)
  refine ⟨C, hC, fun x {r} hr hr_half ↦ ?_⟩
  have hvol : volume (Metric.ball x r) = ENNReal.ofReal ((2 * r) ^ n) := by
    rw [volume_ball x hr, min_eq_right (by linarith), ENNReal.ofReal_pow (by positivity)]
  by_cases hfar : 2 * r ≤ dist x x₀
  · have hmax : max (dist x x₀) r = dist x x₀ := max_eq_left (by linarith)
    have hpt : ∀ y ∈ Metric.ball x r,
        torusPowerWeight x₀ β y ≤ ENNReal.ofReal (2 ^ (-β) * dist x x₀ ^ β) := fun y hy ↦ by
      have hd_ge : dist x x₀ / 2 ≤ dist y x₀ := by
        have htri : dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
        have hyx : dist x y < r := by rw [dist_comm]; exact mem_ball.mp hy
        linarith
      refine ENNReal.ofReal_le_ofReal <| (Real.rpow_le_rpow_of_nonpos (by linarith) hd_ge
        hβ_neg.le).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by positivity),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
    rw [hmax, setLAverage_eq]
    calc (∫⁻ y in Metric.ball x r, torusPowerWeight x₀ β y) / volume (Metric.ball x r)
      _ ≤ (ENNReal.ofReal (2 ^ (-β) * dist x x₀ ^ β) * volume (Metric.ball x r)) /
            volume (Metric.ball x r) := by
        gcongr
        exact (setLIntegral_mono measurable_const hpt).trans_eq (setLIntegral_const _ _)
      _ = ENNReal.ofReal (2 ^ (-β) * dist x x₀ ^ β) :=
        ENNReal.mul_div_cancel_right (volume_ball_pos_and_lt_top x hr).1.ne'
          (volume_ball_pos_and_lt_top x hr).2.ne
      _ ≤ ENNReal.ofReal (C * dist x x₀ ^ β) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
  · push Not at hfar
    have hsub : Metric.ball x r ⊆ Metric.ball x₀ (3 * r) := fun y hy ↦
      mem_ball.mpr ((dist_triangle y x x₀).trans_lt
        ((add_lt_add (mem_ball.mp hy) hfar).trans_eq (by ring)))
    have hmax_pos : 0 < max (dist x x₀) r := hr.trans_le (le_max_right _ _)
    have hr_pow : r ^ β ≤ max 1 (2 ^ (-β)) * max (dist x x₀) r ^ β := by
      calc r ^ β = 2 ^ (-β) * (2 * r) ^ β := by
            rw [Real.mul_rpow zero_le_two hr.le, ← mul_assoc, ← Real.rpow_add zero_lt_two,
              neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ max 1 (2 ^ (-β)) * max (dist x x₀) r ^ β :=
          mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow_of_nonpos hmax_pos (max_le hfar.le (by linarith)) hβ_neg.le)
            (Real.rpow_nonneg (by positivity) _) (by positivity)
    have hc_pos : 0 ≤ C₁ * 3 ^ ((n : ℝ) + β) * (2⁻¹ : ℝ) ^ n :=
      mul_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg (by norm_num) _)) (by positivity)
    rw [setLAverage_eq, hvol, ENNReal.div_eq_inv_mul,
      ← ENNReal.ofReal_inv_of_pos (pow_pos (by positivity) n)]
    calc ENNReal.ofReal (((2 * r) ^ n)⁻¹) * ∫⁻ y in Metric.ball x r, torusPowerWeight x₀ β y
      _ ≤ ENNReal.ofReal (((2 * r) ^ n)⁻¹) *
            ENNReal.ofReal (C₁ * (3 * r) ^ ((n : ℝ) + β)) :=
        mul_le_mul_right ((lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans
          (setLIntegral_torusPowerWeight_ball_le hn x₀ hβ_gt hβ_neg (by positivity))) _
      _ = ENNReal.ofReal ((C₁ * 3 ^ ((n : ℝ) + β) * (2⁻¹ : ℝ) ^ n) * r ^ β) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow (by norm_num) hr.le, Real.rpow_add hr, Real.rpow_natCast r n,
          mul_pow 2 r n, mul_inv, inv_pow]
        field_simp [hr.ne']
      _ ≤ ENNReal.ofReal (C * max (dist x x₀) r ^ β) := ENNReal.ofReal_le_ofReal <|
        (mul_le_mul_of_nonneg_left hr_pow hc_pos).trans <| by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hmax_pos.le _)

/-- **Necessary and sufficient $A_1(\mathbb{T}^n)$ condition for toroidal power weights**
($n \ge 1$): $d(\cdot, x_0)^\alpha \in A_1(\mathbb{T}^n) \iff -n < \alpha \le 0$. -/
theorem isMuckenhouptOne_torusPowerWeight_iff {n : ℕ} (hn : 0 < n)
    (x₀ : UnitAddTorus (Fin n)) (α : ℝ) :
    IsMuckenhouptOne volume (torusPowerWeight x₀ α) ↔ -(n : ℝ) < α ∧ α ≤ 0 := by
  refine ⟨fun hw ↦ ⟨?_, ?_⟩, fun ⟨hα_gt, hα_le⟩ ↦ ?_⟩
  · by_contra hle; push Not at hle
    have hfin := lintegral_lt_top_of_isMuckenhouptWeight one_lt_two
      (hw.isMuckenhouptWeight one_lt_two)
    have htop := setLIntegral_torusPowerWeight_ball_eq_top hn x₀ hle zero_lt_one
    rw [ball_eq_univ_of_half_lt x₀ (by norm_num), setLIntegral_univ] at htop
    exact hfin.ne htop
  · by_contra hpos; push Not at hpos
    obtain ⟨A, hbound⟩ := hw.2.2
    let y₀ : UnitAddTorus (Fin n) := fun i ↦ x₀ i + ((1 / 2 : ℝ) : UnitAddCircle)
    have hy₀ : 1 / 4 ≤ dist y₀ x₀ := by
      refine le_trans ?_ (dist_le_pi_dist y₀ x₀ ⟨0, hn⟩)
      dsimp [y₀]
      rw [dist_eq_norm, show x₀ ⟨0, hn⟩ + ((1 / 2 : ℝ) : UnitAddCircle) - x₀ ⟨0, hn⟩ =
          ((1 / 2 : ℝ) : UnitAddCircle) by abel,
        (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by norm_num)]
      norm_num
    set m₀ : ℝ≥0∞ := ∫⁻ z in Metric.ball y₀ (1 / 8), torusPowerWeight x₀ α z
    have hm₀_pos : 0 < m₀ := by
      have hlow : ∀ z ∈ Metric.ball y₀ (1 / 8),
          ENNReal.ofReal ((1 / 8 : ℝ) ^ α) ≤ torusPowerWeight x₀ α z := fun z hz ↦ by
        have htri : dist y₀ x₀ ≤ dist y₀ z + dist z x₀ := dist_triangle y₀ z x₀
        have hzy : dist y₀ z < 1 / 8 := by rw [dist_comm]; exact mem_ball.mp hz
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (by linarith) hpos.le)
      calc (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 8 : ℝ) ^ α) * volume (Metric.ball y₀ (1 / 8)) :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
              (volume_ball_pos_and_lt_top y₀ (by positivity)).1.ne'
        _ = ∫⁻ _ in Metric.ball y₀ (1 / 8), ENNReal.ofReal ((1 / 8 : ℝ) ^ α) :=
            (setLIntegral_const _ _).symm
        _ ≤ m₀ := setLIntegral_mono (measurable_and_ae_pos_lt_top_torusPowerWeight hn x₀ α).1 hlow
    have hmt : m₀ ≠ ⊤ := ne_top_of_le_ne_top
      (lintegral_lt_top_of_isMuckenhouptWeight one_lt_two (hw.isMuckenhouptWeight one_lt_two)).ne
      (setLIntegral_le_lintegral _ _)
    let m₁ : ℝ := min 1 m₀.toReal
    have hm₁_pos : 0 < m₁ := lt_min zero_lt_one (ENNReal.toReal_pos hm₀_pos.ne' hmt)
    let δ : ℝ := (m₁ / (2 * ((A : ℝ) + 1))) ^ (1 / α)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hm₁_pos (by positivity)) _
    have hae_ball : ∃ z ∈ Metric.ball x₀ δ,
        TauCeti.uncenteredMaximalFunction volume (torusPowerWeight x₀ α) z ≤
          (A : ℝ≥0∞) * torusPowerWeight x₀ α z := by
      by_contra hnone; push Not at hnone
      exact (volume_ball_pos_and_lt_top x₀ hδ_pos).1.ne' <| measure_mono_null
        (fun z hz ↦ (not_le.mpr (hnone z hz))) (ae_iff.mp hbound)
    obtain ⟨z, hzB, hz_le⟩ := hae_ball
    have hball1 : Metric.ball x₀ 1 = Set.univ := ball_eq_univ_of_half_lt x₀ (by norm_num)
    have hmax_ge : ENNReal.ofReal m₁ ≤
        TauCeti.uncenteredMaximalFunction volume (torusPowerWeight x₀ α) z := by
      calc ENNReal.ofReal m₁ ≤ ENNReal.ofReal m₀.toReal :=
          ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = m₀ := ENNReal.ofReal_toReal hmt
        _ ≤ ∫⁻ u in Set.univ, torusPowerWeight x₀ α u :=
            lintegral_mono' (Measure.restrict_mono (subset_univ _) le_rfl) le_rfl
        _ = ⨍⁻ u in Metric.ball x₀ 1, ‖torusPowerWeight x₀ α u‖ₑ := by
            rw [hball1, setLAverage_eq, measure_univ, div_one]; simp
        _ ≤ TauCeti.uncenteredMaximalFunction volume (torusPowerWeight x₀ α) z :=
            TauCeti.setLAverage_le_uncenteredMaximalFunction volume (torusPowerWeight x₀ α)
              (by rw [hball1]; trivial)
    have hwz_lt : (A : ℝ≥0∞) * torusPowerWeight x₀ α z < ENNReal.ofReal m₁ := by
      have hpow_lt : dist z x₀ ^ α ≤ m₁ / (2 * ((A : ℝ) + 1)) :=
        (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hzB).le hpos.le).trans_eq
          (by dsimp [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpos.ne',
            Real.rpow_one])
      calc (A : ℝ≥0∞) * torusPowerWeight x₀ α z
        _ ≤ ENNReal.ofReal ((A : ℝ) + 1) * ENNReal.ofReal (m₁ / (2 * ((A : ℝ) + 1))) :=
          mul_le_mul (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal (by linarith))
            (ENNReal.ofReal_le_ofReal hpow_lt) zero_le zero_le
        _ = ENNReal.ofReal (m₁ / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [(by positivity : (0 : ℝ) < (A : ℝ) + 1).ne']
        _ < ENNReal.ofReal m₁ := ENNReal.ofReal_lt_ofReal_iff hm₁_pos |>.mpr (half_lt_self hm₁_pos)
    exact (hmax_ge.trans hz_le).not_gt hwz_lt
  · rcases eq_or_lt_of_le hα_le with rfl | hα_neg
    · simpa [show torusPowerWeight x₀ 0 = fun _ ↦ (1 : ℝ≥0∞) by
          ext x; exact torusPowerWeight_zero_exp x₀ x] using
        isMuckenhouptOne_const (volume : Measure (UnitAddTorus (Fin n))) zero_lt_one
          ENNReal.one_lt_top
    · have hmeas := measurable_and_ae_pos_lt_top_torusPowerWeight hn x₀ α
      obtain ⟨C, hC, hsmall⟩ := setLAverage_torusPowerWeight_neg_le hn x₀ hα_gt hα_neg
      let C₁ : ℝ := 2 ^ ((n : ℝ) - α) / (1 - 2 ^ (-((n : ℝ) + α)))
      have hint_univ : ∫⁻ y, torusPowerWeight x₀ α y ≤ ENNReal.ofReal C₁ := by
        have hle := setLIntegral_torusPowerWeight_ball_le hn x₀ hα_gt hα_neg zero_lt_one
        rwa [ball_eq_univ_of_half_lt x₀ (by norm_num), setLIntegral_univ,
          Real.one_rpow, mul_one] at hle
      let K : ℝ≥0 := ⟨max (2 ^ (-α) * C) C₁, le_trans (by positivity) (le_max_left _ _)⟩
      refine ⟨hmeas.1.aemeasurable, hmeas.2, K, ?_⟩
      have hnull : ∀ᵐ z ∂volume, z ≠ x₀ := by
        rw [ae_iff]; simpa [Classical.not_not] using volume_singleton_eq_zero hn x₀
      filter_upwards [hnull] with z hz0
      refine TauCeti.uncenteredMaximalFunction_le fun x r hzx ↦ ?_
      simp only [eNorm_eq_self]
      have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hzx)
      have hdz_pos : 0 < dist z x₀ := dist_pos.mpr hz0
      by_cases hr_half : r ≤ 1 / 2
      · have hdz_le : dist z x₀ ≤ 2 * max (dist x x₀) r :=
          (dist_triangle z x x₀).trans <| (add_le_add_left (mem_ball.mp hzx).le _).trans <|
            (add_le_add (le_max_right _ _) (le_max_left _ _)).trans_eq (two_mul _).symm
        have hpow : max (dist x x₀) r ^ α ≤ 2 ^ (-α) * dist z x₀ ^ α := by
          have h1 := Real.rpow_le_rpow_of_nonpos hdz_pos hdz_le hα_neg.le
          rw [Real.mul_rpow zero_le_two (hr.le.trans (le_max_right _ _))] at h1
          calc max (dist x x₀) r ^ α = 2 ^ (-α) * (2 ^ α * max (dist x x₀) r ^ α) := by
                rw [← mul_assoc, ← Real.rpow_add zero_lt_two, neg_add_cancel,
                  Real.rpow_zero, one_mul]
            _ ≤ 2 ^ (-α) * dist z x₀ ^ α := mul_le_mul_of_nonneg_left h1 (by positivity)
        calc ⨍⁻ y in Metric.ball x r, torusPowerWeight x₀ α y
          _ ≤ ENNReal.ofReal (C * max (dist x x₀) r ^ α) := hsmall x hr hr_half
          _ ≤ ENNReal.ofReal ((K : ℝ) * dist z x₀ ^ α) := ENNReal.ofReal_le_ofReal <|
            (mul_le_mul_of_nonneg_left hpow hC.le).trans <| by
              rw [← mul_assoc, mul_comm C]
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hdz_pos.le _)
          _ = (K : ℝ≥0∞) * torusPowerWeight x₀ α z := by
            rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]; rfl
      · push Not at hr_half
        have hwz_ge1 : (1 : ℝ) ≤ dist z x₀ ^ α := by
          have hle1 : dist z x₀ ≤ 1 := (dist_le_half z x₀).trans (by norm_num)
          simpa using Real.rpow_le_rpow_of_nonpos hdz_pos hle1 hα_neg.le
        rw [ball_eq_univ_of_half_lt x hr_half, setLAverage_eq, Measure.restrict_univ, measure_univ,
          div_one]
        refine hint_univ.trans ?_
        change ENNReal.ofReal C₁ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (dist z x₀ ^ α)
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal <| (le_max_right _ _).trans
          (le_mul_of_one_le_right K.coe_nonneg hwz_ge1)

/-- **Necessary and sufficient $A_p(\mathbb{T}^n)$ condition for toroidal power weights**
($n \ge 1$, $1 < p$): $d(\cdot, x_0)^\alpha \in A_p(\mathbb{T}^n) \iff -n < \alpha < n(p - 1)$. -/
theorem isMuckenhouptWeight_torusPowerWeight_iff {n : ℕ} (hn : 0 < n)
    (x₀ : UnitAddTorus (Fin n)) {p : ℝ} (hp : 1 < p) (α : ℝ) :
    IsMuckenhouptWeight volume p (torusPowerWeight x₀ α) ↔
      -(n : ℝ) < α ∧ α < (n : ℝ) * (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let p' : ℝ := p / (p - 1)
  have hp' : 1 < p' := (one_lt_div hp1).mpr (by linarith)
  have hpq : p.HolderConjugate p' :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr (by simp [p'])
  have hnull : ∀ᵐ x ∂volume, x ≠ x₀ := by
    rw [ae_iff]; simpa [Classical.not_not] using volume_singleton_eq_zero hn x₀
  have hdual_ae : ∀ γ δ : ℝ, (fun x ↦ torusPowerWeight x₀ γ x ^ δ) =ᵐ[volume]
      torusPowerWeight x₀ (γ * δ) := fun γ δ ↦ hnull.mono fun x hx ↦ by
    change ENNReal.ofReal (dist x x₀ ^ γ) ^ δ = ENNReal.ofReal (dist x x₀ ^ (γ * δ))
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (dist_pos.mpr hx) _),
      ← Real.rpow_mul dist_nonneg]
  refine ⟨fun hw ↦ ⟨?_, ?_⟩, fun ⟨hα_gt, hα_lt⟩ ↦ ?_⟩
  · by_contra hle; push Not at hle
    have hfin := lintegral_lt_top_of_isMuckenhouptWeight hp hw
    have htop := setLIntegral_torusPowerWeight_ball_eq_top hn x₀ hle zero_lt_one
    rw [ball_eq_univ_of_half_lt x₀ (by norm_num), setLIntegral_univ] at htop
    exact hfin.ne htop
  · by_contra hge; push Not at hge
    have hσ : IsMuckenhouptWeight volume p' (torusPowerWeight x₀ (α * (-(1 / (p - 1))))) :=
      ((isMuckenhouptWeight_dual_iff hpq hw.1 hw.2.1).mpr hw).congr_ae
        (hdual_ae α (-(1 / (p - 1))))
    have hle : α * (-(1 / (p - 1))) ≤ -(n : ℝ) := by
      have h1 : (n : ℝ) ≤ α / (p - 1) := (le_div_iff₀ hp1).mpr hge
      linarith [show α * (-(1 / (p - 1))) = -(α / (p - 1)) by ring]
    have hfin := lintegral_lt_top_of_isMuckenhouptWeight hp' hσ
    have htop := setLIntegral_torusPowerWeight_ball_eq_top hn x₀ hle zero_lt_one
    rw [ball_eq_univ_of_half_lt x₀ (by norm_num), setLIntegral_univ] at htop
    exact hfin.ne htop
  · rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
    · exact ((isMuckenhouptOne_torusPowerWeight_iff hn x₀ α).mpr ⟨hα_gt, hα_neg.le⟩
        ).isMuckenhouptWeight hp
    · simpa [show torusPowerWeight x₀ 0 = fun _ ↦ (1 : ℝ≥0∞) by
          ext x; exact torusPowerWeight_zero_exp x₀ x] using
        isMuckenhouptWeight_const (volume : Measure (UnitAddTorus (Fin n))) hp zero_lt_one
          ENNReal.one_lt_top
    · let γ : ℝ := -(α / (p - 1))
      have hγ_gt : -(n : ℝ) < γ := by dsimp [γ]; linarith [(div_lt_iff₀ hp1).mpr hα_lt]
      have hγ_neg : γ ≤ 0 := neg_nonpos.mpr (div_nonneg hα_pos.le hp1.le)
      have hu1 : IsMuckenhouptWeight volume p' (torusPowerWeight x₀ γ) :=
        ((isMuckenhouptOne_torusPowerWeight_iff hn x₀ γ).mpr
          ⟨hγ_gt, hγ_neg⟩).isMuckenhouptWeight hp'
      have hexp : γ * (-(1 / (p' - 1))) = α := by dsimp [γ, p']; field_simp [hp1.ne']; ring
      exact ((isMuckenhouptWeight_dual_iff hpq.symm hu1.1 hu1.2.1).mpr hu1).congr_ae
        ((hdual_ae γ (-(1 / (p' - 1)))).trans (by rw [hexp]))

/-- Helper: product of two $A_p(\mathbb{T}^n)$ weights separated by an open ball $B(x_0, r_0)$
($0 < r_0$) on which $W$ is pinched and outside $B(x_0, r_0 / 2)$ $w$ is pinched. -/
private lemma isMuckenhouptWeight_mul_of_separated {n : ℕ} {p : ℝ} (hp : 1 < p)
    {W w : UnitAddTorus (Fin n) → ℝ≥0∞} (hW : IsMuckenhouptWeight volume p W)
    (hw : IsMuckenhouptWeight volume p w) (x₀ : UnitAddTorus (Fin n)) {r₀ a₁ b₁ a₂ b₂ : ℝ}
    (hr₀ : 0 < r₀) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hpinch₁ : ∀ y ∈ Metric.ball x₀ r₀, ENNReal.ofReal a₁ ≤ W y ∧ W y ≤ ENNReal.ofReal b₁)
    (hpinch₂ : ∀ y ∉ Metric.ball x₀ (r₀ / 2), ENNReal.ofReal a₂ ≤ w y ∧ w y ≤ ENNReal.ofReal b₂) :
    IsMuckenhouptWeight volume p (fun x ↦ W x * w x) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let ν : ℝ := -(1 / (p - 1))
  have hν_neg : ν < 0 := neg_neg_of_pos (one_div_pos.mpr hp1)
  have hmeas : AEMeasurable (fun x ↦ W x * w x) volume := hW.1.mul hw.1
  have hae_pos : ∀ᵐ x ∂volume, 0 < W x * w x ∧ W x * w x < ⊤ :=
    (hW.2.1.and hw.2.1).mono fun x ⟨h1, h2⟩ ↦
      ⟨ENNReal.mul_pos h1.1.ne' h2.1.ne', ENNReal.mul_lt_top h1.2 h2.2⟩
  have hae_split : (fun y ↦ (W y * w y) ^ ν) =ᵐ[volume] fun y ↦ W y ^ ν * w y ^ ν :=
    (hW.2.1.and hw.2.1).mono fun y ⟨h1, h2⟩ ↦ by
      dsimp; exact ENNReal.mul_rpow_of_ne_top h1.2.ne h2.2.ne ν
  have hgl_mul : ∀ (U V : UnitAddTorus (Fin n) → ℝ≥0∞) (B₁ B₂ : ℝ),
      AEMeasurable U volume → AEMeasurable V volume →
      ∫⁻ x, U x < ⊤ → ∫⁻ x, V x < ⊤ →
      (∀ y ∈ Metric.ball x₀ (r₀ / 2), U y ≤ ENNReal.ofReal B₁) →
      (∀ y ∉ Metric.ball x₀ (r₀ / 2), V y ≤ ENNReal.ofReal B₂) →
      ∫⁻ y, U y * V y < ⊤ := fun U V B₁ B₂ _ hVm hU hV hUB hVB ↦ by
    have hle : ∀ y, U y * V y ≤ ENNReal.ofReal B₁ * V y + ENNReal.ofReal B₂ * U y := fun y ↦ by
      by_cases hy : y ∈ Metric.ball x₀ (r₀ / 2)
      · exact (mul_le_mul_left (hUB y hy) _).trans le_self_add
      · exact (mul_comm (U y) (V y) ▸ mul_le_mul_left (hVB y hy) _).trans le_add_self
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_add_left' (hVm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU⟩
  have hG1 : ∫⁻ y, W y * w y < ⊤ := hgl_mul W w b₁ b₂ hW.1 hw.1
    (lintegral_lt_top_of_isMuckenhouptWeight hp hW) (lintegral_lt_top_of_isMuckenhouptWeight hp hw)
    (fun y hy ↦ (hpinch₁ y (Metric.ball_subset_ball (by linarith) hy)).2)
    (fun y hy ↦ (hpinch₂ y hy).2)
  have hdual_W : IsMuckenhouptWeight volume (p / (p - 1)) (fun y ↦ W y ^ ν) :=
    (isMuckenhouptWeight_dual_iff hpq hW.1 hW.2.1).mpr hW
  have hdual_w : IsMuckenhouptWeight volume (p / (p - 1)) (fun y ↦ w y ^ ν) :=
    (isMuckenhouptWeight_dual_iff hpq hw.1 hw.2.1).mpr hw
  have hG2 : ∫⁻ y, (W y * w y) ^ ν < ⊤ := by
    rw [lintegral_congr_ae hae_split]
    exact hgl_mul (fun y ↦ W y ^ ν) (fun y ↦ w y ^ ν) (a₁ ^ ν) (a₂ ^ ν)
      hdual_W.1 hdual_w.1
      (lintegral_lt_top_of_isMuckenhouptWeight ((one_lt_div hp1).mpr (by linarith)) hdual_W)
      (lintegral_lt_top_of_isMuckenhouptWeight ((one_lt_div hp1).mpr (by linarith)) hdual_w)
      (fun y hy ↦ by
        have hlo := (hpinch₁ y (Metric.ball_subset_ball (by linarith) hy)).1
        dsimp [ν]; rw [ENNReal.rpow_neg]
        refine (ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hlo (one_div_pos.mpr hp1).le)).trans_eq
          ?_
        rw [← ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos ha₁])
      (fun y hy ↦ by
        have hlo := (hpinch₂ y hy).1
        dsimp [ν]; rw [ENNReal.rpow_neg]
        refine (ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hlo (one_div_pos.mpr hp1).le)).trans_eq
          ?_
        rw [← ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos ha₂])
  refine ⟨hmeas, hae_pos, ?_⟩
  let K_big : ℝ≥0∞ :=
    ((∫⁻ y, W y * w y) * (∫⁻ y, (W y * w y) ^ ν) ^ (p - 1)) /
      (ENNReal.ofReal (min 1 (2 * (r₀ / 4))) ^ n) ^ p
  have hv₀ : ENNReal.ofReal (min 1 (2 * (r₀ / 4))) ^ n ≠ 0 :=
    ENNReal.pow_ne_zero (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (by positivity))).ne' n
  have hK_big_top : K_big < ⊤ := ENNReal.div_lt_top
    (ENNReal.mul_lt_top hG1 (ENNReal.rpow_lt_top_of_nonneg hp1.le hG2.ne)).ne
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hv₀)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne).ne'
  let c₁ : ℝ≥0∞ := ENNReal.ofReal b₁ / ENNReal.ofReal a₁
  let c₂ : ℝ≥0∞ := ENNReal.ofReal b₂ / ENNReal.ofReal a₂
  let K_small : ℝ≥0∞ :=
    max (c₁ ^ p * muckenhouptConst volume p w) (c₂ ^ p * muckenhouptConst volume p W)
  have hc₁_top : c₁ < ⊤ := ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr ha₁).ne'
  have hc₂_top : c₂ < ⊤ := ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr ha₂).ne'
  have hK_small_top : K_small < ⊤ := max_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hc₁_top.ne) hw.2.2)
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hc₂_top.ne) hW.2.2)
  have hpow_add : ∀ a : ℝ≥0∞, a ≠ 0 → a ≠ ⊤ → a * a ^ (p - 1) = a ^ p := fun a ha0 hat ↦ by
    have h := (ENNReal.rpow_add (x := a) 1 (p - 1) ha0 hat).symm
    rwa [ENNReal.rpow_one, add_sub_cancel] at h
  have hpinch_ap : ∀ (U V : UnitAddTorus (Fin n) → ℝ≥0∞) (a b : ℝ) (x : UnitAddTorus (Fin n))
      (r : ℝ), 0 < r → 0 < a → 0 < b →
      (∀ y ∈ Metric.ball x r, ENNReal.ofReal a ≤ U y ∧ U y ≤ ENNReal.ofReal b) →
      (⨍⁻ y in Metric.ball x r, U y * V y) *
          (⨍⁻ y in Metric.ball x r, (U y * V y) ^ ν) ^ (p - 1) ≤
        (ENNReal.ofReal b / ENNReal.ofReal a) ^ p * muckenhouptConst volume p V :=
    fun U V a b x r hr ha _ hUV ↦ by
      have ha_pos : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr ha
      have h1 : ⨍⁻ y in Metric.ball x r, U y * V y ≤
          ENNReal.ofReal b * ⨍⁻ y in Metric.ball x r, V y := by
        rw [← TauCeti.laverage_const_mul ENNReal.ofReal_ne_top]
        exact laverage_mono_ae ((ae_restrict_iff' measurableSet_ball).mpr
          (.of_forall fun y hy ↦ mul_le_mul_left (hUV y hy).2 _))
      have h2_pt : ∀ y ∈ Metric.ball x r,
          (U y * V y) ^ ν ≤ ENNReal.ofReal a ^ ν * V y ^ ν := fun y hy ↦ by
        have hUy_pos : 0 < U y := ha_pos.trans_le (hUV y hy).1
        by_cases hVy0 : V y = 0
        · rw [hVy0, mul_zero, ENNReal.zero_rpow_of_neg hν_neg,
            ENNReal.mul_top (ENNReal.rpow_pos ha_pos ENNReal.ofReal_ne_top).ne']
        · rw [ENNReal.mul_rpow_of_ne_zero hUy_pos.ne' hVy0]
          refine mul_le_mul_left ?_ _
          dsimp [ν]; rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (hUV y hy).1 (one_div_pos.mpr hp1).le)
      have h2_avg : ⨍⁻ y in Metric.ball x r, (U y * V y) ^ ν ≤
          ENNReal.ofReal a ^ ν * ⨍⁻ y in Metric.ball x r, V y ^ ν := by
        rw [← TauCeti.laverage_const_mul (ENNReal.rpow_ne_top_of_ne_zero ha_pos.ne'
          ENNReal.ofReal_ne_top)]
        exact laverage_mono_ae ((ae_restrict_iff' measurableSet_ball).mpr (.of_forall h2_pt))
      have h2_pow : (⨍⁻ y in Metric.ball x r, (U y * V y) ^ ν) ^ (p - 1) ≤
          (ENNReal.ofReal a)⁻¹ * (⨍⁻ y in Metric.ball x r, V y ^ ν) ^ (p - 1) := by
        have ha_inv : (ENNReal.ofReal a ^ ν) ^ (p - 1) = (ENNReal.ofReal a)⁻¹ := by
          dsimp [ν]
          rw [← ENNReal.rpow_mul, show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1.ne'],
            ENNReal.rpow_neg_one]
        calc (⨍⁻ y in Metric.ball x r, (U y * V y) ^ ν) ^ (p - 1)
          _ ≤ (ENNReal.ofReal a ^ ν * ⨍⁻ y in Metric.ball x r, V y ^ ν) ^ (p - 1) :=
            ENNReal.rpow_le_rpow h2_avg hp1.le
          _ = (ENNReal.ofReal a)⁻¹ * (⨍⁻ y in Metric.ball x r, V y ^ ν) ^ (p - 1) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ha_inv]
      have hc_le : ENNReal.ofReal b * (ENNReal.ofReal a)⁻¹ ≤
          (ENNReal.ofReal b / ENNReal.ofReal a) ^ p := by
        rw [mul_comm, ← ENNReal.div_eq_inv_mul]
        have hx_in : x ∈ Metric.ball x r := mem_ball_self hr
        have hab : ENNReal.ofReal a ≤ ENNReal.ofReal b := (hUV x hx_in).1.trans (hUV x hx_in).2
        have h1_le : 1 ≤ ENNReal.ofReal b / ENNReal.ofReal a :=
          (ENNReal.le_div_iff_mul_le (Or.inl ha_pos.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
            (by simpa using hab)
        exact ENNReal.le_rpow_self_of_one_le h1_le hp.le
      calc (⨍⁻ y in Metric.ball x r, U y * V y) *
            (⨍⁻ y in Metric.ball x r, (U y * V y) ^ ν) ^ (p - 1)
        _ ≤ (ENNReal.ofReal b * ⨍⁻ y in Metric.ball x r, V y) *
              ((ENNReal.ofReal a)⁻¹ * (⨍⁻ y in Metric.ball x r, V y ^ ν) ^ (p - 1)) :=
          mul_le_mul h1 h2_pow zero_le zero_le
        _ = (ENNReal.ofReal b * (ENNReal.ofReal a)⁻¹) *
              ((⨍⁻ y in Metric.ball x r, V y) * (⨍⁻ y in Metric.ball x r, V y ^ ν) ^ (p - 1)) := by
          ring
        _ ≤ (ENNReal.ofReal b / ENNReal.ofReal a) ^ p * muckenhouptConst volume p V :=
          mul_le_mul hc_le (mul_rpow_setLAverage_le_muckenhouptConst volume p V x hr)
            zero_le zero_le
  refine lt_of_le_of_lt (muckenhouptConst_le_iff.mpr fun x {r} hr ↦ ?_)
    (max_lt hK_big_top hK_small_top)
  have hvol_pos := (volume_ball_pos_and_lt_top x hr).1
  have hvol_top := (volume_ball_pos_and_lt_top x hr).2
  by_cases hr_big : r₀ / 4 ≤ r
  · have hvol_ge : ENNReal.ofReal (min 1 (2 * (r₀ / 4))) ^ n ≤ volume (Metric.ball x r) := by
      rw [volume_ball x hr]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by linarith))) n
    calc (⨍⁻ y in Metric.ball x r, W y * w y) *
          (⨍⁻ y in Metric.ball x r, (W y * w y) ^ ν) ^ (p - 1)
      _ ≤ ((∫⁻ y, W y * w y) / volume (Metric.ball x r)) *
            ((∫⁻ y, (W y * w y) ^ ν) / volume (Metric.ball x r)) ^ (p - 1) := by
        rw [setLAverage_eq, setLAverage_eq]
        exact mul_le_mul (ENNReal.div_le_div_right (setLIntegral_le_lintegral _ _) _)
          (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (setLIntegral_le_lintegral _ _) _) hp1.le)
          zero_le zero_le
      _ = ((∫⁻ y, W y * w y) * (∫⁻ y, (W y * w y) ^ ν) ^ (p - 1)) /
            volume (Metric.ball x r) ^ p := by
        rw [ENNReal.div_rpow_of_nonneg _ _ hp1.le, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ← hpow_add _ hvol_pos.ne' hvol_top.ne,
          ENNReal.mul_inv (.inl hvol_pos.ne') (.inl hvol_top.ne)]
        ring
      _ ≤ K_big := ENNReal.div_le_div_left (ENNReal.rpow_le_rpow hvol_ge hp_pos.le) _
      _ ≤ max K_big K_small := le_max_left _ _
  · push Not at hr_big
    by_cases hhit : ∃ z ∈ Metric.ball x r, z ∈ Metric.ball x₀ (r₀ / 2)
    · obtain ⟨z, hzx, hzx₀⟩ := hhit
      have hsub : Metric.ball x r ⊆ Metric.ball x₀ r₀ := fun y hy ↦ by
        have h1 : dist y x < r := mem_ball.mp hy
        have h2 : dist x z < r := by rw [dist_comm]; exact mem_ball.mp hzx
        have h3 : dist z x₀ < r₀ / 2 := mem_ball.mp hzx₀
        exact mem_ball.mpr ((dist_triangle4 y x z x₀).trans_lt (by linarith))
      exact (hpinch_ap W w a₁ b₁ x r hr ha₁ hb₁ fun y hy ↦ hpinch₁ y (hsub hy)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · push Not at hhit
      have hsub : ∀ y ∈ Metric.ball x r, y ∉ Metric.ball x₀ (r₀ / 2) := fun y hy hy0 ↦
        hhit y hy hy0
      have hswap := hpinch_ap w W a₂ b₂ x r hr ha₂ hb₂ fun y hy ↦ hpinch₂ y (hsub y hy)
      have hcomm : ∀ y, w y * W y = W y * w y := fun y ↦ mul_comm _ _
      simp_rw [hcomm] at hswap
      exact hswap.trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma isMuckenhouptWeight_finset_prod_torusPowerWeight {n : ℕ} (hn : 0 < n)
    {ι : Type*} (s : Finset ι) {c : ι → UnitAddTorus (Fin n)}
    (hc : ∀ i ∈ s, ∀ j ∈ s, c i = c j → i = j) {p : ℝ} (hp : 1 < p) (β : ι → ℝ)
    (hβ : ∀ k ∈ s, -(n : ℝ) < β k ∧ β k < (n : ℝ) * (p - 1)) :
    IsMuckenhouptWeight volume p (fun x ↦ ∏ k ∈ s, torusPowerWeight (c k) (β k) x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using isMuckenhouptWeight_const (volume : Measure (UnitAddTorus (Fin n))) hp
      zero_lt_one ENNReal.one_lt_top
  | @insert k₀ s hk₀ ih =>
    have hW : IsMuckenhouptWeight volume p (fun x ↦ ∏ k ∈ s, torusPowerWeight (c k) (β k) x) :=
      ih (fun i hi j hj hij ↦ hc i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij)
        fun k hk ↦ hβ k (Finset.mem_insert_of_mem hk)
    have hw : IsMuckenhouptWeight volume p (torusPowerWeight (c k₀) (β k₀)) :=
      (isMuckenhouptWeight_torusPowerWeight_iff hn (c k₀) hp (β k₀)).mpr
        (hβ k₀ (Finset.mem_insert_self k₀ s))
    have hprod_eq : (fun x ↦ ∏ k ∈ insert k₀ s, torusPowerWeight (c k) (β k) x) =
        fun x ↦ (∏ k ∈ s, torusPowerWeight (c k) (β k) x) * torusPowerWeight (c k₀) (β k₀) x :=
      funext fun x ↦ by rw [Finset.prod_insert hk₀, mul_comm]
    rw [hprod_eq]
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simp only [Finset.prod_empty, one_mul]; exact hw
    · have hc_ne : ∀ k ∈ s, c k ≠ c k₀ := fun k hk heq ↦
        hk₀ (hc k (Finset.mem_insert_of_mem hk) k₀ (Finset.mem_insert_self k₀ s) heq ▸ hk)
      let dmin : ℝ := s.inf' hsne (fun k ↦ dist (c k₀) (c k))
      have hdmin : 0 < dmin := (Finset.lt_inf'_iff hsne).mpr fun k hk ↦
        dist_pos.mpr (hc_ne k hk).symm
      let r₀ : ℝ := dmin / 2
      have hr₀ : 0 < r₀ := half_pos hdmin
      have hpinch₁ : ∀ y ∈ Metric.ball (c k₀) r₀,
          ENNReal.ofReal (∏ k ∈ s, min (r₀ ^ β k) ((1 / 2 : ℝ) ^ β k)) ≤
            (∏ k ∈ s, torusPowerWeight (c k) (β k) y) ∧
          (∏ k ∈ s, torusPowerWeight (c k) (β k) y) ≤
            ENNReal.ofReal (∏ k ∈ s, max (r₀ ^ β k) ((1 / 2 : ℝ) ^ β k)) := fun y hy ↦ by
        have hfac : ∀ k ∈ s,
            ENNReal.ofReal (min (r₀ ^ β k) ((1 / 2 : ℝ) ^ β k)) ≤
              torusPowerWeight (c k) (β k) y ∧
            torusPowerWeight (c k) (β k) y ≤
              ENNReal.ofReal (max (r₀ ^ β k) ((1 / 2 : ℝ) ^ β k)) := fun k hk ↦ by
          have hd_lo : r₀ ≤ dist y (c k) := by
            have hd_ck : 2 * r₀ ≤ dist (c k₀) (c k) := by
              have := Finset.inf'_le (f := fun j ↦ dist (c k₀) (c j)) hk
              dsimp [r₀, dmin]; linarith
            have htri := dist_triangle (c k₀) y (c k)
            have hyk : dist (c k₀) y < r₀ := by rw [dist_comm]; exact mem_ball.mp hy
            linarith
          have hd_hi : dist y (c k) ≤ 1 / 2 := dist_le_half y (c k)
          refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
          · rcases le_total (β k) 0 with hle0 | hge0
            · exact (min_le_right _ _).trans
                (Real.rpow_le_rpow_of_nonpos (hr₀.trans_le hd_lo) hd_hi hle0)
            · exact (min_le_left _ _).trans (Real.rpow_le_rpow hr₀.le hd_lo hge0)
          · rcases le_total (β k) 0 with hle0 | hge0
            · exact (Real.rpow_le_rpow_of_nonpos hr₀ hd_lo hle0).trans (le_max_left _ _)
            · exact (Real.rpow_le_rpow dist_nonneg hd_hi hge0).trans (le_max_right _ _)
        rw [ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ le_min (Real.rpow_nonneg hr₀.le _)
            (Real.rpow_nonneg (by norm_num) _)),
          ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ le_max_of_le_left (Real.rpow_nonneg hr₀.le _))]
        exact ⟨Finset.prod_le_prod fun k hk ↦ (hfac k hk).1,
          Finset.prod_le_prod fun k hk ↦ (hfac k hk).2⟩
      have hpinch₂ : ∀ y ∉ Metric.ball (c k₀) (r₀ / 2),
          ENNReal.ofReal (min ((r₀ / 2) ^ β k₀) ((1 / 2 : ℝ) ^ β k₀)) ≤
            torusPowerWeight (c k₀) (β k₀) y ∧
          torusPowerWeight (c k₀) (β k₀) y ≤
            ENNReal.ofReal (max ((r₀ / 2) ^ β k₀) ((1 / 2 : ℝ) ^ β k₀)) := fun y hy ↦ by
        have hd_lo : r₀ / 2 ≤ dist y (c k₀) := not_lt.mp (mem_ball.not.mp hy)
        have hd_hi : dist y (c k₀) ≤ 1 / 2 := dist_le_half y (c k₀)
        refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
        · rcases le_total (β k₀) 0 with hle0 | hge0
          · exact (min_le_right _ _).trans
              (Real.rpow_le_rpow_of_nonpos ((half_pos hr₀).trans_le hd_lo) hd_hi hle0)
          · exact (min_le_left _ _).trans (Real.rpow_le_rpow (half_pos hr₀).le hd_lo hge0)
        · rcases le_total (β k₀) 0 with hle0 | hge0
          · exact (Real.rpow_le_rpow_of_nonpos (half_pos hr₀) hd_lo hle0).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow dist_nonneg hd_hi hge0).trans (le_max_right _ _)
      exact isMuckenhouptWeight_mul_of_separated hp hW hw (c k₀) hr₀
        (Finset.prod_pos fun k _ ↦ lt_min (Real.rpow_pos_of_pos hr₀ _)
          (Real.rpow_pos_of_pos (by norm_num) _))
        (Finset.prod_pos fun k _ ↦ lt_max_of_lt_left (Real.rpow_pos_of_pos hr₀ _))
        (lt_min (Real.rpow_pos_of_pos (half_pos hr₀) _) (Real.rpow_pos_of_pos (by norm_num) _))
        (lt_max_of_lt_left (Real.rpow_pos_of_pos (half_pos hr₀) _)) hpinch₁ hpinch₂

/-- **Necessary and sufficient $A_p(\mathbb{T}^n)$ condition for finite multi-center products of
toroidal power weights** ($n \ge 1$, $1 < p$, pairwise distinct centers $c_1, \dots, c_m$):
$\prod_{k=1}^m d(\cdot, c_k)^{\beta_k} \in A_p(\mathbb{T}^n) \iff \forall k,\; -n < \beta_k <
n(p - 1)$. -/
theorem isMuckenhouptWeight_prod_torusPowerWeight_iff {n m : ℕ} (hn : 0 < n)
    {c : Fin m → UnitAddTorus (Fin n)} (hc : Function.Injective c) {p : ℝ} (hp : 1 < p)
    (β : Fin m → ℝ) :
    IsMuckenhouptWeight volume p (fun x ↦ ∏ k : Fin m, torusPowerWeight (c k) (β k) x) ↔
      ∀ k : Fin m, -(n : ℝ) < β k ∧ β k < (n : ℝ) * (p - 1) := by
  refine ⟨fun hw k₀ ↦ ?_, fun hβ ↦
    isMuckenhouptWeight_finset_prod_torusPowerWeight hn Finset.univ
      (fun i _ j _ hij ↦ hc hij) hp β fun k _ ↦ hβ k⟩
  have hr₀ : ∃ r₀ > 0, ∀ k : Fin m, k ≠ k₀ → 2 * r₀ ≤ dist (c k₀) (c k) := by
    let s := Finset.univ.erase k₀
    rcases s.eq_empty_or_nonempty with hs | hs
    · refine ⟨1 / 4, by positivity, fun k hne ↦ ?_⟩
      exfalso; have hk : k ∈ s := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩
      rw [hs] at hk; exact Finset.notMem_empty k hk
    · refine ⟨(s.inf' hs fun k ↦ dist (c k₀) (c k)) / 2, half_pos ((Finset.lt_inf'_iff hs).mpr
        fun k hk ↦ dist_pos.mpr (fun heq ↦ (Finset.mem_erase.mp hk).1 (hc heq.symm))),
        fun k hne ↦ ?_⟩
      have hk := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩
      linarith [Finset.inf'_le (f := fun j ↦ dist (c k₀) (c j)) hk]
  obtain ⟨r₀, hr₀_pos, hr₀_sep⟩ := hr₀
  let r₁ : ℝ := min r₀ (1 / 4)
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (by positivity)
  let W_rest : UnitAddTorus (Fin n) → ℝ≥0∞ :=
    fun x ↦ ∏ k ∈ Finset.univ.erase k₀, torusPowerWeight (c k) (β k) x
  have hprod_split : (fun x ↦ ∏ k : Fin m, torusPowerWeight (c k) (β k) x) =
      fun x ↦ W_rest x * torusPowerWeight (c k₀) (β k₀) x := funext fun x ↦ by
    dsimp [W_rest]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), mul_comm]
  let a₁ : ℝ := ∏ k ∈ Finset.univ.erase k₀, min (r₁ ^ β k) ((1 / 2 : ℝ) ^ β k)
  let b₁ : ℝ := ∏ k ∈ Finset.univ.erase k₀, max (r₁ ^ β k) ((1 / 2 : ℝ) ^ β k)
  have ha₁_pos : 0 < a₁ := Finset.prod_pos fun k _ ↦ lt_min (Real.rpow_pos_of_pos hr₁_pos _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hpinch : ∀ y ∈ Metric.ball (c k₀) r₁,
      ENNReal.ofReal a₁ ≤ W_rest y ∧ W_rest y ≤ ENNReal.ofReal b₁ := fun y hy ↦ by
    have hfac : ∀ k ∈ Finset.univ.erase k₀,
        ENNReal.ofReal (min (r₁ ^ β k) ((1 / 2 : ℝ) ^ β k)) ≤ torusPowerWeight (c k) (β k) y ∧
        torusPowerWeight (c k) (β k) y ≤ ENNReal.ofReal (max (r₁ ^ β k) ((1 / 2 : ℝ) ^ β k)) :=
      fun k hk ↦ by
        have hd_lo : r₁ ≤ dist y (c k) := by
          have h1 := hr₀_sep k (Finset.mem_erase.mp hk).1
          have h2 : dist (c k₀) y < r₁ := by rw [dist_comm]; exact mem_ball.mp hy
          have h3 := dist_triangle (c k₀) y (c k)
          linarith [min_le_left r₀ (1 / 4 : ℝ)]
        have hd_hi : dist y (c k) ≤ 1 / 2 := dist_le_half y (c k)
        refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
        · rcases le_total (β k) 0 with hle0 | hge0
          · exact (min_le_right _ _).trans
              (Real.rpow_le_rpow_of_nonpos (hr₁_pos.trans_le hd_lo) hd_hi hle0)
          · exact (min_le_left _ _).trans (Real.rpow_le_rpow hr₁_pos.le hd_lo hge0)
        · rcases le_total (β k) 0 with hle0 | hge0
          · exact (Real.rpow_le_rpow_of_nonpos hr₁_pos hd_lo hle0).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow dist_nonneg hd_hi hge0).trans (le_max_right _ _)
    rw [show a₁ = ∏ k ∈ Finset.univ.erase k₀, min (r₁ ^ β k) ((1 / 2 : ℝ) ^ β k) from rfl,
      show b₁ = ∏ k ∈ Finset.univ.erase k₀, max (r₁ ^ β k) ((1 / 2 : ℝ) ^ β k) from rfl,
      ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ le_min (Real.rpow_nonneg hr₁_pos.le _)
        (Real.rpow_nonneg (by norm_num) _)),
      ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ le_max_of_le_left (Real.rpow_nonneg hr₁_pos.le _))]
    exact ⟨Finset.prod_le_prod fun k hk ↦ (hfac k hk).1,
      Finset.prod_le_prod fun k hk ↦ (hfac k hk).2⟩
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let ν : ℝ := -(1 / (p - 1))
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hfin := lintegral_lt_top_of_isMuckenhouptWeight hp hw
    have hsub :
        ∫⁻ x in Metric.ball (c k₀) r₁, ENNReal.ofReal a₁ * torusPowerWeight (c k₀) (β k₀) x ≤
        ∫⁻ x, ∏ k : Fin m, torusPowerWeight (c k) (β k) x := by
      have hmono : ∫⁻ x in Metric.ball (c k₀) r₁,
            ENNReal.ofReal a₁ * torusPowerWeight (c k₀) (β k₀) x ≤
          ∫⁻ x in Metric.ball (c k₀) r₁,
            W_rest x * torusPowerWeight (c k₀) (β k₀) x := by
        refine setLIntegral_mono (Measurable.mul
          (Finset.measurable_prod _ fun k _ ↦
            (measurable_and_ae_pos_lt_top_torusPowerWeight hn (c k) (β k)).1)
          (measurable_and_ae_pos_lt_top_torusPowerWeight hn (c k₀) (β k₀)).1) fun y hy ↦ ?_
        exact mul_le_mul_left (hpinch y hy).1 _
      rw [hprod_split]
      exact hmono.trans (setLIntegral_le_lintegral (Metric.ball (c k₀) r₁)
        (fun x ↦ W_rest x * torusPowerWeight (c k₀) (β k₀) x))
    have htop :
        ∫⁻ x in Metric.ball (c k₀) r₁, ENNReal.ofReal a₁ * torusPowerWeight (c k₀) (β k₀) x =
        ⊤ := by
      rw [lintegral_const_mul _ (measurable_and_ae_pos_lt_top_torusPowerWeight hn (c k₀) (β k₀)).1,
        setLIntegral_torusPowerWeight_ball_eq_top hn (c k₀) hle hr₁_pos,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha₁_pos).ne']
    exact hfin.ne (top_unique (htop ▸ hsub))
  · by_contra hge; push Not at hge
    have hσ := (isMuckenhouptWeight_dual_iff hpq hw.1 hw.2.1).mpr hw
    have hfin := lintegral_lt_top_of_isMuckenhouptWeight ((one_lt_div hp1).mpr (by linarith)) hσ
    have hle : β k₀ * ν ≤ -(n : ℝ) := by
      have h1 : (n : ℝ) ≤ β k₀ / (p - 1) := (le_div_iff₀ hp1).mpr hge
      linarith [show β k₀ * ν = -(β k₀ / (p - 1)) by dsimp [ν]; ring]
    have hae_ne : ∀ᵐ y ∂volume, y ≠ c k₀ := by
      rw [ae_iff]; simpa [Classical.not_not] using volume_singleton_eq_zero hn (c k₀)
    have hsub : ∫⁻ x in Metric.ball (c k₀) r₁,
          ENNReal.ofReal (b₁ ^ ν) * torusPowerWeight (c k₀) (β k₀ * ν) x ≤
        ∫⁻ x, (∏ k : Fin m, torusPowerWeight (c k) (β k) x) ^ ν := by
      have hmono : ∫⁻ x in Metric.ball (c k₀) r₁,
            ENNReal.ofReal (b₁ ^ ν) * torusPowerWeight (c k₀) (β k₀ * ν) x ≤
          ∫⁻ x in Metric.ball (c k₀) r₁,
            (∏ k : Fin m, torusPowerWeight (c k) (β k) x) ^ ν := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).mpr
          (hae_ne.mono fun y hne hy ↦ ?_))
        rw [congr_fun hprod_split y]
        have hWy : W_rest y ≤ ENNReal.ofReal b₁ := (hpinch y hy).2
        have hWt : W_rest y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hWy
        have hwt : torusPowerWeight (c k₀) (β k₀) y ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [ENNReal.mul_rpow_of_ne_top hWt hwt,
          show torusPowerWeight (c k₀) (β k₀ * ν) y = torusPowerWeight (c k₀) (β k₀) y ^ ν by
            change ENNReal.ofReal (dist y (c k₀) ^ (β k₀ * ν)) =
              ENNReal.ofReal (dist y (c k₀) ^ β k₀) ^ ν
            rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (dist_pos.mpr hne) _),
              ← Real.rpow_mul dist_nonneg]]
        refine mul_le_mul_left ?_ _
        have hb₁_pos : 0 < b₁ :=
          Finset.prod_pos fun k _ ↦ lt_max_of_lt_left (Real.rpow_pos_of_pos hr₁_pos _)
        have hinv := ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hWy (one_div_pos.mpr hp1).le)
        rw [← ENNReal.rpow_neg, ← ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos hb₁_pos] at hinv
        exact hinv
      exact hmono.trans (setLIntegral_le_lintegral (Metric.ball (c k₀) r₁)
        (fun x ↦ (∏ k : Fin m, torusPowerWeight (c k) (β k) x) ^ ν))
    have htop : ∫⁻ x in Metric.ball (c k₀) r₁,
          ENNReal.ofReal (b₁ ^ ν) * torusPowerWeight (c k₀) (β k₀ * ν) x = ⊤ := by
      have hb₁_pos : 0 < b₁ :=
        Finset.prod_pos fun k _ ↦ lt_max_of_lt_left (Real.rpow_pos_of_pos hr₁_pos _)
      rw [lintegral_const_mul _
          (measurable_and_ae_pos_lt_top_torusPowerWeight hn (c k₀) (β k₀ * ν)).1,
        setLIntegral_torusPowerWeight_ball_eq_top hn (c k₀) hle hr₁_pos,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb₁_pos ν)).ne']
    exact hfin.ne (top_unique (htop ▸ hsub))

/-- Explicit $A_2(\mathbb{T}^n)$ witness $w(x) = d(x, 0)^{n / 2}$ ($n \ge 1$). -/
theorem isMuckenhouptWeight_two_torusPowerWeight_half_dim {n : ℕ} (hn : 0 < n) :
    IsMuckenhouptWeight volume 2 (torusPowerWeight (0 : UnitAddTorus (Fin n)) ((n : ℝ) / 2)) :=
  (isMuckenhouptWeight_torusPowerWeight_iff hn (0 : UnitAddTorus (Fin n)) one_lt_two
    ((n : ℝ) / 2)).mpr ⟨by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith,
      by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith⟩

/-- Explicit failure of $d(x, 0)^{n / 2} \in A_{5/4}(\mathbb{T}^n)$ ($n \ge 1$). -/
theorem not_isMuckenhouptWeight_five_fourths_torusPowerWeight_half_dim {n : ℕ} (hn : 0 < n) :
    ¬ IsMuckenhouptWeight volume (5 / 4)
        (torusPowerWeight (0 : UnitAddTorus (Fin n)) ((n : ℝ) / 2)) := by
  rw [isMuckenhouptWeight_torusPowerWeight_iff hn (0 : UnitAddTorus (Fin n)) (by norm_num)
    ((n : ℝ) / 2)]
  rintro ⟨_, hlt⟩
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  linarith

/-- **Endpoint sharpness of Muckenhoupt power compression**: for every $n \ge 1$, there exist
$p > 1$, $\delta \in (0, 1)$, and $w \in A_p(\mathbb{T}^n)$ such that
$w^\delta \in A_{\delta p + 1 - \delta}(\mathbb{T}^n)$ while
$w \notin A_{\delta p + 1 - \delta}(\mathbb{T}^n)$. -/
theorem exists_isMuckenhouptWeight_not_compressed {n : ℕ} (hn : 0 < n) :
    ∃ (p δ : ℝ) (w : UnitAddTorus (Fin n) → ℝ≥0∞),
      1 < p ∧ 0 < δ ∧ δ < 1 ∧ IsMuckenhouptWeight volume p w ∧
        IsMuckenhouptWeight volume (δ * p + 1 - δ) (fun x ↦ w x ^ δ) ∧
        ¬ IsMuckenhouptWeight volume (δ * p + 1 - δ) w := by
  refine ⟨2, 1 / 4, torusPowerWeight 0 ((n : ℝ) / 2), one_lt_two, by norm_num, by norm_num,
    isMuckenhouptWeight_two_torusPowerWeight_half_dim hn,
    PaperLib.MeasureTheory.IsMuckenhouptWeight.rpow_compressed
      (isMuckenhouptWeight_two_torusPowerWeight_half_dim hn) one_lt_two
      (by norm_num) (by norm_num), ?_⟩
  rw [show (1 / 4 : ℝ) * 2 + 1 - 1 / 4 = 5 / 4 by norm_num]
  exact not_isMuckenhouptWeight_five_fourths_torusPowerWeight_half_dim hn

end TorusPowerWeights

/-! ### 2. Rubio de Francia Variable-Exponent Extrapolation on $\mathbb{T}^n$ -/

section Extrapolation

/-- **Rubio de Francia variable-exponent extrapolation on $\mathbb{T}^n$**: if a pair $(F, G)$ of
almost everywhere measurable functions satisfies $\int F^{p_0} w \le K([w]_{A_1}) \int G^{p_0} w$
for every $w \in A_1(\mathbb{T}^n)$ (with $K$ monotone and finite on $[0, \infty)$), and
$p \in \mathcal{P}(\mathbb{T}^n)$ satisfies $p_0 < p_-$ and $(p(\cdot)/p_0)' \in
\mathcal{B}(\mathbb{T}^n)$, then $\|F\|_{L^{p(\cdot)}(\mathbb{T}^n)} \le C
\|G\|_{L^{p(\cdot)}(\mathbb{T}^n)}$ with $C$ depending only on $p_0$, $p$, and $K$ (without any
a priori finiteness assumption on $\|F\|_{L^{p(\cdot)}(\mathbb{T}^n)}$). -/
theorem torus_extrapolation_of_conj_div_memTorusClassB {n : ℕ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    {K : ℝ≥0∞ → ℝ≥0∞} (hK_mono : Monotone K) (hK_fin : ∀ r : ℝ≥0∞, r < ⊤ → K r < ⊤)
    {p : UnitAddTorus (Fin n) → ℝ} (hp : MemTorusP p) (hp₀_lt : p₀ < torusExpInf p)
    (hq'_B : MemTorusClassB (torusConjExponent (fun x ↦ p x / p₀))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F G : UnitAddTorus (Fin n) → ℝ≥0∞},
      AEMeasurable F volume → AEMeasurable G volume →
      (∀ w : UnitAddTorus (Fin n) → ℝ≥0∞, IsMuckenhouptOne volume w →
        ∫⁻ x, F x ^ p₀ * w x ≤ K (muckenhouptOneConst volume w) * ∫⁻ x, G x ^ p₀ * w x) →
      torusVarLpNormENNReal p F ≤ ENNReal.ofReal C * torusVarLpNormENNReal p G := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans hp₀
  let q : UnitAddTorus (Fin n) → ℝ := fun x ↦ p x / p₀
  have hq : MemTorusP q := hp.div_const hp₀0 hp₀_lt
  obtain ⟨B₀, _, hB_bound⟩ := hq'_B.exists_bound_forall
  let B : ℝ := max 1 B₀
  have hB0 : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hM_bound : ∀ u : UnitAddTorus (Fin n) → ℝ≥0∞,
      torusVarLpNormENNReal (torusConjExponent q) (TauCeti.uncenteredMaximalFunction volume u) ≤
        ENNReal.ofReal B * torusVarLpNormENNReal (torusConjExponent q) u := fun u ↦
    (hB_bound u).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  let KB : ℝ := (K (ENNReal.ofReal (2 * B))).toReal + 1
  refine ⟨(8 * KB) ^ (1 / p₀), Real.rpow_pos_of_pos
    (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)) _,
    fun {F G} hFm hGm hw_hyp ↦ ?_⟩
  by_cases hGt : torusVarLpNormENNReal p G = ⊤
  · rw [hGt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
      (mul_pos (by norm_num)
        (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)) _)).ne']
    exact le_top
  · have hnorm_pow : ∀ H : UnitAddTorus (Fin n) → ℝ≥0∞,
        torusVarLpNormENNReal q (fun x ↦ H x ^ p₀) = torusVarLpNormENNReal p H ^ p₀ := fun H ↦ by
      rw [torusVarLpNormENNReal_rpow hp₀0,
        show (fun x ↦ p₀ * q x) = p from funext fun x ↦ mul_div_cancel₀ (p x) hp₀0.ne']
    let F₀ : UnitAddTorus (Fin n) → ℝ≥0∞ := hFm.mk F
    have hF₀_ae : F =ᵐ[volume] F₀ := hFm.ae_eq_mk
    let FN : ℕ → UnitAddTorus (Fin n) → ℝ≥0∞ := fun N x ↦ min (F₀ x) (N : ℝ≥0∞)
    have hFN_bound : ∀ N : ℕ, torusVarLpNormENNReal q (fun x ↦ FN N x ^ p₀) ≤
        ENNReal.ofReal (8 * KB) * torusVarLpNormENNReal p G ^ p₀ := fun N ↦ by
      have hFN_m : Measurable fun x ↦ FN N x ^ p₀ :=
        measurable_ennreal_rpow_of_pos (hFm.measurable_mk.min measurable_const)
          measurable_const fun _ ↦ hp₀0
      have hFN_lt : torusVarLpNormENNReal q (fun x ↦ FN N x ^ p₀) < ⊤ := by
        refine lt_of_le_of_lt (torusVarLpNormENNReal_mono
          (fun x ↦ (hq.memTorusP1.memTorusP0.pos x).le)
          fun x ↦ ENNReal.rpow_le_rpow (min_le_right _ _) hp₀0.le) ?_
        rw [show (fun _ : UnitAddTorus (Fin n) ↦ (N : ℝ≥0∞) ^ p₀) = fun _ ↦ (N : ℝ≥0∞) ^ p₀ * 1
          by ext; simp, torusVarLpNormENNReal_const_mul hq.memTorusP1.memTorusP0.pos
            (ENNReal.rpow_ne_top_of_nonneg hp₀0.le (ENNReal.natCast_ne_top N)),
          torusVarLpNormENNReal_one hq.memTorusP1.memTorusP0, mul_one]
        exact lt_top_iff_ne_top.mpr
          (ENNReal.rpow_ne_top_of_nonneg hp₀0.le (ENNReal.natCast_ne_top N))
      refine (torusVarLpNormENNReal_le_iSup_lintegral_mul hq hFN_m hFN_lt).trans ?_
      refine iSup₂_le fun h hhm ↦ iSup₂_le fun _ hhq' ↦ ?_
      let u : UnitAddTorus (Fin n) → ℝ≥0∞ := fun x ↦ h x + 1
      have hum : Measurable u := hhm.add measurable_const
      have hu_norm : torusVarLpNormENNReal (torusConjExponent q) u ≤ 2 :=
        (torusVarLpNormENNReal_add_le hq.torusConjExponent.memTorusP1 hhm.aemeasurable).trans <|
          (add_le_add hhq' (torusVarLpNormENNReal_one
            hq.torusConjExponent.memTorusP1.memTorusP0).le).trans_eq one_add_one_eq_two
      let T : (UnitAddTorus (Fin n) → ℝ≥0∞) → UnitAddTorus (Fin n) → ℝ≥0∞ :=
        TauCeti.uncenteredMaximalFunction (volume : Measure (UnitAddTorus (Fin n)))
      have hiter_m : ∀ k : ℕ, Measurable (T^[k] u) := fun k ↦ by
        induction k with
        | zero => exact hum
        | succ k _ =>
          rw [Function.iterate_succ_apply']
          exact TauCeti.measurable_uncenteredMaximalFunction _ _
      have hiter_norm : ∀ k : ℕ, torusVarLpNormENNReal (torusConjExponent q) (T^[k] u) ≤
          2 * ENNReal.ofReal (B ^ k) := fun k ↦ by
        induction k with
        | zero => simpa using hu_norm
        | succ k ih =>
          rw [Function.iterate_succ_apply', pow_succ']
          exact (hM_bound _).trans <| (mul_le_mul_right ih _).trans_eq
            (by rw [ENNReal.ofReal_mul hB0.le]; ring)
      let r : ℝ := (2 * B)⁻¹
      have hr0 : 0 < r := by dsimp [r]; positivity
      let Ru : UnitAddTorus (Fin n) → ℝ≥0∞ := fun x ↦ ∑' k : ℕ, ENNReal.ofReal (r ^ k) * T^[k] u x
      have hRu_m : Measurable Ru := Measurable.tsum fun k ↦ (hiter_m k).const_mul _
      have hRu_norm : torusVarLpNormENNReal (torusConjExponent q) Ru ≤ 4 := by
        calc torusVarLpNormENNReal (torusConjExponent q) Ru
          _ ≤ ∑' k : ℕ, torusVarLpNormENNReal (torusConjExponent q)
                (fun x ↦ ENNReal.ofReal (r ^ k) * T^[k] u x) :=
            torusVarLpNormENNReal_tsum_le hq.torusConjExponent.memTorusP1
              fun k ↦ ((hiter_m k).const_mul _).aemeasurable
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k) := by
            rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
            refine iSup_mono fun M ↦ Finset.sum_le_sum fun k _ ↦ ?_
            rw [torusVarLpNormENNReal_const_mul hq.torusConjExponent.memTorusP1.memTorusP0.pos
              ENNReal.ofReal_ne_top]
            refine (mul_le_mul_right (hiter_norm k) _).trans_eq ?_
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_mul (pow_nonneg hr0.le k)]
            congr 1; dsimp [r]; rw [mul_inv, mul_pow, inv_pow, inv_pow]
            field_simp [hB0.ne']
          _ = 4 := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 2),
              tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
            norm_num
      have hRu_fin := ae_lt_top_of_torusVarLpNormENNReal_lt_top
        hq.torusConjExponent.memTorusP1.memTorusP0 hRu_m.aemeasurable
        (hRu_norm.trans_lt (by norm_num))
      have hu_le_Ru : ∀ x, u x ≤ Ru x := fun x ↦ by
        simpa [Ru] using le_tsum (fun k ↦ ENNReal.ofReal (r ^ k) * T^[k] u x) 0
      let cB : ℝ≥0 := ⟨2 * B, by positivity⟩
      have hRu_With : IsMuckenhouptOneWith cB volume Ru :=
        .of_forall fun x ↦ by
          have hsmul : ∀ k : ℕ, TauCeti.uncenteredMaximalFunction volume
              (fun y ↦ ENNReal.ofReal (r ^ k) * T^[k] u y) x =
              ENNReal.ofReal (r ^ k) * T^[k + 1] u x := fun k ↦ by
            have hc_top : ENNReal.ofReal (r ^ k) ≠ ⊤ := ENNReal.ofReal_ne_top
            have havg : ∀ y rad,
                ⨍⁻ z in Metric.ball y rad, ‖ENNReal.ofReal (r ^ k) * T^[k] u z‖ₑ =
                ENNReal.ofReal (r ^ k) * ⨍⁻ z in Metric.ball y rad, ‖T^[k] u z‖ₑ := fun y rad ↦ by
              simpa only [eNorm_eq_self] using
                (TauCeti.laverage_const_mul (μ := volume.restrict (Metric.ball y rad))
                  (f := T^[k] u) hc_top)
            calc TauCeti.uncenteredMaximalFunction volume
                  (fun y ↦ ENNReal.ofReal (r ^ k) * T^[k] u y) x
              _ = ⨆ (y : UnitAddTorus (Fin n)) (rad : ℝ) (_ : x ∈ Metric.ball y rad),
                    ENNReal.ofReal (r ^ k) * ⨍⁻ z in Metric.ball y rad, ‖T^[k] u z‖ₑ := by
                simp_rw [TauCeti.uncenteredMaximalFunction_def, havg]
              _ = ENNReal.ofReal (r ^ k) * T^[k + 1] u x := by
                simp_rw [← ENNReal.mul_iSup]
                rw [Function.iterate_succ_apply', ← TauCeti.uncenteredMaximalFunction_def]
          calc TauCeti.uncenteredMaximalFunction volume Ru x
            _ ≤ ∑' k : ℕ, TauCeti.uncenteredMaximalFunction volume
                  (fun y ↦ ENNReal.ofReal (r ^ k) * T^[k] u y) x :=
              MeasureTheory.uncenteredMaximalFunction_tsum_le
                (fun k ↦ ((hiter_m k).const_mul _).aemeasurable) x
            _ = ∑' k : ℕ, ENNReal.ofReal (r ^ k) * T^[k + 1] u x := tsum_congr hsmul
            _ = ENNReal.ofReal (2 * B) *
                  ∑' k : ℕ, ENNReal.ofReal (r ^ (k + 1)) * T^[k + 1] u x := by
              rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k ↦ ?_
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; dsimp [r]
              rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
            _ ≤ (cB : ℝ≥0∞) * Ru x := by
              rw [show (cB : ℝ≥0∞) = ENNReal.ofReal (2 * B) from
                (ENNReal.ofReal_coe_nnreal (p := cB)).symm]
              refine mul_le_mul_right (ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_) _
              let φ : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (r ^ m) * T^[m] u x
              change ∑ k ∈ Finset.range M, φ (k + 1) ≤ ∑' m, φ m
              rw [← Finset.sum_image (f := φ) fun _ _ _ _ heq ↦ Nat.succ_injective heq]
              exact ENNReal.tsum_eq_iSup_nat ▸
                (Finset.sum_le_sum_of_subset (f := φ) (s := (Finset.range M).image (· + 1))
                  (t := Finset.range (M + 1)) (by
                    intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
                    exact Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hk)))).trans
                  (le_iSup (fun L : ℕ ↦ ∑ m ∈ Finset.range L, φ m) (M + 1))
      have hRu_A1 : IsMuckenhouptOne volume Ru :=
        ⟨hRu_m.aemeasurable, hRu_fin.mono fun x hx ↦
          ⟨zero_lt_one.trans_le (le_add_self.trans (hu_le_Ru x)), hx⟩, cB, hRu_With⟩
      have hRu_A1_le : muckenhouptOneConst volume Ru ≤ ENNReal.ofReal (2 * B) := by
        rw [show ENNReal.ofReal (2 * B) = (cB : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := cB)]
        exact sInf_le hRu_With
      have hK_le : K (muckenhouptOneConst volume Ru) ≤ ENNReal.ofReal KB :=
        (hK_mono hRu_A1_le).trans (ENNReal.ofReal_toReal (hK_fin _ ENNReal.ofReal_lt_top).ne ▸
          ENNReal.ofReal_le_ofReal (by dsimp [KB]; linarith))
      calc ∫⁻ x, FN N x ^ p₀ * h x
        _ ≤ ∫⁻ x, F x ^ p₀ * Ru x := lintegral_mono_ae (hF₀_ae.mono fun x hx ↦
          mul_le_mul (ENNReal.rpow_le_rpow ((min_le_left _ _).trans_eq hx.symm) hp₀0.le)
            (le_self_add.trans (hu_le_Ru x)) zero_le zero_le)
        _ ≤ ENNReal.ofReal KB * (2 * torusVarLpNormENNReal p G ^ p₀ * 4) :=
          (hw_hyp Ru hRu_A1).trans <|
            (mul_le_mul hK_le (lintegral_mul_le_two_mul_torusVarLpNormENNReal
              hq (aemeasurable_ennreal_rpow_of_pos hGm measurable_const fun _ ↦ hp₀0)
              hRu_m.aemeasurable) zero_le zero_le).trans (by rw [hnorm_pow]; gcongr)
        _ = ENNReal.ofReal (8 * KB) * torusVarLpNormENNReal p G ^ p₀ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
    have hsup_FN : ∀ x, (⨆ N : ℕ, FN N x) = F₀ x := fun x ↦ by
      refine le_antisymm (iSup_le fun N ↦ min_le_left _ _) ?_
      by_cases htop : F₀ x = ⊤
      · rw [htop]
        exact (ENNReal.eq_top_of_forall_nnreal_le fun M ↦ by
          obtain ⟨N, hN⟩ := exists_nat_ge (M : ℝ≥0)
          exact le_iSup_of_le N (by simp only [FN, htop, min_top_left]; exact_mod_cast hN)).ge
      · obtain ⟨N, hN⟩ := exists_nat_ge (F₀ x).toNNReal
        exact le_iSup_of_le N (min_eq_left <| by
          rw [← ENNReal.coe_toNNReal htop]; exact_mod_cast hN).ge
    have hF₀_norm : torusVarLpNormENNReal p F₀ ^ p₀ ≤
        ENNReal.ofReal (8 * KB) * torusVarLpNormENNReal p G ^ p₀ := by
      have hsup_pow : (fun x ↦ F₀ x ^ p₀) = fun x ↦ ⨆ N : ℕ, FN N x ^ p₀ := funext fun x ↦ by
        rw [← hsup_FN x]
        exact tendsto_nhds_unique ((ENNReal.continuous_rpow_const.tendsto (⨆ N, FN N x)).comp
          (tendsto_atTop_ciSup (fun a b hab ↦ min_le_min_left _ (Nat.cast_le.mpr hab))
            (OrderTop.bddAbove _)))
          (tendsto_atTop_ciSup (fun a b hab ↦ ENNReal.rpow_le_rpow
            (min_le_min_left (F₀ x) (Nat.cast_le.mpr hab)) hp₀0.le) (OrderTop.bddAbove _))
      have hsup_FN_eq : torusVarLpNormENNReal q (fun x ↦ ⨆ N : ℕ, FN N x ^ p₀) =
          ⨆ N : ℕ, torusVarLpNormENNReal q (fun x ↦ FN N x ^ p₀) :=
        torusVarLpNormENNReal_iSup_eq hq.memTorusP1.memTorusP0
          (fun a b hab x ↦ ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.mpr hab)) hp₀0.le)
          (fun N ↦ (measurable_ennreal_rpow_of_pos (hFm.measurable_mk.min measurable_const)
            measurable_const fun _ ↦ hp₀0).aemeasurable)
      rw [← hnorm_pow F₀, hsup_pow, hsup_FN_eq]
      exact iSup_le hFN_bound
    rw [torusVarLpNormENNReal_congr_ae hF₀_ae]
    have hpow := ENNReal.rpow_le_rpow hF₀_norm (one_div_nonneg.mpr hp₀0.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp₀0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp₀0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (by positivity)] at hpow

/-- Complex-valued weighted modular specialization of
`torus_extrapolation_of_conj_div_memTorusClassB`. -/
theorem torus_extrapolation_weighted_complex {n : ℕ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    {K : ℝ≥0∞ → ℝ≥0∞} (hK_mono : Monotone K) (hK_fin : ∀ r : ℝ≥0∞, r < ⊤ → K r < ⊤)
    {p : UnitAddTorus (Fin n) → ℝ} (hp : MemTorusP p) (hp₀_lt : p₀ < torusExpInf p)
    (hq'_B : MemTorusClassB (torusConjExponent (fun x ↦ p x / p₀))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : UnitAddTorus (Fin n) → ℂ},
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      (∀ w : UnitAddTorus (Fin n) → ℝ≥0∞, IsMuckenhouptOne volume w →
        torusWeightedLpModular p₀ w f ≤
          K (muckenhouptOneConst volume w) * torusWeightedLpModular p₀ w g) →
      torusVarLpNorm p f ≤ ENNReal.ofReal C * torusVarLpNorm p g := by
  obtain ⟨C, hC, hext⟩ :=
    torus_extrapolation_of_conj_div_memTorusClassB hp₀ hK_mono hK_fin hp hp₀_lt hq'_B
  exact ⟨C, hC, fun hf hg hw ↦ hext hf.eNorm hg.eNorm hw⟩

/-- Constant-exponent endpoint $p \equiv p_0$ of weighted $A_1(\mathbb{T}^n)$ extrapolation via the
unit weight $w \equiv 1 \in A_1(\mathbb{T}^n)$ ($[1]_{A_1} \le 1$). -/
theorem torus_extrapolation_const_endpoint {n : ℕ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    {K : ℝ≥0∞ → ℝ≥0∞} (hK_mono : Monotone K)
    {F G : UnitAddTorus (Fin n) → ℝ≥0∞}
    (hw_hyp : ∀ w : UnitAddTorus (Fin n) → ℝ≥0∞, IsMuckenhouptOne volume w →
      ∫⁻ x, F x ^ p₀ * w x ≤ K (muckenhouptOneConst volume w) * ∫⁻ x, G x ^ p₀ * w x) :
    torusVarLpNormENNReal (fun _ ↦ p₀) F ≤
      K 1 ^ (1 / p₀) * torusVarLpNormENNReal (fun _ ↦ p₀) G := by
  have h1 := hw_hyp (fun _ ↦ 1)
    (isMuckenhouptOne_const (volume : Measure (UnitAddTorus (Fin n))) zero_lt_one
      ENNReal.one_lt_top)
  simp only [mul_one] at h1
  have hle : K (muckenhouptOneConst volume (fun _ : UnitAddTorus (Fin n) ↦ (1 : ℝ≥0∞))) ≤ K 1 :=
    hK_mono <| (muckenhouptOneConst_le_iff (.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)
      ).mpr <| .of_forall fun x ↦ by
        refine (TauCeti.uncenteredMaximalFunction_le fun y r hx ↦ ?_).trans_eq (one_mul 1).symm
        have hy := volume_ball_pos_and_lt_top y (dist_nonneg.trans_lt (mem_ball.mp hx))
        rw [setLAverage_eq,
          show (fun _ : UnitAddTorus (Fin n) ↦ ‖(1 : ℝ≥0∞)‖ₑ) = fun _ ↦ 1 from rfl,
          lintegral_const, Measure.restrict_apply .univ, univ_inter, one_mul,
          ENNReal.div_self hy.1.ne' hy.2.ne]
  have hstep := h1.trans (mul_le_mul_left hle _)
  rw [torusVarLpNormENNReal_const hp₀, torusVarLpNormENNReal_const hp₀]
  exact (ENNReal.rpow_le_rpow hstep (one_div_nonneg.mpr hp₀.le)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le))

end Extrapolation

end PaperLib.UnitAddTorus
