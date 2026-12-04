/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Basic
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.CutoffMild
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.CutoffOp
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.CutoffPovzner
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.CutoffStability
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Povzner
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.PovznerWeight

/-!
# Instantaneous Moment Creation and Uniqueness for Cutoff Homogeneous Boltzmann Solutions

Unconditional proofs under standard Lean axioms of instantaneous $L^1_{2 + \gamma}(\mathbb{R}^3)$
moment creation with quantitative $O(1 + t^{-1})$ decay and global uniqueness of energy-preserving
weak solutions in $C([0, \infty); L^1_2(\mathbb{R}^3))$ for the spatially homogeneous 3D Boltzmann
equation with any cutoff hard-potential kernel $(\gamma, b)$ ($\gamma \in (0, 1]$).

## Main results

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.cutoff_moment_creation`: for any cutoff
  hard-potential kernel $(\gamma, b)$ and prescribed positive mass $M_0 > 0$ and energy $E_0 \ge 0$,
  there exists a universal constant $C_0 \ge 0$ depending only on $(\gamma, b, M_0, E_0)$ such that
  every energy-preserving cutoff solution $f \in C([0, \infty); L^1_2(\mathbb{R}^3))$ satisfies
  $f(t) \in L^1_{2 + \gamma}(\mathbb{R}^3)$ and $\|f(t)\|_{L^1_{2 + \gamma}} \le C_0 (1 + t^{-1})$
  for every $t > 0$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.mischlerWennberg_cutoff_unique`: Arkeryd (1972) and
  Mischler–Wennberg (1999) global uniqueness of energy-preserving cutoff solutions in
  $C([0, \infty); L^1_2(\mathbb{R}^3))$ for every initial datum $0 \le f_0 \in L^1_2(\mathbb{R}^3)$.

## References

* L. Arkeryd, *On the Boltzmann equation*, Arch. Ration. Mech. Anal. 45 (1972), 1–16,
  `doi:10.1007/bf00253392`.
* L. Arkeryd, *On the Boltzmann equation part II: The full initial value problem*,
  Arch. Ration. Mech. Anal. 45 (1972), 17–34, `doi:10.1007/bf00253393`.
* L. Desvillettes, *Some applications of the method of moments for the homogeneous Boltzmann and
  Kac equations*, Arch. Ration. Mech. Anal. 123 (1993), 387–404, `doi:10.1007/bf00375586`.
* S. Mischler and B. Wennberg, *On the spatially homogeneous Boltzmann equation*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire 16 (1999), no. 4, 467–501,
  `doi:10.1016/s0294-1449(99)80025-0`.
* B. Wennberg, *Entropy dissipation and moment production for the Boltzmann equation*,
  J. Statist. Phys. 86 (1997), no. 5–6, 1053–1066, `doi:10.1007/bf02183613`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

private lemma memWeightedVelL1_integrable_weight_mul {p : ℝ} {u : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 p u) :
    Integrable (fun v ↦ velPolyWeight p v * u v) volume := by
  have h := (memWeightedVelL1_iff p u).mp hu
  convert h using 1; ext v; ring

private lemma memWeightedVelL1_integrable_weight_abs {p : ℝ} {u : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 p u) :
    Integrable (fun v ↦ velPolyWeight p v * |u v|) volume := by
  have h := hu.integrable_abs
  convert h using 1; ext v; ring

private lemma memWeightedVelL1_add {p : ℝ} {u w : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 p u) (hw : MemWeightedVelL1 p w) :
    MemWeightedVelL1 p (fun v ↦ u v + w v) := by
  rw [memWeightedVelL1_iff]
  have h := ((memWeightedVelL1_iff p u).mp hu).add ((memWeightedVelL1_iff p w).mp hw)
  convert h using 1; ext v; dsimp only [Pi.add_apply]; ring

private lemma memWeightedVelL1_sub {p : ℝ} {u w : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 p u) (hw : MemWeightedVelL1 p w) :
    MemWeightedVelL1 p (fun v ↦ u v - w v) := by
  rw [memWeightedVelL1_iff]
  have h := ((memWeightedVelL1_iff p u).mp hu).sub ((memWeightedVelL1_iff p w).mp hw)
  convert h using 1; ext v; dsimp only [Pi.sub_apply]; ring

private lemma memWeightedVelL1_neg {p : ℝ} {u : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 p u) :
    MemWeightedVelL1 p (fun v ↦ -u v) := by
  rw [memWeightedVelL1_iff]
  have h := ((memWeightedVelL1_iff p u).mp hu).neg
  convert h using 1; ext v; dsimp only [Pi.neg_apply]; ring

private lemma weightedVelL1Norm_eq_mul_abs (p : ℝ) (u : VelSpace3 → ℝ) :
    weightedVelL1Norm p u = ∫ v, velPolyWeight p v * |u v| := by
  rw [weightedVelL1Norm_def]; congr 1; ext v; ring

/-! ### 1. Elementary Riccati integral comparison and `O(1 + t⁻¹)` moment creation -/

private lemma riccati_integral_bound {a b c K : ℝ} (hab : a < b) (hc : 0 < c) (hK : 0 ≤ K)
    {y : ℝ → ℝ} (_hy_nn : ∀ τ ∈ Icc a b, 0 ≤ y τ)
    (hy_int : IntervalIntegrable (fun τ ↦ y τ ^ 2) volume a b)
    (hric : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      y t - y s + c * ∫ τ in s..t, y τ ^ 2 ≤ K * (t - s)) :
    y b ≤ 4 * Real.sqrt (K / c) + 17 / (c * (b - a)) := by
  by_contra hgt
  push Not at hgt
  set Y₀ : ℝ := 4 * Real.sqrt (K / c) + 17 / (c * (b - a))
  have hY₀_pos : 0 < Y₀ := by
    have h1 : 0 ≤ 4 * Real.sqrt (K / c) := by positivity
    have h2 : 0 < 17 / (c * (b - a)) := div_pos (by norm_num) (mul_pos hc (by linarith))
    linarith
  have hcY₀_pos : 0 < c * Y₀ := mul_pos hc hY₀_pos
  have h16_lt : 16 / (c * Y₀) < b - a := by
    have h17 : 17 / (c * (b - a)) ≤ Y₀ := by
      dsimp only [Y₀]; linarith [Real.sqrt_nonneg (K / c)]
    rw [div_le_iff₀ (mul_pos hc (by linarith))] at h17
    rw [div_lt_iff₀ hcY₀_pos]; linarith
  have h16K : 16 * K ≤ c * Y₀ ^ 2 := by
    have h4 : 4 * Real.sqrt (K / c) ≤ Y₀ := by
      dsimp only [Y₀]
      have : 0 < 17 / (c * (b - a)) := div_pos (by norm_num) (mul_pos hc (by linarith))
      linarith
    have hsq : (4 * Real.sqrt (K / c)) ^ 2 ≤ Y₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hK hc.le)] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hc.le
    have hlhs : c * (4 ^ 2 * (K / c)) = 16 * K := by field_simp; ring
    linarith
  let t : ℕ → ℝ := fun k ↦ b - (16 / (c * Y₀)) * (1 - (1 / 2 : ℝ) ^ k)
  have ht_mem : ∀ k : ℕ, t k ∈ Icc a b := fun k ↦ by
    have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hp_le1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hprod_le : (16 / (c * Y₀)) * (1 - (1 / 2 : ℝ) ^ k) ≤ 16 / (c * Y₀) := by
      simpa using mul_le_mul_of_nonneg_left (show 1 - (1 / 2 : ℝ) ^ k ≤ 1 by linarith)
        (div_nonneg (by norm_num) hcY₀_pos.le)
    have hprod_nn : 0 ≤ (16 / (c * Y₀)) * (1 - (1 / 2 : ℝ) ^ k) :=
      mul_nonneg (div_nonneg (by norm_num) hcY₀_pos.le) (by linarith)
    exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
  have hstep : ∀ k : ℕ, t k - t (k + 1) = 8 / (c * ((2 : ℝ) ^ k * Y₀)) := fun k ↦ by
    dsimp only [t]
    have hpow : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    have hpow1 : (1 / 2 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ k)⁻¹ / 2 := by
      rw [pow_succ, hpow]; ring
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [hpow, hpow1]; field_simp; ring
  have hind : ∀ k : ℕ, (2 : ℝ) ^ k * Y₀ ≤ y (t k) := by
    intro k
    induction k with
    | zero =>
      have ht0 : t 0 = b := by dsimp only [t]; simp
      rw [ht0, pow_zero, one_mul]; exact hgt.le
    | succ k ih =>
      set Y : ℝ := (2 : ℝ) ^ k * Y₀
      have hY_ge : Y₀ ≤ Y := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        simpa using mul_le_mul_of_nonneg_right h1 hY₀_pos.le
      have hY_pos : 0 < Y := lt_of_lt_of_le hY₀_pos hY_ge
      set h : ℝ := t k - t (k + 1)
      have hh_eq : h = 8 / (c * Y) := hstep k
      have hh_pos : 0 < h := by rw [hh_eq]; exact div_pos (by norm_num) (mul_pos hc hY_pos)
      have hKh_le : K * h ≤ Y / 2 := by
        rw [hh_eq]
        have hsq : Y₀ ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hY₀_pos.le hY_ge 2
        have h1 : 16 * K ≤ c * Y ^ 2 := h16K.trans (mul_le_mul_of_nonneg_left hsq hc.le)
        rw [mul_div_assoc', div_le_iff₀ (mul_pos hc hY_pos)]
        have hrhs : Y / 2 * (c * Y) = c * Y ^ 2 / 2 := by ring
        linarith
      have hsub_int : IntervalIntegrable (fun τ ↦ y τ ^ 2) volume (t (k + 1)) (t k) :=
        hy_int.mono_set (by
          rw [uIcc_of_le (by linarith : t (k + 1) ≤ t k), uIcc_of_le hab.le]
          exact Icc_subset_Icc (ht_mem (k + 1)).1 (ht_mem k).2)
      have hlow_pt : ∀ τ ∈ Icc (t (k + 1)) (t k), Y ^ 2 / 4 ≤ y τ ^ 2 := fun τ hτ ↦ by
        have hτ_ab : τ ∈ Icc a b :=
          ⟨(ht_mem (k + 1)).1.trans hτ.1, hτ.2.trans (ht_mem k).2⟩
        have hr := hric τ (t k) hτ_ab.1 hτ.2 (ht_mem k).2
        have hint_nn : 0 ≤ ∫ r in τ..(t k), y r ^ 2 :=
          intervalIntegral.integral_nonneg hτ.2 fun r _ ↦ sq_nonneg (y r)
        have hKτ : K * (t k - τ) ≤ K * h :=
          mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hK
        have hyτ_ge : Y / 2 ≤ y τ := by
          have : c * ∫ r in τ..(t k), y r ^ 2 ≥ 0 := mul_nonneg hc.le hint_nn
          linarith
        have hsq := pow_le_pow_left₀ (by linarith) hyτ_ge 2
        have : (Y / 2) ^ 2 = Y ^ 2 / 4 := by ring
        linarith
      have hint_lb : h * (Y ^ 2 / 4) ≤ ∫ τ in (t (k + 1))..(t k), y τ ^ 2 := by
        have hm := intervalIntegral.integral_mono_on (by linarith : t (k + 1) ≤ t k)
          intervalIntegrable_const hsub_int hlow_pt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        exact hm
      have hc_int_lb : 2 * Y ≤ c * ∫ τ in (t (k + 1))..(t k), y τ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hint_lb hc.le
        have h2 : c * (h * (Y ^ 2 / 4)) = 2 * Y := by
          rw [hh_eq]; field_simp; ring
        linarith
      have hmain := hric (t (k + 1)) (t k) (ht_mem (k + 1)).1 (by linarith) (ht_mem k).2
      have h2k1 : (2 : ℝ) ^ (k + 1) * Y₀ = 2 * Y := by dsimp only [Y]; rw [pow_succ]; ring
      rw [h2k1]
      linarith
  have hbd_all : ∀ k : ℕ, (2 : ℝ) ^ k * Y₀ ≤ y a + K * (b - a) := fun k ↦ by
    have h1 := hric a (t k) le_rfl (ht_mem k).1 (ht_mem k).2
    have h2 : 0 ≤ ∫ τ in a..(t k), y τ ^ 2 :=
      intervalIntegral.integral_nonneg (ht_mem k).1 fun τ _ ↦ sq_nonneg (y τ)
    have h3 : K * (t k - a) ≤ K * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [(ht_mem k).2]) hK
    have h4 : 0 ≤ c * ∫ τ in a..(t k), y τ ^ 2 := mul_nonneg hc.le h2
    linarith [hind k]
  obtain ⟨k, hk⟩ := exists_nat_gt ((y a + K * (b - a)) / Y₀)
  have hlt1 : y a + K * (b - a) < (k : ℝ) * Y₀ := (div_lt_iff₀ hY₀_pos).mp hk
  have hlt2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hlt3 : (k : ℝ) * Y₀ < (2 : ℝ) ^ k * Y₀ := mul_lt_mul_of_pos_right hlt2 hY₀_pos
  linarith [hbd_all k]

private lemma trunc_moment_sq_le_mul_higher {γ L A M₀ E₀ : ℝ} (hγ0 : 0 < γ)
    {u : VelSpace3 → ℝ} (hu_nn : 0 ≤ᵐ[volume] u) (hu_l2 : MemWeightedVelL1 2 u)
    (hu_mass : ∫ v, u v = M₀) (hu_kin : velKineticEnergy u = E₀) (_hA : 0 ≤ A) :
    (∫ v, (if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
        velPolyWeight (2 + γ) v else 0) * u v) ^ 2 ≤
      (M₀ + E₀) * ∫ v, (if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
        velPolyWeight (2 + γ + γ) v else 0) * u v := by
  set Y : ℝ := ∫ v, (if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
    velPolyWeight (2 + γ) v else 0) * u v
  set J : ℝ := ∫ v, (if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
    velPolyWeight (2 + γ + γ) v else 0) * u v
  set N₂ : ℝ := M₀ + E₀
  have hw2_int : Integrable (fun v ↦ velPolyWeight 2 v * u v) volume :=
    memWeightedVelL1_integrable_weight_mul hu_l2
  have hN₂_eq : N₂ = ∫ v, velPolyWeight 2 v * u v := by
    have hadd : (fun v ↦ velPolyWeight 2 v * u v) = fun v ↦ u v + ‖v‖ ^ 2 * u v := by
      ext v; rw [velPolyWeight_two]; ring
    rw [hadd, integral_add (hu_l2.integrable zero_le_two) (hu_l2.integrable_mul_norm_sq le_rfl),
      hu_mass, ← velKineticEnergy_def, hu_kin]
  have hN₂_nn : 0 ≤ N₂ := by
    rw [hN₂_eq]
    exact integral_nonneg_of_ae (hu_nn.mono fun v hv ↦ mul_nonneg (velPolyWeight_pos _ _).le hv)
  have hJ_nn : 0 ≤ J := by
    dsimp only [J]
    refine integral_nonneg_of_ae (hu_nn.mono fun v hv ↦ ?_)
    dsimp only; split_ifs
    · exact mul_nonneg (velPolyWeight_pos _ _).le hv
    · simp
  have hY_nn : 0 ≤ Y := by
    dsimp only [Y]
    refine integral_nonneg_of_ae (hu_nn.mono fun v hv ↦ ?_)
    dsimp only; split_ifs
    · exact mul_nonneg (velPolyWeight_pos _ _).le hv
    · simp
  have hcm : Measurable fun v : VelSpace3 ↦ 1 + ‖v‖ ^ 2 :=
    (continuous_const.add (continuous_norm.pow 2)).measurable
  have hset : MeasurableSet {v : VelSpace3 | L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A} :=
    (measurableSet_le measurable_const hcm).inter (measurableSet_le hcm measurable_const)
  have h_int_trunc : ∀ s : ℝ, 0 ≤ s → Integrable (fun v ↦
      (if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
        velPolyWeight s v else 0) * u v) volume :=
    fun s hs ↦ by
      have hdom : Integrable (fun v ↦ (1 + A) ^ (s / 2) * |u v|) volume :=
        (hu_l2.integrable zero_le_two).norm.const_mul _
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
      · have hm : AEStronglyMeasurable (fun v ↦ velPolyWeight s v * u v) volume :=
          (continuous_velPolyWeight s).aestronglyMeasurable.mul
            (hu_l2.integrable zero_le_two).aestronglyMeasurable
        have heq : (fun v ↦ (if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
            velPolyWeight s v else 0) * u v) =
            {v : VelSpace3 | L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A}.indicator
              (fun v ↦ velPolyWeight s v * u v) := by
          ext v; simp [Set.indicator]
        rw [heq]; exact hm.indicator hset
      · split_ifs with h
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (velPolyWeight_pos _ _).le,
            velPolyWeight_def]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) h.2 (by linarith)) (abs_nonneg _)
        · simp only [zero_mul, norm_zero]; positivity
  have hY_int := h_int_trunc (2 + γ) (by linarith)
  have hJ_int := h_int_trunc (2 + γ + γ) (by linarith)
  by_cases hY0 : Y = 0
  · rw [hY0]; simp [mul_nonneg hN₂_nn hJ_nn]
  · have hY_pos : 0 < Y := lt_of_le_of_ne hY_nn (Ne.symm hY0)
    by_cases hN0 : N₂ = 0
    · have hu0 : ∀ᵐ v ∂volume, velPolyWeight 2 v * u v = 0 := by
        rw [hN₂_eq] at hN0
        exact (integral_eq_zero_iff_of_nonneg_ae
          (hu_nn.mono fun v hv ↦ mul_nonneg (velPolyWeight_pos _ _).le hv) hw2_int).mp hN0
      have hY_eq0 : Y = 0 := by
        refine (integral_eq_zero_of_ae (hu0.mono fun v hv ↦ ?_))
        have huv : u v = 0 := (mul_eq_zero.mp hv).resolve_left (velPolyWeight_pos 2 v).ne'
        simp [huv]
      exact (hY0 hY_eq0).elim
    · have hN_pos : 0 < N₂ := lt_of_le_of_ne hN₂_nn (Ne.symm hN0)
      set α : ℝ := N₂ / Y
      have hα_pos : 0 < α := div_pos hN_pos hY_pos
      have hpt : ∀ᵐ v ∂volume,
          2 * ((if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
            velPolyWeight (2 + γ) v else 0) * u v) ≤
          α * ((if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
            velPolyWeight (2 + γ + γ) v else 0) * u v) +
          α⁻¹ * (velPolyWeight 2 v * u v) := by
        filter_upwards [hu_nn] with v hv
        by_cases h : L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A
        · simp only [h, and_self, ite_true]
          set a : ℝ := Real.sqrt α * (1 + ‖v‖ ^ 2) ^ ((1 + γ) / 2)
          set b' : ℝ := (Real.sqrt α)⁻¹ * (1 + ‖v‖ ^ 2) ^ (1 / 2 : ℝ)
          have hsq : 0 ≤ (a - b') ^ 2 := sq_nonneg _
          have ha2 : a ^ 2 = α * velPolyWeight (2 + γ + γ) v := by
            dsimp only [a]
            rw [mul_pow, Real.sq_sqrt hα_pos.le, velPolyWeight_def, ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity)]
            congr 2; push_cast; ring
          have hb2 : b' ^ 2 = α⁻¹ * velPolyWeight 2 v := by
            dsimp only [b']
            rw [mul_pow, inv_pow, Real.sq_sqrt hα_pos.le, velPolyWeight_def, ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity)]
            congr 2; push_cast; ring
          have hab' : a * b' = velPolyWeight (2 + γ) v := by
            dsimp only [a, b']
            have h1 : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 :=
              mul_inv_cancel₀ (Real.sqrt_pos.mpr hα_pos).ne'
            have h2 : (1 + ‖v‖ ^ 2) ^ ((1 + γ) / 2) * (1 + ‖v‖ ^ 2) ^ (1 / 2 : ℝ) =
                velPolyWeight (2 + γ) v := by
              rw [← Real.rpow_add (by positivity), velPolyWeight_def]; congr 1; ring
            calc Real.sqrt α * (1 + ‖v‖ ^ 2) ^ ((1 + γ) / 2) *
                  ((Real.sqrt α)⁻¹ * (1 + ‖v‖ ^ 2) ^ (1 / 2 : ℝ))
                = (Real.sqrt α * (Real.sqrt α)⁻¹) *
                  ((1 + ‖v‖ ^ 2) ^ ((1 + γ) / 2) *
                    (1 + ‖v‖ ^ 2) ^ (1 / 2 : ℝ)) := by ring
              _ = velPolyWeight (2 + γ) v := by rw [h1, one_mul, h2]
          have h2ab : 2 * velPolyWeight (2 + γ) v ≤
              α * velPolyWeight (2 + γ + γ) v + α⁻¹ * velPolyWeight 2 v := by
            have : (a - b') ^ 2 = a ^ 2 - 2 * (a * b') + b' ^ 2 := by ring
            linarith
          have hmul := mul_le_mul_of_nonneg_right h2ab hv
          linarith
        · simp only [h, ite_false, zero_mul, mul_zero, zero_add]
          exact mul_nonneg (inv_nonneg.mpr hα_pos.le) (mul_nonneg (velPolyWeight_pos _ _).le hv)
      have hadd_int : Integrable (fun v ↦
          α * ((if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
            velPolyWeight (2 + γ + γ) v else 0) * u v) +
          α⁻¹ * (velPolyWeight 2 v * u v)) volume :=
        (hJ_int.const_mul α).add (hw2_int.const_mul α⁻¹)
      have hint_le := integral_mono_ae (hY_int.const_mul 2) hadd_int hpt
      rw [integral_const_mul, integral_add (hJ_int.const_mul α) (hw2_int.const_mul α⁻¹),
        integral_const_mul, integral_const_mul, ← hN₂_eq] at hint_le
      have hα_inv : α⁻¹ * N₂ = Y := by
        dsimp only [α]; field_simp [hN_pos.ne', hY_pos.ne']
      have hY_le : Y ≤ (N₂ / Y) * J := by dsimp only [α] at hint_le; linarith [hα_inv]
      have hmul := mul_le_mul_of_nonneg_right hY_le hY_pos.le
      have hrhs : (N₂ / Y) * J * Y = N₂ * J := by field_simp [hY_pos.ne']
      nlinarith

/-- **Instantaneous $L^1_{2 + \gamma}(\mathbb{R}^3)$ moment creation** (Desvillettes 1993;
Wennberg 1997; Mischler–Wennberg 1999): for every cutoff hard-potential kernel $(\gamma, b)$ and
prescribed positive mass $M_0 > 0$ and kinetic energy $E_0 \ge 0$, there exists a constant
$C_0 \ge 0$ depending only on $(\gamma, b, M_0, E_0)$ such that every nonnegative energy-preserving
weak solution $f \in C([0, \infty); L^1_2(\mathbb{R}^3))$ with $\int f_0 = M_0$ and
$E(f_0) = E_0$ satisfies $f(t) \in L^1_{2 + \gamma}(\mathbb{R}^3)$ and
$\|f(t)\|_{L^1_{2 + \gamma}} \le C_0 (1 + t^{-1})$ for all $t > 0$. -/
theorem cutoff_moment_creation {γ : ℝ} {b : ℝ → ℝ} (hb : IsCutoffHardPotentialKernel γ b)
    {M₀ E₀ : ℝ} (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀) :
    ∃ C₀ ≥ (0 : ℝ), ∀ {f₀ : VelSpace3 → ℝ} {f : ℝ → VelSpace3 → ℝ},
      0 ≤ᵐ[volume] f₀ → MemWeightedVelL1 2 f₀ →
      ∫ v, f₀ v = M₀ → velKineticEnergy f₀ = E₀ →
      IsEnergyPreservingCutoffSol γ b f₀ f →
      ∀ t > (0 : ℝ),
        MemWeightedVelL1 (2 + γ) (f t) ∧
          weightedVelL1Norm (2 + γ) (f t) ≤ C₀ * (1 + t⁻¹) := by
  have hγ0 : 0 < γ := hb.1
  set p : ℝ := 2 + γ
  obtain ⟨c_p, K_p, L_p, hc_p0, hK_p0, hL_p0, hcoll⟩ :=
    cutoff_povzner_trunc_le hb (show 2 < p by dsimp only [p]; linarith) le_rfl hM₀ hE₀
  set N₂ : ℝ := M₀ + E₀
  have hN₂_pos : 0 < N₂ := by dsimp only [N₂]; linarith
  set W_low : ℝ := (max 1 L_p) ^ (p / 2)
  have hW_low0 : 0 ≤ W_low := Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  set R_low : ℝ := W_low * M₀
  set c' : ℝ := c_p / (2 * N₂)
  have hc'0 : 0 < c' := div_pos hc_p0 (by linarith)
  set K' : ℝ := K_p + (c_p / N₂) * R_low ^ 2
  have hK'0 : 0 ≤ K' :=
    add_nonneg hK_p0 (mul_nonneg (div_nonneg hc_p0.le hN₂_pos.le) (sq_nonneg _))
  set C₀ : ℝ := max (4 * Real.sqrt (K' / c')) (34 / c')
  have hC₀_0 : 0 ≤ C₀ := le_trans (by positivity) (le_max_right _ _)
  refine ⟨C₀, hC₀_0, ?_⟩
  intro f₀ f hf₀_nn hf₀_mom hf₀_mass hf₀_kin hf t ht
  obtain ⟨hf_nn, hf_cont, hf_sol, hf_kin⟩ := hf
  have hf₀_mpos : 0 < ∫ v, f₀ v := by rw [hf₀_mass]; exact hM₀
  obtain ⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, ht₀_mom⟩ :=
    exists_memWeightedVelL1_two_add_gamma hb hf₀_nn
      hf₀_mom hf₀_mpos hf_nn hf_cont hf_sol hf_kin (show 0 < t / 2 by linarith)
  let f₁ : ℝ → VelSpace3 → ℝ := fun τ ↦ f (t₀ + τ)
  have hf₁_nn : ∀ τ ≥ (0 : ℝ), 0 ≤ᵐ[volume] f₁ τ :=
    fun τ hτ ↦ hf_nn (t₀ + τ) (by linarith)
  have hf₁_cont : IsContWeightedVelL1 2 f₁ := isContWeightedVelL1_shift hf_cont ht₀_pos.le
  have hf₁_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) (f t₀) f₁ :=
    isWeakHomogBoltzmannSol_shift hb hf₀_mom hf_cont hf_sol ht₀_pos.le
  have hf₁_kin : PreservesVelKineticEnergy (f t₀) f₁ :=
    preservesVelKineticEnergy_shift hf_kin ht₀_pos.le
  have hf₁_mass : ∫ v, f t₀ v = M₀ :=
    (integral_eq_of_isWeakHomogBoltzmannSol hf_sol ht₀_pos.le).trans hf₀_mass
  have hf₁_E : velKineticEnergy (f t₀) = E₀ := (hf_kin.2 t₀ ht₀_pos.le).2.trans hf₀_kin
  have hf₁_l2 : IsLInftyWeightedVelL1 2 f₁ := by
    refine ⟨N₂, hN₂_pos.le, fun τ hτ ↦ ⟨hf₁_cont.1 τ hτ, ?_⟩⟩
    rw [weightedVelL1Norm_eq_mul_abs]
    have heq : (∫ v, velPolyWeight 2 v * |f₁ τ v|) = ∫ v, velPolyWeight 2 v * f₁ τ v :=
      integral_congr_ae ((hf₁_nn τ hτ).mono fun v hv ↦ by dsimp only; rw [abs_of_nonneg hv])
    have hadd : (fun v ↦ velPolyWeight 2 v * f₁ τ v) =
        fun v ↦ f₁ τ v + ‖v‖ ^ 2 * f₁ τ v := by
      ext v; rw [velPolyWeight_two]; ring
    rw [heq, hadd,
      integral_add ((hf₁_cont.1 τ hτ).integrable zero_le_two) (hf₁_kin.2 τ hτ).1,
      integral_eq_of_isWeakHomogBoltzmannSol hf₁_sol hτ, hf₁_mass, ← velKineticEnergy_def,
      (hf₁_kin.2 τ hτ).2, hf₁_E]
  set T₁ : ℝ := t - t₀
  have hT₁_pos : 0 < T₁ := by dsimp only [T₁]; linarith
  have hT₁_half : t / 2 < T₁ := by dsimp only [T₁]; linarith
  obtain ⟨⟨B, hB0, hB⟩, hy_int_on⟩ := memWeightedVelL1_of_isWeakHomogBoltzmannSol
    (show 2 < p by dsimp only [p]; linarith) hb.toIsNonCutoffHardPotentialKernel
    (hf_nn t₀ ht₀_pos.le) ht₀_mom hf₁_nn hf₁_l2 hf₁_sol hf₁_kin hT₁_pos.le
  have hft_mom : MemWeightedVelL1 p (f t) := by
    have h1 := (hB T₁ ⟨hT₁_pos.le, le_rfl⟩).1
    have h2 : f₁ T₁ = f t := by dsimp only [f₁, T₁]; congr 1; ring
    rwa [h2] at h1
  refine ⟨hft_mom, ?_⟩
  let y : ℝ → ℝ := fun τ ↦ weightedVelL1Norm p (f₁ τ)
  have hy_nn : ∀ τ ∈ Icc (0 : ℝ) T₁, 0 ≤ y τ :=
    fun τ _ ↦ weightedVelL1Norm_nonneg p (f₁ τ)
  have hy_sq_int : IntervalIntegrable (fun τ ↦ y τ ^ 2) volume 0 T₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT₁_pos.le]
    have h1 : IntegrableOn (fun τ ↦ y τ ^ 2) (Icc 0 T₁) volume := by
      refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := B ^ 2)).mono'
        (hy_int_on.aestronglyMeasurable.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hy_nn τ hτ) (hB τ hτ).2 2
    exact h1.mono_set Ioc_subset_Icc_self
  let Y_inf : ℝ → ℝ := fun τ ↦ ∫ v,
    (if L_p ≤ 1 + ‖v‖ ^ 2 then velPolyWeight p v else 0) * f₁ τ v
  have hcm_vel : Measurable fun v : VelSpace3 ↦ 1 + ‖v‖ ^ 2 :=
    (continuous_const.add (continuous_norm.pow 2)).measurable
  have hric : ∀ s r, 0 ≤ s → s ≤ r → r ≤ T₁ →
      y r - y s + c' * ∫ τ in s..r, y τ ^ 2 ≤ K' * (r - s) := fun s r hs0 hsr hrT₁ ↦ by
    have hr0 : 0 ≤ r := hs0.trans hsr
    have hsT₁ : s ≤ T₁ := hsr.trans hrT₁
    let Yn : ℕ → ℝ → ℝ := fun n τ ↦ ∫ v,
      (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + ((n : ℝ) + 1) then
        velPolyWeight p v else 0) * f₁ τ v
    have hYn_le : ∀ n : ℕ,
        (∫ v, povznerTruncWeight p ((n : ℝ) + 1) (‖v‖ ^ 2) * f₁ r v) -
        (∫ v, povznerTruncWeight p ((n : ℝ) + 1) (‖v‖ ^ 2) * f₁ s v) +
        (c_p / N₂) * ∫ τ in s..r, (Yn n τ) ^ 2 ≤ K_p * (r - s) := fun n ↦ by
      have hAn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have hdiff := povzner_trunc_diff_le hAn hc_p0.le hf₁_mass hf₁_E hf₁_nn hf₁_cont
        hf₁_sol hf₁_kin (fun hu_nn hu_l2 hu_m hu_k ↦ hcoll hAn hu_nn hu_l2 hu_m hu_k) hs0 hsr
      have hYn_cont : ContinuousOn (fun τ ↦ (Yn n τ) ^ 2) (Icc s r) :=
        ((continuousOn_trunc_moment hAn hf₁_cont).pow 2).mono
          (fun τ (hτ : τ ∈ Icc s r) ↦ hs0.trans hτ.1)
      have hJn_cont : ContinuousOn (fun τ ↦ ∫ v,
          (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + ((n : ℝ) + 1) then
            velPolyWeight (p + γ) v else 0) * f₁ τ v) (Icc s r) :=
        (continuousOn_trunc_moment hAn hf₁_cont).mono
          (fun τ (hτ : τ ∈ Icc s r) ↦ hs0.trans hτ.1)
      have hmono := intervalIntegral.integral_mono_on hsr
        ((hYn_cont.intervalIntegrable_of_Icc (μ := volume) hsr).div_const N₂)
        (hJn_cont.intervalIntegrable_of_Icc (μ := volume) hsr) (fun τ hτ ↦ by
          rw [div_le_iff₀' hN₂_pos]
          exact trunc_moment_sq_le_mul_higher hγ0 (hf₁_nn τ (hs0.trans hτ.1))
            (hf₁_cont.1 τ (hs0.trans hτ.1))
            ((integral_eq_of_isWeakHomogBoltzmannSol hf₁_sol (hs0.trans hτ.1)).trans hf₁_mass)
            ((hf₁_kin.2 τ (hs0.trans hτ.1)).2.trans hf₁_E) hAn)
      rw [intervalIntegral.integral_div] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono hc_p0.le
      have hrew : c_p * ((∫ τ in s..r, (Yn n τ) ^ 2) / N₂) =
          (c_p / N₂) * ∫ τ in s..r, (Yn n τ) ^ 2 := by ring
      linarith
    have htend_val : ∀ u_t : ℝ, u_t ∈ Icc 0 T₁ →
        Tendsto (fun n : ℕ ↦
          ∫ v, povznerTruncWeight p ((n : ℝ) + 1) (‖v‖ ^ 2) * f₁ u_t v)
          atTop (𝓝 (y u_t)) := fun u_t hu_t ↦ by
      have hm_ut := memWeightedVelL1_integrable_weight_abs (hB u_t hu_t).1
      have hy_eq : y u_t = ∫ v, velPolyWeight p v * f₁ u_t v := by
        dsimp only [y]; rw [weightedVelL1Norm_eq_mul_abs]
        exact integral_congr_ae
          ((hf₁_nn u_t hu_t.1).mono fun v hv ↦ by dsimp only; rw [abs_of_nonneg hv])
      rw [hy_eq]
      refine tendsto_integral_of_dominated_convergence
        (fun v ↦ velPolyWeight p v * |f₁ u_t v|) ?_ hm_ut ?_ ?_
      · intro n
        have hcont_ψ : Continuous (fun v : VelSpace3 ↦
            povznerTruncWeight p ((n : ℝ) + 1) (‖v‖ ^ 2)) := by
          have hbdd := (isBoundedC1Vel_povznerBoundedTest (p := p) (A := (n : ℝ) + 1)
            (by positivity)).1.continuous
          have heq : (fun v : VelSpace3 ↦ povznerTruncWeight p ((n : ℝ) + 1) (‖v‖ ^ 2)) =
              fun v ↦ povznerBoundedTest p ((n : ℝ) + 1) v +
                (p / 2) * (1 + ((n : ℝ) + 1)) ^ (p / 2 - 1) * ‖v‖ ^ 2 := by
            ext v; rw [povznerBoundedTest_def]; ring
          rw [heq]; exact hbdd.add (continuous_const.mul (continuous_norm.pow 2))
        exact hcont_ψ.aestronglyMeasurable.mul
          ((hf₁_cont.1 u_t hu_t.1).integrable zero_le_two).aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun v ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hψ_nn : 0 ≤ povznerTruncWeight p ((n : ℝ) + 1) (‖v‖ ^ 2) :=
          (by linarith [sq_nonneg ‖v‖] : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2).trans
            (one_add_le_povznerTruncWeight (show 2 < p by dsimp only [p]; linarith)
              (by positivity) (sq_nonneg _))
        rw [abs_of_nonneg hψ_nn]
        have hle := povznerTruncWeight_le_rpow (show 2 < p by dsimp only [p]; linarith)
          (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (sq_nonneg ‖v‖)
        rw [← velPolyWeight_def p v] at hle
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      · refine Filter.Eventually.of_forall fun v ↦ ?_
        have h1 := tendsto_povznerTruncWeight_atTop (p := p) (sq_nonneg ‖v‖)
        rw [← velPolyWeight_def p v] at h1
        exact h1.mul tendsto_const_nhds
    have htend_Yn_pt : ∀ τ ∈ Icc s r,
        Tendsto (fun n : ℕ ↦ (Yn n τ) ^ 2) atTop (𝓝 ((Y_inf τ) ^ 2)) :=
      fun τ hτ ↦ by
        have hτ_ab : τ ∈ Icc 0 T₁ := ⟨hs0.trans hτ.1, hτ.2.trans hrT₁⟩
        have hm_τ := memWeightedVelL1_integrable_weight_abs (hB τ hτ_ab).1
        have hYn_t : Tendsto (fun n : ℕ ↦ Yn n τ) atTop (𝓝 (Y_inf τ)) := by
          refine tendsto_integral_of_dominated_convergence
            (fun v ↦ velPolyWeight p v * |f₁ τ v|) ?_ hm_τ ?_ ?_
          · intro n
            have hset : MeasurableSet
                {v : VelSpace3 | L_p ≤ 1 + ‖v‖ ^ 2 ∧
                  1 + ‖v‖ ^ 2 ≤ 1 + ((n : ℝ) + 1)} :=
              (measurableSet_le measurable_const hcm_vel).inter
                (measurableSet_le hcm_vel measurable_const)
            have hm : AEStronglyMeasurable (fun v ↦ velPolyWeight p v * f₁ τ v) volume :=
              (continuous_velPolyWeight p).aestronglyMeasurable.mul
                ((hf₁_cont.1 τ hτ_ab.1).integrable zero_le_two).aestronglyMeasurable
            have heq : (fun v ↦
                (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + ((n : ℝ) + 1) then
                  velPolyWeight p v else 0) * f₁ τ v) =
                {v : VelSpace3 | L_p ≤ 1 + ‖v‖ ^ 2 ∧
                  1 + ‖v‖ ^ 2 ≤ 1 + ((n : ℝ) + 1)}.indicator
                  (fun v ↦ velPolyWeight p v * f₁ τ v) := by
              ext v; simp [Set.indicator]
            rw [heq]; exact hm.indicator hset
          · intro n
            refine Filter.Eventually.of_forall fun v ↦ ?_
            split_ifs
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (velPolyWeight_pos _ _).le]
            · simp only [zero_mul, norm_zero]
              exact mul_nonneg (velPolyWeight_pos _ _).le (abs_nonneg _)
          · refine Filter.Eventually.of_forall fun v ↦ ?_
            obtain ⟨N, hN⟩ := exists_nat_ge (‖v‖ ^ 2)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop N] with n hn
            have hv_le : 1 + ‖v‖ ^ 2 ≤ 1 + ((n : ℝ) + 1) := by
              have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
              linarith
            by_cases hL : L_p ≤ 1 + ‖v‖ ^ 2
            · simp [hL, hv_le]
            · simp [hL]
        exact hYn_t.pow 2
    have htend_int : Tendsto (fun n : ℕ ↦ ∫ τ in s..r, (Yn n τ) ^ 2) atTop
        (𝓝 (∫ τ in s..r, (Y_inf τ) ^ 2)) := by
      simp_rw [intervalIntegral.integral_of_le hsr]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ 2) ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
      · intro n
        have hAn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        exact (((continuousOn_trunc_moment hAn hf₁_cont).pow 2).mono
          (fun τ (hτ : τ ∈ Ioc s r) ↦ hs0.trans hτ.1.le)).aestronglyMeasurable
          measurableSet_Ioc
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ_ab : τ ∈ Icc 0 T₁ := ⟨hs0.trans hτ.1.le, hτ.2.trans hrT₁⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hYn_nn : 0 ≤ Yn n τ := by
          dsimp only [Yn]
          refine integral_nonneg_of_ae ((hf₁_nn τ hτ_ab.1).mono fun v hv ↦ ?_)
          dsimp only; split_ifs
          · exact mul_nonneg (velPolyWeight_pos _ _).le hv
          · simp
        have hYn_leB : Yn n τ ≤ B := by
          have hm_τ := memWeightedVelL1_integrable_weight_abs (hB τ hτ_ab).1
          have h1 : Yn n τ ≤ weightedVelL1Norm p (f₁ τ) := by
            rw [weightedVelL1Norm_eq_mul_abs]
            refine integral_mono_ae ?_ hm_τ ((hf₁_nn τ hτ_ab.1).mono fun v hv ↦ ?_)
            · refine hm_τ.mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
              · have hset : MeasurableSet
                    {v : VelSpace3 | L_p ≤ 1 + ‖v‖ ^ 2 ∧
                      1 + ‖v‖ ^ 2 ≤ 1 + ((n : ℝ) + 1)} :=
                  (measurableSet_le measurable_const hcm_vel).inter
                    (measurableSet_le hcm_vel measurable_const)
                have hm : AEStronglyMeasurable (fun v ↦ velPolyWeight p v * f₁ τ v) volume :=
                  (continuous_velPolyWeight p).aestronglyMeasurable.mul
                    ((hf₁_cont.1 τ hτ_ab.1).integrable zero_le_two).aestronglyMeasurable
                have heq : (fun v ↦
                    (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + ((n : ℝ) + 1) then
                      velPolyWeight p v else 0) * f₁ τ v) =
                    {v : VelSpace3 | L_p ≤ 1 + ‖v‖ ^ 2 ∧
                      1 + ‖v‖ ^ 2 ≤ 1 + ((n : ℝ) + 1)}.indicator
                      (fun v ↦ velPolyWeight p v * f₁ τ v) := by
                  ext v; simp [Set.indicator]
                rw [heq]; exact hm.indicator hset
              · split_ifs
                · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (velPolyWeight_pos _ _).le]
                · simp only [zero_mul, norm_zero]
                  exact mul_nonneg (velPolyWeight_pos _ _).le (abs_nonneg _)
            · dsimp only; split_ifs
              · rw [abs_of_nonneg hv]
              · simp only [zero_mul]
                exact mul_nonneg (velPolyWeight_pos _ _).le (abs_nonneg _)
          exact h1.trans (hB τ hτ_ab).2
        exact pow_le_pow_left₀ hYn_nn hYn_leB 2
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        exact htend_Yn_pt τ ⟨hτ.1.le, hτ.2⟩
    have hlim : y r - y s + (c_p / N₂) * ∫ τ in s..r, (Y_inf τ) ^ 2 ≤ K_p * (r - s) := by
      have htend_tot : Tendsto (fun n : ℕ ↦
          (∫ v, povznerTruncWeight p ((n : ℝ) + 1) (‖v‖ ^ 2) * f₁ r v) -
          (∫ v, povznerTruncWeight p ((n : ℝ) + 1) (‖v‖ ^ 2) * f₁ s v) +
          (c_p / N₂) * ∫ τ in s..r, (Yn n τ) ^ 2) atTop
          (𝓝 (y r - y s + (c_p / N₂) * ∫ τ in s..r, (Y_inf τ) ^ 2)) :=
        ((htend_val r ⟨hr0, hrT₁⟩).sub (htend_val s ⟨hs0, hsT₁⟩)).add
          (tendsto_const_nhds.mul htend_int)
      exact le_of_tendsto htend_tot (Filter.Eventually.of_forall hYn_le)
    have hYinf_int : IntervalIntegrable (fun τ ↦ (Y_inf τ) ^ 2) volume s r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsr]
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B ^ 2)).mono' ?_ ?_
      · exact aestronglyMeasurable_of_tendsto_ae atTop
          (fun n : ℕ ↦
            have hAn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
            (((continuousOn_trunc_moment hAn hf₁_cont).pow 2).mono
              (fun τ (hτ : τ ∈ Ioc s r) ↦ hs0.trans hτ.1.le)).aestronglyMeasurable
              measurableSet_Ioc)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
              exact htend_Yn_pt τ ⟨hτ.1.le, hτ.2⟩)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ_ab : τ ∈ Icc 0 T₁ := ⟨hs0.trans hτ.1.le, hτ.2.trans hrT₁⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hnn : 0 ≤ Y_inf τ := by
          dsimp only [Y_inf]
          refine integral_nonneg_of_ae ((hf₁_nn τ hτ_ab.1).mono fun v hv ↦ ?_)
          dsimp only; split_ifs
          · exact mul_nonneg (velPolyWeight_pos _ _).le hv
          · simp
        have hle : Y_inf τ ≤ B := by
          have hm_τ := memWeightedVelL1_integrable_weight_abs (hB τ hτ_ab).1
          have h1 : Y_inf τ ≤ y τ := by
            dsimp only [Y_inf, y]; rw [weightedVelL1Norm_eq_mul_abs]
            refine integral_mono_ae ?_ hm_τ ((hf₁_nn τ hτ_ab.1).mono fun v hv ↦ ?_)
            · refine hm_τ.mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
              · have hset : MeasurableSet {v : VelSpace3 | L_p ≤ 1 + ‖v‖ ^ 2} :=
                  measurableSet_le measurable_const hcm_vel
                have hm : AEStronglyMeasurable (fun v ↦ velPolyWeight p v * f₁ τ v) volume :=
                  (continuous_velPolyWeight p).aestronglyMeasurable.mul
                    ((hf₁_cont.1 τ hτ_ab.1).integrable zero_le_two).aestronglyMeasurable
                have heq : (fun v ↦ (if L_p ≤ 1 + ‖v‖ ^ 2 then velPolyWeight p v else 0) *
                    f₁ τ v) = {v : VelSpace3 | L_p ≤ 1 + ‖v‖ ^ 2}.indicator
                    (fun v ↦ velPolyWeight p v * f₁ τ v) := by
                  ext v; simp [Set.indicator]
                rw [heq]; exact hm.indicator hset
              · split_ifs
                · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (velPolyWeight_pos _ _).le]
                · simp only [zero_mul, norm_zero]
                  exact mul_nonneg (velPolyWeight_pos _ _).le (abs_nonneg _)
            · dsimp only; split_ifs
              · rw [abs_of_nonneg hv]
              · simp only [zero_mul]
                exact mul_nonneg (velPolyWeight_pos _ _).le (abs_nonneg _)
          exact h1.trans (hB τ hτ_ab).2
        exact pow_le_pow_left₀ hnn hle 2
    have hlow_cmp : ∀ τ ∈ Icc s r,
        (1 / 2 : ℝ) * y τ ^ 2 - R_low ^ 2 ≤ (Y_inf τ) ^ 2 := fun τ hτ ↦ by
      have hτ_ab : τ ∈ Icc 0 T₁ := ⟨hs0.trans hτ.1, hτ.2.trans hrT₁⟩
      have hy_le : y τ ≤ Y_inf τ + R_low := by
        have hm_τ := memWeightedVelL1_integrable_weight_abs (hB τ hτ_ab).1
        have hYinf_int_v : Integrable (fun v ↦
            (if L_p ≤ 1 + ‖v‖ ^ 2 then velPolyWeight p v else 0) * f₁ τ v) volume := by
          refine hm_τ.mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
          · have hset : MeasurableSet {v : VelSpace3 | L_p ≤ 1 + ‖v‖ ^ 2} :=
              measurableSet_le measurable_const hcm_vel
            have hm : AEStronglyMeasurable (fun v ↦ velPolyWeight p v * f₁ τ v) volume :=
              (continuous_velPolyWeight p).aestronglyMeasurable.mul
                ((hf₁_cont.1 τ hτ_ab.1).integrable zero_le_two).aestronglyMeasurable
            have heq : (fun v ↦ (if L_p ≤ 1 + ‖v‖ ^ 2 then velPolyWeight p v else 0) *
                f₁ τ v) = {v : VelSpace3 | L_p ≤ 1 + ‖v‖ ^ 2}.indicator
                (fun v ↦ velPolyWeight p v * f₁ τ v) := by
              ext v; simp [Set.indicator]
            rw [heq]; exact hm.indicator hset
          · split_ifs
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (velPolyWeight_pos _ _).le]
            · simp only [zero_mul, norm_zero]
              exact mul_nonneg (velPolyWeight_pos _ _).le (abs_nonneg _)
        have hR_eq : R_low = ∫ v, W_low * f₁ τ v := by
          rw [integral_const_mul, integral_eq_of_isWeakHomogBoltzmannSol hf₁_sol hτ_ab.1,
            hf₁_mass]
        have hy_eq : y τ = ∫ v, velPolyWeight p v * f₁ τ v := by
          dsimp only [y]; rw [weightedVelL1Norm_eq_mul_abs]
          exact integral_congr_ae
            ((hf₁_nn τ hτ_ab.1).mono fun v hv ↦ by dsimp only; rw [abs_of_nonneg hv])
        rw [hy_eq, hR_eq, ← integral_add hYinf_int_v
          (((hf₁_cont.1 τ hτ_ab.1).integrable zero_le_two).const_mul W_low)]
        refine integral_mono_ae (memWeightedVelL1_integrable_weight_mul (hB τ hτ_ab).1)
          (hYinf_int_v.add (((hf₁_cont.1 τ hτ_ab.1).integrable zero_le_two).const_mul W_low))
          ((hf₁_nn τ hτ_ab.1).mono fun v hv ↦ ?_)
        by_cases hL : L_p ≤ 1 + ‖v‖ ^ 2
        · simp only [hL, ite_true]
          linarith [mul_nonneg hW_low0 hv]
        · push Not at hL
          simp only [show ¬ L_p ≤ 1 + ‖v‖ ^ 2 by linarith, ite_false, zero_mul, zero_add]
          have hw_le : velPolyWeight p v ≤ W_low := by
            rw [velPolyWeight_def]
            exact Real.rpow_le_rpow (by positivity)
              (hL.le.trans (le_max_right _ _)) (by positivity)
          exact mul_le_mul_of_nonneg_right hw_le hv
      have hsq1 : y τ ^ 2 ≤ (Y_inf τ + R_low) ^ 2 :=
        pow_le_pow_left₀ (hy_nn τ hτ_ab) hy_le 2
      nlinarith [sq_nonneg (Y_inf τ - R_low)]
    have hysq_sub : IntervalIntegrable (fun τ ↦ y τ ^ 2) volume s r :=
      hy_sq_int.mono_set (by
        rw [uIcc_of_le hsr, uIcc_of_le hT₁_pos.le]; exact Icc_subset_Icc hs0 hrT₁)
    have hint_cmp := intervalIntegral.integral_mono_on hsr
      ((hysq_sub.const_mul (1 / 2 : ℝ)).sub intervalIntegrable_const) hYinf_int hlow_cmp
    rw [intervalIntegral.integral_sub (hysq_sub.const_mul (1 / 2 : ℝ)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint_cmp
    have hmul := mul_le_mul_of_nonneg_left hint_cmp (div_nonneg hc_p0.le hN₂_pos.le)
    have h1 : (c_p / N₂) * ((1 / 2 : ℝ) * (∫ τ in s..r, y τ ^ 2) - (r - s) * R_low ^ 2) =
        c' * (∫ τ in s..r, y τ ^ 2) - (c_p / N₂) * R_low ^ 2 * (r - s) := by
      dsimp only [c']; field_simp
    have h2 : K' * (r - s) = K_p * (r - s) + (c_p / N₂) * R_low ^ 2 * (r - s) := by
      dsimp only [K']; ring
    linarith
  have hbd := riccati_integral_bound hT₁_pos hc'0 hK'0 hy_nn hy_sq_int hric
  rw [sub_zero] at hbd
  have hyT₁ : y T₁ = weightedVelL1Norm p (f t) := by
    dsimp only [y, f₁, T₁]; congr 2; ring
  rw [hyT₁] at hbd
  have hinv_le : 17 / (c' * T₁) ≤ (34 / c') * t⁻¹ := by
    have h1 : 1 / T₁ ≤ 2 * t⁻¹ := by
      rw [one_div, inv_le_comm₀ hT₁_pos (by positivity : (0 : ℝ) < 2 * t⁻¹)]
      have h2 : (2 * t⁻¹)⁻¹ = t / 2 := by field_simp
      linarith
    have h2 : 17 / (c' * T₁) = (17 / c') * (1 / T₁) := by field_simp
    have h3 : (17 / c') * (2 * t⁻¹) = (34 / c') * t⁻¹ := by ring
    rw [h2, ← h3]
    exact mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) hc'0.le)
  have hC1 : 4 * Real.sqrt (K' / c') ≤ C₀ := le_max_left _ _
  have hC2 : 34 / c' ≤ C₀ := le_max_right _ _
  calc weightedVelL1Norm p (f t)
      ≤ 4 * Real.sqrt (K' / c') + 17 / (c' * T₁) := hbd
    _ ≤ C₀ + (34 / c') * t⁻¹ := add_le_add hC1 hinv_le
    _ ≤ C₀ + C₀ * t⁻¹ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hC2 (inv_nonneg.mpr ht.le))
    _ = C₀ * (1 + t⁻¹) := by ring

/-! ### 4. Short-time contraction and global uniqueness -/

private lemma isEnergyPreservingCutoffSol_shift {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {f₀ : VelSpace3 → ℝ}
    (hf₀ : MemWeightedVelL1 2 f₀)
    {f : ℝ → VelSpace3 → ℝ} (hf : IsEnergyPreservingCutoffSol γ b f₀ f)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsEnergyPreservingCutoffSol γ b (f t₀) (fun τ ↦ f (t₀ + τ)) :=
  ⟨fun τ hτ ↦ hf.1 (t₀ + τ) (by linarith),
    isContWeightedVelL1_shift hf.2.1 ht₀,
    isWeakHomogBoltzmannSol_shift hb hf₀ hf.2.1 hf.2.2.1 ht₀,
    preservesVelKineticEnergy_shift hf.2.2.2 ht₀⟩

private lemma isEnergyPreservingCutoffSol_congr_init {γ : ℝ} {b : ℝ → ℝ}
    {f₀ g₀ : VelSpace3 → ℝ} (hfg : f₀ =ᵐ[volume] g₀) {g : ℝ → VelSpace3 → ℝ}
    (hg : IsEnergyPreservingCutoffSol γ b g₀ g) :
    IsEnergyPreservingCutoffSol γ b f₀ g := by
  refine ⟨hg.1, hg.2.1, ?_, ?_⟩
  · intro ψ hψ t ht
    obtain ⟨h1, h2, h3, h4⟩ := hg.2.2.1 ψ hψ t ht
    refine ⟨h1, h2, h3, ?_⟩
    have h0 : (∫ v, ψ 0 v * f₀ v) = ∫ v, ψ 0 v * g₀ v :=
      integral_congr_ae (hfg.mono fun v hv ↦ by dsimp only; rw [hv])
    rw [h0]; exact h4
  · refine ⟨hg.2.2.2.1.congr (hfg.symm.mono fun v hv ↦ by dsimp only; rw [hv]),
      fun t ht ↦ ?_⟩
    have hE : velKineticEnergy f₀ = velKineticEnergy g₀ := by
      rw [velKineticEnergy_def, velKineticEnergy_def]
      exact integral_congr_ae (hfg.mono fun v hv ↦ by dsimp only; rw [hv])
    exact ⟨(hg.2.2.2.2 t ht).1, (hg.2.2.2.2 t ht).2.trans hE.symm⟩

private lemma continuousOn_weightedVelL1Norm_two_sub {f g : ℝ → VelSpace3 → ℝ}
    (hf : IsContWeightedVelL1 2 f) (hg : IsContWeightedVelL1 2 g) :
    ContinuousOn (fun τ ↦ weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v)) (Ici 0) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have htf := (hf.2 t₀ ht₀).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
  have htg := (hg.2 t₀ ht₀).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htf htg
  obtain ⟨δ₁, hδ₁, h₁⟩ := htf
  obtain ⟨δ₂, hδ₂, h₂⟩ := htg
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  have hlt1 := h₁ (lt_of_lt_of_le hdist (min_le_left _ _)) ht
  have hlt2 := h₂ (lt_of_lt_of_le hdist (min_le_right _ _)) ht
  have htri : ∀ (u₁ u₂ : VelSpace3 → ℝ),
      MemWeightedVelL1 2 u₁ → MemWeightedVelL1 2 u₂ →
      weightedVelL1Norm 2 (fun v ↦ u₁ v + u₂ v) ≤
        weightedVelL1Norm 2 u₁ + weightedVelL1Norm 2 u₂ := fun u₁ u₂ hu₁ hu₂ ↦ by
    rw [weightedVelL1Norm_eq_mul_abs, weightedVelL1Norm_eq_mul_abs,
      weightedVelL1Norm_eq_mul_abs,
      ← integral_add (memWeightedVelL1_integrable_weight_abs hu₁)
        (memWeightedVelL1_integrable_weight_abs hu₂)]
    refine integral_mono (memWeightedVelL1_integrable_weight_abs (memWeightedVelL1_add hu₁ hu₂))
      ((memWeightedVelL1_integrable_weight_abs hu₁).add
        (memWeightedVelL1_integrable_weight_abs hu₂)) fun v ↦ ?_
    have h1 := abs_add_le (u₁ v) (u₂ v)
    have h2 := mul_le_mul_of_nonneg_left h1 (velPolyWeight_pos 2 v).le
    linarith
  have hneg : ∀ (u : VelSpace3 → ℝ),
      weightedVelL1Norm 2 (fun v ↦ -u v) = weightedVelL1Norm 2 u := fun u ↦ by
    simp only [weightedVelL1Norm_eq_mul_abs, abs_neg]
  have hdf : MemWeightedVelL1 2 (fun v ↦ f t v - f t₀ v) :=
    memWeightedVelL1_sub (hf.1 t ht) (hf.1 t₀ ht₀)
  have hdg : MemWeightedVelL1 2 (fun v ↦ g t v - g t₀ v) :=
    memWeightedVelL1_sub (hg.1 t ht) (hg.1 t₀ ht₀)
  have hsub_le1 : weightedVelL1Norm 2 (fun v ↦ f t v - g t v) -
      weightedVelL1Norm 2 (fun v ↦ f t₀ v - g t₀ v) ≤
      weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) +
        weightedVelL1Norm 2 (fun v ↦ g t v - g t₀ v) := by
    have heq : (fun v ↦ f t v - g t v) =
        fun v ↦ (f t₀ v - g t₀ v) + ((f t v - f t₀ v) + (-(g t v - g t₀ v))) := by
      ext v; ring
    rw [heq]
    have h1 := htri (fun v ↦ f t₀ v - g t₀ v)
      (fun v ↦ (f t v - f t₀ v) + (-(g t v - g t₀ v)))
      (memWeightedVelL1_sub (hf.1 t₀ ht₀) (hg.1 t₀ ht₀))
      (memWeightedVelL1_add hdf (memWeightedVelL1_neg hdg))
    have h2 := htri (fun v ↦ f t v - f t₀ v) (fun v ↦ -(g t v - g t₀ v))
      hdf (memWeightedVelL1_neg hdg)
    rw [hneg] at h2
    linarith
  have hsub_le2 : weightedVelL1Norm 2 (fun v ↦ f t₀ v - g t₀ v) -
      weightedVelL1Norm 2 (fun v ↦ f t v - g t v) ≤
      weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) +
        weightedVelL1Norm 2 (fun v ↦ g t v - g t₀ v) := by
    have heq : (fun v ↦ f t₀ v - g t₀ v) =
        fun v ↦ (f t v - g t v) + ((-(f t v - f t₀ v)) + (g t v - g t₀ v)) := by
      ext v; ring
    rw [heq]
    have h1 := htri (fun v ↦ f t v - g t v)
      (fun v ↦ (-(f t v - f t₀ v)) + (g t v - g t₀ v))
      (memWeightedVelL1_sub (hf.1 t ht) (hg.1 t ht))
      (memWeightedVelL1_add (memWeightedVelL1_neg hdf) hdg)
    have h2 := htri (fun v ↦ -(f t v - f t₀ v)) (fun v ↦ g t v - g t₀ v)
      (memWeightedVelL1_neg hdf) hdg
    rw [hneg] at h2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma weightedVelL1Norm_two_eq_mass_add_energy {f : VelSpace3 → ℝ}
    (hf_nn : 0 ≤ᵐ[volume] f) (hf_l2 : MemWeightedVelL1 2 f) :
    weightedVelL1Norm 2 f = (∫ v, f v) + velKineticEnergy f := by
  rw [weightedVelL1Norm_eq_mul_abs, velKineticEnergy_def]
  have h1 : (∫ v, velPolyWeight 2 v * |f v|) = ∫ v, velPolyWeight 2 v * f v :=
    integral_congr_ae (hf_nn.mono fun v hv ↦ by dsimp only; rw [abs_of_nonneg hv])
  have h2 : (fun v ↦ velPolyWeight 2 v * f v) = fun v ↦ f v + ‖v‖ ^ 2 * f v := by
    ext v; rw [velPolyWeight_two]; ring
  rw [h1, h2, integral_add (hf_l2.integrable zero_le_two) (hf_l2.integrable_mul_norm_sq le_rfl)]

private lemma short_time_unique {γ : ℝ} {b : ℝ → ℝ} (hb : IsCutoffHardPotentialKernel γ b)
    {M₀ E₀ : ℝ} (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀) :
    ∃ t₁ > (0 : ℝ), ∀ {u₀ : VelSpace3 → ℝ} {f g : ℝ → VelSpace3 → ℝ},
      0 ≤ᵐ[volume] u₀ → MemWeightedVelL1 2 u₀ →
      ∫ v, u₀ v = M₀ → velKineticEnergy u₀ = E₀ →
      IsEnergyPreservingCutoffSol γ b u₀ f →
      IsEnergyPreservingCutoffSol γ b u₀ g →
      ∀ t ∈ Icc (0 : ℝ) t₁, g t =ᵐ[volume] f t := by
  obtain ⟨C₀, hC₀_0, hC₀⟩ := cutoff_moment_creation hb hM₀ hE₀
  set Cb : ℝ := cutoffSphMass b
  have hCb0 : 0 ≤ Cb := cutoffSphMass_nonneg hb
  set N₂ : ℝ := M₀ + E₀
  have hN₂_pos : 0 < N₂ := by dsimp only [N₂]; linarith
  set K_tot : ℝ := 4 * Cb * N₂ + 32 * Cb ^ 2 * N₂ * C₀
  have hK_tot0 : 0 ≤ K_tot := by positivity
  set t₁ : ℝ := min 1 (1 / (2 * K_tot + 1))
  have ht₁_pos : 0 < t₁ := lt_min zero_lt_one (div_pos zero_lt_one (by linarith))
  have ht₁_le1 : t₁ ≤ 1 := min_le_left _ _
  have hKt₁ : K_tot * t₁ ≤ 1 / 2 := by
    have h1 : t₁ ≤ 1 / (2 * K_tot + 1) := min_le_right _ _
    have h2 : K_tot * (1 / (2 * K_tot + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * K_tot + 1)]; linarith
    exact (mul_le_mul_of_nonneg_left h1 hK_tot0).trans h2
  refine ⟨t₁, ht₁_pos, ?_⟩
  intro u₀ f g hu₀_nn hu₀_mom hu₀_mass hu₀_kin hf hg
  obtain ⟨hf_nn, hf_cont, hf_sol, hf_kin⟩ := hf
  obtain ⟨hg_nn, hg_cont, hg_sol, hg_kin⟩ := hg
  have hf_full : IsEnergyPreservingCutoffSol γ b u₀ f := ⟨hf_nn, hf_cont, hf_sol, hf_kin⟩
  have hg_full : IsEnergyPreservingCutoffSol γ b u₀ g := ⟨hg_nn, hg_cont, hg_sol, hg_kin⟩
  let D : ℝ → ℝ := fun τ ↦ weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v)
  have hD_cont : ContinuousOn D (Ici 0) := continuousOn_weightedVelL1Norm_two_sub hf_cont hg_cont
  have hD0 : D 0 = 0 := by
    have hf0 := ae_eq_at_zero_of_isWeakHomogBoltzmannSol hf_sol (hu₀_mom.integrable zero_le_two)
      ((hf_cont.1 0 le_rfl).integrable zero_le_two)
    have hg0 := ae_eq_at_zero_of_isWeakHomogBoltzmannSol hg_sol (hu₀_mom.integrable zero_le_two)
      ((hg_cont.1 0 le_rfl).integrable zero_le_two)
    dsimp only [D]; rw [weightedVelL1Norm_eq_mul_abs]
    exact integral_eq_zero_of_ae (hf0.trans hg0.symm |>.mono fun v hv ↦ by
      dsimp only [Pi.zero_apply]; rw [hv, sub_self, abs_zero, mul_zero])
  obtain ⟨t_star, ht_star_mem, ht_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁_pos.le)
      (hD_cont.mono Icc_subset_Ici_self)
  set M : ℝ := D t_star
  have hM_nn : 0 ≤ M := weightedVelL1Norm_nonneg 2 _
  have hf_N₂ : ∀ τ ≥ (0 : ℝ), weightedVelL1Norm 2 (f τ) = N₂ := fun τ hτ ↦ by
    rw [weightedVelL1Norm_two_eq_mass_add_energy (hf_nn τ hτ) (hf_cont.1 τ hτ),
      integral_eq_of_isWeakHomogBoltzmannSol hf_sol hτ, hu₀_mass, (hf_kin.2 τ hτ).2, hu₀_kin]
  have hg_N₂ : ∀ τ ≥ (0 : ℝ), weightedVelL1Norm 2 (g τ) = N₂ := fun τ hτ ↦ by
    rw [weightedVelL1Norm_two_eq_mass_add_energy (hg_nn τ hτ) (hg_cont.1 τ hτ),
      integral_eq_of_isWeakHomogBoltzmannSol hg_sol hτ, hu₀_mass, (hg_kin.2 τ hτ).2, hu₀_kin]
  have hsum_N₂ : ∀ τ ≥ (0 : ℝ),
      weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) = 2 * N₂ :=
    fun τ hτ ↦ by
      rw [weightedVelL1Norm_eq_mul_abs]
      have h1 : (∫ v, velPolyWeight 2 v * |f τ v + g τ v|) =
          ∫ v, (velPolyWeight 2 v * |f τ v| + velPolyWeight 2 v * |g τ v|) :=
        integral_congr_ae ((hf_nn τ hτ).and (hg_nn τ hτ) |>.mono fun v ⟨hv1, hv2⟩ ↦ by
          dsimp only
          rw [abs_of_nonneg (add_nonneg hv1 hv2), abs_of_nonneg hv1, abs_of_nonneg hv2]; ring)
      rw [h1, integral_add (memWeightedVelL1_integrable_weight_abs (hf_cont.1 τ hτ))
          (memWeightedVelL1_integrable_weight_abs (hg_cont.1 τ hτ)),
        ← weightedVelL1Norm_eq_mul_abs, ← weightedVelL1Norm_eq_mul_abs,
        hf_N₂ τ hτ, hg_N₂ τ hτ]; ring
  have hM_le_half : M ≤ (1 / 2 : ℝ) * M := by
    by_cases hts0 : t_star = 0
    · have : M = 0 := by dsimp only [M]; rw [hts0, hD0]
      linarith
    · have hts_pos : 0 < t_star := lt_of_le_of_ne ht_star_mem.1 (Ne.symm hts0)
      have hstep_δ : ∀ δ ∈ Ioo (0 : ℝ) t_star, M - D δ ≤ (1 / 2 : ℝ) * M :=
        fun δ ⟨hδ0, hδ_lt⟩ ↦ by
        set B : ℝ := C₀ * (1 + δ⁻¹)
        have hB0 : 0 ≤ B := mul_nonneg hC₀_0 (by positivity)
        have hmom_bd : ∀ (h : ℝ → VelSpace3 → ℝ),
            IsEnergyPreservingCutoffSol γ b u₀ h →
            ∀ τ ∈ Icc δ t_star,
              MemWeightedVelL1 (2 + γ) (h τ) ∧ weightedVelL1Norm (2 + γ) (h τ) ≤ B :=
          fun h hh τ hτ ↦ by
            have hτ0 : 0 < τ := lt_of_lt_of_le hδ0 hτ.1
            have hc := hC₀ hu₀_nn hu₀_mom hu₀_mass hu₀_kin hh τ hτ0
            refine ⟨hc.1, hc.2.trans (mul_le_mul_of_nonneg_left ?_ hC₀_0)⟩
            have : τ⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ0 hτ.1
            linarith
        have hstab := weightedVelL1Norm_two_sub_le_cutoff hb hu₀_mom hf_nn hg_nn hf_cont hg_cont
          hf_sol hg_sol hδ0 hδ_lt.le hB0 (hmom_bd f hf_full) (hmom_bd g hg_full) hδ_lt.le le_rfl
        have hL1_bd : ∀ τ ∈ Icc δ t_star,
            (∫ v, |f τ v - g τ v|) ≤ 4 * Cb * N₂ * M * τ := fun τ hτ ↦ by
          have hτ0 : 0 ≤ τ := hδ0.le.trans hτ.1
          have h1 := integral_abs_sub_le_cutoff hb hu₀_mom hf_nn hg_nn hf_cont hg_cont
            hf_sol hg_sol hτ0
          have hcont_i : ContinuousOn (fun s ↦
              weightedVelL1Norm 2 (fun v ↦ f s v + g s v) * D s) (Icc 0 τ) := by
            have hsum_eq : EqOn (fun s ↦ weightedVelL1Norm 2 (fun v ↦ f s v + g s v) * D s)
                (fun s ↦ (2 * N₂) * D s) (Icc 0 τ) := fun s hs ↦ by
              dsimp only; rw [hsum_N₂ s hs.1]
            exact (continuousOn_const.mul (hD_cont.mono Icc_subset_Ici_self)).congr hsum_eq
          have hmono : (∫ s in (0 : ℝ)..τ,
              weightedVelL1Norm 2 (fun v ↦ f s v + g s v) * D s) ≤
              ∫ _s in (0 : ℝ)..τ, (2 * N₂ * M) :=
            intervalIntegral.integral_mono_on hτ0
              (hcont_i.intervalIntegrable_of_Icc (μ := volume) hτ0)
              intervalIntegrable_const (fun s hs ↦ by
                rw [hsum_N₂ s hs.1]
                exact mul_le_mul_of_nonneg_left
                  (ht_star_max ⟨hs.1, hs.2.trans (hτ.2.trans ht_star_mem.2)⟩)
                  (by linarith : (0 : ℝ) ≤ 2 * N₂))
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
          have h2 := h1.trans (mul_le_mul_of_nonneg_left hmono (by linarith : (0 : ℝ) ≤ 2 * Cb))
          calc (∫ v, |f τ v - g τ v|) ≤ 2 * Cb * (τ * (2 * N₂ * M)) := h2
            _ = 4 * Cb * N₂ * M * τ := by ring
        have h_int_mom : ∀ (h : ℝ → VelSpace3 → ℝ),
            IsEnergyPreservingCutoffSol γ b u₀ h →
            IntegrableOn (fun τ ↦ weightedVelL1Norm (2 + γ) (h τ)) (Icc δ t_star) volume :=
          fun h hh ↦ by
            have hsh := isEnergyPreservingCutoffSol_shift hb hu₀_mom hh hδ0.le
            have hl2 : IsLInftyWeightedVelL1 2 (fun τ ↦ h (δ + τ)) := by
              refine ⟨N₂, hN₂_pos.le, fun τ hτ ↦ ⟨hsh.2.1.1 τ hτ, ?_⟩⟩
              rw [weightedVelL1Norm_two_eq_mass_add_energy (hsh.1 τ hτ) (hsh.2.1.1 τ hτ),
                integral_eq_of_isWeakHomogBoltzmannSol hh.2.2.1 (by linarith), hu₀_mass,
                (hh.2.2.2.2 (δ + τ) (by linarith)).2, hu₀_kin]
            have hT_nn : 0 ≤ t_star - δ := by linarith
            have hpov := (memWeightedVelL1_of_isWeakHomogBoltzmannSol
              (show 2 < 2 + γ by linarith [hb.1]) hb.toIsNonCutoffHardPotentialKernel
              (hh.1 δ hδ0.le) (hmom_bd h hh δ ⟨le_rfl, hδ_lt.le⟩).1
              hsh.1 hl2 hsh.2.2.1 hsh.2.2.2 hT_nn).2
            have he : MeasurableEmbedding (fun τ : ℝ ↦ τ - δ) :=
              (MeasurableEquiv.subRight δ).measurableEmbedding
            have hmp : MeasurePreserving (fun τ : ℝ ↦ τ - δ) volume volume :=
              measurePreserving_sub_right volume δ
            have hcomp : IntegrableOn (fun τ ↦ weightedVelL1Norm (2 + γ) (h (δ + (τ - δ))))
                ((fun τ : ℝ ↦ τ - δ) ⁻¹' Icc 0 (t_star - δ)) volume :=
              (hmp.restrict_preimage_emb he (s := Icc 0 (t_star - δ))).integrable_comp_emb he
                |>.mpr hpov
            have hpre : (fun τ : ℝ ↦ τ - δ) ⁻¹' Icc 0 (t_star - δ) = Icc δ t_star := by
              ext τ; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;>
                constructor <;> linarith
            rw [hpre] at hcomp
            exact hcomp.congr_fun
              (fun τ _ ↦ by dsimp only; rw [show δ + (τ - δ) = τ by ring]) measurableSet_Icc
        have hL1_cont : ContinuousOn (fun τ ↦ ∫ v, |f τ v - g τ v|) (Icc δ t_star) := by
          intro τ₀ hτ₀
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          have htf := (hf_cont.2 τ₀ (hδ0.le.trans hτ₀.1)).eventually
            (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
          have htg := (hg_cont.2 τ₀ (hδ0.le.trans hτ₀.1)).eventually
            (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htf htg
          obtain ⟨d₁, hd₁, h₁⟩ := htf
          obtain ⟨d₂, hd₂, h₂⟩ := htg
          refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun τ hτ hdist ↦ ?_⟩
          have hlt1 := h₁ (lt_of_lt_of_le hdist (min_le_left _ _)) (hδ0.le.trans hτ.1)
          have hlt2 := h₂ (lt_of_lt_of_le hdist (min_le_right _ _)) (hδ0.le.trans hτ.1)
          have hdf : MemWeightedVelL1 2 (fun v ↦ f τ v - f τ₀ v) :=
            memWeightedVelL1_sub (hf_cont.1 τ (hδ0.le.trans hτ.1))
              (hf_cont.1 τ₀ (hδ0.le.trans hτ₀.1))
          have hdg : MemWeightedVelL1 2 (fun v ↦ g τ v - g τ₀ v) :=
            memWeightedVelL1_sub (hg_cont.1 τ (hδ0.le.trans hτ.1))
              (hg_cont.1 τ₀ (hδ0.le.trans hτ₀.1))
          have h_i1 : Integrable (fun v ↦ |f τ v - g τ v|) volume :=
            (memWeightedVelL1_sub (hf_cont.1 τ (hδ0.le.trans hτ.1))
              (hg_cont.1 τ (hδ0.le.trans hτ.1))).integrable zero_le_two |>.abs
          have h_i2 : Integrable (fun v ↦ |f τ₀ v - g τ₀ v|) volume :=
            (memWeightedVelL1_sub (hf_cont.1 τ₀ (hδ0.le.trans hτ₀.1))
              (hg_cont.1 τ₀ (hδ0.le.trans hτ₀.1))).integrable zero_le_two |>.abs
          have hdom : Integrable (fun v ↦ |f τ v - f τ₀ v| + |g τ v - g τ₀ v|) volume :=
            (hdf.integrable zero_le_two).abs.add (hdg.integrable zero_le_two).abs
          have hle_abs : |(∫ v, |f τ v - g τ v|) - (∫ v, |f τ₀ v - g τ₀ v|)| ≤
              weightedVelL1Norm 2 (fun v ↦ f τ v - f τ₀ v) +
                weightedVelL1Norm 2 (fun v ↦ g τ v - g τ₀ v) := by
            rw [← integral_sub h_i1 h_i2]
            have h1 : |∫ v, (|f τ v - g τ v| - |f τ₀ v - g τ₀ v|)| ≤
                ∫ v, (|f τ v - f τ₀ v| + |g τ v - g τ₀ v|) :=
              abs_integral_le_integral_abs.trans (integral_mono (h_i1.sub h_i2).abs hdom
                fun v ↦ by
                  have ha := abs_abs_sub_abs_le_abs_sub (f τ v - g τ v) (f τ₀ v - g τ₀ v)
                  have hb' : (f τ v - g τ v) - (f τ₀ v - g τ₀ v) =
                      (f τ v - f τ₀ v) - (g τ v - g τ₀ v) := by ring
                  rw [hb'] at ha
                  exact ha.trans (abs_sub _ _))
            have h2 : (∫ v, (|f τ v - f τ₀ v| + |g τ v - g τ₀ v|)) ≤
                weightedVelL1Norm 2 (fun v ↦ f τ v - f τ₀ v) +
                  weightedVelL1Norm 2 (fun v ↦ g τ v - g τ₀ v) := by
              rw [integral_add (hdf.integrable zero_le_two).abs (hdg.integrable zero_le_two).abs,
                weightedVelL1Norm_eq_mul_abs, weightedVelL1Norm_eq_mul_abs]
              refine add_le_add
                (integral_mono (hdf.integrable zero_le_two).abs
                  (memWeightedVelL1_integrable_weight_abs hdf) (fun v ↦ by
                    have h1 := mul_le_mul_of_nonneg_right
                      (one_le_velPolyWeight zero_le_two v) (abs_nonneg (f τ v - f τ₀ v))
                    rwa [one_mul] at h1))
                (integral_mono (hdg.integrable zero_le_two).abs
                  (memWeightedVelL1_integrable_weight_abs hdg) (fun v ↦ by
                    have h1 := mul_le_mul_of_nonneg_right
                      (one_le_velPolyWeight zero_le_two v) (abs_nonneg (g τ v - g τ₀ v))
                    rwa [one_mul] at h1))
            exact h1.trans h2
          rw [Real.dist_eq]; linarith
        have hfg_sum_eq : ∀ τ ∈ Icc δ t_star,
            weightedVelL1Norm (2 + γ) (fun v ↦ f τ v + g τ v) =
              weightedVelL1Norm (2 + γ) (f τ) + weightedVelL1Norm (2 + γ) (g τ) :=
          fun τ hτ ↦ by
            rw [weightedVelL1Norm_eq_mul_abs, weightedVelL1Norm_eq_mul_abs,
              weightedVelL1Norm_eq_mul_abs,
              ← integral_add (memWeightedVelL1_integrable_weight_abs (hmom_bd f hf_full τ hτ).1)
                (memWeightedVelL1_integrable_weight_abs (hmom_bd g hg_full τ hτ).1)]
            refine integral_congr_ae
              ((hf_nn τ (hδ0.le.trans hτ.1)).and (hg_nn τ (hδ0.le.trans hτ.1)) |>.mono
                fun v ⟨hv1, hv2⟩ ↦ by
                  dsimp only
                  rw [abs_of_nonneg (add_nonneg hv1 hv2), abs_of_nonneg hv1,
                    abs_of_nonneg hv2]; ring)
        have hfg_sum_int : IntegrableOn
            (fun τ ↦ weightedVelL1Norm (2 + γ) (fun v ↦ f τ v + g τ v))
            (Icc δ t_star) volume :=
          ((h_int_mom f hf_full).add (h_int_mom g hg_full)).congr_fun
            (fun τ hτ ↦ (hfg_sum_eq τ hτ).symm) measurableSet_Icc
        have hint_term1 : IntervalIntegrable
            (fun τ ↦ weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) * D τ)
            volume δ t_star := by
          have heq : EqOn (fun τ ↦ weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) * D τ)
              (fun τ ↦ (2 * N₂) * D τ) (Icc δ t_star) :=
            fun τ hτ ↦ by dsimp only; rw [hsum_N₂ τ (hδ0.le.trans hτ.1)]
          have hsub : Icc δ t_star ⊆ Ici (0 : ℝ) := fun τ hτ ↦ hδ0.le.trans hτ.1
          exact ((continuousOn_const.mul
            (hD_cont.mono hsub)).congr heq).intervalIntegrable_of_Icc hδ_lt.le
        have hint_term2 : IntervalIntegrable
            (fun τ ↦ (∫ v, |f τ v - g τ v|) *
              weightedVelL1Norm (2 + γ) (fun v ↦ f τ v + g τ v)) volume δ t_star := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_lt.le]
          refine ((hfg_sum_int.mono_set Ioc_subset_Icc_self).const_mul
            (4 * Cb * N₂ * M * t_star)).mono'
            (((hL1_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
              (hfg_sum_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
            abs_of_nonneg (weightedVelL1Norm_nonneg _ _)]
          exact mul_le_mul_of_nonneg_right
            ((hL1_bd τ ⟨hτ.1.le, hτ.2⟩).trans
              (mul_le_mul_of_nonneg_left hτ.2 (by positivity)))
            (weightedVelL1Norm_nonneg _ _)
        have hpt_bd : ∀ τ ∈ Icc δ t_star,
            weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) * D τ +
              (∫ v, |f τ v - g τ v|) *
                weightedVelL1Norm (2 + γ) (fun v ↦ f τ v + g τ v) ≤
            (2 * N₂ + 16 * Cb * N₂ * C₀) * M := fun τ hτ ↦ by
          have hτ_pos : 0 < τ := lt_of_lt_of_le hδ0 hτ.1
          have hτ_le1 : τ ≤ 1 := hτ.2.trans (ht_star_mem.2.trans ht₁_le1)
          have h1 : weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) * D τ ≤ (2 * N₂) * M := by
            rw [hsum_N₂ τ hτ_pos.le]
            exact mul_le_mul_of_nonneg_left
              (ht_star_max ⟨hτ_pos.le, hτ.2.trans ht_star_mem.2⟩) (by linarith)
          have h2 : weightedVelL1Norm (2 + γ) (fun v ↦ f τ v + g τ v) ≤
              2 * C₀ * (1 + τ⁻¹) := by
            rw [hfg_sum_eq τ hτ]
            have hfτ := (hC₀ hu₀_nn hu₀_mom hu₀_mass hu₀_kin hf_full τ hτ_pos).2
            have hgτ := (hC₀ hu₀_nn hu₀_mom hu₀_mass hu₀_kin hg_full τ hτ_pos).2
            linarith
          have h3 : (∫ v, |f τ v - g τ v|) *
              weightedVelL1Norm (2 + γ) (fun v ↦ f τ v + g τ v) ≤
              16 * Cb * N₂ * C₀ * M := by
            have hl1_nn : 0 ≤ ∫ v, |f τ v - g τ v| := integral_nonneg fun _ ↦ abs_nonneg _
            have hmul := mul_le_mul (hL1_bd τ hτ) h2
              (weightedVelL1Norm_nonneg _ _) (by positivity)
            have hsimp : (4 * Cb * N₂ * M * τ) * (2 * C₀ * (1 + τ⁻¹)) =
                8 * Cb * N₂ * C₀ * M * (τ + 1) := by
              have hinv : τ * (1 + τ⁻¹) = τ + 1 := by
                rw [mul_add, mul_one, mul_inv_cancel₀ hτ_pos.ne']
              calc (4 * Cb * N₂ * M * τ) * (2 * C₀ * (1 + τ⁻¹))
                  = 8 * Cb * N₂ * C₀ * M * (τ * (1 + τ⁻¹)) := by ring
                _ = 8 * Cb * N₂ * C₀ * M * (τ + 1) := by rw [hinv]
            rw [hsimp] at hmul
            have h4 : 8 * Cb * N₂ * C₀ * M * (τ + 1) ≤ 8 * Cb * N₂ * C₀ * M * 2 :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            linarith
          linarith
        have hint_le := intervalIntegral.integral_mono_on hδ_lt.le
          (hint_term1.add hint_term2) intervalIntegrable_const hpt_bd
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
        have htot : M - D δ ≤ K_tot * (t_star - δ) * M := by
          have hmul := hstab.trans (mul_le_mul_of_nonneg_left hint_le
            (by linarith : (0 : ℝ) ≤ 2 * Cb))
          have hrhs : 2 * Cb * ((t_star - δ) * ((2 * N₂ + 16 * Cb * N₂ * C₀) * M)) =
              K_tot * (t_star - δ) * M := by
            dsimp only [K_tot]; ring
          linarith
        have hlen : t_star - δ ≤ t₁ := by linarith [ht_star_mem.2]
        have hmul1 : K_tot * (t_star - δ) * M ≤ (K_tot * t₁) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hK_tot0) hM_nn
        exact htot.trans (hmul1.trans (mul_le_mul_of_nonneg_right hKt₁ hM_nn))
      let δseq : ℕ → ℝ := fun n ↦ t_star / ((n : ℝ) + 2)
      have hδ_tend : Tendsto δseq atTop (𝓝[Ici (0 : ℝ)] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.Eventually.of_forall fun n ↦ by
            change 0 ≤ t_star / ((n : ℝ) + 2); positivity)
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using tendsto_const_nhds.div_atTop h1
      have hD_tend : Tendsto (fun n : ℕ ↦ M - D (δseq n)) atTop (𝓝 M) := by
        have h1 : Tendsto (fun n : ℕ ↦ D (δseq n)) atTop (𝓝 0) := by
          rw [← hD0]
          exact (hD_cont 0 le_rfl).tendsto.comp hδ_tend
        simpa using tendsto_const_nhds.sub h1
      refine le_of_tendsto hD_tend (Filter.Eventually.of_forall fun n ↦ ?_)
      refine hstep_δ (δseq n) ⟨by dsimp only [δseq]; positivity, ?_⟩
      dsimp only [δseq]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hM0 : M = 0 := le_antisymm (by linarith) hM_nn
  intro t ht
  have hDt0 : weightedVelL1Norm 2 (fun v ↦ f t v - g t v) = 0 :=
    le_antisymm ((ht_star_max ht).trans_eq hM0) (weightedVelL1Norm_nonneg 2 _)
  rw [weightedVelL1Norm_eq_mul_abs] at hDt0
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun v ↦ mul_nonneg (velPolyWeight_pos 2 v).le (abs_nonneg _))
    (memWeightedVelL1_integrable_weight_abs
      (memWeightedVelL1_sub (hf_cont.1 t ht.1) (hg_cont.1 t ht.1)))).mp hDt0
  exact hae0.mono fun v hv ↦ by
    have habs0 : |f t v - g t v| = 0 :=
      (mul_eq_zero.mp hv).resolve_left (velPolyWeight_pos 2 v).ne'
    linarith [sub_eq_zero.mp (abs_eq_zero.mp habs0)]

/-- **Global uniqueness of energy-preserving cutoff solutions** (Arkeryd 1972; Mischler–Wennberg
1999, Theorem 1.1): for any cutoff hard-potential kernel $(\gamma, b)$ ($\gamma \in (0, 1]$) and
any initial datum $0 \le f_0 \in L^1_2(\mathbb{R}^3)$, any two nonnegative kinetic-energy-preserving
weak solutions $f, g \in C([0, \infty); L^1_2(\mathbb{R}^3))$ with initial datum $f_0$ agree
almost everywhere on $\mathbb{R}^3$ at every time $t \ge 0$. -/
theorem mischlerWennberg_cutoff_unique {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {f₀ : VelSpace3 → ℝ}
    (hf₀_nn : 0 ≤ᵐ[volume] f₀) (hf₀_mom : MemWeightedVelL1 2 f₀)
    {f g : ℝ → VelSpace3 → ℝ}
    (hf : IsEnergyPreservingCutoffSol γ b f₀ f)
    (hg : IsEnergyPreservingCutoffSol γ b f₀ g) :
    ∀ t ≥ (0 : ℝ), g t =ᵐ[volume] f t := by
  have hm0_nn : 0 ≤ ∫ v, f₀ v := integral_nonneg_of_ae hf₀_nn
  by_cases hmass0 : ∫ v, f₀ v = 0
  · have hf₀_zero : f₀ =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hf₀_nn (hf₀_mom.integrable zero_le_two)).mp hmass0
    intro t ht
    have hft := ae_eq_zero_of_isWeakHomogBoltzmannSol_zero hf₀_zero hf.1
      (fun τ hτ ↦ (hf.2.1.1 τ hτ).integrable zero_le_two) hf.2.2.1 t ht
    have hgt := ae_eq_zero_of_isWeakHomogBoltzmannSol_zero hf₀_zero hg.1
      (fun τ hτ ↦ (hg.2.1.1 τ hτ).integrable zero_le_two) hg.2.2.1 t ht
    exact hgt.trans hft.symm
  · have hM₀ : 0 < ∫ v, f₀ v := lt_of_le_of_ne hm0_nn (Ne.symm hmass0)
    have hE₀ : 0 ≤ velKineticEnergy f₀ := by
      rw [velKineticEnergy_def]
      exact integral_nonneg_of_ae (hf₀_nn.mono fun v hv ↦ mul_nonneg (sq_nonneg _) hv)
    obtain ⟨t₁, ht₁_pos, hshort⟩ := short_time_unique hb hM₀ hE₀
    have hind : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * t₁), g t =ᵐ[volume] f t := by
      intro k
      induction k with
      | zero =>
        intro t ht
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0
        have hf0 := ae_eq_at_zero_of_isWeakHomogBoltzmannSol hf.2.2.1
          (hf₀_mom.integrable zero_le_two) ((hf.2.1.1 0 le_rfl).integrable zero_le_two)
        have hg0 := ae_eq_at_zero_of_isWeakHomogBoltzmannSol hg.2.2.1
          (hf₀_mom.integrable zero_le_two) ((hg.2.1.1 0 le_rfl).integrable zero_le_two)
        exact hg0.trans hf0.symm
      | succ k ih =>
        intro t ht
        by_cases hle : t ≤ (k : ℝ) * t₁
        · exact ih t ⟨ht.1, hle⟩
        · push Not at hle
          set tk : ℝ := (k : ℝ) * t₁
          have htk0 : 0 ≤ tk := mul_nonneg (Nat.cast_nonneg k) ht₁_pos.le
          have hs_mem : t - tk ∈ Icc (0 : ℝ) t₁ := by
            refine ⟨by linarith, ?_⟩
            have hsucc : ((k + 1 : ℕ) : ℝ) * t₁ = tk + t₁ := by push_cast; ring
            linarith [ht.2]
          have hgk : g tk =ᵐ[volume] f tk := ih tk ⟨htk0, le_rfl⟩
          have hf_sh := isEnergyPreservingCutoffSol_shift hb hf₀_mom hf htk0
          have hg_sh := isEnergyPreservingCutoffSol_congr_init hgk.symm
            (isEnergyPreservingCutoffSol_shift hb hf₀_mom hg htk0)
          have hftk_mass : ∫ v, f tk v = ∫ v, f₀ v :=
            integral_eq_of_isWeakHomogBoltzmannSol hf.2.2.1 htk0
          have hftk_kin : velKineticEnergy (f tk) = velKineticEnergy f₀ := (hf.2.2.2.2 tk htk0).2
          have hres := hshort (hf.1 tk htk0) (hf.2.1.1 tk htk0) hftk_mass hftk_kin hf_sh hg_sh
            (t - tk) hs_mem
          have heq : tk + (t - tk) = t := by ring
          rwa [heq] at hres
    intro t ht
    obtain ⟨k, hk⟩ := exists_nat_ge (t / t₁)
    exact hind k t ⟨ht, (div_le_iff₀ ht₁_pos).mp hk⟩

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
