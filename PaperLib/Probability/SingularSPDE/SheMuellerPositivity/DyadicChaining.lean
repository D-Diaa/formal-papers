/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.HeatVolterra

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.GreenIncrements
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildMoments
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildUniqueness
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardSubexp
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Bdg
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Calculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Quantitative Dyadic Chaining and `L^{24}` Supremum Tail Bounds for the Whole-Line Mild SHE

Abstract 1D/2D quantitative dyadic chaining tail inequalities, uniform-in-space `L^{2p}` moment
bounds for whole-line mild SHE solutions with $|u_0| \le 1$, and $O((1 + L)\tau^3 / \eta^{24})$
supremum tail bounds for $U(t, x) - (P_t^\alpha u_0)(x)$.

## Main declarations

* `exists_dyadic_chaining_tail_1D`: 1D dyadic chaining tail bound on `[a, b]` (`q > 1`).
* `exists_dyadic_chaining_tail_2D`: 2D dyadic chaining tail bound on `[0, τ] × [a, b]`.
* `exists_uniform_lp_bound_of_bdd_init`: uniform `L^{2p}` bound for initial data `|u₀| ≤ 1`.
* `exists_spatial_sup_tail_bound_mildShe`: 1D spatial `L^{24}` tail bound $C(1+L)\tau^3/\eta^{24}$.
* `exists_spaceTime_sup_tail_bound_mildShe`: 2D space-time `L^{24}` tail bound.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace ProbabilityTheory.SheCore

/-! ### Private Dyadic Grid, Markov, and Geometric Series Helpers -/

section DyadicHelpers

private lemma measure_abs_ge_le_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} (hp : 1 ≤ p) {f : Ω → ℝ} (hmeas : AEStronglyMeasurable f μ)
    (hf : MemLp f p μ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | δ ≤ |f ω|} ≤ ENNReal.ofReal ((∫ ω, |f ω| ^ p ∂μ) / δ ^ p) := by
  have hint : Integrable (fun ω ↦ |f ω| ^ p) μ := by
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using
      (integrable_norm_rpow_iff hmeas (by positivity) (ENNReal.natCast_ne_top p)).mpr hf
  have hae_m : AEMeasurable (fun ω ↦ ENNReal.ofReal (|f ω| ^ p)) μ :=
    ((hmeas.aemeasurable.norm.pow_const p).congr
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ hae_m (ENNReal.ofReal (δ ^ p))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _)]
    at hmarkov
  have hδp : 0 < δ ^ p := pow_pos hδ p
  have hsub : {ω | δ ≤ |f ω|} ⊆ {ω | ENNReal.ofReal (δ ^ p) ≤ ENNReal.ofReal (|f ω| ^ p)} :=
    fun _ hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le hω p)
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.ofReal_div_of_pos hδp, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hδp).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hmarkov

private noncomputable def dyadicPt (a b : ℝ) (hab : a < b) (n k : ℕ) (hk : k ≤ 2 ^ n) : Icc a b :=
  ⟨a + (k : ℝ) / (2 : ℝ) ^ n * (b - a), by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfrac : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 := by rw [div_le_one h2]; exact_mod_cast hk
    exact ⟨by linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg k) h2.le) hba],
      by linarith [mul_le_of_le_one_left hba hfrac]⟩⟩

private lemma dyadicPt_zero_zero {a b : ℝ} (hab : a < b) :
    dyadicPt a b hab 0 0 (le_of_lt Nat.zero_lt_one) = ⟨a, left_mem_Icc.mpr hab.le⟩ := by
  ext; simp [dyadicPt]

private lemma dyadicPt_succ_two_mul {a b : ℝ} (hab : a < b) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    dyadicPt a b hab (n + 1) (2 * k) (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hk) =
      dyadicPt a b hab n k hk := by
  ext; simp only [dyadicPt, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

private lemma abs_dyadicPt_succ_sub {a b : ℝ} (hab : a < b) (n j : ℕ) (hj : j < 2 ^ n) :
    |(dyadicPt a b hab n (j + 1) hj).1 - (dyadicPt a b hab n j hj.le).1| =
      (b - a) / (2 : ℝ) ^ n := by
  have hba : 0 < b - a := sub_pos.mpr hab; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp only [dyadicPt, Nat.cast_add, Nat.cast_one]
  rw [show a + ((j : ℝ) + 1) / (2 : ℝ) ^ n * (b - a) -
      (a + (j : ℝ) / (2 : ℝ) ^ n * (b - a)) = (b - a) / (2 : ℝ) ^ n by field_simp; ring]
  exact abs_of_pos (div_pos hba h2)

private lemma floor_dyadic_le {a b : ℝ} (hab : a < b) (u : Icc a b) (n : ℕ) :
    ⌊(u.1 - a) / (b - a) * (2 : ℝ) ^ n⌋₊ ≤ 2 ^ n := by
  have hfrac : (u.1 - a) / (b - a) ≤ 1 := by rw [div_le_one (sub_pos.mpr hab)]; linarith [u.2.2]
  exact Nat.floor_le_of_le (by push_cast; exact mul_le_of_le_one_left (by positivity) hfrac)

private lemma tendsto_dyadicPt {a b : ℝ} (hab : a < b) (u : Icc a b) :
    Tendsto (fun n ↦ dyadicPt a b hab n ⌊(u.1 - a) / (b - a) * (2 : ℝ) ^ n⌋₊
      (floor_dyadic_le hab u n)) atTop (𝓝 u) := by
  rw [tendsto_subtype_rng, Metric.tendsto_atTop]; intro ε hε
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (b - a))) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set t : ℝ := (u.1 - a) / (b - a)
  have hfl := Nat.floor_le (mul_nonneg (div_nonneg (sub_nonneg.mpr u.2.1) hba.le) h2.le)
  have hlt := Nat.lt_floor_add_one (t * (2 : ℝ) ^ n)
  have hq : |((⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) - t * (2 : ℝ) ^ n) / (2 : ℝ) ^ n| ≤ (2 ^ n)⁻¹ := by
    rw [abs_div, abs_of_pos h2, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) h2.le
  have hN' := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hN'
  rw [Real.dist_eq, show (dyadicPt a b hab n ⌊t * (2 : ℝ) ^ n⌋₊
      (floor_dyadic_le hab u n)).1 - u.1 =
      ((⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) - t * (2 : ℝ) ^ n) / (2 : ℝ) ^ n * (b - a) from by
    simp only [dyadicPt, t]; field_simp [h2.ne', hba.ne']; ring, abs_mul, abs_of_pos hba]
  exact ((mul_le_mul_of_nonneg_right hq hba.le).trans_eq (mul_comm _ _)).trans_lt hN'

private lemma dyadic_level_algebra {b_len K η q : ℝ} {p d m : ℕ} (hp : 1 ≤ p) (hb : 0 ≤ b_len)
    (hq : (d : ℝ) < q) (hη : 0 < η) :
    let θ := (2 : ℝ) ^ (-(q - (d : ℝ)) / (2 * (p : ℝ)))
    let r := (2 : ℝ) ^ (-(q - (d : ℝ)) / 2)
    ((2 : ℝ) ^ d) ^ m * (K * (b_len / (2 : ℝ) ^ m) ^ q / (η / 2 ^ d * (1 - θ) * θ ^ m) ^ p) =
      (K * b_len ^ q / η ^ p * (2 ^ d / (1 - θ)) ^ p) * r ^ m := by
  intro θ r
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hrat : ((2 : ℝ) ^ d) ^ m * ((1 : ℝ) / (2 : ℝ) ^ m) ^ q / (θ ^ m) ^ p = r ^ m := by
    have h2pos : (0 : ℝ) < 2 := two_pos; have hpne : (p : ℝ) ≠ 0 := by positivity
    dsimp only [θ, r]
    rw [one_div, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_neg h2pos.le,
      ← Real.rpow_mul h2pos.le, ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_natCast _ m,
      ← Real.rpow_mul h2pos.le, ← Real.rpow_natCast _ m, ← Real.rpow_mul h2pos.le,
      ← Real.rpow_natCast _ p, ← Real.rpow_mul h2pos.le, ← Real.rpow_natCast _ m,
      ← Real.rpow_mul h2pos.le, ← Real.rpow_add h2pos, ← Real.rpow_sub h2pos]
    congr 1; field_simp; ring
  rw [div_eq_mul_one_div b_len, Real.mul_rpow hb (by positivity), mul_pow, mul_pow, div_pow,
    ← hrat, div_pow]
  field_simp [pow_ne_zero p (sub_pos.mpr hθ1).ne', pow_ne_zero p hη.ne',
    pow_ne_zero p (pow_ne_zero m hθ0.ne'), (by positivity : ((2 : ℝ) ^ d) ^ p ≠ 0)]

private lemma dyadic_telescope_1D {a b : ℝ} (hab : a < b) (f : Icc a b → ℝ)
    {δ : ℕ → ℝ} (hδ : ∀ m, 0 ≤ δ m)
    (hedge : ∀ (m j : ℕ) (hj : j < 2 ^ m),
      |f (dyadicPt a b hab m (j + 1) hj) - f (dyadicPt a b hab m j hj.le)| ≤ δ m) :
    ∀ (n k : ℕ) (hk : k ≤ 2 ^ n),
      |f (dyadicPt a b hab n k hk) - f ⟨a, left_mem_Icc.mpr hab.le⟩| ≤
        ∑ m ∈ Finset.range (n + 1), δ m := by
  intro n; induction n with
  | zero =>
    intro k hk; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [dyadicPt_zero_zero, sub_self, abs_zero, Finset.sum_range_one]; exact hδ 0
    · rw [Finset.sum_range_one, ← dyadicPt_zero_zero hab]; exact hedge 0 0 Nat.zero_lt_one
  | succ n ih =>
    intro k hk; rw [Finset.sum_range_succ]; rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hj_le : j ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
      rw [dyadicPt_succ_two_mul hab n j hj_le]
      exact (ih j hj_le).trans (le_add_of_nonneg_right (hδ (n + 1)))
    · have hj_le : j ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
      have he := hedge (n + 1) (2 * j) (by omega); rw [dyadicPt_succ_two_mul hab n j hj_le] at he
      exact (abs_sub_le _ (f (dyadicPt a b hab n j hj_le)) _).trans (by linarith [ih j hj_le])

private lemma dyadic_telescope_2D {τ a b : ℝ} (hτ : 0 < τ) (hab : a < b)
    (f : Icc (0 : ℝ) τ × Icc a b → ℝ)
    (hf0 : f (⟨0, left_mem_Icc.mpr hτ.le⟩, ⟨a, left_mem_Icc.mpr hab.le⟩) = 0)
    {δ₁ δ₂ : ℕ → ℝ} (hδ₁ : ∀ m, 0 ≤ δ₁ m) (hδ₂ : ∀ m, 0 ≤ δ₂ m)
    (hvert : ∀ (m i j : ℕ) (hi : i < 2 ^ m) (hj : j ≤ 2 ^ m),
      |f (dyadicPt 0 τ hτ m (i + 1) hi, dyadicPt a b hab m j hj) -
        f (dyadicPt 0 τ hτ m i hi.le, dyadicPt a b hab m j hj)| ≤ δ₁ m)
    (hhorz : ∀ (m i j : ℕ) (hi : i ≤ 2 ^ m) (hj : j < 2 ^ m),
      |f (dyadicPt 0 τ hτ m i hi, dyadicPt a b hab m (j + 1) hj) -
        f (dyadicPt 0 τ hτ m i hi, dyadicPt a b hab m j hj.le)| ≤ δ₂ m) :
    ∀ (n i j : ℕ) (hi : i ≤ 2 ^ n) (hj : j ≤ 2 ^ n),
      |f (dyadicPt 0 τ hτ n i hi, dyadicPt a b hab n j hj)| ≤
        ∑ m ∈ Finset.range (n + 1), (δ₁ m + δ₂ m) := by
  intro n; induction n with
  | zero =>
    intro i j hi hj; rw [Finset.sum_range_one]
    have h0 : f (dyadicPt 0 τ hτ 0 0 (le_of_lt Nat.zero_lt_one),
        dyadicPt a b hab 0 0 (le_of_lt Nat.zero_lt_one)) = 0 := by
      rw [dyadicPt_zero_zero, dyadicPt_zero_zero, hf0]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [h0, abs_zero]; exact add_nonneg (hδ₁ 0) (hδ₂ 0)
    · simpa [h0] using (hhorz 0 0 0 (le_of_lt Nat.zero_lt_one) Nat.zero_lt_one).trans
        (le_add_of_nonneg_left (hδ₁ 0))
    · simpa [h0] using (hvert 0 0 0 Nat.zero_lt_one (le_of_lt Nat.zero_lt_one)).trans
        (le_add_of_nonneg_right (hδ₂ 0))
    · have hh := hhorz 0 0 0 (le_of_lt Nat.zero_lt_one) Nat.zero_lt_one; rw [h0, sub_zero] at hh
      have htri := abs_sub_le (f (dyadicPt 0 τ hτ 0 1 le_rfl, dyadicPt a b hab 0 1 le_rfl))
        (f (dyadicPt 0 τ hτ 0 0 (le_of_lt Nat.zero_lt_one), dyadicPt a b hab 0 1 le_rfl)) 0
      rw [sub_zero, sub_zero] at htri; linarith [hvert 0 0 1 Nat.zero_lt_one le_rfl]
  | succ n ih =>
    intro i j hi hj; rw [Finset.sum_range_succ]; set i' := i / 2; set j' := j / 2
    have hi' : i' ≤ 2 ^ n := by rw [pow_succ'] at hi; omega
    have hj' : j' ≤ 2 ^ n := by rw [pow_succ'] at hj; omega
    have h2i' : 2 * i' ≤ 2 ^ (n + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hi'
    have h2j' : 2 * j' ≤ 2 ^ (n + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hj'
    have hv_step : |f (dyadicPt 0 τ hτ (n + 1) i hi, dyadicPt a b hab (n + 1) j hj) -
        f (dyadicPt 0 τ hτ (n + 1) (2 * i') h2i', dyadicPt a b hab (n + 1) j hj)| ≤ δ₁ (n + 1) := by
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · simp only [show 2 * i' = 2 * k by omega, sub_self, abs_zero]; exact hδ₁ (n + 1)
      · simpa only [show 2 * i' = 2 * k by omega] using hvert (n + 1) (2 * k) j (by omega) hj
    have hh_step : |f (dyadicPt 0 τ hτ (n + 1) (2 * i') h2i', dyadicPt a b hab (n + 1) j hj) -
        f (dyadicPt 0 τ hτ (n + 1) (2 * i') h2i', dyadicPt a b hab (n + 1) (2 * j') h2j')| ≤
        δ₂ (n + 1) := by
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · simp only [show 2 * j' = 2 * k by omega, sub_self, abs_zero]; exact hδ₂ (n + 1)
      · simpa only [show 2 * j' = 2 * k by omega] using
          hhorz (n + 1) (2 * i') (2 * k) h2i' (by omega)
    have hparent : |f (dyadicPt 0 τ hτ (n + 1) (2 * i') h2i',
        dyadicPt a b hab (n + 1) (2 * j') h2j')| ≤ ∑ m ∈ Finset.range (n + 1), (δ₁ m + δ₂ m) := by
      rw [dyadicPt_succ_two_mul hτ n i' hi', dyadicPt_succ_two_mul hab n j' hj']
      exact ih i' j' hi' hj'
    have htri1 := abs_sub_le (f (dyadicPt 0 τ hτ (n + 1) i hi, dyadicPt a b hab (n + 1) j hj))
      (f (dyadicPt 0 τ hτ (n + 1) (2 * i') h2i', dyadicPt a b hab (n + 1) j hj)) 0
    have htri2 := abs_sub_le
      (f (dyadicPt 0 τ hτ (n + 1) (2 * i') h2i', dyadicPt a b hab (n + 1) j hj))
      (f (dyadicPt 0 τ hτ (n + 1) (2 * i') h2i', dyadicPt a b hab (n + 1) (2 * j') h2j')) 0
    simp only [sub_zero] at htri1 htri2; linarith

private lemma dyadic_axis_union_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p d : ℕ} (hp : 1 ≤ p) {q : ℝ} (hq : (d : ℝ) < q) {c_mult b_len K η : ℝ}
    (hb : 0 ≤ b_len) (hK : 0 ≤ K) (hη : 0 < η) (I : ℕ → Type*) [∀ m, Fintype (I m)]
    (hcard : ∀ m, (Fintype.card (I m) : ℝ) ≤ c_mult * ((2 : ℝ) ^ d) ^ m)
    (F : ∀ m, I m → Ω → ℝ) (hF_meas : ∀ m i, AEStronglyMeasurable (F m i) μ)
    (hF_mom : ∀ m i, MemLp (F m i) p μ ∧ ∫ ω, |F m i ω| ^ p ∂μ ≤ K * (b_len / (2 : ℝ) ^ m) ^ q) :
    let θ := (2 : ℝ) ^ (-(q - (d : ℝ)) / (2 * (p : ℝ)))
    let r := (2 : ℝ) ^ (-(q - (d : ℝ)) / 2)
    let δ : ℕ → ℝ := fun m ↦ (η / 2 ^ d) * (1 - θ) * θ ^ m
    μ (⋃ m : ℕ, ⋃ i : I m, {ω | δ m ≤ |F m i ω|}) ≤
      ENNReal.ofReal ((c_mult * (2 ^ d / (1 - θ)) ^ p * (1 - r)⁻¹) * K * b_len ^ q / η ^ p) := by
  intro θ r δ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by positivity
  let A : ℝ := c_mult * K * b_len ^ q / η ^ p * (2 ^ d / (1 - θ)) ^ p
  have hc : 0 ≤ c_mult := by
    have h0 := hcard 0; simp only [pow_zero, mul_one] at h0; exact (Nat.cast_nonneg _).trans h0
  have hA : 0 ≤ A := by positivity
  have hlevel : ∀ m : ℕ, μ (⋃ i : I m, {ω | δ m ≤ |F m i ω|}) ≤ ENNReal.ofReal (A * r ^ m) :=
    fun m ↦ (measure_iUnion_fintype_le μ _).trans <|
      calc ∑ i : I m, μ {ω | δ m ≤ |F m i ω|}
        _ ≤ ∑ _i : I m, ENNReal.ofReal (K * (b_len / (2 : ℝ) ^ m) ^ q / (δ m) ^ p) :=
            Finset.sum_le_sum fun i _ ↦
              (measure_abs_ge_le_of_memLp hp (hF_meas m i) (hF_mom m i).1 (hδ_pos m)).trans
                (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hF_mom m i).2
                  (pow_nonneg (hδ_pos m).le p)))
        _ = ENNReal.ofReal ((Fintype.card (I m) : ℝ) *
              (K * (b_len / (2 : ℝ) ^ m) ^ q / (δ m) ^ p)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((c_mult * ((2 : ℝ) ^ d) ^ m) *
              (K * (b_len / (2 : ℝ) ^ m) ^ q / (δ m) ^ p)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcard m) (by positivity))
        _ = ENNReal.ofReal (A * r ^ m) := by
            congr 1; rw [mul_assoc c_mult, dyadic_level_algebra hp hb hq hη]; dsimp only [A, θ, r]
            ring
  calc μ (⋃ m : ℕ, ⋃ i : I m, {ω | δ m ≤ |F m i ω|})
    _ ≤ ∑' m : ℕ, μ (⋃ i : I m, {ω | δ m ≤ |F m i ω|}) := measure_iUnion_le _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (A * r ^ m) := tsum_le_tsum hlevel
    _ = ENNReal.ofReal (A * (1 - r)⁻¹) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg hA (pow_nonneg hr0.le m))
          ((summable_geometric_of_lt_one hr0.le hr1).mul_left A),
          tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
    _ = ENNReal.ofReal ((c_mult * (2 ^ d / (1 - θ)) ^ p * (1 - r)⁻¹) * K * b_len ^ q / η ^ p) := by
        congr 1; dsimp only [A]; ring

end DyadicHelpers

/-! ### Abstract 1D and 2D Quantitative Dyadic Chaining Tail Bounds -/

section AbstractDyadicChaining

/-- **Abstract 1D dyadic chaining tail bound on `[a, b]`**: for `p ≥ 1` and `q > 1`, there is
`C₁ > 0` (depending only on `p, q`) such that any continuous `X : Ω → C(Icc a b, ℝ)` with
$\mathbb{E}[|X_u - X_v|^p] \le K|u - v|^q$ obeys
$\mu\{\sup_{u \in [a, b]} |X_u - X_a| \ge \eta\} \le C_1 K(b - a)^q / \eta^p$. -/
theorem exists_dyadic_chaining_tail_1D.{u} {p : ℕ} (hp : 1 ≤ p) {q : ℝ} (hq : 1 < q) :
    ∃ C₁ > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {a b : ℝ} (hab : a < b) (X : Ω → C(Icc a b, ℝ)),
      (∀ z, AEStronglyMeasurable (fun ω ↦ X ω z) μ) →
      ∀ {K η : ℝ}, 0 ≤ K → 0 < η →
      (∀ z₁ z₂ : Icc a b,
        MemLp (fun ω ↦ X ω z₁ - X ω z₂) p μ ∧
        ∫ ω, |X ω z₁ - X ω z₂| ^ p ∂μ ≤ K * |z₁.1 - z₂.1| ^ q) →
      μ {ω | ∃ z : Icc a b, η ≤ |X ω z - X ω ⟨a, left_mem_Icc.mpr hab.le⟩|} ≤
        ENNReal.ofReal (C₁ * K * (b - a) ^ q / η ^ p) := by
  have hq1 : ((1 : ℕ) : ℝ) < q := by simpa using hq
  set θ : ℝ := (2 : ℝ) ^ (-(q - ((1 : ℕ) : ℝ)) / (2 * (p : ℝ)))
  set r : ℝ := (2 : ℝ) ^ (-(q - ((1 : ℕ) : ℝ)) / 2)
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1; have h1r : 0 < 1 - r := sub_pos.mpr hr1
  refine ⟨1 * (2 ^ (1 : ℕ) / (1 - θ)) ^ p * (1 - r)⁻¹, by positivity,
    fun {Ω} _ {μ} _ {a b} hab X hmeas {K η} hK hη hmom ↦ ?_⟩
  let δ : ℕ → ℝ := fun m ↦ (η / 2 ^ (1 : ℕ)) * (1 - θ) * θ ^ m
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by positivity
  have hδ_sum : ∑' m : ℕ, δ m = η / 2 := by
    simp only [δ, tsum_mul_left, tsum_geometric_of_lt_one hθ0.le hθ1]
    have hne : 1 - θ ≠ 0 := h1θ.ne'; field_simp
  have hδ_s := (summable_geometric_of_lt_one hθ0.le hθ1).mul_left ((η / 2 ^ (1 : ℕ)) * (1 - θ))
  let F : ∀ m, Fin (2 ^ m) → Ω → ℝ := fun m j ω ↦
    X ω (dyadicPt a b hab m (j.1 + 1) j.2) - X ω (dyadicPt a b hab m j.1 j.2.le)
  have hsub : {ω | ∃ z : Icc a b, η ≤ |X ω z - X ω ⟨a, left_mem_Icc.mpr hab.le⟩|} ⊆
      ⋃ m : ℕ, ⋃ j : Fin (2 ^ m), {ω | δ m ≤ |F m j ω|} := by
    intro ω ⟨z, hz⟩; by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
    have hdyad := dyadic_telescope_1D hab (X ω) (fun m ↦ (hδ_pos m).le)
      (fun m j hj ↦ (hnot m ⟨j, hj⟩).le)
    have hlim : Tendsto (fun n ↦
        |X ω (dyadicPt a b hab n ⌊(z.1 - a) / (b - a) * (2 : ℝ) ^ n⌋₊
          (floor_dyadic_le hab z n)) - X ω ⟨a, left_mem_Icc.mpr hab.le⟩|)
        atTop (𝓝 |X ω z - X ω ⟨a, left_mem_Icc.mpr hab.le⟩|) :=
      (((X ω).continuous.tendsto z).comp (tendsto_dyadicPt hab z)).sub tendsto_const_nhds |>.abs
    linarith [le_of_tendsto hlim (Eventually.of_forall fun n ↦
      (hdyad n _ (floor_dyadic_le hab z n)).trans
        ((hδ_s.sum_le_tsum (Finset.range (n + 1)) fun m _ ↦ (hδ_pos m).le).trans_eq hδ_sum))]
  refine (measure_mono hsub).trans (dyadic_axis_union_le hp hq1 (sub_pos.mpr hab).le hK hη
    (fun m ↦ Fin (2 ^ m)) (fun m ↦ by simp) F (fun m j ↦ (hmeas _).sub (hmeas _)) fun m j ↦ by
    have hm := hmom (dyadicPt a b hab m (j.1 + 1) j.2) (dyadicPt a b hab m j.1 j.2.le)
    exact ⟨hm.1, by simpa only [abs_dyadicPt_succ_sub hab m j.1 j.2] using hm.2⟩)

private lemma dyadic_delta_tsum {η θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∑' m : ℕ, (η / 4) * (1 - θ) * θ ^ m = η / 4 := by
  simp only [tsum_mul_left, tsum_geometric_of_lt_one hθ0.le hθ1]
  have hne : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'; field_simp

private lemma dyadic_card_2D_le (m : ℕ) :
    (Fintype.card (Fin (2 ^ m) × Fin (2 ^ m + 1)) : ℝ) ≤ 2 * ((2 : ℝ) ^ (2 : ℕ)) ^ m := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_one]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hsq : ((2 : ℝ) ^ (2 : ℕ)) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [← pow_mul, mul_comm, pow_mul, sq]
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]

/-- **Abstract 2D anisotropic dyadic chaining tail bound on `[0, τ] × [a, b]`**: for `p ≥ 1`
and `q₁, q₂ > 2`, there is `C₂ > 0` (depending only on `p, q₁, q₂`) such that any continuous
`X : Ω → C(Icc 0 τ × Icc a b, ℝ)` vanishing at `(0, a)` with
$\mathbb{E}[|X(u_1,v_1) - X(u_2,v_2)|^p] \le K(|u_1 - u_2|^{q_1} + |v_1 - v_2|^{q_2})$ obeys
$\mu\{\sup_{(u,v)} |X(u,v)| \ge \eta\} \le C_2 K(\tau^{q_1} + (b - a)^{q_2}) / \eta^p$. -/
theorem exists_dyadic_chaining_tail_2D.{u} {p : ℕ} (hp : 1 ≤ p)
    {q₁ q₂ : ℝ} (hq₁ : 2 < q₁) (hq₂ : 2 < q₂) :
    ∃ C₂ > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {τ a b : ℝ} (hτ : 0 < τ) (hab : a < b) (X : Ω → C(Icc (0 : ℝ) τ × Icc a b, ℝ)),
      (∀ ω, X ω (⟨0, left_mem_Icc.mpr hτ.le⟩, ⟨a, left_mem_Icc.mpr hab.le⟩) = 0) →
      (∀ z, AEStronglyMeasurable (fun ω ↦ X ω z) μ) →
      ∀ {K η : ℝ}, 0 ≤ K → 0 < η →
      (∀ u₁ u₂ : Icc (0 : ℝ) τ, ∀ v₁ v₂ : Icc a b,
        MemLp (fun ω ↦ X ω (u₁, v₁) - X ω (u₂, v₂)) p μ ∧
        ∫ ω, |X ω (u₁, v₁) - X ω (u₂, v₂)| ^ p ∂μ ≤
          K * (|u₁.1 - u₂.1| ^ q₁ + |v₁.1 - v₂.1| ^ q₂)) →
      μ {ω | ∃ (t : Icc (0 : ℝ) τ) (v : Icc a b), η ≤ |X ω (t, v)|} ≤
        ENNReal.ofReal (C₂ * K * (τ ^ q₁ + (b - a) ^ q₂) / η ^ p) := by
  have hq₁' : ((2 : ℕ) : ℝ) < q₁ := by simpa using hq₁
  have hq₂' : ((2 : ℕ) : ℝ) < q₂ := by simpa using hq₂
  set θ₁ : ℝ := (2 : ℝ) ^ (-(q₁ - ((2 : ℕ) : ℝ)) / (2 * (p : ℝ)))
  set θ₂ : ℝ := (2 : ℝ) ^ (-(q₂ - ((2 : ℕ) : ℝ)) / (2 * (p : ℝ)))
  set r₁ : ℝ := (2 : ℝ) ^ (-(q₁ - ((2 : ℕ) : ℝ)) / 2)
  set r₂ : ℝ := (2 : ℝ) ^ (-(q₂ - ((2 : ℕ) : ℝ)) / 2)
  have hθ₁0 : 0 < θ₁ := Real.rpow_pos_of_pos two_pos _
  have hθ₂0 : 0 < θ₂ := Real.rpow_pos_of_pos two_pos _
  have hθ₁1 : θ₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hθ₂1 : θ₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hr₁1 : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr₂1 : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.mpr hθ₁1; have h1θ₂ : 0 < 1 - θ₂ := sub_pos.mpr hθ₂1
  have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr hr₁1
  set c₁ : ℝ := 2 * (2 ^ (2 : ℕ) / (1 - θ₁)) ^ p * (1 - r₁)⁻¹
  set c₂ : ℝ := 2 * (2 ^ (2 : ℕ) / (1 - θ₂)) ^ p * (1 - r₂)⁻¹
  refine ⟨max c₁ c₂, lt_max_of_lt_left (by positivity),
    fun {Ω} _ {μ} _ {τ a b} hτ hab X hzero hmeas {K η} hK hη hmom ↦ ?_⟩
  let δ₁ : ℕ → ℝ := fun m ↦ (η / 2 ^ (2 : ℕ)) * (1 - θ₁) * θ₁ ^ m
  let δ₂ : ℕ → ℝ := fun m ↦ (η / 2 ^ (2 : ℕ)) * (1 - θ₂) * θ₂ ^ m
  have hδ₁_pos : ∀ m, 0 < δ₁ m := fun m ↦ by positivity
  have hδ₂_pos : ∀ m, 0 < δ₂ m := fun m ↦ by positivity
  have hδ₁_s := (summable_geometric_of_lt_one hθ₁0.le hθ₁1).mul_left ((η / 2 ^ (2 : ℕ)) * (1 - θ₁))
  have hδ₂_s := (summable_geometric_of_lt_one hθ₂0.le hθ₂1).mul_left ((η / 2 ^ (2 : ℕ)) * (1 - θ₂))
  let FV : ∀ m, Fin (2 ^ m) × Fin (2 ^ m + 1) → Ω → ℝ := fun m ij ω ↦
    X ω (dyadicPt 0 τ hτ m (ij.1.1 + 1) ij.1.2,
      dyadicPt a b hab m ij.2.1 (Nat.lt_succ_iff.mp ij.2.2)) -
    X ω (dyadicPt 0 τ hτ m ij.1.1 ij.1.2.le,
      dyadicPt a b hab m ij.2.1 (Nat.lt_succ_iff.mp ij.2.2))
  let FH : ∀ m, Fin (2 ^ m + 1) × Fin (2 ^ m) → Ω → ℝ := fun m ij ω ↦
    X ω (dyadicPt 0 τ hτ m ij.1.1 (Nat.lt_succ_iff.mp ij.1.2),
      dyadicPt a b hab m (ij.2.1 + 1) ij.2.2) -
    X ω (dyadicPt 0 τ hτ m ij.1.1 (Nat.lt_succ_iff.mp ij.1.2),
      dyadicPt a b hab m ij.2.1 ij.2.2.le)
  let UV := ⋃ m : ℕ, ⋃ ij : Fin (2 ^ m) × Fin (2 ^ m + 1), {ω | δ₁ m ≤ |FV m ij ω|}
  let UH := ⋃ m : ℕ, ⋃ ij : Fin (2 ^ m + 1) × Fin (2 ^ m), {ω | δ₂ m ≤ |FH m ij ω|}
  have hsub : {ω | ∃ (t : Icc (0 : ℝ) τ) (v : Icc a b), η ≤ |X ω (t, v)|} ⊆ UV ∪ UH := by
    intro ω ⟨t, v, htv⟩; by_contra hnot; rw [mem_union, not_or] at hnot
    simp only [UV, UH, mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
    have hdyad := dyadic_telescope_2D hτ hab (X ω) (hzero ω)
      (fun m ↦ (hδ₁_pos m).le) (fun m ↦ (hδ₂_pos m).le)
      (fun m i j hi hj ↦ (hnot.1 m (⟨i, hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩)).le)
      (fun m i j hi hj ↦ (hnot.2 m (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, hj⟩)).le)
    have hlim : Tendsto (fun n ↦
        |X ω (dyadicPt 0 τ hτ n ⌊(t.1 - 0) / (τ - 0) * (2 : ℝ) ^ n⌋₊ (floor_dyadic_le hτ t n),
          dyadicPt a b hab n ⌊(v.1 - a) / (b - a) * (2 : ℝ) ^ n⌋₊ (floor_dyadic_le hab v n))|)
        atTop (𝓝 |X ω (t, v)|) :=
      (((X ω).continuous.tendsto (t, v)).comp
        ((tendsto_dyadicPt hτ t).prodMk_nhds (tendsto_dyadicPt hab v))).abs
    linarith [le_of_tendsto (b := η / 2) hlim (Eventually.of_forall fun n ↦ by
      refine (hdyad n _ _ (floor_dyadic_le hτ t n) (floor_dyadic_le hab v n)).trans ?_
      rw [Finset.sum_add_distrib]
      linarith [(hδ₁_s.sum_le_tsum (Finset.range (n + 1)) fun m _ ↦ (hδ₁_pos m).le).trans_eq
          (by simpa only [δ₁, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
            dyadic_delta_tsum hθ₁0 hθ₁1),
        (hδ₂_s.sum_le_tsum (Finset.range (n + 1)) fun m _ ↦ (hδ₂_pos m).le).trans_eq
          (by simpa only [δ₂, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
            dyadic_delta_tsum hθ₂0 hθ₂1)])]
  have hsumV : μ UV ≤ ENNReal.ofReal (c₁ * K * τ ^ q₁ / η ^ p) :=
    dyadic_axis_union_le hp hq₁' hτ.le hK hη _ dyadic_card_2D_le FV
      (fun m ij ↦ (hmeas _).sub (hmeas _)) fun m ij ↦ by
      have hm := hmom (dyadicPt 0 τ hτ m (ij.1.1 + 1) ij.1.2)
        (dyadicPt 0 τ hτ m ij.1.1 ij.1.2.le)
        (dyadicPt a b hab m ij.2.1 (Nat.lt_succ_iff.mp ij.2.2))
        (dyadicPt a b hab m ij.2.1 (Nat.lt_succ_iff.mp ij.2.2))
      have hdu : |(dyadicPt 0 τ hτ m (ij.1.1 + 1) ij.1.2).1 -
          (dyadicPt 0 τ hτ m ij.1.1 ij.1.2.le).1| = τ / (2 : ℝ) ^ m := by
        simpa only [sub_zero] using abs_dyadicPt_succ_sub hτ m ij.1.1 ij.1.2
      exact ⟨hm.1, by simpa only [hdu, sub_self, abs_zero,
        Real.zero_rpow (by linarith : q₂ ≠ 0), add_zero] using hm.2⟩
  have hsumH : μ UH ≤ ENNReal.ofReal (c₂ * K * (b - a) ^ q₂ / η ^ p) :=
    dyadic_axis_union_le hp hq₂' (sub_pos.mpr hab).le hK hη _
      (fun m ↦ by simpa [Fintype.card_prod, mul_comm] using dyadic_card_2D_le m) FH
      (fun m ij ↦ (hmeas _).sub (hmeas _)) fun m ij ↦ by
      have hm := hmom (dyadicPt 0 τ hτ m ij.1.1 (Nat.lt_succ_iff.mp ij.1.2))
        (dyadicPt 0 τ hτ m ij.1.1 (Nat.lt_succ_iff.mp ij.1.2))
        (dyadicPt a b hab m (ij.2.1 + 1) ij.2.2) (dyadicPt a b hab m ij.2.1 ij.2.2.le)
      exact ⟨hm.1, by simpa only [abs_dyadicPt_succ_sub hab m ij.2.1 ij.2.2, sub_self, abs_zero,
        Real.zero_rpow (by linarith : q₁ ≠ 0), zero_add] using hm.2⟩
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans
    (((add_le_add hsumV hsumH).trans_eq
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm).trans
      (ENNReal.ofReal_le_ofReal ?_))
  linarith [mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) (by positivity : 0 ≤ K * τ ^ q₁ / η ^ p),
    mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (by positivity : 0 ≤ K * (b - a) ^ q₂ / η ^ p),
    show c₁ * K * τ ^ q₁ / η ^ p = c₁ * (K * τ ^ q₁ / η ^ p) by ring,
    show c₂ * K * (b - a) ^ q₂ / η ^ p = c₂ * (K * (b - a) ^ q₂ / η ^ p) by ring,
    show max c₁ c₂ * K * (τ ^ q₁ + (b - a) ^ q₂) / η ^ p =
      max c₁ c₂ * (K * τ ^ q₁ / η ^ p) + max c₁ c₂ * (K * (b - a) ^ q₂ / η ^ p) by ring]

end AbstractDyadicChaining

/-! ### Uniform `L^{2p}` Moment Bound for Bounded Initial Data -/

section UniformLpBound

private noncomputable def volterraK₀ (α lam : ℝ) (p : ℕ) : ℝ :=
  2 * walshBdgConst p ^ (1 / (p : ℝ)) * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))

private noncomputable def volterraKA (α lam T A : ℝ) (p : ℕ) : ℝ :=
  2 * walshBdgConst p ^ (1 / (p : ℝ)) * lam ^ 2 * 2 *
    (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * A ^ 2 * T / 4)

private noncomputable def volterraF (K : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range n,
    (K * Real.sqrt Real.pi) ^ j * s ^ ((j : ℝ) / 2) / Real.Gamma (1 + (j : ℝ) / 2)

private noncomputable def volterraG (K : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (K * Real.sqrt Real.pi) ^ n * s ^ ((n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ) / 2)

private lemma measurable_lineHeatKernel_aux (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 p.2) := by
  simp_rw [lineHeatKernel_def]
  by_cases hα : 0 < α
  · have hs : MeasurableSet {p : ℝ × ℝ | 0 < α ∧ 0 < p.1} := by
      simp only [hα, true_and]; exact measurableSet_lt measurable_const measurable_fst
    exact Measurable.ite hs (by fun_prop) measurable_const
  · simp [hα]

private lemma measurable_uncurry_mildIntegrand_aux {Ω : Type*} [MeasurableSpace Ω] {τ : ℝ}
    (α lam : ℝ) {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))} (hUm : Measurable U)
    (t : Icc (0 : ℝ) τ) (x : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × Ω ↦ lineSheMildIntegrand α lam U t x p.1 p.2) := by
  let S : Set ((ℝ × ℝ) × Ω) := {p | 0 < p.1.1 ∧ p.1.1 ≤ t.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
      (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const)
  rw [show (fun p : (ℝ × ℝ) × Ω ↦ lineSheMildIntegrand α lam U t x p.1 p.2) =
      fun p ↦ if hp : p ∈ S then lam * lineHeatKernel α (t.1 - p.1.1) (x - p.1.2) *
        U p.2 ⟨p.1.1, ⟨hp.1.le, hp.2.trans t.2.2⟩⟩ p.1.2 else 0 from funext fun p ↦ by
      by_cases hp : p ∈ S
      · rw [dite_eq_left hp]; exact lineSheMildIntegrand_of_mem α lam U t x hp p.2
      · rw [dite_eq_right hp]; exact lineSheMildIntegrand_of_not_mem α lam U hp p.2]
  have hs_m : Measurable (fun q : S ↦ q.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_subtype_coe)
  have hy_m : Measurable (fun q : S ↦ q.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_subtype_coe)
  have heval_cont : Continuous (fun r : (C(Icc (0 : ℝ) τ, C(ℝ, ℝ)) × Icc (0 : ℝ) τ) × ℝ ↦
      r.1.1 r.1.2 r.2) :=
    continuous_eval.comp ((continuous_eval.comp continuous_fst).prodMk continuous_snd)
  refine Measurable.dite (f := fun p : S ↦ lam * lineHeatKernel α (t.1 - p.1.1.1) (x - p.1.1.2) *
      U p.1.2 ⟨p.1.1.1, ⟨p.2.1.le, p.2.2.trans t.2.2⟩⟩ p.1.1.2) ?_ measurable_const hS
  exact ((measurable_const.mul ((measurable_lineHeatKernel_aux α).comp
    ((measurable_const.sub hs_m).prodMk (measurable_const.sub hy_m)))).mul
    (heval_cont.measurable.comp (((hUm.comp (measurable_snd.comp measurable_subtype_coe)).prodMk
      hs_m.subtype_mk).prodMk hy_m)))

private lemma integrable_mildKernel_exp_aux {α t A C : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (x : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ if z.1 ∈ Ioc (0 : ℝ) t then
      C * (lineHeatKernel α (t - z.1) (x - z.2) ^ 2 * Real.exp (A * |z.2|)) else 0)
      posHalfLineSpaceTimeMeasure := by
  let M : ℝ := C * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (A * |x| + α * A ^ 2 * t / 4)
  have hdom : IntegrableOn (fun s ↦ M * (t - s) ^ (-(1 / 2 : ℝ))) (Ioc 0 t) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine IntervalIntegrable.const_mul ?_ M
    simpa only [sub_sub_cancel] using (intervalIntegral.intervalIntegrable_rpow'
      (r := -(1 / 2 : ℝ)) (by norm_num) (a := t - t) (b := t - 0)).symm.comp_sub_left t
  have hdom_Ioi : Integrable (fun s ↦ if s ∈ Ioc (0 : ℝ) t then M * (t - s) ^ (-(1 / 2 : ℝ)) else 0)
      (volume.restrict (Ioi 0)) := by
    rw [show (fun s ↦ if s ∈ Ioc (0 : ℝ) t then M * (t - s) ^ (-(1 / 2 : ℝ)) else 0) =
        (Ioc (0 : ℝ) t).indicator (fun s ↦ M * (t - s) ^ (-(1 / 2 : ℝ))) from
      funext fun s ↦ by by_cases hs : s ∈ Ioc (0 : ℝ) t <;> simp [hs],
      integrable_indicator_iff measurableSet_Ioc]
    exact hdom.mono_measure (Measure.restrict_le_self.trans le_rfl)
  have hm_z : Measurable (fun z : ℝ × ℝ ↦ if z.1 ∈ Ioc (0 : ℝ) t then
      C * (lineHeatKernel α (t - z.1) (x - z.2) ^ 2 * Real.exp (A * |z.2|)) else 0) :=
    Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
      (measurable_const.mul ((((measurable_lineHeatKernel_aux α).comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd))).pow_const 2).mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (continuous_abs.measurable.comp measurable_snd)))))
      measurable_const
  rw [posHalfLineSpaceTimeMeasure_def, MeasureTheory.integrable_prod_iff]
  · refine ⟨ae_of_all _ fun s ↦ ?_, hdom_Ioi.mono'
      (hm_z.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable).restrict ?_⟩
    · by_cases hs : s ∈ Ioc (0 : ℝ) t
      · simp only [hs, ↓reduceIte]; rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · simp
        · exact (integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr hlt) A x).const_mul C
      · simp [hs]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      by_cases hs : s ∈ Ioc (0 : ℝ) t
      · rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · simp [hs]
        · have hts : 0 < t - s := sub_pos.mpr hlt
          simp only [hs, ↓reduceIte, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          rw [show (fun y ↦ ‖C * (lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (A * |y|))‖) =
              fun y ↦ C * (lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (A * |y|)) from
            funext fun y ↦ Real.norm_of_nonneg (by positivity), MeasureTheory.integral_const_mul]
          have h4 : (4 * Real.pi * α * (t - s)) ^ (-(1 / 2 : ℝ)) =
              (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ)) :=
            Real.mul_rpow (by positivity) hts.le
          have hexp : Real.exp (A * |x| + α * A ^ 2 * (t - s) / 4) ≤
              Real.exp (A * |x| + α * A ^ 2 * t / 4) := Real.exp_le_exp.mpr <| by
            linarith [mul_le_mul_of_nonneg_left (show t - s ≤ t by linarith [hs.1])
              (by positivity : 0 ≤ α * A ^ 2)]
          calc C * ∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (A * |y|)
            _ ≤ C * (2 * (4 * Real.pi * α * (t - s)) ^ (-(1 / 2 : ℝ)) *
                  Real.exp (A * |x| + α * A ^ 2 * (t - s) / 4)) :=
                mul_le_mul_of_nonneg_left (integral_lineHeatKernel_sq_mul_exp_abs_le hα hts hA x) hC
            _ ≤ M * (t - s) ^ (-(1 / 2 : ℝ)) := by
                rw [h4]; exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp
                  (by positivity)) hC).trans_eq (by dsimp only [M]; ring)
      · simp [hs]
  · exact hm_z.aestronglyMeasurable

private lemma lpSqNorm_walsh_Ioc_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {τ : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ τ W J) {p : ℕ} (hp : 1 ≤ p)
    {H : ℝ × ℝ → Ω → ℝ} (hpred : IsLinePredictableWalshIntegrand μ ℱ τ H)
    (hH_mem : ∀ q, MemLp (H q) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hH_rhs : Integrable (fun q ↦ lpSqNorm μ p (H q)) posHalfLineSpaceTimeMeasure)
    {t : ℝ} (hsupp : ∀ s ∈ Ioi (0 : ℝ), s ∉ Ioc (0 : ℝ) t → ∀ y, H (s, y) = 0) :
    MemLp (J H) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
    IntegrableOn (fun s ↦ ∫ y : ℝ, lpSqNorm μ p (H (s, y))) (Ioc 0 t) ∧
    lpSqNorm μ p (J H) ≤ walshBdgConst p ^ (1 / (p : ℝ)) *
      ∫ s in Ioc (0 : ℝ) t, ∫ y : ℝ, lpSqNorm μ p (H (s, y)) := by
  refine ⟨IsLineWalshIntegralFor.memLp_two_mul_of_minkowski hJ hpred hp hH_mem hH_rhs, ?_, ?_⟩
  · rw [posHalfLineSpaceTimeMeasure_def] at hH_rhs
    exact hH_rhs.integral_prod_left.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  · have hbdg := IsLineWalshIntegralFor.lpNorm_two_mul_le_minkowski_iterated
      hJ hpred hp hH_mem hH_rhs
    have heq : (Ioi (0 : ℝ)).indicator (fun s ↦ ∫ y : ℝ, lpSqNorm μ p (H (s, y))) =
        (Ioc (0 : ℝ) t).indicator (fun s ↦ ∫ y : ℝ, lpSqNorm μ p (H (s, y))) := by
      ext s; by_cases hs : s ∈ Ioc (0 : ℝ) t
      · rw [indicator_of_mem (Ioc_subset_Ioi_self hs), indicator_of_mem hs]
      · by_cases hsi : s ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hsi, indicator_of_notMem hs]
          simp [hsupp s hsi hs, lpSqNorm_zero μ hp]
        · rw [indicator_of_notMem hsi, indicator_of_notMem fun h ↦ hsi (Ioc_subset_Ioi_self h)]
    have hIoi : ∫ s in Ioi (0 : ℝ), ∫ y : ℝ, lpSqNorm μ p (H (s, y)) =
        ∫ s in Ioc (0 : ℝ) t, ∫ y : ℝ, lpSqNorm μ p (H (s, y)) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc, heq]
    exact hIoi ▸ hbdg

private lemma mildShe_sub_caloric_ae_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {τ α lam : ℝ} (hτ : 0 ≤ τ)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ τ W J) {u₀ : C(ℝ, ℝ)}
    {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))}
    (hU : IsWholeLineMildSheSolution μ ℱ τ J α lam u₀ U) (t : Icc (0 : ℝ) τ) (x : ℝ) :
    IsLinePredictableWalshIntegrand μ ℱ τ (lineSheMildIntegrand α lam U t x) ∧
    (fun ω ↦ U ω t x - caloricFlow α u₀ t.1 x) =ᵐ[μ] J (lineSheMildIntegrand α lam U t x) := by
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · rw [show lineSheMildIntegrand α lam U t x = 0 from funext fun z ↦ funext fun ω ↦
      lineSheMildIntegrand_of_not_mem α lam U (t := t) (x := x) (z := z)
        (fun h ↦ by linarith [h.1, h.2, ht0]) ω]
    refine ⟨isLinePredictableWalshIntegrand_zero μ ℱ τ, ?_⟩
    filter_upwards [hJ.map_zero_ae_eq] with ω hω
    rw [show t = ⟨0, left_mem_Icc.mpr hτ⟩ from Subtype.ext ht0.symm,
      hU.init (left_mem_Icc.mpr hτ) ω x, caloricFlow_zero, sub_self]; exact hω.symm
  · obtain ⟨hpred, hae⟩ := hU.mild_eq t ht_pos x
    refine ⟨hpred, hae.mono fun ω hω ↦ ?_⟩
    dsimp only at hω ⊢; rw [hω, caloricFlow_of_pos ht_pos, add_sub_cancel_left]

private lemma abs_caloricFlow_le_one_of_bdd {α : ℝ} (hα : 0 < α) {u₀ : C(ℝ, ℝ)}
    (hu₀ : ∀ x, |u₀ x| ≤ 1) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |caloricFlow α u₀ t x| ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [caloricFlow_zero]; exact hu₀ x
  · rw [caloricFlow_of_pos ht_pos, lineHeatPropagator_def]
    refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _) ((integrable_lineHeatKernel hα ht_pos).comp_sub_left x)
      (.of_forall fun y ↦ by
        dsimp only; rw [abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
        exact mul_le_of_le_one_right (lineHeatKernel_nonneg _ _ _) (hu₀ y)))).trans_eq ?_
    rw [integral_sub_left_eq_self (lineHeatKernel α t) volume x]
    exact integral_lineHeatKernel hα ht_pos

private lemma rpow_half_mul_nat_le_sqrt_pow {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (k : ℕ) :
    t ^ ((k : ℝ) / 2) ≤ Real.sqrt T ^ k := by
  rcases eq_or_ne k 0 with rfl | _
  · simp
  · rw [show (k : ℝ) / 2 = (1 / 2 : ℝ) * (k : ℝ) by ring, Real.rpow_mul ht0,
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt htT) k

private lemma integrableOn_rpow_half_sub_aux {t γ : ℝ} (ht : 0 < t) (hγ : -1 < γ) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * s ^ γ) (Ioc 0 t) := by
  rw [← Ioc_union_Ioc_eq_Ioc (half_pos ht).le (half_le_self ht.le)]
  refine IntegrableOn.union ?_ ?_
  · simpa [mul_comm] using (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos ht).le).mp
      ((intervalIntegral.intervalIntegrable_rpow' hγ).mul_continuousOn
        (continuousOn_of_forall_continuousAt fun s hs ↦ ContinuousAt.rpow (by fun_prop)
          continuousAt_const (Or.inl (by rw [uIcc_of_le (half_pos ht).le] at hs; linarith [hs.2]))))
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (IntervalIntegrable.mul_continuousOn
        (by simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : -1 < -(1 / 2 : ℝ)) (a := t - t) (b := t - t / 2)).comp_sub_left t).symm)
        (continuousOn_of_forall_continuousAt fun s hs ↦ ContinuousAt.rpow continuousAt_id
          continuousAt_const (Or.inl (by rw [uIcc_of_le (by linarith)] at hs; linarith [hs.1]))))

private lemma volterra_step_gamma {K t : ℝ} (ht : 0 < t) (j : ℕ) :
    K * ∫ s in Ioc (0 : ℝ) t, (t - s) ^ (-(1 / 2 : ℝ)) * volterraG K j s =
      volterraG K (j + 1) t := by
  have hγ : -1 < (j : ℝ) / 2 := by linarith [show (0 : ℝ) ≤ (j : ℝ) / 2 by positivity]
  have hGne : Real.Gamma (1 + (j : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + (j : ℝ) / 2)).ne'
  rw [show (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * volterraG K j s) =
      fun s ↦ ((K * Real.sqrt Real.pi) ^ j / Real.Gamma (1 + (j : ℝ) / 2)) *
        ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((j : ℝ) / 2)) from funext fun s ↦ by
      simp only [volterraG]; ring,
    integral_const_mul, integral_Ioc_rpow_half_sub ht hγ, Real.Gamma_one_half_eq,
    show (j : ℝ) / 2 + 1 = 1 + (j : ℝ) / 2 by ring,
    show (j : ℝ) / 2 + 3 / 2 = 1 + ((j + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
    show (j : ℝ) / 2 + 1 / 2 = ((j + 1 : ℕ) : ℝ) / 2 by push_cast; ring]
  simp only [volterraG, pow_succ]; field_simp [hGne]

private lemma volterraF_mul_eq (K t : ℝ) (n : ℕ) :
    (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * volterraF K n s) = fun s ↦ 2 *
      ∑ j ∈ Finset.range n, ((K * Real.sqrt Real.pi) ^ j / Real.Gamma (1 + (j : ℝ) / 2)) *
        ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((j : ℝ) / 2)) := funext fun s ↦ by
  simp only [volterraF]; rw [mul_left_comm, Finset.mul_sum]
  exact congr_arg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma volterraF_integrableOn {K t : ℝ} (ht : 0 < t) (n : ℕ) :
    IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * volterraF K n s) (Ioc 0 t) := by
  rw [volterraF_mul_eq]
  exact (integrable_finsetSum (Finset.range n) fun j _ ↦ (integrableOn_rpow_half_sub_aux ht
    (by linarith [show (0 : ℝ) ≤ (j : ℝ) / 2 by positivity])).const_mul _).const_mul 2

private lemma volterraF_step {K t : ℝ} (ht : 0 < t) (n : ℕ) :
    2 + K * ∫ s in Ioc (0 : ℝ) t, (t - s) ^ (-(1 / 2 : ℝ)) * volterraF K n s =
      volterraF K (n + 1) t := by
  rw [volterraF_mul_eq, integral_const_mul, integral_finsetSum (Finset.range n) fun j _ ↦
    (integrableOn_rpow_half_sub_aux ht
      (by linarith [show (0 : ℝ) ≤ (j : ℝ) / 2 by positivity])).const_mul _,
    mul_left_comm K 2, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range n, K * ∫ s in Ioc (0 : ℝ) t,
      ((K * Real.sqrt Real.pi) ^ j / Real.Gamma (1 + (j : ℝ) / 2)) *
        ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((j : ℝ) / 2)) = volterraG K (j + 1) t := fun j _ ↦ by
    rw [← volterra_step_gamma ht j]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp only [volterraG]; ring
  rw [Finset.sum_congr rfl hterm]
  simp only [volterraF, volterraG, Finset.sum_range_succ', pow_zero, Nat.cast_zero, zero_div,
    Real.rpow_zero, mul_one, add_zero, Real.Gamma_one, div_one]; ring

private lemma lpSqNorm_mildIntegrand_pt_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℝ} (α lam : ℝ) {p : ℕ} (hp : 1 ≤ p) {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))} {A B : ℝ}
    (hU_mem : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ), MemLp (fun ω ↦ U ω s y) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hU_bd : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ), lpSqNorm μ p (fun ω ↦ U ω s y) ≤ B * Real.exp (A * |y|))
    (t : Icc (0 : ℝ) τ) (x : ℝ) (z : ℝ × ℝ) :
    MemLp (lineSheMildIntegrand α lam U t x z) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
    lpSqNorm μ p (lineSheMildIntegrand α lam U t x z) ≤
      if z.1 ∈ Ioc (0 : ℝ) t.1 then
        lam ^ 2 * B * (lineHeatKernel α (t.1 - z.1) (x - z.2) ^ 2 * Real.exp (A * |z.2|))
      else 0 := by
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) t.1
  · rw [show lineSheMildIntegrand α lam U t x z = fun ω ↦
        (lam * lineHeatKernel α (t.1 - z.1) (x - z.2)) *
          U ω ⟨z.1, ⟨hz.1.le, hz.2.trans t.2.2⟩⟩ z.2 from
        funext fun ω ↦ by rw [lineSheMildIntegrand_of_mem _ _ _ t x hz ω, mul_assoc],
      ite_eq_left hz]
    refine ⟨(hU_mem ⟨z.1, ⟨hz.1.le, hz.2.trans t.2.2⟩⟩ z.2).const_mul _, ?_⟩
    rw [lpSqNorm_smul μ hp, mul_pow]
    exact (mul_le_mul_of_nonneg_left (hU_bd _ _) (by positivity)).trans_eq (by ring)
  · rw [show lineSheMildIntegrand α lam U t x z = 0 from
        funext fun ω ↦ lineSheMildIntegrand_of_not_mem α lam U (t := t) (x := x) (z := z) hz ω,
      ite_eq_right hz, lpSqNorm_zero μ hp]; exact ⟨MemLp.zero, le_rfl⟩

private lemma mildIntegrand_norm_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {τ : ℝ} (α lam : ℝ) {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))} (hUm : Measurable U)
    (p : ℕ) (t : Icc (0 : ℝ) τ) (x : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ lpSqNorm μ p (lineSheMildIntegrand α lam U t x q)) :=
  (((continuous_abs.measurable.comp
    (measurable_uncurry_mildIntegrand_aux α lam hUm t x)).pow_const (2 * p)
    |>.stronglyMeasurable.integral_prod_right).measurable).pow_const (1 / (p : ℝ))

private lemma uniform_lp_volterra_step {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {τ α lam T : ℝ} (hα : 0 < α) (hτ : 0 < τ) (hτT : τ ≤ T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ τ W J) {u₀ : C(ℝ, ℝ)} (hu₀ : ∀ x, |u₀ x| ≤ 1)
    {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))} (hU : IsWholeLineMildSheSolution μ ℱ τ J α lam u₀ U)
    {p : ℕ} (hp : 1 ≤ p) {A B_init : ℝ} (hA : 0 ≤ A) (hB_init : 0 ≤ B_init)
    (hU_mem : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ), MemLp (fun ω ↦ U ω s y) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hU_init : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ),
      lpSqNorm μ p (fun ω ↦ U ω s y) ≤ B_init * Real.exp (A * |y|))
    (k : ℕ)
    (ih : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ), lpSqNorm μ p (fun ω ↦ U ω s y) ≤
      volterraF (volterraK₀ α lam p) k s.1 +
        B_init * Real.exp (A * |y|) * volterraG (volterraKA α lam T A p) k s.1)
    (r : Icc (0 : ℝ) τ) (z : ℝ) :
    lpSqNorm μ p (fun ω ↦ U ω r z) ≤
      volterraF (volterraK₀ α lam p) (k + 1) r.1 +
        B_init * Real.exp (A * |z|) * volterraG (volterraKA α lam T A p) (k + 1) r.1 := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  set K₀ := volterraK₀ α lam p; set K_A := volterraKA α lam T A p
  have hK₀ : 0 ≤ K₀ := by have := (walshBdgConst_pos p).le; dsimp only [K₀, volterraK₀]; positivity
  have hK_A : 0 ≤ K_A := by
    have := (walshBdgConst_pos p).le; dsimp only [K_A, volterraKA]; positivity
  rcases eq_or_lt_of_le r.2.1 with hr0 | hr_pos
  · have hpt : lpSqNorm μ p (fun ω ↦ U ω r z) ≤ 1 := by
      rw [show (fun ω ↦ U ω r z) = fun _ ↦ u₀ z from funext fun ω ↦ by
        rw [show r = ⟨0, left_mem_Icc.mpr hτ.le⟩ from Subtype.ext hr0.symm,
          hU.init (left_mem_Icc.mpr hτ.le) ω z], lpSqNorm_const hp, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hu₀ z) 2).trans_eq (one_pow 2)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, (K₀ * Real.sqrt Real.pi) ^ (j + 1) *
        r.1 ^ (((j + 1 : ℕ) : ℝ) / 2) / Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) / 2) :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
        (Real.rpow_nonneg r.2.1 _)) (Real.Gamma_pos_of_pos (by positivity)).le
    have hF_ge : 2 ≤ volterraF K₀ (k + 1) r.1 := by
      simp only [volterraF, Finset.sum_range_succ', pow_zero, Nat.cast_zero, zero_div,
        Real.rpow_zero, mul_one, add_zero, Real.Gamma_one, div_one]; linarith
    have hG_nn : 0 ≤ volterraG K_A (k + 1) r.1 := div_nonneg (mul_nonneg
      (pow_nonneg (by positivity) _) (Real.rpow_nonneg r.2.1 _))
      (Real.Gamma_pos_of_pos (by positivity)).le
    linarith [mul_nonneg (mul_nonneg hB_init (Real.exp_pos (A * |z|)).le) hG_nn]
  · obtain ⟨hpred, hae⟩ := mildShe_sub_caloric_ae_eq hτ.le hJ hU r z
    set H := lineSheMildIntegrand α lam U r z
    have hpt := lpSqNorm_mildIntegrand_pt_le α lam hp hU_mem hU_init r z
    have hnorm_meas := mildIntegrand_norm_measurable (μ := μ) α lam hU.measurable p r z
    have hH_rhs : Integrable (fun q ↦ lpSqNorm μ p (H q)) posHalfLineSpaceTimeMeasure :=
      (integrable_mildKernel_exp_aux hα r.2.1 hA (by positivity : 0 ≤ lam ^ 2 * B_init) z).mono'
        hnorm_meas.aestronglyMeasurable (.of_forall fun q ↦ by
          rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ p _)]; exact (hpt q).2)
    obtain ⟨hJ_mem, hF_int, hbdg⟩ := lpSqNorm_walsh_Ioc_le hJ hp hpred (fun q ↦ (hpt q).1) hH_rhs
      fun s _ hs y ↦ funext fun ω ↦
        lineSheMildIntegrand_of_not_mem α lam U (t := r) (x := z) (z := (s, y)) hs ω
    have hU_tri : lpSqNorm μ p (fun ω ↦ U ω r z) ≤ 2 + 2 * lpSqNorm μ p (J H) := by
      rw [lpSqNorm_congr_ae p (hae.mono fun ω hω ↦ sub_eq_iff_eq_add'.mp hω)]
      have h1 := lpSqNorm_add_le hp (memLp_const (caloricFlow α u₀ r.1 z)) hJ_mem
      rw [lpSqNorm_const hp] at h1
      change lpSqNorm μ p (fun ω ↦ caloricFlow α u₀ r.1 z + J H ω) ≤ _ at h1
      have hcal : caloricFlow α u₀ r.1 z ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _)
          (abs_caloricFlow_le_one_of_bdd hα hu₀ r.2.1 z) 2).trans_eq (one_pow 2)
      linarith
    set c₁ : ℝ := lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))
    set c₂ : ℝ := lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
      Real.exp (α * A ^ 2 * T / 4) * B_init * Real.exp (A * |z|)
    have hdom_F : IntegrableOn (fun s ↦ c₁ * ((r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraF K₀ k s))
        (Ioc 0 r.1) := (volterraF_integrableOn hr_pos k).const_mul c₁
    have hdom_G : IntegrableOn (fun s ↦ c₂ * ((r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraG K_A k s))
        (Ioc 0 r.1) := by
      rw [show (fun s ↦ c₂ * ((r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraG K_A k s)) = fun s ↦
          c₂ * ((K_A * Real.sqrt Real.pi) ^ k / Real.Gamma (1 + (k : ℝ) / 2)) *
            ((r.1 - s) ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2)) from funext fun s ↦ by
        simp only [volterraG]; ring]
      exact (integrableOn_rpow_half_sub_aux hr_pos
        (by linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity])).const_mul _
    have hpt_s : ∀ s ∈ Ioo (0 : ℝ) r.1, ∫ y : ℝ, lpSqNorm μ p (H (s, y)) ≤
        c₁ * ((r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraF K₀ k s) +
        c₂ * ((r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraG K_A k s) := fun s hs ↦ by
      have hrs : 0 < r.1 - s := sub_pos.mpr hs.2
      have hs_mem : s ∈ Icc (0 : ℝ) τ := ⟨hs.1.le, hs.2.le.trans r.2.2⟩
      have hs_ioc : 0 < s ∧ s ≤ r.1 := ⟨hs.1, hs.2.le⟩
      have hy1 : Integrable (fun y ↦
          (lam ^ 2 * volterraF K₀ k s) * lineHeatKernel α (r.1 - s) (z - y) ^ 2) := by
        simpa using (integrable_lineHeatKernel_sq_mul_exp_abs hα hrs 0 z).const_mul _
      have hy2 : Integrable (fun y ↦ (lam ^ 2 * B_init * volterraG K_A k s) *
          (lineHeatKernel α (r.1 - s) (z - y) ^ 2 * Real.exp (A * |y|))) :=
        (integrable_lineHeatKernel_sq_mul_exp_abs hα hrs A z).const_mul _
      have hmono_y : ∫ y : ℝ, lpSqNorm μ p (H (s, y)) ≤
          (∫ y : ℝ, (lam ^ 2 * volterraF K₀ k s) * lineHeatKernel α (r.1 - s) (z - y) ^ 2) +
          ∫ y : ℝ, (lam ^ 2 * B_init * volterraG K_A k s) *
            (lineHeatKernel α (r.1 - s) (z - y) ^ 2 * Real.exp (A * |y|)) := by
        rw [← integral_add hy1 hy2]
        refine integral_mono (((integrable_lineHeatKernel_sq_mul_exp_abs hα hrs A z).const_mul
          (lam ^ 2 * B_init)).mono' (hnorm_meas.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ p _)]; simpa [hs_ioc] using (hpt (s, y)).2))
          (hy1.add hy2) fun y ↦ ?_
        rw [show H (s, y) = fun ω ↦ (lam * lineHeatKernel α (r.1 - s) (z - y)) *
            U ω ⟨s, hs_mem⟩ y from funext fun ω ↦ by
          dsimp only [H]
          rw [lineSheMildIntegrand_of_mem _ _ _ r z (sz := (s, y)) hs_ioc ω, mul_assoc],
          lpSqNorm_smul μ hp, mul_pow]
        exact (mul_le_mul_of_nonneg_left (ih ⟨s, hs_mem⟩ y) (by positivity)).trans_eq (by ring)
      have h4 : (4 * Real.pi * α * (r.1 - s)) ^ (-(1 / 2 : ℝ)) =
          (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (r.1 - s) ^ (-(1 / 2 : ℝ)) :=
        Real.mul_rpow (by positivity) hrs.le
      have hexp : Real.exp (A * |z| + α * A ^ 2 * (r.1 - s) / 4) ≤
          Real.exp (A * |z|) * Real.exp (α * A ^ 2 * T / 4) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr <| by
          linarith [mul_le_mul_of_nonneg_left (show r.1 - s ≤ T by linarith [hs.1, r.2.2, hτT])
            (by positivity : 0 ≤ α * A ^ 2)]
      have hGnn : 0 ≤ volterraG K_A k s := div_nonneg (mul_nonneg
        (pow_nonneg (mul_nonneg hK_A (Real.sqrt_nonneg _)) _) (Real.rpow_nonneg hs.1.le _))
        (Real.Gamma_pos_of_pos (by positivity)).le
      have hcoef : 0 ≤ lam ^ 2 * B_init * volterraG K_A k s := by positivity
      have hy2_le : ∫ y : ℝ, (lam ^ 2 * B_init * volterraG K_A k s) *
            (lineHeatKernel α (r.1 - s) (z - y) ^ 2 * Real.exp (A * |y|)) ≤
          c₂ * ((r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraG K_A k s) := by
        rw [MeasureTheory.integral_const_mul]
        have hstep1 := mul_le_mul_of_nonneg_left
          (integral_lineHeatKernel_sq_mul_exp_abs_le hα hrs hA z) hcoef
        rw [h4] at hstep1
        have hstep2 : (lam ^ 2 * B_init * volterraG K_A k s) *
              (2 * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (r.1 - s) ^ (-(1 / 2 : ℝ))) *
                Real.exp (A * |z| + α * A ^ 2 * (r.1 - s) / 4)) ≤
            (lam ^ 2 * B_init * volterraG K_A k s) *
              (2 * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (r.1 - s) ^ (-(1 / 2 : ℝ))) *
                (Real.exp (A * |z|) * Real.exp (α * A ^ 2 * T / 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) hcoef
        exact (hstep1.trans hstep2).trans_eq (by dsimp only [c₂]; ring)
      linarith [hmono_y, hy2_le,
        show ∫ y : ℝ, (lam ^ 2 * volterraF K₀ k s) * lineHeatKernel α (r.1 - s) (z - y) ^ 2 =
            c₁ * ((r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraF K₀ k s) by
          rw [MeasureTheory.integral_const_mul, integral_lineHeatKernel_sq hα hrs z, h4]
          dsimp only [c₁]; ring]
    have houter : ∫ s in Ioc (0 : ℝ) r.1, ∫ y : ℝ, lpSqNorm μ p (H (s, y)) ≤
        c₁ * (∫ s in Ioc (0 : ℝ) r.1, (r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraF K₀ k s) +
        c₂ * (∫ s in Ioc (0 : ℝ) r.1, (r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraG K_A k s) := by
      have hm := setIntegral_mono_on (hF_int.mono_set Ioo_subset_Ioc_self)
        ((hdom_F.add hdom_G).mono_set Ioo_subset_Ioc_self) measurableSet_Ioo hpt_s
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo] at hm
      simpa only [Pi.add_apply, MeasureTheory.integral_const_mul] using
        hm.trans_eq (integral_add hdom_F hdom_G)
    exact (hU_tri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hbdg.trans
      (mul_le_mul_of_nonneg_left houter (Real.rpow_nonneg (walshBdgConst_pos p).le _)))
      zero_le_two))).trans_eq (by
      rw [show 2 * (walshBdgConst p ^ (1 / (p : ℝ)) *
          (c₁ * (∫ s in Ioc (0 : ℝ) r.1, (r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraF K₀ k s) +
          c₂ * (∫ s in Ioc (0 : ℝ) r.1, (r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraG K_A k s))) =
          K₀ * (∫ s in Ioc (0 : ℝ) r.1, (r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraF K₀ k s) +
          B_init * Real.exp (A * |z|) *
            (K_A * ∫ s in Ioc (0 : ℝ) r.1, (r.1 - s) ^ (-(1 / 2 : ℝ)) * volterraG K_A k s) from by
        dsimp only [K₀, K_A, volterraK₀, volterraKA, c₁, c₂]; ring, ← add_assoc,
        volterraF_step hr_pos k, volterra_step_gamma hr_pos k])

/-- **Uniform `L^{2p}` moment bound for whole-line mild SHE with bounded initial data**: for
`α > 0`, `lam ∈ ℝ`, `T > 0`, `p ≥ 1`, there exists `M_p ≥ 0` (depending only on `α, lam, T, p`)
such that any mild SHE solution `U` on `[0, τ]` (`0 < τ ≤ T`) with `|u₀| ≤ 1` obeys
$\mathbb{E}[|U(t, x)|^{2p}] \le M_p$ uniformly over `(t, x) ∈ [0, τ] × ℝ`. -/
theorem exists_uniform_lp_bound_of_bdd_init.{u} {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {T : ℝ} (hT : 0 < T) {p : ℕ} (hp : 1 ≤ p) :
    ∃ M_p ≥ (0 : ℝ), ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
      {ℱ : Filtration ℝ mΩ} {τ : ℝ}, 0 < τ → τ ≤ T →
      ∀ {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ τ W J →
      ∀ {u₀ : C(ℝ, ℝ)}, (∀ x, |u₀ x| ≤ 1) →
      ∀ {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))},
      IsWholeLineMildSheSolution μ ℱ τ J α lam u₀ U →
      ∀ (t : Icc (0 : ℝ) τ) (x : ℝ),
      MemLp (fun ω ↦ U ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
      ∫ ω, |U ω t x| ^ (2 * p) ∂μ ≤ M_p := by
  set K₀ := volterraK₀ α lam p
  have hK₀ : 0 ≤ K₀ := by have := (walshBdgConst_pos p).le; dsimp only [K₀, volterraK₀]; positivity
  set R₀ : ℝ := K₀ * Real.sqrt Real.pi * Real.sqrt T; have hR₀ : 0 ≤ R₀ := by positivity
  set B_p : ℝ := 2 * ∑' j : ℕ, R₀ ^ j / Real.Gamma (1 + (j : ℝ) / 2)
  refine ⟨B_p ^ p, pow_nonneg (mul_nonneg zero_le_two (tsum_nonneg fun j ↦
    div_nonneg (pow_nonneg hR₀ j) (Real.Gamma_pos_of_pos (by positivity)).le)) p,
    fun {Ω} _ {μ} {ℱ} {τ} hτ hτT {W} {J} hJ {u₀} hu₀ {U} hU t x ↦ ?_⟩
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨Z, hZ, κ, hκ, hZ_mom⟩ := exists_isWholeLineMildSheSolution hτ.le hJ hα lam
    ⟨1, zero_le_one, 0, le_rfl, fun y ↦ by simpa using hu₀ y⟩
  have hUZ : U =ᵐ[μ] Z := mildShe_ae_eq_of_isWholeLineMildSheSolution hα hJ hU hZ
  obtain ⟨C_p, hC_p, hZ_p⟩ := hZ_mom p hp
  have hU_mem : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ),
      MemLp (fun ω ↦ U ω s y) ((2 * p : ℕ) : ℝ≥0∞) μ := fun s y ↦
    (hZ_p s y).1.ae_eq (hUZ.symm.mono fun _ hω ↦ by dsimp only; rw [hω])
  refine ⟨hU_mem t x, ?_⟩
  set A : ℝ := 2 * κ; have hA : 0 ≤ A := by positivity
  set B_init : ℝ := C_p ^ (1 / (p : ℝ)); have hB_init : 0 ≤ B_init := Real.rpow_nonneg hC_p _
  have hU_init : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ),
      lpSqNorm μ p (fun ω ↦ U ω s y) ≤ B_init * Real.exp (A * |y|) := fun s y ↦ by
    have hpow : lpSqNorm μ p (fun ω ↦ U ω s y) ^ p ≤ (B_init * Real.exp (A * |y|)) ^ p := by
      rw [lpSqNorm_congr_ae p (hUZ.mono fun _ hω ↦ congrArg (fun u ↦ u s y) hω),
        ← integral_abs_pow_eq_lpSqNorm_pow hp, mul_pow, ← Real.rpow_natCast B_init,
        ← Real.rpow_mul hC_p, show (1 / (p : ℝ)) * (p : ℝ) = 1 by field_simp, Real.rpow_one,
        ← Real.exp_nat_mul]
      simpa only [A, show ((p : ℝ) * (2 * κ * |y|)) = 2 * p * κ * |y| by ring] using (hZ_p s y).2
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow
  set K_A := volterraKA α lam T A p
  have hK_A : 0 ≤ K_A := by
    have := (walshBdgConst_pos p).le; dsimp only [K_A, volterraKA]; positivity
  have hiter : ∀ k : ℕ, ∀ (s : Icc (0 : ℝ) τ) (y : ℝ),
      lpSqNorm μ p (fun ω ↦ U ω s y) ≤
        volterraF K₀ k s.1 + B_init * Real.exp (A * |y|) * volterraG K_A k s.1 := fun k ↦ by
    induction k with
    | zero => intro s y; simp [volterraF, volterraG, hU_init s y]
    | succ k ih =>
      exact uniform_lp_volterra_step hα hτ hτT hJ hu₀ hU hp hA hB_init hU_mem hU_init k ih
  have hlp_le : lpSqNorm μ p (fun ω ↦ U ω t x) ≤ B_p :=
    ge_of_tendsto (by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
        ((tendsto_pow_div_gamma_one_add_half_zero (K_A * Real.sqrt Real.pi * Real.sqrt T)
          (by positivity)).const_mul (B_init * Real.exp (A * |x|))))
      (Eventually.of_forall fun k ↦ (hiter k t x).trans (add_le_add
        (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦
          div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
            (rpow_half_mul_nat_le_sqrt_pow t.2.1 (t.2.2.trans hτT) j)
            (pow_nonneg (by positivity) j)).trans_eq (mul_pow (K₀ * Real.sqrt Real.pi) _ j).symm)
            (Real.Gamma_pos_of_pos (by positivity)).le).trans
          ((summable_pow_div_gamma_one_add_half R₀ hR₀).sum_le_tsum (Finset.range k) fun j _ ↦
            div_nonneg (pow_nonneg hR₀ j) (Real.Gamma_pos_of_pos (by positivity)).le)) zero_le_two)
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (rpow_half_mul_nat_le_sqrt_pow t.2.1 (t.2.2.trans hτT) k)
            (pow_nonneg (by positivity) k)).trans_eq (mul_pow (K_A * Real.sqrt Real.pi) _ k).symm)
          (Real.Gamma_pos_of_pos (by positivity)).le) (mul_nonneg hB_init (Real.exp_pos _).le))))
  rw [integral_abs_pow_eq_lpSqNorm_pow hp]
  exact pow_le_pow_left₀ (lpSqNorm_nonneg μ p _) hlp_le p

end UniformLpBound

/-! ### Quantitative `L^{24}` Spatial and Space-Time Supremum Tail Bounds for Mild SHE -/

section MildSheSupremumTails

private lemma integrable_lineHeatKernel_sq_slice {α u : ℝ} (hα : 0 < α) (hu : 0 < u) (z : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α u (z - y) ^ 2) := by
  simpa using integrable_lineHeatKernel_sq_mul_exp_abs hα hu 0 z

private lemma integrable_lineHeatKernel_sub_sq_slice {α u₁ u₂ : ℝ} (hα : 0 < α)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (z₁ z₂ : ℝ) :
    Integrable (fun y : ℝ ↦ (lineHeatKernel α u₁ (z₁ - y) - lineHeatKernel α u₂ (z₂ - y)) ^ 2) := by
  have hm : Measurable (fun y : ℝ ↦
      (lineHeatKernel α u₁ (z₁ - y) - lineHeatKernel α u₂ (z₂ - y)) ^ 2) :=
    (((measurable_lineHeatKernel_aux α).comp (measurable_const.prodMk
      (measurable_const.sub measurable_id))).sub ((measurable_lineHeatKernel_aux α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id)))).pow_const 2
  refine (((integrable_lineHeatKernel_sq_slice hα hu₁ z₁).const_mul 2).add
    ((integrable_lineHeatKernel_sq_slice hα hu₂ z₂).const_mul 2)).mono' hm.aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (lineHeatKernel α u₁ (z₁ - y) + lineHeatKernel α u₂ (z₂ - y))]

private lemma integrable_lineHeatKernel_sq_Ioc {α t x : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ ∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2) (Ioc 0 t) := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    (integrable_Ioc_lineHeatKernel_sub_time_sq_exp hα le_rfl ht le_rfl x).2

private lemma lpSqNorm_mild_diff_of_integrableOn {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {τ α lam : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ τ W J) {u₀ : C(ℝ, ℝ)}
    {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))}
    (hU : IsWholeLineMildSheSolution μ ℱ τ J α lam u₀ U) {B₁₂ : ℝ} (hB₁₂ : 0 ≤ B₁₂)
    (hU_mem : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ), MemLp (fun ω ↦ U ω s y) ((2 * 12 : ℕ) : ℝ≥0∞) μ)
    (hU_bd : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ), lpSqNorm μ 12 (fun ω ↦ U ω s y) ≤ B₁₂)
    {t₁ t₂ : Icc (0 : ℝ) τ} (h12 : t₁.1 ≤ t₂.1) (x₁ x₂ : ℝ)
    (hdom1 : IntegrableOn (fun s ↦ ∫ y : ℝ,
      (lineHeatKernel α (t₂.1 - s) (x₂ - y) - lineHeatKernel α (t₁.1 - s) (x₁ - y)) ^ 2)
      (Ioc 0 t₁.1)) :
    lpSqNorm μ 12 (fun ω ↦ (U ω t₂ x₂ - caloricFlow α u₀ t₂.1 x₂) -
      (U ω t₁ x₁ - caloricFlow α u₀ t₁.1 x₁)) ≤
      walshBdgConst 12 ^ (1 / (12 : ℝ)) * lam ^ 2 * B₁₂ *
        ((∫ s in Ioc (0 : ℝ) t₁.1, ∫ y : ℝ,
          (lineHeatKernel α (t₂.1 - s) (x₂ - y) - lineHeatKernel α (t₁.1 - s) (x₁ - y)) ^ 2) +
         (∫ s in Ioc t₁.1 t₂.1, ∫ y : ℝ, lineHeatKernel α (t₂.1 - s) (x₂ - y) ^ 2)) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨hpred₁, hae₁⟩ := mildShe_sub_caloric_ae_eq hτ.le hJ hU t₁ x₁
  obtain ⟨hpred₂, hae₂⟩ := mildShe_sub_caloric_ae_eq hτ.le hJ hU t₂ x₂
  set H₁ := lineSheMildIntegrand α lam U t₁ x₁; set H₂ := lineSheMildIntegrand α lam U t₂ x₂
  set D := H₂ - H₁
  have hJD : (fun ω ↦ (U ω t₂ x₂ - caloricFlow α u₀ t₂.1 x₂) -
      (U ω t₁ x₁ - caloricFlow α u₀ t₁.1 x₁)) =ᵐ[μ] J D := by
    filter_upwards [hae₁, hae₂, IsLineWalshIntegralFor.map_sub hJ hpred₂ hpred₁]
      with ω h1 h2 hsub; rw [h1, h2, hsub]; rfl
  have hU_bd_exp : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ),
      lpSqNorm μ 12 (fun ω ↦ U ω s y) ≤ B₁₂ * Real.exp ((0 : ℝ) * |y|) := fun s y ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hU_bd s y
  have hpt1 := lpSqNorm_mildIntegrand_pt_le α lam (by norm_num : 1 ≤ 12) hU_mem hU_bd_exp t₁ x₁
  have hpt2 := lpSqNorm_mildIntegrand_pt_le α lam (by norm_num : 1 ≤ 12) hU_mem hU_bd_exp t₂ x₂
  have hnorm_meas : Measurable (fun z : ℝ × ℝ ↦ lpSqNorm μ 12 (D z)) :=
    (((continuous_abs.measurable.comp
      ((measurable_uncurry_mildIntegrand_aux α lam hU.measurable t₂ x₂).sub
       (measurable_uncurry_mildIntegrand_aux α lam hU.measurable t₁ x₁))).pow_const (2 * 12)
      |>.stronglyMeasurable.integral_prod_right).measurable).pow_const (1 / (12 : ℝ))
  obtain ⟨_, hF_int, hbdg⟩ := lpSqNorm_walsh_Ioc_le hJ (by norm_num : 1 ≤ 12)
    (isLinePredictableWalshIntegrand_sub hpred₂ hpred₁) (fun z ↦ (hpt2 z).1.sub (hpt1 z).1)
    ((((integrable_mildKernel_exp_aux hα t₂.2.1 le_rfl (by positivity : 0 ≤ lam ^ 2 * B₁₂)
      x₂).const_mul 2).add ((integrable_mildKernel_exp_aux hα t₁.2.1 le_rfl
        (by positivity : 0 ≤ lam ^ 2 * B₁₂) x₁).const_mul 2)).mono'
      hnorm_meas.aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ 12 _)]
        exact (lpSqNorm_sub_le (by norm_num) (hpt2 z).1 (hpt1 z).1).trans
          (add_le_add (mul_le_mul_of_nonneg_left (hpt2 z).2 zero_le_two)
            (mul_le_mul_of_nonneg_left (hpt1 z).2 zero_le_two))))
    fun s _ hs y ↦ funext fun ω ↦ by
      have hs1 : ¬ (0 < s ∧ s ≤ t₁.1) := fun h ↦ hs ⟨h.1, h.2.trans h12⟩
      simp [H₁, H₂, lineSheMildIntegrand_of_not_mem α lam U (t := t₂) (x := x₂) (z := (s, y)) hs,
        lineSheMildIntegrand_of_not_mem α lam U (t := t₁) (x := x₁) (z := (s, y)) hs1]
  have hun : Ioc (0 : ℝ) t₁.1 ∪ Ioc t₁.1 t₂.1 = Ioc (0 : ℝ) t₂.1 := Ioc_union_Ioc_eq_Ioc t₁.2.1 h12
  have hF_split : ∫ s in Ioc (0 : ℝ) t₂.1, ∫ y : ℝ, lpSqNorm μ 12 (D (s, y)) =
      (∫ s in Ioc (0 : ℝ) t₁.1, ∫ y : ℝ, lpSqNorm μ 12 (D (s, y))) +
        ∫ s in Ioc t₁.1 t₂.1, ∫ y : ℝ, lpSqNorm μ 12 (D (s, y)) := by
    rw [← hun]; exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hF_int.mono_set (hun ▸ subset_union_left)) (hF_int.mono_set (hun ▸ subset_union_right))
  have hpart1 : ∫ s in Ioc (0 : ℝ) t₁.1, ∫ y : ℝ, lpSqNorm μ 12 (D (s, y)) ≤
      (lam ^ 2 * B₁₂) * ∫ s in Ioc (0 : ℝ) t₁.1, ∫ y : ℝ,
        (lineHeatKernel α (t₂.1 - s) (x₂ - y) - lineHeatKernel α (t₁.1 - s) (x₁ - y)) ^ 2 := by
    rw [← integral_const_mul, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on ((hF_int.mono_set (Ioc_subset_Ioc_right h12)).mono_set
      Ioo_subset_Ioc_self) ((hdom1.mono_set Ioo_subset_Ioc_self).const_mul (lam ^ 2 * B₁₂))
      measurableSet_Ioo fun s hs ↦ ?_
    have hs1 : 0 < s ∧ s ≤ t₁.1 := ⟨hs.1, hs.2.le⟩
    have hs2 : 0 < s ∧ s ≤ t₂.1 := ⟨hs.1, hs.2.le.trans h12⟩
    have hs_mem : s ∈ Icc (0 : ℝ) τ := ⟨hs.1.le, hs.2.le.trans (h12.trans t₂.2.2)⟩
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono ((((integrable_lineHeatKernel_sq_slice hα
          (sub_pos.mpr (hs.2.trans_le h12)) x₂).const_mul (2 * lam ^ 2 * B₁₂)).add
        ((integrable_lineHeatKernel_sq_slice hα (sub_pos.mpr hs.2) x₁).const_mul
          (2 * lam ^ 2 * B₁₂))).mono' (hnorm_meas.comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ 12 _)]
        have htri := lpSqNorm_sub_le (by norm_num) (hpt2 (s, y)).1 (hpt1 (s, y)).1
        have ha1 := (hpt2 (s, y)).2; have hb1 := (hpt1 (s, y)).2
        simp only [show s ∈ Ioc (0 : ℝ) t₂.1 from hs2, show s ∈ Ioc (0 : ℝ) t₁.1 from hs1,
          ↓reduceIte, zero_mul, Real.exp_zero, mul_one] at ha1 hb1
        dsimp only [D, Pi.sub_apply, H₁, H₂, Pi.add_apply] at htri ⊢; nlinarith))
      ((integrable_lineHeatKernel_sub_sq_slice hα (sub_pos.mpr (hs.2.trans_le h12))
        (sub_pos.mpr hs.2) x₂ x₁).const_mul _) fun y ↦ ?_
    rw [show D (s, y) = fun ω ↦ (lam * (lineHeatKernel α (t₂.1 - s) (x₂ - y) -
        lineHeatKernel α (t₁.1 - s) (x₁ - y))) * U ω ⟨s, hs_mem⟩ y from funext fun ω ↦ by
        simp only [D, Pi.sub_apply, H₁, H₂,
          lineSheMildIntegrand_of_mem _ _ _ t₁ x₁ (sz := (s, y)) hs1,
          lineSheMildIntegrand_of_mem _ _ _ t₂ x₂ (sz := (s, y)) hs2]; ring,
      lpSqNorm_smul μ (by norm_num), mul_pow]
    exact (mul_le_mul_of_nonneg_left (hU_bd ⟨s, hs_mem⟩ y) (by positivity)).trans_eq (by ring)
  have hpart2 : ∫ s in Ioc t₁.1 t₂.1, ∫ y : ℝ, lpSqNorm μ 12 (D (s, y)) ≤ (lam ^ 2 * B₁₂) *
      ∫ s in Ioc t₁.1 t₂.1, ∫ y : ℝ, lineHeatKernel α (t₂.1 - s) (x₂ - y) ^ 2 := by
    have hdom2 : IntegrableOn (fun s ↦ ∫ y : ℝ, lineHeatKernel α (t₂.1 - s) (x₂ - y) ^ 2)
        (Ioc t₁.1 t₂.1) := by
      simpa only [zero_mul, Real.exp_zero, mul_one] using
        (integrable_Ioc_lineHeatKernel_sub_time_sq_exp hα t₁.2.1 h12 le_rfl x₂).2
    rw [← integral_const_mul, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on ((hF_int.mono_set (Ioc_subset_Ioc_left t₁.2.1)).mono_set
      Ioo_subset_Ioc_self) ((hdom2.mono_set Ioo_subset_Ioc_self).const_mul (lam ^ 2 * B₁₂))
      measurableSet_Ioo fun s hs ↦ ?_
    have hs2 : s ∈ Ioc (0 : ℝ) t₂.1 := ⟨t₁.2.1.trans_lt hs.1, hs.2.le⟩
    have hHeq : ∀ y, D (s, y) = H₂ (s, y) := fun y ↦ funext fun ω ↦ by
      simp [D, H₁, lineSheMildIntegrand_of_not_mem α lam U (t := t₁) (x := x₁) (z := (s, y))
        (fun h ↦ not_lt.mpr h.2 hs.1)]
    have hker := integrable_lineHeatKernel_sq_slice hα (sub_pos.mpr hs.2) x₂
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono ((hker.const_mul (lam ^ 2 * B₁₂)).mono' (hnorm_meas.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ 12 _), hHeq y]
      simpa only [hs2, ↓reduceIte, zero_mul, Real.exp_zero, mul_one] using (hpt2 (s, y)).2))
      (hker.const_mul (lam ^ 2 * B₁₂)) fun y ↦ ?_
    rw [hHeq y]
    simpa only [hs2, ↓reduceIte, zero_mul, Real.exp_zero, mul_one] using (hpt2 (s, y)).2
  dsimp only [D] at hJD
  rw [← lpSqNorm_congr_ae 12 hJD, hF_split] at hbdg
  exact (hbdg.trans (mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2)
    (Real.rpow_nonneg (walshBdgConst_pos 12).le _))).trans_eq
    (by rw [← mul_add, ← mul_assoc, ← mul_assoc]; rfl)

private lemma integral_Ioc_sub_space_sq_le_sqrt {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (x₁ x₂ : ℝ) :
    ∫ s in Ioc (0 : ℝ) t, ∫ y : ℝ,
        (lineHeatKernel α (t - s) (x₂ - y) - lineHeatKernel α (t - s) (x₁ - y)) ^ 2 ≤
      4 * Real.sqrt (t / (Real.pi * α)) := by
  have h1 := integrable_lineHeatKernel_sq_Ioc (x := x₁) hα ht
  have h2 := integrable_lineHeatKernel_sq_Ioc (x := x₂) hα ht
  have hsub : IntegrableOn (fun s ↦ ∫ y : ℝ,
      (lineHeatKernel α (t - s) (x₂ - y) - lineHeatKernel α (t - s) (x₁ - y)) ^ 2) (Ioc 0 t) := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using
      integrable_Ioc_lineHeatKernel_sub_space_sq_exp hα ht le_rfl x₂ x₁
  have hmono : ∫ s in Ioc (0 : ℝ) t, ∫ y : ℝ,
        (lineHeatKernel α (t - s) (x₂ - y) - lineHeatKernel α (t - s) (x₁ - y)) ^ 2 ≤
      (2 * ∫ s in Ioc (0 : ℝ) t, ∫ y : ℝ, lineHeatKernel α (t - s) (x₂ - y) ^ 2) +
      (2 * ∫ s in Ioc (0 : ℝ) t, ∫ y : ℝ, lineHeatKernel α (t - s) (x₁ - y) ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h2.const_mul 2) (h1.const_mul 2),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on (hsub.mono_set Ioo_subset_Ioc_self)
      ((IntegrableOn.add (h2.const_mul 2) (h1.const_mul 2)).mono_set Ioo_subset_Ioc_self)
      measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have ha := integrable_lineHeatKernel_sq_slice hα hts x₂
    have hb := integrable_lineHeatKernel_sq_slice hα hts x₁
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_add (ha.const_mul 2) (hb.const_mul 2)]
    refine integral_mono (integrable_lineHeatKernel_sub_sq_slice hα hts hts x₂ x₁)
      ((ha.const_mul 2).add (hb.const_mul 2)) fun y ↦ ?_
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (lineHeatKernel α (t - s) (x₂ - y) + lineHeatKernel α (t - s) (x₁ - y))]
  rw [integral_Ioc_lineHeatKernel_sq hα ht x₂, integral_Ioc_lineHeatKernel_sq hα ht x₁] at hmono
  linarith

private lemma mildShe_increment_pow_24_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {τ α lam : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ τ W J) {u₀ : C(ℝ, ℝ)}
    {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))}
    (hU : IsWholeLineMildSheSolution μ ℱ τ J α lam u₀ U)
    {B₁₂ : ℝ} (hB₁₂ : 0 ≤ B₁₂)
    (hU_mem : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ), MemLp (fun ω ↦ U ω s y) ((2 * 12 : ℕ) : ℝ≥0∞) μ)
    (hU_bd : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ), lpSqNorm μ 12 (fun ω ↦ U ω s y) ≤ B₁₂)
    (t₁ t₂ : Icc (0 : ℝ) τ) (x₁ x₂ : ℝ) :
    ∫ ω, |(U ω t₁ x₁ - caloricFlow α u₀ t₁.1 x₁) -
      (U ω t₂ x₂ - caloricFlow α u₀ t₂.1 x₂)| ^ (24 : ℕ) ∂μ ≤
      (2 ^ 24 * (walshBdgConst 12 ^ (1 / (12 : ℝ)) * lam ^ 2 * B₁₂) ^ 12 *
        max ((2 / (Real.pi * α)) ^ 6)
          ((9 / (2 * α * Real.sqrt (2 * Real.pi)) * (4 / Real.sqrt (Real.pi * α))) ^ 6)) *
        τ ^ 3 * (|t₁.1 - t₂.1| ^ (3 : ℝ) + |x₁ - x₂| ^ (6 : ℝ)) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  set A₀ : ℝ := walshBdgConst 12 ^ (1 / (12 : ℝ)) * lam ^ 2 * B₁₂
  have hA₀ : 0 ≤ A₀ := by have := (walshBdgConst_pos 12).le; positivity
  set N : Icc (0 : ℝ) τ → ℝ → Ω → ℝ := fun t x ω ↦ U ω t x - caloricFlow α u₀ t.1 x
  have hN_mem : ∀ t x, MemLp (N t x) ((2 * 12 : ℕ) : ℝ≥0∞) μ := fun t x ↦
    (hU_mem t x).sub (memLp_const _)
  have hspatial : ∀ (t : Icc (0 : ℝ) τ) (y₁ y₂ : ℝ),
      lpSqNorm μ 12 (fun ω ↦ N t y₂ ω - N t y₁ ω) ^ 12 ≤
        A₀ ^ 12 * (9 / (2 * α * Real.sqrt (2 * Real.pi)) * (4 / Real.sqrt (Real.pi * α))) ^ 6 *
          τ ^ 3 * |y₁ - y₂| ^ 6 := fun t y₁ y₂ ↦ by
    have h1 := lpSqNorm_mild_diff_of_integrableOn hα hτ hJ hU hB₁₂ hU_mem hU_bd
      (le_rfl : t.1 ≤ t.1) y₁ y₂ (by
        simpa only [zero_mul, Real.exp_zero, mul_one] using
          integrable_Ioc_lineHeatKernel_sub_space_sq_exp hα t.2.1 le_rfl y₂ y₁)
    simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero] at h1
    set E := ∫ s in Ioc (0 : ℝ) t.1, ∫ y : ℝ,
      (lineHeatKernel α (t.1 - s) (y₂ - y) - lineHeatKernel α (t.1 - s) (y₁ - y)) ^ 2
    have hrt : 4 * Real.sqrt (t.1 / (Real.pi * α)) ≤ 4 / Real.sqrt (Real.pi * α) * Real.sqrt τ := by
      rw [Real.sqrt_div t.2.1]; exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt t.2.2) (Real.sqrt_nonneg _)) (by norm_num)).trans_eq (by ring)
    have hE_sq : E ^ 2 ≤ (9 / (2 * α * Real.sqrt (2 * Real.pi)) *
        (4 / Real.sqrt (Real.pi * α))) * Real.sqrt τ * |y₁ - y₂| := by
      rw [sq, abs_sub_comm y₁ y₂]
      exact (mul_le_mul (integral_Ioc_lineHeatKernel_sub_space_sq_le hα t.2.1 y₂ y₁)
        ((integral_Ioc_sub_space_sq_le_sqrt hα t.2.1 y₁ y₂).trans hrt)
        (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hE12 : E ^ 12 ≤ (9 / (2 * α * Real.sqrt (2 * Real.pi)) *
        (4 / Real.sqrt (Real.pi * α))) ^ 6 * τ ^ 3 * |y₁ - y₂| ^ 6 :=
      ((pow_le_pow_left₀ (sq_nonneg E) hE_sq 6).trans_eq' (by rw [← pow_mul])).trans_eq
        (by rw [mul_pow, mul_pow, show Real.sqrt τ ^ 6 = τ ^ 3 by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hτ.le]])
    exact (pow_le_pow_left₀ (lpSqNorm_nonneg μ 12 _) h1 12).trans (by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hE12 (pow_nonneg hA₀ 12)).trans_eq (by ring))
  have htemporal : ∀ {s₁ s₂ : Icc (0 : ℝ) τ}, s₁.1 ≤ s₂.1 → ∀ (y : ℝ),
      lpSqNorm μ 12 (fun ω ↦ N s₂ y ω - N s₁ y ω) ^ 12 ≤
        A₀ ^ 12 * (2 / (Real.pi * α)) ^ 6 * τ ^ 3 * |s₁.1 - s₂.1| ^ 3 := fun {s₁ s₂} hle y ↦ by
    have h3 : lpSqNorm μ 12 (fun ω ↦ N s₂ y ω - N s₁ y ω) ≤
        A₀ * (Real.sqrt (2 / (Real.pi * α)) * Real.sqrt (s₂.1 - s₁.1)) :=
      (lpSqNorm_mild_diff_of_integrableOn hα hτ hJ hU hB₁₂ hU_mem hU_bd hle y y (by
        simpa only [zero_mul, Real.exp_zero, mul_one] using
          (integrable_Ioc_lineHeatKernel_sub_time_sq_exp hα s₁.2.1 hle le_rfl y).1)).trans
        (mul_le_mul_of_nonneg_left (integral_Ioc_lineHeatKernel_sub_time_sq_le hα s₁.2.1 hle y) hA₀)
    have h6 : (s₂.1 - s₁.1) ^ 6 ≤ τ ^ 3 * |s₁.1 - s₂.1| ^ 3 := by
      rw [show |s₁.1 - s₂.1| = s₂.1 - s₁.1 by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)],
        show (6 : ℕ) = 3 + 3 by norm_num, pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hle) (by linarith [s₁.2.1, s₂.2.2]) 3)
        (pow_nonneg (sub_nonneg.mpr hle) 3)
    exact ((pow_le_pow_left₀ (lpSqNorm_nonneg μ 12 _) h3 12).trans_eq (by
      simp_rw [mul_pow]
      rw [show Real.sqrt (2 / (Real.pi * α)) ^ 12 = (2 / (Real.pi * α)) ^ 6 by
          rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, Real.sq_sqrt (by positivity)],
        show Real.sqrt (s₂.1 - s₁.1) ^ 12 = (s₂.1 - s₁.1) ^ 6 by
          rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, Real.sq_sqrt (sub_nonneg.mpr hle)]]
      ring)).trans ((mul_le_mul_of_nonneg_left h6
        (by positivity : 0 ≤ A₀ ^ 12 * (2 / (Real.pi * α)) ^ 6)).trans_eq (by ring))
  have hcombine : ∀ {s₁ s₂ : Icc (0 : ℝ) τ}, s₁.1 ≤ s₂.1 → ∀ (y₁ y₂ : ℝ),
      lpSqNorm μ 12 (fun ω ↦ N s₂ y₂ ω - N s₁ y₁ ω) ^ 12 ≤ 2 ^ 24 * A₀ ^ 12 *
          max ((2 / (Real.pi * α)) ^ 6)
            ((9 / (2 * α * Real.sqrt (2 * Real.pi)) * (4 / Real.sqrt (Real.pi * α))) ^ 6) *
          τ ^ 3 * (|s₁.1 - s₂.1| ^ 3 + |y₁ - y₂| ^ 6) := fun {s₁ s₂} hle y₁ y₂ ↦ by
    have htri := lpSqNorm_add_le (by norm_num : 1 ≤ 12)
      ((hN_mem s₂ y₂).sub (hN_mem s₂ y₁)) ((hN_mem s₂ y₁).sub (hN_mem s₁ y₁))
    rw [show (fun ω ↦ N s₂ y₂ ω - N s₁ y₁ ω) =
        (fun ω ↦ N s₂ y₂ ω - N s₂ y₁ ω) + (fun ω ↦ N s₂ y₁ ω - N s₁ y₁ ω) from
      funext fun ω ↦ by simp only [Pi.add_apply]; ring]
    set a := lpSqNorm μ 12 (fun ω ↦ N s₂ y₂ ω - N s₂ y₁ ω)
    set b := lpSqNorm μ 12 (fun ω ↦ N s₂ y₁ ω - N s₁ y₁ ω)
    have hpow2 : (2 * a + 2 * b) ^ 12 ≤ 2 ^ 24 * (a ^ 12 + b ^ 12) := by
      have ha0 : 0 ≤ a := lpSqNorm_nonneg μ 12 _; have hb0 : 0 ≤ b := lpSqNorm_nonneg μ 12 _
      have hmax : (max a b) ^ 12 ≤ a ^ 12 + b ^ 12 := by
        rcases le_total a b with h | h <;> simp [h, pow_nonneg ha0, pow_nonneg hb0]
      exact ((pow_le_pow_left₀ (by positivity) (by linarith [le_max_left a b, le_max_right a b])
        12 : (2 * a + 2 * b) ^ 12 ≤ (4 * max a b) ^ 12).trans_eq (by rw [mul_pow]; norm_num)).trans
        (mul_le_mul_of_nonneg_left hmax (by positivity))
    exact ((pow_le_pow_left₀ (lpSqNorm_nonneg μ 12 _) htri 12).trans hpow2).trans
      ((mul_le_mul_of_nonneg_left (add_le_add
        ((hspatial s₂ y₁ y₂).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hA₀ 12)) (by positivity))
          (by positivity)))
        ((htemporal hle y₁).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hA₀ 12)) (by positivity))
          (by positivity)))) (by positivity)).trans_eq (by ring))
  rw [show |t₁.1 - t₂.1| ^ (3 : ℝ) + |x₁ - x₂| ^ (6 : ℝ) = |t₁.1 - t₂.1| ^ 3 + |x₁ - x₂| ^ 6 by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast],
    show (24 : ℕ) = 2 * 12 by norm_num,
    integral_abs_pow_eq_lpSqNorm_pow (by norm_num : 1 ≤ 12)]
  rcases le_total t₁.1 t₂.1 with h12 | h21
  · rw [show (fun ω ↦ N t₁ x₁ ω - N t₂ x₂ ω) = -(fun ω ↦ N t₂ x₂ ω - N t₁ x₁ ω) from
      funext fun ω ↦ by simp, lpSqNorm_neg]; exact hcombine h12 x₁ x₂
  · simpa only [abs_sub_comm t₂.1 t₁.1, abs_sub_comm x₂ x₁] using hcombine h21 x₂ x₁

private lemma exists_spaceTime_sup_tail_bound_Icc.{u} {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {T : ℝ} (hT : 0 < T) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
      {ℱ : Filtration ℝ mΩ} {τ : ℝ}, 0 < τ → τ ≤ T →
      ∀ {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ τ W J →
      ∀ {u₀ : C(ℝ, ℝ)}, (∀ x, |u₀ x| ≤ 1) →
      ∀ {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))},
      IsWholeLineMildSheSolution μ ℱ τ J α lam u₀ U →
      ∀ {a b η : ℝ}, a < b → 0 < η →
      μ {ω | ∃ (t : Icc (0 : ℝ) τ), ∃ x ∈ Icc a b,
        η ≤ |U ω t x - caloricFlow α u₀ t.1 x|} ≤
        ENNReal.ofReal (C * (1 + (b - a)) * τ ^ 3 / η ^ 24) := by
  obtain ⟨C₂, hC₂, hchain⟩ := exists_dyadic_chaining_tail_2D.{u} (p := 24) (by norm_num)
    (q₁ := 3) (q₂ := 6) (by norm_num) (by norm_num)
  obtain ⟨M₁₂, hM₁₂, hlp⟩ := exists_uniform_lp_bound_of_bdd_init.{u} hα lam hT (p := 12)
    (by norm_num)
  set B₁₂ : ℝ := M₁₂ ^ (1 / (12 : ℝ)); have hB₁₂ : 0 ≤ B₁₂ := Real.rpow_nonneg hM₁₂ _
  set C_inc : ℝ := 2 ^ 24 * (walshBdgConst 12 ^ (1 / (12 : ℝ)) * lam ^ 2 * B₁₂) ^ 12 *
    max ((2 / (Real.pi * α)) ^ 6)
      ((9 / (2 * α * Real.sqrt (2 * Real.pi)) * (4 / Real.sqrt (Real.pi * α))) ^ 6)
  have hC_inc : 0 ≤ C_inc := by
    have := (walshBdgConst_pos 12).le
    have : 0 ≤ max ((2 / (Real.pi * α)) ^ 6)
        ((9 / (2 * α * Real.sqrt (2 * Real.pi)) * (4 / Real.sqrt (Real.pi * α))) ^ 6) :=
      le_max_iff.mpr (Or.inl (by positivity))
    positivity
  set C : ℝ := C₂ * (C_inc + 1) * (T ^ (3 : ℝ) + 1)
  refine ⟨C, mul_pos (mul_pos hC₂ (by linarith)) (by positivity),
    fun {Ω} _ {μ} {ℱ} {τ} hτ hτT {W} {J} hJ {u₀} hu₀ {U} hU {a b η} hab hη ↦ ?_⟩
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hu₀_sub : HasSubexpGrowth u₀ := ⟨1, zero_le_one, 0, le_rfl, fun y ↦ by simpa using hu₀ y⟩
  have hU_mem : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ), MemLp (fun ω ↦ U ω s y) ((2 * 12 : ℕ) : ℝ≥0∞) μ :=
    fun s y ↦ (hlp hτ hτT hJ hu₀ hU s y).1
  have hU_bd : ∀ (s : Icc (0 : ℝ) τ) (y : ℝ), lpSqNorm μ 12 (fun ω ↦ U ω s y) ≤ B₁₂ := fun s y ↦ by
    refine le_of_pow_le_pow_left₀ (n := 12) (by norm_num) hB₁₂ ?_
    rw [← integral_abs_pow_eq_lpSqNorm_pow (by norm_num : 1 ≤ 12), ← Real.rpow_natCast B₁₂,
      ← Real.rpow_mul hM₁₂, show (1 / (12 : ℝ)) * (12 : ℕ) = 1 by norm_num, Real.rpow_one]
    exact (hlp hτ hτT hJ hu₀ hU s y).2
  have hunit : ∀ c : ℝ,
      μ {ω | ∃ (t : Icc (0 : ℝ) τ), ∃ x ∈ Icc c (c + 1),
        η ≤ |U ω t x - caloricFlow α u₀ t.1 x|} ≤ ENNReal.ofReal (C * τ ^ 3 / η ^ 24) := fun c ↦ by
    have hc : c < c + 1 := lt_add_one c
    let calPath : C(Icc (0 : ℝ) τ, C(ℝ, ℝ)) := caloricFlowPath hα hu₀_sub
    let X : Ω → C(Icc (0 : ℝ) τ × Icc c (c + 1), ℝ) := fun ω ↦
      ⟨fun z ↦ U ω z.1 z.2.1 - calPath z.1 z.2.1,
        (continuous_eval.comp (((U ω).continuous.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).sub
        (continuous_eval.comp ((calPath.continuous.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))⟩
    rw [show {ω | ∃ (t : Icc (0 : ℝ) τ), ∃ x ∈ Icc c (c + 1),
          η ≤ |U ω t x - caloricFlow α u₀ t.1 x|} =
        {ω | ∃ (t : Icc (0 : ℝ) τ) (v : Icc c (c + 1)), η ≤ |X ω (t, v)|} from Set.ext fun ω ↦ by
      simp only [mem_ofPred_eq]
      exact ⟨fun ⟨t, x, hx, hle⟩ ↦ ⟨t, ⟨x, hx⟩, hle⟩, fun ⟨t, v, hle⟩ ↦ ⟨t, v.1, v.2, hle⟩⟩]
    refine (hchain hτ hc X (fun ω ↦ by
        change U ω ⟨0, left_mem_Icc.mpr hτ.le⟩ c - calPath ⟨0, left_mem_Icc.mpr hτ.le⟩ c = 0
        rw [hU.init (left_mem_Icc.mpr hτ.le) ω c]; simp [calPath])
      (fun z ↦ (((continuous_eval_const z.2.1).comp (continuous_eval_const z.1)).measurable.comp
        hU.measurable).aestronglyMeasurable.sub aestronglyMeasurable_const)
      (by positivity) hη (fun u₁ u₂ v₁ v₂ ↦ ⟨((hU_mem u₁ v₁.1).sub (memLp_const _)).sub
        ((hU_mem u₂ v₂.1).sub (memLp_const _)),
        mildShe_increment_pow_24_le hα hτ hJ hU hB₁₂ hU_mem hU_bd u₁ u₂ v₁.1 v₂.1⟩)).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (pow_nonneg hη.le 24)))
    have hτ3 : τ ^ (3 : ℝ) + (c + 1 - c) ^ (6 : ℝ) ≤ T ^ (3 : ℝ) + 1 := by
      rw [add_sub_cancel_left, Real.one_rpow]
      linarith [Real.rpow_le_rpow hτ.le hτT (by norm_num : (0 : ℝ) ≤ 3)]
    calc C₂ * (C_inc * τ ^ 3) * (τ ^ (3 : ℝ) + (c + 1 - c) ^ (6 : ℝ))
      _ ≤ C₂ * (C_inc * τ ^ 3) * (T ^ (3 : ℝ) + 1) := mul_le_mul_of_nonneg_left hτ3 (by positivity)
      _ ≤ C₂ * ((C_inc + 1) * τ ^ 3) * (T ^ (3 : ℝ) + 1) := by gcongr; linarith
      _ = C * τ ^ 3 := by dsimp only [C]; ring
  set m : ℕ := ⌊b - a⌋₊ + 1
  have hcover : {ω | ∃ (t : Icc (0 : ℝ) τ), ∃ x ∈ Icc a b,
      η ≤ |U ω t x - caloricFlow α u₀ t.1 x|} ⊆
      ⋃ k : Fin m, {ω | ∃ (t : Icc (0 : ℝ) τ), ∃ x ∈ Icc (a + k.1) (a + k.1 + 1),
        η ≤ |U ω t x - caloricFlow α u₀ t.1 x|} := fun ω ⟨t, x, hx, hle⟩ ↦
    mem_iUnion.mpr ⟨⟨⌊x - a⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (sub_le_sub_right hx.2 a))⟩,
      t, x, ⟨by linarith [Nat.floor_le (sub_nonneg.mpr hx.1)],
        by linarith [Nat.lt_floor_add_one (x - a)]⟩, hle⟩
  calc μ {ω | ∃ (t : Icc (0 : ℝ) τ), ∃ x ∈ Icc a b, η ≤ |U ω t x - caloricFlow α u₀ t.1 x|}
    _ ≤ ∑ k : Fin m, μ {ω | ∃ (t : Icc (0 : ℝ) τ), ∃ x ∈ Icc (a + k.1) (a + k.1 + 1),
          η ≤ |U ω t x - caloricFlow α u₀ t.1 x|} :=
        (measure_mono hcover).trans (measure_iUnion_fintype_le μ _)
    _ ≤ ∑ _k : Fin m, ENNReal.ofReal (C * τ ^ 3 / η ^ 24) :=
        Finset.sum_le_sum fun k _ ↦ hunit (a + k.1)
    _ = ENNReal.ofReal ((m : ℝ) * (C * τ ^ 3 / η ^ 24)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (C * (1 + (b - a)) * τ ^ 3 / η ^ 24) :=
        ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ 1 + (b - a) by
          dsimp only [m]; push_cast; linarith [Nat.floor_le (sub_nonneg.mpr hab.le)])
          (by positivity)).trans_eq (by ring))

/-- **Quantitative 1D spatial `L^{24}` supremum tail bound for the whole-line mild SHE**: for
`α > 0`, `lam ∈ ℝ`, `T > 0`, there exists `C > 0` (depending only on `α, lam, T`) such that for any
mild SHE solution `U` on `[0, τ]` (`0 < τ ≤ T`) with `|u₀| ≤ 1`, `x₀ : ℝ`, `L, η > 0`,
$\mu\{\sup_{x \in [x_0 - L, x_0 + L]} |U(\tau, x) - (P_\tau^\alpha u_0)(x)| \ge \eta\} \le
C(1+L)\tau^3/\eta^{24}$. -/
theorem exists_spatial_sup_tail_bound_mildShe.{u} {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {T : ℝ} (hT : 0 < T) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
      {ℱ : Filtration ℝ mΩ} {τ : ℝ} (hτ : 0 < τ), τ ≤ T →
      ∀ {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ τ W J →
      ∀ {u₀ : C(ℝ, ℝ)}, (∀ x, |u₀ x| ≤ 1) →
      ∀ {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))},
      IsWholeLineMildSheSolution μ ℱ τ J α lam u₀ U →
      ∀ (x₀ : ℝ) {L η : ℝ}, 0 < L → 0 < η →
      μ {ω | ∃ x ∈ Icc (x₀ - L) (x₀ + L),
        η ≤ |U ω ⟨τ, right_mem_Icc.mpr hτ.le⟩ x - caloricFlow α u₀ τ x|} ≤
        ENNReal.ofReal (C * (1 + L) * τ ^ 3 / η ^ 24) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_spaceTime_sup_tail_bound_Icc.{u} hα lam hT
  refine ⟨2 * C₀, by positivity, fun {Ω} _ {μ} {ℱ} {τ} hτ hτT {W} {J} hJ {u₀} hu₀ {U} hU
      x₀ {L η} hL hη ↦ (measure_mono ?_).trans ((hbound hτ hτT hJ hu₀ hU
        (by linarith : x₀ - L < x₀ + L) hη).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (pow_nonneg hη.le 24))))⟩
  · exact fun _ ⟨x, hx, hle⟩ ↦ ⟨⟨τ, right_mem_Icc.mpr hτ.le⟩, x, hx, hle⟩
  · linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith : 1 + (x₀ + L - (x₀ - L)) ≤ 2 * (1 + L)) hC₀.le) (pow_nonneg hτ.le 3)]

/-- **Quantitative 2D space-time `L^{24}` supremum tail bound for the whole-line mild SHE**: for
any `α > 0`, `lam ∈ ℝ`, `T > 0`, there exists `C > 0` (depending only on `α, lam, T`) such that for
any mild SHE solution `U` on `[0, τ]` (`0 < τ ≤ T`) with `|u₀| ≤ 1`, `B > 0`, `η > 0`,
$\mu\{\sup_{[0,\tau]\times[-B,B]} |U - P^\alpha u_0| \ge \eta\} \le C(1+B)\tau^3/\eta^{24}$. -/
theorem exists_spaceTime_sup_tail_bound_mildShe.{u} {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {T : ℝ} (hT : 0 < T) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
      {ℱ : Filtration ℝ mΩ} {τ : ℝ}, 0 < τ → τ ≤ T →
      ∀ {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ τ W J →
      ∀ {u₀ : C(ℝ, ℝ)}, (∀ x, |u₀ x| ≤ 1) →
      ∀ {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))},
      IsWholeLineMildSheSolution μ ℱ τ J α lam u₀ U →
      ∀ {B η : ℝ}, 0 < B → 0 < η →
      μ {ω | ∃ (t : Icc (0 : ℝ) τ), ∃ x ∈ Icc (-B) B,
        η ≤ |U ω t x - caloricFlow α u₀ t.1 x|} ≤
        ENNReal.ofReal (C * (1 + B) * τ ^ 3 / η ^ 24) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_spaceTime_sup_tail_bound_Icc.{u} hα lam hT
  refine ⟨2 * C₀, by positivity, fun {Ω} _ {μ} {ℱ} {τ} hτ hτT {W} {J} hJ {u₀} hu₀ {U} hU
      {B η} hB hη ↦ (hbound hτ hτT hJ hu₀ hU (by linarith : -B < B) hη).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (pow_nonneg hη.le 24)))⟩
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith : 1 + (B - -B) ≤ 2 * (1 + B)) hC₀.le) (pow_nonneg hτ.le 3)]

end MildSheSupremumTails

end ProbabilityTheory.SheCore
