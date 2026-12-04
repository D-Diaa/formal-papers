module

public import PaperLib.NumberTheory.Pretentious.Basic
public import PaperLib.NumberTheory.Pretentious.HalaszTheorem

import PaperLib.NumberTheory.Pretentious.Halasz
import PaperLib.NumberTheory.Pretentious.ShiftedAveraging
import PaperLib.NumberTheory.Pretentious.ShiftedMeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Shifted Bounds for Multiplicative Lipschitz Decay

Internal reusable bounds supporting `PaperLib.NumberTheory.Pretentious.MultiplicativeLipschitz`:
cutoff estimates, $\delta_1$ error bounds, pretentious-distance stability between $x^{1/2}$ and $x$,
large-distance Halász–Montgomery–Tenenbaum bounds, and dyadic-shell integral telescoping.

## Main declarations

* `Pretentious.norm_le_two_bound_of_cutoff`
* `Pretentious.delta1_props`
* `Pretentious.distanceSq_sub_le_five`
* `Pretentious.hmt_large_distance_bound`
* `Pretentious.dyadic_shell_decay_le`
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology ComplexConjugate

namespace Pretentious

section ShiftedBoundHelpers

private noncomputable def lipAlpha : ℝ := 1 - 2 / Real.pi

private lemma lipAlpha_gt_third : (1 / 3 : ℝ) < lipAlpha := by
  dsimp only [lipAlpha]
  have h : 2 / Real.pi < 2 / 3 := by gcongr; exact Real.pi_gt_three
  linarith

private lemma lipAlpha_pos : 0 < lipAlpha := by linarith [lipAlpha_gt_third]

private lemma two_mul_lipAlpha_lt_one : 2 * lipAlpha < 1 := by
  dsimp only [lipAlpha]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have h : 1 / 2 < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  linarith

private lemma lipAlpha_lt_half : lipAlpha < 1 / 2 := by linarith [two_mul_lipAlpha_lt_one]

private lemma log_gt_one_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (h1.trans_le hx)

private lemma log_log_add_two_gt_one {L : ℝ} (hL : 1 < L) : 1 < Real.log (L + 2) := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith)

private lemma log_pow_lipAlpha_le {L : ℝ} (hL : 1 < L) : L ^ lipAlpha ≤ L := by
  conv_rhs => rw [← Real.rpow_one L]
  exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [lipAlpha_lt_half])

private lemma one_add_mul_exp_neg_le {M₀ M : ℝ} (hM₀ : 0 ≤ M₀) (hMM : M₀ ≤ M) :
    (1 + M) * Real.exp (-M) ≤ (1 + M₀) * Real.exp (-M₀) := by
  have hexp : 1 + (M - M₀) ≤ Real.exp (M - M₀) := by
    linarith [Real.add_one_le_exp (M - M₀)]
  have h1 : 1 + M ≤ (1 + M₀) * Real.exp (M - M₀) := by
    calc 1 + M = (1 + M₀) + (M - M₀) := by ring
      _ ≤ (1 + M₀) * (1 + (M - M₀)) := by nlinarith
      _ ≤ (1 + M₀) * Real.exp (M - M₀) := by gcongr
  calc (1 + M) * Real.exp (-M) ≤ (1 + M₀) * Real.exp (M - M₀) * Real.exp (-M) := by gcongr
    _ = (1 + M₀) * Real.exp (-M₀) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma telescope_setIntegral_Ioc {g : ℝ → ℝ} {a : ℕ → ℝ} {J : ℕ}
    (hg : IntegrableOn g (Set.Ioc (a J) (a 0)) volume)
    (ha_antitone : ∀ j < J, a (j + 1) ≤ a j) (ha_le0 : ∀ j ≤ J, a j ≤ a 0) :
    ∑ j ∈ Finset.range J, ∫ u in Set.Ioc (a (j + 1)) (a j), g u =
      ∫ u in Set.Ioc (a J) (a 0), g u := by
  induction J with
  | zero => simp
  | succ k ih =>
    have hak_ant : ∀ j < k, a (j + 1) ≤ a j := fun j hj ↦ ha_antitone j (Nat.lt_succ_of_lt hj)
    have hak_le0 : ∀ j ≤ k, a j ≤ a 0 := fun j hj ↦ ha_le0 j (Nat.le_succ_of_le hj)
    have hsplit := MeasureTheory.setIntegral_union
      (Set.Ioc_disjoint_Ioc_of_le (le_refl (a k))) measurableSet_Ioc
      (hg.mono_set (Set.Ioc_subset_Ioc_right (ha_le0 k (Nat.le_succ k))))
      (hg.mono_set (Set.Ioc_subset_Ioc_left (ha_antitone k (Nat.lt_succ_self k))))
    rw [Set.Ioc_union_Ioc_eq_Ioc (ha_antitone k (Nat.lt_succ_self k))
      (ha_le0 k (Nat.le_succ k))] at hsplit
    rw [Finset.sum_range_succ, ih (hg.mono_set (Set.Ioc_subset_Ioc_left
      (ha_antitone k (Nat.lt_succ_self k)))) hak_ant hak_le0, add_comm, ← hsplit]

private lemma sum_rpow_sqrt_two_le {K : ℕ} :
    ∑ k ∈ Finset.range K, (Real.sqrt 2) ^ k ≤ 3 * Real.sqrt ((2 : ℝ) ^ K) := by
  have hs2_gt1 : 1 < Real.sqrt 2 :=
    (Real.sqrt_one.symm).trans_lt (Real.sqrt_lt_sqrt zero_le_one one_lt_two)
  have hs2_ge43 : 4 / 3 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hgeom : ∑ k ∈ Finset.range K, (Real.sqrt 2) ^ k =
      ((Real.sqrt 2) ^ K - 1) / (Real.sqrt 2 - 1) := geom_sum_eq hs2_gt1.ne' K
  have hpow_eq : (Real.sqrt 2) ^ K = Real.sqrt ((2 : ℝ) ^ K) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hsub_nn : 0 ≤ Real.sqrt ((2 : ℝ) ^ K) - 1 :=
    sub_nonneg.mpr (Real.one_le_sqrt.mpr (one_le_pow₀ one_le_two))
  rw [hgeom, hpow_eq]
  calc (Real.sqrt ((2 : ℝ) ^ K) - 1) / (Real.sqrt 2 - 1)
      ≤ Real.sqrt ((2 : ℝ) ^ K) / (1 / 3 : ℝ) :=
        div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
    _ = 3 * Real.sqrt ((2 : ℝ) ^ K) := by ring

end ShiftedBoundHelpers

/-- Distance difference bound between `x ^ (1 / 2)` and `x` via Mertens' estimate. -/
theorem distanceSq_sub_le_five {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {x y t : ℝ}
    (hx : 3 ≤ x) (hL : 500 < Real.log x) (hy : x ^ (1 / 2 : ℝ) ≤ y) (hyx : y ≤ x) :
    distanceSq f (archTwist t) x - distanceSq f (archTwist t) y ≤ 5 := by
  have hx_pos : 0 < x := by linarith
  have hy_ge1 : 1 ≤ y := (Real.one_le_rpow (by linarith) (by norm_num)).trans hy
  have hy_pos : 0 < y := by linarith
  rw [distanceSq_def, distanceSq_def,
    ← distanceSqOn_split f (archTwist t) (by linarith : 0 ≤ y) hyx,
    add_sub_cancel_left, distanceSqOn_def]
  have hlog_y : Real.log x / 2 ≤ Real.log y := by
    calc Real.log x / 2 = Real.log (x ^ (1 / 2 : ℝ)) := by rw [Real.log_rpow hx_pos]; ring
      _ ≤ Real.log y := Real.log_le_log (by positivity) hy
  have hterm : ∀ p ∈ primesInRange y x,
      (1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) ≤
        (4 / Real.log x) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp ↦ by
    rcases mem_primesInRange.mp hp with ⟨hpr, hyp, _⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hre : 1 - (f p * starRingEnd ℂ (archTwist t p)).re ≤ 2 := by
      have h1 : -(f p * starRingEnd ℂ (archTwist t p)).re ≤
          ‖f p * starRingEnd ℂ (archTwist t p)‖ :=
        neg_le_abs _ |>.trans (Complex.abs_re_le_norm _)
      have h2 : ‖f p * starRingEnd ℂ (archTwist t p)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul (hf p) (norm_archTwist_le_one t p)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      linarith
    have hlogp : Real.log x / 2 ≤ Real.log (p : ℝ) :=
      hlog_y.trans (Real.log_le_log hy_pos hyp.le)
    have h2_le : (2 : ℝ) ≤ 4 / Real.log x * Real.log (p : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
    calc (1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ)
        ≤ 2 / (p : ℝ) := div_le_div_of_nonneg_right hre hp_pos.le
      _ ≤ (4 / Real.log x * Real.log (p : ℝ)) / (p : ℝ) :=
          div_le_div_of_nonneg_right h2_le hp_pos.le
      _ = (4 / Real.log x) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
  have hsub : primesInRange y x ⊆ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime := fun p hp ↦ by
    rcases mem_primesInRange.mp hp with ⟨hpr, hyp, hpx⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
    · by_contra! hle
      exact absurd ((Nat.cast_le.mpr hle).trans (Nat.floor_le hy_pos.le)) (not_le_of_gt hyp)
    · exact (Nat.le_floor_iff hx_pos.le).mpr hpx
  have hmert := sum_primes_Ioc_log_div_le hyx (by linarith : 1 ≤ x)
  rw [max_eq_right hy_ge1] at hmert
  have hlog_div : Real.log (x / y) ≤ Real.log x :=
    Real.log_le_log (div_pos hx_pos hy_pos) (div_le_self hx_pos.le hy_ge1)
  calc ∑ p ∈ primesInRange y x, (1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ)
      ≤ ∑ p ∈ primesInRange y x, (4 / Real.log x) * (Real.log (p : ℝ) / (p : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (4 / Real.log x) * ∑ p ∈ primesInRange y x, Real.log (p : ℝ) / (p : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (4 / Real.log x) *
          ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by gcongr
    _ ≤ (4 / Real.log x) * (Real.log x + 14) := by gcongr; linarith
    _ = 4 + 56 / Real.log x := by field_simp; ring
    _ ≤ 5 := by
        have : 56 / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith

/-- Trivial cutoff bound when `log x ≤ 500`, `1/2 < lam`, or `log x ≤ log_z0`. -/
theorem norm_le_two_bound_of_cutoff {x lam c_cos M : ℝ} (hM : M ≤ 2) (hx : 3 ≤ x)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hc_cos : 0 < c_cos)
    (hcut : Real.log x ≤ 500 ∨ 1 / 2 < lam ∨
      Real.log x ≤ max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2)) :
    M ≤ max 1000 (32 * c_cos) *
      (lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
        (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ (1 - 2 / Real.pi)) := by
  change M ≤ max 1000 (32 * c_cos) *
    (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
      (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ lipAlpha)
  set L : ℝ := Real.log x
  have hL_gt1 : 1 < L := log_gt_one_of_three_le hx
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hlogL2_gt1 : 1 < Real.log (L + 2) := log_log_add_two_gt_one hL_gt1
  have hL_pow_le : L ^ lipAlpha ≤ L := log_pow_lipAlpha_le hL_gt1
  have hlog_elam : 1 ≤ Real.log (Real.exp 1 / lam) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hlam0.ne', Real.log_exp]
    linarith [Real.log_nonpos hlam0.le hlam1]
  have hlam_nn : 0 ≤ lam ^ lipAlpha * Real.log (Real.exp 1 / lam) :=
    mul_nonneg (Real.rpow_nonneg hlam0.le _) (by linarith)
  have hlog_nn : 0 ≤ (Real.log (L + 2)) ^ 2 / L ^ lipAlpha :=
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg hL_pos.le _)
  have h500_case : L ≤ 500 → M ≤ max 1000 (32 * c_cos) *
      (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
        (Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := fun hL500 ↦ by
    have hterm_ge : 1 / 500 ≤ (Real.log (L + 2)) ^ 2 / L ^ lipAlpha := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
      have h1 : (1 : ℝ) ≤ (Real.log (L + 2)) ^ 2 := by nlinarith
      have h2 : L ^ lipAlpha / 500 ≤ 1 := (div_le_one (by norm_num)).mpr (hL_pow_le.trans hL500)
      linarith
    calc M ≤ 2 := hM
      _ ≤ 1000 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
            (Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by nlinarith
      _ ≤ max 1000 (32 * c_cos) * _ := by gcongr; exact le_max_left _ _
  rcases hcut with hL500 | hlam_half | hlogz0_ge_L
  · exact h500_case hL500
  · have hlam_pow_ge : 1 / 2 ≤ lam ^ lipAlpha := by
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ lipAlpha :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
              (by linarith [lipAlpha_lt_half])
        _ ≤ lam ^ lipAlpha := Real.rpow_le_rpow (by norm_num) hlam_half.le lipAlpha_pos.le
    calc M ≤ 2 := hM
      _ ≤ 1000 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
            (Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by nlinarith
      _ ≤ max 1000 (32 * c_cos) * _ := by gcongr; exact le_max_left _ _
  · rcases le_max_iff.mp hlogz0_ge_L with hL2 | hL_right
    · exact h500_case (hL2.trans (by norm_num))
    · have h1 : 1 ≤ 16 * c_cos * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
        calc (1 : ℝ) = L / L := (div_self hL_pos.ne').symm
          _ ≤ (16 * c_cos * (Real.log (L + 2)) ^ 2) / L ^ lipAlpha :=
              div_le_div₀ (by positivity) hL_right (Real.rpow_pos_of_pos hL_pos _) hL_pow_le
          _ = 16 * c_cos * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by ring
      calc M ≤ 2 := hM
        _ ≤ 32 * c_cos * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
              (Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by nlinarith
        _ ≤ max 1000 (32 * c_cos) * _ := by gcongr; exact le_max_right _ _

/-- Key properties of `δ₁ = max lam (log_z0 / log x)` when `log_z0 < log x`. -/
theorem delta1_props {x lam c_cos : ℝ} (hL500 : 500 < Real.log x) (hlam0 : 0 < lam)
    (hlam_half : lam ≤ 1 / 2)
    (hlogz0_lt : max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2) < Real.log x) :
    let L := Real.log x
    let K_z0 := max 2 (16 * c_cos)
    let log_z0 := max 2 (16 * c_cos * (Real.log (L + 2)) ^ 2)
    let δ₁ := max lam (log_z0 / L)
    0 < δ₁ ∧ δ₁ < 1 ∧ 1 ≤ Real.log (Real.exp 1 / δ₁) ∧
      Real.log (Real.exp 1 / δ₁) ≤ 2 * Real.log (L + 2) ∧
      δ₁ ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / δ₁) ≤
        lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
          2 * K_z0 ^ (1 - 2 / Real.pi) *
            ((Real.log (L + 2)) ^ 2 / L ^ (1 - 2 / Real.pi)) := by
  intro L K_z0 log_z0 δ₁
  change 0 < δ₁ ∧ δ₁ < 1 ∧ 1 ≤ Real.log (Real.exp 1 / δ₁) ∧
    Real.log (Real.exp 1 / δ₁) ≤ 2 * Real.log (L + 2) ∧
    δ₁ ^ lipAlpha * Real.log (Real.exp 1 / δ₁) ≤
      lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
        2 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)
  have hL_pos : 0 < L := by linarith
  have hL_gt1 : 1 < L := by linarith
  have hlogL2_gt1 : 1 < Real.log (L + 2) := log_log_add_two_gt_one hL_gt1
  have hlogz0_ge2 : 2 ≤ log_z0 := le_max_left _ _
  have hlogz0_pos : 0 < log_z0 := by linarith
  have hδ1_pos : 0 < δ₁ := lt_max_of_lt_left hlam0
  have hδ1_lt1 : δ₁ < 1 := max_lt (by linarith) ((div_lt_one hL_pos).mpr hlogz0_lt)
  have hlog_ed_ge1 : 1 ≤ Real.log (Real.exp 1 / δ₁) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hδ1_pos.ne', Real.log_exp]
    linarith [Real.log_nonpos hδ1_pos.le hδ1_lt1.le]
  have hlog_ed_le : Real.log (Real.exp 1 / δ₁) ≤ 2 * Real.log (L + 2) := by
    have h1 : Real.exp 1 / δ₁ ≤ Real.exp 1 * L / 2 := by
      have h2L : 2 / L ≤ δ₁ :=
        (div_le_div_of_nonneg_right hlogz0_ge2 hL_pos.le).trans (le_max_right _ _)
      rw [div_le_div_iff₀ hδ1_pos two_pos]
      calc Real.exp 1 * 2 = (2 / L) * (Real.exp 1 * L) := by field_simp
        _ ≤ δ₁ * (Real.exp 1 * L) := mul_le_mul_of_nonneg_right h2L (by positivity)
        _ = Real.exp 1 * L * δ₁ := mul_comm _ _
    have heL2 : Real.exp 1 * L / 2 ≤ (L + 2) ^ 2 := by
      have : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith
    calc Real.log (Real.exp 1 / δ₁) ≤ Real.log ((L + 2) ^ 2) :=
          Real.log_le_log (div_pos (Real.exp_pos 1) hδ1_pos) (h1.trans heL2)
      _ = 2 * Real.log (L + 2) := by rw [Real.log_pow]; norm_num
  have hpow2_le : ((Real.log (L + 2)) ^ 2) ^ lipAlpha ≤ Real.log (L + 2) := by
    rw [← Real.rpow_natCast (Real.log (L + 2)) 2, ← Real.rpow_mul (by linarith)]
    conv_rhs => rw [← Real.rpow_one (Real.log (L + 2))]
    exact Real.rpow_le_rpow_of_exponent_le hlogL2_gt1.le
      (by push_cast; linarith [two_mul_lipAlpha_lt_one])
  have hlogz0_le : log_z0 ≤ K_z0 * (Real.log (L + 2)) ^ 2 := max_le
    (calc (2 : ℝ) ≤ K_z0 * 1 := by linarith [le_max_left (2 : ℝ) (16 * c_cos)]
      _ ≤ K_z0 * (Real.log (L + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hlogL2_gt1.le)
          (by linarith [le_max_left (2 : ℝ) (16 * c_cos)]))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hlogz0_L_le : (log_z0 / L) ^ lipAlpha ≤
      K_z0 ^ lipAlpha * (Real.log (L + 2) / L ^ lipAlpha) := by
    have hK_nn : 0 ≤ K_z0 := by linarith [le_max_left (2 : ℝ) (16 * c_cos)]
    rw [Real.div_rpow hlogz0_pos.le hL_pos.le]
    calc log_z0 ^ lipAlpha / L ^ lipAlpha
        ≤ (K_z0 * (Real.log (L + 2)) ^ 2) ^ lipAlpha / L ^ lipAlpha :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow hlogz0_pos.le hlogz0_le lipAlpha_pos.le)
            (Real.rpow_nonneg hL_pos.le _)
      _ = K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2) ^ lipAlpha / L ^ lipAlpha := by
          rw [Real.mul_rpow hK_nn (sq_nonneg _)]
      _ ≤ K_z0 ^ lipAlpha * Real.log (L + 2) / L ^ lipAlpha :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow2_le (Real.rpow_nonneg hK_nn _))
            (Real.rpow_nonneg hL_pos.le _)
      _ = K_z0 ^ lipAlpha * (Real.log (L + 2) / L ^ lipAlpha) := by ring
  have hlam_nn : 0 ≤ lam ^ lipAlpha * Real.log (Real.exp 1 / lam) := by
    have : 1 ≤ Real.log (Real.exp 1 / lam) := by
      rw [Real.log_div (Real.exp_pos 1).ne' hlam0.ne', Real.log_exp]
      linarith [Real.log_nonpos hlam0.le (by linarith : lam ≤ 1)]
    exact mul_nonneg (Real.rpow_nonneg hlam0.le _) (by linarith)
  have hKz_nn : 0 ≤ 2 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
    have hK_nn : 0 ≤ K_z0 := by linarith [le_max_left (2 : ℝ) (16 * c_cos)]
    exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hK_nn _))
      (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hL_pos.le _))
  refine ⟨hδ1_pos, hδ1_lt1, hlog_ed_ge1, hlog_ed_le, ?_⟩
  rcases le_max_iff.mp (le_rfl : δ₁ ≤ max lam (log_z0 / L)) with hd | hd
  · rw [le_antisymm hd (le_max_left _ _)]; exact le_add_of_nonneg_right hKz_nn
  · rw [le_antisymm hd (le_max_right _ _)]
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 / (log_z0 / L)) := by
      rw [← le_antisymm hd (le_max_right _ _)]; linarith
    have h1 : (log_z0 / L) ^ lipAlpha * Real.log (Real.exp 1 / (log_z0 / L)) ≤
        2 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
      calc (log_z0 / L) ^ lipAlpha * Real.log (Real.exp 1 / (log_z0 / L))
          ≤ (K_z0 ^ lipAlpha * (Real.log (L + 2) / L ^ lipAlpha)) *
              (2 * Real.log (L + 2)) :=
            mul_le_mul hlogz0_L_le (by rwa [← le_antisymm hd (le_max_right _ _)]) hlog_nn
              (mul_nonneg (Real.rpow_nonneg (by linarith [le_max_left (2 : ℝ) (16 * c_cos)]) _)
                (div_nonneg (by linarith) (Real.rpow_nonneg hL_pos.le _)))
        _ = 2 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by ring
    exact le_add_of_nonneg_of_le hlam_nn h1

/-- Combined Halász–Montgomery–Tenenbaum bound at `x` and `y` when
`M_x ≥ (1 - 2 / π) log(1 / δ₁) - B`. -/
theorem hmt_large_distance_bound {C_hmt : ℝ} (hC_hmt : 0 < C_hmt)
    (hHMT : ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      ∀ {x T t₀ : ℝ}, 3 ≤ x → 1 ≤ T → t₀ ∈ Set.Icc (-T) T →
      IsMinOn (fun t : ℝ ↦ distanceSq f (archTwist t) x) (Set.Icc (-T) T) t₀ →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x ≤
        C_hmt * ((1 + distanceSq f (archTwist t₀) x) * Real.exp (-distanceSq f (archTwist t₀) x) +
          1 / T + Real.log (Real.log x) / Real.log x))
    {f : ArithmeticFunction ℂ} (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1)
    {x y lam T t₁ δ₁ c_cos B : ℝ} (hx : 3 ≤ x) (hL500 : 500 < Real.log x)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hlam_half : lam ≤ 1 / 2)
    (hyx_lo : x ^ (1 - lam) ≤ y) (hyx : y ≤ x) (hT : (Real.log x) ^ 2 ≤ T)
    (ht1_mem : t₁ ∈ Set.Icc (-T) T)
    (hmin : IsMinOn (fun t : ℝ ↦ distanceSq f (archTwist t) x) (Set.Icc (-T) T) t₁)
    (hδ1_pos : 0 < δ₁) (hδ1_lt1 : δ₁ < 1)
    (hδ1_err : δ₁ ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / δ₁) ≤
      lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
        2 * (max 2 (16 * c_cos)) ^ (1 - 2 / Real.pi) * ((Real.log (Real.log x + 2)) ^ 2 /
          (Real.log x) ^ (1 - 2 / Real.pi)))
    (hB : 0 ≤ B)
    (hMx_lb : (1 - 2 / Real.pi) * Real.log (1 / δ₁) - B ≤ distanceSq f (archTwist t₁) x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x + ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y ≤
      C_hmt * (Real.exp (B + 5) * 4 * (max 2 (16 * c_cos)) ^ (1 - 2 / Real.pi) + 5) *
        (lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
          (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ (1 - 2 / Real.pi)) := by
  change ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x + ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y ≤
    C_hmt * (Real.exp (B + 5) * 4 * (max 2 (16 * c_cos)) ^ lipAlpha + 5) *
      (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
        (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ lipAlpha)
  set L : ℝ := Real.log x
  set K_z0 : ℝ := max 2 (16 * c_cos)
  have hx_pos : 0 < x := by linarith
  have hL_gt1 : 1 < L := by linarith
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hlogL2_gt1 : 1 < Real.log (L + 2) := log_log_add_two_gt_one hL_gt1
  have hlogL2_le_sq : Real.log (L + 2) ≤ (Real.log (L + 2)) ^ 2 :=
    le_self_pow₀ hlogL2_gt1.le (by norm_num)
  have hlogL2_sq_ge1 : 1 ≤ (Real.log (L + 2)) ^ 2 := one_le_pow₀ hlogL2_gt1.le
  have hL_pow_le : L ^ lipAlpha ≤ L := log_pow_lipAlpha_le hL_gt1
  have hK_z0_pow_ge1 : 1 ≤ K_z0 ^ lipAlpha :=
    Real.one_le_rpow (by linarith [le_max_left (2 : ℝ) (16 * c_cos)]) lipAlpha_pos.le
  have hy_half : x ^ (1 / 2 : ℝ) ≤ y :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 1 / 2 ≤ 1 - lam)).trans hyx_lo
  have hy_ge1 : 1 ≤ y :=
    (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ x) (sub_nonneg.mpr hlam1)).trans hyx_lo
  have hy_pos : 0 < y := by linarith
  have hy3 : 3 ≤ y := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h32 : (3 : ℝ) ≤ Real.exp 250 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        exact (by norm_num : (3 : ℝ) ≤ 2 * 2).trans (mul_le_mul hexp1 hexp1 zero_le_two
          (by positivity))
      exact h3.trans (Real.exp_le_exp.mpr (by norm_num))
    have h250 : Real.exp 250 ≤ x ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hx_pos]; exact Real.exp_le_exp.mpr (by linarith)
    exact h32.trans (h250.trans hy_half)
  set M₀ : ℝ := lipAlpha * Real.log (1 / δ₁)
  have hM₀_nn : 0 ≤ M₀ :=
    mul_nonneg lipAlpha_pos.le (Real.log_nonneg ((one_le_div hδ1_pos).mpr hδ1_lt1.le))
  have hM_exp : (1 + M₀) * Real.exp (-M₀) ≤ δ₁ ^ lipAlpha * Real.log (Real.exp 1 / δ₁) := by
    have hexp : Real.exp (-M₀) = δ₁ ^ lipAlpha := by
      rw [Real.rpow_def_of_pos hδ1_pos]
      congr 1; dsimp only [M₀]; rw [one_div, Real.log_inv]; ring
    have h1M : 1 + M₀ ≤ Real.log (Real.exp 1 / δ₁) := by
      rw [Real.log_div (Real.exp_pos 1).ne' hδ1_pos.ne', Real.log_exp]
      dsimp only [M₀]; rw [one_div, Real.log_inv]
      have : lipAlpha * (-Real.log δ₁) ≤ -Real.log δ₁ :=
        mul_le_of_le_one_left (neg_nonneg.mpr (Real.log_nonpos hδ1_pos.le hδ1_lt1.le))
          (by linarith [lipAlpha_lt_half])
      linarith only [this]
    rw [hexp, mul_comm]; exact mul_le_mul_of_nonneg_left h1M (Real.rpow_nonneg hδ1_pos.le _)
  have hshift_exp : ∀ {M K : ℝ}, 0 ≤ M → 0 ≤ K → M₀ - K ≤ M →
      (1 + M) * Real.exp (-M) ≤ Real.exp K * ((1 + M₀) * Real.exp (-M₀)) := fun {M K} hM hK hMK ↦ by
    by_cases hM₀K : M₀ ≤ K
    · have h1 : (1 + M) * Real.exp (-M) ≤ 1 := by
        simpa using one_add_mul_exp_neg_le le_rfl hM
      have h2 : 1 ≤ Real.exp K * ((1 + M₀) * Real.exp (-M₀)) := by
        have h5 : Real.exp M₀ ≤ Real.exp K := Real.exp_le_exp.mpr hM₀K
        have h1M₀ : 1 ≤ 1 + M₀ := by linarith only [hM₀_nn]
        calc (1 : ℝ) = Real.exp M₀ * Real.exp (-M₀) := by rw [← Real.exp_add]; simp
          _ ≤ (Real.exp K * (1 + M₀)) * Real.exp (-M₀) := by
              gcongr
              exact h5.trans (le_mul_of_one_le_right (Real.exp_pos K).le h1M₀)
          _ = Real.exp K * ((1 + M₀) * Real.exp (-M₀)) := by ring
      exact h1.trans h2
    · push Not at hM₀K
      have h1 := one_add_mul_exp_neg_le (by linarith only [hM₀K] : 0 ≤ M₀ - K) hMK
      have h2 : (1 + (M₀ - K)) * Real.exp (-(M₀ - K)) ≤
          Real.exp K * ((1 + M₀) * Real.exp (-M₀)) := by
        have hpe : 0 ≤ Real.exp K * Real.exp (-M₀) := by positivity
        rw [show -(M₀ - K) = K + (-M₀) by ring, Real.exp_add]
        calc (1 + (M₀ - K)) * (Real.exp K * Real.exp (-M₀))
            ≤ (1 + M₀) * (Real.exp K * Real.exp (-M₀)) :=
              mul_le_mul_of_nonneg_right (by linarith only [hK]) hpe
          _ = Real.exp K * ((1 + M₀) * Real.exp (-M₀)) := by ring
      exact h1.trans h2
  have hT_ge1 : 1 ≤ T := (one_le_pow₀ hL_gt1.le).trans hT
  obtain ⟨t₂, ht2_mem, hmin_y⟩ :=
    exists_isMinOn_distanceSq_archTwist f y (by linarith only [hT_ge1])
  have hMx_nn : 0 ≤ distanceSq f (archTwist t₁) x := by
    rw [distanceSq_def]
    exact distanceSqOn_nonneg (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t₁ p)
  have hMy_nn : 0 ≤ distanceSq f (archTwist t₂) y := by
    rw [distanceSq_def]
    exact distanceSqOn_nonneg (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t₂ p)
  have hMy_lb : M₀ - (B + 5) ≤ distanceSq f (archTwist t₂) y := by
    have h5 := distanceSq_sub_le_five hf hx hL500 hy_half hyx (t := t₂)
    have h1 : distanceSq f (archTwist t₁) x ≤ distanceSq f (archTwist t₂) x := hmin ht2_mem
    have hMx_lb' : M₀ - B ≤ distanceSq f (archTwist t₁) x := hMx_lb
    linarith only [h1, h5, hMx_lb']
  have hMx_bd : (1 + distanceSq f (archTwist t₁) x) * Real.exp (-distanceSq f (archTwist t₁) x) ≤
      Real.exp (B + 5) * (δ₁ ^ lipAlpha * Real.log (Real.exp 1 / δ₁)) := by
    have h1 := (hshift_exp hMx_nn hB hMx_lb).trans
      (mul_le_mul_of_nonneg_left hM_exp (Real.exp_pos _).le)
    have heB : Real.exp B ≤ Real.exp (B + 5) := Real.exp_le_exp.mpr (by linarith only)
    exact h1.trans (mul_le_mul_of_nonneg_right heB
      (mul_nonneg (Real.rpow_nonneg hδ1_pos.le _)
        (by rw [Real.log_div (Real.exp_pos 1).ne' hδ1_pos.ne', Real.log_exp]
            linarith [Real.log_nonpos hδ1_pos.le hδ1_lt1.le])))
  have hMy_bd : (1 + distanceSq f (archTwist t₂) y) * Real.exp (-distanceSq f (archTwist t₂) y) ≤
      Real.exp (B + 5) * (δ₁ ^ lipAlpha * Real.log (Real.exp 1 / δ₁)) :=
    (hshift_exp hMy_nn (by linarith only [hB]) hMy_lb).trans
      (mul_le_mul_of_nonneg_left hM_exp (Real.exp_pos _).le)
  have hHx := hHMT hf_cm hf hx hT_ge1 ht1_mem hmin
  have hHy := hHMT hf_cm hf hy3 hT_ge1 ht2_mem hmin_y
  have hT_le : 1 / T ≤ (Real.log (L + 2)) ^ 2 / L ^ lipAlpha := by
    have h1 : 1 / T ≤ 1 / L ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hL_pos) hT
    have hL2 : L ^ lipAlpha ≤ L ^ 2 := hL_pow_le.trans (le_self_pow₀ hL_gt1.le (by norm_num))
    have h2 : 1 / L ^ 2 ≤ 1 / L ^ lipAlpha :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL_pos _) hL2
    exact (h1.trans h2).trans
      (div_le_div_of_nonneg_right hlogL2_sq_ge1 (Real.rpow_nonneg hL_pos.le _))
  have hlogx_err : Real.log L / L ≤ (Real.log (L + 2)) ^ 2 / L ^ lipAlpha :=
    div_le_div₀ (sq_nonneg _)
      ((Real.log_le_log hL_pos (by linarith only)).trans hlogL2_le_sq)
      (Real.rpow_pos_of_pos hL_pos _) hL_pow_le
  have hlogy_err : Real.log (Real.log y) / Real.log y ≤
      2 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
    have hlogy_ge : L / 2 ≤ Real.log y := by
      calc L / 2 = Real.log (x ^ (1 / 2 : ℝ)) := by rw [Real.log_rpow hx_pos]; ring
        _ ≤ Real.log y := Real.log_le_log (by positivity) hy_half
    have hlogy_le : Real.log y ≤ L := Real.log_le_log hy_pos hyx
    have h1 : Real.log (Real.log y) ≤ (Real.log (L + 2)) ^ 2 :=
      (Real.log_le_log (by linarith only [hL500, hlogy_ge])
        (hlogy_le.trans (by linarith only))).trans hlogL2_le_sq
    calc Real.log (Real.log y) / Real.log y ≤ (Real.log (L + 2)) ^ 2 / (L / 2) :=
          div_le_div₀ (sq_nonneg _) h1
            (by linarith only [hL500, hlogy_ge]) hlogy_ge
      _ = 2 * ((Real.log (L + 2)) ^ 2 / L) := by ring
      _ ≤ 2 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by gcongr
  have hHx_bd : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x ≤
      C_hmt * (Real.exp (B + 5) * (δ₁ ^ lipAlpha * Real.log (Real.exp 1 / δ₁)) +
        2 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) := by
    refine hHx.trans (mul_le_mul_of_nonneg_left ?_ hC_hmt.le)
    exact (add_le_add (add_le_add hMx_bd hT_le) hlogx_err).trans_eq (by ring)
  have hHy_bd : ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y ≤
      C_hmt * (Real.exp (B + 5) * (δ₁ ^ lipAlpha * Real.log (Real.exp 1 / δ₁)) +
        3 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) := by
    refine hHy.trans (mul_le_mul_of_nonneg_left ?_ hC_hmt.le)
    exact (add_le_add (add_le_add hMy_bd hT_le) hlogy_err).trans_eq (by ring)
  have hδ1_err' : δ₁ ^ lipAlpha * Real.log (Real.exp 1 / δ₁) ≤
      lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
        2 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := hδ1_err
  have hc1 : Real.exp (B + 5) * 2 ≤ Real.exp (B + 5) * 4 * K_z0 ^ lipAlpha + 5 := by
    have he_pos : 0 < Real.exp (B + 5) := Real.exp_pos _
    have h4K : (2 : ℝ) ≤ 4 * K_z0 ^ lipAlpha := by linarith only [hK_z0_pow_ge1]
    calc Real.exp (B + 5) * 2 ≤ Real.exp (B + 5) * (4 * K_z0 ^ lipAlpha) :=
          mul_le_mul_of_nonneg_left h4K he_pos.le
      _ ≤ Real.exp (B + 5) * 4 * K_z0 ^ lipAlpha + 5 := by linarith only
  have hsum_err : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x + ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y ≤
      C_hmt * ((Real.exp (B + 5) * 2) * (δ₁ ^ lipAlpha * Real.log (Real.exp 1 / δ₁)) +
        5 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) :=
    (add_le_add hHx_bd hHy_bd).trans_eq (by ring)
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x + ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y
      ≤ C_hmt * ((Real.exp (B + 5) * 2) * (δ₁ ^ lipAlpha * Real.log (Real.exp 1 / δ₁)) +
          5 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) := hsum_err
    _ ≤ C_hmt * ((Real.exp (B + 5) * 2) * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
          2 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) +
          5 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) := by gcongr
    _ = C_hmt * (Real.exp (B + 5) * 2 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) +
          (Real.exp (B + 5) * 4 * K_z0 ^ lipAlpha + 5) *
            ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) := by ring
    _ ≤ C_hmt * ((Real.exp (B + 5) * 4 * K_z0 ^ lipAlpha + 5) *
          (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) +
          (Real.exp (B + 5) * 4 * K_z0 ^ lipAlpha + 5) *
            ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC_hmt.le
        exact mul_le_mul_of_nonneg_right hc1 (mul_nonneg (Real.rpow_nonneg hlam0.le _)
          (by rw [Real.log_div (Real.exp_pos 1).ne' hlam0.ne', Real.log_exp]
              linarith [Real.log_nonpos hlam0.le hlam1]))
    _ = C_hmt * (Real.exp (B + 5) * 4 * K_z0 ^ lipAlpha + 5) *
          (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
            (Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by ring

/-- Dyadic shell integral telescoping bound when `M_x ≤ (1 - 2 / π) * log(1 / δ₁)`. -/
theorem dyadic_shell_decay_le {C_dy c_cos : ℝ} (hC_dy : 0 < C_dy)
    (hdy : ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      ∀ {x y lam V t₁ : ℝ}, 3 ≤ x → 500 < Real.log x → 1 ≤ y → y ≤ x →
        0 < lam → lam ≤ 1 → Real.log (x / y) ≤ lam * Real.log x →
        max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2) ≤ V → V ≤ Real.log x →
        |t₁| ≤ 2 * (Real.log x) ^ 2 →
        distanceSq f (archTwist t₁) x ≤ (1 - 2 / Real.pi) * Real.log (1 / max lam
          (max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2) / Real.log x)) →
        let L := Real.log x
        let log_z0 := max 2 (16 * c_cos * (Real.log (L + 2)) ^ 2)
        let r := x / y
        let S : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n
        let Δ : ℝ → ℂ := fun u ↦ S u - (r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ)) * S (u / r)
        ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), ‖Δ u‖ / u ^ 2 ≤
          C_dy * L * (lam ^ (1 - 2 / Real.pi) + (log_z0 / L) ^ (1 - 2 / Real.pi)) +
            (250 * Real.exp 2) / Real.sqrt (V * L) + 2 + lam * L)
    {f : ArithmeticFunction ℂ} (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1)
    {x y lam t₁ : ℝ} (hx : 3 ≤ x) (hL500 : 500 < Real.log x)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hlam_half : lam ≤ 1 / 2)
    (hyx_lo : x ^ (1 - lam) ≤ y) (hyx : y ≤ x)
    (hlogz0_lt : max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2) < Real.log x)
    (ht1_bd : |t₁| ≤ 2 * (Real.log x) ^ 2)
    (hMx_le : distanceSq f (archTwist t₁) x ≤
      (1 - 2 / Real.pi) * Real.log (1 / max lam
        (max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2) / Real.log x))) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x -
        ((x / y : ℝ) : ℂ) ^ (Complex.I * (t₁ : ℂ)) *
          ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y)‖ ≤
      (240 * (max 2 (16 * c_cos)) ^ (1 - 2 / Real.pi) + 120 * C_dy +
        240 * C_dy * (max 2 (16 * c_cos)) ^ (1 - 2 / Real.pi) + 45000 * Real.exp 2 + 1722) *
        (lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
          (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ (1 - 2 / Real.pi)) := by
  change ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x -
      ((x / y : ℝ) : ℂ) ^ (Complex.I * (t₁ : ℂ)) *
        ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y)‖ ≤
    (240 * (max 2 (16 * c_cos)) ^ lipAlpha + 120 * C_dy +
      240 * C_dy * (max 2 (16 * c_cos)) ^ lipAlpha + 45000 * Real.exp 2 + 1722) *
      (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
        (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ lipAlpha)
  set L : ℝ := Real.log x
  set K_z0 : ℝ := max 2 (16 * c_cos)
  set log_z0 : ℝ := max 2 (16 * c_cos * (Real.log (L + 2)) ^ 2)
  set δ₁ : ℝ := max lam (log_z0 / L)
  have hx_pos : 0 < x := by linarith
  have hL_gt1 : 1 < L := by linarith
  have hL_pos : 0 < L := by linarith
  have hL_pow_le : L ^ lipAlpha ≤ L := log_pow_lipAlpha_le hL_gt1
  have hK_nn : 0 ≤ K_z0 := by linarith [le_max_left (2 : ℝ) (16 * c_cos)]
  have hK_z0_pow_ge1 : 1 ≤ K_z0 ^ lipAlpha :=
    Real.one_le_rpow (by linarith [le_max_left (2 : ℝ) (16 * c_cos)]) lipAlpha_pos.le
  have hy_ge1 : 1 ≤ y :=
    (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ x) (sub_nonneg.mpr hlam1)).trans hyx_lo
  have hy_pos : 0 < y := by linarith
  have hy_half : x ^ (1 / 2 : ℝ) ≤ y :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 1 / 2 ≤ 1 - lam)).trans hyx_lo
  have hxy_lam : Real.log (x / y) ≤ lam * L := by
    have h1 : Real.log (x ^ (1 - lam)) ≤ Real.log y := Real.log_le_log (by positivity) hyx_lo
    rw [Real.log_rpow hx_pos] at h1
    rw [Real.log_div hx_pos.ne' hy_pos.ne']; linarith only [h1]
  obtain ⟨hδ1_pos, hδ1_lt1, hlog_ed_ge1, hlog_ed_le, hδ1_err_bd⟩ :=
    delta1_props hL500 hlam0 hlam_half hlogz0_lt
  have hlog_1d_nn : 0 ≤ Real.log (1 / δ₁) :=
    Real.log_nonneg ((one_le_div hδ1_pos).mpr hδ1_lt1.le)
  have hlog_elam : 1 ≤ Real.log (Real.exp 1 / lam) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hlam0.ne', Real.log_exp]
    linarith [Real.log_nonpos hlam0.le hlam1]
  have hlogL2_gt1 : 1 < Real.log (L + 2) := log_log_add_two_gt_one hL_gt1
  have hlogL2_le_sq : Real.log (L + 2) ≤ (Real.log (L + 2)) ^ 2 :=
    le_self_pow₀ hlogL2_gt1.le (by norm_num)
  have hlogL2_sq_ge1 : 1 ≤ (Real.log (L + 2)) ^ 2 := one_le_pow₀ hlogL2_gt1.le
  have hpow2_le : ((Real.log (L + 2)) ^ 2) ^ lipAlpha ≤ Real.log (L + 2) := by
    rw [← Real.rpow_natCast (Real.log (L + 2)) 2, ← Real.rpow_mul (by linarith only [hlogL2_gt1])]
    conv_rhs => rw [← Real.rpow_one (Real.log (L + 2))]
    exact Real.rpow_le_rpow_of_exponent_le hlogL2_gt1.le
      (by push_cast; linarith [two_mul_lipAlpha_lt_one])
  have hlogz0_L_le : (log_z0 / L) ^ lipAlpha ≤
      K_z0 ^ lipAlpha * (Real.log (L + 2) / L ^ lipAlpha) := by
    have hlogz0_pos : 0 < log_z0 := by
      linarith [le_max_left (2 : ℝ) (16 * c_cos * (Real.log (L + 2)) ^ 2)]
    have hlogz0_le : log_z0 ≤ K_z0 * (Real.log (L + 2)) ^ 2 := max_le
      (calc (2 : ℝ) ≤ K_z0 * 1 := by linarith [le_max_left (2 : ℝ) (16 * c_cos)]
        _ ≤ K_z0 * (Real.log (L + 2)) ^ 2 := mul_le_mul_of_nonneg_left hlogL2_sq_ge1 hK_nn)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    rw [Real.div_rpow hlogz0_pos.le hL_pos.le]
    calc log_z0 ^ lipAlpha / L ^ lipAlpha
        ≤ (K_z0 * (Real.log (L + 2)) ^ 2) ^ lipAlpha / L ^ lipAlpha :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow hlogz0_pos.le hlogz0_le lipAlpha_pos.le)
            (Real.rpow_nonneg hL_pos.le _)
      _ = K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2) ^ lipAlpha / L ^ lipAlpha := by
          rw [Real.mul_rpow hK_nn (sq_nonneg _)]
      _ ≤ K_z0 ^ lipAlpha * Real.log (L + 2) / L ^ lipAlpha :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow2_le (Real.rpow_nonneg hK_nn _))
            (Real.rpow_nonneg hL_pos.le _)
      _ = K_z0 ^ lipAlpha * (Real.log (L + 2) / L ^ lipAlpha) := by ring
  set r : ℝ := x / y
  have hr1 : 1 ≤ r := (one_le_div hy_pos).mpr hyx
  have hr_pos : 0 < r := by linarith only [hr1]
  have hr_half : r ≤ x ^ (1 / 2 : ℝ) := by
    dsimp only [r]; rw [div_le_iff₀ hy_pos]
    calc x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
      _ ≤ x ^ (1 / 2 : ℝ) * y := mul_le_mul_of_nonneg_left hy_half (by positivity)
  let S : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n
  let Δ : ℝ → ℂ := fun u ↦ S u - (r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ)) * S (u / r)
  have hnorm_eq : ‖S x / x - (r : ℂ) ^ (Complex.I * (t₁ : ℂ)) * (S y / y)‖ = ‖Δ x‖ / x := by
    have hxr : x / r = y := by dsimp only [r]; field_simp
    have hpow : (r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ)) =
        (r : ℂ) * (r : ℂ) ^ (Complex.I * (t₁ : ℂ)) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), Complex.cpow_one]
    have hdiv : Δ x / (x : ℂ) =
        S x / (x : ℂ) - (r : ℂ) ^ (Complex.I * (t₁ : ℂ)) * (S y / (y : ℂ)) := by
      dsimp only [Δ]; rw [hxr, hpow, sub_div]
      congr 1; dsimp only [r]; rw [Complex.ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr hx_pos.ne', Complex.ofReal_ne_zero.mpr hy_pos.ne']
    rw [← hdiv, norm_div, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  have havg := norm_shifted_sum_Icc_div_le_integral hf_cm hf hL500 hr1 hr_half (t₀ := t₁)
  set K : ℕ := Nat.floor (Real.log (1 / δ₁) / Real.log 2) + 1
  set V : ℕ → ℝ := fun k ↦ L / (2 : ℝ) ^ k
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hK_le : (K : ℝ) ≤ 2 * Real.log (Real.exp 1 / δ₁) := by
    have h1 : (K : ℝ) ≤ Real.log (1 / δ₁) / Real.log 2 + 1 := by
      dsimp only [K]; push_cast; linarith [Nat.floor_le (div_nonneg hlog_1d_nn hlog2_pos.le)]
    have h2 : Real.log (1 / δ₁) / Real.log 2 ≤ 2 * Real.log (1 / δ₁) := by
      calc Real.log (1 / δ₁) / Real.log 2 ≤ Real.log (1 / δ₁) / (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_left hlog_1d_nn (by norm_num) hlog2_gt.le
        _ = 2 * Real.log (1 / δ₁) := by ring
    have h3 : Real.log (1 / δ₁) + 1 = Real.log (Real.exp 1 / δ₁) := by
      rw [Real.log_div (Real.exp_pos 1).ne' hδ1_pos.ne', Real.log_exp, one_div, Real.log_inv]; ring
    linarith only [h1, h2, h3]
  have h2Km1_le : (2 : ℝ) ^ (K - 1) ≤ 1 / δ₁ := by
    have h1 : ((K - 1 : ℕ) : ℝ) ≤ Real.log (1 / δ₁) / Real.log 2 := by
      dsimp only [K]; simp only [Nat.add_sub_cancel]
      exact Nat.floor_le (div_nonneg hlog_1d_nn hlog2_pos.le)
    rw [← Real.log_le_log_iff (by positivity) (one_div_pos.mpr hδ1_pos), Real.log_pow]
    exact (le_div_iff₀ hlog2_pos).mp h1
  have h2K_lo : 1 / δ₁ < (2 : ℝ) ^ K := by
    have h1 : Real.log (1 / δ₁) / Real.log 2 < (K : ℝ) := by
      dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
    rw [← Real.log_lt_log_iff (one_div_pos.mpr hδ1_pos) (by positivity), Real.log_pow]
    exact (div_lt_iff₀ hlog2_pos).mp h1
  have h2K_le_L : (2 : ℝ) ^ K ≤ L := by
    have h1d_le : 1 / δ₁ ≤ L / 2 := by
      have h2L : 2 / L ≤ δ₁ :=
        (div_le_div_of_nonneg_right (le_max_left _ _) hL_pos.le).trans (le_max_right _ _)
      rw [div_le_div_iff₀ hδ1_pos two_pos]
      calc 1 * 2 = (2 / L) * L := by field_simp
        _ ≤ δ₁ * L := mul_le_mul_of_nonneg_right h2L hL_pos.le
        _ = L * δ₁ := mul_comm _ _
    calc (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
          rw [← pow_succ', show K - 1 + 1 = K by dsimp only [K]; omega]
      _ ≤ 2 * (1 / δ₁) := by gcongr
      _ ≤ 2 * (L / 2) := by gcongr
      _ = L := by ring
  have hVK_lt : V K < δ₁ * L := by
    dsimp only [V]; rw [div_lt_iff₀ (by positivity)]
    calc L = (1 / δ₁) * (δ₁ * L) := by rw [one_div, inv_mul_cancel_left₀ hδ1_pos.ne']
      _ < (2 : ℝ) ^ K * (δ₁ * L) := mul_lt_mul_of_pos_right h2K_lo (mul_pos hδ1_pos hL_pos)
      _ = (δ₁ * L) * (2 : ℝ) ^ K := by ring
  have hVk_ge : ∀ k < K, δ₁ * L ≤ V k := fun k hk ↦ by
    have h2k : (2 : ℝ) ^ k ≤ 1 / δ₁ :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k ≤ K - 1)).trans h2Km1_le
    dsimp only [V]; rw [le_div_iff₀ (by positivity)]
    calc (δ₁ * L) * (2 : ℝ) ^ k ≤ (δ₁ * L) * (1 / δ₁) := by gcongr
      _ = L * (δ₁ * (1 / δ₁)) := by ring
      _ = L := by rw [one_div, mul_inv_cancel₀ hδ1_pos.ne', mul_one]
  have hS_meas : Measurable S :=
    (measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n)).comp
      (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)
  have hΔ_norm_le : ∀ {u : ℝ}, 0 ≤ u → ‖Δ u‖ ≤ 2 * u := fun {u} hu ↦ by
    have hSu : ∀ {w : ℝ}, 0 ≤ w → ‖S w‖ ≤ w := fun {w} hw ↦
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans
        (by simpa using Nat.floor_le hw)
    have hnorm_rc : ‖(r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ))‖ = r := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hr_pos]; simp
    calc ‖Δ u‖ ≤ ‖S u‖ + ‖(r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ))‖ * ‖S (u / r)‖ := by
          dsimp only [Δ]; exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ u + r * (u / r) := by
          rw [hnorm_rc]
          exact add_le_add (hSu hu) (mul_le_mul_of_nonneg_left (hSu (div_nonneg hu hr_pos.le))
            hr_pos.le)
      _ = 2 * u := by field_simp; ring
  have hΔ_int : IntegrableOn (fun u : ℝ ↦ ‖Δ u‖ / u ^ 2) (Set.Ioc 1 x) volume := by
    refine ((continuousOn_const.div (continuousOn_id.pow 2) fun u (hu : u ∈ Set.Icc 1 x) ↦
      pow_ne_zero 2 (zero_lt_one.trans_le hu.1).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self : IntegrableOn (fun u : ℝ ↦ 2 * x / u ^ 2) _ volume).mono'
      ((hS_meas.sub (measurable_const.mul (hS_meas.comp (measurable_id.div_const r)))).norm.div
        (measurable_id.pow_const 2)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right
          ((hΔ_norm_le (by linarith [hu.1])).trans (by linarith [hu.2])) (sq_nonneg u))
  have hVK_pos : 0 < V K := div_pos hL_pos (by positivity)
  have hVK_le_L : V K ≤ L := div_le_self hL_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have heVK_gt1 : 1 ≤ Real.exp (V K) := Real.one_le_exp hVK_pos.le
  have heVK_le_x : Real.exp (V K) ≤ x :=
    (Real.exp_le_exp.mpr hVK_le_L).trans_eq (Real.exp_log hx_pos)
  have hsplit_main : ∫ u in Set.Ioc (1 : ℝ) x, ‖Δ u‖ / u ^ 2 =
      (∫ u in Set.Ioc (1 : ℝ) (Real.exp (V K)), ‖Δ u‖ / u ^ 2) +
        ∫ u in Set.Ioc (Real.exp (V K)) x, ‖Δ u‖ / u ^ 2 := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc heVK_gt1 heVK_le_x,
      MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hΔ_int.mono_set (Set.Ioc_subset_Ioc_right heVK_le_x))
        (hΔ_int.mono_set (Set.Ioc_subset_Ioc_left heVK_gt1))]
  have hlow_int : ∫ u in Set.Ioc (1 : ℝ) (Real.exp (V K)), ‖Δ u‖ / u ^ 2 ≤ 2 * δ₁ * L := by
    have h2u_int : IntegrableOn (fun u : ℝ ↦ 2 / u) (Set.Ioc 1 (Real.exp (V K))) volume :=
      (continuousOn_const.div continuousOn_id fun u (hu : u ∈ Set.Icc 1 (Real.exp (V K))) ↦
        (zero_lt_one.trans_le hu.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint_2u : ∫ u in Set.Ioc (1 : ℝ) (Real.exp (V K)), (2 : ℝ) / u = 2 * V K := by
      rw [← intervalIntegral.integral_of_le heVK_gt1]
      have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) (Real.exp (V K)),
          HasDerivAt (fun s : ℝ ↦ 2 * Real.log s) (2 / u) u := fun u hu ↦ by
        rw [Set.uIcc_of_le heVK_gt1] at hu
        exact ((Real.hasDerivAt_log (zero_lt_one.trans_le hu.1).ne').const_mul 2).congr_deriv
          (by ring)
      have hcont : ContinuousOn (fun u : ℝ ↦ 2 / u) (Set.uIcc (1 : ℝ) (Real.exp (V K))) :=
        continuousOn_const.div continuousOn_id fun u hu ↦ by
          rw [Set.uIcc_of_le heVK_gt1] at hu; exact (zero_lt_one.trans_le hu.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
        Real.log_exp, Real.log_one]; ring
    calc ∫ u in Set.Ioc (1 : ℝ) (Real.exp (V K)), ‖Δ u‖ / u ^ 2
        ≤ ∫ u in Set.Ioc (1 : ℝ) (Real.exp (V K)), (2 : ℝ) / u :=
          MeasureTheory.setIntegral_mono_on
            (hΔ_int.mono_set (Set.Ioc_subset_Ioc_right heVK_le_x)) h2u_int measurableSet_Ioc
            fun u hu ↦ by
              have hu_pos : 0 < u := zero_lt_one.trans hu.1
              calc ‖Δ u‖ / u ^ 2 ≤ (2 * u) / u ^ 2 :=
                    div_le_div_of_nonneg_right (hΔ_norm_le hu_pos.le) (sq_nonneg u)
                _ = 2 / u := by field_simp
      _ = 2 * V K := hint_2u
      _ ≤ 2 * (δ₁ * L) := by gcongr
      _ = 2 * δ₁ * L := by ring
  have htele : ∫ u in Set.Ioc (Real.exp (V K)) x, ‖Δ u‖ / u ^ 2 =
      ∑ k ∈ Finset.range K, ∫ u in Set.Ioc (Real.exp (V k / 2)) (Real.exp (V k)),
        ‖Δ u‖ / u ^ 2 := by
    have hV0 : Real.exp (V 0) = x := by simp [V, L, Real.exp_log hx_pos]
    have h_eq := telescope_setIntegral_Ioc (a := fun k ↦ Real.exp (V k)) (J := K)
      (by rw [hV0]; exact hΔ_int.mono_set (Set.Ioc_subset_Ioc_left heVK_gt1))
      (fun j _ ↦ Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL_pos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))))
      (fun j _ ↦ Real.exp_le_exp.mpr (by
        dsimp only [V]; rw [pow_zero, div_one]
        exact div_le_self hL_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))))
    rw [hV0] at h_eq; rw [← h_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show V k / 2 = V (k + 1) by dsimp only [V]; rw [pow_succ]; ring]
  have hshell : ∀ k ∈ Finset.range K,
      ∫ u in Set.Ioc (Real.exp (V k / 2)) (Real.exp (V k)), ‖Δ u‖ / u ^ 2 ≤
        C_dy * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) +
          (250 * Real.exp 2) / Real.sqrt (V k * L) + 2 + lam * L := fun k hk ↦ by
    have hVk_lo : log_z0 ≤ V k :=
      ((div_le_iff₀ hL_pos).mp (le_max_right lam (log_z0 / L))).trans
        (hVk_ge k (Finset.mem_range.mp hk))
    have hVk_hi : V k ≤ L := div_le_self hL_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    exact hdy hf_cm hf hx hL500 hy_ge1 hyx hlam0 hlam1 hxy_lam hVk_lo hVk_hi ht1_bd hMx_le
  have hsqrt_sum : (60 / L) * ∑ k ∈ Finset.range K, (250 * Real.exp 2) / Real.sqrt (V k * L) ≤
      45000 * Real.exp 2 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
    have hterm : ∀ k : ℕ, (250 * Real.exp 2) / Real.sqrt (V k * L) =
        ((250 * Real.exp 2) / L) * (Real.sqrt 2) ^ k := fun k ↦ by
      dsimp only [V]
      have hpow_eq : (Real.sqrt 2) ^ k = Real.sqrt ((2 : ℝ) ^ k) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
      rw [show L / (2 : ℝ) ^ k * L = L ^ 2 / (2 : ℝ) ^ k by ring,
        Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL_pos.le, hpow_eq]
      field_simp
    simp_rw [hterm, ← Finset.mul_sum]
    have hL_half : L ^ lipAlpha ≤ Real.sqrt L := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith [lipAlpha_lt_half])
    have hL_div : Real.sqrt L / L ^ 2 ≤ (Real.log (L + 2)) ^ 2 / L ^ lipAlpha := by
      have h1 : Real.sqrt L / L ^ 2 ≤ 1 / L ^ lipAlpha := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) (Real.rpow_pos_of_pos hL_pos _)]
        calc Real.sqrt L * L ^ lipAlpha ≤ Real.sqrt L * Real.sqrt L :=
              mul_le_mul_of_nonneg_left hL_half (Real.sqrt_nonneg L)
          _ = L := Real.mul_self_sqrt hL_pos.le
          _ ≤ 1 * L ^ 2 := by
              rw [one_mul, sq]; exact le_mul_of_one_le_right hL_pos.le hL_gt1.le
      exact h1.trans (div_le_div_of_nonneg_right hlogL2_sq_ge1 (Real.rpow_nonneg hL_pos.le _))
    calc (60 / L) * (((250 * Real.exp 2) / L) * ∑ k ∈ Finset.range K, (Real.sqrt 2) ^ k)
        ≤ (60 / L) * (((250 * Real.exp 2) / L) * (3 * Real.sqrt L)) := by
          gcongr; exact sum_rpow_sqrt_two_le.trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2K_le_L) zero_le_three)
      _ = 45000 * Real.exp 2 * (Real.sqrt L / L ^ 2) := by ring
      _ ≤ 45000 * Real.exp 2 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by gcongr
  have hlam_le_pow : lam ≤ lam ^ lipAlpha := by
    conv_lhs => rw [← Real.rpow_one lam]
    exact Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1 (by linarith [lipAlpha_lt_half])
  have hK_lam : (K : ℝ) ≤ 2 * Real.log (Real.exp 1 / lam) :=
    hK_le.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (Real.exp_pos 1) hδ1_pos)
      (div_le_div_of_nonneg_left (Real.exp_pos 1).le hlam0 (le_max_left _ _))) zero_le_two)
  have hK_L2 : (K : ℝ) ≤ 4 * Real.log (L + 2) := hK_le.trans (by linarith only [hlog_ed_le])
  have hhigh_sum : (60 / L) * ∫ u in Set.Ioc (Real.exp (V K)) x, ‖Δ u‖ / u ^ 2 ≤
      (120 * C_dy + 120) * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) +
        (240 * C_dy * K_z0 ^ lipAlpha + 45000 * Real.exp 2 + 480) *
          ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
    have hsum_bd : ∫ u in Set.Ioc (Real.exp (V K)) x, ‖Δ u‖ / u ^ 2 ≤
        (K : ℝ) * (C_dy * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) + 2 + lam * L) +
          ∑ k ∈ Finset.range K, (250 * Real.exp 2) / Real.sqrt (V k * L) := by
      rw [htele]
      calc ∑ k ∈ Finset.range K, ∫ u in Set.Ioc (Real.exp (V k / 2)) (Real.exp (V k)),
            ‖Δ u‖ / u ^ 2
          ≤ ∑ k ∈ Finset.range K,
              ((C_dy * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) + 2 + lam * L) +
                (250 * Real.exp 2) / Real.sqrt (V k * L)) :=
            Finset.sum_le_sum fun k hk ↦ (hshell k hk).trans_eq (by ring)
        _ = (K : ℝ) * (C_dy * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) + 2 + lam * L) +
              ∑ k ∈ Finset.range K, (250 * Real.exp 2) / Real.sqrt (V k * L) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1_term : (60 / L) * ((K : ℝ) * (C_dy * L * lam ^ lipAlpha)) ≤
        120 * C_dy * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) := by
      calc (60 / L) * ((K : ℝ) * (C_dy * L * lam ^ lipAlpha))
          = 60 * C_dy * ((K : ℝ) * lam ^ lipAlpha) := by field_simp
        _ ≤ 60 * C_dy * ((2 * Real.log (Real.exp 1 / lam)) * lam ^ lipAlpha) := by gcongr
        _ = 120 * C_dy * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) := by ring
    have h2_term : (60 / L) * ((K : ℝ) * (C_dy * L * (log_z0 / L) ^ lipAlpha)) ≤
        240 * C_dy * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
      have hlogz0_nn : 0 ≤ (log_z0 / L) ^ lipAlpha :=
        Real.rpow_nonneg (div_nonneg (by positivity) hL_pos.le) _
      calc (60 / L) * ((K : ℝ) * (C_dy * L * (log_z0 / L) ^ lipAlpha))
          = 60 * C_dy * ((K : ℝ) * (log_z0 / L) ^ lipAlpha) := by field_simp
        _ ≤ 60 * C_dy * ((4 * Real.log (L + 2)) *
              (K_z0 ^ lipAlpha * (Real.log (L + 2) / L ^ lipAlpha))) := by gcongr
        _ = 240 * C_dy * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by ring
    have h3_term : (60 / L) * ((K : ℝ) * 2) ≤ 480 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
      calc (60 / L) * ((K : ℝ) * 2) ≤ (60 / L) * ((4 * Real.log (L + 2)) * 2) := by gcongr
        _ = 480 * (Real.log (L + 2) / L) := by ring
        _ ≤ 480 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ (sq_nonneg _) hlogL2_le_sq
                (Real.rpow_pos_of_pos hL_pos _) hL_pow_le)
              (by norm_num)
    have h4_term : (60 / L) * ((K : ℝ) * (lam * L)) ≤
        120 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) := by
      calc (60 / L) * ((K : ℝ) * (lam * L)) = 60 * ((K : ℝ) * lam) := by field_simp
        _ ≤ 60 * ((2 * Real.log (Real.exp 1 / lam)) * lam ^ lipAlpha) := by gcongr
        _ = 120 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) := by ring
    have hcomb14 : (60 / L) * ((K : ℝ) * (C_dy * L * lam ^ lipAlpha)) +
          (60 / L) * ((K : ℝ) * (lam * L)) ≤
        (120 * C_dy + 120) * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) :=
      (add_le_add h1_term h4_term).trans_eq (by ring)
    have hcomb235 : (60 / L) * ((K : ℝ) * (C_dy * L * (log_z0 / L) ^ lipAlpha)) +
          (60 / L) * ((K : ℝ) * 2) +
          (60 / L) * ∑ k ∈ Finset.range K, (250 * Real.exp 2) / Real.sqrt (V k * L) ≤
        (240 * C_dy * K_z0 ^ lipAlpha + 45000 * Real.exp 2 + 480) *
          ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) :=
      (add_le_add (add_le_add h2_term h3_term) hsqrt_sum).trans_eq (by ring)
    calc (60 / L) * ∫ u in Set.Ioc (Real.exp (V K)) x, ‖Δ u‖ / u ^ 2
        ≤ (60 / L) * ((K : ℝ) * (C_dy * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) +
            2 + lam * L) + ∑ k ∈ Finset.range K, (250 * Real.exp 2) / Real.sqrt (V k * L)) := by
          gcongr
      _ = ((60 / L) * ((K : ℝ) * (C_dy * L * lam ^ lipAlpha)) +
            (60 / L) * ((K : ℝ) * (lam * L))) +
            ((60 / L) * ((K : ℝ) * (C_dy * L * (log_z0 / L) ^ lipAlpha)) +
            (60 / L) * ((K : ℝ) * 2) +
            (60 / L) * ∑ k ∈ Finset.range K, (250 * Real.exp 2) / Real.sqrt (V k * L)) := by ring
      _ ≤ _ := add_le_add hcomb14 hcomb235
  have hlow_err : (60 / L) * (2 * δ₁ * L) ≤
      120 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) +
        240 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
    have hδ_pow : δ₁ ≤ δ₁ ^ lipAlpha * Real.log (Real.exp 1 / δ₁) := by
      have h1 : δ₁ ≤ δ₁ ^ lipAlpha := by
        conv_lhs => rw [← Real.rpow_one δ₁]
        exact Real.rpow_le_rpow_of_exponent_ge hδ1_pos hδ1_lt1.le (by linarith [lipAlpha_lt_half])
      exact h1.trans (le_mul_of_one_le_right (Real.rpow_nonneg hδ1_pos.le _) hlog_ed_ge1)
    have hδ1' : δ₁ ^ lipAlpha * Real.log (Real.exp 1 / δ₁) ≤
        lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
          2 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := hδ1_err_bd
    calc (60 / L) * (2 * δ₁ * L) = 120 * δ₁ := by field_simp; ring
      _ ≤ 120 * (δ₁ ^ lipAlpha * Real.log (Real.exp 1 / δ₁)) := by gcongr
      _ ≤ 120 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
            2 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) :=
          mul_le_mul_of_nonneg_left hδ1' (by norm_num)
      _ = _ := by ring
  have hr_err : 2 * Real.log r / L ≤ 2 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) := by
    have h1 : lam ≤ lam ^ lipAlpha * Real.log (Real.exp 1 / lam) :=
      hlam_le_pow.trans (le_mul_of_one_le_right (Real.rpow_nonneg hlam0.le _) hlog_elam)
    calc 2 * Real.log r / L ≤ 2 * (lam * L) / L := by gcongr
      _ = 2 * lam := by field_simp
      _ ≤ 2 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) := by gcongr
  have hlogL_err : 1000 * Real.log L / L ≤ 1000 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
    have h1 : Real.log L ≤ (Real.log (L + 2)) ^ 2 :=
      (Real.log_le_log hL_pos (by linarith only)).trans hlogL2_le_sq
    calc 1000 * Real.log L / L = 1000 * (Real.log L / L) := by ring
      _ ≤ 1000 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by gcongr
  have hsplit_bd : (60 / L) * ∫ u in Set.Ioc (1 : ℝ) x, ‖Δ u‖ / u ^ 2 ≤
      (60 / L) * (2 * δ₁ * L) + (60 / L) * ∫ u in Set.Ioc (Real.exp (V K)) x, ‖Δ u‖ / u ^ 2 := by
    rw [hsplit_main, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hlow_int (div_nonneg (by norm_num : (0 : ℝ) ≤ 60) hL_pos.le))
      le_rfl
  set C_lip : ℝ := 240 * K_z0 ^ lipAlpha + 120 * C_dy + 240 * C_dy * K_z0 ^ lipAlpha +
    45000 * Real.exp 2 + 1722
  have hlam_c : 120 + (120 * C_dy + 120) + 2 ≤ C_lip := by
    have h240K : 0 ≤ 240 * K_z0 ^ lipAlpha :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hK_nn _)
    have h240CK : 0 ≤ 240 * C_dy * K_z0 ^ lipAlpha :=
      mul_nonneg (mul_nonneg (by norm_num) hC_dy.le) (Real.rpow_nonneg hK_nn _)
    dsimp only [C_lip]
    linarith only [h240K, h240CK, hC_dy, Real.exp_pos 2]
  have hlog_c : 240 * K_z0 ^ lipAlpha + (240 * C_dy * K_z0 ^ lipAlpha + 45000 * Real.exp 2 + 480) +
      1000 ≤ C_lip := by
    dsimp only [C_lip]; linarith only [hC_dy]
  have hlam_nn : 0 ≤ lam ^ lipAlpha * Real.log (Real.exp 1 / lam) :=
    mul_nonneg (Real.rpow_nonneg hlam0.le _) (by linarith only [hlog_elam])
  have hlog_nn : 0 ≤ (Real.log (L + 2)) ^ 2 / L ^ lipAlpha :=
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg hL_pos.le _)
  have hlam_part : (120 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) +
        (120 * C_dy + 120) * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam))) +
        2 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) ≤
      C_lip * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) :=
    calc (120 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) +
          (120 * C_dy + 120) * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam))) +
          2 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam))
        = (120 + (120 * C_dy + 120) + 2) *
            (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) := by ring
      _ ≤ C_lip * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) :=
          mul_le_mul_of_nonneg_right hlam_c hlam_nn
  have hlog_part : (240 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) +
        (240 * C_dy * K_z0 ^ lipAlpha + 45000 * Real.exp 2 + 480) *
          ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) +
        1000 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) ≤
      C_lip * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) :=
    calc (240 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) +
          (240 * C_dy * K_z0 ^ lipAlpha + 45000 * Real.exp 2 + 480) *
            ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) +
          1000 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)
        = (240 * K_z0 ^ lipAlpha +
            (240 * C_dy * K_z0 ^ lipAlpha + 45000 * Real.exp 2 + 480) + 1000) *
            ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by ring
      _ ≤ C_lip * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) :=
          mul_le_mul_of_nonneg_right hlog_c hlog_nn
  have hsum_all := add_le_add (add_le_add (hsplit_bd.trans (add_le_add hlow_err hhigh_sum)) hr_err)
    hlogL_err
  have havg' : ‖Δ x‖ / x ≤ ((60 / L) * ∫ u in Set.Ioc (1 : ℝ) x, ‖Δ u‖ / u ^ 2) +
      2 * Real.log r / L + 1000 * Real.log L / L := havg
  rw [hnorm_eq]
  calc ‖Δ x‖ / x ≤ ((60 / L) * ∫ u in Set.Ioc (1 : ℝ) x, ‖Δ u‖ / u ^ 2) +
        2 * Real.log r / L + 1000 * Real.log L / L := havg'
    _ ≤ 120 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) +
          240 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) +
          ((120 * C_dy + 120) * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) +
            (240 * C_dy * K_z0 ^ lipAlpha + 45000 * Real.exp 2 + 480) *
              ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) +
          2 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) +
          1000 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := hsum_all
    _ = ((120 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) +
          (120 * C_dy + 120) * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam))) +
          2 * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam))) +
        ((240 * K_z0 ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) +
          (240 * C_dy * K_z0 ^ lipAlpha + 45000 * Real.exp 2 + 480) *
            ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) +
          1000 * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha)) := by ring
    _ ≤ C_lip * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) +
          C_lip * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := add_le_add hlam_part hlog_part
    _ = C_lip * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
          (Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by ring

end Pretentious
