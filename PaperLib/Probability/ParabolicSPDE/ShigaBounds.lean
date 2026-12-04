module

public import PaperLib.Probability.ParabolicSPDE.ShigaDisc

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Uniform Weighted `L^{2p}` Moment Bounds for the Discrete Shiga Scheme

This module proves elementary discrete and integral Jensen inequalities, finite-prefix
integrability and Fubini swap lemmas on `ShigaCoin`, the uniform environmental channel bound,
and the `n`-independent weighted `L^{2p}` moment bounds for `shigaDiscU`, `shigaDiscZ`,
`shigaInterpU`, and `shigaInterpZ` via the discrete weakly-singular Volterra–Gronwall inequality.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Elementary Moment, Jensen, and Finite-Prefix Helpers -/

section MomentHelpers

lemma abs_le_sqrt_of_tsum_sq_le {h : ℕ → ℝ → ℝ} {M_h : ℝ}
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h) (k : ℕ) (y : ℝ) :
    |h k y| ≤ √(max M_h 0) := by
  have hsq : (h k y) ^ 2 ≤ max M_h 0 :=
    ((hh_summ y).le_tsum k fun _ _ ↦ sq_nonneg _).trans ((hh_sum y).trans (le_max_left _ _))
  calc |h k y| = √((h k y) ^ 2) := (sqrt_sq_eq_abs _).symm
    _ ≤ √(max M_h 0) := sqrt_le_sqrt hsq

lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {q : ℕ} (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have hconv := (convexOn_pow q (𝕜 := ℝ)).2 (mem_Ici.2 ha) (mem_Ici.2 hb)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmul : (2 : ℝ) ^ q * (((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ q) ≤
      (2 : ℝ) ^ q * ((1 / 2 : ℝ) * a ^ q + (1 / 2 : ℝ) * b ^ q) :=
    mul_le_mul_of_nonneg_left hconv (by positivity)
  have hlhs : (2 : ℝ) ^ q * (((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ q) = (a + b) ^ q := by
    rw [← mul_pow]; congr 1; ring
  have hrhs : (2 : ℝ) ^ q * ((1 / 2 : ℝ) * a ^ q + (1 / 2 : ℝ) * b ^ q) =
      2 ^ (q - 1) * (a ^ q + b ^ q) := by
    have hpow : (2 : ℝ) ^ q = 2 ^ (q - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]
    rw [hpow]; ring
  linarith

lemma finset_sum_pow_le_sum_pow_mul {ι : Type*} (s : Finset ι) {w a : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℕ} (hp : 1 ≤ p) :
    (∑ i ∈ s, w i * a i) ^ p ≤
      (∑ i ∈ s, w i) ^ (p - 1) * ∑ i ∈ s, w i * (a i) ^ p := by
  set W : ℝ := ∑ i ∈ s, w i
  have hW0 : 0 ≤ W := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hW0 with hW | hWpos
  · have hzero : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).1 hW.symm
    have hs1 : ∑ i ∈ s, w i * a i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_mul]
    have hs2 : ∑ i ∈ s, w i * (a i) ^ p = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_mul]
    rw [hs1, hs2, zero_pow (by omega), mul_zero]
  · have hconv := (convexOn_pow p (𝕜 := ℝ)).map_sum_le (t := s)
      (w := fun i ↦ w i / W) (p := a)
      (fun i hi ↦ div_nonneg (hw i hi) hWpos.le)
      (by rw [← Finset.sum_div, div_self hWpos.ne'])
      (fun i hi ↦ mem_Ici.2 (ha i hi))
    simp only [smul_eq_mul] at hconv
    have h1 : ∑ i ∈ s, w i / W * a i = (∑ i ∈ s, w i * a i) / W := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i ∈ s, w i / W * (a i) ^ p = (∑ i ∈ s, w i * (a i) ^ p) / W := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2, div_pow] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hWpos.le p)
    have hlhs : W ^ p * ((∑ i ∈ s, w i * a i) ^ p / W ^ p) = (∑ i ∈ s, w i * a i) ^ p :=
      mul_div_cancel₀ _ (pow_ne_zero p hWpos.ne')
    have hpow : W ^ p = W ^ (p - 1) * W := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
    have hrhs : W ^ p * ((∑ i ∈ s, w i * (a i) ^ p) / W) =
        W ^ (p - 1) * ∑ i ∈ s, w i * (a i) ^ p := by
      rw [hpow, mul_assoc, mul_div_cancel₀ _ hWpos.ne']
    linarith

lemma integral_mul_pow_le {K g : ℝ → ℝ} (hK0 : ∀ y, 0 ≤ K y) (hg0 : ∀ y, 0 ≤ g y)
    (hK : Integrable K) (hKg : Integrable (fun y ↦ K y * g y)) {p : ℕ} (hp : 1 ≤ p)
    (hKgp : Integrable (fun y ↦ K y * (g y) ^ p)) :
    (∫ y : ℝ, K y * g y) ^ p ≤
      (∫ y : ℝ, K y) ^ (p - 1) * ∫ y : ℝ, K y * (g y) ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hpgt
  · simp
  set I : ℝ := ∫ y : ℝ, K y
  set J : ℝ := ∫ y : ℝ, K y * (g y) ^ p
  have hI0 : 0 ≤ I := integral_nonneg hK0
  have hJ0 : 0 ≤ J := integral_nonneg fun y ↦ mul_nonneg (hK0 y) (pow_nonneg (hg0 y) p)
  rcases eq_or_lt_of_le hI0 with hI | hIpos
  · have hKae : K =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hK0 hK).1 hI.symm
    have hKgae : (fun y ↦ K y * g y) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hKae] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy, zero_mul]
    rw [integral_congr_ae hKgae, integral_zero, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg hI0 _) hJ0
  rcases eq_or_lt_of_le hJ0 with hJ | hJpos
  · have hKgp0 : ∀ y, 0 ≤ K y * (g y) ^ p :=
      fun y ↦ mul_nonneg (hK0 y) (pow_nonneg (hg0 y) p)
    have hKae : (fun y ↦ K y * (g y) ^ p) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hKgp0 hKgp).1 hJ.symm
    have hKgae : (fun y ↦ K y * g y) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hKae] with y hy
      simp only [Pi.zero_apply, mul_eq_zero] at hy
      rcases hy with h1 | h2
      · rw [h1, zero_mul]
      · rw [eq_zero_of_pow_eq_zero h2, mul_zero]
    rw [integral_congr_ae hKgae, integral_zero, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg hI0 _) hJ0
  set r : ℝ := (J / I) ^ ((p : ℝ)⁻¹)
  have hrpos : 0 < r := rpow_pos_of_pos (div_pos hJpos hIpos) _
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  have hrp : r ^ p = J / I := by
    rw [← rpow_natCast, ← rpow_mul (div_pos hJpos hIpos).le,
      inv_mul_cancel₀ hpR.ne', rpow_one]
  have hpt : ∀ y : ℝ, K y * g y ≤
      ((p : ℝ)⁻¹ * r / r ^ p) * (K y * (g y) ^ p) + ((1 - (p : ℝ)⁻¹) * r) * K y := by
    intro y
    have hw1 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hw2 : 0 ≤ 1 - (p : ℝ)⁻¹ := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith [inv_le_one_of_one_le₀ hp1]
    have hyoung := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (pow_nonneg (div_nonneg (hg0 y) hrpos.le) p) zero_le_one (by ring)
    have hgm : ((g y / r) ^ p) ^ ((p : ℝ)⁻¹) * (1 : ℝ) ^ (1 - (p : ℝ)⁻¹) = g y / r := by
      rw [one_rpow, mul_one, ← rpow_natCast, ← rpow_mul (div_nonneg (hg0 y) hrpos.le),
        mul_inv_cancel₀ hpR.ne', rpow_one]
    rw [hgm, mul_one, div_pow] at hyoung
    have hmul := mul_le_mul_of_nonneg_left hyoung (mul_nonneg (hK0 y) hrpos.le)
    have hlhs : K y * r * (g y / r) = K y * g y := by field_simp [hrpos.ne']
    have hrhs : K y * r * ((p : ℝ)⁻¹ * ((g y) ^ p / r ^ p) + (1 - (p : ℝ)⁻¹)) =
        ((p : ℝ)⁻¹ * r / r ^ p) * (K y * (g y) ^ p) +
          ((1 - (p : ℝ)⁻¹) * r) * K y := by ring
    linarith
  have hint_le : ∫ y : ℝ, K y * g y ≤ r * I := by
    have hrhs_int : Integrable (fun y : ℝ ↦
        ((p : ℝ)⁻¹ * r / r ^ p) * (K y * (g y) ^ p) + ((1 - (p : ℝ)⁻¹) * r) * K y) :=
      (hKgp.const_mul _).add (hK.const_mul _)
    calc ∫ y : ℝ, K y * g y
        ≤ ∫ y : ℝ, (((p : ℝ)⁻¹ * r / r ^ p) * (K y * (g y) ^ p) +
            ((1 - (p : ℝ)⁻¹) * r) * K y) := integral_mono hKg hrhs_int hpt
      _ = ((p : ℝ)⁻¹ * r / r ^ p) * J + ((1 - (p : ℝ)⁻¹) * r) * I := by
          rw [integral_add (hKgp.const_mul _) (hK.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = r * I := by rw [hrp]; field_simp [hIpos.ne', hJpos.ne']; ring
  have hint_nn : 0 ≤ ∫ y : ℝ, K y * g y :=
    integral_nonneg fun y ↦ mul_nonneg (hK0 y) (hg0 y)
  calc (∫ y : ℝ, K y * g y) ^ p ≤ (r * I) ^ p := pow_le_pow_left₀ hint_nn hint_le p
    _ = r ^ p * I ^ p := mul_pow r I p
    _ = (J / I) * (I ^ (p - 1) * I) := by
        rw [hrp]; congr 1; conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
    _ = I ^ (p - 1) * J := by field_simp [hIpos.ne']

lemma sum_sq_integral_mul_env_le {W U : ℝ → ℝ} {h : ℕ → ℝ → ℝ} {M_h : ℝ}
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    (hW : Integrable (fun y ↦ |W y|))
    (hWU2 : Integrable (fun y ↦ |W y| * (U y) ^ 2))
    {L : ℕ} (hWUh1 : ∀ k < L, Integrable (fun y ↦ |W y| * |U y * h k y|))
    (hWUh2 : ∀ k < L, Integrable (fun y ↦ |W y| * (U y * h k y) ^ 2)) :
    ∑ k ∈ range L, (∫ y : ℝ, W y * (U y * h k y)) ^ 2 ≤
      max M_h 0 * (∫ y : ℝ, |W y|) * ∫ y : ℝ, |W y| * (U y) ^ 2 := by
  have hterm : ∀ k ∈ range L, (∫ y : ℝ, W y * (U y * h k y)) ^ 2 ≤
      (∫ y : ℝ, |W y|) * ∫ y : ℝ, |W y| * (U y * h k y) ^ 2 := by
    intro k hk
    have hklt : k < L := Finset.mem_range.1 hk
    have h1 : |∫ y : ℝ, W y * (U y * h k y)| ≤ ∫ y : ℝ, |W y| * |U y * h k y| := by
      have habs := abs_integral_le_integral_abs (μ := volume)
        (f := fun y : ℝ ↦ W y * (U y * h k y))
      simpa only [abs_mul] using habs
    have h2 : (∫ y : ℝ, W y * (U y * h k y)) ^ 2 ≤
        (∫ y : ℝ, |W y| * |U y * h k y|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (∫ y : ℝ, |W y| * |U y * h k y|) ^ 2 ≤
        (∫ y : ℝ, |W y|) * ∫ y : ℝ, |W y| * |U y * h k y| ^ 2 := by
      have hj := integral_mul_pow_le (K := fun y ↦ |W y|) (g := fun y ↦ |U y * h k y|)
        (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) hW (hWUh1 k hklt) (p := 2) (by norm_num)
        (by simpa only [sq_abs] using hWUh2 k hklt)
      simpa only [Nat.reduceSub, pow_one] using hj
    refine h2.trans ?_
    simpa only [sq_abs] using h3
  have hsum_le : ∑ k ∈ range L, (∫ y : ℝ, W y * (U y * h k y)) ^ 2 ≤
      (∫ y : ℝ, |W y|) * ∑ k ∈ range L, ∫ y : ℝ, |W y| * (U y * h k y) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hswap : ∑ k ∈ range L, ∫ y : ℝ, |W y| * (U y * h k y) ^ 2 =
      ∫ y : ℝ, ∑ k ∈ range L, |W y| * (U y * h k y) ^ 2 :=
    (integral_finsetSum (range L) fun k hk ↦ hWUh2 k (Finset.mem_range.1 hk)).symm
  have hint_mono : ∫ y : ℝ, (∑ k ∈ range L, |W y| * (U y * h k y) ^ 2) ≤
      max M_h 0 * ∫ y : ℝ, |W y| * (U y) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono
      (integrable_finsetSum (range L) fun k hk ↦ hWUh2 k (Finset.mem_range.1 hk))
      (hWU2.const_mul _) fun y ↦ ?_
    have heq : ∑ k ∈ range L, |W y| * (U y * h k y) ^ 2 =
        (|W y| * (U y) ^ 2) * ∑ k ∈ range L, (h k y) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]
    have htsum : ∑ k ∈ range L, (h k y) ^ 2 ≤ max M_h 0 :=
      ((hh_summ y).sum_le_tsum (range L) fun _ _ ↦ sq_nonneg _).trans
        ((hh_sum y).trans (le_max_left _ _))
    have hnn : 0 ≤ |W y| * (U y) ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
    calc (|W y| * (U y) ^ 2) * ∑ k ∈ range L, (h k y) ^ 2
        ≤ (|W y| * (U y) ^ 2) * max M_h 0 := mul_le_mul_of_nonneg_left htsum hnn
      _ = max M_h 0 * (|W y| * (U y) ^ 2) := mul_comm _ _
  calc ∑ k ∈ range L, (∫ y : ℝ, W y * (U y * h k y)) ^ 2
      ≤ (∫ y : ℝ, |W y|) * ∫ y : ℝ, ∑ k ∈ range L, |W y| * (U y * h k y) ^ 2 := by
        rwa [← hswap]
    _ ≤ (∫ y : ℝ, |W y|) * (max M_h 0 * ∫ y : ℝ, |W y| * (U y) ^ 2) :=
        mul_le_mul_of_nonneg_left hint_mono (integral_nonneg fun _ ↦ abs_nonneg _)
    _ = max M_h 0 * (∫ y : ℝ, |W y|) * ∫ y : ℝ, |W y| * (U y) ^ 2 := by ring

lemma exists_abs_le_comp_shigaCoinPrefix (K r : ℕ) (F : (Fin r → Bool) → ℝ) :
    ∃ C : ℝ, ∀ ω : ShigaCoin, |F (shigaCoinPrefix K r ω)| ≤ C := by
  refine ⟨∑ v : Fin r → Bool, |F v|, fun ω ↦ ?_⟩
  exact Finset.single_le_sum (f := fun v ↦ |F v|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

lemma integrable_comp_shigaCoinPrefix (K r : ℕ) (F : (Fin r → Bool) → ℝ) :
    Integrable (fun ω ↦ F (shigaCoinPrefix K r ω)) shigaCoinMeasure := by
  obtain ⟨C, hC⟩ := exists_abs_le_comp_shigaCoinPrefix K r F
  refine Integrable.of_bound ?_ C (Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using hC ω)
  exact ((measurable_of_countable F).comp (measurable_shigaCoinPrefix K r)).aestronglyMeasurable

lemma integral_comp_shigaCoinPrefix (K r : ℕ) (F : (Fin r → Bool) → ℝ) :
    ∫ ω, F (shigaCoinPrefix K r ω) ∂shigaCoinMeasure =
      ∑ v : Fin r → Bool,
        (shigaCoinMeasure (shigaCoinPrefix K r ⁻¹' {v})).toReal * F v := by
  have hfun : (fun ω : ShigaCoin ↦ F (shigaCoinPrefix K r ω)) =
      fun ω ↦ ∑ v : Fin r → Bool,
        (shigaCoinPrefix K r ⁻¹' {v}).indicator (fun _ ↦ F v) ω := by
    ext ω
    symm
    rw [Finset.sum_eq_single_of_mem (shigaCoinPrefix K r ω) (Finset.mem_univ _)]
    · simp
    · intro v _ hv
      rw [Set.indicator_of_notMem]
      simp [hv.symm]
  rw [hfun, integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hmeas : MeasurableSet (shigaCoinPrefix K r ⁻¹' {v}) :=
      (measurable_shigaCoinPrefix K r) (measurableSet_singleton v)
    rw [integral_indicator_const _ hmeas, smul_eq_mul, Measure.real]
  · intro v _
    have hmeas : MeasurableSet (shigaCoinPrefix K r ⁻¹' {v}) :=
      (measurable_shigaCoinPrefix K r) (measurableSet_singleton v)
    exact (integrable_const (F v)).indicator hmeas

lemma integral_shigaCoin_integral_swap (K r : ℕ) (G : (Fin r → Bool) → ℝ → ℝ)
    (hG : ∀ v, Integrable (G v) volume) :
    ∫ ω, (∫ y : ℝ, G (shigaCoinPrefix K r ω) y) ∂shigaCoinMeasure =
      ∫ y : ℝ, (∫ ω, G (shigaCoinPrefix K r ω) y ∂shigaCoinMeasure) := by
  rw [integral_comp_shigaCoinPrefix K r (fun v ↦ ∫ y : ℝ, G v y)]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ fun v _ ↦ (hG v).const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  exact (integral_comp_shigaCoinPrefix K r (fun v ↦ G v y)).symm

lemma shigaDiscU_factors_prefix_le (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) {j m : ℕ} (hjm : j ≤ m) :
    ∃ Φ : (Fin (m * (2 * (n + 1))) → Bool) → ℝ → ℝ,
      ∀ ω x, shigaDiscU γ u₀ b h M_h n j ω x =
        Φ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω) x := by
  obtain ⟨Φj, hΦj⟩ := shigaDiscU_factors_prefix γ u₀ b h M_h n j
  have hjle : j * (2 * (n + 1)) ≤ m * (2 * (n + 1)) := Nat.mul_le_mul_right _ hjm
  refine ⟨fun v ↦ Φj (fun i ↦ v ⟨i.1, lt_of_lt_of_le i.2 hjle⟩), fun ω x ↦ ?_⟩
  exact hΦj ω x

lemma exists_abs_le_comp_shigaDiscU (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n m : ℕ) (F : (ℝ → ℝ) → ℝ) :
    ∃ C : ℝ, ∀ ω : ShigaCoin, |F (shigaDiscU γ u₀ b h M_h n m ω)| ≤ C := by
  obtain ⟨Φ, hΦ⟩ := shigaDiscU_factors_prefix γ u₀ b h M_h n m
  obtain ⟨C, hC⟩ := exists_abs_le_comp_shigaCoinPrefix (n + 1) (m * (2 * (n + 1)))
    (fun v ↦ F (Φ v))
  refine ⟨C, fun ω ↦ ?_⟩
  have heq : shigaDiscU γ u₀ b h M_h n m ω =
      Φ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω) := funext (hΦ ω)
  rw [heq]
  exact hC ω

lemma integrable_comp_shigaDiscU (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n m : ℕ) (F : (ℝ → ℝ) → ℝ) :
    Integrable (fun ω ↦ F (shigaDiscU γ u₀ b h M_h n m ω)) shigaCoinMeasure := by
  obtain ⟨Φ, hΦ⟩ := shigaDiscU_factors_prefix γ u₀ b h M_h n m
  have heq : (fun ω ↦ F (shigaDiscU γ u₀ b h M_h n m ω)) =
      fun ω ↦ F (Φ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω)) := by
    ext ω; congr 1; exact funext (hΦ ω)
  rw [heq]
  exact integrable_comp_shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) (fun v ↦ F (Φ v))

lemma integrable_comp_shigaDiscU_pair (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n j₁ j₂ : ℕ) (F : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) :
    Integrable (fun ω ↦ F (shigaDiscU γ u₀ b h M_h n j₁ ω)
      (shigaDiscU γ u₀ b h M_h n j₂ ω)) shigaCoinMeasure := by
  set m : ℕ := max j₁ j₂
  obtain ⟨Φ₁, hΦ₁⟩ := shigaDiscU_factors_prefix_le γ u₀ b h M_h n (le_max_left j₁ j₂)
  obtain ⟨Φ₂, hΦ₂⟩ := shigaDiscU_factors_prefix_le γ u₀ b h M_h n (le_max_right j₁ j₂)
  have heq : (fun ω ↦ F (shigaDiscU γ u₀ b h M_h n j₁ ω)
        (shigaDiscU γ u₀ b h M_h n j₂ ω)) =
      fun ω ↦ F (Φ₁ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω))
        (Φ₂ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω)) := by
    ext ω; congr 1 <;> [exact funext (hΦ₁ ω); exact funext (hΦ₂ ω)]
  rw [heq]
  exact integrable_comp_shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) (fun v ↦ F (Φ₁ v) (Φ₂ v))

lemma integrable_pow_finset_sum_comp_shigaDiscU (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n m q : ℕ) (F : ℕ → (ℝ → ℝ) → ℝ) :
    Integrable (fun ω ↦
      (∑ j ∈ range m, F j (shigaDiscU γ u₀ b h M_h n j ω)) ^ q) shigaCoinMeasure := by
  have hfac : ∀ j ∈ range m, ∃ Ψ : (Fin (m * (2 * (n + 1))) → Bool) → ℝ,
      ∀ ω, F j (shigaDiscU γ u₀ b h M_h n j ω) =
        Ψ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω) := by
    intro j hj
    obtain ⟨Φj, hΦj⟩ := shigaDiscU_factors_prefix_le γ u₀ b h M_h n (Finset.mem_range.1 hj).le
    refine ⟨fun v ↦ F j (Φj v), fun ω ↦ ?_⟩
    congr 1; exact funext (hΦj ω)
  choose Ψ hΨ using hfac
  have heq : (fun ω ↦ (∑ j ∈ range m, F j (shigaDiscU γ u₀ b h M_h n j ω)) ^ q) =
      fun ω ↦ (∑ j ∈ (range m).attach,
        Ψ j.1 j.2 (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω)) ^ q := by
    ext ω; congr 1; rw [← Finset.sum_attach (range m)]
    exact Finset.sum_congr rfl fun j _ ↦ hΨ j.1 j.2 ω
  rw [heq]
  exact integrable_comp_shigaCoinPrefix (n + 1) (m * (2 * (n + 1)))
    (fun v ↦ (∑ j ∈ (range m).attach, Ψ j.1 j.2 v) ^ q)

lemma integrable_mul_shigaDiscU_pow (γ : ℝ) {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n m q : ℕ) (ω : ShigaCoin)
    {W : ℝ → ℝ} (hW : Integrable W volume) :
    Integrable (fun y : ℝ ↦ W y * (shigaDiscU γ u₀ b h M_h n m ω y) ^ q) volume := by
  obtain ⟨M₀, _, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  have hM₀' : ∀ y, shigaInitCutoff u₀ n y ≤ M₀ := fun y ↦ (le_abs_self _).trans (hM₀ y)
  have hU_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω
  have hU_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n m ω
  have hU_le := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' m ω
  refine Integrable.mono' (hW.norm.const_mul (((3 / 2 : ℝ) ^ m * M₀) ^ q)) ?_ ?_
  · exact hW.aestronglyMeasurable.mul (hU_cont.pow q).aestronglyMeasurable
  · refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hU_nn y) q)]
    calc |W y| * (shigaDiscU γ u₀ b h M_h n m ω y) ^ q
        ≤ |W y| * ((3 / 2 : ℝ) ^ m * M₀) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hU_nn y) (hU_le y) q) (abs_nonneg _)
      _ = ((3 / 2 : ℝ) ^ m * M₀) ^ q * |W y| := mul_comm _ _

lemma aestronglyMeasurable_integral_shigaDiscU_pow {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n m q : ℕ) :
    AEStronglyMeasurable
      (fun y : ℝ ↦ ∫ ω, (shigaDiscU γ u₀ b h M_h n m ω y) ^ q ∂shigaCoinMeasure) volume := by
  obtain ⟨Φ, hΦ⟩ := shigaDiscU_factors_prefix γ u₀ b h M_h n m
  have hE_eq : (fun y : ℝ ↦
      ∫ ω, (shigaDiscU γ u₀ b h M_h n m ω y) ^ q ∂shigaCoinMeasure) =
      fun y ↦ ∑ v : Fin (m * (2 * (n + 1))) → Bool,
        (shigaCoinMeasure (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ⁻¹' {v})).toReal *
          (Φ v y) ^ q := by
    ext y
    have h1 : (fun ω ↦ (shigaDiscU γ u₀ b h M_h n m ω y) ^ q) =
        fun ω ↦ (Φ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω) y) ^ q := by
      ext ω; rw [hΦ ω y]
    rw [h1, integral_comp_shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) (fun v ↦ (Φ v y) ^ q)]
  rw [hE_eq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun v _ ↦ ?_
  obtain ⟨ωv, hωv⟩ := shigaCoinPrefix_surjective (n + 1) (m * (2 * (n + 1))) v
  have hΦeq : Φ v = shigaDiscU γ u₀ b h M_h n m ωv := by
    ext y; rw [← hωv]; exact (hΦ ωv y).symm
  rw [hΦeq]
  exact ((continuous_shigaDiscU hu₀_cont hu₀_nn b hh_meas hh_bdd n m ωv).pow
    q).aestronglyMeasurable.const_mul _

lemma integral_shigaDiscU_pow_swap {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n m q : ℕ)
    {W : ℝ → ℝ} (hW : Integrable W volume) :
    ∫ ω, (∫ y : ℝ, W y * (shigaDiscU γ u₀ b h M_h n m ω y) ^ q) ∂shigaCoinMeasure =
      ∫ y : ℝ, W y * (∫ ω, (shigaDiscU γ u₀ b h M_h n m ω y) ^ q ∂shigaCoinMeasure) := by
  obtain ⟨Φ, hΦ⟩ := shigaDiscU_factors_prefix γ u₀ b h M_h n m
  have hG_int : ∀ v, Integrable (fun y : ℝ ↦ W y * (Φ v y) ^ q) volume := by
    intro v
    obtain ⟨ωv, hωv⟩ := shigaCoinPrefix_surjective (n + 1) (m * (2 * (n + 1))) v
    have hΦeq : Φ v = shigaDiscU γ u₀ b h M_h n m ωv := by
      ext y; rw [← hωv]; exact (hΦ ωv y).symm
    rw [hΦeq]
    exact integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n m q ωv hW
  have h1 : (fun ω ↦ ∫ y : ℝ, W y * (shigaDiscU γ u₀ b h M_h n m ω y) ^ q) =
      fun ω ↦ ∫ y : ℝ, W y * (Φ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω) y) ^ q := by
    ext ω; congr 1; ext y; rw [hΦ ω y]
  rw [h1, integral_shigaCoin_integral_swap _ _ _ hG_int]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have h2 : (fun ω ↦ W y * (Φ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω) y) ^ q) =
      fun ω ↦ W y * (shigaDiscU γ u₀ b h M_h n m ω y) ^ q := by
    ext ω; rw [hΦ ω y]
  rw [h2, integral_const_mul]

lemma sum_range_step_rpow_neg_le {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ : 0 < δ) (m : ℕ) :
    ∑ j ∈ range m, δ * (((m - j : ℕ) : ℝ) * δ) ^ (-α) ≤
      ((m : ℝ) * δ) ^ (1 - α) / (1 - α) := by
  have hbij : ∑ j ∈ range m, δ * (((m - j : ℕ) : ℝ) * δ) ^ (-α) =
      ∑ r ∈ Finset.Icc 1 m, δ * ((r : ℝ) * δ) ^ (-α) := by
    refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hjlt : j < m := Finset.mem_range.1 hj
      exact Finset.mem_Icc.2 ⟨by omega, Nat.sub_le m j⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < m := Finset.mem_range.1 hj₁
      have h2 : j₂ < m := Finset.mem_range.1 hj₂
      omega
    · intro r hr
      rcases Finset.mem_Icc.1 hr with ⟨hr1, hrm⟩
      exact ⟨m - r, Finset.mem_range.2 (by omega), by omega⟩
    · intro j _; rfl
  rw [hbij]
  exact sum_step_rpow_neg_le hα0 hα1 hδ m

lemma sum_range_step_div_sqrt_le {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∑ j ∈ range m, δ / √(((m - j : ℕ) : ℝ) * δ) ≤ 2 * √((m : ℝ) * δ) := by
  have heq : ∑ j ∈ range m, δ / √(((m - j : ℕ) : ℝ) * δ) =
      ∑ j ∈ range m, δ * (((m - j : ℕ) : ℝ) * δ) ^ (-(1 / 2 : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv, rpow_neg (by positivity), ← sqrt_eq_rpow]
  rw [heq]
  have hle := sum_range_step_rpow_neg_le (α := 1 / 2) (by norm_num) (by norm_num) hδ m
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12, ← sqrt_eq_rpow] at hle
  linarith

end MomentHelpers

/-! ### Section 2: Uniform Weighted `L^{2p}` Moment Bounds via Volterra–Gronwall -/

section UniformMoments

private lemma integral_heatKernel_sq_le_inv_sqrt {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    ∫ y : ℝ, heatKernel τ (x - y) ^ 2 ≤ 1 / √τ := by
  have hfun : (fun y : ℝ ↦ heatKernel τ (x - y) ^ 2) =
      fun y : ℝ ↦ (1 / √(8 * π * τ)) * heatKernel (τ / 2) (x - y) := by
    ext y; exact heatKernel1D_sq hτ (x - y)
  rw [hfun, integral_const_mul,
    integral_sub_left_eq_self (heatKernel (τ / 2) : ℝ → ℝ) (μ := volume) x,
    integral_heatKernel (E := ℝ) (half_pos hτ), mul_one]
  have h8pi : 1 ≤ 8 * π := by linarith [Real.two_le_pi]
  exact one_div_le_one_div_of_le (sqrt_pos.2 hτ) (sqrt_le_sqrt (by nlinarith))

/-- Uniform weighted `L^{2p}` moment bound for the discrete scheme `shigaDiscU`, completely
independent of the discretization level `n`. -/
theorem shigaDiscU_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    {lam C₀ : ℝ} (hlam : 0 < lam) (hC₀0 : 0 ≤ C₀)
    (hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp (lam * |x|))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    (T : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_mom : ℝ, 0 ≤ C_mom ∧
      ∀ n : ℕ, ∀ m ≤ T * shigaStepsPerUnit b M_h n, ∀ x : ℝ,
        ∫ ω, (shigaDiscU γ u₀ b h M_h n m ω x) ^ (2 * p) ∂shigaCoinMeasure ≤
          C_mom * exp (2 * (p : ℝ) * lam * |x|) := by
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1 : γ ≤ 1 := hγ₂.le
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  set a : ℝ := 2 * (p : ℝ) * lam
  have ha0 : 0 ≤ a := by positivity
  set M_h' : ℝ := max M_h 0
  have hMh'0 : 0 ≤ M_h' := le_max_right _ _
  set C_bdg : ℝ := rademacherBdgConst p
  have hCbdg0 : 0 ≤ C_bdg := (rademacherBdgConst_pos p).le
  set K_A : ℝ := (2 * √(T : ℝ)) ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) *
    (2 * exp (a ^ 2 * (T : ℝ) / 2))
  set K_B : ℝ := (T : ℝ) ^ (p - 1) * M_h' ^ p * (2 * exp (a ^ 2 * (T : ℝ))) * √(T : ℝ)
  set C_init : ℝ := (2 * C₀ * exp (lam ^ 2 * (T : ℝ))) ^ (2 * p)
  set A_tot : ℝ := (2 : ℝ) ^ (2 * p - 1) *
    (C_init + C_bdg * (2 : ℝ) ^ (p - 1) * (K_A * (2 * √(T : ℝ))))
  set B_tot : ℝ := (2 : ℝ) ^ (2 * p - 1) * (C_bdg * (2 : ℝ) ^ (p - 1) * (K_A + K_B))
  have hAtot0 : 0 ≤ A_tot := by positivity
  have hBtot0 : 0 ≤ B_tot := by positivity
  refine ⟨2 * A_tot * exp (4 * π * B_tot ^ 2 * (T : ℝ)), by positivity, fun n ↦ ?_⟩
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  have hM₀' : ∀ y, shigaInitCutoff u₀ n y ≤ M₀ := fun y ↦ (le_abs_self _).trans (hM₀ y)
  set N : ℕ := shigaStepsPerUnit b M_h n
  have hNpos : 1 ≤ N := shigaStepsPerUnit_pos b M_h n
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδeq : δ = 1 / (N : ℝ) := rfl
  let Φ : ℕ → ℝ := fun k ↦
    ⨆ x : ℝ, exp (-a * |x|) *
      ∫ ω, (shigaDiscU γ u₀ b h M_h n k ω x) ^ (2 * p) ∂shigaCoinMeasure
  have hΦ_bdd : ∀ k : ℕ, BddAbove (Set.range fun x : ℝ ↦
      exp (-a * |x|) *
        ∫ ω, (shigaDiscU γ u₀ b h M_h n k ω x) ^ (2 * p) ∂shigaCoinMeasure) := by
    intro k
    refine ⟨((3 / 2 : ℝ) ^ k * M₀) ^ (2 * p), ?_⟩
    rintro _ ⟨x, rfl⟩
    have hexp1 : exp (-a * |x|) ≤ 1 := exp_le_one_iff.2 (by nlinarith [abs_nonneg x])
    have hint_le : ∫ ω, (shigaDiscU γ u₀ b h M_h n k ω x) ^ (2 * p) ∂shigaCoinMeasure ≤
        ((3 / 2 : ℝ) ^ k * M₀) ^ (2 * p) := by
      calc ∫ ω, (shigaDiscU γ u₀ b h M_h n k ω x) ^ (2 * p) ∂shigaCoinMeasure
          ≤ ∫ _ω, ((3 / 2 : ℝ) ^ k * M₀) ^ (2 * p) ∂shigaCoinMeasure := by
            refine integral_mono
              (integrable_comp_shigaDiscU γ u₀ b h M_h n k (fun f ↦ (f x) ^ (2 * p)))
              (integrable_const _) fun ω ↦ ?_
            exact pow_le_pow_left₀
              (shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n k ω x)
              (shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' k ω x) (2 * p)
        _ = ((3 / 2 : ℝ) ^ k * M₀) ^ (2 * p) := by simp
    have hint_nn :
        0 ≤ ∫ ω, (shigaDiscU γ u₀ b h M_h n k ω x) ^ (2 * p) ∂shigaCoinMeasure :=
      integral_nonneg fun ω ↦ pow_nonneg (shigaDiscU_nonneg hu₀_nn b hh_bdd n k ω x) _
    calc exp (-a * |x|) *
            ∫ ω, (shigaDiscU γ u₀ b h M_h n k ω x) ^ (2 * p) ∂shigaCoinMeasure
        ≤ 1 * ((3 / 2 : ℝ) ^ k * M₀) ^ (2 * p) :=
          mul_le_mul hexp1 hint_le hint_nn zero_le_one
      _ = ((3 / 2 : ℝ) ^ k * M₀) ^ (2 * p) := one_mul _
  have hΦ_nn : ∀ k : ℕ, 0 ≤ Φ k := fun k ↦ by
    have h0 : 0 ≤ exp (-a * |(0 : ℝ)|) *
        ∫ ω, (shigaDiscU γ u₀ b h M_h n k ω 0) ^ (2 * p) ∂shigaCoinMeasure :=
      mul_nonneg (exp_pos _).le (integral_nonneg fun ω ↦
        pow_nonneg (shigaDiscU_nonneg hu₀_nn b hh_bdd n k ω 0) _)
    exact h0.trans (le_ciSup (hΦ_bdd k) (0 : ℝ))
  have hΦ_spec : ∀ k : ℕ, ∀ y : ℝ,
      ∫ ω, (shigaDiscU γ u₀ b h M_h n k ω y) ^ (2 * p) ∂shigaCoinMeasure ≤
        Φ k * exp (a * |y|) := fun k y ↦ by
    have hle := le_ciSup (hΦ_bdd k) y
    have hmul := mul_le_mul_of_nonneg_left hle (exp_pos (a * |y|)).le
    have hcancel : exp (a * |y|) * (exp (-a * |y|) *
        ∫ ω, (shigaDiscU γ u₀ b h M_h n k ω y) ^ (2 * p) ∂shigaCoinMeasure) =
        ∫ ω, (shigaDiscU γ u₀ b h M_h n k ω y) ^ (2 * p) ∂shigaCoinMeasure := by
      rw [← mul_assoc, ← exp_add, show a * |y| + -a * |y| = 0 by ring, exp_zero, one_mul]
    linarith [mul_comm (exp (a * |y|)) (Φ k)]
  have hrec : ∀ m ≤ T * N, 0 ≤ Φ m ∧
      Φ m ≤ A_tot + B_tot * ∑ j ∈ range m,
        (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j := by
    intro m hm
    refine ⟨hΦ_nn m, ciSup_le fun x ↦ ?_⟩
    have hmδ : (m : ℝ) * δ ≤ (T : ℝ) := by
      rw [hδeq, mul_one_div, div_le_iff₀ hNposR]
      exact_mod_cast hm
    have hU_split : ∫ ω, (shigaDiscU γ u₀ b h M_h n m ω x) ^ (2 * p) ∂shigaCoinMeasure ≤
        (2 : ℝ) ^ (2 * p - 1) *
          (|shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| ^ (2 * p) +
            ∫ ω, (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p) ∂shigaCoinMeasure) := by
      have hZ_int : Integrable
          (fun ω ↦ (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p)) shigaCoinMeasure := by
        have hsub : (fun ω ↦ (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p)) =
            fun ω ↦ (shigaDiscU γ u₀ b h M_h n m ω x -
              shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x) ^ (2 * p) := by
          ext ω; congr 1
          linarith [shigaDiscU_eq_heatFlow_add_discZ (γ := γ)
            hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω x]
        rw [hsub]
        exact integrable_comp_shigaDiscU γ u₀ b h M_h n m
          (fun f ↦ (f x - shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x) ^ (2 * p))
      have hrhs_int : Integrable (fun ω ↦ (2 : ℝ) ^ (2 * p - 1) *
          (|shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| ^ (2 * p) +
            (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p))) shigaCoinMeasure :=
        ((integrable_const _).add hZ_int).const_mul _
      calc ∫ ω, (shigaDiscU γ u₀ b h M_h n m ω x) ^ (2 * p) ∂shigaCoinMeasure
          ≤ ∫ ω, (2 : ℝ) ^ (2 * p - 1) *
              (|shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| ^ (2 * p) +
                (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p)) ∂shigaCoinMeasure := by
            refine integral_mono
              (integrable_comp_shigaDiscU γ u₀ b h M_h n m (fun f ↦ (f x) ^ (2 * p)))
              hrhs_int fun ω ↦ ?_
            have hduh := shigaDiscU_eq_heatFlow_add_discZ (γ := γ)
              hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω x
            have hU_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n m ω x
            have hle : shigaDiscU γ u₀ b h M_h n m ω x ≤
                |shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| +
                  |shigaDiscZ γ u₀ b h M_h n m ω x| := by
              rw [hduh]; exact (le_abs_self _).trans (abs_add_le _ _)
            have hpow := (pow_le_pow_left₀ hU_nn hle (2 * p)).trans
              (add_pow_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) (by omega))
            have heven : |shigaDiscZ γ u₀ b h M_h n m ω x| ^ (2 * p) =
                (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p) := by
              rw [pow_mul, sq_abs, ← pow_mul]
            rwa [heven] at hpow
        _ = (2 : ℝ) ^ (2 * p - 1) *
              (|shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| ^ (2 * p) +
                ∫ ω, (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p) ∂shigaCoinMeasure) := by
            rw [integral_const_mul, integral_add (integrable_const _) hZ_int, integral_const]
            simp
    have hinit_le : |shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| ^ (2 * p) ≤
        C_init * exp (a * |x|) := by
      have hcut_exp : ∀ y, |shigaInitCutoff u₀ n y| ≤ C₀ * exp (lam * |y|) := fun y ↦ by
        rw [abs_of_nonneg (shigaInitCutoff_nonneg hu₀_nn n y)]
        exact (shigaInitCutoff_le hu₀_nn n y).trans ((le_abs_self _).trans (hu₀_exp y))
      have hf := abs_shigaHeatFlow_le_of_exp_bound (t := (m : ℝ) * δ) (by positivity)
        (continuous_shigaInitCutoff hu₀_cont n).aestronglyMeasurable hlam.le hC₀0 hcut_exp x
      have hfT : |shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| ≤
          (2 * C₀ * exp (lam ^ 2 * (T : ℝ))) * exp (lam * |x|) :=
        hf.trans (by gcongr)
      calc |shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| ^ (2 * p)
          ≤ ((2 * C₀ * exp (lam ^ 2 * (T : ℝ))) * exp (lam * |x|)) ^ (2 * p) :=
            pow_le_pow_left₀ (abs_nonneg _) hfT (2 * p)
        _ = C_init * exp (a * |x|) := by
            rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; simp only [a]; ring
    -- Bound the stochastic convolution term via Rademacher BDG
    let FA : ℕ → ℕ → (ℝ → ℝ) → ℝ := fun j k f ↦
      √δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) *
        (shigaSigma γ (n + 1 : ℝ) (f y) * shigaBasisClamp b n k y)
    let FB : ℕ → ℕ → (ℝ → ℝ) → ℝ := fun j k f ↦
      √δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) * (f y * h k y)
    let A : ℕ → ℕ → ShigaCoin → ℝ := fun j k ω ↦ FA j k (shigaDiscU γ u₀ b h M_h n j ω)
    let B : ℕ → ℕ → ShigaCoin → ℝ := fun j k ω ↦ FB j k (shigaDiscU γ u₀ b h M_h n j ω)
    have hZ_bdg : ∫ ω, (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p) ∂shigaCoinMeasure ≤
        C_bdg * ∫ ω, (∑ j ∈ range m, (∑ k ∈ range (n + 1), (A j k ω) ^ 2 +
          ∑ k ∈ range (n + 1), (B j k ω) ^ 2)) ^ p ∂shigaCoinMeasure := by
      have heq : (fun ω ↦ (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p)) =
          fun ω ↦ (∑ j ∈ range m, (∑ k ∈ range (n + 1), A j k ω * shigaXi j k ω +
            ∑ k ∈ range (n + 1), B j k ω * shigaEta j k ω)) ^ (2 * p) := by
        ext ω; congr 1
        exact shigaDiscZ_eq_double_sum hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω x
      rw [heq]
      exact rademacher_bdg_double_sum (K := n + 1) (Nat.succ_pos n) m A B
        (fun j _ k _ ↦ stronglyMeasurable_comp_shigaDiscU γ u₀ b h M_h n j (FA j k))
        (fun j _ k _ ↦ stronglyMeasurable_comp_shigaDiscU γ u₀ b h M_h n j (FB j k))
        (fun j _ k _ ↦ exists_abs_le_comp_shigaDiscU γ u₀ b h M_h n j (FA j k))
        (fun j _ k _ ↦ exists_abs_le_comp_shigaDiscU γ u₀ b h M_h n j (FB j k)) hp
    -- Pointwise channel bounds for each j < m
    let FIA : ℕ → (ℝ → ℝ) → ℝ := fun j f ↦
      6 * δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) ^ 2 * (1 + (f y) ^ 2)
    let FIB : ℕ → (ℝ → ℝ) → ℝ := fun j f ↦
      M_h' * δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) * (f y) ^ 2
    let I_A : ℕ → ShigaCoin → ℝ := fun j ω ↦ FIA j (shigaDiscU γ u₀ b h M_h n j ω)
    let I_B : ℕ → ShigaCoin → ℝ := fun j ω ↦ FIB j (shigaDiscU γ u₀ b h M_h n j ω)
    have hchA : ∀ j ∈ range m, ∀ ω,
        ∑ k ∈ range (n + 1), (A j k ω) ^ 2 ≤ I_A j ω := by
      intro j hj ω
      have hjlt : j < m := Finset.mem_range.1 hj
      set τ : ℝ := ((m - j : ℕ) : ℝ) * δ
      have hτpos : 0 < τ :=
        mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hjlt)) hδpos
      have hUj_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
      have hUj_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω
      have hUj_le := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' j ω
      set B_j : ℝ := (3 / 2 : ℝ) ^ j * M₀
      have hK2_int : Integrable (fun y : ℝ ↦ heatKernel τ (x - y) ^ 2) volume := by
        simpa using integrable_heatKernel_sq_mul_exp_abs hτpos 0 x
      let f : ℝ → ℝ := fun y ↦ heatKernel τ (x - y) *
        shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y)
      have hf_meas : AEStronglyMeasurable f volume :=
        ((contDiff_heatKernel τ (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          ((measurable_shigaSigma γ _).comp hUj_cont.measurable).aestronglyMeasurable
      have hf_memLp : MemLp f 2 volume := by
        rw [memLp_two_iff_integrable_sq hf_meas]
        refine Integrable.mono' (hK2_int.const_mul (((n + 1 : ℝ) * B_j) ^ 2))
          (hf_meas.pow 2) (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simp only [f]
        have hsig_nn := shigaSigma_nonneg (γ := γ) (u := shigaDiscU γ u₀ b h M_h n j ω y)
          (show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity)
        have hsig_le : shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) ≤
            (n + 1 : ℝ) * B_j :=
          (shigaSigma_le_mul (hUj_nn y)).trans
            (mul_le_mul_of_nonneg_left (hUj_le y) (by positivity))
        rw [mul_pow, mul_comm (((n + 1 : ℝ) * B_j) ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsig_nn hsig_le 2) (sq_nonneg _)
      have hsum_eq : ∑ k ∈ range (n + 1), (A j k ω) ^ 2 =
          δ * ∑ k ∈ range (n + 1), (∫ y : ℝ, f y * shigaBasisClamp b n k y) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [A, FA, f, τ, mul_pow, sq_sqrt hδpos.le, mul_assoc]
      rw [hsum_eq]
      have hbess := sum_sq_integral_mul_shigaBasisClamp_le b hf_memLp n
      have hK2u2 :=
        integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j 2 ω hK2_int
      have hsig_sq : ∫ y : ℝ, (f y) ^ 2 ≤
          2 * ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
            (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) := by
        rw [← integral_const_mul]
        have hint_rhs : Integrable (fun y : ℝ ↦ 2 * (heatKernel τ (x - y) ^ 2 *
            (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2))) volume := by
          have heq : (fun y : ℝ ↦ 2 * (heatKernel τ (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2))) =
              fun y ↦ 2 * (heatKernel τ (x - y) ^ 2 +
                heatKernel τ (x - y) ^ 2 * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) := by
            ext y; ring
          rw [heq]; exact (hK2_int.add hK2u2).const_mul 2
        refine integral_mono ((memLp_two_iff_integrable_sq hf_meas).1 hf_memLp) hint_rhs fun y ↦ ?_
        simp only [f, mul_pow]
        have hsig_nn := shigaSigma_nonneg (γ := γ) (u := shigaDiscU γ u₀ b h M_h n j ω y)
          (show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity)
        have hsig1 : shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) ≤
            1 + shigaDiscU γ u₀ b h M_h n j ω y := shigaSigma_le_one_add hγ0 hγ1 (hUj_nn y)
        have hsq : shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ≤
            2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) := by
          calc _ ≤ (1 + shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 :=
                pow_le_pow_left₀ hsig_nn hsig1 2
            _ ≤ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) := by
                nlinarith [sq_nonneg (1 - shigaDiscU γ u₀ b h M_h n j ω y)]
        have := mul_le_mul_of_nonneg_left hsq (sq_nonneg (heatKernel τ (x - y)))
        linarith
      calc δ * ∑ k ∈ range (n + 1), (∫ y : ℝ, f y * shigaBasisClamp b n k y) ^ 2
          ≤ δ * (3 * ∫ y : ℝ, (f y) ^ 2) := mul_le_mul_of_nonneg_left hbess hδpos.le
        _ ≤ δ * (3 * (2 * ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsig_sq (by norm_num)) hδpos.le
        _ = I_A j ω := by simp only [I_A, FIA, τ]; ring
    have hchB : ∀ j ∈ range m, ∀ ω,
        ∑ k ∈ range (n + 1), (B j k ω) ^ 2 ≤ I_B j ω := by
      intro j hj ω
      have hjlt : j < m := Finset.mem_range.1 hj
      set τ : ℝ := ((m - j : ℕ) : ℝ) * δ
      have hτpos : 0 < τ :=
        mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hjlt)) hδpos
      have hUj_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
      have hUj_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω
      have hUj_le := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' j ω
      set B_j : ℝ := (3 / 2 : ℝ) ^ j * M₀
      have hBj0 : 0 ≤ B_j := by positivity
      have hKabs : ∀ y, |heatKernel τ (x - y)| = heatKernel τ (x - y) :=
        fun y ↦ abs_of_pos (heatKernel_pos hτpos _)
      have hW_int : Integrable (fun y : ℝ ↦ |heatKernel τ (x - y)|) volume := by
        simp_rw [hKabs]
        simpa using integrable_heatKernel_mul_exp_abs hτpos 0 x
      have hWU2_int : Integrable (fun y : ℝ ↦
          |heatKernel τ (x - y)| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) volume :=
        integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j 2 ω hW_int
      have hWUh1 : ∀ k < n + 1, Integrable (fun y : ℝ ↦
          |heatKernel τ (x - y)| * |shigaDiscU γ u₀ b h M_h n j ω y * h k y|) volume := by
        intro k _
        simp_rw [hKabs]
        have hmeas : AEStronglyMeasurable
            (fun y ↦ |shigaDiscU γ u₀ b h M_h n j ω y * h k y|) volume :=
          (continuous_abs.measurable.comp
            (hUj_cont.measurable.mul (hh_meas k))).aestronglyMeasurable
        refine integrable_heatKernel_mul_of_exp_bound hτpos hmeas (lam := 0)
          (C := B_j * √M_h') (fun y ↦ ?_) x
        simp only [zero_mul, exp_zero, mul_one, abs_abs, abs_mul, abs_of_nonneg (hUj_nn y)]
        exact mul_le_mul (hUj_le y) (hh_bdd k y) (abs_nonneg _) hBj0
      have hWUh2 : ∀ k < n + 1, Integrable (fun y : ℝ ↦
          |heatKernel τ (x - y)| * (shigaDiscU γ u₀ b h M_h n j ω y * h k y) ^ 2) volume := by
        intro k _
        simp_rw [hKabs]
        have hmeas : AEStronglyMeasurable
            (fun y ↦ (shigaDiscU γ u₀ b h M_h n j ω y * h k y) ^ 2) volume :=
          ((hUj_cont.measurable.mul (hh_meas k)).pow_const 2).aestronglyMeasurable
        refine integrable_heatKernel_mul_of_exp_bound hτpos hmeas (lam := 0)
          (C := (B_j * √M_h') ^ 2) (fun y ↦ ?_) x
        simp only [zero_mul, exp_zero, mul_one]
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul, abs_of_nonneg (hUj_nn y)]
        exact pow_le_pow_left₀ (mul_nonneg (hUj_nn y) (abs_nonneg _))
          (mul_le_mul (hUj_le y) (hh_bdd k y) (abs_nonneg _) hBj0) 2
      have hsum_eq : ∑ k ∈ range (n + 1), (B j k ω) ^ 2 =
          δ * ∑ k ∈ range (n + 1),
            (∫ y : ℝ, heatKernel τ (x - y) *
              (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [B, FB, τ, mul_pow, sq_sqrt hδpos.le]
      rw [hsum_eq]
      have henv := sum_sq_integral_mul_env_le hh_summ hh_sum hW_int hWU2_int hWUh1 hWUh2
      have hK1 : ∫ y : ℝ, heatKernel τ (x - y) = 1 := by
        rw [integral_sub_left_eq_self (heatKernel τ : ℝ → ℝ) (μ := volume) x,
          integral_heatKernel (E := ℝ) hτpos]
      simp_rw [hKabs] at henv
      rw [hK1, mul_one] at henv
      calc δ * ∑ k ∈ range (n + 1),
            (∫ y : ℝ, heatKernel τ (x - y) *
              (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) ^ 2
          ≤ δ * (M_h' * ∫ y : ℝ, heatKernel τ (x - y) *
              (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) :=
            mul_le_mul_of_nonneg_left henv hδpos.le
        _ = I_B j ω := by simp only [I_B, FIB, τ]; ring
    -- Bound (∑_j I_A j)^p and (∑_j I_B j)^p pointwise
    have hIA_pt : ∀ ω, (∑ j ∈ range m, I_A j ω) ^ p ≤
        ((2 * √(T : ℝ)) ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1)) *
          ∑ j ∈ range m, δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) ^ 2 *
            (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) := by
      intro ω
      have hrew : ∑ j ∈ range m, I_A j ω =
          ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) *
            (6 * √(((m - j : ℕ) : ℝ) * δ) *
              ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) ^ 2 *
                (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hτpos : 0 < ((m - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
        set τ : ℝ := ((m - j : ℕ) : ℝ) * δ
        have hne : √τ ≠ 0 := sqrt_ne_zero'.2 hτpos
        simp only [I_A, FIA]
        change 6 * δ * ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) =
            δ / √τ * (6 * √τ * ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2))
        field_simp [hne]
      rw [hrew]
      have hfj := finset_sum_pow_le_sum_pow_mul (range m)
        (w := fun j ↦ δ / √(((m - j : ℕ) : ℝ) * δ))
        (a := fun j ↦ 6 * √(((m - j : ℕ) : ℝ) * δ) *
          ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) ^ 2 *
            (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2))
        (fun _ _ ↦ div_nonneg hδpos.le (sqrt_nonneg _))
        (fun _ _ ↦ mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _))
          (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (by positivity))) hp
      have hw_sum : (∑ j ∈ range m, δ / √(((m - j : ℕ) : ℝ) * δ)) ^ (p - 1) ≤
          (2 * √(T : ℝ)) ^ (p - 1) :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
          ((sum_range_step_div_sqrt_le hδpos m).trans
            (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hmδ) (by norm_num))) (p - 1)
      have hterm_le : ∀ j ∈ range m,
          (δ / √(((m - j : ℕ) : ℝ) * δ)) *
            (6 * √(((m - j : ℕ) : ℝ) * δ) *
              ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) ^ 2 *
                (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) ^ p ≤
          ((6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1)) *
            (δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) := by
        intro j hj
        have hjlt : j < m := Finset.mem_range.1 hj
        set τ : ℝ := ((m - j : ℕ) : ℝ) * δ
        have hτpos : 0 < τ := mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hjlt)) hδpos
        have hUj_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
        have hUj_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω
        have hUj_le := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' j ω
        set B_j : ℝ := (3 / 2 : ℝ) ^ j * M₀
        have hK2_int : Integrable (fun y : ℝ ↦ heatKernel τ (x - y) ^ 2) volume := by
          simpa using integrable_heatKernel_sq_mul_exp_abs hτpos 0 x
        have hK2u2 :=
          integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j 2 ω hK2_int
        have hK2u2p :=
          integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j (2 * p) ω hK2_int
        have hK2_g : Integrable (fun y : ℝ ↦
            heatKernel τ (x - y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) volume := by
          have heq : (fun y : ℝ ↦ heatKernel τ (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) =
              (fun y ↦ heatKernel τ (x - y) ^ 2) +
              (fun y ↦ heatKernel τ (x - y) ^ 2 * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) := by
            ext y; simp only [Pi.add_apply]; ring
          rw [heq]; exact hK2_int.add hK2u2
        have hK2_2p : Integrable (fun y : ℝ ↦
            heatKernel τ (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) volume := by
          have heq : (fun y : ℝ ↦ heatKernel τ (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) =
              (fun y ↦ heatKernel τ (x - y) ^ 2) +
              (fun y ↦ heatKernel τ (x - y) ^ 2 * (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) := by
            ext y; simp only [Pi.add_apply]; ring
          rw [heq]; exact hK2_int.add hK2u2p
        have hK2_gp : Integrable (fun y : ℝ ↦
            heatKernel τ (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p) volume := by
          refine Integrable.mono' (hK2_int.const_mul ((1 + B_j ^ 2) ^ p)) ?_
            (Eventually.of_forall fun y ↦ ?_)
          · exact (((contDiff_heatKernel τ (k := 0)).continuous.comp
              (continuous_const.sub continuous_id)).pow 2).aestronglyMeasurable.mul
              ((continuous_const.add (hUj_cont.pow 2)).pow p).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have h1 : (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p ≤ (1 + B_j ^ 2) ^ p :=
              pow_le_pow_left₀ (by positivity)
                (add_le_add le_rfl (pow_le_pow_left₀ (hUj_nn y) (hUj_le y) 2)) p
            linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (heatKernel τ (x - y)))]
        have hjens := integral_mul_pow_le (fun _ ↦ sq_nonneg _) (fun _ ↦ by positivity)
          hK2_int hK2_g hp hK2_gp
        have hK2_le : (∫ y : ℝ, heatKernel τ (x - y) ^ 2) ^ (p - 1) ≤ (1 / √τ) ^ (p - 1) :=
          pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _)
            (integral_heatKernel_sq_le_inv_sqrt hτpos x) (p - 1)
        have hpow_int : ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p ≤
            (2 : ℝ) ^ (p - 1) * ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) := by
          rw [← integral_const_mul]
          refine integral_mono hK2_gp (hK2_2p.const_mul _) fun y ↦ ?_
          have h1 := add_pow_le_two_pow_mul zero_le_one
            (sq_nonneg (shigaDiscU γ u₀ b h M_h n j ω y)) hp
          rw [one_pow, ← pow_mul] at h1
          linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (heatKernel τ (x - y)))]
        have hcancel : (δ / √τ) * (6 * √τ) ^ p * (1 / √τ) ^ (p - 1) = (6 : ℝ) ^ p * δ := by
          rw [mul_pow, div_pow, one_pow]
          have hsq : (√τ) ^ p = (√τ) ^ (p - 1) * √τ := by
            conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
          rw [hsq]
          field_simp [sqrt_ne_zero'.2 hτpos]
        calc (δ / √τ) * (6 * √τ * ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
                (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) ^ p
            = (δ / √τ) * (6 * √τ) ^ p * (∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
                (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) ^ p := by rw [mul_pow]; ring
          _ ≤ (δ / √τ) * (6 * √τ) ^ p *
                ((1 / √τ) ^ (p - 1) * ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
                  (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p) :=
              mul_le_mul_of_nonneg_left (hjens.trans (mul_le_mul_of_nonneg_right hK2_le
                (integral_nonneg fun _ ↦ by positivity))) (by positivity)
          _ = (6 : ℝ) ^ p * δ * ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
                (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p := by
              rw [← mul_assoc, hcancel]
          _ ≤ (6 : ℝ) ^ p * δ * ((2 : ℝ) ^ (p - 1) * ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
                (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) :=
              mul_le_mul_of_nonneg_left hpow_int (by positivity)
          _ = ((6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1)) *
                (δ * ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
                  (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) := by ring
      calc _ ≤ (2 * √(T : ℝ)) ^ (p - 1) * ∑ j ∈ range m,
              ((6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1)) *
                (δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) ^ 2 *
                  (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) :=
            hfj.trans (mul_le_mul hw_sum (Finset.sum_le_sum hterm_le)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
        _ = _ := by rw [← Finset.mul_sum]; ring
    have hIB_pt : ∀ ω, (∑ j ∈ range m, I_B j ω) ^ p ≤
        ((T : ℝ) ^ (p - 1) * M_h' ^ p) *
          ∑ j ∈ range m, δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) *
            (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) := by
      intro ω
      have hrew : ∑ j ∈ range m, I_B j ω =
          ∑ j ∈ range m, δ * (M_h' *
            ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) *
              (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [I_B, FIB]; ring
      rw [hrew]
      have hfj := finset_sum_pow_le_sum_pow_mul (range m)
        (w := fun _ ↦ δ)
        (a := fun j ↦ M_h' * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) *
          (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)
        (fun _ _ ↦ hδpos.le)
        (fun j hj ↦ mul_nonneg hMh'0 (integral_nonneg fun _ ↦ by
          have hτ : 0 < ((m - j : ℕ) : ℝ) * δ :=
            mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
          exact mul_nonneg (heatKernel_pos hτ _).le (sq_nonneg _))) hp
      have hw_sum : (∑ _j ∈ range m, δ) ^ (p - 1) ≤ (T : ℝ) ^ (p - 1) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact pow_le_pow_left₀ (by positivity) hmδ (p - 1)
      have hterm_le : ∀ j ∈ range m,
          δ * (M_h' * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) *
              (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p ≤
          M_h' ^ p * (δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) *
              (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) := by
        intro j hj
        set τ : ℝ := ((m - j : ℕ) : ℝ) * δ
        have hτpos : 0 < τ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
        have hK_int : Integrable (fun y : ℝ ↦ heatKernel τ (x - y)) volume := by
          simpa using integrable_heatKernel_mul_exp_abs hτpos 0 x
        have hK_u2 :=
          integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j 2 ω hK_int
        have hK_u2p : Integrable (fun y : ℝ ↦
            heatKernel τ (x - y) * ((shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p) volume := by
          simpa only [← pow_mul] using
            integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j (2 * p) ω hK_int
        have hjens := integral_mul_pow_le (fun y ↦ (heatKernel_pos hτpos (x - y)).le)
          (fun _ ↦ sq_nonneg _) hK_int hK_u2 hp hK_u2p
        have hK1 : ∫ y : ℝ, heatKernel τ (x - y) = 1 := by
          rw [integral_sub_left_eq_self (heatKernel τ : ℝ → ℝ) (μ := volume) x,
            integral_heatKernel (E := ℝ) hτpos]
        rw [hK1, one_pow, one_mul] at hjens
        simp_rw [← pow_mul] at hjens
        rw [mul_pow]
        linarith [mul_le_mul_of_nonneg_left hjens (mul_nonneg hδpos.le (pow_nonneg hMh'0 p))]
      calc _ ≤ (T : ℝ) ^ (p - 1) * ∑ j ∈ range m, M_h' ^ p *
              (δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) *
                (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) :=
            hfj.trans (mul_le_mul hw_sum (Finset.sum_le_sum hterm_le)
              (Finset.sum_nonneg fun j hj ↦ mul_nonneg hδpos.le (pow_nonneg (mul_nonneg hMh'0
                (integral_nonneg fun _ ↦ mul_nonneg (heatKernel_pos (mul_pos (Nat.cast_pos.2
                  (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos) _).le (sq_nonneg _))) p))
              (by positivity))
        _ = _ := by rw [← Finset.mul_sum]; ring
    -- Integrate channel A and B bounds over ShigaCoin and swap integrals
    have hint_IA : Integrable (fun ω ↦ (∑ j ∈ range m, I_A j ω) ^ p) shigaCoinMeasure :=
      integrable_pow_finset_sum_comp_shigaDiscU γ u₀ b h M_h n m p FIA
    have hint_IB : Integrable (fun ω ↦ (∑ j ∈ range m, I_B j ω) ^ p) shigaCoinMeasure :=
      integrable_pow_finset_sum_comp_shigaDiscU γ u₀ b h M_h n m p FIB
    have hEA_le : ∫ ω, (∑ j ∈ range m, I_A j ω) ^ p ∂shigaCoinMeasure ≤
        (K_A * (2 * √(T : ℝ)) +
          K_A * ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j) * exp (a * |x|) := by
      have hint_term : ∀ j ∈ range m, Integrable (fun ω ↦
          δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) ^ 2 *
            (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) shigaCoinMeasure := fun j _ ↦
        integrable_comp_shigaDiscU γ u₀ b h M_h n j (fun f ↦
          δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) ^ 2 * (1 + (f y) ^ (2 * p)))
      have hint_rhs : Integrable (fun ω ↦
          ((2 * √(T : ℝ)) ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1)) *
            ∑ j ∈ range m, δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) shigaCoinMeasure :=
        (integrable_finsetSum (range m) hint_term).const_mul _
      have h1 := (integral_mono hint_IA hint_rhs hIA_pt).trans_eq (by
        rw [integral_const_mul, integral_finsetSum (range m) hint_term])
      have hterm_int : ∀ j ∈ range m,
          ∫ ω, (δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) ^ 2 *
            (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) ∂shigaCoinMeasure ≤
          (2 * exp (a ^ 2 * (T : ℝ) / 2)) *
            ((δ / √(((m - j : ℕ) : ℝ) * δ)) * (1 + Φ j)) * exp (a * |x|) := by
        intro j hj
        set τ : ℝ := ((m - j : ℕ) : ℝ) * δ
        have hτpos : 0 < τ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
        have hτT : τ ≤ (T : ℝ) :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m j) hδpos.le).trans hmδ
        have hK2_int : Integrable (fun y : ℝ ↦ heatKernel τ (x - y) ^ 2) volume := by
          simpa using integrable_heatKernel_sq_mul_exp_abs hτpos 0 x
        have hsplit : ∀ ω, ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) =
            (∫ y : ℝ, heatKernel τ (x - y) ^ 2) +
              ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
                (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) := by
          intro ω
          have hK2u :=
            integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j (2 * p) ω hK2_int
          simp_rw [mul_add, mul_one]
          exact integral_add hK2_int hK2u
        rw [integral_const_mul]
        simp_rw [hsplit]
        rw [integral_add (integrable_const _)
            (integrable_comp_shigaDiscU γ u₀ b h M_h n j
              (fun f ↦ ∫ y : ℝ, heatKernel τ (x - y) ^ 2 * (f y) ^ (2 * p))),
          integral_const, probReal_univ, one_smul,
          integral_shigaDiscU_pow_swap hu₀_cont hu₀_nn b hh_meas hh_bdd n j (2 * p) hK2_int]
        have hK2E_int : Integrable (fun y : ℝ ↦ heatKernel τ (x - y) ^ 2 *
            ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure) volume := by
          refine Integrable.mono' ((integrable_heatKernel_sq_mul_exp_abs hτpos a x).const_mul (Φ j))
            ((((contDiff_heatKernel τ (k := 0)).continuous.comp
              (continuous_const.sub continuous_id)).pow 2).aestronglyMeasurable.mul
              (aestronglyMeasurable_integral_shigaDiscU_pow hu₀_cont hu₀_nn b hh_meas hh_bdd
                n j (2 * p)))
            (Eventually.of_forall fun y ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
            abs_of_nonneg (integral_nonneg fun ω ↦
              pow_nonneg (shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω y) _)]
          linarith [mul_le_mul_of_nonneg_left (hΦ_spec j y) (sq_nonneg (heatKernel τ (x - y)))]
        have hcomb : (∫ y : ℝ, heatKernel τ (x - y) ^ 2) +
              (∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
                ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure) ≤
            (1 + Φ j) * ∫ y : ℝ, heatKernel τ (x - y) ^ 2 * exp (a * |y|) := by
          rw [← integral_add hK2_int hK2E_int, ← integral_const_mul]
          refine integral_mono (hK2_int.add hK2E_int)
            ((integrable_heatKernel_sq_mul_exp_abs hτpos a x).const_mul _) fun y ↦ ?_
          have h1 : (1 : ℝ) ≤ exp (a * |y|) := one_le_exp (mul_nonneg ha0 (abs_nonneg y))
          have h2 : 1 + ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure ≤
              (1 + Φ j) * exp (a * |y|) := by linarith [hΦ_spec j y]
          linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (heatKernel τ (x - y)))]
        have h8pi : √τ ≤ √(8 * π * τ) := sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
        have hdiv_le : 2 / √(8 * π * τ) ≤ 2 / √τ :=
          div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.2 hτpos) h8pi
        have hker' : ∫ y : ℝ, heatKernel τ (x - y) ^ 2 * exp (a * |y|) ≤
            (2 / √τ) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|) :=
          (integral_heatKernel_sq_mul_exp_abs_le hτpos ha0 x).trans (by gcongr)
        calc δ * ((∫ y : ℝ, heatKernel τ (x - y) ^ 2) +
              ∫ y : ℝ, heatKernel τ (x - y) ^ 2 *
                ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure)
            ≤ δ * ((1 + Φ j) * ((2 / √τ) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|))) :=
              mul_le_mul_of_nonneg_left
                (hcomb.trans (mul_le_mul_of_nonneg_left hker' (by linarith [hΦ_nn j]))) hδpos.le
          _ = (2 * exp (a ^ 2 * (T : ℝ) / 2)) * ((δ / √τ) * (1 + Φ j)) * exp (a * |x|) := by ring
      refine h1.trans ?_
      have hsum_bd := Finset.sum_le_sum hterm_int
      have hsplit_sum : ∑ j ∈ range m,
            (2 * exp (a ^ 2 * (T : ℝ) / 2)) *
              ((δ / √(((m - j : ℕ) : ℝ) * δ)) * (1 + Φ j)) * exp (a * |x|) =
          (2 * exp (a ^ 2 * (T : ℝ) / 2)) *
            ((∑ j ∈ range m, δ / √(((m - j : ℕ) : ℝ) * δ)) +
              ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j) * exp (a * |x|) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit_sum] at hsum_bd
      have hsqrt_le : ∑ j ∈ range m, δ / √(((m - j : ℕ) : ℝ) * δ) ≤ 2 * √(T : ℝ) :=
        (sum_range_step_div_sqrt_le hδpos m).trans
          (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hmδ) (by norm_num))
      have hfac_nn : 0 ≤ (2 * √(T : ℝ)) ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) := by
        positivity
      calc _ ≤ ((2 * √(T : ℝ)) ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1)) *
            ((2 * exp (a ^ 2 * (T : ℝ) / 2)) *
              (2 * √(T : ℝ) + ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j) *
                exp (a * |x|)) :=
            mul_le_mul_of_nonneg_left (hsum_bd.trans (by gcongr)) hfac_nn
        _ = (K_A * (2 * √(T : ℝ)) +
              K_A * ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j) *
                exp (a * |x|) := by simp only [K_A]; ring
    have hEB_le : ∫ ω, (∑ j ∈ range m, I_B j ω) ^ p ∂shigaCoinMeasure ≤
        (K_B * ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j) * exp (a * |x|) := by
      have hint_term : ∀ j ∈ range m, Integrable (fun ω ↦
          δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) *
            (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) shigaCoinMeasure := fun j _ ↦
        integrable_comp_shigaDiscU γ u₀ b h M_h n j (fun f ↦
          δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) * (f y) ^ (2 * p))
      have hint_rhs : Integrable (fun ω ↦ ((T : ℝ) ^ (p - 1) * M_h' ^ p) *
          ∑ j ∈ range m, δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) *
            (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) shigaCoinMeasure :=
        (integrable_finsetSum (range m) hint_term).const_mul _
      have h1 := (integral_mono hint_IB hint_rhs hIB_pt).trans_eq (by
        rw [integral_const_mul, integral_finsetSum (range m) hint_term])
      have hterm_int : ∀ j ∈ range m,
          ∫ ω, (δ * ∫ y : ℝ, heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) *
            (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) ∂shigaCoinMeasure ≤
          (2 * exp (a ^ 2 * (T : ℝ))) * √(T : ℝ) *
            ((δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j) * exp (a * |x|) := by
        intro j hj
        set τ : ℝ := ((m - j : ℕ) : ℝ) * δ
        have hτpos : 0 < τ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
        have hτT : τ ≤ (T : ℝ) :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m j) hδpos.le).trans hmδ
        have hK_int : Integrable (fun y : ℝ ↦ heatKernel τ (x - y)) volume := by
          simpa using integrable_heatKernel_mul_exp_abs hτpos 0 x
        rw [integral_const_mul,
          integral_shigaDiscU_pow_swap hu₀_cont hu₀_nn b hh_meas hh_bdd n j (2 * p) hK_int]
        have hKE_int : Integrable (fun y : ℝ ↦ heatKernel τ (x - y) *
            ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure) volume := by
          refine Integrable.mono' ((integrable_heatKernel_mul_exp_abs hτpos a x).const_mul (Φ j))
            (((contDiff_heatKernel τ (k := 0)).continuous.comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
              (aestronglyMeasurable_integral_shigaDiscU_pow hu₀_cont hu₀_nn b hh_meas hh_bdd
                n j (2 * p)))
            (Eventually.of_forall fun y ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos hτpos _),
            abs_of_nonneg (integral_nonneg fun ω ↦
              pow_nonneg (shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω y) _)]
          linarith [mul_le_mul_of_nonneg_left (hΦ_spec j y) (heatKernel_pos hτpos (x - y)).le]
        have hmono : ∫ y : ℝ, heatKernel τ (x - y) *
              ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure ≤
            Φ j * ∫ y : ℝ, heatKernel τ (x - y) * exp (a * |y|) := by
          rw [← integral_const_mul]
          refine integral_mono hKE_int
            ((integrable_heatKernel_mul_exp_abs hτpos a x).const_mul _) fun y ↦ ?_
          linarith [mul_le_mul_of_nonneg_left (hΦ_spec j y) (heatKernel_pos hτpos (x - y)).le]
        have hker : ∫ y : ℝ, heatKernel τ (x - y) * exp (a * |y|) ≤
            2 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|) :=
          (integral_heatKernel_mul_exp_abs_le hτpos ha0 x).trans (by gcongr)
        have hδle : δ ≤ √(T : ℝ) * (δ / √τ) := by
          have h1 : δ = √τ * (δ / √τ) := by field_simp [sqrt_ne_zero'.2 hτpos]
          calc δ = √τ * (δ / √τ) := h1
            _ ≤ √(T : ℝ) * (δ / √τ) := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hτT) (by positivity)
        calc δ * ∫ y : ℝ, heatKernel τ (x - y) *
              ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure
            ≤ δ * (Φ j * (2 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|))) :=
              mul_le_mul_of_nonneg_left
                (hmono.trans (mul_le_mul_of_nonneg_left hker (hΦ_nn j))) hδpos.le
          _ ≤ (√(T : ℝ) * (δ / √τ)) * (Φ j * (2 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|))) :=
              mul_le_mul_of_nonneg_right hδle (mul_nonneg (hΦ_nn j) (by positivity))
          _ = (2 * exp (a ^ 2 * (T : ℝ))) * √(T : ℝ) * ((δ / √τ) * Φ j) * exp (a * |x|) := by ring
      refine h1.trans ?_
      have hfac_nn : 0 ≤ (T : ℝ) ^ (p - 1) * M_h' ^ p := by positivity
      calc _ ≤ ((T : ℝ) ^ (p - 1) * M_h' ^ p) * ∑ j ∈ range m,
              (2 * exp (a ^ 2 * (T : ℝ))) * √(T : ℝ) *
                ((δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j) * exp (a * |x|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_int) hfac_nn
        _ = (K_B * ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j) *
              exp (a * |x|) := by simp only [K_B, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    -- Combine BDG + channel A/B bounds
    have hZ_final : ∫ ω, (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p) ∂shigaCoinMeasure ≤
        (C_bdg * (2 : ℝ) ^ (p - 1) *
          (K_A * (2 * √(T : ℝ)) +
            (K_A + K_B) * ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j)) *
          exp (a * |x|) := by
      have hint_sq : Integrable (fun ω ↦
          (∑ j ∈ range m, (∑ k ∈ range (n + 1), (A j k ω) ^ 2 +
            ∑ k ∈ range (n + 1), (B j k ω) ^ 2)) ^ p) shigaCoinMeasure :=
        integrable_pow_finset_sum_comp_shigaDiscU γ u₀ b h M_h n m p
          (fun j f ↦ ∑ k ∈ range (n + 1), (FA j k f) ^ 2 + ∑ k ∈ range (n + 1), (FB j k f) ^ 2)
      have hmono : ∫ ω, (∑ j ∈ range m, (∑ k ∈ range (n + 1), (A j k ω) ^ 2 +
            ∑ k ∈ range (n + 1), (B j k ω) ^ 2)) ^ p ∂shigaCoinMeasure ≤
          (2 : ℝ) ^ (p - 1) * (∫ ω, (∑ j ∈ range m, I_A j ω) ^ p ∂shigaCoinMeasure +
            ∫ ω, (∑ j ∈ range m, I_B j ω) ^ p ∂shigaCoinMeasure) := by
        calc _ ≤ ∫ ω, (2 : ℝ) ^ (p - 1) * ((∑ j ∈ range m, I_A j ω) ^ p +
                (∑ j ∈ range m, I_B j ω) ^ p) ∂shigaCoinMeasure := by
              refine integral_mono hint_sq ((hint_IA.add hint_IB).const_mul _) fun ω ↦ ?_
              have h1 : ∑ j ∈ range m, (∑ k ∈ range (n + 1), (A j k ω) ^ 2 +
                    ∑ k ∈ range (n + 1), (B j k ω) ^ 2) ≤
                  (∑ j ∈ range m, I_A j ω) + (∑ j ∈ range m, I_B j ω) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_le_sum fun j hj ↦ add_le_add (hchA j hj ω) (hchB j hj ω)
              have hnn : 0 ≤ ∑ j ∈ range m, (∑ k ∈ range (n + 1), (A j k ω) ^ 2 +
                    ∑ k ∈ range (n + 1), (B j k ω) ^ 2) :=
                Finset.sum_nonneg fun _ _ ↦ add_nonneg
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              have hIA_nn : 0 ≤ ∑ j ∈ range m, I_A j ω :=
                Finset.sum_nonneg fun j hj ↦
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hchA j hj ω)
              have hIB_nn : 0 ≤ ∑ j ∈ range m, I_B j ω :=
                Finset.sum_nonneg fun j hj ↦
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hchB j hj ω)
              exact (pow_le_pow_left₀ hnn h1 p).trans (add_pow_le_two_pow_mul hIA_nn hIB_nn hp)
          _ = (2 : ℝ) ^ (p - 1) * (∫ ω, (∑ j ∈ range m, I_A j ω) ^ p ∂shigaCoinMeasure +
                ∫ ω, (∑ j ∈ range m, I_B j ω) ^ p ∂shigaCoinMeasure) := by
              rw [integral_const_mul, integral_add hint_IA hint_IB]
      calc ∫ ω, (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p) ∂shigaCoinMeasure
          ≤ C_bdg * ((2 : ℝ) ^ (p - 1) *
              (∫ ω, (∑ j ∈ range m, I_A j ω) ^ p ∂shigaCoinMeasure +
                ∫ ω, (∑ j ∈ range m, I_B j ω) ^ p ∂shigaCoinMeasure)) :=
            hZ_bdg.trans (mul_le_mul_of_nonneg_left hmono hCbdg0)
        _ ≤ C_bdg * ((2 : ℝ) ^ (p - 1) *
              ((K_A * (2 * √(T : ℝ)) +
                K_A * ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j) * exp (a * |x|) +
               (K_B * ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j) *
                exp (a * |x|))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add hEA_le hEB_le) (by positivity)) hCbdg0
        _ = _ := by ring
    -- Combine deterministic + stochastic terms and multiply by exp (-a |x|)
    have htotal : ∫ ω, (shigaDiscU γ u₀ b h M_h n m ω x) ^ (2 * p) ∂shigaCoinMeasure ≤
        (A_tot + B_tot * ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j) *
          exp (a * |x|) := by
      calc _ ≤ (2 : ℝ) ^ (2 * p - 1) *
            (C_init * exp (a * |x|) +
              (C_bdg * (2 : ℝ) ^ (p - 1) *
                (K_A * (2 * √(T : ℝ)) +
                  (K_A + K_B) * ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j)) *
                exp (a * |x|)) :=
            hU_split.trans
              (mul_le_mul_of_nonneg_left (add_le_add hinit_le hZ_final) (by positivity))
        _ = _ := by simp only [A_tot, B_tot]; ring
    have hmul := mul_le_mul_of_nonneg_left htotal (exp_pos (-a * |x|)).le
    have hcancel : exp (-a * |x|) *
        ((A_tot + B_tot * ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j) *
          exp (a * |x|)) =
        A_tot + B_tot * ∑ j ∈ range m, (δ / √(((m - j : ℕ) : ℝ) * δ)) * Φ j := by
      rw [mul_comm (A_tot + _), ← mul_assoc, ← exp_add,
        show -a * |x| + a * |x| = 0 by ring, exp_zero, one_mul]
    linarith
  have hgron := discrete_volterra_gronwall hAtot0 hBtot0 hδpos hrec
  intro m hm x
  have hmδ : (m : ℝ) * δ ≤ (T : ℝ) := by
    rw [hδeq, mul_one_div, div_le_iff₀ hNposR]
    exact_mod_cast hm
  have hΦm : Φ m ≤ 2 * A_tot * exp (4 * π * B_tot ^ 2 * (T : ℝ)) :=
    (hgron m hm).trans (by gcongr)
  exact (hΦ_spec m x).trans (mul_le_mul_of_nonneg_right hΦm (exp_pos _).le)

end UniformMoments

/-! ### Section 3: Uniform Moments for `shigaDiscZ`, `shigaInterpU`, `shigaInterpZ` -/

section InterpMoments

/-- Uniform weighted `L^{2p}` moment bound for the discrete stochastic convolution `shigaDiscZ`. -/
theorem shigaDiscZ_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    {lam C₀ : ℝ} (hlam : 0 < lam) (hC₀0 : 0 ≤ C₀)
    (hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp (lam * |x|))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    (T : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_Z : ℝ, 0 ≤ C_Z ∧
      ∀ n : ℕ, ∀ m ≤ T * shigaStepsPerUnit b M_h n, ∀ x : ℝ,
        ∫ ω, (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p) ∂shigaCoinMeasure ≤
          C_Z * exp (2 * (p : ℝ) * lam * |x|) := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_mom, hCmom0, hCmom⟩ := shigaDiscU_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hlam hC₀0
    hu₀_exp b hh_meas hh_summ hh_sum T hp
  set C_init : ℝ := (2 * C₀ * exp (lam ^ 2 * (T : ℝ))) ^ (2 * p)
  refine ⟨(2 : ℝ) ^ (2 * p - 1) * (C_mom + C_init), by positivity, fun n m hm x ↦ ?_⟩
  set N : ℕ := shigaStepsPerUnit b M_h n
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (shigaStepsPerUnit_pos b M_h n)
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hmδ : (m : ℝ) * δ ≤ (T : ℝ) := by
    change (m : ℝ) * (1 / (N : ℝ)) ≤ (T : ℝ)
    rw [mul_one_div, div_le_iff₀ hNposR]
    exact_mod_cast hm
  have hcut_exp : ∀ y, |shigaInitCutoff u₀ n y| ≤ C₀ * exp (lam * |y|) := fun y ↦ by
    rw [abs_of_nonneg (shigaInitCutoff_nonneg hu₀_nn n y)]
    exact (shigaInitCutoff_le hu₀_nn n y).trans ((le_abs_self _).trans (hu₀_exp y))
  have hinit_le : |shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| ^ (2 * p) ≤
      C_init * exp (2 * (p : ℝ) * lam * |x|) := by
    have hf := abs_shigaHeatFlow_le_of_exp_bound (t := (m : ℝ) * δ)
      (mul_nonneg (Nat.cast_nonneg m) hδpos.le)
      (continuous_shigaInitCutoff hu₀_cont n).aestronglyMeasurable hlam.le hC₀0 hcut_exp x
    have hfT : |shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| ≤
        (2 * C₀ * exp (lam ^ 2 * (T : ℝ))) * exp (lam * |x|) :=
      hf.trans (by gcongr)
    calc _ ≤ ((2 * C₀ * exp (lam ^ 2 * (T : ℝ))) * exp (lam * |x|)) ^ (2 * p) :=
          pow_le_pow_left₀ (abs_nonneg _) hfT (2 * p)
      _ = C_init * exp (2 * (p : ℝ) * lam * |x|) := by
          rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
  have hZ_int : Integrable
      (fun ω ↦ (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p)) shigaCoinMeasure := by
    have hsub : (fun ω ↦ (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p)) =
        fun ω ↦ (shigaDiscU γ u₀ b h M_h n m ω x -
          shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x) ^ (2 * p) := by
      ext ω; congr 1
      linarith [shigaDiscU_eq_heatFlow_add_discZ (γ := γ)
        hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω x]
    rw [hsub]
    exact integrable_comp_shigaDiscU γ u₀ b h M_h n m
      (fun f ↦ (f x - shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x) ^ (2 * p))
  have hU_int : Integrable
      (fun ω ↦ (shigaDiscU γ u₀ b h M_h n m ω x) ^ (2 * p)) shigaCoinMeasure :=
    integrable_comp_shigaDiscU γ u₀ b h M_h n m (fun f ↦ (f x) ^ (2 * p))
  calc ∫ ω, (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p) ∂shigaCoinMeasure
      ≤ ∫ ω, (2 : ℝ) ^ (2 * p - 1) *
          ((shigaDiscU γ u₀ b h M_h n m ω x) ^ (2 * p) +
            |shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| ^ (2 * p))
          ∂shigaCoinMeasure := by
        refine integral_mono hZ_int ((hU_int.add (integrable_const _)).const_mul _) fun ω ↦ ?_
        have hduh := shigaDiscU_eq_heatFlow_add_discZ (γ := γ)
          hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω x
        have hU_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n m ω x
        have habs : |shigaDiscZ γ u₀ b h M_h n m ω x| ≤
            shigaDiscU γ u₀ b h M_h n m ω x +
              |shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| := by
          have hsub : shigaDiscZ γ u₀ b h M_h n m ω x =
              shigaDiscU γ u₀ b h M_h n m ω x -
                shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x := by linarith
          rw [hsub]
          calc _ ≤ |shigaDiscU γ u₀ b h M_h n m ω x| +
                |shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| := abs_sub _ _
            _ = _ := by rw [abs_of_nonneg hU_nn]
        have hpow := (pow_le_pow_left₀ (abs_nonneg _) habs (2 * p)).trans
          (add_pow_le_two_pow_mul hU_nn (abs_nonneg _) (by omega))
        have heven : |shigaDiscZ γ u₀ b h M_h n m ω x| ^ (2 * p) =
            (shigaDiscZ γ u₀ b h M_h n m ω x) ^ (2 * p) := by
          rw [pow_mul, sq_abs, ← pow_mul]
        rwa [heven] at hpow
    _ = (2 : ℝ) ^ (2 * p - 1) *
          ((∫ ω, (shigaDiscU γ u₀ b h M_h n m ω x) ^ (2 * p) ∂shigaCoinMeasure) +
            |shigaHeatFlow ((m : ℝ) * δ) (shigaInitCutoff u₀ n) x| ^ (2 * p)) := by
        rw [integral_const_mul, integral_add hU_int (integrable_const _), integral_const]; simp
    _ ≤ (2 : ℝ) ^ (2 * p - 1) * (C_mom * exp (2 * (p : ℝ) * lam * |x|) +
          C_init * exp (2 * (p : ℝ) * lam * |x|)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hCmom n m hm x) hinit_le) (by positivity)
    _ = (2 : ℝ) ^ (2 * p - 1) * (C_mom + C_init) * exp (2 * (p : ℝ) * lam * |x|) := by ring

private lemma convex_comb_even_pow_integral_le {f g : ShigaCoin → ℝ} {θ B : ℝ} {p : ℕ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hfg : Integrable (fun ω ↦ ((1 - θ) * f ω + θ * g ω) ^ (2 * p)) shigaCoinMeasure)
    (hf : Integrable (fun ω ↦ (f ω) ^ (2 * p)) shigaCoinMeasure)
    (hg : Integrable (fun ω ↦ (g ω) ^ (2 * p)) shigaCoinMeasure)
    (hfB : ∫ ω, (f ω) ^ (2 * p) ∂shigaCoinMeasure ≤ B)
    (hgB : ∫ ω, (g ω) ^ (2 * p) ∂shigaCoinMeasure ≤ B) :
    ∫ ω, ((1 - θ) * f ω + θ * g ω) ^ (2 * p) ∂shigaCoinMeasure ≤ B := by
  calc ∫ ω, ((1 - θ) * f ω + θ * g ω) ^ (2 * p) ∂shigaCoinMeasure
      ≤ ∫ ω, ((1 - θ) * (f ω) ^ (2 * p) + θ * (g ω) ^ (2 * p)) ∂shigaCoinMeasure := by
        refine integral_mono hfg ((hf.const_mul _).add (hg.const_mul _)) fun ω ↦ ?_
        have habs : |(1 - θ) * f ω + θ * g ω| ≤ (1 - θ) * |f ω| + θ * |g ω| := by
          calc _ ≤ |(1 - θ) * f ω| + |θ * g ω| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hθ1), abs_of_nonneg hθ0]
        have hc := (convexOn_pow (2 * p) (𝕜 := ℝ)).2
          (mem_Ici.2 (abs_nonneg (f ω))) (mem_Ici.2 (abs_nonneg (g ω)))
          (sub_nonneg.2 hθ1) hθ0 (by ring)
        simp only [smul_eq_mul] at hc
        have hpow := (pow_le_pow_left₀ (abs_nonneg _) habs (2 * p)).trans hc
        have hev : ∀ z : ℝ, |z| ^ (2 * p) = z ^ (2 * p) := fun z ↦ by
          rw [pow_mul, sq_abs, ← pow_mul]
        simpa only [hev] using hpow
    _ = (1 - θ) * (∫ ω, (f ω) ^ (2 * p) ∂shigaCoinMeasure) +
          θ * (∫ ω, (g ω) ^ (2 * p) ∂shigaCoinMeasure) := by
        rw [integral_add (hf.const_mul _) (hg.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (1 - θ) * B + θ * B :=
        add_le_add (mul_le_mul_of_nonneg_left hfB (sub_nonneg.2 hθ1))
          (mul_le_mul_of_nonneg_left hgB hθ0)
    _ = B := by ring

/-- Uniform weighted `L^{2p}` moment bound for the time-interpolated scheme `shigaInterpU`. -/
theorem shigaInterpU_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    {lam C₀ : ℝ} (hlam : 0 < lam) (hC₀0 : 0 ≤ C₀)
    (hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp (lam * |x|))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    (T : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_mom : ℝ, 0 ≤ C_mom ∧
      ∀ n : ℕ, ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) → ∀ x : ℝ,
        ∫ ω, (shigaInterpU γ u₀ b h M_h n t ω x) ^ (2 * p) ∂shigaCoinMeasure ≤
          C_mom * exp (2 * (p : ℝ) * lam * |x|) := by
  obtain ⟨C_mom, hCmom0, hCmom⟩ := shigaDiscU_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hlam hC₀0
    hu₀_exp b hh_meas hh_summ hh_sum (T + 1) hp
  refine ⟨C_mom, hCmom0, fun n t ht x ↦ ?_⟩
  set N : ℕ := shigaStepsPerUnit b M_h n
  have hNpos : 1 ≤ N := shigaStepsPerUnit_pos b M_h n
  set u : ℝ := (N : ℝ) * (t : ℝ)
  set j : ℕ := ⌊u⌋₊
  set θ : ℝ := u - (j : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg (Nat.cast_nonneg N) t.2
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (Nat.floor_le hu0)
  have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one u]
  have hj_le : j ≤ T * N := Nat.floor_le_of_le (by
    push_cast; rw [mul_comm (T : ℝ)]; exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N))
  have hj1_le : j + 1 ≤ (T + 1) * N := by rw [Nat.add_mul, one_mul]; omega
  exact convex_comb_even_pow_integral_le hθ0 hθ1
    (integrable_comp_shigaDiscU_pair γ u₀ b h M_h n j (j + 1)
      (fun f₁ f₂ ↦ ((1 - θ) * f₁ x + θ * f₂ x) ^ (2 * p)))
    (integrable_comp_shigaDiscU γ u₀ b h M_h n j (fun f ↦ (f x) ^ (2 * p)))
    (integrable_comp_shigaDiscU γ u₀ b h M_h n (j + 1) (fun f ↦ (f x) ^ (2 * p)))
    (hCmom n j ((Nat.le_succ j).trans hj1_le) x) (hCmom n (j + 1) hj1_le x)

/-- Uniform weighted `L^{2p}` moment bound for the time-interpolated convolution `shigaInterpZ`. -/
theorem shigaInterpZ_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    {lam C₀ : ℝ} (hlam : 0 < lam) (hC₀0 : 0 ≤ C₀)
    (hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp (lam * |x|))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    (T : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_Z : ℝ, 0 ≤ C_Z ∧
      ∀ n : ℕ, ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) → ∀ x : ℝ,
        ∫ ω, (shigaInterpZ γ u₀ b h M_h n t ω x) ^ (2 * p) ∂shigaCoinMeasure ≤
          C_Z * exp (2 * (p : ℝ) * lam * |x|) := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_Z, hCZ0, hCZ⟩ := shigaDiscZ_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hlam hC₀0
    hu₀_exp b hh_meas hh_summ hh_sum (T + 1) hp
  refine ⟨C_Z, hCZ0, fun n t ht x ↦ ?_⟩
  set N : ℕ := shigaStepsPerUnit b M_h n
  have hNpos : 1 ≤ N := shigaStepsPerUnit_pos b M_h n
  set u : ℝ := (N : ℝ) * (t : ℝ)
  set j : ℕ := ⌊u⌋₊
  set θ : ℝ := u - (j : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg (Nat.cast_nonneg N) t.2
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (Nat.floor_le hu0)
  have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one u]
  have hj_le : j ≤ T * N := Nat.floor_le_of_le (by
    push_cast; rw [mul_comm (T : ℝ)]; exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N))
  have hj1_le : j + 1 ≤ (T + 1) * N := by rw [Nat.add_mul, one_mul]; omega
  have hZ_sub : ∀ k ω, shigaDiscZ γ u₀ b h M_h n k ω x =
      shigaDiscU γ u₀ b h M_h n k ω x -
        shigaHeatFlow ((k : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x := fun k ω ↦ by
    linarith [shigaDiscU_eq_heatFlow_add_discZ (γ := γ)
      hu₀_cont hu₀_nn b hh_meas hh_bdd n k ω x]
  have hint_lhs : Integrable
      (fun ω ↦ ((1 - θ) * shigaDiscZ γ u₀ b h M_h n j ω x +
        θ * shigaDiscZ γ u₀ b h M_h n (j + 1) ω x) ^ (2 * p)) shigaCoinMeasure := by
    simp_rw [hZ_sub]
    exact integrable_comp_shigaDiscU_pair γ u₀ b h M_h n j (j + 1)
      (fun f₁ f₂ ↦ ((1 - θ) * (f₁ x - shigaHeatFlow ((j : ℝ) * shigaStepSize b M_h n)
          (shigaInitCutoff u₀ n) x) +
        θ * (f₂ x - shigaHeatFlow (((j + 1 : ℕ) : ℝ) * shigaStepSize b M_h n)
          (shigaInitCutoff u₀ n) x)) ^ (2 * p))
  have hint_j : Integrable
      (fun ω ↦ (shigaDiscZ γ u₀ b h M_h n j ω x) ^ (2 * p)) shigaCoinMeasure := by
    simp_rw [hZ_sub j]
    exact integrable_comp_shigaDiscU γ u₀ b h M_h n j
      (fun f ↦ (f x - shigaHeatFlow ((j : ℝ) * shigaStepSize b M_h n)
        (shigaInitCutoff u₀ n) x) ^ (2 * p))
  have hint_j1 : Integrable
      (fun ω ↦ (shigaDiscZ γ u₀ b h M_h n (j + 1) ω x) ^ (2 * p)) shigaCoinMeasure := by
    simp_rw [hZ_sub (j + 1)]
    exact integrable_comp_shigaDiscU γ u₀ b h M_h n (j + 1)
      (fun f ↦ (f x - shigaHeatFlow (((j + 1 : ℕ) : ℝ) * shigaStepSize b M_h n)
        (shigaInitCutoff u₀ n) x) ^ (2 * p))
  exact convex_comb_even_pow_integral_le hθ0 hθ1 hint_lhs hint_j hint_j1
    (hCZ n j ((Nat.le_succ j).trans hj1_le) x) (hCZ n (j + 1) hj1_le x)

end InterpMoments

end ProbabilityTheory.Shiga
