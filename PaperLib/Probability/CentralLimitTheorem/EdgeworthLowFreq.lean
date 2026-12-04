module

public import PaperLib.Probability.CentralLimitTheorem.BivariateCramer
public import PaperLib.Probability.CentralLimitTheorem.EdgeworthCumulants
public import PaperLib.Probability.CentralLimitTheorem.EdgeworthGaussian
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Low-Frequency Edgeworth Expansion for Studentized Sums

Low-frequency characteristic-function Edgeworth approximation for normalized Studentized sums
under eighth moments and the bivariate Cramér condition on `(Y 0, Y 0 ^ 2 - 1)`, integrated
against `dt / t` over `(0, C₁ √(log n)]`.

## Main declarations

- `ProbabilityTheory.integral_Ioc_studentizedLinear_sub_edgeworthCharFun_le`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section LowFreqHelpers

private lemma sqrt_inv_facts_lf {n : ℕ} (hn : 1 ≤ n) :
    0 < (n : ℝ) ∧ 0 < Real.sqrt (n : ℝ) ∧ Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) ∧
      0 ≤ (Real.sqrt (n : ℝ))⁻¹ ∧ (Real.sqrt (n : ℝ))⁻¹ ≤ 1 ∧
      (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact ⟨hn_pos, Real.sqrt_pos.mpr hn_pos, Real.sq_sqrt hn_pos.le, by positivity,
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn)),
    by rw [inv_pow, Real.sq_sqrt hn_pos.le]⟩

private lemma rpow_neg_half_mul_eq_lf (n : ℕ) (p : ℝ) (k : ℕ) (hk : 2 * (-p) = k) :
    (n : ℝ) ^ p = (Real.sqrt (n : ℝ))⁻¹ ^ k := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg n), ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; linarith only [hk]

private lemma abs_pow_le_pair_lf {x : ℝ} {k a b : ℕ} (ha : a ≤ k) (hb : k ≤ b) :
    |x| ^ k ≤ |x| ^ a + |x| ^ b := by
  rcases le_or_gt |x| 1 with h | h
  · linarith only [pow_le_pow_of_le_one (abs_nonneg x) h ha, pow_nonneg (abs_nonneg x) b]
  · linarith only [pow_le_pow_right₀ h.le hb, pow_nonneg (abs_nonneg x) a]

private lemma pow_le_one_add_lf {t : ℝ} (ht : 0 ≤ t) {k m : ℕ} (hk : k ≤ m) :
    t ^ k ≤ 1 + t ^ m := by
  simpa [abs_of_nonneg ht] using abs_pow_le_pair_lf (x := t) (Nat.zero_le k) hk

private lemma mul_M_eps_le_lf {M ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (p₁ p₂ k₁ k₂ : ℕ) (hp : p₁ ≤ p₂) (hk : k₂ ≤ k₁) : M ^ p₁ * ε ^ k₁ ≤ M ^ p₂ * ε ^ k₂ :=
  mul_le_mul (pow_le_pow_right₀ hM hp) (pow_le_pow_of_le_one hε0 hε1 hk)
    (by positivity) (by positivity)

private lemma norm_add4_le_lf (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith only [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

private lemma norm_cexp_sub_quad_le_lf {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ 3 * ‖z‖ ^ 3 := by
  have hb := (Complex.norm_exp_sub_sum_le_norm_mul_exp z 3).trans (mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr hz).trans Real.exp_one_lt_three.le) (by positivity))
  have hs : ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ) = 1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rwa [hs, mul_comm] at hb

private lemma one_add_abs_pow8_le_lf (y : ℝ) : (1 + |y|) ^ 8 ≤ 128 * (1 + |y| ^ 8) := by
  have hsq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h1 := pow_le_pow_left₀ (by positivity) (hsq 1 |y|) 4
  have h2 := pow_le_pow_left₀ (by positivity) (hsq 1 (|y| ^ 2)) 2; have h3 := hsq 1 (|y| ^ 4)
  linarith [show (1 + |y|) ^ 8 = ((1 + |y|) ^ 2) ^ 4 by ring,
    show (2 * (1 ^ 2 + |y| ^ 2)) ^ 4 = 16 * ((1 + |y| ^ 2) ^ 2) ^ 2 by ring,
    show (2 * (1 ^ 2 + (|y| ^ 2) ^ 2)) ^ 2 = 4 * (1 + |y| ^ 4) ^ 2 by ring,
    show (1 : ℝ) ^ 2 + (|y| ^ 4) ^ 2 = 1 + |y| ^ 8 by ring]

private lemma cexp_norm_one_lf (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_pow_of_memLp_lf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {m k : ℕ} (hX : MemLp X m P) (hk : k ≤ m) :
    Integrable (fun ω ↦ X ω ^ k) P := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  exact ((hX.mono_exponent (by exact_mod_cast hk)).integrable_norm_pow hk0).mono'
    (hX.aestronglyMeasurable.pow k) (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])

private lemma integrable_one_add_abs_pow8_lf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 8 P) :
    Integrable (fun ω ↦ 1 + |X ω| ^ 8) P ∧ ∫ ω, 1 + |X ω| ^ 8 ∂P = 1 + ∫ ω, |X ω| ^ 8 ∂P := by
  have h8 : Integrable (fun ω ↦ |X ω| ^ 8) P := (hX.integrable_norm_pow (by norm_num)).congr
    (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])
  exact ⟨(integrable_const 1).add h8,
    by rw [integral_add (integrable_const 1) h8, integral_const, probReal_univ, one_smul]⟩

private lemma memLp_sq_sub_one_lf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 4 P) : MemLp (fun ω ↦ X ω ^ 2 - 1) 2 P :=
  (memLp_two_iff_integrable_sq ((hX.aestronglyMeasurable.pow 2).sub
    aestronglyMeasurable_const)).mpr ((((integrable_pow_of_memLp_lf hX le_rfl).sub
    ((integrable_pow_of_memLp_lf hX (k := 2) (by norm_num)).const_mul 2)).add
    (integrable_const 1)).congr (ae_of_all _ fun _ ↦ by dsimp; ring))

private lemma memLp_sum_fin_lf {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abs_M_bounds_lf {R γ κ x : ℝ} (hR : 0 < R) (hx : x ∈ Set.Icc 0 R) :
    let M := |γ| + |κ| + R + 1
    1 ≤ M ∧ |x| ≤ M ∧ |γ| ≤ M ∧ |κ| ≤ M ∧ |κ + 2| ≤ 2 * M ∧ |κ + 3| ≤ 4 * M := by
  intro M; have hM : 1 ≤ M := by dsimp [M]; linarith only [abs_nonneg γ, abs_nonneg κ, hR]
  have hxM : |x| ≤ M := by
    rw [abs_of_nonneg hx.1]; dsimp [M]; linarith [hx.2, abs_nonneg γ, abs_nonneg κ]
  have hκ1 : |κ| + 1 ≤ M := by dsimp [M]; linarith only [abs_nonneg γ, hR]
  refine ⟨hM, hxM, by dsimp [M]; linarith only [abs_nonneg κ, hR], by linarith only [hκ1],
    (abs_add_le κ 2).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hM, hκ1]),
    (abs_add_le κ 3).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [hM, hκ1])⟩

private lemma norm_exp_decay_half_lf {a : ℂ} {c t : ℝ} {n k : ℕ} (hc : 0 < c) (hn_pos : 0 < (n : ℝ))
    (h2k : n ≤ 2 * (n - k)) (ha : ‖a‖ ≤ Real.exp (-c * t ^ 2 / (n : ℝ))) :
    ‖a ^ (n - k)‖ ≤ Real.exp (-(c / 2) * t ^ 2) := by
  rw [norm_pow]; refine (pow_le_pow_left₀ (norm_nonneg _) ha (n - k)).trans (Real.exp_nat_mul _ _ ▸
    Real.exp_le_exp.mpr ?_)
  have hh : (1 / 2 : ℝ) ≤ ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ zero_lt_two hn_pos]; exact_mod_cast (by omega : 1 * n ≤ (n - k) * 2)
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hc.le (sq_nonneg t)),
    show ((n - k : ℕ) : ℝ) * (-c * t ^ 2 / (n : ℝ)) =
      -(((n - k : ℕ) : ℝ) / (n : ℝ) * (c * t ^ 2)) by ring,
    show -(c / 2 * t ^ 2) = -((1 / 2 : ℝ) * (c * t ^ 2)) by ring]

private lemma norm_pow_sub_pow_exp_le {a b : ℂ} {c t : ℝ} {n : ℕ} (hc : 0 < c) (hn : 4 ≤ n)
    (ha : ‖a‖ ≤ Real.exp (-c * t ^ 2 / (n : ℝ))) (hb : ‖b‖ ≤ Real.exp (-c * t ^ 2 / (n : ℝ))) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * Real.exp (-(c / 2) * t ^ 2) * ‖a - b‖ := by
  have hprod := norm_prod_sub_prod_le_sum_erase (Finset.range n) (a := fun _ ↦ a) (b := fun _ ↦ b)
    (M := fun _ ↦ Real.exp (-c * t ^ 2 / (n : ℝ))) (fun _ _ ↦ ha) (fun _ _ ↦ hb)
  simp only [Finset.prod_const, Finset.card_range] at hprod
  rw [show ∑ k ∈ Finset.range n,
      Real.exp (-c * t ^ 2 / (n : ℝ)) ^ ((Finset.range n).erase k).card * ‖a - b‖ =
      (n : ℝ) * Real.exp (-c * t ^ 2 / (n : ℝ)) ^ (n - 1) * ‖a - b‖ by
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [Finset.card_erase_of_mem hk, Finset.card_range],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]] at hprod
  have hdec := norm_exp_decay_half_lf (k := 1) hc (by exact_mod_cast (by omega : 0 < n))
    (by omega : n ≤ 2 * (n - 1)) (show ‖(Real.exp (-c * t ^ 2 / (n : ℝ)) : ℂ)‖ ≤ _ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)])
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] at hdec
  exact hprod.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec
    (Nat.cast_nonneg n)) (norm_nonneg _))

private lemma exists_lowFreq_threshold {δ R C₁ M : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hC₁ : 0 < C₁)
    (hM : 1 ≤ M) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      1 ≤ Real.log (n : ℝ) ∧
      (1 + 2 * R ^ 2) * (C₁ * Real.sqrt (Real.log (n : ℝ))) ^ 2 / (n : ℝ) < δ ^ 2 ∧
      (∀ γ κ x t : ℝ, |γ| + |κ| + R + 1 ≤ M → x ∈ Set.Icc 0 R →
        t ∈ Set.Ioc 0 (C₁ * Real.sqrt (Real.log (n : ℝ))) →
        ‖edgeworthRemainderPoly n γ κ x t‖ ≤ t ^ 2 / 4 ∧
        ‖edgeworthRemainderPoly n γ κ x t‖ ≤ 1 ∧
        ‖edgeworthLogQuad n γ κ x t / (n : ℂ)‖ ≤ 1) := by
  let P₁ := 1 + C₁ + C₁ ^ 2; let D := 32 * M ^ 3 * P₁ * (1 + C₁ ^ 2) + C₁ ^ 2 + 1
  let η : ℝ := min 1 (min (δ ^ 2 / (2 * (1 + 2 * R ^ 2) * C₁ ^ 2 + 1)) (1 / D))
  have hη_pos : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (by dsimp [D]; positivity))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound hη_pos)
  refine ⟨max 4 (Nat.ceil (max X₀ 4) + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ n)))
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := zero_le_one.trans hlog_ge1
  have hlog_b : Real.log (n : ℝ) ≤ η * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hb := hX₀ (n : ℝ) ((le_max_left X₀ 4).trans ((Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (max X₀ 4) ≤ n))))
    rwa [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hb
  have hrn_pos := Real.sqrt_pos.mpr hn_pos
  have hrn_sq_log : (Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ) ^ 2 ≤ η := by
    have hsq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
    have h1 := pow_le_pow_left₀ hlog_nn hlog_b 2; rw [mul_pow, hsq] at h1
    calc (Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ) ^ 2
        ≤ (Real.sqrt (n : ℝ))⁻¹ * (η ^ 2 * Real.sqrt (n : ℝ)) := by gcongr
      _ = η ^ 2 := by rw [mul_left_comm, inv_mul_cancel₀ hrn_pos.ne', mul_one]
      _ ≤ η := by rw [sq]; exact mul_le_of_le_one_left hη_pos.le (min_le_left _ _)
  have hrn_inv : (Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ) ≤ η :=
    (mul_le_mul_of_nonneg_left (by rw [sq]; exact le_mul_of_one_le_left hlog_nn hlog_ge1)
      (by positivity)).trans hrn_sq_log
  have hlog_n : Real.log (n : ℝ) / (n : ℝ) ≤ η := by
    have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ (Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ) := by
      rw [div_eq_mul_inv, mul_comm]; gcongr
      exact Real.sqrt_le_iff.mpr ⟨hn_pos.le,
        by rw [sq]; exact le_mul_of_one_le_left hn_pos.le hn_ge1⟩
    exact h1.trans hrn_inv
  have hpoly_log : 1 + C₁ * Real.sqrt (Real.log (n : ℝ)) +
      (C₁ * Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ P₁ * Real.log (n : ℝ) := by
    have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := Real.sqrt_le_iff.mpr
      ⟨hlog_nn, by rw [sq]; exact le_mul_of_one_le_left hlog_nn hlog_ge1⟩
    rw [mul_pow, Real.sq_sqrt hlog_nn]; dsimp [P₁]
    linarith only [hlog_ge1, mul_le_mul_of_nonneg_left hsqrt_le hC₁.le]
  have hD' : 32 * M ^ 3 * P₁ * η + 32 * M ^ 3 * P₁ * C₁ ^ 2 * η + C₁ ^ 2 * η + η ≤ 1 := by
    have h0 : 0 < D := by dsimp [D, P₁]; positivity
    have hD : D * η ≤ 1 := (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (min_le_right _ _)) h0.le).trans (by rw [mul_one_div_cancel h0.ne'])
    linarith only [hD, show D * η = 32 * M ^ 3 * P₁ * η + 32 * M ^ 3 * P₁ * C₁ ^ 2 * η +
      C₁ ^ 2 * η + η by dsimp [D]; ring]
  refine ⟨hlog_ge1, ?_, fun γ κ x t hMγ hx ht ↦ ?_⟩
  · rw [mul_pow, Real.sq_sqrt hlog_nn, show (1 + 2 * R ^ 2) * (C₁ ^ 2 * Real.log (n : ℝ)) /
        (n : ℝ) = ((1 + 2 * R ^ 2) * C₁ ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) by ring]
    have hden : 0 < 2 * (1 + 2 * R ^ 2) * C₁ ^ 2 + 1 := by positivity
    have hdiv : ((1 + 2 * R ^ 2) * C₁ ^ 2) / (2 * (1 + 2 * R ^ 2) * C₁ ^ 2 + 1) < 1 :=
      (div_lt_one hden).mpr (by linarith [show 0 ≤ (1 + 2 * R ^ 2) * C₁ ^ 2 by positivity])
    have h2 : ((1 + 2 * R ^ 2) * C₁ ^ 2) * (δ ^ 2 / (2 * (1 + 2 * R ^ 2) * C₁ ^ 2 + 1)) <
        δ ^ 2 := by
      rw [← mul_div_assoc, mul_div_right_comm]
      exact (mul_lt_mul_of_pos_right hdiv (sq_pos_of_pos hδ)).trans_eq (one_mul _)
    exact (mul_le_mul_of_nonneg_left (hlog_n.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by positivity)).trans_lt h2
  · have ht_nn : 0 ≤ t := ht.1.le
    have ht2_le : t ^ 2 ≤ C₁ ^ 2 * Real.log (n : ℝ) := by
      have := (sq_le_sq₀ ht_nn (by positivity)).mpr ht.2
      rwa [mul_pow, Real.sq_sqrt hlog_nn] at this
    have hrem := (norm_edgeworthRemainderPoly_le hR γ κ (by omega : 1 ≤ n) hx t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hMγ 3) (by norm_num)) (by positivity)) (by positivity))
    have h12 : 1 + |t| + |t| ^ 2 ≤ P₁ * Real.log (n : ℝ) := (by
      rw [abs_of_nonneg ht_nn]; gcongr <;> exact ht.2 :
      1 + |t| + |t| ^ 2 ≤ 1 + C₁ * Real.sqrt (Real.log (n : ℝ)) +
        (C₁ * Real.sqrt (Real.log (n : ℝ))) ^ 2).trans hpoly_log
    have hP1 : 0 ≤ P₁ := by dsimp [P₁]; positivity
    have hr_t2 : ‖edgeworthRemainderPoly n γ κ x t‖ ≤ t ^ 2 / 4 := by
      have h1 : 8 * M ^ 3 * (Real.sqrt (n : ℝ))⁻¹ * (P₁ * Real.log (n : ℝ)) ≤ 1 / 4 := by
        linarith only [mul_le_mul_of_nonneg_left hrn_inv (by positivity : 0 ≤ 8 * M ^ 3 * P₁),
          hD', show 0 ≤ M ^ 3 * P₁ * C₁ ^ 2 * η by positivity, show 0 ≤ C₁ ^ 2 * η by positivity,
          hη_pos]
      calc ‖edgeworthRemainderPoly n γ κ x t‖
          ≤ 8 * M ^ 3 * (Real.sqrt (n : ℝ))⁻¹ * (1 + |t| + |t| ^ 2) * t ^ 2 :=
            hrem.trans_eq (by ring)
        _ ≤ 8 * M ^ 3 * (Real.sqrt (n : ℝ))⁻¹ * (P₁ * Real.log (n : ℝ)) * t ^ 2 := by gcongr
        _ ≤ (1 / 4) * t ^ 2 := by gcongr
        _ = t ^ 2 / 4 := by ring
    have hr_half : ‖edgeworthRemainderPoly n γ κ x t‖ ≤ 1 / 2 := by
      have h1 : 8 * M ^ 3 * P₁ * C₁ ^ 2 * ((Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ) ^ 2) ≤
          1 / 2 := by
        linarith only [mul_le_mul_of_nonneg_left hrn_sq_log
          (by positivity : 0 ≤ 8 * M ^ 3 * P₁ * C₁ ^ 2), hD',
          show 0 ≤ M ^ 3 * P₁ * η by positivity, show 0 ≤ C₁ ^ 2 * η by positivity, hη_pos]
      calc ‖edgeworthRemainderPoly n γ κ x t‖
          ≤ 8 * M ^ 3 * (Real.sqrt (n : ℝ))⁻¹ * (t ^ 2 * (1 + |t| + |t| ^ 2)) := hrem
        _ ≤ 8 * M ^ 3 * (Real.sqrt (n : ℝ))⁻¹ *
            (C₁ ^ 2 * Real.log (n : ℝ) * (P₁ * Real.log (n : ℝ))) := by gcongr
        _ = 8 * M ^ 3 * P₁ * C₁ ^ 2 * ((Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ) ^ 2) := by ring
        _ ≤ 1 / 2 := h1
    refine ⟨hr_t2, hr_half.trans (by norm_num), ?_⟩
    rw [edgeworthLogQuad_apply, norm_div, Complex.norm_natCast, div_le_one hn_pos]
    have htri := norm_add_le (-((t : ℂ) ^ 2 / 2)) (edgeworthRemainderPoly n γ κ x t)
    simp only [norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat, sq_abs] at htri
    have ht2_n : t ^ 2 / 2 / (n : ℝ) ≤ 1 / 2 := by
      have h1 : t ^ 2 / (n : ℝ) ≤ C₁ ^ 2 * η := (div_le_div_of_nonneg_right ht2_le hn_pos.le).trans
        (by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hlog_n (sq_nonneg C₁))
      linarith only [h1, hD', show 0 ≤ M ^ 3 * P₁ * η by positivity,
        show 0 ≤ M ^ 3 * P₁ * C₁ ^ 2 * η by positivity, hη_pos,
        show t ^ 2 / 2 / (n : ℝ) = (t ^ 2 / (n : ℝ)) / 2 by ring]
    have hr_n := (div_le_self (norm_nonneg (edgeworthRemainderPoly n γ κ x t)) hn_ge1).trans hr_half
    have hdiv1 : (t ^ 2 / 2 + ‖edgeworthRemainderPoly n γ κ x t‖) / (n : ℝ) ≤ 1 := by
      rw [add_div]; exact (add_le_add ht2_n hr_n).trans (by norm_num)
    linarith only [htri, (div_le_one hn_pos).mp hdiv1]

private lemma norm_integral_cexp_sub_one_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W g b : Ω → ℝ} {u C : ℝ} (hu : 0 ≤ u)
    (he : Integrable (fun ω ↦ Complex.exp (Complex.I * (u : ℂ) * (W ω : ℂ)) * (g ω : ℂ)) P)
    (hg : Integrable (fun ω ↦ (g ω : ℂ)) P) (hb : Integrable b P)
    (hpt : ∀ ω, |W ω| * |g ω| ≤ C * b ω) :
    ‖(∫ ω, Complex.exp (Complex.I * (u : ℂ) * (W ω : ℂ)) * (g ω : ℂ) ∂P) - ∫ ω, (g ω : ℂ) ∂P‖ ≤
      u * C * ∫ ω, b ω ∂P := by
  rw [← integral_sub he hg]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (he.sub hg).norm
    (hb.const_mul (u * C)) fun ω ↦ ?_).trans (by rw [integral_const_mul]))
  change ‖Complex.exp (Complex.I * (u : ℂ) * (W ω : ℂ)) * (g ω : ℂ) - (g ω : ℂ)‖ ≤ _
  rw [show Complex.exp (Complex.I * (u : ℂ) * (W ω : ℂ)) * (g ω : ℂ) - (g ω : ℂ) =
    (Complex.exp (Complex.I * ((u * W ω : ℝ) : ℂ)) - 1) * (g ω : ℂ) by
      rw [mul_assoc Complex.I, ← Complex.ofReal_mul]; ring, norm_mul]
  have h0 : ‖Complex.exp (Complex.I * ((u * W ω : ℝ) : ℂ)) - 1‖ ≤ |u * W ω| := by
    simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * W ω)
  refine (mul_le_mul_of_nonneg_right h0 (norm_nonneg _)).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hpt ω) hu).trans_eq (by ring)

private lemma integrable_cexp_mul_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W g : Ω → ℝ} (u : ℝ) (hW : AEStronglyMeasurable W P) (hg : Integrable g P) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * (u : ℂ) * (W ω : ℂ)) * (g ω : ℂ)) P :=
  (Complex.ofRealCLM.integrable_comp hg).norm.mono'
    ((((by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))).measurable.comp_aemeasurable
      hW.aemeasurable).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.measurable.comp_aemeasurable
        hg.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ by
      rw [norm_mul, mul_assoc, ← Complex.ofReal_mul, cexp_norm_one_lf, one_mul]; exact le_rfl)

private lemma abs_studentizedSummand_y_bounds {n : ℕ} (hn : 1 ≤ n) {R γ κ x : ℝ} (hR : 0 < R)
    (hx : x ∈ Set.Icc 0 R) (y : ℝ) :
    let M := |γ| + |κ| + R + 1; let w := studentizedSummand n x y; let z := y ^ 2 - 1
    |w| * |1| ≤ 384 * M * (1 + |y| ^ 8) ∧ |w| * |z ^ 2| ≤ 384 * M * (1 + |y| ^ 8) ∧
      |w| * |z| ≤ 384 * M * (1 + |y| ^ 8) ∧ w ^ 2 * |z| ≤ 1152 * M ^ 2 * (1 + |y| ^ 8) := by
  intro M w z; obtain ⟨hM, hx_le, _, _, _, _⟩ := abs_M_bounds_lf hR (γ := γ) (κ := κ) hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : Real.sqrt (1 + x ^ 2 / (n : ℝ)) ≤ 2 * M := Real.sqrt_le_iff.mpr ⟨by positivity, by
    have hx2 : x ^ 2 ≤ M ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx_le 2
    linarith [one_le_pow₀ (n := 2) hM, sq_nonneg M, show (2 * M) ^ 2 = 4 * M ^ 2 by ring,
      (div_le_self (sq_nonneg x) hn1).trans hx2]⟩
  have hb : |x / (2 * Real.sqrt (n : ℝ))| ≤ M := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (n : ℝ))]
    exact (div_le_self (abs_nonneg x) (by linarith [Real.one_le_sqrt.mpr hn1])).trans hx_le
  have hz : |z| ≤ 1 + y ^ 2 := (abs_sub _ _).trans (by
    rw [abs_of_nonneg (sq_nonneg _), abs_one]; linarith)
  have hw : |w| ≤ 3 * M * (1 + y ^ 2) := by
    have hY_sq : |y| ≤ 1 + y ^ 2 := by linarith only [sq_nonneg (|y| - 1), sq_abs y, abs_nonneg y]
    dsimp only [w]; rw [studentizedSummand_apply]; refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul]
    calc Real.sqrt (1 + x ^ 2 / (n : ℝ)) * |y| + |x / (2 * Real.sqrt (n : ℝ))| * |z|
        ≤ (2 * M) * (1 + y ^ 2) + M * (1 + y ^ 2) := by gcongr
      _ = 3 * M * (1 + y ^ 2) := by ring
  have h1y3 : (1 + y ^ 2) ^ 3 ≤ 128 * (1 + |y| ^ 8) := calc
    (1 + y ^ 2) ^ 3 ≤ ((1 + |y|) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity)
      (by rw [← sq_abs y]; linarith [abs_nonneg y]) 3
    _ = (1 + |y|) ^ 6 := by ring
    _ ≤ (1 + |y|) ^ 8 := pow_le_pow_right₀ (by linarith [abs_nonneg y]) (by norm_num)
    _ ≤ 128 * (1 + |y| ^ 8) := one_add_abs_pow8_le_lf y
  have h1y1 := le_self_pow₀ (by linarith only [sq_nonneg y] : 1 ≤ 1 + y ^ 2) (by norm_num : 3 ≠ 0)
  have h1y2 : (1 + y ^ 2) ^ 2 ≤ 128 * (1 + |y| ^ 8) :=
    (by simpa using pow_le_pow_right₀ (by linarith only [sq_nonneg y]) (by norm_num : 2 ≤ 3) :
      (1 + y ^ 2) ^ 2 ≤ (1 + y ^ 2) ^ 3).trans h1y3
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hw.trans ((mul_le_mul_of_nonneg_left (h1y1.trans h1y3) (by positivity)).trans_eq
      (by ring))
  · rw [abs_of_nonneg (sq_nonneg z)]
    have hz2 : z ^ 2 ≤ (1 + y ^ 2) ^ 2 := by
      rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    calc |w| * z ^ 2 ≤ (3 * M * (1 + y ^ 2)) * (1 + y ^ 2) ^ 2 := by gcongr
      _ = 3 * M * (1 + y ^ 2) ^ 3 := by ring
      _ ≤ 3 * M * (128 * (1 + |y| ^ 8)) := by gcongr
      _ = 384 * M * (1 + |y| ^ 8) := by ring
  · calc |w| * |z| ≤ (3 * M * (1 + y ^ 2)) * (1 + y ^ 2) := by gcongr
      _ = 3 * M * (1 + y ^ 2) ^ 2 := by ring
      _ ≤ 3 * M * (128 * (1 + |y| ^ 8)) := by gcongr
      _ = 384 * M * (1 + |y| ^ 8) := by ring
  · rw [← sq_abs w]
    calc |w| ^ 2 * |z| ≤ (3 * M * (1 + y ^ 2)) ^ 2 * (1 + y ^ 2) := by gcongr
      _ = 9 * M ^ 2 * (1 + y ^ 2) ^ 3 := by ring
      _ ≤ 9 * M ^ 2 * (128 * (1 + |y| ^ 8)) := by gcongr
      _ = 1152 * M ^ 2 * (1 + |y| ^ 8) := by ring

private lemma norm_single_step_moment_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY8 : MemLp Y 8 P) (hmean : ∫ ω, Y ω ∂P = 0)
    (hmean2 : ∫ ω, Y ω ^ 2 ∂P = 1) {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 4 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc 0 R) {t : ℝ} (ht : 0 < t) :
    let γ := ∫ ω, Y ω ^ 3 ∂P; let κ := (∫ ω, Y ω ^ 4 ∂P) - 3
    let M := |γ| + |κ| + R + 1; let E8 := 1 + ∫ ω, |Y ω| ^ 8 ∂P
    let u := t / Real.sqrt (n : ℝ); let W₀ : Ω → ℝ := fun ω ↦ studentizedSummand n x (Y ω)
    let Z₀ : Ω → ℝ := fun ω ↦ Y ω ^ 2 - 1
    let φ := ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (W₀ ω : ℂ)) ∂P
    let K2 := ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (W₀ ω : ℂ)) * ((Z₀ ω : ℝ) : ℂ) ^ 2 ∂P
    let A := ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (W₀ ω : ℂ)) * (Z₀ ω : ℂ) ∂P
    let ε := (Real.sqrt (n : ℝ))⁻¹
    ‖1 - φ‖ ≤ 384 * M * E8 * ε * t ∧ ‖K2 - ((κ + 2 : ℝ) : ℂ)‖ ≤ 384 * M * E8 * ε * t ∧
      ‖(Real.sqrt (n : ℝ) : ℂ) * A‖ ≤ 384 * M * E8 * t ∧
      ‖(Real.sqrt (n : ℝ) : ℂ) * A - (-(Complex.I * (t : ℂ) * (γ : ℂ)))‖ ≤
        600 * M ^ 3 * E8 * ε * (t + t ^ 2) := by
  intro γ κ M E8 u W₀ Z₀ φ K2 A ε
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrn_pos := Real.sqrt_pos.mpr hn_pos; have hrn_sq := Real.sq_sqrt hn_pos.le
  obtain ⟨hM, hx_le, hγ_le, _, hk2, _⟩ := abs_M_bounds_lf hR (γ := γ) (κ := κ) hx
  have hε0 : 0 ≤ ε := by positivity
  have hE8 : 1 ≤ E8 := by
    dsimp [E8]; linarith [integral_nonneg (μ := P) fun ω ↦ pow_nonneg (abs_nonneg (Y ω)) 8]
  have hYk (k : ℕ) (hk : k ≤ 8) : Integrable (fun ω ↦ Y ω ^ k) P :=
    integrable_pow_of_memLp_lf hY8 hk
  have hBds (ω : Ω) := abs_studentizedSummand_y_bounds (by omega : 1 ≤ n) hR hx (γ := γ) (κ := κ)
    (Y ω)
  obtain ⟨hE8_int, hE8_val⟩ := integrable_one_add_abs_pow8_lf hY8
  have hW_aem : AEStronglyMeasurable W₀ P := by
    simp only [W₀, studentizedSummand_apply]
    exact (hY8.aestronglyMeasurable.const_mul _).sub
      (((hY8.aestronglyMeasurable.pow 2).sub
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ ↦ (1 : ℝ)) P)).const_mul _)
  have hZ1_r : Integrable Z₀ P := (hYk 2 (by norm_num)).sub (integrable_const 1)
  have hZ2r_int : Integrable (fun ω ↦ Z₀ ω ^ 2) P := by
    rw [show (fun ω ↦ Z₀ ω ^ 2) = fun ω ↦ Y ω ^ 4 - 2 * Y ω ^ 2 + 1 from
      funext fun ω ↦ by dsimp [Z₀]; ring]
    exact ((hYk 4 (by norm_num)).sub ((hYk 2 (by norm_num)).const_mul 2)).add (integrable_const 1)
  have heW_int := integrable_cexp_mul_ofReal u hW_aem (integrable_const (1 : ℝ))
  have hZ1_int : Integrable (fun ω ↦ (Z₀ ω : ℂ)) P :=
    (Complex.ofRealCLM.integrable_comp hZ1_r).congr (ae_of_all _ fun _ ↦ rfl)
  have hZ2_int : Integrable (fun ω ↦ ((Z₀ ω ^ 2 : ℝ) : ℂ)) P :=
    (Complex.ofRealCLM.integrable_comp hZ2r_int).congr (ae_of_all _ fun _ ↦ rfl)
  have heZ1_int := integrable_cexp_mul_ofReal u hW_aem hZ1_r
  have heZ2_int := integrable_cexp_mul_ofReal u hW_aem hZ2r_int
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have h1_phi : ‖1 - φ‖ ≤ 384 * M * E8 * ε * t := by
    have hb := norm_integral_cexp_sub_one_mul_le hu_nn heW_int
      (integrable_const ((1 : ℝ) : ℂ)) hE8_int fun ω ↦ (hBds ω).1
    simp only [Complex.ofReal_one, mul_one, integral_const, probReal_univ, one_smul] at hb
    rw [hE8_val, norm_sub_rev] at hb; exact hb.trans_eq (by dsimp [u, ε, E8]; ring)
  have hZ2_eq : ∫ ω, Z₀ ω ^ 2 ∂P = κ + 2 := by
    have hi1 : Integrable (fun ω ↦ Y ω ^ 4 - 2 * Y ω ^ 2) P :=
      (hYk 4 (by norm_num)).sub ((hYk 2 (by norm_num)).const_mul 2)
    rw [show (fun ω ↦ Z₀ ω ^ 2) = fun ω ↦ (Y ω ^ 4 - 2 * Y ω ^ 2) + 1 from
        funext fun ω ↦ by dsimp only [Z₀]; ring,
      integral_add hi1 (integrable_const 1),
      integral_sub (hYk 4 (by norm_num)) ((hYk 2 (by norm_num)).const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul, hmean2]; dsimp only [κ]; ring
  have hEZ2_val : ∫ ω, ((Z₀ ω ^ 2 : ℝ) : ℂ) ∂P = ((κ + 2 : ℝ) : ℂ) := by
    have hof : ∫ ω, ((Z₀ ω ^ 2 : ℝ) : ℂ) ∂P = ((∫ ω, Z₀ ω ^ 2 ∂P : ℝ) : ℂ) := integral_ofReal
    rw [hof, hZ2_eq]
  have hdiag_diff : ‖K2 - ((κ + 2 : ℝ) : ℂ)‖ ≤ 384 * M * E8 * ε * t := by
    have hb := norm_integral_cexp_sub_one_mul_le hu_nn heZ2_int hZ2_int hE8_int
      fun ω ↦ (hBds ω).2.1
    rw [hEZ2_val, hE8_val] at hb
    rw [show K2 = ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (W₀ ω : ℂ)) * ((Z₀ ω ^ 2 : ℝ) : ℂ) ∂P
      from by dsimp only [K2]; simp_rw [← Complex.ofReal_pow]]
    exact hb.trans_eq (by dsimp [u, ε, E8]; ring)
  have hEZ1_0 : ∫ ω, (Z₀ ω : ℂ) ∂P = 0 := by
    have h0 : ∫ ω, Z₀ ω ∂P = 0 := by
      rw [show Z₀ = fun ω ↦ Y ω ^ 2 - 1 from rfl,
        integral_sub (hYk 2 (by norm_num)) (integrable_const 1),
        hmean2, integral_const, probReal_univ, one_smul, sub_self]
    have hof : ∫ ω, (Z₀ ω : ℂ) ∂P = ((∫ ω, Z₀ ω ∂P : ℝ) : ℂ) := integral_ofReal
    rw [hof, h0, Complex.ofReal_zero]
  have hA_norm : ‖(Real.sqrt (n : ℝ) : ℂ) * A‖ ≤ 384 * M * E8 * t := by
    have hb := norm_integral_cexp_sub_one_mul_le hu_nn heZ1_int hZ1_int hE8_int
      fun ω ↦ (hBds ω).2.2.1
    rw [hEZ1_0, sub_zero, hE8_val] at hb
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le]
    exact (mul_le_mul_of_nonneg_left hb hrn_pos.le).trans_eq (by
      rw [show Real.sqrt (n : ℝ) * (u * (384 * M) * (1 + ∫ ω, |Y ω| ^ 8 ∂P)) =
          (Real.sqrt (n : ℝ) * u) * (384 * M * E8) by dsimp [E8]; ring,
        show Real.sqrt (n : ℝ) * u = t by dsimp [u]; exact mul_div_cancel₀ _ hrn_pos.ne']
      ring)
  refine ⟨h1_phi, hdiag_diff, hA_norm, ?_⟩
  let δ := Real.sqrt (1 + x ^ 2 / (n : ℝ)) - 1; let a := -Real.sqrt (1 + x ^ 2 / (n : ℝ))
  let b := -x / (2 * Real.sqrt (n : ℝ))
  have hY1_int : Integrable (fun ω ↦ Y ω) P :=
    (hYk 1 (by norm_num)).congr (ae_of_all _ fun _ ↦ pow_one _)
  have hWZ_val : ∫ ω, (W₀ ω * Z₀ ω : ℝ) ∂P = a * γ + b * (κ + 2) := by
    have hsub31 : Integrable (fun ω ↦ Y ω ^ 3 - Y ω) P := (hYk 3 (by norm_num)).sub hY1_int
    rw [show (fun ω ↦ W₀ ω * Z₀ ω) = fun ω ↦ a * (Y ω ^ 3 - Y ω) + b * Z₀ ω ^ 2 from
      funext fun ω ↦ by dsimp only [W₀, Z₀, a, b]; rw [studentizedSummand_apply]; ring]
    rw [integral_add (hsub31.const_mul a) (hZ2r_int.const_mul b),
      integral_const_mul, integral_const_mul, integral_sub (hYk 3 (by norm_num)) hY1_int,
      hmean, sub_zero, hZ2_eq]
  have hWZ_r : Integrable (fun ω ↦ W₀ ω * Z₀ ω) P :=
    (hE8_int.const_mul (384 * M)).mono'
      (hW_aem.mul ((hY8.aestronglyMeasurable.pow 2).sub
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ ↦ (1 : ℝ)) P)))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        dsimp only [M, W₀, Z₀]; exact (hBds ω).2.2.1)
  have hlin_int : Integrable (fun ω ↦ Complex.I * (u : ℂ) * (W₀ ω : ℂ) * (Z₀ ω : ℂ)) P :=
    ((Complex.ofRealCLM.integrable_comp hWZ_r).const_mul (Complex.I * (u : ℂ))).congr
      (ae_of_all _ fun _ ↦ by dsimp only [Complex.ofRealCLM_apply]; push_cast; ring)
  have hrem : ‖A - Complex.I * (u : ℂ) * ((a * γ + b * (κ + 2) : ℝ) : ℂ)‖ ≤
      576 * M ^ 2 * E8 * ε ^ 2 * t ^ 2 := by
    have h01 : Integrable (fun ω ↦ (Z₀ ω : ℂ) + Complex.I * (u : ℂ) * (W₀ ω : ℂ) * (Z₀ ω : ℂ))
        P := hZ1_int.add hlin_int
    have hi_lin : ∫ ω, Complex.I * (u : ℂ) * (W₀ ω : ℂ) * (Z₀ ω : ℂ) ∂P =
        Complex.I * (u : ℂ) * ((a * γ + b * (κ + 2) : ℝ) : ℂ) := by
      simp_rw [mul_assoc]; rw [integral_const_mul, integral_const_mul]
      simp_rw [← Complex.ofReal_mul]
      have hof : ∫ ω, ((W₀ ω * Z₀ ω : ℝ) : ℂ) ∂P = ((∫ ω, W₀ ω * Z₀ ω ∂P : ℝ) : ℂ) :=
        integral_ofReal
      rw [hof, hWZ_val]; push_cast; ring
    have h01_val : ∫ ω, ((Z₀ ω : ℂ) + Complex.I * (u : ℂ) * (W₀ ω : ℂ) * (Z₀ ω : ℂ)) ∂P =
        Complex.I * (u : ℂ) * ((a * γ + b * (κ + 2) : ℝ) : ℂ) := by
      have hadd := integral_add hZ1_int hlin_int
      change ∫ ω, (Z₀ ω : ℂ) + Complex.I * (u : ℂ) * (W₀ ω : ℂ) * (Z₀ ω : ℂ) ∂P = _ at hadd
      rw [hadd, hEZ1_0, zero_add, hi_lin]
    rw [← h01_val, ← integral_sub heZ1_int h01]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (heZ1_int.sub h01).norm
      (hE8_int.const_mul (576 * M ^ 2 * ε ^ 2 * t ^ 2)) fun ω ↦ ?_).trans
      (by rw [integral_const_mul, hE8_val]; exact le_of_eq (by dsimp [E8]; ring)))
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [show Complex.exp (Complex.I * (u : ℂ) * (W₀ ω : ℂ)) * (Z₀ ω : ℂ) -
        ((Z₀ ω : ℂ) + Complex.I * (u : ℂ) * (W₀ ω : ℂ) * (Z₀ ω : ℂ)) =
        (Complex.exp (Complex.I * ((u * W₀ ω : ℝ) : ℂ)) -
          (1 + Complex.I * ((u * W₀ ω : ℝ) : ℂ))) * (Z₀ ω : ℂ) by
        rw [mul_assoc Complex.I, ← Complex.ofReal_mul]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_exp_I_mul_sub_sum_range_le 1 (u * W₀ ω)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at h1
    simp only [Nat.cast_one, Nat.cast_ofNat, div_one] at h1
    refine (mul_le_mul h1 le_rfl (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1 + 1 : ℕ) = 2 by rfl, abs_mul, mul_pow, abs_of_nonneg hu_nn, sq_abs,
      show (u ^ 2 * W₀ ω ^ 2 / 2) * |Z₀ ω| = (u ^ 2 / 2) * (W₀ ω ^ 2 * |Z₀ ω|) by ring]
    exact (mul_le_mul_of_nonneg_left (hBds ω).2.2.2 (by positivity)).trans_eq
      (by dsimp [u, ε]; rw [div_pow, hrn_sq, inv_pow, Real.sq_sqrt hn_pos.le]; ring)
  have hδ : |δ| ≤ M ^ 2 * ε ^ 2 := by
    have hδ0 : 0 ≤ δ :=
      sub_nonneg.mpr (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
    rw [abs_of_nonneg hδ0, show ε ^ 2 = (n : ℝ)⁻¹ by dsimp [ε]; rw [inv_pow, hrn_sq]]
    have hsq : Real.sqrt (1 + x ^ 2 / (n : ℝ)) ≤ 1 + x ^ 2 / (n : ℝ) := Real.sqrt_le_iff.mpr
      ⟨by positivity, by linarith [sq_nonneg (x ^ 2 / (n : ℝ)), div_nonneg (sq_nonneg x) hn_pos.le]⟩
    have hx2 : x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs x]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx_le
    exact (show δ ≤ x ^ 2 * (n : ℝ)⁻¹ by dsimp [δ]; linarith [div_eq_mul_inv (x ^ 2) (n : ℝ)]).trans
      (mul_le_mul_of_nonneg_right hx2 (inv_nonneg.mpr hn_pos.le))
  have hsplit : (Real.sqrt (n : ℝ) : ℂ) * A - (-(Complex.I * (t : ℂ) * (γ : ℂ))) =
      (Real.sqrt (n : ℝ) : ℂ) * (A - Complex.I * (u : ℂ) * ((a * γ + b * (κ + 2) : ℝ) : ℂ)) +
        Complex.I * (t : ℂ) * (((-δ * γ + b * (κ + 2) : ℝ) : ℂ)) := by
    have hru : (Real.sqrt (n : ℝ) : ℂ) * (u : ℂ) = (t : ℂ) := by
      dsimp [u]; rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hrn_pos.ne']
    have ha1 : a + 1 = -δ := by dsimp [a, δ]; ring
    rw [← ha1, ← hru, mul_sub]; push_cast; ring
  have hlin_b : ‖Complex.I * (t : ℂ) * (((-δ * γ + b * (κ + 2) : ℝ) : ℂ))‖ ≤
      3 * M ^ 3 * E8 * ε * t := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
    have hε1 : ε ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n)))
    have h1 : |-δ * γ| ≤ M ^ 3 * ε := by
      rw [abs_mul, abs_neg]
      have hme :=
        (mul_M_eps_le_lf hM hε0 hε1 3 3 2 1 le_rfl (by norm_num)).trans_eq (by rw [pow_one])
      dsimp [M] at hme ⊢
      exact (mul_le_mul hδ hγ_le (abs_nonneg _) (by positivity)).trans (by
        calc M ^ 2 * ε ^ 2 * M = M ^ 3 * ε ^ 2 := by ring
          _ ≤ M ^ 3 * ε := by simpa [M] using hme)
    have h2 : |b * (κ + 2)| ≤ 2 * M ^ 3 * ε := by
      have hb_le : |b| ≤ M * ε := by
        rw [show b = -x / 2 * ε by dsimp [b, ε]; ring, abs_mul, abs_div, abs_neg, abs_two,
          abs_of_nonneg hε0]
        exact mul_le_mul_of_nonneg_right (by linarith only [hx_le, abs_nonneg x]) hε0
      have h23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
      rw [abs_mul]; calc |b| * |κ + 2| ≤ (M * ε) * (2 * M) := by gcongr
        _ = 2 * M ^ 2 * ε := by ring
        _ ≤ 2 * M ^ 3 * ε := by gcongr
    rw [mul_comm t]
    calc |(-δ * γ + b * (κ + 2))| * t
        ≤ (|-δ * γ| + |b * (κ + 2)|) * t := by gcongr; exact abs_add_le _ _
      _ ≤ (M ^ 3 * ε + 2 * M ^ 3 * ε) * t := by gcongr
      _ = 3 * M ^ 3 * 1 * ε * t := by ring
      _ ≤ 3 * M ^ 3 * E8 * ε * t := by gcongr
  have hrem_n : ‖(Real.sqrt (n : ℝ) : ℂ) *
      (A - Complex.I * (u : ℂ) * ((a * γ + b * (κ + 2) : ℝ) : ℂ))‖ ≤
      576 * M ^ 3 * E8 * ε * t ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le]
    have hsq_inv : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
      field_simp [hrn_pos.ne', hn_pos.ne']; exact hrn_sq
    have h1 : Real.sqrt (n : ℝ) * (576 * M ^ 2 * E8 * ε ^ 2 * t ^ 2) =
        576 * M ^ 2 * E8 * ε * t ^ 2 := by
      dsimp [ε]; rw [inv_pow, hrn_sq,
        show Real.sqrt (n : ℝ) * (576 * M ^ 2 * E8 * (n : ℝ)⁻¹ * t ^ 2) =
          (Real.sqrt (n : ℝ) * (n : ℝ)⁻¹) * (576 * M ^ 2 * E8 * t ^ 2) by ring, hsq_inv]; ring
    have h2 := (mul_le_mul_of_nonneg_left hrem hrn_pos.le).trans_eq h1
    have h23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
    exact h2.trans (by gcongr)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  calc ‖(Real.sqrt (n : ℝ) : ℂ) *
          (A - Complex.I * (u : ℂ) * ((a * γ + b * (κ + 2) : ℝ) : ℂ))‖ +
        ‖Complex.I * (t : ℂ) * (((-δ * γ + b * (κ + 2) : ℝ) : ℂ))‖
      ≤ 576 * M ^ 3 * E8 * ε * t ^ 2 + 3 * M ^ 3 * E8 * ε * t := add_le_add hrem_n hlin_b
    _ ≤ 600 * M ^ 3 * E8 * ε * t ^ 2 + 600 * M ^ 3 * E8 * ε * t := by gcongr <;> norm_num
    _ = 600 * M ^ 3 * E8 * ε * (t + t ^ 2) := by ring

private lemma norm_quad_moment_diag_sub_le {M E8 ε t ec : ℝ} {K2 φ e0 : ℂ} {κ : ℝ} {n : ℕ}
    (hM : 1 ≤ M) (hE8 : 1 ≤ E8) (hε0 : 0 ≤ ε) (hec : 0 ≤ ec) (hk2 : |κ + 2| ≤ 2 * M)
    (hdiag : ‖K2 - ((κ + 2 : ℝ) : ℂ)‖ ≤ 384 * M * E8 * ε * t) (ht : 0 ≤ t)
    (hphi_nm1 : ‖φ ^ (n - 1)‖ ≤ ec)
    (hphi_nm1_d : ‖φ ^ (n - 1) - e0‖ ≤ 265384 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec) :
    ‖(K2 - ((κ + 2 : ℝ) : ℂ)) * φ ^ (n - 1) + ((κ + 2 : ℝ) : ℂ) * (φ ^ (n - 1) - e0)‖ ≤
      1061920 * (M ^ 11 * E8 ^ 2 * ε * (1 + t ^ 14) * ec) := by
  let B := M ^ 11 * E8 ^ 2 * ε * (1 + t ^ 14) * ec
  have h12_14 : 1 + t ^ 12 ≤ 2 * (1 + t ^ 14) := by
    linarith only [pow_le_one_add_lf ht (k := 12) (m := 14) (by norm_num), pow_nonneg ht 14]
  have hM1 : M ≤ M ^ 11 := by simpa using pow_le_pow_right₀ hM (by norm_num : 1 ≤ 11)
  have hM10 : M ^ 10 ≤ M ^ 11 := pow_le_pow_right₀ hM (by norm_num)
  have hE : E8 ≤ E8 ^ 2 := le_self_pow₀ hE8 (by norm_num)
  have h1E : 1 ≤ E8 ^ 2 := one_le_pow₀ hE8
  have ht1 : t ≤ 1 + t ^ 14 := by
    simpa only [pow_one] using pow_le_one_add_lf ht (k := 1) (m := 14) (by norm_num)
  have hd1 : ‖(K2 - ((κ + 2 : ℝ) : ℂ)) * φ ^ (n - 1)‖ ≤ 384 * B :=
    (norm_mul_le _ _).trans ((mul_le_mul hdiag hphi_nm1 (norm_nonneg _) (by positivity)).trans (by
      calc 384 * M * E8 * ε * t * ec ≤ 384 * M ^ 11 * E8 ^ 2 * ε * (1 + t ^ 14) * ec := by gcongr
        _ = 384 * B := by dsimp [B]; ring))
  have hk2c : ‖((κ + 2 : ℝ) : ℂ)‖ ≤ 2 * M := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hk2
  have hd2 : ‖((κ + 2 : ℝ) : ℂ) * (φ ^ (n - 1) - e0)‖ ≤ 1061536 * B :=
    (norm_mul_le _ _).trans ((mul_le_mul hk2c hphi_nm1_d (norm_nonneg _) (by positivity)).trans (by
      calc 2 * M * (265384 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec)
          = 530768 * M ^ 10 * E8 * ε * (1 + t ^ 12) * ec := by ring
        _ ≤ 530768 * M ^ 11 * E8 ^ 2 * ε * (2 * (1 + t ^ 14)) * ec := by gcongr
        _ = 1061536 * B := by dsimp [B]; ring))
  exact (norm_add_le _ _).trans (by linarith only [hd1, hd2])

private lemma norm_quad_moment_off_sub_le {M E8 ε t ec : ℝ} {S G φ e0 : ℂ} {n : ℕ}
    (hn : 4 ≤ n) (hM : 1 ≤ M) (hE8 : 1 ≤ E8) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεn : (n : ℝ)⁻¹ = ε ^ 2) (hec : 0 ≤ ec) (ht : 0 ≤ t)
    (hA_norm : ‖S‖ ≤ 384 * M * E8 * t) (hG_norm : ‖G‖ ≤ M * t)
    (hA_diff : ‖S - G‖ ≤ 600 * M ^ 3 * E8 * ε * (t + t ^ 2))
    (hphi_nm2 : ‖φ ^ (n - 2)‖ ≤ ec)
    (hphi_nm2_d : ‖φ ^ (n - 2) - e0‖ ≤ 265768 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec) :
    ‖((((n - 1 : ℝ) / (n : ℝ) : ℝ) : ℂ) - 1) * S ^ 2 * φ ^ (n - 2) +
        (S ^ 2 - G ^ 2) * φ ^ (n - 2) + G ^ 2 * (φ ^ (n - 2) - e0)‖ ≤
      1140992 * (M ^ 11 * E8 ^ 2 * ε * (1 + t ^ 14) * ec) := by
  let B := M ^ 11 * E8 ^ 2 * ε * (1 + t ^ 14) * ec
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM2 : M ^ 2 ≤ M ^ 11 := pow_le_pow_right₀ hM (by norm_num)
  have hM4 : M ^ 4 ≤ M ^ 11 := pow_le_pow_right₀ hM (by norm_num)
  have hE : E8 ≤ E8 ^ 2 := le_self_pow₀ hE8 (by norm_num)
  have h1E : 1 ≤ E8 ^ 2 := one_le_pow₀ hE8
  have hε21 : ε ^ 2 ≤ ε := sq ε ▸ mul_le_of_le_one_right hε0 hε1
  have ho1 : ‖((((n - 1 : ℝ) / (n : ℝ) : ℝ) : ℂ) - 1) * S ^ 2 * φ ^ (n - 2)‖ ≤ 147456 * B := by
    have hn1 : ‖((((n - 1 : ℝ) / (n : ℝ) : ℝ) : ℂ) - 1)‖ = ε ^ 2 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hsub : ((n - 1 : ℝ) / (n : ℝ) - 1) = -((n : ℝ)⁻¹) := by
        field_simp [hn_pos.ne']; ring
      rw [hsub, abs_neg, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), hεn]
    have ht2 := pow_le_one_add_lf ht (k := 2) (m := 14) (by norm_num)
    refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul hn1.le ((norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) hA_norm 2)) (norm_nonneg _) (by positivity)))
      (norm_nonneg _))).trans ?_
    calc ε ^ 2 * (384 * M * E8 * t) ^ 2 * ‖φ ^ (n - 2)‖
        ≤ ε * (147456 * M ^ 2 * E8 ^ 2 * t ^ 2) * ec := by
          rw [mul_pow, mul_pow, mul_pow, show (384 : ℝ) ^ 2 = 147456 by norm_num]; gcongr
      _ ≤ ε * (147456 * M ^ 11 * E8 ^ 2 * (1 + t ^ 14)) * ec := by gcongr
      _ = 147456 * B := by dsimp [B]; ring
  have ho2 : ‖(S ^ 2 - G ^ 2) * φ ^ (n - 2)‖ ≤ 462000 * B := by
    have hSG : ‖S + G‖ ≤ 385 * M * E8 * t := (norm_add_le S G).trans (by
      calc ‖S‖ + ‖G‖ ≤ 384 * M * E8 * t + M * t := add_le_add hA_norm hG_norm
        _ ≤ 384 * M * E8 * t + M * E8 * t := by
            gcongr; exact le_mul_of_one_le_right (zero_le_one.trans hM) hE8
        _ = 385 * M * E8 * t := by ring)
    have ht23 : (t + t ^ 2) * t ≤ 2 * (1 + t ^ 14) := by
      rw [add_mul, sq]
      linarith only [pow_le_one_add_lf ht (k := 2) (m := 14) (by norm_num),
        pow_le_one_add_lf ht (k := 3) (m := 14) (by norm_num)]
    rw [show S ^ 2 - G ^ 2 = (S - G) * (S + G) by ring]
    refine ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hA_diff hSG (norm_nonneg _) (by positivity))) hphi_nm2 (norm_nonneg _)
      (by positivity))).trans ?_
    calc 600 * M ^ 3 * E8 * ε * (t + t ^ 2) * (385 * M * E8 * t) * ec
        = 231000 * M ^ 4 * E8 ^ 2 * ε * ((t + t ^ 2) * t) * ec := by ring
      _ ≤ 231000 * M ^ 11 * E8 ^ 2 * ε * (2 * (1 + t ^ 14)) * ec := by gcongr
      _ = 462000 * B := by dsimp [B]; ring
  have ho3 : ‖G ^ 2 * (φ ^ (n - 2) - e0)‖ ≤ 531536 * B := by
    have ht212 : t ^ 2 * (1 + t ^ 12) ≤ 2 * (1 + t ^ 14) := by
      have ht2 := pow_le_one_add_lf ht (k := 2) (m := 14) (by norm_num)
      rw [mul_add, mul_one, ← pow_add, show (2 : ℕ) + 12 = 14 by norm_num]
      linarith only [ht2]
    have hG2 : ‖G ^ 2‖ ≤ (M * t) ^ 2 :=
      (norm_pow G 2).trans_le (pow_le_pow_left₀ (norm_nonneg _) hG_norm 2)
    refine (norm_mul_le _ _).trans
      ((mul_le_mul hG2 hphi_nm2_d (norm_nonneg _) (by positivity)).trans ?_)
    calc (M * t) ^ 2 * (265768 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec)
        = 265768 * M ^ 11 * E8 * ε * (t ^ 2 * (1 + t ^ 12)) * ec := by ring
      _ ≤ 265768 * M ^ 11 * E8 ^ 2 * ε * (2 * (1 + t ^ 14)) * ec := by gcongr
      _ = 531536 * B := by dsimp [B]; ring
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (by linarith only [ho1, ho2, ho3])

private lemma norm_quad_moment_pure_aux {n : ℕ} (hn : 4 ≤ n) {M E8 ε t ec κ γ : ℝ}
    {K2 A φ e0 : ℂ} (hM : 1 ≤ M) (hE8 : 1 ≤ E8) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεn : (n : ℝ)⁻¹ = ε ^ 2) (hec : 0 ≤ ec)
    (ht : 0 < t) (hk2 : |κ + 2| ≤ 2 * M) (hγ_le : |γ| ≤ M)
    (he0 : e0 = Complex.exp (-((t : ℂ) ^ 2 / 2)))
    (hphi_nm1 : ‖φ ^ (n - 1)‖ ≤ ec) (hphi_nm2 : ‖φ ^ (n - 2)‖ ≤ ec)
    (hpow : ‖φ ^ n - e0‖ ≤ 265000 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec)
    (h1_phi : ‖1 - φ‖ ≤ 384 * M * E8 * ε * t)
    (hdiag_diff : ‖K2 - ((κ + 2 : ℝ) : ℂ)‖ ≤ 384 * M * E8 * ε * t)
    (hA_norm : ‖(Real.sqrt (n : ℝ) : ℂ) * A‖ ≤ 384 * M * E8 * t)
    (hA_diff : ‖(Real.sqrt (n : ℝ) : ℂ) * A - (-(Complex.I * (t : ℂ) * (γ : ℂ)))‖ ≤
      600 * M ^ 3 * E8 * ε * (t + t ^ 2)) :
    ‖(K2 * φ ^ (n - 1) + (((n - 1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * (n : ℂ) * A ^ 2 * φ ^ (n - 2)) -
        Real.exp (-t ^ 2 / 2) * (((κ + 2 : ℝ) : ℂ) +
          (Complex.I * (t : ℂ)) ^ 2 * ((γ : ℂ) ^ 2))‖ ≤
      2800000 * M ^ 11 * E8 ^ 2 * ε * (1 + t ^ 14) * ec := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  let S := (Real.sqrt (n : ℝ) : ℂ) * A; let G := -(Complex.I * (t : ℂ) * (γ : ℂ))
  have hM19 : M ≤ M ^ 9 := by simpa using pow_le_pow_right₀ hM (by norm_num : 1 ≤ 9)
  have ht12 : t ≤ 1 + t ^ 12 := by
    simpa only [pow_one] using pow_le_one_add_lf ht.le (k := 1) (m := 12) (by norm_num)
  have hphi_step {m : ℕ} {C₁ : ℝ}
      (hpm1 : ‖φ ^ (m + 1) - e0‖ ≤ C₁ * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec)
      (hpm : ‖φ ^ m‖ ≤ ec) : ‖φ ^ m - e0‖ ≤ (C₁ + 384) * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec := by
    rw [show φ ^ m - e0 = (φ ^ (m + 1) - e0) + φ ^ m * (1 - φ) by rw [pow_succ]; ring]
    have h1p : ‖φ ^ m‖ * ‖1 - φ‖ ≤ 384 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec := by
      have hmul := mul_le_mul hpm h1_phi (norm_nonneg _) hec
      calc ‖φ ^ m‖ * ‖1 - φ‖ ≤ ec * (384 * M * E8 * ε * t) := hmul
        _ ≤ ec * (384 * M ^ 9 * E8 * ε * (1 + t ^ 12)) := by gcongr
        _ = _ := by ring
    exact (norm_add_le _ _).trans (by linarith only [hpm1, (norm_mul_le _ _).trans h1p])
  have hpow' : ‖φ ^ (n - 1 + 1) - e0‖ ≤ 265000 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact hpow
  have hphi_nm1_d : ‖φ ^ (n - 1) - e0‖ ≤ 265384 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec :=
    (hphi_step hpow' hphi_nm1).trans_eq (by ring)
  have hphi_nm2_d : ‖φ ^ (n - 2) - e0‖ ≤ 265768 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec :=
    (hphi_step ((show n - 2 + 1 = n - 1 by omega) ▸ hphi_nm1_d) hphi_nm2).trans_eq (by ring)
  have hG_norm : ‖G‖ ≤ M * t := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left hγ_le ht.le).trans_eq (mul_comm _ _)
  have hoff_eq : (((n - 1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * (n : ℂ) * A ^ 2 * φ ^ (n - 2) =
      (((n - 1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * S ^ 2 * φ ^ (n - 2) := by
    dsimp only [S]; rw [mul_pow, show (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) by
      rw [← Complex.ofReal_pow, hrn_sq, Complex.ofReal_natCast]]; ring
  have he_eq : ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) = e0 := by
    rw [he0, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hoff_eq, ← (show G ^ 2 = (Complex.I * (t : ℂ)) ^ 2 * (γ : ℂ) ^ 2 by dsimp only [G]; ring),
    he_eq,
    show K2 * φ ^ (n - 1) + (((n - 1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * S ^ 2 * φ ^ (n - 2) -
      e0 * (((κ + 2 : ℝ) : ℂ) + G ^ 2) =
      ((K2 - ((κ + 2 : ℝ) : ℂ)) * φ ^ (n - 1) + ((κ + 2 : ℝ) : ℂ) * (φ ^ (n - 1) - e0)) +
      (((((n - 1 : ℝ) / (n : ℝ) : ℝ) : ℂ) - 1) * S ^ 2 * φ ^ (n - 2) +
        (S ^ 2 - G ^ 2) * φ ^ (n - 2) + G ^ 2 * (φ ^ (n - 2) - e0)) by ring]
  have hd := norm_quad_moment_diag_sub_le hM hE8 hε0 hec hk2 hdiag_diff ht.le hphi_nm1 hphi_nm1_d
  have ho := norm_quad_moment_off_sub_le hn hM hE8 hε0 hε1 hεn hec ht.le hA_norm hG_norm hA_diff
    hphi_nm2 hphi_nm2_d
  have hB : 0 ≤ M ^ 11 * E8 ^ 2 * ε * (1 + t ^ 14) * ec := by positivity
  exact ((norm_add_le _ _).trans (add_le_add hd ho)).trans (by linarith only [hB])

private lemma norm_quad_moment_terms_sub_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY8 : MemLp Y 8 P)
    (hmean : ∫ ω, Y ω ∂P = 0) (hmean2 : ∫ ω, Y ω ^ 2 ∂P = 1) {R c_star : ℝ}
    (hR : 0 < R) (hc_pos : 0 < c_star) {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R)
    {t : ℝ} (ht : 0 < t)
    (hphi : ‖∫ ω, Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (studentizedSummand n x (Y ω) : ℂ)) ∂P‖ ≤ Real.exp (-c_star * t ^ 2 / (n : ℝ)))
    (hpow : ‖(∫ ω, Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        (studentizedSummand n x (Y ω) : ℂ)) ∂P) ^ n - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤
      265000 * (|∫ ω, Y ω ^ 3 ∂P| + |(∫ ω, Y ω ^ 4 ∂P) - 3| + R + 1) ^ 9 *
        (1 + ∫ ω, |Y ω| ^ 8 ∂P) * (Real.sqrt (n : ℝ))⁻¹ * (1 + t ^ 12) *
        Real.exp (-(c_star / 2) * t ^ 2)) :
    let γ := ∫ ω, Y ω ^ 3 ∂P; let κ := (∫ ω, Y ω ^ 4 ∂P) - 3
    let M := |γ| + |κ| + R + 1; let E8 := 1 + ∫ ω, |Y ω| ^ 8 ∂P
    let u := t / Real.sqrt (n : ℝ)
    let φ := ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (studentizedSummand n x (Y ω) : ℂ)) ∂P
    let Z₀ : Ω → ℝ := fun ω ↦ Y ω ^ 2 - 1
    let diag := (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (studentizedSummand n x (Y ω) : ℂ)) *
      ((Z₀ ω : ℝ) : ℂ) ^ 2 ∂P) * φ ^ (n - 1)
    let off := (((n - 1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * (n : ℂ) *
      (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (studentizedSummand n x (Y ω) : ℂ)) *
        (Z₀ ω : ℂ) ∂P) ^ 2 * φ ^ (n - 2)
    ‖(diag + off) - Real.exp (-t ^ 2 / 2) * (((κ + 2 : ℝ) : ℂ) +
        (Complex.I * (t : ℂ)) ^ 2 * ((γ : ℂ) ^ 2))‖ ≤
      2800000 * M ^ 11 * E8 ^ 2 * (Real.sqrt (n : ℝ))⁻¹ * (1 + t ^ 14) *
        Real.exp (-(c_star / 2) * t ^ 2) := by
  intro γ κ M E8 u φ Z₀ diag off
  obtain ⟨hn_pos, _, hrn_sq, hε0, hε1, hεn⟩ := sqrt_inv_facts_lf (by omega : 1 ≤ n)
  obtain ⟨hM, _, hγ_le, _, hk2, _⟩ := abs_M_bounds_lf hR (γ := γ) (κ := κ) hx
  have hE8 : 1 ≤ E8 := by
    dsimp only [E8]
    linarith [integral_nonneg (μ := P) fun ω ↦ pow_nonneg (abs_nonneg (Y ω)) 8]
  obtain ⟨h1_phi, hdiag_diff, hA_norm, hA_diff⟩ :=
    norm_single_step_moment_bounds hY8 hmean hmean2 hR hn hx ht
  have hphi_nm1 := norm_exp_decay_half_lf (k := 1) hc_pos hn_pos (by omega : n ≤ 2 * (n - 1)) hphi
  have hphi_nm2 := norm_exp_decay_half_lf (k := 2) hc_pos hn_pos (by omega : n ≤ 2 * (n - 2)) hphi
  exact norm_quad_moment_pure_aux hn hM hE8 hε0 hε1 hεn (Real.exp_pos _).le ht hk2
    hγ_le rfl hphi_nm1 hphi_nm2 hpow h1_phi hdiag_diff hA_norm hA_diff

private lemma integral_one_add_pow14_mul_exp_le {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (f : ℝ → ℝ) (T : ℝ) (hfm : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)))
    (hf : ∀ t ∈ Ioc 0 T, 0 ≤ f t ∧ f t ≤ C * (1 + t ^ 14) * Real.exp (-b * t ^ 2)) :
    IntegrableOn f (Ioc 0 T) ∧
      ∫ t in Ioc 0 T, f t ≤ C * (1 + (2 / b) ^ 7 * 5040) * (Real.sqrt (Real.pi / (b / 2)) / 2) := by
  have hb2 : 0 < b / 2 := half_pos hb
  have hpow14 (t : ℝ) : (1 + t ^ 14) * Real.exp (-b * t ^ 2) ≤
      (1 + (2 / b) ^ 7 * 5040) * Real.exp (-(b / 2) * t ^ 2) := by
    let u := (b / 2) * t ^ 2; have hu : 0 ≤ u := by positivity
    have ht14 : t ^ 14 = (2 / b) ^ 7 * 5040 * (u ^ 7 / ((7 : ℕ).factorial : ℝ)) := by
      have : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
      dsimp [u]; rw [this]; field_simp [hb.ne']
    have hsum : 1 + t ^ 14 ≤ (1 + (2 / b) ^ 7 * 5040) * Real.exp u := by
      linarith [Real.one_le_exp hu, mul_le_mul_of_nonneg_left
        (Real.pow_div_factorial_le_exp u hu 7) (by positivity : 0 ≤ (2 / b) ^ 7 * 5040), ht14]
    exact (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [u]; ring)
  let C' := C * (1 + (2 / b) ^ 7 * 5040)
  have hg : IntegrableOn (fun t : ℝ ↦ C' * Real.exp (-(b / 2) * t ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hb2).const_mul C').integrableOn
  have hle t (ht : t ∈ Ioc 0 T) : f t ≤ C' * Real.exp (-(b / 2) * t ^ 2) :=
    ((hf t ht).2.trans_eq (mul_assoc _ _ _)).trans
      ((mul_le_mul_of_nonneg_left (hpow14 t) hC).trans_eq (by dsimp [C']; ring))
  have hfi : IntegrableOn f (Ioc 0 T) := (hg.mono_set Ioc_subset_Ioi_self).mono' hfm
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
      rw [Real.norm_of_nonneg (hf t ht).1]; exact hle t ht)
  refine ⟨hfi, (setIntegral_mono_on hfi (hg.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    hle).trans ((setIntegral_mono_set hg (ae_of_all _ fun _ ↦ by positivity)
      Ioc_subset_Ioi_self.eventuallySubset).trans_eq ?_)⟩
  rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi (b / 2)]

private lemma norm_phi_pow_sub_cexp_pure_aux {n : ℕ} {M E8 ε c_star t ec : ℝ} {φ q r : ℂ}
    (hM : 1 ≤ M) (hE8 : 1 ≤ E8) (hε0 : 0 ≤ ε) (hc_le : c_star ≤ 1 / 4) (ht_pos : 0 < t)
    (hε_rpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ε) (hec : ec = Real.exp (-(c_star / 2) * t ^ 2))
    (hqr : Complex.exp q = Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp r)
    (hr_1 : ‖r‖ ≤ 1) (hrb : ‖r‖ ≤ 8 * M ^ 3 * ε * (t ^ 2 * (1 + |t| + |t| ^ 2)))
    (hpow_q : ‖φ ^ n - Complex.exp q‖ ≤
      130000 * M ^ 9 * E8 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t ^ 2 + t ^ 12) * ec) :
    ‖φ ^ n - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤
      265000 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec := by
  have hre0 : ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤ ec := by
    rw [hec, show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hc_le (sq_nonneg t), sq_nonneg t])
  have hec_nn : 0 ≤ ec := by rw [hec]; exact (Real.exp_pos _).le
  have ht2 := pow_le_one_add_lf ht_pos.le (k := 2) (m := 12) (by norm_num)
  have h1 : ‖φ ^ n - Complex.exp q‖ ≤ 260000 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec :=
    hpow_q.trans (by
      calc _ ≤ 130000 * M ^ 9 * E8 * ε * (2 * (1 + t ^ 12)) * ec := by
            gcongr; linarith only [ht2]
        _ = _ := by ring)
  have hr1 : ‖Complex.exp r - 1‖ ≤ 3 * ‖r‖ := by
    have hb := Complex.norm_exp_sub_sum_le_norm_mul_exp r 1; simp at hb
    exact (hb.trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hr_1).trans
      Real.exp_one_lt_three.le) (norm_nonneg _))).trans_eq (mul_comm _ _)
  have hM39 : M ^ 3 ≤ M ^ 9 * E8 :=
    (pow_le_pow_right₀ hM (by norm_num : 3 ≤ 9)).trans (le_mul_of_one_le_right (by positivity) hE8)
  have ht12 : t ^ 2 * (1 + |t| + |t| ^ 2) ≤ 3 * (1 + t ^ 12) := by
    rw [abs_of_pos ht_pos, show t ^ 2 * (1 + t + t ^ 2) = t ^ 2 + t ^ 3 + t ^ 4 by ring]
    linarith only [ht2, pow_le_one_add_lf ht_pos.le (k := 3) (m := 12) (by norm_num),
      pow_le_one_add_lf ht_pos.le (k := 4) (m := 12) (by norm_num)]
  have hr_bd : ‖r‖ ≤ 24 * M ^ 9 * E8 * ε * (1 + t ^ 12) := by
    calc ‖r‖ ≤ 8 * M ^ 3 * ε * (t ^ 2 * (1 + |t| + |t| ^ 2)) := hrb
      _ ≤ 8 * (M ^ 9 * E8) * ε * (3 * (1 + t ^ 12)) := by gcongr
      _ = 24 * M ^ 9 * E8 * ε * (1 + t ^ 12) := by ring
  have h2_mul : 3 * ‖r‖ ≤ 72 * M ^ 9 * E8 * ε * (1 + t ^ 12) :=
    (mul_le_mul_of_nonneg_left hr_bd zero_le_three).trans_eq (by ring)
  have hnn : 0 ≤ M ^ 9 * E8 * ε * (1 + t ^ 12) * ec := by positivity
  have h2 : ‖Complex.exp (-((t : ℂ) ^ 2 / 2)) * (Complex.exp r - 1)‖ ≤
      1000 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec := by
    have hnm : ‖Complex.exp (-((t : ℂ) ^ 2 / 2)) * (Complex.exp r - 1)‖ ≤
        72 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec :=
      calc ‖Complex.exp (-((t : ℂ) ^ 2 / 2)) * (Complex.exp r - 1)‖
          ≤ ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ * ‖Complex.exp r - 1‖ := norm_mul_le _ _
        _ ≤ ec * (72 * M ^ 9 * E8 * ε * (1 + t ^ 12)) :=
            mul_le_mul hre0 (hr1.trans h2_mul) (norm_nonneg _) hec_nn
        _ = 72 * M ^ 9 * E8 * ε * (1 + t ^ 12) * ec := by ring
    linarith only [hnm, hnn]
  rw [show φ ^ n - Complex.exp (-((t : ℂ) ^ 2 / 2)) = (φ ^ n - Complex.exp q) +
      Complex.exp (-((t : ℂ) ^ 2 / 2)) * (Complex.exp r - 1) by rw [hqr]; ring]
  exact (norm_add_le _ _).trans (by linarith only [h1, h2, hnn])

private lemma norm_phi_pow_sub_cexp_gauss_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY8 : MemLp Y 8 P) (hmean : ∫ ω, Y ω ∂P = 0)
    (hmean2 : ∫ ω, Y ω ^ 2 ∂P = 1) {R c_star : ℝ} (hR : 0 < R) (hc_pos : 0 < c_star)
    (hc_le : c_star ≤ 1 / 4) {n : ℕ} (hn4 : 4 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R)
    {t : ℝ} (ht_pos : 0 < t)
    (hr_t2 : ‖edgeworthRemainderPoly n (∫ ω, Y ω ^ 3 ∂P) ((∫ ω, Y ω ^ 4 ∂P) - 3) x t‖ ≤ t ^ 2 / 4)
    (hr_1 : ‖edgeworthRemainderPoly n (∫ ω, Y ω ^ 3 ∂P) ((∫ ω, Y ω ^ 4 ∂P) - 3) x t‖ ≤ 1)
    (hqn1 : ‖edgeworthLogQuad n (∫ ω, Y ω ^ 3 ∂P) ((∫ ω, Y ω ^ 4 ∂P) - 3) x t / (n : ℂ)‖ ≤ 1)
    (hphi_dec : ‖∫ ω, Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (studentizedSummand n x (Y ω) : ℂ)) ∂P‖ ≤ Real.exp (-c_star * t ^ 2 / (n : ℝ))) :
    let γ := ∫ ω, Y ω ^ 3 ∂P; let κ := (∫ ω, Y ω ^ 4 ∂P) - 3
    let M := |γ| + |κ| + R + 1; let E8 := 1 + ∫ ω, |Y ω| ^ 8 ∂P
    let φ := ∫ ω, Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (studentizedSummand n x (Y ω) : ℂ)) ∂P
    let q := edgeworthLogQuad n γ κ x t; let ec := Real.exp (-(c_star / 2) * t ^ 2)
    ‖φ ^ n - Complex.exp q‖ ≤
        130000 * M ^ 9 * E8 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t ^ 2 + t ^ 12) * ec ∧
      ‖φ ^ n - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤
        265000 * M ^ 9 * E8 * (Real.sqrt (n : ℝ))⁻¹ * (1 + t ^ 12) * ec := by
  intro γ κ M E8 φ q ec
  obtain ⟨hn_pos, _, _, hε0, hε1', _⟩ := sqrt_inv_facts_lf (by omega : 1 ≤ n)
  obtain ⟨hM, _, _, _, _, _⟩ := abs_M_bounds_lf hR (γ := γ) (κ := κ) hx
  have hE8 : 1 ≤ E8 := by
    dsimp only [E8]; linarith [integral_nonneg (μ := P) fun ω ↦ pow_nonneg (abs_nonneg (Y ω)) 8]
  let r := edgeworthRemainderPoly n γ κ x t
  have hq_dec : ‖Complex.exp (q / (n : ℂ))‖ ≤ Real.exp (-c_star * t ^ 2 / (n : ℝ)) := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have h1 : (-((t : ℂ) ^ 2 / 2) / (n : ℂ)).re = -(t ^ 2 / 2) / (n : ℝ) := by
      rw [show -((t : ℂ) ^ 2 / 2) / (n : ℂ) = ((-(t ^ 2 / 2) / (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have h2 : (r / (n : ℂ)).re ≤ t ^ 2 / 4 / (n : ℝ) := (Complex.re_le_norm _).trans
      (by rw [norm_div, Complex.norm_natCast]; exact div_le_div_of_nonneg_right hr_t2 hn_pos.le)
    have hre : (q / (n : ℂ)).re ≤ -(1 / 4 : ℝ) * t ^ 2 / (n : ℝ) := by
      dsimp only [q]; rw [edgeworthLogQuad_apply, add_div, Complex.add_re]
      dsimp only [r] at h2; rw [h1]
      linarith only [h2, show -(t ^ 2 / 2) / (n : ℝ) + t ^ 2 / 4 / (n : ℝ) =
        -(1 / 4 : ℝ) * t ^ 2 / (n : ℝ) by ring]
    exact hre.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hc_le) (sq_nonneg t)) hn_pos.le)
  have hpow_q : ‖φ ^ n - Complex.exp q‖ ≤
      130000 * M ^ 9 * E8 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t ^ 2 + t ^ 12) * ec := by
    have hqn : Complex.exp (q / (n : ℂ)) ^ n = Complex.exp q := by
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    have h1 := norm_pow_sub_pow_exp_le hc_pos hn4 hphi_dec hq_dec; rw [hqn] at h1
    have h2 := norm_integral_cexp_studentizedSummand_sub_le hY8 hmean hmean2 hR (by omega : 1 ≤ n)
      hx hqn1
    rw [abs_of_pos ht_pos] at h2
    have hnn : (n : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ)) = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by rw [← hnn]; ring))
  have hε_rpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    rw [rpow_neg_half_mul_eq_lf n _ 3 (by norm_num)]; exact pow_le_of_le_one hε0 hε1' (by norm_num)
  have hrb : ‖r‖ ≤ 8 * M ^ 3 * (Real.sqrt (n : ℝ))⁻¹ * (t ^ 2 * (1 + |t| + |t| ^ 2)) :=
    norm_edgeworthRemainderPoly_le hR γ κ (by omega : 1 ≤ n) hx t
  have hqr : Complex.exp q = Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp r := by
    dsimp only [q, r]; rw [edgeworthLogQuad_apply, Complex.exp_add]
  exact ⟨hpow_q, norm_phi_pow_sub_cexp_pure_aux hM hE8 hε0 hc_le ht_pos hε_rpow rfl hqr
    hr_1 hrb hpow_q⟩

private lemma norm_studentized_cf_pure_aux {n : ℕ} (hn4 : 4 ≤ n)
    {M E8 c_star x t ec κ γ : ℝ} {φ q r diag off P_h : ℂ}
    (hM : 1 ≤ M) (hE8 : 1 ≤ E8) (hc_pos : 0 < c_star) (hc_le : c_star ≤ 1 / 4)
    (hxM : |x| ≤ M) (ht_pos : 0 < t)
    (hec : ec = Real.exp (-(c_star / 2) * t ^ 2))
    (hqr : Complex.exp q = Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp r)
    (hrn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ))
    (hr_1 : ‖r‖ ≤ 1)
    (hrb : ‖r‖ ≤ 8 * M ^ 3 * (Real.sqrt (n : ℝ))⁻¹ * (t ^ 2 * (1 + |t| + |t| ^ 2)))
    (hpow_q : ‖φ ^ n - Complex.exp q‖ ≤
      130000 * M ^ 9 * E8 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t ^ 2 + t ^ 12) * ec)
    (hqm : ‖(diag + off) - Real.exp (-t ^ 2 / 2) * (((κ + 2 : ℝ) : ℂ) +
        (Complex.I * (t : ℂ)) ^ 2 * ((γ : ℂ) ^ 2))‖ ≤
      2800000 * M ^ 11 * E8 ^ 2 * (Real.sqrt (n : ℝ))⁻¹ * (1 + t ^ 14) * ec)
    (hp : ‖(1 + r + r ^ 2 / 2 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) *
          (((κ + 2 : ℝ) : ℂ) + (Complex.I * (t : ℂ)) ^ 2 * ((γ : ℂ) ^ 2))) - P_h‖ ≤
        M ^ 6 * 192 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t ^ 4 + t ^ 8)) :
    ‖(φ ^ n + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * (diag + off)) -
        Complex.exp (-((t : ℂ) ^ 2 / 2)) * P_h‖ ≤
      1350000 * M ^ 12 * E8 ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t * (1 + t ^ 14)) * ec := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hec_nn : 0 ≤ ec := by rw [hec]; exact (Real.exp_pos _).le
  have hre0 : ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤ ec := by
    rw [hec, show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hc_le (sq_nonneg t), sq_nonneg t])
  let P_e : ℂ := 1 + r + r ^ 2 / 2 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) *
    (((κ + 2 : ℝ) : ℂ) + (Complex.I * (t : ℂ)) ^ 2 * ((γ : ℂ) ^ 2))
  have hT2 : ‖Complex.exp (-((t : ℂ) ^ 2 / 2)) * (Complex.exp r - (1 + r + r ^ 2 / 2))‖ ≤
      166000 * M ^ 9 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t ^ 6 + t ^ 12) * ec := by
    have h1t : 1 + |t| + |t| ^ 2 ≤ 3 * (1 + t ^ 2) := by
      rw [abs_of_pos ht_pos]; nlinarith [sq_nonneg (t - 1), sq_nonneg t]
    have hcub : (1 + t ^ 2) ^ 3 ≤ 4 * (1 + t ^ 6) := by
      linarith only [sq_nonneg (t ^ 2 - 1), mul_nonneg (sq_nonneg t) (sq_nonneg (t ^ 2 - 1))]
    have hr_le : ‖r‖ ≤ 24 * M ^ 3 * (Real.sqrt (n : ℝ))⁻¹ * (t ^ 2 * (1 + t ^ 2)) := by
      calc ‖r‖ ≤ 8 * M ^ 3 * (Real.sqrt (n : ℝ))⁻¹ * (t ^ 2 * (1 + |t| + |t| ^ 2)) := hrb
        _ ≤ 8 * M ^ 3 * (Real.sqrt (n : ℝ))⁻¹ * (t ^ 2 * (3 * (1 + t ^ 2))) := by gcongr
        _ = 24 * M ^ 3 * (Real.sqrt (n : ℝ))⁻¹ * (t ^ 2 * (1 + t ^ 2)) := by ring
    have hr3 : ‖r‖ ^ 3 ≤ 55296 * M ^ 9 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t ^ 6 + t ^ 12) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hr_le 3).trans ?_
      rw [mul_pow, mul_pow, mul_pow, ← rpow_neg_half_mul_eq_lf n (-(3 / 2 : ℝ)) 3 (by norm_num),
        mul_pow, show (t ^ 2) ^ 3 = t ^ 6 by ring]
      calc _ ≤ 24 ^ 3 * (M ^ 3) ^ 3 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t ^ 6 * (4 * (1 + t ^ 6))) :=
          by gcongr
        _ = _ := by ring
    have hmul3 := mul_le_mul_of_nonneg_left hr3 zero_le_three
    have h166 : ec * (3 * (55296 * M ^ 9 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t ^ 6 + t ^ 12))) ≤
        166000 * M ^ 9 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t ^ 6 + t ^ 12) * ec := by
      have hnn : 0 ≤ M ^ 9 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t ^ 6 + t ^ 12) * ec := by positivity
      linarith only [hnn, show ec * (3 * (55296 * M ^ 9 * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
        (t ^ 6 + t ^ 12))) = 165888 * (M ^ 9 * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
        (t ^ 6 + t ^ 12) * ec) by ring, show 166000 * M ^ 9 * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
        (t ^ 6 + t ^ 12) * ec = 166000 * (M ^ 9 * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
        (t ^ 6 + t ^ 12) * ec) by ring]
    exact (norm_mul_le _ _).trans ((mul_le_mul hre0 ((norm_cexp_sub_quad_le_lf hr_1).trans hmul3)
      (norm_nonneg _) hec_nn).trans h166)
  have hT3 : ‖Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((diag + off) -
      Real.exp (-t ^ 2 / 2) * (((κ + 2 : ℝ) : ℂ) + (Complex.I * (t : ℂ)) ^ 2 *
        ((γ : ℂ) ^ 2)))‖ ≤
      350000 * M ^ 12 * E8 ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t + t ^ 15) * ec := by
    have hx8n : ‖Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ)‖ ≤
        (1 / 8 : ℝ) * t * M * (n : ℝ)⁻¹ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht_pos, abs_div,
        abs_of_pos (by positivity : 0 < 8 * (n : ℝ))]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hxM (by positivity))
        ht_pos.le).trans_eq (by ring)
    have hn_32 : (n : ℝ)⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [rpow_neg_half_mul_eq_lf n _ 3 (by norm_num),
        show (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ ^ 2 by rw [inv_pow, hrn_sq]]; ring
    refine ((norm_mul_le _ _).trans (mul_le_mul hx8n hqm (norm_nonneg _) (by positivity))).trans ?_
    rw [show ((1 / 8 : ℝ) * t * M * (n : ℝ)⁻¹) * (2800000 * M ^ 11 * E8 ^ 2 *
        (Real.sqrt (n : ℝ))⁻¹ * (1 + t ^ 14) * ec) =
        350000 * M ^ 12 * E8 ^ 2 * ((n : ℝ)⁻¹ * (Real.sqrt (n : ℝ))⁻¹) * (t + t ^ 15) * ec by ring,
      hn_32]
  have hT4 : ‖Complex.exp (-((t : ℂ) ^ 2 / 2)) * (P_e - P_h)‖ ≤
      192 * M ^ 6 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t ^ 4 + t ^ 8) * ec :=
    (norm_mul_le _ _).trans ((mul_le_mul hre0 hp (norm_nonneg _) hec_nn).trans_eq (by ring))
  let BT := M ^ 12 * E8 ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t * (1 + t ^ 14)) * ec
  have hBT : 0 ≤ BT := by positivity
  have bpow {c : ℝ} (C : ℝ) (p q a b : ℕ) (hp_le : p ≤ 12) (hq_le : q ≤ 2) (ha : a ≤ 14)
      (hb : b ≤ 14) (hC : 0 ≤ C) (hc : c ≤ C * M ^ p * E8 ^ q * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
        (t ^ (a + 1) + t ^ (b + 1)) * ec) : c ≤ 2 * C * BT := by
    have hMp : M ^ p ≤ M ^ 12 := pow_le_pow_right₀ hM hp_le
    have hEq : E8 ^ q ≤ E8 ^ 2 := pow_le_pow_right₀ hE8 hq_le
    have htp : t ^ (a + 1) + t ^ (b + 1) ≤ 2 * (t * (1 + t ^ 14)) := by
      rw [show t ^ (a + 1) + t ^ (b + 1) = t * (t ^ a + t ^ b) by ring,
        show 2 * (t * (1 + t ^ 14)) = t * (2 * (1 + t ^ 14)) by ring]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [pow_le_one_add_lf ht_pos.le ha, pow_le_one_add_lf ht_pos.le hb])
        ht_pos.le
    exact hc.trans (by
      calc _ ≤ C * M ^ 12 * E8 ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (2 * (t * (1 + t ^ 14))) * ec :=
          by gcongr
        _ = 2 * C * BT := by dsimp only [BT]; ring)
  have hb1 := bpow 130000 9 1 1 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (hpow_q.trans_eq (by ring))
  have hb2 := bpow 166000 9 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (hT2.trans_eq (by ring))
  have hb3 := bpow 350000 12 2 0 14 le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
    (hT3.trans_eq (by ring))
  have hb4 := bpow 192 6 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hT4.trans_eq (by ring))
  have hsplit_main : (φ ^ n + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) *
        (diag + off)) - Complex.exp (-((t : ℂ) ^ 2 / 2)) * P_h =
      (φ ^ n - Complex.exp q) +
        Complex.exp (-((t : ℂ) ^ 2 / 2)) * (Complex.exp r - (1 + r + r ^ 2 / 2)) +
        Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((diag + off) -
          Real.exp (-t ^ 2 / 2) * (((κ + 2 : ℝ) : ℂ) + (Complex.I * (t : ℂ)) ^ 2 *
            ((γ : ℂ) ^ 2))) +
        Complex.exp (-((t : ℂ) ^ 2 / 2)) * (P_e - P_h) := by
    have hec_eq : ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) = Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    dsimp only [P_e]; rw [hqr, hec_eq]; ring
  rw [hsplit_main]
  have htri := norm_add4_le_lf (φ ^ n - Complex.exp q)
    (Complex.exp (-((t : ℂ) ^ 2 / 2)) * (Complex.exp r - (1 + r + r ^ 2 / 2)))
    (Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((diag + off) -
      Real.exp (-t ^ 2 / 2) * (((κ + 2 : ℝ) : ℂ) + (Complex.I * (t : ℂ)) ^ 2 * ((γ : ℂ) ^ 2))))
    (Complex.exp (-((t : ℂ) ^ 2 / 2)) * (P_e - P_h))
  refine htri.trans ?_
  calc ‖φ ^ n - Complex.exp q‖ +
        ‖Complex.exp (-((t : ℂ) ^ 2 / 2)) * (Complex.exp r - (1 + r + r ^ 2 / 2))‖ +
        ‖Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((diag + off) -
          Real.exp (-t ^ 2 / 2) * (((κ + 2 : ℝ) : ℂ) + (Complex.I * (t : ℂ)) ^ 2 *
            ((γ : ℂ) ^ 2)))‖ +
        ‖Complex.exp (-((t : ℂ) ^ 2 / 2)) * (P_e - P_h)‖
      ≤ 2 * 130000 * BT + 2 * 166000 * BT + 2 * 350000 * BT + 2 * 192 * BT :=
        add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4
    _ = 1292384 * BT := by ring
    _ ≤ 1350000 * BT := by gcongr; norm_num
    _ = 1350000 * M ^ 12 * E8 ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t * (1 + t ^ 14)) * ec := by
        dsimp only [BT]; ring

private lemma norm_studentized_sub_edgeworthCharFun_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P)
    (hident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P) (hY8 : MemLp (Y 0) 8 P)
    (hmean : ∫ ω, Y 0 ω ∂P = 0) (hmean2 : ∫ ω, Y 0 ω ^ 2 ∂P = 1) {R c_star : ℝ}
    (hR : 0 < R) (hc_pos : 0 < c_star) (hc_le : c_star ≤ 1 / 4) {n : ℕ} (hn4 : 4 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc 0 R) {t : ℝ} (ht_pos : 0 < t)
    (hr_t2 : ‖edgeworthRemainderPoly n (∫ ω, Y 0 ω ^ 3 ∂P) ((∫ ω, Y 0 ω ^ 4 ∂P) - 3) x t‖ ≤
      t ^ 2 / 4)
    (hr_1 : ‖edgeworthRemainderPoly n (∫ ω, Y 0 ω ^ 3 ∂P) ((∫ ω, Y 0 ω ^ 4 ∂P) - 3) x t‖ ≤ 1)
    (hqn1 : ‖edgeworthLogQuad n (∫ ω, Y 0 ω ^ 3 ∂P) ((∫ ω, Y 0 ω ^ 4 ∂P) - 3) x t / (n : ℂ)‖ ≤ 1)
    (hphi_dec : ‖∫ ω, Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (studentizedSummand n x (Y 0 ω) : ℂ)) ∂P‖ ≤ Real.exp (-c_star * t ^ 2 / (n : ℝ))) :
    let γ := ∫ ω, Y 0 ω ^ 3 ∂P; let κ := (∫ ω, Y 0 ω ^ 4 ∂P) - 3
    let M := |γ| + |κ| + R + 1; let E8 := 1 + ∫ ω, |Y 0 ω| ^ 8 ∂P
    let L := studentizedLinearSum Y n x (Finset.range n)
    let V := studentizedQuadCenteredSum Y n (Finset.range n)
    ‖(∫ ω, Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) *
        (1 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((V ω : ℝ) : ℂ) ^ 2) ∂P) -
        finiteEdgeworthCharFun 6 (hallEdgeworthCoeff n γ κ x) t‖ ≤
      1350000 * M ^ 12 * E8 ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (t * (1 + t ^ 14)) *
        Real.exp (-(c_star / 2) * t ^ 2) := by
  intro γ κ M E8 L V
  obtain ⟨_, _, hrn_sq, _, _, _⟩ := sqrt_inv_facts_lf (by omega : 1 ≤ n)
  obtain ⟨hM, hxM, _, _, _, _⟩ := abs_M_bounds_lf hR (γ := γ) (κ := κ) hx
  have hE8 : 1 ≤ E8 := by
    dsimp only [E8]
    linarith [integral_nonneg (μ := P) fun ω ↦ pow_nonneg (abs_nonneg (Y 0 ω)) 8]
  let u := t / Real.sqrt (n : ℝ)
  let φ := ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (studentizedSummand n x (Y 0 ω) : ℂ)) ∂P
  let q := edgeworthLogQuad n γ κ x t; let r := edgeworthRemainderPoly n γ κ x t
  obtain ⟨hpow_q, hpow_g⟩ := norm_phi_pow_sub_cexp_gauss_le hY8 hmean hmean2 hR hc_pos hc_le hn4 hx
    ht_pos hr_t2 hr_1 hqn1 hphi_dec
  have hqm := norm_quad_moment_terms_sub_aux hY8 hmean hmean2 hR hc_pos hn4 hx ht_pos hphi_dec
    hpow_g
  have hrb : ‖r‖ ≤ 8 * M ^ 3 * (Real.sqrt (n : ℝ))⁻¹ * (t ^ 2 * (1 + |t| + |t| ^ 2)) :=
    norm_edgeworthRemainderPoly_le hR γ κ (by omega : 1 ≤ n) hx t
  have hp := norm_one_add_quad_sub_edgeworthCharFun_poly_le hR γ κ (by omega : 1 ≤ n) hx t
  rw [abs_of_pos ht_pos] at hp
  have hL_aem : AEStronglyMeasurable L P := aestronglyMeasurable_studentizedLinearSum hident n x
  have hV2_int : Integrable (fun ω ↦ V ω ^ 2) P := by
    dsimp only [V]; rw [studentizedQuadCenteredSum_def]
    exact ((memLp_sum_fin_lf (Finset.range n) fun i _ ↦ memLp_sq_sub_one_lf
      ((hident i).memLp_iff.mpr (hY8.mono_exponent (by norm_num)))).const_mul _).integrable_sq
  have hmain_split : ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) *
      (1 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((V ω : ℝ) : ℂ) ^ 2) ∂P =
      (∫ ω, Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) ∂P) +
      Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) *
        (∫ ω, Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) * ((V ω : ℝ) : ℂ) ^ 2 ∂P) := by
    have hi1 : Integrable (fun ω ↦ Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ))) P :=
      (integrable_cexp_mul_ofReal t hL_aem (integrable_const 1)).congr (ae_of_all _ fun _ ↦ by simp)
    have hi2 : Integrable (fun ω ↦ (Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) * ((V ω : ℝ) : ℂ) ^ 2)) P :=
      ((integrable_cexp_mul_ofReal t hL_aem hV2_int).const_mul
        (Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ))).congr
        (ae_of_all _ fun ω ↦ by simp only [Complex.ofReal_pow])
    have hadd := integral_add hi1 hi2
    rw [show (fun ω ↦ Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) * (1 + Complex.I * (t : ℂ) *
        ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((V ω : ℝ) : ℂ) ^ 2)) = fun ω ↦
        Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) + (Complex.I * (t : ℂ) *
        ((x / (8 * (n : ℝ)) : ℝ) : ℂ)) * (Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) *
        ((V ω : ℝ) : ℂ) ^ 2) from funext fun _ ↦ by ring, hadd, integral_const_mul]
  rw [hmain_split]; dsimp only [L, V]
  rw [integral_cexp_studentizedLinear_eq_pow hind hident n x t,
    integral_cexp_sum_mul_sum_sq_iid hind hident (hY8.mono_exponent (by norm_num))
      (by omega : 2 ≤ n) x t, finiteEdgeworthCharFun_apply]
  have hqr : Complex.exp q = Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp r := by
    dsimp only [q, r]; rw [edgeworthLogQuad_apply, Complex.exp_add]
  exact norm_studentized_cf_pure_aux hn4 hM hE8 hc_pos hc_le hxM ht_pos rfl hqr hrn_sq hr_1 hrb
    hpow_q hqm hp

private lemma continuous_edgeworthCharFun_lf (N : ℕ) (c : ℕ → ℝ) :
    Continuous (finiteEdgeworthCharFun N c) := by
  rw [finiteEdgeworthCharFun_def]
  exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.pow 2).div_const 2).neg).mul
    (continuous_const.add (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).pow k)))

private lemma continuousOn_studentized_lin_quad_lf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L V : Ω → ℝ} (hL : AEStronglyMeasurable L P)
    (hV : MemLp V 2 P) (n : ℕ) (x T : ℝ) :
    ContinuousOn (fun t : ℝ ↦ ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) *
      (1 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((V ω : ℝ) : ℂ) ^ 2) ∂P)
      (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have htc : Continuous (fun t : Icc 0 T ↦ (t.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  refine continuous_of_dominated (bound := fun ω ↦ 1 + T * |x / (8 * (n : ℝ))| * V ω ^ 2)
    (fun t ↦ ?_) (fun t ↦ ae_of_all _ fun ω ↦ ?_)
    ((integrable_const 1).add (hV.integrable_sq.const_mul _))
    (ae_of_all _ fun ω ↦ (Complex.continuous_exp.comp
      ((continuous_const.mul htc).mul continuous_const)).mul
      (continuous_const.add (((continuous_const.mul htc).mul continuous_const).mul
        continuous_const)))
  · have hc1 : Continuous fun y : ℝ ↦ Complex.exp (Complex.I * ((t.1 : ℝ) : ℂ) * (y : ℂ)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)
    have hc2 : Continuous fun y : ℝ ↦
        1 + Complex.I * ((t.1 : ℝ) : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * (y : ℂ) ^ 2 :=
      continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.pow 2))
    exact (hc1.measurable.comp_aemeasurable hL.aemeasurable).aestronglyMeasurable.mul
      (hc2.measurable.comp_aemeasurable hV.aestronglyMeasurable.aemeasurable
        ).aestronglyMeasurable
  · have he : ‖Complex.exp (Complex.I * ((t.1 : ℝ) : ℂ) * (L ω : ℂ))‖ = 1 := by
      rw [mul_assoc, ← Complex.ofReal_mul]; exact cexp_norm_one_lf _
    rw [norm_mul, he, one_mul]; refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
    simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    have ht1 : |t.1| ≤ T := by rw [abs_of_nonneg t.2.1]; exact t.2.2
    gcongr

private lemma integral_Ioc_studentizedLinear_sub_edgeworthCharFun_aux {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hind : iIndepFun Y P) (hident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P) (hY8 : MemLp (Y 0) 8 P)
    (hmean : ∫ ω, Y 0 ω ∂P = 0) (hmean2 : ∫ ω, Y 0 ω ^ 2 ∂P = 1)
    (hcramer : HasBivariateCramerCondition P (Y 0) (fun ω ↦ Y 0 ω ^ 2 - 1))
    {R C₁ : ℝ} (hR : 0 < R) (hC₁ : 0 < C₁) (γ κ M E8 : ℝ)
    (hγ : γ = ∫ ω, Y 0 ω ^ 3 ∂P) (hκ : κ = (∫ ω, Y 0 ω ^ 4 ∂P) - 3)
    (hM_eq : M = |γ| + |κ| + R + 1) (hE8_eq : E8 = 1 + ∫ ω, |Y 0 ω| ^ 8 ∂P) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∃ B > 0, ∀ n : ℕ, N₀ ≤ n → ∀ x ∈ Set.Icc 0 R,
      let L := studentizedLinearSum Y n x (Finset.range n)
      let V := studentizedQuadCenteredSum Y n (Finset.range n)
      IntegrableOn (fun t : ℝ ↦ ‖(∫ ω, Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) *
          (1 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((V ω : ℝ) : ℂ) ^ 2) ∂P) -
          finiteEdgeworthCharFun 6 (hallEdgeworthCoeff n γ κ x) t‖ / t)
        (Set.Ioc 0 (C₁ * Real.sqrt (Real.log (n : ℝ)))) ∧
      (∫ t in Set.Ioc 0 (C₁ * Real.sqrt (Real.log (n : ℝ))),
        ‖(∫ ω, Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) *
          (1 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((V ω : ℝ) : ℂ) ^ 2) ∂P) -
          finiteEdgeworthCharFun 6 (hallEdgeworthCoeff n γ κ x) t‖ / t ≤
        B * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hM : 1 ≤ M := by rw [hM_eq]; linarith [abs_nonneg γ, abs_nonneg κ, hR]
  have hE8 : 1 ≤ E8 := by
    rw [hE8_eq]; linarith [integral_nonneg (μ := P) fun ω ↦ pow_nonneg (abs_nonneg (Y 0 ω)) 8]
  obtain ⟨δ, hδ_pos, c₀, hc₀_pos, _, _, _, hdecay⟩ :=
    bivariate_cramer_charFun_decay (hY8.mono_exponent (by norm_num)) hmean hmean2 hcramer
  set c_star := min c₀ (1 / 4 : ℝ); have hc_pos : 0 < c_star := lt_min hc₀_pos (by norm_num)
  have hc_le : c_star ≤ 1 / 4 := min_le_right _ _; have hc_le_c₀ : c_star ≤ c₀ := min_le_left _ _
  obtain ⟨N₀, hN₀4, hthresh⟩ := exists_lowFreq_threshold hδ_pos hR hC₁ hM
  let C_tot := 1350000 * M ^ 12 * E8 ^ 2
  let B := C_tot * (1 + (2 / (c_star / 2)) ^ 7 * 5040) *
    (Real.sqrt (Real.pi / (c_star / 2 / 2)) / 2)
  refine ⟨N₀, hN₀4, B, by positivity, fun n hn x hx ↦ ?_⟩; dsimp only
  let L := studentizedLinearSum Y n x (Finset.range n)
  let V := studentizedQuadCenteredSum Y n (Finset.range n)
  let T := C₁ * Real.sqrt (Real.log (n : ℝ)); have hn4 : 4 ≤ n := hN₀4.trans hn
  obtain ⟨hn_pos, hrn_pos, hrn_sq, _, _, _⟩ := sqrt_inv_facts_lf (by omega : 1 ≤ n)
  obtain ⟨_, hlog_b, hrem_b⟩ := hthresh n hn
  have hL_aem : AEStronglyMeasurable L P := aestronglyMeasurable_studentizedLinearSum hident n x
  have hV_mem : MemLp V 2 P := by
    dsimp only [V]; rw [studentizedQuadCenteredSum_def]
    exact (memLp_sum_fin_lf (Finset.range n) fun i _ ↦ memLp_sq_sub_one_lf
      ((hident i).memLp_iff.mpr (hY8.mono_exponent (by norm_num)))).const_mul _
  have hcont_int := continuousOn_studentized_lin_quad_lf hL_aem hV_mem n x T
  have hcont_edge := continuous_edgeworthCharFun_lf 6 (hallEdgeworthCoeff n γ κ x)
  let f : ℝ → ℝ := fun t ↦ ‖(∫ ω, Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) *
      (1 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((V ω : ℝ) : ℂ) ^ 2) ∂P) -
      finiteEdgeworthCharFun 6 (hallEdgeworthCoeff n γ κ x) t‖ / t
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)) :=
    (((((hcont_int.mono Ioc_subset_Icc_self).sub hcont_edge.continuousOn).norm).div
      continuousOn_id fun _ ht ↦ ht.1.ne').aestronglyMeasurable measurableSet_Ioc)
  have hf_bound : ∀ t ∈ Ioc 0 T, 0 ≤ f t ∧ f t ≤
      (C_tot * (n : ℝ) ^ (-(3 / 2 : ℝ))) * (1 + t ^ 14) * Real.exp (-(c_star / 2) * t ^ 2) := by
    intro t ht; refine ⟨div_nonneg (norm_nonneg _) ht.1.le, ?_⟩
    obtain ⟨hr_t2, hr_1, hqn1⟩ := hrem_b γ κ x t (by rw [hM_eq]) hx ht
    let ya := -t * Real.sqrt (1 + x ^ 2 / (n : ℝ)) / Real.sqrt (n : ℝ)
    let zb := -t * x / (2 * (n : ℝ))
    have hphi_biv : (∫ ω, Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        (studentizedSummand n x (Y 0 ω) : ℂ)) ∂P) =
        bivCharFun P (Y 0) (fun ω ↦ Y 0 ω ^ 2 - 1) ya zb := by
      rw [bivCharFun_def]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have har : (t / Real.sqrt (n : ℝ)) * studentizedSummand n x (Y 0 ω) =
          ya * Y 0 ω + zb * (Y 0 ω ^ 2 - 1) := by
        dsimp only [ya, zb]; rw [studentizedSummand_apply]
        rw [show (t / Real.sqrt (n : ℝ)) * (-Real.sqrt (1 + x ^ 2 / (n : ℝ)) * Y 0 ω -
            x / (2 * Real.sqrt (n : ℝ)) * (Y 0 ω ^ 2 - 1)) =
            (-t * Real.sqrt (1 + x ^ 2 / (n : ℝ)) / Real.sqrt (n : ℝ)) * Y 0 ω +
              (-t * x / (2 * (Real.sqrt (n : ℝ) ^ 2))) * (Y 0 ω ^ 2 - 1) by ring, hrn_sq]
      dsimp only; rw [mul_assoc, ← Complex.ofReal_mul, har]; congr 1; push_cast; ring
    have hya2 : ya ^ 2 = (t ^ 2 / (n : ℝ)) * (1 + x ^ 2 / (n : ℝ)) := by
      dsimp only [ya]; rw [div_pow, mul_pow, neg_sq, Real.sq_sqrt (by positivity), hrn_sq]; ring
    have hyz_lo : t ^ 2 / (n : ℝ) ≤ ya ^ 2 + zb ^ 2 := by
      rw [hya2]
      have hpos : 0 ≤ (t ^ 2 / (n : ℝ)) * (x ^ 2 / (n : ℝ)) := by positivity
      nlinarith [sq_nonneg zb, hpos]
    have hyz_hi : ya ^ 2 + zb ^ 2 < δ ^ 2 := by
      have hx2 : x ^ 2 ≤ R ^ 2 := sq_le_sq₀ hx.1 (hx.1.trans hx.2) |>.mpr hx.2
      have h1 : ya ^ 2 ≤ (t ^ 2 / (n : ℝ)) * (1 + R ^ 2) := by
        rw [hya2]; gcongr
        exact (div_le_self (sq_nonneg x) (by exact_mod_cast (by omega : 1 ≤ n))).trans hx2
      have h2 : zb ^ 2 ≤ (t ^ 2 / (n : ℝ)) * R ^ 2 := by
        rw [show zb ^ 2 = (t ^ 2 / (n : ℝ)) * (x ^ 2 / (4 * (n : ℝ))) by dsimp only [zb]; ring]
        exact mul_le_mul_of_nonneg_left ((div_le_self (sq_nonneg x)
          (by exact_mod_cast (by omega : 1 ≤ 4 * n))).trans hx2) (by positivity)
      have ht2 : t ^ 2 ≤ T ^ 2 := sq_le_sq₀ ht.1.le (ht.1.le.trans ht.2) |>.mpr ht.2
      exact (add_le_add h1 h2).trans_lt (by
        rw [← mul_add, show (t ^ 2 / (n : ℝ)) * (1 + R ^ 2 + R ^ 2) =
          (1 + 2 * R ^ 2) * t ^ 2 / (n : ℝ) by ring]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 (by positivity))
          hn_pos.le).trans_lt hlog_b)
    have hphi_dec : ‖∫ ω, Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        (studentizedSummand n x (Y 0 ω) : ℂ)) ∂P‖ ≤ Real.exp (-c_star * t ^ 2 / (n : ℝ)) := by
      rw [hphi_biv]; refine ((hdecay ya zb).1 hyz_hi).trans (Real.exp_le_exp.mpr ?_)
      calc -c₀ * (ya ^ 2 + zb ^ 2) ≤ -c_star * (ya ^ 2 + zb ^ 2) :=
            mul_le_mul_of_nonneg_right (neg_le_neg hc_le_c₀) (by positivity)
        _ ≤ -c_star * (t ^ 2 / (n : ℝ)) :=
            mul_le_mul_of_nonpos_left hyz_lo (neg_nonpos.mpr hc_pos.le)
        _ = -c_star * t ^ 2 / (n : ℝ) := by ring
    have hmain_bd := norm_studentized_sub_edgeworthCharFun_le hind hident hY8 hmean
      hmean2 hR hc_pos hc_le hn4 hx ht.1 (by rw [← hγ, ← hκ]; exact hr_t2)
      (by rw [← hγ, ← hκ]; exact hr_1) (by rw [← hγ, ← hκ]; exact hqn1) hphi_dec
    dsimp only at hmain_bd
    rw [← hγ, ← hκ, ← hM_eq, ← hE8_eq] at hmain_bd
    exact (div_le_iff₀ ht.1).mpr (hmain_bd.trans_eq (by dsimp only [C_tot]; ring))
  exact (integral_one_add_pow14_mul_exp_le (half_pos hc_pos) (by positivity) f T hfm hf_bound).imp
    id fun h ↦ h.trans_eq (by dsimp only [C_tot, B]; ring)

end LowFreqHelpers

section MainBound

/-- **Low-frequency characteristic-function Edgeworth approximation** for i.i.d. Studentized sums
under eighth moments and the bivariate Cramér condition on `(Y 0, Y 0 ^ 2 - 1)`. -/
theorem integral_Ioc_studentizedLinear_sub_edgeworthCharFun_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P)
    (hident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P) (hY8 : MemLp (Y 0) 8 P)
    (hmean : ∫ ω, Y 0 ω ∂P = 0) (hmean2 : ∫ ω, Y 0 ω ^ 2 ∂P = 1)
    (hcramer : HasBivariateCramerCondition P (Y 0) (fun ω ↦ Y 0 ω ^ 2 - 1))
    {R C₁ : ℝ} (hR : 0 < R) (hC₁ : 0 < C₁) :
    let γ := ∫ ω, Y 0 ω ^ 3 ∂P; let κ := (∫ ω, Y 0 ω ^ 4 ∂P) - 3
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∃ B > 0, ∀ n : ℕ, N₀ ≤ n → ∀ x ∈ Set.Icc 0 R,
      let L := studentizedLinearSum Y n x (Finset.range n)
      let V := studentizedQuadCenteredSum Y n (Finset.range n)
      IntegrableOn (fun t : ℝ ↦ ‖(∫ ω, Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) *
          (1 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((V ω : ℝ) : ℂ) ^ 2) ∂P) -
          finiteEdgeworthCharFun 6 (hallEdgeworthCoeff n γ κ x) t‖ / t)
        (Set.Ioc 0 (C₁ * Real.sqrt (Real.log (n : ℝ)))) ∧
      (∫ t in Set.Ioc 0 (C₁ * Real.sqrt (Real.log (n : ℝ))),
        ‖(∫ ω, Complex.exp (Complex.I * (t : ℂ) * (L ω : ℂ)) *
          (1 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((V ω : ℝ) : ℂ) ^ 2) ∂P) -
          finiteEdgeworthCharFun 6 (hallEdgeworthCoeff n γ κ x) t‖ / t ≤
        B * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
  integral_Ioc_studentizedLinear_sub_edgeworthCharFun_aux hind hident hY8 hmean hmean2 hcramer hR
    hC₁ _ _ _ _ rfl rfl rfl rfl

end MainBound

end ProbabilityTheory
