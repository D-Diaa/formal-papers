module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.ZeroBalancedHypergeometric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Zero-Balanced Gauss Hypergeometric Logarithmic Expansion and Boundary Asymptotics

Logarithmic series expansion on `(0, 1)` and boundary asymptotic limits as `x → 1⁻` for
`ordinaryHypergeometric a b (a + b) x` with `0 < a` and `0 < b` (Abramowitz–Stegun 15.3.10 /
DLMF 15.8.10; Andrews–Askey–Roy *Special Functions*, Theorem 2.1.3).

## Main declarations

* `Real.ordinaryHypergeometric_zeroBalanced_eq_tsum`: logarithmic expansion on `(0, 1)`.
* `Real.tendsto_ordinaryHypergeometric_zeroBalanced_add_log`: limit of
  `₂F₁(a, b; a + b; x) + (Γ(a + b) / (Γ(a) * Γ(b))) * log (1 - x)` as `x → 1⁻`.
* `Real.tendsto_one_sub_mul_ordinaryHypergeometric_zeroBalanced`: `(1 - x) * ₂F₁ → 0` as `x → 1⁻`.
* `Real.tendsto_one_sub_mul_log_mul_ordinaryHypergeometric_zeroBalanced`:
  `(1 - x) * log (1 - x) * ₂F₁ → 0` as `x → 1⁻`.
-/

public section

noncomputable section

open Filter Finset Polynomial Set
open scoped Nat Topology

namespace Real

/-! ### 1. Pochhammer Growth, Derivative, and Digamma Helpers -/

private lemma ascPochhammer_eval_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval u := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_le_of_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    (ascPochhammer ℝ n).eval u ≤ (ascPochhammer ℝ n).eval v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (ascPochhammer_eval_nonneg (hu.trans huv) k)

private lemma reg_of_pos {u : ℝ} (hu : 0 < u) (m : ℕ) : u ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma hasDerivAt_Gamma_mul_digamma {y : ℝ} (hy : 0 < y) :
    HasDerivAt Gamma (Gamma y * digamma y) y := by
  refine (differentiableAt_Gamma (reg_of_pos hy)).hasDerivAt.congr_deriv ?_
  rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_pos_of_pos hy).ne']

private lemma hasDerivAt_ascPochhammer_eval {n : ℕ} {u : ℝ} (hu : ∀ j < n, u + j ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (ascPochhammer ℝ n).eval t)
      ((ascPochhammer ℝ n).eval u * ∑ j ∈ range n, (u + j)⁻¹) u := by
  induction n with
  | zero => simpa using hasDerivAt_const u (1 : ℝ)
  | succ k ih =>
    have hmul := (ih fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)).mul
      ((hasDerivAt_id u).add_const (k : ℝ))
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp only [ascPochhammer_succ_eval, id, Pi.mul_apply]
    · simp only [id, mul_one, ascPochhammer_succ_eval, sum_range_succ]
      field_simp [hu k (Nat.lt_succ_self k)]

private lemma hasDerivAt_inv_ascPochhammer_eval {n : ℕ} {u : ℝ} (hu : ∀ j < n, u + j ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ((ascPochhammer ℝ n).eval t)⁻¹)
      (-((ascPochhammer ℝ n).eval u)⁻¹ * ∑ j ∈ range n, (u + j)⁻¹) u := by
  have hne : (ascPochhammer ℝ n).eval u ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, hj, huj⟩
    exact hu j hj (by linear_combination huj)
  exact ((hasDerivAt_ascPochhammer_eval hu).inv hne).congr_deriv (by field_simp [hne])

private lemma sum_inv_add_eq_digamma_sub {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ∑ j ∈ range n, (u + j)⁻¹ = digamma (u + n) - digamma u := by
  linarith [digamma_apply_add_nat (reg_of_pos hu) n]

private lemma sum_inv_add_abs_le {u : ℝ} (hu : 0 < u) (n : ℕ) :
    |∑ j ∈ range n, (u + j)⁻¹| ≤ (n : ℝ) / u := by
  rw [abs_of_nonneg (sum_nonneg fun j _ ↦ inv_nonneg.mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) j]))]
  calc ∑ j ∈ range n, (u + j)⁻¹ ≤ ∑ _j ∈ range n, (1 / u) := sum_le_sum fun j _ ↦ by
        rw [one_div]; exact inv_anti₀ hu (by linarith [Nat.cast_nonneg (α := ℝ) j])
    _ = (n : ℝ) / u := by simp [div_eq_mul_inv]

private lemma exists_ascPochhammer_div_le_pow {u v ρ : ℝ} (hu : 0 < u) (hv : 0 < v) (hρ : 1 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (ascPochhammer ℝ n).eval u / (ascPochhammer ℝ n).eval v ≤ C * ρ ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((u - v) / (ρ - 1))
  let R : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval u / (ascPochhammer ℝ n).eval v / ρ ^ n
  let C : ℝ := 1 + (range (N + 1)).sup' nonempty_range_add_one R
  have hR_nn (n : ℕ) : 0 ≤ R n :=
    div_nonneg (div_nonneg (ascPochhammer_eval_nonneg hu.le n) (ascPochhammer_pos n v hv).le)
      (by positivity)
  have hR_le_sup (n : ℕ) (hn : n ≤ N) : R n ≤ C :=
    le_add_of_nonneg_of_le zero_le_one (Finset.le_sup' R (mem_range.mpr (Nat.lt_succ_of_le hn)))
  have hC_pos : 0 < C := by linarith [hR_nn 0, Finset.le_sup' R (mem_range.mpr (Nat.succ_pos N))]
  have hR_le_C (n : ℕ) : R n ≤ C := by
    by_cases hn : n ≤ N
    · exact hR_le_sup n hn
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : N ≤ n)
      clear hn
      induction d with
      | zero => simpa using hR_le_sup N le_rfl
      | succ d ih =>
        have hstep : (u + (N + d : ℕ)) / ((v + (N + d : ℕ)) * ρ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hNd : (u - v) / (ρ - 1) < (N + d : ℕ) :=
            hN.trans_le (by exact_mod_cast Nat.le_add_right N d)
          have huv : u - v ≤ (ρ - 1) * ((N + d : ℕ) : ℝ) :=
            ((div_lt_iff₀ (sub_pos.mpr hρ)).mp hNd).le.trans_eq (mul_comm _ _)
          linarith [mul_nonneg (sub_nonneg.mpr hρ.le) hv.le]
        have hR_succ : R (N + (d + 1)) =
            R (N + d) * ((u + (N + d : ℕ)) / ((v + (N + d : ℕ)) * ρ)) := by
          rw [show N + (d + 1) = (N + d) + 1 by omega]
          dsimp only [R]; rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
          field_simp [(ascPochhammer_pos _ v hv).ne',
            show v + ((N + d : ℕ) : ℝ) ≠ 0 by positivity, (zero_lt_one.trans hρ).ne']
        rw [hR_succ]; exact (mul_le_of_le_one_right (hR_nn _) hstep).trans ih
  exact ⟨C, hC_pos, fun n ↦ (div_le_iff₀ (pow_pos (zero_lt_one.trans hρ) n)).mp (hR_le_C n)⟩

private lemma exists_ascPochhammer_div_factorial_le_pow {u ρ : ℝ} (hu : 0 < u) (hρ : 1 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (ascPochhammer ℝ n).eval u / (n ! : ℝ) ≤ C * ρ ^ n := by
  simpa only [ascPochhammer_eval_one] using exists_ascPochhammer_div_le_pow hu one_pos hρ

private lemma exists_natCast_le_pow {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) ≤ C * ρ ^ n := by
  obtain ⟨C, hC, hbd⟩ := exists_ascPochhammer_div_factorial_le_pow (u := 2) zero_lt_two hρ
  refine ⟨C, hC, fun n ↦ le_trans ?_ (hbd n)⟩
  have hfac := factorial_mul_ascPochhammer ℝ 1 n
  rw [Nat.factorial_one, Nat.cast_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num] at hfac
  rw [hfac, show 1 + n = n + 1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  linarith

private lemma zb_geom_rho_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ 3 * (1 - x) < 1 := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hinv_gt1 : 1 < 1 / (1 - x) := (one_lt_div h1x_pos).mpr (by linarith)
  let δ : ℝ := min 1 ((1 / (1 - x) - 1) / 14)
  have hδ_pos : 0 < δ := lt_min one_pos (by linarith)
  refine ⟨1 + δ, by linarith, ?_⟩
  have hpow3 : (1 + δ) ^ 3 ≤ 1 + 7 * δ := by
    have : δ ≤ 1 := min_le_left _ _; nlinarith [sq_nonneg δ]
  have h14 : 1 + 7 * δ < 1 / (1 - x) := by linarith [min_le_right (1 : ℝ) ((1 / (1 - x) - 1) / 14)]
  calc (1 + δ) ^ 3 * (1 - x) ≤ (1 + 7 * δ) * (1 - x) := mul_le_mul_of_nonneg_right hpow3 h1x_pos.le
    _ < (1 / (1 - x)) * (1 - x) := mul_lt_mul_of_pos_right h14 h1x_pos
    _ = 1 := one_div_mul_cancel h1x_pos.ne'

/-! ### 2. Connection-Formula Limit Terms and Uniform Geometric Bounds -/

private noncomputable def zbTermF (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Gamma (a + b + t) * Gamma (1 + t) / (Gamma (a + t) * Gamma (b + t))) *
    ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
      ((ascPochhammer ℝ n).eval (1 - t) * (n ! : ℝ)))

private noncomputable def zbTermG (a b x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 - x) ^ t * (Gamma (a + b + t) * Gamma (1 - t) / (Gamma a * Gamma b)) *
    ((ascPochhammer ℝ n).eval (a + t) * (ascPochhammer ℝ n).eval (b + t) /
      ((ascPochhammer ℝ n).eval (1 + t) * (n ! : ℝ)))

private lemma zbTermF_zero (a b : ℝ) (n : ℕ) :
    zbTermF a b n 0 = (Gamma (a + b) / (Gamma a * Gamma b)) *
      ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b / ((n ! : ℝ) ^ 2)) := by
  simp only [zbTermF, add_zero, sub_zero, Gamma_one, mul_one, ascPochhammer_eval_one]; ring

private lemma zbTermG_zero (a b : ℝ) {x : ℝ} (n : ℕ) :
    zbTermG a b x n 0 = (Gamma (a + b) / (Gamma a * Gamma b)) *
      ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b / ((n ! : ℝ) ^ 2)) := by
  simp only [zbTermG, rpow_zero, one_mul, add_zero, sub_zero, Gamma_one, mul_one,
    ascPochhammer_eval_one]; ring

private lemma hasDerivAt_Gamma_const_add {c t : ℝ} (h : 0 < c + t) :
    HasDerivAt (fun s ↦ Gamma (c + s)) (Gamma (c + t) * digamma (c + t)) t := by
  simpa [Function.comp_def, mul_one] using
    (hasDerivAt_Gamma_mul_digamma h).comp t ((hasDerivAt_id' t).const_add c)

private lemma hasDerivAt_ascPochhammer_const_add {c t : ℝ} (hc : ∀ j : ℕ, c + t + j ≠ 0) (n : ℕ) :
    HasDerivAt (fun s ↦ (ascPochhammer ℝ n).eval (c + s))
      ((ascPochhammer ℝ n).eval (c + t) * ∑ j ∈ range n, (c + t + j)⁻¹) t := by
  simpa [Function.comp_def, mul_one] using
    (hasDerivAt_ascPochhammer_eval fun j _ ↦ hc j).comp t ((hasDerivAt_id' t).const_add c)

private lemma hasDerivAt_zbTermF {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    HasDerivAt (zbTermF a b n)
      (zbTermF a b n t *
        (digamma (a + b + t) + digamma (1 + t) - digamma (a + t) - digamma (b + t) +
          ∑ j ∈ range n, (1 - t + j)⁻¹)) t := by
  have hab_t : 0 < a + b + t := by linarith
  have h1p_t : 0 < 1 + t := by linarith
  have ha_t : 0 < a + t := by linarith
  have hb_t : 0 < b + t := by linarith
  have h1m_t : 0 < 1 - t := by linarith
  have hgam_d := ((hasDerivAt_Gamma_const_add hab_t).mul (hasDerivAt_Gamma_const_add h1p_t)).div
    ((hasDerivAt_Gamma_const_add ha_t).mul (hasDerivAt_Gamma_const_add hb_t))
    (mul_ne_zero (Gamma_pos_of_pos ha_t).ne' (Gamma_pos_of_pos hb_t).ne')
  have hpoch_inv_d : HasDerivAt (fun s ↦ ((ascPochhammer ℝ n).eval (1 - s))⁻¹)
      (((ascPochhammer ℝ n).eval (1 - t))⁻¹ * ∑ j ∈ range n, (1 - t + j)⁻¹) t :=
    (((hasDerivAt_inv_ascPochhammer_eval (u := 1 - t) fun j _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) j]).comp t
      ((hasDerivAt_id' t).const_sub (1 : ℝ)))).congr_deriv (by ring)
  have hprod := hgam_d.mul
    (hpoch_inv_d.const_mul ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b / (n ! : ℝ)))
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only [zbTermF, Pi.mul_apply, Pi.div_apply]; ring
  · dsimp only [zbTermF, Pi.mul_apply, Pi.div_apply]
    field_simp [(Gamma_pos_of_pos hab_t).ne', (Gamma_pos_of_pos h1p_t).ne',
      (Gamma_pos_of_pos ha_t).ne', (Gamma_pos_of_pos hb_t).ne',
      (ascPochhammer_pos n _ h1m_t).ne', Nat.cast_ne_zero.mpr n.factorial_ne_zero]
    ring

private lemma hasDerivAt_zbTermG {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx1 : x < 1) (n : ℕ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    HasDerivAt (zbTermG a b x n)
      (zbTermG a b x n t *
        (log (1 - x) + digamma (a + b + t) - digamma (1 - t) +
          ∑ j ∈ range n, (a + t + j)⁻¹ + ∑ j ∈ range n, (b + t + j)⁻¹ -
          ∑ j ∈ range n, (1 + t + j)⁻¹)) t := by
  have hab_t : 0 < a + b + t := by linarith
  have h1m_t : 0 < 1 - t := by linarith
  have ha_t : 0 < a + t := by linarith
  have hb_t : 0 < b + t := by linarith
  have h1p_t : 0 < 1 + t := by linarith
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hG1m_d : HasDerivAt (fun s ↦ Gamma (1 - s)) (-(Gamma (1 - t) * digamma (1 - t))) t :=
    ((hasDerivAt_Gamma_mul_digamma h1m_t).comp t
      ((hasDerivAt_id' t).const_sub (1 : ℝ))).congr_deriv (by ring)
  have hpref_d := ((hasStrictDerivAt_const_rpow h1x_pos t).hasDerivAt).mul
    (((hasDerivAt_Gamma_const_add hab_t).mul hG1m_d).div_const (Gamma a * Gamma b))
  have hp1_inv_d : HasDerivAt (fun s ↦ ((ascPochhammer ℝ n).eval (1 + s))⁻¹)
      (-((ascPochhammer ℝ n).eval (1 + t))⁻¹ * ∑ j ∈ range n, (1 + t + j)⁻¹) t := by
    simpa [Function.comp_def, mul_one] using
      (hasDerivAt_inv_ascPochhammer_eval (u := 1 + t) fun j _ ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) j]).comp t ((hasDerivAt_id' t).const_add 1)
  have ha_d := hasDerivAt_ascPochhammer_const_add (c := a) (t := t)
    (fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]) n
  have hb_d := hasDerivAt_ascPochhammer_const_add (c := b) (t := t)
    (fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]) n
  have hprod := hpref_d.mul (((ha_d.mul hb_d).mul hp1_inv_d).div_const (n ! : ℝ))
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only [zbTermG, Pi.mul_apply, Pi.div_apply]; ring
  · dsimp only [zbTermG, Pi.mul_apply, Pi.div_apply]
    field_simp [(rpow_pos_of_pos h1x_pos t).ne', (Gamma_pos_of_pos hab_t).ne',
      (Gamma_pos_of_pos h1m_t).ne', (Gamma_pos_of_pos ha).ne', (Gamma_pos_of_pos hb).ne',
      (ascPochhammer_pos n _ ha_t).ne', (ascPochhammer_pos n _ hb_t).ne',
      (ascPochhammer_pos n _ h1p_t).ne', Nat.cast_ne_zero.mpr n.factorial_ne_zero]
    ring

private lemma deriv_zbTermF_sub_zbTermG_at_zero {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx1 : x < 1) (n : ℕ) :
    deriv (zbTermF a b n) 0 - deriv (zbTermG a b x n) 0 =
      (Gamma (a + b) / (Gamma a * Gamma b)) *
        ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b / ((n ! : ℝ) ^ 2)) *
        (2 * digamma (n + 1) - digamma (a + n) - digamma (b + n) - log (1 - x)) := by
  rw [(hasDerivAt_zbTermF ha hb n le_rfl (by norm_num)).deriv,
    (hasDerivAt_zbTermG ha hb hx1 n le_rfl (by norm_num)).deriv, zbTermF_zero, zbTermG_zero]
  simp only [add_zero, sub_zero]
  rw [sum_inv_add_eq_digamma_sub zero_lt_one n, sum_inv_add_eq_digamma_sub ha n,
    sum_inv_add_eq_digamma_sub hb n, show (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 by ring]
  ring

private lemma abs_digamma_Icc_le {u₀ u : ℝ} (hu₀ : 0 < u₀) (hu_lo : u₀ ≤ u)
    (hu_hi : u ≤ u₀ + 1 / 2) :
    |digamma u| ≤ |digamma u₀| + 1 / (2 * u₀) + 2 / u₀ := by
  have hu : 0 < u := hu₀.trans_le hu_lo
  have h1 := abs_digamma_sub_log_le hu; have h2 := abs_digamma_sub_log_le hu₀
  have hlog_abs : |log u - log u₀| ≤ 1 / (2 * u₀) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hu₀ hu_lo))]
    refine (sub_le_sub_right (log_le_log hu hu_hi) _).trans ?_
    rw [← log_div (by positivity) hu₀.ne']
    exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp [hu₀.ne']; ring)
  have hA := abs_sub_le (digamma u) (log u) (log u₀)
  have hB := abs_sub_le (digamma u) (log u₀) (digamma u₀)
  have hC := abs_sub_le (digamma u) (digamma u₀) 0
  rw [abs_sub_comm (log u₀) (digamma u₀)] at hB; simp only [sub_zero] at hC
  have h1u : 1 / u ≤ 1 / u₀ := one_div_le_one_div_of_le hu₀ hu_lo
  have h2u : 1 / u₀ + 1 / (2 * u₀) + 1 / u₀ = 1 / (2 * u₀) + 2 / u₀ := by ring
  linarith

private lemma abs_digamma_one_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    |digamma (1 - s)| ≤ |digamma (1 / 2)| + 5 := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1ms : 0 < 1 - s := by linarith
  have h1 := abs_digamma_sub_log_le h1ms; have h2 := abs_digamma_sub_log_le h12
  have hlog_bd : |log (1 - s) - log (1 / 2)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log h12 (by linarith))), one_div, log_inv]
    have hlog2 : log 2 ≤ 1 := (log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)
    have hlog1 : log (1 - s) ≤ 0 := (log_le_log h1ms (by linarith)).trans_eq log_one
    linarith
  have hinv_le : 1 / (1 - s) ≤ 2 := by rw [div_le_iff₀ h1ms]; linarith
  have h12_eq : 1 / (1 / 2 : ℝ) = 2 := by norm_num
  have hA := abs_sub_le (digamma (1 - s)) (log (1 - s)) (log (1 / 2))
  have hB := abs_sub_le (digamma (1 - s)) (log (1 / 2)) (digamma (1 / 2))
  have hC := abs_sub_le (digamma (1 - s)) (digamma (1 / 2)) 0
  rw [abs_sub_comm (log (1 / 2)) (digamma (1 / 2))] at hB; simp only [sub_zero] at hC
  linarith

private lemma continuousOn_Gamma_const_add {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun t : ℝ ↦ Gamma (c + t)) (Icc 0 (1 / 2)) :=
  differentiableOn_Gamma_Ioi.continuousOn.comp (continuous_const.add continuous_id).continuousOn
    fun t ht ↦ by change 0 < c + t; linarith [ht.1]

private lemma exists_zbTerm_deriv_bound {a b x ρ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx1 : x < 1) (hρ : 1 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (1 / 2) →
      |deriv (zbTermF a b n) t| ≤ K * ρ ^ (3 * n) ∧
      |deriv (zbTermG a b x n) t| ≤ K * ρ ^ (3 * n) := by
  have ha12 : 0 < a + 1 / 2 := by positivity
  have hb12 : 0 < b + 1 / 2 := by positivity
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hcontF : ContinuousOn
      (fun t : ℝ ↦ Gamma (a + b + t) * Gamma (1 + t) / (Gamma (a + t) * Gamma (b + t)))
      (Icc 0 (1 / 2)) :=
    ContinuousOn.div
      ((continuousOn_Gamma_const_add (add_pos ha hb)).mul (continuousOn_Gamma_const_add one_pos))
      ((continuousOn_Gamma_const_add ha).mul (continuousOn_Gamma_const_add hb))
      fun t ht ↦ mul_ne_zero (Gamma_pos_of_pos (by linarith [ht.1])).ne'
        (Gamma_pos_of_pos (by linarith [ht.1])).ne'
  have hcontG : ContinuousOn
      (fun t : ℝ ↦ (1 - x) ^ t * (Gamma (a + b + t) * Gamma (1 - t) / (Gamma a * Gamma b)))
      (Icc 0 (1 / 2)) :=
    (ContinuousOn.rpow continuousOn_const continuousOn_id (fun _ _ ↦ Or.inl h1x_pos.ne')).mul
      (((continuousOn_Gamma_const_add (add_pos ha hb)).mul
        (differentiableOn_Gamma_Ioi.continuousOn.comp
          (continuous_const.sub continuous_id).continuousOn fun t ht ↦ by
            change 0 < 1 - t; linarith [ht.2])).div_const (Gamma a * Gamma b))
  obtain ⟨M_gF, hM_gF⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontF
  obtain ⟨M_gG, hM_gG⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontG
  let B (u : ℝ) : ℝ := |digamma u| + 1 / (2 * u) + 2 / u
  let A_F : ℝ := B (a + b) + B 1 + B a + B b
  let A_G : ℝ := |log (1 - x)| + B (a + b) + (|digamma (1 / 2)| + 5)
  obtain ⟨Ca, hCa, ha_bd⟩ := exists_ascPochhammer_div_factorial_le_pow ha hρ
  obtain ⟨Cb, hCb, hb_bd⟩ := exists_ascPochhammer_div_le_pow hb h12 hρ
  obtain ⟨Ca1, hCa1, ha1_bd⟩ := exists_ascPochhammer_div_factorial_le_pow ha12 hρ
  obtain ⟨Cb1, hCb1, hb1_bd⟩ := exists_ascPochhammer_div_le_pow hb12 one_pos hρ
  obtain ⟨Cn, hCn, hn_bd⟩ := exists_natCast_le_pow hρ
  let MF : ℝ := max M_gF 0; let MG : ℝ := max M_gG 0
  let K : ℝ := max (MF * Ca * Cb * (A_F + 2 * Cn))
    (MG * Ca1 * Cb1 * (A_G + (1 / a + 1 / b + 1) * Cn)) + 1
  refine ⟨K, by positivity, fun n t ht ↦ ?_⟩
  have ⟨ht0, ht1⟩ := ht
  have hab_t : 0 < a + b + t := by linarith
  have h1p_t : 0 < 1 + t := by linarith
  have ha_t : 0 < a + t := by linarith
  have hb_t : 0 < b + t := by linarith
  have h1m_t : 0 < 1 - t := by linarith
  have hF_abs : |zbTermF a b n t| ≤ MF * Ca * Cb * ρ ^ (2 * n) := by
    have hg_bd : |Gamma (a + b + t) * Gamma (1 + t) / (Gamma (a + t) * Gamma (b + t))| ≤ MF :=
      le_trans (by simpa only [Real.norm_eq_abs] using hM_gF t ht) (le_max_left _ _)
    have hpb : (ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval (1 - t) ≤ Cb * ρ ^ n :=
      (div_le_div_of_nonneg_left (ascPochhammer_eval_nonneg hb.le n) (ascPochhammer_pos n _ h12)
        (ascPochhammer_eval_le_of_le (u := 1 / 2) (v := 1 - t)
          (by norm_num) (by linarith) n)).trans (hb_bd n)
    have hpa_nn := ascPochhammer_eval_nonneg ha.le n
    have hpb_nn := ascPochhammer_eval_nonneg hb.le n
    have hpt_pos := ascPochhammer_pos n _ h1m_t
    dsimp only [zbTermF]
    rw [abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
        ((ascPochhammer ℝ n).eval (1 - t) * (n ! : ℝ))),
      show (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
        ((ascPochhammer ℝ n).eval (1 - t) * (n ! : ℝ)) =
        ((ascPochhammer ℝ n).eval a / (n ! : ℝ)) *
          ((ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval (1 - t)) by ring]
    calc _ ≤ MF * ((Ca * ρ ^ n) * (Cb * ρ ^ n)) :=
          mul_le_mul hg_bd (mul_le_mul (ha_bd n) hpb (by positivity) (by positivity))
            (by positivity) (le_max_right _ _)
      _ = MF * Ca * Cb * ρ ^ (2 * n) := by rw [two_mul, pow_add]; ring
  have hG_abs : |zbTermG a b x n t| ≤ MG * Ca1 * Cb1 * ρ ^ (2 * n) := by
    have hg_bd : |(1 - x) ^ t * (Gamma (a + b + t) * Gamma (1 - t) / (Gamma a * Gamma b))| ≤ MG :=
      le_trans (by simpa only [Real.norm_eq_abs] using hM_gG t ht) (le_max_left _ _)
    have hpa : (ascPochhammer ℝ n).eval (a + t) / (n ! : ℝ) ≤ Ca1 * ρ ^ n :=
      (div_le_div_of_nonneg_right
        (ascPochhammer_eval_le_of_le (u := a + t) (v := a + 1 / 2) ha_t.le (by linarith) n)
        (by positivity)).trans (ha1_bd n)
    have hpb :
        (ascPochhammer ℝ n).eval (b + t) / (ascPochhammer ℝ n).eval (1 + t) ≤ Cb1 * ρ ^ n :=
      (div_le_div₀ (ascPochhammer_eval_nonneg hb12.le n)
        (ascPochhammer_eval_le_of_le (u := b + t) (v := b + 1 / 2) hb_t.le (by linarith) n)
        (ascPochhammer_pos n _ one_pos)
        (ascPochhammer_eval_le_of_le (u := 1) (v := 1 + t) zero_le_one (by linarith) n)).trans
        (hb1_bd n)
    have hpa_nn := ascPochhammer_eval_nonneg ha_t.le n
    have hpb_nn := ascPochhammer_eval_nonneg hb_t.le n
    have hp1_pos := ascPochhammer_pos n _ h1p_t
    dsimp only [zbTermG]
    rw [abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (ascPochhammer ℝ n).eval (a + t) * (ascPochhammer ℝ n).eval (b + t) /
        ((ascPochhammer ℝ n).eval (1 + t) * (n ! : ℝ))),
      show (ascPochhammer ℝ n).eval (a + t) * (ascPochhammer ℝ n).eval (b + t) /
        ((ascPochhammer ℝ n).eval (1 + t) * (n ! : ℝ)) =
        ((ascPochhammer ℝ n).eval (a + t) / (n ! : ℝ)) *
          ((ascPochhammer ℝ n).eval (b + t) / (ascPochhammer ℝ n).eval (1 + t)) by ring]
    calc _ ≤ MG * ((Ca1 * ρ ^ n) * (Cb1 * ρ ^ n)) :=
          mul_le_mul hg_bd (mul_le_mul hpa hpb (by positivity) (by positivity))
            (by positivity) (le_max_right _ _)
      _ = MG * Ca1 * Cb1 * ρ ^ (2 * n) := by rw [two_mul, pow_add]; ring
  have h1ρ : 1 ≤ ρ ^ n := one_le_pow₀ hρ.le
  have h3n : 2 * n + n = 3 * n := by omega
  have hd_ab := abs_digamma_Icc_le (u := a + b + t) (add_pos ha hb) (by linarith) (by linarith)
  have hd_1 := abs_digamma_Icc_le (u := 1 + t) zero_lt_one (by linarith) (by linarith)
  have hd_a := abs_digamma_Icc_le (u := a + t) ha (by linarith) (by linarith)
  have hd_b := abs_digamma_Icc_le (u := b + t) hb (by linarith) (by linarith)
  have hF_fac : |digamma (a + b + t) + digamma (1 + t) - digamma (a + t) - digamma (b + t) +
      ∑ j ∈ range n, (1 - t + j)⁻¹| ≤ (A_F + 2 * Cn) * ρ ^ n := by
    have hs1 : |∑ j ∈ range n, (1 - t + j)⁻¹| ≤ 2 * (n : ℝ) :=
      (sum_inv_add_abs_le h1m_t n).trans (by rw [div_le_iff₀ h1m_t]; nlinarith)
    have h1 := abs_add_le (digamma (a + b + t) + digamma (1 + t) - digamma (a + t) -
      digamma (b + t)) (∑ j ∈ range n, (1 - t + j)⁻¹)
    have h2 := abs_sub_le (digamma (a + b + t) + digamma (1 + t) - digamma (a + t)) 0
      (digamma (b + t))
    have h3 := abs_sub_le (digamma (a + b + t) + digamma (1 + t)) 0 (digamma (a + t))
    have h4 := abs_add_le (digamma (a + b + t)) (digamma (1 + t))
    simp only [sub_zero, zero_sub, abs_neg] at h2 h3
    have hs_cn := hs1.trans (mul_le_mul_of_nonneg_left (hn_bd n) zero_le_two)
    have htri : |digamma (a + b + t) + digamma (1 + t) - digamma (a + t) - digamma (b + t) +
        ∑ j ∈ range n, (1 - t + j)⁻¹| ≤ A_F + 2 * (Cn * ρ ^ n) := by
      dsimp only [A_F, B] at *; linarith
    exact htri.trans
      ((add_le_add (le_mul_of_one_le_right (by positivity) h1ρ) le_rfl).trans_eq (by ring))
  have hG_fac : |log (1 - x) + digamma (a + b + t) - digamma (1 - t) +
      ∑ j ∈ range n, (a + t + j)⁻¹ + ∑ j ∈ range n, (b + t + j)⁻¹ -
      ∑ j ∈ range n, (1 + t + j)⁻¹| ≤ (A_G + (1 / a + 1 / b + 1) * Cn) * ρ ^ n := by
    have hd2 := abs_digamma_one_sub_le ht0 ht1
    have hsn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsa := (sum_inv_add_abs_le ha_t n).trans (div_le_div_of_nonneg_left hsn ha (by linarith))
    have hsb := (sum_inv_add_abs_le hb_t n).trans (div_le_div_of_nonneg_left hsn hb (by linarith))
    have hs1 : |∑ j ∈ range n, (1 + t + j)⁻¹| ≤ (n : ℝ) :=
      (sum_inv_add_abs_le h1p_t n).trans (by rw [div_le_iff₀ h1p_t]; nlinarith)
    have h1 := abs_sub_le (log (1 - x) + digamma (a + b + t) - digamma (1 - t) +
      ∑ j ∈ range n, (a + t + j)⁻¹ + ∑ j ∈ range n, (b + t + j)⁻¹) 0
      (∑ j ∈ range n, (1 + t + j)⁻¹)
    have h2 := abs_add_le (log (1 - x) + digamma (a + b + t) - digamma (1 - t) +
      ∑ j ∈ range n, (a + t + j)⁻¹) (∑ j ∈ range n, (b + t + j)⁻¹)
    have h3 := abs_add_le (log (1 - x) + digamma (a + b + t) - digamma (1 - t))
      (∑ j ∈ range n, (a + t + j)⁻¹)
    have h4 := abs_sub_le (log (1 - x) + digamma (a + b + t)) 0 (digamma (1 - t))
    have h5 := abs_add_le (log (1 - x)) (digamma (a + b + t))
    simp only [sub_zero, zero_sub, abs_neg] at h1 h4
    have hS : (n : ℝ) / a + (n : ℝ) / b + (n : ℝ) ≤ (1 / a + 1 / b + 1) * (Cn * ρ ^ n) :=
      (show (n : ℝ) / a + (n : ℝ) / b + (n : ℝ) = (1 / a + 1 / b + 1) * (n : ℝ) by ring).trans_le
        (mul_le_mul_of_nonneg_left (hn_bd n) (by positivity))
    have htri : |log (1 - x) + digamma (a + b + t) - digamma (1 - t) +
        ∑ j ∈ range n, (a + t + j)⁻¹ + ∑ j ∈ range n, (b + t + j)⁻¹ -
        ∑ j ∈ range n, (1 + t + j)⁻¹| ≤ A_G + (1 / a + 1 / b + 1) * (Cn * ρ ^ n) := by
      dsimp only [A_G, B] at *; linarith
    exact htri.trans
      ((add_le_add (le_mul_of_one_le_right (by positivity) h1ρ) le_rfl).trans_eq (by ring))
  constructor
  · rw [(hasDerivAt_zbTermF ha hb n ht0 ht1).deriv, abs_mul]
    calc _ ≤ (MF * Ca * Cb * ρ ^ (2 * n)) * ((A_F + 2 * Cn) * ρ ^ n) :=
          mul_le_mul hF_abs hF_fac (abs_nonneg _) (by positivity)
      _ = (MF * Ca * Cb * (A_F + 2 * Cn)) * ρ ^ (3 * n) := by rw [← h3n, pow_add]; ring
      _ ≤ K * ρ ^ (3 * n) := by
          gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  · rw [(hasDerivAt_zbTermG ha hb hx1 n ht0 ht1).deriv, abs_mul]
    calc _ ≤ (MG * Ca1 * Cb1 * ρ ^ (2 * n)) * ((A_G + (1 / a + 1 / b + 1) * Cn) * ρ ^ n) :=
          mul_le_mul hG_abs hG_fac (abs_nonneg _) (by positivity)
      _ = (MG * Ca1 * Cb1 * (A_G + (1 / a + 1 / b + 1) * Cn)) * ρ ^ (3 * n) := by
          rw [← h3n, pow_add]; ring
      _ ≤ K * ρ ^ (3 * n) := by
          gcongr; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)

/-! ### 3. Main Theorems: Logarithmic Series Expansion and Boundary Asymptotics -/

/-- **Zero-balanced Gauss hypergeometric logarithmic expansion** on `(0, 1)` (Abramowitz–Stegun
15.3.10 / DLMF 15.8.10; Andrews–Askey–Roy Theorem 2.1.3): for `0 < a`, `0 < b`, and
`x ∈ (0, 1)`, `₂F₁(a, b; a + b; x) = (Γ(a + b) / (Γ(a) * Γ(b))) * ∑' n, ((a)_n (b)_n / (n!)²) *
(2 ψ(n + 1) - ψ(a + n) - ψ(b + n) - log (1 - x)) * (1 - x)^n`. -/
theorem ordinaryHypergeometric_zeroBalanced_eq_tsum {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a b (a + b) x =
      (Gamma (a + b) / (Gamma a * Gamma b)) *
        ∑' n : ℕ, ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b / ((n ! : ℝ) ^ 2)) *
          (2 * digamma (n + 1) - digamma (a + n) - digamma (b + n) - log (1 - x)) *
          (1 - x) ^ n := by
  have hx0 : 0 < x := hx.1; have hx1 : x < 1 := hx.2
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) / ((k : ℝ) + 1)
  have hε_pos (k : ℕ) : 0 < ε k := by positivity
  have hε_le (k : ℕ) : ε k ≤ 1 / 2 := by
    dsimp only [ε]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
  obtain ⟨ρ, hρ_gt1, hρ3_lt⟩ := zb_geom_rho_of_Ioo hx0 hx1
  have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have hLHS_lim : Tendsto (fun k ↦ ordinaryHypergeometric a b (a + b + ε k) x) atTop
      (𝓝 (ordinaryHypergeometric a b (a + b) x)) := by
    have hbound : Summable fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b (a + b) n * x ^ n‖ :=
      (hasSum_ordinaryHypergeometric a b (a + b) hx_norm).summable.norm
    have hlim : Tendsto
        (fun k : ℕ ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b (a + b + ε k) n * x ^ n)
        atTop (𝓝 (∑' n : ℕ, ordinaryHypergeometricCoefficient a b (a + b) n * x ^ n)) := by
      refine tendsto_tsum_of_dominated_convergence hbound (fun n ↦ ?_) ?_
      · have hpab : (ascPochhammer ℝ n).eval (a + b) ≠ 0 :=
          (ascPochhammer_pos n _ (add_pos ha hb)).ne'
        have ht_ev : Tendsto (fun k ↦ (ascPochhammer ℝ n).eval (a + b + ε k)) atTop
            (𝓝 ((ascPochhammer ℝ n).eval (a + b))) :=
          ((ascPochhammer ℝ n).continuous.continuousAt.tendsto).comp
            (by simpa only [add_zero] using (tendsto_const_nhds (x := a + b)).add hε_lim)
        simpa [ordinaryHypergeometricCoefficient] using
          ((ht_ev.inv₀ hpab).const_mul ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a *
            (ascPochhammer ℝ n).eval b)).mul_const (x ^ n)
      · refine Eventually.of_forall fun k n ↦ ?_
        have hpc_le := ascPochhammer_eval_le_of_le (u := a + b) (v := a + b + ε k)
          (by positivity) (by linarith [hε_pos k]) n
        have hpc_pos : 0 < (ascPochhammer ℝ n).eval (a + b) := ascPochhammer_pos n _ (add_pos ha hb)
        have hpc_k : 0 < (ascPochhammer ℝ n).eval (a + b + ε k) :=
          ascPochhammer_pos n _ (by linarith [hε_pos k])
        have ha_nn := ascPochhammer_eval_nonneg ha.le n
        have hb_nn := ascPochhammer_eval_nonneg hb.le n
        have hfac_nn : 0 ≤ (n ! : ℝ) := Nat.cast_nonneg _
        simp only [ordinaryHypergeometricCoefficient, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_nonneg hfac_nn, abs_of_nonneg ha_nn, abs_of_nonneg hb_nn,
          abs_of_nonneg hpc_k.le, abs_of_nonneg hpc_pos.le]
        gcongr
    rw [← (hasSum_ordinaryHypergeometric a b (a + b) hx_norm).tsum_eq]
    exact hlim.congr fun k ↦ (hasSum_ordinaryHypergeometric a b (a + b + ε k) hx_norm).tsum_eq
  obtain ⟨K, _, hK⟩ := exists_zbTerm_deriv_bound ha hb hx1 hρ_gt1
  have hRHS_bound : Summable (fun n : ℕ ↦ 2 * K * (ρ ^ 3 * (1 - x)) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hρ3_lt).mul_left (2 * K)
  have hRHS_lim : Tendsto (fun k : ℕ ↦
      ∑' n : ℕ, ((zbTermF a b n (ε k) - zbTermG a b x n (ε k)) / ε k) * (1 - x) ^ n) atTop
      (𝓝 (∑' n : ℕ, (deriv (zbTermF a b n) 0 - deriv (zbTermG a b x n) 0) * (1 - x) ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hRHS_bound (fun n ↦ ?_) ?_
    · have hFd := hasDerivAt_zbTermF ha hb n le_rfl (by norm_num)
      have hGd := hasDerivAt_zbTermG ha hb hx1 n le_rfl (by norm_num)
      have hε_gt : Tendsto ε atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
          (Eventually.of_forall hε_pos)
      have hF_lim : Tendsto (fun k ↦ (zbTermF a b n (ε k) - zbTermF a b n 0) / ε k) atTop
          (𝓝 (deriv (zbTermF a b n) 0)) := by
        rw [hFd.deriv]
        exact (hFd.tendsto_slope_zero_right.comp hε_gt).congr fun k ↦ by
          simp only [Function.comp_apply, zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm]
      have hG_lim : Tendsto (fun k ↦ (zbTermG a b x n (ε k) - zbTermG a b x n 0) / ε k) atTop
          (𝓝 (deriv (zbTermG a b x n) 0)) := by
        rw [hGd.deriv]
        exact (hGd.tendsto_slope_zero_right.comp hε_gt).congr fun k ↦ by
          simp only [Function.comp_apply, zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm]
      have hFG0 : zbTermF a b n 0 = zbTermG a b x n 0 := by rw [zbTermF_zero, zbTermG_zero]
      exact ((hF_lim.sub hG_lim).mul_const ((1 - x) ^ n)).congr fun k ↦ by rw [hFG0]; ring
    · refine Eventually.of_forall fun k n ↦ ?_
      have hFG0 : zbTermF a b n 0 = zbTermG a b x n 0 := by rw [zbTermF_zero, zbTermG_zero]
      have hF_lip := (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
        (fun t (ht : t ∈ Icc (0 : ℝ) (1 / 2)) ↦
          (hasDerivAt_zbTermF ha hb n ht.1 ht.2).differentiableAt)
        (fun t (ht : t ∈ Icc (0 : ℝ) (1 / 2)) ↦ by simpa [Real.norm_eq_abs] using (hK n t ht).1)
        (left_mem_Icc.mpr (by norm_num)) ⟨(hε_pos k).le, hε_le k⟩
      have hG_lip := (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
        (fun t (ht : t ∈ Icc (0 : ℝ) (1 / 2)) ↦
          (hasDerivAt_zbTermG ha hb hx1 n ht.1 ht.2).differentiableAt)
        (fun t (ht : t ∈ Icc (0 : ℝ) (1 / 2)) ↦ by simpa [Real.norm_eq_abs] using (hK n t ht).2)
        (left_mem_Icc.mpr (by norm_num)) ⟨(hε_pos k).le, hε_le k⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos (hε_pos k)] at hF_lip hG_lip
      have hquot : |(zbTermF a b n (ε k) - zbTermG a b x n (ε k)) / ε k| ≤ 2 * K * ρ ^ (3 * n) := by
        have htri : |zbTermF a b n (ε k) - zbTermG a b x n (ε k)| ≤
            |zbTermF a b n (ε k) - zbTermF a b n 0| +
            |zbTermG a b x n (ε k) - zbTermG a b x n 0| := by
          have h1 := abs_sub_le (zbTermF a b n (ε k)) (zbTermF a b n 0) (zbTermG a b x n (ε k))
          rw [hFG0, abs_sub_comm (zbTermG a b x n 0) (zbTermG a b x n (ε k))] at h1
          simpa [hFG0] using h1
        rw [abs_div, abs_of_pos (hε_pos k), div_le_iff₀ (hε_pos k)]; linarith [hF_lip, hG_lip, htri]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos h1x_pos]
      calc _ ≤ (2 * K * ρ ^ (3 * n)) * (1 - x) ^ n :=
            mul_le_mul_of_nonneg_right hquot (pow_nonneg h1x_pos.le n)
        _ = 2 * K * (ρ ^ 3 * (1 - x)) ^ n := by rw [pow_mul, mul_pow]; ring
  have h1x_norm : ‖1 - x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos h1x_pos]; linarith
  have hConn (k : ℕ) :
      ordinaryHypergeometric a b (a + b + ε k) x =
        ∑' n : ℕ, ((zbTermF a b n (ε k) - zbTermG a b x n (ε k)) / ε k) * (1 - x) ^ n := by
    have hεk_pos : 0 < ε k := hε_pos k
    have hnotint : ∀ m : ℤ, (a + b + ε k) - a - b ≠ m := fun m hm ↦ by
      have hm_eq : ε k = (m : ℝ) := by linarith
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.cast_pos.mp (hm_eq ▸ hεk_pos)
      linarith [hε_le k]
    have hC := ordinaryHypergeometric_connection_one_sub
      (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hnotint hx
    have hGe : Gamma (ε k) = Gamma (1 + ε k) / ε k := by
      rw [add_comm (1 : ℝ) (ε k), Gamma_add_one hεk_pos.ne', mul_div_cancel_left₀ _ hεk_pos.ne']
    have hGne : Gamma (-ε k) = -(Gamma (1 - ε k) / ε k) := by
      have hg : Gamma (1 - ε k) = -ε k * Gamma (-ε k) := by
        simpa [sub_eq_neg_add] using Gamma_add_one (neg_ne_zero.mpr hεk_pos.ne')
      rw [hg]; field_simp [hεk_pos.ne']
    have hs1 : Summable (fun n : ℕ ↦ (zbTermF a b n (ε k) / ε k) * (1 - x) ^ n) :=
      ((hasSum_ordinaryHypergeometric a b (1 - ε k) h1x_norm).summable.mul_left
        ((Gamma (a + b + ε k) * Gamma (1 + ε k) / (Gamma (a + ε k) * Gamma (b + ε k))) /
          ε k)).congr fun n ↦ by simp only [zbTermF, ordinaryHypergeometricCoefficient]; ring
    have hs2 : Summable (fun n : ℕ ↦ (zbTermG a b x n (ε k) / ε k) * (1 - x) ^ n) :=
      ((hasSum_ordinaryHypergeometric (b + ε k) (a + ε k) (1 + ε k) h1x_norm).summable.mul_left
        ((1 - x) ^ (ε k) * (Gamma (a + b + ε k) * Gamma (1 - ε k) / (Gamma a * Gamma b)) /
          ε k)).congr fun n ↦ by simp only [zbTermG, ordinaryHypergeometricCoefficient]; ring
    have hF_sum : (Gamma (a + b + ε k) * Gamma (ε k) / (Gamma (b + ε k) * Gamma (a + ε k))) *
          ordinaryHypergeometric a b (1 - ε k) (1 - x) =
        ∑' n : ℕ, (zbTermF a b n (ε k) / ε k) * (1 - x) ^ n := by
      rw [← (hasSum_ordinaryHypergeometric a b (1 - ε k) h1x_norm).tsum_eq, ← tsum_mul_left, hGe]
      exact tsum_congr fun n ↦ by simp only [zbTermF, ordinaryHypergeometricCoefficient]; ring
    have hG_sum : (1 - x) ^ (ε k) *
          (Gamma (a + b + ε k) * Gamma (-ε k) / (Gamma a * Gamma b)) *
          ordinaryHypergeometric (b + ε k) (a + ε k) (1 + ε k) (1 - x) =
        -(∑' n : ℕ, (zbTermG a b x n (ε k) / ε k) * (1 - x) ^ n) := by
      rw [← (hasSum_ordinaryHypergeometric (b + ε k) (a + ε k) (1 + ε k) h1x_norm).tsum_eq,
        ← tsum_mul_left, hGne, ← tsum_neg]
      exact tsum_congr fun n ↦ by simp only [zbTermG, ordinaryHypergeometricCoefficient]; ring
    rw [hC, show a + b + ε k - a - b = ε k by ring, show a + b + ε k - a = b + ε k by ring,
      show a + b + ε k - b = a + ε k by ring, show a + b - (a + b + ε k) + 1 = 1 - ε k by ring,
      show a + b - (a + b + ε k) = -ε k by ring, show ε k + 1 = 1 + ε k by ring, hF_sum, hG_sum,
      ← sub_eq_add_neg, ← hs1.tsum_sub hs2]
    exact tsum_congr fun n ↦ by ring
  rw [tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun k ↦ (hConn k).symm)]
  have hterm_eq (n : ℕ) : (deriv (zbTermF a b n) 0 - deriv (zbTermG a b x n) 0) * (1 - x) ^ n =
      (Gamma (a + b) / (Gamma a * Gamma b)) *
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b / ((n ! : ℝ) ^ 2)) *
          (2 * digamma (n + 1) - digamma (a + n) - digamma (b + n) - log (1 - x)) *
          (1 - x) ^ n) := by rw [deriv_zbTermF_sub_zbTermG_at_zero ha hb hx1 n]; ring
  simp_rw [hterm_eq, tsum_mul_left]

private lemma tendsto_one_sub_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (continuousAt_id (x := (1 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_pos.mpr hx)

/-- **Logarithmic boundary limit of the zero-balanced Gauss hypergeometric function** as
`x → 1⁻`: for `0 < a` and `0 < b`,
`₂F₁(a, b; a + b; x) + (Γ(a + b) / (Γ(a) * Γ(b))) * log (1 - x) →
(Γ(a + b) / (Γ(a) * Γ(b))) * (-2 * γ - ψ(a) - ψ(b))`. -/
theorem tendsto_ordinaryHypergeometric_zeroBalanced_add_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto
      (fun x : ℝ ↦ ordinaryHypergeometric a b (a + b) x +
        (Gamma (a + b) / (Gamma a * Gamma b)) * log (1 - x))
      (𝓝[<] 1)
      (𝓝 ((Gamma (a + b) / (Gamma a * Gamma b)) *
        (-2 * eulerMascheroniConstant - digamma a - digamma b))) := by
  have hGa : Gamma a ≠ 0 := (Gamma_pos_of_pos ha).ne'
  have hGb : Gamma b ≠ 0 := (Gamma_pos_of_pos hb).ne'
  have hGab : Gamma (a + b) ≠ 0 := (Gamma_pos_of_pos (add_pos ha hb)).ne'
  have h := (tendsto_ordinaryHypergeometric_zeroBalanced_sub_div_zero ha hb).add_const
    (zeroBalancedConst a b / eulerBeta a b)
  rw [zero_add, eulerBeta_def, zeroBalancedConst_def] at h
  have hlim : (-2 * eulerMascheroniConstant - digamma a - digamma b) /
      (Gamma a * Gamma b / Gamma (a + b)) =
      (Gamma (a + b) / (Gamma a * Gamma b)) *
        (-2 * eulerMascheroniConstant - digamma a - digamma b) := by
    field_simp
  rw [← hlim]
  exact h.congr fun x ↦ by field_simp; ring

/-- For `0 < a` and `0 < b`, `(1 - x) * ₂F₁(a, b; a + b; x) → 0` as `x → 1⁻`. -/
theorem tendsto_one_sub_mul_ordinaryHypergeometric_zeroBalanced {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ (1 - x) * ordinaryHypergeometric a b (a + b) x) (𝓝[<] 1) (𝓝 0) := by
  simpa only [rpow_one] using
    tendsto_rpow_mul_ordinaryHypergeometric_zeroBalanced_zero ha hb zero_lt_one

/-- For `0 < a` and `0 < b`, `(1 - x) * log (1 - x) * ₂F₁(a, b; a + b; x) → 0` as `x → 1⁻`. -/
theorem tendsto_one_sub_mul_log_mul_ordinaryHypergeometric_zeroBalanced {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ (1 - x) * log (1 - x) * ordinaryHypergeometric a b (a + b) x)
      (𝓝[<] 1) (𝓝 0) := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := tendsto_rpow_mul_ordinaryHypergeometric_zeroBalanced_zero ha hb h12
  have h2 : Tendsto (fun x : ℝ ↦ log (1 - x) * (1 - x) ^ (1 / 2 : ℝ)) (𝓝[<] 1) (𝓝 0) :=
    (tendsto_log_mul_rpow_nhdsGT_zero h12).comp tendsto_one_sub_nhdsGT_zero
  have hmul : Tendsto (fun x : ℝ ↦ (log (1 - x) * (1 - x) ^ (1 / 2 : ℝ)) *
      ((1 - x) ^ (1 / 2 : ℝ) * ordinaryHypergeometric a b (a + b) x)) (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero] using h2.mul h1
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hr : (1 - x) ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ) = 1 - x := by
    rw [← rpow_add (sub_pos.mpr hx)]; norm_num
  linear_combination (log (1 - x) * ordinaryHypergeometric a b (a + b) x) * hr

end Real

end
