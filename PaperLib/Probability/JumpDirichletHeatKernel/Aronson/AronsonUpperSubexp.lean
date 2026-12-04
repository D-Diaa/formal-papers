module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.DaviesGauge

/-!
# Whole-Space Aronson Upper Bounds: Helpers, Pure-Stable, and Sub-Exponential Regimes

Provides elementary analytic helpers, the small-time polynomial off-diagonal bound, and the
whole-space Aronson upper bounds for the pure-stable ($\beta = 0$) and sub-exponential
($0 < \beta \le 1$) tempering regimes.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Elementary Analytic Helpers and Two-Bound Case Split -/

section UpperHelpers

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Elementary logarithmic-vs-power bound: $(\log s)^p \le p^p s$ for $s \ge 1$ and $p > 0$. -/
lemma log_rpow_le_mul {s p : ℝ} (hs : 1 ≤ s) (hp : 0 < p) :
    (Real.log s) ^ p ≤ p ^ p * s := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsp : 0 < s ^ (1 / p) := Real.rpow_pos_of_pos hs0 _
  have hlog : Real.log s ≤ p * s ^ (1 / p) := by
    have h1 : Real.log (s ^ (1 / p)) ≤ s ^ (1 / p) :=
      (Real.log_le_sub_one_of_pos hsp).trans (by linarith)
    rw [Real.log_rpow hs0] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hp.le
    rwa [← mul_assoc, mul_one_div_cancel hp.ne', one_mul] at h2
  have hpow := Real.rpow_le_rpow (Real.log_nonneg hs) hlog hp.le
  rw [Real.mul_rpow hp.le hsp.le, ← Real.rpow_mul hs0.le, one_div_mul_cancel hp.ne',
    Real.rpow_one] at hpow
  exact hpow

/-- Factorial decay of the exponential: $e^{-a u} \le (m! / a^m)\,u^{-m}$ for $a, u > 0$. -/
lemma exp_neg_mul_le_factorial_mul_rpow {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (m : ℕ) :
    Real.exp (-a * u) ≤ ((m.factorial : ℝ) / a ^ m) * u ^ (-(m : ℝ)) := by
  have hlb := Real.pow_div_factorial_le_exp (a * u) (mul_nonneg ha.le hu.le) m
  have hpos : 0 < (a * u) ^ m / (m.factorial : ℝ) := by positivity
  have h1 : Real.exp (-a * u) ≤ ((a * u) ^ m / (m.factorial : ℝ))⁻¹ := by
    rw [show -a * u = -(a * u) by ring, Real.exp_neg]
    exact inv_anti₀ hpos hlb
  refine h1.trans_eq ?_
  rw [inv_div, mul_pow, Real.rpow_neg hu.le, Real.rpow_natCast, div_mul_eq_div_div,
    div_eq_mul_inv]

/-- Small-time dominance of $t^{-d/\alpha}$ over $\max(t^{-d/\alpha}, t^{-d/2})$ on $(0, T]$. -/
lemma max_rpow_le_smallTime (hd : 1 ≤ d) {α T t : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (ht : 0 < t) (htT : t ≤ T) :
    max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) ≤
      max 1 (T ^ ((d : ℝ) / α - (d : ℝ) / 2)) * t ^ (-(d : ℝ) / α) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hexp_pos : 0 < (d : ℝ) / α - (d : ℝ) / 2 := by
    rw [sub_pos]; exact div_lt_div_of_pos_left hd_pos hα₀ hα₂
  have h1 : t ^ (-(d : ℝ) / α) ≤
      max 1 (T ^ ((d : ℝ) / α - (d : ℝ) / 2)) * t ^ (-(d : ℝ) / α) :=
    le_mul_of_one_le_left (Real.rpow_nonneg ht.le _) (le_max_left _ _)
  have h2 : t ^ (-(d : ℝ) / 2) ≤
      max 1 (T ^ ((d : ℝ) / α - (d : ℝ) / 2)) * t ^ (-(d : ℝ) / α) := by
    have hsplit : t ^ (-(d : ℝ) / 2) =
        t ^ ((d : ℝ) / α - (d : ℝ) / 2) * t ^ (-(d : ℝ) / α) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow ht.le htT hexp_pos.le).trans (le_max_right _ _))
      (Real.rpow_nonneg ht.le _)
  exact max_le h1 h2

/-- Large-time dominance of $t^{-d/2}$ over $\max(t^{-d/\alpha}, t^{-d/2})$ on $[T, \infty)$. -/
lemma max_rpow_le_largeTime (hd : 1 ≤ d) {α T t : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hT : 0 < T) (hTt : T ≤ t) :
    max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) ≤
      max 1 (T ^ ((d : ℝ) / 2 - (d : ℝ) / α)) * t ^ (-(d : ℝ) / 2) := by
  have ht : 0 < t := hT.trans_le hTt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hexp_pos : 0 < (d : ℝ) / α - (d : ℝ) / 2 := by
    rw [sub_pos]; exact div_lt_div_of_pos_left hd_pos hα₀ hα₂
  have h1 : t ^ (-(d : ℝ) / α) ≤
      max 1 (T ^ ((d : ℝ) / 2 - (d : ℝ) / α)) * t ^ (-(d : ℝ) / 2) := by
    have hsplit : t ^ (-(d : ℝ) / α) =
        t ^ ((d : ℝ) / 2 - (d : ℝ) / α) * t ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hanti : t ^ ((d : ℝ) / 2 - (d : ℝ) / α) ≤ T ^ ((d : ℝ) / 2 - (d : ℝ) / α) := by
      rw [show (d : ℝ) / 2 - (d : ℝ) / α = -((d : ℝ) / α - (d : ℝ) / 2) by ring,
        Real.rpow_neg ht.le, Real.rpow_neg hT.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hT _) (Real.rpow_le_rpow hT.le hTt hexp_pos.le)
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (hanti.trans (le_max_right _ _))
      (Real.rpow_nonneg ht.le _)
  have h2 : t ^ (-(d : ℝ) / 2) ≤
      max 1 (T ^ ((d : ℝ) / 2 - (d : ℝ) / α)) * t ^ (-(d : ℝ) / 2) :=
    le_mul_of_one_le_left (Real.rpow_nonneg ht.le _) (le_max_left _ _)
  exact max_le h1 h2

/-- Universal two-bound case-split lemma: combines the small-jump Davies–Meyer bound (when
$c_0 e^3 K^\alpha t \le r^\alpha$) with an exponential on-diagonal-prefactor bound
$C_2 t^{-d/\alpha} e^{-a_2 M} + \mathrm{Tail}_2$ to produce the off-diagonal prefactor
$t r^{-d-\alpha} e^{-(a_2 / 2) M}$ without losing decay in $M$. -/
lemma twoBound_caseSplit_smallTime {α c₀ t r M a₂ C₁ C₂ Tail₁ Tail₂ val : ℝ}
    (hα : 0 < α) (hc₀ : 0 < c₀) (ht : 0 < t) (hr : 0 < r) (hM : 0 ≤ M) (ha₂ : 0 < a₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    let K : ℕ := Nat.ceil (12 * ((d : ℝ) / α + 1)) + 1
    (c₀ * Real.exp 3 * (K : ℝ) ^ α * t ≤ r ^ α →
      val ≤ C₁ * t * r ^ (-(d : ℝ) - α) *
        (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6) + Tail₁) →
    (val ≤ C₂ * t ^ (-(d : ℝ) / α) * Real.exp (-a₂ * M) + Tail₂) →
    val ≤ max C₁ (C₂ * (c₀ * Real.exp 3 * (K : ℝ) ^ α) ^ ((d : ℝ) / α + 1)) *
        t * r ^ (-(d : ℝ) - α) * Real.exp (-(a₂ / 2) * M) + max Tail₁ Tail₂ := by
  intro K hbd1 hbd2
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hK_ge : 12 * ((d : ℝ) / α + 1) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let A : ℝ := c₀ * Real.exp 3 * (K : ℝ) ^ α
  have hA_pos : 0 < A := by positivity
  let u : ℝ := c₀ * (K : ℝ) ^ α * t / r ^ α
  have hu_pos : 0 < u := by positivity
  by_cases hcase : A * t ≤ r ^ α ∧ u ^ ((K : ℝ) / 6) ≤ Real.exp (-(a₂ / 2) * M)
  · have h1 := hbd1 hcase.1
    have hcoeff : C₁ * t * r ^ (-(d : ℝ) - α) * u ^ ((K : ℝ) / 6) ≤
        max C₁ (C₂ * A ^ ((d : ℝ) / α + 1)) * t * r ^ (-(d : ℝ) - α) *
          Real.exp (-(a₂ / 2) * M) := by
      have hfactor : 0 ≤ t * r ^ (-(d : ℝ) - α) := by positivity
      calc C₁ * t * r ^ (-(d : ℝ) - α) * u ^ ((K : ℝ) / 6)
          ≤ C₁ * t * r ^ (-(d : ℝ) - α) * Real.exp (-(a₂ / 2) * M) :=
            mul_le_mul_of_nonneg_left hcase.2 (by positivity)
        _ ≤ max C₁ (C₂ * A ^ ((d : ℝ) / α + 1)) * t * r ^ (-(d : ℝ) - α) *
              Real.exp (-(a₂ / 2) * M) := by
            have := mul_le_mul_of_nonneg_right (le_max_left C₁ (C₂ * A ^ ((d : ℝ) / α + 1)))
              (mul_nonneg hfactor (Real.exp_nonneg (-(a₂ / 2) * M)))
            linarith
    linarith [le_max_left Tail₁ Tail₂]
  · have ht_lb : (r ^ α / A) * Real.exp (-(3 * a₂ / (K : ℝ)) * M) ≤ t := by
      by_cases h1 : r ^ α < A * t
      · have hle1 : Real.exp (-(3 * a₂ / (K : ℝ)) * M) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ (3 * a₂ / (K : ℝ)) * M := by positivity
            linarith)
        calc (r ^ α / A) * Real.exp (-(3 * a₂ / (K : ℝ)) * M)
            ≤ (r ^ α / A) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = r ^ α / A := mul_one _
          _ ≤ t := (div_le_iff₀ hA_pos).mpr (by linarith)
      · push Not at h1
        have h2 : Real.exp (-(a₂ / 2) * M) < u ^ ((K : ℝ) / 6) := by
          by_contra hc; exact hcase ⟨h1, not_lt.mp hc⟩
        have hpow := Real.rpow_le_rpow (Real.exp_nonneg _) h2.le
          (show (0 : ℝ) ≤ 6 / (K : ℝ) by positivity)
        rw [← Real.exp_mul, ← Real.rpow_mul hu_pos.le,
          show ((K : ℝ) / 6) * (6 / (K : ℝ)) = 1 by field_simp [hK_pos.ne'],
          Real.rpow_one,
          show -(a₂ / 2) * M * (6 / (K : ℝ)) = -(3 * a₂ / (K : ℝ)) * M by ring] at hpow
        have hu_le : u ≤ A * t / r ^ α := by
          dsimp only [u, A]
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
          have he3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
          have hfac : 0 ≤ c₀ * (K : ℝ) ^ α * t := by positivity
          nlinarith
        have h3 := hpow.trans hu_le
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hr α)] at h3
        rw [div_mul_eq_mul_div, div_le_iff₀ hA_pos]
        linarith
    have hpow_neg : t ^ (-((d : ℝ) / α + 1)) ≤
        A ^ ((d : ℝ) / α + 1) * r ^ (-(d : ℝ) - α) *
          Real.exp ((3 * a₂ * ((d : ℝ) / α + 1) / (K : ℝ)) * M) := by
      have hbase_pos : 0 < (r ^ α / A) * Real.exp (-(3 * a₂ / (K : ℝ)) * M) := by positivity
      have hinv := inv_anti₀ hbase_pos ht_lb
      have hrp := Real.rpow_le_rpow (by positivity) hinv
        (show (0 : ℝ) ≤ (d : ℝ) / α + 1 by positivity)
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at hrp
      refine hrp.trans_eq ?_
      rw [mul_inv, inv_div, ← Real.exp_neg,
        Real.mul_rpow (by positivity) (Real.exp_nonneg _),
        Real.div_rpow hA_pos.le (Real.rpow_nonneg hr.le _),
        ← Real.rpow_mul hr.le, ← Real.exp_mul,
        show α * ((d : ℝ) / α + 1) = (d : ℝ) + α by field_simp [hα.ne'],
        div_eq_mul_inv, ← Real.rpow_neg hr.le,
        show -((d : ℝ) + α) = -(d : ℝ) - α by ring,
        show -(-(3 * a₂ / (K : ℝ)) * M) * ((d : ℝ) / α + 1) =
          (3 * a₂ * ((d : ℝ) / α + 1) / (K : ℝ)) * M by ring]
    have hexp_small :
        3 * a₂ * ((d : ℝ) / α + 1) / (K : ℝ) * M ≤ (a₂ / 2) * M := by
      have hdiv : 3 * a₂ * ((d : ℝ) / α + 1) / (K : ℝ) ≤ a₂ / 2 := by
        rw [div_le_iff₀ hK_pos]; nlinarith
      exact mul_le_mul_of_nonneg_right hdiv hM
    have ht_eq : t ^ (-(d : ℝ) / α) = t * t ^ (-((d : ℝ) / α + 1)) := by
      conv_rhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; congr 1; ring
    have hstep : t ^ (-(d : ℝ) / α) * Real.exp (-a₂ * M) ≤
        A ^ ((d : ℝ) / α + 1) * t * r ^ (-(d : ℝ) - α) * Real.exp (-(a₂ / 2) * M) := by
      rw [ht_eq]
      calc t * t ^ (-((d : ℝ) / α + 1)) * Real.exp (-a₂ * M)
          ≤ t * (A ^ ((d : ℝ) / α + 1) * r ^ (-(d : ℝ) - α) *
              Real.exp ((3 * a₂ * ((d : ℝ) / α + 1) / (K : ℝ)) * M)) *
              Real.exp (-a₂ * M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_neg ht.le)
              (Real.exp_nonneg _)
        _ = A ^ ((d : ℝ) / α + 1) * t * r ^ (-(d : ℝ) - α) *
              Real.exp ((3 * a₂ * ((d : ℝ) / α + 1) / (K : ℝ)) * M + (-a₂ * M)) := by
            rw [Real.exp_add]; ring
        _ ≤ A ^ ((d : ℝ) / α + 1) * t * r ^ (-(d : ℝ) - α) *
              Real.exp (-(a₂ / 2) * M) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have hcoeff : C₂ * t ^ (-(d : ℝ) / α) * Real.exp (-a₂ * M) ≤
        max C₁ (C₂ * A ^ ((d : ℝ) / α + 1)) * t * r ^ (-(d : ℝ) - α) *
          Real.exp (-(a₂ / 2) * M) := by
      calc C₂ * t ^ (-(d : ℝ) / α) * Real.exp (-a₂ * M)
          = C₂ * (t ^ (-(d : ℝ) / α) * Real.exp (-a₂ * M)) := by ring
        _ ≤ C₂ * (A ^ ((d : ℝ) / α + 1) * t * r ^ (-(d : ℝ) - α) *
              Real.exp (-(a₂ / 2) * M)) := mul_le_mul_of_nonneg_left hstep hC₂
        _ = (C₂ * A ^ ((d : ℝ) / α + 1)) *
              (t * r ^ (-(d : ℝ) - α) * Real.exp (-(a₂ / 2) * M)) := by ring
        _ ≤ max C₁ (C₂ * A ^ ((d : ℝ) / α + 1)) *
              (t * r ^ (-(d : ℝ) - α) * Real.exp (-(a₂ / 2) * M)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = max C₁ (C₂ * A ^ ((d : ℝ) / α + 1)) * t * r ^ (-(d : ℝ) - α) *
              Real.exp (-(a₂ / 2) * M) := by ring
    linarith [le_max_right Tail₁ Tail₂]

/-- Universal small-time polynomial upper bound valid for every $\beta \in [0, \infty]$ and
$T > 0$: $p(t, x, y) \le C_T \min(t^{-d/\alpha}, t \|x - y\|^{-d-\alpha})$ for $t \in (0, T]$
and $x \ne y$. -/
lemma heatKernel_le_smallTime_poly (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {T : ℝ} (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      p t x y ≤ C * t ^ (-(d : ℝ) / α) ∧
        (0 < ‖x - y‖ → p t x y ≤ C * (t * ‖x - y‖ ^ (-(d : ℝ) - α))) := by
  have hα := hsys.admissible.alpha_pos
  have hα₂ := hsys.admissible.alpha_lt_two
  have hd1 := hsys.admissible.one_le_dim
  obtain ⟨C_on, hC_on, hon⟩ := heatKernel_le_onDiag_twoRegime hsys
  obtain ⟨c₀, hc₀, L₃, hL₃, C₀, hC₀, C_M, hC_M, hsm⟩ := heatKernel_le_smallJump hsys
  let K : ℕ := Nat.ceil (12 * ((d : ℝ) / α + 1)) + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let C_onT : ℝ := C_on * max 1 (T ^ ((d : ℝ) / α - (d : ℝ) / 2))
  have hC_onT : 0 < C_onT := mul_pos hC_on (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let C_1 : ℝ := C₀ * Real.exp (C_M * T) + L₃ * (K : ℝ) ^ ((d : ℝ) + α)
  let C_2 : ℝ := C_onT * (c₀ * Real.exp 3 * (K : ℝ) ^ α) ^ ((d : ℝ) / α + 1)
  let C : ℝ := max C_onT (max C_1 C_2)
  refine ⟨C, lt_of_lt_of_le hC_onT (le_max_left _ _), fun t ht x y ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have hon_t : p t x y ≤ C_onT * t ^ (-(d : ℝ) / α) :=
    (hon ht0 x y).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (max_rpow_le_smallTime hd1 hα hα₂ ht0 ht.2) hC_on.le)
  refine ⟨hon_t.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _)),
    fun hr ↦ ?_⟩
  let r : ℝ := ‖x - y‖
  have hr0 : 0 < r := hr
  by_cases hcond : c₀ * Real.exp 3 * (K : ℝ) ^ α * t ≤ r ^ α
  · have h1 := hsm ht0 x y hr hcond
    have hexp_t : Real.exp (if β = 0 then 0 else C_M * t) ≤ Real.exp (C_M * T) := by
      split_ifs
      · exact Real.exp_le_exp.mpr (by positivity)
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC_M.le)
    have hu_le1 : c₀ * (K : ℝ) ^ α * t / r ^ α ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos hr0 α)]
      have he3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
      have hfac : 0 ≤ c₀ * (K : ℝ) ^ α * t := by positivity
      nlinarith
    have hu_pow : (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6) ≤ 1 :=
      Real.rpow_le_one (by positivity) hu_le1 (by positivity)
    have hj_le : stableLikeRadialProfile β d α ψ (r / (K : ℝ)) ≤
        (K : ℝ) ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α) := by
      have h0 := stableLikeRadialProfile_le_rpow d α hsys.admissible.hasTemperingProfile
        (div_pos hr0 hK_pos)
      refine h0.trans_eq ?_
      rw [Real.div_rpow hr0.le hK_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hK_pos.le, show -(-(d : ℝ) - α) = (d : ℝ) + α by ring, mul_comm]
    have hfirst : (C₀ * Real.exp (if β = 0 then 0 else C_M * t)) * t * r ^ (-(d : ℝ) - α) *
        (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6) ≤
        (C₀ * Real.exp (C_M * T)) * (t * r ^ (-(d : ℝ) - α)) := by
      calc (C₀ * Real.exp (if β = 0 then 0 else C_M * t)) * t * r ^ (-(d : ℝ) - α) *
            (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6)
          ≤ (C₀ * Real.exp (if β = 0 then 0 else C_M * t)) * t * r ^ (-(d : ℝ) - α) * 1 :=
            mul_le_mul_of_nonneg_left hu_pow (by positivity)
        _ = (C₀ * Real.exp (if β = 0 then 0 else C_M * t)) * (t * r ^ (-(d : ℝ) - α)) := by ring
        _ ≤ (C₀ * Real.exp (C_M * T)) * (t * r ^ (-(d : ℝ) - α)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_t hC₀.le) (by positivity)
    have hsec : t * (L₃ * stableLikeRadialProfile β d α ψ (r / (K : ℝ))) ≤
        (L₃ * (K : ℝ) ^ ((d : ℝ) + α)) * (t * r ^ (-(d : ℝ) - α)) := by
      calc t * (L₃ * stableLikeRadialProfile β d α ψ (r / (K : ℝ)))
          ≤ t * (L₃ * ((K : ℝ) ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj_le hL₃.le) ht0.le
        _ = (L₃ * (K : ℝ) ^ ((d : ℝ) + α)) * (t * r ^ (-(d : ℝ) - α)) := by ring
    have hsum : p t x y ≤ C_1 * (t * r ^ (-(d : ℝ) - α)) := by
      dsimp only [C_1]; linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C_1 C_2).trans (le_max_right C_onT _)) (by positivity))
  · push Not at hcond
    have hA_pos : 0 < c₀ * Real.exp 3 * (K : ℝ) ^ α := by positivity
    have htlb : r ^ α / (c₀ * Real.exp 3 * (K : ℝ) ^ α) ≤ t :=
      (div_le_iff₀ hA_pos).mpr (by linarith)
    have hinv := inv_anti₀ (div_pos (Real.rpow_pos_of_pos hr0 α) hA_pos) htlb
    have hrp := Real.rpow_le_rpow (by positivity) hinv
      (show (0 : ℝ) ≤ (d : ℝ) / α + 1 by positivity)
    rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, inv_div,
      Real.div_rpow hA_pos.le (Real.rpow_nonneg hr0.le _),
      ← Real.rpow_mul hr0.le,
      show α * ((d : ℝ) / α + 1) = (d : ℝ) + α by field_simp [hα.ne'],
      div_eq_mul_inv _ (r ^ ((d : ℝ) + α)), ← Real.rpow_neg hr0.le,
      show -((d : ℝ) + α) = -(d : ℝ) - α by ring] at hrp
    have ht_eq : t ^ (-(d : ℝ) / α) = t * t ^ (-((d : ℝ) / α + 1)) := by
      conv_rhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h2 : p t x y ≤ C_2 * (t * r ^ (-(d : ℝ) - α)) := by
      calc p t x y ≤ C_onT * t ^ (-(d : ℝ) / α) := hon_t
        _ = C_onT * (t * t ^ (-((d : ℝ) / α + 1))) := by rw [ht_eq]
        _ ≤ C_onT * (t * ((c₀ * Real.exp 3 * (K : ℝ) ^ α) ^ ((d : ℝ) / α + 1) *
              r ^ (-(d : ℝ) - α))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrp ht0.le) hC_onT.le
        _ = C_2 * (t * r ^ (-(d : ℝ) - α)) := by dsimp only [C_2]; ring
    exact h2.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C_1 C_2).trans (le_max_right C_onT _)) (by positivity))

end UpperHelpers

/-! ### 2. Whole-Space Aronson Upper Bounds in All Four Tempering Regimes -/

section FourRegimeUpper

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pure-stable ($\beta = 0$) global Aronson upper bound for all $t > 0$. -/
lemma aronson_upper_zero (hsys : IsJumpHuntHeatKernel 0 α ψ κ p pD) :
    ∃ γ_up ≥ 1, ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
      (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c * stableLikeSmallTimeProfile 0 d α C₁⁻¹ γ_up⁻¹ T t ‖x - y‖) ∧
      (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c * stableLikeLargeTimeProfile 0 d α C₁⁻¹ T t ‖x - y‖) := by
  have hα := hsys.admissible.alpha_pos
  obtain ⟨C_on, hC_on, hon⟩ := heatKernel_le_onDiag_zero hsys
  obtain ⟨c₀, hc₀, L₃, hL₃, C₀, hC₀, C_M, _, hsm⟩ := heatKernel_le_smallJump hsys
  let K : ℕ := Nat.ceil (12 * ((d : ℝ) / α + 1)) + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let C_1 : ℝ := C₀ + L₃ * (K : ℝ) ^ ((d : ℝ) + α)
  let C_2 : ℝ := C_on * (c₀ * Real.exp 3 * (K : ℝ) ^ α) ^ ((d : ℝ) / α + 1)
  let C_g : ℝ := max 1 (max C_on (max C_1 C_2))
  have hCg_ge1 : 1 ≤ C_g := le_max_left _ _
  have hglob : ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      p t x y ≤ C_g * t ^ (-(d : ℝ) / α) ∧
        (0 < ‖x - y‖ → p t x y ≤ C_g * (t * ‖x - y‖ ^ (-(d : ℝ) - α))) := by
    intro t ht x y
    refine ⟨(hon ht x y).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg ht.le _)), fun hr ↦ ?_⟩
    let r : ℝ := ‖x - y‖
    have hr0 : 0 < r := hr
    by_cases hcond : c₀ * Real.exp 3 * (K : ℝ) ^ α * t ≤ r ^ α
    · have h1 := hsm ht x y hr hcond
      simp only [↓reduceIte, Real.exp_zero, mul_one] at h1
      have hu_le1 : c₀ * (K : ℝ) ^ α * t / r ^ α ≤ 1 := by
        rw [div_le_one (Real.rpow_pos_of_pos hr0 α)]
        have he3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
        have hfac : 0 ≤ c₀ * (K : ℝ) ^ α * t := by positivity
        nlinarith
      have hu_pow : (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6) ≤ 1 :=
        Real.rpow_le_one (by positivity) hu_le1 (by positivity)
      have hj_le : stableLikeRadialProfile 0 d α ψ (r / (K : ℝ)) ≤
          (K : ℝ) ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α) := by
        have h0 := stableLikeRadialProfile_le_rpow d α hsys.admissible.hasTemperingProfile
          (div_pos hr0 hK_pos)
        refine h0.trans_eq ?_
        rw [Real.div_rpow hr0.le hK_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hK_pos.le, show -(-(d : ℝ) - α) = (d : ℝ) + α by ring, mul_comm]
      have hfirst : C₀ * t * r ^ (-(d : ℝ) - α) *
          (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6) ≤ C₀ * (t * r ^ (-(d : ℝ) - α)) := by
        calc C₀ * t * r ^ (-(d : ℝ) - α) * (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6)
            ≤ C₀ * t * r ^ (-(d : ℝ) - α) * 1 := mul_le_mul_of_nonneg_left hu_pow (by positivity)
          _ = C₀ * (t * r ^ (-(d : ℝ) - α)) := by ring
      have hsec : t * (L₃ * stableLikeRadialProfile 0 d α ψ (r / (K : ℝ))) ≤
          (L₃ * (K : ℝ) ^ ((d : ℝ) + α)) * (t * r ^ (-(d : ℝ) - α)) := by
        calc t * (L₃ * stableLikeRadialProfile 0 d α ψ (r / (K : ℝ)))
            ≤ t * (L₃ * ((K : ℝ) ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj_le hL₃.le) ht.le
          _ = (L₃ * (K : ℝ) ^ ((d : ℝ) + α)) * (t * r ^ (-(d : ℝ) - α)) := by ring
      have hsum : p t x y ≤ C_1 * (t * r ^ (-(d : ℝ) - α)) := by dsimp only [C_1]; linarith
      exact hsum.trans (mul_le_mul_of_nonneg_right
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (by positivity))
    · push Not at hcond
      have hA_pos : 0 < c₀ * Real.exp 3 * (K : ℝ) ^ α := by positivity
      have htlb : r ^ α / (c₀ * Real.exp 3 * (K : ℝ) ^ α) ≤ t :=
        (div_le_iff₀ hA_pos).mpr (by linarith)
      have hinv := inv_anti₀ (div_pos (Real.rpow_pos_of_pos hr0 α) hA_pos) htlb
      have hrp := Real.rpow_le_rpow (by positivity) hinv
        (show (0 : ℝ) ≤ (d : ℝ) / α + 1 by positivity)
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, inv_div,
        Real.div_rpow hA_pos.le (Real.rpow_nonneg hr0.le _),
        ← Real.rpow_mul hr0.le,
        show α * ((d : ℝ) / α + 1) = (d : ℝ) + α by field_simp [hα.ne'],
        div_eq_mul_inv _ (r ^ ((d : ℝ) + α)), ← Real.rpow_neg hr0.le,
        show -((d : ℝ) + α) = -(d : ℝ) - α by ring] at hrp
      have ht_eq : t ^ (-(d : ℝ) / α) = t * t ^ (-((d : ℝ) / α + 1)) := by
        conv_rhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht]; congr 1; ring
      have h2 : p t x y ≤ C_2 * (t * r ^ (-(d : ℝ) - α)) := by
        calc p t x y ≤ C_on * t ^ (-(d : ℝ) / α) := hon ht x y
          _ = C_on * (t * t ^ (-((d : ℝ) / α + 1))) := by rw [ht_eq]
          _ ≤ C_on * (t * ((c₀ * Real.exp 3 * (K : ℝ) ^ α) ^ ((d : ℝ) / α + 1) *
                r ^ (-(d : ℝ) - α))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrp ht.le) hC_on.le
          _ = C_2 * (t * r ^ (-(d : ℝ) - α)) := by dsimp only [C_2]; ring
      exact h2.trans (mul_le_mul_of_nonneg_right
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (by positivity))
  refine ⟨1, le_rfl, fun T hT ↦ ⟨1, le_rfl, C_g * Real.exp 1,
    one_le_mul_of_one_le_of_one_le hCg_ge1 (Real.one_le_exp zero_le_one), ?_, ?_⟩⟩
  · intro t ht x y
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hr0 | hr
    · rw [← hr0, stableLikeSmallTimeProfile_zero_right ht.1 hT]
      exact (hglob ht.1 x y).1.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp zero_le_one))
        (Real.rpow_nonneg ht.1.le _))
    · rw [stableLikeSmallTimeProfile_of_le_one (by norm_num) ht.1 hT hr]
      simp only [inv_one, ENNReal.toReal_zero, Real.rpow_zero, mul_one]
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine le_min ?_ ?_
      · exact (hglob ht.1 x y).1.trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) (Real.one_le_exp zero_le_one))
          (Real.rpow_nonneg ht.1.le _))
      · have he : Real.exp 1 * Real.exp (-1) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hrew : C_g * Real.exp 1 * (t * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-1)) =
            C_g * (t * ‖x - y‖ ^ (-(d : ℝ) - α)) := by
          calc C_g * Real.exp 1 * (t * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-1))
              = C_g * (t * ‖x - y‖ ^ (-(d : ℝ) - α)) * (Real.exp 1 * Real.exp (-1)) := by ring
            _ = C_g * (t * ‖x - y‖ ^ (-(d : ℝ) - α)) := by rw [he, mul_one]
        rw [hrew]; exact (hglob ht.1 x y).2 hr
  · intro t ht x y
    have ht0 : 0 < t := hT.trans_le ht
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hr0 | hr
    · rw [← hr0, stableLikeLargeTimeProfile_zero_of_nonpos ht0 hT le_rfl]
      exact (hglob ht0 x y).1.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp zero_le_one))
        (Real.rpow_nonneg ht0.le _))
    · rw [stableLikeLargeTimeProfile_zero_of_pos ht0 hT hr,
        mul_min_of_nonneg _ _ (by positivity)]
      have hce : C_g ≤ C_g * Real.exp 1 :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_exp zero_le_one)
      exact le_min
        ((hglob ht0 x y).1.trans (mul_le_mul_of_nonneg_right hce (Real.rpow_nonneg ht0.le _)))
        (((hglob ht0 x y).2 hr).trans (mul_le_mul_of_nonneg_right hce (by positivity)))

/-- Sub-exponential ($0 < \beta \le 1$) small-time Aronson upper bound with $\gamma_{\mathrm{up}}$
independent of the time threshold $T > 0$. -/
private lemma aronson_upper_subexp_smallTime (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ0 : β ≠ 0) (hβ1 : β ≤ 1) :
    ∃ γ_up ≥ 1, ∀ T > 0, ∃ c_sm ≥ 1, ∀ C₁_inv : ℝ,
      ∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c_sm * stableLikeSmallTimeProfile β d α C₁_inv γ_up⁻¹ T t ‖x - y‖ := by
  have hα := hsys.admissible.alpha_pos
  have hα₂ := hsys.admissible.alpha_lt_two
  have hd1 := hsys.admissible.one_le_dim
  have htop : β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hβ1
  have hβ_pos : 0 < β.toReal := ENNReal.toReal_pos hβ0 htop
  have hβ_le1 : β.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hβ1
  obtain ⟨L₁, L₂, γ₁, γ₂, htemp⟩ := hsys.admissible.hasTemperingProfile
  have hL₁ := htemp.L₁_pos
  have hγ₁ := htemp.γ₁_pos
  obtain ⟨γ₀, hγ₀, C_q, hCq, hgauge⟩ := radialDaviesGauge_le_subexp hsys.admissible hβ0 hβ1
  obtain ⟨C_dm, hCdm, L₃, hL₃, hdm⟩ := heatKernel_le_davies_meyer_twoRegime hsys
  obtain ⟨c₀, hc₀, L₃', hL₃', C₀, hC₀, C_M, hC_M, hsm⟩ := heatKernel_le_smallJump hsys
  let K : ℕ := Nat.ceil (12 * ((d : ℝ) / α + 1)) + 1
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by
    have : (1 : ℝ) ≤ 12 * ((d : ℝ) / α + 1) := by
      have : (0 : ℝ) ≤ (d : ℝ) / α := by positivity
      linarith
    have h1 : (1 : ℝ) ≤ (Nat.ceil (12 * ((d : ℝ) / α + 1)) : ℝ) :=
      this.trans (Nat.le_ceil _)
    have h2 : (K : ℝ) = (Nat.ceil (12 * ((d : ℝ) / α + 1)) : ℝ) + 1 := by
      dsimp only [K]; push_cast; rfl
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  let γ_up : ℝ := max 1 (max (4 / γ₀) (2 * (K : ℝ) ^ β.toReal / γ₁))
  have hγ_ge1 : 1 ≤ γ_up := le_max_left _ _
  have hγ_pos : 0 < γ_up := zero_lt_one.trans_le hγ_ge1
  have hγ_inv_le_γ₀ : γ_up⁻¹ ≤ γ₀ / 4 := by
    have h1 : 4 / γ₀ ≤ γ_up := (le_max_left _ _).trans (le_max_right _ _)
    have h2 := inv_anti₀ (by positivity) h1
    rwa [inv_div] at h2
  have hγ_inv_le_K : γ_up⁻¹ ≤ γ₁ / (2 * (K : ℝ) ^ β.toReal) := by
    have h1 : 2 * (K : ℝ) ^ β.toReal / γ₁ ≤ γ_up := (le_max_right _ _).trans (le_max_right _ _)
    have h2 := inv_anti₀ (by positivity) h1
    rwa [inv_div] at h2
  have hγ_inv_le_2 : γ_up⁻¹ ≤ γ₁ / (2 * (2 : ℝ) ^ β.toReal) := by
    refine hγ_inv_le_K.trans ?_
    exact div_le_div_of_nonneg_left hγ₁.le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hK_ge2 hβ_pos.le) (by norm_num))
  have hprof_exp : ∀ {s : ℝ}, 1 < s →
      stableLikeRadialProfile β d α ψ s ≤
        L₁⁻¹ * s ^ (-(d : ℝ) - α) * Real.exp (-(γ₁ * s ^ β.toReal)) := by
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hψ := (htemp.bounds_of_ne_top htop hs).1
    rw [stableLikeRadialProfile_of_ne_top_of_pos htop d α ψ hs0]
    have hinv : (ψ s)⁻¹ ≤ L₁⁻¹ * Real.exp (-(γ₁ * s ^ β.toReal)) := by
      calc (ψ s)⁻¹ ≤ (L₁ * Real.exp (γ₁ * s ^ β.toReal))⁻¹ :=
            inv_anti₀ (mul_pos hL₁ (Real.exp_pos _)) hψ
        _ = L₁⁻¹ * Real.exp (-(γ₁ * s ^ β.toReal)) := by rw [mul_inv, Real.exp_neg]
    calc s ^ (-(d : ℝ) - α) * (ψ s)⁻¹
        ≤ s ^ (-(d : ℝ) - α) * (L₁⁻¹ * Real.exp (-(γ₁ * s ^ β.toReal))) :=
          mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hs0.le _)
      _ = L₁⁻¹ * s ^ (-(d : ℝ) - α) * Real.exp (-(γ₁ * s ^ β.toReal)) := by ring
  refine ⟨γ_up, hγ_ge1, fun T hT ↦ ?_⟩
  obtain ⟨C_poly, hCpoly, hpoly⟩ := heatKernel_le_smallTime_poly hsys hT
  let R_T : ℝ := max (2 * (K : ℝ)) ((56 * L₃ * C_q * T * γ₀) ^ (1 / (2 - β.toReal)) + 2)
  have hRT_pos : 0 < R_T := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_dm_sm : ℝ := C_dm * max 1 (T ^ ((d : ℝ) / α - (d : ℝ) / 2))
  have hCdm_sm : 0 < C_dm_sm :=
    mul_pos hCdm (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let C_t2 : ℝ := L₃ * L₁⁻¹ * (2 : ℝ) ^ ((d : ℝ) + α)
  let C_t1 : ℝ := L₃' * L₁⁻¹ * (K : ℝ) ^ ((d : ℝ) + α)
  let C_cs : ℝ := max (C₀ * Real.exp (C_M * T))
    (C_dm_sm * (c₀ * Real.exp 3 * (K : ℝ) ^ α) ^ ((d : ℝ) / α + 1)) + max C_t1 C_t2
  let c_sm : ℝ := max 1 (max (C_poly * Real.exp (γ_up⁻¹ * R_T ^ β.toReal)) C_cs)
  have hc_ge1 : 1 ≤ c_sm := le_max_left _ _
  refine ⟨c_sm, hc_ge1, fun C₁_inv t ht x y ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hr0 | hr
  · rw [← hr0, stableLikeSmallTimeProfile_zero_right ht0 hT]
    have h1 := (hpoly t ht x y).1
    have h2 : C_poly ≤ c_sm :=
      (le_mul_of_one_le_right hCpoly.le (Real.one_le_exp (by positivity))).trans
        ((le_max_left _ _).trans (le_max_right 1 _))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le _))
  · rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht0 hT hr,
      mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · have h1 := (hpoly t ht x y).1
      have h2 : C_poly ≤ c_sm :=
        (le_mul_of_one_le_right hCpoly.le (Real.one_le_exp (by positivity))).trans
          ((le_max_left _ _).trans (le_max_right 1 _))
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le _))
    · let r : ℝ := ‖x - y‖
      have hr0 : 0 < r := hr
      by_cases hrRT : r ≤ R_T
      · have hexp_lb : Real.exp (-γ_up⁻¹ * R_T ^ β.toReal) ≤
            Real.exp (-γ_up⁻¹ * r ^ β.toReal) := by
          refine Real.exp_le_exp.mpr ?_
          have hrpow := Real.rpow_le_rpow hr0.le hrRT hβ_pos.le
          nlinarith [inv_nonneg.mpr hγ_pos.le]
        have h1 := (hpoly t ht x y).2 hr
        have hcancel : Real.exp (γ_up⁻¹ * R_T ^ β.toReal) *
            Real.exp (-γ_up⁻¹ * R_T ^ β.toReal) = 1 := by
          rw [← Real.exp_add, show γ_up⁻¹ * R_T ^ β.toReal + -γ_up⁻¹ * R_T ^ β.toReal = 0 by
            ring, Real.exp_zero]
        have h2 : C_poly * (t * r ^ (-(d : ℝ) - α)) ≤
            (C_poly * Real.exp (γ_up⁻¹ * R_T ^ β.toReal)) *
              (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal)) := by
          calc C_poly * (t * r ^ (-(d : ℝ) - α))
              = (C_poly * Real.exp (γ_up⁻¹ * R_T ^ β.toReal)) *
                  (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * R_T ^ β.toReal)) := by
                calc C_poly * (t * r ^ (-(d : ℝ) - α))
                    = C_poly * (t * r ^ (-(d : ℝ) - α)) *
                        (Real.exp (γ_up⁻¹ * R_T ^ β.toReal) *
                          Real.exp (-γ_up⁻¹ * R_T ^ β.toReal)) := by rw [hcancel, mul_one]
                  _ = _ := by ring
            _ ≤ (C_poly * Real.exp (γ_up⁻¹ * R_T ^ β.toReal)) *
                  (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_lb (by positivity)) (by positivity)
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right 1 _)) (by positivity))
      · push Not at hrRT
        have hr_ge_2K : 2 * (K : ℝ) ≤ r := (le_max_left _ _).trans hrRT.le
        have hr2_gt1 : 1 < r / 2 := by linarith
        have hrK_gt1 : 1 < r / (K : ℝ) := by
          rw [lt_div_iff₀ hK_pos]; linarith
        let ρ : ℝ := r / 2
        have hρ1 : 1 ≤ ρ := hr2_gt1.le
        have hρ_pos : 0 < ρ := zero_lt_one.trans hr2_gt1
        let lam : ℝ := γ₀ * ρ ^ (β.toReal - 1)
        have hlam_nn : 0 ≤ lam := by positivity
        have hlam_gauge : radialDaviesGauge β d α ψ ρ lam ≤ C_q * lam ^ 2 :=
          hgauge hρ_pos hlam_nn (by rw [max_eq_left hρ1])
        have hlam_le_lin : lam ≤ r / (28 * L₃ * C_q * t) := by
          have h2pow : (2 : ℝ) ^ (1 - β.toReal) ≤ 2 := by
            have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (show 1 - β.toReal ≤ 1 by linarith)
            rwa [Real.rpow_one] at this
          have hlam_le : lam ≤ 2 * γ₀ * r ^ (β.toReal - 1) := by
            dsimp only [lam, ρ]
            rw [Real.div_rpow hr0.le (by norm_num),
              div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
              show -(β.toReal - 1) = 1 - β.toReal by ring]
            calc γ₀ * (r ^ (β.toReal - 1) * (2 : ℝ) ^ (1 - β.toReal))
                ≤ γ₀ * (r ^ (β.toReal - 1) * 2) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left h2pow (Real.rpow_nonneg hr0.le _)) hγ₀.le
              _ = 2 * γ₀ * r ^ (β.toReal - 1) := by ring
          have hr_pow : 56 * L₃ * C_q * T * γ₀ ≤ r ^ (2 - β.toReal) := by
            have hle_r : (56 * L₃ * C_q * T * γ₀) ^ (1 / (2 - β.toReal)) ≤ r := by
              have := (le_max_right (2 * (K : ℝ)) _).trans hrRT.le
              linarith
            have h2mβ : 0 < 2 - β.toReal := by linarith
            have hp := Real.rpow_le_rpow (by positivity) hle_r h2mβ.le
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h2mβ.ne',
              Real.rpow_one] at hp
          have hr_split : r ^ (β.toReal - 1) * r ^ (2 - β.toReal) = r := by
            rw [← Real.rpow_add hr0, show β.toReal - 1 + (2 - β.toReal) = 1 by ring,
              Real.rpow_one]
          rw [le_div_iff₀ (by positivity)]
          calc lam * (28 * L₃ * C_q * t)
              ≤ (2 * γ₀ * r ^ (β.toReal - 1)) * (28 * L₃ * C_q * T) :=
                mul_le_mul hlam_le (mul_le_mul_of_nonneg_left ht.2 (by positivity))
                  (by positivity) (by positivity)
            _ = r ^ (β.toReal - 1) * (56 * L₃ * C_q * T * γ₀) := by ring
            _ ≤ r ^ (β.toReal - 1) * r ^ (2 - β.toReal) :=
                mul_le_mul_of_nonneg_left hr_pow (Real.rpow_nonneg hr0.le _)
            _ = r := hr_split
        have hexp_dm : -lam * r + 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t ≤
            -(γ₀ / 2) * r ^ β.toReal := by
          have hq_half : 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t ≤ (1 / 2) * lam * r := by
            have h1 : 14 * L₃ * (C_q * lam ^ 2) * t =
                (1 / 2) * lam * (lam * (28 * L₃ * C_q * t)) := by ring
            have h2 : lam * (28 * L₃ * C_q * t) ≤ r :=
              (le_div_iff₀ (by positivity)).mp hlam_le_lin
            calc 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t
                ≤ 14 * L₃ * (C_q * lam ^ 2) * t :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hlam_gauge (by positivity)) ht0.le
              _ = (1 / 2) * lam * (lam * (28 * L₃ * C_q * t)) := h1
              _ ≤ (1 / 2) * lam * r := mul_le_mul_of_nonneg_left h2 (by positivity)
          have hlam_r_lb : γ₀ * r ^ β.toReal ≤ lam * r := by
            dsimp only [lam, ρ]
            have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 - β.toReal) :=
              Real.one_le_rpow (by norm_num) (by linarith)
            have hpow : (r / 2) ^ (β.toReal - 1) * r =
                (2 : ℝ) ^ (1 - β.toReal) * r ^ β.toReal := by
              rw [Real.div_rpow hr0.le (by norm_num), div_eq_mul_inv,
                ← Real.rpow_neg (by norm_num), show -(β.toReal - 1) = 1 - β.toReal by ring]
              have hmul : r ^ (β.toReal - 1) * r = r ^ β.toReal := by
                conv_lhs => arg 2; rw [← Real.rpow_one r]
                rw [← Real.rpow_add hr0]; congr 1; ring
              calc r ^ (β.toReal - 1) * (2 : ℝ) ^ (1 - β.toReal) * r
                  = (2 : ℝ) ^ (1 - β.toReal) * (r ^ (β.toReal - 1) * r) := by ring
                _ = (2 : ℝ) ^ (1 - β.toReal) * r ^ β.toReal := by rw [hmul]
            calc γ₀ * r ^ β.toReal
                ≤ γ₀ * ((2 : ℝ) ^ (1 - β.toReal) * r ^ β.toReal) :=
                  mul_le_mul_of_nonneg_left
                    (le_mul_of_one_le_left (Real.rpow_nonneg hr0.le _) h2ge1) hγ₀.le
              _ = γ₀ * ((r / 2) ^ (β.toReal - 1) * r) := by rw [← hpow]
              _ = γ₀ * (r / 2) ^ (β.toReal - 1) * r := by ring
          linarith
        have htail2 : t * (L₃ * stableLikeRadialProfile β d α ψ ρ) ≤
            C_t2 * (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal)) := by
          have hj := hprof_exp hr2_gt1
          have hpow_ρ : ρ ^ (-(d : ℝ) - α) = (2 : ℝ) ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α) := by
            dsimp only [ρ]; rw [Real.div_rpow hr0.le (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num), show -(-(d : ℝ) - α) = (d : ℝ) + α by ring,
              mul_comm]
          have hexp_ρ : Real.exp (-(γ₁ * ρ ^ β.toReal)) ≤
              Real.exp (-γ_up⁻¹ * r ^ β.toReal) := by
            refine Real.exp_le_exp.mpr ?_
            have hρb : ρ ^ β.toReal = r ^ β.toReal / (2 : ℝ) ^ β.toReal :=
              Real.div_rpow hr0.le (by norm_num) _
            rw [hρb]
            have hrate : γ_up⁻¹ ≤ γ₁ / (2 : ℝ) ^ β.toReal :=
              hγ_inv_le_2.trans (div_le_div_of_nonneg_left hγ₁.le (by positivity)
                (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β.toReal]))
            have hmul := mul_le_mul_of_nonneg_right hrate (Real.rpow_nonneg hr0.le β.toReal)
            have hrew : (γ₁ / (2 : ℝ) ^ β.toReal) * r ^ β.toReal =
                γ₁ * (r ^ β.toReal / (2 : ℝ) ^ β.toReal) := by ring
            linarith only [hmul, hrew]
          calc t * (L₃ * stableLikeRadialProfile β d α ψ ρ)
              ≤ t * (L₃ * (L₁⁻¹ * ρ ^ (-(d : ℝ) - α) * Real.exp (-(γ₁ * ρ ^ β.toReal)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hL₃.le) ht0.le
            _ ≤ t * (L₃ * (L₁⁻¹ * ((2 : ℝ) ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α)) *
                  Real.exp (-γ_up⁻¹ * r ^ β.toReal))) := by
                rw [hpow_ρ]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_ρ (by positivity)) hL₃.le) ht0.le
            _ = C_t2 * (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal)) := by
                dsimp only [C_t2]; ring
        have hbd2 : p t x y ≤ C_dm_sm * t ^ (-(d : ℝ) / α) *
            Real.exp (-(γ₀ / 2) * r ^ β.toReal) +
            C_t2 * (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal)) := by
          have h0 := hdm hρ1 hlam_nn ht0 x y
          have hmax := max_rpow_le_smallTime hd1 hα hα₂ ht0 ht.2
          have hfirst : C_dm * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
              Real.exp (-lam * r + 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t) ≤
              C_dm_sm * t ^ (-(d : ℝ) / α) * Real.exp (-(γ₀ / 2) * r ^ β.toReal) := by
            calc C_dm * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
                  Real.exp (-lam * r + 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t)
                ≤ (C_dm * (max 1 (T ^ ((d : ℝ) / α - (d : ℝ) / 2)) * t ^ (-(d : ℝ) / α))) *
                    Real.exp (-(γ₀ / 2) * r ^ β.toReal) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hmax hCdm.le)
                    (Real.exp_le_exp.mpr hexp_dm) (Real.exp_nonneg _) (by positivity)
              _ = C_dm_sm * t ^ (-(d : ℝ) / α) * Real.exp (-(γ₀ / 2) * r ^ β.toReal) := by
                  dsimp only [C_dm_sm]; ring
          linarith only [h0, hfirst, htail2]
        have htail1 : t * (L₃' * stableLikeRadialProfile β d α ψ (r / (K : ℝ))) ≤
            C_t1 * (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal)) := by
          have hj := hprof_exp hrK_gt1
          have hpow_K : (r / (K : ℝ)) ^ (-(d : ℝ) - α) =
              (K : ℝ) ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α) := by
            rw [Real.div_rpow hr0.le hK_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg hK_pos.le, show -(-(d : ℝ) - α) = (d : ℝ) + α by ring, mul_comm]
          have hexp_K : Real.exp (-(γ₁ * (r / (K : ℝ)) ^ β.toReal)) ≤
              Real.exp (-γ_up⁻¹ * r ^ β.toReal) := by
            refine Real.exp_le_exp.mpr ?_
            rw [Real.div_rpow hr0.le hK_pos.le]
            have hrate : γ_up⁻¹ ≤ γ₁ / (K : ℝ) ^ β.toReal :=
              hγ_inv_le_K.trans (div_le_div_of_nonneg_left hγ₁.le (by positivity)
                (by linarith [Real.rpow_pos_of_pos hK_pos β.toReal]))
            have hmul := mul_le_mul_of_nonneg_right hrate (Real.rpow_nonneg hr0.le β.toReal)
            have hrew : (γ₁ / (K : ℝ) ^ β.toReal) * r ^ β.toReal =
                γ₁ * (r ^ β.toReal / (K : ℝ) ^ β.toReal) := by ring
            linarith only [hmul, hrew]
          calc t * (L₃' * stableLikeRadialProfile β d α ψ (r / (K : ℝ)))
              ≤ t * (L₃' * (L₁⁻¹ * (r / (K : ℝ)) ^ (-(d : ℝ) - α) *
                  Real.exp (-(γ₁ * (r / (K : ℝ)) ^ β.toReal)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hL₃'.le) ht0.le
            _ ≤ t * (L₃' * (L₁⁻¹ * ((K : ℝ) ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α)) *
                  Real.exp (-γ_up⁻¹ * r ^ β.toReal))) := by
                rw [hpow_K]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_K (by positivity)) hL₃'.le) ht0.le
            _ = C_t1 * (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal)) := by
                dsimp only [C_t1]; ring
        have hbd1 : c₀ * Real.exp 3 * (K : ℝ) ^ α * t ≤ r ^ α →
            p t x y ≤ (C₀ * Real.exp (C_M * T)) * t * r ^ (-(d : ℝ) - α) *
              (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6) +
              C_t1 * (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal)) := by
          intro hcond
          have h1 := hsm ht0 x y hr hcond
          have hexp_t : Real.exp (if β = 0 then 0 else C_M * t) ≤ Real.exp (C_M * T) := by
            simp only [hβ0, ↓reduceIte]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC_M.le)
          have hfirst : (C₀ * Real.exp (if β = 0 then 0 else C_M * t)) * t * r ^ (-(d : ℝ) - α) *
              (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6) ≤
              (C₀ * Real.exp (C_M * T)) * t * r ^ (-(d : ℝ) - α) *
              (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_t hC₀.le) ht0.le)
              (Real.rpow_nonneg hr0.le _)) (by positivity)
          linarith only [h1, hfirst, htail1]
        have hcs := twoBound_caseSplit_smallTime (d := d) hα hc₀ ht0 hr0
          (Real.rpow_nonneg hr0.le β.toReal) (half_pos hγ₀) (by positivity) (by positivity)
          hbd1 hbd2
        have hexp_γ : Real.exp (-(γ₀ / 2 / 2) * r ^ β.toReal) ≤
            Real.exp (-γ_up⁻¹ * r ^ β.toReal) := by
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_right hγ_inv_le_γ₀ (Real.rpow_nonneg hr0.le β.toReal)
          linarith only [this]
        have htail_max : max
            (C_t1 * (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal)))
            (C_t2 * (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal))) =
            max C_t1 C_t2 * (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal)) :=
          (max_mul_of_nonneg _ _ (by positivity)).symm
        have hfinal : p t x y ≤
            C_cs * (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal)) := by
          rw [htail_max] at hcs
          have h1 : max (C₀ * Real.exp (C_M * T))
              (C_dm_sm * (c₀ * Real.exp 3 * (K : ℝ) ^ α) ^ ((d : ℝ) / α + 1)) * t *
              r ^ (-(d : ℝ) - α) * Real.exp (-(γ₀ / 2 / 2) * r ^ β.toReal) ≤
              max (C₀ * Real.exp (C_M * T))
              (C_dm_sm * (c₀ * Real.exp 3 * (K : ℝ) ^ α) ^ ((d : ℝ) / α + 1)) *
              (t * r ^ (-(d : ℝ) - α) * Real.exp (-γ_up⁻¹ * r ^ β.toReal)) := by
            rw [show ∀ A B C D : ℝ, A * B * C * D = A * (B * C * D) by intros; ring]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_γ (by positivity))
              (le_trans (by positivity) (le_max_left _ _))
          dsimp only [C_cs]; linarith only [hcs, h1]
        exact hfinal.trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right 1 _)) (by positivity))

/-- Sub-exponential ($0 < \beta \le 1$) large-time Aronson upper bound for $t \ge T$. -/
private lemma aronson_upper_subexp_largeTime (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ0 : β ≠ 0) (hβ1 : β ≤ 1) {T : ℝ} (hT : 0 < T) :
    ∃ C₁ ≥ 1, ∃ c_lg ≥ 1,
      ∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c_lg * stableLikeLargeTimeProfile β d α C₁⁻¹ T t ‖x - y‖ := by
  have hα := hsys.admissible.alpha_pos
  have hα₂ := hsys.admissible.alpha_lt_two
  have hd1 := hsys.admissible.one_le_dim
  have htop : β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hβ1
  have hβ_pos : 0 < β.toReal := ENNReal.toReal_pos hβ0 htop
  have hβ_le1 : β.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hβ1
  obtain ⟨L₁, L₂, γ₁, γ₂, htemp⟩ := hsys.admissible.hasTemperingProfile
  have hL₁ := htemp.L₁_pos
  have hγ₁ := htemp.γ₁_pos
  obtain ⟨γ₀, hγ₀, C_q, hCq, hgauge⟩ := radialDaviesGauge_le_subexp hsys.admissible hβ0 hβ1
  obtain ⟨C_dm, hCdm, L₃, hL₃, hdm⟩ := heatKernel_le_davies_meyer_twoRegime hsys
  obtain ⟨C_on, hC_on, hon⟩ := heatKernel_le_onDiag_twoRegime hsys
  have hprof_exp : ∀ {s : ℝ}, 1 < s →
      stableLikeRadialProfile β d α ψ s ≤
        L₁⁻¹ * s ^ (-(d : ℝ) - α) * Real.exp (-(γ₁ * s ^ β.toReal)) := by
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hψ := (htemp.bounds_of_ne_top htop hs).1
    rw [stableLikeRadialProfile_of_ne_top_of_pos htop d α ψ hs0]
    have hinv : (ψ s)⁻¹ ≤ L₁⁻¹ * Real.exp (-(γ₁ * s ^ β.toReal)) := by
      calc (ψ s)⁻¹ ≤ (L₁ * Real.exp (γ₁ * s ^ β.toReal))⁻¹ :=
            inv_anti₀ (mul_pos hL₁ (Real.exp_pos _)) hψ
        _ = L₁⁻¹ * Real.exp (-(γ₁ * s ^ β.toReal)) := by rw [mul_inv, Real.exp_neg]
    calc s ^ (-(d : ℝ) - α) * (ψ s)⁻¹
        ≤ s ^ (-(d : ℝ) - α) * (L₁⁻¹ * Real.exp (-(γ₁ * s ^ β.toReal))) :=
          mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hs0.le _)
      _ = L₁⁻¹ * s ^ (-(d : ℝ) - α) * Real.exp (-(γ₁ * s ^ β.toReal)) := by ring
  let C₁ : ℝ := max 1 (max (2 / γ₀) (max (56 * L₃ * C_q) (2 * (2 : ℝ) ^ β.toReal / γ₁)))
  have hC₁_ge1 : 1 ≤ C₁ := le_max_left _ _
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
  have hC₁_inv_γ₀ : C₁⁻¹ ≤ γ₀ / 2 := by
    have h1 : 2 / γ₀ ≤ C₁ := (le_max_left _ _).trans (le_max_right (1 : ℝ) _)
    have h := inv_anti₀ (by positivity) h1
    rwa [inv_div] at h
  have hC₁_inv_q : C₁⁻¹ ≤ (56 * L₃ * C_q)⁻¹ := by
    have h1 : 56 * L₃ * C_q ≤ C₁ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right (1 : ℝ) _)
    exact inv_anti₀ (by positivity) h1
  have hC₁_inv_2 : C₁⁻¹ ≤ γ₁ / (2 * (2 : ℝ) ^ β.toReal) := by
    have h1 : 2 * (2 : ℝ) ^ β.toReal / γ₁ ≤ C₁ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right (1 : ℝ) _)
    have h := inv_anti₀ (by positivity) h1
    rwa [inv_div] at h
  let C_on_lg : ℝ := C_on * max 1 (T ^ ((d : ℝ) / 2 - (d : ℝ) / α))
  let C_dm_lg : ℝ := C_dm * max 1 (T ^ ((d : ℝ) / 2 - (d : ℝ) / α))
  let p_exp : ℝ := 2 / β.toReal
  let M_T : ℝ := max (4 / T)
    (4 * (((d : ℝ) + 2) / γ₁) ^ p_exp * p_exp ^ p_exp * (3 / T))
  let C_tail_lg : ℝ := L₃ * L₁⁻¹ * T ^ ((d : ℝ) / 2 + 1)
  let c_lg : ℝ := max 1 (max (C_on_lg * Real.exp (C₁⁻¹ * M_T)) (C_dm_lg + C_tail_lg))
  refine ⟨C₁, hC₁_ge1, c_lg, le_max_left _ _, fun t ht x y ↦ ?_⟩
  have ht0 : 0 < t := hT.trans_le ht
  have hon_t : p t x y ≤ C_on_lg * t ^ (-(d : ℝ) / 2) :=
    (hon ht0 x y).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (max_rpow_le_largeTime hd1 hα hα₂ hT ht) hC_on.le)
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hr0 | hr
  · rw [← hr0, stableLikeLargeTimeProfile_ne_zero_of_nonpos hβ0 ht0 hT le_rfl]
    have h1 : C_on_lg ≤ c_lg :=
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))).trans
        ((le_max_left _ _).trans (le_max_right (1 : ℝ) _))
    exact hon_t.trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _))
  · rw [stableLikeLargeTimeProfile_of_Ioc_zero_one hβ0 hβ1 ht0 hT hr]
    let r : ℝ := ‖x - y‖
    let R_log : ℝ :=
      max 2 (2 * (((d : ℝ) + 2) / γ₁ * Real.log (2 + t / T)) ^ (1 / β.toReal))
    by_cases hrl : r ≤ R_log
    · have hr2_div_le : r ^ (2 : ℕ) / t ≤ M_T := by
        rcases le_max_iff.mp hrl with h2 | hlog
        · have hsq : r ^ (2 : ℕ) ≤ 4 := by nlinarith
          have h1 : r ^ (2 : ℕ) / t ≤ 4 / T :=
            (div_le_div_of_nonneg_right hsq ht0.le).trans
              (div_le_div_of_nonneg_left (by norm_num) hT ht)
          exact h1.trans (le_max_left _ _)
        · have h2tT : 1 ≤ 2 + t / T := by
            have : 0 ≤ t / T := by positivity
            linarith
          have hlog_nn : 0 ≤ Real.log (2 + t / T) := Real.log_nonneg h2tT
          have hsq : r ^ (2 : ℕ) ≤
              4 * (((d : ℝ) + 2) / γ₁) ^ p_exp * (Real.log (2 + t / T)) ^ p_exp := by
            have h1 := pow_le_pow_left₀ hr.le hlog 2
            refine h1.trans_eq ?_
            rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / β.toReal)) 2,
              ← Real.rpow_mul (by positivity),
              show (1 / β.toReal) * (2 : ℕ) = p_exp by dsimp only [p_exp]; push_cast; ring,
              Real.mul_rpow (by positivity) hlog_nn]
            norm_num; ring
          have hlog_bd := log_rpow_le_mul h2tT (show 0 < p_exp by positivity)
          have h2t_le : 2 + t / T ≤ (3 / T) * t := by
            have h1 : (2 : ℝ) ≤ 2 * (t / T) := by
              have := (one_le_div hT).mpr ht; linarith
            calc 2 + t / T ≤ 2 * (t / T) + t / T := by linarith
              _ = (3 / T) * t := by ring
          have hnum : r ^ (2 : ℕ) ≤
              (4 * (((d : ℝ) + 2) / γ₁) ^ p_exp * p_exp ^ p_exp * (3 / T)) * t := by
            calc r ^ (2 : ℕ)
                ≤ 4 * (((d : ℝ) + 2) / γ₁) ^ p_exp * (p_exp ^ p_exp * (2 + t / T)) := by
                  have := mul_le_mul_of_nonneg_left hlog_bd
                    (show 0 ≤ 4 * (((d : ℝ) + 2) / γ₁) ^ p_exp by positivity)
                  linarith
              _ ≤ 4 * (((d : ℝ) + 2) / γ₁) ^ p_exp * (p_exp ^ p_exp * ((3 / T) * t)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left h2t_le (by positivity)) (by positivity)
              _ = (4 * (((d : ℝ) + 2) / γ₁) ^ p_exp * p_exp ^ p_exp * (3 / T)) * t := by ring
          exact ((div_le_iff₀ ht0).mpr hnum).trans (le_max_right _ _)
      have hexp_lb : Real.exp (-C₁⁻¹ * M_T) ≤
          Real.exp (-C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmin : min (r ^ β.toReal) (r ^ (2 : ℕ) / t) ≤ M_T :=
          (min_le_right _ _).trans hr2_div_le
        nlinarith [inv_nonneg.mpr hC₁_pos.le]
      have hcancel : Real.exp (C₁⁻¹ * M_T) * Real.exp (-C₁⁻¹ * M_T) = 1 := by
        rw [← Real.exp_add, show C₁⁻¹ * M_T + -C₁⁻¹ * M_T = 0 by ring, Real.exp_zero]
      have h1 : C_on_lg * t ^ (-(d : ℝ) / 2) ≤
          (C_on_lg * Real.exp (C₁⁻¹ * M_T)) *
            (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t))) := by
        calc C_on_lg * t ^ (-(d : ℝ) / 2)
            = (C_on_lg * Real.exp (C₁⁻¹ * M_T)) *
                (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * M_T)) := by
              calc C_on_lg * t ^ (-(d : ℝ) / 2)
                  = C_on_lg * t ^ (-(d : ℝ) / 2) *
                      (Real.exp (C₁⁻¹ * M_T) * Real.exp (-C₁⁻¹ * M_T)) := by rw [hcancel, mul_one]
                _ = _ := by ring
          _ ≤ (C_on_lg * Real.exp (C₁⁻¹ * M_T)) *
                (t ^ (-(d : ℝ) / 2) *
                  Real.exp (-C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_lb (Real.rpow_nonneg ht0.le _)) (by positivity)
      exact (hon_t.trans h1).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right (1 : ℝ) _))
        (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _)))
    · push Not at hrl
      have hr_gt2 : 2 < r := lt_of_le_of_lt (le_max_left _ _) hrl
      let ρ : ℝ := r / 2
      have hρ_gt1 : 1 < ρ := by dsimp only [ρ]; linarith
      have hρ1 : 1 ≤ ρ := hρ_gt1.le
      have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
      let lam : ℝ := min (γ₀ * ρ ^ (β.toReal - 1)) (r / (28 * L₃ * C_q * t))
      have hlam_nn : 0 ≤ lam := le_min (by positivity) (by positivity)
      have hlam_gauge : radialDaviesGauge β d α ψ ρ lam ≤ C_q * lam ^ 2 :=
        hgauge hρ_pos hlam_nn (by rw [max_eq_left hρ1]; exact min_le_left _ _)
      have hq_half : 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t ≤ (1 / 2) * lam * r := by
        have hlam_le : lam * (28 * L₃ * C_q * t) ≤ r :=
          (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        calc 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t
            ≤ 14 * L₃ * (C_q * lam ^ 2) * t :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlam_gauge (by positivity)) ht0.le
          _ = (1 / 2) * lam * (lam * (28 * L₃ * C_q * t)) := by ring
          _ ≤ (1 / 2) * lam * r := mul_le_mul_of_nonneg_left hlam_le (by positivity)
      have hlam_r_lb : C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t) ≤ (1 / 2) * lam * r := by
        rw [show (1 / 2) * lam * r = min ((γ₀ / 2) * (ρ ^ (β.toReal - 1) * r))
            (r ^ (2 : ℕ) / (56 * L₃ * C_q * t)) by
          dsimp only [lam]
          rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
            min_mul_of_nonneg _ _ hr.le]
          congr 1 <;> ring]
        refine le_min ?_ ?_
        · have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 - β.toReal) :=
            Real.one_le_rpow (by norm_num) (by linarith)
          have hpow : ρ ^ (β.toReal - 1) * r = (2 : ℝ) ^ (1 - β.toReal) * r ^ β.toReal := by
            dsimp only [ρ]
            rw [Real.div_rpow hr.le (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num), show -(β.toReal - 1) = 1 - β.toReal by ring]
            have hmul : r ^ (β.toReal - 1) * r = r ^ β.toReal := by
              conv_lhs => arg 2; rw [← Real.rpow_one r]
              rw [← Real.rpow_add hr]; congr 1; ring
            calc r ^ (β.toReal - 1) * (2 : ℝ) ^ (1 - β.toReal) * r
                = (2 : ℝ) ^ (1 - β.toReal) * (r ^ (β.toReal - 1) * r) := by ring
              _ = (2 : ℝ) ^ (1 - β.toReal) * r ^ β.toReal := by rw [hmul]
          rw [hpow]
          calc C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t)
              ≤ C₁⁻¹ * r ^ β.toReal :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.mpr hC₁_pos.le)
            _ ≤ (γ₀ / 2) * r ^ β.toReal :=
                mul_le_mul_of_nonneg_right hC₁_inv_γ₀ (Real.rpow_nonneg hr.le _)
            _ ≤ (γ₀ / 2) * ((2 : ℝ) ^ (1 - β.toReal) * r ^ β.toReal) :=
                mul_le_mul_of_nonneg_left
                  (le_mul_of_one_le_left (Real.rpow_nonneg hr.le _) h2ge1) (by positivity)
        · calc C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t)
              ≤ C₁⁻¹ * (r ^ (2 : ℕ) / t) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hC₁_pos.le)
            _ ≤ (56 * L₃ * C_q)⁻¹ * (r ^ (2 : ℕ) / t) :=
                mul_le_mul_of_nonneg_right hC₁_inv_q (by positivity)
            _ = r ^ (2 : ℕ) / (56 * L₃ * C_q * t) := by ring
      have hdm0 := hdm hρ1 hlam_nn ht0 x y
      have hfirst : C_dm * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
          Real.exp (-lam * r + 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t) ≤
          C_dm_lg * (t ^ (-(d : ℝ) / 2) *
            Real.exp (-C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t))) := by
        have hmax := max_rpow_le_largeTime hd1 hα hα₂ hT ht
        calc C_dm * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
              Real.exp (-lam * r + 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t)
            ≤ (C_dm * (max 1 (T ^ ((d : ℝ) / 2 - (d : ℝ) / α)) * t ^ (-(d : ℝ) / 2))) *
                Real.exp (-C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hmax hCdm.le)
                (Real.exp_le_exp.mpr (by linarith only [hq_half, hlam_r_lb]))
                (Real.exp_nonneg _) (by positivity)
          _ = C_dm_lg * (t ^ (-(d : ℝ) / 2) *
                Real.exp (-C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t))) := by
              dsimp only [C_dm_lg]; ring
      have htail : t * (L₃ * stableLikeRadialProfile β d α ψ ρ) ≤
          C_tail_lg * (t ^ (-(d : ℝ) / 2) *
            Real.exp (-C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t))) := by
        have hj := hprof_exp hρ_gt1
        have hρ_pow_le1 : ρ ^ (-(d : ℝ) - α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
        have hρb_ge : ((d : ℝ) + 2) / γ₁ * Real.log (2 + t / T) ≤ ρ ^ β.toReal := by
          have hle_ρ : (((d : ℝ) + 2) / γ₁ * Real.log (2 + t / T)) ^ (1 / β.toReal) ≤ ρ := by
            have := lt_of_le_of_lt (le_max_right 2 _) hrl
            dsimp only [ρ]; linarith
          have h2tT : 1 ≤ 2 + t / T := by
            have : 0 ≤ t / T := by positivity
            linarith
          have hnn : 0 ≤ ((d : ℝ) + 2) / γ₁ * Real.log (2 + t / T) :=
            mul_nonneg (by positivity) (Real.log_nonneg h2tT)
          have hp := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hle_ρ hβ_pos.le
          rwa [← Real.rpow_mul hnn, one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at hp
        have hexp_half1 : Real.exp (-(γ₁ / 2) * ρ ^ β.toReal) ≤
            (t / T) ^ (-((d : ℝ) / 2 + 1)) := by
          have h1 : (t / T) ^ (-((d : ℝ) / 2 + 1)) =
              Real.exp (-((d : ℝ) / 2 + 1) * Real.log (t / T)) := by
            rw [Real.rpow_def_of_pos (div_pos ht0 hT)]; congr 1; ring
          rw [h1]
          refine Real.exp_le_exp.mpr ?_
          have hlog_le : Real.log (t / T) ≤ Real.log (2 + t / T) :=
            Real.log_le_log (div_pos ht0 hT) (by linarith)
          have h3 : ((d : ℝ) / 2 + 1) * Real.log (t / T) ≤
              ((d : ℝ) / 2 + 1) * Real.log (2 + t / T) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
          have hmul : ((d : ℝ) + 2) / 2 * Real.log (2 + t / T) ≤ (γ₁ / 2) * ρ ^ β.toReal := by
            have := mul_le_mul_of_nonneg_left hρb_ge (half_pos hγ₁).le
            have hrew : (γ₁ / 2) * (((d : ℝ) + 2) / γ₁ * Real.log (2 + t / T)) =
                ((d : ℝ) + 2) / 2 * Real.log (2 + t / T) := by field_simp [hγ₁.ne']
            linarith only [this, hrew]
          have heq : ((d : ℝ) + 2) / 2 * Real.log (2 + t / T) =
              ((d : ℝ) / 2 + 1) * Real.log (2 + t / T) := by ring
          linarith only [h3, hmul, heq]
        have hexp_half2 : Real.exp (-(γ₁ / 2) * ρ ^ β.toReal) ≤
            Real.exp (-C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t)) := by
          refine Real.exp_le_exp.mpr ?_
          have hρb : ρ ^ β.toReal = r ^ β.toReal / (2 : ℝ) ^ β.toReal :=
            Real.div_rpow hr.le (by norm_num) _
          rw [hρb]
          have h1 := mul_le_mul_of_nonneg_right hC₁_inv_2 (Real.rpow_nonneg hr.le β.toReal)
          have h2 := mul_le_mul_of_nonneg_left (min_le_left (r ^ β.toReal) (r ^ (2 : ℕ) / t))
            (inv_nonneg.mpr hC₁_pos.le)
          have hrew : (γ₁ / (2 * (2 : ℝ) ^ β.toReal)) * r ^ β.toReal =
              (γ₁ / 2) * (r ^ β.toReal / (2 : ℝ) ^ β.toReal) := by ring
          linarith only [h1, h2, hrew]
        have hexp_split : Real.exp (-(γ₁ * ρ ^ β.toReal)) =
            Real.exp (-(γ₁ / 2) * ρ ^ β.toReal) * Real.exp (-(γ₁ / 2) * ρ ^ β.toReal) := by
          rw [← Real.exp_add]; congr 1; ring
        have ht_comb : t * (t / T) ^ (-((d : ℝ) / 2 + 1)) =
            T ^ ((d : ℝ) / 2 + 1) * t ^ (-(d : ℝ) / 2) := by
          rw [Real.div_rpow ht0.le hT.le, div_eq_mul_inv, ← Real.rpow_neg hT.le, neg_neg]
          have hmul : t * t ^ (-((d : ℝ) / 2 + 1)) = t ^ (-(d : ℝ) / 2) := by
            conv_lhs => arg 1; rw [← Real.rpow_one t]
            rw [← Real.rpow_add ht0]; congr 1; ring
          calc t * (t ^ (-((d : ℝ) / 2 + 1)) * T ^ ((d : ℝ) / 2 + 1))
              = T ^ ((d : ℝ) / 2 + 1) * (t * t ^ (-((d : ℝ) / 2 + 1))) := by ring
            _ = T ^ ((d : ℝ) / 2 + 1) * t ^ (-(d : ℝ) / 2) := by rw [hmul]
        calc t * (L₃ * stableLikeRadialProfile β d α ψ ρ)
            ≤ t * (L₃ * (L₁⁻¹ * 1 * Real.exp (-(γ₁ * ρ ^ β.toReal)))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hL₃.le) ht0.le
              exact hj.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hρ_pow_le1 (by positivity)) (Real.exp_nonneg _))
          _ = L₃ * L₁⁻¹ * t * (Real.exp (-(γ₁ / 2) * ρ ^ β.toReal) *
                Real.exp (-(γ₁ / 2) * ρ ^ β.toReal)) := by rw [hexp_split]; ring
          _ ≤ L₃ * L₁⁻¹ * t * ((t / T) ^ (-((d : ℝ) / 2 + 1)) *
                Real.exp (-C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hexp_half1 hexp_half2 (Real.exp_nonneg _) (by positivity))
                (by positivity)
          _ = L₃ * L₁⁻¹ * (t * (t / T) ^ (-((d : ℝ) / 2 + 1))) *
                Real.exp (-C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t)) := by ring
          _ = C_tail_lg * (t ^ (-(d : ℝ) / 2) *
                Real.exp (-C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t))) := by
              rw [ht_comb]; dsimp only [C_tail_lg]; ring
      have hsum : p t x y ≤ (C_dm_lg + C_tail_lg) *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t))) := by
        linarith only [hdm0, hfirst, htail]
      exact hsum.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right (1 : ℝ) _))
        (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _)))

/-- Sub-exponential ($0 < \beta \le 1$) whole-space Aronson upper bound with $\gamma_{\mathrm{up}}$
independent of the time threshold $T > 0$. -/
lemma aronson_upper_subexp (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ0 : β ≠ 0) (hβ1 : β ≤ 1) :
    ∃ γ_up ≥ 1, ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
      (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c * stableLikeSmallTimeProfile β d α C₁⁻¹ γ_up⁻¹ T t ‖x - y‖) ∧
      (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c * stableLikeLargeTimeProfile β d α C₁⁻¹ T t ‖x - y‖) := by
  obtain ⟨γ_up, hγ, hsm⟩ := aronson_upper_subexp_smallTime hsys hβ0 hβ1
  refine ⟨γ_up, hγ, fun T hT ↦ ?_⟩
  obtain ⟨c_sm, hc_sm, hsmT⟩ := hsm T hT
  obtain ⟨C₁, hC₁, c_lg, hc_lg, hlgT⟩ := aronson_upper_subexp_largeTime hsys hβ0 hβ1 hT
  refine ⟨C₁, hC₁, max c_sm c_lg, hc_sm.trans (le_max_left _ _), ?_, ?_⟩
  · intro t ht x y
    exact (hsmT C₁⁻¹ t ht x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _))
  · intro t ht x y
    exact (hlgT t ht x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (stableLikeLargeTimeProfile_nonneg _ _ _ _ _ _ _))

end FourRegimeUpper

end ProbabilityTheory
