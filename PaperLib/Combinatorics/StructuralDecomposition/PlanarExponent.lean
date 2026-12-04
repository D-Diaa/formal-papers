module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Analytic Exponent Inequalities for the Chen--Yu Planar Circumference Theorem

Establishes the elementary real-analytic inequalities for the Moon--Moser--Chen--Yu exponent pair
$\alpha = \log_3 2 \in (0, 1)$ and $\beta = \log_2 3 \in (1, 2)$ used in the inductive proof of
the Chen--Yu planar circumference theorem:

* Superadditivity of $x \mapsto x^\beta$ and subadditivity of $x \mapsto x^\alpha$ on $[0, \infty)$.
* The Case-1 chopping inequality $W_1^\alpha + 2^{-\alpha} W_2^\alpha \ge (W_1 + W_2)^\alpha$
  whenever $W_2 \le \frac{2}{3}(W_1 + W_2)$.
* The auxiliary inequality $(1 + s)^\beta + (1 - s)^\beta - s^\beta \le 2$ for $s \in [0, 1]$,
  proved via concavity/convexity and $27 \le 32$.
* The Case-2 four-path inequality combining Legendre duality
  $q_0^\beta - (q_0 - p_0)_+^\beta \ge W_1$ with the four candidate $u$--$v$ path lower bounds.
* The non-adjacent outer-vertex induction inequality and the final $D = 1$ circumference step.
-/

@[expose] public section

namespace ChenYuPlanar

open Real Set

/-! ### 1. Basic identities for $\alpha = \log_3 2$ and $\beta = \log_2 3$ -/

lemma alpha_pos : 0 < logb 3 2 :=
  logb_pos (by norm_num) (by norm_num)

private lemma alpha_lt_one : logb 3 2 < 1 := by
  rw [logb_lt_iff_lt_rpow (by norm_num) (by norm_num), rpow_one]; norm_num

private lemma one_lt_beta : 1 < logb 2 3 := by
  rw [lt_logb_iff_rpow_lt (by norm_num) (by norm_num), rpow_one]; norm_num

lemma beta_pos : 0 < logb 2 3 :=
  zero_lt_one.trans one_lt_beta

private lemma beta_le_five_thirds : logb 2 3 ≤ 5 / 3 := by
  rw [logb_le_iff_le_rpow (by norm_num) (by norm_num)]
  have h1 : ((3 : ℝ) ^ (3 : ℕ)) ≤ ((2 : ℝ) ^ (5 : ℕ)) := by norm_num
  have h2 : ((3 : ℝ) ^ (3 : ℝ)) ≤ ((2 : ℝ) ^ (5 : ℝ)) := by
    simpa [rpow_natCast] using h1
  have h3 := rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← rpow_mul (by norm_num), ← rpow_mul (by norm_num)] at h3
  norm_num at h3
  exact h3

private lemma beta_lt_two : logb 2 3 < 2 := by
  linarith [beta_le_five_thirds]

private lemma alpha_mul_beta : logb 3 2 * logb 2 3 = 1 := by
  rw [← inv_logb 2 3, inv_mul_cancel₀ (ne_of_gt beta_pos)]

private lemma beta_mul_alpha : logb 2 3 * logb 3 2 = 1 := by
  rw [mul_comm, alpha_mul_beta]

private lemma rpow_alpha_rpow_beta {x : ℝ} (hx : 0 ≤ x) :
    (x ^ logb 3 2) ^ logb 2 3 = x := by
  rw [← rpow_mul hx, alpha_mul_beta, rpow_one]

private lemma rpow_beta_rpow_alpha {x : ℝ} (hx : 0 ≤ x) :
    (x ^ logb 2 3) ^ logb 3 2 = x := by
  rw [← rpow_mul hx, beta_mul_alpha, rpow_one]

private lemma two_rpow_beta : (2 : ℝ) ^ logb 2 3 = 3 :=
  rpow_logb (by norm_num) (by norm_num) (by norm_num)

private lemma three_rpow_alpha : (3 : ℝ) ^ logb 3 2 = 2 :=
  rpow_logb (by norm_num) (by norm_num) (by norm_num)

private lemma half_rpow_beta : ((1 / 2 : ℝ)) ^ logb 2 3 = 1 / 3 := by
  rw [one_div, inv_rpow (by norm_num), two_rpow_beta, one_div]

private lemma two_rpow_neg_alpha_rpow_beta : ((2 : ℝ) ^ (-logb 3 2)) ^ logb 2 3 = 1 / 2 := by
  rw [← rpow_mul (by norm_num), neg_mul, alpha_mul_beta, rpow_neg_one, one_div]

private lemma two_rpow_neg_alpha_pos : 0 < (2 : ℝ) ^ (-logb 3 2) :=
  rpow_pos_of_pos (by norm_num) _

private lemma half_rpow_gamma : ((1 / 2 : ℝ)) ^ (logb 2 3 - 1) = 2 / 3 := by
  rw [rpow_sub (by norm_num), half_rpow_beta, rpow_one]; norm_num

lemma half_rpow_one_sub_gamma : ((1 / 2 : ℝ)) ^ (2 - logb 2 3) = 3 / 4 := by
  rw [rpow_sub (by norm_num), rpow_two, half_rpow_beta]
  norm_num

/-! ### 2. Superadditivity of $x^\beta$ and subadditivity of $x^\alpha$ -/

/-- Superadditivity of $x \mapsto x^p$ for $p \ge 1$ and $a, b \ge 0$. -/
lemma add_rpow_ge_of_one_le {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    have hp0 : p ≠ 0 := by linarith
    simp [zero_rpow hp0]
  · have hda : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
    have hdb : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
    have ha' : (a / (a + b)) ^ p ≤ a / (a + b) :=
      rpow_le_self_of_le_one (div_nonneg ha hab.le) hda hp
    have hb' : (b / (a + b)) ^ p ≤ b / (a + b) :=
      rpow_le_self_of_le_one (div_nonneg hb hab.le) hdb hp
    have hsum : (a / (a + b)) ^ p + (b / (a + b)) ^ p ≤ 1 := by
      have : a / (a + b) + b / (a + b) = 1 := by field_simp
      linarith
    rw [div_rpow ha hab.le, div_rpow hb hab.le, ← add_div,
      div_le_one (rpow_pos_of_pos hab p)] at hsum
    exact hsum

lemma add_rpow_beta_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ logb 2 3 + b ^ logb 2 3 ≤ (a + b) ^ logb 2 3 :=
  add_rpow_ge_of_one_le one_lt_beta.le ha hb

lemma add_add_rpow_beta_ge {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ logb 2 3 + b ^ logb 2 3 + c ^ logb 2 3 ≤ (a + b + c) ^ logb 2 3 := by
  have h1 := add_rpow_beta_ge ha hb
  have h2 := add_rpow_beta_ge (add_nonneg ha hb) hc
  linarith

/-- Subadditivity of $x \mapsto x^p$ for $0 < p \le 1$ and $a, b \ge 0$. -/
lemma add_rpow_le_of_le_one {p a b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  have hinv : 1 ≤ p⁻¹ := (one_le_inv₀ hp0).mpr hp1
  have h1 := add_rpow_ge_of_one_le hinv (rpow_nonneg ha p) (rpow_nonneg hb p)
  rw [← rpow_mul ha, ← rpow_mul hb, mul_inv_cancel₀ hp0.ne', rpow_one, rpow_one] at h1
  have h2 := rpow_le_rpow (add_nonneg ha hb) h1 hp0.le
  rwa [← rpow_mul (add_nonneg (rpow_nonneg ha p) (rpow_nonneg hb p)),
    inv_mul_cancel₀ hp0.ne', rpow_one] at h2

lemma add_rpow_alpha_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ logb 3 2 ≤ a ^ logb 3 2 + b ^ logb 3 2 :=
  add_rpow_le_of_le_one alpha_pos alpha_lt_one.le ha hb

/-- Final cycle-length inequality: $(n - 2)^{\log_3 2} + 2 \ge n^{\log_3 2}$ for $n \ge 4$. -/
theorem final_cycle_bound {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) ^ logb 3 2 ≤ ((n - 2 : ℕ) : ℝ) ^ logb 3 2 + 2 := by
  have hcast : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
    have : n - 2 + 2 = n := Nat.sub_add_cancel (by omega)
    exact_mod_cast this.symm
  rw [hcast]
  have hsub := add_rpow_alpha_le (Nat.cast_nonneg (n - 2)) (by norm_num : (0 : ℝ) ≤ 2)
  have h2 : (2 : ℝ) ^ logb 3 2 ≤ 2 := by
    calc (2 : ℝ) ^ logb 3 2 ≤ (2 : ℝ) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) alpha_lt_one.le
      _ = 2 := rpow_one 2
  linarith

/-! ### 3. Case-1 chopping inequality -/

/-- On $[0, 1/2]$, $(1 - r)^\beta + 2 r^\beta \le 1$. -/
lemma one_sub_rpow_beta_add_two_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    (1 - r) ^ logb 2 3 + 2 * r ^ logb 2 3 ≤ 1 := by
  set t : ℝ := 2 * r
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 0 ≤ 1 - t := by linarith
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ logb 2 3) :=
    convexOn_rpow one_lt_beta.le
  have h1 : (1 - r) ^ logb 2 3 ≤
      (1 - t) * (1 : ℝ) ^ logb 2 3 + t * ((1 / 2 : ℝ)) ^ logb 2 3 := by
    have hcomb : (1 - t) * (1 : ℝ) + t * (1 / 2 : ℝ) = 1 - r := by
      simp only [t]; ring
    have h := hconv.2 (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) ht1 ht0 (by ring)
    simp only [smul_eq_mul] at h
    rwa [hcomb] at h
  have h2 : r ^ logb 2 3 ≤
      (1 - t) * (0 : ℝ) ^ logb 2 3 + t * ((1 / 2 : ℝ)) ^ logb 2 3 := by
    have hcomb : (1 - t) * (0 : ℝ) + t * (1 / 2 : ℝ) = r := by
      simp only [t]; ring
    have h := hconv.2 (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) ht1 ht0 (by ring)
    simp only [smul_eq_mul] at h
    rwa [hcomb] at h
  rw [one_rpow, half_rpow_beta] at h1
  rw [zero_rpow beta_pos.ne', half_rpow_beta] at h2
  linarith

/-- Case-1 chopping bound: if $W_1, W_2 \ge 0$ and $W_2 \le \frac{2}{3}(W_1 + W_2)$, then
$(W_1 + W_2)^\alpha \le W_1^\alpha + 2^{-\alpha} W_2^\alpha$. -/
theorem caseOne_bound {W1 W2 : ℝ} (h1 : 0 ≤ W1) (h2 : 0 ≤ W2)
    (hfrac : W2 ≤ (2 / 3 : ℝ) * (W1 + W2)) :
    (W1 + W2) ^ logb 3 2 ≤ W1 ^ logb 3 2 + (2 : ℝ) ^ (-logb 3 2) * W2 ^ logb 3 2 := by
  set W := W1 + W2
  rcases eq_or_lt_of_le (add_nonneg h1 h2) with hW0 | hWpos
  · have h10 : W1 = 0 := by linarith
    have h20 : W2 = 0 := by linarith
    subst h10; subst h20
    simp only [W, add_zero, zero_rpow alpha_pos.ne', mul_zero, le_rfl]
  · set r : ℝ := (2 : ℝ) ^ (-logb 3 2) * (W2 / W) ^ logb 3 2
    have hr0 : 0 ≤ r :=
      mul_nonneg two_rpow_neg_alpha_pos.le (rpow_nonneg (div_nonneg h2 hWpos.le) _)
    have hr_beta : 2 * r ^ logb 2 3 = W2 / W := by
      simp only [r]
      rw [mul_rpow two_rpow_neg_alpha_pos.le (rpow_nonneg (div_nonneg h2 hWpos.le) _),
        two_rpow_neg_alpha_rpow_beta, rpow_alpha_rpow_beta (div_nonneg h2 hWpos.le)]
      ring
    have hr_half : r ≤ 1 / 2 := by
      have hdiv : W2 / W ≤ 2 / 3 := (div_le_iff₀ hWpos).mpr hfrac
      have hrb : r ^ logb 2 3 ≤ ((1 / 2 : ℝ)) ^ logb 2 3 := by
        rw [half_rpow_beta]; linarith
      exact (rpow_le_rpow_iff hr0 (by norm_num) beta_pos).mp hrb
    have hkey := one_sub_rpow_beta_add_two_mul_le hr0 hr_half
    have h1r : (1 - r) ^ logb 2 3 ≤ W1 / W := by
      have hsum : W1 / W + W2 / W = 1 := by
        rw [← add_div, div_self hWpos.ne']
      linarith
    have h1r' : 1 - r ≤ (W1 / W) ^ logb 3 2 := by
      have := rpow_le_rpow (rpow_nonneg (by linarith) _) h1r alpha_pos.le
      rwa [rpow_beta_rpow_alpha (by linarith)] at this
    have hnorm : (1 : ℝ) ≤ (W1 / W) ^ logb 3 2 + r := by linarith
    have hmul := mul_le_mul_of_nonneg_right hnorm (rpow_nonneg hWpos.le (logb 3 2))
    rw [one_mul, add_mul, div_rpow h1 hWpos.le,
      div_mul_cancel₀ _ (rpow_pos_of_pos hWpos _).ne'] at hmul
    have hrW : r * W ^ logb 3 2 = (2 : ℝ) ^ (-logb 3 2) * W2 ^ logb 3 2 := by
      simp only [r, mul_assoc]
      rw [div_rpow h2 hWpos.le, div_mul_cancel₀ _ (rpow_pos_of_pos hWpos _).ne']
    linarith

/-! ### 4. Key auxiliary inequality $(1 + s)^\beta + (1 - s)^\beta - s^\beta \le 2$ -/

/-- On $[0, 1/2]$, $(1 + s)^\gamma - (1 - s)^\gamma \le s^\gamma$ where $\gamma = \beta - 1$. -/
private lemma rpow_gamma_diff_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    (1 + s) ^ (logb 2 3 - 1) - (1 - s) ^ (logb 2 3 - 1) ≤ s ^ (logb 2 3 - 1) := by
  set γ : ℝ := logb 2 3 - 1
  have hγ0 : 0 < γ := sub_pos.mpr one_lt_beta
  have hγ1 : γ ≤ 1 := by linarith [beta_lt_two]
  have hγ23 : γ ≤ 2 / 3 := by linarith [beta_le_five_thirds]
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ γ) :=
    concaveOn_rpow hγ0.le hγ1
  -- (1) Tangent upper bound at 1: (1 + s)^γ ≤ 1 + γ * s
  have hup : (1 + s) ^ γ ≤ 1 + γ * s := by
    rcases eq_or_lt_of_le hs0 with rfl | hspos
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ γ) (Icc 1 (1 + s)) :=
        ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hγ0.le
      have hdiff : ∀ x ∈ Ioo 1 (1 + s),
          HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * x ^ (γ - 1)) x := fun x hx ↦ by
        simpa using hasDerivAt_rpow_const (p := γ) (Or.inl (by linarith [hx.1] : x ≠ 0))
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ)
        (fun x ↦ γ * x ^ (γ - 1)) (by linarith : (1 : ℝ) < 1 + s) hcont hdiff
      have hc1 : 1 ≤ c := hc.1.le
      have hcpow : c ^ (γ - 1) ≤ 1 := by
        calc c ^ (γ - 1) ≤ c ^ (0 : ℝ) :=
              rpow_le_rpow_of_exponent_le hc1 (by linarith)
          _ = 1 := rpow_zero c
      have hslope : ((1 + s) ^ γ - (1 : ℝ) ^ γ) / ((1 + s) - 1) ≤ γ := by
        rw [← hmv]
        nlinarith
      rw [one_rpow, add_sub_cancel_left] at hslope
      have := (div_le_iff₀ hspos).mp hslope
      linarith
  -- (2) Secant lower bound on [1/2, 1]: (1 - s)^γ ≥ 1 - (2/3) * s
  have hlo : 1 - (2 / 3 : ℝ) * s ≤ (1 - s) ^ γ := by
    have hcomb : (1 - 2 * s) • (1 : ℝ) + (2 * s) • (1 / 2 : ℝ) = 1 - s := by
      simp only [smul_eq_mul]; ring
    have ha1 : 0 ≤ 1 - 2 * s := by linarith
    have hb1 : 0 ≤ 2 * s := by linarith
    have hsec := hconc.2 (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) ha1 hb1 (by ring)
    rw [hcomb] at hsec
    simp only [smul_eq_mul, one_rpow, γ, half_rpow_gamma] at hsec
    linarith
  -- (3) Combine with (4/3) * s ≤ s^γ on [0, 1/2] using (1/2)^(1-γ) = 3/4
  have hmid : (4 / 3 : ℝ) * s ≤ s ^ γ := by
    rcases eq_or_lt_of_le hs0 with rfl | hspos
    · simp [zero_rpow hγ0.ne']
    · have h1γ : 0 ≤ 1 - γ := by linarith
      have hs_pow : s ^ (1 - γ) ≤ 3 / 4 := by
        calc s ^ (1 - γ) ≤ ((1 / 2 : ℝ)) ^ (1 - γ) := rpow_le_rpow hs0 hs1 h1γ
          _ = ((1 / 2 : ℝ)) ^ (2 - logb 2 3) := by congr 1; simp only [γ]; ring
          _ = 3 / 4 := half_rpow_one_sub_gamma
      have hmul : s = s ^ (1 - γ) * s ^ γ := by
        rw [← rpow_add hspos, sub_add_cancel, rpow_one]
      have hpos : 0 ≤ s ^ γ := rpow_nonneg hs0 γ
      calc (4 / 3 : ℝ) * s = (4 / 3 : ℝ) * (s ^ (1 - γ) * s ^ γ) := by conv_lhs => rw [hmul]
        _ = ((4 / 3 : ℝ) * s ^ (1 - γ)) * s ^ γ := by ring
        _ ≤ 1 * s ^ γ := mul_le_mul_of_nonneg_right (by linarith) hpos
        _ = s ^ γ := one_mul _
  nlinarith

private lemma hasDerivAt_const_add_rpow (c p x : ℝ) (h : c + x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (c + t) ^ p) (p * (c + x) ^ (p - 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c + t) 1 x := (hasDerivAt_id x).const_add c
  have h2 := h1.rpow_const (p := p) (Or.inl h)
  convert h2 using 1; ring

private lemma hasDerivAt_const_sub_rpow (c p x : ℝ) (h : c - x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (c - t) ^ p) (-(p * (c - x) ^ (p - 1))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c - t) (-1) x := (hasDerivAt_id x).const_sub c
  have h2 := h1.rpow_const (p := p) (Or.inl h)
  convert h2 using 1; ring

private lemma hasDerivAt_sub_const_rpow (c p x : ℝ) (h : x - c ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t - c) ^ p) (p * (x - c) ^ (p - 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - c) 1 x := (hasDerivAt_id x).sub_const c
  have h2 := h1.rpow_const (p := p) (Or.inl h)
  convert h2 using 1; ring

/-- The auxiliary function $\phi(s) = (1 + s)^\beta + (1 - s)^\beta - s^\beta$. -/
private noncomputable def auxPhi (s : ℝ) : ℝ :=
  (1 + s) ^ logb 2 3 + (1 - s) ^ logb 2 3 - s ^ logb 2 3

private lemma hasDerivAt_auxPhi {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt auxPhi
      (logb 2 3 * ((1 + s) ^ (logb 2 3 - 1) - (1 - s) ^ (logb 2 3 - 1) -
        s ^ (logb 2 3 - 1))) s := by
  have h1 := hasDerivAt_const_add_rpow 1 (logb 2 3) s (by linarith)
  have h2 := hasDerivAt_const_sub_rpow 1 (logb 2 3) s (by linarith)
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ logb 2 3) (logb 2 3 * s ^ (logb 2 3 - 1)) s :=
    hasDerivAt_rpow_const (Or.inl hs0.ne')
  have h4 := (h1.fun_add h2).fun_sub h3
  unfold auxPhi
  convert h4 using 1
  ring

private lemma continuousOn_auxPhi : ContinuousOn auxPhi (Icc 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ logb 2 3) (Icc 0 1) :=
    ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun _ _ ↦ Or.inr beta_pos.le
  have h2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ logb 2 3) (Icc 0 1) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun _ _ ↦ Or.inr beta_pos.le
  have h3 : ContinuousOn (fun t : ℝ ↦ t ^ logb 2 3) (Icc 0 1) :=
    ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr beta_pos.le
  exact (h1.add h2).sub h3

/-- Core single-variable inequality: $(1 + s)^\beta + (1 - s)^\beta - s^\beta \le 2$ for
$s \in [0, 1]$. -/
lemma phi_le_two {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + s) ^ logb 2 3 + (1 - s) ^ logb 2 3 - s ^ logb 2 3 ≤ 2 := by
  change auxPhi s ≤ 2
  have hphi0 : auxPhi 0 = 2 := by
    simp only [auxPhi, add_zero, sub_zero, one_rpow, zero_rpow beta_pos.ne']
    norm_num
  have hphi1 : auxPhi 1 = 2 := by
    have h2eq : ((1 : ℝ) + 1) ^ logb 2 3 = 3 := by norm_num [two_rpow_beta]
    simp only [auxPhi, sub_self, one_rpow, zero_rpow beta_pos.ne', add_zero, h2eq]
    norm_num
  -- On [0, 1/2], auxPhi' ≤ 0 so auxPhi is antitone and ≤ auxPhi 0 = 2
  have hleft : ∀ t ∈ Icc (0 : ℝ) (1 / 2), auxPhi t ≤ 2 := by
    have hanti : AntitoneOn auxPhi (Icc 0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
        (continuousOn_auxPhi.mono (Icc_subset_Icc_right (by norm_num))) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hasDerivAt_auxPhi hx.1 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_auxPhi hx.1 (by linarith [hx.2])).deriv]
        have hdiff := rpow_gamma_diff_le hx.1.le hx.2.le
        exact mul_nonpos_of_nonneg_of_nonpos beta_pos.le (by linarith)
    intro t ht
    calc auxPhi t ≤ auxPhi 0 := hanti (left_mem_Icc.mpr (by norm_num)) ht ht.1
      _ = 2 := hphi0
  by_cases hs_half : s ≤ 1 / 2
  · exact hleft s ⟨hs0, hs_half⟩
  · -- On [1/2, 1], auxPhi' is monotone (since auxPhi'' > 0), so auxPhi is convex on [1/2, 1]
    push Not at hs_half
    have hmon : MonotoneOn (deriv auxPhi) (Ioo (1 / 2 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo (1 / 2 : ℝ) 1) ?_ ?_ ?_
      · refine ContinuousOn.congr ?_ fun x hx ↦ (hasDerivAt_auxPhi (by linarith [hx.1]) hx.2).deriv
        have h1 : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (logb 2 3 - 1)) (Ioo (1 / 2) 1) :=
          ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun x hx ↦
            Or.inl (by linarith [hx.1])
        have h2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (logb 2 3 - 1)) (Ioo (1 / 2) 1) :=
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx ↦
            Or.inl (by linarith [hx.2])
        have h3 : ContinuousOn (fun t : ℝ ↦ t ^ (logb 2 3 - 1)) (Ioo (1 / 2) 1) :=
          ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])
        exact continuousOn_const.mul ((h1.sub h2).sub h3)
      · intro x hx
        rw [interior_Ioo] at hx
        set γ : ℝ := logb 2 3 - 1
        have hEq : deriv auxPhi =ᶠ[nhds x] fun t : ℝ ↦
            logb 2 3 * ((1 + t) ^ γ - (1 - t) ^ γ - t ^ γ) := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
          exact (hasDerivAt_auxPhi (by linarith [ht.1]) ht.2).deriv
        have hd1 := hasDerivAt_const_add_rpow 1 γ x (by linarith [hx.1])
        have hd2 := hasDerivAt_const_sub_rpow 1 γ x (by linarith [hx.2])
        have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * x ^ (γ - 1)) x :=
          hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
        exact ((((hd1.sub hd2).sub hd3).const_mul (logb 2 3)).congr_of_eventuallyEq
          hEq).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioo] at hx
        set γ : ℝ := logb 2 3 - 1
        have hγ0 : 0 < γ := sub_pos.mpr one_lt_beta
        have hγ1 : γ - 1 < 0 := by linarith [beta_lt_two]
        have hEq : deriv auxPhi =ᶠ[nhds x] fun t : ℝ ↦
            logb 2 3 * ((1 + t) ^ γ - (1 - t) ^ γ - t ^ γ) := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
          exact (hasDerivAt_auxPhi (by linarith [ht.1]) ht.2).deriv
        have hd1 := hasDerivAt_const_add_rpow 1 γ x (by linarith [hx.1])
        have hd2 := hasDerivAt_const_sub_rpow 1 γ x (by linarith [hx.2])
        have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * x ^ (γ - 1)) x :=
          hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
        have hd : HasDerivAt (deriv auxPhi)
            (logb 2 3 * (γ * ((1 + x) ^ (γ - 1) + (1 - x) ^ (γ - 1) - x ^ (γ - 1)))) x := by
          have hraw := (((hd1.sub hd2).sub hd3).const_mul (logb 2 3)).congr_of_eventuallyEq hEq
          convert hraw using 1
          ring
        rw [hd.deriv]
        have hcomp : x ^ (γ - 1) ≤ (1 - x) ^ (γ - 1) :=
          rpow_le_rpow_of_nonpos (by linarith [hx.2]) (by linarith [hx.1]) hγ1.le
        have hpos1 : 0 ≤ (1 + x) ^ (γ - 1) := rpow_nonneg (by linarith [hx.1]) _
        exact mul_nonneg beta_pos.le (mul_nonneg hγ0.le (by linarith))
    have hconv : ConvexOn ℝ (Icc (1 / 2 : ℝ) 1) auxPhi := by
      have hmon' : MonotoneOn (deriv auxPhi) (interior (Icc (1 / 2 : ℝ) 1)) := by
        rwa [interior_Icc]
      refine hmon'.convexOn_of_deriv (convex_Icc (1 / 2 : ℝ) 1)
        (continuousOn_auxPhi.mono (Icc_subset_Icc_left (by norm_num))) ?_
      intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_auxPhi (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
    have hcomb : (2 - 2 * s) • (1 / 2 : ℝ) + (2 * s - 1) • (1 : ℝ) = s := by
      simp only [smul_eq_mul]; ring
    have ha1 : 0 ≤ 2 - 2 * s := by linarith
    have hb1 : 0 ≤ 2 * s - 1 := by linarith
    have hsec := hconv.2 (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
      ha1 hb1 (by ring)
    rw [hcomb] at hsec
    simp only [smul_eq_mul, hphi1] at hsec
    have hhalf : auxPhi (1 / 2) ≤ 2 := hleft (1 / 2) ⟨by norm_num, le_rfl⟩
    nlinarith

/-! ### 5. Case-2 four-path inequality -/

/-- Auxiliary 2-variable bound: for $u \in [0, 1]$ and $r \ge 0$ with
$2 r^\beta \le u^\beta + \min(u, 1 - u)^\beta$, we have
$(1 - r)^\beta - (u - r)^\beta + 2 r^\beta \le 1$. -/
private lemma caseTwo_core_bound {u r : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hr0 : 0 ≤ r)
    (hr_ub : 2 * r ^ logb 2 3 ≤ u ^ logb 2 3 + min u (1 - u) ^ logb 2 3) :
    (1 - r) ^ logb 2 3 - (u - r) ^ logb 2 3 + 2 * r ^ logb 2 3 ≤ 1 := by
  have hru : r ≤ u := by
    have hmin : min u (1 - u) ^ logb 2 3 ≤ u ^ logb 2 3 :=
      rpow_le_rpow (le_min hu0 (by linarith)) (min_le_left _ _) beta_pos.le
    have hrb : r ^ logb 2 3 ≤ u ^ logb 2 3 := by linarith
    exact (rpow_le_rpow_iff hr0 hu0 beta_pos).mp hrb
  by_cases hr_half : r ≤ 1 / 2
  · have h1 := one_sub_rpow_beta_add_two_mul_le hr0 hr_half
    have h2 : 0 ≤ (u - r) ^ logb 2 3 := rpow_nonneg (by linarith) _
    linarith
  · push Not at hr_half
    have hu_half : 1 / 2 ≤ u := by linarith
    have hmin_eq : min u (1 - u) = 1 - u := min_eq_right (by linarith)
    rw [hmin_eq] at hr_ub
    -- Step 1: r ↦ (1 - r)^β - (u - r)^β is antitone on [1/2, u]
    have hdec : (1 - r) ^ logb 2 3 - (u - r) ^ logb 2 3 ≤
        ((1 / 2 : ℝ)) ^ logb 2 3 - (u - 1 / 2) ^ logb 2 3 := by
      have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ logb 2 3 - (u - t) ^ logb 2 3)
          (Icc (1 / 2) u) := by
        have h1 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ logb 2 3) (Icc (1 / 2) u) :=
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun _ _ ↦ Or.inr beta_pos.le
        have h2 : ContinuousOn (fun t : ℝ ↦ (u - t) ^ logb 2 3) (Icc (1 / 2) u) :=
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun _ _ ↦ Or.inr beta_pos.le
        exact h1.sub h2
      have hanti : AntitoneOn (fun t : ℝ ↦ (1 - t) ^ logb 2 3 - (u - t) ^ logb 2 3)
          (Icc (1 / 2) u) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) u) hcont ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          have hd1 := hasDerivAt_const_sub_rpow 1 (logb 2 3) x (by linarith [hx.2])
          have hd2 := hasDerivAt_const_sub_rpow u (logb 2 3) x (by linarith [hx.2])
          exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hd1 := hasDerivAt_const_sub_rpow 1 (logb 2 3) x (by linarith [hx.2])
          have hd2 := hasDerivAt_const_sub_rpow u (logb 2 3) x (by linarith [hx.2])
          rw [(hd1.fun_sub hd2).deriv]
          have hpow : (u - x) ^ (logb 2 3 - 1) ≤ (1 - x) ^ (logb 2 3 - 1) :=
            rpow_le_rpow (by linarith [hx.2]) (by linarith [hu1]) (sub_pos.mpr one_lt_beta).le
          nlinarith [beta_pos]
      have hres := hanti (left_mem_Icc.mpr hu_half) ⟨hr_half.le, hru⟩ hr_half.le
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      simpa only [h12] using hres
    -- Step 2: Apply phi_le_two at s = 2 * u - 1 ∈ [0, 1]
    set s : ℝ := 2 * u - 1
    have hs0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 1 := by linarith
    have hphi := phi_le_two hs0 hs1
    -- Multiply (u^β + (1-u)^β - (u-1/2)^β) by 3 = 2^β to get auxPhi s ≤ 2
    have hscale : u ^ logb 2 3 + (1 - u) ^ logb 2 3 - (u - 1 / 2) ^ logb 2 3 ≤ 2 / 3 := by
      have h1 : (3 : ℝ) * u ^ logb 2 3 = (1 + s) ^ logb 2 3 := by
        calc (3 : ℝ) * u ^ logb 2 3
            = (2 : ℝ) ^ logb 2 3 * u ^ logb 2 3 := by rw [two_rpow_beta]
          _ = (2 * u) ^ logb 2 3 := (mul_rpow (by norm_num) hu0).symm
          _ = (1 + s) ^ logb 2 3 := by congr 1; simp only [s]; ring
      have h2 : (3 : ℝ) * (1 - u) ^ logb 2 3 = (1 - s) ^ logb 2 3 := by
        calc (3 : ℝ) * (1 - u) ^ logb 2 3
            = (2 : ℝ) ^ logb 2 3 * (1 - u) ^ logb 2 3 := by rw [two_rpow_beta]
          _ = (2 * (1 - u)) ^ logb 2 3 := (mul_rpow (by norm_num) (by linarith)).symm
          _ = (1 - s) ^ logb 2 3 := by congr 1; simp only [s]; ring
      have h3 : (3 : ℝ) * (u - 1 / 2) ^ logb 2 3 = s ^ logb 2 3 := by
        calc (3 : ℝ) * (u - 1 / 2) ^ logb 2 3
            = (2 : ℝ) ^ logb 2 3 * (u - 1 / 2) ^ logb 2 3 := by rw [two_rpow_beta]
          _ = (2 * (u - 1 / 2)) ^ logb 2 3 := (mul_rpow (by norm_num) (by linarith)).symm
          _ = s ^ logb 2 3 := by congr 1; simp only [s]; ring
      linarith
    rw [half_rpow_beta] at hdec
    linarith

/-- Normalized Case-2 bound (ordered $a \ge b \ge 0$, $c \ge 0$). -/
private lemma caseTwo_unit_ordered {a b c p0 q0 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) (hc : 0 ≤ c) (habc : a + b + c ≤ 1)
    (_hp0 : 0 ≤ p0) (hq0 : 0 ≤ q0)
    (hP : p0 + a + c ≤ 1)
    (hQ : q0 + (2 : ℝ) ^ (-logb 3 2) *
      (a ^ logb 2 3 + b ^ logb 2 3 + c ^ logb 2 3) ^ logb 3 2 ≤ 1) :
    q0 ^ logb 2 3 - (max 0 (q0 - p0)) ^ logb 2 3 +
      a ^ logb 2 3 + b ^ logb 2 3 + c ^ logb 2 3 ≤ 1 := by
  set S : ℝ := a ^ logb 2 3 + b ^ logb 2 3 + c ^ logb 2 3
  have hS0 : 0 ≤ S :=
    add_nonneg (add_nonneg (rpow_nonneg ha _) (rpow_nonneg hb _)) (rpow_nonneg hc _)
  set r : ℝ := (2 : ℝ) ^ (-logb 3 2) * S ^ logb 3 2
  have hr0 : 0 ≤ r := mul_nonneg two_rpow_neg_alpha_pos.le (rpow_nonneg hS0 _)
  have h2r : 2 * r ^ logb 2 3 = S := by
    simp only [r]
    rw [mul_rpow two_rpow_neg_alpha_pos.le (rpow_nonneg hS0 _),
      two_rpow_neg_alpha_rpow_beta, rpow_alpha_rpow_beta hS0]
    ring
  set u : ℝ := a + c
  have hu0 : 0 ≤ u := add_nonneg ha hc
  have hu1 : u ≤ 1 := by linarith
  have hSub : 2 * r ^ logb 2 3 ≤ u ^ logb 2 3 + min u (1 - u) ^ logb 2 3 := by
    rw [h2r]
    have hac : a ^ logb 2 3 + c ^ logb 2 3 ≤ u ^ logb 2 3 := add_rpow_beta_ge ha hc
    have hb_min : b ≤ min u (1 - u) := le_min (by linarith) (by linarith)
    have hbp : b ^ logb 2 3 ≤ min u (1 - u) ^ logb 2 3 := rpow_le_rpow hb hb_min beta_pos.le
    linarith [show S = a ^ logb 2 3 + b ^ logb 2 3 + c ^ logb 2 3 from rfl]
  -- Monotonicity of (q0, p0) ↦ q0^β - max(0, q0 - p0)^β in both arguments
  set Q : ℝ := 1 - r
  set P : ℝ := 1 - u
  have hqQ : q0 ≤ Q := by linarith
  have hpP : p0 ≤ P := by linarith
  have hru : r ≤ u := by
    have hmin : min u (1 - u) ^ logb 2 3 ≤ u ^ logb 2 3 :=
      rpow_le_rpow (le_min hu0 (by linarith)) (min_le_left _ _) beta_pos.le
    have hrb : r ^ logb 2 3 ≤ u ^ logb 2 3 := by linarith
    exact (rpow_le_rpow_iff hr0 hu0 beta_pos).mp hrb
  have hQP : P ≤ Q := by linarith
  have hmono_p : q0 ^ logb 2 3 - (max 0 (q0 - p0)) ^ logb 2 3 ≤
      q0 ^ logb 2 3 - (max 0 (q0 - P)) ^ logb 2 3 := by
    have : max 0 (q0 - P) ≤ max 0 (q0 - p0) := max_le_max_left 0 (by linarith)
    have hpow := rpow_le_rpow (le_max_left 0 _) this beta_pos.le
    linarith
  have hmono_q : q0 ^ logb 2 3 - (max 0 (q0 - P)) ^ logb 2 3 ≤
      Q ^ logb 2 3 - (Q - P) ^ logb 2 3 := by
    by_cases hqP : q0 ≤ P
    · have hmax : max 0 (q0 - P) = 0 := max_eq_left (by linarith)
      rw [hmax, zero_rpow beta_pos.ne', sub_zero]
      have h1 : q0 ^ logb 2 3 ≤ P ^ logb 2 3 := rpow_le_rpow hq0 hqP beta_pos.le
      have h2 : P ^ logb 2 3 + (Q - P) ^ logb 2 3 ≤ Q ^ logb 2 3 := by
        simpa only [add_sub_cancel] using
          add_rpow_beta_ge (by linarith : 0 ≤ P) (by linarith : 0 ≤ Q - P)
      linarith
    · push Not at hqP
      have hmax : max 0 (q0 - P) = q0 - P := max_eq_right (by linarith)
      rw [hmax]
      -- t ↦ t^β - (t - P)^β is monotone on [P, Q]
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ logb 2 3 - (t - P) ^ logb 2 3) (Icc P Q) := by
        have h1 : ContinuousOn (fun t : ℝ ↦ t ^ logb 2 3) (Icc P Q) :=
          ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr beta_pos.le
        have h2 : ContinuousOn (fun t : ℝ ↦ (t - P) ^ logb 2 3) (Icc P Q) :=
          ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
            fun _ _ ↦ Or.inr beta_pos.le
        exact h1.sub h2
      have hmon : MonotoneOn (fun t : ℝ ↦ t ^ logb 2 3 - (t - P) ^ logb 2 3) (Icc P Q) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc P Q) hcont ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ logb 2 3) (logb 2 3 * x ^ (logb 2 3 - 1)) x :=
            hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
          have hd2 := hasDerivAt_sub_const_rpow P (logb 2 3) x (by linarith [hx.1])
          exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ logb 2 3) (logb 2 3 * x ^ (logb 2 3 - 1)) x :=
            hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
          have hd2 := hasDerivAt_sub_const_rpow P (logb 2 3) x (by linarith [hx.1])
          rw [(hd1.fun_sub hd2).deriv]
          have hP0 : 0 ≤ P := by linarith
          have hpow : (x - P) ^ (logb 2 3 - 1) ≤ x ^ (logb 2 3 - 1) :=
            rpow_le_rpow (by linarith [hx.1]) (by linarith) (sub_pos.mpr one_lt_beta).le
          nlinarith [beta_pos]
      exact hmon ⟨hqP.le, hqQ⟩ (right_mem_Icc.mpr hQP) hqQ
  have hQP_eq : Q - P = u - r := by simp only [Q, P]; ring
  have hcore := caseTwo_core_bound hu0 hu1 hr0 hSub
  rw [hQP_eq] at hmono_q
  linarith

/-- Full Case-2 four-path inequality: if $W_1, W_2, W_3, w_a, p_0, q_0 \ge 0$ satisfy
$W_1 \le q_0^\beta - (q_0 - p_0)_+^\beta$, then the maximum of the four candidate path weights
is at least $(W_1 + w_a^\beta + W_2 + W_3)^\alpha$. -/
theorem caseTwo_bound {W1 W2 W3 wa p0 q0 : ℝ}
    (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2) (hW3 : 0 ≤ W3) (hwa : 0 ≤ wa) (hp0 : 0 ≤ p0) (hq0 : 0 ≤ q0)
    (hleg : W1 ≤ q0 ^ logb 2 3 - (max 0 (q0 - p0)) ^ logb 2 3) :
    (W1 + wa ^ logb 2 3 + W2 + W3) ^ logb 3 2 ≤
      max (max (q0 + (2 : ℝ) ^ (-logb 3 2) * (wa ^ logb 2 3 + W2 + W3) ^ logb 3 2)
               (p0 + wa + W3 ^ logb 3 2))
          (max (p0 + wa + W2 ^ logb 3 2)
               (W2 ^ logb 3 2 + wa + W3 ^ logb 3 2)) := by
  set M : ℝ :=
    max (max (q0 + (2 : ℝ) ^ (-logb 3 2) * (wa ^ logb 2 3 + W2 + W3) ^ logb 3 2)
             (p0 + wa + W3 ^ logb 3 2))
        (max (p0 + wa + W2 ^ logb 3 2)
             (W2 ^ logb 3 2 + wa + W3 ^ logb 3 2))
  have hT1 : q0 + (2 : ℝ) ^ (-logb 3 2) * (wa ^ logb 2 3 + W2 + W3) ^ logb 3 2 ≤ M :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hT2 : p0 + wa + W3 ^ logb 3 2 ≤ M :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hT3 : p0 + wa + W2 ^ logb 3 2 ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hT4 : W2 ^ logb 3 2 + wa + W3 ^ logb 3 2 ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hM0 : 0 ≤ M := by
    have : 0 ≤ W2 ^ logb 3 2 + wa + W3 ^ logb 3 2 :=
      add_nonneg (add_nonneg (rpow_nonneg hW2 _) hwa) (rpow_nonneg hW3 _)
    linarith
  rcases eq_or_lt_of_le hM0 with hMeq | hMpos
  · have hMzero : M = 0 := hMeq.symm
    have hwa0 : wa = 0 := by
      have h20 : 0 ≤ W2 ^ logb 3 2 := rpow_nonneg hW2 _
      have h30 : 0 ≤ W3 ^ logb 3 2 := rpow_nonneg hW3 _
      linarith
    have hW20 : W2 = 0 := by
      have h20 : 0 ≤ W2 ^ logb 3 2 := rpow_nonneg hW2 _
      have h30 : 0 ≤ W3 ^ logb 3 2 := rpow_nonneg hW3 _
      have h2z : W2 ^ logb 3 2 = 0 := by linarith
      have := congrArg (fun x : ℝ ↦ x ^ logb 2 3) h2z
      rwa [rpow_alpha_rpow_beta hW2, zero_rpow beta_pos.ne'] at this
    have hW30 : W3 = 0 := by
      have h20 : 0 ≤ W2 ^ logb 3 2 := rpow_nonneg hW2 _
      have h30 : 0 ≤ W3 ^ logb 3 2 := rpow_nonneg hW3 _
      have h3z : W3 ^ logb 3 2 = 0 := by linarith
      have := congrArg (fun x : ℝ ↦ x ^ logb 2 3) h3z
      rwa [rpow_alpha_rpow_beta hW3, zero_rpow beta_pos.ne'] at this
    have hq00 : q0 = 0 := by
      have hterm0 : 0 ≤ (2 : ℝ) ^ (-logb 3 2) * (wa ^ logb 2 3 + W2 + W3) ^ logb 3 2 :=
        mul_nonneg two_rpow_neg_alpha_pos.le (rpow_nonneg (by positivity) _)
      linarith
    have hW10 : W1 = 0 := by
      rw [hq00, zero_rpow beta_pos.ne'] at hleg
      have hmax0 : 0 ≤ (max 0 (0 - p0)) ^ logb 2 3 := rpow_nonneg (le_max_left 0 _) _
      linarith
    rw [hW10, hwa0, hW20, hW30, zero_rpow beta_pos.ne', hMzero]
    simp [zero_rpow alpha_pos.ne']
  · -- Scale by M > 0 and reduce to caseTwo_unit_ordered
    suffices hgoal : W1 + wa ^ logb 2 3 + W2 + W3 ≤ M ^ logb 2 3 by
      have := rpow_le_rpow (by positivity) hgoal alpha_pos.le
      rwa [rpow_beta_rpow_alpha hMpos.le] at this
    set a0 : ℝ := W2 ^ logb 3 2 / M
    set b0 : ℝ := W3 ^ logb 3 2 / M
    set c0 : ℝ := wa / M
    set p1 : ℝ := p0 / M
    set q1 : ℝ := q0 / M
    have ha0 : 0 ≤ a0 := div_nonneg (rpow_nonneg hW2 _) hMpos.le
    have hb0 : 0 ≤ b0 := div_nonneg (rpow_nonneg hW3 _) hMpos.le
    have hc0 : 0 ≤ c0 := div_nonneg hwa hMpos.le
    have hp1 : 0 ≤ p1 := div_nonneg hp0 hMpos.le
    have hq1 : 0 ≤ q1 := div_nonneg hq0 hMpos.le
    have hMb : 0 < M ^ logb 2 3 := rpow_pos_of_pos hMpos _
    have ha_pow : a0 ^ logb 2 3 = W2 / M ^ logb 2 3 := by
      simp only [a0]; rw [div_rpow (rpow_nonneg hW2 _) hMpos.le, rpow_alpha_rpow_beta hW2]
    have hb_pow : b0 ^ logb 2 3 = W3 / M ^ logb 2 3 := by
      simp only [b0]; rw [div_rpow (rpow_nonneg hW3 _) hMpos.le, rpow_alpha_rpow_beta hW3]
    have hc_pow : c0 ^ logb 2 3 = wa ^ logb 2 3 / M ^ logb 2 3 := by
      simp only [c0]; rw [div_rpow hwa hMpos.le]
    have hsum_eq : a0 ^ logb 2 3 + b0 ^ logb 2 3 + c0 ^ logb 2 3 =
        (wa ^ logb 2 3 + W2 + W3) / M ^ logb 2 3 := by
      rw [ha_pow, hb_pow, hc_pow]; ring
    have hQ1 : q1 + (2 : ℝ) ^ (-logb 3 2) *
        (a0 ^ logb 2 3 + b0 ^ logb 2 3 + c0 ^ logb 2 3) ^ logb 3 2 ≤ 1 := by
      rw [hsum_eq, div_rpow (by positivity) hMb.le, rpow_beta_rpow_alpha hMpos.le]
      have : q1 + (2 : ℝ) ^ (-logb 3 2) * ((wa ^ logb 2 3 + W2 + W3) ^ logb 3 2 / M) =
          (q0 + (2 : ℝ) ^ (-logb 3 2) * (wa ^ logb 2 3 + W2 + W3) ^ logb 3 2) / M := by
        simp only [q1]; ring
      rw [this, div_le_one hMpos]
      exact hT1
    have hP1a : p1 + a0 + c0 ≤ 1 := by
      have : p1 + a0 + c0 = (p0 + wa + W2 ^ logb 3 2) / M := by simp only [p1, a0, c0]; ring
      rw [this, div_le_one hMpos]; exact hT3
    have hP1b : p1 + b0 + c0 ≤ 1 := by
      have : p1 + b0 + c0 = (p0 + wa + W3 ^ logb 3 2) / M := by simp only [p1, b0, c0]; ring
      rw [this, div_le_one hMpos]; exact hT2
    have habc1 : a0 + b0 + c0 ≤ 1 := by
      have : a0 + b0 + c0 = (W2 ^ logb 3 2 + wa + W3 ^ logb 3 2) / M := by
        simp only [a0, b0, c0]; ring
      rw [this, div_le_one hMpos]; exact hT4
    have hunit : q1 ^ logb 2 3 - (max 0 (q1 - p1)) ^ logb 2 3 +
        a0 ^ logb 2 3 + b0 ^ logb 2 3 + c0 ^ logb 2 3 ≤ 1 := by
      rcases le_total b0 a0 with hba | hab
      · exact caseTwo_unit_ordered ha0 hb0 hba hc0 habc1 hp1 hq1 hP1a hQ1
      · have hQ1' : q1 + (2 : ℝ) ^ (-logb 3 2) *
            (b0 ^ logb 2 3 + a0 ^ logb 2 3 + c0 ^ logb 2 3) ^ logb 3 2 ≤ 1 := by
          have hswap : b0 ^ logb 2 3 + a0 ^ logb 2 3 + c0 ^ logb 2 3 =
              a0 ^ logb 2 3 + b0 ^ logb 2 3 + c0 ^ logb 2 3 := by ring
          rwa [hswap]
        have := caseTwo_unit_ordered hb0 ha0 hab hc0 (by linarith) hp1 hq1 hP1b hQ1'
        linarith
    have hleg_scaled : W1 / M ^ logb 2 3 ≤ q1 ^ logb 2 3 - (max 0 (q1 - p1)) ^ logb 2 3 := by
      have hmax : max 0 (q1 - p1) = max 0 (q0 - p0) / M := by
        have hsub : q1 - p1 = (q0 - p0) / M := by simp only [q1, p1]; ring
        rw [hsub]
        rcases le_or_gt 0 (q0 - p0) with h | h
        · rw [max_eq_right (div_nonneg h hMpos.le), max_eq_right h]
        · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h.le hMpos.le),
            max_eq_left h.le, zero_div]
      rw [hmax, div_rpow (le_max_left 0 _) hMpos.le]
      simp only [q1]
      rw [div_rpow hq0 hMpos.le, ← sub_div]
      exact div_le_div_of_nonneg_right hleg hMb.le
    have htot : (W1 + wa ^ logb 2 3 + W2 + W3) / M ^ logb 2 3 ≤ 1 := by
      have : (W1 + wa ^ logb 2 3 + W2 + W3) / M ^ logb 2 3 =
          W1 / M ^ logb 2 3 + a0 ^ logb 2 3 + b0 ^ logb 2 3 + c0 ^ logb 2 3 := by
        rw [ha_pow, hb_pow, hc_pow]; ring
      linarith
    exact (div_le_one hMb).mp htot

/-! ### 6. Non-adjacent outer-vertex induction inequality -/

/-- Non-adjacent induction bound (Statement B): averaging the two paths through $c_1, c_2$
on the middle block $D_j$ beats $2^{-\alpha} (L + M + R)^\alpha$. -/
theorem nonAdj_bound {L M R c1 c2 : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hc1M : c1 ^ logb 2 3 ≤ M) (hc2M : c2 ^ logb 2 3 ≤ M) :
    (2 : ℝ) ^ (-logb 3 2) * (L + M + R) ^ logb 3 2 ≤
      max (L ^ logb 3 2 + c1 + (2 : ℝ) ^ (-logb 3 2) * (M - c1 ^ logb 2 3) ^ logb 3 2)
          (R ^ logb 3 2 + c2 + (2 : ℝ) ^ (-logb 3 2) * (M - c2 ^ logb 2 3) ^ logb 3 2) := by
  set X1 : ℝ := L ^ logb 3 2 + c1 + (2 : ℝ) ^ (-logb 3 2) * (M - c1 ^ logb 2 3) ^ logb 3 2
  set X2 : ℝ := R ^ logb 3 2 + c2 + (2 : ℝ) ^ (-logb 3 2) * (M - c2 ^ logb 2 3) ^ logb 3 2
  have hM1 : 0 ≤ M - c1 ^ logb 2 3 := sub_nonneg.mpr hc1M
  have hM2 : 0 ≤ M - c2 ^ logb 2 3 := sub_nonneg.mpr hc2M
  have hX1_0 : 0 ≤ X1 := add_nonneg (add_nonneg (rpow_nonneg hL (logb 3 2)) hc1)
    (mul_nonneg two_rpow_neg_alpha_pos.le (rpow_nonneg hM1 (logb 3 2)))
  have hX2_0 : 0 ≤ X2 := add_nonneg (add_nonneg (rpow_nonneg hR (logb 3 2)) hc2)
    (mul_nonneg two_rpow_neg_alpha_pos.le (rpow_nonneg hM2 (logb 3 2)))
  have hpow1 : L + (1 / 2 : ℝ) * M ≤ X1 ^ logb 2 3 := by
    have hsup := add_add_rpow_beta_ge (rpow_nonneg hL (logb 3 2)) hc1
      (mul_nonneg two_rpow_neg_alpha_pos.le (rpow_nonneg hM1 (logb 3 2)))
    rw [rpow_alpha_rpow_beta hL,
      mul_rpow two_rpow_neg_alpha_pos.le (rpow_nonneg hM1 (logb 3 2)),
      two_rpow_neg_alpha_rpow_beta, rpow_alpha_rpow_beta hM1] at hsup
    have hc1b : 0 ≤ c1 ^ logb 2 3 := rpow_nonneg hc1 (logb 2 3)
    linarith
  have hpow2 : R + (1 / 2 : ℝ) * M ≤ X2 ^ logb 2 3 := by
    have hsup := add_add_rpow_beta_ge (rpow_nonneg hR (logb 3 2)) hc2
      (mul_nonneg two_rpow_neg_alpha_pos.le (rpow_nonneg hM2 (logb 3 2)))
    rw [rpow_alpha_rpow_beta hR,
      mul_rpow two_rpow_neg_alpha_pos.le (rpow_nonneg hM2 (logb 3 2)),
      two_rpow_neg_alpha_rpow_beta, rpow_alpha_rpow_beta hM2] at hsup
    have hc2b : 0 ≤ c2 ^ logb 2 3 := rpow_nonneg hc2 (logb 2 3)
    linarith
  have hmax : (1 / 2 : ℝ) * (L + M + R) ≤ (max X1 X2) ^ logb 2 3 := by
    have h1 : X1 ^ logb 2 3 ≤ (max X1 X2) ^ logb 2 3 :=
      rpow_le_rpow hX1_0 (le_max_left _ _) beta_pos.le
    have h2 : X2 ^ logb 2 3 ≤ (max X1 X2) ^ logb 2 3 :=
      rpow_le_rpow hX2_0 (le_max_right _ _) beta_pos.le
    linarith
  have hres := rpow_le_rpow (by positivity) hmax alpha_pos.le
  rw [rpow_beta_rpow_alpha (le_trans hX1_0 (le_max_left _ _)),
    mul_rpow (by norm_num) (by linarith), one_div, inv_rpow (by norm_num),
    ← rpow_neg (by norm_num)] at hres
  exact hres

end ChenYuPlanar
