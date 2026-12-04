module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Trigonometric Interval Comparisons for Dihedral Small-Root Bipodality

This helper module proves the pure real-analytic trigonometric interval cardinality comparison
`CoxeterSystem.dihedral_interval_card_le` (together with `sinusoidal_le_neg_one_of_endpoints`
and `angle_sum_bound_of_recip_lt`) used in the even-order dihedral case of Dyer's (2022)
bipodality theorem for `m`-small roots (`PaperLib.GroupTheory.Coxeter.SmallRootBipodality`).

## Main declarations

* `CoxeterSystem.sinusoidal_le_neg_one_of_endpoints`: arc-convexity of `A cos x + B sin x ≤ -1`
  on intervals of length `< π`.
* `CoxeterSystem.angle_sum_bound_of_recip_lt`: sharp upper bounds on `π / r + π / k` from
  `1 / k + 1 / r + 1 / m < 1`.
* `CoxeterSystem.dihedral_interval_card_le`: 1D dihedral interval cardinality comparison for
  even `m ≥ 4` and `r ≥ 3`.

## Source correspondence

* Dyer (2022), *Bipodality of small roots* (even-order dihedral trigonometric core):
  `PaperLib.GroupTheory.Coxeter.SmallRootBipodality`.
-/

public section

namespace CoxeterSystem

section AnalyticHelpers

/-- Convexity along an arc of length `< π`: if `A cos x + B sin x ≤ -1` at both
endpoints `x₁ ≤ x₂` with `x₂ - x₁ < π`, then it holds on `[x₁, x₂]`. -/
theorem sinusoidal_le_neg_one_of_endpoints {A B x₁ x₂ x : ℝ}
    (hx₁ : x₁ ≤ x) (hx₂ : x ≤ x₂) (hlt : x₂ - x₁ < Real.pi)
    (h1 : A * Real.cos x₁ + B * Real.sin x₁ ≤ -1)
    (h2 : A * Real.cos x₂ + B * Real.sin x₂ ≤ -1) :
    A * Real.cos x + B * Real.sin x ≤ -1 := by
  rcases hx₁.eq_or_lt with rfl | hx₁'
  · exact h1
  rcases hx₂.eq_or_lt with rfl | hx₂'
  · exact h2
  have hsin_pos : 0 < Real.sin (x₂ - x₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
  have hsin1 : 0 ≤ Real.sin (x₂ - x) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hsin2 : 0 ≤ Real.sin (x - x₁) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hcos_id : Real.sin (x₂ - x₁) * Real.cos x =
      Real.sin (x₂ - x) * Real.cos x₁ + Real.sin (x - x₁) * Real.cos x₂ := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  have hsin_id : Real.sin (x₂ - x₁) * Real.sin x =
      Real.sin (x₂ - x) * Real.sin x₁ + Real.sin (x - x₁) * Real.sin x₂ := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  have hcomb : Real.sin (x₂ - x₁) * (A * Real.cos x + B * Real.sin x) =
      Real.sin (x₂ - x) * (A * Real.cos x₁ + B * Real.sin x₁) +
        Real.sin (x - x₁) * (A * Real.cos x₂ + B * Real.sin x₂) := by
    linear_combination A * hcos_id + B * hsin_id
  have hsubadd : Real.sin (x₂ - x₁) ≤ Real.sin (x₂ - x) + Real.sin (x - x₁) := by
    rw [show x₂ - x₁ = (x₂ - x) + (x - x₁) by ring, Real.sin_add]
    nlinarith [Real.cos_le_one (x - x₁), Real.cos_le_one (x₂ - x)]
  nlinarith

/-- Uniform upper bounds on `π / r + π / k` from the hyperbolic triangle inequality
`1 / k + 1 / r + 1 / m < 1` for `m ≥ 4`, `k ≥ 2`, `r ≥ 2`. -/
theorem angle_sum_bound_of_recip_lt {m k r : ℕ} (hm4 : 4 ≤ m) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hlt : (1 : ℝ) / (k : ℝ) + 1 / (r : ℝ) + 1 / (m : ℝ) < 1) :
    (m = 4 → Real.pi / (r : ℝ) + Real.pi / (k : ℝ) ≤ 7 * Real.pi / 10) ∧
    (m = 6 → Real.pi / (r : ℝ) + Real.pi / (k : ℝ) ≤ 3 * Real.pi / 4) ∧
    (8 ≤ m → Real.pi / (r : ℝ) + Real.pi / (k : ℝ) ≤ 5 * Real.pi / 6) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmul : (m : ℝ) * (r : ℝ) + (m : ℝ) * (k : ℝ) + (k : ℝ) * (r : ℝ) <
      (m : ℝ) * (k : ℝ) * (r : ℝ) := by
    have h := mul_lt_mul_of_pos_right hlt (mul_pos (mul_pos hk0 hr0) hm0)
    have h1 : ((1 : ℝ) / (k : ℝ) + 1 / (r : ℝ) + 1 / (m : ℝ)) *
        ((k : ℝ) * (r : ℝ) * (m : ℝ)) =
        (m : ℝ) * (r : ℝ) + (m : ℝ) * (k : ℝ) + (k : ℝ) * (r : ℝ) := by
      field_simp [hk0.ne', hr0.ne', hm0.ne']
    linarith
  have hnat : m * r + m * k + k * r < m * k * r := by exact_mod_cast hmul
  have hfrac (p q : ℕ) (hq : 0 < q) (hineq : q * (r + k) ≤ p * (k * r)) :
      Real.pi / (r : ℝ) + Real.pi / (k : ℝ) ≤ (p : ℝ) * Real.pi / (q : ℝ) := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hineq' : (q : ℝ) * ((r : ℝ) + (k : ℝ)) ≤ (p : ℝ) * ((k : ℝ) * (r : ℝ)) := by
      exact_mod_cast hineq
    have hdiv : (1 : ℝ) / (r : ℝ) + 1 / (k : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
      rw [one_div_add_one_div hr0.ne' hk0.ne', div_le_div_iff₀ (mul_pos hr0 hk0) hq0]
      linarith
    have hpi := mul_le_mul_of_nonneg_left hdiv Real.pi_pos.le
    calc Real.pi / (r : ℝ) + Real.pi / (k : ℝ)
        = Real.pi * ((1 : ℝ) / (r : ℝ) + 1 / (k : ℝ)) := by ring
      _ ≤ Real.pi * ((p : ℝ) / (q : ℝ)) := hpi
      _ = (p : ℝ) * Real.pi / (q : ℝ) := by ring
  refine ⟨fun hm => ?_, fun hm => ?_, fun _ => ?_⟩
  · subst hm
    exact hfrac 7 10 (by omega) (by
      rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | hk4
      · have : 5 ≤ r := by omega
        omega
      · have : 3 ≤ r := by omega
        omega
      · rcases (show r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with rfl | rfl | hr4
        · have : 5 ≤ k := by omega
          omega
        · omega
        · nlinarith)
  · subst hm
    exact hfrac 3 4 (by omega) (by
      rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
      · have : 4 ≤ r := by omega
        omega
      · rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | hr3
        · have : 4 ≤ k := by omega
          omega
        · nlinarith)
  · exact hfrac 5 6 (by omega) (by
      have hkr_lt : r + k < k * r := by
        by_contra hge; push Not at hge
        have : m * (k * r) ≤ m * (r + k) := Nat.mul_le_mul_left m hge
        nlinarith
      rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
      · have : 3 ≤ r := by omega
        omega
      · rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | hr3
        · have : 3 ≤ k := by omega
          omega
        · nlinarith)

private lemma int_interval_upper_tail_card_le {a₀ b₀ a₁ b₁ k_w : ℕ}
    (hb : b₀ ≤ b₁) (hcard : b₀ + a₁ ≤ b₁ + a₀) (hnon : a₀ ≤ b₀) :
    ((Finset.Icc k_w b₀).filter fun q ↦ a₀ ≤ q).card ≤
      ((Finset.Icc k_w b₁).filter fun q ↦ a₁ ≤ q).card := by
  have hfilt (a b : ℕ) :
      ((Finset.Icc k_w b).filter fun q ↦ a ≤ q) = Finset.Icc (max k_w a) b := by
    ext q; simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff]; tauto
  rw [hfilt, hfilt, Nat.card_Icc, Nat.card_Icc, max_def, max_def]
  split_ifs <;> omega

private lemma cos_sub_phase_ge_iff {A B θ t : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hR : 1 < Real.sqrt (A ^ 2 + B ^ 2)) (ht0 : 0 ≤ t * θ) (htpi : t * θ ≤ Real.pi) :
    -(A * Real.cos (t * θ) + B * Real.sin (t * θ)) ≤ -1 ↔
      Real.arccos (A / Real.sqrt (A ^ 2 + B ^ 2)) -
          Real.arccos (1 / Real.sqrt (A ^ 2 + B ^ 2)) ≤ t * θ ∧
        t * θ ≤ Real.arccos (A / Real.sqrt (A ^ 2 + B ^ 2)) +
          Real.arccos (1 / Real.sqrt (A ^ 2 + B ^ 2)) := by
  set R := Real.sqrt (A ^ 2 + B ^ 2)
  set α := Real.arccos (A / R)
  set η := Real.arccos (1 / R)
  have hR_pos : 0 < R := by linarith
  have hR_sq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  have hAR_le : A / R ≤ 1 := (div_le_one hR_pos).mpr (by nlinarith only [hR_sq, hA, hB, hR_pos])
  have hAR_nn : 0 ≤ A / R := div_nonneg hA hR_pos.le
  have hcos_α : Real.cos α = A / R := Real.cos_arccos (by linarith) hAR_le
  have hsin_α : Real.sin α = B / R := by
    rw [Real.sin_arccos]
    have h1 : 1 - (A / R) ^ 2 = (B / R) ^ 2 := by
      field_simp [hR_pos.ne']; linarith
    rw [h1, Real.sqrt_sq (div_nonneg hB.le hR_pos.le)]
  have hα_pos : 0 < α := by
    have hlt : A / R < 1 := (div_lt_one hR_pos).mpr (by nlinarith only [hR_sq, hA, hB, hR_pos])
    rw [← Real.arccos_one]; exact Real.arccos_lt_arccos (by linarith) hlt le_rfl
  have hα_le : α ≤ Real.pi / 2 := by
    rw [← Real.arccos_zero]; exact Real.arccos_le_arccos hAR_nn
  have h1R_pos : 0 < 1 / R := div_pos one_pos hR_pos
  have h1R_lt : 1 / R < 1 := (div_lt_one hR_pos).mpr hR
  have hη_pos : 0 < η := by
    rw [← Real.arccos_one]; exact Real.arccos_lt_arccos (by linarith) h1R_lt le_rfl
  have hη_lt : η < Real.pi / 2 := by
    rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by norm_num) h1R_pos h1R_lt.le
  have hcos_η : Real.cos η = 1 / R := Real.cos_arccos (by linarith) h1R_lt.le
  have hdot : A * Real.cos (t * θ) + B * Real.sin (t * θ) = R * Real.cos (t * θ - α) := by
    rw [Real.cos_sub, hcos_α, hsin_α]; field_simp [hR_pos.ne']
  have habs_le : |t * θ - α| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · intro hle
    have hcos_ge : Real.cos η ≤ Real.cos |t * θ - α| := by
      rw [Real.cos_abs, hcos_η, div_le_iff₀ hR_pos]; linarith
    have habs_le_η : |t * θ - α| ≤ η := by
      by_contra hgt; push Not at hgt
      have hlt := Real.strictAntiOn_cos ⟨hη_pos.le, by linarith⟩ ⟨abs_nonneg _, habs_le⟩ hgt
      linarith
    rw [abs_le] at habs_le_η; constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    have habs_le_η : |t * θ - α| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
    have hcos_ge : Real.cos η ≤ Real.cos (t * θ - α) := by
      conv_rhs => rw [← Real.cos_abs]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs_le⟩
        ⟨hη_pos.le, by linarith⟩ habs_le_η
    rw [hcos_η, div_le_iff₀ hR_pos] at hcos_ge
    linarith

private lemma width_diff_ge_of_poly {c s B₀ θ : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1)
    (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) (hB : s < B₀)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 3)
    (hpoly : (B₀ ^ 2 * Real.sin θ ^ 2 + c ^ 2 * Real.sin θ ^ 2) *
        (4 * c ^ 2 * (B₀ ^ 2 * Real.sin θ ^ 2) + (2 * c ^ 2 - 1) ^ 2 * Real.sin θ ^ 2) ≤
      (2 * c - 1) ^ 2 * (2 * (1 + Real.cos θ)) *
        (B₀ ^ 2 * Real.sin θ ^ 2 - s ^ 2 * Real.sin θ ^ 2)) :
    θ ≤ 2 * (Real.arccos (1 / Real.sqrt ((2 * c ^ 2 - 1) ^ 2 + (2 * c * B₀) ^ 2)) -
      Real.arccos (1 / Real.sqrt (c ^ 2 + B₀ ^ 2))) := by
  set R₀ := Real.sqrt (c ^ 2 + B₀ ^ 2)
  set R₁ := Real.sqrt ((2 * c ^ 2 - 1) ^ 2 + (2 * c * B₀) ^ 2)
  set X : ℝ := B₀ ^ 2 - s ^ 2
  have hX_pos : 0 < X := by nlinarith only [hs, hB]
  have hR₀_sq : R₀ ^ 2 = 1 + X := by
    rw [Real.sq_sqrt (by positivity)]; simp only [X]; linarith
  have hR₁_sq : R₁ ^ 2 = 1 + 4 * c ^ 2 * X := by
    rw [Real.sq_sqrt (by positivity)]; simp only [X]; nlinarith only [hcs]
  have hR₀_gt1 : 1 < R₀ := by
    nlinarith only [hR₀_sq, hX_pos, Real.sqrt_nonneg (c ^ 2 + B₀ ^ 2)]
  have h4cX : 0 < 4 * c ^ 2 * X := by positivity
  have hR₁_gt1 : 1 < R₁ := by
    nlinarith only [hR₁_sq, h4cX, Real.sqrt_nonneg ((2 * c ^ 2 - 1) ^ 2 + (2 * c * B₀) ^ 2)]
  have hR₁_gt_R₀ : R₀ < R₁ := by
    have h4c : 1 < 4 * c ^ 2 := by nlinarith only [hc]
    nlinarith only [hR₀_sq, hR₁_sq, hX_pos, h4c, hR₀_gt1, hR₁_gt1]
  set η₀ := Real.arccos (1 / R₀); set η₁ := Real.arccos (1 / R₁)
  have h1R₀_pos : 0 < 1 / R₀ := div_pos one_pos (by linarith)
  have h1R₁_pos : 0 < 1 / R₁ := div_pos one_pos (by linarith)
  have h1R₀_lt : 1 / R₀ < 1 := (div_lt_one (by linarith)).mpr hR₀_gt1
  have h1R₁_lt : 1 / R₁ < 1 := (div_lt_one (by linarith)).mpr hR₁_gt1
  have hη₀_pos : 0 < η₀ := by
    rw [← Real.arccos_one]; exact Real.arccos_lt_arccos (by linarith) h1R₀_lt le_rfl
  have hη₁_lt : η₁ < Real.pi / 2 := by
    rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by norm_num) h1R₁_pos h1R₁_lt.le
  have hη_lt : η₀ < η₁ :=
    Real.arccos_lt_arccos (by linarith)
      (one_div_lt_one_div_of_lt (by linarith) hR₁_gt_R₀) h1R₀_lt.le
  have hcos₀ : Real.cos η₀ = 1 / R₀ := Real.cos_arccos (by linarith) h1R₀_lt.le
  have hcos₁ : Real.cos η₁ = 1 / R₁ := Real.cos_arccos (by linarith) h1R₁_lt.le
  have hsin₀ : Real.sin η₀ = Real.sqrt X / R₀ := by
    rw [Real.sin_arccos]
    have h1 : 1 - (1 / R₀) ^ 2 = (Real.sqrt X / R₀) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hX_pos.le]
      field_simp [(by linarith : R₀ ≠ 0)]; linarith
    rw [h1, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg X) (by linarith))]
  have hsin₁ : Real.sin η₁ = 2 * c * Real.sqrt X / R₁ := by
    rw [Real.sin_arccos]
    have h1 : 1 - (1 / R₁) ^ 2 = (2 * c * Real.sqrt X / R₁) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hX_pos.le]
      field_simp [(by linarith : R₁ ≠ 0)]; linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  have hsin_diff : Real.sin (η₁ - η₀) = (2 * c - 1) * Real.sqrt X / (R₀ * R₁) := by
    rw [Real.sin_sub, hsin₁, hcos₀, hcos₁, hsin₀]
    field_simp [(by linarith : R₀ ≠ 0), (by linarith : R₁ ≠ 0)]
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcosθ_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_half_sq : Real.sin (θ / 2) ^ 2 = Real.sin θ ^ 2 / (2 * (1 + Real.cos θ)) := by
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have hdup := Real.cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at hdup
      linarith [Real.sin_sq_add_cos_sq (θ / 2), hdup]
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [eq_div_iff (by linarith)]; nlinarith only [h2, hsc]
  have hsin_sq_ge : Real.sin (θ / 2) ^ 2 ≤ Real.sin (η₁ - η₀) ^ 2 := by
    rw [hsin_half_sq, hsin_diff, div_pow, mul_pow, mul_pow, Real.sq_sqrt hX_pos.le,
      div_le_div_iff₀ (by linarith) (by positivity)]
    set st2 := Real.sin θ ^ 2
    have hst2_pos : 0 < st2 := sq_pos_of_pos hsinθ_pos
    have hR01 : R₀ ^ 2 * R₁ ^ 2 * st2 ^ 2 =
        (B₀ ^ 2 * st2 + c ^ 2 * st2) *
          (4 * c ^ 2 * (B₀ ^ 2 * st2) + (2 * c ^ 2 - 1) ^ 2 * st2) := by
      rw [hR₀_sq, hR₁_sq]; simp only [X]
      have h1 : 1 - s ^ 2 = c ^ 2 := by linarith
      have h2 : 1 - 4 * c ^ 2 * s ^ 2 = (2 * c ^ 2 - 1) ^ 2 := by nlinarith only [hcs]
      calc (1 + (B₀ ^ 2 - s ^ 2)) * (1 + 4 * c ^ 2 * (B₀ ^ 2 - s ^ 2)) * st2 ^ 2
          = ((B₀ ^ 2 + (1 - s ^ 2)) * st2) *
              ((4 * c ^ 2 * B₀ ^ 2 + (1 - 4 * c ^ 2 * s ^ 2)) * st2) := by ring
        _ = (B₀ ^ 2 * st2 + c ^ 2 * st2) *
              (4 * c ^ 2 * (B₀ ^ 2 * st2) + (2 * c ^ 2 - 1) ^ 2 * st2) := by rw [h1, h2]; ring
    have hLHS : st2 * (R₀ ^ 2 * R₁ ^ 2) * st2 = R₀ ^ 2 * R₁ ^ 2 * st2 ^ 2 := by ring
    have hRHS : (2 * c - 1) ^ 2 * X * (2 * (1 + Real.cos θ)) * st2 =
        (2 * c - 1) ^ 2 * (2 * (1 + Real.cos θ)) * (B₀ ^ 2 * st2 - s ^ 2 * st2) := by
      simp only [X]; ring
    have hineq : st2 * (R₀ ^ 2 * R₁ ^ 2) * st2 ≤
        (2 * c - 1) ^ 2 * X * (2 * (1 + Real.cos θ)) * st2 := by
      rw [hLHS, hR01, hRHS]; exact hpoly
    exact le_of_mul_le_mul_right hineq hst2_pos
  have hsin_le : Real.sin (θ / 2) ≤ Real.sin (η₁ - η₀) := by
    have h1 : 0 ≤ Real.sin (θ / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).le
    have h2 : 0 ≤ Real.sin (η₁ - η₀) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).le
    nlinarith only [hsin_sq_ge, h1, h2]
  have hle_half : θ / 2 ≤ η₁ - η₀ := by
    by_contra hgt; push Not at hgt
    have hlt := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hgt
    linarith
  linarith

private lemma width_poly_m4 {t cosθ v : ℝ} (ht_pos : 0 < t) (ht_bd : t < 0.87)
    (hcos_lb : 1 - 2 / 3 * t ^ 2 ≤ cosθ) (hsc : t ^ 2 + cosθ ^ 2 = 1) (hcos_nn : 0 ≤ cosθ)
    (hv_lb : 0.119 * cosθ + 0.809 * t ≤ v) (hv_ub : v < 0.38) (hB : 1 / 2 * t ^ 2 ≤ v ^ 2) :
    (v ^ 2 + 1 / 2 * t ^ 2) * (2 * v ^ 2) ≤
      (Real.sqrt 2 - 1) ^ 2 * (2 * (1 + cosθ)) * (v ^ 2 - 1 / 2 * t ^ 2) := by
  have hsq2 : (1.414 : ℝ) < Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h1 : 0.119 * (1 - 2 / 3 * t ^ 2) + 0.809 * t < 0.38 := by linarith
  have ht36 : t < 0.36 := by nlinarith only [ht_pos, ht_bd, h1]
  have ht335 : t < 0.335 := by nlinarith only [ht_pos, ht36, h1]
  have hcos942 : 0.942 ≤ cosθ := by nlinarith only [hsc, hcos_nn, ht_pos, ht335]
  have hv_lb2 : 0.112 + 0.809 * t ≤ v := by nlinarith only [hv_lb, hcos942]
  have ht332 : t < 0.332 := by linarith
  have hk2 : 0.1715 ≤ (Real.sqrt 2 - 1) ^ 2 := by
    nlinarith only [hsq2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hD : 3.88 ≤ 2 * (1 + cosθ) := by linarith
  have hv_sq : (0.112 + 0.809 * t) ^ 2 ≤ v ^ 2 := by nlinarith only [ht_pos, hv_lb2]
  have hw_le : v ^ 2 ≤ 0.1444 := by nlinarith only [ht_pos, hv_lb2, hv_ub]
  have hu_le : t ^ 2 ≤ 0.1103 := by nlinarith only [ht_pos, ht332]
  have hstep1 : 0.3325 * t ^ 2 ≤ 0.265 * (0.112 + 0.809 * t) ^ 2 := by
    nlinarith only [ht_pos, ht332, mul_nonneg ht_pos.le (show 0 ≤ 0.332 - t by linarith)]
  have hstep2 : 2 * (v ^ 2) ^ 2 + (t ^ 2 - 0.665) * v ^ 2 + 0.3325 * t ^ 2 ≤ 0 := by
    have h2w : 2 * (v ^ 2) ^ 2 ≤ 0.2888 * v ^ 2 := by nlinarith only [hw_le, sq_nonneg v]
    have hcoeff : 0.265 * v ^ 2 ≤ (0.3762 - t ^ 2) * v ^ 2 := by
      nlinarith only [hu_le, sq_nonneg v]
    linarith [h2w, hcoeff, hstep1, hv_sq]
  have hmul_lhs : 0.665 * (v ^ 2 - 1 / 2 * t ^ 2) ≤
      (Real.sqrt 2 - 1) ^ 2 * (2 * (1 + cosθ)) * (v ^ 2 - 1 / 2 * t ^ 2) := by
    have hprod : 0.665 ≤ (Real.sqrt 2 - 1) ^ 2 * (2 * (1 + cosθ)) := by nlinarith only [hk2, hD]
    nlinarith only [hprod, hB]
  linarith [hstep2, hmul_lhs,
    show (v ^ 2 + 1 / 2 * t ^ 2) * (2 * v ^ 2) = 2 * (v ^ 2) ^ 2 + t ^ 2 * v ^ 2 by ring]

private lemma width_poly_m6 {t cosθ v : ℝ} (ht_pos : 0 < t) (ht_bd : t < 0.87)
    (hcos_lb : 1 - 2 / 3 * t ^ 2 ≤ cosθ) (hcos_le : cosθ ≤ 1)
    (hv_lb : 0.158 * cosθ + 0.707 * t ≤ v) (hv_ub : Real.sqrt 3 * v < 1 - 1 / 2 * cosθ)
    (hB : 1 / 4 * t ^ 2 ≤ v ^ 2) :
    (v ^ 2 + 3 / 4 * t ^ 2) * (3 * v ^ 2 + 1 / 4 * t ^ 2) ≤
      (Real.sqrt 3 - 1) ^ 2 * (2 * (1 + cosθ)) * (v ^ 2 - 1 / 4 * t ^ 2) := by
  have hsq3_lb : (1.732 : ℝ) < Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hcos_nn : 0 ≤ cosθ := by nlinarith only [hcos_lb, ht_pos, ht_bd]
  have h1 : 0.158 * Real.sqrt 3 * cosθ + 0.707 * Real.sqrt 3 * t < 1 - 1 / 2 * cosθ := by
    nlinarith only [hv_lb, hv_ub, hsq3_lb]
  have h2 : 0.773 * cosθ + 1.224 * t < 1 := by
    nlinarith only [h1, hsq3_lb, hcos_nn, ht_pos]
  have h3 : 0.773 * (1 - 2 / 3 * t ^ 2) + 1.224 * t < 1 := by linarith
  have ht30 : t < 0.30 := by nlinarith only [h3, ht_pos, ht_bd]
  have ht22 : t < 0.22 := by nlinarith only [h3, ht_pos, ht30]
  have hcos96 : 0.96 ≤ cosθ := by nlinarith only [hcos_lb, ht_pos, ht22]
  have hv_lb2 : 0.15 + 0.7 * t ≤ v := by nlinarith only [hv_lb, hcos96, ht_pos]
  have hv_ub2 : v ≤ 0.31 := by nlinarith only [hv_ub, hsq3_lb, hcos96, hv_lb2, ht_pos]
  have hk2 : 0.535 ≤ (Real.sqrt 3 - 1) ^ 2 := by
    nlinarith only [hsq3_lb, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hD : 3.9 ≤ 2 * (1 + cosθ) := by linarith
  have hu_le : t ^ 2 ≤ 0.0484 := by nlinarith only [ht_pos, ht22]
  have hw_le : v ^ 2 ≤ 0.0961 := by nlinarith only [hv_lb2, hv_ub2, ht_pos]
  have hw_ge : 0.0225 + 0.49 * t ^ 2 ≤ v ^ 2 := by nlinarith only [hv_lb2, ht_pos]
  have hmul_lhs : 2.0865 * (v ^ 2 - 1 / 4 * t ^ 2) ≤
      (Real.sqrt 3 - 1) ^ 2 * (2 * (1 + cosθ)) * (v ^ 2 - 1 / 4 * t ^ 2) := by
    have hprod : 2.0865 ≤ (Real.sqrt 3 - 1) ^ 2 * (2 * (1 + cosθ)) := by nlinarith only [hk2, hD]
    nlinarith only [hprod, hB]
  have h3w : 3 * (v ^ 2) ^ 2 ≤ 0.2883 * v ^ 2 := by nlinarith only [hw_le, sq_nonneg v]
  have h25uw : 2.5 * t ^ 2 * v ^ 2 ≤ 0.121 * v ^ 2 := by nlinarith only [hu_le, sq_nonneg v]
  have hu2 : 0.1875 * (t ^ 2) ^ 2 ≤ 0.0091 * t ^ 2 := by nlinarith only [hu_le, sq_nonneg t]
  have hlin : 3 * (v ^ 2) ^ 2 + 2.5 * t ^ 2 * v ^ 2 + 0.1875 * (t ^ 2) ^ 2 ≤
      2.0865 * (v ^ 2 - 1 / 4 * t ^ 2) := by
    nlinarith only [h3w, h25uw, hu2, hw_ge, hu_le]
  linarith [hlin, hmul_lhs,
    show (v ^ 2 + 3 / 4 * t ^ 2) * (3 * v ^ 2 + 1 / 4 * t ^ 2) =
      3 * (v ^ 2) ^ 2 + 2.5 * t ^ 2 * v ^ 2 + 0.1875 * (t ^ 2) ^ 2 by ring]

private lemma width_poly_m8 {c s t cosθ v : ℝ} (hc923 : 0.923 ≤ c) (hc1 : c < 1)
    (hcs : c ^ 2 + s ^ 2 = 1) (ht_pos : 0 < t) (ht_bd : t < 0.87)
    (hcos_lb : 1 - 2 / 3 * t ^ 2 ≤ cosθ) (hcos_nn : 0 ≤ cosθ)
    (hv_lb : (c - Real.sqrt 3 / 2) * cosθ + 1 / 2 * t ≤ v)
    (hg1 : (2 * c ^ 2 - 1) * cosθ + 2 * c * v < 1) (hB : s ^ 2 * t ^ 2 ≤ v ^ 2) :
    (v ^ 2 + c ^ 2 * t ^ 2) * (4 * c ^ 2 * v ^ 2 + (2 * c ^ 2 - 1) ^ 2 * t ^ 2) ≤
      (2 * c - 1) ^ 2 * (2 * (1 + cosθ)) * (v ^ 2 - s ^ 2 * t ^ 2) := by
  have hsq3_ub : Real.sqrt 3 < 1.733 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hs_ub : s ^ 2 ≤ 0.15 := by nlinarith only [hc923, hcs]
  have hcomb : (4 * c ^ 2 - Real.sqrt 3 * c - 1) * cosθ + c * t < 1 := by
    nlinarith only [hv_lb, hg1, hc923]
  have hcoef : 0.808 ≤ 4 * c ^ 2 - Real.sqrt 3 * c - 1 := by
    nlinarith only [hc923, hc1, hsq3_ub]
  have h2 : 0.808 * (1 - 2 / 3 * t ^ 2) + 0.923 * t < 1 := by
    nlinarith only [hcomb, hcoef, hcos_lb, hcos_nn, hc923, ht_pos]
  have ht25 : t < 0.25 := by nlinarith only [h2, ht_pos, ht_bd]
  have hcos95 : 0.95 ≤ cosθ := by nlinarith only [hcos_lb, ht_pos, ht25]
  have hv_lb2 : 0.05 + 0.5 * t ≤ v := by
    nlinarith only [hv_lb, hc923, hsq3_ub, hcos95, ht_pos]
  have hv_ub2 : v ≤ 0.18 := by
    have h1 : 0.703 ≤ 2 * c ^ 2 - 1 := by nlinarith only [hc923]
    nlinarith only [hg1, h1, hcos95, hc923, hv_lb2, ht_pos]
  have hk2 : 0.715 ≤ (2 * c - 1) ^ 2 := by nlinarith only [hc923]
  have hD : 3.9 ≤ 2 * (1 + cosθ) := by linarith
  have hu_le : t ^ 2 ≤ 0.0625 := by nlinarith only [ht_pos, ht25]
  have hw_le : v ^ 2 ≤ 0.0324 := by nlinarith only [hv_lb2, hv_ub2, ht_pos]
  have hw_ge : 0.0025 + 0.25 * t ^ 2 ≤ v ^ 2 := by nlinarith only [hv_lb2, ht_pos]
  have hmul_lhs : 2.7885 * (v ^ 2 - 0.15 * t ^ 2) ≤
      (2 * c - 1) ^ 2 * (2 * (1 + cosθ)) * (v ^ 2 - s ^ 2 * t ^ 2) := by
    have hprod : 2.7885 ≤ (2 * c - 1) ^ 2 * (2 * (1 + cosθ)) := by nlinarith only [hk2, hD]
    have hsub : v ^ 2 - 0.15 * t ^ 2 ≤ v ^ 2 - s ^ 2 * t ^ 2 := by
      nlinarith only [hs_ub, sq_nonneg t]
    nlinarith only [hprod, hsub, hB]
  have hmul_rhs : (v ^ 2 + c ^ 2 * t ^ 2) * (4 * c ^ 2 * v ^ 2 + (2 * c ^ 2 - 1) ^ 2 * t ^ 2) ≤
      4 * (v ^ 2) ^ 2 + 5 * t ^ 2 * v ^ 2 + (t ^ 2) ^ 2 := by
    have hc2_le : c ^ 2 ≤ 1 := by nlinarith only [hc923, hc1]
    have h2c2_ge : 0 ≤ 2 * c ^ 2 - 1 := by nlinarith only [hc923]
    have h2c2_le1 : 2 * c ^ 2 - 1 ≤ 1 := by linarith
    have h2c2_le : (2 * c ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith only [h2c2_ge, h2c2_le1]
    have h1 : v ^ 2 + c ^ 2 * t ^ 2 ≤ v ^ 2 + t ^ 2 := by nlinarith only [hc2_le, sq_nonneg t]
    have h2 : 4 * c ^ 2 * v ^ 2 + (2 * c ^ 2 - 1) ^ 2 * t ^ 2 ≤ 4 * v ^ 2 + t ^ 2 := by
      nlinarith only [hc2_le, h2c2_le, sq_nonneg v, sq_nonneg t]
    have h1nn : 0 ≤ v ^ 2 + c ^ 2 * t ^ 2 := by positivity
    have h2nn : 0 ≤ 4 * c ^ 2 * v ^ 2 + (2 * c ^ 2 - 1) ^ 2 * t ^ 2 := by positivity
    nlinarith only [h1, h2, h1nn, h2nn, sq_nonneg v, sq_nonneg t]
  have h4w : 4 * (v ^ 2) ^ 2 ≤ 0.1296 * v ^ 2 := by nlinarith only [hw_le, sq_nonneg v]
  have h5uw : 5 * t ^ 2 * v ^ 2 ≤ 0.3125 * v ^ 2 := by nlinarith only [hu_le, sq_nonneg v]
  have hu2 : (t ^ 2) ^ 2 ≤ 0.0625 * t ^ 2 := by nlinarith only [hu_le, sq_nonneg t]
  linarith [h4w, h5uw, hu2, hw_ge, hmul_lhs, hmul_rhs, sq_nonneg t]

private lemma m4_shift_card_le {r k_w : ℕ} (hr3 : 3 ≤ r) (hk1 : 1 ≤ k_w)
    {φ B₀ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi)
    (hv_eq : B₀ * Real.sin (Real.pi / (r : ℝ)) =
      Real.cos φ + Real.sqrt 2 / 2 * Real.cos (Real.pi / (r : ℝ)))
    (hv_lb : 0.119 * Real.cos (Real.pi / (r : ℝ)) + 0.809 * Real.sin (Real.pi / (r : ℝ)) ≤
      B₀ * Real.sin (Real.pi / (r : ℝ)))
    (hv38 : 0.38 ≤ B₀ * Real.sin (Real.pi / (r : ℝ)))
    (hv_ub : B₀ * Real.sin (Real.pi / (r : ℝ)) < Real.sqrt 2 / 2) :
    let θ := Real.pi / (r : ℝ)
    ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
        -(Real.sqrt 2 / 2 * Real.cos ((q : ℝ) * θ) + B₀ * Real.sin ((q : ℝ) * θ)) ≤ -1).card ≤
      ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
        -(Real.sqrt 2 * B₀ * Real.sin ((q : ℝ) * θ)) ≤ -1).card := by
  intro θ
  set t := Real.sin θ
  set v := B₀ * t
  have hv_lb' : 0.119 * Real.cos θ + 0.809 * t ≤ v := hv_lb
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hr_pos
  have ht_pos : 0 < t := Real.sin_pos_of_pos_of_lt_pi hθ_pos
    (by have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
        have : θ ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) this
        linarith [Real.pi_pos])
  have hsq2_lb : (1.414 : ℝ) < Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hsq2_ub : Real.sqrt 2 < 1.415 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hr4 : 4 ≤ r := by
    by_contra hlt; have hr3_eq : r = 3 := by omega
    subst hr3_eq
    have hct : Real.cos θ = 1 / 2 := Real.cos_pi_div_three
    have hst : t = Real.sqrt 3 / 2 := Real.sin_pi_div_three
    have hsq3_lb : (1.732 : ℝ) < Real.sqrt 3 := by
      nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    nlinarith only [hv_lb', hv_ub, hct, hst, hsq2_ub, hsq3_lb]
  have hθ_le4 : θ ≤ Real.pi / 4 := by
    have : (4 : ℝ) ≤ r := by exact_mod_cast hr4
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) this
  have hcosθ_ge4 : Real.sqrt 2 / 2 ≤ Real.cos θ := by
    simpa [Real.cos_pi_div_four] using
      Real.strictAntiOn_cos.antitoneOn ⟨hθ_pos.le, by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_le4
  have hcos_pos : 0 < Real.cos θ := by linarith
  have hprod_ge : 1 ≤ 2 * Real.sqrt 2 * v * Real.cos θ := by
    have hsc := Real.sin_sq_add_cos_sq θ
    have hvc : 0.354 ≤ v * Real.cos θ := by
      by_cases ht35 : t ≤ 0.35
      · have hct : 0.936 ≤ Real.cos θ := by nlinarith only [hsc, ht35, ht_pos, hcos_pos]
        nlinarith only [hv38, hct]
      · push Not at ht35
        by_cases ht45 : t ≤ 0.45
        · have hct2 : 0.7975 ≤ Real.cos θ ^ 2 := by nlinarith only [hsc, ht45, ht_pos]
          have htc : 0.327 ≤ t * Real.cos θ := by
            have ht2_ge : 0.1225 ≤ t ^ 2 := by nlinarith only [ht35]
            have ht2_le : t ^ 2 ≤ 0.2025 := by nlinarith only [ht45, ht_pos]
            have hprod2 : 0.107 ≤ t ^ 2 * (1 - t ^ 2) := by nlinarith only [ht2_ge, ht2_le]
            have hprod3 : t ^ 2 * Real.cos θ ^ 2 = t ^ 2 * (1 - t ^ 2) := by
              have : Real.cos θ ^ 2 = 1 - t ^ 2 := by linarith
              rw [this]
            nlinarith only [hprod2, hprod3, mul_pos ht_pos hcos_pos]
          nlinarith only [hv_lb', hct2, htc, hcos_pos]
        · push Not at ht45
          have hct2 : 1 / 2 ≤ Real.cos θ ^ 2 := by
            have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
              rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith only [hcosθ_ge4, hsq, Real.sqrt_nonneg 2]
          have ht2_le : t ^ 2 ≤ 1 / 2 := by linarith [hsc, hct2]
          have htc : 0.4 ≤ t * Real.cos θ := by
            have ht2_ge : 0.2025 ≤ t ^ 2 := by nlinarith only [ht45]
            have hprod2 : 0.16 ≤ t ^ 2 * (1 - t ^ 2) := by nlinarith only [ht2_ge, ht2_le]
            have hprod3 : t ^ 2 * Real.cos θ ^ 2 = t ^ 2 * (1 - t ^ 2) := by
              have : Real.cos θ ^ 2 = 1 - t ^ 2 := by linarith
              rw [this]
            nlinarith only [hprod2, hprod3, mul_pos ht_pos hcos_pos]
          nlinarith only [hv_lb', hct2, htc, hcos_pos]
    nlinarith only [hsq2_lb, hvc]
  have hg2 : -(Real.sqrt 2 * B₀ * Real.sin (2 * θ)) ≤ -1 := by
    rw [Real.sin_two_mul]
    have : Real.sqrt 2 * B₀ * (2 * Real.sin θ * Real.cos θ) = 2 * Real.sqrt 2 * v * Real.cos θ := by
      simp only [v, t]; ring
    linarith
  have hgrm2 : -(Real.sqrt 2 * B₀ * Real.sin (((r - 2 : ℕ) : ℝ) * θ)) ≤ -1 := by
    rw [Nat.cast_sub (show 2 ≤ r by omega), sub_mul,
      show (r : ℝ) * θ = Real.pi by simp [θ, mul_div_cancel₀ _ hr_pos.ne'],
      Real.sin_pi_sub]; push_cast; linarith [hg2]
  have hfrm2 : -1 < -(Real.sqrt 2 / 2 * Real.cos (((r - 2 : ℕ) : ℝ) * θ) +
      B₀ * Real.sin (((r - 2 : ℕ) : ℝ) * θ)) := by
    have hcos2 : Real.cos (((r - 2 : ℕ) : ℝ) * θ) = -Real.cos (2 * θ) := by
      rw [Nat.cast_sub (show 2 ≤ r by omega), sub_mul,
        show (r : ℝ) * θ = Real.pi by simp [θ, mul_div_cancel₀ _ hr_pos.ne'],
        Real.cos_pi_sub]; norm_num
    have hsin2 : Real.sin (((r - 2 : ℕ) : ℝ) * θ) = Real.sin (2 * θ) := by
      rw [Nat.cast_sub (show 2 ≤ r by omega), sub_mul,
        show (r : ℝ) * θ = Real.pi by simp [θ, mul_div_cancel₀ _ hr_pos.ne'],
        Real.sin_pi_sub]; norm_num
    rw [hcos2, hsin2, Real.cos_two_mul, Real.sin_two_mul]
    have hval : -(Real.sqrt 2 / 2 * -(2 * Real.cos θ ^ 2 - 1) +
        B₀ * (2 * Real.sin θ * Real.cos θ)) =
        Real.sqrt 2 / 2 * (2 * Real.cos θ ^ 2 - 1) - 2 * v * Real.cos θ := by
      simp only [v, t]; ring
    rw [hval]
    have hfact : 0 ≤ (Real.cos θ - Real.sqrt 2 / 2) * (Real.cos θ - (1 - Real.sqrt 2 / 2)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hv_ub, hcosθ_ge4, hsq2_lb, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), hfact]
  have hfrm1 : -1 < -(Real.sqrt 2 / 2 * Real.cos (((r - 1 : ℕ) : ℝ) * θ) +
      B₀ * Real.sin (((r - 1 : ℕ) : ℝ) * θ)) := by
    have hcos1 : Real.cos (((r - 1 : ℕ) : ℝ) * θ) = -Real.cos θ := by
      rw [Nat.cast_sub (show 1 ≤ r by omega), sub_mul,
        show (r : ℝ) * θ = Real.pi by simp [θ, mul_div_cancel₀ _ hr_pos.ne'],
        Real.cos_pi_sub]; norm_num
    have hsin1 : Real.sin (((r - 1 : ℕ) : ℝ) * θ) = t := by
      rw [Nat.cast_sub (show 1 ≤ r by omega), sub_mul,
        show (r : ℝ) * θ = Real.pi by simp [θ, mul_div_cancel₀ _ hr_pos.ne'],
        Real.sin_pi_sub]; simp [t]
    rw [hcos1, hsin1]
    have hcos_lt : Real.cos φ < 1 := by
      simpa [Real.cos_zero] using
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ0.le, hφpi.le⟩ hφ0
    linarith [hv_eq]
  refine Finset.card_le_card_of_injOn (fun q ↦ q + 1) (fun q hq ↦ ?_)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
  obtain ⟨hqI, hqf⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqk, hqr⟩ := Finset.mem_Icc.mp hqI
  have hq_le : q ≤ r - 3 := by
    by_contra hgt; push Not at hgt
    rcases (show q = r - 2 ∨ q = r - 1 by omega) with rfl | rfl <;> linarith
  dsimp only
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have h2x : (2 : ℝ) * θ ≤ ((q + 1 : ℕ) : ℝ) * θ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ q + 1 by omega)) hθ_pos.le
  have hxrm2 : ((q + 1 : ℕ) : ℝ) * θ ≤ ((r - 2 : ℕ) : ℝ) * θ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show q + 1 ≤ r - 2 by omega)) hθ_pos.le
  have hspan : ((r - 2 : ℕ) : ℝ) * θ - 2 * θ < Real.pi := by
    have h1 : ((r - 2 : ℕ) : ℝ) * θ - 2 * θ = ((r : ℝ) - 4) * θ := by
      rw [Nat.cast_sub (show 2 ≤ r by omega)]; norm_num; ring
    rw [h1]
    have : (r : ℝ) * θ = Real.pi := by simp [θ, mul_div_cancel₀ _ hr_pos.ne']
    linarith
  have hres := sinusoidal_le_neg_one_of_endpoints (A := 0) (B := -(Real.sqrt 2 * B₀))
    h2x hxrm2 hspan (by simpa using hg2) (by simpa using hgrm2)
  simpa using hres

private lemma dihedral_interval_card_le_of_g1_or_width {r k_w : ℕ} (hr3 : 3 ≤ r) (hk1 : 1 ≤ k_w)
    {c s B₀ : ℝ} (hc_ge : Real.sqrt 2 / 2 ≤ c) (hc_lt1 : c < 1) (hs_pos : 0 < s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hB_gt : s < B₀)
    (hcase : -((2 * c ^ 2 - 1) * Real.cos (Real.pi / (r : ℝ)) +
          2 * c * B₀ * Real.sin (Real.pi / (r : ℝ))) ≤ -1 ∨
        Real.pi / (r : ℝ) ≤ 2 * (Real.arccos
            (1 / Real.sqrt ((2 * c ^ 2 - 1) ^ 2 + (2 * c * B₀) ^ 2)) -
          Real.arccos (1 / Real.sqrt (c ^ 2 + B₀ ^ 2)))) :
    let θ := Real.pi / (r : ℝ)
    ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
        -(c * Real.cos ((q : ℝ) * θ) + B₀ * Real.sin ((q : ℝ) * θ)) ≤ -1).card ≤
      ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
        -((2 * c ^ 2 - 1) * Real.cos ((q : ℝ) * θ) +
          2 * c * B₀ * Real.sin ((q : ℝ) * θ)) ≤ -1).card := by
  intro θ
  set f : ℝ → ℝ := fun u ↦ -(c * Real.cos (u * θ) + B₀ * Real.sin (u * θ))
  set g : ℝ → ℝ := fun u ↦ -((2 * c ^ 2 - 1) * Real.cos (u * θ) + 2 * c * B₀ * Real.sin (u * θ))
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hr_pos
  have hsq2_lb : (1.414 : ℝ) < Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hc_gt_half : 1 / 2 < c := by linarith
  have hA1_nn : 0 ≤ 2 * c ^ 2 - 1 := by
    have : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hc_ge, this, Real.sqrt_nonneg 2]
  have hB₀_pos : 0 < B₀ := lt_trans hs_pos hB_gt
  set R₀ := Real.sqrt (c ^ 2 + B₀ ^ 2)
  set R₁ := Real.sqrt ((2 * c ^ 2 - 1) ^ 2 + (2 * c * B₀) ^ 2)
  have hR₀_sq : R₀ ^ 2 = c ^ 2 + B₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hR₀_gt1 : 1 < R₀ := by
    nlinarith only [hR₀_sq, hcs, hs_pos, hB_gt, Real.sqrt_nonneg (c ^ 2 + B₀ ^ 2)]
  have hR₁_sq : R₁ ^ 2 = 1 + 4 * c ^ 2 * (R₀ ^ 2 - 1) := by
    rw [Real.sq_sqrt (by positivity), hR₀_sq]; ring
  have hR₁_gt_R₀ : R₀ < R₁ := by
    have h4c : 1 < 4 * c ^ 2 := by nlinarith only [hc_gt_half]
    have hR0m1 : 0 < R₀ ^ 2 - 1 := by nlinarith only [hR₀_gt1]
    nlinarith only [hR₁_sq, hR₀_gt1, h4c, hR0m1,
      Real.sqrt_nonneg ((2 * c ^ 2 - 1) ^ 2 + (2 * c * B₀) ^ 2)]
  have hR₁_gt1 : 1 < R₁ := lt_trans hR₀_gt1 hR₁_gt_R₀
  set α₀ := Real.arccos (c / R₀); set η₀ := Real.arccos (1 / R₀)
  set α₁ := Real.arccos ((2 * c ^ 2 - 1) / R₁); set η₁ := Real.arccos (1 / R₁)
  have hf_iff (u : ℝ) (hu0 : 0 ≤ u) (hur : u ≤ r) :
      f u ≤ -1 ↔ α₀ - η₀ ≤ u * θ ∧ u * θ ≤ α₀ + η₀ :=
    cos_sub_phase_ge_iff (by linarith) hB₀_pos hR₀_gt1 (mul_nonneg hu0 hθ_pos.le)
      (by have : u * θ ≤ (r : ℝ) * θ := mul_le_mul_of_nonneg_right hur hθ_pos.le
          simpa [θ, mul_div_cancel₀ _ hr_pos.ne'] using this)
  have hg_iff (u : ℝ) (hu0 : 0 ≤ u) (hur : u ≤ r) :
      g u ≤ -1 ↔ α₁ - η₁ ≤ u * θ ∧ u * θ ≤ α₁ + η₁ :=
    cos_sub_phase_ge_iff hA1_nn (by positivity) hR₁_gt1 (mul_nonneg hu0 hθ_pos.le)
      (by have : u * θ ≤ (r : ℝ) * θ := mul_le_mul_of_nonneg_right hur hθ_pos.le
          simpa [θ, mul_div_cancel₀ _ hr_pos.ne'] using this)
  have hα_lt : α₀ < α₁ := by
    have hlt : (2 * c ^ 2 - 1) / R₁ < c / R₀ := by
      have h1 : 2 * c ^ 2 - 1 < c := by nlinarith only [hc_gt_half, hc_lt1]
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith only [h1, hA1_nn, hR₀_gt1, hR₁_gt_R₀, hc_gt_half]
    have hnn : 0 ≤ (2 * c ^ 2 - 1) / R₁ := div_nonneg hA1_nn (by linarith)
    exact Real.arccos_lt_arccos (by linarith) hlt ((div_le_one (by linarith)).mpr (by
      nlinarith only [hR₀_sq, hc_gt_half, hB₀_pos, hR₀_gt1]))
  have hη₀_pos : 0 < η₀ := by
    have h1R₀_pos : 0 < 1 / R₀ := div_pos one_pos (by linarith)
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by linarith) ((div_lt_one (by linarith)).mpr hR₀_gt1) le_rfl
  have hη_lt : η₀ < η₁ := by
    have h1R₁_pos : 0 < 1 / R₁ := div_pos one_pos (by linarith)
    exact Real.arccos_lt_arccos (by linarith)
      (one_div_lt_one_div_of_lt (by linarith) hR₁_gt_R₀)
      ((div_le_one (by linarith)).mpr hR₀_gt1.le)
  have hright_lt : α₀ + η₀ < α₁ + η₁ := add_lt_add hα_lt hη_lt
  have hα₁_le : α₁ ≤ Real.pi / 2 := by
    rw [← Real.arccos_zero]; exact Real.arccos_le_arccos (div_nonneg hA1_nn (by linarith))
  have hη₁_lt : η₁ < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) (div_pos one_pos (by linarith))
      ((div_le_one (by linarith)).mpr hR₁_gt1.le)
  have hα₁_gt_η₁ : η₁ < α₁ := by
    have hlt : (2 * c ^ 2 - 1) / R₁ < 1 / R₁ :=
      div_lt_div_of_pos_right (by nlinarith only [hc_gt_half, hc_lt1]) (by linarith)
    exact Real.arccos_lt_arccos (by linarith [div_nonneg hA1_nn (by linarith : 0 ≤ R₁)]) hlt
      ((div_le_one (by linarith)).mpr hR₁_gt1.le)
  rcases hcase with hg1 | hW
  · refine Finset.card_le_card fun q hq ↦ ?_
    obtain ⟨hqI, hqf⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqk, hqr⟩ := Finset.mem_Icc.mp hqI
    refine Finset.mem_filter.mpr ⟨hqI, ?_⟩
    have hq_f := (hf_iff q (Nat.cast_nonneg _) (by exact_mod_cast (show q ≤ r by omega))).mp hqf
    have h1_g := (hg_iff 1 (by norm_num) (by exact_mod_cast (show 1 ≤ r by omega))).mp (by
      simpa [g] using hg1)
    rw [hg_iff q (Nat.cast_nonneg _) (by exact_mod_cast (show q ≤ r by omega))]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    constructor <;> nlinarith only [hq_f.1, hq_f.2, h1_g.1, hright_lt, hq1, hθ_pos]
  · set C₀ := (Finset.Icc 1 (r - 1)).filter fun q : ℕ ↦ f q ≤ -1
    by_cases hC₀ : C₀.Nonempty
    · set a₀ := C₀.min' hC₀; set b₀ := C₀.max' hC₀
      have ha₀_mem : a₀ ∈ C₀ := Finset.min'_mem C₀ hC₀
      have hb₀_mem : b₀ ∈ C₀ := Finset.max'_mem C₀ hC₀
      have ha₀1 : 1 ≤ a₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₀_mem).1).1
      have hb₀r : b₀ ≤ r - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb₀_mem).1).2
      have hab₀ : a₀ ≤ b₀ := Finset.min'_le C₀ b₀ hb₀_mem
      have hL₀ : α₀ - η₀ ≤ (a₀ : ℝ) * θ :=
        ((hf_iff a₀ (Nat.cast_nonneg _) (by exact_mod_cast (show a₀ ≤ r by omega))).mp
          (Finset.mem_filter.mp ha₀_mem).2).1
      have hU₀ : (b₀ : ℝ) * θ ≤ α₀ + η₀ :=
        ((hf_iff b₀ (Nat.cast_nonneg _) (by exact_mod_cast (show b₀ ≤ r by omega))).mp
          (Finset.mem_filter.mp hb₀_mem).2).2
      set a₁ : ℕ := Nat.ceil ((α₁ - η₁) / θ); set b₁ : ℕ := Nat.floor ((α₁ + η₁) / θ)
      have hb₁_lt : b₁ ≤ r - 1 := by
        have hlt : (α₁ + η₁) / θ < r := by
          rw [div_lt_iff₀ hθ_pos]
          have : (r : ℝ) * θ = Real.pi := by simp [θ, mul_div_cancel₀ _ hr_pos.ne']
          linarith
        have hfl : (b₁ : ℝ) < r :=
          lt_of_le_of_lt (Nat.floor_le (div_nonneg (by linarith) hθ_pos.le)) hlt
        have : b₁ < r := by exact_mod_cast hfl
        omega
      have hb₀_le_b₁ : b₀ ≤ b₁ := Nat.le_floor (by rw [le_div_iff₀ hθ_pos]; linarith)
      have hcard_le : b₀ + a₁ ≤ b₁ + a₀ := by
        have h1 : ((b₀ : ℝ) - (a₀ : ℝ)) * θ ≤ 2 * η₀ := by linarith
        have h2 : (a₁ : ℝ) < (α₁ - η₁) / θ + 1 :=
          Nat.ceil_lt_add_one (div_nonneg (by linarith) hθ_pos.le)
        have h3 : (α₁ + η₁) / θ - 1 < (b₁ : ℝ) := by
          have := Nat.lt_floor_add_one ((α₁ + η₁) / θ); linarith
        have h4 : ((b₀ : ℝ) - (a₀ : ℝ)) < ((b₁ : ℝ) - (a₁ : ℝ)) + 1 := by
          have h5 : (b₀ : ℝ) - (a₀ : ℝ) ≤ 2 * η₀ / θ := (le_div_iff₀ hθ_pos).mpr h1
          have h6 : 2 * η₁ / θ - 2 < (b₁ : ℝ) - (a₁ : ℝ) := by
            have : (α₁ + η₁) / θ - (α₁ - η₁) / θ = 2 * η₁ / θ := by ring
            linarith
          have h7 : 1 ≤ (2 * η₁ - 2 * η₀) / θ := (one_le_div hθ_pos).mpr (by linarith)
          have h8 : 2 * η₁ / θ - 2 * η₀ / θ = (2 * η₁ - 2 * η₀) / θ := by ring
          linarith
        have h5 : (b₀ : ℤ) + (a₁ : ℤ) < (b₁ : ℤ) + (a₀ : ℤ) + 1 := by
          have : ((b₀ : ℝ) + (a₁ : ℝ)) < ((b₁ : ℝ) + (a₀ : ℝ)) + 1 := by linarith
          exact_mod_cast this
        omega
      have hLHS : ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦ f q ≤ -1) ⊆
          (Finset.Icc k_w b₀).filter fun q ↦ a₀ ≤ q := fun q hq ↦ by
        obtain ⟨hqI, hqf⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqk, hqr⟩ := Finset.mem_Icc.mp hqI
        have hqC₀ : q ∈ C₀ := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hqr⟩, hqf⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hqk, Finset.le_max' C₀ q hqC₀⟩, Finset.min'_le C₀ q hqC₀⟩
      have hRHS : ((Finset.Icc k_w b₁).filter fun q ↦ a₁ ≤ q) ⊆
          (Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦ g q ≤ -1 := fun q hq ↦ by
        obtain ⟨hqI, hqa₁⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqk, hqb₁⟩ := Finset.mem_Icc.mp hqI
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqk, le_trans hqb₁ hb₁_lt⟩, ?_⟩
        rw [hg_iff q (Nat.cast_nonneg _) (by exact_mod_cast (show q ≤ r by omega))]
        have hlo : α₁ - η₁ ≤ (a₁ : ℝ) * θ := (div_le_iff₀ hθ_pos).mp (Nat.le_ceil _)
        have hhi : (b₁ : ℝ) * θ ≤ α₁ + η₁ :=
          (le_div_iff₀ hθ_pos).mp (Nat.floor_le (div_nonneg (by linarith) hθ_pos.le))
        have hq_lo : (a₁ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqa₁
        have hq_hi : (q : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hqb₁
        constructor <;> nlinarith only [hlo, hhi, hq_lo, hq_hi, hθ_pos]
      exact (Finset.card_le_card hLHS).trans
        ((int_interval_upper_tail_card_le hb₀_le_b₁ hcard_le hab₀).trans (Finset.card_le_card hRHS))
    · have hempty : ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦ f q ≤ -1) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun q hq ↦ by
          obtain ⟨hqI, hqf⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqk, hqr⟩ := Finset.mem_Icc.mp hqI
          exact hC₀ ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hqr⟩, hqf⟩⟩
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _

/-- 1D trigonometric interval cardinality comparison for even-order dihedral
reflections (`4 ≤ m` even, `3 ≤ r`), comparing the count of `q ∈ [k_w, r - 1]`
with `B(τ_q, α_i) ≤ -1` against `B(τ_q, s_i α_j) ≤ -1`. -/
theorem dihedral_interval_card_le {m r : ℕ} (hm4 : 4 ≤ m) (heven : Even m) (hr3 : 3 ≤ r)
    {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi)
    (hM : (m = 4 → Real.pi / (r : ℝ) + φ ≤ 7 * Real.pi / 10) ∧
          (m = 6 → Real.pi / (r : ℝ) + φ ≤ 3 * Real.pi / 4) ∧
          (8 ≤ m → Real.pi / (r : ℝ) + φ ≤ 5 * Real.pi / 6))
    (hB_gt : Real.sin (Real.pi / (m : ℝ)) <
      (Real.cos φ + Real.cos (Real.pi / (m : ℝ)) * Real.cos (Real.pi / (r : ℝ))) /
        Real.sin (Real.pi / (r : ℝ)))
    {k_w : ℕ} (hk1 : 1 ≤ k_w) :
    let ψ := Real.pi / (m : ℝ)
    let θ := Real.pi / (r : ℝ)
    let c := Real.cos ψ
    let B₀ := (Real.cos φ + c * Real.cos θ) / Real.sin θ
    ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
        -(c * Real.cos ((q : ℝ) * θ) + B₀ * Real.sin ((q : ℝ) * θ)) ≤ -1).card ≤
      ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
        -((2 * c ^ 2 - 1) * Real.cos ((q : ℝ) * θ) +
          2 * c * B₀ * Real.sin ((q : ℝ) * θ)) ≤ -1).card := by
  intro ψ θ c B₀
  set s := Real.sin ψ; set t := Real.sin θ
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hψ_pos : 0 < ψ := div_pos Real.pi_pos hm_pos
  have hψ_le : ψ ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm4)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hr_pos
  have hθ_le : θ ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hr3)
  have ht_pos : 0 < t := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have ht_le : t ≤ Real.sqrt 3 / 2 := by
    simpa [Real.sin_pi_div_three] using
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ_le
  have hcosθ_ge : 1 / 2 ≤ Real.cos θ := by
    simpa [Real.cos_pi_div_three] using
      Real.strictAntiOn_cos.antitoneOn ⟨hθ_pos.le, by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_le
  have hcosθ_lb : 1 - 2 / 3 * t ^ 2 ≤ Real.cos θ := by
    nlinarith only [Real.sin_sq_add_cos_sq θ, hcosθ_ge]
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith [Real.pi_pos])
  have hc_ge : Real.sqrt 2 / 2 ≤ c := by
    simpa [Real.cos_pi_div_four] using
      Real.strictAntiOn_cos.antitoneOn ⟨hψ_pos.le, by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hψ_le
  have hc_lt1 : c < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hψ_pos.le, by linarith⟩ hψ_pos
  have hcs : c ^ 2 + s ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq ψ]
  have hsq2_lb : (1.414 : ℝ) < Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hsq2_ub : Real.sqrt 2 < 1.415 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hsq3_ub : Real.sqrt 3 < 1.733 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have ht_bd : t < 0.87 := by linarith
  have hc_gt_half : 1 / 2 < c := by linarith
  by_cases hg1 : -((2 * c ^ 2 - 1) * Real.cos θ + 2 * c * B₀ * t) ≤ -1
  · exact dihedral_interval_card_le_of_g1_or_width hr3 hk1 hc_ge hc_lt1 hs_pos hcs hB_gt
      (Or.inl hg1)
  push Not at hg1
  set v : ℝ := B₀ * t
  have hg1_val : (2 * c ^ 2 - 1) * Real.cos θ + 2 * c * v < 1 := by
    have : 2 * c * B₀ * t = 2 * c * v := by simp only [v]; ring
    linarith
  have hv_eq : v = Real.cos φ + c * Real.cos θ := by
    simp only [v, B₀, t]; exact div_mul_cancel₀ _ ht_pos.ne'
  have hv_sq : v ^ 2 = B₀ ^ 2 * Real.sin θ ^ 2 := by simp only [v, t]; ring
  have hB_v : s ^ 2 * t ^ 2 ≤ v ^ 2 := by
    have : s ^ 2 < B₀ ^ 2 := by nlinarith only [hs_pos, hB_gt]
    nlinarith only [this, sq_pos_of_pos ht_pos, hv_sq]
  have hof_poly :
      (B₀ ^ 2 * Real.sin θ ^ 2 + c ^ 2 * Real.sin θ ^ 2) *
          (4 * c ^ 2 * (B₀ ^ 2 * Real.sin θ ^ 2) + (2 * c ^ 2 - 1) ^ 2 * Real.sin θ ^ 2) ≤
        (2 * c - 1) ^ 2 * (2 * (1 + Real.cos θ)) *
          (B₀ ^ 2 * Real.sin θ ^ 2 - s ^ 2 * Real.sin θ ^ 2) → _ :=
    fun hp ↦ dihedral_interval_card_le_of_g1_or_width hr3 hk1 hc_ge hc_lt1 hs_pos hcs hB_gt
      (Or.inr (width_diff_ge_of_poly hc_gt_half hc_lt1 hs_pos hcs hB_gt hθ_pos hθ_le hp))
  rcases (show m = 4 ∨ m = 6 ∨ 8 ≤ m by obtain ⟨k, hk⟩ := heven; omega) with rfl | rfl | hm8
  · have hc4 : c = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hc4_sq : c ^ 2 = 1 / 2 := by rw [hc4, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs4_sq : s ^ 2 = 1 / 2 := by linarith
    have hM4 : θ + φ ≤ 7 * Real.pi / 10 := hM.1 rfl
    have hcos_φ_lb : Real.cos (7 * Real.pi / 10 - θ) ≤ Real.cos φ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hφ0.le, hφpi.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hcos7 : Real.cos (7 * Real.pi / 10) = -Real.sin (Real.pi / 5) := by
      rw [show (7 : ℝ) * Real.pi / 10 = Real.pi / 5 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    have hsin7 : Real.sin (7 * Real.pi / 10) = Real.cos (Real.pi / 5) := by
      rw [show (7 : ℝ) * Real.pi / 10 = Real.pi / 5 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    have hsq5_lb : (2.236 : ℝ) < Real.sqrt 5 := by
      nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
    have hcos5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
    have hsin5_ub : Real.sin (Real.pi / 5) < 0.588 := by
      have hpos5 : 0 < Real.sin (Real.pi / 5) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      nlinarith only [Real.sin_sq_add_cos_sq (Real.pi / 5), hpos5, hcos5, hsq5_lb]
    have hv_lb : 0.119 * Real.cos θ + 0.809 * t ≤ v := by
      have hsub := Real.cos_sub (7 * Real.pi / 10) θ
      rw [hcos7, hsin7] at hsub
      nlinarith only [hv_eq, hcos_φ_lb, hsub, hc4, hsq2_lb, hsin5_ub, hcos5, hsq5_lb,
        hcosθ_ge, ht_pos]
    have h0 : 2 * c ^ 2 - 1 = 0 := by linarith
    have h2c : 2 * c = Real.sqrt 2 := by rw [hc4]; ring
    have hv_ub : v < Real.sqrt 2 / 2 := by
      have h1 : Real.sqrt 2 * v < 1 := by rw [h0, h2c] at hg1_val; linarith
      nlinarith only [h1, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    by_cases hv38 : 0.38 ≤ v
    · have hsh := m4_shift_card_le hr3 hk1 hφ0 hφpi (by rwa [← hc4]) hv_lb hv38 hv_ub
      have hL : ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
            -(c * Real.cos ((q : ℝ) * θ) + B₀ * Real.sin ((q : ℝ) * θ)) ≤ -1) =
          (Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
            -(Real.sqrt 2 / 2 * Real.cos ((q : ℝ) * θ) + B₀ * Real.sin ((q : ℝ) * θ)) ≤ -1 := by
        ext q; simp only [Finset.mem_filter, hc4]
      have hR : ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
            -((2 * c ^ 2 - 1) * Real.cos ((q : ℝ) * θ) +
              2 * c * B₀ * Real.sin ((q : ℝ) * θ)) ≤ -1) =
          (Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
            -(Real.sqrt 2 * B₀ * Real.sin ((q : ℝ) * θ)) ≤ -1 := by
        ext q; simp only [Finset.mem_filter, h0, h2c, zero_mul, zero_add]
      rw [hL, hR]; exact hsh
    · push Not at hv38
      refine hof_poly ?_
      have h := width_poly_m4 ht_pos ht_bd hcosθ_lb (Real.sin_sq_add_cos_sq θ) (by linarith)
        hv_lb hv38 (by rwa [hs4_sq] at hB_v)
      rw [← hv_sq]
      calc (v ^ 2 + c ^ 2 * t ^ 2) * (4 * c ^ 2 * v ^ 2 + (2 * c ^ 2 - 1) ^ 2 * t ^ 2)
          = (v ^ 2 + 1 / 2 * t ^ 2) * (2 * v ^ 2) := by rw [hc4_sq]; ring
        _ ≤ (Real.sqrt 2 - 1) ^ 2 * (2 * (1 + Real.cos θ)) * (v ^ 2 - 1 / 2 * t ^ 2) := h
        _ = (2 * c - 1) ^ 2 * (2 * (1 + Real.cos θ)) * (v ^ 2 - s ^ 2 * t ^ 2) := by
            rw [hc4, hs4_sq]; ring
  · have hc6 : c = Real.sqrt 3 / 2 := Real.cos_pi_div_six
    have hc6_sq : c ^ 2 = 3 / 4 := by rw [hc6, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs6_sq : s ^ 2 = 1 / 4 := by linarith
    have hM6 : θ + φ ≤ 3 * Real.pi / 4 := hM.2.1 rfl
    have hcos_φ_lb : Real.cos (3 * Real.pi / 4 - θ) ≤ Real.cos φ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hφ0.le, hφpi.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hcos34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show (3 : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
    have hsin34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show (3 : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    have hsq3_lb : (1.732 : ℝ) < Real.sqrt 3 := by
      nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have hv_lb : 0.158 * Real.cos θ + 0.707 * t ≤ v := by
      have hsub := Real.cos_sub (3 * Real.pi / 4) θ
      rw [hcos34, hsin34] at hsub
      nlinarith only [hv_eq, hcos_φ_lb, hsub, hc6, hsq3_lb, hsq2_lb, hsq2_ub, hcosθ_ge, ht_pos]
    have hv_ub_eq : Real.sqrt 3 * v < 1 - 1 / 2 * Real.cos θ := by
      have h1 : 2 * c ^ 2 - 1 = 1 / 2 := by linarith
      have h2 : 2 * c = Real.sqrt 3 := by rw [hc6]; ring
      rw [h1, h2] at hg1_val; linarith
    refine hof_poly ?_
    have h := width_poly_m6 ht_pos ht_bd hcosθ_lb (Real.cos_le_one θ) hv_lb hv_ub_eq
      (by rwa [hs6_sq] at hB_v)
    rw [← hv_sq]
    calc (v ^ 2 + c ^ 2 * t ^ 2) * (4 * c ^ 2 * v ^ 2 + (2 * c ^ 2 - 1) ^ 2 * t ^ 2)
        = (v ^ 2 + 3 / 4 * t ^ 2) * (3 * v ^ 2 + 1 / 4 * t ^ 2) := by rw [hc6_sq]; ring
      _ ≤ (Real.sqrt 3 - 1) ^ 2 * (2 * (1 + Real.cos θ)) * (v ^ 2 - 1 / 4 * t ^ 2) := h
      _ = (2 * c - 1) ^ 2 * (2 * (1 + Real.cos θ)) * (v ^ 2 - s ^ 2 * t ^ 2) := by
          rw [hc6, hs6_sq]; ring
  · have hψ_le8 : ψ ≤ Real.pi / 8 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm8)
    have hc8 : Real.cos (Real.pi / 8) ≤ c :=
      Real.strictAntiOn_cos.antitoneOn ⟨hψ_pos.le, by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hψ_le8
    have hc_ge923 : 0.923 ≤ c := by
      rw [Real.cos_pi_div_eight] at hc8
      have hsq : (1.846 : ℝ) ≤ Real.sqrt (2 + Real.sqrt 2) := by
        nlinarith only [hsq2_lb, Real.sq_sqrt (show (0 : ℝ) ≤ 2 + Real.sqrt 2 by positivity),
          Real.sqrt_nonneg (2 + Real.sqrt 2)]
      linarith
    have hM8 : θ + φ ≤ 5 * Real.pi / 6 := hM.2.2 hm8
    have hcos_φ_lb : Real.cos (5 * Real.pi / 6 - θ) ≤ Real.cos φ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hφ0.le, hφpi.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hcos56 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
      rw [show (5 : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_six]
    have hsin56 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
      rw [show (5 : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
    have hv_lb : (c - Real.sqrt 3 / 2) * Real.cos θ + 1 / 2 * t ≤ v := by
      have hsub := Real.cos_sub (5 * Real.pi / 6) θ
      rw [hcos56, hsin56] at hsub; linarith
    refine hof_poly ?_
    rw [← hv_sq]
    exact width_poly_m8 hc_ge923 hc_lt1 hcs ht_pos ht_bd hcosθ_lb (by linarith) hv_lb hg1_val hB_v

end AnalyticHelpers

end CoxeterSystem
