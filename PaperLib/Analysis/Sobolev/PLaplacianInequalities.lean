module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.ChainRule
public import TauCeti.Analysis.Sobolev.W1p.Truncation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Vector `p`-Laplacian Inequalities and Sobolev Truncation Gradient Identities

This module establishes quantitative monotonicity and local Lipschitz growth inequalities for
the vector `p`-Laplace nonlinearity `ξ ↦ ‖ξ‖ ^ (p - 2) • ξ` in the superquadratic regime `2 ≤ p`
on any real inner product space `E`, together with pointwise almost-everywhere and Bochner
integral gradient inner-product identities for positive and negative truncations in
`TauCeti.W1p` and `TauCeti.W1p0`.

## Main declarations

* `InnerProductSpace.pLaplace_strong_monotone_sharp_ineq`,
  `InnerProductSpace.pLaplace_strong_monotone_ineq`: superquadratic strong `p`-monotonicity
  inequalities `(2 : ℝ) ^ (2 - p) * ‖ξ - ζ‖ ^ p ≤ ⟪‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ, ξ - ζ⟫_ℝ`
  (with sharp constant `2 ^ (2 - p)`) and `(2 : ℝ) ^ (1 - p) * ‖ξ - ζ‖ ^ p ≤ ...` for `2 ≤ p`.
* `InnerProductSpace.norm_pLaplace_sub_le_max`, `InnerProductSpace.norm_pLaplace_sub_le`:
  local Lipschitz growth bounds `‖‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ‖ ≤
  (p - 1) * (max ‖ξ‖ ‖ζ‖) ^ (p - 2) * ‖ξ - ζ‖` and
  `‖‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ‖ ≤ (p - 1) * (‖ξ‖ + ‖ζ‖) ^ (p - 2) * ‖ξ - ζ‖`
  for `2 ≤ p`.
* `InnerProductSpace.pLaplace_strong_monotone_sharp_at_antipodal_basis`,
  `InnerProductSpace.pLaplace_strong_monotone_two_eq`,
  `InnerProductSpace.norm_pLaplace_sub_two_eq`,
  `InnerProductSpace.norm_pLaplace_sub_sharp_at_basis_zero`: sharpness and `p = 2` reduction
  witnesses on `EuclideanSpace ℝ (Fin 2)` and general real inner product spaces.
* `TauCeti.W1p.ae_inner_gradient_posPart`, `TauCeti.W1p.ae_inner_gradient_negPart`,
  `TauCeti.W1p.ae_inner_gradient_neg_negPart`, `TauCeti.W1p.ae_inner_gradient_posPart_negPart`:
  almost-everywhere quadratic gradient inner-product and orthogonality identities for `u⁺` and
  `u⁻` in `W^{1,p}(Ω, μ)`.
* `TauCeti.W1p.ae_rpow_mul_inner_gradient_posPart`,
  `TauCeti.W1p.ae_rpow_mul_inner_gradient_negPart`,
  `TauCeti.W1p.ae_rpow_mul_inner_gradient_neg_negPart`,
  `TauCeti.W1p.ae_norm_gradient_rpow_eq_add`: almost-everywhere `r`-homogeneous weighted
  gradient inner-product identities and gradient norm splitting for `2 ≤ r`.
* `TauCeti.W1p.integral_inner_gradient_posPart`, `TauCeti.W1p.integral_inner_gradient_negPart`,
  `TauCeti.W1p.integral_mul_inner_gradient_posPart`,
  `TauCeti.W1p.integral_mul_inner_gradient_negPart`,
  `TauCeti.W1p.integral_mul_inner_gradient_neg_negPart`,
  `TauCeti.W1p.integrable_norm_gradient_rpow_posPart`,
  `TauCeti.W1p.integrable_norm_gradient_rpow_negPart`,
  `TauCeti.W1p.integral_norm_gradient_rpow_eq_add`: Bochner integral truncation identities and
  integrability over `Ω` for `W^{1,p}(Ω, μ)`.
* `TauCeti.W1p0.posPart`, `TauCeti.W1p0.negPart`, `TauCeti.W1p0.posPart_sub_negPart`,
  `TauCeti.W1p0.ae_inner_gradient_posPart`, `TauCeti.W1p0.ae_inner_gradient_negPart`,
  `TauCeti.W1p0.ae_rpow_mul_inner_gradient_posPart`,
  `TauCeti.W1p0.ae_rpow_mul_inner_gradient_negPart`,
  `TauCeti.W1p0.integral_mul_inner_gradient_posPart`,
  `TauCeti.W1p0.integral_mul_inner_gradient_negPart`,
  `TauCeti.W1p0.integral_mul_inner_gradient_neg_negPart`: bundled zero-trace truncation
  operators and gradient inner-product identities on `W_0^{1,p}(Ω, μ)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Vector `p`-Laplacian Monotonicity and Local Lipschitz Inequalities (`2 ≤ p`) -/

namespace InnerProductSpace

section ScalarHelpers

private lemma rpow_sub_rpow_le_of_one_le {r q : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq : 1 ≤ q) :
    (1 - r) ^ q ≤ 1 - r ^ q := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [Real.zero_rpow (zero_lt_one.trans_le hq).ne']
  · rcases eq_or_lt_of_le hr1 with rfl | hr_lt
    · simp [Real.zero_rpow (zero_lt_one.trans_le hq).ne']
    · have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
      have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ q) := convexOn_rpow hq
      have h1 : (1 - r) ^ q ≤ (1 - r) * (1 : ℝ) ^ q + r * (0 : ℝ) ^ q := by
        have h := hconv.2 (show (1 : ℝ) ∈ Ici 0 by norm_num) (show (0 : ℝ) ∈ Ici 0 by norm_num)
          h1r.le hr0 (by ring)
        simpa [smul_eq_mul] using h
      have h2 : r ^ q ≤ r * (1 : ℝ) ^ q + (1 - r) * (0 : ℝ) ^ q := by
        have h := hconv.2 (show (1 : ℝ) ∈ Ici 0 by norm_num) (show (0 : ℝ) ∈ Ici 0 by norm_num)
          hr0 h1r.le (by ring)
        simpa [smul_eq_mul] using h
      simp only [Real.one_rpow, mul_one, Real.zero_rpow (zero_lt_one.trans_le hq).ne',
        mul_zero, add_zero] at h1 h2
      linarith

private lemma endpoint_pos_ineq {q r : ℝ} (hq : 0 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 : ℝ) ^ (-q) * (1 - r) ^ (q + 2) ≤ (1 - r) * (1 - r ^ (q + 1)) := by
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt
  · simp [Real.zero_rpow (by linarith : q + 2 ≠ 0)]
  · have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have hsplit : (1 - r) ^ (q + 2) = (1 - r) * (1 - r) ^ (q + 1) := by
      rw [← Real.rpow_one_add' h1r_pos.le (by linarith : 1 + (q + 1) ≠ 0)]
      congr 1; ring
    have h2q : (2 : ℝ) ^ (-q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr hq)
    rw [hsplit, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-q)) (1 - r), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h1r_pos.le
    calc (2 : ℝ) ^ (-q) * (1 - r) ^ (q + 1)
        ≤ 1 * (1 - r) ^ (q + 1) :=
          mul_le_mul_of_nonneg_right h2q (Real.rpow_nonneg h1r_pos.le _)
      _ ≤ 1 - r ^ (q + 1) := by
          simpa using rpow_sub_rpow_le_of_one_le hr0 hr1 (by linarith : (1 : ℝ) ≤ q + 1)

private lemma endpoint_neg_ineq {q r : ℝ} (hq : 0 ≤ q) (hr0 : 0 ≤ r) :
    (2 : ℝ) ^ (-q) * (1 + r) ^ (q + 2) ≤ (1 + r) * (1 + r ^ (q + 1)) := by
  have h1r_pos : 0 < 1 + r := by linarith
  have hsplit : (1 + r) ^ (q + 2) = (1 + r) * (1 + r) ^ (q + 1) := by
    rw [← Real.rpow_one_add' h1r_pos.le (by linarith : 1 + (q + 1) ≠ 0)]
    congr 1; ring
  rw [hsplit, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-q)) (1 + r), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h1r_pos.le
  have hhalf_nonneg : 0 ≤ (1 + r) / 2 := by linarith
  have h2_rewrite : (2 : ℝ) ^ (-q) * (1 + r) ^ (q + 1) = 2 * ((1 + r) / 2) ^ (q + 1) := by
    rw [Real.div_rpow h1r_pos.le zero_le_two,
      show q + 1 = 1 + q by ring, Real.rpow_add zero_lt_two, Real.rpow_one,
      Real.rpow_neg zero_le_two]
    field_simp
  rw [h2_rewrite]
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (q + 1)) :=
    convexOn_rpow (by linarith : (1 : ℝ) ≤ q + 1)
  have hmid : ((1 + r) / 2) ^ (q + 1) ≤ (1 + r ^ (q + 1)) / 2 := by
    have h := hconv.2 (show (1 : ℝ) ∈ Ici 0 by norm_num) (show r ∈ Ici 0 from hr0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have havg : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • r = (1 + r) / 2 := by
      simp only [smul_eq_mul]; ring
    rw [havg] at h
    simp only [smul_eq_mul, Real.one_rpow] at h
    linarith
  linarith

private lemma unit_ball_chord_ineq {q r c : ℝ} (hq : 0 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hc_lo : -r ≤ c) (hc_hi : c ≤ r) :
    (2 : ℝ) ^ (-q) * (1 + r ^ 2 - 2 * c) ^ ((q + 2) / 2) ≤ 1 + r ^ (q + 2) - c * (1 + r ^ q) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hc0 : c = 0 := by linarith
    subst hc0
    have h2q : (2 : ℝ) ^ (-q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr hq)
    rcases eq_or_lt_of_le hq with rfl | hq_pos
    · norm_num
    · simp [Real.zero_rpow (by linarith : q + 2 ≠ 0), Real.zero_rpow hq_pos.ne', h2q]
  · set t : ℝ := (r - c) / (2 * r)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ ((q + 2) / 2)) :=
      convexOn_rpow (by linarith : (1 : ℝ) ≤ (q + 2) / 2)
    have harg : t * (1 + r) ^ 2 + (1 - t) * (1 - r) ^ 2 = 1 + r ^ 2 - 2 * c := by
      dsimp [t]; field_simp; ring
    have hjensen : (1 + r ^ 2 - 2 * c) ^ ((q + 2) / 2) ≤
        t * (1 + r) ^ (q + 2) + (1 - t) * (1 - r) ^ (q + 2) := by
      have h := hconv.2 (show (1 + r) ^ 2 ∈ Ici 0 from sq_nonneg _)
        (show (1 - r) ^ 2 ∈ Ici 0 from sq_nonneg _) ht0 h1t0 (by ring)
      simp only [smul_eq_mul] at h
      rw [harg] at h
      have hp1 : ((1 + r) ^ 2) ^ ((q + 2) / 2) = (1 + r) ^ (q + 2) := by
        rw [← Real.rpow_natCast (1 + r) 2, ← Real.rpow_mul (by linarith)]
        congr 1; push_cast; ring
      have hp2 : ((1 - r) ^ 2) ^ ((q + 2) / 2) = (1 - r) ^ (q + 2) := by
        rw [← Real.rpow_natCast (1 - r) 2, ← Real.rpow_mul (by linarith)]
        congr 1; push_cast; ring
      rwa [hp1, hp2] at h
    have hrhs_split : 1 + r ^ (q + 2) - c * (1 + r ^ q) =
        t * ((1 + r) * (1 + r ^ (q + 1))) + (1 - t) * ((1 - r) * (1 - r ^ (q + 1))) := by
      have hrq1 : r ^ (q + 1) = r ^ q * r := Real.rpow_add_one hr_pos.ne' q
      have hrq2 : r ^ (q + 2) = r ^ q * r ^ 2 := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]; congr 1
      rw [hrq1, hrq2]
      dsimp [t]; field_simp; ring
    calc (2 : ℝ) ^ (-q) * (1 + r ^ 2 - 2 * c) ^ ((q + 2) / 2)
        ≤ (2 : ℝ) ^ (-q) * (t * (1 + r) ^ (q + 2) + (1 - t) * (1 - r) ^ (q + 2)) :=
          mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg zero_le_two _)
      _ = t * ((2 : ℝ) ^ (-q) * (1 + r) ^ (q + 2)) +
            (1 - t) * ((2 : ℝ) ^ (-q) * (1 - r) ^ (q + 2)) := by ring
      _ ≤ t * ((1 + r) * (1 + r ^ (q + 1))) + (1 - t) * ((1 - r) * (1 - r ^ (q + 1))) :=
          add_le_add (mul_le_mul_of_nonneg_left (endpoint_neg_ineq hq hr0) ht0)
            (mul_le_mul_of_nonneg_left (endpoint_pos_ineq hq hr0 hr1) h1t0)
      _ = 1 + r ^ (q + 2) - c * (1 + r ^ q) := hrhs_split.symm

end ScalarHelpers

section VectorInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma pLaplace_strong_monotone_sharp_of_norm_le {p : ℝ} (hp : 2 ≤ p) {ξ ζ : E}
    (hnorm : ‖ζ‖ ≤ ‖ξ‖) :
    (2 : ℝ) ^ (2 - p) * ‖ξ - ζ‖ ^ p ≤
      ⟪‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ, ξ - ζ⟫_ℝ := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  rcases eq_or_lt_of_le (norm_nonneg ξ) with hξ0 | hξ_pos
  · have hξ : ξ = 0 := norm_eq_zero.mp hξ0.symm
    have hζ : ζ = 0 := norm_eq_zero.mp (le_antisymm (hnorm.trans hξ0.symm.le) (norm_nonneg ζ))
    simp [hξ, hζ, Real.zero_rpow hp0.ne']
  · set M : ℝ := ‖ξ‖
    set r : ℝ := ‖ζ‖ / M
    set u : E := M⁻¹ • ξ
    set v : E := M⁻¹ • ζ
    have hr0 : 0 ≤ r := div_nonneg (norm_nonneg ζ) hξ_pos.le
    have hr1 : r ≤ 1 := (div_le_one hξ_pos).mpr hnorm
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le), inv_mul_cancel₀ hξ_pos.ne']
    have hv_norm : ‖v‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le), inv_mul_eq_div]
    set c : ℝ := ⟪u, v⟫_ℝ
    have hc_abs : |c| ≤ r := by
      simpa [hu_norm, hv_norm] using abs_real_inner_le_norm u v
    have hc_lo : -r ≤ c := (abs_le.mp hc_abs).1
    have hc_hi : c ≤ r := (abs_le.mp hc_abs).2
    have hξ_eq : ξ = M • u := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
    have hζ_eq : ζ = M • v := by
      dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
    have hdiff_norm : ‖ξ - ζ‖ ^ p = M ^ p * (1 + r ^ 2 - 2 * c) ^ (p / 2) := by
      have hsub : ξ - ζ = M • (u - v) := by rw [hξ_eq, hζ_eq, smul_sub]
      have hsq : ‖u - v‖ ^ 2 = 1 + r ^ 2 - 2 * c := by
        rw [norm_sub_sq_real, hu_norm, hv_norm]; dsimp [c]; ring
      have hsq_rpow : (‖u - v‖ ^ 2) ^ (p / 2) = (1 + r ^ 2 - 2 * c) ^ (p / 2) := by rw [hsq]
      rw [hsub, norm_smul, Real.norm_of_nonneg hξ_pos.le,
        Real.mul_rpow hξ_pos.le (norm_nonneg _), ← hsq_rpow,
        ← Real.rpow_natCast ‖u - v‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      exact congrArg (fun s : ℝ ↦ M ^ p * ‖u - v‖ ^ s) (by push_cast; ring)
    have hinner_eq : ⟪‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ, ξ - ζ⟫_ℝ =
        M ^ p * (1 + r ^ p - c * (1 + r ^ (p - 2))) := by
      have hζ_pow : ‖ζ‖ ^ (p - 2) = M ^ (p - 2) * r ^ (p - 2) := by
        have hζM : ‖ζ‖ = M * r := by dsimp [r]; rw [mul_div_cancel₀ _ hξ_pos.ne']
        rw [hζM, Real.mul_rpow hξ_pos.le hr0]
      have hM1 : M ^ (p - 2) * M = M ^ (p - 1) := by
        rw [← Real.rpow_add_one hξ_pos.ne' (p - 2)]; congr 1; ring
      have hvec : ‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ =
          M ^ (p - 1) • (u - r ^ (p - 2) • v) := by
        have h1 : ‖ξ‖ ^ (p - 2) • ξ = M ^ (p - 1) • u := by
          calc ‖ξ‖ ^ (p - 2) • ξ = M ^ (p - 2) • (M • u) := by nth_rw 2 [hξ_eq]
            _ = (M ^ (p - 2) * M) • u := by rw [smul_smul]
            _ = M ^ (p - 1) • u := by rw [hM1]
        have h2 : ‖ζ‖ ^ (p - 2) • ζ = (M ^ (p - 1) * r ^ (p - 2)) • v := by
          calc ‖ζ‖ ^ (p - 2) • ζ = (M ^ (p - 2) * r ^ (p - 2)) • (M • v) := by rw [hζ_pow, hζ_eq]
            _ = ((M ^ (p - 2) * M) * r ^ (p - 2)) • v := by rw [smul_smul]; congr 1; ring
            _ = (M ^ (p - 1) * r ^ (p - 2)) • v := by rw [hM1]
        rw [h1, h2, ← smul_smul, ← smul_sub]
      have hsub : ξ - ζ = M • (u - v) := by rw [hξ_eq, hζ_eq, smul_sub]
      have hMp : M ^ (p - 1) * M = M ^ p := by
        rw [← Real.rpow_add_one hξ_pos.ne' (p - 1)]; congr 1; ring
      have hrp : r ^ (p - 2) * r ^ 2 = r ^ p := by
        rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
        · rw [← hr_zero, Real.zero_rpow hp0.ne']; ring
        · rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]; congr 1; push_cast; ring
      have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
      have hvv : ⟪v, v⟫_ℝ = r ^ 2 := by rw [real_inner_self_eq_norm_sq, hv_norm]
      have hvu : ⟪v, u⟫_ℝ = c := real_inner_comm u v
      have hinner_uv : ⟪u - r ^ (p - 2) • v, u - v⟫_ℝ =
          1 + r ^ p - c * (1 + r ^ (p - 2)) := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left (x := v) (y := u) (r ^ (p - 2)),
          real_inner_smul_left (x := v) (y := v) (r ^ (p - 2)),
          huu, hvv, hvu]
        dsimp [c]
        calc 1 - ⟪u, v⟫_ℝ - (r ^ (p - 2) * ⟪u, v⟫_ℝ - r ^ (p - 2) * r ^ 2)
            = 1 + r ^ (p - 2) * r ^ 2 - ⟪u, v⟫_ℝ * (1 + r ^ (p - 2)) := by ring
          _ = 1 + r ^ p - ⟪u, v⟫_ℝ * (1 + r ^ (p - 2)) := by rw [hrp]
      rw [hvec, hsub, real_inner_smul_left, real_inner_smul_right, hinner_uv, ← mul_assoc, hMp]
    rw [hdiff_norm, hinner_eq, ← mul_assoc, mul_comm ((2 : ℝ) ^ (2 - p)) (M ^ p), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hξ_pos.le _)
    have h1d := unit_ball_chord_ineq (sub_nonneg.mpr hp) hr0 hr1 hc_lo hc_hi
    have hq2 : p - 2 + 2 = p := by ring
    have hnegq : -(p - 2) = 2 - p := by ring
    rwa [hq2, hnegq] at h1d

/-- **Sharp superquadratic strong `p`-monotonicity inequality (`2 ≤ p`).** On any real inner
product space `E`, for every `p ≥ 2` and all `ξ, ζ : E`,
`2 ^ (2 - p) * ‖ξ - ζ‖ ^ p ≤ ⟪‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ, ξ - ζ⟫_ℝ`. -/
theorem pLaplace_strong_monotone_sharp_ineq {p : ℝ} (hp : 2 ≤ p) (ξ ζ : E) :
    (2 : ℝ) ^ (2 - p) * ‖ξ - ζ‖ ^ p ≤
      ⟪‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ, ξ - ζ⟫_ℝ := by
  rcases le_total ‖ζ‖ ‖ξ‖ with hle | hge
  · exact pLaplace_strong_monotone_sharp_of_norm_le hp hle
  · have hswap : ⟪‖ζ‖ ^ (p - 2) • ζ - ‖ξ‖ ^ (p - 2) • ξ, ζ - ξ⟫_ℝ =
        ⟪‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ, ξ - ζ⟫_ℝ := by
      rw [← neg_sub (‖ξ‖ ^ (p - 2) • ξ), ← neg_sub ξ ζ, inner_neg_left, inner_neg_right, neg_neg]
    rw [← norm_sub_rev ζ ξ, ← hswap]
    exact pLaplace_strong_monotone_sharp_of_norm_le hp hge

/-- **Superquadratic strong `p`-monotonicity inequality (`2 ≤ p`).** On any real inner product
space `E`, for every `p ≥ 2` and all `ξ, ζ : E`,
`2 ^ (1 - p) * ‖ξ - ζ‖ ^ p ≤ ⟪‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ, ξ - ζ⟫_ℝ`. -/
theorem pLaplace_strong_monotone_ineq {p : ℝ} (hp : 2 ≤ p) (ξ ζ : E) :
    (2 : ℝ) ^ (1 - p) * ‖ξ - ζ‖ ^ p ≤
      ⟪‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ, ξ - ζ⟫_ℝ := by
  have hconst : (2 : ℝ) ^ (1 - p) ≤ (2 : ℝ) ^ (2 - p) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  exact (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (norm_nonneg _) _)).trans
    (pLaplace_strong_monotone_sharp_ineq hp ξ ζ)

private lemma rpow_sub_rpow_mul_le_of_le {q a b : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b ^ q - a ^ q) * a ≤ q * b ^ q * (b - a) := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp
  · rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp
    · have hb_pos : 0 < b := ha.trans_lt hab_lt
      have hcont : ContinuousOn (fun s : ℝ ↦ s ^ q) (Icc a b) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hq).continuousOn
      have hderiv : ∀ s ∈ Ioo a b, HasDerivAt (fun s : ℝ ↦ s ^ q) (q * s ^ (q - 1)) s := fun s hs ↦
        Real.hasDerivAt_rpow_const (x := s) (p := q) (Or.inl (ha.trans_lt hs.1).ne')
      obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope _ _ hab_lt hcont hderiv
      have hc_pos : 0 < c := ha.trans_lt hac
      rw [eq_div_iff (sub_pos.mpr hab_lt).ne'] at hc
      have hca_le : c ^ (q - 1) * a ≤ b ^ q := by
        rcases le_total 1 q with hq1 | hq1
        · have hc_pow : c ^ (q - 1) ≤ b ^ (q - 1) :=
            Real.rpow_le_rpow hc_pos.le hcb.le (sub_nonneg.mpr hq1)
          have hb_pow : b ^ (q - 1) * b = b ^ q := by
            rw [← Real.rpow_add_one hb_pos.ne' (q - 1)]; congr 1; ring
          calc c ^ (q - 1) * a
              ≤ b ^ (q - 1) * b :=
                mul_le_mul hc_pow hab ha (Real.rpow_nonneg hb_pos.le _)
            _ = b ^ q := hb_pow
        · have hc_pow : c ^ (q - 1) * c = c ^ q := by
            rw [← Real.rpow_add_one hc_pos.ne' (q - 1)]; congr 1; ring
          calc c ^ (q - 1) * a
              ≤ c ^ (q - 1) * c :=
                mul_le_mul_of_nonneg_left hac.le (Real.rpow_nonneg hc_pos.le _)
            _ = c ^ q := hc_pow
            _ ≤ b ^ q := Real.rpow_le_rpow hc_pos.le hcb.le hq
      calc (b ^ q - a ^ q) * a
          = q * (c ^ (q - 1) * a) * (b - a) := by rw [← hc]; ring
        _ ≤ q * b ^ q * (b - a) := by
          gcongr

private lemma norm_pLaplace_sub_le_max_of_norm_le {p : ℝ} (hp : 2 ≤ p) {ξ ζ : E}
    (hnorm : ‖ζ‖ ≤ ‖ξ‖) :
    ‖‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ‖ ≤
      (p - 1) * (max ‖ξ‖ ‖ζ‖) ^ (p - 2) * ‖ξ - ζ‖ := by
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hdecomp : ‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ =
      ‖ξ‖ ^ (p - 2) • (ξ - ζ) + (‖ξ‖ ^ (p - 2) - ‖ζ‖ ^ (p - 2)) • ζ := by
    rw [smul_sub, sub_smul]; abel
  have hpow_le : ‖ζ‖ ^ (p - 2) ≤ ‖ξ‖ ^ (p - 2) := Real.rpow_le_rpow (norm_nonneg ζ) hnorm hp2
  have hdiff_bound : (‖ξ‖ ^ (p - 2) - ‖ζ‖ ^ (p - 2)) * ‖ζ‖ ≤
      (p - 2) * ‖ξ‖ ^ (p - 2) * ‖ξ - ζ‖ :=
    (rpow_sub_rpow_mul_le_of_le hp2 (norm_nonneg ζ) hnorm).trans
      (mul_le_mul_of_nonneg_left (norm_sub_norm_le ξ ζ) (by positivity))
  calc ‖‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ‖
      ≤ ‖‖ξ‖ ^ (p - 2) • (ξ - ζ)‖ + ‖(‖ξ‖ ^ (p - 2) - ‖ζ‖ ^ (p - 2)) • ζ‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ = ‖ξ‖ ^ (p - 2) * ‖ξ - ζ‖ + (‖ξ‖ ^ (p - 2) - ‖ζ‖ ^ (p - 2)) * ‖ζ‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _),
          Real.norm_of_nonneg (sub_nonneg.mpr hpow_le)]
    _ ≤ ‖ξ‖ ^ (p - 2) * ‖ξ - ζ‖ + (p - 2) * ‖ξ‖ ^ (p - 2) * ‖ξ - ζ‖ := by gcongr
    _ = (p - 1) * (max ‖ξ‖ ‖ζ‖) ^ (p - 2) * ‖ξ - ζ‖ := by
        rw [max_eq_left hnorm]; ring

/-- **Sharp local Lipschitz growth bound (`2 ≤ p`) with maximum norm.** On any real inner product
space `E`, for every `p ≥ 2` and all `ξ, ζ : E`,
`‖‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ‖ ≤ (p - 1) * (max ‖ξ‖ ‖ζ‖) ^ (p - 2) * ‖ξ - ζ‖`. -/
theorem norm_pLaplace_sub_le_max {p : ℝ} (hp : 2 ≤ p) (ξ ζ : E) :
    ‖‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ‖ ≤
      (p - 1) * (max ‖ξ‖ ‖ζ‖) ^ (p - 2) * ‖ξ - ζ‖ := by
  rcases le_total ‖ζ‖ ‖ξ‖ with hle | hge
  · exact norm_pLaplace_sub_le_max_of_norm_le hp hle
  · rw [norm_sub_rev (‖ξ‖ ^ (p - 2) • ξ), max_comm, norm_sub_rev ξ ζ]
    exact norm_pLaplace_sub_le_max_of_norm_le hp hge

/-- **Local Lipschitz growth bound (`2 ≤ p`).** On any real inner product space `E`, for every
`p ≥ 2` and all `ξ, ζ : E`,
`‖‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ‖ ≤ (p - 1) * (‖ξ‖ + ‖ζ‖) ^ (p - 2) * ‖ξ - ζ‖`. -/
theorem norm_pLaplace_sub_le {p : ℝ} (hp : 2 ≤ p) (ξ ζ : E) :
    ‖‖ξ‖ ^ (p - 2) • ξ - ‖ζ‖ ^ (p - 2) • ζ‖ ≤
      (p - 1) * (‖ξ‖ + ‖ζ‖) ^ (p - 2) * ‖ξ - ζ‖ := by
  have hmax : (max ‖ξ‖ ‖ζ‖) ^ (p - 2) ≤ (‖ξ‖ + ‖ζ‖) ^ (p - 2) :=
    Real.rpow_le_rpow (le_max_of_le_left (norm_nonneg ξ))
      (max_le (le_add_of_nonneg_right (norm_nonneg ζ)) (le_add_of_nonneg_left (norm_nonneg ξ)))
      (sub_nonneg.mpr hp)
  exact (norm_pLaplace_sub_le_max hp ξ ζ).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax (by linarith)) (norm_nonneg _)

/-! ### 2. Sharpness and Quadratic Reduction Witnesses -/

/-- **Sharpness witness at antipodal unit vectors on `EuclideanSpace ℝ (Fin 2)`.** Taking
`ξ = e₀` and `ζ = -e₀` gives exact equality in `pLaplace_strong_monotone_sharp_ineq` for every
`p ≥ 2`, showing that the constant `2 ^ (2 - p)` cannot be improved. -/
theorem pLaplace_strong_monotone_sharp_at_antipodal_basis {p : ℝ} (hp : 2 ≤ p) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    ⟪‖e₀‖ ^ (p - 2) • e₀ - ‖-e₀‖ ^ (p - 2) • (-e₀), e₀ - (-e₀)⟫_ℝ =
      (2 : ℝ) ^ (2 - p) * ‖e₀ - (-e₀)‖ ^ p := by
  intro e₀
  have _ := hp
  have he_norm : ‖e₀‖ = 1 := by simp [e₀]
  have h2_norm : ‖(2 : ℝ) • e₀‖ = 2 := by
    rw [norm_smul, he_norm, Real.norm_of_nonneg zero_le_two, mul_one]
  simp only [norm_neg, he_norm, Real.one_rpow, one_smul, sub_neg_eq_add, ← two_smul ℝ e₀,
    h2_norm, real_inner_self_eq_norm_sq]
  have hpow : (2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ p = (2 : ℝ) ^ (2 : ℝ) := by
    rw [← Real.rpow_add zero_lt_two]
    congr 1; ring
  norm_num at hpow ⊢
  linarith

/-- **Exact quadratic reduction (`p = 2`) for strong monotonicity.** At `p = 2`, the vector
`p`-Laplace monotonicity pairing equals `‖ξ - ζ‖ ^ 2`, and the sharp constant `2 ^ (2 - 2)`
equals `1`. -/
theorem pLaplace_strong_monotone_two_eq (ξ ζ : E) :
    ⟪‖ξ‖ ^ ((2 : ℝ) - 2) • ξ - ‖ζ‖ ^ ((2 : ℝ) - 2) • ζ, ξ - ζ⟫_ℝ =
      (2 : ℝ) ^ ((2 : ℝ) - 2) * ‖ξ - ζ‖ ^ (2 : ℝ) := by
  simp

/-- **Exact quadratic reduction (`p = 2`) for local Lipschitz growth.** At `p = 2`, both sides of
`norm_pLaplace_sub_le` coincide with `‖ξ - ζ‖`. -/
theorem norm_pLaplace_sub_two_eq (ξ ζ : E) :
    ‖‖ξ‖ ^ ((2 : ℝ) - 2) • ξ - ‖ζ‖ ^ ((2 : ℝ) - 2) • ζ‖ =
      ((2 : ℝ) - 1) * (‖ξ‖ + ‖ζ‖) ^ ((2 : ℝ) - 2) * ‖ξ - ζ‖ := by
  simp; norm_num

/-- **Sharpness witness at `(e₀, 0)` on `EuclideanSpace ℝ (Fin 2)`.** Taking `ξ = e₀` and `ζ = 0`
yields equality in `(‖ξ‖ + ‖ζ‖) ^ (p - 2) * ‖ξ - ζ‖` for every `p : ℝ`, showing the exponent
`p - 2` on `‖ξ‖ + ‖ζ‖` cannot be reduced. -/
theorem norm_pLaplace_sub_sharp_at_basis_zero {p : ℝ} :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    ‖‖e₀‖ ^ (p - 2) • e₀ -
        ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ (p - 2) • (0 : EuclideanSpace ℝ (Fin 2))‖ =
      (‖e₀‖ + ‖(0 : EuclideanSpace ℝ (Fin 2))‖) ^ (p - 2) *
        ‖e₀ - (0 : EuclideanSpace ℝ (Fin 2))‖ := by
  intro e₀
  have he_norm : ‖e₀‖ = 1 := by simp [e₀]
  simp [he_norm]

end VectorInequalities

end InnerProductSpace

/-! ### 3. Sobolev `W^{1,p}` Positive and Negative Truncation Gradient Identities -/

namespace TauCeti.W1p

open TauCeti (W1p w1p0Submodule)

section TruncationInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Pointwise almost-everywhere inner product of `∇u` with `∇(u⁺)` equals `‖∇(u⁺)‖ ^ 2`. -/
theorem ae_inner_gradient_posPart (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ⟪W1p.gradient u x, W1p.gradient (W1p.posPart hp u) x⟫_ℝ =
        ‖W1p.gradient (W1p.posPart hp u) x‖ ^ 2 := by
  filter_upwards [W1p.gradient_posPart_ae hp u] with x hx
  rw [hx]
  by_cases hpos : 0 < W1p.value u x
  · rw [indicator_of_mem hpos, real_inner_self_eq_norm_sq]
  · rw [indicator_of_notMem hpos, inner_zero_right, norm_zero, sq, mul_zero]

/-- Pointwise almost-everywhere inner product of `∇u` with `∇(u⁻)` equals `-‖∇(u⁻)‖ ^ 2`. -/
theorem ae_inner_gradient_negPart (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ⟪W1p.gradient u x, W1p.gradient (W1p.negPart hp u) x⟫_ℝ =
        -‖W1p.gradient (W1p.negPart hp u) x‖ ^ 2 := by
  filter_upwards [W1p.gradient_negPart_ae hp u] with x hx
  rw [hx]
  by_cases hneg : W1p.value u x < 0
  · rw [indicator_of_mem hneg, inner_neg_right, norm_neg, real_inner_self_eq_norm_sq]
  · rw [indicator_of_notMem hneg, neg_zero, inner_zero_right, norm_zero, sq, mul_zero, neg_zero]

/-- Pointwise almost-everywhere inner product of `∇u` with `-∇(u⁻)` equals `‖∇(u⁻)‖ ^ 2`. -/
theorem ae_inner_gradient_neg_negPart (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ⟪W1p.gradient u x, -W1p.gradient (W1p.negPart hp u) x⟫_ℝ =
        ‖W1p.gradient (W1p.negPart hp u) x‖ ^ 2 := by
  filter_upwards [ae_inner_gradient_negPart hp u] with x hx
  rw [inner_neg_right, hx, neg_neg]

/-- Pointwise almost-everywhere orthogonality `⟪∇(u⁺), ∇(u⁻)⟫ = 0` on `Ω`. -/
theorem ae_inner_gradient_posPart_negPart (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ⟪W1p.gradient (W1p.posPart hp u) x, W1p.gradient (W1p.negPart hp u) x⟫_ℝ = 0 := by
  filter_upwards [W1p.gradient_posPart_ae hp u, W1p.gradient_negPart_ae hp u] with x hpos hneg
  rw [hpos, hneg]
  by_cases hgt : 0 < W1p.value u x
  · have hnot : x ∉ {y | W1p.value u y < 0} := by simp [hgt.le]
    rw [indicator_of_notMem hnot, neg_zero, inner_zero_right]
  · rw [indicator_of_notMem hgt, inner_zero_left]

/-- Pointwise almost-everywhere weighted `p`-Laplacian gradient pairing with `∇(u⁺)` for `2 ≤ r`:
`‖∇u‖ ^ (r - 2) * ⟪∇u, ∇(u⁺)⟫ = ‖∇(u⁺)‖ ^ r`. -/
theorem ae_rpow_mul_inner_gradient_posPart (hp : p ≠ ∞) {r : ℝ} (hr : 2 ≤ r)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖W1p.gradient u x‖ ^ (r - 2) *
        ⟪W1p.gradient u x, W1p.gradient (W1p.posPart hp u) x⟫_ℝ =
        ‖W1p.gradient (W1p.posPart hp u) x‖ ^ r := by
  have hr0 : r ≠ 0 := (zero_lt_two.trans_le hr).ne'
  filter_upwards [W1p.gradient_posPart_ae hp u] with x hx
  rw [hx]
  by_cases hpos : 0 < W1p.value u x
  · rw [indicator_of_mem hpos, real_inner_self_eq_norm_sq]
    rcases eq_or_lt_of_le (norm_nonneg (W1p.gradient u x)) with hg0 | hg_pos
    · rw [← hg0, sq, mul_zero, mul_zero, Real.zero_rpow hr0]
    · rw [← Real.rpow_natCast ‖W1p.gradient u x‖ 2, ← Real.rpow_add hg_pos]
      congr 1; push_cast; ring
  · rw [indicator_of_notMem hpos, inner_zero_right, mul_zero, norm_zero, Real.zero_rpow hr0]

/-- Pointwise almost-everywhere weighted `p`-Laplacian gradient pairing with `∇(u⁻)` for `2 ≤ r`:
`‖∇u‖ ^ (r - 2) * ⟪∇u, ∇(u⁻)⟫ = -‖∇(u⁻)‖ ^ r`. -/
theorem ae_rpow_mul_inner_gradient_negPart (hp : p ≠ ∞) {r : ℝ} (hr : 2 ≤ r)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖W1p.gradient u x‖ ^ (r - 2) *
        ⟪W1p.gradient u x, W1p.gradient (W1p.negPart hp u) x⟫_ℝ =
        -‖W1p.gradient (W1p.negPart hp u) x‖ ^ r := by
  have hr0 : r ≠ 0 := (zero_lt_two.trans_le hr).ne'
  filter_upwards [W1p.gradient_negPart_ae hp u] with x hx
  rw [hx]
  by_cases hneg : W1p.value u x < 0
  · rw [indicator_of_mem hneg, inner_neg_right, norm_neg, real_inner_self_eq_norm_sq, mul_neg]
    congr 1
    rcases eq_or_lt_of_le (norm_nonneg (W1p.gradient u x)) with hg0 | hg_pos
    · rw [← hg0, sq, mul_zero, mul_zero, Real.zero_rpow hr0]
    · rw [← Real.rpow_natCast ‖W1p.gradient u x‖ 2, ← Real.rpow_add hg_pos]
      congr 1; push_cast; ring
  · rw [indicator_of_notMem hneg, neg_zero, inner_zero_right, mul_zero, norm_zero,
      Real.zero_rpow hr0, neg_zero]

/-- Pointwise almost-everywhere weighted `p`-Laplacian gradient pairing with `-∇(u⁻)` for
`2 ≤ r`: `‖∇u‖ ^ (r - 2) * ⟪∇u, -∇(u⁻)⟫ = ‖∇(u⁻)‖ ^ r`. -/
theorem ae_rpow_mul_inner_gradient_neg_negPart (hp : p ≠ ∞) {r : ℝ} (hr : 2 ≤ r)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖W1p.gradient u x‖ ^ (r - 2) *
        ⟪W1p.gradient u x, -W1p.gradient (W1p.negPart hp u) x⟫_ℝ =
        ‖W1p.gradient (W1p.negPart hp u) x‖ ^ r := by
  filter_upwards [ae_rpow_mul_inner_gradient_negPart hp hr u] with x hx
  rw [inner_neg_right, mul_neg, hx, neg_neg]

/-- Pointwise almost-everywhere gradient norm power decomposition
`‖∇u‖ ^ r = ‖∇(u⁺)‖ ^ r + ‖∇(u⁻)‖ ^ r` for every `0 < r`. -/
theorem ae_norm_gradient_rpow_eq_add (hp : p ≠ ∞) {r : ℝ} (hr : 0 < r) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖W1p.gradient u x‖ ^ r =
        ‖W1p.gradient (W1p.posPart hp u) x‖ ^ r + ‖W1p.gradient (W1p.negPart hp u) x‖ ^ r := by
  filter_upwards [W1p.gradient_posPart_ae hp u, W1p.gradient_negPart_ae hp u,
    W1p.gradient_abs_ae hp u, W1p.norm_gradient_abs_ae hp u] with x hpos hneg habs hnorm_abs
  rw [hpos, hneg]
  rcases lt_trichotomy (W1p.value u x) 0 with hlt | heq | hgt
  · rw [indicator_of_notMem (by simpa using not_lt.mpr hlt.le), indicator_of_mem hlt,
      norm_zero, Real.zero_rpow hr.ne', zero_add, norm_neg]
  · have hg_zero : ‖W1p.gradient u x‖ = 0 := by
      rw [← hnorm_abs, habs, heq, realSign_zero, zero_smul, norm_zero]
    rw [indicator_of_notMem (by simp [heq]), indicator_of_notMem (by simp [heq]),
      neg_zero, norm_zero, hg_zero, Real.zero_rpow hr.ne', add_zero]
  · rw [indicator_of_mem hgt, indicator_of_notMem (by simpa using not_lt.mpr hgt.le),
      neg_zero, norm_zero, Real.zero_rpow hr.ne', add_zero]

/-- Bochner integral quadratic identity `∫_Ω ⟪∇u, ∇(u⁺)⟫ = ∫_Ω ‖∇(u⁺)‖ ^ 2`. -/
theorem integral_inner_gradient_posPart (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ∫ x in Omega, ⟪W1p.gradient u x, W1p.gradient (W1p.posPart hp u) x⟫_ℝ ∂mu =
      ∫ x in Omega, ‖W1p.gradient (W1p.posPart hp u) x‖ ^ 2 ∂mu :=
  integral_congr_ae (ae_inner_gradient_posPart hp u)

/-- Bochner integral quadratic identity `∫_Ω ⟪∇u, ∇(u⁻)⟫ = -∫_Ω ‖∇(u⁻)‖ ^ 2`. -/
theorem integral_inner_gradient_negPart (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ∫ x in Omega, ⟪W1p.gradient u x, W1p.gradient (W1p.negPart hp u) x⟫_ℝ ∂mu =
      -∫ x in Omega, ‖W1p.gradient (W1p.negPart hp u) x‖ ^ 2 ∂mu := by
  rw [integral_congr_ae (ae_inner_gradient_negPart hp u), integral_neg]

/-- Weighted `p`-Laplacian Bochner integral identity
`∫_Ω ‖∇u‖ ^ (r - 2) * ⟪∇u, ∇(u⁺)⟫ = ∫_Ω ‖∇(u⁺)‖ ^ r` for `2 ≤ r`. -/
theorem integral_mul_inner_gradient_posPart (hp : p ≠ ∞) {r : ℝ} (hr : 2 ≤ r)
    (u : W1p mu Omega p) :
    ∫ x in Omega,
        ‖W1p.gradient u x‖ ^ (r - 2) *
          ⟪W1p.gradient u x, W1p.gradient (W1p.posPart hp u) x⟫_ℝ ∂mu =
      ∫ x in Omega, ‖W1p.gradient (W1p.posPart hp u) x‖ ^ r ∂mu :=
  integral_congr_ae (ae_rpow_mul_inner_gradient_posPart hp hr u)

/-- Weighted `p`-Laplacian Bochner integral identity
`∫_Ω ‖∇u‖ ^ (r - 2) * ⟪∇u, ∇(u⁻)⟫ = -∫_Ω ‖∇(u⁻)‖ ^ r` for `2 ≤ r`. -/
theorem integral_mul_inner_gradient_negPart (hp : p ≠ ∞) {r : ℝ} (hr : 2 ≤ r)
    (u : W1p mu Omega p) :
    ∫ x in Omega,
        ‖W1p.gradient u x‖ ^ (r - 2) *
          ⟪W1p.gradient u x, W1p.gradient (W1p.negPart hp u) x⟫_ℝ ∂mu =
      -∫ x in Omega, ‖W1p.gradient (W1p.negPart hp u) x‖ ^ r ∂mu := by
  rw [integral_congr_ae (ae_rpow_mul_inner_gradient_negPart hp hr u), integral_neg]

/-- Weighted `p`-Laplacian Bochner integral identity with `-u⁻`
`∫_Ω ‖∇u‖ ^ (r - 2) * ⟪∇u, -∇(u⁻)⟫ = ∫_Ω ‖∇(u⁻)‖ ^ r` for `2 ≤ r`. -/
theorem integral_mul_inner_gradient_neg_negPart (hp : p ≠ ∞) {r : ℝ} (hr : 2 ≤ r)
    (u : W1p mu Omega p) :
    ∫ x in Omega,
        ‖W1p.gradient u x‖ ^ (r - 2) *
          ⟪W1p.gradient u x, -W1p.gradient (W1p.negPart hp u) x⟫_ℝ ∂mu =
      ∫ x in Omega, ‖W1p.gradient (W1p.negPart hp u) x‖ ^ r ∂mu :=
  integral_congr_ae (ae_rpow_mul_inner_gradient_neg_negPart hp hr u)

/-- Integrability of `‖∇(u⁺)‖ ^ r` on `(Ω, μ)` when `u ∈ W^{1,r}(Ω, μ)` (`1 ≤ r < ∞`). -/
theorem integrable_norm_gradient_rpow_posPart {r : ℝ} (hr : 1 ≤ r)
    [Fact (1 ≤ ENNReal.ofReal r)] (u : W1p mu Omega (ENNReal.ofReal r)) :
    Integrable (fun x ↦ ‖W1p.gradient (W1p.posPart ENNReal.ofReal_ne_top u) x‖ ^ r)
      (mu.restrict Omega) := by
  have hr_eq : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal (zero_le_one.trans hr)
  simpa [hr_eq] using
    (Lp.memLp (W1p.gradient (W1p.posPart ENNReal.ofReal_ne_top u))).integrable_norm_rpow
      (by simp [zero_lt_one.trans_le hr]) ENNReal.ofReal_ne_top

/-- Integrability of `‖∇(u⁻)‖ ^ r` on `(Ω, μ)` when `u ∈ W^{1,r}(Ω, μ)` (`1 ≤ r < ∞`). -/
theorem integrable_norm_gradient_rpow_negPart {r : ℝ} (hr : 1 ≤ r)
    [Fact (1 ≤ ENNReal.ofReal r)] (u : W1p mu Omega (ENNReal.ofReal r)) :
    Integrable (fun x ↦ ‖W1p.gradient (W1p.negPart ENNReal.ofReal_ne_top u) x‖ ^ r)
      (mu.restrict Omega) := by
  have hr_eq : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal (zero_le_one.trans hr)
  simpa [hr_eq] using
    (Lp.memLp (W1p.gradient (W1p.negPart ENNReal.ofReal_ne_top u))).integrable_norm_rpow
      (by simp [zero_lt_one.trans_le hr]) ENNReal.ofReal_ne_top

/-- Additivity of the `r`-Dirichlet energy under positive/negative truncation in `W^{1,r}(Ω, μ)`:
`∫_Ω ‖∇u‖ ^ r = ∫_Ω ‖∇(u⁺)‖ ^ r + ∫_Ω ‖∇(u⁻)‖ ^ r` for `1 ≤ r < ∞`. -/
theorem integral_norm_gradient_rpow_eq_add {r : ℝ} (hr : 1 ≤ r)
    [Fact (1 ≤ ENNReal.ofReal r)] (u : W1p mu Omega (ENNReal.ofReal r)) :
    ∫ x in Omega, ‖W1p.gradient u x‖ ^ r ∂mu =
      (∫ x in Omega, ‖W1p.gradient (W1p.posPart ENNReal.ofReal_ne_top u) x‖ ^ r ∂mu) +
        (∫ x in Omega, ‖W1p.gradient (W1p.negPart ENNReal.ofReal_ne_top u) x‖ ^ r ∂mu) := by
  rw [integral_congr_ae (ae_norm_gradient_rpow_eq_add ENNReal.ofReal_ne_top
      (zero_lt_one.trans_le hr) u),
    integral_add (integrable_norm_gradient_rpow_posPart hr u)
      (integrable_norm_gradient_rpow_negPart hr u)]

end TruncationInner

end TauCeti.W1p

/-! ### 4. Zero-Trace Sobolev `W_0^{1,p}` Truncation Operators and Identities -/

namespace TauCeti.W1p0

open TauCeti (W1p W1p0 w1p0Submodule)

section ZeroTraceTruncation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The negative-part operator `u⁻ = (-u)⁺` on the zero-trace Sobolev space `W_0^{1,p}(Ω, μ)`. -/
@[expose] def negPart (hp : p ≠ ∞) (u : W1p0 mu Omega p) : W1p0 mu Omega p :=
  ⟨W1p.negPart hp (u : W1p mu Omega p), W1p.negPart_mem_w1p0Submodule hp u.2⟩

/-- Coercion of `W1p0.negPart hp u` to `W1p mu Omega p` is `W1p.negPart hp u`. -/
@[simp] theorem coe_negPart (hp : p ≠ ∞) (u : W1p0 mu Omega p) :
    ((W1p0.negPart hp u : W1p0 mu Omega p) : W1p mu Omega p) =
      W1p.negPart hp (u : W1p mu Omega p) := rfl

/-- Jordan decomposition `u⁺ - u⁻ = u` in `W_0^{1,p}(Ω, μ)`. -/
theorem posPart_sub_negPart (hp : p ≠ ∞) (u : W1p0 mu Omega p) :
    W1p0.posPart hp u - W1p0.negPart hp u = u :=
  Subtype.ext (by
    rw [AddSubgroupClass.coe_sub, coe_posPart, coe_negPart]
    exact W1p.posPart_sub_negPart hp (u : W1p mu Omega p))

/-- Pointwise almost-everywhere quadratic gradient inner product with `∇(u⁺)` for
`u ∈ W_0^{1,p}(Ω, μ)`. -/
theorem ae_inner_gradient_posPart (hp : p ≠ ∞) (u : W1p0 mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ⟪W1p.gradient (u : W1p mu Omega p) x,
          W1p.gradient ((W1p0.posPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x⟫_ℝ =
        ‖W1p.gradient ((W1p0.posPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x‖ ^ 2 := by
  rw [coe_posPart]
  exact W1p.ae_inner_gradient_posPart hp (u : W1p mu Omega p)

/-- Pointwise almost-everywhere quadratic gradient inner product with `∇(u⁻)` for
`u ∈ W_0^{1,p}(Ω, μ)`. -/
theorem ae_inner_gradient_negPart (hp : p ≠ ∞) (u : W1p0 mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ⟪W1p.gradient (u : W1p mu Omega p) x,
          W1p.gradient ((W1p0.negPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x⟫_ℝ =
        -‖W1p.gradient ((W1p0.negPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x‖ ^ 2 :=
  W1p.ae_inner_gradient_negPart hp (u : W1p mu Omega p)

/-- Pointwise almost-everywhere `r`-homogeneous weighted gradient inner product with `∇(u⁺)` for
`u ∈ W_0^{1,p}(Ω, μ)` and `2 ≤ r`. -/
theorem ae_rpow_mul_inner_gradient_posPart (hp : p ≠ ∞) {r : ℝ} (hr : 2 ≤ r)
    (u : W1p0 mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖W1p.gradient (u : W1p mu Omega p) x‖ ^ (r - 2) *
        ⟪W1p.gradient (u : W1p mu Omega p) x,
          W1p.gradient ((W1p0.posPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x⟫_ℝ =
        ‖W1p.gradient ((W1p0.posPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x‖ ^ r := by
  rw [coe_posPart]
  exact W1p.ae_rpow_mul_inner_gradient_posPart hp hr (u : W1p mu Omega p)

/-- Pointwise almost-everywhere `r`-homogeneous weighted gradient inner product with `∇(u⁻)` for
`u ∈ W_0^{1,p}(Ω, μ)` and `2 ≤ r`. -/
theorem ae_rpow_mul_inner_gradient_negPart (hp : p ≠ ∞) {r : ℝ} (hr : 2 ≤ r)
    (u : W1p0 mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖W1p.gradient (u : W1p mu Omega p) x‖ ^ (r - 2) *
        ⟪W1p.gradient (u : W1p mu Omega p) x,
          W1p.gradient ((W1p0.negPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x⟫_ℝ =
        -‖W1p.gradient ((W1p0.negPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x‖ ^ r :=
  W1p.ae_rpow_mul_inner_gradient_negPart hp hr (u : W1p mu Omega p)

/-- Weighted `p`-Laplacian Bochner integral identity with `u⁺` for `u ∈ W_0^{1,p}(Ω, μ)`
(`2 ≤ r`). -/
theorem integral_mul_inner_gradient_posPart (hp : p ≠ ∞) {r : ℝ} (hr : 2 ≤ r)
    (u : W1p0 mu Omega p) :
    ∫ x in Omega,
        ‖W1p.gradient (u : W1p mu Omega p) x‖ ^ (r - 2) *
          ⟪W1p.gradient (u : W1p mu Omega p) x,
            W1p.gradient ((W1p0.posPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x⟫_ℝ ∂mu =
      ∫ x in Omega,
        ‖W1p.gradient ((W1p0.posPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x‖ ^ r ∂mu := by
  rw [coe_posPart]
  exact W1p.integral_mul_inner_gradient_posPart hp hr (u : W1p mu Omega p)

/-- Weighted `p`-Laplacian Bochner integral identity with `u⁻` for `u ∈ W_0^{1,p}(Ω, μ)`
(`2 ≤ r`). -/
theorem integral_mul_inner_gradient_negPart (hp : p ≠ ∞) {r : ℝ} (hr : 2 ≤ r)
    (u : W1p0 mu Omega p) :
    ∫ x in Omega,
        ‖W1p.gradient (u : W1p mu Omega p) x‖ ^ (r - 2) *
          ⟪W1p.gradient (u : W1p mu Omega p) x,
            W1p.gradient ((W1p0.negPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x⟫_ℝ ∂mu =
      -∫ x in Omega,
        ‖W1p.gradient ((W1p0.negPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x‖ ^ r ∂mu :=
  W1p.integral_mul_inner_gradient_negPart hp hr (u : W1p mu Omega p)

/-- Weighted `p`-Laplacian Bochner integral identity with `-u⁻` for `u ∈ W_0^{1,p}(Ω, μ)`
(`2 ≤ r`). -/
theorem integral_mul_inner_gradient_neg_negPart (hp : p ≠ ∞) {r : ℝ} (hr : 2 ≤ r)
    (u : W1p0 mu Omega p) :
    ∫ x in Omega,
        ‖W1p.gradient (u : W1p mu Omega p) x‖ ^ (r - 2) *
          ⟪W1p.gradient (u : W1p mu Omega p) x,
            -W1p.gradient ((W1p0.negPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x⟫_ℝ ∂mu =
      ∫ x in Omega,
        ‖W1p.gradient ((W1p0.negPart hp u : W1p0 mu Omega p) : W1p mu Omega p) x‖ ^ r ∂mu :=
  W1p.integral_mul_inner_gradient_neg_negPart hp hr (u : W1p mu Omega p)

end ZeroTraceTruncation

end TauCeti.W1p0

end
