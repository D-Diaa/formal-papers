/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Radial Vector Shrinkage, Proximal Optimality, and Firm Nonexpansiveness

This module develops the single-vector radial shrinkage operator
`PaperLib.Optimization.radialShrinkage θ v = max (1 - θ / ‖v‖) 0 • v` on arbitrary real inner
product spaces `H` (matching `max (‖v‖ - θ) 0 / ‖v‖ • v`), proves exact quadratic strong-convexity
gaps and unique global optimality for `PaperLib.Optimization.radialProxObj lam v d =`
`‖d‖ + (lam / 2) * ‖d - v‖ ^ 2` at threshold `θ = 1 / lam`, establishes firm nonexpansiveness and
`1`-Lipschitz continuity, bridges to `Real.softThreshold` on `ℝ` and
`Optimization.blockSoftThreshold` on `PiLp 2`, and supplies a sharpness counterexample showing that
replacing the threshold `1 / lam` by `lam / 2` fails to minimize `radialProxObj lam v`.

## Main definitions

- `PaperLib.Optimization.radialShrinkage`: single-vector radial shrinkage (isotropic
  soft-thresholding) `S_θ(v) = max (1 - θ / ‖v‖) 0 • v` on a real inner product space `H`.
- `PaperLib.Optimization.radialProxObj`: the radial proximal objective
  `d ↦ ‖d‖ + (lam / 2) * ‖d - v‖ ^ 2` on `H`.

## Main results

- `PaperLib.Optimization.radialShrinkage_eq_zero_of_norm_le`,
  `PaperLib.Optimization.radialShrinkage_of_lt_norm`,
  `PaperLib.Optimization.radialShrinkage_eq_max_sub_div_smul`,
  `PaperLib.Optimization.real_radialShrinkage_eq_softThreshold`: deadzone, active-cone,
  difference-quotient, and scalar soft-thresholding identities.
- `PaperLib.Optimization.radialProx_gap_radialShrinkage`,
  `PaperLib.Optimization.isMinOn_radialProxObj_iff_eq_radialShrinkage`,
  `PaperLib.Optimization.isMin_radialProxObj_iff_eq_radialShrinkage`: strong-convexity proximal gap
  and exact global minimizer characterization.
- `PaperLib.Optimization.blockSoftThreshold_apply_eq_radialShrinkage`,
  `PaperLib.Optimization.isMinOn_sum_radialProxObj_iff_eq_blockSoftThreshold`: coordinatewise
  agreement with `Optimization.blockSoftThreshold` and product-space proximal optimality.
- `PaperLib.Optimization.radialShrinkage_firmly_nonexpansive`,
  `PaperLib.Optimization.norm_radialShrinkage_sub_le`,
  `PaperLib.Optimization.lipschitzWith_radialShrinkage`: firm nonexpansiveness and `1`-Lipschitz
  continuity.
- `PaperLib.Optimization.exists_not_isMinOn_half_lam_shrinkage`: threshold sharpness counterexample
  for `lam / 2`.

## References

- Amir Beck, *First-Order Methods in Optimization*, Society for Industrial and Applied Mathematics,
  2017. DOI: `10.1137/1.9781611974997`
- Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017.
  DOI: `10.1007/978-3-319-48311-5`
- Tom Goldstein and Stanley Osher, *The Split Bregman Method for L1-Regularized Problems*, SIAM
  Journal on Imaging Sciences (2009). DOI: `10.1137/080725891`
- Neal Parikh and Stephen Boyd, *Proximal Algorithms*, Foundations and Trends in Optimization
  (2014). DOI: `10.1561/2400000003`
-/

public section

open Set Optimization
open scoped NNReal InnerProductSpace

namespace PaperLib.Optimization

section RadialShrinkage

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Radial vector shrinkage (isotropic soft-thresholding) `S_θ(v) = max (1 - θ / ‖v‖) 0 • v`
on a real inner product space `H`, returning `0` when `‖v‖ ≤ θ` or `v = 0`. -/
noncomputable def radialShrinkage (θ : ℝ) (v : H) : H :=
  max (1 - θ / ‖v‖) 0 • v

/-- Definitional unfolding of `PaperLib.Optimization.radialShrinkage`. -/
theorem radialShrinkage_def (θ : ℝ) (v : H) :
    radialShrinkage θ v = max (1 - θ / ‖v‖) 0 • v := by
  rfl

/-- At threshold `0`, radial shrinkage is the identity on `H`. -/
@[simp, grind =]
theorem radialShrinkage_zero_thresh (v : H) : radialShrinkage 0 v = v := by
  simp [radialShrinkage_def]

/-- Radial shrinkage maps `0` to `0` for every threshold `θ`. -/
@[simp, grind =]
theorem radialShrinkage_zero_vec (θ : ℝ) : radialShrinkage θ (0 : H) = 0 := by
  simp [radialShrinkage_def]

/-- Deadzone property of `radialShrinkage`: if `‖v‖ ≤ θ`, then `radialShrinkage θ v = 0`. -/
theorem radialShrinkage_eq_zero_of_norm_le {θ : ℝ} {v : H} (hv : ‖v‖ ≤ θ) :
    radialShrinkage θ v = 0 := by
  rw [radialShrinkage_def]
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hdiv : 1 ≤ θ / ‖v‖ := (one_le_div (norm_pos_iff.mpr hv0)).mpr hv
    rw [max_eq_right (by linarith), zero_smul]

/-- Active-cone formula for `radialShrinkage`: if `0 < ‖v‖` and `θ < ‖v‖`, then
`radialShrinkage θ v = (1 - θ / ‖v‖) • v`. -/
theorem radialShrinkage_of_lt_norm {θ : ℝ} {v : H} (hθ : θ < ‖v‖) (hv : 0 < ‖v‖) :
    radialShrinkage θ v = (1 - θ / ‖v‖) • v := by
  rw [radialShrinkage_def, max_eq_left]
  linarith [(div_lt_one hv).mpr hθ]

/-- Equivalent difference-quotient formula
`radialShrinkage θ v = (max (‖v‖ - θ) 0 / ‖v‖) • v` for any `θ : ℝ` and `v : H`. -/
theorem radialShrinkage_eq_max_sub_div_smul (θ : ℝ) (v : H) :
    radialShrinkage θ v = (max (‖v‖ - θ) 0 / ‖v‖) • v := by
  rw [radialShrinkage_def]
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    congr 1
    rcases le_or_gt ‖v‖ θ with hle | hgt
    · have hsub : 1 - θ / ‖v‖ ≤ 0 := by
        have : 1 ≤ θ / ‖v‖ := (one_le_div hpos).mpr hle
        linarith
      rw [max_eq_right hsub, max_eq_right (by linarith), zero_div]
    · have hsub : 0 ≤ 1 - θ / ‖v‖ := by
        have : θ / ‖v‖ < 1 := (div_lt_one hpos).mpr hgt
        linarith
      rw [max_eq_left hsub, max_eq_left (by linarith)]
      field_simp [hpos.ne']

/-- On `ℝ`, `radialShrinkage θ x` reduces to scalar `Real.softThreshold θ x` for `0 ≤ θ`. -/
theorem real_radialShrinkage_eq_softThreshold {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    radialShrinkage θ x = Real.softThreshold θ x := by
  rcases le_or_gt |x| θ with hle | hgt
  · rw [radialShrinkage_eq_zero_of_norm_le (by simpa [Real.norm_eq_abs] using hle),
      (Real.softThreshold_eq_zero_iff hθ).mpr hle]
  · have hpos : 0 < |x| := hθ.trans_lt hgt
    rw [radialShrinkage_of_lt_norm (by simpa [Real.norm_eq_abs] using hgt)
      (by simpa [Real.norm_eq_abs] using hpos), smul_eq_mul, Real.norm_eq_abs]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hxle : x ≤ -θ := by rw [abs_of_neg hx] at hgt; linarith
      rw [Real.softThreshold_of_le_neg hθ hxle, abs_of_neg hx]
      field_simp [hx.ne]
      ring
    · simp at hpos
    · have hxge : θ ≤ x := by rw [abs_of_pos hx] at hgt; linarith
      rw [Real.softThreshold_of_ge hθ hxge, abs_of_pos hx]
      field_simp [hx.ne']

/-- The radial proximal objective `d ↦ ‖d‖ + (lam / 2) * ‖d - v‖ ^ 2` on `H`. -/
noncomputable def radialProxObj (lam : ℝ) (v d : H) : ℝ :=
  ‖d‖ + (lam / 2) * ‖d - v‖ ^ 2

omit [InnerProductSpace ℝ H] in
/-- Definitional unfolding of `PaperLib.Optimization.radialProxObj`. -/
theorem radialProxObj_def (lam : ℝ) (v d : H) :
    radialProxObj lam v d = ‖d‖ + (lam / 2) * ‖d - v‖ ^ 2 := by
  rfl

omit [InnerProductSpace ℝ H] in
/-- At `lam = 0`, `radialProxObj 0 v d = ‖d‖`. -/
@[simp, grind =]
theorem radialProxObj_zero_left (v d : H) : radialProxObj 0 v d = ‖d‖ := by
  simp [radialProxObj_def]

omit [InnerProductSpace ℝ H] in
/-- Evaluating `radialProxObj` at the anchor `v` gives `‖v‖`. -/
@[simp, grind =]
theorem radialProxObj_self (lam : ℝ) (v : H) : radialProxObj lam v v = ‖v‖ := by
  simp [radialProxObj_def]

private lemma subgrad_ineq_radialShrinkage {θ : ℝ} (hθ : 0 ≤ θ) (v d : H) :
    inner ℝ (v - radialShrinkage θ v) (d - radialShrinkage θ v) ≤
      θ * (‖d‖ - ‖radialShrinkage θ v‖) := by
  let p : H := radialShrinkage θ v
  change inner ℝ (v - p) (d - p) ≤ θ * (‖d‖ - ‖p‖)
  rcases le_or_gt ‖v‖ θ with hle | hgt
  · have hp : p = 0 := radialShrinkage_eq_zero_of_norm_le hle
    rw [hp, sub_zero, sub_zero, norm_zero, sub_zero]
    calc
      inner ℝ v d ≤ ‖v‖ * ‖d‖ := real_inner_le_norm v d
      _ ≤ θ * ‖d‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg d)
  · have hpos : 0 < ‖v‖ := hθ.trans_lt hgt
    have hp : p = (1 - θ / ‖v‖) • v := radialShrinkage_of_lt_norm hgt hpos
    have hpos_scale : 0 < 1 - θ / ‖v‖ := sub_pos.mpr ((div_lt_one hpos).mpr hgt)
    have hp_norm : ‖p‖ = (1 - θ / ‖v‖) * ‖v‖ := by
      rw [hp, norm_smul, Real.norm_of_nonneg hpos_scale.le]
    have hdiff : v - p = (θ / ‖v‖) • v := by
      rw [hp, sub_smul, one_smul]
      abel
    have hinner_p : inner ℝ (v - p) p = θ * ‖p‖ := by
      rw [hp_norm, hdiff, hp, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    have hinner_d : inner ℝ (v - p) d ≤ θ * ‖d‖ := by
      rw [hdiff, real_inner_smul_left]
      calc
        (θ / ‖v‖) * inner ℝ v d ≤ (θ / ‖v‖) * (‖v‖ * ‖d‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm v d) (div_nonneg hθ hpos.le)
        _ = θ * ‖d‖ := by field_simp [hpos.ne']
    rw [inner_sub_right]
    linarith

/-- **Strong-convexity proximal gap for radial shrinkage**: for `0 < lam` and all `v, d : H`,
`radialProxObj lam v (radialShrinkage (1 / lam) v) +`
`(lam / 2) * ‖d - radialShrinkage (1 / lam) v‖ ^ 2 ≤ radialProxObj lam v d`. -/
theorem radialProx_gap_radialShrinkage {lam : ℝ} (hlam : 0 < lam) (v d : H) :
    radialProxObj lam v (radialShrinkage (1 / lam) v) +
        (lam / 2) * ‖d - radialShrinkage (1 / lam) v‖ ^ 2 ≤
      radialProxObj lam v d := by
  let p : H := radialShrinkage (1 / lam) v
  change radialProxObj lam v p + (lam / 2) * ‖d - p‖ ^ 2 ≤ radialProxObj lam v d
  have hsub := subgrad_ineq_radialShrinkage (one_div_nonneg.mpr hlam.le) v d
  change inner ℝ (v - p) (d - p) ≤ (1 / lam) * (‖d‖ - ‖p‖) at hsub
  have hmul : lam * inner ℝ (v - p) (d - p) ≤ ‖d‖ - ‖p‖ := by
    have hle := mul_le_mul_of_nonneg_left hsub hlam.le
    rwa [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at hle
  have hid : ‖d - v‖ ^ 2 = ‖d - p‖ ^ 2 + ‖p - v‖ ^ 2 - 2 * inner ℝ (v - p) (d - p) := by
    rw [show d - v = (d - p) - (v - p) by abel, norm_sub_sq_real, real_inner_comm (d - p) (v - p),
      norm_sub_rev p v]
    ring
  rw [radialProxObj_def, radialProxObj_def, hid]
  linarith

/-- **Exact unconstrained minimizer characterization (via `IsMinOn`)**: for `0 < lam`,
`d` globally minimizes `radialProxObj lam v` on `Set.univ` if and only if
`d = radialShrinkage (1 / lam) v`. -/
theorem isMinOn_radialProxObj_iff_eq_radialShrinkage {lam : ℝ} (hlam : 0 < lam) (v d : H) :
    IsMinOn (radialProxObj lam v) Set.univ d ↔ d = radialShrinkage (1 / lam) v := by
  let p : H := radialShrinkage (1 / lam) v
  change IsMinOn (radialProxObj lam v) Set.univ d ↔ d = p
  constructor
  · intro hmin
    have hle : radialProxObj lam v d ≤ radialProxObj lam v p := hmin (Set.mem_univ p)
    have hgap := radialProx_gap_radialShrinkage hlam v d
    change radialProxObj lam v p + (lam / 2) * ‖d - p‖ ^ 2 ≤ radialProxObj lam v d at hgap
    have hsq : ‖d - p‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) (half_pos hlam)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · rintro rfl u _
    have hnn : 0 ≤ (lam / 2) * ‖u - p‖ ^ 2 := by positivity
    change radialProxObj lam v p ≤ radialProxObj lam v u
    have hgap := radialProx_gap_radialShrinkage hlam v u
    change radialProxObj lam v p + (lam / 2) * ‖u - p‖ ^ 2 ≤ radialProxObj lam v u at hgap
    linarith

/-- **Exact unconstrained minimizer characterization (global inequality)**: for `0 < lam`,
`(∀ u, radialProxObj lam v d ≤ radialProxObj lam v u) ↔ d = radialShrinkage (1 / lam) v`. -/
theorem isMin_radialProxObj_iff_eq_radialShrinkage {lam : ℝ} (hlam : 0 < lam) (v d : H) :
    (∀ u, radialProxObj lam v d ≤ radialProxObj lam v u) ↔ d = radialShrinkage (1 / lam) v := by
  rw [← isMinOn_radialProxObj_iff_eq_radialShrinkage hlam v d]
  exact ⟨fun h u _ ↦ h u, fun h u ↦ h (Set.mem_univ u)⟩

/-- Coordinatewise reduction of `Optimization.blockSoftThreshold` on `PiLp 2 H'` to
`PaperLib.Optimization.radialShrinkage`. -/
@[grind =]
theorem blockSoftThreshold_apply_eq_radialShrinkage {ι : Type*}
    {H' : ι → Type*} [∀ i, NormedAddCommGroup (H' i)] [∀ i, InnerProductSpace ℝ (H' i)]
    (θ : ℝ) (v : PiLp 2 H') (i : ι) :
    (blockSoftThreshold θ v).ofLp i = radialShrinkage θ (v.ofLp i) := by
  rw [blockSoftThreshold_apply, radialShrinkage_def]

/-- **Grid / product-space shrinkage optimality**: on `PiLp 2 H'` over a finite index set `ι`,
globally minimizing `u ↦ ∑ i, ‖u i‖ + (lam / 2) * ‖u - v‖ ^ 2` characterizes
`Optimization.blockSoftThreshold (1 / lam) v`. -/
theorem isMinOn_sum_radialProxObj_iff_eq_blockSoftThreshold {ι : Type*} [Fintype ι]
    {H' : ι → Type*} [∀ i, NormedAddCommGroup (H' i)] [∀ i, InnerProductSpace ℝ (H' i)]
    {lam : ℝ} (hlam : 0 < lam) (v d : PiLp 2 H') :
    IsMinOn (fun u : PiLp 2 H' ↦ (∑ i : ι, ‖u i‖) + (lam / 2) * ‖u - v‖ ^ 2) Set.univ d ↔
      d = blockSoftThreshold (1 / lam) v := by
  have heq_fun :
      (fun u : PiLp 2 H' ↦ (∑ i : ι, ‖u i‖) + (lam / 2) * ‖u - v‖ ^ 2) =
        fun u : PiLp 2 H' ↦ (1 / (2 * lam⁻¹)) * ‖u - v‖ ^ 2 + weightedGroupL21 1 u := by
    ext u
    have hcoeff : (1 / (2 * lam⁻¹)) = lam / 2 := by
      have hne : lam ≠ 0 := hlam.ne'
      field_simp [hne]
    rw [weightedGroupL21_def, one_mul, hcoeff]
    ring
  rw [heq_fun]
  simpa [one_div, mul_one] using
    isMinOn_prox_weightedGroupL21_iff_eq_blockSoftThreshold (inv_pos.mpr hlam) zero_le_one v d

/-- **Firm nonexpansiveness of `radialShrinkage`**: for `0 ≤ θ` and `u, w : H`,
`‖S_θ(u) - S_θ(w)‖² + ‖(u - S_θ(u)) - (w - S_θ(w))‖² ≤ ‖u - w‖²`. -/
theorem radialShrinkage_firmly_nonexpansive {θ : ℝ} (hθ : 0 ≤ θ) (u w : H) :
    ‖radialShrinkage θ u - radialShrinkage θ w‖ ^ 2 +
        ‖(u - radialShrinkage θ u) - (w - radialShrinkage θ w)‖ ^ 2 ≤
      ‖u - w‖ ^ 2 := by
  let pu : H := radialShrinkage θ u
  let pw : H := radialShrinkage θ w
  change ‖pu - pw‖ ^ 2 + ‖(u - pu) - (w - pw)‖ ^ 2 ≤ ‖u - w‖ ^ 2
  have hu := subgrad_ineq_radialShrinkage hθ u pw
  have hw := subgrad_ineq_radialShrinkage hθ w pu
  change inner ℝ (u - pu) (pw - pu) ≤ θ * (‖pw‖ - ‖pu‖) at hu
  change inner ℝ (w - pw) (pu - pw) ≤ θ * (‖pu‖ - ‖pw‖) at hw
  have hmono : 0 ≤ inner ℝ ((u - pu) - (w - pw)) (pu - pw) := by
    have h1 : 0 ≤ -(inner ℝ (u - pu) (pw - pu) + inner ℝ (w - pw) (pu - pw)) := by linarith
    have hid_in : inner ℝ ((u - pu) - (w - pw)) (pu - pw) =
        -(inner ℝ (u - pu) (pw - pu) + inner ℝ (w - pw) (pu - pw)) := by
      rw [inner_sub_left, ← neg_sub pw pu, inner_neg_right]
      ring
    linarith [h1]
  have hid :
      ‖u - w‖ ^ 2 = ‖pu - pw‖ ^ 2 + ‖(u - pu) - (w - pw)‖ ^ 2 +
        2 * inner ℝ ((u - pu) - (w - pw)) (pu - pw) := by
    rw [show u - w = (pu - pw) + ((u - pu) - (w - pw)) by abel, norm_add_sq_real,
      real_inner_comm (pu - pw) ((u - pu) - (w - pw))]
    ring
  linarith

/-- **`1`-Lipschitz bound for `radialShrinkage`**: for `0 ≤ θ`,
`‖radialShrinkage θ u - radialShrinkage θ w‖ ≤ ‖u - w‖`. -/
theorem norm_radialShrinkage_sub_le {θ : ℝ} (hθ : 0 ≤ θ) (u w : H) :
    ‖radialShrinkage θ u - radialShrinkage θ w‖ ≤ ‖u - w‖ := by
  have hsq : ‖radialShrinkage θ u - radialShrinkage θ w‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
    linarith [radialShrinkage_firmly_nonexpansive hθ u w,
      sq_nonneg ‖(u - radialShrinkage θ u) - (w - radialShrinkage θ w)‖]
  nlinarith [norm_nonneg (radialShrinkage θ u - radialShrinkage θ w), norm_nonneg (u - w)]

/-- `radialShrinkage θ` is `1`-Lipschitz on `H` for `0 ≤ θ`. -/
theorem lipschitzWith_radialShrinkage {θ : ℝ} (hθ : 0 ≤ θ) :
    LipschitzWith 1 (radialShrinkage θ : H → H) :=
  LipschitzWith.of_dist_le_mul fun u w ↦ by
    simpa [dist_eq_norm] using norm_radialShrinkage_sub_le hθ u w

end RadialShrinkage

section Witnesses

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness: for `v = (3, 4)` (`‖v‖ = 5`) and `lam = 4`,
the unique global minimizer of `d ↦ ‖d‖ + 2 * ‖d - v‖²` is `(19 / 20) • v`. -/
private theorem isMinOn_radialProxObj_fin2_witness :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let dStar : EuclideanSpace ℝ (Fin 2) := (19 / 20 : ℝ) • v
    IsMinOn (radialProxObj 4 v) Set.univ dStar ∧
      radialShrinkage (1 / 4 : ℝ) v = dStar := by
  intro v dStar
  have hvnorm : ‖v‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [v, Fin.sum_univ_two]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hshrink : radialShrinkage (1 / 4 : ℝ) v = dStar := by
    rw [radialShrinkage_of_lt_norm (by rw [hvnorm]; norm_num) (by rw [hvnorm]; norm_num), hvnorm]
    norm_num [dStar]
  exact ⟨(isMinOn_radialProxObj_iff_eq_radialShrinkage (by norm_num) v dStar).mpr hshrink.symm,
    hshrink⟩

/-- **Threshold sharpness witness**: replacing the threshold `1 / lam` by `lam / 2` in radial
shrinkage fails to minimize `d ↦ ‖d‖ + (lam / 2) * ‖d - v‖ ^ 2`; on `ℝ` with `lam = 4` and
`v = 2`, the `lam / 2`-thresholded vector is `0`, whereas `7 / 4` achieves strictly smaller cost. -/
theorem exists_not_isMinOn_half_lam_shrinkage :
    ∃ (lam : ℝ) (v : ℝ), 0 < lam ∧
      let dBad : ℝ := max (‖v‖ - lam / 2) 0 / ‖v‖ • v
      ¬ IsMinOn (radialProxObj lam v) Set.univ dBad ∧
        radialProxObj lam v (radialShrinkage (1 / lam) v) < radialProxObj lam v dBad := by
  refine ⟨4, 2, by norm_num, ?_⟩
  dsimp only
  have hdbad : max (‖(2 : ℝ)‖ - (4 : ℝ) / 2) 0 / ‖(2 : ℝ)‖ • (2 : ℝ) = 0 := by norm_num
  have hgood : radialShrinkage (1 / 4 : ℝ) (2 : ℝ) = 7 / 4 := by
    rw [real_radialShrinkage_eq_softThreshold (by norm_num),
      Real.softThreshold_of_ge (by norm_num) (by norm_num)]
    norm_num
  rw [hdbad, hgood]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := hmin (Set.mem_univ (7 / 4 : ℝ))
    norm_num [radialProxObj_def] at hle
  · norm_num [radialProxObj_def]

end Witnesses

end PaperLib.Optimization
