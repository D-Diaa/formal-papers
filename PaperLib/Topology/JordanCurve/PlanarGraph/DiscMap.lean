module

public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import TauCeti.Analysis.Complex.Circle
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone

/-!
# Disc-Shrinking and Semicircle-Squeezing Planar Homeomorphisms

This module provides global homeomorphisms `ℂ ≃ₜ ℂ` mapping the closed unit disc
`Metric.closedBall (0 : ℂ) 1` into itself while either interiorizing all points outside a finite
boundary set or squeezing the open disc into the open upper, lower, or left half-disc:

1. **Boundary-avoiding disc interiorization**
   (`Circle.exists_homeomorph_closedBall_avoiding_subset_ball`): for any finite list
   `L : List Circle`, there exists `Φ : ℂ ≃ₜ ℂ` mapping `closedBall 0 1` into `closedBall 0 1`,
   fixing every point `(z : ℂ)` with `z ∈ L`, and sending every point of `closedBall 0 1` not in
   `L` strictly into the open unit disc `ball 0 1`.
2. **Semicircle-fixing vertical and horizontal squeezes**:
   - `Circle.exists_homeomorph_upperHalfDisc`: fixes `{z ∈ sphere 0 1 | 0 ≤ z.im}`, sends
     `-Complex.I ↦ 0`, and maps `ball 0 1` into `ball 0 1 ∩ {z | 0 < z.im}`;
   - `Circle.exists_homeomorph_lowerHalfDisc`: fixes `{z ∈ sphere 0 1 | z.im ≤ 0}`, sends
     `Complex.I ↦ 0`, and maps `ball 0 1` into `ball 0 1 ∩ {z | z.im < 0}`;
   - `Circle.exists_homeomorph_leftHalfDisc`: fixes `{z ∈ sphere 0 1 | z.re ≤ 0}`, sends
     `1 ↦ 0`, and maps `ball 0 1` into `ball 0 1 ∩ {z | z.re < 0}`.

## Main declarations

- `Circle.exists_homeomorph_closedBall_avoiding_subset_ball`
- `Circle.exists_homeomorph_upperHalfDisc`
- `Circle.exists_homeomorph_lowerHalfDisc`
- `Circle.exists_homeomorph_leftHalfDisc`
-/

public section

namespace Circle

open Metric Set

noncomputable section

private def avoidDist (L : List Circle) (z : Circle) : ℝ :=
  match L with
  | [] => 1 / 2
  | a :: L' => min ((1 / 2 : ℝ) * min 1 (dist (z : ℂ) (a : ℂ))) (avoidDist L' z)

@[fun_prop]
private lemma continuous_avoidDist (L : List Circle) : Continuous (avoidDist L) := by
  induction L with
  | nil => exact continuous_const
  | cons a L' ih =>
    have heq : avoidDist (a :: L') = fun z : Circle ↦
        min ((1 / 2 : ℝ) * min 1 (dist (z : ℂ) (a : ℂ))) (avoidDist L' z) := rfl
    rw [heq]
    refine Continuous.min ?_ ih
    exact continuous_const.mul
      (Continuous.min continuous_const (Continuous.dist continuous_subtype_val continuous_const))

private lemma avoidDist_nonneg (L : List Circle) (z : Circle) : 0 ≤ avoidDist L z := by
  induction L with
  | nil => norm_num [avoidDist]
  | cons a L' ih =>
    exact le_min (mul_nonneg (by norm_num) (le_min zero_le_one dist_nonneg)) ih

private lemma avoidDist_le_half (L : List Circle) (z : Circle) : avoidDist L z ≤ 1 / 2 := by
  induction L with
  | nil => norm_num [avoidDist]
  | cons a L' ih => exact min_le_of_right_le ih

private lemma avoidDist_eq_zero_iff (L : List Circle) (z : Circle) :
    avoidDist L z = 0 ↔ z ∈ L := by
  induction L with
  | nil => simp [avoidDist]
  | cons a L' ih =>
    have ha : 0 ≤ (1 / 2 : ℝ) * min 1 (dist (z : ℂ) (a : ℂ)) :=
      mul_nonneg (by norm_num) (le_min zero_le_one dist_nonneg)
    have hL' : 0 ≤ avoidDist L' z := avoidDist_nonneg L' z
    rw [avoidDist, List.mem_cons]
    constructor
    · intro hmin
      rcases min_cases ((1 / 2 : ℝ) * min 1 (dist (z : ℂ) (a : ℂ))) (avoidDist L' z) with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · left
        have hm0 : min 1 (dist (z : ℂ) (a : ℂ)) = 0 := by linarith
        have hdist : dist (z : ℂ) (a : ℂ) = 0 := by
          rcases min_cases 1 (dist (z : ℂ) (a : ℂ)) with ⟨h, _⟩ | ⟨h, _⟩
          · linarith
          · exact h.symm.trans hm0
        exact Subtype.ext (dist_eq_zero.mp hdist)
      · exact Or.inr (ih.mp (heq.symm.trans hmin))
    · rintro (rfl | hmem)
      · exact le_antisymm (min_le_of_left_le (by simp)) (le_min ha hL')
      · exact le_antisymm (min_le_of_right_le (ih.mpr hmem).le) (le_min ha hL')

private def radialShrink (c r : ℝ) : ℝ :=
  r - c * max 0 (1 - |r - 1|)

private def radialExpand (c s : ℝ) : ℝ :=
  max s (min (s / (1 - c)) ((s + 2 * c) / (1 + c)))

private lemma radialShrink_pos {c r : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hr : 0 < r) :
    0 < radialShrink c r := by
  dsimp only [radialShrink]
  rcases le_or_gt r 1 with hr1 | hr1
  · have habs : |r - 1| = 1 - r := by rw [abs_of_nonpos (sub_nonpos.mpr hr1)]; ring
    have hmax : max 0 (1 - |r - 1|) = r := by
      rw [habs, show 1 - (1 - r) = r by ring]
      exact max_eq_right hr.le
    rw [hmax]
    nlinarith
  · rcases le_or_gt r 2 with hr2 | hr2
    · have habs : |r - 1| = r - 1 := abs_of_nonneg (sub_nonneg.mpr hr1.le)
      have hmax : max 0 (1 - |r - 1|) = 2 - r := by
        rw [habs, show 1 - (r - 1) = 2 - r by ring]
        exact max_eq_right (sub_nonneg.mpr hr2)
      rw [hmax]
      nlinarith
    · have habs : |r - 1| = r - 1 := abs_of_nonneg (by linarith)
      have hmax : max 0 (1 - |r - 1|) = 0 := by rw [habs]; exact max_eq_left (by linarith)
      rw [hmax]
      linarith

private lemma radialExpand_pos {c s : ℝ} (hs : 0 < s) :
    0 < radialExpand c s :=
  lt_of_lt_of_le hs (le_max_left _ _)

private lemma radialExpand_le_two_mul {c s : ℝ} (hc1 : c ≤ 1 / 2) (hs : 0 ≤ s) :
    radialExpand c s ≤ 2 * s := by
  dsimp only [radialExpand]
  refine max_le (by linarith) (min_le_of_left_le ?_)
  have h1c : (1 / 2 : ℝ) ≤ 1 - c := by linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma radialExpand_radialShrink {c r : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hr : 0 ≤ r) :
    radialExpand c (radialShrink c r) = r := by
  dsimp only [radialExpand, radialShrink]
  have h1c_pos : 0 < 1 - c := by linarith
  have h1p_pos : 0 < 1 + c := by linarith
  rcases le_or_gt r 1 with hr1 | hr1
  · have habs : |r - 1| = 1 - r := by rw [abs_of_nonpos (sub_nonpos.mpr hr1)]; ring
    have hmax : max 0 (1 - |r - 1|) = r := by
      rw [habs, show 1 - (1 - r) = r by ring]
      exact max_eq_right hr
    rw [hmax]
    set s := r - c * r
    have hsr : s = (1 - c) * r := by dsimp [s]; ring
    have hdiv1 : s / (1 - c) = r := by rw [hsr, mul_div_cancel_left₀ _ h1c_pos.ne']
    have hle12 : s / (1 - c) ≤ (s + 2 * c) / (1 + c) := by
      rw [hdiv1, le_div_iff₀ h1p_pos]
      nlinarith
    rw [min_eq_left hle12, hdiv1, max_eq_right (by nlinarith)]
  · rcases le_or_gt r 2 with hr2 | hr2
    · have habs : |r - 1| = r - 1 := abs_of_nonneg (sub_nonneg.mpr hr1.le)
      have hmax : max 0 (1 - |r - 1|) = 2 - r := by
        rw [habs, show 1 - (r - 1) = 2 - r by ring]
        exact max_eq_right (sub_nonneg.mpr hr2)
      rw [hmax]
      set s := r - c * (2 - r)
      have hdiv2 : (s + 2 * c) / (1 + c) = r := by
        rw [show s + 2 * c = (1 + c) * r by dsimp [s]; ring, mul_div_cancel_left₀ _ h1p_pos.ne']
      have hle21 : (s + 2 * c) / (1 + c) ≤ s / (1 - c) := by
        rw [hdiv2, le_div_iff₀ h1c_pos]
        nlinarith
      rw [min_eq_right hle21, hdiv2, max_eq_right (by nlinarith)]
    · have habs : |r - 1| = r - 1 := abs_of_nonneg (by linarith)
      have hmax : max 0 (1 - |r - 1|) = 0 := by rw [habs]; exact max_eq_left (by linarith)
      rw [hmax, mul_zero, sub_zero]
      have hmin_le : min (r / (1 - c)) ((r + 2 * c) / (1 + c)) ≤ r := by
        refine min_le_of_right_le ?_
        rw [div_le_iff₀ h1p_pos]
        nlinarith
      exact max_eq_left hmin_le

private lemma radialShrink_radialExpand {c s : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hs : 0 ≤ s) :
    radialShrink c (radialExpand c s) = s := by
  dsimp only [radialExpand, radialShrink]
  have h1c_pos : 0 < 1 - c := by linarith
  have h1p_pos : 0 < 1 + c := by linarith
  rcases le_or_gt s (1 - c) with hs1 | hs1
  · have hdiv1_le1 : s / (1 - c) ≤ 1 := (div_le_one h1c_pos).mpr hs1
    have hdiv1_le2 : s / (1 - c) ≤ (s + 2 * c) / (1 + c) := by
      rw [div_le_div_iff₀ h1c_pos h1p_pos]
      nlinarith
    have hs_le_div1 : s ≤ s / (1 - c) := le_div_self hs (by linarith) (by linarith)
    rw [min_eq_left hdiv1_le2, max_eq_right hs_le_div1]
    have habs : |s / (1 - c) - 1| = 1 - s / (1 - c) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hdiv1_le1)]; ring
    rw [habs, show 1 - (1 - s / (1 - c)) = s / (1 - c) by ring,
      max_eq_right (div_nonneg hs h1c_pos.le)]
    field_simp [h1c_pos.ne']
  · rcases le_or_gt s 2 with hs2 | hs2
    · have hdiv2_ge1 : 1 ≤ (s + 2 * c) / (1 + c) := (one_le_div h1p_pos).mpr (by linarith)
      have hdiv2_le2 : (s + 2 * c) / (1 + c) ≤ 2 := (div_le_iff₀ h1p_pos).mpr (by nlinarith)
      have hdiv2_le1 : (s + 2 * c) / (1 + c) ≤ s / (1 - c) := by
        rw [div_le_div_iff₀ h1p_pos h1c_pos]
        nlinarith
      have hs_le_div2 : s ≤ (s + 2 * c) / (1 + c) := (le_div_iff₀ h1p_pos).mpr (by nlinarith)
      rw [min_eq_right hdiv2_le1, max_eq_right hs_le_div2]
      have habs : |(s + 2 * c) / (1 + c) - 1| = (s + 2 * c) / (1 + c) - 1 :=
        abs_of_nonneg (sub_nonneg.mpr hdiv2_ge1)
      rw [habs, max_eq_right (by linarith)]
      field_simp [h1p_pos.ne']
      ring
    · have hmin_le : min (s / (1 - c)) ((s + 2 * c) / (1 + c)) ≤ s :=
        min_le_of_right_le ((div_le_iff₀ h1p_pos).mpr (by nlinarith))
      rw [max_eq_left hmin_le]
      have habs : |s - 1| = s - 1 := abs_of_nonneg (by linarith)
      rw [habs, max_eq_left (by linarith)]
      ring

private lemma radialShrink_le_self {c r : ℝ} (hc0 : 0 ≤ c) : radialShrink c r ≤ r := by
  dsimp only [radialShrink]
  have h0 : 0 ≤ c * max 0 (1 - |r - 1|) := mul_nonneg hc0 (le_max_left _ _)
  linarith

private lemma continuous_on_compl_zero_of_radial (g : Circle → ℝ → ℝ)
    (hg : Continuous (fun p : Circle × ℝ ↦ g p.1 p.2)) :
    ContinuousOn (fun z : ℂ ↦ if hz : z = 0 then (0 : ℂ) else
      let p := homeomorphUnitSphereProd ℂ ⟨z, mem_compl_singleton_iff.2 hz⟩
      (g (Circle.homeomorphSphere.symm p.1) (p.2 : ℝ) : ℝ) • (p.1 : ℂ)) {0}ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : ({0}ᶜ : Set ℂ).domRestrict (fun z : ℂ ↦ if hz : z = 0 then (0 : ℂ) else
      let p := homeomorphUnitSphereProd ℂ ⟨z, mem_compl_singleton_iff.2 hz⟩
      (g (Circle.homeomorphSphere.symm p.1) (p.2 : ℝ) : ℝ) • (p.1 : ℂ)) =
      (fun p : sphere (0 : ℂ) 1 × {r : ℝ // 0 < r} ↦
        (g (Circle.homeomorphSphere.symm p.1) (p.2 : ℝ) : ℝ) • (p.1 : ℂ)) ∘
      homeomorphUnitSphereProd ℂ := by
    funext z
    simp only [domRestrict_apply]
    split_ifs with hz
    · exact (z.2 hz).elim
    · rfl
  rw [heq]
  refine Continuous.comp ?_ (homeomorphUnitSphereProd ℂ).continuous
  exact Continuous.smul
    (hg.comp ((Circle.homeomorphSphere.symm.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))
    (continuous_subtype_val.comp continuous_fst)

/-- **Strict interiorization of the closed disc avoiding a finite boundary set**: for any finite
list `L : List Circle`, there exists a homeomorphism `Φ : ℂ ≃ₜ ℂ` mapping `closedBall 0 1` into
`closedBall 0 1`, fixing every point `(z : ℂ)` with `z ∈ L`, and sending every point of
`closedBall 0 1 \ {z : ℂ | ∃ a ∈ L, z = a}` strictly into the open unit disc `ball 0 1`. -/
theorem exists_homeomorph_closedBall_avoiding_subset_ball (L : List Circle) :
    ∃ Φ : ℂ ≃ₜ ℂ, MapsTo Φ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ L, Φ (z : ℂ) = z) ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, (∀ z ∈ L, w ≠ (z : ℂ)) → Φ w ∈ ball (0 : ℂ) 1 := by
  let fwd : ℂ → ℂ := fun z ↦
    if hz : z = 0 then 0 else
      let p := homeomorphUnitSphereProd ℂ ⟨z, mem_compl_singleton_iff.2 hz⟩
      radialShrink (avoidDist L (Circle.homeomorphSphere.symm p.1)) (p.2 : ℝ) • (p.1 : ℂ)
  let bwd : ℂ → ℂ := fun z ↦
    if hz : z = 0 then 0 else
      let p := homeomorphUnitSphereProd ℂ ⟨z, mem_compl_singleton_iff.2 hz⟩
      radialExpand (avoidDist L (Circle.homeomorphSphere.symm p.1)) (p.2 : ℝ) • (p.1 : ℂ)
  have hdir_fwd : ∀ (w : sphere (0 : ℂ) 1) {r : ℝ} (hr : 0 < r),
      fwd (r • (w : ℂ)) =
        radialShrink (avoidDist L (Circle.homeomorphSphere.symm w)) r • (w : ℂ) := by
    intro w r hr
    have hne : r • (w : ℂ) ≠ 0 := smul_ne_zero hr.ne' (ne_zero_of_mem_sphere one_ne_zero w)
    have hnorm : ‖r • (w : ℂ)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere w, mul_one, Real.norm_of_nonneg hr.le]
    have hfst : (homeomorphUnitSphereProd ℂ ⟨r • (w : ℂ), hne⟩).1 = w := by
      ext1
      rw [homeomorphUnitSphereProd_apply_fst_coe, hnorm, smul_smul, inv_mul_cancel₀ hr.ne',
        one_smul]
    have hsnd : ((homeomorphUnitSphereProd ℂ ⟨r • (w : ℂ), hne⟩).2 : ℝ) = r := by
      rw [homeomorphUnitSphereProd_apply_snd_coe, hnorm]
    simp only [fwd, hne, ↓reduceDIte, hfst, hsnd]
  have hdir_bwd : ∀ (w : sphere (0 : ℂ) 1) {s : ℝ} (hs : 0 < s),
      bwd (s • (w : ℂ)) =
        radialExpand (avoidDist L (Circle.homeomorphSphere.symm w)) s • (w : ℂ) := by
    intro w s hs
    have hne : s • (w : ℂ) ≠ 0 := smul_ne_zero hs.ne' (ne_zero_of_mem_sphere one_ne_zero w)
    have hnorm : ‖s • (w : ℂ)‖ = s := by
      rw [norm_smul, norm_eq_of_mem_sphere w, mul_one, Real.norm_of_nonneg hs.le]
    have hfst : (homeomorphUnitSphereProd ℂ ⟨s • (w : ℂ), hne⟩).1 = w := by
      ext1
      rw [homeomorphUnitSphereProd_apply_fst_coe, hnorm, smul_smul, inv_mul_cancel₀ hs.ne',
        one_smul]
    have hsnd : ((homeomorphUnitSphereProd ℂ ⟨s • (w : ℂ), hne⟩).2 : ℝ) = s := by
      rw [homeomorphUnitSphereProd_apply_snd_coe, hnorm]
    simp only [bwd, hne, ↓reduceDIte, hfst, hsnd]
  have hfwd_cont : Continuous fwd := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, show fwd 0 = 0 from by simp [fwd], tendsto_zero_iff_norm_tendsto_zero]
      have hle : ∀ y : ℂ, ‖fwd y‖ ≤ ‖y‖ := fun y ↦ by
        rcases TauCeti.eq_zero_or_exists_eq_smul_coe_sphere y with rfl | ⟨r, hr, w, rfl⟩
        · simp [fwd]
        · have hpos := radialShrink_pos (avoidDist_nonneg L (Circle.homeomorphSphere.symm w))
            (avoidDist_le_half L (Circle.homeomorphSphere.symm w)) hr
          rw [hdir_fwd w hr, norm_smul, norm_smul, norm_eq_of_mem_sphere w, mul_one,
            Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hpos.le, mul_one]
          exact radialShrink_le_self (avoidDist_nonneg L _)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hle (continuous_norm.tendsto' 0 0 (by simp))
    · have hg : Continuous (fun p : Circle × ℝ ↦ radialShrink (avoidDist L p.1) p.2) := by
        have heq : (fun p : Circle × ℝ ↦ radialShrink (avoidDist L p.1) p.2) =
            fun p ↦ p.2 - avoidDist L p.1 * max 0 (1 - |p.2 - 1|) := rfl
        rw [heq]
        fun_prop
      exact (continuous_on_compl_zero_of_radial
        (fun w r ↦ radialShrink (avoidDist L w) r) hg).continuousAt
        (isOpen_compl_singleton.mem_nhds hz)
  have hbwd_cont : Continuous bwd := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, show bwd 0 = 0 from by simp [bwd], tendsto_zero_iff_norm_tendsto_zero]
      have hle : ∀ y : ℂ, ‖bwd y‖ ≤ 2 * ‖y‖ := fun y ↦ by
        rcases TauCeti.eq_zero_or_exists_eq_smul_coe_sphere y with rfl | ⟨s, hs, w, rfl⟩
        · simp [bwd]
        · rw [hdir_bwd w hs, norm_smul, norm_smul, norm_eq_of_mem_sphere w, mul_one,
            Real.norm_of_nonneg hs.le,
            Real.norm_of_nonneg (radialExpand_pos hs).le, mul_one]
          exact radialExpand_le_two_mul (avoidDist_le_half L _) hs.le
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hle
        ((continuous_const.mul continuous_norm).tendsto' 0 0 (by simp))
    · have hg : Continuous (fun p : Circle × ℝ ↦ radialExpand (avoidDist L p.1) p.2) := by
        have heq : (fun p : Circle × ℝ ↦ radialExpand (avoidDist L p.1) p.2) =
            fun p ↦ max p.2 (min (p.2 / (1 - avoidDist L p.1))
              ((p.2 + 2 * avoidDist L p.1) / (1 + avoidDist L p.1))) := rfl
        rw [heq]
        have hpos1 : ∀ p : Circle × ℝ, 1 - avoidDist L p.1 ≠ 0 := fun p ↦
          by linarith [avoidDist_le_half L p.1]
        have hpos2 : ∀ p : Circle × ℝ, 1 + avoidDist L p.1 ≠ 0 := fun p ↦
          by linarith [avoidDist_nonneg L p.1]
        fun_prop (disch := assumption)
      exact (continuous_on_compl_zero_of_radial
        (fun w s ↦ radialExpand (avoidDist L w) s) hg).continuousAt
        (isOpen_compl_singleton.mem_nhds hz)
  let Φ : ℂ ≃ₜ ℂ :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun z ↦ by
        rcases TauCeti.eq_zero_or_exists_eq_smul_coe_sphere z with rfl | ⟨r, hr, w, rfl⟩
        · simp [fwd, bwd]
        · have hpos := radialShrink_pos (avoidDist_nonneg L (Circle.homeomorphSphere.symm w))
            (avoidDist_le_half L (Circle.homeomorphSphere.symm w)) hr
          rw [hdir_fwd w hr, hdir_bwd w hpos,
            radialExpand_radialShrink (avoidDist_nonneg L _) (avoidDist_le_half L _) hr.le]
      right_inv := fun z ↦ by
        rcases TauCeti.eq_zero_or_exists_eq_smul_coe_sphere z with rfl | ⟨s, hs, w, rfl⟩
        · simp [fwd, bwd]
        · have hpos := radialExpand_pos (c := avoidDist L (Circle.homeomorphSphere.symm w)) hs
          rw [hdir_bwd w hs, hdir_fwd w hpos,
            radialShrink_radialExpand (avoidDist_nonneg L _) (avoidDist_le_half L _) hs.le]
      continuous_toFun := hfwd_cont
      continuous_invFun := hbwd_cont }
  refine ⟨Φ, fun z hz ↦ ?_, fun z hz ↦ ?_, fun w hw hnot ↦ ?_⟩
  · rcases TauCeti.eq_zero_or_exists_eq_smul_coe_sphere z with rfl | ⟨r, hr, w, rfl⟩
    · simp [Φ, fwd]
    · rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere w, mul_one,
        Real.norm_of_nonneg hr.le] at hz
      have hpos := radialShrink_pos (avoidDist_nonneg L (Circle.homeomorphSphere.symm w))
        (avoidDist_le_half L (Circle.homeomorphSphere.symm w)) hr
      rw [mem_closedBall_zero_iff, show Φ (r • (w : ℂ)) = fwd (r • (w : ℂ)) from rfl, hdir_fwd w hr,
        norm_smul, norm_eq_of_mem_sphere w, mul_one, Real.norm_of_nonneg hpos.le]
      exact (radialShrink_le_self (avoidDist_nonneg L _)).trans hz
  · have hz1 : (1 : ℝ) • ((homeomorphSphere z : sphere (0 : ℂ) 1) : ℂ) = (z : ℂ) := by simp
    rw [← hz1, show Φ ((1 : ℝ) • ((homeomorphSphere z : sphere (0 : ℂ) 1) : ℂ)) =
        fwd ((1 : ℝ) • ((homeomorphSphere z : sphere (0 : ℂ) 1) : ℂ)) from rfl,
      hdir_fwd (homeomorphSphere z) zero_lt_one]
    have hc0 : avoidDist L z = 0 := (avoidDist_eq_zero_iff L z).mpr hz
    have hsymm : Circle.homeomorphSphere.symm (Circle.homeomorphSphere z) = z :=
      Circle.homeomorphSphere.symm_apply_apply z
    rw [hsymm, hc0]
    simp [radialShrink]
  · rcases TauCeti.eq_zero_or_exists_eq_smul_coe_sphere w with rfl | ⟨r, hr, u, rfl⟩
    · simp [Φ, fwd]
    · rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hr.le] at hw
      have hpos := radialShrink_pos (avoidDist_nonneg L (Circle.homeomorphSphere.symm u))
        (avoidDist_le_half L (Circle.homeomorphSphere.symm u)) hr
      rw [mem_ball_zero_iff, show Φ (r • (u : ℂ)) = fwd (r • (u : ℂ)) from rfl, hdir_fwd u hr,
        norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hpos.le]
      rcases eq_or_lt_of_le hw with rfl | hr1
      · have hnotL : Circle.homeomorphSphere.symm u ∉ L := fun hmem ↦
          hnot _ hmem (by simp)
        have hc_pos : 0 < avoidDist L (Circle.homeomorphSphere.symm u) :=
          lt_of_le_of_ne (avoidDist_nonneg L _) fun heq ↦
            hnotL ((avoidDist_eq_zero_iff L _).mp heq.symm)
        dsimp only [radialShrink]
        rw [sub_self, abs_zero, sub_zero, max_eq_right zero_le_one, mul_one]
        linarith
      · exact (radialShrink_le_self (avoidDist_nonneg L _)).trans_lt hr1

/-- **Upper-semicircle vertical squeeze**: there exists a planar homeomorphism `Φ : ℂ ≃ₜ ℂ` mapping
`closedBall 0 1` into `closedBall 0 1`, fixing every point on the closed upper unit semicircle
`{z ∈ sphere 0 1 | 0 ≤ z.im}`, sending `-Complex.I ↦ 0`, and mapping `ball 0 1` into
`ball 0 1 ∩ {z | 0 < z.im}`. -/
theorem exists_homeomorph_upperHalfDisc :
    ∃ Φ : ℂ ≃ₜ ℂ, MapsTo Φ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      Φ (-Complex.I) = 0 ∧
      (∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.im → Φ z = z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Φ z ∈ ball (0 : ℂ) 1 ∧ 0 < (Φ z).im := by
  let h : ℝ → ℝ := fun x ↦ √(max 0 (1 - x ^ 2))
  have hh_cont : Continuous h := by
    change Continuous (fun x : ℝ ↦ √(max 0 (1 - x ^ 2)))
    fun_prop
  let toFun : ℂ → ℂ := fun z ↦ (z.re : ℂ) + (((z.im + h z.re) / 2 : ℝ) : ℂ) * Complex.I
  let invFun : ℂ → ℂ := fun w ↦ (w.re : ℂ) + ((2 * w.im - h w.re : ℝ) : ℂ) * Complex.I
  have hto_re (z : ℂ) : (toFun z).re = z.re := by simp [toFun]
  have hto_im (z : ℂ) : (toFun z).im = (z.im + h z.re) / 2 := by simp [toFun]
  let Φ : ℂ ≃ₜ ℂ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun z ↦ Complex.ext (by simp [toFun, invFun]) (by simp [toFun, invFun]; ring)
      right_inv := fun w ↦ Complex.ext (by simp [toFun, invFun]) (by simp [toFun, invFun])
      continuous_toFun := by
        change Continuous (fun z : ℂ ↦
          (z.re : ℂ) + (((z.im + h z.re) / 2 : ℝ) : ℂ) * Complex.I)
        fun_prop
      continuous_invFun := by
        change Continuous (fun w : ℂ ↦
          (w.re : ℂ) + ((2 * w.im - h w.re : ℝ) : ℂ) * Complex.I)
        fun_prop }
  refine ⟨Φ, fun z hz ↦ ?_, ?_, fun z hz him ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply] at hz ⊢
    have hre1 : 0 ≤ 1 - z.re ^ 2 := by nlinarith
    have hh_sq : (h z.re) ^ 2 = 1 - z.re ^ 2 := by
      dsimp only [h]; rw [max_eq_right hre1, Real.sq_sqrt hre1]
    have hy_le : |z.im| ≤ h z.re := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by rw [max_eq_right hre1]; linarith)
    have hbounds : |((Φ z).im)| ≤ h z.re := abs_le.mpr (by
      have ha := abs_le.mp hy_le
      change -h z.re ≤ (toFun z).im ∧ (toFun z).im ≤ h z.re
      rw [hto_im]
      constructor <;> linarith)
    have him_sq : (Φ z).im * (Φ z).im ≤ (h z.re) ^ 2 := by
      nlinarith [sq_abs (Φ z).im, pow_le_pow_left₀ (abs_nonneg _) hbounds 2]
    change (toFun z).re * (toFun z).re + (toFun z).im * (toFun z).im ≤ 1
    rw [hto_re]
    change z.re * z.re + (Φ z).im * (Φ z).im ≤ 1
    linarith [hh_sq, him_sq]
  · refine Complex.ext ?_ ?_
    · change (toFun (-Complex.I)).re = 0
      rw [hto_re]; simp
    · change (toFun (-Complex.I)).im = 0
      rw [hto_im]; simp [h]
  · rw [mem_sphere_zero_iff_norm] at hz
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 :=
      Complex.re_sq_add_im_sq_of_mem_sphere (mem_sphere_zero_iff_norm.mpr hz)
    have hre1 : 0 ≤ 1 - z.re ^ 2 := by nlinarith
    have hh_eq : h z.re = z.im := by
      dsimp only [h]
      rw [max_eq_right hre1, show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq him]
    exact Complex.ext (by change (toFun z).re = z.re; exact hto_re z)
      (by change (toFun z).im = z.im; rw [hto_im, hh_eq]; ring)
  · rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply] at hz ⊢
    have hre1 : 0 < 1 - z.re ^ 2 := by nlinarith
    have hh_pos : 0 < h z.re := by
      dsimp only [h]; rw [max_eq_right hre1.le]; exact Real.sqrt_pos.mpr hre1
    have hh_sq : (h z.re) ^ 2 = 1 - z.re ^ 2 := by
      dsimp only [h]; rw [max_eq_right hre1.le, Real.sq_sqrt hre1.le]
    have hy_lt : |z.im| < h z.re := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [max_eq_right hre1.le]; linarith)
    have ha := abs_lt.mp hy_lt
    have him_pos : 0 < (Φ z).im := by change 0 < (toFun z).im; rw [hto_im]; linarith
    have him_lt : (Φ z).im < h z.re := by change (toFun z).im < h z.re; rw [hto_im]; linarith
    have him_sq : (Φ z).im * (Φ z).im < (h z.re) ^ 2 := by nlinarith
    refine ⟨?_, him_pos⟩
    change (toFun z).re * (toFun z).re + (toFun z).im * (toFun z).im < 1 ^ 2
    rw [hto_re]
    change z.re * z.re + (Φ z).im * (Φ z).im < 1 ^ 2
    linarith [hh_sq, him_sq]

/-- **Lower-semicircle vertical squeeze**: conjugating `exists_homeomorph_upperHalfDisc` across
the real axis yields a planar homeomorphism `Φ : ℂ ≃ₜ ℂ` mapping `Metric.closedBall (0 : ℂ) 1`
into itself, fixing every point of the closed lower semicircle
`{z ∈ Metric.sphere (0 : ℂ) 1 | z.im ≤ 0}`, sending `Complex.I` to `0`, and mapping
`Metric.ball (0 : ℂ) 1` into `Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | z.im < 0}`. -/
theorem exists_homeomorph_lowerHalfDisc :
    ∃ Φ : ℂ ≃ₜ ℂ, MapsTo Φ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      Φ Complex.I = 0 ∧
      (∀ z ∈ sphere (0 : ℂ) 1, z.im ≤ 0 → Φ z = z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Φ z ∈ ball (0 : ℂ) 1 ∧ (Φ z).im < 0 := by
  obtain ⟨Φ₀, hmaps, hbot, hfix, hball⟩ := exists_homeomorph_upperHalfDisc
  let conjH : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  let Φ : ℂ ≃ₜ ℂ := (conjH.trans Φ₀).trans conjH
  have hconj_norm (z : ℂ) : ‖conjH z‖ = ‖z‖ := by simp [conjH]
  refine ⟨Φ, fun z hz ↦ ?_, ?_, fun z hz him ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_closedBall_zero_iff] at hz ⊢
    change ‖conjH (Φ₀ (conjH z))‖ ≤ 1
    rw [hconj_norm]
    have hzc : conjH z ∈ closedBall (0 : ℂ) 1 := by
      simpa [mem_closedBall_zero_iff, hconj_norm] using hz
    exact mem_closedBall_zero_iff.mp (hmaps hzc)
  · change conjH (Φ₀ (conjH Complex.I)) = 0
    have hcI : conjH Complex.I = -Complex.I := by simp [conjH]
    rw [hcI, hbot]
    simp [conjH]
  · have hzc : conjH z ∈ sphere (0 : ℂ) 1 := by
      simpa [mem_sphere_zero_iff_norm, hconj_norm] using hz
    have hzim : 0 ≤ (conjH z).im := by simpa [conjH] using him
    change conjH (Φ₀ (conjH z)) = z
    rw [hfix _ hzc hzim]
    exact conjH.apply_symm_apply z
  · have hz' : conjH z ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, hconj_norm] using hz
    obtain ⟨hb, him⟩ := hball _ hz'
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff] at hb ⊢
      change ‖conjH (Φ₀ (conjH z))‖ < 1
      rwa [hconj_norm]
    · change (conjH (Φ₀ (conjH z))).im < 0
      simpa [conjH] using him

/-- **Left-semicircle horizontal squeeze**: rotating `exists_homeomorph_upperHalfDisc` by `I`
yields a homeomorphism `Φ : ℂ ≃ₜ ℂ` fixing `{z ∈ sphere 0 1 | z.re ≤ 0}`, sending `1 ↦ 0`, and
mapping `ball 0 1` into `ball 0 1 ∩ {z | z.re < 0}`. -/
theorem exists_homeomorph_leftHalfDisc :
    ∃ Φ : ℂ ≃ₜ ℂ, MapsTo Φ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      Φ 1 = 0 ∧
      (∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → Φ z = z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Φ z ∈ ball (0 : ℂ) 1 ∧ (Φ z).re < 0 := by
  obtain ⟨Φ₀, hmaps, hbot, hfix, hball⟩ := exists_homeomorph_upperHalfDisc
  let rot : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)
  let Φ : ℂ ≃ₜ ℂ := (rot.symm.trans Φ₀).trans rot
  have hrot_apply (z : ℂ) : rot z = Complex.I * z := rfl
  have hrot_symm (z : ℂ) : rot.symm z = -Complex.I * z := by
    change Complex.I⁻¹ * z = -Complex.I * z
    rw [Complex.inv_I]
  have hrot_norm (z : ℂ) : ‖rot z‖ = ‖z‖ := by simp [hrot_apply]
  have hsymm_norm (z : ℂ) : ‖rot.symm z‖ = ‖z‖ := by simp [hrot_symm]
  refine ⟨Φ, fun z hz ↦ ?_, ?_, fun z hz hre ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_closedBall_zero_iff] at hz ⊢
    change ‖rot (Φ₀ (rot.symm z))‖ ≤ 1
    rw [hrot_norm]
    have hzr : rot.symm z ∈ closedBall (0 : ℂ) 1 := by
      simpa [mem_closedBall_zero_iff, hsymm_norm] using hz
    exact mem_closedBall_zero_iff.mp (hmaps hzr)
  · change rot (Φ₀ (rot.symm 1)) = 0
    rw [hrot_symm, mul_one, hbot, hrot_apply, mul_zero]
  · have hzr : rot.symm z ∈ sphere (0 : ℂ) 1 := by
      simpa [mem_sphere_zero_iff_norm, hsymm_norm] using hz
    have hzim : 0 ≤ (rot.symm z).im := by
      rw [hrot_symm]
      simp [hre]
    change rot (Φ₀ (rot.symm z)) = z
    rw [hfix _ hzr hzim]
    exact rot.apply_symm_apply z
  · have hz' : rot.symm z ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, hsymm_norm] using hz
    obtain ⟨hb, him⟩ := hball _ hz'
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff] at hb ⊢
      change ‖rot (Φ₀ (rot.symm z))‖ < 1
      rwa [hrot_norm]
    · change (rot (Φ₀ (rot.symm z))).re < 0
      rw [hrot_apply]
      simpa using him

end

end Circle

end
