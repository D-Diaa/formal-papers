module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleArcSpanning

/-!
# Apollonian Möbius Images of Non-Handle Standard Disks

Computes the explicit Euclidean center `TopologicalSpace.apollDiskCenter i k` and positive radius
`TopologicalSpace.apollDiskRadius i k` for the image of each non-handle standard disk
`puncturedSphereDisk k` (`k ≠ 2 * i`, `k ≠ 2 * i + 1`) under the Apollonian Möbius transformation
`apolloniusMoebius i`. Shows that each such image disk lies inside the open slit annulus
`slitOpenAnnulus` and that distinct non-handle image disks are pairwise disjoint.

## Main declarations

- `TopologicalSpace.apollDiskCenter`, `TopologicalSpace.apollDiskRadius`
- `TopologicalSpace.apollDiskRadius_pos`
- `TopologicalSpace.apolloniusMoebius_mem_closedBall_apollDisk_iff`
- `TopologicalSpace.apolloniusMoebius_image_puncturedSphereDisk`
- `TopologicalSpace.closedBall_apollDisk_subset_slitOpenAnnulus`
- `TopologicalSpace.disjoint_closedBall_apollDisk`
-/

public section

noncomputable section

open Complex Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

/-- Explicit real center (embedded in `ℂ`) of the Euclidean disk
`apolloniusMoebius i '' puncturedSphereDisk k` for `k ≠ 2 * i` and `k ≠ 2 * i + 1`. -/
def apollDiskCenter (i k : ℕ) : ℂ :=
  (((apollA ^ 2 - (4 * (k : ℝ) - handleMidpoint i) ^ 2 + 1 / 4) /
    ((apollA + (4 * (k : ℝ) - handleMidpoint i)) ^ 2 - 1 / 4) : ℝ) : ℂ)

/-- Unfolding lemma for `apollDiskCenter`. -/
theorem apollDiskCenter_def (i k : ℕ) :
    apollDiskCenter i k =
      (((apollA ^ 2 - (4 * (k : ℝ) - handleMidpoint i) ^ 2 + 1 / 4) /
        ((apollA + (4 * (k : ℝ) - handleMidpoint i)) ^ 2 - 1 / 4) : ℝ) : ℂ) := by rfl

@[simp]
theorem apollDiskCenter_im (i k : ℕ) : (apollDiskCenter i k).im = 0 := by
  rw [apollDiskCenter_def, Complex.ofReal_im]

/-- Explicit radius of the Euclidean disk `apolloniusMoebius i '' puncturedSphereDisk k` for
`k ≠ 2 * i` and `k ≠ 2 * i + 1`. -/
def apollDiskRadius (i k : ℕ) : ℝ :=
  apollA / ((apollA + (4 * (k : ℝ) - handleMidpoint i)) ^ 2 - 1 / 4)

/-- Unfolding lemma for `apollDiskRadius`. -/
theorem apollDiskRadius_def (i k : ℕ) :
    apollDiskRadius i k =
      apollA / ((apollA + (4 * (k : ℝ) - handleMidpoint i)) ^ 2 - 1 / 4) := by rfl

private lemma handleMidpoint_eq (i : ℕ) :
    handleMidpoint i = 4 * ((2 * i : ℕ) : ℝ) + 2 := by
  have hL : apolloniusMoebius i (seamLeftComplex i 1 : OnePoint ℂ) =
      ((apollR2 : ℂ) : OnePoint ℂ) := by
    simpa [seamLeftPt_def] using apolloniusMoebius_seamLeftPt_one i
  have hR : apolloniusMoebius i (seamRightComplex i 1 : OnePoint ℂ) =
      ((apollR1 : ℂ) : OnePoint ℂ) := by
    simpa [seamRightPt_def] using apolloniusMoebius_seamRightPt_one i
  have hL_ne : seamLeftComplex i 1 ≠ ((handleMidpoint i - apollA : ℝ) : ℂ) := by
    intro h
    rw [h, apolloniusMoebius_pole] at hL
    exact OnePoint.coe_ne_infty _ hL.symm
  have hR_ne : seamRightComplex i 1 ≠ ((handleMidpoint i - apollA : ℝ) : ℂ) := by
    intro h
    rw [h, apolloniusMoebius_pole] at hR
    exact OnePoint.coe_ne_infty _ hR.symm
  rw [apolloniusMoebius_coe_of_ne i hL_ne] at hL
  rw [apolloniusMoebius_coe_of_ne i hR_ne] at hR
  have hL_c : ((apollA : ℂ) - (seamLeftComplex i 1 - (handleMidpoint i : ℂ))) /
      ((apollA : ℂ) + (seamLeftComplex i 1 - (handleMidpoint i : ℂ))) = (apollR2 : ℂ) :=
    OnePoint.coe_injective hL
  have hR_c : ((apollA : ℂ) - (seamRightComplex i 1 - (handleMidpoint i : ℂ))) /
      ((apollA : ℂ) + (seamRightComplex i 1 - (handleMidpoint i : ℂ))) = (apollR1 : ℂ) :=
    OnePoint.coe_injective hR
  let xL : ℝ := 4 * ((2 * i : ℕ) : ℝ) + 1 / 2 - handleMidpoint i
  let xR : ℝ := 4 * ((2 * i + 1 : ℕ) : ℝ) - 1 / 2 - handleMidpoint i
  have hxL_eq : seamLeftComplex i 1 - (handleMidpoint i : ℂ) = (xL : ℂ) := by
    rw [seamLeftComplex_def]
    simp only [Circle.coe_one, mul_one, xL]
    push_cast; ring
  have hxR_eq : seamRightComplex i 1 - (handleMidpoint i : ℂ) = (xR : ℂ) := by
    rw [seamRightComplex_def]
    simp only [Circle.coe_one, star_one, mul_one, xR]
    push_cast; ring
  have hdenL : apollA + xL ≠ 0 := by
    intro h
    apply hL_ne
    have h1 : (seamLeftComplex i 1 - (handleMidpoint i : ℂ)) = -(apollA : ℂ) := by
      rw [hxL_eq]; exact_mod_cast (show xL = -apollA by linarith)
    push_cast; linear_combination h1
  have hdenR : apollA + xR ≠ 0 := by
    intro h
    apply hR_ne
    have h1 : (seamRightComplex i 1 - (handleMidpoint i : ℂ)) = -(apollA : ℂ) := by
      rw [hxR_eq]; exact_mod_cast (show xR = -apollA by linarith)
    push_cast; linear_combination h1
  rw [hxL_eq, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div] at hL_c
  rw [hxR_eq, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div] at hR_c
  have hL_r : apollA - xL = apollR2 * (apollA + xL) :=
    (div_eq_iff hdenL).mp (Complex.ofReal_injective hL_c)
  have hR_r : apollA - xR = apollR1 * (apollA + xR) :=
    (div_eq_iff hdenR).mp (Complex.ofReal_injective hR_c)
  have hprod : (apollA - xL) * (apollA - xR) = (apollA + xL) * (apollA + xR) := by
    rw [hL_r, hR_r]
    calc apollR2 * (apollA + xL) * (apollR1 * (apollA + xR))
        = (apollR1 * apollR2) * ((apollA + xL) * (apollA + xR)) := by ring
      _ = (apollA + xL) * (apollA + xR) := by rw [apollR1_mul_apollR2, one_mul]
  have hsum : xL + xR = 0 := by
    have hmul : 2 * apollA * (xL + xR) = 0 := by linarith
    have h2a : 2 * apollA ≠ 0 := by linarith [apollA_pos]
    exact (mul_eq_zero.mp hmul).resolve_left h2a
  dsimp only [xL, xR] at hsum
  push_cast at hsum ⊢
  linarith

private lemma diskOffset_le_neg_six_or_six_le {i k : ℕ} (h1 : k ≠ 2 * i) (h2 : k ≠ 2 * i + 1) :
    4 * (k : ℝ) - handleMidpoint i ≤ -6 ∨ 6 ≤ 4 * (k : ℝ) - handleMidpoint i := by
  rw [handleMidpoint_eq]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · left
    have hle : (k : ℝ) + 1 ≤ ((2 * i : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  · right
    have hgt' : 2 * i + 1 < k := lt_of_le_of_ne hgt h2.symm
    have hge : ((2 * i : ℕ) : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hgt'
    linarith

private lemma four_lt_abs_apollA_add_offset {i k : ℕ} (h1 : k ≠ 2 * i) (h2 : k ≠ 2 * i + 1) :
    4 < |apollA + (4 * (k : ℝ) - handleMidpoint i)| := by
  rcases diskOffset_le_neg_six_or_six_le h1 h2 with hle | hge
  · rw [abs_of_neg (by linarith [apollA_lt_two])]
    linarith [apollA_lt_two]
  · rw [abs_of_pos (by linarith [apollA_gt_three_halves])]
    linarith [apollA_gt_three_halves]

private lemma apollDiskDenom_pos {i k : ℕ} (h1 : k ≠ 2 * i) (h2 : k ≠ 2 * i + 1) :
    0 < (apollA + (4 * (k : ℝ) - handleMidpoint i)) ^ 2 - 1 / 4 := by
  have h4 := four_lt_abs_apollA_add_offset h1 h2
  have hsq : (4 : ℝ) ^ 2 < |apollA + (4 * (k : ℝ) - handleMidpoint i)| ^ 2 :=
    pow_lt_pow_left₀ h4 (by norm_num) (by norm_num)
  rw [sq_abs] at hsq
  linarith

private lemma apollDisk_norm_sq_identity (a d : ℝ) (hD : (a + d) ^ 2 - 1 / 4 ≠ 0) (w : ℂ) :
    ‖((a : ℂ) - w) -
        (((a ^ 2 - d ^ 2 + 1 / 4) / ((a + d) ^ 2 - 1 / 4) : ℝ) : ℂ) * ((a : ℂ) + w)‖ ^ 2 -
      (a / ((a + d) ^ 2 - 1 / 4)) ^ 2 * ‖(a : ℂ) + w‖ ^ 2 =
      (4 * a ^ 2 / ((a + d) ^ 2 - 1 / 4)) * (‖w - (d : ℂ)‖ ^ 2 - 1 / 4) := by
  set D : ℝ := (a + d) ^ 2 - 1 / 4
  set c : ℝ := (a ^ 2 - d ^ 2 + 1 / 4) / D
  set r : ℝ := a / D
  have h1 : ‖((a : ℂ) - w) - (c : ℂ) * ((a : ℂ) + w)‖ ^ 2 =
      (a - w.re - c * (a + w.re)) ^ 2 + (-(w.im) - c * w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, mul_re, add_re, ofReal_im, add_im, mul_im, zero_mul, sub_zero,
      sub_im, zero_sub, zero_add]
    ring
  have h2 : ‖(a : ℂ) + w‖ ^ 2 = (a + w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add]
    ring
  have h3 : ‖w - (d : ℂ)‖ ^ 2 = (w.re - d) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    ring
  rw [h1, h2, h3]
  have hD' : D ≠ 0 := hD
  dsimp only [c, r]
  field_simp [hD']
  dsimp only [D]
  ring

private lemma pole_notMem_closedBall_other {i k : ℕ} (h1 : k ≠ 2 * i) (h2 : k ≠ 2 * i + 1) :
    ((handleMidpoint i - apollA : ℝ) : ℂ) ∉ Metric.closedBall ((4 * (k : ℝ) : ℂ)) (1 / 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm, not_le]
  have hsub : ((handleMidpoint i - apollA : ℝ) : ℂ) - (4 * (k : ℝ) : ℂ) =
      ((-(apollA + (4 * (k : ℝ) - handleMidpoint i)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  linarith [four_lt_abs_apollA_add_offset h1 h2]

/-- The Apollonian image radius `apollDiskRadius i k` is strictly positive whenever
`k ≠ 2 * i` and `k ≠ 2 * i + 1`. -/
theorem apollDiskRadius_pos {i k : ℕ} (h1 : k ≠ 2 * i) (h2 : k ≠ 2 * i + 1) :
    0 < apollDiskRadius i k := by
  rw [apollDiskRadius_def]
  exact div_pos apollA_pos (apollDiskDenom_pos h1 h2)

/-- Membership of `apolloniusMoebius i x` in the Euclidean closed disk
`Metric.closedBall (apollDiskCenter i k) (apollDiskRadius i k)` is equivalent to
`x ∈ puncturedSphereDisk k` whenever `k ≠ 2 * i` and `k ≠ 2 * i + 1`. -/
theorem apolloniusMoebius_mem_closedBall_apollDisk_iff {i k : ℕ}
    (h1 : k ≠ 2 * i) (h2 : k ≠ 2 * i + 1) (x : OnePoint ℂ) :
    apolloniusMoebius i x ∈
        ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (apollDiskCenter i k) (apollDiskRadius i k) ↔
      x ∈ puncturedSphereDisk k := by
  have hD_pos : 0 < (apollA + (4 * (k : ℝ) - handleMidpoint i)) ^ 2 - 1 / 4 :=
    apollDiskDenom_pos h1 h2
  have hr_pos : 0 < apollDiskRadius i k := apollDiskRadius_pos h1 h2
  induction x using OnePoint.rec with
  | infty =>
    rw [apolloniusMoebius_infty]
    constructor
    · rintro ⟨w, hw, hw'⟩
      have hweq : w = -1 := OnePoint.coe_injective hw'
      subst hweq
      rw [Metric.mem_closedBall, dist_eq_norm, apollDiskCenter_def, apollDiskRadius_def] at hw
      have hdiff : (-1 : ℂ) -
          (((apollA ^ 2 - (4 * (k : ℝ) - handleMidpoint i) ^ 2 + 1 / 4) /
            ((apollA + (4 * (k : ℝ) - handleMidpoint i)) ^ 2 - 1 / 4) : ℝ) : ℂ) =
          ((-2 * apollA * (apollA + (4 * (k : ℝ) - handleMidpoint i)) /
            ((apollA + (4 * (k : ℝ) - handleMidpoint i)) ^ 2 - 1 / 4) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_sub]
        congr 1
        set D : ℝ := (apollA + (4 * (k : ℝ) - handleMidpoint i)) ^ 2 - 1 / 4
        have hD' : D ≠ 0 := hD_pos.ne'
        field_simp [hD']
        dsimp only [D]
        ring
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hD_pos,
        div_le_div_iff_of_pos_right hD_pos] at hw
      have habs : |-2 * apollA * (apollA + (4 * (k : ℝ) - handleMidpoint i))| =
          2 * apollA * |apollA + (4 * (k : ℝ) - handleMidpoint i)| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos apollA_pos]
      rw [habs] at hw
      nlinarith [apollA_pos, four_lt_abs_apollA_add_offset h1 h2]
    · intro h
      exact absurd h (infty_notMem_puncturedSphereDisk k)
  | coe z =>
    by_cases hpole : z = ((handleMidpoint i - apollA : ℝ) : ℂ)
    · subst hpole
      rw [apolloniusMoebius_pole, puncturedSphereDisk_def]
      constructor
      · rintro ⟨w, -, h⟩
        exact absurd h (OnePoint.coe_ne_infty w)
      · rintro ⟨w, hw, hweq⟩
        have hEq : w = ((handleMidpoint i - apollA : ℝ) : ℂ) := OnePoint.coe_injective hweq
        subst hEq
        exact absurd hw (pole_notMem_closedBall_other h1 h2)
    · rw [apolloniusMoebius_coe_of_ne i hpole, puncturedSphereDisk_def]
      have hden : (apollA : ℂ) + (z - (handleMidpoint i : ℂ)) ≠ 0 := fun h ↦ hpole <| by
        push_cast; linear_combination h
      have hden_pos : 0 < ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖ := norm_pos_iff.mpr hden
      have hfac_pos : 0 < 4 * apollA ^ 2 /
          ((apollA + (4 * (k : ℝ) - handleMidpoint i)) ^ 2 - 1 / 4) := by
        have := apollA_pos
        positivity
      simp only [mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
        dist_eq_norm]
      have hsub_div :
          ((apollA : ℂ) - (z - (handleMidpoint i : ℂ))) /
              ((apollA : ℂ) + (z - (handleMidpoint i : ℂ))) -
            apollDiskCenter i k =
          (((apollA : ℂ) - (z - (handleMidpoint i : ℂ))) -
              apollDiskCenter i k * ((apollA : ℂ) + (z - (handleMidpoint i : ℂ)))) /
            ((apollA : ℂ) + (z - (handleMidpoint i : ℂ))) := by
        rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
      rw [hsub_div, norm_div, div_le_iff₀ hden_pos]
      have hsq_iff :
          ‖((apollA : ℂ) - (z - (handleMidpoint i : ℂ))) -
              apollDiskCenter i k * ((apollA : ℂ) + (z - (handleMidpoint i : ℂ)))‖ ≤
            apollDiskRadius i k * ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖ ↔
          ‖((apollA : ℂ) - (z - (handleMidpoint i : ℂ))) -
              apollDiskCenter i k * ((apollA : ℂ) + (z - (handleMidpoint i : ℂ)))‖ ^ 2 ≤
            (apollDiskRadius i k * ‖(apollA : ℂ) + (z - (handleMidpoint i : ℂ))‖) ^ 2 := by
        constructor
        · intro h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
        · intro h
          exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hr_pos.le hden_pos.le) h
      rw [hsq_iff, mul_pow, ← sub_nonpos, apollDiskCenter_def, apollDiskRadius_def,
        apollDisk_norm_sq_identity apollA (4 * (k : ℝ) - handleMidpoint i) hD_pos.ne'
          (z - (handleMidpoint i : ℂ))]
      have hz_eq : (z - (handleMidpoint i : ℂ)) - ((4 * (k : ℝ) - handleMidpoint i : ℝ) : ℂ) =
          z - (4 * (k : ℝ) : ℂ) := by
        push_cast; ring
      rw [hz_eq]
      constructor
      · intro h
        have hle : ‖z - (4 * (k : ℝ) : ℂ)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hle
      · intro h
        have hle : ‖z - (4 * (k : ℝ) : ℂ)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
        nlinarith

/-- For `k ≠ 2 * i` and `k ≠ 2 * i + 1`, the Apollonian Möbius map `apolloniusMoebius i` maps
`puncturedSphereDisk k` onto the Euclidean closed disk
`Metric.closedBall (apollDiskCenter i k) (apollDiskRadius i k)` in `ℂ ⊆ OnePoint ℂ`. -/
theorem apolloniusMoebius_image_puncturedSphereDisk {i k : ℕ}
    (h1 : k ≠ 2 * i) (h2 : k ≠ 2 * i + 1) :
    apolloniusMoebius i '' puncturedSphereDisk k =
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (apollDiskCenter i k) (apollDiskRadius i k) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (apolloniusMoebius_mem_closedBall_apollDisk_iff h1 h2 x).mpr hx
  · intro hy
    refine ⟨(apolloniusMoebius i).symm y, ?_, (apolloniusMoebius i).apply_symm_apply y⟩
    exact (apolloniusMoebius_mem_closedBall_apollDisk_iff h1 h2 _).mp
      (by rwa [(apolloniusMoebius i).apply_symm_apply])

/-- Every non-handle Apollonian image disk
`Metric.closedBall (apollDiskCenter i k) (apollDiskRadius i k)` (`k ≠ 2 * i`, `k ≠ 2 * i + 1`)
is contained in the open slit annulus `slitOpenAnnulus`. -/
theorem closedBall_apollDisk_subset_slitOpenAnnulus {i k : ℕ}
    (h1 : k ≠ 2 * i) (h2 : k ≠ 2 * i + 1) :
    Metric.closedBall (apollDiskCenter i k) (apollDiskRadius i k) ⊆ slitOpenAnnulus := by
  intro w hw
  have hw_img : (w : OnePoint ℂ) ∈ apolloniusMoebius i '' puncturedSphereDisk k := by
    rw [apolloniusMoebius_image_puncturedSphereDisk h1 h2]
    exact ⟨w, hw, rfl⟩
  rcases hw_img with ⟨x, hx, hxw⟩
  have hmem : apolloniusMoebius i x ∈ ((↑) : ℂ → OnePoint ℂ) '' slitOpenAnnulus := by
    rw [apolloniusMoebius_mem_slitOpenAnnulus_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h2i
      have hdisj := pairwise_disjoint_puncturedSphereDisk h1
      exact Set.disjoint_left.mp hdisj hx (by rwa [puncturedSphereDisk_def])
    · intro h2i1
      have hdisj := pairwise_disjoint_puncturedSphereDisk h2
      exact Set.disjoint_left.mp hdisj hx (by rwa [puncturedSphereDisk_def])
    · rintro ⟨_, ⟨t, rfl⟩, hxt⟩
      rw [puncturedSphereDisk_def] at hx
      rcases hx with ⟨z, hz, hzx⟩
      have hzt : handleLongitudeSeg i t = z := OnePoint.coe_injective (hxt.trans hzx.symm)
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hre : |z.re - 4 * (k : ℝ)| ≤ 1 / 2 := by
        simpa using (Complex.abs_re_le_norm (z - (4 * (k : ℝ) : ℂ))).trans hz
      have hlon : z.re = 4 * ((2 * i : ℕ) : ℝ) + 1 / 2 + 3 * (t : ℝ) := by
        rw [← hzt, handleLongitudeSeg_def, Complex.ofReal_re]
      have hbounds : 4 * ((2 * i : ℕ) : ℝ) + 1 / 2 ≤ z.re ∧
          z.re ≤ 4 * ((2 * i : ℕ) : ℝ) + 7 / 2 := by
        rw [hlon]; constructor <;> linarith [t.2.1, t.2.2]
      rcases diskOffset_le_neg_six_or_six_le h1 h2 with hle | hge
      · rw [handleMidpoint_eq] at hle
        linarith [(abs_le.mp hre).2]
      · rw [handleMidpoint_eq] at hge
        linarith [(abs_le.mp hre).1]
  rw [hxw] at hmem
  rcases hmem with ⟨u, hu, huw⟩
  rwa [← OnePoint.coe_injective huw]

/-- Distinct non-handle Apollonian image disks are disjoint. -/
theorem disjoint_closedBall_apollDisk {i k₁ k₂ : ℕ}
    (h1a : k₁ ≠ 2 * i) (h1b : k₁ ≠ 2 * i + 1)
    (h2a : k₂ ≠ 2 * i) (h2b : k₂ ≠ 2 * i + 1)
    (hne : k₁ ≠ k₂) :
    Disjoint (Metric.closedBall (apollDiskCenter i k₁) (apollDiskRadius i k₁))
      (Metric.closedBall (apollDiskCenter i k₂) (apollDiskRadius i k₂)) := by
  have hdisj : Disjoint (apolloniusMoebius i '' puncturedSphereDisk k₁)
      (apolloniusMoebius i '' puncturedSphereDisk k₂) :=
    Set.disjoint_image_of_injective (apolloniusMoebius i).injective
      (pairwise_disjoint_puncturedSphereDisk hne)
  rw [apolloniusMoebius_image_puncturedSphereDisk h1a h1b,
    apolloniusMoebius_image_puncturedSphereDisk h2a h2b] at hdisj
  rw [Set.disjoint_left]
  intro w hw1 hw2
  exact Set.disjoint_left.mp hdisj ⟨w, hw1, rfl⟩ ⟨w, hw2, rfl⟩

end TopologicalSpace

end
