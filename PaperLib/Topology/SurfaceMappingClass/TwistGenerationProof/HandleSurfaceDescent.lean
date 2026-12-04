module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceSeams
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.PuncturedSphereGen

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Radial Disk-Complement Homeomorphism and Braid-Twist Descent to `HandleSurface g`

Establishes the radial homeomorphism
`puncturedSphereDiskComplHomeoCenters : ↥((⋃ k < N, D_k)ᶜ) ≃ₜ ↥(sphereCompl N)` and constructs the
descent `handleSurfaceDescend` / `handleSurfaceDescendCollar` of disk-fixing homeomorphisms and
annular collars (including `braidTwistCollar` and `braidTwistHomeomorph`) to `HandleSurface g`.

## Main declarations

- `TopologicalSpace.puncturedSphereDiskComplHomeoCenters`
- `TopologicalSpace.handleSurfaceDescend`, `TopologicalSpace.handleSurfaceDescend_handleQuot`,
  `TopologicalSpace.handleSurfaceDescend_fixes_seam`
- `TopologicalSpace.handleSurfaceDescendCollar`,
  `TopologicalSpace.isAnnularCollar_handleSurfaceDescendCollar`,
  `TopologicalSpace.twistHomeomorph_handleSurfaceDescendCollar`,
  `TopologicalSpace.twistHomeomorph_descend_braidTwistCollar`
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Radial Homeomorphism `(⋃ k < N, D_k)ᶜ ≃ₜ sphereCompl N` -/

section RadialHomeo

/-- Radial expansion map on `ℂ` stretching each punctured annulus `1/2 < ‖z - 4k‖ < 1` onto
`0 < ‖z - 4k‖ < 1`. -/
def radExpand (N : ℕ) (z : ℂ) : ℂ :=
  z - ∑ k : Fin N,
    (((max (0 : ℝ) (1 - ‖z - (4 * (k.1 : ℝ) : ℂ)‖) / ‖z - (4 * (k.1 : ℝ) : ℂ)‖) : ℝ) : ℂ) *
      (z - (4 * (k.1 : ℝ) : ℂ))

/-- Radial compression map on `ℂ` inverse to `radExpand`, sending `0 < ‖z - 4k‖ < 1` onto
`1/2 < ‖z - 4k‖ < 1`. -/
def radCompress (N : ℕ) (z : ℂ) : ℂ :=
  z + ∑ k : Fin N,
    ((((max (0 : ℝ) (1 - ‖z - (4 * (k.1 : ℝ) : ℂ)‖) / 2) / ‖z - (4 * (k.1 : ℝ) : ℂ)‖) : ℝ) : ℂ) *
      (z - (4 * (k.1 : ℝ) : ℂ))

lemma radExpand_eq_of_lt {N : ℕ} {z : ℂ} {k₀ : Fin N}
    (hk₀ : ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ < 1) :
    radExpand N z = (4 * (k₀.1 : ℝ) : ℂ) +
      (((2 * ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ - 1) / ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ : ℝ) : ℂ) *
        (z - (4 * (k₀.1 : ℝ) : ℂ)) := by
  unfold radExpand
  have hsum : ∑ k : Fin N,
      (((max (0 : ℝ) (1 - ‖z - (4 * (k.1 : ℝ) : ℂ)‖) / ‖z - (4 * (k.1 : ℝ) : ℂ)‖) : ℝ) : ℂ) *
        (z - (4 * (k.1 : ℝ) : ℂ)) =
      ((((1 - ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖) / ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖) : ℝ) : ℂ) *
        (z - (4 * (k₀.1 : ℝ) : ℂ)) := by
    rw [Finset.sum_eq_single k₀]
    · rw [max_eq_right (by linarith)]
    · intro k _ hne
      have hgt := sub_lt_norm_of_norm_sub_lt (Fin.val_ne_of_ne hne.symm) hk₀
      rw [max_eq_left (by linarith), zero_div, Complex.ofReal_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [hsum]
  by_cases hr0 : ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ = 0
  · have hz : z = (4 * (k₀.1 : ℝ) : ℂ) := sub_eq_zero.mp (norm_eq_zero.mp hr0)
    rw [hz]; simp
  · have h1 : z - ((((1 - ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖) /
        ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ : ℝ) : ℂ)) * (z - (4 * (k₀.1 : ℝ) : ℂ)) =
        (4 * (k₀.1 : ℝ) : ℂ) + (1 - ((((1 - ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖) /
          ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ : ℝ) : ℂ))) * (z - (4 * (k₀.1 : ℝ) : ℂ)) := by ring
    rw [h1]; congr 2
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1
    field_simp [hr0]; ring

lemma radExpand_eq_self_of_ge {N : ℕ} {z : ℂ}
    (hge : ∀ k : Fin N, (1 : ℝ) ≤ ‖z - (4 * (k.1 : ℝ) : ℂ)‖) :
    radExpand N z = z := by
  unfold radExpand
  have hsum : ∑ k : Fin N,
      (((max (0 : ℝ) (1 - ‖z - (4 * (k.1 : ℝ) : ℂ)‖) / ‖z - (4 * (k.1 : ℝ) : ℂ)‖) : ℝ) : ℂ) *
        (z - (4 * (k.1 : ℝ) : ℂ)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [max_eq_left (by linarith [hge k]), zero_div, Complex.ofReal_zero, zero_mul]
  rw [hsum, sub_zero]

lemma radCompress_eq_of_lt {N : ℕ} {z : ℂ} {k₀ : Fin N}
    (hk₀ : ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ < 1) :
    radCompress N z = (4 * (k₀.1 : ℝ) : ℂ) +
      ((((‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ + 1) / 2) / ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ : ℝ) : ℂ) *
        (z - (4 * (k₀.1 : ℝ) : ℂ)) := by
  unfold radCompress
  have hsum : ∑ k : Fin N,
      ((((max (0 : ℝ) (1 - ‖z - (4 * (k.1 : ℝ) : ℂ)‖) / 2) /
        ‖z - (4 * (k.1 : ℝ) : ℂ)‖) : ℝ) : ℂ) * (z - (4 * (k.1 : ℝ) : ℂ)) =
      (((((1 - ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖) / 2) /
        ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖) : ℝ) : ℂ) * (z - (4 * (k₀.1 : ℝ) : ℂ)) := by
    rw [Finset.sum_eq_single k₀]
    · rw [max_eq_right (by linarith)]
    · intro k _ hne
      have hgt := sub_lt_norm_of_norm_sub_lt (Fin.val_ne_of_ne hne.symm) hk₀
      rw [max_eq_left (by linarith), zero_div, zero_div, Complex.ofReal_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [hsum]
  by_cases hr0 : ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ = 0
  · have hz : z = (4 * (k₀.1 : ℝ) : ℂ) := sub_eq_zero.mp (norm_eq_zero.mp hr0)
    rw [hz]; simp
  · have h1 : z + (((((1 - ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖) / 2) /
        ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ : ℝ) : ℂ)) * (z - (4 * (k₀.1 : ℝ) : ℂ)) =
        (4 * (k₀.1 : ℝ) : ℂ) + (1 + (((((1 - ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖) / 2) /
          ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ : ℝ) : ℂ))) * (z - (4 * (k₀.1 : ℝ) : ℂ)) := by ring
    rw [h1]; congr 2
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]; congr 1
    field_simp [hr0]; ring

lemma radCompress_eq_self_of_ge {N : ℕ} {z : ℂ}
    (hge : ∀ k : Fin N, (1 : ℝ) ≤ ‖z - (4 * (k.1 : ℝ) : ℂ)‖) :
    radCompress N z = z := by
  unfold radCompress
  have hsum : ∑ k : Fin N,
      ((((max (0 : ℝ) (1 - ‖z - (4 * (k.1 : ℝ) : ℂ)‖) / 2) /
        ‖z - (4 * (k.1 : ℝ) : ℂ)‖) : ℝ) : ℂ) * (z - (4 * (k.1 : ℝ) : ℂ)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [max_eq_left (by linarith [hge k]), zero_div, zero_div, Complex.ofReal_zero, zero_mul]
  rw [hsum, add_zero]

/-- Radial homeomorphism expanding the complement of the `N` closed radius-`1 / 2` disks around
`4k` (`k < N`) onto the complement `sphereCompl N` of their `N` centers in `OnePoint ℂ`. -/
def puncturedSphereDiskComplHomeoCenters (N : ℕ) :
    ↥((⋃ k : Fin N, puncturedSphereDisk k.1)ᶜ) ≃ₜ ↥(sphereCompl N) := by
  have hmem_disk_iff (z : ℂ) : (z : OnePoint ℂ) ∈ (⋃ k : Fin N, puncturedSphereDisk k.1)ᶜ ↔
      ∀ k : Fin N, (1 / 2 : ℝ) < ‖z - (4 * (k.1 : ℝ) : ℂ)‖ := by
    simp only [mem_compl_iff, mem_iUnion, puncturedSphereDisk_def, mem_image, Metric.mem_closedBall,
      Complex.dist_eq, OnePoint.coe_eq_coe, exists_eq_right, not_exists, not_le]
  have hmem_ctr_iff (z : ℂ) : (z : OnePoint ℂ) ∈ sphereCompl N ↔
      ∀ k : Fin N, z ≠ (4 * (k.1 : ℝ) : ℂ) := by
    simp only [mem_sphereCompl_iff, puncturedSphereCenter_def, ne_eq, OnePoint.coe_eq_coe]
  let toRaw : OnePoint ℂ → OnePoint ℂ := fun p ↦ OnePoint.elim p OnePoint.infty fun z ↦
    (radExpand N z : OnePoint ℂ)
  let invRaw : OnePoint ℂ → OnePoint ℂ := fun p ↦ OnePoint.elim p OnePoint.infty fun z ↦
    (radCompress N z : OnePoint ℂ)
  have hto_mem : ∀ x : ↥((⋃ k : Fin N, puncturedSphereDisk k.1)ᶜ), toRaw x.1 ∈ sphereCompl N := by
    rintro ⟨x1, hx1⟩
    induction x1 using OnePoint.rec with
    | infty =>
      rw [mem_sphereCompl_iff]; intro k; exact (puncturedSphereCenter_ne_infty k.1).symm
    | coe z =>
      have hz := (hmem_disk_iff z).mp hx1
      change (radExpand N z : OnePoint ℂ) ∈ sphereCompl N
      rw [hmem_ctr_iff]; intro k
      by_cases hex : ∃ k₀ : Fin N, ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ < 1
      · obtain ⟨k₀, hk₀⟩ := hex
        have hr : 1 / 2 < ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ := hz k₀
        have hnr : ‖radExpand N z - (4 * (k₀.1 : ℝ) : ℂ)‖ = 2 * ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ - 1 := by
          rw [radExpand_eq_of_lt hk₀, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
            div_mul_cancel₀ _ (by linarith)]
        by_cases hk : k = k₀
        · subst hk; intro h0; rw [h0, sub_self, norm_zero] at hnr; linarith
        · have hlt1 : ‖radExpand N z - (4 * (k₀.1 : ℝ) : ℂ)‖ < 1 := by rw [hnr]; linarith
          have hgt := sub_lt_norm_of_norm_sub_lt (Fin.val_ne_of_ne (Ne.symm hk)) hlt1
          intro h0; rw [h0, sub_self, norm_zero] at hgt; linarith
      · push Not at hex
        rw [radExpand_eq_self_of_ge hex]
        intro h0; have := hz k; rw [h0, sub_self, norm_zero] at this; norm_num at this
  have hinv_mem : ∀ y : ↥(sphereCompl N), invRaw y.1 ∈ (⋃ k : Fin N, puncturedSphereDisk k.1)ᶜ := by
    rintro ⟨y1, hy1⟩
    induction y1 using OnePoint.rec with
    | infty =>
      intro hmem; rcases mem_iUnion.mp hmem with ⟨k, hk⟩
      exact infty_notMem_puncturedSphereDisk k.1 hk
    | coe z =>
      have hz := (hmem_ctr_iff z).mp hy1
      change (radCompress N z : OnePoint ℂ) ∈ (⋃ k : Fin N, puncturedSphereDisk k.1)ᶜ
      rw [hmem_disk_iff]; intro k
      by_cases hex : ∃ k₀ : Fin N, ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ < 1
      · obtain ⟨k₀, hk₀⟩ := hex
        have hr : 0 < ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz k₀))
        have hnr : ‖radCompress N z - (4 * (k₀.1 : ℝ) : ℂ)‖ =
            (‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ + 1) / 2 := by
          rw [radCompress_eq_of_lt hk₀, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (by linarith) hr.le), div_mul_cancel₀ _ hr.ne']
        change (1 / 2 : ℝ) < ‖radCompress N z - (4 * (k.1 : ℝ) : ℂ)‖
        by_cases hk : k = k₀
        · subst hk; rw [hnr]; linarith
        · have hlt1 : ‖radCompress N z - (4 * (k₀.1 : ℝ) : ℂ)‖ < 1 := by rw [hnr]; linarith
          linarith [sub_lt_norm_of_norm_sub_lt (Fin.val_ne_of_ne (Ne.symm hk)) hlt1]
      · push Not at hex
        rw [radCompress_eq_self_of_ge hex]; linarith [hex k]
  have hleft : ∀ x : ↥((⋃ k : Fin N, puncturedSphereDisk k.1)ᶜ), invRaw (toRaw x.1) = x.1 := by
    rintro ⟨x1, hx1⟩
    induction x1 using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change (radCompress N (radExpand N z) : OnePoint ℂ) = (z : OnePoint ℂ)
      congr 1
      have hz := (hmem_disk_iff z).mp hx1
      by_cases hex : ∃ k₀ : Fin N, ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ < 1
      · obtain ⟨k₀, hk₀⟩ := hex
        have hr : 1 / 2 < ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ := hz k₀
        have hnr : ‖radExpand N z - (4 * (k₀.1 : ℝ) : ℂ)‖ = 2 * ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ - 1 := by
          rw [radExpand_eq_of_lt hk₀, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
            div_mul_cancel₀ _ (by linarith)]
        rw [radCompress_eq_of_lt (show ‖radExpand N z - (4 * (k₀.1 : ℝ) : ℂ)‖ < 1 by linarith),
          hnr, radExpand_eq_of_lt hk₀, add_sub_cancel_left, ← mul_assoc]
        have hcoef : ((((2 * ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ - 1 + 1) / 2) /
            (2 * ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ - 1) : ℝ) : ℂ) *
            (((2 * ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ - 1) / ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_one]; congr 1
          have h1 : 2 * ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ - 1 ≠ 0 := by linarith
          have h2 : ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ ≠ 0 := by linarith
          field_simp [h1, h2]; ring
        rw [hcoef, one_mul, add_sub_cancel]
      · push Not at hex
        rw [radExpand_eq_self_of_ge hex, radCompress_eq_self_of_ge hex]
  have hright : ∀ y : ↥(sphereCompl N), toRaw (invRaw y.1) = y.1 := by
    rintro ⟨y1, hy1⟩
    induction y1 using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change (radExpand N (radCompress N z) : OnePoint ℂ) = (z : OnePoint ℂ)
      congr 1
      have hz := (hmem_ctr_iff z).mp hy1
      by_cases hex : ∃ k₀ : Fin N, ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ < 1
      · obtain ⟨k₀, hk₀⟩ := hex
        have hr : 0 < ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz k₀))
        have hnr : ‖radCompress N z - (4 * (k₀.1 : ℝ) : ℂ)‖ =
            (‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ + 1) / 2 := by
          rw [radCompress_eq_of_lt hk₀, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (by linarith) hr.le), div_mul_cancel₀ _ hr.ne']
        rw [radExpand_eq_of_lt (show ‖radCompress N z - (4 * (k₀.1 : ℝ) : ℂ)‖ < 1 by linarith),
          hnr, radCompress_eq_of_lt hk₀, add_sub_cancel_left, ← mul_assoc]
        have hcoef : (((2 * ((‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ + 1) / 2) - 1) /
            ((‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ + 1) / 2) : ℝ) : ℂ) *
            ((((‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ + 1) / 2) / ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ : ℝ) : ℂ) =
            1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_one]; congr 1
          have h1 : ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ + 1 ≠ 0 := by linarith
          field_simp [h1, hr.ne']; ring
        rw [hcoef, one_mul, add_sub_cancel]
      · push Not at hex
        rw [radCompress_eq_self_of_ge hex, radExpand_eq_self_of_ge hex]
  have hge_large (z : ℂ) (hz : 4 * (N : ℝ) + 2 < ‖z‖) (k : Fin N) :
      (1 : ℝ) ≤ ‖z - (4 * (k.1 : ℝ) : ℂ)‖ := by
    have hk : (k.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.2.le
    have htri := norm_sub_norm_le z (4 * (k.1 : ℝ) : ℂ)
    have hnk : ‖(4 * (k.1 : ℝ) : ℂ)‖ = 4 * (k.1 : ℝ) := by
      rw [show (4 * (k.1 : ℝ) : ℂ) = ((4 * (k.1 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnk] at htri; linarith
  have hto_cont : Continuous (fun x : ↥((⋃ k : Fin N, puncturedSphereDisk k.1)ᶜ) ↦ toRaw x.1) := by
    rw [continuous_iff_continuousAt]; rintro ⟨x1, hx1⟩
    induction x1 using OnePoint.rec with
    | coe z =>
      have hz := (hmem_disk_iff z).mp hx1
      have hcont : ContinuousAt toRaw (z : OnePoint ℂ) := by
        rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := z)]
        have hcomp : toRaw ∘ (OnePoint.some : ℂ → OnePoint ℂ) = fun z' ↦
            (radExpand N z' : OnePoint ℂ) := rfl
        rw [hcomp]
        refine OnePoint.continuous_coe.continuousAt.comp ?_
        have hterm (k : Fin N) : ContinuousAt (fun z' : ℂ ↦
            (((max (0 : ℝ) (1 - ‖z' - (4 * (k.1 : ℝ) : ℂ)‖) /
              ‖z' - (4 * (k.1 : ℝ) : ℂ)‖) : ℝ) : ℂ) * (z' - (4 * (k.1 : ℝ) : ℂ))) z := by
          have hne : ‖z - (4 * (k.1 : ℝ) : ℂ)‖ ≠ 0 := by linarith [hz k]
          refine (Complex.continuous_ofReal.continuousAt.comp ?_).mul
            (continuousAt_id.sub continuousAt_const)
          exact (by fun_prop : ContinuousAt (fun z' : ℂ ↦
            max (0 : ℝ) (1 - ‖z' - (4 * (k.1 : ℝ) : ℂ)‖)) z).div (by fun_prop) hne
        have hsum_cont : ContinuousAt (fun z' : ℂ ↦ ∑ k : Fin N,
            (((max (0 : ℝ) (1 - ‖z' - (4 * (k.1 : ℝ) : ℂ)‖) /
              ‖z' - (4 * (k.1 : ℝ) : ℂ)‖) : ℝ) : ℂ) * (z' - (4 * (k.1 : ℝ) : ℂ))) z := by
          refine Finset.induction_on (Finset.univ : Finset (Fin N))
            (by simp [continuousAt_const]) fun k s hks ih ↦ ?_
          simp only [Finset.sum_insert hks]
          exact ContinuousAt.add (hterm k) ih
        exact continuousAt_id.sub hsum_cont
      exact ContinuousAt.comp (g := toRaw) hcont continuous_subtype_val.continuousAt
    | infty =>
      have hV : OnePoint.some '' (Metric.closedBall (0 : ℂ) (4 * (N : ℝ) + 2))ᶜ ∪
          {OnePoint.infty} ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) :=
        OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
      have hcont : ContinuousAt toRaw (OnePoint.infty : OnePoint ℂ) := by
        refine continuousAt_id.congr (Filter.eventually_of_mem hV fun q hq ↦ ?_)
        induction q using OnePoint.rec with
        | infty => rfl
        | coe z =>
          rcases hq with ⟨z', hz', heq⟩ | hinf
          · rw [OnePoint.coe_eq_coe.mp heq] at hz'
            have hzgt : 4 * (N : ℝ) + 2 < ‖z‖ := by simpa [Metric.mem_closedBall] using hz'
            change (z : OnePoint ℂ) = (radExpand N z : OnePoint ℂ)
            rw [radExpand_eq_self_of_ge (hge_large z hzgt)]
          · exact absurd hinf (OnePoint.coe_ne_infty z)
      exact ContinuousAt.comp (g := toRaw) hcont continuous_subtype_val.continuousAt
  have hinv_cont : Continuous (fun y : ↥(sphereCompl N) ↦ invRaw y.1) := by
    rw [continuous_iff_continuousAt]; rintro ⟨y1, hy1⟩
    induction y1 using OnePoint.rec with
    | coe z =>
      have hz := (hmem_ctr_iff z).mp hy1
      have hcont : ContinuousAt invRaw (z : OnePoint ℂ) := by
        rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := z)]
        have hcomp : invRaw ∘ (OnePoint.some : ℂ → OnePoint ℂ) = fun z' ↦
            (radCompress N z' : OnePoint ℂ) := rfl
        rw [hcomp]
        refine OnePoint.continuous_coe.continuousAt.comp ?_
        have hterm (k : Fin N) : ContinuousAt (fun z' : ℂ ↦
            ((((max (0 : ℝ) (1 - ‖z' - (4 * (k.1 : ℝ) : ℂ)‖) / 2) /
              ‖z' - (4 * (k.1 : ℝ) : ℂ)‖) : ℝ) : ℂ) * (z' - (4 * (k.1 : ℝ) : ℂ))) z := by
          have hne : ‖z - (4 * (k.1 : ℝ) : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz k))
          refine (Complex.continuous_ofReal.continuousAt.comp ?_).mul
            (continuousAt_id.sub continuousAt_const)
          exact ((by fun_prop : ContinuousAt (fun z' : ℂ ↦
            max (0 : ℝ) (1 - ‖z' - (4 * (k.1 : ℝ) : ℂ)‖) / 2) z)).div (by fun_prop) hne
        have hsum_cont : ContinuousAt (fun z' : ℂ ↦ ∑ k : Fin N,
            ((((max (0 : ℝ) (1 - ‖z' - (4 * (k.1 : ℝ) : ℂ)‖) / 2) /
              ‖z' - (4 * (k.1 : ℝ) : ℂ)‖) : ℝ) : ℂ) * (z' - (4 * (k.1 : ℝ) : ℂ))) z := by
          refine Finset.induction_on (Finset.univ : Finset (Fin N))
            (by simp [continuousAt_const]) fun k s hks ih ↦ ?_
          simp only [Finset.sum_insert hks]
          exact ContinuousAt.add (hterm k) ih
        exact continuousAt_id.add hsum_cont
      exact ContinuousAt.comp (g := invRaw) hcont continuous_subtype_val.continuousAt
    | infty =>
      have hV : OnePoint.some '' (Metric.closedBall (0 : ℂ) (4 * (N : ℝ) + 2))ᶜ ∪
          {OnePoint.infty} ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) :=
        OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
      have hcont : ContinuousAt invRaw (OnePoint.infty : OnePoint ℂ) := by
        refine continuousAt_id.congr (Filter.eventually_of_mem hV fun q hq ↦ ?_)
        induction q using OnePoint.rec with
        | infty => rfl
        | coe z =>
          rcases hq with ⟨z', hz', heq⟩ | hinf
          · rw [OnePoint.coe_eq_coe.mp heq] at hz'
            have hzgt : 4 * (N : ℝ) + 2 < ‖z‖ := by simpa [Metric.mem_closedBall] using hz'
            change (z : OnePoint ℂ) = (radCompress N z : OnePoint ℂ)
            rw [radCompress_eq_self_of_ge (hge_large z hzgt)]
          · exact absurd hinf (OnePoint.coe_ne_infty z)
      exact ContinuousAt.comp (g := invRaw) hcont continuous_subtype_val.continuousAt
  exact
    { toFun := fun x ↦ ⟨toRaw x.1, hto_mem x⟩
      invFun := fun y ↦ ⟨invRaw y.1, hinv_mem y⟩
      left_inv := fun x ↦ Subtype.ext (hleft x)
      right_inv := fun y ↦ Subtype.ext (hright y)
      continuous_toFun := hto_cont.subtype_mk _
      continuous_invFun := hinv_cont.subtype_mk _ }

end RadialHomeo

/-! ### Section 2: Descent of Disk-Fixing Homeomorphisms and Annular Collars -/

section Descent

lemma mapsTo_handleDomain_of_fixes_disks {g : ℕ} (f : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hf : ∀ x ∈ ⋃ k : Fin (2 * g), puncturedSphereDisk k.1, f x = x) {x : OnePoint ℂ}
    (hx : x ∈ handleDomain g) : f x ∈ handleDomain g := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨k, hk⟩
  have hdisk : f x ∈ ⋃ j : Fin (2 * g), puncturedSphereDisk j.1 :=
    mem_iUnion.mpr ⟨k, puncturedSphereOpenDisk_subset_disk k.1 hk⟩
  have hfx : f (f x) = f x := hf (f x) hdisk
  have heq : f x = x := f.injective hfx
  rw [heq] at hk
  exact hx (mem_iUnion.mpr ⟨k, hk⟩)

lemma symm_fixes_disks {g : ℕ} (f : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hf : ∀ x ∈ ⋃ k : Fin (2 * g), puncturedSphereDisk k.1, f x = x) :
    ∀ x ∈ ⋃ k : Fin (2 * g), puncturedSphereDisk k.1, f.symm x = x := fun x hx ↦
  f.injective ((f.apply_symm_apply x).trans (hf x hx).symm)

lemma respects_rel_of_fixes_disks {g : ℕ} (f : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hf : ∀ x ∈ ⋃ k : Fin (2 * g), puncturedSphereDisk k.1, f x = x) {x y : handleDomain g}
    (h : handleGluingRel g x y) :
    handleGluingRel g ⟨f x.1, mapsTo_handleDomain_of_fixes_disks f hf x.2⟩
      ⟨f y.1, mapsTo_handleDomain_of_fixes_disks f hf y.2⟩ := by
  have hL (i : Fin g) (u : Circle) : f (seamLeftPt i.1 u) = seamLeftPt i.1 u := by
    refine hf _ (mem_iUnion.mpr ⟨⟨2 * i.1, by omega⟩, ?_⟩)
    rw [seamLeftPt_def, seamLeftComplex_def, puncturedSphereDisk_def]
    refine ⟨_, ?_, rfl⟩
    rw [Metric.mem_closedBall, Complex.dist_eq, add_sub_cancel_left, norm_mul, Circle.norm_coe,
      mul_one]
    norm_num
  have hR (i : Fin g) (u : Circle) : f (seamRightPt i.1 u) = seamRightPt i.1 u := by
    refine hf _ (mem_iUnion.mpr ⟨⟨2 * i.1 + 1, by omega⟩, ?_⟩)
    rw [seamRightPt_def, seamRightComplex_def, puncturedSphereDisk_def]
    refine ⟨_, ?_, rfl⟩
    rw [Metric.mem_closedBall, Complex.dist_eq, sub_sub_cancel_left, norm_neg, norm_mul,
      norm_star, Circle.norm_coe, mul_one]
    norm_num
  rcases h with rfl | ⟨i, u, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, u, Or.inl ⟨by change f x.1 = seamLeftPt i.1 u; rw [hx, hL],
      by change f y.1 = seamRightPt i.1 u; rw [hy, hR]⟩⟩
  · exact Or.inr ⟨i, u, Or.inr ⟨by change f x.1 = seamRightPt i.1 u; rw [hx, hR],
      by change f y.1 = seamLeftPt i.1 u; rw [hy, hL]⟩⟩

/-- Descend any self-homeomorphism `f : OnePoint ℂ ≃ₜ OnePoint ℂ` fixing the `2g` closed disks
`⋃ k < 2g, puncturedSphereDisk k` pointwise to a self-homeomorphism of `HandleSurface g`. -/
def handleSurfaceDescend (g : ℕ) (f : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hf : ∀ x ∈ ⋃ k : Fin (2 * g), puncturedSphereDisk k.1, f x = x) :
    HandleSurface g ≃ₜ HandleSurface g where
  toFun := Quotient.lift (fun x : handleDomain g ↦
    handleQuot g ⟨f x.1, mapsTo_handleDomain_of_fixes_disks f hf x.2⟩)
    (fun _ _ h ↦ Quotient.sound (respects_rel_of_fixes_disks f hf h))
  invFun := Quotient.lift (fun x : handleDomain g ↦
    handleQuot g
      ⟨f.symm x.1, mapsTo_handleDomain_of_fixes_disks f.symm (symm_fixes_disks f hf) x.2⟩)
    (fun _ _ h ↦ Quotient.sound (respects_rel_of_fixes_disks f.symm (symm_fixes_disks f hf) h))
  left_inv := fun q ↦ by
    obtain ⟨x, rfl⟩ := handleQuot_surjective g q
    exact congrArg (handleQuot g) (Subtype.ext (f.left_inv x.1))
  right_inv := fun q ↦ by
    obtain ⟨x, rfl⟩ := handleQuot_surjective g q
    exact congrArg (handleQuot g) (Subtype.ext (f.right_inv x.1))
  continuous_toFun := (isQuotientMap_handleQuot g).continuous_iff.mpr <|
    (continuous_handleQuot g).comp ((f.continuous.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (isQuotientMap_handleQuot g).continuous_iff.mpr <|
    (continuous_handleQuot g).comp ((f.symm.continuous.comp continuous_subtype_val).subtype_mk _)

@[simp]
theorem handleSurfaceDescend_handleQuot (g : ℕ) (f : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hf : ∀ x ∈ ⋃ k : Fin (2 * g), puncturedSphereDisk k.1, f x = x) (x : handleDomain g) :
    handleSurfaceDescend g f hf (handleQuot g x) =
      handleQuot g ⟨f x.1, mapsTo_handleDomain_of_fixes_disks f hf x.2⟩ := rfl

theorem handleSurfaceDescend_fixes_seam (g : ℕ) (f : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hf : ∀ x ∈ ⋃ k : Fin (2 * g), puncturedSphereDisk k.1, f x = x) (i : Fin g)
    {q : HandleSurface g} (hq : q ∈ handleSeamCurve g i) :
    handleSurfaceDescend g f hf q = q := by
  obtain ⟨u, rfl⟩ := mem_handleSeamCurve_iff.mp hq
  rw [handleSurfaceDescend_handleQuot]
  apply congrArg (handleQuot g); apply Subtype.ext
  refine hf _ (mem_iUnion.mpr ⟨⟨2 * i.1, by omega⟩, ?_⟩)
  change seamLeftPt i.1 u ∈ puncturedSphereDisk (2 * i.1)
  rw [seamLeftPt_def, seamLeftComplex_def, puncturedSphereDisk_def]
  refine ⟨_, ?_, rfl⟩
  rw [Metric.mem_closedBall, Complex.dist_eq, add_sub_cancel_left, norm_mul, Circle.norm_coe,
    mul_one]
  norm_num

/-- Descend an annular collar `ι : C(CompactAnnulus, OnePoint ℂ)` disjoint from the `2g` closed
disks to an annular collar on `HandleSurface g`. -/
def handleSurfaceDescendCollar (g : ℕ) (ι : C(CompactAnnulus, OnePoint ℂ))
    (hdisj : Disjoint (Set.range ι) (⋃ k : Fin (2 * g), puncturedSphereDisk k.1)) :
    C(CompactAnnulus, HandleSurface g) where
  toFun p := handleComplDisksIncl g ⟨ι p, Set.disjoint_left.mp hdisj ⟨p, rfl⟩⟩
  continuous_toFun :=
    (isOpenEmbedding_handleComplDisksIncl g).continuous.comp (ι.continuous.subtype_mk _)

theorem isAnnularCollar_handleSurfaceDescendCollar (g : ℕ) (ι : C(CompactAnnulus, OnePoint ℂ))
    (hι : IsAnnularCollar (∅ : Set (OnePoint ℂ)) ι)
    (hdisj : Disjoint (Set.range ι) (⋃ k : Fin (2 * g), puncturedSphereDisk k.1)) :
    IsAnnularCollar (∅ : Set (HandleSurface g)) (handleSurfaceDescendCollar g ι hdisj) := by
  refine IsAnnularCollar.of_injective ?_ ?_ (Set.disjoint_empty _)
  · intro p q hpq
    have h1 := (isOpenEmbedding_handleComplDisksIncl g).injective hpq
    exact hι.isClosedEmbedding.injective (congrArg Subtype.val h1)
  · have himg : handleSurfaceDescendCollar g ι hdisj '' annulusInterior =
        handleComplDisksIncl g '' (Subtype.val ⁻¹' (ι '' annulusInterior)) := by
      ext q; simp only [mem_image, mem_preimage, handleSurfaceDescendCollar, ContinuousMap.coe_mk]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨⟨ι p, Set.disjoint_left.mp hdisj ⟨p, rfl⟩⟩, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨⟨x1, hx1⟩, ⟨p, hp, hpx⟩, rfl⟩
        exact ⟨p, hp, congrArg (handleComplDisksIncl g) (Subtype.ext hpx)⟩
    rw [himg]
    exact (isOpenEmbedding_handleComplDisksIncl g).isOpenMap _
      (hι.isOpen_image_annulusInterior.preimage continuous_subtype_val)

theorem twistHomeomorph_handleSurfaceDescendCollar (g : ℕ) (ι : C(CompactAnnulus, OnePoint ℂ))
    (hι : IsAnnularCollar (∅ : Set (OnePoint ℂ)) ι)
    (hdisj : Disjoint (Set.range ι) (⋃ k : Fin (2 * g), puncturedSphereDisk k.1)) (m : ℤ) :
    (isAnnularCollar_handleSurfaceDescendCollar g ι hι hdisj).twistHomeomorph m =
      handleSurfaceDescend g (hι.twistHomeomorph m) (fun _ hx ↦
        hι.twistHomeomorph_apply_of_notMem_range m (Set.disjoint_right.mp hdisj hx)) := by
  ext q
  obtain ⟨⟨x1, hx1⟩, rfl⟩ := handleQuot_surjective g q
  by_cases hmem : x1 ∈ Set.range ι
  · obtain ⟨p, rfl⟩ := hmem
    have hq_eq : handleQuot g ⟨ι p, hx1⟩ = handleSurfaceDescendCollar g ι hdisj p := rfl
    rw [hq_eq, IsAnnularCollar.twistHomeomorph_apply_collar, ← hq_eq,
      handleSurfaceDescend_handleQuot]
    have htw := hι.twistHomeomorph_apply_collar m p
    apply congrArg (handleQuot g); apply Subtype.ext; exact htw.symm
  · have hnot : handleQuot g ⟨x1, hx1⟩ ∉ Set.range (handleSurfaceDescendCollar g ι hdisj) := by
      rintro ⟨p, hp⟩
      have hxc : ι p ∈ handleComplDisks g := Set.disjoint_left.mp hdisj ⟨p, rfl⟩
      have heq := handleGluingRel_eq_of_mem_handleComplDisks hxc (handleQuot_eq_iff.mp hp)
      exact hmem ⟨p, congrArg Subtype.val heq⟩
    rw [IsAnnularCollar.twistHomeomorph_apply_of_notMem_range _ m hnot,
      handleSurfaceDescend_handleQuot]
    apply congrArg (handleQuot g); apply Subtype.ext
    exact (hι.twistHomeomorph_apply_of_notMem_range m hmem).symm

/-- Specialized descent of `braidTwistHomeomorph (2 * g) j n hjn` to `HandleSurface g`, equal to
the Dehn twist along the descended annular collar `braidTwistCollar (2 * g) j n hjn`. -/
theorem twistHomeomorph_descend_braidTwistCollar (g : ℕ) (j n : Fin (2 * g)) (hjn : j < n) :
    (isAnnularCollar_handleSurfaceDescendCollar g (braidTwistCollar (2 * g) j n hjn)
        (isAnnularCollar_braidTwistCollar (2 * g) j n hjn)
        (range_braidTwistCollar_disjoint_disks (2 * g) j n hjn)).twistHomeomorph 1 =
      handleSurfaceDescend g (braidTwistHomeomorph (2 * g) j n hjn)
        (braidTwistHomeomorph_fixes_disks (2 * g) j n hjn).1 := by
  simpa only [braidTwistHomeomorph_def] using
    twistHomeomorph_handleSurfaceDescendCollar g (braidTwistCollar (2 * g) j n hjn)
      (isAnnularCollar_braidTwistCollar (2 * g) j n hjn)
      (range_braidTwistCollar_disjoint_disks (2 * g) j n hjn) 1

end Descent

end TopologicalSpace
