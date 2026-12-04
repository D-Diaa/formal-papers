module

public import PaperLib.Topology.Homeomorph.Homogeneous
public import PaperLib.Topology.SurfaceMappingClass.DehnTwist
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.CoverGeneration
public import TauCeti.Topology.Homotopy.Isotopy.Alexander

import PaperLib.AlgebraicTopology.Sphere.Degree
import PaperLib.Topology.SurfaceMappingClass.AlexanderSeam
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
import TauCeti.Topology.Compactification.OnePoint.Nhds
import TauCeti.Topology.Homotopy.AmbientIsotopyConj
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.Homotopy.Isotopy.Restrict

/-!
# Disk Configuration and Braid-Twist Generators on the Punctured Sphere

Constructs the standard disjoint-disk configuration on `OnePoint ℂ`, explicit planar braid Dehn
twists and their ambient rotation isotopies, and bounded-support extension of planar ambient
isotopies to `OnePoint ℂ`. Companion module `PuncturedSphereGen` proves fundamental group
generation by the braid traces.

## Main declarations

- `TopologicalSpace.puncturedSphereCenter`, `TopologicalSpace.puncturedSphereDisk`,
  `TopologicalSpace.puncturedSphereOpenDisk`
- `TopologicalSpace.braidTwistCollar`, `TopologicalSpace.isAnnularCollar_braidTwistCollar`,
  `TopologicalSpace.braidTwistHomeomorph`, `TopologicalSpace.braidTwistIsotopy`,
  `TopologicalSpace.braidTwistHomeomorph_fixes_disks`,
  `TopologicalSpace.extendBoundedComplexIsotopy`
-/

public section

noncomputable section

open Metric Set Topology Complex Function
open scoped unitInterval

namespace TopologicalSpace

/-! ### 1. Standard Disk Configuration on `OnePoint ℂ` -/

/-- The `k`-th standard center `4k` in `OnePoint ℂ`. -/
@[expose] def puncturedSphereCenter (k : ℕ) : OnePoint ℂ := ((4 * (k : ℝ) : ℂ) : OnePoint ℂ)

/-- Unfolding lemma for `puncturedSphereCenter`. -/
theorem puncturedSphereCenter_def (k : ℕ) :
    puncturedSphereCenter k = ((4 * (k : ℝ) : ℂ) : OnePoint ℂ) := rfl

/-- The `k`-th standard closed disk of radius `1 / 2` around `4k` in `OnePoint ℂ`. -/
@[expose] def puncturedSphereDisk (k : ℕ) : Set (OnePoint ℂ) :=
  OnePoint.some '' Metric.closedBall (4 * (k : ℝ) : ℂ) (1 / 2)

/-- Unfolding lemma for `puncturedSphereDisk`. -/
theorem puncturedSphereDisk_def (k : ℕ) :
    puncturedSphereDisk k = OnePoint.some '' Metric.closedBall (4 * (k : ℝ) : ℂ) (1 / 2) := rfl

/-- The `k`-th standard open disk of radius `1 / 2` around `4k` in `OnePoint ℂ`. -/
@[expose] def puncturedSphereOpenDisk (k : ℕ) : Set (OnePoint ℂ) :=
  OnePoint.some '' Metric.ball (4 * (k : ℝ) : ℂ) (1 / 2)

/-- Unfolding lemma for `puncturedSphereOpenDisk`. -/
theorem puncturedSphereOpenDisk_def (k : ℕ) :
    puncturedSphereOpenDisk k = OnePoint.some '' Metric.ball (4 * (k : ℝ) : ℂ) (1 / 2) := rfl

@[simp]
theorem infty_notMem_puncturedSphereDisk (k : ℕ) :
    (OnePoint.infty : OnePoint ℂ) ∉ puncturedSphereDisk k := by
  rintro ⟨z, -, h⟩
  exact OnePoint.coe_ne_infty z h

@[simp]
theorem puncturedSphereCenter_ne_infty (k : ℕ) :
    puncturedSphereCenter k ≠ OnePoint.infty :=
  OnePoint.coe_ne_infty _

theorem puncturedSphereCenter_injective : Function.Injective puncturedSphereCenter := by
  intro j k h
  have h1 : (4 * (j : ℝ) : ℂ) = (4 * (k : ℝ) : ℂ) := OnePoint.coe_eq_coe.mp h
  have h2 : (4 : ℝ) * (j : ℝ) = 4 * (k : ℝ) := by simpa using congrArg Complex.re h1
  have h3 : (j : ℝ) = (k : ℝ) := by linarith
  exact Nat.cast_injective h3

@[simp]
theorem mem_puncturedSphereOpenDisk_center (k : ℕ) :
    puncturedSphereCenter k ∈ puncturedSphereOpenDisk k :=
  ⟨(4 * (k : ℝ) : ℂ), Metric.mem_ball_self (by norm_num), rfl⟩

theorem puncturedSphereOpenDisk_subset_disk (k : ℕ) :
    puncturedSphereOpenDisk k ⊆ puncturedSphereDisk k :=
  Set.image_mono Metric.ball_subset_closedBall

@[simp]
theorem mem_puncturedSphereDisk_center (k : ℕ) :
    puncturedSphereCenter k ∈ puncturedSphereDisk k :=
  puncturedSphereOpenDisk_subset_disk k (mem_puncturedSphereOpenDisk_center k)

theorem isCompact_puncturedSphereDisk (k : ℕ) : IsCompact (puncturedSphereDisk k) :=
  (isCompact_closedBall (4 * (k : ℝ) : ℂ) (1 / 2)).image OnePoint.continuous_coe

theorem isClosed_puncturedSphereDisk (k : ℕ) : IsClosed (puncturedSphereDisk k) :=
  (isCompact_puncturedSphereDisk k).isClosed

theorem isOpen_puncturedSphereOpenDisk (k : ℕ) : IsOpen (puncturedSphereOpenDisk k) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

theorem pairwise_disjoint_puncturedSphereDisk :
    Pairwise (Disjoint on puncturedSphereDisk) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
  rw [OnePoint.coe_eq_coe.mp hzw] at hw
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz hw
  have hre_z : |z.re - 4 * (j : ℝ)| ≤ 1 / 2 := by
    simpa using (Complex.abs_re_le_norm (z - (4 * (j : ℝ) : ℂ))).trans hz
  have hre_w : |z.re - 4 * (k : ℝ)| ≤ 1 / 2 := by
    simpa using (Complex.abs_re_le_norm (z - (4 * (k : ℝ) : ℂ))).trans hw
  have hnat : (1 : ℝ) ≤ |(j : ℝ) - k| := by
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      rw [abs_of_pos (by linarith)]; linarith
  have hdiff : |4 * (j : ℝ) - 4 * k| ≤ 1 := by
    calc |4 * (j : ℝ) - 4 * k| = |(z.re - 4 * (k : ℝ)) - (z.re - 4 * (j : ℝ))| := by ring_nf
      _ ≤ |z.re - 4 * (k : ℝ)| + |z.re - 4 * (j : ℝ)| := abs_sub _ _
      _ ≤ 1 := by linarith
  rw [show 4 * (j : ℝ) - 4 * k = 4 * ((j : ℝ) - k) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hdiff
  linarith

/-! ### 2. Explicit Planar Braid Dehn Twists and Rotation Isotopies -/

/-- Piecewise-linear shear height `φ(x)` supported in `[4j + 1, 4n - 1]`, equal to `0` near `4j`
and `4n` and equal to `10 * (N + 1)` on `[4j + 3, 4n - 3]` when `j + 1 < n` (and `0` when
`n = j + 1`). -/
private def braidBump (N j n : ℕ) (x : ℝ) : ℝ :=
  if n ≤ j + 1 then 0
  else 10 * ((N : ℝ) + 1) *
    max 0 (min 1 (min ((x - (4 * (j : ℝ) + 1)) / 2) (((4 * (n : ℝ) - 1) - x) / 2)))

private lemma continuous_braidBump (N j n : ℕ) : Continuous (braidBump N j n) := by
  unfold braidBump; split_ifs <;> [exact continuous_const; fun_prop]

private lemma braidBump_eq_zero_of_le (N j n : ℕ) {x : ℝ} (hx : x ≤ 4 * (j : ℝ) + 1) :
    braidBump N j n x = 0 := by
  unfold braidBump; split_ifs
  · rfl
  · rw [max_eq_left (((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)), mul_zero]

private lemma braidBump_eq_zero_of_ge (N j n : ℕ) {x : ℝ} (hx : 4 * (n : ℝ) - 1 ≤ x) :
    braidBump N j n x = 0 := by
  unfold braidBump; split_ifs
  · rfl
  · rw [max_eq_left (((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)), mul_zero]

private lemma braidBump_eq_height_of_mem (N j n : ℕ) {x : ℝ}
    (hx1 : 4 * (j : ℝ) + 3 ≤ x) (hx2 : x ≤ 4 * (n : ℝ) - 3) :
    braidBump N j n x = 10 * ((N : ℝ) + 1) := by
  unfold braidBump; split_ifs with h
  · exfalso; have : (n : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast h
    linarith
  · rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one, mul_one]

/-- Vertical shear homeomorphism `x + iy ↦ x + i(y + braidBump N j n x)`. -/
private def braidShear (N j n : ℕ) : ℂ ≃ₜ ℂ where
  toFun z := z + ((braidBump N j n z.re : ℝ) : ℂ) * Complex.I
  invFun z := z - ((braidBump N j n z.re : ℝ) : ℂ) * Complex.I
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by have := continuous_braidBump N j n; fun_prop
  continuous_invFun := by have := continuous_braidBump N j n; fun_prop

@[simp] private lemma braidShear_re (N j n : ℕ) (z : ℂ) : (braidShear N j n z).re = z.re := by
  simp [braidShear]

@[simp] private lemma braidShear_im (N j n : ℕ) (z : ℂ) :
    (braidShear N j n z).im = z.im + braidBump N j n z.re := by
  simp [braidShear]

/-- Piecewise-linear 1D homeomorphism `ρ : ℝ ≃ₜ ℝ` sending `4j ↦ 0` and `4n ↦ 1`,
`(-∞, 4j - 3]` onto `(-∞, -3]`, `[4n + 3, ∞)` onto `[3, ∞)`. -/
private def braidStretchFun (j n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 4 * (j : ℝ) - 3 then x - (4 * (j : ℝ) - 3) - 3
  else if x ≤ 4 * (j : ℝ) - 1 then -3 + (5 / 4) * (x - (4 * (j : ℝ) - 3))
  else if x ≤ 4 * (j : ℝ) then -(1 / 2) + (1 / 2) * (x - (4 * (j : ℝ) - 1))
  else if x ≤ 4 * (n : ℝ) then (x - 4 * (j : ℝ)) / (4 * ((n : ℝ) - (j : ℝ)))
  else if x ≤ 4 * (n : ℝ) + 1 then 1 + (1 / 2) * (x - 4 * (n : ℝ))
  else if x ≤ 4 * (n : ℝ) + 3 then 3 / 2 + (3 / 4) * (x - (4 * (n : ℝ) + 1))
  else 3 + (x - (4 * (n : ℝ) + 3))

private def braidStretchInvFun (j n : ℕ) (u : ℝ) : ℝ :=
  if u ≤ -3 then u + 3 + (4 * (j : ℝ) - 3)
  else if u ≤ -(1 / 2) then (4 * (j : ℝ) - 3) + (4 / 5) * (u + 3)
  else if u ≤ 0 then (4 * (j : ℝ) - 1) + 2 * (u + 1 / 2)
  else if u ≤ 1 then 4 * (j : ℝ) + 4 * ((n : ℝ) - (j : ℝ)) * u
  else if u ≤ 3 / 2 then 4 * (n : ℝ) + 2 * (u - 1)
  else if u ≤ 3 then (4 * (n : ℝ) + 1) + (4 / 3) * (u - 3 / 2)
  else (4 * (n : ℝ) + 3) + (u - 3)

private lemma continuous_braidStretchFun (j n : ℕ) (hjn : j < n) :
    Continuous (braidStretchFun j n) := by
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  unfold braidStretchFun
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (Continuous.if_le
    (by fun_prop) (Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop)
      (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        (fun x hx => by rw [hx]; ring))
      continuous_id continuous_const (fun x hx => by rw [hx, ite_eq_left (by linarith)]; ring))
    continuous_id continuous_const (fun x hx => by
      rw [hx, ite_eq_left (by linarith),
        show 4 * (n : ℝ) - 4 * (j : ℝ) = 4 * ((n : ℝ) - j) by ring, div_self (by linarith)]
      ring))
    continuous_id continuous_const (fun x hx => by rw [hx, ite_eq_left (by linarith)]; ring))
    continuous_id continuous_const (fun x hx => by rw [hx, ite_eq_left (by linarith)]; ring))
    continuous_id continuous_const (fun x hx => by rw [hx, ite_eq_left (by linarith)]; ring)

private lemma continuous_braidStretchInvFun (j n : ℕ) :
    Continuous (braidStretchInvFun j n) := by
  unfold braidStretchInvFun
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (Continuous.if_le
    (by fun_prop) (Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop)
      (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        (fun u hu => by rw [hu]; ring))
      continuous_id continuous_const (fun u hu => by rw [hu, ite_eq_left (by norm_num)]; ring))
    continuous_id continuous_const (fun u hu => by rw [hu, ite_eq_left (by norm_num)]; ring))
    continuous_id continuous_const (fun u hu => by rw [hu, ite_eq_left (by norm_num)]; ring))
    continuous_id continuous_const (fun u hu => by rw [hu, ite_eq_left (by norm_num)]; ring))
    continuous_id continuous_const (fun u hu => by rw [hu, ite_eq_left (by norm_num)]; ring)

private lemma braidStretchInv_left_inv (j n : ℕ) (hjn : j < n) (x : ℝ) :
    braidStretchInvFun j n (braidStretchFun j n x) = x := by
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  have hnj : (0 : ℝ) < (n : ℝ) - j := by linarith
  unfold braidStretchFun; split_ifs with h1 h2 h3 h4 h5 h6 <;> unfold braidStretchInvFun
  · rw [ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
  · have hd0 : 0 < (x - 4 * (j : ℝ)) / (4 * ((n : ℝ) - j)) := div_pos (by linarith) (by positivity)
    have hd1 : (x - 4 * (j : ℝ)) / (4 * ((n : ℝ) - j)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_left hd1]; field_simp [hnj.ne']; ring
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring

private lemma braidStretchInv_right_inv (j n : ℕ) (hjn : j < n) (u : ℝ) :
    braidStretchFun j n (braidStretchInvFun j n u) = u := by
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  have hnj : (0 : ℝ) < (n : ℝ) - j := by linarith
  unfold braidStretchInvFun; split_ifs with h1 h2 h3 h4 h5 h6 <;> unfold braidStretchFun
  · rw [ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
  · have hx0 : 4 * (j : ℝ) < 4 * (j : ℝ) + 4 * ((n : ℝ) - j) * u := by
      have := lt_of_not_ge h3; nlinarith
    have hx1 : 4 * (j : ℝ) + 4 * ((n : ℝ) - j) * u ≤ 4 * (n : ℝ) := by nlinarith
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_left hx1]; field_simp [hnj.ne']; ring
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring

/-- Piecewise-linear 1D homeomorphism `ℝ ≃ₜ ℝ` mapping `4j ↦ 0` and `4n ↦ 1`. -/
private def braidStretch (j n : ℕ) (hjn : j < n) : ℝ ≃ₜ ℝ where
  toFun := braidStretchFun j n
  invFun := braidStretchInvFun j n
  left_inv := braidStretchInv_left_inv j n hjn
  right_inv := braidStretchInv_right_inv j n hjn
  continuous_toFun := continuous_braidStretchFun j n hjn
  continuous_invFun := continuous_braidStretchInvFun j n

private lemma braidStretch_at_j (j n : ℕ) (hjn : j < n) :
    braidStretch j n hjn (4 * (j : ℝ)) = 0 := by
  change braidStretchFun j n (4 * (j : ℝ)) = 0; unfold braidStretchFun; split_ifs <;> linarith

private lemma braidStretch_at_n (j n : ℕ) (hjn : j < n) :
    braidStretch j n hjn (4 * (n : ℝ)) = 1 := by
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  have hne : (n : ℝ) - j ≠ 0 := by linarith
  change braidStretchFun j n (4 * (n : ℝ)) = 1; unfold braidStretchFun
  split_ifs <;> try linarith
  field_simp [hne]

private lemma braidStretch_lt_neg_three {j n : ℕ} (hjn : j < n) {x : ℝ}
    (hx : x < 4 * (j : ℝ) - 3) : braidStretch j n hjn x < -3 := by
  change braidStretchFun j n x < -3; unfold braidStretchFun; split_ifs <;> linarith

private lemma braidStretch_gt_three {j n : ℕ} (hjn : j < n) {x : ℝ}
    (hx : 4 * (n : ℝ) + 3 < x) : 3 < braidStretch j n hjn x := by
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  change 3 < braidStretchFun j n x; unfold braidStretchFun; split_ifs <;> linarith

private lemma braidStretch_mem_j_disk {j n : ℕ} (hjn : j < n) {x : ℝ}
    (hx1 : 4 * (j : ℝ) - 1 / 2 ≤ x) (hx2 : x ≤ 4 * (j : ℝ) + 1 / 2) :
    -(1 / 4 : ℝ) ≤ braidStretch j n hjn x ∧ braidStretch j n hjn x ≤ 1 / 4 := by
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  have hnj : (1 : ℝ) ≤ (n : ℝ) - j := by linarith
  change -(1 / 4 : ℝ) ≤ braidStretchFun j n x ∧ braidStretchFun j n x ≤ 1 / 4
  unfold braidStretchFun; split_ifs <;> try linarith
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by have : 0 ≤ (x - 4 * (j : ℝ)) / (4 * ((n : ℝ) - j)) :=
      div_nonneg (by linarith) (by positivity); linarith,
      by rw [div_le_iff₀ (by positivity)]; nlinarith⟩

private lemma braidStretch_mem_n_disk {j n : ℕ} (hjn : j < n) {x : ℝ}
    (hx1 : 4 * (n : ℝ) - 1 / 2 ≤ x) (hx2 : x ≤ 4 * (n : ℝ) + 1 / 2) :
    (3 / 4 : ℝ) ≤ braidStretch j n hjn x ∧ braidStretch j n hjn x ≤ 5 / 4 := by
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  have hnj : (1 : ℝ) ≤ (n : ℝ) - j := by linarith
  change (3 / 4 : ℝ) ≤ braidStretchFun j n x ∧ braidStretchFun j n x ≤ 5 / 4
  unfold braidStretchFun; split_ifs <;> try linarith
  · exact ⟨by rw [le_div_iff₀ (by positivity)]; nlinarith,
      by rw [div_le_iff₀ (by positivity)]; nlinarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- Planar straightening homeomorphism `ℂ ≃ₜ ℂ` mapping `4j ↦ 0`, `4n ↦ 1`, disks `D_j, D_n`
inside `ball 0 2`, and all other disks `D_k` (`k ≠ j, n`) into `{w | 3 < ‖w‖}`. -/
private def braidCoord (N j n : ℕ) (hjn : j < n) : ℂ ≃ₜ ℂ :=
  (braidShear N j n).trans
    { toFun := fun z => Complex.equivRealProdCLM.symm (braidStretch j n hjn z.re, z.im)
      invFun := fun w => Complex.equivRealProdCLM.symm ((braidStretch j n hjn).symm w.re, w.im)
      left_inv := fun z => by
        dsimp only; rw [Complex.equivRealProdCLM_symm_apply, Complex.equivRealProdCLM_symm_apply]
        apply Complex.ext <;> simp
      right_inv := fun w => by
        dsimp only; rw [Complex.equivRealProdCLM_symm_apply, Complex.equivRealProdCLM_symm_apply]
        apply Complex.ext <;> simp
      continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
        (((braidStretch j n hjn).continuous.comp Complex.continuous_re).prodMk
          Complex.continuous_im)
      continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
        (((braidStretch j n hjn).symm.continuous.comp Complex.continuous_re).prodMk
          Complex.continuous_im) }

@[simp]
private lemma braidCoord_re (N j n : ℕ) (hjn : j < n) (z : ℂ) :
    (braidCoord N j n hjn z).re = braidStretch j n hjn z.re := by
  change (Complex.equivRealProdCLM.symm (braidStretch j n hjn (braidShear N j n z).re,
    (braidShear N j n z).im)).re = _
  rw [Complex.equivRealProdCLM_symm_apply]; simp

@[simp]
private lemma braidCoord_im (N j n : ℕ) (hjn : j < n) (z : ℂ) :
    (braidCoord N j n hjn z).im = z.im + braidBump N j n z.re := by
  change (Complex.equivRealProdCLM.symm (braidStretch j n hjn (braidShear N j n z).re,
    (braidShear N j n z).im)).im = _
  rw [Complex.equivRealProdCLM_symm_apply]; simp

private lemma braidCoord_at_j (N j n : ℕ) (hjn : j < n) :
    braidCoord N j n hjn (4 * (j : ℝ) : ℂ) = 0 :=
  Complex.ext (by simp [braidStretch_at_j j n hjn])
    (by simp [braidBump_eq_zero_of_le N j n (x := 4 * (j : ℝ)) (by linarith)])

private lemma braidCoord_at_n (N j n : ℕ) (hjn : j < n) :
    braidCoord N j n hjn (4 * (n : ℝ) : ℂ) = 1 :=
  Complex.ext (by simp [braidStretch_at_n j n hjn])
    (by simp [braidBump_eq_zero_of_ge N j n (x := 4 * (n : ℝ)) (by linarith)])

private lemma closedBall_re_im {k : ℕ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (4 * (k : ℝ) : ℂ) (1 / 2)) :
    |z.re - 4 * (k : ℝ)| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2 := by
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz
  exact ⟨by simpa using (Complex.abs_re_le_norm (z - (4 * (k : ℝ) : ℂ))).trans hz,
    by simpa using (Complex.abs_im_le_norm (z - (4 * (k : ℝ) : ℂ))).trans hz⟩

private lemma braidCoord_norm_lt_two_of_mem_j {N j n : ℕ} (hjn : j < n) {z : ℂ}
    (hz : z ∈ Metric.closedBall (4 * (j : ℝ) : ℂ) (1 / 2)) :
    ‖braidCoord N j n hjn z‖ < 2 := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp (closedBall_re_im hz).1
  obtain ⟨hy1, hy2⟩ := abs_le.mp (closedBall_re_im hz).2
  have hst := braidStretch_mem_j_disk hjn (x := z.re) (by linarith) (by linarith)
  have hbm := braidBump_eq_zero_of_le N j n (by linarith : z.re ≤ 4 * (j : ℝ) + 1)
  have hsq : ‖braidCoord N j n hjn z‖ ^ 2 < 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, braidCoord_re, braidCoord_im, hbm, add_zero, ← sq,
      ← sq]
    have : (braidStretch j n hjn z.re) ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith [hst.1, hst.2]
    have : z.im ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
    linarith
  nlinarith [norm_nonneg (braidCoord N j n hjn z)]

private lemma braidCoord_norm_lt_two_of_mem_n {N j n : ℕ} (hjn : j < n) {z : ℂ}
    (hz : z ∈ Metric.closedBall (4 * (n : ℝ) : ℂ) (1 / 2)) :
    ‖braidCoord N j n hjn z‖ < 2 := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp (closedBall_re_im hz).1
  obtain ⟨hy1, hy2⟩ := abs_le.mp (closedBall_re_im hz).2
  have hst := braidStretch_mem_n_disk hjn (x := z.re) (by linarith) (by linarith)
  have hbm := braidBump_eq_zero_of_ge N j n (by linarith : 4 * (n : ℝ) - 1 ≤ z.re)
  have hsq : ‖braidCoord N j n hjn z‖ ^ 2 < 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, braidCoord_re, braidCoord_im, hbm, add_zero, ← sq,
      ← sq]
    have : (braidStretch j n hjn z.re) ^ 2 ≤ (5 / 4) ^ 2 := by nlinarith [hst.1, hst.2]
    have : z.im ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
    linarith
  nlinarith [norm_nonneg (braidCoord N j n hjn z)]

private lemma braidCoord_norm_gt_three_of_ne {N j n k : ℕ} (hjn : j < n)
    (hkj : k ≠ j) (hkn : k ≠ n) {z : ℂ}
    (hz : z ∈ Metric.closedBall (4 * (k : ℝ) : ℂ) (1 / 2)) :
    3 < ‖braidCoord N j n hjn z‖ := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp (closedBall_re_im hz).1
  obtain ⟨hy1, hy2⟩ := abs_le.mp (closedBall_re_im hz).2
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · have hle : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    have hst := braidStretch_lt_neg_three hjn (by linarith : z.re < 4 * (j : ℝ) - 3)
    have h1 := Complex.abs_re_le_norm (braidCoord N j n hjn z)
    rw [braidCoord_re, abs_of_neg (by linarith)] at h1; linarith
  · rcases lt_or_gt_of_ne hkn with hkn_lt | hkn_gt
    · have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hgt
      have h2 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn_lt
      have hbm := braidBump_eq_height_of_mem N j n (by linarith : 4 * (j : ℝ) + 3 ≤ z.re)
        (by linarith : z.re ≤ 4 * (n : ℝ) - 3)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have h1' := Complex.abs_im_le_norm (braidCoord N j n hjn z)
      rw [braidCoord_im, hbm, abs_of_pos (by linarith)] at h1'; linarith
    · have hle : (n : ℝ) + 1 ≤ k := by exact_mod_cast hkn_gt
      have hst := braidStretch_gt_three hjn (by linarith : 4 * (n : ℝ) + 3 < z.re)
      have h1 := Complex.abs_re_le_norm (braidCoord N j n hjn z)
      rw [braidCoord_re, abs_of_pos (by linarith)] at h1; linarith

/-- Radial embedding `CompactAnnulus → ℂ` onto `{w : ℂ | 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 5 / 2}`. -/
private def stdTwistAnnulusFun (p : CompactAnnulus) : ℂ :=
  ((2 + (p.2 : ℝ) / 2 : ℝ) : ℂ) * (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ)

private lemma continuous_stdTwistAnnulusFun : Continuous stdTwistAnnulusFun := by
  unfold stdTwistAnnulusFun
  exact (Complex.continuous_ofReal.comp
    (continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const 2))).mul
    (continuous_subtype_val.comp ((AddCircle.homeomorphCircle one_ne_zero).continuous.comp
      continuous_fst))

private lemma norm_stdTwistAnnulusFun (p : CompactAnnulus) :
    ‖stdTwistAnnulusFun p‖ = 2 + (p.2 : ℝ) / 2 := by
  rw [stdTwistAnnulusFun, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [p.2.2.1]), Circle.norm_coe, mul_one]

private lemma injective_stdTwistAnnulusFun : Function.Injective stdTwistAnnulusFun := by
  intro p q hpq
  have hn := congrArg norm hpq; rw [norm_stdTwistAnnulusFun, norm_stdTwistAnnulusFun] at hn
  have hs : p.2 = q.2 := Subtype.ext (by linarith)
  have hc : (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ) =
      (AddCircle.homeomorphCircle one_ne_zero q.1 : ℂ) := by
    have h1 := hpq; dsimp only [stdTwistAnnulusFun] at h1; rw [hs] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith [q.2.2.1])) h1
  exact Prod.ext ((AddCircle.homeomorphCircle one_ne_zero).injective (Subtype.ext hc)) hs

private lemma exists_stdTwistAnnulusFun_eq {w : ℂ} (h2 : 2 ≤ ‖w‖) (h5 : ‖w‖ ≤ 5 / 2) :
    ∃ p : CompactAnnulus, stdTwistAnnulusFun p = w := by
  have hpos : 0 < ‖w‖ := by linarith
  let u : Circle := ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']⟩
  refine ⟨((AddCircle.homeomorphCircle one_ne_zero).symm u,
    ⟨2 * (‖w‖ - 2), by linarith, by linarith⟩), ?_⟩
  dsimp only [stdTwistAnnulusFun]; rw [(AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply]
  change ((2 + (2 * (‖w‖ - 2)) / 2 : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) = w
  rw [show 2 + (2 * (‖w‖ - 2)) / 2 = ‖w‖ by ring,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

private lemma image_annulusInterior_stdTwistAnnulusFun :
    stdTwistAnnulusFun '' annulusInterior = {w : ℂ | 2 < ‖w‖ ∧ ‖w‖ < 5 / 2} := by
  ext w; simp only [mem_image, mem_annulusInterior_iff, mem_ofPred_eq]; constructor
  · rintro ⟨p, ⟨h0, h1⟩, rfl⟩; rw [norm_stdTwistAnnulusFun]; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h2, h5⟩
    obtain ⟨p, hp⟩ := exists_stdTwistAnnulusFun_eq h2.le h5.le
    have hnorm := congrArg norm hp; rw [norm_stdTwistAnnulusFun] at hnorm
    exact ⟨p, ⟨by linarith, by linarith⟩, hp⟩

private lemma range_stdTwistAnnulusFun :
    Set.range stdTwistAnnulusFun = {w : ℂ | 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 5 / 2} := by
  ext w; simp only [mem_range, mem_ofPred_eq]; constructor
  · rintro ⟨p, rfl⟩; rw [norm_stdTwistAnnulusFun]
    exact ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  · rintro ⟨h2, h5⟩; exact exists_stdTwistAnnulusFun_eq h2 h5

/-- The explicit planar braid annular collar for `j < n < N` in `OnePoint ℂ`. -/
def braidTwistCollar (N : ℕ) (j n : Fin N) (hjn : j < n) : C(CompactAnnulus, OnePoint ℂ) :=
  ⟨fun p => (((braidCoord N j n hjn).symm (stdTwistAnnulusFun p) : ℂ) : OnePoint ℂ),
    OnePoint.continuous_coe.comp ((braidCoord N j n hjn).symm.continuous.comp
      continuous_stdTwistAnnulusFun)⟩

theorem isAnnularCollar_braidTwistCollar (N : ℕ) (j n : Fin N) (hjn : j < n) :
    IsAnnularCollar (∅ : Set (OnePoint ℂ)) (braidTwistCollar N j n hjn) := by
  refine IsAnnularCollar.of_injective ?_ ?_ (disjoint_empty _)
  · exact fun _ _ hpq => injective_stdTwistAnnulusFun
      ((braidCoord N j n hjn).symm.injective (OnePoint.coe_eq_coe.mp hpq))
  · have himg : braidTwistCollar N j n hjn '' annulusInterior =
        OnePoint.some '' ((braidCoord N j n hjn).symm '' {w : ℂ | 2 < ‖w‖ ∧ ‖w‖ < 5 / 2}) := by
      rw [← image_annulusInterior_stdTwistAnnulusFun, Set.image_image, Set.image_image]; rfl
    rw [himg]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ ((braidCoord N j n hjn).symm.isOpenMap _
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)))

theorem range_braidTwistCollar_disjoint_disks (N : ℕ) (j n : Fin N) (hjn : j < n) :
    Disjoint (Set.range (braidTwistCollar N j n hjn))
      (⋃ k : Fin N, puncturedSphereDisk k) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨_, ⟨k, rfl⟩, ⟨z, hz, hEq⟩⟩
  have hnorm : 2 ≤ ‖braidCoord N j n hjn z‖ ∧ ‖braidCoord N j n hjn z‖ ≤ 5 / 2 := by
    rw [OnePoint.coe_eq_coe.mp hEq, (braidCoord N j n hjn).apply_symm_apply,
      norm_stdTwistAnnulusFun]
    exact ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  rcases eq_or_ne k j with rfl | hkj
  · linarith [braidCoord_norm_lt_two_of_mem_j (N := N) hjn hz]
  · rcases eq_or_ne k n with rfl | hkn
    · linarith [braidCoord_norm_lt_two_of_mem_n (N := N) hjn hz]
    · linarith [braidCoord_norm_gt_three_of_ne (N := N) hjn (Fin.val_ne_of_ne hkj)
        (Fin.val_ne_of_ne hkn) hz]

theorem infty_notMem_range_braidTwistCollar (N : ℕ) (j n : Fin N) (hjn : j < n) :
    (OnePoint.infty : OnePoint ℂ) ∉ Set.range (braidTwistCollar N j n hjn) := by
  rintro ⟨p, hp⟩
  exact OnePoint.coe_ne_infty _ hp

/-- The implanted planar braid Dehn twist homeomorphism on `OnePoint ℂ`. -/
@[expose] def braidTwistHomeomorph (N : ℕ) (j n : Fin N) (hjn : j < n) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (isAnnularCollar_braidTwistCollar N j n hjn).twistHomeomorph 1

theorem braidTwistHomeomorph_def (N : ℕ) (j n : Fin N) (hjn : j < n) :
    braidTwistHomeomorph N j n hjn =
      (isAnnularCollar_braidTwistCollar N j n hjn).twistHomeomorph 1 :=
  rfl

/-- Every braid twist generator fixes all standard disks pointwise and fixes `∞`. -/
theorem braidTwistHomeomorph_fixes_disks (N : ℕ) (j n : Fin N) (hjn : j < n) :
    (∀ x ∈ ⋃ k : Fin N, puncturedSphereDisk k, braidTwistHomeomorph N j n hjn x = x) ∧
      braidTwistHomeomorph N j n hjn OnePoint.infty = OnePoint.infty :=
  ⟨fun _ hx => (isAnnularCollar_braidTwistCollar N j n hjn).twistHomeomorph_apply_of_notMem_range 1
      (Set.disjoint_right.mp (range_braidTwistCollar_disjoint_disks N j n hjn) hx),
   (isAnnularCollar_braidTwistCollar N j n hjn).twistHomeomorph_apply_of_notMem_range 1
      (infty_notMem_range_braidTwistCollar N j n hjn)⟩

/-- Model rotation-twist isotopy on `ℂ` rotating `‖w‖ ≤ 2` by `-2π t` and twisting linearly on
`2 ≤ ‖w‖ ≤ 5/2` so that time `1` equals the Dehn twist on `stdTwistAnnulusFun`. -/
private def stdTwistRotFun (t : I) (w : ℂ) : ℂ :=
  Complex.exp (-((2 * Real.pi * (t : ℝ) * max 0 (min 1 (5 - 2 * ‖w‖)) : ℝ) : ℂ) * Complex.I) * w

private lemma norm_stdTwistRotFun (t : I) (w : ℂ) : ‖stdTwistRotFun t w‖ = ‖w‖ := by
  dsimp only [stdTwistRotFun]
  rw [norm_mul, show Complex.exp (-((2 * Real.pi * (t : ℝ) *
      max 0 (min 1 (5 - 2 * ‖w‖)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(2 * Real.pi * (t : ℝ) * max 0 (min 1 (5 - 2 * ‖w‖))) : ℝ) : ℂ) *
      Complex.I) by congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma continuous_stdTwistRotFun : Continuous (fun p : I × ℂ => stdTwistRotFun p.1 p.2) := by
  unfold stdTwistRotFun; fun_prop

private def stdTwistRotIsotopy : TauCeti.AmbientIsotopy ℂ where
  toFun p := stdTwistRotFun p.1 p.2
  continuous_toFun := continuous_stdTwistRotFun
  map_zero_left' w := by simp [stdTwistRotFun]
  isHomeomorph_total' := by
    let invF : I × ℂ → I × ℂ := fun p =>
      (p.1, Complex.exp (((2 * Real.pi * (p.1 : ℝ) *
        max 0 (min 1 (5 - 2 * ‖p.2‖)) : ℝ) : ℂ) * Complex.I) * p.2)
    let H : (I × ℂ) ≃ₜ (I × ℂ) :=
      { toFun := fun p => (p.1, stdTwistRotFun p.1 p.2)
        invFun := invF
        left_inv := fun ⟨t, w⟩ => Prod.ext rfl (by
          dsimp only [invF]; rw [norm_stdTwistRotFun]; dsimp only [stdTwistRotFun]
          rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul])
        right_inv := fun ⟨t, w⟩ => Prod.ext rfl (by
          have hnorm : ‖(invF (t, w)).2‖ = ‖w‖ := by
            dsimp only [invF]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          dsimp only [stdTwistRotFun, invF] at hnorm ⊢
          rw [hnorm, ← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel,
            Complex.exp_zero, one_mul])
        continuous_toFun := continuous_fst.prodMk continuous_stdTwistRotFun
        continuous_invFun := continuous_fst.prodMk (by fun_prop) }
    exact H.isHomeomorph

private lemma stdTwistRotIsotopy_of_norm_ge (t : I) {w : ℂ} (hw : 5 / 2 ≤ ‖w‖) :
    stdTwistRotIsotopy.toContinuousMap (t, w) = w := by
  change stdTwistRotFun t w = w
  have hmax : max 0 (min 1 (5 - 2 * ‖w‖)) = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  simp [stdTwistRotFun, hmax]

private lemma stdTwistRotIsotopy_of_norm_le (t : I) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    stdTwistRotIsotopy.toContinuousMap (t, w) =
      Complex.exp (-((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) * w := by
  change stdTwistRotFun t w = _
  have hmin : min 1 (5 - 2 * ‖w‖) = 1 := min_eq_left (by linarith)
  simp [stdTwistRotFun, hmin]

/-- One-point extension of a proper `AmbientIsotopy ℂ` with bounded support to `OnePoint ℂ`. -/
@[expose] def extendBoundedComplexIsotopy (A : TauCeti.AmbientIsotopy ℂ)
    {M : ℝ} (hM : ∀ t : I, ∀ z : ℂ, M ≤ ‖z‖ → A.toContinuousMap (t, z) = z) :
    TauCeti.AmbientIsotopy (OnePoint ℂ) := by
  have hcont : ∀ (B : TauCeti.AmbientIsotopy ℂ),
      (∀ t : I, ∀ z : ℂ, M ≤ ‖z‖ → B.toContinuousMap (t, z) = z) →
      Continuous (fun p : I × OnePoint ℂ =>
        OnePoint.elim p.2 OnePoint.infty fun z => (B.toContinuousMap (p.1, z) : OnePoint ℂ)) := by
    intro B hBM
    let f : I × OnePoint ℂ → OnePoint ℂ := fun p =>
      OnePoint.elim p.2 OnePoint.infty fun z => (B.toContinuousMap (p.1, z) : OnePoint ℂ)
    change Continuous f
    rw [continuous_iff_continuousAt]; rintro ⟨t₀, w₀⟩
    induction w₀ using OnePoint.rec with
    | coe z₀ =>
      have hemb : IsOpenEmbedding (Prod.map (id : I → I) ((↑) : ℂ → OnePoint ℂ)) :=
        IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      refine (hemb.continuousAt_iff (x := (t₀, z₀))).mp ?_
      rw [show f ∘ Prod.map (id : I → I) ((↑) : ℂ → OnePoint ℂ) =
          fun p : I × ℂ => (B.toContinuousMap p : OnePoint ℂ) from funext fun ⟨_, _⟩ => rfl]
      exact (OnePoint.continuous_coe.comp B.continuous).continuousAt
    | infty =>
      have hV : ((↑) : ℂ → OnePoint ℂ) '' (closedBall (0 : ℂ) M)ᶜ ∪ {OnePoint.infty} ∈
          𝓝 (OnePoint.infty : OnePoint ℂ) :=
        OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_closedBall, isCompact_closedBall 0 M⟩
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [prod_mem_nhds Filter.univ_mem hV] with ⟨t, x⟩ ⟨_, hx⟩
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z =>
        have hzM : M < ‖z‖ := by
          rcases hx with ⟨z', hz', heq⟩ | hinf
          · rw [OnePoint.coe_injective heq] at hz'
            simpa [Metric.mem_closedBall, dist_zero_right] using hz'
          · exact absurd hinf (OnePoint.coe_ne_infty z)
        exact (congrArg ((↑) : ℂ → OnePoint ℂ) (hBM t z hzM.le)).symm
  have hMsymm : ∀ t : I, ∀ z : ℂ, M ≤ ‖z‖ → A.symm.toContinuousMap (t, z) = z :=
    fun t z hz => by
      have h1 := congrArg (fun u => A.symm.toContinuousMap (t, u)) (hM t z hz)
      rw [A.symm_apply_apply_slice] at h1
      exact h1.symm
  let H : (I × OnePoint ℂ) ≃ₜ (I × OnePoint ℂ) :=
    { toFun := fun p => (p.1, OnePoint.elim p.2 OnePoint.infty fun z =>
        (A.toContinuousMap (p.1, z) : OnePoint ℂ))
      invFun := fun p => (p.1, OnePoint.elim p.2 OnePoint.infty fun z =>
        (A.symm.toContinuousMap (p.1, z) : OnePoint ℂ))
      left_inv := fun ⟨t, w⟩ => Prod.ext rfl <| by
        induction w using OnePoint.rec <;>
          [rfl; exact congrArg ((↑) : ℂ → OnePoint ℂ) (A.symm_apply_apply_slice t _)]
      right_inv := fun ⟨t, w⟩ => Prod.ext rfl <| by
        induction w using OnePoint.rec <;>
          [rfl; exact congrArg ((↑) : ℂ → OnePoint ℂ) (A.apply_symm_apply_slice t _)]
      continuous_toFun := continuous_fst.prodMk (hcont A hM)
      continuous_invFun := continuous_fst.prodMk (hcont A.symm hMsymm) }
  exact
    { toFun := fun p =>
        OnePoint.elim p.2 OnePoint.infty fun z => (A.toContinuousMap (p.1, z) : OnePoint ℂ)
      continuous_toFun := hcont A hM
      isHomeomorph_total' := H.isHomeomorph
      map_zero_left' := fun w => by
        induction w using OnePoint.rec <;>
          [rfl; exact congrArg ((↑) : ℂ → OnePoint ℂ) (A.map_zero_left _)] }

@[simp]
theorem extendBoundedComplexIsotopy_apply_coe (A : TauCeti.AmbientIsotopy ℂ) {M : ℝ}
    (hM : ∀ t : I, ∀ z : ℂ, M ≤ ‖z‖ → A.toContinuousMap (t, z) = z) (t : I) (z : ℂ) :
    (extendBoundedComplexIsotopy A hM).toContinuousMap (t, (z : OnePoint ℂ)) =
      (A.toContinuousMap (t, z) : OnePoint ℂ) := rfl

@[simp]
theorem extendBoundedComplexIsotopy_apply_infty (A : TauCeti.AmbientIsotopy ℂ) {M : ℝ}
    (hM : ∀ t : I, ∀ z : ℂ, M ≤ ‖z‖ → A.toContinuousMap (t, z) = z) (t : I) :
    (extendBoundedComplexIsotopy A hM).toContinuousMap (t, OnePoint.infty) = OnePoint.infty := rfl

/-- Ambient isotopy on `OnePoint ℂ` whose time-1 homeomorphism is `braidTwistHomeomorph N j n hjn`,
fixing `∞` and every `puncturedSphereCenter k` with `k ≠ n` for all `t ∈ I`, and moving
`puncturedSphereCenter n` along the elementary loop around `puncturedSphereCenter j`. -/
def braidTwistIsotopy (N : ℕ) (j n : Fin N) (hjn : j < n) :
    TauCeti.AmbientIsotopy (OnePoint ℂ) :=
  (extendBoundedComplexIsotopy stdTwistRotIsotopy
    (fun t _ hz => stdTwistRotIsotopy_of_norm_ge t hz)).conj
    ((braidCoord N j n hjn).symm.onePointCongr)

private lemma braidTwistIsotopy_apply_coe (N : ℕ) (j n : Fin N) (hjn : j < n) (t : I) (z : ℂ) :
    (braidTwistIsotopy N j n hjn).toContinuousMap (t, (z : OnePoint ℂ)) =
      (((braidCoord N j n hjn).symm
        (stdTwistRotIsotopy.toContinuousMap (t, braidCoord N j n hjn z)) : ℂ) : OnePoint ℂ) := by
  rw [braidTwistIsotopy, TauCeti.AmbientIsotopy.conj_apply]
  have h1 : (braidCoord N j n hjn).symm.onePointCongr.symm (z : OnePoint ℂ) =
      (braidCoord N j n hjn z : OnePoint ℂ) := by
    apply (braidCoord N j n hjn).symm.onePointCongr.injective
    rw [Homeomorph.apply_symm_apply, Homeomorph.onePointCongr_apply, OnePoint.map_some,
      Homeomorph.symm_apply_apply]
  rw [h1, extendBoundedComplexIsotopy_apply_coe, Homeomorph.onePointCongr_apply, OnePoint.map_some]

theorem braidTwistIsotopy_fixes_infty (N : ℕ) (j n : Fin N) (hjn : j < n) (t : I) :
    (braidTwistIsotopy N j n hjn).toContinuousMap (t, OnePoint.infty) = OnePoint.infty := by
  rw [braidTwistIsotopy, TauCeti.AmbientIsotopy.conj_apply]
  have h1 : (braidCoord N j n hjn).symm.onePointCongr.symm (OnePoint.infty : OnePoint ℂ) =
      OnePoint.infty := by
    apply (braidCoord N j n hjn).symm.onePointCongr.injective
    rw [Homeomorph.apply_symm_apply, Homeomorph.onePointCongr_apply, OnePoint.map_infty]
  rw [h1, extendBoundedComplexIsotopy_apply_infty, Homeomorph.onePointCongr_apply,
    OnePoint.map_infty]

theorem braidTwistIsotopy_finalHomeomorph (N : ℕ) (j n : Fin N) (hjn : j < n) :
    (braidTwistIsotopy N j n hjn).finalHomeomorph = braidTwistHomeomorph N j n hjn := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      braidTwistIsotopy_fixes_infty, (braidTwistHomeomorph_fixes_disks N j n hjn).2]
  | coe z =>
    let e := braidCoord N j n hjn
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      braidTwistIsotopy_apply_coe]
    by_cases hw : ‖e z‖ ≤ 2
    · have hrot : stdTwistRotIsotopy.toContinuousMap (1, e z) = e z := by
        rw [stdTwistRotIsotopy_of_norm_le 1 hw,
          show -((2 * Real.pi * ((1 : I) : ℝ) : ℝ) : ℂ) * Complex.I = -(2 * Real.pi * Complex.I)
            by push_cast; simp, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]
      rw [hrot, e.symm_apply_apply]
      refine ((isAnnularCollar_braidTwistCollar N j n hjn).twistHomeomorph_apply_of_notMem_interior
        1 ?_).symm
      rintro ⟨p, hp, hpz⟩
      have hz_eq : e z = stdTwistAnnulusFun p := by
        rw [← OnePoint.coe_eq_coe.mp hpz, e.apply_symm_apply]
      have hnorm := congrArg norm hz_eq
      rw [norm_stdTwistAnnulusFun] at hnorm
      linarith [(mem_annulusInterior_iff p).mp hp |>.1]
    · by_cases hw5 : 5 / 2 ≤ ‖e z‖
      · rw [stdTwistRotIsotopy_of_norm_ge 1 hw5, e.symm_apply_apply]
        let ιc := isAnnularCollar_braidTwistCollar N j n hjn
        refine (ιc.twistHomeomorph_apply_of_notMem_interior 1 ?_).symm
        rintro ⟨p, hp, hpz⟩
        have hz_eq : e z = stdTwistAnnulusFun p := by
          rw [← OnePoint.coe_eq_coe.mp hpz, e.apply_symm_apply]
        have hnorm := congrArg norm hz_eq
        rw [norm_stdTwistAnnulusFun] at hnorm
        linarith [(mem_annulusInterior_iff p).mp hp |>.2]
      · push Not at hw hw5
        obtain ⟨p, hp⟩ : e z ∈ Set.range stdTwistAnnulusFun :=
          range_stdTwistAnnulusFun ▸ ⟨hw.le, hw5.le⟩
        have hz_col : (z : OnePoint ℂ) = braidTwistCollar N j n hjn p := by
          change (z : OnePoint ℂ) = ((e.symm (stdTwistAnnulusFun p) : ℂ) : OnePoint ℂ)
          rw [hp, e.symm_apply_apply]
        rw [← hp, hz_col, braidTwistHomeomorph,
          (isAnnularCollar_braidTwistCollar N j n hjn).twistHomeomorph_apply_collar]
        change ((e.symm (stdTwistRotFun 1 (stdTwistAnnulusFun p)) : ℂ) : OnePoint ℂ) =
          ((e.symm (stdTwistAnnulusFun (annulusTwistHomeo 1 p)) : ℂ) : OnePoint ℂ)
        congr 2
        have hα : max 0 (min 1 (5 - 2 * ‖stdTwistAnnulusFun p‖)) = 1 - (p.2 : ℝ) := by
          rw [norm_stdTwistAnnulusFun, show 5 - 2 * (2 + (p.2 : ℝ) / 2) = 1 - (p.2 : ℝ) by ring,
            min_eq_right (by linarith [p.2.2.1]), max_eq_right (by linarith [p.2.2.2])]
        unfold stdTwistRotFun; rw [hα]
        dsimp only [stdTwistAnnulusFun, annulusTwistHomeo_apply]
        have hcirc : (AddCircle.homeomorphCircle one_ne_zero
              (p.1 + (((1 : ℤ) : ℝ) * (p.2 : ℝ) : ℝ)) : ℂ) =
            Complex.exp (((2 * Real.pi * (p.2 : ℝ) : ℝ) : ℂ) * Complex.I) *
              (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ) := by
          induction p.1 using QuotientAddGroup.induction_on with
          | H θ =>
            rw [← AddCircle.coe_add, AddCircle.homeomorphCircle_apply,
              AddCircle.homeomorphCircle_apply]
            simp only [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
            push_cast; rw [← Complex.exp_add]; congr 1; ring
        have hexp : Complex.exp (-((2 * Real.pi * ((1 : I) : ℝ) * (1 - (p.2 : ℝ)) : ℝ) : ℂ) *
              Complex.I) =
            Complex.exp (((2 * Real.pi * (p.2 : ℝ) : ℝ) : ℂ) * Complex.I) := by
          rw [show -((2 * Real.pi * ((1 : I) : ℝ) * (1 - (p.2 : ℝ)) : ℝ) : ℂ) * Complex.I =
            ((2 * Real.pi * (p.2 : ℝ) : ℝ) : ℂ) * Complex.I - (2 * Real.pi * Complex.I) by
            push_cast; simp; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
        rw [hcirc, hexp]; ring

theorem braidTwistIsotopy_fixes_center (N : ℕ) (j n k : Fin N) (hjn : j < n) (hkn : k ≠ n)
    (t : I) :
    (braidTwistIsotopy N j n hjn).toContinuousMap (t, puncturedSphereCenter k) =
      puncturedSphereCenter k := by
  let e := braidCoord N j n hjn
  rw [puncturedSphereCenter_def, braidTwistIsotopy_apply_coe]
  rcases eq_or_ne k j with rfl | hkj
  · rw [braidCoord_at_j]
    have h0 : stdTwistRotIsotopy.toContinuousMap (t, 0) = 0 := by
      change stdTwistRotFun t 0 = 0; simp [stdTwistRotFun]
    rw [h0, ← braidCoord_at_j N k n hjn, e.symm_apply_apply]
  · have hz : (4 * (k : ℝ) : ℂ) ∈ Metric.closedBall (4 * (k : ℝ) : ℂ) (1 / 2) :=
      Metric.mem_closedBall_self (by norm_num)
    have hgt : 3 < ‖e (4 * (k : ℝ) : ℂ)‖ :=
      braidCoord_norm_gt_three_of_ne (N := N) hjn (Fin.val_ne_of_ne hkj) (Fin.val_ne_of_ne hkn) hz
    rw [stdTwistRotIsotopy_of_norm_ge t (by linarith), e.symm_apply_apply]

theorem braidTwistIsotopy_fixes_compl_centers (N : ℕ) (j n : Fin N) (hjn : j < n)
    (t : I) {x : OnePoint ℂ}
    (hx : x ∈ (insert (OnePoint.infty : OnePoint ℂ)
      {p | ∃ k : Fin n, p = puncturedSphereCenter k.1} : Set (OnePoint ℂ))ᶜ) :
    (braidTwistIsotopy N j n hjn).toContinuousMap (t, x) ∈
      (insert (OnePoint.infty : OnePoint ℂ)
        {p | ∃ k : Fin n, p = puncturedSphereCenter k.1} : Set (OnePoint ℂ))ᶜ := by
  rintro (hinf | ⟨k, hpk⟩)
  · have hfix := braidTwistIsotopy_fixes_infty N j n hjn t
    exact hx (Or.inl (((braidTwistIsotopy N j n hjn).isHomeomorph_apply t).injective
      (hinf.trans hfix.symm)))
  · have hkn : (⟨k.1, k.2.trans n.2⟩ : Fin N) ≠ n := fun h => k.2.ne (congrArg Fin.val h)
    have hfix := braidTwistIsotopy_fixes_center N j n ⟨k.1, k.2.trans n.2⟩ hjn hkn t
    exact hx (Or.inr ⟨k, ((braidTwistIsotopy N j n hjn).isHomeomorph_apply t).injective
      (hpk.trans hfix.symm)⟩)

/-- Planar trace loop `t ↦ (braidCoord N j n hjn).symm (exp (-2πit))` based at `4n`. -/
def braidTracePlaneLoop (N : ℕ) (j n : Fin N) (hjn : j < n) :
    Path (4 * (n : ℝ) : ℂ) (4 * (n : ℝ) : ℂ) where
  toFun t := (braidCoord N j n hjn).symm
    (Complex.exp (-((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I))
  continuous_toFun := (braidCoord N j n hjn).symm.continuous.comp (by fun_prop)
  source' := by
    have h0 : Complex.exp (-((2 * Real.pi * ((0 : I) : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by simp
    rw [h0, ← braidCoord_at_n N j n hjn, Homeomorph.symm_apply_apply]
  target' := by
    have h1 : Complex.exp (-((2 * Real.pi * ((1 : I) : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show -((2 * Real.pi * ((1 : I) : ℝ) : ℝ) : ℂ) * Complex.I = -(2 * Real.pi * Complex.I)
        by push_cast; simp, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    rw [h1, ← braidCoord_at_n N j n hjn, Homeomorph.symm_apply_apply]

theorem braidTwistIsotopy_trace_coe (N : ℕ) (j n : Fin N) (hjn : j < n) (t : I) :
    (braidTwistIsotopy N j n hjn).toContinuousMap (t, puncturedSphereCenter n) =
      ((braidTracePlaneLoop N j n hjn t : ℂ) : OnePoint ℂ) := by
  rw [puncturedSphereCenter_def, braidTwistIsotopy_apply_coe, braidCoord_at_n,
    stdTwistRotIsotopy_of_norm_le t (by norm_num), mul_one]
  change (((braidCoord N j n hjn).symm _ : ℂ) : OnePoint ℂ) =
    (((braidCoord N j n hjn).symm _ : ℂ) : OnePoint ℂ)
  rfl

theorem braidTracePlaneLoop_re_sign {N : ℕ} {j n : Fin N} (hjn : j < n) (t : I) :
    let z := braidTracePlaneLoop N j n hjn t
    let w := Complex.exp (-((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
    (w.re ≤ 0 → 4 * (j : ℝ) - 2 < z.re ∧ z.re ≤ 4 * (j : ℝ)) ∧
    (0 < w.re → 4 * (j : ℝ) < z.re ∧ z.re ≤ 4 * (n : ℝ)) ∧
    (w.re < 0 ↔ z.re < 4 * (j : ℝ)) ∧
    (0 < w.re ↔ 4 * (j : ℝ) < z.re) ∧
    (w.re = 0 ↔ z.re = 4 * (j : ℝ)) := by
  let w := Complex.exp (-((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  let z := braidTracePlaneLoop N j n hjn t
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [show -((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I =
      ((-(2 * Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hw_re_le : -1 ≤ w.re ∧ w.re ≤ 1 := abs_le.mp ((Complex.abs_re_le_norm w).trans hw_norm.le)
  have hcoord : braidCoord N j.1 n.1 hjn z = w :=
    (braidCoord N j.1 n.1 hjn).apply_symm_apply w
  have hz_re : braidStretch j.1 n.1 hjn z.re = w.re := by
    rw [← braidCoord_re N j.1 n.1 hjn z, hcoord]
  have hz_inv : z.re = braidStretchInvFun j.1 n.1 w.re :=
    ((braidStretch j.1 n.1 hjn).symm_apply_eq.mpr hz_re.symm).symm
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  have h_le0 : w.re ≤ 0 → 4 * (j : ℝ) - 2 < z.re ∧ z.re ≤ 4 * (j : ℝ) := fun hw0 => by
    rw [hz_inv]; unfold braidStretchInvFun
    by_cases hhalf : w.re ≤ -(1 / 2)
    · rw [ite_eq_right (by linarith), ite_eq_left hhalf]
      exact ⟨by linarith, by linarith⟩
    · push Not at hhalf
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hw0]
      exact ⟨by linarith, by linarith⟩
  have h_gt0 : 0 < w.re → 4 * (j : ℝ) < z.re ∧ z.re ≤ 4 * (n : ℝ) := fun hw0 => by
    rw [hz_inv]; unfold braidStretchInvFun
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_left hw_re_le.2]
    exact ⟨by nlinarith, by nlinarith⟩
  have heq0 : w.re = 0 ↔ z.re = 4 * (j : ℝ) := by
    constructor
    · intro h0; rw [hz_inv]; unfold braidStretchInvFun
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h0.le, h0]; ring
    · intro h4; rw [← hz_re, h4, braidStretch_at_j]
  have hgt0_iff : 0 < w.re ↔ 4 * (j : ℝ) < z.re :=
    ⟨fun h => (h_gt0 h).1, fun h => by
      by_contra hle; linarith [(h_le0 (not_lt.mp hle)).2]⟩
  have hlt0_iff : w.re < 0 ↔ z.re < 4 * (j : ℝ) :=
    ⟨fun h => lt_of_le_of_ne (h_le0 h.le).2 (fun h4 => h.ne (heq0.mpr h4)),
     fun h => by
       by_contra hge
       rcases eq_or_lt_of_le (not_lt.mp hge) with h0 | h0
       · linarith [heq0.mp h0.symm]
       · linarith [(h_gt0 h0).1]⟩
  exact ⟨h_le0, h_gt0, hlt0_iff, hgt0_iff, heq0⟩

theorem braidTracePlaneLoop_im_of_re_le {N : ℕ} {j n : Fin N} (hjn : j < n) (t : I)
    (hx : (braidTracePlaneLoop N j n hjn t).re ≤ 4 * (j : ℝ) + 1) :
    (braidTracePlaneLoop N j n hjn t).im =
      (Complex.exp (-((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)).im := by
  let w := Complex.exp (-((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  have him := braidCoord_im N j.1 n.1 hjn (braidTracePlaneLoop N j n hjn t)
  change (braidCoord N j.1 n.1 hjn ((braidCoord N j.1 n.1 hjn).symm w)).im = _ at him
  rw [(braidCoord N j.1 n.1 hjn).apply_symm_apply, braidBump_eq_zero_of_le N j.1 n.1 hx,
    add_zero] at him
  exact him.symm

theorem braidTracePlaneLoop_im_of_mem {N : ℕ} {j n : Fin N} (hjn : j < n) (t : I)
    (hx1 : 4 * (j : ℝ) + 3 ≤ (braidTracePlaneLoop N j n hjn t).re)
    (hx2 : (braidTracePlaneLoop N j n hjn t).re ≤ 4 * (n : ℝ) - 3) :
    (braidTracePlaneLoop N j n hjn t).im < 0 := by
  let w := Complex.exp (-((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  have him := braidCoord_im N j.1 n.1 hjn (braidTracePlaneLoop N j n hjn t)
  change (braidCoord N j.1 n.1 hjn ((braidCoord N j.1 n.1 hjn).symm w)).im = _ at him
  rw [(braidCoord N j.1 n.1 hjn).apply_symm_apply,
    braidBump_eq_height_of_mem N j.1 n.1 hx1 hx2] at him
  have hw_im : w.im ≤ 1 := by
    have h1 := Complex.abs_im_le_norm w
    have h2 : ‖w‖ = 1 := by
      dsimp [w]
      rw [show -((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I =
        ((-(2 * Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    exact (abs_le.mp (h1.trans h2.le)).2
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

end TopologicalSpace
