/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorFibration
public import Mathlib.Topology.Homotopy.Equiv

import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Morse Vanishing Spheres and Strong Deformation Retraction of the Milnor Fiber

This module proves that for the standard nondegenerate holomorphic Morse quadric
$f(z) = \sum_{j=0}^n z_j^2$ on $\mathbb{C}^{n+1}$ (`EuclideanSpace ℂ (Fin (n + 1))`), the real
slice $\Sigma_t = \{x + \sqrt{-1}\cdot 0 : \|x\|^2 = t\}$ ($0 < t < \varepsilon^2$) is embedded in
the Milnor fiber $F_{f,\varepsilon,t}$, homeomorphic to the Euclidean $n$-sphere
$S^n_{\sqrt{t}} \subseteq \mathbb{R}^{n+1}$, and is an explicit strong deformation retract of
$F_{f,\varepsilon,t}$ (hence homotopy equivalent to $F_{f,\varepsilon,t}$).

## Main declarations

- `MilnorFibration.morseQuadric`, `MilnorFibration.vanishingSphere`,
  `MilnorFibration.vanishingSphere_subset_milnorFiber`: holomorphic Morse quadric, embedded real
  vanishing sphere $\Sigma_t$, and inclusion $\Sigma_t \subseteq F_{f,\varepsilon,t}$.
- `MilnorFibration.euclideanSphereHomeomorphVanishingSphere`: explicit homeomorphism
  $S^n_{\sqrt{t}} \simeq_t \Sigma_t$.
- `MilnorFibration.morseDeformationHomotopy`,
  `MilnorFibration.exists_strong_deformation_retraction_morse_milnorFiber`,
  `MilnorFibration.vanishingSphereHomotopyEquivMilnorFiber`: explicit deformation homotopy, strong
  deformation retraction of $F_{f,\varepsilon,t}$ onto $\Sigma_t$, and homotopy equivalence
  $\Sigma_t \simeq_h F_{f,\varepsilon,t}$.
-/

public section

open scoped ContinuousMap unitInterval

namespace MilnorFibration

section MorseVanishingSphere

/-- The standard nondegenerate holomorphic Morse quadric $f(z) = \sum_{j=0}^n z_j^2$ on
$\mathbb{C}^{n+1}$. -/
noncomputable def morseQuadric (n : ℕ) (z : EuclideanSpace ℂ (Fin (n + 1))) : ℂ :=
  ∑ j : Fin (n + 1), z j ^ 2

/-- Definitional unfolding of `morseQuadric`. -/
theorem morseQuadric_def (n : ℕ) (z : EuclideanSpace ℂ (Fin (n + 1))) :
    morseQuadric n z = ∑ j : Fin (n + 1), z j ^ 2 := by rfl

/-- The embedded real $n$-sphere
$\Sigma_t = \{z \in \mathbb{C}^{n+1} : (\forall j, \mathrm{Im}(z_j) = 0) \wedge
\sum_{j=0}^n \mathrm{Re}(z_j)^2 = t\}$. -/
def vanishingSphere (n : ℕ) (t : ℝ) : Set (EuclideanSpace ℂ (Fin (n + 1))) :=
  {z : EuclideanSpace ℂ (Fin (n + 1)) |
    (∀ j, (z j).im = 0) ∧ ∑ j : Fin (n + 1), (z j).re ^ 2 = t}

/-- Definitional unfolding of `vanishingSphere`. -/
theorem vanishingSphere_def (n : ℕ) (t : ℝ) :
    vanishingSphere n t = {z : EuclideanSpace ℂ (Fin (n + 1)) |
      (∀ j, (z j).im = 0) ∧ ∑ j : Fin (n + 1), (z j).re ^ 2 = t} := by rfl

/-- Membership characterization of `vanishingSphere`. -/
@[grind =] theorem mem_vanishingSphere_iff {n : ℕ} {t : ℝ}
    {z : EuclideanSpace ℂ (Fin (n + 1))} :
    z ∈ vanishingSphere n t ↔
      (∀ j, (z j).im = 0) ∧ ∑ j : Fin (n + 1), (z j).re ^ 2 = t := by rfl

private lemma norm_sq_re_im {n : ℕ} (z : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖z‖ ^ 2 = (∑ j, (z j).re ^ 2) + ∑ j, (z j).im ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma morseQuadric_re_im {n : ℕ} (z : EuclideanSpace ℂ (Fin (n + 1))) :
    (morseQuadric n z).re = (∑ j, (z j).re ^ 2) - ∑ j, (z j).im ^ 2 ∧
      (morseQuadric n z).im = 2 * ∑ j, (z j).re * (z j).im := by
  rw [morseQuadric_def]
  simp only [Complex.re_sum, Complex.im_sum, sq, Complex.mul_re, Complex.mul_im]
  constructor
  · rw [← Finset.sum_sub_distrib]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- For $0 < \varepsilon$ and $t < \varepsilon^2$, the vanishing sphere $\Sigma_t$ lies inside the
Milnor fiber $F_{f,\varepsilon,t}$ of the Morse quadric. -/
theorem vanishingSphere_subset_milnorFiber {n : ℕ} {ε t : ℝ} (hε : 0 < ε)
    (htε : t < ε ^ 2) :
    vanishingSphere n t ⊆ milnorFiber (morseQuadric n) ε (t : ℂ) := by
  intro z ⟨him, hre⟩
  rw [mem_milnorFiber_iff]
  have him_sq : ∑ j : Fin (n + 1), (z j).im ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [him j, sq, mul_zero]
  have hnorm_sq : ‖z‖ ^ 2 = t := by rw [norm_sq_re_im, hre, him_sq, add_zero]
  have hnorm_lt : ‖z‖ < ε :=
    (sq_lt_sq₀ (norm_nonneg z) hε.le).mp (hnorm_sq.trans_lt htε)
  refine ⟨hnorm_lt, Complex.ext ?_ ?_⟩
  · rw [(morseQuadric_re_im z).1, hre, him_sq, sub_zero, Complex.ofReal_re]
  · rw [(morseQuadric_re_im z).2, Complex.ofReal_im]
    simp [him]

/-- Explicit homeomorphism between the real Euclidean $n$-sphere
$S^n_{\sqrt{t}} \subseteq \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,(n+1))$ and the
embedded vanishing sphere $\Sigma_t \subseteq \mathbb{C}^{n+1}$ for $t > 0$. -/
noncomputable def euclideanSphereHomeomorphVanishingSphere (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (Real.sqrt t) ≃ₜ vanishingSphere n t where
  toFun x := ⟨WithLp.toLp 2 fun j ↦ (x.1 j : ℂ), by
    have hx : ‖x.1‖ = Real.sqrt t := mem_sphere_zero_iff_norm.mp x.2
    have hx2 : ∑ j, x.1 j ^ 2 = t := by
      rw [← EuclideanSpace.real_norm_sq_eq, hx, Real.sq_sqrt ht.le]
    exact ⟨fun j ↦ Complex.ofReal_im _, hx2⟩⟩
  invFun z := ⟨WithLp.toLp 2 fun j ↦ (z.1 j).re, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg t),
      Real.sq_sqrt ht.le, EuclideanSpace.real_norm_sq_eq]
    exact z.2.2⟩
  left_inv x := Subtype.ext (PiLp.ext fun j ↦ Complex.ofReal_re _)
  right_inv z := Subtype.ext (PiLp.ext fun j ↦ Complex.ext rfl (z.2.1 j).symm)
  continuous_toFun :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val))).subtype_mk _
  continuous_invFun :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      Complex.continuous_re.comp
        ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val))).subtype_mk _

/-- Coordinate formula for `euclideanSphereHomeomorphVanishingSphere`. -/
@[simp] theorem euclideanSphereHomeomorphVanishingSphere_apply_coord (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (Real.sqrt t)) (j : Fin (n + 1)) :
    (euclideanSphereHomeomorphVanishingSphere n ht x).1 j = (x.1 j : ℂ) := by rfl

/-- Coordinate formula for the inverse of `euclideanSphereHomeomorphVanishingSphere`. -/
@[simp] theorem euclideanSphereHomeomorphVanishingSphere_symm_apply_coord (n : ℕ) {t : ℝ}
    (ht : 0 < t) (z : vanishingSphere n t) (j : Fin (n + 1)) :
    ((euclideanSphereHomeomorphVanishingSphere n ht).symm z).1 j = (z.1 j).re := by rfl

private noncomputable def morseRetractAmbient (n : ℕ) (t : ℝ) (s : ℝ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) : EuclideanSpace ℂ (Fin (n + 1)) :=
  let ySq := ∑ j : Fin (n + 1), (z j).im ^ 2
  let c := Real.sqrt ((t + (1 - s) ^ 2 * ySq) / (t + ySq))
  WithLp.toLp 2 fun j ↦ ((c * (z j).re : ℝ) : ℂ) + (((1 - s) * (z j).im : ℝ) : ℂ) * Complex.I

private lemma continuous_morseRetractAmbient (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℝ × EuclideanSpace ℂ (Fin (n + 1)) ↦ morseRetractAmbient n t p.1 p.2) := by
  have hySq : Continuous (fun p : ℝ × EuclideanSpace ℂ (Fin (n + 1)) ↦
      ∑ j : Fin (n + 1), (p.2 j).im ^ 2) :=
    continuous_finsetSum _ fun j _ ↦
      (Complex.continuous_im.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) j).comp continuous_snd)).pow 2
  have hden_ne : ∀ p : ℝ × EuclideanSpace ℂ (Fin (n + 1)),
      t + ∑ j : Fin (n + 1), (p.2 j).im ^ 2 ≠ 0 := fun p ↦
    (add_pos_of_pos_of_nonneg ht (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).ne'
  have hc : Continuous (fun p : ℝ × EuclideanSpace ℂ (Fin (n + 1)) ↦
      Real.sqrt ((t + (1 - p.1) ^ 2 * ∑ j : Fin (n + 1), (p.2 j).im ^ 2) /
        (t + ∑ j : Fin (n + 1), (p.2 j).im ^ 2))) :=
    Real.continuous_sqrt.comp
      ((continuous_const.add (((continuous_const.sub continuous_fst).pow 2).mul hySq)).div
        (continuous_const.add hySq) hden_ne)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℂ)).comp (continuous_pi fun j ↦ ?_)
  have hj : Continuous (fun p : ℝ × EuclideanSpace ℂ (Fin (n + 1)) ↦ p.2 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) j).comp continuous_snd
  have hre : Continuous (fun p : ℝ × EuclideanSpace ℂ (Fin (n + 1)) ↦
      ((Real.sqrt ((t + (1 - p.1) ^ 2 * ∑ k, (p.2 k).im ^ 2) /
        (t + ∑ k, (p.2 k).im ^ 2)) * (p.2 j).re : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hc.mul (Complex.continuous_re.comp hj))
  have him : Continuous (fun p : ℝ × EuclideanSpace ℂ (Fin (n + 1)) ↦
      (((1 - p.1) * (p.2 j).im : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_fst).mul (Complex.continuous_im.comp hj))).mul
      continuous_const
  exact hre.add him

private lemma morseRetractAmbient_re_im (n : ℕ) (t s : ℝ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) (j : Fin (n + 1)) :
    (morseRetractAmbient n t s z j).re =
        Real.sqrt ((t + (1 - s) ^ 2 * ∑ k, (z k).im ^ 2) / (t + ∑ k, (z k).im ^ 2)) * (z j).re ∧
      (morseRetractAmbient n t s z j).im = (1 - s) * (z j).im := by
  simp [morseRetractAmbient]

private lemma morseRetractAmbient_mem_milnorFiber {n : ℕ} {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    {s : I} {z : EuclideanSpace ℂ (Fin (n + 1))}
    (hz : z ∈ milnorFiber (morseQuadric n) ε (t : ℂ)) :
    morseRetractAmbient n t (s : ℝ) z ∈ milnorFiber (morseQuadric n) ε (t : ℂ) := by
  rw [mem_milnorFiber_iff] at hz ⊢
  obtain ⟨hz_norm, hzf⟩ := hz
  have hre_z : (∑ j, (z j).re ^ 2) - ∑ j, (z j).im ^ 2 = t := by
    have := congrArg Complex.re hzf
    rwa [(morseQuadric_re_im z).1, Complex.ofReal_re] at this
  have him_z : 2 * ∑ j, (z j).re * (z j).im = 0 := by
    have := congrArg Complex.im hzf
    rwa [(morseQuadric_re_im z).2, Complex.ofReal_im] at this
  have horth : ∑ j, (z j).re * (z j).im = 0 := by linarith
  set ySq := ∑ j : Fin (n + 1), (z j).im ^ 2
  have hySq_nn : 0 ≤ ySq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hxSq : ∑ j, (z j).re ^ 2 = t + ySq := by linarith
  have hden_pos : 0 < t + ySq := by linarith
  have hnum_nn : 0 ≤ (t + (1 - (s : ℝ)) ^ 2 * ySq) / (t + ySq) :=
    div_nonneg (by positivity) hden_pos.le
  set c := Real.sqrt ((t + (1 - (s : ℝ)) ^ 2 * ySq) / (t + ySq))
  have hc_sq : c ^ 2 = (t + (1 - (s : ℝ)) ^ 2 * ySq) / (t + ySq) := Real.sq_sqrt hnum_nn
  have hH_re_sq : ∑ j, (morseRetractAmbient n t (s : ℝ) z j).re ^ 2 =
      t + (1 - (s : ℝ)) ^ 2 * ySq := by
    calc ∑ j, (morseRetractAmbient n t (s : ℝ) z j).re ^ 2
        = ∑ j, c ^ 2 * (z j).re ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [(morseRetractAmbient_re_im n t s z j).1]; ring
      _ = c ^ 2 * ∑ j, (z j).re ^ 2 := (Finset.mul_sum ..).symm
      _ = ((t + (1 - (s : ℝ)) ^ 2 * ySq) / (t + ySq)) * (t + ySq) := by rw [hc_sq, hxSq]
      _ = t + (1 - (s : ℝ)) ^ 2 * ySq := div_mul_cancel₀ _ hden_pos.ne'
  have hH_im_sq : ∑ j, (morseRetractAmbient n t (s : ℝ) z j).im ^ 2 =
      (1 - (s : ℝ)) ^ 2 * ySq := by
    calc ∑ j, (morseRetractAmbient n t (s : ℝ) z j).im ^ 2
        = ∑ j, (1 - (s : ℝ)) ^ 2 * (z j).im ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [(morseRetractAmbient_re_im n t s z j).2]; ring
      _ = (1 - (s : ℝ)) ^ 2 * ySq := (Finset.mul_sum ..).symm
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have h1s_le : (1 - (s : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hz_norm_sq : t + 2 * ySq < ε ^ 2 := by
    have h1 : ‖z‖ ^ 2 < ε ^ 2 := sq_lt_sq₀ (norm_nonneg z) hε.le |>.mpr hz_norm
    rw [norm_sq_re_im, hxSq] at h1; linarith
  have hH_norm_sq : ‖morseRetractAmbient n t (s : ℝ) z‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_re_im, hH_re_sq, hH_im_sq]
    have hmul_le : (1 - (s : ℝ)) ^ 2 * ySq ≤ 1 * ySq :=
      mul_le_mul_of_nonneg_right h1s_le hySq_nn
    linarith
  refine ⟨by nlinarith [norm_nonneg (morseRetractAmbient n t (s : ℝ) z)], Complex.ext ?_ ?_⟩
  · rw [(morseQuadric_re_im _).1, hH_re_sq, hH_im_sq, Complex.ofReal_re]; ring
  · rw [(morseQuadric_re_im _).2, Complex.ofReal_im]
    have hprod : ∑ j, (morseRetractAmbient n t (s : ℝ) z j).re *
        (morseRetractAmbient n t (s : ℝ) z j).im =
        c * (1 - (s : ℝ)) * ∑ j, (z j).re * (z j).im := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [(morseRetractAmbient_re_im n t s z j).1, (morseRetractAmbient_re_im n t s z j).2]; ring
    rw [hprod, horth, mul_zero, mul_zero]

/-- Explicit deformation homotopy $H : I \times F_{f,\varepsilon,t} \to F_{f,\varepsilon,t}$
contracting the Morse Milnor fiber onto its real vanishing sphere $\Sigma_t$. -/
noncomputable def morseDeformationHomotopy {n : ℕ} {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (p : I × milnorFiber (morseQuadric n) ε (t : ℂ)) :
    milnorFiber (morseQuadric n) ε (t : ℂ) :=
  ⟨morseRetractAmbient n t (p.1 : ℝ) p.2.1,
    morseRetractAmbient_mem_milnorFiber hε ht p.2.2⟩

private lemma continuous_morseDeformationHomotopy {n : ℕ} {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    Continuous (morseDeformationHomotopy (n := n) hε ht) :=
  ((continuous_morseRetractAmbient n ht).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private lemma morseDeformationHomotopy_zero {n : ℕ} {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (z : milnorFiber (morseQuadric n) ε (t : ℂ)) :
    morseDeformationHomotopy hε ht (0, z) = z := by
  apply Subtype.ext; ext j
  change morseRetractAmbient n t 0 z.1 j = z.1 j
  have hden : 0 < t + ∑ k, (z.1 k).im ^ 2 :=
    add_pos_of_pos_of_nonneg ht (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  apply Complex.ext
  · rw [(morseRetractAmbient_re_im n t 0 z.1 j).1]
    simp [div_self hden.ne']
  · rw [(morseRetractAmbient_re_im n t 0 z.1 j).2]; simp

private lemma morseDeformationHomotopy_one_mem {n : ℕ} {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (z : milnorFiber (morseQuadric n) ε (t : ℂ)) :
    (morseDeformationHomotopy hε ht (1, z)).1 ∈ vanishingSphere n t := by
  rw [mem_vanishingSphere_iff]
  change (∀ j, (morseRetractAmbient n t 1 z.1 j).im = 0) ∧
    ∑ j : Fin (n + 1), (morseRetractAmbient n t 1 z.1 j).re ^ 2 = t
  refine ⟨fun j ↦ by rw [(morseRetractAmbient_re_im n t 1 z.1 j).2]; ring, ?_⟩
  have hzf := (mem_milnorFiber_iff.mp z.2).2
  have hre_z : (∑ j, (z.1 j).re ^ 2) - ∑ j, (z.1 j).im ^ 2 = t := by
    have := congrArg Complex.re hzf
    rwa [(morseQuadric_re_im z.1).1, Complex.ofReal_re] at this
  set ySq := ∑ j : Fin (n + 1), (z.1 j).im ^ 2
  have hySq_nn : 0 ≤ ySq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_pos : 0 < t + ySq := by linarith
  have hxSq : ∑ j, (z.1 j).re ^ 2 = t + ySq := by linarith
  calc ∑ j, (morseRetractAmbient n t (1 : ℝ) z.1 j).re ^ 2
      = (Real.sqrt ((t + (1 - 1) ^ 2 * ySq) / (t + ySq))) ^ 2 * ∑ j, (z.1 j).re ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [(morseRetractAmbient_re_im n t 1 z.1 j).1]; ring
    _ = (t / (t + ySq)) * (t + ySq) := by
        simp [Real.sq_sqrt (div_nonneg ht.le hden_pos.le), hxSq]
    _ = t := div_mul_cancel₀ _ hden_pos.ne'

private lemma morseDeformationHomotopy_fix {n : ℕ} {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (s : I) (z : milnorFiber (morseQuadric n) ε (t : ℂ)) (hz : z.1 ∈ vanishingSphere n t) :
    morseDeformationHomotopy hε ht (s, z) = z := by
  obtain ⟨him, _⟩ := mem_vanishingSphere_iff.mp hz
  have hySq : ∑ k : Fin (n + 1), (z.1 k).im ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [him k, sq, mul_zero]
  apply Subtype.ext; ext j; dsimp only [morseDeformationHomotopy]; apply Complex.ext
  · rw [(morseRetractAmbient_re_im n t s z.1 j).1, hySq]
    simp [div_self ht.ne']
  · rw [(morseRetractAmbient_re_im n t s z.1 j).2, him j, mul_zero]

/-- **Strong deformation retraction of the Morse Milnor fiber onto its vanishing sphere**: for
$0 < \varepsilon$ and $0 < t$, the embedded vanishing sphere inside $F_{f,\varepsilon,t}$ is a
strong deformation retract via `morseDeformationHomotopy` (and is nonempty when $t < \varepsilon^2$
by `vanishingSphere_subset_milnorFiber`). -/
theorem exists_strong_deformation_retraction_morse_milnorFiber {n : ℕ} {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < t) :
    let S : Set (milnorFiber (morseQuadric n) ε (t : ℂ)) :=
      {z | z.1 ∈ vanishingSphere n t}
    ∃ r : C(milnorFiber (morseQuadric n) ε (t : ℂ), S),
      (∀ x : S, r x = x) ∧
      Nonempty ((ContinuousMap.id _).HomotopyRel ((ContinuousMap.subtypeVal S).comp r) S) :=
  TauCeti.exists_strong_deformation_retraction_of_homotopy
    (S := {z : milnorFiber (morseQuadric n) ε (t : ℂ) | z.1 ∈ vanishingSphere n t})
    (continuous_morseDeformationHomotopy hε ht)
    (morseDeformationHomotopy_zero hε ht)
    (morseDeformationHomotopy_one_mem hε ht)
    (morseDeformationHomotopy_fix hε ht)

/-- **Homotopy equivalence between the vanishing sphere and the Morse Milnor fiber**: for
$0 < \varepsilon$ and $0 < t < \varepsilon^2$, the inclusion
$\Sigma_t \hookrightarrow F_{f,\varepsilon,t}$ induces a canonical homotopy equivalence
`vanishingSphere n t ≃ₕ milnorFiber (morseQuadric n) ε (t : ℂ)`. -/
noncomputable def vanishingSphereHomotopyEquivMilnorFiber (n : ℕ) {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < t) (htε : t < ε ^ 2) :
    vanishingSphere n t ≃ₕ milnorFiber (morseQuadric n) ε (t : ℂ) := by
  let subSub : Set (milnorFiber (morseQuadric n) ε (t : ℂ)) :=
    {z | z.1 ∈ vanishingSphere n t}
  let homeoSub : vanishingSphere n t ≃ₜ subSub :=
    { toFun := fun z ↦ ⟨⟨z.1, vanishingSphere_subset_milnorFiber hε htε z.2⟩, z.2⟩
      invFun := fun w ↦ ⟨w.1.1, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let r : C(milnorFiber (morseQuadric n) ε (t : ℂ), subSub) :=
    ⟨fun z ↦ ⟨morseDeformationHomotopy hε ht (1, z), morseDeformationHomotopy_one_mem hε ht z⟩,
      ((continuous_morseDeformationHomotopy hε ht).comp
        (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let G : ((ContinuousMap.subtypeVal subSub).comp r).Homotopy (ContinuousMap.id _) :=
    ContinuousMap.Homotopy.symm
      { toFun := morseDeformationHomotopy hε ht
        continuous_toFun := continuous_morseDeformationHomotopy hε ht
        map_zero_left := morseDeformationHomotopy_zero hε ht
        map_one_left := fun _ ↦ rfl }
  have hSubEquiv : subSub ≃ₕ milnorFiber (morseQuadric n) ε (t : ℂ) :=
    { toFun := ContinuousMap.subtypeVal subSub
      invFun := r
      left_inv := (ContinuousMap.ext fun x ↦
        Subtype.ext (morseDeformationHomotopy_fix hε ht 1 x.1 x.2) :
          r.comp (ContinuousMap.subtypeVal subSub) = .id subSub) ▸ .refl _
      right_inv := ⟨G⟩ }
  exact homeoSub.toHomotopyEquiv.trans hSubEquiv

/-- Underlying point of `vanishingSphereHomotopyEquivMilnorFiber` is the inclusion. -/
@[simp] theorem coe_vanishingSphereHomotopyEquivMilnorFiber_apply (n : ℕ) {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < t) (htε : t < ε ^ 2) (z : vanishingSphere n t) :
    (vanishingSphereHomotopyEquivMilnorFiber n hε ht htε z).1 = z.1 := by rfl

end MorseVanishingSphere

/-! ### Non-vacuity and nontrivial witnesses for the Morse vanishing sphere -/

section Witnesses

/-- Concrete nontrivial witness on $\mathbb{C}^2$: at $\varepsilon = 1$ and $t = 1/4$, both the
embedded vanishing circle $\Sigma_{1/4}$ and the Morse Milnor fiber $F_{f,1,1/4}$ are `Nontrivial`
and homotopy equivalent via `vanishingSphereHomotopyEquivMilnorFiber`. -/
theorem exists_nontrivial_morse_vanishingSphere_witness :
    Nontrivial (vanishingSphere 1 (1 / 4 : ℝ)) ∧
    Nontrivial (milnorFiber (morseQuadric 1) 1 ((1 / 4 : ℝ) : ℂ)) ∧
    Nonempty (vanishingSphere 1 (1 / 4 : ℝ) ≃ₕ
      milnorFiber (morseQuadric 1) 1 ((1 / 4 : ℝ) : ℂ)) := by
  have hmem_pos : EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℂ) ∈
      vanishingSphere 1 (1 / 4 : ℝ) := by
    rw [mem_vanishingSphere_iff, Fin.sum_univ_two]
    refine ⟨fun j ↦ by fin_cases j <;> simp, ?_⟩
    simp only [PiLp.single_apply, ↓reduceIte, Fin.one_eq_zero_iff]
    norm_num
  have hmem_neg : EuclideanSpace.single (0 : Fin 2) (-1 / 2 : ℂ) ∈
      vanishingSphere 1 (1 / 4 : ℝ) := by
    rw [mem_vanishingSphere_iff, Fin.sum_univ_two]
    refine ⟨fun j ↦ by fin_cases j <;> simp, ?_⟩
    simp only [PiLp.single_apply, ↓reduceIte, Fin.one_eq_zero_iff]
    norm_num
  have hsub := vanishingSphere_subset_milnorFiber (n := 1) (ε := 1) (t := 1 / 4)
    zero_lt_one (by norm_num)
  refine ⟨⟨⟨⟨_, hmem_pos⟩, ⟨_, hmem_neg⟩, fun h ↦ ?_⟩⟩,
    ⟨⟨⟨_, hsub hmem_pos⟩, ⟨_, hsub hmem_neg⟩, fun h ↦ ?_⟩⟩,
    ⟨vanishingSphereHomotopyEquivMilnorFiber 1 zero_lt_one (by norm_num) (by norm_num)⟩⟩
  · have hc := congrArg (fun w : vanishingSphere 1 (1 / 4 : ℝ) ↦ (w.1 0).re) h
    norm_num at hc
  · have hc := congrArg (fun w : milnorFiber (morseQuadric 1) 1 ((1 / 4 : ℝ) : ℂ) ↦ (w.1 0).re) h
    norm_num at hc

end Witnesses

end MilnorFibration
