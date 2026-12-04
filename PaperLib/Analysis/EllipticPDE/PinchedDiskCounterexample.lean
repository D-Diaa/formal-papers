/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convex.OrientedDistance
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import PaperLib.Analysis.BoundaryGreen.DistanceCollar

/-!
# Planar `C¹` Pinched Disk Counterexample to Tubular Distance Regularity

This module constructs an explicit bounded nonempty open `C¹` domain in `ℝ²`
(`PaperLib.PDE.c1PinchedDisk`) whose inward signed distance function `Metric.inwardSignedDist`
fails to be differentiable at points arbitrarily close to the boundary, proving that the `C²`
boundary hypothesis in the tubular distance regularity theorem cannot be weakened to `C¹` even for
`C¹` regularity of the signed distance.

## Main declarations

* `PaperLib.PDE.c1PinchedDisk`, `PaperLib.PDE.c1PinchedDisk_def`,
  `PaperLib.PDE.mem_c1PinchedDisk_iff`: the planar open domain
  `{x ∈ ℝ² | 1 - x₀² - x₁² - (1/4) |x₁|^(3/2) > 0}`.
* `PaperLib.PDE.isC1Domain_c1PinchedDisk`: `PaperLib.PDE.c1PinchedDisk` is a bounded nonempty open
  `C¹` domain in `ℝ²`.
* `PaperLib.PDE.exists_mem_c1PinchedDisk_not_differentiableAt_inwardSignedDist`: for every `μ > 0`,
  there exists `x ∈ PaperLib.PDE.c1PinchedDisk` with
  `Metric.inwardSignedDist PaperLib.PDE.c1PinchedDisk x < μ` at which
  `Metric.inwardSignedDist PaperLib.PDE.c1PinchedDisk` is not differentiable.
* `PaperLib.PDE.not_contDiffOn_one_inwardSignedDist_c1PinchedDisk`,
  `PaperLib.PDE.exists_isC1Domain_not_tubular_c1_inwardSignedDist`: failure of `C¹` regularity of
  the inward signed distance on every open tubular neighborhood of the boundary.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001 (§14.6).
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Classics in Applied Mathematics, SIAM,
  Philadelphia, 2011.
* J. Malý and W. P. Ziemer, *Fine Regularity of Solutions of Elliptic Partial Differential
  Equations*, Mathematical Surveys and Monographs **51**, Amer. Math. Soc., 1997.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Metric Set TauCeti.PDE
open scoped ContDiff Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Definition of the planar `C¹` pinched disk and `C¹` domain structure -/

section C1PinchedDisk

private lemma hasDerivAt_affine_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • v) v t₀ :=
  ((hasDerivAt_id t₀).smul_const v).const_add x |>.congr_deriv (one_smul ℝ v)

/-- The planar bounded `C¹` domain `{x ∈ ℝ² | 1 - x₀² - x₁² - (1/4) |x₁|^(3/2) > 0}`. -/
def c1PinchedDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < 1 - x 0 ^ 2 - x 1 ^ 2 - (1 / 4 : ℝ) * |x 1| ^ (3 / 2 : ℝ)}

/-- Unfolding equality for `PaperLib.PDE.c1PinchedDisk`. -/
theorem c1PinchedDisk_def :
    c1PinchedDisk =
      {x : EuclideanSpace ℝ (Fin 2) |
        0 < 1 - x 0 ^ 2 - x 1 ^ 2 - (1 / 4 : ℝ) * |x 1| ^ (3 / 2 : ℝ)} := by
  rw [c1PinchedDisk]

/-- Membership characterization for `PaperLib.PDE.c1PinchedDisk`. -/
@[simp, grind =]
theorem mem_c1PinchedDisk_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ c1PinchedDisk ↔
      0 < 1 - x 0 ^ 2 - x 1 ^ 2 - (1 / 4 : ℝ) * |x 1| ^ (3 / 2 : ℝ) := by
  rw [c1PinchedDisk_def, Set.mem_ofPred_eq]

private def pinchedPhi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - x 0 ^ 2 - x 1 ^ 2 - (1 / 4 : ℝ) * |x 1| ^ (3 / 2 : ℝ)

private def absThreeHalvesDeriv (t : ℝ) : ℝ :=
  if 0 ≤ t then (3 / 2 : ℝ) * Real.sqrt t else -(3 / 2 : ℝ) * Real.sqrt (-t)

private lemma hasDerivAt_abs_rpow_three_halves (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ)) (absThreeHalvesDeriv t) t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hderiv : HasDerivAt (fun s : ℝ ↦ (-s) ^ (3 / 2 : ℝ)) (-(3 / 2 : ℝ) * Real.sqrt (-t)) t :=
      ((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl (neg_ne_zero.mpr ht_neg.ne))).comp t
        (hasDerivAt_neg t)).congr_deriv (by
          rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring)
    have hev : (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ)) =ᶠ[𝓝 t] fun s : ℝ ↦ (-s) ^ (3 / 2 : ℝ) :=
      Eventually.mono (isOpen_Iio.mem_nhds ht_neg) fun s hs ↦ by dsimp only; rw [abs_of_neg hs]
    rw [absThreeHalvesDeriv, ite_eq_right (not_le.mpr ht_neg)]
    exact hderiv.congr_of_eventuallyEq hev
  · rw [absThreeHalvesDeriv, ite_eq_left le_rfl, Real.sqrt_zero, mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have hc : ContinuousAt (fun s : ℝ ↦ Real.sqrt |s|) 0 :=
      (Real.continuous_sqrt.comp continuous_abs).continuousAt
    refine squeeze_zero_norm' ?_ (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have habs_pos : 0 < |s| := abs_pos.mpr (mem_compl_singleton_iff.mp hs)
    have hpow : |s| ^ (3 / 2 : ℝ) = |s| * Real.sqrt |s| := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add habs_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    simp only [zero_add, abs_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), sub_zero,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, hpow,
      abs_of_nonneg (mul_nonneg habs_pos.le (Real.sqrt_nonneg _))]
    field_simp [habs_pos.ne']; rfl
  · have hderiv : HasDerivAt (fun s : ℝ ↦ s ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * Real.sqrt t) t :=
      (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl ht_pos.ne')).congr_deriv (by
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow])
    have hev : (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ)) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (3 / 2 : ℝ) :=
      Eventually.mono (isOpen_Ioi.mem_nhds ht_pos) fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
    rw [absThreeHalvesDeriv, ite_eq_left ht_pos.le]
    exact hderiv.congr_of_eventuallyEq hev

private lemma continuous_absThreeHalvesDeriv : Continuous absThreeHalvesDeriv := by
  rw [continuous_iff_continuousAt]; intro t
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hcont : ContinuousAt (fun s : ℝ ↦ -(3 / 2 : ℝ) * Real.sqrt (-s)) t :=
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_neg)).continuousAt
    exact hcont.congr <| Eventually.mono (isOpen_Iio.mem_nhds ht_neg) fun s hs ↦ by
      simp [absThreeHalvesDeriv, not_le.mpr hs]
  · rw [ContinuousAt, absThreeHalvesDeriv, ite_eq_left le_rfl, Real.sqrt_zero, mul_zero]
    have hc : ContinuousAt (fun s : ℝ ↦ (3 / 2 : ℝ) * Real.sqrt |s|) 0 :=
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)).continuousAt
    refine squeeze_zero_norm (fun s ↦ ?_) (by simpa using hc.tendsto)
    by_cases hs : 0 ≤ s
    · simp [absThreeHalvesDeriv, hs, abs_of_nonneg hs, abs_of_nonneg (Real.sqrt_nonneg _)]
    · push Not at hs; simp [absThreeHalvesDeriv, not_le.mpr hs, abs_of_neg hs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
  · have hcont : ContinuousAt (fun s : ℝ ↦ (3 / 2 : ℝ) * Real.sqrt s) t :=
      (continuous_const.mul Real.continuous_sqrt).continuousAt
    exact hcont.congr <| Eventually.mono (isOpen_Ioi.mem_nhds ht_pos) fun s hs ↦ by
      simp [absThreeHalvesDeriv, hs.le]

private lemma contDiff_one_abs_rpow_three_halves :
    ContDiff ℝ 1 (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_abs_rpow_three_halves t).differentiableAt, ?_⟩
  rw [show deriv (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ)) = absThreeHalvesDeriv from
    funext fun t ↦ (hasDerivAt_abs_rpow_three_halves t).deriv]
  exact continuous_absThreeHalvesDeriv

private def coord2CLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma contDiff_one_pinchedPhi : ContDiff ℝ 1 pinchedPhi :=
  ((contDiff_const.sub ((coord2CLM 0).contDiff.pow 2)).sub ((coord2CLM 1).contDiff.pow 2)).sub
    (contDiff_const.mul (contDiff_one_abs_rpow_three_halves.comp (coord2CLM 1).contDiff))

private lemma hasFDerivAt_pinchedPhi (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt pinchedPhi ((-2 * x 0) • coord2CLM 0 +
      (-2 * x 1 - (1 / 4 : ℝ) * absThreeHalvesDeriv (x 1)) • coord2CLM 1) x := by
  have hsq (i : Fin 2) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i ^ 2)
      ((2 * x i) • coord2CLM i) x := by
    have hc := (hasDerivAt_pow 2 (x i)).comp_hasFDerivAt x (coord2CLM i).hasFDerivAt
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
      (by ext v; simp [coord2CLM])
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * |z 1| ^ (3 / 2 : ℝ))
      (((1 / 4 : ℝ) * absThreeHalvesDeriv (x 1)) • coord2CLM 1) x := by
    have hc := ((hasDerivAt_abs_rpow_three_halves (x 1)).comp_hasFDerivAt x
      (coord2CLM 1).hasFDerivAt).const_mul (1 / 4 : ℝ)
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
      (by ext v; simp [coord2CLM, mul_assoc])
  refine ((((hasFDerivAt_const (1 : ℝ) x).sub (hsq 0)).sub (hsq 1)).sub h2).congr_fderiv ?_
  ext v; simp only [sub_apply, zero_apply, add_apply, smul_apply, smul_eq_mul]
  change 0 - 2 * x 0 * v 0 - 2 * x 1 * v 1 - 1 / 4 * absThreeHalvesDeriv (x 1) * v 1 =
    -2 * x 0 * v 0 + (-2 * x 1 - 1 / 4 * absThreeHalvesDeriv (x 1)) * v 1
  ring

private lemma exists_local_c1_chart_of_contDiff_defining_fn
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hderiv : HasFDerivAt φ (a • coord2CLM 0 + b • coord2CLM 1) x₀) (j : Fin 2)
    (hj : (j = 0 → b ≠ 0) ∧ (j = 1 → a ≠ 0)) :
    ∃ (U V : Set (EuclideanSpace ℝ (Fin 2)))
      (Φ Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
      LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧ ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
      ∀ x ∈ U, 0 < φ x ↔ 0 < Φ x ⟨0, by decide⟩ := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ φ x • e0 + x j • e1
  have hΦ_cd : ContDiff ℝ 1 Φ :=
    (hφ.smul contDiff_const).add ((coord2CLM j).contDiff.smul contDiff_const)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (a • coord2CLM 0 + b • coord2CLM 1).smulRight e0 + (coord2CLM j).smulRight e1
  have hΦ_d : HasFDerivAt Φ L x₀ :=
    (hderiv.smul_const e0).add ((coord2CLM j).hasFDerivAt.smul_const e1)
  have hL_inj : Function.Injective L := fun v₁ v₂ hEq ↦ by
    set v := v₁ - v₂
    have hv : L v = 0 := by rw [map_sub, hEq, sub_self]
    have hv0 : a * v 0 + b * v 1 = 0 := by
      simpa [L, e0, e1, coord2CLM] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv
    have hvj : v j = 0 := by
      simpa [L, e0, e1, coord2CLM] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hv
    refine sub_eq_zero.mp ?_
    fin_cases j
    · have hvj0 : v 0 = 0 := hvj
      have hv1 : v 1 = 0 := (mul_eq_zero.mp (by simpa [hvj0] using hv0)).resolve_left (hj.1 rfl)
      ext i; fin_cases i <;> assumption
    · have hvj1 : v 1 = 0 := hvj
      have hv0' : v 0 = 0 := (mul_eq_zero.mp (by simpa [hvj1] using hv0)).resolve_left (hj.2 rfl)
      ext i; fin_cases i <;> assumption
  let eL : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective L.toLinearMap
      ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv
  have hΦ_d' : HasFDerivAt Φ (eL : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) x₀ := hΦ_d
  let eΦ := hΦ_cd.contDiffAt.toOpenPartialHomeomorph Φ hΦ_d' one_ne_zero
  obtain ⟨V₁, hV₁_sub, hV₁_open, hΦx₀V₁⟩ :=
    _root_.mem_nhds_iff.mp ((hΦ_cd.contDiffAt.to_localInverse hΦ_d' one_ne_zero).eventually
      (by simp))
  let V := V₁ ∩ eΦ.target
  have hV_open : IsOpen V := hV₁_open.inter eΦ.open_target
  refine ⟨eΦ.source ∩ Φ ⁻¹' V, V, Φ, eΦ.symm,
    eΦ.continuousOn.isOpen_inter_preimage eΦ.open_source hV_open, hV_open,
    ⟨hΦ_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hΦ_d' one_ne_zero, hΦx₀V₁,
      hΦ_cd.contDiffAt.image_mem_toOpenPartialHomeomorph_target hΦ_d' one_ne_zero⟩,
    fun _ hx ↦ hx.2, fun y hy ↦ ⟨eΦ.map_target hy.2, by
      change Φ (eΦ.symm y) ∈ V; rwa [show Φ (eΦ.symm y) = y from eΦ.right_inv hy.2]⟩,
    fun x hx ↦ eΦ.left_inv hx.1, fun y hy ↦ eΦ.right_inv hy.2,
    hΦ_cd.contDiffOn, hV_open.contDiffOn_iff.mpr fun y hy ↦ hV₁_sub hy.1,
    fun x _ ↦ by simp [Φ, e0, e1]⟩

/-- The pinched disk `c1PinchedDisk` is a bounded nonempty open `C¹` domain in `ℝ²`. -/
theorem isC1Domain_c1PinchedDisk : IsC1Domain (by decide : 0 < 2) c1PinchedDisk := by
  rw [isC1Domain_iff]
  have hopen : IsOpen c1PinchedDisk := isOpen_Ioi.preimage contDiff_one_pinchedPhi.continuous
  have hbdd : Bornology.IsBounded c1PinchedDisk := by
    refine (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).subset fun x hx ↦ ?_
    rw [mem_c1PinchedDisk_iff] at hx
    have hpow_nonneg : 0 ≤ (1 / 4 : ℝ) * |x 1| ^ (3 / 2 : ℝ) := by positivity
    rw [mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖x i‖ ^ 2 < 1 := by
      rw [Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]; linarith
    exact (Real.sqrt_lt' one_pos).mpr (by simpa using hsq)
  have hne : c1PinchedDisk.Nonempty := ⟨0, by simp [mem_c1PinchedDisk_iff]⟩
  refine ⟨hopen, hbdd, hne, fun x₀ hx₀ ↦ ?_⟩
  have hφ0 : pinchedPhi x₀ = 0 := by
    have hle : pinchedPhi x₀ ≤ 0 :=
      not_lt.mp ((mem_c1PinchedDisk_iff x₀).not.mp (by simpa [hopen.interior_eq] using hx₀.2))
    have hge : 0 ≤ pinchedPhi x₀ :=
      closure_minimal (fun x hx ↦ le_of_lt ((mem_c1PinchedDisk_iff x).mp hx))
        (isClosed_Ici.preimage contDiff_one_pinchedPhi.continuous) hx₀.1
    exact le_antisymm hle hge
  have hab : -2 * x₀ 0 ≠ 0 ∨ -2 * x₀ 1 - (1 / 4 : ℝ) * absThreeHalvesDeriv (x₀ 1) ≠ 0 := by
    by_cases hx0 : x₀ 0 ≠ 0
    · exact Or.inl (mul_ne_zero (by norm_num) hx0)
    · push Not at hx0; right
      have hx1_ne : x₀ 1 ≠ 0 := fun hx1 ↦ by
        have : pinchedPhi x₀ = 1 := by simp [pinchedPhi, hx0, hx1]
        linarith
      rcases lt_or_gt_of_ne hx1_ne with hneg | hpos
      · have hs := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
        rw [absThreeHalvesDeriv, ite_eq_right (not_le.mpr hneg)]; linarith
      · have hs := Real.sqrt_pos.mpr hpos
        rw [absThreeHalvesDeriv, ite_eq_left hpos.le]; linarith
  obtain ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hch⟩ :=
    hab.elim
      (fun ha ↦ exists_local_c1_chart_of_contDiff_defining_fn contDiff_one_pinchedPhi
        (hasFDerivAt_pinchedPhi x₀) 1 ⟨fun h ↦ absurd h (by decide), fun _ ↦ ha⟩)
      (fun hb ↦ exists_local_c1_chart_of_contDiff_defining_fn contDiff_one_pinchedPhi
        (hasFDerivAt_pinchedPhi x₀) 0 ⟨fun _ ↦ hb, fun h ↦ absurd h (by decide)⟩)
  exact ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd,
    fun x hx ↦ (mem_c1PinchedDisk_iff x).trans (hch x hx)⟩

end C1PinchedDisk

/-! ### Section 2: Failure of tubular `C¹` regularity of the inward signed distance -/

section NonDifferentiability

private lemma pinchedDisk_reflect_inwardSignedDist (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.inwardSignedDist c1PinchedDisk (WithLp.toLp 2 ![x 0, -x 1]) =
      Metric.inwardSignedDist c1PinchedDisk x := by
  let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![z 0, -z 1]
  have hR_inv : ∀ z, R (R z) = z := fun z ↦ by ext i; fin_cases i <;> simp [R]
  have hR_iso : Isometry R := Isometry.of_dist_eq fun a b ↦ by
    simp only [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    congr 1; simp [R]; ring
  have hR_mem : ∀ z, R z ∈ c1PinchedDisk ↔ z ∈ c1PinchedDisk := fun z ↦ by
    simp [R, mem_c1PinchedDisk_iff]
  have hR_im : R '' c1PinchedDisk = c1PinchedDisk := by
    ext z; refine ⟨?_, fun hz ↦ ⟨R z, (hR_mem z).mpr hz, hR_inv z⟩⟩
    rintro ⟨w, hw, rfl⟩; exact (hR_mem w).mpr hw
  have hR_imc : R '' c1PinchedDiskᶜ = c1PinchedDiskᶜ := by
    ext z; refine ⟨?_, fun hz ↦ ⟨R z, by simpa [hR_mem z] using hz, hR_inv z⟩⟩
    rintro ⟨w, hw, rfl⟩; simpa [hR_mem w] using hw
  rw [Metric.inwardSignedDist_apply, Metric.inwardSignedDist_apply]
  have h1 := Metric.infDist_image hR_iso (x := x) (t := c1PinchedDisk)
  have h2 := Metric.infDist_image hR_iso (x := x) (t := c1PinchedDiskᶜ)
  rw [hR_im] at h1; rw [hR_imc] at h2; rw [h1, h2]

/-- On `c1PinchedDisk`, for every `0 < h ≤ 1 / 16`, the axis point `p = (1 - h, 0)` lies inside
`c1PinchedDisk` at signed distance `< h`, and admits a nearest boundary point `q` with `q 1 ≠ 0`. -/
private lemma pinchedDisk_exists_offAxis_nearest {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1 / 16) :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - h, 0]
    p ∈ c1PinchedDisk ∧ 0 < Metric.inwardSignedDist c1PinchedDisk p ∧
      Metric.inwardSignedDist c1PinchedDisk p < h ∧
      ∃ q ∈ frontier c1PinchedDisk,
        Metric.inwardSignedDist c1PinchedDisk p = dist p q ∧ q 1 ≠ 0 := by
  intro p
  have hC1 := isC1Domain_c1PinchedDisk
  have hp_mem : p ∈ c1PinchedDisk := by
    rw [mem_c1PinchedDisk_iff]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero,
      Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero, sub_zero]
    nlinarith
  let s : ℝ := h / 8
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 / 128 := by simp only [s]; linarith
  have hrad_pos : 0 < 1 - s ^ 4 - (1 / 4 : ℝ) * s ^ 3 := by
    have : s ^ 4 ≤ (1 / 128 : ℝ) ^ 4 := pow_le_pow_left₀ hs_pos.le hs_le 4
    have : s ^ 3 ≤ (1 / 128 : ℝ) ^ 3 := pow_le_pow_left₀ hs_pos.le hs_le 3
    nlinarith
  let a := Real.sqrt (1 - s ^ 4 - (1 / 4 : ℝ) * s ^ 3)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hrad_pos
  have ha_sq : a ^ 2 = 1 - s ^ 4 - (1 / 4 : ℝ) * s ^ 3 := Real.sq_sqrt hrad_pos.le
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, s ^ 2]
  have hw_rpow : |s ^ 2| ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [abs_of_pos (sq_pos_of_pos hs_pos), ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
    norm_num
  have hw_compl : w ∈ c1PinchedDiskᶜ := by
    rw [mem_compl_iff, mem_c1PinchedDisk_iff, not_lt]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, hw_rpow, ha_sq]; linarith
  have hdist_pw : dist p w < h := by
    have h1ma : 1 - a ≤ s := by
      have _hprod : (1 - a) * (1 + a) = s ^ 4 + (1 / 4 : ℝ) * s ^ 3 := by nlinarith [ha_sq]
      have hsmall : s ^ 4 + (1 / 4 : ℝ) * s ^ 3 ≤ s := by
        have h1 : s ^ 3 ≤ s := by nlinarith
        have h2 : s ^ 4 ≤ s ^ 3 := by nlinarith
        nlinarith
      nlinarith
    have hsq_id : dist p w ^ 2 = h ^ 2 + 2 * (1 - h) * (1 - a) - (1 / 4 : ℝ) * s ^ 3 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
      simp only [PiLp.sub_apply, p, w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith [ha_sq]
    have hnum_neg : 2 * (1 - h) * (1 - a) - (1 / 4 : ℝ) * s ^ 3 < 0 := by
      have hprod : (1 + a) * (2 * (1 - h) * (1 - a) - (1 / 4 : ℝ) * s ^ 3) =
          s ^ 3 * (2 * (1 - h) * s + (1 / 4 : ℝ) * (1 - a) - h / 2) := by
        have : (1 + a) * (1 - a) = s ^ 4 + (1 / 4 : ℝ) * s ^ 3 := by nlinarith [ha_sq]
        nlinarith
      have hfac_neg : 2 * (1 - h) * s + (1 / 4 : ℝ) * (1 - a) - h / 2 < 0 := by
        have : 2 * (1 - h) * s ≤ 2 * s := by nlinarith
        simp only [s] at this h1ma ⊢; linarith
      have : (1 + a) * (2 * (1 - h) * (1 - a) - (1 / 4 : ℝ) * s ^ 3) < 0 := by
        rw [hprod]; exact mul_neg_of_pos_of_neg (pow_pos hs_pos 3) hfac_neg
      nlinarith
    nlinarith [dist_nonneg (x := p) (y := w)]
  have hdp_pos : 0 < Metric.inwardSignedDist c1PinchedDisk p :=
    (Metric.inwardSignedDist_pos_iff_mem_interior ⟨w, hw_compl⟩).mpr
      (by rwa [hC1.isOpen.interior_eq])
  have hdp_lt : Metric.inwardSignedDist c1PinchedDisk p < h := by
    rw [Metric.inwardSignedDist_apply, infDist_zero_of_mem hp_mem, sub_zero]
    exact lt_of_le_of_lt (infDist_le_dist_of_mem hw_compl) hdist_pw
  obtain ⟨q, hq, hq_dist⟩ :=
    hC1.isCompact_frontier.exists_infDist_eq_dist (isC1Domain_frontier_nonempty hC1) p
  have hdp_eq : Metric.inwardSignedDist c1PinchedDisk p = dist p q := by
    rw [← hq_dist]
    exact Metric.inwardSignedDist_eq_infDist_frontier_of_mem_closure hC1.nonempty ⟨w, hw_compl⟩
      (subset_closure hp_mem)
  refine ⟨hp_mem, hdp_pos, hdp_lt, q, hq, hdp_eq, fun hq1 ↦ ?_⟩
  have hφq : pinchedPhi q = 0 := by
    have hle : pinchedPhi q ≤ 0 :=
      not_lt.mp ((mem_c1PinchedDisk_iff q).not.mp (by simpa [hC1.isOpen.interior_eq] using hq.2))
    have hge : 0 ≤ pinchedPhi q :=
      closure_minimal (fun x hx ↦ le_of_lt ((mem_c1PinchedDisk_iff x).mp hx))
        (isClosed_Ici.preimage contDiff_one_pinchedPhi.continuous) hq.1
    exact le_antisymm hle hge
  have hq0_sq : q 0 ^ 2 = 1 := by
    have : 1 - q 0 ^ 2 - 0 - 0 = 0 := by simpa [pinchedPhi, hq1] using hφq
    linarith
  have h0 : |1 - h - q 0| ≤ dist p q := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hle : (1 - h - q 0) ^ 2 ≤ ∑ i : Fin 2, ‖(p - q) i‖ ^ 2 := by
      rw [Fin.sum_univ_two]
      simp only [PiLp.sub_apply, p, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hle)
  rcases sq_eq_one_iff.mp hq0_sq with h1 | hm1
  · rw [h1, show 1 - h - 1 = -h by ring, abs_neg, abs_of_pos hh_pos] at h0; linarith
  · rw [hm1, show 1 - h - -1 = 2 - h by ring, abs_of_pos (by linarith)] at h0; linarith

/-- If `Metric.inwardSignedDist Ω` is differentiable at `p` and attains its positive value
`dist p q` at `q ∈ Ωᶜ`, then `gradient (Metric.inwardSignedDist Ω) p = -(d p)⁻¹ • (q - p)`. -/
private lemma gradient_inwardSignedDist_eq_neg_unit_of_nearest {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {p q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Ωᶜ)
    (hdp_pos : 0 < Metric.inwardSignedDist Ω p)
    (hdp_eq : Metric.inwardSignedDist Ω p = dist p q)
    (hdiff : DifferentiableAt ℝ (Metric.inwardSignedDist Ω) p) :
    gradient (Metric.inwardSignedDist Ω) p = -((Metric.inwardSignedDist Ω p)⁻¹ • (q - p)) := by
  let d := Metric.inwardSignedDist Ω
  set g := gradient d p
  let u := (d p)⁻¹ • (q - p)
  have hu_norm : ‖u‖ = 1 := by
    have hqp_norm : ‖q - p‖ = d p := by rw [← dist_eq_norm, dist_comm]; exact hdp_eq.symm
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdp_pos.le), hqp_norm,
      inv_mul_cancel₀ hdp_pos.ne']
  have hray : ∀ t ∈ Icc (0 : ℝ) (d p), d (p + t • u) = d p - t := fun t ht ↦ by
    have hupper : d (p + t • u) ≤ d p - t := by
      have h1 : d (p + t • u) ≤ infDist (p + t • u) Ωᶜ := by
        dsimp only [d]; rw [Metric.inwardSignedDist_apply]
        linarith [infDist_nonneg (x := p + t • u) (s := Ω)]
      have h2 : infDist (p + t • u) Ωᶜ ≤ dist (p + t • u) q := infDist_le_dist_of_mem hq
      have h3 : dist (p + t • u) q = d p - t := by
        have hqp : q - p = d p • u := by
          simp only [u, smul_smul]; rw [mul_inv_cancel₀ hdp_pos.ne', one_smul]
        rw [dist_eq_norm, show p + t • u - q = -(d p - t) • u by
          rw [show q = p + d p • u by rw [← hqp]; abel]; simp [sub_smul],
          norm_smul, norm_neg, Real.norm_of_nonneg (by linarith [ht.2]), hu_norm, mul_one]
      linarith
    have hlower : d p - t ≤ d (p + t • u) := by
      have hlip := (Metric.lipschitzWith_one_inwardSignedDist Ω).dist_le_mul p (p + t • u)
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm,
        show p - (p + t • u) = -(t • u) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg ht.1, hu_norm, mul_one] at hlip
      linarith [(abs_le.mp hlip).2]
    exact le_antisymm hupper hlower
  have hgu : ⟪g, u⟫_ℝ = -1 := by
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ d (p + t • u)) ⟪g, u⟫_ℝ (Ici 0) 0 := by
      have hd0 : HasFDerivAt d (fderiv ℝ d p) (p + (0 : ℝ) • u) := by simpa using hdiff.hasFDerivAt
      exact ((hd0.comp_hasDerivAt 0 (hasDerivAt_affine_line p u 0)).congr_deriv
        (by rw [← inner_gradient_left])).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun t : ℝ ↦ d p - t) (-1) (Ici 0) 0 :=
      (((hasDerivAt_const (0 : ℝ) (d p)).sub (hasDerivAt_id 0)).congr_deriv
        (by ring)).hasDerivWithinAt
    have hev : (fun t : ℝ ↦ d p - t) =ᶠ[𝓝[≥] 0] fun t : ℝ ↦ d (p + t • u) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hdp_pos), self_mem_nhdsWithin] with t ht1 ht2
      exact (hray t ⟨ht2, le_of_lt ht1⟩).symm
    have h1' : HasDerivWithinAt (fun t : ℝ ↦ d p - t) ⟪g, u⟫_ℝ (Ici 0) 0 :=
      h1.congr_of_eventuallyEq hev (by simp)
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) h1' h2
  have hg_norm : ‖g‖ ≤ 1 := by
    have hderiv_g : HasDerivAt (fun t : ℝ ↦ d (p + t • g)) (‖g‖ ^ 2) 0 := by
      have hd0 : HasFDerivAt d (fderiv ℝ d p) (p + (0 : ℝ) • g) := by simpa using hdiff.hasFDerivAt
      exact (hd0.comp_hasDerivAt 0 (hasDerivAt_affine_line p g 0)).congr_deriv
        (by rw [← inner_gradient_left, real_inner_self_eq_norm_sq])
    have hle_slope : ‖g‖ ^ 2 ≤ ‖g‖ := by
      refine le_of_tendsto hderiv_g.tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
      have h1 := (Metric.lipschitzWith_one_inwardSignedDist Ω).dist_le_mul (p + t • g) p
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
      calc t⁻¹ * (d (p + t • g) - d p) ≤ t⁻¹ * (t * ‖g‖) :=
            mul_le_mul_of_nonneg_left (abs_le.mp h1).2 (inv_nonneg.mpr ht_pos.le)
        _ = ‖g‖ := by field_simp [ht_pos.ne']
    nlinarith [norm_nonneg g]
  refine eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))
  have hsq : ‖g + u‖ ^ 2 ≤ 0 := by rw [norm_add_sq_real, hgu, hu_norm]; nlinarith [norm_nonneg g]
  exact le_antisymm hsq (sq_nonneg _)

/-- Reflection symmetry forces `(gradient (Metric.inwardSignedDist c1PinchedDisk) p) 1 = 0` at
every point on the horizontal axis `p 1 = 0` where the signed distance is differentiable. -/
private lemma pinchedDisk_gradient_snd_eq_zero {p : EuclideanSpace ℝ (Fin 2)} (hp1 : p 1 = 0)
    (hdiff : DifferentiableAt ℝ (Metric.inwardSignedDist c1PinchedDisk) p) :
    (gradient (Metric.inwardSignedDist c1PinchedDisk) p) 1 = 0 := by
  let d := Metric.inwardSignedDist c1PinchedDisk
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hsymm : ∀ t : ℝ, d (p + t • e1) = d (p + t • (-e1)) := fun t ↦ by
    have hR : WithLp.toLp 2 ![(p + t • e1) 0, -(p + t • e1) 1] = p + t • (-e1) := by
      ext i; fin_cases i <;> simp [hp1, e1]
    rw [← hR]
    exact (pinchedDisk_reflect_inwardSignedDist (p + t • e1)).symm
  have hd0 : HasFDerivAt d (fderiv ℝ d p) (p + (0 : ℝ) • e1) := by simpa using hdiff.hasFDerivAt
  have hd0' : HasFDerivAt d (fderiv ℝ d p) (p + (0 : ℝ) • (-e1)) := by simpa using hdiff.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ d (p + t • e1)) ⟪gradient d p, e1⟫_ℝ 0 := by
    have hc := hd0.comp_hasDerivAt 0 (hasDerivAt_affine_line p e1 0)
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [← inner_gradient_left])
  have h2 : HasDerivAt (fun t : ℝ ↦ d (p + t • (-e1))) (-⟪gradient d p, e1⟫_ℝ) 0 := by
    have hc := hd0'.comp_hasDerivAt 0 (hasDerivAt_affine_line p (-e1) 0)
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [← inner_gradient_left, inner_neg_right])
  have hEq : ⟪gradient d p, e1⟫_ℝ = -⟪gradient d p, e1⟫_ℝ :=
    h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall hsymm))
  have hge1 : ⟪gradient d p, e1⟫_ℝ = (gradient d p) 1 := by
    rw [EuclideanSpace.inner_single_right]; simp
  linarith

/-- On `c1PinchedDisk`, for every `μ > 0` there exists an interior point `x ∈ c1PinchedDisk` within
distance `< μ` of the boundary at which `Metric.inwardSignedDist c1PinchedDisk` is not
differentiable. -/
theorem exists_mem_c1PinchedDisk_not_differentiableAt_inwardSignedDist :
    ∀ μ > 0, ∃ x ∈ c1PinchedDisk,
      Metric.inwardSignedDist c1PinchedDisk x < μ ∧
      ¬ DifferentiableAt ℝ (Metric.inwardSignedDist c1PinchedDisk) x := by
  intro μ hμ
  let h : ℝ := min (μ / 2) (1 / 16)
  have hh_pos : 0 < h := lt_min (half_pos hμ) (by norm_num)
  have hh_lt_μ : h < μ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hμ)
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - h, 0]
  obtain ⟨hp_mem, hdp_pos, hdp_lt, q, hq, hdp_eq, hq1_ne⟩ :=
    pinchedDisk_exists_offAxis_nearest hh_pos (min_le_right _ _)
  refine ⟨p, hp_mem, lt_trans hdp_lt hh_lt_μ, fun hdiff ↦ ?_⟩
  have hg1_zero : (gradient (Metric.inwardSignedDist c1PinchedDisk) p) 1 = 0 :=
    pinchedDisk_gradient_snd_eq_zero (by simp [p]) hdiff
  have hq_compl : q ∈ c1PinchedDiskᶜ := by
    simpa [isC1Domain_c1PinchedDisk.isOpen.interior_eq] using hq.2
  have hg_eq := gradient_inwardSignedDist_eq_neg_unit_of_nearest hq_compl hdp_pos hdp_eq hdiff
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg_eq
  have h1' : (gradient (Metric.inwardSignedDist c1PinchedDisk) p) 1 =
      -((Metric.inwardSignedDist c1PinchedDisk p)⁻¹ * q 1) := by
    simpa [p, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply] using h1
  rw [hg1_zero] at h1'
  exact hq1_ne ((mul_eq_zero.mp (by linarith)).resolve_left (inv_ne_zero hdp_pos.ne'))

/-- On `c1PinchedDisk`, for every `μ > 0` the inward signed distance fails to be `C¹` on the open
tubular neighborhood `{x | |Metric.inwardSignedDist c1PinchedDisk x| < μ}`. -/
theorem not_contDiffOn_one_inwardSignedDist_c1PinchedDisk :
    ∀ μ > 0, ¬ ContDiffOn ℝ 1 (Metric.inwardSignedDist c1PinchedDisk)
      {x : EuclideanSpace ℝ (Fin 2) | |Metric.inwardSignedDist c1PinchedDisk x| < μ} := by
  intro μ hμ hcd
  obtain ⟨x, hx_mem, hx_lt, hndiff⟩ :=
    exists_mem_c1PinchedDisk_not_differentiableAt_inwardSignedDist μ hμ
  have hΩcne : c1PinchedDiskᶜ.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := isC1Domain_frontier_nonempty isC1Domain_c1PinchedDisk
    exact ⟨q₀, by simpa [isC1Domain_c1PinchedDisk.isOpen.interior_eq] using hq₀.2⟩
  have hpos : 0 < Metric.inwardSignedDist c1PinchedDisk x :=
    (Metric.inwardSignedDist_pos_iff_mem_interior hΩcne).mpr
      (by rwa [isC1Domain_c1PinchedDisk.isOpen.interior_eq])
  have hx_tube : x ∈ {z | |Metric.inwardSignedDist c1PinchedDisk z| < μ} := by
    change |Metric.inwardSignedDist c1PinchedDisk x| < μ
    rwa [abs_of_pos hpos]
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) |
      |Metric.inwardSignedDist c1PinchedDisk z| < μ} :=
    isOpen_Iio.preimage (continuous_abs.comp (Metric.continuous_inwardSignedDist c1PinchedDisk))
  exact hndiff ((hcd.contDiffAt (hopen.mem_nhds hx_tube)).differentiableAt one_ne_zero)

/-- Sharpness of the `C²` boundary hypothesis for tubular distance regularity: there exists a
bounded `C¹` domain in `ℝ²` whose inward signed distance fails to be `C¹` on every open tubular
neighborhood of its boundary. -/
theorem exists_isC1Domain_not_tubular_c1_inwardSignedDist :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 2)),
      IsC1Domain (by decide : 0 < 2) Ω ∧
      ∀ μ > 0, ¬ ContDiffOn ℝ 1 (Metric.inwardSignedDist Ω)
        {x : EuclideanSpace ℝ (Fin 2) | |Metric.inwardSignedDist Ω x| < μ} :=
  ⟨c1PinchedDisk, isC1Domain_c1PinchedDisk, not_contDiffOn_one_inwardSignedDist_c1PinchedDisk⟩

end NonDifferentiability

end PaperLib.PDE
