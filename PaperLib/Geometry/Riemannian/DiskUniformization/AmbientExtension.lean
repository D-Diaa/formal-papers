/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.DiskUniformization.Defs

import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
import PaperLib.Geometry.Complex.IsothermalSurface
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Ambient Smooth Metric Extension and Conformal Open Embedding of Closed Disks

Given a smooth (`C^∞`) Riemannian metric `g` on the closed complex unit disk
`Metric.closedBall (0 : ℂ) 1` (modeled on the closed Euclidean half-plane `𝓡∂ 2`), this module
extends `g` across the unit-circle boundary to a global smooth Riemannian metric on `ℂ` and embeds
`(ℂ, ĝ)` conformally onto an open domain in `ℂ`:

1. **Borel half-plane smooth extension** (`Manifold.exists_contDiff_eqOn_euclideanHalfPlane`): any
   compactly supported `C^∞` map `g₀ : EuclideanSpace ℝ (Fin 2) → G` on the closed half-plane
   `{y | 0 ≤ y 0}` with values in a real Banach space `G` extends to a global `C^∞` map on
   `EuclideanSpace ℝ (Fin 2)` by Borel summation of normal boundary Taylor jets.
2. **Closed-disk smooth extension** (`Manifold.exists_contDiff_eqOn_closedBall`): gluing local Borel
   extensions in inversion charts via a manifold partition of unity extends any smooth map
   `f : Metric.closedBall (0 : ℂ) 1 → G` to a global `C^∞` map `F : ℂ → G`.
3. **Ambient metric extension and conformal open embedding**
   (`Manifold.exists_conformal_openEmbedding_of_closedDiskMetric`): extending the frame components
   of `g` to `ℂ`, convexly interpolating with the flat Euclidean metric outside a neighborhood of
   the closed disk, forming the isothermal Riemann surface of the induced almost complex structure
   `J`, and applying Poincaré–Koebe uniformization (`Complex.poincareKoebe_uniformization_ball`)
   yields a smooth orientation-preserving open embedding `W : ℂ → ℂ` conformal along
   `closedBall (0 : ℂ) 1`.

## Main declarations

* `Manifold.exists_contDiff_eqOn_euclideanHalfPlane`: Borel `C^∞` extension of compactly supported
  smooth Banach-space-valued maps from the closed Euclidean half-plane `{y | 0 ≤ y 0}` to `ℝ²`.
* `Manifold.exists_contDiff_eqOn_closedBall`: global `C^∞` extension of smooth maps from
  `Metric.closedBall (0 : ℂ) 1` (modeled on `𝓡∂ 2`) to `ℂ`.
* `Manifold.exists_conformal_openEmbedding_of_closedDiskMetric`: existence of a global smooth
  orientation-preserving open embedding `W : ℂ → ℂ` whose Euclidean pullback on
  `Metric.closedBall (0 : ℂ) 1` is a smooth positive multiple `κ • g`.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Real

namespace Manifold

/-! ### 1. Borel `C^∞` extension from the closed Euclidean half-plane -/

section SmoothHalfPlaneExtension

private abbrev halfPlaneProd : Set (ℝ × ℝ) := univ ×ˢ Ici (0 : ℝ)

private theorem uniqueDiffOn_halfPlaneProd : UniqueDiffOn ℝ halfPlaneProd :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

private theorem closure_interior_halfPlaneProd :
    closure (interior halfPlaneProd) = halfPlaneProd := by
  rw [halfPlaneProd, interior_prod_eq, interior_univ, interior_Ici,
    closure_prod_eq, closure_univ, closure_Ioi]

section HalfPlaneDerivs

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private def d1Half (h : ℝ × ℝ → G) (p : ℝ × ℝ) : G := fderivWithin ℝ h halfPlaneProd p (1, 0)

private def d2Half (h : ℝ × ℝ → G) (p : ℝ × ℝ) : G := fderivWithin ℝ h halfPlaneProd p (0, 1)

private theorem contDiffOn_d1Half {h : ℝ × ℝ → G} (hh : ContDiffOn ℝ ∞ h halfPlaneProd) :
    ContDiffOn ℝ ∞ (d1Half h) halfPlaneProd :=
  (hh.fderivWithin uniqueDiffOn_halfPlaneProd (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem contDiffOn_d2Half {h : ℝ × ℝ → G} (hh : ContDiffOn ℝ ∞ h halfPlaneProd) :
    ContDiffOn ℝ ∞ (d2Half h) halfPlaneProd :=
  (hh.fderivWithin uniqueDiffOn_halfPlaneProd (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem contDiffOn_iterate_d2Half {h : ℝ × ℝ → G} (hh : ContDiffOn ℝ ∞ h halfPlaneProd)
    (k : ℕ) : ContDiffOn ℝ ∞ (d2Half^[k] h) halfPlaneProd := by
  induction k generalizing h with
  | zero => exact hh
  | succ k ih => rw [Function.iterate_succ]; exact ih (contDiffOn_d2Half hh)

private theorem eqOn_iterate_d2Half {h₁ h₂ : ℝ × ℝ → G} (heq : EqOn h₁ h₂ halfPlaneProd) (k : ℕ) :
    EqOn (d2Half^[k] h₁) (d2Half^[k] h₂) halfPlaneProd := by
  induction k generalizing h₁ h₂ with
  | zero => exact heq
  | succ k ih =>
    intro p hp; rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (fun q hq ↦ by simp only [d2Half, fderivWithin_congr heq (heq hq)]) hp

private theorem iterate_d2Half_apply_eq_iteratedFDerivWithin {f : ℝ × ℝ → G}
    (hf : ContDiffOn ℝ ∞ f halfPlaneProd) (k : ℕ) {p : ℝ × ℝ} (hp : p ∈ halfPlaneProd) :
    d2Half^[k] f p = iteratedFDerivWithin ℝ k f halfPlaneProd p (fun _ ↦ (0, 1)) := by
  induction k generalizing p with
  | zero => simp [iteratedFDerivWithin_zero_apply]
  | succ k ih =>
    have hd := hf.differentiableOn_iteratedFDerivWithin (m := k) (by norm_cast; simp)
      uniqueDiffOn_halfPlaneProd p hp
    have heq : EqOn (d2Half^[k] f)
        (fun q ↦ iteratedFDerivWithin ℝ k f halfPlaneProd q (fun _ ↦ (0, 1))) halfPlaneProd :=
      fun _ hq ↦ ih hq
    rw [Function.iterate_succ_apply', d2Half, fderivWithin_congr heq (ih hp),
      fderivWithin_continuousMultilinear_apply_const_apply (uniqueDiffOn_halfPlaneProd p hp) hd,
      iteratedFDerivWithin_succ_apply_left]; rfl

private theorem d2Half_d1Half_eq_on {h : ℝ × ℝ → G} (hh : ContDiffOn ℝ ∞ h halfPlaneProd) :
    EqOn (d2Half (d1Half h)) (d1Half (d2Half h)) halfPlaneProd := fun p hp ↦ by
  have hdiff : DifferentiableWithinAt ℝ (fderivWithin ℝ h halfPlaneProd) halfPlaneProd p :=
    ((hh.fderivWithin uniqueDiffOn_halfPlaneProd (m := ∞) (by simp)) p hp).differentiableWithinAt
      (by simp)
  let ev1 : ((ℝ × ℝ) →L[ℝ] G) →L[ℝ] G := ContinuousLinearMap.apply ℝ G (1, 0)
  let ev2 : ((ℝ × ℝ) →L[ℝ] G) →L[ℝ] G := ContinuousLinearMap.apply ℝ G (0, 1)
  have hev1 : fderivWithin ℝ (d1Half h) halfPlaneProd p =
      ev1.comp (fderivWithin ℝ (fderivWithin ℝ h halfPlaneProd) halfPlaneProd p) :=
    (ev1.hasFDerivAt.comp_hasFDerivWithinAt p hdiff.hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_halfPlaneProd p hp)
  have hev2 : fderivWithin ℝ (d2Half h) halfPlaneProd p =
      ev2.comp (fderivWithin ℝ (fderivWithin ℝ h halfPlaneProd) halfPlaneProd p) :=
    (ev2.hasFDerivAt.comp_hasFDerivWithinAt p hdiff.hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_halfPlaneProd p hp)
  have hsymm := (hh p hp).isSymmSndFDerivWithinAt (by simp : minSmoothness ℝ 2 ≤ ∞)
    uniqueDiffOn_halfPlaneProd (closure_interior_halfPlaneProd.symm ▸ hp) hp
  change fderivWithin ℝ (d1Half h) halfPlaneProd p (0, 1) =
    fderivWithin ℝ (d2Half h) halfPlaneProd p (1, 0)
  rw [hev1, hev2]; exact hsymm (0, 1) (1, 0)

private theorem iterate_d2Half_d1Half_eq_on {h : ℝ × ℝ → G} (hh : ContDiffOn ℝ ∞ h halfPlaneProd)
    (k : ℕ) : EqOn (d2Half^[k] (d1Half h)) (d1Half (d2Half^[k] h)) halfPlaneProd := by
  induction k generalizing h with
  | zero => exact fun _ _ ↦ rfl
  | succ k ih =>
    intro p hp; rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact (eqOn_iterate_d2Half (d2Half_d1Half_eq_on hh) k hp).trans (ih (contDiffOn_d2Half hh) hp)

private theorem d1Half_eq_zero_of_bdry_zero {g : ℝ × ℝ → G} (hg : ContDiffOn ℝ ∞ g halfPlaneProd)
    (h0 : ∀ z : ℝ, g (z, 0) = 0) (y : ℝ) : d1Half g (y, 0) = 0 := by
  have hyS : (y, (0 : ℝ)) ∈ halfPlaneProd := ⟨trivial, le_rfl⟩
  have hgd := ((hg (y, 0) hyS).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hmem : ∀ᶠ z : ℝ in 𝓝 y, (z, (0 : ℝ)) ∈ halfPlaneProd :=
    Filter.Eventually.of_forall fun _ ↦ ⟨trivial, le_rfl⟩
  have hline : HasDerivAt (fun z : ℝ ↦ (z, (0 : ℝ))) (1, 0) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y (0 : ℝ))
  have hcomp : HasDerivAt (fun z : ℝ ↦ g (z, 0)) (d1Half g (y, 0)) y :=
    hgd.comp_hasDerivAt y hline hmem
  exact hcomp.unique (by simpa [funext h0] using hasDerivAt_const y (0 : G))

end HalfPlaneDerivs

private theorem iteratedFDerivWithin_eq_zero_of_iterate_d2Half_zero
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {h : ℝ × ℝ → G}
    (hh : ContDiffOn ℝ ∞ h halfPlaneProd) (hzero : ∀ r : ℕ, ∀ y : ℝ, d2Half^[r] h (y, 0) = 0)
    (m : ℕ) (y : ℝ) : iteratedFDerivWithin ℝ m h halfPlaneProd (y, 0) = 0 := by
  induction m generalizing G h y with
  | zero => ext v; simpa using hzero 0 y
  | succ m ih =>
    have hyS : (y, (0 : ℝ)) ∈ halfPlaneProd := ⟨trivial, le_rfl⟩
    rw [iteratedFDerivWithin_succ_eq_comp_right uniqueDiffOn_halfPlaneProd hyS, Function.comp_apply]
    have hh' := hh.fderivWithin uniqueDiffOn_halfPlaneProd (m := ∞) (by simp)
    have hzero' (r : ℕ) (z : ℝ) : d2Half^[r] (fderivWithin ℝ h halfPlaneProd) (z, 0) = 0 := by
      have hzS : (z, (0 : ℝ)) ∈ halfPlaneProd := ⟨trivial, le_rfl⟩
      have he1 : (d2Half^[r] (fderivWithin ℝ h halfPlaneProd) (z, 0)) (1, 0) = 0 := by
        rw [iterate_d2Half_apply_eq_iteratedFDerivWithin hh' r hzS,
          ← iteratedFDerivWithin_clm_apply_const_apply uniqueDiffOn_halfPlaneProd hh' (by simp) hzS]
        change (iteratedFDerivWithin ℝ r (d1Half h) halfPlaneProd (z, 0)) (fun _ ↦ (0, 1)) = 0
        rw [← iterate_d2Half_apply_eq_iteratedFDerivWithin (contDiffOn_d1Half hh) r hzS,
          iterate_d2Half_d1Half_eq_on hh r hzS]
        exact d1Half_eq_zero_of_bdry_zero (contDiffOn_iterate_d2Half hh r) (hzero r) z
      have he2 : (d2Half^[r] (fderivWithin ℝ h halfPlaneProd) (z, 0)) (0, 1) = 0 := by
        rw [iterate_d2Half_apply_eq_iteratedFDerivWithin hh' r hzS,
          ← iteratedFDerivWithin_clm_apply_const_apply uniqueDiffOn_halfPlaneProd hh' (by simp) hzS]
        change (iteratedFDerivWithin ℝ r (d2Half h) halfPlaneProd (z, 0)) (fun _ ↦ (0, 1)) = 0
        rw [← iterate_d2Half_apply_eq_iteratedFDerivWithin (contDiffOn_d2Half hh) r hzS,
          ← Function.iterate_succ_apply]; exact hzero (r + 1) z
      refine ContinuousLinearMap.ext fun w ↦ ?_
      have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      change (d2Half^[r] (fderivWithin ℝ h halfPlaneProd) (z, 0)) w = 0
      rw [hw, map_add, map_smul, map_smul, he1, he2, smul_zero, smul_zero, add_zero]
    rw [ih hh' hzero' y, map_zero]

private def borelCutoff : ℝ → ℝ := (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℝ))

private theorem eventuallyEq_one_borelCutoff : borelCutoff =ᶠ[𝓝 0] 1 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  exact ContDiffBump.one_of_mem_closedBall _ (Metric.ball_subset_closedBall ht)

private def scaleSecondCLM (r : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem norm_scaleSecondCLM_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ‖scaleSecondCLM r⁻¹‖ ≤ r⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr0.le) fun p ↦ ?_
  have hr_ge : (1 : ℝ) ≤ r⁻¹ := one_le_inv₀ hr0 |>.mpr hr1
  simp only [scaleSecondCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖p.1‖ = 1 * ‖p.1‖ := (one_mul _).symm
      _ ≤ r⁻¹ * max ‖p.1‖ ‖p.2‖ :=
        mul_le_mul hr_ge (le_max_left _ _) (norm_nonneg _) (inv_nonneg.mpr hr0.le)
  · rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hr0.le)

private theorem iteratedDeriv_pow_div_factorial (k r : ℕ) :
    iteratedDeriv r (fun t : ℝ ↦ (t ^ k / (k.factorial : ℝ))) 0 = if r = k then 1 else 0 := by
  rw [show (fun t : ℝ ↦ t ^ k / (k.factorial : ℝ)) = fun t : ℝ ↦ (k.factorial : ℝ)⁻¹ * t ^ k from
    funext fun t ↦ div_eq_inv_mul (t ^ k) _, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  by_cases hrk : r ≤ k
  · by_cases he : r = k
    · subst he; have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      simp [Nat.descFactorial_self, inv_mul_cancel₀ hfac]
    · simp [he, zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hrk he))]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hrk), show r ≠ k by omega]

private theorem exists_contDiff_eqOn_halfPlaneProd
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {u : ℝ × ℝ → G} (hu : ContDiffOn ℝ ∞ u halfPlaneProd) (hc : HasCompactSupport u) :
    ∃ F_ext : ℝ × ℝ → G, ContDiff ℝ ∞ F_ext ∧ ∀ p ∈ halfPlaneProd, F_ext p = u p := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_ball (0 : ℝ × ℝ) |>.mp hc.isCompact.isBounded
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu_zero (p : ℝ × ℝ) (hp : R < |p.1|) : u p = 0 := by
    by_contra hne; have hmem := hR₀ (subset_tsupport u hne)
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hmem
    have hle1 : |p.1| ≤ R₀ := (le_max_left _ _).trans hmem.le
    have hle2 : R₀ ≤ R := le_max_left _ _; linarith
  let A : ℕ → ℝ → G := fun k y ↦ d2Half^[k] u (y, 0)
  have hA_cd (k : ℕ) : ContDiff ℝ ∞ (A k) := contDiffOn_univ.mp <|
    (contDiffOn_iterate_d2Half hu k).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun _ _ ↦ ⟨trivial, le_rfl⟩
  have hA_supp (k : ℕ) : HasCompactSupport (A k) :=
    HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun y hy ↦ by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
      have habs : R < |y| := by
        rcases hy with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact hgt
      have hopen : IsOpen {q : ℝ × ℝ | R < |q.1|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
      have hev : u =ᶠ[𝓝[halfPlaneProd] (y, 0)] 0 :=
        nhdsWithin_le_nhds <|
          Filter.eventually_of_mem (hopen.mem_nhds habs) fun q hq ↦ hu_zero q hq
      change d2Half^[k] u (y, 0) = 0
      rw [iterate_d2Half_apply_eq_iteratedFDerivWithin hu k ⟨trivial, le_rfl⟩,
        hev.iteratedFDerivWithin_eq (hu_zero (y, 0) habs) k]; simp
  let Φ : ℕ → ℝ × ℝ → G := fun k p ↦ (borelCutoff p.2 * (p.2 ^ k / (k.factorial : ℝ))) • A k p.1
  have hΦ_cd (k : ℕ) : ContDiff ℝ ∞ (Φ k) :=
    (((ContDiffBump.contDiff _).comp contDiff_snd).mul
      ((contDiff_snd.pow k).div_const (k.factorial : ℝ))).smul ((hA_cd k).comp contDiff_fst)
  have hΦ_supp (k : ℕ) : HasCompactSupport (Φ k) := by
    obtain ⟨K₁, hK₁_comp, hK₁⟩ := exists_compact_iff_hasCompactSupport.mpr (hA_supp k)
    obtain ⟨K₂, hK₂_comp, hK₂⟩ := exists_compact_iff_hasCompactSupport.mpr
      (ContDiffBump.hasCompactSupport
        (f := (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℝ))))
    refine HasCompactSupport.intro (hK₁_comp.prod hK₂_comp) fun p hp ↦ ?_
    by_cases hp1 : p.1 ∈ K₁
    · have hcut : borelCutoff p.2 = 0 := hK₂ p.2 fun h2 ↦ hp ⟨hp1, h2⟩; simp [Φ, hcut]
    · simp [Φ, hK₁ p.1 hp1]
  choose B hB_nonneg hB using fun k ↦ (hΦ_supp k).exists_bound_iteratedFDeriv (hΦ_cd k) k
  let r : ℕ → ℝ := fun k ↦ min 1 ((1 / 2 : ℝ) ^ k / (1 + B k))
  have hr_pos (k : ℕ) : 0 < r k :=
    have := hB_nonneg k; lt_min zero_lt_one (div_pos (by positivity) (by linarith))
  have hr_le_one (k : ℕ) : r k ≤ 1 := min_le_left _ _
  have hr_mul_B (k : ℕ) : r k * B k ≤ (1 / 2 : ℝ) ^ k := by
    have hB0 := hB_nonneg k; have h1B : 0 < 1 + B k := by linarith
    calc r k * B k ≤ ((1 / 2 : ℝ) ^ k / (1 + B k)) * (1 + B k) :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hB0).trans
            (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by positivity) h1B.le))
      _ = (1 / 2 : ℝ) ^ k := div_mul_cancel₀ _ h1B.ne'
  let φ : ℕ → ℝ × ℝ → G := fun k p ↦ (r k) ^ k • Φ k (scaleSecondCLM (r k)⁻¹ p)
  have hφ_cd (k : ℕ) : ContDiff ℝ ∞ (φ k) :=
    ((hΦ_cd k).comp (scaleSecondCLM (r k)⁻¹).contDiff).const_smul ((r k) ^ k)
  have hφ_supp (k : ℕ) : HasCompactSupport (φ k) := by
    obtain ⟨K, hK_comp, hK⟩ := exists_compact_iff_hasCompactSupport.mpr (hΦ_supp k)
    refine HasCompactSupport.intro (hK_comp.image (scaleSecondCLM (r k)).continuous) fun p hp ↦ ?_
    have hpK : scaleSecondCLM (r k)⁻¹ p ∉ K := fun hmem ↦ hp ⟨scaleSecondCLM (r k)⁻¹ p, hmem, by
      ext <;> simp [scaleSecondCLM, mul_inv_cancel_left₀ (hr_pos k).ne']⟩
    simp [φ, hK _ hpK]
  have hφ_tail (m k : ℕ) (hmk : m < k) (p : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m (φ k) p‖ ≤ (1 / 2 : ℝ) ^ k := by
    have hrk0 := hr_pos k
    have hcomp : iteratedFDeriv ℝ m (fun q ↦ Φ k (scaleSecondCLM (r k)⁻¹ q)) p =
        (iteratedFDeriv ℝ m (Φ k) (scaleSecondCLM (r k)⁻¹ p)).compContinuousLinearMap
          (fun _ ↦ scaleSecondCLM (r k)⁻¹) :=
      (scaleSecondCLM (r k)⁻¹).iteratedFDeriv_comp_right (hΦ_cd k) p (by simp)
    have hsm : iteratedFDeriv ℝ m (φ k) p =
        (r k) ^ k • iteratedFDeriv ℝ m (fun q ↦ Φ k (scaleSecondCLM (r k)⁻¹ q)) p :=
      iteratedFDeriv_const_smul_apply (a := (r k) ^ k)
        (((hΦ_cd k).of_le (by simp)).comp (scaleSecondCLM (r k)⁻¹).contDiff).contDiffAt
    rw [hsm, hcomp, norm_smul, Real.norm_of_nonneg (pow_nonneg hrk0.le k)]
    have hop := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ m (Φ k) (scaleSecondCLM (r k)⁻¹ p))
      (fun _ : Fin m ↦ scaleSecondCLM (r k)⁻¹)
    rw [Finset.prod_const, Finset.card_fin] at hop
    have hLm := pow_le_pow_left₀ (norm_nonneg _) (norm_scaleSecondCLM_le hrk0 (hr_le_one k)) m
    set rk : ℝ := r k
    have hpow_eq : rk ^ k * (rk⁻¹) ^ m = rk ^ (k - m) := by
      conv_lhs => rw [(Nat.sub_add_cancel hmk.le).symm, pow_add]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hrk0.ne', one_pow, mul_one]
    have hpow_le : rk ^ (k - m) ≤ rk := by
      simpa using pow_le_pow_of_le_one hrk0.le (hr_le_one k) (show 1 ≤ k - m by omega)
    have hprod_le := mul_le_mul (hB k m hmk.le (scaleSecondCLM rk⁻¹ p)) hLm
      (pow_nonneg (norm_nonneg _) m) (hB_nonneg k)
    calc rk ^ k * ‖(iteratedFDeriv ℝ m (Φ k) (scaleSecondCLM rk⁻¹ p)).compContinuousLinearMap
            (fun _ ↦ scaleSecondCLM rk⁻¹)‖
        ≤ rk ^ k * (B k * (rk⁻¹) ^ m) :=
          (mul_le_mul_of_nonneg_left hop (pow_nonneg hrk0.le k)).trans
            (mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hrk0.le k))
      _ = rk ^ (k - m) * B k := by linear_combination B k * hpow_eq
      _ ≤ (1 / 2 : ℝ) ^ k := (mul_le_mul_of_nonneg_right hpow_le (hB_nonneg k)).trans (hr_mul_B k)
  choose C hC using fun (m k : ℕ) ↦
    let ⟨C, _, hC⟩ := (hφ_supp k).exists_bound_iteratedFDeriv (hφ_cd k) m
    (⟨C, fun p ↦ hC m le_rfl p⟩ : ∃ C, ∀ p, ‖iteratedFDeriv ℝ m (φ k) p‖ ≤ C)
  let wBound : ℕ → ℕ → ℝ := fun m k ↦ if k ≤ m then C m k else (1 / 2 : ℝ) ^ k
  have hw_sum (m : ℕ) : Summable (wBound m) := by
    refine summable_geometric_two.congr_cofinite ?_; rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_gt_atTop m] with k hk
    exact (ite_eq_right (not_le.mpr hk)).symm
  have hw_le (m k : ℕ) (p : ℝ × ℝ) : ‖iteratedFDeriv ℝ m (φ k) p‖ ≤ wBound m k := by
    by_cases hkm : k ≤ m
    · simpa only [wBound, ite_eq_left hkm] using hC m k p
    · simpa only [wBound, ite_eq_right hkm] using hφ_tail m k (not_le.mp hkm) p
  let v : ℝ × ℝ → G := fun p ↦ ∑' k, φ k p
  have hv_cd : ContDiff ℝ ∞ v := contDiff_tsum (fun k ↦ (hφ_cd k).of_le (by simp))
    (fun m _ ↦ hw_sum m) (fun m k p _ ↦ hw_le m k p)
  have hφ_jet (m k : ℕ) (y : ℝ) :
      iteratedFDeriv ℝ m (φ k) (y, 0) (fun _ ↦ (0, 1)) = if m = k then A m y else 0 := by
    have hslice := ((hφ_cd k).contDiffAt (x := (y, 0))).iteratedFDeriv_prod_right m (by simp)
    rw [show iteratedFDeriv ℝ m (φ k) (y, 0) (fun _ ↦ (0, 1)) =
      iteratedDeriv m (fun t : ℝ ↦ φ k (y, t)) 0 by rw [iteratedDeriv, hslice]; rfl]
    have hev_cut : (fun t : ℝ ↦ borelCutoff ((r k)⁻¹ * t)) =ᶠ[𝓝 (0 : ℝ)] 1 := by
      have hc0 : ContinuousAt (fun t : ℝ ↦ (r k)⁻¹ * t) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      exact hc0.eventually ((mul_zero (r k)⁻¹) ▸ eventuallyEq_one_borelCutoff)
    have hev_slice : (fun t : ℝ ↦ φ k (y, t)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ (t ^ k / (k.factorial : ℝ)) • A k y := by
      filter_upwards [hev_cut] with t ht
      have h1t : borelCutoff ((r k)⁻¹ * t) = 1 := ht
      have hpow : (r k) ^ k * (((r k)⁻¹ * t) ^ k / (k.factorial : ℝ)) =
          t ^ k / (k.factorial : ℝ) := by
        rw [mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (hr_pos k).ne', one_pow, one_mul]
      simp only [φ, Φ, scaleSecondCLM, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', smul_apply, ContinuousLinearMap.coe_snd',
        smul_eq_mul, h1t, one_mul, smul_smul, hpow]
    rw [hev_slice.iteratedDeriv_eq]
    let hlin : ℝ →L[ℝ] G := (ContinuousLinearMap.id ℝ ℝ).smulRight (A k y)
    have hcd_poly : ContDiffAt ℝ m (fun t : ℝ ↦ t ^ k / (k.factorial : ℝ)) 0 :=
      ((contDiff_id.pow k).div_const (k.factorial : ℝ)).contDiffAt
    rw [show (fun t : ℝ ↦ (t ^ k / (k.factorial : ℝ)) • A k y) =
      hlin ∘ fun t : ℝ ↦ t ^ k / (k.factorial : ℝ) from funext fun t ↦ by simp [hlin],
      hlin.iteratedDeriv_comp_left hcd_poly le_rfl, iteratedDeriv_pow_div_factorial]
    split_ifs with hmk <;> simp [hlin, hmk]
  have hv_d2 (m : ℕ) (y : ℝ) : d2Half^[m] v (y, 0) = A m y := by
    have hyS : (y, (0 : ℝ)) ∈ halfPlaneProd := ⟨trivial, le_rfl⟩
    rw [iterate_d2Half_apply_eq_iteratedFDerivWithin hv_cd.contDiffOn m hyS,
      iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_halfPlaneProd
        (hv_cd.contDiffAt.of_le (by simp)) hyS]
    have hsum_eq : iteratedFDeriv ℝ m v (y, 0) = ∑' k, iteratedFDeriv ℝ m (φ k) (y, 0) :=
      iteratedFDeriv_tsum_apply (fun k ↦ (hφ_cd k).of_le (by simp))
        (fun j _ ↦ hw_sum j) (fun j k p _ ↦ hw_le j k p) le_top (y, 0)
    let ev : ((ℝ × ℝ) [×m]→L[ℝ] G) →L[ℝ] G :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × ℝ) G (fun _ ↦ (0, 1))
    change ev (iteratedFDeriv ℝ m v (y, 0)) = A m y
    rw [hsum_eq, ev.map_tsum (.of_norm_bounded (hw_sum m) fun k ↦ hw_le m k (y, 0))]
    change (∑' k, iteratedFDeriv ℝ m (φ k) (y, 0) (fun _ ↦ (0, 1))) = A m y
    simp_rw [hφ_jet m _ y]; simpa only [eq_comm] using (tsum_ite_eq m (fun _ : ℕ ↦ A m y))
  have hmatch : ∀ p ∈ halfPlaneProd ∩ (univ ×ˢ Iic (0 : ℝ)), ∀ m : ℕ, (m : ℕ∞) ≤ ⊤ →
      ftaylorSeriesWithin ℝ u halfPlaneProd p m =
        ftaylorSeriesWithin ℝ v (univ ×ˢ Iic (0 : ℝ)) p m := by
    rintro ⟨y, t⟩ ⟨⟨-, ht0⟩, ⟨-, ht1⟩⟩ m -; rcases le_antisymm ht1 ht0 with rfl
    have hyS : (y, (0 : ℝ)) ∈ halfPlaneProd := ⟨trivial, le_rfl⟩
    have hdiff_zero : iteratedFDerivWithin ℝ m (u - v) halfPlaneProd (y, 0) = 0 := by
      refine iteratedFDerivWithin_eq_zero_of_iterate_d2Half_zero (hu.sub hv_cd.contDiffOn) ?_ m y
      intro r0 z; have hzS : (z, (0 : ℝ)) ∈ halfPlaneProd := ⟨trivial, le_rfl⟩
      rw [iterate_d2Half_apply_eq_iteratedFDerivWithin (hu.sub hv_cd.contDiffOn) r0 hzS]
      change ((iteratedFDerivWithin ℝ r0 (u - v) halfPlaneProd (z, 0)) fun _ ↦ (0, 1)) = 0
      rw [iteratedFDerivWithin_sub_apply ((hu (z, 0) hzS).of_le (by simp))
          (hv_cd.contDiffWithinAt.of_le (by simp)) uniqueDiffOn_halfPlaneProd hzS, sub_apply,
        ← iterate_d2Half_apply_eq_iteratedFDerivWithin hu r0 hzS,
        ← iterate_d2Half_apply_eq_iteratedFDerivWithin hv_cd.contDiffOn r0 hzS,
        hv_d2 r0 z, sub_self]
    have hsub_m : iteratedFDerivWithin ℝ m (u - v) halfPlaneProd (y, 0) =
        iteratedFDerivWithin ℝ m u halfPlaneProd (y, 0) -
          iteratedFDerivWithin ℝ m v halfPlaneProd (y, 0) :=
      iteratedFDerivWithin_sub_apply ((hu (y, 0) hyS).of_le (by simp))
        (hv_cd.contDiffWithinAt.of_le (by simp)) uniqueDiffOn_halfPlaneProd hyS
    have h1 := sub_eq_zero.mp (hsub_m ▸ hdiff_zero)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_halfPlaneProd
      (hv_cd.contDiffAt.of_le (by simp)) hyS] at h1
    have hv_iic : iteratedFDerivWithin ℝ m v (univ ×ˢ Iic (0 : ℝ)) (y, 0) =
        iteratedFDeriv ℝ m v (y, 0) :=
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ.prod (uniqueDiffOn_Iic 0))
        (hv_cd.contDiffAt.of_le (by simp)) ⟨trivial, le_rfl⟩
    exact h1.trans hv_iic.symm
  classical
  let F_ext : ℝ × ℝ → G := halfPlaneProd.piecewise u v
  have hF_top : ContDiff ℝ (⊤ : ℕ∞) F_ext := HasFTaylorSeriesUpToOn.contDiff_piecewise
    ((hu.of_le (by simp)).ftaylorSeriesWithin uniqueDiffOn_halfPlaneProd)
    ((hv_cd.contDiffOn.of_le (by simp)).ftaylorSeriesWithin
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Iic 0)))
    (isClosed_univ.prod isClosed_Ici) (isClosed_univ.prod isClosed_Iic)
    (by ext ⟨y, t⟩; simpa [halfPlaneProd] using le_total 0 t) hmatch
  exact ⟨F_ext, contDiff_infty.mpr fun n ↦ hF_top.of_le (by simp),
    fun p hp ↦ Set.piecewise_eq_of_mem _ _ _ hp⟩

private def prodSwapEuclideanEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun p := !₂[p.2, p.1], invFun y := (y 1, y 0)
      map_add' _ _ := by ext i; fin_cases i <;> simp
      map_smul' _ _ := by ext i; fin_cases i <;> simp
      left_inv _ := by ext <;> simp, right_inv _ := by ext i; fin_cases i <;> simp }

/-- **Borel smooth half-plane extension**: every compactly supported `C^∞` Banach-space-valued
map `g₀ : EuclideanSpace ℝ (Fin 2) → G` on the closed half-plane `{y | 0 ≤ y 0}` extends to a
globally `C^∞` map `H : EuclideanSpace ℝ (Fin 2) → G` agreeing with `g₀` whenever `0 ≤ y 0`. -/
theorem exists_contDiff_eqOn_euclideanHalfPlane
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {g₀ : EuclideanSpace ℝ (Fin 2) → G}
    (hg₀ : ContDiffOn ℝ ∞ g₀ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0})
    (hc : HasCompactSupport g₀) :
    ∃ H : EuclideanSpace ℝ (Fin 2) → G,
      ContDiff ℝ ∞ H ∧ ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ y 0 → H y = g₀ y := by
  let u : ℝ × ℝ → G := g₀ ∘ prodSwapEuclideanEquiv
  have hu_cd : ContDiffOn ℝ ∞ u halfPlaneProd :=
    hg₀.comp prodSwapEuclideanEquiv.contDiff.contDiffOn fun p hp ↦ by
      simpa [prodSwapEuclideanEquiv] using hp.2
  obtain ⟨F_ext, hF_cd, hF_eq⟩ := exists_contDiff_eqOn_halfPlaneProd hu_cd
    (hc.comp_homeomorph prodSwapEuclideanEquiv.toHomeomorph)
  exact ⟨F_ext ∘ prodSwapEuclideanEquiv.symm, hF_cd.comp prodSwapEuclideanEquiv.symm.contDiff,
    fun y hy0 ↦ by simpa [u] using hF_eq (prodSwapEuclideanEquiv.symm y) ⟨trivial, hy0⟩⟩

end SmoothHalfPlaneExtension

/-! ### 2. Smooth ambient extension from `Metric.closedBall (0 : ℂ) 1` to `ℂ` -/

/-- **Closed-disk smooth extension**: every smooth (`C^∞`) map `f : Metric.closedBall (0 : ℂ) 1 → G`
into a real Banach space `G` extends to a global `C^∞` map `F : ℂ → G` on `ℂ`. -/
theorem exists_contDiff_eqOn_closedBall
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : Metric.closedBall (0 : ℂ) 1 → G}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, G) ∞ f) :
    let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
    ∃ F : ℂ → G, ContDiff ℝ ∞ F ∧ ∀ z : Metric.closedBall (0 : ℂ) 1, F z.val = f z := by
  intro _
  classical
  let g_raw : ℂ → G := fun w ↦ if hw : w ∈ Metric.closedBall (0 : ℂ) 1 then f ⟨w, hw⟩ else 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set S_pos : Set (EuclideanSpace ℝ (Fin 2)) := {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0}
  obtain ⟨G_map, hG_eq, -⟩ := Metric.isClosed_closedBall.exists_contMDiffMap_eqOn
    (I := 𝓘(ℝ, ℂ)) (n := (⊤ : ℕ∞)) (g := g_raw) isOpen_univ
    (subset_univ (Metric.closedBall (0 : ℂ) 1)) fun x hx ↦ by
      let z₀ : Metric.closedBall (0 : ℂ) 1 := ⟨x, hx⟩
      obtain ⟨φ, hφx, hchart⟩ := exists_chartAt_closedBall_eq (n := 2) z₀
      have htarget : (extChartAt (𝓡∂ 2) z₀).target = S_pos := by
        rw [extChartAt, OpenPartialHomeomorph.extend_target, hchart, closedBallChart_target,
          preimage_univ, univ_inter, range_modelWithCornersEuclideanHalfSpace]
      have hf_chart : ContDiffOn ℝ ∞ (fun y ↦ f ((extChartAt (𝓡∂ 2) z₀).symm y)) S_pos :=
        (((contMDiffOn_iff.mp (hf.contMDiffOn (s := univ))).2 z₀ (0 : G)).mono
          fun y hy ↦ ⟨by rwa [htarget], trivial, by simp⟩).congr fun _ _ ↦ rfl
      set V₀ : Set ℂ := {w : ℂ | φ w ≠ -e₀}
      have hV₀_open : IsOpen V₀ := isOpen_ne_fun φ.continuous continuous_const
      let Ψ : ℂ → EuclideanSpace ℝ (Fin 2) :=
        fun w ↦ EuclideanGeometry.inversion (-e₀) √2 (φ w)
      have hΨ_cdAt : ∀ w ∈ V₀, ContDiffAt ℝ ∞ Ψ w := fun w hw ↦
        ((EuclideanGeometry.contDiffAt_inversion (R := √2) hw).of_le le_top).comp w
          φ.contDiff.contDiffAt
      have hΨ_contOn : ContinuousOn Ψ V₀ :=
        fun w hw ↦ (hΨ_cdAt w hw).continuousAt.continuousWithinAt
      let χ : ContDiffBump (Ψ x) := ⟨1, 2, zero_lt_one, one_lt_two⟩
      let g₀ : EuclideanSpace ℝ (Fin 2) → G :=
        fun y ↦ χ y • f ((extChartAt (𝓡∂ 2) z₀).symm y)
      have hg₀_cd : ContDiffOn ℝ ∞ g₀ S_pos := χ.contDiff.contDiffOn.smul hf_chart
      have hg₀_supp : HasCompactSupport g₀ :=
        HasCompactSupport.intro (isCompact_closedBall (Ψ x) 2) fun y hy ↦ by
          have hle : 2 ≤ dist y (Ψ x) := not_lt.mp fun hlt ↦
            hy (Metric.ball_subset_closedBall (Metric.mem_ball.mpr hlt))
          simp [g₀, χ.zero_of_le_dist hle]
      obtain ⟨H, hH_cd, hH_eq⟩ := exists_contDiff_eqOn_euclideanHalfPlane hg₀_cd hg₀_supp
      set V : Set ℂ := V₀ ∩ Ψ ⁻¹' Metric.ball (Ψ x) 1
      have hV_open : IsOpen V := hΨ_contOn.isOpen_inter_preimage hV₀_open Metric.isOpen_ball
      have hxV : x ∈ V := ⟨hφx, Metric.mem_ball_self zero_lt_one⟩
      refine ⟨V, hV_open.mem_nhds hxV, H ∘ Ψ, fun w hw ↦ ?_, fun w ⟨hw_s, hw_V₀, hw_ball⟩ ↦ ?_⟩
      · exact (((hH_cd.contDiffAt.comp w (hΨ_cdAt w hw.1)).of_le
          (by simp)).contMDiffAt).contMDiffWithinAt
      · let zw : Metric.closedBall (0 : ℂ) 1 := ⟨w, hw_s⟩
        have hzw_src : zw ∈ (extChartAt (𝓡∂ 2) z₀).source := by
          rw [extChartAt_source, hchart, closedBallChart_source]; exact hw_V₀
        have hΨw_eq : extChartAt (𝓡∂ 2) z₀ zw = Ψ w := by
          rw [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply, hchart,
            modelWithCornersEuclideanHalfSpace_apply]
          exact closedBallChart_apply_val φ hw_V₀
        have hΨw_pos : 0 ≤ Ψ w 0 := by
          have hmem : extChartAt (𝓡∂ 2) z₀ zw ∈ S_pos := by
            rw [← htarget]; exact (extChartAt (𝓡∂ 2) z₀).map_source hzw_src
          rwa [hΨw_eq] at hmem
        have hsymm : (extChartAt (𝓡∂ 2) z₀).symm (Ψ w) = zw := by
          rw [← hΨw_eq]; exact (extChartAt (𝓡∂ 2) z₀).left_inv hzw_src
        have hχ1 : χ (Ψ w) = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw_ball)
        change H (Ψ w) = g_raw w
        rw [hH_eq (Ψ w) hΨw_pos]
        simp only [g₀, hχ1, one_smul, hsymm, zw, g_raw, hw_s, ↓reduceDIte]
  have hG_top : ContDiff ℝ (⊤ : ℕ∞) G_map := contMDiff_iff_contDiff.mp G_map.contMDiff
  exact ⟨G_map, contDiff_infty.mpr fun n ↦ hG_top.of_le (by simp), fun z ↦ by
    simpa only [g_raw, z.2, ↓reduceDIte] using hG_eq z.2⟩

/-! ### 3. Ambient Riemannian metric extension and conformal open embedding into `ℂ` -/

section ClosedDiskMetricExtension

private theorem contMDiff_totalSpaceMk_subtypeValClosedBallTangentEquiv_symm (u : ℂ) :
    let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
    ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun z : Metric.closedBall (0 : ℂ) 1 ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) z
          ((subtypeValClosedBallTangentEquiv (n := 2) z).symm u)) := by
  intro _ z₀
  let E := EuclideanSpace ℝ (Fin 2)
  set triv := trivializationAt E (TangentSpace (𝓡∂ 2)) z₀
  have hz₀ : z₀ ∈ triv.baseSet := FiberBundle.mem_baseSet_trivializationAt' z₀
  let e_std (j : Fin 2) : E := EuclideanSpace.single j (1 : ℝ)
  let s_loc (j : Fin 2) (z : Metric.closedBall (0 : ℂ) 1) : TangentSpace (𝓡∂ 2) z :=
    triv.symmL ℝ z (e_std j)
  have hs_cd (j : Fin 2) : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun z ↦ TotalSpace.mk' E z (s_loc j z)) z₀ := by
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, (contMDiffAt_const (c := e_std j)).congr_of_eventuallyEq ?_⟩
    filter_upwards [triv.open_baseSet.mem_nhds hz₀] with z hz
    change (triv ⟨z, triv.symmL ℝ z (e_std j)⟩).2 = e_std j
    rw [triv.symmL_apply hz, triv.apply_mk_symm hz]
  have heq_mv (z : Metric.closedBall (0 : ℂ) 1) (v : TangentSpace (𝓡∂ 2) z) :
      subtypeValClosedBallTangentEquiv (n := 2) z v = mvfderiv (𝓡∂ 2) Subtype.val z v := by
    have he := DFunLike.congr_fun
      (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := 2) z) v
    exact he.trans (mvfderiv_apply_eq_mfderiv_apply Subtype.val z v).symm
  let a (j : Fin 2) (z : Metric.closedBall (0 : ℂ) 1) : ℂ :=
    subtypeValClosedBallTangentEquiv (n := 2) z (s_loc j z)
  have ha_cd (j : Fin 2) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (a j) z₀ := by
    have hmv := ((contMDiff_subtypeVal_closedBall (n := 2) (k := ∞)).contMDiff_mvfderiv_apply
      (m := ∞) (by simp)).contMDiffAt.comp z₀ (hs_cd j)
    exact hmv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp only [Function.comp_apply, a, heq_mv])
  have ha_re (j : Fin 2) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun z ↦ (a j z).re) z₀ :=
    Complex.reCLM.contDiff.contDiffAt.comp_contMDiffAt (ha_cd j)
  have ha_im (j : Fin 2) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun z ↦ (a j z).im) z₀ :=
    Complex.imCLM.contDiff.contDiffAt.comp_contMDiffAt (ha_cd j)
  let det_fn (z : Metric.closedBall (0 : ℂ) 1) : ℝ :=
    (a 0 z).re * (a 1 z).im - (a 1 z).re * (a 0 z).im
  have hdet_ne : ∀ z ∈ triv.baseSet, det_fn z ≠ 0 := fun z hz hdet ↦ by
    have hinj : Function.Injective
        (fun y : E ↦ subtypeValClosedBallTangentEquiv (n := 2) z (triv.symmL ℝ z y)) :=
      (subtypeValClosedBallTangentEquiv (n := 2) z).injective.comp
        (Function.LeftInverse.injective (triv.continuousLinearMapAt_symmL hz))
    have ha0_ne : a 0 z ≠ 0 := fun h0 ↦ by
      have he0 : e_std 0 = 0 := hinj (h0.trans (by simp))
      have h10 := congrArg (fun x : E ↦ (x : Fin 2 → ℝ) 0) he0
      simp [e_std] at h10
    set c₀ : ℝ := -((a 1 z).re * (a 0 z).re + (a 1 z).im * (a 0 z).im)
    set c₁ : ℝ := (a 0 z).re ^ 2 + (a 0 z).im ^ 2
    have hc₁_pos : 0 < c₁ := by
      have hsq : 0 < ‖a 0 z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0_ne)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq; dsimp [c₁]; nlinarith
    have hdet' : (a 0 z).re * (a 1 z).im - (a 1 z).re * (a 0 z).im = 0 := hdet
    have hlin : c₀ • a 0 z + c₁ • a 1 z = 0 := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, c₀, c₁]
        linear_combination -(a 0 z).im * hdet'
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im, c₀, c₁]
        linear_combination (a 0 z).re * hdet'
    have hy_zero : c₀ • e_std 0 + c₁ • e_std 1 = 0 :=
      hinj (by simpa only [map_add, map_smul, map_zero, a, s_loc] using hlin)
    have hproj := congrArg (EuclideanSpace.proj 1) hy_zero
    rw [map_add, map_smul, map_smul, map_zero] at hproj
    have hc₁_zero : c₁ = 0 := by simpa [e_std] using hproj
    linarith
  have hdet_cd : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ det_fn z₀ :=
    ((ha_re 0).mul (ha_im 1)).sub ((ha_re 1).mul (ha_im 0))
  let c₀ (z : Metric.closedBall (0 : ℂ) 1) : ℝ :=
    (u.re * (a 1 z).im - u.im * (a 1 z).re) / det_fn z
  let c₁ (z : Metric.closedBall (0 : ℂ) 1) : ℝ :=
    ((a 0 z).re * u.im - (a 0 z).im * u.re) / det_fn z
  have hc₀_cd : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c₀ z₀ :=
    ((contMDiffAt_const.mul (ha_im 1)).sub (contMDiffAt_const.mul (ha_re 1))).div₀ hdet_cd
      (hdet_ne z₀ hz₀)
  have hc₁_cd : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c₁ z₀ :=
    (((ha_re 0).mul contMDiffAt_const).sub ((ha_im 0).mul contMDiffAt_const)).div₀ hdet_cd
      (hdet_ne z₀ hz₀)
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ((hc₀_cd.smul (contMDiffAt_const (c := e_std 0))).add
    (hc₁_cd.smul (contMDiffAt_const (c := e_std 1)))).congr_of_eventuallyEq ?_⟩
  filter_upwards [triv.open_baseSet.mem_nhds hz₀] with z hz
  have hdet_z : det_fn z ≠ 0 := hdet_ne z hz
  have hcramer : c₀ z • a 0 z + c₁ z • a 1 z = u := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
        c₀, c₁] <;>
      (field_simp [hdet_z]; dsimp [det_fn]; ring)
  have hsymm_u : (subtypeValClosedBallTangentEquiv (n := 2) z).symm u =
      triv.symmL ℝ z (c₀ z • e_std 0 + c₁ z • e_std 1) :=
    (subtypeValClosedBallTangentEquiv (n := 2) z).injective (by
      rw [(subtypeValClosedBallTangentEquiv (n := 2) z).apply_symm_apply, map_add, map_smul,
        map_smul, map_add, map_smul, map_smul]; exact hcramer.symm)
  change (triv ⟨z, (subtypeValClosedBallTangentEquiv (n := 2) z).symm u⟩).2 =
    c₀ z • e_std 0 + c₁ z • e_std 1
  rw [hsymm_u, triv.symmL_apply hz, triv.apply_mk_symm hz]

private theorem contMDiff_closedDiskMetric_eval
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡∂ 2) : Metric.closedBall (0 : ℂ) 1 → Type _))
    {s₁ s₂ : Π z : Metric.closedBall (0 : ℂ) 1, TangentSpace (𝓡∂ 2) z}
    (hs₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun z ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) z (s₁ z)))
    (hs₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun z ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) z (s₂ z))) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun z ↦ g.inner z (s₁ z) (s₂ z)) := fun z ↦ by
  let E := EuclideanSpace ℝ (Fin 2)
  have h1 : ContMDiffAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (g.inner y (s₁ y))) z :=
    (g.contMDiff z).clm_bundle_apply (hs₁ z)
  have h2 : ContMDiffAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ y (g.inner y (s₁ y) (s₂ y))) z :=
    h1.clm_bundle_apply (hs₂ z)
  exact (contMDiffAt_totalSpace_iff.mp h2).2

private def planarMetricJCLM (E F G D : ℝ) : ℂ →L[ℝ] ℂ :=
  (-F / D) • Complex.reCLM.smulRight (1 : ℂ) +
    (-G / D) • Complex.imCLM.smulRight (1 : ℂ) +
    (E / D) • Complex.reCLM.smulRight Complex.I +
    (F / D) • Complex.imCLM.smulRight Complex.I

private lemma planarMetricJCLM_re (E F G D : ℝ) (u : ℂ) :
    (planarMetricJCLM E F G D u).re = (-F * u.re - G * u.im) / D := by
  simp only [planarMetricJCLM, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma planarMetricJCLM_im (E F G D : ℝ) (u : ℂ) :
    (planarMetricJCLM E F G D u).im = (E * u.re + F * u.im) / D := by
  simp only [planarMetricJCLM, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma planarMetricJCLM_sq {E F G D : ℝ} (hD : D ≠ 0) (hD_sq : D ^ 2 = E * G - F ^ 2)
    (u : ℂ) : planarMetricJCLM E F G D (planarMetricJCLM E F G D u) = -u := by
  apply Complex.ext
  · rw [planarMetricJCLM_re, planarMetricJCLM_re, planarMetricJCLM_im, Complex.neg_re]
    field_simp [hD]; linear_combination u.re * hD_sq
  · rw [planarMetricJCLM_im, planarMetricJCLM_re, planarMetricJCLM_im, Complex.neg_im]
    field_simp [hD]; linear_combination u.im * hD_sq

private lemma planarMetricJCLM_det_and_inner {E F G D : ℝ} (hE : 0 < E) (hD : 0 < D)
    (hD_sq : D ^ 2 = E * G - F ^ 2) {L : ℂ →L[ℝ] ℂ} (hL_inj : Function.Injective L)
    (hL_J : ∀ u : ℂ, L (planarMetricJCLM E F G D u) = Complex.I * L u) :
    0 < LinearMap.det L.toLinearMap ∧
      ∀ u₁ u₂ : ℂ, inner ℝ (L u₁) (L u₂) =
        (inner ℝ (L 1) (L 1) / E) *
          (E * u₁.re * u₂.re + F * (u₁.re * u₂.im + u₁.im * u₂.re) + G * u₁.im * u₂.im) := by
  have hE0 : E ≠ 0 := hE.ne'
  have hD0 : D ≠ 0 := hD.ne'
  have hform : ∀ u : ℂ, L u =
      ((((u.re + (F / E) * u.im : ℝ) : ℂ) +
        (((D / E) * u.im : ℝ) : ℂ) * Complex.I)) * L 1 := fun u ↦ by
    have hdecomp : u = (u.re + (F / E) * u.im) • (1 : ℂ) +
        ((D / E) * u.im) • planarMetricJCLM E F G D 1 := by
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
          planarMetricJCLM_re, planarMetricJCLM_im] <;>
        (field_simp [hE0, hD0]; ring)
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, hL_J 1, Complex.real_smul, Complex.real_smul]; ring
  refine ⟨?_, fun u₁ u₂ ↦ ?_⟩
  · rw [← LinearMap.det_toMatrix Complex.basisOneI L.toLinearMap, Matrix.det_fin_two]
    have h1_ne : L 1 ≠ 0 := fun h0 ↦ one_ne_zero (α := ℂ) (hL_inj (h0.trans (map_zero _).symm))
    have hζ_pos : 0 < (L 1).re ^ 2 + (L 1).im ^ 2 := by
      have hsq : 0 < ‖L 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1_ne)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq; nlinarith
    have hI_val : L Complex.I = (((F / E : ℝ) : ℂ) + ((D / E : ℝ) : ℂ) * Complex.I) * L 1 := by
      simpa using hform Complex.I
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, Complex.coe_basisOneI,
      Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one, hI_val]
    have hdet_eq : (L 1).re * ((((F / E : ℝ) : ℂ) + ((D / E : ℝ) : ℂ) * Complex.I) * L 1).im -
          ((((F / E : ℝ) : ℂ) + ((D / E : ℝ) : ℂ) * Complex.I) * L 1).re * (L 1).im =
        (D / E) * ((L 1).re ^ 2 + (L 1).im ^ 2) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hdet_eq]; exact mul_pos (div_pos hD hE) hζ_pos
  · rw [hform u₁, hform u₂, Complex.inner, Complex.inner]
    simp only [Complex.mul_conj, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im]
    field_simp [hE0]
    linear_combination ((L 1).re * (L 1).re + (L 1).im * (L 1).im) * u₁.im * u₂.im * hD_sq

/-- **Ambient smooth metric extension and conformal open embedding into `ℂ`**:
for every smooth (`C^∞`) Riemannian metric `g` on `Metric.closedBall (0 : ℂ) 1`, there exist a
smooth open embedding `W : ℂ → ℂ` with strictly positive real Jacobian determinant everywhere and a
smooth strictly positive conformal factor `κ : Metric.closedBall (0 : ℂ) 1 → ℝ` such that the
Euclidean inner product of `fderiv ℝ W z.val` along `subtypeValClosedBallTangentEquiv` equals
`κ z * g.inner z` on every tangent space of `Metric.closedBall (0 : ℂ) 1`. -/
theorem exists_conformal_openEmbedding_of_closedDiskMetric
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡∂ 2) : Metric.closedBall (0 : ℂ) 1 → Type _)) :
    let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
    ∃ (W : ℂ → ℂ) (κ : Metric.closedBall (0 : ℂ) 1 → ℝ),
      ContDiff ℝ ∞ W ∧
      Topology.IsOpenEmbedding W ∧
      (∀ w : ℂ, 0 < LinearMap.det (fderiv ℝ W w).toLinearMap) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ κ ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, 0 < κ z) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (v₁ v₂ : TangentSpace (𝓡∂ 2) z),
        inner ℝ
          (fderiv ℝ W z.val (subtypeValClosedBallTangentEquiv (n := 2) z v₁))
          (fderiv ℝ W z.val (subtypeValClosedBallTangentEquiv (n := 2) z v₂)) =
        κ z * g.inner z v₁ v₂ := by
  intro _
  let e₁ (z : Metric.closedBall (0 : ℂ) 1) : TangentSpace (𝓡∂ 2) z :=
    (subtypeValClosedBallTangentEquiv (n := 2) z).symm (1 : ℂ)
  let e₂ (z : Metric.closedBall (0 : ℂ) 1) : TangentSpace (𝓡∂ 2) z :=
    (subtypeValClosedBallTangentEquiv (n := 2) z).symm Complex.I
  have he₁_sec := contMDiff_totalSpaceMk_subtypeValClosedBallTangentEquiv_symm (1 : ℂ)
  have he₂_sec := contMDiff_totalSpaceMk_subtypeValClosedBallTangentEquiv_symm Complex.I
  let g₁₁ (z : Metric.closedBall (0 : ℂ) 1) : ℝ := g.inner z (e₁ z) (e₁ z)
  let g₁₂ (z : Metric.closedBall (0 : ℂ) 1) : ℝ := g.inner z (e₁ z) (e₂ z)
  let g₂₂ (z : Metric.closedBall (0 : ℂ) 1) : ℝ := g.inner z (e₂ z) (e₂ z)
  have hg₁₁_pos : ∀ z, 0 < g₁₁ z := fun z ↦ g.pos z (e₁ z) fun h0 ↦ one_ne_zero (α := ℂ)
    (by simpa [e₁] using congrArg (subtypeValClosedBallTangentEquiv (n := 2) z) h0)
  have hg₂₂_pos : ∀ z, 0 < g₂₂ z := fun z ↦ g.pos z (e₂ z) fun h0 ↦ Complex.I_ne_zero
    (by simpa [e₂] using congrArg (subtypeValClosedBallTangentEquiv (n := 2) z) h0)
  have hg_det_pos : ∀ z, 0 < g₁₁ z * g₂₂ z - g₁₂ z ^ 2 := fun z ↦ by
    let w_orth := g₂₂ z • e₁ z - g₁₂ z • e₂ z
    have hw_ne : w_orth ≠ 0 := fun h0 ↦ by
      have himg := congrArg (fun v ↦ (subtypeValClosedBallTangentEquiv (n := 2) z v).re) h0
      simp only [w_orth, map_sub, map_smul, e₁, e₂, ContinuousLinearEquiv.apply_symm_apply,
        Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, map_zero, Complex.zero_re] at himg
      linarith [hg₂₂_pos z]
    have hpos := g.pos z w_orth hw_ne
    have h21 : g.inner z (e₂ z) (e₁ z) = g₁₂ z := g.symm z (e₂ z) (e₁ z)
    have hexp : g.inner z w_orth w_orth = g₂₂ z * (g₁₁ z * g₂₂ z - g₁₂ z ^ 2) := by
      simp only [w_orth, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h21, g₁₁, g₁₂, g₂₂]
      ring
    rw [hexp] at hpos; nlinarith [hg₂₂_pos z]
  obtain ⟨g11_ext, hg11_cd, hg11_eq⟩ := exists_contDiff_eqOn_closedBall
    (contMDiff_closedDiskMetric_eval g he₁_sec he₁_sec)
  obtain ⟨g12_ext, hg12_cd, hg12_eq⟩ := exists_contDiff_eqOn_closedBall
    (contMDiff_closedDiskMetric_eval g he₁_sec he₂_sec)
  obtain ⟨g22_ext, hg22_cd, hg22_eq⟩ := exists_contDiff_eqOn_closedBall
    (contMDiff_closedDiskMetric_eval g he₂_sec he₂_sec)
  set Ω_pos : Set ℂ :=
    {w : ℂ | 0 < g11_ext w ∧ 0 < g22_ext w ∧ 0 < g11_ext w * g22_ext w - g12_ext w ^ 2}
  have hΩ_open : IsOpen Ω_pos := (isOpen_lt continuous_const hg11_cd.continuous).inter <|
    (isOpen_lt continuous_const hg22_cd.continuous).inter <| isOpen_lt continuous_const
      ((hg11_cd.continuous.mul hg22_cd.continuous).sub (hg12_cd.continuous.pow 2))
  have hsub_Ω : Metric.closedBall (0 : ℂ) 1 ⊆ Ω_pos := fun w hw ↦ by
    let z : Metric.closedBall (0 : ℂ) 1 := ⟨w, hw⟩
    change 0 < g11_ext z.val ∧ 0 < g22_ext z.val ∧
      0 < g11_ext z.val * g22_ext z.val - g12_ext z.val ^ 2
    rw [hg11_eq z, hg12_eq z, hg22_eq z]; exact ⟨hg₁₁_pos z, hg₂₂_pos z, hg_det_pos z⟩
  obtain ⟨χ, hχ_md, hχ_Icc, hχ_supp, hχ_one⟩ :=
    Metric.isClosed_closedBall.exists_contMDiff_tsupport_subset_eq_one_iff
      (I := 𝓘(ℝ, ℂ)) hΩ_open hsub_Ω
  have hχ_cd : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp hχ_md
  let E_fn (w : ℂ) : ℝ := χ w * g11_ext w + (1 - χ w)
  let F_fn (w : ℂ) : ℝ := χ w * g12_ext w
  let G_fn (w : ℂ) : ℝ := χ w * g22_ext w + (1 - χ w)
  have hE_cd : ContDiff ℝ ∞ E_fn := (hχ_cd.mul hg11_cd).add (contDiff_const.sub hχ_cd)
  have hF_cd : ContDiff ℝ ∞ F_fn := hχ_cd.mul hg12_cd
  have hG_cd : ContDiff ℝ ∞ G_fn := (hχ_cd.mul hg22_cd).add (contDiff_const.sub hχ_cd)
  have hEFG_pos : ∀ w : ℂ, 0 < E_fn w ∧ 0 < E_fn w * G_fn w - F_fn w ^ 2 := fun w ↦ by
    obtain ⟨hχ0, hχ1⟩ := hχ_Icc w
    by_cases h0 : χ w = 0
    · simp [E_fn, F_fn, G_fn, h0]
    · have hχ_pos : 0 < χ w := lt_of_le_of_ne hχ0 (Ne.symm h0)
      obtain ⟨h11, h22, hdet⟩ := hχ_supp (subset_tsupport χ (Function.mem_support.mpr h0))
      refine ⟨by dsimp [E_fn]; nlinarith, ?_⟩
      have hid : E_fn w * G_fn w - F_fn w ^ 2 =
          χ w ^ 2 * (g11_ext w * g22_ext w - g12_ext w ^ 2) +
            χ w * (1 - χ w) * (g11_ext w + g22_ext w) + (1 - χ w) ^ 2 := by
        dsimp [E_fn, F_fn, G_fn]; ring
      rw [hid]
      linarith [mul_pos (sq_pos_of_pos hχ_pos) hdet,
        mul_nonneg (mul_nonneg hχ0 (sub_nonneg.mpr hχ1)) (add_pos h11 h22).le,
        sq_nonneg (1 - χ w)]
  let D_fn (w : ℂ) : ℝ := Real.sqrt (E_fn w * G_fn w - F_fn w ^ 2)
  have hD_pos : ∀ w : ℂ, 0 < D_fn w := fun w ↦ Real.sqrt_pos.mpr (hEFG_pos w).2
  have hD_sq : ∀ w : ℂ, D_fn w ^ 2 = E_fn w * G_fn w - F_fn w ^ 2 :=
    fun w ↦ Real.sq_sqrt (hEFG_pos w).2.le
  have hD_cd : ContDiff ℝ ∞ D_fn := by
    rw [show D_fn = fun w : ℂ ↦ (E_fn w * G_fn w - F_fn w ^ 2) ^ (1 / 2 : ℝ) from
      funext fun _ ↦ Real.sqrt_eq_rpow _]
    exact ((hE_cd.mul hG_cd).sub (hF_cd.pow 2)).rpow_const_of_ne fun w ↦ (hEFG_pos w).2.ne'
  let J_clm (w : ℂ) : ℂ →L[ℝ] ℂ := planarMetricJCLM (E_fn w) (F_fn w) (G_fn w) (D_fn w)
  have hJ_cd : ContDiff ℝ ∞ J_clm :=
    ((((hF_cd.neg.div hD_cd fun w ↦ (hD_pos w).ne').smul contDiff_const).add
      ((hG_cd.neg.div hD_cd fun w ↦ (hD_pos w).ne').smul contDiff_const)).add
      ((hE_cd.div hD_cd fun w ↦ (hD_pos w).ne').smul contDiff_const)).add
      ((hF_cd.div hD_cd fun w ↦ (hD_pos w).ne').smul contDiff_const)
  let J : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) ℂ :=
    { toEndomorphism := ⟨J_clm, fun w₀ ↦ by
        rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
        simpa [inCoordinates_tangent_bundle_core_model_space] using hJ_cd.contDiffAt.contMDiffAt⟩
      square_neg := fun w ↦ by
        ext u; simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, _root_.neg_apply,
          ContinuousLinearMap.coe_id', id_eq]
        exact planarMetricJCLM_sq (hD_pos w).ne' (hD_sq w) u }
  let S := IsothermalRiemannSurface J Complex.finrank_real_complex
  let homeo_S := IsothermalRiemannSurface.toPointHomeomorph J Complex.finrank_real_complex
  have : SecondCountableTopology S := homeo_S.isInducing.secondCountableTopology
  have hnc_S : ¬ CompactSpace S := fun _ ↦ Complex.not_compactSpace_complex homeo_S.compactSpace
  have hsc_S : TopologicalSpace.IsSimplyConnectedSpace S :=
    TopologicalSpace.isSimplyConnectedSpace_of_homeomorph homeo_S.symm
      Complex.isSimplyConnectedSpace_complex
  obtain ⟨G_holo, hG_holo_cd, hG_openEmb, hG_inj⟩ :
      ∃ G_holo : S → ℂ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω G_holo ∧ Topology.IsOpenEmbedding G_holo ∧
        ∀ p : S, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G_holo p) := by
    rcases Complex.poincareKoebe_uniformization_ball S hsc_S with h1 | h2 | h3
    · obtain ⟨e⟩ := h1; exact (hnc_S e.symm.toHomeomorph.compactSpace).elim
    · obtain ⟨e⟩ := h2
      let e_real : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
        { toEquiv := e.toEquiv
          contMDiff_toFun := by simpa using (e.contMDiff_toFun.restrictScalars ℝ).of_le le_top
          contMDiff_invFun := by simpa using (e.contMDiff_invFun.restrictScalars ℝ).of_le le_top }
      exact ⟨e, e.contMDiff, e.toHomeomorph.isOpenEmbedding, injective_mfderiv_diffeomorph e_real⟩
    · obtain ⟨e⟩ := h3
      have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩⟩
      have : IsManifold 𝓘(ℝ, ℂ) ∞ (Metric.ball (0 : ℂ) 1) :=
        IsManifold.restrictScalars_of_ne_zero ∞ (m := ω) (by simp) inferInstance
      let h_emb : Topology.IsOpenEmbedding (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) :=
        Metric.isOpen_ball.isOpenEmbedding_subtypeVal
      have hval_cd : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) :=
        contMDiff_isOpenEmbedding h_emb
      let e_real : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Metric.ball (0 : ℂ) 1 :=
        { toEquiv := e.toEquiv
          contMDiff_toFun := by simpa using (e.contMDiff_toFun.restrictScalars ℝ).of_le le_top
          contMDiff_invFun := by simpa using (e.contMDiff_invFun.restrictScalars ℝ).of_le le_top }
      refine ⟨Subtype.val ∘ e, hval_cd.comp e.contMDiff,
        h_emb.comp e.toHomeomorph.isOpenEmbedding, fun p ↦ ?_⟩
      have hd_e : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p :=
        e_real.contMDiff.mdifferentiable (by simp) p
      have hd_val : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) (e p) :=
        ((contMDiff_isOpenEmbedding (I := 𝓘(ℝ, ℂ)) (n := 1) h_emb).mdifferentiable one_ne_zero)
          (e p)
      have hd_symm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (h_emb.toOpenPartialHomeomorph Subtype.val).symm (e p).val :=
        ((contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, ℂ)) (n := 1) h_emb).contMDiffAt
          (by rw [Subtype.range_coe_subtype]; exact Metric.isOpen_ball.mem_nhds (e p).2)
          ).mdifferentiableAt one_ne_zero
      have hleft_id : (h_emb.toOpenPartialHomeomorph Subtype.val).symm ∘ Subtype.val = id :=
        funext fun _ ↦ h_emb.toOpenPartialHomeomorph_left_inv
      have hval_inj : Function.Injective
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) (e p)) := by
        have hcomp := mfderiv_comp (e p) hd_symm hd_val
        rw [hleft_id, mfderiv_id] at hcomp
        exact Function.LeftInverse.injective fun u ↦ congrArg
          (fun L : TangentSpace 𝓘(ℝ, ℂ) (e p) →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (e p) ↦ L u) hcomp.symm
      rw [mfderiv_comp p hd_val hd_e]
      exact hval_inj.comp (injective_mfderiv_diffeomorph e_real p)
  let Φ_S : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    IsothermalRiemannSurface.toPointDiffeomorph J Complex.finrank_real_complex
  let W : ℂ → ℂ := G_holo ∘ Φ_S.symm
  have hG_real_cd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G_holo := by
    simpa using (hG_holo_cd.restrictScalars ℝ).of_le le_top
  have hW_md : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ W := hG_real_cd.comp Φ_S.symm.contMDiff
  have hW_cd : ContDiff ℝ ∞ W := contMDiff_iff_contDiff.mp hW_md
  have hW_openEmb : Topology.IsOpenEmbedding W :=
    hG_openEmb.comp Φ_S.symm.toHomeomorph.isOpenEmbedding
  have hW_inj : ∀ w : ℂ, Function.Injective (fderiv ℝ W w) := fun w u₁ u₂ hu ↦ by
    let u₁' : TangentSpace 𝓘(ℝ, ℂ) w := u₁
    let u₂' : TangentSpace 𝓘(ℝ, ℂ) w := u₂
    have hmv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) W w u₁' = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) W w u₂' :=
      (NormedSpace.fromTangentSpace (W w)).injective (by
        rw [← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply,
          mvfderiv_eq_fderiv_apply, mvfderiv_eq_fderiv_apply]; exact hu)
    have hd_symm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_S.symm w :=
      Φ_S.symm.contMDiff.mdifferentiable (by simp) w
    have hd_G : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G_holo (Φ_S.symm w) :=
      hG_real_cd.mdifferentiable (by simp) (Φ_S.symm w)
    rw [show W = G_holo ∘ Φ_S.symm from rfl, mfderiv_comp w hd_G hd_symm] at hmv
    exact ((hG_inj (Φ_S.symm w)).comp (injective_mfderiv_diffeomorph Φ_S.symm w)) hmv
  have hW_J : ∀ w u : ℂ, fderiv ℝ W w (J_clm w u) = Complex.I * fderiv ℝ W w u := by
    have hG_ph : IsPseudoholomorphic (riemannSurfaceJ S) (riemannSurfaceJ ℂ) G_holo :=
      isPseudoholomorphic_riemannSurfaceJ_iff.mpr
        ((hG_holo_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero)
    have hΦ_ph : IsPseudoholomorphic (riemannSurfaceJ S) J Φ_S :=
      IsothermalRiemannSurface.isPseudoholomorphic_toPointDiffeomorph J Complex.finrank_real_complex
    have hWF : W ∘ Φ_S = G_holo := funext fun p ↦ by simp [W, Φ_S.symm_apply_apply]
    intro w u
    let p : S := Φ_S.symm w
    have hp : Φ_S p = w := Φ_S.apply_symm_apply w
    have hsurj : Function.Surjective (mvfderiv 𝓘(ℝ, ℂ) Φ_S p) := fun y ↦ by
      have he := Φ_S.mfderivToContinuousLinearEquiv_coe (by simp) (x := p)
      obtain ⟨v, hv⟩ := (Φ_S.mfderivToContinuousLinearEquiv (by simp) p).surjective
        ((NormedSpace.fromTangentSpace (Φ_S p)).symm y)
      refine ⟨v, (mvfderiv_apply_eq_mfderiv_apply Φ_S p v).trans ?_⟩
      exact congrArg (NormedSpace.fromTangentSpace (Φ_S p))
        ((DFunLike.congr_fun he.symm v).trans hv)
    obtain ⟨v, hv⟩ := hsurj u
    have hchain (q : TangentSpace 𝓘(ℝ, ℂ) p) :
        mvfderiv 𝓘(ℝ, ℂ) G_holo p q = fderiv ℝ W (Φ_S p) (mvfderiv 𝓘(ℝ, ℂ) Φ_S p q) := by
      rw [← hWF]
      exact mvfderiv_comp_apply_of_differentiableAt (hW_cd.differentiable (by simp) _)
        (Φ_S.contMDiff.mdifferentiable (by simp) p) q
    have hcomm_G : mvfderiv 𝓘(ℝ, ℂ) G_holo p (riemannSurfaceJ S p v) =
        Complex.I * mvfderiv 𝓘(ℝ, ℂ) G_holo p v := by
      let w_G : ℂ := mvfderiv 𝓘(ℝ, ℂ) G_holo p v
      have h1 : mvfderiv 𝓘(ℝ, ℂ) G_holo p (riemannSurfaceJ S p v) =
          NormedSpace.fromTangentSpace (G_holo p) (riemannSurfaceJ ℂ (G_holo p) w_G) := by
        rw [mvfderiv_apply_eq_mfderiv_apply]
        exact congrArg (NormedSpace.fromTangentSpace (G_holo p))
          ((hG_ph.isPseudoholomorphicAt p).mfderiv_apply_commute v)
      have h2 : NormedSpace.fromTangentSpace (G_holo p) (riemannSurfaceJ ℂ (G_holo p) w_G) =
          Complex.I * w_G := by
        rw [riemannSurfaceJ_apply (G_holo p) w_G]
        exact smul_eq_mul Complex.I w_G
      exact h1.trans h2
    have hcomm_Φ : mvfderiv 𝓘(ℝ, ℂ) Φ_S p (riemannSurfaceJ S p v) =
        J_clm (Φ_S p) (mvfderiv 𝓘(ℝ, ℂ) Φ_S p v) := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      exact (hΦ_ph.isPseudoholomorphicAt p).mfderiv_apply_commute v
    rw [hchain, hchain, hcomm_Φ, hp, hv] at hcomm_G
    exact hcomm_G
  have hW_alg := fun w : ℂ ↦ planarMetricJCLM_det_and_inner (hEFG_pos w).1 (hD_pos w)
    (hD_sq w) (hW_inj w) (hW_J w)
  let lam_amb (w : ℂ) : ℝ := inner ℝ (fderiv ℝ W w 1) (fderiv ℝ W w 1) / E_fn w
  have hW1_cd : ContDiff ℝ ∞ (fun w : ℂ ↦ fderiv ℝ W w 1) :=
    contDiffOn_univ.mp <|
      ((((hW_cd.contDiffOn (s := univ)).fderivWithin uniqueDiffOn_univ
        (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := (1 : ℂ)))).congr fun _ _ ↦ by
          simp [fderivWithin_univ])
  have hlam_cd : ContDiff ℝ ∞ lam_amb :=
    (hW1_cd.inner ℝ hW1_cd).div hE_cd fun w ↦ (hEFG_pos w).1.ne'
  let κ : Metric.closedBall (0 : ℂ) 1 → ℝ := lam_amb ∘ Subtype.val
  have hκ_md : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ κ :=
    hlam_cd.contMDiff.comp (contMDiff_subtypeVal_closedBall (n := 2) (k := ∞))
  have hκ_pos : ∀ z : Metric.closedBall (0 : ℂ) 1, 0 < κ z := fun z ↦ by
    have h1_ne : fderiv ℝ W z.val 1 ≠ 0 := fun h0 ↦
      one_ne_zero (α := ℂ) (hW_inj z.val (h0.trans (map_zero _).symm))
    exact div_pos (real_inner_self_pos.mpr h1_ne) (hEFG_pos z.val).1
  refine ⟨W, κ, hW_cd, hW_openEmb, fun w ↦ (hW_alg w).1, hκ_md, hκ_pos, fun z v₁ v₂ ↦ ?_⟩
  set u₁ : ℂ := subtypeValClosedBallTangentEquiv (n := 2) z v₁
  set u₂ : ℂ := subtypeValClosedBallTangentEquiv (n := 2) z v₂
  have hχz : χ z.val = 1 := (hχ_one z.val).mp z.2
  have hEz : E_fn z.val = g₁₁ z := by simp [E_fn, hχz, hg11_eq z, g₁₁, e₁]
  have hFz : F_fn z.val = g₁₂ z := by simp [F_fn, hχz, hg12_eq z, g₁₂, e₁, e₂]
  have hGz : G_fn z.val = g₂₂ z := by simp [G_fn, hχz, hg22_eq z, g₂₂, e₂]
  have hv_decomp : ∀ v : TangentSpace (𝓡∂ 2) z,
      v = (subtypeValClosedBallTangentEquiv (n := 2) z v).re • e₁ z +
        (subtypeValClosedBallTangentEquiv (n := 2) z v).im • e₂ z := fun v ↦ by
    apply (subtypeValClosedBallTangentEquiv (n := 2) z).injective
    rw [map_add, map_smul, map_smul]; simp only [e₁, e₂, ContinuousLinearEquiv.apply_symm_apply]
    apply Complex.ext <;> simp
  have h21 : g.inner z (e₂ z) (e₁ z) = g₁₂ z := g.symm z (e₂ z) (e₁ z)
  have hg_quad : g.inner z v₁ v₂ =
      g₁₁ z * u₁.re * u₂.re + g₁₂ z * (u₁.re * u₂.im + u₁.im * u₂.re) +
        g₂₂ z * u₁.im * u₂.im := by
    conv_lhs => rw [hv_decomp v₁, hv_decomp v₂]
    simp only [u₁, u₂, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h21, g₁₁, g₁₂, g₂₂]
    ring
  rw [(hW_alg z.val).2 u₁ u₂]; dsimp only [κ, lam_amb, Function.comp_apply]
  rw [hEz, hFz, hGz, hg_quad]

end ClosedDiskMetricExtension

end Manifold
