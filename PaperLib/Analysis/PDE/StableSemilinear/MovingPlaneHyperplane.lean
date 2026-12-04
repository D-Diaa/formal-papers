/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StableSemilinear.MovingPlanes

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Moving-Planes Reflection Symmetry on Bounded Open Convex Domains

This module develops the Berestycki–Nirenberg (1991) moving-planes method on arbitrary bounded
nonempty open convex domains `Ω ⊆ EuclideanSpace ℝ (Fin n)` without any boundary smoothness
assumption, building on the small-measure Aleksandrov–Bakelman–Pucci maximum principle
`TauCeti.PDE.nonneg_of_laplacian_eq_mul_of_measure_lt` and the strong minimum principle
`TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn`.

## Main declarations

* `MovingPlaneSymmetry.lipschitzOn_Icc_of_locallyLipschitz`,
  `MovingPlaneSymmetry.lipschitzOn_Icc_of_contDiff`: ergonomic Lipschitz-on-`[0, M]` adapters
  from `LocallyLipschitz` and `ContDiff ℝ 1`.
* `MovingPlaneSymmetry.reflectPlane_neg`, `MovingPlaneSymmetry.reflectPlane_involutive`,
  `MovingPlaneSymmetry.inner_reflectPlane`, `MovingPlaneSymmetry.isOpen_cap`,
  `MovingPlaneSymmetry.convex_cap`, `MovingPlaneSymmetry.isBounded_cap`,
  `MovingPlaneSymmetry.infInner_lt_inner_of_mem`,
  `MovingPlaneSymmetry.infInner_eq_of_forall_mem_closure`: basic geometry of hyperplane
  reflections, hyperplane caps, and supporting projections.
* `MovingPlaneSymmetry.exists_mem_closure_cap_frontier_reflectPlane_mem`: for any bounded
  nonempty open convex domain `Ω` satisfying reflection inclusion up to `μ₀`, every cap
  `cap Ω e lam` with `infInner Ω e < lam < μ₀` is nonempty, open, bounded, convex, and admits a
  frontier witness `z ∈ closure (cap Ω e lam) ∩ frontier Ω` whose reflection `reflectPlane e lam z`
  lies in `Ω`.
* `MovingPlaneSymmetry.lt_comp_reflectPlane_of_mem_cap`: strict monotonicity across hyperplane
  caps for positive `C²(Ω) ∩ C(closure Ω)` Dirichlet solutions of `Δ u + f(u) = 0`.
* `MovingPlaneSymmetry.comp_reflectPlane_eq_of_symm`,
  `MovingPlaneSymmetry.lt_add_smul_of_reflectPlane_mem`: hyperplane reflection symmetry on
  `closure Ω` and strict directional monotonicity up to the symmetry hyperplane.
-/

public section

noncomputable section

namespace MovingPlaneSymmetry

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian

section LipschitzAdapters

/-- A locally Lipschitz function on `ℝ` is Lipschitz on every compact interval `[0, M]` (`0 ≤ M`).
-/
theorem lipschitzOn_Icc_of_locallyLipschitz {f : ℝ → ℝ} (hf : LocallyLipschitz f) :
    ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t| := by
  intro M _
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc hf.locallyLipschitzOn
  refine ⟨(L : ℝ), NNReal.coe_nonneg L, fun s hs t ht ↦ ?_⟩
  simpa only [Real.dist_eq] using hL.dist_le_mul s hs t ht

/-- A `C¹` function `f : ℝ → ℝ` satisfies the nonnegative-interval local Lipschitz bound. -/
theorem lipschitzOn_Icc_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t| :=
  lipschitzOn_Icc_of_locallyLipschitz hf.locallyLipschitz

end LipschitzAdapters

section HyperplaneGeometry

variable {n : ℕ}

/-- Negating both the normal direction and the level leaves `reflectPlane` unchanged. -/
theorem reflectPlane_neg (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectPlane (-e) (-lam) x = reflectPlane e lam x := by
  simp only [reflectPlane_apply, inner_neg_right, sub_neg_eq_add, smul_neg]
  congr 1
  rw [← neg_smul]
  congr 1
  ring

/-- Inner product of a reflected point with the unit normal. -/
theorem inner_reflectPlane {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪reflectPlane e lam x, e⟫_ℝ = 2 * lam - ⟪x, e⟫_ℝ := by
  rw [reflectPlane_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  ring

/-- Reflection across a hyperplane fixes points on that hyperplane. -/
theorem reflectPlane_eq_self_of_inner_eq (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ⟪x, e⟫_ℝ = lam) :
    reflectPlane e lam x = x := by
  rw [reflectPlane_apply, hx, sub_self, mul_zero, zero_smul, add_zero]

/-- Hyperplane reflection in a unit direction is involutive. -/
theorem reflectPlane_involutive {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (lam : ℝ) :
    Function.Involutive (reflectPlane e lam) := fun x ↦ by
  rw [reflectPlane_apply (x := reflectPlane e lam x), inner_reflectPlane he lam x,
    reflectPlane_apply]
  rw [show 2 * (lam - (2 * lam - ⟪x, e⟫_ℝ)) = -(2 * (lam - ⟪x, e⟫_ℝ)) by ring,
    add_assoc, neg_smul, add_neg_cancel, add_zero]

/-- A hyperplane cap is contained in the ambient set. -/
theorem cap_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {e : EuclideanSpace ℝ (Fin n)} {lam : ℝ} : cap Ω e lam ⊆ Ω :=
  fun _ hx ↦ (mem_cap_iff.mp hx).1

/-- A hyperplane cap of an open set is open. -/
theorem isOpen_cap {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : IsOpen (cap Ω e lam) := by
  rw [cap_def]
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e⟫_ℝ) :=
    Continuous.inner continuous_id continuous_const
  exact hΩ.inter (isOpen_lt hc continuous_const)

/-- A hyperplane cap of a convex set is convex. -/
theorem convex_cap {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω)
    (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Convex ℝ (cap Ω e lam) := by
  rw [cap_def]
  change Convex ℝ (Ω ∩ {x : EuclideanSpace ℝ (Fin n) | ⟪x, e⟫_ℝ < lam})
  refine hΩ.inter fun x hx y hy a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hy
  · have hax : a * ⟪x, e⟫_ℝ < a * lam := mul_lt_mul_of_pos_left hx ha_pos
    have hby : b * ⟪y, e⟫_ℝ ≤ b * lam := mul_le_mul_of_nonneg_left hy.le hb
    have hsum : a * lam + b * lam = lam := by rw [← add_mul, hab, one_mul]
    linarith

/-- A hyperplane cap of a bounded set is bounded. -/
theorem isBounded_cap {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded Ω)
    (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Bornology.IsBounded (cap Ω e lam) :=
  hΩ.subset cap_subset

private lemma reflectLinear_norm_map {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - (2 * ⟪x, e⟫_ℝ) • e‖ = ‖x‖ := by
  have hsq : ‖x - (2 * ⟪x, e⟫_ℝ) • e‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def reflectPlaneAffineIsometry {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (lam : ℝ) : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearEquiv :=
        { toFun := fun x ↦ x - (2 * ⟪x, e⟫_ℝ) • e
          invFun := fun x ↦ x - (2 * ⟪x, e⟫_ℝ) • e
          map_add' := fun x y ↦ by rw [inner_add_left, mul_add, add_smul]; abel
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real, smul_sub, smul_smul]
            congr 2; ring
          left_inv := fun x ↦ by
            dsimp only
            rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
              he, one_pow, mul_one,
              show 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) by ring,
              neg_smul, sub_neg_eq_add, sub_add_cancel]
          right_inv := fun x ↦ by
            dsimp only
            rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
              he, one_pow, mul_one,
              show 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) by ring,
              neg_smul, sub_neg_eq_add, sub_add_cancel] }
      norm_map' := reflectLinear_norm_map he }
  L.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ ((2 * lam) • e))

private lemma reflectPlaneAffineIsometry_coe {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (lam : ℝ) : (reflectPlaneAffineIsometry he lam : _ → _) = reflectPlane e lam := by
  ext1 x
  simp only [reflectPlaneAffineIsometry, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst, LinearIsometryEquiv.coe_toAffineIsometryEquiv, vadd_eq_add,
    reflectPlane_apply]
  change (x - (2 * ⟪x, e⟫_ℝ) • e) + (2 * lam) • e = x + (2 * (lam - ⟪x, e⟫_ℝ)) • e
  rw [mul_sub, sub_smul]
  abel

private lemma contDiff_reflectPlane (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ContDiff ℝ 2 (reflectPlane e lam) := by
  rw [reflectPlane_def]
  have hinner : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e⟫_ℝ) := by
    have hEq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e⟫_ℝ) = ⇑(innerSL ℝ e) := by
      ext x; exact (real_inner_comm x e).symm
    rw [hEq]
    exact (innerSL ℝ e).contDiff.of_le le_top
  exact (contDiff_id.of_le le_top).add
    (((contDiff_const (c := (2 : ℝ))).mul ((contDiff_const (c := lam)).sub hinner)).smul
      contDiff_const)

private lemma continuous_reflectPlane (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Continuous (reflectPlane e lam) :=
  (contDiff_reflectPlane e lam).continuous

/-- Every point of `closure Ω` has inner product with `e` at least `infInner Ω e` when `Ω` is
bounded. -/
theorem infInner_le_inner_of_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded Ω) (e : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    infInner Ω e ≤ ⟪x, e⟫_ℝ := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, e⟫_ℝ :=
    Continuous.inner continuous_id continuous_const
  rw [infInner_def]
  exact csInf_le (hΩb.isCompact_closure.image hc).bddBelow ⟨x, hx, rfl⟩

/-- Characterizing `infInner Ω e` by a uniform lower bound on `closure Ω` attained at a point of
`closure Ω`. -/
theorem infInner_eq_of_forall_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded Ω) {e : EuclideanSpace ℝ (Fin n)} {a : ℝ}
    (hle : ∀ x ∈ closure Ω, a ≤ ⟪x, e⟫_ℝ) (hatt : ∃ p ∈ closure Ω, ⟪p, e⟫_ℝ = a) :
    infInner Ω e = a := by
  obtain ⟨p, hpcl, hpeq⟩ := hatt
  exact le_antisymm (hpeq ▸ infInner_le_inner_of_mem_closure hΩb e hpcl)
    (by
      rw [infInner_def]
      refine le_csInf ⟨⟪p, e⟫_ℝ, p, hpcl, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hle x hx)

/-- Every interior point of a bounded open set `Ω` satisfies the strict inequality
`infInner Ω e < ⟪x, e⟫_ℝ` for any unit direction `e`. -/
theorem infInner_lt_inner_of_mem {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    infInner Ω e < ⟪x, e⟫_ℝ := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩo x hx
  let y : EuclideanSpace ℝ (Fin n) := x - (r / 2) • e
  have hy : y ∈ Ω := hrΩ (by
    rw [Metric.mem_ball, dist_eq_norm, show y - x = -((r / 2) • e) by simp [y],
      norm_neg, norm_smul, Real.norm_of_nonneg (half_pos hr).le, he, mul_one]
    linarith)
  have hy_le : infInner Ω e ≤ ⟪y, e⟫_ℝ :=
    infInner_le_inner_of_mem_closure hΩb e (subset_closure hy)
  rw [show y = x - (r / 2) • e from rfl, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one] at hy_le
  linarith

/-- If `infInner Ω e < lam`, then `cap Ω e lam` is nonempty. -/
theorem nonempty_cap_of_infInner_lt {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩne : Ω.Nonempty) (e : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : infInner Ω e < lam) : (cap Ω e lam).Nonempty := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, e⟫_ℝ :=
    Continuous.inner continuous_id continuous_const
  have him_ne : ((fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, e⟫_ℝ) '' closure Ω).Nonempty :=
    hΩne.closure.image _
  rw [infInner_def] at hlam
  obtain ⟨_, ⟨x₀, hx₀cl, rfl⟩, hx₀lt⟩ := exists_lt_of_csInf_lt him_ne hlam
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | ⟪z, e⟫_ℝ < lam} :=
    isOpen_lt hc continuous_const
  obtain ⟨x, hx_lt, hxΩ⟩ := mem_closure_iff_nhds.mp hx₀cl _ (hopen.mem_nhds hx₀lt)
  exact ⟨x, mem_cap_iff.mpr ⟨hxΩ, hx_lt⟩⟩

private lemma ne_univ_of_isBounded [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded Ω) : Ω ≠ Set.univ := by
  intro h
  obtain ⟨R, hR⟩ := (h ▸ hΩb).subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hv : (max R 0 + 1) • EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hR (Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    PiLp.norm_single, norm_one, mul_one] at hv
  linarith [le_max_left R 0]

end HyperplaneGeometry

section ConvexMovingPlanes

variable {n : ℕ}

/-- **Convex boundary-interior witness lemma.** Let `Ω ⊆ ℝⁿ` be bounded, nonempty, open, and
convex, and assume `reflectPlane e μ` maps `cap Ω e μ` into `Ω` for all `μ ∈ (infInner Ω e, μ₀)`.
Then for every `lam ∈ (infInner Ω e, μ₀)`, `cap Ω e lam` is nonempty, open, bounded, and convex,
and there exists `z ∈ closure (cap Ω e lam) ∩ frontier Ω` such that `reflectPlane e lam z ∈ Ω`. -/
theorem exists_mem_closure_cap_frontier_reflectPlane_mem
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ₀ : ℝ}
    (_hinf : infInner Ω e < μ₀)
    (hrefl : ∀ μ ∈ Set.Ioo (infInner Ω e) μ₀,
      ∀ z ∈ cap Ω e μ, reflectPlane e μ z ∈ Ω)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (infInner Ω e) μ₀) :
    (cap Ω e lam).Nonempty ∧ IsOpen (cap Ω e lam) ∧ Bornology.IsBounded (cap Ω e lam) ∧
      Convex ℝ (cap Ω e lam) ∧
      ∃ z ∈ closure (cap Ω e lam) ∩ frontier Ω, reflectPlane e lam z ∈ Ω := by
  refine ⟨nonempty_cap_of_infInner_lt hΩne e hlam.1, isOpen_cap hΩo e lam,
    isBounded_cap hΩb e lam, convex_cap hΩc e lam, ?_⟩
  let μ' : ℝ := (lam + μ₀) / 2
  have hμ'_mem : μ' ∈ Set.Ioo (infInner Ω e) μ₀ :=
    ⟨by dsimp [μ']; linarith [hlam.1, hlam.2], by dsimp [μ']; linarith [hlam.2]⟩
  have hμ'_gt : lam < μ' := by dsimp [μ']; linarith [hlam.2]
  have hc_gt : infInner Ω e < min lam (infInner Ω e + 2 * (μ' - lam)) :=
    lt_min hlam.1 (by linarith)
  obtain ⟨x, hx_cap⟩ := nonempty_cap_of_infInner_lt hΩne e hc_gt
  rcases mem_cap_iff.mp hx_cap with ⟨hxΩ, hx_lt⟩
  have hx_lt_lam : ⟪x, e⟫_ℝ < lam := hx_lt.trans_le (min_le_left _ _)
  have hx_lt_μ' : ⟪x, e⟫_ℝ < infInner Ω e + 2 * (μ' - lam) :=
    hx_lt.trans_le (min_le_right _ _)
  let y : EuclideanSpace ℝ (Fin n) := reflectPlane e μ' x
  have hyΩ : y ∈ Ω := hrefl μ' hμ'_mem x (mem_cap_iff.mpr ⟨hxΩ, hx_lt_lam.trans hμ'_gt⟩)
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x - t • e ∈ Ω}
  have hS0 : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hxΩ⟩
  have hS_ub : ∀ t ∈ S, t ≤ ⟪x, e⟫_ℝ - infInner Ω e := fun t ht ↦ by
    have hle := infInner_le_inner_of_mem_closure hΩb e (subset_closure ht.2)
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one] at hle
    linarith
  have hS_bdd : BddAbove S := ⟨⟪x, e⟫_ℝ - infInner Ω e, hS_ub⟩
  let tstar : ℝ := sSup S
  have htstar_pos : 0 < tstar := by
    have hcont : Continuous (fun t : ℝ ↦ x - t • e) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp (hΩo.preimage hcont) 0
      (by simpa using hxΩ)
    have hmem : δ / 2 ∈ S := ⟨(half_pos hδ).le, hδ_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      linarith)⟩
    exact (half_pos hδ).trans_le (le_csSup hS_bdd hmem)
  have htstar_le : tstar ≤ ⟪x, e⟫_ℝ - infInner Ω e :=
    csSup_le ⟨0, hS0⟩ hS_ub
  let z : EuclideanSpace ℝ (Fin n) := x - tstar • e
  have hz_cl : z ∈ closure (cap Ω e lam) := by
    obtain ⟨tseq, _, htseq_tend, htseq_mem⟩ := exists_seq_tendsto_sSup ⟨0, hS0⟩ hS_bdd
    have hz_tend : Tendsto (fun k ↦ x - tseq k • e) atTop (𝓝 z) :=
      tendsto_const_nhds.sub (htseq_tend.smul tendsto_const_nhds)
    refine mem_closure_of_tendsto hz_tend (Eventually.of_forall fun k ↦ ?_)
    have htk := htseq_mem k
    refine mem_cap_iff.mpr ⟨htk.2, ?_⟩
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one]
    linarith [htk.1]
  have hz_not : z ∉ Ω := by
    intro hzΩ
    have hcont : Continuous (fun t : ℝ ↦ z - t • e) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp (hΩo.preimage hcont) 0
      (by simpa using hzΩ)
    have hmem : tstar + δ / 2 ∈ S := by
      refine ⟨by linarith, ?_⟩
      have hsub : x - (tstar + δ / 2) • e = z - (δ / 2) • e := by
        dsimp [z]; rw [add_smul]; abel
      rw [hsub]
      exact hδ_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
        linarith)
    linarith [le_csSup hS_bdd hmem]
  have hz_fr : z ∈ frontier Ω := by
    rw [hΩo.frontier_eq]
    exact ⟨closure_mono cap_subset hz_cl, hz_not⟩
  refine ⟨z, ⟨hz_cl, hz_fr⟩, ?_⟩
  let s₁ : ℝ := 2 * (lam - ⟪x, e⟫_ℝ) + tstar
  let s₂ : ℝ := 2 * (μ' - ⟪x, e⟫_ℝ)
  have hs₁_pos : 0 < s₁ := by dsimp [s₁]; linarith
  have hs₁_lt : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
  have hs₂_pos : 0 < s₂ := hs₁_pos.trans hs₁_lt
  let θ : ℝ := s₁ / s₂
  have hθ_pos : 0 < θ := div_pos hs₁_pos hs₂_pos
  have hθ_lt : θ < 1 := (div_lt_one hs₂_pos).mpr hs₁_lt
  have hcomb : reflectPlane e lam z = (1 - θ) • x + θ • y := by
    have hz_eq : reflectPlane e lam z = x + s₁ • e := by
      rw [reflectPlane_apply]
      have hiz : ⟪z, e⟫_ℝ = ⟪x, e⟫_ℝ - tstar := by
        dsimp [z]
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he,
          one_pow, mul_one]
      rw [hiz]
      dsimp [z, s₁]
      rw [show (x - tstar • e) + (2 * (lam - (⟪x, e⟫_ℝ - tstar))) • e =
          x + ((-tstar + 2 * (lam - (⟪x, e⟫_ℝ - tstar))) • e) by
        rw [add_smul, neg_smul, sub_eq_add_neg, add_assoc]]
      congr 2
      ring
    have hrhs : (1 - θ) • x + θ • y = x + s₁ • e := by
      have hy_eq : y = x + s₂ • e := by simp [y, reflectPlane_apply, s₂]
      rw [hy_eq, smul_add, show (1 - θ) • x + (θ • x + θ • (s₂ • e)) =
          ((1 - θ) + θ) • x + (θ * s₂) • e by rw [add_smul, smul_smul]; abel,
        sub_add_cancel, one_smul,
        show θ * s₂ = s₁ by dsimp [θ]; field_simp [hs₂_pos.ne']]
    rw [hz_eq, hrhs]
  rw [hcomb]
  exact hΩc.segment_subset hxΩ hyΩ
    ⟨1 - θ, θ, sub_nonneg.mpr hθ_lt.le, hθ_pos.le, by ring, rfl⟩

/-- **Berestycki–Nirenberg strict cap monotonicity on bounded open convex domains.**
For a positive `C²(Ω) ∩ C(closure Ω)` Dirichlet solution `u` of `Δ u + f(u) = 0` on a bounded
nonempty open convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), with `f` locally Lipschitz on compact nonnegative
intervals, reflection inclusion on `Set.Ioo (infInner Ω e) μ₀` implies
`u x < u (reflectPlane e lam x)` for every `lam ∈ Set.Ioo (infInner Ω e) μ₀` and `x ∈ cap Ω e lam`.
-/
theorem lt_comp_reflectPlane_of_mem_cap [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ₀ : ℝ}
    (hinf : infInner Ω e < μ₀)
    (hrefl : ∀ μ ∈ Set.Ioo (infInner Ω e) μ₀,
      ∀ z ∈ cap Ω e μ, reflectPlane e μ z ∈ Ω)
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_pos : ∀ x ∈ Ω, 0 < u x) (hu_fr : ∀ x ∈ frontier Ω, u x = 0)
    (hu_pde : ∀ x ∈ Ω, Δ u x + f (u x) = 0)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (infInner Ω e) μ₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cap Ω e lam) :
    u x < u (reflectPlane e lam x) := by
  have hu_nonneg : ∀ z ∈ closure Ω, 0 ≤ u z := fun z hz ↦ by
    by_cases hzΩ : z ∈ Ω
    · exact (hu_pos z hzΩ).le
    · rw [hu_fr z (by rw [hΩo.frontier_eq]; exact ⟨hz, hzΩ⟩)]
  obtain ⟨x_max, hx_max_cl, hx_max⟩ := hΩb.isCompact_closure.exists_isMaxOn hΩne.closure hu_cont
  let M_u : ℝ := u x_max
  have hM_u : 0 ≤ M_u := hu_nonneg x_max hx_max_cl
  have hu_mem_Icc : ∀ z ∈ closure Ω, u z ∈ Set.Icc 0 M_u :=
    fun z hz ↦ ⟨hu_nonneg z hz, hx_max hz⟩
  obtain ⟨L, hL_nonneg, hL⟩ := hf M_u hM_u
  let a : ℝ := infInner Ω e
  let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun μ z ↦ u (reflectPlane e μ z) - u z
  have hw_refl_cl : ∀ ⦃μ : ℝ⦄, μ ∈ Set.Ioo a μ₀ →
      ∀ z ∈ closure (cap Ω e μ), reflectPlane e μ z ∈ closure Ω := fun μ hμ z hz ↦
    (image_closure_subset_closure_image (continuous_reflectPlane e μ)).trans
      (closure_mono fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hrefl μ hμ y hy) ⟨z, hz, rfl⟩
  have hw_cont : ∀ ⦃μ : ℝ⦄, μ ∈ Set.Ioo a μ₀ →
      ContinuousOn (w μ) (closure (cap Ω e μ)) := fun μ hμ ↦
    (hu_cont.comp (continuous_reflectPlane e μ).continuousOn (hw_refl_cl hμ)).sub
      (hu_cont.mono (closure_mono cap_subset))
  have hw_cd : ∀ ⦃μ : ℝ⦄, μ ∈ Set.Ioo a μ₀ →
      ContDiffOn ℝ 2 (w μ) (cap Ω e μ) := fun μ hμ ↦
    (hu_cd.comp (contDiff_reflectPlane e μ).contDiffOn fun z hz ↦ hrefl μ hμ z hz).sub
      (hu_cd.mono cap_subset)
  have hw_fr : ∀ ⦃μ : ℝ⦄, μ ∈ Set.Ioo a μ₀ →
      ∀ z ∈ frontier (cap Ω e μ), 0 ≤ w μ z := fun μ hμ z hz ↦ by
    have hzcl : z ∈ closure (cap Ω e μ) := hz.1
    have hznot : z ∉ cap Ω e μ := by
      rw [(isOpen_cap hΩo e μ).frontier_eq] at hz
      exact hz.2
    by_cases hzΩ : z ∈ Ω
    · have hge : μ ≤ ⟪z, e⟫_ℝ := by
        by_contra hlt
        exact hznot (mem_cap_iff.mpr ⟨hzΩ, not_le.mp hlt⟩)
      have hle : ⟪z, e⟫_ℝ ≤ μ := closure_minimal (fun y hy ↦ (mem_cap_iff.mp hy).2.le)
        (isClosed_le (Continuous.inner continuous_id continuous_const) continuous_const) hzcl
      dsimp [w]
      rw [reflectPlane_eq_self_of_inner_eq e μ (le_antisymm hle hge), sub_self]
    · have hzfr : z ∈ frontier Ω := by
        rw [hΩo.frontier_eq]
        exact ⟨closure_mono cap_subset hzcl, hzΩ⟩
      dsimp [w]
      rw [hu_fr z hzfr, sub_zero]
      exact hu_nonneg _ (hw_refl_cl hμ z hzcl)
  have hw_pde : ∀ ⦃μ : ℝ⦄, μ ∈ Set.Ioo a μ₀ →
      ∀ z ∈ cap Ω e μ, |Δ (w μ) z| ≤ L * |w μ z| := fun μ hμ z hz ↦ by
    have h1 : ContDiffAt ℝ 2 (u ∘ reflectPlane e μ) z :=
      (hu_cd.contDiffAt (hΩo.mem_nhds (hrefl μ hμ z hz))).comp z
        (contDiff_reflectPlane e μ).contDiffAt
    have h2 : ContDiffAt ℝ 2 u z := hu_cd.contDiffAt (hΩo.mem_nhds (cap_subset hz))
    have hsub : Δ (w μ) z = Δ (u ∘ reflectPlane e μ) z - Δ u z := h1.laplacian_sub h2
    have hiso : Δ (u ∘ reflectPlane e μ) z = Δ u (reflectPlane e μ z) := by
      rw [← reflectPlaneAffineIsometry_coe he μ]
      exact congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right
        (reflectPlaneAffineIsometry he μ) u) z
    rw [hsub, hiso]
    have hdiff_eq : |Δ u (reflectPlane e μ z) - Δ u z| =
        |f (u (reflectPlane e μ z)) - f (u z)| := by
      rw [← abs_neg, neg_sub]
      congr 1
      have hA := hu_pde _ (hrefl μ hμ z hz)
      have hB := hu_pde z (cap_subset hz)
      linarith
    rw [hdiff_eq]
    simpa only [w] using hL (u (reflectPlane e μ z))
      (hu_mem_Icc _ (subset_closure (hrefl μ hμ z hz)))
      (u z) (hu_mem_Icc _ (subset_closure (cap_subset hz)))
  -- Strong minimum principle on convex `cap Ω e μ` using the boundary-interior witness.
  have hw_strict : ∀ ⦃μ : ℝ⦄, μ ∈ Set.Ioo a μ₀ →
      (∀ z ∈ cap Ω e μ, 0 ≤ w μ z) → ∀ z ∈ cap Ω e μ, 0 < w μ z := by
    intro μ hμ hnonneg z₀ hz₀
    rcases (hnonneg z₀ hz₀).eq_or_lt with hz₀_eq | hz₀_pos
    · exfalso
      obtain ⟨_, _, _, hconv, z_wit, ⟨hz_wit_cl, hz_wit_fr⟩, hrefl_wit⟩ :=
        exists_mem_closure_cap_frontier_reflectPlane_mem hΩo hΩne hΩb hΩc he hinf hrefl hμ
      have hconst := TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
        (u := w μ) (b := 0) (c := fun _ ↦ L) (U := cap Ω e μ) (a := z₀)
        (isOpen_cap hΩo e μ) hz₀ hconv.isPreconnected
        (fun z hz ↦ (hw_cd hμ z hz).contDiffAt ((isOpen_cap hΩo e μ).mem_nhds hz))
        (fun _ _ ↦ hL_nonneg) (fun _ _ ↦ isBoundedUnder_const)
        (fun _ _ ↦ by simpa using isBoundedUnder_const (a := (0 : ℝ)))
        (fun z hz ↦ by
          simp only [Pi.zero_apply, map_zero, add_zero]
          have h1 := (le_abs_self (Δ (w μ) z)).trans (hw_pde hμ z hz)
          rwa [abs_of_nonneg (hnonneg z hz)] at h1)
        hz₀_eq.symm.le (fun z hz ↦ hz₀_eq.symm ▸ hnonneg z hz)
      have hconst_cl : EqOn (w μ) (Function.const _ (w μ z₀)) (closure (cap Ω e μ)) :=
        hconst.of_subset_closure (hw_cont hμ) continuousOn_const subset_closure Subset.rfl
      have hw_wit : w μ z_wit = 0 := by simpa [← hz₀_eq] using hconst_cl hz_wit_cl
      dsimp [w] at hw_wit
      rw [hu_fr z_wit hz_wit_fr, sub_zero] at hw_wit
      exact (hu_pos _ hrefl_wit).ne' hw_wit
    · exact hz₀_pos
  -- Continuity method in `μ ∈ (infInner Ω e, μ₀)`.
  let D_diam : ℝ := Metric.diam Ω + 1
  have hD_pos : 0 < D_diam := by linarith [Metric.diam_nonneg (s := Ω)]
  obtain ⟨δ_meas, hδ_pos, hABP⟩ := nonneg_of_laplacian_eq_mul_of_measure_lt (n := n)
    (L := L) (D_diam := D_diam) hL_nonneg hD_pos
  have hvol_Ω_lt : volume Ω < ⊤ :=
    (measure_mono subset_closure).trans_lt hΩb.isCompact_closure.measure_lt_top
  have hcap_iInter : (⋂ k : ℕ, cap Ω e (a + 1 / ((k : ℝ) + 1))) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Set.mem_iInter] at hy
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt
      (sub_pos.mpr (infInner_lt_inner_of_mem hΩo hΩb he (cap_subset (hy 0))))
    linarith [(mem_cap_iff.mp (hy k)).2]
  have hcap_tend : Tendsto (fun k : ℕ ↦ volume (cap Ω e (a + 1 / ((k : ℝ) + 1))))
      atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (fun k : ℕ ↦ (isOpen_cap hΩo e (a + 1 / ((k : ℝ) + 1))).measurableSet.nullMeasurableSet)
      (fun i j hij y hy ↦ mem_cap_iff.mpr ⟨(mem_cap_iff.mp hy).1, by
        have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
        linarith [(mem_cap_iff.mp hy).2]⟩)
      ⟨0, ((measure_mono cap_subset).trans_lt hvol_Ω_lt).ne⟩
    rwa [hcap_iInter, measure_empty] at ht
  obtain ⟨k₀, hk₀⟩ := (hcap_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))).exists
  let η : ℝ := min (1 / ((k₀ : ℝ) + 1)) ((μ₀ - a) / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (half_pos (sub_pos.mpr hinf))
  have hη_start : ∀ μ ∈ Set.Ioc a (a + η), ∀ y ∈ cap Ω e μ, 0 ≤ w μ y := fun μ hμ y hy ↦ by
    have hη_le1 : η ≤ 1 / ((k₀ : ℝ) + 1) := min_le_left _ _
    have hη_le2 : η ≤ (μ₀ - a) / 2 := min_le_right _ _
    have hμ_mem : μ ∈ Set.Ioo a μ₀ := ⟨hμ.1, by linarith [hμ.2, hinf]⟩
    have hμ_le : μ ≤ a + 1 / ((k₀ : ℝ) + 1) := by linarith [hμ.2]
    have hsub : cap Ω e μ ⊆ cap Ω e (a + 1 / ((k₀ : ℝ) + 1)) :=
      fun z hz ↦ mem_cap_iff.mpr ⟨(mem_cap_iff.mp hz).1, (mem_cap_iff.mp hz).2.trans_le hμ_le⟩
    exact hABP (isOpen_cap hΩo e μ) (isBounded_cap hΩb e μ)
      ((Metric.diam_mono cap_subset hΩb).trans (by linarith))
      ((measure_mono hsub).trans_lt hk₀)
      (hw_cont hμ_mem) (hw_cd hμ_mem) (hw_fr hμ_mem)
      (fun z hz ↦ by linarith [(abs_le.mp (hw_pde hμ_mem z hz)).2])
      y hy
  let Λ : Set ℝ := {μ ∈ Set.Ioo a μ₀ | ∀ ν ∈ Set.Ioc a μ, ∀ y ∈ cap Ω e ν, 0 ≤ w ν y}
  have hΛ_eta : a + η ∈ Λ :=
    ⟨⟨by linarith, by linarith [min_le_right (1 / ((k₀ : ℝ) + 1)) ((μ₀ - a) / 2), hinf]⟩,
      fun ν hν ↦ hη_start ν hν⟩
  have hΛ_ne : Λ.Nonempty := ⟨a + η, hΛ_eta⟩
  have hΛ_bdd : BddAbove Λ := ⟨μ₀, fun _ hμ ↦ hμ.1.2.le⟩
  let lam_bar : ℝ := sSup Λ
  have hlam_bar_gt : a < lam_bar :=
    (by linarith : a < a + η).trans_le (le_csSup hΛ_bdd hΛ_eta)
  have hlam_bar_le : lam_bar ≤ μ₀ := csSup_le hΛ_ne fun _ hμ ↦ hμ.1.2.le
  have hw_lt_nonneg : ∀ ν ∈ Set.Ioo a lam_bar, ∀ y ∈ cap Ω e ν, 0 ≤ w ν y := fun ν hν y hy ↦ by
    obtain ⟨μ, hμΛ, hμ_gt⟩ := exists_lt_of_lt_csSup hΛ_ne hν.2
    exact hμΛ.2 ν ⟨hν.1, hμ_gt.le⟩ y hy
  have hlam_eq : lam_bar = μ₀ := by
    by_contra hne
    have hlam_lt : lam_bar < μ₀ := lt_of_le_of_ne hlam_bar_le hne
    have hlam_mem : lam_bar ∈ Set.Ioo a μ₀ := ⟨hlam_bar_gt, hlam_lt⟩
    have hw_bar_nonneg : ∀ y ∈ cap Ω e lam_bar, 0 ≤ w lam_bar y := fun y hy ↦ by
      let μ_lo : ℝ := max a ⟪y, e⟫_ℝ
      have hμ_lo_lt : μ_lo < lam_bar := max_lt hlam_bar_gt (mem_cap_iff.mp hy).2
      have hseq : ∀ k : ℕ, ∃ ν ∈ Set.Ioo μ_lo lam_bar, lam_bar - 1 / ((k : ℝ) + 1) < ν :=
        fun k ↦ ⟨max (μ_lo + (lam_bar - μ_lo) / 2) (lam_bar - 1 / ((k : ℝ) + 2)),
          ⟨lt_of_lt_of_le (by linarith [hμ_lo_lt]) (le_max_left _ _),
            max_lt (by linarith [hμ_lo_lt])
              (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])⟩,
          lt_of_lt_of_le (by
            have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
              one_div_lt_one_div_of_lt (by positivity) (by linarith)
            linarith) (le_max_right _ _)⟩
      choose ν hν_mem hν_gt using hseq
      have hsub_tend : Tendsto (fun k : ℕ ↦ lam_bar - 1 / ((k : ℝ) + 1)) atTop (𝓝 lam_bar) := by
        simpa using (tendsto_const_nhds (x := lam_bar)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      have hν_tend : Tendsto ν atTop (𝓝 lam_bar) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le hsub_tend tendsto_const_nhds
          (fun k ↦ (hν_gt k).le) (fun k ↦ (hν_mem k).2.le)
      have hrefl_tend : Tendsto (fun k ↦ reflectPlane e (ν k) y) atTop
          (𝓝 (reflectPlane e lam_bar y)) := by
        simp_rw [reflectPlane_apply]
        exact tendsto_const_nhds.add
          ((tendsto_const_nhds.mul (hν_tend.sub tendsto_const_nhds)).smul tendsto_const_nhds)
      have hw_tend : Tendsto (fun k ↦ w (ν k) y) atTop (𝓝 (w lam_bar y)) := by
        have hu_cont_at : ContinuousAt u (reflectPlane e lam_bar y) :=
          hu_cont.continuousAt
            (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩo, hrefl lam_bar hlam_mem y hy⟩)
        exact (hu_cont_at.tendsto.comp hrefl_tend).sub tendsto_const_nhds
      exact ge_of_tendsto hw_tend (Eventually.of_forall fun k ↦
        hw_lt_nonneg (ν k) ⟨(le_max_left a ⟪y, e⟫_ℝ).trans_lt (hν_mem k).1, (hν_mem k).2⟩ y
          (mem_cap_iff.mpr ⟨(mem_cap_iff.mp hy).1,
            (le_max_right a ⟪y, e⟫_ℝ).trans_lt (hν_mem k).1⟩))
    have hw_bar_pos : ∀ y ∈ cap Ω e lam_bar, 0 < w lam_bar y :=
      hw_strict hlam_mem hw_bar_nonneg
    have hcomp_ne : (cap Ω e lam_bar)ᶜ.Nonempty :=
      let ⟨y, hy⟩ := Set.nonempty_compl.mpr (ne_univ_of_isBounded hΩb)
      ⟨y, fun hmem ↦ hy (cap_subset hmem)⟩
    let Km : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
      fun m ↦ {y ∈ closure Ω | 1 / ((m : ℝ) + 1) ≤ Metric.infDist y (cap Ω e lam_bar)ᶜ}
    have hKm_sub : ∀ m, Km m ⊆ cap Ω e lam_bar := fun m y hy ↦ by
      have hpos : 0 < Metric.infDist y (cap Ω e lam_bar)ᶜ := lt_of_lt_of_le (by positivity) hy.2
      by_contra hnot
      linarith [Metric.infDist_zero_of_mem (Set.mem_compl hnot : y ∈ (cap Ω e lam_bar)ᶜ)]
    have hKm_comp : ∀ m, IsCompact (Km m) := fun m ↦
      hΩb.isCompact_closure.of_isClosed_subset
        (isClosed_closure.inter (isClosed_le continuous_const
          (Metric.continuous_infDist_pt (cap Ω e lam_bar)ᶜ))) (fun _ hy ↦ hy.1)
    have hdiff_iInter : (⋂ m : ℕ, (cap Ω e lam_bar \ Km m)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      rw [Set.mem_iInter] at hy
      have hy_cap : y ∈ cap Ω e lam_bar := (hy 0).1
      have hpos : 0 < Metric.infDist y (cap Ω e lam_bar)ᶜ :=
        ((isOpen_cap hΩo e lam_bar).isClosed_compl.notMem_iff_infDist_pos hcomp_ne).mp
          (by simpa using hy_cap)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      exact (hy m).2 ⟨subset_closure (cap_subset hy_cap), hm.le⟩
    have hdiff_tend : Tendsto (fun m : ℕ ↦ volume (cap Ω e lam_bar \ Km m)) atTop (𝓝 0) := by
      have ht := MeasureTheory.tendsto_measure_iInter_atTop
        (fun m : ℕ ↦ ((isOpen_cap hΩo e lam_bar).sdiff
          (hKm_comp m).isClosed).measurableSet.nullMeasurableSet)
        (fun i j hij ↦ Set.sdiff_subset_sdiff_right fun y hy ↦ ⟨hy.1,
          (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hij 1)).trans hy.2⟩)
        ⟨0, ((measure_mono Set.sdiff_subset).trans (measure_mono cap_subset) |>.trans_lt
          hvol_Ω_lt).ne⟩
      rwa [hdiff_iInter, measure_empty] at ht
    obtain ⟨m₀, hm₀⟩ :=
      (hdiff_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ_pos)))).exists
    let K : Set (EuclideanSpace ℝ (Fin n)) := Km m₀
    have hK_sub : K ⊆ cap Ω e lam_bar := hKm_sub m₀
    have hK_comp : IsCompact K := hKm_comp m₀
    let lam_top : ℝ := (lam_bar + μ₀) / 2
    have hlam_top_gt : lam_bar < lam_top := by dsimp [lam_top]; linarith
    have hlam_top_lt : lam_top < μ₀ := by dsimp [lam_top]; linarith
    have hK_pos : ∃ δ₁ > 0, ∀ μ ∈ Set.Icc lam_bar (min lam_top (lam_bar + δ₁)),
        ∀ y ∈ K, 0 < w μ y := by
      by_cases hKne : K.Nonempty
      · obtain ⟨y₀, hy₀K, hy₀min⟩ := hK_comp.exists_isMinOn hKne
          ((hw_cont hlam_mem).mono (hK_sub.trans subset_closure))
        have hm_pos : 0 < w lam_bar y₀ := hw_bar_pos y₀ (hK_sub hy₀K)
        have huc := hΩb.isCompact_closure.uniformContinuousOn_of_continuous hu_cont
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δu, hδu_pos, hδu⟩ := huc (w lam_bar y₀ / 2) (half_pos hm_pos)
        refine ⟨δu / 3, by positivity, fun μ hμ y hy ↦ ?_⟩
        have hμ_full : μ ∈ Set.Ioo a μ₀ :=
          ⟨hlam_bar_gt.trans_le hμ.1, hμ.2.trans_lt ((min_le_left _ _).trans_lt hlam_top_lt)⟩
        have hy_cap : y ∈ cap Ω e μ := mem_cap_iff.mpr
          ⟨(mem_cap_iff.mp (hK_sub hy)).1, (mem_cap_iff.mp (hK_sub hy)).2.trans_le hμ.1⟩
        have hdist : dist (reflectPlane e μ y) (reflectPlane e lam_bar y) < δu := by
          rw [dist_eq_norm, reflectPlane_apply, reflectPlane_apply,
            show (y + (2 * (μ - ⟪y, e⟫_ℝ)) • e) - (y + (2 * (lam_bar - ⟪y, e⟫_ℝ)) • e) =
              (2 * (μ - lam_bar)) • e by module,
            norm_smul, Real.norm_of_nonneg (by linarith [hμ.1]), he, mul_one]
          linarith [hμ.2.trans (min_le_right _ _)]
        have hclose := hδu (reflectPlane e μ y) (subset_closure (hrefl μ hμ_full y hy_cap))
          (reflectPlane e lam_bar y) (subset_closure (hrefl lam_bar hlam_mem y (hK_sub hy))) hdist
        rw [Real.dist_eq, abs_lt] at hclose
        have hy_ge : w lam_bar y₀ ≤ w lam_bar y := hy₀min hy
        dsimp [w] at hy_ge ⊢
        linarith [hclose.1]
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact ⟨1, one_pos, fun _ _ y hy ↦ by simp [hKne] at hy⟩
    obtain ⟨δ₁, hδ₁_pos, hK_pos⟩ := hK_pos
    let H : Set (EuclideanSpace ℝ (Fin n)) := {y | ⟪y, e⟫_ℝ = lam_bar}
    have hH_vol : volume H = 0 := by
      let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
        { carrier := H
          smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
            simp only [H, Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, inner_add_left,
              inner_smul_left, RCLike.conj_to_real, inner_sub_left] at hp₁ hp₂ hp₃ ⊢
            rw [hp₁, hp₂, sub_self, mul_zero, zero_add, hp₃] }
      have hAne : A ≠ ⊤ := fun htop ↦ by
        have hmem : (lam_bar + 1) • e ∈ (A : Set (EuclideanSpace ℝ (Fin n))) :=
          htop ▸ Set.mem_univ _
        change ⟪(lam_bar + 1) • e, e⟫_ℝ = lam_bar at hmem
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he, one_pow,
          mul_one] at hmem
        linarith
      exact MeasureTheory.Measure.addHaar_affineSubspace volume A hAne
    have hstrip_iInter :
        (⋂ k : ℕ, (cap Ω e (lam_bar + 1 / ((k : ℝ) + 1)) \ cap Ω e lam_bar)) ⊆ H := by
      intro y hy
      rw [Set.mem_iInter] at hy
      have hy_ge : lam_bar ≤ ⟪y, e⟫_ℝ := by
        by_contra hlt
        exact (hy 0).2 (mem_cap_iff.mpr ⟨(mem_cap_iff.mp (hy 0).1).1, not_le.mp hlt⟩)
      have hy_le : ⟪y, e⟫_ℝ ≤ lam_bar := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        linarith [(mem_cap_iff.mp (hy k).1).2, hk]
      exact le_antisymm hy_le hy_ge
    have hstrip_tend :
        Tendsto (fun k : ℕ ↦ volume (cap Ω e (lam_bar + 1 / ((k : ℝ) + 1)) \ cap Ω e lam_bar))
          atTop (𝓝 0) := by
      have h0 : volume (⋂ k : ℕ, (cap Ω e (lam_bar + 1 / ((k : ℝ) + 1)) \ cap Ω e lam_bar)) = 0 :=
        measure_mono_null hstrip_iInter hH_vol
      have ht := MeasureTheory.tendsto_measure_iInter_atTop
        (fun k : ℕ ↦ ((isOpen_cap hΩo e (lam_bar + 1 / ((k : ℝ) + 1))).measurableSet.diff
          (isOpen_cap hΩo e lam_bar).measurableSet).nullMeasurableSet)
        (fun i j hij ↦ Set.sdiff_subset_sdiff_left fun y hy ↦ mem_cap_iff.mpr
          ⟨(mem_cap_iff.mp hy).1, (mem_cap_iff.mp hy).2.trans_le (by
            have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hij 1)
            linarith)⟩)
        ⟨0, ((measure_mono Set.sdiff_subset).trans (measure_mono cap_subset) |>.trans_lt
          hvol_Ω_lt).ne⟩
      rwa [h0] at ht
    obtain ⟨k₁, hk₁⟩ :=
      (hstrip_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ_pos)))).exists
    let δ : ℝ := min δ₁ (min (1 / ((k₁ : ℝ) + 1)) (lam_top - lam_bar))
    have hδ_step : 0 < δ := lt_min hδ₁_pos (lt_min (by positivity) (sub_pos.mpr hlam_top_gt))
    have hstep : lam_bar + δ ∈ Λ := by
      have hδ_top : δ ≤ lam_top - lam_bar := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨⟨by linarith [hlam_bar_gt], by linarith⟩, fun ν hν y hy ↦ ?_⟩
      by_cases hν_le : ν ≤ lam_bar
      · by_cases hν_eq : ν = lam_bar
        · exact hν_eq ▸ hw_bar_nonneg y (hν_eq ▸ hy)
        · exact hw_lt_nonneg ν ⟨hν.1, lt_of_le_of_ne hν_le hν_eq⟩ y hy
      · have hν_gt : lam_bar < ν := not_le.mp hν_le
        have hν_full : ν ∈ Set.Ioo a μ₀ := ⟨hν.1, hν.2.trans_lt (by linarith)⟩
        have hν_k₁ : ν ≤ lam_bar + 1 / ((k₁ : ℝ) + 1) := by
          have h1 : δ ≤ 1 / ((k₁ : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
          linarith [hν.2]
        have hν_K : ∀ z ∈ K, 0 < w ν z := hK_pos ν
          ⟨hν_gt.le, le_min (hν.2.trans (by linarith))
            (hν.2.trans (by gcongr; exact min_le_left _ _))⟩
        by_cases hyK : y ∈ K
        · exact (hν_K y hyK).le
        · let U : Set (EuclideanSpace ℝ (Fin n)) := cap Ω e ν \ K
          have hUo : IsOpen U := (isOpen_cap hΩo e ν).sdiff hK_comp.isClosed
          have hUvol : volume U < ENNReal.ofReal δ_meas := by
            have hsub : U ⊆ (cap Ω e lam_bar \ K) ∪
                (cap Ω e (lam_bar + 1 / ((k₁ : ℝ) + 1)) \ cap Ω e lam_bar) := fun z hz ↦ by
              by_cases hzc : z ∈ cap Ω e lam_bar
              · exact Or.inl ⟨hzc, hz.2⟩
              · exact Or.inr ⟨mem_cap_iff.mpr ⟨(mem_cap_iff.mp hz.1).1,
                  (mem_cap_iff.mp hz.1).2.trans_le hν_k₁⟩, hzc⟩
            calc volume U
                ≤ volume (cap Ω e lam_bar \ K) +
                    volume (cap Ω e (lam_bar + 1 / ((k₁ : ℝ) + 1)) \ cap Ω e lam_bar) :=
                  (measure_mono hsub).trans (measure_union_le _ _)
              _ < ENNReal.ofReal (δ_meas / 2) + ENNReal.ofReal (δ_meas / 2) :=
                  ENNReal.add_lt_add hm₀ hk₁
              _ = ENNReal.ofReal δ_meas := by
                  rw [← ENNReal.ofReal_add (half_pos hδ_pos).le (half_pos hδ_pos).le, add_halves]
          have hU_fr : ∀ z ∈ frontier U, 0 ≤ w ν z := fun z hz ↦ by
            have hzcl : z ∈ closure (cap Ω e ν) := closure_mono Set.sdiff_subset hz.1
            have hznot : z ∉ U := by rw [hUo.frontier_eq] at hz; exact hz.2
            by_cases hzcap : z ∈ cap Ω e ν
            · exact (hν_K z (by_contra fun hnot ↦ hznot ⟨hzcap, hnot⟩)).le
            · exact hw_fr hν_full z (by
                rw [(isOpen_cap hΩo e ν).frontier_eq]
                exact ⟨hzcl, hzcap⟩)
          exact hABP hUo (hΩb.subset (Set.sdiff_subset.trans cap_subset))
            ((Metric.diam_mono (Set.sdiff_subset.trans cap_subset) hΩb).trans (by linarith))
            hUvol ((hw_cont hν_full).mono (closure_mono Set.sdiff_subset))
            ((hw_cd hν_full).mono Set.sdiff_subset) hU_fr
            (fun z hz ↦ by linarith [(abs_le.mp (hw_pde hν_full z hz.1)).2])
            y ⟨hy, hyK⟩
    exact absurd (le_csSup hΛ_bdd hstep) (by linarith)
  exact sub_pos.mp (hw_strict hlam (hw_lt_nonneg lam ⟨hlam.1, hlam_eq ▸ hlam.2⟩) x hx)

/-- **Strict directional monotonicity up to the reflection-inclusion threshold.**
If `reflectPlane e μ` maps `cap Ω e μ` into `Ω` for all `μ ∈ Set.Ioo (infInner Ω e) μ₀`, then
for any `x ∈ Ω` and `t > 0` with `⟪x, e⟫_ℝ + t ≤ μ₀`, we have `u x < u (x + t • e)`. -/
theorem lt_add_smul_of_reflectPlane_mem [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ₀ : ℝ}
    (hinf : infInner Ω e < μ₀)
    (hrefl : ∀ μ ∈ Set.Ioo (infInner Ω e) μ₀,
      ∀ z ∈ cap Ω e μ, reflectPlane e μ z ∈ Ω)
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_pos : ∀ x ∈ Ω, 0 < u x) (hu_fr : ∀ x ∈ frontier Ω, u x = 0)
    (hu_pde : ∀ x ∈ Ω, Δ u x + f (u x) = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    {t : ℝ} (ht : 0 < t) (ht_le : ⟪x, e⟫_ℝ + t ≤ μ₀) :
    u x < u (x + t • e) := by
  let lam : ℝ := ⟪x, e⟫_ℝ + t / 2
  have hlam : lam ∈ Set.Ioo (infInner Ω e) μ₀ :=
    ⟨(infInner_lt_inner_of_mem hΩo hΩb he hx).trans (by dsimp [lam]; linarith),
      by dsimp [lam]; linarith⟩
  have hx_cap : x ∈ cap Ω e lam := mem_cap_iff.mpr ⟨hx, by dsimp [lam]; linarith⟩
  have hrefl_eq : reflectPlane e lam x = x + t • e := by
    rw [reflectPlane_apply]
    dsimp [lam]
    rw [show 2 * (⟪x, e⟫_ℝ + t / 2 - ⟪x, e⟫_ℝ) = t by ring]
  exact hrefl_eq ▸ lt_comp_reflectPlane_of_mem_cap hΩo hΩne hΩb hΩc he hinf hrefl hf
    hu_cont hu_cd hu_pos hu_fr hu_pde hlam hx_cap

private lemma infInner_neg_lt_neg {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩb : Bornology.IsBounded Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ₀ : ℝ}
    (hinf : infInner Ω e < μ₀) (hsymm : ∀ x ∈ Ω, reflectPlane e μ₀ x ∈ Ω) :
    infInner Ω (-e) < -μ₀ := by
  obtain ⟨y, hy_cap⟩ := nonempty_cap_of_infInner_lt hΩne e hinf
  rcases mem_cap_iff.mp hy_cap with ⟨hyΩ, hy_lt⟩
  have hxΩ : reflectPlane e μ₀ y ∈ Ω := hsymm y hyΩ
  have he_neg : ‖-e‖ = 1 := by simpa using he
  have hlt := infInner_lt_inner_of_mem hΩo hΩb he_neg hxΩ
  rw [inner_neg_right, inner_reflectPlane he μ₀ y] at hlt
  linarith

private lemma reflectPlane_neg_mem_of_symm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ₀ : ℝ}
    (hrefl : ∀ μ ∈ Set.Ioo (infInner Ω e) μ₀,
      ∀ z ∈ cap Ω e μ, reflectPlane e μ z ∈ Ω)
    (hsymm : ∀ x ∈ Ω, reflectPlane e μ₀ x ∈ Ω)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (infInner Ω (-e)) (-μ₀))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ cap Ω (-e) μ) :
    reflectPlane (-e) μ z ∈ Ω := by
  rcases mem_cap_iff.mp hz with ⟨hzΩ, hz_lt⟩
  rw [inner_neg_right] at hz_lt
  let z' : EuclideanSpace ℝ (Fin n) := reflectPlane e μ₀ z
  have hz'Ω : z' ∈ Ω := hsymm z hzΩ
  let lam : ℝ := 2 * μ₀ + μ
  have hlam : lam ∈ Set.Ioo (infInner Ω e) μ₀ := by
    have h1 : infInner Ω e < ⟪z', e⟫_ℝ := infInner_lt_inner_of_mem hΩo hΩb he hz'Ω
    have h2 : ⟪z', e⟫_ℝ < lam := by
      dsimp [z', lam]
      rw [inner_reflectPlane he μ₀ z]
      linarith
    exact ⟨h1.trans h2, by dsimp [lam]; linarith [hμ.2]⟩
  have hz'_cap : z' ∈ cap Ω e lam := mem_cap_iff.mpr ⟨hz'Ω, by
    dsimp [z', lam]
    rw [inner_reflectPlane he μ₀ z]
    linarith⟩
  have hwΩ : reflectPlane e lam z' ∈ Ω := hrefl lam hlam z' hz'_cap
  have hsymm_w : reflectPlane e μ₀ (reflectPlane e lam z') ∈ Ω := hsymm _ hwΩ
  have heq : reflectPlane e μ₀ (reflectPlane e lam z') = reflectPlane (-e) μ z := by
    have hiz' : ⟪z', e⟫_ℝ = 2 * μ₀ - ⟪z, e⟫_ℝ := inner_reflectPlane he μ₀ z
    have hiw : ⟪reflectPlane e lam z', e⟫_ℝ = 2 * lam - (2 * μ₀ - ⟪z, e⟫_ℝ) := by
      rw [inner_reflectPlane he lam z', hiz']
    rw [reflectPlane_apply (x := reflectPlane e lam z'), hiw, reflectPlane_apply (x := z'),
      hiz', reflectPlane_apply (e := -e), inner_neg_right]
    dsimp [z', lam]
    rw [reflectPlane_apply]
    rw [show z + (2 * (μ₀ - ⟪z, e⟫_ℝ)) • e + (2 * (lam - (2 * μ₀ - ⟪z, e⟫_ℝ))) • e +
        (2 * (μ₀ - (2 * lam - (2 * μ₀ - ⟪z, e⟫_ℝ)))) • e =
        z + ((2 * (μ₀ - ⟪z, e⟫_ℝ) + 2 * (lam - (2 * μ₀ - ⟪z, e⟫_ℝ)) +
          2 * (μ₀ - (2 * lam - (2 * μ₀ - ⟪z, e⟫_ℝ)))) • e) by
      simp only [add_smul, add_assoc]]
    rw [show 2 * (μ₀ - ⟪z, e⟫_ℝ) + 2 * (lam - (2 * μ₀ - ⟪z, e⟫_ℝ)) +
        2 * (μ₀ - (2 * lam - (2 * μ₀ - ⟪z, e⟫_ℝ))) = -(2 * (μ - -⟪z, e⟫_ℝ)) by
      dsimp [lam]; ring, neg_smul, ← smul_neg]
  rwa [heq] at hsymm_w

private lemma le_reflectPlane_of_mem_cap_lt [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ₀ : ℝ}
    (hinf : infInner Ω e < μ₀)
    (hrefl : ∀ μ ∈ Set.Ioo (infInner Ω e) μ₀,
      ∀ z ∈ cap Ω e μ, reflectPlane e μ z ∈ Ω)
    (hsymm : reflectPlane e μ₀ '' Ω ⊆ Ω)
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_pos : ∀ x ∈ Ω, 0 < u x) (hu_fr : ∀ x ∈ frontier Ω, u x = 0)
    (hu_pde : ∀ x ∈ Ω, Δ u x + f (u x) = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hlt : ⟪x, e⟫_ℝ < μ₀) :
    u x ≤ u (reflectPlane e μ₀ x) := by
  let μ_lo : ℝ := max (infInner Ω e) ⟪x, e⟫_ℝ
  have hμ_lo_lt : μ_lo < μ₀ := max_lt hinf hlt
  have hseq : ∀ k : ℕ, ∃ lam ∈ Set.Ioo μ_lo μ₀, μ₀ - 1 / ((k : ℝ) + 1) < lam := fun k ↦
    ⟨max (μ_lo + (μ₀ - μ_lo) / 2) (μ₀ - 1 / ((k : ℝ) + 2)),
      ⟨lt_of_lt_of_le (by linarith [hμ_lo_lt]) (le_max_left _ _),
        max_lt (by linarith [hμ_lo_lt])
          (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])⟩,
      lt_of_lt_of_le (by
        have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith) (le_max_right _ _)⟩
  choose lam hlam_mem hlam_gt using hseq
  have hsub_tend : Tendsto (fun k : ℕ ↦ μ₀ - 1 / ((k : ℝ) + 1)) atTop (𝓝 μ₀) := by
    simpa using (tendsto_const_nhds (x := μ₀)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hlam_tend : Tendsto lam atTop (𝓝 μ₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hsub_tend tendsto_const_nhds
      (fun k ↦ (hlam_gt k).le) (fun k ↦ (hlam_mem k).2.le)
  have hrefl_tend : Tendsto (fun k ↦ reflectPlane e (lam k) x) atTop
      (𝓝 (reflectPlane e μ₀ x)) := by
    simp_rw [reflectPlane_apply]
    exact tendsto_const_nhds.add
      ((tendsto_const_nhds.mul (hlam_tend.sub tendsto_const_nhds)).smul tendsto_const_nhds)
  have hu_cont_at : ContinuousAt u (reflectPlane e μ₀ x) :=
    hu_cont.continuousAt (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩo, hsymm ⟨x, hx, rfl⟩⟩)
  have hu_tend : Tendsto (fun k ↦ u (reflectPlane e (lam k) x)) atTop
      (𝓝 (u (reflectPlane e μ₀ x))) := hu_cont_at.tendsto.comp hrefl_tend
  exact ge_of_tendsto hu_tend (Eventually.of_forall fun k ↦
    (lt_comp_reflectPlane_of_mem_cap hΩo hΩne hΩb hΩc he hinf hrefl hf hu_cont hu_cd hu_pos
      hu_fr hu_pde ⟨(le_max_left (infInner Ω e) ⟪x, e⟫_ℝ).trans_lt (hlam_mem k).1,
        (hlam_mem k).2⟩
      (mem_cap_iff.mpr ⟨hx, (le_max_right (infInner Ω e) ⟪x, e⟫_ℝ).trans_lt (hlam_mem k).1⟩)).le)

/-- **Hyperplane reflection symmetry on bounded open convex domains.**
Under the hypotheses of `lt_comp_reflectPlane_of_mem_cap` together with global reflection
invariance `∀ x ∈ Ω, reflectPlane e μ₀ x ∈ Ω`, the solution is symmetric across the hyperplane
`⟪x, e⟫_ℝ = μ₀` on all of `closure Ω`. -/
theorem comp_reflectPlane_eq_of_symm [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ₀ : ℝ}
    (hinf : infInner Ω e < μ₀)
    (hrefl : ∀ μ ∈ Set.Ioo (infInner Ω e) μ₀,
      ∀ z ∈ cap Ω e μ, reflectPlane e μ z ∈ Ω)
    (hsymm : ∀ x ∈ Ω, reflectPlane e μ₀ x ∈ Ω)
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_pos : ∀ x ∈ Ω, 0 < u x) (hu_fr : ∀ x ∈ frontier Ω, u x = 0)
    (hu_pde : ∀ x ∈ Ω, Δ u x + f (u x) = 0) :
    ∀ x ∈ closure Ω, u (reflectPlane e μ₀ x) = u x := by
  have he_neg : ‖-e‖ = 1 := by simpa using he
  have hinf_neg : infInner Ω (-e) < -μ₀ := infInner_neg_lt_neg hΩo hΩne hΩb he hinf hsymm
  have hrefl_neg : ∀ μ ∈ Set.Ioo (infInner Ω (-e)) (-μ₀),
      ∀ z ∈ cap Ω (-e) μ, reflectPlane (-e) μ z ∈ Ω :=
    fun _ hμ _ hz ↦ reflectPlane_neg_mem_of_symm hΩo hΩb he hrefl hsymm hμ hz
  have hsymm_img : reflectPlane e μ₀ '' Ω ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩; exact hsymm y hy
  have hsymm_neg_img : reflectPlane (-e) (-μ₀) '' Ω ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩; rw [reflectPlane_neg]; exact hsymm y hy
  have hle_pos : ∀ x ∈ Ω, ⟪x, e⟫_ℝ < μ₀ → u x ≤ u (reflectPlane e μ₀ x) := fun x hx hlt ↦
    le_reflectPlane_of_mem_cap_lt hΩo hΩne hΩb hΩc he hinf hrefl hsymm_img hf
      hu_cont hu_cd hu_pos hu_fr hu_pde hx hlt
  have hle_neg : ∀ x ∈ Ω, μ₀ < ⟪x, e⟫_ℝ → u x ≤ u (reflectPlane e μ₀ x) := fun x hx hgt ↦ by
    rw [← reflectPlane_neg e μ₀ x]
    exact le_reflectPlane_of_mem_cap_lt hΩo hΩne hΩb hΩc he_neg hinf_neg hrefl_neg hsymm_neg_img hf
      hu_cont hu_cd hu_pos hu_fr hu_pde hx (by rw [inner_neg_right]; linarith)
  have heq_open : EqOn (u ∘ reflectPlane e μ₀) u Ω := fun x hx ↦ by
    rcases lt_trichotomy ⟪x, e⟫_ℝ μ₀ with hlt | heq | hgt
    · have h1 := hle_pos x hx hlt
      have h2 := hle_neg (reflectPlane e μ₀ x) (hsymm x hx)
        (by rw [inner_reflectPlane he μ₀ x]; linarith)
      rw [reflectPlane_involutive he μ₀ x] at h2
      exact le_antisymm h2 h1
    · dsimp only [Function.comp_apply]
      rw [reflectPlane_eq_self_of_inner_eq e μ₀ heq]
    · have h1 := hle_neg x hx hgt
      have h2 := hle_pos (reflectPlane e μ₀ x) (hsymm x hx)
        (by rw [inner_reflectPlane he μ₀ x]; linarith)
      rw [reflectPlane_involutive he μ₀ x] at h2
      exact le_antisymm h2 h1
  have hcl_map : ∀ x ∈ closure Ω, reflectPlane e μ₀ x ∈ closure Ω := fun x hx ↦
    (image_closure_subset_closure_image (continuous_reflectPlane e μ₀)).trans
      (closure_mono fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hsymm y hy) ⟨x, hx, rfl⟩
  exact heq_open.of_subset_closure
    (hu_cont.comp (continuous_reflectPlane e μ₀).continuousOn hcl_map)
    hu_cont subset_closure Subset.rfl

end ConvexMovingPlanes

end MovingPlaneSymmetry

end
