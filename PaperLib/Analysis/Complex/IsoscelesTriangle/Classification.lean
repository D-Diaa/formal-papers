/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.IsoscelesTriangle.Mapping

import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Isosceles-to-Equilateral Conformal Map and Base Fixed-Point Classification

This module defines the normalized conformal equivalence `Complex.isoscelesToEquilateralMap k`
from the open isosceles triangle `Complex.isoscelesTriangle k` (`1 / 2 < k`) onto the equilateral
triangle `Complex.isoscelesTriangle 1` (fixing `0` and `1` and sending `Complex.isoscelesApex k`
to `Complex.isoscelesApex 1`), proves conformality, boundary homeomorphism, and three-vertex
uniqueness, determines its action along the base `[0, 1]` in regularized incomplete beta
coordinates, and classifies all interior fixed points on `(0, 1)` via Rolle's theorem, with
explicit witnesses at `k = 1`, `k = 2`, and `k = 1 / √2`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Complex.isoscelesToEquilateralMap`: canonical vertex-normalized conformal map `T_k → T_1`
  defined via `Complex.isoscelesDiscMap 1 ∘ Function.invFunOn (Complex.isoscelesDiscMap k)
  (Metric.closedBall 0 1)`.

## Main results

* `Complex.isoscelesToEquilateralMap_def`: definitional formula for `isoscelesToEquilateralMap`.
* `Complex.isoscelesToEquilateralMap_conformal`, `Complex.isoscelesToEquilateralMap_unique`,
  `Complex.isoscelesToEquilateralMap_one`: conformality on `T_k`, continuous bijection onto
  `closure (T_1)`, three-vertex uniqueness, and identity property at `k = 1`.
* `Complex.isoscelesToEquilateralMap_apply_incompleteBeta`: action along the base `[0, 1]` sending
  `I_s(α(k), α(k)) ↦ I_s(1 / 3, 1 / 3)`.
* `Complex.isoscelesToEquilateralMap_eq_self_iff`: for `1 / 2 < k` with `k ≠ 1` and
  `x ∈ (0, 1)`, `isoscelesToEquilateralMap k x = x ↔ x = 1 / 2`.
* `Complex.isoscelesTriangle_one_witness`, `Complex.isoscelesApex_two`,
  `Complex.dist_isoscelesApex_two_zero`, `Complex.isoscelesToEquilateralMap_two_eq_self_iff`,
  `Complex.isoscelesApex_inv_sqrt_two`, `Complex.isoscelesExponent_inv_sqrt_two`,
  `Complex.isoscelesToEquilateralMap_inv_sqrt_two_eq_self_iff`: concrete triangle witnesses for
  `k = 1`, `k = 2`, and `k = 1 / √2`.

## References

* L. V. Ahlfors, *Conformal Invariants: Topics in Geometric Function Theory*, AMS Chelsea
  Publishing, American Mathematical Society, Providence, RI, 2010, `doi:10.1090/chel/371`.
* J. W. Alexander, *Functions which map the interior of the unit circle upon simple regions*,
  Ann. of Math. **17** (1915), 12–22, `doi:10.2307/2007212`.
* J. B. Conway, *Functions of One Complex Variable*, Graduate Texts in Mathematics **11**,
  Springer, New York, 1973, `doi:10.1007/978-1-4615-9972-2`.
* T. A. Driscoll and L. N. Trefethen, *Schwarz-Christoffel Mapping*, Cambridge Monographs on
  Applied and Computational Mathematics **8**, Cambridge University Press, 2002,
  `doi:10.1017/cbo9780511546808`.
* C. J. Earle and R. S. Hamilton, *A fixed point theorem for holomorphic mappings*, Proc. Sympos.
  Pure Math. **16** (1970), 61–65, `doi:10.1090/pspum/016/0266009`.
* L. N. Trefethen, *Numerical computation of the Schwarz-Christoffel transformation*, SIAM J. Sci.
  Stat. Comput. **1** (1980), 82–102, `doi:10.1137/0901004`.

## Tags

conformal mapping, Schwarz-Christoffel transformation, isosceles triangle, equilateral triangle,
incomplete beta function, fixed point, Rolle's theorem
-/

public section

namespace Complex

open Filter Metric ProbabilityTheory Set TauCeti Topology

section Classification

/-- The canonical normalized conformal map from `T_k` onto `T_1`, fixing `0` and `1` and sending
`isoscelesApex k` to `isoscelesApex 1`. -/
@[expose]
noncomputable def isoscelesToEquilateralMap (k : ℝ) (z : ℂ) : ℂ :=
  isoscelesDiscMap 1 (Function.invFunOn (isoscelesDiscMap k) (closedBall 0 1) z)

/-- Definitional formula for `Complex.isoscelesToEquilateralMap`. -/
theorem isoscelesToEquilateralMap_def (k : ℝ) (z : ℂ) :
    isoscelesToEquilateralMap k z =
      isoscelesDiscMap 1 (Function.invFunOn (isoscelesDiscMap k) (closedBall 0 1) z) := rfl

private lemma invFunOn_isoscelesDiscMap_eqOn_ball {k : ℝ} (hk : 1 / 2 < k) :
    EqOn (Function.invFunOn (isoscelesDiscMap k) (closedBall 0 1))
      (Function.invFunOn (isoscelesDiscMap k) (ball 0 1)) (isoscelesTriangle k) := fun _ hz ↦
  injOn_isoscelesDiscMap_closedBall hk
    (Function.invFunOn_mem ((bijOn_isoscelesDiscMap_closedBall hk).surjOn (subset_closure hz)))
    (ball_subset_closedBall (Function.invFunOn_mem ((bijOn_isoscelesDiscMap_ball hk).surjOn hz)))
    ((Function.invFunOn_eq ((bijOn_isoscelesDiscMap_closedBall hk).surjOn
      (subset_closure hz))).trans
      (Function.invFunOn_eq ((bijOn_isoscelesDiscMap_ball hk).surjOn hz)).symm)

private lemma bijOn_invFunOn_isoscelesDiscMap_ball {k : ℝ} (hk : 1 / 2 < k) :
    BijOn (Function.invFunOn (isoscelesDiscMap k) (ball 0 1)) (isoscelesTriangle k) (ball 0 1) :=
  (bijOn_isoscelesDiscMap_ball hk).symm
    ⟨fun _ hz ↦ Function.invFunOn_eq ((bijOn_isoscelesDiscMap_ball hk).surjOn hz),
      fun _ hζ ↦ (bijOn_isoscelesDiscMap_ball hk).injOn.leftInvOn_invFunOn hζ⟩

private lemma isoscelesToEquilateralMap_isoscelesDiscMap {k : ℝ} (hk : 1 / 2 < k) {ζ : ℂ}
    (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    isoscelesToEquilateralMap k (isoscelesDiscMap k ζ) = isoscelesDiscMap 1 ζ := by
  rw [isoscelesToEquilateralMap_def,
    (injOn_isoscelesDiscMap_closedBall hk).leftInvOn_invFunOn hζ]

/-- For `1 / 2 < k`, `Complex.isoscelesToEquilateralMap k` is conformal from `isoscelesTriangle k`
onto `isoscelesTriangle 1`, extends continuously and bijectively to the closures, and maps
`(0, 1, isoscelesApex k) ↦ (0, 1, isoscelesApex 1)`. -/
theorem isoscelesToEquilateralMap_conformal {k : ℝ} (hk : 1 / 2 < k) :
    DifferentiableOn ℂ (isoscelesToEquilateralMap k) (isoscelesTriangle k) ∧
      ContinuousOn (isoscelesToEquilateralMap k) (closure (isoscelesTriangle k)) ∧
      BijOn (isoscelesToEquilateralMap k) (isoscelesTriangle k) (isoscelesTriangle 1) ∧
      BijOn (isoscelesToEquilateralMap k) (closure (isoscelesTriangle k))
        (closure (isoscelesTriangle 1)) ∧
      isoscelesToEquilateralMap k 0 = 0 ∧
      isoscelesToEquilateralMap k 1 = 1 ∧
      isoscelesToEquilateralMap k (isoscelesApex k) = isoscelesApex 1 := by
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hinv_diff : DifferentiableOn ℂ
      (Function.invFunOn (isoscelesDiscMap k) (closedBall 0 1)) (isoscelesTriangle k) :=
    ((DifferentiableOn.invFunOn (differentiableOn_isoscelesDiscMap k) isOpen_ball
      (bijOn_isoscelesDiscMap_ball hk).injOn).mono
      (bijOn_isoscelesDiscMap_ball hk).image_eq.symm.subset).congr
      (fun z hz ↦ invFunOn_isoscelesDiscMap_eqOn_ball hk hz)
  have hinv_bij_open : BijOn (Function.invFunOn (isoscelesDiscMap k) (closedBall 0 1))
      (isoscelesTriangle k) (ball 0 1) :=
    (bijOn_invFunOn_isoscelesDiscMap_ball hk).congr
      fun z hz ↦ (invFunOn_isoscelesDiscMap_eqOn_ball hk hz).symm
  have hinv_cont : ContinuousOn (Function.invFunOn (isoscelesDiscMap k) (closedBall 0 1))
      (closure (isoscelesTriangle k)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (isoscelesDiscHomeomorph hk).symm.continuous).congr
      fun z ↦ isoscelesDiscHomeomorph_symm_apply hk z
  have hinv_bij_cl : BijOn (Function.invFunOn (isoscelesDiscMap k) (closedBall 0 1))
      (closure (isoscelesTriangle k)) (closedBall 0 1) :=
    (bijOn_isoscelesDiscMap_closedBall hk).symm
      ⟨fun _ hz ↦ Function.invFunOn_eq ((bijOn_isoscelesDiscMap_closedBall hk).surjOn hz),
        fun _ hζ ↦ (injOn_isoscelesDiscMap_closedBall hk).leftInvOn_invFunOn hζ⟩
  refine ⟨(differentiableOn_isoscelesDiscMap 1).comp hinv_diff hinv_bij_open.mapsTo,
    (continuousOn_isoscelesDiscMap h1).comp hinv_cont hinv_bij_cl.mapsTo,
    (bijOn_isoscelesDiscMap_ball h1).comp hinv_bij_open,
    (bijOn_isoscelesDiscMap_closedBall h1).comp hinv_bij_cl, ?_, ?_, ?_⟩
  · calc isoscelesToEquilateralMap k 0
        = isoscelesToEquilateralMap k (isoscelesDiscMap k (-1)) := by
            rw [isoscelesDiscMap_neg_one hk]
      _ = 0 := by rw [isoscelesToEquilateralMap_isoscelesDiscMap hk (by simp),
            isoscelesDiscMap_neg_one h1]
  · calc isoscelesToEquilateralMap k 1
        = isoscelesToEquilateralMap k (isoscelesDiscMap k (-Complex.I)) := by
            rw [isoscelesDiscMap_neg_I hk]
      _ = 1 := by rw [isoscelesToEquilateralMap_isoscelesDiscMap hk (by simp),
            isoscelesDiscMap_neg_I h1]
  · rw [← isoscelesDiscMap_one hk, isoscelesToEquilateralMap_isoscelesDiscMap hk (by simp),
      isoscelesDiscMap_one h1]

/-- **Three-vertex uniqueness of the isosceles-to-equilateral conformal map.** -/
theorem isoscelesToEquilateralMap_unique {k : ℝ} (hk : 1 / 2 < k) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (isoscelesTriangle k))
    (hc : ContinuousOn h (closure (isoscelesTriangle k)))
    (hb : BijOn h (isoscelesTriangle k) (isoscelesTriangle 1))
    (h0 : h 0 = 0) (h1 : h 1 = 1) (ha : h (isoscelesApex k) = isoscelesApex 1) :
    EqOn h (isoscelesToEquilateralMap k) (closure (isoscelesTriangle k)) := by
  have h1_lt : (1 / 2 : ℝ) < 1 := by norm_num
  -- Step 1: Conjugate `h` by `isoscelesDiscMap` to obtain a unit-disc automorphism `M`.
  let f := Function.invFunOn (isoscelesDiscMap k) (ball 0 1)
  let φinv := Function.invFunOn (isoscelesDiscMap 1) (ball 0 1)
  have hf_diff : DifferentiableOn ℂ f (isoscelesTriangle k) :=
    (DifferentiableOn.invFunOn (differentiableOn_isoscelesDiscMap k) isOpen_ball
      (bijOn_isoscelesDiscMap_ball hk).injOn).mono
      (bijOn_isoscelesDiscMap_ball hk).image_eq.symm.subset
  have hφinv_diff : DifferentiableOn ℂ φinv (isoscelesTriangle 1) :=
    (DifferentiableOn.invFunOn (differentiableOn_isoscelesDiscMap 1) isOpen_ball
      (bijOn_isoscelesDiscMap_ball h1_lt).injOn).mono
      (bijOn_isoscelesDiscMap_ball h1_lt).image_eq.symm.subset
  have hf_bij := bijOn_invFunOn_isoscelesDiscMap_ball hk
  have hg_bij := (bijOn_invFunOn_isoscelesDiscMap_ball h1_lt).comp hb
  obtain ⟨u, c, hM⟩ := exists_eqOn_unitDiscStandardAutomorphismFormula_comp
    (isOpen_isoscelesTriangle k) hf_diff (hφinv_diff.comp hd hb.mapsTo) hf_bij.injOn
    hg_bij.injOn hf_bij.image_eq hg_bij.image_eq
  let M : ℂ → ℂ := fun ζ ↦ (u : ℂ) * ((ζ - (c : ℂ)) / (1 - (starRingEnd ℂ) (c : ℂ) * ζ))
  have hM_ball : EqOn (h ∘ isoscelesDiscMap k) (isoscelesDiscMap 1 ∘ M) (ball 0 1) := by
    intro ζ hζ; have hz := (bijOn_isoscelesDiscMap_ball hk).mapsTo hζ; have hMz := hM hz
    simp only [f, Function.comp_apply,
      (bijOn_isoscelesDiscMap_ball hk).injOn.leftInvOn_invFunOn hζ] at hMz
    have hright : isoscelesDiscMap 1 (φinv (h (isoscelesDiscMap k ζ))) =
        h (isoscelesDiscMap k ζ) :=
      Function.invFunOn_eq ((bijOn_isoscelesDiscMap_ball h1_lt).surjOn (hb.mapsTo hz))
    change h (isoscelesDiscMap k ζ) = isoscelesDiscMap 1 (M ζ); rw [← hright, hMz]
  -- Step 2: Extend `h ∘ Φ_k = Φ_1 ∘ M` by continuity to the closed unit disc.
  have hM_den : ∀ ζ ∈ closedBall (0 : ℂ) 1, 1 - (starRingEnd ℂ) (c : ℂ) * ζ ≠ 0 := by
    intro ζ hζ hzero
    have hnorm : ‖(c : ℂ)‖ * ‖ζ‖ = 1 := by
      have h0' := congrArg norm (sub_eq_zero.mp hzero)
      rw [norm_mul, norm_conj, norm_one] at h0'
      exact h0'.symm
    have hc1 := c.norm_lt_one; have hζ1 := mem_closedBall_zero_iff.mp hζ
    nlinarith [norm_nonneg (c : ℂ), norm_nonneg ζ]
  have hM_cont : ContinuousOn M (closedBall 0 1) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) hM_den)
  have hM_maps : MapsTo M (closedBall 0 1) (closedBall 0 1) := by
    have hcl := closure_ball (0 : ℂ) one_ne_zero
    have hbm : MapsTo M (ball 0 1) (ball 0 1) := fun η hη ↦ by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_ball_zero_iff.mp
        (mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one c.norm_lt_one hη)
    intro ζ hζ; rw [← hcl] at hζ
    have hmem := hbm.closure_of_continuousOn (hcl ▸ hM_cont) hζ; rwa [hcl] at hmem
  have hM_closed : EqOn (h ∘ isoscelesDiscMap k) (isoscelesDiscMap 1 ∘ M) (closedBall 0 1) := by
    have hc1 := hc.comp (continuousOn_isoscelesDiscMap hk)
      (bijOn_isoscelesDiscMap_closedBall hk).mapsTo
    have hc2 := (continuousOn_isoscelesDiscMap h1_lt).comp hM_cont hM_maps
    intro ζ hζ
    have hcl : ζ ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball (0 : ℂ) one_ne_zero]
    have : (𝓝[ball (0 : ℂ) 1] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact tendsto_nhds_unique ((hc1 ζ hζ).mono ball_subset_closedBall)
      (((hc2 ζ hζ).mono ball_subset_closedBall).congr'
        (eventually_nhdsWithin_of_forall fun η hη ↦ (hM_ball hη).symm))
  -- Step 3: Three fixed boundary points `-1`, `-I`, `1` force `M = id`, hence `h = F_k`.
  have hfix : ∀ w ∈ closedBall (0 : ℂ) 1,
      h (isoscelesDiscMap k w) = isoscelesDiscMap 1 w → M w = w := fun w hw heq ↦
    injOn_isoscelesDiscMap_closedBall h1_lt (hM_maps hw) hw
      ((hM_closed hw).symm.trans heq)
  obtain ⟨hc0, hu1⟩ := eq_zero_and_eq_one_of_unitDiscStandardAutomorphismFormula_eq_self
    (by intro e; have := congrArg Complex.re e; norm_num at this) (by norm_num)
    (by intro e; have := congrArg Complex.re e; norm_num at this)
    (hfix (-1) (by simp)
      (by simp [isoscelesDiscMap_neg_one hk, isoscelesDiscMap_neg_one h1_lt, h0]))
    (hfix (-Complex.I) (by simp)
      (by simp [isoscelesDiscMap_neg_I hk, isoscelesDiscMap_neg_I h1_lt, h1]))
    (hfix 1 (by simp)
      (by simp [isoscelesDiscMap_one hk, isoscelesDiscMap_one h1_lt, ha]))
  intro z hz; obtain ⟨ζ, hζ, rfl⟩ := (bijOn_isoscelesDiscMap_closedBall hk).surjOn hz
  have hMz := hM_closed hζ
  simp only [Function.comp_apply, M, hc0, hu1, map_zero, zero_mul, sub_zero, div_one,
    one_mul] at hMz
  rw [hMz, isoscelesToEquilateralMap_isoscelesDiscMap hk hζ]

/-- At `k = 1`, `Complex.isoscelesToEquilateralMap 1` fixes `closure (isoscelesTriangle 1)`. -/
theorem isoscelesToEquilateralMap_one :
    EqOn (isoscelesToEquilateralMap 1) id (closure (isoscelesTriangle 1)) := fun _ hz ↦
  Function.invFunOn_eq ((bijOn_isoscelesDiscMap_closedBall (by norm_num)).surjOn hz)

/-- **Action on the base in incomplete beta coordinates.** For `1 / 2 < k` and `s ∈ [0, 1]`,
`Complex.isoscelesToEquilateralMap k` sends `I_s(α(k), α(k))` to `I_s(1 / 3, 1 / 3)`. -/
theorem isoscelesToEquilateralMap_apply_incompleteBeta {k s : ℝ} (hk : 1 / 2 < k)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    isoscelesToEquilateralMap k
        (regularizedIncompleteBeta (isoscelesExponent k) (isoscelesExponent k) s : ℂ) =
      (regularizedIncompleteBeta (1 / 3) (1 / 3) s : ℂ) := by
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hmem : ((s : ℂ) - Complex.I) / ((s : ℂ) + Complex.I) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_div, norm_sub_I_div_norm_add_I_ofReal s]
  rw [← isoscelesDiscMap_boundaryCayley_eq_regularizedIncompleteBeta hk hs,
    isoscelesToEquilateralMap_isoscelesDiscMap hk hmem,
    isoscelesDiscMap_boundaryCayley_eq_regularizedIncompleteBeta h1 hs, isoscelesExponent_one]

private lemma strictMonoOn_mul_one_sub :
    StrictMonoOn (fun s : ℝ ↦ s * (1 - s)) (Icc 0 (1 / 2)) := fun x hx y hy hxy ↦ by
  have hpos := mul_pos (sub_pos.mpr hxy) (by linarith [hx.2, hy.2, hxy] : 0 < 1 - x - y)
  linarith [show y * (1 - y) - x * (1 - x) = (y - x) * (1 - x - y) by ring]

private lemma regularizedIncompleteBeta_symm_half {a : ℝ} (ha : 0 < a) :
    regularizedIncompleteBeta a a (1 / 2) = 1 / 2 := by
  have h := regularizedIncompleteBeta_symm ha ha (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h; linarith

/-- **Fixed-point classification along the open base.** For `1 / 2 < k` with `k ≠ 1` and
`x ∈ (0, 1)`, `Complex.isoscelesToEquilateralMap k (x : ℂ) = (x : ℂ)` iff `x = 1 / 2`. -/
theorem isoscelesToEquilateralMap_eq_self_iff {k x : ℝ} (hk : 1 / 2 < k) (hk1 : k ≠ 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    isoscelesToEquilateralMap k (x : ℂ) = (x : ℂ) ↔ x = 1 / 2 := by
  -- Step 1: Invert `x = I_s(α, α)` for `s ∈ (0, 1)` and reduce to zeros of the difference `g(s)`.
  set α := isoscelesExponent k
  have hα := (isoscelesExponent_mem_Ioo hk).1
  have h13 : (0 : ℝ) < 1 / 3 := by norm_num
  have hα_ne : α ≠ 1 / 3 := fun h ↦ hk1 ((isoscelesExponent_eq_one_third_iff hk).mp h)
  set s := inverseRegularizedIncompleteBeta α α x
  have hs_Ioo := inverseRegularizedIncompleteBeta_mem_Ioo hα hα hx.1 hx.2
  have hs_Icc := Ioo_subset_Icc_self hs_Ioo
  have hxs := regularizedIncompleteBeta_inverse hα hα hx.1 hx.2
  have hmap : isoscelesToEquilateralMap k (x : ℂ) =
      (regularizedIncompleteBeta (1 / 3) (1 / 3) s : ℂ) := by
    rw [← hxs]; exact isoscelesToEquilateralMap_apply_incompleteBeta hk hs_Icc
  let g : ℝ → ℝ := fun t ↦
    regularizedIncompleteBeta α α t - regularizedIncompleteBeta (1 / 3) (1 / 3) t
  have hg_cont : Continuous g :=
    (continuous_regularizedIncompleteBeta hα.ne' α).sub
      (continuous_regularizedIncompleteBeta h13.ne' (1 / 3))
  have hg0 : g 0 = 0 := by
    dsimp [g]; rw [regularizedIncompleteBeta_eq_zero_of_nonpos hα.ne' α le_rfl,
      regularizedIncompleteBeta_eq_zero_of_nonpos h13.ne' (1 / 3) le_rfl, sub_self]
  have hg_half : g (1 / 2) = 0 := by
    dsimp [g]; rw [regularizedIncompleteBeta_symm_half hα, regularizedIncompleteBeta_symm_half h13,
      sub_self]
  have hg_symm : ∀ t : ℝ, g (1 - t) = -g t := fun t ↦ by
    dsimp [g, α]; rw [regularizedIncompleteBeta_symm hα hα (1 - t),
      regularizedIncompleteBeta_symm h13 h13 (1 - t), sub_sub_cancel]; ring
  -- Step 2: Compute `g'` on `(0, 1)` and rule out zeros of `g` on `(0, 1 / 2)` via Rolle's theorem.
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g ((t * (1 - t)) ^ ((1 / 3 : ℝ) - 1) *
      ((beta α α)⁻¹ * (t * (1 - t)) ^ (α - 1 / 3) - (beta (1 / 3) (1 / 3))⁻¹)) t := by
    intro t ht
    have hprod_pos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    have ht1 : (t * (1 - t)) ^ ((1 / 3 : ℝ) - 1) * (t * (1 - t)) ^ (α - 1 / 3) =
        t ^ (α - 1) * (1 - t) ^ (α - 1) := by
      rw [← Real.rpow_add hprod_pos, show (1 / 3 : ℝ) - 1 + (α - 1 / 3) = α - 1 by ring,
        Real.mul_rpow ht.1.le (sub_pos.mpr ht.2).le]
    have ht2 : (t * (1 - t)) ^ ((1 / 3 : ℝ) - 1) =
        t ^ ((1 / 3 : ℝ) - 1) * (1 - t) ^ ((1 / 3 : ℝ) - 1) :=
      Real.mul_rpow ht.1.le (sub_pos.mpr ht.2).le
    convert (hasDerivAt_regularizedIncompleteBeta hα hα ht.1 ht.2).sub
      (hasDerivAt_regularizedIncompleteBeta h13 h13 ht.1 ht.2) using 1
    rw [mul_sub, ← mul_assoc, mul_comm ((t * (1 - t)) ^ ((1 / 3 : ℝ) - 1)) (beta α α)⁻¹, mul_assoc,
      ht1, ht2]; ring
  have hg_no_zero_left : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), g t ≠ 0 := by
    intro t ht hgt
    obtain ⟨c₁, hc₁, hdc₁⟩ := exists_hasDerivAt_eq_zero ht.1 hg_cont.continuousOn
      (hg0.trans hgt.symm) fun u hu ↦ hg_deriv u ⟨hu.1, hu.2.trans (ht.2.trans (by norm_num))⟩
    obtain ⟨c₂, hc₂, hdc₂⟩ := exists_hasDerivAt_eq_zero ht.2 hg_cont.continuousOn
      (hgt.trans hg_half.symm) fun u hu ↦ hg_deriv u ⟨ht.1.trans hu.1, hu.2.trans (by norm_num)⟩
    have hc_Ioo : ∀ c ∈ Ioo (0 : ℝ) (1 / 2), (c * (1 - c)) ^ ((1 / 3 : ℝ) - 1) *
        ((beta α α)⁻¹ * (c * (1 - c)) ^ (α - 1 / 3) - (beta (1 / 3) (1 / 3))⁻¹) = 0 →
        (beta α α)⁻¹ * (c * (1 - c)) ^ (α - 1 / 3) = (beta (1 / 3) (1 / 3))⁻¹ := fun c hc hdc ↦
      sub_eq_zero.mp ((mul_eq_zero.mp hdc).resolve_left
        (Real.rpow_pos_of_pos (mul_pos hc.1 (by linarith [hc.2])) _).ne')
    have hc1_mem : c₁ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hc₁.1, hc₁.2.trans ht.2⟩
    have hc2_mem : c₂ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ht.1.trans hc₂.1, hc₂.2⟩
    have hpow_eq : (c₁ * (1 - c₁)) ^ (α - 1 / 3) = (c₂ * (1 - c₂)) ^ (α - 1 / 3) :=
      mul_left_cancel₀ (inv_ne_zero (beta_pos hα hα).ne')
        ((hc_Ioo c₁ hc1_mem hdc₁).trans (hc_Ioo c₂ hc2_mem hdc₂).symm)
    have hprod_lt := strictMonoOn_mul_one_sub (Ioo_subset_Icc_self hc1_mem)
      (Ioo_subset_Icc_self hc2_mem) (hc₁.2.trans hc₂.1)
    have hprod_pos1 : 0 < c₁ * (1 - c₁) := mul_pos hc1_mem.1 (by linarith [hc1_mem.2])
    rcases lt_or_gt_of_ne hα_ne with hlt | hgt'
    · exact (Real.rpow_lt_rpow_of_neg hprod_pos1 hprod_lt (sub_neg.mpr hlt)).ne' hpow_eq
    · exact (Real.rpow_lt_rpow hprod_pos1.le hprod_lt (sub_pos.mpr hgt')).ne hpow_eq
  -- Step 3: Propagate to `(1 / 2, 1)` by odd symmetry `g(1 - t) = -g(t)` and translate `s ↔ x`.
  have hs_half_iff : g s = 0 ↔ s = 1 / 2 := by
    refine ⟨fun hgs ↦ ?_, fun hs_eq ↦ by rw [hs_eq, hg_half]⟩
    rcases lt_trichotomy s (1 / 2) with hsl | heq | hsg
    · exact absurd hgs (hg_no_zero_left s ⟨hs_Ioo.1, hsl⟩)
    · exact heq
    · exact absurd (by rw [hg_symm, hgs, neg_zero])
        (hg_no_zero_left (1 - s) ⟨by linarith [hs_Ioo.2], by linarith⟩)
  have hx_half_iff : x = 1 / 2 ↔ s = 1 / 2 := by
    refine ⟨fun hx_eq ↦ ?_, fun hs_eq ↦ by
      have h_val : regularizedIncompleteBeta α α s = 1 / 2 := by
        rw [hs_eq, regularizedIncompleteBeta_symm_half hα]
      rwa [hxs] at h_val⟩
    have h1 : regularizedIncompleteBeta α α s = regularizedIncompleteBeta α α (1 / 2) := by
      rw [hxs, hx_eq, regularizedIncompleteBeta_symm_half hα]
    exact (strictMonoOn_regularizedIncompleteBeta hα hα).injOn hs_Icc (by norm_num) h1
  rw [hmap, Complex.ofReal_inj]
  calc regularizedIncompleteBeta (1 / 3) (1 / 3) s = x ↔ g s = 0 := by
        rw [← hxs]; exact ⟨fun h ↦ sub_eq_zero.mpr h.symm, fun h ↦ (sub_eq_zero.mp h).symm⟩
    _ ↔ s = 1 / 2 := hs_half_iff
    _ ↔ x = 1 / 2 := hx_half_iff.symm

end Classification

section Witnesses

/-- Equilateral witness (`k = 1`): `1 / 2 + (√3 / 4) * I ∈ isoscelesTriangle 1`, and
`Complex.isoscelesToEquilateralMap 1` fixes `closure (isoscelesTriangle 1)` pointwise. -/
theorem isoscelesTriangle_one_witness :
    (⟨1 / 2, Real.sqrt 3 / 4⟩ : ℂ) ∈ isoscelesTriangle 1 ∧
      EqOn (isoscelesToEquilateralMap 1) id (closure (isoscelesTriangle 1)) := by
  refine ⟨?_, isoscelesToEquilateralMap_one⟩
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq1 : Real.sqrt ((1 : ℝ) ^ 2 - 1 / 4) = Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) ^ 2 - 1 / 4 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [mem_isoscelesTriangle_iff]; simp only; rw [hsq1]
  have hdiv : Real.sqrt 3 / 4 / (2 * (Real.sqrt 3 / 2)) = 1 / 4 := by field_simp [h3.ne']
  exact ⟨by positivity, by rw [hdiv]; norm_num, by rw [hdiv]; norm_num⟩

/-- Tall isosceles witness (`k = 2`): apex `1 / 2 + (√15 / 2) * I` at distance `2` from `0`. -/
theorem isoscelesApex_two : isoscelesApex 2 = ⟨1 / 2, Real.sqrt 15 / 2⟩ :=
  Complex.ext rfl (by rw [isoscelesApex_im, show (2 : ℝ) ^ 2 - 1 / 4 = 15 / 4 by norm_num,
    Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

/-- Tall isosceles witness (`k = 2`): the legs have length `2`. -/
theorem dist_isoscelesApex_two_zero : dist (isoscelesApex 2) 0 = 2 :=
  dist_isoscelesApex_zero (by norm_num)

/-- Tall isosceles witness (`k = 2`): `1 / 2` is the unique interior base fixed point. -/
theorem isoscelesToEquilateralMap_two_eq_self_iff {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    isoscelesToEquilateralMap 2 (x : ℂ) = (x : ℂ) ↔ x = 1 / 2 :=
  isoscelesToEquilateralMap_eq_self_iff (by norm_num) (by norm_num) hx

private lemma half_lt_inv_sqrt_two : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
  rw [one_div, one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
  calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- Right isosceles witness (`k = 1 / √2`): the apex is `1 / 2 + (1 / 2) * I`. -/
theorem isoscelesApex_inv_sqrt_two : isoscelesApex (1 / Real.sqrt 2) = ⟨1 / 2, 1 / 2⟩ :=
  Complex.ext rfl (by rw [isoscelesApex_im, div_pow, one_pow, Real.sq_sqrt (by norm_num),
    show (1 : ℝ) / 2 - 1 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

/-- Right isosceles witness (`k = 1 / √2`): the base angle parameter is `1 / 4`. -/
theorem isoscelesExponent_inv_sqrt_two : isoscelesExponent (1 / Real.sqrt 2) = 1 / 4 := by
  rw [isoscelesExponent_def, show 1 / (2 * (1 / Real.sqrt 2)) = Real.sqrt 2 / 2 by field_simp,
    ← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  field_simp [Real.pi_pos.ne']

/-- Right isosceles witness (`k = 1 / √2`): `1 / 2` is the unique interior base fixed point. -/
theorem isoscelesToEquilateralMap_inv_sqrt_two_eq_self_iff {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    isoscelesToEquilateralMap (1 / Real.sqrt 2) (x : ℂ) = (x : ℂ) ↔ x = 1 / 2 := by
  have hne : (1 / Real.sqrt 2 : ℝ) ≠ 1 := fun h ↦ by
    have hsq : Real.sqrt 2 = 1 := by simpa using congrArg (·⁻¹) h
    have h2 : (2 : ℝ) = 1 := by
      calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ = 1 ^ 2 := by rw [hsq]
        _ = 1 := one_pow 2
    norm_num at h2
  exact isoscelesToEquilateralMap_eq_self_iff half_lt_inv_sqrt_two hne hx

end Witnesses

end Complex
