/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.Basic
public import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.UniversalCover
public import TauCeti.Geometry.Manifold.Riemannian.ModelGeometry.Basic
public import TauCeti.LowDimTopology.JSJDecomposition

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Manifold.Riemannian.Isometry.UpperHalfSpace

/-!
# Hyperbolic Upper Half-Space, Cartan Fixed Points, and Preissmann's Theorem

Pure-formalization under standard Lean axioms on the canonical three-dimensional hyperbolic model
`ModelGeometry.hyperbolic.Space` (`UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`) and its isometry
group `Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space`.

## Main declarations

- Smooth diffeomorphism `ℍ³ ≃ₘ^∞ ℝ³`
  (`GeometricManifold.diffeomorphUpperHalfSpace3Euclidean3`) and universal covers
  (`GeometricManifold.exists_homeomorph_universalCover_euclideanSpace_three`).
- Minkowski hyperboloid model (`GeometricManifold.minkowskiForm`,
  `GeometricManifold.hyperboloid3Embed`, `GeometricManifold.hyperboloid3Inv`), `Isom`
  invariance (`GeometricManifold.minkowskiForm_hyperboloid3Embed_isom`), `O(3, 1)` extension
  (`GeometricManifold.lorentzLinearOfIsom`), and `GeometricManifold.hyp3Dist`.
- Cartan fixed-point and torsion-freeness
  (`GeometricManifold.exists_fixedPoint_of_pow_eq_one_hyperbolic`,
  `GeometricManifold.isMulTorsionFree_of_isCancelSMul_hyperbolic`,
  `GeometricManifold.isMulTorsionFree_of_hasGeometricStructure_hyperbolic`).
- Preissmann's centralizer theorem and atoroidality of compact hyperbolic geometric 3-manifolds:
  `GeometricManifold.centralizer_mulEquiv_multiplicative_int_of_cocompact`,
  `GeometricManifold.centralizer_mulEquiv_multiplicative_int_of_hasGeometricStructure_hyperbolic`
  and `GeometricManifold.not_injective_int_prod_int_of_hasGeometricStructure_hyperbolic`,
  `GeometricManifold.isAtoroidal_of_hasGeometricStructure_hyperbolic`.
-/

public section

open Filter Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace GeometricManifold

open TauCeti

/-! ### 1. Smooth Diffeomorphism `ℍ³ ≃ₘ^∞ ℝ³` and Universal Covers -/

section UpperHalfSpaceDiffeomorph

private abbrev Hyp3 := UpperHalfSpace (EuclideanSpace ℝ (Fin 2))

private abbrev Hyp3Prod := WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)

private abbrev Hyp3Isom := Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space

/-- Logarithmic height coordinate map `(x, t) ↦ (x 0, x 1, log t)` from `ℍ³` to `ℝ³`. -/
def upperHalfSpace3ToEuclidean3 (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(p : Hyp3Prod).fst 0, (p : Hyp3Prod).fst 1, Real.log (UpperHalfSpace.height p)]

/-- Exponential height inverse map `(v 0, v 1, v 2) ↦ ((v 0, v 1), exp (v 2))` from `ℝ³` to `ℍ³`. -/
def euclidean3ToUpperHalfSpace3 (v : EuclideanSpace ℝ (Fin 3)) :
    UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) :=
  UpperHalfSpace.mk (WithLp.toLp 2 (!₂[v 0, v 1], Real.exp (v 2))) (by
    simpa using Real.exp_pos (v 2))

/-- Coordinate evaluation of `upperHalfSpace3ToEuclidean3`. -/
@[simp]
theorem upperHalfSpace3ToEuclidean3_apply (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    upperHalfSpace3ToEuclidean3 p =
      !₂[(p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).fst 0,
        (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).fst 1,
        Real.log (UpperHalfSpace.height p)] := by rfl

/-- Underlying `WithLp 2` coordinates of `euclidean3ToUpperHalfSpace3 v`. -/
@[simp]
theorem coe_euclidean3ToUpperHalfSpace3 (v : EuclideanSpace ℝ (Fin 3)) :
    (euclidean3ToUpperHalfSpace3 v : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      WithLp.toLp 2 (!₂[v 0, v 1], Real.exp (v 2)) := UpperHalfSpace.coe_mk _ _

/-- Height coordinate of `euclidean3ToUpperHalfSpace3 v`. -/
@[simp]
theorem height_euclidean3ToUpperHalfSpace3 (v : EuclideanSpace ℝ (Fin 3)) :
    UpperHalfSpace.height (euclidean3ToUpperHalfSpace3 v) = Real.exp (v 2) :=
  UpperHalfSpace.height_mk _ _

/-- Explicit `C^∞` diffeomorphism `ℍ³ ≃ₘ^∞ ℝ³` between `UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`
and `EuclideanSpace ℝ (Fin 3)`. -/
def diffeomorphUpperHalfSpace3Euclidean3 :
    UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) ≃ₘ^∞⟮ModelGeometry.hyperbolic.model, 𝓡 3⟯
      EuclideanSpace ℝ (Fin 3) where
  toFun := upperHalfSpace3ToEuclidean3
  invFun := euclidean3ToUpperHalfSpace3
  left_inv p := UpperHalfSpace.ext_fst_height
    (by ext i; fin_cases i <;> simp) (by simp [Real.exp_log (UpperHalfSpace.height_pos p)])
  right_inv v := by ext i; fin_cases i <;> simp [Real.log_exp]
  contMDiff_toFun p := by
    let g : Hyp3Prod → EuclideanSpace ℝ (Fin 3) := fun q ↦ !₂[q.fst 0, q.fst 1, Real.log q.snd]
    have hcoord (i : Fin 2) : ContDiffAt ℝ ∞ (fun q : Hyp3Prod ↦ q.fst i) (p : Hyp3Prod) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
        (n := ∞)).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).contDiff).contDiffAt
    have hlog : ContDiffAt ℝ ∞ (fun q : Hyp3Prod ↦ Real.log q.snd) (p : Hyp3Prod) :=
      (Real.contDiffAt_log.mpr (by
        simpa [UpperHalfSpace.snd_coe] using (UpperHalfSpace.height_pos p).ne')).comp (p : Hyp3Prod)
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).contDiff.contDiffAt
    have hcd : ContDiffAt ℝ ∞ g (p : Hyp3Prod) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp (p : Hyp3Prod) <|
        contDiffAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hcoord 0; exact hcoord 1; exact hlog]
    change ContMDiffAt ModelGeometry.hyperbolic.model (𝓡 3) ∞ upperHalfSpace3ToEuclidean3 p
    rw [show upperHalfSpace3ToEuclidean3 = g ∘ UpperHalfSpace.coe from
      funext fun q ↦ by simp [g, UpperHalfSpace.snd_coe]]
    exact hcd.contMDiffAt.comp p ((UpperHalfSpace.contMDiff_coe p).of_le le_top)
  contMDiff_invFun := by
    refine UpperHalfSpace.contMDiff_coe_comp_iff.1 ?_
    have hc3 (i : Fin 3) : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff (n := ∞)
    change ContMDiff (𝓡 3) 𝓘(ℝ, Hyp3Prod) ∞ (UpperHalfSpace.coe ∘ euclidean3ToUpperHalfSpace3)
    rw [show UpperHalfSpace.coe ∘ euclidean3ToUpperHalfSpace3 = fun v ↦
        WithLp.toLp 2 ((!₂[v 0, v 1] : EuclideanSpace ℝ (Fin 2)), Real.exp (v 2)) from
      funext coe_euclidean3ToUpperHalfSpace3]
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).symm.contDiff.comp
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ by
        fin_cases i <;> [exact hc3 0; exact hc3 1])).prodMk
        (Real.contDiff_exp.comp (hc3 2)))).contMDiff

/-- Forward evaluation of `diffeomorphUpperHalfSpace3Euclidean3`. -/
theorem diffeomorphUpperHalfSpace3Euclidean3_apply
    (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    diffeomorphUpperHalfSpace3Euclidean3 p = upperHalfSpace3ToEuclidean3 p := by rfl

/-- Inverse evaluation of `diffeomorphUpperHalfSpace3Euclidean3`. -/
theorem diffeomorphUpperHalfSpace3Euclidean3_symm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    diffeomorphUpperHalfSpace3Euclidean3.symm v = euclidean3ToUpperHalfSpace3 v := by rfl

/-- Every space admitting a hyperbolic geometric structure has universal cover homeomorphic to
`EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_homeomorph_universalCover_euclideanSpace_three
    {M : Type*} [TopologicalSpace M] (h : HasGeometricStructure M .hyperbolic) (x₀ : M) :
    Nonempty (UniversalCover x₀ ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨_, _, _, _, _, _, e, _, _⟩ := h.exists_homeomorph_universalCover x₀
  exact ⟨e.symm.trans diffeomorphUpperHalfSpace3Euclidean3.toHomeomorph⟩

end UpperHalfSpaceDiffeomorph

/-! ### 2. Minkowski Hyperboloid Model `ℍ³ ↪ ℝ^{3,1}` and `Isom(ℍ³)` Preservation -/

section MinkowskiHyperboloidModel

/-- Minkowski bilinear form `B(u, v) = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3` of
signature `(+, +, +, -)` on `Fin 4 → ℝ`. -/
def minkowskiForm (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3

/-- Coordinate expansion of `minkowskiForm`. -/
theorem minkowskiForm_apply (u v : Fin 4 → ℝ) :
    minkowskiForm u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 := by rfl

/-- Symmetry of the Minkowski bilinear form. -/
theorem minkowskiForm_comm (u v : Fin 4 → ℝ) : minkowskiForm u v = minkowskiForm v u := by
  simp only [minkowskiForm_apply]; ring

/-- Left additivity of the Minkowski bilinear form. -/
theorem minkowskiForm_add_left (u₁ u₂ v : Fin 4 → ℝ) :
    minkowskiForm (u₁ + u₂) v = minkowskiForm u₁ v + minkowskiForm u₂ v := by
  simp only [minkowskiForm_apply, Pi.add_apply]; ring

/-- Right additivity of the Minkowski bilinear form. -/
theorem minkowskiForm_add_right (u v₁ v₂ : Fin 4 → ℝ) :
    minkowskiForm u (v₁ + v₂) = minkowskiForm u v₁ + minkowskiForm u v₂ := by
  simp only [minkowskiForm_apply, Pi.add_apply]; ring

/-- Left homogeneity of the Minkowski bilinear form. -/
theorem minkowskiForm_smul_left (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiForm (c • u) v = c * minkowskiForm u v := by
  simp only [minkowskiForm_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Right homogeneity of the Minkowski bilinear form. -/
theorem minkowskiForm_smul_right (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiForm u (c • v) = c * minkowskiForm u v := by
  simp only [minkowskiForm_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma minkowskiForm_linComb (a b c d : ℝ) (u₁ u₂ v₁ v₂ : Fin 4 → ℝ) :
    minkowskiForm (a • u₁ + b • u₂) (c • v₁ + d • v₂) =
      a * c * minkowskiForm u₁ v₁ + a * d * minkowskiForm u₁ v₂ +
        b * c * minkowskiForm u₂ v₁ + b * d * minkowskiForm u₂ v₂ := by
  simp only [minkowskiForm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma lagrange_orth_timelike {v z : Fin 4 → ℝ}
    (hv : minkowskiForm v v = -1) (horth : minkowskiForm v z = 0) :
    0 ≤ (v 3 ^ 2 - 1) * minkowskiForm z z - z 3 ^ 2 := by
  rw [show (v 3 ^ 2 - 1) * minkowskiForm z z - z 3 ^ 2 =
      (v 1 * z 2 - v 2 * z 1) ^ 2 + (v 2 * z 0 - v 0 * z 2) ^ 2 + (v 0 * z 1 - v 1 * z 0) ^ 2 by
    simp only [minkowskiForm_apply] at hv horth ⊢
    linear_combination -(z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) * hv +
      (v 0 * z 0 + v 1 * z 1 + v 2 * z 2 + v 3 * z 3) * horth]
  positivity

/-- On the Minkowski-orthogonal complement of a unit timelike vector `v`, the Minkowski form is
positive semidefinite. -/
theorem minkowskiForm_nonneg_of_orth_timelike {v z : Fin 4 → ℝ}
    (hv : minkowskiForm v v = -1) (horth : minkowskiForm v z = 0) : 0 ≤ minkowskiForm z z := by
  have hge := lagrange_orth_timelike hv horth
  have hv3 : v 3 ^ 2 = 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [minkowskiForm_apply] at hv; linarith
  by_cases hv0 : v 3 ^ 2 = 1
  · have h0 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 :=
      ⟨by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)],
       by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)],
       by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩
    have hz3 : z 3 = 0 := by
      simp only [minkowskiForm_apply, h0.1, h0.2.1, h0.2.2, zero_mul, zero_add] at horth
      exact (mul_eq_zero.mp (by linarith : v 3 * z 3 = 0)).resolve_left fun h ↦ by
        rw [h] at hv0; norm_num at hv0
    simp only [minkowskiForm_apply, hz3]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
  · have hgt : 1 < v 3 ^ 2 := lt_of_le_of_ne
      (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]) (Ne.symm hv0)
    nlinarith [sq_nonneg (z 3)]

/-- On the Minkowski-orthogonal complement of a unit timelike vector `v`, any null vector
vanishes. -/
theorem eq_zero_of_minkowskiForm_eq_zero_of_orth_timelike {v z : Fin 4 → ℝ}
    (hv : minkowskiForm v v = -1) (horth : minkowskiForm v z = 0)
    (hz0 : minkowskiForm z z = 0) : z = 0 := by
  have hz3 : z 3 = 0 := by
    have hge := lagrange_orth_timelike hv horth; rw [hz0] at hge; nlinarith [sq_nonneg (z 3)]
  have hsum : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 0 := by
    simp only [minkowskiForm_apply, hz3] at hz0; linarith
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply]
  all_goals first | exact hz3 | nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]

/-- Cauchy–Schwarz inequality on the spacelike hyperplane orthogonal to a unit timelike vector. -/
theorem minkowskiForm_sq_le_of_orth_timelike {v x y : Fin 4 → ℝ}
    (hv : minkowskiForm v v = -1) (hx : minkowskiForm v x = 0) (hy : minkowskiForm v y = 0) :
    minkowskiForm x y ^ 2 ≤ minkowskiForm x x * minkowskiForm y y := by
  by_cases hy0 : minkowskiForm y y = 0
  · simp [eq_zero_of_minkowskiForm_eq_zero_of_orth_timelike hv hy hy0, minkowskiForm_apply]
  · have hypos : 0 < minkowskiForm y y :=
      lt_of_le_of_ne (minkowskiForm_nonneg_of_orth_timelike hv hy) (Ne.symm hy0)
    have hnn := minkowskiForm_nonneg_of_orth_timelike hv
      (z := minkowskiForm y y • x + (-minkowskiForm x y) • y) (by
        rw [minkowskiForm_add_right, minkowskiForm_smul_right, minkowskiForm_smul_right, hx, hy]
        ring)
    rw [minkowskiForm_linComb, minkowskiForm_comm y x] at hnn; nlinarith

/-- Isometric embedding `Φ : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) → (Fin 4 → ℝ)` onto the
upper sheet `H⁺ = {w : B(w, w) = -1 ∧ 0 < w 3}` of the hyperboloid in `ℝ^{3,1}`. -/
def hyperboloid3Embed (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) : Fin 4 → ℝ :=
  let u0 := (p : Hyp3Prod).fst 0; let u1 := (p : Hyp3Prod).fst 1; let t := UpperHalfSpace.height p
  ![u0 / t, u1 / t, (u0 ^ 2 + u1 ^ 2 + t ^ 2 - 1) / (2 * t),
    (u0 ^ 2 + u1 ^ 2 + t ^ 2 + 1) / (2 * t)]

/-- Explicit hyperboloid inner-product formula:
`-B(Φ(p), Φ(q)) = 1 + ‖p - q‖² / (2 * height p * height q)`. -/
theorem neg_minkowskiForm_hyperboloid3Embed
    (p q : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    -minkowskiForm (hyperboloid3Embed p) (hyperboloid3Embed q) =
      1 + ‖(p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) -
        (q : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))‖ ^ 2 /
        (2 * UpperHalfSpace.height p * UpperHalfSpace.height q) := by
  have hp := (UpperHalfSpace.height_pos p).ne'; have hq := (UpperHalfSpace.height_pos q).ne'
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, UpperHalfSpace.snd_coe,
    UpperHalfSpace.snd_coe, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, minkowskiForm_apply,
    hyperboloid3Embed, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp; ring

/-- Every point in the image of `hyperboloid3Embed` lies on the unit hyperboloid `B(w, w) = -1`. -/
@[simp]
theorem minkowskiForm_hyperboloid3Embed_self (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    minkowskiForm (hyperboloid3Embed p) (hyperboloid3Embed p) = -1 := by
  have h := neg_minkowskiForm_hyperboloid3Embed p p; simp at h; linarith

/-- Every point in the image of `hyperboloid3Embed` satisfies `1 ≤ w 3`. -/
theorem hyperboloid3Embed_three_ge_one (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    1 ≤ hyperboloid3Embed p 3 := by
  have ht := UpperHalfSpace.height_pos p
  simp only [hyperboloid3Embed, Matrix.cons_val]; rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (UpperHalfSpace.height p - 1),
    sq_nonneg ((p : Hyp3Prod).fst 0), sq_nonneg ((p : Hyp3Prod).fst 1)]

/-- Every point in the image of `hyperboloid3Embed` lies in the upper sheet `0 < w 3`. -/
theorem hyperboloid3Embed_three_pos (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    0 < hyperboloid3Embed p 3 :=
  lt_of_lt_of_le zero_lt_one (hyperboloid3Embed_three_ge_one p)

/-- The negated Minkowski pairing of two hyperboloid points is at least `1`. -/
theorem one_le_neg_minkowskiForm_hyperboloid3Embed
    (p q : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    1 ≤ -minkowskiForm (hyperboloid3Embed p) (hyperboloid3Embed q) := by
  rw [neg_minkowskiForm_hyperboloid3Embed]
  have hp := UpperHalfSpace.height_pos p; have hq := UpperHalfSpace.height_pos q
  linarith [show 0 ≤ ‖(p : Hyp3Prod) - (q : Hyp3Prod)‖ ^ 2 /
      (2 * UpperHalfSpace.height p * UpperHalfSpace.height q) by positivity]

/-- Two points in `ℍ³` coincide iff their negated Minkowski pairing equals `1`. -/
theorem neg_minkowskiForm_hyperboloid3Embed_eq_one_iff
    (p q : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    -minkowskiForm (hyperboloid3Embed p) (hyperboloid3Embed q) = 1 ↔ p = q := by
  rw [neg_minkowskiForm_hyperboloid3Embed]
  have hden : 0 < 2 * UpperHalfSpace.height p * UpperHalfSpace.height q :=
    mul_pos (mul_pos two_pos (UpperHalfSpace.height_pos p)) (UpperHalfSpace.height_pos q)
  refine ⟨fun h ↦ UpperHalfSpace.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((div_eq_zero_iff.mp (by linarith)).resolve_right hden.ne')))), fun h ↦ by subst h; simp⟩

/-- Inverse map from the upper hyperboloid sheet `H⁺ ⊂ ℝ^{3,1}` back to
`UpperHalfSpace (EuclideanSpace ℝ (Fin 2))` (totalized outside `H⁺` by defaulting `w 3 - w 2 ≤ 0`
to denominator `1`). -/
def hyperboloid3Inv (w : Fin 4 → ℝ) : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) :=
  let d := if 0 < w 3 - w 2 then w 3 - w 2 else 1
  UpperHalfSpace.mk (WithLp.toLp 2 (!₂[w 0 / d, w 1 / d], 1 / d)) (by
    have hd : 0 < d := by dsimp only [d]; split_ifs with h <;> [exact h; exact one_pos]
    simpa using div_pos one_pos hd)

/-- `hyperboloid3Inv` is a left inverse to `hyperboloid3Embed`. -/
@[simp]
theorem hyperboloid3Inv_hyperboloid3Embed (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    hyperboloid3Inv (hyperboloid3Embed p) = p := by
  have ht := UpperHalfSpace.height_pos p
  have hdiff : hyperboloid3Embed p 3 - hyperboloid3Embed p 2 = 1 / UpperHalfSpace.height p := by
    simp only [hyperboloid3Embed, Matrix.cons_val]; field_simp; ring
  have hdpos : 0 < 1 / UpperHalfSpace.height p := by positivity
  refine UpperHalfSpace.ext_fst_height ?_ (by
    simp only [hyperboloid3Inv, UpperHalfSpace.height_mk, WithLp.toLp_snd, hdiff, hdpos, ↓reduceIte,
      one_div_one_div])
  ext i; fin_cases i <;>
    (simp only [hyperboloid3Inv, UpperHalfSpace.coe_mk, WithLp.toLp_fst, hdiff, hdpos, ↓reduceIte]
     simp only [hyperboloid3Embed, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
       Fin.mk_one, Fin.isValue]; field_simp)

/-- `hyperboloid3Inv` is a right inverse to `hyperboloid3Embed` on the upper sheet `H⁺`. -/
theorem hyperboloid3Embed_hyperboloid3Inv {w : Fin 4 → ℝ}
    (hw : minkowskiForm w w = -1) (hw3 : 0 < w 3) :
    hyperboloid3Embed (hyperboloid3Inv w) = w := by
  have hrel : w 0 ^ 2 + w 1 ^ 2 = w 3 ^ 2 - w 2 ^ 2 - 1 := by
    rw [minkowskiForm_apply] at hw; linarith
  have hsum : 0 < w 3 + w 2 := by by_contra h; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hd : 0 < w 3 - w 2 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  ext i; fin_cases i <;>
    simp [hyperboloid3Embed, hyperboloid3Inv, UpperHalfSpace.coe_mk,
      UpperHalfSpace.height_mk, hd, hd.ne']
  all_goals field_simp [hd.ne']; linear_combination hrel

/-- Every Riemannian isometry of `ModelGeometry.hyperbolic.Space` preserves the Minkowski bilinear
form on the hyperboloid embedding `hyperboloid3Embed`. -/
theorem minkowskiForm_hyperboloid3Embed_isom
    (g : Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space)
    (p q : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    minkowskiForm (hyperboloid3Embed (g p)) (hyperboloid3Embed (g q)) =
      minkowskiForm (hyperboloid3Embed p) (hyperboloid3Embed q) := by
  have hsim (c : ℝ) (hc : 0 < c) (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2)) (x y : Hyp3) :
      -minkowskiForm (hyperboloid3Embed (UpperHalfSpace.similarity c hc A b x))
          (hyperboloid3Embed (UpperHalfSpace.similarity c hc A b y)) =
        -minkowskiForm (hyperboloid3Embed x) (hyperboloid3Embed y) := by
    rw [neg_minkowskiForm_hyperboloid3Embed, neg_minkowskiForm_hyperboloid3Embed]
    have hdiff : ((UpperHalfSpace.similarity c hc A b x : Hyp3Prod) -
        (UpperHalfSpace.similarity c hc A b y : Hyp3Prod)) =
        c • LinearIsometryEquiv.withLpProdCongr 2 A (.refl ℝ ℝ) ((x : Hyp3Prod) - (y : Hyp3Prod)) :=
      (WithLp.ext_iff 2).2 (Prod.ext
        (by simp [UpperHalfSpace.coe_similarity_apply, map_sub, smul_sub])
        (by simp [UpperHalfSpace.coe_similarity_apply, mul_sub]))
    rw [hdiff, norm_smul, Real.norm_of_nonneg hc.le, LinearIsometryEquiv.norm_map,
      UpperHalfSpace.height_similarity_apply, UpperHalfSpace.height_similarity_apply]
    have hx := (UpperHalfSpace.height_pos x).ne'; have hy := (UpperHalfSpace.height_pos y).ne'
    have hc' := hc.ne'; field_simp
  have hinv (a : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (hR : R ≠ 0) (x y : Hyp3) :
      -minkowskiForm (hyperboloid3Embed (UpperHalfSpace.inversion a R hR x))
          (hyperboloid3Embed (UpperHalfSpace.inversion a R hR y)) =
        -minkowskiForm (hyperboloid3Embed x) (hyperboloid3Embed y) := by
    rw [neg_minkowskiForm_hyperboloid3Embed, neg_minkowskiForm_hyperboloid3Embed]
    have hx_ne := UpperHalfSpace.coe_ne_toLp x a; have hy_ne := UpperHalfSpace.coe_ne_toLp y a
    have hdx : dist (x : Hyp3Prod) (WithLp.toLp 2 (a, (0 : ℝ))) ≠ 0 := dist_ne_zero.2 hx_ne
    have hdy : dist (y : Hyp3Prod) (WithLp.toLp 2 (a, (0 : ℝ))) ≠ 0 := dist_ne_zero.2 hy_ne
    have hx := (UpperHalfSpace.height_pos x).ne'; have hy := (UpperHalfSpace.height_pos y).ne'
    rw [← dist_eq_norm, ← dist_eq_norm, UpperHalfSpace.coe_inversion_apply,
      UpperHalfSpace.coe_inversion_apply, EuclideanGeometry.dist_inversion_inversion hx_ne hy_ne R,
      UpperHalfSpace.height_inversion_apply, UpperHalfSpace.height_inversion_apply]
    field_simp
  suffices h : -minkowskiForm (hyperboloid3Embed (g p)) (hyperboloid3Embed (g q)) =
      -minkowskiForm (hyperboloid3Embed p) (hyperboloid3Embed q) by linarith
  rcases UpperHalfSpace.exists_eq_similarity_or_exists_eq_inversion_mul_similarity g with
    ⟨c, hc, A, b, rfl⟩ | ⟨a, R, hR, c, hc, A, b, rfl⟩
  · exact hsim c hc A b p q
  · rw [RiemannianIsometry.mul_apply, RiemannianIsometry.mul_apply, hinv, hsim]

private def mkHyp3 (x y t : ℝ) (ht : 0 < t) : Hyp3 :=
  UpperHalfSpace.mk (WithLp.toLp 2 ((!₂[x, y] : EuclideanSpace ℝ (Fin 2)), t)) (by simpa using ht)

private lemma hyperboloid3Embed_mkHyp3 (x y t : ℝ) (ht : 0 < t) :
    hyperboloid3Embed (mkHyp3 x y t ht) =
      ![x / t, y / t, (x ^ 2 + y ^ 2 + t ^ 2 - 1) / (2 * t),
        (x ^ 2 + y ^ 2 + t ^ 2 + 1) / (2 * t)] := by
  ext i
  simp only [hyperboloid3Embed, mkHyp3, UpperHalfSpace.coe_mk, UpperHalfSpace.height_mk,
    WithLp.toLp_fst, WithLp.toLp_snd]
  fin_cases i <;> simp

private def hyperboloid3RefPt : Fin 4 → Hyp3
  | 0 => mkHyp3 0 0 1 one_pos
  | 1 => mkHyp3 1 0 1 one_pos
  | 2 => mkHyp3 0 1 1 one_pos
  | 3 => mkHyp3 0 0 2 two_pos

private def hyperboloid3DualVec : Fin 4 → Fin 4 → ℝ
  | 0 => ![2 / 3, 2 / 3, 5 / 3, 1]
  | 1 => ![-1, 0, 0, 0]
  | 2 => ![0, -1, 0, 0]
  | 3 => ![2 / 3, 2 / 3, -4 / 3, 0]

private lemma eq_linear_comb_hyperboloid3RefPt (w : Fin 4 → ℝ) :
    (w 3 - (5 / 3) * w 2 - (2 / 3) * w 0 - (2 / 3) * w 1) •
        hyperboloid3Embed (hyperboloid3RefPt 0) +
      w 0 • hyperboloid3Embed (hyperboloid3RefPt 1) +
      w 1 • hyperboloid3Embed (hyperboloid3RefPt 2) +
      ((4 / 3 : ℝ) * (w 2 - (1 / 2) * w 0 - (1 / 2) * w 1)) •
        hyperboloid3Embed (hyperboloid3RefPt 3) = w := by
  ext i
  simp only [hyperboloid3RefPt, hyperboloid3Embed_mkHyp3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp <;> ring

/-- The unique `ℝ`-linear `O(3, 1)` extension on `Fin 4 → ℝ` of a Riemannian isometry
`g : Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space`. -/
def lorentzLinearOfIsom (g : Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun w := ∑ j : Fin 4,
    (-minkowskiForm w (hyperboloid3Embed (g⁻¹ (hyperboloid3RefPt j)))) • hyperboloid3DualVec j
  map_add' u v := by
    ext i
    simp only [Fin.sum_univ_four, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      minkowskiForm_add_left]; ring
  map_smul' c u := by
    ext i
    simp only [Fin.sum_univ_four, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      minkowskiForm_smul_left, RingHom.id_apply]; ring

/-- `lorentzLinearOfIsom g` intertwines the hyperboloid embedding with the action of `g`. -/
@[simp]
theorem lorentzLinearOfIsom_embed
    (g : Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space)
    (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    lorentzLinearOfIsom g (hyperboloid3Embed p) = hyperboloid3Embed (g p) := by
  have hterm (j : Fin 4) :
      -minkowskiForm (hyperboloid3Embed p) (hyperboloid3Embed (g⁻¹ (hyperboloid3RefPt j))) =
        -minkowskiForm (hyperboloid3Embed (g p)) (hyperboloid3Embed (hyperboloid3RefPt j)) := by
    have h := minkowskiForm_hyperboloid3Embed_isom g p (g⁻¹ (hyperboloid3RefPt j))
    rw [show g (g⁻¹ (hyperboloid3RefPt j)) = hyperboloid3RefPt j by
      rw [← RiemannianIsometry.mul_apply, mul_inv_cancel, RiemannianIsometry.one_apply]] at h
    linarith
  dsimp only [lorentzLinearOfIsom, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [hterm]; ext i
  simp only [Fin.sum_univ_four, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hyperboloid3RefPt, hyperboloid3Embed_mkHyp3]
  fin_cases i <;> simp [minkowskiForm_apply, hyperboloid3DualVec] <;> ring

/-- `lorentzLinearOfIsom g` is the unique `ℝ`-linear map on `ℝ⁴` extending `g` on `H⁺`. -/
theorem lorentzLinearOfIsom_unique
    (g : Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space)
    {A : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (hA : ∀ p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)),
      A (hyperboloid3Embed p) = hyperboloid3Embed (g p)) :
    A = lorentzLinearOfIsom g := by
  refine LinearMap.ext fun w ↦ ?_
  have hw := eq_linear_comb_hyperboloid3RefPt w
  conv_lhs => rw [← hw]
  conv_rhs => rw [← hw]
  simp only [map_add, map_smul, hA, lorentzLinearOfIsom_embed]

/-- The identity isometry extends to the identity linear map on `ℝ⁴`. -/
@[simp]
theorem lorentzLinearOfIsom_one :
    lorentzLinearOfIsom (1 : Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space) =
      LinearMap.id :=
  (lorentzLinearOfIsom_unique 1 fun p ↦ by simp [RiemannianIsometry.one_apply]).symm

/-- `lorentzLinearOfIsom` is multiplicative with respect to composition of isometries. -/
theorem lorentzLinearOfIsom_mul
    (g₁ g₂ : Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space) :
    lorentzLinearOfIsom (g₁ * g₂) = (lorentzLinearOfIsom g₁).comp (lorentzLinearOfIsom g₂) :=
  (lorentzLinearOfIsom_unique (g₁ * g₂) fun p ↦ by
    rw [LinearMap.comp_apply, lorentzLinearOfIsom_embed, lorentzLinearOfIsom_embed,
      RiemannianIsometry.mul_apply]).symm

/-- `lorentzLinearOfIsom g` preserves the Minkowski bilinear form on all of `ℝ⁴`. -/
theorem minkowskiForm_lorentzLinearOfIsom
    (g : Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space) (u v : Fin 4 → ℝ) :
    minkowskiForm (lorentzLinearOfIsom g u) (lorentzLinearOfIsom g v) = minkowskiForm u v := by
  have href (j k : Fin 4) :
      minkowskiForm (lorentzLinearOfIsom g (hyperboloid3Embed (hyperboloid3RefPt j)))
        (lorentzLinearOfIsom g (hyperboloid3Embed (hyperboloid3RefPt k))) =
        minkowskiForm (hyperboloid3Embed (hyperboloid3RefPt j))
          (hyperboloid3Embed (hyperboloid3RefPt k)) := by
    rw [lorentzLinearOfIsom_embed, lorentzLinearOfIsom_embed, minkowskiForm_hyperboloid3Embed_isom]
  have hleft (k : Fin 4) : minkowskiForm (lorentzLinearOfIsom g u)
      (lorentzLinearOfIsom g (hyperboloid3Embed (hyperboloid3RefPt k))) =
      minkowskiForm u (hyperboloid3Embed (hyperboloid3RefPt k)) := by
    conv_lhs => rw [← eq_linear_comb_hyperboloid3RefPt u]
    conv_rhs => rw [← eq_linear_comb_hyperboloid3RefPt u]
    simp only [map_add, map_smul, minkowskiForm_add_left, minkowskiForm_smul_left, href]
  conv_lhs => rw [← eq_linear_comb_hyperboloid3RefPt v]
  conv_rhs => rw [← eq_linear_comb_hyperboloid3RefPt v]
  simp only [map_add, map_smul, minkowskiForm_add_right, minkowskiForm_smul_right, hleft]

/-- Hyperbolic distance `d(p, q) = arcosh(-B(Φ(p), Φ(q)))` on `ℍ³`. -/
def hyp3Dist (p q : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Real.arcosh (-minkowskiForm (hyperboloid3Embed p) (hyperboloid3Embed q))

/-- Hyperbolic distance is nonnegative. -/
theorem hyp3Dist_nonneg (p q : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ hyp3Dist p q := Real.arcosh_nonneg (one_le_neg_minkowskiForm_hyperboloid3Embed p q)

/-- Hyperbolic cosine of `hyp3Dist` equals `-B(Φ(p), Φ(q))`. -/
theorem cosh_hyp3Dist (p q : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    Real.cosh (hyp3Dist p q) = -minkowskiForm (hyperboloid3Embed p) (hyperboloid3Embed q) :=
  Real.cosh_arcosh (one_le_neg_minkowskiForm_hyperboloid3Embed p q)

/-- Hyperbolic distance from a point to itself vanishes. -/
@[simp]
theorem hyp3Dist_self (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    hyp3Dist p p = 0 := by simp [hyp3Dist]

/-- Symmetry of hyperbolic distance. -/
theorem hyp3Dist_comm (p q : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    hyp3Dist p q = hyp3Dist q p := by simp only [hyp3Dist, minkowskiForm_comm]

/-- Hyperbolic distance vanishes iff the two points coincide. -/
theorem hyp3Dist_eq_zero_iff (p q : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    hyp3Dist p q = 0 ↔ p = q := by
  rw [hyp3Dist, Real.arcosh_eq_zero_iff (one_le_neg_minkowskiForm_hyperboloid3Embed p q),
    neg_minkowskiForm_hyperboloid3Embed_eq_one_iff]

/-- Every Riemannian isometry of `ℍ³` preserves `hyp3Dist`. -/
theorem hyp3Dist_isom
    (g : Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space)
    (p q : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    hyp3Dist (g p) (g q) = hyp3Dist p q := by
  rw [hyp3Dist, hyp3Dist, minkowskiForm_hyperboloid3Embed_isom]

/-- Triangle inequality for `hyp3Dist`, proved via Cauchy–Schwarz on `v^⊥ ⊂ ℝ^{3,1}`. -/
theorem hyp3Dist_triangle (p q r : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    hyp3Dist p r ≤ hyp3Dist p q + hyp3Dist q r := by
  set u := hyperboloid3Embed p; set v := hyperboloid3Embed q; set w := hyperboloid3Embed r
  have hu : minkowskiForm u u = -1 := minkowskiForm_hyperboloid3Embed_self p
  have hv : minkowskiForm v v = -1 := minkowskiForm_hyperboloid3Embed_self q
  have hw : minkowskiForm w w = -1 := minkowskiForm_hyperboloid3Embed_self r
  set a := -minkowskiForm u v; set b := -minkowskiForm v w
  have ha : 1 ≤ a := one_le_neg_minkowskiForm_hyperboloid3Embed p q
  have hb : 1 ≤ b := one_le_neg_minkowskiForm_hyperboloid3Embed q r
  have huv : minkowskiForm u v = -a := (neg_neg _).symm
  have hvw : minkowskiForm v w = -b := (neg_neg _).symm
  set uperp := (1 : ℝ) • u + (-a) • v; set wperp := (1 : ℝ) • w + (-b) • v
  have hcs := minkowskiForm_sq_le_of_orth_timelike hv
    (x := uperp) (y := wperp)
    (by rw [minkowskiForm_add_right, minkowskiForm_smul_right, minkowskiForm_smul_right,
      minkowskiForm_comm v u, huv, hv]; ring)
    (by rw [minkowskiForm_add_right, minkowskiForm_smul_right, minkowskiForm_smul_right,
      hvw, hv]; ring)
  rw [show minkowskiForm uperp uperp = a ^ 2 - 1 by
      rw [minkowskiForm_linComb, minkowskiForm_comm v u, hu, hv, huv]; ring,
    show minkowskiForm wperp wperp = b ^ 2 - 1 by
      rw [minkowskiForm_linComb, minkowskiForm_comm w v, hw, hv, hvw]; ring] at hcs
  have hprod : -minkowskiForm uperp wperp ≤ Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1) := by
    have hsq : (Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1)) ^ 2 = (a ^ 2 - 1) * (b ^ 2 - 1) := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (a ^ 2 - 1)) (Real.sqrt_nonneg (b ^ 2 - 1))]
  have hbuw : minkowskiForm uperp wperp = minkowskiForm u w + a * b := by
    rw [minkowskiForm_linComb, huv, hvw, hv]; ring
  have habs := Real.cosh_le_cosh.mp (show Real.cosh (hyp3Dist p r) ≤
      Real.cosh (hyp3Dist p q + hyp3Dist q r) by
    rw [Real.cosh_add, cosh_hyp3Dist, cosh_hyp3Dist, cosh_hyp3Dist,
      hyp3Dist, hyp3Dist, Real.sinh_arcosh ha, Real.sinh_arcosh hb]; linarith)
  rwa [abs_of_nonneg (hyp3Dist_nonneg p r),
    abs_of_nonneg (add_nonneg (hyp3Dist_nonneg p q) (hyp3Dist_nonneg q r))] at habs

private lemma continuous_hyp3Dist_right (p : Hyp3) :
    Continuous (fun q : Hyp3 ↦ hyp3Dist p q) := by
  have hcoe : Continuous (UpperHalfSpace.coe : Hyp3 → Hyp3Prod) :=
    UpperHalfSpace.contMDiff_coe.continuous
  refine Real.continuousOn_arcosh.comp_continuous ?_
    fun q ↦ one_le_neg_minkowskiForm_hyperboloid3Embed p q
  simp_rw [neg_minkowskiForm_hyperboloid3Embed, ← UpperHalfSpace.snd_coe]
  exact continuous_const.add ((((continuous_const.sub hcoe).norm).pow 2).div
    (continuous_const.mul ((WithLp.continuous_snd 2 _ _).comp hcoe)) fun q ↦ by
      have hp := UpperHalfSpace.height_pos p; have hq := UpperHalfSpace.height_pos q
      rw [UpperHalfSpace.snd_coe, UpperHalfSpace.snd_coe]; positivity)

/-- Closed hyperbolic balls `{q : hyp3Dist p q ≤ R}` are compact in `ℍ³`. -/
theorem isCompact_hyp3Dist_le (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) (R : ℝ) :
    IsCompact {q : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) | hyp3Dist p q ≤ R} := by
  by_cases hR : R < 0
  · exact (show {q : Hyp3 | hyp3Dist p q ≤ R} = ∅ from eq_empty_of_forall_notMem fun q hq ↦
      not_lt.mpr hq (lt_of_lt_of_le hR (hyp3Dist_nonneg p q))) ▸ isCompact_empty
  push Not at hR
  set C := Real.cosh R; set hp := UpperHalfSpace.height p
  have hC1 : 1 ≤ C := Real.one_le_cosh R; have ht0 : 0 < hp := UpperHalfSpace.height_pos p
  let B : ℝ := ‖(p : Hyp3Prod).fst‖ + 2 * C * hp
  let box : Fin 3 → Set ℝ := ![Icc (-B) B, Icc (-B) B,
    Icc (Real.log (hp / (2 * C))) (Real.log (2 * C * hp))]
  let e3 : Hyp3 ≃ₜ (Fin 3 → ℝ) :=
    diffeomorphUpperHalfSpace3Euclidean3.toHomeomorph.trans
      (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  refine (e3.isCompact_preimage.mpr (isCompact_univ_pi (s := box) fun i ↦ by
    fin_cases i <;> exact isCompact_Icc)).of_isClosed_subset
      (isClosed_le (continuous_hyp3Dist_right p) continuous_const) fun q hqS ↦ ?_
  set hq := UpperHalfSpace.height q; have hqt : 0 < hq := UpperHalfSpace.height_pos q
  have hqC : -minkowskiForm (hyperboloid3Embed p) (hyperboloid3Embed q) ≤ C :=
    cosh_hyp3Dist p q ▸ Real.cosh_le_cosh.mpr (by
      rwa [abs_of_nonneg (hyp3Dist_nonneg p q), abs_of_nonneg hR])
  rw [neg_minkowskiForm_hyperboloid3Embed, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst,
    WithLp.sub_snd, UpperHalfSpace.snd_coe, UpperHalfSpace.snd_coe, Real.norm_eq_abs, sq_abs] at hqC
  have hnum : ‖(p : Hyp3Prod).fst - (q : Hyp3Prod).fst‖ ^ 2 + (hp - hq) ^ 2 ≤
      (C - 1) * (2 * hp * hq) := (div_le_iff₀ (by positivity)).mp (by linarith)
  have ht_quad : hq ^ 2 + hp ^ 2 ≤ 2 * C * hp * hq := by
    nlinarith [sq_nonneg ‖(p : Hyp3Prod).fst - (q : Hyp3Prod).fst‖]
  have hqfst : ‖(q : Hyp3Prod).fst‖ ≤ B := by
    have hsq : ‖(q : Hyp3Prod).fst - (p : Hyp3Prod).fst‖ ^ 2 ≤ (2 * C * hp) ^ 2 := by
      rw [norm_sub_rev]; nlinarith [sq_nonneg (hp - hq)]
    have hdiff : ‖(q : Hyp3Prod).fst - (p : Hyp3Prod).fst‖ ≤ 2 * C * hp := by
      nlinarith [norm_nonneg ((q : Hyp3Prod).fst - (p : Hyp3Prod).fst),
        show 0 < 2 * C * hp by positivity]
    linarith [sub_add_cancel ((q : Hyp3Prod).fst) (p : Hyp3Prod).fst ▸
      norm_add_le ((q : Hyp3Prod).fst - (p : Hyp3Prod).fst) (p : Hyp3Prod).fst]
  intro i _; fin_cases i
  · exact abs_le.mp <| le_trans (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q : Hyp3Prod).fst 0) hqfst
  · exact abs_le.mp <| le_trans (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q : Hyp3Prod).fst 1) hqfst
  · exact ⟨Real.log_le_log (by positivity)
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg hq])),
      Real.log_le_log hqt (by nlinarith [sq_nonneg hp])⟩

end MinkowskiHyperboloidModel

/-! ### 3. Cartan Fixed-Point and Torsion-Freeness Theorems -/

section CartanFixedPoint

/-- **Cartan's Fixed-Point Theorem on `ℍ³`**: every finite-order Riemannian isometry
`g : Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space` fixes a point in
`UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`. -/
theorem exists_fixedPoint_of_pow_eq_one_hyperbolic
    (g : Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space)
    {n : ℕ} (hn : n ≠ 0) (hpow : g ^ n = 1) :
    ∃ p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)), g p = p := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let f : ℕ → Fin 4 → ℝ := fun k ↦ hyperboloid3Embed ((g ^ k) (hyperboloid3RefPt 0))
  let W : Fin 4 → ℝ := ∑ k ∈ Finset.range n, f k
  have hLW : lorentzLinearOfIsom g W = W := by
    have hshift : ∑ k ∈ Finset.range n, f (k + 1) = W := funext fun i ↦ by
      have h1i := congrFun (Finset.sum_range_succ' f n) i
      have h2i := congrFun (Finset.sum_range_succ f n) i
      simp only [W, Finset.sum_apply, Pi.add_apply, show f n = f 0 by simp [f, hpow]] at h1i h2i ⊢
      linarith
    dsimp only [W]; rw [map_sum]; convert hshift using 2 with k
    rw [lorentzLinearOfIsom_embed, ← RiemannianIsometry.mul_apply, ← pow_succ']
  have hsumL (s : Finset ℕ) (v : Fin 4 → ℝ) :
      minkowskiForm (∑ k ∈ s, f k) v = ∑ k ∈ s, minkowskiForm (f k) v := by
    simp only [minkowskiForm_apply, Finset.sum_apply, Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have hWW : minkowskiForm W W ≤ -1 := by
    have hle : minkowskiForm W W ≤ ∑ _ ∈ Finset.range n, ∑ _ ∈ Finset.range n, (-1 : ℝ) := by
      dsimp only [W]; rw [hsumL]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [minkowskiForm_comm, hsumL]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [minkowskiForm_comm]; linarith [one_le_neg_minkowskiForm_hyperboloid3Embed
        ((g ^ j) (hyperboloid3RefPt 0)) ((g ^ k) (hyperboloid3RefPt 0))]
    simp at hle; nlinarith
  have hW3 : 0 < W 3 := by
    have hge : ∑ _ ∈ Finset.range n, (1 : ℝ) ≤ W 3 := by
      dsimp only [W]; rw [Finset.sum_apply]
      exact Finset.sum_le_sum fun k _ ↦ hyperboloid3Embed_three_ge_one _
    simp at hge; linarith
  let s : ℝ := Real.sqrt (-minkowskiForm W W)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  let c : Fin 4 → ℝ := s⁻¹ • W
  have hc_norm : minkowskiForm c c = -1 := by
    rw [minkowskiForm_smul_left, minkowskiForm_smul_right,
      show s⁻¹ * (s⁻¹ * minkowskiForm W W) = -(s⁻¹ * s) * (s⁻¹ * s) by
        linear_combination s⁻¹ * s⁻¹ * Real.mul_self_sqrt (by linarith : 0 ≤ -minkowskiForm W W)]
    field_simp [hs_pos.ne']
  have hgp : hyperboloid3Embed (g (hyperboloid3Inv c)) = hyperboloid3Embed (hyperboloid3Inv c) := by
    rw [← lorentzLinearOfIsom_embed,
      hyperboloid3Embed_hyperboloid3Inv hc_norm (mul_pos (inv_pos.mpr hs_pos) hW3), map_smul, hLW]
  exact ⟨hyperboloid3Inv c, by
    simpa only [hyperboloid3Inv_hyperboloid3Embed] using congrArg hyperboloid3Inv hgp⟩

/-- Any subgroup of `Isom(ℍ³)` acting freely on `ℍ³` is torsion-free (`IsMulTorsionFree`). -/
theorem isMulTorsionFree_of_isCancelSMul_hyperbolic
    (Γ : Subgroup (Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space))
    [IsCancelSMul Γ ModelGeometry.hyperbolic.Space] : IsMulTorsionFree Γ where
  eq_of_pow_eq_pow_of_commute {n} hn a b hab hpow := by
    obtain ⟨p, hp⟩ := exists_fixedPoint_of_pow_eq_one_hyperbolic ((a * b⁻¹ : Γ) : Hyp3Isom) hn (by
      rw [← Subgroup.coe_pow, hab.inv_right.mul_pow, inv_pow, hpow, mul_inv_cancel,
        Subgroup.coe_one])
    exact mul_inv_eq_one.mp (IsCancelSMul.right_cancel (a * b⁻¹) 1 p
      (by rw [Subgroup.smul_def, RiemannianIsometry.smul_def, hp, one_smul]))

/-- Every space admitting a hyperbolic geometric structure has torsion-free fundamental group
`IsMulTorsionFree (FundamentalGroup M x₀)` at every basepoint `x₀ : M`. -/
theorem isMulTorsionFree_of_hasGeometricStructure_hyperbolic
    {M : Type*} [TopologicalSpace M] (h : HasGeometricStructure M .hyperbolic) (x₀ : M) :
    IsMulTorsionFree (FundamentalGroup M x₀) := by
  obtain ⟨Γ, _, p, hp⟩ := hasGeometricStructure_iff_exists_isQuotientCoveringMap.mp h
  have := hp.isCancelSMul; obtain ⟨e, he⟩ := hp.surjective x₀
  let ψ : FundamentalGroup M x₀ ≃* Γ :=
    (hp.fundamentalGroupEquiv (⟨e, he⟩ : p ⁻¹' {x₀})).trans (MulEquiv.inv' Γ).symm
  exact ⟨fun {n} hn a b hab hpow ↦ ψ.injective <|
    (isMulTorsionFree_of_isCancelSMul_hyperbolic Γ).eq_of_pow_eq_pow_of_commute
      hn (hab.map ψ) (by rw [← map_pow, ← map_pow, hpow])⟩

end CartanFixedPoint

/-! ### 4. Geodesic Axes, Preissmann's Theorem, and Atoroidality -/

section PreissmannAndAtoroidality

private def hypGeod (e₀ e₁ : Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  Real.cosh s • e₀ + Real.sinh s • e₁

private lemma minkowskiForm_hypGeod {e₀ e₁ : Fin 4 → ℝ}
    (he₀ : minkowskiForm e₀ e₀ = -1) (he₀₁ : minkowskiForm e₀ e₁ = 0)
    (he₁ : minkowskiForm e₁ e₁ = 1) (s t : ℝ) :
    -minkowskiForm (hypGeod e₀ e₁ s) (hypGeod e₀ e₁ t) = Real.cosh (s - t) := by
  rw [hypGeod, hypGeod, minkowskiForm_linComb, minkowskiForm_comm e₁ e₀, he₀, he₀₁, he₁,
    Real.cosh_sub]; ring

private lemma hypGeod_three_pos {e₀ e₁ : Fin 4 → ℝ}
    (he₀ : minkowskiForm e₀ e₀ = -1) (he₀3 : 0 < e₀ 3)
    (he₀₁ : minkowskiForm e₀ e₁ = 0) (he₁ : minkowskiForm e₁ e₁ = 1) (s : ℝ) :
    0 < hypGeod e₀ e₁ s 3 := by
  have hge := lagrange_orth_timelike he₀ he₀₁; rw [he₁] at hge
  have hc : Real.cosh s ^ 2 = 1 + Real.sinh s ^ 2 := by
    linear_combination Real.cosh_sq_sub_sinh_sq s
  have hlt : (Real.sinh s * e₁ 3) ^ 2 < (Real.cosh s * e₀ 3) ^ 2 := by
    nlinarith [sq_nonneg (Real.sinh s), sq_nonneg (e₁ 3)]
  simp only [hypGeod, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_pos (Real.cosh_pos s) he₀3]

private def hypGeodPt (p : Hyp3) (e₁ : Fin 4 → ℝ) (s : ℝ) : Hyp3 :=
  hyperboloid3Inv (hypGeod (hyperboloid3Embed p) e₁ s)

private lemma hypGeodPt_zero (p : Hyp3) (e₁ : Fin 4 → ℝ) : hypGeodPt p e₁ 0 = p := by
  simp [hypGeodPt, hypGeod]

private lemma hyperboloid3Embed_hypGeodPt {p : Hyp3} {e₁ : Fin 4 → ℝ}
    (he₀₁ : minkowskiForm (hyperboloid3Embed p) e₁ = 0) (he₁ : minkowskiForm e₁ e₁ = 1) (s : ℝ) :
    hyperboloid3Embed (hypGeodPt p e₁ s) = hypGeod (hyperboloid3Embed p) e₁ s :=
  hyperboloid3Embed_hyperboloid3Inv
    (by have h := minkowskiForm_hypGeod (minkowskiForm_hyperboloid3Embed_self p) he₀₁ he₁ s s
        simp at h; linarith)
    (hypGeod_three_pos (minkowskiForm_hyperboloid3Embed_self p)
      (hyperboloid3Embed_three_pos p) he₀₁ he₁ s)

private lemma hyp3Dist_hypGeodPt {p : Hyp3} {e₁ : Fin 4 → ℝ}
    (he₀₁ : minkowskiForm (hyperboloid3Embed p) e₁ = 0) (he₁ : minkowskiForm e₁ e₁ = 1)
    (s t : ℝ) : hyp3Dist (hypGeodPt p e₁ s) (hypGeodPt p e₁ t) = |s - t| := by
  rw [hyp3Dist, hyperboloid3Embed_hypGeodPt he₀₁ he₁, hyperboloid3Embed_hypGeodPt he₀₁ he₁,
    minkowskiForm_hypGeod (minkowskiForm_hyperboloid3Embed_self p) he₀₁ he₁,
    ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]

private lemma hyp3Dist_self_hypGeodPt {p : Hyp3} {e₁ : Fin 4 → ℝ}
    (he₀₁ : minkowskiForm (hyperboloid3Embed p) e₁ = 0) (he₁ : minkowskiForm e₁ e₁ = 1)
    (s : ℝ) : hyp3Dist p (hypGeodPt p e₁ s) = |s| := by
  simpa [hypGeodPt_zero] using hyp3Dist_hypGeodPt he₀₁ he₁ 0 s

private lemma lorentzLinear_hypGeod_of_two_pts {e₀ e₁ : Fin 4 → ℝ}
    (Lmap : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) {a b : ℝ} (hb : b ≠ 0)
    (h0 : Lmap e₀ = hypGeod e₀ e₁ a) (hb_eq : Lmap (hypGeod e₀ e₁ b) = hypGeod e₀ e₁ (a + b)) :
    Lmap e₁ = Real.sinh a • e₀ + Real.cosh a • e₁ ∧
      ∀ s : ℝ, Lmap (hypGeod e₀ e₁ s) = hypGeod e₀ e₁ (s + a) := by
  have he1 : Lmap e₁ = Real.sinh a • e₀ + Real.cosh a • e₁ := funext fun i ↦ by
    have hi := congrFun hb_eq i
    simp only [hypGeod, map_add, map_smul, h0, Real.cosh_add, Real.sinh_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact mul_left_cancel₀ (Real.sinh_eq_zero.not.mpr hb) (by linarith)
  refine ⟨he1, fun s ↦ funext fun i ↦ ?_⟩
  simp only [hypGeod, map_add, map_smul, h0, he1, Real.cosh_add, Real.sinh_add,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma eq_hypGeod_arsinh_of_min_cosh {e₀ e₁ w : Fin 4 → ℝ}
    {Lmap : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} {L : ℝ} (hL : 0 < L)
    (he₀ : minkowskiForm e₀ e₀ = -1) (he₀3 : 0 < e₀ 3)
    (he₀₁ : minkowskiForm e₀ e₁ = 0) (he₁ : minkowskiForm e₁ e₁ = 1)
    (hform : ∀ u v : Fin 4 → ℝ, minkowskiForm (Lmap u) (Lmap v) = minkowskiForm u v)
    (hLe₀ : Lmap e₀ = hypGeod e₀ e₁ L) (hLe₁ : Lmap e₁ = Real.sinh L • e₀ + Real.cosh L • e₁)
    (hw : minkowskiForm w w = -1) (hw3 : 0 < w 3) (hmin : -minkowskiForm w (Lmap w) = Real.cosh L) :
    w = hypGeod e₀ e₁ (Real.arsinh (minkowskiForm w e₁)) := by
  let α := -minkowskiForm w e₀; let β := minkowskiForm w e₁; let wp := w - α • e₀ - β • e₁
  have hw_dec : w = α • e₀ + β • e₁ + wp := funext fun i ↦ by simp [wp]
  have hp0 : minkowskiForm e₀ wp = 0 := by
    simp only [wp, sub_eq_add_neg, ← neg_smul, minkowskiForm_add_right, minkowskiForm_smul_right,
      minkowskiForm_comm e₀ w, he₀, he₀₁, α]; ring
  have hp1 : minkowskiForm e₁ wp = 0 := by
    simp only [wp, sub_eq_add_neg, ← neg_smul, minkowskiForm_add_right, minkowskiForm_smul_right,
      minkowskiForm_comm e₁ w, minkowskiForm_comm e₁ e₀, he₀₁, he₁, β]; ring
  have hnorm_rel : α ^ 2 - β ^ 2 = 1 + minkowskiForm wp wp := by
    have h1 := hw; conv_lhs at h1 => rw [hw_dec]
    simp only [minkowskiForm_add_left, minkowskiForm_add_right, minkowskiForm_smul_left,
      minkowskiForm_smul_right, minkowskiForm_comm wp e₀, minkowskiForm_comm wp e₁,
      minkowskiForm_comm e₁ e₀, he₀, he₀₁, he₁, hp0, hp1] at h1; linarith
  have hLp (c₁ c₂ : ℝ) (v : Fin 4 → ℝ) (hpre : Lmap (c₁ • e₀ + c₂ • e₁) = v) :
      minkowskiForm v (Lmap wp) = 0 := by
    rw [← hpre, hform, minkowskiForm_add_left, minkowskiForm_smul_left, minkowskiForm_smul_left,
      hp0, hp1]; ring
  have hLp0 := hLp (Real.cosh L) (-Real.sinh L) e₀ <| funext fun i ↦ by
    simp only [map_add, map_smul, hLe₀, hLe₁, hypGeod, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e₀ i * Real.cosh_sq_sub_sinh_sq L
  have hLp1 := hLp (-Real.sinh L) (Real.cosh L) e₁ <| funext fun i ↦ by
    simp only [map_add, map_smul, hLe₀, hLe₁, hypGeod, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e₁ i * Real.cosh_sq_sub_sinh_sq L
  have hwp_le : minkowskiForm wp (Lmap wp) ≤ minkowskiForm wp wp := by
    have hd := minkowskiForm_nonneg_of_orth_timelike he₀ (z := (1 : ℝ) • wp + (-1 : ℝ) • Lmap wp)
      (by rw [minkowskiForm_add_right, minkowskiForm_smul_right, minkowskiForm_smul_right,
        hp0, hLp0]; ring)
    rw [minkowskiForm_linComb, hform, minkowskiForm_comm (Lmap wp) wp] at hd; linarith
  have hexp : -minkowskiForm w (Lmap w) =
      (α ^ 2 - β ^ 2) * Real.cosh L - minkowskiForm wp (Lmap wp) := by
    conv_lhs => rw [hw_dec]
    simp only [map_add, map_smul, hLe₀, hLe₁, hypGeod, minkowskiForm_add_left,
      minkowskiForm_add_right, minkowskiForm_smul_left, minkowskiForm_smul_right,
      minkowskiForm_comm wp e₀, minkowskiForm_comm wp e₁, minkowskiForm_comm e₁ e₀,
      he₀, he₀₁, he₁, hp0, hp1, hLp0, hLp1]; ring
  have hwp0 : wp = 0 := eq_zero_of_minkowskiForm_eq_zero_of_orth_timelike he₀ hp0 (by
    nlinarith [hmin, hexp, hnorm_rel, hwp_le, minkowskiForm_nonneg_of_orth_timelike he₀ hp0,
      Real.cosh_zero ▸ Real.cosh_lt_cosh.mpr (by simpa [abs_of_pos hL] using hL : |0| < |L|)])
  have hα_ge : 1 ≤ α := by
    dsimp only [α]
    rw [← hyperboloid3Embed_hyperboloid3Inv hw hw3, ← hyperboloid3Embed_hyperboloid3Inv he₀ he₀3]
    exact one_le_neg_minkowskiForm_hyperboloid3Embed _ _
  have hα_eq : α = Real.cosh (Real.arsinh β) := by
    rw [Real.cosh_arsinh, ← Real.sqrt_sq (by linarith : 0 ≤ α)]; congr 1
    rw [hwp0] at hnorm_rel; norm_num [minkowskiForm_apply] at hnorm_rel; linarith
  conv_lhs => rw [hw_dec, hwp0, add_zero]
  simp [hypGeod, hα_eq, Real.sinh_arsinh, β]

private lemma exists_geodesic_axis_of_min_displacement (g : Hyp3Isom)
    {pmin : Hyp3} {L : ℝ} (hL : 0 < L) (hmin_eq : hyp3Dist pmin (g pmin) = L)
    (hmin_le : ∀ p : Hyp3, L ≤ hyp3Dist p (g p)) :
    ∃ e₁ : Fin 4 → ℝ,
      minkowskiForm (hyperboloid3Embed pmin) e₁ = 0 ∧ minkowskiForm e₁ e₁ = 1 ∧
      lorentzLinearOfIsom g e₁ = Real.sinh L • hyperboloid3Embed pmin + Real.cosh L • e₁ ∧
      ∀ s : ℝ, lorentzLinearOfIsom g (hypGeod (hyperboloid3Embed pmin) e₁ s) =
        hypGeod (hyperboloid3Embed pmin) e₁ (s + L) := by
  set e₀ := hyperboloid3Embed pmin
  have he₀ : minkowskiForm e₀ e₀ = -1 := minkowskiForm_hyperboloid3Embed_self pmin
  have hLe0 : lorentzLinearOfIsom g e₀ = hyperboloid3Embed (g pmin) :=
    lorentzLinearOfIsom_embed g pmin
  have hcoshL : -minkowskiForm e₀ (lorentzLinearOfIsom g e₀) = Real.cosh L := by
    rw [hLe0, ← cosh_hyp3Dist, hmin_eq]
  have hsh_ne : Real.sinh L ≠ 0 := (Real.sinh_pos_iff.mpr hL).ne'
  let e₁ : Fin 4 → ℝ := (Real.sinh L)⁻¹ • (lorentzLinearOfIsom g e₀ - Real.cosh L • e₀)
  have he₀₁ : minkowskiForm e₀ e₁ = 0 := by
    simp only [e₁, sub_eq_add_neg, ← neg_smul, minkowskiForm_smul_right, minkowskiForm_add_right,
      he₀]; linear_combination -(Real.sinh L)⁻¹ * hcoshL
  have he₁ : minkowskiForm e₁ e₁ = 1 := by
    have h1 : e₁ = (Real.sinh L)⁻¹ • lorentzLinearOfIsom g e₀ +
        (-(Real.sinh L)⁻¹ * Real.cosh L) • e₀ := funext fun i ↦ by
      simp only [e₁, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [h1, minkowskiForm_linComb, minkowskiForm_comm (lorentzLinearOfIsom g e₀) e₀,
      minkowskiForm_lorentzLinearOfIsom, he₀,
      show minkowskiForm e₀ (lorentzLinearOfIsom g e₀) = -Real.cosh L by linarith]
    field_simp [hsh_ne]; linear_combination Real.cosh_sq_sub_sinh_sq L
  have hLe0_geod : lorentzLinearOfIsom g e₀ = hypGeod e₀ e₁ L := funext fun i ↦ by
    simp only [hypGeod, e₁, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hsh_ne]; ring
  let m' : Hyp3 := hypGeodPt pmin e₁ (L / 2)
  have hg_pt : g pmin = hypGeodPt pmin e₁ L := by
    rw [hypGeodPt, ← hLe0_geod, hLe0, hyperboloid3Inv_hyperboloid3Embed]
  have hd_mid : hyp3Dist m' (g m') = L := le_antisymm (by
    have htri := hyp3Dist_triangle m' (g pmin) (g m')
    rw [hyp3Dist_isom, hg_pt, hyp3Dist_self_hypGeodPt he₀₁ he₁,
      hyp3Dist_hypGeodPt he₀₁ he₁, show L / 2 - L = -(L / 2) by ring, abs_neg,
      abs_of_pos (half_pos hL)] at htri
    linarith) (hmin_le m')
  have hmid : lorentzLinearOfIsom g (hypGeod e₀ e₁ (L / 2)) = hypGeod e₀ e₁ (L + L / 2) := by
    have hlin : hypGeod e₀ e₁ (L + L / 2) =
        (2 * Real.cosh (L / 2)) • hypGeod e₀ e₁ L + (-1 : ℝ) • hypGeod e₀ e₁ (L / 2) :=
      funext fun i ↦ by
        simp only [hypGeod, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.cosh_add, Real.sinh_add]
        have hc := Real.cosh_sub L (L / 2); rw [show L - L / 2 = L / 2 by ring] at hc
        have hs := Real.sinh_sub L (L / 2); rw [show L - L / 2 = L / 2 by ring] at hs
        linear_combination e₀ i * hc + e₁ i * hs
    have hLm : lorentzLinearOfIsom g (hypGeod e₀ e₁ (L / 2)) = hyperboloid3Embed (g m') := by
      rw [← hyperboloid3Embed_hypGeodPt he₀₁ he₁ (L / 2), lorentzLinearOfIsom_embed]
    have h1 : -minkowskiForm (lorentzLinearOfIsom g (hypGeod e₀ e₁ (L / 2)))
        (hypGeod e₀ e₁ (L + L / 2)) = 1 := by
      rw [hlin, minkowskiForm_add_right, minkowskiForm_smul_right, minkowskiForm_smul_right,
        ← hLe0_geod, minkowskiForm_lorentzLinearOfIsom,
        minkowskiForm_comm (lorentzLinearOfIsom g (hypGeod e₀ e₁ (L / 2)))]
      have hc0 : -minkowskiForm (hypGeod e₀ e₁ (L / 2)) e₀ = Real.cosh (L / 2) := by
        simpa [hypGeod] using minkowskiForm_hypGeod he₀ he₀₁ he₁ (L / 2) 0
      have hcmid : -minkowskiForm (hypGeod e₀ e₁ (L / 2))
          (lorentzLinearOfIsom g (hypGeod e₀ e₁ (L / 2))) = Real.cosh L := by
        rw [hLm, ← hyperboloid3Embed_hypGeodPt he₀₁ he₁ (L / 2), ← cosh_hyp3Dist, hd_mid]
      have hc2 : Real.cosh L = 2 * Real.cosh (L / 2) ^ 2 - 1 := by
        conv_lhs => rw [show L = 2 * (L / 2) by ring, Real.cosh_two_mul]
        linear_combination -Real.cosh_sq_sub_sinh_sq (L / 2)
      linear_combination 2 * Real.cosh (L / 2) * hc0 - hcmid - hc2
    rw [hLm, ← hyperboloid3Embed_hypGeodPt he₀₁ he₁ (L + L / 2)] at h1 ⊢
    rw [(neg_minkowskiForm_hyperboloid3Embed_eq_one_iff _ _).mp h1]
  exact ⟨e₁, he₀₁, he₁, lorentzLinear_hypGeod_of_two_pts (lorentzLinearOfIsom g) (by positivity)
    hLe0_geod hmid⟩

private lemma exists_min_displacement_pos_of_quotientCovering {M : Type*} [TopologicalSpace M]
    [CompactSpace M] (Γ : Subgroup Hyp3Isom) [ProperlyDiscontinuousSMul Γ Hyp3]
    {q : Hyp3 → M} (hq : IsQuotientCoveringMap q Γ) {γ : Γ} (hγ : γ ≠ 1) :
    ∃ (pmin : Hyp3) (L : ℝ), 0 < L ∧ hyp3Dist pmin (γ • pmin) = L ∧
      ∀ p : Hyp3, L ≤ hyp3Dist p (γ • p) := by
  have := hq.isCancelSMul
  have : FirstCountableTopology Hyp3 :=
    diffeomorphUpperHalfSpace3Euclidean3.toHomeomorph.isInducing.firstCountableTopology
  have hiso (g : Γ) (a b : Hyp3) : hyp3Dist (g • a) (g • b) = hyp3Dist a b :=
    hyp3Dist_isom (g : Hyp3Isom) a b
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun c : Hyp3 ↦ q '' {x : Hyp3 | hyp3Dist c x < 1})
    (fun c ↦ hq.isCoveringMap.isOpenMap _
      (isOpen_lt (continuous_hyp3Dist_right c) continuous_const))
    fun y _ ↦ by obtain ⟨c, rfl⟩ := hq.surjective y; exact mem_iUnion.mpr ⟨c, c, by simp, rfl⟩
  let p₀ : Hyp3 := hyperboloid3RefPt 0
  let R₀ : ℝ := 1 + ∑ c ∈ s, hyp3Dist c p₀
  have hsurj (x : Hyp3) : ∃ h : Γ, hyp3Dist p₀ (h • x) ≤ R₀ := by
    obtain ⟨c, hcs, z, hz, hzx⟩ := by simpa [mem_iUnion, mem_image] using hs (mem_univ (q x))
    obtain ⟨h, hh⟩ := hq.apply_eq_iff_mem_orbit.mp hzx
    have hc_le : hyp3Dist c p₀ ≤ ∑ i ∈ s, hyp3Dist i p₀ :=
      Finset.single_le_sum (f := fun i ↦ hyp3Dist i p₀)
        (fun _ _ ↦ hyp3Dist_nonneg _ _) hcs
    have hz' : hyp3Dist c (h • x) < 1 := by change h • x = z at hh; rwa [hh]
    have htri := hyp3Dist_triangle p₀ c (h • x); rw [hyp3Dist_comm p₀ c] at htri
    exact ⟨h, by linarith⟩
  let S : Set ℝ := range fun p : Hyp3 ↦ hyp3Dist p (γ • p)
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨p, rfl⟩; exact hyp3Dist_nonneg _ _⟩
  let L : ℝ := sInf S
  have hL_le (p : Hyp3) : L ≤ hyp3Dist p (γ • p) := csInf_le hS_bdd ⟨p, rfl⟩
  choose xn hxn using (fun n : ℕ ↦ by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (⟨_, p₀, rfl⟩ : S.Nonempty)
      (lt_add_of_pos_right L (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨x, hx⟩ : ∀ n : ℕ, ∃ x : Hyp3, hyp3Dist x (γ • x) < L + 1 / ((n : ℝ) + 1))
  choose hn hyn using fun n ↦ hsurj (xn n)
  let yn : ℕ → Hyp3 := fun n ↦ hn n • xn n; let γn : ℕ → Γ := fun n ↦ hn n * γ * (hn n)⁻¹
  have hK := isCompact_hyp3Dist_le p₀ R₀
  have hK' := isCompact_hyp3Dist_le p₀ (R₀ + L + 1)
  obtain ⟨y_star, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hyn
  have hγn_mem (n : ℕ) : hyp3Dist p₀ (γn n • yn n) ≤ R₀ + L + 1 := by
    rw [show γn n • yn n = hn n • (γ • xn n) by simp [γn, yn, mul_smul]]
    have hd2 : hyp3Dist (hn n • xn n) (hn n • (γ • xn n)) < L + 1 := by
      rw [hiso]; linarith [hxn n, div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
        (by positivity)]
    linarith [hyp3Dist_triangle p₀ (hn n • xn n) (hn n • (γ • xn n)), hyn n]
  let F : Set Γ := {g : Γ | ((fun x : Hyp3 ↦ g • x) '' {x : Hyp3 | hyp3Dist p₀ x ≤ R₀} ∩
    {x : Hyp3 | hyp3Dist p₀ x ≤ R₀ + L + 1}).Nonempty}
  have : Finite F := ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hK'
  obtain ⟨⟨g₀, _⟩, hinf⟩ := Finite.exists_infinite_fiber fun k : ℕ ↦
    (⟨γn (φ k), γn (φ k) • yn (φ k), ⟨yn (φ k), hyn (φ k), rfl⟩, hγn_mem (φ k)⟩ : F)
  obtain ⟨k₀, hk₀⟩ := hinf.nonempty
  have hg₀_eq : g₀ = γn (φ k₀) := (Subtype.ext_iff.mp hk₀).symm
  have hlim_dist : Tendsto (fun k : ℕ ↦ hyp3Dist y_star (yn (φ k))) atTop (nhds 0) := by
    have h := ((continuous_hyp3Dist_right y_star).tendsto y_star).comp hlim
    rwa [hyp3Dist_self] at h
  have hdist_le : hyp3Dist y_star (g₀ • y_star) ≤ L := le_of_forall_pos_lt_add fun ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hlim_dist.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 / ε)
    obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt (max N₁ N₂)
    have hd_lim := hN₁ k (le_trans (le_max_left _ _) hk_gt.le)
    have hφk : (N₂ : ℝ) < φ k := by
      exact_mod_cast lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hk_gt) (hφ.id_le k)
    have h1n : 1 / ((φ k : ℝ) + 1) < ε / 3 :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hε).mp hN₂])
    have hd_yk : hyp3Dist (yn (φ k)) (g₀ • yn (φ k)) < L + ε / 3 := by
      have hg0k : g₀ = γn (φ k) := (Subtype.ext_iff.mp hk_mem).symm
      rw [hg0k, show γn (φ k) • yn (φ k) = hn (φ k) • (γ • xn (φ k)) by simp [γn, yn, mul_smul]]
      dsimp only [yn]; rw [hiso]; linarith [hxn (φ k)]
    have hd_gy : hyp3Dist (g₀ • yn (φ k)) (g₀ • y_star) < ε / 3 := by
      rwa [hiso, hyp3Dist_comm]
    linarith [hyp3Dist_triangle y_star (yn (φ k)) (g₀ • y_star),
      hyp3Dist_triangle (yn (φ k)) (g₀ • yn (φ k)) (g₀ • y_star)]
  let pmin : Hyp3 := (hn (φ k₀))⁻¹ • y_star
  have hx_eq : hyp3Dist pmin (γ • pmin) = hyp3Dist y_star (g₀ • y_star) := by
    rw [← show hn (φ k₀) • (γ • pmin) = g₀ • y_star by simp [pmin, hg₀_eq, γn, mul_smul],
      ← show hn (φ k₀) • pmin = y_star by simp [pmin], hiso]
  have h_eq : hyp3Dist pmin (γ • pmin) = L := le_antisymm (hx_eq ▸ hdist_le) (hL_le pmin)
  refine ⟨pmin, L, lt_of_le_of_ne (h_eq ▸ hyp3Dist_nonneg _ _) fun h0 ↦ hγ <|
    IsCancelSMul.right_cancel γ 1 pmin
      (by rw [one_smul]; exact ((hyp3Dist_eq_zero_iff _ _).mp (h_eq.trans h0.symm)).symm),
    h_eq, hL_le⟩

private lemma mulEquiv_int_of_discrete_translation {G : Type*} [Group G]
    (τ : G → ℝ) (h1 : τ 1 = 0) (hmul : ∀ a b : G, τ (a * b) = τ a + τ b)
    (hinj : Function.Injective τ) {g_pos : G} {L : ℝ} (hL : 0 < L) (hg : τ g_pos = L)
    (hfin : {g : G | |τ g| ≤ L}.Finite) : Nonempty (G ≃* Multiplicative ℤ) := by
  classical
  have hinv (a : G) : τ a⁻¹ = -τ a := by
    have h := hmul a a⁻¹; rw [mul_inv_cancel, h1] at h; linarith
  have hpow (a : G) (n : ℤ) : τ (a ^ n) = (n : ℝ) * τ a := by
    induction n using Int.induction_on with
    | zero => simp [h1]
    | succ k ih => rw [zpow_add_one, hmul, ih]; push_cast; ring
    | pred k ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, hmul, ih, hinv]; push_cast; ring
  have hS_fin : {g : G | 0 < τ g ∧ τ g ≤ L}.Finite := hfin.subset fun g hg ↦ by
    rw [Set.mem_ofPred_eq, abs_of_pos hg.1]; exact hg.2
  obtain ⟨g₀, hg₀_mem, hg₀_min⟩ := hS_fin.toFinset.exists_min_image τ
    ⟨g_pos, hS_fin.mem_toFinset.mpr ⟨hg ▸ hL, hg.le⟩⟩
  obtain ⟨hτ₀_pos, hτ₀_le⟩ := hS_fin.mem_toFinset.mp hg₀_mem
  have hsurj (g : G) : g = g₀ ^ ⌊τ g / τ g₀⌋ := by
    let r : G := g * (g₀ ^ ⌊τ g / τ g₀⌋)⁻¹
    have hτr : τ r = τ g - (⌊τ g / τ g₀⌋ : ℝ) * τ g₀ := by rw [hmul, hinv, hpow]; ring
    have hr_nn : 0 ≤ τ r := by linarith [(le_div_iff₀ hτ₀_pos).mp (Int.floor_le (τ g / τ g₀))]
    have hr_lt : τ r < τ g₀ := by
      linarith [(div_lt_iff₀ hτ₀_pos).mp (Int.lt_floor_add_one (τ g / τ g₀))]
    have hr0 : τ r = 0 := by_contra fun hne ↦ not_lt_of_ge (hg₀_min r (hS_fin.mem_toFinset.mpr
      ⟨lt_of_le_of_ne hr_nn (Ne.symm hne), le_trans hr_lt.le hτ₀_le⟩)) hr_lt
    exact eq_of_mul_inv_eq_one (hinj (hr0.trans h1.symm))
  exact ⟨MulEquiv.symm
    { toFun := fun n ↦ g₀ ^ Multiplicative.toAdd n
      invFun := fun g ↦ Multiplicative.ofAdd ⌊τ g / τ g₀⌋
      left_inv := fun n ↦ by
        dsimp only; rw [hpow, mul_div_cancel_right₀ _ hτ₀_pos.ne', Int.floor_intCast, ofAdd_toAdd]
      right_inv := fun g ↦ (hsurj g).symm
      map_mul' := fun x y ↦ by rw [toAdd_mul, zpow_add] }⟩

private lemma centralizer_mulEquiv_int_of_quotientCovering {M : Type*} [TopologicalSpace M]
    [CompactSpace M] (Γ : Subgroup Hyp3Isom) [ProperlyDiscontinuousSMul Γ Hyp3]
    {q : Hyp3 → M} (hq : IsQuotientCoveringMap q Γ) {γ : Γ} (hγ : γ ≠ 1) :
    Nonempty (Subgroup.centralizer ({γ} : Set Γ) ≃* Multiplicative ℤ) := by
  have := hq.isCancelSMul
  obtain ⟨pmin, L, hL, hmin_eq, hmin_le⟩ :=
    exists_min_displacement_pos_of_quotientCovering Γ hq hγ
  obtain ⟨e₁, he₀₁, he₁, hLe₁, haxis_γ⟩ :=
    exists_geodesic_axis_of_min_displacement (γ : Hyp3Isom) hL hmin_eq hmin_le
  set e₀ := hyperboloid3Embed pmin
  have he₀ : minkowskiForm e₀ e₀ = -1 := minkowskiForm_hyperboloid3Embed_self pmin
  have he₀3 : 0 < e₀ 3 := hyperboloid3Embed_three_pos pmin
  let τ : Subgroup.centralizer ({γ} : Set Γ) → ℝ := fun η ↦
    Real.arsinh (minkowskiForm (lorentzLinearOfIsom (η.1 : Hyp3Isom) e₀) e₁)
  have haxis (η : Subgroup.centralizer ({γ} : Set Γ)) (s : ℝ) :
      lorentzLinearOfIsom (η.1 : Hyp3Isom) (hypGeod e₀ e₁ s) = hypGeod e₀ e₁ (s + τ η) := by
    have hcomm : γ * η.1 = η.1 * γ := Subgroup.mem_centralizer_iff.mp η.2 γ rfl
    have hLη : lorentzLinearOfIsom (η.1 : Hyp3Isom) e₀ = hyperboloid3Embed (η.1 • pmin) :=
      lorentzLinearOfIsom_embed _ _
    have hmin_η : -minkowskiForm (lorentzLinearOfIsom (η.1 : Hyp3Isom) e₀)
        (lorentzLinearOfIsom (γ : Hyp3Isom) (lorentzLinearOfIsom (η.1 : Hyp3Isom) e₀)) =
        Real.cosh L := by
      have hLγη : lorentzLinearOfIsom (γ : Hyp3Isom) (lorentzLinearOfIsom (η.1 : Hyp3Isom) e₀) =
          hyperboloid3Embed ((γ * η.1) • pmin) := by
        rw [← LinearMap.comp_apply, ← lorentzLinearOfIsom_mul, ← Subgroup.coe_mul,
          lorentzLinearOfIsom_embed]; rfl
      rw [hLγη, hLη, ← cosh_hyp3Dist, hcomm, mul_smul, Subgroup.smul_def, Subgroup.smul_def,
        RiemannianIsometry.smul_def, RiemannianIsometry.smul_def, hyp3Dist_isom, hmin_eq]
    have h0 : lorentzLinearOfIsom (η.1 : Hyp3Isom) e₀ = hypGeod e₀ e₁ (τ η) :=
      eq_hypGeod_arsinh_of_min_cosh hL he₀ he₀3 he₀₁ he₁
        (minkowskiForm_lorentzLinearOfIsom (γ : Hyp3Isom))
        (by simpa [hypGeod] using haxis_γ 0) hLe₁
        (hLη ▸ minkowskiForm_hyperboloid3Embed_self _)
        (hLη ▸ hyperboloid3Embed_three_pos _) hmin_η
    have hL_eq : lorentzLinearOfIsom (η.1 : Hyp3Isom) (hypGeod e₀ e₁ L) =
        hypGeod e₀ e₁ (τ η + L) := by
      rw [show hypGeod e₀ e₁ L = lorentzLinearOfIsom (γ : Hyp3Isom) e₀ by
        simpa [hypGeod] using (haxis_γ 0).symm,
        ← LinearMap.comp_apply, ← lorentzLinearOfIsom_mul, ← Subgroup.coe_mul, ← hcomm,
        Subgroup.coe_mul, lorentzLinearOfIsom_mul, LinearMap.comp_apply, h0, haxis_γ]
    exact (lorentzLinear_hypGeod_of_two_pts _ hL.ne' h0 hL_eq).2 s
  have hgeod_inj : Function.Injective (hypGeod e₀ e₁) := fun s₁ s₂ hs ↦ Real.sinh_injective <| by
    simpa only [hypGeod, minkowskiForm_add_left, minkowskiForm_smul_left, he₀₁, he₁,
      mul_zero, zero_add, mul_one] using congrArg (fun v ↦ minkowskiForm v e₁) hs
  have hτ_mul (η₁ η₂ : Subgroup.centralizer ({γ} : Set Γ)) : τ (η₁ * η₂) = τ η₁ + τ η₂ := by
    have h := haxis (η₁ * η₂) 0
    rw [Subgroup.coe_mul, Subgroup.coe_mul, lorentzLinearOfIsom_mul, LinearMap.comp_apply,
      haxis η₂ 0, haxis η₁ (0 + τ η₂)] at h
    linarith [hgeod_inj h]
  have hτ_one : τ 1 = 0 := by have h := hτ_mul 1 1; rw [one_mul] at h; linarith
  have hη_pt (η : Subgroup.centralizer ({γ} : Set Γ)) : η.1 • pmin = hypGeodPt pmin e₁ (τ η) := by
    have h0 := haxis η 0
    simp only [hypGeod, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
      add_zero, zero_add] at h0
    rw [lorentzLinearOfIsom_embed] at h0
    have hi := congrArg hyperboloid3Inv h0
    rwa [hyperboloid3Inv_hyperboloid3Embed] at hi
  have hτ_inj : Function.Injective τ := fun η₁ η₂ h ↦ by
    have hδ0 : τ (η₁ * η₂⁻¹) = 0 := by
      have h1 := hτ_mul (η₁ * η₂⁻¹) η₂; rw [inv_mul_cancel_right, h] at h1; linarith
    exact mul_inv_eq_one.mp <| Subtype.ext <| IsCancelSMul.right_cancel (η₁ * η₂⁻¹).1 1 pmin <| by
      rw [hη_pt, hδ0, hypGeodPt_zero, one_smul]
  have hτγ : τ ⟨γ, Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
      rw [mem_singleton_iff.mp hg]⟩ = L := by
    linarith [hgeod_inj ((haxis ⟨γ, Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
      rw [mem_singleton_iff.mp hg]⟩ 0).symm.trans (haxis_γ 0))]
  have hfin_C : {η : Subgroup.centralizer ({γ} : Set Γ) | |τ η| ≤ L}.Finite :=
    ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
      (isCompact_singleton (x := pmin)) (isCompact_hyp3Dist_le pmin L)).preimage
      Subtype.coe_injective.injOn).subset fun η hη ↦ ⟨η.1 • pmin, ⟨pmin, rfl, rfl⟩, by
        rw [Set.mem_ofPred_eq, hη_pt, hyp3Dist_self_hypGeodPt he₀₁ he₁]; exact hη⟩
  exact mulEquiv_int_of_discrete_translation τ hτ_one hτ_mul hτ_inj hL hτγ hfin_C

/-- **Preissmann's Centralizer Theorem for Cocompact Hyperbolic Lattices**: if a subgroup
`Γ ≤ Isom(ℍ³)` acts freely, properly discontinuously, and cocompactly on `ℍ³`, then the
centralizer `C_Γ(γ)` of every non-trivial element `γ ≠ 1` is isomorphic to `Multiplicative ℤ`. -/
theorem centralizer_mulEquiv_multiplicative_int_of_cocompact
    (Γ : Subgroup (Isom ModelGeometry.hyperbolic.model ModelGeometry.hyperbolic.Space))
    [IsCancelSMul Γ ModelGeometry.hyperbolic.Space]
    [ProperlyDiscontinuousSMul Γ ModelGeometry.hyperbolic.Space]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ModelGeometry.hyperbolic.Space)]
    {γ : Γ} (hγ : γ ≠ 1) :
    Nonempty (Subgroup.centralizer ({γ} : Set Γ) ≃* Multiplicative ℤ) := by
  have : LocallyCompactSpace ModelGeometry.hyperbolic.Space :=
    diffeomorphUpperHalfSpace3Euclidean3.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  exact centralizer_mulEquiv_int_of_quotientCovering Γ
    (isQuotientMap_quotient_mk'.isQuotientCoveringMap_of_properlyDiscontinuousSMul
      fun {_ _} ↦ Quotient.eq'.trans MulAction.orbitRel_apply) hγ

/-- **Preissmann's Theorem for Compact Hyperbolic Geometric 3-Manifolds**: in any compact space
`M` carrying a hyperbolic geometric structure, the centralizer of every non-trivial element
`γ ≠ 1` in `FundamentalGroup M x₀` is isomorphic to `Multiplicative ℤ`. -/
theorem centralizer_mulEquiv_multiplicative_int_of_hasGeometricStructure_hyperbolic
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (h : HasGeometricStructure M .hyperbolic) (x₀ : M)
    {γ : FundamentalGroup M x₀} (hγ : γ ≠ 1) :
    Nonempty (Subgroup.centralizer ({γ} : Set (FundamentalGroup M x₀)) ≃* Multiplicative ℤ) := by
  obtain ⟨Γ, _, p, hp⟩ := hasGeometricStructure_iff_exists_isQuotientCoveringMap.mp h
  obtain ⟨e, he⟩ := hp.surjective x₀
  let ψ : FundamentalGroup M x₀ ≃* Γ :=
    (hp.fundamentalGroupEquiv (⟨e, he⟩ : p ⁻¹' {x₀})).trans (MulEquiv.inv' Γ).symm
  obtain ⟨φ⟩ := centralizer_mulEquiv_int_of_quotientCovering Γ hp
    (fun h1 ↦ hγ (ψ.injective (h1.trans (map_one ψ).symm)))
  refine ⟨MulEquiv.trans
    { toFun := fun x ↦ ⟨ψ x.1, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [mem_singleton_iff.mp hy, ← map_mul, ← map_mul,
          Subgroup.mem_centralizer_iff.mp x.2 γ (mem_singleton γ)]⟩
      invFun := fun y ↦ ⟨ψ.symm y.1, Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
        rw [mem_singleton_iff.mp hz]; apply ψ.injective; rw [map_mul, map_mul, ψ.apply_symm_apply]
        exact Subgroup.mem_centralizer_iff.mp y.2 (ψ γ) (mem_singleton (ψ γ))⟩
      left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.1)
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul ψ x₁.1 x₂.1) } φ⟩

/-- The fundamental group of a compact hyperbolic geometric 3-manifold contains no copy of
`ℤ × ℤ`. -/
theorem not_injective_int_prod_int_of_hasGeometricStructure_hyperbolic
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (h : HasGeometricStructure M .hyperbolic) (x₀ : M)
    (f : Multiplicative ℤ × Multiplicative ℤ →* FundamentalGroup M x₀) :
    ¬ Function.Injective f := by
  intro hf
  let g₁ : Multiplicative ℤ × Multiplicative ℤ := (Multiplicative.ofAdd 1, 1)
  let g₂ : Multiplicative ℤ × Multiplicative ℤ := (1, Multiplicative.ofAdd 1)
  have hg₁ : g₁ ≠ 1 := fun h1 ↦ one_ne_zero (α := ℤ) <| by
    simpa [g₁] using congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦
      Multiplicative.toAdd p.1) h1
  obtain ⟨φ⟩ := centralizer_mulEquiv_multiplicative_int_of_hasGeometricStructure_hyperbolic h x₀
    (fun h1 ↦ hg₁ (hf (h1.trans (map_one f).symm)))
  let φ' : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ :=
    φ.toMonoidHom.comp (f.codRestrict _ fun x ↦ Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
      rw [mem_singleton_iff.mp hz, ← map_mul, ← map_mul, mul_comm])
  have hφ' : Function.Injective φ' := φ.injective.comp fun _ _ hxy ↦ hf (congrArg Subtype.val hxy)
  let m : ℤ := Multiplicative.toAdd (φ' g₁); let n : ℤ := Multiplicative.toAdd (φ' g₂)
  have heq : g₁ ^ n = g₂ ^ m := hφ' <| Multiplicative.toAdd.injective <| by
    rw [map_zpow φ', map_zpow φ', toAdd_zpow, toAdd_zpow, zsmul_eq_mul, zsmul_eq_mul]
    exact mul_comm n m
  have hm0 : m = 0 := by
    have hsnd := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦
      Multiplicative.toAdd p.2) heq
    simpa [g₁, g₂, toAdd_zpow] using hsnd.symm
  exact hg₁ <| hφ' <| Multiplicative.toAdd.injective <| by simpa [m] using hm0

/-- **Atoroidality of Compact Hyperbolic Geometric 3-Manifolds**: every compact space carrying a
hyperbolic geometric structure (`HasGeometricStructure M .hyperbolic`) is atoroidal
(`IsAtoroidal M`). -/
theorem isAtoroidal_of_hasGeometricStructure_hyperbolic
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (h : HasGeometricStructure M .hyperbolic) : IsAtoroidal M := by
  rw [isAtoroidal_iff_of_compactSpace]
  intro S _ hinc
  let e : Multiplicative ℤ × Multiplicative ℤ ≃* FundamentalGroup (Circle × Circle) (1, 1) :=
    ((Circle.fundamentalGroupMulEquiv (1 : Circle)).symm.prodCongr
      (Circle.fundamentalGroupMulEquiv (1 : Circle)).symm).trans
      (FundamentalGroup.prodMulEquiv (1 : Circle) (1 : Circle)).symm
  exact not_injective_int_prod_int_of_hasGeometricStructure_hyperbolic h (S (1, 1))
    ((FundamentalGroup.map S (1, 1)).comp e.toMonoidHom)
    ((hinc.fundamentalGroup_injective (1, 1)).comp e.injective)

end PreissmannAndAtoroidality

end GeometricManifold
