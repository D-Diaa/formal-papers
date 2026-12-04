/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.LoewnerEllipsoid
public import PaperLib.Geometry.IsotropicConvex.Isotropic

import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import PaperLib.Geometry.Convex.ChordProjection
import PaperLib.Geometry.GeometricFlow.ShiftedCurvature
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Order.Hom.PowersetCard

/-!
# Reverse Isodiametric Inequalities, Regular Simplices, and the Merino–Schymura Bound

This module develops the reverse isodiametric theory on finite-dimensional real inner product spaces
$E$ and Euclidean spaces $\mathbb{R}^n$. All results are proved unconditionally under standard Lean
axioms.

- **Isodiametric quotient**: `Convex.isodiametricQuotient`, defined as
  $\mathrm{vol}(K) / \mathrm{diam}(K)^n$ for $n = \dim_{\mathbb{R}} E$, together with
  nonnegativity, translation, nonzero homothety, reflection, and linear-isometry invariance, strict
  positivity for full-dimensional convex bodies in positive dimensions, and the zero-dimensional
  normalization $\mathrm{idq}(K) = 1$ for nonempty $K$.
- **Makai's reverse isodiametric conjecture**: the canonical open-conjecture predicate
  `Convex.MakaiReverseIsodiametricConjecture` asserting that every full-dimensional convex body
  $K \subseteq \mathbb{R}^n$ admits a linear bijection $T$ with
  $\mathrm{idq}(T(K)) \ge \frac{\sqrt{n+1}}{n!\, 2^{n/2}}$, proved unconditionally for $n = 0$ and
  $n = 1$ alongside the three-dimensional constant evaluation $\sqrt{2} / 12$.
- **Simplices and sharpness**: exact determinant volume formula for full-dimensional closed
  simplices (`Convex.volume_real_closedSimplex`), Hadamard–AM–GM diameter upper bound
  (`Convex.volume_real_le_of_isSimplex`, `Convex.isodiametricQuotient_le_of_isSimplex`), exact
  equality on regular simplices (`Convex.volume_real_eq_of_isRegularSimplex`,
  `Convex.isodiametricQuotient_eq_of_isRegularSimplex`), existence of regular simplices in every
  dimension (`Convex.exists_isRegularSimplex_euclideanSpace`), and affine attainability of the
  maximal simplex quotient (`Convex.exists_linearEquiv_isodiametricQuotient_eq_of_isSimplex`).
- **Merino–Schymura general-dimension lower bound (2020)**: combining difference-body Loewner
  normalization, Keith Ball's rank-one contact decomposition, the Cauchy–Binet formula, Maclaurin's
  inequality, and Zhang's chord-determinant volume inequality to prove
  `Convex.exists_linearEquiv_merino_schymura`.

## Main definitions

- `Convex.isodiametricQuotient`: isodiametric quotient $\mathrm{vol}(K) / \mathrm{diam}(K)^n$.
- `Convex.MakaiReverseIsodiametricConjecture`: Makai's reverse isodiametric conjecture in
  dimension $n$.

## Main results

- `Convex.isodiametricQuotient_nonneg`, `Convex.isodiametricQuotient_empty`,
  `Convex.isodiametricQuotient_vadd`, `Convex.isodiametricQuotient_smul_of_ne_zero`,
  `Convex.isodiametricQuotient_neg`, `Convex.isodiametricQuotient_image_linearIsometryEquiv`,
  `Convex.diam_pos_of_isConvexBody`, `Convex.isodiametricQuotient_pos_of_isConvexBody`,
  `Convex.isodiametricQuotient_of_finrank_zero`.
- `Convex.makaiReverseIsodiametricConst_three`, `Convex.makaiReverseIsodiametricConjecture_zero`,
  `Convex.makaiReverseIsodiametricConjecture_one`.
- `Convex.volume_real_closedSimplex`, `Convex.diam_closedSimplex_le_of_dist_le`,
  `Convex.volume_real_le_of_isSimplex`, `Convex.isodiametricQuotient_le_of_isSimplex`,
  `Convex.volume_real_eq_of_isRegularSimplex`, `Convex.isodiametricQuotient_eq_of_isRegularSimplex`,
  `Convex.exists_isRegularSimplex_euclideanSpace`,
  `Convex.exists_linearEquiv_isodiametricQuotient_eq_of_isSimplex`,
  `Convex.isodiametricQuotient_image_linearEquiv_le_of_isSimplex`.
- `Convex.exists_linearEquiv_merino_schymura`.

## References

- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded ed., Encyclopedia of
  Mathematics and its Applications **151**, Cambridge University Press, 2014,
  `doi:10.1017/cbo9781139003858`, ISBN 978-1-107-60101-7.
- E. Makai Jr., *On the thinnest non-separable lattice of convex bodies*, Studia Sci. Math.
  Hungar. **13** (1978), 19–27.
- B. González Merino and M. Schymura, *On the reverse isodiametric problem and
  Dvoretzky–Rogers-type volume bounds*, 2020.
-/

public section
open PaperLib.Geometry.GeometricFlow

open MeasureTheory Metric Module Set
open scoped Pointwise RealInnerProductSpace

namespace Convex
open _root_.PaperLib.Convex

/-! ### Private algebraic and determinant helpers -/

private lemma two_rpow_half_sq (n : ℕ) :
    ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
    Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]

private lemma sqrt_const_mul_half_pow (n : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    Real.sqrt (((n : ℝ) + 1) * (D ^ 2 / 2) ^ n) =
      (Real.sqrt ((n : ℝ) + 1) / (2 : ℝ) ^ ((n : ℝ) / 2)) * D ^ n := by
  have hpow : (D ^ 2 / 2) ^ n = (D ^ n) ^ 2 / (2 : ℝ) ^ n := by
    rw [div_pow, ← pow_mul, mul_comm 2 n, pow_mul]
  rw [hpow, ← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (pow_nonneg hD n), ← two_rpow_half_sq n,
    Real.sqrt_sq (Real.rpow_nonneg (by norm_num) _), div_mul_eq_mul_div]

private lemma prod_abs_det_simplex_const (n : ℕ) (D : ℝ) :
    (Real.sqrt (n + 1 : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2))) * D ^ n =
      (Real.sqrt ((n : ℝ) + 1) / (2 : ℝ) ^ ((n : ℝ) / 2)) * D ^ n / (n.factorial : ℝ) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ### 1. Isodiametric quotient and Makai's reverse isodiametric conjecture -/

section IsodiametricQuotient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **isodiametric quotient** of a subset `K ⊆ E`: `volume.real K / (Metric.diam K) ^ n`,
where `n = Module.finrank ℝ E`. -/
@[expose] noncomputable def isodiametricQuotient (K : Set E) : ℝ :=
  volume.real K / (Metric.diam K) ^ Module.finrank ℝ E

/-- Definitional unfolding of `Convex.isodiametricQuotient`. -/
theorem isodiametricQuotient_def (K : Set E) :
    isodiametricQuotient K = volume.real K / (Metric.diam K) ^ Module.finrank ℝ E :=
  rfl

/-- Nonnegativity of `Convex.isodiametricQuotient`. -/
theorem isodiametricQuotient_nonneg (K : Set E) : 0 ≤ isodiametricQuotient K :=
  div_nonneg measureReal_nonneg (pow_nonneg Metric.diam_nonneg _)

/-- The isodiametric quotient of the empty set is `0`. -/
@[simp]
theorem isodiametricQuotient_empty : isodiametricQuotient (∅ : Set E) = 0 := by
  simp [isodiametricQuotient]

/-- Translation invariance of `Convex.isodiametricQuotient`. -/
@[simp]
theorem isodiametricQuotient_vadd (a : E) (K : Set E) :
    isodiametricQuotient (a +ᵥ K) = isodiametricQuotient K := by
  have himg : a +ᵥ K = (fun x ↦ a + x) '' K := by
    ext x
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩⟩
  rw [isodiametricQuotient, isodiametricQuotient, measureReal_def, measure_vadd,
    ← measureReal_def, himg, (isometry_add_left a).diam_image]

/-- Homothety invariance of `Convex.isodiametricQuotient` under nonzero real scaling. -/
theorem isodiametricQuotient_smul_of_ne_zero {r : ℝ} (hr : r ≠ 0) (K : Set E) :
    isodiametricQuotient (r • K) = isodiametricQuotient K := by
  have hvol : volume.real (r • K) = |r| ^ Module.finrank ℝ E * volume.real K := by
    rw [measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_pow, measureReal_def]
  rw [isodiametricQuotient, isodiametricQuotient, hvol, diam_smul₀, Real.norm_eq_abs,
    mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (abs_pos.mpr hr).ne')

/-- Reflection invariance of `Convex.isodiametricQuotient`. -/
@[simp]
theorem isodiametricQuotient_neg (K : Set E) :
    isodiametricQuotient (-K) = isodiametricQuotient K := by
  simpa using isodiametricQuotient_smul_of_ne_zero (r := (-1 : ℝ)) (by norm_num) K

/-- Linear-isometry invariance of `Convex.isodiametricQuotient` between finite-dimensional real
inner product spaces. -/
theorem isodiametricQuotient_image_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) (K : Set E) :
    isodiametricQuotient (e '' K) = isodiametricQuotient K := by
  have hpre : e.symm.toMeasurableEquiv ⁻¹' K = e '' K := by
    ext y
    simp only [mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, mem_image]
    exact ⟨fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, e.symm_apply_apply]; exact hx⟩
  have hvol : volume.real (e '' K) = volume.real K := by
    rw [measureReal_def, ← hpre,
      e.symm.measurePreserving.measure_preimage_equiv (f := e.symm.toMeasurableEquiv),
      ← measureReal_def]
  rw [isodiametricQuotient, isodiametricQuotient, hvol, e.isometry.diam_image,
    e.toLinearEquiv.finrank_eq]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every full-dimensional convex body in a positive-dimensional real inner product space has
strictly positive metric diameter. -/
theorem diam_pos_of_isConvexBody (hn : 0 < Module.finrank ℝ E) {K : Set E} (hK : IsConvexBody K) :
    0 < Metric.diam K := by
  have : Nontrivial E := Module.finrank_pos_iff.mp hn
  obtain ⟨x, hx⟩ := hK.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y : E := x + (ε / (2 * ‖v‖)) • v
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp [hvpos.ne']
    linarith
  have hxK : x ∈ K := interior_subset hx
  have hyK : y ∈ K := interior_subset (hball hy_ball)
  have hdist : dist x y = ε / 2 := by
    rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hvpos.ne']
  exact (by linarith : (0 : ℝ) < ε / 2).trans_le
    (hdist ▸ Metric.dist_le_diam_of_mem hK.isBounded hxK hyK)

/-- Every full-dimensional convex body in a positive-dimensional real inner product space has
strictly positive isodiametric quotient. -/
theorem isodiametricQuotient_pos_of_isConvexBody (hn : 0 < Module.finrank ℝ E)
    {K : Set E} (hK : IsConvexBody K) : 0 < isodiametricQuotient K :=
  div_pos hK.volumeReal_pos (pow_pos (diam_pos_of_isConvexBody hn hK) _)

/-- In dimension zero, every nonempty subset `K ⊆ E` has isodiametric quotient `1`. -/
theorem isodiametricQuotient_of_finrank_zero (hn : Module.finrank ℝ E = 0)
    {K : Set E} (hK : K.Nonempty) : isodiametricQuotient K = 1 := by
  have : Subsingleton E := Module.finrank_zero_iff.mp hn
  rw [isodiametricQuotient, hn, pow_zero, div_one, measureReal_def,
    TauCeti.volume_eq_one_of_subsingleton hK, ENNReal.toReal_one]

end IsodiametricQuotient

section MakaiConjecture

/-- **Makai's reverse isodiametric conjecture** in dimension `n`: every full-dimensional convex
body `K ⊆ EuclideanSpace ℝ (Fin n)` admits a linear bijection `T` such that
`isodiametricQuotient (T '' K) ≥ √(n + 1) / (n! * 2 ^ (n / 2))`. -/
@[expose] def MakaiReverseIsodiametricConjecture (n : ℕ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody K →
    ∃ T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      Real.sqrt (n + 1 : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)) ≤
        isodiametricQuotient (T '' K)

/-- Definitional unfolding of `Convex.MakaiReverseIsodiametricConjecture`. -/
theorem makaiReverseIsodiametricConjecture_def (n : ℕ) :
    MakaiReverseIsodiametricConjecture n =
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody K →
        ∃ T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
          Real.sqrt (n + 1 : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)) ≤
            isodiametricQuotient (T '' K)) :=
  rfl

/-- Characterization of `Convex.MakaiReverseIsodiametricConjecture`. -/
theorem makaiReverseIsodiametricConjecture_iff (n : ℕ) :
    MakaiReverseIsodiametricConjecture n ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody K →
        ∃ T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
          Real.sqrt (n + 1 : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)) ≤
            isodiametricQuotient (T '' K) :=
  Iff.rfl

/-- Evaluation of the conjectured Makai lower bound constant in dimension `3`: `√2 / 12`. -/
theorem makaiReverseIsodiametricConst_three :
    Real.sqrt (3 + 1 : ℝ) / (((3 : ℕ).factorial : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2)) =
      Real.sqrt 2 / 12 := by
  have h4 : Real.sqrt (3 + 1 : ℝ) = 2 := by
    rw [show (3 + 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h23 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hfact : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [h4, h23, hfact]
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsqrt_ne]
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- Makai's reverse isodiametric conjecture holds unconditionally in dimension `0`. -/
theorem makaiReverseIsodiametricConjecture_zero : MakaiReverseIsodiametricConjecture 0 := by
  intro K hK
  refine ⟨ContinuousLinearEquiv.refl ℝ _, ?_⟩
  have hK' : (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)) '' K) = K := by ext; simp
  rw [hK', isodiametricQuotient_of_finrank_zero finrank_euclideanSpace_fin hK.nonempty]
  norm_num

end MakaiConjecture

/-! ### 2. Simplex volume, diameter upper bound, and regular simplex equality -/

section Simplices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact volume formula for a full-dimensional closed simplex `s` with respect to any orthonormal
basis `o` of `E`:
`volume.real s.closedSimplex = |o.toBasis.det (fun i ↦ s.points i.succ - s.points 0)| / n!`. -/
theorem volume_real_closedSimplex (s : Affine.Simplex ℝ E (Module.finrank ℝ E))
    (o : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    volume.real s.closedSimplex =
      |o.toBasis.det (fun i ↦ s.points i.succ - s.points 0)| /
        ((Module.finrank ℝ E).factorial : ℝ) := by
  let n : ℕ := Module.finrank ℝ E
  let L : E →ₗ[ℝ] E := s.coordLinear.comp o.repr.toLinearMap
  let eψ : EuclideanSpace ℝ (Fin n) ≃ᵐ E := o.repr.symm.toHomeomorph.toMeasurableEquiv
  have hpre : eψ ⁻¹' (o.repr.symm '' TauCeti.fullSimplex n) = TauCeti.fullSimplex n := by
    ext y
    simp only [mem_preimage, eψ, LinearIsometryEquiv.coe_toHomeomorph,
      Homeomorph.toMeasurableEquiv_coe, mem_image]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ by
        rw [← o.repr.symm.injective hzy]; exact hz,
      fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hvol_ref : volume.real (o.repr.symm '' TauCeti.fullSimplex n) = (n.factorial : ℝ)⁻¹ := by
    rw [measureReal_def, ← o.measurePreserving_repr_symm.measure_preimage_equiv (f := eψ),
      hpre, ← measureReal_def, TauCeti.volume_real_fullSimplex n]
  have himg : s.closedSimplex = s.points 0 +ᵥ (L '' (o.repr.symm '' TauCeti.fullSimplex n)) := by
    rw [← s.image_coordMap_fullSimplex]
    ext z
    simp only [mem_image, mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨s.coordLinear y, ⟨o.repr.symm y, ⟨y, hy, rfl⟩, ?_⟩,
        (s.coordMap_eq_add_coordLinear y).symm⟩
      simp [L]
    · rintro ⟨_, ⟨w, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      rw [s.coordMap_eq_add_coordLinear]
      simp [L]
  have hdet : L.det = o.toBasis.det (fun i ↦ s.points i.succ - s.points 0) := by
    rw [← LinearMap.det_toMatrix o.toBasis L, Module.Basis.det_apply]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
    change o.toBasis.repr (s.coordLinear (o.repr (o j))) i =
      o.toBasis.repr (s.points j.succ - s.points 0) i
    rw [o.repr_self, Affine.Simplex.coordLinear_single, one_smul]
  rw [himg, measureReal_def, measure_vadd, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def, hvol_ref, hdet, div_eq_mul_inv]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If all pairwise distances among the vertices of a simplex `s` are at most `D ≥ 0`, then
`Metric.diam s.closedSimplex ≤ D`. -/
theorem diam_closedSimplex_le_of_dist_le {k : ℕ} (s : Affine.Simplex ℝ E k) {D : ℝ} (hD : 0 ≤ D)
    (hdist : ∀ i j, dist (s.points i) (s.points j) ≤ D) :
    Metric.diam s.closedSimplex ≤ D := by
  refine Metric.diam_le_of_forall_dist_le hD fun x hx y hy ↦ ?_
  have hx_pt : ∀ j, dist x (s.points j) ≤ D := fun j ↦ by
    have hsub : s.closedSimplex ⊆ Metric.closedBall (s.points j) D := by
      rw [Affine.Simplex.closedSimplex_def]
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro _ ⟨i, rfl⟩
      exact hdist i j
    exact Metric.mem_closedBall.mp (hsub hx)
  have hy_ball : s.closedSimplex ⊆ Metric.closedBall x D := by
    rw [Affine.Simplex.closedSimplex_def]
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact hx_pt j
  rw [dist_comm]
  exact Metric.mem_closedBall.mp (hy_ball hy)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma simplex_centered_norm_sq_bound (n : ℕ) (u : Fin (n + 1) → E)
    (hsum : ∑ i, u i = 0) {D : ℝ} (hdist : ∀ i j, ‖u i - u j‖ ≤ D) :
    ∑ i, ‖u i‖ ^ 2 ≤ (n : ℝ) * D ^ 2 / 2 := by
  have hD : 0 ≤ D := (norm_nonneg (u 0 - u 0)).trans (hdist 0 0)
  have hcross : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (2 : ℝ) * ⟪u i, u j⟫ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum, ← inner_sum, hsum, inner_zero_right, mul_zero]
  have h1 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖u i - u j‖ ^ 2 =
      2 * ((n : ℝ) + 1) * ∑ i : Fin (n + 1), ‖u i‖ ^ 2 := by
    have hexp (i j : Fin (n + 1)) :
        ‖u i - u j‖ ^ 2 = ‖u i‖ ^ 2 - 2 * ⟪u i, u j⟫ + ‖u j‖ ^ 2 :=
      norm_sub_sq_real (u i) (u j)
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    push_cast
    ring
  have h2 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖u i - u j‖ ^ 2 ≤
      ((n : ℝ) + 1) * (n : ℝ) * D ^ 2 := by
    calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖u i - u j‖ ^ 2
        ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (if i = j then (0 : ℝ) else D ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hij : i = j
          · subst hij; simp
          · simp only [hij, ↓reduceIte]
            exact sq_le_sq' (by linarith [norm_nonneg (u i - u j)]) (hdist i j)
      _ = ∑ i : Fin (n + 1), ((n : ℝ) * D ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsplit : ∑ j : Fin (n + 1), (if i = j then (0 : ℝ) else D ^ 2) =
              ∑ j : Fin (n + 1), (D ^ 2 - if j = i then D ^ 2 else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hij : j = i
              · subst hij; simp
              · simp [hij, Ne.symm hij]
          rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          push_cast; ring
      _ = ((n : ℝ) + 1) * (n : ℝ) * D ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma det_cons_centered_eq {n : ℕ} (o : OrthonormalBasis (Fin n) ℝ E)
    (u : Fin (n + 1) → E) (α : ℝ) :
    ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.toMatrix
      (fun i ↦ WithLp.toLp 2 (Fin.cons α (fun k : Fin n ↦ o.repr (u i) k)))).det =
      α * o.toBasis.det (fun k ↦ u k.succ - u 0) := by
  let w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i ↦ WithLp.toLp 2 (Fin.cons α (fun k : Fin n ↦ o.repr (u i) k))
  let b : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := b.toMatrix w
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r c ↦ if c = 0 then (if r = 0 then 1 else 0)
      else (if r = c then 1 else if r = 0 then -1 else 0)
  have hS_tri : S.IsUpperTriangular := by
    intro i j hij
    have hi0 : i ≠ 0 := fun h ↦ Fin.not_lt_zero j (h ▸ hij)
    have hij_fin : i ≠ j := hij.ne.symm
    by_cases hj0 : j = 0 <;> simp [S, hj0, hi0, hij_fin]
  have hS_det : S.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hS_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi0 : i = 0 <;> simp [S, hi0]
  have hM_entry (r c : Fin (n + 1)) : M r c = (w c) r := by
    simp [M, b, Module.Basis.toMatrix_apply]
  have hMS_entry : ∀ c, (M * S) 0 c = if c = 0 then α else 0 := by
    intro c
    rw [Matrix.mul_apply]
    cases c using Fin.cases with
    | zero =>
      simp only [ite_true]
      rw [Finset.sum_eq_single 0]
      · simp [S, hM_entry, w]
      · intro r _ hr; simp [S, hr]
      · simp
    | succ k =>
      simp only [Fin.succ_ne_zero, ite_false]
      rw [Fin.sum_univ_succ, Finset.sum_eq_single k]
      · simp [S, hM_entry, w, (Fin.succ_ne_zero k).symm]
      · intro j _ hj; simp [S, Fin.succ_ne_zero, hj]
      · simp
  have hMS_sub : (M * S).submatrix Fin.succ Fin.succ =
      o.toBasis.toMatrix (fun k ↦ u k.succ - u 0) := by
    ext i k
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Module.Basis.toMatrix_apply,
      Fin.sum_univ_succ, Finset.sum_eq_single k]
    · simp only [S, Matrix.of_apply, Fin.succ_ne_zero k, (Fin.succ_ne_zero k).symm,
        ite_false, ite_true, hM_entry, mul_neg_one, mul_one]
      have hi0 : (w 0).ofLp i.succ = o.repr (u 0) i := by simp [w]
      have hik : (w k.succ).ofLp i.succ = o.repr (u k.succ) i := by simp [w]
      have hsub_lp (x y : E) :
          (o.repr x).ofLp i - (o.repr y).ofLp i = (o.repr (x - y)).ofLp i := by simp
      rw [hi0, hik, neg_add_eq_sub, o.coe_toBasis_repr_apply, hsub_lp]
    · intro j _ hj; simp [S, Fin.succ_ne_zero, hj]
    · simp
  calc M.det = (M * S).det := by rw [Matrix.det_mul, hS_det, mul_one]
    _ = ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * (M * S) 0 j *
          ((M * S).submatrix Fin.succ j.succAbove).det := Matrix.det_succ_row_zero (M * S)
    _ = (-1) ^ (0 : ℕ) * (M * S) 0 0 *
          ((M * S).submatrix Fin.succ (0 : Fin (n + 1)).succAbove).det := by
        refine Finset.sum_eq_single 0 (fun j _ hj ↦ ?_) (by simp)
        simp [hMS_entry j, hj]
    _ = α * o.toBasis.det (fun k ↦ u k.succ - u 0) := by
        simp [hMS_entry 0, hMS_sub, Module.Basis.det_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_det_simplex_shear_bound {n : ℕ} (o : OrthonormalBasis (Fin n) ℝ E)
    (p : Fin (n + 1) → E) {D : ℝ} (hD : 0 < D) (hdist : ∀ i j, dist (p i) (p j) ≤ D) :
    |o.toBasis.det (fun i ↦ p i.succ - p 0)| ≤
      (Real.sqrt ((n : ℝ) + 1) / (2 : ℝ) ^ ((n : ℝ) / 2)) * D ^ n := by
  -- Step 1: Center vertices around their barycenter and bound ∑ ‖u i‖^2.
  let pbar : E := ((n + 1 : ℝ)⁻¹) • ∑ i : Fin (n + 1), p i
  let u : Fin (n + 1) → E := fun i ↦ p i - pbar
  have hu_sum : ∑ i, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      pbar]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; rfl,
      mul_inv_cancel₀ (by positivity), one_smul, sub_self]
  have hu_dist : ∀ i j, ‖u i - u j‖ ≤ D := fun i j ↦ by
    simpa [u, sub_sub_sub_cancel_right, dist_eq_norm] using hdist i j
  have hu_sq : ∑ i, ‖u i‖ ^ 2 ≤ (n : ℝ) * D ^ 2 / 2 :=
    simplex_centered_norm_sq_bound n u hu_sum hu_dist
  -- Step 2: Lift to ℝ^{n+1} with height α and relate its determinant to o.toBasis.det.
  let α : ℝ := D / Real.sqrt (2 * ((n : ℝ) + 1))
  have hα_pos : 0 < α := div_pos hD (Real.sqrt_pos.mpr (by positivity))
  have hα_sq : α ^ 2 = D ^ 2 / (2 * ((n : ℝ) + 1)) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  let w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i ↦ WithLp.toLp 2 (Fin.cons α (fun k : Fin n ↦ o.repr (u i) k))
  have hw_sq (i : Fin (n + 1)) : ‖w i‖ ^ 2 = α ^ 2 + ‖u i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    have h0 : ‖(w i).ofLp 0‖ ^ 2 = α ^ 2 := by
      simp [w, Real.norm_eq_abs, sq_abs]
    have htail : ∑ k : Fin n, ‖(w i).ofLp k.succ‖ ^ 2 = ‖u i‖ ^ 2 := by
      have hnorm : ‖o.repr (u i)‖ ^ 2 = ‖u i‖ ^ 2 := by rw [o.repr.norm_map]
      rw [← hnorm, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [w]
    rw [h0, htail]
  let b : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have hdet_eq : (b.toMatrix w).det = α * o.toBasis.det (fun k ↦ p k.succ - p 0) := by
    have h := det_cons_centered_eq o u α
    have hdiff : (fun k : Fin n ↦ u k.succ - u 0) = fun k ↦ p k.succ - p 0 := by
      ext k; simp [u, sub_sub_sub_cancel_right]
    rwa [hdiff] at h
  -- Step 3: Apply Hadamard's inequality and weighted AM–GM to (α^2 + ‖u i‖^2).
  have hhad : ‖b.det w‖ ≤ ∏ i : Fin (n + 1), ‖w i‖ :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).norm_det_le_prod_norm w
  have hhad_sq : α ^ 2 * |o.toBasis.det (fun k ↦ p k.succ - p 0)| ^ 2 ≤
      ∏ i : Fin (n + 1), ‖w i‖ ^ 2 := by
    have hbdet : ‖b.det w‖ = α * |o.toBasis.det (fun k ↦ p k.succ - p 0)| := by
      rw [Module.Basis.det_apply, hdet_eq, Real.norm_eq_abs, abs_mul, abs_of_pos hα_pos]
    have hsq := pow_le_pow_left₀ (norm_nonneg (b.det w)) hhad 2
    rwa [hbdet, mul_pow, ← Finset.prod_pow] at hsq
  have hamgm : ∏ i : Fin (n + 1), (‖w i‖ ^ 2) ^ ((n + 1 : ℝ)⁻¹) ≤
      ∑ i : Fin (n + 1), ((n + 1 : ℝ)⁻¹) * ‖w i‖ ^ 2 := by
    refine Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (n + 1 : ℝ)⁻¹)
      (fun i ↦ ‖w i‖ ^ 2) (fun _ _ ↦ by positivity) ?_ (fun _ _ ↦ sq_nonneg _)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hprod_eq : (∏ i : Fin (n + 1), (‖w i‖ ^ 2) ^ ((n + 1 : ℝ)⁻¹)) ^ (n + 1) =
      ∏ i : Fin (n + 1), ‖w i‖ ^ 2 := by
    conv_lhs => rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast ((‖w i‖ ^ 2) ^ (n + 1 : ℝ)⁻¹) (n + 1),
      ← Real.rpow_mul (sq_nonneg _), Nat.cast_add, Nat.cast_one,
      inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have harith_le : ∑ i : Fin (n + 1), ((n + 1 : ℝ)⁻¹) * ‖w i‖ ^ 2 ≤ D ^ 2 / 2 := by
    rw [← Finset.mul_sum]
    simp_rw [hw_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hsplit : (n + 1 : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * α ^ 2 + ∑ i, ‖u i‖ ^ 2) =
        α ^ 2 + (n + 1 : ℝ)⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
      push_cast
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hsplit, hα_sq]
    have hmul := mul_le_mul_of_nonneg_left hu_sq (show 0 ≤ (n + 1 : ℝ)⁻¹ by positivity)
    have hsum_id : D ^ 2 / (2 * ((n : ℝ) + 1)) + (n + 1 : ℝ)⁻¹ * ((n : ℝ) * D ^ 2 / 2) =
        D ^ 2 / 2 := by
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      ring
    linarith
  -- Step 4: Cancel α^2 and take square roots.
  have hpow_le : α ^ 2 * |o.toBasis.det (fun k ↦ p k.succ - p 0)| ^ 2 ≤ (D ^ 2 / 2) ^ (n + 1) := by
    refine hhad_sq.trans ?_
    rw [← hprod_eq]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
      (hamgm.trans harith_le) (n + 1)
  have hdet_sq_le :
      |o.toBasis.det (fun k ↦ p k.succ - p 0)| ^ 2 ≤ ((n : ℝ) + 1) * (D ^ 2 / 2) ^ n := by
    have hmul : α ^ 2 * |o.toBasis.det (fun k ↦ p k.succ - p 0)| ^ 2 ≤
        α ^ 2 * (((n : ℝ) + 1) * (D ^ 2 / 2) ^ n) := by
      refine hpow_le.trans_eq ?_
      rw [hα_sq, pow_succ']
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    exact le_of_mul_le_mul_left hmul (pow_pos hα_pos 2)
  have hsqrt := Real.sqrt_le_sqrt hdet_sq_le
  rw [Real.sqrt_sq (abs_nonneg _), sqrt_const_mul_half_pow n hD.le] at hsqrt
  exact hsqrt

/-- Volume upper bound for any full-dimensional simplex `K ⊆ E` in terms of its diameter. -/
theorem volume_real_le_of_isSimplex {K : Set E} (hK : IsSimplex K) :
    volume.real K ≤
      (Real.sqrt (Module.finrank ℝ E + 1 : ℝ) /
        (((Module.finrank ℝ E).factorial : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))) *
        (Metric.diam K) ^ Module.finrank ℝ E := by
  by_cases hn0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn0
    rw [hn0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add,
      zero_div, Real.rpow_zero, Real.sqrt_one, mul_one, div_one, measureReal_def,
      TauCeti.volume_eq_one_of_subsingleton hK.nonempty, ENNReal.toReal_one]
  · have hn_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hn0
    have hKc : IsConvexBody K := ⟨hK.convex, hK.isCompact, hK.nonempty_interior⟩
    have hD_pos : 0 < Metric.diam K := diam_pos_of_isConvexBody hn_pos hKc
    obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hK
    let o := stdOrthonormalBasis ℝ E
    rw [volume_real_closedSimplex s o, prod_abs_det_simplex_const (Module.finrank ℝ E)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact abs_det_simplex_shear_bound o s.points hD_pos fun i j ↦
      Metric.dist_le_diam_of_mem hKc.isBounded (s.point_mem_closedSimplex i)
        (s.point_mem_closedSimplex j)

/-- Every full-dimensional simplex `K ⊆ E` has isodiametric quotient at most
`√(n + 1) / (n! * 2 ^ (n / 2))`. -/
theorem isodiametricQuotient_le_of_isSimplex {K : Set E} (hK : IsSimplex K) :
    isodiametricQuotient K ≤
      Real.sqrt (Module.finrank ℝ E + 1 : ℝ) /
        (((Module.finrank ℝ E).factorial : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  by_cases hn0 : Module.finrank ℝ E = 0
  · rw [isodiametricQuotient_of_finrank_zero hn0 hK.nonempty, hn0]
    norm_num
  · have hn_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hn0
    have hKc : IsConvexBody K := ⟨hK.convex, hK.isCompact, hK.nonempty_interior⟩
    have hD_pos : 0 < Metric.diam K := diam_pos_of_isConvexBody hn_pos hKc
    rw [isodiametricQuotient, div_le_iff₀ (pow_pos hD_pos _)]
    exact volume_real_le_of_isSimplex hK

/-- Every full-dimensional regular simplex `K ⊆ E` attains the exact volume formula
`volume.real K = (√(n + 1) / (n! * 2 ^ (n / 2))) * (Metric.diam K) ^ n`. -/
theorem volume_real_eq_of_isRegularSimplex {K : Set E} (hK : IsRegularSimplex K) :
    volume.real K =
      (Real.sqrt (Module.finrank ℝ E + 1 : ℝ) /
        (((Module.finrank ℝ E).factorial : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))) *
        (Metric.diam K) ^ Module.finrank ℝ E := by
  by_cases hn0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn0
    rw [hn0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add,
      zero_div, Real.rpow_zero, Real.sqrt_one, mul_one, div_one, measureReal_def,
      TauCeti.volume_eq_one_of_subsingleton hK.isSimplex.nonempty, ENNReal.toReal_one]
  · have hn_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hn0
    obtain ⟨s, d, hd, rfl, hdist⟩ := hK
    -- Step 1: Show diam(s.closedSimplex) = d.
    have hdiam : Metric.diam s.closedSimplex = d := by
      refine le_antisymm (diam_closedSimplex_le_of_dist_le s hd.le fun i j ↦ ?_) ?_
      · by_cases hij : i = j
        · subst hij; simpa using hd.le
        · exact (hdist i j hij).le
      · let i₀ : Fin (Module.finrank ℝ E + 1) := ⟨0, Nat.succ_pos _⟩
        let i₁ : Fin (Module.finrank ℝ E + 1) := ⟨1, Nat.succ_lt_succ hn_pos⟩
        have hne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
        rw [← hdist i₀ i₁ hne]
        exact Metric.dist_le_diam_of_mem s.isCompact_closedSimplex.isBounded
          (s.point_mem_closedSimplex i₀) (s.point_mem_closedSimplex i₁)
    -- Step 2: Compute the Gram matrix of edge vectors v_i = p_{i+1} - p_0 and its determinant.
    let o := stdOrthonormalBasis ℝ E
    let v : Fin (Module.finrank ℝ E) → E := fun i ↦ s.points i.succ - s.points 0
    have hgram_entry (i j : Fin (Module.finrank ℝ E)) :
        Matrix.gram ℝ v i j = (d ^ 2 / 2) * (if i = j then (2 : ℝ) else 1) := by
      rw [Matrix.gram_apply]
      have hid (a b : Fin (Module.finrank ℝ E + 1)) (hab : a ≠ b) :
          ‖s.points a - s.points b‖ ^ 2 = d ^ 2 := by
        rw [← dist_eq_norm, hdist a b hab]
      have hsq := norm_sub_sq_real (v i) (v j)
      have hvi : ‖v i‖ ^ 2 = d ^ 2 := hid i.succ 0 (Fin.succ_ne_zero i)
      have hvj : ‖v j‖ ^ 2 = d ^ 2 := hid j.succ 0 (Fin.succ_ne_zero j)
      have hvij : v i - v j = s.points i.succ - s.points j.succ := by
        dsimp [v]; abel
      by_cases hij : i = j
      · subst hij
        simp [hvi]
      · have hij' : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
        rw [hvij, hid i.succ j.succ hij', hvi, hvj] at hsq
        simp [hij]
        linarith
    let A : Matrix (Fin (Module.finrank ℝ E)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let B : Matrix (Fin 1) (Fin (Module.finrank ℝ E)) ℝ := Matrix.of fun _ _ ↦ 1
    have hgram_eq : Matrix.gram ℝ v = (d ^ 2 / 2) • (1 + A * B) := by
      ext i j
      rw [hgram_entry, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply,
        Matrix.mul_apply, Fintype.sum_unique]
      simp only [A, B, Matrix.of_apply, mul_one]
      by_cases hij : i = j <;> simp [hij]; ring
    have hdet_AB : (1 + B * A).det = (Module.finrank ℝ E : ℝ) + 1 := by
      have hmat : 1 + B * A = Matrix.of (fun _ _ : Fin 1 ↦ (Module.finrank ℝ E : ℝ) + 1) := by
        ext i j
        obtain rfl : i = 0 := Subsingleton.elim i 0
        obtain rfl : j = 0 := Subsingleton.elim j 0
        simp [A, B, Matrix.mul_apply, add_comm]
      rw [hmat, Matrix.det_unique]
      rfl
    have hgram_det : (Matrix.gram ℝ v).det =
        ((Module.finrank ℝ E : ℝ) + 1) * (d ^ 2 / 2) ^ Module.finrank ℝ E := by
      rw [hgram_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one_add_mul_comm, hdet_AB]
      ring
    -- Step 3: Convert Gram determinant to |det v| and conclude via volume_real_closedSimplex.
    have hdet_sq : (Matrix.gram ℝ v).det = ‖o.toBasis.det v‖ ^ 2 := by
      simpa using o.det_gram_eq_norm_det_sq v
    rw [hgram_det] at hdet_sq
    have habs_det : |o.toBasis.det v| =
        (Real.sqrt ((Module.finrank ℝ E : ℝ) + 1) /
          (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) * d ^ Module.finrank ℝ E := by
      rw [← Real.sqrt_sq (abs_nonneg _), ← Real.norm_eq_abs, ← hdet_sq,
        sqrt_const_mul_half_pow (Module.finrank ℝ E) hd.le]
    rw [volume_real_closedSimplex s o, habs_det, hdiam,
      prod_abs_det_simplex_const (Module.finrank ℝ E)]

/-- Every full-dimensional regular simplex `K ⊆ E` attains the exact isodiametric quotient
`√(n + 1) / (n! * 2 ^ (n / 2))`. -/
theorem isodiametricQuotient_eq_of_isRegularSimplex {K : Set E} (hK : IsRegularSimplex K) :
    isodiametricQuotient K =
      Real.sqrt (Module.finrank ℝ E + 1 : ℝ) /
        (((Module.finrank ℝ E).factorial : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  by_cases hn0 : Module.finrank ℝ E = 0
  · rw [isodiametricQuotient_of_finrank_zero hn0 hK.isSimplex.nonempty, hn0]
    norm_num
  · have hn_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hn0
    have hKc : IsConvexBody K :=
      ⟨hK.isSimplex.convex, hK.isSimplex.isCompact, hK.isSimplex.nonempty_interior⟩
    have hD_pos : 0 < Metric.diam K := diam_pos_of_isConvexBody hn_pos hKc
    rw [isodiametricQuotient, volume_real_eq_of_isRegularSimplex hK,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hD_pos.ne')]

/-- Every Euclidean space `EuclideanSpace ℝ (Fin n)` (`n : ℕ`) contains a full-dimensional regular
simplex. -/
theorem exists_isRegularSimplex_euclideanSpace (n : ℕ) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsRegularSimplex K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hfin0 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
    have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) + 1 = 0 + 1 :=
      congrArg (· + 1) hfin0
    let s0 := Affine.Simplex.stdEuclideanSimplex 0
    refine ⟨s0.closedSimplex,
      ⟨⟨fun i ↦ s0.points (Fin.cast hrank i),
        s0.independent.comp_embedding (finCongr hrank).toEmbedding⟩,
        1, one_pos, ?_, fun i j hij ↦ False.elim (hij (Fin.ext (by omega)))⟩⟩
    rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def]
    congr 1
    ext x
    simp only [mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hrank.symm i, by simpa using hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨Fin.cast hrank i, hi⟩⟩
  · obtain ⟨K, hK, -⟩ := exists_isRegularSimplex_and_isIsotropic n hn
    exact ⟨K, hK⟩

/-- Every full-dimensional simplex `K ⊆ E` admits a linear bijection `T : E ≃L[ℝ] E` whose image
achieves the sharp regular-simplex isodiametric quotient `√(n + 1) / (n! * 2 ^ (n / 2))`. -/
theorem exists_linearEquiv_isodiametricQuotient_eq_of_isSimplex {K : Set E} (hK : IsSimplex K) :
    ∃ T : E ≃L[ℝ] E,
      isodiametricQuotient (T '' K) =
        Real.sqrt (Module.finrank ℝ E + 1 : ℝ) /
          (((Module.finrank ℝ E).factorial : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨Kreg_euc, hKreg_euc⟩ := exists_isRegularSimplex_euclideanSpace n
  let iso : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  have hKreg : IsRegularSimplex (iso '' Kreg_euc) := hKreg_euc.image_linearIsometryEquiv iso
  obtain ⟨r, hr_eq⟩ := isSimplex_iff_of_finiteDimensional.mp hKreg.isSimplex
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hK
  have hbijective (t : Affine.Simplex ℝ E n) : Function.Bijective t.coordLinear := by
    refine ⟨t.coordLinear_injective, LinearMap.range_eq_top.mp ?_⟩
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [LinearMap.finrank_range_of_inj t.coordLinear_injective, finrank_euclideanSpace_fin]
  let Φs : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := LinearEquiv.ofBijective s.coordLinear (hbijective s)
  let Φr : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := LinearEquiv.ofBijective r.coordLinear (hbijective r)
  let L : E ≃ₗ[ℝ] E := Φs.symm.trans Φr
  let T : E ≃L[ℝ] E := L.toContinuousLinearEquiv
  have himg : T '' s.closedSimplex = (L (s.points 0) - r.points 0) +ᵥ r.closedSimplex := by
    rw [← s.image_coordMap_fullSimplex, ← r.image_coordMap_fullSimplex]
    ext z
    simp only [mem_image, mem_vadd_set, vadd_eq_add]
    have hpt (y : EuclideanSpace ℝ (Fin n)) :
        T (s.coordMap y) = (L (s.points 0) - r.points 0) + r.coordMap y := by
      change L (s.points 0 + s.coordLinear y) =
        (L (s.points 0) - r.points 0) + (r.points 0 + r.coordLinear y)
      have hL : L (s.coordLinear y) = r.coordLinear y := by
        change Φr (Φs.symm (Φs y)) = Φr y
        rw [Φs.symm_apply_apply]
      rw [map_add, hL]
      abel
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨r.coordMap y, ⟨y, hy, rfl⟩, (hpt y).symm⟩
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨s.coordMap y, ⟨y, hy, rfl⟩, hpt y⟩
  refine ⟨T, ?_⟩
  rw [himg, isodiametricQuotient_vadd, ← hr_eq]
  exact isodiametricQuotient_eq_of_isRegularSimplex hKreg

/-- No linear bijection `T : E ≃L[ℝ] E` can raise the isodiametric quotient of a full-dimensional
simplex `K ⊆ E` above `√(n + 1) / (n! * 2 ^ (n / 2))`. -/
theorem isodiametricQuotient_image_linearEquiv_le_of_isSimplex {K : Set E} (hK : IsSimplex K)
    (T : E ≃L[ℝ] E) :
    isodiametricQuotient (T '' K) ≤
      Real.sqrt (Module.finrank ℝ E + 1 : ℝ) /
        (((Module.finrank ℝ E).factorial : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) :=
  isodiametricQuotient_le_of_isSimplex
    ((isSimplex_image_linearEquiv T.toLinearEquiv K).mpr hK)

end Simplices

/-! ### 3. The Merino–Schymura reverse isodiametric bound (2020) -/

section MerinoSchymura

private lemma exists_powersetCard_abs_det_ge_of_loewner_matrix {n : ℕ} (hn : 1 ≤ n)
    (u : Fin (n * (n + 1) / 2) → EuclideanSpace ℝ (Fin n))
    (lam : Fin (n * (n + 1) / 2) → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hlam_sum : ∑ j, lam j = n)
    (hmat : ∑ j, lam j • Matrix.vecMulVec (u j).ofLp (u j).ofLp = 1) :
    ∃ S₀ : Set.powersetCard (Fin (n * (n + 1) / 2)) n,
      (((n + 1 : ℝ) / 2) ^ ((n : ℝ) / 2)) / Real.sqrt (Nat.choose (n * (n + 1) / 2) n : ℝ) ≤
        |Matrix.det (Matrix.of fun i j ↦
          (u (Set.powersetCard.ofFinEmbEquiv.symm S₀ j)).ofLp i)| := by
  let m : ℕ := n * (n + 1) / 2
  -- Step 1: Form A with columns √(lam j) • u j so A * Aᵀ = 1 and apply Cauchy–Binet.
  let A : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of fun i j ↦ Real.sqrt (lam j) * (u j).ofLp i
  have hAAT : A * A.transpose = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm (j : Fin m) :
        A a j * A.transpose j b = lam j * ((u j).ofLp a * (u j).ofLp b) := by
      simp only [A, Matrix.transpose_apply, Matrix.of_apply]
      calc Real.sqrt (lam j) * (u j).ofLp a * (Real.sqrt (lam j) * (u j).ofLp b)
          = (Real.sqrt (lam j) * Real.sqrt (lam j)) * ((u j).ofLp a * (u j).ofLp b) := by ring
        _ = lam j * ((u j).ofLp a * (u j).ofLp b) := by rw [Real.mul_self_sqrt (hlam j)]
    simp_rw [hterm]
    have hEntry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M a b) hmat
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.one_apply, mul_comm ((u _).ofLp a) ((u _).ofLp b)] using hEntry
  let subMat (S : Set.powersetCard (Fin m) n) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (u (Set.powersetCard.ofFinEmbEquiv.symm S j)).ofLp i
  have hplucker_sq (S : Set.powersetCard (Fin m) n) :
      TauCeti.plucker A.row S ^ 2 =
        (∏ j ∈ (S : Finset (Fin m)), lam j) * (subMat S).det ^ 2 := by
    rw [TauCeti.plucker_apply]
    let eS := Set.powersetCard.ofFinEmbEquiv.symm S
    have hmat_S : (Matrix.of fun i j ↦ A.row i (eS j)) =
        Matrix.of fun i j ↦ Real.sqrt (lam (eS j)) * subMat S i j := by
      ext i j; simp [A, subMat, eS]
    rw [hmat_S, Matrix.det_mul_row (fun j ↦ Real.sqrt (lam (eS j))) (subMat S), mul_pow,
      ← Finset.prod_pow]
    congr 1
    rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm S lam]
    exact Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt (hlam (eS j))
  have hcb : (1 : ℝ) = ∑ S : Set.powersetCard (Fin m) n,
      (∏ j ∈ (S : Finset (Fin m)), lam j) * (subMat S).det ^ 2 := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).det = 1 := Matrix.det_one
    rw [← hAAT, Matrix.det_mul_transpose_eq_sum_plucker_sq] at h1
    simpa [hplucker_sq] using h1.symm
  -- Step 2: Bound max_S (det (subMat S))^2 below via elementary symmetric sum and Maclaurin.
  have hnm : n ≤ m := by
    have h2 : 2 * n ≤ n * (n + 1) := by nlinarith
    exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
  have hne : (Finset.univ : Finset (Set.powersetCard (Fin m) n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Set.powersetCard.nonempty_iff.mpr (by simpa using hnm)
  obtain ⟨S₀, -, hS₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Set.powersetCard (Fin m) n))
      (fun S ↦ (subMat S).det ^ 2) hne
  have hsum_bound : (1 : ℝ) ≤
      (∑ S : Set.powersetCard (Fin m) n, ∏ j ∈ (S : Finset (Fin m)), lam j) *
        (subMat S₀).det ^ 2 := by
    rw [hcb, Finset.sum_mul]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hS₀_max S (Finset.mem_univ S))
      (Finset.prod_nonneg fun j _ ↦ hlam j)
  let eqv : Set.powersetCard (Fin m) n ≃
      {S : Finset (Fin m) // S ∈ (Finset.univ : Finset (Fin m)).powersetCard n} :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_elem :
      ∑ S : Set.powersetCard (Fin m) n, ∏ j ∈ (S : Finset (Fin m)), lam j =
        elemSymmCurv n lam := by
    refine (Fintype.sum_equiv eqv (fun S ↦ ∏ j ∈ (S : Finset (Fin m)), lam j)
      (fun S ↦ ∏ j ∈ S.1, lam j) fun _ ↦ rfl).trans ?_
    rw [Finset.sum_coe_sort ((Finset.univ : Finset (Fin m)).powersetCard n)
      (fun S ↦ ∏ j ∈ S, lam j), ← elemSymmCurv_def]
  have hmac := maclaurin_normElemSymm (s := 1) (t := n) le_rfl hn hnm hlam
  have hm_cast : (m : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    dsimp [m]
    rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd (by norm_num)]
    push_cast; rfl
  have hnorm1 : normElemSymm 1 lam = 2 / ((n : ℝ) + 1) := by
    rw [normElemSymm_one, hlam_sum, hm_cast]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne, show (n : ℝ) + 1 ≠ 0 by positivity]
  have hnorm_n_le : normElemSymm n lam ≤ (2 / ((n : ℝ) + 1)) ^ n := by
    rw [hnorm1, Nat.cast_one, div_one, Real.rpow_one] at hmac
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (normElemSymm_nonneg n hlam) _)
      hmac (Nat.cast_nonneg n)
    rwa [← Real.rpow_mul (normElemSymm_nonneg n hlam),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
      Real.rpow_natCast] at hpow
  have helem_le : elemSymmCurv n lam ≤
      (Nat.choose m n : ℝ) * (2 / ((n : ℝ) + 1)) ^ n := by
    rw [show elemSymmCurv n lam =
        (Nat.choose m n : ℝ) * normElemSymm n lam by
      rw [normElemSymm_def,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hnm).ne')]]
    exact mul_le_mul_of_nonneg_left hnorm_n_le (Nat.cast_nonneg _)
  -- Step 3: Invert the Maclaurin upper bound and take square roots for S₀.
  have hchoose_pos : (0 : ℝ) < (Nat.choose m n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnm)
  have hdet_sq_ge : (((n : ℝ) + 1) / 2) ^ n / (Nat.choose m n : ℝ) ≤ (subMat S₀).det ^ 2 := by
    have h1 : (1 : ℝ) ≤ (Nat.choose m n : ℝ) * (2 / ((n : ℝ) + 1)) ^ n * (subMat S₀).det ^ 2 :=
      hsum_bound.trans (mul_le_mul_of_nonneg_right (hsum_elem ▸ helem_le) (sq_nonneg _))
    have hpow_pos : (0 : ℝ) < (2 / ((n : ℝ) + 1)) ^ n := by positivity
    have hcancel : (2 / ((n : ℝ) + 1)) ^ n * (((n : ℝ) + 1) / 2) ^ n = 1 := by
      rw [← mul_pow]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [show (2 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / 2) = 1 by field_simp [hne], one_pow]
    have hmul : (2 / ((n : ℝ) + 1)) ^ n * (((n : ℝ) + 1) / 2) ^ n ≤
        (2 / ((n : ℝ) + 1)) ^ n * ((subMat S₀).det ^ 2 * (Nat.choose m n : ℝ)) := by
      rw [hcancel]
      linarith
    exact (div_le_iff₀ hchoose_pos).mpr (le_of_mul_le_mul_left hmul hpow_pos)
  refine ⟨S₀, ?_⟩
  have hsqrt := Real.sqrt_le_sqrt hdet_sq_ge
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_div (by positivity),
    show Real.sqrt ((((n : ℝ) + 1) / 2) ^ n) = (((n + 1 : ℝ) / 2) ^ ((n : ℝ) / 2)) by
      have hbase : 0 ≤ ((n : ℝ) + 1) / 2 := by positivity
      rw [← Real.sqrt_sq (Real.rpow_nonneg hbase ((n : ℝ) / 2)),
        ← Real.rpow_natCast (_ ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul hbase,
        Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]] at hsqrt
  exact hsqrt

/-- **Merino–Schymura reverse isodiametric bound (2020)**: for every `n ≥ 1` and every
full-dimensional convex body `K ⊆ EuclideanSpace ℝ (Fin n)`, there exists a linear bijection `T`
such that `isodiametricQuotient (T '' K) ≥ ((n + 1) / 2) ^ (n / 2) / (√(C(n(n+1)/2, n)) * n!)`. -/
theorem exists_linearEquiv_merino_schymura {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (((n + 1 : ℝ) / 2) ^ ((n : ℝ) / 2)) /
          (Real.sqrt (Nat.choose (n * (n + 1) / 2) n : ℝ) * (n.factorial : ℝ)) ≤
        isodiametricQuotient (T '' K) := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  -- Step 1: Place K' - K' in affine Loewner position so diam K' = 1 and decompose the identity.
  obtain ⟨T, hLoew⟩ := exists_linearEquiv_isAffineLoewnerPosition_sub_self hK
  let K' : Set (EuclideanSpace ℝ (Fin n)) := T '' K
  have hK' : IsConvexBody K' := hK.image_affineEquiv T.toAffineEquiv
  have hK'_diff : IsConvexBody (K' - K') := hK'.differenceBody
  have hsym : -(K' - K') = K' - K' := by
    ext z
    simp only [Set.mem_neg, Set.mem_sub]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [← neg_neg z, ← h]; abel⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [← h]; abel⟩⟩
  have hdiam : Metric.diam K' = 1 := diam_eq_one_of_isAffineLoewnerPosition_sub_self hK' hLoew
  obtain ⟨u, lam, hu, hlam, hlam_sum, hmat⟩ :=
    exists_loewner_decomposition_matrix hK'_diff hsym hLoew
  -- Step 2: Select an n-tuple S₀ of contact points with large determinant.
  obtain ⟨S₀, hdet_abs_ge⟩ :=
    exists_powersetCard_abs_det_ge_of_loewner_matrix hn u lam hlam hlam_sum hmat
  -- Step 3: Apply Zhang's chord-determinant volume bound to the selected chords of K'.
  let eS₀ := Set.powersetCard.ofFinEmbEquiv.symm S₀
  have hmem_diff : ∀ j : Fin n, u (eS₀ j) ∈ K' - K' := fun j ↦ (hu (eS₀ j)).1
  choose z₂ hz₂ z₁ hz₁ hz_sub using fun j ↦ Set.mem_sub.mp (hmem_diff j)
  have hchord := chord_determinant_volume_euclideanSpace hK'.nonempty hK'.isCompact hK'.convex
    z₁ z₂ hz₁ hz₂
  have hmat_chord : Matrix.of (fun i j ↦ (z₂ j - z₁ j) i) =
      Matrix.of (fun i j ↦ (u (eS₀ j)).ofLp i) := by
    ext i j
    change (z₂ j - z₁ j).ofLp i = (u (eS₀ j)).ofLp i
    rw [hz_sub j]
  rw [hmat_chord] at hchord
  refine ⟨T, ?_⟩
  rw [isodiametricQuotient, hdiam, one_pow, div_one]
  refine le_trans ?_ hchord
  rw [← div_div]
  exact div_le_div_of_nonneg_right hdet_abs_ge (Nat.cast_nonneg _)

/-- Makai's reverse isodiametric conjecture holds unconditionally in dimension `1`. -/
theorem makaiReverseIsodiametricConjecture_one : MakaiReverseIsodiametricConjecture 1 := by
  intro K hK
  obtain ⟨T, hT⟩ := exists_linearEquiv_merino_schymura (n := 1) le_rfl hK
  refine ⟨T, ?_⟩
  norm_num at hT ⊢
  rwa [← Real.sqrt_eq_rpow, div_self (Real.sqrt_pos.mpr (by norm_num)).ne']

end MerinoSchymura

end Convex
