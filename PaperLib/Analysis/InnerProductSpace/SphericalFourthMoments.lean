/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Fourth Moments of the Uniform Spherical Measure

This module computes the exact fourth-order moments of linear and bilinear observables under the
uniform probability measure `TauCeti.Probability.uniformSphereMeasure` on the unit sphere of a
finite-dimensional real inner product space `E`:

1. **Orthogonal invariance**: integrals over the unit sphere are invariant under linear isometric
   equivalences `E ≃ₗᵢ[ℝ] E`.
2. **Coordinate-reflection sign cancellation**: reflections across coordinate hyperplanes negate a
   single orthonormal coordinate while fixing all others, so four-fold products of orthonormal
   coordinates integrate to zero unless every index appears an even number of times.
3. **Coordinate permutation invariance** and **$\pi/4$ planar rotation**: swapping coordinates
   preserves pure and mixed fourth moments, while a $\pi/4$ rotation in a coordinate plane relates
   the pure fourth moment to three times the mixed second-by-second moment.
4. **Exact fourth moments and Wick formula**: in dimension `d = finrank ℝ E > 0`, the pure fourth
   moment equals `3 / (d * (d + 2))` and distinct mixed moments equal `1 / (d * (d + 2))`.
5. **Quadratic form squared-norm average**: for any symmetric bilinear map `B : E →ₗ[ℝ] E →ₗ[ℝ] W`
   into a real inner product space `W`,
   `d * (d + 2) * ∫ x, ‖B x x‖ ^ 2 ∂uniformSphereMeasure E` equals
   `‖∑ i, B (b i) (b i)‖ ^ 2 + 2 * ∑ i, ∑ j, ‖B (b i) (b j)‖ ^ 2`,
   and when `Nontrivial E` there exists a unit vector achieving at least the spherical average.

## Main declarations

* `OrthonormalBasis.reflection`: reflection across the orthogonal complement of `b k`.
* `OrthonormalBasis.rotPiDivFour`: planar $\pi/4$ rotation in the `(b i, b j)` plane.
* `TauCeti.Probability.integral_comp_linearIsometryEquiv_uniformSphereMeasure`: orthogonal
  invariance of spherical integrals.
* `TauCeti.Probability.integral_inner_mul_four_eq_zero`: vanishing of odd-multiplicity four-fold
  coordinate moments.
* `TauCeti.Probability.integral_inner_pow_four_eq`,
  `TauCeti.Probability.integral_inner_sq_mul_inner_sq_eq`: permutation invariance of fourth
  moments.
* `TauCeti.Probability.integral_inner_pow_four_eq_three_mul`: the $\pi/4$ rotation identity.
* `TauCeti.Probability.integral_inner_pow_four_uniformSphereMeasure`,
  `TauCeti.Probability.integral_inner_sq_mul_inner_sq_uniformSphereMeasure`,
  `TauCeti.Probability.integral_inner_mul_four_uniformSphereMeasure`: exact fourth-moment formulas.
* `TauCeti.Probability.integral_norm_sq_bilin_uniformSphereMeasure`,
  `TauCeti.Probability.exists_sphere_norm_sq_bilin_ge_integral`: spherical squared-norm average
  and extremal unit-vector bound for symmetric bilinear forms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Module
open scoped ENNReal RealInnerProductSpace

namespace OrthonormalBasis

section Reflection

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection of `E` across the hyperplane orthogonal to the `k`-th orthonormal basis vector
`b k`, sending `b k ↦ -b k` and fixing `b j` for `j ≠ k`. -/
def reflection (b : OrthonormalBasis ι ℝ E) (k : ι) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ b k)ᗮ.reflection

@[simp]
theorem reflection_apply_self (b : OrthonormalBasis ι ℝ E) (k : ι) :
    b.reflection k (b k) = -b k :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg (b k)

@[simp]
theorem reflection_apply_of_ne (b : OrthonormalBasis ι ℝ E) {j k : ι}
    (hjk : j ≠ k) : b.reflection k (b j) = b j := by
  rw [reflection, Submodule.reflection_mem_subspace_eq_self]
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact b.orthonormal.inner_eq_zero hjk.symm

@[simp]
theorem reflection_symm (b : OrthonormalBasis ι ℝ E) (k : ι) :
    (b.reflection k).symm = b.reflection k :=
  Submodule.reflection_symm

@[simp]
theorem inner_reflection_self (b : OrthonormalBasis ι ℝ E) (k : ι) (x : E) :
    ⟪b k, b.reflection k x⟫ = -⟪b k, x⟫ := by
  calc
    ⟪b k, b.reflection k x⟫ = ⟪(b.reflection k).symm (b k), x⟫ := by
      rw [← (b.reflection k).inner_map_map ((b.reflection k).symm (b k)) x,
        LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪-b k, x⟫ := by simp
    _ = -⟪b k, x⟫ := inner_neg_left _ _

@[simp]
theorem inner_reflection_of_ne (b : OrthonormalBasis ι ℝ E) {j k : ι}
    (hjk : j ≠ k) (x : E) : ⟪b j, b.reflection k x⟫ = ⟪b j, x⟫ := by
  calc
    ⟪b j, b.reflection k x⟫ = ⟪(b.reflection k).symm (b j), x⟫ := by
      rw [← (b.reflection k).inner_map_map ((b.reflection k).symm (b j)) x,
        LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪b j, x⟫ := by simp [hjk]

end Reflection

section PlanarRotation

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def rotPiDivFourVec (b : OrthonormalBasis ι ℝ E) (i j : ι) (m : ι) : E :=
  let _ := Classical.decEq ι
  if m = i then (1 / Real.sqrt 2) • (b i + b j)
  else if m = j then (1 / Real.sqrt 2) • (-b i + b j)
  else b m

private lemma orthonormal_rotPiDivFourVec (b : OrthonormalBasis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    Orthonormal ℝ (rotPiDivFourVec b i j) := by
  classical
  rw [orthonormal_iff_ite]
  set c : ℝ := 1 / Real.sqrt 2
  have hc2 : c * c = 1 / 2 := by simp [c, ← sq]
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hb_v (m n : ι) : ⟪b m, rotPiDivFourVec b i j n⟫ =
      if n = i then c * ((if m = i then 1 else 0) + (if m = j then 1 else 0))
      else if n = j then c * (-(if m = i then 1 else 0) + (if m = j then 1 else 0))
      else if m = n then 1 else 0 := by
    by_cases hni : n = i
    · subst hni
      simp only [rotPiDivFourVec, ↓reduceIte, inner_smul_right, inner_add_right, horth, c]
    · by_cases hnj : n = j
      · subst hnj
        simp only [rotPiDivFourVec, hij.symm, ↓reduceIte, inner_smul_right, inner_add_right,
          inner_neg_right, horth, c]
      · simp only [rotPiDivFourVec, hni, hnj, ↓reduceIte, horth]
  intro m n
  rcases eq_or_ne m i with rfl | hmi
  · have hvec : rotPiDivFourVec b m j m = c • (b m + b j) := by simp [rotPiDivFourVec, c]
    rw [hvec, inner_smul_left, inner_add_left, hb_v m n, hb_v j n]
    rcases eq_or_ne n m with rfl | hni
    · simp [hij, hij.symm]; nlinarith [hc2]
    · rcases eq_or_ne n j with rfl | hnj
      · simp [hij, hij.symm]
      · simp [hni, hnj, Ne.symm hni, Ne.symm hnj]
  · rcases eq_or_ne m j with rfl | hmj
    · have hvec : rotPiDivFourVec b i m m = c • (-b i + b m) := by
        simp [rotPiDivFourVec, hij.symm, c]
      rw [hvec, inner_smul_left, inner_add_left, inner_neg_left, hb_v i n, hb_v m n]
      rcases eq_or_ne n i with rfl | hni
      · simp [hij, hij.symm]
      · rcases eq_or_ne n m with rfl | hnj
        · simp [hij, hij.symm]; nlinarith [hc2]
        · simp [hni, hnj, Ne.symm hni, Ne.symm hnj]
    · have hvec : rotPiDivFourVec b i j m = b m := by simp [rotPiDivFourVec, hmi, hmj]
      rw [hvec, hb_v m n]
      rcases eq_or_ne n i with rfl | hni
      · simp [hmi, hmj]
      · rcases eq_or_ne n j with rfl | hnj
        · simp [hij.symm, hmi, hmj]
        · simp [hni, hnj]

private lemma span_rotPiDivFourVec (b : OrthonormalBasis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    ⊤ ≤ Submodule.span ℝ (Set.range (rotPiDivFourVec b i j)) := by
  classical
  set c : ℝ := 1 / Real.sqrt 2
  have hc2 : c * c = 1 / 2 := by simp [c, ← sq]
  rw [← b.toBasis.span_eq, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  change b m ∈ Submodule.span ℝ (Set.range (rotPiDivFourVec b i j))
  have hvi : rotPiDivFourVec b i j i ∈ Submodule.span ℝ (Set.range (rotPiDivFourVec b i j)) :=
    Submodule.subset_span ⟨i, rfl⟩
  have hvj : rotPiDivFourVec b i j j ∈ Submodule.span ℝ (Set.range (rotPiDivFourVec b i j)) :=
    Submodule.subset_span ⟨j, rfl⟩
  by_cases hmi : m = i
  · subst hmi
    have hbi : b m = c • rotPiDivFourVec b m j m - c • rotPiDivFourVec b m j j := by
      simp only [rotPiDivFourVec, hij.symm, ↓reduceIte, smul_add, smul_neg, smul_smul, c, hc2]
      module
    rw [hbi]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hvi) (Submodule.smul_mem _ _ hvj)
  · by_cases hmj : m = j
    · subst hmj
      have hbj : b m = c • rotPiDivFourVec b i m i + c • rotPiDivFourVec b i m m := by
        simp only [rotPiDivFourVec, hij.symm, ↓reduceIte, smul_add, smul_neg, smul_smul, c, hc2]
        module
      rw [hbj]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hvi) (Submodule.smul_mem _ _ hvj)
    · have hbm : b m = rotPiDivFourVec b i j m := by simp [rotPiDivFourVec, hmi, hmj]
      rw [hbm]
      exact Submodule.subset_span ⟨m, rfl⟩

/-- Planar $\pi/4$ rotation in the `(b i, b j)` coordinate plane (`i ≠ j`), sending
`b i ↦ (1 / √2) • (b i + b j)`, `b j ↦ (1 / √2) • (-b i + b j)`, and fixing `b k` for
`k ≠ i, j`. -/
def rotPiDivFour (b : OrthonormalBasis ι ℝ E) {i j : ι} (hij : i ≠ j) : E ≃ₗᵢ[ℝ] E :=
  b.equiv
    (OrthonormalBasis.mk (orthonormal_rotPiDivFourVec b hij) (span_rotPiDivFourVec b hij))
    (Equiv.refl ι)

@[simp]
theorem rotPiDivFour_apply_left (b : OrthonormalBasis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    b.rotPiDivFour hij (b i) = (1 / Real.sqrt 2) • (b i + b j) := by
  classical
  simp [rotPiDivFour, OrthonormalBasis.equiv_apply_basis, OrthonormalBasis.coe_mk,
    rotPiDivFourVec]

@[simp]
theorem rotPiDivFour_apply_right (b : OrthonormalBasis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    b.rotPiDivFour hij (b j) = (1 / Real.sqrt 2) • (-b i + b j) := by
  classical
  simp [rotPiDivFour, OrthonormalBasis.equiv_apply_basis, OrthonormalBasis.coe_mk,
    rotPiDivFourVec, hij.symm]

@[simp]
theorem rotPiDivFour_apply_of_ne (b : OrthonormalBasis ι ℝ E) {i j k : ι} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    b.rotPiDivFour hij (b k) = b k := by
  classical
  simp [rotPiDivFour, OrthonormalBasis.equiv_apply_basis, OrthonormalBasis.coe_mk,
    rotPiDivFourVec, hki, hkj]

theorem inner_rotPiDivFour_left (b : OrthonormalBasis ι ℝ E) {i j : ι} (hij : i ≠ j) (x : E) :
    ⟪b i, b.rotPiDivFour hij x⟫ = (1 / Real.sqrt 2) * (⟪b i, x⟫ - ⟪b j, x⟫) := by
  set c : ℝ := 1 / Real.sqrt 2
  have hc2 : c * c = 1 / 2 := by simp [c, ← sq]
  have hpre : b.rotPiDivFour hij (c • b i - c • b j) = b i := by
    simp only [map_sub, map_smul, b.rotPiDivFour_apply_left hij, b.rotPiDivFour_apply_right hij,
      smul_add, smul_neg, smul_smul, c, hc2]
    module
  calc
    ⟪b i, b.rotPiDivFour hij x⟫ =
        ⟪b.rotPiDivFour hij (c • b i - c • b j), b.rotPiDivFour hij x⟫ := by
      rw [hpre]
    _ = ⟪c • b i - c • b j, x⟫ := (b.rotPiDivFour hij).inner_map_map _ _
    _ = c * (⟪b i, x⟫ - ⟪b j, x⟫) := by
      rw [inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial]
      ring

end PlanarRotation

end OrthonormalBasis

namespace TauCeti.Probability

section InnerHelpers

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_equiv_apply (b : OrthonormalBasis ι ℝ E) (e : ι ≃ ι) (m : ι) (x : E) :
    ⟪b m, (b.equiv b e) x⟫ = ⟪b (e.symm m), x⟫ := by
  calc
    ⟪b m, (b.equiv b e) x⟫ = ⟪(b.equiv b e).symm (b m), x⟫ := by
      rw [← (b.equiv b e).inner_map_map ((b.equiv b e).symm (b m)) x,
        LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪b (e.symm m), x⟫ := by
      rw [b.equiv_symm, b.equiv_apply_basis]

private lemma sum_sq_inner_sphere_eq_one (b : OrthonormalBasis ι ℝ E) (x : sphere (0 : E) 1) :
    ∑ m : ι, ⟪b m, (x : E)⟫ ^ 2 = 1 := by
  have hnorm : ‖b.repr (x : E)‖ ^ 2 = ‖(x : E)‖ ^ 2 := by
    rw [b.repr.norm_map]
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  have h1 : ∑ m : ι, ‖b.repr (x : E) m‖ ^ 2 = ∑ m : ι, ⟪b m, (x : E)⟫ ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [h1, mem_sphere_zero_iff_norm.mp x.2, one_pow] at hnorm
  exact hnorm

private lemma bilin_diag_eq_sum {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (b : OrthonormalBasis ι ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] W) (x : E) :
    B x x = ∑ i, ∑ j, (⟪b i, x⟫ * ⟪b j, x⟫) • B (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr' x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, mul_comm]

end InnerHelpers

section FourthMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal invariance of spherical integrals: composing with a linear isometric equivalence
`T : E ≃ₗᵢ[ℝ] E` preserves integrals against `uniformSphereMeasure E`. -/
theorem integral_comp_linearIsometryEquiv_uniformSphereMeasure
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E ≃ₗᵢ[ℝ] E) {g : sphere (0 : E) 1 → F}
    (hg : AEStronglyMeasurable g (uniformSphereMeasure E)) :
    ∫ x : sphere (0 : E) 1,
        g ⟨T (x : E), by simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
          mem_sphere_zero_iff_norm.mp x.2]⟩
        ∂uniformSphereMeasure E =
      ∫ x : sphere (0 : E) 1, g x ∂uniformSphereMeasure E := by
  let φ : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map T fun x hx ↦ by
      simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] at hx ⊢
      exact hx
  have hφ : Measurable φ := T.continuous.measurable.subtype_map _
  have hmap : (uniformSphereMeasure E).map φ = uniformSphereMeasure E :=
    T.map_uniformSphereMeasure
  have h := (integral_map hφ.aemeasurable (hmap ▸ hg)).symm
  rw [hmap] at h
  exact h

private lemma integrable_of_continuous_uniformSphereMeasure
    {F : Type*} [NormedAddCommGroup F]
    {g : sphere (0 : E) 1 → F} (hg : Continuous g) :
    Integrable g (uniformSphereMeasure E) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma exists_odd_index_of_not_even_pairing {ι : Type*} {i j k l : ι}
    (h : ¬ ((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    ∃ m : ι, (i = m ∧ j ≠ m ∧ k ≠ m ∧ l ≠ m) ∨ (i ≠ m ∧ j = m ∧ k ≠ m ∧ l ≠ m) ∨
      (i ≠ m ∧ j ≠ m ∧ k = m ∧ l ≠ m) ∨ (i ≠ m ∧ j ≠ m ∧ k ≠ m ∧ l = m) ∨
      (i = m ∧ j = m ∧ k = m ∧ l ≠ m) ∨ (i = m ∧ j = m ∧ k ≠ m ∧ l = m) ∨
      (i = m ∧ j ≠ m ∧ k = m ∧ l = m) ∨ (i ≠ m ∧ j = m ∧ k = m ∧ l = m) := by
  by_cases hij : i = j
  · have hkl : k ≠ l := fun hkl ↦ h (Or.inl ⟨hij, hkl⟩)
    refine ⟨k, ?_⟩
    by_cases hik : i = k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hik, hij.symm.trans hik, rfl, Ne.symm hkl⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨hik, fun hjk ↦ hik (hij.trans hjk), rfl, Ne.symm hkl⟩))
  · by_cases hik : i = k
    · by_cases hil : i = l
      · exact ⟨j, Or.inr (Or.inl ⟨hij, rfl, fun hkj ↦ hij (hik.trans hkj),
          fun hlj ↦ hij (hil.trans hlj)⟩)⟩
      · have hjl : j ≠ l := fun hjl ↦ h (Or.inr (Or.inl ⟨hik, hjl⟩))
        exact ⟨j, Or.inr (Or.inl ⟨hij, rfl, fun hkj ↦ hij (hik.trans hkj), Ne.symm hjl⟩)⟩
    · by_cases hil : i = l
      · have hjk : j ≠ k := fun hjk ↦ h (Or.inr (Or.inr ⟨hil, hjk⟩))
        exact ⟨j, Or.inr (Or.inl ⟨hij, rfl, Ne.symm hjk, fun hlj ↦ hij (hil.trans hlj)⟩)⟩
      · exact ⟨i, Or.inl ⟨rfl, Ne.symm hij, Ne.symm hik, Ne.symm hil⟩⟩

/-- Coordinate-reflection sign cancellation: the spherical integral of a four-fold product of
orthonormal coordinates vanishes unless the four indices partition into two equal pairs. -/
theorem integral_inner_mul_four_eq_zero {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {i j k l : ι}
    (h : ¬ ((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    ∫ x : sphere (0 : E) 1,
        ⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫ * ⟪b k, (x : E)⟫ * ⟪b l, (x : E)⟫
        ∂uniformSphereMeasure E = 0 := by
  obtain ⟨m, hm⟩ := exists_odd_index_of_not_even_pairing h
  have hinv := integral_comp_linearIsometryEquiv_uniformSphereMeasure (b.reflection m)
    (g := fun x : sphere (0 : E) 1 ↦
      ⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫ * ⟪b k, (x : E)⟫ * ⟪b l, (x : E)⟫)
    (by fun_prop)
  have hneg : ∫ x : sphere (0 : E) 1,
      ⟪b i, b.reflection m (x : E)⟫ * ⟪b j, b.reflection m (x : E)⟫ *
        ⟪b k, b.reflection m (x : E)⟫ * ⟪b l, b.reflection m (x : E)⟫
      ∂uniformSphereMeasure E =
    -∫ x : sphere (0 : E) 1,
      ⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫ * ⟪b k, (x : E)⟫ * ⟪b l, (x : E)⟫
      ∂uniformSphereMeasure E := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rcases hm with ⟨rfl, h1, h2, h3⟩ | ⟨h1, rfl, h2, h3⟩ | ⟨h1, h2, rfl, h3⟩ |
      ⟨h1, h2, h3, rfl⟩ | ⟨rfl, rfl, rfl, h1⟩ | ⟨rfl, rfl, h1, rfl⟩ |
      ⟨rfl, h1, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl⟩
    · simp only [b.inner_reflection_self, b.inner_reflection_of_ne h1,
        b.inner_reflection_of_ne h2, b.inner_reflection_of_ne h3]; ring
    · simp only [b.inner_reflection_self, b.inner_reflection_of_ne h1,
        b.inner_reflection_of_ne h2, b.inner_reflection_of_ne h3]; ring
    · simp only [b.inner_reflection_self, b.inner_reflection_of_ne h1,
        b.inner_reflection_of_ne h2, b.inner_reflection_of_ne h3]; ring
    · simp only [b.inner_reflection_self, b.inner_reflection_of_ne h1,
        b.inner_reflection_of_ne h2, b.inner_reflection_of_ne h3]; ring
    · simp only [b.inner_reflection_self, b.inner_reflection_of_ne h1]; ring
    · simp only [b.inner_reflection_self, b.inner_reflection_of_ne h1]; ring
    · simp only [b.inner_reflection_self, b.inner_reflection_of_ne h1]; ring
    · simp only [b.inner_reflection_self, b.inner_reflection_of_ne h1]; ring
  linarith

/-- Coordinate permutation invariance for pure fourth moments: `∫ x, ⟪b i, x⟫ ^ 4` is
independent of the orthonormal basis index `i`. -/
theorem integral_inner_pow_four_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (i j : ι) :
    ∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ ^ 4 ∂uniformSphereMeasure E =
      ∫ x : sphere (0 : E) 1, ⟪b j, (x : E)⟫ ^ 4 ∂uniformSphereMeasure E := by
  classical
  let T := b.equiv b (Equiv.swap i j)
  have h := integral_comp_linearIsometryEquiv_uniformSphereMeasure T
    (g := fun x : sphere (0 : E) 1 ↦ ⟪b i, (x : E)⟫ ^ 4) (by fun_prop)
  simpa [T, inner_equiv_apply] using h.symm

/-- Coordinate permutation invariance for mixed second-by-second moments: for `i ≠ j` and
`i' ≠ j'`, `∫ x, ⟪b i, x⟫ ^ 2 * ⟪b j, x⟫ ^ 2 = ∫ x, ⟪b i', x⟫ ^ 2 * ⟪b j', x⟫ ^ 2`. -/
theorem integral_inner_sq_mul_inner_sq_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {i j i' j' : ι} (hij : i ≠ j) (hij' : i' ≠ j') :
    ∫ x : sphere (0 : E) 1,
        ⟪b i, (x : E)⟫ ^ 2 * ⟪b j, (x : E)⟫ ^ 2 ∂uniformSphereMeasure E =
      ∫ x : sphere (0 : E) 1,
        ⟪b i', (x : E)⟫ ^ 2 * ⟪b j', (x : E)⟫ ^ 2 ∂uniformSphereMeasure E := by
  classical
  let e₁ := Equiv.swap i i'
  have he₁i' : e₁ i' = i := Equiv.swap_apply_right i i'
  have he₁j' : e₁ j' ≠ i := by
    rw [← he₁i']
    exact e₁.injective.ne hij'.symm
  let e₂ := Equiv.swap j (e₁ j')
  have he₂i : e₂ i = i := Equiv.swap_apply_of_ne_of_ne hij he₁j'.symm
  have he₂j' : e₂ (e₁ j') = j := Equiv.swap_apply_right j (e₁ j')
  let e := e₁.trans e₂
  have hei : e.symm i = i' := e.symm_apply_eq.mpr (by simp [e, he₁i', he₂i])
  have hej : e.symm j = j' := e.symm_apply_eq.mpr (by simp [e, he₂j'])
  let T := b.equiv b e
  have h := integral_comp_linearIsometryEquiv_uniformSphereMeasure T
    (g := fun x : sphere (0 : E) 1 ↦ ⟪b i, (x : E)⟫ ^ 2 * ⟪b j, (x : E)⟫ ^ 2) (by fun_prop)
  simpa [T, inner_equiv_apply, hei, hej] using h.symm

/-- Planar $\pi/4$ rotation relation: for `i ≠ j`, the pure fourth moment equals three times the
mixed second-by-second moment. -/
theorem integral_inner_pow_four_eq_three_mul {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    ∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ ^ 4 ∂uniformSphereMeasure E =
      3 * ∫ x : sphere (0 : E) 1,
        ⟪b i, (x : E)⟫ ^ 2 * ⟪b j, (x : E)⟫ ^ 2 ∂uniformSphereMeasure E := by
  let μ := uniformSphereMeasure E
  let R := b.rotPiDivFour hij
  have hrot : ∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ ^ 4 ∂μ =
      ∫ x : sphere (0 : E) 1,
        ((1 / Real.sqrt 2) * (⟪b i, (x : E)⟫ - ⟪b j, (x : E)⟫)) ^ 4 ∂μ := by
    have h := (integral_comp_linearIsometryEquiv_uniformSphereMeasure R
      (g := fun x : sphere (0 : E) 1 ↦ ⟪b i, (x : E)⟫ ^ 4) (by fun_prop)).symm
    refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
    dsimp only [R]
    rw [b.inner_rotPiDivFour_left hij]
  have hpow4 : (1 / Real.sqrt 2 : ℝ) ^ 4 = 1 / 4 := by
    have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by norm_num
    calc
      (1 / Real.sqrt 2 : ℝ) ^ 4 = ((1 / Real.sqrt 2 : ℝ) ^ 2) ^ 2 := by ring
      _ = (1 / 2 : ℝ) ^ 2 := by rw [hsq]
      _ = 1 / 4 := by norm_num
  have hexpand : ∫ x : sphere (0 : E) 1,
      ((1 / Real.sqrt 2) * (⟪b i, (x : E)⟫ - ⟪b j, (x : E)⟫)) ^ 4 ∂μ =
    (1 / 4 : ℝ) * (∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ ^ 4 ∂μ) -
      (∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ ^ 3 * ⟪b j, (x : E)⟫ ∂μ) +
      (3 / 2 : ℝ) * (∫ x : sphere (0 : E) 1,
        ⟪b i, (x : E)⟫ ^ 2 * ⟪b j, (x : E)⟫ ^ 2 ∂μ) -
      (∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫ ^ 3 ∂μ) +
      (1 / 4 : ℝ) * (∫ x : sphere (0 : E) 1, ⟪b j, (x : E)⟫ ^ 4 ∂μ) := by
    have hcongr : ∫ x : sphere (0 : E) 1,
        ((1 / Real.sqrt 2) * (⟪b i, (x : E)⟫ - ⟪b j, (x : E)⟫)) ^ 4 ∂μ =
      ∫ x : sphere (0 : E) 1,
        ((1 / 4 : ℝ) * ⟪b i, (x : E)⟫ ^ 4 - ⟪b i, (x : E)⟫ ^ 3 * ⟪b j, (x : E)⟫ +
          (3 / 2 : ℝ) * (⟪b i, (x : E)⟫ ^ 2 * ⟪b j, (x : E)⟫ ^ 2) -
          ⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫ ^ 3 +
          (1 / 4 : ℝ) * ⟪b j, (x : E)⟫ ^ 4) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      calc
        ((1 / Real.sqrt 2) * (⟪b i, (x : E)⟫ - ⟪b j, (x : E)⟫)) ^ 4 =
          (1 / Real.sqrt 2 : ℝ) ^ 4 * (⟪b i, (x : E)⟫ - ⟪b j, (x : E)⟫) ^ 4 := mul_pow _ _ 4
        _ = (1 / 4 : ℝ) * (⟪b i, (x : E)⟫ - ⟪b j, (x : E)⟫) ^ 4 := by rw [hpow4]
        _ = _ := by ring
    rw [hcongr,
      integral_add (integrable_of_continuous_uniformSphereMeasure (by fun_prop))
        (integrable_of_continuous_uniformSphereMeasure (by fun_prop)),
      integral_sub (integrable_of_continuous_uniformSphereMeasure (by fun_prop))
        (integrable_of_continuous_uniformSphereMeasure (by fun_prop)),
      integral_add (integrable_of_continuous_uniformSphereMeasure (by fun_prop))
        (integrable_of_continuous_uniformSphereMeasure (by fun_prop)),
      integral_sub (integrable_of_continuous_uniformSphereMeasure (by fun_prop))
        (integrable_of_continuous_uniformSphereMeasure (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hodd1 : ∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ ^ 3 * ⟪b j, (x : E)⟫ ∂μ = 0 := by
    have h := integral_inner_mul_four_eq_zero b (i := i) (j := i) (k := i) (l := j)
      (by simp [hij])
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans h
    ring
  have hodd2 : ∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫ ^ 3 ∂μ = 0 := by
    have h := integral_inner_mul_four_eq_zero b (i := i) (j := j) (k := j) (l := j)
      (by simp [hij])
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans h
    ring
  have heq4 : ∫ x : sphere (0 : E) 1, ⟪b j, (x : E)⟫ ^ 4 ∂μ =
      ∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ ^ 4 ∂μ :=
    (integral_inner_pow_four_eq b i j).symm
  linarith

/-- Exact pure fourth moment of a coordinate projection under `uniformSphereMeasure E`:
`∫ x, ⟪b i, x⟫ ^ 4 = 3 / (d * (d + 2))` where `d = finrank ℝ E`. -/
theorem integral_inner_pow_four_uniformSphereMeasure {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (i : ι) :
    ∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ ^ 4 ∂uniformSphereMeasure E =
      3 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2)) := by
  classical
  let μ := uniformSphereMeasure E
  have hnt : Nontrivial E := ⟨⟨b i, 0, b.orthonormal.ne_zero i⟩⟩
  set I₄ : ℝ := ∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ ^ 4 ∂μ
  have hint (m n : ι) : Integrable (fun x : sphere (0 : E) 1 ↦
      ⟪b m, (x : E)⟫ ^ 2 * ⟪b n, (x : E)⟫ ^ 2) μ :=
    integrable_of_continuous_uniformSphereMeasure (by fun_prop)
  have hsum_one : ∑ m : ι, ∑ n : ι,
      ∫ x : sphere (0 : E) 1, ⟪b m, (x : E)⟫ ^ 2 * ⟪b n, (x : E)⟫ ^ 2 ∂μ = 1 := by
    have hpt : ∀ x : sphere (0 : E) 1,
        ∑ m : ι, ∑ n : ι, ⟪b m, (x : E)⟫ ^ 2 * ⟪b n, (x : E)⟫ ^ 2 = 1 := fun x ↦ by
      rw [← Finset.sum_mul_sum, sum_sq_inner_sphere_eq_one b x, one_mul]
    calc
      ∑ m : ι, ∑ n : ι,
          ∫ x : sphere (0 : E) 1, ⟪b m, (x : E)⟫ ^ 2 * ⟪b n, (x : E)⟫ ^ 2 ∂μ =
        ∑ m : ι, ∫ x : sphere (0 : E) 1,
          ∑ n : ι, ⟪b m, (x : E)⟫ ^ 2 * ⟪b n, (x : E)⟫ ^ 2 ∂μ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        exact (integral_finsetSum _ fun n _ ↦ hint m n).symm
      _ = ∫ x : sphere (0 : E) 1,
          ∑ m : ι, ∑ n : ι, ⟪b m, (x : E)⟫ ^ 2 * ⟪b n, (x : E)⟫ ^ 2 ∂μ := by
        exact (integral_finsetSum _ fun m _ ↦
          integrable_finsetSum _ fun n _ ↦ hint m n).symm
      _ = ∫ _ : sphere (0 : E) 1, (1 : ℝ) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = 1 := by simp [μ]
  have hterm (m n : ι) :
      3 * ∫ x : sphere (0 : E) 1, ⟪b m, (x : E)⟫ ^ 2 * ⟪b n, (x : E)⟫ ^ 2 ∂μ =
        (if n = m then 2 * I₄ else 0) + I₄ := by
    by_cases hnm : n = m
    · subst hnm
      have hpow : ∫ x : sphere (0 : E) 1, ⟪b n, (x : E)⟫ ^ 2 * ⟪b n, (x : E)⟫ ^ 2 ∂μ = I₄ := by
        calc
          ∫ x : sphere (0 : E) 1, ⟪b n, (x : E)⟫ ^ 2 * ⟪b n, (x : E)⟫ ^ 2 ∂μ =
            ∫ x : sphere (0 : E) 1, ⟪b n, (x : E)⟫ ^ 4 ∂μ := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
              ring
          _ = I₄ := integral_inner_pow_four_eq b n i
      rw [hpow]
      simp; ring
    · rw [← integral_inner_pow_four_eq_three_mul b (Ne.symm hnm),
        integral_inner_pow_four_eq b m i]
      simp [hnm, I₄, μ]
  set d : ℕ := Fintype.card ι
  have hfin : finrank ℝ E = d := finrank_eq_card_basis b.toBasis
  have hd_pos : 0 < d := Fintype.card_pos_iff.mpr ⟨i⟩
  have hd_ne : (d : ℝ) * ((d : ℝ) + 2) ≠ 0 := by positivity
  have hmul : (d : ℝ) * ((d : ℝ) + 2) * I₄ = 3 := by
    calc
      (d : ℝ) * ((d : ℝ) + 2) * I₄ = ∑ _m : ι, (2 * I₄ + (d : ℝ) * I₄) := by
        simp [d]; ring
      _ = ∑ m : ι, ∑ n : ι, ((if n = m then 2 * I₄ else 0) + I₄) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ m (fun _ ↦ 2 * I₄)]
        simp [d]
      _ = ∑ m : ι, ∑ n : ι,
          3 * ∫ x : sphere (0 : E) 1, ⟪b m, (x : E)⟫ ^ 2 * ⟪b n, (x : E)⟫ ^ 2 ∂μ := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ (hterm m n).symm
      _ = 3 * ∑ m : ι, ∑ n : ι,
          ∫ x : sphere (0 : E) 1, ⟪b m, (x : E)⟫ ^ 2 * ⟪b n, (x : E)⟫ ^ 2 ∂μ := by
        simp_rw [← Finset.mul_sum]
      _ = 3 := by rw [hsum_one, mul_one]
  rw [hfin]
  exact eq_div_of_mul_eq hd_ne (by linarith [hmul])

/-- Exact mixed second-by-second fourth moment for distinct orthonormal coordinates `i ≠ j`:
`∫ x, ⟪b i, x⟫ ^ 2 * ⟪b j, x⟫ ^ 2 = 1 / (d * (d + 2))` where `d = finrank ℝ E`. -/
theorem integral_inner_sq_mul_inner_sq_uniformSphereMeasure {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    ∫ x : sphere (0 : E) 1,
        ⟪b i, (x : E)⟫ ^ 2 * ⟪b j, (x : E)⟫ ^ 2 ∂uniformSphereMeasure E =
      1 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2)) := by
  have h1 := integral_inner_pow_four_eq_three_mul b hij
  have h2 := integral_inner_pow_four_uniformSphereMeasure b i
  have h3 : 3 * ∫ x : sphere (0 : E) 1,
      ⟪b i, (x : E)⟫ ^ 2 * ⟪b j, (x : E)⟫ ^ 2 ∂uniformSphereMeasure E =
      3 * (1 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2))) := by
    rw [← h1, h2]
    ring
  exact mul_left_cancel₀ (by norm_num) h3

/-- Isotropic fourth-moment (Wick) formula in orthonormal coordinates:
`∫ x, ⟪b i, x⟫ * ⟪b j, x⟫ * ⟪b k, x⟫ * ⟪b l, x⟫` equals
`(δ_{ij}δ_{kl} + δ_{ik}δ_{jl} + δ_{il}δ_{jk}) / (d * (d + 2))`. -/
theorem integral_inner_mul_four_uniformSphereMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (i j k l : ι) :
    ∫ x : sphere (0 : E) 1,
        ⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫ * ⟪b k, (x : E)⟫ * ⟪b l, (x : E)⟫
        ∂uniformSphereMeasure E =
      (if i = j ∧ k = l then 1 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2)) else 0) +
      (if i = k ∧ j = l then 1 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2)) else 0) +
      (if i = l ∧ j = k then 1 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2)) else 0) := by
  set c₄ : ℝ := 1 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2))
  have hc4 : c₄ = 1 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2)) := rfl
  by_cases h : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hik : i = k
      · subst hik
        have h4 : ∫ x : sphere (0 : E) 1,
            ⟪b i, (x : E)⟫ * ⟪b i, (x : E)⟫ * ⟪b i, (x : E)⟫ * ⟪b i, (x : E)⟫
            ∂uniformSphereMeasure E = 3 * c₄ := by
          calc
            _ = ∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ ^ 4 ∂uniformSphereMeasure E := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); ring
            _ = 3 * c₄ := by rw [integral_inner_pow_four_uniformSphereMeasure b i]; rw [hc4]; ring
        rw [h4]
        simp [hc4]
        ring
      · have h22 : ∫ x : sphere (0 : E) 1,
            ⟪b i, (x : E)⟫ * ⟪b i, (x : E)⟫ * ⟪b k, (x : E)⟫ * ⟪b k, (x : E)⟫
            ∂uniformSphereMeasure E = c₄ := by
          calc
            _ = ∫ x : sphere (0 : E) 1,
                ⟪b i, (x : E)⟫ ^ 2 * ⟪b k, (x : E)⟫ ^ 2 ∂uniformSphereMeasure E := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); ring
            _ = c₄ := integral_inner_sq_mul_inner_sq_uniformSphereMeasure b hik
        rw [h22]
        simp [hik, hc4]
    · by_cases hij : i = j
      · subst hij
        have h4 : ∫ x : sphere (0 : E) 1,
            ⟪b i, (x : E)⟫ * ⟪b i, (x : E)⟫ * ⟪b i, (x : E)⟫ * ⟪b i, (x : E)⟫
            ∂uniformSphereMeasure E = 3 * c₄ := by
          calc
            _ = ∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ ^ 4 ∂uniformSphereMeasure E := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); ring
            _ = 3 * c₄ := by rw [integral_inner_pow_four_uniformSphereMeasure b i]; rw [hc4]; ring
        rw [h4]
        simp [hc4]
        ring
      · have h22 : ∫ x : sphere (0 : E) 1,
            ⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫ * ⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫
            ∂uniformSphereMeasure E = c₄ := by
          calc
            _ = ∫ x : sphere (0 : E) 1,
                ⟪b i, (x : E)⟫ ^ 2 * ⟪b j, (x : E)⟫ ^ 2 ∂uniformSphereMeasure E := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); ring
            _ = c₄ := integral_inner_sq_mul_inner_sq_uniformSphereMeasure b hij
        rw [h22]
        simp [hij, hc4]
    · by_cases hij : i = j
      · subst hij
        have h4 : ∫ x : sphere (0 : E) 1,
            ⟪b i, (x : E)⟫ * ⟪b i, (x : E)⟫ * ⟪b i, (x : E)⟫ * ⟪b i, (x : E)⟫
            ∂uniformSphereMeasure E = 3 * c₄ := by
          calc
            _ = ∫ x : sphere (0 : E) 1, ⟪b i, (x : E)⟫ ^ 4 ∂uniformSphereMeasure E := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); ring
            _ = 3 * c₄ := by rw [integral_inner_pow_four_uniformSphereMeasure b i]; rw [hc4]; ring
        rw [h4]
        simp [hc4]
        ring
      · have h22 : ∫ x : sphere (0 : E) 1,
            ⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫ * ⟪b j, (x : E)⟫ * ⟪b i, (x : E)⟫
            ∂uniformSphereMeasure E = c₄ := by
          calc
            _ = ∫ x : sphere (0 : E) 1,
                ⟪b i, (x : E)⟫ ^ 2 * ⟪b j, (x : E)⟫ ^ 2 ∂uniformSphereMeasure E := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); ring
            _ = c₄ := integral_inner_sq_mul_inner_sq_uniformSphereMeasure b hij
        rw [h22]
        simp [hij, Ne.symm hij, hc4]
  · rw [integral_inner_mul_four_eq_zero b h]
    push Not at h
    rcases h with ⟨h1, h2, h3⟩
    rw [ite_eq_right_iff.mpr fun ⟨a, b⟩ ↦ (h1 a b).elim,
      ite_eq_right_iff.mpr fun ⟨a, b⟩ ↦ (h2 a b).elim,
      ite_eq_right_iff.mpr fun ⟨a, b⟩ ↦ (h3 a b).elim]
    norm_num

private lemma sum_four_pairing_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, if i = j ∧ k = l then f i j k l else 0) =
      ∑ i, ∑ k, f i i k k := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ j, ∑ k, ∑ l, (if i = j ∧ k = l then f i j k l else 0) =
      ∑ j, ∑ k, (if i = j then f i j k k else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hij : i = j <;> simp [hij]
    _ = ∑ k, ∑ j, (if i = j then f i j k k else 0) := Finset.sum_comm
    _ = ∑ k, f i i k k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp

private lemma sum_four_pairing_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, if i = k ∧ j = l then f i j k l else 0) =
      ∑ i, ∑ j, f i j i j := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    ∑ k, ∑ l, (if i = k ∧ j = l then f i j k l else 0) =
      ∑ k, (if i = k then f i j k j else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hik : i = k <;> simp [hik]
    _ = f i j i j := by simp

private lemma sum_four_pairing_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, if i = l ∧ j = k then f i j k l else 0) =
      ∑ i, ∑ j, f i j j i := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    ∑ k, ∑ l, (if i = l ∧ j = k then f i j k l else 0) =
      ∑ k, (if j = k then f i j k i else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hjk : j = k <;> simp [hjk]
    _ = f i j j i := by simp

/-- Spherical fourth-moment identity for symmetric bilinear forms: for any real inner product
space `W` and symmetric bilinear map `B : E →ₗ[ℝ] E →ₗ[ℝ] W`,
`d * (d + 2) * ∫ x, ‖B x x‖ ^ 2 ∂uniformSphereMeasure E` equals
`‖∑ i, B (b i) (b i)‖ ^ 2 + 2 * ∑ i, ∑ j, ‖B (b i) (b j)‖ ^ 2`, holding in all dimensions
(including `d = 0`). -/
theorem integral_norm_sq_bilin_uniformSphereMeasure
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] W) (hB : ∀ u v, B u v = B v u) :
    (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) *
        ∫ x : sphere (0 : E) 1, ‖B (x : E) (x : E)‖ ^ 2 ∂uniformSphereMeasure E =
      ‖∑ i, B (b i) (b i)‖ ^ 2 + 2 * ∑ i, ∑ j, ‖B (b i) (b j)‖ ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have hfin : finrank ℝ E = 0 := by rw [finrank_eq_card_basis b.toBasis, Fintype.card_eq_zero]
    simp [hfin]
  · let μ := uniformSphereMeasure E
    set d : ℝ := (finrank ℝ E : ℝ)
    set c₄ : ℝ := 1 / (d * (d + 2))
    have hd_pos : 0 < finrank ℝ E := by
      rw [finrank_eq_card_basis b.toBasis]
      exact Fintype.card_pos_iff.mpr ⟨i₀⟩
    have hd_ne : d * (d + 2) ≠ 0 := by positivity
    let f : ι → ι → ι → ι → ℝ := fun i j k l ↦ ⟪B (b i) (b j), B (b k) (b l)⟫
    have hnorm_exp (x : E) : ‖B x x‖ ^ 2 =
        ∑ i, ∑ j, ∑ k, ∑ l,
          (⟪b i, x⟫ * ⟪b j, x⟫ * ⟪b k, x⟫ * ⟪b l, x⟫) * f i j k l := by
      rw [← real_inner_self_eq_norm_sq, bilin_diag_eq_sum b B x]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial, f]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [real_inner_comm (B (b k) (b l)) (B (b i) (b j))]
      ring
    have hint (i j k l : ι) : Integrable (fun x : sphere (0 : E) 1 ↦
        (⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫ * ⟪b k, (x : E)⟫ * ⟪b l, (x : E)⟫) * f i j k l) μ :=
      integrable_of_continuous_uniformSphereMeasure (by fun_prop)
    have hint_eq : ∫ x : sphere (0 : E) 1, ‖B (x : E) (x : E)‖ ^ 2 ∂μ =
        c₄ * (‖∑ i, B (b i) (b i)‖ ^ 2 + 2 * ∑ i, ∑ j, ‖B (b i) (b j)‖ ^ 2) := by
      calc
        ∫ x : sphere (0 : E) 1, ‖B (x : E) (x : E)‖ ^ 2 ∂μ =
          ∫ x : sphere (0 : E) 1, ∑ i, ∑ j, ∑ k, ∑ l,
            (⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫ * ⟪b k, (x : E)⟫ * ⟪b l, (x : E)⟫) * f i j k l ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hnorm_exp x)
        _ = ∑ i, ∑ j, ∑ k, ∑ l,
            (∫ x : sphere (0 : E) 1,
              ⟪b i, (x : E)⟫ * ⟪b j, (x : E)⟫ * ⟪b k, (x : E)⟫ * ⟪b l, (x : E)⟫ ∂μ) *
              f i j k l := by
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
            integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint i j k l]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
            integrable_finsetSum _ fun l _ ↦ hint i j k l]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint i j k l]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_finsetSum _ fun l _ ↦ hint i j k l]
          refine Finset.sum_congr rfl fun l _ ↦ integral_mul_const _ _
        _ = ∑ i, ∑ j, ∑ k, ∑ l,
            ((if i = j ∧ k = l then c₄ * f i j k l else 0) +
             (if i = k ∧ j = l then c₄ * f i j k l else 0) +
             (if i = l ∧ j = k then c₄ * f i j k l else 0)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [integral_inner_mul_four_uniformSphereMeasure b i j k l]
          have hc4_eq : 1 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2)) = c₄ := rfl
          rw [hc4_eq]
          split_ifs <;> ring
        _ = (∑ i, ∑ j, ∑ k, ∑ l, if i = j ∧ k = l then c₄ * f i j k l else 0) +
            (∑ i, ∑ j, ∑ k, ∑ l, if i = k ∧ j = l then c₄ * f i j k l else 0) +
            (∑ i, ∑ j, ∑ k, ∑ l, if i = l ∧ j = k then c₄ * f i j k l else 0) := by
          simp_rw [Finset.sum_add_distrib]
        _ = (∑ i, ∑ k, c₄ * f i i k k) + (∑ i, ∑ j, c₄ * f i j i j) +
            (∑ i, ∑ j, c₄ * f i j j i) := by
          rw [sum_four_pairing_one, sum_four_pairing_two, sum_four_pairing_three]
        _ = c₄ * (‖∑ i, B (b i) (b i)‖ ^ 2 + 2 * ∑ i, ∑ j, ‖B (b i) (b j)‖ ^ 2) := by
          have hs1 : ∑ i, ∑ k, f i i k k = ‖∑ i, B (b i) (b i)‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq]
            simp only [sum_inner, inner_sum, f]
            exact Finset.sum_comm
          have hs2 : ∑ i, ∑ j, f i j i j = ∑ i, ∑ j, ‖B (b i) (b j)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            exact real_inner_self_eq_norm_sq (B (b i) (b j))
          have hs3 : ∑ i, ∑ j, f i j j i = ∑ i, ∑ j, ‖B (b i) (b j)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [f, hB (b j) (b i), real_inner_self_eq_norm_sq]
          simp_rw [← Finset.mul_sum, hs1, hs2, hs3]
          ring
    rw [hint_eq]
    calc
      d * (d + 2) * (c₄ * (‖∑ i, B (b i) (b i)‖ ^ 2 + 2 * ∑ i, ∑ j, ‖B (b i) (b j)‖ ^ 2)) =
        (d * (d + 2) * c₄) * (‖∑ i, B (b i) (b i)‖ ^ 2 + 2 * ∑ i, ∑ j, ‖B (b i) (b j)‖ ^ 2) := by
        ring
      _ = ‖∑ i, B (b i) (b i)‖ ^ 2 + 2 * ∑ i, ∑ j, ‖B (b i) (b j)‖ ^ 2 := by
        rw [mul_one_div_cancel hd_ne, one_mul]

/-- Existence of a unit vector where the squared norm of a bilinear form on the diagonal is at
least its spherical average under `uniformSphereMeasure E` (when `Nontrivial E`). -/
theorem exists_sphere_norm_sq_bilin_ge_integral [Nontrivial E]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] W) :
    ∃ u : sphere (0 : E) 1,
      (∫ x : sphere (0 : E) 1, ‖B (x : E) (x : E)‖ ^ 2 ∂uniformSphereMeasure E) ≤
        ‖B (u : E) (u : E)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have hB_cont : Continuous (fun x : E ↦ B x x) := by
    have heq : (fun x : E ↦ B x x) =
        fun x : E ↦ ∑ i, ∑ j, (⟪b i, x⟫ * ⟪b j, x⟫) • B (b i) (b j) :=
      funext (bilin_diag_eq_sum b B)
    rw [heq]
    fun_prop
  have hcont : Continuous (fun x : sphere (0 : E) 1 ↦ ‖B (x : E) (x : E)‖ ^ 2) :=
    (hB_cont.comp continuous_subtype_val).norm.pow 2
  have hne : Nonempty (sphere (0 : E) 1) :=
    ⟨⟨b ⟨0, finrank_pos⟩, by simp⟩⟩
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨u, ?_⟩
  calc
    ∫ x : sphere (0 : E) 1, ‖B (x : E) (x : E)‖ ^ 2 ∂uniformSphereMeasure E ≤
      ∫ _ : sphere (0 : E) 1, ‖B (u : E) (u : E)‖ ^ 2 ∂uniformSphereMeasure E :=
      integral_mono (integrable_of_continuous_uniformSphereMeasure hcont) (integrable_const _)
        (fun x ↦ hu (Set.mem_univ x))
    _ = ‖B (u : E) (u : E)‖ ^ 2 := by simp

end FourthMoments

end TauCeti.Probability
