/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.SimsonLine
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Geometry.Euclidean.Angle.Sphere

/-!
# Steiner's Circumcircle Isogonal Conjugates at Infinity

This module develops affine lines directed toward points of a projectivized translation space and
Steiner's planar theory of isogonal conjugates at infinity for points on the circumcircle of an
affine triangle. Specifically, for a triangle `t` in a two-dimensional Euclidean plane and a point
`p` on `t.circumsphere`, reflecting the secant lines `line[ℝ, t.points i, p]` (`p ≠ t.points i`)
across the interior angle-bisector lines `t.angleBisectorLine i` yields parallel affine lines with
a common one-dimensional direction subspace, defining `Affine.Triangle.isogonalAtInfinity`. We also
establish vertex sideline specialization, antipodal diameter orthogonality, an explicit complex
unit-circle square-root formula, and planar benchmarks on
`EuclideanGeometry.unitCircleRightTriangle`.

All results are proved under standard Lean axioms.

## Main definitions

* `EuclideanGeometry.lineToInfinity`: affine line through a point `p` with projective direction
  `d.submodule`.
* `Affine.Triangle.isogonalAtInfinity`: Steiner's isogonal conjugate at infinity for a point on
  the circumcircle of a planar triangle.

## Main results

* `EuclideanGeometry.mem_lineToInfinity_self`, `EuclideanGeometry.direction_lineToInfinity`,
  `EuclideanGeometry.finrank_direction_lineToInfinity`, `EuclideanGeometry.mem_lineToInfinity_iff`:
  incidence, direction, rank, and displacement API for affine lines in projective directions.
* `Affine.Triangle.exists_ne_point`,
  `Affine.Triangle.direction_map_reflection_angleBisectorLine_line_eq`,
  `Affine.Triangle.finrank_iSup_direction_map_reflection_angleBisectorLine`: Steiner's vertex
  independence of reflected circumcircle secants.
* `Affine.Triangle.direction_map_reflection_angleBisectorLine_line`,
  `Affine.Triangle.parallel_map_reflection_angleBisectorLine_lineToInfinity`,
  `Affine.Triangle.submodule_isogonalAtInfinity_point`,
  `Affine.Triangle.isOrtho_submodule_isogonalAtInfinity_of_isDiameter`: secant parallelism,
  vertex sideline specialization, and antipodal diameter orthogonality.
* `Affine.Triangle.circumcenter_eq_zero_of_norm_eq_one`,
  `Affine.Triangle.circumradius_eq_one_of_norm_eq_one`,
  `Affine.Triangle.submodule_isogonalAtInfinity_eq_span_of_norm_eq_one`,
  `Affine.Triangle.isogonalAtInfinity_eq_mk_of_norm_eq_one`: explicit unit-circle complex formula.
* `EuclideanGeometry.submodule_isogonalAtInfinity_unitCircleRightTriangle_neg_I`,
  `EuclideanGeometry.isogonalAtInfinity_unitCircleRightTriangle_neg_I`,
  `EuclideanGeometry.one_notMem_submodule_isogonalAtInfinity_unitCircleRightTriangle_neg_I`:
  positive and negative planar benchmarks on `![1, I, -1]`.

## References

* H. S. M. Coxeter and S. L. Greitzer, *Geometry Revisited*, Mathematical Association of America,
  1967, doi:10.5948/upo9780883859346.
* M. Berger, *Geometry I*, Springer, 1987, doi:10.1007/978-3-540-93815-6.

## Tags

isogonal conjugate, circumcircle, Steiner, Euclidean plane, projectivization
-/

public section

open AffineSubspace EuclideanGeometry
open scoped RealInnerProductSpace

namespace EuclideanGeometry

section LineToInfinity

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The affine line through `p : P` directed toward the projective point at infinity
`d : Projectivization ℝ V`. -/
@[expose] noncomputable def lineToInfinity (p : P) (d : Projectivization ℝ V) :
    AffineSubspace ℝ P :=
  AffineSubspace.mk' p d.submodule

/-- Definitional unfolding of `EuclideanGeometry.lineToInfinity`. -/
theorem lineToInfinity_def (p : P) (d : Projectivization ℝ V) :
    lineToInfinity p d = AffineSubspace.mk' p d.submodule := rfl

/-- The basepoint `p` belongs to `lineToInfinity p d`. -/
@[simp, grind ←] theorem mem_lineToInfinity_self (p : P) (d : Projectivization ℝ V) :
    p ∈ lineToInfinity p d :=
  self_mem_mk' p d.submodule

/-- Every `lineToInfinity p d` is nonempty, witnessed by `p`. -/
instance instNonemptyLineToInfinity (p : P) (d : Projectivization ℝ V) :
    Nonempty (lineToInfinity p d) :=
  ⟨⟨p, mem_lineToInfinity_self p d⟩⟩

/-- Direction submodule of `lineToInfinity p d`. -/
@[simp] theorem direction_lineToInfinity (p : P) (d : Projectivization ℝ V) :
    (lineToInfinity p d).direction = d.submodule :=
  direction_mk' p d.submodule

/-- The direction of `lineToInfinity p d` is finite-dimensional. -/
instance instFiniteDimensionalDirectionLineToInfinity (p : P) (d : Projectivization ℝ V) :
    FiniteDimensional ℝ (lineToInfinity p d).direction := by
  rw [direction_lineToInfinity]
  infer_instance

/-- Every `lineToInfinity p d` has one-dimensional direction. -/
@[simp] theorem finrank_direction_lineToInfinity (p : P) (d : Projectivization ℝ V) :
    Module.finrank ℝ (lineToInfinity p d).direction = 1 := by
  rw [direction_lineToInfinity]
  exact d.finrank_submodule

/-- A point `q` lies on `lineToInfinity p d` if and only if `q -ᵥ p ∈ d.submodule`. -/
theorem mem_lineToInfinity_iff {p q : P} {d : Projectivization ℝ V} :
    q ∈ lineToInfinity p d ↔ q -ᵥ p ∈ d.submodule :=
  mem_mk'

end LineToInfinity

section LineToInfinityEuclidean

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V P]

/-- The direction of `lineToInfinity p d` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionDirectionLineToInfinity (p : P) (d : Projectivization ℝ V) :
    (lineToInfinity p d).direction.HasOrthogonalProjection :=
  inferInstance

end LineToInfinityEuclidean

/-- Scoped `Fact` witnessing that `ℂ` has real `finrank` equal to `2` in planar Euclidean
geometry. -/
scoped instance instFactFinrankRealComplex : Fact (Module.finrank ℝ ℂ = 2) :=
  ⟨Complex.finrank_real_complex⟩

end EuclideanGeometry

namespace Affine

namespace Triangle

section IsogonalInfinity

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Every ambient point `p : P` is distinct from at least one vertex of an affine triangle `t`. -/
theorem exists_ne_point (t : Triangle ℝ P) (p : P) : ∃ i : Fin 3, p ≠ t.points i := by
  by_contra! hall
  exact t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1) ((hall 0).symm.trans (hall 1))

private lemma exists_ne_point_pair (t : Triangle ℝ P) (p q : P) :
    ∃ i : Fin 3, p ≠ t.points i ∧ q ≠ t.points i := by
  by_contra! hall
  have hneq {a b : Fin 3} (hab : a ≠ b) (hpa : p = t.points a) (hpb : p = t.points b) : False :=
    t.independent.injective.ne hab (hpa.symm.trans hpb)
  have hneq' {a b : Fin 3} (hab : a ≠ b) (hqa : q = t.points a) (hqb : q = t.points b) : False :=
    t.independent.injective.ne hab (hqa.symm.trans hqb)
  by_cases hp0 : p = t.points 0
  · refine by_cases (fun hp1 : p = t.points 1 ↦ hneq (by decide) hp0 hp1) fun hp1 ↦ ?_
    have hq1 := hall 1 hp1
    by_cases hp2 : p = t.points 2
    · exact hneq (by decide) hp0 hp2
    · exact hneq' (by decide) hq1 (hall 2 hp2)
  · have hq0 := hall 0 hp0
    by_cases hp1 : p = t.points 1
    · by_cases hp2 : p = t.points 2
      · exact hneq (by decide) hp1 hp2
      · exact hneq' (by decide) hq0 (hall 2 hp2)
    · exact hneq' (by decide) hq0 (hall 1 hp1)

private lemma span_singleton_neg {W : Type*} [AddCommGroup W] [Module ℝ W] (x : W) :
    (ℝ ∙ (-x)) = (ℝ ∙ x) := by
  have hx : -x = (-1 : ℝˣ) • x := by simp [Units.smul_def]
  rw [hx, Submodule.span_singleton_group_smul_eq]

private lemma span_singleton_reflection_vsub (t : Triangle ℝ P) {p : P} {i : Fin 3}
    (hi : p ≠ t.points i) :
    (ℝ ∙ (t.angleBisectorLine i).direction.reflection (p -ᵥ t.points i)) =
      (ℝ ∙ (t.angleBisectorLine i).direction.reflection
        (‖p -ᵥ t.points i‖⁻¹ • (p -ᵥ t.points i))) := by
  have hnorm_ne : ‖p -ᵥ t.points i‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hi)
  have hsmul : (t.angleBisectorLine i).direction.reflection (p -ᵥ t.points i) =
      (Units.mk0 ‖p -ᵥ t.points i‖ hnorm_ne) •
        (t.angleBisectorLine i).direction.reflection
          (‖p -ᵥ t.points i‖⁻¹ • (p -ᵥ t.points i)) := by
    simp [Units.smul_def, ← map_smul, smul_smul, mul_inv_cancel₀ hnorm_ne]
  rw [hsmul, Submodule.span_singleton_group_smul_eq]

private lemma direction_map_reflection_angleBisectorLine_eq_span_vsub (t : Triangle ℝ P) (p : P)
    (i : Fin 3) :
    ((line[ℝ, t.points i, p]).map
        (EuclideanGeometry.reflection (t.angleBisectorLine i)).toAffineMap).direction =
      (ℝ ∙ (t.angleBisectorLine i).direction.reflection (p -ᵥ t.points i)) := by
  let R := EuclideanGeometry.reflection (t.angleBisectorLine i)
  have hR_coe (x : P) : R.toAffineMap x = R x := rfl
  have hRp : R p -ᵥ t.points i =
      (t.angleBisectorLine i).direction.reflection (p -ᵥ t.points i) := by
    rw [EuclideanGeometry.reflection_apply_of_mem _ p (t.mem_angleBisectorLine_self i), vadd_vsub]
  rw [AffineSubspace.map_span, Set.image_pair, hR_coe, hR_coe,
    t.reflection_angleBisectorLine_self i, direction_affineSpan, vectorSpan_pair, ← hRp,
    ← neg_vsub_eq_vsub_rev, span_singleton_neg]

private lemma norm_inv_norm_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x : W} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma mul_starRingEnd_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * starRingEnd ℂ z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma sq_unit_chord_eq_neg_mul {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : b ≠ a) :
    (‖b - a‖⁻¹ • (b - a)) ^ 2 = -a * b := by
  have ha_conj : a * starRingEnd ℂ a = 1 := mul_starRingEnd_eq_one_of_norm_eq_one ha
  have hb_conj : b * starRingEnd ℂ b = 1 := mul_starRingEnd_eq_one_of_norm_eq_one hb
  set r : ℝ := ‖b - a‖⁻¹
  set e : ℂ := r • (b - a)
  have he_conj : e * starRingEnd ℂ e = 1 :=
    mul_starRingEnd_eq_one_of_norm_eq_one (norm_inv_norm_smul (sub_ne_zero.mpr hab))
  have hba : (b - a) + a * b * (starRingEnd ℂ b - starRingEnd ℂ a) = 0 := by
    linear_combination a * hb_conj - b * ha_conj
  have he_rel : e + a * b * starRingEnd ℂ e = 0 := by
    have he_c : e = (r : ℂ) * (b - a) := by simp [e, Complex.real_smul]
    have hce : starRingEnd ℂ e = (r : ℂ) * (starRingEnd ℂ b - starRingEnd ℂ a) := by
      rw [he_c, map_mul, map_sub, Complex.conj_ofReal]
    calc
      e + a * b * starRingEnd ℂ e
          = (r : ℂ) * ((b - a) + a * b * (starRingEnd ℂ b - starRingEnd ℂ a)) := by
            rw [hce, he_c]; ring
      _ = 0 := by rw [hba, mul_zero]
  calc
    e ^ 2 = e * (e + a * b * starRingEnd ℂ e) - a * b * (e * starRingEnd ℂ e) := by ring
    _ = -a * b := by rw [he_rel, he_conj]; ring

private lemma starRingEnd_mul_reflection_span_singleton (v z : ℂ) :
    starRingEnd ℂ v * (ℝ ∙ v).reflection z = v * starRingEnd ℂ z := by
  by_cases hv : v = 0
  · simp [hv]
  · set q : ℂ := z / v
    have hzv : z = q.re • v + q.im • (Complex.I * v) := by
      calc
        z = q * v := (div_mul_cancel₀ z hv).symm
        _ = ((q.re : ℂ) + (q.im : ℂ) * Complex.I) * v :=
              congrArg (· * v) (Complex.re_add_im q).symm
        _ = q.re • v + q.im • (Complex.I * v) := by simp only [Complex.real_smul]; ring
    have hIv_orth : Complex.I * v ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, Complex.inner]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
        Complex.I_im]
      ring
    have hrefl_v : (ℝ ∙ v).reflection v = v :=
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self v)
    have hrefl_Iv : (ℝ ∙ v).reflection (Complex.I * v) = -(Complex.I * v) :=
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hIv_orth
    have hrefl_z : (ℝ ∙ v).reflection z = starRingEnd ℂ q * v := by
      rw [hzv, map_add, map_smul, map_smul, hrefl_v, hrefl_Iv]
      have hcq : starRingEnd ℂ q = (q.re : ℂ) - (q.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hcq]
      simp only [Complex.real_smul]
      ring
    calc
      starRingEnd ℂ v * (ℝ ∙ v).reflection z
          = starRingEnd ℂ v * (starRingEnd ℂ q * v) := by rw [hrefl_z]
      _ = v * starRingEnd ℂ (q * v) := by rw [map_mul]; ring
      _ = v * starRingEnd ℂ z := by rw [div_mul_cancel₀ z hv]

private lemma finset_compl_singleton_eq_pair' {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : ({i}ᶜ : Finset (Fin 3)) = {j, k} := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma sq_reflection_unit_bisector_eq {w : Fin 3 → ℂ} (hw_unit : ∀ m, ‖w m‖ = 1)
    (hw_inj : Function.Injective w) {u : ℂ} (hu_unit : ‖u‖ = 1) {i : Fin 3} (hu_ne : u ≠ w i) :
    ((ℝ ∙ (∑ m ∈ ({i}ᶜ : Finset (Fin 3)), ‖w m - w i‖⁻¹ • (w m - w i))).reflection
        (‖u - w i‖⁻¹ • (u - w i))) ^ 2 = -(w 0 * w 1 * w 2) / u := by
  have hex : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ w i * w j * w k = w 0 * w 1 * w 2 := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide, rfl⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by dsimp; ring⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by dsimp; ring⟩
  rcases hex with ⟨j, k, hij, hik, hjk, hprod⟩
  rw [finset_compl_singleton_eq_pair' hij hik hjk, Finset.sum_pair hjk]
  set ej : ℂ := ‖w j - w i‖⁻¹ • (w j - w i)
  set ek : ℂ := ‖w k - w i‖⁻¹ • (w k - w i)
  set eu : ℂ := ‖u - w i‖⁻¹ • (u - w i)
  have hej_sq : ej ^ 2 = -w i * w j :=
    sq_unit_chord_eq_neg_mul (hw_unit i) (hw_unit j) (hw_inj.ne hij.symm)
  have hek_sq : ek ^ 2 = -w i * w k :=
    sq_unit_chord_eq_neg_mul (hw_unit i) (hw_unit k) (hw_inj.ne hik.symm)
  have heu_sq : eu ^ 2 = -w i * u :=
    sq_unit_chord_eq_neg_mul (hw_unit i) hu_unit hu_ne
  have hwi_ne : w i ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_unit i]; exact one_ne_zero)
  have hu_ne_zero : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_unit]; exact one_ne_zero)
  have hv_ne : ej + ek ≠ 0 := by
    intro hzero
    have hneg : ej = -ek := eq_neg_of_add_eq_zero_left hzero
    have hsq_eq : -w i * w j = -w i * w k := by
      rw [← hej_sq, ← hek_sq, hneg, neg_sq]
    exact hw_inj.ne hjk (mul_left_cancel₀ (neg_ne_zero.mpr hwi_ne) hsq_eq)
  have hej_conj : ej * starRingEnd ℂ ej = 1 :=
    mul_starRingEnd_eq_one_of_norm_eq_one
      (norm_inv_norm_smul (sub_ne_zero.mpr (hw_inj.ne hij.symm)))
  have hek_conj : ek * starRingEnd ℂ ek = 1 :=
    mul_starRingEnd_eq_one_of_norm_eq_one
      (norm_inv_norm_smul (sub_ne_zero.mpr (hw_inj.ne hik.symm)))
  have heu_conj : eu * starRingEnd ℂ eu = 1 :=
    mul_starRingEnd_eq_one_of_norm_eq_one (norm_inv_norm_smul (sub_ne_zero.mpr hu_ne))
  have hrefl : (ℝ ∙ (ej + ek)).reflection eu = ej * ek * starRingEnd ℂ eu := by
    apply mul_left_cancel₀ hv_ne
    have hconj_sum : ej * ek * starRingEnd ℂ (ej + ek) = ej + ek := by
      rw [map_add]
      linear_combination ek * hej_conj + ej * hek_conj
    calc
      (ej + ek) * (ℝ ∙ (ej + ek)).reflection eu
          = ej * ek * (starRingEnd ℂ (ej + ek) * (ℝ ∙ (ej + ek)).reflection eu) := by
            rw [← mul_assoc, hconj_sum]
      _ = ej * ek * ((ej + ek) * starRingEnd ℂ eu) := by
            rw [starRingEnd_mul_reflection_span_singleton]
      _ = (ej + ek) * (ej * ek * starRingEnd ℂ eu) := by ring
  rw [hrefl, eq_div_iff hu_ne_zero]
  apply mul_left_cancel₀ (neg_ne_zero.mpr hwi_ne)
  calc
    -w i * ((ej * ek * starRingEnd ℂ eu) ^ 2 * u)
        = ej ^ 2 * ek ^ 2 * (-w i * u) * (starRingEnd ℂ eu) ^ 2 := by ring
    _ = (-w i * w j) * (-w i * w k) * eu ^ 2 * (starRingEnd ℂ eu) ^ 2 := by
          rw [hej_sq, hek_sq, heu_sq]
    _ = w i ^ 2 * w j * w k * (eu * starRingEnd ℂ eu) ^ 2 := by ring
    _ = -w i * -(w i * w j * w k) := by rw [heu_conj]; ring
    _ = -w i * -(w 0 * w 1 * w 2) := by rw [hprod]

private lemma image_reflection_unit_vsub_sq_eq (eV : V ≃ₗᵢ[ℝ] ℂ) (t : Triangle ℝ P)
    {p : P} (hp : p ∈ t.circumsphere) {i : Fin 3} (hne : p ≠ t.points i) :
    (eV ((t.angleBisectorLine i).direction.reflection
        (‖p -ᵥ t.points i‖⁻¹ • (p -ᵥ t.points i)))) ^ 2 =
      -(∏ m : Fin 3, (t.circumradius⁻¹ • eV (t.points m -ᵥ t.circumcenter))) /
        (t.circumradius⁻¹ • eV (p -ᵥ t.circumcenter)) := by
  have hR_pos : 0 < t.circumradius := t.circumradius_pos
  have hR_ne : t.circumradius ≠ 0 := hR_pos.ne'
  set w : Fin 3 → ℂ := fun m ↦ t.circumradius⁻¹ • eV (t.points m -ᵥ t.circumcenter)
  set u : ℂ := t.circumradius⁻¹ • eV (p -ᵥ t.circumcenter)
  have hw_unit (m : Fin 3) : ‖w m‖ = 1 := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR_pos, eV.norm_map,
      ← dist_eq_norm_vsub, t.dist_circumcenter_eq_circumradius m, inv_mul_cancel₀ hR_ne]
  have hu_unit : ‖u‖ = 1 := by
    have hp_dist : dist p t.circumcenter = t.circumradius := by
      have hm := mem_sphere.mp hp
      rwa [t.circumsphere_center, t.circumsphere_radius] at hm
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR_pos, eV.norm_map,
      ← dist_eq_norm_vsub, hp_dist, inv_mul_cancel₀ hR_ne]
  have hdiff_unit (q : P) :
      eV (‖q -ᵥ t.points i‖⁻¹ • (q -ᵥ t.points i)) =
        ‖(t.circumradius⁻¹ • eV (q -ᵥ t.circumcenter)) - w i‖⁻¹ •
          ((t.circumradius⁻¹ • eV (q -ᵥ t.circumcenter)) - w i) := by
    have hsub : (t.circumradius⁻¹ • eV (q -ᵥ t.circumcenter)) - w i =
        t.circumradius⁻¹ • eV (q -ᵥ t.points i) := by
      simp only [w, ← smul_sub, ← map_sub, vsub_sub_vsub_cancel_right]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR_pos, eV.norm_map, mul_inv,
      inv_inv, smul_smul, map_smul]
    congr 1
    field_simp [hR_ne]
  have hw_inj : Function.Injective w := by
    intro m₁ m₂ hm
    have hsmul : eV (t.points m₁ -ᵥ t.circumcenter) = eV (t.points m₂ -ᵥ t.circumcenter) :=
      (smul_right_injective ℂ (inv_ne_zero hR_ne)) hm
    exact t.independent.injective (vsub_left_cancel_iff.mp (eV.injective hsmul))
  have hu_ne : u ≠ w i := by
    intro heq
    have hsmul : eV (p -ᵥ t.circumcenter) = eV (t.points i -ᵥ t.circumcenter) :=
      (smul_right_injective ℂ (inv_ne_zero hR_ne)) heq
    exact hne (vsub_left_cancel_iff.mp (eV.injective hsmul))
  have hbis_map : eV (t.angleBisectorVec i) =
      ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), ‖w m - w i‖⁻¹ • (w m - w i) := by
    rw [t.angleBisectorVec_def, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ hdiff_unit (t.points m)
  have hdir_map :
      (t.angleBisectorLine i).direction.map (eV.toLinearEquiv : V →ₗ[ℝ] ℂ) =
        (ℝ ∙ ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), ‖w m - w i‖⁻¹ • (w m - w i)) := by
    rw [t.direction_angleBisectorLine, Submodule.map_span, Set.image_singleton]
    exact congrArg (ℝ ∙ ·) hbis_map
  let K : Submodule ℝ ℂ :=
    (t.angleBisectorLine i).direction.map (eV.toLinearEquiv : V →ₗ[ℝ] ℂ)
  let L : Submodule ℝ ℂ := ℝ ∙ ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), ‖w m - w i‖⁻¹ • (w m - w i)
  have hcongr : ∀ (K₁ K₂ : Submodule ℝ ℂ) [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
      (z : ℂ), K₁ = K₂ → K₁.reflection z = K₂.reflection z := by
    rintro K₁ _ _ _ z rfl; rfl
  have hrefl_eq :
      eV ((t.angleBisectorLine i).direction.reflection
          (‖p -ᵥ t.points i‖⁻¹ • (p -ᵥ t.points i))) =
        L.reflection (‖u - w i‖⁻¹ • (u - w i)) := by
    have hmap := Submodule.reflection_map_apply eV (t.angleBisectorLine i).direction
      (eV (‖p -ᵥ t.points i‖⁻¹ • (p -ᵥ t.points i)))
    rw [eV.symm_apply_apply] at hmap
    rw [← hmap, hcongr K L _ hdir_map, hdiff_unit p]
  rw [hrefl_eq, sq_reflection_unit_bisector_eq hw_unit hw_inj hu_unit hu_ne, Fin.prod_univ_three]

/-- **Steiner's circumcircle secant reflection theorem**: in a two-dimensional Euclidean plane, for
any `p ∈ t.circumsphere` and any vertices `i, j : Fin 3` distinct from `p`, reflecting the secants
`line[ℝ, t.points i, p]` and `line[ℝ, t.points j, p]` across the interior angle-bisector lines at
`i` and `j` produces affine lines with the same direction submodule. -/
theorem direction_map_reflection_angleBisectorLine_line_eq [Fact (Module.finrank ℝ V = 2)]
    (t : Triangle ℝ P) {p : P} (hp : p ∈ t.circumsphere) {i j : Fin 3}
    (hi : p ≠ t.points i) (hj : p ≠ t.points j) :
    ((line[ℝ, t.points i, p]).map
        (EuclideanGeometry.reflection (t.angleBisectorLine i)).toAffineMap).direction =
      ((line[ℝ, t.points j, p]).map
        (EuclideanGeometry.reflection (t.angleBisectorLine j)).toAffineMap).direction := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  let bV : OrthonormalBasis (Fin 2) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr Fact.out)
  let eV : V ≃ₗᵢ[ℝ] ℂ := (Complex.isometryOfOrthonormal bV).symm
  rw [direction_map_reflection_angleBisectorLine_eq_span_vsub t p i,
    direction_map_reflection_angleBisectorLine_eq_span_vsub t p j,
    span_singleton_reflection_vsub t hi, span_singleton_reflection_vsub t hj]
  set vi : V := (t.angleBisectorLine i).direction.reflection
    (‖p -ᵥ t.points i‖⁻¹ • (p -ᵥ t.points i))
  set vj : V := (t.angleBisectorLine j).direction.reflection
    (‖p -ᵥ t.points j‖⁻¹ • (p -ᵥ t.points j))
  have hsq : (eV vi) ^ 2 = (eV vj) ^ 2 :=
    (image_reflection_unit_vsub_sq_eq eV t hp hi).trans
      (image_reflection_unit_vsub_sq_eq eV t hp hj).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · rw [eV.injective heq]
  · rw [← map_neg] at hneg
    rw [eV.injective hneg, span_singleton_neg]

private lemma iSup_direction_map_reflection_eq [Fact (Module.finrank ℝ V = 2)]
    (t : Triangle ℝ P) {p : P} (hp : p ∈ t.circumsphere) {j : Fin 3} (hj : p ≠ t.points j) :
    (⨆ (i : Fin 3) (_ : p ≠ t.points i),
        ((line[ℝ, t.points i, p]).map
          (EuclideanGeometry.reflection (t.angleBisectorLine i)).toAffineMap).direction) =
      ((line[ℝ, t.points j, p]).map
        (EuclideanGeometry.reflection (t.angleBisectorLine j)).toAffineMap).direction := by
  refine le_antisymm ?_
    (le_iSup₂ (f := fun (i : Fin 3) (_ : p ≠ t.points i) ↦
      ((line[ℝ, t.points i, p]).map
        (EuclideanGeometry.reflection (t.angleBisectorLine i)).toAffineMap).direction) j hj)
  exact iSup₂_le fun i hi ↦ (t.direction_map_reflection_angleBisectorLine_line_eq hp hi hj).le

/-- The supremum of the reflected secant directions at all vertices distinct from `p` has
`finrank` equal to `1` whenever `p ∈ t.circumsphere`. -/
theorem finrank_iSup_direction_map_reflection_angleBisectorLine
    [Fact (Module.finrank ℝ V = 2)] (t : Triangle ℝ P) {p : P} (hp : p ∈ t.circumsphere) :
    Module.finrank ℝ
        ↥(⨆ (i : Fin 3) (_ : p ≠ t.points i),
          ((line[ℝ, t.points i, p]).map
            (EuclideanGeometry.reflection (t.angleBisectorLine i)).toAffineMap).direction) =
      1 := by
  rcases t.exists_ne_point p with ⟨j, hj⟩
  rw [iSup_direction_map_reflection_eq t hp hj,
    direction_map_reflection_angleBisectorLine_eq_span_vsub t p j]
  refine finrank_span_singleton ?_
  exact (map_ne_zero_iff _ (t.angleBisectorLine j).direction.reflection.injective).mpr
    (vsub_ne_zero.mpr hj)

/-- Steiner's **isogonal conjugate at infinity** of a circumcircle point `p ∈ t.circumsphere` with
respect to a planar triangle `t`: the canonical point of `Projectivization ℝ V` whose underlying
one-dimensional subspace is the common direction of all secants `line[ℝ, t.points i, p]`
(`p ≠ t.points i`) reflected across the interior angle-bisector lines `t.angleBisectorLine i`. -/
@[expose] noncomputable def isogonalAtInfinity [Fact (Module.finrank ℝ V = 2)] (t : Triangle ℝ P)
    {p : P} (hp : p ∈ t.circumsphere) : Projectivization ℝ V :=
  (Projectivization.equivSubmodule ℝ V).symm
    ⟨⨆ (i : Fin 3) (_ : p ≠ t.points i),
        ((line[ℝ, t.points i, p]).map
          (EuclideanGeometry.reflection (t.angleBisectorLine i)).toAffineMap).direction,
      finrank_iSup_direction_map_reflection_angleBisectorLine t hp⟩

/-- Definitional unfolding of `Affine.Triangle.isogonalAtInfinity`. -/
theorem isogonalAtInfinity_def [Fact (Module.finrank ℝ V = 2)] (t : Triangle ℝ P)
    {p : P} (hp : p ∈ t.circumsphere) :
    t.isogonalAtInfinity hp =
      (Projectivization.equivSubmodule ℝ V).symm
        ⟨⨆ (i : Fin 3) (_ : p ≠ t.points i),
            ((line[ℝ, t.points i, p]).map
              (EuclideanGeometry.reflection (t.angleBisectorLine i)).toAffineMap).direction,
          finrank_iSup_direction_map_reflection_angleBisectorLine t hp⟩ :=
  rfl

/-- Underlying one-dimensional submodule of `t.isogonalAtInfinity hp`. -/
theorem submodule_isogonalAtInfinity [Fact (Module.finrank ℝ V = 2)] (t : Triangle ℝ P)
    {p : P} (hp : p ∈ t.circumsphere) :
    (t.isogonalAtInfinity hp).submodule =
      ⨆ (i : Fin 3) (_ : p ≠ t.points i),
        ((line[ℝ, t.points i, p]).map
          (EuclideanGeometry.reflection (t.angleBisectorLine i)).toAffineMap).direction :=
  congrArg Subtype.val ((Projectivization.equivSubmodule ℝ V).apply_symm_apply _)

/-- The direction submodule `(t.isogonalAtInfinity hp).submodule` has `finrank` equal to `1`. -/
@[simp] theorem finrank_submodule_isogonalAtInfinity [Fact (Module.finrank ℝ V = 2)]
    (t : Triangle ℝ P) {p : P} (hp : p ∈ t.circumsphere) :
    Module.finrank ℝ (t.isogonalAtInfinity hp).submodule = 1 :=
  (t.isogonalAtInfinity hp).finrank_submodule

/-- For every vertex `i` with `p ≠ t.points i`, the direction of the secant `line[ℝ, t.points i, p]`
reflected across `t.angleBisectorLine i` equals `(t.isogonalAtInfinity hp).submodule`. -/
theorem direction_map_reflection_angleBisectorLine_line [Fact (Module.finrank ℝ V = 2)]
    {t : Triangle ℝ P} {p : P} (hp : p ∈ t.circumsphere) {i : Fin 3} (hne : p ≠ t.points i) :
    ((line[ℝ, t.points i, p]).map
        (EuclideanGeometry.reflection (t.angleBisectorLine i)).toAffineMap).direction =
      (t.isogonalAtInfinity hp).submodule := by
  rw [t.submodule_isogonalAtInfinity hp, iSup_direction_map_reflection_eq t hp hne]

/-- For every vertex `i` with `p ≠ t.points i`, `(t.isogonalAtInfinity hp).submodule` is spanned by
the reflection of `p -ᵥ t.points i` across `(t.angleBisectorLine i).direction`. -/
theorem submodule_isogonalAtInfinity_eq_span [Fact (Module.finrank ℝ V = 2)]
    {t : Triangle ℝ P} {p : P} (hp : p ∈ t.circumsphere) {i : Fin 3} (hne : p ≠ t.points i) :
    (t.isogonalAtInfinity hp).submodule =
      (ℝ ∙ (t.angleBisectorLine i).direction.reflection (p -ᵥ t.points i)) := by
  rw [← direction_map_reflection_angleBisectorLine_line hp hne,
    direction_map_reflection_angleBisectorLine_eq_span_vsub t p i]

/-- For every vertex `i : Fin 3` (including when `p = t.points i`), the linear reflection of
`p -ᵥ t.points i` across `(t.angleBisectorLine i).direction` belongs to
`(t.isogonalAtInfinity hp).submodule`. -/
theorem reflection_direction_angleBisectorLine_vsub_mem [Fact (Module.finrank ℝ V = 2)]
    {t : Triangle ℝ P} {p : P} (hp : p ∈ t.circumsphere) (i : Fin 3) :
    (t.angleBisectorLine i).direction.reflection (p -ᵥ t.points i) ∈
      (t.isogonalAtInfinity hp).submodule := by
  by_cases hne : p = t.points i
  · simp [hne]
  · rw [submodule_isogonalAtInfinity_eq_span hp hne]
    exact Submodule.mem_span_singleton_self _

/-- For every vertex `i` distinct from `p ∈ t.circumsphere`, the reflected secant line
`(line[ℝ, t.points i, p]).map (reflection (t.angleBisectorLine i)).toAffineMap` is parallel to
`EuclideanGeometry.lineToInfinity p (t.isogonalAtInfinity hp)`. -/
theorem parallel_map_reflection_angleBisectorLine_lineToInfinity [Fact (Module.finrank ℝ V = 2)]
    {t : Triangle ℝ P} {p : P} (hp : p ∈ t.circumsphere) {i : Fin 3} (hne : p ≠ t.points i) :
    AffineSubspace.Parallel
      ((line[ℝ, t.points i, p]).map
        (EuclideanGeometry.reflection (t.angleBisectorLine i)).toAffineMap)
      (EuclideanGeometry.lineToInfinity p (t.isogonalAtInfinity hp)) := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  refine ⟨?_, ?_⟩
  · rw [direction_map_reflection_angleBisectorLine_line hp hne,
      EuclideanGeometry.direction_lineToInfinity]
  · have hs₁ : ((line[ℝ, t.points i, p]).map
        (EuclideanGeometry.reflection (t.angleBisectorLine i)).toAffineMap) ≠ ⊥ := by
      rw [← AffineSubspace.nonempty_iff_ne_bot]
      exact ⟨_, AffineSubspace.mem_map_of_mem _ (left_mem_affineSpan_pair ℝ (t.points i) p)⟩
    have hs₂ : EuclideanGeometry.lineToInfinity p (t.isogonalAtInfinity hp) ≠ ⊥ := by
      rw [← AffineSubspace.nonempty_iff_ne_bot]
      exact ⟨p, EuclideanGeometry.mem_lineToInfinity_self p _⟩
    exact iff_of_false hs₁ hs₂

/-- At each vertex `t.points i`, the isogonal conjugate direction at infinity coincides with the
direction of the opposite sideline `t.sideline i`. -/
@[simp] theorem submodule_isogonalAtInfinity_point [Fact (Module.finrank ℝ V = 2)]
    (t : Triangle ℝ P) (i : Fin 3) :
    (t.isogonalAtInfinity (t.mem_circumsphere i)).submodule = (t.sideline i).direction := by
  have hex : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  rcases hex with ⟨j, k, hji, hki, hjk⟩
  rw [← direction_map_reflection_angleBisectorLine_line (t.mem_circumsphere i)
    (t.independent.injective.ne hji.symm)]
  rw [← t.sideline_eq_line hjk hki.symm hji,
    t.map_reflection_angleBisectorLine_sideline hjk hji hki]

/-- **Antipodal orthogonality of circumcircle isogonal conjugates at infinity**: if `p` and `q` form
a diameter of `t.circumsphere`, then `(t.isogonalAtInfinity hdiam.left_mem).submodule` and
`(t.isogonalAtInfinity hdiam.right_mem).submodule` are orthogonal submodules of `V`. -/
theorem isOrtho_submodule_isogonalAtInfinity_of_isDiameter [Fact (Module.finrank ℝ V = 2)]
    {t : Triangle ℝ P} {p q : P} (hdiam : t.circumsphere.IsDiameter p q) :
    Submodule.IsOrtho (t.isogonalAtInfinity hdiam.left_mem).submodule
      (t.isogonalAtInfinity hdiam.right_mem).submodule := by
  rcases exists_ne_point_pair t p q with ⟨i, hpi, hqi⟩
  have hang : EuclideanGeometry.angle p (t.points i) q = Real.pi / 2 :=
    (EuclideanGeometry.Sphere.thales_theorem hdiam).mpr (t.mem_circumsphere i)
  have horth : ⟪p -ᵥ t.points i, q -ᵥ t.points i⟫ = 0 := by
    rwa [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
      at hang
  set R := (t.angleBisectorLine i).direction.reflection
  have hR_orth : ⟪R (p -ᵥ t.points i), R (q -ᵥ t.points i)⟫ = 0 := by
    rw [R.inner_map_map, horth]
  rw [submodule_isogonalAtInfinity_eq_span hdiam.left_mem hpi,
    submodule_isogonalAtInfinity_eq_span hdiam.right_mem hqi, Submodule.isOrtho_iff_inner_eq]
  intro u hu w hw
  rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨b, rfl⟩
  rw [real_inner_smul_left, real_inner_smul_right, hR_orth, mul_zero, mul_zero]

end IsogonalInfinity

section UnitCircleComplex

/-- Every affine triangle `t` in `ℂ` whose vertices all have unit norm has circumcenter `0`. -/
theorem circumcenter_eq_zero_of_norm_eq_one {t : Triangle ℝ ℂ} (ht : ∀ i, ‖t.points i‖ = 1) :
    t.circumcenter = 0 := by
  have hfin : Module.finrank ℝ (affineSpan ℝ (Set.range t.points)).direction =
      Module.finrank ℝ ℂ := by
    rw [direction_affineSpan, t.independent.finrank_vectorSpan (Fintype.card_fin 3),
      Complex.finrank_real_complex]
  have htop : (affineSpan ℝ (Set.range t.points)).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfin
  have h0_mem : (0 : ℂ) ∈ affineSpan ℝ (Set.range t.points) := by
    have hv : (0 : ℂ) -ᵥ t.points 0 ∈ (affineSpan ℝ (Set.range t.points)).direction :=
      htop.symm ▸ Submodule.mem_top
    simpa [vsub_vadd] using vadd_mem_of_mem_direction hv (mem_affineSpan ℝ (Set.mem_range_self 0))
  refine (t.eq_circumcenter_of_dist_eq h0_mem (r := 1) fun i ↦ ?_).symm
  simp [ht i]

/-- Every affine triangle `t` in `ℂ` whose vertices all have unit norm has circumradius `1`. -/
theorem circumradius_eq_one_of_norm_eq_one {t : Triangle ℝ ℂ} (ht : ∀ i, ‖t.points i‖ = 1) :
    t.circumradius = 1 := by
  rw [← t.dist_circumcenter_eq_circumradius 0, circumcenter_eq_zero_of_norm_eq_one ht]
  simp [ht 0]

/-- For an affine triangle `t` in `ℂ` with unit-norm vertices, `u ∈ t.circumsphere ↔ ‖u‖ = 1`. -/
theorem mem_circumsphere_iff_norm_eq_one_of_norm_eq_one {t : Triangle ℝ ℂ}
    (ht : ∀ i, ‖t.points i‖ = 1) {u : ℂ} :
    u ∈ t.circumsphere ↔ ‖u‖ = 1 := by
  change dist u t.circumsphere.center = t.circumsphere.radius ↔ ‖u‖ = 1
  rw [t.circumsphere_center, t.circumsphere_radius, circumcenter_eq_zero_of_norm_eq_one ht,
    circumradius_eq_one_of_norm_eq_one ht, dist_zero_right]

/-- **Unit-circle complex formula for `isogonalAtInfinity` (submodule form)**: for an affine
triangle `t` in `ℂ` with unit-norm vertices, `u ∈ t.circumsphere`, and any `w : ℂ` satisfying
`w ^ 2 = -(t.points 0 * t.points 1 * t.points 2) / u`, the direction submodule of
`t.isogonalAtInfinity hu` is `ℝ ∙ w`. -/
theorem submodule_isogonalAtInfinity_eq_span_of_norm_eq_one {t : Triangle ℝ ℂ}
    (ht : ∀ i, ‖t.points i‖ = 1) {u : ℂ} (hu : u ∈ t.circumsphere) {w : ℂ}
    (hsq : w ^ 2 = -(t.points 0 * t.points 1 * t.points 2) / u) :
    (t.isogonalAtInfinity hu).submodule = (ℝ ∙ w) := by
  rcases t.exists_ne_point u with ⟨i, hui⟩
  rw [submodule_isogonalAtInfinity_eq_span hu hui, span_singleton_reflection_vsub t hui]
  set r : ℂ :=
    (t.angleBisectorLine i).direction.reflection (‖u -ᵥ t.points i‖⁻¹ • (u -ᵥ t.points i))
  have hr_sq : r ^ 2 = -(t.points 0 * t.points 1 * t.points 2) / u := by
    have h := image_reflection_unit_vsub_sq_eq (LinearIsometryEquiv.refl ℝ ℂ) t hu hui
    simpa only [r, LinearIsometryEquiv.coe_refl, id_eq, circumcenter_eq_zero_of_norm_eq_one ht,
      circumradius_eq_one_of_norm_eq_one ht, inv_one, one_smul, vsub_eq_sub, sub_zero,
      Fin.prod_univ_three] using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr_sq.trans hsq.symm) with h | h
  · rw [h]
  · rw [h, span_singleton_neg]

/-- **Unit-circle complex formula for `isogonalAtInfinity` (projective form)**: for an affine
triangle `t` in `ℂ` with unit-norm vertices, `u ∈ t.circumsphere`, and `w : ℂ` with `w ≠ 0` and
`w ^ 2 = -(t.points 0 * t.points 1 * t.points 2) / u`, one has
`t.isogonalAtInfinity hu = Projectivization.mk ℝ w hw`. -/
theorem isogonalAtInfinity_eq_mk_of_norm_eq_one {t : Triangle ℝ ℂ}
    (ht : ∀ i, ‖t.points i‖ = 1) {u : ℂ} (hu : u ∈ t.circumsphere) {w : ℂ} (hw : w ≠ 0)
    (hsq : w ^ 2 = -(t.points 0 * t.points 1 * t.points 2) / u) :
    t.isogonalAtInfinity hu = Projectivization.mk ℝ w hw := by
  apply Projectivization.submodule_injective
  rw [submodule_isogonalAtInfinity_eq_span_of_norm_eq_one ht hu hsq,
    Projectivization.submodule_mk]

end UnitCircleComplex

end Triangle

end Affine

namespace EuclideanGeometry

section ComplexBenchmarks

/-- Positive planar benchmark on `unitCircleRightTriangle` (`![1, I, -1]`): the isogonal direction
at infinity of `-I` is the imaginary axis `ℝ ∙ Complex.I`. -/
@[simp] theorem submodule_isogonalAtInfinity_unitCircleRightTriangle_neg_I :
    (unitCircleRightTriangle.isogonalAtInfinity
      neg_I_mem_circumsphere_unitCircleRightTriangle).submodule = (ℝ ∙ Complex.I) := by
  refine unitCircleRightTriangle.submodule_isogonalAtInfinity_eq_span_of_norm_eq_one
    (fun i ↦ by fin_cases i <;> simp) neg_I_mem_circumsphere_unitCircleRightTriangle ?_
  simp [Complex.I_sq]

/-- Projective benchmark on `unitCircleRightTriangle`: the isogonal conjugate at infinity of `-I`
is `Projectivization.mk ℝ Complex.I Complex.I_ne_zero`. -/
theorem isogonalAtInfinity_unitCircleRightTriangle_neg_I :
    unitCircleRightTriangle.isogonalAtInfinity neg_I_mem_circumsphere_unitCircleRightTriangle =
      Projectivization.mk ℝ Complex.I Complex.I_ne_zero := by
  apply Projectivization.submodule_injective
  rw [submodule_isogonalAtInfinity_unitCircleRightTriangle_neg_I, Projectivization.submodule_mk]

/-- Negative planar benchmark on `unitCircleRightTriangle`: `(1 : ℂ)` does not belong to the
isogonal direction at infinity of `-I`. -/
theorem one_notMem_submodule_isogonalAtInfinity_unitCircleRightTriangle_neg_I :
    (1 : ℂ) ∉ (unitCircleRightTriangle.isogonalAtInfinity
      neg_I_mem_circumsphere_unitCircleRightTriangle).submodule := by
  rw [submodule_isogonalAtInfinity_unitCircleRightTriangle_neg_I, Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩
  have hre := congrArg Complex.re hc
  simp [Complex.real_smul] at hre

end ComplexBenchmarks

end EuclideanGeometry
