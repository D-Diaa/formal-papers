module

public import PaperLib.Geometry.SpherePacking.ComplexEquiangular
public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Metric
public import TauCeti.Topology.Algebra.Projectivization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fubini–Study Metric Space on Complex Hilbert Projectivizations

This module develops the metric and topological theory of the Fubini–Study geodesic distance
`Projectivization.fubiniStudyDist` and chordal distance `Projectivization.fubiniStudyChordalDist`
on the projectivization `ℙ ℂ E` of an arbitrary complex inner product space `E`, and bridges it
isometrically to `TauCeti.ComplexProjectiveSpace.WithFubiniStudy n` under standard Lean axioms:

1. **Homogeneous Gram ratios and orthonormal coordinates**: unnormalized inner-product ratio
   formulas and finite orthonormal-basis coordinate expansions
   (`fubiniStudyDist_mk_orthonormalBasis`).
2. **Unitary and linear-isometry invariance**: invariance under `E →ₗᵢ[ℂ] F` and `E ≃ₗᵢ[ℂ] F`.
3. **Triangle inequalities and Jordan bounds**: three-line Hermitian inequality
   `fubiniStudyCos_mul_sub_fubiniStudyChordalDist_mul_le`, `fubiniStudyDist_triangle`,
   `fubiniStudyChordalDist_triangle`, and sharp bi-Lipschitz comparison bounds.
4. **Quotient-topology compatibility and metric carriers**: joint continuity, phase-aligned unit
   lifts (`exists_norm_eq_one_norm_smul_unitRep_sub_sq`), `WithFubiniStudy E`,
   `withFubiniStudyHomeomorph E`, `isOpen_iff_fubiniStudyDist`, and `fubiniStudyMetricSpace E`.
5. **Isometric bridge and benchmarks**: `fubiniStudyDist_projectivizationEuclideanHomeomorph`,
   `withFubiniStudyProjectivizationIsometryEquiv`, and `ℙ ℂ (EuclideanSpace ℂ (Fin 2))` witnesses.

## Main declarations

* `Projectivization.fubiniStudyDist_mk_eq_arccos_sqrt_div`,
  `Projectivization.fubiniStudyDist_mk_orthonormalBasis`.
* `Projectivization.fubiniStudyCos_map_linearIsometryEquiv`,
  `Projectivization.fubiniStudyChordalDist_map_linearIsometryEquiv`,
  `Projectivization.fubiniStudyDist_map_linearIsometryEquiv`.
* `Projectivization.fubiniStudyCos_mul_sub_fubiniStudyChordalDist_mul_le`,
  `Projectivization.fubiniStudyDist_triangle`, `Projectivization.fubiniStudyChordalDist_triangle`,
  `Projectivization.fubiniStudyChordalDist_le_fubiniStudyDist`,
  `Projectivization.two_div_pi_mul_fubiniStudyDist_le_fubiniStudyChordalDist`.
* `Projectivization.continuous_fubiniStudyCos`, `Projectivization.continuous_fubiniStudyDist`,
  `Projectivization.continuous_fubiniStudyChordalDist`, `Projectivization.WithFubiniStudy`,
  `Projectivization.withFubiniStudyHomeomorph`, `Projectivization.isOpen_iff_fubiniStudyDist`,
  `Projectivization.fubiniStudyMetricSpace`,
  `Projectivization.topologicalSpace_fubiniStudyMetricSpace_eq`.
* `TauCeti.ComplexProjectiveSpace.fubiniStudyDist_projectivizationEuclideanHomeomorph`,
  `TauCeti.ComplexProjectiveSpace.withFubiniStudyProjectivizationIsometryEquiv`.
-/

public section

open Metric Set
open scoped LinearAlgebra.Projectivization

namespace Projectivization

noncomputable section

/-! ### 1. Homogeneous Inner-Product Ratios and Orthonormal Coordinate Formulas -/

section HomogeneousAndOrthonormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Homogeneous Gram-ratio formula for `fubiniStudyCos ^ 2` on nonzero vectors `x, y : E`. -/
theorem fubiniStudyCos_mk_sq_eq_div (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    fubiniStudyCos (mk ℂ x hx) (mk ℂ y hy) ^ 2 =
      ‖inner ℂ x y‖ ^ 2 / (RCLike.re (inner ℂ x x) * RCLike.re (inner ℂ y y)) := by
  rw [fubiniStudyCos_mk, div_pow, mul_pow, inner_self_eq_norm_sq (𝕜 := ℂ) x,
    inner_self_eq_norm_sq (𝕜 := ℂ) y]

/-- Homogeneous inner-product ratio formula for `fubiniStudyDist` on `x, y : E`. -/
theorem fubiniStudyDist_mk_eq_arccos_sqrt_div (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    fubiniStudyDist (mk ℂ x hx) (mk ℂ y hy) =
      Real.arccos (Real.sqrt (‖inner ℂ x y‖ ^ 2 /
        (RCLike.re (inner ℂ x x) * RCLike.re (inner ℂ y y)))) := by
  rw [fubiniStudyDist_def, ← fubiniStudyCos_mk_sq_eq_div x y hx hy,
    Real.sqrt_sq (fubiniStudyCos_nonneg _ _)]

/-- Homogeneous inner-product ratio formula for `fubiniStudyChordalDist` on `x, y : E`. -/
theorem fubiniStudyChordalDist_mk_eq_sqrt_sub_div (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    fubiniStudyChordalDist (mk ℂ x hx) (mk ℂ y hy) =
      Real.sqrt (1 - ‖inner ℂ x y‖ ^ 2 /
        (RCLike.re (inner ℂ x x) * RCLike.re (inner ℂ y y))) := by
  rw [fubiniStudyChordalDist_def, fubiniStudyCos_mk_sq_eq_div]

private lemma norm_inner_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (x y : E) :
    inner ℂ x y = ∑ i : ι, starRingEnd ℂ (b.repr x i) * b.repr y i := by
  rw [← b.repr.inner_map_map x y, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, mul_comm]

private lemma norm_sq_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (x : E) : ‖x‖ ^ 2 = ∑ i : ι, ‖b.repr x i‖ ^ 2 := by
  rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]

/-- Coordinate formula for `fubiniStudyCos` in a finite orthonormal basis `b`. -/
theorem fubiniStudyCos_mk_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    fubiniStudyCos (mk ℂ x hx) (mk ℂ y hy) =
      Real.sqrt (‖∑ i : ι, starRingEnd ℂ (b.repr x i) * b.repr y i‖ ^ 2 /
        ((∑ i : ι, ‖b.repr x i‖ ^ 2) * (∑ i : ι, ‖b.repr y i‖ ^ 2))) := by
  rw [← Real.sqrt_sq (fubiniStudyCos_nonneg (mk ℂ x hx) (mk ℂ y hy)), fubiniStudyCos_mk, div_pow,
    mul_pow, norm_inner_eq_sum_orthonormalBasis b x y, norm_sq_eq_sum_orthonormalBasis b x,
    norm_sq_eq_sum_orthonormalBasis b y]

/-- Coordinate formula for `fubiniStudyDist` in a finite orthonormal basis `b`. -/
theorem fubiniStudyDist_mk_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    fubiniStudyDist (mk ℂ x hx) (mk ℂ y hy) =
      Real.arccos (Real.sqrt (‖∑ i : ι, starRingEnd ℂ (b.repr x i) * b.repr y i‖ ^ 2 /
        ((∑ i : ι, ‖b.repr x i‖ ^ 2) * (∑ i : ι, ‖b.repr y i‖ ^ 2)))) := by
  rw [fubiniStudyDist_def, fubiniStudyCos_mk_orthonormalBasis b x y hx hy]

end HomogeneousAndOrthonormal

/-! ### 2. Unitary and Linear-Isometry Invariance -/

section UnitaryInvariance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Every complex linear isometry `U : E →ₗᵢ[ℂ] F` preserves `fubiniStudyCos` on `ℙ ℂ E`. -/
@[simp, grind =]
theorem fubiniStudyCos_map_linearIsometry (U : E →ₗᵢ[ℂ] F) (p q : ℙ ℂ E) :
    fubiniStudyCos (map U.toLinearMap U.injective p) (map U.toLinearMap U.injective q) =
      fubiniStudyCos p q := by
  induction p using Projectivization.ind with | h x hx =>
  induction q using Projectivization.ind with | h y hy =>
  rw [map_mk, map_mk, fubiniStudyCos_mk, fubiniStudyCos_mk]
  simp only [LinearIsometry.coe_toLinearMap, U.inner_map_map, U.norm_map]

/-- Every complex linear isometry `U : E →ₗᵢ[ℂ] F` preserves `fubiniStudyChordalDist`. -/
@[simp, grind =]
theorem fubiniStudyChordalDist_map_linearIsometry (U : E →ₗᵢ[ℂ] F) (p q : ℙ ℂ E) :
    fubiniStudyChordalDist (map U.toLinearMap U.injective p) (map U.toLinearMap U.injective q) =
      fubiniStudyChordalDist p q := by
  rw [fubiniStudyChordalDist_def, fubiniStudyChordalDist_def, fubiniStudyCos_map_linearIsometry]

/-- Every complex linear isometry `U : E →ₗᵢ[ℂ] F` preserves `fubiniStudyDist` on `ℙ ℂ E`. -/
@[simp, grind =]
theorem fubiniStudyDist_map_linearIsometry (U : E →ₗᵢ[ℂ] F) (p q : ℙ ℂ E) :
    fubiniStudyDist (map U.toLinearMap U.injective p) (map U.toLinearMap U.injective q) =
      fubiniStudyDist p q := by
  rw [fubiniStudyDist_def, fubiniStudyDist_def, fubiniStudyCos_map_linearIsometry]

/-- Every complex linear isometric equivalence `U : E ≃ₗᵢ[ℂ] F` preserves `fubiniStudyCos`. -/
@[simp, grind =]
theorem fubiniStudyCos_map_linearIsometryEquiv (U : E ≃ₗᵢ[ℂ] F) (p q : ℙ ℂ E) :
    fubiniStudyCos (map U.toLinearEquiv.toLinearMap U.injective p)
      (map U.toLinearEquiv.toLinearMap U.injective q) = fubiniStudyCos p q :=
  fubiniStudyCos_map_linearIsometry U.toLinearIsometry p q

/-- Every complex linear isometric equivalence `U : E ≃ₗᵢ[ℂ] F` preserves
`fubiniStudyChordalDist`. -/
@[simp, grind =]
theorem fubiniStudyChordalDist_map_linearIsometryEquiv (U : E ≃ₗᵢ[ℂ] F) (p q : ℙ ℂ E) :
    fubiniStudyChordalDist (map U.toLinearEquiv.toLinearMap U.injective p)
      (map U.toLinearEquiv.toLinearMap U.injective q) = fubiniStudyChordalDist p q :=
  fubiniStudyChordalDist_map_linearIsometry U.toLinearIsometry p q

/-- Every complex linear isometric equivalence `U : E ≃ₗᵢ[ℂ] F` preserves `fubiniStudyDist`. -/
@[simp, grind =]
theorem fubiniStudyDist_map_linearIsometryEquiv (U : E ≃ₗᵢ[ℂ] F) (p q : ℙ ℂ E) :
    fubiniStudyDist (map U.toLinearEquiv.toLinearMap U.injective p)
      (map U.toLinearEquiv.toLinearMap U.injective q) = fubiniStudyDist p q :=
  fubiniStudyDist_map_linearIsometry U.toLinearIsometry p q

end UnitaryInvariance

/-! ### 3. Three-Line Hermitian Inequality, Triangle Inequalities, and Bi-Lipschitz Bounds -/

section TriangleInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Cosine of `fubiniStudyDist` recovers `fubiniStudyCos`. -/
@[simp, grind =]
theorem cos_fubiniStudyDist (p q : ℙ ℂ E) :
    Real.cos (fubiniStudyDist p q) = fubiniStudyCos p q :=
  Real.cos_arccos (by linarith [fubiniStudyCos_nonneg p q]) (fubiniStudyCos_le_one p q)

/-- Pythagorean identity `fubiniStudyCos p q ^ 2 + fubiniStudyChordalDist p q ^ 2 = 1`. -/
theorem fubiniStudyCos_sq_add_fubiniStudyChordalDist_sq (p q : ℙ ℂ E) :
    fubiniStudyCos p q ^ 2 + fubiniStudyChordalDist p q ^ 2 = 1 := by
  rw [fubiniStudyChordalDist_sq]; ring

private lemma norm_sub_inner_smul_eq_sqrt {x v : E} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) :
    ‖x - inner ℂ v x • v‖ = Real.sqrt (1 - ‖inner ℂ v x‖ ^ 2) := by
  set c : ℂ := inner ℂ v x
  have hre : RCLike.re (inner ℂ x (c • v)) = ‖c‖ ^ 2 := by
    rw [inner_smul_right, ← inner_conj_symm x v]
    change (c * starRingEnd ℂ c).re = ‖c‖ ^ 2
    rw [mul_comm, RCLike.conj_mul]; norm_cast
  have hsq : ‖x - c • v‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hre, norm_smul, hx, hv]; ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Three-line Hermitian inequality** in arbitrary Hilbert dimension. -/
theorem fubiniStudyCos_mul_sub_fubiniStudyChordalDist_mul_le (p q r : ℙ ℂ E) :
    fubiniStudyCos p q * fubiniStudyCos q r -
        fubiniStudyChordalDist p q * fubiniStudyChordalDist q r ≤
      fubiniStudyCos p r := by
  let u : E := p.unitRep; let v : E := q.unitRep; let w : E := r.unitRep
  have hu : ‖u‖ = 1 := norm_unitRep p
  have hv : ‖v‖ = 1 := norm_unitRep q
  have hw : ‖w‖ = 1 := norm_unitRep r
  let u_perp : E := u - inner ℂ v u • v
  let w_perp : E := w - inner ℂ v w • v
  have hvv : inner ℂ v v = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
  have hvw_perp : inner ℂ v w_perp = 0 := by
    rw [inner_sub_right, inner_smul_right, hvv, mul_one, sub_self]
  have hdecomp : inner ℂ u v * inner ℂ v w = inner ℂ u w - inner ℂ u_perp w_perp := by
    have hperp : inner ℂ u_perp w_perp = inner ℂ u w - inner ℂ u v * inner ℂ v w := by
      rw [inner_sub_left, inner_smul_left, hvw_perp, mul_zero, sub_zero, inner_sub_right,
        inner_smul_right]; ring
    rw [hperp]; ring
  have htri : ‖inner ℂ u v‖ * ‖inner ℂ v w‖ ≤ ‖inner ℂ u w‖ + ‖inner ℂ u_perp w_perp‖ := by
    rw [← norm_mul, hdecomp]; exact norm_sub_le _ _
  have hcs : ‖inner ℂ u_perp w_perp‖ ≤
      Real.sqrt (1 - ‖inner ℂ u v‖ ^ 2) * Real.sqrt (1 - ‖inner ℂ v w‖ ^ 2) :=
    (norm_inner_le_norm u_perp w_perp).trans_eq <| by
      rw [norm_sub_inner_smul_eq_sqrt hu hv, norm_sub_inner_smul_eq_sqrt hw hv,
        norm_inner_symm v u]
  rw [fubiniStudyChordalDist_def, fubiniStudyChordalDist_def,
    fubiniStudyCos_eq_norm_inner_unitRep p q, fubiniStudyCos_eq_norm_inner_unitRep q r,
    fubiniStudyCos_eq_norm_inner_unitRep p r]
  linarith

/-- **Geodesic Fubini–Study triangle inequality** on `ℙ ℂ E` in arbitrary Hilbert dimension. -/
theorem fubiniStudyDist_triangle (p q r : ℙ ℂ E) :
    fubiniStudyDist p r ≤ fubiniStudyDist p q + fubiniStudyDist q r := by
  have hcos : Real.cos (fubiniStudyDist p q + fubiniStudyDist q r) ≤
      Real.cos (fubiniStudyDist p r) := by
    rw [Real.cos_add, cos_fubiniStudyDist, cos_fubiniStudyDist, cos_fubiniStudyDist,
      ← fubiniStudyChordalDist_eq_sin_fubiniStudyDist,
      ← fubiniStudyChordalDist_eq_sin_fubiniStudyDist]
    exact fubiniStudyCos_mul_sub_fubiniStudyChordalDist_mul_le p q r
  have hsum_mem : fubiniStudyDist p q + fubiniStudyDist q r ∈ Icc 0 Real.pi :=
    ⟨add_nonneg (fubiniStudyDist_nonneg p q) (fubiniStudyDist_nonneg q r),
      by linarith [fubiniStudyDist_le_pi_div_two p q, fubiniStudyDist_le_pi_div_two q r]⟩
  have hpr_mem : fubiniStudyDist p r ∈ Icc 0 Real.pi :=
    ⟨fubiniStudyDist_nonneg p r,
      (fubiniStudyDist_le_pi_div_two p r).trans (half_le_self Real.pi_pos.le)⟩
  exact (Real.strictAntiOn_cos.le_iff_ge hsum_mem hpr_mem).mp hcos

/-- Upper chordal comparison bound `fubiniStudyChordalDist p q ≤ fubiniStudyDist p q`. -/
theorem fubiniStudyChordalDist_le_fubiniStudyDist (p q : ℙ ℂ E) :
    fubiniStudyChordalDist p q ≤ fubiniStudyDist p q := by
  rw [fubiniStudyChordalDist_eq_sin_fubiniStudyDist]
  exact Real.sin_le (fubiniStudyDist_nonneg p q)

/-- Sharp Jordan lower bound `2 / π * fubiniStudyDist p q ≤ fubiniStudyChordalDist p q`. -/
theorem two_div_pi_mul_fubiniStudyDist_le_fubiniStudyChordalDist (p q : ℙ ℂ E) :
    2 / Real.pi * fubiniStudyDist p q ≤ fubiniStudyChordalDist p q := by
  rw [fubiniStudyChordalDist_eq_sin_fubiniStudyDist]
  exact Real.mul_le_sin (fubiniStudyDist_nonneg p q) (fubiniStudyDist_le_pi_div_two p q)

/-- Sharp Jordan upper bound `fubiniStudyDist p q ≤ π / 2 * fubiniStudyChordalDist p q`. -/
theorem fubiniStudyDist_le_pi_div_two_mul_fubiniStudyChordalDist (p q : ℙ ℂ E) :
    fubiniStudyDist p q ≤ Real.pi / 2 * fubiniStudyChordalDist p q := by
  calc
    fubiniStudyDist p q = Real.pi / 2 * (2 / Real.pi * fubiniStudyDist p q) := by field_simp
    _ ≤ Real.pi / 2 * fubiniStudyChordalDist p q :=
      mul_le_mul_of_nonneg_left (two_div_pi_mul_fubiniStudyDist_le_fubiniStudyChordalDist p q)
        (half_pos Real.pi_pos).le

/-- **Chordal Fubini–Study triangle inequality** on `ℙ ℂ E` in arbitrary Hilbert dimension. -/
theorem fubiniStudyChordalDist_triangle (p q r : ℙ ℂ E) :
    fubiniStudyChordalDist p r ≤ fubiniStudyChordalDist p q + fubiniStudyChordalDist q r := by
  set α : ℝ := fubiniStudyDist p q; set β : ℝ := fubiniStudyDist q r
  rcases le_or_gt (α + β) (Real.pi / 2) with hle | hgt
  · have hsin : Real.sin (fubiniStudyDist p r) ≤ Real.sin (α + β) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, fubiniStudyDist_nonneg p r]) hle
        (fubiniStudyDist_triangle p q r)
    rw [← fubiniStudyChordalDist_eq_sin_fubiniStudyDist, Real.sin_add,
      ← fubiniStudyChordalDist_eq_sin_fubiniStudyDist,
      ← fubiniStudyChordalDist_eq_sin_fubiniStudyDist,
      cos_fubiniStudyDist, cos_fubiniStudyDist] at hsin
    nlinarith [fubiniStudyChordalDist_nonneg p q, fubiniStudyChordalDist_nonneg q r,
      fubiniStudyCos_le_one p q, fubiniStudyCos_le_one q r]
  · have hcos_le : Real.cos α ≤ Real.sin β := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, fubiniStudyDist_le_pi_div_two p q])
        (fubiniStudyDist_le_pi_div_two q r) (by linarith)
    have hsum_ge_one : 1 ≤ fubiniStudyChordalDist p q + fubiniStudyCos p q := by
      nlinarith [fubiniStudyCos_sq_add_fubiniStudyChordalDist_sq p q,
        fubiniStudyChordalDist_nonneg p q, fubiniStudyCos_nonneg p q]
    linarith [fubiniStudyChordalDist_eq_sin_fubiniStudyDist q r, cos_fubiniStudyDist p q,
      fubiniStudyChordalDist_le_one p r]

end TriangleInequalities

/-! ### 4. Continuity, Metric Carrier `WithFubiniStudy`, and Quotient-Topology Compatibility -/

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Joint continuity of `fubiniStudyCos` on `ℙ ℂ E × ℙ ℂ E` in the quotient topology. -/
@[continuity, fun_prop]
theorem continuous_fubiniStudyCos :
    Continuous (fun pq : ℙ ℂ E × ℙ ℂ E ↦ fubiniStudyCos pq.1 pq.2) := by
  have hqm := (isOpenQuotientMap_mk' (K := ℂ) (V := E)).prodMap
    (isOpenQuotientMap_mk' (K := ℂ) (V := E))
  rw [hqm.isQuotientMap.continuous_iff]
  have heq : ((fun pq : ℙ ℂ E × ℙ ℂ E ↦ fubiniStudyCos pq.1 pq.2) ∘ Prod.map (mk' ℂ) (mk' ℂ)) =
      fun xy : {v : E // v ≠ 0} × {v : E // v ≠ 0} ↦
        ‖inner ℂ xy.1.1 xy.2.1‖ / (‖xy.1.1‖ * ‖xy.2.1‖) := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; simp [mk'_eq_mk, fubiniStudyCos_mk]
  rw [heq]
  refine Continuous.div ?_ ?_ (fun xy ↦ mul_ne_zero (norm_ne_zero_iff.mpr xy.1.2)
      (norm_ne_zero_iff.mpr xy.2.2))
  · exact (continuous_inner.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).norm
  · exact (continuous_subtype_val.comp continuous_fst).norm.mul
      (continuous_subtype_val.comp continuous_snd).norm

/-- Joint continuity of `fubiniStudyDist` on `ℙ ℂ E × ℙ ℂ E`. -/
@[continuity, fun_prop]
theorem continuous_fubiniStudyDist :
    Continuous (fun pq : ℙ ℂ E × ℙ ℂ E ↦ fubiniStudyDist pq.1 pq.2) :=
  continuous_fubiniStudyCos.arccos

/-- Joint continuity of `fubiniStudyChordalDist` on `ℙ ℂ E × ℙ ℂ E`. -/
@[continuity, fun_prop]
theorem continuous_fubiniStudyChordalDist :
    Continuous (fun pq : ℙ ℂ E × ℙ ℂ E ↦ fubiniStudyChordalDist pq.1 pq.2) := by
  have heq : (fun pq : ℙ ℂ E × ℙ ℂ E ↦ fubiniStudyChordalDist pq.1 pq.2) =
      fun pq ↦ Real.sqrt (1 - fubiniStudyCos pq.1 pq.2 ^ 2) := by
    ext pq; exact fubiniStudyChordalDist_def pq.1 pq.2
  rw [heq]; fun_prop

/-- Every open Fubini–Study ball `{q : ℙ ℂ E | fubiniStudyDist p q < r}` is open in `ℙ ℂ E`. -/
theorem isOpen_setOf_fubiniStudyDist_lt (p : ℙ ℂ E) (r : ℝ) :
    IsOpen {q : ℙ ℂ E | fubiniStudyDist p q < r} :=
  isOpen_Iio.preimage (continuous_fubiniStudyDist.comp (Continuous.prodMk_right p))

/-- Every open chordal ball `{q : ℙ ℂ E | fubiniStudyChordalDist p q < r}` is open in `ℙ ℂ E`. -/
theorem isOpen_setOf_fubiniStudyChordalDist_lt (p : ℙ ℂ E) (r : ℝ) :
    IsOpen {q : ℙ ℂ E | fubiniStudyChordalDist p q < r} :=
  isOpen_Iio.preimage (continuous_fubiniStudyChordalDist.comp (Continuous.prodMk_right p))

/-- **Phase-aligned unit-representative lifting**: for any `p, q : ℙ ℂ E`, there exists `c : ℂ`
with `‖c‖ = 1` and `‖c • q.unitRep - p.unitRep‖ ^ 2 = 2 * (1 - fubiniStudyCos p q)`. -/
theorem exists_norm_eq_one_norm_smul_unitRep_sub_sq (p q : ℙ ℂ E) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖c • q.unitRep - p.unitRep‖ ^ 2 = 2 * (1 - fubiniStudyCos p q) := by
  rw [fubiniStudyCos_eq_norm_inner_unitRep p q]
  have hu : ‖p.unitRep‖ = 1 := norm_unitRep p
  have hv : ‖q.unitRep‖ = 1 := norm_unitRep q
  set z : ℂ := inner ℂ p.unitRep q.unitRep
  by_cases hz : z = 0
  · refine ⟨1, norm_one, ?_⟩
    have hvu : inner ℂ q.unitRep p.unitRep = 0 := by
      rw [← inner_conj_symm q.unitRep p.unitRep]
      change starRingEnd ℂ z = 0; rw [hz, map_zero]
    rw [one_smul, norm_sub_sq (𝕜 := ℂ), hv, hu, hvu, hz, norm_zero, map_zero]; ring
  · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let c : ℂ := starRingEnd ℂ z / (‖z‖ : ℂ)
    have hc : ‖c‖ = 1 := by
      rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self hnorm]
    have hmul : c * z = (‖z‖ : ℂ) := by
      dsimp [c]; rw [div_mul_eq_mul_div, RCLike.conj_mul z]
      field_simp [Complex.ofReal_ne_zero.mpr hnorm]; rfl
    have hre : RCLike.re (inner ℂ (c • q.unitRep) p.unitRep) = ‖z‖ := by
      rw [← inner_conj_symm (c • q.unitRep) p.unitRep, inner_smul_right]
      change (starRingEnd ℂ (c * z)).re = ‖z‖; rw [hmul, Complex.conj_ofReal, Complex.ofReal_re]
    refine ⟨c, hc, ?_⟩
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hc, hv, hu, hre]; ring

/-- **Quotient-topology compatibility of `fubiniStudyDist`** in arbitrary Hilbert dimension. -/
theorem isOpen_iff_fubiniStudyDist (U : Set (ℙ ℂ E)) :
    IsOpen U ↔ ∀ p ∈ U, ∃ ε > 0, ∀ q, fubiniStudyDist p q < ε → q ∈ U := by
  refine ⟨fun hU p hp ↦ ?_, fun h ↦ isOpen_iff_forall_mem_open.mpr fun p hp ↦ ?_⟩
  · let usub : {v : E // v ≠ 0} := ⟨p.unitRep, p.unitRep_ne_zero⟩
    have husub : usub ∈ mk' ℂ ⁻¹' U := by
      change mk' ℂ usub ∈ U; rwa [mk'_eq_mk, mk_unitRep]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage continuous_mk') usub husub
    refine ⟨δ / 2, half_pos hδ, fun q hq ↦ ?_⟩
    obtain ⟨c, hc, hdist⟩ := exists_norm_eq_one_norm_smul_unitRep_sub_sq p q
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ one_ne_zero)
    have hcw0 : c • q.unitRep ≠ 0 := smul_ne_zero hc0 q.unitRep_ne_zero
    have h1 : 1 - fubiniStudyCos p q ≤ fubiniStudyDist p q ^ 2 := by
      calc
        1 - fubiniStudyCos p q ≤ 1 - fubiniStudyCos p q ^ 2 := by
          nlinarith [fubiniStudyCos_nonneg p q, fubiniStudyCos_le_one p q]
        _ = fubiniStudyChordalDist p q ^ 2 := (fubiniStudyChordalDist_sq p q).symm
        _ ≤ fubiniStudyDist p q ^ 2 :=
          sq_le_sq' (by linarith [fubiniStudyChordalDist_nonneg p q, fubiniStudyDist_nonneg p q])
            (fubiniStudyChordalDist_le_fubiniStudyDist p q)
    have hlt_sq : ‖c • q.unitRep - p.unitRep‖ ^ 2 < δ ^ 2 := by
      have hq_sq : fubiniStudyDist p q ^ 2 < (δ / 2) ^ 2 :=
        sq_lt_sq' (by linarith [fubiniStudyDist_nonneg p q]) hq
      nlinarith
    have hlt : ‖c • q.unitRep - p.unitRep‖ < δ := by
      nlinarith [norm_nonneg (c • q.unitRep - p.unitRep)]
    have hmem : (⟨c • q.unitRep, hcw0⟩ : {v : E // v ≠ 0}) ∈ mk' ℂ ⁻¹' U :=
      hball (by simpa [Subtype.dist_eq, dist_eq_norm] using hlt)
    change mk' ℂ ⟨c • q.unitRep, hcw0⟩ ∈ U at hmem
    have hsmul_mk : mk ℂ (c • q.unitRep) hcw0 = q :=
      ((mk_eq_mk_iff' ℂ _ _ hcw0 q.unitRep_ne_zero).mpr ⟨c, rfl⟩).trans (mk_unitRep q)
    rwa [mk'_eq_mk, hsmul_mk] at hmem
  · obtain ⟨ε, hε, hsub⟩ := h p hp
    exact ⟨{q | fubiniStudyDist p q < ε}, fun q hq ↦ hsub q hq,
      isOpen_setOf_fubiniStudyDist_lt p ε, by simpa [fubiniStudyDist_self] using hε⟩

/-- **Quotient-topology compatibility of `fubiniStudyChordalDist`** in arbitrary dimension. -/
theorem isOpen_iff_fubiniStudyChordalDist (U : Set (ℙ ℂ E)) :
    IsOpen U ↔ ∀ p ∈ U, ∃ ε > 0, ∀ q, fubiniStudyChordalDist p q < ε → q ∈ U := by
  rw [isOpen_iff_fubiniStudyDist]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨ε, hε, hsub⟩ := h p hp
    have hpos : 0 < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
    refine ⟨2 / Real.pi * ε, mul_pos hpos hε, fun q hq ↦ hsub q ?_⟩
    exact lt_of_mul_lt_mul_left
      ((two_div_pi_mul_fubiniStudyDist_le_fubiniStudyChordalDist p q).trans_lt hq) hpos.le
  · obtain ⟨ε, hε, hsub⟩ := h p hp
    exact ⟨ε, hε, fun q hq ↦ hsub q ((fubiniStudyChordalDist_le_fubiniStudyDist p q).trans_lt hq)⟩

end Continuity

section MetricCarriers

/-- Type wrapper equipping `ℙ ℂ E` with its intrinsic Fubini–Study `MetricSpace` structure
(`dist x y = fubiniStudyDist x.proj y.proj`). -/
@[ext]
structure WithFubiniStudy (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- Wrap a projective line `p : ℙ ℂ E` in the Fubini–Study metric carrier. -/
  ofProj ::
  /-- The underlying projective line in `ℙ ℂ E`. -/
  proj : ℙ ℂ E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
/-- Wrapping in `WithFubiniStudy.ofProj` is injective. -/
@[grind =]
theorem WithFubiniStudy.ofProj_inj {p q : ℙ ℂ E} :
    WithFubiniStudy.ofProj p = WithFubiniStudy.ofProj q ↔ p = q :=
  ⟨congrArg WithFubiniStudy.proj, congrArg WithFubiniStudy.ofProj⟩

/-- `WithFubiniStudy E` is nonempty whenever `E` is nontrivial. -/
instance instNonemptyWithFubiniStudy (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Nontrivial E] : Nonempty (WithFubiniStudy E) :=
  let ⟨p⟩ := (inferInstance : Nonempty (ℙ ℂ E)); ⟨WithFubiniStudy.ofProj p⟩

/-- Intrinsic Fubini–Study `MetricSpace` structure on `WithFubiniStudy E`. -/
instance instMetricSpaceWithFubiniStudy (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : MetricSpace (WithFubiniStudy E) where
  dist x y := fubiniStudyDist x.proj y.proj
  dist_self x := fubiniStudyDist_self x.proj
  dist_comm x y := fubiniStudyDist_comm x.proj y.proj
  dist_triangle x y z := fubiniStudyDist_triangle x.proj y.proj z.proj
  eq_of_dist_eq_zero {x y} h :=
    WithFubiniStudy.ext ((fubiniStudyDist_eq_zero_iff x.proj y.proj).mp h)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
/-- Distance on `WithFubiniStudy E` equals `fubiniStudyDist` on underlying projective lines. -/
@[simp, grind =]
theorem dist_withFubiniStudy (x y : WithFubiniStudy E) :
    dist x y = fubiniStudyDist x.proj y.proj := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
/-- Distance between wrapped projective lines in `WithFubiniStudy E` is `fubiniStudyDist`. -/
@[grind =]
theorem dist_ofProj (p q : ℙ ℂ E) :
    dist (WithFubiniStudy.ofProj p) (WithFubiniStudy.ofProj q) = fubiniStudyDist p q := by rfl

/-- Canonical homeomorphism between `ℙ ℂ E` (with its quotient topology) and the Fubini–Study
metric carrier `WithFubiniStudy E`. -/
def withFubiniStudyHomeomorph (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ℙ ℂ E ≃ₜ WithFubiniStudy E where
  toFun := WithFubiniStudy.ofProj
  invFun := WithFubiniStudy.proj
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Metric.continuous_iff'.mpr fun p ε hε ↦ ?_
    filter_upwards [(isOpen_setOf_fubiniStudyDist_lt p ε).mem_nhds
      (by simpa [fubiniStudyDist_self] using hε)] with q hq
    simpa [dist_ofProj, fubiniStudyDist_comm] using hq
  continuous_invFun := by
    refine continuous_def.mpr fun U hU ↦ Metric.isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨ε, hε, hsub⟩ := (isOpen_iff_fubiniStudyDist U).mp hU x.proj hx
    refine ⟨ε, hε, fun y hy ↦ hsub y.proj ?_⟩
    rw [Metric.mem_ball, dist_withFubiniStudy, fubiniStudyDist_comm] at hy; exact hy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
/-- Forward application of `withFubiniStudyHomeomorph` wraps via `WithFubiniStudy.ofProj`. -/
@[simp, grind =]
theorem withFubiniStudyHomeomorph_apply (p : ℙ ℂ E) :
    withFubiniStudyHomeomorph E p = WithFubiniStudy.ofProj p := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
/-- Inverse application of `withFubiniStudyHomeomorph` unwraps via `WithFubiniStudy.proj`. -/
@[simp, grind =]
theorem withFubiniStudyHomeomorph_symm_apply (x : WithFubiniStudy E) :
    (withFubiniStudyHomeomorph E).symm x = x.proj := by rfl

/-- When `E` is finite-dimensional over `ℂ`, `WithFubiniStudy E` is a compact metric space. -/
instance instCompactSpaceWithFubiniStudy (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] : CompactSpace (WithFubiniStudy E) :=
  (withFubiniStudyHomeomorph E).compactSpace

/-- When `E` is nontrivial, `WithFubiniStudy E` is path-connected. -/
instance instPathConnectedSpaceWithFubiniStudy (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [Nontrivial E] : PathConnectedSpace (WithFubiniStudy E) :=
  (withFubiniStudyHomeomorph E).surjective.pathConnectedSpace
    (withFubiniStudyHomeomorph E).continuous

/-- **Fubini–Study `MetricSpace` structure directly on `ℙ ℂ E`**, constructed via
`MetricSpace.ofDistTopology` so that its induced topology is definitionally equal to
`Projectivization.instTopologicalSpace`. -/
@[expose, instance_reducible]
def fubiniStudyMetricSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    MetricSpace (ℙ ℂ E) :=
  MetricSpace.ofDistTopology fubiniStudyDist fubiniStudyDist_self fubiniStudyDist_comm
    fubiniStudyDist_triangle isOpen_iff_fubiniStudyDist
    fun p q h ↦ (fubiniStudyDist_eq_zero_iff p q).mp h

/-- Distance in `fubiniStudyMetricSpace E` is definitionally `fubiniStudyDist`. -/
@[simp, grind =]
theorem fubiniStudyMetricSpace_dist_eq (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (p q : ℙ ℂ E) :
    (fubiniStudyMetricSpace E).dist p q = fubiniStudyDist p q := rfl

/-- The topological space underlying `fubiniStudyMetricSpace E` is definitionally equal to
`Projectivization.instTopologicalSpace`. -/
theorem topologicalSpace_fubiniStudyMetricSpace_eq (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] :
    (fubiniStudyMetricSpace E).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℙ ℂ E)) := rfl

end MetricCarriers

end

end Projectivization

/-! ### 5. Isometric Bridge to `TauCeti.ComplexProjectiveSpace.WithFubiniStudy n` -/

namespace TauCeti.ComplexProjectiveSpace

noncomputable section

/-- `projectivizationEuclideanHomeomorph n` preserves the Fubini–Study geodesic distance. -/
@[simp, grind =]
theorem fubiniStudyDist_projectivizationEuclideanHomeomorph (n : ℕ)
    (p q : ComplexProjectiveSpace n) :
    Projectivization.fubiniStudyDist (projectivizationEuclideanHomeomorph n p)
      (projectivizationEuclideanHomeomorph n q) = fubiniStudyDist p q := by
  induction p using ComplexProjectiveSpace.inductionOn with | h u => ?_
  induction q using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [projectivizationEuclideanHomeomorph_mk, projectivizationEuclideanHomeomorph_mk,
    Projectivization.fubiniStudyDist_mk_of_norm_eq_one (norm_eq_of_mem_sphere u)
      (norm_eq_of_mem_sphere v), fubiniStudyDist_def, innerNorm_mk]

/-- Canonical isometric equivalence between `TauCeti.ComplexProjectiveSpace.WithFubiniStudy n` and
`Projectivization.WithFubiniStudy (EuclideanSpace ℂ (Fin (n + 1)))`. -/
def withFubiniStudyProjectivizationIsometryEquiv (n : ℕ) :
    WithFubiniStudy n ≃ᵢ Projectivization.WithFubiniStudy (EuclideanSpace ℂ (Fin (n + 1))) where
  toFun x :=
    Projectivization.WithFubiniStudy.ofProj (projectivizationEuclideanHomeomorph n x.proj)
  invFun y := WithFubiniStudy.ofProj ((projectivizationEuclideanHomeomorph n).symm y.proj)
  left_inv x := WithFubiniStudy.ext ((projectivizationEuclideanHomeomorph n).left_inv x.proj)
  right_inv y := Projectivization.WithFubiniStudy.ext
    ((projectivizationEuclideanHomeomorph n).right_inv y.proj)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp [fubiniStudyDist_projectivizationEuclideanHomeomorph]

/-- Forward application of `withFubiniStudyProjectivizationIsometryEquiv`. -/
@[simp, grind =]
theorem withFubiniStudyProjectivizationIsometryEquiv_apply (n : ℕ) (x : WithFubiniStudy n) :
    withFubiniStudyProjectivizationIsometryEquiv n x =
      Projectivization.WithFubiniStudy.ofProj (projectivizationEuclideanHomeomorph n x.proj) := by
  rfl

/-- Inverse application of `withFubiniStudyProjectivizationIsometryEquiv`. -/
@[simp, grind =]
theorem withFubiniStudyProjectivizationIsometryEquiv_symm_apply (n : ℕ)
    (y : Projectivization.WithFubiniStudy (EuclideanSpace ℂ (Fin (n + 1)))) :
    (withFubiniStudyProjectivizationIsometryEquiv n).symm y =
      WithFubiniStudy.ofProj ((projectivizationEuclideanHomeomorph n).symm y.proj) := by rfl

end

end TauCeti.ComplexProjectiveSpace

/-! ### 6. Orthogonal and Geodesic-Midpoint Benchmarks in `ℙ ℂ (EuclideanSpace ℂ (Fin 2))` -/

namespace Projectivization

noncomputable section

/-- Orthogonal standard basis lines in `ℙ ℂ (EuclideanSpace ℂ (Fin 2))` achieve the maximal
Fubini–Study geodesic distance `π / 2`. -/
theorem fubiniStudyDist_euclidean_single_zero_one :
    fubiniStudyDist
      (mk ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (by simp))
      (mk ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) (by simp)) = Real.pi / 2 := by
  rw [fubiniStudyDist_def, fubiniStudyCos_mk]
  have hinner : inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) = 0 := by
    simp [EuclideanSpace.inner_single_right]
  rw [hinner, norm_zero, zero_div, Real.arccos_zero]

/-- The diagonal line `[e₀ + e₁]` in `ℙ ℂ (EuclideanSpace ℂ (Fin 2))` lies at exact Fubini–Study
distance `π / 4` from both `[e₀]` and `[e₁]`, saturating `fubiniStudyDist_triangle`. -/
theorem fubiniStudyDist_euclidean_midpoint_add :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he₀ : e₀ ≠ 0 := by simp [e₀]
    have he₁ : e₁ ≠ 0 := by simp [e₁]
    have hsum : e₀ + e₁ ≠ 0 := by
      intro h; have h0 : (e₀ + e₁) 0 = 0 := by simp [h]
      simp [e₀, e₁] at h0
    fubiniStudyDist (mk ℂ e₀ he₀) (mk ℂ (e₀ + e₁) hsum) = Real.pi / 4 ∧
      fubiniStudyDist (mk ℂ (e₀ + e₁) hsum) (mk ℂ e₁ he₁) = Real.pi / 4 := by
  dsimp only
  have h1 : inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) = 1 := by
    simp [inner_add_right, EuclideanSpace.inner_single_left]
  have h2 : inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) = 1 := by
    simp [inner_add_left, EuclideanSpace.inner_single_right]
  have hnorm_sum : RCLike.re (inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) = 2 := by
    rw [inner_add_left, h1, ← inner_conj_symm (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) _, h2]
    norm_num
  have hnorm0 : RCLike.re (inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) = 1 := by simp
  have hnorm1 : RCLike.re (inner ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) = 1 := by simp
  have harccos : Real.arccos (Real.sqrt ((1 : ℝ) ^ 2 / (1 * 2))) = Real.pi / 4 := by
    have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 / (1 * 2)) = Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]
      refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
      rw [div_pow, Real.sq_sqrt two_pos.le]; norm_num
    rw [hsqrt, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  exact ⟨by rw [fubiniStudyDist_mk_eq_arccos_sqrt_div, h1, hnorm0, hnorm_sum, norm_one, harccos],
    by rw [fubiniStudyDist_mk_eq_arccos_sqrt_div, h2, hnorm1, hnorm_sum, norm_one,
      mul_comm (2 : ℝ) 1, harccos]⟩

end

end Projectivization
