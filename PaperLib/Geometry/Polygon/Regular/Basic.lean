module

public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

/-!
# Regular Planar Polygons: Definitions, Metric Invariants, Area, and Simplicity

Regular planar polygons (`Polygon.regularOfBasis`, `Polygon.regular`), intrinsic rotation
predicates (`Polygon.IsPosRegular`, `Polygon.IsRegular`), exact edge-length, perimeter, signed-area,
and isoperimetric-equality identities, strict positive convexity, simplicity, and convex-hull
Hausdorff and Lebesgue area for nondegenerate regular `n`-gons.

## Main declarations

* `Polygon.regularOfBasis`, `Polygon.regular`, `Polygon.IsPosRegular`, `Polygon.IsRegular`,
  `Polygon.isPosRegular_iff_exists_regularOfBasis`, `Polygon.isRegular_iff_exists_regularOfBasis`,
  `Polygon.isPosRegular_iff_exists_regular`, `Polygon.isRegular_iff_exists_regular`.
* `Polygon.dist_regularOfBasis_center`, `Polygon.isCospherical_regularOfBasis`,
  `Polygon.edgeLength_regularOfBasis`, `Polygon.isEquilateral_regularOfBasis`,
  `Polygon.perimeter_regularOfBasis`, `Polygon.signedArea_regularOfBasis`,
  `Polygon.signedArea_regularOfBasis_eq_sin_mul_cos`, `Polygon.signedArea_regularOfBasis_pos`,
  `Polygon.perimeter_regularOfBasis_sq`, `Polygon.areaForm_edgeVec_regularOfBasis_pos`,
  `Polygon.isStrictlyPosConvex_regularOfBasis`, `Polygon.isSimple_regularOfBasis`,
  `Polygon.euclideanHausdorffMeasure_real_hull_regularOfBasis`.
* `Polygon.dist_regular_center`, `Polygon.isCospherical_regular`, `Polygon.edgeLength_regular`,
  `Polygon.isEquilateral_regular`, `Polygon.perimeter_regular`, `Polygon.signedArea_regular`,
  `Polygon.perimeter_regular_sq`, `Polygon.isStrictlyPosConvex_regular`,
  `Polygon.isSimple_regular`, `Polygon.measureReal_hull_regular`.
-/

public section

open MeasureTheory Module
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Polygon

private lemma cos_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (Real.pi / n) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos],
    (div_lt_div_iff₀ hn_pos two_pos).mpr (by nlinarith [Real.pi_pos])⟩

private lemma finRotate_val_or_last {n : ℕ} (k : Fin n) :
    ((finRotate n k : ℕ) = (k : ℕ) + 1) ∨
      ((finRotate n k : ℕ) = 0 ∧ (k : ℕ) + 1 = n) := by
  rw [Fin.coe_finRotate_eq_ite]
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

/-! ### Section 1: Regular Planar Polygons and Intrinsic Rotation Predicates -/

section RegularDefs

variable {E P : Type*}

section BasisConstruction

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddTorsor E P]

/-- Regular planar `n`-gon `R_n(c, r, θ₀)` in `P` over `b : OrthonormalBasis (Fin 2) ℝ E`. -/
noncomputable def regularOfBasis (b : OrthonormalBasis (Fin 2) ℝ E) (n : ℕ) (c : P)
    (r θ₀ : ℝ) : Polygon P n :=
  ⟨fun k ↦ ((r * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n)) • b 0 +
    (r * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n)) • b 1) +ᵥ c⟩

/-- Definitional expansion of `Polygon.regularOfBasis`. -/
theorem regularOfBasis_def (b : OrthonormalBasis (Fin 2) ℝ E) (n : ℕ) (c : P) (r θ₀ : ℝ) :
    regularOfBasis b n c r θ₀ =
      ⟨fun k ↦ ((r * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n)) • b 0 +
      (r * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n)) • b 1) +ᵥ c⟩ := by rfl

/-- Evaluation of `Polygon.regularOfBasis` at vertex index `k : Fin n`. -/
@[simp, grind =] theorem regularOfBasis_apply (b : OrthonormalBasis (Fin 2) ℝ E) (n : ℕ) (c : P)
    (r θ₀ : ℝ) (k : Fin n) : regularOfBasis b n c r θ₀ k =
      ((r * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n)) • b 0 +
        (r * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n)) • b 1) +ᵥ c := by rfl

private lemma regularOfBasis_next_vec (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (c : P)
    (r θ₀ : ℝ) (k : Fin n) : regularOfBasis b n c r θ₀ (finRotate n k) -ᵥ c =
      (r * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n + 2 * Real.pi / n)) • b 0 +
        (r * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n + 2 * Real.pi / n)) • b 1 := by
  rw [regularOfBasis_apply, vadd_vsub]; rcases finRotate_val_or_last k with h | ⟨h0, hkn⟩
  · rw [h, Nat.cast_add, Nat.cast_one, show θ₀ + 2 * Real.pi * ((k : ℝ) + 1) / n =
      θ₀ + 2 * Real.pi * (k : ℝ) / n + 2 * Real.pi / n by ring]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkn' : (n : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hkn.symm
    rw [h0, Nat.cast_zero, mul_zero, zero_div, add_zero,
      show θ₀ + 2 * Real.pi * (k : ℝ) / n + 2 * Real.pi / n = θ₀ + 2 * Real.pi by
        rw [hkn']; field_simp [hn0]; ring, Real.cos_add_two_pi, Real.sin_add_two_pi]

end BasisConstruction

/-- Canonical regular planar `n`-gon `R_n(c, r, θ₀)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def regular (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  regularOfBasis (EuclideanSpace.basisFun (Fin 2) ℝ) n c r θ₀

/-- Definitional expansion of `Polygon.regular`. -/
theorem regular_def (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    regular n c r θ₀ = regularOfBasis (EuclideanSpace.basisFun (Fin 2) ℝ) n c r θ₀ := by rfl

/-- Coordinate evaluation of vertex `k` of `Polygon.regular` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem regular_apply (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ)
    (k : Fin n) (i : Fin 2) : regular n c r θ₀ k i =
      c i + if i = 0 then r * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n)
        else r * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n) := by
  rw [regular_def, regularOfBasis_apply, vadd_eq_add]
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply, add_comm]

section BasisComplexIso

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def basisComplexIso (b : OrthonormalBasis (Fin 2) ℝ E) :
    E ≃ₗᵢ[ℝ] ℂ :=
  b.equiv Complex.orthonormalBasisOneI (Equiv.refl _)

private lemma basisComplexIso_apply_zero (b : OrthonormalBasis (Fin 2) ℝ E) :
    basisComplexIso b (b 0) = 1 := by simp [basisComplexIso, OrthonormalBasis.equiv_apply]

private lemma basisComplexIso_apply_one (b : OrthonormalBasis (Fin 2) ℝ E) :
    basisComplexIso b (b 1) = Complex.I := by simp [basisComplexIso, OrthonormalBasis.equiv_apply]

private lemma basisComplexIso_polar (b : OrthonormalBasis (Fin 2) ℝ E) (r θ : ℝ) :
    basisComplexIso b ((r * Real.cos θ) • b 0 + (r * Real.sin θ) • b 1) =
      r * Complex.exp (θ * Complex.I) := by
  rw [map_add, map_smul, map_smul, basisComplexIso_apply_zero, basisComplexIso_apply_one,
    Complex.real_smul, Complex.real_smul, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_mul]; ring

private lemma basisComplexIso_orientation {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) :
    Orientation.map (Fin 2) (basisComplexIso b).toLinearEquiv o = Complex.orientation := by
  rw [← hb, ← Basis.orientation_map, show b.toBasis.map (basisComplexIso b).toLinearEquiv =
    Complex.basisOneI by
      ext i; fin_cases i <;> simp [basisComplexIso, OrthonormalBasis.equiv_apply],
    Complex.orientation]

end BasisComplexIso

section OrientedPlane

variable {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  [AddTorsor E P]

private lemma regularOfBasis_apply_eq_rotation {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) (n : ℕ) (c : P)
    (r θ₀ : ℝ) (k : Fin n) : regularOfBasis b n c r θ₀ k =
      o.rotation ((2 * Real.pi * (k : ℕ) / n : ℝ) : Real.Angle)
        ((r * Real.cos θ₀) • b 0 + (r * Real.sin θ₀) • b 1) +ᵥ c := by
  rw [regularOfBasis_apply]; congr 1; apply (basisComplexIso b).injective
  rw [o.rotation_map_complex _ (basisComplexIso b) (basisComplexIso_orientation hb)]
  simp only [map_add, map_smul, basisComplexIso_apply_zero, basisComplexIso_apply_one,
    Real.Angle.coe_toCircle, Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.real_smul,
    Real.cos_add, Real.sin_add]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma angle_finRotate {n : ℕ} (i : Fin n) :
    ((2 * Real.pi * ((finRotate n i : Fin n) : ℕ) / n : ℝ) : Real.Angle) =
      ((2 * Real.pi * (i : ℕ) / n : ℝ) : Real.Angle) +
        ((2 * Real.pi / n : ℝ) : Real.Angle) := by
  rw [← Real.Angle.coe_add]; rcases finRotate_val_or_last i with h | ⟨h0, hin⟩
  · rw [h, Nat.cast_add, Nat.cast_one]; congr 1; ring
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hin' : (n : ℝ) = (i : ℝ) + 1 := by exact_mod_cast hin.symm
    rw [h0, Nat.cast_zero, mul_zero, zero_div, show 2 * Real.pi * (i : ℝ) / n + 2 * Real.pi / n =
      2 * Real.pi by rw [hin']; field_simp [hn0], Real.Angle.coe_two_pi, Real.Angle.coe_zero]

private lemma angle_fin_neg {n : ℕ} (k : Fin n) :
    ((2 * Real.pi * ((-k : Fin n) : ℕ) / n : ℝ) : Real.Angle) =
      -((2 * Real.pi * (k : ℕ) / n : ℝ) : Real.Angle) := by
  rcases n with _ | m; · exact k.elim0
  rw [← Real.Angle.coe_neg]
  have hn0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  by_cases hk : k = 0; · subst hk; simp
  rw [show ((-k : Fin (m + 1)) : ℕ) = (m + 1) - (k : ℕ) by rw [Fin.val_neg]; simp [hk],
    Nat.cast_sub k.isLt.le, show 2 * Real.pi * (((m + 1 : ℕ) : ℝ) - (k : ℝ)) /
      ((m + 1 : ℕ) : ℝ) = 2 * Real.pi + -(2 * Real.pi * (k : ℝ) / ((m + 1 : ℕ) : ℝ)) by
      field_simp [hn0]; ring, Real.Angle.coe_add, Real.Angle.coe_two_pi, zero_add]

/-- Positively oriented regular `n`-gon predicate in `(P, E, o)` via `Orientation.rotation`. -/
def IsPosRegular (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) : Prop :=
  ∃ (c : P) (v : E), ∀ k : Fin n,
    poly k = o.rotation ((2 * Real.pi * (k : ℕ) / n : ℝ) : Real.Angle) v +ᵥ c

/-- Characterization of `Polygon.IsPosRegular` via uniform `Orientation.rotation` around a center
`c`. -/
@[grind =] theorem isPosRegular_iff {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n} :
    poly.IsPosRegular o ↔ ∃ (c : P) (v : E), ∀ k : Fin n,
      poly k = o.rotation ((2 * Real.pi * (k : ℕ) / n : ℝ) : Real.Angle) v +ᵥ c := Iff.rfl

/-- Equivalence between `IsPosRegular o` and `regularOfBasis b n c r θ₀` (`0 ≤ r`,
oriented `b`). -/
theorem isPosRegular_iff_exists_regularOfBasis {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) {poly : Polygon P n} :
    poly.IsPosRegular o ↔
      ∃ (c : P) (r θ₀ : ℝ), 0 ≤ r ∧ poly = regularOfBasis b n c r θ₀ := by
  refine ⟨fun ⟨c, v, hv⟩ ↦ ?_, fun ⟨c, r, θ₀, _, h⟩ ↦
    ⟨c, (r * Real.cos θ₀) • b 0 + (r * Real.sin θ₀) • b 1, fun k ↦
      h ▸ regularOfBasis_apply_eq_rotation hb n c r θ₀ k⟩⟩
  let z : ℂ := basisComplexIso b v
  refine ⟨c, ‖v‖, z.arg, norm_nonneg v, ext fun k ↦ ?_⟩
  have hv_polar : v = (‖v‖ * Real.cos z.arg) • b 0 + (‖v‖ * Real.sin z.arg) • b 1 := by
    apply (basisComplexIso b).injective
    rw [basisComplexIso_polar, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← (basisComplexIso b).norm_map v]
    simpa [z, Complex.ofReal_cos, Complex.ofReal_sin] using
      (Complex.norm_mul_cos_add_sin_mul_I z).symm
  rw [hv k, regularOfBasis_apply_eq_rotation hb, ← hv_polar]

/-- Coordinate characterization of `Polygon.IsPosRegular` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPosRegular_iff_exists_regular {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} :
    poly.IsPosRegular EuclideanGeometry.stdPlaneOrientation ↔
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ),
        0 ≤ r ∧ poly = regular n c r θ₀ :=
  isPosRegular_iff_exists_regularOfBasis EuclideanGeometry.stdPlaneOrientation_def.symm

/-- Every `Polygon.regularOfBasis b n c r θ₀` (`0 ≤ r`, oriented `b`) is `IsPosRegular o`. -/
theorem isPosRegular_regularOfBasis {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) (n : ℕ) (c : P) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ : ℝ) : (regularOfBasis b n c r θ₀).IsPosRegular o :=
  (isPosRegular_iff_exists_regularOfBasis hb).mpr ⟨c, r, θ₀, hr, rfl⟩

/-- Every `Polygon.regular n c r θ₀` (`0 ≤ r`) is positively oriented regular. -/
theorem isPosRegular_regular (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) : (regular n c r θ₀).IsPosRegular EuclideanGeometry.stdPlaneOrientation :=
  isPosRegular_iff_exists_regular.mpr ⟨c, r, θ₀, hr, rfl⟩

/-- Regular `n`-gon predicate in `(P, E, o)`: `poly` or `poly.reverse` is `IsPosRegular o`. -/
def IsRegular (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) : Prop :=
  poly.IsPosRegular o ∨ poly.reverse.IsPosRegular o

/-- Characterization of `Polygon.IsRegular` as positive regularity of `poly` or `poly.reverse`. -/
@[grind =] theorem isRegular_iff {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n} :
    poly.IsRegular o ↔ poly.IsPosRegular o ∨ poly.reverse.IsPosRegular o := Iff.rfl

/-- Coordinate characterization of `Polygon.IsRegular o` via `Polygon.regularOfBasis`. -/
theorem isRegular_iff_exists_regularOfBasis {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) {poly : Polygon P n} :
    poly.IsRegular o ↔
      (∃ (c : P) (r θ₀ : ℝ), 0 ≤ r ∧ poly = regularOfBasis b n c r θ₀) ∨
        (∃ (c : P) (r θ₀ : ℝ), 0 ≤ r ∧ poly.reverse = regularOfBasis b n c r θ₀) := by
  rw [isRegular_iff, isPosRegular_iff_exists_regularOfBasis hb,
    isPosRegular_iff_exists_regularOfBasis hb]

/-- Coordinate characterization of `Polygon.IsRegular` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isRegular_iff_exists_regular {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} :
    poly.IsRegular EuclideanGeometry.stdPlaneOrientation ↔
      (∃ (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ),
          0 ≤ r ∧ poly = regular n c r θ₀) ∨
        (∃ (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ),
          0 ≤ r ∧ poly.reverse = regular n c r θ₀) :=
  isRegular_iff_exists_regularOfBasis EuclideanGeometry.stdPlaneOrientation_def.symm

/-- Every positively oriented regular polygon is regular. -/
theorem IsPosRegular.isRegular {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : poly.IsPosRegular o) : poly.IsRegular o := Or.inl h

/-- Every `Polygon.regularOfBasis b n c r θ₀` (`0 ≤ r`, `b.toBasis.orientation = o`)
is regular. -/
theorem isRegular_regularOfBasis {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) (n : ℕ) (c : P) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ : ℝ) : (regularOfBasis b n c r θ₀).IsRegular o :=
  (isPosRegular_regularOfBasis hb n c hr θ₀).isRegular

/-- Every `Polygon.regular n c r θ₀` (`0 ≤ r`) is regular. -/
theorem isRegular_regular (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) :
    (regular n c r θ₀).IsRegular EuclideanGeometry.stdPlaneOrientation :=
  (isPosRegular_regular n c hr θ₀).isRegular

/-- Cyclic vertex relabelling preserves and reflects positive regularity. -/
@[simp] theorem isPosRegular_rotate_iff (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    poly.rotate.IsPosRegular o ↔ poly.IsPosRegular o := by
  refine ⟨fun ⟨c, v, hv⟩ ↦
      ⟨c, o.rotation (-((2 * Real.pi / n : ℝ) : Real.Angle)) v, fun k ↦ ?_⟩,
    fun ⟨c, v, hv⟩ ↦
      ⟨c, o.rotation ((2 * Real.pi / n : ℝ) : Real.Angle) v, fun k ↦ ?_⟩⟩
  · obtain ⟨j, rfl⟩ := (finRotate n).surjective k; have hj := hv j; rw [rotate_apply] at hj
    rw [hj, angle_finRotate j, o.rotation_rotation]; congr 2; abel_nf
  · rw [rotate_apply, hv (finRotate n k), angle_finRotate k, o.rotation_rotation, add_comm]

/-- Negating the plane orientation converts positive regularity of `poly` into positive regularity
of `poly.reverse`. -/
@[simp] theorem isPosRegular_neg_orientation_iff (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P n) : poly.IsPosRegular (-o) ↔ poly.reverse.IsPosRegular o := by
  refine ⟨fun ⟨c, v, hv⟩ ↦ ⟨c, v, fun k ↦ ?_⟩,
    fun ⟨c, v, hv⟩ ↦ ⟨c, v, fun k ↦ ?_⟩⟩
  · rw [reverse_apply, hv (-k), o.rotation_neg_orientation_eq_neg, angle_fin_neg, neg_neg]
  · have hk := hv (-k); rw [reverse_apply, neg_neg, angle_fin_neg] at hk
    rw [hk, o.rotation_neg_orientation_eq_neg]

/-- Reversing vertex cyclic order preserves and reflects regularity. -/
@[simp] theorem isRegular_reverse_iff (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    poly.reverse.IsRegular o ↔ poly.IsRegular o := by
  rw [isRegular_iff, isRegular_iff, reverse_reverse, or_comm]

/-- Cyclic vertex relabelling preserves and reflects regularity. -/
@[simp] theorem isRegular_rotate_iff (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    poly.rotate.IsRegular o ↔ poly.IsRegular o := by
  rw [isRegular_iff, isRegular_iff, ← isPosRegular_neg_orientation_iff,
    ← isPosRegular_neg_orientation_iff, isPosRegular_rotate_iff, isPosRegular_rotate_iff]

/-- Negating the plane orientation preserves and reflects regularity. -/
@[simp] theorem isRegular_neg_orientation_iff (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    poly.IsRegular (-o) ↔ poly.IsRegular o := by
  rw [isRegular_iff, isPosRegular_neg_orientation_iff, isPosRegular_neg_orientation_iff,
    reverse_reverse, or_comm, ← isRegular_iff]

/-- Every constant polygon `⟨fun _ ↦ c⟩` is positively oriented regular (`r = 0`). -/
theorem isPosRegular_const (o : Orientation ℝ E (Fin 2)) (c : P) :
    (⟨fun _ ↦ c⟩ : Polygon P n).IsPosRegular o := ⟨c, 0, fun _ ↦ by simp⟩

end OrientedPlane

end RegularDefs

/-! ### Section 2: Metric, Area, Convexity Support, and Simplicity of Regular Polygons -/

section RegularMetricAndArea

variable {E P : Type*} {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section MetricProps

variable [MetricSpace P] [NormedAddTorsor E P]

private lemma norm_polar_vec (b : OrthonormalBasis (Fin 2) ℝ E) (r θ : ℝ) :
    ‖(r * Real.cos θ) • b 0 + (r * Real.sin θ) • b 1‖ = |r| := by
  rw [← (basisComplexIso b).norm_map, basisComplexIso_polar, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_polar_diff (b : OrthonormalBasis (Fin 2) ℝ E) (r α δ : ℝ) :
    ‖((r * Real.cos (α + δ)) • b 0 + (r * Real.sin (α + δ)) • b 1) -
      ((r * Real.cos α) • b 0 + (r * Real.sin α) • b 1)‖ =
      2 * |r| * |Real.sin (δ / 2)| := by
  rw [show ((r * Real.cos (α + δ)) • b 0 + (r * Real.sin (α + δ)) • b 1) -
      ((r * Real.cos α) • b 0 + (r * Real.sin α) • b 1) =
      (r * (Real.cos (α + δ) - Real.cos α)) • b 0 +
        (r * (Real.sin (α + δ) - Real.sin α)) • b 1 by module]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_add_sq_real, norm_smul, norm_smul, b.orthonormal.1 0, b.orthonormal.1 1,
    inner_smul_left, inner_smul_right, b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, mul_pow, sq_abs]
  have hcd : Real.cos (α + δ) * Real.cos α + Real.sin (α + δ) * Real.sin α = Real.cos δ := by
    simpa [add_sub_cancel_left] using (Real.cos_sub (α + δ) α).symm
  have hc2 : Real.cos δ = Real.cos (δ / 2) ^ 2 - Real.sin (δ / 2) ^ 2 := by
    simpa [show 2 * (δ / 2) = δ by ring] using Real.cos_two_mul' (δ / 2)
  nlinarith [Real.cos_sq_add_sin_sq (α + δ), Real.cos_sq_add_sin_sq α,
    Real.sin_sq_add_cos_sq (δ / 2), sq_nonneg r]

/-- Every vertex of `Polygon.regularOfBasis b n c r θ₀` (`0 ≤ r`) has distance `r`
from `c`. -/
@[grind =] theorem dist_regularOfBasis_center (b : OrthonormalBasis (Fin 2) ℝ E) (n : ℕ)
    (c : P) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) (k : Fin n) :
    dist (regularOfBasis b n c r θ₀ k) c = r := by
  rw [regularOfBasis_apply, dist_eq_norm_vsub E, vadd_vsub, norm_polar_vec, abs_of_nonneg hr]

/-- Every `Polygon.regularOfBasis b n c r θ₀` is cospherical. -/
theorem isCospherical_regularOfBasis (b : OrthonormalBasis (Fin 2) ℝ E) (n : ℕ) (c : P)
    (r θ₀ : ℝ) : (regularOfBasis b n c r θ₀).IsCospherical := by
  rw [isCospherical_iff]; refine ⟨c, |r|, ?_⟩; rintro _ ⟨k, rfl⟩
  rw [regularOfBasis_apply, dist_eq_norm_vsub E, vadd_vsub, norm_polar_vec]

private lemma edgeLength_regularOfBasis_eq_abs (b : OrthonormalBasis (Fin 2) ℝ E) (n : ℕ)
    (c : P) (r θ₀ : ℝ) (k : Fin n) :
    (regularOfBasis b n c r θ₀).edgeLength k = 2 * |r| * |Real.sin (Real.pi / n)| := by
  rw [edgeLength_eq_norm_edgeVec, edgeVec_def,
    show regularOfBasis b n c r θ₀ (finRotate n k) -ᵥ regularOfBasis b n c r θ₀ k =
      (regularOfBasis b n c r θ₀ (finRotate n k) -ᵥ c) -
        (regularOfBasis b n c r θ₀ k -ᵥ c) from (vsub_sub_vsub_cancel_right _ _ c).symm,
    regularOfBasis_next_vec, regularOfBasis_apply, vadd_vsub, norm_polar_diff,
    show 2 * Real.pi / (n : ℝ) / 2 = Real.pi / n by ring]

/-- Edge length of `Polygon.regularOfBasis b n c r θ₀` (`2 ≤ n`, `0 ≤ r`). -/
theorem edgeLength_regularOfBasis (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 2 ≤ n)
    (c : P) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) (k : Fin n) :
    (regularOfBasis b n c r θ₀).edgeLength k = 2 * r * Real.sin (Real.pi / n) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsin : 0 ≤ Real.sin (Real.pi / n) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (by linarith))
      (div_le_self Real.pi_pos.le (by linarith))
  rw [edgeLength_regularOfBasis_eq_abs, abs_of_nonneg hr, abs_of_nonneg hsin]

/-- Every `Polygon.regularOfBasis b n c r θ₀` is equilateral. -/
theorem isEquilateral_regularOfBasis (b : OrthonormalBasis (Fin 2) ℝ E) (n : ℕ) (c : P)
    (r θ₀ : ℝ) : (regularOfBasis b n c r θ₀).IsEquilateral := fun i j ↦ by
  rw [edgeLength_regularOfBasis_eq_abs, edgeLength_regularOfBasis_eq_abs]

/-- Perimeter of `Polygon.regularOfBasis b n c r θ₀` (`2 ≤ n`, `0 ≤ r`). -/
theorem perimeter_regularOfBasis (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 2 ≤ n)
    (c : P) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    (regularOfBasis b n c r θ₀).perimeter = 2 * n * r * Real.sin (Real.pi / n) := by
  rw [perimeter_def]; simp_rw [edgeLength_regularOfBasis b hn c hr θ₀]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

end MetricProps

section AreaAndSimplicity

variable [Fact (finrank ℝ E = 2)] [AddTorsor E P]

private lemma areaForm_polar_vecs {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)}
    (hb : b.toBasis.orientation = o) (r α β : ℝ) :
    o.areaForm ((r * Real.cos α) • b 0 + (r * Real.sin α) • b 1)
        ((r * Real.cos β) • b 0 + (r * Real.sin β) • b 1) = r ^ 2 * Real.sin (β - α) := by
  rw [o.areaForm_map_complex (basisComplexIso b) (basisComplexIso_orientation hb)]
  simp only [map_add, map_smul, basisComplexIso_apply_zero, basisComplexIso_apply_one,
    Complex.real_smul, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Real.sin_sub]; ring

/-- Oriented signed area of `Polygon.regularOfBasis b n c r θ₀` (for all `n : ℕ`). -/
theorem signedArea_regularOfBasis {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) (n : ℕ) (c : P)
    (r θ₀ : ℝ) :
    (regularOfBasis b n c r θ₀).signedArea o =
      2⁻¹ * n * r ^ 2 * Real.sin (2 * Real.pi / n) := by
  rw [signedArea_eq_shoelaceAt o c, shoelaceAt_def]
  simp_rw [show ∀ i : Fin n, o.areaForm (regularOfBasis b n c r θ₀ i -ᵥ c)
      (regularOfBasis b n c r θ₀ (finRotate n i) -ᵥ c) =
        r ^ 2 * Real.sin (2 * Real.pi / n) from
    fun i ↦ by
      rw [regularOfBasis_next_vec, regularOfBasis_apply, vadd_vsub, areaForm_polar_vecs hb,
      add_sub_cancel_left]]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Half-angle signed area formula for `Polygon.regularOfBasis` (for all `n : ℕ`). -/
theorem signedArea_regularOfBasis_eq_sin_mul_cos {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) (n : ℕ) (c : P)
    (r θ₀ : ℝ) :
    (regularOfBasis b n c r θ₀).signedArea o =
      n * r ^ 2 * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) := by
  rw [signedArea_regularOfBasis hb, show 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / n) by ring,
    Real.sin_two_mul]; ring

/-- Strictly positive signed area of `Polygon.regularOfBasis` (`3 ≤ n`, `0 < r`). -/
theorem signedArea_regularOfBasis_pos {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n)
    (c : P) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    0 < (regularOfBasis b n c r θ₀).signedArea o := by
  rw [signedArea_regularOfBasis hb]; have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsin : 0 < Real.sin (2 * Real.pi / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) hn_pos)
      ((div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos]))
  positivity

private lemma sin_area_chord_identity (δ t : ℝ) : Real.sin (t - δ) - Real.sin t + Real.sin δ =
    4 * Real.sin (δ / 2) * Real.sin (t / 2) * Real.sin ((t - δ) / 2) := by
  have h : Real.sin (2 * ((t - δ) / 2)) - Real.sin (2 * (δ / 2 + (t - δ) / 2)) +
      Real.sin (2 * (δ / 2)) =
      4 * Real.sin (δ / 2) * Real.sin (δ / 2 + (t - δ) / 2) * Real.sin ((t - δ) / 2) := by
    simp only [Real.sin_two_mul, Real.sin_add, Real.cos_add]
    linear_combination
      -2 * Real.sin ((t - δ) / 2) * Real.cos ((t - δ) / 2) * Real.sin_sq_add_cos_sq (δ / 2) -
        2 * Real.sin (δ / 2) * Real.cos (δ / 2) * Real.sin_sq_add_cos_sq ((t - δ) / 2)
  rwa [show 2 * ((t - δ) / 2) = t - δ by ring, show 2 * (δ / 2 + (t - δ) / 2) = t by ring,
    show 2 * (δ / 2) = δ by ring, show δ / 2 + (t - δ) / 2 = t / 2 by ring] at h

/-- Strict positive edge-half-plane support of `regularOfBasis` (`3 ≤ n`, `0 < r`). -/
theorem areaForm_edgeVec_regularOfBasis_pos {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n)
    (c : P) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) {i k : Fin n} (hki : k ≠ i)
    (hkr : k ≠ finRotate n i) :
    0 < o.areaForm ((regularOfBasis b n c r θ₀).edgeVec i)
      (regularOfBasis b n c r θ₀ k -ᵥ regularOfBasis b n c r θ₀ i) := by
  set R := regularOfBasis b n c r θ₀
  have hbilin : o.areaForm (R.edgeVec i) (R k -ᵥ R i) =
      o.areaForm (R (finRotate n i) -ᵥ c) (R k -ᵥ c) - o.areaForm (R i -ᵥ c) (R k -ᵥ c) +
        o.areaForm (R i -ᵥ c) (R (finRotate n i) -ᵥ c) := by
    rw [show R.edgeVec i = (R (finRotate n i) -ᵥ c) - (R i -ᵥ c) by
        rw [edgeVec_def, vsub_sub_vsub_cancel_right],
      show R k -ᵥ R i = (R k -ᵥ c) - (R i -ᵥ c) from (vsub_sub_vsub_cancel_right _ _ c).symm]
    simp only [map_sub, LinearMap.sub_apply, o.areaForm_apply_self, sub_zero]
    rw [o.areaForm_swap (R (finRotate n i) -ᵥ c) (R i -ᵥ c)]; ring
  set m : ℕ :=
    if (i : ℕ) ≤ (k : ℕ) then (k : ℕ) - (i : ℕ) else n + (k : ℕ) - (i : ℕ)
  have hm_bounds : 2 ≤ m ∧ m < n := by
    have hi := i.isLt; have hk := k.isLt
    have hne0 : m ≠ 0 := fun hm0 ↦
      hki (Fin.ext (by dsimp [m] at hm0; split_ifs at hm0 <;> omega))
    have hne1 : m ≠ 1 := fun hm1 ↦ hkr <| Fin.ext <| by
      rcases finRotate_val_or_last i with h | ⟨h0, hin⟩
      · rw [h]; dsimp [m] at hm1; split_ifs at hm1 <;> omega
      · rw [h0]; dsimp [m] at hm1; split_ifs at hm1 <;> omega
    exact ⟨by omega, by dsimp [m]; split_ifs <;> omega⟩
  have hk_vec : R k -ᵥ c =
      (r * Real.cos (θ₀ + 2 * Real.pi * (i : ℕ) / n + 2 * Real.pi * m / n)) • b 0 +
        (r * Real.sin (θ₀ + 2 * Real.pi * (i : ℕ) / n + 2 * Real.pi * m / n)) • b 1 := by
    dsimp [R]; rw [regularOfBasis_apply, vadd_vsub]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hik : (i : ℕ) ≤ (k : ℕ)
    · have hm_eq : (m : ℝ) = (k : ℝ) - (i : ℝ) := by
        rw [show m = (k : ℕ) - (i : ℕ) by dsimp [m]; simp [hik], Nat.cast_sub hik]
      rw [show θ₀ + 2 * Real.pi * (k : ℝ) / n =
        θ₀ + 2 * Real.pi * (i : ℝ) / n + 2 * Real.pi * (m : ℝ) / n by rw [hm_eq]; ring]
    · have hm_eq : (m : ℝ) = (n : ℝ) + (k : ℝ) - (i : ℝ) := by
        rw [show m = n + (k : ℕ) - (i : ℕ) by dsimp [m]; simp [hik],
          Nat.cast_sub (by have := i.isLt; omega), Nat.cast_add]
      rw [show θ₀ + 2 * Real.pi * (i : ℝ) / n + 2 * Real.pi * (m : ℝ) / n =
          (θ₀ + 2 * Real.pi * (k : ℝ) / n) + 2 * Real.pi by rw [hm_eq]; field_simp [hn0]; ring,
        Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [hbilin, regularOfBasis_next_vec, hk_vec, regularOfBasis_apply, vadd_vsub,
    areaForm_polar_vecs hb, areaForm_polar_vecs hb, areaForm_polar_vecs hb]
  set δ : ℝ := 2 * Real.pi / n; set t : ℝ := 2 * Real.pi * m / n
  rw [show (θ₀ + 2 * Real.pi * (i : ℝ) / n + t) -
        (θ₀ + 2 * Real.pi * (i : ℝ) / n + δ) = t - δ by ring,
    show (θ₀ + 2 * Real.pi * (i : ℝ) / n + t) -
        (θ₀ + 2 * Real.pi * (i : ℝ) / n) = t by ring,
    show (θ₀ + 2 * Real.pi * (i : ℝ) / n + δ) -
        (θ₀ + 2 * Real.pi * (i : ℝ) / n) = δ by ring,
    show r ^ 2 * Real.sin (t - δ) - r ^ 2 * Real.sin t + r ^ 2 * Real.sin δ =
      r ^ 2 * (Real.sin (t - δ) - Real.sin t + Real.sin δ) by ring, sin_area_chord_identity]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm_bounds.1
  have hmn : (m : ℝ) < n := by exact_mod_cast hm_bounds.2
  have hs_pos : ∀ c : ℝ, 0 < c → c < n → 0 < Real.sin (Real.pi * c / n) := fun c hc0 hcn ↦
    Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hc0) hn_pos)
      ((div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos]))
  have hs1 : 0 < Real.sin (δ / 2) := by
    rw [show δ / 2 = Real.pi * 1 / n by dsimp [δ]; ring]; exact hs_pos 1 zero_lt_one (by linarith)
  have hs2 : 0 < Real.sin (t / 2) := by
    rw [show t / 2 = Real.pi * m / n by dsimp [t]; ring]; exact hs_pos m (by linarith) hmn
  have hs3 : 0 < Real.sin ((t - δ) / 2) := by
    rw [show (t - δ) / 2 = Real.pi * (m - 1) / n by dsimp [t, δ]; ring]
    exact hs_pos (m - 1) (by linarith) (by linarith)
  positivity

/-- Every nondegenerate regular `n`-gon (`3 ≤ n`, `0 < r`) is strictly positively convex. -/
theorem isStrictlyPosConvex_regularOfBasis {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n)
    (c : P) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    (regularOfBasis b n c r θ₀).IsStrictlyPosConvex o :=
  ⟨hn, fun _ _ hki hkr ↦ mem_openEdgeHalfPlane_iff.mpr
    (areaForm_edgeVec_regularOfBasis_pos hb hn c hr θ₀ hki hkr)⟩

/-- Every nondegenerate regular `n`-gon (`3 ≤ n`, `0 < r`) is simple (`Polygon.IsSimple ℝ`). -/
theorem isSimple_regularOfBasis (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 3 ≤ n)
    (c : P) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) : (regularOfBasis b n c r θ₀).IsSimple ℝ :=
  (isStrictlyPosConvex_regularOfBasis rfl hn c hr θ₀).isSimple

end AreaAndSimplicity

/-- Two-dimensional Euclidean Hausdorff area of `(regularOfBasis b n c r θ₀).hull ℝ`
(`3 ≤ n`, `0 < r`). -/
theorem euclideanHausdorffMeasure_real_hull_regularOfBasis [Fact (finrank ℝ E = 2)]
    [MeasurableSpace E] [BorelSpace E] {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n)
    (c : E) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    μHE[2].real ((regularOfBasis b n c r θ₀).hull ℝ) =
      (regularOfBasis b n c r θ₀).signedArea o :=
  IsStrictlyPosConvex.euclideanHausdorffMeasure_real_hull_eq_signedArea
    (isStrictlyPosConvex_regularOfBasis hb hn c hr θ₀)

/-- Regular `n`-gon isoperimetric identity (`3 ≤ n`, `0 ≤ r`). -/
theorem perimeter_regularOfBasis_sq [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    {b : OrthonormalBasis (Fin 2) ℝ E} {o : Orientation ℝ E (Fin 2)}
    (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 3 ≤ n) (c : P) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) : (regularOfBasis b n c r θ₀).perimeter ^ 2 =
      4 * n * Real.tan (Real.pi / n) * (regularOfBasis b n c r θ₀).signedArea o := by
  rw [perimeter_regularOfBasis b (by omega) c hr θ₀,
    signedArea_regularOfBasis_eq_sin_mul_cos hb n c r θ₀, Real.tan_eq_sin_div_cos]
  have hcos := (cos_pi_div_pos hn).ne'; field_simp [hcos]; ring

/-- Every vertex of `Polygon.regular n c r θ₀` (`0 ≤ r`) has distance `r` from `c`. -/
@[simp, grind =] theorem dist_regular_center (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ : ℝ) (k : Fin n) : dist (regular n c r θ₀ k) c = r :=
  dist_regularOfBasis_center _ n c hr θ₀ k

/-- Every `Polygon.regular n c r θ₀` is cospherical. -/
theorem isCospherical_regular (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    (regular n c r θ₀).IsCospherical := isCospherical_regularOfBasis _ n c r θ₀

/-- Edge length of `Polygon.regular n c r θ₀` (`2 ≤ n`, `0 ≤ r`). -/
theorem edgeLength_regular {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ : ℝ) (k : Fin n) :
    (regular n c r θ₀).edgeLength k = 2 * r * Real.sin (Real.pi / n) :=
  edgeLength_regularOfBasis _ hn c hr θ₀ k

/-- Every `Polygon.regular n c r θ₀` is equilateral. -/
theorem isEquilateral_regular (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    (regular n c r θ₀).IsEquilateral := isEquilateral_regularOfBasis _ n c r θ₀

/-- Perimeter of `Polygon.regular n c r θ₀` (`2 ≤ n`, `0 ≤ r`). -/
theorem perimeter_regular {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ : ℝ) :
    (regular n c r θ₀).perimeter = 2 * n * r * Real.sin (Real.pi / n) :=
  perimeter_regularOfBasis _ hn c hr θ₀

/-- Oriented signed area of `Polygon.regular n c r θ₀` (for all `n : ℕ`). -/
theorem signedArea_regular (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    (regular n c r θ₀).signedArea EuclideanGeometry.stdPlaneOrientation =
      2⁻¹ * n * r ^ 2 * Real.sin (2 * Real.pi / n) :=
  signedArea_regularOfBasis EuclideanGeometry.stdPlaneOrientation_def.symm n c r θ₀

/-- Exact isoperimetric identity on `Polygon.regular n c r θ₀` (`3 ≤ n`, `0 ≤ r`). -/
theorem perimeter_regular_sq {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ : ℝ) : (regular n c r θ₀).perimeter ^ 2 =
      4 * n * Real.tan (Real.pi / n) *
        (regular n c r θ₀).signedArea EuclideanGeometry.stdPlaneOrientation :=
  perimeter_regularOfBasis_sq EuclideanGeometry.stdPlaneOrientation_def.symm hn c hr θ₀

/-- Every `Polygon.regular n c r θ₀` with `3 ≤ n` and `0 < r` is strictly positively convex. -/
theorem isStrictlyPosConvex_regular {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) :
    (regular n c r θ₀).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
  isStrictlyPosConvex_regularOfBasis EuclideanGeometry.stdPlaneOrientation_def.symm hn c hr θ₀

/-- Every `Polygon.regular n c r θ₀` with `3 ≤ n` and `0 < r` is a simple polygon. -/
theorem isSimple_regular {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) : (regular n c r θ₀).IsSimple ℝ :=
  isSimple_regularOfBasis _ hn c hr θ₀

/-- Lebesgue real area of `(regular n c r θ₀).hull ℝ` (`3 ≤ n`, `0 < r`). -/
theorem measureReal_hull_regular {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) :
    volume.real ((regular n c r θ₀).hull ℝ) =
      (regular n c r θ₀).signedArea EuclideanGeometry.stdPlaneOrientation :=
  (isStrictlyPosConvex_regular hn c hr θ₀).measureReal_hull_eq_signedArea

end RegularMetricAndArea

end Polygon
