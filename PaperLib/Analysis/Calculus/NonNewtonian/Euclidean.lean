module

public import PaperLib.Analysis.Calculus.NonNewtonian.Complex
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Non-Newtonian Euclidean Spaces, Trigonometry, Calculus, and Frenet Apparatus

This module develops $n$-dimensional Grossman--Katz non-Newtonian Euclidean spaces
`PaperLib.NonNewtonianEuclideanSpace α n` ($\mathbb{E}_\alpha^n \simeq \mathbb{R}_\alpha^n$)
for an arbitrary injective generator `α : ℝ ↪ ℝ`, together with non-Newtonian trigonometric
functions, derivative conjugation and Leibniz rules over `PaperLib.NonNewtonianReal α`, and the
three-dimensional non-Newtonian Frenet--Serret apparatus, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.NonNewtonianEuclideanSpace`, `PaperLib.NonNewtonianEuclideanSpace.ofEuclidean`,
  `PaperLib.NonNewtonianEuclideanSpace.ofFin`, `PaperLib.NonNewtonianEuclideanSpace.coord`,
  `PaperLib.NonNewtonianEuclideanSpace.vec3`,
  `PaperLib.NonNewtonianEuclideanSpace.toEuclideanAddEquiv`: the $n$-dimensional non-Newtonian
  Euclidean carrier transported from `EuclideanSpace ℝ (Fin n)` along `α`.
* `PaperLib.NonNewtonianEuclideanSpace.nnInner`, `PaperLib.NonNewtonianEuclideanSpace.nnNorm`,
  `PaperLib.NonNewtonianEuclideanSpace.nnCross3`: inner product, norm, and 3D cross product on
  `PaperLib.NonNewtonianEuclideanSpace α n`.
* `PaperLib.NonNewtonianReal.nnSin`, `PaperLib.NonNewtonianReal.nnCos`,
  `PaperLib.NonNewtonianReal.nnTan`, `PaperLib.NonNewtonianReal.nnCot`,
  `PaperLib.NonNewtonianReal.nnArccos`: non-Newtonian trigonometric functions on
  `PaperLib.NonNewtonianReal α`.
* `PaperLib.NonNewtonianEuclideanSpace.conjCurve`,
  `PaperLib.NonNewtonianEuclideanSpace.nnCurveTangent`,
  `PaperLib.NonNewtonianEuclideanSpace.nnCurveNormalAccel`,
  `PaperLib.NonNewtonianEuclideanSpace.nnFrenetCurvature`,
  `PaperLib.NonNewtonianEuclideanSpace.nnPrincipalNormal`,
  `PaperLib.NonNewtonianEuclideanSpace.nnCurveBinormal`,
  `PaperLib.NonNewtonianEuclideanSpace.nnFrenetTorsion`: Euclidean-conjugated curve and
  non-Newtonian Frenet--Serret invariants.

## Main results

* Algebraic, normed, and metric instances:
  `PaperLib.NonNewtonianEuclideanSpace.instNormedAddCommGroup`,
  `PaperLib.NonNewtonianEuclideanSpace.instNormedSpace`,
  `PaperLib.NonNewtonianEuclideanSpace.instCompleteSpace`,
  `PaperLib.NonNewtonianEuclideanSpace.instProperSpace`,
  `PaperLib.NonNewtonianEuclideanSpace.instFiniteDimensional`,
  `PaperLib.NonNewtonianEuclideanSpace.instNonNewtonianDist`,
  `PaperLib.NonNewtonianEuclideanSpace.instIsNonNewtonianMetricSpace`, and
  `PaperLib.NonNewtonianEuclideanSpace.isometry_toEuclidean`.
* Inner product, norm, and 3D cross product identities:
  `PaperLib.NonNewtonianEuclideanSpace.nnInner_self_eq_nnNorm_sq`,
  `PaperLib.NonNewtonianEuclideanSpace.abs_nnInner_le_nnNorm_mul_nnNorm`,
  `PaperLib.NonNewtonianEuclideanSpace.nnInner_nnCross3_left`,
  `PaperLib.NonNewtonianEuclideanSpace.nnInner_nnCross3_right`,
  `PaperLib.NonNewtonianEuclideanSpace.nnNorm_nnCross3_sq`, and
  `PaperLib.NonNewtonianEuclideanSpace.nnCross3_eq_zero_iff`.
* Trigonometric identities and derivatives:
  `PaperLib.NonNewtonianReal.nnSin_sq_add_nnCos_sq`, `PaperLib.NonNewtonianReal.nnCos_neg`,
  `PaperLib.NonNewtonianReal.nnSin_neg`, `PaperLib.NonNewtonianReal.nnCos_nnArccos`,
  `PaperLib.NonNewtonianReal.nnArccos_nnCos`,
  `PaperLib.NonNewtonianEuclideanSpace.hasDerivAt_nnSin`, and
  `PaperLib.NonNewtonianEuclideanSpace.hasDerivAt_nnCos`.
* Derivative conjugation and Leibniz rules:
  `PaperLib.NonNewtonianEuclideanSpace.hasDerivAt_iff_toEuclidean`,
  `PaperLib.NonNewtonianEuclideanSpace.hasDerivAt_iff_toReal`,
  `PaperLib.NonNewtonianEuclideanSpace.deriv_toEuclidean`,
  `PaperLib.NonNewtonianEuclideanSpace.deriv_toReal`,
  `PaperLib.NonNewtonianEuclideanSpace.expGenerator_deriv_val`,
  `PaperLib.NonNewtonianEuclideanSpace.hasDerivAt_nnSmul`,
  `PaperLib.NonNewtonianEuclideanSpace.hasDerivAt_nnInner`, and
  `PaperLib.NonNewtonianEuclideanSpace.hasDerivAt_nnCross3`.
* Non-Newtonian Frenet--Serret equations:
  `PaperLib.NonNewtonianEuclideanSpace.nn_frenet_serret_equations`,
  `PaperLib.NonNewtonianEuclideanSpace.nn_frenet_serret_equations_unitSpeed`,
  `PaperLib.NonNewtonianEuclideanSpace.nnFrenetTorsion_eq_nnInner_of_unitSpeed`,
  `PaperLib.NonNewtonianEuclideanSpace.nnCurveNormalAccel_of_unitSpeed`,
  `PaperLib.NonNewtonianEuclideanSpace.nnFrenetCurvature_of_unitSpeed`, and
  `PaperLib.NonNewtonianEuclideanSpace.nnPrincipalNormal_of_unitSpeed`.

## References

* M. Grossman and R. Katz, *Non-Newtonian Calculus*, Lee Press, Pigeon Cove, MA, 1972.
* A. E. Bashirov, E. M. Kurpınar, and A. Özyapıcı, "Multiplicative calculus and its applications",
  *Journal of Mathematical Analysis and Applications* (2008), `doi:10.1016/j.jmaa.2007.03.081`.
* A. F. Çakmak and F. Başar, "Some new results on sequence spaces with respect to non-Newtonian
  calculus", *Journal of Inequalities and Applications* (2012), `doi:10.1186/1029-242x-2012-228`.
* A. F. Çakmak and F. Başar, "Certain Spaces of Functions over the Field of Non-Newtonian
  Complex Numbers", *Abstract and Applied Analysis* (2014), `doi:10.1155/2014/236124`.
-/

public section

open Filter InnerProductGeometry
open scoped Topology RealInnerProductSpace

namespace PaperLib

/-! ### 1. Non-Newtonian Euclidean Space Carrier and Algebraic/Normed Structure -/

/-- The $n$-dimensional non-Newtonian Euclidean space
$\mathbb{E}_\alpha^n \simeq \mathbb{R}_\alpha^n$ associated to an injective generator
`α : ℝ ↪ ℝ`, realized by transporting `EuclideanSpace ℝ (Fin n)` along the canonical field
isomorphism `NonNewtonianReal.toReal : NonNewtonianReal α ≃+* ℝ`. -/
structure NonNewtonianEuclideanSpace (α : ℝ ↪ ℝ) (n : ℕ) where
  /-- The underlying Euclidean vector in `EuclideanSpace ℝ (Fin n)` obtained by applying `α⁻¹`
  coordinatewise. -/
  toEuclidean : EuclideanSpace ℝ (Fin n)

namespace NonNewtonianEuclideanSpace

section Carrier

/-- Extensionality lemma for `NonNewtonianEuclideanSpace α n`. -/
@[ext]
theorem ext {α : ℝ ↪ ℝ} {n : ℕ} {u v : NonNewtonianEuclideanSpace α n}
    (h : u.toEuclidean = v.toEuclidean) : u = v := by
  cases u; cases v; congr

/-- Construct an element of `NonNewtonianEuclideanSpace α n` from a vector in
`EuclideanSpace ℝ (Fin n)`. -/
def ofEuclidean (α : ℝ ↪ ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    NonNewtonianEuclideanSpace α n :=
  ⟨v⟩

/-- Definitional expansion of `NonNewtonianEuclideanSpace.ofEuclidean`. -/
theorem ofEuclidean_def (α : ℝ ↪ ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean α v = ⟨v⟩ := by rfl

@[simp]
theorem toEuclidean_ofEuclidean (α : ℝ ↪ ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (ofEuclidean α v).toEuclidean = v := by rfl

@[simp]
theorem ofEuclidean_toEuclidean {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    ofEuclidean α u.toEuclidean = u := by rfl

/-- `toEuclidean` is injective on `NonNewtonianEuclideanSpace α n`. -/
theorem toEuclidean_injective (α : ℝ ↪ ℝ) (n : ℕ) :
    Function.Injective (toEuclidean : NonNewtonianEuclideanSpace α n → EuclideanSpace ℝ (Fin n)) :=
  fun _ _ h ↦ ext h

/-- `toEuclidean` is surjective onto `EuclideanSpace ℝ (Fin n)`. -/
theorem toEuclidean_surjective (α : ℝ ↪ ℝ) (n : ℕ) :
    Function.Surjective (toEuclidean : NonNewtonianEuclideanSpace α n → EuclideanSpace ℝ (Fin n)) :=
  fun v ↦ ⟨ofEuclidean α v, by rfl⟩

/-- `ofEuclidean α` is surjective onto `NonNewtonianEuclideanSpace α n`. -/
theorem ofEuclidean_surjective (α : ℝ ↪ ℝ) (n : ℕ) :
    Function.Surjective
      (ofEuclidean α : EuclideanSpace ℝ (Fin n) → NonNewtonianEuclideanSpace α n) :=
  fun u ↦ ⟨u.toEuclidean, by rfl⟩

/-- Construct an element of `NonNewtonianEuclideanSpace α n` from an `n`-tuple of
`NonNewtonianReal α` coordinates. -/
noncomputable def ofFin {α : ℝ ↪ ℝ} {n : ℕ} (v : Fin n → NonNewtonianReal α) :
    NonNewtonianEuclideanSpace α n :=
  ⟨WithLp.toLp 2 fun i ↦ (v i).toReal⟩

/-- Definitional expansion of `NonNewtonianEuclideanSpace.ofFin`. -/
theorem ofFin_def {α : ℝ ↪ ℝ} {n : ℕ} (v : Fin n → NonNewtonianReal α) :
    ofFin v = ⟨WithLp.toLp 2 fun i ↦ (v i).toReal⟩ := by rfl

/-- Extract the `i`-th `NonNewtonianReal α` coordinate of `u : NonNewtonianEuclideanSpace α n`. -/
noncomputable def coord {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) (i : Fin n) :
    NonNewtonianReal α :=
  NonNewtonianReal.ofReal α (WithLp.ofLp u.toEuclidean i)

/-- Definitional expansion of `NonNewtonianEuclideanSpace.coord`. -/
theorem coord_def {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) (i : Fin n) :
    u.coord i = NonNewtonianReal.ofReal α (WithLp.ofLp u.toEuclidean i) := by rfl

@[simp]
theorem coord_ofFin {α : ℝ ↪ ℝ} {n : ℕ} (v : Fin n → NonNewtonianReal α) (i : Fin n) :
    (ofFin v).coord i = v i := by
  simp [coord_def, ofFin_def]

@[simp]
theorem ofFin_coord {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    ofFin u.coord = u := by
  ext i
  simp [ofFin_def, coord_def]

@[simp]
theorem toReal_coord {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) (i : Fin n) :
    (u.coord i).toReal = WithLp.ofLp u.toEuclidean i := by
  simp [coord_def]

/-- Construct a three-dimensional non-Newtonian Euclidean vector `(x, y, z)` in
`NonNewtonianEuclideanSpace α 3`. -/
noncomputable def vec3 {α : ℝ ↪ ℝ} (x y z : NonNewtonianReal α) :
    NonNewtonianEuclideanSpace α 3 :=
  ofFin ![x, y, z]

/-- Definitional expansion of `NonNewtonianEuclideanSpace.vec3`. -/
theorem vec3_def {α : ℝ ↪ ℝ} (x y z : NonNewtonianReal α) :
    vec3 x y z = ofFin ![x, y, z] := by rfl

@[simp] theorem coord_vec3_zero {α : ℝ ↪ ℝ} (x y z : NonNewtonianReal α) :
    (vec3 x y z).coord 0 = x := by simp [vec3_def]
@[simp] theorem coord_vec3_one {α : ℝ ↪ ℝ} (x y z : NonNewtonianReal α) :
    (vec3 x y z).coord 1 = y := by simp [vec3_def]
@[simp] theorem coord_vec3_two {α : ℝ ↪ ℝ} (x y z : NonNewtonianReal α) :
    (vec3 x y z).coord 2 = z := by simp [vec3_def]

end Carrier

section AlgebraicAndNormed

instance instZero (α : ℝ ↪ ℝ) (n : ℕ) : Zero (NonNewtonianEuclideanSpace α n) where
  zero := ⟨0⟩
instance instAdd (α : ℝ ↪ ℝ) (n : ℕ) : Add (NonNewtonianEuclideanSpace α n) where
  add u v := ⟨u.toEuclidean + v.toEuclidean⟩
instance instNeg (α : ℝ ↪ ℝ) (n : ℕ) : Neg (NonNewtonianEuclideanSpace α n) where
  neg u := ⟨-u.toEuclidean⟩
instance instSub (α : ℝ ↪ ℝ) (n : ℕ) : Sub (NonNewtonianEuclideanSpace α n) where
  sub u v := ⟨u.toEuclidean - v.toEuclidean⟩
noncomputable instance instSMulNNReal (α : ℝ ↪ ℝ) (n : ℕ) :
    SMul (NonNewtonianReal α) (NonNewtonianEuclideanSpace α n) where
  smul c u := ⟨c.toReal • u.toEuclidean⟩
noncomputable instance instNorm (α : ℝ ↪ ℝ) (n : ℕ) : Norm (NonNewtonianEuclideanSpace α n) where
  norm u := ‖u.toEuclidean‖

@[simp] theorem toEuclidean_zero (α : ℝ ↪ ℝ) (n : ℕ) :
    (0 : NonNewtonianEuclideanSpace α n).toEuclidean = 0 := by rfl
@[simp] theorem toEuclidean_add {α : ℝ ↪ ℝ} {n : ℕ} (u v : NonNewtonianEuclideanSpace α n) :
    (u + v).toEuclidean = u.toEuclidean + v.toEuclidean := by rfl
@[simp] theorem toEuclidean_neg {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    (-u).toEuclidean = -u.toEuclidean := by rfl
@[simp] theorem toEuclidean_sub {α : ℝ ↪ ℝ} {n : ℕ} (u v : NonNewtonianEuclideanSpace α n) :
    (u - v).toEuclidean = u.toEuclidean - v.toEuclidean := by rfl
@[simp] theorem toEuclidean_smul {α : ℝ ↪ ℝ} {n : ℕ} (c : NonNewtonianReal α)
    (u : NonNewtonianEuclideanSpace α n) :
    (c • u).toEuclidean = c.toReal • u.toEuclidean := by rfl
@[simp] theorem norm_eq_norm_toEuclidean {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    ‖u‖ = ‖u.toEuclidean‖ := by rfl

@[simp] theorem ofEuclidean_zero (α : ℝ ↪ ℝ) (n : ℕ) :
    ofEuclidean α (0 : EuclideanSpace ℝ (Fin n)) = 0 := by rfl
@[simp] theorem ofEuclidean_add (α : ℝ ↪ ℝ) {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean α (u + v) = ofEuclidean α u + ofEuclidean α v := by rfl
@[simp] theorem ofEuclidean_neg (α : ℝ ↪ ℝ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean α (-u) = -ofEuclidean α u := by rfl
@[simp] theorem ofEuclidean_sub (α : ℝ ↪ ℝ) {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean α (u - v) = ofEuclidean α u - ofEuclidean α v := by rfl
@[simp] theorem ofEuclidean_smul (α : ℝ ↪ ℝ) {n : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean α (r • u) = NonNewtonianReal.ofReal α r • ofEuclidean α u := by
  ext; simp

instance instAddCommGroup (α : ℝ ↪ ℝ) (n : ℕ) :
    AddCommGroup (NonNewtonianEuclideanSpace α n) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul k u := ⟨k • u.toEuclidean⟩
  nsmul_zero _ := ext (zero_smul ℕ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul k u := ⟨k • u.toEuclidean⟩
  zsmul_zero' _ := ext (zero_smul ℤ _)
  zsmul_succ' k u := ext (SubNegMonoid.zsmul_succ' k u.toEuclidean)
  zsmul_neg' k u := ext (SubNegMonoid.zsmul_neg' k u.toEuclidean)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

@[simp] theorem toEuclidean_nsmul {α : ℝ ↪ ℝ} {n : ℕ} (k : ℕ)
    (u : NonNewtonianEuclideanSpace α n) :
    (k • u).toEuclidean = k • u.toEuclidean := by rfl
@[simp] theorem toEuclidean_zsmul {α : ℝ ↪ ℝ} {n : ℕ} (k : ℤ)
    (u : NonNewtonianEuclideanSpace α n) :
    (k • u).toEuclidean = k • u.toEuclidean := by rfl

noncomputable instance instModule (α : ℝ ↪ ℝ) (n : ℕ) :
    Module (NonNewtonianReal α) (NonNewtonianEuclideanSpace α n) where
  one_smul _ := ext (by simp)
  mul_smul _ _ _ := ext (by simp [mul_smul])
  smul_zero _ := ext (by simp)
  smul_add _ _ _ := ext (by simp [smul_add])
  add_smul _ _ _ := ext (by simp [add_smul])
  zero_smul _ := ext (by simp)

/-- `NormedSpace.Core` witness for `NonNewtonianEuclideanSpace α n` over `NonNewtonianReal α`. -/
theorem normedCore (α : ℝ ↪ ℝ) (n : ℕ) :
    NormedSpace.Core (NonNewtonianReal α) (NonNewtonianEuclideanSpace α n) where
  norm_nonneg u := by rw [norm_eq_norm_toEuclidean]; exact norm_nonneg u.toEuclidean
  norm_smul c u := by
    rw [norm_eq_norm_toEuclidean, toEuclidean_smul, norm_smul, Real.norm_eq_abs,
      norm_eq_norm_toEuclidean, ← NonNewtonianReal.norm_eq_abs]
  norm_triangle u v := by
    simp only [norm_eq_norm_toEuclidean, toEuclidean_add]; exact norm_add_le _ _
  norm_eq_zero_iff u := by
    rw [norm_eq_norm_toEuclidean, norm_eq_zero]
    exact ⟨fun h ↦ ext h, fun h ↦ by rw [h]; rfl⟩

noncomputable instance instNormedAddCommGroup (α : ℝ ↪ ℝ) (n : ℕ) :
    NormedAddCommGroup (NonNewtonianEuclideanSpace α n) :=
  NormedAddCommGroup.ofCore (normedCore α n)

noncomputable instance instNormedSpace (α : ℝ ↪ ℝ) (n : ℕ) :
    NormedSpace (NonNewtonianReal α) (NonNewtonianEuclideanSpace α n) :=
  NormedSpace.ofCore (normedCore α n)

@[simp] theorem dist_eq_dist_toEuclidean {α : ℝ ↪ ℝ} {n : ℕ}
    (u v : NonNewtonianEuclideanSpace α n) :
    dist u v = dist u.toEuclidean v.toEuclidean := by
  rw [dist_eq_norm, dist_eq_norm, norm_eq_norm_toEuclidean, toEuclidean_sub]

/-- `toEuclidean : NonNewtonianEuclideanSpace α n → EuclideanSpace ℝ (Fin n)` is an isometry. -/
theorem isometry_toEuclidean (α : ℝ ↪ ℝ) (n : ℕ) :
    Isometry (toEuclidean : NonNewtonianEuclideanSpace α n → EuclideanSpace ℝ (Fin n)) :=
  Isometry.of_dist_eq fun u v ↦ (dist_eq_dist_toEuclidean u v).symm

/-- `ofEuclidean α : EuclideanSpace ℝ (Fin n) → NonNewtonianEuclideanSpace α n` is an isometry. -/
theorem isometry_ofEuclidean (α : ℝ ↪ ℝ) (n : ℕ) :
    Isometry (ofEuclidean α : EuclideanSpace ℝ (Fin n) → NonNewtonianEuclideanSpace α n) :=
  Isometry.of_dist_eq fun u v ↦ dist_eq_dist_toEuclidean (ofEuclidean α u) (ofEuclidean α v)

instance instCompleteSpace (α : ℝ ↪ ℝ) (n : ℕ) :
    CompleteSpace (NonNewtonianEuclideanSpace α n) :=
  ((isometry_toEuclidean α n).isUniformInducing.completeSpace_congr
    (toEuclidean_surjective α n)).2 inferInstance

instance instProperSpace (α : ℝ ↪ ℝ) (n : ℕ) :
    ProperSpace (NonNewtonianEuclideanSpace α n) :=
  (isometry_ofEuclidean α n).antilipschitzWith.properSpace
    (isometry_ofEuclidean α n).continuous (ofEuclidean_surjective α n)

/-- The canonical additive equivalence
`NonNewtonianEuclideanSpace α n ≃+ EuclideanSpace ℝ (Fin n)`. -/
def toEuclideanAddEquiv (α : ℝ ↪ ℝ) (n : ℕ) :
    NonNewtonianEuclideanSpace α n ≃+ EuclideanSpace ℝ (Fin n) where
  toFun := toEuclidean
  invFun := ofEuclidean α
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem toEuclideanAddEquiv_apply (α : ℝ ↪ ℝ) {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    toEuclideanAddEquiv α n u = u.toEuclidean := by rfl

@[simp]
theorem toEuclideanAddEquiv_symm_apply (α : ℝ ↪ ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (toEuclideanAddEquiv α n).symm v = ofEuclidean α v := by rfl

instance instFiniteDimensional (α : ℝ ↪ ℝ) (n : ℕ) :
    FiniteDimensional (NonNewtonianReal α) (NonNewtonianEuclideanSpace α n) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine Module.Finite.of_basis (Module.Basis.ofEquivFun
    { toFun := fun u i ↦ NonNewtonianReal.ofReal α (b.repr u.toEuclidean i)
      invFun := fun f ↦ ofEuclidean α (b.repr.symm (WithLp.toLp 2 fun i ↦ (f i).toReal))
      left_inv := fun u ↦ by ext; simp
      right_inv := fun f ↦ by ext i; simp
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c u ↦ by ext i; simp })

end AlgebraicAndNormed

/-! ### 2. Non-Newtonian Inner Product, Norm, Metric, and Cross Product -/

section InnerNormCross
open scoped Matrix

/-- The `NonNewtonianReal α`-valued inner product on `NonNewtonianEuclideanSpace α n`, defined by
`⟨u, v⟩_α = α(⟨α⁻¹(u), α⁻¹(v)⟩)`. -/
noncomputable def nnInner {α : ℝ ↪ ℝ} {n : ℕ} (u v : NonNewtonianEuclideanSpace α n) :
    NonNewtonianReal α :=
  NonNewtonianReal.ofReal α ⟪u.toEuclidean, v.toEuclidean⟫

/-- Definitional expansion of `NonNewtonianEuclideanSpace.nnInner`. -/
theorem nnInner_def {α : ℝ ↪ ℝ} {n : ℕ} (u v : NonNewtonianEuclideanSpace α n) :
    nnInner u v = NonNewtonianReal.ofReal α ⟪u.toEuclidean, v.toEuclidean⟫ := by rfl

@[simp]
theorem toReal_nnInner {α : ℝ ↪ ℝ} {n : ℕ} (u v : NonNewtonianEuclideanSpace α n) :
    (nnInner u v).toReal = ⟪u.toEuclidean, v.toEuclidean⟫ := by
  exact NonNewtonianReal.toReal_ofReal α _

/-- The `NonNewtonianReal α`-valued norm on `NonNewtonianEuclideanSpace α n`, defined by
`‖u‖_α = α(‖α⁻¹(u)‖)`. -/
noncomputable def nnNorm {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    NonNewtonianReal α :=
  NonNewtonianReal.ofReal α ‖u.toEuclidean‖

/-- Definitional expansion of `NonNewtonianEuclideanSpace.nnNorm`. -/
theorem nnNorm_def {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    nnNorm u = NonNewtonianReal.ofReal α ‖u.toEuclidean‖ := by rfl

@[simp]
theorem toReal_nnNorm {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    (nnNorm u).toReal = ‖u.toEuclidean‖ := by
  exact NonNewtonianReal.toReal_ofReal α _

theorem norm_eq_toReal_nnNorm {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    ‖u‖ = (nnNorm u).toReal := by
  rw [norm_eq_norm_toEuclidean, toReal_nnNorm]

noncomputable instance instNonNewtonianDist (α : ℝ ↪ ℝ) (n : ℕ) :
    NonNewtonianDist α (NonNewtonianEuclideanSpace α n) where
  nnDist u v := nnNorm (u - v)

theorem nnDist_def {α : ℝ ↪ ℝ} {n : ℕ} (u v : NonNewtonianEuclideanSpace α n) :
    NonNewtonianDist.nnDist u v = nnNorm (u - v) := by rfl

@[simp]
theorem toReal_nnDist {α : ℝ ↪ ℝ} {n : ℕ} (u v : NonNewtonianEuclideanSpace α n) :
    (NonNewtonianDist.nnDist u v).toReal = dist u.toEuclidean v.toEuclidean := by
  rw [nnDist_def, toReal_nnNorm, toEuclidean_sub, dist_eq_norm]

instance instIsNonNewtonianMetricSpace (α : ℝ ↪ ℝ) (n : ℕ) :
    IsNonNewtonianMetricSpace α (NonNewtonianEuclideanSpace α n) :=
  (IsNonNewtonianMetricSpace.isNonNewtonianMetricSpace_iff_real α _).2
    ⟨fun u v ↦ by rw [toReal_nnDist, dist_eq_zero]; exact (toEuclidean_injective α n).eq_iff,
     fun u v ↦ by rw [toReal_nnDist, toReal_nnDist, dist_comm],
     fun u v w ↦ by rw [toReal_nnDist, toReal_nnDist, toReal_nnDist]; exact dist_triangle _ _ _⟩

theorem nnInner_comm {α : ℝ ↪ ℝ} {n : ℕ} (u v : NonNewtonianEuclideanSpace α n) :
    nnInner u v = nnInner v u := by
  simp [← NonNewtonianReal.toReal_inj, real_inner_comm]

@[simp] theorem nnInner_zero_left {α : ℝ ↪ ℝ} {n : ℕ} (v : NonNewtonianEuclideanSpace α n) :
    nnInner 0 v = 0 := by simp [← NonNewtonianReal.toReal_inj]
@[simp] theorem nnInner_zero_right {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    nnInner u 0 = 0 := by simp [← NonNewtonianReal.toReal_inj]
@[simp] theorem nnInner_add_left {α : ℝ ↪ ℝ} {n : ℕ} (u v w : NonNewtonianEuclideanSpace α n) :
    nnInner (u + v) w = nnInner u w + nnInner v w := by
  simp [← NonNewtonianReal.toReal_inj, inner_add_left]
@[simp] theorem nnInner_add_right {α : ℝ ↪ ℝ} {n : ℕ} (u v w : NonNewtonianEuclideanSpace α n) :
    nnInner u (v + w) = nnInner u v + nnInner u w := by
  simp [← NonNewtonianReal.toReal_inj, inner_add_right]
@[simp] theorem nnInner_sub_left {α : ℝ ↪ ℝ} {n : ℕ} (u v w : NonNewtonianEuclideanSpace α n) :
    nnInner (u - v) w = nnInner u w - nnInner v w := by
  simp [← NonNewtonianReal.toReal_inj, inner_sub_left]
@[simp] theorem nnInner_sub_right {α : ℝ ↪ ℝ} {n : ℕ} (u v w : NonNewtonianEuclideanSpace α n) :
    nnInner u (v - w) = nnInner u v - nnInner u w := by
  simp [← NonNewtonianReal.toReal_inj, inner_sub_right]
@[simp] theorem nnInner_neg_left {α : ℝ ↪ ℝ} {n : ℕ} (u v : NonNewtonianEuclideanSpace α n) :
    nnInner (-u) v = -nnInner u v := by
  simp [← NonNewtonianReal.toReal_inj, inner_neg_left]
@[simp] theorem nnInner_neg_right {α : ℝ ↪ ℝ} {n : ℕ} (u v : NonNewtonianEuclideanSpace α n) :
    nnInner u (-v) = -nnInner u v := by
  simp [← NonNewtonianReal.toReal_inj, inner_neg_right]
@[simp] theorem nnInner_smul_left {α : ℝ ↪ ℝ} {n : ℕ} (c : NonNewtonianReal α)
    (u v : NonNewtonianEuclideanSpace α n) :
    nnInner (c • u) v = c * nnInner u v := by
  simp [← NonNewtonianReal.toReal_inj, real_inner_smul_left]
@[simp] theorem nnInner_smul_right {α : ℝ ↪ ℝ} {n : ℕ} (c : NonNewtonianReal α)
    (u v : NonNewtonianEuclideanSpace α n) :
    nnInner u (c • v) = c * nnInner u v := by
  simp [← NonNewtonianReal.toReal_inj, real_inner_smul_right]

/-- `nnInner u u` equals `nnNorm u ^ 2` in `NonNewtonianReal α`. -/
theorem nnInner_self_eq_nnNorm_sq {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    nnInner u u = nnNorm u ^ 2 := by
  simp [← NonNewtonianReal.toReal_inj]

@[simp] theorem nnNorm_nonneg {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    (0 : NonNewtonianReal α) ≤ nnNorm u := by
  rw [NonNewtonianReal.le_def, NonNewtonianReal.toReal_zero, toReal_nnNorm]
  exact norm_nonneg _

@[simp] theorem nnNorm_zero (α : ℝ ↪ ℝ) (n : ℕ) :
    nnNorm (0 : NonNewtonianEuclideanSpace α n) = 0 := by
  simp [← NonNewtonianReal.toReal_inj]

@[simp] theorem nnNorm_eq_zero {α : ℝ ↪ ℝ} {n : ℕ} {u : NonNewtonianEuclideanSpace α n} :
    nnNorm u = 0 ↔ u = 0 := by
  rw [← NonNewtonianReal.toReal_inj, NonNewtonianReal.toReal_zero, toReal_nnNorm, norm_eq_zero]
  exact ⟨fun h ↦ NonNewtonianEuclideanSpace.ext h, fun h ↦ by rw [h]; rfl⟩

@[simp] theorem nnNorm_pos_iff {α : ℝ ↪ ℝ} {n : ℕ} {u : NonNewtonianEuclideanSpace α n} :
    (0 : NonNewtonianReal α) < nnNorm u ↔ u ≠ 0 := by
  rw [NonNewtonianReal.lt_def, NonNewtonianReal.toReal_zero, toReal_nnNorm, norm_pos_iff, ne_eq]
  exact ⟨fun h hu ↦ h (by rw [hu]; rfl), fun h hu ↦ h (NonNewtonianEuclideanSpace.ext hu)⟩

@[simp] theorem nnNorm_neg {α : ℝ ↪ ℝ} {n : ℕ} (u : NonNewtonianEuclideanSpace α n) :
    nnNorm (-u) = nnNorm u := by
  simp [← NonNewtonianReal.toReal_inj]

@[simp] theorem nnNorm_smul {α : ℝ ↪ ℝ} {n : ℕ} (c : NonNewtonianReal α)
    (u : NonNewtonianEuclideanSpace α n) :
    nnNorm (c • u) = |c| * nnNorm u := by
  simp [← NonNewtonianReal.toReal_inj, norm_smul]

/-- Triangle inequality for `nnNorm` in `NonNewtonianReal α`. -/
theorem nnNorm_add_le {α : ℝ ↪ ℝ} {n : ℕ} (u v : NonNewtonianEuclideanSpace α n) :
    nnNorm (u + v) ≤ nnNorm u + nnNorm v := by
  rw [NonNewtonianReal.le_def, NonNewtonianReal.toReal_add, toReal_nnNorm, toReal_nnNorm,
    toReal_nnNorm, toEuclidean_add]
  exact norm_add_le _ _

/-- Cauchy--Schwarz inequality in `NonNewtonianEuclideanSpace α n`. -/
theorem abs_nnInner_le_nnNorm_mul_nnNorm {α : ℝ ↪ ℝ} {n : ℕ}
    (u v : NonNewtonianEuclideanSpace α n) :
    |nnInner u v| ≤ nnNorm u * nnNorm v := by
  rw [NonNewtonianReal.le_def, NonNewtonianReal.toReal_abs, NonNewtonianReal.toReal_mul,
    toReal_nnInner, toReal_nnNorm, toReal_nnNorm]
  exact abs_real_inner_le_norm _ _

/-- Expansion of `nnNorm (u + v) ^ 2` in `NonNewtonianReal α`. -/
theorem nnNorm_add_sq {α : ℝ ↪ ℝ} {n : ℕ} (u v : NonNewtonianEuclideanSpace α n) :
    nnNorm (u + v) ^ 2 = nnNorm u ^ 2 + 2 * nnInner u v + nnNorm v ^ 2 := by
  simp only [← nnInner_self_eq_nnNorm_sq, nnInner_add_left, nnInner_add_right]
  rw [nnInner_comm v u]
  ring

/-- The non-Newtonian cross product `u ×_α v` on `NonNewtonianEuclideanSpace α 3`, transported from
the Euclidean cross product `⨯₃` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def nnCross3 {α : ℝ ↪ ℝ} (u v : NonNewtonianEuclideanSpace α 3) :
    NonNewtonianEuclideanSpace α 3 :=
  ofEuclidean α (WithLp.toLp 2 (WithLp.ofLp u.toEuclidean ⨯₃ WithLp.ofLp v.toEuclidean))

/-- Definitional expansion of `NonNewtonianEuclideanSpace.nnCross3`. -/
theorem nnCross3_def {α : ℝ ↪ ℝ} (u v : NonNewtonianEuclideanSpace α 3) :
    nnCross3 u v =
      ofEuclidean α (WithLp.toLp 2 (WithLp.ofLp u.toEuclidean ⨯₃ WithLp.ofLp v.toEuclidean)) :=
  by rfl

@[simp]
theorem toEuclidean_nnCross3 {α : ℝ ↪ ℝ} (u v : NonNewtonianEuclideanSpace α 3) :
    (nnCross3 u v).toEuclidean =
      WithLp.toLp 2 (WithLp.ofLp u.toEuclidean ⨯₃ WithLp.ofLp v.toEuclidean) :=
  by rfl

/-- Anticommutativity of `nnCross3`: `u ×_α v = -(v ×_α u)`. -/
theorem nnCross3_anticomm {α : ℝ ↪ ℝ} (u v : NonNewtonianEuclideanSpace α 3) :
    nnCross3 u v = -nnCross3 v u := by
  apply NonNewtonianEuclideanSpace.ext
  apply WithLp.ofLp_injective
  simp [WithLp.ofLp_toLp, cross_anticomm]

@[simp]
theorem nnCross3_self {α : ℝ ↪ ℝ} (u : NonNewtonianEuclideanSpace α 3) :
    nnCross3 u u = 0 := by ext; simp [cross_self]
@[simp] theorem nnCross3_zero_left {α : ℝ ↪ ℝ} (v : NonNewtonianEuclideanSpace α 3) :
    nnCross3 0 v = 0 := by ext; simp
@[simp] theorem nnCross3_zero_right {α : ℝ ↪ ℝ} (u : NonNewtonianEuclideanSpace α 3) :
    nnCross3 u 0 = 0 := by ext; simp
@[simp] theorem nnCross3_add_left {α : ℝ ↪ ℝ} (u v w : NonNewtonianEuclideanSpace α 3) :
    nnCross3 (u + v) w = nnCross3 u w + nnCross3 v w := by
  ext; simp [map_add]
@[simp] theorem nnCross3_add_right {α : ℝ ↪ ℝ} (u v w : NonNewtonianEuclideanSpace α 3) :
    nnCross3 u (v + w) = nnCross3 u v + nnCross3 u w := by
  ext; simp [map_add]
@[simp] theorem nnCross3_sub_left {α : ℝ ↪ ℝ} (u v w : NonNewtonianEuclideanSpace α 3) :
    nnCross3 (u - v) w = nnCross3 u w - nnCross3 v w := by
  ext; simp [map_sub]
@[simp] theorem nnCross3_sub_right {α : ℝ ↪ ℝ} (u v w : NonNewtonianEuclideanSpace α 3) :
    nnCross3 u (v - w) = nnCross3 u v - nnCross3 u w := by
  ext; simp [map_sub]
@[simp] theorem nnCross3_neg_left {α : ℝ ↪ ℝ} (u v : NonNewtonianEuclideanSpace α 3) :
    nnCross3 (-u) v = -nnCross3 u v := by
  ext i; fin_cases i <;> simp [cross_apply]
@[simp] theorem nnCross3_neg_right {α : ℝ ↪ ℝ} (u v : NonNewtonianEuclideanSpace α 3) :
    nnCross3 u (-v) = -nnCross3 u v := by
  ext i; fin_cases i <;> simp [cross_apply] <;> ring
@[simp] theorem nnCross3_smul_left {α : ℝ ↪ ℝ} (c : NonNewtonianReal α)
    (u v : NonNewtonianEuclideanSpace α 3) :
    nnCross3 (c • u) v = c • nnCross3 u v := by
  ext; simp [map_smul]
@[simp] theorem nnCross3_smul_right {α : ℝ ↪ ℝ} (c : NonNewtonianReal α)
    (u v : NonNewtonianEuclideanSpace α 3) :
    nnCross3 u (c • v) = c • nnCross3 u v := by
  ext; simp [map_smul]

/-- `u ×_α v` is non-Newtonian orthogonal to `u`. -/
@[simp]
theorem nnInner_nnCross3_left {α : ℝ ↪ ℝ} (u v : NonNewtonianEuclideanSpace α 3) :
    nnInner (nnCross3 u v) u = 0 := by
  rw [← NonNewtonianReal.toReal_inj, toReal_nnInner, NonNewtonianReal.toReal_zero,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- `u ×_α v` is non-Newtonian orthogonal to `v`. -/
@[simp]
theorem nnInner_nnCross3_right {α : ℝ ↪ ℝ} (u v : NonNewtonianEuclideanSpace α 3) :
    nnInner (nnCross3 u v) v = 0 := by
  rw [← NonNewtonianReal.toReal_inj, toReal_nnInner, NonNewtonianReal.toReal_zero,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- Lagrange's identity in `NonNewtonianEuclideanSpace α 3`:
`‖u ×_α v‖_α ^ 2 + ⟨u, v⟩_α ^ 2 = ‖u‖_α ^ 2 * ‖v‖_α ^ 2`. -/
theorem nnNorm_nnCross3_sq {α : ℝ ↪ ℝ} (u v : NonNewtonianEuclideanSpace α 3) :
    nnNorm (nnCross3 u v) ^ 2 + nnInner u v ^ 2 = nnNorm u ^ 2 * nnNorm v ^ 2 := by
  rw [← NonNewtonianReal.toReal_inj, NonNewtonianReal.toReal_add, NonNewtonianReal.toReal_pow,
    NonNewtonianReal.toReal_pow, NonNewtonianReal.toReal_mul, NonNewtonianReal.toReal_pow,
    NonNewtonianReal.toReal_pow, toReal_nnNorm, toReal_nnInner, toReal_nnNorm, toReal_nnNorm,
    toEuclidean_nnCross3, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : ∀ w : EuclideanSpace ℝ (Fin 3), ∑ i, ‖WithLp.ofLp w i‖ ^ 2 =
      WithLp.ofLp w ⬝ᵥ WithLp.ofLp w := fun w ↦ by
    simp [dotProduct, Fin.sum_univ_three, sq]
  rw [h1, h1, h1]
  simp only [star_trivial, cross_dot_cross, dotProduct_comm]
  ring

/-- `u ×_α v = 0` if and only if `u` and `v` are `NonNewtonianReal α`-linearly dependent. -/
theorem nnCross3_eq_zero_iff {α : ℝ ↪ ℝ} (u v : NonNewtonianEuclideanSpace α 3) :
    nnCross3 u v = 0 ↔ ¬ LinearIndependent (NonNewtonianReal α) ![u, v] := by
  constructor
  · intro h hli
    have hneq : u ≠ 0 := hli.ne_zero 0
    have hnormu : nnNorm u ≠ 0 := mt nnNorm_eq_zero.1 hneq
    let c : NonNewtonianReal α := nnInner u v / nnInner u u
    have hdiff : v - c • u = 0 := by
      rw [← nnNorm_eq_zero]
      have hsq : nnNorm (v - c • u) ^ 2 = 0 := by
        have h1 : nnInner (v - c • u) (v - c • u) = nnNorm (v - c • u) ^ 2 :=
          nnInner_self_eq_nnNorm_sq _
        rw [← h1]
        simp only [nnInner_sub_left, nnInner_sub_right, nnInner_smul_left, nnInner_smul_right]
        have huu : nnInner u u ≠ 0 := by
          rw [nnInner_self_eq_nnNorm_sq]
          exact pow_ne_zero 2 hnormu
        have hlag := nnNorm_nnCross3_sq u v
        rw [h, nnNorm_zero, zero_pow two_ne_zero, zero_add] at hlag
        rw [← nnInner_self_eq_nnNorm_sq u, ← nnInner_self_eq_nnNorm_sq v] at hlag
        rw [nnInner_comm v u]
        dsimp only [c]
        field_simp [huu]
        linear_combination -hlag
      exact sq_eq_zero_iff.1 hsq
    have hneg : (-1 : NonNewtonianReal α) • v = -v := neg_one_smul (NonNewtonianReal α) v
    have h0 : c • u + (-1 : NonNewtonianReal α) • v = 0 := by
      rw [hneg, ← sub_eq_add_neg]
      exact sub_eq_zero.mpr (sub_eq_zero.mp hdiff).symm
    have hcoeff := Fintype.linearIndependent_iff.1 hli ![c, -1] (by
      simpa [Fin.sum_univ_two] using h0) 1
    simp at hcoeff
  · intro hdep
    rw [not_linearIndependent_iff] at hdep
    obtain ⟨s, g, hg, i0, hi0⟩ := hdep
    let g' : Fin 2 → NonNewtonianReal α := fun i ↦ if i ∈ s then g i else 0
    have hsum : g' 0 • u + g' 1 • v = 0 := by
      have hsub : s ⊆ Finset.univ := Finset.subset_univ s
      have heq : ∑ i ∈ Finset.univ, g' i • ![u, v] i = ∑ i ∈ s, g i • ![u, v] i := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [g', hi]
        · intro i _ hi
          simp [g', hi]
      rw [hg] at heq
      simpa [Fin.sum_univ_two] using heq
    fin_cases i0
    · have h0 : 0 ∈ s ∧ g 0 ≠ 0 := hi0
      have hi0' : g' 0 ≠ 0 := by simp [g', h0.1, h0.2]
      have hu : u = -((g' 0)⁻¹ * g' 1) • v := by
        have h1 : g' 0 • u = -(g' 1 • v) := eq_neg_of_add_eq_zero_left hsum
        calc
          u = ((g' 0)⁻¹ * g' 0) • u := by rw [inv_mul_cancel₀ hi0', one_smul]
          _ = (g' 0)⁻¹ • (g' 0 • u) := mul_smul _ _ _
          _ = (g' 0)⁻¹ • (-(g' 1 • v)) := by rw [h1]
          _ = -((g' 0)⁻¹ * g' 1) • v := by rw [smul_neg, ← mul_smul, neg_smul]
      rw [hu, nnCross3_smul_left, nnCross3_self, smul_zero]
    · have h1s : 1 ∈ s ∧ g 1 ≠ 0 := hi0
      have hi0' : g' 1 ≠ 0 := by simp [g', h1s.1, h1s.2]
      have hv : v = -((g' 1)⁻¹ * g' 0) • u := by
        have h1 : g' 1 • v = -(g' 0 • u) := eq_neg_of_add_eq_zero_right hsum
        calc
          v = ((g' 1)⁻¹ * g' 1) • v := by rw [inv_mul_cancel₀ hi0', one_smul]
          _ = (g' 1)⁻¹ • (g' 1 • v) := mul_smul _ _ _
          _ = (g' 1)⁻¹ • (-(g' 0 • u)) := by rw [h1]
          _ = -((g' 1)⁻¹ * g' 0) • u := by rw [smul_neg, ← mul_smul, neg_smul]
      rw [hv, nnCross3_smul_right, nnCross3_self, smul_zero]

end InnerNormCross

end NonNewtonianEuclideanSpace

/-! ### 3. Non-Newtonian Trigonometric Functions -/

namespace NonNewtonianReal

section Trig

/-- Non-Newtonian sine $\sin_\alpha(\theta) = \alpha(\sin(\alpha^{-1}(\theta)))$ on
`NonNewtonianReal α`. -/
noncomputable def nnSin {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) : NonNewtonianReal α :=
  ofReal α (Real.sin θ.toReal)

/-- Definitional expansion of `NonNewtonianReal.nnSin`. -/
theorem nnSin_def {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) :
    nnSin θ = ofReal α (Real.sin θ.toReal) := by rfl

@[simp] theorem toReal_nnSin {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) :
    (nnSin θ).toReal = Real.sin θ.toReal := by
  exact toReal_ofReal α _

/-- Non-Newtonian cosine $\cos_\alpha(\theta) = \alpha(\cos(\alpha^{-1}(\theta)))$ on
`NonNewtonianReal α`. -/
noncomputable def nnCos {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) : NonNewtonianReal α :=
  ofReal α (Real.cos θ.toReal)

/-- Definitional expansion of `NonNewtonianReal.nnCos`. -/
theorem nnCos_def {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) :
    nnCos θ = ofReal α (Real.cos θ.toReal) := by rfl

@[simp] theorem toReal_nnCos {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) :
    (nnCos θ).toReal = Real.cos θ.toReal := by
  exact toReal_ofReal α _

/-- Non-Newtonian tangent $\tan_\alpha(\theta) = \alpha(\tan(\alpha^{-1}(\theta)))$ on
`NonNewtonianReal α`. -/
noncomputable def nnTan {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) : NonNewtonianReal α :=
  ofReal α (Real.tan θ.toReal)

/-- Definitional expansion of `NonNewtonianReal.nnTan`. -/
theorem nnTan_def {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) :
    nnTan θ = ofReal α (Real.tan θ.toReal) := by rfl

@[simp] theorem toReal_nnTan {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) :
    (nnTan θ).toReal = Real.tan θ.toReal := by
  exact toReal_ofReal α _

/-- Non-Newtonian cotangent $\cot_\alpha(\theta) = \alpha((\tan(\alpha^{-1}(\theta)))^{-1})$ on
`NonNewtonianReal α`. -/
noncomputable def nnCot {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) : NonNewtonianReal α :=
  ofReal α (Real.cot θ.toReal)

/-- Definitional expansion of `NonNewtonianReal.nnCot`. -/
theorem nnCot_def {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) :
    nnCot θ = ofReal α (Real.cot θ.toReal) := by rfl

@[simp] theorem toReal_nnCot {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) :
    (nnCot θ).toReal = Real.cot θ.toReal := by
  exact toReal_ofReal α _

/-- Non-Newtonian inverse cosine $\arccos_\alpha(c) = \alpha(\arccos(\alpha^{-1}(c)))$ on
`NonNewtonianReal α`. -/
noncomputable def nnArccos {α : ℝ ↪ ℝ} (c : NonNewtonianReal α) : NonNewtonianReal α :=
  ofReal α (Real.arccos c.toReal)

/-- Definitional expansion of `NonNewtonianReal.nnArccos`. -/
theorem nnArccos_def {α : ℝ ↪ ℝ} (c : NonNewtonianReal α) :
    nnArccos c = ofReal α (Real.arccos c.toReal) := by rfl

@[simp] theorem toReal_nnArccos {α : ℝ ↪ ℝ} (c : NonNewtonianReal α) :
    (nnArccos c).toReal = Real.arccos c.toReal := by
  exact toReal_ofReal α _

@[simp] theorem nnSin_zero (α : ℝ ↪ ℝ) : nnSin (0 : NonNewtonianReal α) = 0 := by
  simp [← toReal_inj]
@[simp] theorem nnCos_zero (α : ℝ ↪ ℝ) : nnCos (0 : NonNewtonianReal α) = 1 := by
  simp [← toReal_inj]
@[simp] theorem nnSin_neg {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) : nnSin (-θ) = -nnSin θ := by
  simp [← toReal_inj, Real.sin_neg]
@[simp] theorem nnCos_neg {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) : nnCos (-θ) = nnCos θ := by
  simp [← toReal_inj, Real.cos_neg]
@[simp] theorem nnTan_neg {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) : nnTan (-θ) = -nnTan θ := by
  simp [← toReal_inj, Real.tan_neg]
@[simp] theorem nnCot_neg {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) : nnCot (-θ) = -nnCot θ := by
  simp [← toReal_inj, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

/-- Non-Newtonian Pythagorean trigonometric identity:
$\sin_\alpha(\theta)^2 + \cos_\alpha(\theta)^2 = 1$. -/
@[simp]
theorem nnSin_sq_add_nnCos_sq {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) :
    nnSin θ ^ 2 + nnCos θ ^ 2 = 1 := by
  simp [← toReal_inj, Real.sin_sq_add_cos_sq]

/-- Non-Newtonian tangent identity
$\tan_\alpha(\theta) = \sin_\alpha(\theta) / \cos_\alpha(\theta)$. -/
theorem nnTan_eq_nnSin_div_nnCos {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) :
    nnTan θ = nnSin θ / nnCos θ := by
  simp [← toReal_inj, Real.tan_eq_sin_div_cos]

/-- Non-Newtonian cotangent identity
$\cot_\alpha(\theta) = \cos_\alpha(\theta) / \sin_\alpha(\theta)$. -/
theorem nnCot_eq_nnCos_div_nnSin {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) :
    nnCot θ = nnCos θ / nnSin θ := by
  simp [← toReal_inj, Real.cot_eq_cos_div_sin]

/-- Non-Newtonian cotangent reciprocal identity $\cot_\alpha(\theta) = \tan_\alpha(\theta)^{-1}$. -/
theorem nnCot_eq_nnTan_inv {α : ℝ ↪ ℝ} (θ : NonNewtonianReal α) :
    nnCot θ = (nnTan θ)⁻¹ := by
  simp [← toReal_inj, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]

/-- `nnCos (nnArccos c) = c` for `-1 ≤ c ≤ 1` in `NonNewtonianReal α`. -/
theorem nnCos_nnArccos {α : ℝ ↪ ℝ} {c : NonNewtonianReal α} (hc₁ : -1 ≤ c) (hc₂ : c ≤ 1) :
    nnCos (nnArccos c) = c := by
  rw [← toReal_inj, toReal_nnCos, toReal_nnArccos]
  exact Real.cos_arccos (by simpa [le_def] using hc₁) (by simpa [le_def] using hc₂)

/-- `nnArccos (nnCos θ) = θ` for `0 ≤ θ ≤ ofReal α Real.pi` in `NonNewtonianReal α`. -/
theorem nnArccos_nnCos {α : ℝ ↪ ℝ} {θ : NonNewtonianReal α} (hθ₁ : 0 ≤ θ)
    (hθ₂ : θ ≤ ofReal α Real.pi) :
    nnArccos (nnCos θ) = θ := by
  rw [← toReal_inj, toReal_nnArccos, toReal_nnCos]
  exact Real.arccos_cos (by simpa [le_def] using hθ₁) (by simpa [le_def] using hθ₂)

end Trig

end NonNewtonianReal

/-! ### 4. Non-Newtonian Differentiation, Exponential-Generator Formula, and Leibniz Rules -/

namespace NonNewtonianEuclideanSpace

section Differentiation

private theorem isometry_toReal (α : ℝ ↪ ℝ) :
    Isometry (NonNewtonianReal.toReal : NonNewtonianReal α → ℝ) :=
  NonNewtonianReal.isometry_toReal α

private theorem isometry_ofReal (α : ℝ ↪ ℝ) :
    Isometry (NonNewtonianReal.ofReal α : ℝ → NonNewtonianReal α) :=
  NonNewtonianReal.isometry_ofReal α

/-- Derivative conjugation between `NonNewtonianReal α` and `ℝ`: a path
`f : NonNewtonianReal α → NonNewtonianEuclideanSpace α n` has `NonNewtonianReal α`-derivative `v` at
`s` if and only if `u ↦ (f (NonNewtonianReal.ofReal α u)).toEuclidean` has classical `ℝ`-derivative
`v.toEuclidean` at `s.toReal`. -/
theorem hasDerivAt_iff_toEuclidean {α : ℝ ↪ ℝ} {n : ℕ}
    {f : NonNewtonianReal α → NonNewtonianEuclideanSpace α n}
    {v : NonNewtonianEuclideanSpace α n} {s : NonNewtonianReal α} :
    HasDerivAt f v s ↔
      HasDerivAt (fun u : ℝ ↦ (f (NonNewtonianReal.ofReal α u)).toEuclidean)
        v.toEuclidean s.toReal := by
  rw [hasDerivAt_iff_isLittleO, hasDerivAt_iff_isLittleO,
    Asymptotics.isLittleO_iff, Asymptotics.isLittleO_iff]
  have h1 : Tendsto (NonNewtonianReal.ofReal α) (𝓝 s.toReal) (𝓝 s) := by
    simpa using (isometry_ofReal α).continuous.tendsto s.toReal
  have h2 : Tendsto NonNewtonianReal.toReal (𝓝 s) (𝓝 s.toReal) :=
    (isometry_toReal α).continuous.tendsto s
  constructor
  · intro hf c hc
    refine (h1.eventually (hf (c := c) hc)).mono fun u hu ↦ ?_
    have hn1 : ‖(f (NonNewtonianReal.ofReal α u)).toEuclidean -
          (f (NonNewtonianReal.ofReal α s.toReal)).toEuclidean -
          (u - s.toReal) • v.toEuclidean‖ =
        ‖f (NonNewtonianReal.ofReal α u) - f s - (NonNewtonianReal.ofReal α u - s) • v‖ := by
      rw [norm_eq_norm_toEuclidean]
      congr 1
      rw [toEuclidean_sub, toEuclidean_sub, toEuclidean_smul, NonNewtonianReal.toReal_sub,
        NonNewtonianReal.toReal_ofReal, NonNewtonianReal.ofReal_toReal]
    have hn2 : ‖u - s.toReal‖ = ‖NonNewtonianReal.ofReal α u - s‖ := by
      simp [NonNewtonianReal.norm_eq_abs]
    calc
      ‖(f (NonNewtonianReal.ofReal α u)).toEuclidean -
          (f (NonNewtonianReal.ofReal α s.toReal)).toEuclidean -
          (u - s.toReal) • v.toEuclidean‖
        = ‖f (NonNewtonianReal.ofReal α u) - f s - (NonNewtonianReal.ofReal α u - s) • v‖ := hn1
      _ ≤ c * ‖NonNewtonianReal.ofReal α u - s‖ := hu
      _ = c * ‖u - s.toReal‖ := by rw [hn2]
  · intro hf c hc
    refine (h2.eventually (hf (c := c) hc)).mono fun t ht ↦ ?_
    have hn1 : ‖f t - f s - (t - s) • v‖ =
        ‖(f (NonNewtonianReal.ofReal α t.toReal)).toEuclidean -
          (f (NonNewtonianReal.ofReal α s.toReal)).toEuclidean -
          (t.toReal - s.toReal) • v.toEuclidean‖ := by
      rw [norm_eq_norm_toEuclidean]
      congr 1
      rw [toEuclidean_sub, toEuclidean_sub, toEuclidean_smul, NonNewtonianReal.toReal_sub,
        NonNewtonianReal.ofReal_toReal, NonNewtonianReal.ofReal_toReal]
    have hn2 : ‖t - s‖ = ‖t.toReal - s.toReal‖ := by
      simp [NonNewtonianReal.norm_eq_abs]
    calc
      ‖f t - f s - (t - s) • v‖
        = ‖(f (NonNewtonianReal.ofReal α t.toReal)).toEuclidean -
            (f (NonNewtonianReal.ofReal α s.toReal)).toEuclidean -
            (t.toReal - s.toReal) • v.toEuclidean‖ := hn1
      _ ≤ c * ‖t.toReal - s.toReal‖ := ht
      _ = c * ‖t - s‖ := by rw [hn2]

/-- Scalar derivative conjugation between `NonNewtonianReal α` and `ℝ`. -/
theorem hasDerivAt_iff_toReal {α : ℝ ↪ ℝ} {g : NonNewtonianReal α → NonNewtonianReal α}
    {g' s : NonNewtonianReal α} :
    HasDerivAt g g' s ↔
      HasDerivAt (fun u : ℝ ↦ (g (NonNewtonianReal.ofReal α u)).toReal) g'.toReal s.toReal := by
  rw [hasDerivAt_iff_isLittleO, hasDerivAt_iff_isLittleO,
    Asymptotics.isLittleO_iff, Asymptotics.isLittleO_iff]
  have h1 : Tendsto (NonNewtonianReal.ofReal α) (𝓝 s.toReal) (𝓝 s) := by
    simpa using (isometry_ofReal α).continuous.tendsto s.toReal
  have h2 : Tendsto NonNewtonianReal.toReal (𝓝 s) (𝓝 s.toReal) :=
    (isometry_toReal α).continuous.tendsto s
  constructor
  · intro hg c hc
    refine (h1.eventually (hg (c := c) hc)).mono fun u hu ↦ ?_
    have hn1 : ‖(g (NonNewtonianReal.ofReal α u)).toReal -
          (g (NonNewtonianReal.ofReal α s.toReal)).toReal -
          (u - s.toReal) • g'.toReal‖ =
        ‖g (NonNewtonianReal.ofReal α u) - g s - (NonNewtonianReal.ofReal α u - s) • g'‖ := by
      simp [NonNewtonianReal.norm_eq_abs]
    have hn2 : ‖u - s.toReal‖ = ‖NonNewtonianReal.ofReal α u - s‖ := by
      simp [NonNewtonianReal.norm_eq_abs]
    calc
      ‖(g (NonNewtonianReal.ofReal α u)).toReal -
          (g (NonNewtonianReal.ofReal α s.toReal)).toReal -
          (u - s.toReal) • g'.toReal‖
        = ‖g (NonNewtonianReal.ofReal α u) - g s - (NonNewtonianReal.ofReal α u - s) • g'‖ := hn1
      _ ≤ c * ‖NonNewtonianReal.ofReal α u - s‖ := hu
      _ = c * ‖u - s.toReal‖ := by rw [hn2]
  · intro hg c hc
    refine (h2.eventually (hg (c := c) hc)).mono fun t ht ↦ ?_
    have hn1 : ‖g t - g s - (t - s) • g'‖ =
        ‖(g (NonNewtonianReal.ofReal α t.toReal)).toReal -
          (g (NonNewtonianReal.ofReal α s.toReal)).toReal -
          (t.toReal - s.toReal) • g'.toReal‖ := by
      simp [NonNewtonianReal.norm_eq_abs]
    have hn2 : ‖t - s‖ = ‖t.toReal - s.toReal‖ := by
      simp [NonNewtonianReal.norm_eq_abs]
    calc
      ‖g t - g s - (t - s) • g'‖
        = ‖(g (NonNewtonianReal.ofReal α t.toReal)).toReal -
            (g (NonNewtonianReal.ofReal α s.toReal)).toReal -
            (t.toReal - s.toReal) • g'.toReal‖ := hn1
      _ ≤ c * ‖t.toReal - s.toReal‖ := ht
      _ = c * ‖t - s‖ := by rw [hn2]

/-- Pushing `deriv f s` through `toEuclidean` yields the classical `ℝ`-derivative of
`u ↦ (f (NonNewtonianReal.ofReal α u)).toEuclidean` at `s.toReal`. -/
theorem deriv_toEuclidean {α : ℝ ↪ ℝ} {n : ℕ}
    (f : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    (deriv f s).toEuclidean =
      deriv (fun u : ℝ ↦ (f (NonNewtonianReal.ofReal α u)).toEuclidean) s.toReal := by
  by_cases hd : DifferentiableAt (NonNewtonianReal α) f s
  · exact (hasDerivAt_iff_toEuclidean.1 hd.hasDerivAt).deriv.symm
  · have hdR : ¬ DifferentiableAt ℝ
        (fun u : ℝ ↦ (f (NonNewtonianReal.ofReal α u)).toEuclidean) s.toReal := by
      intro h
      let v0 := deriv (fun u : ℝ ↦ (f (NonNewtonianReal.ofReal α u)).toEuclidean) s.toReal
      have hv' : HasDerivAt (fun u : ℝ ↦ (f (NonNewtonianReal.ofReal α u)).toEuclidean)
          (ofEuclidean α v0).toEuclidean s.toReal := h.hasDerivAt
      exact hd (hasDerivAt_iff_toEuclidean.2 hv').differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hdR,
      toEuclidean_zero]

/-- Pushing `deriv g s` through `toReal` yields the classical `ℝ`-derivative of
`u ↦ (g (NonNewtonianReal.ofReal α u)).toReal` at `s.toReal`. -/
theorem deriv_toReal {α : ℝ ↪ ℝ} (g : NonNewtonianReal α → NonNewtonianReal α)
    (s : NonNewtonianReal α) :
    (deriv g s).toReal =
      deriv (fun u : ℝ ↦ (g (NonNewtonianReal.ofReal α u)).toReal) s.toReal := by
  by_cases hd : DifferentiableAt (NonNewtonianReal α) g s
  · exact (hasDerivAt_iff_toReal.1 hd.hasDerivAt).deriv.symm
  · have hdR : ¬ DifferentiableAt ℝ
        (fun u : ℝ ↦ (g (NonNewtonianReal.ofReal α u)).toReal) s.toReal := by
      intro h
      let r0 := deriv (fun u : ℝ ↦ (g (NonNewtonianReal.ofReal α u)).toReal) s.toReal
      have hv' : HasDerivAt (fun u : ℝ ↦ (g (NonNewtonianReal.ofReal α u)).toReal) r0 s.toReal :=
        h.hasDerivAt
      have hv'' : HasDerivAt g (NonNewtonianReal.ofReal α r0) s :=
        hasDerivAt_iff_toReal.2 (by simpa using hv')
      exact hd hv''.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hdR,
      NonNewtonianReal.toReal_zero]

/-- **Grossman--Katz multiplicative derivative formula**: for `α = NonNewtonianReal.expGenerator`
and any positive classical function `g : ℝ → ℝ` with classical derivative `g'` at `s > 0`, the
lifted map `G : NonNewtonianReal expGenerator → NonNewtonianReal expGenerator`
(`t ↦ ⟨g t.val, ...⟩`) has multiplicative derivative
`(deriv G ⟨s, hs⟩).val = Real.exp (s * g' / g s)`. -/
theorem expGenerator_deriv_val {g : ℝ → ℝ} {g' s : ℝ} (hs : 0 < s)
    (hg_pos : ∀ t : ℝ, 0 < t → 0 < g t) (hg : HasDerivAt g g' s) :
    let G : NonNewtonianReal NonNewtonianReal.expGenerator →
        NonNewtonianReal NonNewtonianReal.expGenerator :=
      fun t ↦ ⟨g t.val, Real.range_exp ▸ hg_pos t.val (NonNewtonianReal.val_pos_expGenerator t)⟩
    (deriv G ⟨s, Real.range_exp ▸ hs⟩).val = Real.exp (s * g' / g s) := by
  intro G
  have hlog_comp : HasDerivAt (fun u : ℝ ↦ Real.log (g (Real.exp u)))
      (s * g' / g s) (Real.log s) := by
    have hexp_s : Real.exp (Real.log s) = s := Real.exp_log hs
    have hexp : HasDerivAt Real.exp s (Real.log s) := by
      simpa [hexp_s] using Real.hasDerivAt_exp (Real.log s)
    have h1 : HasDerivAt (fun u : ℝ ↦ g (Real.exp u)) (g' * s) (Real.log s) := by
      have hg' : HasDerivAt g g' (Real.exp (Real.log s)) := by rwa [hexp_s]
      exact hg'.comp (Real.log s) hexp
    have hgs0 : g s ≠ 0 := (hg_pos s hs).ne'
    have hlogg0 : g (Real.exp (Real.log s)) ≠ 0 := by rw [hexp_s]; exact hgs0
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (g (Real.exp u)))
        ((g s)⁻¹ * (g' * s)) (Real.log s) := by
      have hl := (Real.hasDerivAt_log hlogg0).comp (Real.log s) h1
      rw [hexp_s] at hl
      exact hl
    convert h2 using 1
    field_simp [hgs0]
  have hG_deriv : HasDerivAt G
      (NonNewtonianReal.ofReal NonNewtonianReal.expGenerator (s * g' / g s))
      ⟨s, Real.range_exp ▸ hs⟩ := by
    rw [hasDerivAt_iff_toReal]
    have hpt : (⟨s, Real.range_exp ▸ hs⟩ :
        NonNewtonianReal NonNewtonianReal.expGenerator).toReal = Real.log s :=
      NonNewtonianReal.toReal_expGenerator _
    rw [hpt, NonNewtonianReal.toReal_ofReal]
    convert hlog_comp using 1
    funext u
    dsimp only [G]
    rw [NonNewtonianReal.toReal_expGenerator]
    dsimp only
    rw [NonNewtonianReal.val_ofReal, NonNewtonianReal.expGenerator_apply]
  rw [hG_deriv.deriv, NonNewtonianReal.val_ofReal, NonNewtonianReal.expGenerator_apply]

/-- Derivative of `NonNewtonianReal.nnSin` over `NonNewtonianReal α`. -/
theorem hasDerivAt_nnSin {α : ℝ ↪ ℝ} (s : NonNewtonianReal α) :
    HasDerivAt NonNewtonianReal.nnSin (NonNewtonianReal.nnCos s) s := by
  rw [hasDerivAt_iff_toReal]
  simpa using Real.hasDerivAt_sin s.toReal

/-- Derivative of `NonNewtonianReal.nnCos` over `NonNewtonianReal α`. -/
theorem hasDerivAt_nnCos {α : ℝ ↪ ℝ} (s : NonNewtonianReal α) :
    HasDerivAt NonNewtonianReal.nnCos (-NonNewtonianReal.nnSin s) s := by
  rw [hasDerivAt_iff_toReal]
  simpa using Real.hasDerivAt_cos s.toReal

/-- Scalar-vector product rule in `NonNewtonianEuclideanSpace α n`. -/
theorem hasDerivAt_nnSmul {α : ℝ ↪ ℝ} {n : ℕ}
    {c : NonNewtonianReal α → NonNewtonianReal α} {c' : NonNewtonianReal α}
    {f : NonNewtonianReal α → NonNewtonianEuclideanSpace α n}
    {f' : NonNewtonianEuclideanSpace α n} {s : NonNewtonianReal α}
    (hc : HasDerivAt c c' s) (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ c t • f t) (c' • f s + c s • f') s := by
  have hsmul : HasDerivAt (fun t ↦ c t • f t) (c s • f' + c' • f s) s := hc.smul hf
  rwa [add_comm] at hsmul

private theorem hasDerivAt_euclideanSpace_apply {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hf : HasDerivAt f f' t) (i : Fin n) :
    HasDerivAt (fun u ↦ WithLp.ofLp (f u) i) (WithLp.ofLp f' i) t := by
  have h := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t hf
  convert h using 1
  · funext u
    simp [EuclideanSpace.inner_single_left]
  · simp [EuclideanSpace.inner_single_left]

private theorem hasDerivAt_euclideanSpace_of_apply {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (h : ∀ i : Fin n, HasDerivAt (fun u ↦ WithLp.ofLp (f u) i) (WithLp.ofLp f' i) t) :
    HasDerivAt f f' t := by
  have hsum : HasDerivAt
      (fun u ↦ ∑ i : Fin n, (WithLp.ofLp (f u) i) • EuclideanSpace.single i (1 : ℝ))
      (∑ i : Fin n, (WithLp.ofLp f' i) • EuclideanSpace.single i (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (h i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have heq :
      (fun u ↦ ∑ i : Fin n, (WithLp.ofLp (f u) i) • EuclideanSpace.single i (1 : ℝ)) = f := by
    funext u; apply WithLp.ofLp_injective; funext j; simp [Pi.single_apply]
  have heq' : (∑ i : Fin n, (WithLp.ofLp f' i) • EuclideanSpace.single i (1 : ℝ)) = f' := by
    apply WithLp.ofLp_injective; funext j; simp [Pi.single_apply]
  rwa [heq, heq'] at hsum

/-- Inner-product Leibniz rule in `NonNewtonianEuclideanSpace α n`. -/
theorem hasDerivAt_nnInner {α : ℝ ↪ ℝ} {n : ℕ}
    {f g : NonNewtonianReal α → NonNewtonianEuclideanSpace α n}
    {f' g' : NonNewtonianEuclideanSpace α n} {s : NonNewtonianReal α}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t ↦ nnInner (f t) (g t)) (nnInner f' (g s) + nnInner (f s) g') s := by
  rw [hasDerivAt_iff_toReal]
  have hfR := hasDerivAt_iff_toEuclidean.1 hf
  have hgR := hasDerivAt_iff_toEuclidean.1 hg
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hasDerivAt_euclideanSpace_apply hfR i).fun_mul (hasDerivAt_euclideanSpace_apply hgR i)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_add_distrib, mul_comm]

/-- Cross-product Leibniz rule in `NonNewtonianEuclideanSpace α 3`. -/
theorem hasDerivAt_nnCross3 {α : ℝ ↪ ℝ}
    {f g : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3}
    {f' g' : NonNewtonianEuclideanSpace α 3} {s : NonNewtonianReal α}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t ↦ nnCross3 (f t) (g t)) (nnCross3 f' (g s) + nnCross3 (f s) g') s := by
  rw [hasDerivAt_iff_toEuclidean]
  have hfR := hasDerivAt_iff_toEuclidean.1 hf
  have hgR := hasDerivAt_iff_toEuclidean.1 hg
  apply hasDerivAt_euclideanSpace_of_apply
  intro i
  fin_cases i
  · have h0 := ((hasDerivAt_euclideanSpace_apply hfR 1).fun_mul
      (hasDerivAt_euclideanSpace_apply hgR 2)).fun_sub
      ((hasDerivAt_euclideanSpace_apply hfR 2).fun_mul
        (hasDerivAt_euclideanSpace_apply hgR 1))
    refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp [cross_apply]
    · simp [cross_apply]; ring
  · have h1 := ((hasDerivAt_euclideanSpace_apply hfR 2).fun_mul
      (hasDerivAt_euclideanSpace_apply hgR 0)).fun_sub
      ((hasDerivAt_euclideanSpace_apply hfR 0).fun_mul
        (hasDerivAt_euclideanSpace_apply hgR 2))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp [cross_apply]
    · simp [cross_apply]; ring
  · have h2 := ((hasDerivAt_euclideanSpace_apply hfR 0).fun_mul
      (hasDerivAt_euclideanSpace_apply hgR 1)).fun_sub
      ((hasDerivAt_euclideanSpace_apply hfR 1).fun_mul
        (hasDerivAt_euclideanSpace_apply hgR 0))
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp [cross_apply]
    · simp [cross_apply]; ring

end Differentiation

/-! ### 5. Non-Newtonian Frenet--Serret Apparatus in $\mathbb{E}_\alpha^3$ -/

section Frenet
open scoped Matrix

/-- The Euclidean-conjugated curve $\tilde{x}(u) = \alpha^{-1}(x(\alpha(u)))$ associated to a
non-Newtonian curve $x : \mathbb{R}_\alpha \to \mathbb{E}_\alpha^n$. -/
noncomputable def conjCurve {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (u : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (x (NonNewtonianReal.ofReal α u)).toEuclidean

/-- Definitional expansion of `NonNewtonianEuclideanSpace.conjCurve`. -/
theorem conjCurve_def {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (u : ℝ) :
    conjCurve x u = (x (NonNewtonianReal.ofReal α u)).toEuclidean := by rfl

/-- The non-Newtonian unit tangent vector $T_\alpha(s) = \|x^*(s)\|_\alpha^{-1} \cdot_\alpha x^*(s)$
of a curve $x : \mathbb{R}_\alpha \to \mathbb{E}_\alpha^n$ at $s \in \mathbb{R}_\alpha$. -/
noncomputable def nnCurveTangent {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    NonNewtonianEuclideanSpace α n :=
  ofEuclidean α (curveTangent (conjCurve x) s.toReal)

/-- Definitional expansion of `NonNewtonianEuclideanSpace.nnCurveTangent`. -/
theorem nnCurveTangent_def {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    nnCurveTangent x s = ofEuclidean α (curveTangent (conjCurve x) s.toReal) := by rfl

@[simp] theorem toEuclidean_nnCurveTangent {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    (nnCurveTangent x s).toEuclidean = curveTangent (conjCurve x) s.toReal := by rfl

/-- The non-Newtonian normal acceleration of a curve $x : \mathbb{R}_\alpha \to \mathbb{E}_\alpha^n$
at $s \in \mathbb{R}_\alpha$. -/
noncomputable def nnCurveNormalAccel {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    NonNewtonianEuclideanSpace α n :=
  ofEuclidean α (curveNormalAccel (conjCurve x) s.toReal)

/-- Definitional expansion of `NonNewtonianEuclideanSpace.nnCurveNormalAccel`. -/
theorem nnCurveNormalAccel_def {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    nnCurveNormalAccel x s = ofEuclidean α (curveNormalAccel (conjCurve x) s.toReal) := by rfl

@[simp] theorem toEuclidean_nnCurveNormalAccel {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    (nnCurveNormalAccel x s).toEuclidean = curveNormalAccel (conjCurve x) s.toReal := by rfl

/-- The non-Newtonian Frenet curvature $\kappa_\alpha(s) \in \mathbb{R}_\alpha$ of a curve
$x : \mathbb{R}_\alpha \to \mathbb{E}_\alpha^n$ at $s \in \mathbb{R}_\alpha$. -/
noncomputable def nnFrenetCurvature {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    NonNewtonianReal α :=
  NonNewtonianReal.ofReal α (frenetCurvature (conjCurve x) s.toReal)

/-- Definitional expansion of `NonNewtonianEuclideanSpace.nnFrenetCurvature`. -/
theorem nnFrenetCurvature_def {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    nnFrenetCurvature x s = NonNewtonianReal.ofReal α (frenetCurvature (conjCurve x) s.toReal) :=
  by rfl

@[simp] theorem toReal_nnFrenetCurvature {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    (nnFrenetCurvature x s).toReal = frenetCurvature (conjCurve x) s.toReal := by
  exact NonNewtonianReal.toReal_ofReal α _

/-- The non-Newtonian principal normal vector $N_\alpha(s)$ of a curve
$x : \mathbb{R}_\alpha \to \mathbb{E}_\alpha^n$ at $s \in \mathbb{R}_\alpha$. -/
noncomputable def nnPrincipalNormal {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    NonNewtonianEuclideanSpace α n :=
  ofEuclidean α (principalNormal (conjCurve x) s.toReal)

/-- Definitional expansion of `NonNewtonianEuclideanSpace.nnPrincipalNormal`. -/
theorem nnPrincipalNormal_def {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    nnPrincipalNormal x s = ofEuclidean α (principalNormal (conjCurve x) s.toReal) := by rfl

@[simp] theorem toEuclidean_nnPrincipalNormal {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    (nnPrincipalNormal x s).toEuclidean = principalNormal (conjCurve x) s.toReal := by rfl

/-- The non-Newtonian binormal vector $B_\alpha(s) = T_\alpha(s) \times_\alpha N_\alpha(s)$ of a
three-dimensional non-Newtonian curve $x : \mathbb{R}_\alpha \to \mathbb{E}_\alpha^3$ at
$s \in \mathbb{R}_\alpha$. -/
noncomputable def nnCurveBinormal {α : ℝ ↪ ℝ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3) (s : NonNewtonianReal α) :
    NonNewtonianEuclideanSpace α 3 :=
  ofEuclidean α (curveBinormal (conjCurve x) s.toReal)

/-- Definitional expansion of `NonNewtonianEuclideanSpace.nnCurveBinormal`. -/
theorem nnCurveBinormal_def {α : ℝ ↪ ℝ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3) (s : NonNewtonianReal α) :
    nnCurveBinormal x s = ofEuclidean α (curveBinormal (conjCurve x) s.toReal) := by rfl

@[simp] theorem toEuclidean_nnCurveBinormal {α : ℝ ↪ ℝ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3) (s : NonNewtonianReal α) :
    (nnCurveBinormal x s).toEuclidean = curveBinormal (conjCurve x) s.toReal := by rfl

/-- The non-Newtonian Frenet torsion $\tau_\alpha(s) \in \mathbb{R}_\alpha$ of a
three-dimensional non-Newtonian curve $x : \mathbb{R}_\alpha \to \mathbb{E}_\alpha^3$ at
$s \in \mathbb{R}_\alpha$. -/
noncomputable def nnFrenetTorsion {α : ℝ ↪ ℝ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3) (s : NonNewtonianReal α) :
    NonNewtonianReal α :=
  NonNewtonianReal.ofReal α (frenetTorsion (conjCurve x) s.toReal)

/-- Definitional expansion of `NonNewtonianEuclideanSpace.nnFrenetTorsion`. -/
theorem nnFrenetTorsion_def {α : ℝ ↪ ℝ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3) (s : NonNewtonianReal α) :
    nnFrenetTorsion x s = NonNewtonianReal.ofReal α (frenetTorsion (conjCurve x) s.toReal) :=
  by rfl

@[simp] theorem toReal_nnFrenetTorsion {α : ℝ ↪ ℝ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3) (s : NonNewtonianReal α) :
    (nnFrenetTorsion x s).toReal = frenetTorsion (conjCurve x) s.toReal := by
  exact NonNewtonianReal.toReal_ofReal α _

/-- Intrinsic formula for `nnCurveTangent`: `T_α(s) = (nnNorm (deriv x s))⁻¹ • deriv x s`. -/
theorem nnCurveTangent_eq {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    nnCurveTangent x s = (nnNorm (deriv x s))⁻¹ • deriv x s := by
  apply NonNewtonianEuclideanSpace.ext
  rw [toEuclidean_nnCurveTangent, curveTangent_def, toEuclidean_smul,
    NonNewtonianReal.toReal_inv, toReal_nnNorm]
  have hd : deriv (conjCurve x) s.toReal = (deriv x s).toEuclidean := (deriv_toEuclidean x s).symm
  rw [hd]

/-- For a unit-speed non-Newtonian curve (`nnNorm (deriv x s) = 1`),
`nnCurveTangent x s = deriv x s`. -/
theorem nnCurveTangent_eq_deriv_of_unitSpeed {α : ℝ ↪ ℝ} {n : ℕ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n} {s : NonNewtonianReal α}
    (hunit : nnNorm (deriv x s) = 1) :
    nnCurveTangent x s = deriv x s := by
  have h1 : (1 : NonNewtonianReal α) • deriv x s = deriv x s := by
    apply NonNewtonianEuclideanSpace.ext
    rw [toEuclidean_smul, NonNewtonianReal.toReal_one, one_smul]
  rw [nnCurveTangent_eq, hunit, inv_one, h1]

/-- Intrinsic formula for `nnCurveBinormal`: `B_α(s) = T_α(s) ×_α N_α(s)`. -/
theorem nnCurveBinormal_eq_nnCross3 {α : ℝ ↪ ℝ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3) (s : NonNewtonianReal α) :
    nnCurveBinormal x s = nnCross3 (nnCurveTangent x s) (nnPrincipalNormal x s) := by
  apply NonNewtonianEuclideanSpace.ext
  rw [toEuclidean_nnCurveBinormal, curveBinormal_def, toEuclidean_nnCross3,
    toEuclidean_nnCurveTangent, toEuclidean_nnPrincipalNormal]

private theorem deriv_conjCurve_ne_zero {α : ℝ ↪ ℝ} {n : ℕ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n} {s : NonNewtonianReal α}
    (hreg : deriv x s ≠ 0) :
    deriv (conjCurve x) s.toReal ≠ 0 := by
  have h : (deriv x s).toEuclidean = deriv (conjCurve x) s.toReal := deriv_toEuclidean x s
  rw [← h]
  exact fun h0 ↦ hreg (NonNewtonianEuclideanSpace.ext h0)

private theorem curveNormalAccel_conjCurve_ne_zero {α : ℝ ↪ ℝ} {n : ℕ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n} {s : NonNewtonianReal α}
    (hacc : nnCurveNormalAccel x s ≠ 0) :
    curveNormalAccel (conjCurve x) s.toReal ≠ 0 := by
  change (nnCurveNormalAccel x s).toEuclidean ≠ 0
  exact fun h0 ↦ hacc (NonNewtonianEuclideanSpace.ext h0)

/-- At a regular point (`deriv x s ≠ 0`), `nnNorm (nnCurveTangent x s) = 1`. -/
theorem nnNorm_nnCurveTangent {α : ℝ ↪ ℝ} {n : ℕ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n} {s : NonNewtonianReal α}
    (hreg : deriv x s ≠ 0) :
    nnNorm (nnCurveTangent x s) = 1 := by
  rw [← NonNewtonianReal.toReal_inj, toReal_nnNorm, toEuclidean_nnCurveTangent,
    NonNewtonianReal.toReal_one]
  exact norm_curveTangent (deriv_conjCurve_ne_zero hreg)

/-- At a point with `nnCurveNormalAccel x s ≠ 0`, `nnNorm (nnPrincipalNormal x s) = 1`. -/
theorem nnNorm_nnPrincipalNormal {α : ℝ ↪ ℝ} {n : ℕ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n} {s : NonNewtonianReal α}
    (hacc : nnCurveNormalAccel x s ≠ 0) :
    nnNorm (nnPrincipalNormal x s) = 1 := by
  rw [← NonNewtonianReal.toReal_inj, toReal_nnNorm, toEuclidean_nnPrincipalNormal,
    NonNewtonianReal.toReal_one]
  exact norm_principalNormal (curveNormalAccel_conjCurve_ne_zero hacc)

/-- At a point with `deriv x s ≠ 0` and `nnCurveNormalAccel x s ≠ 0`,
`nnNorm (nnCurveBinormal x s) = 1`. -/
theorem nnNorm_nnCurveBinormal {α : ℝ ↪ ℝ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3} {s : NonNewtonianReal α}
    (hreg : deriv x s ≠ 0) (hacc : nnCurveNormalAccel x s ≠ 0) :
    nnNorm (nnCurveBinormal x s) = 1 := by
  rw [← NonNewtonianReal.toReal_inj, toReal_nnNorm, toEuclidean_nnCurveBinormal,
    NonNewtonianReal.toReal_one]
  exact norm_curveBinormal (deriv_conjCurve_ne_zero hreg) (curveNormalAccel_conjCurve_ne_zero hacc)

@[simp] theorem nnInner_nnCurveTangent_nnPrincipalNormal {α : ℝ ↪ ℝ} {n : ℕ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n) (s : NonNewtonianReal α) :
    nnInner (nnCurveTangent x s) (nnPrincipalNormal x s) = 0 := by
  simp [← NonNewtonianReal.toReal_inj]

@[simp] theorem nnInner_nnCurveTangent_nnCurveBinormal {α : ℝ ↪ ℝ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3) (s : NonNewtonianReal α) :
    nnInner (nnCurveTangent x s) (nnCurveBinormal x s) = 0 := by
  simp [← NonNewtonianReal.toReal_inj]

@[simp] theorem nnInner_nnPrincipalNormal_nnCurveBinormal {α : ℝ ↪ ℝ}
    (x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3) (s : NonNewtonianReal α) :
    nnInner (nnPrincipalNormal x s) (nnCurveBinormal x s) = 0 := by
  simp [← NonNewtonianReal.toReal_inj]

private theorem euclideanSpace_dot_self_eq_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq v
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  exact h

private theorem euclideanSpace_dot_eq_inner {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp u ⬝ᵥ WithLp.ofLp v = ⟪v, u⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Cyclic cross-product identity `N_α(s) ×_α B_α(s) = T_α(s)` at regular points. -/
theorem nnPrincipalNormal_cross_nnCurveBinormal {α : ℝ ↪ ℝ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3} {s : NonNewtonianReal α}
    (hacc : nnCurveNormalAccel x s ≠ 0) :
    nnCross3 (nnPrincipalNormal x s) (nnCurveBinormal x s) = nnCurveTangent x s := by
  have hN : nnNorm (nnPrincipalNormal x s) = 1 := nnNorm_nnPrincipalNormal hacc
  have hTN : nnInner (nnCurveTangent x s) (nnPrincipalNormal x s) = 0 :=
    nnInner_nnCurveTangent_nnPrincipalNormal x s
  rw [nnCurveBinormal_eq_nnCross3, nnCross3_anticomm (nnPrincipalNormal x s),
    nnCross3_anticomm (nnCurveTangent x s), nnCross3_neg_left, neg_neg]
  apply NonNewtonianEuclideanSpace.ext; apply WithLp.ofLp_injective; funext i
  have h2 : WithLp.ofLp (nnPrincipalNormal x s).toEuclidean ⬝ᵥ
      WithLp.ofLp (nnCurveTangent x s).toEuclidean = 0 := by
    rw [euclideanSpace_dot_eq_inner, ← toReal_nnInner, hTN, NonNewtonianReal.toReal_zero]
  have hNdot : WithLp.ofLp (nnPrincipalNormal x s).toEuclidean ⬝ᵥ
      WithLp.ofLp (nnPrincipalNormal x s).toEuclidean = 1 := by
    rw [euclideanSpace_dot_self_eq_norm_sq, ← toReal_nnNorm, hN, NonNewtonianReal.toReal_one,
      one_pow]
  rw [toEuclidean_nnCross3, WithLp.ofLp_toLp, toEuclidean_nnCross3, WithLp.ofLp_toLp,
    congrFun (cross_cross_eq_smul_sub_smul (WithLp.ofLp (nnPrincipalNormal x s).toEuclidean)
      (WithLp.ofLp (nnCurveTangent x s).toEuclidean)
      (WithLp.ofLp (nnPrincipalNormal x s).toEuclidean)) i]
  simp only [hNdot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [dotProduct_comm, h2, zero_mul, sub_zero]

/-- Cyclic cross-product identity `B_α(s) ×_α T_α(s) = N_α(s)` at regular points. -/
theorem nnCurveBinormal_cross_nnCurveTangent {α : ℝ ↪ ℝ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3} {s : NonNewtonianReal α}
    (hreg : deriv x s ≠ 0) :
    nnCross3 (nnCurveBinormal x s) (nnCurveTangent x s) = nnPrincipalNormal x s := by
  have hT : nnNorm (nnCurveTangent x s) = 1 := nnNorm_nnCurveTangent hreg
  have hTN : nnInner (nnCurveTangent x s) (nnPrincipalNormal x s) = 0 :=
    nnInner_nnCurveTangent_nnPrincipalNormal x s
  rw [nnCurveBinormal_eq_nnCross3, nnCross3_anticomm, nnCross3_anticomm (nnCurveTangent x s),
    neg_neg]
  apply NonNewtonianEuclideanSpace.ext; apply WithLp.ofLp_injective; funext i
  have hTdot : WithLp.ofLp (nnCurveTangent x s).toEuclidean ⬝ᵥ
      WithLp.ofLp (nnCurveTangent x s).toEuclidean = 1 := by
    rw [euclideanSpace_dot_self_eq_norm_sq, ← toReal_nnNorm, hT, NonNewtonianReal.toReal_one,
      one_pow]
  have hNTdot : WithLp.ofLp (nnCurveTangent x s).toEuclidean ⬝ᵥ
      WithLp.ofLp (nnPrincipalNormal x s).toEuclidean = 0 := by
    rw [euclideanSpace_dot_eq_inner, real_inner_comm, ← toReal_nnInner, hTN,
      NonNewtonianReal.toReal_zero]
  rw [toEuclidean_nnCross3, WithLp.ofLp_toLp, toEuclidean_nnCross3, WithLp.ofLp_toLp,
    congrFun (cross_cross_eq_smul_sub_smul (WithLp.ofLp (nnCurveTangent x s).toEuclidean)
      (WithLp.ofLp (nnPrincipalNormal x s).toEuclidean)
      (WithLp.ofLp (nnCurveTangent x s).toEuclidean)) i]
  simp only [dotProduct_comm, hTdot, hNTdot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul,
    zero_mul, sub_zero]

/-- **Arbitrary-speed non-Newtonian Frenet--Serret equations**: for a curve
$x : \mathbb{R}_\alpha \to \mathbb{E}_\alpha^3$ whose Euclidean conjugate `conjCurve x` is $C^3$ at
`s.toReal` with `deriv x s ≠ 0` and `nnCurveNormalAccel x s ≠ 0`, the moving frame
$(T_\alpha, N_\alpha, B_\alpha)$ satisfies
* $T_\alpha^*(s) = (\|x^*(s)\|_\alpha \kappa_\alpha(s)) \cdot_\alpha N_\alpha(s)$,
* $N_\alpha^*(s) = -(\|x^*(s)\|_\alpha \kappa_\alpha(s)) \cdot_\alpha T_\alpha(s)
  + (\|x^*(s)\|_\alpha \tau_\alpha(s)) \cdot_\alpha B_\alpha(s)$,
* $B_\alpha^*(s) = -(\|x^*(s)\|_\alpha \tau_\alpha(s)) \cdot_\alpha N_\alpha(s)$. -/
theorem nn_frenet_serret_equations {α : ℝ ↪ ℝ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3} {s : NonNewtonianReal α}
    (hx : ContDiffAt ℝ 3 (conjCurve x) s.toReal)
    (hreg : deriv x s ≠ 0) (hacc : nnCurveNormalAccel x s ≠ 0) :
    deriv (nnCurveTangent x) s =
        (nnNorm (deriv x s) * nnFrenetCurvature x s) • nnPrincipalNormal x s ∧
      deriv (nnPrincipalNormal x) s =
        -(nnNorm (deriv x s) * nnFrenetCurvature x s) • nnCurveTangent x s +
          (nnNorm (deriv x s) * nnFrenetTorsion x s) • nnCurveBinormal x s ∧
      deriv (nnCurveBinormal x) s =
        -(nnNorm (deriv x s) * nnFrenetTorsion x s) • nnPrincipalNormal x s := by
  obtain ⟨hT, hN, hB⟩ := frenet_serret_equations hx
    (deriv_conjCurve_ne_zero hreg) (curveNormalAccel_conjCurve_ne_zero hacc)
  have hspeed : ‖deriv (conjCurve x) s.toReal‖ = (nnNorm (deriv x s)).toReal := by
    have h : (deriv x s).toEuclidean = deriv (conjCurve x) s.toReal := deriv_toEuclidean x s
    rw [← h, toReal_nnNorm]
  have hfunT : (fun u ↦ (nnCurveTangent x (NonNewtonianReal.ofReal α u)).toEuclidean) =
      curveTangent (conjCurve x) := funext fun u ↦ by simp
  have hfunN : (fun u ↦ (nnPrincipalNormal x (NonNewtonianReal.ofReal α u)).toEuclidean) =
      principalNormal (conjCurve x) := funext fun u ↦ by simp
  have hfunB : (fun u ↦ (nnCurveBinormal x (NonNewtonianReal.ofReal α u)).toEuclidean) =
      curveBinormal (conjCurve x) := funext fun u ↦ by simp
  refine ⟨NonNewtonianEuclideanSpace.ext ?_, NonNewtonianEuclideanSpace.ext ?_,
      NonNewtonianEuclideanSpace.ext ?_⟩
  · rw [deriv_toEuclidean, hfunT, toEuclidean_smul, NonNewtonianReal.toReal_mul, ← hspeed,
      toReal_nnFrenetCurvature, toEuclidean_nnPrincipalNormal]; exact hT
  · rw [deriv_toEuclidean, hfunN, toEuclidean_add, toEuclidean_smul, toEuclidean_smul,
      NonNewtonianReal.toReal_neg, NonNewtonianReal.toReal_mul, NonNewtonianReal.toReal_mul,
      ← hspeed, toReal_nnFrenetCurvature, toReal_nnFrenetTorsion, toEuclidean_nnCurveTangent,
      toEuclidean_nnCurveBinormal]; exact hN
  · rw [deriv_toEuclidean, hfunB, toEuclidean_smul, NonNewtonianReal.toReal_neg,
      NonNewtonianReal.toReal_mul, ← hspeed, toReal_nnFrenetTorsion,
      toEuclidean_nnPrincipalNormal]; exact hB

/-- **Unit-speed non-Newtonian Frenet--Serret equations**: when `nnNorm (deriv x s) = 1`,
$T_\alpha^*(s) = \kappa_\alpha(s) \cdot_\alpha N_\alpha(s)$,
$N_\alpha^*(s) = -\kappa_\alpha(s) \cdot_\alpha T_\alpha(s)
+ \tau_\alpha(s) \cdot_\alpha B_\alpha(s)$,
and $B_\alpha^*(s) = -\tau_\alpha(s) \cdot_\alpha N_\alpha(s)$. -/
theorem nn_frenet_serret_equations_unitSpeed {α : ℝ ↪ ℝ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3} {s : NonNewtonianReal α}
    (hx : ContDiffAt ℝ 3 (conjCurve x) s.toReal)
    (hunit : nnNorm (deriv x s) = 1) (hacc : nnCurveNormalAccel x s ≠ 0) :
    deriv (nnCurveTangent x) s = nnFrenetCurvature x s • nnPrincipalNormal x s ∧
      deriv (nnPrincipalNormal x) s =
        -nnFrenetCurvature x s • nnCurveTangent x s +
          nnFrenetTorsion x s • nnCurveBinormal x s ∧
      deriv (nnCurveBinormal x) s = -nnFrenetTorsion x s • nnPrincipalNormal x s := by
  have hreg : deriv x s ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, nnNorm_zero] at hunit)
  obtain ⟨hT, hN, hB⟩ := nn_frenet_serret_equations hx hreg hacc
  rw [hunit, one_mul] at hT hN hB; rw [one_mul] at hN; exact ⟨hT, hN, hB⟩

/-- Unit-speed torsion formula
$\tau_\alpha(s) = \langle N_\alpha^*(s), B_\alpha(s) \rangle_\alpha$. -/
theorem nnFrenetTorsion_eq_nnInner_of_unitSpeed {α : ℝ ↪ ℝ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α 3} {s : NonNewtonianReal α}
    (hx : ContDiffAt ℝ 3 (conjCurve x) s.toReal)
    (hunit : nnNorm (deriv x s) = 1) (hacc : nnCurveNormalAccel x s ≠ 0) :
    nnFrenetTorsion x s = nnInner (deriv (nnPrincipalNormal x) s) (nnCurveBinormal x s) := by
  have hreg : deriv x s ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, nnNorm_zero] at hunit)
  obtain ⟨_, hN, _⟩ := nn_frenet_serret_equations_unitSpeed hx hunit hacc
  rw [hN, nnInner_add_left, nnInner_smul_left, nnInner_smul_left,
    nnInner_nnCurveTangent_nnCurveBinormal, mul_zero, zero_add,
    nnInner_self_eq_nnNorm_sq, nnNorm_nnCurveBinormal hreg hacc, one_pow, mul_one]

private theorem unitSpeed_conjCurve_nhds {α : ℝ ↪ ℝ} {n : ℕ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n} {s : NonNewtonianReal α}
    (hunit : ∀ᶠ t in 𝓝 s, nnNorm (deriv x t) = 1) :
    ∀ᶠ u in 𝓝 s.toReal, ‖deriv (conjCurve x) u‖ = 1 := by
  have hev := (isometry_ofReal α).continuous.continuousAt.eventually
    (by simpa using hunit :
      ∀ᶠ t in 𝓝 (NonNewtonianReal.ofReal α s.toReal), nnNorm (deriv x t) = 1)
  refine hev.mono fun u hu ↦ ?_
  have h : (deriv x (NonNewtonianReal.ofReal α u)).toEuclidean = deriv (conjCurve x) u := by
    rw [deriv_toEuclidean, NonNewtonianReal.toReal_ofReal]; rfl
  rw [← h, ← toReal_nnNorm, hu, NonNewtonianReal.toReal_one]

/-- For a non-Newtonian curve with unit speed `nnNorm (deriv x t) = 1` near `s`, the normal
acceleration agrees with `deriv (deriv x) s`. -/
theorem nnCurveNormalAccel_of_unitSpeed {α : ℝ ↪ ℝ} {n : ℕ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n} {s : NonNewtonianReal α}
    (hx : ContDiffAt ℝ 2 (conjCurve x) s.toReal)
    (hunit : ∀ᶠ t in 𝓝 s, nnNorm (deriv x t) = 1) :
    nnCurveNormalAccel x s = deriv (deriv x) s := by
  apply NonNewtonianEuclideanSpace.ext
  rw [toEuclidean_nnCurveNormalAccel,
    curveNormalAccel_of_unitSpeed hx (unitSpeed_conjCurve_nhds hunit), deriv_toEuclidean]
  exact congrArg (deriv · s.toReal) (funext fun u ↦ by
    rw [deriv_toEuclidean, NonNewtonianReal.toReal_ofReal]; rfl)

/-- Unit-speed curvature formula $\kappa_\alpha(s) = \|x^{**}(s)\|_\alpha$. -/
theorem nnFrenetCurvature_of_unitSpeed {α : ℝ ↪ ℝ} {n : ℕ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n} {s : NonNewtonianReal α}
    (hx : ContDiffAt ℝ 2 (conjCurve x) s.toReal)
    (hunit : ∀ᶠ t in 𝓝 s, nnNorm (deriv x t) = 1) :
    nnFrenetCurvature x s = nnNorm (deriv (deriv x) s) := by
  rw [← NonNewtonianReal.toReal_inj, toReal_nnFrenetCurvature,
    frenetCurvature_of_unitSpeed hx (unitSpeed_conjCurve_nhds hunit), toReal_nnNorm,
    deriv_toEuclidean]
  exact congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin n) ↦ ‖deriv f s.toReal‖) (funext fun u ↦ by
    rw [deriv_toEuclidean, NonNewtonianReal.toReal_ofReal]; rfl)

/-- Unit-speed principal normal formula
$N_\alpha(s) = \|x^{**}(s)\|_\alpha^{-1} \cdot_\alpha x^{**}(s)$. -/
theorem nnPrincipalNormal_of_unitSpeed {α : ℝ ↪ ℝ} {n : ℕ}
    {x : NonNewtonianReal α → NonNewtonianEuclideanSpace α n} {s : NonNewtonianReal α}
    (hx : ContDiffAt ℝ 2 (conjCurve x) s.toReal)
    (hunit : ∀ᶠ t in 𝓝 s, nnNorm (deriv x t) = 1) :
    nnPrincipalNormal x s = (nnNorm (deriv (deriv x) s))⁻¹ • deriv (deriv x) s := by
  rw [nnPrincipalNormal_def, principalNormal_def, ← toEuclidean_nnCurveNormalAccel,
    nnCurveNormalAccel_of_unitSpeed hx hunit]
  apply NonNewtonianEuclideanSpace.ext
  simp [NonNewtonianReal.toReal_inv, toReal_nnNorm]

end Frenet

end NonNewtonianEuclideanSpace

end PaperLib
