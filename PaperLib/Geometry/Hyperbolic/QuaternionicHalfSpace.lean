module

public import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicModels
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.Algebra.Quaternion.ComplexSubfield

/-!
# Quaternionic Upper Half-Space and the Fractional-Linear Action of `SL(2, ℂ)`

Algebraic realization of hyperbolic three-space `Metric.PoincareHalfSpace ℂ` inside Hamilton's
division ring `ℍ[ℝ]`, upgrading `Quaternion.ofComplex` to `ℂ →⋆ₐ[ℝ] ℍ[ℝ]`, constructing the
right-inverted quaternionic fractional-linear action of `SL(2, ℂ)` on `Metric.PoincareHalfSpace ℂ`
with its `ℍ[ℝ]`- and `SU(2)`-valued automorphy cocycles, proving `SL(2, ℝ)`-equivariance of the
isometric vertical slice from `UpperHalfPlane`, and establishing Borel transitivity, projective
faithfulness, the `SU(2)` basepoint stabilizer, and the Frobenius displacement law.

## Main declarations

- `Quaternion.ofComplexStarAlgHom`, `Quaternion.ofComplex_injective`,
  `Quaternion.normSq_ofComplex`, `Quaternion.norm_ofComplex`, `Quaternion.jUnit_mul_ofComplex`,
  `Quaternion.toComplexMatrix_ofComplex`: `ℝ`-star-algebra embedding `ℂ →⋆ₐ[ℝ] ℍ[ℝ]`,
  `jUnit`-conjugation intertwining, and diagonal `2 × 2` complex matrix representation.
- `Metric.PoincareHalfSpace.cosh_dist`, `Metric.PoincareHalfSpace.quatOrigin`,
  `Metric.PoincareHalfSpace.toQuaternion`,
  `Metric.PoincareHalfSpace.toComplexMatrix_toQuaternion`,
  `Metric.PoincareHalfSpace.norm_toQuaternion_sub_eq_dist`,
  `Metric.PoincareHalfSpace.cosh_dist_eq_toQuaternion`,
  `Metric.PoincareHalfSpace.upperHalfPlaneToQuatHalfSpace`,
  `Metric.PoincareHalfSpace.isometry_upperHalfPlaneToQuatHalfSpace`: hyperbolic `cosh`-distance on
  `Metric.PoincareHalfSpace E`, quaternionic map `Φ(z, t) = z + t j`, and isometric vertical
  slice.
- `Metric.PoincareHalfSpace.quatAutomorphy`, `Metric.PoincareHalfSpace.su2Automorphy`,
  `Metric.PoincareHalfSpace.instMulActionSpecialLinearGroup`,
  `Metric.PoincareHalfSpace.toQuaternion_smul`, `Metric.PoincareHalfSpace.quatAutomorphy_mul`,
  `Metric.PoincareHalfSpace.su2Automorphy_mul`,
  `Metric.PoincareHalfSpace.upperHalfPlaneToQuatHalfSpace_smul`,
  `Metric.PoincareHalfSpace.norm_toQuaternion_smul_sub_sq`, `Metric.PoincareHalfSpace.dist_smul`,
  `Metric.PoincareHalfSpace.instIsIsometricSMulSpecialLinearGroup`: automorphy `1`-cocycles,
  fractional-linear `SL(2, ℂ)` action, `SL(2, ℝ)` equivariance, chordal scaling, and isometry.
- `Metric.PoincareHalfSpace.borelSL2`,
  `Metric.PoincareHalfSpace.instIsPretransitiveSpecialLinearGroup`,
  `Metric.PoincareHalfSpace.neg_smul`, `Metric.PoincareHalfSpace.forall_smul_eq_self_iff`,
  `Metric.PoincareHalfSpace.forall_smul_eq_iff`,
  `Metric.PoincareHalfSpace.smul_quatOrigin_eq_iff`,
  `Metric.PoincareHalfSpace.cosh_dist_smul_quatOrigin`, `Metric.PoincareHalfSpace.diagSL2`,
  `Metric.PoincareHalfSpace.dist_diagSL2_smul_quatOrigin`,
  `Metric.PoincareHalfSpace.exists_diagSL2_smul_eq_self_iff`: Borel transitivity, kernel `{±1}`,
  `SU(2)` stabilizer, Frobenius displacement, diagonal family, and elliptic/loxodromic witnesses.
-/

public section

open scoped Quaternion ComplexConjugate

/-! ### Standard complex star-algebra embedding into `ℍ[ℝ]` -/

namespace Quaternion

/-- Quaternion conjugation commutes with the canonical complex coercion `ℂ → ℍ[ℝ]`. -/
@[simp, grind =] theorem star_coeComplex (z : ℂ) : star (z : ℍ[ℝ]) = ((star z : ℂ) : ℍ[ℝ]) := by
  ext <;> simp

/-- Quaternion conjugation commutes with `Quaternion.ofComplex`. -/
theorem star_ofComplex (z : ℂ) : star (ofComplex z) = ofComplex (star z) := star_coeComplex z

/-- The standard `ℝ`-star-algebra embedding `η : ℂ →⋆ₐ[ℝ] ℍ[ℝ]` sending `x + i y` to `x + y i`. -/
def ofComplexStarAlgHom : ℂ →⋆ₐ[ℝ] ℍ[ℝ] :=
  { ofComplex with map_star' := fun z ↦ (star_ofComplex z).symm }

/-- Explicit agreement of `Quaternion.ofComplexStarAlgHom` with `Quaternion.ofComplex`. -/
theorem ofComplexStarAlgHom_def (z : ℂ) : ofComplexStarAlgHom z = ofComplex z := (rfl)

/-- `Quaternion.ofComplexStarAlgHom` evaluates to the canonical coercion `ℂ → ℍ[ℝ]`. -/
@[simp, grind =] theorem coe_ofComplexStarAlgHom (z : ℂ) :
    ofComplexStarAlgHom z = (z : ℍ[ℝ]) := (rfl)

/-- Forgetting `star` recovers `Quaternion.ofComplex` from `Quaternion.ofComplexStarAlgHom`. -/
@[simp] theorem toAlgHom_ofComplexStarAlgHom : ofComplexStarAlgHom.toAlgHom = ofComplex := (rfl)

/-- The canonical coercion `ℂ → ℍ[ℝ]` is injective. -/
theorem coeComplex_injective : Function.Injective (coeComplex : ℂ → ℍ[ℝ]) := fun z w h ↦
  Complex.ext (re_coeComplex z ▸ re_coeComplex w ▸ congrArg QuaternionAlgebra.re h)
    (imI_coeComplex z ▸ imI_coeComplex w ▸ congrArg QuaternionAlgebra.imI h)

/-- Injectivity iff for the canonical coercion `ℂ → ℍ[ℝ]`. -/
@[simp] theorem coeComplex_inj {z w : ℂ} : (z : ℍ[ℝ]) = (w : ℍ[ℝ]) ↔ z = w :=
  coeComplex_injective.eq_iff

/-- A complex number coerced into `ℍ[ℝ]` vanishes iff it is zero in `ℂ`. -/
@[simp] theorem coeComplex_eq_zero {z : ℂ} : (z : ℍ[ℝ]) = 0 ↔ z = 0 :=
  coeComplex_injective.eq_iff' rfl

/-- The `ℝ`-algebra embedding `Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]` is injective. -/
theorem ofComplex_injective : Function.Injective ofComplex := coeComplex_injective

/-- The `ℝ`-star-algebra embedding `Quaternion.ofComplexStarAlgHom : ℂ →⋆ₐ[ℝ] ℍ[ℝ]` is injective. -/
theorem ofComplexStarAlgHom_injective : Function.Injective ofComplexStarAlgHom :=
  coeComplex_injective

/-- The reduced norm of a complex number coerced into `ℍ[ℝ]` equals `‖z‖ ^ 2`. -/
@[simp, grind =] theorem normSq_coeComplex (z : ℂ) : normSq (z : ℍ[ℝ]) = ‖z‖ ^ 2 := by
  rw [normSq_def', Complex.sq_norm, Complex.normSq_apply]; simp [sq]

/-- The reduced norm of `Quaternion.ofComplex z` equals `‖z‖ ^ 2`. -/
theorem normSq_ofComplex (z : ℂ) : normSq (ofComplex z) = ‖z‖ ^ 2 := normSq_coeComplex z

/-- The quaternion norm of a complex number coerced into `ℍ[ℝ]` equals its complex modulus `‖z‖`. -/
@[simp, grind =] theorem norm_coeComplex (z : ℂ) : ‖(z : ℍ[ℝ])‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← normSq_eq_norm_mul_self, normSq_coeComplex]

/-- The quaternion norm of `Quaternion.ofComplex z` equals its complex modulus `‖z‖`. -/
theorem norm_ofComplex (z : ℂ) : ‖ofComplex z‖ = ‖z‖ := norm_coeComplex z

/-- Left multiplication by `j` intertwines `Quaternion.ofComplex` with complex conjugation:
`j * ofComplex z = ofComplex (star z) * j`. -/
theorem jUnit_mul_ofComplex (z : ℂ) : (TauCeti.Quaternion.jUnit : ℍ[ℝ]) * ofComplex z =
      ofComplex (star z) * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) := by
  have h :=
    congrArg (· * (TauCeti.Quaternion.jUnit : ℍ[ℝ])) (TauCeti.Quaternion.ofComplex_conjAe z)
  simpa [Complex.conjAe_coe, mul_assoc] using h.symm

/-- Right multiplication by `j` intertwines `Quaternion.ofComplex` with complex conjugation:
`ofComplex z * j = j * ofComplex (star z)`. -/
theorem ofComplex_mul_jUnit (z : ℂ) : ofComplex z * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) =
      (TauCeti.Quaternion.jUnit : ℍ[ℝ]) * ofComplex (star z) := by
  simpa using (jUnit_mul_ofComplex (star z)).symm

/-- Under `Quaternion.toComplexMatrix`, `Quaternion.ofComplex z` maps to `diag(z, star z)`. -/
theorem toComplexMatrix_ofComplex (z : ℂ) :
    toComplexMatrix (ofComplex z) = Matrix.diagonal ![z, star z] := by
  rw [toComplexMatrix_apply]; ext a b; fin_cases a <;> fin_cases b <;> simp [Complex.ext_iff]

end Quaternion

/-! ### General hyperbolic `cosh`-distance, quaternionic half-space embedding, and vertical slice -/

namespace Metric.PoincareHalfSpace

/-- Global hyperbolic `cosh`-distance formula on `Metric.PoincareHalfSpace E`:
`cosh d(p, q) = 1 + dist p.1 q.1 ^ 2 / (2 * p.height * q.height)`. -/
theorem cosh_dist {E : Type*} [SeminormedAddCommGroup E] (p q : PoincareHalfSpace E) :
    Real.cosh (dist p q) = 1 + dist p.1 q.1 ^ 2 / (2 * p.height * q.height) := by
  have hp : 0 < p.1.snd := p.2; have hq : 0 < q.1.snd := q.2
  rw [show dist p q = 2 * (dist p q / 2) by ring, Real.cosh_two_mul, Real.cosh_sq',
    sinh_half_dist, p.height_def, q.height_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hp.ne', hq.ne']; ring

/-- Coordinate extensionality on `Metric.PoincareHalfSpace E` via horizontal coordinate and
vertical height. -/
theorem ext_iff {E : Type*} {p q : PoincareHalfSpace E} :
    p = q ↔ p.1.fst = q.1.fst ∧ p.height = q.height :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ Subtype.ext <| WithLp.ofLp_injective 2 <|
    Prod.ext h₁ (p.height_def.symm.trans (h₂.trans q.height_def))⟩

/-- Distinguished basepoint `o_j = (0, 1)` of `Metric.PoincareHalfSpace ℂ`. -/
def quatOrigin : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 ((0 : ℂ), (1 : ℝ)), by simp⟩

/-- Explicit underlying `WithLp 2 (ℂ × ℝ)` vector of `Metric.PoincareHalfSpace.quatOrigin`. -/
theorem quatOrigin_def : quatOrigin.1 = WithLp.toLp 2 ((0 : ℂ), (1 : ℝ)) := (rfl)

/-- Horizontal complex coordinate of `quatOrigin` is `0`. -/
@[simp, grind =] theorem quatOrigin_fst : quatOrigin.1.fst = 0 := (rfl)

/-- Vertical second coordinate of `quatOrigin` is `1`. -/
@[simp, grind =] theorem quatOrigin_snd : quatOrigin.1.snd = 1 := (rfl)

/-- Vertical height of `quatOrigin` is `1`. -/
@[simp, grind =] theorem quatOrigin_height : quatOrigin.height = 1 := (rfl)

/-- Quaternionic embedding `Φ : Metric.PoincareHalfSpace ℂ → ℍ[ℝ]` sending `(z, t)` to `z + t j`. -/
def toQuaternion (p : PoincareHalfSpace ℂ) : ℍ[ℝ] :=
  Quaternion.ofComplex p.1.fst + (p.height : ℍ[ℝ]) * (TauCeti.Quaternion.jUnit : ℍ[ℝ])

/-- Explicit algebraic formula for `Metric.PoincareHalfSpace.toQuaternion`. -/
theorem toQuaternion_def (p : PoincareHalfSpace ℂ) : toQuaternion p =
      Quaternion.ofComplex p.1.fst + (p.height : ℍ[ℝ]) * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) := (rfl)

private lemma cayleyDickson_coords (u v : ℂ) :
    Quaternion.ofComplex u + Quaternion.ofComplex v * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) =
      (⟨u.re, u.im, v.re, v.im⟩ : ℍ[ℝ]) := by
  rw [TauCeti.Quaternion.coe_jUnit]
  change (⟨u.re, u.im, 0, 0⟩ : ℍ[ℝ]) + (⟨v.re, v.im, 0, 0⟩ : ℍ[ℝ]) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = _
  ext <;> simp

private lemma toComplexMatrix_cayleyDickson (u v : ℂ) : Quaternion.toComplexMatrix
        (Quaternion.ofComplex u + Quaternion.ofComplex v * (TauCeti.Quaternion.jUnit : ℍ[ℝ])) =
      Matrix.of ![![u, v], ![-star v, star u]] := by
  rw [cayleyDickson_coords, Quaternion.toComplexMatrix_apply]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Complex.ext_iff]

private lemma normSq_cayleyDickson (u v : ℂ) : Quaternion.normSq
        (Quaternion.ofComplex u + Quaternion.ofComplex v * (TauCeti.Quaternion.jUnit : ℍ[ℝ])) =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [cayleyDickson_coords, Quaternion.normSq_def', Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]; simp only [sq]; ring

private lemma cayleyDickson_eq_iff {u₁ v₁ u₂ v₂ : ℂ} :
    Quaternion.ofComplex u₁ + Quaternion.ofComplex v₁ * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) =
        Quaternion.ofComplex u₂ + Quaternion.ofComplex v₂ * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) ↔
      u₁ = u₂ ∧ v₁ = v₂ := by
  rw [cayleyDickson_coords, cayleyDickson_coords, QuaternionAlgebra.ext_iff, Complex.ext_iff,
    Complex.ext_iff]; tauto

private lemma cayleyDickson_mul (u₁ v₁ u₂ v₂ : ℂ) :
    (Quaternion.ofComplex u₁ + Quaternion.ofComplex v₁ * (TauCeti.Quaternion.jUnit : ℍ[ℝ])) *
        (Quaternion.ofComplex u₂ + Quaternion.ofComplex v₂ * (TauCeti.Quaternion.jUnit : ℍ[ℝ])) =
      Quaternion.ofComplex (u₁ * u₂ - v₁ * star v₂) +
        Quaternion.ofComplex (u₁ * v₂ + v₁ * star u₂) * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) := by
  apply Quaternion.toComplexMatrix_injective
  rw [map_mul, toComplexMatrix_cayleyDickson, toComplexMatrix_cayleyDickson,
    toComplexMatrix_cayleyDickson]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma jUnit_sq :
    (TauCeti.Quaternion.jUnit : ℍ[ℝ]) * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) = -1 := by
  have h : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = -(1 : ℍ[ℝ]) := by ext <;> simp
  rw [TauCeti.Quaternion.coe_jUnit]; exact h

/-- Cayley–Dickson decomposition of `toQuaternion p` as
`ofComplex p.1.fst + ofComplex p.height * j`. -/
theorem toQuaternion_eq_cayleyDickson (p : PoincareHalfSpace ℂ) :
    toQuaternion p = Quaternion.ofComplex p.1.fst +
      Quaternion.ofComplex (p.height : ℂ) * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) := by
  rw [toQuaternion_def]; simp

private lemma ofComplex_mul_toQuaternion_add (u v : ℂ) (p : PoincareHalfSpace ℂ) :
    Quaternion.ofComplex u * toQuaternion p + Quaternion.ofComplex v =
      Quaternion.ofComplex (u * p.1.fst + v) +
        Quaternion.ofComplex (u * p.height) * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) := by
  rw [toQuaternion_eq_cayleyDickson, mul_add, ← mul_assoc, ← map_mul, ← map_mul, add_right_comm,
    ← map_add]

/-- Real part of `toQuaternion p`. -/
@[simp, grind =] theorem re_toQuaternion (p : PoincareHalfSpace ℂ) :
    (toQuaternion p).re = p.1.fst.re := by rw [toQuaternion_eq_cayleyDickson, cayleyDickson_coords]

/-- `i`-component of `toQuaternion p`. -/
@[simp, grind =] theorem imI_toQuaternion (p : PoincareHalfSpace ℂ) :
    (toQuaternion p).imI = p.1.fst.im := by rw [toQuaternion_eq_cayleyDickson, cayleyDickson_coords]

/-- `j`-component of `toQuaternion p` equals `p.height`. -/
@[simp, grind =] theorem imJ_toQuaternion (p : PoincareHalfSpace ℂ) :
    (toQuaternion p).imJ = p.height := by
  rw [toQuaternion_eq_cayleyDickson, cayleyDickson_coords, Complex.ofReal_re]

/-- `k`-component of `toQuaternion p` vanishes. -/
@[simp, grind =] theorem imK_toQuaternion (p : PoincareHalfSpace ℂ) : (toQuaternion p).imK = 0 := by
  rw [toQuaternion_eq_cayleyDickson, cayleyDickson_coords, Complex.ofReal_im]

/-- The quaternionic embedding `Metric.PoincareHalfSpace.toQuaternion` is injective. -/
theorem toQuaternion_injective : Function.Injective toQuaternion := fun p q h ↦
  ext_iff.mpr ⟨Complex.ext (by simpa using congrArg QuaternionAlgebra.re h)
      (by simpa using congrArg QuaternionAlgebra.imI h),
    by simpa using congrArg QuaternionAlgebra.imJ h⟩

/-- Injectivity iff for `Metric.PoincareHalfSpace.toQuaternion`. -/
@[simp] theorem toQuaternion_inj {p q : PoincareHalfSpace ℂ} :
    toQuaternion p = toQuaternion q ↔ p = q := toQuaternion_injective.eq_iff

/-- `Metric.PoincareHalfSpace.toQuaternion` sends the basepoint `quatOrigin = (0, 1)` to `j`. -/
@[simp, grind =] theorem toQuaternion_quatOrigin :
    toQuaternion quatOrigin = (TauCeti.Quaternion.jUnit : ℍ[ℝ]) := by
  rw [toQuaternion_def, quatOrigin_fst, quatOrigin_height]; simp

/-- Complex `2 × 2` matrix of `toQuaternion p`: `![![z, t], ![-t, star z]]`. -/
theorem toComplexMatrix_toQuaternion (p : PoincareHalfSpace ℂ) :
    Quaternion.toComplexMatrix (toQuaternion p) =
      Matrix.of ![![p.1.fst, (p.height : ℂ)], ![-(p.height : ℂ), star p.1.fst]] := by
  rw [toQuaternion_eq_cayleyDickson, toComplexMatrix_cayleyDickson, Complex.star_def,
    Complex.conj_ofReal]

/-- The reduced norm of `toQuaternion p` equals `‖p.1.fst‖ ^ 2 + p.height ^ 2`. -/
@[simp, grind =] theorem normSq_toQuaternion (p : PoincareHalfSpace ℂ) :
    Quaternion.normSq (toQuaternion p) = ‖p.1.fst‖ ^ 2 + p.height ^ 2 := by
  rw [toQuaternion_eq_cayleyDickson, normSq_cayleyDickson, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

/-- Every point of `Metric.PoincareHalfSpace ℂ` has strictly positive quaternionic reduced norm. -/
theorem normSq_toQuaternion_pos (p : PoincareHalfSpace ℂ) :
    0 < Quaternion.normSq (toQuaternion p) := by
  rw [normSq_toQuaternion]; have hp := p.height_pos; positivity

/-- No point of `Metric.PoincareHalfSpace ℂ` maps to `0 : ℍ[ℝ]`. -/
@[simp] theorem toQuaternion_ne_zero (p : PoincareHalfSpace ℂ) : toQuaternion p ≠ 0 :=
  Quaternion.normSq_ne_zero.mp (normSq_toQuaternion_pos p).ne'

/-- `toQuaternion` is a Euclidean chordal isometry from `WithLp 2 (ℂ × ℝ)` into `ℍ[ℝ]`:
`‖toQuaternion p - toQuaternion q‖ = dist p.1 q.1`. -/
theorem norm_toQuaternion_sub_eq_dist (p q : PoincareHalfSpace ℂ) :
    ‖toQuaternion p - toQuaternion q‖ = dist p.1 q.1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) dist_nonneg, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity),
    Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Real.dist_eq, sq_abs,
    p.height_def.symm, q.height_def.symm]; simp [sq]

/-- Hyperbolic `cosh`-distance on `Metric.PoincareHalfSpace ℂ` in terms of `toQuaternion`:
`cosh d(p, q) = 1 + ‖toQuaternion p - toQuaternion q‖ ^ 2 / (2 * p.height * q.height)`. -/
theorem cosh_dist_eq_toQuaternion (p q : PoincareHalfSpace ℂ) : Real.cosh (dist p q) =
      1 + ‖toQuaternion p - toQuaternion q‖ ^ 2 / (2 * p.height * q.height) := by
  rw [cosh_dist, norm_toQuaternion_sub_eq_dist]

/-- Vertical-plane inclusion `σ : UpperHalfPlane → Metric.PoincareHalfSpace ℂ` sending `τ` to
`((τ.re : ℂ), τ.im)`. -/
def upperHalfPlaneToQuatHalfSpace (τ : UpperHalfPlane) : PoincareHalfSpace ℂ :=
  ofSubtype ⟨WithLp.toLp 2 ((τ.re : ℂ), τ.im), by simp [τ.im_pos]⟩

/-- Explicit underlying `WithLp 2 (ℂ × ℝ)` vector of `upperHalfPlaneToQuatHalfSpace τ`. -/
theorem upperHalfPlaneToQuatHalfSpace_def (τ : UpperHalfPlane) :
    (upperHalfPlaneToQuatHalfSpace τ).1 = WithLp.toLp 2 ((τ.re : ℂ), τ.im) := (rfl)

/-- Horizontal complex coordinate of `upperHalfPlaneToQuatHalfSpace τ`. -/
@[simp, grind =] theorem upperHalfPlaneToQuatHalfSpace_fst (τ : UpperHalfPlane) :
    (upperHalfPlaneToQuatHalfSpace τ).1.fst = (τ.re : ℂ) := (rfl)

/-- Second coordinate of `upperHalfPlaneToQuatHalfSpace τ`. -/
@[simp, grind =] theorem upperHalfPlaneToQuatHalfSpace_snd (τ : UpperHalfPlane) :
    (upperHalfPlaneToQuatHalfSpace τ).1.snd = τ.im := (rfl)

/-- Vertical height of `upperHalfPlaneToQuatHalfSpace τ`. -/
@[simp, grind =] theorem upperHalfPlaneToQuatHalfSpace_height (τ : UpperHalfPlane) :
    (upperHalfPlaneToQuatHalfSpace τ).height = τ.im := (rfl)

/-- The vertical-plane inclusion sends `UpperHalfPlane.I` to `quatOrigin = (0, 1)`. -/
@[simp, grind =] theorem upperHalfPlaneToQuatHalfSpace_I :
    upperHalfPlaneToQuatHalfSpace UpperHalfPlane.I = quatOrigin := by rw [ext_iff]; simp

/-- The vertical-plane inclusion `upperHalfPlaneToQuatHalfSpace` preserves hyperbolic distance. -/
theorem dist_upperHalfPlaneToQuatHalfSpace (τ₁ τ₂ : UpperHalfPlane) :
    dist (upperHalfPlaneToQuatHalfSpace τ₁) (upperHalfPlaneToQuatHalfSpace τ₂) = dist τ₁ τ₂ := by
  rw [dist_eq, UpperHalfPlane.dist_eq]; congr 3
  rw [upperHalfPlaneToQuatHalfSpace_def, upperHalfPlaneToQuatHalfSpace_def,
    WithLp.prod_dist_eq_of_L2, Complex.dist_eq, Complex.dist_eq,
    ← sq_eq_sq₀ (by positivity) (norm_nonneg _), Real.sq_sqrt (by positivity)]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.dist_eq]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring

/-- The vertical-plane inclusion `upperHalfPlaneToQuatHalfSpace` is a global metric isometry. -/
theorem isometry_upperHalfPlaneToQuatHalfSpace : Isometry upperHalfPlaneToQuatHalfSpace :=
  Isometry.of_dist_eq dist_upperHalfPlaneToQuatHalfSpace

/-- The vertical-plane inclusion `upperHalfPlaneToQuatHalfSpace` is injective. -/
theorem upperHalfPlaneToQuatHalfSpace_injective :
    Function.Injective upperHalfPlaneToQuatHalfSpace :=
  isometry_upperHalfPlaneToQuatHalfSpace.injective

/-! ### Quaternionic automorphy factor, `SL(2, ℂ)` Poincaré action, and `SU(2)` cocycle -/
private lemma det_eq_one_entries (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by have h := g.det_coe; rwa [Matrix.det_fin_two] at h

/-- Quaternionic automorphy factor `J_ℍ(g, p) = η(c) Φ(p) + η(d)` for `g ∈ SL(2, ℂ)` and
`p ∈ Metric.PoincareHalfSpace ℂ`. -/
def quatAutomorphy (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : PoincareHalfSpace ℂ) : ℍ[ℝ] :=
  Quaternion.ofComplex (g 1 0) * toQuaternion p + Quaternion.ofComplex (g 1 1)

/-- Explicit algebraic formula for `Metric.PoincareHalfSpace.quatAutomorphy`. -/
theorem quatAutomorphy_def (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : PoincareHalfSpace ℂ) :
    quatAutomorphy g p =
      Quaternion.ofComplex (g 1 0) * toQuaternion p + Quaternion.ofComplex (g 1 1) := (rfl)

/-- Cayley–Dickson decomposition of `quatAutomorphy g p` as
`ofComplex (c z + d) + ofComplex (c t) * j`. -/
theorem quatAutomorphy_eq_cayleyDickson (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) :
    quatAutomorphy g p = Quaternion.ofComplex (g 1 0 * p.1.fst + g 1 1) +
      Quaternion.ofComplex (g 1 0 * p.height) * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) := by
  rw [quatAutomorphy_def, ofComplex_mul_toQuaternion_add]

/-- At the identity matrix, `quatAutomorphy 1 p = 1`. -/
@[simp, grind =] theorem quatAutomorphy_one (p : PoincareHalfSpace ℂ) :
    quatAutomorphy 1 p = 1 := by rw [quatAutomorphy_def]; simp

/-- Complex `2 × 2` matrix of `quatAutomorphy g p`. -/
theorem toComplexMatrix_quatAutomorphy (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) :
    Quaternion.toComplexMatrix (quatAutomorphy g p) =
      Matrix.of ![![g 1 0 * p.1.fst + g 1 1, g 1 0 * p.height],
        ![-star (g 1 0) * p.height, star (g 1 0 * p.1.fst + g 1 1)]] := by
  rw [quatAutomorphy_eq_cayleyDickson, toComplexMatrix_cayleyDickson]
  ext a b; fin_cases a <;> fin_cases b <;> simp [mul_comm]

/-- Reduced norm formula for `quatAutomorphy g p`:
`normSq (quatAutomorphy g p) = ‖c z + d‖ ^ 2 + ‖c‖ ^ 2 * t ^ 2`. -/
@[simp, grind =] theorem normSq_quatAutomorphy (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) :
    Quaternion.normSq (quatAutomorphy g p) =
      ‖g 1 0 * p.1.fst + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * p.height ^ 2 := by
  rw [quatAutomorphy_eq_cayleyDickson, normSq_cayleyDickson, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]

/-- The reduced norm of `quatAutomorphy g p` is strictly positive for all `g ∈ SL(2, ℂ)` and
`p ∈ Metric.PoincareHalfSpace ℂ`. -/
theorem normSq_quatAutomorphy_pos (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) : 0 < Quaternion.normSq (quatAutomorphy g p) := by
  rw [normSq_quatAutomorphy]
  by_cases hc : g 1 0 = 0
  · have hdet := det_eq_one_entries g; rw [hc, mul_zero, sub_zero] at hdet
    simpa [hc] using sq_pos_of_pos (norm_pos_iff.mpr (right_ne_zero_of_mul_eq_one hdet))
  · have hc_pos : 0 < ‖g 1 0‖ := norm_pos_iff.mpr hc
    have hp_pos : 0 < p.height := p.height_pos
    have hmul : 0 < ‖g 1 0‖ ^ 2 * p.height ^ 2 := by positivity
    linarith [sq_nonneg ‖g 1 0 * p.1.fst + g 1 1‖]

/-- The quaternionic automorphy factor `quatAutomorphy g p` never vanishes. -/
@[simp] theorem quatAutomorphy_ne_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) : quatAutomorphy g p ≠ 0 :=
  Quaternion.normSq_ne_zero.mp (normSq_quatAutomorphy_pos g p).ne'

/-- Poincaré Möbius scalar multiplication of `SL(2, ℂ)` on `Metric.PoincareHalfSpace ℂ`. -/
noncomputable instance instSMulSpecialLinearGroup :
    SMul (Matrix.SpecialLinearGroup (Fin 2) ℂ) (PoincareHalfSpace ℂ) where
  smul g p := ofSubtype ⟨WithLp.toLp 2
      (((g 0 0 * p.1.fst + g 0 1) * star (g 1 0 * p.1.fst + g 1 1) +
          g 0 0 * star (g 1 0) * (p.height : ℂ) ^ 2) /
        ((‖g 1 0 * p.1.fst + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * p.height ^ 2 : ℝ) : ℂ),
      p.height / (‖g 1 0 * p.1.fst + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * p.height ^ 2)), by
    rw [mem_upperHalfSpaceSet_iff, WithLp.toLp_snd, ← normSq_quatAutomorphy]
    exact div_pos p.height_pos (normSq_quatAutomorphy_pos g p)⟩

/-- Explicit horizontal complex coordinate of `g • p` on `Metric.PoincareHalfSpace ℂ`. -/
@[simp, grind =] theorem smul_fst (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) : (g • p).1.fst =
      ((g 0 0 * p.1.fst + g 0 1) * star (g 1 0 * p.1.fst + g 1 1) +
          g 0 0 * star (g 1 0) * (p.height : ℂ) ^ 2) /
        ((‖g 1 0 * p.1.fst + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * p.height ^ 2 : ℝ) : ℂ) := (rfl)

/-- Explicit second coordinate of `g • p` on `Metric.PoincareHalfSpace ℂ`. -/
@[simp, grind =] theorem smul_snd (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) :
    (g • p).1.snd = p.height / (‖g 1 0 * p.1.fst + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * p.height ^ 2) := (rfl)

/-- Explicit vertical height of `g • p` on `Metric.PoincareHalfSpace ℂ`. -/
@[simp, grind =] theorem smul_height (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) :
    (g • p).height =
      p.height / (‖g 1 0 * p.1.fst + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * p.height ^ 2) := (rfl)

/-- Height scaling law `(g • p).height = p.height / normSq (quatAutomorphy g p)`. -/
theorem smul_height_eq_div_normSq (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) :
    (g • p).height = p.height / Quaternion.normSq (quatAutomorphy g p) := by
  rw [smul_height, normSq_quatAutomorphy]

/-- Cleared-denominator form of the right-inverted quaternionic fractional-linear action:
`Φ(g • p) * J_ℍ(g, p) = η(g 0 0) * Φ(p) + η(g 0 1)`. -/
theorem toQuaternion_smul_mul_quatAutomorphy (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) :
    toQuaternion (g • p) * quatAutomorphy g p =
      Quaternion.ofComplex (g 0 0) * toQuaternion p + Quaternion.ofComplex (g 0 1) := by
  have hdet := det_eq_one_entries g
  let w : ℂ := g 1 0 * p.1.fst + g 1 1
  let Δ : ℝ := ‖w‖ ^ 2 + ‖g 1 0‖ ^ 2 * p.height ^ 2
  have hΔ_pos : 0 < Δ := by
    simpa only [Δ, w, ← normSq_quatAutomorphy] using normSq_quatAutomorphy_pos g p
  have hΔ_ne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
  have hΔ_coe : (Δ : ℂ) = w * star w + g 1 0 * star (g 1 0) * (p.height : ℂ) ^ 2 := by
    simp only [Δ, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.sq_norm,
      Complex.star_def, ← Complex.mul_conj]
  rw [toQuaternion_eq_cayleyDickson, quatAutomorphy_eq_cayleyDickson, cayleyDickson_mul,
    ofComplex_mul_toQuaternion_add, cayleyDickson_eq_iff, smul_fst, smul_height]
  change (((g 0 0 * p.1.fst + g 0 1) * star w + g 0 0 * star (g 1 0) * (p.height : ℂ) ^ 2) /
          (Δ : ℂ)) * w - ((p.height / Δ : ℝ) : ℂ) * star (g 1 0 * (p.height : ℂ)) =
      g 0 0 * p.1.fst + g 0 1 ∧
    (((g 0 0 * p.1.fst + g 0 1) * star w + g 0 0 * star (g 1 0) * (p.height : ℂ) ^ 2) /
          (Δ : ℂ)) * (g 1 0 * (p.height : ℂ)) + ((p.height / Δ : ℝ) : ℂ) * star w =
      g 0 0 * (p.height : ℂ)
  rw [Complex.ofReal_div, star_mul', Complex.star_def, Complex.conj_ofReal]
  refine ⟨?_, ?_⟩ <;> field_simp [hΔ_ne] <;> rw [hΔ_coe] <;> simp only [w, Complex.star_def]
  · linear_combination conj (g 1 0) * (p.height : ℂ) ^ 2 * hdet
  · linear_combination -conj (g 1 0 * p.1.fst + g 1 1) * (p.height : ℂ) * hdet

/-- Under `toQuaternion`, the Poincaré action of `SL(2, ℂ)` coincides with the right-inverted
quaternionic fractional-linear transformation `Φ(g • p) = (η(a) Φ(p) + η(b)) J_ℍ(g, p)⁻¹`. -/
theorem toQuaternion_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : PoincareHalfSpace ℂ) :
    toQuaternion (g • p) =
      (Quaternion.ofComplex (g 0 0) * toQuaternion p + Quaternion.ofComplex (g 0 1)) *
        (quatAutomorphy g p)⁻¹ := by
  rw [← toQuaternion_smul_mul_quatAutomorphy, mul_inv_cancel_right₀ (quatAutomorphy_ne_zero g p)]

private lemma linear_smul_mul_quatAutomorphy (u v : ℂ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : PoincareHalfSpace ℂ) :
    (Quaternion.ofComplex u * toQuaternion (g • p) + Quaternion.ofComplex v) *
        quatAutomorphy g p =
      Quaternion.ofComplex (u * g 0 0 + v * g 1 0) * toQuaternion p +
        Quaternion.ofComplex (u * g 0 1 + v * g 1 1) := by
  rw [add_mul, mul_assoc, toQuaternion_smul_mul_quatAutomorphy, quatAutomorphy_def, mul_add,
    mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul, map_add,
    map_add, add_mul]; abel

/-- Left `1`-cocycle identity for the quaternionic automorphy factor:
`quatAutomorphy (g₁ * g₂) p = quatAutomorphy g₁ (g₂ • p) * quatAutomorphy g₂ p`. -/
theorem quatAutomorphy_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : PoincareHalfSpace ℂ) :
    quatAutomorphy (g₁ * g₂) p = quatAutomorphy g₁ (g₂ • p) * quatAutomorphy g₂ p := by
  rw [quatAutomorphy_def g₁ (g₂ • p), linear_smul_mul_quatAutomorphy, quatAutomorphy_def]
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- Left `MulAction` of `SL(2, ℂ)` on `Metric.PoincareHalfSpace ℂ`. -/
noncomputable instance instMulActionSpecialLinearGroup :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) (PoincareHalfSpace ℂ) where
  one_smul p := toQuaternion_injective <| by simp [toQuaternion_smul]
  mul_smul g₁ g₂ p := toQuaternion_injective <| by
    apply mul_right_cancel₀ (quatAutomorphy_ne_zero (g₁ * g₂) p)
    rw [toQuaternion_smul_mul_quatAutomorphy, quatAutomorphy_mul, ← mul_assoc,
      toQuaternion_smul_mul_quatAutomorphy, linear_smul_mul_quatAutomorphy]
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- Normalizing `quatAutomorphy g p` by its quaternion norm produces a unit quaternion. -/
theorem norm_inv_smul_quatAutomorphy_mem_unitary
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : PoincareHalfSpace ℂ) :
    ‖quatAutomorphy g p‖⁻¹ • quatAutomorphy g p ∈ unitary ℍ[ℝ] := by
  have hpos : 0 < ‖quatAutomorphy g p‖ := norm_pos_iff.mpr (quatAutomorphy_ne_zero g p)
  rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_smul,
    Quaternion.normSq_eq_norm_mul_self, inv_pow, ← sq, inv_mul_cancel₀ (sq_pos_of_pos hpos).ne']

/-- Normalized `SU(2)` automorphy factor `U(g, p) = ι(‖J_ℍ(g, p)‖⁻¹ • J_ℍ(g, p)) ∈ SU(2)`. -/
noncomputable def su2Automorphy (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Quaternion.unitaryEquivSpecialUnitaryGroup
    ⟨‖quatAutomorphy g p‖⁻¹ • quatAutomorphy g p, norm_inv_smul_quatAutomorphy_mem_unitary g p⟩

/-- Explicit definition of `Metric.PoincareHalfSpace.su2Automorphy` via
`Quaternion.unitaryEquivSpecialUnitaryGroup`. -/
theorem su2Automorphy_def (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : PoincareHalfSpace ℂ) :
    su2Automorphy g p = Quaternion.unitaryEquivSpecialUnitaryGroup
      ⟨‖quatAutomorphy g p‖⁻¹ • quatAutomorphy g p,
        norm_inv_smul_quatAutomorphy_mem_unitary g p⟩ := (rfl)

/-- At the identity matrix, `su2Automorphy 1 p = 1`. -/
@[simp, grind =] theorem su2Automorphy_one (p : PoincareHalfSpace ℂ) : su2Automorphy 1 p = 1 := by
  rw [su2Automorphy_def]
  exact map_one Quaternion.unitaryEquivSpecialUnitaryGroup |>.symm ▸
    congrArg Quaternion.unitaryEquivSpecialUnitaryGroup (Subtype.ext (by simp))

/-- Explicit `2 × 2` complex matrix formula for `su2Automorphy g p`. -/
theorem coe_su2Automorphy_eq_matrixOf (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) :
    (su2Automorphy g p : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.sqrt (‖g 1 0 * p.1.fst + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * p.height ^ 2))⁻¹ •
        Matrix.of ![![g 1 0 * p.1.fst + g 1 1, g 1 0 * p.height],
          ![-star (g 1 0) * p.height, star (g 1 0 * p.1.fst + g 1 1)]] := by
  have hnorm : ‖quatAutomorphy g p‖ =
      Real.sqrt (‖g 1 0 * p.1.fst + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * p.height ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
      normSq_quatAutomorphy]
  rw [su2Automorphy_def, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, map_smul,
    toComplexMatrix_quatAutomorphy, hnorm]

/-- Left `1`-cocycle identity for the `SU(2)` automorphy factor:
`su2Automorphy (g₁ * g₂) p = su2Automorphy g₁ (g₂ • p) * su2Automorphy g₂ p`. -/
theorem su2Automorphy_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : PoincareHalfSpace ℂ) :
    su2Automorphy (g₁ * g₂) p = su2Automorphy g₁ (g₂ • p) * su2Automorphy g₂ p := by
  rw [su2Automorphy_def, su2Automorphy_def, su2Automorphy_def, ← map_mul]; congr 1; ext1
  change ‖quatAutomorphy (g₁ * g₂) p‖⁻¹ • quatAutomorphy (g₁ * g₂) p =
    (‖quatAutomorphy g₁ (g₂ • p)‖⁻¹ • quatAutomorphy g₁ (g₂ • p)) *
      (‖quatAutomorphy g₂ p‖⁻¹ • quatAutomorphy g₂ p)
  rw [quatAutomorphy_mul, norm_mul, mul_inv_rev, mul_comm ‖quatAutomorphy g₂ p‖⁻¹,
    smul_mul_smul_comm]

/-- Equivariance of the vertical-plane inclusion `upperHalfPlaneToQuatHalfSpace` under
`SL(2, ℝ) → SL(2, ℂ)`. -/
theorem upperHalfPlaneToQuatHalfSpace_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (τ : UpperHalfPlane) :
    upperHalfPlaneToQuatHalfSpace (g • τ) =
      Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) g • upperHalfPlaneToQuatHalfSpace τ := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe; rwa [Matrix.det_fin_two] at h
  have hden_eq : ‖(g 1 0 : ℂ) * (τ.re : ℂ) + (g 1 1 : ℂ)‖ ^ 2 + ‖(g 1 0 : ℂ)‖ ^ 2 * τ.im ^ 2 =
      Complex.normSq ((g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.add_im, Complex.mul_im, sq]; ring
  have hcoe := UpperHalfPlane.coe_specialLinearGroup_apply g τ
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hcoe
  rw [ext_iff]
  simp only [upperHalfPlaneToQuatHalfSpace_fst, upperHalfPlaneToQuatHalfSpace_height, smul_fst,
    smul_height, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, ← UpperHalfPlane.coe_re,
    ← UpperHalfPlane.coe_im, hcoe]
  rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hden_eq]
  refine ⟨?_, ?_⟩
  · rw [Complex.div_re, ← add_div, Complex.ofReal_div]; congr 1
    simp only [Complex.star_def, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_pow,
      Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.add_im, Complex.mul_im]
    push_cast; ring
  · rw [Complex.div_im, ← sub_div]; congr 1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.add_im, Complex.mul_im]
    linear_combination τ.im * hdet

/-- Quaternionic chordal scaling law under `SL(2, ℂ)`:
`‖Φ(g • p) - Φ(g • q)‖ ^ 2 = ‖Φ(p) - Φ(q)‖ ^ 2 / (normSq J_ℍ(g, p) * normSq J_ℍ(g, q))`. -/
theorem norm_toQuaternion_smul_sub_sq (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p q : PoincareHalfSpace ℂ) :
    ‖toQuaternion (g • p) - toQuaternion (g • q)‖ ^ 2 =
      ‖toQuaternion p - toQuaternion q‖ ^ 2 /
        (Quaternion.normSq (quatAutomorphy g p) * Quaternion.normSq (quatAutomorphy g q)) := by
  have hdet := det_eq_one_entries g
  have hD₁ : quatAutomorphy g p ≠ 0 := quatAutomorphy_ne_zero g p
  have hD₂ : quatAutomorphy g q ≠ 0 := quatAutomorphy_ne_zero g q
  rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq, ← sq]
  by_cases hc : g 1 0 = 0
  · have had : g 0 0 * g 1 1 = 1 := by simpa [hc] using hdet
    have hd_ne : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one had
    have hnorm_ad : ‖g 0 0‖ * ‖g 1 1‖ = 1 := by rw [← norm_mul, had, norm_one]
    have hD₁_eq : quatAutomorphy g p = Quaternion.ofComplex (g 1 1) := by
      simp [quatAutomorphy_def, hc]
    have hD₂_eq : quatAutomorphy g q = Quaternion.ofComplex (g 1 1) := by
      simp [quatAutomorphy_def, hc]
    have hsub : toQuaternion (g • p) - toQuaternion (g • q) =
        Quaternion.ofComplex (g 0 0) * (toQuaternion p - toQuaternion q) *
          (Quaternion.ofComplex (g 1 1))⁻¹ := by
      rw [toQuaternion_smul, toQuaternion_smul, hD₁_eq, hD₂_eq, ← sub_mul]; congr 1
      rw [mul_sub]; abel
    rw [hsub, hD₁_eq, hD₂_eq, norm_mul, norm_mul, norm_inv, Quaternion.norm_ofComplex,
      Quaternion.norm_ofComplex]
    field_simp [norm_ne_zero_iff.mpr hd_ne]
    linear_combination ‖toQuaternion p - toQuaternion q‖ ^ 2 *
      (‖g 0 0‖ * ‖g 1 1‖ + 1) * hnorm_ad
  · have hb : g 0 1 = g 0 0 * (g 1 0)⁻¹ * g 1 1 - (g 1 0)⁻¹ := by
      field_simp [hc]; linear_combination -hdet
    have hdecomp : ∀ r : PoincareHalfSpace ℂ, toQuaternion (g • r) =
        Quaternion.ofComplex (g 0 0 * (g 1 0)⁻¹) -
          (Quaternion.ofComplex (g 1 0))⁻¹ * (quatAutomorphy g r)⁻¹ := fun r ↦ by
      have hr := quatAutomorphy_ne_zero g r; apply mul_right_cancel₀ hr
      rw [toQuaternion_smul_mul_quatAutomorphy, sub_mul, inv_mul_cancel_right₀ hr,
        quatAutomorphy_def, hb, map_sub, map_inv₀, mul_add, ← mul_assoc, ← map_mul, ← map_mul,
        mul_assoc (g 0 0) (g 1 0)⁻¹ (g 1 0), inv_mul_cancel₀ hc, mul_one,
        mul_assoc (g 0 0) (g 1 0)⁻¹ (g 1 1), add_sub_assoc]
    have hinv_sub : (quatAutomorphy g q)⁻¹ - (quatAutomorphy g p)⁻¹ =
        (quatAutomorphy g q)⁻¹ * (quatAutomorphy g p - quatAutomorphy g q) *
          (quatAutomorphy g p)⁻¹ := by
      apply mul_left_cancel₀ hD₂; apply mul_right_cancel₀ hD₁
      rw [mul_sub, sub_mul, mul_inv_cancel₀ hD₂, one_mul, mul_assoc, inv_mul_cancel₀ hD₁, mul_one,
        ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hD₂, one_mul, mul_assoc, inv_mul_cancel₀ hD₁,
        mul_one]
    have hD_sub : quatAutomorphy g p - quatAutomorphy g q =
        Quaternion.ofComplex (g 1 0) * (toQuaternion p - toQuaternion q) := by
      rw [quatAutomorphy_def, quatAutomorphy_def, mul_sub]; abel
    have hdiff : toQuaternion (g • p) - toQuaternion (g • q) =
        (Quaternion.ofComplex (g 1 0))⁻¹ * (quatAutomorphy g q)⁻¹ *
          Quaternion.ofComplex (g 1 0) * (toQuaternion p - toQuaternion q) *
          (quatAutomorphy g p)⁻¹ := by
      rw [hdecomp p, hdecomp q, sub_sub_sub_cancel_left, ← mul_sub, hinv_sub, hD_sub]
      simp only [mul_assoc]
    rw [hdiff]; simp only [norm_mul, norm_inv, Quaternion.norm_ofComplex]
    field_simp [norm_ne_zero_iff.mpr hc, norm_ne_zero_iff.mpr hD₁, norm_ne_zero_iff.mpr hD₂]

/-- Every `g ∈ SL(2, ℂ)` preserves global hyperbolic distance on `Metric.PoincareHalfSpace ℂ`. -/
theorem dist_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p q : PoincareHalfSpace ℂ) :
    dist (g • p) (g • q) = dist p q := by
  have hnsq₁ := (normSq_quatAutomorphy_pos g p).ne'
  have hnsq₂ := (normSq_quatAutomorphy_pos g q).ne'
  have hp := p.height_pos.ne'; have hq := q.height_pos.ne'
  refine Real.cosh_strictMonoOn.injOn (Set.mem_Ici.mpr dist_nonneg)
    (Set.mem_Ici.mpr dist_nonneg) ?_
  rw [cosh_dist_eq_toQuaternion, cosh_dist_eq_toQuaternion, norm_toQuaternion_smul_sub_sq,
    smul_height_eq_div_normSq, smul_height_eq_div_normSq]
  field_simp [hnsq₁, hnsq₂, hp, hq]

/-- `SL(2, ℂ)` acts by global hyperbolic isometries on `Metric.PoincareHalfSpace ℂ`. -/
instance instIsIsometricSMulSpecialLinearGroup :
    IsIsometricSMul (Matrix.SpecialLinearGroup (Fin 2) ℂ) (PoincareHalfSpace ℂ) where
  isometry_smul g := Isometry.of_dist_eq (dist_smul g)

/-! ### Borel transitivity, projective faithfulness, `SU(2)` stabilizer, and displacement -/

/-- Upper-triangular Borel matrix `n(z, t) = ![![√t, z / √t], ![0, 1 / √t]] ∈ SL(2, ℂ)` sending
`quatOrigin = (0, 1)` to `p = (z, t)`. -/
noncomputable def borelSL2 (p : PoincareHalfSpace ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(Real.sqrt p.height : ℂ), p.1.fst / (Real.sqrt p.height : ℂ)],
      ![0, 1 / (Real.sqrt p.height : ℂ)]], by
    have hsqrt : (Real.sqrt p.height : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr p.height_pos).ne'
    rw [Matrix.det_fin_two_of]; field_simp [hsqrt]; ring⟩

/-- Explicit underlying `2 × 2` complex matrix of `Metric.PoincareHalfSpace.borelSL2`. -/
theorem coe_borelSL2 (p : PoincareHalfSpace ℂ) : (borelSL2 p : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(Real.sqrt p.height : ℂ), p.1.fst / (Real.sqrt p.height : ℂ)],
        ![0, 1 / (Real.sqrt p.height : ℂ)]] := (rfl)

/-- `(0, 0)`-entry of `borelSL2 p`. -/
@[simp, grind =] theorem borelSL2_apply_zero_zero (p : PoincareHalfSpace ℂ) :
    borelSL2 p 0 0 = (Real.sqrt p.height : ℂ) := (rfl)

/-- `(0, 1)`-entry of `borelSL2 p`. -/
@[simp, grind =] theorem borelSL2_apply_zero_one (p : PoincareHalfSpace ℂ) :
    borelSL2 p 0 1 = p.1.fst / (Real.sqrt p.height : ℂ) := (rfl)

/-- `(1, 0)`-entry of `borelSL2 p`. -/
@[simp, grind =] theorem borelSL2_apply_one_zero (p : PoincareHalfSpace ℂ) :
    borelSL2 p 1 0 = 0 := (rfl)

/-- `(1, 1)`-entry of `borelSL2 p`. -/
@[simp, grind =] theorem borelSL2_apply_one_one (p : PoincareHalfSpace ℂ) :
    borelSL2 p 1 1 = 1 / (Real.sqrt p.height : ℂ) := (rfl)

/-- For every `p ∈ Metric.PoincareHalfSpace ℂ`, `borelSL2 p` maps `quatOrigin = (0, 1)` to `p`. -/
@[simp, grind =] theorem borelSL2_smul_quatOrigin (p : PoincareHalfSpace ℂ) :
    borelSL2 p • quatOrigin = p := by
  have hp : 0 < p.height := p.height_pos
  have hsqrt_pos : 0 < Real.sqrt p.height := Real.sqrt_pos.mpr hp
  have hsqrt_c : (Real.sqrt p.height : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  rw [ext_iff]
  simp only [smul_fst, smul_height, borelSL2_apply_zero_zero, borelSL2_apply_zero_one,
    borelSL2_apply_one_zero, borelSL2_apply_one_one, quatOrigin_fst, quatOrigin_height,
    mul_zero, zero_add, add_zero, norm_zero, zero_pow two_ne_zero, star_zero, star_div₀, star_one,
    Complex.star_def, Complex.conj_ofReal, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg hsqrt_pos.le, div_pow, one_pow, mul_one, Real.sq_sqrt hp.le]
  refine ⟨?_, by field_simp [hp.ne']⟩
  rw [Complex.ofReal_div, Complex.ofReal_one]; field_simp [hsqrt_c]
  rw [← Complex.ofReal_pow, Real.sq_sqrt hp.le, mul_zero, add_zero]

/-- `SL(2, ℂ)` acts transitively on `Metric.PoincareHalfSpace ℂ`. -/
instance instIsPretransitiveSpecialLinearGroup :
    MulAction.IsPretransitive (Matrix.SpecialLinearGroup (Fin 2) ℂ) (PoincareHalfSpace ℂ) :=
  .of_orbit fun p ↦ ⟨borelSL2 p, borelSL2_smul_quatOrigin p⟩

/-- Explicit transitivity witness: for any `p, q ∈ Metric.PoincareHalfSpace ℂ`, some `g ∈ SL(2, ℂ)`
maps `p` to `q`. -/
theorem exists_smul_eq (p q : PoincareHalfSpace ℂ) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, g • p = q := MulAction.exists_smul_eq _ p q

/-- Negating `g ∈ SL(2, ℂ)` leaves its Poincaré action on `Metric.PoincareHalfSpace ℂ` unchanged. -/
@[simp, grind =] theorem neg_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) : (-g) • p = g • p :=
  toQuaternion_injective <| by
    have hJ : quatAutomorphy (-g) p = -quatAutomorphy g p := by
      simp only [quatAutomorphy_def, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, map_neg,
        neg_mul]; abel
    rw [toQuaternion_smul, toQuaternion_smul, hJ, inv_neg, mul_neg]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, map_neg, neg_mul]
    rw [← neg_add, neg_mul, neg_neg]

/-- An element `g ∈ SL(2, ℂ)` fixes the basepoint `quatOrigin = (0, 1)` if and only if its
underlying matrix lies in `SU(2)`. -/
theorem smul_quatOrigin_eq_iff {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} :
    g • quatOrigin = quatOrigin ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [← toQuaternion_inj, ← mul_left_inj' (quatAutomorphy_ne_zero g quatOrigin),
    toQuaternion_smul_mul_quatAutomorphy, toQuaternion_quatOrigin, quatAutomorphy_def,
    toQuaternion_quatOrigin, mul_add, ← mul_assoc, Quaternion.jUnit_mul_ofComplex,
    Quaternion.jUnit_mul_ofComplex, mul_assoc, jUnit_sq, mul_neg, mul_one, ← map_neg,
    add_comm (Quaternion.ofComplex (g 0 0) * _), cayleyDickson_eq_iff,
    Quaternion.mem_specialUnitaryGroup_iff_exists_toComplexMatrix]
  constructor
  · rintro ⟨h01, h00⟩
    have h11 : g 1 1 = star (g 0 0) := by simpa using congrArg star h00.symm
    have h10 : g 1 0 = -star (g 0 1) := by simpa using (congrArg (fun z ↦ -star z) h01).symm
    obtain ⟨q, hq⟩ :=
      (Quaternion.mem_range_toComplexMatrix_iff (M := (g : Matrix (Fin 2) (Fin 2) ℂ))).mpr
        ⟨h11, h10⟩
    refine ⟨q, ?_, hq⟩
    rw [Quaternion.mem_unitary_iff_normSq_eq_one, ← Complex.ofReal_inj, Complex.ofReal_one,
      ← Quaternion.det_toComplexMatrix, hq]; exact g.det_coe
  · rintro ⟨q, -, hq⟩
    obtain ⟨h11, h10⟩ := Quaternion.mem_range_toComplexMatrix_iff.mp ⟨q, hq⟩
    exact ⟨by simpa using congrArg (fun z ↦ -star z) h10.symm,
      by simpa using congrArg star h11.symm⟩

/-- Kernel of the `SL(2, ℂ)` action on `Metric.PoincareHalfSpace ℂ`: an element fixes every point
if and only if it equals `1` or `-1`. -/
theorem forall_smul_eq_self_iff {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} :
    (∀ p : PoincareHalfSpace ℂ, g • p = p) ↔ g = 1 ∨ g = -1 := by
  refine ⟨fun hall ↦ ?_, ?_⟩
  · have hsu := smul_quatOrigin_eq_iff.mp (hall quatOrigin)
    obtain ⟨q, -, hq⟩ := Quaternion.exists_eq_toComplexMatrix_of_mem_specialUnitaryGroup hsu
    obtain ⟨h11, h10⟩ := Quaternion.mem_range_toComplexMatrix_iff.mp ⟨q, hq⟩
    have hden1_ne : ‖g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 ≠ 0 := by
      have hpos := normSq_quatAutomorphy_pos g quatOrigin
      rw [normSq_quatAutomorphy, quatOrigin_fst, quatOrigin_height] at hpos; simpa using hpos.ne'
    have hnorm1 : ‖g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 = 1 := by
      have hh1 := congrArg height (hall quatOrigin)
      simp only [smul_height, quatOrigin_fst, quatOrigin_height, mul_zero, zero_add, one_pow,
        mul_one] at hh1
      exact ((div_eq_one_iff_eq hden1_ne).mp hh1).symm
    let p₂ : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 ((0 : ℂ), (2 : ℝ)), by simp⟩
    have hnorm2 : ‖g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * 4 = 1 := by
      have hh2 := congrArg height (hall p₂)
      have hp2_fst : p₂.1.fst = 0 := rfl; have hp2_h : p₂.height = 2 := rfl
      rw [smul_height, hp2_fst, hp2_h, mul_zero, zero_add] at hh2; norm_num at hh2
      have hden_ne : ‖g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * 4 ≠ 0 := by
        linarith [sq_nonneg ‖g 1 1‖, sq_nonneg ‖g 1 0‖]
      field_simp [hden_ne] at hh2; linarith
    have hc0 : g 1 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hb0 : g 0 1 = 0 := by simpa [hc0] using (congrArg star h10).symm
    have hd_norm : ‖g 1 1‖ ^ 2 = 1 := by simpa [hc0] using hnorm1
    let p₁ : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 ((1 : ℂ), (1 : ℝ)), by simp⟩
    have ha_sq : g 0 0 ^ 2 = 1 := by
      have hf1 := congrArg (fun r : PoincareHalfSpace ℂ ↦ r.1.fst) (hall p₁)
      have hp1_fst : p₁.1.fst = 1 := rfl; have hp1_h : p₁.height = 1 := rfl
      rw [smul_fst, hp1_fst, hp1_h, hc0, hb0] at hf1
      simp only [zero_mul, zero_add, add_zero, mul_one, star_zero, mul_zero, norm_zero,
        zero_pow two_ne_zero] at hf1
      rw [hd_norm, Complex.ofReal_one, div_one, h11, star_star, ← sq] at hf1; exact hf1
    rcases sq_eq_one_iff.mp ha_sq with ha1 | ha_neg1
    · left; have hd1 : g 1 1 = 1 := by simp [h11, ha1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hb0, hc0, hd1]
    · right; have hd_neg1 : g 1 1 = -1 := by simp [h11, ha_neg1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha_neg1, hb0, hc0, hd_neg1]
  · rintro (rfl | rfl) p; · exact one_smul _ p
    rw [neg_smul, one_smul]

/-- Two elements `g₁, g₂ ∈ SL(2, ℂ)` induce the same transformation of
`Metric.PoincareHalfSpace ℂ` if and only if `g₁ = g₂` or `g₁ = -g₂`. -/
theorem forall_smul_eq_iff {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ} :
    (∀ p : PoincareHalfSpace ℂ, g₁ • p = g₂ • p) ↔ g₁ = g₂ ∨ g₁ = -g₂ := by
  have hiff : (∀ p : PoincareHalfSpace ℂ, g₁ • p = g₂ • p) ↔
      ∀ p : PoincareHalfSpace ℂ, (g₂⁻¹ * g₁) • p = p :=
    ⟨fun h p ↦ by rw [mul_smul, h p, inv_smul_smul],
      fun h p ↦ by simpa [mul_smul] using congrArg (g₂ • ·) (h p)⟩
  rw [hiff, forall_smul_eq_self_iff, inv_mul_eq_one, eq_comm (a := g₂), inv_mul_eq_iff_eq_mul,
    mul_neg_one]

/-- Frobenius norm formula for the hyperbolic displacement of `quatOrigin = (0, 1)` under
`g ∈ SL(2, ℂ)`:
`cosh d(g • quatOrigin, quatOrigin) = (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) / 2`. -/
theorem cosh_dist_smul_quatOrigin (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Real.cosh (dist (g • quatOrigin) quatOrigin) =
      (‖g 0 0‖ ^ 2 + ‖g 0 1‖ ^ 2 + ‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2) / 2 := by
  have hdet_re : (g 0 0 * g 1 1 - g 0 1 * g 1 0).re = 1 := by
    simpa using congrArg Complex.re (det_eq_one_entries g)
  have hΔ_pos := normSq_quatAutomorphy_pos g quatOrigin
  have hdiff_mul :
      (toQuaternion (g • quatOrigin) - toQuaternion quatOrigin) * quatAutomorphy g quatOrigin =
        Quaternion.ofComplex (g 0 1 + star (g 1 0)) +
          Quaternion.ofComplex (g 0 0 - star (g 1 1)) * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) := by
    rw [sub_mul, toQuaternion_smul_mul_quatAutomorphy, toQuaternion_quatOrigin, quatAutomorphy_def,
      toQuaternion_quatOrigin, mul_add, ← mul_assoc, Quaternion.jUnit_mul_ofComplex,
      Quaternion.jUnit_mul_ofComplex, mul_assoc, jUnit_sq, mul_neg, mul_one, map_add, map_sub,
      sub_mul]; abel
  have hnorm_mul : ‖toQuaternion (g • quatOrigin) - toQuaternion quatOrigin‖ ^ 2 *
      Quaternion.normSq (quatAutomorphy g quatOrigin) =
        ‖g 0 1 + star (g 1 0)‖ ^ 2 + ‖g 0 0 - star (g 1 1)‖ ^ 2 := by
    have hnsq := congrArg Quaternion.normSq hdiff_mul
    rwa [map_mul, Quaternion.normSq_eq_norm_mul_self, ← sq, normSq_cayleyDickson] at hnsq
  rw [cosh_dist_eq_toQuaternion, smul_height_eq_div_normSq, quatOrigin_height, mul_one]
  have hcancel : 1 + ‖toQuaternion (g • quatOrigin) - toQuaternion quatOrigin‖ ^ 2 /
        (2 * (1 / Quaternion.normSq (quatAutomorphy g quatOrigin))) =
      1 + (‖g 0 1 + star (g 1 0)‖ ^ 2 + ‖g 0 0 - star (g 1 1)‖ ^ 2) / 2 := by
    field_simp [hΔ_pos.ne']; linarith [hnorm_mul]
  rw [hcancel]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  simp only [Complex.sub_re, Complex.mul_re] at hdet_re
  linear_combination -hdet_re

/-- Diagonal element `δ(u) = diag(u, u⁻¹) ∈ SL(2, ℂ)` associated with `u ∈ ℂˣ`. -/
def diagSL2 (u : ℂˣ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![(u : ℂ), ((u⁻¹ : ℂˣ) : ℂ)], by simp⟩

/-- Explicit underlying diagonal matrix of `Metric.PoincareHalfSpace.diagSL2`. -/
theorem coe_diagSL2 (u : ℂˣ) :
    (diagSL2 u : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(u : ℂ), ((u⁻¹ : ℂˣ) : ℂ)] := (rfl)

/-- `(0, 0)`-entry of `diagSL2 u`. -/
@[simp, grind =] theorem diagSL2_apply_zero_zero (u : ℂˣ) : diagSL2 u 0 0 = (u : ℂ) := (rfl)

/-- `(0, 1)`-entry of `diagSL2 u`. -/
@[simp, grind =] theorem diagSL2_apply_zero_one (u : ℂˣ) : diagSL2 u 0 1 = 0 := (rfl)

/-- `(1, 0)`-entry of `diagSL2 u`. -/
@[simp, grind =] theorem diagSL2_apply_one_zero (u : ℂˣ) : diagSL2 u 1 0 = 0 := (rfl)

/-- `(1, 1)`-entry of `diagSL2 u`. -/
@[simp, grind =] theorem diagSL2_apply_one_one (u : ℂˣ) : diagSL2 u 1 1 = ((u⁻¹ : ℂˣ) : ℂ) := (rfl)

/-- `diagSL2` sends `1` to the identity matrix in `SL(2, ℂ)`. -/
@[simp, grind =] theorem diagSL2_one : diagSL2 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `diagSL2` preserves multiplication of units in `ℂˣ`. -/
@[simp, grind =] theorem diagSL2_mul (u v : ℂˣ) : diagSL2 (u * v) = diagSL2 u * diagSL2 v := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Horizontal complex coordinate of `diagSL2 u • p`: `(diagSL2 u • p).1.fst = u ^ 2 * p.1.fst`. -/
theorem diagSL2_smul_fst (u : ℂˣ) (p : PoincareHalfSpace ℂ) :
    (diagSL2 u • p).1.fst = (u : ℂ) ^ 2 * p.1.fst := by
  have hu : (u : ℂ) ≠ 0 := u.ne_zero
  have hconj : (u : ℂ) * star (u : ℂ) = (‖(u : ℂ)‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_pow, Complex.sq_norm]
  rw [smul_fst]
  simp only [diagSL2_apply_zero_zero, diagSL2_apply_zero_one, diagSL2_apply_one_zero,
    diagSL2_apply_one_one, Units.val_inv_eq_inv_val, zero_mul, zero_add, add_zero, star_zero,
    mul_zero, norm_zero, zero_pow two_ne_zero, star_inv₀, norm_inv, inv_pow,
    Complex.ofReal_inv, Complex.ofReal_pow, div_inv_eq_mul, ← hconj]
  field_simp [hu, star_ne_zero.mpr hu]

/-- Vertical height of `diagSL2 u • p`: `(diagSL2 u • p).height = ‖u‖ ^ 2 * p.height`. -/
theorem diagSL2_smul_height (u : ℂˣ) (p : PoincareHalfSpace ℂ) :
    (diagSL2 u • p).height = ‖(u : ℂ)‖ ^ 2 * p.height := by
  have hu : ‖(u : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr u.ne_zero
  rw [smul_height]
  simp only [diagSL2_apply_one_zero, diagSL2_apply_one_one, Units.val_inv_eq_inv_val, zero_mul,
    zero_add, norm_zero, zero_pow two_ne_zero, add_zero, norm_inv, inv_pow]
  field_simp [hu]

/-- Second coordinate of `diagSL2 u • p`: `(diagSL2 u • p).1.snd = ‖u‖ ^ 2 * p.1.snd`. -/
theorem diagSL2_smul_snd (u : ℂˣ) (p : PoincareHalfSpace ℂ) :
    (diagSL2 u • p).1.snd = ‖(u : ℂ)‖ ^ 2 * p.1.snd := by
  rw [← height_def, diagSL2_smul_height, height_def]

/-- Explicit coordinate formula `diagSL2 u • (z, t) = (u ^ 2 * z, ‖u‖ ^ 2 * t)` on
`Metric.PoincareHalfSpace ℂ`. -/
theorem diagSL2_smul_ofSubtype (u : ℂˣ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    diagSL2 u • ofSubtype ⟨WithLp.toLp 2 (z, t), ht⟩ =
      ofSubtype ⟨WithLp.toLp 2 ((u : ℂ) ^ 2 * z, ‖(u : ℂ)‖ ^ 2 * t),
        mul_pos (sq_pos_of_pos (norm_pos_iff.mpr u.ne_zero)) ht⟩ := by
  rw [ext_iff, diagSL2_smul_fst, diagSL2_smul_height]; exact ⟨rfl, rfl⟩

/-- Basepoint displacement of `diagSL2 u`:
`dist (diagSL2 u • quatOrigin) quatOrigin = 2 * |Real.log ‖u‖|`. -/
theorem dist_diagSL2_smul_quatOrigin (u : ℂˣ) :
    dist (diagSL2 u • quatOrigin) quatOrigin = 2 * |Real.log ‖(u : ℂ)‖| := by
  have hu_pos : 0 < ‖(u : ℂ)‖ := norm_pos_iff.mpr u.ne_zero
  let τ : UpperHalfPlane := ⟨⟨0, ‖(u : ℂ)‖ ^ 2⟩, sq_pos_of_pos hu_pos⟩
  have himg : diagSL2 u • quatOrigin = upperHalfPlaneToQuatHalfSpace τ := by
    rw [ext_iff, diagSL2_smul_fst, diagSL2_smul_height]; simp [τ]
  rw [himg, ← upperHalfPlaneToQuatHalfSpace_I, dist_upperHalfPlaneToQuatHalfSpace,
    UpperHalfPlane.dist_of_re_eq (by simp [τ]), Real.dist_eq]
  change |Real.log (‖(u : ℂ)‖ ^ 2) - Real.log 1| = 2 * |Real.log ‖(u : ℂ)‖|
  rw [Real.log_one, sub_zero, Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos zero_lt_two]

/-- Fixed-point criterion for `diagSL2 u`: `diagSL2 u` fixes some point of
`Metric.PoincareHalfSpace ℂ` if and only if `‖u‖ = 1`. -/
theorem exists_diagSL2_smul_eq_self_iff (u : ℂˣ) :
    (∃ p : PoincareHalfSpace ℂ, diagSL2 u • p = p) ↔ ‖(u : ℂ)‖ = 1 := by
  constructor
  · rintro ⟨p, hp⟩
    have hh := congrArg height hp; rw [diagSL2_smul_height] at hh
    have hsq : ‖(u : ℂ)‖ ^ 2 = 1 := mul_right_cancel₀ p.height_pos.ne' (hh.trans (one_mul _).symm)
    nlinarith [norm_nonneg (u : ℂ)]
  · intro hu; refine ⟨quatOrigin, ?_⟩
    rw [ext_iff, diagSL2_smul_fst, diagSL2_smul_height]; simp [hu]

/-- Concrete non-central elliptic witness `diagSL2 i = diag(i, -i)`: not equal to `±1`, fixes
`quatOrigin = (0, 1)`, and moves `(1, 1)` to `(-1, 1) ≠ (1, 1)`. -/
theorem diagSL2_I_elliptic_witness : let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    let p₁ : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 ((1 : ℂ), (1 : ℝ)), by simp⟩
    let p_neg₁ : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 ((-1 : ℂ), (1 : ℝ)), by simp⟩
    diagSL2 uI ≠ 1 ∧ diagSL2 uI ≠ -1 ∧ diagSL2 uI • quatOrigin = quatOrigin ∧
      diagSL2 uI • p₁ = p_neg₁ ∧ p_neg₁ ≠ p₁ := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; have him := congrArg Complex.im (congrArg (fun g ↦ g 0 0) h); norm_num at him
  · intro h; have him := congrArg Complex.im (congrArg (fun g ↦ g 0 0) h); norm_num at him
  · rw [ext_iff, diagSL2_smul_fst, diagSL2_smul_height]; simp
  · rw [ext_iff, diagSL2_smul_fst, diagSL2_smul_height]; simp
  · intro h; have hf : (-1 : ℂ) = 1 := congrArg (fun r : PoincareHalfSpace ℂ ↦ r.1.fst) h
    norm_num at hf

/-- Concrete fixed-point-free loxodromic witness `diagSL2 2 = diag(2, 1/2)`: admits no fixed point
in `Metric.PoincareHalfSpace ℂ` and displaces `quatOrigin = (0, 1)` by `2 * Real.log 2 > 0`. -/
theorem diagSL2_two_loxodromic_witness : let u2 : ℂˣ := Units.mk0 (2 : ℂ) two_ne_zero
    (¬∃ p : PoincareHalfSpace ℂ, diagSL2 u2 • p = p) ∧
      dist (diagSL2 u2 • quatOrigin) quatOrigin = 2 * Real.log 2 ∧ 0 < 2 * Real.log 2 := by
  dsimp only; have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨?_, ?_, by positivity⟩
  · rw [exists_diagSL2_smul_eq_self_iff]; norm_num
  · rw [dist_diagSL2_smul_quatOrigin]; simp [abs_of_pos hlog_pos]

end Metric.PoincareHalfSpace

end
