module

public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Square-and-Cube Section Denominators and Explicit Section Intersections

Given a polynomial Weierstrass model `W : WeierstrassCurve F[X]` over a field `F`, rational
sections of the associated elliptic surface correspond to affine points on the generic fibre
`W.baseChange (RatFunc F)` over the rational function field `RatFunc F`. Writing a rational point
`(x, y)` in normalized reduced form `x = x.num / x.denom` and `y = y.num / y.denom` with monic
denominators in `F[X]`, the Weierstrass equation forces a common monic polynomial `M : F[X]` such
that `x.denom = M ^ 2` and `y.denom = M ^ 3`, yielding a denominator-cleared polynomial identity in
`F[X]`, evenness of finite pole multiplicities `x.denom.rootMultiplicity v`, and—under the
level-`m` degree bounds `W.aᵢ.natDegree ≤ i * m`—evenness of the pole order at infinity
`max x.num.natDegree (x.denom.natDegree + 2 * m) - 2 * m`.

On top of this denominator structure, we define:
- additive point-group transport `PaperLib.WeierstrassCurve.Affine.Point.pointCongr` along
  Weierstrass curve equalities and `PaperLib.WeierstrassCurve.Affine.Point.mapRingEquiv` along
  field isomorphisms `σ : K ≃+* L` (built directly from `WeierstrassCurve.Affine.Point.mapAlong`);
- the naive non-negative zero-section intersection number
  `PaperLib.WeierstrassCurve.naiveZeroIntersection`, the geometric zero-section intersection
  `PaperLib.WeierstrassCurve.sectionZeroIntersection` (taking value `-m` on the zero section), and
  the translation-invariant pairwise section intersection
  `PaperLib.WeierstrassCurve.sectionIntersection`;
- vanishing of `PaperLib.WeierstrassCurve.naiveZeroIntersection` on polynomial sections of
  `x`-degree at most `2 * m`, the finite-plus-infinite pole decomposition when `x.denom` splits into
  linear factors, and the closed-form degree formula for differences of polynomial sections in
  characteristic-`≠ 2` normal form, together with concrete evaluation witnesses on a smooth rational
  elliptic surface over `ℚ`.

## Main definitions

- `PaperLib.WeierstrassCurve.Affine.Point.pointCongr`,
  `PaperLib.WeierstrassCurve.Affine.Point.mapRingEquiv`: additive equivalences of affine point
  groups induced by curve equalities and field isomorphisms.
- `PaperLib.WeierstrassCurve.naiveZeroIntersection`,
  `PaperLib.WeierstrassCurve.sectionZeroIntersection`,
  `PaperLib.WeierstrassCurve.sectionIntersection`: naive and geometric section intersection numbers
  on `(W.baseChange (RatFunc F)).toAffine.Point`.

## Main results

- `PaperLib.WeierstrassCurve.exists_monic_denom_sq_and_cube`,
  `PaperLib.WeierstrassCurve.denom_sq_eq_denom_cube_of_equation`,
  `PaperLib.WeierstrassCurve.cleared_equation_of_monic_denom`: monic square-and-cube reduced
  denominators and exact cleared Weierstrass equation in `F[X]`.
- `PaperLib.WeierstrassCurve.even_natDegree_denom_x`,
  `PaperLib.WeierstrassCurve.even_rootMultiplicity_denom_x`,
  `PaperLib.WeierstrassCurve.eval_denom_y_eq_zero_iff`,
  `PaperLib.WeierstrassCurve.even_pole_order_at_infty_of_natDegree_le`: finite and infinite
  pole-order parity of rational sections.
- `PaperLib.WeierstrassCurve.naiveZeroIntersection_some_algebraMap_of_le`,
  `PaperLib.WeierstrassCurve.naiveZeroIntersection_eq_sum_roots_add_infty_of_natDegree_le`,
  `PaperLib.WeierstrassCurve.sectionIntersection_comm`,
  `PaperLib.WeierstrassCurve.naiveZeroIntersection_sub_of_polynomial`,
  `PaperLib.WeierstrassCurve.exists_naiveZeroIntersection_eq_zero_and_pos`: closed-form intersection
  identities, symmetry, polynomial subtraction formula, and non-vacuity witnesses over `ℚ`.

## References

- W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, *Compact Complex Surfaces*,
  Springer-Verlag, Berlin, 2004, DOI: `10.1007/978-3-642-57739-0`.
- D. A. Cox, S. Zucker, *Intersection numbers of sections of elliptic surfaces*, Invent. Math. 53
  (1979), 1–44, DOI: `10.1007/bf01403189`.
- K. Oguiso, T. Shioda, *The Mordell-Weil Lattice of a Rational Elliptic Surface*, Comment. Math.
  Univ. St. Pauli 40 (1991), 83–99.
- T. Shioda, *On the Mordell-Weil Lattices*, Comment. Math. Univ. St. Pauli 39 (1990), 211–240.
- J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Springer, 1994,
  DOI: `10.1007/978-1-4612-0851-8`.
-/

public section

namespace PaperLib.WeierstrassCurve.Affine.Point

open _root_.WeierstrassCurve
open _root_.WeierstrassCurve.Affine.Point

section PointCongr

variable {K : Type*} [Field K] [DecidableEq K]

/-- Canonical additive isomorphism between the affine point groups of equal Weierstrass curves. -/
@[expose]
def pointCongr {W₁ W₂ : _root_.WeierstrassCurve K} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  AddEquiv.cast (M := fun V : _root_.WeierstrassCurve K ↦ V.toAffine.Point) h

/-- Definitional unfolding of `pointCongr h` as `AddEquiv.cast`. -/
lemma pointCongr_def {W₁ W₂ : _root_.WeierstrassCurve K} (h : W₁ = W₂) :
    pointCongr h =
      AddEquiv.cast (M := fun V : _root_.WeierstrassCurve K ↦ V.toAffine.Point) h :=
  rfl

/-- `pointCongr` along `rfl` is the identity additive equivalence. -/
@[simp, grind =]
lemma pointCongr_refl (W : _root_.WeierstrassCurve K) :
    pointCongr (rfl : W = W) = AddEquiv.refl W.toAffine.Point :=
  rfl

/-- The inverse of `pointCongr h` is `pointCongr h.symm`. -/
@[simp, grind =]
lemma pointCongr_symm {W₁ W₂ : _root_.WeierstrassCurve K} (h : W₁ = W₂) :
    (pointCongr h).symm = pointCongr h.symm := by
  subst h
  rfl

/-- Composing `pointCongr` along two equalities gives `pointCongr` of their composition. -/
@[simp, grind =]
lemma pointCongr_trans {W₁ W₂ W₃ : _root_.WeierstrassCurve K} (h₁₂ : W₁ = W₂) (h₂₃ : W₂ = W₃) :
    (pointCongr h₁₂).trans (pointCongr h₂₃) = pointCongr (h₁₂.trans h₂₃) := by
  subst h₁₂ h₂₃
  rfl

/-- `pointCongr h` maps the point at infinity `0` to `0`. -/
@[simp, grind =]
lemma pointCongr_zero {W₁ W₂ : _root_.WeierstrassCurve K} (h : W₁ = W₂) :
    pointCongr h 0 = 0 := by
  subst h
  rfl

/-- `pointCongr hw` preserves coordinates of affine points `.some x y h`. -/
@[simp, grind =]
lemma pointCongr_some {W₁ W₂ : _root_.WeierstrassCurve K} (hw : W₁ = W₂) {x y : K}
    (h : W₁.toAffine.Nonsingular x y) :
    pointCongr hw (.some x y h) = .some x y (hw ▸ h) := by
  subst hw
  rfl

/-- `pointCongr h` preserves the projective `x`-coordinate representative `xRep`. -/
@[simp, grind =]
lemma xRep_pointCongr {W₁ W₂ : _root_.WeierstrassCurve K} (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    (pointCongr h P).xRep = P.xRep := by
  subst h
  rfl

end PointCongr

section MapRingEquiv

section Pair

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]

/-- Additive group isomorphism `W(K) ≃+ (W.map σ)(L)` on affine point groups induced by a field
isomorphism `σ : K ≃+* L`. -/
noncomputable def mapRingEquiv {W : _root_.WeierstrassCurve K} (σ : K ≃+* L) :
    W.toAffine.Point ≃+ (W.map (σ : K →+* L)).toAffine.Point where
  toFun := mapAlong (σ : K →+* L) (σ : K →+* L).injective
  invFun P := pointCongr
    (by
      rw [_root_.WeierstrassCurve.map_map]
      convert W.map_id
      ext x
      exact σ.symm_apply_apply x)
    (mapAlong (σ.symm : L →+* K) (σ.symm : L →+* K).injective P)
  left_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · dsimp only
      rw [← zero_def, mapAlong_zero, mapAlong_zero, pointCongr_zero]
    · dsimp only
      rw [mapAlong_some, mapAlong_some, pointCongr_some]
      simp
  right_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · dsimp only
      rw [← zero_def, mapAlong_zero, pointCongr_zero, mapAlong_zero]
    · dsimp only
      rw [mapAlong_some, pointCongr_some, mapAlong_some]
      simp
  map_add' := mapAlong_add (σ : K →+* L) (σ : K →+* L).injective

/-- Definitional unfolding of `mapRingEquiv σ P` via `mapAlong`. -/
lemma mapRingEquiv_def {W : _root_.WeierstrassCurve K} (σ : K ≃+* L) (P : W.toAffine.Point) :
    mapRingEquiv σ P = P.mapAlong (σ : K →+* L) (σ : K →+* L).injective := by
  rfl

/-- `mapRingEquiv σ` maps the point at infinity `0` to `0`. -/
@[simp, grind =]
lemma mapRingEquiv_zero {W : _root_.WeierstrassCurve K} (σ : K ≃+* L) :
    mapRingEquiv (W := W) σ 0 = 0 :=
  _root_.map_zero (mapRingEquiv σ)

/-- `mapRingEquiv σ` applies `σ` to the coordinates of an affine point. -/
@[simp, grind =]
lemma mapRingEquiv_some {W : _root_.WeierstrassCurve K} (σ : K ≃+* L) {x y : K}
    (h : W.toAffine.Nonsingular x y) :
    mapRingEquiv σ (.some x y h) =
      .some (σ x) (σ y) ((W.toAffine.map_nonsingular (σ : K →+* L).injective x y).mpr h) :=
  mapAlong_some (σ : K →+* L) (σ : K →+* L).injective h

/-- `(mapRingEquiv σ).symm` maps the point at infinity `0` to `0`. -/
@[simp, grind =]
lemma mapRingEquiv_symm_zero {W : _root_.WeierstrassCurve K} (σ : K ≃+* L) :
    (mapRingEquiv (W := W) σ).symm 0 = 0 :=
  _root_.map_zero (mapRingEquiv σ).symm

/-- `(mapRingEquiv σ).symm` applies `σ.symm` to the coordinates of an affine point. -/
@[simp, grind =]
lemma mapRingEquiv_symm_some {W : _root_.WeierstrassCurve K} (σ : K ≃+* L) {x y : L}
    (h : (W.map (σ : K →+* L)).toAffine.Nonsingular x y) :
    (mapRingEquiv σ).symm (.some x y h) =
      .some (σ.symm x) (σ.symm y)
        ((W.toAffine.map_nonsingular (f := (σ : K →+* L)) (σ : K →+* L).injective
          (σ.symm x) (σ.symm y)).mp (by simpa using h)) := by
  change pointCongr
    (by
      rw [_root_.WeierstrassCurve.map_map]
      convert W.map_id
      ext t
      exact σ.symm_apply_apply t)
    (mapAlong (σ.symm : L →+* K) (σ.symm : L →+* K).injective (.some x y h)) = _
  rw [mapAlong_some, pointCongr_some]
  rfl

end Pair

section Refl

variable {K : Type*} [Field K] [DecidableEq K]

/-- `mapRingEquiv` along `RingEquiv.refl K` is the identity additive equivalence. -/
@[simp, grind =]
lemma mapRingEquiv_refl (W : _root_.WeierstrassCurve K) :
    mapRingEquiv (W := W) (RingEquiv.refl K) = AddEquiv.refl W.toAffine.Point := by
  ext P
  exact mapAlong_id P

end Refl

section Trans

variable {K L M : Type*} [Field K] [Field L] [Field M]
  [DecidableEq K] [DecidableEq L] [DecidableEq M]

/-- Transport of affine points along a composite field isomorphism is the composite of the point
transports. -/
theorem mapRingEquiv_trans {W : _root_.WeierstrassCurve K} (σ : K ≃+* L) (τ : L ≃+* M) :
    mapRingEquiv (W := W) (σ.trans τ) = (mapRingEquiv σ).trans (mapRingEquiv τ) := by
  ext P
  exact (mapAlong_mapAlong (σ : K →+* L) (σ : K →+* L).injective
    (τ : L →+* M) (τ : L →+* M).injective P).symm

end Trans

end MapRingEquiv

end PaperLib.WeierstrassCurve.Affine.Point

namespace PaperLib.WeierstrassCurve

open Polynomial
open _root_.WeierstrassCurve

section SquareCubeDenominators

variable {F : Type*} [Field F]

private lemma equation_baseChange_ratFunc_iff {W : WeierstrassCurve F[X]} {x y : RatFunc F} :
    (W.baseChange (RatFunc F)).toAffine.Equation x y ↔
      y ^ 2 + algebraMap F[X] (RatFunc F) W.a₁ * x * y +
          algebraMap F[X] (RatFunc F) W.a₃ * y =
        x ^ 3 + algebraMap F[X] (RatFunc F) W.a₂ * x ^ 2 +
          algebraMap F[X] (RatFunc F) W.a₄ * x + algebraMap F[X] (RatFunc F) W.a₆ := by
  rw [Affine.equation_iff]
  simp [WeierstrassCurve.baseChange]

/-- Every solution `(x, y)` in `RatFunc F` to the affine Weierstrass equation of the generic fibre
`W.baseChange (RatFunc F)` of `W : WeierstrassCurve F[X]` has monic reduced denominators of the
form `x.denom = M ^ 2` and `y.denom = M ^ 3` for a monic polynomial `M : F[X]`. -/
theorem exists_monic_denom_sq_and_cube {W : WeierstrassCurve F[X]} {x y : RatFunc F}
    (heq : (W.baseChange (RatFunc F)).toAffine.Equation x y) :
    ∃ M : F[X], M.Monic ∧ x.denom = M ^ 2 ∧ y.denom = M ^ 3 := by
  set px := x.num
  set qx := x.denom
  set py := y.num
  set qy := y.denom
  have hqx_mon : qx.Monic := x.monic_denom
  have hqy_mon : qy.Monic := y.monic_denom
  have hqx0 : qx ≠ 0 := x.denom_ne_zero
  have hqy0 : qy ≠ 0 := y.denom_ne_zero
  have hcop_x : IsCoprime px qx := x.isCoprime_num_denom
  have hcop_y : IsCoprime py qy := y.isCoprime_num_denom
  have heq_rf := equation_baseChange_ratFunc_iff.mp heq
  have hqx_rf : algebraMap F[X] (RatFunc F) qx ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hqx0
  have hqy_rf : algebraMap F[X] (RatFunc F) qy ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hqy0
  have hcleared :
      py ^ 2 * qx ^ 3 + W.a₁ * px * py * qx ^ 2 * qy + W.a₃ * py * qx ^ 3 * qy =
        px ^ 3 * qy ^ 2 + W.a₂ * px ^ 2 * qx * qy ^ 2 +
          W.a₄ * px * qx ^ 2 * qy ^ 2 + W.a₆ * qx ^ 3 * qy ^ 2 := by
    apply RatFunc.algebraMap_injective F
    simp only [map_add, map_mul, map_pow]
    have hx_div : x = algebraMap F[X] (RatFunc F) px / algebraMap F[X] (RatFunc F) qx :=
      (RatFunc.num_div_denom x).symm
    have hy_div : y = algebraMap F[X] (RatFunc F) py / algebraMap F[X] (RatFunc F) qy :=
      (RatFunc.num_div_denom y).symm
    rw [hx_div, hy_div] at heq_rf
    field_simp [hqx_rf, hqy_rf] at heq_rf ⊢
    linear_combination heq_rf
  have hcop_qx_cubic :
      IsCoprime qx (px ^ 3 + qx * (W.a₂ * px ^ 2 + W.a₄ * px * qx + W.a₆ * qx ^ 2)) := by
    simpa [mul_comm qx] using
      hcop_x.symm.pow_right.add_mul_right_right (W.a₂ * px ^ 2 + W.a₄ * px * qx + W.a₆ * qx ^ 2)
  have hdvd_sq : qx ^ 2 ∣ qy ^ 2 := by
    refine hcop_qx_cubic.pow_left.dvd_of_dvd_mul_left ?_
    exact ⟨py ^ 2 * qx + W.a₁ * px * py * qy + W.a₃ * py * qx * qy, by linear_combination -hcleared⟩
  rcases hdvd_sq with ⟨K, hK⟩
  set r : RatFunc F := algebraMap F[X] (RatFunc F) qy / algebraMap F[X] (RatFunc F) qx
  have hr_den_one : r.denom = 1 := by
    have hr_sq : r ^ 2 = algebraMap F[X] (RatFunc F) K := by
      dsimp only [r]
      rw [div_pow, ← map_pow, hK, map_mul, map_pow,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hqx_rf)]
    have hr_div :
        (algebraMap F[X] (RatFunc F) r.num / algebraMap F[X] (RatFunc F) r.denom) ^ 2 =
          algebraMap F[X] (RatFunc F) K := by
      rwa [RatFunc.num_div_denom]
    have hr_den_rf : algebraMap F[X] (RatFunc F) r.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr r.denom_ne_zero
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hr_den_rf), ← map_pow, ← map_pow, ← map_mul] at hr_div
    have hnum_sq : r.num ^ 2 = K * r.denom ^ 2 := RatFunc.algebraMap_injective F hr_div
    have hdvd_one : r.denom ∣ 1 := by
      have hdvd_num : r.denom ∣ r.num ^ 2 := ⟨K * r.denom, by linear_combination hnum_sq⟩
      exact (r.isCoprime_num_denom.symm.pow_right).dvd_of_dvd_mul_left (by simpa using hdvd_num)
    exact eq_of_monic_of_associated r.monic_denom monic_one
      (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hdvd_one))
  set M := r.num
  have hqy_eq : qy = M * qx := by
    have hr_eq :
        algebraMap F[X] (RatFunc F) M =
          algebraMap F[X] (RatFunc F) qy / algebraMap F[X] (RatFunc F) qx := by
      have h := RatFunc.num_div_denom r
      rwa [hr_den_one, map_one, div_one] at h
    rw [eq_div_iff hqx_rf, ← map_mul] at hr_eq
    exact (RatFunc.algebraMap_injective F hr_eq).symm
  have hM_mon : M.Monic := by
    rw [Monic.def] at hqx_mon hqy_mon ⊢
    have hlc := leadingCoeff_mul M qx
    rw [← hqy_eq, hqy_mon, hqx_mon, mul_one] at hlc
    exact hlc.symm
  have hcancel :
      qx * (py ^ 2 + M * (W.a₁ * px * py + W.a₃ * py * qx)) =
        M ^ 2 * (px ^ 3 + qx * (W.a₂ * px ^ 2 + W.a₄ * px * qx + W.a₆ * qx ^ 2)) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hqx0)
    rw [hqy_eq] at hcleared
    linear_combination hcleared
  have hM2_dvd_qx : M ^ 2 ∣ qx := by
    have hcop_py_M : IsCoprime M py := by
      rw [hqy_eq] at hcop_y
      exact hcop_y.symm.of_mul_left_left
    have hcop_M2 : IsCoprime (M ^ 2) (py ^ 2 + M * (W.a₁ * px * py + W.a₃ * py * qx)) := by
      simpa [mul_comm M] using
        (hcop_py_M.pow_right.add_mul_right_right (W.a₁ * px * py + W.a₃ * py * qx)).pow_left
    exact hcop_M2.dvd_of_dvd_mul_right ⟨_, hcancel⟩
  have hqx_dvd_M2 : qx ∣ M ^ 2 :=
    hcop_qx_cubic.dvd_of_dvd_mul_left ⟨_, by rw [mul_comm, ← hcancel]⟩
  have hqx_eq : qx = M ^ 2 :=
    eq_of_monic_of_associated hqx_mon (hM_mon.pow 2) (associated_of_dvd_dvd hqx_dvd_M2 hM2_dvd_qx)
  refine ⟨M, hM_mon, hqx_eq, ?_⟩
  rw [hqy_eq, hqx_eq]
  ring

/-- For any rational solution `(x, y)` on `W.baseChange (RatFunc F)`, the reduced denominators
satisfy `y.denom ^ 2 = x.denom ^ 3`. -/
theorem denom_sq_eq_denom_cube_of_equation {W : WeierstrassCurve F[X]} {x y : RatFunc F}
    (heq : (W.baseChange (RatFunc F)).toAffine.Equation x y) :
    y.denom ^ 2 = x.denom ^ 3 := by
  rcases exists_monic_denom_sq_and_cube heq with ⟨M, _, hx, hy⟩
  rw [hx, hy]
  ring

/-- Denominator-cleared polynomial Weierstrass equation in `F[X]` for a rational solution `(x, y)`
on `W.baseChange (RatFunc F)` with `x.denom = M ^ 2` and `y.denom = M ^ 3`. -/
theorem cleared_equation_of_monic_denom {W : WeierstrassCurve F[X]} {x y : RatFunc F} {M : F[X]}
    (heq : (W.baseChange (RatFunc F)).toAffine.Equation x y) (hM0 : M ≠ 0)
    (hx : x.denom = M ^ 2) (hy : y.denom = M ^ 3) :
    y.num ^ 2 + W.a₁ * x.num * y.num * M + W.a₃ * y.num * M ^ 3 =
      x.num ^ 3 + W.a₂ * x.num ^ 2 * M ^ 2 + W.a₄ * x.num * M ^ 4 + W.a₆ * M ^ 6 := by
  have heq_rf := equation_baseChange_ratFunc_iff.mp heq
  have hx_div : x = algebraMap F[X] (RatFunc F) x.num / algebraMap F[X] (RatFunc F) (M ^ 2) := by
    rw [← hx]
    exact (RatFunc.num_div_denom x).symm
  have hy_div : y = algebraMap F[X] (RatFunc F) y.num / algebraMap F[X] (RatFunc F) (M ^ 3) := by
    rw [← hy]
    exact (RatFunc.num_div_denom y).symm
  have hM_rf : algebraMap F[X] (RatFunc F) M ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hM0
  apply RatFunc.algebraMap_injective F
  simp only [map_add, map_mul, map_pow]
  rw [hx_div, hy_div, map_pow, map_pow] at heq_rf
  field_simp [hM_rf] at heq_rf ⊢
  linear_combination heq_rf

/-- The polynomial degree of `x.denom` is even for every rational solution `(x, y)` on
`W.baseChange (RatFunc F)`. -/
theorem even_natDegree_denom_x {W : WeierstrassCurve F[X]} {x y : RatFunc F}
    (heq : (W.baseChange (RatFunc F)).toAffine.Equation x y) :
    Even x.denom.natDegree := by
  rcases exists_monic_denom_sq_and_cube heq with ⟨M, hM, hx, _⟩
  rw [hx, hM.natDegree_pow]
  exact ⟨M.natDegree, by omega⟩

/-- At every finite place `v : F`, the root multiplicity of `x.denom` at `v` is even for any
rational solution `(x, y)` on `W.baseChange (RatFunc F)`. -/
theorem even_rootMultiplicity_denom_x {W : WeierstrassCurve F[X]} {x y : RatFunc F}
    (heq : (W.baseChange (RatFunc F)).toAffine.Equation x y) (v : F) :
    Even (x.denom.rootMultiplicity v) := by
  rcases exists_monic_denom_sq_and_cube heq with ⟨M, hM, hx, _⟩
  rw [hx, sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hM.ne_zero hM.ne_zero)]
  exact ⟨M.rootMultiplicity v, rfl⟩

/-- For any rational solution `(x, y)` on `W.baseChange (RatFunc F)`, `y.denom` vanishes at `v : F`
if and only if `x.denom` vanishes at `v`. -/
lemma eval_denom_y_eq_zero_iff {W : WeierstrassCurve F[X]} {x y : RatFunc F}
    (heq : (W.baseChange (RatFunc F)).toAffine.Equation x y) (v : F) :
    y.denom.eval v = 0 ↔ x.denom.eval v = 0 := by
  rcases exists_monic_denom_sq_and_cube heq with ⟨M, _, hx, hy⟩
  rw [hx, hy, eval_pow, eval_pow, pow_eq_zero_iff (by decide), pow_eq_zero_iff (by decide)]

/-- Under the level-`m` infinity degree bounds `W.aᵢ.natDegree ≤ i * m`, the pole order of `x` at
infinity relative to `s ^ (-2 * m)` is even:
`Even (max x.num.natDegree (x.denom.natDegree + 2 * m) - 2 * m)`. -/
theorem even_pole_order_at_infty_of_natDegree_le {W : WeierstrassCurve F[X]} {m : ℕ}
    (ha₁ : W.a₁.natDegree ≤ m) (ha₂ : W.a₂.natDegree ≤ 2 * m)
    (ha₃ : W.a₃.natDegree ≤ 3 * m) (ha₄ : W.a₄.natDegree ≤ 4 * m)
    (ha₆ : W.a₆.natDegree ≤ 6 * m) {x y : RatFunc F}
    (heq : (W.baseChange (RatFunc F)).toAffine.Equation x y) :
    Even (max x.num.natDegree (x.denom.natDegree + 2 * m) - 2 * m) := by
  rcases exists_monic_denom_sq_and_cube heq with ⟨M, hM, hx, hy⟩
  have hdeg_qx : x.denom.natDegree = 2 * M.natDegree := by rw [hx, hM.natDegree_pow]
  by_cases hle : x.num.natDegree ≤ x.denom.natDegree + 2 * m
  · rw [max_eq_right hle, hdeg_qx]
    exact ⟨M.natDegree, by omega⟩
  · push Not at hle
    rw [max_eq_left hle.le]
    have hx0 : x.num ≠ 0 := fun h0 ↦ by simp [h0] at hle
    have hcl := cleared_equation_of_monic_denom heq hM.ne_zero hx hy
    have hM_pow : ∀ k : ℕ, (M ^ k).natDegree = k * M.natDegree := fun k ↦ hM.natDegree_pow k
    set dx := x.num.natDegree
    set dy := y.num.natDegree
    set dM := M.natDegree
    have hdx_gt : 2 * dM + 2 * m < dx := by omega
    have hpx2 : (x.num ^ 2).natDegree ≤ 2 * dx := natDegree_pow_le
    have hr2 : (W.a₂ * x.num ^ 2 * M ^ 2).natDegree < 3 * dx :=
      natDegree_mul_le.trans_lt (by
        have := @natDegree_mul_le _ _ W.a₂ (x.num ^ 2)
        rw [hM_pow 2]
        omega)
    have hr4 : (W.a₄ * x.num * M ^ 4).natDegree < 3 * dx :=
      natDegree_mul_le.trans_lt (by
        have := @natDegree_mul_le _ _ W.a₄ x.num
        rw [hM_pow 4]
        omega)
    have hr6 : (W.a₆ * M ^ 6).natDegree < 3 * dx :=
      natDegree_mul_le.trans_lt (by
        rw [hM_pow 6]
        omega)
    have hrhs_deg :
        (x.num ^ 3 + W.a₂ * x.num ^ 2 * M ^ 2 + W.a₄ * x.num * M ^ 4 + W.a₆ * M ^ 6).natDegree =
          3 * dx := by
      have hpx3 : (x.num ^ 3).natDegree = 3 * dx := natDegree_pow' (by simp [hx0])
      have hrest :
          (W.a₂ * x.num ^ 2 * M ^ 2 + W.a₄ * x.num * M ^ 4 + W.a₆ * M ^ 6).natDegree <
            (x.num ^ 3).natDegree :=
        hpx3 ▸ (natDegree_add_le _ _).trans_lt
          (max_lt ((natDegree_add_le _ _).trans_lt (max_lt hr2 hr4)) hr6)
      rw [show x.num ^ 3 + W.a₂ * x.num ^ 2 * M ^ 2 + W.a₄ * x.num * M ^ 4 + W.a₆ * M ^ 6 =
          x.num ^ 3 + (W.a₂ * x.num ^ 2 * M ^ 2 + W.a₄ * x.num * M ^ 4 + W.a₆ * M ^ 6) by ring,
        natDegree_add_eq_left_of_natDegree_lt hrest, hpx3]
    have hl1 : (W.a₁ * x.num * y.num * M).natDegree ≤ m + dx + dy + dM :=
      natDegree_mul_le.trans (by
        have := @natDegree_mul_le _ _ (W.a₁ * x.num) y.num
        have := @natDegree_mul_le _ _ W.a₁ x.num
        omega)
    have hl3 : (W.a₃ * y.num * M ^ 3).natDegree ≤ 3 * m + dy + 3 * dM :=
      natDegree_mul_le.trans (by
        have := @natDegree_mul_le _ _ W.a₃ y.num
        rw [hM_pow 3]
        omega)
    have hpy0 : y.num ≠ 0 := by
      intro hy0
      have hlhs0 :
          (y.num ^ 2 + W.a₁ * x.num * y.num * M + W.a₃ * y.num * M ^ 3).natDegree = 0 := by
        simp [hy0]
      rw [hcl, hrhs_deg] at hlhs0
      omega
    have hpy2 : (y.num ^ 2).natDegree = 2 * dy := natDegree_pow' (by simp [hpy0])
    have h2dy_eq_3dx : 2 * dy = 3 * dx := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlhs_lt :
            (y.num ^ 2 + W.a₁ * x.num * y.num * M + W.a₃ * y.num * M ^ 3).natDegree <
              3 * dx := by
          refine (natDegree_add_le _ _).trans_lt (max_lt
            ((natDegree_add_le _ _).trans_lt (max_lt (by omega) ?_)) ?_) <;> omega
        rw [hcl, hrhs_deg] at hlhs_lt
        exact lt_irrefl _ hlhs_lt
      · have hl_rest :
            (W.a₁ * x.num * y.num * M + W.a₃ * y.num * M ^ 3).natDegree <
              (y.num ^ 2).natDegree := by
          rw [hpy2]
          exact (natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))
        have hassoc :
            y.num ^ 2 + W.a₁ * x.num * y.num * M + W.a₃ * y.num * M ^ 3 =
              y.num ^ 2 + (W.a₁ * x.num * y.num * M + W.a₃ * y.num * M ^ 3) := by ring
        have hlhs_deg :
            (y.num ^ 2 + W.a₁ * x.num * y.num * M + W.a₃ * y.num * M ^ 3).natDegree =
              2 * dy := by
          rw [hassoc, natDegree_add_eq_left_of_natDegree_lt hl_rest, hpy2]
        rw [hcl, hrhs_deg] at hlhs_deg
        omega
    exact ⟨dy - dx - m, by omega⟩

end SquareCubeDenominators

section SectionIntersections

variable {F : Type*} [Field F]

/-- Naive non-negative intersection number `(P̄ · Ō)_naive : ℕ` of a rational section
`P : (W.baseChange (RatFunc F)).toAffine.Point` with the zero section at level `m : ℕ`, taking the
value `0` on `P = 0`. -/
@[expose]
noncomputable def naiveZeroIntersection (W : _root_.WeierstrassCurve F[X]) (m : ℕ) :
    (W.baseChange (RatFunc F)).toAffine.Point → ℕ
  | 0 => 0
  | .some x _ _ => (max x.num.natDegree (x.denom.natDegree + 2 * m) - 2 * m) / 2

/-- Definitional unfolding of `naiveZeroIntersection W m P`. -/
lemma naiveZeroIntersection_def (W : _root_.WeierstrassCurve F[X]) (m : ℕ)
    (P : (W.baseChange (RatFunc F)).toAffine.Point) :
    naiveZeroIntersection W m P = match P with
      | 0 => 0
      | .some x _ _ => (max x.num.natDegree (x.denom.natDegree + 2 * m) - 2 * m) / 2 :=
  rfl

/-- The naive zero-section intersection of the zero section is `0`. -/
@[simp, grind =]
lemma naiveZeroIntersection_zero (W : _root_.WeierstrassCurve F[X]) (m : ℕ) :
    naiveZeroIntersection W m 0 = 0 :=
  rfl

/-- Closed form of `naiveZeroIntersection W m` on an affine section `.some x y h`. -/
@[simp, grind =]
lemma naiveZeroIntersection_some {W : _root_.WeierstrassCurve F[X]} (m : ℕ) {x y : RatFunc F}
    (h : (W.baseChange (RatFunc F)).toAffine.Nonsingular x y) :
    naiveZeroIntersection W m (.some x y h) =
      (max x.num.natDegree (x.denom.natDegree + 2 * m) - 2 * m) / 2 :=
  rfl

/-- Negating a section preserves `naiveZeroIntersection W m`. -/
@[simp, grind =]
lemma naiveZeroIntersection_neg (W : _root_.WeierstrassCurve F[X]) (m : ℕ)
    (P : (W.baseChange (RatFunc F)).toAffine.Point) :
    naiveZeroIntersection W m (-P) = naiveZeroIntersection W m P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp [Affine.Point.neg_some]

/-- Whenever `P = .some x y h` has polynomial `x`-coordinate `u : F[X]` of degree at most `2 * m`
(including `u = 0`), `naiveZeroIntersection W m P = 0`. -/
@[grind =]
theorem naiveZeroIntersection_some_algebraMap_of_le {W : _root_.WeierstrassCurve F[X]} {m : ℕ}
    {u : F[X]} {y : RatFunc F}
    (h : (W.baseChange (RatFunc F)).toAffine.Nonsingular (algebraMap F[X] (RatFunc F) u) y)
    (hu : u.natDegree ≤ 2 * m) :
    naiveZeroIntersection W m (.some (algebraMap F[X] (RatFunc F) u) y h) = 0 := by
  simp only [naiveZeroIntersection_some, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    natDegree_one, zero_add]
  omega

/-- Finite-plus-infinite pole decomposition of `naiveZeroIntersection`: under the level-`m` degree
bounds `W.aᵢ.natDegree ≤ i * m`, when `x.denom` splits into linear factors in `F[X]`,
`naiveZeroIntersection W m (.some x y h)` equals the sum of half-multiplicities at finite poles
plus `(max x.num.natDegree (x.denom.natDegree + 2 * m) - (x.denom.natDegree + 2 * m)) / 2`. -/
theorem naiveZeroIntersection_eq_sum_roots_add_infty_of_natDegree_le [DecidableEq F]
    {W : _root_.WeierstrassCurve F[X]} {m : ℕ}
    (ha₁ : W.a₁.natDegree ≤ m) (ha₂ : W.a₂.natDegree ≤ 2 * m)
    (ha₃ : W.a₃.natDegree ≤ 3 * m) (ha₄ : W.a₄.natDegree ≤ 4 * m)
    (ha₆ : W.a₆.natDegree ≤ 6 * m) {x y : RatFunc F}
    (h : (W.baseChange (RatFunc F)).toAffine.Nonsingular x y) (hsplits : x.denom.Splits) :
    naiveZeroIntersection W m (.some x y h) =
      (∑ v ∈ x.denom.roots.toFinset, x.denom.rootMultiplicity v / 2) +
        (max x.num.natDegree (x.denom.natDegree + 2 * m) -
          (x.denom.natDegree + 2 * m)) / 2 := by
  rcases exists_monic_denom_sq_and_cube h.1 with ⟨M, hM, hx, _⟩
  have hsplits_M : M.Splits := by
    have hsq : (M * M).Splits := by rwa [← sq, ← hx]
    exact Polynomial.Splits.of_dvd hsq (mul_ne_zero hM.ne_zero hM.ne_zero) (dvd_mul_right M M)
  have hroots_eq : x.denom.roots.toFinset = M.roots.toFinset := by
    ext v
    simp [hx, sq, Polynomial.mem_roots (mul_ne_zero hM.ne_zero hM.ne_zero),
      Polynomial.mem_roots hM.ne_zero]
  have hfin_sum :
      (∑ v ∈ x.denom.roots.toFinset, x.denom.rootMultiplicity v / 2) = M.natDegree := by
    rw [hroots_eq, Finset.sum_congr rfl fun v _ ↦ show x.denom.rootMultiplicity v / 2 =
      M.roots.count v by
        rw [hx, sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hM.ne_zero hM.ne_zero),
          Polynomial.count_roots]
        omega,
      Multiset.toFinset_sum_count_eq, hsplits_M.natDegree_eq_card_roots]
  have hdeg_qx : x.denom.natDegree = 2 * M.natDegree := by rw [hx, hM.natDegree_pow]
  rcases even_pole_order_at_infty_of_natDegree_le ha₁ ha₂ ha₃ ha₄ ha₆ h.1 with ⟨k, hk⟩
  rw [naiveZeroIntersection_some, hfin_sum]
  by_cases hle : x.num.natDegree ≤ x.denom.natDegree + 2 * m
  · rw [max_eq_right hle, hdeg_qx]
    omega
  · omega

/-- Geometric intersection number `(P̄ · Ō) : ℤ` on a minimal elliptic surface of holomorphic Euler
characteristic `χ = m`: equal to `-(m : ℤ)` when `P = 0` (reflecting `Ō² = -χ`) and
`(naiveZeroIntersection W m P : ℤ)` when `P ≠ 0`. -/
@[expose]
noncomputable def sectionZeroIntersection (W : _root_.WeierstrassCurve F[X]) (m : ℕ)
    (P : (W.baseChange (RatFunc F)).toAffine.Point) : ℤ := by
  classical
  exact if P = 0 then -(m : ℤ) else (naiveZeroIntersection W m P : ℤ)

/-- Definitional unfolding of `sectionZeroIntersection W m P`. -/
lemma sectionZeroIntersection_def (W : _root_.WeierstrassCurve F[X]) (m : ℕ)
    (P : (W.baseChange (RatFunc F)).toAffine.Point) :
    sectionZeroIntersection W m P = by
      classical
      exact if P = 0 then -(m : ℤ) else (naiveZeroIntersection W m P : ℤ) :=
  rfl

/-- The geometric self-intersection of the zero section is `-m`. -/
@[simp, grind =]
lemma sectionZeroIntersection_zero (W : _root_.WeierstrassCurve F[X]) (m : ℕ) :
    sectionZeroIntersection W m 0 = -(m : ℤ) := by
  classical
  simp [sectionZeroIntersection_def]

/-- On a nonzero section `P ≠ 0`, `sectionZeroIntersection` equals `naiveZeroIntersection`. -/
@[simp, grind =]
lemma sectionZeroIntersection_of_ne_zero {W : _root_.WeierstrassCurve F[X]} (m : ℕ)
    {P : (W.baseChange (RatFunc F)).toAffine.Point} (hP : P ≠ 0) :
    sectionZeroIntersection W m P = (naiveZeroIntersection W m P : ℤ) := by
  classical
  simp [sectionZeroIntersection_def, hP]

/-- Closed form of `sectionZeroIntersection W m` on an affine section `.some x y h`. -/
@[simp, grind =]
lemma sectionZeroIntersection_some {W : _root_.WeierstrassCurve F[X]} (m : ℕ) {x y : RatFunc F}
    (h : (W.baseChange (RatFunc F)).toAffine.Nonsingular x y) :
    sectionZeroIntersection W m (.some x y h) =
      ((max x.num.natDegree (x.denom.natDegree + 2 * m) - 2 * m) / 2 : ℕ) := by
  rw [sectionZeroIntersection_of_ne_zero m (Affine.Point.some_ne_zero h),
    naiveZeroIntersection_some]

/-- Negating a section preserves `sectionZeroIntersection W m`. -/
@[simp, grind =]
lemma sectionZeroIntersection_neg (W : _root_.WeierstrassCurve F[X]) (m : ℕ)
    (P : (W.baseChange (RatFunc F)).toAffine.Point) :
    sectionZeroIntersection W m (-P) = sectionZeroIntersection W m P := by
  classical
  by_cases hP : P = 0
  · simp [hP]
  · rw [sectionZeroIntersection_of_ne_zero m (neg_ne_zero.mpr hP),
      sectionZeroIntersection_of_ne_zero m hP, naiveZeroIntersection_neg]

/-- Geometric intersection number `(P̄ · Q̄) : ℤ` of two sections
`P Q : (W.baseChange (RatFunc F)).toAffine.Point` at level `m`, defined via translation on the
smooth locus as `sectionZeroIntersection W m (P - Q)`. -/
@[expose]
noncomputable def sectionIntersection (W : _root_.WeierstrassCurve F[X]) (m : ℕ)
    (P Q : (W.baseChange (RatFunc F)).toAffine.Point) : ℤ := by
  classical
  exact sectionZeroIntersection W m (P - Q)

/-- Definitional unfolding of `sectionIntersection W m P Q`. -/
lemma sectionIntersection_def (W : _root_.WeierstrassCurve F[X]) (m : ℕ)
    (P Q : (W.baseChange (RatFunc F)).toAffine.Point) :
    sectionIntersection W m P Q = by
      classical
      exact sectionZeroIntersection W m (P - Q) :=
  rfl

/-- Expresses `sectionIntersection W m P Q` as `sectionZeroIntersection W m (P - Q)`. -/
@[grind =]
lemma sectionIntersection_eq_sub [DecidableEq (RatFunc F)] (W : _root_.WeierstrassCurve F[X])
    (m : ℕ) (P Q : (W.baseChange (RatFunc F)).toAffine.Point) :
    sectionIntersection W m P Q = sectionZeroIntersection W m (P - Q) := by
  rw [sectionIntersection_def]
  have hinst : ‹DecidableEq (RatFunc F)› = Classical.typeDecidableEq (RatFunc F) :=
    Subsingleton.elim _ _
  subst hinst
  rfl

/-- The geometric self-intersection of any section `P` at level `m` is `-m`. -/
@[simp, grind =]
lemma sectionIntersection_self (W : _root_.WeierstrassCurve F[X]) (m : ℕ)
    (P : (W.baseChange (RatFunc F)).toAffine.Point) :
    sectionIntersection W m P P = -(m : ℤ) := by
  classical
  simp [sectionIntersection_eq_sub]

/-- Intersecting `P` with the zero section on the right yields `sectionZeroIntersection`. -/
@[simp, grind =]
lemma sectionIntersection_zero_right (W : _root_.WeierstrassCurve F[X]) (m : ℕ)
    (P : (W.baseChange (RatFunc F)).toAffine.Point) :
    sectionIntersection W m P 0 = sectionZeroIntersection W m P := by
  classical
  simp [sectionIntersection_eq_sub]

/-- Intersecting the zero section on the left with `Q` yields `sectionZeroIntersection`. -/
@[simp, grind =]
lemma sectionIntersection_zero_left (W : _root_.WeierstrassCurve F[X]) (m : ℕ)
    (Q : (W.baseChange (RatFunc F)).toAffine.Point) :
    sectionIntersection W m 0 Q = sectionZeroIntersection W m Q := by
  classical
  simp [sectionIntersection_eq_sub]

/-- Symmetry of the geometric section intersection number `sectionIntersection`. -/
theorem sectionIntersection_comm (W : _root_.WeierstrassCurve F[X]) (m : ℕ)
    (P Q : (W.baseChange (RatFunc F)).toAffine.Point) :
    sectionIntersection W m P Q = sectionIntersection W m Q P := by
  classical
  rw [sectionIntersection_eq_sub, sectionIntersection_eq_sub, ← neg_sub Q P,
    sectionZeroIntersection_neg]

private lemma natDegree_num_denom_of_coprime_div {P Q : F[X]} (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) :
    (algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q).num.natDegree = P.natDegree ∧
      (algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q).denom.natDegree =
        Q.natDegree := by
  set c : F := Q.leadingCoeff⁻¹
  have hc : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hQ)
  have hQ_mon : (C c * Q).Monic := by
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hQ)]
  have hcop' : IsCoprime (C c * P) (C c * Q) := by
    rcases hcop with ⟨a, b, hab⟩
    refine ⟨C c⁻¹ * a, C c⁻¹ * b, ?_⟩
    have hcc : C c⁻¹ * C c = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
    calc
      C c⁻¹ * a * (C c * P) + C c⁻¹ * b * (C c * Q) =
          C c⁻¹ * C c * (a * P + b * Q) := by ring
      _ = 1 := by rw [hcc, hab, one_mul]
  have hdiv_eq :
      algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q =
        algebraMap F[X] (RatFunc F) (C c * P) / algebraMap F[X] (RatFunc F) (C c * Q) := by
    have hCc_rf : algebraMap F[X] (RatFunc F) (C c) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr (C_ne_zero.mpr hc)
    rw [map_mul, map_mul, mul_div_mul_left _ _ hCc_rf]
  obtain ⟨hnum, hden⟩ := (RatFunc.num_eq_and_denom_eq_iff_eq_div hcop' hQ_mon).mpr hdiv_eq
  rw [hnum, hden, natDegree_C_mul hc, natDegree_C_mul hc]
  exact ⟨rfl, rfl⟩

/-- Closed-form degree formula for `naiveZeroIntersection W m (P₁ - P₂)` of two affine sections
`P₁ = (u₁, w₁)` and `P₂ = (u₂, w₂)` with polynomial coordinates in `F[X]` (`u₁ ≠ u₂`) on a curve in
characteristic-`≠ 2` normal form (`a₁ = a₃ = 0`), after factoring out `G : F[X]` (`G ≠ 0`) with
`u₁ - u₂ = G * q₁`, `w₁ + w₂ = G * q₂`, and `IsCoprime q₁ q₂`. -/
theorem naiveZeroIntersection_sub_of_polynomial [DecidableEq (RatFunc F)]
    {W : _root_.WeierstrassCurve F[X]} [W.IsCharNeTwoNF] (m : ℕ)
    {u₁ w₁ u₂ w₂ G q₁ q₂ : F[X]}
    (h₁ : (W.baseChange (RatFunc F)).toAffine.Nonsingular
      (algebraMap F[X] (RatFunc F) u₁) (algebraMap F[X] (RatFunc F) w₁))
    (h₂ : (W.baseChange (RatFunc F)).toAffine.Nonsingular
      (algebraMap F[X] (RatFunc F) u₂) (algebraMap F[X] (RatFunc F) w₂))
    (hu : u₁ ≠ u₂) (hG : G ≠ 0)
    (hu_eq : u₁ - u₂ = G * q₁) (hw_eq : w₁ + w₂ = G * q₂) (hcop : IsCoprime q₁ q₂) :
    naiveZeroIntersection W m
        (_root_.WeierstrassCurve.Affine.Point.some _ _ h₁ -
          _root_.WeierstrassCurve.Affine.Point.some _ _ h₂) =
      (max (q₂ ^ 2 - (W.a₂ + u₁ + u₂) * q₁ ^ 2).natDegree (2 * q₁.natDegree + 2 * m) - 2 * m) /
        2 := by
  have hq₁0 : q₁ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hu (by rw [hu_eq, h0, mul_zero])
  have hu_rf : algebraMap F[X] (RatFunc F) u₁ ≠ algebraMap F[X] (RatFunc F) u₂ :=
    fun h ↦ hu (RatFunc.algebraMap_injective F h)
  have ha₁ : W.a₁ = 0 := W.a₁_of_isCharNeTwoNF
  have ha₃ : W.a₃ = 0 := W.a₃_of_isCharNeTwoNF
  have hxrep := Affine.Point.xRep_sub_of_X_ne h₁ h₂ hu_rf
  set Diff := Affine.Point.some _ _ h₁ - Affine.Point.some _ _ h₂
  have hDiff_some :
      ∃ (xD yD : RatFunc F) (hD : (W.baseChange (RatFunc F)).toAffine.Nonsingular xD yD),
        Diff = .some xD yD hD := by
    rcases hD : Diff with _ | ⟨xD, yD, hnsD⟩
    · change Diff = 0 at hD
      rw [hD, Affine.Point.xRep_zero] at hxrep
      have h1 := congrFun hxrep 1
      simp at h1
    · exact ⟨xD, yD, hnsD, rfl⟩
  rcases hDiff_some with ⟨xD, yD, hnsD, hDiff_eq⟩
  have hxD_eq :
      xD =
        algebraMap F[X] (RatFunc F) (q₂ ^ 2 - (W.a₂ + u₁ + u₂) * q₁ ^ 2) /
          algebraMap F[X] (RatFunc F) (q₁ ^ 2) := by
    have h0 := congrFun hxrep 0
    rw [hDiff_eq, Affine.Point.xRep_some] at h0
    simp only [Matrix.cons_val_zero, _root_.WeierstrassCurve.baseChange,
      _root_.WeierstrassCurve.map_a₁, _root_.WeierstrassCurve.map_a₂,
      _root_.WeierstrassCurve.map_a₃, ha₁, ha₃, map_zero, zero_mul, add_zero] at h0
    have hG_rf : algebraMap F[X] (RatFunc F) G ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hG
    have hq₁_rf : algebraMap F[X] (RatFunc F) q₁ ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hq₁0
    have hsub_rf :
        algebraMap F[X] (RatFunc F) u₁ - algebraMap F[X] (RatFunc F) u₂ =
          algebraMap F[X] (RatFunc F) G * algebraMap F[X] (RatFunc F) q₁ := by
      rw [← map_sub, hu_eq, map_mul]
    have hadd_rf :
        algebraMap F[X] (RatFunc F) w₁ + algebraMap F[X] (RatFunc F) w₂ =
          algebraMap F[X] (RatFunc F) G * algebraMap F[X] (RatFunc F) q₂ := by
      rw [← map_add, hw_eq, map_mul]
    rw [h0, hsub_rf, hadd_rf, map_sub, map_mul, map_add, map_add, map_pow, map_pow]
    field_simp [hG_rf, hq₁_rf]
  have hcop_num_den : IsCoprime (q₂ ^ 2 - (W.a₂ + u₁ + u₂) * q₁ ^ 2) (q₁ ^ 2) := by
    have h1 : IsCoprime (q₂ ^ 2) (q₁ ^ 2) := hcop.symm.pow_left.pow_right
    rw [show q₂ ^ 2 - (W.a₂ + u₁ + u₂) * q₁ ^ 2 =
      q₂ ^ 2 + -(W.a₂ + u₁ + u₂) * q₁ ^ 2 by ring]
    exact h1.add_mul_right_left _
  have hdegs := natDegree_num_denom_of_coprime_div (pow_ne_zero 2 hq₁0) hcop_num_den
  rw [← hxD_eq] at hdegs
  rw [hDiff_eq, naiveZeroIntersection_some, hdegs.1, hdegs.2, natDegree_pow' (by simp [hq₁0])]

end SectionIntersections

section RationalWitness

/-- Over `ℚ`, the smooth non-isotrivial elliptic pencil `y ^ 2 = x ^ 3 + 2 * X * x + X ^ 4`
(`Δ ≠ 0`) at level `m = 1` admits both a nonzero rational section `P₀ = (0, X ^ 2)` with
`naiveZeroIntersection W 1 P₀ = 0` and a nonzero rational section
`P₁ = (1 / X ^ 2, (X ^ 5 + 1) / X ^ 3)` with nontrivial monic pole factor `M = X`
(`x.denom = X ^ 2`, `y.denom = X ^ 3`) and `naiveZeroIntersection W 1 P₁ = 1 > 0`. -/
theorem exists_naiveZeroIntersection_eq_zero_and_pos :
    ∃ (W : _root_.WeierstrassCurve ℚ[X]) (P₀ P₁ : (W.baseChange (RatFunc ℚ)).toAffine.Point),
      W.Δ ≠ 0 ∧
      W.a₁.natDegree ≤ 1 ∧ W.a₂.natDegree ≤ 2 ∧ W.a₃.natDegree ≤ 3 ∧
      W.a₄.natDegree ≤ 4 ∧ W.a₆.natDegree ≤ 6 ∧
      P₀ ≠ 0 ∧ P₁ ≠ 0 ∧
      naiveZeroIntersection W 1 P₀ = 0 ∧
      0 < naiveZeroIntersection W 1 P₁ := by
  let W : _root_.WeierstrassCurve ℚ[X] := ⟨0, 0, 0, 2 * X, X ^ 4⟩
  have hΔ : W.Δ ≠ 0 := by
    intro h0
    have heval := congrArg (Polynomial.eval 1) h0
    simp [W, _root_.WeierstrassCurve.Δ, _root_.WeierstrassCurve.b₂, _root_.WeierstrassCurve.b₄,
      _root_.WeierstrassCurve.b₆, _root_.WeierstrassCurve.b₈] at heval
    norm_num at heval
  have ha₄ : W.a₄.natDegree ≤ 4 := by
    dsimp [W]
    exact (natDegree_C_mul_le 2 X).trans (by simp)
  have ha₆ : W.a₆.natDegree ≤ 6 := by
    dsimp [W]
    exact natDegree_pow_le.trans (by simp)
  have hX0 : algebraMap ℚ[X] (RatFunc ℚ) X ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr X_ne_zero
  have hns₀ :
      (W.baseChange (RatFunc ℚ)).toAffine.Nonsingular
        (algebraMap ℚ[X] (RatFunc ℚ) 0) (algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2)) := by
    rw [Affine.nonsingular_iff, equation_baseChange_ratFunc_iff]
    refine ⟨by simp [W]; ring, Or.inr fun hy0 ↦ ?_⟩
    simp only [_root_.WeierstrassCurve.toAffine, _root_.WeierstrassCurve.baseChange,
      _root_.WeierstrassCurve.map_a₁, _root_.WeierstrassCurve.map_a₃, W, map_zero, zero_mul,
      map_pow] at hy0
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hX0) (by linear_combination hy0)
  let x₁ : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) 1 / algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2)
  let y₁ : RatFunc ℚ :=
    algebraMap ℚ[X] (RatFunc ℚ) (X ^ 5 + 1) / algebraMap ℚ[X] (RatFunc ℚ) (X ^ 3)
  have hX51_ne : (X ^ 5 + 1 : ℚ[X]) ≠ 0 := by
    intro h0
    have heval := congrArg (Polynomial.eval 1) h0
    norm_num at heval
  have hns₁ : (W.baseChange (RatFunc ℚ)).toAffine.Nonsingular x₁ y₁ := by
    rw [Affine.nonsingular_iff, equation_baseChange_ratFunc_iff]
    refine ⟨?_, Or.inr fun hy0 ↦ ?_⟩
    · dsimp only [W, x₁, y₁]
      simp only [map_zero, map_mul, map_ofNat, map_pow, map_add, map_one, zero_mul, add_zero]
      field_simp [hX0]
      ring
    · simp only [_root_.WeierstrassCurve.toAffine, _root_.WeierstrassCurve.baseChange,
        _root_.WeierstrassCurve.map_a₁, _root_.WeierstrassCurve.map_a₃, W, y₁, map_zero, zero_mul,
        map_pow] at hy0
      exact mul_ne_zero two_ne_zero (div_ne_zero
        ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hX51_ne) (pow_ne_zero 3 hX0))
        (by linear_combination hy0)
  have hx₁_nd : x₁.num = 1 ∧ x₁.denom = X ^ 2 :=
    (RatFunc.num_eq_and_denom_eq_iff_eq_div isCoprime_one_left (monic_X_pow 2)).mpr rfl
  refine ⟨W, .some _ _ hns₀, .some _ _ hns₁, hΔ, by simp [W], by simp [W], by simp [W], ha₄, ha₆,
    Affine.Point.some_ne_zero hns₀, Affine.Point.some_ne_zero hns₁,
    naiveZeroIntersection_some_algebraMap_of_le hns₀ (by simp), ?_⟩
  rw [naiveZeroIntersection_some, hx₁_nd.1, hx₁_nd.2, natDegree_one, natDegree_X_pow]
  decide

end RationalWitness

end PaperLib.WeierstrassCurve

end
