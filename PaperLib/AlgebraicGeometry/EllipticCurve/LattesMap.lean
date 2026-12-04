module

public import PaperLib.Dynamics.Polynomial.EventualStability
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.MapsInfinity
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Projective Line Variable Changes, Elliptic $x$-Coordinates, and Lattès Maps

This module develops the characteristic-free algebraic and projective interface for Lattès maps of
elliptic curves over arbitrary fields:

1. **Projective line finiteness and affine variable-change Möbius maps**: the canonical equivalence
   `PaperLib.P1.equivOption : P1 K ≃ Option K`, the `Finite (P1 K)` instance and cardinality
   formula `PaperLib.P1.natCard_eq`, and the projective Möbius equivalence
   `PaperLib.P1.affineVarChange` induced by an admissible Weierstrass change of variables
   $(u, r, s, t)$ via $x \mapsto u^2 x + r$ and $\infty \mapsto \infty$.
2. **Elliptic curve $x$-coordinate map and fiber preimages**: the projective $x$-coordinate map
   `PaperLib.WeierstrassCurve.Affine.Point.xP1 : W.Point → P1 R` ($O \mapsto \infty$,
   $(x, y) \mapsto \iota(x)$), its full equivariance, base-change, and variable-change API, and
   fiber preimage surjectivity both over algebraically closed extensions
   (`PaperLib.WeierstrassCurve.exists_xP1_eq_of_isAlgClosed`) and into quadratic extensions of
   finite fields (`PaperLib.WeierstrassCurve.exists_xP1_eq_of_finite_isQuadraticExtension`) across
   all characteristics including characteristic $2$.
3. **Lattès rational functions and projective Lattès maps**: the rational function
   `PaperLib.WeierstrassCurve.lattesRatFunc` ($\Phi_d / \Psi_d^2$ of degree $d^2$) and totalized
   projective self-map `PaperLib.WeierstrassCurve.lattesMap` on $\mathbb{P}^1(L)$ (sending
   $\mathbb{P}^1(L)$ to $\infty$ at $d = 0$), satisfying semiconjugacy
   `lattesMap E d L (xP1 P) = xP1 (d • P)`, base-change and field-homomorphism naturality,
   multiplicativity `lattesMap_mul` and iteration law `lattesMap_iterate`, and equivariance
   `lattesMap_variableChange` under admissible variable changes, together with explicit rational
   witnesses for $y^2 = x^3 + x$ over $\mathbb{Q}$.

## Main declarations

- `PaperLib.P1.equivOption`, `PaperLib.P1.instFinite`, `PaperLib.P1.natCard_eq`,
  `PaperLib.P1.affineVarChange`: finiteness and cardinality of $\mathbb{P}^1(K)$ and affine
  Weierstrass Möbius automorphisms.
- `PaperLib.WeierstrassCurve.Affine.Point.xP1`,
  `PaperLib.WeierstrassCurve.exists_xP1_eq_of_isAlgClosed`,
  `PaperLib.WeierstrassCurve.exists_xP1_eq_of_finite_isQuadraticExtension`: projective
  $x$-coordinate map on affine Weierstrass points and preimage existence over algebraically closed
  fields and quadratic extensions of finite fields.
- `PaperLib.WeierstrassCurve.lattesRatFunc`, `PaperLib.WeierstrassCurve.lattesMap`,
  `PaperLib.WeierstrassCurve.lattesMap_xP1`, `PaperLib.WeierstrassCurve.lattesMap_mul`,
  `PaperLib.WeierstrassCurve.lattesMap_iterate`,
  `PaperLib.WeierstrassCurve.lattesMap_variableChange`: Lattès rational functions, projective
  Lattès maps, group-law semiconjugacy, multiplicativity, iteration, and variable-change
  equivariance.
-/

public section

namespace PaperLib.P1

open _root_.P1

section Finiteness

variable (K : Type*)

/-- Canonical equivalence $\mathbb{P}^1(K) \simeq \mathrm{Option}\, K$ sending `P1.finite x` to
`some x` and `P1.infty` to `none`. -/
def equivOption : _root_.P1 K ≃ Option K where
  toFun
    | finite x => some x
    | infty => none
  invFun
    | some x => finite x
    | none => infty
  left_inv z := by cases z <;> rfl
  right_inv o := by cases o <;> rfl

/-- Evaluating `PaperLib.P1.equivOption` at `P1.finite x` yields `some x`. -/
@[simp] lemma equivOption_finite (x : K) : equivOption K (finite x) = some x := by rfl

/-- Evaluating `PaperLib.P1.equivOption` at `P1.infty` yields `none`. -/
@[simp] lemma equivOption_infty : equivOption K infty = none := by rfl

/-- Applying the inverse of `PaperLib.P1.equivOption` to `some x` yields `P1.finite x`. -/
@[simp] lemma equivOption_symm_some (x : K) : (equivOption K).symm (some x) = finite x := by rfl

/-- Applying the inverse of `PaperLib.P1.equivOption` to `none` yields `P1.infty`. -/
@[simp] lemma equivOption_symm_none : (equivOption K).symm none = infty := by rfl

/-- Over a finite type $K$, the projective line $\mathbb{P}^1(K)$ is finite. -/
instance instFinite [Finite K] : Finite (_root_.P1 K) :=
  Finite.of_equiv (Option K) (equivOption K).symm

/-- Over a finite type $K$, $\mathbb{P}^1(K)$ has cardinality $|K| + 1$. -/
lemma natCard_eq [Finite K] : Nat.card (_root_.P1 K) = Nat.card K + 1 := by
  rw [Nat.card_congr (equivOption K), Finite.card_option]

end Finiteness

section MapHom

/-- Evaluating `P1.map f` on a homogeneous quotient `P1.mkHom a b` for a ring homomorphism
$f : K \to+* L$ between fields commutes with `P1.mkHom`. -/
lemma map_mkHom {K L : Type*} [Field K] [Field L] {G : Type*} [FunLike G K L]
    [RingHomClass G K L] (f : G) (a b : K) :
    _root_.P1.map f (_root_.P1.mkHom a b) = _root_.P1.mkHom (f a) (f b) := by
  have hinj : Function.Injective f := (RingHomClass.toRingHom f).injective
  by_cases hb : b = 0
  · subst hb
    rw [_root_.P1.mkHom_zero_right, _root_.P1.map_infty, map_zero, _root_.P1.mkHom_zero_right]
  · have hfb : f b ≠ 0 := (map_ne_zero_iff f hinj).mpr hb
    rw [_root_.P1.mkHom_of_ne_zero a hb, _root_.P1.map_finite,
      _root_.P1.mkHom_of_ne_zero (f a) hfb, map_div₀]

end MapHom

section AffineVarChange

variable {R : Type*} [CommRing R] (C : _root_.WeierstrassCurve.VariableChange R)
  (L : Type*) [CommRing L] [Algebra R L]

/-- Projective Möbius automorphism on $\mathbb{P}^1(L)$ induced by an admissible Weierstrass
change of variables $C = (u, r, s, t)$, sending $\iota(x) \mapsto \iota(u^2 x + r)$ and fixing
$\infty$, with inverse induced by $C^{-1}$. -/
def affineVarChange : _root_.P1 L ≃ _root_.P1 L where
  toFun
    | finite x => finite (algebraMap R L (C.u : R) ^ 2 * x + algebraMap R L C.r)
    | infty => infty
  invFun
    | finite x => finite (algebraMap R L (C⁻¹.u : R) ^ 2 * x + algebraMap R L C⁻¹.r)
    | infty => infty
  left_inv z := by
    cases z with
    | infty => rfl
    | finite x =>
      have hu : algebraMap R L (C⁻¹.u : R) * algebraMap R L (C.u : R) = 1 := by
        rw [← map_mul, _root_.WeierstrassCurve.VariableChange.inv_def]
        simp [Units.inv_mul]
      have hr : algebraMap R L C⁻¹.r =
          -algebraMap R L C.r * algebraMap R L (C⁻¹.u : R) ^ 2 := by
        rw [_root_.WeierstrassCurve.VariableChange.inv_def]
        simp [map_neg, map_mul, map_pow]
      have hsq : algebraMap R L (C⁻¹.u : R) ^ 2 * algebraMap R L (C.u : R) ^ 2 = 1 := by
        rw [← mul_pow, hu, one_pow]
      rw [_root_.P1.finite_inj, hr]
      linear_combination x * hsq
  right_inv z := by
    cases z with
    | infty => rfl
    | finite x =>
      have hu : algebraMap R L (C.u : R) * algebraMap R L (C⁻¹.u : R) = 1 := by
        rw [← map_mul, _root_.WeierstrassCurve.VariableChange.inv_def]
        simp [Units.mul_inv]
      have hr : algebraMap R L C⁻¹.r =
          -algebraMap R L C.r * algebraMap R L (C⁻¹.u : R) ^ 2 := by
        rw [_root_.WeierstrassCurve.VariableChange.inv_def]
        simp [map_neg, map_mul, map_pow]
      have hsq : algebraMap R L (C.u : R) ^ 2 * algebraMap R L (C⁻¹.u : R) ^ 2 = 1 := by
        rw [← mul_pow, hu, one_pow]
      rw [_root_.P1.finite_inj, hr]
      linear_combination (x - algebraMap R L C.r) * hsq

/-- Explicit piecewise unfolding of `PaperLib.P1.affineVarChange`. -/
lemma affineVarChange_def (z : _root_.P1 L) :
    affineVarChange C L z =
      match z with
      | finite x => finite (algebraMap R L (C.u : R) ^ 2 * x + algebraMap R L C.r)
      | infty => infty := by rfl

/-- Evaluation of `PaperLib.P1.affineVarChange` on an affine point `P1.finite x`. -/
@[simp, grind =] lemma affineVarChange_finite (x : L) :
    affineVarChange C L (finite x) =
      finite (algebraMap R L (C.u : R) ^ 2 * x + algebraMap R L C.r) := by rfl

/-- `PaperLib.P1.affineVarChange` fixes `P1.infty`. -/
@[simp, grind =] lemma affineVarChange_infty :
    affineVarChange C L infty = infty := by rfl

/-- Evaluation of `(PaperLib.P1.affineVarChange C L).symm` on an affine point `P1.finite x`. -/
lemma affineVarChange_symm_finite (x : L) :
    (affineVarChange C L).symm (finite x) =
      finite (algebraMap R L (C⁻¹.u : R) ^ 2 * x + algebraMap R L C⁻¹.r) := by rfl

/-- The inverse of `PaperLib.P1.affineVarChange` fixes `P1.infty`. -/
@[simp, grind =] lemma affineVarChange_symm_infty :
    (affineVarChange C L).symm infty = infty := by rfl

/-- The inverse equivalence of `PaperLib.P1.affineVarChange C L` is
`PaperLib.P1.affineVarChange C⁻¹ L`. -/
lemma affineVarChange_symm : (affineVarChange C L).symm = affineVarChange C⁻¹ L := by
  ext z
  cases z with
  | finite x => rw [affineVarChange_symm_finite, affineVarChange_finite]
  | infty => rw [affineVarChange_symm_infty, affineVarChange_infty]

/-- The identity Weierstrass variable change induces the identity equivalence on $\mathbb{P}^1(L)$.
-/
lemma affineVarChange_one :
    affineVarChange (1 : _root_.WeierstrassCurve.VariableChange R) L =
      Equiv.refl (_root_.P1 L) := by
  ext z
  cases z with
  | finite x =>
    rw [affineVarChange_finite, _root_.WeierstrassCurve.VariableChange.one_def]
    simp
  | infty => rfl

/-- Multiplicativity of `PaperLib.P1.affineVarChange` under composition of Weierstrass variable
changes: `(C * C')` acts on $\mathbb{P}^1(L)$ as `affineVarChange C' L` after
`affineVarChange C L`. -/
lemma affineVarChange_mul (C' : _root_.WeierstrassCurve.VariableChange R) (z : _root_.P1 L) :
    affineVarChange (C * C') L z = affineVarChange C' L (affineVarChange C L z) := by
  cases z with
  | infty => simp
  | finite x =>
    rw [affineVarChange_finite, affineVarChange_finite, affineVarChange_finite,
      _root_.WeierstrassCurve.VariableChange.mul_def, _root_.P1.finite_inj]
    simp only [Units.val_mul, map_add, map_mul, map_pow]
    ring

/-- Naturality of `PaperLib.P1.affineVarChange` along any $R$-algebra homomorphism
$f : L \to_R M$. -/
lemma affineVarChange_map {M : Type*} [CommRing M] [Algebra R M] (f : L →ₐ[R] M)
    (z : _root_.P1 L) :
    _root_.P1.map f (affineVarChange C L z) = affineVarChange C M (_root_.P1.map f z) := by
  cases z with
  | infty => rfl
  | finite x =>
    simp [affineVarChange_finite, map_add, map_mul, map_pow, f.commutes]

end AffineVarChange

end PaperLib.P1

namespace PaperLib.WeierstrassCurve

open _root_.WeierstrassCurve

namespace Affine.Point

open _root_.WeierstrassCurve.Affine

section XP1

variable {R : Type*} [CommRing R] {W : _root_.WeierstrassCurve.Affine R}

/-- Projective $x$-coordinate map $W(R) \to \mathbb{P}^1(R)$ sending $O$ to $\infty$ and an affine
point $(x, y)$ to $\iota(x)$. -/
def xP1 : W.Point → _root_.P1 R
  | .zero => _root_.P1.infty
  | .some x _ _ => _root_.P1.finite x

/-- Explicit pattern-matching unfolding of `PaperLib.WeierstrassCurve.Affine.Point.xP1`. -/
lemma xP1_def (P : W.Point) :
    xP1 P =
      match P with
      | 0 => _root_.P1.infty
      | .some x _ _ => _root_.P1.finite x := by rfl

/-- The projective $x$-coordinate of the identity point $O$ is $\infty$. -/
@[simp, grind =] lemma xP1_zero : xP1 (0 : W.Point) = _root_.P1.infty := by rfl

/-- The projective $x$-coordinate of an affine point $(x, y)$ is `P1.finite x`. -/
@[simp, grind =] lemma xP1_some {x y : R} (h : W.Nonsingular x y) :
    xP1 (Point.some x y h) = _root_.P1.finite x := by rfl

/-- A point $P \in W(R)$ has $x$-coordinate $\infty$ if and only if $P = O$. -/
@[simp, grind =] lemma xP1_eq_infty_iff {P : W.Point} : xP1 P = _root_.P1.infty ↔ P = 0 := by
  cases P <;> simp [← Point.zero_def]

/-- A point $P \in W(R)$ has affine $x$-coordinate `P1.finite x` if and only if $P = (x, y)$ for
some nonsingular $y$-coordinate. -/
lemma xP1_eq_finite_iff {P : W.Point} {x : R} :
    xP1 P = _root_.P1.finite x ↔ ∃ y h, P = Point.some x y h := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x' y' h' =>
    simp only [xP1_some, _root_.P1.finite_inj, Point.some.injEq]
    constructor
    · rintro rfl; exact ⟨y', h', rfl, rfl⟩
    · rintro ⟨_, _, rfl, _⟩; rfl

/-- Negating a point leaves its projective $x$-coordinate unchanged. -/
@[simp, grind =] lemma xP1_neg (P : W.Point) : xP1 (-P) = xP1 P := by
  cases P <;> rfl

/-- The canonical homogeneous vector `P1.toVec` of `xP1 P` coincides with Mathlib's `P.xRep`. -/
lemma toVec_xP1_eq_xRep (P : W.Point) : (xP1 P).toVec = P.xRep := by
  cases P <;> rfl

/-- Over a field $F$, two points $P, Q \in W(F)$ share the same projective $x$-coordinate if and
only if $P = Q$ or $P = -Q$. -/
lemma xP1_eq_xP1_iff {F : Type*} [Field F] {W : _root_.WeierstrassCurve.Affine F}
    {P Q : W.Point} :
    xP1 P = xP1 Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => cases Q <;> simp [← Point.zero_def]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [← Point.zero_def]
    | some x₂ y₂ h₂ => simpa only [xP1_some, _root_.P1.finite_inj] using Point.X_eq_iff

/-- Over any field extension $L / R$, `PaperLib.P1.affineVarChange C L` intertwines the
$x$-coordinates across `WeierstrassCurve.pointEquivVariableChange`. -/
lemma affineVarChange_xP1 {E : _root_.WeierstrassCurve R} (L : Type*) [Field L] [DecidableEq L]
    [Algebra R L] (C : VariableChange R) (P : ((C • E).baseChange L).toAffine.Point) :
    PaperLib.P1.affineVarChange C L (xP1 P) = xP1 (E.pointEquivVariableChange L C P) := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y h =>
    simp only [xP1_some, PaperLib.P1.affineVarChange_finite, pointEquivVariableChange_some,
      VariableChange.baseChange, VariableChange.map_u, VariableChange.map_r, Units.coe_map,
      MonoidHom.coe_ofClass]

/-- Inverse-equiv form of `affineVarChange_xP1`: `(PaperLib.P1.affineVarChange C L).symm`
intertwines the $x$-coordinates across `(E.pointEquivVariableChange L C).symm`. -/
lemma affineVarChange_symm_xP1 {E : _root_.WeierstrassCurve R} (L : Type*) [Field L]
    [DecidableEq L] [Algebra R L] (C : VariableChange R) (P : (E.baseChange L).toAffine.Point) :
    (PaperLib.P1.affineVarChange C L).symm (xP1 P) =
      xP1 ((E.pointEquivVariableChange L C).symm P) := by
  rw [Equiv.symm_apply_eq, affineVarChange_xP1, AddEquiv.apply_symm_apply]

end XP1

section XP1Maps

/-- The projective $x$-coordinate map commutes with `WeierstrassCurve.Affine.Point.map` along an
algebra homomorphism of coordinate fields. -/
@[simp, grind =] lemma xP1_map {R S F K : Type*} [CommRing R] [CommRing S] [Field F] [Field K]
    [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K] [DecidableEq F] [DecidableEq K] {W : _root_.WeierstrassCurve.Affine R}
    (f : F →ₐ[S] K) (P : (W⁄F).Point) :
    xP1 (Point.map f P) = _root_.P1.map f (xP1 P) := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y h => simp [Point.map_some]

/-- The projective $x$-coordinate map commutes with `WeierstrassCurve.Affine.pointMap` along any
field extension $L / F$. -/
@[simp, grind =] lemma xP1_pointMap {F : Type*} [Field F] {W : _root_.WeierstrassCurve.Affine F}
    (L : Type*) [Field L] [Algebra F L] (P : W.Point) :
    xP1 (W.pointMap L P) = _root_.P1.map (algebraMap F L) (xP1 P) := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y h => simp [Affine.pointMap_some]

end XP1Maps

end Affine.Point

section PreimageExistence

open Polynomial

/-- Over an algebraically closed extension $L / F$ of fields, every point of $\mathbb{P}^1(L)$ is
the projective $x$-coordinate of an $L$-point of an elliptic Weierstrass curve $E / F$. -/
theorem exists_xP1_eq_of_isAlgClosed {F L : Type*} [Field F] [Field L] [IsAlgClosed L]
    [Algebra F L] (E : _root_.WeierstrassCurve F) [E.IsElliptic] (a : _root_.P1 L) :
    ∃ P : (E.baseChange L).toAffine.Point, Affine.Point.xP1 P = a := by
  cases a with
  | infty => exact ⟨0, rfl⟩
  | finite x =>
    obtain ⟨y, hy⟩ := (E.baseChange L).toAffine.exists_point_on_curve x
    have hns : (E.baseChange L).toAffine.Nonsingular x y :=
      _root_.WeierstrassCurve.Affine.equation_iff_nonsingular.mp hy
    exact ⟨_root_.WeierstrassCurve.Affine.Point.some x y hns, rfl⟩

/-- Over a finite field $F$ and a quadratic extension $L / F$, every $F$-rational point
$a \in \mathbb{P}^1(F)$ lifts to an $L$-rational point of an elliptic Weierstrass curve $E / F$.
This holds uniformly across all characteristics, including characteristic $2$. -/
theorem exists_xP1_eq_of_finite_isQuadraticExtension {F L : Type*} [Field F] [Finite F]
    [Field L] [Algebra F L] [Algebra.IsQuadraticExtension F L] (E : _root_.WeierstrassCurve F)
    [E.IsElliptic] (a : _root_.P1 F) :
    ∃ P : (E.baseChange L).toAffine.Point,
      Affine.Point.xP1 P = _root_.P1.map (algebraMap F L) a := by
  cases a with
  | infty => exact ⟨0, rfl⟩
  | finite x =>
    rw [_root_.P1.map_finite]
    let g : F[X] :=
      X ^ 2 + C (E.a₁ * x + E.a₃) * X - C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)
    have hg_eq : g =
        C 1 * X ^ 2 + C (E.a₁ * x + E.a₃) * X + C (-(x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)) := by
      simp only [g, C_1, one_mul, C_neg, sub_eq_add_neg]
    have hg_monic : g.Monic := by
      rw [hg_eq, C_1, one_mul]
      monicity!
    have hg_deg : g.natDegree = 2 := by
      rw [hg_eq]
      exact natDegree_quadratic one_ne_zero
    have heq_L : ∀ (y : L),
        aeval y g = 0 → (E.baseChange L).toAffine.Equation (algebraMap F L x) y := fun y hy ↦ by
      rw [_root_.WeierstrassCurve.Affine.equation_baseChange_iff]
      simp only [g, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C] at hy
      linear_combination hy
    by_cases hroot : ∃ y₀ : F, g.IsRoot y₀
    · obtain ⟨y₀, hy₀⟩ := hroot
      have hyL : aeval (algebraMap F L y₀) g = 0 := by
        rw [aeval_algebraMap_apply, coe_aeval_eq_eval, IsRoot.def.mp hy₀, map_zero]
      have hns : (E.baseChange L).toAffine.Nonsingular (algebraMap F L x) (algebraMap F L y₀) :=
        _root_.WeierstrassCurve.Affine.equation_iff_nonsingular.mp (heq_L (algebraMap F L y₀) hyL)
      exact ⟨_root_.WeierstrassCurve.Affine.Point.some (algebraMap F L x) (algebraMap F L y₀) hns,
        rfl⟩
    · have hirr : Irreducible g :=
        irreducible_of_degree_le_three_of_not_isRoot (by rw [hg_deg]; decide) (by simpa using hroot)
      have : Fact (Irreducible g) := ⟨hirr⟩
      let M := AdjoinRoot g
      let pb := AdjoinRoot.powerBasis hg_monic.ne_zero
      have : Module.Finite F M := pb.finite
      have hM_finrank : Module.finrank F M = 2 := by
        rw [pb.finrank, AdjoinRoot.powerBasis_dim, hg_deg]
      have hM_finite : Finite M := Module.finite_of_finite F
      let _ : Fintype M := Fintype.ofFinite M
      have hM_card : Fintype.card M = Nat.card F ^ 2 := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := M),
          hM_finrank]
      have hL_finite : Finite L := Module.finite_of_finite F
      have hL_card : Nat.card L = Nat.card F ^ 2 := by
        rw [Module.natCard_eq_pow_finrank (K := F) (V := L),
          Algebra.IsQuadraticExtension.finrank_eq_two F L]
      let ι : M →ₐ[F] AlgebraicClosure L := IsAlgClosed.lift
      let yΩ : AlgebraicClosure L := ι (AdjoinRoot.root g)
      have hyΩ_pow : yΩ ^ Nat.card L = yΩ := by
        have hroot_pow : (AdjoinRoot.root g) ^ Nat.card L = AdjoinRoot.root g := by
          rw [hL_card, ← hM_card]
          exact FiniteField.pow_card (AdjoinRoot.root g)
        calc yΩ ^ Nat.card L
            = ι ((AdjoinRoot.root g) ^ Nat.card L) := (map_pow ι _ _).symm
          _ = yΩ := congrArg ι hroot_pow
      obtain ⟨y, hy⟩ :=
        (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap yΩ).mp hyΩ_pow
      have hyΩ_root : aeval yΩ g = 0 := by
        have hm : aeval (AdjoinRoot.root g) g = 0 := by
          rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
        dsimp only [yΩ]
        rw [aeval_algHom_apply, hm, map_zero]
      have hy_root : aeval y g = 0 := by
        apply (algebraMap L (AlgebraicClosure L)).injective
        rw [map_zero, ← hyΩ_root, ← hy, aeval_algebraMap_apply]
      have hns : (E.baseChange L).toAffine.Nonsingular (algebraMap F L x) y :=
        _root_.WeierstrassCurve.Affine.equation_iff_nonsingular.mp (heq_L y hy_root)
      exact ⟨_root_.WeierstrassCurve.Affine.Point.some (algebraMap F L x) y hns, rfl⟩

end PreimageExistence

section LattesRatFuncAndMap

open Polynomial TauCeti.Isogeny

section RatFuncSection

variable {F : Type*} [Field F] (E : _root_.WeierstrassCurve F) [E.IsElliptic]

/-- The Lattès rational function $\phi_d(x) \in F(X)$ associated to multiplication by a nonzero
integer $d \ne 0$ on an elliptic Weierstrass curve $E / F$, defined as the `xRatFunc` of the
isogeny $[d] : E \to E$. -/
noncomputable def lattesRatFunc {d : ℤ} (hd : d ≠ 0) : RatFunc F :=
  (mulByIntIsogenyOfNeZero E.toAffine hd).xRatFunc

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.lattesRatFunc`. -/
lemma lattesRatFunc_def {d : ℤ} (hd : d ≠ 0) :
    lattesRatFunc E hd = (mulByIntIsogenyOfNeZero E.toAffine hd).xRatFunc := by rfl

/-- Explicit division-polynomial quotient formula $\phi_d = \Phi_d / \Psi_d^2$ for
`PaperLib.WeierstrassCurve.lattesRatFunc`. -/
lemma lattesRatFunc_eq_div {d : ℤ} (hd : d ≠ 0) :
    lattesRatFunc E hd =
      algebraMap F[X] (RatFunc F) (E.Φ d) / algebraMap F[X] (RatFunc F) (E.ΨSq d) := by
  symm
  rw [lattesRatFunc_def, eq_xRatFunc_iff, _root_.WeierstrassCurve.Affine.genericX_eq_algebraMap,
    fieldPullback_mulByIntIsogeny_X]

/-- The rational-function degree of `lattesRatFunc E hd` equals $d^2$. -/
lemma natDegree_lattesRatFunc {d : ℤ} (hd : d ≠ 0) :
    (lattesRatFunc E hd).natDegree = d.natAbs ^ 2 := by
  rw [lattesRatFunc_def, RatFunc.natDegree_def, ← degree_eq_max_natDegree_xRatFunc,
    degree_mulByIntIsogenyOfNeZero]

/-- The denominator of `lattesRatFunc E hd` in lowest terms has strictly smaller degree than its
numerator. -/
lemma natDegree_denom_lt_natDegree_num_lattesRatFunc {d : ℤ} (hd : d ≠ 0) :
    (lattesRatFunc E hd).denom.natDegree < (lattesRatFunc E hd).num.natDegree :=
  natDegree_denom_lt_natDegree_num_xRatFunc _

/-- For every nonzero integer $d \ne 0$, the Lattès rational function `lattesRatFunc E hd` is
nonzero. -/
lemma lattesRatFunc_ne_zero {d : ℤ} (hd : d ≠ 0) : lattesRatFunc E hd ≠ 0 := by
  intro h0
  have hlt := natDegree_denom_lt_natDegree_num_lattesRatFunc E hd
  rw [h0, RatFunc.num_zero, natDegree_zero] at hlt
  exact Nat.not_lt_zero _ hlt

/-- At $d = 1$, the Lattès rational function `lattesRatFunc E one_ne_zero` equals `RatFunc.X`. -/
lemma lattesRatFunc_one : lattesRatFunc E one_ne_zero = RatFunc.X := by
  rw [lattesRatFunc_eq_div, E.Φ_one, E.ΨSq_one, map_one, div_one, RatFunc.algebraMap_X]

/-- Negating $d \ne 0$ leaves `lattesRatFunc` unchanged. -/
lemma lattesRatFunc_neg {d : ℤ} (hd : d ≠ 0) :
    lattesRatFunc E (neg_ne_zero.mpr hd) = lattesRatFunc E hd := by
  rw [lattesRatFunc_eq_div, lattesRatFunc_eq_div, E.Φ_neg d, E.ΨSq_neg d]

end RatFuncSection

section EvalP1Helpers

private lemma evalP1_div_of_isCoprime {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p q : F[X]} (hpq : IsCoprime p q) (hq : q ≠ 0) (z : _root_.P1 L) :
    (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q).evalP1 L z =
      Polynomial.evalP1 L (max p.natDegree q.natDegree) p q z := by
  set φ : RatFunc F := algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q
  set c : F := q.leadingCoeff⁻¹
  have hc : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hq)
  have hq_monic : (C c * q).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq)]
  have hcop : IsCoprime (C c * p) (C c * q) := by
    obtain ⟨u, v, huv⟩ := hpq
    refine ⟨C q.leadingCoeff * u, C q.leadingCoeff * v, ?_⟩
    have hcc : C q.leadingCoeff * C c = (1 : F[X]) := by
      rw [← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hq), map_one]
    calc C q.leadingCoeff * u * (C c * p) + C q.leadingCoeff * v * (C c * q)
        = (C q.leadingCoeff * C c) * (u * p + v * q) := by ring
      _ = 1 := by rw [hcc, huv, mul_one]
  have hdiv : φ =
      algebraMap F[X] (RatFunc F) (C c * p) / algebraMap F[X] (RatFunc F) (C c * q) := by
    dsimp only [φ]
    rw [map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hc))]
  have hnd := (RatFunc.num_eq_and_denom_eq_iff_eq_div hcop hq_monic).mpr hdiv
  have hdeg : φ.natDegree = max p.natDegree q.natDegree := by
    rw [RatFunc.natDegree_div_of_isCoprime hpq hq]
  rw [RatFunc.evalP1_def, hdeg, hnd.1, hnd.2, Polynomial.evalP1_C_mul _ _ _ hc z]

private lemma evalP1_mapRingHom {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (φ : RatFunc F)
    (z : _root_.P1 L) :
    (RatFunc.mapRingHom (mapRingHom (algebraMap F K))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap F K).injective)) φ).evalP1 L z =
      φ.evalP1 L z := by
  set f := algebraMap F K
  have hf : Function.Injective f := f.injective
  have h_inj : nonZeroDivisors F[X] ≤ (nonZeroDivisors K[X]).comap (mapRingHom f) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective _ hf)
  set ψ := RatFunc.mapRingHom (mapRingHom f) h_inj φ
  have hnum : ψ.num = φ.num.map f := RatFunc.num_mapRingHom f h_inj φ
  have hden : ψ.denom = φ.denom.map f := RatFunc.denom_mapRingHom f h_inj φ
  have hdeg : ψ.natDegree = φ.natDegree := by
    rw [RatFunc.natDegree_def, RatFunc.natDegree_def, hnum, hden,
      natDegree_map_eq_of_injective hf, natDegree_map_eq_of_injective hf]
  rw [RatFunc.evalP1_def, RatFunc.evalP1_def, hdeg, hnum, hden]
  cases z with
  | finite x =>
    have hnum_le : (φ.num.map f).natDegree ≤ φ.natDegree := by
      rw [natDegree_map_eq_of_injective hf, RatFunc.natDegree_def]
      exact le_max_left _ _
    have hden_le : (φ.denom.map f).natDegree ≤ φ.natDegree := by
      rw [natDegree_map_eq_of_injective hf, RatFunc.natDegree_def]
      exact le_max_right _ _
    rw [Polynomial.evalP1_finite hnum_le hden_le,
      Polynomial.evalP1_finite (by rw [RatFunc.natDegree_def]; exact le_max_left _ _)
        (by rw [RatFunc.natDegree_def]; exact le_max_right _ _),
      aeval_map_algebraMap, aeval_map_algebraMap]
  | infty =>
    rw [Polynomial.evalP1_infty, Polynomial.evalP1_infty, coeff_map, coeff_map,
      ← IsScalarTower.algebraMap_apply F K L, ← IsScalarTower.algebraMap_apply F K L]

private lemma evalP1_map_algHom {F L M : Type*} [Field F] [Field L] [Algebra F L]
    [Field M] [Algebra F M] (f : L →ₐ[F] M) (φ : RatFunc F) (z : _root_.P1 L) :
    _root_.P1.map f (φ.evalP1 L z) = φ.evalP1 M (_root_.P1.map f z) := by
  have hnum_le : φ.num.natDegree ≤ φ.natDegree := by
    rw [RatFunc.natDegree_def]
    exact le_max_left _ _
  have hden_le : φ.denom.natDegree ≤ φ.natDegree := by
    rw [RatFunc.natDegree_def]
    exact le_max_right _ _
  rw [RatFunc.evalP1_def, RatFunc.evalP1_def]
  cases z with
  | finite x =>
    rw [_root_.P1.map_finite, Polynomial.evalP1_finite hnum_le hden_le,
      Polynomial.evalP1_finite hnum_le hden_le, PaperLib.P1.map_mkHom,
      aeval_algHom_apply, aeval_algHom_apply]
  | infty =>
    rw [_root_.P1.map_infty, Polynomial.evalP1_infty, Polynomial.evalP1_infty,
      PaperLib.P1.map_mkHom]
    simp [f.commutes]

private lemma evalP1_infty_of_natDegree_denom_lt {F L : Type*} [Field F] [Field L] [Algebra F L]
    {φ : RatFunc F} (hlt : φ.denom.natDegree < φ.num.natDegree) :
    φ.evalP1 L _root_.P1.infty = _root_.P1.infty := by
  have hdeg : φ.natDegree = φ.num.natDegree := by
    rw [RatFunc.natDegree_def, max_eq_left hlt.le]
  rw [RatFunc.evalP1_def, hdeg, Polynomial.evalP1_infty,
    coeff_eq_zero_of_natDegree_lt hlt, map_zero, _root_.P1.mkHom_zero_right]

private lemma evalP1_X {F L : Type*} [Field F] [Field L] [Algebra F L] (z : _root_.P1 L) :
    (RatFunc.X : RatFunc F).evalP1 L z = z := by
  have hX : (RatFunc.X : RatFunc F) = algebraMap F[X] (RatFunc F) X :=
    (RatFunc.algebraMap_X).symm
  rw [hX]
  cases z with
  | finite x => rw [RatFunc.evalP1_algebraMap_finite, aeval_X]
  | infty => rw [RatFunc.evalP1_algebraMap_infty (by simp)]

private lemma hasNoCommonProjRoot_mvComp {F L : Type*} [Field F] [Field L] [Algebra F L]
    {P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin 2) F}
    (h1 : MvPolynomial.HasNoCommonProjRoot L P₁ Q₁)
    (h2 : MvPolynomial.HasNoCommonProjRoot L P₂ Q₂) :
    MvPolynomial.HasNoCommonProjRoot L
      (MvPolynomial.mvComp P₁ P₂ Q₂) (MvPolynomial.mvComp Q₁ P₂ Q₂) := by
  rw [MvPolynomial.hasNoCommonProjRoot_iff]
  intro z w hP hQ
  rw [MvPolynomial.aeval_mvComp] at hP hQ
  obtain ⟨hP₂, hQ₂⟩ := h1 _ _ hP hQ
  exact (MvPolynomial.hasNoCommonProjRoot_iff L P₂ Q₂).mp h2 z w hP₂ hQ₂

private lemma isRationalMapPair_homComp {F : Type*} [Field F]
    {d₁ d₂ : ℕ} {p₁ q₁ p₂ q₂ : F[X]}
    (h1 : Polynomial.IsRationalMapPair d₁ p₁ q₁)
    (h2 : Polynomial.IsRationalMapPair d₂ p₂ q₂) :
    Polynomial.IsRationalMapPair (d₁ * d₂)
      (Polynomial.homComp d₁ p₁ p₂ q₂) (Polynomial.homComp d₁ q₁ p₂ q₂) := by
  have hp : (Polynomial.homComp d₁ p₁ p₂ q₂).natDegree ≤ d₁ * d₂ :=
    Polynomial.natDegree_homComp_le d₁ p₁ h2.natDegree_left_le h2.natDegree_right_le
  have hq : (Polynomial.homComp d₁ q₁ p₂ q₂).natDegree ≤ d₁ * d₂ :=
    Polynomial.natDegree_homComp_le d₁ q₁ h2.natDegree_left_le h2.natDegree_right_le
  rw [Polynomial.isRationalMapPair_iff_hasNoCommonProjRoot (L := AlgebraicClosure F) hp hq,
    Polynomial.homogenize_homComp d₁ d₂ p₁ h2.natDegree_left_le h2.natDegree_right_le,
    Polynomial.homogenize_homComp d₁ d₂ q₁ h2.natDegree_left_le h2.natDegree_right_le]
  exact hasNoCommonProjRoot_mvComp
    (h1.hasNoCommonProjRoot (L := AlgebraicClosure F))
    (h2.hasNoCommonProjRoot (L := AlgebraicClosure F))

private lemma evalP1_homComp_pair {F L : Type*} [Field F] [Field L] [Algebra F L]
    {d₁ d₂ : ℕ} {p₁ q₁ p₂ q₂ : F[X]}
    (h2 : Polynomial.IsRationalMapPair d₂ p₂ q₂) (z : _root_.P1 L) :
    Polynomial.evalP1 L (d₁ * d₂)
        (Polynomial.homComp d₁ p₁ p₂ q₂) (Polynomial.homComp d₁ q₁ p₂ q₂) z =
      Polynomial.evalP1 L d₁ p₁ q₁ (Polynomial.evalP1 L d₂ p₂ q₂ z) := by
  rw [Polynomial.evalP1_def,
    Polynomial.homogenize_homComp d₁ d₂ p₁ h2.natDegree_left_le h2.natDegree_right_le,
    Polynomial.homogenize_homComp d₁ d₂ q₁ h2.natDegree_left_le h2.natDegree_right_le,
    MvPolynomial.homEvalP1_mvComp (Polynomial.isHomogeneous_homogenize p₁)
      (Polynomial.isHomogeneous_homogenize q₁) (h2.hasNoCommonProjRoot (L := L))]
  rfl

private lemma evalP1_pair_eq_of_algClosure {F : Type*} [Field F]
    {d₁ d₂ : ℕ} {p₁ q₁ p₂ q₂ : F[X]}
    (h1 : Polynomial.IsRationalMapPair d₁ p₁ q₁)
    (h2 : Polynomial.IsRationalMapPair d₂ p₂ q₂) (hq₂ : q₂ ≠ 0)
    (h : ∀ x : AlgebraicClosure F,
      Polynomial.evalP1 (AlgebraicClosure F) d₁ p₁ q₁ (_root_.P1.finite x) =
        Polynomial.evalP1 (AlgebraicClosure F) d₂ p₂ q₂ (_root_.P1.finite x))
    (L : Type*) [Field L] [Algebra F L] (z : _root_.P1 L) :
    Polynomial.evalP1 L d₁ p₁ q₁ z = Polynomial.evalP1 L d₂ p₂ q₂ z := by
  classical
  let Ω := AlgebraicClosure F
  let f := algebraMap F Ω
  have hq₁ : q₁ ≠ 0 := by
    intro hq10
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (q₂.map f).roots.toFinset
    have hxq₂ : aeval x q₂ ≠ 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      intro hr
      exact hx (Multiset.mem_toFinset.mpr
        ((mem_roots (Polynomial.map_ne_zero hq₂)).mpr hr))
    have hx_eq := h x
    rw [Polynomial.evalP1_finite h1.natDegree_left_le h1.natDegree_right_le, hq10, map_zero,
      _root_.P1.mkHom_zero_right,
      Polynomial.evalP1_finite h2.natDegree_left_le h2.natDegree_right_le,
      _root_.P1.mkHom_of_ne_zero _ hxq₂] at hx_eq
    exact _root_.P1.infty_ne_finite _ hx_eq
  have hcross : p₁ * q₂ = p₂ * q₁ := by
    rw [← sub_eq_zero]
    by_contra hne
    let S : Finset Ω := (q₁.map f).roots.toFinset ∪ (q₂.map f).roots.toFinset ∪
      ((p₁ * q₂ - p₂ * q₁).map f).roots.toFinset
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
    have hx1 : x ∉ (q₁.map f).roots.toFinset := fun m ↦
      hx (Finset.mem_union_left _ (Finset.mem_union_left _ m))
    have hx2 : x ∉ (q₂.map f).roots.toFinset := fun m ↦
      hx (Finset.mem_union_left _ (Finset.mem_union_right _ m))
    have hx3 : x ∉ ((p₁ * q₂ - p₂ * q₁).map f).roots.toFinset := fun m ↦
      hx (Finset.mem_union_right _ m)
    have hxq₁ : aeval x q₁ ≠ 0 := fun hr ↦ hx1 <| Multiset.mem_toFinset.mpr
      ((mem_roots (Polynomial.map_ne_zero hq₁)).mpr (by rwa [aeval_def, eval₂_eq_eval_map] at hr))
    have hxq₂ : aeval x q₂ ≠ 0 := fun hr ↦ hx2 <| Multiset.mem_toFinset.mpr
      ((mem_roots (Polynomial.map_ne_zero hq₂)).mpr (by rwa [aeval_def, eval₂_eq_eval_map] at hr))
    have hx_eq := h x
    rw [Polynomial.evalP1_finite h1.natDegree_left_le h1.natDegree_right_le,
      Polynomial.evalP1_finite h2.natDegree_left_le h2.natDegree_right_le,
      _root_.P1.mkHom_of_ne_zero _ hxq₁, _root_.P1.mkHom_of_ne_zero _ hxq₂, _root_.P1.finite_inj,
      div_eq_div_iff hxq₁ hxq₂] at hx_eq
    have hroot3 : aeval x (p₁ * q₂ - p₂ * q₁) = 0 := by
      simp only [map_sub, map_mul, hx_eq, sub_self]
    exact hx3 <| Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero hne)).mpr
      (by rwa [aeval_def, eval₂_eq_eval_map] at hroot3))
  have hrat : algebraMap F[X] (RatFunc F) p₁ / algebraMap F[X] (RatFunc F) q₁ =
      algebraMap F[X] (RatFunc F) p₂ / algebraMap F[X] (RatFunc F) q₂ := by
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hq₁) (RatFunc.algebraMap_ne_zero hq₂),
      ← map_mul, ← map_mul, hcross]
  rw [← h1.max_natDegree, ← evalP1_div_of_isCoprime h1.isCoprime hq₁, hrat,
    evalP1_div_of_isCoprime h2.isCoprime hq₂, h2.max_natDegree]

end EvalP1Helpers

section LattesMapSection

variable {F : Type*} [Field F] (E : _root_.WeierstrassCurve F) [E.IsElliptic]

/-- Over an intermediate extension `F → K → L`, evaluating `lattesRatFunc (E.baseChange K) hd` on
$\mathbb{P}^1(L)$ agrees with evaluating `lattesRatFunc E hd` on $\mathbb{P}^1(L)$. -/
theorem evalP1_lattesRatFunc_baseChange {K L : Type*} [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] {d : ℤ} (hd : d ≠ 0)
    (z : _root_.P1 L) :
    (lattesRatFunc (E.baseChange K) hd).evalP1 L z = (lattesRatFunc E hd).evalP1 L z := by
  set f := algebraMap F K
  have h_inj : nonZeroDivisors F[X] ≤ (nonZeroDivisors K[X]).comap (mapRingHom f) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective _ f.injective)
  have hmap : RatFunc.mapRingHom (mapRingHom f) h_inj (lattesRatFunc E hd) =
      lattesRatFunc (E.baseChange K) hd := by
    rw [lattesRatFunc_eq_div, lattesRatFunc_eq_div, RatFunc.coe_mapRingHom_eq_coe_map,
      RatFunc.map_apply_div, Polynomial.coe_mapRingHom]
    simp [f, _root_.WeierstrassCurve.baseChange, _root_.WeierstrassCurve.map_Φ,
      _root_.WeierstrassCurve.map_ΨSq]
  rw [← hmap]
  exact evalP1_mapRingHom (lattesRatFunc E hd) z

/-- Projective Lattès map $\mathcal{L}_{E, d, L} : \mathbb{P}^1(L) \to \mathbb{P}^1(L)$ attached
to multiplication by $d \in \mathbb{Z}$ on an elliptic Weierstrass curve $E / F$ over an extension
$L / F$: constant at $\infty$ for $d = 0$, and given by `RatFunc.evalP1 L (lattesRatFunc E hd)`
for $d \ne 0$. -/
noncomputable def lattesMap (d : ℤ) (L : Type*) [Field L] [Algebra F L] :
    _root_.P1 L → _root_.P1 L :=
  if hd : d = 0 then fun _ ↦ _root_.P1.infty else (lattesRatFunc E hd).evalP1 L

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.lattesMap`. -/
lemma lattesMap_def (d : ℤ) (L : Type*) [Field L] [Algebra F L] :
    lattesMap E d L =
      if hd : d = 0 then fun _ ↦ _root_.P1.infty else (lattesRatFunc E hd).evalP1 L := by rfl

/-- At $d = 0$, the Lattès map sends every point of $\mathbb{P}^1(L)$ to $\infty$. -/
@[simp, grind =] lemma lattesMap_zero (L : Type*) [Field L] [Algebra F L] (z : _root_.P1 L) :
    lattesMap E 0 L z = _root_.P1.infty := by
  simp [lattesMap_def]

/-- For $d \ne 0$, the Lattès map `lattesMap E d L` coincides with projective evaluation of
`lattesRatFunc E hd`. -/
lemma lattesMap_of_ne_zero {d : ℤ} (hd : d ≠ 0) (L : Type*) [Field L] [Algebra F L] :
    lattesMap E d L = (lattesRatFunc E hd).evalP1 L := by
  simp [lattesMap_def, hd]

/-- Negating $d$ leaves the Lattès map `lattesMap E d L` unchanged. -/
@[simp, grind =] lemma lattesMap_neg (d : ℤ) (L : Type*) [Field L] [Algebra F L]
    (z : _root_.P1 L) :
    lattesMap E (-d) L z = lattesMap E d L z := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [lattesMap_of_ne_zero E (neg_ne_zero.mpr hd), lattesMap_of_ne_zero E hd, lattesRatFunc_neg]

/-- At $d = 1$, the Lattès map is the identity on $\mathbb{P}^1(L)$. -/
@[simp, grind =] lemma lattesMap_one (L : Type*) [Field L] [Algebra F L] (z : _root_.P1 L) :
    lattesMap E 1 L z = z := by
  rw [lattesMap_of_ne_zero E one_ne_zero, lattesRatFunc_one]
  exact evalP1_X z

/-- Every Lattès map `lattesMap E d L` fixes $\infty \in \mathbb{P}^1(L)$. -/
@[simp, grind =] lemma lattesMap_infty (d : ℤ) (L : Type*) [Field L] [Algebra F L] :
    lattesMap E d L _root_.P1.infty = _root_.P1.infty := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [lattesMap_of_ne_zero E hd]
    exact evalP1_infty_of_natDegree_denom_lt (natDegree_denom_lt_natDegree_num_lattesRatFunc E hd)

/-- **Semiconjugacy of the Lattès map with multiplication by $d$**: for every $d \in \mathbb{Z}$
and every $L$-point $P$ of $E$, `lattesMap E d L (Affine.Point.xP1 P) = Affine.Point.xP1 (d • P)`.
-/
theorem lattesMap_xP1 {L : Type*} [Field L] [Algebra F L] [DecidableEq L] (d : ℤ)
    (P : (E.baseChange L).toAffine.Point) :
    lattesMap E d L (Affine.Point.xP1 P) = Affine.Point.xP1 (d • P) := by
  by_cases hd : d = 0
  · subst hd
    rw [lattesMap_zero, zero_smul, Affine.Point.xP1_zero]
  · rw [lattesMap_of_ne_zero E hd,
      ← evalP1_lattesRatFunc_baseChange E (K := L) hd (Affine.Point.xP1 P)]
    cases P with
    | zero =>
      rw [← _root_.WeierstrassCurve.Affine.Point.zero_def, smul_zero, Affine.Point.xP1_zero]
      exact evalP1_infty_of_natDegree_denom_lt
        (natDegree_denom_lt_natDegree_num_lattesRatFunc (E.baseChange L) hd)
    | some x y hns =>
      set EL := E.baseChange L
      set φ := mulByIntIsogenyOfNeZero EL.toAffine hd
      have hφ_x : φ.xRatFunc = lattesRatFunc EL hd := (lattesRatFunc_def EL hd).symm
      have hpt : (Hom.ofIsogeny φ).pointMap (_root_.WeierstrassCurve.Affine.Point.some x y hns) =
          d • (_root_.WeierstrassCurve.Affine.Point.some x y hns : EL.toAffine.Point) := by
        rw [ofIsogeny_mulByIntIsogeny, Hom.zsmul_pointMap, Hom.id_pointMap]
      have hnum_le : φ.xRatFunc.num.natDegree ≤ φ.xRatFunc.natDegree := by
        rw [RatFunc.natDegree_def]
        exact le_max_left _ _
      have hden_le : φ.xRatFunc.denom.natDegree ≤ φ.xRatFunc.natDegree := by
        rw [RatFunc.natDegree_def]
        exact le_max_right _ _
      rw [Affine.Point.xP1_some, ← hφ_x, RatFunc.evalP1_def,
        Polynomial.evalP1_finite hnum_le hden_le]
      simp only [Polynomial.coe_aeval_eq_eval]
      by_cases hden : φ.xRatFunc.denom.eval x = 0
      · have h0 :
            d • (_root_.WeierstrassCurve.Affine.Point.some x y hns : EL.toAffine.Point) = 0 := by
          rw [← hpt]
          exact (pointMap_ofIsogeny_some_eq_zero_iff hns).mpr hden
        rw [hden, _root_.P1.mkHom_zero_right, h0, Affine.Point.xP1_zero]
      · have hne :
            d • (_root_.WeierstrassCurve.Affine.Point.some x y hns : EL.toAffine.Point) ≠ 0 := by
          rw [← hpt]
          exact (pointMap_ofIsogeny_some_eq_zero_iff hns).not.mpr hden
        have hxcoord :
            _root_.WeierstrassCurve.Affine.Point.xCoord
              (d • (_root_.WeierstrassCurve.Affine.Point.some x y hns : EL.toAffine.Point)) =
              φ.xRatFunc.num.eval x / φ.xRatFunc.denom.eval x := by
          rw [← hpt]
          exact xCoord_pointMap_ofIsogeny_some hns hden
        rw [_root_.P1.mkHom_of_ne_zero _ hden, ← hxcoord]
        conv_rhs => rw [← _root_.WeierstrassCurve.Affine.Point.some_coords hne]
        rw [Affine.Point.xP1_some]

/-- Semiconjugacy of `lattesMap E d F` with `d • P` on points $P \in E(F)$ over the base field
$F$ itself. -/
theorem lattesMap_self_xP1 [DecidableEq F] (d : ℤ) (P : E.toAffine.Point) :
    lattesMap E d F (Affine.Point.xP1 P) = Affine.Point.xP1 (d • P) := by
  have hx :
      Affine.Point.xP1 P =
        Affine.Point.xP1 (_root_.WeierstrassCurve.Affine.Point.equivBaseChangeSelf E.toAffine P) :=
    by
      cases P with
      | zero => simp [← _root_.WeierstrassCurve.Affine.Point.zero_def]
      | some x y h => simp [_root_.WeierstrassCurve.Affine.Point.equivBaseChangeSelf_some]
  have hdx :
      Affine.Point.xP1 (d • P) =
        Affine.Point.xP1
          (d • _root_.WeierstrassCurve.Affine.Point.equivBaseChangeSelf E.toAffine P) := by
    rw [← map_zsmul]
    cases d • P with
    | zero => simp [← _root_.WeierstrassCurve.Affine.Point.zero_def]
    | some x y h => simp [_root_.WeierstrassCurve.Affine.Point.equivBaseChangeSelf_some]
  rw [hx, hdx]
  exact lattesMap_xP1 E d (_root_.WeierstrassCurve.Affine.Point.equivBaseChangeSelf E.toAffine P)

/-- Naturality of `PaperLib.WeierstrassCurve.lattesMap` along any $F$-algebra homomorphism
$f : L \to_F M$. -/
theorem lattesMap_map {L M : Type*} [Field L] [Algebra F L] [Field M] [Algebra F M]
    (f : L →ₐ[F] M) (d : ℤ) (z : _root_.P1 L) :
    _root_.P1.map f (lattesMap E d L z) = lattesMap E d M (_root_.P1.map f z) := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [lattesMap_of_ne_zero E hd, lattesMap_of_ne_zero E hd]
    exact evalP1_map_algHom f (lattesRatFunc E hd) z

/-- Base-change invariance of `PaperLib.WeierstrassCurve.lattesMap` along `F → K → L`. -/
theorem lattesMap_baseChange {K L : Type*} [Field K] [Algebra F K] [Field L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] (d : ℤ) (z : _root_.P1 L) :
    lattesMap (E.baseChange K) d L z = lattesMap E d L z := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [lattesMap_of_ne_zero _ hd, lattesMap_of_ne_zero _ hd]
    exact evalP1_lattesRatFunc_baseChange E hd z

/-- **Multiplicativity of Lattès maps**: $\mathcal{L}_{E, d e, L} = \mathcal{L}_{E, d, L} \circ
\mathcal{L}_{E, e, L}$ for all integers $d, e \in \mathbb{Z}$ and every field extension $L / F$.
-/
theorem lattesMap_mul (d e : ℤ) (L : Type*) [Field L] [Algebra F L] :
    lattesMap E (d * e) L = lattesMap E d L ∘ lattesMap E e L := by
  by_cases hd : d = 0
  · subst hd
    funext z
    simp
  by_cases he : e = 0
  · subst he
    funext z
    simp
  have hde : d * e ≠ 0 := mul_ne_zero hd he
  let φ := lattesRatFunc E hd
  let ψ := lattesRatFunc E he
  let χ := lattesRatFunc E hde
  let P := Polynomial.homComp φ.natDegree φ.num ψ.num ψ.denom
  let Q := Polynomial.homComp φ.natDegree φ.denom ψ.num ψ.denom
  have hpair_comp : Polynomial.IsRationalMapPair (φ.natDegree * ψ.natDegree) P Q :=
    isRationalMapPair_homComp (RatFunc.isRationalMapPair_num_denom φ)
      (RatFunc.isRationalMapPair_num_denom ψ)
  have hpair_χ : Polynomial.IsRationalMapPair χ.natDegree χ.num χ.denom :=
    RatFunc.isRationalMapPair_num_denom χ
  have hAlg : ∀ x : AlgebraicClosure F,
      Polynomial.evalP1 (AlgebraicClosure F) (φ.natDegree * ψ.natDegree) P Q (_root_.P1.finite x) =
        Polynomial.evalP1 (AlgebraicClosure F) χ.natDegree χ.num χ.denom (_root_.P1.finite x) := by
    classical
    intro x
    obtain ⟨pt, hpt⟩ :=
      exists_xP1_eq_of_isAlgClosed (L := AlgebraicClosure F) E (_root_.P1.finite x)
    rw [evalP1_homComp_pair (RatFunc.isRationalMapPair_num_denom ψ), ← RatFunc.evalP1_def,
      ← RatFunc.evalP1_def, ← RatFunc.evalP1_def, ← lattesMap_of_ne_zero E hd,
      ← lattesMap_of_ne_zero E he, ← lattesMap_of_ne_zero E hde, ← hpt,
      lattesMap_xP1 E e pt, lattesMap_xP1 E d (e • pt), lattesMap_xP1 E (d * e) pt, mul_smul]
  funext z
  rw [Function.comp_apply, lattesMap_of_ne_zero E hde, lattesMap_of_ne_zero E hd,
    lattesMap_of_ne_zero E he, RatFunc.evalP1_def, RatFunc.evalP1_def, RatFunc.evalP1_def,
    ← evalP1_homComp_pair (RatFunc.isRationalMapPair_num_denom ψ) z]
  exact (evalP1_pair_eq_of_algClosure hpair_comp hpair_χ χ.denom_ne_zero hAlg L z).symm

/-- **Iteration law for Lattès maps**: $\mathcal{L}_{E, d, L}^{[n]} = \mathcal{L}_{E, d^n, L}$
for every $d \in \mathbb{Z}$, $n \in \mathbb{N}$, and field extension $L / F$. -/
theorem lattesMap_iterate (d : ℤ) (n : ℕ) (L : Type*) [Field L] [Algebra F L] :
    (lattesMap E d L)^[n] = lattesMap E (d ^ n) L := by
  induction n with
  | zero =>
    funext z
    simp
  | succ n ih =>
    rw [Function.iterate_succ', ih, pow_succ', ← lattesMap_mul E]

end LattesMapSection

section VarChangeHelper

private lemma evalP1_affineVarChange_pair {F M : Type*} [Field F] [Field M] [Algebra F M]
    (V : VariableChange F) (w : _root_.P1 M) :
    Polynomial.evalP1 M 1 (C ((V.u : F) ^ 2) * X + C V.r) 1 w =
      PaperLib.P1.affineVarChange V M w := by
  set μ_poly : F[X] := C ((V.u : F) ^ 2) * X + C V.r
  have hμ_deg : μ_poly.natDegree = 1 := by
    dsimp only [μ_poly]
    compute_degree!
  cases w with
  | finite x =>
    rw [Polynomial.evalP1_finite (by rw [hμ_deg]) (by simp), PaperLib.P1.affineVarChange_finite]
    simp only [μ_poly, map_add, map_mul, aeval_C, aeval_X, map_one, _root_.P1.mkHom_one, map_pow]
  | infty =>
    rw [Polynomial.evalP1_infty, PaperLib.P1.affineVarChange_infty]
    have h1 : (1 : F[X]).coeff 1 = 0 := by rw [coeff_one]; simp
    have hlc : μ_poly.coeff 1 = (V.u : F) ^ 2 := by
      dsimp only [μ_poly]
      compute_degree!
    rw [h1, hlc, map_zero, _root_.P1.mkHom_zero_right]

end VarChangeHelper

section VariableChangeEquiv

variable {F : Type*} [Field F] (E : _root_.WeierstrassCurve F) [E.IsElliptic]

/-- **Variable-change equivariance of Lattès maps**: for any admissible Weierstrass change of
variables $C$ over $F$, `PaperLib.P1.affineVarChange C L` conjugates $(C \cdot E)$'s Lattès map
to $E$'s Lattès map. -/
theorem lattesMap_variableChange (C : VariableChange F) (d : ℤ) (L : Type*) [Field L]
    [Algebra F L] (z : _root_.P1 L) :
    PaperLib.P1.affineVarChange C L (lattesMap (C • E) d L z) =
      lattesMap E d L (PaperLib.P1.affineVarChange C L z) := by
  by_cases hd : d = 0
  · subst hd; simp
  · let μ_poly : F[X] := Polynomial.C ((C.u : F) ^ 2) * Polynomial.X + Polynomial.C C.r
    have hμ_deg : μ_poly.natDegree = 1 := by
      dsimp only [μ_poly]
      compute_degree!
    have hμ_pair : Polynomial.IsRationalMapPair 1 μ_poly 1 := by
      rw [Polynomial.isRationalMapPair_iff]
      refine ⟨Or.inr one_ne_zero, by simp [hμ_deg], isCoprime_one_right⟩
    let φ := lattesRatFunc (C • E) hd
    let ψ := lattesRatFunc E hd
    let P₁ := Polynomial.homComp 1 μ_poly φ.num φ.denom
    let Q₁ := Polynomial.homComp 1 1 φ.num φ.denom
    let P₂ := Polynomial.homComp ψ.natDegree ψ.num μ_poly 1
    let Q₂ := Polynomial.homComp ψ.natDegree ψ.denom μ_poly 1
    have hpair₁ : Polynomial.IsRationalMapPair (1 * φ.natDegree) P₁ Q₁ :=
      isRationalMapPair_homComp hμ_pair (RatFunc.isRationalMapPair_num_denom φ)
    have hpair₂ : Polynomial.IsRationalMapPair (ψ.natDegree * 1) P₂ Q₂ :=
      isRationalMapPair_homComp (RatFunc.isRationalMapPair_num_denom ψ) hμ_pair
    have hQ₂_ne : Q₂ ≠ 0 := by
      have hQ₂_hom : Polynomial.homComp ψ.natDegree ψ.denom μ_poly 1 = ψ.denom.comp μ_poly :=
        Polynomial.homComp_one_right (by rw [RatFunc.natDegree_def]; exact le_max_right _ _) _
      dsimp only [Q₂]
      rw [hQ₂_hom]
      intro hcomp0
      have h0 : μ_poly.natDegree = 0 := by
        have hcomp := (Polynomial.comp_eq_zero_iff.mp hcomp0).resolve_left ψ.denom_ne_zero
        have h1 := congrArg natDegree hcomp.2
        rwa [natDegree_C] at h1
      rw [hμ_deg] at h0
      exact one_ne_zero h0
    have hAlg : ∀ x : AlgebraicClosure F,
        Polynomial.evalP1 (AlgebraicClosure F) (1 * φ.natDegree) P₁ Q₁ (_root_.P1.finite x) =
          Polynomial.evalP1 (AlgebraicClosure F) (ψ.natDegree * 1) P₂ Q₂ (_root_.P1.finite x) := by
      classical
      intro x
      obtain ⟨pt, hpt⟩ :=
        exists_xP1_eq_of_isAlgClosed (L := AlgebraicClosure F) (C • E) (_root_.P1.finite x)
      rw [evalP1_homComp_pair (RatFunc.isRationalMapPair_num_denom φ),
        evalP1_homComp_pair hμ_pair, evalP1_affineVarChange_pair, evalP1_affineVarChange_pair,
        ← RatFunc.evalP1_def, ← RatFunc.evalP1_def, ← lattesMap_of_ne_zero (C • E) hd,
        ← lattesMap_of_ne_zero E hd, ← hpt, lattesMap_xP1 (C • E) d pt,
        Affine.Point.affineVarChange_xP1, map_zsmul, Affine.Point.affineVarChange_xP1,
        lattesMap_xP1 E d (E.pointEquivVariableChange (AlgebraicClosure F) C pt)]
    rw [← evalP1_affineVarChange_pair C (lattesMap (C • E) d L z),
      ← evalP1_affineVarChange_pair C z, lattesMap_of_ne_zero (C • E) hd,
      lattesMap_of_ne_zero E hd, RatFunc.evalP1_def, RatFunc.evalP1_def,
      ← evalP1_homComp_pair (RatFunc.isRationalMapPair_num_denom φ) z,
      ← evalP1_homComp_pair hμ_pair z]
    exact evalP1_pair_eq_of_algClosure hpair₁ hpair₂ hQ₂_ne hAlg L z

end VariableChangeEquiv

end LattesRatFuncAndMap

section Witnesses

open Polynomial

/-- The elliptic curve $E_{\mathrm{wit}} : y^2 = x^3 + x$ over $\mathbb{Q}$ (`a₄ = 1`, other
coefficients $0$), having discriminant $\Delta = -64 \ne 0$. -/
def lattesWitnessCurve : _root_.WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 0⟩

/-- `lattesWitnessCurve` ($y^2 = x^3 + x$) is elliptic over $\mathbb{Q}$. -/
instance isElliptic_lattesWitnessCurve : lattesWitnessCurve.IsElliptic := by
  rw [isElliptic_iff]
  have hΔ : lattesWitnessCurve.Δ = -64 := by
    simp [lattesWitnessCurve, Δ, b₂, b₄, b₆, b₈]
    norm_num
  rw [hΔ]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private lemma Φ_two_lattesWitnessCurve :
    lattesWitnessCurve.Φ 2 = X ^ 4 - C 2 * X ^ 2 + 1 := by
  rw [Φ_two]
  have hb₄ : lattesWitnessCurve.b₄ = 2 := by simp [lattesWitnessCurve, b₄]
  have hb₆ : lattesWitnessCurve.b₆ = 0 := by simp [lattesWitnessCurve, b₆]
  have hb₈ : lattesWitnessCurve.b₈ = -1 := by simp [lattesWitnessCurve, b₈]
  rw [hb₄, hb₆, hb₈]
  simp [C_1, sub_eq_add_neg]

private lemma ΨSq_two_lattesWitnessCurve :
    lattesWitnessCurve.ΨSq 2 = C 4 * X ^ 3 + C 4 * X := by
  rw [ΨSq_two, Ψ₂Sq]
  have hb₂ : lattesWitnessCurve.b₂ = 0 := by simp [lattesWitnessCurve, b₂]
  have hb₄ : lattesWitnessCurve.b₄ = 2 := by simp [lattesWitnessCurve, b₄]
  have hb₆ : lattesWitnessCurve.b₆ = 0 := by simp [lattesWitnessCurve, b₆]
  rw [hb₂, hb₄, hb₆]
  simp only [map_zero, zero_mul, add_zero]
  norm_num

private lemma lattesMap_two_lattesWitnessCurve_finite (x : ℚ) :
    lattesMap lattesWitnessCurve 2 ℚ (_root_.P1.finite x) =
      _root_.P1.mkHom (x ^ 4 - 2 * x ^ 2 + 1) (4 * x ^ 3 + 4 * x) := by
  have hd : (2 : ℤ) ≠ 0 := by decide
  rw [lattesMap_of_ne_zero _ hd, lattesRatFunc_eq_div,
    evalP1_div_of_isCoprime (lattesWitnessCurve.isCoprime_Φ_ΨSq 2
      lattesWitnessCurve.isUnit_Δ.ne_zero)
      (lattesWitnessCurve.ΨSq_ne_zero_of_Δ_ne_zero lattesWitnessCurve.isUnit_Δ.ne_zero hd)]
  have hdegΦ : (lattesWitnessCurve.Φ 2).natDegree ≤ 4 := by rw [natDegree_Φ]; norm_num
  have hdegΨ : (lattesWitnessCurve.ΨSq 2).natDegree ≤ 4 :=
    (lattesWitnessCurve.natDegree_ΨSq_le 2).trans (by norm_num)
  have hmax : max (lattesWitnessCurve.Φ 2).natDegree (lattesWitnessCurve.ΨSq 2).natDegree = 4 := by
    rw [natDegree_Φ]; norm_num
  rw [hmax, Polynomial.evalP1_finite hdegΦ hdegΨ, Φ_two_lattesWitnessCurve,
    ΨSq_two_lattesWitnessCurve]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_C, aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- At $d = 2$, the Lattès rational function of $y^2 = x^3 + x$ over $\mathbb{Q}$ is
$(X^4 - 2 X^2 + 1) / (4 X^3 + 4 X)$. -/
theorem lattesRatFunc_two_lattesWitnessCurve :
    lattesRatFunc lattesWitnessCurve (by decide : (2 : ℤ) ≠ 0) =
      (RatFunc.X ^ 4 - 2 * RatFunc.X ^ 2 + 1) / (4 * RatFunc.X ^ 3 + 4 * RatFunc.X) := by
  rw [lattesRatFunc_eq_div, Φ_two_lattesWitnessCurve, ΨSq_two_lattesWitnessCurve]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  norm_num

/-- The Lattès rational function of $y^2 = x^3 + x$ at $d = 2$ has degree $4$. -/
theorem natDegree_lattesRatFunc_two_lattesWitnessCurve :
    (lattesRatFunc lattesWitnessCurve (by decide : (2 : ℤ) ≠ 0)).natDegree = 4 := by
  rw [natDegree_lattesRatFunc]
  norm_num

/-- For $y^2 = x^3 + x$ over $\mathbb{Q}$ at $d = 2$, $\mathcal{L}_{E, 2}(\iota(1)) = \iota(0)$. -/
theorem lattesMap_two_lattesWitnessCurve_finite_one :
    lattesMap lattesWitnessCurve 2 ℚ (_root_.P1.finite 1) = _root_.P1.finite 0 := by
  rw [lattesMap_two_lattesWitnessCurve_finite]
  norm_num [_root_.P1.mkHom_of_ne_zero]

/-- For $y^2 = x^3 + x$ over $\mathbb{Q}$ at $d = 2$,
$\mathcal{L}_{E, 2}(\iota(2)) = \iota(9 / 40)$. -/
theorem lattesMap_two_lattesWitnessCurve_finite_two :
    lattesMap lattesWitnessCurve 2 ℚ (_root_.P1.finite 2) = _root_.P1.finite (9 / 40) := by
  rw [lattesMap_two_lattesWitnessCurve_finite]
  norm_num [_root_.P1.mkHom_of_ne_zero]

/-- On $y^2 = x^3 + x$ over $\mathbb{Q}$, the $2$-torsion point $(0, 0)$ satisfies
$\mathcal{L}_{E, 2}(\iota(0)) = \infty$. -/
theorem lattesMap_two_lattesWitnessCurve_twoTorsion :
    let hns : lattesWitnessCurve.toAffine.Nonsingular 0 0 :=
      _root_.WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by
        rw [_root_.WeierstrassCurve.Affine.equation_iff]
        simp [lattesWitnessCurve])
    lattesMap lattesWitnessCurve 2 ℚ
        (Affine.Point.xP1 (_root_.WeierstrassCurve.Affine.Point.some 0 0 hns)) =
      _root_.P1.infty := by
  intro hns
  rw [lattesMap_self_xP1 lattesWitnessCurve 2 (_root_.WeierstrassCurve.Affine.Point.some 0 0 hns)]
  have h2 :
      (2 : ℤ) •
        (_root_.WeierstrassCurve.Affine.Point.some 0 0 hns : lattesWitnessCurve.toAffine.Point) =
        0 := by
    rw [two_zsmul, _root_.WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
    simp [_root_.WeierstrassCurve.Affine.negY, lattesWitnessCurve]
  rw [h2, Affine.Point.xP1_zero]

/-- At $d = 0$, the Lattès map of $y^2 = x^3 + x$ sends $\iota(2)$ to $\infty$. -/
theorem lattesMap_zero_lattesWitnessCurve_finite_two :
    lattesMap lattesWitnessCurve 0 ℚ (_root_.P1.finite 2) = _root_.P1.infty :=
  lattesMap_zero lattesWitnessCurve ℚ (_root_.P1.finite 2)

end Witnesses

end PaperLib.WeierstrassCurve
