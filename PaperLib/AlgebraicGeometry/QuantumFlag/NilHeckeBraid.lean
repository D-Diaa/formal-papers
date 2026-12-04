module

public import PaperLib.AlgebraicGeometry.QuantumFlag.NilHecke
public import TauCeti.GroupTheory.Coxeter.Matsumoto
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.RootSystem.BraidRelation

/-!
# Affine Nil-Hecke Braid Invariance, Matsumoto Operators, and Affine Schubert Classes

Let `P : RootPairing ι R M N` be a finite reduced crystallographic irreducible root pairing over an
Archimedean linearly ordered field `R` with simple base `b : P.Base`, and let `Λ ⊆ M` be a free
`R₀`-submodule satisfying `RootPairing.AffineNilHecke.IsWeightLattice R₀ P Λ`, building on
`PaperLib.AlgebraicGeometry.QuantumFlag.NilHecke`. Following Kostant–Kumar and Peterson–Lam,
this module establishes the affine braid relations for simple nil-Hecke generators, constructs the
reduced-word-independent basis operators `A_g`, and defines affine Schubert classes and the
integral equivariant homology module of the affine Grassmannian:

1. **Dihedral and affine Coxeter braid relations**: rank-two Kostant–Kumar braid identities for
   Coxeter orders `m = 2, 3, 4, 6`, identification of finite entries of `affineCoxeterMatrix P b`
   with finite Weyl reflection orders via wall-intersection points, and the general braid theorem
   `prod_map_nilHeckeGen_braidWord`.
2. **Matsumoto operators and nil-Hecke subring**: well-defined operators `nilHeckeElem`,
   reduced-word evaluation `nilHeckeWordProd_eq_nilHeckeElem`, non-reduced vanishing
   `nilHeckeWordProd_eq_zero_of_not_isReduced`, product rules `nilHeckeElem_mul`,
   `nilHeckeGen_mul_nilHeckeElem_of_isLeftDescent`, and
   `nilHeckeGen_mul_nilHeckeElem_of_not_isLeftDescent`, and the integral nil-Hecke subring
   `nilHeckeSubring` containing all `nilHeckeElem` and group basis elements
   `SkewMonoidAlgebra.single g 1`.
3. **Affine Schubert classes and equivariant Grassmannian homology**: classes
   `affineSchubertClass` (`ξ_u = A_u • η_0`), reduced-word subword expansion
   `affineSchubertClass_eq_sum_subword`, the `S`-submodule `affineGrassmannianHomology` spanned by
   `{ξ_u | IsGrassmannianCosetRep P b u}`, and the rational `A_2` witness
   `a2_affineSchubertClass_witness`.

## Main declarations

- `RootPairing.AffineNilHecke.prod_map_nilHeckeGen_braidWord`.
- `RootPairing.AffineNilHecke.nilHeckeElem`,
  `RootPairing.AffineNilHecke.nilHeckeWordProd_eq_nilHeckeElem`,
  `RootPairing.AffineNilHecke.nilHeckeWordProd_eq_zero_of_not_isReduced`,
  `RootPairing.AffineNilHecke.nilHeckeElem_mul`,
  `RootPairing.AffineNilHecke.nilHeckeGen_mul_nilHeckeElem_of_isLeftDescent`,
  `RootPairing.AffineNilHecke.nilHeckeGen_mul_nilHeckeElem_of_not_isLeftDescent`.
- `RootPairing.AffineNilHecke.nilHeckeSubring`,
  `RootPairing.AffineNilHecke.nilHeckeElem_mem_nilHeckeSubring`,
  `RootPairing.AffineNilHecke.single_mem_nilHeckeSubring`.
- `RootPairing.AffineNilHecke.affineSchubertClass`,
  `RootPairing.AffineNilHecke.affineSchubertClass_eq_nilHeckeWordProd_smul_etaZero`,
  `RootPairing.AffineNilHecke.affineSchubertClass_eq_sum_subword`.
- `RootPairing.AffineNilHecke.affineGrassmannianHomology`,
  `RootPairing.AffineNilHecke.affineSchubertClass_mem_affineGrassmannianHomology`,
  `RootPairing.AffineNilHecke.etaZero_mem_affineGrassmannianHomology`,
  `RootPairing.AffineNilHecke.a2_affineSchubertClass_witness`.
-/

public section

namespace RootPairing.AffineNilHecke

open Set CoxeterSystem TauCeti RootPairing.AffineCoxeter

/-! ### 1. Rank-two dihedral nil-Hecke braid relations -/

section PureModuleIdentities

private lemma add_smul_sub {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    {a b z : V} (h : a = b) (c : K) (hz : z = 0) : c • (a - b) + z = 0 := by
  rw [sub_eq_zero.mpr h, smul_zero, zero_add, hz]

private lemma abstract_braid_three {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {x y : K} {u0 u1 u2 v1 v2 v3 z0 z_s z_t z_st z_ts z_sts : V}
    (e0 : x • u0 = u1 - u2) (e1 : y • u1 = v1 - v2) (e2 : (x + y) • u2 = v1 - v3)
    (e3 : x • v1 = z0 - z_s) (e4 : (x + y) • v2 = z_t - z_ts) (e5 : y • v3 = z_st - z_sts) :
    (x * (x + y) * y) • u0 = z0 - z_s - z_t + z_st + z_ts - z_sts := by
  rw [← sub_eq_zero, ← add_smul_sub e0 (x * y + y ^ 2) <|
    add_smul_sub e1 (x + y) <| add_smul_sub e2 (-y) <|
    add_smul_sub e3 (1 : K) <| add_smul_sub e4 (-1 : K) <|
    add_smul_sub e5 (1 : K) rfl]
  module

private lemma abstract_braid_four_lhs {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {x y : K} {u0 u1 u2 v1 v2 v3 q1 q2 q3 q4 z0 z_s z_t z_st z_ts z_sts z_tst z_4 : V}
    (e0 : x • u0 = u1 - u2) (e1 : y • u1 = v1 - v2) (e2 : (2 * x + y) • u2 = v1 - v3)
    (e3 : x • v1 = q1 - q2) (e4 : (x + y) • v2 = q1 - q3) (e5 : (x + y) • v3 = q2 - q4)
    (e6 : y • q1 = z0 - z_t) (e7 : (2 * x + y) • q2 = z_s - z_st)
    (e8 : (2 * x + y) • q3 = z_ts - z_tst) (e9 : y • q4 = z_sts - z_4) :
    (x * (x + y) * (2 * x + y) * y) • u0 =
      z0 - z_s - z_t + z_st + z_ts - z_sts - z_tst + z_4 := by
  rw [← sub_eq_zero, ← add_smul_sub e0 (2 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3) <|
    add_smul_sub e1 (2 * x ^ 2 + 3 * x * y + y ^ 2) <|
    add_smul_sub e2 (-(x * y) - y ^ 2) <| add_smul_sub e3 (2 * x + 2 * y) <|
    add_smul_sub e4 (-2 * x - y) <| add_smul_sub e5 y <|
    add_smul_sub e6 (1 : K) <| add_smul_sub e7 (-1 : K) <|
    add_smul_sub e8 (1 : K) <| add_smul_sub e9 (-1 : K) rfl]
  module

private lemma abstract_braid_four_rhs {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {x y : K} {u0 u1 u2 v1 v2 v3 q1 q2 q3 q4 z0 z_t z_s z_ts z_st z_tst z_sts z_4 : V}
    (e0 : y • u0 = u1 - u2) (e1 : x • u1 = v1 - v2) (e2 : (x + y) • u2 = v1 - v3)
    (e3 : y • v1 = q1 - q2) (e4 : (2 * x + y) • v2 = q1 - q3) (e5 : (2 * x + y) • v3 = q2 - q4)
    (e6 : x • q1 = z0 - z_s) (e7 : (x + y) • q2 = z_t - z_ts)
    (e8 : (x + y) • q3 = z_st - z_sts) (e9 : x • q4 = z_tst - z_4) :
    (x * (x + y) * (2 * x + y) * y) • u0 =
      z0 - z_t - z_s + z_ts + z_st - z_tst - z_sts + z_4 := by
  rw [← sub_eq_zero, ← add_smul_sub e0 (2 * x ^ 3 + 3 * x ^ 2 * y + x * y ^ 2) <|
    add_smul_sub e1 (2 * x ^ 2 + 3 * x * y + y ^ 2) <|
    add_smul_sub e2 (-2 * x ^ 2 - x * y) <| add_smul_sub e3 (2 * x + y) <|
    add_smul_sub e4 (-x - y) <| add_smul_sub e5 x <|
    add_smul_sub e6 (1 : K) <| add_smul_sub e7 (-1 : K) <|
    add_smul_sub e8 (1 : K) <| add_smul_sub e9 (-1 : K) rfl]
  module

private lemma abstract_braid_six_lhs {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {x y : K} {u0 u1 u2 v1 v2 v3 w1 w2 w3 w4 p1 p2 p3 p4 p5 q1 q2 q3 q4 q5 q6
      z0 z_s z_t z_st z_ts z_sts z_tst z_stst z_tsts z_ststs z_tstst z_6 : V}
    (e0 : x • u0 = u1 - u2) (e1 : y • u1 = v1 - v2) (e2 : (3 * x + y) • u2 = v1 - v3)
    (e3 : x • v1 = w1 - w2) (e4 : (x + y) • v2 = w1 - w3) (e5 : (2 * x + y) • v3 = w2 - w4)
    (e6 : y • w1 = p1 - p2) (e7 : (3 * x + y) • w2 = p1 - p3)
    (e8 : (3 * x + 2 * y) • w3 = p2 - p4) (e9 : (3 * x + 2 * y) • w4 = p3 - p5)
    (e10 : x • p1 = q1 - q2) (e11 : (x + y) • p2 = q1 - q3) (e12 : (2 * x + y) • p3 = q2 - q4)
    (e13 : (2 * x + y) • p4 = q3 - q5) (e14 : (x + y) • p5 = q4 - q6)
    (e15 : y • q1 = z0 - z_t) (e16 : (3 * x + y) • q2 = z_s - z_st)
    (e17 : (3 * x + 2 * y) • q3 = z_ts - z_tst) (e18 : (3 * x + 2 * y) • q4 = z_sts - z_stst)
    (e19 : (3 * x + y) • q5 = z_tsts - z_tstst) (e20 : y • q6 = z_ststs - z_6) :
    (x * (x + y) * (2 * x + y) * (3 * x + y) * (3 * x + 2 * y) * y) • u0 =
      z0 - z_s - z_t + z_st + z_ts - z_sts - z_tst +
        z_stst + z_tsts - z_ststs - z_tstst + z_6 := by
  rw [← sub_eq_zero, ← add_smul_sub e0
    (18 * x ^ 4 * y + 45 * x ^ 3 * y ^ 2 + 40 * x ^ 2 * y ^ 3 + 15 * x * y ^ 4 + 2 * y ^ 5) <|
    add_smul_sub e1
      (18 * x ^ 4 + 45 * x ^ 3 * y + 40 * x ^ 2 * y ^ 2 + 15 * x * y ^ 3 + 2 * y ^ 4) <|
    add_smul_sub e2 (-6 * x ^ 3 * y - 13 * x ^ 2 * y ^ 2 - 9 * x * y ^ 3 - 2 * y ^ 4) <|
    add_smul_sub e3 (18 * x ^ 3 + 39 * x ^ 2 * y + 27 * x * y ^ 2 + 6 * y ^ 3) <|
    add_smul_sub e4 (-18 * x ^ 3 - 27 * x ^ 2 * y - 13 * x * y ^ 2 - 2 * y ^ 3) <|
    add_smul_sub e5 (3 * x ^ 2 * y + 5 * x * y ^ 2 + 2 * y ^ 3) <|
    add_smul_sub e6 (12 * x ^ 2 + 14 * x * y + 4 * y ^ 2) <|
    add_smul_sub e7 (-6 * x ^ 2 - 10 * x * y - 4 * y ^ 2) <|
    add_smul_sub e8 (6 * x ^ 2 + 5 * x * y + y ^ 2) <| add_smul_sub e9 (-(x * y) - y ^ 2) <|
    add_smul_sub e10 (6 * x + 4 * y) <| add_smul_sub e11 (-6 * x - 3 * y) <|
    add_smul_sub e12 (3 * x + 3 * y) <| add_smul_sub e13 (-3 * x - y) <| add_smul_sub e14 y <|
    add_smul_sub e15 (1 : K) <| add_smul_sub e16 (-1 : K) <| add_smul_sub e17 (1 : K) <|
    add_smul_sub e18 (-1 : K) <| add_smul_sub e19 (1 : K) <| add_smul_sub e20 (-1 : K) rfl]
  module

private lemma abstract_braid_six_rhs {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {x y : K} {u0 u1 u2 v1 v2 v3 w1 w2 w3 w4 p1 p2 p3 p4 p5 q1 q2 q3 q4 q5 q6
      z0 z_t z_s z_ts z_st z_tst z_sts z_tsts z_stst z_tstst z_ststs z_6 : V}
    (e0 : y • u0 = u1 - u2) (e1 : x • u1 = v1 - v2) (e2 : (x + y) • u2 = v1 - v3)
    (e3 : y • v1 = w1 - w2) (e4 : (3 * x + y) • v2 = w1 - w3)
    (e5 : (3 * x + 2 * y) • v3 = w2 - w4)
    (e6 : x • w1 = p1 - p2) (e7 : (x + y) • w2 = p1 - p3)
    (e8 : (2 * x + y) • w3 = p2 - p4) (e9 : (2 * x + y) • w4 = p3 - p5)
    (e10 : y • p1 = q1 - q2) (e11 : (3 * x + y) • p2 = q1 - q3)
    (e12 : (3 * x + 2 * y) • p3 = q2 - q4)
    (e13 : (3 * x + 2 * y) • p4 = q3 - q5) (e14 : (3 * x + y) • p5 = q4 - q6)
    (e15 : x • q1 = z0 - z_s) (e16 : (x + y) • q2 = z_t - z_ts)
    (e17 : (2 * x + y) • q3 = z_st - z_sts) (e18 : (2 * x + y) • q4 = z_tst - z_tsts)
    (e19 : (x + y) • q5 = z_stst - z_ststs) (e20 : x • q6 = z_tstst - z_6) :
    (x * (x + y) * (2 * x + y) * (3 * x + y) * (3 * x + 2 * y) * y) • u0 =
      z0 - z_t - z_s + z_ts + z_st - z_tst - z_sts +
        z_tsts + z_stst - z_tstst - z_ststs + z_6 := by
  rw [← sub_eq_zero, ← add_smul_sub e0
    (18 * x ^ 5 + 45 * x ^ 4 * y + 40 * x ^ 3 * y ^ 2 + 15 * x ^ 2 * y ^ 3 + 2 * x * y ^ 4) <|
    add_smul_sub e1
      (18 * x ^ 4 + 45 * x ^ 3 * y + 40 * x ^ 2 * y ^ 2 + 15 * x * y ^ 3 + 2 * y ^ 4) <|
    add_smul_sub e2 (-18 * x ^ 4 - 27 * x ^ 3 * y - 13 * x ^ 2 * y ^ 2 - 2 * x * y ^ 3) <|
    add_smul_sub e3 (18 * x ^ 3 + 27 * x ^ 2 * y + 13 * x * y ^ 2 + 2 * y ^ 3) <|
    add_smul_sub e4 (-6 * x ^ 3 - 13 * x ^ 2 * y - 9 * x * y ^ 2 - 2 * y ^ 3) <|
    add_smul_sub e5 (6 * x ^ 3 + 5 * x ^ 2 * y + x * y ^ 2) <|
    add_smul_sub e6 (12 * x ^ 2 + 14 * x * y + 4 * y ^ 2) <|
    add_smul_sub e7 (-12 * x ^ 2 - 10 * x * y - 2 * y ^ 2) <|
    add_smul_sub e8 (3 * x ^ 2 + 5 * x * y + 2 * y ^ 2) <| add_smul_sub e9 (-3 * x ^ 2 - x * y) <|
    add_smul_sub e10 (4 * x + 2 * y) <| add_smul_sub e11 (-3 * x - 2 * y) <|
    add_smul_sub e12 (3 * x + y) <| add_smul_sub e13 (-x - y) <| add_smul_sub e14 x <|
    add_smul_sub e15 (1 : K) <| add_smul_sub e16 (-1 : K) <| add_smul_sub e17 (1 : K) <|
    add_smul_sub e18 (-1 : K) <| add_smul_sub e19 (1 : K) <| add_smul_sub e20 (-1 : K) rfl]
  module

end PureModuleIdentities

section BraidAndMatsumoto

variable (R₀ : Type*) {ι R M N : Type*} [CommRing R₀] [IsDomain R₀]
  [Field R] [Algebra R₀ R]
  [AddCommGroup M] [Module R M] [Module R₀ M] [IsScalarTower R₀ R M]
  [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (Λ : Submodule R₀ M) [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ]
  [Finite ι] [Nonempty ι] [LinearOrder R] [IsStrictOrderedRing R]
  [P.IsCrystallographic] (b : P.Base)

private noncomputable def gAct (w : P.affineWeylGroup)
    (X : SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup) :
    SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup :=
  SkewMonoidAlgebra.single w 1 * X

omit [Finite ι] [Nonempty ι] [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] in
private lemma gAct_one
    (X : SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup) :
    gAct R₀ P Λ 1 X = X := one_mul X

private lemma gAct_refl_nilHeckeGen (v : Option b.support)
    (Z : SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup) :
    gAct R₀ P Λ (affineSimpleRefl P b v) (nilHeckeGen R₀ P Λ b v * Z) =
      gAct R₀ P Λ 1 (nilHeckeGen R₀ P Λ b v * Z) := by
  rw [gAct_one, gAct, nilHeckeGen_def, ← mul_assoc, mul_sub,
    SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single]
  simp only [one_mul, mul_one, affineSimpleRefl_mul_self, affineWeylGroup_smul_inv,
    affineSimpleRefl_smul_rootFrac_self, inv_neg, SkewMonoidAlgebra.single_neg]
  congr 1; abel

private lemma gAct_mul_refl_nilHeckeGen (w : P.affineWeylGroup) (v : Option b.support)
    (Z : SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup) :
    gAct R₀ P Λ (w * affineSimpleRefl P b v) (nilHeckeGen R₀ P Λ b v * Z) =
      gAct R₀ P Λ w (nilHeckeGen R₀ P Λ b v * Z) := by
  rw [gAct, show SkewMonoidAlgebra.single (w * affineSimpleRefl P b v)
      (1 : FractionRing (SymmetricAlgebra R₀ Λ)) =
    SkewMonoidAlgebra.single w 1 * SkewMonoidAlgebra.single (affineSimpleRefl P b v) 1 by
      rw [SkewMonoidAlgebra.single_mul_single, smul_one, mul_one], mul_assoc]
  change SkewMonoidAlgebra.single w 1 *
    gAct R₀ P Λ (affineSimpleRefl P b v) (nilHeckeGen R₀ P Λ b v * Z) = _
  rw [gAct_refl_nilHeckeGen, gAct_one, ← gAct]

omit [P.IsCrystallographic] in
private lemma peelW (w : P.affineWeylGroup) (a : Option b.support)
    (Y : SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup)
    {rt : FractionRing (SymmetricAlgebra R₀ Λ)}
    (hrt : w • rootFrac R₀ P Λ (b.affineSimpleRootIndex a) = rt) :
    rt • gAct R₀ P Λ w (nilHeckeGen R₀ P Λ b a * Y) =
      gAct R₀ P Λ w Y - gAct R₀ P Λ (w * affineSimpleRefl P b a) Y := by
  subst hrt
  have hc : w • rootFrac R₀ P Λ (b.affineSimpleRootIndex a) *
      w • (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹ = 1 := by
    rw [← smul_mul', mul_inv_cancel₀ (rootFrac_ne_zero R₀ P Λ _), smul_one]
  rw [gAct, nilHeckeGen_def, ← mul_assoc, mul_sub, SkewMonoidAlgebra.single_mul_single,
    SkewMonoidAlgebra.single_mul_single, mul_one, one_mul, ← smul_mul_assoc, smul_sub,
    SkewMonoidAlgebra.smul_single, SkewMonoidAlgebra.smul_single]
  simp only [smul_eq_mul, hc, sub_mul]; rfl

omit [P.IsCrystallographic] in
private lemma peelOne (a : Option b.support)
    (Y : SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup) :
    rootFrac R₀ P Λ (b.affineSimpleRootIndex a) • gAct R₀ P Λ 1 (nilHeckeGen R₀ P Λ b a * Y) =
      gAct R₀ P Λ 1 Y - gAct R₀ P Λ (affineSimpleRefl P b a) Y := by
  simpa only [one_mul] using peelW R₀ P Λ b 1 a Y (one_smul _ _)

private lemma peelRefl (v u : Option b.support)
    (Z : SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup)
    {rt : FractionRing (SymmetricAlgebra R₀ Λ)}
    (hrt : affineSimpleRefl P b v • rootFrac R₀ P Λ (b.affineSimpleRootIndex u) = rt) :
    rt • gAct R₀ P Λ (affineSimpleRefl P b v)
        (nilHeckeGen R₀ P Λ b u * (nilHeckeGen R₀ P Λ b v * Z)) =
      gAct R₀ P Λ 1 (nilHeckeGen R₀ P Λ b v * Z) -
        gAct R₀ P Λ (affineSimpleRefl P b v * affineSimpleRefl P b u)
          (nilHeckeGen R₀ P Λ b v * Z) := by
  simpa only [gAct_refl_nilHeckeGen] using
    peelW R₀ P Λ b (affineSimpleRefl P b v) u (nilHeckeGen R₀ P Λ b v * Z) hrt

private lemma peelMulRefl (w : P.affineWeylGroup) (v u : Option b.support)
    (Z : SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup)
    {rt : FractionRing (SymmetricAlgebra R₀ Λ)}
    (hrt : (w * affineSimpleRefl P b v) • rootFrac R₀ P Λ (b.affineSimpleRootIndex u) = rt) :
    rt • gAct R₀ P Λ (w * affineSimpleRefl P b v)
        (nilHeckeGen R₀ P Λ b u * (nilHeckeGen R₀ P Λ b v * Z)) =
      gAct R₀ P Λ w (nilHeckeGen R₀ P Λ b v * Z) -
        gAct R₀ P Λ (w * affineSimpleRefl P b v * affineSimpleRefl P b u)
          (nilHeckeGen R₀ P Λ b v * Z) := by
  simpa only [gAct_mul_refl_nilHeckeGen] using
    peelW R₀ P Λ b (w * affineSimpleRefl P b v) u (nilHeckeGen R₀ P Λ b v * Z) hrt

omit [Algebra R₀ R] [IsScalarTower R₀ R M] [IsWeightLattice R₀ P Λ]
  [Finite ι] [Nonempty ι] [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] in
private lemma eq_of_smul_eq_smul {Δ : FractionRing (SymmetricAlgebra R₀ Λ)} (hΔ : Δ ≠ 0)
    {X Y : SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup}
    (h : Δ • X = Δ • Y) : X = Y := by
  rw [← one_smul (FractionRing (SymmetricAlgebra R₀ Λ)) X,
    ← one_smul (FractionRing (SymmetricAlgebra R₀ Λ)) Y,
    ← inv_mul_cancel₀ hΔ, mul_smul, mul_smul, h]

omit [Finite ι] [Nonempty ι] [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] in
private lemma affineWeylGroup_smul_ofNat (w : P.affineWeylGroup) (n : ℕ) [n.AtLeastTwo] :
    w • (OfNat.ofNat n : FractionRing (SymmetricAlgebra R₀ Λ)) = OfNat.ofNat n :=
  map_ofNat (MulSemiringAction.toRingHom P.affineWeylGroup _ w) n

private lemma dihedral_smul_rules {a c : Option b.support} {p q : ℤ}
    (hp : P.pairingIn ℤ (b.affineSimpleRootIndex c) (b.affineSimpleRootIndex a) = -p)
    (hq : P.pairingIn ℤ (b.affineSimpleRootIndex a) (b.affineSimpleRootIndex c) = -q) :
    let x := rootFrac R₀ P Λ (b.affineSimpleRootIndex a)
    let y := rootFrac R₀ P Λ (b.affineSimpleRootIndex c)
    affineSimpleRefl P b a • x = -x ∧
      affineSimpleRefl P b a • y = (p : FractionRing (SymmetricAlgebra R₀ Λ)) * x + y ∧
      affineSimpleRefl P b c • x = x + (q : FractionRing (SymmetricAlgebra R₀ Λ)) * y ∧
      affineSimpleRefl P b c • y = -y :=
  ⟨affineSimpleRefl_smul_rootFrac_self R₀ P Λ b a,
   by rw [affineSimpleRefl_smul_rootFrac, hp, Int.cast_neg]; ring,
   by rw [affineSimpleRefl_smul_rootFrac, hq, Int.cast_neg]; ring,
   affineSimpleRefl_smul_rootFrac_self R₀ P Λ b c⟩

private lemma nilHeckeGen_braid_two {a c : Option b.support}
    (h1 : P.pairingIn ℤ (b.affineSimpleRootIndex c) (b.affineSimpleRootIndex a) = 0)
    (h2 : P.pairingIn ℤ (b.affineSimpleRootIndex a) (b.affineSimpleRootIndex c) = 0)
    (hst : affineSimpleRefl P b a * affineSimpleRefl P b c =
      affineSimpleRefl P b c * affineSimpleRefl P b a) :
    nilHeckeGen R₀ P Λ b a * nilHeckeGen R₀ P Λ b c =
      nilHeckeGen R₀ P Λ b c * nilHeckeGen R₀ P Λ b a := by
  have hexp {u v : Option b.support}
      (hu : P.pairingIn ℤ (b.affineSimpleRootIndex v) (b.affineSimpleRootIndex u) = -(0 : ℤ))
      (hv : P.pairingIn ℤ (b.affineSimpleRootIndex u) (b.affineSimpleRootIndex v) = -(0 : ℤ)) :
      let x := rootFrac R₀ P Λ (b.affineSimpleRootIndex u)
      let y := rootFrac R₀ P Λ (b.affineSimpleRootIndex v)
      let s := affineSimpleRefl P b u; let t := affineSimpleRefl P b v
      (x * y) • (nilHeckeGen R₀ P Λ b u * (nilHeckeGen R₀ P Λ b v * 1)) =
        gAct R₀ P Λ 1 1 - gAct R₀ P Λ s 1 - gAct R₀ P Λ t 1 + gAct R₀ P Λ (s * t) 1 := by
    obtain ⟨_, hsy, _, _⟩ := dihedral_smul_rules R₀ P Λ b (a := u) (c := v) hu hv
    intro x y s t; have h_sy : s • y = y := by dsimp only [y, s]; rw [hsy]; push_cast; ring
    rw [← gAct_one R₀ P Λ (nilHeckeGen R₀ P Λ b u * (nilHeckeGen R₀ P Λ b v * 1)),
      mul_comm x y, mul_smul, peelOne R₀ P Λ b u (nilHeckeGen R₀ P Λ b v * 1),
      smul_sub, peelOne R₀ P Λ b v 1, peelW R₀ P Λ b s v 1 h_sy]; abel
  let x := rootFrac R₀ P Λ (b.affineSimpleRootIndex a)
  let y := rootFrac R₀ P Λ (b.affineSimpleRootIndex c)
  refine eq_of_smul_eq_smul R₀ P Λ
    (mul_ne_zero (rootFrac_ne_zero R₀ P Λ (b.affineSimpleRootIndex a))
      (rootFrac_ne_zero R₀ P Λ (b.affineSimpleRootIndex c))) ?_
  have lhs := hexp (u := a) (v := c) (by omega) (by omega)
  have rhs := hexp (u := c) (v := a) (by omega) (by omega)
  dsimp only at lhs rhs; rw [mul_one] at lhs rhs
  change (x * y) • _ = (x * y) • _; rw [lhs, mul_comm x y, rhs, hst]; abel

private lemma nilHeckeGen_braid_three {a c : Option b.support}
    (h1 : P.pairingIn ℤ (b.affineSimpleRootIndex c) (b.affineSimpleRootIndex a) = -1)
    (h2 : P.pairingIn ℤ (b.affineSimpleRootIndex a) (b.affineSimpleRootIndex c) = -1)
    (hsts : affineSimpleRefl P b a * affineSimpleRefl P b c * affineSimpleRefl P b a =
      affineSimpleRefl P b c * affineSimpleRefl P b a * affineSimpleRefl P b c) :
    nilHeckeGen R₀ P Λ b a * nilHeckeGen R₀ P Λ b c * nilHeckeGen R₀ P Λ b a =
      nilHeckeGen R₀ P Λ b c * nilHeckeGen R₀ P Λ b a * nilHeckeGen R₀ P Λ b c := by
  have hexp {u v : Option b.support}
      (hu : P.pairingIn ℤ (b.affineSimpleRootIndex v) (b.affineSimpleRootIndex u) = -(1 : ℤ))
      (hv : P.pairingIn ℤ (b.affineSimpleRootIndex u) (b.affineSimpleRootIndex v) = -(1 : ℤ)) :
      let x := rootFrac R₀ P Λ (b.affineSimpleRootIndex u)
      let y := rootFrac R₀ P Λ (b.affineSimpleRootIndex v)
      let s := affineSimpleRefl P b u; let t := affineSimpleRefl P b v
      (x * (x + y) * y) •
          (nilHeckeGen R₀ P Λ b u * (nilHeckeGen R₀ P Λ b v * (nilHeckeGen R₀ P Λ b u * 1))) =
        gAct R₀ P Λ 1 1 - gAct R₀ P Λ s 1 - gAct R₀ P Λ t 1 + gAct R₀ P Λ (s * t) 1 +
          gAct R₀ P Λ (t * s) 1 - gAct R₀ P Λ (s * t * s) 1 := by
    obtain ⟨hsx, hsy, htx, _⟩ := dihedral_smul_rules R₀ P Λ b (a := u) (c := v) hu hv
    intro x y s t; let A := nilHeckeGen R₀ P Λ b u; let C := nilHeckeGen R₀ P Λ b v
    have h_sy : s • y = x + y := by dsimp only [x, y, s]; rw [hsy]; push_cast; ring
    have h_tx : t • x = x + y := by dsimp only [x, y, t]; rw [htx]; push_cast; ring
    have h_stx : (s * t) • x = y := by rw [mul_smul, h_tx, smul_add, hsx, h_sy]; ring
    rw [← gAct_one R₀ P Λ (A * (C * (A * 1)))]
    exact abstract_braid_three
      (peelOne R₀ P Λ b u (C * (A * 1))) (peelOne R₀ P Λ b v (A * 1))
      (peelRefl R₀ P Λ b u v 1 h_sy) (peelOne R₀ P Λ b u 1)
      (peelW R₀ P Λ b t u 1 h_tx) (peelW R₀ P Λ b (s * t) u 1 h_stx)
  let x := rootFrac R₀ P Λ (b.affineSimpleRootIndex a)
  let y := rootFrac R₀ P Λ (b.affineSimpleRootIndex c)
  have hxy : x + y ≠ 0 := by
    obtain ⟨_, hsy, _, _⟩ :=
      dihedral_smul_rules R₀ P Λ b (a := a) (c := c) (p := 1) (q := 1) (by omega) (by omega)
    have hs : affineSimpleRefl P b a • y = x + y := by dsimp only [x, y]; rw [hsy]; push_cast; ring
    exact hs ▸ smul_rootFrac_ne_zero R₀ P Λ (affineSimpleRefl P b a) (b.affineSimpleRootIndex c)
  refine eq_of_smul_eq_smul R₀ P Λ (mul_ne_zero
    (mul_ne_zero (rootFrac_ne_zero R₀ P Λ (b.affineSimpleRootIndex a)) hxy)
    (rootFrac_ne_zero R₀ P Λ (b.affineSimpleRootIndex c))) ?_
  have lhs := hexp (u := a) (v := c) (by omega) (by omega)
  have rhs := hexp (u := c) (v := a) (by omega) (by omega)
  dsimp only at lhs rhs; rw [mul_one, ← mul_assoc] at lhs rhs
  change (x * (x + y) * y) • _ = (x * (x + y) * y) • _
  rw [lhs, show x * (x + y) * y = y * (y + x) * x by ring, rhs, hsts]; abel

private lemma nilHeckeGen_braid_four {a c : Option b.support}
    (hp : P.pairingIn ℤ (b.affineSimpleRootIndex c) (b.affineSimpleRootIndex a) = -2)
    (hq : P.pairingIn ℤ (b.affineSimpleRootIndex a) (b.affineSimpleRootIndex c) = -1)
    (hstst : affineSimpleRefl P b a * affineSimpleRefl P b c *
        affineSimpleRefl P b a * affineSimpleRefl P b c =
      affineSimpleRefl P b c * affineSimpleRefl P b a *
        affineSimpleRefl P b c * affineSimpleRefl P b a) :
    nilHeckeGen R₀ P Λ b a * nilHeckeGen R₀ P Λ b c *
        nilHeckeGen R₀ P Λ b a * nilHeckeGen R₀ P Λ b c =
      nilHeckeGen R₀ P Λ b c * nilHeckeGen R₀ P Λ b a *
        nilHeckeGen R₀ P Λ b c * nilHeckeGen R₀ P Λ b a := by
  obtain ⟨hsx, hsy, htx, hty⟩ :=
    dihedral_smul_rules R₀ P Λ b (a := a) (c := c) (p := 2) (q := 1) (by omega) (by omega)
  let x := rootFrac R₀ P Λ (b.affineSimpleRootIndex a)
  let y := rootFrac R₀ P Λ (b.affineSimpleRootIndex c)
  let s := affineSimpleRefl P b a; let t := affineSimpleRefl P b c
  let A := nilHeckeGen R₀ P Λ b a; let C := nilHeckeGen R₀ P Λ b c
  have h_sy : s • y = 2 * x + y := by dsimp only [x, y, s]; rw [hsy]; push_cast; ring
  have h_tx : t • x = x + y := by dsimp only [x, y, t]; rw [htx]; push_cast; ring
  have h_stx : (s * t) • x = x + y := by rw [mul_smul, h_tx, smul_add, hsx, h_sy]; ring
  have h_tsy : (t * s) • y = 2 * x + y := by
    rw [mul_smul, h_sy, smul_add, smul_mul', affineWeylGroup_smul_ofNat R₀ P Λ t 2, h_tx, hty]
    ring
  have h_stsy : (s * t * s) • y = y := by
    rw [mul_assoc, mul_smul, h_tsy, smul_add, smul_mul', affineWeylGroup_smul_ofNat R₀ P Λ s 2,
      hsx, h_sy]
    ring
  have h_tstx : (t * s * t) • x = x := by
    rw [mul_assoc, mul_smul, h_stx, smul_add, h_tx, hty]; ring
  let Δ := x * (x + y) * (2 * x + y) * y
  refine eq_of_smul_eq_smul R₀ P Λ (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (rootFrac_ne_zero R₀ P Λ (b.affineSimpleRootIndex a))
    (h_tx ▸ smul_rootFrac_ne_zero R₀ P Λ t (b.affineSimpleRootIndex a)))
    (h_sy ▸ smul_rootFrac_ne_zero R₀ P Λ s (b.affineSimpleRootIndex c)))
    (rootFrac_ne_zero R₀ P Λ (b.affineSimpleRootIndex c))) ?_
  have hlhs : Δ • (A * (C * (A * (C * 1)))) =
      gAct R₀ P Λ 1 1 - gAct R₀ P Λ s 1 - gAct R₀ P Λ t 1 + gAct R₀ P Λ (s * t) 1 +
        gAct R₀ P Λ (t * s) 1 - gAct R₀ P Λ (s * t * s) 1 - gAct R₀ P Λ (t * s * t) 1 +
        gAct R₀ P Λ (s * t * s * t) 1 := by
    rw [← gAct_one R₀ P Λ (A * (C * (A * (C * 1))))]
    exact abstract_braid_four_lhs
      (peelOne R₀ P Λ b a (C * (A * (C * 1)))) (peelOne R₀ P Λ b c (A * (C * 1)))
      (peelRefl R₀ P Λ b a c (C * 1) h_sy) (peelOne R₀ P Λ b a (C * 1))
      (peelRefl R₀ P Λ b c a 1 h_tx) (peelMulRefl R₀ P Λ b s c a 1 h_stx)
      (peelOne R₀ P Λ b c 1) (peelW R₀ P Λ b s c 1 h_sy)
      (peelW R₀ P Λ b (t * s) c 1 h_tsy) (peelW R₀ P Λ b (s * t * s) c 1 h_stsy)
  have hrhs : Δ • (C * (A * (C * (A * 1)))) =
      gAct R₀ P Λ 1 1 - gAct R₀ P Λ t 1 - gAct R₀ P Λ s 1 + gAct R₀ P Λ (t * s) 1 +
        gAct R₀ P Λ (s * t) 1 - gAct R₀ P Λ (t * s * t) 1 - gAct R₀ P Λ (s * t * s) 1 +
        gAct R₀ P Λ (t * s * t * s) 1 := by
    rw [← gAct_one R₀ P Λ (C * (A * (C * (A * 1))))]
    exact abstract_braid_four_rhs
      (peelOne R₀ P Λ b c (A * (C * (A * 1)))) (peelOne R₀ P Λ b a (C * (A * 1)))
      (peelRefl R₀ P Λ b c a (A * 1) h_tx) (peelOne R₀ P Λ b c (A * 1))
      (peelRefl R₀ P Λ b a c 1 h_sy) (peelMulRefl R₀ P Λ b t a c 1 h_tsy)
      (peelOne R₀ P Λ b a 1) (peelW R₀ P Λ b t a 1 h_tx)
      (peelW R₀ P Λ b (s * t) a 1 h_stx) (peelW R₀ P Λ b (t * s * t) a 1 h_tstx)
  rw [mul_one, ← mul_assoc, ← mul_assoc] at hlhs hrhs
  change Δ • (A * C * A * C) = Δ • (C * A * C * A); rw [hlhs, hrhs, hstst]; abel

private lemma dihedral_six_smul_orbit {a c : Option b.support}
    (hp : P.pairingIn ℤ (b.affineSimpleRootIndex c) (b.affineSimpleRootIndex a) = -3)
    (hq : P.pairingIn ℤ (b.affineSimpleRootIndex a) (b.affineSimpleRootIndex c) = -1) :
    let x := rootFrac R₀ P Λ (b.affineSimpleRootIndex a)
    let y := rootFrac R₀ P Λ (b.affineSimpleRootIndex c)
    let s := affineSimpleRefl P b a; let t := affineSimpleRefl P b c
    s • y = 3 * x + y ∧
      t • x = x + y ∧
      (s * t) • x = 2 * x + y ∧
      (t * s) • y = 3 * x + 2 * y ∧
      (s * t * s) • y = 3 * x + 2 * y ∧
      (t * s * t) • x = 2 * x + y ∧
      (s * t * s * t) • x = x + y ∧
      (t * s * t * s) • y = 3 * x + y ∧
      (s * t * s * t * s) • y = y ∧
      (t * s * t * s * t) • x = x := by
  obtain ⟨hsx, hsy, htx, hty⟩ :=
    dihedral_smul_rules R₀ P Λ b (a := a) (c := c) (p := 3) (q := 1) (by omega) (by omega)
  intro x y s t
  have h_sy : s • y = 3 * x + y := by dsimp only [x, y, s]; rw [hsy]; push_cast; ring
  have h_tx : t • x = x + y := by dsimp only [x, y, t]; rw [htx]; push_cast; ring
  have h_stx : (s * t) • x = 2 * x + y := by rw [mul_smul, h_tx, smul_add, hsx, h_sy]; ring
  have h_tsy : (t * s) • y = 3 * x + 2 * y := by
    rw [mul_smul, h_sy, smul_add, smul_mul', affineWeylGroup_smul_ofNat R₀ P Λ t 3, h_tx, hty]
    ring
  have h_stsy : (s * t * s) • y = 3 * x + 2 * y := by
    rw [mul_assoc, mul_smul, h_tsy, smul_add, smul_mul', smul_mul',
      affineWeylGroup_smul_ofNat R₀ P Λ s 3, affineWeylGroup_smul_ofNat R₀ P Λ s 2, hsx, h_sy]
    ring
  have h_tstx : (t * s * t) • x = 2 * x + y := by
    rw [mul_assoc, mul_smul, h_stx, smul_add, smul_mul', affineWeylGroup_smul_ofNat R₀ P Λ t 2,
      h_tx, hty]
    ring
  have h_ststx : (s * t * s * t) • x = x + y := by
    rw [show s * t * s * t = s * (t * s * t) by simp only [mul_assoc], mul_smul, h_tstx, smul_add,
      smul_mul', affineWeylGroup_smul_ofNat R₀ P Λ s 2, hsx, h_sy]
    ring
  have h_tstsy : (t * s * t * s) • y = 3 * x + y := by
    rw [show t * s * t * s = t * (s * t * s) by simp only [mul_assoc], mul_smul, h_stsy, smul_add,
      smul_mul', smul_mul', affineWeylGroup_smul_ofNat R₀ P Λ t 3,
      affineWeylGroup_smul_ofNat R₀ P Λ t 2, h_tx, hty]
    ring
  have h_ststsy : (s * t * s * t * s) • y = y := by
    rw [show s * t * s * t * s = s * (t * s * t * s) by simp only [mul_assoc], mul_smul, h_tstsy,
      smul_add, smul_mul', affineWeylGroup_smul_ofNat R₀ P Λ s 3, hsx, h_sy]
    ring
  have h_tststx : (t * s * t * s * t) • x = x := by
    rw [show t * s * t * s * t = t * (s * t * s * t) by simp only [mul_assoc], mul_smul, h_ststx,
      smul_add, h_tx, hty]
    ring
  exact ⟨h_sy, h_tx, h_stx, h_tsy, h_stsy, h_tstx, h_ststx, h_tstsy, h_ststsy, h_tststx⟩

private theorem nilHeckeGen_braid_six_lhs {a c : Option b.support}
    (hp : P.pairingIn ℤ (b.affineSimpleRootIndex c) (b.affineSimpleRootIndex a) = -3)
    (hq : P.pairingIn ℤ (b.affineSimpleRootIndex a) (b.affineSimpleRootIndex c) = -1) :
    let x := rootFrac R₀ P Λ (b.affineSimpleRootIndex a)
    let y := rootFrac R₀ P Λ (b.affineSimpleRootIndex c)
    let s := affineSimpleRefl P b a; let t := affineSimpleRefl P b c
    let A := nilHeckeGen R₀ P Λ b a; let C := nilHeckeGen R₀ P Λ b c
    let Δ := x * (x + y) * (2 * x + y) * (3 * x + y) * (3 * x + 2 * y) * y
    Δ • (A * C * A * C * A * C) =
      gAct R₀ P Λ 1 1 - gAct R₀ P Λ s 1 - gAct R₀ P Λ t 1 + gAct R₀ P Λ (s * t) 1 +
        gAct R₀ P Λ (t * s) 1 - gAct R₀ P Λ (s * t * s) 1 - gAct R₀ P Λ (t * s * t) 1 +
        gAct R₀ P Λ (s * t * s * t) 1 + gAct R₀ P Λ (t * s * t * s) 1 -
        gAct R₀ P Λ (s * t * s * t * s) 1 - gAct R₀ P Λ (t * s * t * s * t) 1 +
        gAct R₀ P Λ (s * t * s * t * s * t) 1 := by
  obtain ⟨h_sy, h_tx, h_stx, h_tsy, h_stsy, h_tstx, h_ststx, h_tstsy, h_ststsy, _⟩ :=
    dihedral_six_smul_orbit R₀ P Λ b hp hq
  intro x y s t A C Δ
  have hlhs := abstract_braid_six_lhs
    (peelOne R₀ P Λ b a (C * (A * (C * (A * (C * 1))))))
    (peelOne R₀ P Λ b c (A * (C * (A * (C * 1)))))
    (peelRefl R₀ P Λ b a c (C * (A * (C * 1))) h_sy)
    (peelOne R₀ P Λ b a (C * (A * (C * 1))))
    (peelRefl R₀ P Λ b c a (A * (C * 1)) h_tx)
    (peelMulRefl R₀ P Λ b s c a (A * (C * 1)) h_stx)
    (peelOne R₀ P Λ b c (A * (C * 1)))
    (peelRefl R₀ P Λ b a c (C * 1) h_sy)
    (peelMulRefl R₀ P Λ b t a c (C * 1) h_tsy)
    (peelMulRefl R₀ P Λ b (s * t) a c (C * 1) h_stsy)
    (peelOne R₀ P Λ b a (C * 1))
    (peelRefl R₀ P Λ b c a 1 h_tx)
    (peelMulRefl R₀ P Λ b s c a 1 h_stx)
    (peelMulRefl R₀ P Λ b (t * s) c a 1 h_tstx)
    (peelMulRefl R₀ P Λ b (s * t * s) c a 1 h_ststx)
    (peelOne R₀ P Λ b c 1)
    (peelW R₀ P Λ b s c 1 h_sy)
    (peelW R₀ P Λ b (t * s) c 1 h_tsy)
    (peelW R₀ P Λ b (s * t * s) c 1 h_stsy)
    (peelW R₀ P Λ b (t * s * t * s) c 1 h_tstsy)
    (peelW R₀ P Λ b (s * t * s * t * s) c 1 h_ststsy)
  rwa [gAct_one, mul_one, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hlhs

private theorem nilHeckeGen_braid_six_rhs {a c : Option b.support}
    (hp : P.pairingIn ℤ (b.affineSimpleRootIndex c) (b.affineSimpleRootIndex a) = -3)
    (hq : P.pairingIn ℤ (b.affineSimpleRootIndex a) (b.affineSimpleRootIndex c) = -1) :
    let x := rootFrac R₀ P Λ (b.affineSimpleRootIndex a)
    let y := rootFrac R₀ P Λ (b.affineSimpleRootIndex c)
    let s := affineSimpleRefl P b a; let t := affineSimpleRefl P b c
    let A := nilHeckeGen R₀ P Λ b a; let C := nilHeckeGen R₀ P Λ b c
    let Δ := x * (x + y) * (2 * x + y) * (3 * x + y) * (3 * x + 2 * y) * y
    Δ • (C * A * C * A * C * A) =
      gAct R₀ P Λ 1 1 - gAct R₀ P Λ t 1 - gAct R₀ P Λ s 1 + gAct R₀ P Λ (t * s) 1 +
        gAct R₀ P Λ (s * t) 1 - gAct R₀ P Λ (t * s * t) 1 - gAct R₀ P Λ (s * t * s) 1 +
        gAct R₀ P Λ (t * s * t * s) 1 + gAct R₀ P Λ (s * t * s * t) 1 -
        gAct R₀ P Λ (t * s * t * s * t) 1 - gAct R₀ P Λ (s * t * s * t * s) 1 +
        gAct R₀ P Λ (t * s * t * s * t * s) 1 := by
  obtain ⟨h_sy, h_tx, h_stx, h_tsy, h_stsy, h_tstx, h_ststx, h_tstsy, _, h_tststx⟩ :=
    dihedral_six_smul_orbit R₀ P Λ b hp hq
  intro x y s t A C Δ
  have hrhs := abstract_braid_six_rhs
    (peelOne R₀ P Λ b c (A * (C * (A * (C * (A * 1))))))
    (peelOne R₀ P Λ b a (C * (A * (C * (A * 1)))))
    (peelRefl R₀ P Λ b c a (A * (C * (A * 1))) h_tx)
    (peelOne R₀ P Λ b c (A * (C * (A * 1))))
    (peelRefl R₀ P Λ b a c (C * (A * 1)) h_sy)
    (peelMulRefl R₀ P Λ b t a c (C * (A * 1)) h_tsy)
    (peelOne R₀ P Λ b a (C * (A * 1)))
    (peelRefl R₀ P Λ b c a (A * 1) h_tx)
    (peelMulRefl R₀ P Λ b s c a (A * 1) h_stx)
    (peelMulRefl R₀ P Λ b (t * s) c a (A * 1) h_tstx)
    (peelOne R₀ P Λ b c (A * 1))
    (peelRefl R₀ P Λ b a c 1 h_sy)
    (peelMulRefl R₀ P Λ b t a c 1 h_tsy)
    (peelMulRefl R₀ P Λ b (s * t) a c 1 h_stsy)
    (peelMulRefl R₀ P Λ b (t * s * t) a c 1 h_tstsy)
    (peelOne R₀ P Λ b a 1)
    (peelW R₀ P Λ b t a 1 h_tx)
    (peelW R₀ P Λ b (s * t) a 1 h_stx)
    (peelW R₀ P Λ b (t * s * t) a 1 h_tstx)
    (peelW R₀ P Λ b (s * t * s * t) a 1 h_ststx)
    (peelW R₀ P Λ b (t * s * t * s * t) a 1 h_tststx)
  rwa [gAct_one, mul_one, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hrhs

private lemma nilHeckeGen_braid_six {a c : Option b.support}
    (hp : P.pairingIn ℤ (b.affineSimpleRootIndex c) (b.affineSimpleRootIndex a) = -3)
    (hq : P.pairingIn ℤ (b.affineSimpleRootIndex a) (b.affineSimpleRootIndex c) = -1)
    (hst6 : affineSimpleRefl P b a * affineSimpleRefl P b c * affineSimpleRefl P b a *
        affineSimpleRefl P b c * affineSimpleRefl P b a * affineSimpleRefl P b c =
      affineSimpleRefl P b c * affineSimpleRefl P b a * affineSimpleRefl P b c *
        affineSimpleRefl P b a * affineSimpleRefl P b c * affineSimpleRefl P b a) :
    nilHeckeGen R₀ P Λ b a * nilHeckeGen R₀ P Λ b c * nilHeckeGen R₀ P Λ b a *
        nilHeckeGen R₀ P Λ b c * nilHeckeGen R₀ P Λ b a * nilHeckeGen R₀ P Λ b c =
      nilHeckeGen R₀ P Λ b c * nilHeckeGen R₀ P Λ b a * nilHeckeGen R₀ P Λ b c *
        nilHeckeGen R₀ P Λ b a * nilHeckeGen R₀ P Λ b c * nilHeckeGen R₀ P Λ b a := by
  obtain ⟨h_sy, h_tx, h_stx, h_tsy, _, _, _, _, _, _⟩ :=
    dihedral_six_smul_orbit R₀ P Λ b hp hq
  let x := rootFrac R₀ P Λ (b.affineSimpleRootIndex a)
  let y := rootFrac R₀ P Λ (b.affineSimpleRootIndex c)
  let s := affineSimpleRefl P b a; let t := affineSimpleRefl P b c
  let Δ := x * (x + y) * (2 * x + y) * (3 * x + y) * (3 * x + 2 * y) * y
  refine eq_of_smul_eq_smul R₀ P Λ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (rootFrac_ne_zero R₀ P Λ (b.affineSimpleRootIndex a))
    (h_tx ▸ smul_rootFrac_ne_zero R₀ P Λ t (b.affineSimpleRootIndex a)))
    (h_stx ▸ smul_rootFrac_ne_zero R₀ P Λ (s * t) (b.affineSimpleRootIndex a)))
    (h_sy ▸ smul_rootFrac_ne_zero R₀ P Λ s (b.affineSimpleRootIndex c)))
    (h_tsy ▸ smul_rootFrac_ne_zero R₀ P Λ (t * s) (b.affineSimpleRootIndex c)))
    (rootFrac_ne_zero R₀ P Λ (b.affineSimpleRootIndex c))) ?_
  have hlhs := nilHeckeGen_braid_six_lhs R₀ P Λ b hp hq
  have hrhs := nilHeckeGen_braid_six_rhs R₀ P Λ b hp hq
  dsimp only at hlhs hrhs
  change Δ • _ = Δ • _
  rw [hlhs, hrhs, hst6]; abel

/-! ### 2. Affine Coxeter braid invariance, Matsumoto operators, and Schubert classes -/

section CoxeterBraid

variable [Archimedean R] [P.IsReduced] [P.IsIrreducible]

omit [CommRing R₀] [IsDomain R₀] [Algebra R₀ R] [Module R₀ M] [IsScalarTower R₀ R M]
  [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ] [Finite ι] [Nonempty ι]
  [Archimedean R] [P.IsReduced] [P.IsIrreducible] in
private lemma orderOf_ofIdx_mul_ofIdx_eq_two {i j : ι}
    (h1 : P.pairingIn ℤ i j = 0) (h2 : P.pairingIn ℤ j i = 0) :
    orderOf (weylGroup.ofIdx P i * weylGroup.ofIdx P j) = 2 := by
  have hp1 : P.pairing i j = 0 := by rw [← P.algebraMap_pairingIn ℤ, h1, map_zero]
  have hp2 : P.pairing j i = 0 := by rw [← P.algebraMap_pairingIn ℤ, h2, map_zero]
  have hpow : (weylGroup.ofIdx P i * weylGroup.ofIdx P j) ^ 2 = 1 :=
    _root_.RootPairing.weylGroup.eq_one_of_smul_eq_self fun x : M ↦ by
      rw [pow_two, mul_smul, mul_smul, mul_smul]
      simp only [weylGroup.ofIdx_smul, Equiv.reflection_smul, P.reflection_apply, map_sub, map_smul,
        P.root_coroot'_eq_pairing, P.pairing_same, hp1, hp2, smul_eq_mul, mul_zero, sub_zero]
      module
  refine orderOf_eq_prime hpow fun heq ↦ ?_
  have hs : (weylGroup.ofIdx P i * weylGroup.ofIdx P j) • P.root i = P.root i := by
    rw [heq, one_smul]
  rw [mul_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul, weylGroup.ofIdx_smul,
    Equiv.reflection_smul, P.reflection_apply_root, hp1, zero_smul, sub_zero,
    P.reflection_apply_self] at hs
  exact P.ne_zero i ((smul_eq_zero.mp (show (2 : R) • P.root i = 0 from
    (two_smul R _).trans ((congrArg (· + P.root i) hs.symm).trans (neg_add_cancel _)))).resolve_left
    two_ne_zero)

omit [CommRing R₀] [IsDomain R₀] [Algebra R₀ R] [Module R₀ M] [IsScalarTower R₀ R M]
  [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ] [Archimedean R] in
private lemma affineCoxeterMatrix_eq_zero_of_coxeterWeight_eq_four {a c : Option b.support}
    (hne : a ≠ c)
    (h4 : P.pairingIn ℤ (b.affineSimpleRootIndex a) (b.affineSimpleRootIndex c) *
      P.pairingIn ℤ (b.affineSimpleRootIndex c) (b.affineSimpleRootIndex a) = 4) :
    affineCoxeterMatrix P b a c = 0 := by
  have haux : ∀ (k : b.support),
      P.pairingIn ℤ (b.affineSimpleRootIndex none) (b.affineSimpleRootIndex (some k)) *
        P.pairingIn ℤ (b.affineSimpleRootIndex (some k)) (b.affineSimpleRootIndex none) = 4 →
      affineCoxeterMatrix P b none (some k) = 0 := by
    intro k hk4; simp only [RootPairing.Base.affineSimpleRootIndex_some] at hk4
    set i := b.affineSimpleRootIndex none
    have hp_le : P.pairingIn ℤ i k.1 ≤ 0 := by
      simpa [i, b.affineCartanMatrix_apply] using
        b.affineCartanMatrix_le_zero_of_ne (show (none : Option b.support) ≠ some k by simp)
    have hi_ne : i ≠ k.1 := fun heq ↦ by
      have hsame := P.pairingIn_same ℤ k.1; rw [heq] at hp_le; omega
    have hroot : P.root i = -P.root k.1 := by
      by_contra hnr
      exact P.coxeterWeightIn_ne_four ℤ hi_ne hnr (show P.coxeterWeightIn ℤ i k.1 = 4 from hk4)
    have hk_eq : k.1 = b.highestRoot := P.root.injective (neg_injective (hroot.symm.trans (by
      simp [i, RootPairing.Base.affineSimpleRootIndex_none])))
    have hstep (x : N) :
        ((affineSimpleRefl P b none * affineSimpleRefl P b (some k) : P.affineWeylGroup) :
          N ≃ᵃ[R] N) x = x + P.coroot b.highestRoot := by
      rw [Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, coe_affineSimpleRefl,
        coe_affineSimpleRefl, RootPairing.Base.affineWallReflection_none,
        RootPairing.Base.affineWallReflection_some, hk_eq, LinearEquiv.coe_toAffineEquiv,
        P.affineCoreflection_apply_eq_sub, P.coreflection_apply, map_sub, map_smul,
        P.root'_coroot_eq_pairing, P.pairing_same]; module
    have hpow (n : ℕ) :
        (((affineSimpleRefl P b none * affineSimpleRefl P b (some k)) ^ n : P.affineWeylGroup) :
          N ≃ᵃ[R] N) 0 = n • P.coroot b.highestRoot := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, ih,
          hstep, succ_nsmul]
    rw [affineCoxeterMatrix_apply, orderOf_eq_zero_iff']
    intro n hn heq
    have h0 := congrArg (fun g : P.affineWeylGroup ↦ (g : N ≃ᵃ[R] N) 0) heq
    rw [hpow n, Subgroup.coe_one, AffineEquiv.coe_one, id_eq, ← Nat.cast_smul_eq_nsmul R] at h0
    exact smul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (P.flip.ne_zero b.highestRoot) h0
  rcases a with _ | k <;> rcases c with _ | l
  · exact (hne rfl).elim
  · exact haux l h4
  · rw [(affineCoxeterMatrix P b).symmetric]; exact haux k (Int.mul_comm _ _ ▸ h4)
  · exfalso
    have hmem := TauCeti.cartanMatrix_mul_cartanMatrix_mem_of_ne P b
      (fun h ↦ hne (congrArg some h))
    rw [TauCeti.cartanMatrix_mul_cartanMatrix_eq_coxeterWeightIn] at hmem
    simp only [RootPairing.Base.affineSimpleRootIndex_some] at h4
    change P.coxeterWeightIn ℤ (k : ι) (l : ι) = 4 at h4; rw [h4] at hmem; simp at hmem

omit [CommRing R₀] [IsDomain R₀] [Algebra R₀ R] [Module R₀ M] [IsScalarTower R₀ R M]
  [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ] [Archimedean R] in
private lemma affineCoxeterMatrix_eq_orderOf_ofIdx {a c : Option b.support}
    (h4 : P.pairingIn ℤ (b.affineSimpleRootIndex a) (b.affineSimpleRootIndex c) *
      P.pairingIn ℤ (b.affineSimpleRootIndex c) (b.affineSimpleRootIndex a) ≠ 4) :
    affineCoxeterMatrix P b a c =
      orderOf (weylGroup.ofIdx P (b.affineSimpleRootIndex a) *
        weylGroup.ofIdx P (b.affineSimpleRootIndex c)) := by
  let i := b.affineSimpleRootIndex a; let j := b.affineSimpleRootIndex c
  let p₀ : R := (P.pairingIn ℤ i j : R); let q₀ : R := (P.pairingIn ℤ j i : R)
  have hd : 4 - p₀ * q₀ ≠ 0 := fun h0 ↦ h4 <| Int.cast_injective (α := R) <| by
    push_cast; dsimp only [p₀, q₀] at h0; linarith
  let lvl : Option b.support → R := fun u ↦ Option.casesOn u (-1) (fun _ ↦ 0)
  have hwall (u : Option b.support) {x : N} (hx : P.root' (b.affineSimpleRootIndex u) x = lvl u) :
      b.affineWallReflection u x = x := by
    rcases u with _ | k
    · simp only [RootPairing.Base.affineSimpleRootIndex_none, RootPairing.root'_reflectionPerm_self,
        LinearMap.neg_apply, lvl] at hx
      rw [RootPairing.Base.affineWallReflection_none, P.affineCoreflection_apply_eq_sub,
        show P.root' b.highestRoot x = 1 by linarith, sub_self, zero_smul, sub_zero]
    · simp only [RootPairing.Base.affineSimpleRootIndex_some, lvl] at hx
      rw [RootPairing.Base.affineWallReflection_some, LinearEquiv.coe_toAffineEquiv,
        P.coreflection_apply, hx, zero_smul, sub_zero]
  let x : N := ((2 * lvl a - p₀ * lvl c) / (4 - p₀ * q₀)) • P.coroot i +
    ((2 * lvl c - q₀ * lvl a) / (4 - p₀ * q₀)) • P.coroot j
  have hpi : P.pairing i j = p₀ := by rw [← P.algebraMap_pairingIn ℤ i j, eq_intCast]
  have hpj : P.pairing j i = q₀ := by rw [← P.algebraMap_pairingIn ℤ j i, eq_intCast]
  have hxi : P.root' i x = lvl a := by
    dsimp only [x]
    rw [map_add, map_smul, map_smul, P.root'_coroot_eq_pairing, P.root'_coroot_eq_pairing,
      P.pairing_same, hpi, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, div_eq_iff hd]; ring
  have hxj : P.root' j x = lvl c := by
    dsimp only [x]
    rw [map_add, map_smul, map_smul, P.root'_coroot_eq_pairing, P.root'_coroot_eq_pairing,
      P.pairing_same, hpj, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, div_eq_iff hd]; ring
  have hfix : ((affineSimpleRefl P b a * affineSimpleRefl P b c : P.affineWeylGroup) :
      N ≃ᵃ[R] N) x = x := by
    rw [Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, coe_affineSimpleRefl,
      coe_affineSimpleRefl, hwall c hxj, hwall a hxi]
  have hpow_fix (n : ℕ) :
      (((affineSimpleRefl P b a * affineSimpleRefl P b c) ^ n : P.affineWeylGroup) :
        N ≃ᵃ[R] N) x = x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, ih,
        hfix]
  rw [affineCoxeterMatrix_apply]
  refine orderOf_eq_orderOf_iff.mpr fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · simpa [map_pow, map_mul, affineLinearProj_affineSimpleRefl] using
      congrArg (affineLinearProj P) hn
  · set g : P.affineWeylGroup := (affineSimpleRefl P b a * affineSimpleRefl P b c) ^ n
    have hlin : (g : N ≃ᵃ[R] N).linear = 1 := by
      rw [← coweightAct_affineLinearProj, map_pow, map_mul,
        affineLinearProj_affineSimpleRefl, affineLinearProj_affineSimpleRefl, hn, map_one]
    have hfx := hpow_fix n
    rw [AffineEquiv.apply_eq_linear_add, hlin, show (1 : N ≃ₗ[R] N) x = x from rfl] at hfx
    have hf0 : (g : N ≃ᵃ[R] N) 0 = 0 := add_left_cancel (a := x) (by rwa [add_zero])
    apply Subtype.ext; apply AffineEquiv.ext; intro y
    rw [AffineEquiv.apply_eq_linear_add, hlin, show (1 : N ≃ₗ[R] N) y = y from rfl, hf0, add_zero]
    rfl

/-- **Affine braid relations for Kostant–Kumar nil-Hecke generators**: for all
`a, c : Option b.support`, the alternating products of `nilHeckeGen` of length
`affineCoxeterMatrix P b a c` agree. -/
theorem prod_map_nilHeckeGen_braidWord (a c : Option b.support) :
    ((braidWord (affineCoxeterMatrix P b) a c).map (nilHeckeGen R₀ P Λ b)).prod =
      ((braidWord (affineCoxeterMatrix P b) c a).map (nilHeckeGen R₀ P Λ b)).prod := by
  rcases eq_or_ne a c with rfl | hne
  · rfl
  let i := b.affineSimpleRootIndex a; let j := b.affineSimpleRootIndex c
  let p₀ := P.pairingIn ℤ i j; let q₀ := P.pairingIn ℤ j i
  have hp₀ : p₀ ≤ 0 := by
    simpa [p₀, i, j, b.affineCartanMatrix_apply] using b.affineCartanMatrix_le_zero_of_ne hne
  have hq₀ : q₀ ≤ 0 := by
    simpa [q₀, i, j, b.affineCartanMatrix_apply] using b.affineCartanMatrix_le_zero_of_ne hne.symm
  have hneg_pos {m : ℤ} (hm : 1 ≤ m) (hpm : p₀ * q₀ = m) : 1 ≤ -p₀ ∧ 1 ≤ -q₀ :=
    ⟨by by_contra h0; rw [show p₀ = 0 by omega, zero_mul] at hpm; omega,
     by by_contra h0; rw [show q₀ = 0 by omega, mul_zero] at hpm; omega⟩
  have hmem := P.coxeterWeightIn_mem_set_of_isCrystallographic i j
  change p₀ * q₀ ∈ ({0, 1, 2, 3, 4} : Set ℤ) at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hgrp := (affineCoxeterSystem P b).wordProd_braidWord_eq a c
  have hsymm := (affineCoxeterMatrix P b).symmetric a c
  rcases hmem with hc | hc | hc | hc | hc
  · have hp0 : p₀ = 0 ∧ q₀ = 0 := by
      rcases mul_eq_zero.mp hc with hpz | hqz
      · exact ⟨hpz, P.pairingIn_eq_zero_iff.mpr hpz⟩
      · exact ⟨P.pairingIn_eq_zero_iff.mpr hqz, hqz⟩
    have hm1 : affineCoxeterMatrix P b a c = 2 :=
      (affineCoxeterMatrix_eq_orderOf_ofIdx P b (show P.pairingIn ℤ i j * P.pairingIn ℤ j i ≠ 4 by
        change p₀ * q₀ ≠ 4; omega)).trans (orderOf_ofIdx_mul_ofIdx_eq_two P hp0.1 hp0.2)
    have hm2 : affineCoxeterMatrix P b c a = 2 := hsymm.symm.trans hm1
    have hw1 : braidWord (affineCoxeterMatrix P b) a c = [a, c] := by rw [braidWord, hm1]; rfl
    have hw2 : braidWord (affineCoxeterMatrix P b) c a = [c, a] := by rw [braidWord, hm2]; rfl
    rw [hw1, hw2] at hgrp ⊢
    rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
      CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
      affineCoxeterSystem_simple, affineCoxeterSystem_simple] at hgrp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact nilHeckeGen_braid_two R₀ P Λ b hp0.2 hp0.1 hgrp
  · obtain ⟨hge_p, hge_q⟩ := hneg_pos (by omega) hc
    have hp1 : p₀ = -1 ∧ q₀ = -1 := ⟨by nlinarith, by nlinarith⟩
    have hcast : P.pairing i j * P.pairing j i = 1 := by
      rw [← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ, eq_intCast, eq_intCast]
      exact_mod_cast hc
    have hm1 : affineCoxeterMatrix P b a c = 3 :=
      (affineCoxeterMatrix_eq_orderOf_ofIdx P b (show P.pairingIn ℤ i j * P.pairingIn ℤ j i ≠ 4 by
        change p₀ * q₀ ≠ 4; omega)).trans
        (weylGroup.orderOf_ofIdx_mul_ofIdx_eq_three P i j hcast (by norm_num))
    have hm2 : affineCoxeterMatrix P b c a = 3 := hsymm.symm.trans hm1
    have hw1 : braidWord (affineCoxeterMatrix P b) a c = [c, a, c] := by rw [braidWord, hm1]; rfl
    have hw2 : braidWord (affineCoxeterMatrix P b) c a = [a, c, a] := by rw [braidWord, hm2]; rfl
    rw [hw1, hw2] at hgrp ⊢
    rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
      CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
      affineCoxeterSystem_simple, affineCoxeterSystem_simple, ← mul_assoc, ← mul_assoc] at hgrp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    exact (nilHeckeGen_braid_three R₀ P Λ b hp1.2 hp1.1 hgrp.symm).symm
  · have hcast : P.pairing i j * P.pairing j i = 2 := by
      rw [← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ, eq_intCast, eq_intCast]
      exact_mod_cast hc
    have hm1 : affineCoxeterMatrix P b a c = 4 :=
      (affineCoxeterMatrix_eq_orderOf_ofIdx P b (show P.pairingIn ℤ i j * P.pairingIn ℤ j i ≠ 4 by
        change p₀ * q₀ ≠ 4; omega)).trans
        (weylGroup.orderOf_ofIdx_mul_ofIdx_eq_four P i j hcast (by norm_num))
    have hm2 : affineCoxeterMatrix P b c a = 4 := hsymm.symm.trans hm1
    have hw1 : braidWord (affineCoxeterMatrix P b) a c = [a, c, a, c] := by rw [braidWord, hm1]; rfl
    have hw2 : braidWord (affineCoxeterMatrix P b) c a = [c, a, c, a] := by rw [braidWord, hm2]; rfl
    rw [hw1, hw2] at hgrp ⊢
    rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_singleton, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
      affineCoxeterSystem_simple, affineCoxeterSystem_simple,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hgrp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    obtain ⟨hge_p, hge_q⟩ := hneg_pos (by omega) hc
    have hle2 : -p₀ ≤ 2 := by nlinarith
    rcases (by omega : -p₀ = 1 ∨ -p₀ = 2) with hp1 | hp2
    · exact nilHeckeGen_braid_four R₀ P Λ b (show q₀ = -2 by nlinarith) (show p₀ = -1 by omega) hgrp
    · exact (nilHeckeGen_braid_four R₀ P Λ b
        (show p₀ = -2 by omega) (show q₀ = -1 by nlinarith) hgrp.symm).symm
  · have hcast : P.pairing i j * P.pairing j i = 3 := by
      rw [← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ, eq_intCast, eq_intCast]
      exact_mod_cast hc
    have hm1 : affineCoxeterMatrix P b a c = 6 :=
      (affineCoxeterMatrix_eq_orderOf_ofIdx P b (show P.pairingIn ℤ i j * P.pairingIn ℤ j i ≠ 4 by
        change p₀ * q₀ ≠ 4; omega)).trans
        (weylGroup.orderOf_ofIdx_mul_ofIdx_eq_six P i j hcast (by norm_num) (by norm_num))
    have hm2 : affineCoxeterMatrix P b c a = 6 := hsymm.symm.trans hm1
    have hw1 : braidWord (affineCoxeterMatrix P b) a c = [a, c, a, c, a, c] := by
      rw [braidWord, hm1]; rfl
    have hw2 : braidWord (affineCoxeterMatrix P b) c a = [c, a, c, a, c, a] := by
      rw [braidWord, hm2]; rfl
    rw [hw1, hw2] at hgrp ⊢
    rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
      CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
      affineCoxeterSystem_simple, affineCoxeterSystem_simple,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hgrp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    obtain ⟨hge_p, hge_q⟩ := hneg_pos (by omega) hc
    have hle3 : -p₀ ≤ 3 := by nlinarith
    rcases (by omega : -p₀ = 1 ∨ -p₀ = 2 ∨ -p₀ = 3) with hp1 | hp2 | hp3
    · exact nilHeckeGen_braid_six R₀ P Λ b (show q₀ = -3 by nlinarith) (show p₀ = -1 by omega) hgrp
    · exfalso; have h23 : 2 * (-q₀) = 3 := by nlinarith
      omega
    · exact (nilHeckeGen_braid_six R₀ P Λ b
        (show p₀ = -3 by omega) (show q₀ = -1 by nlinarith) hgrp.symm).symm
  · have hm1 : affineCoxeterMatrix P b a c = 0 :=
      affineCoxeterMatrix_eq_zero_of_coxeterWeight_eq_four P b hne hc
    have hm2 : affineCoxeterMatrix P b c a = 0 := hsymm.symm.trans hm1
    rw [show braidWord (affineCoxeterMatrix P b) a c = [] by rw [braidWord, hm1]; rfl,
      show braidWord (affineCoxeterMatrix P b) c a = [] by rw [braidWord, hm2]; rfl]

/-- **Kostant–Kumar nil-Hecke basis element `A_g` for `g : P.affineWeylGroup`**, constructed via
`TauCeti.existsUnique_reducedWordLift`. -/
noncomputable def nilHeckeElem (g : P.affineWeylGroup) :
    SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup :=
  (TauCeti.existsUnique_reducedWordLift (affineCoxeterSystem P b) (nilHeckeGen R₀ P Λ b)
    (prod_map_nilHeckeGen_braidWord R₀ P Λ b)).exists.choose g

/-- Explicit reduced-word-lift definition of `nilHeckeElem`. -/
theorem nilHeckeElem_def (g : P.affineWeylGroup) :
    nilHeckeElem R₀ P Λ b g =
      (TauCeti.existsUnique_reducedWordLift (affineCoxeterSystem P b) (nilHeckeGen R₀ P Λ b)
        (prod_map_nilHeckeGen_braidWord R₀ P Λ b)).exists.choose g := (rfl)

/-- **Reduced-word evaluation of `A_g`**: for every reduced word `ω`, `nilHeckeWordProd` agrees
with `nilHeckeElem` at `(affineCoxeterSystem P b).wordProd ω`. -/
theorem nilHeckeWordProd_eq_nilHeckeElem {ω : List (Option b.support)}
    (hω : (affineCoxeterSystem P b).IsReduced ω) :
    nilHeckeWordProd R₀ P Λ b ω =
      nilHeckeElem R₀ P Λ b ((affineCoxeterSystem P b).wordProd ω) := by
  rw [nilHeckeWordProd_def, nilHeckeElem_def]
  exact ((TauCeti.existsUnique_reducedWordLift (affineCoxeterSystem P b) (nilHeckeGen R₀ P Λ b)
    (prod_map_nilHeckeGen_braidWord R₀ P Λ b)).exists.choose_spec ω hω).symm

@[simp, grind =]
theorem nilHeckeElem_one : nilHeckeElem R₀ P Λ b 1 = 1 := by
  have hred : (affineCoxeterSystem P b).IsReduced [] := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_nil, (affineCoxeterSystem P b).length_one]
    rfl
  simpa using (nilHeckeWordProd_eq_nilHeckeElem R₀ P Λ b hred).symm

@[simp, grind =]
theorem nilHeckeElem_affineSimpleRefl (a : Option b.support) :
    nilHeckeElem R₀ P Λ b (affineSimpleRefl P b a) = nilHeckeGen R₀ P Λ b a := by
  have hred : (affineCoxeterSystem P b).IsReduced [a] := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_singleton,
      (affineCoxeterSystem P b).length_simple]; rfl
  simpa [CoxeterSystem.wordProd_singleton, affineCoxeterSystem_simple] using
    (nilHeckeWordProd_eq_nilHeckeElem R₀ P Λ b hred).symm

/-- **Non-reduced words vanish in the nil-Hecke algebra**. -/
theorem nilHeckeWordProd_eq_zero_of_not_isReduced {ω : List (Option b.support)}
    (hω : ¬(affineCoxeterSystem P b).IsReduced ω) :
    nilHeckeWordProd R₀ P Λ b ω = 0 := by
  let cs := affineCoxeterSystem P b
  induction ω with
  | nil =>
    exact (hω (by rw [CoxeterSystem.IsReduced, cs.wordProd_nil, cs.length_one]; rfl)).elim
  | cons a l ih =>
    by_cases hl : cs.IsReduced l
    · have hdesc : cs.IsLeftDescent (cs.wordProd l) a := by
        by_contra hnd; apply hω
        rw [CoxeterSystem.IsReduced, cs.wordProd_cons, cs.not_isLeftDescent_iff.mp hnd, hl.eq,
          List.length_cons]
      set u := cs.simple a * cs.wordProd l
      obtain ⟨σ, hσ, hσ_prod⟩ := cs.exists_isReduced u
      have haσ_prod : cs.wordProd (a :: σ) = cs.wordProd l := by
        rw [cs.wordProd_cons, ← hσ_prod, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
      have haσ_red : cs.IsReduced (a :: σ) := by
        rw [CoxeterSystem.IsReduced, haσ_prod, List.length_cons, ← hσ.eq, ← hσ_prod,
          cs.isLeftDescent_iff.mp hdesc]
      rw [nilHeckeWordProd_cons, nilHeckeWordProd_def,
        TauCeti.matsumoto cs (nilHeckeGen R₀ P Λ b)
          (prod_map_nilHeckeGen_braidWord R₀ P Λ b) hl haσ_red haσ_prod.symm,
        List.map_cons, List.prod_cons, ← mul_assoc, nilHeckeGen_mul_self, zero_mul]
    · rw [nilHeckeWordProd_cons, ih hl, mul_zero]

/-- **Product law for nil-Hecke operators `A_{g₁} * A_{g₂}`**. -/
theorem nilHeckeElem_mul (g₁ g₂ : P.affineWeylGroup) :
    nilHeckeElem R₀ P Λ b g₁ * nilHeckeElem R₀ P Λ b g₂ =
      if (affineCoxeterSystem P b).length (g₁ * g₂) =
          (affineCoxeterSystem P b).length g₁ + (affineCoxeterSystem P b).length g₂ then
        nilHeckeElem R₀ P Λ b (g₁ * g₂)
      else 0 := by
  let cs := affineCoxeterSystem P b
  obtain ⟨ω₁, hω₁, rfl⟩ := cs.exists_isReduced g₁
  obtain ⟨ω₂, hω₂, rfl⟩ := cs.exists_isReduced g₂
  rw [← nilHeckeWordProd_eq_nilHeckeElem R₀ P Λ b hω₁,
    ← nilHeckeWordProd_eq_nilHeckeElem R₀ P Λ b hω₂, ← nilHeckeWordProd_append]
  have hred_iff : cs.IsReduced (ω₁ ++ ω₂) ↔
      cs.length (cs.wordProd ω₁ * cs.wordProd ω₂) =
        cs.length (cs.wordProd ω₁) + cs.length (cs.wordProd ω₂) := by
    rw [CoxeterSystem.IsReduced, cs.wordProd_append, List.length_append, hω₁.eq, hω₂.eq]
  split_ifs with hlen
  · rw [nilHeckeWordProd_eq_nilHeckeElem R₀ P Λ b (hred_iff.mpr hlen), cs.wordProd_append]
  · exact nilHeckeWordProd_eq_zero_of_not_isReduced R₀ P Λ b (mt hred_iff.mp hlen)

/-- Left multiplication of `nilHeckeElem` by `nilHeckeGen R₀ P Λ b a` vanishes when `a` is a left
descent of `g`. -/
theorem nilHeckeGen_mul_nilHeckeElem_of_isLeftDescent {a : Option b.support}
    {g : P.affineWeylGroup} (h : (affineCoxeterSystem P b).IsLeftDescent g a) :
    nilHeckeGen R₀ P Λ b a * nilHeckeElem R₀ P Λ b g = 0 := by
  have hs : affineSimpleRefl P b a = (affineCoxeterSystem P b).simple a :=
    (affineCoxeterSystem_simple P b a).symm
  have hd := (affineCoxeterSystem P b).isLeftDescent_iff.mp h
  have hlen_a : (affineCoxeterSystem P b).length (affineSimpleRefl P b a) = 1 := by
    rw [hs, (affineCoxeterSystem P b).length_simple]
  rw [← hs] at hd
  rw [← nilHeckeElem_affineSimpleRefl R₀ P Λ b a, nilHeckeElem_mul]
  split_ifs with hlen <;> [omega; rfl]

/-- Left multiplication of `nilHeckeElem` by `nilHeckeGen R₀ P Λ b a` shifts `g` to `s_a * g` when
`a` is not a left descent of `g`. -/
theorem nilHeckeGen_mul_nilHeckeElem_of_not_isLeftDescent {a : Option b.support}
    {g : P.affineWeylGroup} (h : ¬(affineCoxeterSystem P b).IsLeftDescent g a) :
    nilHeckeGen R₀ P Λ b a * nilHeckeElem R₀ P Λ b g =
      nilHeckeElem R₀ P Λ b (affineSimpleRefl P b a * g) := by
  have hs : affineSimpleRefl P b a = (affineCoxeterSystem P b).simple a :=
    (affineCoxeterSystem_simple P b a).symm
  have hnd := (affineCoxeterSystem P b).not_isLeftDescent_iff.mp h
  have hlen_a : (affineCoxeterSystem P b).length (affineSimpleRefl P b a) = 1 := by
    rw [hs, (affineCoxeterSystem P b).length_simple]
  rw [← hs] at hnd
  rw [← nilHeckeElem_affineSimpleRefl R₀ P Λ b a, nilHeckeElem_mul]
  split_ifs with hlen <;> [rfl; omega]

/-- **The level-zero Kostant–Kumar nil-Hecke subring `A_0 ⊆ Q_0`**. -/
noncomputable def nilHeckeSubring :
    Subring (SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup) :=
  Subring.closure
    ((Set.range fun f : SymmetricAlgebra R₀ Λ ↦
        SkewMonoidAlgebra.single 1
          (algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ)) f)) ∪
      Set.range (nilHeckeGen R₀ P Λ b))

omit [P.IsCrystallographic] [Archimedean R] [P.IsReduced] [P.IsIrreducible] in
/-- Explicit subring-closure definition of `nilHeckeSubring`. -/
theorem nilHeckeSubring_def :
    nilHeckeSubring R₀ P Λ b =
      Subring.closure
        ((Set.range fun f : SymmetricAlgebra R₀ Λ ↦
            SkewMonoidAlgebra.single 1
              (algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ)) f)) ∪
          Set.range (nilHeckeGen R₀ P Λ b)) := (rfl)

omit [P.IsCrystallographic] [Archimedean R] [P.IsReduced] [P.IsIrreducible] in
/-- Every polynomial scalar `SkewMonoidAlgebra.single 1 (algebraMap S K f)` belongs to
`nilHeckeSubring`. -/
theorem single_algebraMap_mem_nilHeckeSubring (f : SymmetricAlgebra R₀ Λ) :
    SkewMonoidAlgebra.single 1
      (algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ)) f) ∈
      nilHeckeSubring R₀ P Λ b :=
  Subring.subset_closure (Or.inl ⟨f, rfl⟩)

omit [P.IsCrystallographic] [Archimedean R] [P.IsReduced] [P.IsIrreducible] in
/-- Every simple nil-Hecke generator `nilHeckeGen R₀ P Λ b a` belongs to `nilHeckeSubring`. -/
theorem nilHeckeGen_mem_nilHeckeSubring (a : Option b.support) :
    nilHeckeGen R₀ P Λ b a ∈ nilHeckeSubring R₀ P Λ b :=
  Subring.subset_closure (Or.inr ⟨a, rfl⟩)

omit [P.IsCrystallographic] [Archimedean R] [P.IsReduced] [P.IsIrreducible] in
/-- Every word product `nilHeckeWordProd R₀ P Λ b ω` belongs to `nilHeckeSubring`. -/
theorem nilHeckeWordProd_mem_nilHeckeSubring (ω : List (Option b.support)) :
    nilHeckeWordProd R₀ P Λ b ω ∈ nilHeckeSubring R₀ P Λ b := by
  induction ω with
  | nil => rw [nilHeckeWordProd_nil]; exact one_mem _
  | cons a ω ih =>
    rw [nilHeckeWordProd_cons]; exact mul_mem (nilHeckeGen_mem_nilHeckeSubring R₀ P Λ b a) ih

/-- Every Matsumoto operator `nilHeckeElem R₀ P Λ b g` belongs to `nilHeckeSubring`. -/
theorem nilHeckeElem_mem_nilHeckeSubring (g : P.affineWeylGroup) :
    nilHeckeElem R₀ P Λ b g ∈ nilHeckeSubring R₀ P Λ b := by
  obtain ⟨ω, hω, rfl⟩ := (affineCoxeterSystem P b).exists_isReduced g
  rw [← nilHeckeWordProd_eq_nilHeckeElem R₀ P Λ b hω]
  exact nilHeckeWordProd_mem_nilHeckeSubring R₀ P Λ b ω

omit [P.IsCrystallographic] [Archimedean R] [P.IsReduced] [P.IsIrreducible] in
/-- Every simple reflection `[s_a]` belongs to the integral nil-Hecke subring `nilHeckeSubring`. -/
theorem single_affineSimpleRefl_mem_nilHeckeSubring (a : Option b.support) :
    SkewMonoidAlgebra.single (affineSimpleRefl P b a)
      (1 : FractionRing (SymmetricAlgebra R₀ Λ)) ∈ nilHeckeSubring R₀ P Λ b := by
  have hmul : rootFrac R₀ P Λ (b.affineSimpleRootIndex a) • nilHeckeGen R₀ P Λ b a =
      SkewMonoidAlgebra.single 1
        (algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ))
          (rootSym R₀ P Λ (b.affineSimpleRootIndex a))) *
        nilHeckeGen R₀ P Λ b a := by
    rw [← rootFrac_def, nilHeckeGen_def, smul_sub, mul_sub, SkewMonoidAlgebra.smul_single,
      SkewMonoidAlgebra.smul_single, SkewMonoidAlgebra.single_mul_single,
      SkewMonoidAlgebra.single_mul_single, one_mul, one_mul, one_smul, smul_eq_mul]
  rw [single_affineSimpleRefl_eq, hmul]
  exact sub_mem (one_mem _)
    (mul_mem (single_algebraMap_mem_nilHeckeSubring R₀ P Λ b _)
      (nilHeckeGen_mem_nilHeckeSubring R₀ P Λ b a))

/-- Every affine Weyl group basis element `[g]` belongs to `nilHeckeSubring`. -/
theorem single_mem_nilHeckeSubring (g : P.affineWeylGroup) :
    SkewMonoidAlgebra.single g (1 : FractionRing (SymmetricAlgebra R₀ Λ)) ∈
      nilHeckeSubring R₀ P Λ b := by
  suffices hword : ∀ ω : List (Option b.support),
      SkewMonoidAlgebra.single ((affineCoxeterSystem P b).wordProd ω)
        (1 : FractionRing (SymmetricAlgebra R₀ Λ)) ∈ nilHeckeSubring R₀ P Λ b by
    obtain ⟨ω, _, rfl⟩ := (affineCoxeterSystem P b).exists_isReduced g
    exact hword ω
  intro ω
  induction ω with
  | nil =>
    rw [CoxeterSystem.wordProd_nil]
    exact one_mem _
  | cons a ω ih =>
    rw [CoxeterSystem.wordProd_cons, affineCoxeterSystem_simple,
      show SkewMonoidAlgebra.single (affineSimpleRefl P b a * (affineCoxeterSystem P b).wordProd ω)
          (1 : FractionRing (SymmetricAlgebra R₀ Λ)) =
        SkewMonoidAlgebra.single (affineSimpleRefl P b a) 1 *
          SkewMonoidAlgebra.single ((affineCoxeterSystem P b).wordProd ω) 1 by
        rw [SkewMonoidAlgebra.single_mul_single, smul_one, mul_one]]
    exact mul_mem (single_affineSimpleRefl_mem_nilHeckeSubring R₀ P Λ b a) ih

/-- **Affine Schubert class `ξ_u = A_u • η_0 ∈ K[Q^∨]`**. -/
noncomputable def affineSchubertClass (u : P.affineWeylGroup) :
    AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ) :=
  nilHeckeElem R₀ P Λ b u • etaZero R₀ P Λ

/-- Explicit basepoint-action definition of `affineSchubertClass`. -/
theorem affineSchubertClass_def (u : P.affineWeylGroup) :
    affineSchubertClass R₀ P Λ b u = nilHeckeElem R₀ P Λ b u • etaZero R₀ P Λ := (rfl)

@[simp, grind =]
theorem affineSchubertClass_one :
    affineSchubertClass R₀ P Λ b 1 = etaZero R₀ P Λ := by
  rw [affineSchubertClass_def, nilHeckeElem_one, one_smul]

@[simp, grind =]
theorem affineSchubertClass_affineSimpleRefl (a : Option b.support) :
    affineSchubertClass R₀ P Λ b (affineSimpleRefl P b a) =
      nilHeckeGen R₀ P Λ b a • etaZero R₀ P Λ := by
  rw [affineSchubertClass_def, nilHeckeElem_affineSimpleRefl]

/-- Reduced-word evaluation of `affineSchubertClass` via `nilHeckeWordProd`. -/
theorem affineSchubertClass_eq_nilHeckeWordProd_smul_etaZero
    {ω : List (Option b.support)} (hω : (affineCoxeterSystem P b).IsReduced ω) :
    affineSchubertClass R₀ P Λ b ((affineCoxeterSystem P b).wordProd ω) =
      nilHeckeWordProd R₀ P Λ b ω • etaZero R₀ P Λ := by
  rw [affineSchubertClass_def, ← nilHeckeWordProd_eq_nilHeckeElem R₀ P Λ b hω]

/-- **Kostant–Kumar subword localization expansion of `affineSchubertClass`** along any reduced
word `ω`. -/
theorem affineSchubertClass_eq_sum_subword
    {ω : List (Option b.support)} (hω : (affineCoxeterSystem P b).IsReduced ω) :
    affineSchubertClass R₀ P Λ b ((affineCoxeterSystem P b).wordProd ω) =
      ∑ ε : Fin ω.length → Bool,
        AddMonoidAlgebra.single (affineSubwordProd P b ω ε • 0)
          (∏ k : Fin ω.length, affineSubwordFactor R₀ P Λ b ω ε k) := by
  rw [affineSchubertClass_eq_nilHeckeWordProd_smul_etaZero R₀ P Λ b hω,
    nilHeckeWordProd_smul_etaZero]

/-- **Integral equivariant homology module `H^T_int(Gr) = span_S {ξ_u | u ∈ W_af^-}`** inside
`K[Q^∨]`, indexed by `IsGrassmannianCosetRep P b`. -/
noncomputable def affineGrassmannianHomology :
    Submodule (SymmetricAlgebra R₀ Λ)
      (AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) :=
  Submodule.span (SymmetricAlgebra R₀ Λ)
    (affineSchubertClass R₀ P Λ b '' {u : P.affineWeylGroup | IsGrassmannianCosetRep P b u})

/-- Explicit `SymmetricAlgebra R₀ Λ`-span definition of `affineGrassmannianHomology`. -/
theorem affineGrassmannianHomology_def :
    affineGrassmannianHomology R₀ P Λ b =
      Submodule.span (SymmetricAlgebra R₀ Λ)
        (affineSchubertClass R₀ P Λ b '' {u : P.affineWeylGroup | IsGrassmannianCosetRep P b u}) :=
  (rfl)

/-- Every Grassmannian Schubert class `ξ_u` (`IsGrassmannianCosetRep P b u`) belongs to
`affineGrassmannianHomology`. -/
theorem affineSchubertClass_mem_affineGrassmannianHomology {u : P.affineWeylGroup}
    (hu : IsGrassmannianCosetRep P b u) :
    affineSchubertClass R₀ P Λ b u ∈ affineGrassmannianHomology R₀ P Λ b :=
  Submodule.subset_span ⟨u, hu, rfl⟩

/-- The basepoint class `etaZero` belongs to `affineGrassmannianHomology`. -/
theorem etaZero_mem_affineGrassmannianHomology :
    etaZero R₀ P Λ ∈ affineGrassmannianHomology R₀ P Λ b := by
  rw [← affineSchubertClass_one R₀ P Λ b]
  exact affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b (isGrassmannianCosetRep_one P b)

end CoxeterBraid

end BraidAndMatsumoto

/-! ### 3. Concrete rank-two rational witness (`A_2`) -/

section RationalA2Witness

/-- Nonvanishing witness on rational `A_2`: `ξ_{s_0} ≠ 0` and `A_{[s_0, s_0]} = 0`. -/
theorem a2_affineSchubertClass_witness :
    let ht : (DynkinType.A 2).Valid := by decide
    let hne : Nonempty (Fin (DynkinType.A 2).numRoots) := ⟨⟨0, by decide⟩⟩
    let hst : IsScalarTower ℚ ℚ (Fin (DynkinType.A 2).rank → ℚ) := IsScalarTower.left _
    let P₂ := (DynkinType.A 2).rationalRootSystem ht
    let b₂ := (DynkinType.A 2).rationalBase ht
    affineSchubertClass ℚ P₂ (⊤ : Submodule ℚ (Fin (DynkinType.A 2).rank → ℚ)) b₂
        (affineSimpleRefl P₂ b₂ none) ≠ 0 ∧
      nilHeckeWordProd ℚ P₂ (⊤ : Submodule ℚ (Fin (DynkinType.A 2).rank → ℚ)) b₂
        [none, none] = 0 := by
  intro ht hne hst P₂ b₂
  refine ⟨fun h0 ↦ ?_, by rw [nilHeckeWordProd_cons, nilHeckeWordProd_cons, nilHeckeWordProd_nil,
    mul_one, nilHeckeGen_mul_self]⟩
  rw [affineSchubertClass_affineSimpleRefl, nilHeckeGen_smul_etaZero] at h0
  have hs0 : affineSimpleRefl P₂ b₂ none • (0 : P₂.corootSpan ℤ) ≠ 0 := fun heq ↦ by
    have hv := congrArg Subtype.val heq
    simp only [coe_affineWeylGroup_smul_corootSpan, Submodule.coe_zero, coe_affineSimpleRefl,
      RootPairing.Base.affineWallReflection_none, P₂.affineCoreflection_apply_eq_sub, map_zero,
      zero_sub, neg_smul, one_smul, sub_neg_eq_add, zero_add] at hv
    exact P₂.flip.ne_zero b₂.highestRoot hv
  have hc := congrArg (fun z ↦ z.coeff 0) h0
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.sub_apply,
    Finsupp.zero_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hs0.symm, sub_zero] at hc
  exact inv_ne_zero (rootFrac_ne_zero ℚ P₂ (⊤ : Submodule ℚ (Fin _ → ℚ)) _) hc

end RationalA2Witness

end RootPairing.AffineNilHecke
