/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Analytification.Affine
public import PaperLib.AlgebraicGeometry.HodgeStructure.HeisenbergEllipticCharts
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import Mathlib.Algebra.Polynomial.Laurent

import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicGeometry.Analytification.HolomorphicRigidity
import PaperLib.RingTheory.Smooth.LaurentPolynomial

/-!
# Algebraic Model of the Punctured Degree-`d` Line Bundle over an Elliptic Curve

For a field `K` with `2 ≠ 0` and `3 ≠ 0`, a nonzero parameter `a : K`, and a positive integer
`d ≥ 1`, this module constructs the punctured total space `PuncturedLineBundle.scheme K a d` of
the degree-`d` ample line bundle `𝒪_E(d · O)` over the short Weierstrass elliptic curve
`E : y² = x³ - a x`, proves that it is a smooth quasi-projective algebraic variety over `K`, and
when `K` is a `T₁` topological field identifies its analytification
`(PuncturedLineBundle.scheme K a d).Analytification K` topologically with the character space
`PuncturedLineBundle.Char K a d`. (Specializing `K = ℂ` and `a = g₂(Λ) / 4` recovers the
punctured degree-`d` line bundle over the square complex elliptic curve.)

Note that `PuncturedLineBundle.genRaw` and `PuncturedLineBundle.CoordRing` are intended for
`d ≥ 1`: the `d - 1` exponents in generators 7 and 8 use `Nat` truncated subtraction for `d = 0`,
while the second Laurent chart, smoothness, and chart-recovery theorems require `0 < d`.

## Main declarations

* `PaperLib.AlgebraicGeometry.HodgeStructure.PuncturedLineBundle.CoordRing`: the eight-generator
  `K`-subalgebra `A_d ⊂ WeierstrassChartRing0 K a[α]` whose basic opens `D(g₁)` and `D(g₅)` glue
  `(E \ {O}) × 𝔾_m` and `(E \ {y = 0}) × 𝔾_m` along `α = β u^d`.
* `PaperLib.AlgebraicGeometry.HodgeStructure.PuncturedLineBundle.toChart0AlgEquiv`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.PuncturedLineBundle.toChart1AlgEquiv`: explicit
  Laurent chart isomorphisms `(A_d)_{g₁} ≃ₐ[K] WeierstrassChartRing0 K a[T;T⁻¹]` and
  `(A_d)_{g₅} ≃ₐ[K] WeierstrassChartRing1 K a[T;T⁻¹]`.
* `PaperLib.AlgebraicGeometry.HodgeStructure.PuncturedLineBundle.scheme`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.PuncturedLineBundle.instIsQuasiProjectiveVarietyOver`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.PuncturedLineBundle.isSmoothVarietyOver`: the open
  subscheme `D(g₁) ∪ D(g₅) ⊂ Spec A_d`, proved to be a smooth quasi-projective variety over `K`.
* `PaperLib.AlgebraicGeometry.HodgeStructure.PuncturedLineBundle.Char`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.PuncturedLineBundle.analytificationHomeomorph`:
  character model and homeomorphism `(scheme K a d).Analytification K ≃ₜ Char K a d`, with chart
  constructors `mkChar0`, `mkChar1`, overlap glue `mkChar0_eq_mkChar1`, and chart recovery
  theorems (`\label{subsec:ag-hodge-heisenberg-line-bundle}`,
  `\label{prop:ag-hodge-heisenberg-line-bundle}`).

## References

* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*,
  *Publ. Math. IHÉS* **48** (1978), 137–204, §10. DOI: `10.1007/BF02684316`.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106,
  Springer, New York, 2009, §III.1 and §VI.3. DOI: `10.1007/978-0-387-09494-6`.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, New York, 1977,
  Chapter II §§2–3 and Chapter III §10. DOI: `10.1007/978-1-4757-3849-0`.
* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, *Ann. Inst. Fourier* **6** (1956),
  1–42, §1. DOI: `10.5802/aif.59`.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial
open scoped Polynomial LaurentPolynomial PaperLib.AlgebraicGeometry.HodgeStructure

universe u

namespace PaperLib.AlgebraicGeometry.HodgeStructure.PuncturedLineBundle

/-! ### 1. The eight-generator subalgebra `CoordRing K a d` and its two Laurent charts -/

section BundleRing

/-- The eight raw generators of `PuncturedLineBundle.CoordRing K a d` inside
`Polynomial (WeierstrassChartRing0 K a)`. Intended for `d ≥ 1`; for `d = 0`, `d - 1` uses `Nat`
truncated subtraction. -/
noncomputable def genRaw (K : Type u) [CommRing K] (a : K) (d : ℕ) :
    Fin 8 → Polynomial (WeierstrassChartRing0 K a)
  | 0 => X
  | 1 => X ^ 2 * C (weierstrassChart0X K a)
  | 2 => X ^ 3 * C (weierstrassChart0Y K a)
  | 3 => X ^ 2 * C (weierstrassChart0X K a ^ d)
  | 4 => X ^ 3 * C (weierstrassChart0Y K a ^ d)
  | 5 => X ^ 4 * C ((weierstrassChart0X K a ^ 2 - algebraMap K _ a) ^ d)
  | 6 => X ^ 3 * C (weierstrassChart0Y K a ^ (d - 1) * weierstrassChart0X K a)
  | 7 => X ^ 3 * C (weierstrassChart0Y K a ^ (d - 1))

/-- The affine coordinate ring `A_d ⊂ WeierstrassChartRing0 K a[α]` of the ambient affine variety
for the punctured degree-`d` line bundle over `y² = x³ - a x`. Intended for `d ≥ 1` (with `Nat`
truncated subtraction in generators 7 and 8 when `d = 0`). -/
noncomputable def CoordRing (K : Type u) [CommRing K] (a : K) (d : ℕ) :
    Subalgebra K (Polynomial (WeierstrassChartRing0 K a)) :=
  Algebra.adjoin K (Set.range (genRaw K a d))

/-- The `i`-th canonical generator of `PuncturedLineBundle.CoordRing K a d`. -/
noncomputable def gen (K : Type u) [CommRing K] (a : K) (d : ℕ) (i : Fin 8) :
    CoordRing K a d :=
  ⟨genRaw K a d i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

/-- First canonical generator `g₁ = α`. -/
noncomputable abbrev gen1 (K : Type u) [CommRing K] (a : K) (d : ℕ) : CoordRing K a d :=
  gen K a d 0

/-- Second canonical generator `g₂ = α² x`. -/
noncomputable abbrev gen2 (K : Type u) [CommRing K] (a : K) (d : ℕ) : CoordRing K a d :=
  gen K a d 1

/-- Third canonical generator `g₃ = α³ y`. -/
noncomputable abbrev gen3 (K : Type u) [CommRing K] (a : K) (d : ℕ) : CoordRing K a d :=
  gen K a d 2

/-- Fourth canonical generator `g₄ = α² x^d`. -/
noncomputable abbrev gen4 (K : Type u) [CommRing K] (a : K) (d : ℕ) : CoordRing K a d :=
  gen K a d 3

/-- Fifth canonical generator `g₅ = α³ y^d`. -/
noncomputable abbrev gen5 (K : Type u) [CommRing K] (a : K) (d : ℕ) : CoordRing K a d :=
  gen K a d 4

/-- Sixth canonical generator `g₆ = α⁴ (x² - a)^d`. -/
noncomputable abbrev gen6 (K : Type u) [CommRing K] (a : K) (d : ℕ) : CoordRing K a d :=
  gen K a d 5

/-- Seventh canonical generator `g₇ = α³ y^(d-1) x`. -/
noncomputable abbrev gen7 (K : Type u) [CommRing K] (a : K) (d : ℕ) : CoordRing K a d :=
  gen K a d 6

/-- Eighth canonical generator `g₈ = α³ y^(d-1)`. -/
noncomputable abbrev gen8 (K : Type u) [CommRing K] (a : K) (d : ℕ) : CoordRing K a d :=
  gen K a d 7

instance instIsDomainCoordRing (K : Type u) [Field K] (a : K) (d : ℕ) :
    IsDomain (CoordRing K a d) :=
  Subalgebra.isDomain (CoordRing K a d)

instance instFiniteTypeCoordRing (K : Type u) [CommRing K] (a : K) (d : ℕ) :
    Algebra.FiniteType K (CoordRing K a d) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range (genRaw K a d))

/-- The first generator `g₁ = α` is nonzero in `CoordRing K a d`. -/
theorem gen1_ne_zero (K : Type u) [Field K] (a : K) (d : ℕ) : gen1 K a d ≠ 0 := by
  intro h
  exact X_ne_zero (congrArg Subtype.val h)

private noncomputable def laurentLiftAlgHom {K : Type u} [CommRing K]
    {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (u : Sˣ) : LaurentPolynomial R →ₐ[K] S where
  toRingHom := LaurentPolynomial.eval₂ f.toRingHom u
  commutes' c := by
    change LaurentPolynomial.eval₂ f.toRingHom u (LaurentPolynomial.C (algebraMap K R c)) =
      algebraMap K S c
    rw [LaurentPolynomial.eval₂_C]
    exact f.commutes c

private lemma laurentLiftAlgHom_C {K : Type u} [CommRing K]
    {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (u : Sˣ) (r : R) :
    laurentLiftAlgHom f u (LaurentPolynomial.C r) = f r :=
  LaurentPolynomial.eval₂_C f.toRingHom u r

private lemma laurentLiftAlgHom_T {K : Type u} [CommRing K]
    {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (u : Sˣ) (n : ℤ) :
    laurentLiftAlgHom f u (LaurentPolynomial.T n) = ((u ^ n : Sˣ) : S) :=
  LaurentPolynomial.eval₂_T f.toRingHom u n

private lemma laurentAlgHom_ext {K : Type u} [CommRing K]
    {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {φ ψ : LaurentPolynomial R →ₐ[K] S}
    (hC : ∀ r : R, φ (LaurentPolynomial.C r) = ψ (LaurentPolynomial.C r))
    (hT1 : φ (LaurentPolynomial.T 1) = ψ (LaurentPolynomial.T 1))
    (hTm1 : φ (LaurentPolynomial.T (-1)) = ψ (LaurentPolynomial.T (-1))) :
    φ = ψ := by
  apply AlgHom.ext
  intro p
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T n r =>
    rw [map_mul, map_mul, hC r]
    congr 1
    induction n using Int.induction_on with
    | zero =>
      change φ 1 = ψ 1
      rw [map_one, map_one]
    | succ k ih =>
      rw [LaurentPolynomial.T_add, map_mul, map_mul, ih, hT1]
    | pred k ih =>
      rw [sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, map_mul, ih, hTm1]
  | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]

private noncomputable def toChart0Data (K : Type u) [Field K] (a : K) (d : ℕ) :
    { e : Localization.Away (gen1 K a d) ≃ₐ[K] LaurentPolynomial (WeierstrassChartRing0 K a) //
      ∀ r : CoordRing K a d, e (algebraMap _ _ r) = Polynomial.toLaurent r.1 } := by
  let toLaurentPoly :
      Polynomial (WeierstrassChartRing0 K a) →ₐ[K] LaurentPolynomial (WeierstrassChartRing0 K a) :=
    { toRingHom := Polynomial.toLaurent
      commutes' := fun c ↦ by
        change Polynomial.toLaurent
            (Polynomial.C (algebraMap K (WeierstrassChartRing0 K a) c)) =
          LaurentPolynomial.C (algebraMap K (WeierstrassChartRing0 K a) c)
        simp [Polynomial.toLaurent_C] }
  let toLaurent0 : CoordRing K a d →ₐ[K] LaurentPolynomial (WeierstrassChartRing0 K a) :=
    toLaurentPoly.comp (CoordRing K a d).val
  have htoLaurent0_inj : Function.Injective toLaurent0 :=
    Polynomial.toLaurent_injective.comp Subtype.val_injective
  have hg1_unit : IsUnit (toLaurent0 (gen1 K a d)) := by
    have hval : toLaurent0 (gen1 K a d) = LaurentPolynomial.T 1 := by
      change Polynomial.toLaurent (X : Polynomial (WeierstrassChartRing0 K a)) =
        LaurentPolynomial.T 1
      exact Polynomial.toLaurent_X
    rw [hval]
    exact ⟨⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩, rfl⟩
  let fwd : Localization.Away (gen1 K a d) →ₐ[K] LaurentPolynomial (WeierstrassChartRing0 K a) :=
    (IsLocalization.Away.liftAlgHom (S := Localization.Away (gen1 K a d)) (gen1 K a d)
      (f := toLaurent0) hg1_unit).restrictScalars K
  have hfwd_alg (r : CoordRing K a d) : fwd (algebraMap _ _ r) = toLaurent0 r := by simp [fwd]
  have hfwd_inj : Function.Injective fwd := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.mk'_surjective (Submonoid.powers (gen1 K a d)) z
    dsimp only at hzs
    rw [← hzs] at hz ⊢
    have hmul : fwd (IsLocalization.mk' _ r s) * fwd (algebraMap _ _ s.1) =
        fwd (algebraMap _ _ r) := by
      rw [← map_mul, IsLocalization.mk'_spec]
    rw [hz, zero_mul, hfwd_alg] at hmul
    have hr : r = 0 := htoLaurent0_inj (hmul.symm.trans (map_zero toLaurent0).symm)
    rw [hr, IsLocalization.mk'_zero]
  let u1Loc : (Localization.Away (gen1 K a d))ˣ :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (gen1 K a d)) (gen1 K a d)).unit
  let u1Inv : Localization.Away (gen1 K a d) := ↑u1Loc⁻¹
  have hu1_val : (u1Loc : Localization.Away (gen1 K a d)) = algebraMap _ _ (gen1 K a d) :=
    (IsLocalization.Away.algebraMap_isUnit (gen1 K a d)).unit_spec
  let xLoc : Localization.Away (gen1 K a d) := algebraMap _ _ (gen2 K a d) * u1Inv ^ 2
  let yLoc : Localization.Away (gen1 K a d) := algebraMap _ _ (gen3 K a d) * u1Inv ^ 3
  have hrel_gen : gen3 K a d ^ 2 = gen2 K a d ^ 3 -
      algebraMap K (CoordRing K a d) a * gen2 K a d * gen1 K a d ^ 4 := by
    apply Subtype.ext
    change (X ^ 3 * C (weierstrassChart0Y K a) : Polynomial (WeierstrassChartRing0 K a)) ^ 2 =
      (X ^ 2 * C (weierstrassChart0X K a)) ^ 3 -
        C (algebraMap K (WeierstrassChartRing0 K a) a) *
          (X ^ 2 * C (weierstrassChart0X K a)) * X ^ 4
    have hsq : C (weierstrassChart0Y K a ^ 2) =
        C (weierstrassChart0X K a ^ 3 -
          algebraMap K (WeierstrassChartRing0 K a) a * weierstrassChart0X K a) :=
      congrArg C (weierstrassChart0Y_sq K a)
    simp only [map_sub, map_pow, map_mul] at hsq
    linear_combination X ^ 6 * hsq
  have hrel_loc : yLoc ^ 2 = xLoc ^ 3 - algebraMap K _ a * xLoc := by
    let φ1 := algebraMap (CoordRing K a d) (Localization.Away (gen1 K a d))
    have hinv : u1Inv * φ1 (gen1 K a d) = 1 := by rw [← hu1_val]; exact Units.inv_mul u1Loc
    have hgen := congrArg φ1 hrel_gen
    simp only [map_sub, map_pow, map_mul] at hgen
    have halg : φ1 (algebraMap K (CoordRing K a d) a) =
        algebraMap K (Localization.Away (gen1 K a d)) a := rfl
    rw [halg] at hgen
    dsimp only [xLoc, yLoc]
    linear_combination u1Inv ^ 6 * hgen -
      (algebraMap K (Localization.Away (gen1 K a d)) a * φ1 (gen2 K a d) * u1Inv ^ 2 *
        (u1Inv ^ 3 * φ1 (gen1 K a d) ^ 3 + u1Inv ^ 2 * φ1 (gen1 K a d) ^ 2 +
          u1Inv * φ1 (gen1 K a d) + 1)) * hinv
  let bwdCurve0 : WeierstrassChartRing0 K a →ₐ[K] Localization.Away (gen1 K a d) :=
    liftWeierstrassChart0AlgHom a xLoc yLoc hrel_loc
  let bwd :
      LaurentPolynomial (WeierstrassChartRing0 K a) →ₐ[K] Localization.Away (gen1 K a d) :=
    laurentLiftAlgHom bwdCurve0 u1Loc
  have hfb : fwd.comp bwd = AlgHom.id K (LaurentPolynomial (WeierstrassChartRing0 K a)) := by
    have hfwd_g1 : fwd (algebraMap _ _ (gen1 K a d)) = LaurentPolynomial.T 1 := by
      rw [hfwd_alg]; exact Polynomial.toLaurent_X
    have hfwd_u1inv : fwd u1Inv = LaurentPolynomial.T (-1) := by
      have h1 : fwd (algebraMap _ _ (gen1 K a d)) * fwd u1Inv = 1 := by
        rw [← map_mul, ← hu1_val, Units.mul_inv, map_one]
      rw [hfwd_g1] at h1
      apply mul_left_cancel₀
        (show (LaurentPolynomial.T 1 : LaurentPolynomial (WeierstrassChartRing0 K a)) ≠ 0 by
          intro h; have := congrArg (· * LaurentPolynomial.T (-1)) h
          rw [← LaurentPolynomial.T_add] at this; simp at this)
      rw [h1, ← LaurentPolynomial.T_add]; simp
    apply laurentAlgHom_ext
    · intro r
      change fwd (bwd (LaurentPolynomial.C r)) = LaurentPolynomial.C r
      rw [laurentLiftAlgHom_C]
      have hcomp : (fwd.comp bwdCurve0) =
          { toRingHom := LaurentPolynomial.C, commutes' := fun _ ↦ rfl } := by
        apply weierstrassChart0AlgHom_ext
        · change fwd (bwdCurve0 (weierstrassChart0X K a)) =
            LaurentPolynomial.C (weierstrassChart0X K a)
          rw [liftWeierstrassChart0AlgHom_x0]
          simp only [xLoc, map_mul, map_pow, hfwd_u1inv, hfwd_alg]
          have h2 : toLaurent0 (gen2 K a d) =
              LaurentPolynomial.T 2 * LaurentPolynomial.C (weierstrassChart0X K a) := by
            change Polynomial.toLaurent (X ^ 2 * C (weierstrassChart0X K a)) = _
            simp [Polynomial.toLaurent_X, Polynomial.toLaurent_C, map_mul, map_pow]
          rw [h2, mul_assoc, mul_comm (LaurentPolynomial.C (weierstrassChart0X K a)), ← mul_assoc,
            LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]; simp
        · change fwd (bwdCurve0 (weierstrassChart0Y K a)) =
            LaurentPolynomial.C (weierstrassChart0Y K a)
          rw [liftWeierstrassChart0AlgHom_y0]
          simp only [yLoc, map_mul, map_pow, hfwd_u1inv, hfwd_alg]
          have h3 : toLaurent0 (gen3 K a d) =
              LaurentPolynomial.T 3 * LaurentPolynomial.C (weierstrassChart0Y K a) := by
            change Polynomial.toLaurent (X ^ 3 * C (weierstrassChart0Y K a)) = _
            simp [Polynomial.toLaurent_X, Polynomial.toLaurent_C, map_mul, map_pow]
          rw [h3, mul_assoc, mul_comm (LaurentPolynomial.C (weierstrassChart0Y K a)), ← mul_assoc,
            LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]; simp
      exact AlgHom.congr_fun hcomp r
    · simp [bwd, laurentLiftAlgHom_T, hu1_val, hfwd_g1]
    · simp [bwd, laurentLiftAlgHom_T, hfwd_u1inv, u1Inv]
  exact ⟨AlgEquiv.ofBijective fwd ⟨hfwd_inj, Function.RightInverse.surjective
    (fun z ↦ AlgHom.congr_fun hfb z)⟩, fun r ↦ hfwd_alg r⟩

/-- First chart isomorphism `(A_d)_{g₁} ≃ₐ[K] WeierstrassChartRing0 K a[T;T⁻¹]`. -/
noncomputable def toChart0AlgEquiv (K : Type u) [Field K] (a : K) (d : ℕ) :
    Localization.Away (gen1 K a d) ≃ₐ[K] LaurentPolynomial (WeierstrassChartRing0 K a) :=
  (toChart0Data K a d).1

/-- Under `toChart0AlgEquiv K a d`, each element `r : CoordRing K a d` maps to
`Polynomial.toLaurent r.1`. -/
theorem toChart0AlgEquiv_algebraMap (K : Type u) [Field K] (a : K) (d : ℕ)
    (r : CoordRing K a d) :
    toChart0AlgEquiv K a d (algebraMap _ _ r) = Polynomial.toLaurent r.1 :=
  (toChart0Data K a d).2 r

/-- The eight images of the generators of `CoordRing K a d` in
`WeierstrassChartRing1 K a[T;T⁻¹]`. -/
private noncomputable def chart1Img (K : Type u) [CommRing K] (a : K) (d : ℕ) :
    Fin 8 → LaurentPolynomial (WeierstrassChartRing1 K a)
  | 0 => LaurentPolynomial.T 1 * LaurentPolynomial.C (weierstrassChart1U K a ^ d)
  | 1 => LaurentPolynomial.T 2 *
      LaurentPolynomial.C (weierstrassChart1U K a ^ (2 * d - 2) * weierstrassChart1Unit K a)
  | 2 => LaurentPolynomial.T 3 *
      LaurentPolynomial.C (weierstrassChart1U K a ^ (3 * d - 3) * weierstrassChart1Unit K a)
  | 3 => LaurentPolynomial.T 2 * LaurentPolynomial.C (weierstrassChart1Unit K a ^ d)
  | 4 => LaurentPolynomial.T 3 * LaurentPolynomial.C (weierstrassChart1Unit K a ^ d)
  | 5 => LaurentPolynomial.T 4 * LaurentPolynomial.C (weierstrassChart1Unit K a ^ d)
  | 6 => LaurentPolynomial.T 3 *
      LaurentPolynomial.C (weierstrassChart1U K a * weierstrassChart1Unit K a ^ d)
  | 7 => LaurentPolynomial.T 3 *
      LaurentPolynomial.C (weierstrassChart1W K a * weierstrassChart1Unit K a ^ d)

private lemma gen7_cube_rel (K : Type u) [CommRing K] (a : K) (d : ℕ) (hd : 0 < d) :
    gen7 K a d ^ 3 = gen8 K a d * gen5 K a d ^ 2 +
      algebraMap K (CoordRing K a d) a * gen7 K a d * gen8 K a d ^ 2 := by
  apply Subtype.ext
  change (X ^ 3 * C (weierstrassChart0Y K a ^ (d - 1) * weierstrassChart0X K a) :
      Polynomial (WeierstrassChartRing0 K a)) ^ 3 =
    (X ^ 3 * C (weierstrassChart0Y K a ^ (d - 1))) *
        (X ^ 3 * C (weierstrassChart0Y K a ^ d)) ^ 2 +
      C (algebraMap K (WeierstrassChartRing0 K a) a) *
        (X ^ 3 * C (weierstrassChart0Y K a ^ (d - 1) * weierstrassChart0X K a)) *
        (X ^ 3 * C (weierstrassChart0Y K a ^ (d - 1))) ^ 2
  have hsq : C (weierstrassChart0Y K a) ^ 2 =
      C (weierstrassChart0X K a) ^ 3 -
        C (algebraMap K (WeierstrassChartRing0 K a) a) * C (weierstrassChart0X K a) := by
    simpa [map_sub, map_pow, map_mul] using congrArg C (weierstrassChart0Y_sq K a)
  have hpow : (weierstrassChart0Y K a ^ (d - 1)) ^ 3 * weierstrassChart0Y K a ^ 2 =
      weierstrassChart0Y K a ^ (d - 1) * (weierstrassChart0Y K a ^ d) ^ 2 := by
    have : 3 * (d - 1) + 2 = (d - 1) + 2 * d := by omega
    rw [← pow_mul, mul_comm (d - 1) 3, ← pow_add, ← pow_mul, mul_comm d 2, ← pow_add, this]
  have hCpow : (C (weierstrassChart0Y K a) ^ (d - 1)) ^ 3 * C (weierstrassChart0Y K a) ^ 2 =
      C (weierstrassChart0Y K a) ^ (d - 1) * (C (weierstrassChart0Y K a) ^ d) ^ 2 := by
    simpa [map_pow, map_mul] using congrArg C hpow
  simp only [map_mul, map_pow]
  linear_combination (-X ^ 9 * (C (weierstrassChart0Y K a) ^ (d - 1)) ^ 3) * hsq + X ^ 9 * hCpow

private lemma gen4_mul_gen6 (K : Type u) [CommRing K] (a : K) (d : ℕ) :
    gen4 K a d * gen6 K a d = gen5 K a d ^ 2 := by
  apply Subtype.ext
  change (X ^ 2 * C (weierstrassChart0X K a ^ d)) *
      (X ^ 4 * C ((weierstrassChart0X K a ^ 2 -
        algebraMap K (WeierstrassChartRing0 K a) a) ^ d)) =
    (X ^ 3 * C (weierstrassChart0Y K a ^ d)) ^ 2
  have hprod : weierstrassChart0X K a ^ d *
      (weierstrassChart0X K a ^ 2 - algebraMap K (WeierstrassChartRing0 K a) a) ^ d =
      (weierstrassChart0Y K a ^ d) ^ 2 := by
    rw [← mul_pow, ← pow_mul, mul_comm d 2, pow_mul, weierstrassChart0Y_sq K a]; ring_nf
  have hCprod : C (weierstrassChart0X K a ^ d) *
      C ((weierstrassChart0X K a ^ 2 - algebraMap K (WeierstrassChartRing0 K a) a) ^ d) =
      C (weierstrassChart0Y K a ^ d) ^ 2 := by
    rw [← map_mul, ← map_pow, hprod]
  linear_combination X ^ 6 * hCprod

private noncomputable def chart1LocC (K : Type u) [Field K] (a : K) :
    WeierstrassChartRing1 K a →ₐ[K] Localization.Away (weierstrassChart1W K a) :=
  (Algebra.ofId (WeierstrassChartRing1 K a)
    (Localization.Away (weierstrassChart1W K a))).restrictScalars K

private lemma chart1LocC_inj (K : Type u) [Field K] (a : K) :
    Function.Injective (chart1LocC K a) :=
  IsLocalization.injective (Localization.Away (weierstrassChart1W K a))
    (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero (weierstrassChart1W_ne_zero K a)))

private noncomputable def chart1LocMap (K : Type u) [Field K] (a : K) :
    LaurentPolynomial (WeierstrassChartRing1 K a) →ₐ[K]
      LaurentPolynomial (Localization.Away (weierstrassChart1W K a)) :=
  laurentLiftAlgHom
    { toRingHom := LaurentPolynomial.C.comp (chart1LocC K a).toRingHom
      commutes' := fun c ↦ by
        change LaurentPolynomial.C
            (chart1LocC K a (algebraMap K (WeierstrassChartRing1 K a) c)) =
          LaurentPolynomial.C (algebraMap K (Localization.Away (weierstrassChart1W K a)) c)
        rw [(chart1LocC K a).commutes] }
    ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩

private lemma chart1LocMap_C (K : Type u) [Field K] (a : K) (r : WeierstrassChartRing1 K a) :
    chart1LocMap K a (LaurentPolynomial.C r) = LaurentPolynomial.C (chart1LocC K a r) :=
  laurentLiftAlgHom_C _ _ r

private lemma chart1LocMap_T (K : Type u) [Field K] (a : K) (n : ℤ) :
    chart1LocMap K a (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  unfold chart1LocMap
  rw [laurentLiftAlgHom_T]
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih]
    change LaurentPolynomial.T (k : ℤ) * LaurentPolynomial.T 1 = LaurentPolynomial.T ((k : ℤ) + 1)
    rw [← LaurentPolynomial.T_add]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih]
    change LaurentPolynomial.T (-(k : ℤ)) * LaurentPolynomial.T (-1) =
      LaurentPolynomial.T (-(k : ℤ) + -1)
    rw [← LaurentPolynomial.T_add]

private lemma chart1LocMap_inj (K : Type u) [Field K] (a : K) :
    Function.Injective (chart1LocMap K a) := by
  have hcoeff : ∀ (p : LaurentPolynomial (WeierstrassChartRing1 K a)) (n : ℤ),
      (chart1LocMap K a p).coeff n = chart1LocC K a (p.coeff n) := by
    intro p n
    induction p using LaurentPolynomial.induction_on' with
    | C_mul_T k r =>
      rw [map_mul, chart1LocMap_C, chart1LocMap_T, ← LaurentPolynomial.single_eq_C_mul_T,
        ← LaurentPolynomial.single_eq_C_mul_T]
      simp only [AddMonoidAlgebra.coeff_single]
      by_cases hk : k = n <;> simp [hk]
    | add p q ihp ihq => simp [ihp, ihq]
  intro p q hpq
  ext n
  exact chart1LocC_inj K a (by rw [← hcoeff p n, ← hcoeff q n, hpq])

private noncomputable def chart1EmbedPolyBase (K : Type u) [Field K] (a : K) :
    WeierstrassChartRing0 K a →ₐ[K]
      LaurentPolynomial (Localization.Away (weierstrassChart1W K a)) :=
  { toRingHom := LaurentPolynomial.C.comp (embedWeierstrassChart0ToLocW1 K a).toRingHom
    commutes' := fun c ↦ by
      change LaurentPolynomial.C
          (embedWeierstrassChart0ToLocW1 K a (algebraMap K (WeierstrassChartRing0 K a) c)) =
        LaurentPolynomial.C (algebraMap K (Localization.Away (weierstrassChart1W K a)) c)
      rw [(embedWeierstrassChart0ToLocW1 K a).commutes] }

private noncomputable def chart1EmbedPoly (K : Type u) [Field K] (a : K) (d : ℕ) :
    Polynomial (WeierstrassChartRing0 K a) →ₐ[K]
      LaurentPolynomial (Localization.Away (weierstrassChart1W K a)) :=
  Polynomial.eval₂AlgHom (chart1EmbedPolyBase K a)
    (LaurentPolynomial.T 1 * LaurentPolynomial.C (chart1LocC K a (weierstrassChart1U K a ^ d)))
    (fun _ ↦ Commute.all _ _)

private lemma chart1EmbedPoly_C (K : Type u) [Field K] (a : K) (d : ℕ)
    (r : WeierstrassChartRing0 K a) :
    chart1EmbedPoly K a d (C r) = LaurentPolynomial.C (embedWeierstrassChart0ToLocW1 K a r) := by
  change Polynomial.eval₂ (chart1EmbedPolyBase K a).toRingHom _ (C r) = _
  rw [eval₂_C]; rfl

private lemma chart1EmbedPoly_X (K : Type u) [Field K] (a : K) (d : ℕ) :
    chart1EmbedPoly K a d X =
      LaurentPolynomial.T 1 *
        LaurentPolynomial.C (chart1LocC K a (weierstrassChart1U K a ^ d)) := by
  change Polynomial.eval₂ (chart1EmbedPolyBase K a).toRingHom _ X = _
  rw [eval₂_X]

private lemma chart1EmbedPoly_inj (K : Type u) [Field K] (a : K) (d : ℕ) :
    Function.Injective (chart1EmbedPoly K a d) := by
  have hu1_ne : weierstrassChart1U K a ≠ 0 := by
    intro hu
    have hcube := weierstrassChart1U_cube K a
    rw [hu, zero_pow (by decide), mul_zero, zero_mul, add_zero] at hcube
    exact weierstrassChart1W_ne_zero K a hcube.symm
  have hcoeff : ∀ (p : Polynomial (WeierstrassChartRing0 K a)) (n : ℕ),
      (chart1EmbedPoly K a d p).coeff (n : ℤ) =
        embedWeierstrassChart0ToLocW1 K a (p.coeff n) *
          chart1LocC K a (weierstrassChart1U K a ^ (d * n)) := by
    intro p n
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih1 ih2 =>
      rw [map_add, coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        ih1, ih2, map_add, add_mul]
    | monomial k r =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, chart1EmbedPoly_C, chart1EmbedPoly_X,
        mul_pow, LaurentPolynomial.T_pow, mul_one, ← map_pow, ← map_pow, ← pow_mul,
        ← mul_assoc, mul_comm (LaurentPolynomial.C (embedWeierstrassChart0ToLocW1 K a r)),
        mul_assoc, ← map_mul,
        mul_comm (LaurentPolynomial.T (k : ℤ)), ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, coeff_C_mul_X_pow]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [Ne.symm hkn]
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext n
  have h0 := hcoeff p n
  rw [hp, AddMonoidAlgebra.coeff_zero] at h0
  have hpow_ne : chart1LocC K a (weierstrassChart1U K a ^ (d * n)) ≠ 0 := by
    intro h; exact pow_ne_zero (d * n) hu1_ne (chart1LocC_inj K a (h.trans (map_zero _).symm))
  have hcn : embedWeierstrassChart0ToLocW1 K a (p.coeff n) = 0 :=
    (mul_eq_zero.mp h0.symm).resolve_right hpow_ne
  exact embedWeierstrassChart0ToLocW1_injective K a
    (hcn.trans (map_zero (embedWeierstrassChart0ToLocW1 K a)).symm)

private lemma chart1Img_eq (K : Type u) [Field K] (a : K) (d : ℕ) (hd : 0 < d) :
    ∀ i : Fin 8, chart1EmbedPoly K a d (genRaw K a d i) = chart1LocMap K a (chart1Img K a d i) := by
  intro i
  let locC := chart1LocC K a
  let uw : (Localization.Away (weierstrassChart1W K a))ˣ :=
    (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (weierstrassChart1W K a)) (weierstrassChart1W K a)).unit
  let uwInv : Localization.Away (weierstrassChart1W K a) := ↑uw⁻¹
  have huw : (uw : Localization.Away (weierstrassChart1W K a)) = locC (weierstrassChart1W K a) :=
    (IsLocalization.Away.algebraMap_isUnit (weierstrassChart1W K a)).unit_spec
  have hinv_w : uwInv * locC (weierstrassChart1W K a) = 1 := by rw [← huw]; exact Units.inv_mul uw
  have hx_eq : embedWeierstrassChart0ToLocW1 K a (weierstrassChart0X K a) =
      locC (weierstrassChart1U K a) * uwInv :=
    embedWeierstrassChart0ToLocW1_x0 K a
  have hy_eq : embedWeierstrassChart0ToLocW1 K a (weierstrassChart0Y K a) = uwInv :=
    embedWeierstrassChart0ToLocW1_y0 K a
  have hu3_div_w :
      locC (weierstrassChart1U K a) ^ 3 * uwInv = locC (weierstrassChart1Unit K a) := by
    have hcube := congrArg locC (weierstrassChart1U_cube K a)
    simp only [map_add, map_pow, map_mul] at hcube
    have hs1 : locC (weierstrassChart1Unit K a) =
        1 + locC (algebraMap K (WeierstrassChartRing1 K a) a) *
          locC (weierstrassChart1U K a) * locC (weierstrassChart1W K a) := by
      rw [weierstrassChart1Unit_eq, map_add, map_one, map_mul, map_mul]
    rw [hcube, hs1]
    linear_combination
      (1 + locC (algebraMap K (WeierstrassChartRing1 K a) a) *
        locC (weierstrassChart1U K a) * locC (weierstrassChart1W K a)) * hinv_w
  have hu4_eq : locC (weierstrassChart1U K a) ^ 4 *
      (embedWeierstrassChart0ToLocW1 K a (weierstrassChart0X K a) ^ 2 -
        algebraMap K (Localization.Away (weierstrassChart1W K a)) a) =
      locC (weierstrassChart1Unit K a) := by
    rw [hx_eq]
    have hcube := congrArg locC (weierstrassChart1U_cube K a)
    simp only [map_add, map_pow, map_mul] at hcube
    have halg : locC (algebraMap K (WeierstrassChartRing1 K a) a) =
        algebraMap K (Localization.Away (weierstrassChart1W K a)) a := rfl
    rw [halg] at hcube
    linear_combination
      (locC (weierstrassChart1U K a) ^ 3 * uwInv ^ 2) * hcube +
      (locC (weierstrassChart1U K a) ^ 3 * uwInv +
        algebraMap K (Localization.Away (weierstrassChart1W K a)) a *
          locC (weierstrassChart1U K a) ^ 4 *
        (uwInv * locC (weierstrassChart1W K a) + 1)) * hinv_w + hu3_div_w
  have hT2 : (LaurentPolynomial.T 1 :
      LaurentPolynomial (Localization.Away (weierstrassChart1W K a))) ^ 2 =
      LaurentPolynomial.T 2 := by rw [LaurentPolynomial.T_pow]; rfl
  have hT3 : (LaurentPolynomial.T 1 :
      LaurentPolynomial (Localization.Away (weierstrassChart1W K a))) ^ 3 =
      LaurentPolynomial.T 3 := by rw [LaurentPolynomial.T_pow]; rfl
  have hT4 : (LaurentPolynomial.T 1 :
      LaurentPolynomial (Localization.Away (weierstrassChart1W K a))) ^ 4 =
      LaurentPolynomial.T 4 := by rw [LaurentPolynomial.T_pow]; rfl
  fin_cases i
  · simp only [genRaw, chart1Img, chart1EmbedPoly_X, map_mul, chart1LocMap_T, chart1LocMap_C]
  · simp only [genRaw, chart1Img, map_mul, map_pow, chart1EmbedPoly_X, chart1EmbedPoly_C,
      chart1LocMap_T, chart1LocMap_C]
    rw [mul_pow, hT2, mul_assoc]
    have hC : locC (weierstrassChart1U K a ^ d) ^ 2 *
        embedWeierstrassChart0ToLocW1 K a (weierstrassChart0X K a) =
        locC (weierstrassChart1U K a) ^ (2 * d - 2) * locC (weierstrassChart1Unit K a) := by
      rw [hx_eq, ← hu3_div_w]
      have h2d : 2 * d = (2 * d - 2) + 2 := by omega
      calc locC (weierstrassChart1U K a ^ d) ^ 2 * (locC (weierstrassChart1U K a) * uwInv)
          = locC (weierstrassChart1U K a) ^ (2 * d) *
              (locC (weierstrassChart1U K a) * uwInv) := by
            rw [map_pow, ← pow_mul, mul_comm d 2]
        _ = locC (weierstrassChart1U K a) ^ (2 * d - 2) *
              (locC (weierstrassChart1U K a) ^ 3 * uwInv) := by
            nth_rw 1 [h2d]; rw [pow_add]; ring
    simpa only [map_mul, map_pow] using
      congrArg (LaurentPolynomial.T 2 * LaurentPolynomial.C ·) hC
  · simp only [genRaw, chart1Img, map_mul, map_pow, chart1EmbedPoly_X, chart1EmbedPoly_C,
      chart1LocMap_T, chart1LocMap_C]
    rw [mul_pow, hT3, mul_assoc]
    have hC : locC (weierstrassChart1U K a ^ d) ^ 3 *
        embedWeierstrassChart0ToLocW1 K a (weierstrassChart0Y K a) =
        locC (weierstrassChart1U K a) ^ (3 * d - 3) * locC (weierstrassChart1Unit K a) := by
      rw [hy_eq, ← hu3_div_w]
      have h3d : 3 * d = (3 * d - 3) + 3 := by omega
      calc locC (weierstrassChart1U K a ^ d) ^ 3 * uwInv
          = locC (weierstrassChart1U K a) ^ (3 * d) * uwInv := by
            rw [map_pow, ← pow_mul, mul_comm d 3]
        _ = locC (weierstrassChart1U K a) ^ (3 * d - 3) *
              (locC (weierstrassChart1U K a) ^ 3 * uwInv) := by
            nth_rw 1 [h3d]; rw [pow_add]; ring
    simpa only [map_mul, map_pow] using
      congrArg (LaurentPolynomial.T 3 * LaurentPolynomial.C ·) hC
  · simp only [genRaw, chart1Img, map_mul, map_pow, chart1EmbedPoly_X, chart1EmbedPoly_C,
      chart1LocMap_T, chart1LocMap_C]
    rw [mul_pow, hT2, mul_assoc]
    have hC : locC (weierstrassChart1U K a ^ d) ^ 2 *
        embedWeierstrassChart0ToLocW1 K a (weierstrassChart0X K a) ^ d =
        locC (weierstrassChart1Unit K a) ^ d := by
      rw [hx_eq, ← hu3_div_w, map_pow, ← pow_mul, mul_comm d 2, mul_pow, ← mul_assoc, ← pow_add,
        show 2 * d + d = 3 * d by omega, pow_mul, ← mul_pow]
    simpa only [map_mul, map_pow] using
      congrArg (LaurentPolynomial.T 2 * LaurentPolynomial.C ·) hC
  · simp only [genRaw, chart1Img, map_mul, map_pow, chart1EmbedPoly_X, chart1EmbedPoly_C,
      chart1LocMap_T, chart1LocMap_C]
    rw [mul_pow, hT3, mul_assoc]
    have hC : locC (weierstrassChart1U K a ^ d) ^ 3 *
        embedWeierstrassChart0ToLocW1 K a (weierstrassChart0Y K a) ^ d =
        locC (weierstrassChart1Unit K a) ^ d := by
      rw [hy_eq, ← hu3_div_w, map_pow, ← pow_mul, mul_comm d 3, pow_mul, ← mul_pow]
    simpa only [map_mul, map_pow] using
      congrArg (LaurentPolynomial.T 3 * LaurentPolynomial.C ·) hC
  · simp only [genRaw, chart1Img, map_mul, map_pow, chart1EmbedPoly_X, chart1EmbedPoly_C,
      chart1LocMap_T, chart1LocMap_C]
    rw [mul_pow, hT4, mul_assoc]
    have hC : locC (weierstrassChart1U K a ^ d) ^ 4 *
        embedWeierstrassChart0ToLocW1 K a
          (weierstrassChart0X K a ^ 2 - algebraMap K (WeierstrassChartRing0 K a) a) ^ d =
        locC (weierstrassChart1Unit K a) ^ d := by
      rw [map_sub, map_pow, AlgHom.commutes, ← hu4_eq, map_pow, ← pow_mul, mul_comm d 4, pow_mul,
        ← mul_pow]
    simpa only [map_mul, map_pow] using
      congrArg (LaurentPolynomial.T 4 * LaurentPolynomial.C ·) hC
  · simp only [genRaw, chart1Img, map_mul, map_pow, chart1EmbedPoly_X, chart1EmbedPoly_C,
      chart1LocMap_T, chart1LocMap_C]
    rw [mul_pow, hT3, mul_assoc]
    have hC : locC (weierstrassChart1U K a ^ d) ^ 3 *
        (embedWeierstrassChart0ToLocW1 K a (weierstrassChart0Y K a) ^ (d - 1) *
          embedWeierstrassChart0ToLocW1 K a (weierstrassChart0X K a)) =
        locC (weierstrassChart1U K a) * locC (weierstrassChart1Unit K a) ^ d := by
      rw [hx_eq, hy_eq, ← hu3_div_w, map_pow, ← pow_mul, mul_comm d 3]
      have hd1 : d - 1 + 1 = d := by omega
      calc locC (weierstrassChart1U K a) ^ (3 * d) *
            (uwInv ^ (d - 1) * (locC (weierstrassChart1U K a) * uwInv))
          = locC (weierstrassChart1U K a) *
              (locC (weierstrassChart1U K a) ^ (3 * d) * uwInv ^ (d - 1 + 1)) := by
            rw [pow_add, pow_one]; ring
        _ = locC (weierstrassChart1U K a) *
              (locC (weierstrassChart1U K a) ^ 3 * uwInv) ^ d := by
            rw [hd1, mul_pow, ← pow_mul]
    simpa only [map_mul, map_pow] using
      congrArg (LaurentPolynomial.T 3 * LaurentPolynomial.C ·) hC
  · simp only [genRaw, chart1Img, map_mul, map_pow, chart1EmbedPoly_X, chart1EmbedPoly_C,
      chart1LocMap_T, chart1LocMap_C]
    rw [mul_pow, hT3, mul_assoc]
    have hC : locC (weierstrassChart1U K a ^ d) ^ 3 *
        embedWeierstrassChart0ToLocW1 K a (weierstrassChart0Y K a) ^ (d - 1) =
        locC (weierstrassChart1W K a) * locC (weierstrassChart1Unit K a) ^ d := by
      rw [hy_eq, ← hu3_div_w, map_pow, ← pow_mul, mul_comm d 3]
      have hd1 : d - 1 + 1 = d := by omega
      calc locC (weierstrassChart1U K a) ^ (3 * d) * uwInv ^ (d - 1)
          = locC (weierstrassChart1U K a) ^ (3 * d) * uwInv ^ (d - 1) *
              (uwInv * locC (weierstrassChart1W K a)) := by
            rw [hinv_w, mul_one]
        _ = locC (weierstrassChart1W K a) *
              (locC (weierstrassChart1U K a) ^ (3 * d) * uwInv ^ (d - 1 + 1)) := by
            rw [pow_add, pow_one]; ring
        _ = locC (weierstrassChart1W K a) *
              (locC (weierstrassChart1U K a) ^ 3 * uwInv) ^ d := by
            rw [hd1, mul_pow, ← pow_mul]
    simpa only [map_mul, map_pow] using
      congrArg (LaurentPolynomial.T 3 * LaurentPolynomial.C ·) hC

private noncomputable def toChart1RingHom (K : Type u) [Field K] (a : K) (d : ℕ) (hd : 0 < d) :
    { f : CoordRing K a d →ₐ[K] LaurentPolynomial (WeierstrassChartRing1 K a) //
      (∀ i : Fin 8, f (gen K a d i) = chart1Img K a d i) ∧ Function.Injective f } := by
  have hmem_range : ∀ r : CoordRing K a d,
      ∃ q : LaurentPolynomial (WeierstrassChartRing1 K a),
        chart1LocMap K a q = chart1EmbedPoly K a d r.1 := by
    intro ⟨r, hr⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨i, rfl⟩; exact ⟨chart1Img K a d i, (chart1Img_eq K a d hd i).symm⟩
    · intro c; exact ⟨algebraMap K _ c, by rw [AlgHom.commutes, AlgHom.commutes]⟩
    · rintro _ _ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩; exact ⟨q₁ + q₂, by rw [map_add, map_add, hq₁, hq₂]⟩
    · rintro _ _ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩; exact ⟨q₁ * q₂, by rw [map_mul, map_mul, hq₁, hq₂]⟩
  choose toFun htoFun using hmem_range
  let f : CoordRing K a d →ₐ[K] LaurentPolynomial (WeierstrassChartRing1 K a) :=
    { toFun := toFun
      map_one' := chart1LocMap_inj K a (by
        rw [htoFun, map_one]; exact map_one (chart1EmbedPoly K a d))
      map_mul' := fun r₁ r₂ ↦ chart1LocMap_inj K a (by
        rw [htoFun, map_mul, htoFun, htoFun]; exact map_mul (chart1EmbedPoly K a d) _ _)
      map_zero' := chart1LocMap_inj K a (by
        rw [htoFun, map_zero]; exact map_zero (chart1EmbedPoly K a d))
      map_add' := fun r₁ r₂ ↦ chart1LocMap_inj K a (by
        rw [htoFun, map_add, htoFun, htoFun]; exact map_add (chart1EmbedPoly K a d) _ _)
      commutes' := fun c ↦ chart1LocMap_inj K a (by
        rw [htoFun, AlgHom.commutes]; exact AlgHom.commutes (chart1EmbedPoly K a d) c) }
  refine ⟨f, fun i ↦ chart1LocMap_inj K a ((htoFun (gen K a d i)).trans (chart1Img_eq K a d hd i)),
    ?_⟩
  intro r₁ r₂ hr
  apply Subtype.ext
  apply chart1EmbedPoly_inj K a d
  rw [← htoFun r₁, ← htoFun r₂]
  exact congrArg (chart1LocMap K a) hr

/-- Helper bundling `toChart1AlgEquiv` with its values on the eight generators. -/
private noncomputable def toChart1Data (K : Type u) [Field K] (a : K) (d : ℕ) (hd : 0 < d) :
    { e : Localization.Away (gen5 K a d) ≃ₐ[K] LaurentPolynomial (WeierstrassChartRing1 K a) //
      ∀ i : Fin 8, e (algebraMap _ _ (gen K a d i)) = chart1Img K a d i } := by
  let toLaurent1 := (toChart1RingHom K a d hd).1
  have htoLaurent1_gen := (toChart1RingHom K a d hd).2.1
  have htoLaurent1_inj := (toChart1RingHom K a d hd).2.2
  have hg5_unit : IsUnit (toLaurent1 (gen5 K a d)) := by
    rw [htoLaurent1_gen 4]
    have hT3 : IsUnit (LaurentPolynomial.T 3 : LaurentPolynomial (WeierstrassChartRing1 K a)) :=
      ⟨⟨LaurentPolynomial.T 3, LaurentPolynomial.T (-3),
        by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩, rfl⟩
    exact hT3.mul (((isUnit_weierstrassChart1Unit K a).pow d).map LaurentPolynomial.C)
  let fwd :
      Localization.Away (gen5 K a d) →ₐ[K] LaurentPolynomial (WeierstrassChartRing1 K a) :=
    (IsLocalization.Away.liftAlgHom (S := Localization.Away (gen5 K a d)) (gen5 K a d)
      (f := toLaurent1) hg5_unit).restrictScalars K
  have hfwd_alg (r : CoordRing K a d) : fwd (algebraMap _ _ r) = toLaurent1 r := by simp [fwd]
  have hfwd_gen (i : Fin 8) : fwd (algebraMap _ _ (gen K a d i)) = chart1Img K a d i := by
    rw [hfwd_alg, htoLaurent1_gen]
  have hfwd_inj : Function.Injective fwd := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.mk'_surjective (Submonoid.powers (gen5 K a d)) z
    dsimp only at hzs
    rw [← hzs] at hz ⊢
    have hmul : fwd (IsLocalization.mk' _ r s) * fwd (algebraMap _ _ s.1) =
        fwd (algebraMap _ _ r) := by
      rw [← map_mul, IsLocalization.mk'_spec]
    rw [hz, zero_mul, hfwd_alg] at hmul
    have hr : r = 0 := htoLaurent1_inj (hmul.symm.trans (map_zero toLaurent1).symm)
    rw [hr, IsLocalization.mk'_zero]
  let u5 : (Localization.Away (gen5 K a d))ˣ :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (gen5 K a d)) (gen5 K a d)).unit
  let u5Inv : Localization.Away (gen5 K a d) := ↑u5⁻¹
  have hu5 : (u5 : Localization.Away (gen5 K a d)) = algebraMap _ _ (gen5 K a d) :=
    (IsLocalization.Away.algebraMap_isUnit (gen5 K a d)).unit_spec
  let wLoc : Localization.Away (gen5 K a d) := algebraMap _ _ (gen8 K a d) * u5Inv
  let uLoc : Localization.Away (gen5 K a d) := algebraMap _ _ (gen7 K a d) * u5Inv
  have hinv : u5Inv * algebraMap _ _ (gen5 K a d) = 1 := by rw [← hu5]; exact Units.inv_mul u5
  have hrel_loc1 : uLoc ^ 3 = wLoc + algebraMap K _ a * uLoc * wLoc ^ 2 := by
    have hgen := congrArg (algebraMap (CoordRing K a d) (Localization.Away (gen5 K a d)))
      (gen7_cube_rel K a d hd)
    simp only [RingHom.map_add, RingHom.map_pow, RingHom.map_mul] at hgen
    have halg : algebraMap (CoordRing K a d) (Localization.Away (gen5 K a d))
        (algebraMap K (CoordRing K a d) a) =
        algebraMap K (Localization.Away (gen5 K a d)) a := rfl
    rw [halg] at hgen
    dsimp only [uLoc, wLoc]
    linear_combination u5Inv ^ 3 * hgen +
      (algebraMap (CoordRing K a d) (Localization.Away (gen5 K a d)) (gen8 K a d) * u5Inv *
        (u5Inv * algebraMap (CoordRing K a d) (Localization.Away (gen5 K a d)) (gen5 K a d) +
          1)) * hinv
  let bwdCurve1 : WeierstrassChartRing1 K a →ₐ[K] Localization.Away (gen5 K a d) :=
    liftWeierstrassChart1AlgHom a uLoc wLoc hrel_loc1
  have h46_inv :
      (algebraMap _ _ (gen6 K a d) * u5Inv) * (algebraMap _ _ (gen4 K a d) * u5Inv) = 1 := by
    have h46 := congrArg (algebraMap (CoordRing K a d) (Localization.Away (gen5 K a d)))
      (gen4_mul_gen6 K a d)
    simp only [map_mul, map_pow] at h46
    linear_combination u5Inv ^ 2 * h46 + (u5Inv * algebraMap _ _ (gen5 K a d) + 1) * hinv
  let βUnit : (Localization.Away (gen5 K a d))ˣ :=
    ⟨algebraMap _ _ (gen6 K a d) * u5Inv, algebraMap _ _ (gen4 K a d) * u5Inv,
      h46_inv, by rw [mul_comm, h46_inv]⟩
  let bwd :
      LaurentPolynomial (WeierstrassChartRing1 K a) →ₐ[K] Localization.Away (gen5 K a d) :=
    laurentLiftAlgHom bwdCurve1 βUnit
  have hfb : fwd.comp bwd = AlgHom.id K (LaurentPolynomial (WeierstrassChartRing1 K a)) := by
    have hfwd_u5inv : fwd u5Inv *
        (LaurentPolynomial.T 3 * LaurentPolynomial.C (weierstrassChart1Unit K a ^ d)) = 1 := by
      have h5 : fwd (algebraMap _ _ (gen5 K a d)) =
          LaurentPolynomial.T 3 * LaurentPolynomial.C (weierstrassChart1Unit K a ^ d) := hfwd_gen 4
      rw [← h5, ← map_mul, ← hu5, Units.inv_mul, map_one]
    have hcancel : ∀ p q : LaurentPolynomial (WeierstrassChartRing1 K a),
        p * (LaurentPolynomial.T 3 * LaurentPolynomial.C (weierstrassChart1Unit K a ^ d)) =
          q * (LaurentPolynomial.T 3 * LaurentPolynomial.C (weierstrassChart1Unit K a ^ d)) →
          p = q := by
      intro p q hpq
      obtain ⟨v, hv⟩ := hg5_unit
      rw [htoLaurent1_gen 4] at hv
      have hunit : IsUnit (LaurentPolynomial.T 3 *
          LaurentPolynomial.C (weierstrassChart1Unit K a ^ d) :
          LaurentPolynomial (WeierstrassChartRing1 K a)) := ⟨v, hv⟩
      exact hunit.mul_left_inj.mp hpq
    apply laurentAlgHom_ext
    · intro r
      change fwd (bwd (LaurentPolynomial.C r)) = LaurentPolynomial.C r
      rw [laurentLiftAlgHom_C]
      have hcomp : (fwd.comp bwdCurve1) =
          { toRingHom := LaurentPolynomial.C, commutes' := fun _ ↦ rfl } := by
        apply weierstrassChart1AlgHom_ext
        · change fwd (bwdCurve1 (weierstrassChart1U K a)) =
            LaurentPolynomial.C (weierstrassChart1U K a)
          rw [liftWeierstrassChart1AlgHom_u1]; apply hcancel
          simp only [uLoc, map_mul, hfwd_gen 6, chart1Img, mul_assoc]
          rw [hfwd_u5inv, mul_one]; ring
        · change fwd (bwdCurve1 (weierstrassChart1W K a)) =
            LaurentPolynomial.C (weierstrassChart1W K a)
          rw [liftWeierstrassChart1AlgHom_w1]; apply hcancel
          simp only [wLoc, map_mul, hfwd_gen 7, chart1Img, mul_assoc]
          rw [hfwd_u5inv, mul_one]; ring
      exact AlgHom.congr_fun hcomp r
    · change fwd (bwd (LaurentPolynomial.T 1)) = LaurentPolynomial.T 1
      rw [laurentLiftAlgHom_T, zpow_one]; apply hcancel
      simp only [βUnit, map_mul, hfwd_gen 5, chart1Img, mul_assoc]
      rw [hfwd_u5inv, mul_one, ← mul_assoc, ← LaurentPolynomial.T_add]; rfl
    · change fwd (bwd (LaurentPolynomial.T (-1))) = LaurentPolynomial.T (-1)
      rw [laurentLiftAlgHom_T, zpow_neg_one]; apply hcancel
      simp only [βUnit, Units.inv_mk, map_mul, hfwd_gen 3, chart1Img, mul_assoc]
      rw [hfwd_u5inv, mul_one, ← mul_assoc, ← LaurentPolynomial.T_add]; rfl
  exact ⟨AlgEquiv.ofBijective fwd ⟨hfwd_inj, Function.RightInverse.surjective
    (fun z ↦ AlgHom.congr_fun hfb z)⟩, fun i ↦ hfwd_gen i⟩

/-- Second chart isomorphism `(A_d)_{g₅} ≃ₐ[K] WeierstrassChartRing1 K a[T;T⁻¹]` for `d ≥ 1`. -/
noncomputable def toChart1AlgEquiv (K : Type u) [Field K] (a : K) (d : ℕ) (hd : 0 < d) :
    Localization.Away (gen5 K a d) ≃ₐ[K] LaurentPolynomial (WeierstrassChartRing1 K a) :=
  (toChart1Data K a d hd).1

private lemma toChart1AlgEquiv_gen (K : Type u) [Field K] (a : K) (d : ℕ) (hd : 0 < d)
    (i : Fin 8) :
    toChart1AlgEquiv K a d hd (algebraMap _ _ (gen K a d i)) = chart1Img K a d i :=
  (toChart1Data K a d hd).2 i

end BundleRing

/-! ### 2. The smooth quasi-projective variety `PuncturedLineBundle.scheme K a d` -/

section BundleScheme

/-- The ambient affine scheme `Spec A_d`. -/
noncomputable abbrev ambient (K : Type u) [CommRing K] (a : K) (d : ℕ) : Scheme.{u} :=
  Spec (.of (CoordRing K a d))

/-- The open subset `D(g₁) ∪ D(g₅) ⊂ Spec A_d`. -/
noncomputable def bundleOpen (K : Type u) [CommRing K] (a : K) (d : ℕ) :
    (ambient K a d).Opens :=
  PrimeSpectrum.basicOpen (gen1 K a d) ⊔ PrimeSpectrum.basicOpen (gen5 K a d)

/-- The punctured degree-`d` line bundle scheme `X_d = D(g₁) ∪ D(g₅) ⊂ Spec A_d`. -/
noncomputable abbrev scheme (K : Type u) [CommRing K] (a : K) (d : ℕ) : Scheme.{u} :=
  (bundleOpen K a d).toScheme

private instance instIsOverBundleOpenIota (K : Type u) [CommRing K] (a : K) (d : ℕ) :
    (bundleOpen K a d).ι.IsOver (Spec (.of K)) := ⟨rfl⟩

private lemma nonempty_scheme (K : Type u) [Field K] (a : K) (d : ℕ) :
    Nonempty (scheme K a d) := by
  refine ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, Or.inl ?_⟩⟩
  change gen1 K a d ∉ (⊥ : Ideal (CoordRing K a d))
  rw [Ideal.mem_bot]
  exact gen1_ne_zero K a d

/-- `PuncturedLineBundle.scheme K a d` is a quasi-projective algebraic variety over `K`. -/
instance instIsQuasiProjectiveVarietyOver (K : Type u) [Field K] (a : K) (d : ℕ) :
    (scheme K a d).IsQuasiProjectiveVarietyOver K := by
  have _ : Nonempty (scheme K a d) := nonempty_scheme K a d
  have hAff : (ambient K a d).IsAffineVarietyOver K :=
    (Scheme.isAffineVarietyOver_spec_iff K (CoordRing K a d)).mpr ⟨inferInstance, inferInstance⟩
  have hQP : (ambient K a d).IsQuasiProjectiveVarietyOver K := inferInstance
  exact Scheme.instIsQuasiProjectiveVarietyOverOpens (K := K) (bundleOpen K a d)

private lemma smooth_localization_chart0 (K : Type u) [Field K] (h2 : (2 : K) ≠ 0)
    {a : K} (ha : a ≠ 0) (d : ℕ) :
    Algebra.Smooth K (Localization.Away (gen1 K a d)) := by
  have : Algebra.Smooth K (WeierstrassChartRing0 K a) := smooth_weierstrassChartRing0 h2 ha
  have : Algebra.Smooth K (LaurentPolynomial (WeierstrassChartRing0 K a)) :=
    smooth_laurentPolynomial_of_smooth K (WeierstrassChartRing0 K a)
  exact Algebra.Smooth.of_equiv (toChart0AlgEquiv K a d).symm

private lemma smooth_localization_chart1 (K : Type u) [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) {a : K} (ha : a ≠ 0) (d : ℕ) (hd : 0 < d) :
    Algebra.Smooth K (Localization.Away (gen5 K a d)) := by
  have : Algebra.Smooth K (WeierstrassChartRing1 K a) := smooth_weierstrassChartRing1 h2 h3 ha
  have : Algebra.Smooth K (LaurentPolynomial (WeierstrassChartRing1 K a)) :=
    smooth_laurentPolynomial_of_smooth K (WeierstrassChartRing1 K a)
  exact Algebra.Smooth.of_equiv (toChart1AlgEquiv K a d hd).symm

private lemma smooth_scheme_hom (K : Type u) [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) {a : K} (ha : a ≠ 0) (d : ℕ) (hd : 0 < d) :
    Smooth (scheme K a d ↘ Spec (.of K)) := by
  let U₀ : (ambient K a d).Opens := PrimeSpectrum.basicOpen (gen1 K a d)
  let U₁ : (ambient K a d).Opens := PrimeSpectrum.basicOpen (gen5 K a d)
  let V : Bool → (scheme K a d).Opens := fun b ↦
    if b then (bundleOpen K a d).ι ⁻¹ᵁ U₀ else (bundleOpen K a d).ι ⁻¹ᵁ U₁
  have hV : iSup V = ⊤ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top, Set.mem_iUnion,
      Set.mem_univ, iff_true]
    rcases x.2 with hx0 | hx1
    · exact ⟨true, hx0⟩
    · exact ⟨false, hx1⟩
  have hrange0 : Set.range ((V true).ι ≫ (bundleOpen K a d).ι) = Set.range U₀.ι := by
    ext y
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp, Set.mem_range,
      Function.comp_apply, V]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨⟨x.1.1, x.2⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩; exact ⟨⟨⟨y, Or.inl hy⟩, hy⟩, rfl⟩
  let e0 := IsOpenImmersion.isoOfRangeEq ((V true).ι ≫ (bundleOpen K a d).ι) U₀.ι hrange0
  have he0 : e0.hom ≫ U₀.ι = (V true).ι ≫ (bundleOpen K a d).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange0
  let iso0 : (V true).toScheme ≅ Spec (.of (Localization.Away (gen1 K a d))) :=
    e0 ≪≫ basicOpenIsoSpecAway (R := .of (CoordRing K a d)) (gen1 K a d)
  have hrange1 : Set.range ((V false).ι ≫ (bundleOpen K a d).ι) = Set.range U₁.ι := by
    ext y
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp, Set.mem_range,
      Function.comp_apply, V]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨⟨x.1.1, x.2⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩; exact ⟨⟨⟨y, Or.inr hy⟩, hy⟩, rfl⟩
  let e1 := IsOpenImmersion.isoOfRangeEq ((V false).ι ≫ (bundleOpen K a d).ι) U₁.ι hrange1
  have he1 : e1.hom ≫ U₁.ι = (V false).ι ≫ (bundleOpen K a d).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange1
  let iso1 : (V false).toScheme ≅ Spec (.of (Localization.Away (gen5 K a d))) :=
    e1 ≪≫ basicOpenIsoSpecAway (R := .of (CoordRing K a d)) (gen5 K a d)
  let 𝒰 := (scheme K a d).openCoverOfIsOpenCover V hV
  have _ : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := fun b ↦ by
    cases b with
    | true => exact @IsAffine.of_isIso _ _ iso0.hom iso0.isIso_hom inferInstance
    | false => exact @IsAffine.of_isIso _ _ iso1.hom iso1.isIso_hom inferInstance
  refine HasRingHomProperty.of_source_openCover (P := @Smooth) 𝒰 fun b ↦ ?_
  rw [← HasRingHomProperty.iff_of_isAffine (P := @Smooth)]
  cases b with
  | true =>
    have hcomp : 𝒰.f true ≫ (scheme K a d ↘ Spec (.of K)) =
        iso0.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap K (Localization.Away (gen1 K a d)))) := by
      change (V true).ι ≫ ((bundleOpen K a d).ι ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (CoordRing K a d)))) = _
      rw [← Category.assoc, ← he0, Category.assoc,
        ← basicOpenIsoSpecAway_hom_SpecMap (R := .of (CoordRing K a d)) (gen1 K a d),
        Category.assoc, ← Spec.map_comp, ← Category.assoc]
      rfl
    rw [hcomp]
    have hsm : Smooth (Spec.map (CommRingCat.ofHom
        (algebraMap K (Localization.Away (gen1 K a d))))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.smooth_algebraMap.mpr (smooth_localization_chart0 K h2 ha d)
    exact MorphismProperty.comp_mem _ _ _ inferInstance hsm
  | false =>
    have hcomp : 𝒰.f false ≫ (scheme K a d ↘ Spec (.of K)) =
        iso1.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap K (Localization.Away (gen5 K a d)))) := by
      change (V false).ι ≫ ((bundleOpen K a d).ι ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (CoordRing K a d)))) = _
      rw [← Category.assoc, ← he1, Category.assoc,
        ← basicOpenIsoSpecAway_hom_SpecMap (R := .of (CoordRing K a d)) (gen5 K a d),
        Category.assoc, ← Spec.map_comp, ← Category.assoc]
      rfl
    rw [hcomp]
    have hsm : Smooth (Spec.map (CommRingCat.ofHom
        (algebraMap K (Localization.Away (gen5 K a d))))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.smooth_algebraMap.mpr (smooth_localization_chart1 K h2 h3 ha d hd)
    exact MorphismProperty.comp_mem _ _ _ inferInstance hsm

/-- For every `d ≥ 1`, `(2 : K) ≠ 0`, `(3 : K) ≠ 0`, and `a ≠ 0`,
`PuncturedLineBundle.scheme K a d` is a smooth algebraic variety over `K`. -/
theorem isSmoothVarietyOver (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {a : K} (ha : a ≠ 0) (d : ℕ) (hd : 0 < d) :
    (scheme K a d).IsSmoothVarietyOver K :=
  have : Smooth (scheme K a d ↘ Spec (.of K)) := smooth_scheme_hom K h2 h3 ha d hd
  ⟨⟩

end BundleScheme

/-! ### 3. Character model `PuncturedLineBundle.Char` and analytification homeomorphism -/

section BundleAnalytification

/-- Explicit character model of `(PuncturedLineBundle.scheme K a d).Analytification K`: all
`K`-algebra homomorphisms `φ : A_d →ₐ[K] K` with `φ(g₁) ≠ 0` or `φ(g₅) ≠ 0`. -/
abbrev Char (K : Type u) [CommRing K] (a : K) (d : ℕ) : Type u :=
  { φ : CoordRing K a d →ₐ[K] K // φ (gen1 K a d) ≠ 0 ∨ φ (gen5 K a d) ≠ 0 }

noncomputable instance instTopologicalSpaceChar (K : Type u) [CommRing K] [TopologicalSpace K]
    (a : K) (d : ℕ) : TopologicalSpace (Char K a d) :=
  TopologicalSpace.induced (fun φ : Char K a d ↦ (φ.1 : CoordRing K a d → K)) Pi.topologicalSpace

/-- Extensionality on `PuncturedLineBundle.Char K a d` by evaluating at the eight generators. -/
theorem char_ext {K : Type u} [CommRing K] {a : K} {d : ℕ} {φ ψ : Char K a d}
    (h : ∀ i : Fin 8, φ.1 (gen K a d i) = ψ.1 (gen K a d i)) : φ = ψ := by
  apply Subtype.ext
  ext ⟨r, hr⟩
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨i, rfl⟩; exact h i
  · intro c
    change φ.1 (algebraMap K (CoordRing K a d) c) = ψ.1 (algebraMap K (CoordRing K a d) c)
    rw [AlgHom.commutes, AlgHom.commutes]
  · intro x y hx hy ihx ihy
    change φ.1 (⟨x, hx⟩ + ⟨y, hy⟩) = ψ.1 (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  · intro x y hx hy ihx ihy
    change φ.1 (⟨x, hx⟩ * ⟨y, hy⟩) = ψ.1 (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

/-- Continuity into `PuncturedLineBundle.Char K a d` is equivalent to continuity of the eight
generator coordinates. -/
theorem continuous_to_char_iff {K : Type u} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] {a : K} {d : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : Y → Char K a d) :
    Continuous f ↔ ∀ i : Fin 8, Continuous (fun y ↦ (f y).1 (gen K a d i)) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  refine ⟨fun h i ↦ h (gen K a d i), fun h ⟨r, hr⟩ ↦ ?_⟩
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨i, rfl⟩; exact h i
  · intro c
    have hconst : (fun y ↦ (f y).1 (algebraMap K (CoordRing K a d) c)) = fun _ ↦ c := by
      funext y; exact AlgHom.commutes (f y).1 c
    exact hconst ▸ continuous_const
  · intro r₁ r₂ h₁ h₂ ih₁ ih₂
    have hadd : (fun y ↦ (f y).1 (⟨r₁, h₁⟩ + ⟨r₂, h₂⟩)) =
        fun y ↦ (f y).1 ⟨r₁, h₁⟩ + (f y).1 ⟨r₂, h₂⟩ := by
      funext y; exact map_add (f y).1 _ _
    exact hadd ▸ ih₁.add ih₂
  · intro r₁ r₂ h₁ h₂ ih₁ ih₂
    have hmul : (fun y ↦ (f y).1 (⟨r₁, h₁⟩ * ⟨r₂, h₂⟩)) =
        fun y ↦ (f y).1 ⟨r₁, h₁⟩ * (f y).1 ⟨r₂, h₂⟩ := by
      funext y; exact map_mul (f y).1 _ _
    exact hmul ▸ ih₁.mul ih₂

/-- Continuity of evaluating a `PuncturedLineBundle.Char K a d` at any element of
`CoordRing K a d`. -/
theorem continuous_char_eval {K : Type u} [CommRing K] [TopologicalSpace K]
    (a : K) (d : ℕ) (r : CoordRing K a d) :
    Continuous (fun φ : Char K a d ↦ φ.1 r) :=
  (continuous_apply r).comp continuous_induced_dom

private lemma mem_bundleOpen_iff {K : Type u} [Field K] (a : K) (d : ℕ)
    (φ : CoordRing K a d →ₐ[K] K) :
    (Spec.analytificationEquivAlgHom.symm φ : (ambient K a d).Analytification K).toScheme ∈
      bundleOpen K a d ↔ φ (gen1 K a d) ≠ 0 ∨ φ (gen5 K a d) ≠ 0 := by
  let p : PrimeSpectrum (CoordRing K a d) :=
    (Spec.analytificationEquivAlgHom.symm φ : (ambient K a d).Analytification K).toScheme
  have hker : p.asIdeal = RingHom.ker φ.toRingHom :=
    Spec.asIdeal_toScheme_analytificationEquivAlgHom_symm φ
  have hmem : ∀ r : CoordRing K a d, p ∈ PrimeSpectrum.basicOpen r ↔ φ r ≠ 0 := by
    intro r
    rw [PrimeSpectrum.mem_basicOpen, hker, RingHom.mem_ker]
    rfl
  change p ∈ PrimeSpectrum.basicOpen (gen1 K a d) ∨ p ∈ PrimeSpectrum.basicOpen (gen5 K a d) ↔ _
  rw [hmem, hmem]

/-- Canonical homeomorphism
`(PuncturedLineBundle.scheme K a d).Analytification K ≃ₜ PuncturedLineBundle.Char K a d`. -/
noncomputable def analytificationHomeomorph (K : Type u) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] (a : K) (d : ℕ) :
    (scheme K a d).Analytification K ≃ₜ Char K a d := by
  let j := (bundleOpen K a d).ι
  have hjEmb : Topology.IsOpenEmbedding (j.analytificationMap (K := K)) :=
    j.isOpenEmbedding_analytificationMap
  have hSpecEmb : Topology.IsEmbedding
      (fun p : (ambient K a d).Analytification K ↦
        (Spec.analytificationEquivAlgHom p : CoordRing K a d → K)) :=
    Spec.isEmbedding_analytificationEquivAlgHom
  have hmem : ∀ p : (scheme K a d).Analytification K,
      let φ := Spec.analytificationEquivAlgHom (j.analytificationMap p)
      φ (gen1 K a d) ≠ 0 ∨ φ (gen5 K a d) ≠ 0 := by
    intro p
    have hrange : j.analytificationMap p ∈ Set.range (j.analytificationMap (K := K)) := ⟨p, rfl⟩
    rw [j.range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq,
      Scheme.Opens.opensRange_ι] at hrange
    have hsymm : Spec.analytificationEquivAlgHom.symm
        (Spec.analytificationEquivAlgHom (j.analytificationMap p)) = j.analytificationMap p :=
      Spec.analytificationEquivAlgHom.symm_apply_apply _
    rw [← mem_bundleOpen_iff a d, hsymm]
    exact hrange
  let toFun : (scheme K a d).Analytification K → Char K a d :=
    fun p ↦ ⟨Spec.analytificationEquivAlgHom (j.analytificationMap p), hmem p⟩
  have hEmb : Topology.IsEmbedding toFun := by
    have hcomp : Topology.IsEmbedding
        ((fun φ : Char K a d ↦ (φ.1 : CoordRing K a d → K)) ∘ toFun) :=
      hSpecEmb.comp hjEmb.isEmbedding
    have hcont : Continuous toFun := continuous_induced_rng.mpr hcomp.continuous
    exact Topology.IsEmbedding.of_comp hcont continuous_induced_dom hcomp
  have hSurj : Function.Surjective toFun := by
    intro ⟨φ, hφ⟩
    let q : (ambient K a d).Analytification K := Spec.analytificationEquivAlgHom.symm φ
    have hq : q ∈ Set.range (j.analytificationMap (K := K)) := by
      rw [j.range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq,
        Scheme.Opens.opensRange_ι]
      exact (mem_bundleOpen_iff a d φ).mpr hφ
    obtain ⟨p, hp⟩ := hq
    refine ⟨p, Subtype.ext ?_⟩
    change Spec.analytificationEquivAlgHom (j.analytificationMap p) = φ
    rw [hp, Spec.analytificationEquivAlgHom.apply_symm_apply]
  exact hEmb.toHomeomorphOfSurjective hSurj

/-- Construct a character in `PuncturedLineBundle.Char K a d` from chart 0 coordinates `(x, y, α)`
with `y² = x³ - a x` and `α ≠ 0`. -/
noncomputable def mkChar0 (K : Type u) [CommRing K] (a : K) (d : ℕ)
    (x y α : K) (hxy : y ^ 2 = x ^ 3 - a * x) (hα : α ≠ 0) : Char K a d := by
  let evCurve : WeierstrassChartRing0 K a →ₐ[K] K :=
    liftWeierstrassChart0AlgHom a x y (by simpa using hxy)
  let evPoly : Polynomial (WeierstrassChartRing0 K a) →ₐ[K] K :=
    Polynomial.eval₂AlgHom evCurve α (fun _ ↦ Commute.all _ _)
  let φ : CoordRing K a d →ₐ[K] K := evPoly.comp (CoordRing K a d).val
  refine ⟨φ, Or.inl ?_⟩
  change Polynomial.eval₂ evCurve.toRingHom α X ≠ 0
  rw [eval₂_X]
  exact hα

private lemma mkChar0_eval {K : Type u} [CommRing K] (a : K) (d : ℕ)
    (x y α : K) (hxy : y ^ 2 = x ^ 3 - a * x) (hα : α ≠ 0) (i : Fin 8) :
    (mkChar0 K a d x y α hxy hα).1 (gen K a d i) =
      match i with
      | 0 => α
      | 1 => α ^ 2 * x
      | 2 => α ^ 3 * y
      | 3 => α ^ 2 * x ^ d
      | 4 => α ^ 3 * y ^ d
      | 5 => α ^ 4 * (x ^ 2 - a) ^ d
      | 6 => α ^ 3 * (y ^ (d - 1) * x)
      | 7 => α ^ 3 * y ^ (d - 1) := by
  dsimp only [mkChar0, gen]
  change Polynomial.eval₂ (liftWeierstrassChart0AlgHom a x y (by simpa using hxy)).toRingHom α
    (genRaw K a d i) = _
  fin_cases i <;>
    simp [genRaw, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, AlgHom.commutes] <;> ring

@[simp] theorem mkChar0_gen1 {K : Type u} [CommRing K] (a : K) (d : ℕ)
    (x y α : K) (hxy : y ^ 2 = x ^ 3 - a * x) (hα : α ≠ 0) :
    (mkChar0 K a d x y α hxy hα).1 (gen1 K a d) = α :=
  mkChar0_eval a d x y α hxy hα 0

@[simp] theorem mkChar0_gen2 {K : Type u} [CommRing K] (a : K) (d : ℕ)
    (x y α : K) (hxy : y ^ 2 = x ^ 3 - a * x) (hα : α ≠ 0) :
    (mkChar0 K a d x y α hxy hα).1 (gen2 K a d) = α ^ 2 * x :=
  mkChar0_eval a d x y α hxy hα 1

@[simp] theorem mkChar0_gen3 {K : Type u} [CommRing K] (a : K) (d : ℕ)
    (x y α : K) (hxy : y ^ 2 = x ^ 3 - a * x) (hα : α ≠ 0) :
    (mkChar0 K a d x y α hxy hα).1 (gen3 K a d) = α ^ 3 * y :=
  mkChar0_eval a d x y α hxy hα 2

@[simp] theorem mkChar0_gen4 {K : Type u} [CommRing K] (a : K) (d : ℕ)
    (x y α : K) (hxy : y ^ 2 = x ^ 3 - a * x) (hα : α ≠ 0) :
    (mkChar0 K a d x y α hxy hα).1 (gen4 K a d) = α ^ 2 * x ^ d :=
  mkChar0_eval a d x y α hxy hα 3

@[simp] theorem mkChar0_gen5 {K : Type u} [CommRing K] (a : K) (d : ℕ)
    (x y α : K) (hxy : y ^ 2 = x ^ 3 - a * x) (hα : α ≠ 0) :
    (mkChar0 K a d x y α hxy hα).1 (gen5 K a d) = α ^ 3 * y ^ d :=
  mkChar0_eval a d x y α hxy hα 4

@[simp] theorem mkChar0_gen6 {K : Type u} [CommRing K] (a : K) (d : ℕ)
    (x y α : K) (hxy : y ^ 2 = x ^ 3 - a * x) (hα : α ≠ 0) :
    (mkChar0 K a d x y α hxy hα).1 (gen6 K a d) = α ^ 4 * (x ^ 2 - a) ^ d :=
  mkChar0_eval a d x y α hxy hα 5

@[simp] theorem mkChar0_gen7 {K : Type u} [CommRing K] (a : K) (d : ℕ)
    (x y α : K) (hxy : y ^ 2 = x ^ 3 - a * x) (hα : α ≠ 0) :
    (mkChar0 K a d x y α hxy hα).1 (gen7 K a d) = α ^ 3 * (y ^ (d - 1) * x) :=
  mkChar0_eval a d x y α hxy hα 6

@[simp] theorem mkChar0_gen8 {K : Type u} [CommRing K] (a : K) (d : ℕ)
    (x y α : K) (hxy : y ^ 2 = x ^ 3 - a * x) (hα : α ≠ 0) :
    (mkChar0 K a d x y α hxy hα).1 (gen8 K a d) = α ^ 3 * y ^ (d - 1) :=
  mkChar0_eval a d x y α hxy hα 7

/-- Construct a character in `PuncturedLineBundle.Char K a d` from chart 1 coordinates `(u, w, β)`
with `u³ = w + a u w²` and `β ≠ 0`. -/
noncomputable def mkChar1 (K : Type u) [Field K] (a : K) (d : ℕ) (hd : 0 < d)
    (u w β : K) (huw : u ^ 3 = w + a * u * w ^ 2) (hβ : β ≠ 0) : Char K a d := by
  let evCurve1 : WeierstrassChartRing1 K a →ₐ[K] K :=
    liftWeierstrassChart1AlgHom a u w (by simpa using huw)
  let evLaurent1 : LaurentPolynomial (WeierstrassChartRing1 K a) →ₐ[K] K :=
    laurentLiftAlgHom evCurve1 (Units.mk0 β hβ)
  let φ : CoordRing K a d →ₐ[K] K :=
    evLaurent1.comp ((toChart1AlgEquiv K a d hd).toAlgHom.comp
      ((Algebra.ofId (CoordRing K a d) (Localization.Away (gen5 K a d))).restrictScalars K))
  have hs_val : evCurve1 (weierstrassChart1Unit K a) = 1 + a * u * w := by
    rw [weierstrassChart1Unit_eq, map_add, map_one, map_mul, map_mul, AlgHom.commutes]
    simp [evCurve1]
  have hs_ne : 1 + a * u * w ≠ 0 := by
    have hunit : IsUnit (evCurve1 (weierstrassChart1Unit K a)) :=
      (isUnit_weierstrassChart1Unit K a).map evCurve1
    rw [hs_val] at hunit
    exact hunit.ne_zero
  refine ⟨φ, Or.inr ?_⟩
  have h5 : φ (gen5 K a d) = β ^ 3 * (1 + a * u * w) ^ d := by
    change evLaurent1 (toChart1AlgEquiv K a d hd (algebraMap _ _ (gen K a d 4))) = _
    rw [toChart1AlgEquiv_gen K a d hd 4]
    simp only [chart1Img, map_mul, map_pow, evLaurent1, laurentLiftAlgHom_T, laurentLiftAlgHom_C,
      hs_val, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_mk0]
  rw [h5]
  exact mul_ne_zero (pow_ne_zero 3 hβ) (pow_ne_zero d hs_ne)

private lemma mkChar1_eval {K : Type u} [Field K] (a : K) (d : ℕ) (hd : 0 < d)
    (u w β : K) (huw : u ^ 3 = w + a * u * w ^ 2) (hβ : β ≠ 0) (i : Fin 8) :
    let s := 1 + a * u * w
    (mkChar1 K a d hd u w β huw hβ).1 (gen K a d i) =
      match i with
      | 0 => β * u ^ d
      | 1 => β ^ 2 * (u ^ (2 * d - 2) * s)
      | 2 => β ^ 3 * (u ^ (3 * d - 3) * s)
      | 3 => β ^ 2 * s ^ d
      | 4 => β ^ 3 * s ^ d
      | 5 => β ^ 4 * s ^ d
      | 6 => β ^ 3 * (u * s ^ d)
      | 7 => β ^ 3 * (w * s ^ d) := by
  dsimp only [mkChar1]
  change laurentLiftAlgHom (liftWeierstrassChart1AlgHom a u w (by simpa using huw))
      (Units.mk0 β hβ)
      (toChart1AlgEquiv K a d hd (algebraMap _ _ (gen K a d i))) = _
  rw [toChart1AlgEquiv_gen K a d hd i]
  have hs : liftWeierstrassChart1AlgHom a u w (by simpa using huw)
      (weierstrassChart1Unit K a) = 1 + a * u * w := by
    rw [weierstrassChart1Unit_eq, map_add, map_one, map_mul, map_mul, AlgHom.commutes]
    simp
  fin_cases i <;>
    (simp [chart1Img, laurentLiftAlgHom_T, laurentLiftAlgHom_C, hs]; ring)

@[simp] theorem mkChar1_gen1 {K : Type u} [Field K] (a : K) (d : ℕ) (hd : 0 < d)
    (u w β : K) (huw : u ^ 3 = w + a * u * w ^ 2) (hβ : β ≠ 0) :
    (mkChar1 K a d hd u w β huw hβ).1 (gen1 K a d) = β * u ^ d :=
  mkChar1_eval a d hd u w β huw hβ 0

@[simp] theorem mkChar1_gen2 {K : Type u} [Field K] (a : K) (d : ℕ) (hd : 0 < d)
    (u w β : K) (huw : u ^ 3 = w + a * u * w ^ 2) (hβ : β ≠ 0) :
    (mkChar1 K a d hd u w β huw hβ).1 (gen2 K a d) = β ^ 2 * (u ^ (2 * d - 2) * (1 + a * u * w)) :=
  mkChar1_eval a d hd u w β huw hβ 1

@[simp] theorem mkChar1_gen3 {K : Type u} [Field K] (a : K) (d : ℕ) (hd : 0 < d)
    (u w β : K) (huw : u ^ 3 = w + a * u * w ^ 2) (hβ : β ≠ 0) :
    (mkChar1 K a d hd u w β huw hβ).1 (gen3 K a d) = β ^ 3 * (u ^ (3 * d - 3) * (1 + a * u * w)) :=
  mkChar1_eval a d hd u w β huw hβ 2

@[simp] theorem mkChar1_gen4 {K : Type u} [Field K] (a : K) (d : ℕ) (hd : 0 < d)
    (u w β : K) (huw : u ^ 3 = w + a * u * w ^ 2) (hβ : β ≠ 0) :
    (mkChar1 K a d hd u w β huw hβ).1 (gen4 K a d) = β ^ 2 * (1 + a * u * w) ^ d :=
  mkChar1_eval a d hd u w β huw hβ 3

@[simp] theorem mkChar1_gen5 {K : Type u} [Field K] (a : K) (d : ℕ) (hd : 0 < d)
    (u w β : K) (huw : u ^ 3 = w + a * u * w ^ 2) (hβ : β ≠ 0) :
    (mkChar1 K a d hd u w β huw hβ).1 (gen5 K a d) = β ^ 3 * (1 + a * u * w) ^ d :=
  mkChar1_eval a d hd u w β huw hβ 4

@[simp] theorem mkChar1_gen6 {K : Type u} [Field K] (a : K) (d : ℕ) (hd : 0 < d)
    (u w β : K) (huw : u ^ 3 = w + a * u * w ^ 2) (hβ : β ≠ 0) :
    (mkChar1 K a d hd u w β huw hβ).1 (gen6 K a d) = β ^ 4 * (1 + a * u * w) ^ d :=
  mkChar1_eval a d hd u w β huw hβ 5

@[simp] theorem mkChar1_gen7 {K : Type u} [Field K] (a : K) (d : ℕ) (hd : 0 < d)
    (u w β : K) (huw : u ^ 3 = w + a * u * w ^ 2) (hβ : β ≠ 0) :
    (mkChar1 K a d hd u w β huw hβ).1 (gen7 K a d) = β ^ 3 * (u * (1 + a * u * w) ^ d) :=
  mkChar1_eval a d hd u w β huw hβ 6

@[simp] theorem mkChar1_gen8 {K : Type u} [Field K] (a : K) (d : ℕ) (hd : 0 < d)
    (u w β : K) (huw : u ^ 3 = w + a * u * w ^ 2) (hβ : β ≠ 0) :
    (mkChar1 K a d hd u w β huw hβ).1 (gen8 K a d) = β ^ 3 * (w * (1 + a * u * w) ^ d) :=
  mkChar1_eval a d hd u w β huw hβ 7

/-- Overlap transition formula between chart 0 and chart 1: when `x = u / w`, `y = 1 / w`, and
`α = β u^d` (with `w ≠ 0`, `β ≠ 0`), both chart constructors define the same character. -/
theorem mkChar0_eq_mkChar1 {K : Type u} [Field K] (a : K) (d : ℕ) (hd : 0 < d)
    {x y α u w β : K} (hxy : y ^ 2 = x ^ 3 - a * x) (hα : α ≠ 0)
    (huw : u ^ 3 = w + a * u * w ^ 2) (hβ : β ≠ 0)
    (hw : w ≠ 0) (hx : x = u / w) (hy : y = 1 / w) (hαβ : α = β * u ^ d) :
    mkChar0 K a d x y α hxy hα = mkChar1 K a d hd u w β huw hβ := by
  have hs : u ^ 3 / w = 1 + a * u * w := by rw [huw]; field_simp
  have hx2 : u ^ 4 * (x ^ 2 - a) = 1 + a * u * w := by
    rw [hx]
    have hmul : w ^ 2 * (u ^ 4 * ((u / w) ^ 2 - a)) = w ^ 2 * (1 + a * u * w) := by
      field_simp
      linear_combination (u ^ 3 + w) * huw
    exact mul_left_cancel₀ (pow_ne_zero 2 hw) hmul
  apply char_ext
  intro i
  rw [mkChar0_eval, mkChar1_eval]
  fin_cases i <;> dsimp only
  · exact hαβ
  · rw [hαβ, hx, ← hs]
    have h2d : 2 * d = (2 * d - 2) + 2 := by omega
    rw [mul_pow, ← pow_mul, mul_comm d 2]
    nth_rw 1 [h2d]
    rw [pow_add]; field_simp
  · rw [hαβ, hy, ← hs]
    have h3d : 3 * d = (3 * d - 3) + 3 := by omega
    rw [mul_pow, ← pow_mul, mul_comm d 3]
    nth_rw 1 [h3d]
    rw [pow_add]; field_simp
  · rw [hαβ, hx, ← hs]
    rw [mul_pow, ← pow_mul, mul_comm d 2, div_pow, div_pow, ← pow_mul]
    have : 2 * d + d = 3 * d := by omega
    field_simp; rw [← pow_add, this]
  · rw [hαβ, hy, ← hs]
    rw [mul_pow, ← pow_mul, mul_comm d 3, div_pow, div_pow, one_pow, ← pow_mul]; field_simp
  · rw [hαβ, ← hx2]
    rw [mul_pow, ← pow_mul, mul_comm d 4, mul_pow, ← pow_mul]; ring
  · rw [hαβ, hx, hy, ← hs]
    have hd1 : d - 1 + 1 = d := by omega
    rw [mul_pow, ← pow_mul, mul_comm d 3, div_pow, div_pow, one_pow, ← pow_mul]
    field_simp
    have hw_pow : w ^ (d - 1) * w = w ^ d := by rw [← pow_succ, hd1]
    linear_combination -(u ^ (3 * d) * u) * hw_pow
  · rw [hαβ, hy, ← hs]
    have hd1 : d - 1 + 1 = d := by omega
    rw [mul_pow, ← pow_mul, mul_comm d 3, div_pow, div_pow, one_pow, ← pow_mul]
    have hw_pow : w ^ (d - 1) * w = w ^ d := by rw [← pow_succ, hd1]
    field_simp
    linear_combination -(u ^ (3 * d)) * hw_pow

/-- Recovery of chart 0 coordinates from any `φ : PuncturedLineBundle.Char K a d` with
`φ(g₁) ≠ 0`. -/
theorem char_eq_mkChar0 {K : Type u} [Field K] (a : K) (d : ℕ) (φ : Char K a d)
    (h1 : φ.1 (gen1 K a d) ≠ 0) :
    let α := φ.1 (gen1 K a d)
    let x := φ.1 (gen2 K a d) / α ^ 2
    let y := φ.1 (gen3 K a d) / α ^ 3
    ∃ hxy : y ^ 2 = x ^ 3 - a * x, φ = mkChar0 K a d x y α hxy h1 := by
  intro α x y
  have h1_unit : IsUnit (φ.1 (gen1 K a d)) := h1.isUnit
  let ψLoc : Localization.Away (gen1 K a d) →ₐ[K] K :=
    (IsLocalization.Away.liftAlgHom (S := Localization.Away (gen1 K a d)) (gen1 K a d)
      (f := φ.1) h1_unit).restrictScalars K
  let ψ : LaurentPolynomial (WeierstrassChartRing0 K a) →ₐ[K] K :=
    ψLoc.comp (toChart0AlgEquiv K a d).symm.toAlgHom
  have hψ_alg (r : CoordRing K a d) : ψ (Polynomial.toLaurent r.1) = φ.1 r := by
    rw [← toChart0AlgEquiv_algebraMap K a d r]
    change ψLoc ((toChart0AlgEquiv K a d).symm ((toChart0AlgEquiv K a d) (algebraMap _ _ r))) = _
    rw [(toChart0AlgEquiv K a d).symm_apply_apply]
    simp [ψLoc]
  have hψ_T1 : ψ (LaurentPolynomial.T 1) = α := by
    have h := hψ_alg (gen1 K a d)
    change ψ (Polynomial.toLaurent (X : Polynomial (WeierstrassChartRing0 K a))) = α at h
    rwa [Polynomial.toLaurent_X] at h
  have hψ_Tn (n : ℕ) : ψ (LaurentPolynomial.T (n : ℤ)) = α ^ n := by
    rw [show (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial (WeierstrassChartRing0 K a)) =
      LaurentPolynomial.T 1 ^ n by rw [LaurentPolynomial.T_pow, mul_one], map_pow, hψ_T1]
  have hψ_T2 : ψ (LaurentPolynomial.T 2) = α ^ 2 := by simpa using hψ_Tn 2
  have hψ_T3 : ψ (LaurentPolynomial.T 3) = α ^ 3 := by simpa using hψ_Tn 3
  have hψ_Cx0 : ψ (LaurentPolynomial.C (weierstrassChart0X K a)) = x := by
    have h := hψ_alg (gen2 K a d)
    change ψ (Polynomial.toLaurent (X ^ 2 * C (weierstrassChart0X K a))) = φ.1 (gen2 K a d) at h
    rw [map_mul, map_pow, Polynomial.toLaurent_X, Polynomial.toLaurent_C, LaurentPolynomial.T_pow,
      mul_one, map_mul] at h
    change ψ (LaurentPolynomial.T 2) * ψ (LaurentPolynomial.C (weierstrassChart0X K a)) =
      φ.1 (gen2 K a d) at h
    rw [hψ_T2] at h
    rw [eq_div_iff (pow_ne_zero 2 h1)]
    linear_combination h
  have hψ_Cy0 : ψ (LaurentPolynomial.C (weierstrassChart0Y K a)) = y := by
    have h := hψ_alg (gen3 K a d)
    change ψ (Polynomial.toLaurent (X ^ 3 * C (weierstrassChart0Y K a))) = φ.1 (gen3 K a d) at h
    rw [map_mul, map_pow, Polynomial.toLaurent_X, Polynomial.toLaurent_C, LaurentPolynomial.T_pow,
      mul_one, map_mul] at h
    change ψ (LaurentPolynomial.T 3) * ψ (LaurentPolynomial.C (weierstrassChart0Y K a)) =
      φ.1 (gen3 K a d) at h
    rw [hψ_T3] at h
    rw [eq_div_iff (pow_ne_zero 3 h1)]
    linear_combination h
  have hxy : y ^ 2 = x ^ 3 - a * x := by
    rw [← hψ_Cx0, ← hψ_Cy0]
    have hsq := congrArg (fun r : WeierstrassChartRing0 K a ↦ ψ (LaurentPolynomial.C r))
      (weierstrassChart0Y_sq K a)
    have halg : ψ (LaurentPolynomial.C (algebraMap K (WeierstrassChartRing0 K a) a)) = a :=
      AlgHom.commutes ψ a
    simpa [map_sub, map_pow, map_mul, halg] using hsq
  refine ⟨hxy, ?_⟩
  apply char_ext
  intro i
  rw [← hψ_alg (gen K a d i), mkChar0_eval]
  dsimp only [gen]
  fin_cases i
  · change ψ (Polynomial.toLaurent (X : Polynomial (WeierstrassChartRing0 K a))) = α
    rw [Polynomial.toLaurent_X, hψ_T1]
  · change ψ (Polynomial.toLaurent (X ^ 2 * C (weierstrassChart0X K a))) = α ^ 2 * x
    simp only [map_mul, map_pow, Polynomial.toLaurent_X, Polynomial.toLaurent_C, hψ_T1, hψ_Cx0]
  · change ψ (Polynomial.toLaurent (X ^ 3 * C (weierstrassChart0Y K a))) = α ^ 3 * y
    simp only [map_mul, map_pow, Polynomial.toLaurent_X, Polynomial.toLaurent_C, hψ_T1, hψ_Cy0]
  · change ψ (Polynomial.toLaurent (X ^ 2 * C (weierstrassChart0X K a ^ d))) = α ^ 2 * x ^ d
    simp only [map_mul, map_pow, Polynomial.toLaurent_X, Polynomial.toLaurent_C, hψ_T1, hψ_Cx0]
  · change ψ (Polynomial.toLaurent (X ^ 3 * C (weierstrassChart0Y K a ^ d))) = α ^ 3 * y ^ d
    simp only [map_mul, map_pow, Polynomial.toLaurent_X, Polynomial.toLaurent_C, hψ_T1, hψ_Cy0]
  · change ψ (Polynomial.toLaurent
        (X ^ 4 * C ((weierstrassChart0X K a ^ 2 - algebraMap K _ a) ^ d))) =
      α ^ 4 * (x ^ 2 - a) ^ d
    have halg : ψ (LaurentPolynomial.C (algebraMap K (WeierstrassChartRing0 K a) a)) = a :=
      AlgHom.commutes ψ a
    simp only [map_mul, map_pow, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, hψ_T1,
      hψ_Cx0]
    rw [halg]
  · change ψ (Polynomial.toLaurent
        (X ^ 3 * C (weierstrassChart0Y K a ^ (d - 1) * weierstrassChart0X K a))) =
      α ^ 3 * (y ^ (d - 1) * x)
    simp only [map_mul, map_pow, Polynomial.toLaurent_X, Polynomial.toLaurent_C, hψ_T1, hψ_Cx0,
      hψ_Cy0]
  · change ψ (Polynomial.toLaurent (X ^ 3 * C (weierstrassChart0Y K a ^ (d - 1)))) =
      α ^ 3 * y ^ (d - 1)
    simp only [map_mul, map_pow, Polynomial.toLaurent_X, Polynomial.toLaurent_C, hψ_T1, hψ_Cy0]

/-- Recovery of chart 1 coordinates from any `φ : PuncturedLineBundle.Char K a d` with
`φ(g₅) ≠ 0`. -/
theorem char_eq_mkChar1 {K : Type u} [Field K] (a : K) (d : ℕ) (hd : 0 < d) (φ : Char K a d)
    (h5 : φ.1 (gen5 K a d) ≠ 0) :
    let u := φ.1 (gen7 K a d) / φ.1 (gen5 K a d)
    let w := φ.1 (gen8 K a d) / φ.1 (gen5 K a d)
    let β := φ.1 (gen6 K a d) / φ.1 (gen5 K a d)
    ∃ (huw : u ^ 3 = w + a * u * w ^ 2) (hβ : β ≠ 0), φ = mkChar1 K a d hd u w β huw hβ := by
  intro u w β
  have h5_unit : IsUnit (φ.1 (gen5 K a d)) := h5.isUnit
  let ψLoc : Localization.Away (gen5 K a d) →ₐ[K] K :=
    (IsLocalization.Away.liftAlgHom (S := Localization.Away (gen5 K a d)) (gen5 K a d)
      (f := φ.1) h5_unit).restrictScalars K
  let ψ : LaurentPolynomial (WeierstrassChartRing1 K a) →ₐ[K] K :=
    ψLoc.comp (toChart1AlgEquiv K a d hd).symm.toAlgHom
  have hψ_gen (i : Fin 8) : ψ (chart1Img K a d i) = φ.1 (gen K a d i) := by
    rw [← toChart1AlgEquiv_gen K a d hd i]
    change ψLoc ((toChart1AlgEquiv K a d hd).symm
      ((toChart1AlgEquiv K a d hd) (algebraMap _ _ _))) = _
    rw [(toChart1AlgEquiv K a d hd).symm_apply_apply]
    simp [ψLoc]
  have hψ_T1_ne : ψ (LaurentPolynomial.T 1) ≠ 0 := by
    intro h0
    have h1 := congrArg (· * ψ (LaurentPolynomial.T (-1))) h0
    rw [zero_mul, ← map_mul, ← LaurentPolynomial.T_add] at h1
    simp at h1
  have hψ_g5 : ψ (LaurentPolynomial.T 3) * ψ (LaurentPolynomial.C (weierstrassChart1Unit K a)) ^ d =
      φ.1 (gen5 K a d) := by
    have h := hψ_gen 4
    simp only [chart1Img, map_mul, map_pow] at h
    exact h
  have hψ_Cu1 : ψ (LaurentPolynomial.C (weierstrassChart1U K a)) = u := by
    have h7 := hψ_gen 6
    simp only [chart1Img, map_mul, map_pow] at h7
    rw [eq_div_iff h5, ← hψ_g5]
    linear_combination h7
  have hψ_Cw1 : ψ (LaurentPolynomial.C (weierstrassChart1W K a)) = w := by
    have h8 := hψ_gen 7
    simp only [chart1Img, map_mul, map_pow] at h8
    rw [eq_div_iff h5, ← hψ_g5]
    linear_combination h8
  have hψ_T1 : ψ (LaurentPolynomial.T 1) = β := by
    have h6 := hψ_gen 5
    simp only [chart1Img, map_mul, map_pow] at h6
    have hT4 : ψ (LaurentPolynomial.T 4) =
        ψ (LaurentPolynomial.T 1) * ψ (LaurentPolynomial.T 3) := by
      rw [← map_mul, ← LaurentPolynomial.T_add]; rfl
    rw [hT4] at h6
    rw [eq_div_iff h5, ← hψ_g5]
    linear_combination h6
  have hβ : β ≠ 0 := hψ_T1 ▸ hψ_T1_ne
  have huw : u ^ 3 = w + a * u * w ^ 2 := by
    rw [← hψ_Cu1, ← hψ_Cw1]
    have hcube := congrArg (fun r : WeierstrassChartRing1 K a ↦ ψ (LaurentPolynomial.C r))
      (weierstrassChart1U_cube K a)
    have halg : ψ (LaurentPolynomial.C (algebraMap K (WeierstrassChartRing1 K a) a)) = a :=
      AlgHom.commutes ψ a
    simpa [map_add, map_pow, map_mul, halg] using hcube
  refine ⟨huw, hβ, ?_⟩
  have hψ_Cs1 : ψ (LaurentPolynomial.C (weierstrassChart1Unit K a)) = 1 + a * u * w := by
    have halg : ψ (LaurentPolynomial.C (algebraMap K (WeierstrassChartRing1 K a) a)) = a :=
      AlgHom.commutes ψ a
    rw [weierstrassChart1Unit_eq]
    simp only [map_add, map_one, map_mul]
    rw [halg, hψ_Cu1, hψ_Cw1]
  have hψ_Tn (n : ℕ) : ψ (LaurentPolynomial.T (n : ℤ)) = β ^ n := by
    rw [show (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial (WeierstrassChartRing1 K a)) =
      LaurentPolynomial.T 1 ^ n by rw [LaurentPolynomial.T_pow, mul_one], map_pow, hψ_T1]
  have hT2 : ψ (LaurentPolynomial.T 2) = β ^ 2 := by simpa using hψ_Tn 2
  have hT3 : ψ (LaurentPolynomial.T 3) = β ^ 3 := by simpa using hψ_Tn 3
  have hT4 : ψ (LaurentPolynomial.T 4) = β ^ 4 := by simpa using hψ_Tn 4
  apply char_ext
  intro i
  rw [← hψ_gen i, mkChar1_eval]
  fin_cases i
  · simp [chart1Img, hψ_T1, hψ_Cu1]; ring
  · simp [chart1Img, hT2, hψ_Cu1, hψ_Cs1]; ring
  · simp [chart1Img, hT3, hψ_Cu1, hψ_Cs1]; ring
  · simp [chart1Img, hT2, hψ_Cs1]; ring
  · simp [chart1Img, hT3, hψ_Cs1]; ring
  · simp [chart1Img, hT4, hψ_Cs1]; ring
  · simp [chart1Img, hT3, hψ_Cu1, hψ_Cs1]; ring
  · simp [chart1Img, hT3, hψ_Cw1, hψ_Cs1]; ring

/-- Non-vacuity witness over `ℚ`: for `a = 1` and `d = 1`, `scheme ℚ 1 1` is a smooth
quasi-projective variety over `ℚ` and `(0, 0, 1)` defines a rational character in `Char ℚ 1 1`. -/
example :
    (scheme ℚ 1 1).IsQuasiProjectiveVarietyOver ℚ ∧
      (scheme ℚ 1 1).IsSmoothVarietyOver ℚ ∧ Nonempty (Char ℚ 1 1) :=
  ⟨inferInstance,
    isSmoothVarietyOver ℚ (by norm_num) (by norm_num) one_ne_zero 1 one_pos,
    ⟨mkChar0 ℚ 1 1 0 0 1 (by norm_num) one_ne_zero⟩⟩

end BundleAnalytification

end PaperLib.AlgebraicGeometry.HodgeStructure.PuncturedLineBundle
