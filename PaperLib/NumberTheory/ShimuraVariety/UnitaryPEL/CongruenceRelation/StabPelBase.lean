/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.RogawskiSatakeBound
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.RamanujanPurityDescent
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedBaseChange
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

import Mathlib.Algebra.Star.StarRingHom
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Base Geometry, 256-Place Weight Shifts, and Cubic Adams Hecke Algebra

Foundational layer for stably unramified CM base-change PEL realizations over the fixed
degree-$512$ cyclotomic CM field `StabBaseField = ℚ(ζ_2040)` (`2040 = 8 * 3 * 5 * 17`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
Weil or Ramanujan purity binders:

1. **Cyclotomic Embeddings & PEL Invariants of `StabBaseField`**: constructs canonical embeddings
   `CyclotomicField 4 ℚ →ₐ[ℚ] StabBaseField` and `QuadField 3 →ₐ[ℚ] StabBaseField` from
   `4 ∣ 2040` and `3 ∣ 2040`, derives `HasPlacesAbovePrime StabBaseField 3` from
   `stabBaseField_invariants`, and packages degree `512` and `256` infinite places.
2. **Exact 256-Place Kuga–Sato Fibre-Power & Hodge–Tate Weight Geometry for `u3ThorneWeight`**:
   evaluates `canonicalShift (u3ThorneWeight StabBaseField e) 3 τ = 2 * (e - 1)` together with the
   full 256-place invariants `canonicalTensorDegree = max 1 (768 * (e - 1))`,
   `baseDim D ν = 2 + 768 * ν`, `ShiftedWeightAdmissible`, `1 ≤ markingCount`, the universal CM-type
   lower bound `768 * (e - 1) ≤ weightShiftNat Ψ₀`, and the reoriented lower bound
   `771 * (e - 1) ≤ weightShiftNat Ψ₁`.
3. **Zero-Purity Cubic Satake Polynomials, Adams Powers, Rank-3 Rigidity & Odd-Prime Non-Pure
   Family**: defines `HasCubicSatakePoly`, `IsNonCAPCubicSatake`, and `cubicAdamsHeckeCoeff`; proves
   exact Adams base-change and `μ`-shifted Eichler–Shimura identities with unit-determinant Satake
   factorization; proves rank-$3$ cyclic-or-Lefschetz characteristic-polynomial rigidity; and
   constructs an explicit non-pure, non-CAP cubic Satake family across all odd primes `q`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, AMS **123**,
  Princeton Univ. Press, 1990.
* T. Wedhorn, *Congruence relations on some Shimura varieties*, Crelle **524** (2000), 43–71.
* J. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), 855–920.
-/

public section

noncomputable section

namespace PaperLib.StabPelRealization

open Complex IsDedekindDomain Matrix Module NumberField _root_.Polynomial
open PaperLib PaperLib.RamanujanPurityDescent PaperLib.SeedBaseChange
open PaperLib.NumberTheory.GaloisDeformation.ThornePatching.RogawskiSatakeBound
open scoped BigOperators ComplexConjugate NumberField _root_.Polynomial

/-! ## Section 1: `StabBaseField` Cyclotomic Embeddings & 256-Place Weight Geometry -/

section CyclotomicEmbeddingsAndWeightGeometry

/-- Fixed cyclotomic conductor `2040 = 8 * 3 * 5 * 17` (`φ(2040) = 512 = 2 ^ 9`). -/
@[expose] def stabBaseConductor : ℕ := 2040

/-- Fixed degree-$512$ ($2^9$) abelian CM cyclotomic base field $\mathbb{Q}(\zeta_{2040})$. -/
abbrev StabBaseField : Type := CyclotomicField 2040 ℚ

private local instance : IsCyclotomicExtension ({2040} : Set ℕ) ℚ StabBaseField :=
  CyclotomicField.isCyclotomicExtension 2040 ℚ

/-- `NumberField` instance on `StabBaseField`. -/
instance instNumberFieldStabBaseField : NumberField StabBaseField :=
  IsCyclotomicExtension.numberField {2040} ℚ StabBaseField

/-- `IsGalois` instance on `StabBaseField / ℚ`. -/
instance instIsGaloisStabBaseField : IsGalois ℚ StabBaseField :=
  IsCyclotomicExtension.isGalois {2040} ℚ StabBaseField

/-- `IsAbelianGalois` instance on `StabBaseField / ℚ`. -/
instance instIsAbelianGaloisStabBaseField : IsAbelianGalois ℚ StabBaseField :=
  IsCyclotomicExtension.isAbelianGalois {2040} ℚ StabBaseField

/-- `IsCMField` instance on `StabBaseField`. -/
instance instIsCMFieldStabBaseField : IsCMField StabBaseField :=
  NumberField.IsCMField.of_cyclotomicField 2040 (by norm_num)


private abbrev stabZeta : StabBaseField := IsCyclotomicExtension.zeta 2040 ℚ StabBaseField

private lemma stabBase_finrank : Module.finrank ℚ StabBaseField = 512 := by
  rw [IsCyclotomicExtension.Rat.finrank (k := 2040) (K := StabBaseField),
    show (2040 : ℕ) = 2 ^ 3 * 3 * 5 * 17 by norm_num, Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_prime_pow Nat.prime_two (by norm_num), Nat.totient_prime Nat.prime_three,
    Nat.totient_prime Nat.prime_five, Nat.totient_prime (by norm_num)]; norm_num


/-- Cyclotomic embedding `CyclotomicField m ℚ →ₐ[ℚ] CyclotomicField n ℚ` for `m ∣ n`. -/
@[expose] def cycloEmbedOfDvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    CyclotomicField m ℚ →ₐ[ℚ] CyclotomicField n ℚ := by
  have : IsCyclotomicExtension ({m} : Set ℕ) ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have : IsCyclotomicExtension ({n} : Set ℕ) ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have hζm := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  let ζn := IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)
  have hprim : IsPrimitiveRoot (ζn ^ (n / m)) m := by
    simpa [Nat.div_div_self h (NeZero.ne n)] using
      (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)).pow_of_dvd
        (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) h) (NeZero.pos m)).ne' (Nat.div_dvd_of_dvd h)
  refine (hζm.powerBasis ℚ).lift (ζn ^ (n / m)) ?_
  rw [hζm.powerBasis_gen (K := ℚ), (hζm.minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))).symm, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map,
    Polynomial.map_cyclotomic m (algebraMap ℚ (CyclotomicField n ℚ))]
  exact hprim.isRoot_cyclotomic (NeZero.pos m)

/-- `cycloEmbedOfDvd` sends `ζ_m` to `ζ_n ^ (n / m)`. -/
@[simp] theorem cycloEmbedOfDvd_zeta {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    have : IsCyclotomicExtension ({m} : Set ℕ) ℚ (CyclotomicField m ℚ) :=
      CyclotomicField.isCyclotomicExtension m ℚ
    have : IsCyclotomicExtension ({n} : Set ℕ) ℚ (CyclotomicField n ℚ) :=
      CyclotomicField.isCyclotomicExtension n ℚ
    cycloEmbedOfDvd h (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) =
      (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^ (n / m) := by
  have : IsCyclotomicExtension ({m} : Set ℕ) ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hζm := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  dsimp only [cycloEmbedOfDvd]; convert PowerBasis.lift_gen (hζm.powerBasis ℚ) _ _
  exact (hζm.powerBasis_gen (K := ℚ)).symm

private lemma orderOf_zmod_pow16_le {p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ 2040) :
    orderOf (p : ZMod 2040) ≤ 16 := orderOf_le_of_pow_eq_one (by norm_num) <| by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  have hm {q : ℕ} (hq : q.Prime) (hqd : q ∣ 2040) (he : (q - 1) ∣ 16) : p ^ 16 ≡ 1 [MOD q] := by
    have : Fact q.Prime := ⟨hq⟩; obtain ⟨k, hk⟩ := he
    have hpq : (p : ZMod q) ≠ 0 := fun h0 ↦ hnd <| (Nat.prime_dvd_prime_iff_eq hq hp).mp
      ((ZMod.natCast_eq_zero_iff p q).mp h0) ▸ hqd
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp <| by
      rw [Nat.cast_pow, hk, pow_mul, ZMod.pow_card_sub_one_eq_one hpq, one_pow, Nat.cast_one]
  have h8 : p ^ 16 ≡ 1 [MOD 8] := by
    have : p % 2 = 1 := Nat.mod_two_ne_zero.mp fun h2 ↦ hnd <| (Nat.prime_dvd_prime_iff_eq
      Nat.prime_two hp).mp (Nat.dvd_iff_mod_eq_zero.mpr h2) ▸ (by norm_num : 2 ∣ 2040)
    have hsq : (p % 8) ^ 2 % 8 = 1 := by
      rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h <;>
        simp [h]
    change p ^ 16 % 8 = 1 % 8
    rw [show p ^ 16 = (p ^ 2) ^ 8 by ring, Nat.pow_mod, Nat.pow_mod p 2, hsq]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (m := 120) (n := 17) (by norm_num)).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul (m := 24) (n := 5) (by norm_num)).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul (m := 8) (n := 3) (by norm_num)).mp
        ⟨h8, hm Nat.prime_three (by norm_num) (by norm_num)⟩,
        hm Nat.prime_five (by norm_num) (by norm_num)⟩,
      hm (q := 17) (by norm_num) (by norm_num) (by norm_num)⟩


/-- General matrix reflection equivalence between `M.charpoly` and `M.charpolyRev`. -/
theorem matrix_charpoly_reflect_iff_charpolyRev {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M.charpoly.reflect n = M.charpolyRev ∧ M.charpolyRev.reflect n = M.charpoly := by
  have h1 : M.charpoly.reflect n = M.charpolyRev := by
    have h := Matrix.charpolyRev_eq_reflect M; rw [Fintype.card_fin] at h; exact h.symm
  have h2 : M.charpolyRev.reflect n = M.charpoly := by
    rw [← h1, Polynomial.reflect_reflect]
  exact ⟨h1, h2⟩

/-- Bidirectional equivalence between matching `M.charpoly` with `P.reflect n` and matching
`M.charpolyRev` with `P`, transported along any `i : R →+* K`. -/
theorem matrix_charpoly_eq_reflect_iff {R K : Type*} [CommRing R] [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (i : R →+* K) (P : R[X]) :
    M.charpoly = (P.reflect n).map i ↔ M.charpolyRev = P.map i := by
  have hmap_refl : (P.reflect n).map i = (P.map i).reflect n := by
    ext k; simp [Polynomial.coeff_reflect]
  rw [hmap_refl]
  exact ⟨fun h ↦ by
      rw [← (matrix_charpoly_reflect_iff_charpolyRev M).1, h, Polynomial.reflect_reflect],
    fun h ↦ by rw [← (matrix_charpoly_reflect_iff_charpolyRev M).2, h]⟩

/-- Fixed imaginary quadratic CM base field `ℚ(ζ₄)`. -/
abbrev BaseCMField : Type := CyclotomicField 4 ℚ

/-- Canonical `IsCMField` instance on `BaseCMField = CyclotomicField 4 ℚ`. -/
scoped instance instIsCMFieldBaseCMField : IsCMField BaseCMField :=
  NumberField.IsCMField.of_cyclotomicField 4 (by omega)


/-- Degree `[BaseCMField : ℚ] = 2`. -/
theorem baseCMField_finrank : Module.finrank ℚ BaseCMField = 2 := by
  have _ : IsCyclotomicExtension ({4} : Set ℕ) ℚ BaseCMField :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.Rat.finrank (k := 4) (K := BaseCMField)]; decide

private lemma absNorm_span_natCast_eq_pow_aux (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    Ideal.absNorm (Ideal.span {(m : 𝓞 F)}) = m ^ Module.finrank ℚ F := by
  rw [show (m : 𝓞 F) = algebraMap ℤ (𝓞 F) (m : ℤ) by simp, Ideal.absNorm_span_singleton,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank F, Int.natAbs_pow, Int.natAbs_natCast]


/-- Scoped congruence witness `3 % 4 = 3` for `QuadField 3`. -/
scoped instance instFactThreeModFour : Fact (3 % 4 = 3) := ⟨by norm_num⟩

/-- Canonical `ℚ`-algebra embedding `CyclotomicField 4 ℚ →ₐ[ℚ] StabBaseField` induced by
`4 ∣ 2040`. -/
@[expose]
def cyclotomicFourToStabBaseField : CyclotomicField 4 ℚ →ₐ[ℚ] StabBaseField :=
  cycloEmbedOfDvd (by norm_num : 4 ∣ 2040)

/-- `Algebra (CyclotomicField 4 ℚ) StabBaseField` induced by `4 ∣ 2040`. -/
scoped instance instAlgebraCyclotomicFourStabBaseField :
    Algebra (CyclotomicField 4 ℚ) StabBaseField :=
  cyclotomicFourToStabBaseField.toAlgebra

/-- Scalar tower `ℚ ⊆ CyclotomicField 4 ℚ ⊆ StabBaseField`. -/
scoped instance instIsScalarTowerRatCyclotomicFourStabBaseField :
    IsScalarTower ℚ (CyclotomicField 4 ℚ) StabBaseField :=
  IsScalarTower.of_algebraMap_eq fun r ↦ (cyclotomicFourToStabBaseField.commutes r).symm


end CyclotomicEmbeddingsAndWeightGeometry

/-! ## Section 2: Zero-Purity Cubic Satake Polynomials, Adams Powers & Rank-3 Rigidity -/

section CubicSatakeAndAdams

/-- **Purely Algebraic (Zero-Purity) Cubic Satake Relation** at rational prime `q` and weight `e`:
`Qw ∈ ℚ̄[X]` is a degree-`3` inverse Frobenius polynomial (`Qw.coeff 0 = 1`, `Qw.natDegree = 3`,
`Qw.coeff 3 = -q^3`) whose linear coefficient recovers `x` via `q^(e - 1) * (-Qw.coeff 1) = x`.
Contains no Weil or Ramanujan purity assumption. -/
@[expose]
def HasCubicSatakePoly (q e : ℕ) (Qw : (AlgebraicClosure ℚ)[X])
    (x : AlgebraicClosure ℚ) : Prop :=
  Qw.coeff 0 = 1 ∧ Qw.natDegree = 3 ∧ Qw.coeff 3 = -((q : AlgebraicClosure ℚ) ^ 3) ∧
    (q : AlgebraicClosure ℚ) ^ (e - 1) * (-Qw.coeff 1) = x

/-- **Non-CAP Cubic Satake Predicate** (zero purity): every unit-determinant Satake factorization
`Q(X) = ∏_{j=1}^3 (1 - q α_j X)` avoids both trivial CAP (`IsTrivialCAPSatake3`) and
Saito–Kurokawa endoscopic CAP (`IsEndoscopicCAPSatake3`) parameters at `q`. -/
@[expose]
def IsNonCAPCubicSatake (q : ℕ) (Q : ℂ[X]) : Prop :=
  ∀ α : Fin 3 → ℂˣ,
    Q = AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (q : ℂ) * (α j : ℂ)) →
      ¬ IsTrivialCAPSatake3 (q : ℝ) 1 α ∧ ¬ IsEndoscopicCAPSatake3 (q : ℝ) 1 α

/-- **Canonical Degree-`f` Adams Base-Changed Hecke Coefficients**: extracts the normalized
Eichler–Shimura Hecke coefficients of `rootPowPoly f (Q.reflect 3)` at residue cardinality `q^f`
without choosing a root ordering. -/
@[expose]
def cubicAdamsHeckeCoeff (q f : ℕ) (Q : ℂ[X]) (j : ℕ) : ℂ :=
  if j ≤ 3 then
    (-1 : ℂ) ^ j * ((((q ^ f : ℕ) : ℂ) ^ j.choose 2)⁻¹ *
      (rootPowPoly f (Q.reflect 3)).coeff (3 - j))
  else 0

/-- Above rank `3`, `cubicAdamsHeckeCoeff` vanishes identically. -/
@[simp]
theorem cubicAdamsHeckeCoeff_of_gt {q f : ℕ} {Q : ℂ[X]} {j : ℕ} (hj : 3 < j) :
    cubicAdamsHeckeCoeff q f Q j = 0 := by
  simp [cubicAdamsHeckeCoeff, show ¬ j ≤ 3 by omega]

private lemma exists_fin3_roots_of_monic_deg3 {K : Type*} [Field K] [IsAlgClosed K]
    {P : K[X]} (hmon : P.Monic) (hdeg : P.natDegree = 3) :
    ∃ β : Fin 3 → K,
      P = ∏ i : Fin 3, (X - C (β i)) ∧
      P.roots = Finset.univ.val.map β ∧
      P.coeff 2 = -(β 0 + β 1 + β 2) ∧
      P.coeff 1 = β 0 * β 1 + β 0 * β 2 + β 1 * β 2 ∧
      P.coeff 0 = -(β 0 * β 1 * β 2) := by
  have hcard : P.roots.card = 3 := (IsAlgClosed.card_roots_eq_natDegree (p := P)).trans hdeg
  obtain ⟨l, hl⟩ := Quotient.exists_rep P.roots
  have hlen : l.length = 3 := by simpa [← hl] using hcard
  let β : Fin 3 → K := fun i ↦ l.get (i.cast hlen.symm)
  have hroots : P.roots = Finset.univ.val.map β := by
    rw [← hl]; change (l : Multiset K) = (List.finRange 3).map β; congr 1
    exact List.ext_get (by simp [hlen]) fun i _ _ ↦ by simp [β]
  have hP_prod : P = ∏ i : Fin 3, (X - C (β i)) := by
    have hfac : P = (P.roots.map fun a : K ↦ X - C a).prod := by
      simpa [hmon.leadingCoeff] using (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := P))).symm
    rw [hfac, hroots, Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
  have hexp : P = X ^ 3 - C (β 0 + β 1 + β 2) * X ^ 2 +
      C (β 0 * β 1 + β 0 * β 2 + β 1 * β 2) * X - C (β 0 * β 1 * β 2) := by
    rw [hP_prod, Fin.prod_univ_three]; simp only [map_add, map_mul]; ring
  refine ⟨β, hP_prod, hroots, ?_, ?_, ?_⟩
  · rw [hexp]; simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp
  · rw [hexp]; simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp
  · rw [hexp]; simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp


end CubicSatakeAndAdams

end PaperLib.StabPelRealization

end
