module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumberTheory.NumberField.RegularSpecialization
public import PaperLib.NumberTheory.NumberField.SerreDebesSpecialization
public import PaperLib.NumberTheory.Sieve.CohenHilbertIrreducibility

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Data.Rat.SquarefreePart
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.RatFunc.PowerTower
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.FieldTheory.RatFunc.Valuation
import TauCeti.FieldTheory.Separable.Regular
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.Frobenius
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
import TauCeti.NumberTheory.RamificationInertia.Tower

/-!
# Quadratic Regular Galois Witness for `C₂`

This module instantiates the regular Galois cover and specialization framework of
`PaperLib.NumberTheory.NumberField.RegularSpecialization`,
`PaperLib.NumberTheory.Sieve.CohenHilbertIrreducibility`, and
`PaperLib.NumberTheory.NumberField.SerreDebesSpecialization` for the degree-2 cyclic group
`G := Multiplicative (ZMod 2)` via the bivariate polynomial
`PaperLib.quadCoverPoly := X ^ 2 - C Polynomial.X` (i.e. $Y^2 - t \in (\mathbb{Z}[t])[Y]$).

## Main definitions

* `PaperLib.quadCoverPoly`: the bivariate quadratic cover $Y^2 - t \in (\mathbb{Z}[t])[Y]$.
* `PaperLib.quadCoverGalEquiv`: canonical Galois group isomorphism
  `Gal(ℚ(√t₀)/ℚ) ≃* Multiplicative (ZMod 2)` for Galois specializations of `quadCoverPoly`.

## Main results

* `PaperLib.isRegularGaloisGroupRat_multiplicative_zmod_two`: proof that
  `Multiplicative (ZMod 2)` is a regular Galois group over `ℚ`, witnessed by
  `AdjoinRoot (X ^ 2 - C (RatFunc.X : RatFunc ℚ))` over `RatFunc ℚ`.
* `PaperLib.quadCoverPoly_def`, `PaperLib.quadCoverPoly_monic`, `PaperLib.quadCoverPoly_natDegree`,
  `PaperLib.quadCoverPoly_specializeInt`, `PaperLib.quadCoverPoly_specRat`: basic algebraic and
  specialization properties of `quadCoverPoly`.
* `PaperLib.quadCoverPoly_hasGaloisSpecialization_iff`, `PaperLib.quadCoverGalEquiv_eq_one_iff`:
  characterization of Galois specialization at `t₀ : ℤ` (`¬ IsSquare (t₀ : ℚ)`) and trivial-kernel
  property of `quadCoverGalEquiv`.
* `PaperLib.hasCohenThinSetBound_quadCoverPoly`: Cohen's thin-set counting bound for
  `quadCoverPoly` (counting `0` and squares in `[-T, T]`).
* `PaperLib.hasSerreFrobeniusSpecialization_quadCoverPoly`: Serre's Frobenius specialization for
  `quadCoverPoly` via Legendre symbols and `FiniteField.exists_nonsquare`.
* `PaperLib.hasDebesQuotientBound_quadCoverPoly`: Dèbes's `O(√T log T)` proper-quotient fiber bound
  over `[-T, T]` via `Rat.squarefreePart` fiber counting.
* `PaperLib.not_hasCohenThinSetBound_X`: negative witness showing that `Polynomial.X` fails
  `HasCohenThinSetBound (Multiplicative (ZMod 2))`.

## References

* S. D. Cohen (1981), "The Distribution of Galois Groups and Hilbert's Irreducibility Theorem",
  *Proc. London Math. Soc.* (3) **43**, no. 2, 227–250 (DOI: `10.1112/plms/s3-43.2.227`).
* P. Dèbes (2017), "On the Malle conjecture and the self-twisted cover", *Israel J. Math.*
  **218**, no. 1, 101–131, Theorem 1.3 (DOI: `10.1007/s11856-017-1461-7`).
* G. Malle and B. H. Matzat (1999), *Inverse Galois Theory*, Springer Monographs in Mathematics,
  Springer (DOI: `10.1007/978-3-662-12123-8`).
* J.-P. Serre (1997), *Lectures on the Mordell–Weil Theorem*, 3rd ed., Aspects of Mathematics
  **E15**, Vieweg (DOI: `10.1007/978-3-663-10632-6`).
* J.-P. Serre (2008), *Topics in Galois Theory*, 2nd ed., Research Notes in Mathematics **1**,
  A K Peters/CRC Press (eBook 2011; DOI: `10.1201/b10588`).
* H. Völklein (1996), *Groups as Galois Groups: An Introduction*, Cambridge Studies in Advanced
  Mathematics **53**, Cambridge University Press (DOI: `10.1017/CBO9780511471117`).
-/

public section

open Complex Finset IsDedekindDomain Module NumberField Polynomial Real
open scoped BigOperators IntermediateField Nat NumberField

namespace PaperLib

/-! ### 1. Regular Galois Group Witness for `Multiplicative (ZMod 2)` -/

private lemma card_multiplicative_zmod_two :
    Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (Multiplicative.ofAdd (α := ZMod 2)).symm, ZMod.card]

private lemma isRegularGaloisGroupRat_of_deg_two (K : Type) [Field K] [CharZero K]
    (hirr : Irreducible (X ^ 2 - C (RatFunc.X : RatFunc K))) :
    let p : (RatFunc K)[X] := X ^ 2 - C (RatFunc.X : RatFunc K)
    let _ : Fact (Irreducible p) := ⟨hirr⟩
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra (RatFunc K) E)
      (_ : IsScalarTower K (RatFunc K) E) (_ : FiniteDimensional (RatFunc K) E)
      (_ : IsGalois (RatFunc K) E),
      Algebra.IsRegularExtension K E ∧ Module.finrank (RatFunc K) E = 2 := by
  intro p _
  let E := AdjoinRoot p
  have hp_ne : p ≠ 0 := hirr.ne_zero
  have hfin : FiniteDimensional (RatFunc K) E := (AdjoinRoot.powerBasis hp_ne).finite
  have hdim : Module.finrank (RatFunc K) E = 2 := by
    rw [(AdjoinRoot.powerBasis hp_ne).finrank, AdjoinRoot.powerBasis_dim hp_ne,
      natDegree_X_pow_sub_C]
  have _ : Algebra.IsSeparable (RatFunc K) E := by
    have hmin : minpoly (RatFunc K) (AdjoinRoot.root p) = p :=
      (minpoly.eq_of_irreducible_of_monic hirr
        (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
        (monic_X_pow_sub_C _ two_ne_zero)).symm
    have hsep_root : IsSeparable (RatFunc K) (AdjoinRoot.root p) := by
      rw [IsSeparable, hmin]; exact hirr.separable
    have htop : (RatFunc K)⟮AdjoinRoot.root p⟯ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin (RatFunc K) ({AdjoinRoot.root p} : Set E) :=
        (AdjoinRoot.adjoinRoot_eq_top (f := p)).symm ▸ (Algebra.mem_top : x ∈ ⊤)
      exact Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.mem_adjoin_simple_self _ _)) hx
    rw [← IntermediateField.isSeparable_top, ← htop]
    exact (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).mpr hsep_root
  have _ : Algebra.IsQuadraticExtension (RatFunc K) E := ⟨hdim⟩
  have hgal : IsGalois (RatFunc K) E := inferInstance
  let y : RatFunc K := RatFunc.X
  have hy2_trans : Transcendental K (y ^ 2) := by
    intro ⟨P, hP0, hPy⟩
    apply RatFunc.transcendental_X (K := K)
    refine ⟨P.comp (Polynomial.X ^ 2), ?_, ?_⟩
    · intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
      by_cases hPdeg : P.natDegree = 0
      · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hPdeg
        apply hP0; simpa using h0
      · omega
    · simpa only [Polynomial.aeval_comp, map_pow, aeval_X, ← RatFunc.algebraMap_eq_C] using hPy
  let ι_RF_sub : RatFunc K ≃ₐ[K] (K⟮y ^ 2⟯ : IntermediateField K (RatFunc K)) :=
    RatFunc.algEquivOfTranscendental (y ^ 2) hy2_trans
  let ι_RF : RatFunc K →ₐ[K] RatFunc K := (IntermediateField.val _).comp ι_RF_sub.toAlgHom
  have hι_X : ι_RF RatFunc.X = y ^ 2 := by
    simp [ι_RF, ι_RF_sub, RatFunc.algEquivOfTranscendental_X]
  have hp_lift : eval₂ ι_RF.toRingHom y p = 0 := by simp [p, hι_X, y]
  let f_E : E →ₐ[K] RatFunc K :=
    { toRingHom := AdjoinRoot.lift ι_RF.toRingHom y hp_lift
      commutes' := fun q ↦ by
        rw [IsScalarTower.algebraMap_apply K (RatFunc K) E, AdjoinRoot.algebraMap_eq]
        change (AdjoinRoot.lift ι_RF.toRingHom y hp_lift)
          (AdjoinRoot.of p (algebraMap K (RatFunc K) q)) = _
        rw [AdjoinRoot.lift_of]
        exact ι_RF.commutes q }
  have hf_surj : Function.Surjective f_E := by
    intro w
    have hrange : (K⟮y⟯ : IntermediateField K (RatFunc K)) ≤ f_E.fieldRange := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨AdjoinRoot.root p, AdjoinRoot.lift_root hp_lift⟩
    exact hrange ((RatFunc.adjoin_X (K := K) ▸ (IntermediateField.mem_top :
      w ∈ (⊤ : IntermediateField K (RatFunc K)))))
  have hreg : Algebra.IsRegularExtension K E :=
    (AlgEquiv.ofBijective f_E ⟨f_E.injective, hf_surj⟩).symm.isRegularExtension
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, hfin, hgal, hreg, hdim⟩

/-- **Regularity witness for `C₂`**: `Multiplicative (ZMod 2)` is a regular Galois group over `ℚ`,
witnessed by `E = AdjoinRoot (X ^ 2 - C (RatFunc.X : RatFunc ℚ))` over `RatFunc ℚ`. -/
theorem isRegularGaloisGroupRat_multiplicative_zmod_two :
    IsRegularGaloisGroupRat (Multiplicative (ZMod 2)) := by
  have hirr : Irreducible (X ^ 2 - C (RatFunc.X : RatFunc ℚ)) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two
      (fun b ↦ TauCeti.ratFunc_pow_ne_X (K := ℚ) one_lt_two b)
  obtain ⟨E, _, _, _, _, _, _, hreg, hdim⟩ := isRegularGaloisGroupRat_of_deg_two ℚ hirr
  have hcard : Nat.card (E ≃ₐ[RatFunc ℚ] E) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hdim]
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hreg, ⟨mulEquivOfPrimeCardEq (p := 2) hcard card_multiplicative_zmod_two⟩⟩

/-! ### 2. The Bivariate Quadratic Cover `Y² - t` and its Specializations -/

/-- The bivariate quadratic cover `Y ^ 2 - t` in `(ℤ[X])[X]`. -/
noncomputable def quadCoverPoly : (ℤ[X])[X] :=
  X ^ 2 - C Polynomial.X

/-- Definitional unfolding of `PaperLib.quadCoverPoly`. -/
theorem quadCoverPoly_def :
    quadCoverPoly = X ^ 2 - C Polynomial.X := by
  rfl

@[simp]
theorem quadCoverPoly_monic : quadCoverPoly.Monic := by
  rw [quadCoverPoly_def]
  exact monic_X_pow_sub_C _ two_ne_zero

@[simp]
theorem quadCoverPoly_natDegree : quadCoverPoly.natDegree = 2 := by
  rw [quadCoverPoly_def]
  exact natDegree_X_pow_sub_C (Polynomial.X : ℤ[X])

@[simp]
theorem quadCoverPoly_specializeInt (t₀ : ℤ) :
    specializeInt quadCoverPoly t₀ = X ^ 2 - C t₀ := by
  simp [quadCoverPoly_def]

@[simp]
theorem quadCoverPoly_specRat (t₀ : ℤ) :
    specRat quadCoverPoly t₀ = X ^ 2 - C (t₀ : ℚ) := by
  simp [specRat_def, quadCoverPoly_specializeInt]

private lemma quadCoverPoly_specRat_separable_iff (t₀ : ℤ) :
    (specRat quadCoverPoly t₀).Separable ↔ t₀ ≠ 0 := by
  rw [quadCoverPoly_specRat]
  constructor
  · intro hsep h0
    subst h0
    simp only [Int.cast_zero, map_zero, sub_zero] at hsep
    have hns : ¬ (X ^ 2 : ℚ[X]).Separable := by
      intro h
      exact not_isUnit_X (h.squarefree X (by simp [sq]))
    exact hns hsep
  · intro ht₀
    have hu : IsUnit ((t₀ : ℚ)) := IsUnit.mk0 _ (by exact_mod_cast ht₀)
    have h2 : IsUnit ((2 : ℕ) : ℚ) := IsUnit.mk0 (2 : ℚ) (by norm_num)
    simpa [hu.unit_spec] using separable_X_pow_sub_C_unit (R := ℚ) hu.unit h2

private lemma exists_sqrt_in_quadCoverSpec {t₀ : ℤ} :
    ∃ r : specSplittingField quadCoverPoly t₀,
      r ^ 2 = algebraMap ℤ (specSplittingField quadCoverPoly t₀) t₀ := by
  have hdeg : 1 ≤ (specRat quadCoverPoly t₀).natDegree := by
    rw [natDegree_specRat_of_monic quadCoverPoly_monic, quadCoverPoly_natDegree]
    omega
  obtain ⟨α, haeval⟩ := exists_root_specSplittingField hdeg
  refine ⟨α, ?_⟩
  rw [quadCoverPoly_specializeInt] at haeval
  simpa [sub_eq_zero] using haeval

private lemma quadCoverSpec_finrank_eq_two {t₀ : ℤ} (hnsq : ¬ IsSquare (t₀ : ℚ)) :
    Module.finrank ℚ (specSplittingField quadCoverPoly t₀) = 2 := by
  have hspec_eq : specRat quadCoverPoly t₀ = X ^ 2 - C (t₀ : ℚ) := quadCoverPoly_specRat t₀
  have hirr : Irreducible (specRat quadCoverPoly t₀) := hspec_eq ▸
    irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦
      hnsq ⟨b, by simpa [pow_two] using hb.symm⟩
  obtain ⟨r, hr⟩ := exists_sqrt_in_quadCoverSpec (t₀ := t₀)
  let _ : FiniteDimensional ℚ (specSplittingField quadCoverPoly t₀) :=
    finiteDimensional_specSplittingField quadCoverPoly t₀
  let _ : NumberField (specSplittingField quadCoverPoly t₀) :=
    NumberField.of_module_finite ℚ (specSplittingField quadCoverPoly t₀)
  have hrQ : r ^ 2 = algebraMap ℚ (specSplittingField quadCoverPoly t₀) (t₀ : ℚ) := by
    rw [hr, IsScalarTower.algebraMap_apply ℤ ℚ (specSplittingField quadCoverPoly t₀),
      algebraMap_int_eq, eq_intCast]
  have hmin : minpoly ℚ (r : specSplittingField quadCoverPoly t₀) = X ^ 2 - C (t₀ : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic (hspec_eq ▸ hirr)
      (by simp only [map_sub, map_pow, aeval_X, aeval_C, hrQ, sub_self])
      (monic_X_pow_sub_C _ two_ne_zero)).symm
  have hr_rootSet : (specRat quadCoverPoly t₀).rootSet (AlgebraicClosure ℚ) =
      {(r : AlgebraicClosure ℚ), -(r : AlgebraicClosure ℚ)} := by
    ext x
    rw [Polynomial.mem_rootSet_of_ne hirr.ne_zero, hspec_eq]
    have hr_coe : ((r : AlgebraicClosure ℚ)) ^ 2 = ((t₀ : ℚ) : AlgebraicClosure ℚ) := by
      simpa using congrArg (specSplittingField quadCoverPoly t₀).val hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, map_sub, map_pow, aeval_X, aeval_C,
      sub_eq_zero, eq_ratCast]
    rw [← hr_coe, sq_eq_sq_iff_eq_or_eq_neg]
  have htop : ℚ⟮r⟯ = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx_mem : (x : AlgebraicClosure ℚ) ∈ IntermediateField.adjoin ℚ
        {(r : AlgebraicClosure ℚ), -(r : AlgebraicClosure ℚ)} := hr_rootSet ▸ x.2
    have hsub : IntermediateField.adjoin ℚ {(r : AlgebraicClosure ℚ), -(r : AlgebraicClosure ℚ)} =
        (ℚ⟮r⟯).map (specSplittingField quadCoverPoly t₀).val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      refine le_antisymm
        (IntermediateField.adjoin_le_iff.mpr ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
      · rintro y (rfl | rfl)
        · exact IntermediateField.subset_adjoin ℚ _ rfl
        · exact neg_mem (IntermediateField.subset_adjoin ℚ _ rfl)
      · rintro y rfl; exact IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)
    obtain ⟨y, hy, hyx⟩ := hsub ▸ hx_mem
    exact (Subtype.ext (by simpa using hyx) : y = x) ▸ hy
  have hr_int : IsIntegral ℚ r := ⟨X ^ 2 - C (t₀ : ℚ), monic_X_pow_sub_C _ two_ne_zero,
    by simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hrQ, sub_self]⟩
  have hdim_adjoin : Module.finrank ℚ ℚ⟮r⟯ = 2 := by
    rw [(IntermediateField.adjoin.powerBasis hr_int).finrank,
      IntermediateField.adjoin.powerBasis_dim hr_int, hmin, natDegree_X_pow_sub_C]
  exact hdim_adjoin ▸ LinearEquiv.finrank_eq
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).symm.toLinearEquiv

/-- Characterization of Galois specializations of `quadCoverPoly`: `t₀ : ℤ` gives a `C₂`
splitting field if and only if `(t₀ : ℚ)` is not a rational square (in particular `t₀ ≠ 0`). -/
theorem quadCoverPoly_hasGaloisSpecialization_iff (t₀ : ℤ) :
    HasGaloisSpecialization quadCoverPoly (Multiplicative (ZMod 2)) t₀ ↔ ¬ IsSquare (t₀ : ℚ) := by
  rw [hasGaloisSpecialization_def, quadCoverPoly_specRat_separable_iff]
  constructor
  · rintro ⟨_, ⟨e⟩⟩ ⟨q, hq⟩
    have hq' : (t₀ : ℚ) = q ^ 2 := by rw [hq, pow_two]
    have hroot : (specRat quadCoverPoly t₀).rootSet (AlgebraicClosure ℚ) =
        {(q : AlgebraicClosure ℚ), -(q : AlgebraicClosure ℚ)} := by
      ext x
      have hne : specRat quadCoverPoly t₀ ≠ 0 :=
        quadCoverPoly_specRat t₀ ▸ (monic_X_pow_sub_C _ two_ne_zero).ne_zero
      rw [Polynomial.mem_rootSet_of_ne hne, quadCoverPoly_specRat]
      have hqC : ((t₀ : ℚ) : AlgebraicClosure ℚ) = (q : AlgebraicClosure ℚ) ^ 2 := by
        exact_mod_cast hq'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, map_sub, map_pow, aeval_X, aeval_C,
        sub_eq_zero, eq_ratCast]
      rw [hqC, sq_eq_sq_iff_eq_or_eq_neg]
    have hbot : specSplittingField quadCoverPoly t₀ = ⊥ := by
      rw [specSplittingField_def, hroot, eq_bot_iff, IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl)
      · exact IntermediateField.algebraMap_mem _ q
      · exact neg_mem (IntermediateField.algebraMap_mem _ q)
    have hcard_gal : Nat.card (specSplittingField quadCoverPoly t₀ ≃ₐ[ℚ]
        specSplittingField quadCoverPoly t₀) = 1 := by
      have heqv : (specSplittingField quadCoverPoly t₀) ≃ₐ[ℚ] ℚ :=
        (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ))
      rw [Nat.card_congr (AlgEquiv.autCongr heqv).toEquiv, IsGalois.card_aut_eq_finrank,
        Module.finrank_self]
    have := Nat.card_congr e.toEquiv
    have := card_multiplicative_zmod_two
    omega
  · intro hnsq
    have ht0 : t₀ ≠ 0 := fun h0 ↦ hnsq ⟨0, by simp [h0]⟩
    refine ⟨ht0, ?_⟩
    have hdim := quadCoverSpec_finrank_eq_two hnsq
    let _ : FiniteDimensional ℚ (specSplittingField quadCoverPoly t₀) :=
      finiteDimensional_specSplittingField quadCoverPoly t₀
    let _ : IsGalois ℚ (specSplittingField quadCoverPoly t₀) :=
      isGalois_specSplittingField ((quadCoverPoly_specRat_separable_iff t₀).mpr ht0)
    have hcard_gal : Nat.card (specSplittingField quadCoverPoly t₀ ≃ₐ[ℚ]
        specSplittingField quadCoverPoly t₀) = 2 := by
      rw [IsGalois.card_aut_eq_finrank, hdim]
    exact ⟨mulEquivOfPrimeCardEq (p := 2) hcard_gal card_multiplicative_zmod_two⟩

/-- Canonical choice of Galois group isomorphism `Gal(E_{t₀} / ℚ) ≃* Multiplicative (ZMod 2)` for
parameters `t₀ : ℤ` satisfying
`HasGaloisSpecialization quadCoverPoly (Multiplicative (ZMod 2)) t₀`. -/
noncomputable def quadCoverGalEquiv (t₀ : ℤ)
    (ht : HasGaloisSpecialization quadCoverPoly (Multiplicative (ZMod 2)) t₀) :
    (specSplittingField quadCoverPoly t₀ ≃ₐ[ℚ] specSplittingField quadCoverPoly t₀) ≃*
      Multiplicative (ZMod 2) :=
  ht.2.some

/-- The kernel of `quadCoverGalEquiv t₀ ht` is trivial (`σ = 1`). -/
theorem quadCoverGalEquiv_eq_one_iff (t₀ : ℤ)
    (ht : HasGaloisSpecialization quadCoverPoly (Multiplicative (ZMod 2)) t₀)
    (σ : specSplittingField quadCoverPoly t₀ ≃ₐ[ℚ] specSplittingField quadCoverPoly t₀) :
    quadCoverGalEquiv t₀ ht σ = 1 ↔ σ = 1 :=
  (quadCoverGalEquiv t₀ ht).map_eq_one_iff

/-! ### 3. Cohen Thin-Set Bound, Serre Frobenius Specialization, and Dèbes Bound -/

/-- **Cohen's thin-set counting bound for `quadCoverPoly`**: the non-Hilbert parameters
`t₀ ∈ [-T, T]` are `0` and squares `m ^ 2` (`1 ≤ m ≤ ⌊√T⌋`), of which there are at most
`⌊√T⌋ + 1 ≤ 4 * √T * log T` for `T ≥ 2`. -/
theorem hasCohenThinSetBound_quadCoverPoly :
    HasCohenThinSetBound quadCoverPoly (Multiplicative (ZMod 2)) := by
  classical
  refine ⟨4, by norm_num, fun T hT ↦ ?_⟩
  let bad : Finset ℤ :=
    (Finset.Icc (-(T : ℤ)) T).filter
      (fun t₀ : ℤ ↦ ¬ HasGaloisSpecialization quadCoverPoly (Multiplicative (ZMod 2)) t₀)
  let sqSet : Finset ℤ :=
    (Finset.Icc 1 (Nat.sqrt T)).image (fun m : ℕ ↦ ((m * m : ℕ) : ℤ))
  have hsub : bad ⊆ insert (0 : ℤ) sqSet := by
    intro t₀ ht₀
    simp only [bad, Finset.mem_filter, Finset.mem_Icc,
      quadCoverPoly_hasGaloisSpecialization_iff, not_not] at ht₀
    rcases ht₀ with ⟨⟨_, htT⟩, ⟨q, hq⟩⟩
    by_cases ht0 : t₀ = 0
    · simp [ht0]
    · obtain ⟨m, hm⟩ := Rat.isSquare_intCast_iff.mp ⟨q, by exact_mod_cast hq⟩
      let k := m.natAbs
      have htk : t₀ = ((k * k : ℕ) : ℤ) := by
        have hz : t₀ = (k : ℤ) * (k : ℤ) := by
          simpa [k, Int.natAbs_mul_self] using hm
        simpa [Nat.cast_mul] using hz
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
      · by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0'] at htk
        exact ht0 (by simpa using htk)
      · rw [Nat.le_sqrt]
        have hle : ((k * k : ℕ) : ℤ) ≤ (T : ℤ) := htk ▸ htT
        exact_mod_cast hle
      · exact htk.symm
  have hcard_le : bad.card ≤ Nat.sqrt T + 1 := by
    calc bad.card
        ≤ (insert (0 : ℤ) sqSet).card := Finset.card_le_card hsub
      _ ≤ sqSet.card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.Icc 1 (Nat.sqrt T)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = Nat.sqrt T + 1 := by simp
  have hsqrt_le : (Nat.sqrt T : ℝ) ≤ Real.sqrt T := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast Nat.sqrt_le' T
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt T := by
    have h1T : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    simpa using Real.sqrt_le_sqrt h1T
  have hcardR : (bad.card : ℝ) ≤ (Nat.sqrt T : ℝ) + 1 := by exact_mod_cast hcard_le
  have hhalf_le_log : (1 / 2 : ℝ) ≤ Real.log (T : ℝ) := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_le : Real.log 2 ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hT)
    linarith
  have hbound_bad : (bad.card : ℝ) ≤ 4 * Real.sqrt T * Real.log (T : ℝ) := by
    calc (bad.card : ℝ)
        ≤ (Nat.sqrt T : ℝ) + 1 := hcardR
      _ ≤ Real.sqrt T + Real.sqrt T := add_le_add hsqrt_le h1_le_sqrt
      _ = 2 * Real.sqrt T := by ring
      _ = 4 * Real.sqrt T * (1 / 2) := by ring
      _ ≤ 4 * Real.sqrt T * Real.log (T : ℝ) :=
          mul_le_mul_of_nonneg_left hhalf_le_log (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  convert hbound_bad

private lemma specSplittingField_presentation_of_squarefreePart {t₀ : ℤ} (ht0 : t₀ ≠ 0)
    (hnsq : ¬ IsSquare (t₀ : ℚ)) :
    let _ : FiniteDimensional ℚ (specSplittingField quadCoverPoly t₀) :=
      finiteDimensional_specSplittingField quadCoverPoly t₀
    let _ : NumberField (specSplittingField quadCoverPoly t₀) :=
      NumberField.of_module_finite ℚ (specSplittingField quadCoverPoly t₀)
    let d := (t₀ : ℚ).squarefreePart
    ∃ (θ : 𝓞 (specSplittingField quadCoverPoly t₀)) (c : ℤ),
      c ≠ 0 ∧ t₀ = d * c ^ 2 ∧ Squarefree d ∧
      minpoly ℤ θ = X ^ 2 - C d ∧
      Algebra.adjoin ℚ {(θ : specSplittingField quadCoverPoly t₀)} = ⊤ := by
  let E_t := specSplittingField quadCoverPoly t₀
  let _ : FiniteDimensional ℚ E_t := finiteDimensional_specSplittingField quadCoverPoly t₀
  let _ : NumberField E_t := NumberField.of_module_finite ℚ E_t
  have htQ0 : (t₀ : ℚ) ≠ 0 := by exact_mod_cast ht0
  let d := (t₀ : ℚ).squarefreePart
  have hsf : Squarefree d := Rat.squarefree_squarefreePart htQ0
  obtain ⟨q, hq0, hqt⟩ := Rat.exists_eq_squarefreePart_mul_sq htQ0
  have hc_exists : ∃ c : ℤ, c ≠ 0 ∧ t₀ = d * c ^ 2 := by
    have hq_eq : (t₀ : ℚ) = (d : ℚ) * (q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2 := by
      calc (t₀ : ℚ) = (d : ℚ) * q ^ 2 := hqt
        _ = (d : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) ^ 2 := by rw [Rat.num_div_den]
        _ = (d : ℚ) * (q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2 := by ring
    have hZ : t₀ * (q.den : ℤ) ^ 2 = d * q.num ^ 2 := by
      have hden0Q : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      have hQ : (t₀ * (q.den : ℤ) ^ 2 : ℚ) = (d * q.num ^ 2 : ℚ) := by
        push_cast; field_simp at hq_eq; linarith
      exact_mod_cast hQ
    have hcop_sq : IsCoprime (q.num ^ 2) ((q.den : ℤ) ^ 2) :=
      (Int.isCoprime_iff_nat_coprime.mpr q.reduced).pow
    have hdvd_d : (q.den : ℤ) ^ 2 ∣ d :=
      hcop_sq.symm.dvd_of_dvd_mul_right ⟨t₀, by linarith⟩
    have hden1 : (q.den : ℤ) = 1 := by
      rcases Int.isUnit_iff.mp (hsf (q.den : ℤ) (by simpa [sq] using hdvd_d)) with h1 | h1 <;>
        omega
    refine ⟨q.num, fun h0 ↦ ?_, by rw [hden1, one_pow, mul_one] at hZ; exact hZ⟩
    rw [h0, zero_pow two_ne_zero, mul_zero, hden1, one_pow, mul_one] at hZ
    exact ht0 hZ
  obtain ⟨c, hc0, htc⟩ := hc_exists
  obtain ⟨r, hr⟩ := exists_sqrt_in_quadCoverSpec (t₀ := t₀)
  let x : E_t := r / algebraMap ℤ E_t c
  have hcE : algebraMap ℤ E_t c ≠ 0 := by rw [eq_intCast, Int.cast_ne_zero]; exact hc0
  have hx2 : x ^ 2 = algebraMap ℤ E_t d := by
    have hrE : r ^ 2 = algebraMap ℤ E_t t₀ := hr
    rw [div_pow, hrE, htc, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hcE)]
  have hnsq_d : ¬ IsSquare (d : ℚ) := fun ⟨u, hu⟩ ↦ hnsq ⟨u * c, by
    have : (t₀ : ℚ) = (d : ℚ) * (c : ℚ) ^ 2 := by exact_mod_cast htc
    rw [this, hu]; ring⟩
  let θ : 𝓞 E_t := NumberField.integralSqrt hx2
  have hmin : minpoly ℤ θ = X ^ 2 - C d := NumberField.minpoly_integralSqrt hx2 hnsq_d
  have hdim : Module.finrank ℚ E_t = 2 := quadCoverSpec_finrank_eq_two hnsq
  have hx_irr : x ∉ Set.range (algebraMap ℚ E_t) := fun ⟨u, hu⟩ ↦ hnsq_d ⟨u,
    ((algebraMap ℚ E_t).injective
      (by rw [map_mul, hu, ← sq, hx2, IsScalarTower.algebraMap_apply ℤ ℚ E_t, eq_intCast])).symm⟩
  have hgen : Algebra.adjoin ℚ {(θ : E_t)} = ⊤ := by
    have hθx : (θ : E_t) = x := NumberField.algebraMap_integralSqrt hx2
    rw [hθx, eq_top_iff]
    intro w _
    have : Algebra.IsQuadraticExtension ℚ E_t := ⟨hdim⟩
    obtain ⟨a, b, rfl⟩ :=
      Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul ℚ E_t hx_irr w
    exact add_mem (Subalgebra.algebraMap_mem _ b)
      (mul_mem (Subalgebra.algebraMap_mem _ a) (Algebra.self_mem_adjoin_singleton ℚ x))
  exact ⟨θ, c, hc0, htc, hsf, hmin, hgen⟩

/-- **Serre's Frobenius specialization for `quadCoverPoly`**: taking threshold `λ = 3`, for any
prime `p ≥ 3` and conjugacy class `c : ConjClasses (Multiplicative (ZMod 2))`, we choose
`a = 1 : ZMod p` when `c = 1` and a nonsquare in `ZMod p` (via
`FiniteField.exists_nonsquare`) otherwise. -/
theorem hasSerreFrobeniusSpecialization_quadCoverPoly :
    HasSerreFrobeniusSpecialization quadCoverPoly (Multiplicative (ZMod 2)) quadCoverGalEquiv := by
  refine ⟨3, fun p hp hp3 c ↦ ?_⟩
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p ≠ 2 := by omega
  let a : ZMod p :=
    if c = 1 then 1
    else
      (FiniteField.exists_nonsquare (F := ZMod p) (by
        rw [ZMod.ringChar_zmod_n]
        omega)).choose
  have ha_nz : a ≠ 0 := by
    simp only [a]
    split_ifs with hc1
    · exact one_ne_zero
    · have hns := (FiniteField.exists_nonsquare (F := ZMod p) (by
        rw [ZMod.ringChar_zmod_n]
        omega)).choose_spec
      intro h0
      exact hns (h0 ▸ ⟨0, by simp⟩)
  refine ⟨a, fun t₀ ht hmod 𝔭 h𝔭norm Q _ ↦ ?_⟩
  have hnsq : ¬ IsSquare (t₀ : ℚ) := (quadCoverPoly_hasGaloisSpecialization_iff t₀).mp ht
  have ht0 : t₀ ≠ 0 := fun h0 ↦ hnsq ⟨0, by simp [h0]⟩
  let _ : FiniteDimensional ℚ (specSplittingField quadCoverPoly t₀) :=
    finiteDimensional_specSplittingField quadCoverPoly t₀
  let _ : NumberField (specSplittingField quadCoverPoly t₀) :=
    NumberField.of_module_finite ℚ (specSplittingField quadCoverPoly t₀)
  let _ : IsGalois ℚ (specSplittingField quadCoverPoly t₀) := isGalois_specSplittingField ht.1
  obtain ⟨θ, m, _, htm, hsf, hmin, hgen⟩ :=
    specSplittingField_presentation_of_squarefreePart ht0 hnsq
  set d := (t₀ : ℚ).squarefreePart
  have hp_ndvd_t₀ : ¬ (p : ℤ) ∣ t₀ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hmod]
    exact ha_nz
  have hp_ndvd_d : ¬ (p : ℤ) ∣ d := fun hdvd ↦ hp_ndvd_t₀ (htm ▸ dvd_mul_of_dvd_left hdvd _)
  have hp_ndvd_m : ¬ (p : ℤ) ∣ m :=
    fun hdvd ↦ hp_ndvd_t₀ (htm ▸ dvd_mul_of_dvd_right (dvd_pow hdvd two_ne_zero) _)
  have hm_nz : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hleg_eq : legendreSym p d = legendreSym p t₀ := by
    have ht_leg : legendreSym p t₀ = legendreSym p d * legendreSym p (m ^ 2) := by
      rw [htm, legendreSym.mul]
    rw [legendreSym.sq_one' p hm_nz, mul_one] at ht_leg
    exact ht_leg.symm
  have hurℤ : Algebra.IsUnramifiedIn (𝓞 (specSplittingField quadCoverPoly t₀))
      (Ideal.span {(p : ℤ)}) := by
    rw [TauCeti.Multiquadratic.isUnramifiedIn_iff_not_dvd_of_not_dvd_two hmin hgen hsf
      (Nat.prime_iff_prime_int.mp hp) (fun hd2 ↦ by
        have := Int.le_of_dvd (by norm_num) hd2
        omega)]
    exact hp_ndvd_d
  have hQloℤ : Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    have := Rat.HeightOneSpectrum.liesOver_span_absNorm 𝔭 Q.asIdeal
    rwa [h𝔭norm] at this
  have hurZ := TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn hurℤ Q.asIdeal
  have hramZ : Q.asIdeal.ramificationIdx ℤ = 1 :=
    Ideal.ramificationIdx_eq_one_iff.mpr hurZ
  have hramQ : Q.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
    rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int, hramZ]
  have hur : Algebra.IsUnramifiedAt (𝓞 ℚ) Q.asIdeal :=
    Ideal.ramificationIdx_eq_one_iff.mp hramQ
  refine ⟨hur, fun frob hfrob ↦ ?_⟩
  rw [Ideal.isArithFrobAt_ringOfIntegers_rat_iff] at hfrob
  have hfrob_eq : frob = arithFrobAt ℤ
      (specSplittingField quadCoverPoly t₀ ≃ₐ[ℚ] specSplittingField quadCoverPoly t₀)
      Q.asIdeal := by
    have hfrobℚ : IsArithFrobAt (𝓞 ℚ) frob Q.asIdeal :=
      (Ideal.isArithFrobAt_ringOfIntegers_rat_iff frob Q.asIdeal).mpr hfrob
    have hstdℚ : IsArithFrobAt (𝓞 ℚ)
        (arithFrobAt ℤ
          (specSplittingField quadCoverPoly t₀ ≃ₐ[ℚ] specSplittingField quadCoverPoly t₀)
          Q.asIdeal) Q.asIdeal :=
      (Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ Q.asIdeal).mpr
        (IsArithFrobAt.arithFrobAt ℤ _ Q.asIdeal)
    exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt hfrobℚ hstdℚ
  have h1_iff : frob = 1 ↔ legendreSym p t₀ = 1 := by
    rw [hfrob_eq, ← hleg_eq]
    exact TauCeti.NumberField.arithFrobAt_eq_one_iff_legendreSym_eq_one hmin hgen hodd
      hp_ndvd_d Q.asIdeal
  have ht0Z : (t₀ : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hp_ndvd_t₀
  by_cases hc1 : c = 1
  · have ha1 : a = 1 := by simp [a, hc1]
    have hleg1 : legendreSym p t₀ = 1 := by
      have ht1 : (t₀ : ZMod p) = 1 := hmod.trans ha1
      rw [legendreSym.eq_one_iff p ht0Z]
      exact ⟨1, by simpa using ht1⟩
    rw [h1_iff.mpr hleg1, map_one, ← ConjClasses.one_eq_mk_one, hc1]
  · have ha_ns : ¬ IsSquare a := by
      simp only [a, hc1, ↓reduceIte]
      exact (FiniteField.exists_nonsquare (F := ZMod p) (by
        rw [ZMod.ringChar_zmod_n]
        omega)).choose_spec
    have hleg_ne1 : legendreSym p t₀ ≠ 1 := by
      intro hleg1
      rw [legendreSym.eq_one_iff p ht0Z] at hleg1
      exact ha_ns (hmod ▸ hleg1)
    have he_ne1 : quadCoverGalEquiv t₀ ht frob ≠ 1 := by
      rw [Ne, quadCoverGalEquiv_eq_one_iff]
      exact fun h1 ↦ hleg_ne1 (h1_iff.mp h1)
    have h_eq1 : ∀ x : Multiplicative (ZMod 2), x ≠ 1 → x = Multiplicative.ofAdd 1 := by
      decide
    have hcp_eq : c = ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 2)) := by
      obtain ⟨g, hgp⟩ := ConjClasses.mk_surjective c
      have hg1 : g ≠ 1 := fun h ↦ hc1 (by rw [← hgp, h, ← ConjClasses.one_eq_mk_one])
      rw [← hgp, h_eq1 g hg1]
    rw [h_eq1 _ he_ne1, hcp_eq]

/-- **Dèbes's proper-quotient fiber bound for `quadCoverPoly`**: for the unique proper normal
subgroup `N = ⊥ ⊴ Multiplicative (ZMod 2)` and any `t₁ ∈ [-T, T]` (`T ≥ 2`), every `t ∈ [-T, T]`
in the same `ℚ`-isomorphism fiber satisfies `(t : ℚ).squarefreePart = d`
(`d = (t₁ : ℚ).squarefreePart ≠ 0`), so `t = d * r ^ 2` with `1 ≤ r ≤ ⌊√T⌋`, bounding the fiber
cardinality by `⌊√T⌋ ≤ 2 * √T * log T`. -/
theorem hasDebesQuotientBound_quadCoverPoly :
    HasDebesQuotientBound quadCoverPoly (Multiplicative (ZMod 2)) quadCoverGalEquiv := by
  classical
  refine ⟨2, by norm_num, fun N _ hN_ne T hT t₁ ht₁ _ ↦ ?_⟩
  have hN_bot : N = ⊥ := by
    have hcard_N : Nat.card N ∣ Nat.card (Multiplicative (ZMod 2)) :=
      Subgroup.card_subgroup_dvd_card N
    rw [card_multiplicative_zmod_two] at hcard_N
    rcases (Nat.dvd_prime Nat.prime_two).mp hcard_N with h1 | h2
    · exact Subgroup.card_eq_one.mp h1
    · exact absurd
        (Subgroup.eq_top_of_card_eq N (h2.trans card_multiplicative_zmod_two.symm))
        hN_ne
  have hnsq₁ : ¬ IsSquare (t₁ : ℚ) := (quadCoverPoly_hasGaloisSpecialization_iff t₁).mp ht₁
  have ht₁_ne : t₁ ≠ 0 := fun h0 ↦ hnsq₁ ⟨0, by simp [h0]⟩
  let _ : FiniteDimensional ℚ (specSplittingField quadCoverPoly t₁) :=
    finiteDimensional_specSplittingField quadCoverPoly t₁
  let _ : NumberField (specSplittingField quadCoverPoly t₁) :=
    NumberField.of_module_finite ℚ (specSplittingField quadCoverPoly t₁)
  obtain ⟨θ₁, c₁, hc₁_ne, ht₁_eq, hsf₁, hmin₁, _⟩ :=
    specSplittingField_presentation_of_squarefreePart ht₁_ne hnsq₁
  set d : ℤ := (t₁ : ℚ).squarefreePart
  have hd_ne : d ≠ 0 := fun h0 ↦ ht₁_ne (by simpa [h0] using ht₁_eq)
  have htop : ∀ {s : ℤ} (hs : HasGaloisSpecialization quadCoverPoly (Multiplicative (ZMod 2)) s),
      IntermediateField.fixedField (N.comap (quadCoverGalEquiv s hs).toMonoidHom) = ⊤ := by
    intro s hs
    rw [show N.comap (quadCoverGalEquiv s hs).toMonoidHom = ⊥ by rw [hN_bot]; ext σ; simp]
    exact IntermediateField.fixedField_bot
  let fiber : Finset ℤ :=
    (Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
      ∃ ht : HasGaloisSpecialization quadCoverPoly (Multiplicative (ZMod 2)) t,
        Nonempty
          (IntermediateField.fixedField (N.comap (quadCoverGalEquiv t ht).toMonoidHom) ≃ₐ[ℚ]
            IntermediateField.fixedField
              (N.comap (quadCoverGalEquiv t₁ ht₁).toMonoidHom)))
  have hsub :
      fiber ⊆ (Finset.Icc 1 (Nat.sqrt T)).image (fun r : ℕ ↦ d * (r : ℤ) ^ 2) := by
    intro t ht_mem
    simp only [fiber, Finset.mem_filter, Finset.mem_Icc] at ht_mem
    rcases ht_mem with ⟨⟨ht_lo, ht_hi⟩, ht, ⟨eqv⟩⟩
    have ht_abs : t.natAbs ≤ T := by omega
    have hnsq : ¬ IsSquare (t : ℚ) := (quadCoverPoly_hasGaloisSpecialization_iff t).mp ht
    have ht_ne : t ≠ 0 := fun h0 ↦ hnsq ⟨0, by simp [h0]⟩
    let _ : FiniteDimensional ℚ (specSplittingField quadCoverPoly t) :=
      finiteDimensional_specSplittingField quadCoverPoly t
    let _ : NumberField (specSplittingField quadCoverPoly t) :=
      NumberField.of_module_finite ℚ (specSplittingField quadCoverPoly t)
    obtain ⟨θ, m, hm_ne, htm, hsf, hmin, _⟩ :=
      specSplittingField_presentation_of_squarefreePart ht_ne hnsq
    have eqvE : specSplittingField quadCoverPoly t ≃ₐ[ℚ] specSplittingField quadCoverPoly t₁ :=
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq (htop ht).symm)).trans
        (eqv.trans ((IntermediateField.equivOfEq (htop ht₁)).trans IntermediateField.topEquiv))
    have hdim : Module.finrank ℚ (specSplittingField quadCoverPoly t) = 2 :=
      quadCoverSpec_finrank_eq_two hnsq
    have hdim₁ : Module.finrank ℚ (specSplittingField quadCoverPoly t₁) = 2 :=
      quadCoverSpec_finrank_eq_two hnsq₁
    have hsf_eq : (t : ℚ).squarefreePart = d :=
      (NumberField.nonempty_algEquiv_iff_of_squarefree hdim hdim₁ hmin hmin₁ hsf hsf₁).mp ⟨eqvE⟩
    have htd : t = d * m ^ 2 := hsf_eq ▸ htm
    let r : ℕ := m.natAbs
    have hr_pos : 1 ≤ r := Int.natAbs_pos.mpr hm_ne
    have htr : t = d * (r : ℤ) ^ 2 := by
      have hm_sq : (r : ℤ) ^ 2 = m ^ 2 := by simp [r, sq]
      rw [htd, hm_sq]
    have hr_le : r ≤ Nat.sqrt T := by
      rw [Nat.le_sqrt]
      have htd_abs : d.natAbs * (r * r) = t.natAbs := by
        have h1 : t = d * ((r * r : ℕ) : ℤ) := by
          simpa [Nat.cast_mul, sq] using htr
        rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
      have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd_ne
      exact (Nat.le_mul_of_pos_left (r * r) hd_pos).trans (htd_abs.symm ▸ ht_abs)
    exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, htr.symm⟩
  have hcard_le : fiber.card ≤ Nat.sqrt T := by
    calc fiber.card
        ≤ ((Finset.Icc 1 (Nat.sqrt T)).image (fun r : ℕ ↦ d * (r : ℤ) ^ 2)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (Nat.sqrt T)).card := Finset.card_image_le
      _ = Nat.sqrt T := by simp
  have hsqrt_le : (Nat.sqrt T : ℝ) ≤ Real.sqrt T := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast Nat.sqrt_le' T
  have hcardR : (fiber.card : ℝ) ≤ (Nat.sqrt T : ℝ) := by exact_mod_cast hcard_le
  have hhalf_le_log : (1 / 2 : ℝ) ≤ Real.log (T : ℝ) := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_le : Real.log 2 ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hT)
    linarith
  have hbound_fiber : (fiber.card : ℝ) ≤ 2 * Real.sqrt T * Real.log (T : ℝ) := by
    calc (fiber.card : ℝ)
        ≤ (Nat.sqrt T : ℝ) := hcardR
      _ ≤ Real.sqrt T := hsqrt_le
      _ = 2 * Real.sqrt T * (1 / 2) := by ring
      _ ≤ 2 * Real.sqrt T * Real.log (T : ℝ) :=
          mul_le_mul_of_nonneg_left hhalf_le_log (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  convert hbound_fiber

/-! ### 4. Negative Witness for `HasCohenThinSetBound` -/

/-- **Negative witness**: the linear polynomial `Polynomial.X : (ℤ[X])[X]` never has Galois group
`Multiplicative (ZMod 2)` upon specialization (its splitting field is always `ℚ`), so it fails
`HasCohenThinSetBound (Multiplicative (ZMod 2))`. -/
theorem not_hasCohenThinSetBound_X :
    ¬ HasCohenThinSetBound (Polynomial.X : (ℤ[X])[X]) (Multiplicative (ZMod 2)) := by
  classical
  intro h
  rcases h with ⟨C, hC, hbound⟩
  have hfail : ∀ t₀ : ℤ,
      ¬ HasGaloisSpecialization (Polynomial.X : (ℤ[X])[X]) (Multiplicative (ZMod 2)) t₀ := by
    intro t₀ ⟨_, ⟨e⟩⟩
    have hspec : specRat (Polynomial.X : (ℤ[X])[X]) t₀ = Polynomial.X := by simp [specRat_def]
    have hroot : (specRat (Polynomial.X : (ℤ[X])[X]) t₀).rootSet (AlgebraicClosure ℚ) =
        {(0 : AlgebraicClosure ℚ)} := by
      ext x; rw [hspec, Polynomial.mem_rootSet_of_ne Polynomial.X_ne_zero]; simp
    have hbot : specSplittingField (Polynomial.X : (ℤ[X])[X]) t₀ = ⊥ := by
      rw [specSplittingField_def, hroot, IntermediateField.adjoin_zero]
    have hdeg_gal : Nat.card (specSplittingField (Polynomial.X : (ℤ[X])[X]) t₀ ≃ₐ[ℚ]
        specSplittingField (Polynomial.X : (ℤ[X])[X]) t₀) = 1 := by
      have heqv : (specSplittingField (Polynomial.X : (ℤ[X])[X]) t₀) ≃ₐ[ℚ] ℚ :=
        (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ))
      rw [Nat.card_congr (AlgEquiv.autCongr heqv).toEquiv, IsGalois.card_aut_eq_finrank,
        Module.finrank_self]
    have := Nat.card_congr e.toEquiv
    have := card_multiplicative_zmod_two
    omega
  have hlarge : ∃ T : ℕ, 2 ≤ T ∧ C * Real.sqrt T * Real.log T < T := by
    let B : ℝ := 4 * C + 8
    obtain ⟨N, hN⟩ := exists_nat_gt (B ^ 4)
    let T := max 2 N
    have hT2 : 2 ≤ T := le_max_left 2 N
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hpow4_T : ((T : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) = (T : ℝ) := by
      rw [← Real.rpow_mul hT_pos.le]; norm_num
    have hlog_bound : Real.log T ≤ 4 * (T : ℝ) ^ (1 / 4 : ℝ) := by
      have hpos : (0 : ℝ) < (T : ℝ) ^ (1 / 4 : ℝ) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hpos
      have hlog4 : Real.log (T : ℝ) = 4 * Real.log ((T : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [← Real.log_rpow hpos 4, hpow4_T]
      linarith
    have hT_quarter : B < (T : ℝ) ^ (1 / 4 : ℝ) := by
      have hTB : B ^ 4 < (T : ℝ) := hN.trans_le (by exact_mod_cast le_max_right 2 N)
      refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
      calc B ^ 4 < (T : ℝ) := hTB
        _ = ((T : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
    have hT34 : (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) = (T : ℝ) := by
      rw [← Real.rpow_add hT_pos]; norm_num
    have h_sqrt_quarter : Real.sqrt T * (T : ℝ) ^ (1 / 4 : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]; norm_num
    refine ⟨T, hT2, ?_⟩
    calc C * Real.sqrt T * Real.log T
        ≤ C * Real.sqrt T * (4 * (T : ℝ) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left
          hlog_bound (mul_nonneg hC.le (Real.sqrt_nonneg _))
      _ = (4 * C) * (Real.sqrt T * (T : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = (4 * C) * (T : ℝ) ^ (3 / 4 : ℝ) := by rw [h_sqrt_quarter]
      _ < B * (T : ℝ) ^ (3 / 4 : ℝ) :=
          mul_lt_mul_of_pos_right (by dsimp [B]; linarith) (by positivity)
      _ < (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) :=
          mul_lt_mul_of_pos_right hT_quarter (by positivity)
      _ = (T : ℝ) := by rw [mul_comm, hT34]
  obtain ⟨T, hT2, hT_lt⟩ := hlarge
  have hb := hbound T hT2
  dsimp only at hb
  let bad := (Finset.Icc (-(T : ℤ)) T).filter
    (fun t₀ : ℤ ↦ ¬ HasGaloisSpecialization (Polynomial.X : (ℤ[X])[X]) (Multiplicative (ZMod 2)) t₀)
  have hsub : Finset.Icc (1 : ℤ) T ⊆ bad := by
    intro t₀ ht₀
    rw [Finset.mem_filter, Finset.mem_Icc]
    rw [Finset.mem_Icc] at ht₀
    exact ⟨⟨by omega, ht₀.2⟩, hfail t₀⟩
  have hIcc : (Finset.Icc (1 : ℤ) T).card = T := by
    rw [Int.card_Icc]
    omega
  have hcard_ge : (T : ℝ) ≤ (bad.card : ℝ) := by
    exact_mod_cast (hIcc ▸ Finset.card_le_card hsub : T ≤ bad.card)
  have hb' : (bad.card : ℝ) ≤ C * Real.sqrt T * Real.log T := by
    convert hb
  linarith

end PaperLib
