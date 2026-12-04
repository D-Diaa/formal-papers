module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumberTheory.NumberField.QuadraticGaloisWitness
public import PaperLib.NumberTheory.NumberField.RegularSpecialization
public import PaperLib.NumberTheory.NumberField.SerreDebesSpecialization
public import PaperLib.NumberTheory.Sieve.CohenHilbertIrreducibility

import PaperLib.NumberTheory.ClassFieldHecke.ArtinExtremeValues
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.FieldTheory.RatFunc.Valuation
import TauCeti.NumberTheory.NumberField.Frobenius

/-!
# Regular Galois Cover Specialization Pillars (Cohen, Serre, and Dèbes)

This module isolates the canonical specialization theorems for specializing integral monic regular
Galois models `f : (ℤ[X])[X]` (`PaperLib.IsRegularGaloisModel f G`) over `ℚ`, all proved
unconditionally, together with a quadratic base-case witness and hypothesis-sharpness
counterexamples:

1. **Base-case witness (`quadCoverPoly := X ^ 2 - C Polynomial.X`)**:
   `PaperLib.isRegularGaloisModel_quadCoverPoly` and
   `PaperLib.quadCoverPoly_isRegularGaloisModel_and_specializations` prove unconditionally that
   `quadCoverPoly` is a regular Galois model for `Multiplicative (ZMod 2)` and simultaneously
   satisfies Cohen's thin-set bound, Serre's Frobenius specialization, and Dèbes's proper-quotient
   and full-field bounds (exact exponent `1 / 2`).
2. **Hypothesis-sharpness counterexamples**:
   - `PaperLib.not_hasCohenThinSetBound_X_sq`: dropping `Irreducible (genericRatFunc f)`
     (separability) allows `f = X ^ 2`, which fails `HasCohenThinSetBound f G` for every group `G`.
   - `PaperLib.constQuadPoly_irreducible_and_not_isRegularExtension`,
     `PaperLib.not_hasDebesFieldBound_constQuadPoly`, and
     `PaperLib.not_hasSerreFrobeniusSpecialization_constQuadPoly`: dropping
     `Algebra.IsRegularExtension ℚ (genericRatFunc f).SplittingField` while keeping monicity,
     generic irreducibility, and `Gal(f / RatFunc ℚ) ≃* Multiplicative (ZMod 2)` allows the
     constant cover `constQuadPoly := X ^ 2 + 1`, which refutes both Dèbes's distinct-field bound
     and Serre's Frobenius specialization for every family of identifications `e`.
3. **Specialization theorems and corollaries (unconditional)**:
   - `PaperLib.IsRegularGaloisModel.hasCohenThinSetBound`: S. D. Cohen's quantitative Hilbert
     irreducibility thin-set bound (1981), proved unconditionally via
     `PaperLib.cohen_thin_set_bound_of_isRegularGaloisModel`.
   - `PaperLib.IsRegularGaloisModel.exists_hasSerreFrobenius_and_hasDebesQuotient`: P. Dèbes's
     proper-quotient distinct-specialization bound (2017, Theorem 1.3, exact exponent `1 / 2`)
     coherent with Serre's Frobenius specialization (W. Duke 2003, Proposition 3; J.-P. Serre
     2008, Ch. 3) on the same cover identifications `e`, proved unconditionally via
     `PaperLib.exists_hasSerreFrobenius_and_hasDebesQuotient_of_isRegularGaloisModel`,
     together with its consequences
     `PaperLib.IsRegularGaloisModel.exists_hasSerreFrobeniusSpecialization`,
     `PaperLib.IsRegularGaloisModel.hasDebesFieldBound`, and
     `PaperLib.IsRegularGaloisGroupRat.exists_regularGaloisModel_specialization`.

## Main definitions

* `PaperLib.constQuadPoly`: the constant non-regular quadratic cover `X ^ 2 + 1 : (ℤ[X])[X]`.

## Main results

* Unconditional theorems, witnesses, and sharpness counterexamples:
  * `PaperLib.isRegularGaloisModel_quadCoverPoly`
  * `PaperLib.quadCoverPoly_isRegularGaloisModel_and_specializations`
  * `PaperLib.not_hasCohenThinSetBound_X_sq`
  * `PaperLib.constQuadPoly_def`
  * `PaperLib.constQuadPoly_irreducible_and_not_isRegularExtension`
  * `PaperLib.not_hasDebesFieldBound_constQuadPoly`
  * `PaperLib.not_hasSerreFrobeniusSpecialization_constQuadPoly`
  * `PaperLib.IsRegularGaloisModel.hasCohenThinSetBound`
  * `PaperLib.IsRegularGaloisModel.exists_hasSerreFrobenius_and_hasDebesQuotient`
  * `PaperLib.IsRegularGaloisModel.exists_hasSerreFrobeniusSpecialization`
  * `PaperLib.IsRegularGaloisModel.hasDebesFieldBound`
  * `PaperLib.IsRegularGaloisGroupRat.exists_regularGaloisModel_specialization`

## References

* S. D. Cohen (1981), "The Distribution of Galois Groups and Hilbert's Irreducibility Theorem",
  *Proc. London Math. Soc.* (3) **43**, no. 2, 227–250 (DOI: `10.1112/plms/s3-43.2.227`).
* P. Dèbes (2017), "On the Malle conjecture and the self-twisted cover", *Israel J. Math.*
  **218**, no. 1, 101–131, Theorem 1.3 (DOI: `10.1007/s11856-017-1461-7`).
* W. Duke (2003), "Extreme Values of Artin L-Functions and Class Numbers", *Compositio Math.*
  **136**, no. 1, 103–115, Proposition 3 (DOI: `10.1023/A:1022695505997`).
* J.-P. Serre (2008), *Topics in Galois Theory*, 2nd ed., Research Notes in Mathematics **1**,
  A K Peters/CRC Press (eBook 2011; DOI: `10.1201/b10588`), Ch. 3.
* J.-P. Serre (1997), *Lectures on the Mordell–Weil Theorem*, 3rd ed., Aspects of Mathematics
  **E15**, Vieweg, Ch. 9 & Ch. 13 (DOI: `10.1007/978-3-663-10632-6`).
* G. Malle and B. H. Matzat (1999), *Inverse Galois Theory*, Springer Monographs in Mathematics,
  Springer (DOI: `10.1007/978-3-662-12123-8`).
* H. Völklein (1996), *Groups as Galois Groups: An Introduction*, Cambridge Studies in Advanced
  Mathematics **53**, Cambridge University Press (DOI: `10.1017/CBO9780511471117`).
-/

public noncomputable section

open Finset IsDedekindDomain Module NumberField Polynomial Real
open scoped BigOperators IntermediateField Nat NumberField

namespace PaperLib

/-! ### 1. Base-Case Witness and Hypothesis-Sharpness Counterexamples -/

section WitnessesAndCounterexamples

private lemma card_multiplicative_zmod_two :
    Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (Multiplicative.ofAdd (α := ZMod 2)).symm, ZMod.card]

private lemma isSplittingField_adjoinRoot_X_sq_sub_C {F : Type*} [Field F]
    {a : F} (hirr : Irreducible (X ^ 2 - C a)) :
    let _ : Fact (Irreducible (X ^ 2 - C a)) := ⟨hirr⟩
    IsSplittingField F (AdjoinRoot (X ^ 2 - C a)) (X ^ 2 - C a) := by
  let _ : Fact (Irreducible (X ^ 2 - C a)) := ⟨hirr⟩
  let r : AdjoinRoot (X ^ 2 - C a) := AdjoinRoot.root (X ^ 2 - C a)
  have hr_sq : r ^ 2 = algebraMap F (AdjoinRoot (X ^ 2 - C a)) a := by
    have h0 : aeval r (X ^ 2 - C a) = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [map_sub, map_pow, aeval_X, aeval_C] at h0
    exact sub_eq_zero.mp h0
  have hmap : (X ^ 2 - C a).map (algebraMap F (AdjoinRoot (X ^ 2 - C a))) =
      (X - C r) * (X - C (-r)) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hr_sq,
      map_pow]
    simp only [map_neg]
    ring
  refine ⟨?_, ?_⟩
  · rw [hmap]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  · rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top (f := X ^ 2 - C a)]
    refine Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ?_)
    rw [mem_rootSet_of_ne (monic_X_pow_sub_C a two_ne_zero).ne_zero,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

private lemma isRegularExtension_adjoinRoot_X_sq_sub_X (K : Type) [Field K]
    [Fact (Irreducible (X ^ 2 - C (RatFunc.X : RatFunc K)))] :
    Algebra.IsRegularExtension K (AdjoinRoot (X ^ 2 - C (RatFunc.X : RatFunc K))) := by
  let p : (RatFunc K)[X] := X ^ 2 - C (RatFunc.X : RatFunc K)
  let y : RatFunc K := RatFunc.X
  have hy2_trans : Transcendental K (y ^ 2) := by
    intro ⟨P, hP0, hPy⟩
    apply RatFunc.transcendental_X (K := K)
    refine ⟨P.comp (X ^ 2), ?_, ?_⟩
    · intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
      by_cases hPdeg : P.natDegree = 0
      · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hPdeg
        exact hP0 (by simpa using h0)
      · omega
    · simpa only [Polynomial.aeval_comp, map_pow, aeval_X, ← RatFunc.algebraMap_eq_C] using hPy
  let ι_RF_sub : RatFunc K ≃ₐ[K] (K⟮y ^ 2⟯ : IntermediateField K (RatFunc K)) :=
    RatFunc.algEquivOfTranscendental (y ^ 2) hy2_trans
  let ι_RF : RatFunc K →ₐ[K] RatFunc K := (IntermediateField.val _).comp ι_RF_sub.toAlgHom
  have hι_X : ι_RF RatFunc.X = y ^ 2 := by
    simp [ι_RF, ι_RF_sub, RatFunc.algEquivOfTranscendental_X]
  have hp_lift : eval₂ ι_RF.toRingHom y p = 0 := by simp [p, hι_X, y]
  let f_E : AdjoinRoot p →ₐ[K] RatFunc K :=
    { toRingHom := AdjoinRoot.lift ι_RF.toRingHom y hp_lift
      commutes' := fun q ↦ by
        rw [IsScalarTower.algebraMap_apply K (RatFunc K) (AdjoinRoot p), AdjoinRoot.algebraMap_eq]
        change (AdjoinRoot.lift ι_RF.toRingHom y hp_lift)
          (AdjoinRoot.of p (algebraMap K (RatFunc K) q)) = _
        rw [AdjoinRoot.lift_of]
        exact ι_RF.commutes q }
  have hf_surj : Function.Surjective f_E := fun w ↦ by
    have hrange : (K⟮y⟯ : IntermediateField K (RatFunc K)) ≤ f_E.fieldRange := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨AdjoinRoot.root p, AdjoinRoot.lift_root hp_lift⟩
    exact hrange (RatFunc.adjoin_X (K := K) ▸ IntermediateField.mem_top)
  exact (AlgEquiv.ofBijective f_E ⟨f_E.injective, hf_surj⟩).symm.isRegularExtension

/-- **Positive witness**: `quadCoverPoly := X ^ 2 - C Polynomial.X` is an integral monic
regular Galois model for `Multiplicative (ZMod 2)`. -/
theorem isRegularGaloisModel_quadCoverPoly :
    IsRegularGaloisModel quadCoverPoly (Multiplicative (ZMod 2)) := by
  have hgen : genericRatFunc quadCoverPoly = X ^ 2 - C (RatFunc.X : RatFunc ℚ) := by
    rw [quadCoverPoly_def, map_sub, map_pow, genericRatFunc_X, genericRatFunc_C_X]
  have hirr_q : Irreducible (X ^ 2 - C (RatFunc.X : RatFunc ℚ)) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two
      (fun b ↦ TauCeti.ratFunc_pow_ne_X (K := ℚ) one_lt_two b)
  have hirr : Irreducible (genericRatFunc quadCoverPoly) := hgen ▸ hirr_q
  let p : (RatFunc ℚ)[X] := genericRatFunc quadCoverPoly
  let q0 : (RatFunc ℚ)[X] := X ^ 2 - C (RatFunc.X : RatFunc ℚ)
  let _ : Fact (Irreducible q0) := ⟨hirr_q⟩
  have : IsSplittingField (RatFunc ℚ) (AdjoinRoot q0) q0 :=
    isSplittingField_adjoinRoot_X_sq_sub_C hirr_q
  have : IsSplittingField (RatFunc ℚ) p.SplittingField q0 := by
    rw [show q0 = p from hgen.symm]
    exact inferInstance
  let ψ0 : AdjoinRoot q0 ≃ₐ[RatFunc ℚ] p.SplittingField :=
    (IsSplittingField.algEquiv (AdjoinRoot q0) q0).trans
      (IsSplittingField.algEquiv p.SplittingField q0).symm
  let instAlgQ : Algebra ℚ (AdjoinRoot q0) :=
    @AdjoinRoot.instAlgebra (RatFunc ℚ) ℚ _ q0 _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
  have hreg_q0 : @Algebra.IsRegularExtension ℚ (AdjoinRoot q0) _ _ instAlgQ :=
    isRegularExtension_adjoinRoot_X_sq_sub_X ℚ
  let ψQ : @AlgEquiv ℚ (AdjoinRoot q0) p.SplittingField _ _ _ instAlgQ _ :=
    @AlgEquiv.ofRingEquiv ℚ (AdjoinRoot q0) p.SplittingField _ _ _ instAlgQ _
      (f := ψ0.toRingEquiv) (fun r ↦
        congrFun (congrArg DFunLike.coe (Subsingleton.elim
          (ψ0.toRingEquiv.toRingHom.comp (@algebraMap ℚ (AdjoinRoot q0) _ _ instAlgQ))
          (algebraMap ℚ p.SplittingField))) r)
  have hreg : Algebra.IsRegularExtension ℚ p.SplittingField :=
    @AlgEquiv.isRegularExtension ℚ (AdjoinRoot q0) p.SplittingField _ _ _ instAlgQ _ ψQ hreg_q0
  have : FiniteDimensional (RatFunc ℚ) p.SplittingField :=
    IsSplittingField.finiteDimensional p.SplittingField p
  have : IsGalois (RatFunc ℚ) p.SplittingField :=
    IsGalois.of_separable_splitting_field hirr.separable
  have hdim_q0 : Module.finrank (RatFunc ℚ) (AdjoinRoot q0) = 2 := by
    rw [(AdjoinRoot.powerBasis hirr_q.ne_zero).finrank, AdjoinRoot.powerBasis_dim hirr_q.ne_zero,
      natDegree_X_pow_sub_C]
  have hcard : Nat.card (p.SplittingField ≃ₐ[RatFunc ℚ] p.SplittingField) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, ← LinearEquiv.finrank_eq ψ0.toLinearEquiv, hdim_q0]
  exact ⟨quadCoverPoly_monic, hirr, hreg,
    ⟨mulEquivOfPrimeCardEq (p := 2) hcard card_multiplicative_zmod_two⟩⟩

/-- **Base-case synthesis for `C₂`**: `quadCoverPoly` is a regular Galois model for
`Multiplicative (ZMod 2)` and simultaneously satisfies Cohen's thin-set bound, Serre's Frobenius
specialization, and Dèbes's proper-quotient and full-field bounds. -/
theorem quadCoverPoly_isRegularGaloisModel_and_specializations :
    IsRegularGaloisModel quadCoverPoly (Multiplicative (ZMod 2)) ∧
      HasCohenThinSetBound quadCoverPoly (Multiplicative (ZMod 2)) ∧
      HasSerreFrobeniusSpecialization quadCoverPoly (Multiplicative (ZMod 2)) quadCoverGalEquiv ∧
      HasDebesQuotientBound quadCoverPoly (Multiplicative (ZMod 2)) quadCoverGalEquiv ∧
      HasDebesFieldBound quadCoverPoly (Multiplicative (ZMod 2)) :=
  ⟨isRegularGaloisModel_quadCoverPoly, hasCohenThinSetBound_quadCoverPoly,
    hasSerreFrobeniusSpecialization_quadCoverPoly, hasDebesQuotientBound_quadCoverPoly,
    hasDebesQuotientBound_quadCoverPoly.hasDebesFieldBound⟩

private lemma exists_nat_mul_sqrt_log_lt {C : ℝ} (hC : 0 < C) :
    ∃ T : ℕ, 2 ≤ T ∧ C * Real.sqrt T * Real.log T < T := by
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

/-- **Sharpness counterexample (inseparable polynomial)**: dropping
`Irreducible (genericRatFunc f)` allows the monic polynomial `X ^ 2 : (ℤ[X])[X]`, which fails
`HasCohenThinSetBound f G` for every group `G`. -/
theorem not_hasCohenThinSetBound_X_sq (G : Type*) [Group G] :
    ¬ HasCohenThinSetBound (X ^ 2 : (ℤ[X])[X]) G := by
  classical
  rintro ⟨C, hC, hbound⟩
  have hfail : ∀ t₀ : ℤ, ¬ HasGaloisSpecialization (X ^ 2 : (ℤ[X])[X]) G t₀ := by
    intro t₀ ⟨hsep, _⟩
    have hspec : specRat (X ^ 2 : (ℤ[X])[X]) t₀ = X ^ 2 := by
      simp [specRat_def, specializeInt_def]
    rw [hspec] at hsep
    exact not_isUnit_X (hsep.squarefree X (by simp [sq]))
  obtain ⟨T, hT2, hT_lt⟩ := exists_nat_mul_sqrt_log_lt hC
  have hb := hbound T hT2
  dsimp only at hb
  let bad := (Finset.Icc (-(T : ℤ)) T).filter
    (fun t₀ : ℤ ↦ ¬ HasGaloisSpecialization (X ^ 2 : (ℤ[X])[X]) G t₀)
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

/-- The constant quadratic cover `X ^ 2 + 1 : (ℤ[X])[X]`, whose generic splitting field
`ℚ(i)(t)` over `RatFunc ℚ` is irreducible of Galois group `C₂` yet fails geometric regularity over
`ℚ`. -/
def constQuadPoly : (ℤ[X])[X] := X ^ 2 + 1

/-- Definitional unfolding of `PaperLib.constQuadPoly`. -/
theorem constQuadPoly_def : constQuadPoly = X ^ 2 + 1 := by rfl

private lemma constQuadPoly_monic : constQuadPoly.Monic :=
  (monic_X_pow 2).add_of_left (by simp)

private lemma constQuadPoly_specRat (t₀ : ℤ) : specRat constQuadPoly t₀ = X ^ 2 + 1 := by
  simp [constQuadPoly, specRat_def, specializeInt_def]

private lemma constQuadPoly_specSplittingField_eq (t₀ : ℤ) :
    specSplittingField constQuadPoly t₀ = specSplittingField constQuadPoly 0 := by
  rw [specSplittingField_def, specSplittingField_def, constQuadPoly_specRat, constQuadPoly_specRat]

private lemma rat_X_sq_add_one_irreducible : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  have heq : (X ^ 2 + 1 : ℚ[X]) = X ^ 2 - C (-1 : ℚ) := by
    simp only [map_neg, map_one, sub_neg_eq_add]
  rw [heq]
  exact irreducible_X_pow_sub_C_of_prime Nat.prime_two fun q hq ↦ by nlinarith

private lemma constQuadPoly_hasGaloisSpecialization (t₀ : ℤ) :
    HasGaloisSpecialization constQuadPoly (Multiplicative (ZMod 2)) t₀ := by
  have hirr : Irreducible (specRat constQuadPoly t₀) := by
    rw [constQuadPoly_specRat]
    exact rat_X_sq_add_one_irreducible
  refine ⟨hirr.separable, ?_⟩
  let q0 : ℚ[X] := X ^ 2 - C (-1 : ℚ)
  have hq0_eq : specRat constQuadPoly t₀ = q0 := by
    rw [constQuadPoly_specRat]
    simp only [q0, map_neg, map_one, sub_neg_eq_add]
  have hirr_q0 : Irreducible q0 := hq0_eq ▸ hirr
  let _ : Fact (Irreducible q0) := ⟨hirr_q0⟩
  let E₀ := AdjoinRoot q0
  have : IsSplittingField ℚ E₀ q0 := isSplittingField_adjoinRoot_X_sq_sub_C hirr_q0
  have : IsSplittingField ℚ (specSplittingField constQuadPoly t₀) q0 :=
    hq0_eq ▸ isSplittingField_specSplittingField constQuadPoly t₀
  let ψ : E₀ ≃ₐ[ℚ] specSplittingField constQuadPoly t₀ :=
    (IsSplittingField.algEquiv E₀ q0).trans
      (IsSplittingField.algEquiv (specSplittingField constQuadPoly t₀) q0).symm
  let _ : FiniteDimensional ℚ (specSplittingField constQuadPoly t₀) :=
    finiteDimensional_specSplittingField constQuadPoly t₀
  have : IsGalois ℚ (specSplittingField constQuadPoly t₀) :=
    isGalois_specSplittingField hirr.separable
  have hdim : Module.finrank ℚ E₀ = 2 := by
    rw [(AdjoinRoot.powerBasis hirr_q0.ne_zero).finrank, AdjoinRoot.powerBasis_dim hirr_q0.ne_zero,
      natDegree_X_pow_sub_C]
  have hcard :
      Nat.card (specSplittingField constQuadPoly t₀ ≃ₐ[ℚ] specSplittingField constQuadPoly t₀) =
        2 := by
    rw [IsGalois.card_aut_eq_finrank, ← LinearEquiv.finrank_eq ψ.toLinearEquiv, hdim]
  exact ⟨mulEquivOfPrimeCardEq (p := 2) hcard card_multiplicative_zmod_two⟩

/-- **Hypothesis-independence witness (`constQuadPoly := X ^ 2 + 1`)**:
`constQuadPoly` is monic in `X`, irreducible in `(RatFunc ℚ)[X]`, and has generic Galois group
isomorphic to `Multiplicative (ZMod 2)`, yet fails `Algebra.IsRegularExtension ℚ` on its generic
splitting field because `i` is algebraic over `ℚ`. -/
theorem constQuadPoly_irreducible_and_not_isRegularExtension :
    constQuadPoly.Monic ∧
      Irreducible (genericRatFunc constQuadPoly) ∧
      Nonempty (((genericRatFunc constQuadPoly).SplittingField ≃ₐ[RatFunc ℚ]
        (genericRatFunc constQuadPoly).SplittingField) ≃* Multiplicative (ZMod 2)) ∧
      ¬ Algebra.IsRegularExtension ℚ (genericRatFunc constQuadPoly).SplittingField := by
  have hgen : genericRatFunc constQuadPoly = X ^ 2 + 1 := by simp [constQuadPoly]
  let q0 : (RatFunc ℚ)[X] := X ^ 2 - C (-1 : RatFunc ℚ)
  have hgen_sub : genericRatFunc constQuadPoly = q0 := by
    rw [hgen]; simp only [q0, map_neg, map_one, sub_neg_eq_add]
  have hirr_q0 : Irreducible q0 := by
    refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
    have hd_ne : algebraMap ℚ[X] (RatFunc ℚ) b.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero b)
    have hdiv : b = algebraMap ℚ[X] (RatFunc ℚ) b.num / algebraMap ℚ[X] (RatFunc ℚ) b.denom :=
      (RatFunc.num_div_denom b).symm
    have heq_rf :
        algebraMap ℚ[X] (RatFunc ℚ) (b.num ^ 2) =
          algebraMap ℚ[X] (RatFunc ℚ) (-b.denom ^ 2) := by
      rw [map_pow, map_neg, map_pow]
      have hsq : (algebraMap ℚ[X] (RatFunc ℚ) b.num / algebraMap ℚ[X] (RatFunc ℚ) b.denom) ^ 2 =
          -1 := hdiv ▸ hb
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hd_ne)] at hsq
      linear_combination hsq
    have heq_poly : b.num ^ 2 = -b.denom ^ 2 := RatFunc.algebraMap_injective ℚ heq_rf
    have hlc := congrArg Polynomial.leadingCoeff heq_poly
    rw [leadingCoeff_pow, leadingCoeff_neg, leadingCoeff_pow,
      (RatFunc.monic_denom b).leadingCoeff, one_pow] at hlc
    nlinarith
  have hirr : Irreducible (genericRatFunc constQuadPoly) := hgen_sub ▸ hirr_q0
  let p : (RatFunc ℚ)[X] := genericRatFunc constQuadPoly
  let _ : Fact (Irreducible q0) := ⟨hirr_q0⟩
  let E₀ := AdjoinRoot q0
  have : IsSplittingField (RatFunc ℚ) E₀ q0 := isSplittingField_adjoinRoot_X_sq_sub_C hirr_q0
  have : IsSplittingField (RatFunc ℚ) p.SplittingField q0 := by
    rw [show q0 = p from hgen_sub.symm]
    exact inferInstance
  let ψ : E₀ ≃ₐ[RatFunc ℚ] p.SplittingField :=
    (IsSplittingField.algEquiv E₀ q0).trans
      (IsSplittingField.algEquiv p.SplittingField q0).symm
  have : FiniteDimensional (RatFunc ℚ) p.SplittingField :=
    IsSplittingField.finiteDimensional p.SplittingField p
  have : IsGalois (RatFunc ℚ) p.SplittingField :=
    IsGalois.of_separable_splitting_field hirr.separable
  have hdim_E₀ : Module.finrank (RatFunc ℚ) E₀ = 2 := by
    rw [(AdjoinRoot.powerBasis hirr_q0.ne_zero).finrank, AdjoinRoot.powerBasis_dim hirr_q0.ne_zero,
      natDegree_X_pow_sub_C]
  have hcard : Nat.card (p.SplittingField ≃ₐ[RatFunc ℚ] p.SplittingField) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, ← LinearEquiv.finrank_eq ψ.toLinearEquiv, hdim_E₀]
  refine ⟨constQuadPoly_monic, hirr,
    ⟨mulEquivOfPrimeCardEq (p := 2) hcard card_multiplicative_zmod_two⟩, fun hreg ↦ ?_⟩
  let r : p.SplittingField := ψ (AdjoinRoot.root q0)
  have hr_sq : r ^ 2 + 1 = 0 := by
    have h0 : aeval (AdjoinRoot.root q0) q0 = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    change aeval (AdjoinRoot.root q0) (X ^ 2 - C (-1 : RatFunc ℚ)) = 0 at h0
    rw [map_sub, map_pow, aeval_X, aeval_C, map_neg, map_one, sub_neg_eq_add] at h0
    have hψ0 := congrArg ψ h0
    rw [map_add, map_pow, map_one, map_zero] at hψ0
    exact hψ0
  have halg : IsAlgebraic ℚ r :=
    ⟨X ^ 2 + 1, rat_X_sq_add_one_irreducible.ne_zero, by
      simpa only [map_add, map_pow, map_one, aeval_X] using hr_sq⟩
  obtain ⟨q, hq⟩ := hreg.mem_range_algebraMap_of_isAlgebraic halg
  have hq_sq : q ^ 2 + 1 = 0 := by
    apply FaithfulSMul.algebraMap_injective ℚ p.SplittingField
    rw [map_add, map_pow, map_one, hq, hr_sq, map_zero]
  nlinarith

/-- **Sharpness counterexample for Dèbes's theorem**: without geometric regularity
(`Algebra.IsRegularExtension ℚ`), the monic irreducible `C₂`-cover `constQuadPoly := X ^ 2 + 1`
specializes to the single field `ℚ(i)` at every `t₀ : ℤ` and fails `HasDebesFieldBound`. -/
theorem not_hasDebesFieldBound_constQuadPoly :
    ¬ HasDebesFieldBound constQuadPoly (Multiplicative (ZMod 2)) := by
  classical
  rintro ⟨C, hC, hbound⟩
  obtain ⟨T, hT2, hT_lt⟩ := exists_nat_mul_sqrt_log_lt hC
  have h0_le : |(0 : ℤ)| ≤ (T : ℤ) := by simp
  have hb := hbound T hT2 0 h0_le (constQuadPoly_hasGaloisSpecialization 0)
  dsimp only at hb
  let fiber := (Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
    HasGaloisSpecialization constQuadPoly (Multiplicative (ZMod 2)) t ∧
      Nonempty (specSplittingField constQuadPoly t ≃ₐ[ℚ] specSplittingField constQuadPoly 0))
  have hsub : Finset.Icc (1 : ℤ) T ⊆ fiber := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc]
    rw [Finset.mem_Icc] at ht
    exact ⟨⟨by omega, ht.2⟩, constQuadPoly_hasGaloisSpecialization t,
      ⟨IntermediateField.equivOfEq (constQuadPoly_specSplittingField_eq t)⟩⟩
  have hIcc : (Finset.Icc (1 : ℤ) T).card = T := by
    rw [Int.card_Icc]
    omega
  have hcard_ge : (T : ℝ) ≤ (fiber.card : ℝ) := by
    exact_mod_cast (hIcc ▸ Finset.card_le_card hsub : T ≤ fiber.card)
  have hb' : (fiber.card : ℝ) ≤ C * Real.sqrt T * Real.log T := by
    convert hb
  linarith

private lemma zmod_two_eq_zero_or_one (y : ZMod 2) : y = 0 ∨ y = 1 := by
  rcases y with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma multiplicative_zmod_two_eq_one_or_ofAdd_one (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd x) with h | h
  · left
    exact Multiplicative.toAdd.injective h
  · right
    exact Multiplicative.toAdd.injective h

private lemma mulEquiv_multiplicative_zmod_two_unique {H : Type*} [Group H]
    (φ₁ φ₂ : H ≃* Multiplicative (ZMod 2)) : φ₁ = φ₂ := by
  have haut : ∀ α : Multiplicative (ZMod 2) ≃* Multiplicative (ZMod 2),
      ∀ x : Multiplicative (ZMod 2), α x = x := by
    intro α x
    rcases multiplicative_zmod_two_eq_one_or_ofAdd_one x with rfl | rfl
    · exact map_one α
    · rcases multiplicative_zmod_two_eq_one_or_ofAdd_one (α (Multiplicative.ofAdd 1)) with h1 | h1
      · exfalso
        have hinj := α.injective (h1.trans (map_one α).symm)
        exact absurd hinj (by decide)
      · exact h1
  ext σ
  have h := haut (φ₂.symm.trans φ₁) (φ₂ σ)
  simpa using h

private lemma serreFrobAt_of_specEq {G : Type*} [Group G]
    (E : IntermediateField ℚ (AlgebraicClosure ℚ))
    {t : ℤ} (hEq : specSplittingField constQuadPoly t = E)
    (et : (specSplittingField constQuadPoly t ≃ₐ[ℚ] specSplittingField constQuadPoly t) ≃* G)
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)}
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (frob : E ≃ₐ[ℚ] E)
    (hfrob :
      let _ := (hEq ▸ finiteDimensional_specSplittingField constQuadPoly t :
        FiniteDimensional ℚ E)
      let _ := NumberField.of_module_finite ℚ E
      IsArithFrobAt (𝓞 ℚ) frob Q.asIdeal)
    {cg : ConjClasses G}
    (hserre :
      let _ := finiteDimensional_specSplittingField constQuadPoly t
      let _ := NumberField.of_module_finite ℚ (specSplittingField constQuadPoly t)
      let _ := isGalois_specSplittingField (constQuadPoly_hasGaloisSpecialization t).1
      ∀ (Q' : HeightOneSpectrum (𝓞 (specSplittingField constQuadPoly t)))
        [Q'.asIdeal.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 ℚ) Q'.asIdeal ∧
        ∀ (frob' : specSplittingField constQuadPoly t ≃ₐ[ℚ] specSplittingField constQuadPoly t),
          IsArithFrobAt (𝓞 ℚ) frob' Q'.asIdeal → ConjClasses.mk (et frob') = cg) :
    ∃ ψ : (E ≃ₐ[ℚ] E) ≃* G, ConjClasses.mk (ψ frob) = cg := by
  subst hEq
  exact ⟨et, (hserre Q).2 frob hfrob⟩

/-- **Sharpness counterexample for Serre's Frobenius specialization**: without geometric
regularity (`Algebra.IsRegularExtension ℚ`), the constant cover `constQuadPoly := X ^ 2 + 1`
fails `HasSerreFrobeniusSpecialization` for every family of Galois identifications `e`. -/
theorem not_hasSerreFrobeniusSpecialization_constQuadPoly
    (e : ∀ t₀ : ℤ, HasGaloisSpecialization constQuadPoly (Multiplicative (ZMod 2)) t₀ →
      (specSplittingField constQuadPoly t₀ ≃ₐ[ℚ] specSplittingField constQuadPoly t₀) ≃*
        Multiplicative (ZMod 2)) :
    ¬ HasSerreFrobeniusSpecialization constQuadPoly (Multiplicative (ZMod 2)) e := by
  rintro ⟨lam, hserre⟩
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max lam 2)
  have hlam : lam ≤ p := (le_max_left lam 2).trans hp_ge
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a₀, ha₀⟩ := hserre p hp hlam 1
  obtain ⟨a₁, ha₁⟩ := hserre p hp hlam (ConjClasses.mk (Multiplicative.ofAdd 1))
  let t₀ : ℤ := (a₀.val : ℤ)
  let t₁ : ℤ := (a₁.val : ℤ)
  have ht₀ : HasGaloisSpecialization constQuadPoly (Multiplicative (ZMod 2)) t₀ :=
    constQuadPoly_hasGaloisSpecialization t₀
  have ht₁ : HasGaloisSpecialization constQuadPoly (Multiplicative (ZMod 2)) t₁ :=
    constQuadPoly_hasGaloisSpecialization t₁
  have hmod₀ : (t₀ : ZMod p) = a₀ := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hmod₁ : (t₁ : ZMod p) = a₁ := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let E₀ := specSplittingField constQuadPoly 0
  let _ : FiniteDimensional ℚ E₀ := finiteDimensional_specSplittingField constQuadPoly 0
  let _ : NumberField E₀ := NumberField.of_module_finite ℚ E₀
  have : IsGalois ℚ E₀ := isGalois_specSplittingField (constQuadPoly_hasGaloisSpecialization 0).1
  let 𝔭 : HeightOneSpectrum (𝓞 ℚ) := ratPrimeIdeal p hp
  have hnorm : Ideal.absNorm 𝔭.asIdeal = p := absNorm_ratPrimeIdeal p hp
  obtain ⟨Q, hQ_under⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 E₀) 𝔭
  have : Q.asIdeal.LiesOver 𝔭.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hQ_under).symm⟩
  obtain ⟨frob, hfrob⟩ := NumberField.exists_isArithFrobAt ℚ Q.asIdeal Q.ne_bot
  obtain ⟨ψ₀, hψ₀⟩ := serreFrobAt_of_specEq E₀ (constQuadPoly_specSplittingField_eq t₀)
    (e t₀ ht₀) Q frob hfrob (ha₀ t₀ ht₀ hmod₀ 𝔭 hnorm)
  obtain ⟨ψ₁, hψ₁⟩ := serreFrobAt_of_specEq E₀ (constQuadPoly_specSplittingField_eq t₁)
    (e t₁ ht₁) Q frob hfrob (ha₁ t₁ ht₁ hmod₁ 𝔭 hnorm)
  have hψ_eq : ψ₀ = ψ₁ := mulEquiv_multiplicative_zmod_two_unique ψ₀ ψ₁
  rw [hψ_eq, hψ₁] at hψ₀
  change ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 2)) =
    ConjClasses.mk (1 : Multiplicative (ZMod 2)) at hψ₀
  have hconj := ConjClasses.mk_eq_mk_iff_isConj.mp hψ₀
  rw [isConj_iff] at hconj
  rcases hconj with ⟨g, hg⟩
  rw [mul_right_comm, mul_inv_cancel, one_mul] at hg
  exact absurd hg (by decide)

end WitnessesAndCounterexamples

/-! ### 2. Canonical Specialization Theorems and Consequences -/

section SpecializationTheorems

/-- **Cohen's quantitative Hilbert irreducibility thin-set bound**: every integral monic regular
Galois model `f : (ℤ[X])[X]` for `G` over `ℚ` satisfies `PaperLib.HasCohenThinSetBound f G`,
i.e., there exists `C > 0` such that for every `T ≥ 2`, the number of integers `t₀ ∈ [-T, T]`
failing `HasGaloisSpecialization f G t₀` is at most `C * √T * log T`.

Literature references:
- S. D. Cohen (1981), "The Distribution of Galois Groups and Hilbert's Irreducibility Theorem",
  *Proc. London Math. Soc.* (3) **43**, no. 2, 227–250 (DOI: `10.1112/plms/s3-43.2.227`);
- J.-P. Serre (1997), *Lectures on the Mordell–Weil Theorem*, 3rd ed., Aspects of Mathematics
  **E15**, Vieweg, Ch. 13 (§13.1) (DOI: `10.1007/978-3-663-10632-6`). -/
theorem IsRegularGaloisModel.hasCohenThinSetBound.{u} {f : (ℤ[X])[X]}
    {G : Type u} [Group G] (hf : IsRegularGaloisModel f G) :
    HasCohenThinSetBound f G :=
  cohen_thin_set_bound_of_isRegularGaloisModel hf

/-- **Dèbes's proper-quotient distinct-specialization bound (exact exponent `1 / 2`) coherent with
Serre's Frobenius specialization**: every integral monic regular Galois model `f : (ℤ[X])[X]` for
`G` over `ℚ` admits a family of Galois identifications `e` simultaneously satisfying
`PaperLib.HasSerreFrobeniusSpecialization f G e` and
`PaperLib.HasDebesQuotientBound f G e` (bounding each `N`-fixed-subfield isomorphism fiber in
`[-T, T]` by `C * √T * log T` for every proper normal subgroup `N ⊴ G`, `N ≠ ⊤`).

Proved unconditionally via
`PaperLib.exists_hasSerreFrobenius_and_hasDebesQuotient_of_isRegularGaloisModel`.

Literature references:
- P. Dèbes (2017), "On the Malle conjecture and the self-twisted cover", *Israel J. Math.*
  **218**, no. 1, 101–131, Theorem 1.3 (DOI: `10.1007/s11856-017-1461-7`);
- W. Duke (2003), "Extreme Values of Artin L-Functions and Class Numbers", *Compositio Math.*
  **136**, no. 1, 103–115, Proposition 3 (DOI: `10.1023/A:1022695505997`);
- J.-P. Serre (2008), *Topics in Galois Theory*, 2nd ed., Research Notes in Mathematics **1**,
  A K Peters/CRC Press (eBook 2011; DOI: `10.1201/b10588`), Ch. 3. -/
theorem IsRegularGaloisModel.exists_hasSerreFrobenius_and_hasDebesQuotient.{u}
    {f : (ℤ[X])[X]} {G : Type u} [Group G] (hf : IsRegularGaloisModel f G) :
    ∃ e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G,
      HasSerreFrobeniusSpecialization f G e ∧ HasDebesQuotientBound f G e :=
  exists_hasSerreFrobenius_and_hasDebesQuotient_of_isRegularGaloisModel hf

/-- **Serre's Frobenius specialization theorem for regular Galois covers**
(W. Duke, *Compositio Math.* **136** (2003), no. 1, 103–115, Proposition 3,
DOI: `10.1023/A:1022695505997`; J.-P. Serre, *Topics in Galois Theory*, 2nd ed., A K Peters/CRC
Press, 2008, DOI: `10.1201/b10588`, Ch. 3): every integral monic regular Galois model
`f : (ℤ[X])[X]` for `G` over `ℚ` admits a family of Galois identifications `e` satisfying
`PaperLib.HasSerreFrobeniusSpecialization f G e`. -/
theorem IsRegularGaloisModel.exists_hasSerreFrobeniusSpecialization.{u}
    {f : (ℤ[X])[X]} {G : Type u} [Group G] (hf : IsRegularGaloisModel f G) :
    ∃ e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G,
      HasSerreFrobeniusSpecialization f G e := by
  obtain ⟨e, hs, _⟩ := hf.exists_hasSerreFrobenius_and_hasDebesQuotient
  exact ⟨e, hs⟩

/-- **Dèbes's distinct-field bound for nontrivial regular Galois models**: specializing
`IsRegularGaloisModel.exists_hasSerreFrobenius_and_hasDebesQuotient` at `N = ⊥` yields
`PaperLib.HasDebesFieldBound f G` (exact exponent `1 / 2`) whenever `G` is nontrivial. -/
theorem IsRegularGaloisModel.hasDebesFieldBound.{u} {f : (ℤ[X])[X]} {G : Type u}
    [Group G] [Nontrivial G] (hf : IsRegularGaloisModel f G) :
    HasDebesFieldBound f G := by
  obtain ⟨_, _, hdeb⟩ := hf.exists_hasSerreFrobenius_and_hasDebesQuotient
  exact hdeb.hasDebesFieldBound

/-- **Bundled specialization theorem for regular Galois groups over `ℚ`**: every group `G`
satisfying `PaperLib.IsRegularGaloisGroupRat G` admits an integral monic regular Galois model
`f : (ℤ[X])[X]` together with Galois identifications `e` simultaneously satisfying Cohen's
thin-set bound, Serre's Frobenius specialization, and Dèbes's proper-quotient bound. -/
theorem IsRegularGaloisGroupRat.exists_regularGaloisModel_specialization.{u} {G : Type u}
    [Group G] (hG : IsRegularGaloisGroupRat G) :
    ∃ (f : (ℤ[X])[X])
      (e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
        (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G),
      IsRegularGaloisModel f G ∧
      HasCohenThinSetBound f G ∧
      HasSerreFrobeniusSpecialization f G e ∧
      HasDebesQuotientBound f G e := by
  obtain ⟨f, hf⟩ := (isRegularGaloisGroupRat_iff_exists_isRegularGaloisModel G).mp hG
  obtain ⟨e, hserre, hdeb⟩ := hf.exists_hasSerreFrobenius_and_hasDebesQuotient
  exact ⟨f, e, hf, hf.hasCohenThinSetBound, hserre, hdeb⟩

end SpecializationTheorems

end PaperLib
