module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.RingHom.Smooth
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.FormalLaurentField
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.FormalTubeLifting
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCorrBridge
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferential
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularKaehlerDescent
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateCuspMorphism
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete DVR Models, Local Formal-Étale Coordinates on `Y₁(M)`, and `K_f`-Descent of Differentials

This module supplies the three remaining concrete arithmetic-model ingredients needed to connect
the smooth modular curve `Y₁(M)` over `CoeffRingAtPrime f ℓ` to
`FormalTubeLifting.coleman_edixhoven_weight_two_of_laurent_kaehler` under standard Lean axioms:

1. **Concrete complete DVR `W` over `CoeffRingAtPrime f ℓ` capturing any finite set of
   `𝔽̄_ℓ`-values** (Section 1): for any weight-two newform `f : Newform N 2`, prime `ℓ`, height-one
   prime `𝔏` of `𝓞 (CoefficientField f)` over `(ℓ)`, and finite set
   `S_vals : Finset (AlgebraicClosure (ZMod ℓ))`, adjoining a primitive `(ℓ^d - 1)`-th root of
   unity to `K_f := CoefficientField f` produces a number field `K' / K_f` and a height-one prime
   `𝔏' ∣ 𝔏` whose completion `W := 𝔏'.adicCompletionIntegers K'` (inside
   `L := 𝔏'.adicCompletion K'`) is a complete discrete valuation ring over `CoeffRingAtPrime f ℓ`
   with `¬ IsUnit (ℓ : W)` and a residue-field embedding `W ⧸ 𝔪_W ↪ 𝔽̄_ℓ` whose image contains
   `S_vals` (`exists_completeDvr_over_prime_for_finset`, `exists_completeDvr_for_finset`,
   `exists_completeDvr_factoring_algHoms`).
2. **Smoothness and local formal-étale coordinates on `Y₁(M)`** (Section 2): from
   `ModularDifferential.smooth_yOne_coeffRingAtPrime` and `isAffine_yOne_coeffRingAtPrime`,
   deduces `Algebra.Smooth`, `Algebra.FormallySmooth`, and `Algebra.FinitePresentation` for the
   coordinate ring `yOneCoordRing f ℓ M := Γ((yOneCoeffRing f ℓ M).base, ⊤)`
   (`smooth_yOneCoordRing`,
   `formallySmooth_yOneCoordRing`); proves via Nakayama's lemma, splitting of projective Kähler
   differentials, and the Jacobi–Zariski exact sequence that whenever `dx` forms a `κ`-basis of
   `κ ⊗[A] Ω[A⁄R]` at a `κ`-point `P : A →ₐ[R] κ` of a smooth `R`-algebra `A`, there exists
   `g ∈ A` with `IsUnit (P g)` and `Algebra.FormallyEtale R[X] (Localization.Away g)`
   (`exists_formallyEtale_away_of_kaehler_fiber_basis`), discharging Hensel lifting and exact
   residue-disc tube pullbacks (`exists_hensel_chart_of_smooth_kaehler_fiber`,
   `kaehler_tube_pullback_of_smooth_kaehler_fiber`, `kaehler_tube_pullback_yOneCoordRing`).
3. **Linear-algebra descent of `K_f`-rational regular differentials** (publicly imported from
   `ModularKaehlerDescent`): proves the universal retraction descent lemma for vector spaces,
   power series, Laurent series, and function-field constant extensions
   (`exists_descent_of_baseChange_mem_range`, `exists_descent_powerSeries_of_mem_range`,
   `exists_descent_laurentSeries_of_mem_range`, `exists_descent_fractionRing_laurentSeries`), and
   applies it to `q`-expansions at `∞` to descend `ModularDifferential.cuspFormToKaehlerDiff`
   (`f(q) dq/q`) to `K_f`-rational Kähler differentials in `K_f ⊗[R] Ω[A_mod⁄R]` and
   `Ω[F_{K_f}⁄K_f]` (`exists_kaehlerDiff_over_coeffField`,
   `exists_kaehlerDiff_of_smooth_model_iso`).

## References

* R. F. Coleman and B. Edixhoven, *On the semi-simplicity of the `U_p`-operator on modular forms*,
  Math. Ann. **310** (1998), 119–127.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton Univ. Press (1985), Chs. 2, 4, and 8.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press (1987), Ch. 9, §§25 and 28.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren math. Wiss. **322**, Springer (1999),
  Chs. I and II.
-/

public section

open AlgebraicGeometry CategoryTheory HeckeRing.GL2 IsDedekindDomain
open Matrix.SpecialLinearGroup Polynomial PowerSeries TauCeti TauCeti.AlgebraicGeometry
  UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.FormalTubeLifting
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
open PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback
open scoped BigOperators IntermediateField KaehlerDifferential LaurentSeries MatrixGroups
  ModularForm NumberField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularDvrModel

universe u v

/-! ### 1. Concrete Complete DVR `W` Capturing Any Finite Set of `𝔽̄_ℓ`-Values -/

section ConcreteCompleteDvr

/-- Canonical ring homomorphism `𝓞 K →+* 𝓞 K'` induced by a field extension `K →+* K'`. -/
@[expose]
noncomputable def ringOfIntegersMap {K K' : Type*} [Field K] [Field K'] [Algebra K K'] :
    𝓞 K →+* 𝓞 K' where
  toFun x := ⟨algebraMap K K' x.1, x.2.map (IsScalarTower.toAlgHom ℤ K K')⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem ringOfIntegersMap_injective {K K' : Type*} [Field K] [Field K'] [Algebra K K'] :
    Function.Injective (ringOfIntegersMap (K := K) (K' := K')) := by
  intro x y hxy
  exact Subtype.ext ((algebraMap K K').injective (congrArg Subtype.val hxy))

/-- For any number field `K` and prime `ℓ`, `(ℓ : 𝓞 K)` is not a unit in `𝓞 K`. -/
theorem not_isUnit_prime_ringOfIntegers (K : Type*) [Field K] [NumberField K]
    (ℓ : ℕ) [Fact ℓ.Prime] : ¬ IsUnit (ℓ : 𝓞 K) := by
  have hℓ : ℓ.Prime := Fact.out
  intro hu
  obtain ⟨u, hu_eq⟩ := hu
  have hmul : ((ℓ : K) * ((u⁻¹ : (𝓞 K)ˣ).1 : K)) = 1 := by
    have h1 : (ℓ : 𝓞 K) * (u⁻¹ : (𝓞 K)ˣ).1 = 1 := by rw [← hu_eq, Units.mul_inv]
    have h2 := congrArg (algebraMap (𝓞 K) K) h1
    simpa [map_mul, map_natCast, map_one] using h2
  have hinv_eq : ((u⁻¹ : (𝓞 K)ˣ).1 : K) = algebraMap ℚ K ((ℓ : ℚ)⁻¹) := by
    have hℓK : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    apply mul_left_cancel₀ hℓK
    rw [← map_natCast (algebraMap ℚ K), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero), map_one]
    simpa [map_natCast] using hmul
  have hint_Q : IsIntegral ℤ ((ℓ : ℚ)⁻¹) := by
    have hint_K : IsIntegral ℤ (algebraMap ℚ K ((ℓ : ℚ)⁻¹)) := by
      rw [← hinv_eq]
      exact (u⁻¹ : (𝓞 K)ˣ).1.2
    exact isIntegral_algebraMap_iff.mp hint_K
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_Q
  have hz_mul : (ℓ : ℤ) * z = 1 := by
    have hzq : (z : ℚ) = (ℓ : ℚ)⁻¹ := hz
    have hq : ((ℓ : ℤ) * z : ℚ) = 1 := by
      push_cast
      rw [hzq, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero)]
    exact_mod_cast hq
  exact (Nat.prime_iff_prime_int.mp hℓ).not_isUnit (isUnit_iff_exists_inv.mpr ⟨z, hz_mul⟩)

/-- Every number field `K` has a height-one prime ideal `𝔏` of `𝓞 K` lying over `(ℓ)`. -/
theorem exists_heightOneSpectrum_over_prime (K : Type*) [Field K] [NumberField K]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ 𝔏 : HeightOneSpectrum (𝓞 K), (ℓ : 𝓞 K) ∈ 𝔏.asIdeal := by
  have hℓ : ℓ.Prime := Fact.out
  have hne_top : Ideal.span {(ℓ : 𝓞 K)} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    exact not_isUnit_prime_ringOfIntegers K ℓ
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal _ hne_top
  have hmem : (ℓ : 𝓞 K) ∈ 𝔪 := hle (Ideal.subset_span (Set.mem_singleton _))
  have hne_bot : 𝔪 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hmem
    exact Nat.cast_ne_zero.mpr hℓ.ne_zero hmem
  exact ⟨⟨𝔪, hmax.isPrime, hne_bot⟩, hmem⟩

/-- Given a height-one prime `𝔏` of `𝓞 K` and a number-field extension `K' / K`, there exists a
height-one prime `𝔏'` of `𝓞 K'` lying over `𝔏`. -/
theorem exists_heightOneSpectrum_liesOver {K K' : Type*} [Field K] [NumberField K]
    [Field K'] [Algebra K K'] (𝔏 : HeightOneSpectrum (𝓞 K)) :
    ∃ 𝔏' : HeightOneSpectrum (𝓞 K'),
      𝔏'.asIdeal.comap (ringOfIntegersMap (K := K) (K' := K')) = 𝔏.asIdeal := by
  let _ : Algebra (𝓞 K) (𝓞 K') := (ringOfIntegersMap (K := K) (K' := K')).toAlgebra
  have hInt : Algebra.IsIntegral (𝓞 K) (𝓞 K') := ⟨fun y ↦ by
    have hyZ : IsIntegral ℤ y := by
      have : IsIntegral ℤ (algebraMap (𝓞 K') K' y) := y.2
      exact isIntegral_algebraMap_iff.mp this
    exact hyZ.tower_top⟩
  have hker : RingHom.ker (algebraMap (𝓞 K) (𝓞 K')) ≤ 𝔏.asIdeal := by
    rw [RingHom.algebraMap_toAlgebra,
      (RingHom.injective_iff_ker_eq_bot _).mp (ringOfIntegersMap_injective (K := K) (K' := K'))]
    exact bot_le
  have hmax : 𝔏.asIdeal.IsMaximal := 𝔏.isMaximal
  obtain ⟨𝔪', hmax', hunder⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (R := 𝓞 K) (S := 𝓞 K') 𝔏.asIdeal hker
  have hne_bot : 𝔪' ≠ ⊥ := by
    intro hbot
    apply 𝔏.ne_bot
    rw [← hunder, Ideal.under_def, hbot, ← RingHom.ker_eq_comap_bot, RingHom.algebraMap_toAlgebra]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (ringOfIntegersMap_injective (K := K) (K' := K'))
  exact ⟨⟨𝔪', hmax'.isPrime, hne_bot⟩, hunder⟩

/-- Cyclotomic product identity: for any primitive `m`-th root of unity `ζ` in a field `K`
(`1 ≤ m`), `∏ k ∈ Finset.Ico 1 m, (1 - ζ ^ k) = (m : K)`. -/
theorem prod_one_sub_primitiveRoot_pow_eq_natCast {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    ∏ k ∈ Finset.Ico 1 m, (1 - ζ ^ k) = (m : K) := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hpoly : (Polynomial.X ^ m - 1 : K[X]) =
      ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
    have hmonic : (Polynomial.X ^ m - 1 : K[X]).Monic := Polynomial.monic_X_pow_sub_C 1 hm0
    have hdeg : (Polynomial.X ^ m - 1 : K[X]).natDegree = m := by
      rw [← map_one (Polynomial.C (R := K))]
      exact Polynomial.natDegree_X_pow_sub_C (R := K) (n := m) (a := (1 : K))
    let s : Finset K := (Finset.range m).image (fun k ↦ ζ ^ k)
    have hcard : s.card = m := by
      rw [Finset.card_image_of_injOn (fun a ha b hb hab ↦ hζ.injOn_pow ha hb hab),
        Finset.card_range]
    have hnd : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)).natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a]
      simp [hcard]
    have hdvd : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) ∣ (Polynomial.X ^ m - 1 : K[X]) := by
      refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) fun a ha ↦ ?_
      · exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hmonic_prod : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a
    have heq_s : (Polynomial.X ^ m - 1 : K[X]) = ∏ a ∈ s, (Polynomial.X - Polynomial.C a) := by
      obtain ⟨q, hq⟩ := hdvd
      have hq_ne : q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq
        exact hmonic.ne_zero hq
      have hq_deg : q.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hq
        rw [hdeg, hmonic_prod.natDegree_mul' hq_ne, hnd] at this
        omega
      have hq_monic : q.Monic := hmonic_prod.of_mul_monic_left (hq ▸ hmonic)
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
      rw [hq, hq1, mul_one]
    rw [heq_s, Finset.prod_image (fun a ha b hb hab ↦ hζ.injOn_pow ha hb hab)]
  have hsplit : ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      (Polynomial.X - 1) * ∏ k ∈ Finset.Ico 1 m, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
    have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.prod_insert (by simp), pow_zero, map_one]
  have hgeom : (Polynomial.X ^ m - 1 : K[X]) =
      (Polynomial.X - 1) * ∑ k ∈ Finset.range m, Polynomial.X ^ k := by
    rw [mul_comm]; exact (geom_sum_mul Polynomial.X m).symm
  have hX1 : (Polynomial.X - 1 : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hprod_eq : ∏ k ∈ Finset.Ico 1 m, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      ∑ k ∈ Finset.range m, Polynomial.X ^ k :=
    mul_left_cancel₀ hX1 (by rw [← hsplit, ← hpoly, hgeom])
  have heval := congrArg (Polynomial.evalRingHom (1 : K)) hprod_eq
  simpa [map_prod, map_sum] using heval

/-- Reduction of a primitive `m`-th root of unity modulo a prime `ℓ ∤ m` remains a primitive `m`-th
root of unity in any field of characteristic `ℓ`. -/
theorem isPrimitiveRoot_map_of_charP_not_dvd {A κ : Type*} [CommRing A] [Field κ]
    {ℓ m : ℕ} (hm : 1 ≤ m) (hℓm : ¬ ℓ ∣ m) [CharP κ ℓ]
    (φ : A →+* κ) {ζ : A} (hζpow : ζ ^ m = 1)
    (hprod : ∏ k ∈ Finset.Ico 1 m, (1 - ζ ^ k) = (m : A)) :
    IsPrimitiveRoot (φ ζ) m := by
  have _hm0 : m ≠ 0 := by omega
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [← map_pow, hζpow, map_one], fun l hl ↦ ?_⟩
  by_contra hndvd
  set r := l % m
  have hr_lt : r < m := Nat.mod_lt l (by omega)
  have hr_pos : 1 ≤ r := by
    have _hr0 : r ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hr_pow : (φ ζ) ^ r = 1 := by
    have hdiv : m * (l / m) + r = l := Nat.div_add_mod l m
    have h1 : (φ ζ) ^ (m * (l / m) + r) = ((φ ζ) ^ m) ^ (l / m) * (φ ζ) ^ r := by
      rw [pow_add, pow_mul]
    rw [hdiv, hl, ← map_pow, hζpow, map_one, one_pow, one_mul] at h1
    exact h1.symm
  have hprod_κ : ∏ k ∈ Finset.Ico 1 m, (1 - (φ ζ) ^ k) = (m : κ) := by
    have h := congrArg φ hprod
    simpa [map_prod, map_sub, map_one, map_pow, map_natCast] using h
  have hmem : r ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨hr_pos, hr_lt⟩
  have hzero : ∏ k ∈ Finset.Ico 1 m, (1 - (φ ζ) ^ k) = 0 :=
    Finset.prod_eq_zero hmem (by rw [hr_pow, sub_self])
  rw [hzero] at hprod_κ
  exact hℓm ((CharP.cast_eq_zero_iff κ ℓ m).mp hprod_κ.symm)

/-- Every finite set `S_vals` in `AlgebraicClosure (ZMod ℓ)` lies in a finite subfield `𝔽_{ℓ^d}`
(`1 ≤ d`), so every nonzero `x ∈ S_vals` satisfies `x ^ (ℓ ^ d - 1) = 1`. -/
theorem exists_pow_prime_sub_one_eq_one_for_finset (ℓ : ℕ) [Fact ℓ.Prime]
    (S_vals : Finset (AlgebraicClosure (ZMod ℓ))) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ x ∈ S_vals, x = 0 ∨ x ^ (ℓ ^ d - 1) = 1 := by
  classical
  let F_sub : IntermediateField (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)) :=
    IntermediateField.adjoin (ZMod ℓ) (S_vals : Set (AlgebraicClosure (ZMod ℓ)))
  have _ : FiniteDimensional (ZMod ℓ) F_sub :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let d : ℕ := Module.finrank (ZMod ℓ) F_sub
  have hd_pos : 1 ≤ d := Module.finrank_pos (R := ZMod ℓ) (M := F_sub)
  let e : F_sub ≃ (Fin d → ZMod ℓ) := (Module.finBasis (ZMod ℓ) F_sub).equivFun.toEquiv
  let _ : Fintype F_sub := Fintype.ofEquiv (Fin d → ZMod ℓ) e.symm
  have hcard : Fintype.card F_sub = ℓ ^ d := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  refine ⟨d, hd_pos, fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · right
    let y : F_sub := ⟨x, IntermediateField.subset_adjoin (ZMod ℓ) _ hx⟩
    have hy0 : y ≠ 0 := fun h0 ↦ hx0 (congrArg Subtype.val h0)
    have hpow := FiniteField.pow_card_sub_one_eq_one y hy0
    rw [hcard] at hpow
    exact congrArg Subtype.val hpow

/-- Residue reduction `CoeffRingAtPrime f ℓ →+* 𝔽̄_ℓ` induced by a height-one prime `𝔏` of
`𝓞 (TauCeti.CoefficientField f)` over `(ℓ)` and a residue embedding
`ρ₀ : (𝓞 K_f ⧸ 𝔏.asIdeal) →+* 𝔽̄_ℓ`. -/
noncomputable def coeffRingToAlgClosure {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
    (ℓ : ℕ) [Fact ℓ.Prime] (𝔏 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (ρ₀ : (𝓞 (TauCeti.CoefficientField f) ⧸ 𝔏.asIdeal) →+* AlgebraicClosure (ZMod ℓ)) :
    CoeffRingAtPrime f ℓ →+* AlgebraicClosure (ZMod ℓ) :=
  IsLocalization.lift (M := primeToNatSubmonoid (𝓞 (TauCeti.CoefficientField f)) ℓ Fact.out)
    (g := ρ₀.comp (Ideal.Quotient.mk 𝔏.asIdeal))
    fun ⟨s, u, hu, hs⟩ ↦ by
      have hval : ρ₀ (Ideal.Quotient.mk 𝔏.asIdeal s) = (u : AlgebraicClosure (ZMod ℓ)) := by
        rw [← hs, map_natCast, map_natCast]
      rw [RingHom.comp_apply, hval]
      refine isUnit_iff_ne_zero.mpr fun h0 ↦ hu ?_
      exact (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod ℓ)) ℓ u).mp h0

@[simp]
theorem coeffRingToAlgClosure_algebraMap {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
    (ℓ : ℕ) [Fact ℓ.Prime] (𝔏 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (ρ₀ : (𝓞 (TauCeti.CoefficientField f) ⧸ 𝔏.asIdeal) →+* AlgebraicClosure (ZMod ℓ))
    (x : 𝓞 (TauCeti.CoefficientField f)) :
    coeffRingToAlgClosure f ℓ 𝔏 ρ₀
        (algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ) x) =
      ρ₀ (Ideal.Quotient.mk 𝔏.asIdeal x) :=
  IsLocalization.lift_eq _ x

/-- **Concrete Complete DVR Over a Fixed Prime `𝔏` Capturing Any Finite Set of `𝔽̄_ℓ`-Values**:
for any weight-two newform `f`, prime `ℓ`, height-one prime `𝔏` of `𝓞 (CoefficientField f)` over
`(ℓ)`, residue embedding `ρ₀ : (𝓞 K_f ⧸ 𝔏.asIdeal) →+* 𝔽̄_ℓ`, and finite set
`S_vals : Finset 𝔽̄_ℓ`, constructs a concrete complete DVR `W = 𝔏'.adicCompletionIntegers K'`
inside `L = 𝔏'.adicCompletion K'` over `CoeffRingAtPrime f ℓ` with `¬ IsUnit (ℓ : W)` and an
injective residue embedding `ι_res : (W ⧸ 𝔪_W) →+* 𝔽̄_ℓ` extending `ρ₀` whose range contains
`S_vals`. -/
theorem exists_completeDvr_over_prime_for_finset {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime]
    (𝔏 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (h𝔏 : (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∈ 𝔏.asIdeal)
    (ρ₀ : (𝓞 (TauCeti.CoefficientField f) ⧸ 𝔏.asIdeal) →+* AlgebraicClosure (ZMod ℓ))
    (S_vals : Finset (AlgebraicClosure (ZMod ℓ))) :
    ∃ (W L : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W)
      (_ : IsAdicComplete (IsLocalRing.maximalIdeal W) W)
      (_ : Algebra (CoeffRingAtPrime f ℓ) W)
      (_ : Field L) (_ : CharZero L) (_ : Algebra (TauCeti.CoefficientField f) L)
      (φ_W : W →+* L)
      (ι_res : (W ⧸ IsLocalRing.maximalIdeal W) →+* AlgebraicClosure (ZMod ℓ)),
      Function.Injective φ_W ∧
      ¬ IsUnit (ℓ : W) ∧
      (∀ r : CoeffRingAtPrime f ℓ,
        φ_W (algebraMap (CoeffRingAtPrime f ℓ) W r) =
          algebraMap (TauCeti.CoefficientField f) L (coeffRingAtPrimeHom f ℓ r)) ∧
      Function.Injective ι_res ∧
      (∀ r : CoeffRingAtPrime f ℓ,
        ι_res (Ideal.Quotient.mk (IsLocalRing.maximalIdeal W)
            (algebraMap (CoeffRingAtPrime f ℓ) W r)) =
          coeffRingToAlgClosure f ℓ 𝔏 ρ₀ r) ∧
      ∀ x ∈ S_vals, x ∈ Set.range ι_res := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  let K_f : Type := TauCeti.CoefficientField f
  have _ : NumberField K_f := TauCeti.numberField_CoefficientField f (le_refl 2)
  obtain ⟨d, hd_pos, hS_pow⟩ := exists_pow_prime_sub_one_eq_one_for_finset ℓ S_vals
  set m : ℕ := ℓ ^ d - 1
  have hℓd_ge : 2 ≤ ℓ ^ d :=
    le_trans hℓ.two_le (Nat.le_self_pow (by omega) ℓ)
  have hm_pos : 1 ≤ m := by omega
  have hm0 : m ≠ 0 := by omega
  have _ : NeZero m := ⟨hm0⟩
  have hℓm : ¬ ℓ ∣ m := by
    intro hdvd
    have hℓ_pow : ℓ ∣ ℓ ^ d := dvd_pow_self ℓ (by omega)
    have h1 : m + 1 = ℓ ^ d := Nat.sub_add_cancel (by omega)
    have hℓ1 : ℓ ∣ 1 := (Nat.dvd_add_right hdvd).mp (h1 ▸ hℓ_pow)
    exact hℓ.not_dvd_one hℓ1
  let K' : Type := CyclotomicField m K_f
  have _ : NeZero (m : K_f) := ⟨Nat.cast_ne_zero.mpr hm0⟩
  have _ : IsCyclotomicExtension {m} K_f K' := CyclotomicField.isCyclotomicExtension m K_f
  have _ : NumberField K' := IsCyclotomicExtension.numberField {m} K_f K'
  obtain ⟨ζ, hζ⟩ := (CyclotomicField.isCyclotomicExtension m K_f).exists_isPrimitiveRoot
    (Set.mem_singleton m) hm0
  have hζ_int : IsIntegral ℤ ζ := by
    refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm0, ?_⟩
    simp [hζ.pow_eq_one]
  let ζ_O : 𝓞 K' := ⟨ζ, hζ_int⟩
  have hζ_O_pow : ζ_O ^ m = 1 := Subtype.ext hζ.pow_eq_one
  have hζ_O_prod : ∏ k ∈ Finset.Ico 1 m, (1 - ζ_O ^ k) = (m : 𝓞 K') := by
    apply Subtype.ext
    have hK' := prod_one_sub_primitiveRoot_pow_eq_natCast hm_pos hζ
    change ((∏ k ∈ Finset.Ico 1 m, (1 - ζ_O ^ k) : 𝓞 K') : K') = ((m : 𝓞 K') : K')
    push_cast
    exact hK'
  obtain ⟨𝔏', h𝔏'_over⟩ := exists_heightOneSpectrum_liesOver (K := K_f) (K' := K') 𝔏
  have h𝔏'_ℓ : (ℓ : 𝓞 K') ∈ 𝔏'.asIdeal := by
    have hmem : (ℓ : 𝓞 K_f) ∈ 𝔏'.asIdeal.comap (ringOfIntegersMap (K := K_f) (K' := K')) := by
      rw [h𝔏'_over]; exact h𝔏
    simpa [Ideal.mem_comap, map_natCast] using hmem
  let W : Type := 𝔏'.adicCompletionIntegers K'
  let L : Type := 𝔏'.adicCompletion K'
  have _ : CharZero L := 𝔏'.adicCompletion_charZero (K := K')
  have _ : IsDiscreteValuationRing W := inferInstance
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal W) W := inferInstance
  let _ : Algebra K_f L := ((algebraMap K' L).comp (algebraMap K_f K')).toAlgebra
  let φ_W : W →+* L := (𝔏'.adicCompletionIntegers K').subtype
  have hφ_W_inj : Function.Injective φ_W := Subtype.val_injective
  have hℓ_mem_mW : (ℓ : W) ∈ IsLocalRing.maximalIdeal W := by
    have hunder := 𝔏'.under_maximalIdeal_adicCompletionIntegers (K := K')
    have h1 : (ℓ : 𝓞 K') ∈ (IsLocalRing.maximalIdeal W).comap (algebraMap (𝓞 K') W) := by
      rwa [← Ideal.under_def, hunder]
    simpa [Ideal.mem_comap, map_natCast] using h1
  have hℓ_nu : ¬ IsUnit (ℓ : W) := fun hu ↦
    (IsLocalRing.maximalIdeal.isMaximal W).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hℓ_mem_mW hu)
  -- Construct `Algebra (CoeffRingAtPrime f ℓ) W`.
  let ψ₀ : 𝓞 K_f →+* W := (algebraMap (𝓞 K') W).comp (ringOfIntegersMap (K := K_f) (K' := K'))
  have hψ₀_units : ∀ s : primeToNatSubmonoid (𝓞 K_f) ℓ hℓ, IsUnit (ψ₀ s.1) := by
    rintro ⟨s, u, hu, hs⟩
    have hs' : ringOfIntegersMap (K := K_f) (K' := K') s = (u : 𝓞 K') := by
      rw [← hs, map_natCast]
    change IsUnit (algebraMap (𝓞 K') W (ringOfIntegersMap (K := K_f) (K' := K') s))
    rw [hs', 𝔏'.isUnit_algebraMap_adicCompletionIntegers_iff (K := K')]
    intro hu_mem
    have hcop : IsCoprime (ℓ : ℤ) (u : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (hℓ.coprime_iff_not_dvd.mpr hu)
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : (1 : 𝓞 K') ∈ 𝔏'.asIdeal := by
      have hcast := congrArg (Int.cast (R := 𝓞 K')) hab
      push_cast at hcast
      rw [← hcast]
      exact 𝔏'.asIdeal.add_mem (𝔏'.asIdeal.mul_mem_left _ h𝔏'_ℓ)
        (𝔏'.asIdeal.mul_mem_left _ hu_mem)
    exact 𝔏'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let toW : CoeffRingAtPrime f ℓ →+* W := IsLocalization.lift hψ₀_units
  let _ : Algebra (CoeffRingAtPrime f ℓ) W := toW.toAlgebra
  have hφ_R : ∀ r : CoeffRingAtPrime f ℓ,
      φ_W (algebraMap (CoeffRingAtPrime f ℓ) W r) =
        algebraMap K_f L (coeffRingAtPrimeHom f ℓ r) := by
    have hring : φ_W.comp (algebraMap (CoeffRingAtPrime f ℓ) W) =
        (algebraMap K_f L).comp (coeffRingAtPrimeHom f ℓ) := by
      apply IsLocalization.ringHom_ext (primeToNatSubmonoid (𝓞 K_f) ℓ hℓ)
      refine RingHom.ext fun x ↦ ?_
      simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, toW, IsLocalization.lift_eq,
        ψ₀]
      rw [show coeffRingAtPrimeHom f ℓ (algebraMap (𝓞 K_f) (CoeffRingAtPrime f ℓ) x) = x.1 from
        coeffRingAtPrimeHom_algebraMap f ℓ x]
      change ((algebraMap (𝓞 K') W (ringOfIntegersMap (K := K_f) (K' := K') x) : W) : L) =
        algebraMap K' L (algebraMap K_f K' x.1)
      have heq :=
        HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
          (K := K') 𝔏' (ringOfIntegersMap (K := K_f) (K' := K') x)
      exact heq.symm
    exact fun r ↦ RingHom.congr_fun hring r
  -- Construct residue-field embedding `ι_res : (W ⧸ 𝔪_W) →+* 𝔽̄_ℓ` extending `ρ₀`.
  let κ₀ : Type := 𝓞 K_f ⧸ 𝔏.asIdeal
  let κ' : Type := 𝓞 K' ⧸ 𝔏'.asIdeal
  have _ : 𝔏.asIdeal.IsMaximal := 𝔏.isMaximal
  have _ : 𝔏'.asIdeal.IsMaximal := 𝔏'.isMaximal
  let _ : Field κ₀ := Ideal.Quotient.field 𝔏.asIdeal
  let _ : Field κ' := Ideal.Quotient.field 𝔏'.asIdeal
  let embκ : κ₀ →+* κ' :=
    Ideal.quotientMap 𝔏'.asIdeal (ringOfIntegersMap (K := K_f) (K' := K')) (le_of_eq h𝔏'_over.symm)
  let _ : Algebra κ₀ κ' := embκ.toAlgebra
  let _ : Algebra κ₀ (AlgebraicClosure (ZMod ℓ)) := ρ₀.toAlgebra
  have _ : Finite κ' := Ring.HasFiniteQuotients.finiteQuotient (I := 𝔏'.asIdeal) 𝔏'.ne_bot
  have _ : Algebra.IsAlgebraic κ₀ κ' := Algebra.IsAlgebraic.of_finite κ₀ κ'
  let ι_κ' : κ' →ₐ[κ₀] AlgebraicClosure (ZMod ℓ) := IsAlgClosed.lift
  let eRes : κ' ≃+* (W ⧸ IsLocalRing.maximalIdeal W) :=
    𝔏'.residueFieldEquivAdicCompletionIntegers (K := K')
  let ι_res : (W ⧸ IsLocalRing.maximalIdeal W) →+* AlgebraicClosure (ZMod ℓ) :=
    ι_κ'.toRingHom.comp eRes.symm.toRingHom
  have hι_res_inj : Function.Injective ι_res :=
    ι_κ'.toRingHom.injective.comp eRes.symm.injective
  have hι_res_compat : ∀ r : CoeffRingAtPrime f ℓ,
      ι_res (Ideal.Quotient.mk (IsLocalRing.maximalIdeal W)
          (algebraMap (CoeffRingAtPrime f ℓ) W r)) =
        coeffRingToAlgClosure f ℓ 𝔏 ρ₀ r := by
    have hring : (ι_res.comp (Ideal.Quotient.mk (IsLocalRing.maximalIdeal W))).comp
        (algebraMap (CoeffRingAtPrime f ℓ) W) = coeffRingToAlgClosure f ℓ 𝔏 ρ₀ := by
      apply IsLocalization.ringHom_ext (primeToNatSubmonoid (𝓞 K_f) ℓ hℓ)
      refine RingHom.ext fun x ↦ ?_
      simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, toW, IsLocalization.lift_eq,
        ψ₀, ι_res]
      rw [show coeffRingToAlgClosure f ℓ 𝔏 ρ₀ (algebraMap (𝓞 K_f) (CoeffRingAtPrime f ℓ) x) =
          ρ₀ (Ideal.Quotient.mk 𝔏.asIdeal x) from coeffRingToAlgClosure_algebraMap f ℓ 𝔏 ρ₀ x]
      change ι_κ' (eRes.symm (Ideal.Quotient.mk (IsLocalRing.maximalIdeal W)
          (algebraMap (𝓞 K') W (ringOfIntegersMap (K := K_f) (K' := K') x)))) =
        ρ₀ (Ideal.Quotient.mk 𝔏.asIdeal x)
      have he : eRes.symm (Ideal.Quotient.mk (IsLocalRing.maximalIdeal W)
          (algebraMap (𝓞 K') W (ringOfIntegersMap (K := K_f) (K' := K') x))) =
          Ideal.Quotient.mk 𝔏'.asIdeal (ringOfIntegersMap (K := K_f) (K' := K') x) := by
        apply eRes.injective
        rw [RingEquiv.apply_symm_apply]
        exact (𝔏'.residueFieldEquivAdicCompletionIntegers_apply_mk (K := K') _).symm
      rw [he]
      have hq : Ideal.Quotient.mk 𝔏'.asIdeal (ringOfIntegersMap (K := K_f) (K' := K') x) =
          algebraMap κ₀ κ' (Ideal.Quotient.mk 𝔏.asIdeal x) := rfl
      rw [hq]
      exact ι_κ'.commutes (Ideal.Quotient.mk 𝔏.asIdeal x)
    exact fun r ↦ RingHom.congr_fun hring r
  -- Show `S_vals ⊆ Set.range ι_res` using the primitive `m`-th root `ι_κ' (mk ζ_O)`.
  have hη : IsPrimitiveRoot (ι_κ' (Ideal.Quotient.mk 𝔏'.asIdeal ζ_O)) m :=
    isPrimitiveRoot_map_of_charP_not_dvd hm_pos hℓm
      (ι_κ'.toRingHom.comp (Ideal.Quotient.mk 𝔏'.asIdeal)) hζ_O_pow hζ_O_prod
  have hS_range : ∀ x ∈ S_vals, x ∈ Set.range ι_res := fun x hx ↦ by
    rcases hS_pow x hx with rfl | hxm
    · exact ⟨0, map_zero _⟩
    · obtain ⟨k, _, rfl⟩ := hη.eq_pow_of_pow_eq_one hxm
      refine ⟨eRes (Ideal.Quotient.mk 𝔏'.asIdeal ζ_O ^ k), ?_⟩
      simp [ι_res]
  exact ⟨W, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, φ_W, ι_res, hφ_W_inj, hℓ_nu, hφ_R,
    hι_res_inj, hι_res_compat, hS_range⟩

/-- **Unconditional Complete DVR Over `CoeffRingAtPrime f ℓ` Capturing Any Finite Set of
`𝔽̄_ℓ`-Values**: picks a height-one prime `𝔏` of `𝓞 (CoefficientField f)` over `(ℓ)` and applies
`exists_completeDvr_over_prime_for_finset`. -/
theorem exists_completeDvr_for_finset {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime]
    (S_vals : Finset (AlgebraicClosure (ZMod ℓ))) :
    ∃ (W L : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W)
      (_ : IsAdicComplete (IsLocalRing.maximalIdeal W) W)
      (_ : Algebra (CoeffRingAtPrime f ℓ) W)
      (_ : Field L) (_ : CharZero L) (_ : Algebra (TauCeti.CoefficientField f) L)
      (φ_W : W →+* L)
      (ι_res : (W ⧸ IsLocalRing.maximalIdeal W) →+* AlgebraicClosure (ZMod ℓ)),
      Function.Injective φ_W ∧
      ¬ IsUnit (ℓ : W) ∧
      (∀ r : CoeffRingAtPrime f ℓ,
        φ_W (algebraMap (CoeffRingAtPrime f ℓ) W r) =
          algebraMap (TauCeti.CoefficientField f) L (coeffRingAtPrimeHom f ℓ r)) ∧
      Function.Injective ι_res ∧
      ∀ x ∈ S_vals, x ∈ Set.range ι_res := by
  have hℓ : ℓ.Prime := Fact.out
  let K_f : Type := TauCeti.CoefficientField f
  have _ : NumberField K_f := TauCeti.numberField_CoefficientField f (le_refl 2)
  obtain ⟨𝔏, h𝔏⟩ := exists_heightOneSpectrum_over_prime K_f ℓ
  have _ : 𝔏.asIdeal.IsMaximal := 𝔏.isMaximal
  let κ₀ : Type := 𝓞 K_f ⧸ 𝔏.asIdeal
  let _ : Field κ₀ := Ideal.Quotient.field 𝔏.asIdeal
  have hℓκ₀ : (ℓ : κ₀) = 0 := by
    change Ideal.Quotient.mk 𝔏.asIdeal (ℓ : 𝓞 K_f) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h𝔏
  have _ : CharP κ₀ ℓ := (CharP.charP_iff_prime_eq_zero hℓ).mpr hℓκ₀
  let _ : Algebra (ZMod ℓ) κ₀ := (ZMod.castHom (dvd_refl ℓ) κ₀).toAlgebra
  have _ : Finite κ₀ := Ring.HasFiniteQuotients.finiteQuotient (I := 𝔏.asIdeal) 𝔏.ne_bot
  have _ : Algebra.IsAlgebraic (ZMod ℓ) κ₀ := Algebra.IsAlgebraic.of_finite (ZMod ℓ) κ₀
  let ρ₀ : κ₀ →ₐ[ZMod ℓ] AlgebraicClosure (ZMod ℓ) := IsAlgClosed.lift
  obtain ⟨W, L, iW, iDom, iDVR, iComp, iAlgW, iL, iCharL, iAlgL, φ_W, ι_res,
      hφ_inj, hℓ_nu, hφ_R, hι_inj, _, hS_range⟩ :=
    exists_completeDvr_over_prime_for_finset f ℓ 𝔏 h𝔏 ρ₀.toRingHom S_vals
  exact ⟨W, L, iW, iDom, iDVR, iComp, iAlgW, iL, iCharL, iAlgL, φ_W, ι_res,
    hφ_inj, hℓ_nu, hφ_R, hι_inj, hS_range⟩

/-- **Simultaneous Factorization of Any Finite Set of `𝔽̄_ℓ`-Points Through a Complete DVR Residue
Field**: for any finite-type `CoeffRingAtPrime f ℓ`-algebra `A` and any finite set `Ps` of
`𝔽̄_ℓ`-points of `A` over a residue reduction `ρ₀` at `𝔏 ∣ ℓ`, there exists a complete DVR `W` over
`CoeffRingAtPrime f ℓ` such that every `P ∈ Ps` factors uniquely through `W ⧸ 𝔪_W`. -/
theorem exists_completeDvr_factoring_algHoms {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime]
    (𝔏 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (h𝔏 : (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∈ 𝔏.asIdeal)
    (ρ₀ : (𝓞 (TauCeti.CoefficientField f) ⧸ 𝔏.asIdeal) →+* AlgebraicClosure (ZMod ℓ))
    {A : Type*} [CommRing A] [Algebra (CoeffRingAtPrime f ℓ) A]
    [Algebra.FiniteType (CoeffRingAtPrime f ℓ) A]
    (Ps : Finset (let _ : Algebra (CoeffRingAtPrime f ℓ) (AlgebraicClosure (ZMod ℓ)) :=
        (coeffRingToAlgClosure f ℓ 𝔏 ρ₀).toAlgebra
      A →ₐ[CoeffRingAtPrime f ℓ] AlgebraicClosure (ZMod ℓ))) :
    let _ : Algebra (CoeffRingAtPrime f ℓ) (AlgebraicClosure (ZMod ℓ)) :=
      (coeffRingToAlgClosure f ℓ 𝔏 ρ₀).toAlgebra
    ∃ (W L : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W)
      (_ : IsAdicComplete (IsLocalRing.maximalIdeal W) W)
      (_ : Algebra (CoeffRingAtPrime f ℓ) W)
      (_ : Field L) (_ : CharZero L) (_ : Algebra (TauCeti.CoefficientField f) L)
      (φ_W : W →+* L)
      (ι_res : (W ⧸ IsLocalRing.maximalIdeal W) →ₐ[CoeffRingAtPrime f ℓ]
        AlgebraicClosure (ZMod ℓ)),
      Function.Injective φ_W ∧
      ¬ IsUnit (ℓ : W) ∧
      (∀ r : CoeffRingAtPrime f ℓ,
        φ_W (algebraMap (CoeffRingAtPrime f ℓ) W r) =
          algebraMap (TauCeti.CoefficientField f) L (coeffRingAtPrimeHom f ℓ r)) ∧
      Function.Injective ι_res ∧
      ∀ P ∈ Ps, ∃ P_κ : A →ₐ[CoeffRingAtPrime f ℓ] (W ⧸ IsLocalRing.maximalIdeal W),
        ι_res.comp P_κ = P := by
  classical
  dsimp only
  let _ : Algebra (CoeffRingAtPrime f ℓ) (AlgebraicClosure (ZMod ℓ)) :=
    (coeffRingToAlgClosure f ℓ 𝔏 ρ₀).toAlgebra
  obtain ⟨gens, hgens⟩ :=
    (Algebra.FiniteType.out : Subalgebra.FG (⊤ : Subalgebra (CoeffRingAtPrime f ℓ) A))
  let S_vals : Finset (AlgebraicClosure (ZMod ℓ)) := Ps.biUnion fun P ↦ gens.image P
  obtain ⟨W, L, iW, iDom, iDVR, iComp, iAlgW, iL, iCharL, iAlgL, φ_W, ι_res_ring,
      hφ_inj, hℓ_nu, hφ_R, hι_inj, hι_compat, hS_range⟩ :=
    exists_completeDvr_over_prime_for_finset f ℓ 𝔏 h𝔏 ρ₀ S_vals
  let ι_res : (W ⧸ IsLocalRing.maximalIdeal W) →ₐ[CoeffRingAtPrime f ℓ]
      AlgebraicClosure (ZMod ℓ) :=
    { ι_res_ring with
      commutes' := fun r ↦ hι_compat r }
  refine ⟨W, L, iW, iDom, iDVR, iComp, iAlgW, iL, iCharL, iAlgL, φ_W, ι_res,
    hφ_inj, hℓ_nu, hφ_R, hι_inj, fun P hP ↦ ?_⟩
  have hmem_range : ∀ a : A, P a ∈ Set.range ι_res := fun a ↦ by
    have ha : a ∈ Algebra.adjoin (CoeffRingAtPrime f ℓ) (gens : Set A) := by
      rw [hgens]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro g hg
      have hmemS : P g ∈ S_vals :=
        Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩
      exact hS_range (P g) hmemS
    · intro r
      refine ⟨algebraMap (CoeffRingAtPrime f ℓ) (W ⧸ IsLocalRing.maximalIdeal W) r, ?_⟩
      rw [ι_res.commutes, P.commutes]
    · rintro x y _ _ ⟨u, hu⟩ ⟨v, hv⟩
      exact ⟨u + v, by rw [map_add, map_add, hu, hv]⟩
    · rintro x y _ _ ⟨u, hu⟩ ⟨v, hv⟩
      exact ⟨u * v, by rw [map_mul, map_mul, hu, hv]⟩
  have hι_inj' : Function.Injective ι_res := hι_inj
  let P_κ : A →ₐ[CoeffRingAtPrime f ℓ] (W ⧸ IsLocalRing.maximalIdeal W) :=
    { toFun := fun a ↦ (hmem_range a).choose
      map_one' := hι_inj' (by rw [(hmem_range 1).choose_spec, map_one, map_one])
      map_mul' := fun a b ↦ hι_inj' (by
        have hab := (hmem_range (a * b)).choose_spec
        have ha := (hmem_range a).choose_spec
        have hb := (hmem_range b).choose_spec
        rw [hab, map_mul, map_mul, ha, hb])
      map_zero' := hι_inj' (by rw [(hmem_range 0).choose_spec, map_zero, map_zero])
      map_add' := fun a b ↦ hι_inj' (by
        have hab := (hmem_range (a + b)).choose_spec
        have ha := (hmem_range a).choose_spec
        have hb := (hmem_range b).choose_spec
        rw [hab, map_add, map_add, ha, hb])
      commutes' := fun r ↦ hι_inj' (by
        rw [(hmem_range _).choose_spec, ι_res.commutes, P.commutes]) }
  exact ⟨P_κ, AlgHom.ext fun a ↦ (hmem_range a).choose_spec⟩

end ConcreteCompleteDvr

/-! ### 2. Smoothness and Local Formal-Étale Coordinates on `Y₁(M)` -/

section SmoothYOneAndLocalEtaleCoords

/-- For any affine scheme `X` smooth over `Spec R`, the canonical structure ring homomorphism
`R →+* Γ(X, ⊤)` is smooth (`RingHom.Smooth`), hence formally smooth and of finite presentation. -/
theorem smooth_globalSections_of_smooth_isAffine {R : Type u} [CommRing R] {X : Scheme.{u}}
    [IsAffine X] (f : X ⟶ Spec (.of R)) [Smooth f] :
    (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom).Smooth := by
  have hfTop : (f.appTop).hom.Smooth := by
    have h1 := f.smooth_appLE (isAffineOpen_top (Spec (.of R))) (isAffineOpen_top X) (by simp)
    have heq : f.appLE ⊤ ⊤ (by simp) = f.appTop := by
      simpa [Scheme.Hom.appTop] using f.appLE_eq_app (U := ⊤)
    rwa [heq] at h1
  have hIso : ((Scheme.ΓSpecIso (.of R)).inv).hom.Smooth :=
    RingHom.Smooth.of_bijective
      ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv))
  exact hIso.comp hfTop

/-- The global-sections coordinate ring `Γ(Y₁(M)_{CoeffRingAtPrime f ℓ}, ⊤)` of the fine moduli
scheme `yOneCoeffRing f ℓ M`. -/
noncomputable abbrev yOneCoordRing {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
    (ℓ M : ℕ) [Fact ℓ.Prime] [NeZero M] : Type :=
  Γ((yOneCoeffRing f ℓ M).base, ⊤)

/-- Canonical `CoeffRingAtPrime f ℓ`-algebra structure on `yOneCoordRing f ℓ M`. -/
noncomputable instance instAlgebraYOneCoordRing {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (ℓ M : ℕ) [Fact ℓ.Prime] [NeZero M] :
    Algebra (CoeffRingAtPrime f ℓ) (yOneCoordRing f ℓ M) :=
  (((Scheme.ΓSpecIso (.of (CoeffRingAtPrime f ℓ))).inv ≫
    (yOneCoeffRing f ℓ M).structureMap.appTop).hom).toAlgebra

/-- At good reduction (`4 ≤ M`, `¬ ℓ ∣ M`), the coordinate ring `yOneCoordRing f ℓ M` is smooth
over `CoeffRingAtPrime f ℓ`. -/
theorem smooth_yOneCoordRing {N M : ℕ} [NeZero N] [NeZero M]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) :
    Algebra.Smooth (CoeffRingAtPrime f ℓ) (yOneCoordRing f ℓ M) := by
  have _ : IsAffine (yOneCoeffRing f ℓ M).base := isAffine_yOne_coeffRingAtPrime f ℓ hℓM
  have _ : Smooth (yOneCoeffRing f ℓ M).structureMap := smooth_yOne_coeffRingAtPrime f ℓ h4 hℓM
  exact smooth_globalSections_of_smooth_isAffine (yOneCoeffRing f ℓ M).structureMap

/-- At good reduction (`4 ≤ M`, `¬ ℓ ∣ M`), `yOneCoordRing f ℓ M` is formally smooth over
`CoeffRingAtPrime f ℓ`. -/
theorem formallySmooth_yOneCoordRing {N M : ℕ} [NeZero N] [NeZero M]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) :
    Algebra.FormallySmooth (CoeffRingAtPrime f ℓ) (yOneCoordRing f ℓ M) :=
  have _ := smooth_yOneCoordRing f ℓ h4 hℓM
  inferInstance

/-- At good reduction (`4 ≤ M`, `¬ ℓ ∣ M`), `yOneCoordRing f ℓ M` is of finite presentation over
`CoeffRingAtPrime f ℓ`. -/
theorem finitePresentation_yOneCoordRing {N M : ℕ} [NeZero N] [NeZero M]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) :
    Algebra.FinitePresentation (CoeffRingAtPrime f ℓ) (yOneCoordRing f ℓ M) :=
  have _ := smooth_yOneCoordRing f ℓ h4 hℓM
  inferInstance

/-- At good reduction (`4 ≤ M`, `¬ ℓ ∣ M`), `Ω[yOneCoordRing f ℓ M ⁄ CoeffRingAtPrime f ℓ]` is a
finitely generated `yOneCoordRing f ℓ M`-module. -/
theorem finite_kaehlerDifferential_yOneCoordRing {N M : ℕ} [NeZero N] [NeZero M]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) :
    Module.Finite (yOneCoordRing f ℓ M) Ω[yOneCoordRing f ℓ M⁄CoeffRingAtPrime f ℓ] := by
  have _ := smooth_yOneCoordRing f ℓ h4 hℓM
  infer_instance

/-- **Hensel Point Lifting on `Y₁(M)`**: for `4 ≤ M`, `¬ ℓ ∣ M`, and any `I`-adically complete
`CoeffRingAtPrime f ℓ`-algebra `W`, every `(W ⧸ I)`-point of `yOneCoordRing f ℓ M` lifts to a
`W`-point. -/
theorem exists_hensel_point_lift_yOneCoordRing {N M : ℕ} [NeZero N] [NeZero M]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M)
    {W : Type*} [CommRing W] [Algebra (CoeffRingAtPrime f ℓ) W]
    (I : Ideal W) [IsAdicComplete I W]
    (P : yOneCoordRing f ℓ M →ₐ[CoeffRingAtPrime f ℓ] W ⧸ I) :
    ∃ P_lift : yOneCoordRing f ℓ M →ₐ[CoeffRingAtPrime f ℓ] W,
      (Ideal.Quotient.mkₐ (CoeffRingAtPrime f ℓ) I).comp P_lift = P := by
  have _ := formallySmooth_yOneCoordRing f ℓ h4 hℓM
  exact exists_hensel_point_lift_of_formallySmooth I P

/-- **Jacobi–Zariski Criterion for Formal Étaleness**: if `T` is formally smooth over `R` and the
base-change differential map `T ⊗[S] Ω[S⁄R] →ₗ[T] Ω[T⁄R]` is bijective, then `T` is formally étale
over `S`. -/
theorem formallyEtale_of_formallySmooth_of_bijective_mapBaseChange
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallySmooth R T]
    (hbij : Function.Bijective (KaehlerDifferential.mapBaseChange R S T)) :
    Algebra.FormallyEtale S T := by
  have hsubΩ : Subsingleton Ω[T⁄S] := by
    refine subsingleton_iff.mpr fun x y ↦ ?_
    suffices ∀ z : Ω[T⁄S], z = 0 by rw [this x, this y]
    intro z
    obtain ⟨w, rfl⟩ := KaehlerDifferential.map_surjective R S T z
    obtain ⟨u, rfl⟩ := hbij.2 w
    exact (KaehlerDifferential.exact_mapBaseChange_map R S T _).mpr ⟨u, rfl⟩
  have hsubH1 : Subsingleton (Algebra.H1Cotangent S T) := by
    refine subsingleton_iff.mpr fun x y ↦ ?_
    suffices ∀ z : Algebra.H1Cotangent S T, z = 0 by rw [this x, this y]
    intro z
    have hδ : Algebra.H1Cotangent.δ R S T z = 0 := by
      apply hbij.1
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T _).mpr ⟨z, rfl⟩
    obtain ⟨v, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ R S T z).mp hδ
    rw [Subsingleton.elim v 0, map_zero]
  exact ⟨hsubΩ, hsubH1⟩

/-- **Local Formal-Étale Coordinate Criterion on a Smooth `R`-Algebra**: let `A` be a formally
smooth `R`-algebra with finitely generated `Ω[A⁄R]`, let `κ` be a field with a `κ`-point
`P : A →ₐ[R] κ`, and let `x : A`. If `1 ⊗ₜ dx` is a `κ`-basis of the cotangent fiber
`κ ⊗[A] Ω[A⁄R]` (nonzero and spanning), then there exists a principal open `D(g)` containing `P`
(`IsUnit (P g)`) on which `Localization.Away g` is formally étale over `R[X]` via `X ↦ x`. -/
theorem exists_formallyEtale_away_of_kaehler_fiber_basis
    {R A κ : Type*} [CommRing R] [CommRing A] [Field κ]
    [Algebra R A] [Algebra R κ] [Algebra.FormallySmooth R A] [Module.Finite A Ω[A⁄R]]
    (P : A →ₐ[R] κ) (x : A)
    (hne : let _ : Algebra A κ := P.toRingHom.toAlgebra
      (1 : κ) ⊗ₜ[A] KaehlerDifferential.D R A x ≠ 0)
    (hspan : let _ : Algebra A κ := P.toRingHom.toAlgebra
      Submodule.span κ {(1 : κ) ⊗ₜ[A] KaehlerDifferential.D R A x} = ⊤) :
    ∃ g : A, IsUnit (P g) ∧
      let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
      have : IsScalarTower R R[X] A :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ by simp [RingHom.algebraMap_toAlgebra]
      Algebra.FormallyEtale R[X] (Localization.Away g) := by
  classical
  let _ : Algebra A κ := P.toRingHom.toAlgebra
  have hne' : (1 : κ) ⊗ₜ[A] KaehlerDifferential.D R A x ≠ 0 := hne
  have hspan' : Submodule.span κ {(1 : κ) ⊗ₜ[A] KaehlerDifferential.D R A x} = ⊤ := hspan
  let q : Ideal A := RingHom.ker P.toRingHom
  have _ : q.IsPrime := RingHom.ker_isPrime P.toRingHom
  -- Step 1: Cokernel `N = Ω[A⁄R] ⧸ (A · dx)` vanishes after tensoring with `κ`, hence at `q`.
  let N : Type _ := Ω[A⁄R] ⧸ Submodule.span A {KaehlerDifferential.D R A x}
  let mkN : Ω[A⁄R] →ₗ[A] N := Submodule.mkQ _
  have hκN_zero : ∀ z : κ ⊗[A] N, z = 0 := fun z ↦ by
    obtain ⟨u, rfl⟩ := LinearMap.lTensor_surjective κ (Submodule.mkQ_surjective _) z
    have hu : u ∈ Submodule.span κ {(1 : κ) ⊗ₜ[A] KaehlerDifferential.D R A x} := by
      rw [hspan']; trivial
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearMap.lTensor_tmul]
    have hdx0 : mkN (KaehlerDifferential.D R A x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_singleton _))
    rw [hdx0, TensorProduct.tmul_zero]
  let Aq : Type _ := Localization.AtPrime q
  let Pq : Aq →+* κ :=
    IsLocalization.lift (M := q.primeCompl) (g := P.toRingHom) fun ⟨s, hs⟩ ↦
      isUnit_iff_ne_zero.mpr hs
  let _ : Algebra Aq κ := Pq.toAlgebra
  have _ : IsScalarTower A Aq κ := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change P a = Pq (algebraMap A Aq a)
    exact (IsLocalization.lift_eq (M := q.primeCompl) _ a).symm
  let κq : Type _ := IsLocalRing.ResidueField Aq
  have hkerPq : IsLocalRing.maximalIdeal Aq ≤ RingHom.ker Pq := by
    intro y hy
    rw [RingHom.mem_ker]
    by_contra hy0
    have hy_not_unit : ¬ IsUnit y := (IsLocalRing.mem_maximalIdeal y).mp hy
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl y
    have ha_mem : a ∈ q := by
      by_contra ha_not
      have ha_unit : IsUnit (algebraMap A Aq a) :=
        IsLocalization.map_units Aq (⟨a, ha_not⟩ : q.primeCompl)
      have hmk_unit : IsUnit (IsLocalization.mk' Aq a s) :=
        isUnit_of_mul_isUnit_left (by rw [IsLocalization.mk'_spec]; exact ha_unit)
      exact hy_not_unit hmk_unit
    have hPa : P a = 0 := ha_mem
    have h1 : Pq (IsLocalization.mk' Aq a s) * P s.1 = P a := by
      have h := congrArg Pq (IsLocalization.mk'_spec Aq a s)
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h
      exact h
    rw [hPa] at h1
    have hPs : P s.1 ≠ 0 := s.2
    exact hy0 (mul_right_cancel₀ hPs (by rw [zero_mul]; exact h1))
  let κqToκ : κq →+* κ := Ideal.Quotient.lift (IsLocalRing.maximalIdeal Aq) Pq hkerPq
  let _ : Algebra κq κ := κqToκ.toAlgebra
  have _ : IsScalarTower Aq κq κ := IsScalarTower.of_algebraMap_eq fun y ↦ rfl
  have _ : IsScalarTower A κq κ := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A Aq κ, IsScalarTower.algebraMap_apply Aq κq κ,
      ← IsScalarTower.algebraMap_apply A Aq κq]
  have hκqN_zero : ∀ v : κq ⊗[A] N, v = 0 := fun v ↦ by
    obtain ⟨π, hπ1⟩ := exists_linear_retraction_one κq κ
    let eAssoc : κ ⊗[κq] (κq ⊗[A] N) ≃ₗ[κq] κ ⊗[A] N :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange A κq κq κ N
    have h1v : (1 : κ) ⊗ₜ[κq] v = 0 := eAssoc.injective (by rw [map_zero]; exact hκN_zero _)
    let retr : (κ ⊗[κq] (κq ⊗[A] N)) →ₗ[κq] (κq ⊗[A] N) :=
      (TensorProduct.lid κq (κq ⊗[A] N)).toLinearMap.comp (π.rTensor (κq ⊗[A] N))
    have hrv := congrArg retr h1v
    simpa [retr, hπ1] using hrv
  -- Apply Nakayama on `Aq ⊗[A] N`.
  have hAqN_zero : ∀ w : Aq ⊗[A] N, w = 0 := by
    have _ : Module.Finite A N := Module.Finite.of_surjective mkN (Submodule.mkQ_surjective _)
    have _ : Module.Finite Aq (Aq ⊗[A] N) := inferInstance
    have htop_le : (⊤ : Submodule Aq (Aq ⊗[A] N)) ≤
        IsLocalRing.maximalIdeal Aq • (⊤ : Submodule Aq (Aq ⊗[A] N)) := by
      intro w _
      let mTop : Submodule Aq (Aq ⊗[A] N) :=
        IsLocalRing.maximalIdeal Aq • (⊤ : Submodule Aq (Aq ⊗[A] N))
      let eQuot : ((Aq ⊗[A] N) ⧸ mTop) ≃ₗ[Aq] κq ⊗[Aq] (Aq ⊗[A] N) :=
        (TensorProduct.quotTensorEquivQuotSMul (Aq ⊗[A] N) (IsLocalRing.maximalIdeal Aq)).symm
      let eCancel : κq ⊗[Aq] (Aq ⊗[A] N) ≃ₗ[Aq] κq ⊗[A] N :=
        TensorProduct.AlgebraTensorModule.cancelBaseChange A Aq Aq κq N
      have hw0 : Submodule.mkQ mTop w = 0 :=
        eQuot.injective (eCancel.injective (by rw [map_zero, map_zero]; exact hκqN_zero _))
      exact (Submodule.Quotient.mk_eq_zero _).mp hw0
    have hbot : (⊤ : Submodule Aq (Aq ⊗[A] N)) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal Aq) ⊤
        (Module.Finite.fg_top (R := Aq) (M := Aq ⊗[A] N)) htop_le
        (le_of_eq (IsLocalRing.ringJacobson_eq_maximalIdeal Aq).symm)
    intro w
    have hw : w ∈ (⊥ : Submodule Aq (Aq ⊗[A] N)) := hbot ▸ trivial
    simpa using hw
  -- Spread surjectivity of `a ↦ a • dx` to a principal open `D(g₁)` with `P g₁ ≠ 0`.
  have hloc_kill : ∀ m : N, ∃ t : A, P t ≠ 0 ∧ t • m = 0 := fun m ↦ by
    have hm0 : (TensorProduct.mk A Aq N 1) m = (TensorProduct.mk A Aq N 1) 0 := by
      simpa using hAqN_zero ((1 : Aq) ⊗ₜ[A] m)
    obtain ⟨⟨t, ht⟩, htm⟩ :=
      (IsLocalizedModule.eq_iff_exists q.primeCompl (TensorProduct.mk A Aq N 1)).mp hm0
    exact ⟨t, ht, by simpa using htm⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := Ω[A⁄R])
  choose t_fn ht_ne ht_kill using fun ω : Ω[A⁄R] ↦ hloc_kill (mkN ω)
  let g₁ : A := ∏ ω ∈ s, t_fn ω
  have hg₁_ne : P g₁ ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun ω _ ↦ ht_ne ω
  have hg₁_unit : IsUnit (P g₁) := isUnit_iff_ne_zero.mpr hg₁_ne
  have hg₁_span : ∀ ω : Ω[A⁄R], g₁ • ω ∈ Submodule.span A {KaehlerDifferential.D R A x} := by
    intro ω
    have hω_mem : ω ∈ Submodule.span A (s : Set Ω[A⁄R]) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hω_mem
    · intro u hu
      have hdvd : t_fn u ∣ g₁ := Finset.dvd_prod_of_mem t_fn hu
      obtain ⟨c, hc⟩ := hdvd
      have hu_mem : t_fn u • u ∈ Submodule.span A {KaehlerDifferential.D R A x} :=
        (Submodule.Quotient.mk_eq_zero _).mp (by
          change mkN (t_fn u • u) = 0
          rw [map_smul]
          exact ht_kill u)
      rw [hc, mul_comm, mul_smul]
      exact Submodule.smul_mem _ c hu_mem
    · simp
    · intro u v _ _ hu hv; rw [smul_add]; exact Submodule.add_mem _ hu hv
    · intro a u _ hu; rw [smul_comm]; exact Submodule.smul_mem _ a hu
  -- Step 2: On `A₁ = Localization.Away g₁`, `φ₁ : A₁ →ₗ Ω[A₁⁄R]` (`1 ↦ dx`) is surjective & splits!
  let A₁ : Type _ := Localization.Away g₁
  have _ : Algebra.FormallyEtale A A₁ := Algebra.FormallyEtale.of_isLocalization (.powers g₁)
  have _ : Algebra.FormallySmooth R A₁ := Algebra.FormallySmooth.comp R A A₁
  have _ : Module.Projective A₁ Ω[A₁⁄R] := inferInstance
  let dx₁ : Ω[A₁⁄R] := KaehlerDifferential.D R A₁ (algebraMap A A₁ x)
  let φ₁ : A₁ →ₗ[A₁] Ω[A₁⁄R] := LinearMap.toSpanSingleton A₁ Ω[A₁⁄R] dx₁
  have hφ₁_surj : Function.Surjective φ₁ := by
    intro ω₁
    obtain ⟨z, rfl⟩ := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A A₁).surjective ω₁
    induction z using TensorProduct.inductionOn with
    | tmul a₁ ω =>
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hg₁_span ω)
      have hg₁_u : IsUnit (algebraMap A A₁ g₁) := IsLocalization.Away.algebraMap_isUnit g₁
      refine ⟨a₁ * (↑hg₁_u.unit⁻¹ : A₁) * algebraMap A A₁ c, ?_⟩
      change (a₁ * (↑hg₁_u.unit⁻¹ : A₁) * algebraMap A A₁ c) • dx₁ =
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A A₁ (a₁ ⊗ₜ[A] ω)
      rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul]
      have hmap : algebraMap A A₁ g₁ • KaehlerDifferential.map R R A A₁ ω =
          algebraMap A A₁ c • dx₁ := by
        rw [IsScalarTower.algebraMap_smul A₁ g₁, IsScalarTower.algebraMap_smul A₁ c,
          ← map_smul, ← hc, map_smul, KaehlerDifferential.map_D]
      have hmap' : KaehlerDifferential.map R R A A₁ ω =
          ((↑hg₁_u.unit⁻¹ : A₁) * algebraMap A A₁ c) • dx₁ := by
        rw [mul_smul, ← hmap, ← mul_smul, hg₁_u.val_inv_mul, one_smul]
      rw [hmap', mul_assoc, mul_smul]
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨u₁, hu₁⟩ := ih₁
      obtain ⟨u₂, hu₂⟩ := ih₂
      exact ⟨u₁ + u₂, by rw [map_add, map_add, hu₁, hu₂]⟩
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property φ₁ LinearMap.id hφ₁_surj
  let e : A₁ := 1 - sec dx₁
  have hφ₁_e : φ₁ e = 0 := by
    have h1 : φ₁ (sec dx₁) = dx₁ := LinearMap.congr_fun hsec dx₁
    change (1 - sec dx₁) • dx₁ = 0
    rw [sub_smul, one_smul]
    exact sub_eq_zero.mpr (by simpa [φ₁] using h1.symm)
  have he_idem : e * (1 - e) = 0 := by
    have h1 : sec (φ₁ e) = e * sec dx₁ := by
      change sec (e • dx₁) = e * sec dx₁
      rw [map_smul, smul_eq_mul]
    rw [hφ₁_e, map_zero] at h1
    have h1e : 1 - e = sec dx₁ := by simp [e]
    rw [h1e]
    exact h1.symm
  -- Show `P₁ e = 0`, where `P₁ : A₁ →ₐ[R] κ` lifts `P`.
  let P₁ : A₁ →ₐ[R] κ := awayLiftAlgHom g₁ P hg₁_unit
  have hP₁_map : ∀ a : A, P₁ (algebraMap A A₁ a) = P a := awayLiftAlgHom_algebraMap g₁ P hg₁_unit
  let P₁_lin : A₁ →ₗ[A] κ :=
    { toFun := P₁
      map_add' := map_add P₁
      map_smul' := fun a y ↦ by
        change P₁ (a • y) = P a * P₁ y
        rw [Algebra.smul_def, map_mul, hP₁_map] }
  let Ψ : Ω[A₁⁄R] →ₗ[A] κ ⊗[A] Ω[A⁄R] :=
    (P₁_lin.rTensor Ω[A⁄R]).comp
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A A₁).symm.toLinearMap
        |>.restrictScalars A)
  have hΨ_e : P₁ e • ((1 : κ) ⊗ₜ[A] KaehlerDifferential.D R A x) = 0 := by
    have h0 : Ψ (e • dx₁) = 0 := by rw [show e • dx₁ = φ₁ e from rfl, hφ₁_e, map_zero]
    have hsymm : (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A A₁).symm (e • dx₁) =
        e ⊗ₜ[A] KaehlerDifferential.D R A x := by
      rw [map_smul, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hval : Ψ (e • dx₁) = P₁ e ⊗ₜ[A] KaehlerDifferential.D R A x := by
      change (P₁_lin.rTensor Ω[A⁄R])
        ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A A₁).symm (e • dx₁)) = _
      rw [hsymm]
      rfl
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← hval]
    exact h0
  have hP₁e : P₁ e = 0 := (smul_eq_zero.mp hΨ_e).resolve_right hne'
  -- Step 3: Invert `1 - e` via `b : A` with `P b ≠ 0`; set `g := g₁ * b`.
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hbn⟩ := IsLocalization.surj (Submonoid.powers g₁) (1 - e)
  have hPb_ne : P b ≠ 0 := by
    have h1 := congrArg P₁ hbn
    rw [map_mul, map_sub, map_one, hP₁e, sub_zero, one_mul, hP₁_map, hP₁_map, map_pow] at h1
    rw [← h1]
    exact pow_ne_zero n hg₁_ne
  let g : A := g₁ * b
  have hg_unit : IsUnit (P g) :=
    isUnit_iff_ne_zero.mpr (by rw [map_mul]; exact mul_ne_zero hg₁_ne hPb_ne)
  let Ag : Type _ := Localization.Away g
  -- Map `A₁ → Ag` since `g₁ ∣ g`.
  have hg₁_Ag : IsUnit (algebraMap A Ag g₁) := by
    have hgu : IsUnit (algebraMap A Ag (g₁ * b)) := IsLocalization.Away.algebraMap_isUnit g
    rw [map_mul] at hgu
    exact isUnit_of_mul_isUnit_left hgu
  have hb_Ag : IsUnit (algebraMap A Ag b) := by
    have hgu : IsUnit (algebraMap A Ag (g₁ * b)) := IsLocalization.Away.algebraMap_isUnit g
    rw [map_mul] at hgu
    exact isUnit_of_mul_isUnit_right hgu
  let ι₁ : A₁ →+* Ag := IsLocalization.Away.lift g₁ hg₁_Ag
  let _ : Algebra A₁ Ag := ι₁.toAlgebra
  have _ : IsScalarTower A A₁ Ag := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap A Ag a = ι₁ (algebraMap A A₁ a)
    exact (IsLocalization.Away.lift_eq g₁ hg₁_Ag a).symm
  have _ : IsScalarTower R A₁ Ag := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R A A₁, ← IsScalarTower.algebraMap_apply A A₁ Ag,
      ← IsScalarTower.algebraMap_apply R A Ag]
  have _ : Algebra.FormallyEtale A Ag := Algebra.FormallyEtale.of_isLocalization (.powers g)
  have _ : Algebra.FormallyEtale A₁ Ag := Algebra.FormallyEtale.of_restrictScalars (R := A)
  have _ : Algebra.FormallySmooth R Ag := Algebra.FormallySmooth.comp R A Ag
  -- `ι₁ e = 0` in `Ag` because `ι₁ (1 - e)` is a unit.
  have hι₁_1e_unit : IsUnit (ι₁ (1 - e)) := by
    have h1 := congrArg ι₁ hbn
    have hι₁_map : ∀ a : A, ι₁ (algebraMap A A₁ a) = algebraMap A Ag a :=
      IsLocalization.Away.lift_eq g₁ hg₁_Ag
    rw [map_mul, hι₁_map, hι₁_map] at h1
    exact isUnit_of_mul_isUnit_left (h1.symm ▸ hb_Ag)
  have hι₁e : ι₁ e = 0 := by
    have h0 := congrArg ι₁ he_idem
    rw [map_mul, map_zero] at h0
    exact hι₁_1e_unit.mul_left_eq_zero.mp h0
  -- Base-changing `φ₁` and `sec` to `Ag` yields an isomorphism `Ag ≃ₗ[Ag] Ω[Ag⁄R]`.
  let dxg : Ω[Ag⁄R] := KaehlerDifferential.D R Ag (algebraMap A Ag x)
  let eK : Ag ⊗[A₁] Ω[A₁⁄R] ≃ₗ[Ag] Ω[Ag⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A₁ Ag
  let eA₁ : Ag ⊗[A₁] A₁ ≃ₗ[Ag] Ag := TensorProduct.AlgebraTensorModule.rid A₁ Ag Ag
  let φg : Ag →ₗ[Ag] Ω[Ag⁄R] := LinearMap.toSpanSingleton Ag Ω[Ag⁄R] dxg
  have hφg_eq : (φg : Ag → Ω[Ag⁄R]) = eK ∘ (φ₁.baseChange Ag) ∘ eA₁.symm := by
    funext a
    change a • dxg = eK ((φ₁.baseChange Ag) (a ⊗ₜ[A₁] (1 : A₁)))
    rw [LinearMap.baseChange_tmul]
    change a • dxg = KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A₁ Ag
      (a ⊗ₜ[A₁] ((1 : A₁) • dx₁))
    rw [one_smul, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D,
      ← IsScalarTower.algebraMap_apply A A₁ Ag]
  have hφ₁_bc_bij : Function.Bijective (φ₁.baseChange Ag) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨sec.baseChange Ag, ?_, ?_⟩
    · intro z
      induction z using TensorProduct.inductionOn with
      | tmul ag a₁ =>
        simp only [LinearMap.baseChange_tmul]
        have hsec_a₁ : sec (φ₁ a₁) = a₁ * (1 - e) := by
          change sec (a₁ • dx₁) = a₁ * (1 - e)
          rw [map_smul, smul_eq_mul]
          simp [e]
        rw [hsec_a₁, show a₁ * (1 - e) = (1 - e) • a₁ from mul_comm _ _,
          ← TensorProduct.smul_tmul, Algebra.smul_def,
          show algebraMap A₁ Ag (1 - e) = 1 by
            change ι₁ (1 - e) = 1
            rw [map_sub, map_one, hι₁e, sub_zero],
          one_mul]
      | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    · intro z
      induction z using TensorProduct.inductionOn with
      | tmul ag ω₁ =>
        simp only [LinearMap.baseChange_tmul]
        rw [show φ₁ (sec ω₁) = ω₁ from LinearMap.congr_fun hsec ω₁]
      | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  have hφg_bij : Function.Bijective φg := by
    rw [hφg_eq]
    exact eK.bijective.comp (hφ₁_bc_bij.comp eA₁.symm.bijective)
  -- Step 4: Identify `mapBaseChange R R[X] Ag` with `φg`, then apply Jacobi–Zariski!
  refine ⟨g, hg_unit, ?_⟩
  let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
  have _ : IsScalarTower R R[X] A :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := A) fun r ↦ by
      simp [RingHom.algebraMap_toAlgebra]
  let ePoly : Ag ≃ₗ[R[X]] Ag ⊗[R[X]] Ω[R[X]⁄R] :=
    (TensorProduct.rid R[X] Ag).symm.trans
      (LinearEquiv.lTensor Ag (KaehlerDifferential.polynomialEquiv R).symm)
  have hcomp_mbc : (KaehlerDifferential.mapBaseChange R R[X] Ag) ∘ ePoly = φg := by
    funext a
    change KaehlerDifferential.mapBaseChange R R[X] Ag
      (a ⊗ₜ[R[X]] ((1 : R[X]) • KaehlerDifferential.D R R[X] Polynomial.X)) = a • dxg
    rw [one_smul, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D,
      IsScalarTower.algebraMap_apply R[X] A Ag, RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
  have hmbc_bij : Function.Bijective (KaehlerDifferential.mapBaseChange R R[X] Ag) := by
    have h2 : Function.Bijective
        ((⇑(KaehlerDifferential.mapBaseChange R R[X] Ag) ∘ ⇑ePoly) ∘ ⇑ePoly.symm) :=
      (hcomp_mbc.symm ▸ hφg_bij).comp ePoly.symm.bijective
    convert h2 using 1
    funext z
    simp
  exact formallyEtale_of_formallySmooth_of_bijective_mapBaseChange hmbc_bij

/-- **One-Dimensional Cotangent-Fiber Variant**: when `Module.finrank κ (κ ⊗[A] Ω[A⁄R]) = 1`,
mere generation of `κ ⊗[A] Ω[A⁄R]` by `1 ⊗ₜ dx` already forces `1 ⊗ₜ dx ≠ 0` and therefore yields
a principal open `D(g)` containing `P` on which `Localization.Away g` is formally étale over
`R[X]`. -/
theorem exists_formallyEtale_away_of_kaehler_fiber_span
    {R A κ : Type*} [CommRing R] [CommRing A] [Field κ]
    [Algebra R A] [Algebra R κ] [Algebra.FormallySmooth R A] [Module.Finite A Ω[A⁄R]]
    (P : A →ₐ[R] κ) (x : A)
    (hdim : let _ : Algebra A κ := P.toRingHom.toAlgebra
      Module.finrank κ (κ ⊗[A] Ω[A⁄R]) = 1)
    (hspan : let _ : Algebra A κ := P.toRingHom.toAlgebra
      Submodule.span κ {(1 : κ) ⊗ₜ[A] KaehlerDifferential.D R A x} = ⊤) :
    ∃ g : A, IsUnit (P g) ∧
      let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
      have : IsScalarTower R R[X] A :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ by simp [RingHom.algebraMap_toAlgebra]
      Algebra.FormallyEtale R[X] (Localization.Away g) := by
  let _ : Algebra A κ := P.toRingHom.toAlgebra
  have hne : (1 : κ) ⊗ₜ[A] KaehlerDifferential.D R A x ≠ 0 := by
    intro h0
    have htop : (⊤ : Submodule κ (κ ⊗[A] Ω[A⁄R])) = ⊥ := by
      rw [← hspan, h0, Submodule.span_zero_singleton]
    have hsub : Subsingleton (κ ⊗[A] Ω[A⁄R]) := by
      have h1 : Subsingleton (⊤ : Submodule κ (κ ⊗[A] Ω[A⁄R])) :=
        (Submodule.subsingleton_iff_eq_bot (p := (⊤ : Submodule κ (κ ⊗[A] Ω[A⁄R])))).mpr htop
      exact subsingleton_iff.mpr fun a b ↦
        congrArg Subtype.val (@Subsingleton.elim _ h1 ⟨a, trivial⟩ ⟨b, trivial⟩)
    have hdim0 : Module.finrank κ (κ ⊗[A] Ω[A⁄R]) = 0 := Module.finrank_zero_of_subsingleton
    omega
  exact exists_formallyEtale_away_of_kaehler_fiber_basis P x hne hspan

/-- **End-to-End Hensel Formal Chart Lifting from a Smooth Cotangent Fiber Basis**: combines
`exists_formallyEtale_away_of_kaehler_fiber_basis` with
`FormalTubeLifting.exists_hensel_formal_chart_of_smooth`. -/
theorem exists_hensel_chart_of_smooth_kaehler_fiber
    {R A W : Type*} [CommRing R] [CommRing A] [CommRing W]
    [Algebra R A] [Algebra R W] [Algebra.FormallySmooth R A] [Module.Finite A Ω[A⁄R]]
    (I : Ideal W) [I.IsMaximal] [IsAdicComplete I W]
    (P : A →ₐ[R] W ⧸ I) (x : A)
    (hne : let _ : Field (W ⧸ I) := Ideal.Quotient.field I
      let _ : Algebra A (W ⧸ I) := P.toRingHom.toAlgebra
      (1 : W ⧸ I) ⊗ₜ[A] KaehlerDifferential.D R A x ≠ 0)
    (hspan : let _ : Field (W ⧸ I) := Ideal.Quotient.field I
      let _ : Algebra A (W ⧸ I) := P.toRingHom.toAlgebra
      Submodule.span (W ⧸ I) {(1 : W ⧸ I) ⊗ₜ[A] KaehlerDifferential.D R A x} = ⊤) :
    ∃ (g : A) (P_lift : A →ₐ[R] W) (ψ_P : A →ₐ[R] W⟦X⟧),
      (Ideal.Quotient.mkₐ R I).comp P_lift = P ∧
      IsUnit (P_lift g) ∧
      IsUnit (ψ_P g) ∧
      ψ_P x = PowerSeries.C (P_lift x) + PowerSeries.X ∧
      (∀ a : A, PowerSeries.constantCoeff (ψ_P a) = P_lift a) ∧
      let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
      have : IsScalarTower R R[X] A :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ by simp [RingHom.algebraMap_toAlgebra]
      Algebra.FormallyEtale R[X] (Localization.Away g) := by
  let _ : Field (W ⧸ I) := Ideal.Quotient.field I
  obtain ⟨g, hgP, het⟩ := exists_formallyEtale_away_of_kaehler_fiber_basis P x hne hspan
  obtain ⟨P_lift, ψ_P, hred, hPlu, hψu, hψx, hψc⟩ :=
    exists_hensel_formal_chart_of_smooth I x g P hgP het
  exact ⟨g, P_lift, ψ_P, hred, hPlu, hψu, hψx, hψc, het⟩

/-- **End-to-End Constant-Lift & Residue-Disc Tube Pullback from a Smooth Cotangent Fiber Basis**:
lifts a smooth `(W ⧸ I)`-point `P` to a horizontal-constant `W`-point `P_lift` and discharges the
exact residue-disc tube pullback identity for every `φ_Q` in the `ℓ`-adic residue disc of `P_lift`
via `FormalTubeLifting.kaehler_tube_pullback_of_residue_disc_point`. -/
theorem kaehler_tube_pullback_of_smooth_kaehler_fiber
    {R K_f A W : Type*} {L : Type u}
    [CommRing R] [Field K_f] [CommRing A] [CommRing W] [Field L] [CharZero L]
    [Algebra R A] [Algebra R K_f] [Algebra R W] [Algebra K_f L] [Algebra R L]
    [IsScalarTower R K_f L] [Algebra.FormallySmooth R A] [Module.Finite A Ω[A⁄R]]
    (φ_W : W →+* L) (hφ_R : ∀ r : R, φ_W (algebraMap R W r) = algebraMap R L r)
    (I : Ideal W) [I.IsMaximal] [IsAdicComplete I W] {ℓ : ℕ} (hℓ0 : ℓ ≠ 0)
    (P : A →ₐ[R] W ⧸ I) (x : A)
    (hne : let _ : Field (W ⧸ I) := Ideal.Quotient.field I
      let _ : Algebra A (W ⧸ I) := P.toRingHom.toAlgebra
      (1 : W ⧸ I) ⊗ₜ[A] KaehlerDifferential.D R A x ≠ 0)
    (hspan : let _ : Field (W ⧸ I) := Ideal.Quotient.field I
      let _ : Algebra A (W ⧸ I) := P.toRingHom.toAlgebra
      Submodule.span (W ⧸ I) {(1 : W ⧸ I) ⊗ₜ[A] KaehlerDifferential.D R A x} = ⊤)
    {ω_alg : K_f ⊗[R] Ω[A⁄R]} {B₀ : ℕ} {ω₀ : Ω[A⁄R]}
    (hω₀ : (ℓ : K_f) ^ B₀ • ω_alg = 1 ⊗ₜ[R] ω₀) :
    ∃ (g : A) (P_lift : A →ₐ[R] W),
      (Ideal.Quotient.mkₐ R I).comp P_lift = P ∧
      IsUnit (P_lift g) ∧
      (∀ a : A, formalLaurentCharZeroDeriv L
        (algebraMap L (FormalLaurentCharZero L) (φ_W (P_lift a))) = 0) ∧
      ∀ (φ_Q : A →ₐ[R] W⟦X⟧)
        (_ : ∀ a : A,
          Ideal.Quotient.mk I (PowerSeries.constantCoeff (φ_Q a)) =
            Ideal.Quotient.mk I (P_lift a))
        (U_Q : W⟦X⟧) (_ : φ_Q x = PowerSeries.C (P_lift x) + (ℓ : W) • U_Q),
        ∃ (f_ω : Localization.Away g) (hφ_unit : IsUnit (φ_Q g))
          (ψ_Q : A →ₐ[R] W⟦X⟧) (V_Q : W⟦X⟧) (hV_Q : PowerSeries.constantCoeff V_Q = 0),
          have hsub : PowerSeries.HasSubst ((ℓ : W) • V_Q) :=
            PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV_Q])
          ((ℓ : FormalLaurentCharZero L) ^ B₀)⁻¹ *
              powerSeriesToFormalLaurentCharZero L
                (PowerSeries.map φ_W (awayLiftAlgHom g φ_Q hφ_unit f_ω)) *
            formalLaurentCharZeroDeriv L
              (powerSeriesToFormalLaurentCharZero L (PowerSeries.map φ_W (φ_Q x))) =
          powerSeriesToFormalLaurentCharZero L
            (kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R
              (((PowerSeries.substAlgHom hsub).restrictScalars R).comp ψ_Q) ω_alg) := by
  obtain ⟨g, P_lift, _, hred, hPlu, _, _, _, het⟩ :=
    exists_hensel_chart_of_smooth_kaehler_fiber I P x hne hspan
  refine ⟨g, P_lift, hred, hPlu, fun a ↦ ?_, fun φ_Q hred_Q U_Q hφ_x ↦ ?_⟩
  · exact formalLaurentCharZeroDeriv_hensel_lift_eq_zero
      ((algebraMap L (FormalLaurentCharZero L)).comp φ_W)
      (fun w ↦ isAlgebraic_algebraMap (φ_W w)) P_lift a
  · exact kaehler_tube_pullback_of_residue_disc_point φ_W hφ_R I hℓ0 x g P_lift hPlu het
      hω₀ φ_Q hred_Q U_Q hφ_x

/-- **Concrete `Y₁(M)` Residue-Disc Tube Pullback**: instantiates
`kaehler_tube_pullback_of_smooth_kaehler_fiber` on `yOneCoordRing f ℓ M` (`4 ≤ M`, `¬ ℓ ∣ M`),
extracting the uniform `ℓ`-denominator bound `B₀` automatically from
`ModularDifferential.exists_uniform_prime_denom_kaehler_of_smooth_model`. -/
theorem kaehler_tube_pullback_yOneCoordRing {N M : ℕ} [NeZero N] [NeZero M]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M)
    {W : Type*} {L : Type} [CommRing W] [Algebra (CoeffRingAtPrime f ℓ) W]
    [Field L] [CharZero L] [Algebra (TauCeti.CoefficientField f) L]
    (φ_W : W →+* L)
    (hφ_R : ∀ r : CoeffRingAtPrime f ℓ,
      φ_W (algebraMap (CoeffRingAtPrime f ℓ) W r) =
        algebraMap (TauCeti.CoefficientField f) L (coeffRingAtPrimeHom f ℓ r))
    (I : Ideal W) [I.IsMaximal] [IsAdicComplete I W]
    (P : yOneCoordRing f ℓ M →ₐ[CoeffRingAtPrime f ℓ] W ⧸ I) (x : yOneCoordRing f ℓ M)
    (hne : let _ : Field (W ⧸ I) := Ideal.Quotient.field I
      let _ : Algebra (yOneCoordRing f ℓ M) (W ⧸ I) := P.toRingHom.toAlgebra
      (1 : W ⧸ I) ⊗ₜ[yOneCoordRing f ℓ M]
        KaehlerDifferential.D (CoeffRingAtPrime f ℓ) (yOneCoordRing f ℓ M) x ≠ 0)
    (hspan : let _ : Field (W ⧸ I) := Ideal.Quotient.field I
      let _ : Algebra (yOneCoordRing f ℓ M) (W ⧸ I) := P.toRingHom.toAlgebra
      Submodule.span (W ⧸ I) (Set.singleton ((1 : W ⧸ I) ⊗ₜ[yOneCoordRing f ℓ M]
        KaehlerDifferential.D (CoeffRingAtPrime f ℓ) (yOneCoordRing f ℓ M) x)) = ⊤)
    (ω_alg : let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
        (coeffRingAtPrimeHom f ℓ).toAlgebra
      TauCeti.CoefficientField f ⊗[CoeffRingAtPrime f ℓ]
        Ω[yOneCoordRing f ℓ M⁄CoeffRingAtPrime f ℓ]) :
    let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
      (coeffRingAtPrimeHom f ℓ).toAlgebra
    let _ : Algebra (CoeffRingAtPrime f ℓ) L :=
      ((algebraMap (TauCeti.CoefficientField f) L).comp (coeffRingAtPrimeHom f ℓ)).toAlgebra
    have : IsScalarTower (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) L :=
      IsScalarTower.of_algebraMap_eq (R := CoeffRingAtPrime f ℓ)
        (S := TauCeti.CoefficientField f) (A := L) fun _ ↦ rfl
    ∃ (B₀ : ℕ) (g : yOneCoordRing f ℓ M) (P_lift : yOneCoordRing f ℓ M →ₐ[CoeffRingAtPrime f ℓ] W),
      (Ideal.Quotient.mkₐ (CoeffRingAtPrime f ℓ) I).comp P_lift = P ∧
      IsUnit (P_lift g) ∧
      (∀ a : yOneCoordRing f ℓ M, formalLaurentCharZeroDeriv L
        (algebraMap L (FormalLaurentCharZero L) (φ_W (P_lift a))) = 0) ∧
      ∀ (φ_Q : yOneCoordRing f ℓ M →ₐ[CoeffRingAtPrime f ℓ] W⟦X⟧)
        (_ : ∀ a : yOneCoordRing f ℓ M,
          Ideal.Quotient.mk I (PowerSeries.constantCoeff (φ_Q a)) =
            Ideal.Quotient.mk I (P_lift a))
        (U_Q : W⟦X⟧) (_ : φ_Q x = PowerSeries.C (P_lift x) + (ℓ : W) • U_Q),
        ∃ (f_ω : Localization.Away g) (hφ_unit : IsUnit (φ_Q g))
          (ψ_Q : yOneCoordRing f ℓ M →ₐ[CoeffRingAtPrime f ℓ] W⟦X⟧)
          (V_Q : W⟦X⟧) (hV_Q : PowerSeries.constantCoeff V_Q = 0),
          have hsub : PowerSeries.HasSubst ((ℓ : W) • V_Q) :=
            PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV_Q])
          ((ℓ : FormalLaurentCharZero L) ^ B₀)⁻¹ *
              powerSeriesToFormalLaurentCharZero L
                (PowerSeries.map φ_W (awayLiftAlgHom g φ_Q hφ_unit f_ω)) *
            formalLaurentCharZeroDeriv L
              (powerSeriesToFormalLaurentCharZero L (PowerSeries.map φ_W (φ_Q x))) =
          powerSeriesToFormalLaurentCharZero L
            (kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R
              (((PowerSeries.substAlgHom hsub).restrictScalars (CoeffRingAtPrime f ℓ)).comp ψ_Q)
              ω_alg) := by
  dsimp only
  let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
    (coeffRingAtPrimeHom f ℓ).toAlgebra
  let _ : Algebra (CoeffRingAtPrime f ℓ) L :=
    ((algebraMap (TauCeti.CoefficientField f) L).comp (coeffRingAtPrimeHom f ℓ)).toAlgebra
  have _ : IsScalarTower (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) L :=
    IsScalarTower.of_algebraMap_eq (R := CoeffRingAtPrime f ℓ)
      (S := TauCeti.CoefficientField f) (A := L) fun _ ↦ rfl
  have _ := formallySmooth_yOneCoordRing f ℓ h4 hℓM
  have _ := finite_kaehlerDifferential_yOneCoordRing f ℓ h4 hℓM
  obtain ⟨B₀, ω₀, hω₀, -⟩ := exists_uniform_prime_denom_kaehler_of_smooth_model f ℓ ω_alg
  obtain ⟨g, P_lift, hred, hPlu, hconst, htube⟩ :=
    kaehler_tube_pullback_of_smooth_kaehler_fiber φ_W hφ_R I (Fact.out : ℓ.Prime).ne_zero
      P x hne hspan hω₀
  exact ⟨B₀, g, P_lift, hred, hPlu, hconst, htube⟩

end SmoothYOneAndLocalEtaleCoords

end PaperLib.GaloisRepresentation.ModularNewform.ModularDvrModel
