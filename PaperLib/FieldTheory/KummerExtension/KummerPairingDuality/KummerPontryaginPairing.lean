/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.KummerExtension.PontryaginPairing.KummerGaloisBijection

import PaperLib.FieldTheory.KummerExtension.Capelli

/-!
# Abelian Exponent-`n` Kummer Theory, Tower Functoriality, and Annihilator Orthogonality

This module extends `PaperLib.FieldTheory.KummerExtension.Subgroup`,
`PaperLib.FieldTheory.KummerExtension.Correspondence`,
`PaperLib.FieldTheory.KummerExtension.Pairing`, and
`PaperLib.FieldTheory.KummerExtension.PontryaginPairing.KummerGaloisBijection` under standard
Lean axioms, working directly on the canonical carriers `TauCeti.powerSubgroup`,
`PaperLib.Algebra.kummerRadicandSubgroup`, `PaperLib.IntermediateField.radicandSubgroup`,
`PaperLib.FieldTheory.KummerKrullRadical.kummerPairing`,
`PaperLib.FieldTheory.KummerKrullRadical.kummerDualPairing`, and
`PaperLib.FieldTheory.KummerKrullRadical.kummerFiniteSubgroupOrderIsoAbelianExtension`.

## Main results

* `PaperLib.FieldTheory.KummerExtension.kummerRadicandSubgroup_mono`,
  `PaperLib.FieldTheory.KummerExtension.kummerRadicandSubgroup_congr`,
  `PaperLib.FieldTheory.KummerExtension.kummerRadicandQuotient_exponent_dvd`: functoriality,
  isomorphism invariance, and exponent-divisibility bounds for Kummer radicand subgroups.
* `PaperLib.FieldTheory.KummerExtension.kummerPairing_restrict`,
  `PaperLib.FieldTheory.KummerExtension.kummerPairing_restrict_intermediateField`,
  `PaperLib.FieldTheory.KummerExtension.kummerDualPairing_restrict`,
  `PaperLib.FieldTheory.KummerExtension.kummerPairing_pow_eq_one_and_order_dvd`: tower
  functoriality, inversion/power/zpower laws, and root-of-unity order divisibility for the Kummer
  pairing.
* `PaperLib.FieldTheory.KummerExtension.dedekind_linearIndependent_gal`,
  `PaperLib.FieldTheory.KummerExtension.kummerPairing_nondegenerate_perfect`,
  `PaperLib.FieldTheory.KummerExtension.kummer_finrank_adjoin_eq_card_quotient`,
  `PaperLib.FieldTheory.KummerExtension.kummer_finrank_eq_card_radicandQuotient`,
  `PaperLib.FieldTheory.KummerExtension.kummer_subextension_isAbelianGalois_exponent_dvd`: Dedekind
  independence of Galois automorphisms, perfect Pontryagin duality, and exact degree formulas for
  intermediate fields.
* `PaperLib.FieldTheory.KummerExtension.kummerPairing_leftAnnihilator_iff`,
  `PaperLib.FieldTheory.KummerExtension.kummerPairing_rightAnnihilator_iff`,
  `PaperLib.FieldTheory.KummerExtension.kummerPairing_leftAnnihilator_eq_fixingSubgroup`,
  `PaperLib.FieldTheory.KummerExtension.kummerPairing_rightAnnihilator_eq_fixedField_radicand`,
  `PaperLib.FieldTheory.KummerExtension.kummer_fixingSubgroup_card_mul_radicand_card`,
  `PaperLib.FieldTheory.KummerExtension.kummerFiniteSubgroupOrderIsoAbelianExtension_bot`:
  Pontryagin annihilator orthogonality, degree-cardinality duality, and `⊥` lattice compatibility.
* `PaperLib.FieldTheory.KummerExtension.kummer_biquadratic_kleinFour_rat`,
  `PaperLib.FieldTheory.KummerExtension.kummer_annihilator_sqrt_two_rat`,
  `PaperLib.FieldTheory.KummerExtension.kummer_trivial_pairing_on_squares_rat`,
  `PaperLib.FieldTheory.KummerExtension.kummer_non_exponent_two_subextension_rat`: concrete
  positive and negative examples over `ℚ` (`n = 2`, `ζ = -1`).

## References

* [S. Lang, *Algebra*][serge_lang_algebra], 3rd ed., Graduate Texts in Mathematics 211, Springer,
  New York, 2002, Chapter VI, §8, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren der
  mathematischen Wissenschaften 323, Springer, 2008, doi:10.1007/978-3-540-37889-1.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Grundlehren der mathematischen
  Wissenschaften 322, Springer-Verlag, Berlin, 1999, Chapter IV, §4,
  doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
* S. A. Morris, *Pontryagin Duality and the Structure of Locally Compact Abelian Groups*, London
  Mathematical Society Lecture Note Series, Cambridge University Press, 1977,
  doi:10.1017/cbo9780511600722, ISBN 978-0-521-21543-5.
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990, doi:10.1002/9781118165621,
  ISBN 978-0-471-52364-2.

## Tags

Kummer theory, Kummer pairing, Pontryagin duality, annihilator orthogonality, Dedekind independence,
abelian Galois extension
-/

public section

namespace PaperLib.FieldTheory.KummerExtension

open _root_.IntermediateField _root_.Module _root_.Polynomial
  PaperLib.FieldTheory.KummerKrullRadical

/-! ### 1. Functoriality and Exponent Bounds for Kummer Radicand Subgroups -/

section RadicandFunctoriality

/-- Functorial monotonicity of `PaperLib.Algebra.kummerRadicandSubgroup` along any `K`-algebra
homomorphism `L₁ →ₐ[K] L₂`. -/
theorem kummerRadicandSubgroup_mono {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] (f : L₁ →ₐ[K] L₂) (n : ℕ) :
    PaperLib.Algebra.kummerRadicandSubgroup K L₁ n ≤
      PaperLib.Algebra.kummerRadicandSubgroup K L₂ n := by
  intro a ha
  rcases PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha with ⟨x, hx⟩
  refine PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mpr ⟨f x, ?_⟩
  rw [← map_pow, hx, f.commutes]

/-- Isomorphism invariance of `PaperLib.Algebra.kummerRadicandSubgroup` along any `K`-algebra
equivalence `L₁ ≃ₐ[K] L₂`. -/
theorem kummerRadicandSubgroup_congr {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] (e : L₁ ≃ₐ[K] L₂) (n : ℕ) :
    PaperLib.Algebra.kummerRadicandSubgroup K L₁ n =
      PaperLib.Algebra.kummerRadicandSubgroup K L₂ n :=
  le_antisymm (kummerRadicandSubgroup_mono e.toAlgHom n)
    (kummerRadicandSubgroup_mono e.symm.toAlgHom n)

/-- For any subgroup `Δ ≤ Kˣ`, the quotient `Δ ⧸ ((powMonoidHom n).range.subgroupOf Δ)` has
exponent dividing `n`. -/
theorem kummerRadicandQuotient_exponent_dvd {K : Type*} [Field K] (n : ℕ) (Δ : Subgroup Kˣ) :
    Monoid.exponent (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) ∣ n := by
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun d ↦ ?_
  induction d using QuotientGroup.induction_on with
  | H a =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨(a : Kˣ), by simp⟩

end RadicandFunctoriality

/-! ### 2. Tower Functoriality and Algebraic Laws of the Kummer Pairing -/

section TowerFunctorialityAndAlgebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]

/-- **Tower functoriality of the Kummer pairing:** for any tower `K → M → L` with `M / K` normal
and any subgroup `Δ ≤ Kˣ` whose elements admit `n`-th roots in `M` (hence also in `L`), the Kummer
pairing in `M` evaluated at the restricted automorphism `AlgEquiv.restrictNormalHom M σ` coincides
with the Kummer pairing in `L` evaluated at `σ`. -/
theorem kummerPairing_restrict {M : Type*} [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M] [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ}
    (hrootsM : ∀ a ∈ Δ, ∃ x : M, x ^ n = algebraMap K M a)
    (hrootsL : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    kummerPairing hrootsM (AlgEquiv.restrictNormalHom M σ) d = kummerPairing hrootsL σ d := by
  induction d using QuotientGroup.induction_on with
  | H a =>
    obtain ⟨α, hα⟩ := hrootsM a.1 a.2
    have hαL : (algebraMap M L α) ^ n = algebraMap K L (a : Kˣ) := by
      rw [← map_pow, hα, IsScalarTower.algebraMap_apply K M L]
    have hM := kummerPairing_apply_of_pow_eq hrootsM (AlgEquiv.restrictNormalHom M σ) hα
    have hL := kummerPairing_apply_of_pow_eq hrootsL σ hαL
    apply Subtype.ext
    apply Units.ext
    apply (algebraMap K L).injective
    calc
      algebraMap K L
          ((kummerPairing hrootsM (AlgEquiv.restrictNormalHom M σ) (QuotientGroup.mk a) : Kˣ) : K)
        = algebraMap M L (algebraMap K M
            ((kummerPairing hrootsM (AlgEquiv.restrictNormalHom M σ)
              (QuotientGroup.mk a) : Kˣ) : K)) := by
            rw [IsScalarTower.algebraMap_apply K M L]
      _ = algebraMap M L (AlgEquiv.restrictNormalHom M σ α / α) := by rw [hM]
      _ = algebraMap M L (AlgEquiv.restrictNormalHom M σ α) / algebraMap M L α := map_div₀ _ _ _
      _ = σ (algebraMap M L α) / algebraMap M L α := by
            rw [show AlgEquiv.restrictNormalHom M σ α = σ.restrictNormal M α from rfl,
              AlgEquiv.restrictNormal_commutes σ M α]
      _ = algebraMap K L
          ((kummerPairing hrootsL σ (QuotientGroup.mk a) : Kˣ) : K) := hL.symm

/-- Intermediate-field specialization of tower functoriality for a normal intermediate field
`M : IntermediateField K L`. -/
theorem kummerPairing_restrict_intermediateField [HasEnoughRootsOfUnity K n]
    (M : IntermediateField K L) [Normal K M]
    {Δ : Subgroup Kˣ}
    (hrootsM : ∀ a ∈ Δ, ∃ x : M, x ^ n = algebraMap K M a)
    (hrootsL : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    kummerPairing hrootsM (AlgEquiv.restrictNormalHom M σ) d = kummerPairing hrootsL σ d :=
  kummerPairing_restrict hrootsM hrootsL σ d

/-- Dual form of tower functoriality for `kummerDualPairing`. -/
theorem kummerDualPairing_restrict {M : Type*} [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M] [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ}
    (hrootsM : ∀ a ∈ Δ, ∃ x : M, x ^ n = algebraMap K M a)
    (hrootsL : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) (σ : Gal(L/K)) :
    kummerDualPairing hrootsM d (AlgEquiv.restrictNormalHom M σ) =
      kummerDualPairing hrootsL d σ := by
  rw [kummerDualPairing_apply, kummerDualPairing_apply]
  exact kummerPairing_restrict hrootsM hrootsL σ d

/-- Left inversion law for the Kummer pairing: `⟨σ⁻¹, d⟩ = ⟨σ, d⟩⁻¹`. -/
@[grind =]
theorem kummerPairing_inv_left [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    kummerPairing hroots σ⁻¹ d = (kummerPairing hroots σ d)⁻¹ := by
  rw [map_inv, MonoidHom.inv_apply]

/-- Right inversion law for the Kummer pairing: `⟨σ, d⁻¹⟩ = ⟨σ, d⟩⁻¹`. -/
@[simp, grind =]
theorem kummerPairing_inv_right [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    kummerPairing hroots σ d⁻¹ = (kummerPairing hroots σ d)⁻¹ :=
  map_inv (kummerPairing hroots σ) d

/-- Left natural-power law for the Kummer pairing: `⟨σ ^ k, d⟩ = ⟨σ, d⟩ ^ k`. -/
theorem kummerPairing_pow_left [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) (k : ℕ) (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    kummerPairing hroots (σ ^ k) d = kummerPairing hroots σ d ^ k := by
  rw [map_pow, MonoidHom.pow_apply]

/-- Right natural-power law for the Kummer pairing: `⟨σ, d ^ k⟩ = ⟨σ, d⟩ ^ k`. -/
@[simp]
theorem kummerPairing_pow_right [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) (k : ℕ) :
    kummerPairing hroots σ (d ^ k) = kummerPairing hroots σ d ^ k :=
  map_pow (kummerPairing hroots σ) d k

/-- Left integer-power law for the Kummer pairing: `⟨σ ^ m, d⟩ = ⟨σ, d⟩ ^ m`. -/
theorem kummerPairing_zpow_left [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) (m : ℤ) (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    kummerPairing hroots (σ ^ m) d = kummerPairing hroots σ d ^ m := by
  rw [map_zpow, MonoidHom.zpow_apply]

/-- Right integer-power law for the Kummer pairing: `⟨σ, d ^ m⟩ = ⟨σ, d⟩ ^ m`. -/
@[simp]
theorem kummerPairing_zpow_right [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) (m : ℤ) :
    kummerPairing hroots σ (d ^ m) = kummerPairing hroots σ d ^ m :=
  map_zpow (kummerPairing hroots σ) d m

/-- Every value of the Kummer pairing is an `n`-th root of unity whose multiplicative order
divides `n`. -/
theorem kummerPairing_pow_eq_one_and_order_dvd [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    kummerPairing hroots σ d ^ n = 1 ∧ orderOf (kummerPairing hroots σ d) ∣ n := by
  have hd : d ^ n = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp (kummerRadicandQuotient_exponent_dvd n Δ) d
  have hpow : kummerPairing hroots σ d ^ n = 1 := by
    rw [← kummerPairing_pow_right, hd, kummerPairing_one_right]
  exact ⟨hpow, orderOf_dvd_iff_pow_eq_one.mpr hpow⟩

end TowerFunctorialityAndAlgebra

/-! ### 3. Dedekind Independence, Perfect Pontryagin Duality, and Intermediate-Field Degrees -/

section PerfectDualityAndDegrees

/-- **Dedekind's independence of Galois automorphisms:** distinct automorphisms in `Gal(L/K)` are
`L`-linearly independent as functions `L → L`. -/
theorem dedekind_linearIndependent_gal (K L : Type*) [Field K] [Field L] [Algebra K L] :
    LinearIndependent L (M := L → L) (fun σ : Gal(L/K) ↦ (σ : L → L)) := by
  have hinj : Function.Injective (fun σ : Gal(L/K) ↦ (σ : L →* L)) := by
    intro σ τ h
    exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x
  exact (linearIndependent_monoidHom L L).comp (fun σ : Gal(L/K) ↦ (σ : L →* L)) hinj

/-- **Perfect nondegeneracy of the Kummer pairing:** for any finite abelian Galois extension
`L / K` of exponent dividing `n` over a field `K` with enough `n`-th roots of unity, both
`PaperLib.FieldTheory.KummerKrullRadical.kummerPairing` and
`PaperLib.FieldTheory.KummerKrullRadical.kummerDualPairing` on
`Δ = PaperLib.Algebra.kummerRadicandSubgroup K L n` are bijective. -/
theorem kummerPairing_nondegenerate_perfect (K L : Type*) [Field K] [Field L] [Algebra K L]
    (n : ℕ) [NeZero n] [FiniteDimensional K L] [IsAbelianGalois K L]
    [HasEnoughRootsOfUnity K n] (hexp : Monoid.exponent Gal(L/K) ∣ n) :
    let hroots : ∀ a ∈ PaperLib.Algebra.kummerRadicandSubgroup K L n,
        ∃ x : L, x ^ n = algebraMap K L a :=
      fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha
    Function.Bijective (kummerPairing hroots) ∧ Function.Bijective (kummerDualPairing hroots) := by
  intro hroots
  constructor
  · have heq :
        (kummerPairing hroots : Gal(L/K) → _) = (kummerExponentGaloisDualIso hexp : Gal(L/K) →
          _) := by
      funext σ
      exact (kummerExponentGaloisDualIso_apply hexp σ).symm
    rw [heq]
    exact (kummerExponentGaloisDualIso hexp).bijective
  · have heq :
        (kummerDualPairing hroots : _ → _) = (kummerExponentRadicandDualIso hexp : _ → _) := by
      funext d
      exact (kummerExponentRadicandDualIso_apply hexp d).symm
    rw [heq]
    exact (kummerExponentRadicandDualIso hexp).bijective

/-- Exact degree formula for the radical extension generated by `n`-th roots of a subgroup
`Δ ≤ Kˣ` of finite index over `Δ ∩ (Kˣ)ⁿ`. -/
theorem kummer_finrank_adjoin_eq_card_quotient {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n] {Δ : Subgroup Kˣ}
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Module.finrank K (IntermediateField.adjoin K {x : E | ∃ a ∈ Δ, x ^ n = algebraMap K E a}) =
      Nat.card (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) := by
  rw [← TauCeti.kummerField_def, TauCeti.finrank_kummerField hroots, Subgroup.relIndex,
    Subgroup.index]

/-- Exact degree formula `[L : K] = |PaperLib.Algebra.kummerRadicandSubgroup K L n ⧸ (Kˣ)ⁿ|` for
any finite abelian Galois extension `L / K` of exponent dividing `n`. -/
theorem kummer_finrank_eq_card_radicandQuotient (K L : Type*) [Field K] [Field L] [Algebra K L]
    (n : ℕ) [NeZero n] [FiniteDimensional K L] [IsAbelianGalois K L]
    [HasEnoughRootsOfUnity K n] (hexp : Monoid.exponent Gal(L/K) ∣ n) :
    Module.finrank K L =
      Nat.card (PaperLib.Algebra.kummerRadicandSubgroup K L n ⧸
        ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
          (PaperLib.Algebra.kummerRadicandSubgroup K L n))) := by
  have hcard :=
    kummerExponent_card_gal_eq_card_radicandQuotient (K := K) (L := L) (n := n) hexp
  rwa [IsGalois.card_aut_eq_finrank] at hcard

/-- Every intermediate field `M` of a finite abelian Galois extension `L / K` of exponent dividing
`n` is itself finite-dimensional, abelian Galois over `K` with `Monoid.exponent Gal(M/K) ∣ n`, and
has degree `[M : K] = |PaperLib.IntermediateField.radicandSubgroup n M ⧸ (Kˣ)ⁿ|`. -/
theorem kummer_subextension_isAbelianGalois_exponent_dvd {K L : Type*} [Field K] [Field L]
    [Algebra K L] {n : ℕ} [NeZero n] [FiniteDimensional K L] [IsAbelianGalois K L]
    [HasEnoughRootsOfUnity K n] (hexp : Monoid.exponent Gal(L/K) ∣ n)
    (M : IntermediateField K L) :
    FiniteDimensional K M ∧
      IsAbelianGalois K M ∧
      Monoid.exponent Gal(M/K) ∣ n ∧
      Module.finrank K M =
        Nat.card (PaperLib.IntermediateField.radicandSubgroup n M ⧸
          ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
            (PaperLib.IntermediateField.radicandSubgroup n M))) := by
  have hfd : FiniteDimensional K M := inferInstance
  have hab : IsAbelianGalois K M := IsAbelianGalois.of_algHom M.val
  have hexpM : Monoid.exponent Gal(M/K) ∣ n := by
    have hsurj : Function.Surjective (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M) :=
      AlgEquiv.restrictNormalHom_surjective L
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one] at hexp ⊢
    intro τ
    obtain ⟨σ, rfl⟩ := hsurj τ
    rw [← map_pow, hexp σ, map_one]
  have hfin : Module.finrank K M =
      Nat.card (PaperLib.IntermediateField.radicandSubgroup n M ⧸
        ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
          (PaperLib.IntermediateField.radicandSubgroup n M))) := by
    rw [PaperLib.IntermediateField.radicandSubgroup_def]
    exact kummer_finrank_eq_card_radicandQuotient K M n hexpM
  exact ⟨hfd, hab, hexpM, hfin⟩

end PerfectDualityAndDegrees

/-! ### 4. Pontryagin Annihilator Orthogonality and Lattice Bounds -/

section AnnihilatorOrthogonality

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]

private lemma algEquiv_zpow_apply_of_apply_eq (σ : Gal(L/K)) {x : L} (hfix : σ x = x) (k : ℤ) :
    (σ ^ k) x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, hfix, ih]
  | pred k ih =>
    rw [zpow_sub_one, AlgEquiv.mul_apply]
    have hinv : σ⁻¹ x = x := σ.injective (by simp [hfix])
    rw [hinv, ih]

/-- **Pontryagin left-annihilator characterization:** in a finite abelian Galois extension `L / K`
of exponent dividing `n`, an automorphism `σ : Gal(L/K)` fixes an intermediate field `M` pointwise
iff `σ` pairs trivially with every radical of `M`. -/
theorem kummerPairing_leftAnnihilator_iff [FiniteDimensional K L] [IsAbelianGalois K L]
    [HasEnoughRootsOfUnity K n] (hexp : Monoid.exponent Gal(L/K) ∣ n)
    (M : IntermediateField K L) (σ : Gal(L/K)) :
    σ ∈ M.fixingSubgroup ↔
      ∀ a : PaperLib.Algebra.kummerRadicandSubgroup K L n,
        (a : Kˣ) ∈ PaperLib.IntermediateField.radicandSubgroup n M →
        kummerPairing
          (fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha) σ
          (QuotientGroup.mk a) = 1 := by
  let hroots : ∀ a ∈ PaperLib.Algebra.kummerRadicandSubgroup K L n,
      ∃ x : L, x ^ n = algebraMap K L a :=
    fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha
  constructor
  · intro hσ a haM
    rcases PaperLib.IntermediateField.mem_radicandSubgroup_iff.mp haM with ⟨α, hαM, hα⟩
    exact (kummerPairing_eq_one_iff hroots σ hα).mpr (hσ ⟨α, hαM⟩)
  · intro horth
    obtain ⟨hfdM, habM, hexpM, _⟩ := kummer_subextension_isAbelianGalois_exponent_dvd hexp M
    have hMkum :
        M = TauCeti.kummerField L n (PaperLib.IntermediateField.radicandSubgroup n M) :=
      open PaperLib.IntermediateField
          (finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff_radicandSubgroup) in
      ((finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff_radicandSubgroup M).mp
        ⟨hfdM, habM, hexpM⟩).1
    have hle : M ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
      rw [hMkum, TauCeti.kummerField_le_iff]
      intro a ha x hx
      have haL : a ∈ PaperLib.Algebra.kummerRadicandSubgroup K L n :=
        kummerRadicandSubgroup_mono M.val n
          ((PaperLib.IntermediateField.radicandSubgroup_def n M).symm ▸ ha)
      have hfix : σ x = x :=
        (kummerPairing_eq_one_iff hroots σ hx).mp (horth ⟨a, haL⟩ ha)
      intro τ
      rcases τ.2 with ⟨k, hk⟩
      change (τ : Gal(L/K)) x = x
      rw [← hk]
      exact algEquiv_zpow_apply_of_apply_eq σ hfix k
    intro x
    exact hle x.2 ⟨σ, Subgroup.mem_zpowers σ⟩

/-- **Pontryagin right-annihilator characterization:** for any extension `L / K` over a field `K`
with enough `n`-th roots of unity and any subgroup `H ≤ Gal(L/K)`, a radical
`a ∈ PaperLib.Algebra.kummerRadicandSubgroup K L n` belongs to
`PaperLib.IntermediateField.radicandSubgroup n (IntermediateField.fixedField H)` iff every
`σ ∈ H` pairs trivially with `[a]`. -/
theorem kummerPairing_rightAnnihilator_iff [HasEnoughRootsOfUnity K n]
    (H : Subgroup Gal(L/K)) (a : PaperLib.Algebra.kummerRadicandSubgroup K L n) :
    (a : Kˣ) ∈ PaperLib.IntermediateField.radicandSubgroup n (IntermediateField.fixedField H) ↔
      ∀ σ ∈ H,
        kummerPairing
          (fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha) σ
          (QuotientGroup.mk a) = 1 := by
  let hroots : ∀ a ∈ PaperLib.Algebra.kummerRadicandSubgroup K L n,
      ∃ x : L, x ^ n = algebraMap K L a :=
    fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha
  obtain ⟨α, hα⟩ := hroots a.1 a.2
  constructor
  · intro haH σ hσ
    rcases PaperLib.IntermediateField.mem_radicandSubgroup_iff.mp haH with ⟨β, hβH, hβ⟩
    have hα_mem : α ∈ IntermediateField.fixedField H :=
      (IntermediateField.exists_mem_pow_eq_iff_of_pow_eq
        (IntermediateField.fixedField H) hα).mp ⟨β, hβH, hβ⟩
    exact (kummerPairing_eq_one_iff hroots σ hα).mpr (hα_mem ⟨σ, hσ⟩)
  · intro horth
    have hα_mem : α ∈ IntermediateField.fixedField H := by
      intro σ
      exact (kummerPairing_eq_one_iff hroots σ.1 hα).mp (horth σ.1 σ.2)
    exact PaperLib.IntermediateField.mem_radicandSubgroup_iff.mpr ⟨α, hα_mem, hα⟩

/-- **Subgroup-level left-annihilator orthogonality:** the exact left annihilator in `Gal(L/K)` of
the image of `PaperLib.IntermediateField.radicandSubgroup n M` inside `Δ ⧸ (Kˣ)ⁿ` equals
`M.fixingSubgroup`. -/
theorem kummerPairing_leftAnnihilator_eq_fixingSubgroup [FiniteDimensional K L]
    [IsAbelianGalois K L] [HasEnoughRootsOfUnity K n]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) (M : IntermediateField K L) :
    {σ : Gal(L/K) |
        ∀ d ∈ ((PaperLib.IntermediateField.radicandSubgroup n M).subgroupOf
            (PaperLib.Algebra.kummerRadicandSubgroup K L n)).map
          (QuotientGroup.mk'
            ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
              (PaperLib.Algebra.kummerRadicandSubgroup K L n))),
        kummerPairing
          (fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha) σ
          d = 1} =
      (M.fixingSubgroup : Set Gal(L/K)) := by
  ext σ
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_map, Subgroup.mem_subgroupOf]
  rw [kummerPairing_leftAnnihilator_iff hexp M σ]
  constructor
  · intro h a haM
    exact h _ ⟨a, haM, rfl⟩
  · rintro h d ⟨a, haM, rfl⟩
    exact h a haM

/-- **Subgroup-level right-annihilator orthogonality:** for any extension `L / K` over a field `K`
with enough `n`-th roots of unity and any subgroup `H ≤ Gal(L/K)`, the exact right annihilator of
`H` in `Δ ⧸ (Kˣ)ⁿ` equals the image of
`PaperLib.IntermediateField.radicandSubgroup n (IntermediateField.fixedField H)`. -/
theorem kummerPairing_rightAnnihilator_eq_fixedField_radicand [HasEnoughRootsOfUnity K n]
    (H : Subgroup Gal(L/K)) :
    {d : PaperLib.Algebra.kummerRadicandSubgroup K L n ⧸
          ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
            (PaperLib.Algebra.kummerRadicandSubgroup K L n)) |
        ∀ σ ∈ H,
          kummerPairing
            (fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha) σ
            d = 1} =
      (((PaperLib.IntermediateField.radicandSubgroup n (IntermediateField.fixedField H)).subgroupOf
          (PaperLib.Algebra.kummerRadicandSubgroup K L n)).map
        (QuotientGroup.mk'
          ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
            (PaperLib.Algebra.kummerRadicandSubgroup K L n))) :
        Set _) := by
  ext d
  induction d using QuotientGroup.induction_on with
  | H a =>
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_map, Subgroup.mem_subgroupOf]
    rw [← kummerPairing_rightAnnihilator_iff H a]
    constructor
    · intro ha
      exact ⟨a, ha, rfl⟩
    · rintro ⟨b, hb, hba⟩
      have hquot : b⁻¹ * a ∈ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
          (PaperLib.Algebra.kummerRadicandSubgroup K L n) :=
        (QuotientGroup.eq).mp hba
      have hpow : (b : Kˣ)⁻¹ * (a : Kˣ) ∈ TauCeti.powerSubgroup Kˣ n := by
        rw [TauCeti.powerSubgroup_eq_range_powMonoidHom]
        exact hquot
      have hmem : (b : Kˣ)⁻¹ * (a : Kˣ) ∈
          PaperLib.IntermediateField.radicandSubgroup n (IntermediateField.fixedField H) :=
        PaperLib.IntermediateField.powerSubgroup_le_radicandSubgroup n
          (IntermediateField.fixedField H) hpow
      have hmul := (PaperLib.IntermediateField.radicandSubgroup n
        (IntermediateField.fixedField H)).mul_mem hb hmem
      simpa using hmul

/-- **Degree-and-subgroup duality identity:** for any intermediate field `M` of a finite abelian
Galois extension `L / K` of exponent dividing `n`,
`|M.fixingSubgroup| * |radicandSubgroup n M ⧸ (Kˣ)ⁿ| = |Gal(L/K)|` and
`[L : M] * |radicandSubgroup n M ⧸ (Kˣ)ⁿ| = [L : K]`. -/
theorem kummer_fixingSubgroup_card_mul_radicand_card [FiniteDimensional K L]
    [IsAbelianGalois K L] [HasEnoughRootsOfUnity K n] (hexp : Monoid.exponent Gal(L/K) ∣ n)
    (M : IntermediateField K L) :
    Nat.card M.fixingSubgroup *
        Nat.card (PaperLib.IntermediateField.radicandSubgroup n M ⧸
          ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
            (PaperLib.IntermediateField.radicandSubgroup n M))) =
      Nat.card Gal(L/K) ∧
    Module.finrank M L *
        Nat.card (PaperLib.IntermediateField.radicandSubgroup n M ⧸
          ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
            (PaperLib.IntermediateField.radicandSubgroup n M))) =
      Module.finrank K L := by
  have hM := (kummer_subextension_isAbelianGalois_exponent_dvd hexp M).2.2.2
  have hdeg : Module.finrank K M * Module.finrank M L = Module.finrank K L :=
    Module.finrank_mul_finrank K M L
  rw [hM, mul_comm] at hdeg
  have hfix : Nat.card M.fixingSubgroup = Module.finrank M L :=
    IsGalois.card_fixingSubgroup_eq_finrank M
  rw [IsGalois.card_aut_eq_finrank]
  exact ⟨hfix ▸ hdeg, hdeg⟩

/-- Bottom compatibility of
`PaperLib.FieldTheory.KummerKrullRadical.kummerFiniteSubgroupOrderIsoAbelianExtension`:
the trivial subgroup `⊥ ≤ Kˣ ⧸ (Kˣ)ⁿ` corresponds to the base intermediate field `⊥`. -/
theorem kummerFiniteSubgroupOrderIsoAbelianExtension_bot {E : Type*} [Field E] [Algebra K E]
    [HasEnoughRootsOfUnity K n] (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a) :
    (kummerFiniteSubgroupOrderIsoAbelianExtension hroots ⟨⊥, inferInstance⟩ :
        IntermediateField K E) = ⊥ := by
  rw [coe_kummerFiniteSubgroupOrderIsoAbelianExtension_apply]
  have hcomap : (⊥ : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)).comap
      (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range) = TauCeti.powerSubgroup Kˣ n := by
    ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_bot, ← MonoidHom.mem_ker, QuotientGroup.ker_mk',
      TauCeti.powerSubgroup_eq_range_powMonoidHom]
  rw [hcomap, PaperLib.IntermediateField.kummerField_powerSubgroup]

end AnnihilatorOrthogonality

/-! ### 5. Concrete Positive and Negative Examples over `ℚ` (`n = 2`, `ζ = -1`) -/

section RationalExamples

private lemma rat_hasEnoughRootsOfUnity_two : HasEnoughRootsOfUnity ℚ 2 :=
  primRoot_hasEnoughRootsOfUnity (IsPrimitiveRoot.neg_one_of_two_ne_zero (by norm_num))

private lemma kummerField_self_eq_top {K E : Type*} [Field K] [Field E] [Algebra K E]
    (n : ℕ) (Δ : Subgroup Kˣ) :
    TauCeti.kummerField (TauCeti.kummerField E n Δ) n Δ = ⊤ := by
  set L := TauCeti.kummerField E n Δ
  rw [TauCeti.kummerField_def, eq_top_iff]
  intro x _
  have hmem : (x : E) ∈ TauCeti.kummerField E n Δ := x.2
  rw [TauCeti.kummerField_def] at hmem
  have hsub : IntermediateField.adjoin K {y : E | ∃ a ∈ Δ, y ^ n = algebraMap K E a} ≤
      (IntermediateField.adjoin K {y : L | ∃ a ∈ Δ, y ^ n = algebraMap K L a}).map L.val := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y ⟨a, ha, hy⟩
    have hyL : y ∈ L := by
      change y ∈ TauCeti.kummerField E n Δ
      rw [TauCeti.kummerField_def]
      exact IntermediateField.subset_adjoin K _ ⟨a, ha, hy⟩
    exact (IntermediateField.mem_map _).mpr
      ⟨⟨y, hyL⟩, IntermediateField.subset_adjoin K _ ⟨a, ha, Subtype.ext (by simpa using hy)⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).mp (hsub hmem)
  exact Subtype.ext hyx ▸ hy

private lemma irreducible_X_cube_sub_two_rat : Irreducible ((X : ℚ[X]) ^ 3 - C 2) := by
  refine irreducible_X_pow_sub_C_of_odd (by decide : Odd 3) ?_
  intro p hp hdvd b hb
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd
  subst hp3
  have hnum_int : (b.num : ℤ) ^ 3 = 2 * (b.den : ℤ) ^ 3 := by
    have hq : (b.num : ℚ) ^ 3 = 2 * (b.den : ℚ) ^ 3 := by
      have hden : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
      have h1 : ((b.num : ℚ) / b.den) ^ 3 = 2 := by
        rw [Rat.num_div_den]
        exact hb
      rw [div_pow, div_eq_iff (pow_ne_zero 3 hden)] at h1
      exact h1
    exact_mod_cast hq
  have hnum : b.num.natAbs ^ 3 = 2 * b.den ^ 3 := by
    have h := congrArg Int.natAbs hnum_int
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h
  rcases Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨b.den ^ 3, hnum⟩ with ⟨k, hk⟩
  have hd2 : 2 ∣ b.den := by
    have h4 : 2 ∣ b.den ^ 3 := by
      refine ⟨2 * k ^ 3, ?_⟩
      rw [hk] at hnum
      have hmul : 2 * (2 * (2 * k ^ 3)) = 2 * b.den ^ 3 := by
        calc
          2 * (2 * (2 * k ^ 3)) = (2 * k) ^ 3 := by ring
          _ = 2 * b.den ^ 3 := hnum
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul.symm
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h4
  have hd3 : 2 ∣ Nat.gcd b.num.natAbs b.den := Nat.dvd_gcd ⟨k, hk⟩ hd2
  rw [b.reduced.gcd_eq_one] at hd3
  omega

/-- **Biquadratic Klein-4 duality (`ℚ(√2, √3) / ℚ`):** adjoining square roots of `2` and `3` yields
a degree-`4` abelian Galois extension `L / ℚ` of exponent `2` whose Galois group and canonical
radicand quotient `PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2 ⧸ (ℚˣ)²` both have cardinality
`4`. -/
theorem kummer_biquadratic_kleinFour_rat :
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let u3 : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
    let Δ : Subgroup ℚˣ :=
      (Subgroup.zpowers u2 ⊔ Subgroup.zpowers u3) ⊔ TauCeti.powerSubgroup ℚˣ 2
    let L := TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ
    FiniteDimensional ℚ L ∧ IsAbelianGalois ℚ L ∧ Monoid.exponent Gal(L/ℚ) = 2 ∧
      Module.finrank ℚ L = 4 ∧ Nat.card Gal(L/ℚ) = 4 ∧
      Nat.card (PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2 ⧸
        ((powMonoidHom 2 : ℚˣ →* ℚˣ).range.subgroupOf
          (PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2))) = 4 := by
  intro u2 u3 Δ L
  obtain ⟨hfd, hab, hfin, hexp⟩ := kummer_biquadratic_degree_four_witness_rat
  let instFD : FiniteDimensional ℚ L := hfd
  let instAb : IsAbelianGalois ℚ L := hab
  let instRoots : HasEnoughRootsOfUnity ℚ 2 := rat_hasEnoughRootsOfUnity_two
  have hcardG : Nat.card Gal(L/ℚ) = 4 := by
    rw [IsGalois.card_aut_eq_finrank, hfin]
  have hdeg : Module.finrank ℚ L =
      Nat.card (PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2 ⧸
        ((powMonoidHom 2 : ℚˣ →* ℚˣ).range.subgroupOf
          (PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2))) :=
    kummer_finrank_eq_card_radicandQuotient ℚ L 2 (hexp ▸ dvd_rfl)
  exact ⟨hfd, hab, hexp, hfin, hcardG, hdeg.symm.trans hfin⟩

/-- **Annihilator separation on `ℚ(√2) ≤ ℚ(√2, √3)`:** inside the Klein-4 extension
`L = ℚ(√2, √3) / ℚ`, there is an automorphism `σ : Gal(L/ℚ)` fixing the quadratic subextension
`M = ℚ(√2)` whose Kummer pairing vanishes on `[2]` (`2 ∈ radicandSubgroup 2 M`) yet evaluates to
`-1 ≠ 1` on `[3]`, illustrating nontrivial Pontryagin annihilator orthogonality. -/
theorem kummer_annihilator_sqrt_two_rat :
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let u3 : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
    let Δ : Subgroup ℚˣ :=
      (Subgroup.zpowers u2 ⊔ Subgroup.zpowers u3) ⊔ TauCeti.powerSubgroup ℚˣ 2
    let L := TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ
    let M : IntermediateField ℚ L :=
      IntermediateField.adjoin ℚ {x : L | x ^ 2 = algebraMap ℚ L (u2 : ℚˣ)}
    have _ : HasEnoughRootsOfUnity ℚ 2 :=
      primRoot_hasEnoughRootsOfUnity (IsPrimitiveRoot.neg_one_of_two_ne_zero (by norm_num))
    have hroots : ∀ a ∈ PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2,
        ∃ x : L, x ^ 2 = algebraMap ℚ L a :=
      fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha
    ∃ (σ : Gal(L/ℚ)) (hu2 : u2 ∈ PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2)
      (hu3 : u3 ∈ PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2),
      σ ∈ M.fixingSubgroup ∧
      kummerPairing hroots σ (QuotientGroup.mk ⟨u2, hu2⟩) = 1 ∧
      ((kummerPairing hroots σ (QuotientGroup.mk ⟨u3, hu3⟩) : ℚˣ) : ℚ) = -1 := by
  intro u2 u3 Δ L M
  let hroots : ∀ a ∈ PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2,
      ∃ x : L, x ^ 2 = algebraMap ℚ L a :=
    fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha
  obtain ⟨hfd, hab, hfin, hexp⟩ := kummer_biquadratic_degree_four_witness_rat
  let instFD : FiniteDimensional ℚ L := hfd
  let instAb : IsAbelianGalois ℚ L := hab
  let instRoots : HasEnoughRootsOfUnity ℚ 2 := rat_hasEnoughRootsOfUnity_two
  -- Step 1: Establish that `2, 3 ∈ Δ_2(L/ℚ)` and `2 ∈ Δ_2(M/ℚ)`.
  have hΔ_roots : ∀ a ∈ Δ, ∃ x : L, x ^ 2 = algebraMap ℚ L a :=
    TauCeti.exists_pow_eq_kummerField fun a _ ↦
      IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a) (by norm_num)
  have hu2_Δ : u2 ∈ Δ := Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_zpowers u2))
  have hu3_Δ : u3 ∈ Δ := Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers u3))
  have hu2_rad : u2 ∈ PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2 :=
    PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mpr (hΔ_roots u2 hu2_Δ)
  have hu3_rad : u3 ∈ PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2 :=
    PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mpr (hΔ_roots u3 hu3_Δ)
  have hu2_M : u2 ∈ PaperLib.IntermediateField.radicandSubgroup 2 M := by
    obtain ⟨α, hα⟩ := hΔ_roots u2 hu2_Δ
    exact PaperLib.IntermediateField.mem_radicandSubgroup_iff.mpr
      ⟨α, IntermediateField.subset_adjoin ℚ _ hα, hα⟩
  -- Step 2: Show `3 ∉ Δ_2(M/ℚ)` by comparing `[M : ℚ] ≤ 2` against `[L : ℚ] = 4`.
  have hu3_notM : u3 ∉ PaperLib.IntermediateField.radicandSubgroup 2 M := by
    intro hu3M
    have hsup_le : Δ ≤ PaperLib.IntermediateField.radicandSubgroup 2 M :=
      sup_le (sup_le (Subgroup.zpowers_le.mpr hu2_M) (Subgroup.zpowers_le.mpr hu3M))
        (PaperLib.IntermediateField.powerSubgroup_le_radicandSubgroup 2 M)
    have hcard_M : Module.finrank ℚ M = 4 := by
      have hL_rad : PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2 = Δ := by
        have h1 := PaperLib.IntermediateField.radicandSubgroup_kummerField_eq_self
          (K := ℚ) (E := L) (n := 2) (Δ := Δ) le_sup_right hΔ_roots
        rwa [kummerField_self_eq_top 2 Δ, PaperLib.IntermediateField.radicandSubgroup_top] at h1
      have hM_rad_eq : PaperLib.IntermediateField.radicandSubgroup 2 M =
          PaperLib.Algebra.kummerRadicandSubgroup ℚ L 2 :=
        le_antisymm
          ((PaperLib.IntermediateField.radicandSubgroup_top (K := ℚ) (E := L) (n := 2)) ▸
            PaperLib.IntermediateField.radicandSubgroup_mono (le_top : M ≤ ⊤))
          (hL_rad ▸ hsup_le)
      have hexp_dvd : Monoid.exponent Gal(L/ℚ) ∣ 2 := hexp ▸ dvd_rfl
      rw [(kummer_subextension_isAbelianGalois_exponent_dvd (n := 2) hexp_dvd M).2.2.2,
        hM_rad_eq, ← kummer_finrank_eq_card_radicandQuotient ℚ L 2 hexp_dvd, hfin]
    have hM_le2 : Module.finrank ℚ M ≤ 2 := by
      obtain ⟨α, hα⟩ := hΔ_roots u2 hu2_Δ
      have hM_eq : M = ℚ⟮α⟯ := by
        refine le_antisymm (IntermediateField.adjoin_le_iff.mpr fun β hβ ↦ ?_)
          (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
            (IntermediateField.subset_adjoin ℚ _ hα)))
        rcases eq_or_eq_neg_of_sq_eq_sq β α (by simpa [sq, hα] using hβ) with hβα | hβα
        · rw [hβα]
          exact IntermediateField.mem_adjoin_simple_self ℚ α
        · rw [hβα]
          exact neg_mem (IntermediateField.mem_adjoin_simple_self ℚ α)
      rw [hM_eq]
      have hint : IsIntegral ℚ α :=
        IsAlgebraic.isIntegral ⟨X ^ 2 - C (u2 : ℚ), X_pow_sub_C_ne_zero (by decide) _, by
          simp [hα]⟩
      rw [IntermediateField.adjoin.finrank hint]
      have hd : minpoly ℚ α ∣ X ^ 2 - C (u2 : ℚ) := minpoly.dvd ℚ α (by simp [hα])
      have hdeg := Polynomial.natDegree_le_of_dvd hd (X_pow_sub_C_ne_zero (by decide) _)
      simpa using hdeg
    omega
  -- Step 3: Extract `σ ∈ M.fixingSubgroup` pairing to `1` on `[2]` and `-1` on `[3]`.
  have hnot : ¬ ∀ σ ∈ M.fixingSubgroup,
      kummerPairing hroots σ (QuotientGroup.mk ⟨u3, hu3_rad⟩) = 1 := by
    intro hall
    have hmem := (kummerPairing_rightAnnihilator_iff M.fixingSubgroup ⟨u3, hu3_rad⟩).mpr hall
    rw [IsGalois.fixedField_fixingSubgroup] at hmem
    exact hu3_notM hmem
  push Not at hnot
  rcases hnot with ⟨σ, hσM, hσ_ne⟩
  refine ⟨σ, hu2_rad, hu3_rad, hσM, ?_, ?_⟩
  · have hexp_dvd : Monoid.exponent Gal(L/ℚ) ∣ 2 := hexp ▸ dvd_rfl
    exact (kummerPairing_leftAnnihilator_iff (n := 2) hexp_dvd M σ).mp hσM ⟨u2, hu2_rad⟩ hu2_M
  · have hpow : (kummerPairing hroots σ (QuotientGroup.mk ⟨u3, hu3_rad⟩)) ^ 2 = 1 :=
      (kummerPairing_pow_eq_one_and_order_dvd hroots σ _).1
    have hval_sq :
        (((kummerPairing hroots σ (QuotientGroup.mk ⟨u3, hu3_rad⟩) : ℚˣ) : ℚ)) ^ 2 = 1 := by
      have hval_sq_eval := congrArg (fun z : rootsOfUnity 2 ℚ ↦ ((z : ℚˣ) : ℚ)) hpow
      simpa using hval_sq_eval
    rcases sq_eq_one_iff.mp hval_sq with h1 | hm1
    · exact False.elim (hσ_ne (Subtype.ext (Units.ext (by simpa using h1))))
    · exact hm1

/-- **Trivial pairing on rational squares (`4 ∈ (ℚˣ)²`):** the unit `4 : ℚˣ` belongs to
`TauCeti.powerSubgroup ℚˣ 2`, and therefore pairs trivially (`= 1`) under
`PaperLib.FieldTheory.KummerKrullRadical.kummerPairing` with every automorphism `σ : Gal(L/ℚ)`
in any extension `L / ℚ` and any subgroup `Δ ≤ ℚˣ` containing `4`. -/
theorem kummer_trivial_pairing_on_squares_rat :
    let _ : HasEnoughRootsOfUnity ℚ 2 :=
      primRoot_hasEnoughRootsOfUnity (IsPrimitiveRoot.neg_one_of_two_ne_zero (by norm_num))
    let u4 : ℚˣ := Units.mk0 (4 : ℚ) (by norm_num)
    u4 ∈ TauCeti.powerSubgroup ℚˣ 2 ∧
      ∀ (L : Type*) [Field L] [Algebra ℚ L] {Δ : Subgroup ℚˣ}
        (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ 2 = algebraMap ℚ L a)
        (hu4 : u4 ∈ Δ) (σ : Gal(L/ℚ)),
        kummerPairing hroots σ (QuotientGroup.mk ⟨u4, hu4⟩) = 1 := by
  intro hru u4
  let instRoots : HasEnoughRootsOfUnity ℚ 2 := hru
  have hu4_pow : u4 ∈ TauCeti.powerSubgroup ℚˣ 2 := by
    rw [TauCeti.powerSubgroup_eq_range_powMonoidHom]
    exact ⟨Units.mk0 (2 : ℚ) (by norm_num), Units.ext (by norm_num [u4])⟩
  refine ⟨hu4_pow, ?_⟩
  intro L _ _ Δ hroots hu4 σ
  rw [kummerPairing_mk_apply]
  have hu4_mem : (⟨u4, hu4⟩ : Δ) ∈ (powMonoidHom 2 : ℚˣ →* ℚˣ).range.subgroupOf Δ := by
    rw [Subgroup.mem_subgroupOf, ← TauCeti.powerSubgroup_eq_range_powMonoidHom]
    exact hu4_pow
  exact kummerUnitPairing_eq_one_of_mem_pow hroots σ hu4_mem

/-- **Non-exponent-`2` cubic subextension (`ℚ(2^{1/3}) / ℚ`):** inside `AlgebraicClosure ℚ`, there
exists a finite subextension `L` of degree `3` over `ℚ` (realized by `ℚ(2^{1/3})`) that does not
satisfy the exponent-`2` abelian Kummer condition
`IsAbelianGalois ℚ L ∧ Monoid.exponent Gal(L/ℚ) ∣ 2`. -/
theorem kummer_non_exponent_two_subextension_rat :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ L ∧ Module.finrank ℚ L = 3 ∧
        ¬ (IsAbelianGalois ℚ L ∧ Monoid.exponent Gal(L/ℚ) ∣ 2) := by
  obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) 3
  have hint : IsIntegral ℚ α :=
    IsAlgebraic.isIntegral ⟨X ^ 3 - C 2, X_pow_sub_C_ne_zero (by decide) 2, by simp [hα]⟩
  have hmin : minpoly ℚ α = X ^ 3 - C 2 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_cube_sub_two_rat (by simp [hα])
      (monic_X_pow_sub_C 2 (by decide))).symm
  have hfin : Module.finrank ℚ ℚ⟮α⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  have hfd : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hint
  refine ⟨ℚ⟮α⟯, hfd, hfin, ?_⟩
  rintro ⟨hab, hexp⟩
  let instAb : IsAbelianGalois ℚ ℚ⟮α⟯ := hab
  have hcard : Nat.card Gal(ℚ⟮α⟯/ℚ) = 3 := by
    rw [IsGalois.card_aut_eq_finrank, hfin]
  have hdvd_card : Monoid.exponent Gal(ℚ⟮α⟯/ℚ) ∣ 3 :=
    hcard ▸ Group.exponent_dvd_nat_card
  have hexp_eq_one : Monoid.exponent Gal(ℚ⟮α⟯/ℚ) = 1 :=
    Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 2 3) hexp hdvd_card
  have instSub : Subsingleton Gal(ℚ⟮α⟯/ℚ) :=
    ⟨fun σ τ ↦ by
      have h1 := Monoid.pow_exponent_eq_one σ
      have h2 := Monoid.pow_exponent_eq_one τ
      rw [hexp_eq_one, pow_one] at h1 h2
      exact h1.trans h2.symm⟩
  have h1 : Nat.card Gal(ℚ⟮α⟯/ℚ) = 1 := Nat.card_unique
  omega

end RationalExamples

end PaperLib.FieldTheory.KummerExtension

end
