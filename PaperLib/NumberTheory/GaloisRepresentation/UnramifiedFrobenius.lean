module

public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import PaperLib.NumberTheory.ModularityLifting.BigImage
public import PaperLib.RingTheory.Frobenius.Arithmetic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Inertia

/-!
# Absolute Galois Primes, Arithmetic Frobenius Elements, and Unramified $\mathrm{GL}_2$ Invariants

This module develops standard Lean axioms for primes and arithmetic Frobenius elements of
$\mathcal{O}_{\overline{\mathbb{Q}}}$ above rational primes together with canonical Frobenius
invariants of unramified two-dimensional representations of
$\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$:

1. **Primes, transitivity, arithmetic Frobenius elements, and finite-layer inertia in
   $\mathcal{O}_{\overline{\mathbb{Q}}}$**: existence of prime ideals above $(\ell)\mathbb{Z}$
   (`AlgebraicClosure.exists_prime_liesOver_ratPrime`), transitivity of
   $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ on primes above $(\ell)\mathbb{Z}$
   (`AlgebraicClosure.exists_smul_eq_of_liesOver_ratPrime`), Krull-compactness construction of
   arithmetic Frobenius elements (`AlgebraicClosure.exists_isArithFrobAt_above_ratPrime`,
   `AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime`), and the dictionary between absolute
   inertia containment and number-field ramification
   (`AlgebraicClosure.inertia_le_fixingSubgroup_iff_notMem_ramifiedPrimes`).
2. **Unramified $\mathrm{GL}_2$ representations, canonical Frobenius invariants, and distinct
   eigenvalues**: representation transport across `Field.absoluteGaloisGroup.toAlgEquiv`
   (`Matrix.GeneralLinearGroup.ofAbsoluteGaloisGroupEquiv`), unramifiedness at a rational prime and
   outside an integer modulus (`Matrix.GeneralLinearGroup.IsUnramifiedAtRatPrime`,
   `Matrix.GeneralLinearGroup.IsUnramifiedOutsideNat`), inertia-coset uniqueness and global
   conjugacy of Frobenius images (`Matrix.GeneralLinearGroup.apply_eq_of_isArithFrobAt`,
   `Matrix.GeneralLinearGroup.exists_conj_apply_of_isArithFrobAt`), well-defined Frobenius trace,
   squared-Frobenius trace, determinant, characteristic polynomial, and discriminant
   (`Matrix.GeneralLinearGroup.frobTrace`, `Matrix.GeneralLinearGroup.frobSqTrace`,
   `Matrix.GeneralLinearGroup.frobDet`, `Matrix.GeneralLinearGroup.frobCharpoly`,
   `Matrix.GeneralLinearGroup.frobDiscr`) with the $2 \times 2$ identity
   `Matrix.GeneralLinearGroup.two_mul_trace_sq_sub_trace_sq`,
   functoriality, conjugation invariance, and the discriminant-diagonalizability criterion
   (`Matrix.GeneralLinearGroup.HasDistinctFrobEigenvaluesAt`).
3. **Non-vacuity and ramification-sharpness witnesses (under standard Lean axioms)**: the trivial
   representation over
   $\mathbb{Q}$ (scalar, zero Frobenius discriminant) and the $p$-adic cyclotomic diagonal
   representation $\mathrm{diag}(1, \chi_{\mathrm{cyc}, p})$
   (`Matrix.GeneralLinearGroup.cyclotomicDiagRep`) over $\mathbb{Q}_p$, which at primes $\ell \ne p$
   has trace $1 + \ell$, determinant $\ell$, nonzero discriminant $(1 - \ell)^2$, and distinct
   Frobenius eigenvalues, while at $\ell = p$ it is ramified.

## Main declarations

- `AlgebraicClosure.exists_prime_liesOver_ratPrime`,
  `AlgebraicClosure.exists_smul_eq_of_liesOver_ratPrime`,
  `AlgebraicClosure.exists_isArithFrobAt_above_ratPrime`,
  `AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime`,
  `AlgebraicClosure.inertia_le_fixingSubgroup_iff_notMem_ramifiedPrimes`.
- `Matrix.GeneralLinearGroup.ofAbsoluteGaloisGroupEquiv`,
  `Matrix.GeneralLinearGroup.IsUnramifiedAtRatPrime`,
  `Matrix.GeneralLinearGroup.isUnramifiedAtRatPrime_of_exists_prime`,
  `Matrix.GeneralLinearGroup.IsUnramifiedOutsideNat`,
  `Matrix.GeneralLinearGroup.apply_eq_of_isArithFrobAt`,
  `Matrix.GeneralLinearGroup.exists_conj_apply_of_isArithFrobAt`.
- `Matrix.GeneralLinearGroup.frobTrace`, `Matrix.GeneralLinearGroup.frobSqTrace`,
  `Matrix.GeneralLinearGroup.frobDet`, `Matrix.GeneralLinearGroup.frobCharpoly`,
  `Matrix.GeneralLinearGroup.frobDiscr`, `Matrix.GeneralLinearGroup.two_mul_trace_sq_sub_trace_sq`,
  `Matrix.GeneralLinearGroup.HasDistinctFrobEigenvaluesAt`,
  `Matrix.GeneralLinearGroup.hasDistinctFrobEigenvaluesAt_iff_frobDiscr_ne_zero`,
  `Matrix.GeneralLinearGroup.HasDistinctFrobEigenvaluesAt.exists_isDiag_conj`,
  `Matrix.GeneralLinearGroup.HasDistinctFrobEigenvaluesAt.not_isScalarGL2`.
- `Matrix.GeneralLinearGroup.diagOneGL2`, `Matrix.GeneralLinearGroup.cyclotomicDiagRep`,
  `Matrix.GeneralLinearGroup.isUnramifiedAtRatPrime_cyclotomicDiagRep_of_ne`,
  `Matrix.GeneralLinearGroup.frobTrace_cyclotomicDiagRep`,
  `Matrix.GeneralLinearGroup.frobDet_cyclotomicDiagRep`,
  `Matrix.GeneralLinearGroup.frobDiscr_cyclotomicDiagRep`,
  `Matrix.GeneralLinearGroup.hasDistinctFrobEigenvaluesAt_cyclotomicDiagRep_padic`,
  `Matrix.GeneralLinearGroup.not_isUnramifiedAtRatPrime_cyclotomicDiagRep_padic_self`.
-/

public section

open scoped NumberField MatrixGroups Pointwise

local notation "G_ℚ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ
local notation "𝓞_ℚ̄" => 𝓞 (AlgebraicClosure ℚ)

/-! ### 1. Primes, Transitivity, and Arithmetic Frobenius in `𝓞 (AlgebraicClosure ℚ)` -/

namespace AlgebraicClosure

private lemma isPrime_span_ratPrime {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hℓ)

private lemma liesOver_under_ringOfIntegers (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    (Q : Ideal 𝓞_ℚ̄) (p : Ideal ℤ) [Q.LiesOver p] : (Q.under (𝓞 L)).LiesOver p :=
  ⟨by rw [Ideal.under_under]; exact Ideal.LiesOver.over⟩

private lemma exists_galois_of_antitone_nonempty
    (S : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) → Set G_ℚ)
    (hclosed : ∀ L, IsClosed (S L)) (hanti : Antitone S) (hne : ∀ L, (S L).Nonempty) :
    ∃ σ : G_ℚ, ∀ L, σ ∈ S L := by
  obtain ⟨σ, hσ⟩ := CompactSpace.iInter_nonempty hclosed fun s ↦ by
    obtain ⟨σ, hσ⟩ := hne (s.sup id)
    exact ⟨σ, Set.mem_iInter₂.mpr fun L hL ↦ hanti (s.le_sup (f := id) hL) hσ⟩
  exact ⟨σ, Set.mem_iInter.mp hσ⟩

private lemma algebraMap_mapRingHom_inclusion
    {M₁ M₂ : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)} (h : M₁ ≤ M₂) (x : 𝓞 M₁) :
    algebraMap (𝓞 M₂) 𝓞_ℚ̄
        (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x) =
      algebraMap (𝓞 M₁) 𝓞_ℚ̄ x := by
  ext; rfl

private lemma mapRingHom_inclusion_mem_under
    {M₁ M₂ : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)} (h : M₁ ≤ M₂)
    (Q : Ideal 𝓞_ℚ̄) (x : 𝓞 M₁) :
    NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x ∈
      Q.under (𝓞 M₂) ↔ x ∈ Q.under (𝓞 M₁) := by
  simp only [Ideal.mem_under, algebraMap_mapRingHom_inclusion]

private lemma mapRingHom_inclusion_restrictNormal_smul
    {M₁ M₂ : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)} (h : M₁ ≤ M₂)
    (σ : G_ℚ) (x : 𝓞 M₁) :
    NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom
        (σ.restrictNormal M₁ • x) =
      σ.restrictNormal M₂ •
        NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x := by
  have hinj : Function.Injective (algebraMap (𝓞 M₂) 𝓞_ℚ̄) := fun a b hab ↦ by
    ext
    exact congrArg (algebraMap 𝓞_ℚ̄ (AlgebraicClosure ℚ)) hab
  apply hinj
  rw [algebraMap_mapRingHom_inclusion, NumberField.algebraMap_restrictNormal_smul,
    NumberField.algebraMap_restrictNormal_smul, algebraMap_mapRingHom_inclusion]

/-- For every rational prime $\ell$, there exists a prime ideal $Q$ of
$\mathcal{O}_{\overline{\mathbb{Q}}}$ lying over $(\ell)\mathbb{Z}$. -/
theorem exists_prime_liesOver_ratPrime {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ Q : Ideal 𝓞_ℚ̄, Q.IsPrime ∧ Q.LiesOver (Ideal.span {(ℓ : ℤ)}) := by
  have _ : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).IsPrime := isPrime_span_ratPrime hℓ
  have hker : RingHom.ker (algebraMap ℤ 𝓞_ℚ̄) ≤ Ideal.span {(ℓ : ℤ)} := fun x hx ↦ by
    rw [Int.cast_eq_zero.mp (RingHom.mem_ker.mp hx)]; exact zero_mem _
  obtain ⟨Q, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞_ℚ̄) (Ideal.span {(ℓ : ℤ)}) hker
  exact ⟨Q, hQp, ⟨hQu.symm⟩⟩

/-- The absolute Galois group $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ acts transitively
on the prime ideals of $\mathcal{O}_{\overline{\mathbb{Q}}}$ lying over $(\ell)\mathbb{Z}$. -/
theorem exists_smul_eq_of_liesOver_ratPrime {ℓ : ℕ} (hℓ : ℓ.Prime) (Q₁ Q₂ : Ideal 𝓞_ℚ̄)
    [Q₁.IsPrime] [Q₁.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q₂.IsPrime] [Q₂.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    ∃ σ : G_ℚ, σ • Q₁ = Q₂ := by
  have _ : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).IsPrime := isPrime_span_ratPrime hℓ
  let S : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) → Set G_ℚ :=
    fun L ↦ {σ | σ.restrictNormal L • Q₁.under (𝓞 L) = Q₂.under (𝓞 L)}
  have hclosed : ∀ L, IsClosed (S L) := fun L ↦
    (isClosed_discrete {τ : L ≃ₐ[ℚ] L | τ • Q₁.under (𝓞 L) = Q₂.under (𝓞 L)}).preimage
      (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)
  have hanti : Antitone S := fun M₁ M₂ h σ hσ ↦ by
    ext x
    have hinv₁ : (σ.restrictNormal M₁)⁻¹ = σ⁻¹.restrictNormal M₁ :=
      (map_inv (AlgEquiv.restrictNormalHom M₁.toIntermediateField) σ).symm
    have hinv₂ : (σ.restrictNormal M₂)⁻¹ = σ⁻¹.restrictNormal M₂ :=
      (map_inv (AlgEquiv.restrictNormalHom M₂.toIntermediateField) σ).symm
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← mapRingHom_inclusion_mem_under h Q₁, hinv₁,
      mapRingHom_inclusion_restrictNormal_smul h σ⁻¹, ← hinv₂,
      ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ, mapRingHom_inclusion_mem_under h Q₂]
  have hne : ∀ L, (S L).Nonempty := fun L ↦ by
    have : NumberField L := ⟨⟩
    have _ := liesOver_under_ringOfIntegers L.toIntermediateField Q₁ (Ideal.span {(ℓ : ℤ)})
    have _ := liesOver_under_ringOfIntegers L.toIntermediateField Q₂ (Ideal.span {(ℓ : ℤ)})
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
      (Ideal.span {(ℓ : ℤ)}) (Q₁.under (𝓞 L)) (Q₂.under (𝓞 L)) (L ≃ₐ[ℚ] L)
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) τ
    have hmem : σ ∈ S L := by
      change AlgEquiv.restrictNormalHom L.toIntermediateField σ • _ = _
      rw [hσ, hτ]
    exact ⟨σ, hmem⟩
  obtain ⟨σ, hσ⟩ := exists_galois_of_antitone_nonempty S hclosed hanti hne
  refine ⟨σ, Ideal.ext fun x ↦ ?_⟩
  let L := FiniteGaloisIntermediateField.adjoin ℚ {(x : AlgebraicClosure ℚ)}
  let xL : 𝓞 L := ⟨⟨(x : AlgebraicClosure ℚ), FiniteGaloisIntermediateField.subset_adjoin ℚ _ rfl⟩,
    (isIntegral_algebraMap_iff (A := L) (B := AlgebraicClosure ℚ)).mp x.2⟩
  have hxL : algebraMap (𝓞 L) 𝓞_ℚ̄ xL = x := by ext; rfl
  have hinv : (σ.restrictNormal L)⁻¹ = σ⁻¹.restrictNormal L :=
    (map_inv (AlgEquiv.restrictNormalHom L.toIntermediateField) σ).symm
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hxL,
    ← NumberField.algebraMap_restrictNormal_smul, ← hinv, ← Ideal.mem_under,
    ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ L, Ideal.mem_under]

/-- For every rational prime $\ell$ and prime ideal $Q$ of $\mathcal{O}_{\overline{\mathbb{Q}}}$
lying over $(\ell)\mathbb{Z}$, there exists an arithmetic Frobenius element
$\sigma \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ at $Q$ over $\mathbb{Z}$. -/
theorem exists_isArithFrobAt_above_ratPrime {ℓ : ℕ} (hℓ : ℓ.Prime) (Q : Ideal 𝓞_ℚ̄)
    [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    ∃ σ : G_ℚ, IsArithFrobAt ℤ σ Q := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let S : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) → Set G_ℚ :=
    fun L ↦ {σ | IsArithFrobAt ℤ (σ.restrictNormal L) (Q.under (𝓞 L))}
  have hclosed : ∀ L, IsClosed (S L) := fun L ↦
    (isClosed_discrete {τ : L ≃ₐ[ℚ] L | IsArithFrobAt ℤ τ (Q.under (𝓞 L))}).preimage
      (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)
  have hanti : Antitone S := fun M₁ M₂ h σ hσ x ↦ by
    rw [MulSemiringAction.toAlgHom_apply, ← mapRingHom_inclusion_mem_under h Q, map_sub, map_pow,
      mapRingHom_inclusion_restrictNormal_smul h σ x, Ideal.under_under]
    have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = Nat.card (ℤ ⧸ (Q.under (𝓞 M₂)).under ℤ) := by
      rw [Ideal.under_under]
    rw [hcard]
    exact hσ _
  have hne : ∀ L, (S L).Nonempty := fun L ↦ by
    have : NumberField L := ⟨⟩
    have _ := liesOver_under_ringOfIntegers L.toIntermediateField Q (Ideal.span {(ℓ : ℤ)})
    obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (K := L) (p := ℓ)
      (Q.under (𝓞 L))
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) τ
    have hmem : σ ∈ S L := by
      change IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom L.toIntermediateField σ) _
      rwa [hσ]
    exact ⟨σ, hmem⟩
  obtain ⟨σ, hσ⟩ := exists_galois_of_antitone_nonempty S hclosed hanti hne
  refine ⟨σ, fun x ↦ ?_⟩
  let L := FiniteGaloisIntermediateField.adjoin ℚ {(x : AlgebraicClosure ℚ)}
  let xL : 𝓞 L := ⟨⟨(x : AlgebraicClosure ℚ), FiniteGaloisIntermediateField.subset_adjoin ℚ _ rfl⟩,
    (isIntegral_algebraMap_iff (A := L) (B := AlgebraicClosure ℚ)).mp x.2⟩
  have hxL : algebraMap (𝓞 L) 𝓞_ℚ̄ xL = x := by ext; rfl
  have hmem := hσ L xL
  rw [Ideal.mem_under, MulSemiringAction.toAlgHom_apply, map_sub,
    NumberField.algebraMap_restrictNormal_smul, map_pow, Ideal.under_under, hxL] at hmem
  exact hmem

/-- For every rational prime $\ell$, there exist a prime ideal $Q$ of
$\mathcal{O}_{\overline{\mathbb{Q}}}$ above $(\ell)\mathbb{Z}$ and an arithmetic Frobenius element
$\sigma \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ at $Q$ over $\mathbb{Z}$. -/
theorem exists_prime_and_isArithFrobAt_ratPrime {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ (Q : Ideal 𝓞_ℚ̄) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(ℓ : ℤ)})) (σ : G_ℚ),
      IsArithFrobAt ℤ σ Q := by
  obtain ⟨Q, hQp, hQl⟩ := exists_prime_liesOver_ratPrime hℓ
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_above_ratPrime hℓ Q
  exact ⟨Q, hQp, hQl, σ, hσ⟩

/-- For any finite Galois intermediate field $L \subseteq \overline{\mathbb{Q}}$, rational prime
$\ell$, and prime ideal $Q$ of $\mathcal{O}_{\overline{\mathbb{Q}}}$ above $(\ell)\mathbb{Z}$, the
inertia subgroup of $Q$ in $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ lies in
$\mathrm{Gal}(\overline{\mathbb{Q}}/L)$ if and only if $\ell$ does not ramify in $L$. -/
theorem inertia_le_fixingSubgroup_iff_notMem_ramifiedPrimes
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    Q.inertia G_ℚ ≤ L.fixingSubgroup ↔ ℓ ∉ NumberField.ramifiedPrimes L := by
  have : NumberField L := ⟨⟩
  have _ : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).IsPrime := isPrime_span_ratPrime hℓ
  refine ⟨fun hle hram ↦ ?_, fun hunr σ hσ ↦ ?_⟩
  · let L₀ : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) := { toIntermediateField := L }
    let T : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) → Set G_ℚ := fun M ↦
      {σ | σ.restrictNormal M ∈ (Q.under (𝓞 M)).inertia (M ≃ₐ[ℚ] M) ∧ σ ∉ L.fixingSubgroup}
    have hclosed : ∀ M, IsClosed (T M) := fun M ↦
      ((isClosed_discrete {τ : M ≃ₐ[ℚ] M | τ ∈ (Q.under (𝓞 M)).inertia (M ≃ₐ[ℚ] M)}).preimage
        (InfiniteGalois.restrictNormalHom_continuous M.toIntermediateField)).inter
        L.fixingSubgroup_isOpen.isClosed_compl
    have hanti : Antitone T := fun M₁ M₂ h σ ⟨hσI, hσL⟩ ↦
      ⟨Ideal.mem_inertia.mpr fun x ↦ by
        rw [← mapRingHom_inclusion_mem_under h Q, map_sub,
          mapRingHom_inclusion_restrictNormal_smul h σ x]
        exact Ideal.mem_inertia.mp hσI _, hσL⟩
    have hne : ∀ M, (T M).Nonempty := fun M ↦ by
      let N : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) := L₀ ⊔ M
      have hLN : L ≤ N.toIntermediateField := le_sup_left (a := L₀) (b := M)
      have : NumberField N := ⟨⟩
      let F : IntermediateField ℚ N := L.comap N.toIntermediateField.val
      have eFL : F ≃ₐ[ℚ] L := AlgEquiv.ofBijective
        ((N.toIntermediateField.val.comp F.val).codRestrict L.toSubalgebra fun y ↦ y.2)
        ⟨fun x y hxy ↦ Subtype.ext (Subtype.ext
          (congrArg (fun z : L.toSubalgebra ↦ (z : AlgebraicClosure ℚ)) hxy)),
          fun y ↦ ⟨⟨⟨y.1, hLN y.2⟩, y.2⟩, rfl⟩⟩
      let _ : NumberField F := NumberField.of_intermediateField F
      have hramF : ℓ ∈ NumberField.ramifiedPrimes F := by rwa [eFL.ramifiedPrimes_eq]
      let H : Subgroup (N ≃ₐ[ℚ] N) := F.fixingSubgroup
      have hHF : IntermediateField.fixedField H = F := IsGalois.fixedField_fixingSubgroup F
      have : IsGaloisGroup H F N := hHF ▸ IsGaloisGroup.fixedField H
      have hnotall : ¬ ∀ P : Ideal (𝓞 N), P.IsPrime → P.LiesOver (Ideal.span {(ℓ : ℤ)}) →
          P.inertia (N ≃ₐ[ℚ] N) ≤ H := by
        rwa [← NumberField.notMem_ramifiedPrimes_iff_forall_inertia_le (K := N) (F := F) H hℓ,
          not_not]
      push Not at hnotall
      obtain ⟨P, hPp, hPl, hPnot⟩ := hnotall
      obtain ⟨τ₀, hτ₀I, hτ₀H⟩ := Set.not_subset.mp hPnot
      have _ : P.IsPrime := hPp
      have _ : P.LiesOver (Ideal.span {(ℓ : ℤ)}) := hPl
      have _ := liesOver_under_ringOfIntegers N.toIntermediateField Q (Ideal.span {(ℓ : ℤ)})
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
        (Ideal.span {(ℓ : ℤ)}) P (Q.under (𝓞 N)) (N ≃ₐ[ℚ] N)
      obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) (g * τ₀ * g⁻¹)
      refine ⟨σ, hanti (le_sup_right (a := L₀) (b := M)) ⟨?_, ?_⟩⟩
      · change AlgEquiv.restrictNormalHom N.toIntermediateField σ ∈ _
        rw [hσ, ← hg, Ideal.mem_inertia_pointwise_smul_iff]
        simpa [mul_assoc] using hτ₀I
      · intro hσL
        apply hτ₀H
        rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
        intro y hy
        obtain ⟨g', hg'⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) g
        have hgy_eq : (g y : AlgebraicClosure ℚ) = g' (y : AlgebraicClosure ℚ) := by
          rw [← hg']; exact AlgEquiv.restrictNormal_commutes g' N y
        have hgyL : (g y : AlgebraicClosure ℚ) ∈ L := by
          have hcommL : (g'.restrictNormal L ⟨(y : AlgebraicClosure ℚ), hy⟩ :
              AlgebraicClosure ℚ) = g' (y : AlgebraicClosure ℚ) :=
            AlgEquiv.restrictNormal_commutes g' L ⟨(y : AlgebraicClosure ℚ), hy⟩
          rw [hgy_eq, ← hcommL]
          exact (g'.restrictNormal L ⟨(y : AlgebraicClosure ℚ), hy⟩).2
        have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσL
          (g y : AlgebraicClosure ℚ) hgyL
        have hcomm : σ (g y : AlgebraicClosure ℚ) = ((g * τ₀ * g⁻¹) (g y) : N) := by
          have hcommN : (σ.restrictNormal N (g y) : AlgebraicClosure ℚ) =
              σ (g y : AlgebraicClosure ℚ) :=
            AlgEquiv.restrictNormal_commutes σ N (g y)
          rw [← hcommN]
          exact congrArg (fun φ : N ≃ₐ[ℚ] N ↦ (φ (g y) : AlgebraicClosure ℚ)) hσ
        have h1 : (g * τ₀ * g⁻¹) (g y) = g y := Subtype.ext (hcomm.symm.trans hfix)
        exact g.injective (by simpa [AlgEquiv.mul_apply] using h1)
    obtain ⟨σ, hσ⟩ := exists_galois_of_antitone_nonempty T hclosed hanti hne
    have hσI : σ ∈ Q.inertia G_ℚ := Ideal.mem_inertia.mpr fun x ↦ by
      let M := FiniteGaloisIntermediateField.adjoin ℚ {(x : AlgebraicClosure ℚ)}
      let xM : 𝓞 M :=
        ⟨⟨(x : AlgebraicClosure ℚ), FiniteGaloisIntermediateField.subset_adjoin ℚ _ rfl⟩,
          (isIntegral_algebraMap_iff (A := M) (B := AlgebraicClosure ℚ)).mp x.2⟩
      have hxM : algebraMap (𝓞 M) 𝓞_ℚ̄ xM = x := by ext; rfl
      have hm := Ideal.mem_inertia.mp (hσ M).1 xM
      rwa [Ideal.mem_under, map_sub, NumberField.algebraMap_restrictNormal_smul, hxM] at hm
    exact (hσ ⊥).2 (hle hσI)
  · have hunr' : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(ℓ : ℤ)}) := by
      simpa [NumberField.mem_ramifiedPrimes_iff, hℓ] using hunr
    have _ := liesOver_under_ringOfIntegers L Q (Ideal.span {(ℓ : ℤ)})
    have he1 : (Q.under (𝓞 L)).ramificationIdx ℤ = 1 :=
      Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunr' (Q.under (𝓞 L))
        inferInstance
    have hp_ne : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hℓ.ne_zero
    have _ : (Q.under (𝓞 L)).IsMaximal := Ideal.IsPrime.isMaximal inferInstance
      (Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne (Q.under (𝓞 L)))
    have hcard : Nat.card ((Q.under (𝓞 L)).inertia (L ≃ₐ[ℚ] L)) = 1 :=
      (Ideal.card_inertia_eq_ramificationIdx ℤ (L ≃ₐ[ℚ] L) (Q.under (𝓞 L))).trans he1
    have hmem : σ.restrictNormal L ∈ (Q.under (𝓞 L)).inertia (L ≃ₐ[ℚ] L) :=
      Ideal.mem_inertia.mpr fun x ↦ by
        rw [Ideal.mem_under, map_sub, NumberField.algebraMap_restrictNormal_smul]
        exact Ideal.mem_inertia.mp hσ _
    have h1 : σ.restrictNormal L = 1 := Subgroup.mem_bot.mp (Subgroup.card_eq_one.mp hcard ▸ hmem)
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hcomm := AlgEquiv.restrictNormal_commutes σ L ⟨y, hy⟩
    rw [h1, AlgEquiv.one_apply] at hcomm
    exact hcomm.symm

end AlgebraicClosure

/-! ### 2. Unramified `GL_2` Representations and Well-Defined Frobenius Invariants -/

namespace Matrix.GeneralLinearGroup

section AbsoluteGaloisBridge
/-- Canonical equivalence between $\mathrm{GL}_n(A)$-valued representations of
`Field.absoluteGaloisGroup K` and of `AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`, induced by
`Field.absoluteGaloisGroup.toAlgEquiv`. -/
@[expose] noncomputable def ofAbsoluteGaloisGroupEquiv {K n A : Type*} [Field K] [DecidableEq n]
    [Fintype n] [CommRing A] :
    (Field.absoluteGaloisGroup K →* GL n A) ≃
      ((AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* GL n A) where
  toFun ρ := ρ.comp Field.absoluteGaloisGroup.toAlgEquiv.symm.toMonoidHom
  invFun ρ := ρ.comp Field.absoluteGaloisGroup.toAlgEquiv.toMonoidHom
  left_inv ρ := by ext σ : 1; simp
  right_inv ρ := by ext σ : 1; simp

/-- Evaluation of `ofAbsoluteGaloisGroupEquiv`. -/
@[simp, grind =] theorem ofAbsoluteGaloisGroupEquiv_apply {K n A : Type*} [Field K] [DecidableEq n]
    [Fintype n] [CommRing A] (ρ : Field.absoluteGaloisGroup K →* GL n A)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    ofAbsoluteGaloisGroupEquiv ρ σ = ρ (Field.absoluteGaloisGroup.toAlgEquiv.symm σ) := rfl

/-- Inverse evaluation of `ofAbsoluteGaloisGroupEquiv`. -/
@[simp, grind =] theorem ofAbsoluteGaloisGroupEquiv_symm_apply {K n A : Type*} [Field K]
    [DecidableEq n] [Fintype n] [CommRing A]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* GL n A)
    (σ : Field.absoluteGaloisGroup K) :
    ofAbsoluteGaloisGroupEquiv.symm ρ σ = ρ (Field.absoluteGaloisGroup.toAlgEquiv σ) := rfl
end AbsoluteGaloisBridge

section UnramifiedAndInvariants
variable {A B : Type*} [CommRing A] [CommRing B]

/-- A representation $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(A)$
is *unramified at $\ell$* if inertia at every prime $Q$ of $\mathcal{O}_{\overline{\mathbb{Q}}}$
above $(\ell)\mathbb{Z}$ lies in $\ker(\rho)$. -/
@[expose] def IsUnramifiedAtRatPrime (ρ : G_ℚ →* GL (Fin 2) A) (ℓ : ℕ) : Prop :=
  ∀ (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})], Q.inertia G_ℚ ≤ ρ.ker

/-- Definitional unfolding of `IsUnramifiedAtRatPrime`. -/
theorem isUnramifiedAtRatPrime_def (ρ : G_ℚ →* GL (Fin 2) A) (ℓ : ℕ) :
    IsUnramifiedAtRatPrime ρ ℓ =
      ∀ (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})], Q.inertia G_ℚ ≤ ρ.ker :=
  rfl

/-- Equivalence characterization of `IsUnramifiedAtRatPrime`. -/
@[grind =] theorem isUnramifiedAtRatPrime_iff {ρ : G_ℚ →* GL (Fin 2) A} {ℓ : ℕ} :
    IsUnramifiedAtRatPrime ρ ℓ ↔
      ∀ (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})], Q.inertia G_ℚ ≤ ρ.ker :=
  Iff.rfl

/-- If $\ell$ is prime and inertia at one prime $Q_0$ above $(\ell)\mathbb{Z}$ lies in $\ker(\rho)$,
then $\rho$ is unramified at $\ell$. -/
theorem isUnramifiedAtRatPrime_of_exists_prime {ρ : G_ℚ →* GL (Fin 2) A} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : ∃ (Q₀ : Ideal 𝓞_ℚ̄) (_ : Q₀.IsPrime) (_ : Q₀.LiesOver (Ideal.span {(ℓ : ℤ)})),
      Q₀.inertia G_ℚ ≤ ρ.ker) : IsUnramifiedAtRatPrime ρ ℓ := by
  rcases h with ⟨Q₀, hQ₀p, hQ₀l, hker⟩
  intro Q hQp hQl τ hτ
  obtain ⟨σ, rfl⟩ := AlgebraicClosure.exists_smul_eq_of_liesOver_ratPrime hℓ Q₀ Q
  simpa [mul_assoc] using ρ.normal_ker.conj_mem _
    (hker (Ideal.mem_inertia_pointwise_smul_iff.mp hτ)) σ

/-- For prime $\ell$, `IsUnramifiedAtRatPrime ρ ℓ` holds iff inertia lies in $\ker(\rho)$ at some
prime $Q_0$ above $(\ell)\mathbb{Z}$. -/
theorem isUnramifiedAtRatPrime_iff_exists_prime {ρ : G_ℚ →* GL (Fin 2) A} {ℓ : ℕ} (hℓ : ℓ.Prime) :
    IsUnramifiedAtRatPrime ρ ℓ ↔
      ∃ (Q₀ : Ideal 𝓞_ℚ̄) (_ : Q₀.IsPrime) (_ : Q₀.LiesOver (Ideal.span {(ℓ : ℤ)})),
        Q₀.inertia G_ℚ ≤ ρ.ker := by
  refine ⟨fun hur ↦ ?_, isUnramifiedAtRatPrime_of_exists_prime hℓ⟩
  obtain ⟨Q₀, hQ₀p, hQ₀l⟩ := AlgebraicClosure.exists_prime_liesOver_ratPrime hℓ
  exact ⟨Q₀, hQ₀p, hQ₀l, hur Q₀⟩

private lemma ker_conjRep {n G R : Type*} [DecidableEq n] [Fintype n] [CommRing R] [Group G]
    (u : GL n R) (ρ : G →* GL n R) : (conjRep u ρ).ker = ρ.ker := by
  ext g; simp [MonoidHom.mem_ker, conjRep_apply, mul_inv_eq_iff_eq_mul]

/-- Unramifiedness at $\ell$ is invariant under matrix conjugation `conjRep u ρ`. -/
@[simp] theorem isUnramifiedAtRatPrime_conjRep_iff (u : GL (Fin 2) A) (ρ : G_ℚ →* GL (Fin 2) A)
    (ℓ : ℕ) : IsUnramifiedAtRatPrime (conjRep u ρ) ℓ ↔ IsUnramifiedAtRatPrime ρ ℓ := by
  simp only [isUnramifiedAtRatPrime_iff, ker_conjRep]

/-- Scalar extension along $\varphi : A \to B$ preserves `IsUnramifiedAtRatPrime`. -/
theorem IsUnramifiedAtRatPrime.map {ρ : G_ℚ →* GL (Fin 2) A} {ℓ : ℕ}
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (φ : A →+* B) :
    IsUnramifiedAtRatPrime ((Matrix.GeneralLinearGroup.map φ).comp ρ) ℓ := fun Q _ _ σ hσ ↦ by
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp (hur Q hσ), map_one]

/-- A representation $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(A)$
is *unramified outside $M \in \mathbb{N}$* if it is unramified at every prime $\ell \nmid M$. -/
@[expose] def IsUnramifiedOutsideNat (ρ : G_ℚ →* GL (Fin 2) A) (M : ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M → IsUnramifiedAtRatPrime ρ ℓ

/-- Definitional unfolding of `IsUnramifiedOutsideNat`. -/
theorem isUnramifiedOutsideNat_def (ρ : G_ℚ →* GL (Fin 2) A) (M : ℕ) :
    IsUnramifiedOutsideNat ρ M = ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M → IsUnramifiedAtRatPrime ρ ℓ := rfl

/-- Equivalence characterization of `IsUnramifiedOutsideNat`. -/
@[grind =] theorem isUnramifiedOutsideNat_iff {ρ : G_ℚ →* GL (Fin 2) A} {M : ℕ} :
    IsUnramifiedOutsideNat ρ M ↔ ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M → IsUnramifiedAtRatPrime ρ ℓ :=
  Iff.rfl

/-- Divisibility monotonicity of `IsUnramifiedOutsideNat` under $M_1 \mid M_2$. -/
theorem IsUnramifiedOutsideNat.mono {ρ : G_ℚ →* GL (Fin 2) A} {M₁ M₂ : ℕ} (hdvd : M₁ ∣ M₂)
    (hur : IsUnramifiedOutsideNat ρ M₁) : IsUnramifiedOutsideNat ρ M₂ :=
  fun ℓ hℓ hndvd ↦ hur ℓ hℓ fun h ↦ hndvd (dvd_trans h hdvd)

/-- If $\rho$ is unramified outside a nonzero integer $M$, only finitely many rational primes are
ramified for $\rho$. -/
theorem IsUnramifiedOutsideNat.finite_not_isUnramifiedAtRatPrime {ρ : G_ℚ →* GL (Fin 2) A}
    {M : ℕ} [NeZero M] (hur : IsUnramifiedOutsideNat ρ M) :
    {ℓ : ℕ | ℓ.Prime ∧ ¬ IsUnramifiedAtRatPrime ρ ℓ}.Finite :=
  (Nat.divisors M).finite_toSet.subset fun ℓ ⟨hℓ, hram⟩ ↦
    Nat.mem_divisors.mpr ⟨by_contra fun hndvd ↦ hram (hur ℓ hℓ hndvd), NeZero.ne M⟩

/-- `IsUnramifiedOutsideNat` is invariant under matrix conjugation `conjRep u ρ`. -/
@[simp] theorem isUnramifiedOutsideNat_conjRep_iff (u : GL (Fin 2) A) (ρ : G_ℚ →* GL (Fin 2) A)
    (M : ℕ) : IsUnramifiedOutsideNat (conjRep u ρ) M ↔ IsUnramifiedOutsideNat ρ M := by
  simp only [isUnramifiedOutsideNat_iff, isUnramifiedAtRatPrime_conjRep_iff]

/-- Matrix conjugation preserves `IsUnramifiedOutsideNat`. -/
theorem IsUnramifiedOutsideNat.conjRep {ρ : G_ℚ →* GL (Fin 2) A} {M : ℕ}
    (hur : IsUnramifiedOutsideNat ρ M) (u : GL (Fin 2) A) :
    IsUnramifiedOutsideNat (Matrix.GeneralLinearGroup.conjRep u ρ) M :=
  (isUnramifiedOutsideNat_conjRep_iff u ρ M).mpr hur

/-- Scalar extension along $\varphi : A \to B$ preserves `IsUnramifiedOutsideNat`. -/
theorem IsUnramifiedOutsideNat.map {ρ : G_ℚ →* GL (Fin 2) A} {M : ℕ}
    (hur : IsUnramifiedOutsideNat ρ M) (φ : A →+* B) :
    IsUnramifiedOutsideNat ((Matrix.GeneralLinearGroup.map φ).comp ρ) M :=
  fun ℓ hℓ hndvd ↦ (hur ℓ hℓ hndvd).map φ

/-- Inertia-coset invariance: if $\rho$ is unramified at $\ell$ and $Q$ lies over
$(\ell)\mathbb{Z}$, any two arithmetic Frobenius elements at $Q$ have equal image under $\rho$. -/
theorem apply_eq_of_isArithFrobAt {ρ : G_ℚ →* GL (Fin 2) A} {ℓ : ℕ}
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ₁ σ₂ : G_ℚ}
    (hσ₁ : IsArithFrobAt ℤ σ₁ Q) (hσ₂ : IsArithFrobAt ℤ σ₂ Q) : ρ σ₁ = ρ σ₂ := by
  have hmem : σ₁ * σ₂⁻¹ ∈ ρ.ker := hur Q ((hσ₂.iff_mul_inv_mem_inertia).mp hσ₁)
  rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hmem

/-- Global conjugacy invariance: if $\ell$ is prime and $\rho$ is unramified at $\ell$, Frobenius
images at any two primes $Q_1, Q_2$ above $(\ell)\mathbb{Z}$ are conjugate in $\mathrm{GL}_2(A)$. -/
theorem exists_conj_apply_of_isArithFrobAt {ρ : G_ℚ →* GL (Fin 2) A} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (Q₁ Q₂ : Ideal 𝓞_ℚ̄)
    [Q₁.IsPrime] [Q₁.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q₂.IsPrime] [Q₂.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ₁ σ₂ : G_ℚ}
    (hσ₁ : IsArithFrobAt ℤ σ₁ Q₁) (hσ₂ : IsArithFrobAt ℤ σ₂ Q₂) :
    ∃ g : GL (Fin 2) A, g * ρ σ₁ * g⁻¹ = ρ σ₂ := by
  obtain ⟨τ, rfl⟩ := AlgebraicClosure.exists_smul_eq_of_liesOver_ratPrime hℓ Q₁ Q₂
  refine ⟨ρ τ, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  exact apply_eq_of_isArithFrobAt hur (τ • Q₁) ((isArithFrobAt_conj_iff τ σ₁ Q₁).mpr hσ₁) hσ₂

private lemma charpoly_conj_gl (g x : GL (Fin 2) A) :
    ((g * x * g⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A).charpoly =
      (x : Matrix (Fin 2) (Fin 2) A).charpoly := by
  rw [Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_mul]

private lemma exists_frobTrace (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) :
    ∃ a : A, ∀ (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] (σ : G_ℚ),
      IsArithFrobAt ℤ σ Q → a = Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) A) := by
  obtain ⟨Q₀, _, _, σ₀, hσ₀⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  refine ⟨Matrix.trace (ρ σ₀ : Matrix (Fin 2) (Fin 2) A), fun Q _ _ σ hσ ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_conj_apply_of_isArithFrobAt hℓ hur Q₀ Q hσ₀ hσ
  have hg' : ρ σ = conjRep g ρ σ₀ := hg.symm
  rw [hg', trace_conjRep_apply]

private lemma exists_frobSqTrace (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) :
    ∃ a : A, ∀ (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] (σ : G_ℚ),
      IsArithFrobAt ℤ σ Q → a = Matrix.trace (ρ (σ ^ 2) : Matrix (Fin 2) (Fin 2) A) := by
  obtain ⟨Q₀, _, _, σ₀, hσ₀⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  refine ⟨Matrix.trace (ρ (σ₀ ^ 2) : Matrix (Fin 2) (Fin 2) A), fun Q _ _ σ hσ ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_conj_apply_of_isArithFrobAt hℓ hur Q₀ Q hσ₀ hσ
  have hg' : ρ (σ ^ 2) = conjRep g ρ (σ₀ ^ 2) := by
    simp only [sq, map_mul, ← hg, conjRep_apply, mul_assoc, inv_mul_cancel_left]
  rw [hg', trace_conjRep_apply]

private lemma exists_frobDet (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) :
    ∃ d : A, ∀ (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] (σ : G_ℚ),
      IsArithFrobAt ℤ σ Q → d = Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) A) := by
  obtain ⟨Q₀, _, _, σ₀, hσ₀⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  refine ⟨Matrix.det (ρ σ₀ : Matrix (Fin 2) (Fin 2) A), fun Q _ _ σ hσ ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_conj_apply_of_isArithFrobAt hℓ hur Q₀ Q hσ₀ hσ
  have hg' : ρ σ = conjRep g ρ σ₀ := hg.symm
  rw [hg', det_conjRep_apply]

private lemma exists_frobCharpoly (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) :
    ∃ P : Polynomial A, ∀ (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
      (σ : G_ℚ), IsArithFrobAt ℤ σ Q → P = Matrix.charpoly (ρ σ : Matrix (Fin 2) (Fin 2) A) := by
  obtain ⟨Q₀, _, _, σ₀, hσ₀⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  refine ⟨Matrix.charpoly (ρ σ₀ : Matrix (Fin 2) (Fin 2) A), fun Q _ _ σ hσ ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_conj_apply_of_isArithFrobAt hℓ hur Q₀ Q hσ₀ hσ
  rw [← hg, charpoly_conj_gl]

/-- Canonical arithmetic Frobenius trace $t_\ell(\rho) = \mathrm{tr}(\rho(\mathrm{Frob}_\ell))$ in
$A$ of a $\mathrm{GL}_2(A)$-valued representation $\rho$ unramified at a prime $\ell$. -/
noncomputable def frobTrace (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) : A :=
  (exists_frobTrace ρ hℓ hur).choose

/-- Canonical squared-Frobenius trace $t_\ell^{(2)}(\rho) = \mathrm{tr}(\rho(\mathrm{Frob}_\ell^2))$
of a $\mathrm{GL}_2(A)$-valued representation $\rho$ unramified at a prime $\ell$. -/
noncomputable def frobSqTrace (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) : A :=
  (exists_frobSqTrace ρ hℓ hur).choose

/-- Canonical arithmetic Frobenius determinant $d_\ell(\rho) = \det(\rho(\mathrm{Frob}_\ell)) \in A$
of a $\mathrm{GL}_2(A)$-valued representation $\rho$ unramified at a prime $\ell$. -/
noncomputable def frobDet (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) : A :=
  (exists_frobDet ρ hℓ hur).choose

/-- Canonical arithmetic Frobenius characteristic polynomial
$\chi_\ell(\rho)(X) = \det(X I_2 - \rho(\mathrm{Frob}_\ell)) \in A[X]$ at an unramified prime. -/
noncomputable def frobCharpoly (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) : Polynomial A :=
  (exists_frobCharpoly ρ hℓ hur).choose

/-- Canonical Frobenius discriminant $\Delta_\ell(\rho) := 2 t_\ell^{(2)}(\rho) - t_\ell(\rho)^2$
in $A$. -/
@[expose] noncomputable def frobDiscr (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) : A :=
  2 * frobSqTrace ρ hℓ hur - frobTrace ρ hℓ hur ^ 2

/-- Definitional expansion of `frobDiscr`. -/
theorem frobDiscr_def (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) :
    frobDiscr ρ hℓ hur = 2 * frobSqTrace ρ hℓ hur - frobTrace ρ hℓ hur ^ 2 := rfl

/-- Evaluation of `frobTrace` at any prime $Q$ above $(\ell)\mathbb{Z}$ and Frobenius $\sigma$. -/
theorem frobTrace_eq (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : G_ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    frobTrace ρ hℓ hur = Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) A) :=
  (exists_frobTrace ρ hℓ hur).choose_spec Q σ hσ

/-- Evaluation of `frobSqTrace` as $\mathrm{tr}(\rho(\sigma^2))$ at any Frobenius $\sigma$. -/
theorem frobSqTrace_eq (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : G_ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    frobSqTrace ρ hℓ hur = Matrix.trace (ρ (σ ^ 2) : Matrix (Fin 2) (Fin 2) A) :=
  (exists_frobSqTrace ρ hℓ hur).choose_spec Q σ hσ

/-- Evaluation of `frobSqTrace` as $\mathrm{tr}(\rho(\sigma)^2)$ at any Frobenius $\sigma$. -/
theorem frobSqTrace_eq_sq (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : G_ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    frobSqTrace ρ hℓ hur = Matrix.trace ((ρ σ : Matrix (Fin 2) (Fin 2) A) ^ 2) := by
  rw [frobSqTrace_eq ρ hℓ hur Q hσ, map_pow, Units.val_pow_eq_pow_val]

/-- Evaluation of `frobDet` at any prime $Q$ above $(\ell)\mathbb{Z}$ and Frobenius $\sigma$. -/
theorem frobDet_eq (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : G_ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    frobDet ρ hℓ hur = Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) A) :=
  (exists_frobDet ρ hℓ hur).choose_spec Q σ hσ

/-- Evaluation of `frobCharpoly` at any prime $Q$ above $(\ell)\mathbb{Z}$ and Frobenius
$\sigma$. -/
theorem frobCharpoly_eq (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : G_ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    frobCharpoly ρ hℓ hur = Matrix.charpoly (ρ σ : Matrix (Fin 2) (Fin 2) A) :=
  (exists_frobCharpoly ρ hℓ hur).choose_spec Q σ hσ

/-- Quadratic expansion $\chi_\ell(\rho)(X) = X^2 - t_\ell(\rho) X + d_\ell(\rho)$ over any
commutative ring $A$. -/
theorem frobCharpoly_eq_X_sq_sub_trace_add_det (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) :
    frobCharpoly ρ hℓ hur =
      Polynomial.X ^ 2 - Polynomial.C (frobTrace ρ hℓ hur) * Polynomial.X +
        Polynomial.C (frobDet ρ hℓ hur) := by
  nontriviality A
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobCharpoly_eq ρ hℓ hur Q hσ, frobTrace_eq ρ hℓ hur Q hσ, frobDet_eq ρ hℓ hur Q hσ,
    Matrix.charpoly_fin_two]

/-- Universal $2 \times 2$ Newton–Cayley–Hamilton identity
$2\,\mathrm{tr}(M^2) - (\mathrm{tr}\,M)^2 = (\mathrm{tr}\,M)^2 - 4\det M$. -/
theorem two_mul_trace_sq_sub_trace_sq (M : Matrix (Fin 2) (Fin 2) A) :
    2 * Matrix.trace (M ^ 2) - Matrix.trace M ^ 2 = Matrix.trace M ^ 2 - 4 * Matrix.det M := by
  simp only [sq, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Expression $\Delta_\ell(\rho) = t_\ell(\rho)^2 - 4 d_\ell(\rho)$. -/
theorem frobDiscr_eq_trace_sq_sub_four_det (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) :
    frobDiscr ρ hℓ hur = frobTrace ρ hℓ hur ^ 2 - 4 * frobDet ρ hℓ hur := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobDiscr_def, frobSqTrace_eq_sq ρ hℓ hur Q hσ, frobTrace_eq ρ hℓ hur Q hσ,
    frobDet_eq ρ hℓ hur Q hσ, two_mul_trace_sq_sub_trace_sq]

/-- Pointwise evaluation of `frobDiscr` at any Frobenius $\sigma$ above $(\ell)\mathbb{Z}$. -/
theorem frobDiscr_eq_apply (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : G_ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    frobDiscr ρ hℓ hur =
      2 * Matrix.trace ((ρ σ : Matrix (Fin 2) (Fin 2) A) ^ 2) -
        Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) A) ^ 2 := by
  rw [frobDiscr_def, frobSqTrace_eq_sq ρ hℓ hur Q hσ, frobTrace_eq ρ hℓ hur Q hσ]

/-- Identification of `frobDiscr ρ hℓ hur` with `Matrix.discr (ρ σ)`. -/
theorem frobDiscr_eq_discr (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : G_ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    frobDiscr ρ hℓ hur = Matrix.discr (ρ σ : Matrix (Fin 2) (Fin 2) A) := by
  rw [frobDiscr_eq_trace_sq_sub_four_det, frobTrace_eq ρ hℓ hur Q hσ, frobDet_eq ρ hℓ hur Q hσ,
    Matrix.discr_fin_two]

/-- Functoriality of `frobTrace` along $\varphi : A \to B$. -/
theorem map_frobTrace (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (φ : A →+* B) :
    φ (frobTrace ρ hℓ hur) =
      frobTrace ((Matrix.GeneralLinearGroup.map φ).comp ρ) hℓ (hur.map φ) := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobTrace_eq ρ hℓ hur Q hσ, frobTrace_eq _ hℓ (hur.map φ) Q hσ, MonoidHom.comp_apply]
  exact AddMonoidHom.map_trace φ (ρ σ : Matrix (Fin 2) (Fin 2) A)

/-- Functoriality of `frobSqTrace` along $\varphi : A \to B$. -/
theorem map_frobSqTrace (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (φ : A →+* B) :
    φ (frobSqTrace ρ hℓ hur) =
      frobSqTrace ((Matrix.GeneralLinearGroup.map φ).comp ρ) hℓ (hur.map φ) := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobSqTrace_eq ρ hℓ hur Q hσ, frobSqTrace_eq _ hℓ (hur.map φ) Q hσ, MonoidHom.comp_apply]
  exact AddMonoidHom.map_trace φ (ρ (σ ^ 2) : Matrix (Fin 2) (Fin 2) A)

/-- Functoriality of `frobDet` along $\varphi : A \to B$. -/
theorem map_frobDet (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (φ : A →+* B) :
    φ (frobDet ρ hℓ hur) = frobDet ((Matrix.GeneralLinearGroup.map φ).comp ρ) hℓ (hur.map φ) := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobDet_eq ρ hℓ hur Q hσ, frobDet_eq _ hℓ (hur.map φ) Q hσ, MonoidHom.comp_apply]
  exact RingHom.map_det φ (ρ σ : Matrix (Fin 2) (Fin 2) A)

/-- Functoriality of `frobCharpoly` along $\varphi : A \to B$. -/
theorem map_frobCharpoly (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (φ : A →+* B) :
    (frobCharpoly ρ hℓ hur).map φ =
      frobCharpoly ((Matrix.GeneralLinearGroup.map φ).comp ρ) hℓ (hur.map φ) := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobCharpoly_eq ρ hℓ hur Q hσ, frobCharpoly_eq _ hℓ (hur.map φ) Q hσ, MonoidHom.comp_apply]
  exact (Matrix.charpoly_map (ρ σ : Matrix (Fin 2) (Fin 2) A) φ).symm

/-- Functoriality of `frobDiscr` along $\varphi : A \to B$. -/
theorem map_frobDiscr (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hur : IsUnramifiedAtRatPrime ρ ℓ) (φ : A →+* B) :
    φ (frobDiscr ρ hℓ hur) =
      frobDiscr ((Matrix.GeneralLinearGroup.map φ).comp ρ) hℓ (hur.map φ) := by
  rw [frobDiscr_def, frobDiscr_def, map_sub, map_mul, map_ofNat, map_pow, map_frobSqTrace,
    map_frobTrace]

/-- Matrix conjugation invariance of `frobTrace`. -/
@[simp] theorem frobTrace_conjRep (u : GL (Fin 2) A) (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hur : IsUnramifiedAtRatPrime (conjRep u ρ) ℓ) :
    frobTrace (conjRep u ρ) hℓ hur =
      frobTrace ρ hℓ ((isUnramifiedAtRatPrime_conjRep_iff u ρ ℓ).mp hur) := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobTrace_eq (conjRep u ρ) hℓ hur Q hσ, frobTrace_eq ρ hℓ _ Q hσ, trace_conjRep_apply]

/-- Matrix conjugation invariance of `frobSqTrace`. -/
@[simp] theorem frobSqTrace_conjRep (u : GL (Fin 2) A) (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hur : IsUnramifiedAtRatPrime (conjRep u ρ) ℓ) :
    frobSqTrace (conjRep u ρ) hℓ hur =
      frobSqTrace ρ hℓ ((isUnramifiedAtRatPrime_conjRep_iff u ρ ℓ).mp hur) := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobSqTrace_eq (conjRep u ρ) hℓ hur Q hσ, frobSqTrace_eq ρ hℓ _ Q hσ, trace_conjRep_apply]

/-- Matrix conjugation invariance of `frobDet`. -/
@[simp] theorem frobDet_conjRep (u : GL (Fin 2) A) (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hur : IsUnramifiedAtRatPrime (conjRep u ρ) ℓ) :
    frobDet (conjRep u ρ) hℓ hur =
      frobDet ρ hℓ ((isUnramifiedAtRatPrime_conjRep_iff u ρ ℓ).mp hur) := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobDet_eq (conjRep u ρ) hℓ hur Q hσ, frobDet_eq ρ hℓ _ Q hσ, det_conjRep_apply]

/-- Matrix conjugation invariance of `frobCharpoly`. -/
@[simp] theorem frobCharpoly_conjRep (u : GL (Fin 2) A) (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hur : IsUnramifiedAtRatPrime (conjRep u ρ) ℓ) :
    frobCharpoly (conjRep u ρ) hℓ hur =
      frobCharpoly ρ hℓ ((isUnramifiedAtRatPrime_conjRep_iff u ρ ℓ).mp hur) := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobCharpoly_eq (conjRep u ρ) hℓ hur Q hσ, frobCharpoly_eq ρ hℓ _ Q hσ, conjRep_apply]
  exact charpoly_conj_gl u (ρ σ)

/-- Matrix conjugation invariance of `frobDiscr`. -/
@[simp] theorem frobDiscr_conjRep (u : GL (Fin 2) A) (ρ : G_ℚ →* GL (Fin 2) A) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hur : IsUnramifiedAtRatPrime (conjRep u ρ) ℓ) :
    frobDiscr (conjRep u ρ) hℓ hur =
      frobDiscr ρ hℓ ((isUnramifiedAtRatPrime_conjRep_iff u ρ ℓ).mp hur) := by
  rw [frobDiscr_def, frobDiscr_def, frobSqTrace_conjRep, frobTrace_conjRep]
end UnramifiedAndInvariants

section DistinctEigenvalues
variable {K : Type*} [Field K]

/-- Over a field $K$, $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(K)$
*has distinct Frobenius eigenvalues at $\ell$* if $\rho$ is unramified at $\ell$ and
$\chi_\ell(\rho)$ splits over $\overline{K}$ into distinct linear factors
$(X - \alpha)(X - \beta)$. -/
@[expose] def HasDistinctFrobEigenvaluesAt (ρ : G_ℚ →* GL (Fin 2) K) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Prop :=
  ∃ hur : IsUnramifiedAtRatPrime ρ ℓ, ∃ α β : AlgebraicClosure K, α ≠ β ∧
    (frobCharpoly ρ hℓ hur).map (algebraMap K (AlgebraicClosure K)) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)

/-- Definitional unfolding of `HasDistinctFrobEigenvaluesAt`. -/
theorem hasDistinctFrobEigenvaluesAt_def (ρ : G_ℚ →* GL (Fin 2) K) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    HasDistinctFrobEigenvaluesAt ρ hℓ =
      ∃ hur : IsUnramifiedAtRatPrime ρ ℓ, ∃ α β : AlgebraicClosure K, α ≠ β ∧
        (frobCharpoly ρ hℓ hur).map (algebraMap K (AlgebraicClosure K)) =
          (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) := rfl

/-- Universal characterization of `HasDistinctFrobEigenvaluesAt` over all pairs $(Q, \sigma)$
above $(\ell)\mathbb{Z}$. -/
theorem hasDistinctFrobEigenvaluesAt_iff {ρ : G_ℚ →* GL (Fin 2) K} {ℓ : ℕ} (hℓ : ℓ.Prime) :
    HasDistinctFrobEigenvaluesAt ρ hℓ ↔
      IsUnramifiedAtRatPrime ρ ℓ ∧
        ∀ (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] (σ : G_ℚ),
          IsArithFrobAt ℤ σ Q →
          ∃ α β : AlgebraicClosure K, α ≠ β ∧
            Matrix.charpoly ((ρ σ : Matrix (Fin 2) (Fin 2) K).map
              (algebraMap K (AlgebraicClosure K))) =
              (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) := by
  refine ⟨fun ⟨hur, α, β, hne, hpoly⟩ ↦ ⟨hur, fun Q _ _ σ hσ ↦ ⟨α, β, hne, ?_⟩⟩,
    fun ⟨hur, hforall⟩ ↦ ?_⟩
  · rw [Matrix.charpoly_map, ← frobCharpoly_eq ρ hℓ hur Q hσ]; exact hpoly
  · obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
    obtain ⟨α, β, hne, hpoly⟩ := hforall Q σ hσ
    exact ⟨hur, α, β, hne, by rw [frobCharpoly_eq ρ hℓ hur Q hσ, ← Matrix.charpoly_map, hpoly]⟩

private lemma trace_and_det_of_charpoly_eq_mul {F : Type*} [Field F] {M : Matrix (Fin 2) (Fin 2) F}
    {α β : F}
    (hpoly : M.charpoly = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)) :
    M.trace = α + β ∧ M.det = α * β := by
  rw [Matrix.charpoly_fin_two] at hpoly
  have h1 := congrArg (fun P : Polynomial F ↦ P.coeff 1) hpoly
  have h0 := congrArg (fun P : Polynomial F ↦ P.coeff 0) hpoly
  have hexp : (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) =
      Polynomial.X ^ 2 - Polynomial.C (α + β) * Polynomial.X + Polynomial.C (α * β) := by
    simp only [map_add, map_mul]; ring
  rw [hexp] at h1 h0
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at h1 h0
  norm_num at h1 h0
  exact ⟨by linear_combination -h1, by linear_combination h0⟩

/-- Distinct Frobenius eigenvalues force a nonzero Frobenius discriminant over any field $K$. -/
theorem HasDistinctFrobEigenvaluesAt.frobDiscr_ne_zero {ρ : G_ℚ →* GL (Fin 2) K} {ℓ : ℕ}
    {hℓ : ℓ.Prime} (hdist : HasDistinctFrobEigenvaluesAt ρ hℓ) (hur : IsUnramifiedAtRatPrime ρ ℓ) :
    frobDiscr ρ hℓ hur ≠ 0 := by
  obtain ⟨hur', α, β, hne, hpoly⟩ := hdist
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobCharpoly_eq ρ hℓ hur' Q hσ, ← Matrix.charpoly_map] at hpoly
  obtain ⟨htr, hdet⟩ := trace_and_det_of_charpoly_eq_mul hpoly
  intro hzero
  have hmap : algebraMap K (AlgebraicClosure K) (frobDiscr ρ hℓ hur) = 0 := by
    rw [hzero, map_zero]
  rw [frobDiscr_eq_trace_sq_sub_four_det, frobTrace_eq ρ hℓ hur Q hσ, frobDet_eq ρ hℓ hur Q hσ,
    map_sub, map_pow, map_mul, map_ofNat, AddMonoidHom.map_trace, RingHom.map_det] at hmap
  change (((ρ σ : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AlgebraicClosure K))).trace ^ 2 -
    4 * ((ρ σ : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AlgebraicClosure K))).det) = 0 at hmap
  rw [htr, hdet] at hmap
  exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hmap)))

/-- Over any field $K$ with $\mathrm{char}(K) \ne 2$, an unramified representation $\rho$ at $\ell$
has distinct Frobenius eigenvalues if and only if `frobDiscr ρ hℓ hur ≠ 0`. -/
theorem hasDistinctFrobEigenvaluesAt_iff_frobDiscr_ne_zero {ρ : G_ℚ →* GL (Fin 2) K} {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h2 : (2 : K) ≠ 0) (hur : IsUnramifiedAtRatPrime ρ ℓ) :
    HasDistinctFrobEigenvaluesAt ρ hℓ ↔ frobDiscr ρ hℓ hur ≠ 0 := by
  refine ⟨fun h ↦ h.frobDiscr_ne_zero hur, fun hne ↦ ?_⟩
  let ι := algebraMap K (AlgebraicClosure K)
  have h2' : (2 : AlgebraicClosure K) ≠ 0 := fun h0 ↦
    h2 (ι.injective (by rw [map_ofNat, map_zero]; exact h0))
  set t : AlgebraicClosure K := ι (frobTrace ρ hℓ hur)
  set d : AlgebraicClosure K := ι (frobDet ρ hℓ hur)
  have hΔ : t ^ 2 - 4 * d ≠ 0 := by
    have heq : ι (frobDiscr ρ hℓ hur) = t ^ 2 - 4 * d := by
      rw [frobDiscr_eq_trace_sq_sub_four_det, map_sub, map_pow, map_mul, map_ofNat]
    exact fun h0 ↦ hne (ι.injective (by rw [heq, h0, map_zero]))
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4 * d) (by decide : 0 < 2)
  have hδ0 : δ ≠ 0 := fun h0 ↦ hΔ (by rw [← hδ, h0, zero_pow (by decide)])
  let α : AlgebraicClosure K := (t + δ) / 2
  let β : AlgebraicClosure K := (t - δ) / 2
  have hαβ_ne : α ≠ β := fun heq ↦ by
    dsimp [α, β] at heq
    field_simp [h2'] at heq
    have h2δ : (2 : AlgebraicClosure K) * δ = 0 := by linear_combination heq
    exact hδ0 ((mul_eq_zero.mp h2δ).resolve_left h2')
  have hsum : Polynomial.C t = Polynomial.C α + Polynomial.C β := by
    rw [← Polynomial.C_add]; congr 1; dsimp [α, β]; field_simp [h2']; ring
  have hprod : Polynomial.C d = Polynomial.C α * Polynomial.C β := by
    rw [← Polynomial.C_mul]; congr 1; dsimp [α, β]; field_simp [h2']; linear_combination hδ
  refine ⟨hur, α, β, hαβ_ne, ?_⟩
  rw [frobCharpoly_eq_X_sq_sub_trace_add_det]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C]
  change Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C d = _
  rw [hsum, hprod]; ring

/-- Over any field $K$, `HasDistinctFrobEigenvaluesAt ρ hℓ` implies $\rho(\sigma)$ is
diagonalizable over $\overline{K}$ for every arithmetic Frobenius $\sigma$ above
$(\ell)\mathbb{Z}$. -/
theorem HasDistinctFrobEigenvaluesAt.exists_isDiag_conj {ρ : G_ℚ →* GL (Fin 2) K} {ℓ : ℕ}
    {hℓ : ℓ.Prime} (hdist : HasDistinctFrobEigenvaluesAt ρ hℓ) (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : G_ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    ∃ P : GL (Fin 2) (AlgebraicClosure K),
      Matrix.IsDiag
        (P.val * (ρ σ : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AlgebraicClosure K)) *
          P.inv) := by
  obtain ⟨α, β, hne, hpoly⟩ := ((hasDistinctFrobEigenvaluesAt_iff hℓ).mp hdist).2 Q σ hσ
  set M := (ρ σ : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AlgebraicClosure K))
  obtain ⟨htr, hdet⟩ := trace_and_det_of_charpoly_eq_mul hpoly
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  by_cases hb : M 0 1 = 0
  · rw [hb, zero_mul, sub_zero] at hdet
    have hdiff_sq : (M 1 1 - M 0 0) ^ 2 = (α - β) ^ 2 := by
      linear_combination (M 0 0 + M 1 1 + α + β) * htr - 4 * hdet
    have hda : M 1 1 - M 0 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by decide)] at hdiff_sq
      exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq.symm))
    let u : AlgebraicClosure K := M 1 0 / (M 1 1 - M 0 0)
    let P : GL (Fin 2) (AlgebraicClosure K) :=
      { val := Matrix.of ![![1, 0], ![u, 1]]
        inv := Matrix.of ![![1, 0], ![-u, 1]]
        val_inv := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        inv_val := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
    refine ⟨P, ?_⟩
    have hdiag : P.val * M * P.inv = Matrix.diagonal ![M 0 0, M 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [P, u, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply,
          ↓reduceIte, hb, Fin.reduceEq]
      · ring
      · ring
      · field_simp [hda]; ring
      · ring
    rw [hdiag]; exact Matrix.isDiag_diagonal _
  · have hdetQ : M 0 1 * (β - α) ≠ 0 := mul_ne_zero hb (sub_ne_zero.mpr hne.symm)
    let c : AlgebraicClosure K := (M 0 1 * (β - α))⁻¹
    have hc : M 0 1 * (β - α) * c = 1 := mul_inv_cancel₀ hdetQ
    let P : GL (Fin 2) (AlgebraicClosure K) :=
      { val := Matrix.of ![![c * (β - M 0 0), -c * M 0 1], ![c * (M 0 0 - α), c * M 0 1]]
        inv := Matrix.of ![![M 0 1, M 0 1], ![α - M 0 0, β - M 0 0]]
        val_inv := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
              ↓reduceIte, Fin.reduceEq]
          · linear_combination hc
          · ring
          · ring
          · linear_combination hc
        inv_val := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
              ↓reduceIte, Fin.reduceEq]
          · linear_combination hc
          · ring
          · ring
          · linear_combination hc }
    refine ⟨P, ?_⟩
    have hmQ : M * P.inv = P.inv * Matrix.diagonal ![α, β] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [P, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply,
          ↓reduceIte, Fin.reduceEq]
      · ring
      · ring
      · linear_combination α * htr - hdet
      · linear_combination β * htr - hdet
    have hdiag : P.val * M * P.inv = Matrix.diagonal ![α, β] := by
      rw [mul_assoc, hmQ, ← mul_assoc, P.val_inv, one_mul]
    rw [hdiag]; exact Matrix.isDiag_diagonal _

/-- Over any field $K$, `HasDistinctFrobEigenvaluesAt ρ hℓ` implies $\rho(\sigma)$ is non-scalar
in $\mathrm{GL}_2(K)$ for every arithmetic Frobenius $\sigma$ above $(\ell)\mathbb{Z}$. -/
theorem HasDistinctFrobEigenvaluesAt.not_isScalarGL2 {ρ : G_ℚ →* GL (Fin 2) K} {ℓ : ℕ}
    {hℓ : ℓ.Prime} (hdist : HasDistinctFrobEigenvaluesAt ρ hℓ) (Q : Ideal 𝓞_ℚ̄) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : G_ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    ¬ IsScalarGL2 (ρ σ) := by
  rintro ⟨u, hu⟩
  obtain ⟨α, β, hne, hpoly⟩ := ((hasDistinctFrobEigenvaluesAt_iff hℓ).mp hdist).2 Q σ hσ
  obtain ⟨htr, hdet⟩ := trace_and_det_of_charpoly_eq_mul hpoly
  rw [hu] at htr hdet
  have hmap : (Matrix.scalar (Fin 2) (u : K)).map (algebraMap K (AlgebraicClosure K)) =
      Matrix.diagonal (fun _ : Fin 2 ↦ algebraMap K (AlgebraicClosure K) (u : K)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmap, Matrix.trace_fin_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at htr
  rw [hmap, Matrix.det_fin_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide), zero_mul, sub_zero] at hdet
  have hsq : (α - β) ^ 2 = 0 := by
    set c := algebraMap K (AlgebraicClosure K) (u : K)
    linear_combination -(α + β + 2 * c) * htr + 4 * hdet
  exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
end DistinctEigenvalues

/-! ### 3. Non-Vacuity & Ramification-Sharpness Witnesses (under standard Lean axioms)-/

section TrivialWitness
/-- The trivial representation $1 : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to
\mathrm{GL}_2(A)$ is unramified at every $\ell \in \mathbb{N}$. -/
theorem isUnramifiedAtRatPrime_one {A : Type*} [CommRing A] (ℓ : ℕ) :
    IsUnramifiedAtRatPrime (1 : G_ℚ →* GL (Fin 2) A) ℓ := fun _ _ _ _ _ ↦ MonoidHom.mem_ker.mpr rfl

/-- The trivial representation is unramified outside every modulus $M \in \mathbb{N}$. -/
theorem isUnramifiedOutsideNat_one {A : Type*} [CommRing A] (M : ℕ) :
    IsUnramifiedOutsideNat (1 : G_ℚ →* GL (Fin 2) A) M := fun ℓ _ _ ↦ isUnramifiedAtRatPrime_one ℓ

/-- The Frobenius trace of the trivial representation over $A$ at any prime $\ell$ is $2$. -/
@[simp] theorem frobTrace_one {A : Type*} [CommRing A] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    frobTrace (1 : G_ℚ →* GL (Fin 2) A) hℓ (isUnramifiedAtRatPrime_one ℓ) = 2 := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobTrace_eq _ hℓ _ Q hσ, MonoidHom.one_apply, Units.val_one, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat]

/-- The squared-Frobenius trace of the trivial representation over $A$ at any prime $\ell$ is
$2$. -/
@[simp] theorem frobSqTrace_one {A : Type*} [CommRing A] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    frobSqTrace (1 : G_ℚ →* GL (Fin 2) A) hℓ (isUnramifiedAtRatPrime_one ℓ) = 2 := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobSqTrace_eq _ hℓ _ Q hσ, MonoidHom.one_apply, Units.val_one, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat]

/-- The Frobenius determinant of the trivial representation over $A$ at any prime $\ell$ is $1$. -/
@[simp] theorem frobDet_one {A : Type*} [CommRing A] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    frobDet (1 : G_ℚ →* GL (Fin 2) A) hℓ (isUnramifiedAtRatPrime_one ℓ) = 1 := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobDet_eq _ hℓ _ Q hσ, MonoidHom.one_apply, Units.val_one, Matrix.det_one]

/-- The Frobenius characteristic polynomial of the trivial representation is $(X - 1)^2$. -/
theorem frobCharpoly_one {A : Type*} [CommRing A] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    frobCharpoly (1 : G_ℚ →* GL (Fin 2) A) hℓ (isUnramifiedAtRatPrime_one ℓ) =
      (Polynomial.X - 1) ^ 2 := by
  rw [frobCharpoly_eq_X_sq_sub_trace_add_det, frobTrace_one, frobDet_one, map_ofNat, map_one]; ring

/-- The Frobenius discriminant of the trivial representation over $A$ at any prime $\ell$ is $0$. -/
@[simp] theorem frobDiscr_one {A : Type*} [CommRing A] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    frobDiscr (1 : G_ℚ →* GL (Fin 2) A) hℓ (isUnramifiedAtRatPrime_one ℓ) = 0 := by
  rw [frobDiscr_def, frobSqTrace_one, frobTrace_one]; ring

/-- Over any field $K$ (including $\mathbb{Q}$), the trivial representation never has distinct
Frobenius eigenvalues at any prime $\ell$. -/
theorem not_hasDistinctFrobEigenvaluesAt_one {K : Type*} [Field K] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ¬ HasDistinctFrobEigenvaluesAt (1 : G_ℚ →* GL (Fin 2) K) hℓ :=
  fun h ↦ h.frobDiscr_ne_zero (isUnramifiedAtRatPrime_one ℓ) (frobDiscr_one hℓ)
end TrivialWitness

section CyclotomicDiagWitness
/-- Diagonal embedding $u \mapsto \mathrm{diag}(1, u) \in \mathrm{GL}_2(A)$. -/
@[expose] def diagOneGL2 {A : Type*} [CommRing A] : Aˣ →* GL (Fin 2) A where
  toFun u :=
    { val := Matrix.diagonal ![1, (u : A)]
      inv := Matrix.diagonal ![1, ((u⁻¹ : Aˣ) : A)]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp }
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Definitional unfolding of `diagOneGL2` at $u \in A^\times$. -/
theorem diagOneGL2_def {A : Type*} [CommRing A] (u : Aˣ) :
    (diagOneGL2 u : Matrix (Fin 2) (Fin 2) A) = Matrix.diagonal ![1, (u : A)] :=
  rfl

/-- Matrix evaluation of `diagOneGL2 u`. -/
@[simp, grind =]
theorem diagOneGL2_apply {A : Type*} [CommRing A] (u : Aˣ) :
    ((diagOneGL2 u : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) = Matrix.diagonal ![1, (u : A)] :=
  rfl

/-- Diagonal $2$-dimensional Galois representation $\mathrm{diag}(1, \chi_{\mathrm{cyc}, p}) :
\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(A)$ over a $\mathbb{Z}_p$-algebra
$A$, built from `TauCeti.cyclotomicCharacterPow p ℚ A 1`. -/
@[expose] noncomputable def cyclotomicDiagRep (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra ℤ_[p] A] : G_ℚ →* GL (Fin 2) A :=
  ofAbsoluteGaloisGroupEquiv (diagOneGL2.comp (TauCeti.cyclotomicCharacterPow p ℚ A 1))

/-- Definitional expansion of `cyclotomicDiagRep`. -/
theorem cyclotomicDiagRep_def (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra ℤ_[p] A] :
    cyclotomicDiagRep p A =
      ofAbsoluteGaloisGroupEquiv (diagOneGL2.comp (TauCeti.cyclotomicCharacterPow p ℚ A 1)) := rfl

/-- Matrix evaluation of `cyclotomicDiagRep p A` at $\sigma \in
\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$. -/
@[simp, grind =] theorem cyclotomicDiagRep_apply (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra ℤ_[p] A] (σ : G_ℚ) :
    ((cyclotomicDiagRep p A σ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      Matrix.diagonal ![1, algebraMap ℤ_[p] A
        (cyclotomicCharacter (AlgebraicClosure ℚ) p σ.toRingEquiv : ℤ_[p])] := by
  change (diagOneGL2 (TauCeti.cyclotomicCharacterPow p ℚ A 1
    (Field.absoluteGaloisGroup.toAlgEquiv.symm σ)) : Matrix (Fin 2) (Fin 2) A) = _
  simp only [diagOneGL2, MonoidHom.coe_mk, OneHom.coe_mk, TauCeti.coe_cyclotomicCharacterPow_apply,
    zpow_one, TauCeti.localCyclotomicCharacter_apply]
  rfl

private lemma eq_of_pow_prime_pow_eq_one_of_sub_mem {p ℓ : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (Q : Ideal 𝓞_ℚ̄) [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {n : ℕ}
    {x y : 𝓞_ℚ̄} (hx : x ^ p ^ n = 1) (hy : y ^ p ^ n = 1) (hxy : x - y ∈ Q) : x = y := by
  by_cases hn : n = 0
  · subst hn; rw [pow_zero, pow_one] at hx hy; exact hx.trans hy.symm
  have hp_pos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  let z : 𝓞_ℚ̄ := x * y ^ (p ^ n - 1)
  have hzy : z * y = x := by
    dsimp [z]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp_pos, hy, mul_one]
  have hz_pow : z ^ p ^ n = 1 := by
    dsimp [z]; rw [mul_pow, hx, one_mul, ← pow_mul, mul_comm, pow_mul, hy, one_pow]
  have hz_mod : z - 1 ∈ Q := by
    have h1 : z - 1 = (x - y) * y ^ (p ^ n - 1) := by
      dsimp [z]; rw [sub_mul, ← pow_succ', Nat.sub_add_cancel hp_pos, hy]
    rw [h1]; exact Q.mul_mem_right _ hxy
  have hgeom : (∑ i ∈ Finset.range (p ^ n), z ^ i) * (z - 1) = 0 := by
    simpa [hz_pow] using geom_sum_mul z (p ^ n)
  rcases mul_eq_zero.mp hgeom with hsum | hz1
  · exfalso
    have hq_z : Ideal.Quotient.mk Q z = 1 := Ideal.Quotient.eq.mpr (by simpa using hz_mod)
    have hq_sum : Ideal.Quotient.mk Q (∑ i ∈ Finset.range (p ^ n), z ^ i) = (p ^ n : _) := by
      simp [map_sum, map_pow, hq_z]
    rw [hsum, map_zero] at hq_sum
    have hmemZ : ((p ^ n : ℕ) : ℤ) ∈ Q.under ℤ := by
      rw [Ideal.mem_under, map_natCast]; exact Ideal.Quotient.eq_zero_iff_mem.mp hq_sum.symm
    rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)}), Ideal.mem_span_singleton]
      at hmemZ
    have hdvd : ℓ ∣ p := hℓ.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hmemZ)
    exact hℓp (((Fact.out : p.Prime).dvd_iff_eq hℓ.ne_one).mp hdvd).symm
  · rw [← hzy, sub_eq_zero.mp hz1, one_mul]

private lemma cyclotomicCharacter_eq_one_of_mem_inertia {p ℓ : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (Q : Ideal 𝓞_ℚ̄) [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {τ : G_ℚ}
    (hτ : τ ∈ Q.inertia G_ℚ) :
    cyclotomicCharacter (AlgebraicClosure ℚ) p τ.toRingEquiv = 1 := by
  rw [TauCeti.cyclotomicCharacter_eq_one_iff]
  intro n t ht
  let tO : 𝓞_ℚ̄ := ⟨t, ⟨Polynomial.X ^ p ^ n - 1,
    Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero n (Fact.out : p.Prime).ne_zero), by simp [ht]⟩⟩
  have htO_val : algebraMap 𝓞_ℚ̄ (AlgebraicClosure ℚ) tO = t := rfl
  have htO_pow : tO ^ p ^ n = 1 := by ext; exact ht
  have hτtO_pow : (τ • tO) ^ p ^ n = 1 := by
    ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow, map_one,
      NumberField.algebraMap_smul_eq_apply, htO_val, ← map_pow, ht, map_one]
  have heq := congrArg (algebraMap 𝓞_ℚ̄ (AlgebraicClosure ℚ))
    (eq_of_pow_prime_pow_eq_one_of_sub_mem hℓ hℓp Q hτtO_pow htO_pow (Ideal.mem_inertia.mp hτ tO))
  rwa [NumberField.algebraMap_smul_eq_apply, htO_val] at heq

private lemma coe_cyclotomicCharacter_eq_of_isArithFrobAt {p ℓ : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (Q : Ideal 𝓞_ℚ̄) [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : G_ℚ}
    (hσ : IsArithFrobAt ℤ σ Q) :
    (cyclotomicCharacter (AlgebraicClosure ℚ) p σ.toRingEquiv : ℤ_[p]) = ℓ := by
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = ℓ := by
    rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)})]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv).trans (Nat.card_zmod ℓ)
  refine TauCeti.coe_cyclotomicCharacter_eq_natCast p fun n t ht ↦ ?_
  let tO : 𝓞_ℚ̄ := ⟨t, ⟨Polynomial.X ^ p ^ n - 1,
    Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero n (Fact.out : p.Prime).ne_zero), by simp [ht]⟩⟩
  have htO_val : algebraMap 𝓞_ℚ̄ (AlgebraicClosure ℚ) tO = t := rfl
  have htO_one : tO ^ p ^ n = 1 := by ext; exact ht
  have htO_pow : (tO ^ ℓ) ^ p ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, htO_one, one_pow]
  have hσtO_pow : (σ • tO) ^ p ^ n = 1 := by
    ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow, map_one,
      NumberField.algebraMap_smul_eq_apply, htO_val, ← map_pow, ht, map_one]
  have hmem : σ • tO - tO ^ ℓ ∈ Q := by
    have h := hσ tO; rwa [MulSemiringAction.toAlgHom_apply, hcard] at h
  have heq := congrArg (algebraMap 𝓞_ℚ̄ (AlgebraicClosure ℚ))
    (eq_of_pow_prime_pow_eq_one_of_sub_mem hℓ hℓp Q hσtO_pow htO_pow hmem)
  rwa [NumberField.algebraMap_smul_eq_apply, map_pow, htO_val] at heq

/-- For any commutative $\mathbb{Z}_p$-algebra $A$ and rational prime $\ell \ne p$,
`cyclotomicDiagRep p A` is unramified at $\ell$. -/
theorem isUnramifiedAtRatPrime_cyclotomicDiagRep_of_ne (p : ℕ) [Fact p.Prime] (A : Type*)
    [CommRing A] [Algebra ℤ_[p] A] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    IsUnramifiedAtRatPrime (cyclotomicDiagRep p A) ℓ := fun Q _ _ τ hτ ↦ by
  rw [MonoidHom.mem_ker, Units.ext_iff, cyclotomicDiagRep_apply,
    cyclotomicCharacter_eq_one_of_mem_inertia hℓ hℓp Q hτ, Units.val_one, map_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For any commutative $\mathbb{Z}_p$-algebra $A$, `cyclotomicDiagRep p A` is unramified outside
$p$. -/
theorem isUnramifiedOutsideNat_cyclotomicDiagRep (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra ℤ_[p] A] : IsUnramifiedOutsideNat (cyclotomicDiagRep p A) p :=
  fun _ hℓ hndvd ↦ isUnramifiedAtRatPrime_cyclotomicDiagRep_of_ne p A hℓ fun h ↦ hndvd (h ▸ dvd_rfl)

/-- At any prime $\ell \ne p$, `cyclotomicDiagRep p A` has Frobenius trace $1 + \ell$. -/
theorem frobTrace_cyclotomicDiagRep (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra ℤ_[p] A] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    frobTrace (cyclotomicDiagRep p A) hℓ
      (isUnramifiedAtRatPrime_cyclotomicDiagRep_of_ne p A hℓ hℓp) = 1 + ℓ := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobTrace_eq _ hℓ _ Q hσ, cyclotomicDiagRep_apply,
    coe_cyclotomicCharacter_eq_of_isArithFrobAt hℓ hℓp Q hσ, map_natCast, Matrix.trace_fin_two,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  simp

/-- At any prime $\ell \ne p$, `cyclotomicDiagRep p A` has squared-Frobenius trace $1 + \ell^2$. -/
theorem frobSqTrace_cyclotomicDiagRep (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra ℤ_[p] A] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    frobSqTrace (cyclotomicDiagRep p A) hℓ
      (isUnramifiedAtRatPrime_cyclotomicDiagRep_of_ne p A hℓ hℓp) = 1 + (ℓ : A) ^ 2 := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobSqTrace_eq_sq _ hℓ _ Q hσ, cyclotomicDiagRep_apply,
    coe_cyclotomicCharacter_eq_of_isArithFrobAt hℓ hℓp Q hσ, map_natCast, sq,
    Matrix.diagonal_mul_diagonal, Matrix.trace_fin_two, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_eq]
  simp [sq]

/-- At any prime $\ell \ne p$, `cyclotomicDiagRep p A` has Frobenius determinant $\ell$. -/
theorem frobDet_cyclotomicDiagRep (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra ℤ_[p] A] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    frobDet (cyclotomicDiagRep p A) hℓ
      (isUnramifiedAtRatPrime_cyclotomicDiagRep_of_ne p A hℓ hℓp) = ℓ := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobDet_eq _ hℓ _ Q hσ, cyclotomicDiagRep_apply,
    coe_cyclotomicCharacter_eq_of_isArithFrobAt hℓ hℓp Q hσ, map_natCast, Matrix.det_fin_two,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide)]
  simp

/-- At any prime $\ell \ne p$, `cyclotomicDiagRep p A` has Frobenius characteristic polynomial
$(X - 1)(X - \ell)$. -/
theorem frobCharpoly_cyclotomicDiagRep (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra ℤ_[p] A] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    frobCharpoly (cyclotomicDiagRep p A) hℓ
      (isUnramifiedAtRatPrime_cyclotomicDiagRep_of_ne p A hℓ hℓp) =
        (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (ℓ : A)) := by
  rw [frobCharpoly_eq_X_sq_sub_trace_add_det, frobTrace_cyclotomicDiagRep p A hℓ hℓp,
    frobDet_cyclotomicDiagRep p A hℓ hℓp, map_add, map_one]
  ring

/-- At any prime $\ell \ne p$, `cyclotomicDiagRep p A` has Frobenius discriminant $(1 - \ell)^2$. -/
theorem frobDiscr_cyclotomicDiagRep (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra ℤ_[p] A] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    frobDiscr (cyclotomicDiagRep p A) hℓ
      (isUnramifiedAtRatPrime_cyclotomicDiagRep_of_ne p A hℓ hℓp) = (1 - (ℓ : A)) ^ 2 := by
  rw [frobDiscr_eq_trace_sq_sub_four_det, frobTrace_cyclotomicDiagRep p A hℓ hℓp,
    frobDet_cyclotomicDiagRep p A hℓ hℓp]
  ring

/-- Over $\mathbb{Q}_p$, at every prime $\ell \ne p$, `cyclotomicDiagRep p ℚ_[p]` has nonzero
Frobenius discriminant. -/
theorem frobDiscr_cyclotomicDiagRep_padic_ne_zero (p : ℕ) [Fact p.Prime] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) :
    frobDiscr (cyclotomicDiagRep p ℚ_[p]) hℓ
      (isUnramifiedAtRatPrime_cyclotomicDiagRep_of_ne p ℚ_[p] hℓ hℓp) ≠ 0 := by
  rw [frobDiscr_cyclotomicDiagRep p ℚ_[p] hℓ hℓp]
  refine pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ hℓ.ne_one ?_)
  exact_mod_cast h.symm

/-- Over $\mathbb{Q}_p$, at every prime $\ell \ne p$, `cyclotomicDiagRep p ℚ_[p]` has distinct
Frobenius eigenvalues. -/
theorem hasDistinctFrobEigenvaluesAt_cyclotomicDiagRep_padic (p : ℕ) [Fact p.Prime] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    HasDistinctFrobEigenvaluesAt (cyclotomicDiagRep p ℚ_[p]) hℓ :=
  (hasDistinctFrobEigenvaluesAt_iff_frobDiscr_ne_zero hℓ (by norm_num)
    (isUnramifiedAtRatPrime_cyclotomicDiagRep_of_ne p ℚ_[p] hℓ hℓp)).mpr
    (frobDiscr_cyclotomicDiagRep_padic_ne_zero p hℓ hℓp)

/-- Ramification sharpness at $\ell = p$: over $\mathbb{Q}_p$, `cyclotomicDiagRep p ℚ_[p]` is
ramified at $p$ for every prime $p$. -/
theorem not_isUnramifiedAtRatPrime_cyclotomicDiagRep_padic_self (p : ℕ) [Fact p.Prime] :
    ¬ IsUnramifiedAtRatPrime (cyclotomicDiagRep p ℚ_[p]) p := by
  intro hur
  have hp : p.Prime := Fact.out
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) (p ^ 2)
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {ζ}
  have _ : IsCyclotomicExtension {p ^ 2} ℚ L := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have _ : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p ^ 2} ℚ L
  have _ : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p ^ 2} ℚ L
  have _ : NumberField L := ⟨⟩
  obtain ⟨Q, hQp, hQl⟩ := AlgebraicClosure.exists_prime_liesOver_ratPrime hp
  have hram : p ∈ NumberField.ramifiedPrimes L := by
    rw [NumberField.mem_ramifiedPrimes_iff]
    refine ⟨hp, fun hunrL ↦ ?_⟩
    have _ : (Q.under (𝓞 L)).LiesOver (Ideal.span {(p : ℤ)}) :=
      ⟨by rw [Ideal.under_under]; exact Ideal.LiesOver.over⟩
    have he1 : (Q.under (𝓞 L)).ramificationIdx ℤ = 1 :=
      Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunrL (Q.under (𝓞 L))
        inferInstance
    have _ : IsCyclotomicExtension {p ^ (1 + 1)} ℚ L := by simpa using ‹_›
    have he2 : (Q.under (𝓞 L)).ramificationIdx ℤ = p ^ 1 * (p - 1) :=
      IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow p 1 L (Q.under (𝓞 L))
    have hge : 2 * 1 ≤ p ^ 1 * (p - 1) := by
      rw [pow_one]
      exact Nat.mul_le_mul hp.two_le (Nat.sub_pos_of_lt hp.one_lt)
    omega
  have hnotle : ¬ Q.inertia G_ℚ ≤ L.fixingSubgroup := by
    rwa [AlgebraicClosure.inertia_le_fixingSubgroup_iff_notMem_ramifiedPrimes L hp Q, not_not]
  obtain ⟨σ, hσI, hσL⟩ := Set.not_subset.mp hnotle
  have hker : cyclotomicDiagRep p ℚ_[p] σ = 1 := MonoidHom.mem_ker.mp (hur Q hσI)
  have h11 : algebraMap ℤ_[p] ℚ_[p]
      (cyclotomicCharacter (AlgebraicClosure ℚ) p σ.toRingEquiv : ℤ_[p]) =
      algebraMap ℤ_[p] ℚ_[p] 1 := by
    have hmat := congrArg (fun g : GL (Fin 2) ℚ_[p] ↦ (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) hker
    simpa [cyclotomicDiagRep_apply] using hmat
  have hcyc1 : cyclotomicCharacter (AlgebraicClosure ℚ) p σ.toRingEquiv = 1 :=
    Units.ext (PadicInt.coe_inj.mp h11)
  have hfixζ : σ ζ = ζ :=
    (TauCeti.cyclotomicCharacter_eq_one_iff p).mp hcyc1 2 ζ hζ.pow_eq_one
  let E : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    { carrier := {z | σ z = z}
      mul_mem' := fun {a b} ha hb ↦ by change σ (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one σ
      add_mem' := fun {a b} ha hb ↦ by change σ (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero σ
      inv_mem' := fun {a} ha ↦ by change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha]
      algebraMap_mem' := σ.commutes }
  have hLE : L ≤ E := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hfixζ)
  exact hσL ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun y hy ↦ hLE hy)

/-- Combined non-vacuity and ramification-sharpness witness: at any prime $p$ and any prime
$\ell \ne p$, `cyclotomicDiagRep p ℚ_[p]` has distinct Frobenius eigenvalues at $\ell$ while being
ramified at $p$. -/
theorem cyclotomicDiagRep_padic_witness (p : ℕ) [Fact p.Prime] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) :
    HasDistinctFrobEigenvaluesAt (cyclotomicDiagRep p ℚ_[p]) hℓ ∧
      ¬ IsUnramifiedAtRatPrime (cyclotomicDiagRep p ℚ_[p]) p :=
  ⟨hasDistinctFrobEigenvaluesAt_cyclotomicDiagRep_padic p hℓ hℓp,
    not_isUnramifiedAtRatPrime_cyclotomicDiagRep_padic_self p⟩
end CyclotomicDiagWitness

end Matrix.GeneralLinearGroup
