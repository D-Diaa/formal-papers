/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.AutomorphicCarriers
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.SimilitudeCarriers
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.NumberTheory.NumberField.Frobenius

import PaperLib.LinearAlgebra.Charpoly.Exact
import PaperLib.NumberTheory.Chebotarev.Representation
import PaperLib.RingTheory.Frobenius.Arithmetic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction

/-!
# Absolute Galois Frobenius, Cyclotomic Norms, Contragredient Reflection, and Fontaine Descent

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this zero-megatheorem
carrier module establishes absolute Galois arithmetic Frobenius existence and transitivity,
unconditional Krull–Chebotarev density of `frobLocus`, cyclotomic inertia vanishing and norm
evaluation, CM conjugation transport along `cmGalEquiv`, torsion-free $m$-th root extraction for
reversed characteristic polynomials, contragredient Euler reflection `dualEulerPoly`, and Fontaine
period-admissibility multiplicity descent (Kottwitz 1992; Clozel–Harris–Taylor 2008; Shin 2011).
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial
open PaperLib.AutomorphicForm
open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.SimilitudeShimura
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators MatrixGroups NumberField Pointwise TensorProduct Topology

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Frobenius

/-! ### 1. Absolute Galois Frobenius, Chebotarev Density, Cyclotomic Norms, and CM Conjugation -/

section AbsoluteFrobeniusAndCyclotomic

section NumberFieldFrobenius

private lemma liesOver_under_intermediate {E : Type*} [Field E]
    (L : IntermediateField E (AlgebraicClosure E))
    (Q : Ideal (𝓞 (AlgebraicClosure E))) (p : Ideal (𝓞 E)) [Q.LiesOver p] :
    (Q.under (𝓞 L)).LiesOver p :=
  ⟨(Ideal.LiesOver.over (P := Q) (p := p)).trans (Ideal.under_under (B := 𝓞 L) Q).symm⟩

private lemma algebraMap_mapRingHom_incl {E : Type*} [Field E]
    {M₁ M₂ : FiniteGaloisIntermediateField E (AlgebraicClosure E)} (h : M₁ ≤ M₂) (x : 𝓞 M₁) :
    algebraMap (𝓞 M₂) (𝓞 (AlgebraicClosure E))
        (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x) =
      algebraMap (𝓞 M₁) (𝓞 (AlgebraicClosure E)) x :=
  Subtype.ext rfl

private lemma mapRingHom_incl_mem_under {E : Type*} [Field E]
    {M₁ M₂ : FiniteGaloisIntermediateField E (AlgebraicClosure E)} (h : M₁ ≤ M₂)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) (x : 𝓞 M₁) :
    NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x ∈
      Q.under (𝓞 M₂) ↔ x ∈ Q.under (𝓞 M₁) := by
  simp only [Ideal.mem_under, algebraMap_mapRingHom_incl]

private lemma mapRingHom_incl_restrictNormal_smul {E : Type*} [Field E]
    {M₁ M₂ : FiniteGaloisIntermediateField E (AlgebraicClosure E)} (h : M₁ ≤ M₂)
    (σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (x : 𝓞 M₁) :
    NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom
        (σ.restrictNormal M₁ • x) =
      σ.restrictNormal M₂ •
        NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x := by
  have hinj : Function.Injective (algebraMap (𝓞 M₂) (𝓞 (AlgebraicClosure E))) := fun a b hab ↦ by
    ext
    exact congrArg (algebraMap (𝓞 (AlgebraicClosure E)) (AlgebraicClosure E)) hab
  apply hinj
  rw [algebraMap_mapRingHom_incl, NumberField.algebraMap_restrictNormal_smul,
    NumberField.algebraMap_restrictNormal_smul, algebraMap_mapRingHom_incl]

private lemma exists_gal_of_antitone_nonempty {E : Type*} [Field E]
    (S : FiniteGaloisIntermediateField E (AlgebraicClosure E) →
      Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E))
    (hclosed : ∀ L, IsClosed (S L)) (hanti : Antitone S) (hne : ∀ L, (S L).Nonempty) :
    ∃ σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E, ∀ L, σ ∈ S L := by
  obtain ⟨σ, hσ⟩ := CompactSpace.iInter_nonempty hclosed fun s ↦ by
    obtain ⟨σ, hσ⟩ := hne (s.sup id)
    exact ⟨σ, Set.mem_iInter₂.mpr fun L hL ↦ hanti (s.le_sup (f := id) hL) hσ⟩
  exact ⟨σ, Set.mem_iInter.mp hσ⟩

private lemma exists_prime_over_ringOfIntegers {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : Ideal (𝓞 K)) [p.IsPrime] :
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver p := by
  have hker : RingHom.ker (algebraMap (𝓞 K) (𝓞 L)) ≤ p := fun x hx ↦ by
    have hval : algebraMap K L (x : K) = 0 := congrArg Subtype.val (RingHom.mem_ker.mp hx)
    have hx0 : x = 0 :=
      Subtype.ext ((map_eq_zero_iff (algebraMap K L) (RingHom.injective _)).mp hval)
    exact hx0 ▸ p.zero_mem
  obtain ⟨Q, hQp, hQu⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 L) p hker
  exact ⟨Q, hQp, ⟨hQu.symm⟩⟩

/-- Every height-one prime ideal `w` of `𝓞 E` admits a prime ideal `Q` of `𝓞 (AlgebraicClosure E)`
lying over `w.asIdeal`. -/
theorem exists_prime_liesOver_heightOneSpectrum {E : Type*} [Field E]
    (w : HeightOneSpectrum (𝓞 E)) :
    ∃ Q : Ideal (𝓞 (AlgebraicClosure E)), Q.IsPrime ∧ Q.LiesOver w.asIdeal := by
  have _ : w.asIdeal.IsPrime := w.isPrime
  exact exists_prime_over_ringOfIntegers (L := AlgebraicClosure E) w.asIdeal

/-- The Galois group `AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E` acts transitively on prime
ideals of `𝓞 (AlgebraicClosure E)` lying over `w.asIdeal`. -/
theorem exists_smul_eq_of_liesOver_heightOneSpectrum {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) (Q₁ Q₂ : Ideal (𝓞 (AlgebraicClosure E)))
    [Q₁.IsPrime] [Q₂.IsPrime] (hQ₁ : Q₁.LiesOver w.asIdeal) (hQ₂ : Q₂.LiesOver w.asIdeal) :
    ∃ σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E, σ • Q₁ = Q₂ := by
  have : w.asIdeal.IsPrime := w.isPrime
  have : Q₁.LiesOver w.asIdeal := hQ₁
  have : Q₂.LiesOver w.asIdeal := hQ₂
  let S : FiniteGaloisIntermediateField E (AlgebraicClosure E) →
      Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) :=
    fun L ↦ {σ | σ.restrictNormal L • Q₁.under (𝓞 L) = Q₂.under (𝓞 L)}
  have hclosed : ∀ L, IsClosed (S L) := fun L ↦
    (isClosed_discrete {τ : L ≃ₐ[E] L | τ • Q₁.under (𝓞 L) = Q₂.under (𝓞 L)}).preimage
      (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)
  have hanti : Antitone S := fun M₁ M₂ h σ hσ ↦ by
    ext x
    have hinv₁ : (σ.restrictNormal M₁)⁻¹ = σ⁻¹.restrictNormal M₁ :=
      (map_inv (AlgEquiv.restrictNormalHom M₁.toIntermediateField) σ).symm
    have hinv₂ : (σ.restrictNormal M₂)⁻¹ = σ⁻¹.restrictNormal M₂ :=
      (map_inv (AlgEquiv.restrictNormalHom M₂.toIntermediateField) σ).symm
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← mapRingHom_incl_mem_under h Q₁, hinv₁,
      mapRingHom_incl_restrictNormal_smul h σ⁻¹ x, ← hinv₂,
      ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ, mapRingHom_incl_mem_under h Q₂]
  have hne : ∀ L, (S L).Nonempty := fun L ↦ by
    have : FiniteDimensional ℚ L := Module.Finite.trans E L
    have : NumberField L := ⟨⟩
    have : (Q₁.under (𝓞 L)).LiesOver w.asIdeal :=
      liesOver_under_intermediate L.toIntermediateField Q₁ w.asIdeal
    have : (Q₂.under (𝓞 L)).LiesOver w.asIdeal :=
      liesOver_under_intermediate L.toIntermediateField Q₂ w.asIdeal
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
      w.asIdeal (Q₁.under (𝓞 L)) (Q₂.under (𝓞 L)) (L ≃ₐ[E] L)
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E) τ
    refine ⟨σ, ?_⟩
    change AlgEquiv.restrictNormalHom L.toIntermediateField σ • _ = _
    rw [hσ, hτ]
  obtain ⟨σ, hσ⟩ := exists_gal_of_antitone_nonempty S hclosed hanti hne
  refine ⟨σ, Ideal.ext fun x ↦ ?_⟩
  let L := FiniteGaloisIntermediateField.adjoin E {(x : AlgebraicClosure E)}
  let xL : 𝓞 L := ⟨⟨(x : AlgebraicClosure E), FiniteGaloisIntermediateField.subset_adjoin E _ rfl⟩,
    (isIntegral_algebraMap_iff (A := L) (B := AlgebraicClosure E)).mp x.2⟩
  have hxL : algebraMap (𝓞 L) (𝓞 (AlgebraicClosure E)) xL = x := Subtype.ext rfl
  have hinv : (σ.restrictNormal L)⁻¹ = σ⁻¹.restrictNormal L :=
    (map_inv (AlgEquiv.restrictNormalHom L.toIntermediateField) σ).symm
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hxL,
    ← NumberField.algebraMap_restrictNormal_smul, ← hinv, ← Ideal.mem_under,
    ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ L, Ideal.mem_under]

/-- Every prime ideal `Q` of `𝓞 (AlgebraicClosure E)` lying over `w : HeightOneSpectrum (𝓞 E)`
admits an arithmetic Frobenius element in `Field.absoluteGaloisGroup E` over `𝓞 E`. -/
theorem exists_isArithFrobAt_heightOneSpectrum {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E))
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal] :
    ∃ σ : Field.absoluteGaloisGroup E,
      IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q := by
  have _ : w.asIdeal.IsPrime := w.isPrime
  let S : FiniteGaloisIntermediateField E (AlgebraicClosure E) →
      Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) :=
    fun L ↦ {σ | IsArithFrobAt (𝓞 E) (σ.restrictNormal L) (Q.under (𝓞 L))}
  have hclosed : ∀ L, IsClosed (S L) := fun L ↦
    (isClosed_discrete {τ : L ≃ₐ[E] L | IsArithFrobAt (𝓞 E) τ (Q.under (𝓞 L))}).preimage
      (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)
  have hanti : Antitone S := fun M₁ M₂ h σ hσ x ↦ by
    rw [MulSemiringAction.toAlgHom_apply, ← mapRingHom_incl_mem_under h Q, map_sub, map_pow,
      mapRingHom_incl_restrictNormal_smul h σ x, Ideal.under_under]
    have hcard : Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) =
        Nat.card (𝓞 E ⧸ (Q.under (𝓞 M₂)).under (𝓞 E)) := by
      rw [Ideal.under_under]
    rw [hcard]
    exact hσ _
  have hne : ∀ L, (S L).Nonempty := fun L ↦ by
    have : FiniteDimensional ℚ L := Module.Finite.trans E L
    have : NumberField L := ⟨⟩
    have : (Q.under (𝓞 L)).LiesOver w.asIdeal :=
      liesOver_under_intermediate L.toIntermediateField Q w.asIdeal
    have hQL_ne_bot : Q.under (𝓞 L) ≠ ⊥ :=
      Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot (Q.under (𝓞 L))
    obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt E (Q.under (𝓞 L)) hQL_ne_bot
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E) τ
    refine ⟨σ, ?_⟩
    change IsArithFrobAt (𝓞 E) (AlgEquiv.restrictNormalHom L.toIntermediateField σ) _
    rwa [hσ]
  obtain ⟨σ, hσ⟩ := exists_gal_of_antitone_nonempty S hclosed hanti hne
  have hfrob : IsArithFrobAt (𝓞 E) σ Q := fun x ↦ by
    let L := FiniteGaloisIntermediateField.adjoin E {(x : AlgebraicClosure E)}
    let xL : 𝓞 L :=
      ⟨⟨(x : AlgebraicClosure E), FiniteGaloisIntermediateField.subset_adjoin E _ rfl⟩,
        (isIntegral_algebraMap_iff (A := L) (B := AlgebraicClosure E)).mp x.2⟩
    have hxL : algebraMap (𝓞 L) (𝓞 (AlgebraicClosure E)) xL = x := Subtype.ext rfl
    have hmem := hσ L xL
    rw [Ideal.mem_under, MulSemiringAction.toAlgHom_apply, map_sub,
      NumberField.algebraMap_restrictNormal_smul, map_pow, Ideal.under_under, hxL] at hmem
    exact hmem
  exact ⟨σ, hfrob⟩

/-- Combined existence of a prime ideal `Q` of `𝓞 (AlgebraicClosure E)` above `w.asIdeal` and an
arithmetic Frobenius element `σ : Field.absoluteGaloisGroup E` at `Q`. -/
theorem exists_prime_and_isArithFrobAt_heightOneSpectrum {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) :
    ∃ (Q : Ideal (𝓞 (AlgebraicClosure E))) (σ : Field.absoluteGaloisGroup E),
      Q.IsPrime ∧ Q.LiesOver w.asIdeal ∧
      IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q := by
  obtain ⟨Q, hQp, hQl⟩ := exists_prime_liesOver_heightOneSpectrum w
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_heightOneSpectrum w Q
  exact ⟨Q, σ, hQp, hQl, hσ⟩

/-- **Single-Prime-to-All-Primes Galois Transport**: if `ρ : Field.absoluteGaloisGroup E →* GL_n(k)`
is unramified at a single prime `Q₀` above `w` and has `projectiveCharpolyRev` equal to `P` at a
single arithmetic Frobenius `σ₀` at `Q₀`, then both properties hold at every prime `Q` above `w`
and every arithmetic Frobenius `σ` at `Q`. -/
theorem unramified_and_charpolyRev_forall_above_of_exists {E k : Type*} [Field E] [NumberField E]
    [CommRing k] {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) k) (P : k[X])
    {Q₀ : Ideal (𝓞 (AlgebraicClosure E))} (hQ₀p : Q₀.IsPrime) (hQ₀l : Q₀.LiesOver w.asIdeal)
    {σ₀ : Field.absoluteGaloisGroup E}
    (hunram₀ : Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker)
    (hfrob₀ : IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ₀ Q₀)
    (hchar₀ : (matrixToLinRep ρ σ₀).projectiveCharpolyRev = P)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal] :
    Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
      ∀ σ : Field.absoluteGaloisGroup E,
        IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
        (matrixToLinRep ρ σ).projectiveCharpolyRev = P := by
  have : Q₀.IsPrime := hQ₀p
  have : Q₀.LiesOver w.asIdeal := hQ₀l
  obtain ⟨τ, hτQ⟩ := exists_smul_eq_of_liesOver_heightOneSpectrum w Q₀ Q hQ₀l inferInstance
  let τ_abs : Field.absoluteGaloisGroup E := τ
  let σ₀' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ₀
  change IsArithFrobAt (𝓞 E) σ₀' Q₀ at hfrob₀
  have hinertia : Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker := by
    intro γ hγ
    let γ_abs : Field.absoluteGaloisGroup E := γ
    have hconj : τ⁻¹ * γ * τ ∈ Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) := by
      rw [Ideal.mem_inertia] at hγ ⊢
      intro x
      have hx := hγ (τ • x)
      rw [← hτQ] at hx
      have hmem := Ideal.mem_pointwise_smul_iff_inv_smul_mem.mp hx
      rwa [smul_sub, inv_smul_smul, ← mul_smul, ← mul_smul] at hmem
    have hker : ρ (τ_abs⁻¹ * γ_abs * τ_abs) = 1 := hunram₀ hconj
    rw [map_mul, map_mul, map_inv] at hker
    change ρ γ_abs = 1
    have hmul := congrArg (fun u ↦ ρ τ_abs * u * (ρ τ_abs)⁻¹) hker
    simpa [mul_assoc] using hmul
  refine ⟨hinertia, fun σ hσ ↦ ?_⟩
  let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
  change IsArithFrobAt (𝓞 E) σ' Q at hσ
  let σ₁' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := τ * σ₀' * τ⁻¹
  let σ₁ : Field.absoluteGaloisGroup E := τ_abs * σ₀ * τ_abs⁻¹
  have hσ₁_frob : IsArithFrobAt (𝓞 E) σ₁' Q := by
    rw [← hτQ]
    exact (isArithFrobAt_conj_iff τ σ₀' Q₀).mpr hfrob₀
  have hdiff_in : σ'⁻¹ * σ₁' ∈ Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) :=
    (IsArithFrobAt.iff_inv_mul_mem_inertia hσ).mp hσ₁_frob
  have hρ_eq : ρ σ = ρ σ₁ := by
    have hk : ρ (σ⁻¹ * σ₁) = 1 := hinertia hdiff_in
    rw [map_mul, map_inv] at hk
    exact inv_mul_eq_one.mp hk
  have hconj_poly : (matrixToLinRep ρ σ₁).projectiveCharpolyRev =
      (matrixToLinRep ρ σ₀).projectiveCharpolyRev :=
    Representation.projectiveCharpolyRev_conj_group (matrixToLinRep ρ) σ₀ τ_abs
  have hlin_eq : matrixToLinRep ρ σ = matrixToLinRep ρ σ₁ := by
    ext v i
    simp [matrixToLinRep_apply, hρ_eq]
  rw [hlin_eq, hconj_poly, hchar₀]

/-- The locus of arithmetic Frobenius elements in `Field.absoluteGaloisGroup E` lying over finite
places `w : HeightOneSpectrum (𝓞 E)` outside `S_bad`. -/
@[expose] def frobLocus {E : Type*} [Field E] (S_bad : Set (HeightOneSpectrum (𝓞 E))) :
    Set (Field.absoluteGaloisGroup E) :=
  {σ | ∃ (w : HeightOneSpectrum (𝓞 E)), w ∉ S_bad ∧
    ∃ Q : Ideal (𝓞 (AlgebraicClosure E)), Q.IsPrime ∧ Q.LiesOver w.asIdeal ∧
      IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q}

/-- Definitional expansion of `frobLocus`. -/
theorem frobLocus_def {E : Type*} [Field E] (S_bad : Set (HeightOneSpectrum (𝓞 E))) :
    frobLocus S_bad =
      {σ | ∃ (w : HeightOneSpectrum (𝓞 E)), w ∉ S_bad ∧
        ∃ Q : Ideal (𝓞 (AlgebraicClosure E)), Q.IsPrime ∧ Q.LiesOver w.asIdeal ∧
          IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q} := by
  rfl

/-- Membership characterization for `frobLocus`. -/
theorem mem_frobLocus_iff {E : Type*} [Field E] {S_bad : Set (HeightOneSpectrum (𝓞 E))}
    {σ : Field.absoluteGaloisGroup E} :
    σ ∈ frobLocus S_bad ↔
      ∃ (w : HeightOneSpectrum (𝓞 E)), w ∉ S_bad ∧
        ∃ Q : Ideal (𝓞 (AlgebraicClosure E)), Q.IsPrime ∧ Q.LiesOver w.asIdeal ∧
          IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q := by
  exact Iff.rfl

/-- For any nonzero natural number `m ≠ 0`, only finitely many height-one primes of `𝓞 E` contain
`(m : 𝓞 E)`. -/
theorem finite_places_containing_nat {E : Type*} [Field E] [NumberField E] {m : ℕ} (hm : m ≠ 0) :
    {w : HeightOneSpectrum (𝓞 E) | (m : 𝓞 E) ∈ w.asIdeal}.Finite := by
  let I : Ideal (𝓞 E) := Ideal.span {(m : 𝓞 E)}
  have hI_ne : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hm
  refine (I.finite_factors hI_ne).subset fun w hw ↦ ?_
  change w.asIdeal ∣ I
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hw

/-- **Unconditional Krull--Chebotarev Density in `Field.absoluteGaloisGroup E`**: for every number
field `E` and every finite set of places `S_bad` of `𝓞 E`, `frobLocus S_bad` is dense in
`Field.absoluteGaloisGroup E`. -/
theorem dense_frobLocus_of_finite {E : Type*} [Field E] [NumberField E]
    {S_bad : Set (HeightOneSpectrum (𝓞 E))} (hS : S_bad.Finite) :
    Dense (frobLocus S_bad) := by
  intro g
  let g' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := g
  let Fset : Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) := frobLocus S_bad
  change g' ∈ closure Fset
  rw [mem_closure_iff_nhds_basis ((galGroupBasis E (AlgebraicClosure E)).nhds_hasBasis g')]
  rintro _ ⟨H, ⟨L, hL_fin, rfl⟩, rfl⟩
  have _ : FiniteDimensional E L := hL_fin
  let N : IntermediateField E (AlgebraicClosure E) :=
    IntermediateField.normalClosure E L (AlgebraicClosure E)
  have _ : FiniteDimensional ℚ N := Module.Finite.trans E N
  have _ : NumberField N := ⟨⟩
  let gN : N ≃ₐ[E] N := g'.restrictNormal N
  obtain ⟨w, hw_frob, hw_not⟩ :=
    NumberField.Chebotarev.nonempty_frobeniusPrimeSet_sdiff_of_finite
      (hS.union (Finset.finite_toSet (NumberField.Chebotarev.ramifiedPrimes E N)))
      (ConjClasses.mk gN)
  have hw_not_bad : w ∉ S_bad := fun h ↦ hw_not (Or.inl h)
  obtain ⟨⟨P, hPp, hPl⟩, hgN_frob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw_frob
  have _ : Algebra.IsUnramifiedAt (𝓞 E) P :=
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hw_frob P
  obtain ⟨Q, hQp, hQ_over_P⟩ := exists_prime_over_ringOfIntegers (L := AlgebraicClosure E) P
  have hQ_over_w : Q.LiesOver w.asIdeal := Ideal.LiesOver.trans Q P w.asIdeal
  obtain ⟨σ, hσ_frob⟩ := exists_isArithFrobAt_heightOneSpectrum w Q
  let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
  change IsArithFrobAt (𝓞 E) σ' Q at hσ_frob
  have hσN_frob : IsArithFrobAt (𝓞 E) (σ'.restrictNormal N) P :=
    hQ_over_P.over ▸ hσ_frob.restrictNormal (M := N)
  have hσN_eq : σ'.restrictNormal N = gN :=
    NumberField.isArithFrobAt_eq_of_isUnramifiedAt hσN_frob hgN_frob
  have hLN : L ≤ N := IntermediateField.le_normalClosure L
  have hfix : g'⁻¹ * σ' ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hcomm_σ : ((σ'.restrictNormal N ⟨y, hLN hy⟩ : N) : AlgebraicClosure E) = σ' y :=
      AlgEquiv.restrictNormal_commutes σ' N ⟨y, hLN hy⟩
    have hcomm_g : ((gN ⟨y, hLN hy⟩ : N) : AlgebraicClosure E) = g' y :=
      AlgEquiv.restrictNormal_commutes g' N ⟨y, hLN hy⟩
    have hgy : σ' y = g' y := hcomm_σ.symm.trans ((congrArg Subtype.val
      (congrArg (fun φ : N ≃ₐ[E] N ↦ φ ⟨y, hLN hy⟩) hσN_eq)).trans hcomm_g)
    change g'⁻¹ (σ' y) = y
    rw [hgy]
    exact g'.symm_apply_apply y
  have hmem_frob : (σ' : Field.absoluteGaloisGroup E) ∈ frobLocus S_bad :=
    ⟨w, hw_not_bad, Q, hQp, hQ_over_w, hσ_frob⟩
  exact ⟨σ', hmem_frob, ⟨g'⁻¹ * σ', hfix, mul_inv_cancel_left g' σ'⟩⟩

end NumberFieldFrobenius

section CyclotomicEvaluation

private lemma eq_of_pow_prime_pow_eq_one_of_sub_mem {E : Type*} [Field E] {ℓ : ℕ} [Fact ℓ.Prime]
    {w : HeightOneSpectrum (𝓞 E)} (hℓw : (ℓ : 𝓞 E) ∉ w.asIdeal)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.LiesOver w.asIdeal] {k : ℕ}
    {x y : 𝓞 (AlgebraicClosure E)} (hx : x ^ ℓ ^ k = 1) (hy : y ^ ℓ ^ k = 1)
    (hxy : x - y ∈ Q) : x = y := by
  by_cases hk : k = 0
  · subst hk
    rw [pow_zero, pow_one] at hx hy
    exact hx.trans hy.symm
  have hℓ_pos : 0 < ℓ ^ k := pow_pos (Fact.out : ℓ.Prime).pos k
  let z : 𝓞 (AlgebraicClosure E) := x * y ^ (ℓ ^ k - 1)
  have hzy : z * y = x := by
    dsimp only [z]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hℓ_pos, hy, mul_one]
  have hz_pow : z ^ ℓ ^ k = 1 := by
    dsimp only [z]
    rw [mul_pow, hx, one_mul, ← pow_mul, mul_comm, pow_mul, hy, one_pow]
  have hz_mod : z - 1 ∈ Q := by
    have h1 : z - 1 = (x - y) * y ^ (ℓ ^ k - 1) := by
      dsimp only [z]
      rw [sub_mul, ← pow_succ', Nat.sub_add_cancel hℓ_pos, hy]
    exact h1 ▸ Q.mul_mem_right _ hxy
  have hgeom : (∑ i ∈ Finset.range (ℓ ^ k), z ^ i) * (z - 1) = 0 := by
    simpa [hz_pow] using geom_sum_mul z (ℓ ^ k)
  rcases mul_eq_zero.mp hgeom with hsum | hz1
  · exfalso
    have hq_z : Ideal.Quotient.mk Q z = 1 := Ideal.Quotient.eq.mpr (by simpa using hz_mod)
    have hq_sum : Ideal.Quotient.mk Q (∑ i ∈ Finset.range (ℓ ^ k), z ^ i) = (ℓ ^ k : _) := by
      simp [map_sum, map_pow, hq_z]
    rw [hsum, map_zero] at hq_sum
    have hmemE : ((ℓ ^ k : ℕ) : 𝓞 E) ∈ Q.under (𝓞 E) := by
      rw [Ideal.mem_under, map_natCast]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq_sum.symm
    rw [← Ideal.LiesOver.over (P := Q) (p := w.asIdeal), Nat.cast_pow] at hmemE
    exact hℓw (w.isPrime.mem_of_pow_mem k hmemE)
  · rw [← hzy, sub_eq_zero.mp hz1, one_mul]

private def rootInt {E : Type*} [Field E] {m : ℕ} (hm : m ≠ 0) {t : AlgebraicClosure E}
    (ht : t ^ m = 1) : 𝓞 (AlgebraicClosure E) :=
  ⟨t, ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm, by simp [ht]⟩⟩

/-- At every prime `Q` above `w : HeightOneSpectrum (𝓞 E)` with `(ℓ : 𝓞 E) ∉ w.asIdeal`, the
`ℓ`-adic cyclotomic character `TauCeti.localCyclotomicCharacter ℓ E` vanishes on inertia. -/
theorem inertia_le_ker_localCyclotomicCharacter {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {w : HeightOneSpectrum (𝓞 E)} (hℓw : (ℓ : 𝓞 E) ∉ w.asIdeal)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.LiesOver w.asIdeal] :
    Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤
      (TauCeti.localCyclotomicCharacter ℓ E).ker := by
  intro γ hγ
  let γ_abs : Field.absoluteGaloisGroup E := γ
  change TauCeti.localCyclotomicCharacter ℓ E γ_abs = 1
  rw [TauCeti.localCyclotomicCharacter_apply, TauCeti.cyclotomicCharacter_eq_one_iff]
  intro k t ht
  let tO := rootInt (pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero) ht
  have htO_pow : tO ^ ℓ ^ k = 1 := Subtype.ext ht
  have hγtO_pow : (γ • tO) ^ ℓ ^ k = 1 := by
    ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow, map_one,
      NumberField.algebraMap_smul_eq_apply]
    change (γ t) ^ ℓ ^ k = 1
    rw [← map_pow, ht, map_one]
  have heq := congrArg (algebraMap (𝓞 (AlgebraicClosure E)) (AlgebraicClosure E))
    (eq_of_pow_prime_pow_eq_one_of_sub_mem hℓw Q hγtO_pow htO_pow (Ideal.mem_inertia.mp hγ tO))
  rwa [NumberField.algebraMap_smul_eq_apply] at heq

/-- **Cyclotomic Frobenius Norm Law**: at any prime `Q` above `w : HeightOneSpectrum (𝓞 E)` with
`(ℓ : 𝓞 E) ∉ w.asIdeal`, any arithmetic Frobenius `σ` at `Q` over `𝓞 E` satisfies
`(TauCeti.localCyclotomicCharacter ℓ E σ : ℤ_[ℓ]) = Ideal.absNorm w.asIdeal`. -/
theorem coe_localCyclotomicCharacter_of_isArithFrobAt {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {w : HeightOneSpectrum (𝓞 E)} (hℓw : (ℓ : 𝓞 E) ∉ w.asIdeal)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.LiesOver w.asIdeal]
    {σ : Field.absoluteGaloisGroup E}
    (hσ : IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q) :
    (TauCeti.localCyclotomicCharacter ℓ E σ : ℤ_[ℓ]) = (Ideal.absNorm w.asIdeal : ℤ_[ℓ]) := by
  let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
  change IsArithFrobAt (𝓞 E) σ' Q at hσ
  have hcard : Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) = Ideal.absNorm w.asIdeal := by
    rw [← Ideal.LiesOver.over (P := Q) (p := w.asIdeal), Ideal.absNorm_eq_natCard]
  rw [TauCeti.localCyclotomicCharacter_apply]
  refine TauCeti.coe_cyclotomicCharacter_eq_natCast ℓ fun k t ht ↦ ?_
  let tO := rootInt (pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero) ht
  have htO_one : tO ^ ℓ ^ k = 1 := Subtype.ext ht
  have htO_pow : (tO ^ Ideal.absNorm w.asIdeal) ^ ℓ ^ k = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, htO_one, one_pow]
  have hσtO_pow : (σ' • tO) ^ ℓ ^ k = 1 := by
    ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow, map_one,
      NumberField.algebraMap_smul_eq_apply]
    change (σ' t) ^ ℓ ^ k = 1
    rw [← map_pow, ht, map_one]
  have hmem : σ' • tO - tO ^ Ideal.absNorm w.asIdeal ∈ Q := by
    have h := hσ tO
    rwa [MulSemiringAction.toAlgHom_apply, hcard] at h
  have heq := congrArg (algebraMap (𝓞 (AlgebraicClosure E)) (AlgebraicClosure E))
    (eq_of_pow_prime_pow_eq_one_of_sub_mem hℓw Q hσtO_pow htO_pow hmem)
  rwa [NumberField.algebraMap_smul_eq_apply, map_pow] at heq

/-- Integer-power evaluation of `TauCeti.cyclotomicCharacterPow ℓ E A m` at an arithmetic Frobenius
above `w` (`(ℓ : 𝓞 E) ∉ w.asIdeal`) over any `ℤ_[ℓ]`-field `A`. -/
theorem coe_cyclotomicCharacterPow_of_isArithFrobAt {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (A : Type*) [Field A] [Algebra ℤ_[ℓ] A] (m : ℤ)
    {w : HeightOneSpectrum (𝓞 E)} (hℓw : (ℓ : 𝓞 E) ∉ w.asIdeal)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.LiesOver w.asIdeal]
    {σ : Field.absoluteGaloisGroup E}
    (hσ : IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q) :
    (TauCeti.cyclotomicCharacterPow ℓ E A m σ : A) = (Ideal.absNorm w.asIdeal : A) ^ m := by
  have hbase : algebraMap ℤ_[ℓ] A (TauCeti.localCyclotomicCharacter ℓ E σ : ℤ_[ℓ]) =
      (Ideal.absNorm w.asIdeal : A) := by
    rw [coe_localCyclotomicCharacter_of_isArithFrobAt ℓ hℓw Q hσ, map_natCast]
  let u : Aˣ := Units.map (algebraMap ℤ_[ℓ] A).toMonoidHom
    (TauCeti.localCyclotomicCharacter ℓ E σ)
  have hpow : TauCeti.cyclotomicCharacterPow ℓ E A m σ = u ^ m := by
    rw [TauCeti.cyclotomicCharacterPow_apply, map_zpow]
  rw [hpow, Units.val_zpow_eq_zpow_val]
  exact congrArg (· ^ m) hbase

end CyclotomicEvaluation

section CMConjugationFrobenius

private lemma exists_liesOver_comap_isArithFrobAt_map {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (eO : 𝓞 K ≃+* 𝓞 L) (heO : ∀ x : 𝓞 K, (eO x : L) = e (x : K))
    (pL : Ideal (𝓞 L)) (Q : Ideal (𝓞 (AlgebraicClosure L))) [Q.IsPrime] [Q.LiesOver pL]
    {σ : Field.absoluteGaloisGroup L}
    (hσ : IsArithFrobAt (M := AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) (𝓞 L) σ Q) :
    ∃ Qc : Ideal (𝓞 (AlgebraicClosure K)),
      Qc.IsPrime ∧ Qc.LiesOver (pL.comap eO.toRingHom) ∧
      IsArithFrobAt (M := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (𝓞 K)
        (Field.absoluteGaloisGroup.map e.toRingHom σ) Qc := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  let liftAlg : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := liftAlg.toAlgebra
  let φ : AlgebraicClosure K →+* AlgebraicClosure L :=
    algebraMap (AlgebraicClosure K) (AlgebraicClosure L)
  let φO : 𝓞 (AlgebraicClosure K) →+* 𝓞 (AlgebraicClosure L) :=
    NumberField.RingOfIntegers.mapRingHom φ
  let Qc : Ideal (𝓞 (AlgebraicClosure K)) := Q.comap φO
  have hQc_prime : Qc.IsPrime := Q.comap_isPrime φO
  have hmap_base : ∀ x : 𝓞 K,
      φO (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) x) =
        algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) (eO x) := fun x ↦ by
    ext
    change φ (algebraMap K (AlgebraicClosure K) (x : K)) =
      algebraMap L (AlgebraicClosure L) (eO x : L)
    rw [heO x]
    exact (IsScalarTower.algebraMap_apply K (AlgebraicClosure K)
      (AlgebraicClosure L) (x : K)).symm.trans
      (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) (x : K))
  have hQc_under_Q : Qc.under (𝓞 K) = (Q.under (𝓞 L)).comap (eO : 𝓞 K →+* 𝓞 L) := by
    ext x
    rw [Ideal.mem_under, Ideal.mem_comap, hmap_base x, ← Ideal.mem_under, Ideal.mem_comap]
    rfl
  have hQc_under : Qc.under (𝓞 K) = pL.comap eO.toRingHom := by
    rw [hQc_under_Q, ← Ideal.LiesOver.over (P := Q) (p := pL)]
    rfl
  have hQc_lies : Qc.LiesOver (pL.comap eO.toRingHom) := ⟨hQc_under.symm⟩
  have hcard : Nat.card (𝓞 K ⧸ Qc.under (𝓞 K)) = Nat.card (𝓞 L ⧸ Q.under (𝓞 L)) :=
    Nat.card_congr (Ideal.quotientEquiv (Qc.under (𝓞 K)) (Q.under (𝓞 L)) eO
      (hQc_under_Q ▸
        (Ideal.map_comap_of_surjective (eO : 𝓞 K →+* 𝓞 L) eO.surjective _).symm)).toEquiv
  let σL : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L := σ
  change IsArithFrobAt (𝓞 L) σL Q at hσ
  let σK : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
    Field.absoluteGaloisGroup.mapOfAlgebra K L σ
  have hfrobK : IsArithFrobAt (𝓞 K) σK Qc := fun y ↦ by
    rw [MulSemiringAction.toAlgHom_apply, Ideal.mem_comap, map_sub, map_pow, hcard]
    have hsmul : φO (σK • y) = σL • φO y :=
      Subtype.ext (TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes K L σ (y : AlgebraicClosure K))
    rw [hsmul]
    exact hσ (φO y)
  exact ⟨Qc, hQc_prime, hQc_lies, hfrobK⟩

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- Canonical topological group automorphism of `Field.absoluteGaloisGroup E` induced by CM complex
conjugation `IsCMField.complexConj E`. -/
@[expose] def cmGalEquiv : Field.absoluteGaloisGroup E ≃ₜ* Field.absoluteGaloisGroup E :=
  TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv

/-- Definitional expansion of `cmGalEquiv`. -/
theorem cmGalEquiv_def :
    cmGalEquiv E = TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv := by
  rfl

/-- Pointwise evaluation of `cmGalEquiv`. -/
@[simp]
theorem cmGalEquiv_apply (g : Field.absoluteGaloisGroup E) :
    cmGalEquiv E g = Field.absoluteGaloisGroup.map (IsCMField.complexConj E).toRingHom g := by
  rw [cmGalEquiv_def, TauCeti.absoluteGaloisGroupMapEquiv_apply]

variable {E}

/-- Absolute norm invariance `Ideal.absNorm (conjPrime E w).asIdeal = Ideal.absNorm w.asIdeal`
under CM complex conjugation. -/
theorem absNorm_conjPrime (w : HeightOneSpectrum (𝓞 E)) :
    Ideal.absNorm (conjPrime E w).asIdeal = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  let eO := (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
  have hcomap : (conjPrime E w).asIdeal = w.asIdeal.comap (eO : 𝓞 E →+* 𝓞 E) := by
    ext x
    rw [mem_asIdeal_conjPrime_iff, Ideal.mem_comap]
    rfl
  exact Nat.card_congr (Ideal.quotientEquiv (conjPrime E w).asIdeal w.asIdeal eO
    (hcomap ▸
      (Ideal.map_comap_of_surjective (eO : 𝓞 E →+* 𝓞 E) eO.surjective w.asIdeal).symm)).toEquiv

/-- Natural-number casts belong to `(conjPrime E w).asIdeal` if and only if they belong to
`w.asIdeal`. -/
theorem natCast_mem_conjPrime_iff (w : HeightOneSpectrum (𝓞 E)) (m : ℕ) :
    (m : 𝓞 E) ∈ (conjPrime E w).asIdeal ↔ (m : 𝓞 E) ∈ w.asIdeal := by
  rw [mem_asIdeal_conjPrime_iff, map_natCast]

/-- **CM Conjugation Transport of Arithmetic Frobenius**: if `σ` is an arithmetic Frobenius at a
prime `Q` of `𝓞 (AlgebraicClosure E)` lying over `w.asIdeal`, there exists a prime `Qc` of
`𝓞 (AlgebraicClosure E)` lying over `(conjPrime E w).asIdeal` at which `cmGalEquiv E σ` is an
arithmetic Frobenius over `𝓞 E`. -/
theorem exists_liesOver_conjPrime_isArithFrobAt_cmGalEquiv (w : HeightOneSpectrum (𝓞 E))
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
    {σ : Field.absoluteGaloisGroup E}
    (hσ : IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q) :
    ∃ Qc : Ideal (𝓞 (AlgebraicClosure E)),
      Qc.IsPrime ∧ Qc.LiesOver (conjPrime E w).asIdeal ∧
      IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E)
        (cmGalEquiv E σ) Qc := by
  obtain ⟨Qc, hQp, hQl, hfrob⟩ := exists_liesOver_comap_isArithFrobAt_map
    (IsCMField.complexConj E).toRingEquiv (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
    (fun _ ↦ rfl) w.asIdeal Q hσ
  have hcomap : w.asIdeal.comap (IsCMField.ringOfIntegersComplexConj E).toRingEquiv.toRingHom =
      (conjPrime E w).asIdeal := by
    ext x
    rw [Ideal.mem_comap, mem_asIdeal_conjPrime_iff]
    rfl
  rw [hcomap] at hQl
  rw [cmGalEquiv_apply]
  exact ⟨Qc, hQp, hQl, hfrob⟩

end CMConjugationFrobenius

end AbsoluteFrobeniusAndCyclotomic

/-! ### 2. Polynomial Root Extraction, Contragredient Euler Reflection, and Fontaine Descent -/

section PolynomialAndFontaineDescent

private lemma coeff_zero_pow_eq_one {R : Type*} [CommRing R] {P : R[X]} (hP0 : P.coeff 0 = 1) :
    ∀ d : ℕ, (P ^ d).coeff 0 = 1
  | 0 => by simp
  | d + 1 => by
    rw [pow_succ, mul_coeff_zero, coeff_zero_pow_eq_one hP0 d, hP0, mul_one]

/-- **Constant-One Polynomial $m$-th Root Uniqueness**: over an additive-torsion-free commutative
ring `R`, if `1 ≤ m`, `P.coeff 0 = 1`, `Q.coeff 0 = 1`, and `P ^ m = Q ^ m`, then `P = Q`. -/
theorem eq_of_pow_eq_of_coeff_zero_eq_one {R : Type*} [CommRing R] [IsAddTorsionFree R]
    {m : ℕ} (hm : 1 ≤ m) {P Q : R[X]} (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hpow : P ^ m = Q ^ m) : P = Q := by
  have hsum_c0 : ∀ r : ℕ, (∑ i ∈ Finset.range r, P ^ i * Q ^ (m - 1 - i)).coeff 0 = (r : R) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, coeff_add, ih, mul_coeff_zero,
        coeff_zero_pow_eq_one hP0, coeff_zero_pow_eq_one hQ0, mul_one, Nat.cast_add, Nat.cast_one]
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k'
    · exact hP0.trans hQ0.symm
    · have hdvd : X ^ (k' + 1) ∣ (P - Q) := by
        rw [X_pow_dvd_iff]
        intro d hd
        rw [coeff_sub, sub_eq_zero]
        exact ih d hd
      obtain ⟨D, hD⟩ := hdvd
      have hD0 : D.coeff 0 = P.coeff (k' + 1) - Q.coeff (k' + 1) := by
        have hc := congrArg (fun f : R[X] ↦ f.coeff (0 + (k' + 1))) hD
        rw [coeff_X_pow_mul D (k' + 1) 0, zero_add, coeff_sub] at hc
        exact hc.symm
      let S : R[X] := ∑ i ∈ Finset.range m, P ^ i * Q ^ (m - 1 - i)
      have hgeom : (P - Q) * S = P ^ m - Q ^ m :=
        (mul_comm (P - Q) S).trans (geom_sum₂_mul P Q m)
      rw [hpow, sub_self, hD, mul_assoc] at hgeom
      have hc0 : (D * S).coeff 0 = 0 := by
        have hc := congrArg (fun f : R[X] ↦ f.coeff (0 + (k' + 1))) hgeom
        rwa [coeff_X_pow_mul (D * S) (k' + 1) 0, zero_add, coeff_zero] at hc
      rw [mul_coeff_zero, hD0, hsum_c0 m, mul_comm] at hc0
      have hnsmul : m • (P.coeff (k' + 1) - Q.coeff (k' + 1)) = 0 := by
        rwa [nsmul_eq_mul]
      have hm0 : m ≠ 0 := by omega
      exact sub_eq_zero.mp ((nsmul_eq_zero_iff_right hm0).mp hnsmul)

/-- Multiplicity-`m` isotypic sum `(Fin m → Fin n → k)` of `matrixToLinRep ρ`. -/
@[expose] def isotypicRep {G k : Type*} [Group G] [CommRing k] (m : ℕ) {n : ℕ}
    (ρ : G →* GL (Fin n) k) : Representation k G (Fin m → Fin n → k) where
  toFun g := LinearMap.piMap (fun _ : Fin m ↦ matrixToLinRep ρ g)
  map_one' := by
    ext x j i
    simp
  map_mul' g h := by
    ext x j i
    simp

/-- Pointwise evaluation of `isotypicRep`. -/
@[simp]
theorem isotypicRep_apply {G k : Type*} [Group G] [CommRing k] (m : ℕ) {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) :
    isotypicRep m ρ g = LinearMap.piMap (fun _ : Fin m ↦ matrixToLinRep ρ g) := by
  rfl

/-- For `1 ≤ m`, `isotypicRep m ρ` has the same kernel as `ρ`. -/
theorem ker_isotypicRep {G k : Type*} [Group G] [CommRing k] {m n : ℕ} (hm : 1 ≤ m)
    (ρ : G →* GL (Fin n) k) :
    (isotypicRep m ρ).ker = ρ.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  let j₀ : Fin m := ⟨0, hm⟩
  constructor
  · intro hg
    apply Units.ext
    ext r c
    have hv := congrFun (congrFun (LinearMap.congr_fun hg (fun _ ↦ Pi.single c (1 : k))) j₀) r
    change ((ρ g).val.mulVec (Pi.single c (1 : k))) r = (Pi.single c (1 : k) : Fin n → k) r at hv
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at hv
    rw [hv, Units.val_one, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc
      simp
    · simp [hrc]
  · intro hg
    ext x j r
    simp [isotypicRep_apply, matrixToLinRep_apply, hg]

private lemma coeff_one_pow_of_coeff_zero_eq_one {R : Type*} [CommRing R] {P : R[X]}
    (hP0 : P.coeff 0 = 1) : ∀ d : ℕ, (P ^ d).coeff 1 = (d : R) * P.coeff 1
  | 0 => by simp [coeff_one]
  | d + 1 => by
    rw [pow_succ, mul_coeff_one, coeff_one_pow_of_coeff_zero_eq_one hP0 d,
      coeff_zero_pow_eq_one hP0 d, hP0, one_mul, mul_one, Nat.cast_add, Nat.cast_one]
    ring

/-- Power-trace scaling `trace((isotypicRep m ρ g)^r) = m * trace((matrixToLinRep ρ g)^r)`. -/
theorem trace_isotypicRep_pow {G K : Type*} [Group G] [Field K] (m : ℕ) {n : ℕ}
    (ρ : G →* GL (Fin n) K) (g : G) (r : ℕ) :
    LinearMap.trace K (Fin m → Fin n → K) ((isotypicRep m ρ g) ^ r) =
      (m : K) * LinearMap.trace K (Fin n → K) ((matrixToLinRep ρ g) ^ r) := by
  have hpow : (isotypicRep m ρ g) ^ r =
      LinearMap.piMap (fun _ : Fin m ↦ (matrixToLinRep ρ g) ^ r) := by
    induction r with
    | zero =>
      ext x j i
      rfl
    | succ r ih =>
      rw [pow_succ, ih]
      ext x j i
      simp [pow_succ]
  rw [hpow, ← LinearMap.projectiveTrace_eq_trace, ← LinearMap.projectiveTrace_eq_trace]
  have h1 := LinearMap.coeff_projectiveCharpolyRev_one
    (LinearMap.piMap (fun _ : Fin m ↦ (matrixToLinRep ρ g) ^ r))
  rw [LinearMap.projectiveCharpolyRev_piMap, Finset.prod_const, Finset.card_fin,
    coeff_one_pow_of_coeff_zero_eq_one (LinearMap.coeff_projectiveCharpolyRev_zero _) m,
    LinearMap.coeff_projectiveCharpolyRev_one, mul_neg] at h1
  exact neg_inj.mp h1.symm

/-- Exact $m$-th power formula for `projectiveCharpolyRev` on `isotypicRep m ρ`. -/
theorem projectiveCharpolyRev_isotypicRep {G k : Type*} [Group G] [CommRing k] (m : ℕ) {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) :
    (isotypicRep m ρ g).projectiveCharpolyRev =
      ((matrixToLinRep ρ g).projectiveCharpolyRev) ^ m := by
  rw [isotypicRep_apply, LinearMap.projectiveCharpolyRev_piMap, Finset.prod_const, Finset.card_fin]

/-- Over an additive-torsion-free commutative ring `k` with `1 ≤ m` and `Q.coeff 0 = 1`,
`(isotypicRep m ρ g).projectiveCharpolyRev = Q ^ m` holds iff
`(matrixToLinRep ρ g).projectiveCharpolyRev = Q`. -/
theorem projectiveCharpolyRev_isotypicRep_eq_pow_iff {G k : Type*} [Group G] [CommRing k]
    [IsAddTorsionFree k] {m n : ℕ} (hm : 1 ≤ m) (ρ : G →* GL (Fin n) k) (g : G) {Q : k[X]}
    (hQ0 : Q.coeff 0 = 1) :
    (isotypicRep m ρ g).projectiveCharpolyRev = Q ^ m ↔
      (matrixToLinRep ρ g).projectiveCharpolyRev = Q := by
  rw [projectiveCharpolyRev_isotypicRep]
  refine ⟨fun h ↦ eq_of_pow_eq_of_coeff_zero_eq_one hm
    (LinearMap.coeff_projectiveCharpolyRev_zero _) hQ0 h, fun h ↦ h ▸ rfl⟩

/-- Contragredient-twist Euler polynomial operator sending $P(X) = \prod_{j=1}^n (1 - \lambda_j X)$
to $(P_n^{-1} \cdot \mathrm{reflect}_n(P))(c X) = \prod_{j=1}^n (1 - c \lambda_j^{-1} X)$. -/
@[expose] def dualEulerPoly {F : Type*} [Field F] (n : ℕ) (c : F) (P : F[X]) : F[X] :=
  (C (P.coeff n)⁻¹ * P.reflect n).comp (C c * X)

/-- Definitional expansion of `dualEulerPoly`. -/
theorem dualEulerPoly_def {F : Type*} [Field F] (n : ℕ) (c : F) (P : F[X]) :
    dualEulerPoly n c P = (C (P.coeff n)⁻¹ * P.reflect n).comp (C c * X) := by
  rfl

/-- `dualEulerPoly` commutes with every field homomorphism `φ : F →+* F'`. -/
theorem map_dualEulerPoly {F F' : Type*} [Field F] [Field F'] (φ : F →+* F') (n : ℕ) (c : F)
    (P : F[X]) :
    (dualEulerPoly n c P).map φ = dualEulerPoly n (φ c) (P.map φ) := by
  have hrefl : (P.reflect n).map φ = (P.map φ).reflect n := by
    ext k
    simp [coeff_reflect]
  rw [dualEulerPoly_def, dualEulerPoly_def, Polynomial.map_comp, Polynomial.map_mul, map_C,
    map_inv₀, coeff_map, hrefl, Polynomial.map_mul, map_C, map_X]

private lemma coeff_n_mul_inv_charpolyRev {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) :
    C (g.val.charpolyRev.coeff n) * (g⁻¹).val.charpolyRev = g.val.charpolyRev.reflect n := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  let gX : GL (Fin n) R[X] := Matrix.GeneralLinearGroup.map C g
  have hprod : gX.val * (1 - (X : R[X]) • (gX⁻¹).val) = gX.val - (X : R[X]) • 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Units.mul_inv]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul] at hdet
  have hdet_gX : gX.val.det = C g.val.det := (RingHom.map_det C g.val).symm
  have hrhs : (gX.val - (X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X])).det =
      (-1 : R[X]) ^ n * g.val.charpoly := by
    have hneg : gX.val - (X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) =
        -(Matrix.scalar (Fin n) X - g.val.map C) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [gX]
      · simp [gX, hij]
    rw [hneg, Matrix.det_neg, Fintype.card_fin]
    rfl
  have hinv_rev : (1 - (X : R[X]) • (gX⁻¹).val).det = (g⁻¹).val.charpolyRev := rfl
  rw [hdet_gX, hinv_rev, hrhs] at hdet
  have hrefl_char : g.val.charpolyRev.reflect n = g.val.charpoly := by
    have h1 := Matrix.charpolyRev_eq_reflect g.val
    rw [Fintype.card_fin] at h1
    exact (congrArg (Polynomial.reflect n) h1).trans reflect_reflect
  have hcard := Matrix.coeff_charpolyRev_card g.val
  rw [Fintype.card_fin] at hcard
  rw [hcard, map_mul, map_pow, map_neg, map_one, mul_assoc, hdet, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul, hrefl_char]

private lemma inv_charpolyRev_eq_reflect {F : Type*} [Field F] {n : ℕ} (g : GL (Fin n) F) :
    (g⁻¹).val.charpolyRev = C (g.val.charpolyRev.coeff n)⁻¹ * g.val.charpolyRev.reflect n := by
  have hc_ne : g.val.charpolyRev.coeff n ≠ 0 := by
    have hcard := Matrix.coeff_charpolyRev_card g.val
    rw [Fintype.card_fin] at hcard
    rw [hcard]
    exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
      ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
  have hmul := congrArg (fun Q : F[X] ↦ C (g.val.charpolyRev.coeff n)⁻¹ * Q)
    (coeff_n_mul_inv_charpolyRev g)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at hmul

private lemma charpolyRev_smul_matrix {R : Type*} [CommRing R] {n : ℕ} (c : R)
    (M : Matrix (Fin n) (Fin n) R) :
    (c • M).charpolyRev = M.charpolyRev.comp (C c * X) := by
  have hdet := (Polynomial.eval₂RingHom C (C c * X)).map_det (1 - (X : R[X]) • M.map C)
  change M.charpolyRev.comp (C c * X) =
    ((1 - (X : R[X]) • M.map C).map (Polynomial.eval₂RingHom C (C c * X))).det at hdet
  rw [hdet, Matrix.charpolyRev]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, coe_eval₂RingHom, eval₂_sub, eval₂_one, eval₂_mul, eval₂_X, eval₂_C, map_mul]
    ring
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, zero_sub, coe_eval₂RingHom, eval₂_neg, eval₂_mul, eval₂_X, eval₂_C, map_mul]
    ring

/-- Exact reversed characteristic polynomial of
`(Representation.charTwist μ (matrixToLinRep ρ).dual) g` in terms of `dualEulerPoly`. -/
theorem projectiveCharpolyRev_charTwist_dual_matrixToLinRep {G F : Type*} [Group G] [Field F]
    {n : ℕ} (μ : G →* Fˣ) (ρ : G →* GL (Fin n) F) (g : G) :
    ((Representation.charTwist μ (matrixToLinRep ρ).dual) g).projectiveCharpolyRev =
      dualEulerPoly n (μ g : F) ((matrixToLinRep ρ g).projectiveCharpolyRev) := by
  let b := Pi.basisFun F (Fin n)
  have hbase_g : (matrixToLinRep ρ g).projectiveCharpolyRev = (ρ g).val.charpolyRev := by
    rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b]
    change (LinearMap.toMatrix b b (Matrix.toLin' (ρ g).val)).charpolyRev = (ρ g).val.charpolyRev
    rw [← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]
  have hmat : LinearMap.toMatrix b.dualBasis b.dualBasis
      ((Representation.charTwist μ (matrixToLinRep ρ).dual) g) =
      (μ g : F) • ((ρ g)⁻¹).valᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    rw [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr, Module.Basis.coe_dualBasis,
      Representation.charTwist_apply_apply, LinearMap.smul_apply, Representation.dual_apply,
      Module.Dual.transpose_apply, LinearMap.comp_apply, Module.Basis.coord_apply,
      Pi.basisFun_repr, Pi.basisFun_apply, matrixToLinRep_apply, map_inv,
      Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.smul_apply,
      Matrix.transpose_apply]
  rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b.dualBasis, hmat, charpolyRev_smul_matrix,
    Matrix.charpolyRev_transpose, inv_charpolyRev_eq_reflect, hbase_g, dualEulerPoly_def]

/-- `dualEulerPoly` at scale `N(w)^{n-1}` transforms the Satake polynomial of
`j ↦ N(w)^{(n-1)/2} * α j` into the Satake polynomial of `j ↦ N(w)^{(n-1)/2} * (α j)⁻¹`. -/
theorem dualEulerPoly_unramifiedSatakeInvPoly {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) (αw : Fin n → ℂˣ) :
    dualEulerPoly n ((Ideal.absNorm w.asIdeal : ℂ) ^ ((n : ℤ) - 1))
        (unramifiedSatakeInvPoly (fun j : Fin n ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (αw j : ℂ))) =
      unramifiedSatakeInvPoly (fun j : Fin n ↦
        ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) *
          (((αw j)⁻¹ : ℂˣ) : ℂ)) := by
  have hN_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot))
  let qHalfR : ℝ := (Ideal.absNorm w.asIdeal : ℝ) ^ (((n : ℝ) - 1) / 2)
  have hqHalf_eq : ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) =
      (qHalfR : ℂ) := by
    have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by
      norm_cast
    exact (congrArg (fun z : ℂ ↦ z ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) hcast).trans
      (Complex.ofReal_cpow hN_pos.le (((n : ℝ) - 1) / 2)).symm
  let qHalfU : ℂˣ :=
    Units.mk0 (qHalfR : ℂ) (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne')
  let β : Fin n → ℂˣ := fun j ↦ qHalfU * αw j
  let D : GL (Fin n) ℂ := diagonalGL β
  have hDinv_rev : (D⁻¹).val.charpolyRev =
      unramifiedSatakeInvPoly (fun j : Fin n ↦ (((β j)⁻¹ : ℂˣ) : ℂ)) := by
    have h1 : D * diagonalGL (fun j ↦ (β j)⁻¹) = 1 := by
      apply Units.ext
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [D, coe_diagonalGL]
      · simp [D, coe_diagonalGL, hij]
    rw [(congrArg Units.val (mul_eq_one_iff_inv_eq.mp h1)).trans (coe_diagonalGL _),
      Matrix.charpolyRev_diagonal, unramifiedSatakeInvPoly_def]
  have hlhs_poly : unramifiedSatakeInvPoly (fun j : Fin n ↦
      ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (αw j : ℂ)) =
      D.val.charpolyRev := by
    rw [coe_diagonalGL, Matrix.charpolyRev_diagonal, unramifiedSatakeInvPoly_def]
    congr 1
    funext j
    rw [hqHalf_eq]
    simp [β, qHalfU]
  rw [hlhs_poly, dualEulerPoly_def, ← inv_charpolyRev_eq_reflect D, hDinv_rev,
    unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp]
  have hsq : (Ideal.absNorm w.asIdeal : ℝ) ^ ((n : ℤ) - 1) * qHalfR⁻¹ = qHalfR := by
    dsimp only [qHalfR]
    rw [← Real.rpow_intCast, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
    congr 1
    push_cast
    ring
  have hsqC : ((Ideal.absNorm w.asIdeal : ℂ) ^ ((n : ℤ) - 1)) * ((qHalfR : ℂ)⁻¹) =
      (qHalfR : ℂ) := by
    have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by
      norm_cast
    rw [hcast, ← Complex.ofReal_zpow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hsq]
  have hβ_inv : (((β j)⁻¹ : ℂˣ) : ℂ) = (qHalfR : ℂ)⁻¹ * (((αw j)⁻¹ : ℂˣ) : ℂ) := by
    simp [β, qHalfU, mul_comm]
  rw [hβ_inv, hqHalf_eq, ← mul_assoc, ← map_mul]
  refine congrArg (1 - ·) (congrArg (· * X) (congrArg C ?_))
  calc
    (qHalfR : ℂ)⁻¹ * (((αw j)⁻¹ : ℂˣ) : ℂ) * ((Ideal.absNorm w.asIdeal : ℂ) ^ ((n : ℤ) - 1))
      = (((Ideal.absNorm w.asIdeal : ℂ) ^ ((n : ℤ) - 1)) * (qHalfR : ℂ)⁻¹) *
          (((αw j)⁻¹ : ℂˣ) : ℂ) := by ring
    _ = (qHalfR : ℂ) * (((αw j)⁻¹ : ℂˣ) : ℂ) := by rw [hsqC]

/-- Multiplicity-`m` direct-power representation `Fin m → V` of `ρ₀ : Representation F G V`. -/
@[expose] def piRep {G F V : Type*} [Group G] [CommRing F] [AddCommGroup V] [Module F V] (m : ℕ)
    (ρ₀ : Representation F G V) : Representation F G (Fin m → V) where
  toFun g := LinearMap.piMap (fun _ : Fin m ↦ ρ₀ g)
  map_one' := by
    ext f i
    simp
  map_mul' g h := by
    ext f i
    simp

/-- Pointwise evaluation of `piRep`. -/
@[simp]
theorem piRep_apply {G F V : Type*} [Group G] [CommRing F] [AddCommGroup V] [Module F V] (m : ℕ)
    (ρ₀ : Representation F G V) (g : G) (f : Fin m → V) (i : Fin m) :
    piRep m ρ₀ g f i = ρ₀ g (f i) := by
  rfl

/-- **Fontaine Period-Admissibility Multiplicity Descent**: for `1 ≤ m` and any finite-dimensional
`F`-representation `ρ₀ : Representation F G V` over a period field `B`, `piRep m ρ₀` satisfies
`PadicHodge.IsPeriodAdmissible B` if and only if `PadicHodge.IsPeriodAdmissible B ρ₀`. -/
theorem isPeriodAdmissible_pi_iff {G F B V : Type*} [Group G] [Field F] [Field B] [Algebra F B]
    [MulSemiringAction G B] [SMulCommClass G F B] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {m : ℕ} (hm : 1 ≤ m) (ρ₀ : Representation F G V) :
    PadicHodge.IsPeriodAdmissible B (piRep m ρ₀) ↔ PadicHodge.IsPeriodAdmissible B ρ₀ := by
  let E₀ := PadicHodge.periodFixedField G F B
  let fwd : B ⊗[F] (Fin m → V) →ₗ[B] (Fin m → B ⊗[F] V) :=
    LinearMap.pi fun i : Fin m ↦
      TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B)
        (LinearMap.proj i : (Fin m → V) →ₗ[F] V)
  let bwd : (Fin m → B ⊗[F] V) →ₗ[F] B ⊗[F] (Fin m → V) :=
    ∑ i : Fin m,
      (TensorProduct.map (LinearMap.id : B →ₗ[F] B)
        (LinearMap.single F (fun _ : Fin m ↦ V) i)).comp (LinearMap.proj i)
  have hleft_map : bwd.comp (fwd.restrictScalars F) = LinearMap.id :=
    TensorProduct.ext' fun b f ↦ by
      simp only [bwd, fwd, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.coe_restrictScalars,
        LinearMap.proj_apply, LinearMap.pi_apply, TensorProduct.AlgebraTensorModule.map_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.single_apply]
      rw [← TensorProduct.tmul_sum, Finset.univ_sum_single]
  have hleft : ∀ z : B ⊗[F] (Fin m → V), bwd (fwd z) = z :=
    fun z ↦ LinearMap.congr_fun hleft_map z
  have hfwd_single : ∀ (i j : Fin m) (w : B ⊗[F] V),
      fwd (TensorProduct.map (LinearMap.id : B →ₗ[F] B)
        (LinearMap.single F (fun _ : Fin m ↦ V) i) w) j =
        if j = i then w else 0 := fun i j w ↦ by
    let lhsMap : B ⊗[F] V →ₗ[F] B ⊗[F] V :=
      (LinearMap.proj j).comp
        ((fwd.restrictScalars F).comp
          (TensorProduct.map (LinearMap.id : B →ₗ[F] B)
            (LinearMap.single F (fun _ : Fin m ↦ V) i)))
    let rhsMap : B ⊗[F] V →ₗ[F] B ⊗[F] V := if j = i then LinearMap.id else 0
    have heq : lhsMap = rhsMap := TensorProduct.ext' fun b v ↦ by
      by_cases hji : j = i
      · subst hji
        simp [lhsMap, rhsMap, fwd]
      · simp [lhsMap, rhsMap, fwd, hji]
    have hw := LinearMap.congr_fun heq w
    by_cases hji : j = i
    · simpa [lhsMap, rhsMap, hji] using hw
    · simpa [lhsMap, rhsMap, hji] using hw
  have hright : ∀ h : Fin m → B ⊗[F] V, fwd (bwd h) = h := fun h ↦ funext fun j ↦ by
    simp only [bwd, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
      Finset.sum_apply, hfwd_single, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hdiag : ∀ (g : G) (z : B ⊗[F] (Fin m → V)) (i : Fin m),
      fwd (PadicHodge.periodDiagLin B (piRep m ρ₀) g z) i =
        PadicHodge.periodDiagLin B ρ₀ g (fwd z i) := fun g z i ↦ by
    let lMap : B ⊗[F] (Fin m → V) →ₗ[F] B ⊗[F] V :=
      (LinearMap.proj i).comp
        ((fwd.restrictScalars F).comp (PadicHodge.periodDiagLin B (piRep m ρ₀) g))
    let rMap : B ⊗[F] (Fin m → V) →ₗ[F] B ⊗[F] V :=
      (PadicHodge.periodDiagLin B ρ₀ g).comp ((LinearMap.proj i).comp (fwd.restrictScalars F))
    have heq : lMap = rMap := TensorProduct.ext' fun _ _ ↦ rfl
    exact LinearMap.congr_fun heq z
  let dieuEquiv : PadicHodge.fontaineDieudonne B (piRep m ρ₀) ≃ₗ[E₀]
      (Fin m → PadicHodge.fontaineDieudonne B ρ₀) :=
    { toFun d i := ⟨fwd d.1 i, fun g ↦ by rw [← hdiag g d.1 i, d.2 g]⟩
      map_add' d₁ d₂ := funext fun i ↦ Subtype.ext (by simp)
      map_smul' c d := funext fun i ↦ Subtype.ext (by
        change fwd ((c : B) • d.1) i = (c : B) • (fwd d.1 i)
        rw [fwd.map_smul, Pi.smul_apply])
      invFun h := ⟨bwd (fun i ↦ (h i).1), fun g ↦ by
        apply (LinearEquiv.ofBijective (fwd.restrictScalars F)
          ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩).injective
        ext i
        change fwd (PadicHodge.periodDiagLin B (piRep m ρ₀) g (bwd fun j ↦ (h j).1)) i =
          fwd (bwd fun j ↦ (h j).1) i
        rw [hdiag, hright]
        exact (h i).2 g⟩
      left_inv d := Subtype.ext (hleft d.1)
      right_inv h := funext fun i ↦ Subtype.ext (congrFun (hright (fun j ↦ (h j).1)) i) }
  have : FiniteDimensional E₀ (PadicHodge.fontaineDieudonne B ρ₀) :=
    PadicHodge.finiteDimensional_fontaineDieudonne B ρ₀
  have : Module.Free E₀ (PadicHodge.fontaineDieudonne B ρ₀) :=
    Module.Free.of_divisionRing E₀ (PadicHodge.fontaineDieudonne B ρ₀)
  have hfin_dieu : Module.finrank E₀ (PadicHodge.fontaineDieudonne B (piRep m ρ₀)) =
      m * Module.finrank E₀ (PadicHodge.fontaineDieudonne B ρ₀) := by
    rw [LinearEquiv.finrank_eq dieuEquiv, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_fin, smul_eq_mul]
  have hfin_V : Module.finrank F (Fin m → V) = m * Module.finrank F V := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [PadicHodge.isPeriodAdmissible_def, PadicHodge.isPeriodAdmissible_def, hfin_dieu, hfin_V]
  have hm_pos : 0 < m := hm
  refine ⟨fun ⟨_, heq⟩ ↦ ⟨inferInstance, (Nat.mul_right_inj hm_pos.ne').mp heq⟩,
    fun ⟨_, heq⟩ ↦ ⟨inferInstance, congrArg (m * ·) heq⟩⟩

end PolynomialAndFontaineDescent
end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Frobenius

namespace PaperLib.AutomorphicForm

export PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Frobenius (
  exists_prime_liesOver_heightOneSpectrum
  exists_smul_eq_of_liesOver_heightOneSpectrum
  exists_isArithFrobAt_heightOneSpectrum
  exists_prime_and_isArithFrobAt_heightOneSpectrum
  unramified_and_charpolyRev_forall_above_of_exists
  frobLocus
  frobLocus_def
  mem_frobLocus_iff
  finite_places_containing_nat
  dense_frobLocus_of_finite
  inertia_le_ker_localCyclotomicCharacter
  coe_localCyclotomicCharacter_of_isArithFrobAt
  coe_cyclotomicCharacterPow_of_isArithFrobAt
  cmGalEquiv
  cmGalEquiv_def
  cmGalEquiv_apply
  absNorm_conjPrime
  natCast_mem_conjPrime_iff
  exists_liesOver_conjPrime_isArithFrobAt_cmGalEquiv
  eq_of_pow_eq_of_coeff_zero_eq_one
  isotypicRep
  isotypicRep_apply
  ker_isotypicRep
  trace_isotypicRep_pow
  projectiveCharpolyRev_isotypicRep
  projectiveCharpolyRev_isotypicRep_eq_pow_iff
  dualEulerPoly
  dualEulerPoly_def
  map_dualEulerPoly
  projectiveCharpolyRev_charTwist_dual_matrixToLinRep
  dualEulerPoly_unramifiedSatakeInvPoly
  piRep
  piRep_apply
  isPeriodAdmissible_pi_iff
)

end PaperLib.AutomorphicForm
