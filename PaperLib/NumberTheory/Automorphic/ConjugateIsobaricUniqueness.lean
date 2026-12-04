module

public import PaperLib.NumberTheory.Automorphic.AlmostEverywhereEquivalence
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Global Isobaric Rigidity, Newton–Girard Satake Reconstruction, and Galois Semisimplification

Let `E` be a number field and `c : ι → AutomorphicConstituent E LocalFactor` an indexed family of
global automorphic constituents recording an unramified Satake assignment `(c i).satake`, local
factors `(c i).localComponent 𝔭` at all height-one primes (including ramified primes), and
archimedean Hodge–Tate integer weight multisets `(c i).archWeights v` at all infinite places.

Following Jacquet–Shalika (1981), Clozel (1990), and Ramakrishnan (2015), we prove:
1. **Global constituents, conjugate self-duality, and regular algebraic weights**
   (`AutomorphicConstituent`, `rankTwoConjugateConstituent`, `rankThreeConjugateConstituent`,
   `isobaricSatakeOf`, `isobaricLocalFactors`, `isobaricArchWeights`, `conjPrime`,
   `IsConjugateSelfDualSatake`, `IsRegularAlgebraicConstituent`, `HasSymmetricArchWeights`).
2. **Newton–Girard power-sum reconstruction over `ℂ`** (`multisetEulerPoly`, `multisetCharPoly`,
   `multisetPowerSum`, `newton_girard_coeff_congr`, `multisetEulerPoly_eq_of_powerSum_eq`,
   `roots_multisetEulerPoly`, `multiset_eq_of_powerSum_eq`, `satakeMultiset_eq_of_powerTrace_eq`),
   reconstructing any complex multiset unconditionally even when `0` appears as an eigenvalue.
3. **Chebotarev Frobenius hitting and Galois–isobaric rigidity** (`hasDirichletDensity_zero_union`,
   `infinite_frobeniusPrimeSet_diff_of_hasDirichletDensity_zero`, `galoisClassTrace`,
   `galoisClassCharpoly`, `conjClassPow`, `IsFrobeniusSatakeCompatible`,
   `galois_trace_eq_to_global_isobaric_rigidity`, `galois_trace_eq_of_isobaric_perm`,
   `conjugate_isobaric_galois_rigidity_iff`, `global_isobaric_rigidity_of_gl_conj`).
4. **Non-semisimple sharpness obstruction and concrete ground verifications**
   (`unipotentShearMatrix`, `unipotentShearRep`, `not_exists_gl_conj_unipotentShearRep_one`, and
   verifications on `rankTwoConjugateConstituent`, `rankTwoImaginaryConstituent`, and
   `rankThreeConjugateConstituent`).
-/

@[expose] public section

open Filter IsDedekindDomain Polynomial
open scoped NumberField Topology

namespace Automorphic.IsobaricRigidity

section InternalProjections

variable {E : Type*} [Field E] [NumberField E]

private lemma ramifiedSet_zeroRank_eq : (SatakeAssignment.zeroRank E).ramifiedSet = ∅ := rfl
private lemma satakeMultiset_zeroRank_eq (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (SatakeAssignment.zeroRank E).satakeMultiset 𝔭 = 0 := rfl
private lemma mem_ramifiedSet_isobaricAdd_iff (π₁ π₂ : SatakeAssignment E)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    𝔭 ∈ (π₁.isobaricAdd π₂).ramifiedSet ↔ 𝔭 ∈ π₁.ramifiedSet ∨ 𝔭 ∈ π₂.ramifiedSet := by
  classical
  change 𝔭 ∈ (by classical exact π₁.ramifiedSet ∪ π₂.ramifiedSet) ↔ _
  exact Finset.mem_union
private lemma satakeMultiset_isobaricAdd_eq (π₁ π₂ : SatakeAssignment E)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (π₁.isobaricAdd π₂).satakeMultiset 𝔭 = π₁.satakeMultiset 𝔭 + π₂.satakeMultiset 𝔭 := rfl
private lemma isobaricSum_nil_eq :
    SatakeAssignment.isobaricSum ([] : List (SatakeAssignment E)) =
      SatakeAssignment.zeroRank E := rfl
private lemma isobaricSum_cons_eq (π : SatakeAssignment E) (L : List (SatakeAssignment E)) :
    SatakeAssignment.isobaricSum (π :: L) = π.isobaricAdd (SatakeAssignment.isobaricSum L) := rfl
private lemma ramifiedSet_dualConjugate_eq (π : SatakeAssignment E) :
    π.dualConjugate.ramifiedSet = π.ramifiedSet := rfl
private lemma satakeMultiset_dualConjugate_eq (π : SatakeAssignment E)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    π.dualConjugate.satakeMultiset 𝔭 = (π.satakeMultiset 𝔭).map star := rfl
private lemma powerTrace_eq_sum (π : SatakeAssignment E) (k : ℕ) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    π.powerTrace k 𝔭 = ((π.satakeMultiset 𝔭).map (· ^ k)).sum := rfl
private lemma satakeTrace_eq_powerTrace_one (π : SatakeAssignment E)
    (𝔭 : HeightOneSpectrum (𝓞 E)) : π.satakeTrace 𝔭 = π.powerTrace 1 𝔭 := rfl
private lemma charPoly_eq_prod (π : SatakeAssignment E) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    π.charPoly 𝔭 = ((π.satakeMultiset 𝔭).map (fun α ↦ X - C α)).prod := rfl
private lemma eulerPoly_eq_prod (π : SatakeAssignment E) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    π.eulerPoly 𝔭 = ((π.satakeMultiset 𝔭).map (fun α ↦ 1 - C α * X)).prod := rfl
private lemma isWellFormedSatake_iff (π : SatakeAssignment E) :
    IsWellFormedSatake π ↔
      1 ≤ π.rank ∧
        (∀ 𝔭, 𝔭 ∉ π.ramifiedSet → (π.satakeMultiset 𝔭).card = π.rank) ∧
        (∀ 𝔭, 𝔭 ∉ π.ramifiedSet → ∀ α ∈ π.satakeMultiset 𝔭, α ≠ 0) := Iff.rfl
private lemma satakeEquivalentOutside_iff (π₁ π₂ : SatakeAssignment E)
    (S : Set (HeightOneSpectrum (𝓞 E))) :
    SatakeEquivalentOutside π₁ π₂ S ↔
      ∀ 𝔭, 𝔭 ∉ S → 𝔭 ∉ π₁.ramifiedSet → 𝔭 ∉ π₂.ramifiedSet →
        π₁.satakeMultiset 𝔭 = π₂.satakeMultiset 𝔭 := Iff.rfl
private lemma traceEquivalentOutside_iff (π₁ π₂ : SatakeAssignment E)
    (S : Set (HeightOneSpectrum (𝓞 E))) :
    TraceEquivalentOutside π₁ π₂ S ↔
      ∀ 𝔭, 𝔭 ∉ S → 𝔭 ∉ π₁.ramifiedSet → 𝔭 ∉ π₂.ramifiedSet →
        π₁.satakeTrace 𝔭 = π₂.satakeTrace 𝔭 := Iff.rfl

end InternalProjections

private lemma rank_rankTwoDihedral_eq : rankTwoDihedralAssignment.rank = 2 := rfl
private lemma ramifiedSet_rankTwoDihedral_eq : rankTwoDihedralAssignment.ramifiedSet = ∅ := rfl
private lemma satakeMultiset_rankTwoDihedral_eq (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    rankTwoDihedralAssignment.satakeMultiset 𝔭 = {(1 : ℂ), (-1 : ℂ)} := rfl
private lemma rank_rankThreeUnitary_eq : rankThreeUnitaryAssignment.rank = 3 := rfl
private lemma ramifiedSet_rankThreeUnitary_eq : rankThreeUnitaryAssignment.ramifiedSet = ∅ := rfl
private lemma satakeMultiset_rankThreeUnitary_eq (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    rankThreeUnitaryAssignment.satakeMultiset 𝔭 = {(1 : ℂ), Complex.I, -Complex.I} := rfl

/-! ### Section 1: Global Automorphic Constituents, Isobaric Sums & Conjugate Self-Duality -/

/-- Pure-data global automorphic constituent over a number field `E`, recording the unramified
Satake parameter assignment, the local representation factor at every height-one prime ideal
(including ramified primes), and the integer Hodge–Tate weight multiset at every infinite place. -/
structure AutomorphicConstituent (E : Type*) [Field E] [NumberField E] (LocalFactor : Type*) where
  /-- Global unramified Satake parameter assignment over `E`. -/
  satake : SatakeAssignment E
  /-- Local representation component at every finite prime ideal, including ramified primes. -/
  localComponent : HeightOneSpectrum (𝓞 E) → LocalFactor
  /-- Archimedean Hodge–Tate / infinitesimal integer weight multiset at each infinite place. -/
  archWeights : NumberField.InfinitePlace E → Multiset ℤ

/-- Closed general-rank (`rank = 2`) global automorphic constituent over `ℚ` with dihedral unitary
Satake parameters `{1, -1}` and regular algebraic Hodge–Tate weights `{0, 1}`. -/
noncomputable def rankTwoConjugateConstituent : AutomorphicConstituent ℚ (Multiset ℂ) where
  satake := rankTwoDihedralAssignment
  localComponent := fun _ ↦ {(1 : ℂ), (-1 : ℂ)}
  archWeights := fun _ ↦ {(0 : ℤ), (1 : ℤ)}

/-- Unfolding lemma for the Satake assignment of `rankTwoConjugateConstituent`. -/
@[scoped simp] theorem rankTwoConjugateConstituent_satake :
    rankTwoConjugateConstituent.satake = rankTwoDihedralAssignment := rfl

/-- Unfolding lemma for the local finite-place component of `rankTwoConjugateConstituent`. -/
@[scoped simp] theorem rankTwoConjugateConstituent_localComponent (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    rankTwoConjugateConstituent.localComponent 𝔭 = {(1 : ℂ), (-1 : ℂ)} := rfl

/-- Unfolding lemma for the archimedean weight multiset of `rankTwoConjugateConstituent`. -/
@[scoped simp] theorem rankTwoConjugateConstituent_archWeights (v : NumberField.InfinitePlace ℚ) :
    rankTwoConjugateConstituent.archWeights v = {(0 : ℤ), (1 : ℤ)} := rfl

/-- Closed general-rank (`rank = 3`) global automorphic constituent over `ℚ` with conjugate
self-dual unitary Satake parameters `{1, i, -i}` and symmetric Hodge–Tate weights `{-1, 0, 1}`. -/
noncomputable def rankThreeConjugateConstituent : AutomorphicConstituent ℚ (Multiset ℂ) where
  satake := rankThreeUnitaryAssignment
  localComponent := fun _ ↦ {(1 : ℂ), Complex.I, -Complex.I}
  archWeights := fun _ ↦ {(-1 : ℤ), (0 : ℤ), (1 : ℤ)}

/-- Unfolding lemma for the Satake assignment of `rankThreeConjugateConstituent`. -/
@[scoped simp] theorem rankThreeConjugateConstituent_satake :
    rankThreeConjugateConstituent.satake = rankThreeUnitaryAssignment := rfl

/-- Unfolding lemma for the local finite-place component of `rankThreeConjugateConstituent`. -/
@[scoped simp] theorem rankThreeConjugateConstituent_localComponent (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    rankThreeConjugateConstituent.localComponent 𝔭 = {(1 : ℂ), Complex.I, -Complex.I} := rfl

/-- Unfolding lemma for the archimedean weight multiset of `rankThreeConjugateConstituent`. -/
@[scoped simp] theorem rankThreeConjugateConstituent_archWeights (v : NumberField.InfinitePlace ℚ) :
    rankThreeConjugateConstituent.archWeights v = {(-1 : ℤ), (0 : ℤ), (1 : ℤ)} := rfl

/-- Closed general-rank (`rank = 2`) global automorphic constituent over `ℚ` with imaginary unitary
Satake parameters `{i, -i}` and negation-symmetric Hodge–Tate weights `{-1, 1}`. -/
noncomputable def rankTwoImaginaryConstituent : AutomorphicConstituent ℚ (Multiset ℂ) where
  satake := rankTwoImaginaryAssignment
  localComponent := fun _ ↦ {Complex.I, -Complex.I}
  archWeights := fun _ ↦ {(-1 : ℤ), (1 : ℤ)}

/-- Unfolding lemma for the Satake assignment of `rankTwoImaginaryConstituent`. -/
@[scoped simp] theorem rankTwoImaginaryConstituent_satake :
    rankTwoImaginaryConstituent.satake = rankTwoImaginaryAssignment := rfl

/-- Unfolding lemma for the local finite-place component of `rankTwoImaginaryConstituent`. -/
@[scoped simp] theorem rankTwoImaginaryConstituent_localComponent (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    rankTwoImaginaryConstituent.localComponent 𝔭 = {Complex.I, -Complex.I} := rfl

/-- Unfolding lemma for the archimedean weight multiset of `rankTwoImaginaryConstituent`. -/
@[scoped simp] theorem rankTwoImaginaryConstituent_archWeights (v : NumberField.InfinitePlace ℚ) :
    rankTwoImaginaryConstituent.archWeights v = {(-1 : ℤ), (1 : ℤ)} := rfl

section PrimeConjugation

variable {E : Type*} [Field E]

/-- Action of a ring automorphism `τ : 𝓞 E ≃+* 𝓞 E` on height-one prime ideals via prime-ideal
preimage `Ideal.comap τ.toRingHom 𝔭.asIdeal`. -/
def conjPrime (τ : 𝓞 E ≃+* 𝓞 E) (𝔭 : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 E) where
  asIdeal := Ideal.comap τ.toRingHom 𝔭.asIdeal
  isPrime := Ideal.IsPrime.comap τ.toRingHom
  ne_bot := by
    intro hbot
    apply 𝔭.ne_bot
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hpre : τ.symm y ∈ Ideal.comap τ.toRingHom 𝔭.asIdeal := by
      rw [Ideal.mem_comap]
      simpa using hy
    rw [hbot, Submodule.mem_bot] at hpre
    calc
      y = τ (τ.symm y) := (τ.apply_symm_apply y).symm
      _ = τ 0 := by rw [hpre]
      _ = 0 := map_zero τ

/-- Underlying prime ideal of `conjPrime τ 𝔭`. -/
@[scoped simp] theorem asIdeal_conjPrime (τ : 𝓞 E ≃+* 𝓞 E) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (conjPrime τ 𝔭).asIdeal = Ideal.comap τ.toRingHom 𝔭.asIdeal := rfl

/-- Identity ring equivalence acts trivially on `HeightOneSpectrum (𝓞 E)`. -/
@[scoped simp] theorem conjPrime_refl (𝔭 : HeightOneSpectrum (𝓞 E)) :
    conjPrime (RingEquiv.refl (𝓞 E)) 𝔭 = 𝔭 := by
  ext x
  rfl

/-- Contravariant composition law for `conjPrime` along `RingEquiv.trans`. -/
theorem conjPrime_trans (τ₁ τ₂ : 𝓞 E ≃+* 𝓞 E) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    conjPrime (τ₁.trans τ₂) 𝔭 = conjPrime τ₁ (conjPrime τ₂ 𝔭) := by
  ext x
  rfl

/-- Applying `conjPrime τ.symm` cancels `conjPrime τ`. -/
@[scoped simp] theorem conjPrime_symm_apply (τ : 𝓞 E ≃+* 𝓞 E) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    conjPrime τ.symm (conjPrime τ 𝔭) = 𝔭 := by
  rw [← conjPrime_trans, RingEquiv.symm_trans_self, conjPrime_refl]

/-- Applying `conjPrime τ` cancels `conjPrime τ.symm`. -/
@[scoped simp] theorem conjPrime_apply_symm (τ : 𝓞 E ≃+* 𝓞 E) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    conjPrime τ (conjPrime τ.symm 𝔭) = 𝔭 := by
  rw [← conjPrime_trans, RingEquiv.self_trans_symm, conjPrime_refl]

/-- If `τ` is an involution (`∀ x, τ (τ x) = x`), then `conjPrime τ` is involutive. -/
theorem conjPrime_involutive_of_involutive (τ : 𝓞 E ≃+* 𝓞 E) (hτ : ∀ x : 𝓞 E, τ (τ x) = x)
    (𝔭 : HeightOneSpectrum (𝓞 E)) : conjPrime τ (conjPrime τ 𝔭) = 𝔭 := by
  ext x
  change τ (τ x) ∈ 𝔭.asIdeal ↔ x ∈ 𝔭.asIdeal
  rw [hτ x]

end PrimeConjugation

section ConstituentProjections

variable {E : Type*} [Field E] [NumberField E] {LocalFactor ι : Type*}

/-- Global isobaric Satake assignment `⊞_{i ∈ L} (c i).satake` attached to a constituent list. -/
noncomputable def isobaricSatakeOf
    (c : ι → AutomorphicConstituent E LocalFactor) (L : List ι) : SatakeAssignment E :=
  SatakeAssignment.isobaricSum (L.map (fun i ↦ (c i).satake))

/-- Base-case unfolding of `isobaricSatakeOf` on `[]`. -/
@[scoped simp] theorem isobaricSatakeOf_nil (c : ι → AutomorphicConstituent E LocalFactor) :
    isobaricSatakeOf c [] = SatakeAssignment.zeroRank E := rfl

/-- Inductive-step unfolding of `isobaricSatakeOf` on `i :: L`. -/
@[scoped simp] theorem isobaricSatakeOf_cons
    (c : ι → AutomorphicConstituent E LocalFactor) (i : ι) (L : List ι) :
    isobaricSatakeOf c (i :: L) = (c i).satake.isobaricAdd (isobaricSatakeOf c L) := rfl

/-- Multiset of local finite-place representation factors at `𝔭` (ramified or unramified). -/
def isobaricLocalFactors (c : ι → AutomorphicConstituent E LocalFactor) (L : List ι)
    (𝔭 : HeightOneSpectrum (𝓞 E)) : Multiset LocalFactor :=
  Multiset.ofList (L.map (fun i ↦ (c i).localComponent 𝔭))

/-- Base-case unfolding of `isobaricLocalFactors` on `[]`. -/
@[scoped simp] theorem isobaricLocalFactors_nil (c : ι → AutomorphicConstituent E LocalFactor)
    (𝔭 : HeightOneSpectrum (𝓞 E)) : isobaricLocalFactors c [] 𝔭 = 0 := rfl

/-- Inductive-step unfolding of `isobaricLocalFactors` on `i :: L`. -/
@[scoped simp] theorem isobaricLocalFactors_cons (c : ι → AutomorphicConstituent E LocalFactor)
    (i : ι) (L : List ι) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    isobaricLocalFactors c (i :: L) 𝔭 =
      (c i).localComponent 𝔭 ::ₘ isobaricLocalFactors c L 𝔭 := rfl

/-- Total archimedean Hodge–Tate integer weight multiset `∑_{i ∈ L} (c i).archWeights v` at `v`. -/
def isobaricArchWeights (c : ι → AutomorphicConstituent E LocalFactor) (L : List ι)
    (v : NumberField.InfinitePlace E) : Multiset ℤ :=
  (L.map (fun i ↦ (c i).archWeights v)).sum

/-- Base-case unfolding of `isobaricArchWeights` on `[]`. -/
@[scoped simp] theorem isobaricArchWeights_nil (c : ι → AutomorphicConstituent E LocalFactor)
    (v : NumberField.InfinitePlace E) : isobaricArchWeights c [] v = 0 := rfl

/-- Inductive-step unfolding of `isobaricArchWeights` on `i :: L`. -/
@[scoped simp] theorem isobaricArchWeights_cons (c : ι → AutomorphicConstituent E LocalFactor)
    (i : ι) (L : List ι) (v : NumberField.InfinitePlace E) :
    isobaricArchWeights c (i :: L) v = (c i).archWeights v + isobaricArchWeights c L v := rfl

/-- Permutation invariance of the Satake parameter multiset of `isobaricSatakeOf` at every `𝔭`. -/
theorem satakeMultiset_isobaricSatakeOf_eq_of_perm
    (c : ι → AutomorphicConstituent E LocalFactor) {L₁ L₂ : List ι} (hp : L₁.Perm L₂)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (isobaricSatakeOf c L₁).satakeMultiset 𝔭 = (isobaricSatakeOf c L₂).satakeMultiset 𝔭 :=
  satakeMultiset_isobaricSum_eq_of_perm (hp.map (fun i ↦ (c i).satake)) 𝔭

/-- Permutation invariance of all Adams power-sum Satake traces of `isobaricSatakeOf`. -/
theorem powerTrace_isobaricSatakeOf_eq_of_perm
    (c : ι → AutomorphicConstituent E LocalFactor) {L₁ L₂ : List ι} (hp : L₁.Perm L₂)
    (k : ℕ) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (isobaricSatakeOf c L₁).powerTrace k 𝔭 = (isobaricSatakeOf c L₂).powerTrace k 𝔭 :=
  powerTrace_isobaricSum_eq_of_perm (hp.map (fun i ↦ (c i).satake)) k 𝔭

/-- Permutation invariance of the first-power Satake trace of `isobaricSatakeOf`. -/
theorem satakeTrace_isobaricSatakeOf_eq_of_perm
    (c : ι → AutomorphicConstituent E LocalFactor) {L₁ L₂ : List ι} (hp : L₁.Perm L₂)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (isobaricSatakeOf c L₁).satakeTrace 𝔭 = (isobaricSatakeOf c L₂).satakeTrace 𝔭 := by
  rw [satakeTrace_eq_powerTrace_one, satakeTrace_eq_powerTrace_one]
  exact powerTrace_isobaricSatakeOf_eq_of_perm c hp 1 𝔭

/-- Permutation invariance of `isobaricLocalFactors` at every finite prime ideal `𝔭`, including
all ramified primes. -/
theorem isobaricLocalFactors_eq_of_perm
    (c : ι → AutomorphicConstituent E LocalFactor) {L₁ L₂ : List ι} (hp : L₁.Perm L₂)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    isobaricLocalFactors c L₁ 𝔭 = isobaricLocalFactors c L₂ 𝔭 :=
  Multiset.coe_eq_coe.mpr (hp.map (fun i ↦ (c i).localComponent 𝔭))

/-- Permutation invariance of `isobaricArchWeights` at every archimedean place `v` of `E`. -/
theorem isobaricArchWeights_eq_of_perm
    (c : ι → AutomorphicConstituent E LocalFactor) {L₁ L₂ : List ι} (hp : L₁.Perm L₂)
    (v : NumberField.InfinitePlace E) :
    isobaricArchWeights c L₁ v = isobaricArchWeights c L₂ v :=
  (hp.map (fun i ↦ (c i).archWeights v)).sum_eq

/-- Unbundled `τ`-conjugate self-duality predicate on a Satake assignment `π`: the ramified prime
locus is `conjPrime τ`-stable and every unramified prime satisfies
`π.satakeMultiset (conjPrime τ 𝔭) = (π.satakeMultiset 𝔭).map star`. -/
def IsConjugateSelfDualSatake (τ : 𝓞 E ≃+* 𝓞 E) (π : SatakeAssignment E) : Prop :=
  (∀ 𝔭, 𝔭 ∈ π.ramifiedSet ↔ conjPrime τ 𝔭 ∈ π.ramifiedSet) ∧
    (∀ 𝔭, 𝔭 ∉ π.ramifiedSet →
      π.satakeMultiset (conjPrime τ 𝔭) = (π.satakeMultiset 𝔭).map star)

/-- Under `IsConjugateSelfDualSatake τ π`, every Adams power-sum trace at `conjPrime τ 𝔭` for
unramified `𝔭` equals `star (π.powerTrace k 𝔭)`. -/
theorem powerTrace_conjPrime_of_isConjugateSelfDualSatake
    {τ : 𝓞 E ≃+* 𝓞 E} {π : SatakeAssignment E} (hcsd : IsConjugateSelfDualSatake τ π) (k : ℕ)
    {𝔭 : HeightOneSpectrum (𝓞 E)} (h𝔭 : 𝔭 ∉ π.ramifiedSet) :
    π.powerTrace k (conjPrime τ 𝔭) = star (π.powerTrace k 𝔭) := by
  rw [powerTrace_eq_sum, powerTrace_eq_sum, hcsd.2 𝔭 h𝔭, Multiset.map_map]
  have hfn : ((fun x : ℂ ↦ x ^ k) ∘ (star : ℂ → ℂ)) = (star : ℂ → ℂ) ∘ (fun x : ℂ ↦ x ^ k) := by
    ext z
    exact (map_pow (starRingEnd ℂ) z k).symm
  rw [hfn, ← Multiset.map_map]
  exact (AddMonoidHom.map_multiset_sum (starAddEquiv : ℂ ≃+ ℂ).toAddMonoidHom _).symm

/-- The empty `zeroRank` Satake assignment is `τ`-conjugate self-dual for every `τ`. -/
theorem isConjugateSelfDualSatake_zeroRank (τ : 𝓞 E ≃+* 𝓞 E) :
    IsConjugateSelfDualSatake τ (SatakeAssignment.zeroRank E) := by
  refine ⟨fun 𝔭 ↦ ?_, fun 𝔭 _ ↦ ?_⟩
  · rw [ramifiedSet_zeroRank_eq]
    simp
  · rw [satakeMultiset_zeroRank_eq, satakeMultiset_zeroRank_eq, Multiset.map_zero]

/-- Closure of `IsConjugateSelfDualSatake τ` under binary isobaric direct sum `isobaricAdd`. -/
theorem IsConjugateSelfDualSatake.isobaricAdd
    {τ : 𝓞 E ≃+* 𝓞 E} {π₁ π₂ : SatakeAssignment E}
    (h₁ : IsConjugateSelfDualSatake τ π₁) (h₂ : IsConjugateSelfDualSatake τ π₂) :
    IsConjugateSelfDualSatake τ (π₁.isobaricAdd π₂) := by
  refine ⟨fun 𝔭 ↦ ?_, fun 𝔭 h𝔭 ↦ ?_⟩
  · rw [mem_ramifiedSet_isobaricAdd_iff, mem_ramifiedSet_isobaricAdd_iff, h₁.1 𝔭, h₂.1 𝔭]
  · rw [mem_ramifiedSet_isobaricAdd_iff, not_or] at h𝔭
    rw [satakeMultiset_isobaricAdd_eq, satakeMultiset_isobaricAdd_eq,
      h₁.2 𝔭 h𝔭.1, h₂.2 𝔭 h𝔭.2, Multiset.map_add]

/-- Closure of `IsConjugateSelfDualSatake τ` under arbitrary finite `isobaricSum`. -/
theorem IsConjugateSelfDualSatake.isobaricSum
    {τ : 𝓞 E ≃+* 𝓞 E} {L : List (SatakeAssignment E)}
    (hL : ∀ π ∈ L, IsConjugateSelfDualSatake τ π) :
    IsConjugateSelfDualSatake τ (SatakeAssignment.isobaricSum L) := by
  induction L with
  | nil =>
    rw [isobaricSum_nil_eq]
    exact isConjugateSelfDualSatake_zeroRank τ
  | cons π tl ih =>
    rw [isobaricSum_cons_eq]
    exact (hL π List.mem_cons_self).isobaricAdd
      (ih fun π' hπ' ↦ hL π' (List.mem_cons_of_mem π hπ'))

/-- Closure of `IsConjugateSelfDualSatake τ` under unitary dual conjugation `dualConjugate`. -/
theorem IsConjugateSelfDualSatake.dualConjugate
    {τ : 𝓞 E ≃+* 𝓞 E} {π : SatakeAssignment E} (h : IsConjugateSelfDualSatake τ π) :
    IsConjugateSelfDualSatake τ π.dualConjugate := by
  refine ⟨fun 𝔭 ↦ ?_, fun 𝔭 h𝔭 ↦ ?_⟩
  · rw [ramifiedSet_dualConjugate_eq]
    exact h.1 𝔭
  · rw [ramifiedSet_dualConjugate_eq] at h𝔭
    rw [satakeMultiset_dualConjugate_eq, satakeMultiset_dualConjugate_eq, h.2 𝔭 h𝔭]

/-- Isobaric projection `isobaricSatakeOf` preserves `IsConjugateSelfDualSatake τ`. -/
theorem isConjugateSelfDualSatake_isobaricSatakeOf
    {τ : 𝓞 E ≃+* 𝓞 E} (c : ι → AutomorphicConstituent E LocalFactor) {L : List ι}
    (hL : ∀ i ∈ L, IsConjugateSelfDualSatake τ (c i).satake) :
    IsConjugateSelfDualSatake τ (isobaricSatakeOf c L) := by
  apply IsConjugateSelfDualSatake.isobaricSum
  intro π hπ
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hπ
  exact hL i hi

/-- Unbundled Clozel regular algebraicity predicate on a global automorphic constituent: well-formed
Satake assignment together with `rank`-many pairwise distinct integer Hodge–Tate weights at every
archimedean place. -/
def IsRegularAlgebraicConstituent (a : AutomorphicConstituent E LocalFactor) : Prop :=
  IsWellFormedSatake a.satake ∧
    ∀ v : NumberField.InfinitePlace E,
      (a.archWeights v).card = a.satake.rank ∧ (a.archWeights v).Nodup

/-- Unbundled archimedean weight self-duality predicate requiring negation stability
`(a.archWeights v).map Neg.neg = a.archWeights v` at every infinite place `v`. -/
def HasSymmetricArchWeights (a : AutomorphicConstituent E LocalFactor) : Prop :=
  ∀ v : NumberField.InfinitePlace E, (a.archWeights v).map Neg.neg = a.archWeights v

end ConstituentProjections

/-! ### Section 2: Newton–Girard Power-Sum Reconstruction of Satake Multisets & Euler Factors -/

/-- Reciprocal Euler polynomial `∏_{α ∈ M} (1 - α X)` of a complex eigenvalue multiset `M`. -/
noncomputable def multisetEulerPoly (M : Multiset ℂ) : Polynomial ℂ :=
  (M.map (fun α ↦ 1 - C α * X)).prod

/-- Base-case unfolding of `multisetEulerPoly` on `0`. -/
@[scoped simp] theorem multisetEulerPoly_zero : multisetEulerPoly 0 = 1 := rfl

/-- Inductive-step unfolding of `multisetEulerPoly` on `α ::ₘ M`. -/
@[scoped simp] theorem multisetEulerPoly_cons (α : ℂ) (M : Multiset ℂ) :
    multisetEulerPoly (α ::ₘ M) = (1 - C α * X) * multisetEulerPoly M := by
  unfold multisetEulerPoly
  rw [Multiset.map_cons, Multiset.prod_cons]

/-- Every reciprocal Euler polynomial `multisetEulerPoly M` has constant coefficient `1`. -/
theorem coeff_zero_multisetEulerPoly (M : Multiset ℂ) : (multisetEulerPoly M).coeff 0 = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp [multisetEulerPoly_zero]
  | cons α M ih =>
    have hc : ((1 : Polynomial ℂ) - C α * X).coeff 0 = 1 := by simp
    rw [multisetEulerPoly_cons, mul_coeff_zero, hc, one_mul, ih]

/-- Every reciprocal Euler polynomial `multisetEulerPoly M` is nonzero in `ℂ[X]`. -/
theorem multisetEulerPoly_ne_zero (M : Multiset ℂ) : multisetEulerPoly M ≠ 0 := by
  intro h0
  have hc := coeff_zero_multisetEulerPoly M
  rw [h0, coeff_zero] at hc
  exact zero_ne_one hc

/-- For `m > M.card`, the `m`-th coefficient of `multisetEulerPoly M` vanishes. -/
theorem coeff_multisetEulerPoly_eq_zero_of_lt (M : Multiset ℂ) {m : ℕ} (hm : M.card < m) :
    (multisetEulerPoly M).coeff m = 0 := by
  induction M using Multiset.induction_on generalizing m with
  | empty =>
    rw [Multiset.card_zero] at hm
    rw [multisetEulerPoly_zero, coeff_one]
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hm.ne
  | cons α M ih =>
    rw [Multiset.card_cons] at hm
    cases m with
    | zero => exact (Nat.not_lt_zero _ hm).elim
    | succ m' =>
      have hm' : M.card < m' := Nat.lt_of_succ_lt_succ hm
      have hshift : (C α * X * multisetEulerPoly M).coeff (m' + 1) =
          α * (multisetEulerPoly M).coeff m' := by
        rw [mul_assoc, mul_comm X, ← mul_assoc, coeff_mul_X, coeff_C_mul]
      rw [multisetEulerPoly_cons, sub_mul, one_mul, coeff_sub,
        ih (Nat.lt_succ_of_lt hm'), hshift, ih hm', mul_zero, sub_zero]

/-- Monic characteristic polynomial `∏_{α ∈ M} (X - α)` of a complex eigenvalue multiset `M`. -/
noncomputable def multisetCharPoly (M : Multiset ℂ) : Polynomial ℂ :=
  (M.map (fun α ↦ X - C α)).prod

/-- Base-case unfolding of `multisetCharPoly` on `0`. -/
@[scoped simp] theorem multisetCharPoly_zero : multisetCharPoly 0 = 1 := rfl

/-- Inductive-step unfolding of `multisetCharPoly` on `α ::ₘ M`. -/
@[scoped simp] theorem multisetCharPoly_cons (α : ℂ) (M : Multiset ℂ) :
    multisetCharPoly (α ::ₘ M) = (X - C α) * multisetCharPoly M := by
  unfold multisetCharPoly
  rw [Multiset.map_cons, Multiset.prod_cons]

/-- The `k`-th Newton power sum `∑_{α ∈ M} α ^ k` of a complex multiset `M`. -/
noncomputable def multisetPowerSum (M : Multiset ℂ) (k : ℕ) : ℂ :=
  (M.map (· ^ k)).sum

/-- Base-case unfolding of `multisetPowerSum` on `0`. -/
@[scoped simp] theorem multisetPowerSum_zero (k : ℕ) : multisetPowerSum 0 k = 0 := rfl

/-- Inductive-step unfolding of `multisetPowerSum` on `α ::ₘ M`. -/
@[scoped simp] theorem multisetPowerSum_cons (α : ℂ) (M : Multiset ℂ) (k : ℕ) :
    multisetPowerSum (α ::ₘ M) k = α ^ k + multisetPowerSum M k := by
  unfold multisetPowerSum
  rw [Multiset.map_cons, Multiset.sum_cons]

private lemma single_factor_geom_sub (α : ℂ) (N : ℕ) :
    (1 - C α * X) * (∑ k ∈ Finset.Icc 1 N, C (α ^ k) * X ^ k) - C α * X =
      -(C (α ^ (N + 1)) * X ^ (N + 1)) := by
  induction N with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [hempty, Finset.sum_empty, mul_zero, zero_sub, zero_add, pow_one, pow_one]
  | succ N ih =>
    have hinsert : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by
      simp only [Finset.mem_Icc]
      omega
    rw [hinsert, Finset.sum_insert hnotmem, mul_add]
    calc
      (1 - C α * X) * (C (α ^ (N + 1)) * X ^ (N + 1)) +
            (1 - C α * X) * (∑ k ∈ Finset.Icc 1 N, C (α ^ k) * X ^ k) - C α * X
          = (1 - C α * X) * (C (α ^ (N + 1)) * X ^ (N + 1)) +
              ((1 - C α * X) * (∑ k ∈ Finset.Icc 1 N, C (α ^ k) * X ^ k) - C α * X) := by ring
      _ = (1 - C α * X) * (C (α ^ (N + 1)) * X ^ (N + 1)) - C (α ^ (N + 1)) * X ^ (N + 1) := by
            rw [ih, ← sub_eq_add_neg]
      _ = -(C α * C (α ^ (N + 1)) * X ^ (N + 2)) := by ring
      _ = -(C (α ^ (N + 2)) * X ^ (N + 2)) := by rw [← map_mul, ← pow_succ']

/-- **Newton–Girard polynomial congruence identity**: for any multiset `M : Multiset ℂ`, cutoff
`N : ℕ`, and degree `m ≤ N`, the `m`-th coefficient of
`multisetEulerPoly M * ∑_{k=1}^N p_k(M) X^k` matches `-X * derivative (multisetEulerPoly M)`. -/
theorem newton_girard_coeff_congr (M : Multiset ℂ) (N : ℕ) {m : ℕ} (hm : m ≤ N) :
    (multisetEulerPoly M *
        (∑ k ∈ Finset.Icc 1 N, C (multisetPowerSum M k) * X ^ k)).coeff m =
      (-X * derivative (multisetEulerPoly M)).coeff m := by
  rw [← sub_eq_zero, ← coeff_sub]
  induction M using Multiset.induction_on generalizing m with
  | empty => simp [multisetEulerPoly_zero, multisetPowerSum_zero]
  | cons α M ih =>
    set E := multisetEulerPoly M
    set P := ∑ k ∈ Finset.Icc 1 N, C (multisetPowerSum M k) * X ^ k
    set A := ∑ k ∈ Finset.Icc 1 N, C (α ^ k) * X ^ k
    have hsum :
        (∑ k ∈ Finset.Icc 1 N, C (multisetPowerSum (α ::ₘ M) k) * X ^ k) = A + P := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [multisetPowerSum_cons, map_add, add_mul]
    have hder : derivative (multisetEulerPoly (α ::ₘ M)) =
        -C α * E + (1 - C α * X) * derivative E := by
      rw [multisetEulerPoly_cons, derivative_mul, derivative_sub, derivative_one,
        derivative_C_mul_X, zero_sub]
    have hsplit :
        multisetEulerPoly (α ::ₘ M) *
            (∑ k ∈ Finset.Icc 1 N, C (multisetPowerSum (α ::ₘ M) k) * X ^ k) -
          (-X * derivative (multisetEulerPoly (α ::ₘ M))) =
          E * ((1 - C α * X) * A - C α * X) +
            (1 - C α * X) * (E * P - (-X * derivative E)) := by
      rw [hder, multisetEulerPoly_cons, hsum]
      ring
    have htail : ((E * C (α ^ (N + 1))) * X ^ (N + 1)).coeff m = 0 := by
      rw [coeff_mul_X_pow']
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)
    rw [hsplit, single_factor_geom_sub, mul_neg, ← mul_assoc E, coeff_add, coeff_neg, htail,
      neg_zero, zero_add]
    set D := E * P - (-X * derivative E)
    cases m with
    | zero =>
      have hc0 : ((1 : Polynomial ℂ) - C α * X).coeff 0 = 1 := by simp
      rw [mul_coeff_zero, hc0, one_mul]
      exact ih hm
    | succ m' =>
      have hshift : (C α * X * D).coeff (m' + 1) = α * D.coeff m' := by
        rw [mul_assoc, mul_comm X, ← mul_assoc, coeff_mul_X, coeff_C_mul]
      rw [sub_mul, one_mul, coeff_sub, ih hm, hshift, ih (Nat.le_of_succ_le hm), mul_zero, sub_zero]

/-- Specialization of `newton_girard_coeff_congr` to `N = M.card`, expressing `-(m : ℂ) * e_m` in
terms of lower coefficients and the first `M.card` Newton power sums (`1 ≤ m ≤ M.card`). -/
theorem newton_girard_eulerPoly_coeff_eq (M : Multiset ℂ) {m : ℕ}
    (hm₁ : 1 ≤ m) (hm₂ : m ≤ M.card) :
    (multisetEulerPoly M *
        (∑ k ∈ Finset.Icc 1 M.card, C (multisetPowerSum M k) * X ^ k)).coeff m =
      -(m : ℂ) * (multisetEulerPoly M).coeff m := by
  rw [newton_girard_coeff_congr M M.card hm₂]
  have hm0 : m ≠ 0 := by omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  rw [neg_mul, coeff_neg, mul_comm X, coeff_mul_X, coeff_derivative]
  push_cast
  ring

/-- **Newton–Girard Euler polynomial reconstruction**: if `M₁, M₂ : Multiset ℂ` have equal
cardinality `n = M₁.card` and equal power sums `multisetPowerSum M₁ k = multisetPowerSum M₂ k` for
all `1 ≤ k ≤ n`, then `multisetEulerPoly M₁ = multisetEulerPoly M₂`. -/
theorem multisetEulerPoly_eq_of_powerSum_eq {M₁ M₂ : Multiset ℂ}
    (hcard : M₁.card = M₂.card)
    (hpow : ∀ k ∈ Finset.Icc 1 M₁.card, multisetPowerSum M₁ k = multisetPowerSum M₂ k) :
    multisetEulerPoly M₁ = multisetEulerPoly M₂ := by
  set n := M₁.card
  set P := ∑ k ∈ Finset.Icc 1 n, C (multisetPowerSum M₁ k) * X ^ k
  have hP₂ : (∑ k ∈ Finset.Icc 1 M₂.card, C (multisetPowerSum M₂ k) * X ^ k) = P := by
    rw [← hcard]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hpow k hk]
  have hP0 : P.coeff 0 = 0 := by
    refine Finset.sum_induction _ (fun q : Polynomial ℂ ↦ q.coeff 0 = 0)
      (fun a b ha hb ↦ by rw [coeff_add, ha, hb, add_zero]) (coeff_zero 0) fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [coeff_C_mul_X_pow]
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)
  have hle : ∀ m : ℕ, m ≤ n → (multisetEulerPoly M₁).coeff m = (multisetEulerPoly M₂).coeff m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero => rw [coeff_zero_multisetEulerPoly, coeff_zero_multisetEulerPoly]
      | succ m' =>
        have hm₁ : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
        have hn₁ := newton_girard_eulerPoly_coeff_eq M₁ hm₁ hm
        have hn₂ := newton_girard_eulerPoly_coeff_eq M₂ hm₁ (hcard ▸ hm)
        rw [hP₂] at hn₂
        have hconv : (multisetEulerPoly M₁ * P).coeff (m' + 1) =
            (multisetEulerPoly M₂ * P).coeff (m' + 1) := by
          rw [coeff_mul, coeff_mul]
          refine Finset.sum_congr rfl fun ab hab ↦ ?_
          have hab_sum : ab.1 + ab.2 = m' + 1 := Finset.mem_antidiagonal.mp hab
          cases h₂ : ab.2 with
          | zero => rw [hP0, mul_zero, mul_zero]
          | succ b' =>
            have hlt : ab.1 < m' + 1 := by omega
            have hle_n : ab.1 ≤ n := by omega
            rw [ih ab.1 hlt hle_n]
        rw [hconv, hn₂] at hn₁
        have hne : -((m' + 1 : ℕ) : ℂ) ≠ 0 :=
          neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m'))
        exact mul_left_cancel₀ hne hn₁.symm
  ext m
  by_cases hm : m ≤ n
  · exact hle m hm
  · have hgt₁ : M₁.card < m := Nat.lt_of_not_ge hm
    rw [coeff_multisetEulerPoly_eq_zero_of_lt M₁ hgt₁,
      coeff_multisetEulerPoly_eq_zero_of_lt M₂ (hcard ▸ hgt₁)]

/-- The root multiset of `multisetEulerPoly M` over `ℂ` equals the multiset of reciprocals of the
nonzero elements of `M`. -/
theorem roots_multisetEulerPoly (M : Multiset ℂ) :
    (multisetEulerPoly M).roots = (M.filter (· ≠ 0)).map (·⁻¹) := by
  induction M using Multiset.induction_on with
  | empty => simp [multisetEulerPoly_zero]
  | cons α M ih =>
    by_cases hα : α = 0
    · subst hα
      simp [multisetEulerPoly_cons, ih]
    · have hfac : (1 : Polynomial ℂ) - C α * X = C (-α) * (X - C α⁻¹) := by
        rw [mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hα]
        simp only [map_neg, map_one]
        ring
      have hlin_ne : (1 : Polynomial ℂ) - C α * X ≠ 0 := by
        rw [hfac]
        exact mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr hα)) (X_sub_C_ne_zero α⁻¹)
      have hprod_ne : ((1 : Polynomial ℂ) - C α * X) * multisetEulerPoly M ≠ 0 :=
        mul_ne_zero hlin_ne (multisetEulerPoly_ne_zero M)
      rw [multisetEulerPoly_cons, roots_mul hprod_ne, hfac,
        roots_C_mul _ (neg_ne_zero.mpr hα), roots_X_sub_C, ih,
        Multiset.filter_cons_of_pos M hα, Multiset.map_cons, Multiset.singleton_add]

private lemma filter_not_ne_zero_eq_replicate (M : Multiset ℂ) :
    M.filter (fun z : ℂ ↦ ¬ z ≠ 0) =
      Multiset.replicate (M.filter (fun z : ℂ ↦ ¬ z ≠ 0)).card 0 := by
  rw [Multiset.eq_replicate]
  exact ⟨rfl, fun z hz ↦ not_not.mp (Multiset.mem_filter.mp hz).2⟩

/-- **Unconditional Euler-polynomial multiset injectivity at fixed cardinality**: if
`M₁.card = M₂.card` and `multisetEulerPoly M₁ = multisetEulerPoly M₂`, then `M₁ = M₂` even when
`0` belongs to `M₁` or `M₂`. -/
theorem multiset_eq_of_multisetEulerPoly_eq_of_card_eq {M₁ M₂ : Multiset ℂ}
    (hcard : M₁.card = M₂.card) (hE : multisetEulerPoly M₁ = multisetEulerPoly M₂) :
    M₁ = M₂ := by
  have hnz : M₁.filter (· ≠ 0) = M₂.filter (· ≠ 0) := by
    have hroots : ((multisetEulerPoly M₁).roots).map (·⁻¹) =
        ((multisetEulerPoly M₂).roots).map (·⁻¹) := by rw [hE]
    rw [roots_multisetEulerPoly, roots_multisetEulerPoly, Multiset.map_map, Multiset.map_map]
      at hroots
    have hinv : ((fun z : ℂ ↦ z⁻¹) ∘ (fun z : ℂ ↦ z⁻¹)) = id := by
      ext z
      exact inv_inv z
    simpa [hinv] using hroots
  have hsplit₁ := (Multiset.filter_add_not (· ≠ (0 : ℂ)) M₁).symm
  have hsplit₂ := (Multiset.filter_add_not (· ≠ (0 : ℂ)) M₂).symm
  have hcard_z :
      (M₁.filter (fun z : ℂ ↦ ¬ z ≠ 0)).card = (M₂.filter (fun z : ℂ ↦ ¬ z ≠ 0)).card := by
    have hc₁ := congrArg Multiset.card hsplit₁
    have hc₂ := congrArg Multiset.card hsplit₂
    rw [Multiset.card_add] at hc₁ hc₂
    rw [hnz] at hc₁
    omega
  have hz_eq : M₁.filter (fun z : ℂ ↦ ¬ z ≠ 0) = M₂.filter (fun z : ℂ ↦ ¬ z ≠ 0) :=
    (filter_not_ne_zero_eq_replicate M₁).trans
      ((congrArg (Multiset.replicate · 0) hcard_z).trans
        (filter_not_ne_zero_eq_replicate M₂).symm)
  rw [hsplit₁, hnz, hz_eq, ← hsplit₂]

/-- **Unconditional Newton–Girard multiset uniqueness over `ℂ`**: two complex multisets `M₁, M₂` of
equal cardinality `n` with identical power sums `p_1, ..., p_n` are equal (even if `0 ∈ Mᵢ`). -/
theorem multiset_eq_of_powerSum_eq {M₁ M₂ : Multiset ℂ}
    (hcard : M₁.card = M₂.card)
    (hpow : ∀ k ∈ Finset.Icc 1 M₁.card, multisetPowerSum M₁ k = multisetPowerSum M₂ k) :
    M₁ = M₂ :=
  multiset_eq_of_multisetEulerPoly_eq_of_card_eq hcard
    (multisetEulerPoly_eq_of_powerSum_eq hcard hpow)

/-- **Newton–Girard characteristic-polynomial reconstruction over `ℂ`**: equal cardinality `n` and
equal power sums `p_1, ..., p_n` imply `multisetCharPoly M₁ = multisetCharPoly M₂`. -/
theorem multisetCharPoly_eq_of_powerSum_eq {M₁ M₂ : Multiset ℂ}
    (hcard : M₁.card = M₂.card)
    (hpow : ∀ k ∈ Finset.Icc 1 M₁.card, multisetPowerSum M₁ k = multisetPowerSum M₂ k) :
    multisetCharPoly M₁ = multisetCharPoly M₂ := by
  rw [multiset_eq_of_powerSum_eq hcard hpow]

section SatakeNewtonGirard

variable {E : Type*} [Field E] [NumberField E]

/-- Specialization of Newton–Girard reconstruction to `SatakeAssignment`: equal Satake multiset
cardinality `n` at `𝔭` and equal Adams power traces for `1 ≤ k ≤ n` imply
`π₁.satakeMultiset 𝔭 = π₂.satakeMultiset 𝔭`. -/
theorem satakeMultiset_eq_of_powerTrace_eq {π₁ π₂ : SatakeAssignment E}
    {𝔭 : HeightOneSpectrum (𝓞 E)}
    (hcard : (π₁.satakeMultiset 𝔭).card = (π₂.satakeMultiset 𝔭).card)
    (hpow : ∀ k ∈ Finset.Icc 1 (π₁.satakeMultiset 𝔭).card,
      π₁.powerTrace k 𝔭 = π₂.powerTrace k 𝔭) :
    π₁.satakeMultiset 𝔭 = π₂.satakeMultiset 𝔭 :=
  multiset_eq_of_powerSum_eq hcard hpow

/-- Equal Satake multiset cardinality `n` at `𝔭` and equal Adams power traces for `1 ≤ k ≤ n`
determine the local reciprocal Euler polynomial `π₁.eulerPoly 𝔭 = π₂.eulerPoly 𝔭`. -/
theorem eulerPoly_eq_of_powerTrace_eq {π₁ π₂ : SatakeAssignment E} {𝔭 : HeightOneSpectrum (𝓞 E)}
    (hcard : (π₁.satakeMultiset 𝔭).card = (π₂.satakeMultiset 𝔭).card)
    (hpow : ∀ k ∈ Finset.Icc 1 (π₁.satakeMultiset 𝔭).card,
      π₁.powerTrace k 𝔭 = π₂.powerTrace k 𝔭) :
    π₁.eulerPoly 𝔭 = π₂.eulerPoly 𝔭 := by
  rw [eulerPoly_eq_prod, eulerPoly_eq_prod, satakeMultiset_eq_of_powerTrace_eq hcard hpow]

/-- Equal Satake multiset cardinality `n` at `𝔭` and equal Adams power traces for `1 ≤ k ≤ n`
determine the local Frobenius–Satake characteristic polynomial `π₁.charPoly 𝔭 = π₂.charPoly 𝔭`. -/
theorem charPoly_eq_of_powerTrace_eq {π₁ π₂ : SatakeAssignment E} {𝔭 : HeightOneSpectrum (𝓞 E)}
    (hcard : (π₁.satakeMultiset 𝔭).card = (π₂.satakeMultiset 𝔭).card)
    (hpow : ∀ k ∈ Finset.Icc 1 (π₁.satakeMultiset 𝔭).card,
      π₁.powerTrace k 𝔭 = π₂.powerTrace k 𝔭) :
    π₁.charPoly 𝔭 = π₂.charPoly 𝔭 := by
  rw [charPoly_eq_prod, charPoly_eq_prod, satakeMultiset_eq_of_powerTrace_eq hcard hpow]

/-- For well-formed `SatakeAssignment`s of equal rank `n`, equality of `powerTrace k 𝔭` for
`1 ≤ k ≤ n` at a common unramified prime `𝔭` forces `π₁.satakeMultiset 𝔭 = π₂.satakeMultiset 𝔭`. -/
theorem satakeMultiset_eq_of_wellFormed_powerTrace_eq {π₁ π₂ : SatakeAssignment E}
    {𝔭 : HeightOneSpectrum (𝓞 E)}
    (hw₁ : IsWellFormedSatake π₁) (hw₂ : IsWellFormedSatake π₂) (hrank : π₁.rank = π₂.rank)
    (h𝔭₁ : 𝔭 ∉ π₁.ramifiedSet) (h𝔭₂ : 𝔭 ∉ π₂.ramifiedSet)
    (hpow : ∀ k ∈ Finset.Icc 1 π₁.rank, π₁.powerTrace k 𝔭 = π₂.powerTrace k 𝔭) :
    π₁.satakeMultiset 𝔭 = π₂.satakeMultiset 𝔭 := by
  rw [isWellFormedSatake_iff] at hw₁ hw₂
  have hc₁ := hw₁.2.1 𝔭 h𝔭₁
  have hc₂ := hw₂.2.1 𝔭 h𝔭₂
  apply satakeMultiset_eq_of_powerTrace_eq (hc₁.trans (hrank.trans hc₂.symm))
  rwa [hc₁]

end SatakeNewtonGirard

/-! ### Section 3: Chebotarev Frobenius Surjectivity & Galois–Isobaric Rigidity -/

section MatrixClassFunctions

variable {G : Type*} [Group G]

/-- Conjugation invariance of matrix traces along `ρ : G →* Matrix (Fin n) (Fin n) ℂ`. -/
theorem trace_map_eq_of_isConj {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ) {g₁ g₂ : G}
    (h : IsConj g₁ g₂) : (ρ g₁).trace = (ρ g₂).trace := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp h
  rw [map_mul, map_mul, mul_assoc, Matrix.trace_mul_comm (ρ u),
    mul_assoc (ρ g₁) (ρ u⁻¹) (ρ u), ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- Conjugation invariance of matrix characteristic polynomials along `ρ`. -/
theorem charpoly_map_eq_of_isConj {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ) {g₁ g₂ : G}
    (h : IsConj g₁ g₂) : (ρ g₁).charpoly = (ρ g₂).charpoly := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp h
  rw [map_mul, map_mul, mul_assoc, Matrix.charpoly_mul_comm (ρ u),
    mul_assoc (ρ g₁) (ρ u⁻¹) (ρ u), ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- Class-function trace `ConjClasses G → ℂ` induced by `ρ : G →* Matrix (Fin n) (Fin n) ℂ`. -/
def galoisClassTrace {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (C : ConjClasses G) : ℂ :=
  Quotient.liftOn' C (fun g ↦ (ρ g).trace) (fun _ _ h ↦ trace_map_eq_of_isConj ρ h)

/-- Evaluation of `galoisClassTrace` on `ConjClasses.mk g`. -/
@[scoped simp] theorem galoisClassTrace_mk {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (g : G) :
    galoisClassTrace ρ (ConjClasses.mk g) = (ρ g).trace := rfl

/-- Class-function characteristic polynomial `ConjClasses G → Polynomial ℂ` induced by `ρ`. -/
noncomputable def galoisClassCharpoly {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (C : ConjClasses G) : Polynomial ℂ :=
  Quotient.liftOn' C (fun g ↦ (ρ g).charpoly) (fun _ _ h ↦ charpoly_map_eq_of_isConj ρ h)

/-- Evaluation of `galoisClassCharpoly` on `ConjClasses.mk g`. -/
@[scoped simp] theorem galoisClassCharpoly_mk {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (g : G) :
    galoisClassCharpoly ρ (ConjClasses.mk g) = (ρ g).charpoly := rfl

/-- Adams `k`-th power map on conjugacy classes sending `⟦g⟧ ↦ ⟦g ^ k⟧`. -/
def conjClassPow (k : ℕ) (C : ConjClasses G) : ConjClasses G :=
  Quotient.liftOn' C (fun g ↦ ConjClasses.mk (g ^ k)) fun g₁ _ h ↦ by
    obtain ⟨u, rfl⟩ := isConj_iff.mp h
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr
      (isConj_iff.mpr ⟨u, map_pow (MulAut.conj u) g₁ k⟩)

/-- Evaluation of `conjClassPow` on `ConjClasses.mk g`. -/
@[scoped simp] theorem conjClassPow_mk (k : ℕ) (g : G) :
    conjClassPow k (ConjClasses.mk g) = ConjClasses.mk (g ^ k) := rfl

/-- First power of any conjugacy class is itself. -/
@[scoped simp] theorem conjClassPow_one (C : ConjClasses G) : conjClassPow 1 C = C := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
  rw [conjClassPow_mk, pow_one]

/-- Pointwise trace equality of two complex matrix representations `ρ₁, ρ₂` of `G` forces `n₁ = n₂`
by evaluating at `1 : G`. -/
theorem rank_eq_of_forall_trace_eq {n₁ n₂ : ℕ}
    {ρ₁ : G →* Matrix (Fin n₁) (Fin n₁) ℂ} {ρ₂ : G →* Matrix (Fin n₂) (Fin n₂) ℂ}
    (htr : ∀ g : G, (ρ₁ g).trace = (ρ₂ g).trace) : n₁ = n₂ := by
  have h1 := htr 1
  rw [map_one, map_one, Matrix.trace_one, Matrix.trace_one, Fintype.card_fin, Fintype.card_fin]
    at h1
  exact Nat.cast_injective h1

/-- Two `GL (Fin n) ℂ`-conjugate group representations have identical traces everywhere on `G`. -/
theorem trace_eq_of_gl_conj {n : ℕ} {ρ₁ ρ₂ : G →* Matrix (Fin n) (Fin n) ℂ}
    (hconj : ∃ P : Matrix.GeneralLinearGroup (Fin n) ℂ, ∀ g : G, ρ₂ g = P.val * ρ₁ g * P.inv) :
    ∀ g : G, (ρ₁ g).trace = (ρ₂ g).trace := by
  obtain ⟨P, hP⟩ := hconj
  have hinv : P.inv * P.val = 1 := Units.inv_mul P
  intro g
  rw [hP g, mul_assoc, Matrix.trace_mul_comm P.val (ρ₁ g * P.inv),
    mul_assoc (ρ₁ g) P.inv P.val, hinv, mul_one]

end MatrixClassFunctions

/-- The union of two prime-ideal sets of Dirichlet density zero has Dirichlet density zero. -/
theorem hasDirichletDensity_zero_union
    {E : Type*} [Field E] [NumberField E] {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))}
    (h₁ : NumberField.Set.HasDirichletDensity S₁ 0)
    (h₂ : NumberField.Set.HasDirichletDensity S₂ 0) :
    NumberField.Set.HasDirichletDensity (S₁ ∪ S₂) 0 := by
  have hunion := h₁.union (h₂.zero_of_subset Set.sdiff_subset) Set.disjoint_sdiff_right
  rw [add_zero, Set.union_sdiff_self] at hunion
  exact hunion

section GaloisIsobaricRigidity

variable {E L : Type*} [Field E] [NumberField E] [Field L] [NumberField L]
  [Algebra E L] [IsGalois E L]

/-- **Chebotarev hitting outside Dirichlet-density-zero sets**: for every finite Galois extension
`L / E`, every conjugacy class `C : ConjClasses (L ≃ₐ[E] L)`, and every prime set `S` of Dirichlet
density zero, `(frobeniusPrimeSet E L C \ S)` is infinite. -/
theorem infinite_frobeniusPrimeSet_diff_of_hasDirichletDensity_zero
    (C : ConjClasses (L ≃ₐ[E] L)) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : NumberField.Set.HasDirichletDensity S 0) :
    (NumberField.Chebotarev.frobeniusPrimeSet E L C \ S).Infinite := by
  intro hfin
  have hunion_zero :=
    hasDirichletDensity_zero_union (NumberField.Set.hasDirichletDensity_of_finite hfin) hS
  have hfrob_zero := hunion_zero.zero_of_subset (Set.subset_sdiff_union _ _)
  have hC := NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet E L C
  exact C.card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (hC.unique hfrob_zero)

/-- Every Frobenius conjugacy class in `Gal(L/E)` is realized by at least one unramified prime
outside any exceptional set `S` of Dirichlet density zero. -/
theorem nonempty_frobeniusPrimeSet_diff_of_hasDirichletDensity_zero
    (C : ConjClasses (L ≃ₐ[E] L)) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : NumberField.Set.HasDirichletDensity S 0) :
    (NumberField.Chebotarev.frobeniusPrimeSet E L C \ S).Nonempty :=
  (infinite_frobeniusPrimeSet_diff_of_hasDirichletDensity_zero C hS).nonempty

/-- Chebotarev infinitude outside any prime set `S` of natural density zero. -/
theorem infinite_frobeniusPrimeSet_diff_of_hasNaturalDensity_zero
    (C : ConjClasses (L ≃ₐ[E] L)) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : NumberField.Set.HasNaturalDensity S 0) :
    (NumberField.Chebotarev.frobeniusPrimeSet E L C \ S).Infinite :=
  infinite_frobeniusPrimeSet_diff_of_hasDirichletDensity_zero C
    (NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hS)

/-- Chebotarev nonemptiness outside any prime set `S` of natural density zero. -/
theorem nonempty_frobeniusPrimeSet_diff_of_hasNaturalDensity_zero
    (C : ConjClasses (L ≃ₐ[E] L)) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : NumberField.Set.HasNaturalDensity S 0) :
    (NumberField.Chebotarev.frobeniusPrimeSet E L C \ S).Nonempty :=
  (infinite_frobeniusPrimeSet_diff_of_hasNaturalDensity_zero C hS).nonempty

/-- Chebotarev infinitude outside any finite prime set `S`. -/
theorem infinite_frobeniusPrimeSet_diff_of_finite
    (C : ConjClasses (L ≃ₐ[E] L)) {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite) :
    (NumberField.Chebotarev.frobeniusPrimeSet E L C \ S).Infinite :=
  infinite_frobeniusPrimeSet_diff_of_hasDirichletDensity_zero C
    (NumberField.Set.hasDirichletDensity_of_finite hS)

/-- Chebotarev nonemptiness outside any finite prime set `S`. -/
theorem nonempty_frobeniusPrimeSet_diff_of_finite
    (C : ConjClasses (L ≃ₐ[E] L)) {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite) :
    (NumberField.Chebotarev.frobeniusPrimeSet E L C \ S).Nonempty :=
  (infinite_frobeniusPrimeSet_diff_of_finite C hS).nonempty

/-- Unbundled Frobenius–Satake compatibility between `ρ : (L ≃ₐ[E] L) →* Matrix (Fin n) (Fin n) ℂ`
and `π : SatakeAssignment E` away from `S`: at every prime `𝔭 ∉ S` unramified in `π` with Artin
class `C` and every `k ≥ 1`, `galoisClassTrace ρ (conjClassPow k C) = π.powerTrace k 𝔭`. -/
def IsFrobeniusSatakeCompatible {n : ℕ}
    (ρ : (L ≃ₐ[E] L) →* Matrix (Fin n) (Fin n) ℂ) (π : SatakeAssignment E)
    (S : Set (HeightOneSpectrum (𝓞 E))) : Prop :=
  ∀ 𝔭 : HeightOneSpectrum (𝓞 E), 𝔭 ∉ S → 𝔭 ∉ π.ramifiedSet →
    ∀ C : ConjClasses (L ≃ₐ[E] L),
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L C →
      ∀ k : ℕ, 1 ≤ k → galoisClassTrace ρ (conjClassPow k C) = π.powerTrace k 𝔭

/-- First-power trace specialization (`k = 1`) of `IsFrobeniusSatakeCompatible`. -/
theorem satakeTrace_eq_galoisClassTrace_of_compatible {n : ℕ}
    {ρ : (L ≃ₐ[E] L) →* Matrix (Fin n) (Fin n) ℂ}
    {π : SatakeAssignment E} {S : Set (HeightOneSpectrum (𝓞 E))}
    (hcompat : IsFrobeniusSatakeCompatible ρ π S)
    {𝔭 : HeightOneSpectrum (𝓞 E)} (hS : 𝔭 ∉ S) (hram : 𝔭 ∉ π.ramifiedSet)
    {C : ConjClasses (L ≃ₐ[E] L)}
    (hfrob : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L C) :
    galoisClassTrace ρ C = π.satakeTrace 𝔭 := by
  have h1 := hcompat 𝔭 hS hram C hfrob 1 le_rfl
  rw [conjClassPow_one, ← satakeTrace_eq_powerTrace_one] at h1
  exact h1

/-- Pointwise Galois trace equality between Frobenius-compatible representations `ρ₁, ρ₂` implies
`TraceEquivalentOutside` away from `S₁ ∪ S₂ ∪ ramifiedPrimes E L` via the Artin-fibre partition. -/
theorem traceEquivalentOutside_of_galois_trace_eq {n₁ n₂ : ℕ}
    {ρ₁ : (L ≃ₐ[E] L) →* Matrix (Fin n₁) (Fin n₁) ℂ}
    {ρ₂ : (L ≃ₐ[E] L) →* Matrix (Fin n₂) (Fin n₂) ℂ}
    {π₁ π₂ : SatakeAssignment E} {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))}
    (hc₁ : IsFrobeniusSatakeCompatible ρ₁ π₁ S₁)
    (hc₂ : IsFrobeniusSatakeCompatible ρ₂ π₂ S₂)
    (htr : ∀ g : L ≃ₐ[E] L, (ρ₁ g).trace = (ρ₂ g).trace) :
    TraceEquivalentOutside π₁ π₂
      (S₁ ∪ S₂ ∪ (NumberField.Chebotarev.ramifiedPrimes E L : Set (HeightOneSpectrum (𝓞 E)))) := by
  rw [traceEquivalentOutside_iff]
  intro 𝔭 hnotS hram₁ hram₂
  simp only [Set.mem_union, Finset.mem_coe, not_or] at hnotS
  obtain ⟨⟨hS₁, hS₂⟩, hramEL⟩ := hnotS
  obtain ⟨C, hfrob, -⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet hramEL
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
  calc
    π₁.satakeTrace 𝔭 = galoisClassTrace ρ₁ (ConjClasses.mk g) :=
      (satakeTrace_eq_galoisClassTrace_of_compatible hc₁ hS₁ hram₁ hfrob).symm
    _ = (ρ₁ g).trace := rfl
    _ = (ρ₂ g).trace := htr g
    _ = galoisClassTrace ρ₂ (ConjClasses.mk g) := rfl
    _ = π₂.satakeTrace 𝔭 := satakeTrace_eq_galoisClassTrace_of_compatible hc₂ hS₂ hram₂ hfrob

/-- By Newton–Girard reconstruction, pointwise Galois trace equality on `Gal(L/E)` upgrades
Frobenius–Satake compatibility directly to full `SatakeEquivalentOutside` whenever `π₁` and `π₂`
are well-formed of dimensions `n₁` and `n₂`. -/
theorem satakeEquivalentOutside_of_galois_trace_eq {n₁ n₂ : ℕ}
    {ρ₁ : (L ≃ₐ[E] L) →* Matrix (Fin n₁) (Fin n₁) ℂ}
    {ρ₂ : (L ≃ₐ[E] L) →* Matrix (Fin n₂) (Fin n₂) ℂ}
    {π₁ π₂ : SatakeAssignment E} {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))}
    (hw₁ : IsWellFormedSatake π₁) (hw₂ : IsWellFormedSatake π₂)
    (hr₁ : π₁.rank = n₁) (hr₂ : π₂.rank = n₂)
    (hc₁ : IsFrobeniusSatakeCompatible ρ₁ π₁ S₁)
    (hc₂ : IsFrobeniusSatakeCompatible ρ₂ π₂ S₂)
    (htr : ∀ g : L ≃ₐ[E] L, (ρ₁ g).trace = (ρ₂ g).trace) :
    SatakeEquivalentOutside π₁ π₂
      (S₁ ∪ S₂ ∪ (NumberField.Chebotarev.ramifiedPrimes E L : Set (HeightOneSpectrum (𝓞 E)))) := by
  rw [satakeEquivalentOutside_iff]
  intro 𝔭 hnotS hram₁ hram₂
  simp only [Set.mem_union, Finset.mem_coe, not_or] at hnotS
  obtain ⟨⟨hS₁, hS₂⟩, hramEL⟩ := hnotS
  obtain ⟨C, hfrob, -⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet hramEL
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
  have hn : n₁ = n₂ := rank_eq_of_forall_trace_eq htr
  apply satakeMultiset_eq_of_wellFormed_powerTrace_eq hw₁ hw₂ (hr₁.trans (hn.trans hr₂.symm))
    hram₁ hram₂
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  calc
    π₁.powerTrace k 𝔭 = galoisClassTrace ρ₁ (conjClassPow k (ConjClasses.mk g)) :=
      (hc₁ 𝔭 hS₁ hram₁ (ConjClasses.mk g) hfrob k hk1).symm
    _ = (ρ₁ (g ^ k)).trace := rfl
    _ = (ρ₂ (g ^ k)).trace := htr (g ^ k)
    _ = galoisClassTrace ρ₂ (conjClassPow k (ConjClasses.mk g)) := rfl
    _ = π₂.powerTrace k 𝔭 := hc₂ 𝔭 hS₂ hram₂ (ConjClasses.mk g) hfrob k hk1

section IsobaricGaloisPair

variable {LocalFactor ι : Type*} {n₁ n₂ : ℕ}
  {c : ι → AutomorphicConstituent E LocalFactor} {L₁ L₂ : List ι}
  {ρ₁ : (L ≃ₐ[E] L) →* Matrix (Fin n₁) (Fin n₁) ℂ}
  {ρ₂ : (L ≃ₐ[E] L) →* Matrix (Fin n₂) (Fin n₂) ℂ}
  {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))}

/-- **Forward Chebotarev–Jacquet–Shalika rigidity**: if `c` has a Jacquet–Shalika cuspidal Satake
family and `ρ₁, ρ₂` are Frobenius–Satake compatible with `isobaricSatakeOf c L₁` and
`isobaricSatakeOf c L₂` outside Dirichlet-density-zero sets `S₁, S₂`, then pointwise Galois trace
equality `∀ g, (ρ₁ g).trace = (ρ₂ g).trace` forces `L₁.Perm L₂`. -/
theorem isobaric_perm_of_galois_trace_eq
    (hfam : IsJacquetShalikaCuspidalFamily (fun i ↦ (c i).satake))
    (hS₁ : NumberField.Set.HasDirichletDensity S₁ 0)
    (hS₂ : NumberField.Set.HasDirichletDensity S₂ 0)
    (hc₁ : IsFrobeniusSatakeCompatible ρ₁ (isobaricSatakeOf c L₁) S₁)
    (hc₂ : IsFrobeniusSatakeCompatible ρ₂ (isobaricSatakeOf c L₂) S₂)
    (htr : ∀ g : L ≃ₐ[E] L, (ρ₁ g).trace = (ρ₂ g).trace) :
    L₁.Perm L₂ := by
  have hram_zero := NumberField.Set.hasDirichletDensity_of_finite
    (NumberField.Chebotarev.ramifiedPrimes E L).finite_toSet
  have hStot := hasDirichletDensity_zero_union (hasDirichletDensity_zero_union hS₁ hS₂) hram_zero
  exact jacquet_shalika_strong_mult_one_of_dirichletDensity_zero hfam hStot
    (traceEquivalentOutside_of_galois_trace_eq hc₁ hc₂ htr)

/-- **All-place global isobaric rigidity from Galois semisimplification character equality**:
pointwise trace equality `∀ g, (ρ₁ g).trace = (ρ₂ g).trace` implies `n₁ = n₂`, `L₁.Perm L₂`,
equality of local factor multisets at **all** finite primes (ramified and unramified), and equality
of archimedean weight multisets at **all** infinite places. -/
theorem galois_trace_eq_to_global_isobaric_rigidity
    (hfam : IsJacquetShalikaCuspidalFamily (fun i ↦ (c i).satake))
    (hS₁ : NumberField.Set.HasDirichletDensity S₁ 0)
    (hS₂ : NumberField.Set.HasDirichletDensity S₂ 0)
    (hc₁ : IsFrobeniusSatakeCompatible ρ₁ (isobaricSatakeOf c L₁) S₁)
    (hc₂ : IsFrobeniusSatakeCompatible ρ₂ (isobaricSatakeOf c L₂) S₂)
    (htr : ∀ g : L ≃ₐ[E] L, (ρ₁ g).trace = (ρ₂ g).trace) :
    n₁ = n₂ ∧
      L₁.Perm L₂ ∧
      (∀ 𝔭 : HeightOneSpectrum (𝓞 E),
        isobaricLocalFactors c L₁ 𝔭 = isobaricLocalFactors c L₂ 𝔭) ∧
      (∀ v : NumberField.InfinitePlace E,
        isobaricArchWeights c L₁ v = isobaricArchWeights c L₂ v) := by
  have hp := isobaric_perm_of_galois_trace_eq hfam hS₁ hS₂ hc₁ hc₂ htr
  exact ⟨rank_eq_of_forall_trace_eq htr, hp,
    isobaricLocalFactors_eq_of_perm c hp, isobaricArchWeights_eq_of_perm c hp⟩

/-- **Converse Chebotarev character determination**: if `L₁.Perm L₂`, then Chebotarev hitting
outside `S₁ ∪ S₂ ∪ ram₁ ∪ ram₂` forces `(ρ₁ g).trace = (ρ₂ g).trace` for **every** `g ∈ Gal(L/E)`
(without requiring cuspidality). -/
theorem galois_trace_eq_of_isobaric_perm
    (hS₁ : NumberField.Set.HasDirichletDensity S₁ 0)
    (hS₂ : NumberField.Set.HasDirichletDensity S₂ 0)
    (hc₁ : IsFrobeniusSatakeCompatible ρ₁ (isobaricSatakeOf c L₁) S₁)
    (hc₂ : IsFrobeniusSatakeCompatible ρ₂ (isobaricSatakeOf c L₂) S₂)
    (hp : L₁.Perm L₂) :
    ∀ g : L ≃ₐ[E] L, (ρ₁ g).trace = (ρ₂ g).trace := by
  intro g
  set R₁ : Set (HeightOneSpectrum (𝓞 E)) := ↑(isobaricSatakeOf c L₁).ramifiedSet
  set R₂ : Set (HeightOneSpectrum (𝓞 E)) := ↑(isobaricSatakeOf c L₂).ramifiedSet
  have hR₁ :=
    NumberField.Set.hasDirichletDensity_of_finite (isobaricSatakeOf c L₁).ramifiedSet.finite_toSet
  have hR₂ :=
    NumberField.Set.hasDirichletDensity_of_finite (isobaricSatakeOf c L₂).ramifiedSet.finite_toSet
  have hbad : NumberField.Set.HasDirichletDensity (S₁ ∪ S₂ ∪ R₁ ∪ R₂) 0 :=
    hasDirichletDensity_zero_union
      (hasDirichletDensity_zero_union (hasDirichletDensity_zero_union hS₁ hS₂) hR₁) hR₂
  obtain ⟨𝔭, hfrob, hnotbad⟩ :=
    nonempty_frobeniusPrimeSet_diff_of_hasDirichletDensity_zero (ConjClasses.mk g) hbad
  simp only [Set.mem_union, Finset.mem_coe, R₁, R₂, not_or] at hnotbad
  obtain ⟨⟨⟨hnotS₁, hnotS₂⟩, hnotR₁⟩, hnotR₂⟩ := hnotbad
  calc
    (ρ₁ g).trace = galoisClassTrace ρ₁ (ConjClasses.mk g) := rfl
    _ = (isobaricSatakeOf c L₁).satakeTrace 𝔭 :=
      satakeTrace_eq_galoisClassTrace_of_compatible hc₁ hnotS₁ hnotR₁ hfrob
    _ = (isobaricSatakeOf c L₂).satakeTrace 𝔭 := satakeTrace_isobaricSatakeOf_eq_of_perm c hp 𝔭
    _ = galoisClassTrace ρ₂ (ConjClasses.mk g) :=
      (satakeTrace_eq_galoisClassTrace_of_compatible hc₂ hnotS₂ hnotR₂ hfrob).symm
    _ = (ρ₂ g).trace := rfl

/-- **Master Biconditional Galois–Isobaric Rigidity Theorem** (Dirichlet-density-zero exceptional
loci): under `IsJacquetShalikaCuspidalFamily` and Frobenius–Satake compatibility away from `S₁, S₂`
of Dirichlet density zero, pointwise Galois trace equality on `Gal(L/E)` holds iff `L₁.Perm L₂`. -/
theorem conjugate_isobaric_galois_rigidity_iff
    (hfam : IsJacquetShalikaCuspidalFamily (fun i ↦ (c i).satake))
    (hS₁ : NumberField.Set.HasDirichletDensity S₁ 0)
    (hS₂ : NumberField.Set.HasDirichletDensity S₂ 0)
    (hc₁ : IsFrobeniusSatakeCompatible ρ₁ (isobaricSatakeOf c L₁) S₁)
    (hc₂ : IsFrobeniusSatakeCompatible ρ₂ (isobaricSatakeOf c L₂) S₂) :
    (∀ g : L ≃ₐ[E] L, (ρ₁ g).trace = (ρ₂ g).trace) ↔ L₁.Perm L₂ :=
  ⟨isobaric_perm_of_galois_trace_eq hfam hS₁ hS₂ hc₁ hc₂,
    galois_trace_eq_of_isobaric_perm hS₁ hS₂ hc₁ hc₂⟩

/-- **Biconditional Galois–Isobaric Rigidity** outside exceptional prime sets `S₁, S₂` of natural
density zero. -/
theorem conjugate_isobaric_galois_rigidity_iff_of_hasNaturalDensity_zero
    (hfam : IsJacquetShalikaCuspidalFamily (fun i ↦ (c i).satake))
    (hS₁ : NumberField.Set.HasNaturalDensity S₁ 0)
    (hS₂ : NumberField.Set.HasNaturalDensity S₂ 0)
    (hc₁ : IsFrobeniusSatakeCompatible ρ₁ (isobaricSatakeOf c L₁) S₁)
    (hc₂ : IsFrobeniusSatakeCompatible ρ₂ (isobaricSatakeOf c L₂) S₂) :
    (∀ g : L ≃ₐ[E] L, (ρ₁ g).trace = (ρ₂ g).trace) ↔ L₁.Perm L₂ :=
  conjugate_isobaric_galois_rigidity_iff hfam
    (NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hS₁)
    (NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hS₂) hc₁ hc₂

/-- **Biconditional Galois–Isobaric Rigidity** outside finite exceptional prime sets `S₁, S₂`. -/
theorem conjugate_isobaric_galois_rigidity_iff_of_finite
    (hfam : IsJacquetShalikaCuspidalFamily (fun i ↦ (c i).satake))
    (hS₁ : S₁.Finite) (hS₂ : S₂.Finite)
    (hc₁ : IsFrobeniusSatakeCompatible ρ₁ (isobaricSatakeOf c L₁) S₁)
    (hc₂ : IsFrobeniusSatakeCompatible ρ₂ (isobaricSatakeOf c L₂) S₂) :
    (∀ g : L ≃ₐ[E] L, (ρ₁ g).trace = (ρ₂ g).trace) ↔ L₁.Perm L₂ :=
  conjugate_isobaric_galois_rigidity_iff hfam
    (NumberField.Set.hasDirichletDensity_of_finite hS₁)
    (NumberField.Set.hasDirichletDensity_of_finite hS₂) hc₁ hc₂

end IsobaricGaloisPair

/-- **`GL_n(ℂ)`-Conjugacy Global Isobaric Rigidity Corollary**: if `ρ₁, ρ₂` are `GL (Fin n) ℂ`-
conjugate Galois representations compatible with `isobaricSatakeOf c L₁` and
`isobaricSatakeOf c L₂` outside Dirichlet-density-zero sets, then `L₁.Perm L₂`, all finite-place
local factors match (including ramified primes), and all archimedean weight multisets match. -/
theorem global_isobaric_rigidity_of_gl_conj {LocalFactor ι : Type*} {n : ℕ}
    {c : ι → AutomorphicConstituent E LocalFactor}
    (hfam : IsJacquetShalikaCuspidalFamily (fun i ↦ (c i).satake)) {L₁ L₂ : List ι}
    {ρ₁ ρ₂ : (L ≃ₐ[E] L) →* Matrix (Fin n) (Fin n) ℂ}
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))}
    (hS₁ : NumberField.Set.HasDirichletDensity S₁ 0)
    (hS₂ : NumberField.Set.HasDirichletDensity S₂ 0)
    (hc₁ : IsFrobeniusSatakeCompatible ρ₁ (isobaricSatakeOf c L₁) S₁)
    (hc₂ : IsFrobeniusSatakeCompatible ρ₂ (isobaricSatakeOf c L₂) S₂)
    (hconj : ∃ P : Matrix.GeneralLinearGroup (Fin n) ℂ,
      ∀ g : L ≃ₐ[E] L, ρ₂ g = P.val * ρ₁ g * P.inv) :
    L₁.Perm L₂ ∧
      (∀ 𝔭 : HeightOneSpectrum (𝓞 E),
        isobaricLocalFactors c L₁ 𝔭 = isobaricLocalFactors c L₂ 𝔭) ∧
      (∀ v : NumberField.InfinitePlace E,
        isobaricArchWeights c L₁ v = isobaricArchWeights c L₂ v) :=
  (galois_trace_eq_to_global_isobaric_rigidity hfam hS₁ hS₂ hc₁ hc₂
    (trace_eq_of_gl_conj hconj)).2

end GaloisIsobaricRigidity

/-! ### Section 4: Non-Semisimple Sharpness Obstruction & Concrete Ground Verifications -/

/-- Upper-triangular `2 × 2` unipotent shear matrix `((1, m), (0, 1))` over `ℂ`. -/
def unipotentShearMatrix (m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), (m : ℂ)], ![(0 : ℂ), (1 : ℂ)]]

/-- Non-semisimple unipotent shear representation `Multiplicative ℤ →* Matrix (Fin 2) (Fin 2) ℂ`
sending `Multiplicative.ofAdd m` to `unipotentShearMatrix m`. -/
def unipotentShearRep : Multiplicative ℤ →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := unipotentShearMatrix (Multiplicative.toAdd g)
  map_one' := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [unipotentShearMatrix]
      · simp [unipotentShearMatrix]
    · fin_cases j
      · simp [unipotentShearMatrix]
      · simp [unipotentShearMatrix]
  map_mul' g₁ g₂ := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [unipotentShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [unipotentShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]
        ring
    · fin_cases j
      · simp [unipotentShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [unipotentShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Action of `unipotentShearRep` on `Multiplicative.ofAdd m`. -/
@[scoped simp] theorem unipotentShearRep_ofAdd (m : ℤ) :
    unipotentShearRep (Multiplicative.ofAdd m) = unipotentShearMatrix m := rfl

/-- Every matrix in `unipotentShearRep` has trace `2`. -/
theorem trace_unipotentShearRep (g : Multiplicative ℤ) : (unipotentShearRep g).trace = 2 := by
  change ∑ i : Fin 2, unipotentShearMatrix (Multiplicative.toAdd g) i i = 2
  rw [Fin.sum_univ_two]
  simp [unipotentShearMatrix]
  norm_num

/-- `unipotentShearRep` and the trivial `2 × 2` representation `1` have identical traces at every
group element `g : Multiplicative ℤ`. -/
theorem trace_unipotentShearRep_eq_trace_one (g : Multiplicative ℤ) :
    (unipotentShearRep g).trace =
      ((1 : Multiplicative ℤ →* Matrix (Fin 2) (Fin 2) ℂ) g).trace := by
  rw [trace_unipotentShearRep, MonoidHom.one_apply, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- Every matrix in `unipotentShearRep` has characteristic polynomial `(X - 1) ^ 2`. -/
theorem charpoly_unipotentShearRep (g : Multiplicative ℤ) :
    (unipotentShearRep g).charpoly = (X - 1) ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  have h00 : (unipotentShearRep g).charmatrix 0 0 = X - 1 := by
    rw [Matrix.charmatrix_apply]
    simp [unipotentShearRep, unipotentShearMatrix]
  have h11 : (unipotentShearRep g).charmatrix 1 1 = X - 1 := by
    rw [Matrix.charmatrix_apply]
    simp [unipotentShearRep, unipotentShearMatrix]
  have h10 : (unipotentShearRep g).charmatrix 1 0 = 0 := by
    rw [Matrix.charmatrix_apply]
    simp [unipotentShearRep, unipotentShearMatrix]
  rw [h00, h11, h10, mul_zero, sub_zero, sq]

/-- Despite sharing identical traces and characteristic polynomials everywhere, `unipotentShearRep`
is distinct from the trivial representation `1`. -/
theorem unipotentShearRep_ne_one :
    unipotentShearRep ≠ (1 : Multiplicative ℤ →* Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have hentry :
      unipotentShearRep (Multiplicative.ofAdd 1) 0 1 =
        ((1 : Multiplicative ℤ →* Matrix (Fin 2) (Fin 2) ℂ) (Multiplicative.ofAdd 1)) 0 1 := by
    rw [h]
  have hlhs : unipotentShearRep (Multiplicative.ofAdd 1) 0 1 = 1 := by simp [unipotentShearMatrix]
  have hrhs :
      ((1 : Multiplicative ℤ →* Matrix (Fin 2) (Fin 2) ℂ) (Multiplicative.ofAdd 1)) 0 1 = 0 := by
    simp
  rw [hlhs, hrhs] at hentry
  exact one_ne_zero hentry

/-- **Sharpness of Galois semisimplification**: `unipotentShearRep` is not `GL_2(ℂ)`-conjugate to
the trivial representation `1`, even though both have trace `2` and characteristic polynomial
`(X - 1) ^ 2` at every element of `Multiplicative ℤ`. -/
theorem not_exists_gl_conj_unipotentShearRep_one :
    ¬ ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      ∀ g : Multiplicative ℤ,
        unipotentShearRep g = P.val * (1 : Matrix (Fin 2) (Fin 2) ℂ) * P.inv := by
  rintro ⟨P, hP⟩
  have hmul : P.val * P.inv = 1 := Units.mul_inv P
  have h1 := hP (Multiplicative.ofAdd 1)
  rw [mul_one, hmul] at h1
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h1
  have hlhs : unipotentShearRep (Multiplicative.ofAdd 1) 0 1 = 1 := by simp [unipotentShearMatrix]
  have hrhs : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := rfl
  rw [hlhs, hrhs] at hentry
  exact one_ne_zero hentry

/-- Ground verification that `rankTwoDihedralAssignment` satisfies `IsWellFormedSatake`. -/
theorem isWellFormedSatake_rankTwoDihedralAssignment :
    IsWellFormedSatake rankTwoDihedralAssignment := by
  rw [isWellFormedSatake_iff]
  refine ⟨?_, fun 𝔭 _ ↦ ?_, fun 𝔭 _ α hα ↦ ?_⟩
  · rw [rank_rankTwoDihedral_eq]
    omega
  · rw [satakeMultiset_rankTwoDihedral_eq, rank_rankTwoDihedral_eq]
    rfl
  · rw [satakeMultiset_rankTwoDihedral_eq] at hα
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero

/-- Ground verification that `rankThreeUnitaryAssignment` satisfies `IsWellFormedSatake`. -/
theorem isWellFormedSatake_rankThreeUnitaryAssignment :
    IsWellFormedSatake rankThreeUnitaryAssignment := by
  rw [isWellFormedSatake_iff]
  refine ⟨?_, fun 𝔭 _ ↦ ?_, fun 𝔭 _ α hα ↦ ?_⟩
  · rw [rank_rankThreeUnitary_eq]
    omega
  · rw [satakeMultiset_rankThreeUnitary_eq, rank_rankThreeUnitary_eq]
    rfl
  · rw [satakeMultiset_rankThreeUnitary_eq] at hα
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl
    · exact one_ne_zero
    · exact Complex.I_ne_zero
    · exact neg_ne_zero.mpr Complex.I_ne_zero

/-- Ground verification that `rankTwoConjugateConstituent.satake` is `τ`-conjugate self-dual for
every ring equivalence `τ : 𝓞 ℚ ≃+* 𝓞 ℚ` (in particular `RingEquiv.refl (𝓞 ℚ)`). -/
theorem isConjugateSelfDualSatake_rankTwoConjugateConstituent (τ : 𝓞 ℚ ≃+* 𝓞 ℚ) :
    IsConjugateSelfDualSatake τ rankTwoConjugateConstituent.satake := by
  rw [rankTwoConjugateConstituent_satake]
  refine ⟨fun 𝔭 ↦ ?_, fun 𝔭 _ ↦ ?_⟩
  · rw [ramifiedSet_rankTwoDihedral_eq]
    simp
  · rw [satakeMultiset_rankTwoDihedral_eq, satakeMultiset_rankTwoDihedral_eq]
    simp

/-- Ground verification that `rankThreeConjugateConstituent.satake` is `τ`-conjugate self-dual for
every ring equivalence `τ : 𝓞 ℚ ≃+* 𝓞 ℚ` (swapping `i` and `-i` under `star`). -/
theorem isConjugateSelfDualSatake_rankThreeConjugateConstituent (τ : 𝓞 ℚ ≃+* 𝓞 ℚ) :
    IsConjugateSelfDualSatake τ rankThreeConjugateConstituent.satake := by
  rw [rankThreeConjugateConstituent_satake]
  refine ⟨fun 𝔭 ↦ ?_, fun 𝔭 _ ↦ ?_⟩
  · rw [ramifiedSet_rankThreeUnitary_eq]
    simp
  · rw [satakeMultiset_rankThreeUnitary_eq, satakeMultiset_rankThreeUnitary_eq]
    change (1 : ℂ) ::ₘ {Complex.I, -Complex.I} =
      ((1 : ℂ) ::ₘ {Complex.I, -Complex.I}).map star
    rw [Multiset.map_cons, star_one]
    refine congrArg ((1 : ℂ) ::ₘ ·) ?_
    change Complex.I ::ₘ {-Complex.I} = (Complex.I ::ₘ {-Complex.I}).map star
    simp only [Multiset.map_cons, Multiset.map_singleton, Complex.star_def, Complex.conj_I,
      map_neg, neg_neg]
    exact Multiset.pair_comm Complex.I (-Complex.I)

/-- Closed rank-`2` ground realization of `IsConjugateSelfDualSatake` at `RingEquiv.refl (𝓞 ℚ)`. -/
theorem isConjugateSelfDualSatake_refl_rankTwo :
    IsConjugateSelfDualSatake (RingEquiv.refl (𝓞 ℚ)) rankTwoConjugateConstituent.satake :=
  isConjugateSelfDualSatake_rankTwoConjugateConstituent (RingEquiv.refl (𝓞 ℚ))

/-- Closed rank-`3` ground realization of `IsConjugateSelfDualSatake` at `RingEquiv.refl (𝓞 ℚ)`. -/
theorem isConjugateSelfDualSatake_refl_rankThree :
    IsConjugateSelfDualSatake (RingEquiv.refl (𝓞 ℚ)) rankThreeConjugateConstituent.satake :=
  isConjugateSelfDualSatake_rankThreeConjugateConstituent (RingEquiv.refl (𝓞 ℚ))

/-- Ground verification that `rankTwoConjugateConstituent` is regular algebraic (`rank = 2`,
distinct Hodge–Tate weights `{0, 1}`). -/
theorem isRegularAlgebraicConstituent_rankTwoConjugateConstituent :
    IsRegularAlgebraicConstituent rankTwoConjugateConstituent := by
  refine ⟨isWellFormedSatake_rankTwoDihedralAssignment, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [rankTwoConjugateConstituent_archWeights, rankTwoConjugateConstituent_satake,
      rank_rankTwoDihedral_eq]
    rfl
  · rw [rankTwoConjugateConstituent_archWeights]
    decide

/-- Ground verification that `rankThreeConjugateConstituent` is regular algebraic (`rank = 3`,
distinct Hodge–Tate weights `{-1, 0, 1}`). -/
theorem isRegularAlgebraicConstituent_rankThreeConjugateConstituent :
    IsRegularAlgebraicConstituent rankThreeConjugateConstituent := by
  refine ⟨isWellFormedSatake_rankThreeUnitaryAssignment, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [rankThreeConjugateConstituent_archWeights, rankThreeConjugateConstituent_satake,
      rank_rankThreeUnitary_eq]
    rfl
  · rw [rankThreeConjugateConstituent_archWeights]
    decide

/-- Ground verification that `rankTwoImaginaryConstituent` is regular algebraic (`rank = 2`,
distinct Hodge–Tate weights `{-1, 1}`). -/
theorem isRegularAlgebraicConstituent_rankTwoImaginaryConstituent :
    IsRegularAlgebraicConstituent rankTwoImaginaryConstituent := by
  refine ⟨isWellFormedSatake_rankTwoImaginaryAssignment, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [rankTwoImaginaryConstituent_archWeights, rankTwoImaginaryConstituent_satake]
    rfl
  · rw [rankTwoImaginaryConstituent_archWeights]
    decide

/-- `rankTwoImaginaryConstituent` has negation-symmetric archimedean weights `{-1, 1}`. -/
theorem hasSymmetricArchWeights_rankTwoImaginaryConstituent :
    HasSymmetricArchWeights rankTwoImaginaryConstituent := by
  intro v
  rw [rankTwoImaginaryConstituent_archWeights]
  decide

/-- `rankThreeConjugateConstituent` has negation-symmetric archimedean weights `{-1, 0, 1}`. -/
theorem hasSymmetricArchWeights_rankThreeConjugateConstituent :
    HasSymmetricArchWeights rankThreeConjugateConstituent := by
  intro v
  rw [rankThreeConjugateConstituent_archWeights]
  decide

/-- Sharpness contrast: `rankTwoConjugateConstituent` (with weights `{0, 1}`) is regular algebraic
and Satake self-dual, yet does not have negation-symmetric archimedean weights. -/
theorem not_hasSymmetricArchWeights_rankTwoConjugateConstituent :
    ¬ HasSymmetricArchWeights rankTwoConjugateConstituent := by
  intro hsym
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace ℚ))
  have hv := hsym v
  rw [rankTwoConjugateConstituent_archWeights] at hv
  have hmem : (-1 : ℤ) ∈ ({(0 : ℤ), (1 : ℤ)} : Multiset ℤ).map Neg.neg := by decide
  rw [hv] at hmem
  revert hmem
  decide

/-- Explicit reciprocal Euler polynomial `1 - X ^ 2` of `rankTwoConjugateConstituent`. -/
theorem eulerPoly_rankTwoConjugateConstituent (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    rankTwoConjugateConstituent.satake.eulerPoly 𝔭 = 1 - X ^ 2 := by
  rw [rankTwoConjugateConstituent_satake, eulerPoly_eq_prod, satakeMultiset_rankTwoDihedral_eq]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, map_one, map_neg, one_mul, neg_mul, sub_neg_eq_add]
  ring

/-- Explicit reciprocal Euler polynomial `(1 - X) * (1 + X ^ 2)` of
`rankThreeConjugateConstituent`. -/
theorem eulerPoly_rankThreeConjugateConstituent (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    rankThreeConjugateConstituent.satake.eulerPoly 𝔭 = (1 - X) * (1 + X ^ 2) := by
  rw [rankThreeConjugateConstituent_satake, eulerPoly_eq_prod, satakeMultiset_rankThreeUnitary_eq]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, map_one, map_neg, one_mul, neg_mul, sub_neg_eq_add]
  have hI2 : C Complex.I * C Complex.I = (-1 : Polynomial ℂ) := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  calc
    (1 - X) * ((1 - C Complex.I * X) * (1 + C Complex.I * X))
        = (1 - X) * (1 - (C Complex.I * C Complex.I) * X ^ 2) := by ring
    _ = (1 - X) * (1 + X ^ 2) := by
          rw [hI2]
          ring

/-- Ground rank-`2` verification of `IsFrobeniusSatakeCompatible` for the trivial `2 × 2` Galois
representation over `ℚ` and `(quadraticArtinFamily 0).isobaricAdd (quadraticArtinFamily 0)`. -/
theorem isFrobeniusSatakeCompatible_one_rankTwo :
    IsFrobeniusSatakeCompatible
      (1 : (ℚ ≃ₐ[ℚ] ℚ) →* Matrix (Fin 2) (Fin 2) ℂ)
      ((quadraticArtinFamily 0).isobaricAdd (quadraticArtinFamily 0)) ∅ := by
  intro 𝔭 _ _ C _ k _
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
  have hpow : (quadraticArtinFamily 0).powerTrace k 𝔭 = 1 := by
    rw [powerTrace_eq_sum, quadraticArtinFamily_zero_satakeMultiset, Multiset.map_singleton,
      one_pow, Multiset.sum_singleton]
  rw [conjClassPow_mk, galoisClassTrace_mk, MonoidHom.one_apply, Matrix.trace_one,
    Fintype.card_fin, powerTrace_eq_sum, satakeMultiset_isobaricAdd_eq, Multiset.map_add,
    Multiset.sum_add, ← powerTrace_eq_sum, hpow]
  norm_num

/-- Ground rank-`3` verification of `IsFrobeniusSatakeCompatible` for the trivial `3 × 3` Galois
representation over `ℚ` and `isobaricSum ([0, 0, 0].map quadraticArtinFamily)`. -/
theorem isFrobeniusSatakeCompatible_one_rankThree :
    IsFrobeniusSatakeCompatible
      (1 : (ℚ ≃ₐ[ℚ] ℚ) →* Matrix (Fin 3) (Fin 3) ℂ)
      (SatakeAssignment.isobaricSum ([0, 0, 0].map quadraticArtinFamily)) ∅ := by
  intro 𝔭 _ _ C _ k _
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
  have hpow : (quadraticArtinFamily 0).powerTrace k 𝔭 = 1 := by
    rw [powerTrace_eq_sum, quadraticArtinFamily_zero_satakeMultiset, Multiset.map_singleton,
      one_pow, Multiset.sum_singleton]
  rw [conjClassPow_mk, galoisClassTrace_mk, MonoidHom.one_apply, Matrix.trace_one,
    Fintype.card_fin, List.map_cons, List.map_cons, List.map_singleton, isobaricSum_cons_eq,
    isobaricSum_cons_eq, SatakeAssignment.isobaricSum_singleton,
    SatakeAssignment.powerTrace_isobaricAdd, SatakeAssignment.powerTrace_isobaricAdd, hpow]
  norm_num

end Automorphic.IsobaricRigidity
