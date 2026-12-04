/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.PuncturedTernaryGolay
public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic

import PaperLib.InformationTheory.Coding.ProjectiveHamming
import TauCeti.InformationTheory.Coding.Binary.Golay.Punctured

/-!
# Ternary and Binary Golay Puncturing Carrier Equivalences and Sphere-Packing Perfection

This module establishes explicit linear-code carrier equivalences, systematic encoding
compatibility, additive-code puncturing/shortening identifications, Hamming sphere-packing
perfection, and dual self-orthogonality parameters bridging the extended ternary Golay code
`[12, 6, 6]_3`, the canonical punctured ternary Golay code `[11, 6, 5]_3`, and the extended and
punctured binary Golay codes `[24, 12, 8]_2` and `[23, 12, 7]_2`. All results are proved under
standard Lean axioms on canonical `TauCeti.TernaryGolay`, `InformationTheory.TernaryGolay`, and
`TauCeti.BinaryGolay` carriers.

## Main definitions

* `PaperLib.InformationTheory.SourceCoding.ternaryGolayPunctureEquiv`: Hamming-isometric linear
  equivalence between `TauCeti.punctureAt TauCeti.TernaryGolay.code (Fin.last 11)` and
  `InformationTheory.TernaryGolay.puncturedCode`.
* `PaperLib.InformationTheory.SourceCoding.ternaryGolayPuncturedEncodingEquiv`: systematic encoding
  equivalence `(Fin 6 → ZMod 3) ≃ₗ[ZMod 3] InformationTheory.TernaryGolay.puncturedCode`.
* `PaperLib.InformationTheory.SourceCoding.ternaryGolayEncodingToPunctureAtEquiv`: coordinate
  restriction equivalence from `TauCeti.TernaryGolay.code` onto `TauCeti.punctureAt code i`.
* `PaperLib.InformationTheory.SourceCoding.ternaryGolayShortenEquiv`: dual linear equivalence
  between `TauCeti.shortenAt TauCeti.TernaryGolay.code (Fin.last 11)` and
  `InformationTheory.TernaryGolay.puncturedCode.euclideanDual`.
* `PaperLib.InformationTheory.SourceCoding.binaryGolayPuncturedCoordEquiv`,
  `PaperLib.InformationTheory.SourceCoding.binaryGolayPuncturedCode`,
  `PaperLib.InformationTheory.SourceCoding.binaryGolayPuncturedGenerator`: canonical `Fin 23`
  punctured binary Golay code and its `12 × 23` systematic generator matrix.
* `PaperLib.InformationTheory.SourceCoding.binaryGolayPunctureEquiv`,
  `PaperLib.InformationTheory.SourceCoding.binaryGolayEncodingToPunctureAtEquiv`: Hamming-isometric
  linear equivalence onto `binaryGolayPuncturedCode` and coordinate-restriction equivalence at
  every `i : Fin 24`.

## Main results

* `PaperLib.InformationTheory.SourceCoding.isPerfectCode_reindex_iff`,
  `PaperLib.InformationTheory.SourceCoding.coveringRadius_reindex`: universe-polymorphic transport
  of Hamming sphere-packing perfection and covering radius along coordinate reindexing
  `TauCeti.reindex`.
* `PaperLib.InformationTheory.SourceCoding.ternaryGolay_puncture_carrierEquiv`,
  `PaperLib.InformationTheory.SourceCoding.ternaryGolayPunctureEquiv_comp_encodingEquiv`,
  `PaperLib.InformationTheory.SourceCoding.ternaryGolay_puncture_additiveCarrier_eq`: commutative
  diagram and carrier identifications for puncturing and shortening the extended ternary Golay code.
* `PaperLib.InformationTheory.SourceCoding.hammingBallVolume_ternaryGolay_two`,
  `PaperLib.InformationTheory.SourceCoding.ternaryGolay_perfectSpherePacking`,
  `PaperLib.InformationTheory.SourceCoding.ternaryGolay_uniqueDecodingRadius_two`,
  `PaperLib.InformationTheory.SourceCoding.ternaryGolay_dual_selfOrthogonal_params`: `[11, 6, 5]_3`
  sphere-packing perfection, unique radius-`2` decoding, `[11, 5, 6]_3` self-orthogonal dual
  non-perfection, and ternary Griesmer bound attainment.
* `PaperLib.InformationTheory.SourceCoding.generatedBy_binaryGolayPuncturedGenerator`,
  `PaperLib.InformationTheory.SourceCoding.binaryGolay_puncture_additiveCarrier_eq`: row-span and
  additive-code identifications for the punctured and shortened binary Golay codes.
* `PaperLib.InformationTheory.SourceCoding.finrank_shortenAt_binaryGolay`,
  `PaperLib.InformationTheory.SourceCoding.hammingNorm_mem_shortenAt_binaryGolay`,
  `PaperLib.InformationTheory.SourceCoding.hammingMinDist_shortenAt_binaryGolay`,
  `PaperLib.InformationTheory.SourceCoding.hammingBallVolume_binaryGolay_three`,
  `PaperLib.InformationTheory.SourceCoding.binaryGolay_dim_selfOrthogonal_params`,
  `PaperLib.InformationTheory.SourceCoding.binaryGolay_puncturedCode_params_and_perfect`:
  Griesmer-bound proof of `[23, 11, 8]_2` shortened binary Golay parameters, `[23, 12, 7]_2`
  radius-`3` sphere-packing perfection `2^12 * (1 + 23 + 253 + 1771) = 2^23`, and self-orthogonal
  dual parameters.

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes* (2003), Cambridge University
  Press, Ch. 1 (§§1.5, 1.9) & Ch. 9 (§§9.2, 9.5), ISBN 978-0-521-78280-7.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes* (1977),
  North-Holland, Ch. 1 (§§5, 9) & Ch. 20, ISBN 978-0-444-85193-2.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups* (1999), Springer, Ch. 3 &
  Ch. 10–11, ISBN 978-0-387-98585-5.

## Tags

coding theory, ternary Golay code, binary Golay code, puncturing, shortening, perfect code,
sphere packing, Griesmer bound
-/

public section

namespace PaperLib.InformationTheory.SourceCoding

open Submodule TauCeti
open scoped Matrix

/-! ### Section 1: General reindexing transport and ternary Golay puncturing carrier equivalence -/

section ReindexTransport

variable {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]

/-- Reindexing a linear code along a coordinate equivalence `e : κ ≃ ι` preserves Hamming
sphere-packing perfection at every radius `t`. -/
theorem isPerfectCode_reindex_iff (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) (t : ℕ) :
    TauCeti.IsPerfectCode (TauCeti.reindex C e : Set (κ → F)) t ↔
      TauCeti.IsPerfectCode (C : Set (ι → F)) t := by
  have hperm : TauCeti.IsPermutationEquivalent (TauCeti.reindex C e) C :=
    TauCeti.isPermutationEquivalent_reindex C e
  have hcard_idx : Fintype.card κ = Fintype.card ι := Fintype.card_congr e
  have hcard_code :
      Nat.card (TauCeti.reindex C e : Set (κ → F)) = Nat.card (C : Set (ι → F)) :=
    hperm.card_eq
  have hmindist : (TauCeti.reindex C e : Set (κ → F)).hammingMinDist =
      (C : Set (ι → F)).hammingMinDist :=
    TauCeti.hammingMinDist_reindex C e
  rw [TauCeti.isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq,
    TauCeti.isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq, hcard_idx, hcard_code]
  have hnt_iff :
      (TauCeti.reindex C e : Set (κ → F)).Nontrivial ↔ (C : Set (ι → F)).Nontrivial := by
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      rcases TauCeti.mem_reindex.mp hx with ⟨x', hx', hxx'⟩
      rcases TauCeti.mem_reindex.mp hy with ⟨y', hy', hyy'⟩
      exact ⟨x', hx', y', hy', fun hEq ↦ hxy (funext fun j ↦ by rw [← hxx' j, ← hyy' j, hEq])⟩
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨x ∘ e, TauCeti.mem_reindex.mpr ⟨x, hx, fun _ ↦ rfl⟩,
        y ∘ e, TauCeti.mem_reindex.mpr ⟨y, hy, fun _ ↦ rfl⟩, ?_⟩
      exact fun hEq ↦ hxy (funext fun i ↦ by simpa using congrFun hEq (e.symm i))
  refine and_congr_left' ?_
  by_cases hnt : (C : Set (ι → F)).Nontrivial
  · have hnt' : (TauCeti.reindex C e : Set (κ → F)).Nontrivial := hnt_iff.mpr hnt
    rw [← TauCeti.two_mul_add_one_le_hammingMinDist_iff_pairwiseDisjoint hnt' t,
      ← TauCeti.two_mul_add_one_le_hammingMinDist_iff_pairwiseDisjoint hnt t, hmindist]
  · have hnt' : ¬ (TauCeti.reindex C e : Set (κ → F)).Nontrivial := mt hnt_iff.mp hnt
    have hdisj : (C : Set (ι → F)).PairwiseDisjoint (fun c ↦ TauCeti.hammingBall c t) :=
      fun x hx y hy hxy ↦ absurd (Set.not_nontrivial_iff.mp hnt hx hy) hxy
    have hdisj' :
        (TauCeti.reindex C e : Set (κ → F)).PairwiseDisjoint (fun c ↦ TauCeti.hammingBall c t) :=
      fun x hx y hy hxy ↦ absurd (Set.not_nontrivial_iff.mp hnt' hx hy) hxy
    exact iff_of_true hdisj' hdisj

/-- Reindexing a linear code preserves Hamming covering radius. -/
theorem coveringRadius_reindex (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) :
    TauCeti.coveringRadius (TauCeti.reindex C e : Set (κ → F)) =
      TauCeti.coveringRadius (C : Set (ι → F)) := by
  have hneC : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
  have hneR : (TauCeti.reindex C e : Set (κ → F)).Nonempty :=
    ⟨0, (TauCeti.reindex C e).zero_mem⟩
  have hdist (y : κ → F) (x : ι → F) : hammingDist y (x ∘ e) = hammingDist (y ∘ e.symm) x := by
    simpa [Function.comp_def] using (Equiv.hammingDist_comp e.symm y (x ∘ e)).symm
  refine le_antisymm ?_ ?_
  · refine (TauCeti.coveringRadius_le_iff hneR).mpr fun y ↦ ?_
    obtain ⟨c, hc, hball⟩ := (TauCeti.coveringRadius_le_iff hneC).mp le_rfl (y ∘ e.symm)
    refine ⟨c ∘ e, TauCeti.mem_reindex.mpr ⟨c, hc, fun _ ↦ rfl⟩, ?_⟩
    rw [TauCeti.mem_hammingBall, hammingDist_comm, hdist, hammingDist_comm]
    exact TauCeti.mem_hammingBall.mp hball
  · refine (TauCeti.coveringRadius_le_iff hneC).mpr fun z ↦ ?_
    obtain ⟨c, hc, hball⟩ := (TauCeti.coveringRadius_le_iff hneR).mp le_rfl (z ∘ e)
    rcases TauCeti.mem_reindex.mp hc with ⟨x, hx, hxc⟩
    have hceq : c = x ∘ e := funext fun j ↦ (hxc j).symm
    have hze : (z ∘ e) ∘ e.symm = z := funext fun i ↦ by simp
    refine ⟨x, hx, ?_⟩
    rw [TauCeti.mem_hammingBall] at hball ⊢
    rw [hceq, hammingDist_comm, hdist, hze, hammingDist_comm] at hball
    exact hball

end ReindexTransport

section PunctureRestrictionHelper

private noncomputable def punctureAtRestrictionMap
    {F ι : Type*} [Field F] (C : TauCeti.LinearCode F ι) (i : ι) :
    C →ₗ[F] TauCeti.punctureAt C i where
  toFun x :=
    ⟨fun j : ({i}ᶜ : Set ι) ↦ (x : ι → F) j.1,
      TauCeti.mem_punctureAt.mpr ⟨x.1, x.2, fun _ ↦ rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem punctureAtRestrictionMap_bijective
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) (hd : 2 ≤ Set.hammingMinDist (C : Set (ι → F))) (i : ι) :
    Function.Bijective (punctureAtRestrictionMap C i) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hsub_mem : (x : ι → F) - (y : ι → F) ∈ C := C.sub_mem x.2 y.2
    have hsub_ne : (x : ι → F) - (y : ι → F) ≠ 0 := sub_ne_zero.mpr hne
    have hsupp : Function.support ((x : ι → F) - (y : ι → F)) ⊆ ({i} : Set ι) := by
      intro k hk
      by_contra hki
      exact hk (sub_eq_zero.mpr (congrFun (congrArg Subtype.val hxy) ⟨k, hki⟩))
    have hw_le : hammingNorm ((x : ι → F) - (y : ι → F)) ≤ 1 := by
      rw [TauCeti.hammingNorm_eq_ncard_support]
      exact (Set.ncard_le_ncard hsupp (Set.toFinite _)).trans (by simp)
    have hw_ge : 2 ≤ hammingNorm ((x : ι → F) - (y : ι → F)) :=
      hd.trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hsub_mem hsub_ne)
    omega
  · intro y
    rcases TauCeti.mem_punctureAt.mp y.2 with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext (funext hxy)⟩

private noncomputable def punctureAtEquivOfTwoLeHammingMinDist
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) (hd : 2 ≤ Set.hammingMinDist (C : Set (ι → F))) (i : ι) :
    C ≃ₗ[F] TauCeti.punctureAt C i :=
  LinearEquiv.ofBijective (punctureAtRestrictionMap C i)
    (punctureAtRestrictionMap_bijective C hd i)

end PunctureRestrictionHelper

section TernaryGolayCarrierBridge

/-- Explicit linear equivalence between puncturing `TauCeti.TernaryGolay.code` at `Fin.last 11`
and the canonical `Fin 11` carrier `InformationTheory.TernaryGolay.puncturedCode`. -/
noncomputable def ternaryGolayPunctureEquiv :
    TauCeti.punctureAt TauCeti.TernaryGolay.code (Fin.last 11) ≃ₗ[ZMod 3]
      InformationTheory.TernaryGolay.puncturedCode :=
  TauCeti.permutationCodeEquiv InformationTheory.TernaryGolay.puncturedCoordEquiv.symm (by
    rw [InformationTheory.TernaryGolay.puncturedCode_def, TauCeti.reindex_def]
    simp)

/-- Coordinate evaluation formula for `ternaryGolayPunctureEquiv`. -/
theorem ternaryGolayPunctureEquiv_apply
    (y : TauCeti.punctureAt TauCeti.TernaryGolay.code (Fin.last 11)) (j : Fin 11) :
    (ternaryGolayPunctureEquiv y : Fin 11 → ZMod 3) j =
      (y : ({Fin.last 11}ᶜ : Set (Fin 12)) → ZMod 3)
        (InformationTheory.TernaryGolay.puncturedCoordEquiv j) := by
  simp [ternaryGolayPunctureEquiv, TauCeti.coe_permutationCodeEquiv_apply]

/-- Inverse coordinate evaluation formula for `ternaryGolayPunctureEquiv`. -/
theorem ternaryGolayPunctureEquiv_symm_apply
    (z : InformationTheory.TernaryGolay.puncturedCode) (k : ({Fin.last 11}ᶜ : Set (Fin 12))) :
    (ternaryGolayPunctureEquiv.symm z : ({Fin.last 11}ᶜ : Set (Fin 12)) → ZMod 3) k =
      (z : Fin 11 → ZMod 3) (InformationTheory.TernaryGolay.puncturedCoordEquiv.symm k) := by
  simp [ternaryGolayPunctureEquiv, TauCeti.coe_permutationCodeEquiv_symm_apply]

/-- `ternaryGolayPunctureEquiv` is a Hamming-weight isometry. -/
theorem hammingNorm_ternaryGolayPunctureEquiv
    (y : TauCeti.punctureAt TauCeti.TernaryGolay.code (Fin.last 11)) :
    hammingNorm (ternaryGolayPunctureEquiv y : Fin 11 → ZMod 3) =
      hammingNorm (y : ({Fin.last 11}ᶜ : Set (Fin 12)) → ZMod 3) := by
  have h : (ternaryGolayPunctureEquiv y : Fin 11 → ZMod 3) =
      (y : ({Fin.last 11}ᶜ : Set (Fin 12)) → ZMod 3) ∘
        InformationTheory.TernaryGolay.puncturedCoordEquiv :=
    funext (ternaryGolayPunctureEquiv_apply y)
  rw [h, Equiv.hammingNorm_comp]

/-- `ternaryGolayPunctureEquiv` is a Hamming-distance isometry. -/
theorem hammingDist_ternaryGolayPunctureEquiv
    (y₁ y₂ : TauCeti.punctureAt TauCeti.TernaryGolay.code (Fin.last 11)) :
    hammingDist (ternaryGolayPunctureEquiv y₁ : Fin 11 → ZMod 3)
        (ternaryGolayPunctureEquiv y₂ : Fin 11 → ZMod 3) =
      hammingDist (y₁ : ({Fin.last 11}ᶜ : Set (Fin 12)) → ZMod 3)
        (y₂ : ({Fin.last 11}ᶜ : Set (Fin 12)) → ZMod 3) := by
  have h₁ : (ternaryGolayPunctureEquiv y₁ : Fin 11 → ZMod 3) =
      (y₁ : ({Fin.last 11}ᶜ : Set (Fin 12)) → ZMod 3) ∘
        InformationTheory.TernaryGolay.puncturedCoordEquiv :=
    funext (ternaryGolayPunctureEquiv_apply y₁)
  have h₂ : (ternaryGolayPunctureEquiv y₂ : Fin 11 → ZMod 3) =
      (y₂ : ({Fin.last 11}ᶜ : Set (Fin 12)) → ZMod 3) ∘
        InformationTheory.TernaryGolay.puncturedCoordEquiv :=
    funext (ternaryGolayPunctureEquiv_apply y₂)
  rw [h₁, h₂, Equiv.hammingDist_comp]

/-- Multiplying a message vector `a : Fin 6 → ZMod 3` by `puncturedGenerator` agrees coordinatewise
with restricting `a ᵥ* TauCeti.TernaryGolay.generator` to the first 11 coordinates. -/
theorem vecMul_puncturedGenerator_eq_castSucc (a : Fin 6 → ZMod 3) (j : Fin 11) :
    (a ᵥ* InformationTheory.TernaryGolay.puncturedGenerator) j =
      (a ᵥ* TauCeti.TernaryGolay.generator) j.castSucc := by
  simp [Matrix.vecMul, dotProduct, InformationTheory.TernaryGolay.puncturedGenerator_apply]

/-- Systematic coordinates of `a ᵥ* puncturedGenerator` recover the message vector `a`. -/
@[scoped simp]
theorem vecMul_puncturedGenerator_castAdd (a : Fin 6 → ZMod 3) (i : Fin 6) :
    (a ᵥ* InformationTheory.TernaryGolay.puncturedGenerator) (i.castAdd 5) = a i := by
  rw [vecMul_puncturedGenerator_eq_castSucc]
  have hidx : (i.castAdd 5).castSucc = i.castAdd 6 := by
    ext
    simp
  rw [hidx]
  exact TauCeti.TernaryGolay.vecMul_generator_castAdd a i

/-- Encoding by `InformationTheory.TernaryGolay.puncturedGenerator` is injective. -/
theorem vecMul_puncturedGenerator_injective :
    Function.Injective (fun a : Fin 6 → ZMod 3 ↦
      a ᵥ* InformationTheory.TernaryGolay.puncturedGenerator) := by
  intro a b hab
  ext i
  simpa using congrFun hab (i.castAdd 5)

/-- The punctured ternary Golay generator matrix has full rank `6`. -/
theorem rank_puncturedTernaryGolayGenerator :
    InformationTheory.TernaryGolay.puncturedGenerator.rank = 6 := by
  rw [← Matrix.finrank_generatedBy,
    InformationTheory.TernaryGolay.generatedBy_puncturedGenerator,
    InformationTheory.TernaryGolay.finrank_puncturedCode]

private theorem isGeneratorMatrix_puncturedTernaryGolayGenerator :
    InformationTheory.TernaryGolay.puncturedCode.IsGeneratorMatrix
      InformationTheory.TernaryGolay.puncturedGenerator :=
  (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr
    InformationTheory.TernaryGolay.generatedBy_puncturedGenerator

private theorem linearIndependent_puncturedTernaryGolayGenerator_row :
    LinearIndependent (ZMod 3) InformationTheory.TernaryGolay.puncturedGenerator.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hvec : g ᵥ* InformationTheory.TernaryGolay.puncturedGenerator = 0 := by
    ext j
    simpa [Matrix.vecMul, dotProduct] using congrFun hg j
  exact congrFun (vecMul_puncturedGenerator_injective (hvec.trans (Matrix.zero_vecMul _).symm)) i

/-- Systematic encoding linear equivalence `(Fin 6 → ZMod 3) ≃ₗ[ZMod 3] puncturedCode` induced by
`InformationTheory.TernaryGolay.puncturedGenerator`. -/
noncomputable def ternaryGolayPuncturedEncodingEquiv :
    (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] InformationTheory.TernaryGolay.puncturedCode :=
  isGeneratorMatrix_puncturedTernaryGolayGenerator.encodingEquiv
    linearIndependent_puncturedTernaryGolayGenerator_row

/-- Forward evaluation formula for `ternaryGolayPuncturedEncodingEquiv`. -/
@[simp]
theorem ternaryGolayPuncturedEncodingEquiv_apply (a : Fin 6 → ZMod 3) :
    (ternaryGolayPuncturedEncodingEquiv a : Fin 11 → ZMod 3) =
      a ᵥ* InformationTheory.TernaryGolay.puncturedGenerator :=
  TauCeti.LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply
    isGeneratorMatrix_puncturedTernaryGolayGenerator
    linearIndependent_puncturedTernaryGolayGenerator_row a

/-- Inverse (systematic coordinate projection) formula for `ternaryGolayPuncturedEncodingEquiv`. -/
@[simp]
theorem ternaryGolayPuncturedEncodingEquiv_symm_apply
    (y : InformationTheory.TernaryGolay.puncturedCode) (i : Fin 6) :
    ternaryGolayPuncturedEncodingEquiv.symm y i = (y : Fin 11 → ZMod 3) (i.castAdd 5) := by
  have hvec := TauCeti.LinearCode.IsGeneratorMatrix.vecMul_encodingEquiv_symm_apply
    isGeneratorMatrix_puncturedTernaryGolayGenerator
    linearIndependent_puncturedTernaryGolayGenerator_row y
  exact (vecMul_puncturedGenerator_castAdd _ i).symm.trans (congrFun hvec (i.castAdd 5))

/-- Coordinate restriction linear equivalence between the extended ternary Golay code
`TauCeti.TernaryGolay.code` and its puncturing `TauCeti.punctureAt code i` at any coordinate
`i : Fin 12`. -/
noncomputable def ternaryGolayEncodingToPunctureAtEquiv (i : Fin 12) :
    TauCeti.TernaryGolay.code ≃ₗ[ZMod 3]
      TauCeti.punctureAt TauCeti.TernaryGolay.code i :=
  punctureAtEquivOfTwoLeHammingMinDist TauCeti.TernaryGolay.code
    (by rw [TauCeti.TernaryGolay.hammingMinDist_code]; decide) i

/-- Coordinate evaluation formula for `ternaryGolayEncodingToPunctureAtEquiv`. -/
@[simp]
theorem ternaryGolayEncodingToPunctureAtEquiv_apply (i : Fin 12)
    (x : TauCeti.TernaryGolay.code) (j : ({i}ᶜ : Set (Fin 12))) :
    (ternaryGolayEncodingToPunctureAtEquiv i x : ({i}ᶜ : Set (Fin 12)) → ZMod 3) j =
      (x : Fin 12 → ZMod 3) j.1 := by
  rfl

/-- Commutative diagram relating `TauCeti.TernaryGolay.encodingEquiv`, coordinate puncturing at
`Fin.last 11`, `ternaryGolayPunctureEquiv`, and `ternaryGolayPuncturedEncodingEquiv`. -/
theorem ternaryGolayPunctureEquiv_comp_encodingEquiv (a : Fin 6 → ZMod 3) :
    ternaryGolayPunctureEquiv
        (ternaryGolayEncodingToPunctureAtEquiv (Fin.last 11)
          (TauCeti.TernaryGolay.encodingEquiv a)) =
      ternaryGolayPuncturedEncodingEquiv a := by
  apply Subtype.ext
  ext j
  rw [ternaryGolayPunctureEquiv_apply, ternaryGolayEncodingToPunctureAtEquiv_apply,
    InformationTheory.TernaryGolay.coe_puncturedCoordEquiv_apply,
    TauCeti.TernaryGolay.encodingEquiv_apply, ternaryGolayPuncturedEncodingEquiv_apply,
    vecMul_puncturedGenerator_eq_castSucc]

/-- Additive-code carrier identities for puncturing and shortening `TauCeti.TernaryGolay.code` at
any coordinate `i : Fin 12`. -/
theorem ternaryGolay_puncture_additiveCarrier_eq (i : Fin 12) :
    (TauCeti.punctureAt TauCeti.TernaryGolay.code i).toAddSubgroup =
        TauCeti.AdditiveCode.puncture TauCeti.TernaryGolay.code.toAddSubgroup ({i}ᶜ) ∧
      (TauCeti.shortenAt TauCeti.TernaryGolay.code i).toAddSubgroup =
        TauCeti.AdditiveCode.shorten TauCeti.TernaryGolay.code.toAddSubgroup ({i}ᶜ) := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.punctureAt_def]
    exact TauCeti.LinearCode.puncture_toAddSubgroup TauCeti.TernaryGolay.code ({i}ᶜ)
  · rw [TauCeti.shortenAt_def]
    exact TauCeti.LinearCode.shorten_toAddSubgroup TauCeti.TernaryGolay.code ({i}ᶜ)

/-- **Ternary Golay puncturing carrier equivalence**: bridges puncturing `TauCeti.TernaryGolay.code`
via `TauCeti.puncture` / `TauCeti.AdditiveCode.puncture` with
`InformationTheory.TernaryGolay.puncturedCode`, `puncturedGenerator`, `puncturedCoordEquiv`, and
`TauCeti.TernaryGolay.encodingEquiv`. -/
theorem ternaryGolay_puncture_carrierEquiv :
    InformationTheory.TernaryGolay.puncturedCode =
        TauCeti.reindex (TauCeti.punctureAt TauCeti.TernaryGolay.code (Fin.last 11))
          InformationTheory.TernaryGolay.puncturedCoordEquiv ∧
      TauCeti.IsPermutationEquivalent InformationTheory.TernaryGolay.puncturedCode
        (TauCeti.punctureAt TauCeti.TernaryGolay.code (Fin.last 11)) ∧
      (TauCeti.punctureAt TauCeti.TernaryGolay.code (Fin.last 11)).toAddSubgroup =
        TauCeti.AdditiveCode.puncture TauCeti.TernaryGolay.code.toAddSubgroup ({Fin.last 11}ᶜ) ∧
      InformationTheory.TernaryGolay.puncturedGenerator.generatedBy =
        InformationTheory.TernaryGolay.puncturedCode ∧
      (∀ a : Fin 6 → ZMod 3, ∀ j : Fin 11,
        (ternaryGolayPunctureEquiv
          (ternaryGolayEncodingToPunctureAtEquiv (Fin.last 11)
            (TauCeti.TernaryGolay.encodingEquiv a)) : Fin 11 → ZMod 3) j =
          (a ᵥ* InformationTheory.TernaryGolay.puncturedGenerator) j) ∧
      (∀ y : Fin 11 → ZMod 3,
        y ∈ InformationTheory.TernaryGolay.puncturedCode ↔
          ∃ a : Fin 6 → ZMod 3, a ᵥ* InformationTheory.TernaryGolay.puncturedGenerator = y) := by
  refine ⟨InformationTheory.TernaryGolay.puncturedCode_def,
    InformationTheory.TernaryGolay.isPermutationEquivalent_puncturedCode,
    (ternaryGolay_puncture_additiveCarrier_eq (Fin.last 11)).1,
    InformationTheory.TernaryGolay.generatedBy_puncturedGenerator,
    fun a j ↦ by
      rw [ternaryGolayPunctureEquiv_comp_encodingEquiv,
        ternaryGolayPuncturedEncodingEquiv_apply],
    fun y ↦ ?_⟩
  rw [← InformationTheory.TernaryGolay.generatedBy_puncturedGenerator, Matrix.mem_generatedBy_iff]

/-- Dual linear equivalence between shortening `TauCeti.TernaryGolay.code` at `Fin.last 11` and the
Euclidean dual of `InformationTheory.TernaryGolay.puncturedCode`. -/
noncomputable def ternaryGolayShortenEquiv :
    TauCeti.shortenAt TauCeti.TernaryGolay.code (Fin.last 11) ≃ₗ[ZMod 3]
      InformationTheory.TernaryGolay.puncturedCode.euclideanDual :=
  TauCeti.permutationCodeEquiv InformationTheory.TernaryGolay.puncturedCoordEquiv.symm (by
    rw [InformationTheory.TernaryGolay.euclideanDual_puncturedCode, TauCeti.reindex_def]
    simp)

/-- Coordinate evaluation formula for `ternaryGolayShortenEquiv`. -/
theorem ternaryGolayShortenEquiv_apply
    (y : TauCeti.shortenAt TauCeti.TernaryGolay.code (Fin.last 11)) (j : Fin 11) :
    (ternaryGolayShortenEquiv y : Fin 11 → ZMod 3) j =
      (y : ({Fin.last 11}ᶜ : Set (Fin 12)) → ZMod 3)
        (InformationTheory.TernaryGolay.puncturedCoordEquiv j) := by
  simp [ternaryGolayShortenEquiv, TauCeti.coe_permutationCodeEquiv_apply]

/-- `ternaryGolayShortenEquiv` preserves Hamming weight. -/
theorem hammingNorm_ternaryGolayShortenEquiv
    (y : TauCeti.shortenAt TauCeti.TernaryGolay.code (Fin.last 11)) :
    hammingNorm (ternaryGolayShortenEquiv y : Fin 11 → ZMod 3) =
      hammingNorm (y : ({Fin.last 11}ᶜ : Set (Fin 12)) → ZMod 3) := by
  have h : (ternaryGolayShortenEquiv y : Fin 11 → ZMod 3) =
      (y : ({Fin.last 11}ᶜ : Set (Fin 12)) → ZMod 3) ∘
        InformationTheory.TernaryGolay.puncturedCoordEquiv :=
    funext (ternaryGolayShortenEquiv_apply y)
  rw [h, Equiv.hammingNorm_comp]

end TernaryGolayCarrierBridge

/-! ### Section 2: Ternary Golay `[11, 6, 5]_3` sphere-packing perfection and dual parameters -/

section TernaryGolaySpherePacking

/-- Explicit radius-`2` ternary Hamming ball volume in length `11`:
`V_3(11, 2) = 1 + 22 + 220 = 243 = 3^5`, yielding `3^6 * (1 + 22 + 220) = 3^11`. -/
theorem hammingBallVolume_ternaryGolay_two :
    TauCeti.hammingBallVolume 3 11 2 = 1 + 22 + 220 ∧
      TauCeti.hammingBallVolume 3 11 2 = 243 ∧
      3 ^ 6 * (1 + 22 + 220) = 3 ^ 11 := by
  have hvol : TauCeti.hammingBallVolume 3 11 2 = 243 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  refine ⟨by omega, hvol, by norm_num⟩

/-- **Ternary Golay `[11, 6, 5]_3` Hamming sphere-packing perfection**: verifies the exact
`[11, 6, 5]_3` parameters, closed-form sphere-packing arithmetic `3^6 * (1 + 22 + 220) = 3^11`,
Hamming ball-volume equality, radius-`2` perfection and covering radius `2` for both
`InformationTheory.TernaryGolay.puncturedCode` and every `TauCeti.punctureAt code i`, together with
the non-perfection and covering radius `3` of the extended `[12, 6, 6]_3` code. -/
theorem ternaryGolay_perfectSpherePacking :
    (Fintype.card (Fin 11),
        Module.finrank (ZMod 3) InformationTheory.TernaryGolay.puncturedCode,
        Set.hammingMinDist
          (InformationTheory.TernaryGolay.puncturedCode : Set (Fin 11 → ZMod 3))) = (11, 6, 5) ∧
      3 ^ 6 * (1 + 22 + 220) = 3 ^ 11 ∧
      Nat.card InformationTheory.TernaryGolay.puncturedCode *
          TauCeti.hammingBallVolume (Fintype.card (ZMod 3)) (Fintype.card (Fin 11)) 2 =
        Fintype.card (ZMod 3) ^ Fintype.card (Fin 11) ∧
      TauCeti.IsPerfectCode
        (InformationTheory.TernaryGolay.puncturedCode : Set (Fin 11 → ZMod 3)) 2 ∧
      TauCeti.coveringRadius
        (InformationTheory.TernaryGolay.puncturedCode : Set (Fin 11 → ZMod 3)) = 2 ∧
      (∀ i : Fin 12,
        TauCeti.IsPerfectCode
          (TauCeti.punctureAt TauCeti.TernaryGolay.code i :
            Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)) 2) ∧
      ¬ TauCeti.IsPerfectCode (TauCeti.TernaryGolay.code : Set (Fin 12 → ZMod 3)) 2 ∧
      TauCeti.coveringRadius (TauCeti.TernaryGolay.code : Set (Fin 12 → ZMod 3)) = 3 :=
  ⟨InformationTheory.TernaryGolay.parameters_puncturedCode,
    by norm_num,
    InformationTheory.TernaryGolay.natCard_puncturedCode_mul_hammingBallVolume_two,
    InformationTheory.TernaryGolay.isPerfectCode_puncturedCode,
    InformationTheory.TernaryGolay.coveringRadius_puncturedCode,
    fun i ↦ TauCeti.TernaryGolay.isPerfectCode_punctureAt_code i,
    TauCeti.TernaryGolay.not_isPerfectCode_code_two,
    TauCeti.TernaryGolay.coveringRadius_code⟩

/-- Unique radius-`2` nearest-codeword decoding for `InformationTheory.TernaryGolay.puncturedCode`,
paired with non-perfection of its `[11, 5, 6]_3` dual code at every radius `t`. -/
theorem ternaryGolay_uniqueDecodingRadius_two :
    (∀ y : Fin 11 → ZMod 3,
        ∃! c, c ∈ InformationTheory.TernaryGolay.puncturedCode ∧ y ∈ TauCeti.hammingBall c 2) ∧
      (∀ t : ℕ,
        ¬ TauCeti.IsPerfectCode
          (InformationTheory.TernaryGolay.puncturedCode.euclideanDual :
            Set (Fin 11 → ZMod 3)) t) :=
  ⟨TauCeti.isPerfectCode_iff_existsUnique.mp
      InformationTheory.TernaryGolay.isPerfectCode_puncturedCode,
    InformationTheory.TernaryGolay.not_isPerfectCode_euclideanDual_puncturedCode⟩

/-- Self-orthogonality, `[11, 5, 6]_3` dual parameters, and Griesmer bound attainment across the
ternary Golay triad (`[12, 6, 6]_3`, `[11, 6, 5]_3`, and `[11, 5, 6]_3`). -/
theorem ternaryGolay_dual_selfOrthogonal_params :
    (Fintype.card (Fin 11),
        Module.finrank (ZMod 3) InformationTheory.TernaryGolay.puncturedCode.euclideanDual,
        Set.hammingMinDist
          (InformationTheory.TernaryGolay.puncturedCode.euclideanDual :
            Set (Fin 11 → ZMod 3))) = (11, 5, 6) ∧
      InformationTheory.TernaryGolay.puncturedCode.euclideanDual ≤
        InformationTheory.TernaryGolay.puncturedCode ∧
      InformationTheory.TernaryGolay.puncturedCode.euclideanDual.IsSelfOrthogonal ∧
      TauCeti.griesmerBound (Fintype.card (ZMod 3))
          (Module.finrank (ZMod 3) InformationTheory.TernaryGolay.puncturedCode)
          (InformationTheory.TernaryGolay.puncturedCode : Set (Fin 11 → ZMod 3)).hammingMinDist =
        Fintype.card (Fin 11) ∧
      TauCeti.griesmerBound (Fintype.card (ZMod 3))
          (Module.finrank (ZMod 3) InformationTheory.TernaryGolay.puncturedCode.euclideanDual)
          (InformationTheory.TernaryGolay.puncturedCode.euclideanDual :
            Set (Fin 11 → ZMod 3)).hammingMinDist =
        Fintype.card (Fin 11) ∧
      TauCeti.griesmerBound (Fintype.card (ZMod 3))
          (Module.finrank (ZMod 3) TauCeti.TernaryGolay.code)
          (TauCeti.TernaryGolay.code : Set (Fin 12 → ZMod 3)).hammingMinDist =
        Fintype.card (Fin 12) :=
  ⟨InformationTheory.TernaryGolay.parameters_euclideanDual_puncturedCode,
    InformationTheory.TernaryGolay.euclideanDual_puncturedCode_le,
    InformationTheory.TernaryGolay.isSelfOrthogonal_euclideanDual_puncturedCode,
    InformationTheory.TernaryGolay.griesmerBound_puncturedCode,
    InformationTheory.TernaryGolay.griesmerBound_euclideanDual_puncturedCode,
    InformationTheory.TernaryGolay.griesmerBound_code⟩

end TernaryGolaySpherePacking

/-! ### Section 3: Binary Golay `[24, 12, 8]_2` → `[23, 12, 7]_2` puncturing bridge -/

section BinaryGolayPunctureBridge

/-- Canonical coordinate equivalence `Fin 23 ≃ {Fin.last 23}ᶜ` for puncturing the extended binary
Golay code at its final coordinate, parallel to
`InformationTheory.TernaryGolay.puncturedCoordEquiv`. -/
def binaryGolayPuncturedCoordEquiv : Fin 23 ≃ ({Fin.last 23}ᶜ : Set (Fin 24)) where
  toFun j := ⟨j.castSucc, Set.mem_compl_singleton_iff.mpr (Fin.castSucc_lt_last j).ne⟩
  invFun k := k.1.castLT (Fin.val_lt_last (Set.mem_compl_singleton_iff.mp k.2))
  left_inv j := by
    ext
    rfl
  right_inv k := by
    apply Subtype.ext
    ext
    rfl

/-- Underlying `Fin 24` coordinate of `binaryGolayPuncturedCoordEquiv j`. -/
theorem coe_binaryGolayPuncturedCoordEquiv_apply (j : Fin 23) :
    (binaryGolayPuncturedCoordEquiv j : Fin 24) = j.castSucc := by
  rfl

/-- Inverse coordinate formula for `binaryGolayPuncturedCoordEquiv`. -/
theorem binaryGolayPuncturedCoordEquiv_symm_apply (k : ({Fin.last 23}ᶜ : Set (Fin 24))) :
    binaryGolayPuncturedCoordEquiv.symm k =
      k.1.castLT (Fin.val_lt_last (Set.mem_compl_singleton_iff.mp k.2)) := by
  rfl

/-- Canonical `Fin 23` realization of the `[23, 12, 7]_2` punctured binary Golay code obtained by
puncturing `TauCeti.BinaryGolay.code` at `Fin.last 23` and reindexing via
`binaryGolayPuncturedCoordEquiv`. -/
noncomputable def binaryGolayPuncturedCode : TauCeti.LinearCode (ZMod 2) (Fin 23) :=
  TauCeti.reindex (TauCeti.punctureAt TauCeti.BinaryGolay.code (Fin.last 23))
    binaryGolayPuncturedCoordEquiv

/-- Definitional equation for `binaryGolayPuncturedCode`. -/
theorem binaryGolayPuncturedCode_def :
    binaryGolayPuncturedCode =
      TauCeti.reindex (TauCeti.punctureAt TauCeti.BinaryGolay.code (Fin.last 23))
        binaryGolayPuncturedCoordEquiv := by
  rfl

/-- Membership characterization of `binaryGolayPuncturedCode`: a length-`23` binary vector lies in
`binaryGolayPuncturedCode` iff it extends to a codeword of `TauCeti.BinaryGolay.code`. -/
theorem mem_binaryGolayPuncturedCode_iff {y : Fin 23 → ZMod 2} :
    y ∈ binaryGolayPuncturedCode ↔
      ∃ x ∈ TauCeti.BinaryGolay.code, ∀ j : Fin 23, x j.castSucc = y j := by
  rw [binaryGolayPuncturedCode_def, TauCeti.mem_reindex]
  constructor
  · rintro ⟨z, hz, hzy⟩
    rcases TauCeti.mem_punctureAt.mp hz with ⟨x, hx, hxz⟩
    exact ⟨x, hx, fun j ↦ (hxz (binaryGolayPuncturedCoordEquiv j)).trans (hzy j)⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨fun k ↦ x k.1, TauCeti.mem_punctureAt.mpr ⟨x, hx, fun _ ↦ rfl⟩, hxy⟩

/-- Canonical `12 × 23` generator matrix for `binaryGolayPuncturedCode`, obtained by deleting the
last column of `TauCeti.BinaryGolay.generator`. -/
def binaryGolayPuncturedGenerator : Matrix (Fin 12) (Fin 23) (ZMod 2) :=
  TauCeti.BinaryGolay.generator.submatrix id Fin.castSucc

/-- Definitional equation for `binaryGolayPuncturedGenerator`. -/
theorem binaryGolayPuncturedGenerator_def :
    binaryGolayPuncturedGenerator =
      TauCeti.BinaryGolay.generator.submatrix id Fin.castSucc := by
  rfl

/-- Entrywise evaluation of `binaryGolayPuncturedGenerator`. -/
@[simp]
theorem binaryGolayPuncturedGenerator_apply (r : Fin 12) (j : Fin 23) :
    binaryGolayPuncturedGenerator r j = TauCeti.BinaryGolay.generator r j.castSucc := by
  rfl

/-- Row-span of `binaryGolayPuncturedGenerator` equals `binaryGolayPuncturedCode`. -/
theorem generatedBy_binaryGolayPuncturedGenerator :
    binaryGolayPuncturedGenerator.generatedBy = binaryGolayPuncturedCode := by
  ext y
  rw [Matrix.mem_generatedBy_iff, mem_binaryGolayPuncturedCode_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a ᵥ* TauCeti.BinaryGolay.generator, ?_, fun j ↦ ?_⟩
    · rw [TauCeti.BinaryGolay.code_def]
      exact Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    · simp [Matrix.vecMul, dotProduct, binaryGolayPuncturedGenerator_apply]
  · rintro ⟨x, hx, hxy⟩
    rw [TauCeti.BinaryGolay.code_def] at hx
    rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    ext j
    simpa [Matrix.vecMul, dotProduct, binaryGolayPuncturedGenerator_apply] using hxy j

/-- Explicit Hamming-isometric linear equivalence between puncturing `TauCeti.BinaryGolay.code` at
`Fin.last 23` and `binaryGolayPuncturedCode`. -/
noncomputable def binaryGolayPunctureEquiv :
    TauCeti.punctureAt TauCeti.BinaryGolay.code (Fin.last 23) ≃ₗ[ZMod 2]
      binaryGolayPuncturedCode :=
  TauCeti.permutationCodeEquiv binaryGolayPuncturedCoordEquiv.symm (by
    rw [binaryGolayPuncturedCode_def, TauCeti.reindex_def]
    simp)

/-- Forward evaluation formula for `binaryGolayPunctureEquiv`. -/
theorem binaryGolayPunctureEquiv_apply
    (y : TauCeti.punctureAt TauCeti.BinaryGolay.code (Fin.last 23)) (j : Fin 23) :
    (binaryGolayPunctureEquiv y : Fin 23 → ZMod 2) j =
      (y : ({Fin.last 23}ᶜ : Set (Fin 24)) → ZMod 2) (binaryGolayPuncturedCoordEquiv j) := by
  simp [binaryGolayPunctureEquiv, TauCeti.coe_permutationCodeEquiv_apply]

/-- Inverse evaluation formula for `binaryGolayPunctureEquiv`. -/
theorem binaryGolayPunctureEquiv_symm_apply
    (z : binaryGolayPuncturedCode) (k : ({Fin.last 23}ᶜ : Set (Fin 24))) :
    (binaryGolayPunctureEquiv.symm z : ({Fin.last 23}ᶜ : Set (Fin 24)) → ZMod 2) k =
      (z : Fin 23 → ZMod 2) (binaryGolayPuncturedCoordEquiv.symm k) := by
  simp [binaryGolayPunctureEquiv, TauCeti.coe_permutationCodeEquiv_symm_apply]

/-- `binaryGolayPunctureEquiv` preserves Hamming weight. -/
theorem hammingNorm_binaryGolayPunctureEquiv
    (y : TauCeti.punctureAt TauCeti.BinaryGolay.code (Fin.last 23)) :
    hammingNorm (binaryGolayPunctureEquiv y : Fin 23 → ZMod 2) =
      hammingNorm (y : ({Fin.last 23}ᶜ : Set (Fin 24)) → ZMod 2) := by
  have h : (binaryGolayPunctureEquiv y : Fin 23 → ZMod 2) =
      (y : ({Fin.last 23}ᶜ : Set (Fin 24)) → ZMod 2) ∘ binaryGolayPuncturedCoordEquiv :=
    funext (binaryGolayPunctureEquiv_apply y)
  rw [h, Equiv.hammingNorm_comp]

/-- Coordinate-restriction linear equivalence between the `[24, 12, 8]_2` extended binary Golay code
and its `[23, 12, 7]_2` puncturing at any coordinate `i : Fin 24`. -/
noncomputable def binaryGolayEncodingToPunctureAtEquiv (i : Fin 24) :
    TauCeti.BinaryGolay.code ≃ₗ[ZMod 2]
      TauCeti.punctureAt TauCeti.BinaryGolay.code i :=
  punctureAtEquivOfTwoLeHammingMinDist TauCeti.BinaryGolay.code
    (by rw [TauCeti.BinaryGolay.hammingMinDist_code]; decide) i

/-- Coordinate evaluation formula for `binaryGolayEncodingToPunctureAtEquiv`. -/
@[simp]
theorem binaryGolayEncodingToPunctureAtEquiv_apply (i : Fin 24)
    (x : TauCeti.BinaryGolay.code) (j : ({i}ᶜ : Set (Fin 24))) :
    (binaryGolayEncodingToPunctureAtEquiv i x : ({i}ᶜ : Set (Fin 24)) → ZMod 2) j =
      (x : Fin 24 → ZMod 2) j.1 := by
  rfl

/-- Additive-code carrier identities for puncturing and shortening `TauCeti.BinaryGolay.code` at
any coordinate `i : Fin 24`. -/
theorem binaryGolay_puncture_additiveCarrier_eq (i : Fin 24) :
    (TauCeti.punctureAt TauCeti.BinaryGolay.code i).toAddSubgroup =
        TauCeti.AdditiveCode.puncture TauCeti.BinaryGolay.code.toAddSubgroup ({i}ᶜ) ∧
      (TauCeti.shortenAt TauCeti.BinaryGolay.code i).toAddSubgroup =
        TauCeti.AdditiveCode.shorten TauCeti.BinaryGolay.code.toAddSubgroup ({i}ᶜ) := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.punctureAt_def]
    exact TauCeti.LinearCode.puncture_toAddSubgroup TauCeti.BinaryGolay.code ({i}ᶜ)
  · rw [TauCeti.shortenAt_def]
    exact TauCeti.LinearCode.shorten_toAddSubgroup TauCeti.BinaryGolay.code ({i}ᶜ)

/-- Shortening `TauCeti.BinaryGolay.code` at any coordinate `i : Fin 24` yields an `11`-dimensional
code of cardinality `2048`. -/
theorem finrank_shortenAt_binaryGolay (i : Fin 24) :
    Module.finrank (ZMod 2) (TauCeti.shortenAt TauCeti.BinaryGolay.code i) = 11 := by
  obtain ⟨x, hx, _, hxi⟩ :=
    TauCeti.BinaryGolay.exists_mem_code_hammingNorm_eq_eight_and_apply_ne_zero i
  have hstep := TauCeti.finrank_shortenAt_add_one_of_exists_ne_zero TauCeti.BinaryGolay.code
    ⟨x, hx, hxi⟩
  rw [TauCeti.BinaryGolay.finrank_code] at hstep
  omega

/-- Every nonzero codeword of `TauCeti.shortenAt TauCeti.BinaryGolay.code i` has Hamming weight
in `{8, 12, 16}`. -/
theorem hammingNorm_mem_shortenAt_binaryGolay {i : Fin 24}
    {y : ({i}ᶜ : Set (Fin 24)) → ZMod 2}
    (hy : y ∈ TauCeti.shortenAt TauCeti.BinaryGolay.code i) :
    hammingNorm y ∈ ({0, 8, 12, 16} : Finset ℕ) := by
  rcases TauCeti.mem_shortenAt.mp hy with ⟨x, hx, hxi, hxy⟩
  have hsplit := TauCeti.hammingNorm_eq_domRestrict_add_domRestrict_compl ({i}ᶜ : Set (Fin 24)) x
  have hrest : ({i}ᶜ : Set (Fin 24)).domRestrict x = y := funext hxy
  have hcompl : (({i}ᶜ : Set (Fin 24))ᶜ).domRestrict x = 0 := by
    ext k
    have hk : k.1 = i := by simpa using k.2
    simp [hk, hxi]
  rw [hrest, hcompl, hammingNorm_zero, add_zero] at hsplit
  have hw := TauCeti.BinaryGolay.hammingNorm_mem hx
  have hle : hammingNorm y ≤ 23 := by
    have hcard : Fintype.card ({i}ᶜ : Set (Fin 24)) = 23 :=
      congrArg Prod.fst (TauCeti.BinaryGolay.parameters_punctureAt_code i)
    exact hammingNorm_le_card_fintype.trans_eq hcard
  rw [← hsplit]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
  omega

/-- **Exact minimum distance of the shortened binary Golay code**: for every coordinate
`i : Fin 24`, `TauCeti.shortenAt TauCeti.BinaryGolay.code i` has minimum Hamming distance `8`,
proved uniformly via the Griesmer bound (`griesmerBound 2 11 12 = 30 > 23`). -/
theorem hammingMinDist_shortenAt_binaryGolay (i : Fin 24) :
    Set.hammingMinDist
      (TauCeti.shortenAt TauCeti.BinaryGolay.code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) =
      8 := by
  let S := TauCeti.shortenAt TauCeti.BinaryGolay.code i
  have hdim : Module.finrank (ZMod 2) S = 11 := finrank_shortenAt_binaryGolay i
  have hne : S ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hne_add : S.toAddSubgroup ≠ ⊥ := by
    intro hbot
    apply hne
    ext x
    change x ∈ S.toAddSubgroup ↔ x = 0
    rw [hbot]
    rfl
  have hge : 8 ≤ Set.hammingMinDist (S : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) := by
    have h := TauCeti.hammingMinDist_le_hammingMinDist_shortenAt TauCeti.BinaryGolay.code i hne
    rwa [TauCeti.BinaryGolay.hammingMinDist_code] at h
  have hle : Set.hammingMinDist (S : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) ≤ 8 := by
    by_contra hgt
    obtain ⟨y, hyS, hy0, hyw⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne_add
    have hymem := hammingNorm_mem_shortenAt_binaryGolay hyS
    have hypos : 0 < hammingNorm y := hammingNorm_pos_iff.mpr hy0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
    have hd12 : 12 ≤ Set.hammingMinDist (S : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) := by
      have hmin :
          hammingNorm y = Set.hammingMinDist (S : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) := hyw
      omega
    have hgries : TauCeti.griesmerBound (Fintype.card (ZMod 2)) (Module.finrank (ZMod 2) S)
        (S : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)).hammingMinDist ≤
        Fintype.card ({i}ᶜ : Set (Fin 24)) :=
      TauCeti.griesmerBound_le_card hne
    have hmono : TauCeti.griesmerBound 2 11 12 ≤
        TauCeti.griesmerBound 2 11 (S : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)).hammingMinDist :=
      TauCeti.griesmerBound_mono_right hd12 2 11
    have h30 : TauCeti.griesmerBound 2 11 12 = 30 := by
      rw [TauCeti.griesmerBound_def]
      decide
    have hcard : Fintype.card ({i}ᶜ : Set (Fin 24)) = 23 :=
      congrArg Prod.fst (TauCeti.BinaryGolay.parameters_punctureAt_code i)
    rw [ZMod.card, hdim, hcard] at hgries
    omega
  exact le_antisymm hle hge

/-- Explicit radius-`3` binary Hamming ball volume in length `23`:
`V_2(23, 3) = 1 + 23 + 253 + 1771 = 2048 = 2^11`, yielding
`2^12 * (1 + 23 + 253 + 1771) = 2^23`. -/
theorem hammingBallVolume_binaryGolay_three :
    TauCeti.hammingBallVolume 2 23 3 = 1 + 23 + 253 + 1771 ∧
      TauCeti.hammingBallVolume 2 23 3 = 2048 ∧
      2 ^ 12 * (1 + 23 + 253 + 1771) = 2 ^ 23 := by
  have hvol : TauCeti.hammingBallVolume 2 23 3 = 2048 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  refine ⟨by omega, hvol, by norm_num⟩

/-- **Binary Golay `[24, 12, 8]_2` → `[23, 12, 7]_2` puncturing, dimension, self-orthogonality, and
sphere-packing parameters**: verifies the extended Type II self-dual `[24, 12, 8]_2` parameters and,
for every deleted coordinate `i : Fin 24`, the punctured `[23, 12, 7]_2` perfection, covering
radius `3`, sphere-packing identity `2^12 * (1 + 23 + 253 + 1771) = 2^23`, and exact `[23, 11, 8]_2`
self-orthogonal shortened dual parameters. -/
theorem binaryGolay_dim_selfOrthogonal_params :
    (Fintype.card (Fin 24),
        Module.finrank (ZMod 2) TauCeti.BinaryGolay.code,
        Set.hammingMinDist (TauCeti.BinaryGolay.code : Set (Fin 24 → ZMod 2))) = (24, 12, 8) ∧
      TauCeti.BinaryGolay.code.IsSelfDual ∧
      TauCeti.BinaryGolay.code.IsSelfOrthogonal ∧
      TauCeti.BinaryCode.IsDoublyEven TauCeti.BinaryGolay.code ∧
      2 ^ 12 * (1 + 23 + 253 + 1771) = 2 ^ 23 ∧
      ∀ i : Fin 24,
        (Fintype.card ({i}ᶜ : Set (Fin 24)),
            Module.finrank (ZMod 2) (TauCeti.punctureAt TauCeti.BinaryGolay.code i),
            Set.hammingMinDist
              (TauCeti.punctureAt TauCeti.BinaryGolay.code i :
                Set (({i}ᶜ : Set (Fin 24)) → ZMod 2))) = (23, 12, 7) ∧
          (TauCeti.punctureAt TauCeti.BinaryGolay.code i).euclideanDual =
            TauCeti.shortenAt TauCeti.BinaryGolay.code i ∧
          (TauCeti.punctureAt TauCeti.BinaryGolay.code i).euclideanDual.IsSelfOrthogonal ∧
          (TauCeti.punctureAt TauCeti.BinaryGolay.code i).euclideanDual ≤
            TauCeti.punctureAt TauCeti.BinaryGolay.code i ∧
          Module.finrank (ZMod 2) (TauCeti.shortenAt TauCeti.BinaryGolay.code i) = 11 ∧
          Nat.card (TauCeti.shortenAt TauCeti.BinaryGolay.code i) = 2048 ∧
          Set.hammingMinDist
            (TauCeti.shortenAt TauCeti.BinaryGolay.code i :
              Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) = 8 ∧
          TauCeti.IsPerfectCode
            (TauCeti.punctureAt TauCeti.BinaryGolay.code i :
              Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) 3 ∧
          TauCeti.coveringRadius
            (TauCeti.punctureAt TauCeti.BinaryGolay.code i :
              Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) = 3 := by
  have hparams24 :
      (Fintype.card (Fin 24), Module.finrank (ZMod 2) TauCeti.BinaryGolay.code,
          Set.hammingMinDist (TauCeti.BinaryGolay.code : Set (Fin 24 → ZMod 2))) = (24, 12, 8) := by
    simp [TauCeti.BinaryGolay.finrank_code, TauCeti.BinaryGolay.hammingMinDist_code]
  have hso24 : TauCeti.BinaryGolay.code.IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff_le, TauCeti.BinaryGolay.euclideanDual_code]
  refine ⟨hparams24, TauCeti.BinaryGolay.isSelfDual_code, hso24,
    TauCeti.BinaryGolay.isDoublyEven_code, by norm_num, fun i ↦ ?_⟩
  have hdual : (TauCeti.punctureAt TauCeti.BinaryGolay.code i).euclideanDual =
      TauCeti.shortenAt TauCeti.BinaryGolay.code i := by
    rw [TauCeti.euclideanDual_punctureAt, TauCeti.BinaryGolay.euclideanDual_code]
  have hdual_le : (TauCeti.punctureAt TauCeti.BinaryGolay.code i).euclideanDual ≤
      TauCeti.punctureAt TauCeti.BinaryGolay.code i := by
    rw [hdual, TauCeti.shortenAt_def, TauCeti.punctureAt_def]
    exact TauCeti.shorten_le_puncture TauCeti.BinaryGolay.code ({i}ᶜ)
  have hdual_so :
      (TauCeti.punctureAt TauCeti.BinaryGolay.code i).euclideanDual.IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff_le, Submodule.euclideanDual_euclideanDual]
    exact hdual_le
  have hdim_short : Module.finrank (ZMod 2) (TauCeti.shortenAt TauCeti.BinaryGolay.code i) = 11 :=
    finrank_shortenAt_binaryGolay i
  have hcard_short : Nat.card (TauCeti.shortenAt TauCeti.BinaryGolay.code i) = 2048 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hdim_short, Nat.card_zmod]
    norm_num
  exact ⟨TauCeti.BinaryGolay.parameters_punctureAt_code i,
    hdual, hdual_so, hdual_le, hdim_short, hcard_short,
    hammingMinDist_shortenAt_binaryGolay i,
    TauCeti.isPerfectCode_punctureAt_binaryGolay i,
    TauCeti.coveringRadius_punctureAt_binaryGolay i⟩

/-- Parameters, radius-`3` Hamming sphere-packing perfection, covering radius `3`, and permutation
equivalence for the canonical `Fin 23` punctured binary Golay code `binaryGolayPuncturedCode`. -/
theorem binaryGolay_puncturedCode_params_and_perfect :
    (Fintype.card (Fin 23),
        Module.finrank (ZMod 2) binaryGolayPuncturedCode,
        Set.hammingMinDist (binaryGolayPuncturedCode : Set (Fin 23 → ZMod 2))) = (23, 12, 7) ∧
      Nat.card binaryGolayPuncturedCode = 4096 ∧
      TauCeti.IsPermutationEquivalent binaryGolayPuncturedCode
        (TauCeti.punctureAt TauCeti.BinaryGolay.code (Fin.last 23)) ∧
      Nat.card binaryGolayPuncturedCode *
          TauCeti.hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin 23)) 3 =
        Fintype.card (ZMod 2) ^ Fintype.card (Fin 23) ∧
      TauCeti.IsPerfectCode (binaryGolayPuncturedCode : Set (Fin 23 → ZMod 2)) 3 ∧
      TauCeti.coveringRadius (binaryGolayPuncturedCode : Set (Fin 23 → ZMod 2)) = 3 ∧
      binaryGolayPuncturedCode.euclideanDual.IsSelfOrthogonal ∧
      Module.finrank (ZMod 2) binaryGolayPuncturedCode.euclideanDual = 11 := by
  have hperm : TauCeti.IsPermutationEquivalent binaryGolayPuncturedCode
      (TauCeti.punctureAt TauCeti.BinaryGolay.code (Fin.last 23)) :=
    TauCeti.isPermutationEquivalent_reindex _ binaryGolayPuncturedCoordEquiv
  have hdim : Module.finrank (ZMod 2) binaryGolayPuncturedCode = 12 := by
    rw [binaryGolayPuncturedCode_def, TauCeti.finrank_reindex,
      TauCeti.BinaryGolay.finrank_punctureAt_code]
  have hcard : Nat.card binaryGolayPuncturedCode = 4096 := by
    rw [hperm.card_eq, TauCeti.BinaryGolay.natCard_punctureAt_code]
  have hdist : Set.hammingMinDist (binaryGolayPuncturedCode : Set (Fin 23 → ZMod 2)) = 7 := by
    rw [binaryGolayPuncturedCode_def, TauCeti.hammingMinDist_reindex,
      TauCeti.BinaryGolay.hammingMinDist_punctureAt_code]
  have hperf : TauCeti.IsPerfectCode (binaryGolayPuncturedCode : Set (Fin 23 → ZMod 2)) 3 :=
    (isPerfectCode_reindex_iff _ binaryGolayPuncturedCoordEquiv 3).mpr
      (TauCeti.isPerfectCode_punctureAt_binaryGolay (Fin.last 23))
  have hcov : TauCeti.coveringRadius (binaryGolayPuncturedCode : Set (Fin 23 → ZMod 2)) = 3 := by
    rw [binaryGolayPuncturedCode_def, coveringRadius_reindex,
      TauCeti.coveringRadius_punctureAt_binaryGolay (Fin.last 23)]
  have hvol :
      Nat.card binaryGolayPuncturedCode *
          TauCeti.hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin 23)) 3 =
        Fintype.card (ZMod 2) ^ Fintype.card (Fin 23) := by
    have h := (TauCeti.isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mp hperf).2
    simpa [Nat.card_coe_set_eq] using h
  have hdual_eq : binaryGolayPuncturedCode.euclideanDual =
      TauCeti.reindex (TauCeti.shortenAt TauCeti.BinaryGolay.code (Fin.last 23))
        binaryGolayPuncturedCoordEquiv := by
    rw [binaryGolayPuncturedCode_def, TauCeti.euclideanDual_reindex,
      TauCeti.euclideanDual_punctureAt, TauCeti.BinaryGolay.euclideanDual_code]
  have hdual_le : binaryGolayPuncturedCode.euclideanDual ≤ binaryGolayPuncturedCode := by
    rw [hdual_eq, binaryGolayPuncturedCode_def]
    refine TauCeti.reindex_mono ?_ binaryGolayPuncturedCoordEquiv
    rw [TauCeti.shortenAt_def, TauCeti.punctureAt_def]
    exact TauCeti.shorten_le_puncture TauCeti.BinaryGolay.code ({Fin.last 23}ᶜ)
  have hdual_so : binaryGolayPuncturedCode.euclideanDual.IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff_le, Submodule.euclideanDual_euclideanDual]
    exact hdual_le
  have hdual_dim : Module.finrank (ZMod 2) binaryGolayPuncturedCode.euclideanDual = 11 := by
    rw [hdual_eq, TauCeti.finrank_reindex, finrank_shortenAt_binaryGolay]
  refine ⟨by simp [hdim, hdist], hcard, hperm, hvol, hperf, hcov, hdual_so, hdual_dim⟩

/-! ### Concrete comparative non-degenerate witness -/

example :
    InformationTheory.TernaryGolay.puncturedGenerator (0 : Fin 6) ∈
        InformationTheory.TernaryGolay.puncturedCode ∧
      hammingNorm (InformationTheory.TernaryGolay.puncturedGenerator (0 : Fin 6)) = 5 ∧
      binaryGolayPuncturedGenerator (0 : Fin 12) ∈ binaryGolayPuncturedCode ∧
      hammingNorm (binaryGolayPuncturedGenerator (0 : Fin 12)) = 11 ∧
      3 ^ 6 * (1 + 22 + 220) = 3 ^ 11 ∧
      2 ^ 12 * (1 + 23 + 253 + 1771) = 2 ^ 23 ∧
      TauCeti.IsPerfectCode
        (InformationTheory.TernaryGolay.puncturedCode : Set (Fin 11 → ZMod 3)) 2 ∧
      TauCeti.IsPerfectCode (binaryGolayPuncturedCode : Set (Fin 23 → ZMod 2)) 3 := by
  have ht_mem : InformationTheory.TernaryGolay.puncturedGenerator (0 : Fin 6) ∈
      InformationTheory.TernaryGolay.puncturedCode := by
    rw [← InformationTheory.TernaryGolay.generatedBy_puncturedGenerator]
    exact Matrix.row_mem_generatedBy InformationTheory.TernaryGolay.puncturedGenerator (0 : Fin 6)
  have ht_wt : hammingNorm (InformationTheory.TernaryGolay.puncturedGenerator (0 : Fin 6)) = 5 := by
    have hrow : InformationTheory.TernaryGolay.puncturedGenerator (0 : Fin 6) =
        ![1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] := by
      ext j
      fin_cases j <;>
        simp [InformationTheory.TernaryGolay.puncturedGenerator_apply,
          TauCeti.TernaryGolay.generator_def]
    rw [hrow]
    decide
  have hb_mem : binaryGolayPuncturedGenerator (0 : Fin 12) ∈ binaryGolayPuncturedCode := by
    rw [← generatedBy_binaryGolayPuncturedGenerator]
    exact Matrix.row_mem_generatedBy binaryGolayPuncturedGenerator (0 : Fin 12)
  have hb_wt : hammingNorm (binaryGolayPuncturedGenerator (0 : Fin 12)) = 11 := by
    have hrow : ∀ j : Fin 23,
        binaryGolayPuncturedGenerator (0 : Fin 12) j =
          if j.val = 0 ∨ 13 ≤ j.val then 1 else 0 := by
      intro j
      rw [binaryGolayPuncturedGenerator_apply]
      by_cases hj : j.val < 12
      · have hcast : j.castSucc = (⟨j.val, hj⟩ : Fin 12).castAdd 12 := by
          ext; rfl
        rw [hcast, TauCeti.BinaryGolay.generator_castAdd]
        by_cases h0 : j.val = 0
        · simp [h0]
        · have hne0 : (0 : Fin 12) ≠ ⟨j.val, hj⟩ := fun h ↦ h0 (congrArg Fin.val h).symm
          have h13 : ¬ 13 ≤ j.val := by omega
          simp [hne0, h0, h13]
      · have hj' : j.val - 12 < 12 := by omega
        have hadd : j.castSucc = (⟨j.val - 12, hj'⟩ : Fin 12).addNat 12 := by
          ext
          simp only [Fin.val_castSucc, Fin.val_addNat]
          omega
        rw [hadd, TauCeti.BinaryGolay.generator_addNat, TauCeti.BinaryGolay.block_apply]
        by_cases h12 : j.val = 12
        · simp [h12]
        · have hne0 : (⟨j.val - 12, hj'⟩ : Fin 12) ≠ 0 := by
            intro h
            have hval : j.val - 12 = 0 := congrArg Fin.val h
            omega
          have h13 : 13 ≤ j.val := by omega
          simp [hne0, h13]
    have heq : binaryGolayPuncturedGenerator (0 : Fin 12) =
        fun j : Fin 23 ↦ if j.val = 0 ∨ 13 ≤ j.val then (1 : ZMod 2) else 0 :=
      funext hrow
    rw [heq]
    decide
  exact ⟨ht_mem, ht_wt, hb_mem, hb_wt, by norm_num, by norm_num,
    InformationTheory.TernaryGolay.isPerfectCode_puncturedCode,
    binaryGolay_puncturedCode_params_and_perfect.2.2.2.2.1⟩

end BinaryGolayPunctureBridge

end PaperLib.InformationTheory.SourceCoding
