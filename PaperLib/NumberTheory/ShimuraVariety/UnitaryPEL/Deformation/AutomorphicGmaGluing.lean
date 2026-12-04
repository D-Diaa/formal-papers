/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.DvrDualLength
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.ExtensionCocycle
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.GeneralizedMatrixAlgebra
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.OffDiagQuotient
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.PeirceIdempotents
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.TiledMatrixAlgebra
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedPairingCarriers

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global Polarized Automorphic GMA Gluing

This module constructs faithful conjugate-self-dual (CSD) generalized matrix algebras (GMAs)
attached to global polarized automorphic gluing data over discrete valuation rings, operating
directly on `PaperLib.NumberTheory.Automorphic.CongruenceIdeal` and
`PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedPairingCore`
(Bellaïche--Chenevier 2009, Ch. 1 §§1.3--1.8 and Ch. 7--8; Shin 2011; Caraiani 2012; Tate 1962),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Pure-Data Gluing Datum & Path-Depth Combinatorics**:
   * `AutomorphicGmaGluingDatum`: pure-data record carrying the residual prime `p`, block count
     `r_p`, off-diagonal tiling ideal lengths `a_{ij}`, and CSD block involution `τ`.
   * `IsAdmissibleGluingDatum`, `pairIdealLength`, `totalOffDiagLength`, `offDiagPairs`,
     `minPairIdealLength`, and `offDiagPathDepth`: standalone admissibility predicate (covering all
     primes including `p = 2`) and exact DVR exponent invariants.
2. **Glued Tiled GMA, Exact Ideal Colengths, and Polarized CSD Anti-Involution**:
   * `gluedTiledAlgebra`, `gluedGma`, `gluedGma_pairIdeal_eq`,
     `gluedGma_totalReducibilityIdeal_eq`, `gluedGma_totalReducibilityIdeal_le`,
     `gluedGma_length_pairIdeal_eq`, `gluedGma_length_totalReducibilityIdeal_eq`, and
     `gluedGma_kerSubmodule_eq_bot`.
   * `IsCsdAntiInvolution`, `IsCsdGmaRep`, `csdAntiInvolution`,
     `isCsdAntiInvolution_csdAntiInvolution`, `CuspidalBlockIdx`, `AbelianBlockIdx`,
     `gluedCsdBlockRep`, and `faithfulCsdGma_from_polarizedCuspidal_and_abelianBlocks`.
   * `gluedBaseChangeRep`, `csdPolarizedBilinForm`, and `isSignedPolarized_csdPolarizedBilinForm`:
     exact bridge to `PolarizedPairingCore.PolarizedBilinForm` over any base-changed field.
3. **Off-Diagonal Quotient Lengths, Bellaïche--Chenevier Selmer Bounds, Realizations & Sharpness**:
   * `gluedOffDiagQuotEquiv`, `length_gluedOffDiagQuot_eq`, and
     `offDiagPathDepth_le_twistedSelmer_length`.
   * Closed `0`-binder `ℤ_[5]` realizations (`sampleThreeBlockDatum`,
     `sampleThreeBlock_padicFive_ground_realization`, `sampleThreeBlockUnipotentRep`,
     `sampleThreeBlock_unipotent_csdRep_ground`) and drop-one sharpness counterexamples.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009), MR2656025.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173** (2011), no. 3, 1645--1741, MR2776364.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. **161** (2012), no. 12, 2311--2413, MR2972460.
* J. Tate, *Duality theorems in Galois cohomology over number fields*,
  Proc. Internat. Congr. Mathematicians (Stockholm, 1962), 288--295, MR0175892.
-/

public section

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AutomorphicGmaGluing

open scoped BigOperators PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedPairingCore

/-! ### Section 1: Pure-Data Gluing Datum and Admissibility Predicates -/

section GluingDatum

/-- Pure-data global polarized automorphic GMA gluing packet at a prime `p`, recording the residual
block count `r_p`, off-diagonal tiling ideal lengths `a_{ij} = len(𝒪 / A_{ij})`, and the
conjugate-self-dual block involution `τ`. -/
@[ext]
structure AutomorphicGmaGluingPacket where
  /-- Residual prime `p` of the coefficient ring. -/
  prime : ℕ
  /-- Number of residual irreducible Jordan--Hölder blocks `r_p`. -/
  blockCount : ℕ
  /-- Off-diagonal ideal valuation length `a_{ij} = len(𝒪 / A_{ij})` for each block pair `(i, j)`.
  -/
  offDiagIdealLength : Fin blockCount → Fin blockCount → ℕ
  /-- Conjugate-self-dual block pairing involution `τ : Fin blockCount → Fin blockCount`. -/
  csdInvolution : Fin blockCount → Fin blockCount

/-- Canonical alias for `AutomorphicGmaGluingPacket` providing the public gluing-datum carrier. -/
abbrev AutomorphicGmaGluingDatum := AutomorphicGmaGluingPacket

/-- Standalone admissibility predicate for `AutomorphicGmaGluingDatum`: prime `p` (including
`p = 2`), at least two blocks (`2 ≤ r_p`), involutive CSD block pairing `τ`, zero diagonal
valuations (`a_{ii} = 0`), subadditive tiling exponents (`a_{ik} ≤ a_{ij} + a_{jk}`), and CSD
anti-transpose tiling symmetry (`a_{τ j, τ i} = a_{i j}`). -/
@[expose]
def IsAdmissibleGluingDatum (D : AutomorphicGmaGluingDatum) : Prop :=
  D.prime.Prime ∧
    2 ≤ D.blockCount ∧
    Function.Involutive D.csdInvolution ∧
    (∀ i : Fin D.blockCount, D.offDiagIdealLength i i = 0) ∧
    (∀ i j k : Fin D.blockCount,
      D.offDiagIdealLength i k ≤ D.offDiagIdealLength i j + D.offDiagIdealLength j k) ∧
    (∀ i j : Fin D.blockCount,
      D.offDiagIdealLength (D.csdInvolution j) (D.csdInvolution i) = D.offDiagIdealLength i j)

/-- Off-diagonal pairing ideal exponent `a_{ij} + a_{ji}` attached to `(i, j)`. -/
@[expose]
def pairIdealLength (D : AutomorphicGmaGluingDatum) (i j : Fin D.blockCount) : ℕ :=
  D.offDiagIdealLength i j + D.offDiagIdealLength j i

/-- Definitional unfolding of `pairIdealLength`. -/
theorem pairIdealLength_def (D : AutomorphicGmaGluingDatum) (i j : Fin D.blockCount) :
    pairIdealLength D i j = D.offDiagIdealLength i j + D.offDiagIdealLength j i := rfl

/-- Symmetry of `pairIdealLength` in `(i, j)`. -/
theorem pairIdealLength_symm (D : AutomorphicGmaGluingDatum) (i j : Fin D.blockCount) :
    pairIdealLength D i j = pairIdealLength D j i := Nat.add_comm _ _

/-- Invariance of `pairIdealLength` under the CSD block involution `D.csdInvolution`. -/
@[simp]
theorem pairIdealLength_csdInvolution {D : AutomorphicGmaGluingDatum}
    (hD : IsAdmissibleGluingDatum D) (i j : Fin D.blockCount) :
    pairIdealLength D (D.csdInvolution i) (D.csdInvolution j) = pairIdealLength D i j := by
  have hsym := hD.2.2.2.2.2
  rw [pairIdealLength, pairIdealLength, hsym j i, hsym i j, Nat.add_comm]

/-- Sum of all tiling ideal lengths `∑ i, ∑ j, a_{ij}` (equal to the off-diagonal sum when
`a_{ii} = 0`). -/
@[expose]
def totalOffDiagLength (D : AutomorphicGmaGluingDatum) : ℕ :=
  ∑ i : Fin D.blockCount, ∑ j : Fin D.blockCount, D.offDiagIdealLength i j

/-- Definitional unfolding of `totalOffDiagLength`. -/
theorem totalOffDiagLength_def (D : AutomorphicGmaGluingDatum) :
    totalOffDiagLength D =
      ∑ i : Fin D.blockCount, ∑ j : Fin D.blockCount, D.offDiagIdealLength i j := rfl

/-- Finset of distinct ordered block pairs `(i, j)` with `i ≠ j`. -/
@[expose]
def offDiagPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  Finset.univ.filter fun p : Fin r × Fin r => p.1 ≠ p.2

/-- Nonemptiness of `offDiagPairs r` whenever `2 ≤ r`. -/
theorem offDiagPairs_nonempty {r : ℕ} (hr : 2 ≤ r) : (offDiagPairs r).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [offDiagPairs, Fin.ext_iff]

/-- Minimal off-diagonal pairing ideal exponent `min_{i ≠ j} (a_{ij} + a_{ji})`, governing the
total reducibility ideal over a DVR (set to `0` when `blockCount < 2`). -/
@[expose]
def minPairIdealLength (D : AutomorphicGmaGluingDatum) : ℕ :=
  if h : (offDiagPairs D.blockCount).Nonempty then
    (offDiagPairs D.blockCount).inf' h fun p => pairIdealLength D p.1 p.2
  else
    0

/-- `minPairIdealLength D` bounds `pairIdealLength D i j` from below for every `i ≠ j`. -/
theorem minPairIdealLength_le {D : AutomorphicGmaGluingDatum} {i j : Fin D.blockCount}
    (hij : i ≠ j) : minPairIdealLength D ≤ pairIdealLength D i j := by
  have hmem : (i, j) ∈ offDiagPairs D.blockCount := by simp [offDiagPairs, hij]
  have hne : (offDiagPairs D.blockCount).Nonempty := ⟨(i, j), hmem⟩
  simp only [minPairIdealLength, hne, ↓reduceDIte]
  exact Finset.inf'_le (f := fun p : Fin D.blockCount × Fin D.blockCount =>
    pairIdealLength D p.1 p.2) hmem

/-- Whenever `2 ≤ D.blockCount`, some off-diagonal pair `(i, j)` attains `minPairIdealLength D`. -/
theorem exists_pairIdealLength_eq_minPairIdealLength {D : AutomorphicGmaGluingDatum}
    (hr : 2 ≤ D.blockCount) :
    ∃ i j : Fin D.blockCount, i ≠ j ∧ pairIdealLength D i j = minPairIdealLength D := by
  have hne : (offDiagPairs D.blockCount).Nonempty := offDiagPairs_nonempty hr
  simp only [minPairIdealLength, hne, ↓reduceDIte]
  obtain ⟨⟨i, j⟩, hmem, hEq⟩ := Finset.exists_mem_eq_inf' hne
    (fun p : Fin D.blockCount × Fin D.blockCount => pairIdealLength D p.1 p.2)
  exact ⟨i, j, (Finset.mem_filter.mp hmem).2, hEq.symm⟩

/-- Exact Bellaïche--Chenevier intermediate-path depth
`min(m, min_{k ∉ {i, j}} (a_{ik} + a_{kj} - a_{ij}))` governing the DVR length of the
off-diagonal extension quotient `M_{ij} / J_{ij}(E, (ϖ^m))`. -/
@[expose]
def offDiagPathDepth (D : AutomorphicGmaGluingDatum) (m : ℕ) (i j : Fin D.blockCount) : ℕ :=
  (Finset.univ.filter fun k : Fin D.blockCount => k ≠ i ∧ k ≠ j).fold min m
    (fun k => D.offDiagIdealLength i k + D.offDiagIdealLength k j - D.offDiagIdealLength i j)

private theorem fold_min_le_init {α : Type*} (s : Finset α) (m : ℕ) (f : α → ℕ) :
    s.fold min m f ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.fold_insert ha]; exact (min_le_right _ _).trans ih

private theorem fold_min_le_of_mem {α : Type*} (s : Finset α) (m : ℕ) (f : α → ℕ)
    {a : α} (ha : a ∈ s) : s.fold min m f ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty a ha).elim
  | insert b t hb ih =>
      rw [Finset.fold_insert hb]
      rcases Finset.mem_insert.mp ha with rfl | hat
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hat)

private theorem fold_min_eq_init_or_exists_mem {α : Type*} (s : Finset α) (m : ℕ) (f : α → ℕ) :
    s.fold min m f = m ∨ ∃ a ∈ s, s.fold min m f = f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert b t hb ih =>
      rw [Finset.fold_insert hb]
      rcases le_total (f b) (t.fold min m f) with hle | hle
      · exact Or.inr ⟨b, Finset.mem_insert_self b t, min_eq_left hle⟩
      · rw [min_eq_right hle]
        exact ih.elim Or.inl fun ⟨a, hat, heq⟩ => Or.inr ⟨a, Finset.mem_insert_of_mem hat, heq⟩

/-- `offDiagPathDepth D m i j` never exceeds the congruence modulus depth `m`. -/
theorem offDiagPathDepth_le_modulus (D : AutomorphicGmaGluingDatum) (m : ℕ)
    (i j : Fin D.blockCount) : offDiagPathDepth D m i j ≤ m := fold_min_le_init _ m _

/-- For every intermediate block `k ∉ {i, j}`, `offDiagPathDepth D m i j` is bounded above by the
two-step path excess `a_{ik} + a_{kj} - a_{ij}`. -/
theorem offDiagPathDepth_le_intermediate (D : AutomorphicGmaGluingDatum) (m : ℕ)
    {i j k : Fin D.blockCount} (hki : k ≠ i) (hkj : k ≠ j) :
    offDiagPathDepth D m i j ≤
      D.offDiagIdealLength i k + D.offDiagIdealLength k j - D.offDiagIdealLength i j :=
  fold_min_le_of_mem _ m _ (by simp [hki, hkj])

/-- Attainment dichotomy: `offDiagPathDepth D m i j` equals either `m` or the exact excess
`a_{ik} + a_{kj} - a_{ij}` for some intermediate block `k ∉ {i, j}`. -/
theorem offDiagPathDepth_eq_modulus_or_exists_intermediate (D : AutomorphicGmaGluingDatum)
    (m : ℕ) (i j : Fin D.blockCount) :
    offDiagPathDepth D m i j = m ∨
      ∃ k : Fin D.blockCount, k ≠ i ∧ k ≠ j ∧
        offDiagPathDepth D m i j =
          D.offDiagIdealLength i k + D.offDiagIdealLength k j - D.offDiagIdealLength i j := by
  rcases fold_min_eq_init_or_exists_mem
      (Finset.univ.filter fun k : Fin D.blockCount => k ≠ i ∧ k ≠ j) m
      (fun k => D.offDiagIdealLength i k + D.offDiagIdealLength k j - D.offDiagIdealLength i j)
    with heq | ⟨k, hk, heq⟩
  · exact Or.inl heq
  · exact Or.inr ⟨k, (Finset.mem_filter.mp hk).2.1, (Finset.mem_filter.mp hk).2.2, heq⟩

/-- In rank `2` (`D.blockCount = 2`), no intermediate block `k ∉ {i, j}` exists, so
`offDiagPathDepth D m i j = m` for every `i ≠ j`. -/
theorem offDiagPathDepth_rankTwo {D : AutomorphicGmaGluingDatum} (h2 : D.blockCount = 2)
    (m : ℕ) {i j : Fin D.blockCount} (hij : i ≠ j) : offDiagPathDepth D m i j = m := by
  have hemp : (Finset.univ.filter fun k : Fin D.blockCount => k ≠ i ∧ k ≠ j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k _ h
    have hi : i.1 < 2 := h2 ▸ i.2; have hj : j.1 < 2 := h2 ▸ j.2; have hk : k.1 < 2 := h2 ▸ k.2
    have h1 : k.1 ≠ i.1 := fun he => h.1 (Fin.ext he)
    have h2' : k.1 ≠ j.1 := fun he => h.2 (Fin.ext he)
    have h3 : i.1 ≠ j.1 := fun he => hij (Fin.ext he)
    omega
  simp [offDiagPathDepth, hemp]

end GluingDatum

/-! ### Section 2: Glued Tiled Ideal GMA over a DVR and Exact Colength Formulas -/

section GluedTiledGma

private lemma span_pow_mul_span_pow {R : Type*} [CommRing R] (ϖ : R) (a b : ℕ) :
    Ideal.span {ϖ ^ a} * Ideal.span {ϖ ^ b} = Ideal.span {ϖ ^ (a + b)} := by
  rw [Ideal.span_singleton_mul_span_singleton, pow_add]

private lemma span_pow_le_span_pow {R : Type*} [CommRing R] (ϖ : R) {a b : ℕ} (h : b ≤ a) :
    Ideal.span {ϖ ^ a} ≤ Ideal.span {ϖ ^ b} := by
  rw [Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow ϖ h

/-- Structural tiled ideal algebra `T(D)` over `𝒪` attached to an admissible
`AutomorphicGmaGluingDatum` `D` and parameter `ϖ : 𝒪`, with corner ideal
`T.tile i j = Ideal.span {ϖ ^ D.offDiagIdealLength i j}`. -/
@[expose]
def gluedTiledAlgebra (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪) (D : AutomorphicGmaGluingDatum)
    (hD : IsAdmissibleGluingDatum D) : TiledIdealAlgebra 𝒪 D.blockCount where
  tile i j := Ideal.span {ϖ ^ D.offDiagIdealLength i j}
  tile_diag i := by rw [hD.2.2.2.1 i, pow_zero, Ideal.span_singleton_one]
  tile_mul_le i j k := by
    rw [span_pow_mul_span_pow]
    exact span_pow_le_span_pow ϖ (hD.2.2.2.2.1 i j k)

/-- Generalized matrix algebra `E(D) = tiledGma (gluedTiledAlgebra 𝒪 ϖ D hD)` attached to an
admissible gluing datum `D`. -/
abbrev gluedGma (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪) (D : AutomorphicGmaGluingDatum)
    (hD : IsAdmissibleGluingDatum D) :=
  tiledGma (gluedTiledAlgebra 𝒪 ϖ D hD)

/-- Exact pairing ideal formula `(gluedGma 𝒪 ϖ D hD).pairIdeal i j = (ϖ ^ pairIdealLength D i j)`.
-/
@[simp]
theorem gluedGma_pairIdeal_eq (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪) (D : AutomorphicGmaGluingDatum)
    (hD : IsAdmissibleGluingDatum D) (i j : Fin D.blockCount) :
    (gluedGma 𝒪 ϖ D hD).pairIdeal i j = Ideal.span {ϖ ^ pairIdealLength D i j} := by
  rw [tiledGma_pairIdeal]
  exact span_pow_mul_span_pow ϖ (D.offDiagIdealLength i j) (D.offDiagIdealLength j i)

/-- Exact total reducibility ideal formula
`(gluedGma 𝒪 ϖ D hD).totalReducibilityIdeal = (ϖ ^ minPairIdealLength D)` for any admissible
gluing datum `D`. -/
@[simp]
theorem gluedGma_totalReducibilityIdeal_eq (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D) :
    (gluedGma 𝒪 ϖ D hD).totalReducibilityIdeal = Ideal.span {ϖ ^ minPairIdealLength D} := by
  rw [tiledGma_totalReducibilityIdeal]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_
    change Ideal.span {ϖ ^ D.offDiagIdealLength i j} *
      Ideal.span {ϖ ^ D.offDiagIdealLength j i} ≤ _
    rw [span_pow_mul_span_pow]
    exact span_pow_le_span_pow ϖ (minPairIdealLength_le hij)
  · obtain ⟨i, j, hij, hEq⟩ := exists_pairIdealLength_eq_minPairIdealLength hD.2.1
    rw [← hEq, pairIdealLength, ← span_pow_mul_span_pow]
    exact le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le hij le_rfl))

/-- Containment `(gluedGma 𝒪 ϖ D hD).totalReducibilityIdeal ≤ Ideal.span {ϖ ^ m}` whenever
`m ≤ minPairIdealLength D`. -/
theorem gluedGma_totalReducibilityIdeal_le (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    {m : ℕ} (hm : m ≤ minPairIdealLength D) :
    (gluedGma 𝒪 ϖ D hD).totalReducibilityIdeal ≤ Ideal.span {ϖ ^ m} := by
  rw [gluedGma_totalReducibilityIdeal_eq]
  exact span_pow_le_span_pow ϖ hm

/-- Exact DVR pairing-ideal quotient length:
`Module.length 𝒪 (𝒪 ⧸ (gluedGma 𝒪 ϖ D hD).pairIdeal i j) = pairIdealLength D i j`. -/
theorem gluedGma_length_pairIdeal_eq {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D) (i j : Fin D.blockCount) :
    Module.length 𝒪 (𝒪 ⧸ (gluedGma 𝒪 ϖ D hD).pairIdeal i j) = (pairIdealLength D i j : ℕ∞) := by
  rw [gluedGma_pairIdeal_eq, dvr_length_quotient_pow_uniformizer hϖ]

/-- Exact DVR total-reducibility-ideal quotient length:
`Module.length 𝒪 (𝒪 ⧸ (gluedGma 𝒪 ϖ D hD).totalReducibilityIdeal) = minPairIdealLength D`. -/
theorem gluedGma_length_totalReducibilityIdeal_eq {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D) :
    Module.length 𝒪 (𝒪 ⧸ (gluedGma 𝒪 ϖ D hD).totalReducibilityIdeal) =
      (minPairIdealLength D : ℕ∞) := by
  rw [gluedGma_totalReducibilityIdeal_eq, dvr_length_quotient_pow_uniformizer hϖ]

/-- **Trace Faithfulness of `gluedGma`**: over any integral domain `𝒪` with nonzero parameter
`ϖ ≠ 0`, the central trace pseudorepresentation `gmaPseudorep (gluedGma 𝒪 ϖ D hD)` has trivial
trace kernel `kerSubmodule = ⊥`. -/
theorem gluedGma_kerSubmodule_eq_bot {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    {ϖ : 𝒪} (hϖ : ϖ ≠ 0) (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D) :
    (gmaPseudorep (gluedGma 𝒪 ϖ D hD)).kerSubmodule = ⊥ := by
  apply tiledGma_kerSubmodule_eq_bot_of_regular
  intro i j
  refine ⟨ϖ ^ D.offDiagIdealLength j i, Ideal.mem_span_singleton_self _, fun x hx => ?_⟩
  exact (mul_eq_zero.mp hx).resolve_right (pow_ne_zero _ hϖ)

end GluedTiledGma

/-! ### Section 3: Polarized CSD Anti-Involution and Block Gluing -/

section PolarizedCsdGluing

/-- Predicate expressing that an `R`-linear endomorphism `σ` of `GmaElem E` is a unital,
anti-multiplicative, involutive, trace-preserving anti-involution. -/
@[expose]
def IsCsdAntiInvolution {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (σ : GmaElem E →ₗ[R] GmaElem E) : Prop :=
  σ 1 = 1 ∧
    (∀ x y : GmaElem E, σ (x * y) = σ y * σ x) ∧
    (∀ x : GmaElem E, σ (σ x) = x) ∧
    (∀ x : GmaElem E, gmaTrace E (σ x) = gmaTrace E x)

/-- Predicate expressing that a GMA representation `ρ : GmaRepHom E G` is conjugate-self-dual
with respect to `(σ, c, μ)`: `ρ(c(g)) = μ(g) • σ(ρ(g⁻¹))` for every `g : G`. -/
@[expose]
def IsCsdGmaRep {R G : Type*} [CommRing R] [Group G] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (σ : GmaElem E →ₗ[R] GmaElem E)
    (c : G →* G) (μ : G →* Rˣ) (ρ : GmaRepHom E G) : Prop :=
  ∀ g : G, ρ.rho (c g) = (μ g).val • σ (ρ.rho g⁻¹)

/-- Explicit polarized anti-involution `σ(X)_{i,j} = s_i s_j⁻¹ X_{τ j, τ i}` on
`GmaElem (gluedGma 𝒪 ϖ D hD)` attached to a CSD sign vector `s : Fin D.blockCount → 𝒪ˣ`. -/
@[expose]
def csdAntiInvolution (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪) (D : AutomorphicGmaGluingDatum)
    (hD : IsAdmissibleGluingDatum D) (s : Fin D.blockCount → 𝒪ˣ) :
    GmaElem (gluedGma 𝒪 ϖ D hD) →ₗ[𝒪] GmaElem (gluedGma 𝒪 ϖ D hD) where
  toFun x :=
    ⟨fun i j =>
      ⟨(s i).val * (s j).inv * (x.entry (D.csdInvolution j) (D.csdInvolution i)).1, by
        have hsym := hD.2.2.2.2.2 i j
        have hx : (x.entry (D.csdInvolution j) (D.csdInvolution i)).1 ∈
            Ideal.span {ϖ ^ D.offDiagIdealLength i j} := by
          simpa [gluedTiledAlgebra, hsym] using
            (x.entry (D.csdInvolution j) (D.csdInvolution i)).2
        exact Ideal.mul_mem_left _ _ hx⟩⟩
  map_add' x y := by
    apply GmaElem.entry_ext; intro i j; apply Subtype.ext
    change (s i).val * (s j).inv *
        ((x.entry (D.csdInvolution j) (D.csdInvolution i)).1 +
         (y.entry (D.csdInvolution j) (D.csdInvolution i)).1) =
      (s i).val * (s j).inv * (x.entry (D.csdInvolution j) (D.csdInvolution i)).1 +
      (s i).val * (s j).inv * (y.entry (D.csdInvolution j) (D.csdInvolution i)).1
    ring
  map_smul' r x := by
    apply GmaElem.entry_ext; intro i j; apply Subtype.ext
    change (s i).val * (s j).inv *
        (r * (x.entry (D.csdInvolution j) (D.csdInvolution i)).1) =
      r * ((s i).val * (s j).inv * (x.entry (D.csdInvolution j) (D.csdInvolution i)).1)
    ring

/-- Entrywise evaluation of `csdAntiInvolution` after embedding into matrices. -/
theorem tiledToMatrix_csdAntiInvolution (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    (s : Fin D.blockCount → 𝒪ˣ) (x : GmaElem (gluedGma 𝒪 ϖ D hD))
    (i j : Fin D.blockCount) :
    tiledToMatrixAlgHom (gluedTiledAlgebra 𝒪 ϖ D hD) (csdAntiInvolution 𝒪 ϖ D hD s x) i j =
      (s i).val * (s j).inv *
        tiledToMatrixAlgHom (gluedTiledAlgebra 𝒪 ϖ D hD) x
          (D.csdInvolution j) (D.csdInvolution i) :=
  rfl

/-- Under sign compatibility `∀ i, s (τ i) = ε * s i`, `csdAntiInvolution 𝒪 ϖ D hD s` is a
unital, anti-multiplicative, involutive, trace-preserving CSD anti-involution on `gluedGma`. -/
theorem isCsdAntiInvolution_csdAntiInvolution (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    (s : Fin D.blockCount → 𝒪ˣ) (ε : 𝒪ˣ)
    (hs : ∀ i : Fin D.blockCount, s (D.csdInvolution i) = ε * s i) :
    IsCsdAntiInvolution (gluedGma 𝒪 ϖ D hD) (csdAntiInvolution 𝒪 ϖ D hD s) := by
  have hτ : Function.Involutive D.csdInvolution := hD.2.2.1
  let T := gluedTiledAlgebra 𝒪 ϖ D hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply tiledToMatrixAlgHom_injective T
    ext i j
    rw [tiledToMatrix_csdAntiInvolution, map_one]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq, mul_one, Units.val_inv]
    · have hne : D.csdInvolution j ≠ D.csdInvolution i := fun h => hij (hτ.injective h).symm
      rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hij, mul_zero]
  · intro x y
    apply tiledToMatrixAlgHom_injective T
    ext i j
    rw [tiledToMatrix_csdAntiInvolution, map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply]
    have hsum :
        (∑ k : Fin D.blockCount,
          tiledToMatrixAlgHom T (csdAntiInvolution 𝒪 ϖ D hD s y) i k *
            tiledToMatrixAlgHom T (csdAntiInvolution 𝒪 ϖ D hD s x) k j) =
        ∑ k : Fin D.blockCount,
          (s i).val * (s j).inv *
            (tiledToMatrixAlgHom T x (D.csdInvolution j) (D.csdInvolution k) *
              tiledToMatrixAlgHom T y (D.csdInvolution k) (D.csdInvolution i)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tiledToMatrix_csdAntiInvolution, tiledToMatrix_csdAntiInvolution]
      calc
        ((s i).val * (s k).inv * tiledToMatrixAlgHom T y (D.csdInvolution k) (D.csdInvolution i)) *
          ((s k).val * (s j).inv * tiledToMatrixAlgHom T x (D.csdInvolution j) (D.csdInvolution k))
            = (s i).val * ((s k).inv * (s k).val) * (s j).inv *
              (tiledToMatrixAlgHom T x (D.csdInvolution j) (D.csdInvolution k) *
                tiledToMatrixAlgHom T y (D.csdInvolution k) (D.csdInvolution i)) := by ring
        _ = (s i).val * (s j).inv *
              (tiledToMatrixAlgHom T x (D.csdInvolution j) (D.csdInvolution k) *
                tiledToMatrixAlgHom T y (D.csdInvolution k) (D.csdInvolution i)) := by
            rw [Units.inv_val, mul_one]
    rw [hsum, ← Finset.mul_sum]
    congr 1
    exact (Equiv.sum_comp hτ.toPerm fun k =>
      tiledToMatrixAlgHom T x (D.csdInvolution j) k *
        tiledToMatrixAlgHom T y k (D.csdInvolution i)).symm
  · intro x
    apply tiledToMatrixAlgHom_injective T
    ext i j
    rw [tiledToMatrix_csdAntiInvolution, tiledToMatrix_csdAntiInvolution, hτ i, hτ j]
    have hsj : (s (D.csdInvolution j)).val = ε.val * (s j).val := congrArg Units.val (hs j)
    have hinv_i : (s (D.csdInvolution i)).inv = ε.inv * (s i).inv := by
      have : (s (D.csdInvolution i))⁻¹ = ε⁻¹ * (s i)⁻¹ := by rw [hs i, mul_inv_rev, mul_comm]
      exact congrArg Units.val this
    rw [hsj, hinv_i]
    calc
      (s i).val * (s j).inv * (ε.val * (s j).val * (ε.inv * (s i).inv) *
            tiledToMatrixAlgHom T x i j)
          = ((s i).val * (s i).inv) * ((s j).inv * (s j).val) * (ε.val * ε.inv) *
              tiledToMatrixAlgHom T x i j := by ring
      _ = tiledToMatrixAlgHom T x i j := by
            rw [Units.val_inv, Units.inv_val, Units.val_inv, one_mul, one_mul, one_mul]
  · intro x
    rw [gmaTrace_tiledGma, gmaTrace_tiledGma, Matrix.trace, Matrix.trace]
    have hdiag :
        (∑ i : Fin D.blockCount,
          Matrix.diag (tiledToMatrixAlgHom T (csdAntiInvolution 𝒪 ϖ D hD s x)) i) =
        ∑ i : Fin D.blockCount, Matrix.diag (tiledToMatrixAlgHom T x) (D.csdInvolution i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (s i).val * (s i).inv *
          tiledToMatrixAlgHom T x (D.csdInvolution i) (D.csdInvolution i) =
        tiledToMatrixAlgHom T x (D.csdInvolution i) (D.csdInvolution i)
      rw [Units.val_inv, one_mul]
    rw [hdiag]
    exact Equiv.sum_comp hτ.toPerm (Matrix.diag (tiledToMatrixAlgHom T x))

/-- Subtype of cuspidal block indices selected by `isCuspidal : Fin r → Bool`. -/
abbrev CuspidalBlockIdx {r : ℕ} (isCuspidal : Fin r → Bool) : Type :=
  { i : Fin r // isCuspidal i = true }

/-- Subtype of abelian block indices selected by `isCuspidal : Fin r → Bool`. -/
abbrev AbelianBlockIdx {r : ℕ} (isCuspidal : Fin r → Bool) : Type :=
  { i : Fin r // isCuspidal i = false }

private def gluedBlockEntry {𝒪 G : Type*} [CommRing 𝒪] [Group G] {r : ℕ}
    (isCuspidal : Fin r → Bool)
    (ρ_cusp : G →* Matrix (CuspidalBlockIdx isCuspidal) (CuspidalBlockIdx isCuspidal) 𝒪)
    (χ_ab : AbelianBlockIdx isCuspidal → (G →* 𝒪ˣ))
    (g : G) (i j : Fin r) : 𝒪 :=
  if hi : isCuspidal i = true then
    if hj : isCuspidal j = true then ρ_cusp g ⟨i, hi⟩ ⟨j, hj⟩ else 0
  else
    if i = j then (χ_ab ⟨i, Bool.eq_false_iff.mpr hi⟩ g).val else 0

private lemma gluedBlockEntry_mem_tile {𝒪 G : Type*} [CommRing 𝒪] [Group G] (ϖ : 𝒪)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    (isCuspidal : Fin D.blockCount → Bool)
    (ρ_cusp : G →* Matrix (CuspidalBlockIdx isCuspidal) (CuspidalBlockIdx isCuspidal) 𝒪)
    (h_tile : ∀ (g : G) (i j : CuspidalBlockIdx isCuspidal),
      ρ_cusp g i j ∈ Ideal.span {ϖ ^ D.offDiagIdealLength i.1 j.1})
    (χ_ab : AbelianBlockIdx isCuspidal → (G →* 𝒪ˣ))
    (g : G) (i j : Fin D.blockCount) :
    gluedBlockEntry isCuspidal ρ_cusp χ_ab g i j ∈
      (gluedTiledAlgebra 𝒪 ϖ D hD).tile i j := by
  unfold gluedBlockEntry
  by_cases hi : isCuspidal i = true
  · by_cases hj : isCuspidal j = true
    · simp only [hi, hj, ↓reduceDIte]
      exact h_tile g ⟨i, hi⟩ ⟨j, hj⟩
    · simp only [hi, hj, ↓reduceDIte]; exact zero_mem _
  · by_cases hij : i = j
    · subst hij
      simp only [hi, ↓reduceIte]
      change _ ∈ Ideal.span {ϖ ^ D.offDiagIdealLength i i}
      rw [hD.2.2.2.1 i, pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
    · simp only [hi, hij, ↓reduceIte]; exact zero_mem _

/-- Glued global GMA representation `GmaRepHom (gluedGma 𝒪 ϖ D hD) G` assembled from a
cuspidal block matrix representation `ρ_cusp` landing in the glued tiles and abelian block
characters `χ_ab` on the complementary blocks. -/
def gluedCsdBlockRep {𝒪 G : Type*} [CommRing 𝒪] [Group G] (ϖ : 𝒪)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    (isCuspidal : Fin D.blockCount → Bool)
    (ρ_cusp : G →* Matrix (CuspidalBlockIdx isCuspidal) (CuspidalBlockIdx isCuspidal) 𝒪)
    (h_tile : ∀ (g : G) (i j : CuspidalBlockIdx isCuspidal),
      ρ_cusp g i j ∈ Ideal.span {ϖ ^ D.offDiagIdealLength i.1 j.1})
    (χ_ab : AbelianBlockIdx isCuspidal → (G →* 𝒪ˣ)) :
    GmaRepHom (gluedGma 𝒪 ϖ D hD) G where
  rho g :=
    ⟨fun i j => ⟨gluedBlockEntry isCuspidal ρ_cusp χ_ab g i j,
      gluedBlockEntry_mem_tile ϖ D hD isCuspidal ρ_cusp h_tile χ_ab g i j⟩⟩
  rho_one := by
    apply tiledToMatrixAlgHom_injective (gluedTiledAlgebra 𝒪 ϖ D hD); ext i j
    change gluedBlockEntry isCuspidal ρ_cusp χ_ab 1 i j =
      tiledToMatrixAlgHom (gluedTiledAlgebra 𝒪 ϖ D hD) 1 i j
    rw [map_one]; unfold gluedBlockEntry
    by_cases hi : isCuspidal i = true
    · by_cases hj : isCuspidal j = true
      · simp only [hi, hj, ↓reduceDIte, map_one]
        by_cases hij : i = j
        · subst hij; simp [Matrix.one_apply_eq]
        · rw [Matrix.one_apply_ne (fun h => hij (congrArg Subtype.val h)), Matrix.one_apply_ne hij]
      · simp only [hi, hj, Bool.false_eq_true, ↓reduceDIte]
        rw [Matrix.one_apply_ne (fun h : i = j => hj (h ▸ hi))]
    · by_cases hij : i = j
      · subst hij; simp [hi, Matrix.one_apply_eq]
      · simp [hi, hij, Matrix.one_apply_ne hij]
  rho_mul g h := by
    apply tiledToMatrixAlgHom_injective (gluedTiledAlgebra 𝒪 ϖ D hD); ext i j
    change gluedBlockEntry isCuspidal ρ_cusp χ_ab (g * h) i j =
      tiledToMatrixAlgHom (gluedTiledAlgebra 𝒪 ϖ D hD) (_ * _) i j
    rw [map_mul, Matrix.mul_apply]
    change gluedBlockEntry isCuspidal ρ_cusp χ_ab (g * h) i j =
      ∑ k : Fin D.blockCount,
        gluedBlockEntry isCuspidal ρ_cusp χ_ab g i k *
          gluedBlockEntry isCuspidal ρ_cusp χ_ab h k j
    unfold gluedBlockEntry
    by_cases hi : isCuspidal i = true
    · by_cases hj : isCuspidal j = true
      · simp only [hi, hj, ↓reduceDIte, map_mul, Matrix.mul_apply]; symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : Fin D.blockCount => isCuspidal k = true)]
        have hzero :
            (∑ k ∈ Finset.univ.filter (fun k : Fin D.blockCount => ¬ isCuspidal k = true),
              (if hk : isCuspidal k = true then ρ_cusp g ⟨i, hi⟩ ⟨k, hk⟩ else 0) *
                (if hk : isCuspidal k = true then ρ_cusp h ⟨k, hk⟩ ⟨j, hj⟩
                  else if k = j then (χ_ab ⟨k, Bool.eq_false_iff.mpr hk⟩ h).val else 0)) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun k hk => (⟨k, (Finset.mem_filter.mp hk).2⟩ :
            CuspidalBlockIdx isCuspidal)) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ he => congrArg Subtype.val he)
          (fun k _ => ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
          (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
      · simp only [hi, hj, ↓reduceDIte]; symm
        refine Finset.sum_eq_zero fun k _ => by by_cases hk : isCuspidal k = true <;> simp [hk]
    · by_cases hij : i = j
      · subst hij; simp only [hi, ↓reduceIte, map_mul, Units.val_mul]; symm
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro k _ hki; simp [hki.symm]
        · intro hmem; exact (hmem (Finset.mem_univ i)).elim
      · simp only [hi, hij, ↓reduceIte]; symm
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hik : i = k
        · subst hik; simp [hi, hij]
        · simp [hik]

/-- **Global Polarized Automorphic GMA Gluing Theorem**
(`faithfulCsdGma_from_polarizedCuspidal_and_abelianBlocks`):
Given a discrete valuation ring `(𝒪, ϖ)` with uniformizer `ϖ`, an admissible
`AutomorphicGmaGluingDatum` `D`, a group `G` with outer conjugation involution `c` and similitude
character `μ`, a CSD sign vector `s` (`s (τ i) = ε * s i`), a `τ`-stable block partition into
cuspidal and abelian indices, a polarized cuspidal block representation `ρ_cusp` landing in the
glued tiles, and CSD abelian characters `χ_ab` on the complementary blocks, the glued tiled
algebra `T = gluedTiledAlgebra 𝒪 ϖ D hD`, GMA `E = gluedGma 𝒪 ϖ D hD`, anti-involution
`σ = csdAntiInvolution 𝒪 ϖ D hD s`, and glued representation `ρ = gluedCsdBlockRep ...` satisfy:
1. Trace faithfulness `(gmaPseudorep E).kerSubmodule = ⊥`;
2. Faithful matrix embedding `Function.Injective (tiledToMatrixAlgHom T)`;
3. Unital, anti-multiplicative, involutive, trace-preserving CSD anti-involution
   `IsCsdAntiInvolution E σ`;
4. Global conjugate-self-duality `IsCsdGmaRep E σ c μ ρ`;
5. Exact restriction recovery on cuspidal entries and abelian diagonal characters;
6. Exact DVR pairing-ideal and total-reducibility-ideal quotient lengths. -/
theorem faithfulCsdGma_from_polarizedCuspidal_and_abelianBlocks
    {𝒪 G : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Group G]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    (c : G →* G) (μ : G →* 𝒪ˣ)
    (s : Fin D.blockCount → 𝒪ˣ) (ε : 𝒪ˣ)
    (hs : ∀ i : Fin D.blockCount, s (D.csdInvolution i) = ε * s i)
    (isCuspidal : Fin D.blockCount → Bool)
    (hτ_part : ∀ i : Fin D.blockCount, isCuspidal (D.csdInvolution i) = isCuspidal i)
    (ρ_cusp : G →* Matrix (CuspidalBlockIdx isCuspidal) (CuspidalBlockIdx isCuspidal) 𝒪)
    (h_tile : ∀ (g : G) (i j : CuspidalBlockIdx isCuspidal),
      ρ_cusp g i j ∈ Ideal.span {ϖ ^ D.offDiagIdealLength i.1 j.1})
    (h_cusp_csd : ∀ (g : G) (i j : CuspidalBlockIdx isCuspidal),
      ρ_cusp (c g) i j =
        (μ g).val * (s i.1).val * (s j.1).inv *
          ρ_cusp g⁻¹ ⟨D.csdInvolution j.1, by rw [hτ_part, j.2]⟩
            ⟨D.csdInvolution i.1, by rw [hτ_part, i.2]⟩)
    (χ_ab : AbelianBlockIdx isCuspidal → (G →* 𝒪ˣ))
    (h_ab_csd : ∀ (g : G) (i : AbelianBlockIdx isCuspidal),
      χ_ab i (c g) = μ g * (χ_ab ⟨D.csdInvolution i.1, by rw [hτ_part, i.2]⟩ g)⁻¹) :
    let T := gluedTiledAlgebra 𝒪 ϖ D hD
    let E := gluedGma 𝒪 ϖ D hD
    let σ := csdAntiInvolution 𝒪 ϖ D hD s
    let ρ := gluedCsdBlockRep ϖ D hD isCuspidal ρ_cusp h_tile χ_ab
    (gmaPseudorep E).kerSubmodule = ⊥ ∧
      Function.Injective (tiledToMatrixAlgHom T) ∧
      IsCsdAntiInvolution E σ ∧
      IsCsdGmaRep E σ c μ ρ ∧
      (∀ (g : G) (i j : CuspidalBlockIdx isCuspidal),
        tiledToMatrixAlgHom T (ρ.rho g) i.1 j.1 = ρ_cusp g i j) ∧
      (∀ (g : G) (i : AbelianBlockIdx isCuspidal),
        E.diagEquiv i.1 ((ρ.rho g).entry i.1 i.1) = (χ_ab i g).val) ∧
      (∀ i j : Fin D.blockCount,
        Module.length 𝒪 (𝒪 ⧸ E.pairIdeal i j) = (pairIdealLength D i j : ℕ∞)) ∧
      Module.length 𝒪 (𝒪 ⧸ E.totalReducibilityIdeal) = (minPairIdealLength D : ℕ∞) := by
  intro T E σ ρ
  have hτ : Function.Involutive D.csdInvolution := hD.2.2.1
  refine ⟨gluedGma_kerSubmodule_eq_bot hϖ.ne_zero D hD, tiledToMatrixAlgHom_injective T,
    isCsdAntiInvolution_csdAntiInvolution 𝒪 ϖ D hD s ε hs, ?_, ?_, ?_,
    fun i j => gluedGma_length_pairIdeal_eq hϖ D hD i j,
    gluedGma_length_totalReducibilityIdeal_eq hϖ D hD⟩
  · intro g
    apply tiledToMatrixAlgHom_injective T
    ext i j
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, tiledToMatrix_csdAntiInvolution]
    change gluedBlockEntry isCuspidal ρ_cusp χ_ab (c g) i j =
      (μ g).val * ((s i).val * (s j).inv *
        gluedBlockEntry isCuspidal ρ_cusp χ_ab g⁻¹ (D.csdInvolution j) (D.csdInvolution i))
    unfold gluedBlockEntry
    by_cases hi : isCuspidal i = true
    · have hi' : isCuspidal (D.csdInvolution i) = true := by rw [hτ_part, hi]
      by_cases hj : isCuspidal j = true
      · have hj' : isCuspidal (D.csdInvolution j) = true := by rw [hτ_part, hj]
        simp only [hi, hj, hi', hj', ↓reduceDIte]
        rw [h_cusp_csd g ⟨i, hi⟩ ⟨j, hj⟩]; ring
      · have hj' : ¬ isCuspidal (D.csdInvolution j) = true := by rw [hτ_part]; exact hj
        have hne : D.csdInvolution j ≠ D.csdInvolution i := fun h => hj' (h ▸ hi')
        simp [hi, hj, hj', hne]
    · have hi' : ¬ isCuspidal (D.csdInvolution i) = true := by rw [hτ_part]; exact hi
      by_cases hij : i = j
      · subst hij
        rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hi')]
        simp only [↓reduceIte]
        have hstep := congrArg Units.val (h_ab_csd g ⟨i, Bool.eq_false_iff.mpr hi⟩)
        simp only [Units.val_mul, map_inv] at hstep ⊢
        rw [hstep, Units.val_inv, one_mul]
      · have hne : D.csdInvolution j ≠ D.csdInvolution i := fun h => hij (hτ.injective h).symm
        by_cases hj' : isCuspidal (D.csdInvolution j) = true
        · simp [hi, hij, hj', hi']
        · simp [hi, hij, hj', hne]
  · intro g i j
    change gluedBlockEntry isCuspidal ρ_cusp χ_ab g i.1 j.1 = ρ_cusp g i j
    simp [gluedBlockEntry, i.2, j.2]
  · intro g i
    have hnf : ¬ isCuspidal i.1 = true := by rw [i.2]; decide
    change gluedBlockEntry isCuspidal ρ_cusp χ_ab g i.1 i.1 = (χ_ab i g).val
    simp [gluedBlockEntry, hnf]

/-- Base-changed `L`-linear representation `Fin D.blockCount → L` induced by a GMA representation
`ρ : GmaRepHom (gluedGma 𝒪 ϖ D hD) G` along a ring homomorphism `ι : 𝒪 →+* L`. -/
def gluedBaseChangeRep {𝒪 L G : Type*} [CommRing 𝒪] [Field L] [Group G] (ϖ : 𝒪)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    (ι : 𝒪 →+* L) (ρ : GmaRepHom (gluedGma 𝒪 ϖ D hD) G) :
    Representation L G (Fin D.blockCount → L) where
  toFun g :=
    (Matrix.map (tiledToMatrixAlgHom (gluedTiledAlgebra 𝒪 ϖ D hD) (ρ.rho g)) ι).mulVecLin
  map_one' := by
    ext v i
    have h1 : tiledToMatrixAlgHom (gluedTiledAlgebra 𝒪 ϖ D hD) (ρ.rho 1) = 1 := by
      rw [ρ.rho_one]; exact map_one _
    simp [h1]
  map_mul' g h := by
    ext v i
    have hmul : tiledToMatrixAlgHom (gluedTiledAlgebra 𝒪 ϖ D hD) (ρ.rho (g * h)) =
        tiledToMatrixAlgHom (gluedTiledAlgebra 𝒪 ϖ D hD) (ρ.rho g) *
          tiledToMatrixAlgHom (gluedTiledAlgebra 𝒪 ϖ D hD) (ρ.rho h) := by
      rw [ρ.rho_mul]; exact map_mul _ _ _
    rw [hmul, Matrix.map_mul]; simp

private noncomputable def csdBilinFormMap {𝒪 L : Type*} [CommRing 𝒪] [Field L]
    (D : AutomorphicGmaGluingDatum) (ι : 𝒪 →+* L) (s : Fin D.blockCount → 𝒪ˣ) :
    LinearMap.BilinForm L (Fin D.blockCount → L) where
  toFun v :=
    { toFun := fun w =>
        ∑ i : Fin D.blockCount, ι (s (D.csdInvolution i)).inv * v i * w (D.csdInvolution i)
      map_add' := fun w₁ w₂ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  map_add' v₁ v₂ := LinearMap.ext fun w => by
    change (∑ i, ι (s (D.csdInvolution i)).inv * (v₁ i + v₂ i) * w (D.csdInvolution i)) =
      (∑ i, ι (s (D.csdInvolution i)).inv * v₁ i * w (D.csdInvolution i)) +
      (∑ i, ι (s (D.csdInvolution i)).inv * v₂ i * w (D.csdInvolution i))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  map_smul' r v := LinearMap.ext fun w => by
    change (∑ i, ι (s (D.csdInvolution i)).inv * (r * v i) * w (D.csdInvolution i)) =
      r * ∑ i, ι (s (D.csdInvolution i)).inv * v i * w (D.csdInvolution i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Explicit `PolarizedBilinForm` on `Fin D.blockCount → L` induced by any CSD GMA representation
`IsCsdGmaRep (gluedGma 𝒪 ϖ D hD) (csdAntiInvolution 𝒪 ϖ D hD s) c μ ρ`, defined by
`B(v, w) = ∑ i, ι((s (τ i))⁻¹) * v i * w (τ i)`, bridging directly to
`PolarizedPairingCore.PolarizedBilinForm`. -/
noncomputable def csdPolarizedBilinForm {𝒪 L G : Type*} [CommRing 𝒪] [Field L] [Group G]
    (ϖ : 𝒪) (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    (ι : 𝒪 →+* L) (c : G →* G) (μ : G →* 𝒪ˣ) (s : Fin D.blockCount → 𝒪ˣ)
    (ρ : GmaRepHom (gluedGma 𝒪 ϖ D hD) G)
    (hcsd : IsCsdGmaRep (gluedGma 𝒪 ϖ D hD) (csdAntiInvolution 𝒪 ϖ D hD s) c μ ρ) :
    PolarizedBilinForm c ((Units.map ι.toMonoidHom).comp μ)
      (gluedBaseChangeRep ϖ D hD ι ρ) where
  form := csdBilinFormMap D ι s
  separatingLeft := by
    have hτ : Function.Involutive D.csdInvolution := hD.2.2.1
    intro v hv; ext i
    have hval : (∑ k : Fin D.blockCount,
        ι (s (D.csdInvolution k)).inv * v k *
          Pi.single (M := fun _ => L) (D.csdInvolution i) 1 (D.csdInvolution k)) = 0 :=
      hv (Pi.single (D.csdInvolution i) (1 : L))
    rw [Finset.sum_eq_single i] at hval
    · rw [Pi.single_eq_same, mul_one] at hval
      have hu : ι (s (D.csdInvolution i)).inv ≠ 0 := fun h0 => by
        have h1 : ι (1 : 𝒪) = 0 := by
          rw [← (s (D.csdInvolution i)).inv_val, map_mul, h0, zero_mul]
        rw [map_one] at h1; exact one_ne_zero h1
      exact (mul_eq_zero.mp hval).resolve_left hu
    · intro k _ hki; rw [Pi.single_eq_of_ne (fun h => hki (hτ.injective h)), mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  conj_equivariant := by
    have hτ : Function.Involutive D.csdInvolution := hD.2.2.1
    let T := gluedTiledAlgebra 𝒪 ϖ D hD
    intro g v w
    let A := Matrix.map (tiledToMatrixAlgHom T (ρ.rho g)) ι
    let Ainv := Matrix.map (tiledToMatrixAlgHom T (ρ.rho g⁻¹)) ι
    let Ac := Matrix.map (tiledToMatrixAlgHom T (ρ.rho (c g))) ι
    have hAAinv : Ainv * A = 1 := by
      have hmul : ρ.rho g⁻¹ * ρ.rho g = ρ.rho (g⁻¹ * g) := (ρ.rho_mul g⁻¹ g).symm
      have h1 : tiledToMatrixAlgHom T (ρ.rho g⁻¹) * tiledToMatrixAlgHom T (ρ.rho g) = 1 := by
        rw [← map_mul, hmul, inv_mul_cancel, ρ.rho_one]; exact map_one _
      rw [← Matrix.map_mul, h1, Matrix.map_one ι (map_zero ι) (map_one ι)]
    have hAc : ∀ a b : Fin D.blockCount,
        Ac a b = ι (μ g).val * ι (s a).val * ι (s b).inv *
          Ainv (D.csdInvolution b) (D.csdInvolution a) := fun a b => by
      have h1 := congrArg (fun x => ι (tiledToMatrixAlgHom T x a b)) (hcsd g)
      simp only [map_smul, Matrix.smul_apply, smul_eq_mul, map_mul] at h1
      change ι (tiledToMatrixAlgHom T (ρ.rho (c g)) a b) = _
      rw [h1, tiledToMatrix_csdAntiInvolution, map_mul, map_mul]
      change _ = ι (μ g).val * ι (s a).val * ι (s b).inv *
        ι (tiledToMatrixAlgHom T (ρ.rho g⁻¹) (D.csdInvolution b) (D.csdInvolution a))
      ring
    change ∑ i : Fin D.blockCount,
        ι (s (D.csdInvolution i)).inv * (A.mulVec v i) * (Ac.mulVec w (D.csdInvolution i)) =
      ι (μ g).val * ∑ k : Fin D.blockCount,
        ι (s (D.csdInvolution k)).inv * v k * w (D.csdInvolution k)
    have hstep1 :
        (∑ i : Fin D.blockCount,
          ι (s (D.csdInvolution i)).inv * (A.mulVec v i) * (Ac.mulVec w (D.csdInvolution i))) =
        ι (μ g).val * ∑ k : Fin D.blockCount, ∑ l : Fin D.blockCount,
          ι (s l).inv * v k * w l * (∑ i : Fin D.blockCount,
            Ainv (D.csdInvolution l) i * A i k) := by
      have hre : ∀ i : Fin D.blockCount,
          ι (s (D.csdInvolution i)).inv * (A.mulVec v i) * (Ac.mulVec w (D.csdInvolution i)) =
          ∑ k : Fin D.blockCount, ∑ l : Fin D.blockCount,
            ι (μ g).val * (ι (s l).inv * v k * w l * (Ainv (D.csdInvolution l) i * A i k)) := by
        intro i
        have hu : ι (s (D.csdInvolution i)).inv * ι (s (D.csdInvolution i)).val = 1 := by
          rw [← map_mul, Units.inv_val, map_one]
        simp only [Matrix.mulVec, dotProduct, hAc]; rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hτ i]; linear_combination
          (ι (μ g).val * ι (s l).inv * v k * w l * Ainv (D.csdInvolution l) i * A i k) * hu
      simp_rw [hre]; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hstep1]; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner : ∀ l : Fin D.blockCount,
        (∑ i : Fin D.blockCount, Ainv (D.csdInvolution l) i * A i k) =
          (1 : Matrix (Fin D.blockCount) (Fin D.blockCount) L) (D.csdInvolution l) k := fun l =>
      by change (Ainv * A) (D.csdInvolution l) k = _; rw [hAAinv]
    simp_rw [hinner]; rw [Finset.sum_eq_single (D.csdInvolution k)]
    · rw [hτ k, Matrix.one_apply_eq, mul_one]
    · intro l _ hlk; rw [Matrix.one_apply_ne (fun h => hlk (by rw [← h, hτ l])), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Under sign compatibility `∀ i, s (τ i) = ε * s i`, `csdPolarizedBilinForm` satisfies
`IsSignedPolarized LinearMap.id (Units.map ι.toMonoidHom ε)` (orthogonal for `ε = 1`, symplectic
for `ε = -1`). -/
theorem isSignedPolarized_csdPolarizedBilinForm {𝒪 L G : Type*} [CommRing 𝒪] [Field L] [Group G]
    (ϖ : 𝒪) (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    (ι : 𝒪 →+* L) (c : G →* G) (μ : G →* 𝒪ˣ) (s : Fin D.blockCount → 𝒪ˣ) (ε : 𝒪ˣ)
    (hs : ∀ i : Fin D.blockCount, s (D.csdInvolution i) = ε * s i)
    (ρ : GmaRepHom (gluedGma 𝒪 ϖ D hD) G)
    (hcsd : IsCsdGmaRep (gluedGma 𝒪 ϖ D hD) (csdAntiInvolution 𝒪 ϖ D hD s) c μ ρ) :
    IsSignedPolarized LinearMap.id (Units.map ι.toMonoidHom ε)
      (csdPolarizedBilinForm ϖ D hD ι c μ s ρ hcsd) := by
  have hτ : Function.Involutive D.csdInvolution := hD.2.2.1
  intro v w
  change ∑ i : Fin D.blockCount,
      ι (s (D.csdInvolution i)).inv * w i * v (D.csdInvolution i) =
    ι ε.val * ∑ j : Fin D.blockCount,
      ι (s (D.csdInvolution j)).inv * v j * w (D.csdInvolution j)
  rw [Finset.mul_sum, ← Equiv.sum_comp hτ.toPerm
      (fun i => ι (s (D.csdInvolution i)).inv * w i * v (D.csdInvolution i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ι (s (D.csdInvolution (D.csdInvolution j))).inv *
      w (D.csdInvolution j) * v (D.csdInvolution (D.csdInvolution j)) = _
  rw [hτ j]
  have hinv : (s j)⁻¹ = ε * (s (D.csdInvolution j))⁻¹ := by
    rw [hs j, mul_inv_rev, mul_comm (s j)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
  have hι : ι (s j).inv = ι ε.val * ι (s (D.csdInvolution j)).inv := by
    rw [← map_mul]; exact congrArg (fun u : 𝒪ˣ => ι u.val) hinv
  rw [hι]; ring

end PolarizedCsdGluing

/-! ### Section 4: Off-Diagonal Quotient Lengths and Bellaïche--Chenevier Selmer Bounds -/

section OffDiagPathAndSelmer

private lemma gluedTile_equiv_self {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    {ϖ : 𝒪} (hϖ : ϖ ≠ 0) (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    (i j : Fin D.blockCount) :
    ∃ e : 𝒪 ≃ₗ[𝒪] (gluedTiledAlgebra 𝒪 ϖ D hD).tile i j,
      ∀ x : 𝒪, (e x).1 = x * ϖ ^ D.offDiagIdealLength i j := by
  let a := D.offDiagIdealLength i j
  have hpa : ϖ ^ a ≠ 0 := pow_ne_zero a hϖ
  let f : 𝒪 →ₗ[𝒪] (gluedTiledAlgebra 𝒪 ϖ D hD).tile i j :=
    { toFun := fun x => ⟨x * ϖ ^ a, Ideal.mem_span_singleton.mpr ⟨x, mul_comm _ _⟩⟩
      map_add' := fun x y => Subtype.ext (add_mul x y (ϖ ^ a))
      map_smul' := fun r x => Subtype.ext (mul_assoc r x (ϖ ^ a)) }
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => mul_right_cancel₀ hpa (congrArg Subtype.val hxy), fun y => ?_⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp y.2
    exact ⟨c, Subtype.ext (by change c * ϖ ^ a = y.1; rw [hc, mul_comm])⟩
  exact ⟨LinearEquiv.ofBijective f hbij, fun _ => rfl⟩

/-- Explicit `𝒪`-linear isomorphism identifying the off-diagonal Bellaïche--Chenevier extension
quotient `OffDiagQuot (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) i j` with the cyclic torsion
module `𝒪 ⧸ Ideal.span {ϖ ^ offDiagPathDepth D m i j}` over any integral domain with `ϖ ≠ 0`. -/
noncomputable def gluedOffDiagQuotEquiv {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    {ϖ : 𝒪} (hϖ : ϖ ≠ 0) (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    (m : ℕ) (i j : Fin D.blockCount) :
    OffDiagQuot (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) i j ≃ₗ[𝒪]
      (𝒪 ⧸ Ideal.span {ϖ ^ offDiagPathDepth D m i j}) := by
  let T := gluedTiledAlgebra 𝒪 ϖ D hD
  let E := gluedGma 𝒪 ϖ D hD
  let I : Ideal 𝒪 := Ideal.span {ϖ ^ m}
  let a := D.offDiagIdealLength i j
  let d := offDiagPathDepth D m i j
  have hpa : ϖ ^ a ≠ 0 := pow_ne_zero a hϖ
  let e := Classical.choose (gluedTile_equiv_self hϖ D hD i j)
  have he : ∀ x : 𝒪, (e x).1 = x * ϖ ^ a :=
    Classical.choose_spec (gluedTile_equiv_self hϖ D hD i j)
  have hcomap : (E.offDiagPathSubmodule I i j).comap e.toLinearMap = Ideal.span {ϖ ^ d} := by
    apply le_antisymm
    · intro x hx
      change e x ∈ E.offDiagPathSubmodule I i j at hx
      have hsub : Submodule.map (Submodule.subtype (T.tile i j))
          (E.offDiagPathSubmodule I i j) ≤ Ideal.span {ϖ ^ (a + d)} := by
        rw [Submodule.map_le_iff_le_comap]
        change (I • (⊤ : Submodule 𝒪 (T.tile i j))) ⊔
          ⨆ (k : Fin D.blockCount) (_ : k ≠ i) (_ : k ≠ j),
            Submodule.span 𝒪 (Set.range fun p : T.tile i k × T.tile k j =>
              E.mulMap i k j p.1 p.2) ≤ _
        refine sup_le ?_ (iSup_le fun k => iSup_le fun hki => iSup_le fun hkj => ?_)
        · rw [Submodule.smul_le]
          intro r hr y _
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp y.2
          change (ϖ ^ m * q) * y.1 ∈ Ideal.span {ϖ ^ (a + d)}
          rw [hc, show (ϖ ^ m * q) * (ϖ ^ a * c) = ϖ ^ (a + m) * (q * c) by rw [pow_add]; ring]
          exact span_pow_le_span_pow ϖ (Nat.add_le_add_left (offDiagPathDepth_le_modulus D m i j) a)
            (Ideal.mem_span_singleton.mpr ⟨q * c, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨⟨y, z⟩, rfl⟩
          change y.1 * z.1 ∈ Ideal.span {ϖ ^ (a + d)}
          obtain ⟨cy, hcy⟩ := Ideal.mem_span_singleton.mp y.2
          obtain ⟨cz, hcz⟩ := Ideal.mem_span_singleton.mp z.2
          have hd_le : a + d ≤ D.offDiagIdealLength i k + D.offDiagIdealLength k j := by
            have := hD.2.2.2.2.1 i k j; have := offDiagPathDepth_le_intermediate D m hki hkj; omega
          rw [show y.1 * z.1 = ϖ ^ (D.offDiagIdealLength i k + D.offDiagIdealLength k j) *
            (cy * cz) by rw [hcy, hcz, pow_add]; ring]
          exact span_pow_le_span_pow ϖ hd_le (Ideal.mem_span_singleton.mpr ⟨cy * cz, rfl⟩)
      have hmem : (e x).1 ∈ Ideal.span {ϖ ^ (a + d)} :=
        hsub (Submodule.mem_map.mpr ⟨e x, hx, rfl⟩)
      rw [he x] at hmem; obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem; rw [pow_add] at hc
      exact Ideal.mem_span_singleton.mpr ⟨c, mul_right_cancel₀ hpa (by linear_combination hc)⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      change e (ϖ ^ d) ∈ E.offDiagPathSubmodule I i j
      rcases offDiagPathDepth_eq_modulus_or_exists_intermediate D m i j with
          hd_eq | ⟨k, hki, hkj, hd_eq⟩
      · rw [show e (ϖ ^ d) = (ϖ ^ m) • e 1 by
          rw [← map_smul, smul_eq_mul, mul_one]; exact congrArg (fun n => e (ϖ ^ n)) hd_eq]
        exact Submodule.mem_sup_left (Submodule.smul_mem_smul
          (Ideal.mem_span_singleton_self (ϖ ^ m)) Submodule.mem_top)
      · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hki
          (Submodule.mem_iSup_of_mem hkj (Submodule.subset_span ?_))))
        refine ⟨(⟨ϖ ^ D.offDiagIdealLength i k, Ideal.mem_span_singleton_self _⟩,
          ⟨ϖ ^ D.offDiagIdealLength k j, Ideal.mem_span_singleton_self _⟩), Subtype.ext ?_⟩
        change ϖ ^ D.offDiagIdealLength i k * ϖ ^ D.offDiagIdealLength k j = (e (ϖ ^ d)).1
        rw [he, ← pow_add, ← pow_add]
        have htri : a ≤ D.offDiagIdealLength i k + D.offDiagIdealLength k j := hD.2.2.2.2.1 i k j
        rw [show D.offDiagIdealLength i k + D.offDiagIdealLength k j = d + a by
          dsimp only [d]; omega]
  exact (Submodule.quotEquivOfEq (E.offDiagPathSubmodule I i j)
      (Submodule.map e.toLinearMap (Ideal.span {ϖ ^ d})) (by
        rw [← hcomap, Submodule.map_comap_eq_of_surjective e.surjective])).trans
    (Submodule.Quotient.equiv (Submodule.map e.toLinearMap (Ideal.span {ϖ ^ d}))
      (Ideal.span {ϖ ^ d}) e.symm (by ext x; simp))

/-- **Exact DVR Length of `OffDiagQuot (gluedGma 𝒪 ϖ D hD)`**:
for every uniformizer `ϖ`, modulus exponent `m`, and block indices `i, j`,
`Module.length 𝒪 (OffDiagQuot (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) i j) =
offDiagPathDepth D m i j`. -/
@[simp]
theorem length_gluedOffDiagQuot_eq {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    (m : ℕ) (i j : Fin D.blockCount) :
    Module.length 𝒪 (OffDiagQuot (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) i j) =
      (offDiagPathDepth D m i j : ℕ∞) := by
  rw [(gluedOffDiagQuotEquiv hϖ.ne_zero D hD m i j).length_eq,
    dvr_length_quotient_pow_uniformizer hϖ]

/-- **Bellaïche--Chenevier Off-Diagonal Path-Depth Selmer Lower Bound**:
over a DVR `(𝒪, ϖ)` with uniformizer `ϖ`, let `E = gluedGma 𝒪 ϖ D hD`, `I = Ideal.span {ϖ ^ m}`,
and let `ρ : GmaRepHom E G` satisfy `hRed : E.totalReducibilityIdeal ≤ I` (supplied by
`gluedGma_totalReducibilityIdeal_le` whenever `m ≤ minPairIdealLength D`) together with the
Bellaïche--Chenevier Theorem 1.5.5 hypotheses `(h_diag, h_sep, h_gen, h_loc)` at `(i, j)`
(`i ≠ j`) for `N = 𝒪 ⧸ I`. Then
`(offDiagPathDepth D m i j : ℕ∞) ≤ Module.length 𝒪 (twistedSelmerModule ...)`. -/
theorem offDiagPathDepth_le_twistedSelmer_length {𝒪 G V : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Group G]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    (m : ℕ) (ρ : GmaRepHom (gluedGma 𝒪 ϖ D hD) G)
    (hRed : (gluedGma 𝒪 ϖ D hD).totalReducibilityIdeal ≤ Ideal.span {ϖ ^ m})
    {i j : Fin D.blockCount} (hij : i ≠ j)
    (decomp : V → Subgroup G)
    (F : NumberTheory.LinearSelmerStructure (𝒪 ⧸ Ideal.span {ϖ ^ m})
      (fun v => TwistedH1 (𝒪 ⧸ Ideal.span {ϖ ^ m}) (decomp v) (𝒪 ⧸ Ideal.span {ϖ ^ m})
        ((ratioChar (extTotalDiagChar (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) ρ hRed i)
          (extTotalDiagChar (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) ρ hRed j)).comp
          (decomp v).subtype)))
    (h_loc : ∀ (φ : OffDiagQuot (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) i j
        →ₗ[𝒪 ⧸ Ideal.span {ϖ ^ m}] (𝒪 ⧸ Ideal.span {ϖ ^ m})) (v : V),
      twistedLocalize (𝒪 ⧸ Ideal.span {ϖ ^ m}) G (𝒪 ⧸ Ideal.span {ϖ ^ m})
        (ratioChar (extTotalDiagChar (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) ρ hRed i)
          (extTotalDiagChar (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) ρ hRed j)) decomp v
        (totalExtClassHom (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m})
          (𝒪 ⧸ Ideal.span {ϖ ^ m}) ρ hRed i j hij φ) ∈ F.localCond v)
    {g₀ : G}
    (h_diag : (ρ.rho g₀).entry i j ∈
      (gluedGma 𝒪 ϖ D hD).offDiagPathSubmodule (Ideal.span {ϖ ^ m}) i j)
    (h_sep : IsUnit (((ratioChar
      (extTotalDiagChar (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) ρ hRed i)
      (extTotalDiagChar (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) ρ hRed j) g₀ :
        (𝒪 ⧸ Ideal.span {ϖ ^ m})ˣ) : 𝒪 ⧸ Ideal.span {ϖ ^ m}) - 1))
    (h_gen : Submodule.span 𝒪 (Set.range fun g : G =>
      mkOffDiagQuot (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) i j ((ρ.rho g).entry i j)) = ⊤) :
    (offDiagPathDepth D m i j : ℕ∞) ≤
      Module.length 𝒪 (twistedSelmerModule
        (ratioChar (extTotalDiagChar (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) ρ hRed i)
          (extTotalDiagChar (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) ρ hRed j))
        decomp F) := by
  let E := gluedGma 𝒪 ϖ D hD
  let I : Ideal 𝒪 := Ideal.span {ϖ ^ m}
  let χ_i := extTotalDiagChar E I ρ hRed i
  let χ_j := extTotalDiagChar E I ρ hRed j
  have hbc : Module.length (𝒪 ⧸ I) (OffDiagQuot E I i j →ₗ[𝒪 ⧸ I] (𝒪 ⧸ I)) ≤
      Module.length (𝒪 ⧸ I) (twistedSelmerModule (ratioChar χ_i χ_j) decomp F) :=
    extClassHom_selmer_length_le E I (𝒪 ⧸ I) ρ hij χ_i χ_j
      (extTotalDiagChar_val E I ρ hRed i) (extTotalDiagChar_val E I ρ hRed j)
      decomp F h_loc h_diag h_sep h_gen
  rw [length_quotientLinearMap_eq I,
    ← length_twistedSelmerModule_quotientRing_eq I (ratioChar χ_i χ_j) decomp F] at hbc
  have hlen : Module.length 𝒪 (OffDiagQuot E I i j) = (offDiagPathDepth D m i j : ℕ∞) :=
    length_gluedOffDiagQuot_eq hϖ D hD m i j
  have hfin : Module.length 𝒪 (OffDiagQuot E I i j) < ⊤ := by
    rw [hlen]; exact WithTop.coe_lt_top _
  have htor : ∀ x : OffDiagQuot E I i j, (ϖ ^ m) • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((ϖ ^ m) • y) = (0 : OffDiagQuot E I i j)
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left (Submodule.smul_mem_smul
      (Ideal.mem_span_singleton_self (ϖ ^ m)) Submodule.mem_top)
  rw [dvr_length_hom_torsion_eq_length hϖ hfin htor, hlen] at hbc
  exact hbc

end OffDiagPathAndSelmer

/-! ### Section 5: Concrete `0`-Binder Realization and Drop-One Sharpness Counterexamples -/

section GroundRealizationAndSharpness

/-- Concrete `0`-binder three-block polarized gluing datum at `p = 5`, `r_p = 3`, CSD involution
`i ↦ 2 - i`, and off-diagonal ideal lengths `[[0, 1, 2], [1, 0, 1], [2, 1, 0]]`. -/
@[expose]
def sampleThreeBlockDatum : AutomorphicGmaGluingDatum where
  prime := 5
  blockCount := 3
  offDiagIdealLength i j :=
    match i.1, j.1 with
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 1
    | 0, 2 | 2, 0 => 2
    | _, _ => 0
  csdInvolution i := ⟨2 - i.1, by omega⟩

/-- Admissibility of `sampleThreeBlockDatum` (closed `0`-binder check). -/
theorem isAdmissibleGluingDatum_sampleThreeBlockDatum :
    IsAdmissibleGluingDatum sampleThreeBlockDatum := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact numerical invariants of `sampleThreeBlockDatum`:
`totalOffDiagLength = 8`, `minPairIdealLength = 2`, `offDiagPathDepth 2 0 1 = 2`, and
`offDiagPathDepth 2 0 2 = 0` (exact two-step path collapse through block `1`). -/
theorem sampleThreeBlockDatum_invariants :
    totalOffDiagLength sampleThreeBlockDatum = 8 ∧
      minPairIdealLength sampleThreeBlockDatum = 2 ∧
      offDiagPathDepth sampleThreeBlockDatum 2 ⟨0, by decide⟩ ⟨1, by decide⟩ = 2 ∧
      offDiagPathDepth sampleThreeBlockDatum 2 ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  apply le_antisymm
  · exact minPairIdealLength_le (D := sampleThreeBlockDatum)
      (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (by decide)
  · obtain ⟨i, j, hij, hEq⟩ := exists_pairIdealLength_eq_minPairIdealLength
      (D := sampleThreeBlockDatum) (by decide)
    rw [← hEq]; fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

/-- **Closed `0`-Binder Ground Realization over `ℤ_[5]`**:
instantiates `faithfulCsdGma_from_polarizedCuspidal_and_abelianBlocks` on
`sampleThreeBlockDatum` over `ℤ_[5]` with `G = DihedralGroup 5`, `c = id`, `μ = 1`, and
`s = (1, 1, 1)`, witnessing trace faithfulness, faithful matrix embedding, CSD anti-involution,
an explicit `IsCsdGmaRep` for `DihedralGroup 5`, exact total reducibility length `2`, and
off-diagonal extension quotient lengths `2` on `(0, 1)` and `0` on `(0, 2)`. -/
theorem sampleThreeBlock_padicFive_ground_realization :
    let hD := isAdmissibleGluingDatum_sampleThreeBlockDatum
    let T := gluedTiledAlgebra ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum hD
    let E := gluedGma ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum hD
    let σ := csdAntiInvolution ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum hD (fun _ => (1 : ℤ_[5]ˣ))
    (gmaPseudorep E).kerSubmodule = ⊥ ∧
      Function.Injective (tiledToMatrixAlgHom T) ∧
      IsCsdAntiInvolution E σ ∧
      (∃ ρ : GmaRepHom E (DihedralGroup 5), IsCsdGmaRep E σ (MonoidHom.id _) 1 ρ) ∧
      Module.length ℤ_[5] (ℤ_[5] ⧸ E.totalReducibilityIdeal) = (2 : ℕ∞) ∧
      Module.length ℤ_[5] (OffDiagQuot E (Ideal.span {(5 : ℤ_[5]) ^ 2})
        ⟨0, by decide⟩ ⟨1, by decide⟩) = (2 : ℕ∞) ∧
      Module.length ℤ_[5] (OffDiagQuot E (Ideal.span {(5 : ℤ_[5]) ^ 2})
        ⟨0, by decide⟩ ⟨2, by decide⟩) = (0 : ℕ∞) := by
  have h5 : Irreducible (5 : ℤ_[5]) := PadicInt.prime_p.irreducible
  let hD := isAdmissibleGluingDatum_sampleThreeBlockDatum
  let isCusp : Fin 3 → Bool := fun i => decide (i.1 = 1)
  have hτ_part : ∀ i : Fin 3, isCusp (sampleThreeBlockDatum.csdInvolution i) = isCusp i := by
    intro i; fin_cases i <;> rfl
  let sgnChar : DihedralGroup 5 →* (ℤ_[5]ˣ) :=
    { toFun := fun g => match g with | DihedralGroup.r _ => 1 | DihedralGroup.sr _ => -1
      map_one' := rfl
      map_mul' := fun a b => by cases a <;> cases b <;> simp }
  let ρ_cusp : DihedralGroup 5 →*
      Matrix (CuspidalBlockIdx isCusp) (CuspidalBlockIdx isCusp) ℤ_[5] :=
    { toFun := fun g => (sgnChar g).val • (1 : Matrix _ _ ℤ_[5])
      map_one' := by simp [sgnChar]
      map_mul' := fun a b => by simp only [map_mul, Units.val_mul, smul_mul_smul_comm, mul_one] }
  have h_eq1 : ∀ x : CuspidalBlockIdx isCusp, x.1 = ⟨1, by decide⟩ := by
    rintro ⟨⟨k, hk⟩, hx⟩; exact Fin.ext (of_decide_eq_true hx)
  have h_tile : ∀ (g : DihedralGroup 5) (i j : CuspidalBlockIdx isCusp),
      ρ_cusp g i j ∈ Ideal.span {(5 : ℤ_[5]) ^ sampleThreeBlockDatum.offDiagIdealLength i.1 j.1} :=
    fun g i j => by
      have h0 : sampleThreeBlockDatum.offDiagIdealLength i.1 j.1 = 0 := by
        rw [h_eq1 i, h_eq1 j]; rfl
      rw [h0, pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top
  have hsgn_inv : ∀ g : DihedralGroup 5, sgnChar g = (sgnChar g)⁻¹ := fun g => by
    cases g <;> [change (1 : ℤ_[5]ˣ) = 1⁻¹; change (-1 : ℤ_[5]ˣ) = (-1)⁻¹] <;> simp
  have h_cusp_csd : ∀ (g : DihedralGroup 5) (i j : CuspidalBlockIdx isCusp),
      ρ_cusp (MonoidHom.id _ g) i j =
        (1 : ℤ_[5]ˣ).val * (1 : ℤ_[5]ˣ).val * (1 : ℤ_[5]ˣ).inv *
          ρ_cusp g⁻¹ ⟨sampleThreeBlockDatum.csdInvolution j.1, by rw [hτ_part, j.2]⟩
            ⟨sampleThreeBlockDatum.csdInvolution i.1, by rw [hτ_part, i.2]⟩ := by
    intro g i j
    have hij : i = j := Subtype.ext ((h_eq1 i).trans (h_eq1 j).symm)
    subst hij
    have hinv : (⟨sampleThreeBlockDatum.csdInvolution i.1, by rw [hτ_part, i.2]⟩ :
        CuspidalBlockIdx isCusp) = i :=
      Subtype.ext (by change sampleThreeBlockDatum.csdInvolution i.1 = i.1; rw [h_eq1 i]; rfl)
    rw [hinv]
    have hinv1 : (1 : ℤ_[5]ˣ).inv = 1 := rfl
    simp only [MonoidHom.id_apply, Units.val_one, hinv1, one_mul, ρ_cusp, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, map_inv]
    exact congrArg Units.val (hsgn_inv g)
  let χ_ab : AbelianBlockIdx isCusp → (DihedralGroup 5 →* ℤ_[5]ˣ) := fun _ => sgnChar
  have h_ab_csd : ∀ (g : DihedralGroup 5) (i : AbelianBlockIdx isCusp),
      χ_ab i (MonoidHom.id _ g) =
        1 * (χ_ab ⟨sampleThreeBlockDatum.csdInvolution i.1, by rw [hτ_part, i.2]⟩ g)⁻¹ :=
    fun g i => by simp only [MonoidHom.id_apply, one_mul, χ_ab]; exact hsgn_inv g
  have hmain := faithfulCsdGma_from_polarizedCuspidal_and_abelianBlocks h5
    sampleThreeBlockDatum hD (MonoidHom.id _) 1 (fun _ => 1) 1 (fun _ => by simp)
    isCusp hτ_part ρ_cusp h_tile h_cusp_csd χ_ab h_ab_csd
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, ⟨_, hmain.2.2.2.1⟩, ?_, ?_, ?_⟩
  · rw [hmain.2.2.2.2.2.2.2, sampleThreeBlockDatum_invariants.2.1]; rfl
  · rw [length_gluedOffDiagQuot_eq h5 sampleThreeBlockDatum hD 2 ⟨0, by decide⟩ ⟨1, by decide⟩,
      sampleThreeBlockDatum_invariants.2.2.1]; rfl
  · rw [length_gluedOffDiagQuot_eq h5 sampleThreeBlockDatum hD 2 ⟨0, by decide⟩ ⟨2, by decide⟩,
      sampleThreeBlockDatum_invariants.2.2.2]; rfl

private noncomputable def sampleUnipotentEntry (n : ℤ) (i j : Fin 3) : ℤ_[5] :=
  match i.1, j.1 with
  | 0, 0 | 1, 1 | 2, 2 => 1
  | 0, 1 => (10 * n : ℤ)
  | 1, 2 => (-10 * n : ℤ)
  | 0, 2 => (-50 * n ^ 2 : ℤ)
  | _, _ => 0

private lemma sampleUnipotentEntry_mem_tile (n : ℤ) (i j : Fin 3) :
    sampleUnipotentEntry n i j ∈
      (gluedTiledAlgebra ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum
        isAdmissibleGluingDatum_sampleThreeBlockDatum).tile i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [gluedTiledAlgebra, sampleThreeBlockDatum, sampleUnipotentEntry, pow_zero,
      Ideal.span_singleton_one, Submodule.mem_top, zero_mem]
  · exact Ideal.mem_span_singleton.mpr ⟨(2 * n : ℤ), by push_cast; ring⟩
  · exact Ideal.mem_span_singleton.mpr ⟨(-2 * n ^ 2 : ℤ), by push_cast; ring⟩
  · exact Ideal.mem_span_singleton.mpr ⟨(-2 * n : ℤ), by push_cast; ring⟩

/-- Concrete strictly non-diagonal unipotent CSD GMA representation
`U(n) = [[1, 10n, -50n²], [0, 1, -10n], [0, 0, 1]]` of `Multiplicative ℤ` into
`gluedGma ℤ_[5] 5 sampleThreeBlockDatum`. -/
noncomputable def sampleThreeBlockUnipotentRep :
    GmaRepHom
      (gluedGma ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum
        isAdmissibleGluingDatum_sampleThreeBlockDatum)
      (Multiplicative ℤ) where
  rho g := ⟨fun i j => ⟨sampleUnipotentEntry (Multiplicative.toAdd g) i j,
    sampleUnipotentEntry_mem_tile _ i j⟩⟩
  rho_one := by
    let T := gluedTiledAlgebra ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum
      isAdmissibleGluingDatum_sampleThreeBlockDatum
    apply tiledToMatrixAlgHom_injective T; apply Matrix.ext; intro i j
    change sampleUnipotentEntry (Multiplicative.toAdd (1 : Multiplicative ℤ)) i j =
      tiledToMatrixAlgHom T 1 i j
    rw [toAdd_one, map_one]
    fin_cases i <;> fin_cases j <;> simp [sampleUnipotentEntry, Fin.ext_iff]
  rho_mul g h := by
    let T := gluedTiledAlgebra ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum
      isAdmissibleGluingDatum_sampleThreeBlockDatum
    apply tiledToMatrixAlgHom_injective T; apply Matrix.ext; intro i j
    change sampleUnipotentEntry (Multiplicative.toAdd (g * h)) i j =
      tiledToMatrixAlgHom T (_ * _) i j
    rw [toAdd_mul, map_mul, Matrix.mul_apply]
    change sampleUnipotentEntry (Multiplicative.toAdd g + Multiplicative.toAdd h) i j =
      ∑ k : Fin 3, sampleUnipotentEntry (Multiplicative.toAdd g) i k *
        sampleUnipotentEntry (Multiplicative.toAdd h) k j
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.sum_univ_three, sampleUnipotentEntry, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_ofNat]; ring)

/-- **Closed `0`-Binder Non-Diagonal Unipotent CSD Witness over `ℤ_[5]`**:
`sampleThreeBlockUnipotentRep` satisfies `IsCsdGmaRep` for `σ` (`s = (1, 1, 1)`, `c = id`,
`μ = 1`), is strictly non-diagonal in both the `(0, 1)` and `(0, 2)` tiles at the generator `1`,
and induces an orthogonal (`ε = 1`) `PolarizedBilinForm` over `ℚ_[5]`. -/
theorem sampleThreeBlock_unipotent_csdRep_ground :
    let hD := isAdmissibleGluingDatum_sampleThreeBlockDatum
    let E := gluedGma ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum hD
    let σ := csdAntiInvolution ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum hD (fun _ => (1 : ℤ_[5]ˣ))
    ∃ hcsd : IsCsdGmaRep E σ (MonoidHom.id _) 1 sampleThreeBlockUnipotentRep,
      ((sampleThreeBlockUnipotentRep.rho (Multiplicative.ofAdd (1 : ℤ))).entry
          ⟨0, by decide⟩ ⟨1, by decide⟩).1 ≠ 0 ∧
      ((sampleThreeBlockUnipotentRep.rho (Multiplicative.ofAdd (1 : ℤ))).entry
          ⟨0, by decide⟩ ⟨2, by decide⟩).1 ≠ 0 ∧
      IsSignedPolarized LinearMap.id (1 : ℚ_[5]ˣ)
        (csdPolarizedBilinForm (5 : ℤ_[5]) sampleThreeBlockDatum hD
          (algebraMap ℤ_[5] ℚ_[5]) (MonoidHom.id _) 1 (fun _ => 1)
          sampleThreeBlockUnipotentRep hcsd) := by
  let hD := isAdmissibleGluingDatum_sampleThreeBlockDatum
  have hcsd : IsCsdGmaRep (gluedGma ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum hD)
      (csdAntiInvolution ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum hD (fun _ => (1 : ℤ_[5]ˣ)))
      (MonoidHom.id _) 1 sampleThreeBlockUnipotentRep := by
    let T := gluedTiledAlgebra ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum hD
    intro g; apply tiledToMatrixAlgHom_injective T; apply Matrix.ext; intro i j
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, tiledToMatrix_csdAntiInvolution]
    have h1 : ((1 : Multiplicative ℤ →* ℤ_[5]ˣ) g).val = 1 := rfl
    have hinv1 : (1 : ℤ_[5]ˣ).inv = 1 := rfl
    rw [h1, Units.val_one, hinv1, one_mul, one_mul, one_mul]
    change sampleUnipotentEntry (Multiplicative.toAdd g) i j =
      sampleUnipotentEntry (Multiplicative.toAdd g⁻¹)
        (sampleThreeBlockDatum.csdInvolution j) (sampleThreeBlockDatum.csdInvolution i)
    rw [toAdd_inv]
    fin_cases i <;> fin_cases j <;> simp [sampleUnipotentEntry, sampleThreeBlockDatum]
  have h01 : ((sampleThreeBlockUnipotentRep.rho (Multiplicative.ofAdd (1 : ℤ))).entry
      ⟨0, by decide⟩ ⟨1, by decide⟩).1 ≠ 0 := by
    intro h0; have hq := congrArg (algebraMap ℤ_[5] ℚ_[5]) h0
    change algebraMap ℤ_[5] ℚ_[5] ((10 * (1 : ℤ) : ℤ) : ℤ_[5]) = 0 at hq; simp at hq
  have h02 : ((sampleThreeBlockUnipotentRep.rho (Multiplicative.ofAdd (1 : ℤ))).entry
      ⟨0, by decide⟩ ⟨2, by decide⟩).1 ≠ 0 := by
    intro h0; have hq := congrArg (algebraMap ℤ_[5] ℚ_[5]) h0
    change algebraMap ℤ_[5] ℚ_[5] ((-50 * (1 : ℤ) ^ 2 : ℤ) : ℤ_[5]) = 0 at hq; simp at hq
  refine ⟨hcsd, h01, h02, ?_⟩
  simpa using isSignedPolarized_csdPolarizedBilinForm (5 : ℤ_[5]) sampleThreeBlockDatum hD
    (algebraMap ℤ_[5] ℚ_[5]) (MonoidHom.id _) 1 (fun _ => 1) 1 (fun _ => by simp)
    sampleThreeBlockUnipotentRep hcsd

/-- **Drop-One Sharpness 1 (Dropping Nonzero Uniformizer / Regular Corners)**:
when an off-diagonal tile collapses to `⊥` (zero ideal), trace faithfulness fails strictly:
`(gmaPseudorep (tiledGma (mkTiledIdealAlgebra2 ⊤ ⊥))).kerSubmodule ≠ ⊥` over any nontrivial
commutative ring `R`. -/
theorem sharpness_traceKernel_nontrivial_of_zero_tile (R : Type*) [CommRing R] [Nontrivial R] :
    (gmaPseudorep (tiledGma (mkTiledIdealAlgebra2 (R := R) ⊤ ⊥))).kerSubmodule ≠ ⊥ := by
  let T := mkTiledIdealAlgebra2 (R := R) ⊤ ⊥
  intro hbot
  let x : GmaElem (tiledGma T) :=
    ⟨fun i j => if h : i = 0 ∧ j = 1 then ⟨1, by rw [h.1, h.2]; exact Submodule.mem_top⟩ else 0⟩
  have hx_mem : x ∈ (gmaPseudorep (tiledGma T)).kerSubmodule := by
    rw [mem_gmaPseudorep_kerSubmodule_iff]
    intro i j y; fin_cases i <;> fin_cases j
    · change (x.entry 0 0).1 * y.1 = 0; simp [x]
    · change (x.entry 0 1).1 * y.1 = 0; rw [Ideal.mem_bot.mp y.2, mul_zero]
    · change (x.entry 1 0).1 * y.1 = 0; simp [x]
    · change (x.entry 1 1).1 * y.1 = 0; simp [x]
  have hx0 : x = 0 := by rwa [hbot, Submodule.mem_bot] at hx_mem
  have h10 : (1 : R) = 0 := congrArg (fun z : GmaElem (tiledGma T) => (z.entry 0 1).1) hx0
  exact one_ne_zero h10

/-- **Drop-One Sharpness 2 (Dropping Sign Compatibility `s (τ i) = ε * s i`)**:
on `sampleThreeBlockDatum` over `ℤ_[5]`, choosing the non-compatible sign vector `s = ![1, 1, -1]`
makes `csdAntiInvolution` fail to be an involution (`σ (σ x) ≠ x`). -/
theorem sharpness_csdInvolution_fails_without_sign_compat :
    ¬ IsCsdAntiInvolution
        (gluedGma ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum
          isAdmissibleGluingDatum_sampleThreeBlockDatum)
        (csdAntiInvolution ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum
          isAdmissibleGluingDatum_sampleThreeBlockDatum (![1, 1, -1] : Fin 3 → ℤ_[5]ˣ)) := by
  intro hcsd
  let hD := isAdmissibleGluingDatum_sampleThreeBlockDatum
  let T := gluedTiledAlgebra ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum hD
  let s : Fin 3 → ℤ_[5]ˣ := ![1, 1, -1]
  let i0 : Fin sampleThreeBlockDatum.blockCount := ⟨0, by decide⟩
  let i1 : Fin sampleThreeBlockDatum.blockCount := ⟨1, by decide⟩
  let x : GmaElem (tiledGma T) :=
    ⟨fun i j => if h : i = i0 ∧ j = i1 then
      ⟨(5 : ℤ_[5]), by
        rw [h.1, h.2]
        exact Ideal.mem_span_singleton.mpr ⟨1, by simp [sampleThreeBlockDatum, i0, i1]⟩⟩
      else 0⟩
  have hxx := congrArg (fun z => tiledToMatrixAlgHom T z i0 i1) (hcsd.2.2.1 x)
  change (s 0).val * (s 1).inv * ((s 1).val * (s 2).inv * (5 : ℤ_[5])) = (5 : ℤ_[5]) at hxx
  have hneg : -(5 : ℤ_[5]) = (5 : ℤ_[5]) := by
    have hs0 : (s 0).val = 1 := rfl; have hs1v : (s 1).val = 1 := rfl
    have hs1i : (s 1).inv = 1 := rfl; have hs2i : (s 2).inv = -1 := rfl
    rw [hs0, hs1v, hs1i, hs2i] at hxx; linear_combination hxx
  have h2_ne : (2 : ℤ_[5]) ≠ 0 := fun h2 => by
    have := congrArg (algebraMap ℤ_[5] ℚ_[5]) (show ((2 : ℕ) : ℤ_[5]) = 0 by exact_mod_cast h2)
    simp at this
  exact mul_ne_zero h2_ne PadicInt.prime_p.ne_zero (by linear_combination -hneg)

/-- **Drop-One Sharpness 3 (Dropping the Triangle Inequality `a_{ik} ≤ a_{ij} + a_{jk}`)**:
over any integral domain `𝒪` with irreducible element `ϖ` (in particular any DVR), the ideal
product `(ϖ ^ 1) * (ϖ ^ 1)` is NOT contained in `(ϖ ^ 3)`, so exponents `(a_{01}, a_{12}, a_{02}) =
(1, 1, 3)` cannot form a multiplicative `TiledIdealAlgebra`. -/
theorem sharpness_tiling_fails_without_triangle_ineq {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    ¬ (Ideal.span {ϖ ^ 1} * Ideal.span {ϖ ^ 1} ≤ Ideal.span {ϖ ^ 3}) := by
  rw [span_pow_mul_span_pow, Ideal.span_singleton_le_span_singleton]
  rintro ⟨c, hc⟩
  have hmul : ϖ * c = 1 :=
    (mul_left_cancel₀ (pow_ne_zero 2 hϖ.ne_zero) (by linear_combination hc)).symm
  exact hϖ.not_isUnit ⟨⟨ϖ, c, hmul, by rw [mul_comm, hmul]⟩, rfl⟩

/-- **Drop-One Sharpness 4 (Dropping CSD Tiling Symmetry `a_{τ j, τ i} = a_{i j}`)**:
over any integral domain `𝒪` with irreducible element `ϖ` (in particular any DVR), if `a_{0, 1} = 2`
while `a_{τ 1, τ 0} = a_{1, 2} = 1`, the anti-transpose image `ϖ ^ 1` of the `(1, 2)` corner fails
to lie in the `(0, 1)` tile `(ϖ ^ 2)`. -/
theorem sharpness_csdTiling_fails_without_involution_symm {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    ¬ (ϖ ^ 1 ∈ Ideal.span {ϖ ^ 2}) := by
  intro hmem; obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hmul : ϖ * c = 1 := (mul_left_cancel₀ hϖ.ne_zero (by linear_combination hc)).symm
  exact hϖ.not_isUnit ⟨⟨ϖ, c, hmul, by rw [mul_comm, hmul]⟩, rfl⟩

end GroundRealizationAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AutomorphicGmaGluing

end
