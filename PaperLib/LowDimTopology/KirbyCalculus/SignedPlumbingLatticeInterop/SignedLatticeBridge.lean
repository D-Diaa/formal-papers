/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Finset.Sum
public import TauCeti.LowDimTopology.Plumbing.OneVertex
public import TauCeti.LowDimTopology.Plumbing.Signed.Homology

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Init
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Sum.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.LowDimTopology.Plumbing.Characteristic
import TauCeti.LowDimTopology.Plumbing.Cube.Orientation
import TauCeti.LowDimTopology.Plumbing.Cube.Weight.Basic
import TauCeti.LowDimTopology.Plumbing.Differential
import TauCeti.LowDimTopology.Plumbing.Grading
import TauCeti.LowDimTopology.Plumbing.IntersectionForm
import TauCeti.LowDimTopology.Plumbing.NegativeDefinite
import TauCeti.LowDimTopology.Plumbing.Weight.Basic
import TauCeti.LowDimTopology.Plumbing.Weight.Polarization
import TauCeti.LowDimTopology.Plumbing.Weight.Sublevel

/-!
# Signed Plumbing Lattice Complex, Koszul Product, Euler Characteristic, and One-Vertex Bridge

Bridges the oriented `R[U]`-valued plumbing lattice homology of
`TauCeti.LowDimTopology.Plumbing.Signed` and the `𝔽₂[U]`-valued lattice homology theory of
`TauCeti`, proved under standard Lean axioms:

1. **Base change and mod-`2` reduction** (`signedLatticeShortComplex_modTwo_reduction`).
2. **Disjoint-sum order and signed Koszul Leibniz rule**
   (`signedLatticeDifferential_disjointSum_split`, `exists_disjointSum_plumbing_witness`).
3. **Cubical grading, signed augmentation, and Euler characteristic**
   (`signedLatticeHomology_eulerChar_exact`).
4. **Rank-one and one-vertex witnesses** (`singleVertexFraming_plumbing_witness`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Polynomial TauCeti

namespace LowDimTopology.FilteredGridPlumbingInterop

universe u v

/-! ### 1. Base Change, Homology Classes, and Modulo-2 Reduction -/

section BaseChange

variable {V : Type u}

/-- Base-change map on signed plumbing chains induced by a ring homomorphism `f : R →+* S`. -/
def signedLatticeMapRange {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (PlumbingCube V →₀ R[X]) →ₛₗ[Polynomial.mapRingHom f] (PlumbingCube V →₀ S[X]) :=
  Finsupp.mapRange.linearMap (Polynomial.mapRingHom f).toSemilinearMap

/-- Unapplied definitional unfolding of `signedLatticeMapRange`. -/
theorem signedLatticeMapRange_def {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    signedLatticeMapRange (V := V) f =
      Finsupp.mapRange.linearMap (Polynomial.mapRingHom f).toSemilinearMap := by
  rw [signedLatticeMapRange]

/-- Applied form of `signedLatticeMapRange`. -/
theorem signedLatticeMapRange_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c : PlumbingCube V →₀ R[X]) : signedLatticeMapRange f c =
      Finsupp.mapRange (Polynomial.map f) (Polynomial.map_zero f) c := by
  rw [signedLatticeMapRange]; rfl

/-- `signedLatticeMapRange` on a single cube generator. -/
@[simp] theorem signedLatticeMapRange_single {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (C : PlumbingCube V) (a : R[X]) : signedLatticeMapRange f
      (Finsupp.single C a) = Finsupp.single C (a.map f) := by
  rw [signedLatticeMapRange_apply, Finsupp.mapRange_single]

/-- `signedLatticeMapRange` along `RingHom.id R` acts as the identity. -/
@[simp] theorem signedLatticeMapRange_id {R : Type*} [CommRing R] (c : PlumbingCube V →₀ R[X]) :
    signedLatticeMapRange (RingHom.id R) c = c := by ext C; simp [signedLatticeMapRange_apply]

/-- Composition of `signedLatticeMapRange` agrees with `g.comp f`. -/
@[simp] theorem signedLatticeMapRange_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) (c : PlumbingCube V →₀ R[X]) :
    signedLatticeMapRange g (signedLatticeMapRange f c) = signedLatticeMapRange (g.comp f) c := by
  ext C; simp [signedLatticeMapRange_apply, Polynomial.map_map]

section DifferentialNaturality

variable [LinearOrder V] [Fintype V]

/-- Generator-level base-change naturality of `signedLatticeDifferentialOnGenerator`. -/
theorem signedLatticeDifferentialOnGenerator_mapRange {R S : Type*} [CommRing R] [CommRing S]
    (P : PlumbingGraph V) (k : P.characteristicVectors) (f : R →+* S) (C : PlumbingCube V) :
    signedLatticeMapRange f (P.signedLatticeDifferentialOnGenerator R k C) =
      P.signedLatticeDifferentialOnGenerator S k C :=
  P.mapRange_signedLatticeDifferentialOnGenerator f k C

/-- Chain-level base-change naturality of `signedLatticeDifferential`. -/
theorem signedLatticeDifferential_signedLatticeMapRange {R S : Type*} [CommRing R] [CommRing S]
    (P : PlumbingGraph V) (k : P.characteristicVectors) (f : R →+* S)
    (c : PlumbingCube V →₀ R[X]) : P.signedLatticeDifferential S k (signedLatticeMapRange f c) =
      signedLatticeMapRange f (P.signedLatticeDifferential R k c) :=
  P.signedLatticeDifferential_mapRange f k c

/-- Base change preserves signed lattice cycles. -/
theorem signedLatticeMapRange_mem_ker {R S : Type*} [CommRing R] [CommRing S] (P : PlumbingGraph V)
    (k : P.characteristicVectors) (f : R →+* S) {c : PlumbingCube V →₀ R[X]}
    (hc : c ∈ LinearMap.ker (P.signedLatticeDifferential R k)) :
    signedLatticeMapRange f c ∈ LinearMap.ker (P.signedLatticeDifferential S k) := by
  rw [LinearMap.mem_ker] at hc ⊢; rw [signedLatticeDifferential_signedLatticeMapRange, hc, map_zero]

/-- Base change preserves signed lattice boundaries. -/
theorem signedLatticeMapRange_mem_range {R S : Type*} [CommRing R] [CommRing S]
    (P : PlumbingGraph V) (k : P.characteristicVectors) (f : R →+* S) {c : PlumbingCube V →₀ R[X]}
    (hc : c ∈ LinearMap.range (P.signedLatticeDifferential R k)) :
    signedLatticeMapRange f c ∈ LinearMap.range (P.signedLatticeDifferential S k) := by
  obtain ⟨b, rfl⟩ := hc
  exact ⟨signedLatticeMapRange f b, signedLatticeDifferential_signedLatticeMapRange P k f b⟩

private theorem shortComplex_eq_of_eq {C : Type*} [Category C] [HasZeroMorphisms C]
    {S₁ S₂ : ShortComplex C} (h₁ : S₁.X₁ = S₂.X₁) (h₂ : S₁.X₂ = S₂.X₂) (h₃ : S₁.X₃ = S₂.X₃)
    (hf : HEq S₁.f S₂.f) (hg : HEq S₁.g S₂.g) : S₁ = S₂ := by
  cases S₁; cases S₂; dsimp at h₁ h₂ h₃ hf hg; subst h₁ h₂ h₃; cases hf; cases hg; rfl

private theorem signedLatticeShortComplex_eq_moduleCatMk {R : Type*} [CommRing R]
    (P : PlumbingGraph V) (k : P.characteristicVectors) :
    P.signedLatticeShortComplex R k = ShortComplex.moduleCatMk (P.signedLatticeDifferential R k)
      (P.signedLatticeDifferential R k) (P.signedLatticeDifferential_comp_self R k) :=
  shortComplex_eq_of_eq (P.signedLatticeShortComplex_X₁ R k) (P.signedLatticeShortComplex_X₂ R k)
    (P.signedLatticeShortComplex_X₃ R k) (P.signedLatticeShortComplex_f R k)
    (P.signedLatticeShortComplex_g R k)

private def signedBoundaries (P : PlumbingGraph V) (R : Type*) [CommRing R]
    (k : P.characteristicVectors) :
    Submodule R[X] (LinearMap.ker (P.signedLatticeDifferential R k)) :=
  LinearMap.range ((P.signedLatticeDifferential R k).codRestrict _ fun x ↦
    LinearMap.mem_ker.mpr <| LinearMap.congr_fun (P.signedLatticeDifferential_comp_self R k) x)

private def signedLatticeHomologyQuotientEquiv {R : Type*} [CommRing R] (P : PlumbingGraph V)
    (k : P.characteristicVectors) : P.signedLatticeHomology R k ≃ₗ[R[X]]
      (LinearMap.ker (P.signedLatticeDifferential R k) ⧸ signedBoundaries P R k) :=
  (eqToIso (by rw [P.signedLatticeHomology_def R k,
    signedLatticeShortComplex_eq_moduleCatMk P k])).toLinearEquiv.trans
    (ShortComplex.moduleCatMk (P.signedLatticeDifferential R k) (P.signedLatticeDifferential R k)
      (P.signedLatticeDifferential_comp_self R k)).moduleCatHomologyIso.toLinearEquiv

/-- The homology class `[c] ∈ P.signedLatticeHomology R k` of a signed lattice cycle `c`. -/
def signedLatticeHomologyClass (P : PlumbingGraph V) (R : Type*) [CommRing R]
    (k : P.characteristicVectors) (c : PlumbingCube V →₀ R[X])
    (hc : P.signedLatticeDifferential R k c = 0) : P.signedLatticeHomology R k :=
  (signedLatticeHomologyQuotientEquiv (R := R) P k).symm (Submodule.Quotient.mk ⟨c,
    LinearMap.mem_ker.mpr hc⟩)

/-- A signed cycle represents `0` in `signedLatticeHomology` iff it is a signed boundary. -/
@[simp] theorem signedLatticeHomologyClass_eq_zero_iff {R : Type*} [CommRing R]
    (P : PlumbingGraph V) (k : P.characteristicVectors) (c : PlumbingCube V →₀ R[X])
    (hc : P.signedLatticeDifferential R k c = 0) : signedLatticeHomologyClass P R k c hc = 0 ↔
      c ∈ LinearMap.range (P.signedLatticeDifferential R k) := by
  rw [signedLatticeHomologyClass, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, congrArg Subtype.val hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩⟩

/-- Scalar multiplication of a signed homology class matches the class of the scaled cycle. -/
@[simp] theorem signedLatticeHomologyClass_smul {R : Type*} [CommRing R] (P : PlumbingGraph V)
    (k : P.characteristicVectors) (a : R[X]) (c : PlumbingCube V →₀ R[X])
    (hc : P.signedLatticeDifferential R k c = 0) : a • signedLatticeHomologyClass P R k c hc =
      signedLatticeHomologyClass P R k (a • c) (by rw [map_smul, hc, smul_zero]) := by
  rw [signedLatticeHomologyClass, signedLatticeHomologyClass, ← map_smul]; rfl

/-- Two signed cycles represent the same homology class iff their difference is a boundary. -/
theorem signedLatticeHomologyClass_eq_iff {R : Type*} [CommRing R] (P : PlumbingGraph V)
    (k : P.characteristicVectors) (c₁ c₂ : PlumbingCube V →₀ R[X])
    (hc₁ : P.signedLatticeDifferential R k c₁ = 0)
    (hc₂ : P.signedLatticeDifferential R k c₂ = 0) :
    signedLatticeHomologyClass P R k c₁ hc₁ = signedLatticeHomologyClass P R k c₂ hc₂ ↔
      c₁ - c₂ ∈ LinearMap.range (P.signedLatticeDifferential R k) := by
  rw [← sub_eq_zero, ← signedLatticeHomologyClass_eq_zero_iff P k (c₁ - c₂)
    (by rw [map_sub, hc₁, hc₂, sub_zero]), signedLatticeHomologyClass,
    signedLatticeHomologyClass, signedLatticeHomologyClass, ← map_sub]; rfl

/-- The semilinear map on signed lattice homology induced by `f : R →+* S`. -/
def signedLatticeHomologyBaseChange {R S : Type*} [CommRing R] [CommRing S]
    (P : PlumbingGraph V) (k : P.characteristicVectors) (f : R →+* S) :
    P.signedLatticeHomology R k →ₛₗ[Polynomial.mapRingHom f] P.signedLatticeHomology S k :=
  let kerMap : LinearMap.ker (P.signedLatticeDifferential R k) →ₛₗ[Polynomial.mapRingHom f]
      LinearMap.ker (P.signedLatticeDifferential S k) :=
    { toFun := fun z ↦ ⟨signedLatticeMapRange f z.1, signedLatticeMapRange_mem_ker P k f z.2⟩
      map_add' := fun z w ↦ Subtype.ext (map_add _ z.1 w.1)
      map_smul' := fun a z ↦ Subtype.ext (map_smulₛₗ _ a z.1) }
  have hB : signedBoundaries P R k ≤ Submodule.comap kerMap (signedBoundaries P S k) := by
    rintro _ ⟨b, rfl⟩
    exact ⟨signedLatticeMapRange f b,
      Subtype.ext (signedLatticeDifferential_signedLatticeMapRange P k f b)⟩
  ((signedLatticeHomologyQuotientEquiv P k).symm.toLinearMap.comp
    (Submodule.mapQ _ _ kerMap hB)).comp (signedLatticeHomologyQuotientEquiv P k).toLinearMap

/-- `signedLatticeHomologyBaseChange` acts on homology classes via `signedLatticeMapRange`. -/
@[simp] theorem signedLatticeHomologyBaseChange_class {R S : Type*} [CommRing R] [CommRing S]
    (P : PlumbingGraph V) (k : P.characteristicVectors) (f : R →+* S)
    (c : PlumbingCube V →₀ R[X]) (hc : P.signedLatticeDifferential R k c = 0) :
    signedLatticeHomologyBaseChange P k f (signedLatticeHomologyClass P R k c hc) =
      signedLatticeHomologyClass P S k (signedLatticeMapRange f c)
        (by rw [signedLatticeDifferential_signedLatticeMapRange, hc, map_zero]) := by
  simp [signedLatticeHomologyBaseChange, signedLatticeHomologyClass]

private theorem signedLatticeHomology_induction {R : Type*} [CommRing R] (P : PlumbingGraph V)
    (k : P.characteristicVectors) {motive : P.signedLatticeHomology R k → Prop}
    (h : ∀ c hc, motive (signedLatticeHomologyClass P R k c hc)) (y) : motive y := by
  obtain ⟨q, rfl⟩ := (signedLatticeHomologyQuotientEquiv P k).symm.surjective y
  induction q using Submodule.Quotient.induction_on with
  | _ z => exact h z.1 (LinearMap.mem_ker.mp z.2)

/-- Base change on signed lattice homology along `RingHom.id R` acts as the identity. -/
theorem signedLatticeHomologyBaseChange_id {R : Type*} [CommRing R] (P : PlumbingGraph V)
    (k : P.characteristicVectors) (y : P.signedLatticeHomology R k) :
    signedLatticeHomologyBaseChange P k (RingHom.id R) y = y := by
  induction y using signedLatticeHomology_induction P k with
  | h c hc => rw [signedLatticeHomologyBaseChange_class]; congr 1; exact signedLatticeMapRange_id c

/-- Base change on signed lattice homology is functorial in ring homomorphisms. -/
theorem signedLatticeHomologyBaseChange_comp {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] (P : PlumbingGraph V) (k : P.characteristicVectors) (g : S →+* T) (f : R →+* S)
    (y : P.signedLatticeHomology R k) : signedLatticeHomologyBaseChange P k g
      (signedLatticeHomologyBaseChange P k f y) = signedLatticeHomologyBaseChange P k (g.comp f) y
    := by
  induction y using signedLatticeHomology_induction P k with
  | h c hc => simp only [signedLatticeHomologyBaseChange_class, signedLatticeMapRange_comp]

/-- Over `ZMod 2`, the signed lattice short complex equals `P.latticeShortComplex k`. -/
theorem signedLatticeShortComplex_zmod_two (P : PlumbingGraph V) (k : P.characteristicVectors) :
    P.signedLatticeShortComplex (ZMod 2) k = P.latticeShortComplex k := shortComplex_eq_of_eq
  ((P.signedLatticeShortComplex_X₁ (ZMod 2) k).trans (P.latticeShortComplex_X₁ k).symm)
  ((P.signedLatticeShortComplex_X₂ (ZMod 2) k).trans (P.latticeShortComplex_X₂ k).symm)
  ((P.signedLatticeShortComplex_X₃ (ZMod 2) k).trans (P.latticeShortComplex_X₃ k).symm)
  ((P.signedLatticeShortComplex_f (ZMod 2) k).trans <| by
    rw [P.signedLatticeDifferential_zmod_two k]; exact (P.latticeShortComplex_f k).symm)
  ((P.signedLatticeShortComplex_g (ZMod 2) k).trans <| by
    rw [P.signedLatticeDifferential_zmod_two k]; exact (P.latticeShortComplex_g k).symm)

/-- Canonical isomorphism `P.signedLatticeHomology (ZMod 2) k ≅ P.latticeHomology k`. -/
def signedLatticeHomologyZModTwoIso (P : PlumbingGraph V) (k : P.characteristicVectors) :
    P.signedLatticeHomology (ZMod 2) k ≅ P.latticeHomology k := eqToIso <| by
  rw [P.signedLatticeHomology_def (ZMod 2) k, P.latticeHomology_def k,
    signedLatticeShortComplex_zmod_two]

/-- Semilinear reduction map `P.signedLatticeHomology R k →ₛₗ[...] P.latticeHomology k`. -/
def signedLatticeHomologyModTwoReduction {R : Type*} [CommRing R] (P : PlumbingGraph V)
    (k : P.characteristicVectors) (f : R →+* ZMod 2) :
    P.signedLatticeHomology R k →ₛₗ[Polynomial.mapRingHom f] P.latticeHomology k :=
  (signedLatticeHomologyZModTwoIso P k).hom.hom.comp (signedLatticeHomologyBaseChange P k f)

/-- Modulo-`2` differential compatibility for any ring homomorphism `f : R →+* ZMod 2`. -/
theorem latticeDifferential_signedLatticeMapRange {R : Type*} [CommRing R] (P : PlumbingGraph V)
    (k : P.characteristicVectors) (f : R →+* ZMod 2) (c : PlumbingCube V →₀ R[X]) :
    P.latticeDifferential k (signedLatticeMapRange f c) =
      signedLatticeMapRange f (P.signedLatticeDifferential R k c) := by
  rw [← P.signedLatticeDifferential_zmod_two k, signedLatticeDifferential_signedLatticeMapRange]

/-- **Modulo-`2` reduction of the signed plumbing lattice short complex**. -/
theorem signedLatticeShortComplex_modTwo_reduction {R : Type*} [CommRing R]
    (P : PlumbingGraph V) (k : P.characteristicVectors) (f : R →+* ZMod 2) :
    P.signedLatticeShortComplex (ZMod 2) k = P.latticeShortComplex k ∧
      Nonempty (P.signedLatticeHomology (ZMod 2) k ≅ P.latticeHomology k) ∧
      (∀ c : PlumbingCube V →₀ R[X], P.latticeDifferential k (signedLatticeMapRange f c) =
        signedLatticeMapRange f (P.signedLatticeDifferential R k c)) ∧
      (∀ (c : PlumbingCube V →₀ R[X]) (hc : P.signedLatticeDifferential R k c = 0),
        signedLatticeHomologyModTwoReduction P k f (signedLatticeHomologyClass P R k c hc) =
          (signedLatticeHomologyZModTwoIso P k).hom (signedLatticeHomologyClass P (ZMod 2) k
            (signedLatticeMapRange f c)
            (by rw [signedLatticeDifferential_signedLatticeMapRange, hc, map_zero]))) ∧
      (∀ c : PlumbingCube V →₀ ℤ[X], P.latticeDifferential k (signedLatticeMapRange
          (Int.castRingHom (ZMod 2)) c) = signedLatticeMapRange (Int.castRingHom (ZMod 2))
            (P.signedLatticeDifferential ℤ k c)) ∧
      (∀ (c : PlumbingCube V →₀ ℤ[X]) (hc : P.signedLatticeDifferential ℤ k c = 0),
        signedLatticeHomologyModTwoReduction P k (Int.castRingHom (ZMod 2))
            (signedLatticeHomologyClass P ℤ k c hc) = (signedLatticeHomologyZModTwoIso P k).hom
              (signedLatticeHomologyClass P (ZMod 2) k
                (signedLatticeMapRange (Int.castRingHom (ZMod 2)) c)
                (by rw [signedLatticeDifferential_signedLatticeMapRange, hc, map_zero]))) :=
  ⟨signedLatticeShortComplex_zmod_two P k, ⟨signedLatticeHomologyZModTwoIso P k⟩,
    latticeDifferential_signedLatticeMapRange P k f,
    fun _ _ ↦ by simp [signedLatticeHomologyModTwoReduction],
    latticeDifferential_signedLatticeMapRange P k (Int.castRingHom (ZMod 2)),
    fun _ _ ↦ by simp [signedLatticeHomologyModTwoReduction]⟩

end DifferentialNaturality

end BaseChange

/-! ### 2. Disjoint-Sum Linear Order, Signed External Product, and Koszul Leibniz Rule -/

section DisjointUnionKoszul

/-- Canonical linear order on a disjoint sum `V₁ ⊕ V₂` placing `Sum.inl u < Sum.inr v`. -/
@[instance_reducible]
def disjointSumLinearOrder (V₁ V₂ : Type*) [LinearOrder V₁] [LinearOrder V₂] :
    LinearOrder (V₁ ⊕ V₂) where
  le := Sum.Lex (· ≤ ·) (· ≤ ·); lt := Sum.Lex (· < ·) (· < ·)
  le_refl := refl_of _; le_trans _ _ _ := trans_of _; le_antisymm _ _ := antisymm_of _
  le_total := total_of _
  lt_iff_le_not_ge
    | .inl _, .inl _ => by simp only [Sum.lex_inl_inl, lt_iff_le_not_ge]
    | .inl u₁, .inr v₂ => ⟨fun _ ↦ ⟨Sum.Lex.sep u₁ v₂, by rintro ⟨⟩⟩, fun _ ↦ Sum.Lex.sep u₁ v₂⟩
    | .inr _, .inl _ => ⟨by rintro ⟨⟩, by rintro ⟨⟨⟩, _⟩⟩
    | .inr _, .inr _ => by simp only [Sum.lex_inr_inr, lt_iff_le_not_ge]
  toDecidableLE
    | .inl u₁, .inl u₂ => decidable_of_iff (u₁ ≤ u₂) Sum.lex_inl_inl.symm
    | .inl _, .inr _ => isTrue (Sum.Lex.sep _ _)
    | .inr _, .inl _ => isFalse (by rintro ⟨⟩)
    | .inr v₁, .inr v₂ => decidable_of_iff (v₁ ≤ v₂) Sum.lex_inr_inr.symm
  toDecidableLT
    | .inl u₁, .inl u₂ => decidable_of_iff (u₁ < u₂) Sum.lex_inl_inl.symm
    | .inl _, .inr _ => isTrue (Sum.Lex.sep _ _)
    | .inr _, .inl _ => isFalse (by rintro ⟨⟩)
    | .inr v₁, .inr v₂ => decidable_of_iff (v₁ < v₂) Sum.lex_inr_inr.symm
  toDecidableEq := @instDecidableEqSum V₁ V₂ _ _

/-- The **cubical parity sign** involution `C ↦ (-1)^C.dimension • C` on signed chains. -/
def signedCubicalParitySign {V : Type*} (R : Type*) [CommRing R] :
    (PlumbingCube V →₀ R[X]) →ₗ[R[X]] (PlumbingCube V →₀ R[X]) :=
  Finsupp.lsum R[X] fun C ↦ (-1 : R[X]) ^ C.dimension • Finsupp.lsingle C

/-- Action of `signedCubicalParitySign` on a single cube generator. -/
@[simp] theorem signedCubicalParitySign_single {V : Type*} (R : Type*) [CommRing R]
    (C : PlumbingCube V) (a : R[X]) : signedCubicalParitySign R (Finsupp.single C a) =
      (-1 : R[X]) ^ C.dimension • Finsupp.single C a := by
  simp [signedCubicalParitySign, Finsupp.lsum_single]

/-- `signedCubicalParitySign` squares to the identity linear map. -/
@[simp] theorem signedCubicalParitySign_comp_self {V : Type*} (R : Type*) [CommRing R] :
    (signedCubicalParitySign (V := V) R).comp (signedCubicalParitySign R) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun C ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, signedCubicalParitySign_single,
    map_smul, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, LinearMap.id_apply]

/-- Over `ZMod 2`, `signedCubicalParitySign` is the identity map. -/
@[simp] theorem signedCubicalParitySign_zmod_two {V : Type*} :
    signedCubicalParitySign (V := V) (ZMod 2) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun C ↦ LinearMap.ext_ring ?_; simp [CharTwo.neg_one_eq_one]

/-- Left direction index in a product cube under `disjointSumLinearOrder` agrees with `C₁`. -/
theorem directionIndex_prod_inl {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) (u : V₁) :
    @PlumbingCube.directionIndex (V₁ ⊕ V₂) (disjointSumLinearOrder V₁ V₂)
        ({ base := Sum.elim C₁.base C₂.base,
           directions := C₁.directions.disjSum C₂.directions } : PlumbingCube (V₁ ⊕ V₂))
        (Sum.inl u) = C₁.directionIndex u := by
  rw [@PlumbingCube.directionIndex_def (V₁ ⊕ V₂) (disjointSumLinearOrder V₁ V₂),
    PlumbingCube.directionIndex_def, Finset.card_filter, Finset.card_filter, Finset.sum_disjSum]
  have hL : ∀ x ∈ C₁.directions, (if (disjointSumLinearOrder V₁ V₂).le (.inl x) (.inl u) then
    1 else 0) = if x ≤ u then 1 else 0 := fun x _ ↦ if_congr Sum.lex_inl_inl rfl rfl
  have hR : ∀ y ∈ C₂.directions, (if (disjointSumLinearOrder V₁ V₂).le (.inr y) (.inl u) then
    1 else 0) = 0 := fun y _ ↦ ite_eq_right_iff.mpr (by rintro ⟨⟩)
  rw [Finset.sum_congr rfl hL, Finset.sum_eq_zero hR, add_zero]

/-- Right direction index in a product cube under `disjointSumLinearOrder` shifts by
`C₁.dimension`. -/
theorem directionIndex_prod_inr {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) (v : V₂) :
    @PlumbingCube.directionIndex (V₁ ⊕ V₂) (disjointSumLinearOrder V₁ V₂)
        ({ base := Sum.elim C₁.base C₂.base,
           directions := C₁.directions.disjSum C₂.directions } : PlumbingCube (V₁ ⊕ V₂))
        (Sum.inr v) = C₁.dimension + C₂.directionIndex v := by
  rw [@PlumbingCube.directionIndex_def (V₁ ⊕ V₂) (disjointSumLinearOrder V₁ V₂),
    PlumbingCube.directionIndex_def, Finset.card_filter, Finset.card_filter, Finset.sum_disjSum]
  have hL : (∑ x ∈ C₁.directions, if (disjointSumLinearOrder V₁ V₂).le (.inl x) (.inr v) then
      1 else 0) = C₁.dimension := (Finset.sum_congr rfl fun x _ ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Sum.Lex.sep x v) h).trans (by simp [PlumbingCube.dimension])
  have hR : ∀ y ∈ C₂.directions, (if (disjointSumLinearOrder V₁ V₂).le (.inr y) (.inr v) then
    1 else 0) = if y ≤ v then 1 else 0 := fun y _ ↦ if_congr Sum.lex_inr_inr rfl rfl
  rw [hL, Finset.sum_congr rfl hR]

/-- The `R[U]`-bilinear **signed external chain product** on `V₁ ⊕ V₂`. -/
def signedExternalProduct {V₁ V₂ : Type*} (R : Type*) [CommRing R] :
    (PlumbingCube V₁ →₀ R[X]) →ₗ[R[X]]
      (PlumbingCube V₂ →₀ R[X]) →ₗ[R[X]] (PlumbingCube (V₁ ⊕ V₂) →₀ R[X]) :=
  Finsupp.lsum R[X] fun C₁ ↦ LinearMap.smulRight (LinearMap.id : R[X] →ₗ[R[X]] R[X])
    (Finsupp.lmapDomain R[X] R[X] fun C₂ ↦
      ({ base := Sum.elim C₁.base C₂.base,
         directions := C₁.directions.disjSum C₂.directions } : PlumbingCube (V₁ ⊕ V₂)))

/-- Evaluation of `signedExternalProduct` on single-cube basis elements. -/
@[simp] theorem signedExternalProduct_single_single {V₁ V₂ : Type*} (R : Type*) [CommRing R]
    (C₁ : PlumbingCube V₁) (a₁ : R[X]) (C₂ : PlumbingCube V₂) (a₂ : R[X]) :
    signedExternalProduct R (Finsupp.single C₁ a₁) (Finsupp.single C₂ a₂) = Finsupp.single
      ({ base := Sum.elim C₁.base C₂.base,
         directions := C₁.directions.disjSum C₂.directions } : PlumbingCube (V₁ ⊕ V₂))
      (a₁ * a₂) := by
  classical
  simp [signedExternalProduct, Finsupp.lsum_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul]

private lemma erase_disjSum_inl {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (S₁ : Finset V₁) (S₂ : Finset V₂) (v₁ : V₁) :
    (S₁.disjSum S₂).erase (.inl v₁) = (S₁.erase v₁).disjSum S₂ := by
  ext z; cases z <;> simp [Finset.mem_erase]

private lemma erase_disjSum_inr {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (S₁ : Finset V₁) (S₂ : Finset V₂) (v₂ : V₂) :
    (S₁.disjSum S₂).erase (.inr v₂) = S₁.disjSum (S₂.erase v₂) := by
  ext z; cases z <;> simp [Finset.mem_erase]

private lemma sumElim_add_single_inl {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (x₁ : V₁ → ℤ) (x₂ : V₂ → ℤ) (v₁ : V₁) :
    Sum.elim x₁ x₂ + Pi.single (.inl v₁) (1 : ℤ) = Sum.elim (x₁ + Pi.single v₁ 1) x₂ := by
  funext z; cases z <;> simp [Pi.single_apply]

private lemma sumElim_add_single_inr {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (x₁ : V₁ → ℤ) (x₂ : V₂ → ℤ) (v₂ : V₂) :
    Sum.elim x₁ x₂ + Pi.single (.inr v₂) (1 : ℤ) = Sum.elim x₁ (x₂ + Pi.single v₂ 1) := by
  funext z; cases z <;> simp [Pi.single_apply]

private lemma intersectionForm_disjointSum_sumElim {V₁ V₂ : Type*} [DecidableEq V₁]
    [DecidableEq V₂] [Fintype V₁] [Fintype V₂] {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    {P : PlumbingGraph (V₁ ⊕ V₂)} (hG : P.toSimpleGraph = P₁.toSimpleGraph.sum P₂.toSimpleGraph)
    (hw : P.weight = Sum.elim P₁.weight P₂.weight) (x₁ y₁ : V₁ → ℤ) (x₂ y₂ : V₂ → ℤ) :
    P.intersectionForm (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) =
      P₁.intersectionForm x₁ y₁ + P₂.intersectionForm x₂ y₂ := by
  rw [P.intersectionForm_apply_weight_add_adj, P₁.intersectionForm_apply_weight_add_adj,
    P₂.intersectionForm_apply_weight_add_adj, hw]
  have h₁₁ (i j : V₁) : (if P.toSimpleGraph.Adj (.inl i) (.inl j) then x₁ i * y₁ j else 0) =
      if P₁.toSimpleGraph.Adj i j then x₁ i * y₁ j else 0 :=
    ite_congr (by rw [hG, SimpleGraph.sum_adj_inl]) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h₂₂ (i j : V₂) : (if P.toSimpleGraph.Adj (.inr i) (.inr j) then x₂ i * y₂ j else 0) =
      if P₂.toSimpleGraph.Adj i j then x₂ i * y₂ j else 0 :=
    ite_congr (by rw [hG, SimpleGraph.sum_adj_inr]) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h₁₂ (i : V₁) (j : V₂) : (if P.toSimpleGraph.Adj (.inl i) (.inr j) then x₁ i * y₂ j else 0)
      = 0 := ite_eq_right_iff.mpr fun h ↦ absurd (hG ▸ h) (SimpleGraph.not_adj_sum_inl_inr _ _)
  have h₂₁ (i : V₂) (j : V₁) : (if P.toSimpleGraph.Adj (.inr i) (.inl j) then x₂ i * y₁ j else 0)
      = 0 := ite_eq_right_iff.mpr fun h ↦ absurd (hG ▸ h).symm (SimpleGraph.not_adj_sum_inl_inr _ _)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h₁₁, h₂₂, h₁₂, h₂₁,
    Finset.sum_const_zero, add_zero, zero_add]; ring

private lemma characteristicWeight_disjointSum_sumElim {V₁ V₂ : Type*} [DecidableEq V₁]
    [DecidableEq V₂] [Fintype V₁] [Fintype V₂] {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    {P : PlumbingGraph (V₁ ⊕ V₂)} (hG : P.toSimpleGraph = P₁.toSimpleGraph.sum P₂.toSimpleGraph)
    (hw : P.weight = Sum.elim P₁.weight P₂.weight) {k₁ : P₁.characteristicVectors}
    {k₂ : P₂.characteristicVectors} {k : P.characteristicVectors} (hk : k.val =
      Sum.elim k₁.val k₂.val) (x₁ : V₁ → ℤ) (x₂ : V₂ → ℤ) : P.characteristicWeight k
      (Sum.elim x₁ x₂) = P₁.characteristicWeight k₁ x₁ + P₂.characteristicWeight k₂ x₂ := by
  suffices 2 * P.characteristicWeight k (Sum.elim x₁ x₂) =
      2 * (P₁.characteristicWeight k₁ x₁ + P₂.characteristicWeight k₂ x₂) by linarith
  rw [P.two_mul_characteristicWeight, mul_add, P₁.two_mul_characteristicWeight,
    P₂.two_mul_characteristicWeight, P.characteristicWeightNumerator_def,
    P₁.characteristicWeightNumerator_def, P₂.characteristicWeightNumerator_def, hk,
    Fintype.sum_sum_type, intersectionForm_disjointSum_sumElim hG hw]
  simp only [Sum.elim_inl, Sum.elim_inr]; ring

private lemma characteristicCubeWeight_disjointSum_sumElim {V₁ V₂ : Type*} [DecidableEq V₁]
    [DecidableEq V₂] [Fintype V₁] [Fintype V₂] {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    {P : PlumbingGraph (V₁ ⊕ V₂)} (hG : P.toSimpleGraph = P₁.toSimpleGraph.sum P₂.toSimpleGraph)
    (hw : P.weight = Sum.elim P₁.weight P₂.weight) {k₁ : P₁.characteristicVectors}
    {k₂ : P₂.characteristicVectors} {k : P.characteristicVectors} (hk : k.val =
      Sum.elim k₁.val k₂.val) (x₁ : V₁ → ℤ) (x₂ : V₂ → ℤ) (S₁ : Finset V₁) (S₂ : Finset V₂) :
    P.characteristicCubeWeight k (Sum.elim x₁ x₂) (S₁.disjSum S₂) =
      P₁.characteristicCubeWeight k₁ x₁ S₁ + P₂.characteristicCubeWeight k₂ x₂ S₂ := by
  classical
  have hcv (u₁ : V₁ → ℤ) (u₂ : V₂ → ℤ) (T₁ : Finset V₁) (T₂ : Finset V₂) :
      PlumbingGraph.cubeVertex (Sum.elim u₁ u₂) (T₁.disjSum T₂) =
        Sum.elim (PlumbingGraph.cubeVertex u₁ T₁) (PlumbingGraph.cubeVertex u₂ T₂) :=
    funext fun z ↦ by cases z <;> simp [PlumbingGraph.cubeVertex_apply]
  refine le_antisymm (P.characteristicCubeWeight_le k fun y hy ↦ ?_) ?_
  · obtain ⟨T, hT, rfl⟩ := (PlumbingGraph.mem_cubeVertices _ _ y).mp hy
    have hTs := Finset.subset_disjSum.mp hT
    rw [← Finset.toLeft_disjSum_toRight (u := T), hcv,
      characteristicWeight_disjointSum_sumElim hG hw hk]
    exact add_le_add (P₁.characteristicWeight_cubeVertex_le_characteristicCubeWeight k₁ hTs.1 x₁)
      (P₂.characteristicWeight_cubeVertex_le_characteristicCubeWeight k₂ hTs.2 x₂)
  · obtain ⟨y₁, hy₁, hwy₁⟩ := P₁.exists_characteristicWeight_eq_characteristicCubeWeight k₁ x₁ S₁
    obtain ⟨y₂, hy₂, hwy₂⟩ := P₂.exists_characteristicWeight_eq_characteristicCubeWeight k₂ x₂ S₂
    obtain ⟨T₁, hT₁, rfl⟩ := (PlumbingGraph.mem_cubeVertices _ _ y₁).mp hy₁
    obtain ⟨T₂, hT₂, rfl⟩ := (PlumbingGraph.mem_cubeVertices _ _ y₂).mp hy₂
    rw [← hwy₁, ← hwy₂, ← characteristicWeight_disjointSum_sumElim hG hw hk, ← hcv]
    exact P.characteristicWeight_cubeVertex_le_characteristicCubeWeight k
      (Finset.disjSum_mono hT₁ hT₂) (Sum.elim x₁ x₂)

private lemma charExp_disjSum_inl {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    [Fintype V₁] [Fintype V₂] {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    {P : PlumbingGraph (V₁ ⊕ V₂)} (hG : P.toSimpleGraph = P₁.toSimpleGraph.sum P₂.toSimpleGraph)
    (hw : P.weight = Sum.elim P₁.weight P₂.weight) {k₁ : P₁.characteristicVectors}
    {k₂ : P₂.characteristicVectors} {k : P.characteristicVectors} (hk : k.val =
      Sum.elim k₁.val k₂.val) (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) (v₁ : V₁) :
    PlumbingCube.characteristicLowerFaceExponent P k
        ({ base := Sum.elim C₁.base C₂.base,
           directions := C₁.directions.disjSum C₂.directions } : PlumbingCube (V₁ ⊕ V₂))
        (Sum.inl v₁) = PlumbingCube.characteristicLowerFaceExponent P₁ k₁ C₁ v₁ ∧
      ∀ (hv₁ : v₁ ∈ C₁.directions), PlumbingCube.characteristicUpperFaceExponent P k
        ({ base := Sum.elim C₁.base C₂.base,
           directions := C₁.directions.disjSum C₂.directions } : PlumbingCube (V₁ ⊕ V₂))
        (Finset.inl_mem_disjSum.mpr hv₁) =
          PlumbingCube.characteristicUpperFaceExponent P₁ k₁ C₁ hv₁ := by
  refine ⟨Nat.cast_injective (R := ℤ) ?_, fun hv₁ ↦ Nat.cast_injective (R := ℤ) ?_⟩ <;>
    simp only [PlumbingCube.characteristicLowerFaceExponent_natCast,
      PlumbingCube.characteristicUpperFaceExponent_natCast, PlumbingCube.characteristicWeight_def,
      PlumbingCube.eraseDirection_base, PlumbingCube.eraseDirection_directions,
      PlumbingCube.upperFace_base, PlumbingCube.upperFace_directions, erase_disjSum_inl,
      sumElim_add_single_inl, characteristicCubeWeight_disjointSum_sumElim hG hw hk] <;> omega

private lemma charExp_disjSum_inr {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    [Fintype V₁] [Fintype V₂] {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    {P : PlumbingGraph (V₁ ⊕ V₂)} (hG : P.toSimpleGraph = P₁.toSimpleGraph.sum P₂.toSimpleGraph)
    (hw : P.weight = Sum.elim P₁.weight P₂.weight) {k₁ : P₁.characteristicVectors}
    {k₂ : P₂.characteristicVectors} {k : P.characteristicVectors} (hk : k.val =
      Sum.elim k₁.val k₂.val) (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) (v₂ : V₂) :
    PlumbingCube.characteristicLowerFaceExponent P k
        ({ base := Sum.elim C₁.base C₂.base,
           directions := C₁.directions.disjSum C₂.directions } : PlumbingCube (V₁ ⊕ V₂))
        (Sum.inr v₂) = PlumbingCube.characteristicLowerFaceExponent P₂ k₂ C₂ v₂ ∧
      ∀ (hv₂ : v₂ ∈ C₂.directions), PlumbingCube.characteristicUpperFaceExponent P k
        ({ base := Sum.elim C₁.base C₂.base,
           directions := C₁.directions.disjSum C₂.directions } : PlumbingCube (V₁ ⊕ V₂))
        (Finset.inr_mem_disjSum.mpr hv₂) =
          PlumbingCube.characteristicUpperFaceExponent P₂ k₂ C₂ hv₂ := by
  refine ⟨Nat.cast_injective (R := ℤ) ?_, fun hv₂ ↦ Nat.cast_injective (R := ℤ) ?_⟩ <;>
    simp only [PlumbingCube.characteristicLowerFaceExponent_natCast,
      PlumbingCube.characteristicUpperFaceExponent_natCast, PlumbingCube.characteristicWeight_def,
      PlumbingCube.eraseDirection_base, PlumbingCube.eraseDirection_directions,
      PlumbingCube.upperFace_base, PlumbingCube.upperFace_directions, erase_disjSum_inr,
      sumElim_add_single_inr, characteristicCubeWeight_disjointSum_sumElim hG hw hk] <;> omega

private lemma signed_sum_attach_prod_directions {V₁ V₂ M : Type*} [AddCommMonoid M]
    (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂)
    (g : {z // z ∈ (C₁.directions.disjSum C₂.directions)} → M) :
    (C₁.directions.disjSum C₂.directions).attach.sum g =
      C₁.directions.attach.sum (fun u ↦ g ⟨Sum.inl u.1, Finset.inl_mem_disjSum.mpr u.2⟩) +
        C₂.directions.attach.sum (fun v ↦ g ⟨Sum.inr v.1, Finset.inr_mem_disjSum.mpr v.2⟩) := by
  classical
  rw [Finset.attach_eq_univ, Finset.attach_eq_univ, Finset.attach_eq_univ]
  let equiv : {u // u ∈ C₁.directions} ⊕ {v // v ∈ C₂.directions} ≃
      {z // z ∈ (C₁.directions.disjSum C₂.directions)} :=
    { toFun := Sum.elim (fun u ↦ ⟨.inl u.1, Finset.inl_mem_disjSum.mpr u.2⟩)
        (fun v ↦ ⟨.inr v.1, Finset.inr_mem_disjSum.mpr v.2⟩)
      invFun := fun
        | ⟨.inl u, hu⟩ => .inl ⟨u, Finset.inl_mem_disjSum.mp hu⟩
        | ⟨.inr v, hv⟩ => .inr ⟨v, Finset.inr_mem_disjSum.mp hv⟩
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun z ↦ by rcases z with ⟨u | v, _⟩ <;> rfl }
  rw [← equiv.sum_comp g, Fintype.sum_sum_type]; rfl

/-- Generator-level signed Koszul Leibniz rule on a disjoint sum under `disjointSumLinearOrder`. -/
theorem signedLatticeDifferentialOnGenerator_prod {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    [Fintype V₁] [Fintype V₂] {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    (P : PlumbingGraph (V₁ ⊕ V₂)) (hG : P.toSimpleGraph = P₁.toSimpleGraph.sum P₂.toSimpleGraph)
    (hw : P.weight = Sum.elim P₁.weight P₂.weight) (R : Type*) [CommRing R]
    {k₁ : P₁.characteristicVectors} {k₂ : P₂.characteristicVectors} (k : P.characteristicVectors)
    (hk : k.val = Sum.elim k₁.val k₂.val) (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) :
    @PlumbingGraph.signedLatticeDifferentialOnGenerator (V₁ ⊕ V₂)
        (disjointSumLinearOrder V₁ V₂) inferInstance R _ P k
        ({ base := Sum.elim C₁.base C₂.base,
           directions := C₁.directions.disjSum C₂.directions } : PlumbingCube (V₁ ⊕ V₂)) =
      signedExternalProduct R (P₁.signedLatticeDifferentialOnGenerator R k₁ C₁)
          (Finsupp.single C₂ 1) +
        signedExternalProduct R (signedCubicalParitySign R (Finsupp.single C₁ 1))
          (P₂.signedLatticeDifferentialOnGenerator R k₂ C₂) := by
  classical
  rw [@PlumbingGraph.signedLatticeDifferentialOnGenerator_def (V₁ ⊕ V₂)
      (disjointSumLinearOrder V₁ V₂) inferInstance R _,
    PlumbingGraph.signedLatticeDifferentialOnGenerator_def,
    PlumbingGraph.signedLatticeDifferentialOnGenerator_def, signed_sum_attach_prod_directions,
    signedCubicalParitySign_single, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    map_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hexp := charExp_disjSum_inl hG hw hk C₁ C₂ u.1
    rw [directionIndex_prod_inl, hexp.1, hexp.2 u.2]; simp [erase_disjSum_inl,
      sumElim_add_single_inl]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hexp := charExp_disjSum_inr hG hw hk C₁ C₂ v.1
    rw [directionIndex_prod_inr, hexp.1, hexp.2 v.2, pow_add]
    simp [erase_disjSum_inr, sumElim_add_single_inr, smul_smul]

/-- **Signed Koszul Leibniz rule** for the oriented lattice differential over any commutative ring
`R` under `disjointSumLinearOrder`: `∂(c₁ ⊠ c₂) = (∂ c₁) ⊠ c₂ + ((-1)^deg c₁) ⊠ (∂ c₂)`. -/
theorem signedLatticeDifferential_disjointSum_split {V₁ V₂ : Type*} [LinearOrder V₁]
    [LinearOrder V₂] [Fintype V₁] [Fintype V₂] {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    (P : PlumbingGraph (V₁ ⊕ V₂)) (hG : P.toSimpleGraph = P₁.toSimpleGraph.sum P₂.toSimpleGraph)
    (hw : P.weight = Sum.elim P₁.weight P₂.weight) (R : Type*) [CommRing R]
    {k₁ : P₁.characteristicVectors} {k₂ : P₂.characteristicVectors} (k : P.characteristicVectors)
    (hk : k.val = Sum.elim k₁.val k₂.val) (c₁ : PlumbingCube V₁ →₀ R[X])
    (c₂ : PlumbingCube V₂ →₀ R[X]) :
    @PlumbingGraph.signedLatticeDifferential (V₁ ⊕ V₂) (disjointSumLinearOrder V₁ V₂)
        inferInstance R _ P k (signedExternalProduct R c₁ c₂) =
      signedExternalProduct R (P₁.signedLatticeDifferential R k₁ c₁) c₂ +
        signedExternalProduct R (signedCubicalParitySign R c₁)
          (P₂.signedLatticeDifferential R k₂ c₂) := by
  classical
  induction c₁ using Finsupp.induction_linear with
  | zero => simp
  | add x₁ y₁ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]; abel
  | single C₁ a₁ =>
    induction c₂ using Finsupp.induction_linear with
    | zero => simp
    | add x₂ y₂ hx hy => simp only [map_add, hx, hy]; abel
    | single C₂ a₂ =>
      rw [← Finsupp.smul_single_one C₁ a₁, ← Finsupp.smul_single_one C₂ a₂]
      simp only [map_smul, LinearMap.smul_apply]; rw [← smul_add, ← smul_add]; congr 2
      simp only [signedExternalProduct_single_single, mul_one,
        PlumbingGraph.signedLatticeDifferential_single, one_smul]
      exact signedLatticeDifferentialOnGenerator_prod P hG hw R k hk C₁ C₂

/-- Over `R = ZMod 2`, `signedLatticeDifferential_disjointSum_split` recovers the unsigned
Leibniz formula for `P.latticeDifferential k`. -/
theorem signedLatticeDifferential_disjointSum_split_zmod_two {V₁ V₂ : Type*}
    [LinearOrder V₁] [LinearOrder V₂] [Fintype V₁] [Fintype V₂]
    {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂} (P : PlumbingGraph (V₁ ⊕ V₂))
    (hG : P.toSimpleGraph = P₁.toSimpleGraph.sum P₂.toSimpleGraph)
    (hw : P.weight = Sum.elim P₁.weight P₂.weight) {k₁ : P₁.characteristicVectors}
    {k₂ : P₂.characteristicVectors} (k : P.characteristicVectors)
    (hk : k.val = Sum.elim k₁.val k₂.val) (c₁ : PlumbingChain V₁) (c₂ : PlumbingChain V₂) :
    @PlumbingGraph.signedLatticeDifferential (V₁ ⊕ V₂) (disjointSumLinearOrder V₁ V₂)
        inferInstance (ZMod 2) _ P k (signedExternalProduct (ZMod 2) c₁ c₂) =
      P.latticeDifferential k (signedExternalProduct (ZMod 2) c₁ c₂) ∧
    P.latticeDifferential k (signedExternalProduct (ZMod 2) c₁ c₂) =
      signedExternalProduct (ZMod 2) (P₁.latticeDifferential k₁ c₁) c₂ +
        signedExternalProduct (ZMod 2) c₁ (P₂.latticeDifferential k₂ c₂) := by
  have h1 := LinearMap.congr_fun (@PlumbingGraph.signedLatticeDifferential_zmod_two (V₁ ⊕ V₂)
    (disjointSumLinearOrder V₁ V₂) inferInstance P k) (signedExternalProduct (ZMod 2) c₁ c₂)
  refine ⟨h1, h1.symm.trans ?_⟩
  rw [signedLatticeDifferential_disjointSum_split P hG hw (ZMod 2) k hk c₁ c₂]
  simp [PlumbingGraph.signedLatticeDifferential_zmod_two]

/-- Non-vacuity witness for the disjoint-sum hypotheses on `oneVertexPlumbing (-2)` and
`oneVertexPlumbing (-3)`. -/
theorem exists_disjointSum_plumbing_witness :
    let P₁ := oneVertexPlumbing (-2)
    let P₂ := oneVertexPlumbing (-3)
    let k₁ : P₁.characteristicVectors :=
      ⟨P₁.canonicalCharacteristic, P₁.isCharacteristicVector_canonicalCharacteristic⟩
    let k₂ : P₂.characteristicVectors :=
      ⟨P₂.canonicalCharacteristic, P₂.isCharacteristicVector_canonicalCharacteristic⟩
    ∃ (P : PlumbingGraph (Fin 1 ⊕ Fin 1)) (k : P.characteristicVectors),
      P.toSimpleGraph = P₁.toSimpleGraph.sum P₂.toSimpleGraph ∧
        P.weight = Sum.elim P₁.weight P₂.weight ∧ k.val = Sum.elim k₁.val k₂.val ∧
        P.IsNegativeDefinite := by
  let P₁ := oneVertexPlumbing (-2); let P₂ := oneVertexPlumbing (-3)
  let P : PlumbingGraph (Fin 1 ⊕ Fin 1) :=
    { toSimpleGraph := P₁.toSimpleGraph.sum P₂.toSimpleGraph
      decidableAdj := let _ := P₁.decidableAdj; let _ := P₂.decidableAdj; fun
        | .inl u, .inl v => decidable_of_iff (P₁.toSimpleGraph.Adj u v) SimpleGraph.sum_adj_inl.symm
        | .inr u, .inr v => decidable_of_iff (P₂.toSimpleGraph.Adj u v) SimpleGraph.sum_adj_inr.symm
        | .inl _, .inr _ => isFalse (SimpleGraph.not_adj_sum_inl_inr _ _)
        | .inr _, .inl _ => isFalse fun h ↦ SimpleGraph.not_adj_sum_inl_inr _ _ h.symm
      weight := Sum.elim P₁.weight P₂.weight }
  have hk_char : P.IsCharacteristicVector
      (Sum.elim P₁.canonicalCharacteristic P₂.canonicalCharacteristic) :=
    (P.isCharacteristicVector_iff _).mpr fun
      | .inl i => by simpa [P] using
        (P₁.isCharacteristicVector_iff _).mp P₁.isCharacteristicVector_canonicalCharacteristic i
      | .inr j => by simpa [P] using
        (P₂.isCharacteristicVector_iff _).mp P₂.isCharacteristicVector_canonicalCharacteristic j
  have hnd₁ := isNegativeDefinite_oneVertexPlumbing (by decide : (-2 : ℤ) < 0)
  have hnd₂ := isNegativeDefinite_oneVertexPlumbing (by decide : (-3 : ℤ) < 0)
  have hnd : P.IsNegativeDefinite := P.isNegativeDefinite_iff_forall_intersectionForm_self_neg.mpr
    fun x hx ↦ by
      rw [show x = Sum.elim (x ∘ .inl) (x ∘ .inr) from funext fun z ↦ by cases z <;> rfl,
        intersectionForm_disjointSum_sumElim rfl rfl]
      by_cases hl : x ∘ .inl = 0
      · have hr : x ∘ .inr ≠ 0 :=
          fun hr0 ↦ hx (funext fun | .inl i => congrFun hl i | .inr j => congrFun hr0 j)
        linarith [hnd₁.intersectionForm_self_nonpos (x ∘ .inl), hnd₂.intersectionForm_self_neg hr]
      · linarith [hnd₁.intersectionForm_self_neg hl, hnd₂.intersectionForm_self_nonpos (x ∘ .inr)]
  exact ⟨P, ⟨_, hk_char⟩, rfl, rfl, rfl, hnd⟩
end DisjointUnionKoszul

/-! ### 3. Cubical Grading, Signed Augmentation, Euler Characteristic, and Exactness -/

section CubicalGradingAndEulerChar

/-- The submodule of signed plumbing chains supported on cubes of cubical dimension `q`. -/
def signedDegreePart (V R : Type*) [CommRing R] (q : ℕ) : Submodule R[X] (PlumbingCube V →₀ R[X])
    := Finsupp.supported R[X] R[X] {C : PlumbingCube V | C.dimension = q}

/-- A signed chain lies in cubical degree `q` iff every cube in its support has dimension `q`. -/
@[simp] theorem mem_signedDegreePart (V R : Type*) [CommRing R] (q : ℕ)
    (c : PlumbingCube V →₀ R[X]) : c ∈ signedDegreePart V R q ↔ ∀ C ∈ c.support, C.dimension = q :=
  by rw [signedDegreePart, Finsupp.mem_supported]; rfl

/-- A single cube of dimension `q` gives a chain in `signedDegreePart V R q`. -/
theorem single_mem_signedDegreePart (V R : Type*) [CommRing R] {q : ℕ} (C : PlumbingCube V)
    (a : R[X]) (hC : C.dimension = q) : Finsupp.single C a ∈ signedDegreePart V R q :=
  Finsupp.single_mem_supported R[X] a hC

/-- Over `ZMod 2`, `signedDegreePart V (ZMod 2) q` equals `PlumbingChain.degreePart V q`. -/
theorem signedDegreePart_zmod_two (V : Type*) (q : ℕ) :
    signedDegreePart V (ZMod 2) q = PlumbingChain.degreePart V q := by
  ext c; rw [mem_signedDegreePart, PlumbingChain.mem_degreePart]

/-- On a chain homogeneous of cubical degree `q`, `signedCubicalParitySign` acts as `(-1) ^ q`. -/
theorem signedCubicalParitySign_eq_pow_smul_of_mem_signedDegreePart {V R : Type*} [CommRing R]
    {q : ℕ} {c : PlumbingCube V →₀ R[X]} (hc : c ∈ signedDegreePart V R q) :
    signedCubicalParitySign R c = (-1 : R[X]) ^ q • c := by
  rw [mem_signedDegreePart] at hc
  conv_lhs => rw [← c.sum_single, Finsupp.sum, map_sum]
  conv_rhs => rw [← c.sum_single, Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun C hC ↦ by rw [signedCubicalParitySign_single, hc C hC]

/-- `signedExternalProduct` maps cubical degrees `(q₁, q₂)` into cubical degree `q₁ + q₂`. -/
theorem signedExternalProduct_mem_signedDegreePart {V₁ V₂ R : Type*} [CommRing R] {q₁ q₂ : ℕ}
    {c₁ : PlumbingCube V₁ →₀ R[X]} {c₂ : PlumbingCube V₂ →₀ R[X]}
    (hc₁ : c₁ ∈ signedDegreePart V₁ R q₁) (hc₂ : c₂ ∈ signedDegreePart V₂ R q₂) :
    signedExternalProduct R c₁ c₂ ∈ signedDegreePart (V₁ ⊕ V₂) R (q₁ + q₂) := by
  classical
  rw [← c₁.sum_single, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun C₁ hC₁ ↦ ?_
  rw [← c₂.sum_single, Finsupp.sum, map_sum]; refine Submodule.sum_mem _ fun C₂ hC₂ ↦ ?_
  rw [signedExternalProduct_single_single]; refine single_mem_signedDegreePart _ R _ _ ?_
  rw [PlumbingCube.dimension_mk, Finset.card_disjSum]
  exact congrArg₂ (· + ·) ((mem_signedDegreePart V₁ R q₁ c₁).mp hc₁ C₁ hC₁)
    ((mem_signedDegreePart V₂ R q₂ c₂).mp hc₂ C₂ hC₂)

/-- For homogeneous `c₁` of degree `q₁`,
`∂(c₁ ⊠ c₂) = (∂ c₁) ⊠ c₂ + (-1) ^ q₁ • (c₁ ⊠ ∂ c₂)`. -/
theorem signedLatticeDifferential_disjointSum_split_of_mem_signedDegreePart {V₁ V₂ : Type*}
    [LinearOrder V₁] [LinearOrder V₂] [Fintype V₁] [Fintype V₂] {P₁ : PlumbingGraph V₁}
    {P₂ : PlumbingGraph V₂} (P : PlumbingGraph (V₁ ⊕ V₂))
    (hG : P.toSimpleGraph = P₁.toSimpleGraph.sum P₂.toSimpleGraph)
    (hw : P.weight = Sum.elim P₁.weight P₂.weight) (R : Type*) [CommRing R]
    {k₁ : P₁.characteristicVectors} {k₂ : P₂.characteristicVectors} (k : P.characteristicVectors)
    (hk : k.val = Sum.elim k₁.val k₂.val) {q₁ : ℕ} {c₁ : PlumbingCube V₁ →₀ R[X]}
    (hc₁ : c₁ ∈ signedDegreePart V₁ R q₁) (c₂ : PlumbingCube V₂ →₀ R[X]) :
    @PlumbingGraph.signedLatticeDifferential (V₁ ⊕ V₂) (disjointSumLinearOrder V₁ V₂)
        inferInstance R _ P k (signedExternalProduct R c₁ c₂) =
      signedExternalProduct R (P₁.signedLatticeDifferential R k₁ c₁) c₂ +
        (-1 : R[X]) ^ q₁ • signedExternalProduct R c₁ (P₂.signedLatticeDifferential R k₂ c₂) := by
  rw [signedLatticeDifferential_disjointSum_split P hG hw R k hk,
    signedCubicalParitySign_eq_pow_smul_of_mem_signedDegreePart hc₁, map_smul, LinearMap.smul_apply]

/-- Above `Fintype.card V`, `signedDegreePart V R q` vanishes over every commutative ring `R`. -/
theorem signedDegreePart_eq_bot_of_card_lt (V R : Type*) [CommRing R] [Fintype V] {q : ℕ}
    (hq : Fintype.card V < q) : signedDegreePart V R q = ⊥ := by
  refine le_antisymm (fun c hc ↦ Finsupp.ext fun C ↦ ?_) bot_le
  by_cases hC : C ∈ c.support
  · have := (mem_signedDegreePart V R q c).mp hc C hC; have := C.dimension_le_card; omega
  · exact Finsupp.notMem_support_iff.mp hC

section SignedChainComplex
variable {V : Type u} [LinearOrder V] [Fintype V] (P : PlumbingGraph V) (R : Type v) [CommRing R]
/-- The oriented differential of a degree-`q + 1` cube is supported on cubes of degree `q`. -/
theorem signedLatticeDifferentialOnGenerator_mem_signedDegreePart
    (k : P.characteristicVectors) {q : ℕ} (C : PlumbingCube V) (hC : C.dimension = q + 1) :
    P.signedLatticeDifferentialOnGenerator R k C ∈ signedDegreePart V R q := by
  classical
  rw [mem_signedDegreePart]; intro D hD
  rw [PlumbingGraph.signedLatticeDifferentialOnGenerator_def] at hD
  obtain ⟨v, _, hDv⟩ := Finsupp.mem_support_finsetSum D hD
  rw [Finsupp.mem_support_iff, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply,
    Finsupp.single_apply] at hDv
  split at hDv
  · subst D; rw [C.dimension_lowerFace_of_mem v.property, hC, Nat.add_sub_cancel]
  · split at hDv
    · subst D; rw [C.dimension_upperFace_of_mem v.property, hC, Nat.add_sub_cancel]
    · simp at hDv

/-- The oriented lattice differential maps cubical degree `q + 1` into cubical degree `q`. -/
theorem signedLatticeDifferential_mem_signedDegreePart (k : P.characteristicVectors) {q : ℕ}
    {c : PlumbingCube V →₀ R[X]} (hc : c ∈ signedDegreePart V R (q + 1)) :
    P.signedLatticeDifferential R k c ∈ signedDegreePart V R q := by
  rw [signedDegreePart, Finsupp.supported_eq_span_single] at hc
  refine Submodule.span_induction ?_ (by simpa only [map_zero] using Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by simpa only [map_add] using Submodule.add_mem _ hx hy)
    (fun a _ _ hx ↦ by simpa only [map_smul] using Submodule.smul_mem _ a hx) hc
  rintro _ ⟨C, hC, rfl⟩; rw [PlumbingGraph.signedLatticeDifferential_single]
  exact Submodule.smul_mem _ _
    (signedLatticeDifferentialOnGenerator_mem_signedDegreePart P R k C hC)

/-- The oriented lattice differential restricted from cubical degree `q + 1` to degree `q`. -/
def signedLatticeDifferentialDegree (k : P.characteristicVectors) (q : ℕ) :
    signedDegreePart V R (q + 1) →ₗ[R[X]] signedDegreePart V R q :=
  ((P.signedLatticeDifferential R k).domRestrict (signedDegreePart V R (q + 1))).codRestrict
    (signedDegreePart V R q) fun c ↦ signedLatticeDifferential_mem_signedDegreePart P R k c.property

@[simp] theorem signedLatticeDifferentialDegree_apply (k : P.characteristicVectors) (q : ℕ)
    (c : signedDegreePart V R (q + 1)) : (signedLatticeDifferentialDegree P R k q c :
      PlumbingCube V →₀ R[X]) = P.signedLatticeDifferential R k c := by
  rw [signedLatticeDifferentialDegree]; rfl

/-- Consecutive cubical-degree signed differentials compose to zero. -/
theorem signedLatticeDifferentialDegree_comp (k : P.characteristicVectors) (q : ℕ) :
    (signedLatticeDifferentialDegree P R k q).comp
        (signedLatticeDifferentialDegree P R k (q + 1)) = 0 := by
  refine LinearMap.ext fun c ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, signedLatticeDifferentialDegree_apply, LinearMap.zero_apply]
  exact LinearMap.congr_fun (P.signedLatticeDifferential_comp_self R k) (c : PlumbingCube V →₀ R[X])

/-- The cubically graded oriented lattice chain complex over `R[U]`. -/
def signedLatticeChainComplex (k : P.characteristicVectors) : ChainComplex (ModuleCat R[X]) ℕ :=
  ChainComplex.of (fun q ↦ ModuleCat.of R[X] (signedDegreePart V R q))
    (fun q ↦ ModuleCat.ofHom (R := R[X]) (signedLatticeDifferentialDegree P R k q)) fun q ↦ by
      rw [← ModuleCat.ofHom_comp, signedLatticeDifferentialDegree_comp, ModuleCat.ofHom_zero]

@[simp] theorem signedLatticeChainComplex_X (k : P.characteristicVectors) (q : ℕ) :
    (signedLatticeChainComplex P R k).X q = ModuleCat.of R[X] (signedDegreePart V R q) := by
  unfold signedLatticeChainComplex; exact congrFun (ChainComplex.of_X _ _ _) q

/-- Above `Fintype.card V`, the cubically graded signed chain complex vanishes. -/
theorem isZero_signedLatticeChainComplex_X_of_card_lt (k : P.characteristicVectors) {q : ℕ}
    (hq : Fintype.card V < q) : IsZero ((signedLatticeChainComplex P R k).X q) := by
  rw [signedLatticeChainComplex_X, ModuleCat.isZero_iff_subsingleton,
    Submodule.subsingleton_iff_eq_bot]; exact signedDegreePart_eq_bot_of_card_lt V R hq

end SignedChainComplex

section SignedAugmentation

variable {V : Type u} [LinearOrder V] [Fintype V] (P : PlumbingGraph V)

/-- The universal signed augmentation coefficient on a cube `C`. -/
def signedLatticeAugmentationCoefficient (R : Type*) [CommRing R] (k : P.characteristicVectors)
    (C : PlumbingCube V) : R[X] := if C.directions = ∅ then
  (@Polynomial.X R _) ^ (P.characteristicWeight k C.base - P.sInfCharacteristicWeight k).toNat
  else (0 : R[X])

@[simp] theorem signedLatticeAugmentationCoefficient_of_directions_eq_empty (R : Type*)
    [CommRing R] (k : P.characteristicVectors) {C : PlumbingCube V} (hC : C.directions = ∅) :
    signedLatticeAugmentationCoefficient P R k C =
      Polynomial.X ^ (P.characteristicWeight k C.base - P.sInfCharacteristicWeight k).toNat := by
  simp [signedLatticeAugmentationCoefficient, hC]

@[simp] theorem signedLatticeAugmentationCoefficient_of_directions_ne_empty (R : Type*)
    [CommRing R] (k : P.characteristicVectors) {C : PlumbingCube V} (hC : C.directions ≠ ∅) :
    signedLatticeAugmentationCoefficient P R k C = 0 := by
  simp [signedLatticeAugmentationCoefficient, hC]

/-- The universal `R[U]`-linear **signed augmentation** on plumbing chains. -/
def signedLatticeAugmentation (R : Type*) [CommRing R] (k : P.characteristicVectors) :
    (PlumbingCube V →₀ R[X]) →ₗ[R[X]] R[X] :=
  Finsupp.linearCombination R[X] (signedLatticeAugmentationCoefficient P R k)

@[simp] theorem signedLatticeAugmentation_single (R : Type*) [CommRing R]
    (k : P.characteristicVectors) (C : PlumbingCube V) (a : R[X]) :
    signedLatticeAugmentation P R k (Finsupp.single C a) =
      a * signedLatticeAugmentationCoefficient P R k C := by
  rw [signedLatticeAugmentation, Finsupp.linearCombination_single, smul_eq_mul]

private theorem signedCharacteristicFaceExponent_add_toNat_eq (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) (C : PlumbingCube V) (v : C.directions)
    (hl : (C.lowerFace v.val v.property).directions = ∅)
    (hu : (C.upperFace v.val v.property).directions = ∅) :
    PlumbingCube.characteristicLowerFaceExponent P k C v.val + (P.characteristicWeight k
        (C.lowerFace v.val v.property).base - P.sInfCharacteristicWeight k).toNat =
      PlumbingCube.characteristicUpperFaceExponent P k C v.property + (P.characteristicWeight k
        (C.upperFace v.val v.property).base - P.sInfCharacteristicWeight k).toNat := by
  have hlb := PlumbingCube.characteristicWeight_def P k (C.lowerFace v.val v.property)
  have hub := PlumbingCube.characteristicWeight_def P k (C.upperFace v.val v.property)
  rw [hl, PlumbingGraph.characteristicCubeWeight_empty] at hlb
  rw [hu, PlumbingGraph.characteristicCubeWeight_empty] at hub
  have hle := PlumbingCube.characteristicLowerFaceExponent_natCast P k C v.val
  rw [← PlumbingCube.lowerFace_def (_hv := v.property)] at hle
  have hue := PlumbingCube.characteristicUpperFaceExponent_natCast P k C v.property
  have hlm := P.sInfCharacteristicWeight_le h k (C.lowerFace v.val v.property).base
  have hum := P.sInfCharacteristicWeight_le h k (C.upperFace v.val v.property).base; omega

/-- Over ANY `R`, `signedLatticeAugmentation` vanishes on `∂(C)` for negative-definite `P`. -/
theorem signedLatticeAugmentation_signedLatticeDifferentialOnGenerator (R : Type*) [CommRing R]
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) (C : PlumbingCube V) :
    signedLatticeAugmentation P R k (P.signedLatticeDifferentialOnGenerator R k C) = 0 := by
  classical
  rw [PlumbingGraph.signedLatticeDifferentialOnGenerator_def, map_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [map_smul, map_sub, signedLatticeAugmentation_single, signedLatticeAugmentation_single]
  by_cases herase : C.directions.erase v.val = ∅
  · have hl : (C.lowerFace v.val v.property).directions = ∅ := by simp [herase]
    have hu : (C.upperFace v.val v.property).directions = ∅ := by simp [herase]
    rw [signedLatticeAugmentationCoefficient_of_directions_eq_empty P R k hl,
      signedLatticeAugmentationCoefficient_of_directions_eq_empty P R k hu, ← pow_add, ← pow_add,
      signedCharacteristicFaceExponent_add_toNat_eq P h k C v hl hu, sub_self, smul_zero]
  · simp [herase]

/-- Over ANY commutative ring `R`, the signed augmentation kills `signedLatticeDifferential`. -/
theorem signedLatticeAugmentation_comp_signedLatticeDifferential (R : Type*) [CommRing R]
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) :
    (signedLatticeAugmentation P R k).comp (P.signedLatticeDifferential R k) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun C ↦ LinearMap.ext_ring ?_
  simp [PlumbingGraph.signedLatticeDifferential_single,
    signedLatticeAugmentation_signedLatticeDifferentialOnGenerator P R h k C]

/-- The signed augmentation vanishes on every signed boundary of a negative-definite plumbing. -/
theorem signedLatticeAugmentation_eq_zero_of_mem_range (R : Type*) [CommRing R]
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) {c : PlumbingCube V →₀ R[X]}
    (hc : c ∈ LinearMap.range (P.signedLatticeDifferential R k)) :
    signedLatticeAugmentation P R k c = 0 := by
  obtain ⟨b, rfl⟩ := hc
  exact LinearMap.congr_fun (signedLatticeAugmentation_comp_signedLatticeDifferential P R h k) b

/-- Base change intertwines `signedLatticeAugmentation` via `Polynomial.map f`. -/
theorem signedLatticeAugmentation_mapRange {R S : Type*} [CommRing R] [CommRing S]
    (k : P.characteristicVectors) (f : R →+* S) (c : PlumbingCube V →₀ R[X]) :
    signedLatticeAugmentation P S k (signedLatticeMapRange f c) =
      (signedLatticeAugmentation P R k c).map f := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, Polynomial.map_add]
  | single C a =>
    by_cases hC : C.directions = ∅ <;> simp [hC, Polynomial.map_mul, Polynomial.map_pow]

/-- A zero-dimensional cube at `sInfCharacteristicWeight` gives an augmentation-`1` cycle. -/
theorem exists_cycle_signedLatticeAugmentation_eq_one (R : Type*) [CommRing R]
    (k : P.characteristicVectors) : ∃ c : PlumbingCube V →₀ R[X],
      P.signedLatticeDifferential R k c = 0 ∧ signedLatticeAugmentation P R k c = 1 := by
  obtain ⟨x, hx⟩ := P.exists_characteristicWeight_eq_sInfCharacteristicWeight k
  refine ⟨Finsupp.single ({ base := x, directions := ∅ } : PlumbingCube V) 1, ?_, by simp [hx]⟩
  simp [PlumbingGraph.signedLatticeDifferential_single,
    PlumbingGraph.signedLatticeDifferentialOnGenerator_def]

/-- The `R[U]`-linear map sending `a : R[X]` to `a • [c]` in `P.signedLatticeHomology R k`. -/
def signedLatticeHomologyCycleMap (R : Type*) [CommRing R] (k : P.characteristicVectors)
    (c : PlumbingCube V →₀ R[X]) (hc : P.signedLatticeDifferential R k c = 0) :
    R[X] →ₗ[R[X]] P.signedLatticeHomology R k :=
  LinearMap.toSpanSingleton R[X] (P.signedLatticeHomology R k)
    (signedLatticeHomologyClass P R k c hc)

@[simp] theorem signedLatticeHomologyCycleMap_apply (R : Type*) [CommRing R]
    (k : P.characteristicVectors) (c : PlumbingCube V →₀ R[X])
    (hc : P.signedLatticeDifferential R k c = 0) (a : R[X]) :
    signedLatticeHomologyCycleMap P R k c hc a = a • signedLatticeHomologyClass P R k c hc := by
  rw [signedLatticeHomologyCycleMap]; rfl

theorem signedLatticeHomologyCycleMap_apply_eq_zero_iff (R : Type*) [CommRing R]
    (k : P.characteristicVectors) (c : PlumbingCube V →₀ R[X])
    (hc : P.signedLatticeDifferential R k c = 0) (a : R[X]) :
    signedLatticeHomologyCycleMap P R k c hc a = 0 ↔
      a • c ∈ LinearMap.range (P.signedLatticeDifferential R k) := by
  rw [signedLatticeHomologyCycleMap_apply, signedLatticeHomologyClass_smul,
    signedLatticeHomologyClass_eq_zero_iff]

/-- Surjectivity criterion for `signedLatticeHomologyCycleMap`. -/
theorem signedLatticeHomologyCycleMap_surjective (R : Type*) [CommRing R]
    (k : P.characteristicVectors) (c : PlumbingCube V →₀ R[X])
    (hc : P.signedLatticeDifferential R k c = 0)
    (hgen : ∀ z : PlumbingCube V →₀ R[X], P.signedLatticeDifferential R k z = 0 →
      ∃ a : R[X], z - a • c ∈ LinearMap.range (P.signedLatticeDifferential R k)) :
    Function.Surjective (signedLatticeHomologyCycleMap P R k c hc) := by
  intro y; induction y using signedLatticeHomology_induction P k with
  | h w hw =>
    obtain ⟨a, ha⟩ := hgen w hw; refine ⟨a, ?_⟩
    rw [signedLatticeHomologyCycleMap_apply, signedLatticeHomologyClass_smul,
      signedLatticeHomologyClass_eq_iff, ← neg_sub w (a • c)]; exact Submodule.neg_mem _ ha

/-- **Signed `U`-tower injectivity** over any commutative ring `R`. -/
theorem signedLatticeHomologyCycleMap_injective (R : Type*) [CommRing R] (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) (c : PlumbingCube V →₀ R[X])
    (hc : P.signedLatticeDifferential R k c = 0) (hone : signedLatticeAugmentation P R k c = 1) :
    Function.Injective (signedLatticeHomologyCycleMap P R k c hc) := by
  rw [injective_iff_map_eq_zero]; intro a ha
  rw [signedLatticeHomologyCycleMap_apply_eq_zero_iff] at ha
  have hzero := signedLatticeAugmentation_eq_zero_of_mem_range P R h k ha
  rwa [map_smul, hone, smul_eq_mul, mul_one] at hzero

/-- For nontrivial `R` and negative-definite `P`, `P.signedLatticeShortComplex R k` is non-exact. -/
theorem not_exact_signedLatticeShortComplex (R : Type*) [CommRing R] [Nontrivial R]
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) :
    ¬ (P.signedLatticeShortComplex R k).Exact := by
  obtain ⟨c, hcycle, hone⟩ := exists_cycle_signedLatticeAugmentation_eq_one P R k
  rw [P.signedLatticeShortComplex_exact_iff_range_eq_ker R k]; intro hexact
  have hzero := signedLatticeAugmentation_eq_zero_of_mem_range P R h k
    (hexact ▸ LinearMap.mem_ker.mpr hcycle)
  rw [hone] at hzero; exact one_ne_zero hzero

/-- For nontrivial `R` and negative-definite `P`, `P.signedLatticeHomology R k` is nonzero. -/
theorem not_isZero_signedLatticeHomology (R : Type*) [CommRing R] [Nontrivial R]
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) :
    ¬ Limits.IsZero (P.signedLatticeHomology R k) := by
  rw [P.signedLatticeHomology_def R k, ← ShortComplex.exact_iff_isZero_homology]
  exact not_exact_signedLatticeShortComplex P R h k
end SignedAugmentation

section EmptyAndEulerChar

/-- On an empty vertex set, the signed lattice differential vanishes identically. -/
@[scoped simp] theorem signedLatticeDifferential_eq_zero_of_isEmpty {V : Type u} [IsEmpty V]
    [LinearOrder V] [Fintype V] (P : PlumbingGraph V) (R : Type*) [CommRing R]
    (k : P.characteristicVectors) : P.signedLatticeDifferential R k = 0 := by
  refine Finsupp.lhom_ext' fun C ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    PlumbingGraph.signedLatticeDifferential_single, one_smul,
    PlumbingGraph.signedLatticeDifferentialOnGenerator_def, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun v _ ↦ False.elim (isEmptyElim v.1)

private def emptyCubeEquiv {V : Type u} [IsEmpty V] (R : Type v) [CommRing R] :
    (PlumbingCube V →₀ R[X]) ≃ₗ[R[X]] R[X] := @Finsupp.uniqueLinearEquiv R[X] (PlumbingCube V) R[X]
  _ _ _ ⟨fun A B ↦ PlumbingCube.ext (Subsingleton.elim A.base B.base)
    (Subsingleton.elim A.directions B.directions)⟩ ⟨isEmptyElim, ∅⟩

/-- For an empty vertex set, `P.signedLatticeHomology R k` is isomorphic to `ULift.{u} R[X]`. -/
def signedLatticeHomologyIsoCoefficientOfIsEmpty {V : Type u} [IsEmpty V] [LinearOrder V]
    [Fintype V] (P : PlumbingGraph V) (R : Type v) [CommRing R] (k : P.characteristicVectors) :
    P.signedLatticeHomology R k ≅ ModuleCat.of R[X] (ULift.{u} R[X]) :=
  let S := ShortComplex.moduleCatMk (P.signedLatticeDifferential R k)
    (P.signedLatticeDifferential R k) (P.signedLatticeDifferential_comp_self R k)
  have hf : S.f = 0 := by
    change ModuleCat.ofHom (P.signedLatticeDifferential R k) = 0
    rw [signedLatticeDifferential_eq_zero_of_isEmpty P R k, ModuleCat.ofHom_zero]
  eqToIso (by rw [P.signedLatticeHomology_def R k, signedLatticeShortComplex_eq_moduleCatMk P k]) ≪≫
    (S.asIsoHomologyπ hf).symm ≪≫ S.cyclesIsoX₂ hf ≪≫
      ((emptyCubeEquiv R).trans ULift.moduleEquiv.symm).toModuleIso

private theorem finrank_signedLatticeChainComplex_zero_of_isEmpty {V : Type u} [IsEmpty V]
    [LinearOrder V] [Fintype V] (P : PlumbingGraph V) (R : Type v) [CommRing R]
    (k : P.characteristicVectors) :
    Module.finrank R[X] ((signedLatticeChainComplex P R k).X 0) = 1 := by
  have htop : signedDegreePart V R 0 = ⊤ := eq_top_iff.mpr fun c _ ↦
    (mem_signedDegreePart V R 0 c).mpr fun D _ ↦ by
      simp [PlumbingCube.dimension, Finset.eq_empty_iff_forall_notMem.mpr fun v _ ↦ isEmptyElim v]
  rw [signedLatticeChainComplex_X]
  exact ((LinearEquiv.ofEq _ _ htop).trans ((Submodule.topEquiv (R := R[X])).trans
    (emptyCubeEquiv R))).finrank_eq.trans (CommSemiring.finrank_self R[X])

private lemma finrankSupport_subset_zero_of_isZero {R : Type v} [CommRing R] [Nontrivial R]
    {M : ℕ → ModuleCat R[X]} (h : ∀ {q : ℕ}, 0 < q → IsZero (M q)) :
    GradedObject.finrankSupport M ⊆ ({0} : Finset ℕ) := fun q hq ↦ by
  rw [Finset.mem_coe, Finset.mem_singleton]; by_contra hq0
  exact hq (ModuleCat.finrank_eq_zero_of_isZero (h (Nat.pos_of_ne_zero hq0)))

/-- For empty `V` and nontrivial `R`, `eulerChar` of `signedLatticeChainComplex` is `1`. -/
theorem eulerChar_signedLatticeChainComplex_of_isEmpty {V : Type u} [IsEmpty V] [LinearOrder V]
    [Fintype V] (P : PlumbingGraph V) (R : Type v) [CommRing R] [Nontrivial R]
    (k : P.characteristicVectors) : (signedLatticeChainComplex P R k).eulerChar = 1 := by
  let K := signedLatticeChainComplex P R k
  rw [HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset K {0}
    (finrankSupport_subset_zero_of_isZero fun hq ↦ isZero_signedLatticeChainComplex_X_of_card_lt
      P R k (by rwa [Fintype.card_eq_zero])), Finset.sum_singleton]
  have h0 : Module.finrank R[X] (K.X 0) = 1 := finrank_signedLatticeChainComplex_zero_of_isEmpty ..
  simp [h0]

/-- For an empty vertex set and nontrivial `R`, `homologyEulerChar` is `1`. -/
theorem homologyEulerChar_signedLatticeChainComplex_of_isEmpty {V : Type u} [IsEmpty V]
    [LinearOrder V] [Fintype V] (P : PlumbingGraph V) (R : Type v) [CommRing R] [Nontrivial R]
    (k : P.characteristicVectors) : (signedLatticeChainComplex P R k).homologyEulerChar = 1 := by
  let K := signedLatticeChainComplex P R k
  rw [HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset K {0}
    (finrankSupport_subset_zero_of_isZero fun hq ↦ (HomologicalComplex.ExactAt.of_isZero
      (isZero_signedLatticeChainComplex_X_of_card_lt P R k
        (by rwa [Fintype.card_eq_zero]))).isZero_homology), Finset.sum_singleton]
  have hf : (K.sc 0).f = 0 := IsZero.eq_zero_of_src (isZero_signedLatticeChainComplex_X_of_card_lt
    P R k (by rw [Fintype.card_eq_zero, ChainComplex.prev]; exact Nat.one_pos)) _
  have hg : (K.sc 0).g = 0 := by
    change K.d 0 _ = 0; rw [ChainComplex.next_nat_zero]; exact K.shape 0 0 (by simp)
  have h0 : Module.finrank R[X] (K.homology 0) = 1 := (((K.sc 0).asIsoHomologyπ hf).symm ≪≫
    (K.sc 0).cyclesIsoX₂ hg).toLinearEquiv.finrank_eq.trans
      (finrank_signedLatticeChainComplex_zero_of_isEmpty P R k)
  simp [h0]

/-- **Exactness, Euler characteristic, and cubical alternating rank sum** for the oriented
lattice complex. -/
theorem signedLatticeHomology_eulerChar_exact {V : Type u} [LinearOrder V] [Fintype V]
    (P : PlumbingGraph V) (R : Type v) [CommRing R] [Nontrivial R]
    (k : P.characteristicVectors) :
    ((P.signedLatticeShortComplex R k).Exact ↔ Limits.IsZero (P.signedLatticeHomology R k) ∧
        LinearMap.range (P.signedLatticeDifferential R k) =
          LinearMap.ker (P.signedLatticeDifferential R k)) ∧
      (IsEmpty V → (signedLatticeChainComplex P R k).eulerChar = 1 ∧
        (signedLatticeChainComplex P R k).homologyEulerChar = 1) ∧
      ((∑ q ∈ Finset.range (Fintype.card V + 1),
        (-1 : ℤ) ^ q * (Nat.choose (Fintype.card V) q : ℤ)) =
          if Fintype.card V = 0 then 1 else 0) ∧
      (P.IsNegativeDefinite → ¬ (P.signedLatticeShortComplex R k).Exact ∧
        ¬ Limits.IsZero (P.signedLatticeHomology R k)) := by
  refine ⟨⟨fun hex ↦ ⟨(P.signedLatticeHomology_def R k) ▸
      (ShortComplex.exact_iff_isZero_homology _).mp hex,
      (P.signedLatticeShortComplex_exact_iff_range_eq_ker R k).mp hex⟩,
    fun ⟨_, hker⟩ ↦ (P.signedLatticeShortComplex_exact_iff_range_eq_ker R k).mpr hker⟩,
    fun _ ↦ ⟨eulerChar_signedLatticeChainComplex_of_isEmpty P R k,
      homologyEulerChar_signedLatticeChainComplex_of_isEmpty P R k⟩,
    Int.alternating_sum_range_choose,
    fun hnd ↦ ⟨not_exact_signedLatticeShortComplex P R hnd k,
      not_isZero_signedLatticeHomology P R hnd k⟩⟩

end EmptyAndEulerChar

end CubicalGradingAndEulerChar

/-! ### 4. Rank-One and One-Vertex Framed Plumbing Witnesses -/

section RankOneAndOneVertex

section TopDegreeAndRankOne

private theorem signedLatticeDifferentialOnGenerator_apply {V : Type u} [LinearOrder V] [Fintype V]
    [DecidableEq (PlumbingCube V)] (P : PlumbingGraph V) (R : Type*) [CommRing R]
    (k : P.characteristicVectors) (C D : PlumbingCube V) : P.signedLatticeDifferentialOnGenerator
      R k C D = ∑ v ∈ C.directions.attach, (-1 : R[X]) ^ C.directionIndex v.1 *
        ((if C.lowerFace v.1 v.2 = D then
            X ^ PlumbingCube.characteristicLowerFaceExponent P k C v.1 else 0) -
          if C.upperFace v.1 v.2 = D then
            X ^ PlumbingCube.characteristicUpperFaceExponent P k C v.2 else 0) := by
  rw [PlumbingGraph.signedLatticeDifferentialOnGenerator_def, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [smul_eq_mul, Finsupp.single_apply]

private theorem signed_lowerFace_ne_upperFace {V : Type u} [DecidableEq V]
    {C C₀ : PlumbingCube V} {w v : V} (hw : w ∈ C.directions) (hvC₀ : v ∈ C₀.directions)
    (hle : C.base v ≤ C₀.base v) : C.lowerFace w hw ≠ C₀.upperFace v hvC₀ := fun hface ↦ by
  have hval := congrFun (by simpa using congrArg PlumbingCube.base hface :
    C.base = C₀.base + Pi.single v (1 : ℤ)) v
  simp only [Pi.add_apply, Pi.single_eq_same] at hval; omega

private theorem signed_eq_of_upperFace_eq {V : Type u} [DecidableEq V] {T : Finset V} {v w : V}
    {C C₀ : PlumbingCube V} (hCdir : C.directions = T) (hC₀dir : C₀.directions = T) (hv : v ∈ T)
    (hw : w ∈ C.directions) (hvC₀ : v ∈ C₀.directions)
    (hface : C.upperFace w hw = C₀.upperFace v hvC₀) : w = v ∧ C = C₀ := by
  have hdir : T.erase w = T.erase v := by simpa [hCdir, hC₀dir] using congrArg (·.directions) hface
  have hwv : w = v := ((Finset.erase_inj T hv).mp hdir.symm).symm; subst hwv
  exact ⟨rfl, PlumbingCube.ext (by simpa using congrArg PlumbingCube.base hface)
    (hCdir.trans hC₀dir.symm)⟩

/-- Over ANY `R`, `signedLatticeDifferential` is injective on cubes sharing nonempty directions. -/
theorem signedLatticeDifferential_ne_zero_of_directions_eq {V : Type u} [LinearOrder V] [Fintype V]
    (P : PlumbingGraph V) (R : Type*) [CommRing R] (k : P.characteristicVectors) {T : Finset V}
    {v : V} (hv : v ∈ T) {c : PlumbingCube V →₀ R[X]} (hdir : ∀ C ∈ c.support, C.directions = T)
    (hc : c ≠ 0) : P.signedLatticeDifferential R k c ≠ 0 := by
  classical
  obtain ⟨C₀, hC₀mem, hC₀max⟩ :=
    c.support.exists_max_image (fun C ↦ C.base v) (Finsupp.support_nonempty_iff.mpr hc)
  have hvC₀ : v ∈ C₀.directions := (hdir C₀ hC₀mem).symm ▸ hv
  set F := C₀.upperFace v hvC₀
  have hother : ∀ C ∈ c.support, C ≠ C₀ → P.signedLatticeDifferentialOnGenerator R k C F = 0 :=
    fun C hC hne ↦ (signedLatticeDifferentialOnGenerator_apply P R k C F).trans <|
      Finset.sum_eq_zero fun w _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (signed_lowerFace_ne_upperFace w.2 hvC₀
            (hC₀max C hC)), ite_eq_right_iff.mpr fun h ↦ absurd
            (signed_eq_of_upperFace_eq (hdir C hC) (hdir C₀ hC₀mem) hv w.2 hvC₀ h).2 hne,
          sub_self, mul_zero]
  have hself : P.signedLatticeDifferentialOnGenerator R k C₀ F = -((-1 : R[X]) ^ C₀.directionIndex v
      * Polynomial.X ^ PlumbingCube.characteristicUpperFaceExponent P k C₀ hvC₀) := by
    rw [signedLatticeDifferentialOnGenerator_apply]
    refine (Finset.sum_eq_single_of_mem ⟨v, hvC₀⟩ (Finset.mem_attach _ _) fun w _ hwv ↦ ?_).trans ?_
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (signed_lowerFace_ne_upperFace w.2 hvC₀ le_rfl),
        ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext (signed_eq_of_upperFace_eq (hdir C₀ hC₀mem)
          (hdir C₀ hC₀mem) hv w.2 hvC₀ h).1) hwv, sub_self, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (signed_lowerFace_ne_upperFace hvC₀ hvC₀ le_rfl),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_sub, mul_neg]
  intro hzero; have hval : (P.signedLatticeDifferential R k c) F = 0 := by rw [hzero]; rfl
  rw [PlumbingGraph.signedLatticeDifferential_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem C₀ hC₀mem (fun C hC hne ↦ by
      rw [Finsupp.smul_apply, hother C hC hne, smul_zero]), Finsupp.smul_apply, hself,
    smul_eq_mul, mul_neg, neg_eq_zero, mul_left_comm] at hval
  rw [(isUnit_one.neg.pow _).mul_right_eq_zero] at hval
  exact Finsupp.mem_support_iff.mp hC₀mem (Polynomial.mul_X_pow_eq_zero hval)

/-- On a rank-one plumbing over ANY `R`, every signed cycle is supported in cubical degree `0`. -/
theorem directions_eq_empty_of_signedLatticeDifferential_eq_zero_of_unique {V : Type u} [Unique V]
    [LinearOrder V] [Fintype V] (P : PlumbingGraph V) (R : Type*) [CommRing R]
    (k : P.characteristicVectors) {c : PlumbingCube V →₀ R[X]}
    (hc : P.signedLatticeDifferential R k c = 0) {C : PlumbingCube V} (hC : C ∈ c.support) :
    C.directions = ∅ := by
  classical
  by_contra hne; set p : PlumbingCube V → Prop := fun D ↦ D.directions = ∅
  have hzero : P.signedLatticeDifferential R k (c.filter p) = 0 := by
    rw [PlumbingGraph.signedLatticeDifferential_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun D hD ↦ ?_; rw [Finsupp.support_filter, Finset.mem_filter] at hD
    have hattach : D.directions.attach = ∅ := by rw [hD.2]; exact Finset.attach_empty
    rw [PlumbingGraph.signedLatticeDifferentialOnGenerator_def, hattach, Finset.sum_empty,
      smul_zero]
  have hdir : ∀ D ∈ (c.filter fun D ↦ ¬ p D).support, D.directions = Finset.univ := fun D hD ↦ by
    rw [Finsupp.support_filter, Finset.mem_filter] at hD
    have hsub : D.directions ⊆ ({default} : Finset V) :=
      (Finset.univ_unique (α := V)) ▸ Finset.subset_univ _
    rw [Finset.univ_unique]; exact (Finset.subset_singleton_iff.mp hsub).resolve_left hD.2
  have hne' : (c.filter fun D ↦ ¬ p D) ≠ 0 := fun h0 ↦ by
    have hmem : C ∈ (c.filter fun D ↦ ¬ p D).support := by
      rw [Finsupp.support_filter, Finset.mem_filter]; exact ⟨hC, hne⟩
    rw [h0] at hmem; simp at hmem
  refine signedLatticeDifferential_ne_zero_of_directions_eq P R k (Finset.mem_univ default)
    hdir hne' ?_
  rwa [← Finsupp.filter_add_filter_not c p, map_add, hzero, zero_add] at hc

end TopDegreeAndRankOne

section UniqueHomology

variable {V : Type u} [Unique V] [LinearOrder V] [Fintype V]
  (P : PlumbingGraph V) (R : Type*) [CommRing R] (k : P.characteristicVectors)

/-- Evaluation of the oriented lattice differential on a 1-dimensional cube `⟨x, {v}⟩`. -/
theorem signedLatticeDifferential_single_mk_singleton (x : V → ℤ) (v : V) :
    P.signedLatticeDifferential R k (Finsupp.single ⟨x, {v}⟩ 1) =
      Finsupp.single (⟨x + Pi.single v 1, ∅⟩ : PlumbingCube V) (Polynomial.X ^
          (max (P.characteristicWeight k x) (P.characteristicWeight k (x + Pi.single v 1)) -
            P.characteristicWeight k (x + Pi.single v 1)).toNat) -
        Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) (Polynomial.X ^
          (max (P.characteristicWeight k x) (P.characteristicWeight k (x + Pi.single v 1)) -
            P.characteristicWeight k x).toNat) := by
  classical
  rw [PlumbingGraph.signedLatticeDifferential_single, one_smul,
    PlumbingGraph.signedLatticeDifferentialOnGenerator_def, Finset.sum_eq_single_of_mem
      (⟨v, Finset.mem_singleton_self v⟩ : {w // w ∈ ({v} : Finset V)}) (Finset.mem_attach _ _)
      (fun w _ hw ↦ absurd (Subtype.ext (Finset.mem_singleton.mp w.property)) hw)]
  have hidx : ({ base := x, directions := {v} } : PlumbingCube V).directionIndex v = 1 := by
    rw [PlumbingCube.directionIndex_mk]; simp
  simp [hidx, PlumbingCube.lowerFace_mk, PlumbingCube.upperFace_mk,
    PlumbingCube.characteristicLowerFaceExponent_mk,
      PlumbingCube.characteristicUpperFaceExponent_mk,
    PlumbingCube.characteristicLowerFaceExponent_mk_singleton,
    PlumbingCube.characteristicUpperFaceExponent_mk_singleton, neg_sub]

/-- Crossing a 1-cube toward a heavier lattice point gives a signed boundary relation. -/
theorem signed_single_add_sub_smul_single_mem_range (x : V → ℤ) (v : V)
    (h : P.characteristicWeight k x ≤ P.characteristicWeight k (x + Pi.single v 1)) :
    Finsupp.single (⟨x + Pi.single v 1, ∅⟩ : PlumbingCube V) 1 - (Polynomial.X : R[X]) ^
        (P.characteristicWeight k (x + Pi.single v 1) - P.characteristicWeight k x).toNat •
      Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1 ∈
      LinearMap.range (P.signedLatticeDifferential R k) := ⟨Finsupp.single ⟨x, {v}⟩ 1, by
  rw [signedLatticeDifferential_single_mk_singleton, max_eq_right h, sub_self, Int.toNat_zero,
    pow_zero, Finsupp.smul_single, smul_eq_mul, mul_one]⟩

/-- Crossing a 1-cube away from a heavier lattice point gives a signed boundary relation. -/
theorem signed_single_sub_smul_single_add_mem_range (x : V → ℤ) (v : V)
    (h : P.characteristicWeight k (x + Pi.single v 1) ≤ P.characteristicWeight k x) :
    Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1 - (Polynomial.X : R[X]) ^
        (P.characteristicWeight k x - P.characteristicWeight k (x + Pi.single v 1)).toNat •
      Finsupp.single (⟨x + Pi.single v 1, ∅⟩ : PlumbingCube V) 1 ∈
      LinearMap.range (P.signedLatticeDifferential R k) := ⟨Finsupp.single ⟨x, {v}⟩ (-1), by
  rw [Finsupp.single_neg, map_neg, signedLatticeDifferential_single_mk_singleton, max_eq_left h,
    sub_self, Int.toNat_zero, pow_zero, neg_sub, Finsupp.smul_single, smul_eq_mul, mul_one]⟩

private theorem signed_characteristicWeight_add_single_sub_le (hw : P.weight default < 0)
    (x y : V → ℤ) (hxy : x default ≤ y default) : P.characteristicWeight k
      (x + Pi.single default 1) - P.characteristicWeight k x ≤
      P.characteristicWeight k (y + Pi.single default 1) - P.characteristicWeight k y := by
  have hf : ∀ z : V → ℤ, P.characteristicWeight k (z + Pi.single default 1) -
      P.characteristicWeight k z = -((k.val default + P.weight default) / 2) -
        z default * P.weight default := fun z ↦ by
    rw [P.characteristicWeight_add_single, Finset.univ_unique, Finset.sum_singleton,
      P.intersectionMatrix_diag]; ring
  rw [hf x, hf y]; nlinarith

omit [Unique V] [LinearOrder V] [Fintype V] in
private theorem signed_sub_smul_mem_range_trans {P : PlumbingGraph V} [LinearOrder V] [Fintype V]
    {k : P.characteristicVectors} {r s : R[X]} {a b c : PlumbingCube V →₀ R[X]}
    (h₁ : a - r • b ∈ LinearMap.range (P.signedLatticeDifferential R k))
    (h₂ : b - s • c ∈ LinearMap.range (P.signedLatticeDifferential R k)) :
    a - (r * s) • c ∈ LinearMap.range (P.signedLatticeDifferential R k) := by
  rw [show a - (r * s) • c = (a - r • b) + r • (b - s • c) by rw [smul_sub, smul_smul]; abel]
  exact Submodule.add_mem _ h₁ (Submodule.smul_mem _ r h₂)

private theorem signed_single_sub_smul_single_mem_range_aux {x₀ : V → ℤ}
    (hmin : ∀ y : V → ℤ, P.characteristicWeight k x₀ ≤ P.characteristicWeight k y)
    (hw : P.weight default < 0) : ∀ n : ℤ, ∀ y : V → ℤ, y default = n →
      Finsupp.single (⟨y, ∅⟩ : PlumbingCube V) 1 - (Polynomial.X : R[X]) ^
          (P.characteristicWeight k y - P.characteristicWeight k x₀).toNat •
        Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1 ∈
      LinearMap.range (P.signedLatticeDifferential R k) := by
  have hexp : ∀ a b c : ℤ, c ≤ b → b ≤ a → (a - b).toNat + (b - c).toNat = (a - c).toNat :=
    fun _ _ _ _ _ ↦ by omega
  have hbase : ∀ y : V → ℤ, y default = x₀ default → Finsupp.single (⟨y, ∅⟩ : PlumbingCube V) 1 -
      (Polynomial.X : R[X]) ^ (P.characteristicWeight k y - P.characteristicWeight k x₀).toNat •
        Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1 ∈
      LinearMap.range (P.signedLatticeDifferential R k) := fun y hy ↦ by
    simp [show y = x₀ from funext fun i ↦ (Subsingleton.elim i default).symm ▸ hy]
  intro n; rcases le_total (x₀ default) n with hle | hle
  · induction n, hle using Int.leInduction with
    | base => exact hbase
    | succ n hn ih =>
      intro y hy; have hzd : (y - Pi.single default (1 : ℤ) : V → ℤ) default = n := by simp [hy]
      have hle' : P.characteristicWeight k (y - Pi.single default 1) ≤
          P.characteristicWeight k (y - Pi.single default 1 + Pi.single default 1) := by
        linarith [hmin (x₀ + Pi.single default 1),
          signed_characteristicWeight_add_single_sub_le P k hw x₀ _ (hzd ▸ hn)]
      have hsum := signed_sub_smul_mem_range_trans (R := R)
        (signed_single_add_sub_smul_single_mem_range P R k _ default hle') (ih _ hzd)
      rw [sub_add_cancel] at hsum hle'; rwa [← pow_add, hexp _ _ _ (hmin _) hle'] at hsum
  · induction n, hle using Int.leInductionDown with
    | base => exact hbase
    | pred n hn ih =>
      intro y hy; have hyd : (y + Pi.single default (1 : ℤ) : V → ℤ) default = n := by simp [hy]
      have hle' : P.characteristicWeight k (y + Pi.single default 1) ≤
        P.characteristicWeight k y := by
        have := signed_characteristicWeight_add_single_sub_le P k hw y
          (x₀ - Pi.single default (1 : ℤ)) (by simp at *; omega)
        rw [sub_add_cancel] at this; linarith [hmin (x₀ - Pi.single default (1 : ℤ))]
      have hsum := signed_sub_smul_mem_range_trans (R := R)
        (signed_single_sub_smul_single_add_mem_range P R k y default hle') (ih _ hyd)
      rwa [← pow_add, hexp _ _ _ (hmin _) hle'] at hsum

/-- Every lattice point of a rank-one negative-definite plumbing reduces to minimal weight. -/
theorem signed_single_sub_smul_single_mem_range_of_unique (h : P.IsNegativeDefinite)
    {x₀ : V → ℤ} (hx₀ : P.characteristicWeight k x₀ = P.sInfCharacteristicWeight k) (x : V → ℤ) :
    Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1 - (Polynomial.X : R[X]) ^
        (P.characteristicWeight k x - P.sInfCharacteristicWeight k).toNat •
      Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1 ∈
      LinearMap.range (P.signedLatticeDifferential R k) := by
  have hbase := signed_single_sub_smul_single_mem_range_aux P R k
    (fun y ↦ hx₀ ▸ P.sInfCharacteristicWeight_le h k y)
    (PlumbingGraph.IsNegativeDefinite.weight_neg P h default) (x default) x rfl
  rwa [hx₀] at hbase

/-- Modulo boundaries, every cycle on a rank-one negative-definite plumbing is a multiple of
a minimal zero-cube with coefficient `signedLatticeAugmentation`. -/
theorem sub_signedAugmentation_smul_single_mem_range_of_unique (h : P.IsNegativeDefinite)
    {x₀ : V → ℤ} (hx₀ : P.characteristicWeight k x₀ = P.sInfCharacteristicWeight k)
    {c : PlumbingCube V →₀ R[X]} (hc : P.signedLatticeDifferential R k c = 0) :
    c - signedLatticeAugmentation P R k c • Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1 ∈
      LinearMap.range (P.signedLatticeDifferential R k) := by
  classical
  rw [← c.sum_single, Finsupp.sum, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun C hC ↦ ?_
  rw [← Finsupp.smul_single_one C (c C), map_smul, smul_assoc, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have hdir := directions_eq_empty_of_signedLatticeDifferential_eq_zero_of_unique P R k hc hC
  have hbase := signed_single_sub_smul_single_mem_range_of_unique P R k h hx₀ C.base
  rw [signedLatticeAugmentation_single, one_mul,
    signedLatticeAugmentationCoefficient_of_directions_eq_empty P R k hdir]
  rwa [← (PlumbingCube.ext rfl hdir : C = ⟨C.base, ∅⟩)] at hbase

/-- On a rank-one negative-definite plumbing, an augmentation-`1` cycle gives a bijective map. -/
theorem signedLatticeHomologyCycleMap_bijective_of_unique (h : P.IsNegativeDefinite)
    (c : PlumbingCube V →₀ R[X]) (hc : P.signedLatticeDifferential R k c = 0)
    (hone : signedLatticeAugmentation P R k c = 1) :
    Function.Bijective (signedLatticeHomologyCycleMap P R k c hc) := by
  obtain ⟨x₀, hx₀⟩ := P.exists_characteristicWeight_eq_sInfCharacteristicWeight k
  refine ⟨signedLatticeHomologyCycleMap_injective P R h k c hc hone,
    signedLatticeHomologyCycleMap_surjective P R k c hc fun z hz ↦
      ⟨signedLatticeAugmentation P R k z, ?_⟩⟩
  have hz₀ := sub_signedAugmentation_smul_single_mem_range_of_unique P R k h hx₀ hz
  have hc₀ := sub_signedAugmentation_smul_single_mem_range_of_unique P R k h hx₀ hc
  rw [hone, one_smul] at hc₀
  rw [show z - signedLatticeAugmentation P R k z • c = (z - signedLatticeAugmentation P R k z •
      Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1) - signedLatticeAugmentation P R k z •
        (c - Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1) by rw [smul_sub]; abel]
  exact Submodule.sub_mem _ hz₀ (Submodule.smul_mem _ _ hc₀)

/-- `R[U]`-linear equivalence identifying `R[X]` with the signed homology of a rank-one
negative-definite plumbing. -/
def coefficientEquivSignedLatticeHomologyOfUnique (h : P.IsNegativeDefinite)
    (c : PlumbingCube V →₀ R[X]) (hc : P.signedLatticeDifferential R k c = 0)
    (hone : signedLatticeAugmentation P R k c = 1) : R[X] ≃ₗ[R[X]] P.signedLatticeHomology R k :=
  LinearEquiv.ofBijective (signedLatticeHomologyCycleMap P R k c hc)
    (signedLatticeHomologyCycleMap_bijective_of_unique P R k h c hc hone)

@[simp] theorem coefficientEquivSignedLatticeHomologyOfUnique_apply (h : P.IsNegativeDefinite)
    (c : PlumbingCube V →₀ R[X]) (hc : P.signedLatticeDifferential R k c = 0)
    (hone : signedLatticeAugmentation P R k c = 1) (a : R[X]) :
    coefficientEquivSignedLatticeHomologyOfUnique P R k h c hc hone a =
      signedLatticeHomologyCycleMap P R k c hc a := by
  rw [coefficientEquivSignedLatticeHomologyOfUnique]; rfl

end UniqueHomology

section OneVertexAndWitness

/-- `R[U]`-linear equivalence
`R[X] ≃ₗ[R[X]] (oneVertexPlumbing (-(p : ℤ))).signedLatticeHomology R k`
for `0 < p` and any commutative ring `R`. -/
def coefficientEquivOneVertexPlumbingSignedLatticeHomology (R : Type*) [CommRing R] {p : ℕ}
    (hp : 0 < p) (k : (oneVertexPlumbing (-(p : ℤ))).characteristicVectors) :
    R[X] ≃ₗ[R[X]] (oneVertexPlumbing (-(p : ℤ))).signedLatticeHomology R k :=
  let h := isNegativeDefinite_oneVertexPlumbing (by omega : -(p : ℤ) < 0)
  let e := exists_cycle_signedLatticeAugmentation_eq_one (oneVertexPlumbing (-(p : ℤ))) R k
  coefficientEquivSignedLatticeHomologyOfUnique (oneVertexPlumbing (-(p : ℤ))) R k h
    e.choose e.choose_spec.1 e.choose_spec.2

private theorem linearEquiv_zmod_two_poly_eq_self
    (φ : (ZMod 2)[X] ≃ₗ[(ZMod 2)[X]] (ZMod 2)[X]) (a : (ZMod 2)[X]) : φ a = a := by
  have hmul : φ 1 * φ.symm 1 = 1 :=
    (φ.symm.map_smul (φ 1) 1).symm.trans (by rw [smul_eq_mul, mul_one, φ.symm_apply_apply 1])
  let nzd : NoZeroDivisors (ZMod 2) := ⟨fun {a b} ↦ by revert a b; decide⟩
  obtain ⟨r, hr, hCr⟩ := (@Polynomial.isUnit_iff (ZMod 2) _ nzd (φ 1)).mp
    (isUnit_iff_exists_inv.mpr ⟨φ.symm 1, hmul⟩)
  have hr1 : r = 1 := (by decide : ∀ x : ZMod 2, IsUnit x → x = 1) r hr
  calc φ a = a • φ 1 := by rw [← φ.map_smul, smul_eq_mul, mul_one]
    _ = a := by rw [← hCr, hr1, Polynomial.C_1, smul_eq_mul, mul_one]

private theorem zmod_two_poly_linearEquiv_unique {H : Type*} [AddCommGroup H]
    [Module (ZMod 2)[X] H] (e₁ e₂ : (ZMod 2)[X] ≃ₗ[(ZMod 2)[X]] H) (a : (ZMod 2)[X]) :
    e₁ a = e₂ a := by
  simpa [LinearEquiv.trans_apply] using
    congrArg e₂ (linearEquiv_zmod_two_poly_eq_self (e₁.trans e₂.symm) a)

/-- Modulo-`2` compatibility of `coefficientEquivOneVertexPlumbingSignedLatticeHomology` over
`ZMod 2` with `TauCeti.coefficientEquivOneVertexPlumbingLatticeHomology`. -/
theorem coefficientEquivOneVertexPlumbingSignedLatticeHomology_zmod_two_compat {p : ℕ} (hp : 0 < p)
    (k : (oneVertexPlumbing (-(p : ℤ))).characteristicVectors) (a : (ZMod 2)[X]) :
    (signedLatticeHomologyZModTwoIso (oneVertexPlumbing (-(p : ℤ))) k).hom
        (coefficientEquivOneVertexPlumbingSignedLatticeHomology (ZMod 2) hp k a) =
      coefficientEquivOneVertexPlumbingLatticeHomology (by omega : -(p : ℤ) < 0) k a :=
  zmod_two_poly_linearEquiv_unique
    ((coefficientEquivOneVertexPlumbingSignedLatticeHomology (ZMod 2) hp k).trans
      (signedLatticeHomologyZModTwoIso (oneVertexPlumbing (-(p : ℤ))) k).toLinearEquiv)
    (coefficientEquivOneVertexPlumbingLatticeHomology (by omega : -(p : ℤ) < 0) k) a

/-- Compatibility of `coefficientEquivOneVertexPlumbingSignedLatticeHomology` under
`signedLatticeHomologyModTwoReduction` along any `f : R →+* ZMod 2`. -/
theorem coefficientEquivOneVertexPlumbingSignedLatticeHomology_modTwo_compat {R : Type*}
    [CommRing R] (f : R →+* ZMod 2) {p : ℕ} (hp : 0 < p)
    (k : (oneVertexPlumbing (-(p : ℤ))).characteristicVectors) (a : R[X]) :
    signedLatticeHomologyModTwoReduction (oneVertexPlumbing (-(p : ℤ))) k f
        (coefficientEquivOneVertexPlumbingSignedLatticeHomology R hp k a) =
      coefficientEquivOneVertexPlumbingLatticeHomology (by omega : -(p : ℤ) < 0) k (a.map f) := by
  let P := oneVertexPlumbing (-(p : ℤ))
  let hnd := isNegativeDefinite_oneVertexPlumbing (by omega : -(p : ℤ) < 0)
  let eR := exists_cycle_signedLatticeAugmentation_eq_one P R k
  let d : PlumbingCube (Fin 1) →₀ (ZMod 2)[X] := signedLatticeMapRange f eR.choose
  have hd_cyc : P.signedLatticeDifferential (ZMod 2) k d = 0 := by
    dsimp [d]; rw [signedLatticeDifferential_signedLatticeMapRange, eR.choose_spec.1, map_zero]
  have hd_aug : signedLatticeAugmentation P (ZMod 2) k d = 1 := by
    dsimp [d]; rw [signedLatticeAugmentation_mapRange, eR.choose_spec.2, Polynomial.map_one]
  let eqv := (coefficientEquivSignedLatticeHomologyOfUnique P (ZMod 2) k hnd d hd_cyc hd_aug).trans
    (signedLatticeHomologyZModTwoIso P k).toLinearEquiv
  have h1 : signedLatticeHomologyModTwoReduction P k f
      (signedLatticeHomologyClass P R k eR.choose eR.choose_spec.1) =
      coefficientEquivOneVertexPlumbingLatticeHomology (by omega : -(p : ℤ) < 0) k 1 := by
    have hval : eqv 1 = (signedLatticeHomologyZModTwoIso P k).hom
        (signedLatticeHomologyClass P (ZMod 2) k d hd_cyc) := by
      dsimp [eqv, LinearEquiv.trans_apply]; simp [P]
    rw [signedLatticeHomologyModTwoReduction, LinearMap.comp_apply,
      signedLatticeHomologyBaseChange_class, ← hval]
    exact zmod_two_poly_linearEquiv_unique eqv
      (coefficientEquivOneVertexPlumbingLatticeHomology (by omega : -(p : ℤ) < 0) k) 1
  have ha : coefficientEquivOneVertexPlumbingSignedLatticeHomology R hp k a =
      a • signedLatticeHomologyClass P R k eR.choose eR.choose_spec.1 := by
    rw [coefficientEquivOneVertexPlumbingSignedLatticeHomology]; simp [P]
  rw [ha, map_smulₛₗ]
  exact (congrArg ((a.map f) • ·) h1).trans (by rw [← map_smul, smul_eq_mul, mul_one])

/-- **One-vertex negative-framing witness**: verifies negative-definiteness, intersection matrix,
rank-`1` signed homology, non-exactness, mod-`2` compatibility, and `p = 2` (`ℝP³ = L(2, 1)`). -/
theorem singleVertexFraming_plumbing_witness {p : ℕ} (hp : 0 < p) (R : Type*) [CommRing R]
    [Nontrivial R] (k : (oneVertexPlumbing (-(p : ℤ))).characteristicVectors) :
    (oneVertexPlumbing (-(p : ℤ))).IsNegativeDefinite ∧
      (oneVertexPlumbing (-(p : ℤ))).intersectionMatrix = !![-(p : ℤ)] ∧
      Nonempty (R[X] ≃ₗ[R[X]] (oneVertexPlumbing (-(p : ℤ))).signedLatticeHomology R k) ∧
      ¬ ((oneVertexPlumbing (-(p : ℤ))).signedLatticeShortComplex R k).Exact ∧
      (∀ a : (ZMod 2)[X],
        (signedLatticeHomologyZModTwoIso (oneVertexPlumbing (-(p : ℤ))) k).hom
            (coefficientEquivOneVertexPlumbingSignedLatticeHomology (ZMod 2) hp k a) =
          coefficientEquivOneVertexPlumbingLatticeHomology (by omega : -(p : ℤ) < 0) k a) ∧
      let k₀ : (oneVertexPlumbing (-2)).characteristicVectors :=
        ⟨(oneVertexPlumbing (-2)).canonicalCharacteristic,
          (oneVertexPlumbing (-2)).isCharacteristicVector_canonicalCharacteristic⟩
      ((oneVertexPlumbing (-2)).IsNegativeDefinite ∧
        (oneVertexPlumbing (-2)).intersectionMatrix = !![(-2 : ℤ)] ∧
        Nonempty (ℤ[X] ≃ₗ[ℤ[X]] (oneVertexPlumbing (-2)).signedLatticeHomology ℤ k₀) ∧
        ¬ ((oneVertexPlumbing (-2)).signedLatticeShortComplex ℤ k₀).Exact ∧
        (∀ a : ℤ[X], signedLatticeHomologyModTwoReduction (oneVertexPlumbing (-2)) k₀
            (Int.castRingHom (ZMod 2))
            (coefficientEquivOneVertexPlumbingSignedLatticeHomology ℤ (by decide) k₀ a) =
          coefficientEquivOneVertexPlumbingLatticeHomology (by decide) k₀
            (a.map (Int.castRingHom (ZMod 2)))) ∧
        (∀ a : (ZMod 2)[X], (signedLatticeHomologyZModTwoIso (oneVertexPlumbing (-2)) k₀).hom
            (coefficientEquivOneVertexPlumbingSignedLatticeHomology (ZMod 2) (by decide) k₀ a) =
          coefficientEquivOneVertexPlumbingLatticeHomology (by decide) k₀ a)) := by
  have hnd := isNegativeDefinite_oneVertexPlumbing (by omega : -(p : ℤ) < 0)
  have hnd2 := isNegativeDefinite_oneVertexPlumbing (by decide : (-2 : ℤ) < 0)
  exact ⟨hnd, oneVertexPlumbing_intersectionMatrix _,
    ⟨coefficientEquivOneVertexPlumbingSignedLatticeHomology R hp k⟩,
    not_exact_signedLatticeShortComplex _ R hnd k,
    coefficientEquivOneVertexPlumbingSignedLatticeHomology_zmod_two_compat hp k, hnd2,
    oneVertexPlumbing_intersectionMatrix _, ⟨coefficientEquivOneVertexPlumbingSignedLatticeHomology
      ℤ (by decide) _⟩, not_exact_signedLatticeShortComplex _ ℤ hnd2 _,
    coefficientEquivOneVertexPlumbingSignedLatticeHomology_modTwo_compat _ (by decide) _,
    coefficientEquivOneVertexPlumbingSignedLatticeHomology_zmod_two_compat (by decide) _⟩

end OneVertexAndWitness

end RankOneAndOneVertex

end LowDimTopology.FilteredGridPlumbingInterop
