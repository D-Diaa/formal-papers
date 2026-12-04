/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Bialgebra.PrimitiveEmbedding
public import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.ChordDiagramHopf
public import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.MarkovLinkingCasson
public import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.OrthogonalTraceWeights

import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# Chord Diagram Hopf Algebras, Milnor-Moore Decomposition, Conway `c_2`, and `so_N` Weights

This module synthesizes Bar-Natan's chord diagram Hopf algebra `ChordDiagramAlgebra R` and its
deframed quotient `DeframedChordDiagramAlgebra R`, establishes the characteristic-zero
Milnor-Moore bialgebra isomorphism `SymmetricAlgebra K (primitiveSubmodule K H) ≃ₐc[K] H` for
connected `ℕ`-graded commutative cocommutative bialgebras (and specializes it to both chord
diagram Hopf algebras), and collects the Conway coefficient `c_2` (braided Casson invariant)
crossing-jump and connected-sum theorems together with `(4T)` invariance and separation results
for the orthogonal `so_N` trace weight system, under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Vassiliev.primitiveSymmetricAlgebraBialgHom`: the canonical `K`-bialgebra
  homomorphism `SymmetricAlgebra K (Bialgebra.primitiveSubmodule K H) →ₐc[K] H`.
* `PaperLib.KnotTheory.Vassiliev.symmetricAlgebraPrimitiveBialgEquiv`: the Milnor-Moore bialgebra
  isomorphism `SymmetricAlgebra K (Bialgebra.primitiveSubmodule K H) ≃ₐc[K] H` for a connected
  `ℕ`-graded commutative cocommutative bialgebra over a characteristic-zero field.
* `PaperLib.KnotTheory.Vassiliev.soNTraceAlgebraLinear`: the `R`-linear descent of the `so_N`
  trace weight system to `ChordDiagramAlgebra R`.

## Main results

* `PaperLib.KnotTheory.Vassiliev.chordDiagramAlgebra_gradedCommCocHopf`: connected `ℕ`-graded
  commutative cocommutative Hopf structures and Takeuchi antipode agreement on
  `ChordDiagramAlgebra R` and `DeframedChordDiagramAlgebra R`.
* `PaperLib.KnotTheory.Vassiliev.deframedChordDiagramAlgebra_quotient_and_primTwo`: surjectivity of
  the deframing quotient, killing of `singleChord`, and survival of `deframedPrimTwo R ≠ 0`.
* `PaperLib.KnotTheory.Vassiliev.primitiveSymmetricAlgebraBialgHom_bijective`: bijectivity of
  `primitiveSymmetricAlgebraBialgHom K H` for connected `ℕ`-graded commutative cocommutative
  bialgebras over characteristic-zero fields.
* `PaperLib.KnotTheory.Vassiliev.milnorMoore_primitiveChords_polyGen`: Milnor-Moore bialgebra and
  polynomial-algebra generation for `ChordDiagramAlgebra K` and `DeframedChordDiagramAlgebra K`.
* `PaperLib.KnotTheory.Vassiliev.conwayCoeff_c2Casson_crossingJump`: finite-type, skein
  crossing-jump, connected-sum additivity, and `(2, 2k + 1)` torus-knot formulas for `c_2`.
* `PaperLib.KnotTheory.Vassiliev.soNWeightSystem_fourTerm_invariance`: `(4T)` invariance, explicit
  low-degree evaluations, and characteristic-zero separation for `soNTraceWeight`.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings* (1993), CBMS Regional Conference Series
  in Mathematics 82, Chapter 5, Sections 5.2 and 5.6, doi:10.1090/cbms/082, ISBN 978-0-8218-0738-5.
* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Graduate Texts in Mathematics 155, xii+531,
  Chapters III and XX, doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6, MR1321145.

## Tags

chord diagram, Vassiliev invariant, Hopf algebra, Milnor-Moore theorem, Conway polynomial,
Casson invariant, orthogonal weight system
-/

public section

open scoped TensorProduct BigOperators
open Combinatorics TauCeti TauCeti.BraidGroup KnotTheory.Vassiliev

namespace PaperLib.KnotTheory.Vassiliev

/-! ### 1. Connected Graded Commutative Cocommutative Chord Diagram Hopf Algebras -/

section ChordDiagramHopfStructure

/-- Both `ChordDiagramAlgebra R` and its deframed quotient `DeframedChordDiagramAlgebra R` carry
connected `ℕ`-graded commutative cocommutative `R`-Hopf algebra structures whose antipodes coincide
with Takeuchi's convolution series. -/
theorem chordDiagramAlgebra_gradedCommCocHopf (R : Type*) [CommRing R] :
    Nonempty (GradedAlgebra (chordGrade R)) ∧
      Bialgebra.IsConnectedGraded R (chordGrade R) ∧
      Coalgebra.IsCocomm R (ChordDiagramAlgebra R) ∧
      (∀ x : ChordDiagramAlgebra R,
        HopfAlgebra.antipode R (A := ChordDiagramAlgebra R) x =
          @Bialgebra.takeuchiAntipode R (ChordDiagramAlgebra R) _ _ _
            (Bialgebra.IsConnectedGraded.isTakeuchiConilpotent (R := R) (chordGrade R)) x) ∧
      Nonempty (GradedAlgebra (deframedGrade R)) ∧
      Bialgebra.IsConnectedGraded R (deframedGrade R) ∧
      Coalgebra.IsCocomm R (DeframedChordDiagramAlgebra R) ∧
      (∀ x : DeframedChordDiagramAlgebra R,
        HopfAlgebra.antipode R (A := DeframedChordDiagramAlgebra R) x =
          @Bialgebra.takeuchiAntipode R (DeframedChordDiagramAlgebra R) _ _ _
            (Bialgebra.IsConnectedGraded.isTakeuchiConilpotent (R := R) (deframedGrade R)) x) :=
  ⟨⟨inferInstance⟩, inferInstance, inferInstance, antipode_chordDiagramAlgebra_apply R,
    ⟨inferInstance⟩, inferInstance, inferInstance, antipode_deframedChordDiagramAlgebra_apply R⟩

/-- The deframing map `deframedQuotientBialgHom R` is a surjective bialgebra homomorphism killing
the single-chord generator, while the primitive element `primTwo R` survives deframing as a
nonzero primitive element `deframedPrimTwo R` whenever `[Nontrivial R]`. -/
theorem deframedChordDiagramAlgebra_quotient_and_primTwo (R : Type*) [CommRing R]
    [Nontrivial R] :
    Function.Surjective (deframedQuotientBialgHom R) ∧
      deframedQuotientBialgHom R (chordDiagramOf R singleChord) = 0 ∧
      Bialgebra.IsPrimitiveElem R (primTwo R) ∧
      primTwo R ≠ 0 ∧
      Bialgebra.IsPrimitiveElem R (deframedPrimTwo R) ∧
      deframedPrimTwo R ≠ 0 :=
  ⟨deframedQuotientBialgHom_surjective R, deframedQuotientBialgHom_singleChord R,
    isPrimitiveElem_primTwo R, primTwo_ne_zero R, isPrimitiveElem_deframedPrimTwo R,
    deframedPrimTwo_ne_zero R⟩

end ChordDiagramHopfStructure

/-! ### 2. Characteristic-Zero Milnor-Moore Polynomial Generation -/

universe u v

private theorem symmAlgHom_comp_equivMvPolynomial_symm {K : Type u} {H : Type v}
    [CommSemiring K] [CommSemiring H] [Algebra K H] {M : Type*} [AddCommMonoid M] [Module K M]
    (coeM : M → H) {ι : Type*} (b : Module.Basis ι K M) (f : SymmetricAlgebra K M →ₐ[K] H)
    (hf_iota : ∀ p : M, f (SymmetricAlgebra.ι K M p) = coeM p) :
    f.comp (SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom =
      MvPolynomial.aeval (R := K) fun i ↦ coeM (b i) := by
  apply MvPolynomial.algHom_ext
  intro i
  change f ((SymmetricAlgebra.equivMvPolynomial b).symm (MvPolynomial.X i)) =
    MvPolynomial.aeval (R := K) (fun i ↦ coeM (b i)) (MvPolynomial.X i)
  rw [SymmetricAlgebra.equivMvPolynomial_symm_X, hf_iota, MvPolynomial.aeval_X]

section MilnorMoore

variable (K : Type u) (H : Type v) [Field K] [CommRing H] [Bialgebra K H]

/-- Canonical `K`-bialgebra homomorphism `SymmetricAlgebra K (primitiveSubmodule K H) →ₐc[K] H`
sending each primitive element `p` in `primitiveSubmodule K H` to its underlying element in `H`. -/
noncomputable def primitiveSymmetricAlgebraBialgHom :
    SymmetricAlgebra K (Bialgebra.primitiveSubmodule K H) →ₐc[K] H :=
  let φ₀ : SymmetricAlgebra K (Bialgebra.primitiveSubmodule K H) →ₐ[K] H :=
    SymmetricAlgebra.lift (Bialgebra.primitiveSubmodule K H).subtype
  BialgHom.ofAlgHom φ₀
    (by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro p
      change Coalgebra.counit (R := K) (φ₀ (SymmetricAlgebra.ι K _ p)) =
        Coalgebra.counit (R := K) (SymmetricAlgebra.ι K _ p)
      rw [SymmetricAlgebra.lift_ι_apply, Submodule.subtype_apply, p.2.counit_eq_zero,
        SymmetricAlgebra.counit_ι])
    (by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro p
      change (Algebra.TensorProduct.map φ₀ φ₀)
          (Coalgebra.comul (R := K) (SymmetricAlgebra.ι K _ p)) =
        Coalgebra.comul (R := K) (φ₀ (SymmetricAlgebra.ι K _ p))
      rw [SymmetricAlgebra.comul_ι, map_add, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, map_one, SymmetricAlgebra.lift_ι_apply,
        Submodule.subtype_apply, p.2.comul_eq_tmul_add_tmul, add_comm])

/-- Underlying `K`-algebra homomorphism of `primitiveSymmetricAlgebraBialgHom K H`. -/
theorem primitiveSymmetricAlgebraBialgHom_toAlgHom :
    (primitiveSymmetricAlgebraBialgHom K H).toAlgHom =
      SymmetricAlgebra.lift (Bialgebra.primitiveSubmodule K H).subtype :=
  AlgHom.ext fun _ ↦ (rfl)

/-- Application of `primitiveSymmetricAlgebraBialgHom K H` agrees with `SymmetricAlgebra.lift`. -/
theorem primitiveSymmetricAlgebraBialgHom_apply
    (x : SymmetricAlgebra K (Bialgebra.primitiveSubmodule K H)) :
    primitiveSymmetricAlgebraBialgHom K H x =
      SymmetricAlgebra.lift (Bialgebra.primitiveSubmodule K H).subtype x :=
  (rfl)

/-- Evaluation of `primitiveSymmetricAlgebraBialgHom K H` on a generator `ι p`. -/
@[simp]
theorem primitiveSymmetricAlgebraBialgHom_iota
    (p : Bialgebra.primitiveSubmodule K H) :
    primitiveSymmetricAlgebraBialgHom K H
        (SymmetricAlgebra.ι K (Bialgebra.primitiveSubmodule K H) p) =
      p.1 :=
  SymmetricAlgebra.lift_ι_apply (Bialgebra.primitiveSubmodule K H).subtype p

/-- **Milnor-Moore bijectivity**: for any connected `ℕ`-graded commutative cocommutative
`K`-bialgebra `(H, ℬ)` over a field `K` of characteristic zero, the canonical bialgebra
homomorphism `primitiveSymmetricAlgebraBialgHom K H` is bijective. -/
theorem primitiveSymmetricAlgebraBialgHom_bijective [CharZero K]
    [Coalgebra.IsCocomm K H] (ℬ : ℕ → Submodule K H) [GradedAlgebra ℬ]
    [Bialgebra.IsConnectedGraded K ℬ] :
    Function.Bijective (primitiveSymmetricAlgebraBialgHom K H) := by
  let P := Bialgebra.primitiveSubmodule K H
  let b := Module.Basis.ofVectorSpace K P
  let v : Module.Basis.ofVectorSpaceIndex K P → H := fun i ↦ (b i).1
  have hv : ∀ i, Bialgebra.IsPrimitiveElem K (v i) := fun i ↦ (b i).2
  have hli : LinearIndependent K v :=
    (LinearMap.linearIndependent_iff P.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).mpr b.linearIndependent
  have hinj : Function.Injective (MvPolynomial.aeval (R := K) v) :=
    Bialgebra.injective_aeval_of_isPrimitiveElem hv hli
  have hrange : (MvPolynomial.aeval (R := K) v).range = ⊤ := by
    refine Bialgebra.eq_top_of_forall_primitive_mem ℬ (MvPolynomial.aeval (R := K) v).range
      fun x hc hΔ ↦ ?_
    have hxP : x ∈ P := (Bialgebra.mem_primitiveSubmodule_iff x).mpr ⟨hc, hΔ.trans (add_comm _ _)⟩
    have hrepr : (b.repr ⟨x, hxP⟩).sum (fun i c ↦ c • b i) = ⟨x, hxP⟩ := by
      rw [← Finsupp.linearCombination_apply]
      exact b.linearCombination_repr ⟨x, hxP⟩
    have hx_eq : ∑ i ∈ (b.repr ⟨x, hxP⟩).support, (b.repr ⟨x, hxP⟩ i) • v i = x := by
      have hsub := congrArg P.subtype hrepr
      simpa [Finsupp.sum, v] using hsub
    rw [← hx_eq]
    refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ ?_ _
    exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X v i⟩
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := K) v) := fun y ↦
    (MvPolynomial.aeval (R := K) v).mem_range.mp (hrange ▸ Algebra.mem_top)
  have hbij_aeval : Function.Bijective (MvPolynomial.aeval (R := K) v) := ⟨hinj, hsurj⟩
  let e := SymmetricAlgebra.equivMvPolynomial b
  have hcomp_bij : Function.Bijective ((primitiveSymmetricAlgebraBialgHom K H) ∘ e.symm) := by
    change Function.Bijective
      ((primitiveSymmetricAlgebraBialgHom K H).toAlgHom.comp e.symm.toAlgHom)
    rw [symmAlgHom_comp_equivMvPolynomial_symm Subtype.val b
      (primitiveSymmetricAlgebraBialgHom K H).toAlgHom (primitiveSymmetricAlgebraBialgHom_iota K H)]
    exact hbij_aeval
  exact (Function.Bijective.of_comp_iff (primitiveSymmetricAlgebraBialgHom K H)
    e.symm.bijective).mp hcomp_bij

private theorem adjoin_primitiveSubmodule_eq_top [CharZero K] [Coalgebra.IsCocomm K H]
    (ℬ : ℕ → Submodule K H) [GradedAlgebra ℬ] [Bialgebra.IsConnectedGraded K ℬ] :
    Algebra.adjoin K (Bialgebra.primitiveSubmodule K H : Set H) = ⊤ :=
  Bialgebra.eq_top_of_forall_primitive_mem ℬ
    (Algebra.adjoin K (Bialgebra.primitiveSubmodule K H : Set H))
    fun x hc hΔ ↦ Algebra.subset_adjoin
      ((Bialgebra.mem_primitiveSubmodule_iff x).mpr ⟨hc, hΔ.trans (add_comm _ _)⟩)

/-- **Milnor-Moore bialgebra isomorphism** for any connected `ℕ`-graded commutative cocommutative
`K`-bialgebra `(H, ℬ)` over a field `K` of characteristic zero:
`SymmetricAlgebra K (primitiveSubmodule K H) ≃ₐc[K] H`. -/
noncomputable def symmetricAlgebraPrimitiveBialgEquiv [CharZero K]
    [Coalgebra.IsCocomm K H] (ℬ : ℕ → Submodule K H) [GradedAlgebra ℬ]
    [Bialgebra.IsConnectedGraded K ℬ] :
    SymmetricAlgebra K (Bialgebra.primitiveSubmodule K H) ≃ₐc[K] H :=
  BialgEquiv.ofBijective (primitiveSymmetricAlgebraBialgHom K H)
    (primitiveSymmetricAlgebraBialgHom_bijective K H ℬ)

/-- Underlying `K`-bialgebra homomorphism of `symmetricAlgebraPrimitiveBialgEquiv K H ℬ`. -/
theorem symmetricAlgebraPrimitiveBialgEquiv_toBialgHom [CharZero K]
    [Coalgebra.IsCocomm K H] (ℬ : ℕ → Submodule K H) [GradedAlgebra ℬ]
    [Bialgebra.IsConnectedGraded K ℬ] :
    (symmetricAlgebraPrimitiveBialgEquiv K H ℬ).toBialgHom =
      primitiveSymmetricAlgebraBialgHom K H :=
  (rfl)

/-- Forward application of `symmetricAlgebraPrimitiveBialgEquiv K H ℬ` agrees with
`primitiveSymmetricAlgebraBialgHom K H`. -/
theorem symmetricAlgebraPrimitiveBialgEquiv_apply [CharZero K]
    [Coalgebra.IsCocomm K H] (ℬ : ℕ → Submodule K H) [GradedAlgebra ℬ]
    [Bialgebra.IsConnectedGraded K ℬ]
    (x : SymmetricAlgebra K (Bialgebra.primitiveSubmodule K H)) :
    symmetricAlgebraPrimitiveBialgEquiv K H ℬ x =
      primitiveSymmetricAlgebraBialgHom K H x :=
  (rfl)

/-- Evaluation of `symmetricAlgebraPrimitiveBialgEquiv K H ℬ` on a generator `ι p`. -/
@[simp]
theorem symmetricAlgebraPrimitiveBialgEquiv_iota [CharZero K] [Coalgebra.IsCocomm K H]
    (ℬ : ℕ → Submodule K H) [GradedAlgebra ℬ] [Bialgebra.IsConnectedGraded K ℬ]
    (p : Bialgebra.primitiveSubmodule K H) :
    symmetricAlgebraPrimitiveBialgEquiv K H ℬ
        (SymmetricAlgebra.ι K (Bialgebra.primitiveSubmodule K H) p) =
      p.1 :=
  primitiveSymmetricAlgebraBialgHom_iota K H p

/-- Inverse evaluation of `symmetricAlgebraPrimitiveBialgEquiv K H ℬ` on a primitive element
recovers the symmetric-algebra generator `ι p`. -/
@[simp]
theorem symmetricAlgebraPrimitiveBialgEquiv_symm_coe [CharZero K]
    [Coalgebra.IsCocomm K H] (ℬ : ℕ → Submodule K H) [GradedAlgebra ℬ]
    [Bialgebra.IsConnectedGraded K ℬ] (p : Bialgebra.primitiveSubmodule K H) :
    (symmetricAlgebraPrimitiveBialgEquiv K H ℬ).symm p.1 =
      SymmetricAlgebra.ι K (Bialgebra.primitiveSubmodule K H) p := by
  rw [← symmetricAlgebraPrimitiveBialgEquiv_iota K H ℬ p, BialgEquiv.symm_apply_apply]

end MilnorMoore

private theorem bijective_aeval_of_symmAlgHom {K : Type u} {H : Type v} [CommSemiring K]
    [CommSemiring H] [Algebra K H] {M : Type*} [AddCommMonoid M] [Module K M] (coeM : M → H)
    {ι : Type*} (b : Module.Basis ι K M) (f : SymmetricAlgebra K M →ₐ[K] H)
    (hf_bij : Function.Bijective f) (hf_iota : ∀ p : M, f (SymmetricAlgebra.ι K M p) = coeM p) :
    Function.Bijective (MvPolynomial.aeval (R := K) fun i ↦ coeM (b i)) := by
  have hcomp :
      Function.Bijective (f.comp (SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom) :=
    hf_bij.comp (SymmetricAlgebra.equivMvPolynomial b).symm.bijective
  rwa [symmAlgHom_comp_equivMvPolynomial_symm coeM b f hf_iota] at hcomp

/-- **Milnor-Moore polynomial generation for chord diagrams**: over any field `K` of
characteristic zero, both `ChordDiagramAlgebra K` and `DeframedChordDiagramAlgebra K` are
generated as `K`-algebras by their primitive elements, admit canonical bialgebra isomorphisms
`SymmetricAlgebra K (primitiveSubmodule K _) ≃ₐc[K] _`, admit polynomial-ring isomorphisms
`MvPolynomial ι K ≃ₐ[K] _` on any `K`-basis of primitive elements, and contain the nontrivial
primitive degree-`2` elements `primTwo K` and `deframedPrimTwo K`. -/
theorem milnorMoore_primitiveChords_polyGen {K : Type u} [Field K] [CharZero K] :
    Nonempty (SymmetricAlgebra K
        (Bialgebra.primitiveSubmodule K (ChordDiagramAlgebra K)) ≃ₐc[K]
      ChordDiagramAlgebra K) ∧
      Nonempty (SymmetricAlgebra K
          (Bialgebra.primitiveSubmodule K (DeframedChordDiagramAlgebra K)) ≃ₐc[K]
        DeframedChordDiagramAlgebra K) ∧
      Algebra.adjoin K
        (Bialgebra.primitiveSubmodule K (ChordDiagramAlgebra K) : Set (ChordDiagramAlgebra K)) =
        ⊤ ∧
      Algebra.adjoin K
        (Bialgebra.primitiveSubmodule K (DeframedChordDiagramAlgebra K) :
          Set (DeframedChordDiagramAlgebra K)) = ⊤ ∧
      (∀ (ι : Type*) (b : Module.Basis ι K
          (Bialgebra.primitiveSubmodule K (ChordDiagramAlgebra K))),
        Function.Bijective (MvPolynomial.aeval (R := K) fun i ↦ (b i).1)) ∧
      (∀ (ι : Type*) (b : Module.Basis ι K
          (Bialgebra.primitiveSubmodule K (DeframedChordDiagramAlgebra K))),
        Function.Bijective (MvPolynomial.aeval (R := K) fun i ↦ (b i).1)) ∧
      (primTwo K ∈ Bialgebra.primitiveSubmodule K (ChordDiagramAlgebra K) ∧ primTwo K ≠ 0) ∧
      (deframedPrimTwo K ∈ Bialgebra.primitiveSubmodule K (DeframedChordDiagramAlgebra K) ∧
        deframedPrimTwo K ≠ 0) := by
  refine ⟨⟨symmetricAlgebraPrimitiveBialgEquiv K (ChordDiagramAlgebra K) (chordGrade K)⟩,
    ⟨symmetricAlgebraPrimitiveBialgEquiv K (DeframedChordDiagramAlgebra K) (deframedGrade K)⟩,
    adjoin_primitiveSubmodule_eq_top K (ChordDiagramAlgebra K) (chordGrade K),
    adjoin_primitiveSubmodule_eq_top K (DeframedChordDiagramAlgebra K) (deframedGrade K),
    fun _ b ↦
      let φ := symmetricAlgebraPrimitiveBialgEquiv K (ChordDiagramAlgebra K) (chordGrade K)
      bijective_aeval_of_symmAlgHom Subtype.val b φ.toAlgEquiv.toAlgHom φ.bijective
        (symmetricAlgebraPrimitiveBialgEquiv_iota K (ChordDiagramAlgebra K) (chordGrade K)),
    fun _ b ↦
      let φ :=
        symmetricAlgebraPrimitiveBialgEquiv K (DeframedChordDiagramAlgebra K) (deframedGrade K)
      bijective_aeval_of_symmAlgHom Subtype.val b φ.toAlgEquiv.toAlgHom φ.bijective
        (symmetricAlgebraPrimitiveBialgEquiv_iota K (DeframedChordDiagramAlgebra K)
          (deframedGrade K)),
    ⟨isPrimitiveElem_primTwo K, primTwo_ne_zero K⟩,
    ⟨isPrimitiveElem_deframedPrimTwo K, deframedPrimTwo_ne_zero K⟩⟩

/-! ### 3. Conway Coefficient `c_2` (Casson Invariant) Crossing-Jump and Additivity -/

section ConwayCasson

/-- Unified summary of low-degree Conway coefficients and the braided Casson invariant `c_2`:
finite-type degree `r` for `conwayCoeff r`, identifications of `c_0` and `c_1`, the crossing-jump
skein relation `c_2(b σ_i c) - c_2(b σ_i⁻¹ c) = lk(b c)`, single-twist jump `c_2(b σ_i²)`,
connected-sum additivity, and `(2, 2k+1)` torus-knot evaluations separating the trefoil and `(2, 5)`
torus knot from the unknot. -/
theorem conwayCoeff_c2Casson_crossingJump :
    (∀ r : ℕ, IsFiniteTypeInvariant r (conwayCoeff r)) ∧
      (∀ β : MarkovBraid, conwayCoeff 0 β = if β.componentCount = 1 then 1 else 0) ∧
      (∀ β : MarkovBraid,
        conwayCoeff 1 β = if β.componentCount = 2 then braidTotalLinkingNumber β else 0) ∧
      (∀ {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n),
        (⟨n, b * c⟩ : MarkovBraid).componentCount = 2 →
        conwayCoeff 2 ⟨n, b * sigma (n := n + 1) i * c⟩ -
          conwayCoeff 2 ⟨n, b * (sigma (n := n + 1) i)⁻¹ * c⟩ =
          braidTotalLinkingNumber ⟨n, b * c⟩) ∧
      (∀ {n : ℕ} (b : BraidGroup (n + 1)) (i : Fin n),
        (⟨n, b⟩ : MarkovBraid).componentCount = 1 →
        conwayCoeff 2 ⟨n, b * sigma (n := n + 1) i ^ 2⟩ =
          conwayCoeff 2 ⟨n, b⟩ + braidTotalLinkingNumber ⟨n, b * sigma (n := n + 1) i⟩) ∧
      (∀ β₁ β₂ : MarkovBraid, β₁.componentCount = 1 → β₂.componentCount = 1 →
        conwayCoeff 2 (braidConnectedSum β₁ β₂) = conwayCoeff 2 β₁ + conwayCoeff 2 β₂) ∧
      (∀ k : ℕ, (twoStrandBraid (2 * (k : ℤ) + 1)).componentCount = 1 ∧
        conwayCoeff 2 (twoStrandBraid (2 * (k : ℤ) + 1)) = ((k * (k + 1) / 2 : ℕ) : ℤ)) ∧
      (cassonInvariant (twoStrandBraid 1) = 0 ∧
        cassonInvariant (twoStrandBraid 3) = 1 ∧
        cassonInvariant (twoStrandBraid 5) = 3) :=
  ⟨conwayCoeff_isFiniteTypeInvariant, conwayCoeff_zero_eq, conwayCoeff_one_eq,
    fun b c i hc ↦ conwayCoeff_two_skein b c i hc,
    fun b i hb ↦ conwayCoeff_two_mul_sigma_sq hb i,
    fun _ _ h₁ h₂ ↦ conwayCoeff_two_braidConnectedSum h₁ h₂,
    fun k ↦ ⟨isKnot_twoStrandBraid_odd k, conwayCoeff_two_twoStrand_odd k⟩,
    ⟨by rw [cassonInvariant_def, conwayCoeff_two_twoStrand_one],
     by rw [cassonInvariant_def, conwayCoeff_two_twoStrand_three],
     by rw [cassonInvariant_def, conwayCoeff_two_twoStrand_five]⟩⟩

end ConwayCasson

/-! ### 4. Orthogonal `so_N` Weight System, `(4T)` Invariance, and Separation Properties -/

section OrthogonalWeights

/-- `R`-linear evaluation of the `so(N)` trace weight system on `ChordDiagramAlgebra R`. -/
noncomputable def soNTraceAlgebraLinear (N : ℕ) (R : Type*) [CommRing R] :
    ChordDiagramAlgebra R →ₗ[R] R :=
  DirectSum.toModule R ℕ R fun k ↦
    vassilievLift (soNWeightSystem N R k).1 (soNWeightSystem N R k).2

/-- Definitional unfolding for `soNTraceAlgebraLinear`. -/
theorem soNTraceAlgebraLinear_def (N : ℕ) (R : Type*) [CommRing R] :
    soNTraceAlgebraLinear N R =
      DirectSum.toModule R ℕ R fun k ↦
        vassilievLift (soNWeightSystem N R k).1 (soNWeightSystem N R k).2 :=
  (rfl)

/-- Evaluation of `soNTraceAlgebraLinear N R` on a chord diagram `c` returns `soNTraceWeight`. -/
@[simp]
theorem soNTraceAlgebraLinear_of (N : ℕ) (R : Type*) [CommRing R] {k : ℕ}
    (c : ChordDiagram k) :
    soNTraceAlgebraLinear N R (chordDiagramOf R c) = soNTraceWeight N R k c := by
  rw [soNTraceAlgebraLinear_def, chordDiagramOf_def,
    ← DirectSum.lof_eq_of R ℕ (fun m ↦ VassilievModule m R), DirectSum.toModule_lof,
    vassilievLift_of, soNWeightSystem_apply]

/-- Evaluation of `soNTraceAlgebraLinear N R` on the unit `1` returns `N`. -/
@[simp]
theorem soNTraceAlgebraLinear_one (N : ℕ) (R : Type*) [CommRing R] :
    soNTraceAlgebraLinear N R 1 = (N : R) := by
  rw [← chordDiagramOf_empty R, soNTraceAlgebraLinear_of, soNTraceWeight_emptyChord]

/-- Evaluation of `soNTraceAlgebraLinear N R` on the primitive degree-`2` element `primTwo R`. -/
theorem soNTraceAlgebraLinear_primTwo (N : ℕ) (R : Type*) [CommRing R] :
    soNTraceAlgebraLinear N R (primTwo R) =
      ((N * (N - 1) : ℕ) : R) - ((N * (N - 1) ^ 2 : ℕ) : R) := by
  rw [primTwo_def, map_sub, soNTraceAlgebraLinear_of, soNTraceAlgebraLinear_of,
    soNTraceWeight_intersectingTwo, soNTraceWeight_nonIntersectingTwo]

/-- **Orthogonal `so_N` weight system `(4T)` invariance and separation**:
for every `N : ℕ` and commutative ring `R`, `soNTraceWeight N R k` satisfies the `(4T)` relation at
all degrees `k`, descends to `VassilievModule k R` and `ChordDiagramAlgebra R`, evaluates explicitly
on degree `0, 1, 2` diagrams, vanishes identically on `(4T)` relations, agrees on both degree-`2`
diagrams when `N = 2`, and separates `singleChord` (`N ≥ 2`), `nonIntersectingTwo` vs.
`intersectingTwo` (`N ≥ 3`), and `primTwo R ≠ 0` (`N ≥ 3`) over characteristic-zero rings. -/
theorem soNWeightSystem_fourTerm_invariance (N : ℕ) (R : Type*) [CommRing R] :
    (∀ k : ℕ, SatisfiesFourTerm (soNTraceWeight N R k)) ∧
      (∀ {k : ℕ} {c₁ c₂ c₃ c₄ : ChordDiagram k}, IsFourTermTuple c₁ c₂ c₃ c₄ →
        (soNWeightSystem N R k).1 c₁ - (soNWeightSystem N R k).1 c₂ +
          (soNWeightSystem N R k).1 c₃ - (soNWeightSystem N R k).1 c₄ = 0) ∧
      (soNTraceWeight N R 0 emptyChord = (N : R) ∧
        soNTraceWeight N R 1 singleChord = -((N * (N - 1) : ℕ) : R) ∧
        soNTraceWeight N R 2 nonIntersectingTwo = ((N * (N - 1) ^ 2 : ℕ) : R) ∧
        soNTraceWeight N R 2 intersectingTwo = ((N * (N - 1) : ℕ) : R)) ∧
      (soNTraceWeight 2 R 2 nonIntersectingTwo = soNTraceWeight 2 R 2 intersectingTwo) ∧
      (∀ [CharZero R], 2 ≤ N → soNTraceWeight N R 1 singleChord ≠ 0) ∧
      (∀ [CharZero R], 3 ≤ N →
        soNTraceWeight N R 2 nonIntersectingTwo ≠ soNTraceWeight N R 2 intersectingTwo ∧
          soNTraceAlgebraLinear N R (primTwo R) ≠ 0) := by
  refine ⟨soNTraceWeight_satisfiesFourTerm N R, fun h ↦ ?_,
    ⟨soNTraceWeight_emptyChord N R, soNTraceWeight_singleChord N R,
      soNTraceWeight_nonIntersectingTwo N R, soNTraceWeight_intersectingTwo N R⟩,
    soNTraceWeight_two_eq R, fun hN ↦ soNTraceWeight_singleChord_ne_zero hN R, fun hN ↦ ⟨?_, ?_⟩⟩
  · simpa only [soNWeightSystem_apply] using soNTraceWeight_satisfiesFourTerm N R _ h
  · exact soNTraceWeight_nonIntersectingTwo_ne_intersectingTwo hN R
  · intro h0
    rw [soNTraceAlgebraLinear_primTwo, sub_eq_zero] at h0
    have hne := soNTraceWeight_nonIntersectingTwo_ne_intersectingTwo hN R
    rw [soNTraceWeight_nonIntersectingTwo, soNTraceWeight_intersectingTwo] at hne
    exact hne h0.symm

end OrthogonalWeights

end PaperLib.KnotTheory.Vassiliev
