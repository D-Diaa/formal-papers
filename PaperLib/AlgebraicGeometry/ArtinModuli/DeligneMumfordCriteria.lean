module

public import PaperLib.AlgebraicGeometry.ArtinModuli.Representability
public import PaperLib.AlgebraicGeometry.ArtinModuli.UnramifiedInertia
public import PaperLib.Meta.Megatheorem

import PaperLib.AlgebraicGeometry.ArtinModuli.DeligneProof

/-!
# Artin's Deligne–Mumford Criterion and Keel–Mori Diagonal Corollaries

This module proves Artin's unramified-diagonal characterization of Deligne–Mumford stacks
(`artin_deligneMumford_of_hasUnramifiedDiagonal`; Artin 1974; Laumon–Moret-Bailly 2000, Thm. 8.1;
Stacks Project, Tag 06N3), derives the complete 5-way `List.TFAE` equivalence for locally finitely
presented algebraic stacks (`isDeligneMumfordStack_tfae`), connects Artin's representability
theorem (`artin_representability_algebraicStack`) and Keel–Mori
(`PaperLib.AlgebraicGeometry.keel_mori_coarse_moduli_space`)
to separated stacks with affine or unramified diagonal via Zariski's Main Theorem
(`UnramifiedInertia`), and proves base cases under standard Lean axioms and sharpness
counterexamples.

## Main declarations

- Main theorem (under standard Lean axioms): `artin_deligneMumford_of_hasUnramifiedDiagonal`.
- Deligne–Mumford characterization corollaries (under standard Lean axioms):
  `isDeligneMumfordStack_of_isLfpAlgebraicStack_of_hasUnramifiedDiagonal`,
  `isLfpDeligneMumfordStack_iff_isDeligneMumfordStack`,
  `isDeligneMumfordStack_iff_hasUnramifiedDiagonal`,
  `isDeligneMumfordStack_iff_hasUnramifiedInertia`,
  `isDeligneMumfordStack_iff_forall_algClosed_subsingleton_stackLieAut`,
  `isDeligneMumfordStack_tfae`.
- Artin representability to Deligne–Mumford corollaries:
  `isLfpAlgebraicStack_of_artin_axioms` (under standard Lean axioms); and
  `isLfpDeligneMumfordStack_of_artin_axioms_of_hasUnramifiedDiagonal`,
  `isDeligneMumfordStack_of_artin_axioms_of_hasUnramifiedDiagonal`,
  `isDeligneMumfordStack_of_artin_axioms_of_hasUnramifiedInertia`,
  `isDeligneMumfordStack_of_artin_axioms_of_subsingleton_stackLieAut`,
  `isLfpDeligneMumfordStack_discrete_of_artin_axioms` (`@[megatheorem_corollary]`).
- Keel–Mori diagonal & unramifiedness corollaries (`@[megatheorem_corollary]`):
  `keel_mori_separated_of_isSeparatedStack_of_hasAffineDiagonal`,
  `keel_mori_separated_of_isSeparatedStack_of_hasUnramifiedDiagonal`,
  `keel_mori_separated_of_isDeligneMumfordStack_of_hasLfpDiagonal_of_isSeparatedStack`,
  `keel_mori_separated_of_isLfpDeligneMumfordStack_of_isSeparatedStack`,
  `keel_mori_separated_of_isLfpAlgebraicStack_of_subsingleton_stackLieAut`,
  `keel_mori_separated_of_artin_axioms_of_isSeparatedStack_of_hasAffineDiagonal`,
  `keel_mori_separated_of_artin_axioms_of_subsingleton_stackLieAut`.
- Base cases and sharpness counterexamples (under standard Lean axioms):
  `isLfpDeligneMumfordStack_discrete_of_isAlgebraicSpace`,
  `isLfpDeligneMumfordStack_discrete_yoneda`,
  `isLfpDeligneMumfordStack_discrete_spec_polyULiftZ`,
  `not_hasUnramifiedDiagonal_and_not_isDeligneMumfordStack_invertibleSheafStack`,
  `not_isLfpAlgebraicStack_discrete_spec_rat`.

## Source correspondence

- Literature: M. Artin, *Versal deformations and algebraic stacks*, Invent. Math. 27 (1974),
  165–189; G. Laumon and L. Moret-Bailly, *Champs algébriques*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete 39, Springer (2000), Thm. 8.1; Stacks Project, Tag 06N3.
-/

@[expose] public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open PaperLib.AlgebraicGeometry (keel_mori_separated_of_finite_diagonal invertibleSheafStack)
open PaperLib.AlgebraicGeometry.ArtinModuli
open PaperLib.AlgebraicGeometry.Stack
open PaperLib.CategoryTheory.Pseudofunctor (isoClassPresheaf)
open scoped PaperLib.CategoryTheory.Pseudofunctor

universe u

/-! ### 1. Artin's Unramified-Diagonal Characterization of Deligne–Mumford Stacks -/

/-- **Artin–Laumon–Moret-Bailly Deligne–Mumford characterization theorem** (Artin 1974;
Laumon–Moret-Bailly 2000, Thm. 8.1; Stacks Project, Tag 06N3): every locally finitely presented
algebraic stack `𝒳` with unramified diagonal admits a locally finitely presented étale stack atlas
and is therefore a locally finitely presented Deligne–Mumford stack. -/
theorem artin_deligneMumford_of_hasUnramifiedDiagonal (𝒳 : SchPseudofunctor.{u})
    (h𝒳 : IsLfpAlgebraicStack 𝒳) [HasUnramifiedDiagonal 𝒳] :
    IsLfpDeligneMumfordStack 𝒳 :=
  artin_deligneMumford_of_hasUnramifiedDiagonal_proof 𝒳 h𝒳

/-- Every locally finitely presented algebraic stack with unramified diagonal is a Deligne–Mumford
stack. -/
theorem isDeligneMumfordStack_of_isLfpAlgebraicStack_of_hasUnramifiedDiagonal
    (𝒳 : SchPseudofunctor.{u}) (h𝒳 : IsLfpAlgebraicStack 𝒳) [HasUnramifiedDiagonal 𝒳] :
    IsDeligneMumfordStack 𝒳 :=
  (artin_deligneMumford_of_hasUnramifiedDiagonal 𝒳 h𝒳).isDeligneMumfordStack

/-- **5-way Deligne–Mumford equivalence (`List.TFAE`)**: for any locally finitely presented
algebraic stack `𝒳`, being an lfp Deligne–Mumford stack, being a Deligne–Mumford stack, having
unramified diagonal, having unramified inertia, and having vanishing infinitesimal automorphism
groups `stackLieAut 𝒳 k x` over every algebraically closed field `k` are all equivalent. -/
theorem isDeligneMumfordStack_tfae (𝒳 : SchPseudofunctor.{u}) (h𝒳 : IsLfpAlgebraicStack 𝒳) :
    [IsLfpDeligneMumfordStack 𝒳, IsDeligneMumfordStack 𝒳, HasUnramifiedDiagonal 𝒳,
      HasUnramifiedInertia 𝒳,
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))),
        Subsingleton (stackLieAut 𝒳 k x)].TFAE := by
  have := ((satisfiesArtinStackAxiom_iff 𝒳).mp h𝒳.isAlgebraicStack.artinStackAxiom).2
  have := h𝒳.lfpDiagonal
  tfae_have 1 → 2 := fun h ↦ h.isDeligneMumfordStack
  tfae_have 2 → 3 := fun h ↦ hasUnramifiedDiagonal_of_isDeligneMumfordStack h
  tfae_have 3 → 1 := fun h ↦ artin_deligneMumford_of_hasUnramifiedDiagonal 𝒳 h𝒳
  tfae_have 3 ↔ 4 := (hasUnramifiedInertia_iff_hasUnramifiedDiagonal 𝒳).symm
  tfae_have 3 ↔ 5 := hasUnramifiedDiagonal_iff_forall_algClosed_subsingleton_stackLieAut 𝒳
  tfae_finish

/-- For an lfp algebraic stack `𝒳`, being an lfp Deligne–Mumford stack is equivalent to being a
Deligne–Mumford stack. -/
theorem isLfpDeligneMumfordStack_iff_isDeligneMumfordStack (𝒳 : SchPseudofunctor.{u})
    (h𝒳 : IsLfpAlgebraicStack 𝒳) :
    IsLfpDeligneMumfordStack 𝒳 ↔ IsDeligneMumfordStack 𝒳 :=
  (isDeligneMumfordStack_tfae 𝒳 h𝒳).out 1 2

/-- For an lfp algebraic stack `𝒳`, `IsDeligneMumfordStack 𝒳` holds iff
`HasUnramifiedDiagonal 𝒳`. -/
theorem isDeligneMumfordStack_iff_hasUnramifiedDiagonal (𝒳 : SchPseudofunctor.{u})
    (h𝒳 : IsLfpAlgebraicStack 𝒳) :
    IsDeligneMumfordStack 𝒳 ↔ HasUnramifiedDiagonal 𝒳 :=
  (isDeligneMumfordStack_tfae 𝒳 h𝒳).out 2 3

/-- For an lfp algebraic stack `𝒳`, `IsDeligneMumfordStack 𝒳` holds iff `HasUnramifiedInertia 𝒳`. -/
theorem isDeligneMumfordStack_iff_hasUnramifiedInertia (𝒳 : SchPseudofunctor.{u})
    (h𝒳 : IsLfpAlgebraicStack 𝒳) :
    IsDeligneMumfordStack 𝒳 ↔ HasUnramifiedInertia 𝒳 :=
  (isDeligneMumfordStack_tfae 𝒳 h𝒳).out 2 4

/-- For an lfp algebraic stack `𝒳`, `IsDeligneMumfordStack 𝒳` holds iff `stackLieAut 𝒳 k x` is
trivial for every algebraically closed field `k` and `k`-point `x`. -/
theorem isDeligneMumfordStack_iff_forall_algClosed_subsingleton_stackLieAut
    (𝒳 : SchPseudofunctor.{u}) (h𝒳 : IsLfpAlgebraicStack 𝒳) :
    IsDeligneMumfordStack 𝒳 ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))),
        Subsingleton (stackLieAut 𝒳 k x) :=
  (isDeligneMumfordStack_tfae 𝒳 h𝒳).out 2 5

/-! ### 2. Artin Representability to Deligne–Mumford Stack Corollaries -/

/-- Every stack with lfp diagonal satisfying Artin's representability axioms is an lfp algebraic
stack. -/
theorem isLfpAlgebraicStack_of_artin_axioms (𝒳 : SchPseudofunctor.{u})
    (hStack : SatisfiesArtinStackAxiom 𝒳) [hLfp : HasLfpDiagonal 𝒳]
    [IsLimitPreservingStack 𝒳] [HasStackRimSchlessinger 𝒳]
    [HasFiniteDimStackTangentSpaces 𝒳] [HasEffectiveFormalDeformations 𝒳]
    [HasOpenFormalSmoothness 𝒳] [HasSmallFieldIsoClasses 𝒳] :
    IsLfpAlgebraicStack 𝒳 := by
  obtain ⟨U, u, hlfp, hu⟩ := artin_representability_algebraicStack 𝒳 hStack
  exact ⟨⟨hStack, hLfp.algSpaceDiagonal, U, u, hu⟩, hLfp, U, u, hlfp, hu⟩

/-- Every stack with lfp unramified diagonal satisfying Artin's representability axioms is an lfp
Deligne–Mumford stack. -/
@[megatheorem_corollary]
theorem isLfpDeligneMumfordStack_of_artin_axioms_of_hasUnramifiedDiagonal
    (𝒳 : SchPseudofunctor.{u}) (hStack : SatisfiesArtinStackAxiom 𝒳) [HasLfpDiagonal 𝒳]
    [HasUnramifiedDiagonal 𝒳] [IsLimitPreservingStack 𝒳] [HasStackRimSchlessinger 𝒳]
    [HasFiniteDimStackTangentSpaces 𝒳] [HasEffectiveFormalDeformations 𝒳]
    [HasOpenFormalSmoothness 𝒳] [HasSmallFieldIsoClasses 𝒳] :
    IsLfpDeligneMumfordStack 𝒳 :=
  artin_deligneMumford_of_hasUnramifiedDiagonal 𝒳 (isLfpAlgebraicStack_of_artin_axioms 𝒳 hStack)

/-- Every stack with lfp unramified diagonal satisfying Artin's representability axioms is a
Deligne–Mumford stack. -/
@[megatheorem_corollary]
theorem isDeligneMumfordStack_of_artin_axioms_of_hasUnramifiedDiagonal
    (𝒳 : SchPseudofunctor.{u}) (hStack : SatisfiesArtinStackAxiom 𝒳) [HasLfpDiagonal 𝒳]
    [HasUnramifiedDiagonal 𝒳] [IsLimitPreservingStack 𝒳] [HasStackRimSchlessinger 𝒳]
    [HasFiniteDimStackTangentSpaces 𝒳] [HasEffectiveFormalDeformations 𝒳]
    [HasOpenFormalSmoothness 𝒳] [HasSmallFieldIsoClasses 𝒳] :
    IsDeligneMumfordStack 𝒳 :=
  (isLfpDeligneMumfordStack_of_artin_axioms_of_hasUnramifiedDiagonal 𝒳 hStack).isDeligneMumfordStack

/-- Every stack with lfp diagonal and unramified inertia satisfying Artin's representability axioms
is a Deligne–Mumford stack. -/
@[megatheorem_corollary]
theorem isDeligneMumfordStack_of_artin_axioms_of_hasUnramifiedInertia
    (𝒳 : SchPseudofunctor.{u}) (hStack : SatisfiesArtinStackAxiom 𝒳) [HasLfpDiagonal 𝒳]
    [hInert : HasUnramifiedInertia 𝒳] [IsLimitPreservingStack 𝒳] [HasStackRimSchlessinger 𝒳]
    [HasFiniteDimStackTangentSpaces 𝒳] [HasEffectiveFormalDeformations 𝒳]
    [HasOpenFormalSmoothness 𝒳] [HasSmallFieldIsoClasses 𝒳] :
    IsDeligneMumfordStack 𝒳 :=
  (isDeligneMumfordStack_iff_hasUnramifiedInertia 𝒳
    (isLfpAlgebraicStack_of_artin_axioms 𝒳 hStack)).mpr hInert

/-- Every stack with lfp diagonal and vanishing `stackLieAut` over all algebraically closed fields
satisfying Artin's representability axioms is a Deligne–Mumford stack. -/
@[megatheorem_corollary]
theorem isDeligneMumfordStack_of_artin_axioms_of_subsingleton_stackLieAut
    (𝒳 : SchPseudofunctor.{u}) (hStack : SatisfiesArtinStackAxiom 𝒳) [HasLfpDiagonal 𝒳]
    [IsLimitPreservingStack 𝒳] [HasStackRimSchlessinger 𝒳]
    [HasFiniteDimStackTangentSpaces 𝒳] [HasEffectiveFormalDeformations 𝒳]
    [HasOpenFormalSmoothness 𝒳] [HasSmallFieldIsoClasses 𝒳]
    (hLie : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))), Subsingleton (stackLieAut 𝒳 k x)) :
    IsDeligneMumfordStack 𝒳 :=
  (isDeligneMumfordStack_iff_forall_algClosed_subsingleton_stackLieAut 𝒳
    (isLfpAlgebraicStack_of_artin_axioms 𝒳 hStack)).mpr hLie

/-- For every limit-preserving fppf sheaf `F` whose discrete stack has lfp diagonal and satisfies
Artin's deformation and open formal smoothness axioms, `discreteSchPseudofunctor F` is an lfp
Deligne–Mumford stack. -/
@[megatheorem_corollary]
theorem isLfpDeligneMumfordStack_discrete_of_artin_axioms (F : SchemePresheaf.{u})
    (hSheaf : Presheaf.IsSheaf Scheme.fppfTopology F)
    [HasLfpDiagonal (discreteSchPseudofunctor F)] [Spaces.IsLimitPreservingPresheaf F]
    [HasStackRimSchlessinger (discreteSchPseudofunctor F)]
    [HasFiniteDimStackTangentSpaces (discreteSchPseudofunctor F)]
    [HasEffectiveFormalDeformations (discreteSchPseudofunctor F)]
    [HasOpenFormalSmoothness (discreteSchPseudofunctor F)] :
    IsLfpDeligneMumfordStack (discreteSchPseudofunctor F) := by
  have hStack : SatisfiesArtinStackAxiom (discreteSchPseudofunctor F) :=
    (isStackInGroupoids_discreteSchPseudofunctor_iff F Scheme.fppfTopology).mpr hSheaf
  have : IsLimitPreservingStack (discreteSchPseudofunctor F) :=
    (isLimitPreservingStack_discrete_iff F).mpr inferInstance
  have hLfpAS := isLfpAlgebraicStack_of_artin_axioms (discreteSchPseudofunctor F) hStack
  have hUnram : HasUnramifiedDiagonal (discreteSchPseudofunctor F) :=
    (hasUnramifiedDiagonal_iff_forall_algClosed_subsingleton_stackLieAut
      (discreteSchPseudofunctor F)).mpr fun k _ _ x ↦ subsingleton_stackLieAut_discrete F k x
  exact artin_deligneMumford_of_hasUnramifiedDiagonal (discreteSchPseudofunctor F) hLfpAS

/-! ### 3. Keel–Mori Corollaries via Separatedness, Affine Diagonal, and Zariski's Main Theorem -/

/-- Every separated algebraic stack with affine diagonal admits a separated coarse moduli algebraic
space. -/
@[megatheorem_corollary]
theorem keel_mori_separated_of_isSeparatedStack_of_hasAffineDiagonal (𝒳 : SchPseudofunctor.{u})
    (h𝒳 : IsAlgebraicStack 𝒳) [hSep : IsSeparatedStack 𝒳] [hAff : HasAffineDiagonal 𝒳] :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace 𝒳 φ ∧ IsSeparatedAlgSpace M :=
  have := (hasFiniteDiagonal_iff_isSeparatedStack_and_hasAffineDiagonal 𝒳).mpr ⟨hSep, hAff⟩
  keel_mori_separated_of_finite_diagonal 𝒳 h𝒳

/-- **Keel–Mori + Zariski's Main Theorem**: every separated algebraic stack with unramified diagonal
admits a separated coarse moduli algebraic space. -/
@[megatheorem_corollary]
theorem keel_mori_separated_of_isSeparatedStack_of_hasUnramifiedDiagonal (𝒳 : SchPseudofunctor.{u})
    (h𝒳 : IsAlgebraicStack 𝒳) [IsSeparatedStack 𝒳] [HasUnramifiedDiagonal 𝒳] :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace 𝒳 φ ∧ IsSeparatedAlgSpace M :=
  have := hasFiniteDiagonal_of_isSeparatedStack_of_hasUnramifiedDiagonal 𝒳
  keel_mori_separated_of_finite_diagonal 𝒳 h𝒳

/-- Every separated Deligne–Mumford stack with lfp diagonal admits a separated coarse moduli
algebraic space. -/
@[megatheorem_corollary]
theorem keel_mori_separated_of_isDeligneMumfordStack_of_hasLfpDiagonal_of_isSeparatedStack
    (𝒳 : SchPseudofunctor.{u}) (hDM : IsDeligneMumfordStack 𝒳) [HasLfpDiagonal 𝒳]
    [IsSeparatedStack 𝒳] :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace 𝒳 φ ∧ IsSeparatedAlgSpace M :=
  have := hasUnramifiedDiagonal_of_isDeligneMumfordStack hDM
  keel_mori_separated_of_isSeparatedStack_of_hasUnramifiedDiagonal 𝒳 hDM.toIsAlgebraicStack

/-- Every separated lfp Deligne–Mumford stack admits a separated coarse moduli algebraic space. -/
@[megatheorem_corollary]
theorem keel_mori_separated_of_isLfpDeligneMumfordStack_of_isSeparatedStack
    (𝒳 : SchPseudofunctor.{u}) (hDM : IsLfpDeligneMumfordStack 𝒳) [IsSeparatedStack 𝒳] :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace 𝒳 φ ∧ IsSeparatedAlgSpace M :=
  have := hDM.lfpDiagonal
  keel_mori_separated_of_isDeligneMumfordStack_of_hasLfpDiagonal_of_isSeparatedStack 𝒳
    hDM.isDeligneMumfordStack

/-- Every separated lfp algebraic stack with vanishing `stackLieAut` over all algebraically closed
fields is an lfp Deligne–Mumford stack and admits a separated coarse moduli algebraic space. -/
@[megatheorem_corollary]
theorem keel_mori_separated_of_isLfpAlgebraicStack_of_subsingleton_stackLieAut
    (𝒳 : SchPseudofunctor.{u}) (h𝒳 : IsLfpAlgebraicStack 𝒳) [IsSeparatedStack 𝒳]
    (hLie : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))), Subsingleton (stackLieAut 𝒳 k x)) :
    IsLfpDeligneMumfordStack 𝒳 ∧
      ∃ (M : SchemePresheaf.{u})
        (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}),
        IsCoarseModuliAlgSpace 𝒳 φ ∧ IsSeparatedAlgSpace M := by
  have hDM : IsLfpDeligneMumfordStack 𝒳 := ((isDeligneMumfordStack_tfae 𝒳 h𝒳).out 1 5).mpr hLie
  exact ⟨hDM, keel_mori_separated_of_isLfpDeligneMumfordStack_of_isSeparatedStack 𝒳 hDM⟩

/-- **Artin representability + Keel–Mori (affine diagonal)**: every separated stack with affine
diagonal satisfying Artin's representability axioms admits a separated coarse moduli algebraic
space. -/
@[megatheorem_corollary]
theorem keel_mori_separated_of_artin_axioms_of_isSeparatedStack_of_hasAffineDiagonal
    (𝒳 : SchPseudofunctor.{u}) (hStack : SatisfiesArtinStackAxiom 𝒳)
    [IsSeparatedStack 𝒳] [HasAffineDiagonal 𝒳]
    [IsLimitPreservingStack 𝒳] [HasStackRimSchlessinger 𝒳]
    [HasFiniteDimStackTangentSpaces 𝒳] [HasEffectiveFormalDeformations 𝒳]
    [HasOpenFormalSmoothness 𝒳] [HasSmallFieldIsoClasses 𝒳] :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace 𝒳 φ ∧ IsSeparatedAlgSpace M :=
  keel_mori_separated_of_isSeparatedStack_of_hasAffineDiagonal 𝒳
    (isAlgebraicStack_of_artin_axioms 𝒳 hStack)

/-- **Artin representability + ZMT + Keel–Mori**: every separated stack with lfp diagonal and
vanishing `stackLieAut` over all algebraically closed fields satisfying Artin's axioms is an lfp
Deligne–Mumford stack admitting a separated coarse moduli algebraic space. -/
@[megatheorem_corollary]
theorem keel_mori_separated_of_artin_axioms_of_subsingleton_stackLieAut
    (𝒳 : SchPseudofunctor.{u}) (hStack : SatisfiesArtinStackAxiom 𝒳)
    [HasLfpDiagonal 𝒳] [IsSeparatedStack 𝒳]
    [IsLimitPreservingStack 𝒳] [HasStackRimSchlessinger 𝒳]
    [HasFiniteDimStackTangentSpaces 𝒳] [HasEffectiveFormalDeformations 𝒳]
    [HasOpenFormalSmoothness 𝒳] [HasSmallFieldIsoClasses 𝒳]
    (hLie : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))), Subsingleton (stackLieAut 𝒳 k x)) :
    IsLfpDeligneMumfordStack 𝒳 ∧
      ∃ (M : SchemePresheaf.{u})
        (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}),
        IsCoarseModuliAlgSpace 𝒳 φ ∧ IsSeparatedAlgSpace M :=
  keel_mori_separated_of_isLfpAlgebraicStack_of_subsingleton_stackLieAut 𝒳
    (isLfpAlgebraicStack_of_artin_axioms 𝒳 hStack) hLie

/-! ### 4. Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

/-- **Base case (under standard Lean axioms) 1**: every algebraic space `F` with an étale atlas `a :
yoneda.obj U ⟶ F`
from a scheme `U` locally of finite presentation over `⊤` defines an lfp algebraic stack with
unramified diagonal that is already an lfp Deligne–Mumford stack under standard Lean axioms. -/
theorem isLfpDeligneMumfordStack_discrete_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F) {U : Scheme.{u}} (a : yoneda.obj U ⟶ F)
    (ha : Spaces.EtaleAtlas a) [LocallyOfFinitePresentation (terminal.from U)] :
    IsLfpAlgebraicStack (discreteSchPseudofunctor F) ∧
      HasUnramifiedDiagonal (discreteSchPseudofunctor F) ∧
      IsLfpDeligneMumfordStack (discreteSchPseudofunctor F) := by
  have hDM : IsLfpDeligneMumfordStack (discreteSchPseudofunctor F) :=
    ⟨isDeligneMumfordStack_discrete_of_isAlgebraicSpace hF,
      hasLfpDiagonal_discrete_of_isAlgebraicSpace hF ⟨U, a, ha, inferInstance⟩,
      U, ULift.up (Discrete.mk (yonedaEquiv a)), inferInstance,
        stackEtaleAtlas_discrete_of_etaleAtlas ha⟩
  exact ⟨hDM.toIsLfpAlgebraicStack, hasUnramifiedDiagonal_discrete_of_isAlgebraicSpace hF, hDM⟩

/-- **Base case (under standard Lean axioms) 2**: every scheme `X` locally of finite presentation
over `⊤` defines an
lfp algebraic stack with unramified diagonal that is already an lfp Deligne–Mumford stack under
standard Lean axioms
. -/
theorem isLfpDeligneMumfordStack_discrete_yoneda (X : Scheme.{u})
    [LocallyOfFinitePresentation (terminal.from X)] :
    IsLfpAlgebraicStack (discreteSchPseudofunctor (yoneda.obj X)) ∧
      HasUnramifiedDiagonal (discreteSchPseudofunctor (yoneda.obj X)) ∧
      IsLfpDeligneMumfordStack (discreteSchPseudofunctor (yoneda.obj X)) :=
  isLfpDeligneMumfordStack_discrete_of_isAlgebraicSpace (Spaces.IsAlgebraicSpace.yoneda_obj X)
    (𝟙 _) (Spaces.EtaleAtlas.of_isIso _)

/-- **Concrete base case under standard Lean axioms (`𝔸¹_ℤ`)**: the affine line `Spec ((ULift.{u}
ℤ)[X])` satisfies
all hypotheses and the conclusion of `artin_deligneMumford_of_hasUnramifiedDiagonal` in Lean with
standard axioms
. -/
theorem isLfpDeligneMumfordStack_discrete_spec_polyULiftZ :
    let X : Scheme.{u} := Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))
    IsLfpAlgebraicStack (discreteSchPseudofunctor (yoneda.obj X)) ∧
      HasUnramifiedDiagonal (discreteSchPseudofunctor (yoneda.obj X)) ∧
      IsLfpDeligneMumfordStack (discreteSchPseudofunctor (yoneda.obj X)) := by
  intro X
  let f : X ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (Polynomial (ULift.{u} ℤ))))
  have hf : LocallyOfFinitePresentation f :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let e := (terminalIsoIsTerminal specULiftZIsTerminal).symm
  have : LocallyOfFinitePresentation (terminal.from X) := by
    rw [terminal.hom_ext (terminal.from X) (f ≫ e.hom)]
    exact MorphismProperty.comp_mem _ f e.hom hf inferInstance
  exact isLfpDeligneMumfordStack_discrete_yoneda X

/-- **Sharpness (under standard Lean axioms) counterexample 1 (unramified diagonal is essential)**:
`B𝔾_m`
(`invertibleSheafStack`) fails `HasUnramifiedDiagonal` and is neither a Deligne–Mumford stack nor
an lfp Deligne–Mumford stack. -/
theorem not_hasUnramifiedDiagonal_and_not_isDeligneMumfordStack_invertibleSheafStack :
    ¬ HasUnramifiedDiagonal invertibleSheafStack.{u} ∧
      ¬ IsDeligneMumfordStack invertibleSheafStack.{u} ∧
      ¬ IsLfpDeligneMumfordStack invertibleSheafStack.{u} :=
  ⟨not_hasUnramifiedDiagonal_invertibleSheafStack,
    not_isDeligneMumfordStack_invertibleSheafStack,
    fun h ↦ not_isDeligneMumfordStack_invertibleSheafStack h.isDeligneMumfordStack⟩

/-- **Sharpness (under standard Lean axioms) counterexample 2 (lfp atlas hypothesis is essential)**:
`discreteSchPseudofunctor (yoneda.obj (Spec ℚ))` is a Deligne–Mumford stack with unramified
diagonal, yet fails `IsLfpAlgebraicStack` and `IsLfpDeligneMumfordStack` over `Spec ℤ`. -/
theorem not_isLfpAlgebraicStack_discrete_spec_rat :
    let 𝒳 := discreteSchPseudofunctor (yoneda.obj (Spec (CommRingCat.of ℚ)))
    IsDeligneMumfordStack 𝒳 ∧ HasUnramifiedDiagonal 𝒳 ∧
      ¬ IsLfpAlgebraicStack 𝒳 ∧ ¬ IsLfpDeligneMumfordStack 𝒳 := by
  intro 𝒳
  have hDM : IsDeligneMumfordStack 𝒳 :=
    isDeligneMumfordStack_discrete_yoneda (Spec (CommRingCat.of ℚ))
  have hUnram : HasUnramifiedDiagonal 𝒳 :=
    hasUnramifiedDiagonal_discrete_of_isAlgebraicSpace
      (Spaces.IsAlgebraicSpace.yoneda_obj (Spec (CommRingCat.of ℚ)))
  have hNoLfp : ¬ IsLfpAlgebraicStack 𝒳 := fun h ↦
    not_exists_lfp_stackSmoothAtlas_discrete_spec_rat.2.2.2 h.exists_lfp_smoothAtlas
  exact ⟨hDM, hUnram, hNoLfp, fun h ↦ hNoLfp h.toIsLfpAlgebraicStack⟩

end TauCeti.AlgebraicGeometry
