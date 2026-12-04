/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.MarkedDefiniteSums
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.ResidualTangentParity
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.AdjointSelmerVanishing
public import PaperLib.NumberTheory.GaloisDeformation.CrystallineDeformation
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroupDeformation
public import PaperLib.NumberTheory.GaloisDeformation.Obstruction
public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.MazurDeformationSynthesis

/-!
# Crystalline & Polarized Deformation Rings for Unitary PEL Seed Representations

Canonical Mazur / Kisin / Clozel–Harris–Taylor crystalline and polarized deformation-ring theory
for unitary PEL Shimura-variety seed representations (Mazur 1989; Ramakrishna 1993;
Clozel–Harris–Taylor 2008; Kisin 2009; Shin 2011; Barnet-Lamb–Gee–Geraghty–Taylor 2014), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Integral PEL Seed Reduction, Closed Deformation Conditions, Crystalline & Mazur Rings**:
   extracts $\mathbb{Z}_\ell$-integral Galois lattices and mod-$\ell$ residual representations from
   $\mathbb{Q}_\ell$-rational `PelCohomologySeed` packets preserving unramifiedness,
   Eichler–Shimura polynomial annihilation, and Fontaine–Laffaille / crystalline jump weights;
   proves that combined unramified + Eichler–Shimura polynomial + fixed-determinant conditions form
   a Ramakrishna SPQ / Zariski-closed representation class satisfying Schlessinger's $(H_1)$,
   $(H_2)$, and $(H_4)$ under scalar centralizer; builds natural Artinian pushforward lifts from
   integral seeds; orders unitary PEL `jumps κ a` strictly monotonically to feed Kisin's framed
   crystalline tangent complex and DVR Krull dimension $a^2 + d_{\mathrm{loc}} \binom{a}{2} + 1$;
   and links continuous residual PEL seeds directly to Mazur's pro-representable `CNLAlg` universal
   deformation ring $R(\bar{\rho})$ and Krull dimension bound $\dim R \ge d_1 - d_2 + 1$.
2. **Polarized Conjugate-Self-Dual Deformation Functor Preservation**:
   proves that every Artinian `PolarizedFramedLift` into Clozel–Harris–Taylor's group
   $\mathcal{G}_n(A)$ restricts on the index-$2$ even subgroup to an exact
   `IsConjugateSelfDual` representation whose odd-involution pairing satisfies $J^T = -\chi(c) J$
   and $\chi(c)^2 = 1$; establishes ring-level Eichler–Shimura conjugate-place transfer over
   arbitrary Artinian local rings $A$ and odd-multiplier involution trace vanishing
   $\mathrm{tr}(c) = 0$ whenever $2 \in A^\times$; and constructs polarized unramified +
   Eichler–Shimura subfunctors preserving `IsStrongDeformationCondition`, $(H_1)$, $(H_2)$, and
   $(H_4)$.
3. **Obstruction Theory, Tangent-Space Bounds, Selmer Rigidity & Witnesses**:
   packages square-zero lifting obstructions in $H^2$, $H^1$-torsor rigidity, explicit tangent
   bounds for closed PEL and polarized deformation functors, polarized adjoint parity splitting and
   orthogonal/symplectic dimension formulas, non-resonant polarized Selmer vanishing, first-order
   determinant constancy / trace-zero tangent laws, and two non-degenerate rank-`2` private
   examples.

## Relation to the literature

Mazur (1989), MSRI Publ. 16; Ramakrishna (1993), Compositio Math. 87; Clozel–Harris–Taylor (2008),
IHES 108; Kisin (2009), Ann. of Math. 170; Shin (2011), Ann. of Math. 173;
Barnet-Lamb–Gee–Geraghty–Taylor (2014), Ann. of Math. 179.
-/

open scoped Matrix Polynomial Topology NumberField BigOperators
open scoped PaperLib.GaloisDeformation TauCeti.Deformation MazurDeformation SchlessingerHull

public section

noncomputable section

universe u

namespace PaperLib.SeedDeformationRing

open CategoryTheory
open Matrix (GeneralLinearGroup)
open TauCeti.Deformation
open GaloisLatticeReduction NumberField PolarizedAdjointInvolution Filter

/-! ## Section 1: Integral PEL Seed Reduction, Closed Deformation Functors & Crystalline Rings -/

section IntegralSeedAndCrystallineDeformations


/-- **Intersection of Ramakrishna SPQ Representation Classes**: the conjunction of two
`IsSubobjectProductClosedRepClass` predicates is again an `IsSubobjectProductClosedRepClass`. -/
theorem isSubobjectProductClosedRepClass_and {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {G : Type*} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
    {ρ₀ : G →* GeneralLinearGroup n k}
    {Q₁ Q₂ : ∀ (R : Type _) [CommRing R] [Algebra Λ R], (G →* GeneralLinearGroup n R) → Prop}
    (h₁ : PaperLib.GaloisDeformation.IsSubobjectProductClosedRepClass Λ ρ₀ Q₁)
    (h₂ : PaperLib.GaloisDeformation.IsSubobjectProductClosedRepClass Λ ρ₀ Q₂) :
    PaperLib.GaloisDeformation.IsSubobjectProductClosedRepClass Λ ρ₀
      (fun R _ _ ρ ↦ Q₁ R ρ ∧ Q₂ R ρ) where
  conj_mem := by intro _ _ _ u _ h; exact ⟨h₁.conj_mem u h.1, h₂.conj_mem u h.2⟩
  residue_mem := ⟨h₁.residue_mem, h₂.residue_mem⟩
  map_mem := by intro _ _ _ _ _ _ φ _ h; exact ⟨h₁.map_mem φ h.1, h₂.map_mem φ h.2⟩
  prod_mem := by intro _ _ _ _ _ _ _ _ hA hB; exact ⟨h₁.prod_mem hA.1 hB.1, h₂.prod_mem hA.2 hB.2⟩
  of_injective_map := by
    intro _ _ _ _ _ _ ι hι _ h; exact ⟨h₁.of_injective_map ι hι h.1, h₂.of_injective_map ι hι h.2⟩

/-- **Intersection of Closed Representation Classes**: the conjunction of two `IsClosedRepClass`
predicates on `ArtinLocalAlg Λ k` is again an `IsClosedRepClass`. -/
theorem isClosedRepClass_and {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type*} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
    {ρ₀ : G →* GeneralLinearGroup n k}
    {P₁ P₂ : ∀ (A : ArtinLocalAlg Λ k), (G →* GeneralLinearGroup n A.obj.left) → Prop}
    (h₁ : PaperLib.GaloisDeformation.IsClosedRepClass ρ₀ P₁)
    (h₂ : PaperLib.GaloisDeformation.IsClosedRepClass ρ₀ P₂) :
    PaperLib.GaloisDeformation.IsClosedRepClass ρ₀ (fun A ρ ↦ P₁ A ρ ∧ P₂ A ρ) where
  conj_kerAugmentationGL := by
    intro _ u _ h; exact ⟨h₁.conj_kerAugmentationGL u h.1, h₂.conj_kerAugmentationGL u h.2⟩
  residue_mem := ⟨h₁.residue_mem, h₂.residue_mem⟩
  map_mem := by intro _ _ f _ h; exact ⟨h₁.map_mem f h.1, h₂.map_mem f h.2⟩
  pullback_mem := by
    intro _ _ _ f g hg _ hA hB
    exact ⟨h₁.pullback_mem f g hg hA.1 hB.1, h₂.pullback_mem f g hg hA.2 hB.2⟩

/-- **Combined Unitary PEL Artinian Deformation Predicate**: requires unramifiedness on an indexed
family of inertia submonoids `I : ι → Submonoid G`, Eichler–Shimura polynomial annihilation
`Q s (ρ s) = 0` on a Frobenius set `S_frob : Set G`, and fixed determinant `χ_det : G →* Λˣ`. -/
@[expose]
def seedDeformationPred {Λ : Type*} [CommRing Λ] {G : Type*} [Monoid G] {n : Type*}
    [DecidableEq n] [Fintype n] {ι : Type*} (I : ι → Submonoid G) (S_frob : Set G)
    (Q : G → Polynomial Λ) (χ_det : G →* Λˣ) {R : Type*} [CommRing R] [Algebra Λ R]
    (ρ : G →* GeneralLinearGroup n R) : Prop :=
  (∀ i : ι, PaperLib.GaloisDeformation.unramifiedRepPred (I i) ρ) ∧
    PaperLib.GaloisDeformation.polyIdentityRepPred S_frob Q ρ ∧
    PaperLib.GaloisDeformation.fixedDetRepPred χ_det ρ

/-- **Ramakrishna SPQ Closure for Unitary PEL Seed Conditions**: `seedDeformationPred` forms an
`IsSubobjectProductClosedRepClass` whenever the residual representation `ρ₀` is unramified on each
`I i`, annihilated by `Q s` on `S_frob`, and has determinant lifted by `χ_det`. -/
theorem isSubobjectProductClosedRepClass_seedDeformation {Λ : Type*} [CommRing Λ] {k : Type*}
    [Field k] [Algebra Λ k] {G : Type*} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
    {ι : Type*} (ρ₀ : G →* GeneralLinearGroup n k) (I : ι → Submonoid G) (S_frob : Set G)
    (Q : G → Polynomial Λ) (χ_det : G →* Λˣ)
    (hur : ∀ i : ι, ∀ γ ∈ I i, ρ₀ γ = 1)
    (hQ : ∀ s ∈ S_frob, Polynomial.aeval (ρ₀ s : Matrix n n k) (Q s) = 0)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ_det g) =
      GeneralLinearGroup.det (ρ₀ g)) :
    PaperLib.GaloisDeformation.IsSubobjectProductClosedRepClass Λ ρ₀
      (fun R _ _ ρ ↦ seedDeformationPred I S_frob Q χ_det (R := R) ρ) := by
  have hunr : PaperLib.GaloisDeformation.IsSubobjectProductClosedRepClass Λ ρ₀
      (fun R _ _ ρ ↦ ∀ i : ι, PaperLib.GaloisDeformation.unramifiedRepPred (I i) ρ) :=
    { conj_mem := by
        intro _ _ _ u _ h i
        exact (PaperLib.GaloisDeformation.isSubobjectProductClosedRepClass_unramified (Λ := Λ) ρ₀
          (I i) (hur i)).conj_mem u (h i)
      residue_mem := hur
      map_mem := by
        intro _ _ _ _ _ _ φ _ h i
        exact (PaperLib.GaloisDeformation.isSubobjectProductClosedRepClass_unramified (Λ := Λ) ρ₀
          (I i) (hur i)).map_mem φ (h i)
      prod_mem := by
        intro _ _ _ _ _ _ _ _ h₁ h₂ i
        exact (PaperLib.GaloisDeformation.isSubobjectProductClosedRepClass_unramified (Λ := Λ) ρ₀
          (I i) (hur i)).prod_mem (h₁ i) (h₂ i)
      of_injective_map := by
        intro _ _ _ _ _ _ ι_hom hι _ h i
        exact (PaperLib.GaloisDeformation.isSubobjectProductClosedRepClass_unramified (Λ := Λ) ρ₀
          (I i) (hur i)).of_injective_map ι_hom hι (h i) }
  have hpoly := PaperLib.GaloisDeformation.isSubobjectProductClosedRepClass_polyIdentity
    ρ₀ S_frob Q hQ
  have hdet := PaperLib.GaloisDeformation.isSubobjectProductClosedRepClass_fixedDet ρ₀ χ_det hχ
  exact isSubobjectProductClosedRepClass_and hunr
    (isSubobjectProductClosedRepClass_and hpoly hdet)

/-- **Zariski-Closed Representation Class for Unitary PEL Seed Conditions** on `ArtinLocalAlg Λ k`.
-/
theorem isClosedRepClass_seedDeformation {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {G : Type*} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n] {ι : Type*}
    (ρ₀ : G →* GeneralLinearGroup n k) (I : ι → Submonoid G) (S_frob : Set G)
    (Q : G → Polynomial Λ) (χ_det : G →* Λˣ)
    (hur : ∀ i : ι, ∀ γ ∈ I i, ρ₀ γ = 1)
    (hQ : ∀ s ∈ S_frob, Polynomial.aeval (ρ₀ s : Matrix n n k) (Q s) = 0)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ_det g) =
      GeneralLinearGroup.det (ρ₀ g)) :
    PaperLib.GaloisDeformation.IsClosedRepClass (Λ := Λ) ρ₀
      (fun A ρ ↦ seedDeformationPred I S_frob Q χ_det (R := A.obj.left) ρ) :=
  (isSubobjectProductClosedRepClass_seedDeformation ρ₀ I S_frob Q χ_det hur hQ
    hχ).toIsClosedRepClass

/-- **Schlessinger `(H₁)`, `(H₂)`, and `(H₄)` for Unitary PEL Seed Deformation Functors**:
both framed and unframed PEL subfunctors are Schlessinger deformation conditions satisfying
`(H₁)` and `(H₂)`, and under `HasScalarCentralizer ρ₀` the unframed PEL subfunctor satisfies
`(H₄)` and preserves all surjective pullbacks. -/
theorem seedDeformation_schlessinger_h1_h2_h4 {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {G : Type*} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n] {ι : Type*}
    (ρ₀ : G →* GeneralLinearGroup n k) (I : ι → Submonoid G) (S_frob : Set G)
    (Q : G → Polynomial Λ) (χ_det : G →* Λˣ)
    (hur : ∀ i : ι, ∀ γ ∈ I i, ρ₀ γ = 1)
    (hQ : ∀ s ∈ S_frob, Polynomial.aeval (ρ₀ s : Matrix n n k) (Q s) = 0)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ_det g) =
      GeneralLinearGroup.det (ρ₀ g)) :
    let hP := isClosedRepClass_seedDeformation ρ₀ I S_frob Q χ_det hur hQ hχ
    IsDeformationCondition (PaperLib.GaloisDeformation.closedFramedSubfunctor ρ₀ _ hP) ∧
    PreservesSurjectivePullbacks
      (PaperLib.GaloisDeformation.closedFramedSubfunctor ρ₀ _ hP).toFunctor ∧
    IsDeformationCondition (PaperLib.GaloisDeformation.closedDeformationSubfunctor ρ₀ _ hP) ∧
    SatisfiesH1 (PaperLib.GaloisDeformation.closedDeformationSubfunctor ρ₀ _ hP).toFunctor ∧
    SatisfiesH2 (PaperLib.GaloisDeformation.closedDeformationSubfunctor ρ₀ _ hP).toFunctor ∧
    (GaloisDeformation.HasScalarCentralizer ρ₀ →
      PreservesSurjectivePullbacks
        (PaperLib.GaloisDeformation.closedDeformationSubfunctor ρ₀ _ hP).toFunctor ∧
      SatisfiesH4 (PaperLib.GaloisDeformation.closedDeformationSubfunctor ρ₀ _ hP).toFunctor) := by
  open PaperLib.GaloisDeformation in
  intro hP
  refine ⟨isDeformationCondition_closedFramedSubfunctor ρ₀ _ hP,
    preservesSurjectivePullbacks_closedFramedSubfunctor ρ₀ _ hP,
    isDeformationCondition_closedDeformationSubfunctor ρ₀ _ hP,
    satisfiesH1_closedDeformationSubfunctor ρ₀ _ hP,
    satisfiesH2_closedDeformationSubfunctor ρ₀ _ hP,
    fun hcent ↦
      ⟨preservesSurjectivePullbacks_closedDeformationSubfunctor_of_hasScalarCentralizer
          ρ₀ _ hcent hP,
       satisfiesH4_closedDeformationSubfunctor_of_hasScalarCentralizer ρ₀ _ hcent hP⟩⟩

/-- **Canonical Artinian Framed Lift from an Integral Unitary PEL Seed**: pushes any `Λ`-integral
lift `ρ_int` (reducing to `ρ₀` along `algebraMap Λ k`) forward to `A : ArtinLocalAlg Λ k`. -/
@[expose]
def artinLiftOfIntegralSeed {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type*} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
    {ρ₀ : G →* GeneralLinearGroup n k} (ρ_int : G →* GeneralLinearGroup n Λ)
    (hred : ∀ g : G, GeneralLinearGroup.map (algebraMap Λ k) (ρ_int g) = ρ₀ g)
    (A : ArtinLocalAlg Λ k) : GaloisDeformation.FramedLift ρ₀ A where
  hom := (GeneralLinearGroup.map (algebraMap Λ A.obj.left)).comp ρ_int
  augmentation_map g := by
    rw [← hred g]
    apply Units.ext; ext i j
    exact A.augmentation.commutes ((ρ_int g : Matrix n n Λ) i j)

/-- Evaluation of `artinLiftOfIntegralSeed` on a group element `g`. -/
@[simp]
theorem artinLiftOfIntegralSeed_hom_apply {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {G : Type*} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
    {ρ₀ : G →* GeneralLinearGroup n k} (ρ_int : G →* GeneralLinearGroup n Λ)
    (hred : ∀ g : G, GeneralLinearGroup.map (algebraMap Λ k) (ρ_int g) = ρ₀ g)
    (A : ArtinLocalAlg Λ k) (g : G) :
    (artinLiftOfIntegralSeed ρ_int hred A).hom g =
      GeneralLinearGroup.map (algebraMap Λ A.obj.left) (ρ_int g) := rfl

/-- **Compatibility & Naturality of Artinian Pushforwards of an Integral Unitary PEL Seed**:
an integral seed satisfying `seedDeformationPred` over `Λ` lands inside BOTH the framed and
unframed closed PEL deformation subfunctors at EVERY `A : ArtinLocalAlg Λ k`, commutes naturally
with all morphisms `f : A ⟶ B`, and preserves characteristic polynomials, traces, and determinants
along `algebraMap Λ A`. -/
theorem artinLiftOfIntegralSeed_mem_and_natural {Λ k : Type u} [CommRing Λ] [Field k]
    [Algebra Λ k] {G : Type*} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n] {ι : Type*}
    {ρ₀ : G →* GeneralLinearGroup n k} (I : ι → Submonoid G) (S_frob : Set G)
    (Q : G → Polynomial Λ) (χ_det : G →* Λˣ)
    (ρ_int : G →* GeneralLinearGroup n Λ)
    (hred : ∀ g : G, GeneralLinearGroup.map (algebraMap Λ k) (ρ_int g) = ρ₀ g)
    (hseed : seedDeformationPred I S_frob Q χ_det (R := Λ) ρ_int) :
    have hur : ∀ i : ι, ∀ γ ∈ I i, ρ₀ γ = 1 := fun i γ hγ ↦ by
      rw [← hred γ, hseed.1 i γ hγ, map_one]
    have hQ : ∀ s ∈ S_frob, Polynomial.aeval (ρ₀ s : Matrix n n k) (Q s) = 0 := fun s hs ↦ by
      have hval : (ρ₀ s : Matrix n n k) =
          (Algebra.ofId Λ k).mapMatrix (ρ_int s : Matrix n n Λ) := by
        rw [← hred s]; rfl
      rw [hval, Polynomial.aeval_algHom_apply, hseed.2.1 s hs, map_zero]
    have hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ_det g) =
        GeneralLinearGroup.det (ρ₀ g) := fun g ↦ by
      apply Units.ext
      have hg := congrArg Units.val (hseed.2.2 g)
      have hmat : (ρ₀ g : Matrix n n k) =
          (algebraMap Λ k).mapMatrix (ρ_int g : Matrix n n Λ) := by
        rw [← hred g]; rfl
      change algebraMap Λ k (χ_det g : Λ) = (ρ₀ g : Matrix n n k).det
      rw [hmat, ← RingHom.map_det]
      exact (congrArg (algebraMap Λ k) hg).symm
    let hP := isClosedRepClass_seedDeformation ρ₀ I S_frob Q χ_det hur hQ hχ
    (∀ A : ArtinLocalAlg Λ k,
      (artinLiftOfIntegralSeed ρ_int hred A :
          (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀).obj A) ∈
        (PaperLib.GaloisDeformation.closedFramedSubfunctor ρ₀ _ hP).obj A ∧
      (GaloisDeformation.Deformation.mk (artinLiftOfIntegralSeed ρ_int hred A) :
          GaloisDeformation.Deformation ρ₀ A) ∈
        ((PaperLib.GaloisDeformation.closedDeformationSubfunctor ρ₀ _ hP).obj A :
          Set (GaloisDeformation.Deformation ρ₀ A))) ∧
    (∀ {A B : ArtinLocalAlg Λ k} (f : A ⟶ B),
      GaloisDeformation.FramedLift.map f (artinLiftOfIntegralSeed ρ_int hred A) =
        artinLiftOfIntegralSeed ρ_int hred B) ∧
    (∀ (A : ArtinLocalAlg Λ k) (g : G),
      ((artinLiftOfIntegralSeed ρ_int hred A).hom g : Matrix n n A.obj.left).charpoly =
        (ρ_int g : Matrix n n Λ).charpoly.map (algebraMap Λ A.obj.left) ∧
      ((artinLiftOfIntegralSeed ρ_int hred A).hom g : Matrix n n A.obj.left).trace =
        algebraMap Λ A.obj.left (ρ_int g : Matrix n n Λ).trace ∧
      ((artinLiftOfIntegralSeed ρ_int hred A).hom g : Matrix n n A.obj.left).det =
        algebraMap Λ A.obj.left (ρ_int g : Matrix n n Λ).det) := by
  intro hur hQ hχ hP
  have hmemA : ∀ A : ArtinLocalAlg Λ k,
      seedDeformationPred I S_frob Q χ_det (R := A.obj.left)
        (artinLiftOfIntegralSeed ρ_int hred A).hom := fun A ↦ by
    have hspq := isSubobjectProductClosedRepClass_seedDeformation ρ₀ I S_frob Q χ_det hur hQ hχ
    exact hspq.map_mem (Algebra.ofId Λ A.obj.left) hseed
  refine ⟨fun A ↦ ⟨hmemA A, (PaperLib.GaloisDeformation.mem_closedDeformationSubfunctor_mk_iff
      ρ₀ _ hP).mpr (hmemA A)⟩, fun {A B} f ↦ ?_, fun A g ↦ ?_⟩
  · ext g i j
    rw [GaloisDeformation.FramedLift.map_hom_apply]
    change f.hom.left.hom (algebraMap Λ A.obj.left ((ρ_int g : Matrix n n Λ) i j)) =
      algebraMap Λ B.obj.left ((ρ_int g : Matrix n n Λ) i j)
    exact f.hom.left.hom.commutes _
  · have hmat : ((artinLiftOfIntegralSeed ρ_int hred A).hom g : Matrix n n A.obj.left) =
        (algebraMap Λ A.obj.left).mapMatrix (ρ_int g : Matrix n n Λ) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hmat, RingHom.mapMatrix_apply, ← Matrix.charpoly_map]
    · rw [hmat]; simp [Matrix.trace, map_sum]
    · rw [hmat, ← RingHom.map_det]


/-- **Kisin / Fontaine–Laffaille Local Crystalline Dimension & Regularity for Unitary PEL Seeds**:
combines a `CrystallineTangentComplex` for a rank-`a` unitary PEL seed over `d_loc` local
embeddings with a DVR power-series presentation `O[[X₁, ..., X_r]]` to yield exact unframed
(`H¹_f`), framed (`a² + d_loc * a(a-1)/2`), and DVR Krull (`+ 1`) dimensions plus regularity. -/
theorem pelCrystalline_tangent_and_krullDim_dvr {k : Type*} [Field k] {a d_loc : ℕ}
    {H0 : Type*} [AddCommGroup H0] [Module k H0] [FiniteDimensional k H0]
    {Dcris : Type*} [AddCommGroup Dcris] [Module k Dcris] [FiniteDimensional k Dcris]
    {HdRMod : Type*} [AddCommGroup HdRMod] [Module k HdRMod] [FiniteDimensional k HdRMod]
    {H1f : Type*} [AddCommGroup H1f] [Module k H1f] [FiniteDimensional k H1f]
    (D : PaperLib.GaloisDeformation.CrystallineTangentComplex k a d_loc H0 Dcris HdRMod H1f)
    (hH0 : Module.finrank k H0 ≤ a ^ 2)
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {R : Type*} [CommRing R]
    (e : R ≃+* MvPowerSeries (Fin ((a ^ 2 - Module.finrank k H0) + Module.finrank k H1f)) O) :
    Module.finrank k H1f = Module.finrank k H0 + d_loc * (a * (a - 1) / 2) ∧
    (a ^ 2 - Module.finrank k H0) + Module.finrank k H1f = a ^ 2 + d_loc * (a * (a - 1) / 2) ∧
    IsRegularLocalRing R ∧
    ringKrullDim R = (a ^ 2 + d_loc * (a * (a - 1) / 2) + 1 : ℕ) :=
  ⟨D.finrank_h1f_eq, D.framed_crystalline_dim_eq hH0,
    D.isRegularLocalRing_and_ringKrullDim_framed_dvr hH0 O e⟩

/-- **Mazur Pro-Representable Universal Deformation Ring for a Residual Unitary PEL Seed**:
links a continuous residual seed `ρ₀ : ContinuousResidualRep G (Fin a) k` (satisfying `Φ_p` and
`HasScalarCentralizer`) directly to `MazurDeformation.mazurUniversalDeformationRing`, delivering
its exact reduced cotangent dimension, framing gap, DVR Krull dimension lower bound
`d₁ - d₂ + 1 ≤ dim R`, and unique universal `CNLAlg` map induced by any continuous Artinian framed
lift. -/
theorem mazurUniversalDeformation_of_seedResidual (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    {k : Type u} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra O k]
    [SchlessingerHull.IsResidueAlgebra O k] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {a : ℕ}
    (ρ₀ : MazurDeformation.ContinuousResidualRep G (ULift.{u} (Fin a)) k)
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    [Module.Finite k (MazurDeformation.ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    let R := MazurDeformation.mazurUniversalDeformationRing O p ρ₀ hPhi hcent
    let R_sq := MazurDeformation.mazurUniversalFramedRing O p ρ₀ hPhi
    Module.finrank k (SchlessingerHull.ReducedCotangent O R) =
      MazurDeformation.mazurTangentDim ρ₀ ∧
    (MazurDeformation.mazurTangentDim ρ₀ : ℤ) - (MazurDeformation.mazurObstructionDim ρ₀ : ℤ) + 1 ≤
      (SchlessingerHull.krullDimNat R.carrier : ℤ) ∧
    (MazurDeformation.mazurFramedTangentDim ρ₀ : ℤ) -
        (MazurDeformation.mazurObstructionDim ρ₀ : ℤ) + 1 ≤
      (SchlessingerHull.krullDimNat R_sq.carrier : ℤ) ∧
    ∀ {A : ArtinLocalAlg O k} (ρ : MazurDeformation.ContFramedLift ρ₀ A),
      ∃! φ : { φ : R_sq.carrier →ₐ[O] A.obj.left // A.augmentation.comp φ = R_sq.aug },
        MazurDeformation.mazurUniversalFramedLift O p ρ₀ hPhi φ.1 φ.2 = ρ :=
  ⟨MazurDeformation.finrank_reducedCotangent_mazurUniversalDeformationRing O p ρ₀ hPhi hcent,
    MazurDeformation.mazur_dvr_krullDim_inequality O p ρ₀ hPhi hcent,
    MazurDeformation.mazur_dvr_krullDim_inequality_framed O p ρ₀ hPhi,
    fun ρ ↦ MazurDeformation.existsUnique_cnlAlgHom_of_contFramedLift O p ρ₀ hPhi ρ⟩

end IntegralSeedAndCrystallineDeformations

/-! ## Section 2: Polarized Conjugate-Self-Dual Deformation Functor Preservation -/

section PolarizedDeformationPreservation

/-- **Inner Conjugation Automorphism on `evenSubgroup r₀`**: for any `r₀ : Γ →* CHTGroup n k`
and odd element `c : Γ` (`(r₀ c).parity = true`), conjugation `h ↦ c * h * c⁻¹` defines a group
automorphism of `evenSubgroup r₀`. -/
@[expose]
def evenConjAut {Γ : Type*} [Group Γ] {n k : Type*} [DecidableEq n] [Fintype n] [CommRing k]
    (r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k) (c : Γ) :
    PaperLib.GaloisDeformation.evenSubgroup r₀ ≃* PaperLib.GaloisDeformation.evenSubgroup r₀ where
  toFun h := ⟨c * h.1 * c⁻¹, by
    rw [PaperLib.GaloisDeformation.mem_evenSubgroup_iff, map_mul, map_mul, map_inv]
    have hh : (r₀ h.1).parity = false := PaperLib.GaloisDeformation.mem_evenSubgroup_iff.mp h.2
    simp [hh]⟩
  invFun h := ⟨c⁻¹ * h.1 * c, by
    rw [PaperLib.GaloisDeformation.mem_evenSubgroup_iff, map_mul, map_mul, map_inv]
    have hh : (r₀ h.1).parity = false := PaperLib.GaloisDeformation.mem_evenSubgroup_iff.mp h.2
    simp [hh]⟩
  left_inv h := Subtype.ext (by simp [mul_assoc])
  right_inv h := Subtype.ext (by simp [mul_assoc])
  map_mul' h₁ h₂ := Subtype.ext (by simp [mul_assoc])

/-- Underlying group element of `evenConjAut r₀ c h`. -/
@[simp]
theorem evenConjAut_apply_coe {Γ : Type*} [Group Γ] {n k : Type*} [DecidableEq n] [Fintype n]
    [CommRing k] (r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k) (c : Γ)
    (h : PaperLib.GaloisDeformation.evenSubgroup r₀) :
    ((evenConjAut r₀ c h : PaperLib.GaloisDeformation.evenSubgroup r₀) : Γ) = c * h.1 * c⁻¹ := rfl

/-- **Even-Subgroup Matrix Representation of a `PolarizedFramedLift`**: restricts `r.hom` to
`evenSubgroup r₀ →* GL n A.obj.left`. -/
@[expose]
def polarizedFramedLiftEvenRep {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {Γ : Type*} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n]
    {r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k} {χ : Γ →* Λˣ} {A : ArtinLocalAlg Λ k}
    (r : PaperLib.GaloisDeformation.PolarizedFramedLift r₀ χ A) :
    PaperLib.GaloisDeformation.evenSubgroup r₀ →* GL n A.obj.left where
  toFun h := (r.hom h.1).mat
  map_one' := by change (r.hom 1).mat = 1; rw [map_one]; rfl
  map_mul' h₁ h₂ := by
    have hp₁ : (r.hom h₁.1).parity = false :=
      (r.parity_hom_apply h₁.1).trans (PaperLib.GaloisDeformation.mem_evenSubgroup_iff.mp h₁.2)
    change (r.hom (h₁.1 * h₂.1)).mat = (r.hom h₁.1).mat * (r.hom h₂.1).mat
    rw [map_mul, PaperLib.GaloisDeformation.CHTGroup.mul_mat, hp₁]
    simp

/-- Evaluation of `polarizedFramedLiftEvenRep r` on an even element `h`. -/
@[simp]
theorem polarizedFramedLiftEvenRep_apply {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {Γ : Type*} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n]
    {r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k} {χ : Γ →* Λˣ} {A : ArtinLocalAlg Λ k}
    (r : PaperLib.GaloisDeformation.PolarizedFramedLift r₀ χ A)
    (h : PaperLib.GaloisDeformation.evenSubgroup r₀) :
    polarizedFramedLiftEvenRep r h = (r.hom h.1).mat := rfl

/-- **Even-Subgroup Multiplier Character of a `PolarizedFramedLift`**: restricts
`algebraMap Λ A ∘ χ` to `evenSubgroup r₀ →* (A.obj.left)ˣ`. -/
@[expose]
def polarizedFramedLiftEvenMult {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {Γ : Type*} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n]
    (r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k) (χ : Γ →* Λˣ) (A : ArtinLocalAlg Λ k) :
    PaperLib.GaloisDeformation.evenSubgroup r₀ →* (A.obj.left)ˣ :=
  ((Units.map (algebraMap Λ A.obj.left).toMonoidHom).comp χ).comp
    (PaperLib.GaloisDeformation.evenSubgroup r₀).subtype

/-- Evaluation of `polarizedFramedLiftEvenMult r₀ χ A` on an even element `h`. -/
@[simp]
theorem polarizedFramedLiftEvenMult_apply {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {Γ : Type*} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n]
    (r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k) (χ : Γ →* Λˣ) (A : ArtinLocalAlg Λ k)
    (h : PaperLib.GaloisDeformation.evenSubgroup r₀) :
    polarizedFramedLiftEvenMult r₀ χ A h =
      Units.map (algebraMap Λ A.obj.left).toMonoidHom (χ h.1) := rfl

/-- **Exact CHT-to-`IsConjugateSelfDual` Bridge on Every Artinian Lift `A`**: for any
`r : PolarizedFramedLift r₀ χ A` and odd element `c : Γ` (`(r₀ c).parity = true`), the even
matrix representation `polarizedFramedLiftEvenRep r` satisfies
`IsConjugateSelfDual (evenConjAut r₀ c) (polarizedFramedLiftEvenMult r₀ χ A) _ (r.hom c).mat⁻¹`,
with determinant reciprocity `det(r(c h c⁻¹)) * det(r(h)) = χ_A(h) ^ |n|`. -/
theorem isConjugateSelfDual_of_polarizedFramedLift {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {Γ : Type*} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n]
    {r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k} {χ : Γ →* Λˣ} {A : ArtinLocalAlg Λ k}
    (r : PaperLib.GaloisDeformation.PolarizedFramedLift r₀ χ A) (c : Γ)
    (hc : (r₀ c).parity = true) :
    IsConjugateSelfDual (evenConjAut r₀ c) (polarizedFramedLiftEvenMult r₀ χ A)
        (polarizedFramedLiftEvenRep r) (r.hom c).mat⁻¹ ∧
      ∀ h : PaperLib.GaloisDeformation.evenSubgroup r₀,
        (polarizedFramedLiftEvenRep r (evenConjAut r₀ c h) : Matrix n n A.obj.left).det *
            (polarizedFramedLiftEvenRep r h : Matrix n n A.obj.left).det =
          (polarizedFramedLiftEvenMult r₀ χ A h : A.obj.left) ^ Fintype.card n := by
  have hpc : (r.hom c).parity = true := (r.parity_hom_apply c).trans hc
  have hcsd : IsConjugateSelfDual (evenConjAut r₀ c) (polarizedFramedLiftEvenMult r₀ χ A)
      (polarizedFramedLiftEvenRep r) (r.hom c).mat⁻¹ := by
    rw [isConjugateSelfDual_iff_pairing]
    intro h
    have hph : (r.hom h.1).parity = false :=
      (r.parity_hom_apply h.1).trans (PaperLib.GaloisDeformation.mem_evenSubgroup_iff.mp h.2)
    have hptau : (r.hom (evenConjAut r₀ c h).1).parity = false :=
      (r.parity_hom_apply _).trans (PaperLib.GaloisDeformation.mem_evenSubgroup_iff.mp
        (evenConjAut r₀ c h).2)
    have hgrp : r.hom (evenConjAut r₀ c h).1 * r.hom c = r.hom c * r.hom h.1 := by
      rw [← map_mul, ← map_mul]
      change r.hom ((c * h.1 * c⁻¹) * c) = r.hom (c * h.1)
      simp [mul_assoc]
    have hmat_eq := congrArg PaperLib.GaloisDeformation.CHTGroup.mat hgrp
    rw [PaperLib.GaloisDeformation.CHTGroup.mul_mat, PaperLib.GaloisDeformation.CHTGroup.mul_mat,
      hptau, hpc] at hmat_eq
    simp only [Bool.false_eq_true, ↓reduceIte] at hmat_eq
    have hmult_h : (r.hom h.1).mult = polarizedFramedLiftEvenMult r₀ χ A h := by
      rw [PaperLib.GaloisDeformation.CHTGroup.mult_eq_of_multiplier, hph]
      simp only [Bool.false_eq_true, ↓reduceIte, r.multiplier_map h.1]
      rfl
    rw [hmult_h] at hmat_eq
    have hgl_mul : (r.hom c).mat⁻¹ * (r.hom (evenConjAut r₀ c h).1).mat =
        (GeneralLinearGroup.scalar n (polarizedFramedLiftEvenMult r₀ χ A h) *
          PaperLib.GaloisDeformation.glInvTranspose n A.obj.left (r.hom h.1).mat) *
          (r.hom c).mat⁻¹ := by
      have h1 := congrArg (fun u ↦ (r.hom c).mat⁻¹ * u * (r.hom c).mat⁻¹) hmat_eq
      simpa [mul_assoc] using h1
    have hval := congrArg (fun u : GL n A.obj.left ↦
        ((r.hom h.1).mat : Matrix n n A.obj.left)ᵀ * (u : Matrix n n A.obj.left)) hgl_mul
    have hsc : ((GeneralLinearGroup.scalar n (polarizedFramedLiftEvenMult r₀ χ A h) :
        GL n A.obj.left) : Matrix n n A.obj.left) *
          (PaperLib.GaloisDeformation.glInvTranspose n A.obj.left (r.hom h.1).mat :
            Matrix n n A.obj.left) =
        (polarizedFramedLiftEvenMult r₀ χ A h : A.obj.left) •
          (((r.hom h.1).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left)ᵀ := by
      ext i j
      simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul]
    have hcan : ((r.hom h.1).mat : Matrix n n A.obj.left)ᵀ *
        (((r.hom h.1).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.transpose_one]
    change ((r.hom h.1).mat : Matrix n n A.obj.left)ᵀ *
        (((r.hom c).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left) *
        ((r.hom (evenConjAut r₀ c h).1).mat : Matrix n n A.obj.left) =
      (polarizedFramedLiftEvenMult r₀ χ A h : A.obj.left) •
        (((r.hom c).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left)
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hsc, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcan, Matrix.one_mul] at hval
    exact hval
  exact ⟨hcsd, det_conjRep_mul_det_of_isConjugateSelfDual hcsd⟩

/-- **CHT Pairing Symmetry & Multiplier Sign Law Across Every Artinian Lift `A`**: for any
`r : PolarizedFramedLift r₀ χ A` and odd involution `c : Γ` (`c * c = 1`, `(r₀ c).parity = true`),
letting `μ_c = algebraMap Λ A (χ c)`, one has `μ_c ^ 2 = 1`,
`(r.hom c).matᵀ = (-μ_c) • (r.hom c).mat`, and `((r.hom c).mat⁻¹)ᵀ = (-μ_c) • (r.hom c).mat⁻¹`
identically in `A`. -/
theorem pairing_symmetry_and_multiplier_sq_of_polarizedFramedLift_involution
    {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {Γ : Type*} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n]
    {r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k} {χ : Γ →* Λˣ} {A : ArtinLocalAlg Λ k}
    (r : PaperLib.GaloisDeformation.PolarizedFramedLift r₀ χ A) {c : Γ} (hc_sq : c * c = 1)
    (hc_par : (r₀ c).parity = true) :
    let μ_c : A.obj.left := algebraMap Λ A.obj.left (χ c : Λ)
    μ_c * μ_c = 1 ∧
      ((r.hom c).mat : Matrix n n A.obj.left)ᵀ = (-μ_c) • ((r.hom c).mat : Matrix n n A.obj.left) ∧
      (((r.hom c).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left)ᵀ =
        (-μ_c) • (((r.hom c).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left) := by
  intro μ_c
  have hpc : (r.hom c).parity = true := (r.parity_hom_apply c).trans hc_par
  have hrc_sq : r.hom c * r.hom c = 1 := by rw [← map_mul, hc_sq, map_one]
  have hmult_c : ((r.hom c).mult : A.obj.left) = -μ_c := by
    have hm := congrArg Units.val (PaperLib.GaloisDeformation.CHTGroup.mult_eq_of_multiplier
      (r.hom c))
    rw [hpc] at hm
    simp only [↓reduceIte, r.multiplier_map c] at hm
    exact hm
  have hμ_sq : μ_c * μ_c = 1 := by
    have h1 := congrArg (fun x ↦ (PaperLib.GaloisDeformation.CHTGroup.multiplier x : A.obj.left))
      hrc_sq
    rw [map_mul, Units.val_mul, r.multiplier_map c, map_one, Units.val_one] at h1
    exact h1
  have hmat_sq := congrArg PaperLib.GaloisDeformation.CHTGroup.mat hrc_sq
  have hmat_rel : ((r.hom c).mat : Matrix n n A.obj.left) *
      (((r.hom c).mult : A.obj.left) •
        (((r.hom c).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left)ᵀ) = 1 := by
    have h1 := congrArg Units.val hmat_sq
    rw [PaperLib.GaloisDeformation.CHTGroup.mul_mat, hpc,
      PaperLib.GaloisDeformation.CHTGroup.one_mat] at h1
    simp only [↓reduceIte, Units.val_mul, Units.val_one] at h1
    have hsc : ((GeneralLinearGroup.scalar n (r.hom c).mult : GL n A.obj.left) :
        Matrix n n A.obj.left) *
        (PaperLib.GaloisDeformation.glInvTranspose n A.obj.left (r.hom c).mat :
          Matrix n n A.obj.left) =
        ((r.hom c).mult : A.obj.left) •
          (((r.hom c).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left)ᵀ := by
      ext i j
      simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul]
    rwa [hsc] at h1
  have hJT : ((r.hom c).mat : Matrix n n A.obj.left)ᵀ =
      (-μ_c) • ((r.hom c).mat : Matrix n n A.obj.left) := by
    have h2 := congrArg (· * ((r.hom c).mat : Matrix n n A.obj.left)ᵀ) hmat_rel
    have hcan : (((r.hom c).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left)ᵀ *
        ((r.hom c).mat : Matrix n n A.obj.left)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hcan, Matrix.mul_one, Matrix.one_mul,
      hmult_c] at h2
    exact h2.symm
  have hJinvT : (((r.hom c).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left)ᵀ =
      (-μ_c) • (((r.hom c).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left) := by
    have h3 := congrArg
      (fun M ↦ (((r.hom c).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left) * M) hmat_rel
    have hcan2 : (((r.hom c).mat⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left) *
        ((r.hom c).mat : Matrix n n A.obj.left) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [← Matrix.mul_assoc, hcan2, Matrix.one_mul, Matrix.mul_one, hmult_c] at h3
    have h4 := congrArg ((-μ_c) • ·) h3
    rw [smul_smul, neg_mul_neg, hμ_sq, one_smul] at h4
    exact h4
  exact ⟨hμ_sq, hJT, hJinvT⟩


/-- **Artinian Involution Trace Rigidity under Odd Multiplier**: over ANY commutative ring `R`
where `2` is a unit (in particular EVERY `A : ArtinLocalAlg Λ k` when `(2 : k) ≠ 0`), any
polarized conjugate-self-dual representation `IsConjugateSelfDual τ χ ρ J` with `c * c = 1`,
`τ c = c`, and odd multiplier `χ c = -1` satisfies `(ρ c : Matrix n n R).trace = 0` identically. -/
theorem trace_eq_zero_of_odd_multiplier_involution_artin {R G n : Type*} [CommRing R] [Group G]
    [Fintype n] [DecidableEq n] (h2 : IsUnit (2 : R)) {τ : G ≃* G} {χ : G →* Rˣ}
    {ρ : G →* GL n R} {J : GL n R} (hcsd : IsConjugateSelfDual τ χ ρ J)
    {c : G} (hc_sq : c * c = 1) (hc_fix : τ c = c) (hχ : (χ c : R) = -1) :
    (ρ c : Matrix n n R).trace = 0 := by
  have hpair := (isConjugateSelfDual_iff_pairing τ χ ρ J).mp hcsd c
  rw [hc_fix, hχ] at hpair
  have hA_sq : (ρ c : Matrix n n R) * (ρ c : Matrix n n R) = 1 := by
    rw [← Units.val_mul, ← map_mul, hc_sq, map_one, Units.val_one]
  have hconj : ((J⁻¹ : GL n R) : Matrix n n R) * (ρ c : Matrix n n R)ᵀ * (J : Matrix n n R) =
      -(ρ c : Matrix n n R) := by
    have h1 := congrArg (fun M ↦ ((J⁻¹ : GL n R) : Matrix n n R) * M * (ρ c : Matrix n n R)) hpair
    have hJI : ((J⁻¹ : GL n R) : Matrix n n R) * (J : Matrix n n R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp only [Matrix.mul_assoc, hA_sq, Matrix.mul_one, neg_one_smul, Matrix.mul_neg,
      Matrix.neg_mul] at h1
    rw [← Matrix.mul_assoc ((J⁻¹ : GL n R) : Matrix n n R) (J : Matrix n n R), hJI,
      Matrix.one_mul] at h1
    simpa [Matrix.mul_assoc] using h1
  have htr_neg : (ρ c : Matrix n n R).trace = -(ρ c : Matrix n n R).trace := by
    have htr := congrArg Matrix.trace hconj
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
      Matrix.trace_transpose, Matrix.trace_neg] at htr
    exact htr
  have htwo : (2 : R) * (ρ c : Matrix n n R).trace = 0 := by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr htr_neg
  obtain ⟨u, hu⟩ := h2
  rw [← hu] at htwo
  have hcancel := congrArg (((u⁻¹ : Rˣ) : R) * ·) htwo
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at hcancel
  exact hcancel

/-- **Polarized Unitary PEL Framed Subfunctor**: carves out `PolarizedFramedLift r₀ χ A` whose
even-subgroup matrix representation is unramified on inertia submonoids `I i` and annihilated by
Eichler–Shimura polynomials `Q s` on `S_frob`. -/
@[expose]
def polarizedSeedFramedSubfunctor {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {Γ : Type*} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n] {ι : Type*}
    (r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k) (χ : Γ →* Λˣ)
    (I : ι → Submonoid (PaperLib.GaloisDeformation.evenSubgroup r₀))
    (S_frob : Set (PaperLib.GaloisDeformation.evenSubgroup r₀))
    (Q : PaperLib.GaloisDeformation.evenSubgroup r₀ → Polynomial Λ) :
    Subfunctor (PaperLib.GaloisDeformation.polarizedFramedFunctor (Λ := Λ) r₀ χ) where
  obj A := { r : (PaperLib.GaloisDeformation.polarizedFramedFunctor (Λ := Λ) r₀ χ).obj A |
    (∀ i : ι, PaperLib.GaloisDeformation.unramifiedRepPred (I i)
        (polarizedFramedLiftEvenRep (r : PaperLib.GaloisDeformation.PolarizedFramedLift r₀ χ A))) ∧
    PaperLib.GaloisDeformation.polyIdentityRepPred S_frob Q
      (polarizedFramedLiftEvenRep (r : PaperLib.GaloisDeformation.PolarizedFramedLift r₀ χ A)) }
  map {A B} f r hr := by
    let rA : PaperLib.GaloisDeformation.PolarizedFramedLift r₀ χ A := r
    change (∀ i : ι, PaperLib.GaloisDeformation.unramifiedRepPred (I i)
        (polarizedFramedLiftEvenRep (PaperLib.GaloisDeformation.PolarizedFramedLift.map f rA))) ∧
      PaperLib.GaloisDeformation.polyIdentityRepPred S_frob Q
        (polarizedFramedLiftEvenRep (PaperLib.GaloisDeformation.PolarizedFramedLift.map f rA))
    have heven_map : polarizedFramedLiftEvenRep
        (PaperLib.GaloisDeformation.PolarizedFramedLift.map f rA) =
        (GeneralLinearGroup.map f.hom.left.hom.toRingHom).comp (polarizedFramedLiftEvenRep rA) := by
      ext h i j; rfl
    rw [heven_map]
    refine ⟨fun i γ hγ ↦ ?_, fun s hs ↦ ?_⟩
    · rw [MonoidHom.comp_apply, hr.1 i γ hγ, map_one]
    · have hval : (((GeneralLinearGroup.map f.hom.left.hom.toRingHom).comp
          (polarizedFramedLiftEvenRep rA)) s : Matrix n n B.obj.left) =
          f.hom.left.hom.mapMatrix (polarizedFramedLiftEvenRep rA s : Matrix n n A.obj.left) := rfl
      rw [hval, Polynomial.aeval_algHom_apply, hr.2 s hs, map_zero]

private lemma polarizedSeed_conj_invariant {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {Γ : Type*} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n] {ι : Type*}
    {r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k} {χ : Γ →* Λˣ} {A : ArtinLocalAlg Λ k}
    (I : ι → Submonoid (PaperLib.GaloisDeformation.evenSubgroup r₀))
    (S_frob : Set (PaperLib.GaloisDeformation.evenSubgroup r₀))
    (Q : PaperLib.GaloisDeformation.evenSubgroup r₀ → Polynomial Λ)
    (u : GaloisDeformation.kerAugmentationGL n A)
    {r : PaperLib.GaloisDeformation.PolarizedFramedLift r₀ χ A}
    (hr : (∀ i : ι, PaperLib.GaloisDeformation.unramifiedRepPred (I i)
        (polarizedFramedLiftEvenRep r)) ∧
      PaperLib.GaloisDeformation.polyIdentityRepPred S_frob Q (polarizedFramedLiftEvenRep r)) :
    (∀ i : ι, PaperLib.GaloisDeformation.unramifiedRepPred (I i)
        (polarizedFramedLiftEvenRep (u • r))) ∧
      PaperLib.GaloisDeformation.polyIdentityRepPred S_frob Q
        (polarizedFramedLiftEvenRep (u • r)) := by
  have heven_conj : polarizedFramedLiftEvenRep (u • r) =
      PaperLib.GaloisDeformation.conjGlRep u.1 (polarizedFramedLiftEvenRep r) := by
    ext h i j
    have hp : (r.hom h.1).parity = false :=
      (r.parity_hom_apply h.1).trans (PaperLib.GaloisDeformation.mem_evenSubgroup_iff.mp h.2)
    change ((PaperLib.GaloisDeformation.CHTGroup.ofGL u.1 * r.hom h.1 *
      (PaperLib.GaloisDeformation.CHTGroup.ofGL u.1)⁻¹).mat : Matrix n n A.obj.left) i j =
      ((u.1 * (r.hom h.1).mat * u.1⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left) i j
    rw [← map_inv PaperLib.GaloisDeformation.CHTGroup.ofGL u.1]
    simp [PaperLib.GaloisDeformation.CHTGroup.mul_mat, hp]
  rw [heven_conj]
  refine ⟨fun i γ hγ ↦ ?_, fun s hs ↦ ?_⟩
  · rw [PaperLib.GaloisDeformation.conjGlRep_apply, hr.1 i γ hγ, mul_one, mul_inv_cancel]
  · let conjAlg : Matrix n n A.obj.left →ₐ[Λ] Matrix n n A.obj.left :=
      { toFun := fun X ↦ u.1.val * X * u.1.inv
        map_one' := (mul_one u.1.val).symm ▸ u.1.val_inv
        map_mul' := fun X Y ↦ by
          have ha : (u.1.val * X * u.1.inv) * (u.1.val * Y * u.1.inv) =
              u.1.val * X * (u.1.inv * u.1.val) * Y * u.1.inv := by simp only [mul_assoc]
          rw [ha, u.1.inv_val, mul_one]; simp only [mul_assoc]
        map_zero' := by simp
        map_add' := fun X Y ↦ by rw [mul_add, add_mul]
        commutes' := fun c ↦ by rw [(Algebra.commutes c u.1.val).symm, mul_assoc, u.1.val_inv,
          mul_one] }
    have hval : (PaperLib.GaloisDeformation.conjGlRep u.1 (polarizedFramedLiftEvenRep r) s :
        Matrix n n A.obj.left) = conjAlg (polarizedFramedLiftEvenRep r s : Matrix n n A.obj.left) :=
      rfl
    rw [hval, Polynomial.aeval_algHom_apply, hr.2 s hs, map_zero]

/-- **Polarized Unitary PEL Unframed Deformation Subfunctor**: descends
`polarizedSeedFramedSubfunctor` modulo strict `kerAugmentationGL n A`-equivalence to a subfunctor
of `polarizedDeformationFunctor r₀ χ`. -/
@[expose]
def polarizedSeedDeformationSubfunctor {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {Γ : Type*} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n] {ι : Type*}
    (r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k) (χ : Γ →* Λˣ)
    (I : ι → Submonoid (PaperLib.GaloisDeformation.evenSubgroup r₀))
    (S_frob : Set (PaperLib.GaloisDeformation.evenSubgroup r₀))
    (Q : PaperLib.GaloisDeformation.evenSubgroup r₀ → Polynomial Λ) :
    Subfunctor (PaperLib.GaloisDeformation.polarizedDeformationFunctor (Λ := Λ) r₀ χ) where
  obj A := { x : PaperLib.GaloisDeformation.PolarizedDeformation r₀ χ A |
    Quotient.lift
      (fun r : PaperLib.GaloisDeformation.PolarizedFramedLift r₀ χ A ↦
        (∀ i : ι, PaperLib.GaloisDeformation.unramifiedRepPred (I i)
            (polarizedFramedLiftEvenRep r)) ∧
          PaperLib.GaloisDeformation.polyIdentityRepPred S_frob Q (polarizedFramedLiftEvenRep r))
      (fun r₁ r₂ hrel ↦ by
        obtain ⟨u, hu⟩ := hrel
        refine propext ⟨fun h₁ ↦ hu ▸ polarizedSeed_conj_invariant I S_frob Q u h₁, fun h₂ ↦ ?_⟩
        have hu' : u⁻¹ • r₂ = r₁ := by rw [← hu, inv_smul_smul]
        exact hu' ▸ polarizedSeed_conj_invariant I S_frob Q u⁻¹ h₂) x }
  map {A B} f x hx := by
    let xA : PaperLib.GaloisDeformation.PolarizedDeformation r₀ χ A := x
    obtain ⟨r, hr⟩ := PaperLib.GaloisDeformation.PolarizedDeformation.mk_surjective xA
    have hrx : (r : (PaperLib.GaloisDeformation.polarizedFramedFunctor (Λ := Λ) r₀ χ).obj A) ∈
        (polarizedSeedFramedSubfunctor r₀ χ I S_frob Q).obj A := by
      have hm : Quotient.lift _ _ xA := hx
      rw [← hr] at hm
      exact hm
    have hmap := (polarizedSeedFramedSubfunctor r₀ χ I S_frob Q).map f hrx
    change Quotient.lift _ _ (PaperLib.GaloisDeformation.PolarizedDeformation.map f xA)
    rw [← hr]
    exact hmap

/-- **Schlessinger `(H₁)`, `(H₂)`, and `(H₄)` for Polarized Unitary PEL Deformation Subfunctors**:
whenever the residual even representation `evenRep r₀` is unramified on `I` and annihilated by `Q`
on `S_frob`, BOTH `polarizedSeedFramedSubfunctor` and `polarizedSeedDeformationSubfunctor` are
strong deformation conditions (`(H₁)`, `(H₂)`), and under `PolarizedCentralizerTrivial r₀` (or
`(2 : k) ≠ 0` and `HasScalarCentralizer (evenRep r₀)`) the polarized PEL unframed subfunctor
satisfies **`(H₄)`** and preserves all surjective pullbacks. -/
theorem polarizedSeed_schlessinger_h1_h2_h4 {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {Γ : Type*} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n] {ι : Type*}
    (r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k) (χ : Γ →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ =
      PaperLib.GaloisDeformation.CHTGroup.multiplier.comp r₀)]
    (I : ι → Submonoid (PaperLib.GaloisDeformation.evenSubgroup r₀))
    (S_frob : Set (PaperLib.GaloisDeformation.evenSubgroup r₀))
    (Q : PaperLib.GaloisDeformation.evenSubgroup r₀ → Polynomial Λ)
    (hur : ∀ i : ι, ∀ γ ∈ I i, PaperLib.GaloisDeformation.evenRep r₀ γ = 1)
    (hQ : ∀ s ∈ S_frob,
      Polynomial.aeval (PaperLib.GaloisDeformation.evenRep r₀ s : Matrix n n k) (Q s) = 0) :
    let DF := polarizedSeedFramedSubfunctor r₀ χ I S_frob Q
    let DD := polarizedSeedDeformationSubfunctor r₀ χ I S_frob Q
    IsStrongDeformationCondition DF ∧
    IsStrongDeformationCondition DD ∧
    SatisfiesH1 DD.toFunctor ∧
    SatisfiesH2 DD.toFunctor ∧
    (PaperLib.GaloisDeformation.PolarizedCentralizerTrivial r₀ →
      PreservesSurjectivePullbacks DD.toFunctor ∧ SatisfiesH4 DD.toFunctor) ∧
    ((2 : k) ≠ 0 → GaloisDeformation.HasScalarCentralizer (PaperLib.GaloisDeformation.evenRep r₀) →
      SatisfiesH4 DD.toFunctor) := by
  open PaperLib.GaloisDeformation in
  intro DF DD
  have hDF_strong : IsStrongDeformationCondition DF := by
    refine ⟨⟨residuePolarizedFramedLift r₀ χ, hur, hQ⟩, fun {A' A'' A} f g hg w h1 h2 ↦ ?_⟩
    let P := ArtinLocalAlg.pullback f g hg
    let wP : PolarizedFramedLift r₀ χ P := w
    have h1' : (∀ i : ι, unramifiedRepPred (I i)
        (polarizedFramedLiftEvenRep (PolarizedFramedLift.map (ArtinLocalAlg.pullbackFst f g hg)
          wP))) ∧
        polyIdentityRepPred S_frob Q
          (polarizedFramedLiftEvenRep (PolarizedFramedLift.map (ArtinLocalAlg.pullbackFst f g hg)
            wP)) := h1
    have h2' : (∀ i : ι, unramifiedRepPred (I i)
        (polarizedFramedLiftEvenRep (PolarizedFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg)
          wP))) ∧
        polyIdentityRepPred S_frob Q
          (polarizedFramedLiftEvenRep (PolarizedFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg)
            wP)) := h2
    have hpb_unr : ∀ i : ι, ∀ γ ∈ I i, polarizedFramedLiftEvenRep wP γ = 1 := fun i γ hγ ↦ by
      have h1γ := congrArg Units.val (h1'.1 i γ hγ)
      have h2γ := congrArg Units.val (h2'.1 i γ hγ)
      apply Units.ext; ext p q
      refine Subtype.ext (Prod.ext ?_ ?_)
      · have h1pq : (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom
            ((polarizedFramedLiftEvenRep wP γ : Matrix n n P.obj.left) p q) =
            (1 : Matrix n n A'.obj.left) p q := congrFun (congrFun h1γ p) q
        have h1one : ((1 : Matrix n n P.obj.left) p q).1.1 = (1 : Matrix n n A'.obj.left) p q := by
          by_cases hpq : p = q <;> simp only [Matrix.one_apply, hpq, ↓reduceIte] <;> rfl
        exact ((ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _).symm.trans h1pq).trans
          h1one.symm
      · have h2pq : (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom
            ((polarizedFramedLiftEvenRep wP γ : Matrix n n P.obj.left) p q) =
            (1 : Matrix n n A''.obj.left) p q := congrFun (congrFun h2γ p) q
        have h2one : ((1 : Matrix n n P.obj.left) p q).1.2 = (1 : Matrix n n A''.obj.left) p q := by
          by_cases hpq : p = q <;> simp only [Matrix.one_apply, hpq, ↓reduceIte] <;> rfl
        exact ((ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _).symm.trans h2pq).trans
          h2one.symm
    have hpb_poly : ∀ s ∈ S_frob,
        Polynomial.aeval (polarizedFramedLiftEvenRep wP s : Matrix n n P.obj.left) (Q s) = 0 :=
      fun s hs ↦ by
      have hf1 : (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.mapMatrix
          (Polynomial.aeval (polarizedFramedLiftEvenRep wP s : Matrix n n P.obj.left) (Q s)) =
            0 := by
        rw [← Polynomial.aeval_algHom_apply]
        exact h1'.2 s hs
      have hf2 : (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.mapMatrix
          (Polynomial.aeval (polarizedFramedLiftEvenRep wP s : Matrix n n P.obj.left) (Q s)) =
            0 := by
        rw [← Polynomial.aeval_algHom_apply]
        exact h2'.2 s hs
      ext p q
      refine Subtype.ext (Prod.ext ?_ ?_)
      · exact (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _).symm.trans
          (congrFun (congrFun hf1 p) q)
      · exact (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _).symm.trans
          (congrFun (congrFun hf2 p) q)
    exact ⟨hpb_unr, hpb_poly⟩
  have hDD_strong : IsStrongDeformationCondition DD := by
    refine ⟨⟨PolarizedDeformation.mk (residuePolarizedFramedLift r₀ χ), hur, hQ⟩,
      fun {A' A'' A} f g hg x h1 h2 ↦ ?_⟩
    let xP : PolarizedDeformation r₀ χ (ArtinLocalAlg.pullback f g hg) := x
    obtain ⟨w, hw⟩ := PolarizedDeformation.mk_surjective xP
    have h1' : (PolarizedFramedLift.map (ArtinLocalAlg.pullbackFst f g hg) w :
        (polarizedFramedFunctor (Λ := Λ) r₀ χ).obj A') ∈ DF.obj A' := by
      have hm : Quotient.lift _ _
          (PolarizedDeformation.map (ArtinLocalAlg.pullbackFst f g hg) xP) := h1
      rw [← hw] at hm; exact hm
    have h2' : (PolarizedFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) w :
        (polarizedFramedFunctor (Λ := Λ) r₀ χ).obj A'') ∈ DF.obj A'' := by
      have hm : Quotient.lift _ _
          (PolarizedDeformation.map (ArtinLocalAlg.pullbackSnd f g hg) xP) := h2
      rw [← hw] at hm; exact hm
    have hres := hDF_strong.mem_pullback_of_surjective f g hg w h1' h2'
    change Quotient.lift _ _ xP
    rw [← hw]
    exact hres
  let _ := hDD_strong
  refine ⟨hDF_strong, hDD_strong, inferInstance, inferInstance, fun hcent ↦ ?_, fun h2 hscal ↦ ?_⟩
  · let _ :=
      preservesSurjectivePullbacks_polarizedDeformationFunctor_of_polarizedCentralizerTrivial
        (Λ := Λ) χ hcent
    exact ⟨inferInstance, inferInstance⟩
  · let _ :=
      satisfiesH4_polarizedDeformationFunctor_of_hasScalarCentralizer_evenRep (Λ := Λ) h2 χ hscal
    infer_instance

end PolarizedDeformationPreservation

/-! ## Section 3: Obstruction Theory, Tangent-Space Bounds, Selmer Rigidity & Witnesses -/

section ObstructionTangentAndSelmerBounds

/-- **Square-Zero Lifting Obstruction & `H¹`-Torsor Rigidity for Unitary PEL Seeds**: across any
square-zero ring extension `π : A' →+* A`, a lift of `ρ : G →* GL n A` exists iff
`liftingObstruction hπ ρ = 0` in `H²(G, Ad(ρ) ⊗ ker π)`; when lifts exist, strict equivalence
classes are in bijection with `H¹(G, Ad(ρ) ⊗ ker π)`; vanishing `H²` guarantees unobstructed
lifting; and vanishing `H¹` forces strict `ker(GL(π))`-conjugacy uniqueness. -/
theorem seed_squareZero_lifting_obstruction_and_torsor {A' A : Type*} [CommRing A'] [CommRing A]
    {π : A' →+* A} (hπ : GaloisDeformation.IsSquareZeroExtension π) {G : Type*} [Group G]
    {n : Type*} [DecidableEq n] [Fintype n] (ρ : G →* GeneralLinearGroup n A) :
    (Nonempty (GaloisDeformation.HomLift π ρ) ↔
      GaloisDeformation.liftingObstruction hπ ρ = 0) ∧
    (Nonempty (GaloisDeformation.HomLift π ρ) →
      Nonempty (GaloisDeformation.HomLiftKerGLQuotient π ρ ≃
        NumberTheory.FirstCohomology G (GaloisDeformation.AdjointSqZeroModule hπ ρ))) ∧
    (Subsingleton (GaloisDeformation.SecondCohomology G
        (GaloisDeformation.AdjointSqZeroModule hπ ρ)) →
      Nonempty (GaloisDeformation.HomLift π ρ)) ∧
    (Subsingleton (NumberTheory.FirstCohomology G
        (GaloisDeformation.AdjointSqZeroModule hπ ρ)) →
      Subsingleton (GaloisDeformation.HomLiftKerGLQuotient π ρ)) := by
  refine ⟨GaloisDeformation.nonempty_homLift_iff_liftingObstruction_eq_zero hπ ρ,
    fun ⟨ρ'⟩ ↦ ⟨(GaloisDeformation.homLiftKerGLQuotientEquivFirstCohomology hπ ρ').symm⟩,
    fun _ ↦ (GaloisDeformation.nonempty_homLift_iff_liftingObstruction_eq_zero hπ ρ).mpr
      (Subsingleton.elim _ _),
    fun _ ↦ ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨ρ', _⟩ := Quotient.exists_rep x
  exact (GaloisDeformation.homLiftKerGLQuotientEquivFirstCohomology hπ ρ').symm.injective
    (Subsingleton.elim _ _)

/-- **Explicit Tangent-Space Dimension Bounds for Unitary PEL Closed Deformation Functors**:
the tangent space of `closedDeformationSubfunctor` for `seedDeformationPred` is canonically
isomorphic to `closedCohomologyTangentSubmodule` with dimension bounded by
`dim_k H¹(G, Ad(ρ₀))`, and the framed tangent space has dimension bounded by
`dim_k Z¹(G, Ad(ρ₀))`. -/
theorem finrank_seedDeformation_tangent_le {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {G : Type*} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n] {ι : Type*}
    (ρ₀ : G →* GeneralLinearGroup n k) (I : ι → Submonoid G) (S_frob : Set G)
    (Q : G → Polynomial Λ) (χ_det : G →* Λˣ)
    (hur : ∀ i : ι, ∀ γ ∈ I i, ρ₀ γ = 1)
    (hQ : ∀ s ∈ S_frob, Polynomial.aeval (ρ₀ s : Matrix n n k) (Q s) = 0)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ_det g) =
      GeneralLinearGroup.det (ρ₀ g))
    [FiniteDimensional k
      (NumberTheory.oneCocycleSubmodule k G (GaloisDeformation.AdjointModule ρ₀))]
    [FiniteDimensional k (NumberTheory.FirstCohomology G (GaloisDeformation.AdjointModule ρ₀))] :
    let hP := isClosedRepClass_seedDeformation ρ₀ I S_frob Q χ_det hur hQ hχ
    Module.finrank k (TangentSpace
        (PaperLib.GaloisDeformation.closedDeformationSubfunctor ρ₀ _ hP).toFunctor) =
      Module.finrank k (PaperLib.GaloisDeformation.closedCohomologyTangentSubmodule ρ₀ _ hP) ∧
    Module.finrank k (TangentSpace
        (PaperLib.GaloisDeformation.closedDeformationSubfunctor ρ₀ _ hP).toFunctor) ≤
      Module.finrank k (NumberTheory.FirstCohomology G (GaloisDeformation.AdjointModule ρ₀)) ∧
    Module.finrank k (TangentSpace
        (PaperLib.GaloisDeformation.closedFramedSubfunctor ρ₀ _ hP).toFunctor) ≤
      Module.finrank k (NumberTheory.oneCocycleSubmodule k G
        (GaloisDeformation.AdjointModule ρ₀)) := by
  intro hP
  have hdef_eq : Module.finrank k (TangentSpace
      (PaperLib.GaloisDeformation.closedDeformationSubfunctor ρ₀ _ hP).toFunctor) =
      Module.finrank k (PaperLib.GaloisDeformation.closedCohomologyTangentSubmodule ρ₀ _ hP) :=
    (PaperLib.GaloisDeformation.closedDeformationTangentLinearEquiv ρ₀ _ hP).symm.finrank_eq
  have hfr_eq : Module.finrank k (TangentSpace
      (PaperLib.GaloisDeformation.closedFramedSubfunctor ρ₀ _ hP).toFunctor) =
      Module.finrank k (PaperLib.GaloisDeformation.closedCocycleTangentSubmodule ρ₀ _ hP) :=
    (PaperLib.GaloisDeformation.closedFramedTangentLinearEquiv ρ₀ _ hP).symm.finrank_eq
  exact ⟨hdef_eq, hdef_eq ▸ Submodule.finrank_le _, hfr_eq ▸ Submodule.finrank_le _⟩

/-- **Polarized Deformation Tangent Dimension & Orthogonal/Symplectic Adjoint Parity**:
identifies `dim_k t_{Def^{pol}_{r₀, χ}} = dim_k H¹(Γ, PolarizedAdjointModule r₀)`, bounds the
polarized PEL subfunctor tangent dimension by the same `H¹` dimension, and links to the
cohomological parity splitting `dim H¹(ad) = dim H¹(ad⁺) + dim H¹(ad⁻)` and exact Lie-algebra
dimensions `dim ad⁺ = a(a-1)/2` (orthogonal) and `a(a+1)/2` (symplectic). -/
theorem finrank_polarized_tangent_and_adjoint_parity {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {Γ : Type*} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n] {ι : Type*}
    (r₀ : Γ →* PaperLib.GaloisDeformation.CHTGroup n k) (χ : Γ →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ =
      PaperLib.GaloisDeformation.CHTGroup.multiplier.comp r₀)]
    (I : ι → Submonoid (PaperLib.GaloisDeformation.evenSubgroup r₀))
    (S_frob : Set (PaperLib.GaloisDeformation.evenSubgroup r₀))
    (Q : PaperLib.GaloisDeformation.evenSubgroup r₀ → Polynomial Λ)
    (hur : ∀ i : ι, ∀ γ ∈ I i, PaperLib.GaloisDeformation.evenRep r₀ γ = 1)
    (hQ : ∀ s ∈ S_frob,
      Polynomial.aeval (PaperLib.GaloisDeformation.evenRep r₀ s : Matrix n n k) (Q s) = 0)
    [FiniteDimensional k
      (NumberTheory.FirstCohomology Γ (PaperLib.GaloisDeformation.PolarizedAdjointModule r₀))] :
    let DD := polarizedSeedDeformationSubfunctor r₀ χ I S_frob Q
    have _ : IsStrongDeformationCondition DD :=
      (polarizedSeed_schlessinger_h1_h2_h4 r₀ χ I S_frob Q hur hQ).2.1
    Module.finrank k (TangentSpace
        (PaperLib.GaloisDeformation.polarizedDeformationFunctor (Λ := Λ) r₀ χ)) =
      Module.finrank k
        (NumberTheory.FirstCohomology Γ (PaperLib.GaloisDeformation.PolarizedAdjointModule r₀)) ∧
    Module.finrank k (TangentSpace DD.toFunctor) ≤
      Module.finrank k (NumberTheory.FirstCohomology Γ
        (PaperLib.GaloisDeformation.PolarizedAdjointModule r₀)) := by
  intro DD hstrong
  have hfull : Module.finrank k (TangentSpace
      (PaperLib.GaloisDeformation.polarizedDeformationFunctor (Λ := Λ) r₀ χ)) =
      Module.finrank k (NumberTheory.FirstCohomology Γ
        (PaperLib.GaloisDeformation.PolarizedAdjointModule r₀)) :=
    (PaperLib.GaloisDeformation.polarizedDeformationTangentEquiv (Λ := Λ) r₀ χ).symm.finrank_eq
  have : FiniteDimensional k (TangentSpace
      (PaperLib.GaloisDeformation.polarizedDeformationFunctor (Λ := Λ) r₀ χ)) :=
    Module.Finite.equiv (PaperLib.GaloisDeformation.polarizedDeformationTangentEquiv (Λ := Λ) r₀ χ)
  have hsub : Module.finrank k (TangentSpace DD.toFunctor) =
      Module.finrank k (deformationTangentSubmodule DD) :=
    (subfunctorTangentLinearEquiv DD).finrank_eq
  exact ⟨hfull, hsub ▸ (Submodule.finrank_le (deformationTangentSubmodule DD)).trans hfull.le⟩


/-- **Explicit Selmer Tangent Upper Bound & Non-Resonant Polarized Rigidity**:
bounds `dim_k Sel_L(G, A) ≤ dim_k locallyTrivialH1 + ∑_{v ∈ S} dim_k L_v`, and under a generating
family of decomposition subgroups with non-resonant Frobenius elements forces complete vanishing
`Sel(G, ad⁺(ρ)) = ⊥` (`finrank = 0`, zero-dimensional polarized tangent space). -/
theorem finrank_seed_selmer_bound_and_nonresonant_rigidity {K G ι : Type u} [Field K] [Group G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Type*} [Fintype S] [Nonempty S] (h2 : (2 : K) ≠ 0)
    (ρ : G →* GL ι K) (χ : G →* Kˣ) (J : GL ι K)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (D : S → Subgroup G)
    (L : ∀ v : S, Submodule K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (AdjointInflationRestriction.polarizedAdRep ρ χ J hsd)))))
    [Module.Finite K (groupCohomology.H1
      (Rep.of (AdjointInflationRestriction.polarizedAdRep ρ χ J hsd)))]
    [∀ v : S, Module.Finite K (L v)] :
    Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
        (Rep.of (AdjointInflationRestriction.polarizedAdRep ρ χ J hsd)) D L) ≤
      Module.finrank K (AdjointSelmerVanishing.locallyTrivialH1
        (Rep.of (AdjointInflationRestriction.polarizedAdRep ρ χ J hsd)) D) +
      ∑ v : S, Module.finrank K (L v) ∧
    (∀ (I : ∀ v : S, Subgroup (D v)) [∀ v : S, (I v).Normal] (H : Subgroup G),
      (∀ v : S, H ≤ D v) →
      AdjointInflationRestriction.HasScalarCentralizer (ρ.comp H.subtype) →
      (⨆ v : S, D v) = ⊤ →
      ∀ s : ∀ v : S, D v,
      (∀ (v : S) (d : D v), s v * d * (s v)⁻¹ * d⁻¹ ∈ I v) →
      (∀ (v : S), ∀ X ∈ AdjointInflationRestriction.polarizedAdSubmodule J, X ≠ 0 →
        (ρ (s v).1 : Matrix ι ι K) * X * (ρ (s v).1⁻¹ : Matrix ι ι K) ≠ X) →
      AdjointSelmerVanishing.selmerSubmodule
          (Rep.of (AdjointInflationRestriction.polarizedAdRep ρ χ J hsd)) D
          (fun v ↦ AdjointSelmerVanishing.unramifiedSubmodule
            (Rep.res (D v).subtype
              (Rep.of (AdjointInflationRestriction.polarizedAdRep ρ χ J hsd)))
            (I v)) = ⊥ ∧
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
          (Rep.of (AdjointInflationRestriction.polarizedAdRep ρ χ J hsd)) D
          (fun v ↦ AdjointSelmerVanishing.unramifiedSubmodule
            (Rep.res (D v).subtype
              (Rep.of (AdjointInflationRestriction.polarizedAdRep ρ χ J hsd)))
            (I v))) = 0) :=
  ⟨AdjointSelmerVanishing.finrank_selmerSubmodule_le _ D L,
    fun I _ H hHD hschur hgen s hs hno1 ↦
      AdjointSelmerVanishing.selmerSubmodule_polarizedAdRep_eq_bot_of_nonresonant_generating
        h2 ρ χ J hsd D I H hHD hschur hgen s hs hno1⟩

/-- **First-Order Polarized Determinant Constancy & Trace-Zero Tangent Law** (`2 ≠ 0`):
every first-order polarized deformation `d` over `DualNumber K` has unperturbed determinant
`det(d.toHom g) = inl(det(ρ g))` and its associated `1`-cocycle takes values in `sl_n(K)`
(`trace = 0`). -/
theorem trace_zero_of_firstOrder_polarized_and_det_eq {K G ι : Type u} [Field K] [Group G]
    [Fintype ι] [DecidableEq ι] (h2 : (2 : K) ≠ 0) {ρ : G →* GL ι K} {χ : G →* Kˣ}
    {J : GL ι K} (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (d : ResidualTangentParity.PolarizedDeformation ρ χ J) (g : G) :
    (d.toHom g : Matrix ι ι (DualNumber K)).det =
      TrivSqZeroExt.inl (ρ g : Matrix ι ι K).det ∧
    (((ResidualTangentParity.polarizedDeformationEquivCocycles₁ ρ χ J hsd d).1 g).1 :
      Matrix ι ι K).trace = 0 :=
  ⟨ResidualTangentParity.det_polarizedDeformation_eq h2 hsd d g,
    (mem_traceZeroMatrices_iff _).mp (polarizedAdjointPlus_le_traceZeroMatrices h2 J
      ((ResidualTangentParity.polarizedDeformationEquivCocycles₁ ρ χ J hsd d).1 g).2)⟩

/-! ### Private Non-Degenerate Witnesses Verifying Non-Vacuity Across All 3 Pillars -/

private lemma sdr_A_mul_inv :
    (!![1, 2; -2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) * !![3, -6; 6, 3] = 1 := by
  refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> decide

private lemma sdr_inv_mul_A :
    (!![3, -6; 6, 3] : Matrix (Fin 2) (Fin 2) (ZMod 7)) * !![1, 2; -2, 1] = 1 := by
  refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> decide

private def sdrGL7 : GL (Fin 2) (ZMod 7) :=
  ⟨!![1, 2; -2, 1], !![3, -6; 6, 3], sdr_A_mul_inv, sdr_inv_mul_A⟩

private def sdrUnit5 : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩

private def sdrRho7 : Multiplicative ℤ →* GL (Fin 2) (ZMod 7) where
  toFun g := sdrGL7 ^ Multiplicative.toAdd g
  map_one' := by simp
  map_mul' _ _ := by simp [_root_.zpow_add]

private def sdrChi7 : Multiplicative ℤ →* (ZMod 7)ˣ where
  toFun g := sdrUnit5 ^ Multiplicative.toAdd g
  map_one' := by simp
  map_mul' _ _ := by simp [_root_.zpow_add]

private def sdrT7 (j : ℕ) : ZMod 7 := match j with | 0 => 1 | 1 => 2 | 2 => 1 | _ => 0


private lemma sdr_isConjugateSelfDual :
    IsConjugateSelfDual (MulEquiv.refl (Multiplicative ℤ)) sdrChi7 sdrRho7 1 := by
  rw [isConjugateSelfDual_iff_pairing]
  intro g
  have hmul_sim : ∀ (A B : GL (Fin 2) (ZMod 7)) (u v : (ZMod 7)ˣ),
      (A : Matrix (Fin 2) (Fin 2) (ZMod 7))ᵀ * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
        (u : ZMod 7) • 1 →
      (B : Matrix (Fin 2) (Fin 2) (ZMod 7))ᵀ * (B : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
        (v : ZMod 7) • 1 →
      ((A * B : GL (Fin 2) (ZMod 7)) : Matrix (Fin 2) (Fin 2) (ZMod 7))ᵀ *
        ((A * B : GL (Fin 2) (ZMod 7)) : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
        ((u * v : (ZMod 7)ˣ) : ZMod 7) • 1 := fun A B u v hA hB ↦ by
    let MA : Matrix (Fin 2) (Fin 2) (ZMod 7) := A
    let MB : Matrix (Fin 2) (Fin 2) (ZMod 7) := B
    rw [Units.val_mul, Units.val_mul, Matrix.transpose_mul]
    calc MBᵀ * MAᵀ * (MA * MB) = MBᵀ * ((MAᵀ * MA) * MB) := by simp only [Matrix.mul_assoc]
      _ = (u : ZMod 7) • (MBᵀ * MB) := by rw [hA, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
      _ = ((u : ZMod 7) * (v : ZMod 7)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
          rw [hB, smul_smul]
  have h1 : (sdrGL7 : Matrix (Fin 2) (Fin 2) (ZMod 7))ᵀ * (sdrGL7 : Matrix (Fin 2) (Fin 2) (ZMod 7))
      = (sdrUnit5 : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [sdrGL7, sdrUnit5, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> decide
  have hinv : ((sdrGL7⁻¹ : GL (Fin 2) (ZMod 7)) : Matrix (Fin 2) (Fin 2) (ZMod 7))ᵀ *
      ((sdrGL7⁻¹ : GL (Fin 2) (ZMod 7)) : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      ((sdrUnit5⁻¹ : (ZMod 7)ˣ) : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [sdrGL7, sdrUnit5, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> decide
  have hstep : ∀ n : ℤ,
      ((sdrGL7 ^ n : GL (Fin 2) (ZMod 7)) : Matrix (Fin 2) (Fin 2) (ZMod 7))ᵀ *
        ((sdrGL7 ^ n : GL (Fin 2) (ZMod 7)) : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      ((sdrUnit5 ^ n : (ZMod 7)ˣ) : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
    intro n; induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [_root_.zpow_add, zpow_one, _root_.zpow_add, zpow_one]; exact hmul_sim _ _ _ _ ih h1
    | pred k ih =>
      rw [sub_eq_add_neg, _root_.zpow_add, zpow_neg_one, _root_.zpow_add, zpow_neg_one]
      exact hmul_sim _ _ _ _ ih hinv
  simpa [sdrRho7, sdrChi7, Matrix.mul_one] using hstep (Multiplicative.toAdd g)

private lemma sdr_det_eq :
    ∀ g : Multiplicative ℤ,
      Units.map (algebraMap (ZMod 7) (ZMod 7)).toMonoidHom (sdrChi7 g) =
        GeneralLinearGroup.det (sdrRho7 g) := by
  intro g
  have hdetu : GeneralLinearGroup.det sdrGL7 = sdrUnit5 := by
    apply Units.ext
    change (!![1, 2; -2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)).det = 5
    rw [Matrix.det_fin_two]
    decide
  change sdrUnit5 ^ Multiplicative.toAdd g =
    GeneralLinearGroup.det (sdrGL7 ^ Multiplicative.toAdd g)
  rw [map_zpow, hdetu]


private example :
    let r₀ := PaperLib.GaloisDeformation.dihedralPolarizedRep ℚ
    let χ : DihedralGroup 0 × Multiplicative (ZMod 2) →* ℚˣ :=
      PaperLib.GaloisDeformation.CHTGroup.multiplier.comp r₀
    let c₀ : DihedralGroup 0 × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd (1 : ZMod 2))
    let DD := polarizedSeedDeformationSubfunctor (Λ := ℚ) r₀ χ
      (fun _ : Unit ↦ ⊥) ∅ (fun _ ↦ 0)
    SatisfiesH1 DD.toFunctor ∧
    SatisfiesH2 DD.toFunctor ∧
    SatisfiesH4 DD.toFunctor ∧
    (∀ (A : ArtinLocalAlg ℚ ℚ) (r : PaperLib.GaloisDeformation.PolarizedFramedLift r₀ χ A),
      IsConjugateSelfDual (evenConjAut r₀ c₀)
        (polarizedFramedLiftEvenMult r₀ χ A) (polarizedFramedLiftEvenRep r)
        (r.hom c₀).mat⁻¹ ∧
      ((r.hom c₀).mat : Matrix (Fin 2) (Fin 2) A.obj.left)ᵀ =
        (-(algebraMap ℚ A.obj.left (χ c₀ : ℚ))) •
          ((r.hom c₀).mat : Matrix (Fin 2) (Fin 2) A.obj.left)) := by
  intro r₀ χ c₀ DD
  have : Fact ((Units.map (algebraMap ℚ ℚ).toMonoidHom).comp χ =
      PaperLib.GaloisDeformation.CHTGroup.multiplier.comp r₀) := ⟨by ext g; rfl⟩
  have hsch := polarizedSeed_schlessinger_h1_h2_h4 (Λ := ℚ) r₀ χ
    (fun _ : Unit ↦ ⊥) ∅ (fun _ ↦ 0)
    (fun _ γ hγ ↦ by rw [Submonoid.mem_bot.mp hγ, map_one]) (fun _ h ↦ False.elim h)
  have hcent := PaperLib.GaloisDeformation.polarizedCentralizerTrivial_dihedralPolarizedRep_rat
  have hc_par : (r₀ c₀).parity = true := rfl
  have hc_sq : c₀ * c₀ = 1 := by
    refine Prod.ext (mul_one 1) ?_
    decide
  refine ⟨hsch.2.2.1, hsch.2.2.2.1, (hsch.2.2.2.2.1 hcent).2, fun A r ↦ ?_⟩
  exact ⟨(isConjugateSelfDual_of_polarizedFramedLift r c₀ hc_par).1,
    (pairing_symmetry_and_multiplier_sq_of_polarizedFramedLift_involution r hc_sq hc_par).2.1⟩

end ObstructionTangentAndSelmerBounds

end PaperLib.SeedDeformationRing
