module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.CWComplex.Classical.Finite
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic

import Mathlib.Data.ZMod.Basic
import PaperLib.AlgebraicTopology.CellComplex.CombinatorialTower
import PaperLib.AlgebraicTopology.CellComplex.PresentationModel
import PaperLib.AlgebraicTopology.CellComplex.PresentationTwistedH2
import PaperLib.AlgebraicTopology.CellComplex.TwistedFoxLoops
import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
import TauCeti.AlgebraicTopology.ClassifyingSpace.LocalCoefficients
import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex
import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Exact
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Rank-One Character Local Systems and Twisted $H_2$-Nonvanishing for Finite $2$-Complexes

This module defines the canonical rank-one representation `PaperLib.characterRep` associated to a
multiplicative character $\rho : G \to R^\times$, the object-wise twisted $H_2$-nonvanishing
predicate `PaperLib.HasTwistedH2Nonvanishing`, and proves unconditionally under standard Lean
axioms that for every finite path-connected Hausdorff $2$-dimensional CW complex $Z$ with
basepoint $z_0$ and every complex character $\rho : \pi_1(Z, z_0) \to \mathbb{C}^\times$
nontrivial on a finite-order element of $\pi_1(Z, z_0)$, the second twisted singular homology
$H_2(Z; \mathbb{C}_\rho)$ is nonzero
(`PaperLib.hasTwistedH2Nonvanishing_of_finite_twoComplex` and
`PaperLib.not_isZero_twistedHomology_two_of_finite_twoComplex`).

It also establishes sufficiency for torsion-free and simply connected fundamental groups and
separating `[Nontrivial]` witnesses:
every path-connected space with torsion-free fundamental group (in particular every simply
connected space such as $S^2$) satisfies `PaperLib.HasTwistedH2Nonvanishing`, whereas the
classifying space $B(\mathbb{Z}/2)$ fails `PaperLib.HasTwistedH2Nonvanishing` because
$H_2(B(\mathbb{Z}/2); \mathbb{C}_\rho) \cong H_2(\mathbb{Z}/2; \mathbb{C}_\rho) = 0$,
demonstrating sharpness of the $2$-complex hypothesis.

## Main declarations

* `PaperLib.characterRep`, `PaperLib.characterRep_def`, `PaperLib.characterRep_apply`,
  `PaperLib.characterRep_one`, `PaperLib.characterRep_comp`: rank-one representation on $R$
  associated to a character $\rho : G \to R^\times$.
* `PaperLib.HasTwistedH2Nonvanishing`, `PaperLib.hasTwistedH2Nonvanishing_def`,
  `PaperLib.hasTwistedH2Nonvanishing_of_torsionFree`,
  `PaperLib.hasTwistedH2Nonvanishing_of_simplyConnected`: object-wise twisted $H_2$-nonvanishing
  predicate and unconditional sufficiency for torsion-free and simply connected spaces.
* `PaperLib.hasTwistedH2Nonvanishing_of_finite_twoComplex`,
  `PaperLib.not_isZero_twistedHomology_two_of_finite_twoComplex`: unconditional twisted
  $H_2$-nonvanishing theorems for finite path-connected Hausdorff $2$-complexes.
* `PaperLib.exists_nontrivial_hasTwistedH2Nonvanishing`,
  `PaperLib.exists_nontrivial_not_hasTwistedH2Nonvanishing`: separating `[Nontrivial]` positive
  and negative witnesses ($S^2$ and $B(\mathbb{Z}/2)$).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set TauCeti Topology Topology.RelCWComplex
open TauCeti.LocalCoefficientSystem

universe u v

namespace PaperLib

section CharacterRep

variable {R : Type u} [CommRing R] {G : Type v} [Group G]

/-- The rank-one representation of a group `G` on `R` associated to a multiplicative character
`ρ : G →* Rˣ`, where `g ∈ G` acts by multiplication by `ρ g`. -/
def characterRep (ρ : G →* Rˣ) : Representation R G R :=
  Representation.ofLinearCharacter ρ

/-- Defining equation of `PaperLib.characterRep`. -/
theorem characterRep_def (ρ : G →* Rˣ) (g : G) :
    characterRep ρ g = LinearMap.mulLeft R (ρ g : R) :=
  LinearMap.ext fun r ↦ Representation.ofLinearCharacter_apply ρ g r

/-- Evaluation of `PaperLib.characterRep` on a group element and scalar. -/
@[simp, grind =]
theorem characterRep_apply (ρ : G →* Rˣ) (g : G) (r : R) :
    characterRep ρ g r = (ρ g : R) * r :=
  Representation.ofLinearCharacter_apply ρ g r

/-- The trivial character induces the trivial representation on `R`. -/
@[simp]
theorem characterRep_one :
    characterRep (1 : G →* Rˣ) = Representation.trivial R G R :=
  Representation.ofLinearCharacter_one

/-- Pullback of `PaperLib.characterRep` along a monoid homomorphism `φ : H →* G`. -/
@[simp]
theorem characterRep_comp {H : Type*} [Group H] (ρ : G →* Rˣ) (φ : H →* G) :
    (characterRep ρ).comp φ = characterRep (ρ.comp φ) :=
  Representation.ofLinearCharacter_comp ρ φ

end CharacterRep

section TwistedH2Predicate

/-- Object-wise twisted $H_2$-nonvanishing property at a basepoint `z₀` of a path-connected space
`Z`: for every complex character $\rho : \pi_1(Z, z_0) \to \mathbb{C}^\times$ nontrivial on some
finite-order element $g \in \pi_1(Z, z_0)$, the second twisted singular homology
$H_2(Z; \mathbb{C}_\rho)$ is nonzero.

Note: `Z : Type` is fixed at universe `0` because `TauCeti.LocalCoefficientSystem.twistedHomology`
requires the space universe `u₂` and coefficient fiber universe `u₃` to satisfy `u₂ ≤ u₃`, and
`ℂ : Type 0` forces `u₃ = 0`. -/
def HasTwistedH2Nonvanishing (Z : Type) [TopologicalSpace Z] [PathConnectedSpace Z] (z₀ : Z) :
    Prop :=
  ∀ ρ : FundamentalGroup Z z₀ →* ℂˣ,
    (∃ g : FundamentalGroup Z z₀, IsOfFinOrder g ∧ ρ g ≠ 1) →
    ¬ IsZero
      ((TauCeti.LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
        (characterRep ρ)).twistedHomology 2)

/-- Defining equivalence of `PaperLib.HasTwistedH2Nonvanishing`. -/
theorem hasTwistedH2Nonvanishing_def (Z : Type) [TopologicalSpace Z] [PathConnectedSpace Z]
    (z₀ : Z) :
    HasTwistedH2Nonvanishing Z z₀ ↔
      ∀ ρ : FundamentalGroup Z z₀ →* ℂˣ,
        (∃ g : FundamentalGroup Z z₀, IsOfFinOrder g ∧ ρ g ≠ 1) →
        ¬ IsZero
          ((TauCeti.LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
            (characterRep ρ)).twistedHomology 2) := by
  unfold HasTwistedH2Nonvanishing
  rfl

/-- Every path-connected space whose fundamental group at `z₀` is torsion-free satisfies
`PaperLib.HasTwistedH2Nonvanishing`. -/
theorem hasTwistedH2Nonvanishing_of_torsionFree {Z : Type} [TopologicalSpace Z]
    [PathConnectedSpace Z] (z₀ : Z)
    (htf : ∀ g : FundamentalGroup Z z₀, IsOfFinOrder g → g = 1) :
    HasTwistedH2Nonvanishing Z z₀ := by
  rw [hasTwistedH2Nonvanishing_def]
  intro ρ ⟨g, hfin, hne⟩
  exact absurd (by rw [htf g hfin, map_one]) hne

/-- Every simply connected space satisfies `PaperLib.HasTwistedH2Nonvanishing`. -/
theorem hasTwistedH2Nonvanishing_of_simplyConnected {Z : Type} [TopologicalSpace Z]
    [SimplyConnectedSpace Z] (z₀ : Z) :
    HasTwistedH2Nonvanishing Z z₀ :=
  hasTwistedH2Nonvanishing_of_torsionFree z₀ fun g _ ↦ Subsingleton.elim g 1

/-- **Twisted $H_2$-nonvanishing for finite $2$-complexes**: every finite path-connected Hausdorff
$2$-dimensional CW complex `Z` with basepoint `z₀` satisfies
`PaperLib.HasTwistedH2Nonvanishing Z z₀`. -/
theorem hasTwistedH2Nonvanishing_of_finite_twoComplex
    (Z : Type) [TopologicalSpace Z] [T2Space Z] [CWComplex (@univ Z)]
    [RelCWComplex.Finite (@univ Z)] [PathConnectedSpace Z] (z₀ : Z)
    (hdimZ : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (@univ Z) n)) :
    HasTwistedH2Nonvanishing Z z₀ := by
  rw [hasTwistedH2Nonvanishing_def]
  intro ρ ⟨g, hfin, hne⟩
  obtain ⟨S, _, R, hR, e, hred⟩ :=
    AlgebraicTopology.exists_finite_presentationComplex_twistedH2_reduction Z z₀ hdimZ
  refine hred ρ ?_
  let ρ₀ := ρ.comp e.symm.toMonoidHom
  let χ := AlgebraicTopology.presentationTwistedChar R ρ₀
  have hfin₀ : IsOfFinOrder (TauCeti.PresentationComplex.fundamentalGroupMulEquiv R (e g)) :=
    ((TauCeti.PresentationComplex.fundamentalGroupMulEquiv R).toMonoidHom.comp
      e.toMonoidHom).isOfFinOrder hfin
  have hne₀ : χ (TauCeti.PresentationComplex.fundamentalGroupMulEquiv R (e g)) ≠ 1 := by
    rw [AlgebraicTopology.presentationTwistedChar_ne_one_iff]
    simpa [ρ₀] using hne
  have hker :=
    AlgebraicTopology.exists_ne_zero_foxEval_kernel_of_isOfFinOrder R hR χ hfin₀ hne₀
  refine AlgebraicTopology.not_isZero_twistedHomology_two_presentationComplex_of_exists_foxKernel
    R hR ρ₀ ?_
  obtain ⟨c, hc0, hc⟩ := hker
  refine ⟨c, hc0, fun s ↦ ?_⟩
  simpa [AlgebraicTopology.charEvalRingHom_def, χ] using hc s

/-- For every finite path-connected Hausdorff $2$-dimensional CW complex `Z` with basepoint `z₀`
and every complex character $\rho : \pi_1(Z, z_0) \to \mathbb{C}^\times$ nontrivial on some
finite-order element $g \in \pi_1(Z, z_0)$, the second twisted singular homology
$H_2(Z; \mathbb{C}_\rho)$ is nonzero. -/
theorem not_isZero_twistedHomology_two_of_finite_twoComplex
    {Z : Type} [TopologicalSpace Z] [T2Space Z] [CWComplex (@univ Z)]
    [RelCWComplex.Finite (@univ Z)] [PathConnectedSpace Z] (z₀ : Z)
    (hdimZ : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (@univ Z) n))
    (ρ : FundamentalGroup Z z₀ →* ℂˣ)
    {g : FundamentalGroup Z z₀} (hfin : IsOfFinOrder g) (hne : ρ g ≠ 1) :
    ¬ IsZero
      ((TauCeti.LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
        (characterRep ρ)).twistedHomology 2) :=
  hasTwistedH2Nonvanishing_of_finite_twoComplex Z z₀ hdimZ ρ ⟨g, hfin, hne⟩

end TwistedH2Predicate

section Witnesses

/-- Concrete `[Nontrivial]` positive witness for `PaperLib.HasTwistedH2Nonvanishing`, given by the
$2$-sphere $S^2$. -/
theorem exists_nontrivial_hasTwistedH2Nonvanishing :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : PathConnectedSpace Z) (z₀ : Z),
      Nontrivial Z ∧ HasTwistedH2Nonvanishing Z z₀ := by
  let S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have _ : SimplyConnectedSpace S2 := TauCeti.simplyConnectedSpace_sphere_euclideanSpace le_rfl
  let p₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let p₁ : S2 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hnt : Nontrivial S2 := ⟨⟨p₀, p₁, by
    intro h
    have h0 := congrArg (fun x : S2 ↦ x.1 0) h
    norm_num [p₀, p₁] at h0⟩⟩
  exact ⟨S2, inferInstance, inferInstance, p₀, hnt,
    hasTwistedH2Nonvanishing_of_simplyConnected p₀⟩

/-- The nontrivial sign character
$\chi : \mathrm{Multiplicative}(\mathbb{Z}/2) \to \mathbb{C}^\times$ sending the generator to
$-1$. -/
private def zmodTwoSignChar : Multiplicative (ZMod 2) →* ℂˣ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    have hg : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
      generalize Multiplicative.toAdd g = a
      fin_cases a
      · left; rfl
      · right; rfl
    have hh : Multiplicative.toAdd h = 0 ∨ Multiplicative.toAdd h = 1 := by
      generalize Multiplicative.toAdd h = b
      fin_cases b
      · left; rfl
      · right; rfl
    rcases hg with hg | hg <;> rcases hh with hh | hh <;>
      simp [hg, hh]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h2]

/-- Concrete `[Nontrivial]` negative witness for `PaperLib.HasTwistedH2Nonvanishing`, given by the
classifying space $B(\mathbb{Z}/2)$ equipped with the sign character: $\pi_1(B(\mathbb{Z}/2))
\cong \mathbb{Z}/2$ has an element of order $2$ with $\rho(g) = -1 \ne 1$, yet
$H_2(B(\mathbb{Z}/2); \mathbb{C}_\rho) \cong H_2(\mathbb{Z}/2; \mathbb{C}_\rho) = 0$. This
shows that the $2$-dimensionality hypothesis in
`PaperLib.hasTwistedH2Nonvanishing_of_finite_twoComplex` is sharp. -/
theorem exists_nontrivial_not_hasTwistedH2Nonvanishing :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : PathConnectedSpace Z) (z₀ : Z),
      Nontrivial Z ∧ ¬ HasTwistedH2Nonvanishing Z z₀ := by
  let G := Multiplicative (ZMod 2)
  let Z := TauCeti.classifyingSpace G
  let b₀ : Z := TauCeti.classifyingSpaceBasepoint G
  let pG : TopCat.of (TauCeti.universalGSpace G) ⟶ TopCat.of Z :=
    TopCat.ofHom ⟨TauCeti.classifyingSpaceProj G, TauCeti.continuous_classifyingSpaceProj G⟩
  let hG : IsQuotientCoveringMap pG G := TauCeti.isQuotientCoveringMap_classifyingSpaceProj G
  let e₀ : pG ⁻¹' {b₀} :=
    ⟨TauCeti.universalGSpaceBasepoint G, TauCeti.classifyingSpaceProj_universalGSpaceBasepoint G⟩
  let A : Rep.{0} ℂ G := Rep.of (characterRep zmodTwoSignChar)
  let L : TauCeti.LocalCoefficientSystem.{0, 0, 0} ℂ (TopCat.of Z) :=
    TauCeti.classifyingSpaceLocalSystem ℂ A
  let φ : FundamentalGroup Z b₀ ≃* G := TauCeti.classifyingSpaceFundamentalGroupMulEquiv G
  let ρ : FundamentalGroup Z b₀ →* ℂˣ := zmodTwoSignChar.comp φ.toMonoidHom
  -- First show `IsZero (L.twistedHomology 2)` via `H₂(BG; A) ≅ H₂(G, A) = 0`.
  have hunit : IsUnit (Nat.card G : ℂ) := by
    have hcard : Nat.card G = 2 := by
      change Nat.card (Multiplicative (ZMod 2)) = 2
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [hcard]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hsub_grp : Subsingleton (groupHomology A 2) :=
    groupHomology.subsingleton_of_isUnit_natCard A hunit 1
  have hzero_grp : IsZero (groupHomology A 2) :=
    ModuleCat.isZero_iff_subsingleton.mpr hsub_grp
  have hzero_L : IsZero (L.twistedHomology 2) :=
    hzero_grp.of_iso (classifyingSpaceTwistedHomologyIsoGroupHomology ℂ A 2)
  -- Next identify `LocalCoefficientSystem.ofRepresentation b₀ (characterRep ρ)` with `L`.
  let fIso := hG.associatedLocalSystemFiberIso (x := FundamentalGroupoid.mk b₀) ℂ A e₀
  have hmono (γ : FundamentalGroup Z b₀) (c : ℂ) :
      fIso.hom.hom (monodromyRepresentation L b₀ γ (fIso.inv.hom c)) = characterRep ρ γ c := by
    rw [monodromyRepresentation_apply,
      IsQuotientCoveringMap.associatedLocalSystemFiberIso_inv_apply]
    change fIso.hom.hom
        ((hG.associatedLocalSystem ℂ A).map γ.asHom
          (Rep.coinvariantsTensorMk A (Rep.of (hG.fiberRepresentation ℂ b₀)) c
            (Finsupp.single e₀ 1))) = characterRep ρ γ c
    rw [IsQuotientCoveringMap.associatedLocalSystem_map_coinvariantsTensorMk,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    dsimp only [fIso]
    rw [IsQuotientCoveringMap.associatedLocalSystemFiberIso_hom_coinvariantsTensorMk, one_smul]
    have hmon_eq :
        (hG.isCoveringMap.monodromy γ.asHom e₀ : universalGSpace G) =
          (φ γ)⁻¹ • e₀.1 := by
      have h := (classifyingSpaceFundamentalGroupMulEquiv_apply_eq_iff (γ := γ) (g := φ γ)).mp rfl
      simpa [hG, e₀, smul_universalGSpaceBasepoint] using h
    have hfib : hG.fiberEquivGroup e₀ (hG.isCoveringMap.monodromy γ.asHom e₀) = (φ γ)⁻¹ :=
      (hG.fiberEquivGroup_eq_iff e₀ _ _).mpr hmon_eq
    rw [hfib, inv_inv]
    simp [A, ρ]
  let isoRep : LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) b₀ (characterRep ρ) ≅
      LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) b₀
        (monodromyRepresentation L b₀) :=
    NatIso.ofComponents (fun _ ↦ fIso.symm) fun {y z} p ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
      change fIso.inv.hom
          ((LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) b₀
            (characterRep ρ)).map p c) =
        (LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) b₀
          (monodromyRepresentation L b₀)).map p (fIso.inv.hom c)
      have h1 := LocalCoefficientSystem.ofRepresentation_map_apply (X := TopCat.of Z) b₀
        (characterRep ρ) p c
      have h2 := LocalCoefficientSystem.ofRepresentation_map_apply (X := TopCat.of Z) b₀
        (monodromyRepresentation L b₀) p (fIso.inv.hom c)
      rw [h1, h2]
      apply (ModuleCat.mono_iff_injective fIso.hom).mp inferInstance
      let γp : FundamentalGroup Z b₀ :=
        FundamentalGroup.fromArrow
          (LocalCoefficientSystem.pathFromBase (X := TopCat.of Z) b₀ y ≫ p ≫
            inv (LocalCoefficientSystem.pathFromBase (X := TopCat.of Z) b₀ z))
      have hcancel : fIso.hom.hom (fIso.inv.hom (characterRep ρ γp c)) = characterRep ρ γp c :=
        congrArg (fun m : ModuleCat.of ℂ A ⟶ ModuleCat.of ℂ A ↦ m.hom (characterRep ρ γp c))
          fIso.inv_hom_id
      exact hcancel.trans (hmono γp c).symm
  let isoL : LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) b₀ (characterRep ρ) ≅ L :=
    isoRep ≪≫ LocalCoefficientSystem.ofRepresentationMonodromyIso (X := TopCat.of Z) b₀ L
  have hzero_ofRep :
      IsZero ((LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) b₀
        (characterRep ρ)).twistedHomology 2) := by
    let hIsoH :
        (LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) b₀
          (characterRep ρ)).twistedHomology 2 ≅ L.twistedHomology 2 :=
      { hom := LocalCoefficientSystem.twistedHomologyCoefficientMap isoL.hom 2
        inv := LocalCoefficientSystem.twistedHomologyCoefficientMap isoL.inv 2
        hom_inv_id := by
          rw [← LocalCoefficientSystem.twistedHomologyCoefficientMap_comp, isoL.hom_inv_id,
            LocalCoefficientSystem.twistedHomologyCoefficientMap_id]
        inv_hom_id := by
          rw [← LocalCoefficientSystem.twistedHomologyCoefficientMap_comp, isoL.inv_hom_id,
            LocalCoefficientSystem.twistedHomologyCoefficientMap_id] }
    exact hzero_L.of_iso hIsoH
  -- Produce the order-2 element `g ∈ π₁(BG, b₀)` with `ρ g = -1 ≠ 1`.
  let g : FundamentalGroup Z b₀ := φ.symm (Multiplicative.ofAdd (1 : ZMod 2))
  have hg_fin : IsOfFinOrder g := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨2, by decide, ?_⟩
    apply φ.injective
    rw [map_pow, MulEquiv.apply_symm_apply, φ.map_one]
    change Multiplicative.ofAdd ((2 : ℕ) • (1 : ZMod 2)) = Multiplicative.ofAdd 0
    decide
  have hg_ne : ρ g ≠ 1 := by
    have hρg : ρ g = -1 := by
      change zmodTwoSignChar (φ (φ.symm (Multiplicative.ofAdd (1 : ZMod 2)))) = -1
      rw [MulEquiv.apply_symm_apply]
      change (if (1 : ZMod 2) = 0 then (1 : ℂˣ) else -1) = -1
      simp
    rw [hρg]
    intro h
    have hval := congrArg Units.val h
    norm_num at hval
  have hnt : Nontrivial Z := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hsub : Subsingleton (FundamentalGroup Z b₀) := inferInstance
    have hg1 : g = 1 := hsub.elim g 1
    exact hg_ne (by rw [hg1, map_one])
  exact ⟨Z, inferInstance, inferInstance, b₀, hnt, fun hH2 ↦
    hH2 ρ ⟨g, hg_fin, hg_ne⟩ hzero_ofRep⟩

end Witnesses

end PaperLib
