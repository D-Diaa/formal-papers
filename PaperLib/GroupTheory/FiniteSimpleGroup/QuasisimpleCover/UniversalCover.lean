module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.GroupExtension.SchurMultiplier

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Canonical Universal Quasisimple Schur Covers

Theory (under standard Lean axioms) of Hopf's canonical universal quasisimple Schur cover
$\widetilde{T} = [F, F] / [F, R]$ of a nonabelian simple group $T$, built on
`PaperLib.GroupTheory.FiniteSimpleGroup.Basic` and
`PaperLib.GroupTheory.GroupExtension.SchurMultiplier`:

- Universality and stem centrality across arbitrary target universes.
- Quasisimplicity, center identification $\ker(\pi_T) = Z(\widetilde{T}) \simeq M(T)$ via both
  Schur transgression and Hopf's formula, and presentation independence over $T$.
- Classification of quasisimple central covers $E / Z(E) \simeq T$ by unique central subgroups
  $K \le Z(\widetilde{T})$.
- Finiteness and cardinality formula $|\widetilde{T}| = |M(T)| \cdot |T|$, together with concrete
  witnesses under standard Lean axioms on $\mathrm{SL}_2(\mathbb{F}_q)$ and $A_5$.

## Main declarations

- `Group.UniversalQuasisimpleCover`, `Group.universalQuasisimpleCoverProj`,
  `Group.isUniversalCentralExtension_universalQuasisimpleCoverProj`,
  `Group.instIsQuasisimpleUniversalQuasisimpleCover`, `Group.ker_universalQuasisimpleCoverProj`,
  `Group.universalQuasisimpleCoverQuotientCenterEquiv`,
  `Group.schurMultiplierMulEquivCenterUniversalCover`,
  `Group.hopfCenterUniversalQuasisimpleCoverEquiv`,
  `Group.existsUnique_centralCover_mulEquiv_universalQuasisimpleCover`.
- `Group.universalQuasisimpleCoverLift`, `Group.existsUnique_universalQuasisimpleCover_hom_comp_eq`,
  `Group.universalQuasisimpleCoverQuotientKerLiftEquiv`,
  `Group.existsUnique_central_ker_quotientEquiv_of_isQuasisimple`,
  `Group.instFiniteUniversalQuasisimpleCover`, `Group.natCard_universalQuasisimpleCover`,
  `Matrix.SpecialLinearGroup.isQuasisimple_fin_two_of_four_le_natCard`,
  `Group.isQuasisimple_and_finite_universalCover_alternatingGroup_fin_five`,
  `Group.exists_finite_isQuasisimple_center_ne_bot`.
-/

@[expose] public section

open scoped commutatorElement

universe u v w

/-! ### 1. Canonical Universal Quasisimple Schur Covers -/

section UniversalQuasisimpleCover

/-- The *canonical universal quasisimple cover* $\widetilde{T} = [F, F] / [F, R]$ of a group $T$,
defined as the commutator central cover `MonoidHom.CentralCover` of the canonical free presentation
`FreeGroup.prod : FreeGroup T →* T` with kernel $R = \ker(\mathrm{prod})$. -/
def Group.UniversalQuasisimpleCover (T : Type u) [Group T] : Type u :=
  (FreeGroup.prod : FreeGroup T →* T).CentralCover

/-- Definitional equality unfolding `Group.UniversalQuasisimpleCover`. -/
theorem Group.universalQuasisimpleCover_def (T : Type u) [Group T] :
    Group.UniversalQuasisimpleCover T = (FreeGroup.prod : FreeGroup T →* T).CentralCover := rfl

namespace Group

/-- Group structure on `Group.UniversalQuasisimpleCover T`. -/
instance instGroupUniversalQuasisimpleCover (T : Type u) [Group T] :
    Group (Group.UniversalQuasisimpleCover T) :=
  inferInstanceAs (Group (FreeGroup.prod : FreeGroup T →* T).CentralCover)

end Group

/-- Canonical projection $\pi_T \colon \widetilde{T} \to T$ from `Group.UniversalQuasisimpleCover T`
onto $T$ (when $T$ is perfect) induced by `FreeGroup.prod`. -/
noncomputable def Group.universalQuasisimpleCoverProj (T : Type u) [Group T] :
    Group.UniversalQuasisimpleCover T →* T :=
  MonoidHom.CentralCover.projection FreeGroup.prod

/-- Definitional equality unfolding `Group.universalQuasisimpleCoverProj`. -/
theorem Group.universalQuasisimpleCoverProj_def (T : Type u) [Group T] :
    Group.universalQuasisimpleCoverProj T = MonoidHom.CentralCover.projection FreeGroup.prod := rfl

/-- Evaluation of $\pi_T \colon \widetilde{T} \to T$ on a coset representative in
$[F, F] / [F, R]$. -/
@[simp, grind =]
theorem Group.universalQuasisimpleCoverProj_mk {T : Type u} [Group T]
    (x : commutator (FreeGroup T)) :
    Group.universalQuasisimpleCoverProj T
      (MonoidHom.CentralCover.mk (FreeGroup.prod : FreeGroup T →* T) x) =
      FreeGroup.prod (x : FreeGroup T) :=
  MonoidHom.CentralCover.projection_mk FreeGroup.prod x

section SimpleCoverProps
variable (T : Type u) [Group T] [Group.IsNonabelianSimple T]

/-- For a nonabelian simple group $T$, $\pi_T \colon \widetilde{T} \to T$ is a universal central
extension with respect to central extensions in any target universe `w`. -/
theorem Group.isUniversalCentralExtension_universalQuasisimpleCoverProj :
    (Group.universalQuasisimpleCoverProj T).IsUniversalCentralExtension.{w} :=
  MonoidHom.CentralCover.isUniversalCentralExtension_projection
    FreeGroup.prod FreeGroup.prod_surjective

/-- For a nonabelian simple group $T$, $\pi_T \colon \widetilde{T} \to T$ is a central extension. -/
theorem Group.isCentralExtension_universalQuasisimpleCoverProj :
    (Group.universalQuasisimpleCoverProj T).IsCentralExtension :=
  (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, u} T).isCentralExtension

/-- For a nonabelian simple group $T$, $\pi_T \colon \widetilde{T} \to T$ is a stem central
extension. -/
theorem Group.isStemExtension_universalQuasisimpleCoverProj :
    (Group.universalQuasisimpleCoverProj T).IsStemExtension :=
  (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, u} T).isStemExtension

/-- For a nonabelian simple group $T$, $\pi_T \colon \widetilde{T} \to T$ is surjective. -/
theorem Group.universalQuasisimpleCoverProj_surjective :
    Function.Surjective (Group.universalQuasisimpleCoverProj T) :=
  (Group.isCentralExtension_universalQuasisimpleCoverProj T).surjective

namespace Group
variable {T}

/-- The universal quasisimple cover $\widetilde{T}$ of a nonabelian simple group $T$ is perfect. -/
instance instIsPerfectUniversalQuasisimpleCover :
    Group.IsPerfect (Group.UniversalQuasisimpleCover T) :=
  (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, u} T).isPerfect

/-- The universal quasisimple cover $\widetilde{T}$ of a nonabelian simple group $T$ is
quasisimple. -/
instance instIsQuasisimpleUniversalQuasisimpleCover :
    Group.IsQuasisimple (Group.UniversalQuasisimpleCover T) :=
  (Group.isStemExtension_universalQuasisimpleCoverProj T).isQuasisimple_of_isSimpleGroup
    Group.IsNonabelianSimple.not_isMulCommutative

end Group

/-- The kernel of $\pi_T \colon \widetilde{T} \to T$ equals the center $Z(\widetilde{T})$. -/
@[simp]
theorem Group.ker_universalQuasisimpleCoverProj :
    (Group.universalQuasisimpleCoverProj T).ker =
      Subgroup.center (Group.UniversalQuasisimpleCover T) :=
  (Group.isCentralExtension_universalQuasisimpleCoverProj T).ker_eq_center_of_center_eq_bot
    Group.IsNonabelianSimple.center_eq_bot

/-- Canonical isomorphism $\widetilde{T} / Z(\widetilde{T}) \simeq^* T$ induced by $\pi_T$. -/
noncomputable def Group.universalQuasisimpleCoverQuotientCenterEquiv :
    Group.UniversalQuasisimpleCover T ⧸ Subgroup.center (Group.UniversalQuasisimpleCover T) ≃* T :=
  (QuotientGroup.quotientMulEquivOfEq (Group.ker_universalQuasisimpleCoverProj T).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (Group.universalQuasisimpleCoverProj T)
      (Group.universalQuasisimpleCoverProj_surjective T))

/-- Definitional equality unfolding `Group.universalQuasisimpleCoverQuotientCenterEquiv`. -/
theorem Group.universalQuasisimpleCoverQuotientCenterEquiv_def :
    Group.universalQuasisimpleCoverQuotientCenterEquiv T =
      (QuotientGroup.quotientMulEquivOfEq (Group.ker_universalQuasisimpleCoverProj T).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective (Group.universalQuasisimpleCoverProj T)
          (Group.universalQuasisimpleCoverProj_surjective T)) := rfl

/-- Evaluation of `Group.universalQuasisimpleCoverQuotientCenterEquiv` on a coset
$[x] \in \widetilde{T} / Z(\widetilde{T})$. -/
@[simp, grind =]
theorem Group.universalQuasisimpleCoverQuotientCenterEquiv_mk
    (x : Group.UniversalQuasisimpleCover T) :
    Group.universalQuasisimpleCoverQuotientCenterEquiv T
      (x : Group.UniversalQuasisimpleCover T ⧸
        Subgroup.center (Group.UniversalQuasisimpleCover T)) =
      Group.universalQuasisimpleCoverProj T x := rfl

/-- Canonical multiplicative isomorphism $\mathrm{Multiplicative}(M(T)) \simeq^* Z(\widetilde{T})$
between the Schur multiplier of $T$ and the center of $\widetilde{T}$ via Schur transgression. -/
noncomputable def Group.schurMultiplierMulEquivCenterUniversalCover :
    Multiplicative (Group.SchurMultiplier T) ≃*
      Subgroup.center (Group.UniversalQuasisimpleCover T) :=
  ((Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, u}
      T).schurTransgressionEquiv).trans
    (MulEquiv.subgroupCongr (Group.ker_universalQuasisimpleCoverProj T))

/-- Definitional equality unfolding `Group.schurMultiplierMulEquivCenterUniversalCover`. -/
theorem Group.schurMultiplierMulEquivCenterUniversalCover_def :
    Group.schurMultiplierMulEquivCenterUniversalCover T =
      ((Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, u}
          T).schurTransgressionEquiv).trans
        (MulEquiv.subgroupCongr (Group.ker_universalQuasisimpleCoverProj T)) := rfl

/-- Coercion to $\widetilde{T}$ of `Group.schurMultiplierMulEquivCenterUniversalCover`. -/
@[simp]
theorem Group.coe_schurMultiplierMulEquivCenterUniversalCover
    (m : Multiplicative (Group.SchurMultiplier T)) :
    (Group.schurMultiplierMulEquivCenterUniversalCover T m : Group.UniversalQuasisimpleCover T) =
      ((Group.isCentralExtension_universalQuasisimpleCoverProj T).schurTransgression m :
        Group.UniversalQuasisimpleCover T) := by
  rw [Group.schurMultiplierMulEquivCenterUniversalCover_def]; simp

/-- **Hopf's formula for $Z(\widetilde{T})$**: $(R \cap [F, F]) / [F, R] \simeq^* Z(\widetilde{T})$
for the canonical free presentation $1 \to R \to F \to T \to 1$. -/
noncomputable def Group.hopfCenterUniversalQuasisimpleCoverEquiv :
    ↥((FreeGroup.prod (α := T)).ker ⊓ commutator (FreeGroup T)) ⧸
        (⁅(⊤ : Subgroup (FreeGroup T)), (FreeGroup.prod (α := T)).ker⁆).subgroupOf
          ((FreeGroup.prod (α := T)).ker ⊓ commutator (FreeGroup T)) ≃*
      Subgroup.center (Group.UniversalQuasisimpleCover T) :=
  (MonoidHom.CentralCover.quotientEquivKerProjection (FreeGroup.prod (α := T))).trans
    (MulEquiv.subgroupCongr (G := Group.UniversalQuasisimpleCover T)
      (Group.ker_universalQuasisimpleCoverProj T))

/-- Definitional equality unfolding `Group.hopfCenterUniversalQuasisimpleCoverEquiv`. -/
theorem Group.hopfCenterUniversalQuasisimpleCoverEquiv_def :
    Group.hopfCenterUniversalQuasisimpleCoverEquiv T =
      (MonoidHom.CentralCover.quotientEquivKerProjection (FreeGroup.prod (α := T))).trans
        (MulEquiv.subgroupCongr (G := Group.UniversalQuasisimpleCover T)
          (Group.ker_universalQuasisimpleCoverProj T)) := rfl

/-- Coercion to $\widetilde{T}$ of Hopf's isomorphism on a coset in
$(R \cap [F, F]) / [F, R]$. -/
@[simp]
theorem Group.coe_hopfCenterUniversalQuasisimpleCoverEquiv_mk
    (x : ↥((FreeGroup.prod (α := T)).ker ⊓ commutator (FreeGroup T))) :
    (Group.hopfCenterUniversalQuasisimpleCoverEquiv T
      (QuotientGroup.mk x) : Group.UniversalQuasisimpleCover T) =
      MonoidHom.CentralCover.mk (FreeGroup.prod : FreeGroup T →* T)
        (Subgroup.inclusion inf_le_right x) :=
  MonoidHom.CentralCover.coe_quotientEquivKerProjection_mk (FreeGroup.prod (α := T)) x

/-- **Hopf's formula for the Schur multiplier**: $(R \cap [F, F]) / [F, R] \simeq^*
\mathrm{Multiplicative}(M(T))$ for any nonabelian simple group $T$. -/
noncomputable def Group.hopfMulEquivSchurMultiplier :
    ↥((FreeGroup.prod (α := T)).ker ⊓ commutator (FreeGroup T)) ⧸
        (⁅(⊤ : Subgroup (FreeGroup T)), (FreeGroup.prod (α := T)).ker⁆).subgroupOf
          ((FreeGroup.prod (α := T)).ker ⊓ commutator (FreeGroup T)) ≃*
      Multiplicative (Group.SchurMultiplier T) :=
  (Group.hopfCenterUniversalQuasisimpleCoverEquiv T).trans
    (Group.schurMultiplierMulEquivCenterUniversalCover T).symm

end SimpleCoverProps

section PresentationIndependence
variable {T : Type u} [Group T] [Group.IsNonabelianSimple T] {X : Type v} {π : FreeGroup X →* T}

/-- Canonical isomorphism $[F', F'] / [F', R'] \simeq^* \widetilde{T}$ over $T$ from any free
presentation $\pi \colon \mathrm{FreeGroup}(X) \twoheadrightarrow T$. -/
noncomputable def Group.centralCoverMulEquivUniversalQuasisimpleCover
    (hπ : Function.Surjective π) : π.CentralCover ≃* Group.UniversalQuasisimpleCover T :=
  (MonoidHom.CentralCover.isUniversalCentralExtension_projection π hπ).mulEquiv
    (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v} T)

/-- Definitional equality unfolding `Group.centralCoverMulEquivUniversalQuasisimpleCover`. -/
theorem Group.centralCoverMulEquivUniversalQuasisimpleCover_def (hπ : Function.Surjective π) :
    Group.centralCoverMulEquivUniversalQuasisimpleCover hπ =
      (MonoidHom.CentralCover.isUniversalCentralExtension_projection π hπ).mulEquiv
        (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v} T) := rfl

/-- Compatibility of `Group.centralCoverMulEquivUniversalQuasisimpleCover` with projections onto
$T$. -/
@[simp]
theorem Group.comp_centralCoverMulEquivUniversalQuasisimpleCover (hπ : Function.Surjective π) :
    (Group.universalQuasisimpleCoverProj T).comp
      (Group.centralCoverMulEquivUniversalQuasisimpleCover hπ :
        π.CentralCover →* Group.UniversalQuasisimpleCover T) =
      MonoidHom.CentralCover.projection π :=
  (MonoidHom.CentralCover.isUniversalCentralExtension_projection π hπ).comp_mulEquiv
    (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v} T)

/-- Pointwise compatibility of `Group.centralCoverMulEquivUniversalQuasisimpleCover` with the
projections onto $T$. -/
@[simp]
theorem Group.universalQuasisimpleCoverProj_centralCoverMulEquiv (hπ : Function.Surjective π)
    (u : π.CentralCover) :
    Group.universalQuasisimpleCoverProj T
      (Group.centralCoverMulEquivUniversalQuasisimpleCover hπ u) =
      MonoidHom.CentralCover.projection π u :=
  DFunLike.congr_fun (Group.comp_centralCoverMulEquivUniversalQuasisimpleCover hπ) u

/-- **Presentation independence of $\widetilde{T}$**: for any surjective homomorphism
$\pi \colon \mathrm{FreeGroup}(X) \to T$, the commutator cover $\pi.\mathrm{CentralCover}$ is
uniquely isomorphic to $\widetilde{T}$ over $T$. -/
theorem Group.existsUnique_centralCover_mulEquiv_universalQuasisimpleCover
    (hπ : Function.Surjective π) :
    ∃! e : π.CentralCover ≃* Group.UniversalQuasisimpleCover T,
      (Group.universalQuasisimpleCoverProj T).comp e.toMonoidHom =
        MonoidHom.CentralCover.projection π :=
  (MonoidHom.CentralCover.isUniversalCentralExtension_projection π hπ).existsUnique_mulEquiv_comp_eq
    (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v} T)

end PresentationIndependence

section QuasisimpleClassification

namespace Group

namespace IsQuasisimple

/-- The central quotient $E / Z(E)$ of any quasisimple group $E$ is a nonabelian simple group. -/
instance instIsNonabelianSimpleQuotientCenter (E : Type*) [Group E]
    [Group.IsQuasisimple E] : Group.IsNonabelianSimple (E ⧸ Subgroup.center E) :=
  ⟨Group.IsQuasisimple.not_isMulCommutative_quotient_center⟩

end IsQuasisimple

end Group

/-- Induced central projection $q_\alpha = \alpha \circ \mathrm{mk} \colon E \to T$ attached to an
isomorphism $\alpha \colon E / Z(E) \simeq^* T$. -/
def Group.IsQuasisimple.centralQuotientHom {E : Type v} [Group E] {T : Type u} [Group T]
    (α : E ⧸ Subgroup.center E ≃* T) : E →* T :=
  α.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center E))

/-- Definitional equality unfolding `Group.IsQuasisimple.centralQuotientHom`. -/
theorem Group.IsQuasisimple.centralQuotientHom_def {E : Type v} [Group E] {T : Type u} [Group T]
    (α : E ⧸ Subgroup.center E ≃* T) :
    Group.IsQuasisimple.centralQuotientHom α =
      α.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center E)) := rfl

/-- Evaluation of `Group.IsQuasisimple.centralQuotientHom α` at an element `x : E`. -/
@[simp, grind =]
theorem Group.IsQuasisimple.centralQuotientHom_apply {E : Type v} [Group E] {T : Type u} [Group T]
    (α : E ⧸ Subgroup.center E ≃* T) (x : E) :
    Group.IsQuasisimple.centralQuotientHom α x = α (x : E ⧸ Subgroup.center E) := rfl

/-- The kernel of `Group.IsQuasisimple.centralQuotientHom α` is the center $Z(E)$. -/
@[simp]
theorem Group.IsQuasisimple.ker_centralQuotientHom {E : Type v} [Group E] {T : Type u} [Group T]
    (α : E ⧸ Subgroup.center E ≃* T) :
    (Group.IsQuasisimple.centralQuotientHom α).ker = Subgroup.center E := by
  rw [Group.IsQuasisimple.centralQuotientHom_def,
    MonoidHom.ker_comp_of_injective _ _ α.injective, QuotientGroup.ker_mk']

/-- For a quasisimple group $E$ and isomorphism $\alpha \colon E / Z(E) \simeq^* T$, the induced
projection $q_\alpha \colon E \to T$ is a stem central extension of $T$. -/
theorem Group.IsQuasisimple.isStemExtension_centralQuotientHom {E : Type v} [Group E]
    [Group.IsQuasisimple E] {T : Type u} [Group T] (α : E ⧸ Subgroup.center E ≃* T) :
    (Group.IsQuasisimple.centralQuotientHom α).IsStemExtension := by
  refine MonoidHom.isStemExtension_iff.mpr
    ⟨α.surjective.comp (QuotientGroup.mk'_surjective _), ?_, ?_⟩
  · rw [Group.IsQuasisimple.ker_centralQuotientHom]
  · rw [Group.IsPerfect.commutator_eq_top (G := E)]; exact le_top

section LiftOverSimple
variable {T : Type u} [Group T] [Group.IsNonabelianSimple T]
  {E : Type v} [Group E] [Group.IsQuasisimple E] (α : E ⧸ Subgroup.center E ≃* T)

/-- The canonical surjective central homomorphism $\varphi \colon \widetilde{T} \to E$ lifting
$\alpha \colon E / Z(E) \simeq^* T$. -/
noncomputable def Group.universalQuasisimpleCoverLift :
    Group.UniversalQuasisimpleCover T →* E :=
  (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v} T).lift
    (Group.IsQuasisimple.isStemExtension_centralQuotientHom α).toIsCentralExtension

/-- Definitional equality unfolding `Group.universalQuasisimpleCoverLift`. -/
theorem Group.universalQuasisimpleCoverLift_def :
    Group.universalQuasisimpleCoverLift α =
      (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v} T).lift
        (Group.IsQuasisimple.isStemExtension_centralQuotientHom α).toIsCentralExtension := rfl

/-- Compatibility of `Group.universalQuasisimpleCoverLift α` with projections to $T$. -/
@[simp]
theorem Group.comp_universalQuasisimpleCoverLift :
    (Group.IsQuasisimple.centralQuotientHom α).comp (Group.universalQuasisimpleCoverLift α) =
      Group.universalQuasisimpleCoverProj T :=
  (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v} T).comp_lift
    (Group.IsQuasisimple.isStemExtension_centralQuotientHom α).toIsCentralExtension

/-- Pointwise compatibility of `Group.universalQuasisimpleCoverLift α` with projections to $T$. -/
@[simp]
theorem Group.apply_universalQuasisimpleCoverLift (x : Group.UniversalQuasisimpleCover T) :
    α (Group.universalQuasisimpleCoverLift α x : E ⧸ Subgroup.center E) =
      Group.universalQuasisimpleCoverProj T x :=
  DFunLike.congr_fun (Group.comp_universalQuasisimpleCoverLift α) x

/-- Uniqueness of the homomorphism $\varphi \colon \widetilde{T} \to E$ lifting $\alpha$. -/
theorem Group.universalQuasisimpleCoverLift_unique {φ : Group.UniversalQuasisimpleCover T →* E}
    (hφ : (Group.IsQuasisimple.centralQuotientHom α).comp φ =
      Group.universalQuasisimpleCoverProj T) :
    φ = Group.universalQuasisimpleCoverLift α :=
  (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v} T).lift_unique
    (Group.IsQuasisimple.isStemExtension_centralQuotientHom α).toIsCentralExtension hφ

/-- Existence and uniqueness of $\varphi \colon \widetilde{T} \to E$ lifting $\alpha$. -/
theorem Group.existsUnique_universalQuasisimpleCover_hom_comp_eq :
    ∃! φ : Group.UniversalQuasisimpleCover T →* E,
      (Group.IsQuasisimple.centralQuotientHom α).comp φ = Group.universalQuasisimpleCoverProj T :=
  ⟨Group.universalQuasisimpleCoverLift α, Group.comp_universalQuasisimpleCoverLift α,
    fun _ hφ ↦ Group.universalQuasisimpleCoverLift_unique α hφ⟩

/-- The canonical lift $\varphi \colon \widetilde{T} \to E$ to any quasisimple cover is
surjective. -/
theorem Group.universalQuasisimpleCoverLift_surjective :
    Function.Surjective (Group.universalQuasisimpleCoverLift α) :=
  (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v}
    T).lift_surjective_of_isStemExtension
    (Group.IsQuasisimple.isStemExtension_centralQuotientHom α)

/-- The kernel of $\varphi \colon \widetilde{T} \to E$ is a central subgroup of $\widetilde{T}$. -/
theorem Group.ker_universalQuasisimpleCoverLift_le_center :
    (Group.universalQuasisimpleCoverLift α).ker ≤
      Subgroup.center (Group.UniversalQuasisimpleCover T) :=
  Group.ker_universalQuasisimpleCoverProj T ▸
    (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v} T).ker_lift_le_ker
      (Group.IsQuasisimple.isStemExtension_centralQuotientHom α).toIsCentralExtension

/-- Canonical isomorphism $\widetilde{T} / \ker(\varphi) \simeq^* E$ over $T$. -/
noncomputable def Group.universalQuasisimpleCoverQuotientKerLiftEquiv :
    (Group.UniversalQuasisimpleCover T ⧸ (Group.universalQuasisimpleCoverLift α).ker) ≃* E :=
  (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v} T).quotientKerLiftEquiv
    (Group.IsQuasisimple.isStemExtension_centralQuotientHom α)

/-- Definitional equality unfolding `Group.universalQuasisimpleCoverQuotientKerLiftEquiv`. -/
theorem Group.universalQuasisimpleCoverQuotientKerLiftEquiv_def :
    Group.universalQuasisimpleCoverQuotientKerLiftEquiv α =
      (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v}
        T).quotientKerLiftEquiv (Group.IsQuasisimple.isStemExtension_centralQuotientHom α) := rfl

/-- Action of `Group.universalQuasisimpleCoverQuotientKerLiftEquiv α` on a coset in
$\widetilde{T} / \ker(\varphi)$. -/
@[simp]
theorem Group.universalQuasisimpleCoverQuotientKerLiftEquiv_mk
    (x : Group.UniversalQuasisimpleCover T) :
    Group.universalQuasisimpleCoverQuotientKerLiftEquiv α
      (x : Group.UniversalQuasisimpleCover T ⧸ (Group.universalQuasisimpleCoverLift α).ker) =
      Group.universalQuasisimpleCoverLift α x :=
  (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v} T).quotientKerLiftEquiv_mk
    (Group.IsQuasisimple.isStemExtension_centralQuotientHom α) x

/-- Compatibility of `Group.universalQuasisimpleCoverQuotientKerLiftEquiv α` with projections to
$T$. -/
@[simp]
theorem Group.comp_universalQuasisimpleCoverQuotientKerLiftEquiv :
    (Group.IsQuasisimple.centralQuotientHom α).comp
      (Group.universalQuasisimpleCoverQuotientKerLiftEquiv α :
        (Group.UniversalQuasisimpleCover T ⧸ (Group.universalQuasisimpleCoverLift α).ker) →* E) =
      QuotientGroup.lift (Group.universalQuasisimpleCoverLift α).ker
        (Group.universalQuasisimpleCoverProj T)
        ((Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v} T).ker_lift_le_ker
          (Group.IsQuasisimple.isStemExtension_centralQuotientHom α).toIsCentralExtension) :=
  (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v}
    T).comp_quotientKerLiftEquiv (Group.IsQuasisimple.isStemExtension_centralQuotientHom α)

/-- **Classification of quasisimple central extensions of $T$**: for every quasisimple group $E$
with $\alpha \colon E / Z(E) \simeq^* T$, $K = \ker(\varphi)$ is the unique central subgroup
$K \le Z(\widetilde{T})$ admitting an isomorphism $\psi \colon \widetilde{T} / K \simeq^* E$ over
$T$. -/
theorem Group.existsUnique_central_ker_quotientEquiv_of_isQuasisimple :
    ∃! K : Subgroup (Group.UniversalQuasisimpleCover T),
      ∃ hK : K ≤ Subgroup.center (Group.UniversalQuasisimpleCover T),
        have := Subgroup.normal_of_le_center hK
        ∃ ψ : (Group.UniversalQuasisimpleCover T ⧸ K) ≃* E,
          (Group.IsQuasisimple.centralQuotientHom α).comp ψ.toMonoidHom =
            QuotientGroup.lift K (Group.universalQuasisimpleCoverProj T)
              ((Group.ker_universalQuasisimpleCoverProj T).symm ▸ hK) := by
  refine ⟨(Group.universalQuasisimpleCoverLift α).ker,
    ⟨Group.ker_universalQuasisimpleCoverLift_le_center α,
      Group.universalQuasisimpleCoverQuotientKerLiftEquiv α,
      Group.comp_universalQuasisimpleCoverQuotientKerLiftEquiv α⟩, ?_⟩
  rintro K ⟨hK, ψ, hψ⟩
  let _ : K.Normal := Subgroup.normal_of_le_center hK
  exact (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, v}
    T).eq_ker_lift_of_quotientEquiv (Group.IsQuasisimple.isStemExtension_centralQuotientHom α)
    ((Group.ker_universalQuasisimpleCoverProj T).symm ▸ hK) ψ hψ

end LiftOverSimple
end QuasisimpleClassification

section FinitenessAndWitnesses

/-- Order identity $|\widetilde{T}| = |M(T)| \cdot |T|$ for any nonabelian simple group $T$
(with `Nat.card = 0` when infinite). -/
theorem Group.natCard_universalQuasisimpleCover (T : Type u) [Group T]
    [Group.IsNonabelianSimple T] :
    Nat.card (Group.UniversalQuasisimpleCover T) =
      Nat.card (Group.SchurMultiplier T) * Nat.card T :=
  (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, u}
    T).card_eq_card_schurMultiplier_mul_card

namespace Group

/-- For any finite nonabelian simple group $T$, its universal quasisimple cover $\widetilde{T}$ is
finite (with $M(T)$ finite via `Group.SchurMultiplier.instFinite`). -/
instance instFiniteUniversalQuasisimpleCover (T : Type u) [Group T]
    [Group.IsNonabelianSimple T] [Finite T] :
    Finite (Group.UniversalQuasisimpleCover T) :=
  (Group.isUniversalCentralExtension_universalQuasisimpleCoverProj.{u, u} T).finite

end Group

/-- For any finite nonabelian simple group $T$, $|\widetilde{T}| > 0$. -/
theorem Group.natCard_universalQuasisimpleCover_pos (T : Type u) [Group T]
    [Group.IsNonabelianSimple T] [Finite T] :
    0 < Nat.card (Group.UniversalQuasisimpleCover T) :=
  Nat.card_pos

/-- Every quasisimple group $E$ with central quotient isomorphic to a finite group $T$ is finite. -/
theorem Group.IsQuasisimple.finite_of_quotientCenterEquiv {T : Type u} [Group T] [Finite T]
    {E : Type v} [Group E] [Group.IsQuasisimple E] (α : E ⧸ Subgroup.center E ≃* T) :
    Finite E := by
  have : Group.IsNonabelianSimple T := Group.IsNonabelianSimple.of_mulEquiv α
  exact (Group.IsQuasisimple.isStemExtension_centralQuotientHom α).finite

/-- For any quasisimple cover $E$ with $E / Z(E) \simeq^* T$, $|Z(E)| \mid |M(T)|$. -/
theorem Group.IsQuasisimple.natCard_center_dvd_schurMultiplier {T : Type u} [Group T]
    {E : Type v} [Group E] [Group.IsQuasisimple E] (α : E ⧸ Subgroup.center E ≃* T) :
    Nat.card ↥(Subgroup.center E) ∣ Nat.card (Group.SchurMultiplier T) := by
  have : Group.IsNonabelianSimple T := Group.IsNonabelianSimple.of_mulEquiv α
  rw [← Group.IsQuasisimple.ker_centralQuotientHom α]
  exact (Group.IsQuasisimple.isStemExtension_centralQuotientHom α).card_ker_dvd_card_schurMultiplier

/-- Over any field $F$ with $|F| \ge 4$, $\mathrm{SL}_2(F)$ is a quasisimple group covering the
nonabelian simple group $\mathrm{PSL}_2(F)$. -/
theorem Matrix.SpecialLinearGroup.isQuasisimple_fin_two_of_four_le_natCard {F : Type*} [Field F]
    (hF : 4 ≤ Nat.card F) :
    Group.IsQuasisimple (Matrix.SpecialLinearGroup (Fin 2) F) :=
  ⟨⟨Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard hF⟩,
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard hF⟩

/-- Concrete `[Nontrivial]` witness: the universal quasisimple cover $\widetilde{A_5}$ of $A_5$ is
a finite nontrivial quasisimple group of order $|M(A_5)| \cdot 60$. -/
theorem Group.isQuasisimple_and_finite_universalCover_alternatingGroup_fin_five :
    Nontrivial (Group.UniversalQuasisimpleCover ↥(alternatingGroup (Fin 5))) ∧
      Group.IsQuasisimple (Group.UniversalQuasisimpleCover ↥(alternatingGroup (Fin 5))) ∧
      Finite (Group.UniversalQuasisimpleCover ↥(alternatingGroup (Fin 5))) ∧
      Nat.card (Group.UniversalQuasisimpleCover ↥(alternatingGroup (Fin 5))) =
        Nat.card (Group.SchurMultiplier ↥(alternatingGroup (Fin 5))) *
          Nat.card ↥(alternatingGroup (Fin 5)) :=
  ⟨inferInstance, inferInstance, inferInstance,
    Group.natCard_universalQuasisimpleCover ↥(alternatingGroup (Fin 5))⟩

/-- Concrete `[Nontrivial]` witness of a finite quasisimple group with nontrivial center (hence not
simple): $\mathrm{SL}_2(\mathbb{F}_5)$ is finite and quasisimple with
$Z(\mathrm{SL}_2(\mathbb{F}_5)) \neq \bot$. -/
theorem Group.exists_finite_isQuasisimple_center_ne_bot :
    ∃ (E : Type) (_ : Group E),
      Finite E ∧ Group.IsQuasisimple E ∧ Subgroup.center E ≠ ⊥ ∧ ¬ IsSimpleGroup E := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 5 1
  have hcard : Nat.card F = 5 := GaloisField.card 5 1 one_ne_zero
  have hQ : Group.IsQuasisimple (Matrix.SpecialLinearGroup (Fin 2) F) :=
    Matrix.SpecialLinearGroup.isQuasisimple_fin_two_of_four_le_natCard (by omega)
  have hcen : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ≠ ⊥ := by
    intro hbot
    have hmem : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) := by
      rw [Subgroup.mem_center_iff]; intro g; ext i j; simp
    rw [hbot, Subgroup.mem_bot] at hmem
    have h00 : (-1 : F) = 1 := congrFun (congrFun (congrArg Subtype.val hmem) 0) 0
    have h2 : ((2 : ℕ) : F) = 0 := by
      have hadd := congrArg (· + (1 : F)) h00.symm
      rw [neg_add_cancel, one_add_one_eq_two] at hadd
      exact (Nat.cast_two (R := F)).trans hadd
    have hdvd : 5 ∣ 2 := (CharP.cast_eq_zero_iff F 5 2).mp h2
    omega
  refine ⟨Matrix.SpecialLinearGroup (Fin 2) F, inferInstance, inferInstance, hQ, hcen, fun _ ↦ ?_⟩
  have : Group.IsNonabelianSimple (Matrix.SpecialLinearGroup (Fin 2) F) :=
    ⟨Group.IsPerfect.not_isMulCommutative (Matrix.SpecialLinearGroup (Fin 2) F)⟩
  exact hcen Group.IsNonabelianSimple.center_eq_bot

end FinitenessAndWitnesses
end UniversalQuasisimpleCover
