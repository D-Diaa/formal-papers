module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.FreeGroup.ResiduallyP
import TauCeti.GroupTheory.Solvable

/-!
# Residually Solvable Groups, Solvable Residuals, and Finite-Index Solvable Extensions

This module develops the theory of residually solvable groups
(`PaperLib.Group.IsResiduallySolvable`) and residually finite-solvable groups
(`PaperLib.Group.IsResiduallyFiniteSolvable`), the solvable residual
(`PaperLib.Group.solvableResidual`) and its universal maximal residually solvable quotient,
the residual finite-solvability of free groups of arbitrary rank (via `TauCeti`'s residual
$2$-finiteness theorem), finite-index solvable-quotient extensions, and concrete `[Nontrivial]`
positive and negative witnesses. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Group.IsResiduallySolvable`: a group `G` is residually solvable if every
  non-identity element lies outside some normal subgroup with solvable quotient.
* `PaperLib.Group.IsResiduallyFiniteSolvable`: a group `G` is residually finite-solvable if every
  non-identity element lies outside some finite-index normal subgroup with solvable quotient.
* `PaperLib.Group.solvableResidual`: the intersection of all normal subgroups of `G` with solvable
  quotient.
* `PaperLib.Group.liftSolvableResidual`: universal descent of a homomorphism into a residually
  solvable group through `G ⧸ PaperLib.Group.solvableResidual G`.
* `PaperLib.Group.quotientSolvableResidualEquivOfSurjective`: canonical isomorphism
  `H ⧸ PaperLib.Group.solvableResidual H ≃* G` induced by a surjection `π : H →* G` onto a
  residually solvable group with `π.ker ≤ PaperLib.Group.solvableResidual H`.

## Main results

* `PaperLib.Group.isResiduallySolvable_iff`,
  `PaperLib.Group.isResiduallySolvable_iff_forall_exists_hom`,
  `PaperLib.Group.isResiduallyFiniteSolvable_iff`,
  `PaperLib.Group.isResiduallyFiniteSolvable_iff_forall_exists_hom`:
  quotient and homomorphism characterizations of residual solvability and residual
  finite-solvability.
* `PaperLib.Group.IsResiduallySolvable.of_injective`,
  `PaperLib.Group.IsResiduallyFiniteSolvable.of_injective`,
  `PaperLib.Group.IsResiduallySolvable.instSubgroup`,
  `PaperLib.Group.IsResiduallyFiniteSolvable.instSubgroup`,
  `PaperLib.Group.IsResiduallySolvable.instPi`,
  `PaperLib.Group.IsResiduallyFiniteSolvable.instPi`,
  `PaperLib.Group.isResiduallySolvable_congr`,
  `PaperLib.Group.isResiduallyFiniteSolvable_congr`:
  permanence under injective homomorphisms, subgroups, arbitrary direct products, and group
  isomorphisms.
* `PaperLib.Group.isResiduallySolvable_iff_solvableResidual_eq_bot`,
  `PaperLib.Group.instIsResiduallySolvableQuotientSolvableResidual`,
  `PaperLib.Group.existsUnique_monoidHom_comp_mk'_solvableResidual`,
  `PaperLib.Group.isResiduallySolvable_quotient_iff`,
  `PaperLib.Group.le_solvableResidual_of_le_commutator`,
  `PaperLib.Group.iInf_derivedSeries_le_solvableResidual`:
  universal property of the maximal residually solvable quotient, containment of perfect
  subgroups, and comparison with the intersection of the derived series.
* `PaperLib.FreeGroup.instIsResiduallyFiniteSolvable`,
  `PaperLib.FreeGroup.instIsResiduallySolvable`:
  free groups of arbitrary rank are residually finite-solvable and residually solvable.
* `PaperLib.Group.isResiduallyFiniteSolvable_of_normal_finiteIndex`,
  `PaperLib.Group.isResiduallySolvable_of_normal_finiteIndex`,
  `PaperLib.Group.isResiduallyFiniteSolvable_of_hom_finite_solvable_free_ker`:
  finite-index normal extensions of residually finite-solvable groups by finite solvable
  quotients remain residually finite-solvable.
* `PaperLib.FreeGroup.isResiduallyFiniteSolvable_fin_two`,
  `PaperLib.Group.solvableResidual_alternatingGroup_fin_five`,
  `PaperLib.Group.not_isResiduallySolvable_alternatingGroup_fin_five`,
  `PaperLib.Group.not_isResiduallyFiniteSolvable_alternatingGroup_fin_five`:
  concrete `[Nontrivial]` positive (`FreeGroup (Fin 2)`) and negative
  (`alternatingGroup (Fin 5)`) witnesses.

## References

* K. W. Gruenberg, "Residual Properties of Infinite Soluble Groups", *Proceedings of the London
  Mathematical Society* (3) 7 (1957), 29–62, doi:10.1112/plms/s3-7.1.29.
* J. C. Lennox and D. J. S. Robinson, *The Theory of Infinite Soluble Groups*, Oxford University
  Press, 2004, ISBN 9780198507284, doi:10.1093/acprof:oso/9780198507284.001.0001.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer, 1996,
  ISBN 9781461264439, doi:10.1007/978-1-4419-8594-1.
-/

public section

open scoped commutatorElement

namespace PaperLib

namespace Group

/-! ### Residually Solvable and Residually Finite-Solvable Groups -/

/-- A group `G` is residually solvable if every non-identity element lies outside some normal
subgroup whose quotient is solvable. -/
class IsResiduallySolvable (G : Type*) [Group G] : Prop where
  /-- Every non-identity element of `G` avoids a normal subgroup with solvable quotient. -/
  exists_normal_isSolvable_notMem :
    ∀ {g : G}, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), _root_.Group.IsSolvable (G ⧸ N) ∧ g ∉ N

/-- A group `G` is residually finite-solvable if every non-identity element lies outside some
finite-index normal subgroup whose quotient is solvable. -/
class IsResiduallyFiniteSolvable (G : Type*) [Group G] : Prop where
  /-- Every non-identity element of `G` avoids a finite-index normal subgroup with solvable
  quotient. -/
  exists_normal_finite_isSolvable_notMem :
    ∀ {g : G}, g ≠ 1 →
      ∃ (N : Subgroup G) (_ : N.Normal), N.FiniteIndex ∧ _root_.Group.IsSolvable (G ⧸ N) ∧ g ∉ N

/-- The solvable residual of `G`, defined as the intersection of all normal subgroups of `G` with
solvable quotient. -/
def solvableResidual (G : Type*) [Group G] : Subgroup G :=
  sInf {N : Subgroup G | ∃ _ : N.Normal, _root_.Group.IsSolvable (G ⧸ N)}

/-- Definitional unfolding of `PaperLib.Group.solvableResidual`. -/
theorem solvableResidual_def (G : Type*) [Group G] :
    solvableResidual G =
      sInf {N : Subgroup G | ∃ _ : N.Normal, _root_.Group.IsSolvable (G ⧸ N)} := by rfl

section BasicCharacterizations

private lemma ker_mk'_comp {G H : Type*} [Group G] [Group H] (f : G →* H) (N : Subgroup H)
    [N.Normal] : ((QuotientGroup.mk' N).comp f).ker = N.comap f := by
  ext x
  simp [MonoidHom.mem_ker, QuotientGroup.eq_one_iff]

private lemma isSolvable_quotient_comap {G H : Type*} [Group G] [Group H] (f : G →* H)
    (N : Subgroup H) [N.Normal] [_root_.Group.IsSolvable (H ⧸ N)] :
    _root_.Group.IsSolvable (G ⧸ N.comap f) := by
  have hsolker : _root_.Group.IsSolvable (G ⧸ ((QuotientGroup.mk' N).comp f).ker) :=
    _root_.Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective _)
  exact (QuotientGroup.quotientMulEquivOfEq (ker_mk'_comp f N)).isSolvable_congr.mp hsolker

private lemma finiteIndex_comap {G H : Type*} [Group G] [Group H] (f : G →* H)
    (N : Subgroup H) [N.Normal] [N.FiniteIndex] : (N.comap f).FiniteIndex := by
  have : Finite (H ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  exact (ker_mk'_comp f N) ▸ Subgroup.finiteIndex_ker ((QuotientGroup.mk' N).comp f)

/-- Characterization of `PaperLib.Group.IsResiduallySolvable` via normal subgroups with solvable
quotient. -/
theorem isResiduallySolvable_iff (G : Type*) [Group G] :
    IsResiduallySolvable G ↔
      ∀ g : G, g ≠ 1 →
        ∃ (N : Subgroup G) (_ : N.Normal), _root_.Group.IsSolvable (G ⧸ N) ∧ g ∉ N :=
  ⟨fun h _ hg ↦ h.exists_normal_isSolvable_notMem hg, fun h ↦ ⟨fun hg ↦ h _ hg⟩⟩

/-- A group `G` is residually solvable if and only if every non-identity element survives under some
homomorphism to a solvable group in the same universe. -/
theorem isResiduallySolvable_iff_forall_exists_hom.{u} (G : Type u) [Group G] :
    IsResiduallySolvable G ↔
      ∀ g : G, g ≠ 1 →
        ∃ (Q : Type u) (_ : Group Q) (_ : _root_.Group.IsSolvable Q) (φ : G →* Q), φ g ≠ 1 := by
  rw [isResiduallySolvable_iff]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · obtain ⟨N, hN, hsol, hgN⟩ := h g hg
    refine ⟨G ⧸ N, inferInstance, hsol, QuotientGroup.mk' N, ?_⟩
    rwa [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  · obtain ⟨Q, _, _, φ, hφ⟩ := h g hg
    exact ⟨φ.ker, inferInstance,
      _root_.Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective φ),
      by simpa [MonoidHom.mem_ker] using hφ⟩

/-- Characterization of `PaperLib.Group.IsResiduallyFiniteSolvable` via finite-index normal
subgroups with solvable quotient. -/
theorem isResiduallyFiniteSolvable_iff (G : Type*) [Group G] :
    IsResiduallyFiniteSolvable G ↔
      ∀ g : G, g ≠ 1 →
        ∃ (N : Subgroup G) (_ : N.Normal),
          N.FiniteIndex ∧ _root_.Group.IsSolvable (G ⧸ N) ∧ g ∉ N :=
  ⟨fun h _ hg ↦ h.exists_normal_finite_isSolvable_notMem hg, fun h ↦ ⟨fun hg ↦ h _ hg⟩⟩

/-- A group `G` is residually finite-solvable if and only if every non-identity element survives
under some homomorphism to a finite solvable group in the same universe. -/
theorem isResiduallyFiniteSolvable_iff_forall_exists_hom.{u} (G : Type u) [Group G] :
    IsResiduallyFiniteSolvable G ↔
      ∀ g : G, g ≠ 1 →
        ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (_ : _root_.Group.IsSolvable Q)
          (φ : G →* Q), φ g ≠ 1 := by
  rw [isResiduallyFiniteSolvable_iff]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · obtain ⟨N, hN, hfi, hsol, hgN⟩ := h g hg
    have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    refine ⟨G ⧸ N, inferInstance, inferInstance, hsol, QuotientGroup.mk' N, ?_⟩
    rwa [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  · obtain ⟨Q, _, _, _, φ, hφ⟩ := h g hg
    exact ⟨φ.ker, inferInstance, Subgroup.finiteIndex_ker φ,
      _root_.Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective φ),
      by simpa [MonoidHom.mem_ker] using hφ⟩

variable {G H : Type*} [Group G] [Group H]

/-- Every residually finite-solvable group is residually solvable. -/
instance (priority := 100) IsResiduallyFiniteSolvable.instIsResiduallySolvable
    [IsResiduallyFiniteSolvable G] : IsResiduallySolvable G where
  exists_normal_isSolvable_notMem hg :=
    let ⟨N, hN, _, hsol, hgN⟩ :=
      IsResiduallyFiniteSolvable.exists_normal_finite_isSolvable_notMem hg
    ⟨N, hN, hsol, hgN⟩

/-- Every residually finite-solvable group is residually finite. -/
scoped instance (priority := 100) IsResiduallyFiniteSolvable.instResiduallyFinite
    [IsResiduallyFiniteSolvable G] : _root_.Group.ResiduallyFinite G :=
  _root_.Group.residuallyFinite_iff_exists_finiteIndex.mpr fun _ hg ↦
    let ⟨N, _, hfi, _, hgN⟩ :=
      IsResiduallyFiniteSolvable.exists_normal_finite_isSolvable_notMem hg
    ⟨N, hfi, hgN⟩

/-- Every solvable group is residually solvable. -/
instance (priority := 100) IsSolvable.instIsResiduallySolvable [_root_.Group.IsSolvable G] :
    IsResiduallySolvable G where
  exists_normal_isSolvable_notMem hg :=
    ⟨⊥, inferInstance, inferInstance, by simpa [Subgroup.mem_bot] using hg⟩

/-- Every finite solvable group is residually finite-solvable. -/
instance (priority := 100) IsSolvable.instIsResiduallyFiniteSolvable
    [Finite G] [_root_.Group.IsSolvable G] : IsResiduallyFiniteSolvable G where
  exists_normal_finite_isSolvable_notMem hg :=
    ⟨⊥, inferInstance, Subgroup.finiteIndex_bot_iff.mpr inferInstance, inferInstance,
      by simpa [Subgroup.mem_bot] using hg⟩

/-- Any group admitting an injective homomorphism into a residually solvable group is residually
solvable. -/
theorem IsResiduallySolvable.of_injective [IsResiduallySolvable H] {f : G →* H}
    (hf : Function.Injective f) : IsResiduallySolvable G where
  exists_normal_isSolvable_notMem {g} hg := by
    have hfg : f g ≠ 1 := fun h1 ↦ hg (hf (h1.trans (map_one f).symm))
    obtain ⟨N, hN, hsol, hfgN⟩ := IsResiduallySolvable.exists_normal_isSolvable_notMem hfg
    exact ⟨N.comap f, hN.comap f, isSolvable_quotient_comap f N, hfgN⟩

/-- Any group admitting an injective homomorphism into a residually finite-solvable group is
residually finite-solvable. -/
theorem IsResiduallyFiniteSolvable.of_injective [IsResiduallyFiniteSolvable H] {f : G →* H}
    (hf : Function.Injective f) : IsResiduallyFiniteSolvable G where
  exists_normal_finite_isSolvable_notMem {g} hg := by
    have hfg : f g ≠ 1 := fun h1 ↦ hg (hf (h1.trans (map_one f).symm))
    obtain ⟨N, hN, hfi, hsol, hfgN⟩ :=
      IsResiduallyFiniteSolvable.exists_normal_finite_isSolvable_notMem hfg
    exact ⟨N.comap f, hN.comap f, finiteIndex_comap f N, isSolvable_quotient_comap f N, hfgN⟩

/-- Every subgroup of a residually solvable group is residually solvable. -/
instance IsResiduallySolvable.instSubgroup [IsResiduallySolvable G] (K : Subgroup G) :
    IsResiduallySolvable K :=
  IsResiduallySolvable.of_injective K.subtype_injective

/-- Every subgroup of a residually finite-solvable group is residually finite-solvable. -/
instance IsResiduallyFiniteSolvable.instSubgroup [IsResiduallyFiniteSolvable G] (K : Subgroup G) :
    IsResiduallyFiniteSolvable K :=
  IsResiduallyFiniteSolvable.of_injective K.subtype_injective

/-- Any indexed direct product of residually solvable groups is residually solvable. -/
instance IsResiduallySolvable.instPi {ι : Type*} {F : ι → Type*} [∀ i, Group (F i)]
    [∀ i, IsResiduallySolvable (F i)] : IsResiduallySolvable ((i : ι) → F i) where
  exists_normal_isSolvable_notMem {f} hf := by
    have hex : ∃ i : ι, f i ≠ 1 := by
      by_contra! hall
      exact hf (funext hall)
    obtain ⟨i, hfi⟩ := hex
    obtain ⟨N, hN, hsol, hfiN⟩ := IsResiduallySolvable.exists_normal_isSolvable_notMem hfi
    let π := Pi.evalMonoidHom F i
    exact ⟨N.comap π, hN.comap π, isSolvable_quotient_comap π N, hfiN⟩

/-- Any indexed direct product of residually finite-solvable groups is residually
finite-solvable. -/
instance IsResiduallyFiniteSolvable.instPi {ι : Type*} {F : ι → Type*} [∀ i, Group (F i)]
    [∀ i, IsResiduallyFiniteSolvable (F i)] : IsResiduallyFiniteSolvable ((i : ι) → F i) where
  exists_normal_finite_isSolvable_notMem {f} hf := by
    have hex : ∃ i : ι, f i ≠ 1 := by
      by_contra! hall
      exact hf (funext hall)
    obtain ⟨i, hfi⟩ := hex
    obtain ⟨N, hN, hfi_N, hsol, hfiN⟩ :=
      IsResiduallyFiniteSolvable.exists_normal_finite_isSolvable_notMem hfi
    let π := Pi.evalMonoidHom F i
    exact ⟨N.comap π, hN.comap π, finiteIndex_comap π N, isSolvable_quotient_comap π N, hfiN⟩

/-- Residual solvability is invariant under group isomorphism. -/
theorem isResiduallySolvable_congr (e : G ≃* H) :
    IsResiduallySolvable G ↔ IsResiduallySolvable H :=
  ⟨fun _ ↦ IsResiduallySolvable.of_injective (f := e.symm.toMonoidHom) e.symm.injective,
   fun _ ↦ IsResiduallySolvable.of_injective (f := e.toMonoidHom) e.injective⟩

/-- Residual finite-solvability is invariant under group isomorphism. -/
theorem isResiduallyFiniteSolvable_congr (e : G ≃* H) :
    IsResiduallyFiniteSolvable G ↔ IsResiduallyFiniteSolvable H :=
  ⟨fun _ ↦ IsResiduallyFiniteSolvable.of_injective (f := e.symm.toMonoidHom) e.symm.injective,
   fun _ ↦ IsResiduallyFiniteSolvable.of_injective (f := e.toMonoidHom) e.injective⟩

end BasicCharacterizations

/-! ### Solvable Residual and Universal Maximal Residually Solvable Quotient -/

section SolvableResidual

/-- The solvable residual of any group `G` is a normal subgroup. -/
instance solvableResidual_normal (G : Type*) [Group G] : (solvableResidual G).Normal := by
  rw [solvableResidual_def, sInf_eq_iInf]
  exact Subgroup.normal_iInf_normal fun _ ↦ Subgroup.normal_iInf_normal fun hN ↦ hN.1

/-- An element lies in `PaperLib.Group.solvableResidual G` if and only if it belongs to every
normal subgroup of `G` with solvable quotient. -/
theorem mem_solvableResidual_iff {G : Type*} [Group G] {g : G} :
    g ∈ solvableResidual G ↔
      ∀ (N : Subgroup G) [N.Normal], _root_.Group.IsSolvable (G ⧸ N) → g ∈ N := by
  rw [solvableResidual_def, Subgroup.mem_sInf]
  refine ⟨fun h N hN hsol ↦ h N ⟨hN, hsol⟩, fun h N ⟨hN, hsol⟩ ↦ h N hsol⟩

/-- Every normal subgroup of `G` with solvable quotient contains
`PaperLib.Group.solvableResidual G`. -/
theorem solvableResidual_le_of_isSolvable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [_root_.Group.IsSolvable (G ⧸ N)] : solvableResidual G ≤ N :=
  fun _ hg ↦ mem_solvableResidual_iff.mp hg N inferInstance

/-- Every homomorphism from `G` into a solvable group `Q` vanishes on
`PaperLib.Group.solvableResidual G`. -/
theorem solvableResidual_le_ker_of_isSolvable {G Q : Type*} [Group G] [Group Q]
    [_root_.Group.IsSolvable Q] (φ : G →* Q) : solvableResidual G ≤ φ.ker := by
  have : _root_.Group.IsSolvable (G ⧸ φ.ker) :=
    _root_.Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective φ)
  exact solvableResidual_le_of_isSolvable φ.ker

/-- An element lies in `PaperLib.Group.solvableResidual G` if and only if it is mapped to `1` by
every homomorphism from `G` into a solvable group in the same universe. -/
theorem mem_solvableResidual_iff_forall_hom.{u} {G : Type u} [Group G] {g : G} :
    g ∈ solvableResidual G ↔
      ∀ (Q : Type u) [Group Q] [_root_.Group.IsSolvable Q] (φ : G →* Q), φ g = 1 := by
  refine ⟨fun hg Q _ _ φ ↦ MonoidHom.mem_ker.mp (solvableResidual_le_ker_of_isSolvable φ hg),
    fun h ↦ mem_solvableResidual_iff.mpr fun N _ hsol ↦ ?_⟩
  exact (QuotientGroup.eq_one_iff g).mp (h (G ⧸ N) (QuotientGroup.mk' N))

/-- A group `G` is residually solvable if and only if its solvable residual is trivial. -/
@[grind =]
theorem isResiduallySolvable_iff_solvableResidual_eq_bot (G : Type*) [Group G] :
    IsResiduallySolvable G ↔ solvableResidual G = ⊥ := by
  rw [isResiduallySolvable_iff, Subgroup.eq_bot_iff_forall]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · by_contra hg1
    obtain ⟨N, hN, hsol, hgN⟩ := h g hg1
    exact hgN (mem_solvableResidual_iff.mp hg N hsol)
  · have hgnot : g ∉ solvableResidual G := fun hmem ↦ hg (h g hmem)
    rw [mem_solvableResidual_iff] at hgnot
    push Not at hgnot
    exact hgnot

private lemma exists_normal_quotient_notMem_of_le {G : Type*} [Group G] {N K : Subgroup G}
    [N.Normal] [hKnorm : K.Normal] (hNK : N ≤ K) (hKsol : _root_.Group.IsSolvable (G ⧸ K))
    {g : G} (hgK : g ∉ K) :
    ∃ (M : Subgroup (G ⧸ N)) (_ : M.Normal),
      _root_.Group.IsSolvable ((G ⧸ N) ⧸ M) ∧ (QuotientGroup.mk g : G ⧸ N) ∉ M := by
  let M : Subgroup (G ⧸ N) := K.map (QuotientGroup.mk' N)
  have hMnorm : M.Normal := hKnorm.map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have hMsol : _root_.Group.IsSolvable ((G ⧸ N) ⧸ M) :=
    (QuotientGroup.quotientQuotientEquivQuotient N K hNK).isSolvable_congr.mpr hKsol
  refine ⟨M, hMnorm, hMsol, fun hgM ↦ hgK ?_⟩
  obtain ⟨y, hyK, hyEq⟩ := hgM
  have hdiv : y⁻¹ * g ∈ N := QuotientGroup.eq.mp hyEq
  simpa [mul_inv_cancel_left] using K.mul_mem hyK (hNK hdiv)

/-- The quotient `G ⧸ PaperLib.Group.solvableResidual G` is residually solvable for every
group `G`. -/
instance instIsResiduallySolvableQuotientSolvableResidual (G : Type*) [Group G] :
    IsResiduallySolvable (G ⧸ solvableResidual G) where
  exists_normal_isSolvable_notMem {x} hx := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hgnot : g ∉ solvableResidual G := fun hmem ↦ hx ((QuotientGroup.eq_one_iff g).mpr hmem)
    rw [mem_solvableResidual_iff] at hgnot
    push Not at hgnot
    obtain ⟨N, hN, hsol, hgN⟩ := hgnot
    exact exists_normal_quotient_notMem_of_le (solvableResidual_le_of_isSolvable N) hsol hgN

/-- The intersection `⨅ n : ℕ, Subgroup.derivedSeries G n` of the derived series of `G` is
contained in `PaperLib.Group.solvableResidual G`. -/
theorem iInf_derivedSeries_le_solvableResidual (G : Type*) [Group G] :
    ⨅ n : ℕ, Subgroup.derivedSeries G n ≤ solvableResidual G := by
  intro g hg
  rw [mem_solvableResidual_iff]
  intro N hN hsol
  obtain ⟨n, hn⟩ := (_root_.Group.isSolvable_def (G ⧸ N)).mp hsol
  have hgn : g ∈ Subgroup.derivedSeries G n := Subgroup.mem_iInf.mp hg n
  have hmap : QuotientGroup.mk' N g ∈ Subgroup.derivedSeries (G ⧸ N) n :=
    Subgroup.map_derivedSeries_le_derivedSeries (QuotientGroup.mk' N) n ⟨g, hgn, rfl⟩
  rw [hn, Subgroup.mem_bot] at hmap
  exact (QuotientGroup.eq_one_iff g).mp hmap

variable {G H : Type*} [Group G] [Group H]

/-- Every homomorphism from `G` into a residually solvable group `Q` vanishes on
`PaperLib.Group.solvableResidual G`. -/
theorem solvableResidual_le_ker_of_isResiduallySolvable {Q : Type*} [Group Q]
    [IsResiduallySolvable Q] (φ : G →* Q) : solvableResidual G ≤ φ.ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  by_contra hφg
  obtain ⟨M, _, _, hφgM⟩ := IsResiduallySolvable.exists_normal_isSolvable_notMem hφg
  have hcomp : ((QuotientGroup.mk' M).comp φ) g = 1 :=
    MonoidHom.mem_ker.mp (solvableResidual_le_ker_of_isSolvable ((QuotientGroup.mk' M).comp φ) hg)
  exact hφgM ((QuotientGroup.eq_one_iff (φ g)).mp hcomp)

/-- Universal descent of a homomorphism `φ : G →* Q` into a residually solvable group `Q` through
the maximal residually solvable quotient `G ⧸ PaperLib.Group.solvableResidual G`. -/
def liftSolvableResidual {Q : Type*} [Group Q] [IsResiduallySolvable Q] (φ : G →* Q) :
    G ⧸ solvableResidual G →* Q :=
  QuotientGroup.lift (solvableResidual G) φ (solvableResidual_le_ker_of_isResiduallySolvable φ)

/-- Definitional unfolding of `PaperLib.Group.liftSolvableResidual`. -/
theorem liftSolvableResidual_def {Q : Type*} [Group Q] [IsResiduallySolvable Q] (φ : G →* Q) :
    liftSolvableResidual φ =
      QuotientGroup.lift (solvableResidual G) φ
        (solvableResidual_le_ker_of_isResiduallySolvable φ) := by rfl

/-- Evaluating `PaperLib.Group.liftSolvableResidual φ` on a coset `QuotientGroup.mk g` yields
`φ g`. -/
@[simp, grind =]
theorem liftSolvableResidual_mk {Q : Type*} [Group Q] [IsResiduallySolvable Q] (φ : G →* Q)
    (g : G) : liftSolvableResidual φ (QuotientGroup.mk g) = φ g := by rfl

/-- Composing `PaperLib.Group.liftSolvableResidual φ` with
`QuotientGroup.mk' (PaperLib.Group.solvableResidual G)` recovers `φ`. -/
@[simp, grind =]
theorem liftSolvableResidual_comp_mk' {Q : Type*} [Group Q] [IsResiduallySolvable Q] (φ : G →* Q) :
    (liftSolvableResidual φ).comp (QuotientGroup.mk' (solvableResidual G)) = φ :=
  MonoidHom.ext (liftSolvableResidual_mk φ)

/-- Universal property of the maximal residually solvable quotient: every homomorphism `φ : G →* Q`
into a residually solvable group `Q` factors uniquely through
`QuotientGroup.mk' (PaperLib.Group.solvableResidual G)`. -/
theorem existsUnique_monoidHom_comp_mk'_solvableResidual {Q : Type*} [Group Q]
    [IsResiduallySolvable Q] (φ : G →* Q) :
    ∃! ψ : G ⧸ solvableResidual G →* Q, ψ.comp (QuotientGroup.mk' (solvableResidual G)) = φ := by
  refine ⟨liftSolvableResidual φ, liftSolvableResidual_comp_mk' φ, fun ψ hψ ↦ ?_⟩
  ext g
  simpa using DFunLike.congr_fun hψ g

/-- If `N` is a normal subgroup of `G` with residually solvable quotient `G ⧸ N`, then
`PaperLib.Group.solvableResidual G ≤ N`. (The converse fails in general: a quotient of a
residually solvable group need not be residually solvable, as `FreeGroup (Fin 2)` surjects onto
`alternatingGroup (Fin 5)`.) -/
theorem solvableResidual_le_of_isResiduallySolvable_quotient (N : Subgroup G) [N.Normal]
    [IsResiduallySolvable (G ⧸ N)] : solvableResidual G ≤ N := by
  simpa [QuotientGroup.ker_mk'] using
    solvableResidual_le_ker_of_isResiduallySolvable (QuotientGroup.mk' N)

/-- For a normal subgroup `N` of `G`, the quotient `G ⧸ N` is residually solvable if and only if
`N` equals the intersection of all normal subgroups of `G` containing `N` with solvable quotient. -/
theorem isResiduallySolvable_quotient_iff (N : Subgroup G) [N.Normal] :
    IsResiduallySolvable (G ⧸ N) ↔
      sInf {K : Subgroup G | N ≤ K ∧ ∃ _ : K.Normal, _root_.Group.IsSolvable (G ⧸ K)} = N := by
  refine ⟨fun hRS ↦ le_antisymm ?_ (le_sInf fun K hK ↦ hK.1), fun hInf ↦ ?_⟩
  · intro g hg
    by_contra hgN
    have hqg : (QuotientGroup.mk g : G ⧸ N) ≠ 1 := fun h1 ↦
      hgN ((QuotientGroup.eq_one_iff g).mp h1)
    obtain ⟨M, hM, hMsol, hqgM⟩ := IsResiduallySolvable.exists_normal_isSolvable_notMem hqg
    let K : Subgroup G := M.comap (QuotientGroup.mk' N)
    have hNK : N ≤ K := by
      intro x hx
      change (QuotientGroup.mk x : G ⧸ N) ∈ M
      rw [(QuotientGroup.eq_one_iff x).mpr hx]
      exact M.one_mem
    have hKnorm : K.Normal := hM.comap (QuotientGroup.mk' N)
    have hKsol : _root_.Group.IsSolvable (G ⧸ K) :=
      isSolvable_quotient_comap (QuotientGroup.mk' N) M
    have hgK : g ∈ K := Subgroup.mem_sInf.mp hg K ⟨hNK, hKnorm, hKsol⟩
    exact hqgM hgK
  · rw [isResiduallySolvable_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hgN : g ∉ N := fun hmem ↦ hx ((QuotientGroup.eq_one_iff g).mpr hmem)
    rw [← hInf, Subgroup.mem_sInf] at hgN
    push Not at hgN
    obtain ⟨K, ⟨hNK, hKnorm, hKsol⟩, hgK⟩ := hgN
    exact exists_normal_quotient_notMem_of_le hNK hKsol hgK

/-- If `π : H →* G` is a surjective homomorphism onto a residually solvable group `G` whose kernel
is contained in `PaperLib.Group.solvableResidual H`, then
`π.ker = PaperLib.Group.solvableResidual H`. -/
theorem ker_eq_solvableResidual_of_surjective [IsResiduallySolvable G] {π : H →* G}
    (hker : π.ker ≤ solvableResidual H) : π.ker = solvableResidual H :=
  le_antisymm hker (solvableResidual_le_ker_of_isResiduallySolvable π)

/-- Under a surjective homomorphism `π : H →* G` onto a residually solvable group `G` with
`π.ker ≤ PaperLib.Group.solvableResidual H`, the maximal residually solvable quotient
`H ⧸ PaperLib.Group.solvableResidual H` is canonically isomorphic to `G`. -/
noncomputable def quotientSolvableResidualEquivOfSurjective [IsResiduallySolvable G] (π : H →* G)
    (hπ : Function.Surjective π) (hker : π.ker ≤ solvableResidual H) :
    H ⧸ solvableResidual H ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq (ker_eq_solvableResidual_of_surjective hker).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hπ)

/-- Definitional unfolding of `PaperLib.Group.quotientSolvableResidualEquivOfSurjective`. -/
theorem quotientSolvableResidualEquivOfSurjective_def [IsResiduallySolvable G] (π : H →* G)
    (hπ : Function.Surjective π) (hker : π.ker ≤ solvableResidual H) :
    quotientSolvableResidualEquivOfSurjective π hπ hker =
      (QuotientGroup.quotientMulEquivOfEq (ker_eq_solvableResidual_of_surjective hker).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective π hπ) := by rfl

/-- Evaluating `PaperLib.Group.quotientSolvableResidualEquivOfSurjective π hπ hker` on a coset
`QuotientGroup.mk h` yields `π h`. -/
@[simp, grind =]
theorem quotientSolvableResidualEquivOfSurjective_apply_mk [IsResiduallySolvable G] (π : H →* G)
    (hπ : Function.Surjective π) (hker : π.ker ≤ solvableResidual H) (h : H) :
    quotientSolvableResidualEquivOfSurjective π hπ hker (QuotientGroup.mk h) = π h := by
  simp only [quotientSolvableResidualEquivOfSurjective_def, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

/-- Any subgroup `K` of `H` contained in its own commutator subgroup `⁅K, K⁆` is contained in
every term of the derived series of `H`. -/
private lemma le_derivedSeries_of_le_commutator {K : Subgroup H} (hK : K ≤ ⁅K, K⁆) (n : ℕ) :
    K ≤ Subgroup.derivedSeries H n := by
  induction n with
  | zero =>
    rw [Subgroup.derivedSeries_zero]
    exact le_top
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ]
    exact hK.trans (Subgroup.commutator_mono ih ih)

/-- Any subgroup `K` of `H` satisfying `K ≤ ⁅K, K⁆` (in particular, any perfect subgroup) is
contained in `PaperLib.Group.solvableResidual H`. -/
theorem le_solvableResidual_of_le_commutator {K : Subgroup H} (hK : K ≤ ⁅K, K⁆) :
    K ≤ solvableResidual H :=
  (le_iInf fun n ↦ le_derivedSeries_of_le_commutator hK n).trans
    (iInf_derivedSeries_le_solvableResidual H)

end SolvableResidual

end Group

/-! ### Residual Finite-Solvability of Free Groups -/

namespace FreeGroup

/-- Every free group `FreeGroup α` of arbitrary rank is residually finite-solvable: every
nontrivial word avoids a normal finite-index subgroup with finite $2$-group (hence nilpotent and
solvable) quotient. -/
instance instIsResiduallyFiniteSolvable (α : Type*) :
    Group.IsResiduallyFiniteSolvable (FreeGroup α) where
  exists_normal_finite_isSolvable_notMem hw := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨N, hN, hfi, h2, hwN⟩ :=
      _root_.FreeGroup.exists_normal_isPGroup_quotient_notMem (p := 2) hw
    have : Finite (FreeGroup α ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    have : _root_.Group.IsNilpotent (FreeGroup α ⧸ N) := h2.isNilpotent
    exact ⟨N, hN, hfi, inferInstance, hwN⟩

/-- Every free group `FreeGroup α` of arbitrary rank is residually solvable. -/
instance instIsResiduallySolvable (α : Type*) : Group.IsResiduallySolvable (FreeGroup α) :=
  inferInstance

end FreeGroup

/-! ### Finite-Index Solvable-Quotient Extensions -/

namespace Group

section FiniteIndexExtension

private lemma isSolvable_pi_const {ι Q : Type*} [Group Q] [_root_.Group.IsSolvable Q] :
    _root_.Group.IsSolvable (ι → Q) := by
  obtain ⟨n, hn⟩ := (_root_.Group.isSolvable_def Q).mp inferInstance
  refine (_root_.Group.isSolvable_def _).mpr
    ⟨n, (Subgroup.eq_bot_iff_forall _).mpr fun f hf ↦ funext fun q ↦ ?_⟩
  have hfq : f q ∈ Subgroup.derivedSeries Q n :=
    Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom (fun _ ↦ Q) q) n ⟨f, hf, rfl⟩
  rw [hn, Subgroup.mem_bot] at hfq
  exact hfq

/-- Auxiliary lemma: if `M` is a subgroup of `G` contained in a finite-index normal subgroup `K`
with solvable quotient `G ⧸ K` such that `M.subgroupOf K` is normal of finite index in `K` with
solvable quotient `K ⧸ M.subgroupOf K`, then `M.normalCore` is a finite-index normal subgroup of
`G` with solvable quotient `G ⧸ M.normalCore`. -/
private lemma isSolvable_quotient_normalCore_of_le {G : Type*} [Group G] {K M : Subgroup G}
    [K.Normal] [K.FiniteIndex] [_root_.Group.IsSolvable (G ⧸ K)] (hMK : M ≤ K)
    (hM_norm_in_K : (M.subgroupOf K).Normal) [hM_fi : (M.subgroupOf K).FiniteIndex]
    [_root_.Group.IsSolvable (K ⧸ M.subgroupOf K)] :
    M.normalCore.FiniteIndex ∧ _root_.Group.IsSolvable (G ⧸ M.normalCore) := by
  -- Step 1: `M` and its normal core `M.normalCore` have finite index in `G`, and
  -- `(G ⧸ M.normalCore) ⧸ (K / M.normalCore) ≃* G ⧸ K` is solvable.
  have hM_fiG : M.FiniteIndex := by
    have hmap : (M.subgroupOf K).map K.subtype = M := by
      ext x
      simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_subgroupOf]
      exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hMK hx⟩, hx, rfl⟩⟩
    rw [← hmap]
    exact ⟨by
      rw [Subgroup.index_map_subtype]
      exact mul_ne_zero hM_fi.index_ne_zero (Subgroup.index_ne_zero_of_finite (H := K))⟩
  have hC_fi : M.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore M
  have hCK : M.normalCore ≤ K := M.normalCore_le.trans hMK
  let Cbar : Subgroup (G ⧸ M.normalCore) := K.map (QuotientGroup.mk' M.normalCore)
  have hCbar_norm : Cbar.Normal :=
    ‹K.Normal›.map (QuotientGroup.mk' M.normalCore) (QuotientGroup.mk'_surjective M.normalCore)
  have hQ_sol : _root_.Group.IsSolvable ((G ⧸ M.normalCore) ⧸ Cbar) :=
    (QuotientGroup.quotientQuotientEquivQuotient M.normalCore K hCK).isSolvable_congr.mpr
      inferInstance
  -- Step 2: Embed `K ⧸ (M.normalCore.subgroupOf K)` into a product of copies of
  -- `K ⧸ (M.subgroupOf K)` indexed by `G ⧸ K` via coset-representative conjugation.
  choose rep hrep using QuotientGroup.mk_surjective (s := K)
  let conjHom : (q : G ⧸ K) → K →* K ⧸ M.subgroupOf K := fun q ↦
    (QuotientGroup.mk' (M.subgroupOf K)).comp (MulAut.conjNormal (rep q)).toMonoidHom
  let Φ : K →* ((q : G ⧸ K) → K ⧸ M.subgroupOf K) := MonoidHom.pi conjHom
  have hkerΦ : Φ.ker ≤ M.normalCore.subgroupOf K := by
    intro k hk
    rw [Subgroup.mem_subgroupOf, Subgroup.normalCore_eq_iInf_comap_conj, Subgroup.mem_iInf]
    intro g
    rw [Subgroup.mem_comap]
    change g * k.1 * g⁻¹ ∈ M
    let q : G ⧸ K := QuotientGroup.mk g
    have hgq : g * (rep q)⁻¹ ∈ K := by
      have : (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk (rep q) := (hrep q).symm
      have hdiv : (rep q)⁻¹ * g ∈ K := QuotientGroup.eq.mp this.symm
      have hconj := ‹K.Normal›.conj_mem _ hdiv (rep q)
      simpa [mul_assoc] using hconj
    have hq0 : conjHom q k = 1 := congrFun (MonoidHom.mem_ker.mp hk) q
    have hmem_rep : rep q * k.1 * (rep q)⁻¹ ∈ M := by
      have := (QuotientGroup.eq_one_iff _).mp hq0
      simpa [Subgroup.mem_subgroupOf, MulAut.conjNormal_apply] using this
    let a : K := ⟨g * (rep q)⁻¹, hgq⟩
    let b : K := ⟨rep q * k.1 * (rep q)⁻¹, ‹K.Normal›.conj_mem k.1 k.2 (rep q)⟩
    have hconjM : a * b * a⁻¹ ∈ M.subgroupOf K := hM_norm_in_K.conj_mem b hmem_rep a
    have heq : (a * b * a⁻¹ : K).1 = g * k.1 * g⁻¹ := by
      change g * (rep q)⁻¹ * (rep q * k.1 * (rep q)⁻¹) * (g * (rep q)⁻¹)⁻¹ = g * k.1 * g⁻¹
      group
    rwa [Subgroup.mem_subgroupOf, heq] at hconjM
  have hle_kerΦ : M.normalCore.subgroupOf K ≤ Φ.ker := by
    intro k hk
    rw [MonoidHom.mem_ker]
    funext q
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    rw [Subgroup.mem_subgroupOf]
    rw [Subgroup.mem_subgroupOf, Subgroup.normalCore_eq_iInf_comap_conj, Subgroup.mem_iInf] at hk
    exact hk (rep q)
  have hkerΦ_eq : Φ.ker = M.normalCore.subgroupOf K := le_antisymm hkerΦ hle_kerΦ
  -- Step 3: Deduce solvability of `K ⧸ M.normalCore.subgroupOf K` and hence of `Cbar`.
  have hPi_sol : _root_.Group.IsSolvable ((q : G ⧸ K) → K ⧸ M.subgroupOf K) := isSolvable_pi_const
  have hKquot_sol : _root_.Group.IsSolvable (K ⧸ M.normalCore.subgroupOf K) :=
    (QuotientGroup.quotientMulEquivOfEq hkerΦ_eq).isSolvable_congr.mp
      (_root_.Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective Φ))
  let θ : K →* Cbar :=
    ((QuotientGroup.mk' M.normalCore).comp K.subtype).codRestrict Cbar fun k ↦ ⟨k.1, k.2, rfl⟩
  have hθ_surj : Function.Surjective θ := by
    rintro ⟨_, ⟨x, hxK, rfl⟩⟩
    exact ⟨⟨x, hxK⟩, rfl⟩
  have hθ_ker : θ.ker = M.normalCore.subgroupOf K := by
    ext k
    rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one, Subgroup.mem_subgroupOf]
    exact QuotientGroup.eq_one_iff k.1
  have hCbar_sol : _root_.Group.IsSolvable Cbar :=
    ((QuotientGroup.quotientMulEquivOfEq hθ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective θ hθ_surj)).isSolvable_congr.mp hKquot_sol
  -- Step 4: Combine solvability of `Cbar` and `(G ⧸ M.normalCore) ⧸ Cbar`.
  exact ⟨hC_fi, _root_.Group.isSolvable_of_subgroup_quotient Cbar⟩

/-- **Finite-index solvable-quotient extension theorem**: if `K` is a finite-index normal subgroup
of `G` such that `G ⧸ K` is solvable and `K` is residually finite-solvable, then `G` is residually
finite-solvable. -/
theorem isResiduallyFiniteSolvable_of_normal_finiteIndex {G : Type*} [Group G] (K : Subgroup G)
    [K.Normal] [K.FiniteIndex] [_root_.Group.IsSolvable (G ⧸ K)] [IsResiduallyFiniteSolvable K] :
    IsResiduallyFiniteSolvable G where
  exists_normal_finite_isSolvable_notMem {g} hg := by
    by_cases hgK : g ∈ K
    · have hgK_ne : (⟨g, hgK⟩ : K) ≠ 1 := fun h1 ↦ hg (congrArg Subtype.val h1)
      obtain ⟨N, hNnorm, hNfi, hNsol, hgN⟩ :=
        IsResiduallyFiniteSolvable.exists_normal_finite_isSolvable_notMem hgK_ne
      let M : Subgroup G := N.map K.subtype
      have hMK : M ≤ K := Subgroup.map_subtype_le N
      have hMsub : M.subgroupOf K = N := by
        ext k
        simp only [M, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
          Subtype.coe_inj, exists_eq_right]
      have hM_norm : (M.subgroupOf K).Normal := hMsub ▸ hNnorm
      have hM_fi : (M.subgroupOf K).FiniteIndex := hMsub ▸ hNfi
      have hM_sol : _root_.Group.IsSolvable (K ⧸ M.subgroupOf K) :=
        (QuotientGroup.quotientMulEquivOfEq hMsub).isSolvable_congr.mpr hNsol
      obtain ⟨hC_fi, hC_sol⟩ :=
        isSolvable_quotient_normalCore_of_le (K := K) (M := M) hMK hM_norm
      refine ⟨M.normalCore, inferInstance, hC_fi, hC_sol, fun hgC ↦ hgN ?_⟩
      obtain ⟨y, hyN, hyg⟩ := M.normalCore_le hgC
      exact (Subtype.ext hyg : y = ⟨g, hgK⟩) ▸ hyN
    · exact ⟨K, inferInstance, inferInstance, inferInstance, hgK⟩

/-- If `K` is a finite-index normal subgroup of `G` with solvable quotient `G ⧸ K` and residually
finite-solvable `K`, then `G` is residually solvable. -/
theorem isResiduallySolvable_of_normal_finiteIndex {G : Type*} [Group G] (K : Subgroup G)
    [K.Normal] [K.FiniteIndex] [_root_.Group.IsSolvable (G ⧸ K)] [IsResiduallyFiniteSolvable K] :
    IsResiduallySolvable G :=
  have : IsResiduallyFiniteSolvable G := isResiduallyFiniteSolvable_of_normal_finiteIndex K
  inferInstance

/-- If `φ : G →* Q` maps `G` into a finite solvable group `Q` and its kernel `φ.ker` is
isomorphic to a free group `FreeGroup α`, then `G` is residually finite-solvable. -/
theorem isResiduallyFiniteSolvable_of_hom_finite_solvable_free_ker {G Q α : Type*} [Group G]
    [Group Q] [Finite Q] [_root_.Group.IsSolvable Q] (φ : G →* Q) (e : φ.ker ≃* FreeGroup α) :
    IsResiduallyFiniteSolvable G := by
  have : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
  have : _root_.Group.IsSolvable (G ⧸ φ.ker) :=
    _root_.Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective φ)
  have : IsResiduallyFiniteSolvable φ.ker := (isResiduallyFiniteSolvable_congr e).mpr inferInstance
  exact isResiduallyFiniteSolvable_of_normal_finiteIndex φ.ker

end FiniteIndexExtension

end Group

/-! ### Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

namespace FreeGroup

/-- Positive `[Nontrivial]` witness: the free group on two generators `FreeGroup (Fin 2)` is
residually finite-solvable (and hence residually solvable). -/
theorem isResiduallyFiniteSolvable_fin_two :
    Group.IsResiduallyFiniteSolvable (FreeGroup (Fin 2)) :=
  inferInstance

end FreeGroup

namespace Group

/-- The alternating group `alternatingGroup (Fin 5)` equals its own solvable residual. -/
theorem solvableResidual_alternatingGroup_fin_five :
    solvableResidual (alternatingGroup (Fin 5)) = ⊤ := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hnotcomm : ¬ ∀ a b : alternatingGroup (Fin 5), a * b = b * a := by
    intro hcomm
    let a : alternatingGroup (Fin 5) :=
      ⟨finRotate 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let b : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have hne : a * b ≠ b * a := by decide
    exact hne (hcomm a b)
  have hcomm_ne_bot : _root_.commutator (alternatingGroup (Fin 5)) ≠ ⊥ := by
    intro hbot
    apply hnotcomm
    intro a b
    have hmem : ⁅a, b⁆ ∈ _root_.commutator (alternatingGroup (Fin 5)) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [hbot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    exact hmem
  have hperf : _root_.commutator (alternatingGroup (Fin 5)) = ⊤ :=
    (Subgroup.commutator_normal (⊤ : Subgroup (alternatingGroup (Fin 5))) ⊤).eq_bot_or_eq_top
      |>.resolve_left hcomm_ne_bot
  exact eq_top_iff.mpr (le_solvableResidual_of_le_commutator (K := ⊤) hperf.ge)

/-- Negative `[Nontrivial]` witness: the alternating group `alternatingGroup (Fin 5)` is not
residually solvable (being non-abelian simple, hence perfect, so its solvable residual is `⊤`). -/
theorem not_isResiduallySolvable_alternatingGroup_fin_five :
    ¬ IsResiduallySolvable (alternatingGroup (Fin 5)) := by
  rw [isResiduallySolvable_iff_solvableResidual_eq_bot, solvableResidual_alternatingGroup_fin_five]
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  exact top_ne_bot

/-- Negative `[Nontrivial]` witness: the alternating group `alternatingGroup (Fin 5)` is not
residually finite-solvable. -/
theorem not_isResiduallyFiniteSolvable_alternatingGroup_fin_five :
    ¬ IsResiduallyFiniteSolvable (alternatingGroup (Fin 5)) :=
  fun _ ↦ not_isResiduallySolvable_alternatingGroup_fin_five inferInstance

end Group

end Witnesses

end PaperLib

end
