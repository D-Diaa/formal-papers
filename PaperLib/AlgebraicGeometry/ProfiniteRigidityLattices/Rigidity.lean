module

public import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.ProfiniteGenus.Abelian
public import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.ProfiniteGenus.Basic
public import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.ProfiniteGenus.Baumslag
public import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.ProfiniteGenus.DistinctQuotients
public import TauCeti.Topology.Algebra.Group.Profinite.Completion

import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.GrothendieckPair
import PaperLib.GroupTheory.Quotient.Hopfian
import TauCeti.GroupTheory.ResiduallyFinite

/-!
# Absolute and Relative Profinite Rigidity and Open-Subgroup Index Spectra

Given a group $\Gamma$ and a class (predicate) $\mathcal{C}$ of groups in the same universe,
$\Gamma$ is *profinitely rigid relative to $\mathcal{C}$* (`Group.IsProfinitelyRigidIn`) if every
group $\Lambda \in \mathcal{C}$ profinitely isomorphic to $\Gamma$ is isomorphic to $\Gamma$ as an
abstract group. A group $\Gamma$ is *absolutely profinitely rigid* (`Group.IsProfinitelyRigid`) if
it is finitely generated, residually finite, and profinitely rigid relative to all finitely
generated residually finite groups in its universe—equivalently, if every group in the profinite
genus $\mathcal{G}(\Gamma)$ is isomorphic to $\Gamma$.

This module develops relative and absolute profinite rigidity, the Galois correspondence between
open subgroups of $\widehat{G}$ and finite-index subgroups of $G$, the canonical topological group
isomorphism $\widehat{H} \simeq_{\mathrm{top}} U_H$ for finite-index subgroups $H \le G$, profinite
invariance of finite-index subgroup and normal-subgroup spectra, and exact rigidity and
non-rigidity theorems for finite, finitely generated abelian, and Baumslag virtually cyclic groups.

## Main declarations

- `Group.IsProfinitelyRigidIn`, `Group.IsProfinitelyRigid`: relative and absolute profinite
  rigidity.
- `Group.IsProfinitelyRigidIn.mono`, `Group.IsProfinitelyRigid.isProfinitelyRigidIn`,
  `MulEquiv.isProfinitelyRigidIn_iff`, `MulEquiv.isProfinitelyRigid_iff`: monotonicity in the
  ambient class and invariance under group isomorphism.
- `Group.IsProfinitelyRigid.bijective_of_surjective`,
  `Group.IsProfinitelyRigid.mulEquivOfSurjective`, `Group.isProfinitelyRigid_iff_inProfiniteGenus`:
  Malcev's Hopf property and profinite-genus singleton characterization.
- `ContinuousMulEquiv.openSubgroupOrderIso`, `ContinuousMulEquiv.openNormalSubgroupOrderIso`,
  `ContinuousMulEquiv.quotientOpenNormalSubgroupMulEquiv`: index-preserving order isomorphisms of
  open and open normal subgroup lattices and induced quotient group isomorphisms.
- `Group.openSubgroupCompletionOrderIso`, `Group.openNormalSubgroupCompletionOrderIso`:
  index-preserving Galois correspondence between open (normal) subgroups of $\widehat{G}$ and
  finite-index (normal) subgroups of $G$.
- `Subgroup.completionContinuousMulEquivOpenSubgroup`: topological group isomorphism
  $\widehat{H} \simeq_{\mathrm{top}} U_H$ for a finite-index subgroup $H \le G$.
- `Group.subgroupIndexEquivOfCompletionEquiv`,
  `Group.finiteIndexNormalSubgroupIndexEquivOfCompletionEquiv`,
  `Group.ProfinitelyIsomorphic.natCard_subgroup_index_eq`,
  `Group.ProfinitelyIsomorphic.natCard_finiteIndexNormalSubgroup_index_eq`,
  `Group.finite_subgroup_index_eq`, `Group.finite_finiteIndexNormalSubgroup_index_eq`:
  profinite invariance and finiteness of index-$n$ subgroup and normal-subgroup counts.
- `Group.isProfinitelyRigid_of_finite`, `CommGroup.isProfinitelyRigid_of_fg`,
  `Group.isProfinitelyRigid_multiplicative_int`,
  `Group.not_isProfinitelyRigidIn_virtuallyCyclic_baumslagGroupOne`,
  `Group.not_isProfinitelyRigid_baumslagGroupOne`,
  `Group.not_isProfinitelyRigid_baumslagGroupTwo`: rigidity of finite and finitely generated
  commutative groups, contrasted with Baumslag's virtually cyclic groups.
-/

public section

open CategoryTheory

universe u v w

namespace Group

section Defs

/-- A group `Γ` is **profinitely rigid relative to a class `C`** of groups in the same universe if
every group `Λ` satisfying `C Λ` that is profinitely isomorphic to `Γ` is isomorphic to `Γ` as
an abstract group. -/
def IsProfinitelyRigidIn (C : ∀ (Λ : Type u) [Group Λ], Prop) (Γ : Type u) [Group Γ] : Prop :=
  ∀ ⦃Λ : Type u⦄ [Group Λ], C Λ → ProfinitelyIsomorphic Γ Λ → Nonempty (Γ ≃* Λ)

/-- Definitional unfolding of `Group.IsProfinitelyRigidIn`. -/
lemma isProfinitelyRigidIn_def (C : ∀ (Λ : Type u) [Group Λ], Prop) (Γ : Type u) [Group Γ] :
    IsProfinitelyRigidIn C Γ =
      (∀ ⦃Λ : Type u⦄ [Group Λ],
        C Λ → ProfinitelyIsomorphic Γ Λ → Nonempty (Γ ≃* Λ)) := by rfl

/-- Logical characterization of `Group.IsProfinitelyRigidIn`. -/
@[grind =]
theorem isProfinitelyRigidIn_iff {C : ∀ (Λ : Type u) [Group Λ], Prop} {Γ : Type u} [Group Γ] :
    IsProfinitelyRigidIn C Γ ↔
      ∀ ⦃Λ : Type u⦄ [Group Λ],
        C Λ → ProfinitelyIsomorphic Γ Λ → Nonempty (Γ ≃* Λ) := by rfl

/-- A group `Γ` is **absolutely profinitely rigid** if `Γ` is finitely generated, residually
finite, and profinitely rigid relative to the class of all finitely generated residually finite
groups in the same universe. -/
def IsProfinitelyRigid (Γ : Type u) [Group Γ] : Prop :=
  Group.FG Γ ∧ Group.ResiduallyFinite Γ ∧
    IsProfinitelyRigidIn (fun Λ [Group Λ] ↦ Group.FG Λ ∧ Group.ResiduallyFinite Λ) Γ

/-- Definitional unfolding of `Group.IsProfinitelyRigid`. -/
lemma isProfinitelyRigid_def (Γ : Type u) [Group Γ] :
    IsProfinitelyRigid Γ =
      (Group.FG Γ ∧ Group.ResiduallyFinite Γ ∧
        IsProfinitelyRigidIn
          (fun Λ [Group Λ] ↦ Group.FG Λ ∧ Group.ResiduallyFinite Λ) Γ) := by rfl

/-- Logical characterization of `Group.IsProfinitelyRigid`. -/
@[grind =]
theorem isProfinitelyRigid_iff {Γ : Type u} [Group Γ] :
    IsProfinitelyRigid Γ ↔
      Group.FG Γ ∧ Group.ResiduallyFinite Γ ∧
        IsProfinitelyRigidIn
          (fun Λ [Group Λ] ↦ Group.FG Λ ∧ Group.ResiduallyFinite Λ) Γ := by rfl

/-- Every absolutely profinitely rigid group is finitely generated. -/
theorem IsProfinitelyRigid.fg {Γ : Type u} [Group Γ] (h : IsProfinitelyRigid Γ) : Group.FG Γ :=
  h.1

/-- Every absolutely profinitely rigid group is residually finite. -/
theorem IsProfinitelyRigid.residuallyFinite {Γ : Type u} [Group Γ] (h : IsProfinitelyRigid Γ) :
    Group.ResiduallyFinite Γ := h.2.1

/-- Every absolutely profinitely rigid group is profinitely rigid relative to the class of all
finitely generated residually finite groups in its universe. -/
theorem IsProfinitelyRigid.isProfinitelyRigidIn_fg_residuallyFinite {Γ : Type u} [Group Γ]
    (h : IsProfinitelyRigid Γ) :
    IsProfinitelyRigidIn (fun Λ [Group Λ] ↦ Group.FG Λ ∧ Group.ResiduallyFinite Λ) Γ :=
  h.2.2

/-- If `Γ` is absolutely profinitely rigid, every group `Λ` in the profinite genus of `Γ` is
isomorphic to `Γ`. -/
theorem IsProfinitelyRigid.nonempty_mulEquiv_of_inProfiniteGenus {Γ Λ : Type u} [Group Γ]
    [Group Λ] (hΓ : IsProfinitelyRigid Γ) (hΛ : InProfiniteGenus Γ Λ) :
    Nonempty (Γ ≃* Λ) :=
  Group.isProfinitelyRigidIn_iff.mp hΓ.isProfinitelyRigidIn_fg_residuallyFinite
    ⟨hΛ.fg, hΛ.residuallyFinite⟩ hΛ.profinitelyIsomorphic

end Defs

section MonotonicityAndHopf

/-- **Monotonicity of relative profinite rigidity.** If `C₁ ⊆ C₂` are classes of groups and
`Γ` is profinitely rigid relative to `C₂`, then `Γ` is profinitely rigid relative to `C₁`. -/
theorem IsProfinitelyRigidIn.mono {C₁ C₂ : ∀ (Λ : Type u) [Group Λ], Prop}
    {Γ : Type u} [Group Γ] (hsub : ∀ ⦃Λ : Type u⦄ [Group Λ], C₁ Λ → C₂ Λ)
    (hΓ : IsProfinitelyRigidIn C₂ Γ) : IsProfinitelyRigidIn C₁ Γ :=
  fun _ _ hC₁ hprof ↦ hΓ (hsub hC₁) hprof

/-- **Specialization of absolute rigidity to a subclass.** If `Γ` is absolutely profinitely rigid
and every group in `C` is finitely generated and residually finite, then `Γ` is profinitely rigid
relative to `C`. -/
theorem IsProfinitelyRigid.isProfinitelyRigidIn {C : ∀ (Λ : Type u) [Group Λ], Prop}
    {Γ : Type u} [Group Γ] (hΓ : IsProfinitelyRigid Γ)
    (hC : ∀ ⦃Λ : Type u⦄ [Group Λ], C Λ → Group.FG Λ ∧ Group.ResiduallyFinite Λ) :
    IsProfinitelyRigidIn C Γ :=
  hΓ.isProfinitelyRigidIn_fg_residuallyFinite.mono hC

/-- Relative profinite rigidity within any fixed class `C` is invariant under group isomorphism. -/
theorem _root_.MulEquiv.isProfinitelyRigidIn_iff {C : ∀ (Λ : Type u) [Group Λ], Prop}
    {Γ Γ' : Type u} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') :
    IsProfinitelyRigidIn C Γ ↔ IsProfinitelyRigidIn C Γ' := by
  refine ⟨fun h Λ _ hC hprof ↦ ?_, fun h Λ _ hC hprof ↦ ?_⟩
  · obtain ⟨φ⟩ := Group.isProfinitelyRigidIn_iff.mp h hC (e.profinitelyIsomorphic.trans hprof)
    exact ⟨e.symm.trans φ⟩
  · obtain ⟨φ⟩ :=
      Group.isProfinitelyRigidIn_iff.mp h hC (e.symm.profinitelyIsomorphic.trans hprof)
    exact ⟨e.trans φ⟩

/-- Absolute profinite rigidity is invariant under group isomorphism. -/
theorem _root_.MulEquiv.isProfinitelyRigid_iff {Γ Γ' : Type u} [Group Γ] [Group Γ']
    (e : Γ ≃* Γ') : IsProfinitelyRigid Γ ↔ IsProfinitelyRigid Γ' := by
  have hfg : Group.FG Γ ↔ Group.FG Γ' :=
    ⟨fun _ ↦ Group.fg_of_surjective (f := e.toMonoidHom) e.surjective,
      fun _ ↦ Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩
  rw [Group.isProfinitelyRigid_iff, Group.isProfinitelyRigid_iff, hfg,
    e.residuallyFinite_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ e.isProfinitelyRigidIn_iff

/-- Every absolutely profinitely rigid group is Hopfian: any surjective endomorphism is
injective. -/
theorem IsProfinitelyRigid.injective_of_surjective {Γ : Type u} [Group Γ]
    (hΓ : IsProfinitelyRigid Γ) {f : Γ →* Γ} (hf : Function.Surjective f) :
    Function.Injective f := by
  have := hΓ.fg
  have := hΓ.residuallyFinite
  exact Group.ResiduallyFinite.injective_of_surjective hf

/-- Every surjective endomorphism of an absolutely profinitely rigid group is bijective. -/
theorem IsProfinitelyRigid.bijective_of_surjective {Γ : Type u} [Group Γ]
    (hΓ : IsProfinitelyRigid Γ) {f : Γ →* Γ} (hf : Function.Surjective f) :
    Function.Bijective f :=
  ⟨hΓ.injective_of_surjective hf, hf⟩

/-- A surjective endomorphism of an absolutely profinitely rigid group, packaged as a group
automorphism `Γ ≃* Γ`. -/
noncomputable def IsProfinitelyRigid.mulEquivOfSurjective {Γ : Type u} [Group Γ]
    (hΓ : IsProfinitelyRigid Γ) {f : Γ →* Γ} (hf : Function.Surjective f) : Γ ≃* Γ :=
  MulEquiv.ofBijective f (hΓ.bijective_of_surjective hf)

/-- Applying `IsProfinitelyRigid.mulEquivOfSurjective` agrees with `f`. -/
@[simp, grind =]
theorem IsProfinitelyRigid.mulEquivOfSurjective_apply {Γ : Type u} [Group Γ]
    (hΓ : IsProfinitelyRigid Γ) {f : Γ →* Γ} (hf : Function.Surjective f) (x : Γ) :
    hΓ.mulEquivOfSurjective hf x = f x := (rfl)

/-- **Profinite-genus characterization of absolute profinite rigidity.** A group `Γ` is absolutely
profinitely rigid if and only if `Γ` is finitely generated, residually finite, and every group `Λ`
in the profinite genus `InProfiniteGenus Γ Λ` is isomorphic to `Γ`. -/
theorem isProfinitelyRigid_iff_inProfiniteGenus {Γ : Type u} [Group Γ] :
    IsProfinitelyRigid Γ ↔
      Group.FG Γ ∧ Group.ResiduallyFinite Γ ∧
        ∀ ⦃Λ : Type u⦄ [Group Λ], InProfiniteGenus Γ Λ → Nonempty (Γ ≃* Λ) := by
  rw [Group.isProfinitelyRigid_iff, Group.isProfinitelyRigidIn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h Λ _ hΛ ↦ h ⟨hΛ.fg, hΛ.residuallyFinite⟩ hΛ.profinitelyIsomorphic,
     fun h Λ _ ⟨hfg, hrf⟩ hprof ↦ h (inProfiniteGenus_iff.mpr ⟨hfg, hrf, hprof⟩)⟩

end MonotonicityAndHopf

end Group

namespace ContinuousMulEquiv

section OpenSubgroupTransport

variable {P : Type u} {Q : Type v} {R : Type w} [Group P] [Group Q] [Group R]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]

/-- A topological group isomorphism `e : P ≃ₜ* Q` induces an order isomorphism between the
lattices of open subgroups of `P` and `Q`. -/
def openSubgroupOrderIso (e : P ≃ₜ* Q) : OpenSubgroup P ≃o OpenSubgroup Q where
  toFun U := ⟨e.toMulEquiv.mapSubgroup U.toSubgroup, by
    change IsOpen (e '' (U : Set P)); exact e.toHomeomorph.isOpen_image.mpr U.isOpen'⟩
  invFun V := ⟨e.toMulEquiv.mapSubgroup.symm V.toSubgroup, by
    change IsOpen (e.symm '' (V : Set Q)); exact e.symm.toHomeomorph.isOpen_image.mpr V.isOpen'⟩
  left_inv U := OpenSubgroup.toSubgroup_injective (e.toMulEquiv.mapSubgroup.left_inv U.toSubgroup)
  right_inv V := OpenSubgroup.toSubgroup_injective (e.toMulEquiv.mapSubgroup.right_inv V.toSubgroup)
  map_rel_iff' := e.toMulEquiv.mapSubgroup.map_rel_iff

/-- Underlying subgroup of the open-subgroup transport `e.openSubgroupOrderIso U`. -/
@[simp, grind =]
theorem openSubgroupOrderIso_apply_toSubgroup (e : P ≃ₜ* Q) (U : OpenSubgroup P) :
    (e.openSubgroupOrderIso U).toSubgroup = U.toSubgroup.map e.toMulEquiv.toMonoidHom := (rfl)

/-- Underlying subgroup of the inverse open-subgroup transport across `e : P ≃ₜ* Q`. -/
@[grind =]
theorem openSubgroupOrderIso_symm_apply_toSubgroup (e : P ≃ₜ* Q) (V : OpenSubgroup Q) :
    (e.openSubgroupOrderIso.symm V).toSubgroup =
      V.toSubgroup.map e.symm.toMulEquiv.toMonoidHom := (rfl)

/-- Membership in the transported open subgroup `e.openSubgroupOrderIso U`. -/
@[simp, grind =]
theorem mem_openSubgroupOrderIso (e : P ≃ₜ* Q) (U : OpenSubgroup P) {q : Q} :
    q ∈ e.openSubgroupOrderIso U ↔ e.symm q ∈ U := Subgroup.mem_map_equiv

/-- Membership in the inverse open-subgroup transport `e.openSubgroupOrderIso.symm V`. -/
@[grind =]
theorem mem_openSubgroupOrderIso_symm (e : P ≃ₜ* Q) (V : OpenSubgroup Q) {p : P} :
    p ∈ e.openSubgroupOrderIso.symm V ↔ e p ∈ V := Subgroup.mem_map_equiv

/-- The identity topological group isomorphism induces the identity on open subgroups. -/
@[simp]
theorem openSubgroupOrderIso_refl :
    (ContinuousMulEquiv.refl P).openSubgroupOrderIso = OrderIso.refl (OpenSubgroup P) := by
  ext U p; rw [mem_openSubgroupOrderIso]; rfl

/-- The inverse of `e.openSubgroupOrderIso` is `e.symm.openSubgroupOrderIso`. -/
@[simp]
theorem openSubgroupOrderIso_symm (e : P ≃ₜ* Q) :
    e.openSubgroupOrderIso.symm = e.symm.openSubgroupOrderIso := (rfl)

/-- Functoriality of `ContinuousMulEquiv.openSubgroupOrderIso` under composition of topological
group isomorphisms. -/
theorem openSubgroupOrderIso_trans (e₁ : P ≃ₜ* Q) (e₂ : Q ≃ₜ* R) :
    (e₁.trans e₂).openSubgroupOrderIso =
      e₁.openSubgroupOrderIso.trans e₂.openSubgroupOrderIso := by
  ext U r
  simp only [mem_openSubgroupOrderIso, ContinuousMulEquiv.symm_trans_apply, OrderIso.trans_apply]

/-- Transporting an open subgroup along a topological group isomorphism preserves its subgroup
index. -/
@[grind =]
theorem index_openSubgroupOrderIso (e : P ≃ₜ* Q) (U : OpenSubgroup P) :
    (e.openSubgroupOrderIso U).toSubgroup.index = U.toSubgroup.index :=
  U.toSubgroup.index_map_equiv e.toMulEquiv

/-- A topological group isomorphism `e : P ≃ₜ* Q` induces an order isomorphism between the
lattices of open normal subgroups of `P` and `Q`. -/
def openNormalSubgroupOrderIso (e : P ≃ₜ* Q) :
    OpenNormalSubgroup P ≃o OpenNormalSubgroup Q where
  toFun U := ⟨e.openSubgroupOrderIso U.toOpenSubgroup,
    Subgroup.Normal.map U.isNormal' e.toMulEquiv.toMonoidHom e.surjective⟩
  invFun V := ⟨e.openSubgroupOrderIso.symm V.toOpenSubgroup,
    Subgroup.Normal.map V.isNormal' e.symm.toMulEquiv.toMonoidHom e.symm.surjective⟩
  left_inv U := OpenNormalSubgroup.toSubgroup_injective
    (e.toMulEquiv.mapSubgroup.left_inv U.toSubgroup)
  right_inv V := OpenNormalSubgroup.toSubgroup_injective
    (e.toMulEquiv.mapSubgroup.right_inv V.toSubgroup)
  map_rel_iff' := e.toMulEquiv.mapSubgroup.map_rel_iff

/-- The underlying open subgroup of `e.openNormalSubgroupOrderIso U` is
`e.openSubgroupOrderIso U.toOpenSubgroup`. -/
@[simp, grind =]
theorem openNormalSubgroupOrderIso_toOpenSubgroup (e : P ≃ₜ* Q) (U : OpenNormalSubgroup P) :
    (e.openNormalSubgroupOrderIso U).toOpenSubgroup = e.openSubgroupOrderIso U.toOpenSubgroup :=
  (rfl)

/-- Underlying subgroup of `e.openNormalSubgroupOrderIso U`. -/
@[grind =]
theorem openNormalSubgroupOrderIso_apply_toSubgroup (e : P ≃ₜ* Q) (U : OpenNormalSubgroup P) :
    (e.openNormalSubgroupOrderIso U).toSubgroup = U.toSubgroup.map e.toMulEquiv.toMonoidHom :=
  (rfl)

/-- Underlying subgroup of `e.openNormalSubgroupOrderIso.symm V`. -/
@[grind =]
theorem openNormalSubgroupOrderIso_symm_apply_toSubgroup (e : P ≃ₜ* Q)
    (V : OpenNormalSubgroup Q) :
    (e.openNormalSubgroupOrderIso.symm V).toSubgroup =
      V.toSubgroup.map e.symm.toMulEquiv.toMonoidHom := (rfl)

/-- Membership in the transported open normal subgroup `e.openNormalSubgroupOrderIso U`. -/
@[simp, grind =]
theorem mem_openNormalSubgroupOrderIso (e : P ≃ₜ* Q) (U : OpenNormalSubgroup P) {q : Q} :
    q ∈ e.openNormalSubgroupOrderIso U ↔ e.symm q ∈ U := Subgroup.mem_map_equiv

/-- Membership in `e.openNormalSubgroupOrderIso.symm V`. -/
@[grind =]
theorem mem_openNormalSubgroupOrderIso_symm (e : P ≃ₜ* Q) (V : OpenNormalSubgroup Q) {p : P} :
    p ∈ e.openNormalSubgroupOrderIso.symm V ↔ e p ∈ V := Subgroup.mem_map_equiv

/-- The identity topological group isomorphism induces the identity on open normal subgroups. -/
@[simp]
theorem openNormalSubgroupOrderIso_refl :
    (ContinuousMulEquiv.refl P).openNormalSubgroupOrderIso =
      OrderIso.refl (OpenNormalSubgroup P) := by
  refine OrderIso.ext (funext fun U ↦ OpenNormalSubgroup.toSubgroup_injective ?_)
  exact congrArg OpenSubgroup.toSubgroup
    (DFunLike.congr_fun openSubgroupOrderIso_refl U.toOpenSubgroup)

/-- The inverse of `e.openNormalSubgroupOrderIso` is `e.symm.openNormalSubgroupOrderIso`. -/
@[simp]
theorem openNormalSubgroupOrderIso_symm (e : P ≃ₜ* Q) :
    e.openNormalSubgroupOrderIso.symm = e.symm.openNormalSubgroupOrderIso := (rfl)

/-- Functoriality of `ContinuousMulEquiv.openNormalSubgroupOrderIso` under composition of
topological group isomorphisms. -/
theorem openNormalSubgroupOrderIso_trans (e₁ : P ≃ₜ* Q) (e₂ : Q ≃ₜ* R) :
    (e₁.trans e₂).openNormalSubgroupOrderIso =
      e₁.openNormalSubgroupOrderIso.trans e₂.openNormalSubgroupOrderIso := by
  refine OrderIso.ext (funext fun U ↦ OpenNormalSubgroup.toSubgroup_injective ?_)
  exact congrArg OpenSubgroup.toSubgroup
    (DFunLike.congr_fun (openSubgroupOrderIso_trans e₁ e₂) U.toOpenSubgroup)

/-- Transporting an open normal subgroup along a topological group isomorphism preserves its
subgroup index. -/
@[grind =]
theorem index_openNormalSubgroupOrderIso (e : P ≃ₜ* Q) (U : OpenNormalSubgroup P) :
    (e.openNormalSubgroupOrderIso U).toSubgroup.index = U.toSubgroup.index :=
  U.toSubgroup.index_map_equiv e.toMulEquiv

/-- A topological group isomorphism `e : P ≃ₜ* Q` induces a group isomorphism between the
quotient by any open normal subgroup `U` of `P` and the quotient by its transported open normal
subgroup `e.openNormalSubgroupOrderIso U` of `Q`. -/
noncomputable def quotientOpenNormalSubgroupMulEquiv (e : P ≃ₜ* Q) (U : OpenNormalSubgroup P) :
    P ⧸ U.toSubgroup ≃* Q ⧸ (e.openNormalSubgroupOrderIso U).toSubgroup :=
  QuotientGroup.congr U.toSubgroup (e.openNormalSubgroupOrderIso U).toSubgroup e.toMulEquiv
    (e.openNormalSubgroupOrderIso_apply_toSubgroup U).symm

/-- Action of `e.quotientOpenNormalSubgroupMulEquiv U` on a coset `p : P ⧸ U.toSubgroup`. -/
@[simp, grind =]
theorem quotientOpenNormalSubgroupMulEquiv_mk (e : P ≃ₜ* Q) (U : OpenNormalSubgroup P) (p : P) :
    e.quotientOpenNormalSubgroupMulEquiv U (p : P ⧸ U.toSubgroup) =
      (e p : Q ⧸ (e.openNormalSubgroupOrderIso U).toSubgroup) :=
  QuotientGroup.congr_mk U.toSubgroup (e.openNormalSubgroupOrderIso U).toSubgroup e.toMulEquiv
    (e.openNormalSubgroupOrderIso_apply_toSubgroup U).symm p

/-- Action of `(e.quotientOpenNormalSubgroupMulEquiv U).symm` on a coset in the target quotient. -/
@[simp, grind =]
theorem quotientOpenNormalSubgroupMulEquiv_symm_mk (e : P ≃ₜ* Q) (U : OpenNormalSubgroup P)
    (q : Q) :
    (e.quotientOpenNormalSubgroupMulEquiv U).symm
      (q : Q ⧸ (e.openNormalSubgroupOrderIso U).toSubgroup) =
      (e.symm q : P ⧸ U.toSubgroup) :=
  (e.quotientOpenNormalSubgroupMulEquiv U).symm_apply_eq.mpr <| by
    rw [quotientOpenNormalSubgroupMulEquiv_mk, ContinuousMulEquiv.apply_symm_apply]

end OpenSubgroupTransport

end ContinuousMulEquiv

namespace Group

section GaloisCorrespondence

private def openSubgroupOfFiniteIndex (G : Type u) [Group G] (H : Subgroup G) [H.FiniteIndex] :
    OpenSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) where
  toSubgroup :=
    let N : FiniteIndexNormalSubgroup G := .ofSubgroup H.normalCore
    (H.map (QuotientGroup.mk' N.toSubgroup)).comap (TauCeti.ProfiniteCompletion.coordinateHom G N)
  isOpen' := by
    let N : FiniteIndexNormalSubgroup G := .ofSubgroup H.normalCore
    exact @Continuous.isOpen_preimage _ _ _ ⊥ _
      (TauCeti.ProfiniteCompletion.continuous_coordinateHom G N) _ trivial

private lemma comap_eta_openSubgroupOfFiniteIndex (G : Type u) [Group G] (H : Subgroup G)
    [H.FiniteIndex] :
    (openSubgroupOfFiniteIndex G H).toSubgroup.comap
      (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom = H := by
  let N : FiniteIndexNormalSubgroup G := .ofSubgroup H.normalCore
  ext g
  simp only [openSubgroupOfFiniteIndex, Subgroup.mem_comap]
  change TauCeti.ProfiniteCompletion.coordinateHom G N
      (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g) ∈
    H.map (QuotientGroup.mk' N.toSubgroup) ↔ g ∈ H
  rw [TauCeti.ProfiniteCompletion.coordinateHom_etaFn, ← QuotientGroup.mk'_apply,
    ← Subgroup.mem_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
    FiniteIndexNormalSubgroup.toSubgroup_ofSubgroup, sup_of_le_left H.normalCore_le]

private lemma openSubgroup_completion_le_of_comap_le {G : Type u} [Group G]
    {A B : OpenSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))}
    (hAB : A.toSubgroup.comap (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom ≤
      B.toSubgroup.comap (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom) :
    A ≤ B := by
  intro x hxA
  by_contra hxB
  let S : Set (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
    (A : Set _) \ (B : Set _)
  obtain ⟨_, ⟨hxAB₁, hxAB₂⟩, g, hg⟩ :=
    (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of G)).inter_open_nonempty
      S (A.isOpen.sdiff B.isClosed) ⟨x, hxA, hxB⟩
  rw [← hg] at hxAB₁ hxAB₂
  exact hxAB₂ (hAB hxAB₁)

/-- **Galois correspondence for open subgroups of the profinite completion.** For any group `G`,
pullback along `η_G : G → completion G` establishes an order isomorphism between the open
subgroups of `completion G` and the finite-index subgroups of `G`. -/
def openSubgroupCompletionOrderIso (G : Type u) [Group G] :
    OpenSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) ≃o
      {H : Subgroup G // H.FiniteIndex} where
  toFun U := ⟨U.toSubgroup.comap (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom,
    inferInstance⟩
  invFun H := @openSubgroupOfFiniteIndex G _ H.1 H.2
  left_inv U := by
    have h := comap_eta_openSubgroupOfFiniteIndex G
      (U.toSubgroup.comap (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom)
    exact le_antisymm (openSubgroup_completion_le_of_comap_le h.le)
      (openSubgroup_completion_le_of_comap_le h.ge)
  right_inv H := Subtype.ext (@comap_eta_openSubgroupOfFiniteIndex G _ H.1 H.2)
  map_rel_iff' :=
    ⟨fun hUV ↦ openSubgroup_completion_le_of_comap_le hUV, fun hUV _ hx ↦ hUV hx⟩

/-- The finite-index subgroup of `G` associated to an open subgroup `U` of `completion G` is the
preimage of `U` along the canonical map `η_G`. -/
theorem openSubgroupCompletionOrderIso_apply_coe (G : Type u) [Group G]
    (U : OpenSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) :
    (openSubgroupCompletionOrderIso G U).1 =
      U.toSubgroup.comap (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom := (rfl)

/-- An element `g : G` belongs to `openSubgroupCompletionOrderIso G U` iff `η_G g ∈ U`. -/
@[simp, grind =]
theorem mem_openSubgroupCompletionOrderIso (G : Type u) [Group G]
    (U : OpenSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) (g : G) :
    g ∈ (openSubgroupCompletionOrderIso G U).1 ↔
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g ∈ U := Iff.rfl

/-- The image `η_G g` lies in `(openSubgroupCompletionOrderIso G).symm H` iff `g ∈ H`. -/
@[simp, grind =]
theorem mem_openSubgroupCompletionOrderIso_symm_etaFn (G : Type u) [Group G]
    (H : {H : Subgroup G // H.FiniteIndex}) (g : G) :
    ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g ∈
      (openSubgroupCompletionOrderIso G).symm H ↔ g ∈ H.1 := by
  rw [← mem_openSubgroupCompletionOrderIso G ((openSubgroupCompletionOrderIso G).symm H) g,
    (openSubgroupCompletionOrderIso G).apply_symm_apply]

private lemma index_comap_eta_openSubgroup (G : Type u) [Group G]
    (U : OpenSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) :
    (U.toSubgroup.comap (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom).index =
      U.toSubgroup.index := by
  let η := (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
  let H := U.toSubgroup.comap η
  have key : ∀ x y : G, QuotientGroup.leftRel H x y ↔
      QuotientGroup.leftRel U.toSubgroup (η x) (η y) := fun x y ↦ by
    simp only [QuotientGroup.leftRel_apply, H, Subgroup.mem_comap, map_mul, map_inv]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map' η fun x y ↦ (key x y).mp) ⟨?_, ?_⟩)
  · simp_rw [← Quotient.eq''] at key
    exact Quotient.ind₂' fun x y ↦ (key x y).mpr
  · refine Quotient.ind' fun c ↦ ?_
    let S : Set (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
      (fun z ↦ c⁻¹ * z) ⁻¹' (U : Set _)
    obtain ⟨_, hmem, g, hg⟩ :=
      (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of G)).inter_open_nonempty
        S (U.isOpen.preimage (continuous_const_mul c⁻¹)) ⟨c, by simp [S, one_mem]⟩
    refine ⟨QuotientGroup.mk g, ?_⟩
    change QuotientGroup.mk (η g) = QuotientGroup.mk c
    rw [QuotientGroup.eq]
    rw [← hg] at hmem
    have hmem' : c⁻¹ * η g ∈ U.toSubgroup := hmem
    simpa using inv_mem hmem'

/-- Pulling back an open subgroup of `completion G` along `η_G` preserves its subgroup index. -/
@[simp, grind =]
theorem index_openSubgroupCompletionOrderIso (G : Type u) [Group G]
    (U : OpenSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) :
    (openSubgroupCompletionOrderIso G U).1.index = U.toSubgroup.index :=
  index_comap_eta_openSubgroup G U

/-- The open subgroup of `completion G` associated to a finite-index subgroup `H ≤ G` has the same
index in `completion G` as `H` has in `G`. -/
@[simp, grind =]
theorem index_openSubgroupCompletionOrderIso_symm (G : Type u) [Group G]
    (H : {H : Subgroup G // H.FiniteIndex}) :
    ((openSubgroupCompletionOrderIso G).symm H).toSubgroup.index = H.1.index := by
  rw [← index_openSubgroupCompletionOrderIso G ((openSubgroupCompletionOrderIso G).symm H),
    (openSubgroupCompletionOrderIso G).apply_symm_apply]

private def openNormalSubgroupOfFiniteIndexNormal (G : Type u) [Group G]
    (N : FiniteIndexNormalSubgroup G) :
    OpenNormalSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) where
  toSubgroup := (TauCeti.ProfiniteCompletion.coordinateHom G N).ker
  isOpen' := @Continuous.isOpen_preimage _ _ _ ⊥ _
    (TauCeti.ProfiniteCompletion.continuous_coordinateHom G N) {1} trivial
  isNormal' := (TauCeti.ProfiniteCompletion.coordinateHom G N).normal_ker

private lemma comap_eta_openNormalSubgroupOfFiniteIndexNormal (G : Type u) [Group G]
    (N : FiniteIndexNormalSubgroup G) :
    (openNormalSubgroupOfFiniteIndexNormal G N).toFiniteIndexNormalSubgroup.comap
      (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom = N := by
  ext g
  change TauCeti.ProfiniteCompletion.coordinateHom G N
      (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g) = 1 ↔ g ∈ N
  rw [TauCeti.ProfiniteCompletion.coordinateHom_etaFn, QuotientGroup.eq_one_iff]
  rfl

/-- **Galois correspondence for open normal subgroups of the profinite completion.** For any group
`G`, pullback along `η_G : G → completion G` establishes an order isomorphism between the open
normal subgroups of `completion G` and the finite-index normal subgroups of `G`. -/
def openNormalSubgroupCompletionOrderIso (G : Type u) [Group G] :
    OpenNormalSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) ≃o
      FiniteIndexNormalSubgroup G where
  toFun U := U.toFiniteIndexNormalSubgroup.comap
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
  invFun N := openNormalSubgroupOfFiniteIndexNormal G N
  left_inv U := by
    let N := U.toFiniteIndexNormalSubgroup.comap
      (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
    have h : (openNormalSubgroupOfFiniteIndexNormal G N).toOpenSubgroup.toSubgroup.comap
        (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom =
      U.toOpenSubgroup.toSubgroup.comap
        (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom :=
      congrArg FiniteIndexNormalSubgroup.toSubgroup
        (comap_eta_openNormalSubgroupOfFiniteIndexNormal G N)
    exact OpenNormalSubgroup.toSubgroup_injective (congrArg OpenSubgroup.toSubgroup
      (le_antisymm (openSubgroup_completion_le_of_comap_le h.le)
        (openSubgroup_completion_le_of_comap_le h.ge)))
  right_inv N := comap_eta_openNormalSubgroupOfFiniteIndexNormal G N
  map_rel_iff' :=
    ⟨fun hUV ↦ openSubgroup_completion_le_of_comap_le hUV, fun hUV _ hx ↦ hUV hx⟩

/-- The underlying subgroup of `openNormalSubgroupCompletionOrderIso G U` is the preimage of `U`
along `η_G`. -/
theorem openNormalSubgroupCompletionOrderIso_apply_toSubgroup (G : Type u) [Group G]
    (U : OpenNormalSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) :
    (openNormalSubgroupCompletionOrderIso G U).toSubgroup =
      U.toSubgroup.comap (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom := (rfl)

/-- The open normal subgroup of `completion G` associated to `N : FiniteIndexNormalSubgroup G`
has underlying subgroup equal to the kernel of `coordinateHom G N`. -/
theorem openNormalSubgroupCompletionOrderIso_symm_toSubgroup (G : Type u) [Group G]
    (N : FiniteIndexNormalSubgroup G) :
    ((openNormalSubgroupCompletionOrderIso G).symm N).toSubgroup =
      (TauCeti.ProfiniteCompletion.coordinateHom G N).ker := (rfl)

/-- An element `g : G` belongs to `openNormalSubgroupCompletionOrderIso G U` iff `η_G g ∈ U`. -/
@[simp, grind =]
theorem mem_openNormalSubgroupCompletionOrderIso (G : Type u) [Group G]
    (U : OpenNormalSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) (g : G) :
    g ∈ openNormalSubgroupCompletionOrderIso G U ↔
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g ∈ U := Iff.rfl

/-- The image `η_G g` lies in `(openNormalSubgroupCompletionOrderIso G).symm N` iff `g ∈ N`. -/
@[simp, grind =]
theorem mem_openNormalSubgroupCompletionOrderIso_symm_etaFn (G : Type u) [Group G]
    (N : FiniteIndexNormalSubgroup G) (g : G) :
    ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g ∈
      (openNormalSubgroupCompletionOrderIso G).symm N ↔ g ∈ N := by
  let U := (openNormalSubgroupCompletionOrderIso G).symm N
  rw [← mem_openNormalSubgroupCompletionOrderIso G U,
    (openNormalSubgroupCompletionOrderIso G).apply_symm_apply]

/-- Pulling back an open normal subgroup of `completion G` along `η_G` preserves its subgroup
index. -/
@[simp, grind =]
theorem index_openNormalSubgroupCompletionOrderIso (G : Type u) [Group G]
    (U : OpenNormalSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) :
    (openNormalSubgroupCompletionOrderIso G U).toSubgroup.index = U.toSubgroup.index :=
  index_comap_eta_openSubgroup G U.toOpenSubgroup

/-- The open normal subgroup of `completion G` associated to a finite-index normal subgroup `N` of
`G` has the same index in `completion G` as `N` has in `G`. -/
@[simp, grind =]
theorem index_openNormalSubgroupCompletionOrderIso_symm (G : Type u) [Group G]
    (N : FiniteIndexNormalSubgroup G) :
    ((openNormalSubgroupCompletionOrderIso G).symm N).toSubgroup.index = N.toSubgroup.index := by
  rw [← index_openNormalSubgroupCompletionOrderIso G
      ((openNormalSubgroupCompletionOrderIso G).symm N),
    (openNormalSubgroupCompletionOrderIso G).apply_symm_apply]

end GaloisCorrespondence

end Group

namespace Subgroup

section SubgroupCompletion

/-- **Profinite completion of a finite-index subgroup.** For any finite-index subgroup `H ≤ G`,
the profinite completion `completion H` is canonically topologically isomorphic to the open
subgroup `U_H = (Group.openSubgroupCompletionOrderIso G).symm ⟨H, _⟩` of `completion G`. -/
noncomputable def completionContinuousMulEquivOpenSubgroup {G : Type u} [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) ≃ₜ*
      ↥((Group.openSubgroupCompletionOrderIso G).symm ⟨H, ‹_›⟩).toSubgroup := by
  let U : OpenSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
    (Group.openSubgroupCompletionOrderIso G).symm ⟨H, ‹_›⟩
  have hmemU : ∀ g : G,
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g ∈ U ↔ g ∈ H :=
    Group.mem_openSubgroupCompletionOrderIso_symm_etaFn G ⟨H, ‹_›⟩
  let φ₀ : H →* ↥U.toSubgroup :=
    { toFun := fun h ↦ ⟨ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) h.1,
        (hmemU h.1).mpr h.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  let Φ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) →ₜ* ↥U.toSubgroup :=
    (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H ↥U.toSubgroup).symm φ₀
  have hΦ_eta : ∀ h : H, (Φ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) h)).1 =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) h.1 := fun h ↦
    congrArg Subtype.val
      (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn
        H ↥U.toSubgroup φ₀ h)
  have hsurj : Function.Surjective Φ := by
    refine TauCeti.ProfiniteCompletion.surjective_continuousMonoidHom_of_denseRange H Φ ?_
    rw [denseRange_iff_closure_range]
    ext u
    simp only [Set.mem_univ, iff_true, mem_closure_iff]
    intro W hW huW
    obtain ⟨V, hVopen, rfl⟩ := isOpen_induced_iff.mp hW
    let S : Set (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) := V ∩ (U : Set _)
    obtain ⟨_, ⟨hVmem, hUmem⟩, g, hg⟩ :=
      (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of G)).inter_open_nonempty
        S (hVopen.inter U.isOpen) ⟨u.1, huW, u.2⟩
    rw [← hg] at hVmem hUmem
    have hgH : g ∈ H := (hmemU g).mp hUmem
    exact ⟨⟨ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g, hUmem⟩, hVmem,
      ⟨g, hgH⟩, Subtype.ext (hΦ_eta ⟨g, hgH⟩)⟩
  have hinj : Function.Injective Φ := by
    refine
      TauCeti.ProfiniteCompletion.injective_continuousMonoidHom_of_forall_exists_nhds_one_comap_le
        H Φ fun M ↦ ?_
    let M' : Subgroup G := M.toSubgroup.map H.subtype
    have hM'_le : M' ≤ H := by rintro _ ⟨h, -, rfl⟩; exact h.2
    have hM'_rel : M'.relIndex H = M.toSubgroup.index := by
      have heq : M'.subgroupOf H = M.toSubgroup := by ext h; simp [M', Subgroup.mem_subgroupOf]
      rw [Subgroup.relIndex, heq]
    have hM'_fi : M'.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, ← Subgroup.relIndex_mul_index hM'_le, hM'_rel]
      exact mul_ne_zero Subgroup.index_ne_zero Subgroup.index_ne_zero
    let N : FiniteIndexNormalSubgroup G := .ofSubgroup M'.normalCore
    let V : Set ↥U.toSubgroup := {u | TauCeti.ProfiniteCompletion.coordinateHom G N u.1 = 1}
    have hc : @Continuous ↥U.toSubgroup (G ⧸ N.toSubgroup) inferInstance ⊥
        (fun u : ↥U.toSubgroup ↦ TauCeti.ProfiniteCompletion.coordinateHom G N u.1) :=
      @Continuous.comp _ _ _ inferInstance inferInstance ⊥ _ _
        (TauCeti.ProfiniteCompletion.continuous_coordinateHom G N) continuous_subtype_val
    have hVnhds : V ∈ nhds (1 : ↥U.toSubgroup) :=
      (@Continuous.isOpen_preimage _ _ _ ⊥ _ hc {1} trivial).mem_nhds
        (map_one (TauCeti.ProfiniteCompletion.coordinateHom G N))
    refine ⟨V, hVnhds, fun h hhV ↦ ?_⟩
    have hcoord : TauCeti.ProfiniteCompletion.coordinateHom G N
        (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) h.1) = 1 := by
      rw [← hΦ_eta h]; exact hhV
    rw [TauCeti.ProfiniteCompletion.coordinateHom_etaFn, QuotientGroup.eq_one_iff] at hcoord
    rcases M'.normalCore_le hcoord with ⟨h', hh'M, hh'eq⟩
    exact Subtype.ext hh'eq ▸ hh'M
  let eqv := MulEquiv.ofBijective Φ.toMonoidHom ⟨hinj, hsurj⟩
  exact ContinuousMulEquiv.mk eqv Φ.continuous
    (Φ.continuous.continuous_symm_of_equiv_compact_to_t2 (f := eqv.toEquiv))

/-- The canonical isomorphism `completion H ≃ₜ* U_H` is compatible with the completion maps `η_H`
and `η_G`. -/
@[simp, grind =]
theorem coe_completionContinuousMulEquivOpenSubgroup_etaFn {G : Type u} [Group G]
    (H : Subgroup G) [H.FiniteIndex] (h : H) :
    (H.completionContinuousMulEquivOpenSubgroup
      (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) h) :
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) h.1 := by
  let U : OpenSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
    (Group.openSubgroupCompletionOrderIso G).symm ⟨H, ‹_›⟩
  let φ₀ : H →* ↥U.toSubgroup :=
    { toFun := fun x ↦ ⟨ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) x.1,
        (Group.mem_openSubgroupCompletionOrderIso_symm_etaFn G ⟨H, ‹_›⟩ x.1).mpr x.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  exact congrArg Subtype.val <|
    TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn H ↥U.toSubgroup φ₀ h

end SubgroupCompletion

end Subgroup

namespace Group

section IndexSpectrum

/-- Canonical bijection between subgroups of `G` of nonzero finite index `n` and open subgroups of
`completion G` of index `n`. -/
def subgroupIndexEquivOpenSubgroup (G : Type u) [Group G] {n : ℕ} (hn : n ≠ 0) :
    {H : Subgroup G // H.index = n} ≃
      {U : OpenSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) //
        U.toSubgroup.index = n} where
  toFun H :=
    let hfi : H.1.FiniteIndex := ⟨by rw [H.2]; exact hn⟩
    ⟨(openSubgroupCompletionOrderIso G).symm ⟨H.1, hfi⟩,
      (index_openSubgroupCompletionOrderIso_symm G ⟨H.1, hfi⟩).trans H.2⟩
  invFun U :=
    ⟨(openSubgroupCompletionOrderIso G U.1).1,
      (index_openSubgroupCompletionOrderIso G U.1).trans U.2⟩
  left_inv H := by
    let hfi : H.1.FiniteIndex := ⟨by rw [H.2]; exact hn⟩
    refine Subtype.ext ?_
    change (openSubgroupCompletionOrderIso G
      ((openSubgroupCompletionOrderIso G).symm ⟨H.1, hfi⟩)).1 = H.1
    exact congrArg Subtype.val ((openSubgroupCompletionOrderIso G).apply_symm_apply ⟨H.1, hfi⟩)
  right_inv U := Subtype.ext <| (openSubgroupCompletionOrderIso G).symm_apply_apply U.1

/-- Canonical bijection `{H : Subgroup Γ // H.index = n} ≃ {K : Subgroup Λ // K.index = n}` for
every nonzero finite index `n`, induced by a topological group isomorphism between the profinite
completions of `Γ` and `Λ`. -/
def subgroupIndexEquivOfCompletionEquiv {Γ : Type u} {Λ : Type v} [Group Γ] [Group Λ]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Λ))
    {n : ℕ} (hn : n ≠ 0) :
    {H : Subgroup Γ // H.index = n} ≃ {K : Subgroup Λ // K.index = n} :=
  let mid : {U : OpenSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) //
      U.toSubgroup.index = n} ≃
    {V : OpenSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Λ)) //
      V.toSubgroup.index = n} :=
    { toFun := fun U ↦ ⟨e.openSubgroupOrderIso U.1,
        (e.index_openSubgroupOrderIso U.1).trans U.2⟩
      invFun := fun V ↦ ⟨e.openSubgroupOrderIso.symm V.1,
        (e.symm.index_openSubgroupOrderIso V.1).trans V.2⟩
      left_inv := fun U ↦ Subtype.ext (e.openSubgroupOrderIso.left_inv U.1)
      right_inv := fun V ↦ Subtype.ext (e.openSubgroupOrderIso.right_inv V.1) }
  (subgroupIndexEquivOpenSubgroup Γ hn).trans
    (mid.trans (subgroupIndexEquivOpenSubgroup Λ hn).symm)

/-- Profinitely isomorphic groups admit a bijection between their sets of subgroups of each nonzero
finite index `n`. -/
theorem ProfinitelyIsomorphic.nonempty_subgroupIndexEquiv {Γ : Type u} {Λ : Type v}
    [Group Γ] [Group Λ] (h : ProfinitelyIsomorphic Γ Λ) {n : ℕ} (hn : n ≠ 0) :
    Nonempty ({H : Subgroup Γ // H.index = n} ≃ {K : Subgroup Λ // K.index = n}) :=
  let ⟨e⟩ := profinitelyIsomorphic_iff.mp h
  ⟨subgroupIndexEquivOfCompletionEquiv e hn⟩

/-- **Profinite invariance of finite-index subgroup counts.** Profinitely isomorphic groups have
the same `Nat.card` of subgroups of each nonzero finite index `n`. -/
theorem ProfinitelyIsomorphic.natCard_subgroup_index_eq {Γ : Type u} {Λ : Type v}
    [Group Γ] [Group Λ] (h : ProfinitelyIsomorphic Γ Λ) {n : ℕ} (hn : n ≠ 0) :
    Nat.card {H : Subgroup Γ // H.index = n} = Nat.card {K : Subgroup Λ // K.index = n} :=
  let ⟨eqv⟩ := h.nonempty_subgroupIndexEquiv hn
  Nat.card_congr eqv

/-- Canonical bijection between finite-index normal subgroups of `G` of index `n` and open normal
subgroups of `completion G` of index `n`. -/
def finiteIndexNormalSubgroupIndexEquivOpenNormalSubgroup (G : Type u) [Group G] (n : ℕ) :
    {N : FiniteIndexNormalSubgroup G // N.toSubgroup.index = n} ≃
      {U : OpenNormalSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) //
        U.toSubgroup.index = n} where
  toFun N :=
    ⟨(openNormalSubgroupCompletionOrderIso G).symm N.1,
      (index_openNormalSubgroupCompletionOrderIso_symm G N.1).trans N.2⟩
  invFun U :=
    ⟨openNormalSubgroupCompletionOrderIso G U.1,
      (index_openNormalSubgroupCompletionOrderIso G U.1).trans U.2⟩
  left_inv N := Subtype.ext <| (openNormalSubgroupCompletionOrderIso G).apply_symm_apply N.1
  right_inv U := Subtype.ext <| (openNormalSubgroupCompletionOrderIso G).symm_apply_apply U.1

/-- Canonical bijection `{N : FiniteIndexNormalSubgroup Γ // N.toSubgroup.index = n} ≃
{M : FiniteIndexNormalSubgroup Λ // M.toSubgroup.index = n}` for every index `n`, induced by a
topological group isomorphism between the profinite completions of `Γ` and `Λ`. -/
def finiteIndexNormalSubgroupIndexEquivOfCompletionEquiv {Γ : Type u} {Λ : Type v}
    [Group Γ] [Group Λ]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Λ))
    (n : ℕ) :
    {N : FiniteIndexNormalSubgroup Γ // N.toSubgroup.index = n} ≃
      {M : FiniteIndexNormalSubgroup Λ // M.toSubgroup.index = n} :=
  let mid : {U : OpenNormalSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) //
      U.toSubgroup.index = n} ≃
    {V : OpenNormalSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Λ)) //
      V.toSubgroup.index = n} :=
    { toFun := fun U ↦ ⟨e.openNormalSubgroupOrderIso U.1,
        (e.index_openNormalSubgroupOrderIso U.1).trans U.2⟩
      invFun := fun V ↦ ⟨e.openNormalSubgroupOrderIso.symm V.1,
        (e.symm.index_openNormalSubgroupOrderIso V.1).trans V.2⟩
      left_inv := fun U ↦ Subtype.ext (e.openNormalSubgroupOrderIso.left_inv U.1)
      right_inv := fun V ↦ Subtype.ext (e.openNormalSubgroupOrderIso.right_inv V.1) }
  (finiteIndexNormalSubgroupIndexEquivOpenNormalSubgroup Γ n).trans
    (mid.trans (finiteIndexNormalSubgroupIndexEquivOpenNormalSubgroup Λ n).symm)

/-- Profinitely isomorphic groups admit a bijection between their sets of finite-index normal
subgroups of each index `n`. -/
theorem ProfinitelyIsomorphic.nonempty_finiteIndexNormalSubgroupIndexEquiv
    {Γ : Type u} {Λ : Type v} [Group Γ] [Group Λ] (h : ProfinitelyIsomorphic Γ Λ) (n : ℕ) :
    Nonempty ({N : FiniteIndexNormalSubgroup Γ // N.toSubgroup.index = n} ≃
      {M : FiniteIndexNormalSubgroup Λ // M.toSubgroup.index = n}) :=
  let ⟨e⟩ := profinitelyIsomorphic_iff.mp h
  ⟨finiteIndexNormalSubgroupIndexEquivOfCompletionEquiv e n⟩

/-- **Profinite invariance of finite-index normal subgroup counts.** Profinitely isomorphic groups
have the same `Nat.card` of finite-index normal subgroups of each index `n`. -/
theorem ProfinitelyIsomorphic.natCard_finiteIndexNormalSubgroup_index_eq
    {Γ : Type u} {Λ : Type v} [Group Γ] [Group Λ] (h : ProfinitelyIsomorphic Γ Λ) (n : ℕ) :
    Nat.card {N : FiniteIndexNormalSubgroup Γ // N.toSubgroup.index = n} =
      Nat.card {M : FiniteIndexNormalSubgroup Λ // M.toSubgroup.index = n} :=
  let ⟨eqv⟩ := h.nonempty_finiteIndexNormalSubgroupIndexEquiv n
  Nat.card_congr eqv

/-- **Finiteness of index-`n` subgroup counts.** Every finitely generated group `Γ` has only
finitely many subgroups of each nonzero finite index `n`. -/
theorem finite_subgroup_index_eq (Γ : Type u) [Group Γ] [Group.FG Γ] {n : ℕ} (hn : n ≠ 0) :
    Finite {H : Subgroup Γ // H.index = n} := by
  have htfg := TauCeti.ProfiniteCompletion.isTopologicallyFinitelyGenerated (G := Γ)
  have := htfg.finite_openSubgroup_index_eq n
  exact Finite.of_equiv _ (subgroupIndexEquivOpenSubgroup Γ hn).symm

/-- **Finiteness of index-`n` normal subgroup counts.** Every finitely generated group `Γ` has only
finitely many finite-index normal subgroups of each index `n`. -/
theorem finite_finiteIndexNormalSubgroup_index_eq (Γ : Type u) [Group Γ] [Group.FG Γ] (n : ℕ) :
    Finite {N : FiniteIndexNormalSubgroup Γ // N.toSubgroup.index = n} := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty {N : FiniteIndexNormalSubgroup Γ // N.toSubgroup.index = 0} :=
      ⟨fun N ↦ Subgroup.index_ne_zero N.2⟩
    infer_instance
  · have := finite_subgroup_index_eq Γ hn
    exact Finite.of_injective
      (fun N : {N : FiniteIndexNormalSubgroup Γ // N.toSubgroup.index = n} ↦
        (⟨N.1.toSubgroup, N.2⟩ : {H : Subgroup Γ // H.index = n}))
      fun A B h ↦ Subtype.ext
        (FiniteIndexNormalSubgroup.toSubgroup_injective (congrArg Subtype.val h))

end IndexSpectrum

section RigidityAndContrast

/-- **Absolute profinite rigidity of finite groups.** Every finite group is absolutely profinitely
rigid. -/
theorem isProfinitelyRigid_of_finite (G : Type u) [Group G] [Finite G] : IsProfinitelyRigid G :=
  isProfinitelyRigid_iff_inProfiniteGenus.mpr
    ⟨inferInstance, inferInstance,
      fun _ _ h ↦ inProfiniteGenus_iff_nonempty_mulEquiv_of_finite.mp h⟩

end RigidityAndContrast

end Group

namespace CommGroup

/-- **Absolute profinite rigidity of finitely generated abelian groups.** Every finitely generated
commutative group is absolutely profinitely rigid. -/
theorem isProfinitelyRigid_of_fg (A : Type u) [CommGroup A] [Group.FG A] :
    Group.IsProfinitelyRigid A :=
  Group.isProfinitelyRigid_iff_inProfiniteGenus.mpr
    ⟨‹_›, CommGroup.residuallyFinite_of_fg A, fun Λ _ hΛ ↦ by
      have : Group.FG Λ := hΛ.fg
      have : Group.ResiduallyFinite Λ := hΛ.residuallyFinite
      have hcomm : ∀ x y : Λ, x * y = y * x := fun x y ↦ by
        by_contra hne
        have hcomm_ne : x * y * x⁻¹ * y⁻¹ ≠ 1 := fun h1 ↦
          hne (eq_mul_of_mul_inv_eq (eq_of_mul_inv_eq_one h1))
        obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hcomm_ne
        let Q := Λ ⧸ N.toSubgroup
        have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
        obtain ⟨f, hf⟩ :=
          ((Group.sameFiniteQuotients_iff.mp hΛ.sameFiniteQuotients) Q).mpr
            ⟨QuotientGroup.mk' N.toSubgroup, QuotientGroup.mk'_surjective N.toSubgroup⟩
        obtain ⟨a, ha⟩ := hf (QuotientGroup.mk x)
        obtain ⟨b, hb⟩ := hf (QuotientGroup.mk y)
        have hmk : (QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) : Q) = 1 := by
          change (QuotientGroup.mk x : Q) * (QuotientGroup.mk y : Q) *
              (QuotientGroup.mk x : Q)⁻¹ * (QuotientGroup.mk y : Q)⁻¹ = 1
          rw [← ha, ← hb, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
            mul_comm a b, mul_inv_cancel_right, mul_inv_cancel, map_one]
        exact hN ((QuotientGroup.eq_one_iff _).mp hmk)
      let cΛ : CommGroup Λ := { ‹Group Λ› with mul_comm := hcomm }
      exact @CommGroup.nonempty_mulEquiv_of_profinitelyIsomorphic A Λ _ _ cΛ hΛ.fg
        hΛ.profinitelyIsomorphic⟩

end CommGroup

namespace Group

section BaumslagAndWitnesses

/-- Non-vacuity witness on an infinite `[Nontrivial]` group: `Multiplicative ℤ` is absolutely
profinitely rigid. -/
theorem isProfinitelyRigid_multiplicative_int : IsProfinitelyRigid (Multiplicative ℤ) := by
  have : Group.FG (Multiplicative ℤ) := AddGroup.fg_iff_mul_fg.mp inferInstance
  exact CommGroup.isProfinitelyRigid_of_fg (Multiplicative ℤ)

/-- **Failure of relative profinite rigidity among virtually cyclic groups (`BaumslagGroupOne`).**
Baumslag's group `BaumslagGroupOne` is not profinitely rigid even relative to the class of finitely
generated, residually finite, virtually cyclic groups. -/
theorem not_isProfinitelyRigidIn_virtuallyCyclic_baumslagGroupOne :
    ¬ IsProfinitelyRigidIn
      (fun Λ [Group Λ] ↦
        Group.FG Λ ∧ Group.ResiduallyFinite Λ ∧ Group.IsVirtuallyCyclic Λ)
      BaumslagGroupOne := fun h ↦
  not_nonempty_mulEquiv_baumslagGroupOne_baumslagGroupTwo <|
    Group.isProfinitelyRigidIn_iff.mp h ⟨inferInstance, inferInstance, inferInstance⟩
      profinitelyIsomorphic_baumslagGroupOne_baumslagGroupTwo

/-- **Failure of relative profinite rigidity among virtually cyclic groups (`BaumslagGroupTwo`).**
Baumslag's group `BaumslagGroupTwo` is not profinitely rigid even relative to the class of finitely
generated, residually finite, virtually cyclic groups. -/
theorem not_isProfinitelyRigidIn_virtuallyCyclic_baumslagGroupTwo :
    ¬ IsProfinitelyRigidIn
      (fun Λ [Group Λ] ↦
        Group.FG Λ ∧ Group.ResiduallyFinite Λ ∧ Group.IsVirtuallyCyclic Λ)
      BaumslagGroupTwo := fun h ↦
  not_nonempty_mulEquiv_baumslagGroupOne_baumslagGroupTwo <|
    let ⟨e⟩ :=
      Group.isProfinitelyRigidIn_iff.mp h ⟨inferInstance, inferInstance, inferInstance⟩
      profinitelyIsomorphic_baumslagGroupOne_baumslagGroupTwo.symm
    ⟨e.symm⟩

/-- Baumslag's virtually infinite-cyclic group `BaumslagGroupOne` is not absolutely profinitely
rigid. -/
theorem not_isProfinitelyRigid_baumslagGroupOne : ¬ IsProfinitelyRigid BaumslagGroupOne :=
  fun h ↦ not_isProfinitelyRigidIn_virtuallyCyclic_baumslagGroupOne
    (h.isProfinitelyRigidIn fun _ _ hC ↦ ⟨hC.1, hC.2.1⟩)

/-- Baumslag's virtually infinite-cyclic group `BaumslagGroupTwo` is not absolutely profinitely
rigid. -/
theorem not_isProfinitelyRigid_baumslagGroupTwo : ¬ IsProfinitelyRigid BaumslagGroupTwo :=
  fun h ↦ not_isProfinitelyRigidIn_virtuallyCyclic_baumslagGroupTwo
    (h.isProfinitelyRigidIn fun _ _ hC ↦ ⟨hC.1, hC.2.1⟩)

/-- Domain-authentic `[Nontrivial]` positive witness for `Group.IsProfinitelyRigid`. -/
theorem exists_isProfinitelyRigid_nontrivial :
    ∃ (G : Type) (instG : Group G), Nontrivial G ∧ @IsProfinitelyRigid G instG :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, isProfinitelyRigid_multiplicative_int⟩

/-- Domain-authentic `[Nontrivial]` negative witness for `Group.IsProfinitelyRigid` among infinite,
finitely generated, residually finite, virtually cyclic groups. -/
theorem exists_not_isProfinitelyRigid_nontrivial :
    ∃ (G : Type) (instG : Group G),
      Nontrivial G ∧ Infinite G ∧ @Group.FG G instG ∧ @Group.ResiduallyFinite G instG ∧
        @Group.IsVirtuallyCyclic G instG ∧ ¬ @IsProfinitelyRigid G instG :=
  ⟨BaumslagGroupOne, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_isProfinitelyRigid_baumslagGroupOne⟩

end BaumslagAndWitnesses

end Group

end
