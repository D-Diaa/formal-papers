module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.AlgebraicGeometry.GroupAction.Inertia
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Fppf

import PaperLib.AlgebraicGeometry.Cover.Refinement

/-!
# Invariant Open Lattices, Restricted Automorphism Actions, and Inertia Criteria

For a scheme $X$ with a group action $\sigma \colon G \to \mathrm{Aut}(X)$, this module develops
the complete lattice $\mathcal{U}^G(X)$ of $G$-invariant opens, the orbit saturation and
finite-group invariant core Galois connections, the restricted action $\sigma|_U \colon G \to
\mathrm{Aut}(U)$ with section equivariance and Zariski locality of decomposition and inertia
groups, affine and global inertia criteria for free finite-group quotients and fppf torsor
squares, and Artin--Schreier and reflection witnesses on affine lines over $\mathbb{F}_2$ and
$\mathbb{Q}$.

## Main definitions

- `PaperLib.AlgebraicGeometry.Scheme.InvariantOpens`,
  `PaperLib.AlgebraicGeometry.Scheme.InvariantOpens.instCompleteLattice`,
  `PaperLib.AlgebraicGeometry.Scheme.Opens.orbitSaturation`,
  `PaperLib.AlgebraicGeometry.Scheme.InvariantOpens.giOrbitSaturation`,
  `PaperLib.AlgebraicGeometry.Scheme.Opens.invariantCore`,
  `PaperLib.AlgebraicGeometry.Scheme.InvariantOpens.gciInvariantCore`.
- `PaperLib.AlgebraicGeometry.Scheme.Opens.IsInvariant.restrictAction`,
  `PaperLib.AlgebraicGeometry.quotientDecompositionQuotientInertiaEquiv`,
  `PaperLib.AlgebraicGeometry.isColimitFppfYonedaCoforkOfInertiaEqBot`.
- `PaperLib.AlgebraicGeometry.artinSchreierMulSemiringAction`,
  `PaperLib.AlgebraicGeometry.genericPrimePolynomialZModTwo`,
  `PaperLib.AlgebraicGeometry.reflectionRatMulSemiringAction`,
  `PaperLib.AlgebraicGeometry.originPrimePolynomialRat`,
  `PaperLib.AlgebraicGeometry.basicOpenXPolynomialRat`.

## Main results

- `PaperLib.AlgebraicGeometry.Scheme.Opens.isInvariant_iff_le_preimage`,
  `PaperLib.AlgebraicGeometry.Scheme.Opens.isInvariant_iff_preimage_le`,
  `PaperLib.AlgebraicGeometry.Scheme.Opens.IsInvariant.topIso_hom_smul`,
  `PaperLib.AlgebraicGeometry.Scheme.Opens.IsInvariant.topIso_inv_smul`,
  `PaperLib.AlgebraicGeometry.Scheme.Opens.IsInvariant.decomposition_restrictAction`,
  `PaperLib.AlgebraicGeometry.Scheme.Opens.IsInvariant.inertia_restrictAction`,
  `PaperLib.AlgebraicGeometry.Scheme.Opens.IsInvariant.residueFieldMap_ι_comp_residueAction`.
- `PaperLib.AlgebraicGeometry.span_smul_sub_eq_top_iff_forall_notMem_inertia`,
  `PaperLib.AlgebraicGeometry.affine_inertia_free_tfae`,
  `PaperLib.AlgebraicGeometry.affine_inertia_free_tfae_of_finite`,
  `PaperLib.AlgebraicGeometry.global_inertia_free_tfae`,
  `PaperLib.AlgebraicGeometry.isFinite_projection_of_forall_inertia_eq_bot`,
  `PaperLib.AlgebraicGeometry.etale_projection_of_forall_inertia_eq_bot`,
  `PaperLib.AlgebraicGeometry.isPullback_projection_of_forall_inertia_eq_bot`.
- `PaperLib.AlgebraicGeometry.inertia_artinSchreier_eq_bot`,
  `PaperLib.AlgebraicGeometry.decomposition_artinSchreier_bot_eq_top`,
  `PaperLib.AlgebraicGeometry.inertia_reflectionRat_origin_eq_top`,
  `PaperLib.AlgebraicGeometry.inertia_restrictAction_basicOpenXRat_eq_bot`.

## References

* D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, Springer-Verlag,
  Berlin, 1994, doi:10.1007/978-3-642-57916-5.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017,
  doi:10.1017/9781316711736.
* A. Borel, *Linear Algebraic Groups*, Springer, New York, 1991,
  doi:10.1007/978-1-4612-0941-6.
* T. A. Springer, *Linear Algebraic Groups*, Birkhäuser, Boston, 1998,
  doi:10.1007/978-0-8176-4840-4.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open scoped Pointwise

namespace PaperLib

namespace AlgebraicGeometry

universe u v

/-! ### Invariant open lattice, orbit saturation, and invariant core -/

section InvariantOpens

variable {X : Scheme.{u}} {G : Type v} [Group G] {σ : G →* Aut X}

/-- An open `U` of `X` is `G`-invariant iff `U ≤ (σ g)⁻¹(U)` for every `g : G`. -/
theorem Scheme.Opens.isInvariant_iff_le_preimage {U : X.Opens} :
    U.IsInvariant σ ↔ ∀ g : G, U ≤ (σ g).asIso.hom ⁻¹ᵁ U := by
  refine ⟨fun hU g ↦ (hU.preimage_eq g).ge,
    fun h ↦ Scheme.Opens.isInvariant_iff.mpr fun g ↦ le_antisymm ?_ (h g)⟩
  calc (σ g).asIso.hom ⁻¹ᵁ U
      ≤ (σ g).asIso.hom ⁻¹ᵁ ((σ g⁻¹).asIso.hom ⁻¹ᵁ U) := Scheme.Hom.preimage_mono _ (h g⁻¹)
    _ = ((σ g).asIso.hom ≫ (σ g⁻¹).asIso.hom) ⁻¹ᵁ U := (Scheme.Hom.comp_preimage _ _ _).symm
    _ = U := by rw [map_inv, Aut.inv_asIso, Iso.symm_hom, Iso.hom_inv_id, Scheme.Hom.id_preimage]

/-- An open `U` of `X` is `G`-invariant iff `(σ g)⁻¹(U) ≤ U` for every `g : G`. -/
theorem Scheme.Opens.isInvariant_iff_preimage_le {U : X.Opens} :
    U.IsInvariant σ ↔ ∀ g : G, (σ g).asIso.hom ⁻¹ᵁ U ≤ U := by
  refine ⟨fun hU g ↦ (hU.preimage_eq g).le,
    fun h ↦ Scheme.Opens.isInvariant_iff.mpr fun g ↦ le_antisymm (h g) ?_⟩
  calc U = ((σ g).asIso.hom ≫ (σ g⁻¹).asIso.hom) ⁻¹ᵁ U := by
        rw [map_inv, Aut.inv_asIso, Iso.symm_hom, Iso.hom_inv_id, Scheme.Hom.id_preimage]
    _ = (σ g).asIso.hom ⁻¹ᵁ ((σ g⁻¹).asIso.hom ⁻¹ᵁ U) := Scheme.Hom.comp_preimage _ _ _
    _ ≤ (σ g).asIso.hom ⁻¹ᵁ U := Scheme.Hom.preimage_mono _ (h g⁻¹)

namespace Scheme.Opens.IsInvariant

variable (σ) in
/-- The empty open subset of `X` is `G`-invariant. -/
theorem bot : (⊥ : X.Opens).IsInvariant σ :=
  Scheme.Opens.isInvariant_iff.mpr fun _ ↦ Scheme.Hom.preimage_bot _

/-- The binary union of two `G`-invariant opens is `G`-invariant. -/
theorem sup {U V : X.Opens} (hU : U.IsInvariant σ) (hV : V.IsInvariant σ) :
    (U ⊔ V).IsInvariant σ :=
  Scheme.Opens.isInvariant_iff.mpr fun g ↦ by
    rw [Scheme.Hom.preimage_sup, hU.preimage_eq g, hV.preimage_eq g]

/-- Any indexed supremum of `G`-invariant opens is `G`-invariant. -/
theorem iSup {ι : Sort*} {f : ι → X.Opens} (hf : ∀ i, (f i).IsInvariant σ) :
    (⨆ i, f i).IsInvariant σ := Scheme.Opens.isInvariant_iff.mpr fun g ↦ by
  rw [Scheme.Hom.preimage_iSup]; exact iSup_congr fun i ↦ (hf i).preimage_eq g

/-- Any set supremum of `G`-invariant opens is `G`-invariant. -/
theorem sSup {S : Set X.Opens} (hS : ∀ U ∈ S, U.IsInvariant σ) : (sSup S).IsInvariant σ := by
  rw [sSup_eq_iSup]
  exact Scheme.Opens.IsInvariant.iSup fun U ↦ Scheme.Opens.IsInvariant.iSup fun hU ↦ hS U hU

/-- Any finite indexed infimum of `G`-invariant opens is `G`-invariant. -/
theorem iInf_of_finite {ι : Sort*} [Finite ι] {f : ι → X.Opens}
    (hf : ∀ i, (f i).IsInvariant σ) : (⨅ i, f i).IsInvariant σ := by
  refine Scheme.Opens.isInvariant_iff.mpr fun g ↦ SetLike.ext fun x ↦ ?_
  have hmem : ∀ y : X, y ∈ (⨅ i, f i : X.Opens) ↔ ∀ i, y ∈ f i := fun y ↦ by
    rw [← Equiv.plift.iInf_comp (g := f), ← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
    exact Equiv.plift.forall_congr_left
  rw [Scheme.Hom.mem_preimage, hmem, hmem]; exact forall_congr' fun i ↦ (hf i).apply_mem_iff g

end Scheme.Opens.IsInvariant

variable (σ) in
/-- The bundled poset $\mathcal{U}^G(X)$ of `G`-invariant open subsets of `X`. -/
@[ext] structure Scheme.InvariantOpens where
  /-- The underlying open subset of `X`. -/
  toOpens : X.Opens
  /-- Invariance of `toOpens` under `σ`. -/
  isInvariant' : toOpens.IsInvariant σ

namespace Scheme.InvariantOpens

/-- Coercion from `Scheme.InvariantOpens σ` to `X.Opens`. -/
instance instCoeOutOpens : CoeOut (Scheme.InvariantOpens σ) X.Opens := ⟨toOpens⟩

/-- `SetLike` structure on `Scheme.InvariantOpens σ` as subsets of `X`. -/
instance instSetLike : SetLike (Scheme.InvariantOpens σ) X where
  coe U := (U.toOpens : Set X)
  coe_injective _ _ h := Scheme.InvariantOpens.ext (SetLike.coe_injective h)

/-- Partial order on `Scheme.InvariantOpens σ` induced by inclusion of opens. -/
instance instPartialOrder : PartialOrder (Scheme.InvariantOpens σ) :=
  PartialOrder.lift toOpens fun _ _ ↦ Scheme.InvariantOpens.ext

/-- Membership in `U.toOpens` coincides with membership in `U`. -/
@[simp, grind =] theorem mem_toOpens {U : Scheme.InvariantOpens σ} {x : X} :
    x ∈ U.toOpens ↔ x ∈ U := Iff.rfl

/-- Membership in `⟨U, hU⟩ : Scheme.InvariantOpens σ` coincides with membership in `U`. -/
@[simp, grind =] theorem mem_mk {U : X.Opens} {hU : U.IsInvariant σ} {x : X} :
    x ∈ (⟨U, hU⟩ : Scheme.InvariantOpens σ) ↔ x ∈ U := Iff.rfl

/-- Every `U : Scheme.InvariantOpens σ` has `G`-invariant underlying open. -/
theorem isInvariant (U : Scheme.InvariantOpens σ) : U.toOpens.IsInvariant σ := U.isInvariant'

/-- Inclusion of underlying opens coincides with the order on `Scheme.InvariantOpens σ`. -/
@[simp, grind =] theorem toOpens_le_toOpens {U V : Scheme.InvariantOpens σ} :
    U.toOpens ≤ V.toOpens ↔ U ≤ V := Iff.rfl

/-- Order comparison on `Scheme.InvariantOpens.mk` reduces to inclusion of underlying opens. -/
@[simp, grind =] theorem mk_le_mk {U V : X.Opens} {hU : U.IsInvariant σ} {hV : V.IsInvariant σ} :
    (⟨U, hU⟩ : Scheme.InvariantOpens σ) ≤ ⟨V, hV⟩ ↔ U ≤ V := Iff.rfl

/-- `Scheme.InvariantOpens σ` forms a complete lattice extending `instPartialOrder`. -/
instance instCompleteLattice : CompleteLattice (Scheme.InvariantOpens σ) where
  __ := instPartialOrder
  sup U V := ⟨U.toOpens ⊔ V.toOpens, Scheme.Opens.IsInvariant.sup U.isInvariant' V.isInvariant'⟩
  le_sup_left _ _ := toOpens_le_toOpens.mp le_sup_left
  le_sup_right _ _ := toOpens_le_toOpens.mp le_sup_right
  sup_le _ _ _ h₁ h₂ := toOpens_le_toOpens.mp (sup_le h₁ h₂)
  inf U V := ⟨U.toOpens ⊓ V.toOpens, U.isInvariant'.inf V.isInvariant'⟩
  inf_le_left _ _ := toOpens_le_toOpens.mp inf_le_left
  inf_le_right _ _ := toOpens_le_toOpens.mp inf_le_right
  le_inf _ _ _ h₁ h₂ := toOpens_le_toOpens.mp (le_inf h₁ h₂)
  sSup S := ⟨⨆ V ∈ S, V.toOpens,
    Scheme.Opens.IsInvariant.iSup fun V ↦ Scheme.Opens.IsInvariant.iSup fun _ ↦ V.isInvariant'⟩
  isLUB_sSup _ :=
    ⟨fun _ hV ↦ toOpens_le_toOpens.mp
        (le_biSup (fun W : Scheme.InvariantOpens σ ↦ W.toOpens) hV),
      fun _ hW ↦ toOpens_le_toOpens.mp (iSup₂_le fun _ hV ↦ hW hV)⟩
  sInf S := ⟨sSup {W : X.Opens | W.IsInvariant σ ∧ ∀ V ∈ S, W ≤ V.toOpens},
    Scheme.Opens.IsInvariant.sSup fun _ hW ↦ hW.1⟩
  isGLB_sInf S :=
    ⟨fun V hV ↦ toOpens_le_toOpens.mp
        (sSup_le fun _ (hW : _ ∧ ∀ V ∈ S, _ ≤ V.toOpens) ↦ hW.2 V hV),
      fun W hW ↦ toOpens_le_toOpens.mp
        (le_sSup (s := {W' : X.Opens | W'.IsInvariant σ ∧ ∀ V ∈ S, W' ≤ V.toOpens})
          ⟨W.isInvariant', fun _ hV ↦ hW hV⟩)⟩
  top := ⟨⊤, .top σ⟩
  le_top _ := toOpens_le_toOpens.mp le_top
  bot := ⟨⊥, Scheme.Opens.IsInvariant.bot σ⟩
  bot_le _ := toOpens_le_toOpens.mp bot_le

/-- The underlying open of `⊥ : Scheme.InvariantOpens σ` is `⊥`. -/
@[simp] theorem toOpens_bot : (⊥ : Scheme.InvariantOpens σ).toOpens = ⊥ := (rfl)

/-- The underlying open of `⊤ : Scheme.InvariantOpens σ` is `⊤`. -/
@[simp] theorem toOpens_top : (⊤ : Scheme.InvariantOpens σ).toOpens = ⊤ := (rfl)

/-- The underlying open of `U ⊔ V` is `U.toOpens ⊔ V.toOpens`. -/
@[simp] theorem toOpens_sup (U V : Scheme.InvariantOpens σ) :
    (U ⊔ V).toOpens = U.toOpens ⊔ V.toOpens := (rfl)

/-- The underlying open of `U ⊓ V` is `U.toOpens ⊓ V.toOpens`. -/
@[simp] theorem toOpens_inf (U V : Scheme.InvariantOpens σ) :
    (U ⊓ V).toOpens = U.toOpens ⊓ V.toOpens := (rfl)

/-- The underlying open of `sSup S` is the union `⨆ V ∈ S, V.toOpens`. -/
@[simp] theorem toOpens_sSup (S : Set (Scheme.InvariantOpens σ)) :
    (sSup S).toOpens = ⨆ V ∈ S, V.toOpens := (rfl)

/-- The underlying open of `⨆ i, f i` is `⨆ i, (f i).toOpens`. -/
@[simp] theorem toOpens_iSup {ι : Sort*} (f : ι → Scheme.InvariantOpens σ) :
    (⨆ i, f i).toOpens = ⨆ i, (f i).toOpens := by
  change (sSup (Set.range f)).toOpens = ⨆ i, (f i).toOpens; rw [toOpens_sSup, iSup_range]

/-- For a finite index type `ι`, the underlying open of `⨅ i, f i` is `⨅ i, (f i).toOpens`. -/
@[simp] theorem toOpens_iInf_of_finite {ι : Sort*} [Finite ι] (f : ι → Scheme.InvariantOpens σ) :
    (⨅ i, f i).toOpens = ⨅ i, (f i).toOpens := by
  refine le_antisymm (le_iInf fun i ↦ toOpens_le_toOpens.mpr (iInf_le f i)) ?_
  let W : Scheme.InvariantOpens σ :=
    ⟨⨅ i, (f i).toOpens, Scheme.Opens.IsInvariant.iInf_of_finite fun i ↦ (f i).isInvariant'⟩
  exact toOpens_le_toOpens.mpr (le_iInf (a := W) fun i ↦ toOpens_le_toOpens.mp (iInf_le _ i))

end Scheme.InvariantOpens

variable (σ) in
/-- The **orbit saturation** $U^{\mathrm{sat}} = \bigcup_{g \in G} \sigma(g)^{-1}(U)$ of `U`. -/
def Scheme.Opens.orbitSaturation (U : X.Opens) : X.Opens := ⨆ g : G, (σ g).asIso.hom ⁻¹ᵁ U

/-- Unfolding equation for `Scheme.Opens.orbitSaturation`. -/
theorem Scheme.Opens.orbitSaturation_def (σ : G →* Aut X) (U : X.Opens) :
    Scheme.Opens.orbitSaturation σ U = ⨆ g : G, (σ g).asIso.hom ⁻¹ᵁ U := (rfl)

/-- A point `x` belongs to `Scheme.Opens.orbitSaturation σ U` iff some translate
`(σ g).asIso.hom x` lies in `U`. -/
@[grind =] theorem Scheme.Opens.mem_orbitSaturation_iff {U : X.Opens} {x : X} :
    x ∈ Scheme.Opens.orbitSaturation σ U ↔ ∃ g : G, (σ g).asIso.hom x ∈ U := by
  rw [orbitSaturation_def, Opens.mem_iSup]; rfl

/-- The orbit saturation of any open subset `U` is `G`-invariant. -/
theorem Scheme.Opens.isInvariant_orbitSaturation (σ : G →* Aut X) (U : X.Opens) :
    (Scheme.Opens.orbitSaturation σ U).IsInvariant σ := by
  refine Scheme.Opens.isInvariant_iff.mpr fun h ↦ SetLike.ext fun x ↦ ?_
  rw [Scheme.Hom.mem_preimage, mem_orbitSaturation_iff, mem_orbitSaturation_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g * h, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k * h⁻¹, ?_⟩⟩
  · rwa [map_mul, Aut.mul_asIso, Iso.trans_hom, Scheme.Hom.comp_apply]
  · rw [map_mul, Aut.mul_asIso, Iso.trans_hom, Scheme.Hom.comp_apply, map_inv, Aut.inv_asIso,
      Iso.symm_hom, ← Scheme.Hom.comp_apply (σ h).asIso.hom (σ h).asIso.inv x, Iso.hom_inv_id]
    exact hk

/-- Every open subset is contained in its orbit saturation. -/
theorem Scheme.Opens.le_orbitSaturation (σ : G →* Aut X) (U : X.Opens) :
    U ≤ Scheme.Opens.orbitSaturation σ U :=
  fun _ hx ↦ mem_orbitSaturation_iff.mpr ⟨1, by simpa using hx⟩

/-- For a `G`-invariant open `W`, `Scheme.Opens.orbitSaturation σ U ≤ W` iff `U ≤ W`. -/
@[simp] theorem Scheme.Opens.orbitSaturation_le_iff {U W : X.Opens} (hW : W.IsInvariant σ) :
    Scheme.Opens.orbitSaturation σ U ≤ W ↔ U ≤ W := by
  refine ⟨fun h ↦ (Scheme.Opens.le_orbitSaturation σ U).trans h, fun hUW _ hx ↦ ?_⟩
  obtain ⟨g, hg⟩ := mem_orbitSaturation_iff.mp hx; exact (hW.apply_mem_iff g).mp (hUW hg)

/-- An open `U` equals its orbit saturation iff `U` is `G`-invariant. -/
@[simp] theorem Scheme.Opens.orbitSaturation_eq_self_iff {U : X.Opens} :
    Scheme.Opens.orbitSaturation σ U = U ↔ U.IsInvariant σ :=
  ⟨fun h ↦ h ▸ Scheme.Opens.isInvariant_orbitSaturation σ U,
    fun hU ↦ le_antisymm ((orbitSaturation_le_iff hU).mpr le_rfl)
      (Scheme.Opens.le_orbitSaturation σ U)⟩

/-- A `G`-invariant open equals its orbit saturation. -/
theorem Scheme.Opens.IsInvariant.orbitSaturation_eq {U : X.Opens} (hU : U.IsInvariant σ) :
    Scheme.Opens.orbitSaturation σ U = U := Scheme.Opens.orbitSaturation_eq_self_iff.mpr hU

variable (σ) in
/-- Orbit saturation forms a `GaloisInsertion` from `X.Opens` into `Scheme.InvariantOpens σ`. -/
def Scheme.InvariantOpens.giOrbitSaturation :
    GaloisInsertion
      (fun U : X.Opens ↦
        (⟨Scheme.Opens.orbitSaturation σ U,
          Scheme.Opens.isInvariant_orbitSaturation σ U⟩ : Scheme.InvariantOpens σ))
      Scheme.InvariantOpens.toOpens where
  choice U h := ⟨U, Scheme.Opens.orbitSaturation_eq_self_iff.mp
    (le_antisymm h (Scheme.Opens.le_orbitSaturation σ U))⟩
  gc _ W := toOpens_le_toOpens.symm.trans (Scheme.Opens.orbitSaturation_le_iff W.isInvariant')
  le_l_u W := toOpens_le_toOpens.mp
    (Scheme.Opens.IsInvariant.orbitSaturation_eq W.isInvariant').ge
  choice_eq U h :=
    Scheme.InvariantOpens.ext (le_antisymm h (Scheme.Opens.le_orbitSaturation σ U)).symm

section InvariantCore

variable [Finite G]

variable (σ) in
/-- When `G` is finite, the **invariant core** $U^{\mathrm{core}} = \bigcap_{g \in G}
\sigma(g)^{-1}(U)$ of an open subset $U \subseteq X$. -/
def Scheme.Opens.invariantCore (U : X.Opens) : X.Opens :=
  ⟨⋂ g : G, ((σ g).asIso.hom ⁻¹ᵁ U : Set X),
    isOpen_iInter_of_finite fun g ↦ ((σ g).asIso.hom ⁻¹ᵁ U).isOpen⟩

/-- Unfolding equation for `Scheme.Opens.invariantCore`. -/
theorem Scheme.Opens.invariantCore_def (σ : G →* Aut X) (U : X.Opens) :
    Scheme.Opens.invariantCore σ U = ⟨⋂ g : G, ((σ g).asIso.hom ⁻¹ᵁ U : Set X),
      isOpen_iInter_of_finite fun g ↦ ((σ g).asIso.hom ⁻¹ᵁ U).isOpen⟩ := (rfl)

/-- Underlying set of `Scheme.Opens.invariantCore σ U` is the intersection of the preimages
of `U`. -/
@[simp] theorem Scheme.Opens.coe_invariantCore (σ : G →* Aut X) (U : X.Opens) :
    ((Scheme.Opens.invariantCore σ U : X.Opens) : Set X) =
      ⋂ g : G, ((σ g).asIso.hom ⁻¹ᵁ U : Set X) := (rfl)

/-- A point `x` belongs to `Scheme.Opens.invariantCore σ U` iff every translate
`(σ g).asIso.hom x` lies in `U`. -/
@[grind =] theorem Scheme.Opens.mem_invariantCore_iff {U : X.Opens} {x : X} :
    x ∈ Scheme.Opens.invariantCore σ U ↔ ∀ g : G, (σ g).asIso.hom x ∈ U := by
  rw [← SetLike.mem_coe, coe_invariantCore, Set.mem_iInter]; rfl

/-- When `G` is finite, the invariant core of any open subset `U` is `G`-invariant. -/
theorem Scheme.Opens.isInvariant_invariantCore (σ : G →* Aut X) (U : X.Opens) :
    (Scheme.Opens.invariantCore σ U).IsInvariant σ := by
  refine Scheme.Opens.isInvariant_iff.mpr fun h ↦ SetLike.ext fun x ↦ ?_
  rw [Scheme.Hom.mem_preimage, mem_invariantCore_iff, mem_invariantCore_iff]
  refine ⟨fun hx g ↦ ?_, fun hx g ↦ ?_⟩
  · have hgh := hx (g * h⁻¹)
    rw [map_mul, Aut.mul_asIso, Iso.trans_hom, Scheme.Hom.comp_apply, map_inv, Aut.inv_asIso,
      Iso.symm_hom, ← Scheme.Hom.comp_apply (σ h).asIso.hom (σ h).asIso.inv x,
      Iso.hom_inv_id] at hgh
    exact hgh
  · have hgh := hx (g * h)
    rwa [map_mul, Aut.mul_asIso, Iso.trans_hom, Scheme.Hom.comp_apply] at hgh

/-- The invariant core of `U` is contained in `U`. -/
theorem Scheme.Opens.invariantCore_le (σ : G →* Aut X) (U : X.Opens) :
    Scheme.Opens.invariantCore σ U ≤ U := fun _ hx ↦ by simpa using mem_invariantCore_iff.mp hx 1

/-- For a `G`-invariant open `W`, `W ≤ Scheme.Opens.invariantCore σ U` iff `W ≤ U`. -/
@[simp] theorem Scheme.Opens.le_invariantCore_iff {W U : X.Opens} (hW : W.IsInvariant σ) :
    W ≤ Scheme.Opens.invariantCore σ U ↔ W ≤ U :=
  ⟨fun h ↦ h.trans (Scheme.Opens.invariantCore_le σ U),
    fun hWU _ hx ↦ mem_invariantCore_iff.mpr fun g ↦ hWU ((hW.apply_mem_iff g).mpr hx)⟩

/-- An open `U` equals its invariant core iff `U` is `G`-invariant. -/
@[simp] theorem Scheme.Opens.invariantCore_eq_self_iff {U : X.Opens} :
    Scheme.Opens.invariantCore σ U = U ↔ U.IsInvariant σ :=
  ⟨fun h ↦ h ▸ Scheme.Opens.isInvariant_invariantCore σ U,
    fun hU ↦ le_antisymm (Scheme.Opens.invariantCore_le σ U) ((le_invariantCore_iff hU).mpr le_rfl)⟩

/-- A `G`-invariant open equals its invariant core. -/
theorem Scheme.Opens.IsInvariant.invariantCore_eq {U : X.Opens} (hU : U.IsInvariant σ) :
    Scheme.Opens.invariantCore σ U = U := Scheme.Opens.invariantCore_eq_self_iff.mpr hU

variable (σ) in
/-- When `G` is finite, the invariant core forms a `GaloisCoinsertion` from
`Scheme.InvariantOpens σ` into `X.Opens`. -/
def Scheme.InvariantOpens.gciInvariantCore :
    GaloisCoinsertion Scheme.InvariantOpens.toOpens
      (fun U : X.Opens ↦
        (⟨Scheme.Opens.invariantCore σ U,
          Scheme.Opens.isInvariant_invariantCore σ U⟩ : Scheme.InvariantOpens σ)) where
  choice U h := ⟨U, Scheme.Opens.invariantCore_eq_self_iff.mp
    (le_antisymm (Scheme.Opens.invariantCore_le σ U) h)⟩
  gc W U := (Scheme.Opens.le_invariantCore_iff W.isInvariant').symm.trans
    (toOpens_le_toOpens
      (V := ⟨Scheme.Opens.invariantCore σ U, Scheme.Opens.isInvariant_invariantCore σ U⟩))
  u_l_le W := toOpens_le_toOpens.mp
    (Scheme.Opens.IsInvariant.invariantCore_eq W.isInvariant').le
  choice_eq U h :=
    Scheme.InvariantOpens.ext (le_antisymm (Scheme.Opens.invariantCore_le σ U) h).symm

end InvariantCore

end InvariantOpens

/-! ### Restricted automorphism action, section equivariance, and Zariski locality -/

section RestrictAndInertia

variable {X : Scheme.{u}} {G : Type v} [Group G] {σ : G →* Aut X}

private lemma range_comp_aut_subset {U : X.Opens} (hU : U.IsInvariant σ) (g : G) :
    Set.range (U.ι ≫ (σ g).asIso.hom) ⊆ Set.range U.ι := by
  rintro _ ⟨y, rfl⟩; rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
  exact (hU.apply_mem_iff g).mpr y.2

private noncomputable def restrictHom {U : X.Opens} (hU : U.IsInvariant σ) (g : G) :
    U.toScheme ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι (U.ι ≫ (σ g).asIso.hom) (range_comp_aut_subset hU g)

@[reassoc] private lemma restrictHom_ι {U : X.Opens} (hU : U.IsInvariant σ) (g : G) :
    restrictHom hU g ≫ U.ι = U.ι ≫ (σ g).asIso.hom :=
  IsOpenImmersion.lift_fac U.ι (U.ι ≫ (σ g).asIso.hom) (range_comp_aut_subset hU g)

private lemma restrictHom_one {U : X.Opens} (hU : U.IsInvariant σ) :
    restrictHom hU 1 = 𝟙 U.toScheme := by
  rw [← cancel_mono U.ι, restrictHom_ι, map_one, Aut.one_asIso, Iso.refl_hom, Category.comp_id,
    Category.id_comp]

private lemma restrictHom_mul {U : X.Opens} (hU : U.IsInvariant σ) (g k : G) :
    restrictHom hU (g * k) = restrictHom hU k ≫ restrictHom hU g := by
  rw [← cancel_mono U.ι, restrictHom_ι, Category.assoc, restrictHom_ι, restrictHom_ι_assoc,
    map_mul, Aut.mul_asIso, Iso.trans_hom]

/-- For a `G`-invariant open `U` of `X`, the **restricted automorphism action**
$\sigma|_U \colon G \to \mathrm{Aut}(U)$ lifts $U.\iota \gg \sigma(g)$ across $U.\iota$. -/
noncomputable def Scheme.Opens.IsInvariant.restrictAction {U : X.Opens} (hU : U.IsInvariant σ) :
    G →* Aut U.toScheme where
  toFun g := .of
    { hom := restrictHom hU g
      inv := restrictHom hU g⁻¹
      hom_inv_id := by rw [← restrictHom_mul, inv_mul_cancel, restrictHom_one]
      inv_hom_id := by rw [← restrictHom_mul, mul_inv_cancel, restrictHom_one] }
  map_one' := Aut.ext (Iso.ext (restrictHom_one hU))
  map_mul' g k := Aut.ext (Iso.ext (restrictHom_mul hU g k))

/-- The restricted automorphism `(Scheme.Opens.IsInvariant.restrictAction hU g).asIso.hom`
intertwines `U.ι` with `(σ g).asIso.hom`. -/
@[reassoc (attr := simp)]
theorem Scheme.Opens.IsInvariant.restrictAction_asIso_hom_ι {U : X.Opens} (hU : U.IsInvariant σ)
    (g : G) :
    (Scheme.Opens.IsInvariant.restrictAction hU g).asIso.hom ≫ U.ι = U.ι ≫ (σ g).asIso.hom :=
  restrictHom_ι hU g

/-- The inverse restricted automorphism `(Scheme.Opens.IsInvariant.restrictAction hU g).asIso.inv`
intertwines `U.ι` with `(σ g).asIso.inv`. -/
@[reassoc (attr := simp)]
theorem Scheme.Opens.IsInvariant.restrictAction_asIso_inv_ι {U : X.Opens} (hU : U.IsInvariant σ)
    (g : G) :
    (Scheme.Opens.IsInvariant.restrictAction hU g).asIso.inv ≫ U.ι = U.ι ≫ (σ g).asIso.inv := by
  have h := Scheme.Opens.IsInvariant.restrictAction_asIso_hom_ι hU g⁻¹
  rwa [map_inv, Aut.inv_asIso, Iso.symm_hom, map_inv, Aut.inv_asIso, Iso.symm_hom] at h

/-- On underlying points, `U.ι` intertwines
`(Scheme.Opens.IsInvariant.restrictAction hU g).asIso.hom` with `(σ g).asIso.hom`. -/
@[simp] theorem Scheme.Opens.IsInvariant.ι_apply_restrictAction {U : X.Opens}
    (hU : U.IsInvariant σ) (g : G) (y : U.toScheme) :
    U.ι ((Scheme.Opens.IsInvariant.restrictAction hU g).asIso.hom y) = (σ g).asIso.hom (U.ι y) := by
  rw [← Scheme.Hom.comp_apply, Scheme.Opens.IsInvariant.restrictAction_asIso_hom_ι hU,
    Scheme.Hom.comp_apply]

/-- Uniqueness characterization of `Scheme.Opens.IsInvariant.restrictAction hU g` via `U.ι`. -/
theorem Scheme.Opens.IsInvariant.eq_restrictAction_iff {U : X.Opens} (hU : U.IsInvariant σ)
    (g : G) (τ : Aut U.toScheme) :
    τ = Scheme.Opens.IsInvariant.restrictAction hU g ↔
      τ.asIso.hom ≫ U.ι = U.ι ≫ (σ g).asIso.hom := by
  refine ⟨fun h ↦ h ▸ Scheme.Opens.IsInvariant.restrictAction_asIso_hom_ι hU g,
    fun h ↦ Aut.ext (Iso.ext ?_)⟩
  rw [← cancel_mono U.ι, h, Scheme.Opens.IsInvariant.restrictAction_asIso_hom_ι hU]

/-- `Scheme.Opens.IsInvariant.restrictAction hU g` is the unique automorphism of `U.toScheme`
intertwining `U.ι` and `σ g`. -/
theorem Scheme.Opens.IsInvariant.existsUnique_comp_ι_eq {U : X.Opens} (hU : U.IsInvariant σ)
    (g : G) : ∃! τ : Aut U.toScheme, τ.asIso.hom ≫ U.ι = U.ι ≫ (σ g).asIso.hom :=
  ⟨Scheme.Opens.IsInvariant.restrictAction hU g,
    Scheme.Opens.IsInvariant.restrictAction_asIso_hom_ι hU g,
    fun _ hτ ↦ (Scheme.Opens.IsInvariant.eq_restrictAction_iff hU g _).mpr hτ⟩

/-- `U.topIso.inv : Γ(X, U) ⟶ Γ(U.toScheme, ⊤)` is `G`-equivariant between
`Scheme.sectionsMulSemiringAction σ hU` and `Scheme.globalSectionsMulSemiringAction`. -/
theorem Scheme.Opens.IsInvariant.topIso_inv_smul {U : X.Opens} (hU : U.IsInvariant σ)
    (g : G) (b : Γ(X, U)) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    let _ := Scheme.globalSectionsMulSemiringAction (Scheme.Opens.IsInvariant.restrictAction hU)
    U.topIso.inv (g • b) = g • U.topIso.inv b := by
  dsimp only
  let _ := Scheme.sectionsMulSemiringAction σ hU
  let _ := Scheme.globalSectionsMulSemiringAction (Scheme.Opens.IsInvariant.restrictAction hU)
  have hinv : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    rw [← cancel_epi U.topIso.hom, Iso.hom_inv_id]; ext s
    rw [CommRingCat.comp_apply, CommRingCat.id_apply]
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
    exact congr($((X.presheaf.map_comp _ _).symm.trans (X.presheaf.map_id _)) s)
  rw [Scheme.sectionsMulSemiringAction_smul_def, Scheme.globalSectionsMulSemiringAction_smul_def,
    ← hinv, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.congr_appLE _ (Scheme.Opens.IsInvariant.restrictAction_asIso_hom_ι hU g⁻¹).symm
      U ⊤ _ (by rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]; exact le_top),
    ← Scheme.Hom.appLE_comp_appLE _ _ U ⊤ ⊤ U.ι_preimage_self.ge le_rfl, CommRingCat.comp_apply]
  exact congr($((Scheme.Hom.appLE_eq_app
    (f := (Scheme.Opens.IsInvariant.restrictAction hU g⁻¹).asIso.hom) (U := ⊤))) _)

/-- `U.topIso.hom : Γ(U.toScheme, ⊤) ⟶ Γ(X, U)` is `G`-equivariant between
`Scheme.globalSectionsMulSemiringAction` and `Scheme.sectionsMulSemiringAction σ hU`. -/
theorem Scheme.Opens.IsInvariant.topIso_hom_smul {U : X.Opens} (hU : U.IsInvariant σ)
    (g : G) (a : Γ(U.toScheme, ⊤)) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    let _ := Scheme.globalSectionsMulSemiringAction (Scheme.Opens.IsInvariant.restrictAction hU)
    U.topIso.hom (g • a) = g • U.topIso.hom a := by
  dsimp only
  let _ := Scheme.sectionsMulSemiringAction σ hU
  let _ := Scheme.globalSectionsMulSemiringAction (Scheme.Opens.IsInvariant.restrictAction hU)
  apply (ConcreteCategory.bijective_of_isIso U.topIso.inv).1
  rw [Iso.hom_inv_id_apply, Scheme.Opens.IsInvariant.topIso_inv_smul hU, Iso.hom_inv_id_apply]

section Locality

open TauCeti.SchemeInertia

/-- Along an equivariant open immersion `j : V ⟶ X`, `decomposition τ y = decomposition σ (j y)`. -/
theorem decomposition_of_isOpenImmersion {V : Scheme.{u}} {τ : G →* Aut V} (j : V ⟶ X)
    [IsOpenImmersion j] (hj : ∀ g : G, (τ g).asIso.hom ≫ j = j ≫ (σ g).asIso.hom) (y : V) :
    decomposition τ y = decomposition σ (j y) := by
  ext g; rw [mem_decomposition, mem_decomposition, ← j.isOpenEmbedding.injective.eq_iff,
    ← Scheme.Hom.comp_apply, hj g, Scheme.Hom.comp_apply]

/-- Along any equivariant open immersion `j : V ⟶ X`, `inertia τ y = inertia σ (j y)`. -/
theorem inertia_of_isOpenImmersion {V : Scheme.{u}} {τ : G →* Aut V} (j : V ⟶ X)
    [IsOpenImmersion j] (hj : ∀ g : G, (τ g).asIso.hom ≫ j = j ≫ (σ g).asIso.hom) (y : V) :
    inertia τ y = inertia σ (j y) := by
  ext g; rw [mem_inertia, mem_inertia, ← cancel_mono j, Category.assoc, hj g,
    ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc j y,
    ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField j y, cancel_epi]

/-- Along any equivariant open immersion `j : V ⟶ X`, `j.residueFieldMap y` intertwines
`residueAction σ (j y)` and `residueAction τ y`. -/
@[reassoc] theorem residueFieldMap_comp_residueAction_of_isOpenImmersion {V : Scheme.{u}}
    {τ : G →* Aut V} (j : V ⟶ X) [IsOpenImmersion j]
    (hj : ∀ g : G, (τ g).asIso.hom ≫ j = j ≫ (σ g).asIso.hom) (y : V) {g : G}
    (hg : g ∈ decomposition τ y) :
    j.residueFieldMap y ≫ (residueAction τ y ⟨g, hg⟩).asIso.hom =
      (residueAction σ (j y) ⟨g, decomposition_of_isOpenImmersion j hj y ▸ hg⟩).asIso.hom ≫
        j.residueFieldMap y := by
  apply Scheme.eq_of_SpecMap_comp_fromSpecResidueField
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    SpecMap_residueAction_fromSpecResidueField_assoc, hj g⁻¹,
    SpecMap_residueAction_fromSpecResidueField,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc]

/-- **Zariski locality of decomposition groups** on a `G`-invariant open subscheme. -/
@[simp] theorem Scheme.Opens.IsInvariant.decomposition_restrictAction {U : X.Opens}
    (hU : U.IsInvariant σ) (y : U.toScheme) :
    decomposition (Scheme.Opens.IsInvariant.restrictAction hU) y = decomposition σ (U.ι y) :=
  decomposition_of_isOpenImmersion U.ι (Scheme.Opens.IsInvariant.restrictAction_asIso_hom_ι hU) y

/-- **Zariski locality of inertia groups** on a `G`-invariant open subscheme. -/
@[simp] theorem Scheme.Opens.IsInvariant.inertia_restrictAction {U : X.Opens}
    (hU : U.IsInvariant σ) (y : U.toScheme) :
    inertia (Scheme.Opens.IsInvariant.restrictAction hU) y = inertia σ (U.ι y) :=
  inertia_of_isOpenImmersion U.ι (Scheme.Opens.IsInvariant.restrictAction_asIso_hom_ι hU) y

/-- On a `G`-invariant open `U`, `U.ι.residueFieldMap y` intertwines `residueAction σ (U.ι y)` and
`residueAction (Scheme.Opens.IsInvariant.restrictAction hU) y`. -/
@[reassoc] theorem Scheme.Opens.IsInvariant.residueFieldMap_ι_comp_residueAction {U : X.Opens}
    (hU : U.IsInvariant σ) (y : U.toScheme) {g : G}
    (hg : g ∈ decomposition (Scheme.Opens.IsInvariant.restrictAction hU) y) :
    U.ι.residueFieldMap y ≫
        (residueAction (Scheme.Opens.IsInvariant.restrictAction hU) y ⟨g, hg⟩).asIso.hom =
      (residueAction σ (U.ι y)
          ⟨g, Scheme.Opens.IsInvariant.decomposition_restrictAction hU y ▸ hg⟩).asIso.hom ≫
        U.ι.residueFieldMap y :=
  residueFieldMap_comp_residueAction_of_isOpenImmersion U.ι
    (Scheme.Opens.IsInvariant.restrictAction_asIso_hom_ι hU) y hg

end Locality

end RestrictAndInertia

/-! ### Residue-field Galois sequence and inertia criteria for free quotients -/

section InertiaFreeQuotient

open TauCeti.SchemeInertia TauCeti.AffineInvariantQuotient TauCeti.InvariantQuotient

/-- **Geometric-point characterization of trivial inertia.** On any scheme `X` with action `σ`, all
inertia groups vanish iff no `g ≠ 1` fixes any field-valued point `Spec K ⟶ X`. -/
theorem forall_inertia_eq_bot_iff_forall_field_comp_eq_self {X : Scheme.{u}} {G : Type v}
    [Group G] (σ : G →* Aut X) :
    (∀ x : X, inertia σ x = ⊥) ↔ ∀ (K : Type u) [Field K] (f : Spec (.of K) ⟶ X) (g : G),
      f ≫ (σ g).asIso.hom = f → g = 1 := by
  refine ⟨fun hI K _ f g hf ↦ ?_, fun h x ↦ eq_bot_iff.mpr fun g hg ↦ ?_⟩
  · have hg := (comp_eq_self_iff_mem_inertia σ f).mp hf; rw [hI] at hg; exact Subgroup.mem_bot.mp hg
  · exact h (X.residueField x) (X.fromSpecResidueField x) g ((mem_inertia σ).mp hg)

section AffineDictionary

variable (A : Type u) (G : Type v) [CommRing A] [Group G] [MulSemiringAction G A]

variable {A G} in
/-- **Single-element affine inertia--ideal dictionary.** For `g : G` acting on `A`, `g • a - a`
generates `⊤` iff `g ∉ inertia (specAction A G) P` for all `P : Spec A`. -/
theorem span_smul_sub_eq_top_iff_forall_notMem_inertia (g : G) :
    Ideal.span (Set.range fun a : A ↦ g • a - a) = ⊤ ↔
      ∀ P : Spec (.of A), g ∉ inertia (specAction A G) P := by
  have hmem : ∀ P : Spec (.of A), g ∈ inertia (specAction A G) P ↔
      Ideal.span (Set.range fun a : A ↦ g • a - a) ≤ P.asIdeal := fun P ↦ by
    rw [inertia_specAction, Ideal.mem_inertia, Ideal.span_le, Set.range_subset_iff]; rfl
  refine ⟨fun htop P hg ↦ P.isPrime.ne_top (top_unique (htop ▸ (hmem P).mp hg)), fun h ↦ ?_⟩
  by_contra hne; obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  exact h (⟨𝔪, h𝔪.isPrime⟩ : PrimeSpectrum A) ((hmem ⟨𝔪, h𝔪.isPrime⟩).mpr hle)

/-- `⟨g • a - a | a ∈ A⟩ = ⊤` for all `g ≠ 1` iff every point of `Spec A` has trivial inertia. -/
theorem forall_span_smul_sub_eq_top_iff_forall_inertia_eq_bot :
    (∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : A ↦ g • a - a) = ⊤) ↔
      ∀ P : Spec (.of A), inertia (specAction A G) P = ⊥ := by
  refine ⟨fun h P ↦ eq_bot_iff.mpr fun g hg ↦ ?_, fun h g hg1 ↦ ?_⟩
  · rw [Subgroup.mem_bot]; by_contra hg1
    exact (span_smul_sub_eq_top_iff_forall_notMem_inertia g).mp (h g hg1) P hg
  · refine (span_smul_sub_eq_top_iff_forall_notMem_inertia g).mpr fun P hg ↦ hg1 ?_
    rwa [h P, Subgroup.mem_bot] at hg

/-- `⟨g • a - a | a ∈ A⟩ = ⊤` for all `g ≠ 1` iff `G` acts freely on field-valued points. -/
theorem forall_span_smul_sub_eq_top_iff_forall_field_comp_eq_self :
    (∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : A ↦ g • a - a) = ⊤) ↔
      ∀ (K : Type u) [Field K] (f : Spec (.of K) ⟶ Spec (.of A)) (g : G),
        f ≫ (specAction A G g).asIso.hom = f → g = 1 :=
  (forall_span_smul_sub_eq_top_iff_forall_inertia_eq_bot A G).trans
    (forall_inertia_eq_bot_iff_forall_field_comp_eq_self (specAction A G))

/-- **Three-way affine freeness equivalence** for an arbitrary group `G` acting on `A`. -/
theorem affine_inertia_free_tfae :
    [∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : A ↦ g • a - a) = ⊤,
      ∀ P : Spec (.of A), inertia (specAction A G) P = ⊥,
      ∀ (K : Type u) [Field K] (f : Spec (.of K) ⟶ Spec (.of A)) (g : G),
        f ≫ (specAction A G g).asIso.hom = f → g = 1].TFAE := by
  tfae_have 1 ↔ 2 := forall_span_smul_sub_eq_top_iff_forall_inertia_eq_bot A G
  tfae_have 2 ↔ 3 := forall_inertia_eq_bot_iff_forall_field_comp_eq_self (specAction A G)
  tfae_finish

/-- When `G` is finite, `IsIso (actionMap A G)` iff all inertia groups on `Spec A` vanish. -/
theorem isIso_actionMap_iff_forall_inertia_eq_bot [Finite G] :
    IsIso (actionMap A G) ↔ ∀ P : Spec (.of A), inertia (specAction A G) P = ⊥ :=
  (isIso_actionMap_iff A G).trans (forall_span_smul_sub_eq_top_iff_forall_inertia_eq_bot A G)

/-- When `G` is finite, `IsIso (actionMap A G)` iff `G` acts freely on field-valued points. -/
theorem isIso_actionMap_iff_forall_field_comp_eq_self [Finite G] :
    IsIso (actionMap A G) ↔ ∀ (K : Type u) [Field K] (f : Spec (.of K) ⟶ Spec (.of A)) (g : G),
      f ≫ (specAction A G g).asIso.hom = f → g = 1 :=
  (isIso_actionMap_iff A G).trans (forall_span_smul_sub_eq_top_iff_forall_field_comp_eq_self A G)

/-- **Four-way finite-group affine freeness equivalence** including `IsIso (actionMap A G)`. -/
theorem affine_inertia_free_tfae_of_finite [Finite G] :
    [∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : A ↦ g • a - a) = ⊤,
      ∀ P : Spec (.of A), inertia (specAction A G) P = ⊥,
      ∀ (K : Type u) [Field K] (f : Spec (.of K) ⟶ Spec (.of A)) (g : G),
        f ≫ (specAction A G g).asIso.hom = f → g = 1,
      IsIso (actionMap A G)].TFAE := by
  tfae_have 1 ↔ 2 := forall_span_smul_sub_eq_top_iff_forall_inertia_eq_bot A G
  tfae_have 2 ↔ 3 := forall_inertia_eq_bot_iff_forall_field_comp_eq_self (specAction A G)
  tfae_have 4 ↔ 1 := isIso_actionMap_iff A G
  tfae_finish

end AffineDictionary

section GlobalQuotient

variable {X : Scheme.{u}} {G : Type v} [Group G] {σ : G →* Aut X}

/-- On an invariant affine open `U` of `X`, `⟨g • a - a | a ∈ Γ(X, U)⟩ = ⊤` for all `g ≠ 1` iff
`inertia σ x = ⊥` for every `x ∈ U`. -/
theorem chart_span_smul_sub_eq_top_iff_forall_mem_inertia_eq_bot (U : InvariantAffineOpens σ) :
    (let _ := Scheme.sectionsMulSemiringAction σ U.2.2
      ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : Γ(X, U.1) ↦ g • a - a) = ⊤) ↔
      ∀ x ∈ U.1, inertia σ x = ⊥ := by
  dsimp only; let _ := Scheme.sectionsMulSemiringAction σ U.2.2
  rw [forall_span_smul_sub_eq_top_iff_forall_inertia_eq_bot]
  have hloc := inertia_of_isOpenImmersion U.2.1.fromSpec (specAction_fromSpec U.2.1 U.2.2)
  refine ⟨fun h x hx ↦ ?_, fun h P ↦ (hloc P).trans (h _ (U.2.1.range_fromSpec.le ⟨P, rfl⟩))⟩
  obtain ⟨P, rfl⟩ := U.2.1.range_fromSpec.ge hx; exact (hloc P).symm.trans (h P)

/-- Under `HasInvariantAffineCover σ`, every point `x : X` lies in some `G`-invariant affine
open `U : InvariantAffineOpens σ`. -/
theorem exists_invariantAffineOpen_mem (hσ : HasInvariantAffineCover σ) (x : X) :
    ∃ U : InvariantAffineOpens σ, x ∈ U.1 :=
  let U : InvariantAffineOpens σ := (invariantAffineCover σ hσ).idx x
  ⟨U, U.2.1.range_fromSpec.le ((invariantAffineCover σ hσ).covers x)⟩

/-- Under `HasInvariantAffineCover σ`, all inertia groups vanish iff `g • a - a` (`g ≠ 1`)
generates `⊤` on every invariant affine open `U`. -/
theorem forall_inertia_eq_bot_iff_forall_chart_span_eq_top (hσ : HasInvariantAffineCover σ) :
    (∀ x : X, inertia σ x = ⊥) ↔ ∀ U : InvariantAffineOpens σ,
      let _ := Scheme.sectionsMulSemiringAction σ U.2.2
      ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : Γ(X, U.1) ↦ g • a - a) = ⊤ := by
  refine ⟨fun hI U ↦ (chart_span_smul_sub_eq_top_iff_forall_mem_inertia_eq_bot U).mpr
    fun x _ ↦ hI x, fun h x ↦ ?_⟩
  obtain ⟨U, hxU⟩ := exists_invariantAffineOpen_mem hσ x
  exact (chart_span_smul_sub_eq_top_iff_forall_mem_inertia_eq_bot U).mp (h U) x hxU

/-- Under `HasInvariantAffineCover σ`, all inertia groups vanish iff `X` is covered by invariant
affine opens on which `g • a - a` (`g ≠ 1`) generates `⊤`. -/
theorem forall_inertia_eq_bot_iff_exists_chart_span_eq_top (hσ : HasInvariantAffineCover σ) :
    (∀ x : X, inertia σ x = ⊥) ↔ ∀ x : X, ∃ U : InvariantAffineOpens σ, x ∈ U.1 ∧
      let _ := Scheme.sectionsMulSemiringAction σ U.2.2
      ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : Γ(X, U.1) ↦ g • a - a) = ⊤ := by
  refine ⟨fun hI x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨U, hxU⟩ := exists_invariantAffineOpen_mem hσ x
    exact ⟨U, hxU, (chart_span_smul_sub_eq_top_iff_forall_mem_inertia_eq_bot U).mpr fun y _ ↦ hI y⟩
  · obtain ⟨U, hxU, hU⟩ := h x
    exact (chart_span_smul_sub_eq_top_iff_forall_mem_inertia_eq_bot U).mp hU x hxU

/-- Under `HasInvariantAffineCover σ`, `G` acts freely on field-valued points iff `g • a - a`
(`g ≠ 1`) generates `⊤` on every invariant affine open `U`. -/
theorem forall_field_comp_eq_self_iff_forall_chart_span_eq_top (hσ : HasInvariantAffineCover σ) :
    (∀ (K : Type u) [Field K] (f : Spec (.of K) ⟶ X) (g : G), f ≫ (σ g).asIso.hom = f → g = 1) ↔
      ∀ U : InvariantAffineOpens σ, let _ := Scheme.sectionsMulSemiringAction σ U.2.2
        ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : Γ(X, U.1) ↦ g • a - a) = ⊤ :=
  (forall_inertia_eq_bot_iff_forall_field_comp_eq_self σ).symm.trans
    (forall_inertia_eq_bot_iff_forall_chart_span_eq_top hσ)

/-- Under `HasInvariantAffineCover σ`, `G` acts freely on field-valued points iff `X` is covered by
invariant affine opens on which `g • a - a` (`g ≠ 1`) generates `⊤`. -/
theorem forall_field_comp_eq_self_iff_exists_chart_span_eq_top (hσ : HasInvariantAffineCover σ) :
    (∀ (K : Type u) [Field K] (f : Spec (.of K) ⟶ X) (g : G), f ≫ (σ g).asIso.hom = f → g = 1) ↔
      ∀ x : X, ∃ U : InvariantAffineOpens σ, x ∈ U.1 ∧
        let _ := Scheme.sectionsMulSemiringAction σ U.2.2
        ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : Γ(X, U.1) ↦ g • a - a) = ⊤ :=
  (forall_inertia_eq_bot_iff_forall_field_comp_eq_self σ).symm.trans
    (forall_inertia_eq_bot_iff_exists_chart_span_eq_top hσ)

/-- Under `HasInvariantAffineCover σ`, `g • a - a` (`g ≠ 1`) generates `⊤` on every invariant affine
open iff `X` is covered by invariant affine opens with that property. -/
theorem forall_chart_span_eq_top_iff_exists_chart_span_eq_top (hσ : HasInvariantAffineCover σ) :
    (∀ U : InvariantAffineOpens σ, let _ := Scheme.sectionsMulSemiringAction σ U.2.2
        ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : Γ(X, U.1) ↦ g • a - a) = ⊤) ↔
      ∀ x : X, ∃ U : InvariantAffineOpens σ, x ∈ U.1 ∧
        let _ := Scheme.sectionsMulSemiringAction σ U.2.2
        ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : Γ(X, U.1) ↦ g • a - a) = ⊤ :=
  (forall_inertia_eq_bot_iff_forall_chart_span_eq_top hσ).symm.trans
    (forall_inertia_eq_bot_iff_exists_chart_span_eq_top hσ)

/-- **Four-way global freeness equivalence** under `HasInvariantAffineCover σ`. -/
theorem global_inertia_free_tfae (hσ : HasInvariantAffineCover σ) :
    [∀ x : X, inertia σ x = ⊥,
      ∀ (K : Type u) [Field K] (f : Spec (.of K) ⟶ X) (g : G), f ≫ (σ g).asIso.hom = f → g = 1,
      ∀ U : InvariantAffineOpens σ, let _ := Scheme.sectionsMulSemiringAction σ U.2.2
        ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : Γ(X, U.1) ↦ g • a - a) = ⊤,
      ∀ x : X, ∃ U : InvariantAffineOpens σ, x ∈ U.1 ∧
        let _ := Scheme.sectionsMulSemiringAction σ U.2.2
        ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : Γ(X, U.1) ↦ g • a - a) = ⊤].TFAE := by
  tfae_have 1 ↔ 2 := forall_inertia_eq_bot_iff_forall_field_comp_eq_self σ
  tfae_have 1 ↔ 3 := forall_inertia_eq_bot_iff_forall_chart_span_eq_top hσ
  tfae_have 1 ↔ 4 := forall_inertia_eq_bot_iff_exists_chart_span_eq_top hσ
  tfae_finish

section FiniteGlobalQuotient

variable [Finite G] (hσ : HasInvariantAffineCover σ)

/-- **Surjectivity of the residue-field Galois action** for `π = projection σ hσ : X ⟶ X/G`. -/
theorem quotientResidueAlgAction_surjective (x : X) :
    Function.Surjective (residueAlgAction σ (TauCeti.InvariantQuotient.projection σ hσ)
      (asIso_hom_projection hσ) x) :=
  residueAlgAction_surjective σ (TauCeti.InvariantQuotient.projection σ hσ)
    (asIso_hom_projection hσ) (fun h ↦ exists_comp_eq_of_comp_projection_eq hσ h) x

/-- Kernel of the residue-extension action of `decomposition σ x` over `X/G`. -/
theorem ker_quotientResidueAlgAction (x : X) :
    (residueAlgAction σ (TauCeti.InvariantQuotient.projection σ hσ)
      (asIso_hom_projection hσ) x).ker = (inertia σ x).subgroupOf (decomposition σ x) :=
  ker_residueAlgAction σ (TauCeti.InvariantQuotient.projection σ hσ) (asIso_hom_projection hσ) x

/-- **Residue-field Galois isomorphism** $D_x(\sigma) / I_x(\sigma) \simeq
\mathrm{Aut}_{\kappa(\pi(x))}(\kappa(x))$ for the glued finite-group quotient `π : X ⟶ X/G`. -/
noncomputable def quotientDecompositionQuotientInertiaEquiv (x : X) :
    let _ := ((TauCeti.InvariantQuotient.projection σ hσ).residueFieldMap x).hom.toAlgebra
    decomposition σ x ⧸ (inertia σ x).subgroupOf (decomposition σ x) ≃*
      (X.residueField x ≃ₐ[(TauCeti.InvariantQuotient.quotient σ).residueField
        (TauCeti.InvariantQuotient.projection σ hσ x)] X.residueField x) :=
  decompositionQuotientInertiaEquiv σ (TauCeti.InvariantQuotient.projection σ hσ)
    (asIso_hom_projection hσ) (fun h ↦ exists_comp_eq_of_comp_projection_eq hσ h) x

/-- Evaluating `quotientDecompositionQuotientInertiaEquiv hσ x` on a coset `g` yields
`residueAlgAction` on `g`. -/
@[simp] theorem quotientDecompositionQuotientInertiaEquiv_mk (x : X) (g : decomposition σ x) :
    quotientDecompositionQuotientInertiaEquiv hσ x g =
      residueAlgAction σ (TauCeti.InvariantQuotient.projection σ hσ)
        (asIso_hom_projection hσ) x g :=
  decompositionQuotientInertiaEquiv_mk σ (TauCeti.InvariantQuotient.projection σ hσ)
    (asIso_hom_projection hσ) (fun h ↦ exists_comp_eq_of_comp_projection_eq hσ h) x g

/-- When all inertia groups vanish on `X`, `projection σ hσ : X ⟶ X/G` is finite. -/
theorem isFinite_projection_of_forall_inertia_eq_bot (hI : ∀ x : X, inertia σ x = ⊥) :
    IsFinite (TauCeti.InvariantQuotient.projection σ hσ) :=
  isFinite_projection_of_free hσ ((forall_inertia_eq_bot_iff_exists_chart_span_eq_top hσ).mp hI)

/-- When all inertia groups vanish on `X`, `projection σ hσ : X ⟶ X/G` is étale. -/
theorem etale_projection_of_forall_inertia_eq_bot (hI : ∀ x : X, inertia σ x = ⊥) :
    Etale (TauCeti.InvariantQuotient.projection σ hσ) :=
  etale_projection_of_free hσ ((forall_inertia_eq_bot_iff_exists_chart_span_eq_top hσ).mp hI)

/-- When all inertia groups vanish on `X`, `∐_{g : G} X ≅ X ×_{X/G} X` over `X/G`. -/
theorem isPullback_projection_of_forall_inertia_eq_bot (hI : ∀ x : X, inertia σ x = ⊥) :
    IsPullback (Sigma.desc fun _ : G ↦ 𝟙 X) (Sigma.desc fun g : G ↦ (σ g).asIso.hom)
      (TauCeti.InvariantQuotient.projection σ hσ) (TauCeti.InvariantQuotient.projection σ hσ) :=
  isPullback_projection_of_free hσ ((forall_inertia_eq_bot_iff_exists_chart_span_eq_top hσ).mp hI)

/-- When all inertia groups vanish on `X`, `projection σ hσ : X ⟶ X/G` exhibits `X/G` as the fppf
quotient sheaf coequalizer of `∐_{g : G} X ⇉ X`. -/
noncomputable def isColimitFppfYonedaCoforkOfInertiaEqBot (hI : ∀ x : X, inertia σ x = ⊥) :
    IsColimit (Cofork.ofπ
        (Scheme.fppfTopology.yoneda.map (TauCeti.InvariantQuotient.projection σ hσ))
        (by simp only [← Functor.map_comp,
          (isPullback_projection_of_forall_inertia_eq_bot hσ hI).w]) :
      Cofork (Scheme.fppfTopology.yoneda.map (Sigma.desc fun _ : G ↦ 𝟙 X))
        (Scheme.fppfTopology.yoneda.map (Sigma.desc fun g : G ↦ (σ g).asIso.hom))) :=
  isColimitFppfYonedaCofork hσ ((forall_inertia_eq_bot_iff_exists_chart_span_eq_top hσ).mp hI)

end FiniteGlobalQuotient

end GlobalQuotient

end InertiaFreeQuotient

/-! ### Artin--Schreier and reflection witnesses on affine lines -/

section InertiaWitnesses

open Polynomial TauCeti.SchemeInertia TauCeti.AffineInvariantQuotient

private lemma top_ne_bot_multiplicative_zmod_two :
    (⊤ : Subgroup (Multiplicative (ZMod 2))) ≠ ⊥ := fun hbot ↦ by
  have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ (⊤ : Subgroup _) := Subgroup.mem_top _
  rw [hbot, Subgroup.mem_bot] at hmem; exact one_ne_zero (congrArg Multiplicative.toAdd hmem)

/-- The Artin--Schreier translation action of `Multiplicative (ZMod 2)` on `Polynomial (ZMod 2)`
sending `X ↦ X + 1` under the nonidentity element. -/
@[instance_reducible] noncomputable def artinSchreierMulSemiringAction :
    MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial (ZMod 2)) where
  smul g p := p.comp (X + C g.toAdd)
  one_smul p := show p.comp (X + C (1 : Multiplicative (ZMod 2)).toAdd) = p by simp
  mul_smul g h p := show p.comp (X + C (g * h).toAdd) =
      (p.comp (X + C h.toAdd)).comp (X + C g.toAdd) by
    rw [Polynomial.comp_assoc]; congr 1; simp [add_assoc, add_comm (C g.toAdd)]
  smul_zero g := show (0 : Polynomial (ZMod 2)).comp (X + C g.toAdd) = 0 by simp
  smul_add g p q := show (p + q).comp _ = p.comp _ + q.comp _ by simp
  smul_one g := show (1 : Polynomial (ZMod 2)).comp (X + C g.toAdd) = 1 by simp
  smul_mul g p q := show (p * q).comp _ = p.comp _ * q.comp _ by simp

/-- Explicit action formula for `artinSchreierMulSemiringAction` on `p : Polynomial (ZMod 2)`. -/
theorem artinSchreierMulSemiringAction_smul_def (g : Multiplicative (ZMod 2))
    (p : Polynomial (ZMod 2)) :
    let _ := artinSchreierMulSemiringAction; g • p = p.comp (X + C g.toAdd) := (rfl)

/-- The nonidentity element of `Multiplicative (ZMod 2)` acts on `X` as `X + 1` under
`artinSchreierMulSemiringAction`. -/
@[simp] theorem artinSchreier_ofAdd_one_smul_X :
    let _ := artinSchreierMulSemiringAction
    Multiplicative.ofAdd (1 : ZMod 2) • (X : Polynomial (ZMod 2)) = X + 1 := by
  dsimp only; let _ := artinSchreierMulSemiringAction
  rw [artinSchreierMulSemiringAction_smul_def]; simp

/-- The affine line `Spec (Polynomial (ZMod 2))` over `ZMod 2` is nontrivial. -/
theorem nontrivial_Spec_polynomial_zmod_two : Nontrivial (Spec (.of (Polynomial (ZMod 2)))) :=
  Scheme.nontrivial_spec_polynomial (ZMod 2)

/-- Under `X ↦ X + 1` on `Polynomial (ZMod 2)`, all inertia groups on `Spec F_2[T]` vanish. -/
theorem inertia_artinSchreier_eq_bot (P : Spec (.of (Polynomial (ZMod 2)))) :
    let _ := artinSchreierMulSemiringAction
    inertia (specAction (Polynomial (ZMod 2)) (Multiplicative (ZMod 2))) P = ⊥ := by
  dsimp only; let _ := artinSchreierMulSemiringAction
  refine (forall_span_smul_sub_eq_top_iff_forall_inertia_eq_bot
    (Polynomial (ZMod 2)) (Multiplicative (ZMod 2))).mp (fun g hg ↦ ?_) P
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  fin_cases a
  · exact False.elim (hg rfl)
  · refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨X, ?_⟩) isUnit_one
    change Multiplicative.ofAdd (1 : ZMod 2) • (X : Polynomial (ZMod 2)) - X = 1
    rw [artinSchreier_ofAdd_one_smul_X]; simp

/-- The affine quotient projection of `Polynomial (ZMod 2)` under `X ↦ X + 1` is finite. -/
theorem isFinite_projection_artinSchreier :
    let _ := artinSchreierMulSemiringAction
    IsFinite (TauCeti.AffineInvariantQuotient.projection
      (Polynomial (ZMod 2)) (Multiplicative (ZMod 2))) := by
  dsimp only; let _ := artinSchreierMulSemiringAction
  exact isFinite_projection_of_free
    ((forall_span_smul_sub_eq_top_iff_forall_inertia_eq_bot _ _).mpr inertia_artinSchreier_eq_bot)

/-- The affine quotient projection of `Polynomial (ZMod 2)` under `X ↦ X + 1` is étale. -/
theorem etale_projection_artinSchreier :
    let _ := artinSchreierMulSemiringAction
    Etale (TauCeti.AffineInvariantQuotient.projection
      (Polynomial (ZMod 2)) (Multiplicative (ZMod 2))) := by
  dsimp only; let _ := artinSchreierMulSemiringAction
  exact etale_projection
    ((forall_span_smul_sub_eq_top_iff_forall_inertia_eq_bot _ _).mpr inertia_artinSchreier_eq_bot)

/-- The generic prime point `(0)` of `Spec (Polynomial (ZMod 2))`. -/
noncomputable def genericPrimePolynomialZModTwo : Spec (.of (Polynomial (ZMod 2))) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial (ZMod 2)))

/-- Unfolding equation for `genericPrimePolynomialZModTwo`. -/
theorem genericPrimePolynomialZModTwo_def : genericPrimePolynomialZModTwo =
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial (ZMod 2))) := (rfl)

/-- At the generic point `(0)` of `Spec F_2[T]`, the decomposition group equals `⊤`. -/
theorem decomposition_artinSchreier_bot_eq_top :
    let _ := artinSchreierMulSemiringAction
    decomposition (specAction (Polynomial (ZMod 2)) (Multiplicative (ZMod 2)))
      genericPrimePolynomialZModTwo = ⊤ := by
  dsimp only; let _ := artinSchreierMulSemiringAction
  rw [decomposition_specAction, genericPrimePolynomialZModTwo_def, eq_top_iff]
  intro g _; rw [MulAction.mem_stabilizer_iff]
  change g • (⊥ : Ideal (Polynomial (ZMod 2))) = ⊥; ext p; simp

/-- At the generic point `(0)` of `Spec F_2[T]`, the decomposition group is nontrivial. -/
theorem decomposition_artinSchreier_bot_ne_bot :
    let _ := artinSchreierMulSemiringAction
    decomposition (specAction (Polynomial (ZMod 2)) (Multiplicative (ZMod 2)))
      genericPrimePolynomialZModTwo ≠ ⊥ := by
  dsimp only; let _ := artinSchreierMulSemiringAction
  rw [decomposition_artinSchreier_bot_eq_top]; exact top_ne_bot_multiplicative_zmod_two

private def zmodTwoSignHom : Multiplicative (ZMod 2) →* ℚ where
  toFun g := if g.toAdd = 0 then 1 else -1
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective h
    change (if a + b = 0 then (1 : ℚ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1)
    fin_cases a <;> fin_cases b <;> simp +decide

private lemma zmodTwoSignHom_ne_zero (g : Multiplicative (ZMod 2)) : zmodTwoSignHom g ≠ 0 := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  change (if a = 0 then (1 : ℚ) else -1) ≠ 0
  fin_cases a <;> decide

/-- The reflection action of `Multiplicative (ZMod 2)` on `Polynomial ℚ` sending `X ↦ -X` under
the nonidentity element. -/
@[instance_reducible] noncomputable def reflectionRatMulSemiringAction :
    MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) where
  smul g p := p.comp (C (zmodTwoSignHom g) * X)
  one_smul p := show p.comp (C (zmodTwoSignHom 1) * X) = p by simp [zmodTwoSignHom]
  mul_smul g h p := show p.comp (C (zmodTwoSignHom (g * h)) * X) =
      (p.comp (C (zmodTwoSignHom h) * X)).comp (C (zmodTwoSignHom g) * X) by
    rw [Polynomial.comp_assoc]; congr 1; rw [map_mul, map_mul, mul_comp, C_comp, X_comp]; ring
  smul_zero g := show (0 : Polynomial ℚ).comp (C (zmodTwoSignHom g) * X) = 0 by simp
  smul_add g p q := show (p + q).comp _ = p.comp _ + q.comp _ by simp
  smul_one g := show (1 : Polynomial ℚ).comp (C (zmodTwoSignHom g) * X) = 1 by simp
  smul_mul g p q := show (p * q).comp _ = p.comp _ * q.comp _ by simp

/-- Explicit action formula for `reflectionRatMulSemiringAction` on `p : Polynomial ℚ`. -/
theorem reflectionRatMulSemiringAction_smul_def (g : Multiplicative (ZMod 2)) (p : Polynomial ℚ) :
    let _ := reflectionRatMulSemiringAction
    g • p = p.comp (C (if g.toAdd = 0 then (1 : ℚ) else -1) * X) := (rfl)

/-- The nonidentity element of `Multiplicative (ZMod 2)` acts on `X` as `-X` under
`reflectionRatMulSemiringAction`. -/
@[simp] theorem reflectionRat_ofAdd_one_smul_X :
    let _ := reflectionRatMulSemiringAction
    Multiplicative.ofAdd (1 : ZMod 2) • (X : Polynomial ℚ) = -X := by
  dsimp only; let _ := reflectionRatMulSemiringAction; have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [reflectionRatMulSemiringAction_smul_def]; simp [h10]

/-- The affine line `Spec (Polynomial ℚ)` over `ℚ` is nontrivial. -/
theorem nontrivial_Spec_polynomial_rat : Nontrivial (Spec (.of (Polynomial ℚ))) :=
  Scheme.nontrivial_spec_polynomial ℚ

/-- The origin prime ideal `(X)` of `Spec (Polynomial ℚ)`. -/
noncomputable def originPrimePolynomialRat : Spec (.of (Polynomial ℚ)) :=
  (⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).mpr Polynomial.prime_X⟩ :
    PrimeSpectrum (Polynomial ℚ))

/-- Unfolding equation for `originPrimePolynomialRat`. -/
theorem originPrimePolynomialRat_def : originPrimePolynomialRat =
    (⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).mpr Polynomial.prime_X⟩ :
      PrimeSpectrum (Polynomial ℚ)) := (rfl)

/-- Under `X ↦ -X` on `Polynomial ℚ`, the inertia group at the origin `(X)` equals `⊤`. -/
theorem inertia_reflectionRat_origin_eq_top :
    let _ := reflectionRatMulSemiringAction
    inertia (specAction (Polynomial ℚ) (Multiplicative (ZMod 2))) originPrimePolynomialRat = ⊤ := by
  dsimp only; let _ := reflectionRatMulSemiringAction
  rw [eq_top_iff]; intro g _
  rw [inertia_specAction, originPrimePolynomialRat_def, Ideal.mem_inertia]; intro p
  change p.comp (C (zmodTwoSignHom g) * X) - p ∈ Ideal.span {X}
  rw [Ideal.mem_span_singleton]
  simpa using Polynomial.dvd_iff_isRoot.mpr
    (show Polynomial.IsRoot (p.comp (C (zmodTwoSignHom g) * X) - p) 0 by simp [Polynomial.IsRoot])

/-- Under `X ↦ -X` on `Polynomial ℚ`, the inertia group at the origin `(X)` is nontrivial. -/
theorem inertia_reflectionRat_origin_ne_bot :
    let _ := reflectionRatMulSemiringAction
    inertia (specAction (Polynomial ℚ) (Multiplicative (ZMod 2))) originPrimePolynomialRat ≠ ⊥ := by
  dsimp only; let _ := reflectionRatMulSemiringAction
  rw [inertia_reflectionRat_origin_eq_top]; exact top_ne_bot_multiplicative_zmod_two

/-- The punctured affine line `D(X) ⊆ Spec (Polynomial ℚ)` as an open subset. -/
noncomputable def basicOpenXPolynomialRat : (Spec (.of (Polynomial ℚ))).Opens :=
  PrimeSpectrum.basicOpen (X : Polynomial ℚ)

/-- Unfolding equation for `basicOpenXPolynomialRat`. -/
theorem basicOpenXPolynomialRat_def :
    basicOpenXPolynomialRat = PrimeSpectrum.basicOpen (X : Polynomial ℚ) := (rfl)

/-- The principal open `D(X) ⊆ Spec (Polynomial ℚ)` is invariant under `X ↦ -X`. -/
theorem isInvariant_basicOpenXPolynomialRat :
    let _ := reflectionRatMulSemiringAction
    basicOpenXPolynomialRat.IsInvariant (specAction (Polynomial ℚ) (Multiplicative (ZMod 2))) := by
  dsimp only; let _ := reflectionRatMulSemiringAction
  refine Scheme.Opens.isInvariant_iff.mpr fun g ↦ SetLike.ext fun Q ↦ ?_
  rw [Scheme.Hom.mem_preimage]; let Q' : PrimeSpectrum (Polynomial ℚ) := Q
  change X ∉ ((specAction (Polynomial ℚ) (Multiplicative (ZMod 2)) g).asIso.hom Q :
    PrimeSpectrum (Polynomial ℚ)).asIdeal ↔ X ∉ Q'.asIdeal
  rw [specAction_apply _ _ g Q', PrimeSpectrum.asIdeal_smul,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  change ¬ (X.comp (C (zmodTwoSignHom g⁻¹) * X) ∈ Q'.asIdeal) ↔ ¬ X ∈ Q'.asIdeal
  rw [X_comp, Ideal.unit_mul_mem_iff_mem _ (IsUnit.map C (Ne.isUnit (zmodTwoSignHom_ne_zero g⁻¹)))]

/-- Every point of `D(X) ⊆ Spec (Polynomial ℚ)` has trivial inertia in `Spec (Polynomial ℚ)`
under `X ↦ -X`. -/
theorem inertia_reflectionRat_basicOpenXRat_eq_bot (y : basicOpenXPolynomialRat.toScheme) :
    let _ := reflectionRatMulSemiringAction
    inertia (specAction (Polynomial ℚ) (Multiplicative (ZMod 2)))
      (basicOpenXPolynomialRat.ι y) = ⊥ := by
  dsimp only; let _ := reflectionRatMulSemiringAction
  refine eq_bot_iff.mpr fun g hg ↦ ?_; rw [Subgroup.mem_bot]
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  fin_cases a
  · rfl
  · exfalso
    have hgsign : zmodTwoSignHom (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by decide
    let Q' : PrimeSpectrum (Polynomial ℚ) := basicOpenXPolynomialRat.ι y
    have hmem : Multiplicative.ofAdd (1 : ZMod 2) • (X : Polynomial ℚ) - X ∈ Q'.asIdeal := by
      rw [inertia_specAction, Ideal.mem_inertia] at hg; exact hg X
    have hcalc : Multiplicative.ofAdd (1 : ZMod 2) • (X : Polynomial ℚ) - X = C (-2 : ℚ) * X := by
      change X.comp (C (zmodTwoSignHom (Multiplicative.ofAdd (1 : ZMod 2))) * X) - X =
        C (-2 : ℚ) * X
      rw [X_comp, hgsign]; ext n; simp [coeff_C_mul]; ring
    rw [hcalc] at hmem
    exact y.2 ((Ideal.unit_mul_mem_iff_mem Q'.asIdeal
      (IsUnit.map C (Ne.isUnit (by norm_num)))).mp hmem)

/-- Under the restricted reflection action on `D(X) ⊆ Spec Q[T]`, every point `y : D(X)` has
trivial inertia group. -/
theorem inertia_restrictAction_basicOpenXRat_eq_bot (y : basicOpenXPolynomialRat.toScheme) :
    let _ := reflectionRatMulSemiringAction
    inertia (Scheme.Opens.IsInvariant.restrictAction isInvariant_basicOpenXPolynomialRat) y =
      ⊥ := by
  dsimp only; let _ := reflectionRatMulSemiringAction
  exact (Scheme.Opens.IsInvariant.inertia_restrictAction isInvariant_basicOpenXPolynomialRat
    y).trans (inertia_reflectionRat_basicOpenXRat_eq_bot y)

/-- Negative witness for `Scheme.Opens.IsInvariant`: `D(X - 1)` in `Spec (Polynomial ℚ)` is not
invariant under `X ↦ -X`. -/
theorem not_isInvariant_basicOpen_X_sub_one_reflectionRat :
    let _ := reflectionRatMulSemiringAction
    let U₁ : (Spec (.of (Polynomial ℚ))).Opens := PrimeSpectrum.basicOpen (X - 1 : Polynomial ℚ)
    ¬ U₁.IsInvariant (specAction (Polynomial ℚ) (Multiplicative (ZMod 2))) := by
  dsimp only; let _ := reflectionRatMulSemiringAction
  let U₁ : (Spec (.of (Polynomial ℚ))).Opens := PrimeSpectrum.basicOpen (X - 1 : Polynomial ℚ)
  intro hinv
  let P₁ : PrimeSpectrum (Polynomial ℚ) :=
    ⟨RingHom.ker (Polynomial.evalRingHom (-1 : ℚ)), RingHom.ker_isPrime _⟩
  have hP₁ : (P₁ : Spec (.of (Polynomial ℚ))) ∈ U₁ := by
    change X - 1 ∉ RingHom.ker (Polynomial.evalRingHom (-1 : ℚ))
    rw [RingHom.mem_ker]; simp; norm_num
  have hτ := (hinv.apply_mem_iff (Multiplicative.ofAdd (1 : ZMod 2))).mpr hP₁
  change X - 1 ∉ ((specAction (Polynomial ℚ) (Multiplicative (ZMod 2))
    (Multiplicative.ofAdd (1 : ZMod 2))).asIso.hom P₁ : PrimeSpectrum (Polynomial ℚ)).asIdeal at hτ
  rw [specAction_apply _ _ _ P₁, PrimeSpectrum.asIdeal_smul,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    (Multiplicative.toAdd.injective (by decide) :
      (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2))] at hτ
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  exact hτ (show Polynomial.eval (-1 : ℚ)
    (((X : Polynomial ℚ) - 1).comp (C (if (1 : ZMod 2) = 0 then (1 : ℚ) else -1) * X)) = 0 by
    simp [h10])

end InertiaWitnesses

end AlgebraicGeometry

end PaperLib
