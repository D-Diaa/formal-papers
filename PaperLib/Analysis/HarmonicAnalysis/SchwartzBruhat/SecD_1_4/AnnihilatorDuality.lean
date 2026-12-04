/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.PontryaginDuality
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.AnnihilatorDual
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.Defs
public import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
public import PaperLib.Topology.Algebra.Group.PontryaginDuality
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.PontryaginDual
import TauCeti.Topology.Circle.AddCircle

/-!
# Annihilator Duality and Pontryagin Duals of Elementary Abelian Lie Groups

This module establishes the full Pontryagin annihilator duality package for closed, compact, and
open subgroups of Hausdorff locally compact abelian groups, together with the explicit Pontryagin
dual decomposition of canonical model elementary abelian Lie groups. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using
`PontryaginDual.bidualEquiv` and `PontryaginDual.exists_char_ne_one_of_ne_one`.

## Main declarations

* `Subgroup.pontryaginAnnihilator_eq_dualAnnihilator`: identification between
  `Subgroup.pontryaginAnnihilator` and `PontryaginDual.dualAnnihilator`.
* `PontryaginDual.annihilator_bot`, `PontryaginDual.annihilator_top`,
  `PontryaginDual.annihilator_antitone`, `PontryaginDual.annihilator_sup`,
  `PontryaginDual.sup_annihilator_le_annihilator_inf`,
  `PontryaginDual.le_annihilator_dualAnnihilator`,
  `PontryaginDual.le_dualAnnihilator_annihilator`: lattice and Galois properties of `annihilator`.
* `PontryaginDual.annihilator_dualAnnihilator_eq`,
  `PontryaginDual.dualAnnihilator_annihilator_eq`,
  `PontryaginDual.doubleDualAnnihilatorEquiv`: double annihilator theorem $H^{\perp\perp} = H$
  and $\Gamma^{\perp\perp} = \Gamma$ for closed subgroups.
* `PontryaginDual.subgroupDualEquivQuotientDualAnnihilator`,
  `PontryaginDual.quotientDualAnnihilatorEquivSubgroupDual`,
  `PontryaginDual.quotientDualAnnihilatorEquivSubgroupDual_apply_mk`,
  `PontryaginDual.surjective_restrict_of_isClosed`: canonical topological group isomorphism
  $\widehat{H} \simeqₜ* \widehat{G} / H^\perp$ and surjectivity of character restriction from $G$
  to a closed subgroup $H$.
* `PontryaginDual.isOpen_annihilator_of_isCompact`,
  `PontryaginDual.isCompact_annihilator_of_isOpen`,
  `PontryaginDual.isCompact_iff_isOpen_dualAnnihilator`,
  `PontryaginDual.isOpen_iff_isCompact_dualAnnihilator`,
  `PontryaginDual.isCompact_iff_isOpen_annihilator`,
  `PontryaginDual.isOpen_iff_isCompact_annihilator`,
  `PontryaginDual.dualAnnihilator_inf_eq_sup_of_isCompact`,
  `PontryaginDual.annihilator_inf_eq_sup_of_isOpen`: compact–open–discrete annihilator duality
  and intersection–supremum identities $(K_1 \cap K_2)^\perp = K_1^\perp \vee K_2^\perp$ and
  $(U_1 \cap U_2)^\perp = U_1^\perp \vee U_2^\perp$.
* `SchwartzBruhat.pontryaginDualElementaryAbelianGroupEquiv`: canonical topological group
  isomorphism decomposing `PontryaginDual (Multiplicative (ElementaryAbelianGroup sig))` into
  Euclidean, lattice, torus, and finite torsion dual factors.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped Pointwise Real

/-! ### Section 1: Annihilator Bridges and Basic Lattice Properties -/

namespace Subgroup

/-- `Subgroup.pontryaginAnnihilator` agrees identically with `PontryaginDual.dualAnnihilator`. -/
@[simp]
theorem pontryaginAnnihilator_eq_dualAnnihilator {G : Type*} [CommGroup G] [TopologicalSpace G]
    (H : Subgroup G) :
    H.pontryaginAnnihilator = PontryaginDual.dualAnnihilator H :=
  rfl

end Subgroup

namespace PontryaginDual

section BasicAnnihilator

/-- The annihilator of the trivial character subgroup `⊥ ≤ PontryaginDual G` is `⊤`. -/
@[simp]
theorem annihilator_bot (G : Type*) [CommGroup G] [TopologicalSpace G] :
    annihilator (⊥ : Subgroup (PontryaginDual G)) = ⊤ := by
  ext x
  simp

/-- On a Hausdorff locally compact abelian group `G`, the annihilator of `⊤ ≤ PontryaginDual G`
is `⊥`, since continuous characters separate points of `G`. -/
@[simp]
theorem annihilator_top {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    annihilator (⊤ : Subgroup (PontryaginDual G)) = ⊥ := by
  ext x
  simp only [mem_annihilator_iff, Subgroup.mem_top, forall_true_left, Subgroup.mem_bot]
  refine ⟨fun hx ↦ ?_, fun hx χ ↦ by rw [hx, _root_.map_one]⟩
  by_contra hne
  obtain ⟨χ, hχ⟩ := exists_char_ne_one_of_ne_one hne
  exact hχ (hx χ)

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Inclusion of character subgroups reverses inclusion of annihilators. -/
theorem annihilator_antitone : Antitone (annihilator (G := G)) :=
  fun _ _ hle _ hx γ hγ ↦ hx γ (hle hγ)

/-- The annihilator of a supremum of character subgroups equals the intersection of their
annihilators: `(Γ₁ ⊔ Γ₂)^⊥ = Γ₁^⊥ ⊓ Γ₂^⊥`. -/
@[simp]
theorem annihilator_sup (Γ₁ Γ₂ : Subgroup (PontryaginDual G)) :
    annihilator (Γ₁ ⊔ Γ₂) = annihilator Γ₁ ⊓ annihilator Γ₂ := by
  refine le_antisymm
    (le_inf (annihilator_antitone le_sup_left) (annihilator_antitone le_sup_right)) ?_
  intro x hx γ hγ
  have hsub : Γ₁ ⊔ Γ₂ ≤ (bidualEvalMonoidHom G x).ker :=
    sup_le (fun γ₁ h₁ ↦ hx.1 γ₁ h₁) (fun γ₂ h₂ ↦ hx.2 γ₂ h₂)
  exact hsub hγ

/-- Supremum–intersection inclusion for annihilators: `Γ₁^⊥ ⊔ Γ₂^⊥ ≤ (Γ₁ ⊓ Γ₂)^⊥`. -/
theorem sup_annihilator_le_annihilator_inf (Γ₁ Γ₂ : Subgroup (PontryaginDual G)) :
    annihilator Γ₁ ⊔ annihilator Γ₂ ≤ annihilator (Γ₁ ⊓ Γ₂) :=
  sup_le (annihilator_antitone inf_le_left) (annihilator_antitone inf_le_right)

/-- Every subgroup `H ≤ G` is contained in its double annihilator `(H^⊥)^⊥`. -/
theorem le_annihilator_dualAnnihilator (H : Subgroup G) :
    H ≤ annihilator (dualAnnihilator H) :=
  fun x hx _ hγ ↦ hγ x hx

/-- Every character subgroup `Γ ≤ PontryaginDual G` is contained in its double annihilator
`(Γ^⊥)^⊥`. -/
theorem le_dualAnnihilator_annihilator (Γ : Subgroup (PontryaginDual G)) :
    Γ ≤ dualAnnihilator (annihilator Γ) :=
  fun γ hγ _ hx ↦ hx γ hγ

/-- Triple annihilator identity `((H^⊥)^⊥)^⊥ = H^⊥` for any subgroup `H ≤ G`. -/
@[simp]
theorem dualAnnihilator_annihilator_dualAnnihilator (H : Subgroup G) :
    dualAnnihilator (annihilator (dualAnnihilator H)) = dualAnnihilator H :=
  le_antisymm
    (fun _ hγ x hx ↦ hγ x (le_annihilator_dualAnnihilator H hx))
    (le_dualAnnihilator_annihilator (dualAnnihilator H))

/-- Triple annihilator identity `((Γ^⊥)^⊥)^⊥ = Γ^⊥` for any subgroup `Γ ≤ PontryaginDual G`. -/
@[simp]
theorem annihilator_dualAnnihilator_annihilator (Γ : Subgroup (PontryaginDual G)) :
    annihilator (dualAnnihilator (annihilator Γ)) = annihilator Γ :=
  le_antisymm
    (fun _ hx γ hγ ↦ hx γ (le_dualAnnihilator_annihilator Γ hγ))
    (le_annihilator_dualAnnihilator (annihilator Γ))

end BasicAnnihilator

/-! ### Section 2: Double Annihilator Theorem (`H^{⊥⊥} = H` and `Γ^{⊥⊥} = Γ`) -/

section DoubleAnnihilator

/-- **Double annihilator theorem on `G`**: for any closed subgroup `H` of a locally compact
abelian topological group `G`, `(H^⊥)^⊥ = H`. -/
theorem annihilator_dualAnnihilator_eq {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    annihilator (dualAnnihilator H) = H := by
  refine le_antisymm ?_ (le_annihilator_dualAnnihilator H)
  intro x hx
  have : IsClosed (H : Set G) := hH
  by_contra hxH
  have hq : (QuotientGroup.mk x : G ⧸ H) ≠ 1 := by
    rwa [Ne, QuotientGroup.eq_one_iff]
  obtain ⟨ψ, hψ⟩ := exists_char_ne_one_of_ne_one hq
  let χ : dualAnnihilator H := quotientDualEquivDualAnnihilator hH ψ
  have hx1 : χ.1 x = 1 := hx χ.1 χ.2
  have hval : χ.1 x = ψ (QuotientGroup.mk x) :=
    quotientDualEquivDualAnnihilator_apply_apply hH ψ x
  exact hψ (hval.symm.trans hx1)

/-- **Double annihilator theorem on `PontryaginDual G`**: for any closed subgroup `Γ` of the
Pontryagin dual of a Hausdorff locally compact abelian group `G`, `(Γ^⊥)^⊥ = Γ`. -/
theorem dualAnnihilator_annihilator_eq {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {Γ : Subgroup (PontryaginDual G)}
    (hΓ : IsClosed (Γ : Set (PontryaginDual G))) :
    dualAnnihilator (annihilator Γ) = Γ := by
  refine le_antisymm ?_ (le_dualAnnihilator_annihilator Γ)
  have hbiann : annihilator (dualAnnihilator Γ) = Γ := annihilator_dualAnnihilator_eq hΓ
  intro χ hχ
  rw [← hbiann]
  intro Φ hΦ
  let x : G := (bidualEquiv G).symm Φ
  have hx_mem : x ∈ annihilator Γ := by
    intro γ hγ
    have hev : (bidualEquiv G x) γ = Φ γ := by
      simp [x]
    simpa [bidualEvalHom_apply] using hev.trans (hΦ γ hγ)
  have hχx : χ x = 1 := hχ x hx_mem
  have hevχ : (bidualEquiv G x) χ = Φ χ := by
    simp [x]
  simpa [bidualEvalHom_apply, hχx] using hevχ.symm

/-- Canonical topological group isomorphism `H ≃ₜ* annihilator (dualAnnihilator H)` for a closed
subgroup `H` of a locally compact abelian topological group `G`. -/
def doubleDualAnnihilatorEquiv {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    H ≃ₜ* annihilator (dualAnnihilator H) where
  toFun x := ⟨x.1, le_annihilator_dualAnnihilator H x.2⟩
  invFun y := ⟨y.1, (annihilator_dualAnnihilator_eq hH).le y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

@[simp, grind =]
theorem coe_doubleDualAnnihilatorEquiv_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (x : H) :
    (doubleDualAnnihilatorEquiv hH x : G) = x.1 := by
  rfl

@[simp, grind =]
theorem coe_doubleDualAnnihilatorEquiv_symm_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (y : annihilator (dualAnnihilator H)) :
    ((doubleDualAnnihilatorEquiv hH).symm y : G) = y.1 := by
  rfl

end DoubleAnnihilator

/-! ### Section 3: Quotient and Subgroup Dual Topological Isomorphisms -/

private def bidualRestrictDoubleDualAnnihilator {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    H ≃ₜ* dualAnnihilator (dualAnnihilator H) where
  toFun h := ⟨bidualEquiv G h.1, fun χ hχ ↦ hχ h.1 h.2⟩
  invFun Φ :=
    ⟨(bidualEquiv G).symm Φ.1, by
      have hmem : (bidualEquiv G).symm Φ.1 ∈ annihilator (dualAnnihilator H) := by
        intro χ hχ
        exact (DFunLike.congr_fun ((bidualEquiv G).apply_symm_apply Φ.1) χ).trans (Φ.2 χ hχ)
      exact (annihilator_dualAnnihilator_eq hH).le hmem⟩
  left_inv h := Subtype.ext ((bidualEquiv G).symm_apply_apply h.1)
  right_inv Φ := Subtype.ext ((bidualEquiv G).apply_symm_apply Φ.1)
  map_mul' h₁ h₂ := Subtype.ext (_root_.map_mul (bidualEquiv G) h₁.1 h₂.1)
  continuous_toFun :=
    ((bidualEquiv G).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((bidualEquiv G).symm.continuous.comp continuous_subtype_val).subtype_mk _

section QuotientAndSubgroupDual

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- Inverse relation between `quotientDualEquivDualAnnihilator` and
`dualAnnihilatorEquivQuotientDual`. -/
theorem quotientDualEquivDualAnnihilator_symm {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    (quotientDualEquivDualAnnihilator hH).symm = dualAnnihilatorEquivQuotientDual hH := by
  rw [← dualAnnihilatorEquivQuotientDual_symm hH]
  rfl

/-- Pointwise evaluation of `quotientDualEquivDualAnnihilator` on `G`. -/
theorem quotientDualEquivDualAnnihilator_apply_mk {H : Subgroup G} (hH : IsClosed (H : Set G))
    (ψ : PontryaginDual (G ⧸ H)) (g : G) :
    (quotientDualEquivDualAnnihilator hH ψ).1 g = ψ (QuotientGroup.mk g) :=
  quotientDualEquivDualAnnihilator_apply_apply hH ψ g

section SubgroupDual

variable [T2Space G]

/-- **Subgroup–quotient Pontryagin duality**: for any closed subgroup `H` of a Hausdorff locally
compact abelian group `G`, the Pontryagin dual `PontryaginDual H` is canonically isomorphic as a
topological group to `PontryaginDual G ⧸ dualAnnihilator H`. -/
def subgroupDualEquivQuotientDualAnnihilator {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    PontryaginDual H ≃ₜ* (PontryaginDual G ⧸ dualAnnihilator H) :=
  let _ : IsClosed (dualAnnihilator H : Set (PontryaginDual G)) := isClosed_dualAnnihilator H
  let e₁₂ : H ≃ₜ* PontryaginDual (PontryaginDual G ⧸ dualAnnihilator H) :=
    (bidualRestrictDoubleDualAnnihilator hH).trans
      (dualAnnihilatorEquivQuotientDual (isClosed_dualAnnihilator H))
  (PontryaginDual.congr e₁₂).trans
    (bidualEquiv (PontryaginDual G ⧸ dualAnnihilator H)).symm

/-- Inverse topological group isomorphism
`(PontryaginDual G ⧸ dualAnnihilator H) ≃ₜ* PontryaginDual H` induced by character restriction. -/
def quotientDualAnnihilatorEquivSubgroupDual {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    (PontryaginDual G ⧸ dualAnnihilator H) ≃ₜ* PontryaginDual H :=
  (subgroupDualEquivQuotientDualAnnihilator hH).symm

/-- Inverse relation between `quotientDualAnnihilatorEquivSubgroupDual` and
`subgroupDualEquivQuotientDualAnnihilator`. -/
@[simp]
theorem quotientDualAnnihilatorEquivSubgroupDual_symm {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    (quotientDualAnnihilatorEquivSubgroupDual hH).symm =
      subgroupDualEquivQuotientDualAnnihilator hH := by
  rfl

/-- Inverse relation between `subgroupDualEquivQuotientDualAnnihilator` and
`quotientDualAnnihilatorEquivSubgroupDual`. -/
theorem subgroupDualEquivQuotientDualAnnihilator_symm {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    (subgroupDualEquivQuotientDualAnnihilator hH).symm =
      quotientDualAnnihilatorEquivSubgroupDual hH := by
  rfl

/-- On a coset `QuotientGroup.mk χ`, `quotientDualAnnihilatorEquivSubgroupDual hH` acts by
restricting `χ` to `H`. -/
@[simp, grind =]
theorem quotientDualAnnihilatorEquivSubgroupDual_apply_mk {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (χ : PontryaginDual G) (h : H) :
    quotientDualAnnihilatorEquivSubgroupDual hH (QuotientGroup.mk χ) h = χ h.1 := by
  have _ : IsClosed (dualAnnihilator H : Set (PontryaginDual G)) := isClosed_dualAnnihilator H
  let e₁₂ : H ≃ₜ* PontryaginDual (PontryaginDual G ⧸ dualAnnihilator H) :=
    (bidualRestrictDoubleDualAnnihilator hH).trans
      (dualAnnihilatorEquivQuotientDual (isClosed_dualAnnihilator H))
  change (PontryaginDual.congr e₁₂).symm
    (bidualEquiv (PontryaginDual G ⧸ dualAnnihilator H) (QuotientGroup.mk χ)) h = χ h.1
  rw [congr_symm_apply]
  change (dualAnnihilatorEquivQuotientDual (isClosed_dualAnnihilator H)
    (bidualRestrictDoubleDualAnnihilator hH h)) (QuotientGroup.mk χ) = χ h.1
  rw [dualAnnihilatorEquivQuotientDual_apply_mk]
  rfl

/-- `subgroupDualEquivQuotientDualAnnihilator hH` sends the restriction of `χ : PontryaginDual G`
to `QuotientGroup.mk χ`. -/
@[simp, grind =]
theorem subgroupDualEquivQuotientDualAnnihilator_map_subtype {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (χ : PontryaginDual G) :
    subgroupDualEquivQuotientDualAnnihilator hH
      (PontryaginDual.map ⟨H.subtype, continuous_subtype_val⟩ χ) = QuotientGroup.mk χ := by
  apply (quotientDualAnnihilatorEquivSubgroupDual hH).injective
  have hinv : quotientDualAnnihilatorEquivSubgroupDual hH
      (subgroupDualEquivQuotientDualAnnihilator hH
        (PontryaginDual.map ⟨H.subtype, continuous_subtype_val⟩ χ)) =
      PontryaginDual.map ⟨H.subtype, continuous_subtype_val⟩ χ :=
    (subgroupDualEquivQuotientDualAnnihilator hH).symm_apply_apply _
  have hmk : quotientDualAnnihilatorEquivSubgroupDual hH (QuotientGroup.mk χ) =
      PontryaginDual.map ⟨H.subtype, continuous_subtype_val⟩ χ :=
    PontryaginDual.ext fun h ↦ quotientDualAnnihilatorEquivSubgroupDual_apply_mk hH χ h
  exact hinv.trans hmk.symm

/-- **Character extension from closed subgroups**: for any closed subgroup `H` of a Hausdorff
locally compact abelian group `G`, the restriction homomorphism
`PontryaginDual G →ₜ* PontryaginDual H` is surjective. -/
theorem surjective_restrict_of_isClosed {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    Function.Surjective
      (PontryaginDual.map (⟨H.subtype, continuous_subtype_val⟩ : H →ₜ* G)) := by
  intro ψ
  obtain ⟨χ, hχ⟩ := QuotientGroup.mk_surjective (subgroupDualEquivQuotientDualAnnihilator hH ψ)
  refine ⟨χ, ?_⟩
  ext h
  have h1 : quotientDualAnnihilatorEquivSubgroupDual hH (QuotientGroup.mk χ) = ψ := by
    rw [hχ]
    exact (subgroupDualEquivQuotientDualAnnihilator hH).symm_apply_apply ψ
  rw [← h1, quotientDualAnnihilatorEquivSubgroupDual_apply_mk]
  rfl

end SubgroupDual

end QuotientAndSubgroupDual

/-! ### Section 4: Compact–Open–Discrete Duality and Lattice Identities -/

section CompactOpenLattice

private theorem isOpen_dualAnnihilator_of_isCompact_aux {A : Type*} [CommGroup A]
    [TopologicalSpace A] {H : Subgroup A} (hH : IsCompact (H : Set A)) :
    IsOpen (dualAnnihilator H : Set (PontryaginDual A)) := by
  let V : Set (PontryaginDual A) :=
    {ψ | Set.MapsTo ψ (H : Set A) (Circle.centeredArc (π / 2))}
  have hVopen : IsOpen V :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hH (Circle.isOpen_centeredArc (π / 2)))
  have hVeq : V = (dualAnnihilator H : Set (PontryaginDual A)) := by
    ext ψ
    simp only [V, mem_ofPred_eq, SetLike.mem_coe, mem_dualAnnihilator_iff]
    refine ⟨fun hψ x hx ↦ ?_, fun hψ x hx ↦ ?_⟩
    · refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
      simpa using hψ (H.pow_mem hx n)
    · rw [hψ x hx, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
      simp [Real.pi_pos]
  rwa [hVeq] at hVopen

private theorem isCompact_dualAnnihilator_of_isOpen_aux {A : Type*} [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] {H : Subgroup A} (hH : IsOpen (H : Set A)) :
    IsCompact (dualAnnihilator H : Set (PontryaginDual A)) := by
  have : DiscreteTopology (A ⧸ H) := QuotientGroup.discreteTopology hH
  let q : A →ₜ* A ⧸ H := ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
  have hrange : Set.range (PontryaginDual.map q) =
      (dualAnnihilator H : Set (PontryaginDual A)) := by
    ext χ
    simp only [mem_range, SetLike.mem_coe, mem_dualAnnihilator_iff]
    constructor
    · rintro ⟨ψ, rfl⟩ x hx
      have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      simp [PontryaginDual.map_apply, hqx]
    · intro hχ
      let ψ : PontryaginDual (A ⧸ H) :=
        ⟨QuotientGroup.lift H χ.toMonoidHom fun x hx ↦ hχ x hx, continuous_of_discreteTopology⟩
      exact ⟨ψ, PontryaginDual.ext fun _ ↦ rfl⟩
  rw [← hrange]
  exact isCompact_range (map_continuous (PontryaginDual.map q))

private theorem dualAnnihilator_sup_aux {A : Type*} [CommGroup A] [TopologicalSpace A]
    (H₁ H₂ : Subgroup A) :
    dualAnnihilator (H₁ ⊔ H₂) = dualAnnihilator H₁ ⊓ dualAnnihilator H₂ := by
  refine le_antisymm
    (le_inf (fun _ hγ x hx ↦ hγ x (Subgroup.mem_sup_left hx))
      (fun _ hγ x hx ↦ hγ x (Subgroup.mem_sup_right hx))) ?_
  intro γ hγ x hx
  have hker : H₁ ⊔ H₂ ≤ γ.toMonoidHom.ker :=
    sup_le (fun a ha ↦ hγ.1 a ha) (fun b hb ↦ hγ.2 b hb)
  exact hker hx

/-- The annihilator of a compact subgroup `Γ ≤ PontryaginDual G` is open in `G`. -/
theorem isOpen_annihilator_of_isCompact {G : Type*} [CommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] {Γ : Subgroup (PontryaginDual G)}
    (hΓ : IsCompact (Γ : Set (PontryaginDual G))) :
    IsOpen (annihilator Γ : Set G) := by
  have hpre : (annihilator Γ : Set G) =
      bidualEvalHom G ⁻¹' (dualAnnihilator Γ : Set (PontryaginDual (PontryaginDual G))) := by
    ext x
    rfl
  rw [hpre]
  exact (isOpen_dualAnnihilator_of_isCompact_aux hΓ).preimage (map_continuous (bidualEvalHom G))

/-- The annihilator of an open subgroup `Γ ≤ PontryaginDual G` is compact in `G`. -/
theorem isCompact_annihilator_of_isOpen {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {Γ : Subgroup (PontryaginDual G)}
    (hΓ : IsOpen (Γ : Set (PontryaginDual G))) :
    IsCompact (annihilator Γ : Set G) := by
  have hpre : (annihilator Γ : Set G) =
      bidualEquiv G ⁻¹' (dualAnnihilator Γ : Set (PontryaginDual (PontryaginDual G))) := by
    ext x
    rfl
  rw [hpre]
  exact (bidualEquiv G).toHomeomorph.isCompact_preimage.mpr
    (isCompact_dualAnnihilator_of_isOpen_aux hΓ)

/-- A closed subgroup `H` of a Hausdorff locally compact abelian group `G` is compact if and
only if its dual annihilator `dualAnnihilator H` is open in `PontryaginDual G`. -/
theorem isCompact_iff_isOpen_dualAnnihilator {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    IsCompact (H : Set G) ↔ IsOpen (dualAnnihilator H : Set (PontryaginDual G)) := by
  refine ⟨isOpen_dualAnnihilator_of_isCompact_aux, fun hopen ↦ ?_⟩
  rw [← annihilator_dualAnnihilator_eq hH]
  exact isCompact_annihilator_of_isOpen hopen

/-- A closed subgroup `H` of a locally compact abelian topological group `G` is open if and only
if its dual annihilator `dualAnnihilator H` is compact in `PontryaginDual G`. -/
theorem isOpen_iff_isCompact_dualAnnihilator {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    IsOpen (H : Set G) ↔ IsCompact (dualAnnihilator H : Set (PontryaginDual G)) := by
  refine ⟨isCompact_dualAnnihilator_of_isOpen_aux, fun hcomp ↦ ?_⟩
  rw [← annihilator_dualAnnihilator_eq hH]
  exact isOpen_annihilator_of_isCompact hcomp

/-- A closed subgroup `Γ ≤ PontryaginDual G` on a Hausdorff locally compact abelian group `G` is
compact if and only if its annihilator `annihilator Γ` is open in `G`. -/
theorem isCompact_iff_isOpen_annihilator {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {Γ : Subgroup (PontryaginDual G)}
    (hΓ : IsClosed (Γ : Set (PontryaginDual G))) :
    IsCompact (Γ : Set (PontryaginDual G)) ↔ IsOpen (annihilator Γ : Set G) := by
  refine ⟨isOpen_annihilator_of_isCompact, fun hopen ↦ ?_⟩
  rw [← dualAnnihilator_annihilator_eq hΓ]
  exact isCompact_dualAnnihilator_of_isOpen_aux hopen

/-- A closed subgroup `Γ ≤ PontryaginDual G` on a Hausdorff locally compact abelian group `G` is
open if and only if its annihilator `annihilator Γ` is compact in `G`. -/
theorem isOpen_iff_isCompact_annihilator {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {Γ : Subgroup (PontryaginDual G)}
    (hΓ : IsClosed (Γ : Set (PontryaginDual G))) :
    IsOpen (Γ : Set (PontryaginDual G)) ↔ IsCompact (annihilator Γ : Set G) := by
  refine ⟨isCompact_annihilator_of_isOpen, fun hcomp ↦ ?_⟩
  rw [← dualAnnihilator_annihilator_eq hΓ]
  exact isOpen_dualAnnihilator_of_isCompact_aux hcomp

/-- For any compact subgroups `K₁, K₂ ≤ G` of a Hausdorff locally compact abelian group `G`,
`(K₁ ⊓ K₂)^⊥ = K₁^⊥ ⊔ K₂^⊥`. -/
theorem dualAnnihilator_inf_eq_sup_of_isCompact {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {K₁ K₂ : Subgroup G}
    (hK₁ : IsCompact (K₁ : Set G)) (hK₂ : IsCompact (K₂ : Set G)) :
    dualAnnihilator (K₁ ⊓ K₂) = dualAnnihilator K₁ ⊔ dualAnnihilator K₂ := by
  have hopen : IsOpen ((dualAnnihilator K₁ ⊔ dualAnnihilator K₂ :
      Subgroup (PontryaginDual G)) : Set (PontryaginDual G)) :=
    Subgroup.isOpen_mono le_sup_left (isOpen_dualAnnihilator_of_isCompact_aux hK₁)
  have hclosed : IsClosed ((dualAnnihilator K₁ ⊔ dualAnnihilator K₂ :
      Subgroup (PontryaginDual G)) : Set (PontryaginDual G)) :=
    Subgroup.isClosed_of_isOpen _ hopen
  have hann : annihilator (dualAnnihilator K₁ ⊔ dualAnnihilator K₂) = K₁ ⊓ K₂ := by
    rw [annihilator_sup, annihilator_dualAnnihilator_eq hK₁.isClosed,
      annihilator_dualAnnihilator_eq hK₂.isClosed]
  rw [← hann, dualAnnihilator_annihilator_eq hclosed]

private lemma coe_sup_eq_mul_of_comm {A : Type*} [CommGroup A] (H₁ H₂ : Subgroup A) :
    ((H₁ ⊔ H₂ : Subgroup A) : Set A) = (H₁ : Set A) * (H₂ : Set A) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_mul]
  constructor
  · intro hx
    let M : Subgroup A :=
      { carrier := (H₁ : Set A) * (H₂ : Set A)
        one_mem' := ⟨1, H₁.one_mem, 1, H₂.one_mem, one_mul 1⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ * a₂, H₁.mul_mem ha₁ ha₂, b₁ * b₂, H₂.mul_mem hb₁ hb₂, mul_mul_mul_comm _ _ _ _⟩
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          exact ⟨a⁻¹, H₁.inv_mem ha, b⁻¹, H₂.inv_mem hb, (mul_inv a b).symm⟩ }
    have hle : H₁ ⊔ H₂ ≤ M := sup_le
      (fun a ha ↦ ⟨a, ha, 1, H₂.one_mem, mul_one a⟩)
      (fun b hb ↦ ⟨1, H₁.one_mem, b, hb, one_mul b⟩)
    exact hle hx
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

/-- For any open subgroups `U₁, U₂ ≤ PontryaginDual G` on a Hausdorff locally compact abelian group
`G`, `(U₁ ⊓ U₂)^⊥ = U₁^⊥ ⊔ U₂^⊥`. -/
theorem annihilator_inf_eq_sup_of_isOpen {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {U₁ U₂ : Subgroup (PontryaginDual G)}
    (hU₁ : IsOpen (U₁ : Set (PontryaginDual G))) (hU₂ : IsOpen (U₂ : Set (PontryaginDual G))) :
    annihilator (U₁ ⊓ U₂) = annihilator U₁ ⊔ annihilator U₂ := by
  have hK₁ : IsCompact (annihilator U₁ : Set G) := isCompact_annihilator_of_isOpen hU₁
  have hK₂ : IsCompact (annihilator U₂ : Set G) := isCompact_annihilator_of_isOpen hU₂
  have hsup_comp : IsCompact ((annihilator U₁ ⊔ annihilator U₂ : Subgroup G) : Set G) := by
    rw [coe_sup_eq_mul_of_comm]
    exact hK₁.mul hK₂
  have hU₁_closed : IsClosed (U₁ : Set (PontryaginDual G)) := Subgroup.isClosed_of_isOpen U₁ hU₁
  have hU₂_closed : IsClosed (U₂ : Set (PontryaginDual G)) := Subgroup.isClosed_of_isOpen U₂ hU₂
  have hdual : dualAnnihilator (annihilator U₁ ⊔ annihilator U₂) = U₁ ⊓ U₂ := by
    rw [dualAnnihilator_sup_aux, dualAnnihilator_annihilator_eq hU₁_closed,
      dualAnnihilator_annihilator_eq hU₂_closed]
  rw [← hdual, annihilator_dualAnnihilator_eq hsup_comp.isClosed]

end CompactOpenLattice

end PontryaginDual

/-! ### Section 5: Pontryagin Dual Decomposition of `ElementaryAbelianGroup sig` -/

namespace SchwartzBruhat

section ElementaryDual

private def prodCongrMulEquiv {A B C D : Type*} [Monoid A] [TopologicalSpace A]
    [Monoid B] [TopologicalSpace B] [Monoid C] [TopologicalSpace C] [Monoid D] [TopologicalSpace D]
    (e₁ : A ≃ₜ* C) (e₂ : B ≃ₜ* D) :
    A × B ≃ₜ* C × D where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_mul' _ _ := Prod.ext (_root_.map_mul e₁ _ _) (_root_.map_mul e₂ _ _)
  continuous_toFun :=
    (e₁.continuous.comp continuous_fst).prodMk (e₂.continuous.comp continuous_snd)
  continuous_invFun :=
    (e₁.symm.continuous.comp continuous_fst).prodMk (e₂.symm.continuous.comp continuous_snd)

private def piCongrRightMulEquiv {ι : Type*} (A B : ι → Type*) [∀ i, Monoid (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, Monoid (B i)] [∀ i, TopologicalSpace (B i)]
    (e : ∀ i, A i ≃ₜ* B i) :
    (∀ i, A i) ≃ₜ* (∀ i, B i) where
  toFun f i := e i (f i)
  invFun g i := (e i).symm (g i)
  left_inv f := funext fun i ↦ (e i).symm_apply_apply (f i)
  right_inv g := funext fun i ↦ (e i).apply_symm_apply (g i)
  map_mul' f₁ f₂ := funext fun i ↦ _root_.map_mul (e i) (f₁ i) (f₂ i)
  continuous_toFun := continuous_pi fun i ↦ (e i).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ (e i).symm.continuous.comp (continuous_apply i)

private def multiplicativeProdEquiv (A B : Type*) [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] :
    Multiplicative (A × B) ≃ₜ* Multiplicative A × Multiplicative B where
  toFun x := (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
    Multiplicative.ofAdd (Multiplicative.toAdd x).2)
  invFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd)).prodMk
      (continuous_ofAdd.comp (continuous_snd.comp continuous_toAdd))
  continuous_invFun :=
    continuous_ofAdd.comp ((continuous_toAdd.comp continuous_fst).prodMk
      (continuous_toAdd.comp continuous_snd))

private def multiplicativePiEquiv {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    [∀ i, TopologicalSpace (A i)] :
    Multiplicative (∀ i, A i) ≃ₜ* (∀ i, Multiplicative (A i)) where
  toFun x i := Multiplicative.ofAdd (Multiplicative.toAdd x i)
  invFun f := Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd (f i))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    continuous_pi fun i ↦ continuous_ofAdd.comp ((continuous_apply i).comp continuous_toAdd)
  continuous_invFun :=
    continuous_ofAdd.comp (continuous_pi fun i ↦ continuous_toAdd.comp (continuous_apply i))

private def multiplicativeEuclideanEquiv (m : ℕ) :
    Multiplicative (EuclideanSpace ℝ (Fin m)) ≃ₜ* Multiplicative (Fin m → ℝ) where
  toFun x := Multiplicative.ofAdd (EuclideanSpace.equiv (Fin m) ℝ (Multiplicative.toAdd x))
  invFun y := Multiplicative.ofAdd ((EuclideanSpace.equiv (Fin m) ℝ).symm (Multiplicative.toAdd y))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    rw [toAdd_mul, map_add, ofAdd_add]
  continuous_toFun :=
    continuous_ofAdd.comp ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp continuous_toAdd)
  continuous_invFun :=
    continuous_ofAdd.comp ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp continuous_toAdd)

/-- Self-duality of `Multiplicative (EuclideanSpace ℝ (Fin m))`. -/
def pontryaginDualEuclideanSpaceEquiv (m : ℕ) :
    PontryaginDual (Multiplicative (EuclideanSpace ℝ (Fin m))) ≃ₜ*
      Multiplicative (EuclideanSpace ℝ (Fin m)) :=
  ((PontryaginDual.congr (multiplicativeEuclideanEquiv m)).trans
    (PontryaginDual.piRealMulEquiv m).symm).trans
    (multiplicativeEuclideanEquiv m).symm

/-- Pointwise inner-product formula for the inverse of `pontryaginDualEuclideanSpaceEquiv`. -/
@[simp, grind =]
theorem pontryaginDualEuclideanSpaceEquiv_symm_apply (m : ℕ)
    (ξ x : Multiplicative (EuclideanSpace ℝ (Fin m))) :
    (pontryaginDualEuclideanSpaceEquiv m).symm ξ x =
      AddCircle.toCircle
        ((∑ i : Fin m, Multiplicative.toAdd ξ i * Multiplicative.toAdd x i : ℝ) :
          AddCircle (1 : ℝ)) := by
  change PontryaginDual.piRealMulEquiv m (multiplicativeEuclideanEquiv m ξ)
    (multiplicativeEuclideanEquiv m x) = _
  rw [PontryaginDual.piRealMulEquiv_apply]
  rfl

private def multiplicativeUnitAddTorusEquiv (n : ℕ) :
    Multiplicative (UnitAddTorus (Fin n)) ≃ₜ* (Fin n → Circle) where
  toFun t := Additive.toMul (TauCeti.unitAddTorusEquivPiCircle (Multiplicative.toAdd t))
  invFun z := Multiplicative.ofAdd (TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul z))
  left_inv t := by simp
  right_inv z := by simp
  map_mul' t₁ t₂ := by
    rw [toAdd_mul, map_add, toMul_add]
  continuous_toFun :=
    continuous_toMul.comp (TauCeti.unitAddTorusEquivPiCircle.continuous.comp continuous_toAdd)
  continuous_invFun :=
    continuous_ofAdd.comp
      (TauCeti.unitAddTorusEquivPiCircle.symm.continuous.comp continuous_ofMul)

private def pontryaginDualCircleEquiv :
    PontryaginDual Circle ≃ₜ* Multiplicative ℤ :=
  (PontryaginDual.congr TauCeti.circleEquivPontryaginDualInt).trans
    (PontryaginDual.bidualEquiv (Multiplicative ℤ)).symm

/-- Canonical Pontryagin dual isomorphism
`PontryaginDual (Multiplicative (UnitAddTorus (Fin n))) ≃ₜ* (Fin n → Multiplicative ℤ)`. -/
def pontryaginDualUnitAddTorusEquiv (n : ℕ) :
    PontryaginDual (Multiplicative (UnitAddTorus (Fin n))) ≃ₜ* (Fin n → Multiplicative ℤ) :=
  ((PontryaginDual.congr (multiplicativeUnitAddTorusEquiv n)).trans
    (PontryaginDual.piMulEquiv (fun _ : Fin n ↦ Circle))).trans
    (piCongrRightMulEquiv _ _ fun _ ↦ pontryaginDualCircleEquiv)

/-- Pointwise evaluation of `(pontryaginDualUnitAddTorusEquiv n).symm`. -/
@[simp, grind =]
theorem pontryaginDualUnitAddTorusEquiv_symm_apply (n : ℕ)
    (k : Fin n → Multiplicative ℤ) (t : Multiplicative (UnitAddTorus (Fin n))) :
    (pontryaginDualUnitAddTorusEquiv n).symm k t =
      ∏ i : Fin n, AddCircle.toCircle (Multiplicative.toAdd t i) ^ (k i).toAdd := by
  change (PontryaginDual.piMulEquiv (fun _ : Fin n ↦ Circle)).symm
    (fun i ↦ pontryaginDualCircleEquiv.symm (k i)) (multiplicativeUnitAddTorusEquiv n t) = _
  rw [PontryaginDual.piMulEquiv_symm_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : multiplicativeUnitAddTorusEquiv n t i =
      AddCircle.toCircle (Multiplicative.toAdd t i) :=
    TauCeti.toMul_unitAddTorusEquivPiCircle_apply (Multiplicative.toAdd t) i
  rw [hi]
  change TauCeti.circleEquivPontryaginDualInt
    (AddCircle.toCircle (Multiplicative.toAdd t i)) (k i) = _
  exact TauCeti.circleEquivPontryaginDualInt_apply_apply _ (k i)

/-- Canonical Pontryagin dual isomorphism
`PontryaginDual (Multiplicative (Fin r → ℤ)) ≃ₜ* (Fin r → Circle)`. -/
def pontryaginDualFreeEquiv (r : ℕ) :
    PontryaginDual (Multiplicative (Fin r → ℤ)) ≃ₜ* (Fin r → Circle) :=
  ((PontryaginDual.congr (multiplicativePiEquiv (fun _ : Fin r ↦ ℤ))).trans
    (PontryaginDual.piMulEquiv (fun _ : Fin r ↦ Multiplicative ℤ))).trans
    (piCongrRightMulEquiv _ _ fun _ ↦ TauCeti.circleEquivPontryaginDualInt.symm)

/-- Coordinate evaluation of `pontryaginDualFreeEquiv r`. -/
@[simp, grind =]
theorem pontryaginDualFreeEquiv_apply (r : ℕ)
    (χ : PontryaginDual (Multiplicative (Fin r → ℤ))) (i : Fin r) :
    pontryaginDualFreeEquiv r χ i = χ (Multiplicative.ofAdd (Pi.single i 1)) := by
  change TauCeti.circleEquivPontryaginDualInt.symm
    (PontryaginDual.piMulEquiv (fun _ : Fin r ↦ Multiplicative ℤ)
      (PontryaginDual.congr (multiplicativePiEquiv (fun _ : Fin r ↦ ℤ)) χ) i) = _
  rw [TauCeti.circleEquivPontryaginDualInt_symm_apply, PontryaginDual.piMulEquiv_apply,
    PontryaginDual.congr_apply]
  congr 1

/-- Pointwise evaluation of `(pontryaginDualFreeEquiv r).symm`. -/
@[simp, grind =]
theorem pontryaginDualFreeEquiv_symm_apply (r : ℕ)
    (z : Fin r → Circle) (m : Multiplicative (Fin r → ℤ)) :
    (pontryaginDualFreeEquiv r).symm z m =
      ∏ i : Fin r, z i ^ (Multiplicative.toAdd m i) := by
  change (PontryaginDual.piMulEquiv (fun _ : Fin r ↦ Multiplicative ℤ)).symm
    (fun i ↦ TauCeti.circleEquivPontryaginDualInt (z i))
    (multiplicativePiEquiv (fun _ : Fin r ↦ ℤ) m) = _
  rw [PontryaginDual.piMulEquiv_symm_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact TauCeti.circleEquivPontryaginDualInt_apply_apply (z i) _

private def multiplicativeElementaryAbelianEquiv (sig : ElementaryLieSignature) :
    Multiplicative (ElementaryAbelianGroup sig) ≃ₜ*
      Multiplicative (EuclideanSpace ℝ (Fin sig.realDim)) ×
        (Multiplicative (UnitAddTorus (Fin sig.torusDim)) ×
          (Multiplicative (Fin sig.freeRank → ℤ) ×
            Multiplicative (TorsionFactor sig))) :=
  (multiplicativeProdEquiv _ _).trans
    (prodCongrMulEquiv (ContinuousMulEquiv.refl _)
      ((multiplicativeProdEquiv _ _).trans
        (prodCongrMulEquiv (ContinuousMulEquiv.refl _) (multiplicativeProdEquiv _ _))))

/-- **Pontryagin dual of a canonical elementary abelian Lie group**: for any signature `sig`,
`PontryaginDual (Multiplicative (ElementaryAbelianGroup sig))` decomposes as the product of the
Euclidean dual, the discrete dual lattice of the torus factor, the dual torus of the free
discrete lattice, and the finite discrete dual of the torsion factor. -/
def pontryaginDualElementaryAbelianGroupEquiv (sig : ElementaryLieSignature) :
    PontryaginDual (Multiplicative (ElementaryAbelianGroup sig)) ≃ₜ*
      Multiplicative (EuclideanSpace ℝ (Fin sig.realDim)) ×
        (Fin sig.torusDim → Multiplicative ℤ) ×
        (Fin sig.freeRank → Circle) ×
        PontryaginDual (Multiplicative (TorsionFactor sig)) :=
  let e1 := PontryaginDual.congr (multiplicativeElementaryAbelianEquiv sig)
  let e2 := PontryaginDual.prodMulEquiv (Multiplicative (EuclideanSpace ℝ (Fin sig.realDim)))
    (Multiplicative (UnitAddTorus (Fin sig.torusDim)) ×
      (Multiplicative (Fin sig.freeRank → ℤ) × Multiplicative (TorsionFactor sig)))
  let e3 := PontryaginDual.prodMulEquiv (Multiplicative (UnitAddTorus (Fin sig.torusDim)))
    (Multiplicative (Fin sig.freeRank → ℤ) × Multiplicative (TorsionFactor sig))
  let e4 := PontryaginDual.prodMulEquiv (Multiplicative (Fin sig.freeRank → ℤ))
    (Multiplicative (TorsionFactor sig))
  ((e1.trans e2).trans
    (prodCongrMulEquiv (ContinuousMulEquiv.refl _)
      (e3.trans (prodCongrMulEquiv (ContinuousMulEquiv.refl _) e4)))).trans
    (prodCongrMulEquiv (pontryaginDualEuclideanSpaceEquiv sig.realDim)
      (prodCongrMulEquiv (pontryaginDualUnitAddTorusEquiv sig.torusDim)
        (prodCongrMulEquiv (pontryaginDualFreeEquiv sig.freeRank)
          (ContinuousMulEquiv.refl _))))

/-- Pointwise evaluation of `(pontryaginDualElementaryAbelianGroupEquiv sig).symm` on a tuple
`(ξ, k, z, ψ)` at `Multiplicative.ofAdd (x, t, (m, f))`. -/
@[simp, grind =]
theorem pontryaginDualElementaryAbelianGroupEquiv_symm_apply (sig : ElementaryLieSignature)
    (ξ : Multiplicative (EuclideanSpace ℝ (Fin sig.realDim)))
    (k : Fin sig.torusDim → Multiplicative ℤ)
    (z : Fin sig.freeRank → Circle)
    (ψ : PontryaginDual (Multiplicative (TorsionFactor sig)))
    (x : EuclideanSpace ℝ (Fin sig.realDim))
    (t : UnitAddTorus (Fin sig.torusDim))
    (m : Fin sig.freeRank → ℤ)
    (f : TorsionFactor sig) :
    (pontryaginDualElementaryAbelianGroupEquiv sig).symm (ξ, k, z, ψ)
        (Multiplicative.ofAdd (x, t, (m, f))) =
      (pontryaginDualEuclideanSpaceEquiv sig.realDim).symm ξ (Multiplicative.ofAdd x) *
        (pontryaginDualUnitAddTorusEquiv sig.torusDim).symm k (Multiplicative.ofAdd t) *
        (pontryaginDualFreeEquiv sig.freeRank).symm z (Multiplicative.ofAdd m) *
        ψ (Multiplicative.ofAdd f) := by
  change (pontryaginDualEuclideanSpaceEquiv sig.realDim).symm ξ (Multiplicative.ofAdd x) *
    ((pontryaginDualUnitAddTorusEquiv sig.torusDim).symm k (Multiplicative.ofAdd t) *
      ((pontryaginDualFreeEquiv sig.freeRank).symm z (Multiplicative.ofAdd m) *
        ψ (Multiplicative.ofAdd f))) = _
  simp only [mul_assoc]

/-- Evaluation of the free-lattice dual coordinate of `pontryaginDualElementaryAbelianGroupEquiv`.
-/
@[simp, grind =]
theorem pontryaginDualElementaryAbelianGroupEquiv_apply_free (sig : ElementaryLieSignature)
    (χ : PontryaginDual (Multiplicative (ElementaryAbelianGroup sig))) (i : Fin sig.freeRank) :
    (pontryaginDualElementaryAbelianGroupEquiv sig χ).2.2.1 i =
      χ (Multiplicative.ofAdd (0, 0, (Pi.single i 1, 0))) := by
  change pontryaginDualFreeEquiv sig.freeRank _ i = _
  rw [pontryaginDualFreeEquiv_apply]
  rfl

/-- Evaluation of the finite-torsion dual component of
`pontryaginDualElementaryAbelianGroupEquiv`. -/
@[simp, grind =]
theorem pontryaginDualElementaryAbelianGroupEquiv_apply_torsion (sig : ElementaryLieSignature)
    (χ : PontryaginDual (Multiplicative (ElementaryAbelianGroup sig)))
    (f : TorsionFactor sig) :
    (pontryaginDualElementaryAbelianGroupEquiv sig χ).2.2.2 (Multiplicative.ofAdd f) =
      χ (Multiplicative.ofAdd (0, 0, (0, f))) := by
  rfl

/-- The Pontryagin dual of the finite torsion factor `Multiplicative (TorsionFactor sig)` is
finite. -/
theorem finite_pontryaginDual_torsionFactor (sig : ElementaryLieSignature) :
    Finite (PontryaginDual (Multiplicative (TorsionFactor sig))) := by
  have : DiscreteTopology (Multiplicative (TorsionFactor sig)) :=
    inferInstanceAs (DiscreteTopology (TorsionFactor sig))
  have : CompactSpace (Multiplicative (TorsionFactor sig)) :=
    inferInstanceAs (CompactSpace (TorsionFactor sig))
  infer_instance

/-- The Pontryagin dual of the finite torsion factor `Multiplicative (TorsionFactor sig)` carries
the discrete topology. -/
theorem discreteTopology_pontryaginDual_torsionFactor (sig : ElementaryLieSignature) :
    DiscreteTopology (PontryaginDual (Multiplicative (TorsionFactor sig))) := by
  have : CompactSpace (Multiplicative (TorsionFactor sig)) :=
    inferInstanceAs (CompactSpace (TorsionFactor sig))
  infer_instance

/-- The discrete dual factor
`(Fin sig.torusDim → Multiplicative ℤ) × PontryaginDual (Multiplicative (TorsionFactor sig))`
carries the discrete topology. -/
theorem discreteTopology_torusDual_prod_torsionDual (sig : ElementaryLieSignature) :
    DiscreteTopology
      ((Fin sig.torusDim → Multiplicative ℤ) ×
        PontryaginDual (Multiplicative (TorsionFactor sig))) := by
  have : DiscreteTopology (PontryaginDual (Multiplicative (TorsionFactor sig))) :=
    discreteTopology_pontryaginDual_torsionFactor sig
  infer_instance

/-- Concrete intended-domain witness on `ℝ × 𝕋 × ℤ × ℤ/2ℤ` (`sig = ⟨1, 1, 1, 1, fun _ ↦ 0⟩`)
verifying nontriviality of the Pontryagin dual decomposition alongside discreteness and finiteness
of the discrete and torsion dual factors. -/
theorem exists_nontrivial_elementaryAbelianDual_witness :
    let sig : ElementaryLieSignature := ⟨1, 1, 1, 1, fun _ ↦ 0⟩
    Nontrivial (PontryaginDual (Multiplicative (ElementaryAbelianGroup sig))) ∧
      Finite (PontryaginDual (Multiplicative (TorsionFactor sig))) ∧
      DiscreteTopology
        ((Fin sig.torusDim → Multiplicative ℤ) ×
          PontryaginDual (Multiplicative (TorsionFactor sig))) := by
  let sig : ElementaryLieSignature := ⟨1, 1, 1, 1, fun _ ↦ 0⟩
  refine ⟨⟨⟨(pontryaginDualElementaryAbelianGroupEquiv sig).symm
      (1, 1, fun _ ↦ (-1 : Circle), 1), 1, ?_⟩⟩,
    finite_pontryaginDual_torsionFactor sig,
    discreteTopology_torusDual_prod_torsionDual sig⟩
  intro heq
  have hval := DFunLike.congr_fun heq
    (Multiplicative.ofAdd ((0 : EuclideanSpace ℝ (Fin 1)),
      (0 : UnitAddTorus (Fin 1)), ((fun _ : Fin 1 ↦ (1 : ℤ)), (0 : TorsionFactor sig))))
  rw [pontryaginDualElementaryAbelianGroupEquiv_symm_apply] at hval
  have h1 : (pontryaginDualEuclideanSpaceEquiv 1).symm 1
      (Multiplicative.ofAdd (0 : EuclideanSpace ℝ (Fin 1))) = 1 := by
    change ((pontryaginDualEuclideanSpaceEquiv 1).symm 1) (1 : Multiplicative _) = 1
    exact _root_.map_one _
  have h2 : (pontryaginDualUnitAddTorusEquiv 1).symm 1
      (Multiplicative.ofAdd (0 : UnitAddTorus (Fin 1))) = 1 := by
    change ((pontryaginDualUnitAddTorusEquiv 1).symm 1) (1 : Multiplicative _) = 1
    exact _root_.map_one _
  have h3 : (pontryaginDualFreeEquiv 1).symm (fun _ ↦ (-1 : Circle))
      (Multiplicative.ofAdd (fun _ : Fin 1 ↦ (1 : ℤ))) = -1 := by
    rw [pontryaginDualFreeEquiv_symm_apply]
    simp
  have h4 : (1 : PontryaginDual (Multiplicative (TorsionFactor sig)))
      (Multiplicative.ofAdd (0 : TorsionFactor sig)) = 1 := rfl
  rw [h1, h2, h3, h4] at hval
  change (1 : Circle) * 1 * (-1) * 1 = (1 : Circle) at hval
  simp only [one_mul, mul_one] at hval
  have hcoe : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val hval
  norm_num at hcoe

end ElementaryDual

end SchwartzBruhat
