module

public import PaperLib.LinearAlgebra.HodgeStructure.Level
public import PaperLib.LinearAlgebra.HodgeStructure.TypedMorphism
public import TauCeti.Geometry.Hodge.Mixed.Morphism

import TauCeti.Geometry.Hodge.Mixed.Strictness

/-!
# Extendable Hodge Classes, K3-Type Correspondences, and Cohomology Images

This module develops extendable Hodge classes for morphisms of mixed Hodge structures, K3-type
pure Hodge structures and typed correspondence transfer, abelian-type odd-weight Hodge level
vanishing, and exact-sequence cohomology image equality:

1. **Extendable Hodge classes for morphisms of mixed Hodge structures**:
   `PaperLib.Hodge.MixedHodgeStructure.Hom.extendableSubmodule`, Deligne strictness identification
   with `LinearMap.range f.toLinearMap ⊓ target.F p`, weight-`m` characterization
   `target.WC m ⊓ target.F p` when `LinearMap.range f.toRatLinearMap = target.WQ m`, composition
   functoriality, and birational independence from the source when the rational images coincide.
2. **K3-type pure Hodge structures, typed correspondence transfer, and abelian-type Hodge level**:
   `PaperLib.Hodge.HodgeStructureOn.IsK3Type`, Hodge-number symmetry and vanishing, step collapse
   `F (ℓ + 2) = ⊥` and `piece (ℓ + 1) = F (ℓ + 1)`, typed correspondence transfer from weight `2ℓ`
   to weight `2` along bidegree-`(1 - ℓ, 1 - ℓ)` morphisms, restriction into
   `PaperLib.Hodge.MixedHodgeStructure.Hom.extendableSubmodule j 2`, and
   `PaperLib.Hodge.HodgeStructureOn.IsAbelianTypeLevel` for odd weights `n = 2k - 1`.
3. **Exact-sequence cohomology image equality**:
   `PaperLib.LinearMap.range_comp_eq_range_of_range_eq_ker` over arbitrary rings and its mixed
   Hodge specialization
   `PaperLib.Hodge.MixedHodgeStructure.Hom.range_comp_eq_WQ_of_exact_exceptional`.
4. **Under standard Lean axioms, nontrivial witnesses and sharpness counterexamples**:
   explicit weight-`2` and weight-`4` K3-type witnesses on `Fin 3 → ℂ` and negative witness on
   `tate (-1)`, positive and negative witnesses for `IsAbelianTypeLevel` on `Fin 2 → ℂ`, and
   positive and sharpness witnesses on `Fin 2 → ℚ` for
   `PaperLib.LinearMap.range_comp_eq_range_of_range_eq_ker`.

## Main declarations

* `PaperLib.Hodge.MixedHodgeStructure.Hom.extendableSubmodule`,
  `PaperLib.Hodge.MixedHodgeStructure.Hom.extendableSubmodule_eq_range_inf_F`,
  `PaperLib.Hodge.MixedHodgeStructure.Hom.extendableSubmodule_eq_WC_inf_F`,
  `PaperLib.Hodge.MixedHodgeStructure.Hom.map_extendableSubmodule_eq`,
  `PaperLib.Hodge.MixedHodgeStructure.Hom.extendableSubmodule_eq_of_range_eq`.
* `PaperLib.Hodge.HodgeStructureOn.IsK3Type`,
  `PaperLib.Hodge.HodgeStructureOn.IsK3Type.exists_ne_zero_mem_piece_add_one`,
  `PaperLib.Hodge.HodgeStructureOn.IsTypedMorphism.map_mem_piece_two_of_isK3Type`,
  `PaperLib.Hodge.MixedHodgeStructure.Hom.map_k3Correspondence_mem_extendableSubmodule`,
  `PaperLib.Hodge.HodgeStructureOn.IsAbelianTypeLevel`.
* `PaperLib.LinearMap.range_comp_eq_range_of_range_eq_ker`,
  `PaperLib.Hodge.MixedHodgeStructure.Hom.range_comp_eq_WQ_of_exact_exceptional`.

## References

* P. Deligne, *Théorie de Hodge : II*, Publ. Math. IHÉS 40 (1971), 5–57.
* P. Deligne, *Théorie de Hodge : III*, Publ. Math. IHÉS 44 (1974), 5–77.
* C. A. M. Peters and J. H. M. Steenbrink, *Mixed Hodge Structures*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete 52, Springer, 2008.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge Studies in Advanced
  Mathematics 76, Cambridge University Press, 2002.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry II*, Cambridge Studies in Advanced
  Mathematics 77, Cambridge University Press, 2003.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace PaperLib

open TauCeti.Hodge

/-! ### 1. Extendable Hodge classes for morphisms of mixed Hodge structures -/

namespace Hodge

namespace MixedHodgeStructure.Hom

section Extendable

universe u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃

variable {V₁ℤ : Type u₁} {V₁ℚ : Type v₁} {V₁ℂ : Type w₁}
variable {V₂ℤ : Type u₂} {V₂ℚ : Type v₂} {V₂ℂ : Type w₂}
variable {V₃ℤ : Type u₃} {V₃ℚ : Type v₃} {V₃ℂ : Type w₃}
variable [AddCommGroup V₁ℤ] [AddCommGroup V₁ℚ] [Module ℚ V₁ℚ] [AddCommGroup V₁ℂ] [Module ℂ V₁ℂ]
variable [AddCommGroup V₂ℤ] [AddCommGroup V₂ℚ] [Module ℚ V₂ℚ] [AddCommGroup V₂ℂ] [Module ℂ V₂ℂ]
variable [AddCommGroup V₃ℤ] [AddCommGroup V₃ℚ] [Module ℚ V₃ℚ] [AddCommGroup V₃ℂ] [Module ℂ V₃ℂ]
variable {ι₁ℚ : V₁ℤ →ₗ[ℤ] V₁ℚ} {ι₁ℂ : V₁ℤ →ₗ[ℤ] V₁ℂ}
variable {ι₂ℚ : V₂ℤ →ₗ[ℤ] V₂ℚ} {ι₂ℂ : V₂ℤ →ₗ[ℤ] V₂ℂ}
variable {ι₃ℚ : V₃ℤ →ₗ[ℤ] V₃ℚ} {ι₃ℂ : V₃ℤ →ₗ[ℤ] V₃ℂ}
variable {h₁ℚ : IsBaseChange ℚ ι₁ℚ} {h₁ℂ : IsBaseChange ℂ ι₁ℂ}
variable {h₂ℚ : IsBaseChange ℚ ι₂ℚ} {h₂ℂ : IsBaseChange ℂ ι₂ℂ}
variable {h₃ℚ : IsBaseChange ℚ ι₃ℚ} {h₃ℂ : IsBaseChange ℂ ι₃ℂ}
variable {source : MixedHodgeStructure h₁ℚ h₁ℂ} {target : MixedHodgeStructure h₂ℚ h₂ℂ}
variable {third : MixedHodgeStructure h₃ℚ h₃ℂ}

/-- The **submodule of extendable `p`-th Hodge filtration classes** in `target` along a morphism
`f : source.Hom target` of mixed Hodge structures: the image `(source.F p).map f.toLinearMap` of
the `p`-th Hodge filtration step of `source`. -/
noncomputable def extendableSubmodule (f : source.Hom target) (p : ℤ) : Submodule ℂ V₂ℂ :=
  (source.F p).map f.toLinearMap

theorem extendableSubmodule_def (f : source.Hom target) (p : ℤ) :
    extendableSubmodule f p = (source.F p).map f.toLinearMap :=
  (rfl)

@[grind =]
theorem mem_extendableSubmodule_iff (f : source.Hom target) (p : ℤ) (x : V₂ℂ) :
    x ∈ extendableSubmodule f p ↔ ∃ y ∈ source.F p, f.toLinearMap y = x :=
  Submodule.mem_map

/-- **Strictness characterization of extendable Hodge classes**: by Deligne strictness for the
Hodge filtration, `extendableSubmodule f p` coincides with `LinearMap.range f.toLinearMap ⊓
target.F p`. -/
theorem extendableSubmodule_eq_range_inf_F (f : source.Hom target) (p : ℤ) :
    extendableSubmodule f p = LinearMap.range f.toLinearMap ⊓ target.F p :=
  (f.range_inf_F_eq_map_F p).symm

/-- Elementwise strictness criterion: `x ∈ extendableSubmodule f p` if and only if `x` lies in
both `LinearMap.range f.toLinearMap` and `target.F p`. -/
theorem mem_extendableSubmodule_iff_mem_range_and_F (f : source.Hom target) (p : ℤ) (x : V₂ℂ) :
    x ∈ extendableSubmodule f p ↔ x ∈ LinearMap.range f.toLinearMap ∧ x ∈ target.F p := by
  rw [extendableSubmodule_eq_range_inf_F f p, Submodule.mem_inf]

/-- If the rational image of `f` equals the `m`-th rational weight step `target.WQ m`, then the
complex image of `f` equals `target.WC m`. -/
theorem range_toLinearMap_eq_WC_of_range_toRatLinearMap_eq (f : source.Hom target) {m : ℤ}
    (hrange : LinearMap.range f.toRatLinearMap = target.WQ m) :
    LinearMap.range f.toLinearMap = target.WC m := by
  rw [f.range_toLinearMap, hrange, target.WC_def]

/-- **Weight-step characterization of extendable Hodge classes**: when the rational image of `f`
cuts out `target.WQ m`, the extendable submodule `extendableSubmodule f p` depends only on
`target` and equals `target.WC m ⊓ target.F p`. -/
theorem extendableSubmodule_eq_WC_inf_F (f : source.Hom target) {m : ℤ}
    (hrange : LinearMap.range f.toRatLinearMap = target.WQ m) (p : ℤ) :
    extendableSubmodule f p = target.WC m ⊓ target.F p := by
  rw [extendableSubmodule_eq_range_inf_F f p,
    range_toLinearMap_eq_WC_of_range_toRatLinearMap_eq f hrange]

/-- Elementwise weight-step characterization: when `LinearMap.range f.toRatLinearMap =
target.WQ m`, `x ∈ extendableSubmodule f p ↔ x ∈ target.WC m ∧ x ∈ target.F p`. -/
theorem mem_extendableSubmodule_iff_mem_WC_and_F (f : source.Hom target) {m : ℤ}
    (hrange : LinearMap.range f.toRatLinearMap = target.WQ m) (p : ℤ) (x : V₂ℂ) :
    x ∈ extendableSubmodule f p ↔ x ∈ target.WC m ∧ x ∈ target.F p := by
  rw [extendableSubmodule_eq_WC_inf_F f hrange p, Submodule.mem_inf]

/-- **Composition functoriality of extendable Hodge classes**: pushing `extendableSubmodule f p`
forward along `g : target.Hom third` yields `extendableSubmodule (g.comp f) p`. -/
theorem map_extendableSubmodule_eq (f : source.Hom target) (g : target.Hom third) (p : ℤ) :
    (extendableSubmodule f p).map g.toLinearMap = extendableSubmodule (g.comp f) p := by
  rw [extendableSubmodule_def, extendableSubmodule_def, ← Submodule.map_comp]
  have hcomp : g.toLinearMap ∘ₗ f.toLinearMap = (g.comp f).toLinearMap := by
    rw [TauCeti.Hodge.MixedHodgeStructure.Hom.toLinearMap_def,
      TauCeti.Hodge.MixedHodgeStructure.Hom.toLinearMap_def,
      TauCeti.Hodge.MixedHodgeStructure.Hom.toLinearMap_def,
      TauCeti.Hodge.MixedHodgeStructure.Hom.comp_toRatLinearMap,
      TauCeti.Hodge.rationalMapToComplex_comp h₁ℚ h₁ℂ h₂ℚ h₂ℂ h₃ℚ h₃ℂ]
  rw [hcomp]

/-- **Birational / compactification independence of extendable Hodge classes**: two morphisms
`f₁ : source.Hom target` and `f₂ : H₂.Hom target` into the same target mixed Hodge structure having
equal rational images have identical extendable Hodge submodules in every degree `p`. -/
theorem extendableSubmodule_eq_of_range_eq {H₂ : MixedHodgeStructure h₃ℚ h₃ℂ}
    (f₁ : source.Hom target) (f₂ : H₂.Hom target)
    (hrange : LinearMap.range f₁.toRatLinearMap = LinearMap.range f₂.toRatLinearMap) (p : ℤ) :
    extendableSubmodule f₁ p = extendableSubmodule f₂ p := by
  rw [extendableSubmodule_eq_range_inf_F f₁ p, extendableSubmodule_eq_range_inf_F f₂ p,
    f₁.range_toLinearMap, f₂.range_toLinearMap, hrange]

end Extendable

end MixedHodgeStructure.Hom

/-! ### 2. K3-type pure Hodge structures, correspondence transfer, and abelian-type Hodge level -/

namespace HodgeStructureOn

section K3AndAbelianType

universe u₁ u₂

variable {W : Type u₁} {W₂ : Type u₂}
variable [AddCommGroup W] [Module ℂ W] [AddCommGroup W₂] [Module ℂ W₂]
variable {ω : Conjugation W} {ω₂ : Conjugation W₂} {n n₂ : ℤ}

/-- A pure Hodge structure `hs` of weight `n` is of **K3 type centered at `(ℓ, ℓ)`** if `n = 2 * ℓ`,
all Hodge components outside `{ℓ - 1, ℓ, ℓ + 1}` vanish (Hodge level at most `2`), and the outer
holomorphic-type component `H^{ℓ + 1, ℓ - 1}` is one-dimensional (`hs.hodgeNumber (ℓ + 1) = 1`).
For `ℓ = 1` (`n = 2`), this recovers weight-`2` K3-type Hodge structures with `h^{2, 0} = 1` and
support in `{0, 1, 2}`. -/
def IsK3Type (hs : HodgeStructureOn W ω n) (ℓ : ℤ) : Prop :=
  n = 2 * ℓ ∧ (∀ p : ℤ, p ≠ ℓ - 1 → p ≠ ℓ → p ≠ ℓ + 1 → hs.piece p = ⊥) ∧
    hs.hodgeNumber (ℓ + 1) = 1

@[grind =]
theorem isK3Type_iff (hs : HodgeStructureOn W ω n) (ℓ : ℤ) :
    IsK3Type hs ℓ ↔ n = 2 * ℓ ∧ (∀ p : ℤ, p ≠ ℓ - 1 → p ≠ ℓ → p ≠ ℓ + 1 → hs.piece p = ⊥) ∧
      hs.hodgeNumber (ℓ + 1) = 1 :=
  Iff.rfl

namespace IsK3Type

variable {hs : HodgeStructureOn W ω n} {ℓ : ℤ}

/-- The weight of a K3-type pure Hodge structure centered at `ℓ` is `2 * ℓ`. -/
theorem weight_eq (h : IsK3Type hs ℓ) : n = 2 * ℓ :=
  h.1

/-- Outside `{ℓ - 1, ℓ, ℓ + 1}`, every Hodge component of a K3-type structure vanishes. -/
theorem piece_eq_bot_of_ne (h : IsK3Type hs ℓ) {p : ℤ} (h₁ : p ≠ ℓ - 1) (h₂ : p ≠ ℓ)
    (h₃ : p ≠ ℓ + 1) : hs.piece p = ⊥ :=
  h.2.1 p h₁ h₂ h₃

/-- The `(ℓ + 1, ℓ - 1)`-Hodge number of a K3-type structure equals `1`. -/
theorem hodgeNumber_add_one (h : IsK3Type hs ℓ) : hs.hodgeNumber (ℓ + 1) = 1 :=
  h.2.2

/-- By Hodge symmetry (`hodgeNumber_symm`, without needing ambient finite-dimensionality), the
`(ℓ - 1, ℓ + 1)`-Hodge number of a K3-type structure also equals `1`. -/
theorem hodgeNumber_sub_one (h : IsK3Type hs ℓ) : hs.hodgeNumber (ℓ - 1) = 1 := by
  have hsymm := hs.hodgeNumber_symm (ℓ + 1)
  have hidx : n - (ℓ + 1) = ℓ - 1 := by have := h.weight_eq; omega
  rwa [hidx, eq_comm, h.hodgeNumber_add_one] at hsymm

/-- Outside `{ℓ - 1, ℓ, ℓ + 1}`, every Hodge number of a K3-type structure vanishes. -/
theorem hodgeNumber_eq_zero_of_ne (h : IsK3Type hs ℓ) {p : ℤ} (h₁ : p ≠ ℓ - 1) (h₂ : p ≠ ℓ)
    (h₃ : p ≠ ℓ + 1) : hs.hodgeNumber p = 0 := by
  rw [hs.hodgeNumber_def, h.piece_eq_bot_of_ne h₁ h₂ h₃, finrank_bot]

/-- Above `ℓ + 1`, the Hodge filtration of a K3-type structure vanishes: `hs.F (ℓ + 2) = ⊥`. -/
theorem F_add_two_eq_bot (h : IsK3Type hs ℓ) : hs.F (ℓ + 2) = ⊥ := by
  rw [hs.F_eq_iSup_piece (ℓ + 2)]
  refine bot_unique (iSup₂_le fun q hq ↦ ?_)
  rw [h.piece_eq_bot_of_ne (by omega) (by omega) (by omega)]

/-- In a K3-type structure, `hs.piece (ℓ + 1)` coincides with the filtration step
`hs.F (ℓ + 1)`. -/
theorem piece_add_one_eq_F_add_one (h : IsK3Type hs ℓ) : hs.piece (ℓ + 1) = hs.F (ℓ + 1) := by
  have hstep := hs.F_eq_piece_sup_succ (ℓ + 1)
  rw [show ℓ + 1 + 1 = ℓ + 2 by ring, h.F_add_two_eq_bot, sup_bot_eq] at hstep
  exact hstep.symm

/-- Every K3-type pure Hodge structure admits a nonzero class in `hs.piece (ℓ + 1)`. -/
theorem exists_ne_zero_mem_piece_add_one (h : IsK3Type hs ℓ) :
    ∃ η ∈ hs.piece (ℓ + 1), η ≠ 0 := by
  have hfin : Module.finrank ℂ (hs.piece (ℓ + 1)) = 1 :=
    (hs.hodgeNumber_def (ℓ + 1)).symm.trans h.hodgeNumber_add_one
  have : Nontrivial (hs.piece (ℓ + 1)) := Module.nontrivial_of_finrank_eq_succ hfin
  obtain ⟨η, hη⟩ := exists_ne (0 : hs.piece (ℓ + 1))
  exact ⟨η.1, η.2, Subtype.coe_ne_coe.mpr hη⟩

/-- Tate-twisting a K3-type pure Hodge structure centered at `ℓ` by `m` yields a K3-type pure Hodge
structure centered at `ℓ - m`. -/
theorem tateTwist (h : IsK3Type hs ℓ) (m : ℤ) : IsK3Type (hs.tateTwist m) (ℓ - m) := by
  refine ⟨by have := h.weight_eq; omega, fun p h₁ h₂ h₃ ↦ ?_, ?_⟩
  · rw [TauCeti.Hodge.HodgeStructureOn.tateTwist_piece]
    exact h.piece_eq_bot_of_ne (by omega) (by omega) (by omega)
  · rw [TauCeti.Hodge.HodgeStructureOn.tateTwist_hodgeNumber, show ℓ - m + 1 + m = ℓ + 1 by ring]
    exact h.hodgeNumber_add_one

end IsK3Type

/-- **Typed correspondence transfer from K3-type weight `2ℓ` to weight `2`**: if `hs₁` is of K3
type centered at `ℓ` and `g : W →ₗ[ℂ] W₂` is a typed morphism of bidegree `(1 - ℓ, 1 - ℓ)` into
`hs₂`, then `hs₂` has weight `2`, and for every `η ∈ hs₁.piece (ℓ + 1)` its image `g η` lies in
`hs₂.piece 2` and hence in `hs₂.F 2`. -/
theorem IsTypedMorphism.map_mem_piece_two_of_isK3Type {ℓ : ℤ} {hs₁ : HodgeStructureOn W ω n}
    {hs₂ : HodgeStructureOn W₂ ω₂ n₂} {g : W →ₗ[ℂ] W₂} (hK3 : IsK3Type hs₁ ℓ)
    (hg : TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism (1 - ℓ) hs₁ hs₂ g) :
    n₂ = 2 ∧ ∀ η ∈ hs₁.piece (ℓ + 1), g η ∈ hs₂.piece 2 ∧ g η ∈ hs₂.F 2 := by
  have hw : n₂ = 2 := by have := hK3.weight_eq; have := hg.weight_eq; omega
  refine ⟨hw, fun η hη ↦ ?_⟩
  have hpiece : g η ∈ hs₂.piece 2 := by
    simpa only [show ℓ + 1 + (1 - ℓ) = 2 by ring] using hg.map_mem_piece hη
  exact ⟨hpiece, hs₂.piece_le_F 2 hpiece⟩

/-- A pure Hodge structure `hs` of weight `n` has **abelian-type odd-weight Hodge level** at `k` if
`n = 2 * k - 1` and all Hodge components outside `{k - 1, k}` vanish (`hs.hodgeLevel ≤ 1`). For
`k = 1` (`n = 1`), this describes weight-`1` abelian-variety Hodge structures; for general `k`,
this is the Hodge-level condition under which the `k`-th Griffiths and Weil intermediate Jacobians
are polarized abelian varieties up to sign. -/
def IsAbelianTypeLevel (hs : HodgeStructureOn W ω n) (k : ℤ) : Prop :=
  n = 2 * k - 1 ∧ ∀ p : ℤ, p ≠ k → p ≠ k - 1 → hs.piece p = ⊥

@[grind =]
theorem isAbelianTypeLevel_iff (hs : HodgeStructureOn W ω n) (k : ℤ) :
    IsAbelianTypeLevel hs k ↔ n = 2 * k - 1 ∧ ∀ p : ℤ, p ≠ k → p ≠ k - 1 → hs.piece p = ⊥ :=
  Iff.rfl

namespace IsAbelianTypeLevel

variable {hs : HodgeStructureOn W ω n} {k : ℤ}

/-- The weight of an abelian-type pure Hodge structure at index `k` is `2 * k - 1`. -/
theorem weight_eq (h : IsAbelianTypeLevel hs k) : n = 2 * k - 1 :=
  h.1

/-- Outside `{k, k - 1}`, every Hodge component vanishes. -/
theorem piece_eq_bot_of_ne (h : IsAbelianTypeLevel hs k) {p : ℤ} (h₁ : p ≠ k) (h₂ : p ≠ k - 1) :
    hs.piece p = ⊥ :=
  h.2 p h₁ h₂

/-- Vanishing of the Hodge filtration above `k`: `hs.F (k + 1) = ⊥`. -/
theorem F_add_one_eq_bot (h : IsAbelianTypeLevel hs k) : hs.F (k + 1) = ⊥ := by
  rw [hs.F_eq_iSup_piece (k + 1)]
  refine bot_unique (iSup₂_le fun q hq ↦ ?_)
  rw [h.piece_eq_bot_of_ne (by omega) (by omega)]

/-- Exhaustiveness of the Hodge filtration at `k - 1`: `hs.F (k - 1) = ⊤`. -/
theorem F_sub_one_eq_top (h : IsAbelianTypeLevel hs k) : hs.F (k - 1) = ⊤ := by
  apply eq_top_of_isCompl_bot
  have hcompl := hs.isCompl_F_conjF (k - 1)
  have hidx : n + 1 - (k - 1) = k + 1 := by have := h.weight_eq; omega
  rwa [hidx, hs.conjF_def, h.F_add_one_eq_bot, Submodule.map_bot] at hcompl

/-- Two-term decomposition `hs.piece k ⊔ hs.piece (k - 1) = ⊤` for abelian-type odd-weight Hodge
structures. -/
theorem piece_sup_piece_eq_top (h : IsAbelianTypeLevel hs k) :
    hs.piece k ⊔ hs.piece (k - 1) = ⊤ := by
  have h1 := hs.F_eq_piece_sup_succ (k - 1)
  have h2 := hs.F_eq_piece_sup_succ k
  rw [show k - 1 + 1 = k by ring, h.F_sub_one_eq_top] at h1
  rw [h.F_add_one_eq_bot, sup_bot_eq] at h2
  rw [h2, sup_comm] at h1
  exact h1.symm

/-- Equivalence with `hodgeLevel ≤ 1` in odd weight `n = 2 * k - 1`. -/
theorem hodgeLevel_le_one (h : IsAbelianTypeLevel hs k) : hs.hodgeLevel ≤ 1 := by
  rw [hs.hodgeLevel_le_one_iff_of_odd (m := k - 1) (by have := h.weight_eq; omega)]
  intro p hp
  by_contra hne
  push Not at hne
  exact (hs.mem_hodgeSupport_iff.mp hp)
    (h.piece_eq_bot_of_ne (by omega : p ≠ k) hne.1)

end IsAbelianTypeLevel

end K3AndAbelianType

end HodgeStructureOn

namespace MixedHodgeStructure.Hom

section K3CorrespondenceExtendable

universe u₁ u₂ v₂ w₂ u₃ v₃ w₃

variable {W₁ : Type u₁} [AddCommGroup W₁] [Module ℂ W₁] {ω₁ : Conjugation W₁} {n₁ : ℤ}
variable {V₂ℤ : Type u₂} {V₂ℚ : Type v₂} {V₂ℂ : Type w₂}
variable {V₃ℤ : Type u₃} {V₃ℚ : Type v₃} {V₃ℂ : Type w₃}
variable [AddCommGroup V₂ℤ] [AddCommGroup V₂ℚ] [Module ℚ V₂ℚ] [AddCommGroup V₂ℂ] [Module ℂ V₂ℂ]
variable [AddCommGroup V₃ℤ] [AddCommGroup V₃ℚ] [Module ℚ V₃ℚ] [AddCommGroup V₃ℂ] [Module ℂ V₃ℂ]
variable {ι₂ℚ : V₂ℤ →ₗ[ℤ] V₂ℚ} {ι₂ℂ : V₂ℤ →ₗ[ℤ] V₂ℂ}
variable {ι₃ℚ : V₃ℤ →ₗ[ℤ] V₃ℚ} {ι₃ℂ : V₃ℤ →ₗ[ℤ] V₃ℂ}
variable {h₂ℚ : IsBaseChange ℚ ι₂ℚ} {h₂ℂ : IsBaseChange ℂ ι₂ℂ}
variable {h₃ℚ : IsBaseChange ℚ ι₃ℚ} {h₃ℂ : IsBaseChange ℂ ι₃ℂ}

/-- **Restriction of K3-correspondence images into extendable `(2, 0)`-classes**: given a K3-type
pure Hodge structure `hs₁` centered at `ℓ`, a pure Hodge structure `hs₂` sharing its Hodge
filtration `F` with a mixed Hodge structure `H_Xbar`, a bidegree-`(1 - ℓ, 1 - ℓ)` typed morphism
`g : hs₁ → hs₂`, and a morphism of mixed Hodge structures `j : H_Xbar.Hom H_U`, the restriction
`j.toLinearMap (g η)` of every `η ∈ hs₁.piece (ℓ + 1)` lies in `extendableSubmodule j 2` (hence
in `LinearMap.range j.toLinearMap ⊓ H_U.F 2`, and in `H_U.WC 2 ⊓ H_U.F 2` whenever
`LinearMap.range j.toRatLinearMap = H_U.WQ 2`). -/
theorem map_k3Correspondence_mem_extendableSubmodule {ℓ n₂ : ℤ}
    {hs₁ : HodgeStructureOn W₁ ω₁ n₁} {ω₂ : Conjugation V₂ℂ}
    {hs₂ : HodgeStructureOn V₂ℂ ω₂ n₂} {H_Xbar : MixedHodgeStructure h₂ℚ h₂ℂ}
    {H_U : MixedHodgeStructure h₃ℚ h₃ℂ} {g : W₁ →ₗ[ℂ] V₂ℂ}
    (hK3 : HodgeStructureOn.IsK3Type hs₁ ℓ)
    (hg : TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism (1 - ℓ) hs₁ hs₂ g)
    (hF : hs₂.F 2 ≤ H_Xbar.F 2) (j : H_Xbar.Hom H_U) {η : W₁} (hη : η ∈ hs₁.piece (ℓ + 1)) :
    j.toLinearMap (g η) ∈ extendableSubmodule j 2 ∧
      j.toLinearMap (g η) ∈ LinearMap.range j.toLinearMap ⊓ H_U.F 2 ∧
      (LinearMap.range j.toRatLinearMap = H_U.WQ 2 →
        j.toLinearMap (g η) ∈ H_U.WC 2 ⊓ H_U.F 2) := by
  have hgF2 : g η ∈ H_Xbar.F 2 :=
    hF ((HodgeStructureOn.IsTypedMorphism.map_mem_piece_two_of_isK3Type hK3 hg).2 η hη).2
  have hext : j.toLinearMap (g η) ∈ extendableSubmodule j 2 :=
    (mem_extendableSubmodule_iff j 2 _).mpr ⟨g η, hgF2, rfl⟩
  refine ⟨hext, ?_, fun hrange ↦ ?_⟩
  · rwa [← extendableSubmodule_eq_range_inf_F j 2]
  · rwa [← extendableSubmodule_eq_WC_inf_F j hrange 2]

end K3CorrespondenceExtendable

end MixedHodgeStructure.Hom

end Hodge

/-! ### 3. Exact-sequence cohomology image equality (for rational singularities) -/

namespace LinearMap

section ExactExceptionalRange

variable {R A B C D : Type*} [Ring R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- **Exact-sequence image equality under an annihilated coboundary section span**: if
`A --v--> B --δ--> D` is exact at `B` (`_root_.LinearMap.range v = _root_.LinearMap.ker δ`), and
`E ≤ B` is a submodule killed by `r : B →ₗ[R] C` (`E ≤ _root_.LinearMap.ker r`) whose `δ`-image
spans the entire image of `δ` (`E.map δ = _root_.LinearMap.range δ`), then
`_root_.LinearMap.range (r.comp v) = _root_.LinearMap.range r`.

Geometrically, for a resolution of rational singularities `v : Ztilde ⟶ Z` with smooth locus
inclusion `u : W ⟶ Ztilde` (`r = u^*`), `E` is the span of exceptional classes supported away from
`W`; exactness of the relative / Leray sequence at `H^2(Ztilde)` shows every class on `Ztilde`
differs from a pullback from `Z` by an exceptional class killed on `W`, so `(u ≫ v)^*` and `u^*`
have identical cohomology images on `W`. -/
theorem range_comp_eq_range_of_range_eq_ker (v : A →ₗ[R] B) (δ : B →ₗ[R] D) (r : B →ₗ[R] C)
    (E : Submodule R B) (hexact : _root_.LinearMap.range v = _root_.LinearMap.ker δ)
    (hker : E ≤ _root_.LinearMap.ker r) (hspan : E.map δ = _root_.LinearMap.range δ) :
    _root_.LinearMap.range (r.comp v) = _root_.LinearMap.range r := by
  refine le_antisymm (_root_.LinearMap.range_comp_le_range v r) ?_
  rintro _ ⟨b, rfl⟩
  have hδb : δ b ∈ E.map δ := by
    rw [hspan]
    exact ⟨b, rfl⟩
  obtain ⟨e, heE, hδe⟩ := hδb
  have hb_sub : b - e ∈ _root_.LinearMap.range v := by
    rw [hexact, _root_.LinearMap.mem_ker, map_sub, hδe, sub_self]
  obtain ⟨a, ha⟩ := hb_sub
  refine ⟨a, ?_⟩
  rw [_root_.LinearMap.comp_apply, ha, map_sub, _root_.LinearMap.mem_ker.mp (hker heE), sub_zero]

end ExactExceptionalRange

end LinearMap

namespace Hodge.MixedHodgeStructure.Hom

section ExactExceptionalMHS

universe u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ u₄

variable {V₁ℤ : Type u₁} {V₁ℚ : Type v₁} {V₁ℂ : Type w₁}
variable {V₂ℤ : Type u₂} {V₂ℚ : Type v₂} {V₂ℂ : Type w₂}
variable {V₃ℤ : Type u₃} {V₃ℚ : Type v₃} {V₃ℂ : Type w₃}
variable {D : Type u₄}
variable [AddCommGroup V₁ℤ] [AddCommGroup V₁ℚ] [Module ℚ V₁ℚ] [AddCommGroup V₁ℂ] [Module ℂ V₁ℂ]
variable [AddCommGroup V₂ℤ] [AddCommGroup V₂ℚ] [Module ℚ V₂ℚ] [AddCommGroup V₂ℂ] [Module ℂ V₂ℂ]
variable [AddCommGroup V₃ℤ] [AddCommGroup V₃ℚ] [Module ℚ V₃ℚ] [AddCommGroup V₃ℂ] [Module ℂ V₃ℂ]
variable [AddCommGroup D] [Module ℚ D]
variable {ι₁ℚ : V₁ℤ →ₗ[ℤ] V₁ℚ} {ι₁ℂ : V₁ℤ →ₗ[ℤ] V₁ℂ}
variable {ι₂ℚ : V₂ℤ →ₗ[ℤ] V₂ℚ} {ι₂ℂ : V₂ℤ →ₗ[ℤ] V₂ℂ}
variable {ι₃ℚ : V₃ℤ →ₗ[ℤ] V₃ℚ} {ι₃ℂ : V₃ℤ →ₗ[ℤ] V₃ℂ}
variable {h₁ℚ : IsBaseChange ℚ ι₁ℚ} {h₁ℂ : IsBaseChange ℂ ι₁ℂ}
variable {h₂ℚ : IsBaseChange ℚ ι₂ℚ} {h₂ℂ : IsBaseChange ℂ ι₂ℂ}
variable {h₃ℚ : IsBaseChange ℚ ι₃ℚ} {h₃ℂ : IsBaseChange ℂ ι₃ℂ}
variable {H_Z : MixedHodgeStructure h₁ℚ h₁ℂ} {H_Ztilde : MixedHodgeStructure h₂ℚ h₂ℂ}
variable {H_W : MixedHodgeStructure h₃ℚ h₃ℂ}

/-- **Mixed Hodge rational-image and extendable-submodule equality under an exact exceptional
coboundary**: if `v : H_Z.Hom H_Ztilde` and `r : H_Ztilde.Hom H_W` satisfy
`_root_.LinearMap.range v.toRatLinearMap = _root_.LinearMap.ker δ`,
`E ≤ _root_.LinearMap.ker r.toRatLinearMap`, and `E.map δ = _root_.LinearMap.range δ`, then
`(r.comp v).toRatLinearMap` and `r.toRatLinearMap` have equal rational ranges (hence equal
extendable Hodge submodules in every degree `p`), and if
`_root_.LinearMap.range r.toRatLinearMap = H_W.WQ m`, then
`_root_.LinearMap.range (r.comp v).toRatLinearMap = H_W.WQ m`. -/
theorem range_comp_eq_WQ_of_exact_exceptional (v : H_Z.Hom H_Ztilde) (r : H_Ztilde.Hom H_W)
    (δ : V₂ℚ →ₗ[ℚ] D) (E : Submodule ℚ V₂ℚ)
    (hexact : _root_.LinearMap.range v.toRatLinearMap = _root_.LinearMap.ker δ)
    (hker : E ≤ _root_.LinearMap.ker r.toRatLinearMap)
    (hspan : E.map δ = _root_.LinearMap.range δ) :
    _root_.LinearMap.range (r.comp v).toRatLinearMap = _root_.LinearMap.range r.toRatLinearMap ∧
      (∀ p : ℤ, extendableSubmodule (r.comp v) p = extendableSubmodule r p) ∧
      (∀ m : ℤ, _root_.LinearMap.range r.toRatLinearMap = H_W.WQ m →
        _root_.LinearMap.range (r.comp v).toRatLinearMap = H_W.WQ m) := by
  have hrange : _root_.LinearMap.range (r.comp v).toRatLinearMap =
      _root_.LinearMap.range r.toRatLinearMap := by
    rw [TauCeti.Hodge.MixedHodgeStructure.Hom.comp_toRatLinearMap]
    exact LinearMap.range_comp_eq_range_of_range_eq_ker v.toRatLinearMap δ r.toRatLinearMap E
      hexact hker hspan
  exact ⟨hrange, extendableSubmodule_eq_of_range_eq (r.comp v) r hrange,
    fun _ hWQ ↦ hrange.trans hWQ⟩

end ExactExceptionalMHS

end Hodge.MixedHodgeStructure.Hom

/-! ### 4. Under standard Lean axioms, nontrivial witnesses and sharpness counterexamples -/

namespace Hodge

section Witnesses

/-- Conjugation on `(ℂ × ℂ) × ℂ` combining `swapConj` on `ℂ × ℂ` and `latticeConjugation` of
`isBaseChange_tateLatticeMap` on `ℂ`. -/
private noncomputable def k3ModelProdConj : Conjugation ((ℂ × ℂ) × ℂ) where
  toEquiv :=
    { toFun := fun x ↦ (swapConj.toEquiv x.1,
        (latticeConjugation isBaseChange_tateLatticeMap).toEquiv x.2)
      invFun := fun x ↦ (swapConj.toEquiv x.1,
        (latticeConjugation isBaseChange_tateLatticeMap).toEquiv x.2)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp [latticeConj_tateLatticeMap]
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext <;> simp }
  involutive _ := by ext <;> simp

private theorem k3ModelProdConj_toEquiv_apply (x : (ℂ × ℂ) × ℂ) :
    k3ModelProdConj.toEquiv x =
      (swapConj.toEquiv x.1, (latticeConjugation isBaseChange_tateLatticeMap).toEquiv x.2) :=
  (rfl)

/-- Explicit `ℂ`-linear equivalence `(Fin 3 → ℂ) ≃ₗ[ℂ] (ℂ × ℂ) × ℂ`. -/
private def finThreeEquivProd : (Fin 3 → ℂ) ≃ₗ[ℂ] (ℂ × ℂ) × ℂ where
  toFun f := ((f 0, f 1), f 2)
  invFun x := ![x.1.1, x.1.2, x.2]
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨⟨a, b⟩, c⟩
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finThreeEquivProd_apply (f : Fin 3 → ℂ) :
    finThreeEquivProd f = ((f 0, f 1), f 2) :=
  (rfl)

/-- Conjugation on `Fin 3 → ℂ` swapping coordinates `0` and `1` with complex conjugation and
conjugating coordinate `2`. -/
private def finThreeK3Conj : Conjugation (Fin 3 → ℂ) where
  toEquiv :=
    { toFun := fun f ↦ ![starRingEnd ℂ (f 1), starRingEnd ℂ (f 0), starRingEnd ℂ (f 2)]
      invFun := fun f ↦ ![starRingEnd ℂ (f 1), starRingEnd ℂ (f 0), starRingEnd ℂ (f 2)]
      map_add' := fun _ _ ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by
        ext i
        fin_cases i <;> simp
      left_inv := fun _ ↦ by
        ext i
        fin_cases i <;> simp
      right_inv := fun _ ↦ by
        ext i
        fin_cases i <;> simp }
  involutive _ := by
    ext i
    fin_cases i <;> simp

private theorem finThreeK3Conj_toEquiv_apply (f : Fin 3 → ℂ) :
    finThreeK3Conj.toEquiv f = ![starRingEnd ℂ (f 1), starRingEnd ℂ (f 0), starRingEnd ℂ (f 2)] :=
  (rfl)

private theorem finThreeEquivProd_commutes_conj (f : Fin 3 → ℂ) :
    finThreeEquivProd (finThreeK3Conj.toEquiv f) =
      k3ModelProdConj.toEquiv (finThreeEquivProd f) := by
  rw [finThreeK3Conj_toEquiv_apply, finThreeEquivProd_apply, finThreeEquivProd_apply,
    k3ModelProdConj_toEquiv_apply]
  ext <;> simp [latticeConj_tateLatticeMap]

private noncomputable def tateNegOneWeightTwo :
    HodgeStructure isBaseChange_tateLatticeMap 2 where
  F p := (tate (-1)).F p
  F_antitone := (tate (-1)).F_antitone
  F_top := (tate (-1)).F_top
  opposed p := by
    simpa only [show (2 : ℤ) + 1 - p = -2 * -1 + 1 - p by ring] using (tate (-1)).opposed p

private theorem tateNegOneWeightTwo_piece (p : ℤ) :
    tateNegOneWeightTwo.piece p = if p = 1 then ⊤ else ⊥ := by
  have hpiece : tateNegOneWeightTwo.piece p = (tate (-1)).piece p := by
    rw [TauCeti.Hodge.HodgeStructureOn.piece_def, TauCeti.Hodge.HodgeStructureOn.piece_def,
      TauCeti.Hodge.HodgeStructureOn.conjF_def, TauCeti.Hodge.HodgeStructureOn.conjF_def,
      show (2 : ℤ) - p = -2 * -1 - p by ring]
    rfl
  rw [hpiece, tate_piece, neg_neg]

/-- Explicit cast-free weight-`2` K3-type pure Hodge structure on `Fin 3 → ℂ` with `h^{2,0} = 1`,
`h^{1,1} = 1`, and `h^{0,2} = 1`. -/
private noncomputable def finThreeWeightTwoK3 : HodgeStructureOn (Fin 3 → ℂ) finThreeK3Conj 2 :=
  ((swapBidegree 2 0 2 (by decide) (by decide)).prod tateNegOneWeightTwo
    k3ModelProdConj_toEquiv_apply).comap finThreeEquivProd finThreeEquivProd_commutes_conj

private theorem finThreeWeightTwoK3_def :
    finThreeWeightTwoK3 =
      ((swapBidegree 2 0 2 (by decide) (by decide)).prod tateNegOneWeightTwo
        k3ModelProdConj_toEquiv_apply).comap finThreeEquivProd finThreeEquivProd_commutes_conj :=
  (rfl)

/-- **Nontrivial weight-`2` K3-type witness**: `finThreeWeightTwoK3` on `Fin 3 → ℂ` satisfies
`HodgeStructureOn.IsK3Type · 1`. -/
private theorem isK3Type_finThreeWeightTwoK3 :
    HodgeStructureOn.IsK3Type finThreeWeightTwoK3 1 := by
  refine ⟨by decide, fun p hp0 hp1 hp2 ↦ ?_, ?_⟩
  · have hswap : (swapBidegree 2 0 2 (by decide) (by decide)).piece p = ⊥ := by
      have hp_not_mem : p ∉ (swapBidegree 2 0 2 (by decide) (by decide)).hodgeSupport := by
        rw [swapBidegree_hodgeSupport]
        simp [show p ≠ 2 by omega, show p ≠ 0 by omega]
      exact (swapBidegree 2 0 2 (by decide) (by decide)).notMem_hodgeSupport_iff.mp hp_not_mem
    have htate : tateNegOneWeightTwo.piece p = ⊥ := by
      rw [tateNegOneWeightTwo_piece, ite_eq_right_iff.mpr (fun h ↦ absurd h hp1)]
    rw [finThreeWeightTwoK3_def, TauCeti.Hodge.HodgeStructureOn.comap_piece,
      TauCeti.Hodge.HodgeStructureOn.prod_piece, hswap, htate]
    ext v
    simp
  · let hsProd :=
      (swapBidegree 2 0 2 (by decide) (by decide)).prod tateNegOneWeightTwo
        k3ModelProdConj_toEquiv_apply
    have heq : finThreeWeightTwoK3.hodgeNumber 2 = hsProd.hodgeNumber 2 := by
      simpa only [add_zero] using
        TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism.hodgeNumber_eq
          (r := 0) (e := finThreeEquivProd)
          (hs₁ := finThreeWeightTwoK3) (hs₂ := hsProd)
          ⟨by ring, finThreeEquivProd_commutes_conj, fun q ↦ by
            rintro _ ⟨v, hv, rfl⟩
            simpa [finThreeWeightTwoK3_def, hsProd] using hv⟩ 2
    rw [show (1 : ℤ) + 1 = 2 by ring, heq, TauCeti.Hodge.HodgeStructureOn.hodgeNumber_def,
      TauCeti.Hodge.HodgeStructureOn.prod_piece, swapBidegree_piece_fst, tateNegOneWeightTwo_piece,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (2 : ℤ) ≠ 1))]
    let e2 : ↥(((⊤ : Submodule ℂ ℂ).prod (⊥ : Submodule ℂ ℂ)).prod (⊥ : Submodule ℂ ℂ)) ≃ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ x.1.1.1
        invFun := fun c ↦ ⟨((c, 0), 0), ⟨⟨Submodule.mem_top, rfl⟩, rfl⟩⟩
        left_inv := fun ⟨⟨⟨c, b⟩, d⟩, ⟨⟨_, hb⟩, hd⟩⟩ ↦ by
          apply Subtype.ext
          ext <;> simp [show b = 0 from hb, show d = 0 from hd]
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e2.finrank_eq, Module.finrank_self]

/-- **Nontrivial weight-`4` K3-type witness**: Tate-twisting `finThreeWeightTwoK3` by `-1` yields a
weight-`4` pure Hodge structure on `Fin 3 → ℂ` satisfying `HodgeStructureOn.IsK3Type · 2`. -/
private theorem isK3Type_finThreeWeightFourK3 :
    HodgeStructureOn.IsK3Type (finThreeWeightTwoK3.tateTwist (-1)) 2 := by
  simpa only [show (1 : ℤ) - -1 = 2 by ring] using
    isK3Type_finThreeWeightTwoK3.tateTwist (-1)

/-- **Negative K3-type witness**: the nontrivial weight-`2` Tate structure `tate (-1)` (which has
`h^{1, 1} = 1` and `h^{2, 0} = 0`) does *not* satisfy `HodgeStructureOn.IsK3Type · 1`. -/
private theorem not_isK3Type_tate_neg_one : ¬ HodgeStructureOn.IsK3Type (tate (-1)) 1 := by
  intro hK3
  have hh2 := hK3.hodgeNumber_add_one
  rw [show (1 : ℤ) + 1 = 2 by ring, tate_hodgeNumber] at hh2
  norm_num at hh2

/-- Explicit `ℂ`-linear equivalence `(Fin 2 → ℂ) ≃ₗ[ℂ] ℂ × ℂ`. -/
private def finTwoEquivProd : (Fin 2 → ℂ) ≃ₗ[ℂ] ℂ × ℂ where
  toFun f := (f 0, f 1)
  invFun x := ![x.1, x.2]
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨a, b⟩
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finTwoEquivProd_apply (f : Fin 2 → ℂ) :
    finTwoEquivProd f = (f 0, f 1) :=
  (rfl)

/-- Factor-swapping conjugation on `Fin 2 → ℂ`. -/
private def finTwoSwapConj : Conjugation (Fin 2 → ℂ) where
  toEquiv :=
    { toFun := fun f ↦ ![starRingEnd ℂ (f 1), starRingEnd ℂ (f 0)]
      invFun := fun f ↦ ![starRingEnd ℂ (f 1), starRingEnd ℂ (f 0)]
      map_add' := fun _ _ ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by
        ext i
        fin_cases i <;> simp
      left_inv := fun _ ↦ by
        ext i
        fin_cases i <;> simp
      right_inv := fun _ ↦ by
        ext i
        fin_cases i <;> simp }
  involutive _ := by
    ext i
    fin_cases i <;> simp

private theorem finTwoSwapConj_toEquiv_apply (f : Fin 2 → ℂ) :
    finTwoSwapConj.toEquiv f = ![starRingEnd ℂ (f 1), starRingEnd ℂ (f 0)] :=
  (rfl)

private theorem finTwoEquivProd_commutes_conj (f : Fin 2 → ℂ) :
    finTwoEquivProd (finTwoSwapConj.toEquiv f) = swapConj.toEquiv (finTwoEquivProd f) := by
  rw [finTwoSwapConj_toEquiv_apply, finTwoEquivProd_apply, finTwoEquivProd_apply]
  ext <;> simp

/-- Weight-`1` abelian-type pure Hodge structure on `Fin 2 → ℂ` (`H^{1,0} ⊕ H^{0,1}`). -/
private noncomputable def finTwoWeightOneAbelian : HodgeStructureOn (Fin 2 → ℂ) finTwoSwapConj 1 :=
  levelOneWitness.comap finTwoEquivProd finTwoEquivProd_commutes_conj

private theorem finTwoWeightOneAbelian_def :
    finTwoWeightOneAbelian =
      levelOneWitness.comap finTwoEquivProd finTwoEquivProd_commutes_conj :=
  (rfl)

/-- Weight-`3` non-abelian-type pure Hodge structure on `Fin 2 → ℂ` concentrated in `H^{3,0} ⊕
H^{0,3}` (Hodge level `3 > 1`). -/
private noncomputable def finTwoWeightThreeLevelThree :
    HodgeStructureOn (Fin 2 → ℂ) finTwoSwapConj 3 :=
  (swapBidegree 3 0 3 (by decide) (by decide)).comap finTwoEquivProd finTwoEquivProd_commutes_conj

private theorem finTwoWeightThreeLevelThree_def :
    finTwoWeightThreeLevelThree =
      (swapBidegree 3 0 3 (by decide) (by decide)).comap finTwoEquivProd
        finTwoEquivProd_commutes_conj :=
  (rfl)

/-- **Positive and negative `[Nontrivial]` witnesses for `IsAbelianTypeLevel` on `Fin 2 → ℂ`**:
`finTwoWeightOneAbelian` satisfies `IsAbelianTypeLevel · 1`, whereas `finTwoWeightThreeLevelThree`
of odd weight `3 = 2 * 2 - 1` fails `IsAbelianTypeLevel · 2`. -/
private theorem isAbelianTypeLevel_finTwo_and_not_levelThree :
    Nontrivial (Fin 2 → ℂ) ∧
      HodgeStructureOn.IsAbelianTypeLevel finTwoWeightOneAbelian 1 ∧
      ¬ HodgeStructureOn.IsAbelianTypeLevel finTwoWeightThreeLevelThree 2 := by
  refine ⟨inferInstance, ⟨by decide, fun p hp1 hp0 ↦ ?_⟩, fun hbad ↦ ?_⟩
  · rw [finTwoWeightOneAbelian_def, TauCeti.Hodge.HodgeStructureOn.comap_piece]
    have hp_not_mem : p ∉ levelOneWitness.hodgeSupport := by
      rw [levelOneWitness_def, swapBidegree_hodgeSupport]
      simp [hp1, show p ≠ 0 by omega]
    rw [levelOneWitness.notMem_hodgeSupport_iff.mp hp_not_mem, Submodule.comap_bot,
      LinearEquiv.ker]
  · have hbot := hbad.piece_eq_bot_of_ne (p := 3) (by decide) (by decide)
    rw [finTwoWeightThreeLevelThree_def, TauCeti.Hodge.HodgeStructureOn.comap_piece,
      swapBidegree_piece_fst] at hbot
    have hmem : (![1, 0] : Fin 2 → ℂ) ∈
        ((⊤ : Submodule ℂ ℂ).prod (⊥ : Submodule ℂ ℂ)).comap finTwoEquivProd.toLinearMap :=
      ⟨Submodule.mem_top, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h10 : (![1, 0] : Fin 2 → ℂ) 0 = 0 := congrFun hmem 0
    exact one_ne_zero h10

/-- **Active positive witness and sharpness counterexample on `Fin 2 → ℚ` for
`PaperLib.LinearMap.range_comp_eq_range_of_range_eq_ker`**:
1. Taking `v = inl : ℚ →ₗ[ℚ] Fin 2 → ℚ`, `δ = proj₁ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ`, `r = proj₀`, and
   `E = span {(0, 1)}`, all hypotheses hold on nontrivial carriers and
   `_root_.LinearMap.range (r.comp v) = _root_.LinearMap.range r = ⊤`.
2. Replacing `r` by `id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)` keeps `range v = ker δ` and
   `E.map δ = range δ` while violating `E ≤ ker r`, and `_root_.LinearMap.range (r.comp v) ≠
   _root_.LinearMap.range r`. -/
private theorem exists_nontrivial_witness_and_sharpness_range_comp_eq_range :
    Nontrivial (Fin 2 → ℚ) ∧
      (∃ (v : ℚ →ₗ[ℚ] (Fin 2 → ℚ)) (δ r : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) (E : Submodule ℚ (Fin 2 → ℚ)),
        _root_.LinearMap.range v = _root_.LinearMap.ker δ ∧ E ≤ _root_.LinearMap.ker r ∧
          E.map δ = _root_.LinearMap.range δ ∧ _root_.LinearMap.range r ≠ ⊥ ∧
          _root_.LinearMap.range (r.comp v) = _root_.LinearMap.range r) ∧
      (∃ (v : ℚ →ₗ[ℚ] (Fin 2 → ℚ)) (δ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)
          (r : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) (E : Submodule ℚ (Fin 2 → ℚ)),
        _root_.LinearMap.range v = _root_.LinearMap.ker δ ∧ E.map δ = _root_.LinearMap.range δ ∧
          ¬ (E ≤ _root_.LinearMap.ker r) ∧
          _root_.LinearMap.range (r.comp v) ≠ _root_.LinearMap.range r) := by
  let v : ℚ →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun q ↦ ![q, 0]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  let δ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := _root_.LinearMap.proj 1
  let r₀ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := _root_.LinearMap.proj 0
  let e₁ : Fin 2 → ℚ := ![0, 1]
  let E : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {e₁}
  have hexact : _root_.LinearMap.range v = _root_.LinearMap.ker δ := by
    ext f
    simp only [_root_.LinearMap.mem_range, _root_.LinearMap.mem_ker, δ, _root_.LinearMap.proj_apply]
    refine ⟨fun ⟨q, hq⟩ ↦ by rw [← hq]; rfl, fun hf1 ↦ ⟨f 0, ?_⟩⟩
    ext i
    fin_cases i
    · rfl
    · exact hf1.symm
  have hspan : E.map δ = _root_.LinearMap.range δ := by
    refine le_antisymm _root_.LinearMap.map_le_range ?_
    rintro _ ⟨f, rfl⟩
    refine ⟨f 1 • e₁, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₁), ?_⟩
    simp [δ, e₁]
  refine ⟨inferInstance, ⟨v, δ, r₀, E, hexact, ?_, hspan, ?_, ?_⟩,
    ⟨v, δ, _root_.LinearMap.id, E, hexact, hspan, ?_, ?_⟩⟩
  · rw [Submodule.span_singleton_le_iff_mem, _root_.LinearMap.mem_ker]
    rfl
  · rw [Submodule.ne_bot_iff]
    exact ⟨1, ⟨![1, 0], rfl⟩, one_ne_zero⟩
  · exact LinearMap.range_comp_eq_range_of_range_eq_ker v δ r₀ E hexact
      (by rw [Submodule.span_singleton_le_iff_mem, _root_.LinearMap.mem_ker]; rfl) hspan
  · intro hle
    have hmem := hle (Submodule.mem_span_singleton_self e₁)
    rw [_root_.LinearMap.mem_ker, _root_.LinearMap.id_apply] at hmem
    have h01 : (0 : ℚ) = 1 := (congrFun hmem 1).symm
    exact zero_ne_one h01
  · intro heq
    have htop : e₁ ∈ _root_.LinearMap.range (_root_.LinearMap.id (R := ℚ) (M := Fin 2 → ℚ)) :=
      ⟨e₁, rfl⟩
    rw [← heq, _root_.LinearMap.id_comp, hexact, _root_.LinearMap.mem_ker] at htop
    exact one_ne_zero htop

end Witnesses

end Hodge

end PaperLib
