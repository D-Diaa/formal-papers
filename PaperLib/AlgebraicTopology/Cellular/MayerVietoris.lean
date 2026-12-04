/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Cellular.Subcomplex

/-!
# Cellular Excision and the Cellular Mayer–Vietoris Sequence for Subcomplexes

For two subcomplexes `E, F : Topology.RelCWComplex.Subcomplex C` of a relative CW complex `(C, D)`
in a Hausdorff space `X`, the complete distributive lattice structure on `Subcomplex C`
(`PaperLib.Topology.CWComplex.SubcomplexLattice`) identifies `(E ⊓ F).I n = E.I n ∩ F.I n` and
`(E ⊔ F).I n = E.I n ∪ F.I n`. Building on `PaperLib.AlgebraicTopology.Cellular.Subcomplex`,
this module establishes cellular excision and the cellular Mayer–Vietoris sequence under standard
Lean axioms:

1. **Cellular excision**: viewing `E ⊓ F` as a subcomplex of `E` and `F` as a subcomplex of
   `E ⊔ F` via `Subcomplex.ofLE`, the subspace inclusion `E ↪ E ⊔ F` is cellular from
   `(E, E ⊓ F)` to `(E ⊔ F, F)` (`PaperLib.Cellular.MayerVietoris.isCellular_subcomplexExcision`),
   bijects relative `n`-cells (`PaperLib.Cellular.MayerVietoris.subcomplexExcisionCellEquiv`),
   preserves relative cellular basis vectors
   (`PaperLib.Cellular.MayerVietoris.subcomplexExcisionChainGroupMap_cellularChainBasis`), and
   induces isomorphisms of cellular chain complexes
   (`PaperLib.Cellular.MayerVietoris.subcomplexExcisionChainIso`) and cellular homology groups
   (`PaperLib.Cellular.MayerVietoris.subcomplexExcisionHomologyIso`) over any unital ring `R`.
2. **Cellular Mayer–Vietoris sequence and witnesses**: the Mayer–Vietoris short complex
   `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisShortComplex`
   (`C_*^{\mathrm{cell}}(E ⊓ F, D; R) ⟶ C_*^{\mathrm{cell}}(E, D; R) ⊞ C_*^{\mathrm{cell}}(F, D; R)
   ⟶ C_*^{\mathrm{cell}}(E ⊔ F, D; R)`) splits in every degree via explicit `R`-linear basis
   retraction and section maps (`PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisRetraction`,
   `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisSection`,
   `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisSplitting`), is short exact
   (`PaperLib.Cellular.MayerVietoris.shortExact_subcomplexMayerVietoris`), induces the cellular
   Mayer–Vietoris long exact sequence (`PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisδ`
   and its three exactness theorems), specializes when `E ⊓ F = ⊥` to the coproduct isomorphism
   (`PaperLib.Cellular.MayerVietoris.subcomplexDisjointSupChainIso`), and is witnessed by proper
   overlapping subcomplexes on `ℤ`
   (`PaperLib.Cellular.MayerVietoris.exists_proper_overlapping_subcomplexes_int`).

## Main definitions

- `PaperLib.Cellular.MayerVietoris.subcomplexExcisionCellEquiv`,
  `PaperLib.Cellular.MayerVietoris.subcomplexExcisionChainGroupMap`,
  `PaperLib.Cellular.MayerVietoris.subcomplexExcisionChainMap`,
  `PaperLib.Cellular.MayerVietoris.subcomplexExcisionChainIso`,
  `PaperLib.Cellular.MayerVietoris.subcomplexExcisionHomologyIso`
- `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisShortComplex`,
  `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisRetraction`,
  `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisSection`,
  `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisSplitting`,
  `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisδ`,
  `PaperLib.Cellular.MayerVietoris.subcomplexDisjointSupChainIso`

## Main results

- `PaperLib.Cellular.MayerVietoris.isCellular_subcomplexExcision`,
  `PaperLib.Cellular.MayerVietoris.subcomplexExcisionChainGroupMap_cellularChainBasis`,
  `PaperLib.Cellular.MayerVietoris.isIso_subcomplexExcisionChainGroupMap`,
  `PaperLib.Cellular.MayerVietoris.isIso_subcomplexExcisionChainMap`
- `PaperLib.Cellular.MayerVietoris.shortExact_subcomplexMayerVietoris`,
  `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietoris_exact₁`,
  `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietoris_exact₂`,
  `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietoris_exact₃`,
  `PaperLib.Cellular.MayerVietoris.isIso_subcomplexMayerVietoris_desc_of_inf_eq_bot`
- `PaperLib.Cellular.MayerVietoris.exists_proper_overlapping_subcomplexes_int`

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (ISBN 0-521-79540-0).
- A. Dold, *Lectures on Algebraic Topology*, Springer-Verlag, Berlin, 1972
  (doi:10.1007/978-3-662-00756-3, ISBN 3-540-05777-3).
- R. Fritsch and R. A. Piccinini, *Cellular Structures in Topology*, Cambridge University Press,
  1990 (doi:10.1017/cbo9780511983948).
- E. H. Spanier, *Algebraic Topology*, Springer-Verlag, 1990 (orig. 1966).
-/

public section

noncomputable section

universe w v u

namespace PaperLib.Cellular.MayerVietoris

open CategoryTheory Limits Set Topology Topology.RelCWComplex TauCeti

section ExcisionAndMayerVietoris

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-! ### 1. Cellular Excision Isomorphism for Subcomplexes -/

section SubcomplexExcision

variable (E F : Subcomplex C)

private def excisionComplementEquiv (n : ℕ) :
    ↥((Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).I n)ᶜ ≃
      ↥((Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).I n)ᶜ where
  toFun i := ⟨⟨i.1.1, by simp [i.1.2]⟩, fun hF ↦ i.2 (by
    have hF' : i.1.1 ∈ F.I n := by simpa only [Subcomplex.ofLE_I, mem_preimage] using hF
    simp [hF'])⟩
  invFun j := ⟨⟨j.1.1, (by simpa only [Subcomplex.sup_I, mem_union] using j.1.2 :
      j.1.1 ∈ E.I n ∨ j.1.1 ∈ F.I n).resolve_right fun hF ↦
      j.2 (by simpa only [Subcomplex.ofLE_I, mem_preimage] using hF)⟩, fun hEF ↦ by
    have hEF' : j.1.1 ∈ E.I n ∧ j.1.1 ∈ F.I n := by
      simpa only [Subcomplex.ofLE_I, mem_preimage, Subcomplex.inf_I, mem_inter_iff] using hEF
    exact j.2 (by simpa only [Subcomplex.ofLE_I, mem_preimage] using hEF'.2)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Canonical bijection between the relative `n`-cells of `(E, E ⊓ F)` and `(E ⊔ F, F)`,
identifying both with `E.I n \ F.I n`. -/
def subcomplexExcisionCellEquiv (n : ℕ) :
    @cell X _ (E : Set X) _ (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex n ≃
      @cell X _ ((E ⊔ F : Subcomplex C) : Set X) _
        (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex n :=
  ((Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplexCellEquiv n).trans <|
    (excisionComplementEquiv C E F n).trans
      ((Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplexCellEquiv n).symm

/-- `PaperLib.Cellular.MayerVietoris.subcomplexExcisionCellEquiv` preserves the ambient cell index
in `C`. -/
lemma coe_subcomplexExcisionCellEquiv_apply (n : ℕ)
    (i : @cell X _ (E : Set X) _ (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex n) :
    (((Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplexCellEquiv n
      (subcomplexExcisionCellEquiv C E F n i)).1 : cell ((E ⊔ F : Subcomplex C) : Set X) n).1 =
    (((Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplexCellEquiv n i).1 :
      cell (E : Set X) n).1 := by
  rw [subcomplexExcisionCellEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- `(PaperLib.Cellular.MayerVietoris.subcomplexExcisionCellEquiv C E F n).symm` preserves the
ambient cell index in `C`. -/
lemma coe_subcomplexExcisionCellEquiv_symm_apply (n : ℕ)
    (j : @cell X _ ((E ⊔ F : Subcomplex C) : Set X) _
      (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex n) :
    (((Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplexCellEquiv n
      ((subcomplexExcisionCellEquiv C E F n).symm j)).1 : cell (E : Set X) n).1 =
    (((Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplexCellEquiv n j).1 :
      cell ((E ⊔ F : Subcomplex C) : Set X) n).1 := by
  rw [subcomplexExcisionCellEquiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]; rfl

private lemma map_subcomplexExcisionCellEquiv (n : ℕ)
    (i : @cell X _ (E : Set X) _ (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex n)
    (y : Fin n → ℝ) :
    @map X _ ((E ⊔ F : Subcomplex C) : Set X) _
        (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex n
        (subcomplexExcisionCellEquiv C E F n i) y =
      @map X _ (E : Set X) _ (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex n i y := by
  rw [(Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).map_relCWComplex,
    (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).map_relCWComplex]
  change map (C := C) n (((Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplexCellEquiv n
      (subcomplexExcisionCellEquiv C E F n i)).1 : cell ((E ⊔ F : Subcomplex C) : Set X) n).1 y =
    map (C := C) n (((Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplexCellEquiv n i).1 :
      cell (E : Set X) n).1 y
  rw [coe_subcomplexExcisionCellEquiv_apply]

/-- Viewing `E ⊓ F` as a subcomplex of `E` and `F` as a subcomplex of `E ⊔ F`, the inclusion
`E ↪ E ⊔ F` is cellular from `(E, E ⊓ F)` to `(E ⊔ F, F)`. -/
theorem isCellular_subcomplexExcision :
    @IsCellular X X _ _ _ _ _ _ (E : Set X) (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex
      ((E ⊔ F : Subcomplex C) : Set X) (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex
      (subcomplexHomOfLE (le_sup_left : E ≤ E ⊔ F)) := by
  refine @isCellular_of_map_eq X X _ _ _ _ _ _ (E : Set X)
    (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex
    ((E ⊔ F : Subcomplex C) : Set X) (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex
    (subcomplexHomOfLE (le_sup_left : E ≤ E ⊔ F))
    (fun x hx ↦ ?_) fun n i ↦ ⟨subcomplexExcisionCellEquiv C E F n i, fun y _ _ ↦ ?_⟩
  · rw [Subcomplex.coe_ofLE, Subcomplex.coe_inf] at hx
    rw [coe_subcomplexHomOfLE_apply, Subcomplex.coe_ofLE]; exact hx.2
  · rw [coe_subcomplexHomOfLE_apply]; exact (map_subcomplexExcisionCellEquiv C E F n i y).symm

section RingExcision

variable (R : Type w) [Ring R]

/-- Degree-`n` cellular excision map
`C_n^{\mathrm{cell}}(E, E ⊓ F; R) ⟶ C_n^{\mathrm{cell}}(E ⊔ F, F; R)`. -/
def subcomplexExcisionChainGroupMap (n : ℕ) :
    @cellularChainGroup X _ _ _ (E : Set X) (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex
      (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R) n ⟶
    @cellularChainGroup X _ _ _ ((E ⊔ F : Subcomplex C) : Set X)
      (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex
      (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R) n :=
  @cellularChainGroupMap X X _ _ _ _ _ _ (E : Set X)
    (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex
    ((E ⊔ F : Subcomplex C) : Set X) (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex
    (subcomplexHomOfLE (le_sup_left : E ≤ E ⊔ F)) (isCellular_subcomplexExcision C E F)
    (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R) n

/-- Definitional unfolding of `PaperLib.Cellular.MayerVietoris.subcomplexExcisionChainGroupMap`. -/
lemma subcomplexExcisionChainGroupMap_def (n : ℕ) :
    subcomplexExcisionChainGroupMap C E F R n =
      @cellularChainGroupMap X X _ _ _ _ _ _ (E : Set X)
        (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex
        ((E ⊔ F : Subcomplex C) : Set X) (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex
        (subcomplexHomOfLE (le_sup_left : E ≤ E ⊔ F)) (isCellular_subcomplexExcision C E F)
        (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R) n := by rw [subcomplexExcisionChainGroupMap]

/-- Cellular excision chain map
`C_*^{\mathrm{cell}}(E, E ⊓ F; R) ⟶ C_*^{\mathrm{cell}}(E ⊔ F, F; R)`. -/
def subcomplexExcisionChainMap :
    @cellularChainComplex X _ _ _ (E : Set X)
      (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex
      (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R) ⟶
    @cellularChainComplex X _ _ _ ((E ⊔ F : Subcomplex C) : Set X)
      (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex
      (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R) :=
  @cellularChainComplexMap X X _ _ _ _ _ _ (E : Set X)
    (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex
    ((E ⊔ F : Subcomplex C) : Set X) (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex
    (subcomplexHomOfLE (le_sup_left : E ≤ E ⊔ F)) (isCellular_subcomplexExcision C E F)
    (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R)

/-- Definitional unfolding of `PaperLib.Cellular.MayerVietoris.subcomplexExcisionChainMap`. -/
lemma subcomplexExcisionChainMap_def :
    subcomplexExcisionChainMap C E F R =
      @cellularChainComplexMap X X _ _ _ _ _ _ (E : Set X)
        (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex
        ((E ⊔ F : Subcomplex C) : Set X) (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex
        (subcomplexHomOfLE (le_sup_left : E ≤ E ⊔ F)) (isCellular_subcomplexExcision C E F)
        (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R) := by rw [subcomplexExcisionChainMap]

/-- The cellular excision map carries each relative cellular basis vector of `(E, E ⊓ F)` to the
corresponding relative cellular basis vector of `(E ⊔ F, F)`. -/
theorem subcomplexExcisionChainGroupMap_cellularChainBasis (n : ℕ)
    (i : @cell X _ (E : Set X) _ (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex n) :
    subcomplexExcisionChainGroupMap C E F R n
      (@cellularChainBasis X _ _ _ (E : Set X)
        (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex R _ n i) =
    @cellularChainBasis X _ _ _ ((E ⊔ F : Subcomplex C) : Set X)
      (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex R _ n
      (subcomplexExcisionCellEquiv C E F n i) := by
  rw [subcomplexExcisionChainGroupMap_def]
  refine @cellularChainGroupMap_cellularChainBasis X X _ _ _ _ _ _ (E : Set X)
    (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex
    ((E ⊔ F : Subcomplex C) : Set X) (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex
    (subcomplexHomOfLE (le_sup_left : E ≤ E ⊔ F)) (isCellular_subcomplexExcision C E F)
    R _ n i (subcomplexExcisionCellEquiv C E F n i) fun y _ _ ↦ ?_
  rw [coe_subcomplexHomOfLE_apply]; exact (map_subcomplexExcisionCellEquiv C E F n i y).symm

/-- The degree-`n` cellular excision map is an isomorphism of `R`-modules. -/
theorem isIso_subcomplexExcisionChainGroupMap (n : ℕ) :
    IsIso (subcomplexExcisionChainGroupMap C E F R n) := by
  let b₁ := @cellularChainBasis X _ _ _ (E : Set X)
    (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex R _ n
  let b₂ := @cellularChainBasis X _ _ _ ((E ⊔ F : Subcomplex C) : Set X)
    (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex R _ n
  let eqv := (b₁.repr.trans (Finsupp.domLCongr (subcomplexExcisionCellEquiv C E F n))).trans
    b₂.repr.symm
  have hhom : subcomplexExcisionChainGroupMap C E F R n = eqv.toModuleIso.hom :=
    ModuleCat.hom_ext <| b₁.ext fun i ↦ by
      change subcomplexExcisionChainGroupMap C E F R n (b₁ i) = eqv (b₁ i)
      rw [subcomplexExcisionChainGroupMap_cellularChainBasis]
      dsimp only [eqv, LinearEquiv.trans_apply]
      rw [Module.Basis.repr_self, Finsupp.domLCongr_single, Module.Basis.repr_symm_apply,
        Finsupp.linearCombination_single, one_smul]
  rw [hhom]; infer_instance

/-- Typeclass instance witnessing invertibility of `subcomplexExcisionChainGroupMap`. -/
instance instIsIsoSubcomplexExcisionChainGroupMap (n : ℕ) :
    IsIso (subcomplexExcisionChainGroupMap C E F R n) :=
  isIso_subcomplexExcisionChainGroupMap C E F R n

/-- **Cellular Excision Theorem (chain-map form)**: `subcomplexExcisionChainMap` is an isomorphism
of cellular chain complexes. -/
theorem isIso_subcomplexExcisionChainMap : IsIso (subcomplexExcisionChainMap C E F R) := by
  have (n : ℕ) : IsIso ((subcomplexExcisionChainMap C E F R).f n) := by
    rw [subcomplexExcisionChainMap_def, @cellularChainComplexMap_f X X _ _ _ _ _ _
      (E : Set X) (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex
      ((E ⊔ F : Subcomplex C) : Set X) (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex]
    exact inferInstanceAs
      (IsIso (eqToHom _ ≫ subcomplexExcisionChainGroupMap C E F R n ≫ eqToHom _))
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Typeclass instance witnessing invertibility of `subcomplexExcisionChainMap`. -/
instance instIsIsoSubcomplexExcisionChainMap : IsIso (subcomplexExcisionChainMap C E F R) :=
  isIso_subcomplexExcisionChainMap C E F R

/-- **Cellular Excision Isomorphism**: `C_*^{\mathrm{cell}}(E, E ⊓ F; R) ≅
C_*^{\mathrm{cell}}(E ⊔ F, F; R)`. -/
def subcomplexExcisionChainIso :
    @cellularChainComplex X _ _ _ (E : Set X)
      (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex
      (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R) ≅
    @cellularChainComplex X _ _ _ ((E ⊔ F : Subcomplex C) : Set X)
      (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex
      (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R) :=
  asIso (subcomplexExcisionChainMap C E F R)

/-- The forward morphism of `PaperLib.Cellular.MayerVietoris.subcomplexExcisionChainIso` is
`PaperLib.Cellular.MayerVietoris.subcomplexExcisionChainMap`. -/
@[simp, grind =]
lemma subcomplexExcisionChainIso_hom : (subcomplexExcisionChainIso C E F R).hom =
    subcomplexExcisionChainMap C E F R := by rw [subcomplexExcisionChainIso, asIso_hom]

/-- **Cellular Excision in Homology**: `H_n^{\mathrm{cell}}(E, E ⊓ F; R) ≅
H_n^{\mathrm{cell}}(E ⊔ F, F; R)`. -/
def subcomplexExcisionHomologyIso (n : ℕ) :
    (@cellularChainComplex X _ _ _ (E : Set X)
      (Subcomplex.ofLE (inf_le_left : E ⊓ F ≤ E)).relCWComplex
      (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R)).homology n ≅
    (@cellularChainComplex X _ _ _ ((E ⊔ F : Subcomplex C) : Set X)
      (Subcomplex.ofLE (le_sup_right : F ≤ E ⊔ F)).relCWComplex
      (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R)).homology n :=
  HomologicalComplex.homologyMapIso (subcomplexExcisionChainIso C E F R) n

/-- The forward morphism of `PaperLib.Cellular.MayerVietoris.subcomplexExcisionHomologyIso` is the
induced homology map of `PaperLib.Cellular.MayerVietoris.subcomplexExcisionChainMap`. -/
@[simp, grind =]
lemma subcomplexExcisionHomologyIso_hom (n : ℕ) :
    (subcomplexExcisionHomologyIso C E F R n).hom =
      HomologicalComplex.homologyMap (subcomplexExcisionChainMap C E F R) n := by
  rw [subcomplexExcisionHomologyIso, HomologicalComplex.homologyMapIso_hom,
    subcomplexExcisionChainIso_hom]

end RingExcision

end SubcomplexExcision

/-! ### 2. Cellular Mayer–Vietoris Sequence -/

section MayerVietoris

variable (E F : Subcomplex C)

section AbelianMayerVietoris

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The signed Mayer–Vietoris inclusion `(ι₁, -ι₂)` and sum `j₁ + j₂` compose to zero. -/
@[reassoc]
lemma subcomplexMayerVietoris_comp_eq_zero :
    biprod.lift (subcomplexHomOfLEChainMap C (inf_le_left : E ⊓ F ≤ E) R)
        (-subcomplexHomOfLEChainMap C (inf_le_right : E ⊓ F ≤ F) R) ≫
      biprod.desc (subcomplexHomOfLEChainMap C (le_sup_left : E ≤ E ⊔ F) R)
        (subcomplexHomOfLEChainMap C (le_sup_right : F ≤ E ⊔ F) R) = 0 := by
  rw [biprod.lift_desc, Preadditive.neg_comp, subcomplexHomOfLEChainMap_trans,
    subcomplexHomOfLEChainMap_trans, add_neg_cancel]

/-- The cellular Mayer–Vietoris short complex of cellular chain complexes for `E, F`. -/
@[expose, simps]
def subcomplexMayerVietorisShortComplex : ShortComplex (ChainComplex A ℕ) :=
  ShortComplex.mk (biprod.lift (subcomplexHomOfLEChainMap C (inf_le_left : E ⊓ F ≤ E) R)
      (-subcomplexHomOfLEChainMap C (inf_le_right : E ⊓ F ≤ F) R))
    (biprod.desc (subcomplexHomOfLEChainMap C (le_sup_left : E ≤ E ⊔ F) R)
      (subcomplexHomOfLEChainMap C (le_sup_right : F ≤ E ⊔ F) R))
    (subcomplexMayerVietoris_comp_eq_zero C E F R)

/-- Definitional unfolding of
`PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisShortComplex`. -/
lemma subcomplexMayerVietorisShortComplex_def : subcomplexMayerVietorisShortComplex C E F R =
    ShortComplex.mk (biprod.lift (subcomplexHomOfLEChainMap C (inf_le_left : E ⊓ F ≤ E) R)
        (-subcomplexHomOfLEChainMap C (inf_le_right : E ⊓ F ≤ F) R))
      (biprod.desc (subcomplexHomOfLEChainMap C (le_sup_left : E ≤ E ⊔ F) R)
        (subcomplexHomOfLEChainMap C (le_sup_right : F ≤ E ⊔ F) R))
      (subcomplexMayerVietoris_comp_eq_zero C E F R) := rfl

end AbelianMayerVietoris

section RingMayerVietoris

variable (R : Type w) [Ring R]

private abbrev mvChainBasisX (S : Subcomplex C) (n : ℕ) :
    Module.Basis (cell (S : Set X) n) R
      ((cellularChainComplex (S : Set X) (ModuleCat.of R R)).X n : ModuleCat.{w} R) :=
  (cellularChainBasis (S : Set X) R n).map
    (eqToIso (cellularChainComplex_X (S : Set X) (ModuleCat.of R R) n)).symm.toLinearEquiv

private lemma homOfLEChainMap_f_basis {G H : Subcomplex C} (h : G ≤ H) (n : ℕ)
    (c : cell (G : Set X) n) :
    ((subcomplexHomOfLEChainMap C h (ModuleCat.of R R)).f n).hom (mvChainBasisX C R G n c) =
      mvChainBasisX C R H n ⟨c.1, Subcomplex.le_iff_I_subset.1 h n c.2⟩ := by
  rw [subcomplexHomOfLEChainMap_f, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply]
  change (eqToHom (cellularChainComplex_X (H : Set X) (ModuleCat.of R R) n).symm).hom
    ((subcomplexHomOfLEChainGroupMap C h (ModuleCat.of R R) n).hom
      (((eqToHom (cellularChainComplex_X (G : Set X) (ModuleCat.of R R) n).symm) ≫
        (eqToHom (cellularChainComplex_X (G : Set X) (ModuleCat.of R R) n))).hom
        (cellularChainBasis (G : Set X) R n c))) = _
  rw [eqToHom_trans, eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply,
    subcomplexHomOfLEChainGroupMap_cellularChainBasis]; rfl

private lemma mem_inf_I_of_mem {n : ℕ} (c : cell (E : Set X) n) (hcF : c.1 ∈ F.I n) :
    c.1 ∈ (E ⊓ F).I n := by rw [Subcomplex.inf_I]; exact ⟨c.2, hcF⟩

private lemma mem_left_I_of_notMem {n : ℕ} (c : cell ((E ⊔ F : Subcomplex C) : Set X) n)
    (hcF : c.1 ∉ F.I n) : c.1 ∈ E.I n :=
  (by simpa only [Subcomplex.sup_I, mem_union] using c.2 : c.1 ∈ E.I n ∨ c.1 ∈ F.I n).resolve_right
    hcF

private def mvLeftProjX (n : ℕ) :
    ((cellularChainComplex (E : Set X) (ModuleCat.of R R)).X n : ModuleCat.{w} R) →ₗ[R]
      ((cellularChainComplex ((E ⊓ F : Subcomplex C) : Set X)
        (ModuleCat.of R R)).X n : ModuleCat.{w} R) :=
  let _ := Classical.propDecidable
  (mvChainBasisX C R E n).constr ℕ fun c ↦
    if hcF : c.1 ∈ F.I n then
      mvChainBasisX C R (E ⊓ F) n ⟨c.1, mem_inf_I_of_mem C E F c hcF⟩
    else 0

private lemma mvLeftProjX_of_mem {n : ℕ} (c : cell (E : Set X) n) (hcF : c.1 ∈ F.I n) :
    mvLeftProjX C E F R n (mvChainBasisX C R E n c) =
      mvChainBasisX C R (E ⊓ F) n ⟨c.1, mem_inf_I_of_mem C E F c hcF⟩ := by
  rw [mvLeftProjX, Module.Basis.constr_basis]; split_ifs; rfl

private lemma mvLeftProjX_of_notMem {n : ℕ} (c : cell (E : Set X) n) (hcF : c.1 ∉ F.I n) :
    mvLeftProjX C E F R n (mvChainBasisX C R E n c) = 0 := by
  rw [mvLeftProjX, Module.Basis.constr_basis]; split_ifs; rfl

/-- Explicit `R`-linear Mayer–Vietoris retraction in degree `n` sending `(e_c^E, 0) ↦ e_c^{E ⊓ F}`
when `c ∈ F.I n` and `0` otherwise, and `(0, e_c^F) ↦ 0`. -/
def subcomplexMayerVietorisRetraction (n : ℕ) :
    (((cellularChainComplex (E : Set X) (ModuleCat.of R R)) ⊞
        (cellularChainComplex (F : Set X) (ModuleCat.of R R))).X n : ModuleCat.{w} R) →ₗ[R]
      ((cellularChainComplex ((E ⊓ F : Subcomplex C) : Set X)
        (ModuleCat.of R R)).X n : ModuleCat.{w} R) :=
  (mvLeftProjX C E F R n).comp
    ((biprod.fst : (cellularChainComplex (E : Set X) (ModuleCat.of R R)) ⊞
      (cellularChainComplex (F : Set X) (ModuleCat.of R R)) ⟶ _).f n).hom

/-- Explicit `R`-linear Mayer–Vietoris section in degree `n` sending `e_c^{E ⊔ F}` to `(0, e_c^F)`
when `c ∈ F.I n` and to `(e_c^E, 0)` when `c ∉ F.I n`. -/
def subcomplexMayerVietorisSection (n : ℕ) :
    ((cellularChainComplex ((E ⊔ F : Subcomplex C) : Set X)
        (ModuleCat.of R R)).X n : ModuleCat.{w} R) →ₗ[R]
      (((cellularChainComplex (E : Set X) (ModuleCat.of R R)) ⊞
        (cellularChainComplex (F : Set X) (ModuleCat.of R R))).X n : ModuleCat.{w} R) :=
  let _ := Classical.propDecidable
  (mvChainBasisX C R (E ⊔ F) n).constr ℕ fun c ↦
    if hcF : c.1 ∈ F.I n then
      ((biprod.inr : cellularChainComplex (F : Set X) (ModuleCat.of R R) ⟶ _).f n).hom
        (mvChainBasisX C R F n ⟨c.1, hcF⟩)
    else
      ((biprod.inl : cellularChainComplex (E : Set X) (ModuleCat.of R R) ⟶ _).f n).hom
        (mvChainBasisX C R E n ⟨c.1, mem_left_I_of_notMem C E F c hcF⟩)

private lemma mvSection_of_mem {n : ℕ} (c : cell ((E ⊔ F : Subcomplex C) : Set X) n)
    (hcF : c.1 ∈ F.I n) :
    subcomplexMayerVietorisSection C E F R n (mvChainBasisX C R (E ⊔ F) n c) =
      ((biprod.inr : cellularChainComplex (F : Set X) (ModuleCat.of R R) ⟶ _).f n).hom
        (mvChainBasisX C R F n ⟨c.1, hcF⟩) := by
  rw [subcomplexMayerVietorisSection, Module.Basis.constr_basis]; split_ifs; rfl

private lemma mvSection_of_notMem {n : ℕ} (c : cell ((E ⊔ F : Subcomplex C) : Set X) n)
    (hcF : c.1 ∉ F.I n) :
    subcomplexMayerVietorisSection C E F R n (mvChainBasisX C R (E ⊔ F) n c) =
      ((biprod.inl : cellularChainComplex (E : Set X) (ModuleCat.of R R) ⟶ _).f n).hom
        (mvChainBasisX C R E n ⟨c.1, mem_left_I_of_notMem C E F c hcF⟩) := by
  rw [subcomplexMayerVietorisSection, Module.Basis.constr_basis]; split_ifs; rfl

/-- On a basis cell `c` belonging to `F`, `subcomplexMayerVietorisSection` maps `e_c^{E ⊔ F}` into
the right summand as `e_c^F`. -/
lemma subcomplexMayerVietorisSection_basis_of_mem {n : ℕ}
    (c : cell ((E ⊔ F : Subcomplex C) : Set X) n) (hcF : c.1 ∈ F.I n) :
    subcomplexMayerVietorisSection C E F R n
      ((eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) n).symm).hom
        (cellularChainBasis ((E ⊔ F : Subcomplex C) : Set X) R n c)) =
    ((biprod.inr : cellularChainComplex (F : Set X) (ModuleCat.of R R) ⟶ _).f n).hom
      ((eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) n).symm).hom
        (cellularChainBasis (F : Set X) R n ⟨c.1, hcF⟩)) := mvSection_of_mem C E F R c hcF

/-- On a basis cell `c` not belonging to `F`, `subcomplexMayerVietorisSection` maps `e_c^{E ⊔ F}`
into the left summand as `e_c^E`. -/
lemma subcomplexMayerVietorisSection_basis_of_notMem {n : ℕ}
    (c : cell ((E ⊔ F : Subcomplex C) : Set X) n) (hcF : c.1 ∉ F.I n) :
    subcomplexMayerVietorisSection C E F R n
      ((eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) n).symm).hom
        (cellularChainBasis ((E ⊔ F : Subcomplex C) : Set X) R n c)) =
    ((biprod.inl : cellularChainComplex (E : Set X) (ModuleCat.of R R) ⟶ _).f n).hom
      ((eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) n).symm).hom
        (cellularChainBasis (E : Set X) R n
          ⟨c.1, (Subcomplex.sup_I E F n ▸ c.2 : c.1 ∈ E.I n ∪ F.I n).resolve_right hcF⟩)) :=
  mvSection_of_notMem C E F R c hcF

private lemma biprod_app_eq {K L : ChainComplex (ModuleCat.{w} R) ℕ} (n : ℕ) :
    (∀ x, ((biprod.fst : K ⊞ L ⟶ K).f n).hom (((biprod.inl : K ⟶ K ⊞ L).f n).hom x) = x) ∧
    (∀ y, ((biprod.fst : K ⊞ L ⟶ K).f n).hom (((biprod.inr : L ⟶ K ⊞ L).f n).hom y) = 0) ∧
    (∀ x, ((biprod.snd : K ⊞ L ⟶ L).f n).hom (((biprod.inl : K ⟶ K ⊞ L).f n).hom x) = 0) ∧
    (∀ y, ((biprod.snd : K ⊞ L ⟶ L).f n).hom (((biprod.inr : L ⟶ K ⊞ L).f n).hom y) = y) := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · exact congrArg (fun k ↦ k.hom x) (HomologicalComplex.biprod_inl_fst_f K L n)
  · exact congrArg (fun k ↦ k.hom y) (HomologicalComplex.biprod_inr_fst_f K L n)
  · exact congrArg (fun k ↦ k.hom x) (HomologicalComplex.biprod_inl_snd_f K L n)
  · exact congrArg (fun k ↦ k.hom y) (HomologicalComplex.biprod_inr_snd_f K L n)

private lemma mvRetraction_inl {n : ℕ} (c : cell (E : Set X) n) :
    subcomplexMayerVietorisRetraction C E F R n
      (((biprod.inl : cellularChainComplex (E : Set X) (ModuleCat.of R R) ⟶ _).f n).hom
        (mvChainBasisX C R E n c)) =
      mvLeftProjX C E F R n (mvChainBasisX C R E n c) := by
  rw [subcomplexMayerVietorisRetraction, LinearMap.comp_apply, (biprod_app_eq (R := R) n).1]

/-- On a left-summand basis cell `c ∈ F.I n`, `subcomplexMayerVietorisRetraction` returns
`e_c^{E ⊓ F}`. -/
lemma subcomplexMayerVietorisRetraction_inl_of_mem {n : ℕ} (c : cell (E : Set X) n)
    (hcF : c.1 ∈ F.I n) :
    subcomplexMayerVietorisRetraction C E F R n
      (((biprod.inl : cellularChainComplex (E : Set X) (ModuleCat.of R R) ⟶ _).f n).hom
        ((eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) n).symm).hom
          (cellularChainBasis (E : Set X) R n c))) =
    (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) n).symm).hom
      (cellularChainBasis ((E ⊓ F : Subcomplex C) : Set X) R n
        ⟨c.1, (Subcomplex.inf_I E F n).symm ▸ ⟨c.2, hcF⟩⟩) :=
  (mvRetraction_inl C E F R c).trans (mvLeftProjX_of_mem C E F R c hcF)

/-- On a left-summand basis cell `c ∉ F.I n`, `subcomplexMayerVietorisRetraction` vanishes. -/
lemma subcomplexMayerVietorisRetraction_inl_of_notMem {n : ℕ} (c : cell (E : Set X) n)
    (hcF : c.1 ∉ F.I n) :
    subcomplexMayerVietorisRetraction C E F R n
      (((biprod.inl : cellularChainComplex (E : Set X) (ModuleCat.of R R) ⟶ _).f n).hom
        ((eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) n).symm).hom
          (cellularChainBasis (E : Set X) R n c))) = 0 :=
  (mvRetraction_inl C E F R c).trans (mvLeftProjX_of_notMem C E F R c hcF)

/-- `subcomplexMayerVietorisRetraction` vanishes on the entire right summand `C_n(F, D; R)`. -/
lemma subcomplexMayerVietorisRetraction_inr {n : ℕ}
    (x : ((cellularChainComplex (F : Set X) (ModuleCat.of R R)).X n : ModuleCat.{w} R)) :
    subcomplexMayerVietorisRetraction C E F R n
      (((biprod.inr : cellularChainComplex (F : Set X) (ModuleCat.of R R) ⟶ _).f n).hom x) = 0 := by
  rw [subcomplexMayerVietorisRetraction, LinearMap.comp_apply, (biprod_app_eq (R := R) n).2.1,
    map_zero]

private lemma mvSplitting_id (n : ℕ) :
    ((biprod.fst : cellularChainComplex (E : Set X) (ModuleCat.of R R) ⊞
        cellularChainComplex (F : Set X) (ModuleCat.of R R) ⟶ _).f n ≫
      ModuleCat.ofHom (mvLeftProjX C E F R n)) ≫
      (biprod.lift (subcomplexHomOfLEChainMap C (inf_le_left : E ⊓ F ≤ E) (ModuleCat.of R R))
        (-subcomplexHomOfLEChainMap C (inf_le_right : E ⊓ F ≤ F) (ModuleCat.of R R))).f n +
    (biprod.desc (subcomplexHomOfLEChainMap C (le_sup_left : E ≤ E ⊔ F) (ModuleCat.of R R))
        (subcomplexHomOfLEChainMap C (le_sup_right : F ≤ E ⊔ F) (ModuleCat.of R R))).f n ≫
      ModuleCat.ofHom (subcomplexMayerVietorisSection C E F R n) = 𝟙 _ := by
  obtain ⟨h11, h21, h12, h22⟩ := biprod_app_eq (R := R)
    (K := cellularChainComplex (E : Set X) (ModuleCat.of R R))
    (L := cellularChainComplex (F : Set X) (ModuleCat.of R R)) n
  refine HomologicalComplex.biprodX_ext_from ?_ ?_
  · -- Step 1: Verify the splitting identity on the left summand `C_n(E, D; R)`.
    rw [Preadditive.comp_add, Category.comp_id, Category.assoc,
      HomologicalComplex.biprod_inl_fst_f_assoc, HomologicalComplex.biprod_inl_desc_f_assoc]
    refine HomologicalComplex.biprodX_ext_to ?_ ?_
    · rw [Preadditive.add_comp, Category.assoc, HomologicalComplex.biprod_lift_fst_f,
        HomologicalComplex.biprod_inl_fst_f]
      refine ModuleCat.hom_ext <| (mvChainBasisX C R E n).ext fun c ↦ ?_
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_ofHom,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, homOfLEChainMap_f_basis]
      by_cases hcF : c.1 ∈ F.I n
      · rw [mvLeftProjX_of_mem C E F R c hcF, homOfLEChainMap_f_basis,
          mvSection_of_mem C E F R _ hcF, h21, add_zero]
        exact congrArg _ (Subtype.ext rfl)
      · rw [mvLeftProjX_of_notMem C E F R c hcF, map_zero, zero_add,
          mvSection_of_notMem C E F R _ hcF, h11]
        exact congrArg _ (Subtype.ext rfl)
    · rw [Preadditive.add_comp, Category.assoc, HomologicalComplex.biprod_lift_snd_f,
        HomologicalComplex.neg_f_apply, HomologicalComplex.biprod_inl_snd_f]
      refine ModuleCat.hom_ext <| (mvChainBasisX C R E n).ext fun c ↦ ?_
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_neg, ModuleCat.hom_zero,
        ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
        LinearMap.zero_apply, homOfLEChainMap_f_basis]
      by_cases hcF : c.1 ∈ F.I n
      · rw [mvLeftProjX_of_mem C E F R c hcF, homOfLEChainMap_f_basis,
          mvSection_of_mem C E F R _ hcF, h22, neg_add_eq_zero]
      · rw [mvLeftProjX_of_notMem C E F R c hcF, map_zero, neg_zero, zero_add,
          mvSection_of_notMem C E F R _ hcF, h12]
  · -- Step 2: Verify the splitting identity on the right summand `C_n(F, D; R)`.
    rw [Preadditive.comp_add, Category.comp_id, Category.assoc,
      HomologicalComplex.biprod_inr_fst_f_assoc, zero_comp, zero_add,
      HomologicalComplex.biprod_inr_desc_f_assoc]
    refine ModuleCat.hom_ext <| (mvChainBasisX C R F n).ext fun c ↦ ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, homOfLEChainMap_f_basis,
      mvSection_of_mem C E F R _ c.2]
    exact congrArg _ (congrArg _ (Subtype.ext rfl))

private lemma mvRetraction_ofHom (n : ℕ) :
    ModuleCat.ofHom (subcomplexMayerVietorisRetraction C E F R n) =
      (biprod.fst : cellularChainComplex (E : Set X) (ModuleCat.of R R) ⊞
        cellularChainComplex (F : Set X) (ModuleCat.of R R) ⟶ _).f n ≫
        ModuleCat.ofHom (mvLeftProjX C E F R n) := by
  rw [subcomplexMayerVietorisRetraction, ModuleCat.ofHom_comp, ModuleCat.ofHom_hom]

/-- Explicit degreewise splitting of the cellular Mayer–Vietoris short complex in degree `n`. -/
def subcomplexMayerVietorisSplitting (n : ℕ) :
    ((subcomplexMayerVietorisShortComplex C E F (ModuleCat.of R R)).map
      (HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.down ℕ) n)).Splitting where
  r := ModuleCat.ofHom (subcomplexMayerVietorisRetraction C E F R n)
  s := ModuleCat.ofHom (subcomplexMayerVietorisSection C E F R n)
  f_r := by
    change (biprod.lift (subcomplexHomOfLEChainMap C (inf_le_left : E ⊓ F ≤ E) (ModuleCat.of R R))
        (-subcomplexHomOfLEChainMap C (inf_le_right : E ⊓ F ≤ F) (ModuleCat.of R R))).f n ≫
      ModuleCat.ofHom (subcomplexMayerVietorisRetraction C E F R n) = 𝟙 _
    rw [mvRetraction_ofHom, HomologicalComplex.biprod_lift_fst_f_assoc]
    refine ModuleCat.hom_ext <| (mvChainBasisX C R (E ⊓ F) n).ext fun c ↦ ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.id_apply, homOfLEChainMap_f_basis,
      mvLeftProjX_of_mem C E F R _ (Subcomplex.le_iff_I_subset.1 (inf_le_right : E ⊓ F ≤ F) n c.2)]
    exact congrArg (mvChainBasisX C R (E ⊓ F) n) (Subtype.ext rfl)
  s_g := by
    change ModuleCat.ofHom (subcomplexMayerVietorisSection C E F R n) ≫
      (biprod.desc (subcomplexHomOfLEChainMap C (le_sup_left : E ≤ E ⊔ F) (ModuleCat.of R R))
        (subcomplexHomOfLEChainMap C (le_sup_right : F ≤ E ⊔ F) (ModuleCat.of R R))).f n = 𝟙 _
    refine ModuleCat.hom_ext <| (mvChainBasisX C R (E ⊔ F) n).ext fun c ↦ ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.id_apply]
    by_cases hcF : c.1 ∈ F.I n
    · rw [mvSection_of_mem C E F R c hcF, ← ConcreteCategory.comp_apply,
        HomologicalComplex.biprod_inr_desc_f, homOfLEChainMap_f_basis]
      exact congrArg _ (Subtype.ext rfl)
    · rw [mvSection_of_notMem C E F R c hcF, ← ConcreteCategory.comp_apply,
        HomologicalComplex.biprod_inl_desc_f, homOfLEChainMap_f_basis]
      exact congrArg _ (Subtype.ext rfl)
  id := by
    change ModuleCat.ofHom (subcomplexMayerVietorisRetraction C E F R n) ≫
        (biprod.lift (subcomplexHomOfLEChainMap C (inf_le_left : E ⊓ F ≤ E) (ModuleCat.of R R))
          (-subcomplexHomOfLEChainMap C (inf_le_right : E ⊓ F ≤ F) (ModuleCat.of R R))).f n +
      (biprod.desc (subcomplexHomOfLEChainMap C (le_sup_left : E ≤ E ⊔ F) (ModuleCat.of R R))
          (subcomplexHomOfLEChainMap C (le_sup_right : F ≤ E ⊔ F) (ModuleCat.of R R))).f n ≫
        ModuleCat.ofHom (subcomplexMayerVietorisSection C E F R n) = 𝟙 _
    rw [mvRetraction_ofHom]; exact mvSplitting_id C E F R n

/-- The retraction component of
`PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisSplitting` is
`PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisRetraction`. -/
@[simp, grind =]
lemma subcomplexMayerVietorisSplitting_r (n : ℕ) :
    (subcomplexMayerVietorisSplitting C E F R n).r =
      ModuleCat.ofHom (subcomplexMayerVietorisRetraction C E F R n) := by
  rw [subcomplexMayerVietorisSplitting]; rfl

/-- The section component of `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisSplitting` is
`PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisSection`. -/
@[simp, grind =]
lemma subcomplexMayerVietorisSplitting_s (n : ℕ) :
    (subcomplexMayerVietorisSplitting C E F R n).s =
      ModuleCat.ofHom (subcomplexMayerVietorisSection C E F R n) := by
  rw [subcomplexMayerVietorisSplitting]; rfl

/-- **Short exactness of the cellular Mayer–Vietoris chain sequence**: for subcomplexes
`E, F : Subcomplex C` and any unital ring `R`, `subcomplexMayerVietorisShortComplex` is short
exact in `ChainComplex (ModuleCat R) ℕ`. -/
theorem shortExact_subcomplexMayerVietoris :
    (subcomplexMayerVietorisShortComplex C E F (ModuleCat.of R R)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (subcomplexMayerVietorisSplitting C E F R n).shortExact

/-- Connecting homomorphism
`Δ_n : H_n^{\mathrm{cell}}(E ⊔ F, D; R) ⟶ H_m^{\mathrm{cell}}(E ⊓ F, D; R)` (`m + 1 = n`). -/
def subcomplexMayerVietorisδ (n m : ℕ) (h : m + 1 = n) :
    (cellularChainComplex ((E ⊔ F : Subcomplex C) : Set X) (ModuleCat.of R R)).homology n ⟶
      (cellularChainComplex ((E ⊓ F : Subcomplex C) : Set X) (ModuleCat.of R R)).homology m :=
  (shortExact_subcomplexMayerVietoris C E F R).δ n m h

/-- Definitional unfolding of `PaperLib.Cellular.MayerVietoris.subcomplexMayerVietorisδ`. -/
lemma subcomplexMayerVietorisδ_def (n m : ℕ) (h : m + 1 = n) :
    subcomplexMayerVietorisδ C E F R n m h =
      (shortExact_subcomplexMayerVietoris C E F R).δ n m h := by rw [subcomplexMayerVietorisδ]

/-- Composing `subcomplexMayerVietorisδ` with the signed homology inclusion `(ι₁, -ι₂)` vanishes. -/
@[reassoc (attr := simp)]
lemma subcomplexMayerVietorisδ_comp_lift (n m : ℕ) (h : m + 1 = n) :
    subcomplexMayerVietorisδ C E F R n m h ≫ biprod.lift
      (HomologicalComplex.homologyMap
        (subcomplexHomOfLEChainMap C (inf_le_left : E ⊓ F ≤ E) (ModuleCat.of R R)) m)
      (-HomologicalComplex.homologyMap
        (subcomplexHomOfLEChainMap C (inf_le_right : E ⊓ F ≤ F) (ModuleCat.of R R)) m) = 0 := by
  rw [subcomplexMayerVietorisδ_def, ← HomologicalComplex.homologyMap_neg]
  exact (shortExact_subcomplexMayerVietoris C E F R).δ_comp_biprod_lift_homologyMap n m h

/-- Composing the Mayer–Vietoris homology sum `j₁ + j₂` with `subcomplexMayerVietorisδ`
vanishes. -/
@[reassoc (attr := simp)]
lemma biprod_desc_comp_subcomplexMayerVietorisδ (n m : ℕ) (h : m + 1 = n) :
    biprod.desc (HomologicalComplex.homologyMap
        (subcomplexHomOfLEChainMap C (le_sup_left : E ≤ E ⊔ F) (ModuleCat.of R R)) n)
      (HomologicalComplex.homologyMap
        (subcomplexHomOfLEChainMap C (le_sup_right : F ≤ E ⊔ F) (ModuleCat.of R R)) n) ≫
      subcomplexMayerVietorisδ C E F R n m h = 0 := by
  rw [subcomplexMayerVietorisδ_def]
  exact (shortExact_subcomplexMayerVietoris C E F R).biprod_desc_homologyMap_comp_δ n m h

/-- Exactness at `H_m^{\mathrm{cell}}(E ⊓ F, D; R)` in the cellular Mayer–Vietoris sequence. -/
theorem subcomplexMayerVietoris_exact₁ (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk _ _ (subcomplexMayerVietorisδ_comp_lift C E F R n m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    ((shortExact_subcomplexMayerVietoris C E F R).biprod_homology_exact₁ n m h)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans
      ((subcomplexMayerVietorisδ_def C E F R n m h).trans (Category.comp_id _).symm)) ?_
  dsimp only [ShortComplex.mk, Iso.refl_hom]
  rw [Category.id_comp, Category.comp_id, HomologicalComplex.homologyMap_neg]

/-- Exactness at `H_n^{\mathrm{cell}}(E, D; R) ⊞ H_n^{\mathrm{cell}}(F, D; R)` in the cellular
Mayer–Vietoris sequence. -/
theorem subcomplexMayerVietoris_exact₂ (n : ℕ) :
    (ShortComplex.mk
      (biprod.lift (HomologicalComplex.homologyMap
          (subcomplexHomOfLEChainMap C (inf_le_left : E ⊓ F ≤ E) (ModuleCat.of R R)) n)
        (-HomologicalComplex.homologyMap
          (subcomplexHomOfLEChainMap C (inf_le_right : E ⊓ F ≤ F) (ModuleCat.of R R)) n))
      (biprod.desc (HomologicalComplex.homologyMap
          (subcomplexHomOfLEChainMap C (le_sup_left : E ≤ E ⊔ F) (ModuleCat.of R R)) n)
        (HomologicalComplex.homologyMap
          (subcomplexHomOfLEChainMap C (le_sup_right : F ≤ E ⊔ F) (ModuleCat.of R R)) n))
      (by rw [← HomologicalComplex.homologyMap_neg]
          exact HomologicalComplex.biprod_lift_homologyMap_comp_desc_homologyMap
            (subcomplexMayerVietoris_comp_eq_zero C E F (ModuleCat.of R R)) n)).Exact := by
  simpa only [HomologicalComplex.homologyMap_neg] using
    (shortExact_subcomplexMayerVietoris C E F R).biprod_homology_exact₂ n

/-- Exactness at `H_n^{\mathrm{cell}}(E ⊔ F, D; R)` in the cellular Mayer–Vietoris sequence. -/
theorem subcomplexMayerVietoris_exact₃ (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk _ _ (biprod_desc_comp_subcomplexMayerVietorisδ C E F R n m h)).Exact :=
  (ShortComplex.exact_iff_of_iso <| ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans
      ((subcomplexMayerVietorisδ_def C E F R n m h).trans (Category.comp_id _).symm))).1
    ((shortExact_subcomplexMayerVietoris C E F R).biprod_homology_exact₃ n m h)

/-- When `E ⊓ F = ⊥`, the Mayer–Vietoris sum map `j₁ + j₂` is an isomorphism of chain complexes. -/
theorem isIso_subcomplexMayerVietoris_desc_of_inf_eq_bot (hEF : E ⊓ F = ⊥) :
    IsIso (biprod.desc
      (subcomplexHomOfLEChainMap C (le_sup_left : E ≤ E ⊔ F) (ModuleCat.of R R))
      (subcomplexHomOfLEChainMap C (le_sup_right : F ≤ E ⊔ F) (ModuleCat.of R R))) := by
  refine (shortExact_subcomplexMayerVietoris C E F R).isIso_g_iff.2 ?_
  rw [IsZero.iff_id_eq_zero]
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  have : IsEmpty (cell ((E ⊓ F : Subcomplex C) : Set X) n) :=
    ⟨fun c ↦ (hEF ▸ c.2 : c.1 ∈ (⊥ : Subcomplex C).I n)⟩
  exact ((isZero_cellularChainGroup ((E ⊓ F : Subcomplex C) : Set X) n
    (ModuleCat.of R R)).of_iso (eqToIso (cellularChainComplex_X _ _ n))).eq_of_src _ _

/-- **Coproduct decomposition for base-disjoint subcomplexes**: when `E ⊓ F = ⊥`, `j₁ + j₂` gives
`C_*^{\mathrm{cell}}(E, D; R) ⊞ C_*^{\mathrm{cell}}(F, D; R) ≅ C_*^{\mathrm{cell}}(E ⊔ F, D; R)`. -/
def subcomplexDisjointSupChainIso (hEF : E ⊓ F = ⊥) :
    (cellularChainComplex (E : Set X) (ModuleCat.of R R) ⊞
      cellularChainComplex (F : Set X) (ModuleCat.of R R)) ≅
    cellularChainComplex ((E ⊔ F : Subcomplex C) : Set X) (ModuleCat.of R R) :=
  @asIso _ _ _ _ _ (isIso_subcomplexMayerVietoris_desc_of_inf_eq_bot C E F R hEF)

/-- The forward morphism of `PaperLib.Cellular.MayerVietoris.subcomplexDisjointSupChainIso`
is the Mayer–Vietoris sum `j₁ + j₂`. -/
@[simp, grind =]
lemma subcomplexDisjointSupChainIso_hom (hEF : E ⊓ F = ⊥) :
    (subcomplexDisjointSupChainIso C E F R hEF).hom = biprod.desc
      (subcomplexHomOfLEChainMap C (le_sup_left : E ≤ E ⊔ F) (ModuleCat.of R R))
      (subcomplexHomOfLEChainMap C (le_sup_right : F ≤ E ⊔ F) (ModuleCat.of R R)) := by
  rw [subcomplexDisjointSupChainIso, asIso_hom]

end RingMayerVietoris

end MayerVietoris

end ExcisionAndMayerVietoris

/-! ### 3. Overlapping-Subcomplexes Non-Vacuity Witness -/

section Witness

private def mvIntSubcomplex (S : Set ℤ) : CWComplex.Subcomplex (univ : Set ℤ) :=
  CWComplex.Subcomplex.ofIsCellularClosed (I := fun
    | 0 => {c : cell (univ : Set ℤ) 0 | map (C := (univ : Set ℤ)) 0 c ![] ∈ S}
    | _ + 1 => ∅) (by
      rw [CWComplex.isCellularClosed_iff]; rintro (_ | _) _ hi
      · simp [cellFrontier_zero_eq_empty]
      · exact hi.elim)

private lemma coe_mvIntSubcomplex (S : Set ℤ) : (mvIntSubcomplex S : Set ℤ) = S := by
  ext x; rw [mvIntSubcomplex, CWComplex.Subcomplex.coe_ofIsCellularClosed, mem_iUnion₂]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨(_ | _), j, hxj⟩
    · exact (by simpa [openCell_zero_eq_singleton] using hxj : x = _) ▸ j.2
    · exact j.2.elim
  · have hxU : x ∈ (univ : Set ℤ) := mem_univ x
    rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set ℤ))] at hxU
    obtain ⟨(_ | _), c, hxc⟩ := mem_iUnion₂.1 hxU
    · have hc : map (C := (univ : Set ℤ)) 0 c ![] = x :=
        (by simpa [openCell_zero_eq_singleton] using hxc : x = _).symm
      refine ⟨0, ⟨c, ?_⟩, by rw [openCell_zero_eq_singleton, mem_singleton_iff, hc]⟩
      dsimp only [mvIntSubcomplex, Subcomplex.ofIsCellularClosed_I]
      change map (C := (univ : Set ℤ)) 0 c ![] ∈ S; rwa [hc]
    · exact c.elim

/-- **Overlapping Mayer–Vietoris witness on `ℤ`**: there exist two proper subcomplexes `E, F` of
`univ : Set ℤ` (`{0, 1}` and `{1, 2}`) with `E < ⊤`, `F < ⊤`, `E ⊓ F ≠ ⊥`, `E < E ⊔ F`, and
`F < E ⊔ F`. -/
theorem exists_proper_overlapping_subcomplexes_int :
    ∃ E F : CWComplex.Subcomplex (univ : Set ℤ),
      E < ⊤ ∧ F < ⊤ ∧ E ⊓ F ≠ ⊥ ∧ E < E ⊔ F ∧ F < E ⊔ F := by
  let E := mvIntSubcomplex ({0, 1} : Set ℤ); let F := mvIntSubcomplex ({1, 2} : Set ℤ)
  have hE := coe_mvIntSubcomplex ({0, 1} : Set ℤ); have hF := coe_mvIntSubcomplex ({1, 2} : Set ℤ)
  refine ⟨E, F, lt_of_le_of_ne le_top fun htop ↦ ?_, lt_of_le_of_ne le_top fun htop ↦ ?_,
    fun hbot ↦ ?_, lt_of_le_of_ne le_sup_left fun hsup ↦ ?_,
    lt_of_le_of_ne le_sup_right fun hsup ↦ ?_⟩
  · have h : (3 : ℤ) ∈ (E : Set ℤ) := htop ▸ mem_univ 3
    rw [hE, mem_insert_iff, mem_singleton_iff] at h; omega
  · have h : (3 : ℤ) ∈ (F : Set ℤ) := htop ▸ mem_univ 3
    rw [hF, mem_insert_iff, mem_singleton_iff] at h; omega
  · have h : (1 : ℤ) ∈ ((E ⊓ F : CWComplex.Subcomplex (univ : Set ℤ)) : Set ℤ) := by
      rw [Subcomplex.coe_inf, hE, hF]
      exact ⟨mem_insert_of_mem 0 (mem_singleton 1), mem_insert 1 {2}⟩
    rwa [hbot, CWComplex.Subcomplex.coe_bot] at h
  · have h : (2 : ℤ) ∈ ((E ⊔ F : CWComplex.Subcomplex (univ : Set ℤ)) : Set ℤ) := by
      rw [Subcomplex.coe_sup, hF]; exact Or.inr (mem_insert_of_mem 1 (mem_singleton 2))
    rw [← hsup, hE, mem_insert_iff, mem_singleton_iff] at h; omega
  · have h : (0 : ℤ) ∈ ((E ⊔ F : CWComplex.Subcomplex (univ : Set ℤ)) : Set ℤ) := by
      rw [Subcomplex.coe_sup, hE]; exact Or.inl (mem_insert 0 {1})
    rw [← hsup, hF, mem_insert_iff, mem_singleton_iff] at h; omega

end Witness

end PaperLib.Cellular.MayerVietoris
