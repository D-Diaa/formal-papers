/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.LineBundle.Linearization
public import TauCeti.AlgebraicGeometry.Quotient.Affine

import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity

/-!
# Abelian Structure, Invertible-Sheaf Embedding, and Translation Witness for Equivariant Modules

Building on the foundational $G$-linearizations, monoidal tensor products, equivariant pullbacks,
and semilinear section representations in `PaperLib.AlgebraicGeometry.Modules.Linearization`,
this module develops the abelian category structure of `Scheme.Modules.EquivariantModule σ`, its
fully faithful embedding of `LinearizedInvertibleSheaf σ`, and the concrete additive translation
witness on $\mathbb{A}^1_K = \mathrm{Spec}\,K[X]$ over any nontrivial or additively torsion-free
commutative ring $K$. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.Scheme.Modules.Linearization.zero`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.Linearization.biprod`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.zeroObj`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.biprodBicone`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.kernelLinearization`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.kernelFork`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.cokernelLinearization`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.cokernelCofork`:
  explicit zero, biproduct, kernel, and cokernel $G$-linearizations and (co)cones.
* `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.instAbelian`:
  abelian category instance on `Scheme.Modules.EquivariantModule σ`.
* In `PaperLib.AlgebraicGeometry.Scheme.Modules`:
  `Linearization.equivInvertibleSheafLinearization`,
  `EquivariantModule.fromLinearizedInvertibleSheaf`, and
  `EquivariantModule.fromLinearizedInvertibleSheafFullyFaithful`:
  canonical identification with `InvertibleSheaf.Linearization` and fully faithful embedding of
  `LinearizedInvertibleSheaf σ` into `Scheme.Modules.EquivariantModule σ`.
* `PaperLib.AlgebraicGeometry.Scheme.Modules.polynomialTranslationMulSemiringAction`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.affineLineTranslationAction`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.affineLineEquivariantStructureSheaf`:
  additive translation action on $K[X]$ and $\mathbb{A}^1_K = \mathrm{Spec}\,K[X]$ and the
  resulting equivariant structure sheaf.

## Main results

* `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.isZero_zeroObj`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.isLimitKernelFork`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.isColimitCokernelCofork`:
  universal properties of the explicit zero, kernel, and cokernel constructions.
* `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.mono_iff_mono_hom`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.epi_iff_epi_hom`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.exact_map_forget_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.EquivariantModule.shortExact_map_forget_iff`:
  preservation and reflection of monomorphisms, epimorphisms, homology, finite (co)limits, and
  exactness by `Scheme.Modules.EquivariantModule.forget σ`.
* In `PaperLib.AlgebraicGeometry.Scheme.Modules`:
  `affineLineTranslation_globalSections_smul`, `affineLineTranslation_smul_X_ne_X`,
  `affineLineEquivariantStructureSheaf_globalSections_nontrivial`,
  `fixedPoints_polynomialTranslation_eq_range_C`,
  `fixedPoints_polynomialTranslation_lt_top`, and
  `fixedPoints_affineLineGlobalSections_lt_top`:
  nontriviality of the $\mathbb{A}^1_K$ additive translation action and invariant-subring
  characterization over additively torsion-free rings.

## References

* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Ch. 8, doi:10.1007/3-540-27950-4.
* [U. Görtz and T. Wedhorn, *Algebraic geometry II: cohomology of schemes*][goertz-wedhorn-2]
  (2023), Springer Studium Mathematik -- Master, Wiesbaden: Springer Spektrum,
  doi:10.1007/978-3-658-43031-3, ISBN 978-3-658-43031-3.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, Ch. II, §§5–7, ISBN 0-387-90244-9, MR463157.
* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften 166,
  Springer-Verlag New York, ISBN 978-3-540-05113-8.
* D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Ergebnisse der
  Mathematik und ihrer Grenzgebiete 34, Springer-Verlag, 1994, Ch. 1, §3.

## Tags

equivariant module, linearization, abelian category, invertible sheaf, affine line
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite ZeroObject
open TauCeti.AlgebraicGeometry
open scoped Polynomial

namespace PaperLib.AlgebraicGeometry.Scheme.Modules

/-! ### Abelian Category Structure and Exactness of the Forgetful Functor -/
section AbelianStructure

universe u v
variable {X : Scheme.{u}} {G : Type v} [Group G]

namespace Linearization

variable {σ : G →* Aut X}

/-- Unique $G$-linearization on the zero $\mathcal{O}_X$-module `0 : X.Modules`. -/
noncomputable def zero (σ : G →* Aut X) : Scheme.Modules.Linearization σ (0 : X.Modules) where
  iso g := (Scheme.Modules.pullback (σ g).asIso.hom).mapZeroObject
  iso_one := Subsingleton.elim _ _
  iso_mul _ _ := Subsingleton.elim _ _

/-- Definitional component isomorphism of the zero linearization `zero σ`. -/
theorem zero_iso_def (σ : G →* Aut X) (g : G) :
    (zero σ).iso g = (Scheme.Modules.pullback (σ g).asIso.hom).mapZeroObject := by rfl

/-- Forward component morphism of the zero linearization `zero σ`. -/
@[simp, grind =] theorem zero_iso_hom (σ : G →* Aut X) (g : G) :
    ((zero σ).iso g).hom = 0 := by
  simp [zero]

/-- Inverse component morphism of the zero linearization `zero σ`. -/
@[simp, grind =] theorem zero_iso_inv (σ : G →* Aut X) (g : G) :
    ((zero σ).iso g).inv = 0 := by
  simp [zero]

private noncomputable def biprodIsoAt {M N : X.Modules}
    (Φ : M.Linearization σ) (Ψ : N.Linearization σ) (g : G) :
    (Scheme.Modules.pullback (σ g).asIso.hom).obj (M ⊞ N) ≅ M ⊞ N :=
  let _ : PreservesBinaryBiproducts (Scheme.Modules.pullback (σ g).asIso.hom) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  ((Scheme.Modules.pullback (σ g).asIso.hom).mapBiprod M N) ≪≫
    Limits.biprod.mapIso (Φ.iso g) (Ψ.iso g)

private lemma biprodIsoAt_hom_fst {M N : X.Modules}
    (Φ : M.Linearization σ) (Ψ : N.Linearization σ) (g : G) :
    (biprodIsoAt Φ Ψ g).hom ≫ Limits.biprod.fst =
      (Scheme.Modules.pullback (σ g).asIso.hom).map Limits.biprod.fst ≫ (Φ.iso g).hom := by
  let _ : PreservesBinaryBiproducts (Scheme.Modules.pullback (σ g).asIso.hom) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  simp only [biprodIsoAt, Iso.trans_hom, Functor.mapBiprod_hom, Limits.biprod.mapIso_hom,
    Category.assoc, Limits.biprod.map_fst, Limits.biprod.lift_fst_assoc]

private lemma biprodIsoAt_hom_snd {M N : X.Modules}
    (Φ : M.Linearization σ) (Ψ : N.Linearization σ) (g : G) :
    (biprodIsoAt Φ Ψ g).hom ≫ Limits.biprod.snd =
      (Scheme.Modules.pullback (σ g).asIso.hom).map Limits.biprod.snd ≫ (Ψ.iso g).hom := by
  let _ : PreservesBinaryBiproducts (Scheme.Modules.pullback (σ g).asIso.hom) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  simp only [biprodIsoAt, Iso.trans_hom, Functor.mapBiprod_hom, Limits.biprod.mapIso_hom,
    Category.assoc, Limits.biprod.map_snd, Limits.biprod.lift_snd_assoc]

/-- Direct-sum $G$-linearization on a binary biproduct $M \oplus N$ in `X.Modules`. -/
noncomputable def biprod {M N : X.Modules} (Φ : M.Linearization σ) (Ψ : N.Linearization σ) :
    Scheme.Modules.Linearization σ (M ⊞ N) where
  iso g := biprodIsoAt Φ Ψ g
  iso_one := by
    apply Limits.biprod.hom_ext
    · rw [biprodIsoAt_hom_fst, Φ.iso_one, Category.assoc, NatTrans.naturality_assoc,
        NatTrans.naturality]; rfl
    · rw [biprodIsoAt_hom_snd, Ψ.iso_one, Category.assoc, NatTrans.naturality_assoc,
        NatTrans.naturality]; rfl
  iso_mul g h := by
    apply Limits.biprod.hom_ext
    · rw [biprodIsoAt_hom_fst, Φ.iso_mul g h]
      simp only [Category.assoc, biprodIsoAt_hom_fst]
      rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc, ← Functor.map_comp_assoc,
        biprodIsoAt_hom_fst, Functor.map_comp_assoc]; rfl
    · rw [biprodIsoAt_hom_snd, Ψ.iso_mul g h]
      simp only [Category.assoc, biprodIsoAt_hom_snd]
      rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc, ← Functor.map_comp_assoc,
        biprodIsoAt_hom_snd, Functor.map_comp_assoc]; rfl

/-- Definitional component isomorphism of the biproduct linearization `biprod Φ Ψ`. -/
theorem biprod_iso_def {M N : X.Modules} (Φ : M.Linearization σ) (Ψ : N.Linearization σ) (g : G) :
    let _ : PreservesBinaryBiproducts (Scheme.Modules.pullback (σ g).asIso.hom) :=
      preservesBinaryBiproducts_of_preservesBiproducts _
    (biprod Φ Ψ).iso g =
      ((Scheme.Modules.pullback (σ g).asIso.hom).mapBiprod M N) ≪≫
        Limits.biprod.mapIso (Φ.iso g) (Ψ.iso g) := by rfl

/-- Compatibility of `biprod Φ Ψ` with the first biproduct projection `biprod.fst`. -/
@[simp, grind =] theorem biprod_iso_hom_fst {M N : X.Modules}
    (Φ : M.Linearization σ) (Ψ : N.Linearization σ) (g : G) :
    ((biprod Φ Ψ).iso g).hom ≫ Limits.biprod.fst =
      (Scheme.Modules.pullback (σ g).asIso.hom).map Limits.biprod.fst ≫ (Φ.iso g).hom :=
  biprodIsoAt_hom_fst Φ Ψ g

/-- Compatibility of `biprod Φ Ψ` with the second biproduct projection `biprod.snd`. -/
@[simp, grind =] theorem biprod_iso_hom_snd {M N : X.Modules}
    (Φ : M.Linearization σ) (Ψ : N.Linearization σ) (g : G) :
    ((biprod Φ Ψ).iso g).hom ≫ Limits.biprod.snd =
      (Scheme.Modules.pullback (σ g).asIso.hom).map Limits.biprod.snd ≫ (Ψ.iso g).hom :=
  biprodIsoAt_hom_snd Φ Ψ g

end Linearization

namespace EquivariantModule

variable {σ : G →* Aut X}

/-- The zero object `(0, Linearization.zero σ)` of `Scheme.Modules.EquivariantModule σ`. -/
@[expose] noncomputable def zeroObj (σ : G →* Aut X) : Scheme.Modules.EquivariantModule σ :=
  ⟨0, Linearization.zero σ⟩

/-- Definitional characterization of `zeroObj σ`. -/
theorem zeroObj_def (σ : G →* Aut X) : zeroObj σ = ⟨0, Linearization.zero σ⟩ := by rfl

/-- Underlying `X.Modules` object of `zeroObj σ`. -/
@[simp, grind =] theorem zeroObj_M (σ : G →* Aut X) : (zeroObj σ).M = 0 := by rfl

/-- $G$-linearization of `zeroObj σ`. -/
theorem zeroObj_linearization (σ : G →* Aut X) :
    (zeroObj σ).linearization = Linearization.zero σ := by rfl

/-- Forward component morphism of `(zeroObj σ).linearization` at `g`. -/
@[simp, grind =] theorem zeroObj_linearization_iso_hom (σ : G →* Aut X) (g : G) :
    ((zeroObj σ).linearization.iso g).hom = 0 := by
  change ((Linearization.zero σ).iso g).hom = 0
  simp

/-- Inverse component morphism of `(zeroObj σ).linearization` at `g`. -/
@[simp, grind =] theorem zeroObj_linearization_iso_inv (σ : G →* Aut X) (g : G) :
    ((zeroObj σ).linearization.iso g).inv = 0 := by
  change ((Linearization.zero σ).iso g).inv = 0
  simp

/-- `zeroObj σ` is a categorical zero object in `Scheme.Modules.EquivariantModule σ`. -/
theorem isZero_zeroObj (σ : G →* Aut X) : IsZero (zeroObj σ) := by
  rw [IsZero.iff_id_eq_zero]
  exact Scheme.Modules.EquivariantModule.hom_ext ((isZero_zero X.Modules).eq_of_src _ _)

/-- `Scheme.Modules.EquivariantModule σ` has a zero object given by `zeroObj σ`. -/
instance instHasZeroObject : HasZeroObject (Scheme.Modules.EquivariantModule σ) :=
  ⟨zeroObj σ, isZero_zeroObj σ⟩

/-- Explicit binary biproduct bicone in `Scheme.Modules.EquivariantModule σ` over `E.M ⊞ F.M`. -/
@[expose] noncomputable def biprodBicone (E F : Scheme.Modules.EquivariantModule σ) :
    BinaryBicone E F where
  pt := ⟨E.M ⊞ F.M, Linearization.biprod E.linearization F.linearization⟩
  fst := ⟨Limits.biprod.fst, fun g ↦
    Linearization.biprod_iso_hom_fst E.linearization F.linearization g⟩
  snd := ⟨Limits.biprod.snd, fun g ↦
    Linearization.biprod_iso_hom_snd E.linearization F.linearization g⟩
  inl := ⟨Limits.biprod.inl, fun g ↦ by
    apply Limits.biprod.hom_ext
    · rw [Category.assoc, Limits.biprod.inl_fst, Category.comp_id, Category.assoc,
        Linearization.biprod_iso_hom_fst, ← Functor.map_comp_assoc, Limits.biprod.inl_fst,
        CategoryTheory.Functor.map_id, Category.id_comp]
    · rw [Category.assoc, Limits.biprod.inl_snd, comp_zero, Category.assoc,
        Linearization.biprod_iso_hom_snd, ← Functor.map_comp_assoc, Limits.biprod.inl_snd,
        Functor.map_zero, zero_comp]⟩
  inr := ⟨Limits.biprod.inr, fun g ↦ by
    apply Limits.biprod.hom_ext
    · rw [Category.assoc, Limits.biprod.inr_fst, comp_zero, Category.assoc,
        Linearization.biprod_iso_hom_fst, ← Functor.map_comp_assoc, Limits.biprod.inr_fst,
        Functor.map_zero, zero_comp]
    · rw [Category.assoc, Limits.biprod.inr_snd, Category.comp_id, Category.assoc,
        Linearization.biprod_iso_hom_snd, ← Functor.map_comp_assoc, Limits.biprod.inr_snd,
        CategoryTheory.Functor.map_id, Category.id_comp]⟩
  inl_fst := Scheme.Modules.EquivariantModule.hom_ext Limits.biprod.inl_fst
  inl_snd := Scheme.Modules.EquivariantModule.hom_ext Limits.biprod.inl_snd
  inr_fst := Scheme.Modules.EquivariantModule.hom_ext Limits.biprod.inr_fst
  inr_snd := Scheme.Modules.EquivariantModule.hom_ext Limits.biprod.inr_snd

/-- Definitional characterization of the apex `(biprodBicone E F).pt`. -/
theorem biprodBicone_pt_def (E F : Scheme.Modules.EquivariantModule σ) :
    (biprodBicone E F).pt = ⟨E.M ⊞ F.M, Linearization.biprod E.linearization F.linearization⟩ := by
  rfl

/-- Underlying `X.Modules` object of `(biprodBicone E F).pt`. -/
@[simp, grind =] theorem biprodBicone_pt_M (E F : Scheme.Modules.EquivariantModule σ) :
    (biprodBicone E F).pt.M = (E.M ⊞ F.M) := by rfl

/-- Underlying morphism of the first projection `(biprodBicone E F).fst`. -/
theorem biprodBicone_fst_hom (E F : Scheme.Modules.EquivariantModule σ) :
    (biprodBicone E F).fst.hom = Limits.biprod.fst := by rfl

/-- Well-typed underlying morphism of `(biprodBicone E F).fst` via `eqToHom`. -/
@[simp, reassoc] theorem biprodBicone_fst_hom_eq (E F : Scheme.Modules.EquivariantModule σ) :
    (biprodBicone E F).fst.hom =
      eqToHom (biprodBicone_pt_M E F) ≫ Limits.biprod.fst := by rfl

/-- Underlying morphism of the second projection `(biprodBicone E F).snd`. -/
theorem biprodBicone_snd_hom (E F : Scheme.Modules.EquivariantModule σ) :
    (biprodBicone E F).snd.hom = Limits.biprod.snd := by rfl

/-- Well-typed underlying morphism of `(biprodBicone E F).snd` via `eqToHom`. -/
@[simp, reassoc] theorem biprodBicone_snd_hom_eq (E F : Scheme.Modules.EquivariantModule σ) :
    (biprodBicone E F).snd.hom =
      eqToHom (biprodBicone_pt_M E F) ≫ Limits.biprod.snd := by rfl

/-- Underlying morphism of the first inclusion `(biprodBicone E F).inl`. -/
theorem biprodBicone_inl_hom (E F : Scheme.Modules.EquivariantModule σ) :
    (biprodBicone E F).inl.hom = Limits.biprod.inl := by rfl

/-- Well-typed underlying morphism of `(biprodBicone E F).inl` via `eqToHom`. -/
@[simp, reassoc] theorem biprodBicone_inl_hom_eq (E F : Scheme.Modules.EquivariantModule σ) :
    (biprodBicone E F).inl.hom =
      Limits.biprod.inl ≫ eqToHom (biprodBicone_pt_M E F).symm := by rfl

/-- Underlying morphism of the second inclusion `(biprodBicone E F).inr`. -/
theorem biprodBicone_inr_hom (E F : Scheme.Modules.EquivariantModule σ) :
    (biprodBicone E F).inr.hom = Limits.biprod.inr := by rfl

/-- Well-typed underlying morphism of `(biprodBicone E F).inr` via `eqToHom`. -/
@[simp, reassoc] theorem biprodBicone_inr_hom_eq (E F : Scheme.Modules.EquivariantModule σ) :
    (biprodBicone E F).inr.hom =
      Limits.biprod.inr ≫ eqToHom (biprodBicone_pt_M E F).symm := by rfl

/-- `Scheme.Modules.EquivariantModule σ` has binary biproducts given by `biprodBicone`. -/
instance instHasBinaryBiproducts : HasBinaryBiproducts (Scheme.Modules.EquivariantModule σ) where
  has_binary_biproduct E F := hasBinaryBiproduct_of_total (biprodBicone E F)
    (Scheme.Modules.EquivariantModule.hom_ext Limits.biprod.total)

/-- `Scheme.Modules.EquivariantModule σ` has all finite biproducts. -/
instance instHasFiniteBiproducts : HasFiniteBiproducts (Scheme.Modules.EquivariantModule σ) :=
  TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts

/-- `Scheme.Modules.EquivariantModule σ` has all finite products. -/
instance instHasFiniteProducts : HasFiniteProducts (Scheme.Modules.EquivariantModule σ) :=
  inferInstance

private noncomputable def kernelIsoAt {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) (g : G) :
    (Scheme.Modules.pullback (σ g).asIso.hom).obj (kernel f.hom) ≅ kernel f.hom :=
  let P := Scheme.Modules.pullback (σ g).asIso.hom
  let _ : PreservesLimits P := Scheme.Hom.preservesLimits_pullback_of_isOpenImmersion _
  PreservesKernel.iso P f.hom ≪≫
    kernel.mapIso (P.map f.hom) f.hom (E.linearization.iso g) (F.linearization.iso g)
      (f.comm g).symm

private lemma kernelIsoAt_hom_ι {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) (g : G) :
    (kernelIsoAt f g).hom ≫ kernel.ι f.hom =
      (Scheme.Modules.pullback (σ g).asIso.hom).map (kernel.ι f.hom) ≫
        (E.linearization.iso g).hom := by
  let P := Scheme.Modules.pullback (σ g).asIso.hom
  let _ : PreservesLimits P := Scheme.Hom.preservesLimits_pullback_of_isOpenImmersion _
  simp [kernelIsoAt]

/-- Canonical $G$-linearization on `kernel f.hom` induced by equivariance of `f : E ⟶ F`. -/
noncomputable def kernelLinearization {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    Scheme.Modules.Linearization σ (kernel f.hom) where
  iso g := kernelIsoAt f g
  iso_one := by
    rw [← cancel_mono (kernel.ι f.hom), kernelIsoAt_hom_ι, E.linearization.iso_one,
      Category.assoc, NatTrans.naturality_assoc, NatTrans.naturality]; rfl
  iso_mul g h := by
    rw [← cancel_mono (kernel.ι f.hom), kernelIsoAt_hom_ι, E.linearization.iso_mul g h]
    simp only [Category.assoc, kernelIsoAt_hom_ι]
    rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc, ← Functor.map_comp_assoc,
      kernelIsoAt_hom_ι, Functor.map_comp_assoc]; rfl

/-- Definitional component isomorphism of `kernelLinearization f`. -/
theorem kernelLinearization_iso_def {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) (g : G) :
    let P := Scheme.Modules.pullback (σ g).asIso.hom
    let _ : PreservesLimits P := Scheme.Hom.preservesLimits_pullback_of_isOpenImmersion _
    (kernelLinearization f).iso g =
      PreservesKernel.iso P f.hom ≪≫
        kernel.mapIso (P.map f.hom) f.hom (E.linearization.iso g) (F.linearization.iso g)
          (f.comm g).symm := by rfl

/-- Compatibility of `kernelLinearization f` with the kernel inclusion `kernel.ι f.hom`. -/
@[simp, grind =] theorem kernelLinearization_iso_hom_iota
    {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) (g : G) :
    ((kernelLinearization f).iso g).hom ≫ kernel.ι f.hom =
      (Scheme.Modules.pullback (σ g).asIso.hom).map (kernel.ι f.hom) ≫
        (E.linearization.iso g).hom :=
  kernelIsoAt_hom_ι f g

/-- Canonical equivariant kernel inclusion `(kernel f.hom, kernelLinearization f) ⟶ E`. -/
@[expose] noncomputable def kernelForkι {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    (⟨kernel f.hom, kernelLinearization f⟩ : Scheme.Modules.EquivariantModule σ) ⟶ E :=
  ⟨kernel.ι f.hom, fun g ↦ kernelLinearization_iso_hom_iota f g⟩

/-- Underlying morphism of `kernelForkι f`. -/
@[simp, grind =] theorem kernelForkι_hom {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) :
    (kernelForkι f).hom = kernel.ι f.hom := by rfl

/-- Explicit kernel fork of `f : E ⟶ F` over `kernel f.hom`. -/
@[expose] noncomputable def kernelFork {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    KernelFork f :=
  KernelFork.ofι (kernelForkι f)
    (Scheme.Modules.EquivariantModule.hom_ext (kernel.condition f.hom))

/-- Definitional characterization of the apex `(kernelFork f).pt`. -/
theorem kernelFork_pt_def {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    (kernelFork f).pt = ⟨kernel f.hom, kernelLinearization f⟩ := by rfl

/-- Underlying `X.Modules` object of `(kernelFork f).pt`. -/
@[simp, grind =] theorem kernelFork_pt_M {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    (kernelFork f).pt.M = kernel f.hom := by rfl

/-- Underlying morphism of the fork inclusion `(kernelFork f).ι`. -/
theorem kernelFork_iota_hom {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    (kernelFork f).ι.hom = kernel.ι f.hom := by rfl

/-- Well-typed underlying morphism of `(kernelFork f).ι` via `eqToHom`. -/
@[simp, reassoc] theorem kernelFork_iota_hom_eq {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) :
    (kernelFork f).ι.hom = eqToHom (kernelFork_pt_M f) ≫ kernel.ι f.hom := by rfl

/-- `kernelFork f` is a limit kernel cone in `Scheme.Modules.EquivariantModule σ`. -/
noncomputable def isLimitKernelFork {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    IsLimit (kernelFork f) :=
  KernelFork.IsLimit.ofι (kernelForkι f)
    (Scheme.Modules.EquivariantModule.hom_ext (kernel.condition f.hom))
    (fun {W} k hk ↦
      ⟨kernel.lift f.hom k.hom (congrArg Scheme.Modules.EquivariantModule.Hom.hom hk), fun g ↦ by
        rw [← cancel_mono (kernel.ι f.hom), Category.assoc, Category.assoc, kernel.lift_ι,
          k.comm g, kernelLinearization_iso_hom_iota, ← Functor.map_comp_assoc, kernel.lift_ι]⟩)
    (fun {_} _ _ ↦ Scheme.Modules.EquivariantModule.hom_ext (kernel.lift_ι _ _ _))
    (fun {_} k hk m hm ↦ Scheme.Modules.EquivariantModule.hom_ext
      (Fork.IsLimit.hom_ext (kernelIsKernel f.hom)
        ((congrArg Scheme.Modules.EquivariantModule.Hom.hom hm).trans
          (kernel.lift_ι f.hom k.hom
            (congrArg Scheme.Modules.EquivariantModule.Hom.hom hk)).symm)))

/-- `Scheme.Modules.EquivariantModule σ` has all kernels, represented by `kernelFork`. -/
instance instHasKernels : HasKernels (Scheme.Modules.EquivariantModule σ) where
  has_limit f := ⟨kernelFork f, isLimitKernelFork f⟩

/-- The forgetful functor `Scheme.Modules.EquivariantModule.forget σ` preserves the kernel of
every equivariant morphism `f`. -/
instance preservesKernel_forget {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    PreservesLimit (parallelPair f 0) (Scheme.Modules.EquivariantModule.forget σ) :=
  preservesLimit_of_preserves_limit_cone (isLimitKernelFork f)
    ((isLimitMapConeForkEquiv' (Scheme.Modules.EquivariantModule.forget σ)
      (KernelFork.condition (kernelFork f))).symm (kernelIsKernel f.hom))

private noncomputable def cokernelIsoAt {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) (g : G) :
    (Scheme.Modules.pullback (σ g).asIso.hom).obj (cokernel f.hom) ≅ cokernel f.hom :=
  let P := Scheme.Modules.pullback (σ g).asIso.hom
  PreservesCokernel.iso P f.hom ≪≫
    cokernel.mapIso (P.map f.hom) f.hom (E.linearization.iso g) (F.linearization.iso g)
      (f.comm g).symm

private lemma π_cokernelIsoAt_hom {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) (g : G) :
    (Scheme.Modules.pullback (σ g).asIso.hom).map (cokernel.π f.hom) ≫
        (cokernelIsoAt f g).hom =
      (F.linearization.iso g).hom ≫ cokernel.π f.hom := by
  simp [cokernelIsoAt]

/-- Canonical $G$-linearization on `cokernel f.hom` induced by equivariance of `f : E ⟶ F`. -/
noncomputable def cokernelLinearization {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    Scheme.Modules.Linearization σ (cokernel f.hom) where
  iso g := cokernelIsoAt f g
  iso_one := by
    let P1 := Scheme.Modules.pullback (σ 1).asIso.hom
    rw [← cancel_epi (P1.map (cokernel.π f.hom)), π_cokernelIsoAt_hom, F.linearization.iso_one]
    have h1 := (Scheme.Modules.pullbackCongr
      (by rw [map_one, Aut.one_asIso]; rfl : (σ 1).asIso.hom = 𝟙 X)).hom.naturality
        (cokernel.π f.hom)
    have h2 := (Scheme.Modules.pullbackId X).hom.naturality (cokernel.π f.hom)
    dsimp only [Functor.id_map] at h2
    simp only [Category.assoc]
    rw [reassoc_of% h1, h2]
  iso_mul g h := by
    let Pgh := Scheme.Modules.pullback (σ (g * h)).asIso.hom
    rw [← cancel_epi (Pgh.map (cokernel.π f.hom)), π_cokernelIsoAt_hom,
      F.linearization.iso_mul g h]
    have h1 := (Scheme.Modules.pullbackCongr
      (by rw [map_mul, Aut.mul_asIso]; rfl :
        (σ (g * h)).asIso.hom = (σ h).asIso.hom ≫ (σ g).asIso.hom)).hom.naturality
          (cokernel.π f.hom)
    have h2 := (Scheme.Modules.pullbackComp (σ h).asIso.hom (σ g).asIso.hom).inv.naturality
      (cokernel.π f.hom)
    dsimp only [Functor.comp_map] at h2
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, ← Functor.map_comp_assoc, π_cokernelIsoAt_hom,
      Functor.map_comp_assoc, π_cokernelIsoAt_hom]

/-- Definitional component isomorphism of `cokernelLinearization f`. -/
theorem cokernelLinearization_iso_def {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) (g : G) :
    let P := Scheme.Modules.pullback (σ g).asIso.hom
    (cokernelLinearization f).iso g =
      PreservesCokernel.iso P f.hom ≪≫
        cokernel.mapIso (P.map f.hom) f.hom (E.linearization.iso g) (F.linearization.iso g)
          (f.comm g).symm := by rfl

/-- Compatibility of `cokernelLinearization f` with `cokernel.π f.hom`. -/
@[simp, grind =] theorem π_cokernelLinearization_iso_hom
    {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) (g : G) :
    (Scheme.Modules.pullback (σ g).asIso.hom).map (cokernel.π f.hom) ≫
        ((cokernelLinearization f).iso g).hom =
      (F.linearization.iso g).hom ≫ cokernel.π f.hom :=
  π_cokernelIsoAt_hom f g

/-- Canonical equivariant cokernel projection `F ⟶ (cokernel f.hom, cokernelLinearization f)`. -/
@[expose] noncomputable def cokernelCoforkπ {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) :
    F ⟶ (⟨cokernel f.hom, cokernelLinearization f⟩ : Scheme.Modules.EquivariantModule σ) :=
  ⟨cokernel.π f.hom, fun g ↦ (π_cokernelLinearization_iso_hom f g).symm⟩

/-- Underlying morphism of `cokernelCoforkπ f`. -/
@[simp, grind =] theorem cokernelCoforkπ_hom {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) :
    (cokernelCoforkπ f).hom = cokernel.π f.hom := by rfl

/-- Explicit cokernel cofork of `f : E ⟶ F` over `cokernel f.hom`. -/
@[expose] noncomputable def cokernelCofork {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) :
    CokernelCofork f :=
  CokernelCofork.ofπ (cokernelCoforkπ f)
    (Scheme.Modules.EquivariantModule.hom_ext (cokernel.condition f.hom))

/-- Definitional characterization of the apex `(cokernelCofork f).pt`. -/
theorem cokernelCofork_pt_def {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    (cokernelCofork f).pt = ⟨cokernel f.hom, cokernelLinearization f⟩ := by rfl

/-- Underlying `X.Modules` object of `(cokernelCofork f).pt`. -/
@[simp, grind =] theorem cokernelCofork_pt_M {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) :
    (cokernelCofork f).pt.M = cokernel f.hom := by rfl

/-- Underlying morphism of the cofork projection `(cokernelCofork f).π`. -/
theorem cokernelCofork_pi_hom {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) :
    (cokernelCofork f).π.hom = cokernel.π f.hom := by rfl

/-- Well-typed underlying morphism of `(cokernelCofork f).π` via `eqToHom`. -/
@[simp, reassoc] theorem cokernelCofork_pi_hom_eq {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) :
    (cokernelCofork f).π.hom = cokernel.π f.hom ≫ eqToHom (cokernelCofork_pt_M f).symm := by rfl

/-- `cokernelCofork f` is a colimit cokernel cocone in `Scheme.Modules.EquivariantModule σ`. -/
noncomputable def isColimitCokernelCofork {E F : Scheme.Modules.EquivariantModule σ}
    (f : E ⟶ F) :
    IsColimit (cokernelCofork f) :=
  CokernelCofork.IsColimit.ofπ (cokernelCoforkπ f)
    (Scheme.Modules.EquivariantModule.hom_ext (cokernel.condition f.hom))
    (fun {W} k hk ↦
      ⟨cokernel.desc f.hom k.hom (congrArg Scheme.Modules.EquivariantModule.Hom.hom hk),
        fun g ↦ by
          rw [← cancel_epi ((Scheme.Modules.pullback (σ g).asIso.hom).map (cokernel.π f.hom)),
            ← Category.assoc, π_cokernelLinearization_iso_hom, Category.assoc, cokernel.π_desc,
            k.comm g, ← Functor.map_comp_assoc, cokernel.π_desc]⟩)
    (fun {_} _ _ ↦ Scheme.Modules.EquivariantModule.hom_ext (cokernel.π_desc _ _ _))
    (fun {_} k hk m hm ↦ Scheme.Modules.EquivariantModule.hom_ext
      (Cofork.IsColimit.hom_ext (cokernelIsCokernel f.hom)
        ((congrArg Scheme.Modules.EquivariantModule.Hom.hom hm).trans
          (cokernel.π_desc f.hom k.hom
            (congrArg Scheme.Modules.EquivariantModule.Hom.hom hk)).symm)))

/-- `Scheme.Modules.EquivariantModule σ` has all cokernels, represented by `cokernelCofork`. -/
instance instHasCokernels : HasCokernels (Scheme.Modules.EquivariantModule σ) where
  has_colimit f := ⟨cokernelCofork f, isColimitCokernelCofork f⟩

/-- The forgetful functor `Scheme.Modules.EquivariantModule.forget σ` preserves the cokernel of
every equivariant morphism `f`. -/
instance preservesCokernel_forget {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    PreservesColimit (parallelPair f 0) (Scheme.Modules.EquivariantModule.forget σ) :=
  preservesColimit_of_preserves_colimit_cocone (isColimitCokernelCofork f)
    ((isColimitMapCoconeCoforkEquiv' (Scheme.Modules.EquivariantModule.forget σ)
      (CokernelCofork.condition (cokernelCofork f))).symm (cokernelIsCokernel f.hom))

/-- The category $\mathrm{Mod}^G(\mathcal{O}_X)$ of $G$-equivariant $\mathcal{O}_X$-modules is
abelian. -/
noncomputable instance instAbelian : Abelian (Scheme.Modules.EquivariantModule σ) := by
  have : ∀ {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F),
      IsIso (Abelian.coimageImageComparison f) := by
    intro E F f
    have hIso :=
      Abelian.PreservesCoimageImageComparison.iso (Scheme.Modules.EquivariantModule.forget σ) f
    have : IsIso ((Scheme.Modules.EquivariantModule.forget σ).map
        (Abelian.coimageImageComparison f)) := by
      rw [Arrow.isIso_iff_isIso_of_isIso hIso.hom]
      infer_instance
    exact isIso_of_reflects_iso _ (Scheme.Modules.EquivariantModule.forget σ)
  exact Abelian.ofCoimageImageComparisonIsIso

/-- The forgetful functor `Scheme.Modules.EquivariantModule.forget σ` preserves homology. -/
instance instPreservesHomologyForget :
    (Scheme.Modules.EquivariantModule.forget σ).PreservesHomology where
  preservesKernels _ _ _ := inferInstance
  preservesCokernels _ _ _ := inferInstance

/-- The forgetful functor `Scheme.Modules.EquivariantModule.forget σ` preserves finite limits. -/
instance instPreservesFiniteLimitsForget :
    PreservesFiniteLimits (Scheme.Modules.EquivariantModule.forget σ) :=
  (Scheme.Modules.EquivariantModule.forget σ).preservesFiniteLimits_of_preservesHomology

/-- The forgetful functor `Scheme.Modules.EquivariantModule.forget σ` preserves finite colimits. -/
instance instPreservesFiniteColimitsForget :
    PreservesFiniteColimits (Scheme.Modules.EquivariantModule.forget σ) :=
  (Scheme.Modules.EquivariantModule.forget σ).preservesFiniteColimits_of_preservesHomology

/-- The forgetful functor `Scheme.Modules.EquivariantModule.forget σ` reflects finite limits. -/
instance instReflectsFiniteLimitsForget :
    ReflectsFiniteLimits (Scheme.Modules.EquivariantModule.forget σ) where
  reflects _ _ _ := reflectsLimitsOfShape_of_reflectsIsomorphisms

/-- The forgetful functor `Scheme.Modules.EquivariantModule.forget σ` reflects finite colimits. -/
instance instReflectsFiniteColimitsForget :
    ReflectsFiniteColimits (Scheme.Modules.EquivariantModule.forget σ) where
  reflects _ _ _ := reflectsColimitsOfShape_of_reflectsIsomorphisms

/-- `Scheme.Modules.EquivariantModule.forget σ` preserves and reflects monomorphisms:
`Mono f ↔ Mono f.hom`. -/
theorem mono_iff_mono_hom {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    Mono f ↔ Mono f.hom :=
  ⟨fun _ ↦ (Scheme.Modules.EquivariantModule.forget σ).map_mono f,
   fun h ↦ (Scheme.Modules.EquivariantModule.forget σ).mono_of_mono_map h⟩

/-- `Scheme.Modules.EquivariantModule.forget σ` preserves and reflects epimorphisms:
`Epi f ↔ Epi f.hom`. -/
theorem epi_iff_epi_hom {E F : Scheme.Modules.EquivariantModule σ} (f : E ⟶ F) :
    Epi f ↔ Epi f.hom :=
  ⟨fun _ ↦ (Scheme.Modules.EquivariantModule.forget σ).map_epi f,
   fun h ↦ (Scheme.Modules.EquivariantModule.forget σ).epi_of_epi_map h⟩

/-- `Scheme.Modules.EquivariantModule.forget σ` preserves and reflects exactness of short
complexes. -/
theorem exact_map_forget_iff (S : ShortComplex (Scheme.Modules.EquivariantModule σ)) :
    (S.map (Scheme.Modules.EquivariantModule.forget σ)).Exact ↔ S.Exact :=
  ⟨(Scheme.Modules.EquivariantModule.forget σ).reflects_exact_of_faithful S,
   fun h ↦ h.map (Scheme.Modules.EquivariantModule.forget σ)⟩

/-- `Scheme.Modules.EquivariantModule.forget σ` preserves and reflects short exact sequences. -/
theorem shortExact_map_forget_iff (S : ShortComplex (Scheme.Modules.EquivariantModule σ)) :
    (S.map (Scheme.Modules.EquivariantModule.forget σ)).ShortExact ↔ S.ShortExact :=
  ⟨fun h ↦ { exact := (exact_map_forget_iff S).mp h.exact
             mono_f := (mono_iff_mono_hom S.f).mpr h.mono_f
             epi_g := (epi_iff_epi_hom S.g).mpr h.epi_g },
   fun h ↦ by
     have hmono : Mono S.f.hom := (mono_iff_mono_hom S.f).mp h.mono_f
     have hepi : Epi S.g.hom := (epi_iff_epi_hom S.g).mp h.epi_g
     exact { exact := h.exact.map (Scheme.Modules.EquivariantModule.forget σ),
             mono_f := hmono, epi_g := hepi }⟩

end EquivariantModule
end AbelianStructure

/-! ### Invertible-Sheaf Compatibility and Fully Faithful Embedding -/
section InvertibleCompatibility

universe u v
variable {X : Scheme.{u}} {G : Type v} [Group G]

namespace Linearization

/-- Canonical identity equivalence between $\mathcal{O}_X$-module $G$-linearizations on `L.obj`
and `InvertibleSheaf.Linearization σ L`. -/
@[expose] def equivInvertibleSheafLinearization (σ : G →* Aut X) (L : InvertibleSheaf X) :
    Scheme.Modules.Linearization σ L.obj ≃ InvertibleSheaf.Linearization σ L :=
  Equiv.refl _

/-- Definitional application of `equivInvertibleSheafLinearization σ L`. -/
theorem equivInvertibleSheafLinearization_apply_def (σ : G →* Aut X) (L : InvertibleSheaf X)
    (Φ : Scheme.Modules.Linearization σ L.obj) :
    equivInvertibleSheafLinearization σ L Φ = Φ := by rfl

/-- Component isomorphism of `equivInvertibleSheafLinearization σ L Φ`. -/
@[simp, grind =] theorem equivInvertibleSheafLinearization_apply_iso (σ : G →* Aut X)
    (L : InvertibleSheaf X) (Φ : Scheme.Modules.Linearization σ L.obj) (g : G) :
    (equivInvertibleSheafLinearization σ L Φ).iso g = Φ.iso g := by rfl

/-- Component isomorphism of `(equivInvertibleSheafLinearization σ L).symm Ψ`. -/
@[simp, grind =] theorem equivInvertibleSheafLinearization_symm_apply_iso (σ : G →* Aut X)
    (L : InvertibleSheaf X) (Ψ : InvertibleSheaf.Linearization σ L) (g : G) :
    ((equivInvertibleSheafLinearization σ L).symm Ψ).iso g = Ψ.iso g := by rfl

end Linearization

namespace EquivariantModule

variable {σ : G →* Aut X}

/-- Canonical embedding functor
`LinearizedInvertibleSheaf σ ⥤ Scheme.Modules.EquivariantModule σ`. -/
@[expose] def fromLinearizedInvertibleSheaf (σ : G →* Aut X) :
    LinearizedInvertibleSheaf σ ⥤ Scheme.Modules.EquivariantModule σ where
  obj L := L.toEquivariantModule
  map α := ⟨α.hom, α.comm⟩
  map_id _ := Scheme.Modules.EquivariantModule.hom_ext rfl
  map_comp _ _ := Scheme.Modules.EquivariantModule.hom_ext rfl

/-- Definitional object action of `fromLinearizedInvertibleSheaf σ`. -/
theorem fromLinearizedInvertibleSheaf_obj_def (L : LinearizedInvertibleSheaf σ) :
    (fromLinearizedInvertibleSheaf σ).obj L = L.toEquivariantModule := by rfl

/-- Underlying `X.Modules` object of `(fromLinearizedInvertibleSheaf σ).obj L`. -/
@[simp, grind =] theorem fromLinearizedInvertibleSheaf_obj_M (L : LinearizedInvertibleSheaf σ) :
    ((fromLinearizedInvertibleSheaf σ).obj L).M = L.sheaf.obj := by rfl

/-- Underlying morphism of `(fromLinearizedInvertibleSheaf σ).map α`. -/
theorem fromLinearizedInvertibleSheaf_map_hom
    {L K : LinearizedInvertibleSheaf σ} (α : L ⟶ K) :
    ((fromLinearizedInvertibleSheaf σ).map α).hom = α.hom := by rfl

/-- Well-typed underlying morphism of `(fromLinearizedInvertibleSheaf σ).map α` via
`eqToHom`. -/
@[simp, reassoc] theorem fromLinearizedInvertibleSheaf_map_hom_eq
    {L K : LinearizedInvertibleSheaf σ} (α : L ⟶ K) :
    ((fromLinearizedInvertibleSheaf σ).map α).hom =
      eqToHom (fromLinearizedInvertibleSheaf_obj_M L) ≫
        α.hom ≫ eqToHom (fromLinearizedInvertibleSheaf_obj_M K).symm := by rfl

/-- Explicit `FullyFaithful` witness for `fromLinearizedInvertibleSheaf σ`. -/
def fromLinearizedInvertibleSheafFullyFaithful (σ : G →* Aut X) :
    (fromLinearizedInvertibleSheaf σ).FullyFaithful where
  preimage α := ⟨α.hom, α.comm⟩
  map_preimage _ := Scheme.Modules.EquivariantModule.hom_ext rfl
  preimage_map _ := LinearizedInvertibleSheaf.hom_ext rfl

/-- Underlying morphism of the preimage under `fromLinearizedInvertibleSheafFullyFaithful σ`. -/
theorem fromLinearizedInvertibleSheafFullyFaithful_preimage_hom
    {L K : LinearizedInvertibleSheaf σ}
    (α : (fromLinearizedInvertibleSheaf σ).obj L ⟶ (fromLinearizedInvertibleSheaf σ).obj K) :
    ((fromLinearizedInvertibleSheafFullyFaithful σ).preimage α).hom = α.hom := by rfl

/-- Well-typed underlying morphism of the preimage under
`fromLinearizedInvertibleSheafFullyFaithful σ` via `eqToHom`. -/
@[simp, reassoc] theorem fromLinearizedInvertibleSheafFullyFaithful_preimage_hom_eq
    {L K : LinearizedInvertibleSheaf σ}
    (α : (fromLinearizedInvertibleSheaf σ).obj L ⟶
      (fromLinearizedInvertibleSheaf σ).obj K) :
    ((fromLinearizedInvertibleSheafFullyFaithful σ).preimage α).hom =
      eqToHom (fromLinearizedInvertibleSheaf_obj_M L).symm ≫
        α.hom ≫ eqToHom (fromLinearizedInvertibleSheaf_obj_M K) := by rfl

/-- The embedding `fromLinearizedInvertibleSheaf σ` is full. -/
instance instFullFromLinearizedInvertibleSheaf (σ : G →* Aut X) :
    (fromLinearizedInvertibleSheaf σ).Full :=
  (fromLinearizedInvertibleSheafFullyFaithful σ).full

/-- The embedding `fromLinearizedInvertibleSheaf σ` is faithful. -/
instance instFaithfulFromLinearizedInvertibleSheaf (σ : G →* Aut X) :
    (fromLinearizedInvertibleSheaf σ).Faithful :=
  (fromLinearizedInvertibleSheafFullyFaithful σ).faithful

end EquivariantModule
end InvertibleCompatibility

/-! ### Concrete Additive Translation Witness on $\mathbb{A}^1_K = \mathrm{Spec}\,K[X]$ -/
section AffineLineWitness

universe u
variable (K : Type u) [CommRing K]

/-- Additive translation action of `Multiplicative K` on `K[X]` sending `P(X) ↦ P(X + c)`. -/
@[instance_reducible]
noncomputable def polynomialTranslationMulSemiringAction :
    MulSemiringAction (Multiplicative K) K[X] where
  smul c P := P.comp (Polynomial.X + Polynomial.C c.toAdd)
  one_smul p := show p.comp (Polynomial.X + Polynomial.C (1 : Multiplicative K).toAdd) = p by simp
  mul_smul c₁ c₂ p := show p.comp (Polynomial.X + Polynomial.C (c₁ * c₂).toAdd) =
      (p.comp (Polynomial.X + Polynomial.C c₂.toAdd)).comp
        (Polynomial.X + Polynomial.C c₁.toAdd) by
    rw [Polynomial.comp_assoc]; congr 1; simp [add_assoc, add_comm (Polynomial.C c₁.toAdd)]
  smul_zero c := show (0 : K[X]).comp (Polynomial.X + Polynomial.C c.toAdd) = 0 by simp
  smul_add c p q := show (p + q).comp _ = p.comp _ + q.comp _ by simp
  smul_one c := show (1 : K[X]).comp (Polynomial.X + Polynomial.C c.toAdd) = 1 by simp
  smul_mul c p q := show (p * q).comp _ = p.comp _ * q.comp _ by simp

/-- Explicit formula for `polynomialTranslationMulSemiringAction K`: `c • P = P(X + c)`. -/
theorem polynomialTranslationMulSemiringAction_smul_def (c : Multiplicative K) (P : K[X]) :
    let _ := polynomialTranslationMulSemiringAction K
    c • P = P.comp (Polynomial.X + Polynomial.C c.toAdd) := by rfl

/-- Action of `polynomialTranslationMulSemiringAction K` on the indeterminate `X`. -/
@[simp] theorem polynomialTranslation_smul_X (c : Multiplicative K) :
    let _ := polynomialTranslationMulSemiringAction K
    c • (Polynomial.X : K[X]) = Polynomial.X + Polynomial.C c.toAdd := by
  dsimp only
  let _ := polynomialTranslationMulSemiringAction K
  rw [polynomialTranslationMulSemiringAction_smul_def]
  exact Polynomial.X_comp

/-- Constant polynomials are fixed by `polynomialTranslationMulSemiringAction K`. -/
@[simp] theorem polynomialTranslation_smul_C (c : Multiplicative K) (a : K) :
    let _ := polynomialTranslationMulSemiringAction K
    c • Polynomial.C a = Polynomial.C a := by
  dsimp only
  let _ := polynomialTranslationMulSemiringAction K
  rw [polynomialTranslationMulSemiringAction_smul_def]
  exact Polynomial.C_comp

/-- Geometric additive translation action of `Multiplicative K` on $\mathbb{A}^1_K =
\mathrm{Spec}\,K[X]$ induced via `TauCeti.AffineInvariantQuotient.specAction`. -/
noncomputable def affineLineTranslationAction :
    Multiplicative K →* Aut (Spec (.of K[X])) :=
  let _ := polynomialTranslationMulSemiringAction K
  TauCeti.AffineInvariantQuotient.specAction K[X] (Multiplicative K)

/-- Definitional characterization of `affineLineTranslationAction K`. -/
theorem affineLineTranslationAction_def :
    affineLineTranslationAction K =
      let _ := polynomialTranslationMulSemiringAction K
      TauCeti.AffineInvariantQuotient.specAction K[X] (Multiplicative K) := by rfl

/-- Underlying scheme morphism of `affineLineTranslationAction K c`. -/
@[simp] theorem affineLineTranslationAction_asIso_hom (c : Multiplicative K) :
    ((affineLineTranslationAction K c).asIso.hom : Spec (.of K[X]) ⟶ Spec (.of K[X])) =
      let _ := polynomialTranslationMulSemiringAction K
      TauCeti.AffineInvariantQuotient.specComap K[X] (Multiplicative K) c⁻¹ := by
  dsimp only
  let _ := polynomialTranslationMulSemiringAction K
  rw [affineLineTranslationAction_def, TauCeti.AffineInvariantQuotient.specAction_asIso_hom]

/-- Structure sheaf $\mathcal{O}_{\mathbb{A}^1_K}$ equipped with its canonical
`Multiplicative K`-equivariant module structure under additive translation. -/
@[expose] noncomputable def affineLineEquivariantStructureSheaf :
    Scheme.Modules.EquivariantModule (affineLineTranslationAction K) :=
  Scheme.Modules.EquivariantModule.unit (affineLineTranslationAction K)

/-- Definitional characterization of `affineLineEquivariantStructureSheaf K`. -/
theorem affineLineEquivariantStructureSheaf_def :
    affineLineEquivariantStructureSheaf K =
      Scheme.Modules.EquivariantModule.unit (affineLineTranslationAction K) := by rfl

/-- Underlying `Modules` object of `affineLineEquivariantStructureSheaf K`. -/
@[simp, grind =] theorem affineLineEquivariantStructureSheaf_M :
    (affineLineEquivariantStructureSheaf K).M = 𝟙_ (Spec (.of K[X])).Modules := by rfl

/-- Under `Scheme.ΓSpecIso (.of K[X])`, the global section action of `affineLineTranslationAction K`
on $\Gamma(\mathbb{A}^1_K, \mathcal{O}_{\mathbb{A}^1_K})$ sends $P(X) \mapsto P(X + c)$. -/
theorem affineLineTranslation_globalSections_smul (c : Multiplicative K) (P : K[X]) :
    let _ := Scheme.sectionsMulSemiringAction (affineLineTranslationAction K)
      (Scheme.Opens.IsInvariant.top (affineLineTranslationAction K))
    (Scheme.ΓSpecIso (.of K[X])).hom.hom (c • (Scheme.ΓSpecIso (.of K[X])).inv.hom P) =
      P.comp (Polynomial.X + Polynomial.C c.toAdd) := by
  dsimp only
  let _ := polynomialTranslationMulSemiringAction K
  rw [Scheme.sectionsMulSemiringAction_top]
  let _ := Scheme.globalSectionsMulSemiringAction (affineLineTranslationAction K)
  rw [Scheme.globalSectionsMulSemiringAction_smul_def]
  have hhom : (affineLineTranslationAction K c⁻¹).asIso.hom =
      Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom (Multiplicative K) K[X] c)) := by
    rw [affineLineTranslationAction_asIso_hom, inv_inv,
      TauCeti.AffineInvariantQuotient.specComap_def]
  have hnat := Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (MulSemiringAction.toRingHom (Multiplicative K) K[X] c))
  have happ := congrArg (fun φ : Γ(Spec (.of K[X]), ⊤) ⟶ .of K[X] ↦
    φ.hom ((Scheme.ΓSpecIso (.of K[X])).inv.hom P)) hnat
  have hcongr : ((affineLineTranslationAction K c⁻¹).asIso.hom.appTop).hom
      ((Scheme.ΓSpecIso (.of K[X])).inv.hom P) =
      ((Spec.map (CommRingCat.ofHom
        (MulSemiringAction.toRingHom (Multiplicative K) K[X] c))).appTop).hom
      ((Scheme.ΓSpecIso (.of K[X])).inv.hom P) := by rw [hhom]
  rw [hcongr]
  have happ' : ((Scheme.ΓSpecIso (.of K[X])).hom.hom
      (((Spec.map (CommRingCat.ofHom
        (MulSemiringAction.toRingHom (Multiplicative K) K[X] c))).appTop).hom
        ((Scheme.ΓSpecIso (.of K[X])).inv.hom P))) =
      (MulSemiringAction.toRingHom (Multiplicative K) K[X] c)
        ((Scheme.ΓSpecIso (.of K[X])).hom.hom ((Scheme.ΓSpecIso (.of K[X])).inv.hom P)) := happ
  rw [happ']
  have hid : (Scheme.ΓSpecIso (.of K[X])).hom.hom ((Scheme.ΓSpecIso (.of K[X])).inv.hom P) = P :=
    congrArg (fun φ : CommRingCat.of K[X] ⟶ .of K[X] ↦ φ.hom P)
      (Scheme.ΓSpecIso (.of K[X])).inv_hom_id
  rw [hid]; rfl

/-- Non-vacuity witness: over any nontrivial commutative ring `K`, `Spec (.of K[X])` is
nontrivial. -/
scoped instance instNontrivialSpecPolynomial [Nontrivial K] : Nontrivial (Spec (.of K[X])) := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal K
  let p0 : PrimeSpectrum K[X] := PrimeSpectrum.comap (Polynomial.evalRingHom 0) ⟨𝔪, h𝔪.isPrime⟩
  let p1 : PrimeSpectrum K[X] := PrimeSpectrum.comap (Polynomial.evalRingHom 1) ⟨𝔪, h𝔪.isPrime⟩
  refine ⟨p0, p1, fun h ↦ ?_⟩
  have hX0 : (Polynomial.X : K[X]) ∈ p0.asIdeal := by
    change Polynomial.eval 0 Polynomial.X ∈ 𝔪; simp [zero_mem]
  have hX1 : (Polynomial.X : K[X]) ∈ p1.asIdeal := by rwa [← h]
  have h1m : (1 : K) ∈ 𝔪 := by change Polynomial.eval 1 Polynomial.X ∈ 𝔪 at hX1; simpa using hX1
  exact h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1m isUnit_one)

/-- Over `[Nontrivial K]`, unit translation `Multiplicative.ofAdd (1 : K)` acts nontrivially on
`X : K[X]` (`X + 1 ≠ X`). -/
theorem affineLineTranslation_smul_X_ne_X [Nontrivial K] :
    let _ := polynomialTranslationMulSemiringAction K
    Multiplicative.ofAdd (1 : K) • (Polynomial.X : K[X]) ≠ Polynomial.X := by
  dsimp only
  let _ := polynomialTranslationMulSemiringAction K
  rw [polynomialTranslationMulSemiringAction_smul_def, Polynomial.X_comp, toAdd_ofAdd, map_one]
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  simp at h0

private lemma globalSection_X_not_fixed [Nontrivial K]
    (hr : let _ := Scheme.sectionsMulSemiringAction (affineLineTranslationAction K)
            (Scheme.Opens.IsInvariant.top (affineLineTranslationAction K))
          Multiplicative.ofAdd (1 : K) • (Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X =
            (Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X) : False := by
  have hhom := congrArg (Scheme.ΓSpecIso (.of K[X])).hom.hom hr
  rw [affineLineTranslation_globalSections_smul] at hhom
  have hid : (Scheme.ΓSpecIso (.of K[X])).hom.hom
      ((Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X) = Polynomial.X :=
    congrArg (fun φ : CommRingCat.of K[X] ⟶ .of K[X] ↦ φ.hom Polynomial.X)
      (Scheme.ΓSpecIso (.of K[X])).inv_hom_id
  rw [hid] at hhom
  exact affineLineTranslation_smul_X_ne_X K (by
    let _ := polynomialTranslationMulSemiringAction K
    rwa [polynomialTranslationMulSemiringAction_smul_def])

/-- Over `[Nontrivial K]`, `Multiplicative.ofAdd (1 : K)` acts nontrivially on global sections of
`affineLineEquivariantStructureSheaf K`. -/
theorem affineLineEquivariantStructureSheaf_globalSections_nontrivial [Nontrivial K] :
    let _ := (affineLineEquivariantStructureSheaf K).sectionsDistribMulAction
      (Scheme.Opens.IsInvariant.top (affineLineTranslationAction K))
    ∃ s : Γ((affineLineEquivariantStructureSheaf K).M, ⊤),
      Multiplicative.ofAdd (1 : K) • s ≠ s := by
  dsimp only
  let _ := Scheme.sectionsMulSemiringAction (affineLineTranslationAction K)
    (Scheme.Opens.IsInvariant.top (affineLineTranslationAction K))
  let _ := (Scheme.Modules.EquivariantModule.unit
    (affineLineTranslationAction K)).sectionsDistribMulAction
      (Scheme.Opens.IsInvariant.top (affineLineTranslationAction K))
  let rX : Γ(Spec (.of K[X]), ⊤) := (Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X
  refine ⟨Scheme.Modules.EquivariantModule.unitSectionsLinearEquiv
    (affineLineTranslationAction K) ⊤ rX, fun h ↦ ?_⟩
  have hsmul := Scheme.Modules.EquivariantModule.unit_sectionsDistribMulAction_smul
    (Scheme.Opens.IsInvariant.top (affineLineTranslationAction K))
    (Multiplicative.ofAdd (1 : K)) rX
  exact globalSection_X_not_fixed K
    ((Scheme.Modules.EquivariantModule.unitSectionsLinearEquiv
      (affineLineTranslationAction K) ⊤).injective (hsmul.symm.trans h))

private lemma taylor_one_fixed_iff [IsAddTorsionFree K] (P : K[X]) :
    P.comp (Polynomial.X + Polynomial.C (1 : K)) = P ↔
      P ∈ RingHom.range (Polynomial.C : K →+* K[X]) := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ by subst ha; exact Polynomial.C_comp⟩
  rw [RingHom.mem_range, ← Polynomial.natDegree_eq_zero]
  by_contra hd
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have ht : (Polynomial.taylor (1 : K) P).coeff m = P.coeff m :=
    congrArg (fun Q ↦ Q.coeff m) (by rwa [Polynomial.taylor_apply] : Polynomial.taylor 1 P = P)
  have hdeg : (Polynomial.hasseDeriv m P).natDegree < 2 := by
    calc (Polynomial.hasseDeriv m P).natDegree ≤ P.natDegree - m :=
          Polynomial.natDegree_hasseDeriv_le P m
      _ < 2 := by omega
  rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ,
    Finset.sum_range_one] at ht
  simp only [pow_zero, mul_one, pow_one, Polynomial.hasseDeriv_coeff, zero_add,
    Nat.add_comm 1 m, Nat.choose_self, Nat.cast_one, one_mul, Nat.choose_succ_self_right] at ht
  have hlead_zero : (m + 1) • P.leadingCoeff = 0 := by
    rw [Polynomial.leadingCoeff, hm, Nat.succ_eq_add_one, nsmul_eq_mul]
    exact add_eq_left.mp ht
  exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ hd (by simp [h0]))
    ((nsmul_eq_zero_iff_right (Nat.succ_ne_zero m)).mp hlead_zero)

/-- Over `[IsAddTorsionFree K]`, the invariant subring of `K[X]` under additive translation
`Multiplicative K` equals the subring of constant polynomials `K = range C`. -/
theorem fixedPoints_polynomialTranslation_eq_range_C [IsAddTorsionFree K] :
    let _ := polynomialTranslationMulSemiringAction K
    FixedPoints.subring K[X] (Multiplicative K) = RingHom.range (Polynomial.C : K →+* K[X]) := by
  let _ := polynomialTranslationMulSemiringAction K
  ext P
  refine ⟨fun hP ↦ ?_, fun ⟨a, ha⟩ _ ↦ by subst ha; exact Polynomial.C_comp⟩
  have h1 : Multiplicative.ofAdd (1 : K) • P = P := hP (Multiplicative.ofAdd (1 : K))
  rw [polynomialTranslationMulSemiringAction_smul_def, toAdd_ofAdd] at h1
  exact (taylor_one_fixed_iff K P).mp h1

/-- Over `[Nontrivial K]`, the invariant subring of `K[X]` under additive translation is strictly
contained in `K[X]` ($K[X]^K \subsetneq K[X]$). -/
theorem fixedPoints_polynomialTranslation_lt_top [Nontrivial K] :
    let _ := polynomialTranslationMulSemiringAction K
    FixedPoints.subring K[X] (Multiplicative K) < ⊤ := by
  let _ := polynomialTranslationMulSemiringAction K
  rw [lt_top_iff_ne_top]
  intro htop
  have hX : (Polynomial.X : K[X]) ∈ FixedPoints.subring K[X] (Multiplicative K) := by
    rw [htop]; trivial
  exact affineLineTranslation_smul_X_ne_X K (hX (Multiplicative.ofAdd (1 : K)))

/-- Over `[Nontrivial K]`, the invariant global-section subring
$\Gamma(\mathbb{A}^1_K, \mathcal{O}_{\mathbb{A}^1_K})^K$ is strictly contained in
$\Gamma(\mathbb{A}^1_K, \mathcal{O}_{\mathbb{A}^1_K})$. -/
theorem fixedPoints_affineLineGlobalSections_lt_top [Nontrivial K] :
    let _ := Scheme.sectionsMulSemiringAction (affineLineTranslationAction K)
      (Scheme.Opens.IsInvariant.top (affineLineTranslationAction K))
    FixedPoints.subring Γ(Spec (.of K[X]), ⊤) (Multiplicative K) < ⊤ := by
  dsimp only
  let _ := Scheme.sectionsMulSemiringAction (affineLineTranslationAction K)
    (Scheme.Opens.IsInvariant.top (affineLineTranslationAction K))
  rw [lt_top_iff_ne_top]
  intro htop
  let rX : Γ(Spec (.of K[X]), ⊤) := (Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X
  have hrX : rX ∈ FixedPoints.subring Γ(Spec (.of K[X]), ⊤) (Multiplicative K) := by
    rw [htop]; trivial
  exact globalSection_X_not_fixed K (hrX (Multiplicative.ofAdd (1 : K)))

end AffineLineWitness
end PaperLib.AlgebraicGeometry.Scheme.Modules
