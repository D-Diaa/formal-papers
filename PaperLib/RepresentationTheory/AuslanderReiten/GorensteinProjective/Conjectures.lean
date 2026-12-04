/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.AuslanderReiten.GorensteinProjective.Defs
public import TauCeti.RingTheory.GlobalDimension

import PaperLib.RepresentationTheory.AuslanderReiten.GorensteinProjective.Duality
import PaperLib.RepresentationTheory.AuslanderReiten.GorensteinProjective.Syzygy
import PaperLib.RingTheory.QuasiFrobenius.Nakayama
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.Algebra.Homology.GorensteinProjective.Presentation
import TauCeti.Algebra.Homology.GorensteinProjective.Projective
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.RingTheory.Idempotents.Primitive.Top
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# The Auslander–Reiten and Gorenstein Projective Conjectures

This module introduces canonical `Prop` formulations of the Auslander–Reiten conjecture and the
Gorenstein projective conjecture, together with symmetry, CM-finiteness criteria, and Zhang's
theorem proving the Gorenstein projective conjecture for CM-finite Artinian rings, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Open homological conjectures**:
   `PaperLib.AuslanderReitenConjectureOn`, `PaperLib.AuslanderReitenConjecture`,
   `PaperLib.GorensteinProjectiveConjectureOn`, and `PaperLib.GorensteinProjectiveConjecture`, along
   with the unconditional implications
   `PaperLib.AuslanderReitenConjectureOn.gorensteinProjectiveConjectureOn` and
   `PaperLib.AuslanderReitenConjecture.gorensteinProjectiveConjecture`.
2. **Left–right symmetry of the Gorenstein projective conjecture**:
   `PaperLib.IsGorensteinProjective.projective_opDual_iff` and
   `PaperLib.gorensteinProjectiveConjectureOn_mulOpposite_iff` over any ring `A`.
3. **CM-finiteness from finite global dimension or trivial maximal `n`-orthogonal
   subcategories**:
   `PaperLib.IsGorensteinProjective.projective_of_hasProjectiveDimensionLE`,
   `PaperLib.IsGorensteinProjective.projective_of_globalDimension_le`,
   `PaperLib.isCMFinite_of_globalDimension_le`, `PaperLib.isCMFinite_of_globalDimension_lt_top`, and
   `PaperLib.isCMFinite_of_isMaximalNOrthogonal_trivial`.
4. **Gorenstein projective conjecture for CM-finite Artinian rings**:
   `PaperLib.IsCMFinite.gorensteinProjectiveConjectureOn` over `[IsArtinianRing A]`
   `[IsArtinianRing Aᵐᵒᵖ]`, together with
   `PaperLib.IsCMFinite.projective_iff_isGorensteinProjective`
   for modules satisfying $\mathrm{Ext}^{>0}_A(M, M \oplus A) = 0$.

## Main declarations

* `PaperLib.AuslanderReitenConjectureOn`, `PaperLib.AuslanderReitenConjecture`,
  `PaperLib.GorensteinProjectiveConjectureOn`, `PaperLib.GorensteinProjectiveConjecture`,
  `PaperLib.AuslanderReitenConjectureOn.gorensteinProjectiveConjectureOn`,
  `PaperLib.AuslanderReitenConjecture.gorensteinProjectiveConjecture`.
* `PaperLib.IsGorensteinProjective.projective_opDual_iff`,
  `PaperLib.IsGorensteinProjective.projective_unopDual_iff`,
  `PaperLib.gorensteinProjectiveConjectureOn_mulOpposite_iff`.
* `PaperLib.IsGorensteinProjective.projective_of_hasProjectiveDimensionLE`,
  `PaperLib.IsGorensteinProjective.projective_of_globalDimension_le`,
  `PaperLib.isCMFinite_of_globalDimension_le`, `PaperLib.isCMFinite_of_globalDimension_lt_top`,
  `PaperLib.isCMFinite_of_isMaximalNOrthogonal_trivial`.
* `PaperLib.IsCMFinite.gorensteinProjectiveConjectureOn`,
  `PaperLib.IsCMFinite.projective_iff_isGorensteinProjective`.

## References

* M. Auslander and I. Reiten, *On a generalized version of the Nakayama conjecture*,
  Proc. Amer. Math. Soc. **52** (1975), 69–74, `doi:10.1090/s0002-9939-1975-0389977-6`.
* R. Luo and Z. Huang, *When are torsionless modules projective?*, J. Algebra **320** (2008),
  2156–2164, `doi:10.1016/j.jalgebra.2008.04.027`.
* P. Zhang, *Gorenstein-projective modules and symmetric recollements*, J. Algebra (2013),
  `doi:10.1016/j.jalgebra.2013.05.008`.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge Studies in Advanced Mathematics **36**, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511623608`, ISBN 978-0-521-41134-9.
* E. E. Enochs and O. M. G. Jenda, *Relative Homological Algebra*, Walter de Gruyter, 2000,
  `doi:10.1515/9783110803662`.

## Tags

Auslander–Reiten conjecture, Gorenstein projective conjecture, Gorenstein projective module,
Cohen–Macaulay finite, global dimension, maximal orthogonal subcategory
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti

universe v u

namespace PaperLib

/-! ### 1. Open Homological Conjectures -/

section OpenConjectures

/-- **Auslander–Reiten conjecture for a ring `A`** (Auslander–Reiten 1975, *On a generalized
version of Nakayama conjecture*, Proc. Amer. Math. Soc. 52, 69–74): every finitely generated left
`A`-module `M` satisfying $\mathrm{Ext}^i_A(M \oplus A, M \oplus A) = 0$ for all $i \ge 1$ is
projective. -/
def AuslanderReitenConjectureOn (A : Type u) [Ring A] : Prop :=
  ∀ M : ModuleCat.{u} A, Module.Finite A M →
    (∀ (k : ℕ) (e : Ext.{u} (M ⊞ ModuleCat.of A A) (M ⊞ ModuleCat.of A A) (k + 1)), e = 0) →
      Projective M

/-- Definitional equation for `PaperLib.AuslanderReitenConjectureOn`. -/
theorem auslanderReitenConjectureOn_def (A : Type u) [Ring A] :
    AuslanderReitenConjectureOn A =
      (∀ M : ModuleCat.{u} A, Module.Finite A M →
        (∀ (k : ℕ) (e : Ext.{u} (M ⊞ ModuleCat.of A A) (M ⊞ ModuleCat.of A A) (k + 1)),
          e = 0) → Projective M) := by
  rw [AuslanderReitenConjectureOn]

/-- Unfolding characterization for `PaperLib.AuslanderReitenConjectureOn`. -/
@[grind =]
theorem auslanderReitenConjectureOn_iff (A : Type u) [Ring A] :
    AuslanderReitenConjectureOn A ↔
      ∀ M : ModuleCat.{u} A, Module.Finite A M →
        (∀ (k : ℕ) (e : Ext.{u} (M ⊞ ModuleCat.of A A) (M ⊞ ModuleCat.of A A) (k + 1)),
          e = 0) → Projective M :=
  Iff.of_eq (auslanderReitenConjectureOn_def A)

/-- Characterization of `PaperLib.AuslanderReitenConjectureOn` in terms of
`IsSelfOrthogonal`. -/
theorem auslanderReitenConjectureOn_iff_isSelfOrthogonal (A : Type u) [Ring A] :
    AuslanderReitenConjectureOn A ↔
      ∀ M : ModuleCat.{u} A, Module.Finite A M →
        IsSelfOrthogonal (M ⊞ ModuleCat.of A A) → Projective M := by
  simp only [auslanderReitenConjectureOn_iff, isSelfOrthogonal_iff.{u}]

/-- **Global Auslander–Reiten conjecture** (Auslander–Reiten 1975): every Artin `R`-algebra `A`
over a commutative Artinian ring `R` satisfies `PaperLib.AuslanderReitenConjectureOn A`. -/
def AuslanderReitenConjecture : Prop :=
  ∀ (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A],
    AuslanderReitenConjectureOn A

/-- Definitional equation for `PaperLib.AuslanderReitenConjecture`. -/
theorem auslanderReitenConjecture_def :
    AuslanderReitenConjecture.{v, u} =
      (∀ (R : Type v) [CommRing R] [IsArtinianRing R]
        (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A],
        AuslanderReitenConjectureOn A) := by
  rw [AuslanderReitenConjecture]

/-- Unfolding characterization for `PaperLib.AuslanderReitenConjecture`. -/
@[grind =]
theorem auslanderReitenConjecture_iff :
    AuslanderReitenConjecture.{v, u} ↔
      ∀ (R : Type v) [CommRing R] [IsArtinianRing R]
        (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A],
        AuslanderReitenConjectureOn A :=
  Iff.of_eq auslanderReitenConjecture_def.{v, u}

/-- **Gorenstein projective conjecture for a ring `A`** (Luo–Huang 2008, *When are torsionless
modules projective?*, J. Algebra 320, 2156–2164): a finitely generated Gorenstein projective
`A`-module `M` is projective if and only if $\mathrm{Ext}^i_A(M, M) = 0$ for all $i \ge 1$. -/
def GorensteinProjectiveConjectureOn (A : Type u) [Ring A] : Prop :=
  ∀ M : ModuleCat.{u} A, IsGorensteinProjective A M →
    (Projective M ↔ ∀ (k : ℕ) (e : Ext.{u} M M (k + 1)), e = 0)

/-- Definitional equation for `PaperLib.GorensteinProjectiveConjectureOn`. -/
theorem gorensteinProjectiveConjectureOn_def (A : Type u) [Ring A] :
    GorensteinProjectiveConjectureOn A =
      (∀ M : ModuleCat.{u} A, IsGorensteinProjective A M →
        (Projective M ↔ ∀ (k : ℕ) (e : Ext.{u} M M (k + 1)), e = 0)) := by
  rw [GorensteinProjectiveConjectureOn]

/-- Unfolding characterization for `PaperLib.GorensteinProjectiveConjectureOn`. -/
@[grind =]
theorem gorensteinProjectiveConjectureOn_iff (A : Type u) [Ring A] :
    GorensteinProjectiveConjectureOn A ↔
      ∀ M : ModuleCat.{u} A, IsGorensteinProjective A M →
        (Projective M ↔ ∀ (k : ℕ) (e : Ext.{u} M M (k + 1)), e = 0) :=
  Iff.of_eq (gorensteinProjectiveConjectureOn_def A)

/-- Characterization of `PaperLib.GorensteinProjectiveConjectureOn` in terms of
`IsSelfOrthogonal`. -/
theorem gorensteinProjectiveConjectureOn_iff_isSelfOrthogonal (A : Type u) [Ring A] :
    GorensteinProjectiveConjectureOn A ↔
      ∀ M : ModuleCat.{u} A, IsGorensteinProjective A M → (Projective M ↔ IsSelfOrthogonal M) := by
  simp only [gorensteinProjectiveConjectureOn_iff, isSelfOrthogonal_iff.{u}]

/-- One-way characterization of `PaperLib.GorensteinProjectiveConjectureOn`: the forward
implication `Projective M → IsSelfOrthogonal M` holds unconditionally. -/
theorem gorensteinProjectiveConjectureOn_iff_projective_of_isSelfOrthogonal (A : Type u) [Ring A] :
    GorensteinProjectiveConjectureOn A ↔
      ∀ M : ModuleCat.{u} A, IsGorensteinProjective A M → IsSelfOrthogonal M → Projective M := by
  rw [gorensteinProjectiveConjectureOn_iff_isSelfOrthogonal]
  refine forall₂_congr fun M _ ↦ ⟨fun h hself ↦ h.mpr hself, fun h ↦ ?_⟩
  exact ⟨fun _ ↦ IsSelfOrthogonal.of_projective M, h⟩

/-- **Global Gorenstein projective conjecture** (Luo–Huang 2008): every Artin `R`-algebra `A` over
a commutative Artinian ring `R` satisfies `PaperLib.GorensteinProjectiveConjectureOn A`. -/
def GorensteinProjectiveConjecture : Prop :=
  ∀ (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A],
    GorensteinProjectiveConjectureOn A

/-- Definitional equation for `PaperLib.GorensteinProjectiveConjecture`. -/
theorem gorensteinProjectiveConjecture_def :
    GorensteinProjectiveConjecture.{v, u} =
      (∀ (R : Type v) [CommRing R] [IsArtinianRing R]
        (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A],
        GorensteinProjectiveConjectureOn A) := by
  rw [GorensteinProjectiveConjecture]

/-- Unfolding characterization for `PaperLib.GorensteinProjectiveConjecture`. -/
@[grind =]
theorem gorensteinProjectiveConjecture_iff :
    GorensteinProjectiveConjecture.{v, u} ↔
      ∀ (R : Type v) [CommRing R] [IsArtinianRing R]
        (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A],
        GorensteinProjectiveConjectureOn A :=
  Iff.of_eq gorensteinProjectiveConjecture_def.{v, u}

/-- The Auslander–Reiten conjecture for a ring `A` implies the Gorenstein projective conjecture for
`A`. -/
theorem AuslanderReitenConjectureOn.gorensteinProjectiveConjectureOn {A : Type u} [Ring A]
    (hAR : AuslanderReitenConjectureOn A) : GorensteinProjectiveConjectureOn A := by
  rw [gorensteinProjectiveConjectureOn_iff_projective_of_isSelfOrthogonal]
  intro M hM hself
  have hfin : Module.Finite A M := hM.finite
  have hSum : IsSelfOrthogonal (M ⊞ ModuleCat.of A A) := by
    rw [isSelfOrthogonal_biprod_iff.{u}]
    exact ⟨hself, IsSelfOrthogonal.of_projective _, fun _ e ↦ hM.ext_eq_zero _ e,
      fun _ e ↦ Ext.eq_zero_of_projective e⟩
  exact (auslanderReitenConjectureOn_iff_isSelfOrthogonal A).mp hAR M hfin hSum

/-- The global Auslander–Reiten conjecture implies the global Gorenstein projective conjecture. -/
theorem AuslanderReitenConjecture.gorensteinProjectiveConjecture
    (hAR : AuslanderReitenConjecture.{v, u}) : GorensteinProjectiveConjecture.{v, u} :=
  fun R _ _ A _ _ _ ↦ (hAR R A).gorensteinProjectiveConjectureOn

end OpenConjectures

/-! ### 2. Left–Right Symmetry of the Gorenstein Projective Conjecture -/

section Symmetry

variable {A : Type u} [Ring A]

/-- A finitely generated Gorenstein projective left `A`-module `M` is projective if and only if
its opposite dual `M* = Hom_A(M, A)` is projective over `Aᵐᵒᵖ`. -/
theorem IsGorensteinProjective.projective_opDual_iff {M : ModuleCat.{u} A}
    (hM : IsGorensteinProjective A M) :
    Projective (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M)) ↔ Projective M := by
  constructor
  · intro _
    have := (IsGorensteinProjective.opDual hM).finite
    have := ModuleCat.projective_of_module_projective (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M))
    have : Module.Projective A (Module.Dual A M →ₗ[Aᵐᵒᵖ] A) :=
      unopDual_projective A (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M))
    have : Projective (ModuleCat.of A (Module.Dual A M →ₗ[Aᵐᵒᵖ] A)) :=
      ModuleCat.projective_of_categoryTheory_projective _
    let e : M ≃ₗ[A] (Module.Dual A M →ₗ[Aᵐᵒᵖ] A) :=
      LinearEquiv.ofBijective (opDualEval A M) hM.isTotallyReflexive.bijective_opDualEval
    exact Projective.of_iso e.toModuleIso.symm inferInstance
  · intro _
    have := hM.finite
    have := ModuleCat.projective_of_module_projective M
    have : Module.Projective Aᵐᵒᵖ (Module.Dual A M) := oppositeDual_projective
    exact ModuleCat.projective_of_categoryTheory_projective _

/-- A finitely generated Gorenstein projective right `A`-module `N` is projective over `Aᵐᵒᵖ` if
and only if its `A`-valued dual `Hom_{Aᵐᵒᵖ}(N, A)` is projective over `A`. -/
theorem IsGorensteinProjective.projective_unopDual_iff {N : ModuleCat.{u} Aᵐᵒᵖ}
    (hN : IsGorensteinProjective Aᵐᵒᵖ N) :
    Projective (ModuleCat.of A (N →ₗ[Aᵐᵒᵖ] A)) ↔ Projective N := by
  let M : TauCeti.GorensteinProjectiveModuleCat.{u} A :=
    (GorensteinProjectiveModuleCat.unopDualFunctor A).obj (Opposite.op ⟨N, hN⟩)
  let e : ModuleCat.of Aᵐᵒᵖ (Module.Dual A M.obj) ≅ N :=
    ((IsGorensteinProjective Aᵐᵒᵖ).ι.mapIso
      ((GorensteinProjectiveModuleCat.dualEquivalence A).counitIso.app
        (Opposite.op ⟨N, hN⟩)).unop).symm
  have he : Projective (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M.obj)) ↔ Projective N :=
    ⟨fun _ ↦ Projective.of_iso e inferInstance,
      fun _ ↦ Projective.of_iso e.symm inferInstance⟩
  exact (IsGorensteinProjective.projective_opDual_iff M.property).symm.trans he

/-- A finitely generated Gorenstein projective right `A`-module `N` is self-orthogonal if and only
if its `A`-valued dual `Hom_{Aᵐᵒᵖ}(N, A)` is self-orthogonal over `A`. -/
theorem IsGorensteinProjective.isSelfOrthogonal_unopDual_iff {N : ModuleCat.{u} Aᵐᵒᵖ}
    (hN : IsGorensteinProjective Aᵐᵒᵖ N) :
    IsSelfOrthogonal N ↔ IsSelfOrthogonal (ModuleCat.of A (N →ₗ[Aᵐᵒᵖ] A)) := by
  let M : TauCeti.GorensteinProjectiveModuleCat.{u} A :=
    (GorensteinProjectiveModuleCat.unopDualFunctor A).obj (Opposite.op ⟨N, hN⟩)
  let e : ModuleCat.of Aᵐᵒᵖ (Module.Dual A M.obj) ≅ N :=
    ((IsGorensteinProjective Aᵐᵒᵖ).ι.mapIso
      ((GorensteinProjectiveModuleCat.dualEquivalence A).counitIso.app
        (Opposite.op ⟨N, hN⟩)).unop).symm
  exact (isSelfOrthogonal_iff_of_iso e.symm).trans
    (IsGorensteinProjective.isSelfOrthogonal_opDual_iff M.property).symm

end Symmetry

/-- **Left–right symmetry of the Gorenstein projective conjecture** (over any ring `A`): `Aᵐᵒᵖ`
satisfies the Gorenstein projective conjecture if and only if `A` does. -/
theorem gorensteinProjectiveConjectureOn_mulOpposite_iff (A : Type u) [Ring A] :
    GorensteinProjectiveConjectureOn Aᵐᵒᵖ ↔ GorensteinProjectiveConjectureOn A := by
  rw [gorensteinProjectiveConjectureOn_iff_projective_of_isSelfOrthogonal,
    gorensteinProjectiveConjectureOn_iff_projective_of_isSelfOrthogonal]
  constructor
  · intro hOp M hM hself
    exact (IsGorensteinProjective.projective_opDual_iff hM).mp
      (hOp _ (IsGorensteinProjective.opDual hM)
        ((IsGorensteinProjective.isSelfOrthogonal_opDual_iff hM).mp hself))
  · intro hA N hN hself
    exact (IsGorensteinProjective.projective_unopDual_iff hN).mp
      (hA _ (IsGorensteinProjective.unopDual hN)
        ((IsGorensteinProjective.isSelfOrthogonal_unopDual_iff hN).mp hself))

/-! ### 3. CM-Finiteness Criteria -/

section CMFiniteCriteria

/-- Any finitely generated Gorenstein projective module of finite projective dimension over any ring
`A` is projective. -/
theorem IsGorensteinProjective.projective_of_hasProjectiveDimensionLE {A : Type u} [Ring A]
    (d : ℕ) {M : ModuleCat.{u} A} (hM : IsGorensteinProjective A M)
    [HasProjectiveDimensionLE M d] : Projective M := by
  induction d generalizing M with
  | zero => exact (projective_iff_hasProjectiveDimensionLE_zero M).mpr inferInstance
  | succ d ih =>
    obtain ⟨S₀, hS₀, ⟨e⟩, -, hPproj, hK⟩ := hM.exists_projectivePresentation
    let S : ShortComplex (ModuleCat.{u} A) :=
      ShortComplex.mk S₀.f (S₀.g ≫ e.hom) (by rw [← Category.assoc, S₀.zero, zero_comp])
    have hS : S.ShortExact :=
      ShortComplex.shortExact_of_iso (S₁ := S₀) (S₂ := S)
        (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp [S]) (by simp [S])) hS₀
    have hS2proj : Projective S.X₂ := hPproj
    have hKdim : HasProjectiveDimensionLE S.X₁ d :=
      (hS.hasProjectiveDimensionLT_X₃_iff d hS2proj).mp inferInstance
    have : Projective S.X₁ := ih hK
    have : Module.Projective A S.X₁ := ModuleCat.projective_of_module_projective S.X₁
    obtain ⟨spl⟩ := IsGorensteinProjective.nonempty_splitting_of_projective (S := S) hM hS
    exact Retract.projective { i := spl.s, r := S.g, retract := spl.s_g }

/-- Over a ring of bounded left global dimension `globalDimension.{u} A ≤ d`, every finitely
generated Gorenstein projective module is projective. -/
theorem IsGorensteinProjective.projective_of_globalDimension_le {A : Type u} [Ring A] (d : ℕ)
    (h : globalDimension.{u} A ≤ d) {M : ModuleCat.{u} A} (hM : IsGorensteinProjective A M) :
    Projective M :=
  have := (globalDimension_le_iff_hasProjectiveDimensionLE A d).mp h M
  IsGorensteinProjective.projective_of_hasProjectiveDimensionLE d hM

/-- Over a left Artinian ring of bounded left global dimension `globalDimension.{u} A ≤ d`, `A` is
CM-finite (`IsCMFinite.{u} A`). -/
theorem isCMFinite_of_globalDimension_le (A : Type u) [Ring A] [IsArtinianRing A] (d : ℕ)
    (h : globalDimension.{u} A ≤ d) : IsCMFinite.{u} A := by
  obtain ⟨n, e, he, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent A
  refine isCMFinite_of_forall_exists_iso
    (Set.finite_range fun i : Fin n ↦ ModuleCat.of A (Ideal.span {e i} : Ideal A))
    fun M hM hind ↦ ?_
  have : Projective M := IsGorensteinProjective.projective_of_globalDimension_le d h hM
  have := hM.finite
  have : Module.Projective A M := ModuleCat.projective_of_module_projective M
  obtain ⟨i, ⟨φ⟩⟩ := he.exists_linearEquiv_span_singleton_of_isIndecomposableModule hprim
    ((indecomposable_iff_isIndecomposableModule M).mp hind)
  exact ⟨_, Set.mem_range_self i, ⟨φ.toModuleIso⟩⟩

/-- Every left Artinian ring of finite global dimension (`globalDimension.{u} A < ⊤`) is
CM-finite (`IsCMFinite.{u} A`). -/
theorem isCMFinite_of_globalDimension_lt_top (A : Type u) [Ring A] [IsArtinianRing A]
    (h : globalDimension.{u} A < ⊤) : IsCMFinite.{u} A := by
  induction hg : globalDimension.{u} A using WithBot.recBotCoe with
  | bot =>
    have : Subsingleton A := (globalDimension_eq_bot_iff.{u} A).mp hg
    exact isCMFinite_of_forall_exists_iso Set.finite_empty fun M _ hind ↦
      False.elim (hind.1 (have := Module.subsingleton A M; ModuleCat.isZero_of_subsingleton M))
  | coe a =>
    induction a with
    | top =>
      rw [hg] at h
      exact False.elim ((lt_self_iff_false _).mp h)
    | coe d => exact isCMFinite_of_globalDimension_le A d hg.le

private noncomputable abbrev topOfIdem (A : Type u) [Ring A] (e : A) : Type u :=
  (Ideal.span {e} : Ideal A) ⧸
    Ring.jacobson A • (⊤ : Submodule A (Ideal.span {e} : Ideal A))

private def HasInjFor (A : Type u) [Ring A] (e : A) : Prop :=
  ∃ I : ModuleCat.{u} A, Module.Injective A I ∧ IsArtinian A I ∧
    Nonempty (TauCeti.socle A I ≃ₗ[A] topOfIdem A e)

private noncomputable def injRepFor {A : Type u} [Ring A] {e : A} (h : HasInjFor A e) :
    ModuleCat.{u} A :=
  h.choose

/-- Over a left Artinian ring, any algebra with a trivial maximal `n`-orthogonal subcategory
(`IsMaximalNOrthogonal A C n` and `IsTrivialOrthogonalSubcategory A C`) is CM-finite. -/
theorem isCMFinite_of_isMaximalNOrthogonal_trivial {A : Type u} [Ring A] [IsArtinianRing A]
    {C : ObjectProperty (ModuleCat.{u} A)} {n : ℕ}
    (hC : ModuleCat.IsMaximalNOrthogonal A C n)
    (htriv : ModuleCat.IsTrivialOrthogonalSubcategory A C) :
    IsCMFinite.{u} A := by
  classical
  obtain ⟨m, e, he, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent A
  let projRep (i : Fin m) : ModuleCat.{u} A := ModuleCat.of A (Ideal.span {e i} : Ideal A)
  let injRep (i : {i : Fin m // HasInjFor A (e i)}) : ModuleCat.{u} A := injRepFor i.2
  let S : Set (ModuleCat.{u} A) := Set.range projRep ∪ Set.range injRep
  have hSfin : S.Finite := (Set.finite_range projRep).union (Set.finite_range injRep)
  refine isCMFinite_of_forall_exists_iso hSfin fun M hM hMind ↦ ?_
  have hCM : C M := by
    rw [hC.2]
    refine ⟨hM.finite, fun i hi _ Y hY ext ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨P, I, hPfin, hPproj, -, hIinj, ⟨isoY⟩⟩ := htriv hY
    apply (extAddEquivOfIso (Iso.refl M) isoY (k + 1)).injective
    rw [map_zero]
    apply (Ext.addEquivBiprod (X := M) (Y₁ := P) (Y₂ := I) (n := k + 1)).injective
    rw [map_zero]
    ext
    · exact extLeftOrthogonalRegular_ext_projective_eq_zero
        (IsGorensteinProjective.extLeftOrthogonalRegular hM) P _
    · exact Ext.eq_zero_of_injective _
  obtain ⟨P, I, -, hPproj, -, hIinj, ⟨isoM⟩⟩ := htriv hCM
  have hMfin : Module.Finite A M := hM.finite
  rcases hMind.2 P I isoM with hP0 | hI0
  · let isoMI : M ≅ I :=
      { hom := isoM.hom ≫ biprod.snd
        inv := biprod.inr ≫ isoM.inv
        hom_inv_id := by
          have hsum : (biprod.fst : P ⊞ I ⟶ P) ≫ (biprod.inl : P ⟶ P ⊞ I) +
              (biprod.snd : P ⊞ I ⟶ I) ≫ (biprod.inr : I ⟶ P ⊞ I) = 𝟙 (P ⊞ I) := biprod.total
          have h0 : (biprod.fst : P ⊞ I ⟶ P) ≫ (biprod.inl : P ⟶ P ⊞ I) = 0 := by
            rw [hP0.eq_of_tgt biprod.fst 0, zero_comp]
          rw [h0, zero_add] at hsum
          rw [Category.assoc, ← Category.assoc biprod.snd, hsum, Category.id_comp, isoM.hom_inv_id]
        inv_hom_id := by simp }
    have : Injective M := Injective.of_iso isoMI.symm inferInstance
    have hMinj : Module.Injective A M :=
      (Module.injective_iff_injective_object A M).mpr inferInstance
    have hMart : IsArtinian A M := inferInstance
    have hMindMod : IsIndecomposableModule A M :=
      (indecomposable_iff_isIndecomposableModule M).mp hMind
    have hSocSimple : IsSimpleModule A (TauCeti.socle A M) := hMindMod.isSimpleModule_socle
    obtain ⟨i, f, hf⟩ := he.exists_surjective_of_isSimpleModule (TauCeti.socle A M)
    have := (he.idem i).projective_span_singleton
    have : Nontrivial (TauCeti.socle A M) := IsSimpleModule.nontrivial A _
    let ψ : TauCeti.socle A M ≃ₗ[A] topOfIdem A (e i) :=
      ((hprim i).isIndecomposableModule.quotientJacobsonEquivOfSurjective _ f hf).symm
    have hi : HasInjFor A (e i) := ⟨M, inferInstance, inferInstance, ⟨ψ⟩⟩
    have hspec := hi.choose_spec
    have : Module.Injective A (injRepFor hi) := hspec.1
    have : IsArtinian A (injRepFor hi) := hspec.2.1
    obtain ⟨φsoc⟩ := hspec.2.2
    obtain ⟨φ⟩ := (TauCeti.nonempty_linearEquiv_iff_socle (R := A)
      (Q₁ := M) (Q₂ := injRepFor hi)).mpr ⟨ψ.trans φsoc.symm⟩
    exact ⟨injRepFor hi, Set.mem_union_right _ ⟨⟨i, hi⟩, rfl⟩, ⟨φ.toModuleIso⟩⟩
  · let isoMP : M ≅ P :=
      { hom := isoM.hom ≫ biprod.fst
        inv := biprod.inl ≫ isoM.inv
        hom_inv_id := by
          have hsum : (biprod.fst : P ⊞ I ⟶ P) ≫ (biprod.inl : P ⟶ P ⊞ I) +
              (biprod.snd : P ⊞ I ⟶ I) ≫ (biprod.inr : I ⟶ P ⊞ I) = 𝟙 (P ⊞ I) := biprod.total
          have h0 : (biprod.snd : P ⊞ I ⟶ I) ≫ (biprod.inr : I ⟶ P ⊞ I) = 0 := by
            rw [hI0.eq_of_tgt biprod.snd 0, zero_comp]
          rw [h0, add_zero] at hsum
          rw [Category.assoc, ← Category.assoc biprod.fst, hsum, Category.id_comp, isoM.hom_inv_id]
        inv_hom_id := by simp }
    have : Projective M := Projective.of_iso isoMP.symm inferInstance
    have : Module.Projective A M := ModuleCat.projective_of_module_projective M
    obtain ⟨i, ⟨φ⟩⟩ := he.exists_linearEquiv_span_singleton_of_isIndecomposableModule hprim
      ((indecomposable_iff_isIndecomposableModule M).mp hMind)
    exact ⟨projRep i, Set.mem_union_left _ ⟨i, rfl⟩, ⟨φ.toModuleIso⟩⟩

end CMFiniteCriteria

/-! ### 4. Gorenstein Projective Conjecture for CM-Finite Algebras -/

section CMFiniteTheorem

open DirectSum in
/-- **Gorenstein projective conjecture for CM-finite Artinian rings** (Zhang): every two-sided
Artinian CM-finite ring satisfies the Gorenstein projective conjecture. -/
theorem IsCMFinite.gorensteinProjectiveConjectureOn {A : Type u} [Ring A] [IsArtinianRing A]
    [IsArtinianRing Aᵐᵒᵖ] (hcm : IsCMFinite.{u} A) : GorensteinProjectiveConjectureOn A := by
  classical
  rw [gorensteinProjectiveConjectureOn_iff_projective_of_isSelfOrthogonal]
  intro M hM hself
  have hMfin : Module.Finite A M := hM.finite
  have : IsArtinian A M := inferInstance
  obtain ⟨s, hs, ⟨φ⟩⟩ := exists_linearEquiv_directSum_isIndecomposableModule (A := A) (M := M)
  have hProjSummand : ∀ N : s, Projective (ModuleCat.of A (N : Submodule A M)) := fun N ↦ by
    let incl : (N : Submodule A M) →ₗ[A] M :=
      φ.symm.toLinearMap ∘ₗ DirectSum.lof A s (fun K : s ↦ (K : Submodule A M)) N
    let proj : M →ₗ[A] (N : Submodule A M) :=
      DirectSum.component A s (fun K : s ↦ (K : Submodule A M)) N ∘ₗ φ.toLinearMap
    let rN : Retract (ModuleCat.of A (N : Submodule A M)) M :=
      { i := ModuleCat.ofHom incl
        r := ModuleCat.ofHom proj
        retract := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by simp [incl, proj]) }
    have hNGP : IsGorensteinProjective A (ModuleCat.of A (N : Submodule A M)) :=
      (IsGorensteinProjective A).prop_of_retract rN hM
    have hNself : IsSelfOrthogonal (ModuleCat.of A (N : Submodule A M)) := hself.of_retract rN
    have hNind : Indecomposable (ModuleCat.of A (N : Submodule A M)) :=
      (indecomposable_iff_isIndecomposableModule _).mpr (hs N.1 N.2)
    exact projective_of_finite_selfOrthogonal_isGorensteinProjective
      hcm.finite_skeleton_selfOrthogonal hNGP hNself hNind
  have hModProj : ∀ N : s, Module.Projective A (N : Submodule A M) := fun N ↦ by
    have := hProjSummand N
    exact ModuleCat.projective_of_module_projective (ModuleCat.of A (N : Submodule A M))
  have : Module.Projective A (⨁ N : s, (N : Submodule A M)) := Module.Projective.directSum
  have : Module.Projective A M := Module.Projective.of_equiv φ.symm
  exact ModuleCat.projective_of_categoryTheory_projective M

/-- **Projectivity criterion for modules left orthogonal to `M ⊕ A`** (Zhang): over a two-sided
Artinian CM-finite ring `A`, a finitely generated module `M` satisfying
$\mathrm{Ext}^i_A(M, M \oplus A) = 0$ for all $i \ge 1$ is projective if and only if it is
Gorenstein projective. -/
theorem IsCMFinite.projective_iff_isGorensteinProjective {A : Type u} [Ring A]
    [IsArtinianRing A] [IsArtinianRing Aᵐᵒᵖ] (hcm : IsCMFinite.{u} A) (M : ModuleCat.{u} A)
    [Module.Finite A M]
    (hExt : ∀ (k : ℕ) (e : Ext.{u} M (M ⊞ ModuleCat.of A A) (k + 1)), e = 0) :
    Projective M ↔ IsGorensteinProjective A M := by
  constructor
  · intro _
    exact isGorensteinProjective_of_projective M
  · intro hM
    have hself : IsSelfOrthogonal M := by
      rw [isSelfOrthogonal_iff.{u}]
      intro k e
      let e' : Ext.{u} M (M ⊞ ModuleCat.of A A) (k + 1) :=
        e.comp (Ext.mk₀ (biprod.inl : M ⟶ M ⊞ ModuleCat.of A A)) (add_zero (k + 1))
      have he' : e'.comp (Ext.mk₀ (biprod.fst : M ⊞ ModuleCat.of A A ⟶ M))
          (add_zero (k + 1)) = e := by
        simp [e', Ext.comp_assoc_of_second_deg_zero]
      rw [← he', hExt k e', Ext.zero_comp]
    exact ((gorensteinProjectiveConjectureOn_iff_projective_of_isSelfOrthogonal A).mp
      hcm.gorensteinProjectiveConjectureOn) M hM hself

/-- Every semisimple ring satisfies the Gorenstein projective conjecture. -/
theorem gorensteinProjectiveConjectureOn_of_isSemisimpleRing (A : Type u) [Ring A]
    [IsSemisimpleRing A] : GorensteinProjectiveConjectureOn A :=
  (isCMFinite_of_isSemisimpleRing A).gorensteinProjectiveConjectureOn

end CMFiniteTheorem

end PaperLib
