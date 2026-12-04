/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ChromaticTower.Witness
public import PaperLib.CategoryTheory.Triangulated.ProxySmall

/-!
# Dwyer–Greenlees–Iyengar Cellularization, Morita Duality, and Gorenstein Ring Spectra

This module formalizes the categorical framework of Dwyer–Greenlees–Iyengar Gorenstein duality
(*Adv. Math.* **200** (2006), 357–402), building on shifted right orthogonals and proxy-smallness
from `PaperLib.CategoryTheory.Triangulated.ProxySmall` and Bousfield localization sequences from
`PaperLib.AlgebraicTopology.ChromaticHomotopy.ChromaticTower.Localization`:

1. **Augmented Gorenstein ring spectra and shift composition** (`GorensteinRingSpectrum`,
   `gorensteinAscentIso`): packages an adjoint triple
   $\mathrm{ext} \dashv \mathrm{res} \dashv \mathrm{RHom}_R(k, -)$ of shift-commuting functors
   between pretriangulated module categories `ModR` and `Modk` with $\mathrm{res}$ triangulated,
   $\mathrm{ext}(R) \cong k$, proxy-small $\mathrm{res}(k)$ relative to $R$, a Gorenstein duality
   isomorphism $\mathrm{RHom}_R(k, R) \cong \Sigma^a k$, and $k \not\simeq 0$. From these data we
   derive triangulatedness of `ext` and `rHomFromk`, the non-zero canonical augmentation
   $R \to \mathrm{res}(k)$ and its adjunction bijection, non-vanishing of $\mathrm{res}(k)$,
   $\mathrm{RHom}_R(k, R)$, and $R$, shift uniqueness for aperiodic coefficients, Koszul proxy
   detection of $\mathrm{RHom}_R(k, -)$-acyclicity, and the categorical shift-composition step
   `gorensteinAscentIso`.
2. **Conditional cellular Morita duality and Benson–Greenlees local duality**
   (`CellularMoritaDuality`, `CellularMoritaDuality.isZero_rHom_loc`,
   `CellularMoritaDuality.isIso_rHom_counit`, `CellularMoritaDuality.cellularGorensteinIso`,
   `dwyer_greenlees_iyengar_gorenstein_duality`): conditional on generation of `Modk` by `coeffk`,
   a cellularization Bousfield localization sequence for a shift-stable subcategory `Pcell`
   containing `res.obj coeffk`, full faithfulness of `rHomFromk` on `Pcell`, and a cellular Matlis
   dual `matlisDual` with $\mathrm{RHom}_R(k, I_k) \cong k$, proves
   $\mathrm{RHom}_R(k, L_k X) \simeq 0$, invertibility of $\mathrm{RHom}_R(k, \varepsilon_X)$, the
   lifted cellular Gorenstein isomorphism $\mathrm{Cell}_k R \cong \Sigma^a I_k$ in `ModR`, and the
   Benson–Greenlees local duality distinguished triangle.
3. **Non-degenerate periodic and aperiodic witnesses** (`periodicGorensteinSpectrum`,
   `periodicCellularMoritaDuality`, `periodicCellularMoritaDuality_nondeg`,
   `periodicGorenstein_shift_nonunique`, `ratHomotopyGorensteinSpectrum`,
   `ratHomotopyCellularMoritaDuality`, `ratHomotopyGorensteinSpectrum_shift_unique`): exhibits both
   a $1$-periodic witness on `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ` (showing strict
   non-degeneracy and shift non-uniqueness without aperiodicity) and an aperiodic shift-$0$ witness
   on `HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ) × HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)`
   (showing uniqueness of shift $0$ via homology).

## Main definitions

* `PaperLib.AlgebraicTopology.Spectra.GorensteinRingSpectrum`
* `PaperLib.AlgebraicTopology.Spectra.GorensteinRingSpectrum.augmentation`
* `PaperLib.AlgebraicTopology.Spectra.GorensteinRingSpectrum.homResEquiv`
* `PaperLib.AlgebraicTopology.Spectra.GorensteinRingSpectrum.rHomUnitRShiftIso`
* `PaperLib.AlgebraicTopology.Spectra.gorensteinAscentIso`
* `PaperLib.AlgebraicTopology.Spectra.CellularMoritaDuality`
* `PaperLib.AlgebraicTopology.Spectra.CellularMoritaDuality.cellularRHomIso`
* `PaperLib.AlgebraicTopology.Spectra.CellularMoritaDuality.cellularGorensteinIso`

## Main results

* `PaperLib.AlgebraicTopology.Spectra.GorensteinRingSpectrum.extTriangulated`
* `PaperLib.AlgebraicTopology.Spectra.GorensteinRingSpectrum.rHomTriangulated`
* `PaperLib.AlgebraicTopology.Spectra.GorensteinRingSpectrum.augmentation_ne_zero`
* `PaperLib.AlgebraicTopology.Spectra.GorensteinRingSpectrum.eq_shift_of_iso`
* `PaperLib.AlgebraicTopology.Spectra.GorensteinRingSpectrum.exists_koszulProxy_detecting_rHom`
* `PaperLib.AlgebraicTopology.Spectra.CellularMoritaDuality.isZero_rHom_loc`
* `PaperLib.AlgebraicTopology.Spectra.CellularMoritaDuality.isIso_rHom_counit`
* `PaperLib.AlgebraicTopology.Spectra.CellularMoritaDuality.bensonGreenlees_distinguished`
* `PaperLib.AlgebraicTopology.Spectra.dwyer_greenlees_iyengar_gorenstein_duality`
* `PaperLib.AlgebraicTopology.Spectra.periodicCellularMoritaDuality_nondeg`
* `PaperLib.AlgebraicTopology.Spectra.periodicGorenstein_shift_nonunique`
* `PaperLib.AlgebraicTopology.Spectra.ratHomotopyGorensteinSpectrum_shift_unique`

## References

* W. G. Dwyer, J. P. C. Greenlees, and S. Iyengar, *Duality in algebra and topology*, Adv. Math.
  **200** (2006), no. 2, 357–402, doi:10.1016/j.aim.2005.11.004, arXiv:math/0510247.
* J. P. C. Greenlees and J. P. May, *Derived functors of $I$-adic completion and local homology*,
  J. Algebra **149** (1992), 438–453, doi:10.1016/0021-8693(92)90026-i.
* M. Hovey, J. H. Palmieri, and N. P. Strickland, *Axiomatic stable homotopy theory*, Mem. Amer.
  Math. Soc. **128** (1997), no. 610, doi:10.1090/memo/0610.

## Tags

Gorenstein ring spectrum, proxy-small, cellularization, Morita duality, Benson–Greenlees local
duality, adjoint triple
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology.Spectra

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
  PaperLib.CategoryTheory.Triangulated
open scoped ZeroObject MonoidalCategory

universe u u₁ u₂ u₃ v v₁ v₂ v₃

/-! ### 1. Augmented Gorenstein Ring Spectra and Shift Composition -/

section GorensteinCarrier

/-- **Dwyer–Greenlees–Iyengar Gorenstein Ring Spectrum of Shift $a$** (*Adv. Math.* **200** (2006),
Definition 8.1): packages an augmented triangulated module setting $R \to k$ between pretriangulated
module categories `ModR` and `Modk` via a shift-commuting adjoint triple
`ext ⊣ res ⊣ rHomFromk` with `res` triangulated, an isomorphism `ext.obj unitR ≅ coeffk`,
proxy-smallness of `res.obj coeffk` relative to `unitR`, a Gorenstein duality isomorphism
$\mathrm{RHom}_R(k, R) \cong \Sigma^a k$, and non-vanishing $k \not\simeq 0$. -/
structure GorensteinRingSpectrum
    (ModR : Type u₁) [Category.{v₁} ModR] [HasZeroObject ModR] [Preadditive ModR]
    [HasShift ModR ℤ] [∀ n : ℤ, (shiftFunctor ModR n).Additive] [Pretriangulated ModR]
    (Modk : Type u₂) [Category.{v₂} Modk] [HasZeroObject Modk] [Preadditive Modk]
    [HasShift Modk ℤ] [∀ n : ℤ, (shiftFunctor Modk n).Additive] [Pretriangulated Modk] where
  /-- The regular module object $R \in \mathrm{Mod}_R$. -/
  unitR : ModR
  /-- The residue/coefficient module object $k \in \mathrm{Mod}_k$. -/
  coeffk : Modk
  /-- Extension-of-scalars functor $k \otimes_R - : \mathrm{Mod}_R \to \mathrm{Mod}_k$. -/
  ext : ModR ⥤ Modk
  /-- Shift commutation of `ext`. -/
  extCommShift : ext.CommShift ℤ
  /-- Restriction-of-scalars functor $\mathrm{Mod}_k \to \mathrm{Mod}_R$. -/
  res : Modk ⥤ ModR
  /-- Shift commutation of `res`. -/
  resCommShift : res.CommShift ℤ
  /-- Exactness of `res` on distinguished triangles. -/
  resTriangulated : @Functor.IsTriangulated _ _ _ _ _ _ res resCommShift _ _ _ _ _ _ _ _
  /-- Coextension / derived Hom functor
  $\mathrm{RHom}_R(k, -) : \mathrm{Mod}_R \to \mathrm{Mod}_k$. -/
  rHomFromk : ModR ⥤ Modk
  /-- Shift commutation of `rHomFromk`. -/
  rHomCommShift : rHomFromk.CommShift ℤ
  /-- Adjunction `ext ⊣ res` between extension and restriction of scalars. -/
  extAdj : ext ⊣ res
  /-- Shift compatibility of `extAdj`. -/
  extAdjCommShift :
    @Adjunction.CommShift _ _ _ _ ext res extAdj ℤ _ _ _ extCommShift resCommShift
  /-- Adjunction `res ⊣ rHomFromk` between restriction of scalars and $\mathrm{RHom}_R(k, -)$. -/
  resAdj : res ⊣ rHomFromk
  /-- Shift compatibility of `resAdj`. -/
  resAdjCommShift :
    @Adjunction.CommShift _ _ _ _ res rHomFromk resAdj ℤ _ _ _ resCommShift rHomCommShift
  /-- Base-change identification $\mathrm{ext}(R) \cong k$. -/
  extUnitIso : ext.obj unitR ≅ coeffk
  /-- Dwyer–Greenlees–Iyengar proxy-smallness of $\mathrm{res}(k)$ relative to $R$. -/
  proxySmall : IsProxySmall unitR (res.obj coeffk)
  /-- Integer Gorenstein shift $a \in \mathbb{Z}$. -/
  shift : ℤ
  /-- Canonical Gorenstein duality isomorphism $\mathrm{RHom}_R(k, R) \cong \Sigma^a k$. -/
  gorensteinIso : rHomFromk.obj unitR ≅ coeffk⟦shift⟧
  /-- Non-degeneracy of the residue coefficient object $k \not\simeq 0$. -/
  nonZeroCoeff : ¬ IsZero coeffk

attribute [instance] GorensteinRingSpectrum.extCommShift GorensteinRingSpectrum.resCommShift
  GorensteinRingSpectrum.resTriangulated GorensteinRingSpectrum.rHomCommShift
  GorensteinRingSpectrum.extAdjCommShift GorensteinRingSpectrum.resAdjCommShift

namespace GorensteinRingSpectrum

variable {ModR : Type u₁} [Category.{v₁} ModR] [HasZeroObject ModR] [Preadditive ModR]
  [HasShift ModR ℤ] [∀ n : ℤ, (shiftFunctor ModR n).Additive] [Pretriangulated ModR]
  {Modk : Type u₂} [Category.{v₂} Modk] [HasZeroObject Modk] [Preadditive Modk]
  [HasShift Modk ℤ] [∀ n : ℤ, (shiftFunctor Modk n).Additive] [Pretriangulated Modk]

/-- Extension of scalars `G.ext` is triangulated, as the shift-commuting left adjoint of the
triangulated restriction functor `G.res`. -/
theorem extTriangulated (G : GorensteinRingSpectrum ModR Modk) :
    @Functor.IsTriangulated _ _ _ _ _ _ G.ext G.extCommShift _ _ _ _ _ _ _ _ :=
  G.extAdj.isTriangulated_leftAdjoint

/-- Derived Hom `G.rHomFromk` is triangulated, as the shift-commuting right adjoint of the
triangulated restriction functor `G.res`. -/
theorem rHomTriangulated (G : GorensteinRingSpectrum ModR Modk) :
    @Functor.IsTriangulated _ _ _ _ _ _ G.rHomFromk G.rHomCommShift _ _ _ _ _ _ _ _ :=
  G.resAdj.isTriangulated_rightAdjoint

/-- Canonical augmentation morphism $R \to \mathrm{res}(k)$ derived from `G.extAdj` and
`G.extUnitIso`. -/
def augmentation (G : GorensteinRingSpectrum ModR Modk) : G.unitR ⟶ G.res.obj G.coeffk :=
  G.extAdj.unit.app G.unitR ≫ G.res.map G.extUnitIso.hom

/-- `G.augmentation` is the adjunct of `G.extUnitIso.hom` under `G.extAdj`. -/
theorem augmentation_eq_homEquiv (G : GorensteinRingSpectrum ModR Modk) :
    G.augmentation = G.extAdj.homEquiv G.unitR G.coeffk G.extUnitIso.hom := by
  rw [G.extAdj.homEquiv_unit]
  rfl

/-- In any `GorensteinRingSpectrum`, the canonical augmentation $R \to \mathrm{res}(k)$ is
non-zero. -/
theorem augmentation_ne_zero (G : GorensteinRingSpectrum ModR Modk) : G.augmentation ≠ 0 := by
  intro h0
  have : G.res.IsRightAdjoint := G.extAdj.isRightAdjoint
  have hzero : G.extAdj.homEquiv G.unitR G.coeffk (0 : G.ext.obj G.unitR ⟶ G.coeffk) = 0 := by
    rw [G.extAdj.homEquiv_unit, G.res.map_zero, Limits.comp_zero]
  have heq : G.extUnitIso.hom = 0 :=
    (G.extAdj.homEquiv G.unitR G.coeffk).injective
      (G.augmentation_eq_homEquiv.symm.trans (h0.trans hzero.symm))
  have hid : 𝟙 G.coeffk = 0 := by
    rw [← G.extUnitIso.inv_hom_id, heq, Limits.comp_zero]
  exact G.nonZeroCoeff ((IsZero.iff_id_eq_zero G.coeffk).mpr hid)

/-- Adjunction bijection `(G.coeffk ⟶ N) ≃ (G.unitR ⟶ G.res.obj N)` induced by `G.augmentation`. -/
def homResEquiv (G : GorensteinRingSpectrum ModR Modk) (N : Modk) :
    (G.coeffk ⟶ N) ≃ (G.unitR ⟶ G.res.obj N) where
  toFun f := G.augmentation ≫ G.res.map f
  invFun g := G.extUnitIso.inv ≫ (G.extAdj.homEquiv G.unitR N).symm g
  left_inv f := by
    change G.extUnitIso.inv ≫ (G.extAdj.homEquiv G.unitR N).symm
        (G.augmentation ≫ G.res.map f) = f
    have hcomp : G.augmentation ≫ G.res.map f =
        G.extAdj.homEquiv G.unitR N (G.extUnitIso.hom ≫ f) := by
      rw [G.extAdj.homEquiv_unit, G.res.map_comp, ← Category.assoc]
      rfl
    rw [hcomp, Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]
  right_inv g := by
    change G.augmentation ≫
        G.res.map (G.extUnitIso.inv ≫ (G.extAdj.homEquiv G.unitR N).symm g) = g
    dsimp [augmentation]
    rw [Category.assoc, G.res.map_comp, ← Category.assoc (G.res.map G.extUnitIso.hom),
      ← G.res.map_comp, Iso.hom_inv_id, G.res.map_id, Category.id_comp,
      ← G.extAdj.homEquiv_unit, Equiv.apply_symm_apply]

/-- Evaluation formula for `G.homResEquiv`. -/
@[simp]
theorem homResEquiv_apply (G : GorensteinRingSpectrum ModR Modk) (N : Modk) (f : G.coeffk ⟶ N) :
    G.homResEquiv N f = G.augmentation ≫ G.res.map f := by rfl

/-- In any `GorensteinRingSpectrum`, the restricted coefficient object `G.res.obj G.coeffk` is
non-zero. -/
theorem not_isZero_res_coeffk (G : GorensteinRingSpectrum ModR Modk) :
    ¬ IsZero (G.res.obj G.coeffk) :=
  fun h0 ↦ G.augmentation_ne_zero (h0.eq_of_tgt G.augmentation 0)

/-- In any `GorensteinRingSpectrum`, `rHomFromk.obj unitR` is non-zero. -/
theorem not_isZero_rHom_unitR (G : GorensteinRingSpectrum ModR Modk) :
    ¬ IsZero (G.rHomFromk.obj G.unitR) := by
  intro h0
  have hshift0 : IsZero (G.coeffk⟦G.shift⟧) := h0.of_iso G.gorensteinIso.symm
  have hk0 : IsZero ((shiftEquiv Modk G.shift).inverse.obj (G.coeffk⟦G.shift⟧)) :=
    (shiftEquiv Modk G.shift).inverse.map_isZero hshift0
  exact G.nonZeroCoeff (hk0.of_iso ((shiftEquiv Modk G.shift).unitIso.app G.coeffk))

/-- In any `GorensteinRingSpectrum`, the regular object `unitR` is non-zero. -/
theorem not_isZero_unitR (G : GorensteinRingSpectrum ModR Modk) : ¬ IsZero G.unitR := by
  intro h0
  have : G.rHomFromk.IsRightAdjoint := G.resAdj.isRightAdjoint
  exact G.not_isZero_rHom_unitR (G.rHomFromk.map_isZero h0)

/-- Shifted Gorenstein identification
$\mathrm{RHom}_R(k, \Sigma^n R) \cong \Sigma^n(\Sigma^a k)$. -/
def rHomUnitRShiftIso (G : GorensteinRingSpectrum ModR Modk) (n : ℤ) :
    G.rHomFromk.obj (G.unitR⟦n⟧) ≅ (G.coeffk⟦G.shift⟧)⟦n⟧ :=
  (G.rHomFromk.commShiftIso n).app G.unitR ≪≫ (shiftFunctor Modk n).mapIso G.gorensteinIso

/-- **Uniqueness of the Gorenstein shift** when `coeffk` has pairwise non-isomorphic shifts. -/
theorem eq_shift_of_iso (G : GorensteinRingSpectrum ModR Modk)
    (haper : ∀ m n : ℤ, Nonempty (G.coeffk⟦m⟧ ≅ G.coeffk⟦n⟧) → m = n)
    {b : ℤ} (e : G.rHomFromk.obj G.unitR ≅ G.coeffk⟦b⟧) :
    b = G.shift :=
  haper b G.shift ⟨e.symm ≪≫ G.gorensteinIso⟩

/-- Adjoint transfer of shifted right orthogonality along `G.resAdj`: an object `X : ModR` is
shifted-right-orthogonal to `G.res.obj G.coeffk` if and only if `G.rHomFromk.obj X` is
shifted-right-orthogonal to `G.coeffk`. -/
theorem mem_shiftedRightOrthogonal_res_coeffk_iff
    (G : GorensteinRingSpectrum ModR Modk) (X : ModR) :
    shiftedRightOrthogonal (ObjectProperty.singleton (G.res.obj G.coeffk)) X ↔
      shiftedRightOrthogonal (ObjectProperty.singleton G.coeffk) (G.rHomFromk.obj X) :=
  shiftedRightOrthogonal_adjunction_iff G.resAdj G.coeffk X

/-- Existence of a Koszul proxy `W ∈ thick(R) ∩ thick(res(k))` detecting
`shiftedRightOrthogonal (singleton k) (rHomFromk.obj X)`. -/
theorem exists_koszulProxy_detecting_rHom (G : GorensteinRingSpectrum ModR Modk) :
    ∃ W : ModR,
      (ObjectProperty.singleton G.unitR).thickClosure W ∧
      (ObjectProperty.singleton (G.res.obj G.coeffk)).thickClosure W ∧
      ∀ X : ModR,
        shiftedRightOrthogonal (ObjectProperty.singleton W) X ↔
          shiftedRightOrthogonal (ObjectProperty.singleton G.coeffk) (G.rHomFromk.obj X) := by
  obtain ⟨W, hWR, hWk, horth⟩ := G.proxySmall.exists_koszulProxy
  refine ⟨W, hWR, hWk, fun X ↦ ?_⟩
  rw [horth]
  exact G.mem_shiftedRightOrthogonal_res_coeffk_iff X

end GorensteinRingSpectrum

/-- **Categorical shift-composition step** for composable functors between `ℤ`-shifted categories
where the outer functor commutes with shifts: given `F₁.obj R ≅ S⟦a₁⟧` and `F₂.obj S ≅ k⟦a₂⟧`,
composing yields `(F₁ ⋙ F₂).obj R ≅ k⟦a₁ + a₂⟧`. This isolates the formal shift-additivity
calculation used in Gorenstein ascent arguments. -/
def gorensteinAscentIso
    {ModR : Type u₁} [Category.{v₁} ModR]
    {ModS : Type u₂} [Category.{v₂} ModS] [HasShift ModS ℤ]
    {Modk : Type u₃} [Category.{v₃} Modk] [HasShift Modk ℤ]
    (F₁ : ModR ⥤ ModS) (F₂ : ModS ⥤ Modk) [F₂.CommShift ℤ]
    {R : ModR} {S : ModS} {k : Modk} {a₁ a₂ : ℤ}
    (e₁ : F₁.obj R ≅ S⟦a₁⟧) (e₂ : F₂.obj S ≅ k⟦a₂⟧) :
    (F₁ ⋙ F₂).obj R ≅ k⟦a₁ + a₂⟧ :=
  F₂.mapIso e₁ ≪≫
    (F₂.commShiftIso a₁).app S ≪≫
    (shiftFunctor Modk a₁).mapIso e₂ ≪≫
    (shiftFunctorAdd' Modk a₂ a₁ (a₁ + a₂) (add_comm a₂ a₁)).symm.app k

end GorensteinCarrier

/-! ### 2. Conditional Cellular Morita Duality and Benson–Greenlees Local Duality -/

section CellularMorita

/-- **Conditional Cellular Morita Duality Data** attached to a Gorenstein ring spectrum
`G : GorensteinRingSpectrum ModR Modk` and a `ℤ`-shift-stable cellular subcategory
`Pcell : ObjectProperty ModR`:
- `coeffGenerates`: `G.coeffk` detects zero objects in `Modk` via shifted Homs,
- `coeff_mem_cell`: `G.res.obj G.coeffk` lies in `Pcell`,
- `localization : BousfieldLocalization Pcell` supplies the cellularization–completion triangles
  $\mathrm{Cell}_k X \xrightarrow{\varepsilon_X} X \xrightarrow{\eta_X} L_k X$,
- `cellularFullyFaithful`: `G.rHomFromk` restricts to a fully faithful functor on `Pcell`, and
- `matlisDual` ($I_k \in P_{\mathrm{cell}}$) satisfies $\mathrm{RHom}_R(k, I_k) \cong k$.

From these hypotheses, `CellularMoritaDuality.isZero_rHom_loc` and
`CellularMoritaDuality.isIso_rHom_counit` deduce that $\mathrm{RHom}_R(k, -)$ kills $L_k X$ and
inverts every cellularization counit $\varepsilon_X$, lifting the Gorenstein isomorphism to
$\mathrm{Cell}_k R \cong \Sigma^a I_k$ in `ModR`. -/
structure CellularMoritaDuality
    {ModR : Type u₁} [Category.{v₁} ModR] [HasZeroObject ModR] [Preadditive ModR]
    [HasShift ModR ℤ] [∀ n : ℤ, (shiftFunctor ModR n).Additive] [Pretriangulated ModR]
    {Modk : Type u₂} [Category.{v₂} Modk] [HasZeroObject Modk] [Preadditive Modk]
    [HasShift Modk ℤ] [∀ n : ℤ, (shiftFunctor Modk n).Additive] [Pretriangulated Modk]
    (G : GorensteinRingSpectrum ModR Modk) (Pcell : ObjectProperty ModR)
    [Pcell.IsStableUnderShift ℤ] where
  /-- Generation of `Modk` by `G.coeffk`: shifted-Hom orthogonality to `G.coeffk` forces `0`. -/
  coeffGenerates :
    ∀ Y : Modk, shiftedRightOrthogonal (ObjectProperty.singleton G.coeffk) Y → IsZero Y
  /-- Membership of $\mathrm{res}(k)$ in the cellular subcategory `Pcell`. -/
  coeff_mem_cell : Pcell (G.res.obj G.coeffk)
  /-- Functorial Bousfield cellularization–completion localization sequence for `Pcell`. -/
  localization : BousfieldLocalization Pcell
  /-- Morita full faithfulness of $\mathrm{RHom}_R(k, -)$ on `Pcell`-cellular objects. -/
  cellularFullyFaithful : (Pcell.ι ⋙ G.rHomFromk).FullyFaithful
  /-- Cellular Brown–Comenetz / Matlis dual object $I_k \in \mathrm{Mod}_R$. -/
  matlisDual : ModR
  /-- Cellularity of the Matlis dual $I_k \in P_{\mathrm{cell}}$. -/
  matlisDual_mem : Pcell matlisDual
  /-- Defining Matlis duality isomorphism $\mathrm{RHom}_R(k, I_k) \cong k$ in $\mathrm{Mod}_k$. -/
  matlisIso : G.rHomFromk.obj matlisDual ≅ G.coeffk

namespace CellularMoritaDuality

variable {ModR : Type u₁} [Category.{v₁} ModR] [HasZeroObject ModR] [Preadditive ModR]
  [HasShift ModR ℤ] [∀ n : ℤ, (shiftFunctor ModR n).Additive] [Pretriangulated ModR]
  {Modk : Type u₂} [Category.{v₂} Modk] [HasZeroObject Modk] [Preadditive Modk]
  [HasShift Modk ℤ] [∀ n : ℤ, (shiftFunctor Modk n).Additive] [Pretriangulated Modk]
  {G : GorensteinRingSpectrum ModR Modk} {Pcell : ObjectProperty ModR}
  [Pcell.IsStableUnderShift ℤ]

/-- Every localized object `M.localization.loc.obj X` is killed by `G.rHomFromk`: since
`G.res.obj G.coeffk ∈ Pcell` and `Pcell` is shift-stable, `loc.obj X` is shifted-right-orthogonal
to `G.res.obj G.coeffk`, so adjoint transfer and `M.coeffGenerates` force
`IsZero (G.rHomFromk.obj (M.localization.loc.obj X))`. -/
theorem isZero_rHom_loc (M : CellularMoritaDuality G Pcell) (X : ModR) :
    IsZero (G.rHomFromk.obj (M.localization.loc.obj X)) := by
  apply M.coeffGenerates
  rw [← G.mem_shiftedRightOrthogonal_res_coeffk_iff, shiftedRightOrthogonal_singleton_iff]
  intro n f
  exact M.localization.loc_mem X f (Pcell.le_shift n (G.res.obj G.coeffk) M.coeff_mem_cell)

/-- For every `X : ModR`, applying `G.rHomFromk` to the cellularization counit
`M.localization.ε.app X` yields an isomorphism in `Modk`. -/
theorem isIso_rHom_counit (M : CellularMoritaDuality G Pcell) (X : ModR) :
    IsIso (G.rHomFromk.map (M.localization.ε.app X)) := by
  have : @Functor.IsTriangulated _ _ _ _ _ _ G.rHomFromk G.rHomCommShift _ _ _ _ _ _ _ _ :=
    G.rHomTriangulated
  let T := Triangle.mk (M.localization.ε.app X) (M.localization.η.app X) (M.localization.δ.app X)
  have hT : G.rHomFromk.mapTriangle.obj T ∈ distTriang Modk :=
    G.rHomFromk.map_distinguished T (M.localization.distinguished X)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).mp (M.isZero_rHom_loc X)

/-- Composite isomorphism in `Modk` identifying $\mathrm{RHom}_R(k, \mathrm{Cell}_k R)$ with
$\mathrm{RHom}_R(k, \Sigma^a I_k)$. -/
def cellularRHomIso (M : CellularMoritaDuality G Pcell) :
    G.rHomFromk.obj (M.localization.coloc.obj G.unitR) ≅
      G.rHomFromk.obj (M.matlisDual⟦G.shift⟧) :=
  have : IsIso (G.rHomFromk.map (M.localization.ε.app G.unitR)) :=
    M.isIso_rHom_counit G.unitR
  asIso (G.rHomFromk.map (M.localization.ε.app G.unitR)) ≪≫
    G.gorensteinIso ≪≫
    (shiftFunctor Modk G.shift).mapIso M.matlisIso.symm ≪≫
    ((G.rHomFromk.commShiftIso G.shift).app M.matlisDual).symm

/-- **Cellular Gorenstein Duality Isomorphism** $\mathrm{Cell}_k R \cong \Sigma^a I_k$ in `ModR`,
lifted from `Modk` across `M.cellularFullyFaithful`. -/
def cellularGorensteinIso (M : CellularMoritaDuality G Pcell) :
    M.localization.coloc.obj G.unitR ≅ M.matlisDual⟦G.shift⟧ :=
  let cellR : Pcell.FullSubcategory :=
    ⟨M.localization.coloc.obj G.unitR, M.localization.coloc_mem _⟩
  let shiftI : Pcell.FullSubcategory :=
    ⟨M.matlisDual⟦G.shift⟧, Pcell.le_shift G.shift M.matlisDual M.matlisDual_mem⟩
  Pcell.ι.mapIso (M.cellularFullyFaithful.preimageIso (X := cellR) (Y := shiftI) M.cellularRHomIso)

/-- Compatibility of `M.cellularGorensteinIso` with `G.rHomFromk`. -/
theorem mapIso_cellularGorensteinIso (M : CellularMoritaDuality G Pcell) :
    G.rHomFromk.mapIso M.cellularGorensteinIso = M.cellularRHomIso := by
  let cellR : Pcell.FullSubcategory :=
    ⟨M.localization.coloc.obj G.unitR, M.localization.coloc_mem _⟩
  let shiftI : Pcell.FullSubcategory :=
    ⟨M.matlisDual⟦G.shift⟧, Pcell.le_shift G.shift M.matlisDual M.matlisDual_mem⟩
  exact Iso.ext (M.cellularFullyFaithful.map_preimage
    (X := cellR) (Y := shiftI) M.cellularRHomIso.hom)

/-- Non-vanishing of $\mathrm{Cell}_k R$ in any `CellularMoritaDuality`. -/
theorem not_isZero_coloc_unitR (M : CellularMoritaDuality G Pcell) :
    ¬ IsZero (M.localization.coloc.obj G.unitR) := by
  intro h0
  have : G.rHomFromk.IsRightAdjoint := G.resAdj.isRightAdjoint
  have : IsIso (G.rHomFromk.map (M.localization.ε.app G.unitR)) :=
    M.isIso_rHom_counit G.unitR
  have hr0 : IsZero (G.rHomFromk.obj (M.localization.coloc.obj G.unitR)) :=
    G.rHomFromk.map_isZero h0
  exact G.not_isZero_rHom_unitR
    (hr0.of_iso (asIso (G.rHomFromk.map (M.localization.ε.app G.unitR))).symm)

/-- Non-vanishing of the cellular Matlis dual $I_k$ in any `CellularMoritaDuality`. -/
theorem not_isZero_matlisDual (M : CellularMoritaDuality G Pcell) :
    ¬ IsZero M.matlisDual := by
  intro h0
  have : G.rHomFromk.IsRightAdjoint := G.resAdj.isRightAdjoint
  exact G.nonZeroCoeff ((G.rHomFromk.map_isZero h0).of_iso M.matlisIso.symm)

/-- **Benson–Greenlees Local Duality Distinguished Triangle**: substituting
$\mathrm{Cell}_k R \cong \Sigma^a I_k$ into the Bousfield cellularization–completion triangle of
`G.unitR` yields a distinguished triangle
$\Sigma^a I_k \to R \to L_k R \to \Sigma(\Sigma^a I_k)$ in `ModR`. -/
theorem bensonGreenlees_distinguished (M : CellularMoritaDuality G Pcell) :
    Triangle.mk (M.cellularGorensteinIso.inv ≫ M.localization.ε.app G.unitR)
      (M.localization.η.app G.unitR)
      (M.localization.δ.app G.unitR ≫ (M.cellularGorensteinIso.hom)⟦(1 : ℤ)⟧') ∈
        distTriang ModR := by
  let e := M.cellularGorensteinIso
  refine isomorphic_distinguished _ (M.localization.distinguished G.unitR) _ ?_
  refine Triangle.isoMk _ _ e.symm (Iso.refl G.unitR) (Iso.refl (M.localization.loc.obj G.unitR))
    ?_ ?_ ?_
  · simp [e]
  · simp
  · dsimp
    rw [Category.id_comp, Category.assoc, ← (shiftFunctor ModR (1 : ℤ)).map_comp,
      e.hom_inv_id, (shiftFunctor ModR (1 : ℤ)).map_id, Category.comp_id]

end CellularMoritaDuality

/-- **Conditional Cellular Gorenstein Duality and Benson–Greenlees Local Duality Triangle**:
given a Gorenstein ring spectrum `G : GorensteinRingSpectrum ModR Modk` of shift $a$ together with
cellular Morita data `M : CellularMoritaDuality G Pcell` (generation of `Modk` by `coeffk`,
cellularization sequence for `Pcell`, Morita full faithfulness on `Pcell`, and cellular Matlis dual
`matlisDual`), there is a canonical `ModR`-isomorphism
`e : M.localization.coloc.obj G.unitR ≅ M.matlisDual⟦G.shift⟧` ($\mathrm{Cell}_k R \cong
\Sigma^a I_k$) compatible with $\mathrm{RHom}_R(k, -)$, fitting into the distinguished
Benson–Greenlees local duality triangle $\Sigma^a I_k \to R \to L_k R \to \Sigma(\Sigma^a I_k)$
with both $\mathrm{Cell}_k R$ and $I_k$ non-zero. -/
theorem dwyer_greenlees_iyengar_gorenstein_duality
    {ModR : Type u₁} [Category.{v₁} ModR] [HasZeroObject ModR] [Preadditive ModR]
    [HasShift ModR ℤ] [∀ n : ℤ, (shiftFunctor ModR n).Additive] [Pretriangulated ModR]
    {Modk : Type u₂} [Category.{v₂} Modk] [HasZeroObject Modk] [Preadditive Modk]
    [HasShift Modk ℤ] [∀ n : ℤ, (shiftFunctor Modk n).Additive] [Pretriangulated Modk]
    (G : GorensteinRingSpectrum ModR Modk) {Pcell : ObjectProperty ModR}
    [Pcell.IsStableUnderShift ℤ] (M : CellularMoritaDuality G Pcell) :
    (∃ e : M.localization.coloc.obj G.unitR ≅ M.matlisDual⟦G.shift⟧,
      G.rHomFromk.mapIso e = M.cellularRHomIso ∧
        Triangle.mk (e.inv ≫ M.localization.ε.app G.unitR)
          (M.localization.η.app G.unitR)
          (M.localization.δ.app G.unitR ≫ (e.hom)⟦(1 : ℤ)⟧') ∈ distTriang ModR) ∧
      ¬ IsZero (M.localization.coloc.obj G.unitR) ∧
      ¬ IsZero M.matlisDual :=
  ⟨⟨M.cellularGorensteinIso, M.mapIso_cellularGorensteinIso, M.bensonGreenlees_distinguished⟩,
    M.not_isZero_coloc_unitR, M.not_isZero_matlisDual⟩

/-! ### 3. Non-Degenerate Periodic and Aperiodic Witnesses -/

section ProductWitnessHelpers

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

private def inrZeroFunctor : C ⥤ C × C where
  obj V := ((0 : C), V)
  map f := ((0 : (0 : C) ⟶ (0 : C)), f)

private instance instCommShiftInrZero : (inrZeroFunctor C).CommShift ℤ where
  commShiftIso a :=
    NatIso.ofComponents
      (fun V ↦
        ((isZero_zero C).iso ((shiftFunctor C a).map_isZero (isZero_zero C))).prod
          (Iso.refl (V⟦a⟧)))
      (fun f ↦ Prod.hom_ext ((isZero_zero C).eq_of_src _ _)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  commShiftIso_zero := by
    ext V
    · exact (isZero_zero C).eq_of_src _ _
    · rw [Functor.CommShift.isoZero_hom_app]
      simp [inrZeroFunctor]
  commShiftIso_add a b := by
    ext V
    · exact (isZero_zero C).eq_of_src _ _
    · rw [Functor.CommShift.isoAdd_hom_app]
      simp [inrZeroFunctor]

private instance instIsTriangulatedInrZero : (inrZeroFunctor C).IsTriangulated where
  map_distinguished T hT := by
    have hZ0 : Triangle.mk (0 : (0 : C) ⟶ 0) (0 : (0 : C) ⟶ 0)
        ((0 : (0 : C) ⟶ (0 : C)) ≫
          ((isZero_zero C).iso ((shiftFunctor C (1 : ℤ)).map_isZero (isZero_zero C))).hom) ∈
          distTriang C := by
      refine isomorphic_distinguished _ (contractible_distinguished (0 : C)) _ ?_
      exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((isZero_zero C).eq_of_src _ _) ((isZero_zero C).eq_of_src _ _)
        ((isZero_zero C).eq_of_src _ _)
    have hEq : Triangle.mk T.mor₁ T.mor₂ (T.mor₃ ≫ 𝟙 (T.obj₁⟦(1 : ℤ)⟧)) = T := by
      cases T
      rw [Category.comp_id]
      rfl
    exact prod_triangle_distinguished hZ0 (hEq.symm ▸ hT)

private instance instCommShiftProdSnd :
    (CategoryTheory.Prod.snd C C).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by
    ext X
    simp
  commShiftIso_add _ _ := by
    ext X
    simp

private def prodSndInrZeroAdj : CategoryTheory.Prod.snd C C ⊣ inrZeroFunctor C :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X ↦ ((0 : X.1 ⟶ (0 : C)), 𝟙 X.2)
          naturality := fun _ _ _ ↦
            Prod.hom_ext ((isZero_zero C).eq_of_tgt _ _) (by simp [inrZeroFunctor]) }
      counit :=
        { app := fun V ↦ 𝟙 V
          naturality := fun _ _ _ ↦ by simp [inrZeroFunctor] }
      left_triangle := by
        ext X
        simp [inrZeroFunctor]
      right_triangle := by
        ext V
        · exact (isZero_zero C).eq_of_src _ _
        · simp [inrZeroFunctor] }

private def inrZeroProdSndAdj : inrZeroFunctor C ⊣ CategoryTheory.Prod.snd C C :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun V ↦ 𝟙 V
          naturality := fun _ _ _ ↦ by simp [inrZeroFunctor] }
      counit :=
        { app := fun X ↦ ((0 : (0 : C) ⟶ X.1), 𝟙 X.2)
          naturality := fun _ _ _ ↦
            Prod.hom_ext ((isZero_zero C).eq_of_src _ _) (by simp [inrZeroFunctor]) }
      left_triangle := by
        ext V
        · exact (isZero_zero C).eq_of_src _ _
        · simp [inrZeroFunctor]
      right_triangle := by
        ext X
        simp [inrZeroFunctor] }

private instance instCommShiftProdSndInrZeroAdj :
    (prodSndInrZeroAdj C).CommShift ℤ where
  commShift_unit :=
    { shift_comm := fun a ↦ by
        ext X
        · exact ((shiftFunctor C a).map_isZero (isZero_zero C)).eq_of_tgt _ _
        · have h2 : ((Functor.commShiftIso (inrZeroFunctor C) a).hom.app X.2).2 =
              𝟙 (X.2⟦a⟧) := rfl
          dsimp
          rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app]
          dsimp [prodSndInrZeroAdj]
          rw [h2]
          dsimp [inrZeroFunctor]
          simp }
  commShift_counit :=
    { shift_comm := fun a ↦ by
        ext V
        have h2 : ((Functor.commShiftIso (inrZeroFunctor C) a).hom.app V).2 = 𝟙 (V⟦a⟧) := rfl
        dsimp
        rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app]
        dsimp [prodSndInrZeroAdj]
        rw [h2]
        dsimp [inrZeroFunctor]
        simp }

private instance instCommShiftInrZeroProdSndAdj :
    (inrZeroProdSndAdj C).CommShift ℤ where
  commShift_unit :=
    { shift_comm := fun a ↦ by
        ext V
        have h2 : ((Functor.commShiftIso (inrZeroFunctor C) a).hom.app V).2 = 𝟙 (V⟦a⟧) := rfl
        dsimp
        rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app]
        dsimp [inrZeroProdSndAdj]
        rw [h2]
        dsimp [inrZeroFunctor]
        simp }
  commShift_counit :=
    { shift_comm := fun a ↦ by
        ext X
        · exact (isZero_zero C).eq_of_src _ _
        · have h2 : ((Functor.commShiftIso (inrZeroFunctor C) a).hom.app X.2).2 =
              𝟙 (X.2⟦a⟧) := rfl
          dsimp
          rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app]
          dsimp [inrZeroProdSndAdj]
          rw [h2]
          dsimp [inrZeroFunctor]
          simp }

private lemma isProxySmall_prod_diag (U : C) :
    IsProxySmall ((U, U) : C × C) ((inrZeroFunctor C).obj U) := by
  apply IsProxySmall.of_mem_thickClosure
  let r : Retract ((0 : C), U) (U, U) :=
    { i := ((0 : (0 : C) ⟶ U), 𝟙 U)
      r := ((0 : U ⟶ (0 : C)), 𝟙 U)
      retract := Prod.hom_ext ((isZero_zero C).eq_of_src _ _) (Category.id_comp (𝟙 U)) }
  exact ((ObjectProperty.singleton (U, U)).thickClosure).prop_of_retract r
    ((ObjectProperty.singleton (U, U)).le_thickClosure (U, U)
      ((ObjectProperty.singleton_iff _ _).mpr rfl))

private def prodSndCellularFullyFaithful :
    ((prodFstZeroIdeal C C).ι ⋙ CategoryTheory.Prod.snd C C).FullyFaithful where
  preimage {X Y} f := ObjectProperty.homMk ((0 : X.obj.1 ⟶ Y.obj.1), f)
  map_preimage _ := rfl
  preimage_map {X _} g := by
    ext
    · exact X.property.eq_of_src _ _
    · rfl

end ProductWitnessHelpers

/-! #### 3.1 Periodic Witness on `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ` -/

/-- Concrete non-degenerate `GorensteinRingSpectrum` of arbitrary shift `a : ℤ` on
`PeriodicVectorCat ℚ × PeriodicVectorCat ℚ` over `PeriodicVectorCat ℚ`, with
`unitR = (𝟙_, 𝟙_)` and `coeffk = 𝟙_`. -/
def periodicGorensteinSpectrum (a : ℤ) :
    GorensteinRingSpectrum
      (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ) where
  unitR := (𝟙_ (PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ))
  coeffk := 𝟙_ (PeriodicVectorCat ℚ)
  ext := CategoryTheory.Prod.snd (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)
  extCommShift := inferInstance
  res := inrZeroFunctor (PeriodicVectorCat ℚ)
  resCommShift := inferInstance
  resTriangulated := inferInstance
  rHomFromk := CategoryTheory.Prod.snd (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)
  rHomCommShift := inferInstance
  extAdj := prodSndInrZeroAdj (PeriodicVectorCat ℚ)
  extAdjCommShift := inferInstance
  resAdj := inrZeroProdSndAdj (PeriodicVectorCat ℚ)
  resAdjCommShift := inferInstance
  extUnitIso := Iso.refl (𝟙_ (PeriodicVectorCat ℚ))
  proxySmall := isProxySmall_prod_diag (PeriodicVectorCat ℚ) (𝟙_ (PeriodicVectorCat ℚ))
  shift := a
  gorensteinIso := Iso.refl (𝟙_ (PeriodicVectorCat ℚ))
  nonZeroCoeff := PeriodicVectorCat.not_isZero_unit ℚ

/-- The regular object of `periodicGorensteinSpectrum a` is `(𝟙_, 𝟙_)`. -/
@[simp]
theorem periodicGorensteinSpectrum_unitR (a : ℤ) :
    (periodicGorensteinSpectrum a).unitR =
      (𝟙_ (PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ)) := by
  rfl

/-- The residue coefficient object of `periodicGorensteinSpectrum a` is `𝟙_`. -/
@[simp]
theorem periodicGorensteinSpectrum_coeffk (a : ℤ) :
    (periodicGorensteinSpectrum a).coeffk = 𝟙_ (PeriodicVectorCat ℚ) := by
  rfl

/-- The extension functor of `periodicGorensteinSpectrum a` is `Prod.snd`. -/
@[simp]
theorem periodicGorensteinSpectrum_ext (a : ℤ) :
    (periodicGorensteinSpectrum a).ext =
      CategoryTheory.Prod.snd (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ) := by
  rfl

/-- The restriction functor of `periodicGorensteinSpectrum a` sends `V` to `(0, V)`. -/
@[simp]
theorem periodicGorensteinSpectrum_res_obj (a : ℤ) (V : PeriodicVectorCat ℚ) :
    (periodicGorensteinSpectrum a).res.obj V = ((0 : PeriodicVectorCat ℚ), V) := by
  rfl

/-- The derived Hom functor of `periodicGorensteinSpectrum a` is `Prod.snd`. -/
@[simp]
theorem periodicGorensteinSpectrum_rHomFromk (a : ℤ) :
    (periodicGorensteinSpectrum a).rHomFromk =
      CategoryTheory.Prod.snd (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ) := by
  rfl

/-- The Gorenstein shift of `periodicGorensteinSpectrum a` is `a`. -/
@[simp]
theorem periodicGorensteinSpectrum_shift (a : ℤ) :
    (periodicGorensteinSpectrum a).shift = a := by
  rfl

/-- Concrete `CellularMoritaDuality` witness for `periodicGorensteinSpectrum a` with respect to
`prodFstZeroIdeal (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)`. -/
def periodicCellularMoritaDuality (a : ℤ) :
    CellularMoritaDuality (periodicGorensteinSpectrum a)
      (prodFstZeroIdeal (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)) where
  coeffGenerates Y hY := by
    by_contra hnz
    obtain ⟨r⟩ := PeriodicVectorCat.retract_unit_of_not_isZero ℚ hnz
    have hi0 : r.i = 0 := by
      rw [← cancel_epi ((shiftFunctorZero (PeriodicVectorCat ℚ) ℤ).hom.app
          (𝟙_ (PeriodicVectorCat ℚ))), Limits.comp_zero]
      exact (shiftedRightOrthogonal_singleton_iff _ Y).mp hY 0
        ((shiftFunctorZero (PeriodicVectorCat ℚ) ℤ).hom.app (𝟙_ (PeriodicVectorCat ℚ)) ≫ r.i)
    have hid : 𝟙 (𝟙_ (PeriodicVectorCat ℚ)) = 0 := by
      rw [← r.retract, hi0, Limits.zero_comp]
    exact PeriodicVectorCat.not_isZero_unit ℚ ((IsZero.iff_id_eq_zero _).mpr hid)
  coeff_mem_cell := isZero_zero (PeriodicVectorCat ℚ)
  localization := prodFstLocalization (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)
  cellularFullyFaithful := prodSndCellularFullyFaithful (PeriodicVectorCat ℚ)
  matlisDual := ((0 : PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ))
  matlisDual_mem := isZero_zero (PeriodicVectorCat ℚ)
  matlisIso := Iso.refl (𝟙_ (PeriodicVectorCat ℚ))

/-- The Bousfield localization of `periodicCellularMoritaDuality a` is `prodFstLocalization`. -/
@[simp]
theorem periodicCellularMoritaDuality_localization (a : ℤ) :
    (periodicCellularMoritaDuality a).localization =
      prodFstLocalization (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ) := by
  rfl

/-- The Matlis dual of `periodicCellularMoritaDuality a` is `(0, 𝟙_)`. -/
@[simp]
theorem periodicCellularMoritaDuality_matlisDual (a : ℤ) :
    (periodicCellularMoritaDuality a).matlisDual =
      ((0 : PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ)) := by
  rfl

/-- **Strict Non-Degeneracy of `periodicCellularMoritaDuality`**: for every `a : ℤ`, both the
cellularization `coloc.obj unitR` AND the localization `loc.obj unitR` are non-zero, and `unitR`
does not lie in `thick(res(k))` (so proxy-smallness strictly generalizes generation by `k`). -/
theorem periodicCellularMoritaDuality_nondeg (a : ℤ) :
    let G := periodicGorensteinSpectrum a
    let M := periodicCellularMoritaDuality a
    ¬ IsZero (M.localization.coloc.obj G.unitR) ∧
      ¬ IsZero (M.localization.loc.obj G.unitR) ∧
      ¬ (ObjectProperty.singleton (G.res.obj G.coeffk)).thickClosure G.unitR := by
  intro G M
  refine ⟨M.not_isZero_coloc_unitR, ?_, ?_⟩
  · intro hloc0
    exact PeriodicVectorCat.not_isZero_unit ℚ
      ((CategoryTheory.Prod.fst _ _).map_isZero hloc0)
  · intro hmem
    let P := prodFstZeroIdeal (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)
    have hle : (ObjectProperty.singleton (G.res.obj G.coeffk)).thickClosure ≤ P := by
      rw [ObjectProperty.thickClosure_le_iff]
      intro Z hZ
      rw [ObjectProperty.singleton_iff] at hZ
      subst hZ
      exact isZero_zero (PeriodicVectorCat ℚ)
    exact PeriodicVectorCat.not_isZero_unit ℚ (hle G.unitR hmem)

/-- **Hypothesis-Sharpness Witness for `GorensteinRingSpectrum.eq_shift_of_iso`**: because
`PeriodicVectorCat ℚ` is $1$-periodic, `periodicGorensteinSpectrum 0` and
`periodicGorensteinSpectrum 1` share identical objects and functors `(unitR, coeffk, ext, res,
rHomFromk)` with distinct shifts `0 ≠ 1`, proving that the aperiodicity hypothesis in
`eq_shift_of_iso` cannot be omitted. -/
theorem periodicGorenstein_shift_nonunique :
    (periodicGorensteinSpectrum 0).unitR = (periodicGorensteinSpectrum 1).unitR ∧
      (periodicGorensteinSpectrum 0).coeffk = (periodicGorensteinSpectrum 1).coeffk ∧
      (periodicGorensteinSpectrum 0).ext = (periodicGorensteinSpectrum 1).ext ∧
      (periodicGorensteinSpectrum 0).res = (periodicGorensteinSpectrum 1).res ∧
      (periodicGorensteinSpectrum 0).rHomFromk = (periodicGorensteinSpectrum 1).rHomFromk ∧
      (periodicGorensteinSpectrum 0).shift = 0 ∧
      (periodicGorensteinSpectrum 1).shift = 1 ∧
      (periodicGorensteinSpectrum 0).shift ≠ (periodicGorensteinSpectrum 1).shift :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-! #### 3.2 Aperiodic Witness on `HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)` -/

private abbrev RatK : Type 1 := HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)

private def ratSingleZero : RatK :=
  (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)

private lemma not_isZero_ratModule : ¬ IsZero (ModuleCat.of ℚ ℚ) :=
  fun h ↦ not_subsingleton ℚ (ModuleCat.isZero_of_iff_subsingleton.mp h)

private lemma single_d_eq_zero (j : ℤ) (Q : ModuleCat.{0} ℚ) (a b : ℤ) :
    ((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) j).obj Q).d a b = 0 := by
  rcases eq_or_ne a j with rfl | ha
  · rcases eq_or_ne b a with rfl | hb
    · exact ((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) b).obj Q).shape b b (by simp)
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) a Q b hb).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) j Q a ha).eq_of_src _ _

private def singleObjHomologyIso (j : ℤ) (Q : ModuleCat.{0} ℚ) :
    ((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) j).obj Q).homology j ≅ Q :=
  let K := (HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) j).obj Q
  have : IsIso (K.iCycles j) :=
    K.isIso_iCycles j ((ComplexShape.up ℤ).next j) rfl (single_d_eq_zero j Q _ _)
  have : IsIso (K.homologyπ j) :=
    K.isIso_homologyπ ((ComplexShape.up ℤ).prev j) j rfl (single_d_eq_zero j Q _ _)
  (asIso (K.homologyπ j)).symm ≪≫ asIso (K.iCycles j) ≪≫
    HomologicalComplex.singleObjXSelf (.up ℤ) j Q

private lemma not_isZero_ratSingleZero : ¬ IsZero ratSingleZero := by
  intro h0
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (.up ℤ) 0
  let hFac := HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} ℚ) (.up ℤ) 0
  have hH0 : IsZero
      (((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) 0).obj (ModuleCat.of ℚ ℚ)).homology
        0) :=
    (H.map_isZero h0).of_iso (hFac.app _).symm
  exact not_isZero_ratModule (hH0.of_iso (singleObjHomologyIso 0 (ModuleCat.of ℚ ℚ)).symm)

/-- Concrete **aperiodic** shift-$0$ `GorensteinRingSpectrum` witness on
`HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ) × HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)` over
`HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)`, modeling the projection $\mathbb{Q} \times \mathbb{Q}
\to \mathbb{Q}$. -/
def ratHomotopyGorensteinSpectrum :
    GorensteinRingSpectrum
      (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ) × HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))
      (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) where
  unitR := (ratSingleZero, ratSingleZero)
  coeffk := ratSingleZero
  ext := CategoryTheory.Prod.snd RatK RatK
  extCommShift := inferInstance
  res := inrZeroFunctor RatK
  resCommShift := inferInstance
  resTriangulated := inferInstance
  rHomFromk := CategoryTheory.Prod.snd RatK RatK
  rHomCommShift := inferInstance
  extAdj := prodSndInrZeroAdj RatK
  extAdjCommShift := inferInstance
  resAdj := inrZeroProdSndAdj RatK
  resAdjCommShift := inferInstance
  extUnitIso := Iso.refl ratSingleZero
  proxySmall := isProxySmall_prod_diag RatK ratSingleZero
  shift := 0
  gorensteinIso := ((shiftFunctorZero RatK ℤ).app ratSingleZero).symm
  nonZeroCoeff := not_isZero_ratSingleZero

/-- The regular object of `ratHomotopyGorensteinSpectrum` is `(ℚ[0], ℚ[0])`. -/
@[simp]
theorem ratHomotopyGorensteinSpectrum_unitR :
    ratHomotopyGorensteinSpectrum.unitR =
      ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ),
        (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) := by
  rfl

/-- The residue coefficient object of `ratHomotopyGorensteinSpectrum` is `ℚ[0]`. -/
@[simp]
theorem ratHomotopyGorensteinSpectrum_coeffk :
    ratHomotopyGorensteinSpectrum.coeffk =
      (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ) := by
  rfl

/-- The extension functor of `ratHomotopyGorensteinSpectrum` is `Prod.snd`. -/
@[simp]
theorem ratHomotopyGorensteinSpectrum_ext :
    ratHomotopyGorensteinSpectrum.ext =
      CategoryTheory.Prod.snd
        (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))
        (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) := by
  rfl

/-- The restriction functor of `ratHomotopyGorensteinSpectrum` sends `V` to `(0, V)`. -/
@[simp]
theorem ratHomotopyGorensteinSpectrum_res_obj
    (V : HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) :
    ratHomotopyGorensteinSpectrum.res.obj V =
      ((0 : HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)), V) := by
  rfl

/-- The derived Hom functor of `ratHomotopyGorensteinSpectrum` is `Prod.snd`. -/
@[simp]
theorem ratHomotopyGorensteinSpectrum_rHomFromk :
    ratHomotopyGorensteinSpectrum.rHomFromk =
      CategoryTheory.Prod.snd
        (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))
        (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) := by
  rfl

/-- The Gorenstein shift of `ratHomotopyGorensteinSpectrum` is `0`. -/
@[simp]
theorem ratHomotopyGorensteinSpectrum_shift :
    ratHomotopyGorensteinSpectrum.shift = 0 := by
  rfl

/-- Concrete `CellularMoritaDuality` witness for `ratHomotopyGorensteinSpectrum`, with generation
of `HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)` by $\mathbb{Q}[0]$ supplied directly by compact
generation (`HomotopyCategory.isCompactGenerating_singleton_single_rat`). -/
def ratHomotopyCellularMoritaDuality :
    CellularMoritaDuality ratHomotopyGorensteinSpectrum
      (prodFstZeroIdeal
        (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))
        (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))) where
  coeffGenerates _ hY :=
    _root_.HomotopyCategory.isCompactGenerating_singleton_single_rat
      |>.isZero_of_forall_shift_hom_eq_zero hY
  coeff_mem_cell := isZero_zero RatK
  localization := prodFstLocalization RatK RatK
  cellularFullyFaithful := prodSndCellularFullyFaithful RatK
  matlisDual := ((0 : RatK), ratSingleZero)
  matlisDual_mem := isZero_zero RatK
  matlisIso := Iso.refl ratSingleZero

/-- The Bousfield localization of `ratHomotopyCellularMoritaDuality` is `prodFstLocalization`. -/
@[simp]
theorem ratHomotopyCellularMoritaDuality_localization :
    ratHomotopyCellularMoritaDuality.localization =
      prodFstLocalization
        (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))
        (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) := by
  rfl

/-- The Matlis dual of `ratHomotopyCellularMoritaDuality` is `(0, ℚ[0])`. -/
@[simp]
theorem ratHomotopyCellularMoritaDuality_matlisDual :
    ratHomotopyCellularMoritaDuality.matlisDual =
      ((0 : HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)),
        (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) := by
  rfl

/-- **Aperiodicity and Shift Uniqueness for `ratHomotopyGorensteinSpectrum`**: every Gorenstein
duality isomorphism $\mathrm{RHom}_R(k, R) \cong \Sigma^b k$ on `ratHomotopyGorensteinSpectrum`
forces $b = 0$, proved via the degree-$(-m)$ homology functor on
`HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)`. -/
theorem ratHomotopyGorensteinSpectrum_shift_unique {b : ℤ}
    (e : ratHomotopyGorensteinSpectrum.rHomFromk.obj ratHomotopyGorensteinSpectrum.unitR ≅
      ratHomotopyGorensteinSpectrum.coeffk⟦b⟧) :
    b = 0 := by
  refine ratHomotopyGorensteinSpectrum.eq_shift_of_iso ?_ e
  intro m n ⟨hiso⟩
  by_contra hne
  let Q := ModuleCat.of ℚ ℚ
  let em : ratSingleZero⟦m⟧ ≅
      (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) (-m)).obj Q :=
    ((HomotopyCategory.singleFunctors (ModuleCat.{0} ℚ)).shiftIso m (-m) 0 (by omega)).app Q
  let en : ratSingleZero⟦n⟧ ≅
      (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) (-n)).obj Q :=
    ((HomotopyCategory.singleFunctors (ModuleCat.{0} ℚ)).shiftIso n (-n) 0 (by omega)).app Q
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (.up ℤ) (-m)
  let hFac := HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} ℚ) (.up ℤ) (-m)
  let hIsoH :
      ((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) (-m)).obj Q).homology (-m) ≅
        ((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) (-n)).obj Q).homology (-m) :=
    (hFac.app ((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) (-m)).obj Q)).symm ≪≫
      H.mapIso (em.symm ≪≫ hiso ≪≫ en) ≪≫
      hFac.app ((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) (-n)).obj Q)
  have hRHS0 : IsZero
      (((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) (-n)).obj Q).homology (-m)) := by
    have hX0 : IsZero (((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) (-n)).obj Q).X (-m)) :=
      HomologicalComplex.isZero_single_obj_X (.up ℤ) (-n) Q (-m) (by omega)
    exact ShortComplex.isZero_homology_of_isZero_X₂ _ hX0
  have hLHS0 : IsZero
      (((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) (-m)).obj Q).homology (-m)) :=
    hRHS0.of_iso hIsoH
  have hQ0 : IsZero Q :=
    hLHS0.of_iso (singleObjHomologyIso (-m) Q).symm
  exact not_isZero_ratModule hQ0

end CellularMorita

end PaperLib.AlgebraicTopology.Spectra
