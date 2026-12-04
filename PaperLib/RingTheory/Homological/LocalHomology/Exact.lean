module

public import PaperLib.RingTheory.Homological.LocalHomology.Defs
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.AdicCompletion.Algebra

import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Tower.Exact
import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# `AdicCompletion`-Module Structure, Functoriality, and Long Exact Sequence of Local Homology

This file equips `generalizedLocalHomology i a M N` with its canonical `AdicCompletion a R`-module
structure, establishes `a`-adic Hausdorffness (`IsHausdorff a (generalizedLocalHomology i a M N)`),
constructs covariance `generalizedLocalHomology.mapRight` in the second variable `N`, proves the
long exact sequence of `Tor` in the second variable via the Horseshoe Lemma, and lifts it to the
covariant long exact sequence of `generalizedLocalHomology` for short exact sequences of Artinian
modules over a Noetherian ring via Mittag--Leffler vanishing of `lim¹`.

## Main declarations

- `PaperLib.LocalHomology.generalizedLocalHomology.instModuleAdicCompletion`,
  `PaperLib.LocalHomology.generalizedLocalHomology.instIsScalarTowerAdicCompletion`,
  `PaperLib.LocalHomology.generalizedLocalHomology.adicCompletion_smul_def`,
  `PaperLib.LocalHomology.generalizedLocalHomology.limπ_adicCompletion_smul`,
  `PaperLib.LocalHomology.generalizedLocalHomology.limπ_adicCompletion_smul_eq_smul`:
  coordinatewise `AdicCompletion a R` action on `generalizedLocalHomology i a M N`.
- `PaperLib.LocalHomology.generalizedLocalHomology.isHausdorff`:
  `IsHausdorff a (generalizedLocalHomology i a M N)`.
- `PaperLib.LocalHomology.localHomologyTower.mapRight`,
  `PaperLib.LocalHomology.generalizedLocalHomology.mapRight`,
  `PaperLib.LocalHomology.generalizedLocalHomology.mapRight_adicCompletion_smul`: functoriality
  in `N`.
- `PaperLib.ModuleCat.torConnecting`, `PaperLib.ModuleCat.torConnecting_naturality`,
  `PaperLib.ModuleCat.exact_tor_map_f_map_g`, `PaperLib.ModuleCat.exact_tor_map_g_connecting`,
  `PaperLib.ModuleCat.exact_tor_connecting_map_f`, `PaperLib.ModuleCat.surjective_tor_zero_map_g`:
  long exact sequence of `Tor` in the second variable via the Horseshoe Lemma.
- `PaperLib.LocalHomology.generalizedLocalHomology.δ`,
  `PaperLib.LocalHomology.generalizedLocalHomology.δ_adicCompletion_smul`,
  `PaperLib.LocalHomology.generalizedLocalHomology.exact_mapRight_f_mapRight_g`,
  `PaperLib.LocalHomology.generalizedLocalHomology.exact_mapRight_g_δ`,
  `PaperLib.LocalHomology.generalizedLocalHomology.exact_δ_mapRight_f`,
  `PaperLib.LocalHomology.generalizedLocalHomology.surjective_mapRight_zero_g`: covariant long
  exact sequence of generalized local homology for Artinian modules over a Noetherian ring.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Pointwise TensorProduct

namespace PaperLib

universe u

namespace LocalHomology

section AdicCompletionAction

variable {R : Type u} [CommRing R]

namespace generalizedLocalHomology

/-- Levelwise torsion hypothesis for `localHomologyTower i a M N` by `a^n`. -/
theorem isTorsionBySet_tower (i : ℕ) (a : _root_.Ideal R) (M N : _root_.ModuleCat.{u} R)
    (n : ℕ) :
    Module.IsTorsionBySet R ((localHomologyTower i a M N).obj (op n)) ↑(a ^ n) :=
  (Module.isTorsionBySet_iff_subset_annihilator R _).2
    (Ideal.pow_le_annihilator_localHomologyTower i a M N n)

private lemma tower_smul_mem_lim_aux (i : ℕ) (a : _root_.Ideal R) (M N : _root_.ModuleCat.{u} R)
    (r : AdicCompletion a R) (x : generalizedLocalHomology i a M N) :
    (fun n ↦ let _ := (isTorsionBySet_tower i a M N n).module;
      AdicCompletion.evalₐ a n r • π i a M N n x) ∈ (localHomologyTower i a M N).lim := by
  rw [(localHomologyTower i a M N).mem_lim]
  intro n
  obtain ⟨b, hb⟩ := _root_.Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ a (n + 1) r)
  have hbn : AdicCompletion.evalₐ a n r = _root_.Ideal.Quotient.mk (a ^ n) b := by
    rw [← AdicCompletion.factor_evalₐ (Nat.le_succ n) r, ← hb, _root_.Ideal.Quotient.factor_mk]
  dsimp only
  rw [← hb, Module.IsTorsionBySet.mk_smul, hbn, Module.IsTorsionBySet.mk_smul,
    (localHomologyTower i a M N).transition_def n, map_smul,
    ← (localHomologyTower i a M N).transition_def n, π_apply, π_apply]
  exact congrArg (b • ·)
    ((localHomologyTower i a M N).transition_coe_lim_succ (toLimEquiv i a M N x) n)

/-- Canonical `AdicCompletion a R`-module structure on `generalizedLocalHomology i a M N` defined
coordinatewise via `AdicCompletion.evalₐ a n`. -/
instance instModuleAdicCompletion (i : ℕ) (a : _root_.Ideal R)
    (M N : _root_.ModuleCat.{u} R) :
    Module (AdicCompletion a R) (generalizedLocalHomology i a M N) :=
  let smulFn (r : AdicCompletion a R) (x : generalizedLocalHomology i a M N) :
      generalizedLocalHomology i a M N :=
    (toLimEquiv i a M N).symm
      ⟨fun n ↦ let _ := (isTorsionBySet_tower i a M N n).module;
        AdicCompletion.evalₐ a n r • π i a M N n x,
        by exact tower_smul_mem_lim_aux i a M N r x⟩
  have hπ (r : AdicCompletion a R) (x : generalizedLocalHomology i a M N) (n : ℕ) :
      let _ := (isTorsionBySet_tower i a M N n).module
      π i a M N n (smulFn r x) = AdicCompletion.evalₐ a n r • π i a M N n x := by
    rw [π_apply]
    rfl
  { smul := smulFn
    one_smul := fun x ↦ by
      change smulFn 1 x = x
      ext n
      rw [hπ]
      let _ := (isTorsionBySet_tower i a M N n).module
      change AdicCompletion.evalₐ a n 1 • π i a M N n x = π i a M N n x
      rw [map_one, one_smul]
    mul_smul := fun r s x ↦ by
      change smulFn (r * s) x = smulFn r (smulFn s x)
      ext n
      rw [hπ, hπ, hπ]
      let _ := (isTorsionBySet_tower i a M N n).module
      change AdicCompletion.evalₐ a n (r * s) • π i a M N n x =
        AdicCompletion.evalₐ a n r • (AdicCompletion.evalₐ a n s • π i a M N n x)
      rw [map_mul, mul_smul]
    smul_zero := fun r ↦ by
      change smulFn r 0 = 0
      ext n
      rw [hπ, map_zero (π i a M N n)]
      let _ := (isTorsionBySet_tower i a M N n).module
      exact smul_zero _
    smul_add := fun r x y ↦ by
      change smulFn r (x + y) = smulFn r x + smulFn r y
      ext n
      rw [hπ, map_add, map_add, hπ, hπ]
      let _ := (isTorsionBySet_tower i a M N n).module
      exact smul_add _ _ _
    add_smul := fun r s x ↦ by
      change smulFn (r + s) x = smulFn r x + smulFn s x
      ext n
      rw [hπ, map_add (π i a M N n), hπ, hπ]
      let _ := (isTorsionBySet_tower i a M N n).module
      change AdicCompletion.evalₐ a n (r + s) • π i a M N n x =
        AdicCompletion.evalₐ a n r • π i a M N n x + AdicCompletion.evalₐ a n s • π i a M N n x
      rw [map_add, add_smul]
    zero_smul := fun x ↦ by
      change smulFn 0 x = 0
      ext n
      rw [hπ, map_zero (AdicCompletion.evalₐ a n), map_zero (π i a M N n)]
      let _ := (isTorsionBySet_tower i a M N n).module
      exact zero_smul _ _ }

/-- The `AdicCompletion a R`-module structure on `generalizedLocalHomology i a M N` extends the
underlying `R`-module structure. -/
instance instIsScalarTowerAdicCompletion (i : ℕ) (a : _root_.Ideal R)
    (M N : _root_.ModuleCat.{u} R) :
    IsScalarTower R (AdicCompletion a R) (generalizedLocalHomology i a M N) := by
  refine IsScalarTower.of_algebraMap_smul fun b x ↦ ?_
  ext n
  rw [π_apply, map_smul (π i a M N n)]
  let _ := (isTorsionBySet_tower i a M N n).module
  change AdicCompletion.evalₐ a n (algebraMap R (AdicCompletion a R) b) • π i a M N n x =
    b • π i a M N n x
  rw [AlgHom.commutes, _root_.Ideal.Quotient.algebraMap_eq, Module.IsTorsionBySet.mk_smul]

/-- Coordinatewise characterization of `AdicCompletion a R`-scalar multiplication on
`generalizedLocalHomology i a M N`. -/
theorem adicCompletion_smul_def (i : ℕ) (a : _root_.Ideal R) (M N : _root_.ModuleCat.{u} R)
    (r : AdicCompletion a R) (x : generalizedLocalHomology i a M N) (n : ℕ) :
    let _ := (isTorsionBySet_tower i a M N n).module
    π i a M N n (r • x) = AdicCompletion.evalₐ a n r • π i a M N n x := by
  rw [π_apply]
  rfl

/-- Compatibility of the `n`-th projection with `AdicCompletion a R`-scalar multiplication. -/
theorem limπ_adicCompletion_smul (i : ℕ) (a : _root_.Ideal R) (M N : _root_.ModuleCat.{u} R)
    (r : AdicCompletion a R) (x : generalizedLocalHomology i a M N) (n : ℕ) :
    let _ := (isTorsionBySet_tower i a M N n).module
    (localHomologyTower i a M N).limπ n (toLimEquiv i a M N (r • x)) =
      AdicCompletion.evalₐ a n r • (localHomologyTower i a M N).limπ n (toLimEquiv i a M N x) := by
  rw [TauCeti.ModuleTower.limπ_apply, TauCeti.ModuleTower.limπ_apply, ← π_apply, ← π_apply]
  exact adicCompletion_smul_def i a M N r x n

/-- Residue representative formula for `AdicCompletion a R`-scalar multiplication at level `n`. -/
theorem limπ_adicCompletion_smul_eq_smul (i : ℕ) (a : _root_.Ideal R) (M N : _root_.ModuleCat.{u} R)
    (r : AdicCompletion a R) (x : generalizedLocalHomology i a M N) (n : ℕ) (b : R)
    (hb : AdicCompletion.evalₐ a n r = _root_.Ideal.Quotient.mk (a ^ n) b) :
    π i a M N n (r • x) = b • π i a M N n x := by
  have h := adicCompletion_smul_def i a M N r x n
  dsimp only at h
  rw [h, hb, Module.IsTorsionBySet.mk_smul]

/-- `generalizedLocalHomology i a M N` is `a`-adically Hausdorff. -/
theorem isHausdorff (i : ℕ) (a : _root_.Ideal R) (M N : _root_.ModuleCat.{u} R) :
    IsHausdorff a (generalizedLocalHomology i a M N) := by
  rw [isHausdorff_iff]
  intro x hx
  ext t
  rw [map_zero]
  have hmem : x ∈ (a ^ t • (⊤ : Submodule R (generalizedLocalHomology i a M N))) :=
    SModEq.zero.1 (hx t)
  have hmap : π i a M N t x ∈
      (a ^ t • (⊤ : Submodule R ((localHomologyTower i a M N).obj (op t)))) := by
    have h1 : π i a M N t x ∈
        Submodule.map (π i a M N t)
          (a ^ t • (⊤ : Submodule R (generalizedLocalHomology i a M N))) :=
      Submodule.mem_map_of_mem hmem
    rw [Submodule.map_smul''] at h1
    exact Submodule.smul_mono (le_refl _) le_top h1
  have hbot : (a ^ t • (⊤ : Submodule R ((localHomologyTower i a M N).obj (op t)))) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    intro r hr y _
    rw [Submodule.mem_bot]
    exact Module.mem_annihilator.1 (Ideal.pow_le_annihilator_localHomologyTower i a M N t hr) y
  rw [hbot, Submodule.mem_bot] at hmap
  exact hmap

end generalizedLocalHomology

end AdicCompletionAction

section Functoriality

variable {R : Type u} [CommRing R]

namespace localHomologyTower

/-- Morphism of `localHomologyTower`s induced by `f : N ⟶ N'` in `_root_.ModuleCat.{u} R`. -/
def mapRight (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R)
    {N N' : _root_.ModuleCat.{u} R} (f : N ⟶ N') :
    localHomologyTower i a M N ⟶ localHomologyTower i a M N' where
  app n := ((Tor (_root_.ModuleCat.{u} R) i).obj
    (_root_.ModuleCat.of R (M ⧸ (a ^ n.unop • (⊤ : Submodule R M))))).map f
  naturality _ _ g := (((Tor (_root_.ModuleCat.{u} R) i).map (_root_.ModuleCat.ofHom
    (Submodule.factor (Submodule.smul_mono_left
      (_root_.Ideal.pow_le_pow_right (leOfHom g.unop)))))).naturality f).symm

@[simp]
theorem mapRight_app (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R)
    {N N' : _root_.ModuleCat.{u} R} (f : N ⟶ N') (n : ℕ) :
    (mapRight i a M f).app (op n) = ((Tor (_root_.ModuleCat.{u} R) i).obj
      (_root_.ModuleCat.of R (M ⧸ (a ^ n • (⊤ : Submodule R M))))).map f := by rfl

end localHomologyTower

namespace generalizedLocalHomology

/-- Covariant functoriality `generalizedLocalHomology i a M N ⟶ generalizedLocalHomology i a M N'`
induced by `f : N ⟶ N'`. -/
def mapRight (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R)
    {N N' : _root_.ModuleCat.{u} R} (f : N ⟶ N') :
    generalizedLocalHomology i a M N ⟶ generalizedLocalHomology i a M N' :=
  _root_.ModuleCat.ofHom ((toLimEquiv i a M N').symm.toLinearMap ∘ₗ
    TauCeti.ModuleTower.limMap (localHomologyTower.mapRight i a M f) ∘ₗ
    (toLimEquiv i a M N).toLinearMap)

theorem π_mapRight (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R)
    {N N' : _root_.ModuleCat.{u} R} (f : N ⟶ N') (n : ℕ) (x : generalizedLocalHomology i a M N) :
    π i a M N' n (mapRight i a M f x) =
      ((localHomologyTower.mapRight i a M f).app (op n)) (π i a M N n x) := by
  have h := LinearMap.congr_fun
    (TauCeti.ModuleTower.limπ_comp_limMap (localHomologyTower.mapRight i a M f) n)
    (toLimEquiv i a M N x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.ModuleTower.limπ_apply,
    TauCeti.ModuleTower.limπ_apply] at h
  rw [π_apply, π_apply]
  change (toLimEquiv i a M N' ((toLimEquiv i a M N').symm
      (TauCeti.ModuleTower.limMap (localHomologyTower.mapRight i a M f)
        (toLimEquiv i a M N x))) : (localHomologyTower i a M N').Product) n = _
  rw [LinearEquiv.apply_symm_apply]
  exact h

@[simp]
theorem mapRight_id (i : ℕ) (a : _root_.Ideal R) (M N : _root_.ModuleCat.{u} R) :
    mapRight i a M (𝟙 N) = 𝟙 (generalizedLocalHomology i a M N) := by
  ext x n
  simp only [_root_.ModuleCat.hom_id, LinearMap.id_apply, π_mapRight,
    localHomologyTower.mapRight_app]
  change ((((tensoringLeft (_root_.ModuleCat.{u} R)).obj _).leftDerived i).map (𝟙 N))
    (π i a M N n x) = π i a M N n x
  rw [CategoryTheory.Functor.map_id]
  rfl

@[simp]
theorem mapRight_comp (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R)
    {N₁ N₂ N₃ : _root_.ModuleCat.{u} R} (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) :
    mapRight i a M (f ≫ g) = mapRight i a M f ≫ mapRight i a M g := by
  ext x n
  simp only [_root_.ModuleCat.hom_comp, LinearMap.comp_apply, π_mapRight,
    localHomologyTower.mapRight_app]
  change ((((tensoringLeft (_root_.ModuleCat.{u} R)).obj _).leftDerived i).map (f ≫ g))
    (π i a M N₁ n x) =
    ((((tensoringLeft (_root_.ModuleCat.{u} R)).obj _).leftDerived i).map g)
      (((((tensoringLeft (_root_.ModuleCat.{u} R)).obj _).leftDerived i).map f) (π i a M N₁ n x))
  rw [Functor.map_comp]
  rfl

/-- `generalizedLocalHomology.mapRight` is `AdicCompletion a R`-linear. -/
@[simp]
theorem mapRight_adicCompletion_smul (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R)
    {N N' : _root_.ModuleCat.{u} R} (f : N ⟶ N') (r : AdicCompletion a R)
    (x : generalizedLocalHomology i a M N) :
    mapRight i a M f (r • x) = r • mapRight i a M f x := by
  ext n
  obtain ⟨b, hb⟩ := _root_.Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ a n r)
  rw [π_mapRight, limπ_adicCompletion_smul_eq_smul i a M N r x n b hb.symm,
    limπ_adicCompletion_smul_eq_smul i a M N' r (mapRight i a M f x) n b hb.symm,
    π_mapRight, map_smul]

/-- `generalizedLocalHomology.mapRight` bundled as an `AdicCompletion a R`-linear map. -/
def mapRightLinearMap (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R)
    {N N' : _root_.ModuleCat.{u} R} (f : N ⟶ N') :
    generalizedLocalHomology i a M N →ₗ[AdicCompletion a R] generalizedLocalHomology i a M N' where
  toFun := mapRight i a M f
  map_add' := map_add (mapRight i a M f).hom
  map_smul' := mapRight_adicCompletion_smul i a M f

end generalizedLocalHomology

end Functoriality

end LocalHomology

section HorseshoeTor

variable {R : Type u} [CommRing R]

private def mkResolutionFromSyzygies (P Z : ℕ → _root_.ModuleCat.{u} R)
    (hproj : ∀ n, Projective (P n)) (π : ∀ n, P n ⟶ Z n) (hepi : ∀ n, Epi (π n))
    (ι : ∀ n, Z (n + 1) ⟶ P n) (hcomp : ∀ n, ι n ≫ π n = 0)
    (hk : ∀ n, IsLimit (KernelFork.ofι (ι n) (hcomp n))) :
    ProjectiveResolution (Z 0) :=
  let C : ChainComplex (_root_.ModuleCat.{u} R) ℕ :=
    ChainComplex.of P (fun n ↦ π (n + 1) ≫ ι n) fun n ↦ by
      rw [Category.assoc, ← Category.assoc (ι (n + 1)), hcomp (n + 1), zero_comp, comp_zero]
  have hexact_at : ∀ n, (ShortComplex.mk (π (n + 1) ≫ ι n) (π n) (by
      rw [Category.assoc, hcomp n, comp_zero])).Exact := by
    intro n
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    let fx : _root_.ModuleCat.of R R ⟶ P n :=
      _root_.ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
    have hfx : fx ≫ π n = 0 := by
      ext
      simp [fx, hx]
    let g : _root_.ModuleCat.of R R ⟶ Z (n + 1) := (hk n).lift (KernelFork.ofι fx hfx)
    have hg : g ≫ ι n = fx := (hk n).fac (KernelFork.ofι fx hfx) WalkingParallelPair.zero
    have _ := hepi (n + 1)
    obtain ⟨y, hy⟩ :=
      (_root_.ModuleCat.epi_iff_surjective (π (n + 1))).1 inferInstance (g (1 : R))
    refine ⟨y, ?_⟩
    rw [ConcreteCategory.comp_apply, hy, ← ConcreteCategory.comp_apply, hg]
    simp [fx]
  { complex := C
    projective := hproj
    π := (ChainComplex.toSingle₀Equiv C (Z 0)).symm
      ⟨π 0, by
        change (π 1 ≫ ι 0) ≫ π 0 = 0
        rw [Category.assoc, hcomp 0, comp_zero]⟩
    quasiIso := ⟨fun n ↦ by
      cases n with
      | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
        simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂,
          ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
        refine ⟨?_, hepi 0⟩
        have h0 : C.d 1 0 = π 1 ≫ ι 0 := ChainComplex.of_d P (fun k ↦ π (k + 1) ≫ ι k) 0
        have hSC : ShortComplex.mk (C.d 1 0) (π 0)
            (by rw [h0, Category.assoc, hcomp 0, comp_zero]) ≅
            ShortComplex.mk (π 1 ≫ ι 0) (π 0)
            (by rw [Category.assoc, hcomp 0, comp_zero]) :=
          ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [h0]) (by simp)
        exact ShortComplex.exact_of_iso hSC.symm (hexact_at 0)
      | succ n =>
        rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
          HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
          ShortComplex.moduleCat_exact_iff]
        intro x hx
        have hn : C.d (n + 1) n = π (n + 1) ≫ ι n :=
          ChainComplex.of_d P (fun k ↦ π (k + 1) ≫ ι k) n
        have hn1 : C.d (n + 2) (n + 1) = π (n + 2) ≫ ι (n + 1) :=
          ChainComplex.of_d P (fun k ↦ π (k + 1) ≫ ι k) (n + 1)
        change C.d (n + 1) n x = 0 at hx
        rw [hn, ConcreteCategory.comp_apply] at hx
        have hmono : Mono (ι n) := mono_of_isLimit_fork (hk n)
        have hx0 : π (n + 1) x = 0 :=
          (_root_.ModuleCat.mono_iff_injective (ι n)).1 hmono (hx.trans (map_zero _).symm)
        obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hexact_at (n + 1)) x hx0
        refine ⟨y, ?_⟩
        change C.d (n + 2) (n + 1) y = x
        rw [hn1]
        exact hy⟩ }

private structure HorseshoeStep (Z : ShortComplex (_root_.ModuleCat.{u} R))
    (hZ : Z.ShortExact) where
  P₁ : _root_.ModuleCat.{u} R
  P₃ : _root_.ModuleCat.{u} R
  proj₁ : Projective P₁
  proj₃ : Projective P₃
  π₁ : P₁ ⟶ Z.X₁
  π₂ : P₁ ⊞ P₃ ⟶ Z.X₂
  π₃ : P₃ ⟶ Z.X₃
  epi₁ : Epi π₁
  epi₂ : Epi π₂
  epi₃ : Epi π₃
  comm₁₂ : biprod.inl ≫ π₂ = π₁ ≫ Z.f
  comm₂₃ : π₂ ≫ Z.g = biprod.snd ≫ π₃

attribute [instance] HorseshoeStep.proj₁ HorseshoeStep.proj₃
  HorseshoeStep.epi₁ HorseshoeStep.epi₂ HorseshoeStep.epi₃

private def mkHorseshoeStep (Z : ShortComplex (_root_.ModuleCat.{u} R)) (hZ : Z.ShortExact) :
    HorseshoeStep Z hZ :=
  let P₁ := Projective.over Z.X₁
  let P₃ := Projective.over Z.X₃
  let π₁ := Projective.π Z.X₁
  let π₃ := Projective.π Z.X₃
  have _ : Epi Z.g := hZ.epi_g
  let s : P₃ ⟶ Z.X₂ := Projective.factorThru π₃ Z.g
  let π₂ : P₁ ⊞ P₃ ⟶ Z.X₂ := biprod.desc (π₁ ≫ Z.f) s
  have comm₁₂ : biprod.inl ≫ π₂ = π₁ ≫ Z.f := biprod.inl_desc _ _
  have comm₂₃ : π₂ ≫ Z.g = biprod.snd ≫ π₃ := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_desc_assoc, Category.assoc, Z.zero, comp_zero,
        biprod.inl_snd_assoc, zero_comp]
    · rw [biprod.inr_desc_assoc, Projective.factorThru_comp, biprod.inr_snd_assoc]
  have epi₂ : Epi π₂ := by
    rw [_root_.ModuleCat.epi_iff_surjective]
    intro z₂
    obtain ⟨p₃, hp₃⟩ := (_root_.ModuleCat.epi_iff_surjective π₃).1 inferInstance (Z.g z₂)
    have hz₂ : Z.g (z₂ - s p₃) = 0 := by
      rw [map_sub, sub_eq_zero, ← ConcreteCategory.comp_apply, Projective.factorThru_comp, hp₃]
    obtain ⟨z₁, hz₁⟩ := (ShortComplex.moduleCat_exact_iff Z).1 hZ.exact (z₂ - s p₃) hz₂
    obtain ⟨p₁, hp₁⟩ := (_root_.ModuleCat.epi_iff_surjective π₁).1 inferInstance z₁
    refine ⟨(biprod.inl : P₁ ⟶ P₁ ⊞ P₃) p₁ + (biprod.inr : P₃ ⟶ P₁ ⊞ P₃) p₃, ?_⟩
    rw [map_add, ← ConcreteCategory.comp_apply, comm₁₂, ConcreteCategory.comp_apply, hp₁, hz₁,
      ← ConcreteCategory.comp_apply, biprod.inr_desc, sub_add_cancel]
  { P₁ := P₁
    P₃ := P₃
    proj₁ := inferInstance
    proj₃ := inferInstance
    π₁ := π₁
    π₂ := π₂
    π₃ := π₃
    epi₁ := inferInstance
    epi₂ := epi₂
    epi₃ := inferInstance
    comm₁₂ := comm₁₂
    comm₂₃ := comm₂₃ }

private def HorseshoeStep.nextZ {Z : ShortComplex (_root_.ModuleCat.{u} R)} {hZ : Z.ShortExact}
    (st : HorseshoeStep Z hZ) : ShortComplex (_root_.ModuleCat.{u} R) where
  X₁ := kernel st.π₁
  X₂ := kernel st.π₂
  X₃ := kernel st.π₃
  f := kernel.map st.π₁ st.π₂ biprod.inl Z.f st.comm₁₂.symm
  g := kernel.map st.π₂ st.π₃ biprod.snd Z.g st.comm₂₃
  zero := by
    rw [← cancel_mono (kernel.ι st.π₃), zero_comp, Category.assoc, kernel.lift_ι,
      kernel.lift_ι_assoc, Category.assoc, biprod.inl_snd, comp_zero]

private lemma HorseshoeStep.nextZ_shortExact {Z : ShortComplex (_root_.ModuleCat.{u} R)}
    {hZ : Z.ShortExact} (st : HorseshoeStep Z hZ) : st.nextZ.ShortExact := by
  have _ : Mono Z.f := hZ.mono_f
  have hmono : Mono st.nextZ.f := by
    have h1 : Mono (kernel.ι st.π₁) := inferInstance
    have h2 : Mono (biprod.inl : st.P₁ ⟶ st.P₁ ⊞ st.P₃) := inferInstance
    have hcomp : Mono (kernel.ι st.π₁ ≫ (biprod.inl : st.P₁ ⟶ st.P₁ ⊞ st.P₃)) :=
      mono_comp (kernel.ι st.π₁) (biprod.inl : st.P₁ ⟶ st.P₁ ⊞ st.P₃)
    have hfac : st.nextZ.f ≫ kernel.ι st.π₂ = kernel.ι st.π₁ ≫ biprod.inl := kernel.lift_ι _ _ _
    exact @mono_of_mono_fac (_root_.ModuleCat.{u} R) _ _ _ _ (kernel.ι st.π₂) st.nextZ.f
      (kernel.ι st.π₁ ≫ biprod.inl) hcomp hfac
  have hexact : st.nextZ.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x₂ hx₂
    dsimp only [HorseshoeStep.nextZ] at x₂ hx₂
    have h1 : (kernel.map st.π₂ st.π₃ biprod.snd Z.g st.comm₂₃) x₂ = 0 := hx₂
    have h2 : kernel.ι st.π₃ ((kernel.map st.π₂ st.π₃ biprod.snd Z.g st.comm₂₃) x₂) = 0 := by
      rw [h1, map_zero]
    rw [← ConcreteCategory.comp_apply, kernel.lift_ι, ConcreteCategory.comp_apply] at h2
    let p₁ : st.P₁ := (biprod.fst : st.P₁ ⊞ st.P₃ ⟶ st.P₁) (kernel.ι st.π₂ x₂)
    have htot : (biprod.inl : st.P₁ ⟶ st.P₁ ⊞ st.P₃) p₁ = kernel.ι st.π₂ x₂ := by
      have h := ConcreteCategory.congr_hom biprod.total (kernel.ι st.π₂ x₂)
      simp only [_root_.ModuleCat.hom_add, _root_.ModuleCat.hom_comp, LinearMap.add_apply,
        LinearMap.comp_apply, _root_.ModuleCat.hom_id, LinearMap.id_apply] at h
      rw [h2, map_zero, add_zero] at h
      exact h
    have hp₁ : st.π₁ p₁ = 0 := by
      apply (_root_.ModuleCat.mono_iff_injective Z.f).1 inferInstance
      rw [map_zero, ← ConcreteCategory.comp_apply, ← st.comm₁₂, ConcreteCategory.comp_apply,
        htot, ← ConcreteCategory.comp_apply, kernel.condition]
      rfl
    let f₁ : _root_.ModuleCat.of R R ⟶ st.P₁ :=
      _root_.ModuleCat.ofHom (LinearMap.toSpanSingleton R st.P₁ p₁)
    have hf₁ : f₁ ≫ st.π₁ = 0 := by
      ext
      simp [f₁, hp₁]
    let K₁ : _root_.ModuleCat.{u} R := kernel st.π₁
    let g₁ : _root_.ModuleCat.of R R ⟶ K₁ := kernel.lift st.π₁ f₁ hf₁
    let x₁ : K₁ := g₁ (1 : R)
    have hx₁ : kernel.ι st.π₁ x₁ = p₁ := by
      have h := ConcreteCategory.congr_hom (kernel.lift_ι st.π₁ f₁ hf₁) (1 : R)
      rw [ConcreteCategory.comp_apply] at h
      exact h.trans (one_smul R p₁)
    refine ⟨x₁, (_root_.ModuleCat.mono_iff_injective (kernel.ι st.π₂)).1 inferInstance ?_⟩
    change (kernel.ι st.π₂) (kernel.map st.π₁ st.π₂ biprod.inl Z.f st.comm₁₂.symm x₁) =
      (kernel.ι st.π₂) x₂
    rw [← ConcreteCategory.comp_apply, kernel.lift_ι, ConcreteCategory.comp_apply, hx₁, htot]
  have hepi : Epi st.nextZ.g := by
    rw [_root_.ModuleCat.epi_iff_surjective]
    intro x₃
    dsimp only [HorseshoeStep.nextZ] at x₃
    let p₃ : st.P₃ := kernel.ι st.π₃ x₃
    have hp₃ : st.π₃ p₃ = 0 := by
      have h := ConcreteCategory.congr_hom (kernel.condition st.π₃) x₃
      rw [ConcreteCategory.comp_apply] at h
      exact h
    let s : st.P₃ ⟶ Z.X₂ := biprod.inr ≫ st.π₂
    have hsZ : Z.g (s p₃) = 0 := by
      dsimp only [s]
      rw [← ConcreteCategory.comp_apply, Category.assoc, st.comm₂₃, ← Category.assoc,
        @biprod.inr_snd (_root_.ModuleCat.{u} R) _ _ st.P₁ st.P₃, Category.id_comp, hp₃]
    obtain ⟨z₁, hz₁⟩ := (ShortComplex.moduleCat_exact_iff Z).1 hZ.exact (s p₃) hsZ
    obtain ⟨p₁, hp₁⟩ := (_root_.ModuleCat.epi_iff_surjective st.π₁).1 inferInstance z₁
    let inl : st.P₁ ⟶ st.P₁ ⊞ st.P₃ := biprod.inl
    let inr : st.P₃ ⟶ st.P₁ ⊞ st.P₃ := biprod.inr
    let p₂ : ↥(st.P₁ ⊞ st.P₃) := inl (-p₁) + inr p₃
    have hp₂ : st.π₂ p₂ = 0 := by
      dsimp only [p₂, inl, inr]
      rw [map_add, ← ConcreteCategory.comp_apply, st.comm₁₂, ConcreteCategory.comp_apply, map_neg,
        hp₁, map_neg, hz₁]
      dsimp only [s]
      rw [ConcreteCategory.comp_apply, neg_add_cancel]
    let f₂ : _root_.ModuleCat.of R R ⟶ st.P₁ ⊞ st.P₃ :=
      _root_.ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(st.P₁ ⊞ st.P₃) p₂)
    have hf₂ : f₂ ≫ st.π₂ = 0 := by
      ext
      simp [f₂, hp₂]
    let K₂ : _root_.ModuleCat.{u} R := kernel st.π₂
    let g₂ : _root_.ModuleCat.of R R ⟶ K₂ := kernel.lift st.π₂ f₂ hf₂
    let x₂ : K₂ := g₂ (1 : R)
    have hx₂ : kernel.ι st.π₂ x₂ = p₂ := by
      have h := ConcreteCategory.congr_hom (kernel.lift_ι st.π₂ f₂ hf₂) (1 : R)
      rw [ConcreteCategory.comp_apply] at h
      exact h.trans (one_smul R p₂)
    refine ⟨x₂, (_root_.ModuleCat.mono_iff_injective (kernel.ι st.π₃)).1 inferInstance ?_⟩
    change (kernel.ι st.π₃) (kernel.map st.π₂ st.π₃ biprod.snd Z.g st.comm₂₃ x₂) =
      (kernel.ι st.π₃) x₃
    rw [← ConcreteCategory.comp_apply, kernel.lift_ι, ConcreteCategory.comp_apply, hx₂]
    dsimp only [p₂, inl, inr]
    rw [map_add, ← ConcreteCategory.comp_apply,
      @biprod.inl_snd (_root_.ModuleCat.{u} R) _ _ st.P₁ st.P₃,
      ← ConcreteCategory.comp_apply,
      @biprod.inr_snd (_root_.ModuleCat.{u} R) _ _ st.P₁ st.P₃]
    simp [p₃]
  exact ShortComplex.ShortExact.mk' hexact hmono hepi

private def horseshoeSyz {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) :
    ℕ → { Z : ShortComplex (_root_.ModuleCat.{u} R) // Z.ShortExact }
  | 0 => ⟨S, hS⟩
  | n + 1 =>
    let prev := horseshoeSyz hS n
    ⟨(mkHorseshoeStep prev.1 prev.2).nextZ, (mkHorseshoeStep prev.1 prev.2).nextZ_shortExact⟩

private def horseshoeStepAt {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (n : ℕ) :
    HorseshoeStep (horseshoeSyz hS n).1 (horseshoeSyz hS n).2 :=
  mkHorseshoeStep (horseshoeSyz hS n).1 (horseshoeSyz hS n).2

private def horseshoeι₁ {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) (n : ℕ) :
    (horseshoeSyz hS (n + 1)).1.X₁ ⟶ (horseshoeStepAt hS n).P₁ :=
  kernel.ι (horseshoeStepAt hS n).π₁

private lemma horseshoeι₁_comp {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (n : ℕ) :
    horseshoeι₁ hS n ≫ (horseshoeStepAt hS n).π₁ = 0 :=
  kernel.condition _

private def horseshoeι₂ {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) (n : ℕ) :
    (horseshoeSyz hS (n + 1)).1.X₂ ⟶ (horseshoeStepAt hS n).P₁ ⊞ (horseshoeStepAt hS n).P₃ :=
  kernel.ι (horseshoeStepAt hS n).π₂

private lemma horseshoeι₂_comp {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (n : ℕ) :
    horseshoeι₂ hS n ≫ (horseshoeStepAt hS n).π₂ = 0 :=
  kernel.condition _

private def horseshoeι₃ {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) (n : ℕ) :
    (horseshoeSyz hS (n + 1)).1.X₃ ⟶ (horseshoeStepAt hS n).P₃ :=
  kernel.ι (horseshoeStepAt hS n).π₃

private lemma horseshoeι₃_comp {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (n : ℕ) :
    horseshoeι₃ hS n ≫ (horseshoeStepAt hS n).π₃ = 0 :=
  kernel.condition _

private lemma horseshoeι₁_comp_inl {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (n : ℕ) :
    horseshoeι₁ hS n ≫ (biprod.inl : (horseshoeStepAt hS n).P₁ ⟶
      (horseshoeStepAt hS n).P₁ ⊞ (horseshoeStepAt hS n).P₃) =
      (horseshoeSyz hS (n + 1)).1.f ≫ horseshoeι₂ hS n :=
  (kernel.lift_ι _ _ _).symm

private lemma horseshoeι₂_comp_snd {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (n : ℕ) :
    horseshoeι₂ hS n ≫ (biprod.snd : (horseshoeStepAt hS n).P₁ ⊞ (horseshoeStepAt hS n).P₃ ⟶
      (horseshoeStepAt hS n).P₃) =
      (horseshoeSyz hS (n + 1)).1.g ≫ horseshoeι₃ hS n :=
  (kernel.lift_ι _ _ _).symm

private def horseshoeRes₁ {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) :
    ProjectiveResolution S.X₁ :=
  mkResolutionFromSyzygies
    (fun n ↦ (horseshoeStepAt hS n).P₁)
    (fun n ↦ (horseshoeSyz hS n).1.X₁)
    (fun n ↦ (horseshoeStepAt hS n).proj₁)
    (fun n ↦ (horseshoeStepAt hS n).π₁)
    (fun n ↦ (horseshoeStepAt hS n).epi₁)
    (horseshoeι₁ hS)
    (horseshoeι₁_comp hS)
    (fun _ ↦ kernelIsKernel _)

private def horseshoeRes₂ {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) :
    ProjectiveResolution S.X₂ :=
  mkResolutionFromSyzygies
    (fun n ↦ (horseshoeStepAt hS n).P₁ ⊞ (horseshoeStepAt hS n).P₃)
    (fun n ↦ (horseshoeSyz hS n).1.X₂)
    (fun n ↦ by
      have _ := (horseshoeStepAt hS n).proj₁
      have _ := (horseshoeStepAt hS n).proj₃
      exact inferInstance)
    (fun n ↦ (horseshoeStepAt hS n).π₂)
    (fun n ↦ (horseshoeStepAt hS n).epi₂)
    (horseshoeι₂ hS)
    (horseshoeι₂_comp hS)
    (fun _ ↦ kernelIsKernel _)

private def horseshoeRes₃ {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) :
    ProjectiveResolution S.X₃ :=
  mkResolutionFromSyzygies
    (fun n ↦ (horseshoeStepAt hS n).P₃)
    (fun n ↦ (horseshoeSyz hS n).1.X₃)
    (fun n ↦ (horseshoeStepAt hS n).proj₃)
    (fun n ↦ (horseshoeStepAt hS n).π₃)
    (fun n ↦ (horseshoeStepAt hS n).epi₃)
    (horseshoeι₃ hS)
    (horseshoeι₃_comp hS)
    (fun _ ↦ kernelIsKernel _)

private lemma horseshoeRes₁_π_f_zero {S : ShortComplex (_root_.ModuleCat.{u} R)}
    (hS : S.ShortExact) :
    (horseshoeRes₁ hS).π.f 0 = (horseshoeStepAt hS 0).π₁ :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private lemma horseshoeRes₂_π_f_zero {S : ShortComplex (_root_.ModuleCat.{u} R)}
    (hS : S.ShortExact) :
    (horseshoeRes₂ hS).π.f 0 = (horseshoeStepAt hS 0).π₂ :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private lemma horseshoeRes₃_π_f_zero {S : ShortComplex (_root_.ModuleCat.{u} R)}
    (hS : S.ShortExact) :
    (horseshoeRes₃ hS).π.f 0 = (horseshoeStepAt hS 0).π₃ :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private def horseshoeMapF {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) :
    (horseshoeRes₁ hS).complex ⟶ (horseshoeRes₂ hS).complex where
  f n := (biprod.inl : (horseshoeStepAt hS n).P₁ ⟶
    (horseshoeStepAt hS n).P₁ ⊞ (horseshoeStepAt hS n).P₃)
  comm' i j hij := by
    rcases hij with rfl
    simp only [horseshoeRes₁, horseshoeRes₂, mkResolutionFromSyzygies, ChainComplex.of_d]
    rw [Category.assoc, horseshoeι₁_comp_inl,
      ← Category.assoc ((horseshoeStepAt hS (j + 1)).π₁),
      ← (horseshoeStepAt hS (j + 1)).comm₁₂, Category.assoc]

private def horseshoeMapG {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) :
    (horseshoeRes₂ hS).complex ⟶ (horseshoeRes₃ hS).complex where
  f n := (biprod.snd : (horseshoeStepAt hS n).P₁ ⊞ (horseshoeStepAt hS n).P₃ ⟶
    (horseshoeStepAt hS n).P₃)
  comm' i j hij := by
    rcases hij with rfl
    simp only [horseshoeRes₂, horseshoeRes₃, mkResolutionFromSyzygies, ChainComplex.of_d]
    rw [Category.assoc, horseshoeι₂_comp_snd,
      ← Category.assoc ((horseshoeStepAt hS (j + 1)).π₂),
      (horseshoeStepAt hS (j + 1)).comm₂₃, Category.assoc]

private lemma horseshoeMapF_comp_π {S : ShortComplex (_root_.ModuleCat.{u} R)}
    (hS : S.ShortExact) :
    horseshoeMapF hS ≫ (horseshoeRes₂ hS).π =
      (horseshoeRes₁ hS).π ≫ (ChainComplex.single₀ (_root_.ModuleCat.{u} R)).map S.f := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  cases n with
  | zero =>
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
      horseshoeRes₁_π_f_zero, horseshoeRes₂_π_f_zero]
    exact (horseshoeStepAt hS 0).comm₁₂
  | succ k =>
    have hzero : IsZero (((ChainComplex.single₀ (_root_.ModuleCat.{u} R)).obj S.X₂).X (k + 1)) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 S.X₂ (k + 1) (by simp)
    exact hzero.eq_of_tgt _ _

private lemma horseshoeMapG_comp_π {S : ShortComplex (_root_.ModuleCat.{u} R)}
    (hS : S.ShortExact) :
    horseshoeMapG hS ≫ (horseshoeRes₃ hS).π =
      (horseshoeRes₂ hS).π ≫ (ChainComplex.single₀ (_root_.ModuleCat.{u} R)).map S.g := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  cases n with
  | zero =>
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
      horseshoeRes₂_π_f_zero, horseshoeRes₃_π_f_zero]
    exact (horseshoeStepAt hS 0).comm₂₃.symm
  | succ k =>
    have hzero : IsZero (((ChainComplex.single₀ (_root_.ModuleCat.{u} R)).obj S.X₃).X (k + 1)) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 S.X₃ (k + 1) (by simp)
    exact hzero.eq_of_tgt _ _

private def tensorHorseshoeShortComplex {S : ShortComplex (_root_.ModuleCat.{u} R)}
    (hS : S.ShortExact)
    (X : _root_.ModuleCat.{u} R) : ShortComplex (ChainComplex (_root_.ModuleCat.{u} R) ℕ) :=
  let F := (tensoringLeft (_root_.ModuleCat.{u} R)).obj X
  ShortComplex.mk
    ((F.mapHomologicalComplex _).map (horseshoeMapF hS))
    ((F.mapHomologicalComplex _).map (horseshoeMapG hS))
    (by
      rw [← Functor.map_comp]
      have hfg : horseshoeMapF hS ≫ horseshoeMapG hS = 0 := by
        refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
        exact biprod.inl_snd
      rw [hfg, Functor.map_zero])

private lemma tensorHorseshoeShortComplex_shortExact {S : ShortComplex (_root_.ModuleCat.{u} R)}
    (hS : S.ShortExact) (X : _root_.ModuleCat.{u} R) :
    (tensorHorseshoeShortComplex hS X).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  let F := (tensoringLeft (_root_.ModuleCat.{u} R)).obj X
  let P₁ := (horseshoeStepAt hS n).P₁
  let P₃ := (horseshoeStepAt hS n).P₃
  let Sn : ShortComplex (_root_.ModuleCat.{u} R) :=
    ShortComplex.mk (biprod.inl : P₁ ⟶ P₁ ⊞ P₃) (biprod.snd : P₁ ⊞ P₃ ⟶ P₃) biprod.inl_snd
  let sn : Sn.Splitting :=
    { r := biprod.fst
      s := biprod.inr
      f_r := biprod.inl_fst
      s_g := biprod.inr_snd
      id := biprod.total }
  exact (sn.map F).shortExact

namespace ModuleCat

/-- Connecting homomorphism `Tor_{i+1}^R(X, S.X₃) ⟶ Tor_i^R(X, S.X₁)` associated with a short
exact sequence `S : 0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` in `_root_.ModuleCat.{u} R`. -/
def torConnecting {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (X : _root_.ModuleCat.{u} R) (i : ℕ) :
    ((Tor (_root_.ModuleCat.{u} R) (i + 1)).obj X).obj S.X₃ ⟶
      ((Tor (_root_.ModuleCat.{u} R) i).obj X).obj S.X₁ :=
  let F := (tensoringLeft (_root_.ModuleCat.{u} R)).obj X
  ((horseshoeRes₃ hS).isoLeftDerivedObj F (i + 1)).hom ≫
    (tensorHorseshoeShortComplex_shortExact hS X).δ (i + 1) i rfl ≫
    ((horseshoeRes₁ hS).isoLeftDerivedObj F i).inv

/-- Naturality of `torConnecting hS - i` in the first variable `X`. -/
@[reassoc]
theorem torConnecting_naturality {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    {X Y : _root_.ModuleCat.{u} R} (φ : X ⟶ Y) (i : ℕ) :
    ((Tor (_root_.ModuleCat.{u} R) (i + 1)).map φ).app S.X₃ ≫ torConnecting hS Y i =
      torConnecting hS X i ≫ ((Tor (_root_.ModuleCat.{u} R) i).map φ).app S.X₁ := by
  let α := (tensoringLeft (_root_.ModuleCat.{u} R)).map φ
  let Φ : tensorHorseshoeShortComplex hS X ⟶ tensorHorseshoeShortComplex hS Y :=
    { τ₁ := (NatTrans.mapHomologicalComplex α _).app (horseshoeRes₁ hS).complex
      τ₂ := (NatTrans.mapHomologicalComplex α _).app (horseshoeRes₂ hS).complex
      τ₃ := (NatTrans.mapHomologicalComplex α _).app (horseshoeRes₃ hS).complex
      comm₁₂ := ((NatTrans.mapHomologicalComplex α _).naturality (horseshoeMapF hS)).symm
      comm₂₃ := ((NatTrans.mapHomologicalComplex α _).naturality (horseshoeMapG hS)).symm }
  have hδ := HomologicalComplex.HomologySequence.δ_naturality Φ
    (tensorHorseshoeShortComplex_shortExact hS X)
    (tensorHorseshoeShortComplex_shortExact hS Y) (i + 1) i rfl
  have hnat₃ := ProjectiveResolution.leftDerived_app_eq α (horseshoeRes₃ hS) (i + 1)
  have hnat₁ := ProjectiveResolution.leftDerived_app_eq α (horseshoeRes₁ hS) i
  have h1 : (NatTrans.leftDerived α (i + 1)).app S.X₃ ≫
      ((horseshoeRes₃ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj Y) (i + 1)).hom =
      ((horseshoeRes₃ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) (i + 1)).hom ≫
        (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
          (ComplexShape.down ℕ) (i + 1)).map Φ.τ₃ := by
    rw [hnat₃, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have h2 : (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
        (ComplexShape.down ℕ) i).map Φ.τ₁ ≫
      ((horseshoeRes₁ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj Y) i).inv =
      ((horseshoeRes₁ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) i).inv ≫
        (NatTrans.leftDerived α i).app S.X₁ := by
    rw [hnat₁, ← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rfl
  have hmid : (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
        (ComplexShape.down ℕ) (i + 1)).map Φ.τ₃ ≫
      (tensorHorseshoeShortComplex_shortExact hS Y).δ (i + 1) i rfl =
      (tensorHorseshoeShortComplex_shortExact hS X).δ (i + 1) i rfl ≫
      (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
        (ComplexShape.down ℕ) i).map Φ.τ₁ := by
    rw [HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyFunctor_map]
    exact hδ.symm
  change (NatTrans.leftDerived α (i + 1)).app S.X₃ ≫
      (((horseshoeRes₃ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj Y) (i + 1)).hom ≫
        (tensorHorseshoeShortComplex_shortExact hS Y).δ (i + 1) i rfl ≫
        ((horseshoeRes₁ hS).isoLeftDerivedObj
          ((tensoringLeft (_root_.ModuleCat.{u} R)).obj Y) i).inv) =
      (((horseshoeRes₃ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) (i + 1)).hom ≫
        (tensorHorseshoeShortComplex_shortExact hS X).δ (i + 1) i rfl ≫
        ((horseshoeRes₁ hS).isoLeftDerivedObj
          ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) i).inv) ≫
      (NatTrans.leftDerived α i).app S.X₁
  have s1 : (NatTrans.leftDerived α (i + 1)).app S.X₃ ≫
      (((horseshoeRes₃ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj Y) (i + 1)).hom ≫
        (tensorHorseshoeShortComplex_shortExact hS Y).δ (i + 1) i rfl ≫
        ((horseshoeRes₁ hS).isoLeftDerivedObj
          ((tensoringLeft (_root_.ModuleCat.{u} R)).obj Y) i).inv) =
      ((horseshoeRes₃ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) (i + 1)).hom ≫
        ((HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
          (ComplexShape.down ℕ) (i + 1)).map Φ.τ₃ ≫
        (tensorHorseshoeShortComplex_shortExact hS Y).δ (i + 1) i rfl) ≫
        ((horseshoeRes₁ hS).isoLeftDerivedObj
          ((tensoringLeft (_root_.ModuleCat.{u} R)).obj Y) i).inv := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [h1]
    exact Category.assoc _ _ _
  have s2 : ((horseshoeRes₃ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) (i + 1)).hom ≫
        ((HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
          (ComplexShape.down ℕ) (i + 1)).map Φ.τ₃ ≫
        (tensorHorseshoeShortComplex_shortExact hS Y).δ (i + 1) i rfl) ≫
        ((horseshoeRes₁ hS).isoLeftDerivedObj
          ((tensoringLeft (_root_.ModuleCat.{u} R)).obj Y) i).inv =
      ((horseshoeRes₃ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) (i + 1)).hom ≫
        ((tensorHorseshoeShortComplex_shortExact hS X).δ (i + 1) i rfl ≫
        (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
          (ComplexShape.down ℕ) i).map Φ.τ₁) ≫
        ((horseshoeRes₁ hS).isoLeftDerivedObj
          ((tensoringLeft (_root_.ModuleCat.{u} R)).obj Y) i).inv :=
    congrArg (fun k ↦ ((horseshoeRes₃ hS).isoLeftDerivedObj
      ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) (i + 1)).hom ≫ k ≫
      ((horseshoeRes₁ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj Y) i).inv) hmid
  have s3 : ((horseshoeRes₃ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) (i + 1)).hom ≫
        ((tensorHorseshoeShortComplex_shortExact hS X).δ (i + 1) i rfl ≫
        (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
          (ComplexShape.down ℕ) i).map Φ.τ₁) ≫
        ((horseshoeRes₁ hS).isoLeftDerivedObj
          ((tensoringLeft (_root_.ModuleCat.{u} R)).obj Y) i).inv =
      (((horseshoeRes₃ hS).isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) (i + 1)).hom ≫
        (tensorHorseshoeShortComplex_shortExact hS X).δ (i + 1) i rfl ≫
        ((horseshoeRes₁ hS).isoLeftDerivedObj
          ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) i).inv) ≫
        (NatTrans.leftDerived α i).app S.X₁ := by
    refine (congrArg (((horseshoeRes₃ hS).isoLeftDerivedObj
      ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) (i + 1)).hom ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm
    exact ((Category.assoc _ _ _).trans
      (congrArg ((tensorHorseshoeShortComplex_shortExact hS X).δ (i + 1) i rfl ≫ ·) h2)).trans
      (Category.assoc _ _ _).symm
  exact s1.trans (s2.trans s3)

private lemma exact_of_iso_conj {A₁ A₂ A₃ B₁ B₂ B₃ : _root_.ModuleCat.{u} R}
    (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) (e₃ : A₃ ≅ B₃) (u : B₁ ⟶ B₂) (v : B₂ ⟶ B₃)
    (huv : u ≫ v = 0) (hex : (ShortComplex.mk u v huv).Exact) :
    Function.Exact (e₁.hom ≫ u ≫ e₂.inv).hom (e₂.hom ≫ v ≫ e₃.inv).hom := by
  have hex' : (ShortComplex.mk (e₁.hom ≫ u ≫ e₂.inv) (e₂.hom ≫ v ≫ e₃.inv)
      (by simp [reassoc_of% huv])).Exact := by
    have eS : ShortComplex.mk (e₁.hom ≫ u ≫ e₂.inv) (e₂.hom ≫ v ≫ e₃.inv)
        (by simp [reassoc_of% huv]) ≅ ShortComplex.mk u v huv :=
      ShortComplex.isoMk e₁ e₂ e₃ (by simp) (by simp)
    exact ShortComplex.exact_of_iso eS.symm hex
  intro x₂
  constructor
  · intro hx₂
    obtain ⟨x₁, hx₁⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex' x₂ hx₂
    exact ⟨x₁, hx₁⟩
  · rintro ⟨x₁, rfl⟩
    have h0 : (e₁.hom ≫ u ≫ e₂.inv) ≫ (e₂.hom ≫ v ≫ e₃.inv) = 0 := by simp [reassoc_of% huv]
    exact ConcreteCategory.congr_hom h0 x₁

/-- Exactness of `Tor_i^R(X, S.X₁) ⟶ Tor_i^R(X, S.X₂) ⟶ Tor_i^R(X, S.X₃)`. -/
theorem exact_tor_map_f_map_g {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (X : _root_.ModuleCat.{u} R) (i : ℕ) :
    Function.Exact (((Tor (_root_.ModuleCat.{u} R) i).obj X).map S.f).hom
      (((Tor (_root_.ModuleCat.{u} R) i).obj X).map S.g).hom := by
  let F := (tensoringLeft (_root_.ModuleCat.{u} R)).obj X
  change Function.Exact ((F.leftDerived i).map S.f).hom ((F.leftDerived i).map S.g).hom
  rw [Functor.leftDerived_map_eq F i S.f (horseshoeMapF hS) (horseshoeMapF_comp_π hS),
    Functor.leftDerived_map_eq F i S.g (horseshoeMapG hS) (horseshoeMapG_comp_π hS)]
  exact exact_of_iso_conj
    ((horseshoeRes₁ hS).isoLeftDerivedObj F i)
    ((horseshoeRes₂ hS).isoLeftDerivedObj F i)
    ((horseshoeRes₃ hS).isoLeftDerivedObj F i)
    _ _ _ ((tensorHorseshoeShortComplex_shortExact hS X).homology_exact₂ i)

/-- Exactness of `Tor_{i+1}^R(X, S.X₂) ⟶ Tor_{i+1}^R(X, S.X₃) ⟶ Tor_i^R(X, S.X₁)`. -/
theorem exact_tor_map_g_connecting {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (X : _root_.ModuleCat.{u} R) (i : ℕ) :
    Function.Exact (((Tor (_root_.ModuleCat.{u} R) (i + 1)).obj X).map S.g).hom
      (torConnecting hS X i).hom := by
  let F := (tensoringLeft (_root_.ModuleCat.{u} R)).obj X
  change Function.Exact ((F.leftDerived (i + 1)).map S.g).hom (torConnecting hS X i).hom
  rw [Functor.leftDerived_map_eq F (i + 1) S.g (horseshoeMapG hS) (horseshoeMapG_comp_π hS)]
  exact exact_of_iso_conj
    ((horseshoeRes₂ hS).isoLeftDerivedObj F (i + 1))
    ((horseshoeRes₃ hS).isoLeftDerivedObj F (i + 1))
    ((horseshoeRes₁ hS).isoLeftDerivedObj F i)
    _ _ _ ((tensorHorseshoeShortComplex_shortExact hS X).homology_exact₃ (i + 1) i rfl)

/-- Exactness of `Tor_{i+1}^R(X, S.X₃) ⟶ Tor_i^R(X, S.X₁) ⟶ Tor_i^R(X, S.X₂)`. -/
theorem exact_tor_connecting_map_f {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (X : _root_.ModuleCat.{u} R) (i : ℕ) :
    Function.Exact (torConnecting hS X i).hom
      (((Tor (_root_.ModuleCat.{u} R) i).obj X).map S.f).hom := by
  let F := (tensoringLeft (_root_.ModuleCat.{u} R)).obj X
  change Function.Exact (torConnecting hS X i).hom ((F.leftDerived i).map S.f).hom
  rw [Functor.leftDerived_map_eq F i S.f (horseshoeMapF hS) (horseshoeMapF_comp_π hS)]
  exact exact_of_iso_conj
    ((horseshoeRes₃ hS).isoLeftDerivedObj F (i + 1))
    ((horseshoeRes₁ hS).isoLeftDerivedObj F i)
    ((horseshoeRes₂ hS).isoLeftDerivedObj F i)
    _ _ _ ((tensorHorseshoeShortComplex_shortExact hS X).homology_exact₁ (i + 1) i rfl)

/-- Surjectivity of `Tor_0^R(X, S.X₂) ⟶ Tor_0^R(X, S.X₃)`. -/
theorem surjective_tor_zero_map_g {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (X : _root_.ModuleCat.{u} R) :
    Function.Surjective (((Tor (_root_.ModuleCat.{u} R) 0).obj X).map S.g).hom := by
  let F := (tensoringLeft (_root_.ModuleCat.{u} R)).obj X
  change Function.Surjective ((F.leftDerived 0).map S.g).hom
  rw [Functor.leftDerived_map_eq F 0 S.g (horseshoeMapG hS) (horseshoeMapG_comp_π hS)]
  have _ : Epi (tensorHorseshoeShortComplex hS X).g :=
    (tensorHorseshoeShortComplex_shortExact hS X).epi_g
  have hepiH : Epi (HomologicalComplex.homologyMap (tensorHorseshoeShortComplex hS X).g 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
      (tensorHorseshoeShortComplex hS X).g 0 fun j hj ↦ by cases hj
  have hsurjH : Function.Surjective
      ((F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
          (ComplexShape.down ℕ) 0).map
        (horseshoeMapG hS)).hom :=
    (_root_.ModuleCat.epi_iff_surjective _).1 hepiH
  have hsurj₂ : Function.Surjective ((horseshoeRes₂ hS).isoLeftDerivedObj F 0).hom.hom :=
    ((horseshoeRes₂ hS).isoLeftDerivedObj F 0).toLinearEquiv.surjective
  have hsurj₃ : Function.Surjective ((horseshoeRes₃ hS).isoLeftDerivedObj F 0).inv.hom :=
    ((horseshoeRes₃ hS).isoLeftDerivedObj F 0).toLinearEquiv.symm.surjective
  simpa only [_root_.ModuleCat.hom_comp, LinearMap.coe_comp] using
    (hsurj₃.comp hsurjH).comp hsurj₂

end ModuleCat

end HorseshoeTor

namespace LocalHomology

section LocalHomologyLongExact

variable {R : Type u} [CommRing R]

private lemma limMap_surjective_of_isArtinian {F G : TauCeti.ModuleTower.{u} R}
    [∀ n, IsArtinian R (F.obj (op n))] (β : F ⟶ G)
    (hβ : ∀ n, Function.Surjective (β.app (op n)).hom) :
    Function.Surjective (TauCeti.ModuleTower.limMap β) := by
  let K : TauCeti.ModuleTower.{u} R :=
    { obj := fun n ↦ _root_.ModuleCat.of R (LinearMap.ker (β.app n).hom)
      map := fun {m n} f ↦ _root_.ModuleCat.ofHom
        ((F.map f).hom.restrict fun x hx ↦ by
          rw [LinearMap.mem_ker] at hx ⊢
          have hnat := LinearMap.congr_fun
            (congrArg _root_.ModuleCat.Hom.hom (β.naturality f)) x
          simp only [_root_.ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
          rw [hx, map_zero] at hnat
          exact hnat)
      map_id := fun n ↦ by
        ext ⟨x, hx⟩
        exact ConcreteCategory.congr_hom (F.map_id n) x
      map_comp := fun f g ↦ by
        ext ⟨x, hx⟩
        exact ConcreteCategory.congr_hom (F.map_comp f g) x }
  let k : K ⟶ F :=
    { app := fun n ↦ _root_.ModuleCat.ofHom (LinearMap.ker (β.app n).hom).subtype
      naturality := fun m n f ↦ by
        ext ⟨x, hx⟩
        rfl }
  have hk_inj : ∀ n, Function.Injective (k.app (op n)).hom := fun _ ↦ Subtype.val_injective
  have hex : ∀ n, Function.Exact (k.app (op n)).hom (β.app (op n)).hom := by
    intro n x
    change (β.app (op n)).hom x = 0 ↔ x ∈ Set.range (LinearMap.ker (β.app (op n)).hom).subtype
    simp
  have _ : ∀ n, IsArtinian R (K.obj (op n)) := fun n ↦
    isArtinian_of_injective (k.app (op n)).hom (hk_inj n)
  have hML : K.IsMittagLeffler := TauCeti.ModuleTower.isMittagLeffler_of_isArtinian K
  have _ : Subsingleton K.limOne :=
    TauCeti.ModuleTower.subsingleton_limOne_of_isMittagLeffler K hML
  exact TauCeti.ModuleTower.limMap_surjective_of_subsingleton_limOne hex hβ

private lemma exact_limMap_of_isArtinian {F G H : TauCeti.ModuleTower.{u} R}
    [∀ n, IsArtinian R (F.obj (op n))] (α : F ⟶ G) (β : G ⟶ H)
    (hex : ∀ n, Function.Exact (α.app (op n)).hom (β.app (op n)).hom) :
    Function.Exact (TauCeti.ModuleTower.limMap α) (TauCeti.ModuleTower.limMap β) := by
  let I : TauCeti.ModuleTower.{u} R :=
    { obj := fun n ↦ _root_.ModuleCat.of R (LinearMap.range (α.app n).hom)
      map := fun {m n} f ↦ _root_.ModuleCat.ofHom
        ((G.map f).hom.restrict fun y hy ↦ by
          rcases hy with ⟨x, rfl⟩
          have hnat := LinearMap.congr_fun
            (congrArg _root_.ModuleCat.Hom.hom (α.naturality f)) x
          simp only [_root_.ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
          exact ⟨(F.map f).hom x, hnat⟩)
      map_id := fun n ↦ by
        ext ⟨y, hy⟩
        exact ConcreteCategory.congr_hom (G.map_id n) y
      map_comp := fun f g ↦ by
        ext ⟨y, hy⟩
        exact ConcreteCategory.congr_hom (G.map_comp f g) y }
  let p : F ⟶ I :=
    { app := fun n ↦ _root_.ModuleCat.ofHom (LinearMap.rangeRestrict (α.app n).hom)
      naturality := fun m n f ↦ by
        ext x
        dsimp only [I]
        simp only [_root_.ModuleCat.hom_comp, LinearMap.comp_apply, _root_.ModuleCat.hom_ofHom]
        have hnat := LinearMap.congr_fun (congrArg _root_.ModuleCat.Hom.hom (α.naturality f)) x
        simp only [_root_.ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
        exact hnat }
  let ι : I ⟶ G :=
    { app := fun n ↦ _root_.ModuleCat.ofHom (LinearMap.range (α.app n).hom).subtype
      naturality := fun m n f ↦ by
        ext ⟨y, hy⟩
        rfl }
  have hp_surj : ∀ n, Function.Surjective (p.app (op n)).hom := fun n ↦
    LinearMap.surjective_rangeRestrict (α.app (op n)).hom
  have hι_inj : ∀ n, Function.Injective (ι.app (op n)).hom := fun _ ↦ Subtype.val_injective
  have hex_ιβ : ∀ n, Function.Exact (ι.app (op n)).hom (β.app (op n)).hom := by
    intro n y
    rw [hex n y]
    change y ∈ Set.range (α.app (op n)).hom ↔
      y ∈ Set.range (LinearMap.range (α.app (op n)).hom).subtype
    simp
  have hp_lim : Function.Surjective (TauCeti.ModuleTower.limMap p) :=
    limMap_surjective_of_isArtinian p hp_surj
  have hex_lim : Function.Exact (TauCeti.ModuleTower.limMap ι)
      (TauCeti.ModuleTower.limMap β) :=
    TauCeti.ModuleTower.exact_limMap hι_inj hex_ιβ
  have hcomp : α = p ≫ ι := by
    ext n x
    rfl
  rw [hcomp, TauCeti.ModuleTower.limMap_comp, LinearMap.coe_comp]
  intro y
  simpa [hp_lim.range_comp] using hex_lim y

private lemma isArtinian_localHomologyTower [IsNoetherianRing R] (i : ℕ) (a : _root_.Ideal R)
    (M N : _root_.ModuleCat.{u} R) [Module.Finite R M] [IsArtinian R N] (n : ℕ) :
    IsArtinian R ((localHomologyTower i a M N).obj (op n)) := by
  let Q := _root_.ModuleCat.of R (M ⧸ (a ^ n • (⊤ : Submodule R M)))
  have _ : Module.Finite R Q := Module.Finite.quotient R (a ^ n • (⊤ : Submodule R M))
  exact ModuleCat.isArtinian_tor i Q N

namespace localHomologyTower

/-- Morphism of `localHomologyTower`s induced by `ModuleCat.torConnecting hS - i`. -/
def connecting {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R) :
    localHomologyTower (i + 1) a M S.X₃ ⟶ localHomologyTower i a M S.X₁ where
  app n := ModuleCat.torConnecting hS
    (_root_.ModuleCat.of R (M ⧸ (a ^ n.unop • (⊤ : Submodule R M)))) i
  naturality m n g := by
    rcases m with ⟨m⟩
    rcases n with ⟨n⟩
    have hg : g = (homOfLE (leOfHom g.unop)).op := Subsingleton.elim _ _
    rw [hg, localHomologyTower_map, localHomologyTower_map]
    exact ModuleCat.torConnecting_naturality hS (_root_.ModuleCat.ofHom
      (Submodule.factor (Submodule.smul_mono_left
        (_root_.Ideal.pow_le_pow_right (leOfHom g.unop))))) i

@[simp]
theorem connecting_app {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R) (n : ℕ) :
    (connecting hS i a M).app (op n) =
      ModuleCat.torConnecting hS
        (_root_.ModuleCat.of R (M ⧸ (a ^ n • (⊤ : Submodule R M)))) i := by rfl

end localHomologyTower

namespace generalizedLocalHomology

/-- Connecting homomorphism
`generalizedLocalHomology (i + 1) a M S.X₃ ⟶ generalizedLocalHomology i a M S.X₁`
for a short exact sequence `S : 0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`. -/
def δ {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R) :
    generalizedLocalHomology (i + 1) a M S.X₃ ⟶ generalizedLocalHomology i a M S.X₁ :=
  _root_.ModuleCat.ofHom ((toLimEquiv i a M S.X₁).symm.toLinearMap ∘ₗ
    TauCeti.ModuleTower.limMap (localHomologyTower.connecting hS i a M) ∘ₗ
    (toLimEquiv (i + 1) a M S.X₃).toLinearMap)

theorem π_δ {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R) (n : ℕ)
    (x : generalizedLocalHomology (i + 1) a M S.X₃) :
    π i a M S.X₁ n (δ hS i a M x) =
      ModuleCat.torConnecting hS (_root_.ModuleCat.of R (M ⧸ (a ^ n • (⊤ : Submodule R M)))) i
        (π (i + 1) a M S.X₃ n x) := by
  have h := LinearMap.congr_fun
    (TauCeti.ModuleTower.limπ_comp_limMap (localHomologyTower.connecting hS i a M) n)
    (toLimEquiv (i + 1) a M S.X₃ x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.ModuleTower.limπ_apply,
    TauCeti.ModuleTower.limπ_apply] at h
  rw [π_apply, π_apply]
  change (toLimEquiv i a M S.X₁ ((toLimEquiv i a M S.X₁).symm
      (TauCeti.ModuleTower.limMap (localHomologyTower.connecting hS i a M)
        (toLimEquiv (i + 1) a M S.X₃ x))) : (localHomologyTower i a M S.X₁).Product) n = _
  rw [LinearEquiv.apply_symm_apply]
  exact h

/-- `generalizedLocalHomology.δ` is `AdicCompletion a R`-linear. -/
@[simp]
theorem δ_adicCompletion_smul {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R) (r : AdicCompletion a R)
    (x : generalizedLocalHomology (i + 1) a M S.X₃) :
    δ hS i a M (r • x) = r • δ hS i a M x := by
  ext n
  obtain ⟨b, hb⟩ := _root_.Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ a n r)
  rw [π_δ, limπ_adicCompletion_smul_eq_smul (i + 1) a M S.X₃ r x n b hb.symm,
    limπ_adicCompletion_smul_eq_smul i a M S.X₁ r (δ hS i a M x) n b hb.symm, π_δ]
  exact map_smul
    (ModuleCat.torConnecting hS
      (_root_.ModuleCat.of R (M ⧸ (a ^ n • (⊤ : Submodule R M)))) i).hom b
    (π (i + 1) a M S.X₃ n x)

/-- `generalizedLocalHomology.δ` bundled as an `AdicCompletion a R`-linear map. -/
def δLinearMap {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact)
    (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R) :
    generalizedLocalHomology (i + 1) a M S.X₃ →ₗ[AdicCompletion a R]
      generalizedLocalHomology i a M S.X₁ where
  toFun := δ hS i a M
  map_add' := map_add (δ hS i a M).hom
  map_smul' := δ_adicCompletion_smul hS i a M

/-- Exactness of
`generalizedLocalHomology i a M S.X₁ ⟶ generalizedLocalHomology i a M S.X₂ ⟶
generalizedLocalHomology i a M S.X₃`
when `R` is Noetherian, `M` is finite, and `S.X₁` is Artinian. -/
theorem exact_mapRight_f_mapRight_g [IsNoetherianRing R]
    {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) [IsArtinian R S.X₁]
    (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R) [Module.Finite R M] :
    Function.Exact (mapRight i a M S.f).hom (mapRight i a M S.g).hom := by
  have _ : ∀ n, IsArtinian R ((localHomologyTower i a M S.X₁).obj (op n)) :=
    isArtinian_localHomologyTower i a M S.X₁
  exact exact_limMap_of_isArtinian (localHomologyTower.mapRight i a M S.f)
    (localHomologyTower.mapRight i a M S.g) fun n ↦ ModuleCat.exact_tor_map_f_map_g hS _ i

/-- Exactness of
`generalizedLocalHomology (i + 1) a M S.X₂ ⟶ generalizedLocalHomology (i + 1) a M S.X₃ ⟶
generalizedLocalHomology i a M S.X₁`
when `R` is Noetherian, `M` is finite, and `S.X₂` is Artinian. -/
theorem exact_mapRight_g_δ [IsNoetherianRing R]
    {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) [IsArtinian R S.X₂]
    (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R) [Module.Finite R M] :
    Function.Exact (mapRight (i + 1) a M S.g).hom (δ hS i a M).hom := by
  have _ : ∀ n, IsArtinian R ((localHomologyTower (i + 1) a M S.X₂).obj (op n)) :=
    isArtinian_localHomologyTower (i + 1) a M S.X₂
  exact exact_limMap_of_isArtinian (localHomologyTower.mapRight (i + 1) a M S.g)
    (localHomologyTower.connecting hS i a M) fun n ↦ ModuleCat.exact_tor_map_g_connecting hS _ i

/-- Exactness of
`generalizedLocalHomology (i + 1) a M S.X₃ ⟶ generalizedLocalHomology i a M S.X₁ ⟶
generalizedLocalHomology i a M S.X₂`
when `R` is Noetherian, `M` is finite, and `S.X₃` is Artinian. -/
theorem exact_δ_mapRight_f [IsNoetherianRing R]
    {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) [IsArtinian R S.X₃]
    (i : ℕ) (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R) [Module.Finite R M] :
    Function.Exact (δ hS i a M).hom (mapRight i a M S.f).hom := by
  have _ : ∀ n, IsArtinian R ((localHomologyTower (i + 1) a M S.X₃).obj (op n)) :=
    isArtinian_localHomologyTower (i + 1) a M S.X₃
  exact exact_limMap_of_isArtinian (localHomologyTower.connecting hS i a M)
    (localHomologyTower.mapRight i a M S.f) fun n ↦ ModuleCat.exact_tor_connecting_map_f hS _ i

/-- Surjectivity of
`generalizedLocalHomology 0 a M S.X₂ ⟶ generalizedLocalHomology 0 a M S.X₃`
when `R` is Noetherian, `M` is finite, and `S.X₂` is Artinian. -/
theorem surjective_mapRight_zero_g [IsNoetherianRing R]
    {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) [IsArtinian R S.X₂]
    (a : _root_.Ideal R) (M : _root_.ModuleCat.{u} R) [Module.Finite R M] :
    Function.Surjective (mapRight 0 a M S.g).hom := by
  have _ : ∀ n, IsArtinian R ((localHomologyTower 0 a M S.X₂).obj (op n)) :=
    isArtinian_localHomologyTower 0 a M S.X₂
  exact limMap_surjective_of_isArtinian (localHomologyTower.mapRight 0 a M S.g) fun n ↦
    ModuleCat.surjective_tor_zero_map_g hS _

end generalizedLocalHomology

end LocalHomologyLongExact

end LocalHomology

end PaperLib
