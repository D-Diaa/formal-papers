module

public import PaperLib.RingTheory.Homological.LocalHomology.Exact

import PaperLib.RingTheory.AdicCompletion.Module
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.Ideal.ArtinRees

/-!
# Finiteness and Comparison Theorems for Generalized Local Homology

This module establishes stabilization, finite-generation, and comparison results for generalized
local homology `generalizedLocalHomology i a M N` over a commutative ring `R`.

## Main declarations

- `PaperLib.IsArtinian.exists_pow_smul_top_eq`: Artinian power stabilization
  `a ^ r • ⊤ = a ^ s • ⊤`.
- `PaperLib.TensorProduct.quotSMulTopEquiv`, `PaperLib.TensorProduct.quotSMulTopEquiv_tmul`,
  `PaperLib.TensorProduct.quotSMulTopEquiv_symm_mk_tmul`:
  `(M ⧸ I • ⊤) ⊗[R] N ≃ₗ[R] (M ⊗[R] N) ⧸ I • ⊤`.
- `PaperLib.LocalHomology.generalizedLocalHomology.zeroLinearEquivQuotient`,
  `PaperLib.LocalHomology.generalizedLocalHomology.zeroLinearEquivTor`,
  `PaperLib.LocalHomology.generalizedLocalHomology.pow_le_annihilator_zero_of_stabilizes`,
  `PaperLib.LocalHomology.generalizedLocalHomology.exists_zeroLinearEquivTor`: degree-zero local
  homology for stabilizing / Artinian modules.
- `PaperLib.AdicCompletion.eval_smul_eq_smul_of_pow_le_annihilator`,
  `PaperLib.AdicCompletion.finite_iff_of_pow_le_annihilator_of_fg`,
  `PaperLib.AdicCompletion.finite_iff_of_pow_le_annihilator`: finite generation over
  `AdicCompletion a R` vs `R` for `a ^ t`-torsion modules.
- `PaperLib.LocalHomology.generalizedLocalHomology.torLinearEquiv`,
  `PaperLib.LocalHomology.generalizedLocalHomology.finite_of_finite_of_pow_le_annihilator`:
  comparison with `Tor` and finite generation.
- `PaperLib.LocalHomology.generalizedLocalHomology.supIdealEquiv`,
  `PaperLib.LocalHomology.generalizedLocalHomology.finite_adicCompletion_sup_iff`: invariance
  under replacing `a` with `a ⊔ J` for `J ≤ ann_R(L)`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Pointwise TensorProduct

namespace PaperLib

universe u

namespace IsArtinian

/-- For an Artinian `R`-module `K` and an ideal `a : _root_.Ideal R`, the descending chain of
submodules `a ^ n • ⊤` stabilizes. -/
theorem exists_pow_smul_top_eq {R : Type*} [CommRing R] (a : _root_.Ideal R)
    (K : Type*) [AddCommGroup K] [Module R K] [_root_.IsArtinian R K] :
    ∃ s : ℕ, ∀ r ≥ s, a ^ r • (⊤ : Submodule R K) = a ^ s • (⊤ : Submodule R K) := by
  let f : ℕ →o (Submodule R K)ᵒᵈ :=
    ⟨fun n ↦ OrderDual.toDual (a ^ n • (⊤ : Submodule R K)), fun m n hmn ↦
      OrderDual.toDual_le_toDual.mpr (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right hmn))⟩
  obtain ⟨s, hs⟩ := _root_.IsArtinian.monotone_stabilizes f
  exact ⟨s, fun r hr ↦ (congrArg OrderDual.ofDual (hs r hr)).symm⟩

end IsArtinian

namespace TensorProduct

private def quotSMulTopFwd {R : Type*} [CommRing R] (I : _root_.Ideal R)
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    (M ⧸ (I • (⊤ : Submodule R M))) ⊗[R] N →ₗ[R]
      (M ⊗[R] N) ⧸ (I • (⊤ : Submodule R (M ⊗[R] N))) :=
  _root_.TensorProduct.lift <| Submodule.liftQ (I • (⊤ : Submodule R M))
    ((_root_.TensorProduct.mk R M N).compr₂ (I • (⊤ : Submodule R (M ⊗[R] N))).mkQ)
    fun m hm ↦ by
      ext n; simp only [LinearMap.compr₂_apply, _root_.TensorProduct.mk_apply,
        Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
      refine Submodule.smul_induction_on hm (fun r hr x _ ↦ ?_) (fun x y hx hy ↦ ?_)
      · rw [← _root_.TensorProduct.smul_tmul']
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · rw [_root_.TensorProduct.add_tmul]; exact Submodule.add_mem _ hx hy

private def quotSMulTopBwd {R : Type*} [CommRing R] (I : _root_.Ideal R)
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    ((M ⊗[R] N) ⧸ (I • (⊤ : Submodule R (M ⊗[R] N)))) →ₗ[R]
      (M ⧸ (I • (⊤ : Submodule R M))) ⊗[R] N :=
  Submodule.liftQ (I • (⊤ : Submodule R (M ⊗[R] N)))
    ((I • (⊤ : Submodule R M)).mkQ.rTensor N) <| by
    rw [Submodule.smul_le]; intro r hr z _
    rw [LinearMap.mem_ker, map_smul]; set w := (I • (⊤ : Submodule R M)).mkQ.rTensor N z
    change r • w = 0
    induction w using _root_.TensorProduct.inductionOn with
    | tmul q n =>
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [_root_.TensorProduct.smul_tmul', ← Submodule.Quotient.mk_smul,
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr Submodule.mem_top),
        _root_.TensorProduct.zero_tmul]
    | add u v hu hv => rw [smul_add, hu, hv, add_zero]

/-- Canonical `R`-linear equivalence `(M ⧸ I • ⊤) ⊗[R] N ≃ₗ[R] (M ⊗[R] N) ⧸ I • ⊤` for an ideal
`I : _root_.Ideal R` and `R`-modules `M` and `N`. -/
def quotSMulTopEquiv {R : Type*} [CommRing R] (I : _root_.Ideal R)
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    (M ⧸ (I • (⊤ : Submodule R M))) ⊗[R] N ≃ₗ[R]
      (M ⊗[R] N) ⧸ (I • (⊤ : Submodule R (M ⊗[R] N))) :=
  LinearEquiv.ofLinearMap (quotSMulTopFwd I M N) (quotSMulTopBwd I M N)
    (Submodule.linearMap_qext _ <| _root_.TensorProduct.ext' fun _ _ ↦ rfl)
    (_root_.TensorProduct.ext' fun q _ ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl)

@[simp]
theorem quotSMulTopEquiv_tmul {R : Type*} [CommRing R] (I : _root_.Ideal R)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (m : M) (n : N) :
    quotSMulTopEquiv I M N (Submodule.Quotient.mk m ⊗ₜ[R] n) =
      Submodule.Quotient.mk (m ⊗ₜ[R] n) := by
  simp [quotSMulTopEquiv, quotSMulTopFwd]; rfl

@[simp]
theorem quotSMulTopEquiv_symm_mk_tmul {R : Type*} [CommRing R] (I : _root_.Ideal R)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (m : M) (n : N) :
    (quotSMulTopEquiv I M N).symm (Submodule.Quotient.mk (m ⊗ₜ[R] n)) =
      Submodule.Quotient.mk m ⊗ₜ[R] n := by
  simp [quotSMulTopEquiv, quotSMulTopBwd]

end TensorProduct

namespace LocalHomology

section DegreeZero

variable {R : Type u} [CommRing R]

private lemma fromLeftDerivedZero_naturality
    {F G : _root_.ModuleCat.{u} R ⥤ _root_.ModuleCat.{u} R}
    [F.Additive] [G.Additive] (α : F ⟶ G) (N : _root_.ModuleCat.{u} R) :
    (NatTrans.leftDerived α 0).app N ≫ G.fromLeftDerivedZero.app N =
      F.fromLeftDerivedZero.app N ≫ α.app N := by
  let P := projectiveResolution N
  let φ := (NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex
  have hop : HomologicalComplex.opcyclesMap φ 0 ≫ P.fromLeftDerivedZero' G =
      P.fromLeftDerivedZero' F ≫ α.app N := by
    rw [← cancel_epi (HomologicalComplex.pOpcycles _ 0), HomologicalComplex.p_opcyclesMap_assoc,
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc,
      NatTrans.mapHomologicalComplex_app_f]
    exact (α.naturality (P.π.f 0)).symm
  rw [P.fromLeftDerivedZero_eq F, P.fromLeftDerivedZero_eq G,
    ProjectiveResolution.leftDerived_app_eq α P 0]
  ext x; simp only [_root_.ModuleCat.comp_apply]
  rw [← _root_.ModuleCat.comp_apply
    ((P.isoLeftDerivedObj G 0).inv) ((P.isoLeftDerivedObj G 0).hom),
    Iso.inv_hom_id, _root_.ModuleCat.id_apply]
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyι_naturality_assoc φ 0
    (P.fromLeftDerivedZero' G)) _).trans (ConcreteCategory.congr_hom hop _)

namespace generalizedLocalHomology

private def zeroQuotientTowerHom (a : _root_.Ideal R) (M N : _root_.ModuleCat.{u} R) (s : ℕ)
    (hs : ∀ r ≥ s,
      a ^ r • (⊤ : Submodule R (M ⊗[R] N)) = a ^ s • (⊤ : Submodule R (M ⊗[R] N)))
    (n : ℕ) :
    ((M ⊗[R] N) ⧸ (a ^ s • (⊤ : Submodule R (M ⊗[R] N)))) →ₗ[R]
      (localHomologyTower 0 a M N).obj (op n) :=
  have hle : a ^ s • (⊤ : Submodule R (M ⊗[R] N)) ≤
      a ^ n • (⊤ : Submodule R (M ⊗[R] N)) := by
    rcases le_or_gt s n with hsn | hns
    · exact le_of_eq (hs n hsn).symm
    · exact Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right hns.le)
  let Qn := _root_.ModuleCat.of R (M ⧸ (a ^ n • (⊤ : Submodule R M)))
  let Fn := (tensoringLeft (_root_.ModuleCat.{u} R)).obj Qn
  ((Functor.leftDerivedZeroIsoSelf Fn).app N).inv.hom ∘ₗ
    (TensorProduct.quotSMulTopEquiv (a ^ n) M N).symm.toLinearMap ∘ₗ Submodule.factor hle

private lemma zeroQuotientTowerHom_compat (a : _root_.Ideal R) (M N : _root_.ModuleCat.{u} R)
    (s : ℕ)
    (hs : ∀ r ≥ s,
      a ^ r • (⊤ : Submodule R (M ⊗[R] N)) = a ^ s • (⊤ : Submodule R (M ⊗[R] N)))
    (n : ℕ) :
    (localHomologyTower 0 a M N).transition n ∘ₗ zeroQuotientTowerHom a M N s hs (n + 1) =
      zeroQuotientTowerHom a M N s hs n := by
  let Qk (k : ℕ) := _root_.ModuleCat.of R (M ⧸ (a ^ k • (⊤ : Submodule R M)))
  let Fk (k : ℕ) := (tensoringLeft (_root_.ModuleCat.{u} R)).obj (Qk k)
  let f : Qk (n + 1) ⟶ Qk n := _root_.ModuleCat.ofHom
    (Submodule.factor (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right (Nat.le_succ n))))
  let α : Fk (n + 1) ⟶ Fk n := (tensoringLeft (_root_.ModuleCat.{u} R)).map f
  have hinv_cat : (NatTrans.leftDerived α 0).app N ≫
      ((Functor.leftDerivedZeroIsoSelf (Fk n)).app N).hom =
      ((Functor.leftDerivedZeroIsoSelf (Fk (n + 1))).app N).hom ≫ α.app N :=
    fromLeftDerivedZero_naturality α N
  have hinv : ((Functor.leftDerivedZeroIsoSelf (Fk (n + 1))).app N).inv ≫
      (NatTrans.leftDerived α 0).app N =
      α.app N ≫ ((Functor.leftDerivedZeroIsoSelf (Fk n)).app N).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hinv_cat, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  refine Submodule.linearMap_qext _ <| _root_.TensorProduct.ext' fun m n' ↦ ?_
  rw [LinearMap.comp_apply, zeroQuotientTowerHom, zeroQuotientTowerHom,
    TauCeti.ModuleTower.transition_def, localHomologyTower_map]
  change ((NatTrans.leftDerived α 0).app N)
      (((Functor.leftDerivedZeroIsoSelf (Fk (n + 1))).app N).inv
        (Submodule.Quotient.mk m ⊗ₜ[R] n')) =
    ((Functor.leftDerivedZeroIsoSelf (Fk n)).app N).inv (Submodule.Quotient.mk m ⊗ₜ[R] n')
  rw [← _root_.ModuleCat.comp_apply, hinv]; rfl

/-- Degree-zero generalized local homology when `a ^ r • (M ⊗[R] N)` stabilizes at `s`:
`generalizedLocalHomology 0 a M N` is `R`-linearly equivalent to `(M ⊗[R] N) ⧸ (a ^ s • ⊤)`. -/
def zeroLinearEquivQuotient (a : _root_.Ideal R) (M N : _root_.ModuleCat.{u} R) (s : ℕ)
    (hs : ∀ r ≥ s,
      a ^ r • (⊤ : Submodule R (M ⊗[R] N)) = a ^ s • (⊤ : Submodule R (M ⊗[R] N))) :
    generalizedLocalHomology 0 a M N ≃ₗ[R]
      ((M ⊗[R] N) ⧸ (a ^ s • (⊤ : Submodule R (M ⊗[R] N)))) := by
  let F := localHomologyTower 0 a M N
  let f := zeroQuotientTowerHom a M N s hs
  let hf := zeroQuotientTowerHom_compat a M N s hs
  have hbij : ∀ n, s ≤ n → Function.Bijective (f n) := fun n hsn ↦ by
    let Qn := _root_.ModuleCat.of R (M ⧸ (a ^ n • (⊤ : Submodule R M)))
    let Fn := (tensoringLeft (_root_.ModuleCat.{u} R)).obj Qn
    exact ((Functor.leftDerivedZeroIsoSelf Fn).app N).symm.toLinearEquiv.bijective.comp
      ((TensorProduct.quotSMulTopEquiv (a ^ n) M N).symm.bijective.comp
        (Submodule.quotEquivOfEq _ _ (hs n hsn).symm).bijective)
  have hlim : Function.Bijective (F.limLift f hf) := F.limLift_bijective_of_le f hf s hbij
  exact (toLimEquiv 0 a M N).trans (LinearEquiv.ofBijective (F.limLift f hf) hlim).symm

/-- Degree-zero generalized local homology when `a ^ r • (M ⊗[R] N)` stabilizes at `s`:
`generalizedLocalHomology 0 a M N` is `R`-linearly equivalent to `Tor_0^R(M ⧸ a ^ s M, N)`. -/
def zeroLinearEquivTor (a : _root_.Ideal R) (M N : _root_.ModuleCat.{u} R) (s : ℕ)
    (hs : ∀ r ≥ s,
      a ^ r • (⊤ : Submodule R (M ⊗[R] N)) = a ^ s • (⊤ : Submodule R (M ⊗[R] N))) :
    generalizedLocalHomology 0 a M N ≃ₗ[R]
      ((Tor (_root_.ModuleCat.{u} R) 0).obj
        (_root_.ModuleCat.of R (M ⧸ (a ^ s • (⊤ : Submodule R M))))).obj N :=
  let Qs := _root_.ModuleCat.of R (M ⧸ (a ^ s • (⊤ : Submodule R M)))
  let Fs := (tensoringLeft (_root_.ModuleCat.{u} R)).obj Qs
  (zeroLinearEquivQuotient a M N s hs).trans
    ((TensorProduct.quotSMulTopEquiv (a ^ s) M N).symm.trans
      ((Functor.leftDerivedZeroIsoSelf Fs).app N).symm.toLinearEquiv)

/-- If `a ^ r • (M ⊗[R] N)` stabilizes at `s`, then `a ^ s` annihilates
`generalizedLocalHomology 0 a M N`. -/
theorem pow_le_annihilator_zero_of_stabilizes (a : _root_.Ideal R) (M N : _root_.ModuleCat.{u} R)
    (s : ℕ)
    (hs : ∀ r ≥ s,
      a ^ r • (⊤ : Submodule R (M ⊗[R] N)) = a ^ s • (⊤ : Submodule R (M ⊗[R] N))) :
    a ^ s ≤ Module.annihilator R (generalizedLocalHomology 0 a M N) := by
  let e := zeroLinearEquivQuotient a M N s hs
  refine fun r hr ↦ Module.mem_annihilator.2 fun x ↦ e.injective ?_
  rw [map_smul, map_zero]
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (e x)
  rw [← hz, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul hr Submodule.mem_top

/-- Over a Noetherian ring `R`, for a finitely generated `R`-module `M` and an Artinian
`R`-module `N`, `a ^ r • (M ⊗[R] N)` stabilizes at `s`, and `generalizedLocalHomology 0 a M N`
is `R`-linearly equivalent to `Tor_0^R(M ⧸ a ^ s M, N)`. -/
theorem exists_zeroLinearEquivTor [IsNoetherianRing R] (a : _root_.Ideal R)
    (M N : _root_.ModuleCat.{u} R) [Module.Finite R M] [_root_.IsArtinian R N] :
    ∃ s : ℕ,
      (∀ r ≥ s,
        a ^ r • (⊤ : Submodule R (M ⊗[R] N)) = a ^ s • (⊤ : Submodule R (M ⊗[R] N))) ∧
      Nonempty (generalizedLocalHomology 0 a M N ≃ₗ[R]
        ((Tor (_root_.ModuleCat.{u} R) 0).obj
          (_root_.ModuleCat.of R (M ⧸ (a ^ s • (⊤ : Submodule R M))))).obj N) := by
  have _ : _root_.IsArtinian R (((Tor (_root_.ModuleCat.{u} R) 0).obj M).obj N) :=
    ModuleCat.isArtinian_tor 0 M N
  let iso0 : ((Tor (_root_.ModuleCat.{u} R) 0).obj M).obj N ≅ M ⊗ N :=
    (Functor.leftDerivedZeroIsoSelf ((tensoringLeft (_root_.ModuleCat.{u} R)).obj M)).app N
  have _ : _root_.IsArtinian R (M ⊗[R] N) := isArtinian_of_linearEquiv iso0.toLinearEquiv
  obtain ⟨s, hs⟩ := IsArtinian.exists_pow_smul_top_eq a (M ⊗[R] N)
  exact ⟨s, hs, ⟨zeroLinearEquivTor a M N s hs⟩⟩

end generalizedLocalHomology

end DegreeZero

end LocalHomology

namespace AdicCompletion

/-- If `a` is finitely generated and `a ^ t` annihilates an `AdicCompletion a R`-module `X`, then
any `r : AdicCompletion a R` acts on `X` as a ring element `b : R` lifting `evalₐ a t r`. -/
theorem eval_smul_eq_smul_of_pow_le_annihilator
    {R : Type*} [CommRing R] {a : _root_.Ideal R} (ha : a.FG) {t : ℕ}
    (X : Type*) [AddCommGroup X] [Module R X] [Module (_root_.AdicCompletion a R) X]
    [IsScalarTower R (_root_.AdicCompletion a R) X] (ht : a ^ t ≤ Module.annihilator R X)
    (r : _root_.AdicCompletion a R) :
    ∃ b : R, (∀ x : X, r • x = b • x) ∧
      _root_.AdicCompletion.evalₐ a t r = _root_.Ideal.Quotient.mk (a ^ t) b := by
  obtain ⟨b, hb⟩ := _root_.Ideal.Quotient.mk_surjective (_root_.AdicCompletion.evalₐ a t r)
  refine ⟨b, fun x ↦ ?_, hb.symm⟩
  have hker : r - algebraMap R (_root_.AdicCompletion a R) b ∈
      (_root_.AdicCompletion.eval a R t).ker := by
    rw [LinearMap.mem_ker,
      ← _root_.AdicCompletion.factor_evalₐ_eq_eval (h := le_of_eq (_root_.Ideal.mul_top _).symm),
      map_sub, ← hb, AlgHom.commutes, _root_.Ideal.Quotient.algebraMap_eq, sub_self,
      _root_.map_zero]
  rw [← _root_.AdicCompletion.restrictScalars_map_pow_smul_top_eq_ker_eval ha R t] at hker
  have hmem : r - algebraMap R (_root_.AdicCompletion a R) b ∈
      (a.map (algebraMap R (_root_.AdicCompletion a R))) ^ t := by
    change _ ∈ (a.map (algebraMap R (_root_.AdicCompletion a R))) ^ t •
      (⊤ : Submodule (_root_.AdicCompletion a R) (_root_.AdicCompletion a R)) at hker
    simpa only [_root_.Ideal.smul_top_eq_map, smul_eq_mul, _root_.Ideal.mul_top] using hker
  have hann : (a.map (algebraMap R (_root_.AdicCompletion a R))) ^ t ≤
      Module.annihilator (_root_.AdicCompletion a R) X := by
    rw [← _root_.Ideal.map_pow, _root_.Ideal.map_le_iff_le_comap]
    refine fun s hs ↦ _root_.Ideal.mem_comap.2 <| Module.mem_annihilator.2 fun y ↦ ?_
    rw [algebraMap_smul]; exact Module.mem_annihilator.1 (ht hs) y
  have h0 := Module.mem_annihilator.1 (hann hmem) x
  rwa [sub_smul, sub_eq_zero, algebraMap_smul] at h0

/-- For a finitely generated ideal `a` and an `AdicCompletion a R`-module `X` annihilated by
`a ^ t`, `X` is finitely generated over `AdicCompletion a R` iff it is FG over `R`. -/
theorem finite_iff_of_pow_le_annihilator_of_fg
    {R : Type*} [CommRing R] {a : _root_.Ideal R} (ha : a.FG) {t : ℕ}
    (X : Type*) [AddCommGroup X] [Module R X] [Module (_root_.AdicCompletion a R) X]
    [IsScalarTower R (_root_.AdicCompletion a R) X] (ht : a ^ t ≤ Module.annihilator R X) :
    Module.Finite (_root_.AdicCompletion a R) X ↔ Module.Finite R X := by
  refine ⟨fun _ ↦ ?_, fun _ ↦
    Module.Finite.of_restrictScalars_finite R (_root_.AdicCompletion a R) X⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := _root_.AdicCompletion a R) (M := X)
  refine Module.finite_def.2 ⟨s, eq_top_iff.2 fun x _ ↦ ?_⟩
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1
    (hs ▸ Submodule.mem_top : x ∈ Submodule.span (_root_.AdicCompletion a R) (s : Set X))
  rw [← hc]
  refine Submodule.sum_mem _ fun y hy ↦ ?_
  obtain ⟨b, hb, _⟩ := eval_smul_eq_smul_of_pow_le_annihilator ha X ht (c y)
  rw [hb y]; exact Submodule.smul_mem _ b (Submodule.subset_span hy)

/-- Over a Noetherian ring `R`, an `AdicCompletion a R`-module `X` annihilated by `a ^ t` is
finitely generated over `AdicCompletion a R` iff it is finitely generated over `R`. -/
theorem finite_iff_of_pow_le_annihilator
    {R : Type*} [CommRing R] [IsNoetherianRing R] (a : _root_.Ideal R) {t : ℕ}
    (X : Type*) [AddCommGroup X] [Module R X] [Module (_root_.AdicCompletion a R) X]
    [IsScalarTower R (_root_.AdicCompletion a R) X] (ht : a ^ t ≤ Module.annihilator R X) :
    Module.Finite (_root_.AdicCompletion a R) X ↔ Module.Finite R X :=
  finite_iff_of_pow_le_annihilator_of_fg (IsNoetherian.noetherian a) X ht

end AdicCompletion

namespace LocalHomology

section TorComparison

variable {R : Type u} [CommRing R]

private def quotientChainComplex (C : ChainComplex (_root_.ModuleCat.{u} R) ℕ) (a : _root_.Ideal R)
    (n : ℕ) : ChainComplex (_root_.ModuleCat.{u} R) ℕ where
  X k := _root_.ModuleCat.of R (C.X k ⧸ (a ^ n • (⊤ : Submodule R (C.X k))))
  d j k := _root_.ModuleCat.ofHom (Submodule.mapQ
    (a ^ n • (⊤ : Submodule R (C.X j))) (a ^ n • (⊤ : Submodule R (C.X k)))
    (C.d j k).hom (Submodule.smul_top_le_comap_smul_top (a ^ n) (C.d j k).hom))
  shape j k hjk := by
    ext x; change Submodule.Quotient.mk ((C.d j k).hom x) = 0
    rw [C.shape j k hjk, _root_.ModuleCat.hom_zero, LinearMap.zero_apply,
      Submodule.Quotient.mk_zero]
  d_comp_d' j k l _ _ := by
    have hd : (C.d k l).hom ∘ₗ (C.d j k).hom = 0 := by
      rw [← _root_.ModuleCat.hom_comp, C.d_comp_d]; rfl
    ext x; change Submodule.Quotient.mk (((C.d k l).hom ∘ₗ (C.d j k).hom) x) = 0
    rw [hd, LinearMap.zero_apply, Submodule.Quotient.mk_zero]

private def toQuotientChainComplex (C : ChainComplex (_root_.ModuleCat.{u} R) ℕ)
    (a : _root_.Ideal R) (n : ℕ) : C ⟶ quotientChainComplex C a n where
  f k := _root_.ModuleCat.ofHom (a ^ n • (⊤ : Submodule R (C.X k))).mkQ
  comm' _ _ _ := rfl

private def quotientChainComplexFactor (C : ChainComplex (_root_.ModuleCat.{u} R) ℕ)
    (a : _root_.Ideal R) {m n : ℕ} (hmn : m ≤ n) :
    quotientChainComplex C a n ⟶ quotientChainComplex C a m where
  f k := _root_.ModuleCat.ofHom
    (Submodule.factor (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right hmn)))
  comm' _ _ _ := by ext x; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl

private def quotientHomologyTower (C : ChainComplex (_root_.ModuleCat.{u} R) ℕ)
    (a : _root_.Ideal R) (i : ℕ) : TauCeti.ModuleTower.{u} R where
  obj n := (quotientChainComplex C a n.unop).homology i
  map f := HomologicalComplex.homologyMap (quotientChainComplexFactor C a (leOfHom f.unop)) i
  map_id n := by
    rw [show quotientChainComplexFactor C a (le_refl n.unop) = 𝟙 _ from by
      ext k x; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl,
      HomologicalComplex.homologyMap_id]
  map_comp f g := by
    have hcomp : quotientChainComplexFactor C a ((leOfHom g.unop).trans (leOfHom f.unop)) =
        quotientChainComplexFactor C a (leOfHom f.unop) ≫
          quotientChainComplexFactor C a (leOfHom g.unop) := by
      ext k x; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
    rw [← HomologicalComplex.homologyMap_comp, ← hcomp]

private lemma toQuotientHomology_compat (C : ChainComplex (_root_.ModuleCat.{u} R) ℕ)
    (a : _root_.Ideal R) (i n : ℕ) :
    (quotientHomologyTower C a i).transition n ∘ₗ
        (HomologicalComplex.homologyMap (toQuotientChainComplex C a (n + 1)) i).hom =
      (HomologicalComplex.homologyMap (toQuotientChainComplex C a n) i).hom := by
  have hcomp : toQuotientChainComplex C a (n + 1) ≫
      quotientChainComplexFactor C a (Nat.le_succ n) = toQuotientChainComplex C a n := by
    ext k x; rfl
  rw [TauCeti.ModuleTower.transition_def]
  exact congrArg _root_.ModuleCat.Hom.hom <| by
    change HomologicalComplex.homologyMap (toQuotientChainComplex C a (n + 1)) i ≫
        HomologicalComplex.homologyMap (quotientChainComplexFactor C a (Nat.le_succ n)) i =
      HomologicalComplex.homologyMap (toQuotientChainComplex C a n) i
    rw [← HomologicalComplex.homologyMap_comp, hcomp]

private lemma artinRees_injective_toQuotientHomology [IsNoetherianRing R]
    (C : ChainComplex (_root_.ModuleCat.{u} R) ℕ) (a : _root_.Ideal R) (i t : ℕ)
    [Module.Finite R (C.X i)] (ht : a ^ t ≤ Module.annihilator R (C.homology i)) :
    ∃ k₀ : ℕ, ∀ m ≥ t + k₀, Function.Injective
      (HomologicalComplex.homologyMap (toQuotientChainComplex C a m) i).hom := by
  let mNext := (ComplexShape.down ℕ).next i
  let K := LinearMap.ker (C.d i mNext).hom
  obtain ⟨k₀, hk₀⟩ := a.exists_pow_inf_eq_pow_smul K
  refine ⟨k₀, fun m hm ↦ (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := C.moduleCatKerHomologyClass_surjective
    (rfl : (ComplexShape.down ℕ).next i = mNext) ξ
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass] at hξ
  obtain ⟨⟨_, w', hw'⟩, hw_eq⟩ :=
    ((quotientChainComplex C a m).exact_inclusion_moduleCatKerHomologyClass
      (rfl : (ComplexShape.down ℕ).next i = mNext) (ChainComplex.prev ℕ i) _).1 hξ
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w'
  have hdw : Submodule.Quotient.mk (p := a ^ m • (⊤ : Submodule R (C.X i)))
      ((C.d (i + 1) i).hom w) = Submodule.Quotient.mk z.1 :=
    hw'.trans (congrArg Subtype.val hw_eq)
  have hdiff_pow : z.1 - (C.d (i + 1) i).hom w ∈ a ^ m • (⊤ : Submodule R (C.X i)) := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hdw, sub_self]
  have hdw_K : (C.d (i + 1) i).hom w ∈ K := C.range_d_le_ker_d i (i + 1) mNext ⟨w, rfl⟩
  have hdiff_K : z.1 - (C.d (i + 1) i).hom w ∈ K := K.sub_mem z.2 hdw_K
  have hdiff_inf : z.1 - (C.d (i + 1) i).hom w ∈ a ^ m • (⊤ : Submodule R (C.X i)) ⊓ K :=
    ⟨hdiff_pow, hdiff_K⟩
  rw [hk₀ m (by omega)] at hdiff_inf
  have hdiff_smulK : z.1 - (C.d (i + 1) i).hom w ∈ a ^ t • K :=
    (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right (by omega)))
      (Submodule.smul_mono le_rfl inf_le_right hdiff_inf)
  let z' : K := ⟨z.1 - (C.d (i + 1) i).hom w, hdiff_K⟩
  have hzero_dw : C.moduleCatKerHomologyClass (rfl : (ComplexShape.down ℕ).next i = mNext)
      ⟨(C.d (i + 1) i).hom w, hdw_K⟩ = 0 :=
    (C.exact_inclusion_moduleCatKerHomologyClass
      (rfl : (ComplexShape.down ℕ).next i = mNext) (ChainComplex.prev ℕ i) _).2
      ⟨⟨_, w, rfl⟩, rfl⟩
  rw [show C.moduleCatKerHomologyClass (rfl : (ComplexShape.down ℕ).next i = mNext) z =
      C.moduleCatKerHomologyClass (rfl : (ComplexShape.down ℕ).next i = mNext) z' from by
    rw [show z = z' + ⟨(C.d (i + 1) i).hom w, hdw_K⟩ from Subtype.ext (by simp [z']),
      map_add, hzero_dw, add_zero]]
  have h1 := Submodule.mem_map_of_mem (f := C.moduleCatKerHomologyClass
    (rfl : (ComplexShape.down ℕ).next i = mNext))
    ((Submodule.mem_smul_top_iff (a ^ t) K z').mpr hdiff_smulK)
  rw [Submodule.map_smul''] at h1
  have hbot : a ^ t • (⊤ : Submodule R (C.homology i)) = ⊥ :=
    eq_bot_iff.2 <| Submodule.smul_le.2 fun r hr y _ ↦ Module.mem_annihilator.1 (ht hr) y
  exact (Submodule.mem_bot R).1 (hbot ▸ Submodule.smul_mono le_rfl le_top h1)

private lemma artinRees_range_transition_le [IsNoetherianRing R]
    (C : ChainComplex (_root_.ModuleCat.{u} R) ℕ) (a : _root_.Ideal R) (i : ℕ)
    [∀ k, Module.Finite R (C.X k)] :
    ∃ k₁ : ℕ, ∀ m : ℕ,
      LinearMap.range ((quotientHomologyTower C a i).transitionOfLE (Nat.le_add_right m k₁)) ≤
        LinearMap.range
          (HomologicalComplex.homologyMap (toQuotientChainComplex C a m) i).hom := by
  cases i with
  | zero =>
    refine ⟨0, fun m _ ⟨η, hη⟩ ↦ ?_⟩
    change (quotientHomologyTower C a 0).transitionOfLE (le_refl m) η = _ at hη
    rw [TauCeti.ModuleTower.transitionOfLE_refl, LinearMap.id_apply] at hη; subst hη
    let mNext := (ComplexShape.down ℕ).next 0
    obtain ⟨z', rfl⟩ := (quotientChainComplex C a m).moduleCatKerHomologyClass_surjective
      (rfl : (ComplexShape.down ℕ).next 0 = mNext) η
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ z'.1
    have hdx : (C.d 0 mNext).hom x = 0 := by rw [C.shape 0 mNext (by simp [mNext])]; rfl
    refine ⟨C.moduleCatKerHomologyClass
      (rfl : (ComplexShape.down ℕ).next 0 = mNext) ⟨x, hdx⟩, ?_⟩
    rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass]
    exact congrArg _ (Subtype.ext hx)
  | succ i' =>
    have hmNext : (ComplexShape.down ℕ).next (i' + 1) = i' := by simp
    obtain ⟨k₁, hk₁⟩ := TauCeti.ArtinRees.exists_controlled_lift a
      (LinearMap.range (C.d (i' + 1) i').hom)
    refine ⟨k₁, fun m _ ⟨η, hη⟩ ↦ ?_⟩
    obtain ⟨z', rfl⟩ := (quotientChainComplex C a (m + k₁)).moduleCatKerHomologyClass_surjective
      hmNext η
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ z'.1
    have hdx_quot : Submodule.Quotient.mk (p := a ^ (m + k₁) • (⊤ : Submodule R (C.X i')))
        ((C.d (i' + 1) i').hom x) = 0 := by
      have h0 : ((quotientChainComplex C a (m + k₁)).d (i' + 1) i').hom z'.1 = 0 := z'.2
      rwa [← hx] at h0
    obtain ⟨c, hc_mem, hc_eq⟩ := hk₁ (C.d (i' + 1) i').hom.rangeRestrict
      (LinearMap.surjective_rangeRestrict _) m ⟨(C.d (i' + 1) i').hom x, x, rfl⟩
      ((Submodule.Quotient.mk_eq_zero _).1 hdx_quot)
    have hdz : x - c ∈ LinearMap.ker (C.d (i' + 1) i').hom := LinearMap.mem_ker.2 <| by
      rw [map_sub, show (C.d (i' + 1) i').hom c = (C.d (i' + 1) i').hom x from
        congrArg Subtype.val hc_eq, sub_self]
    refine ⟨C.moduleCatKerHomologyClass hmNext ⟨x - c, hdz⟩, ?_⟩
    rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass, ← hη,
      TauCeti.ModuleTower.transitionOfLE_def]
    dsimp only [quotientHomologyTower]
    change _ = (HomologicalComplex.homologyMap
      (quotientChainComplexFactor C a (Nat.le_add_right m k₁)) (i' + 1)) _
    rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass]
    congr 1; refine Subtype.ext ?_
    change Submodule.Quotient.mk (p := a ^ m • (⊤ : Submodule R (C.X (i' + 1)))) (x - c) =
      Submodule.factor
        (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right (Nat.le_add_right m k₁))) z'.1
    rw [← hx]; change Submodule.Quotient.mk (x - c) = Submodule.Quotient.mk x
    rw [Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero _).2 hc_mem, sub_zero]

private def artinReesHomologyLimEquiv [IsNoetherianRing R]
    (C : ChainComplex (_root_.ModuleCat.{u} R) ℕ) (a : _root_.Ideal R) (i t : ℕ)
    [∀ k, Module.Finite R (C.X k)] (ht : a ^ t ≤ Module.annihilator R (C.homology i)) :
    C.homology i ≃ₗ[R] (quotientHomologyTower C a i).lim := by
  let F := quotientHomologyTower C a i
  let ψ : ∀ n, C.homology i →ₗ[R] F.obj (op n) :=
    fun n ↦ (HomologicalComplex.homologyMap (toQuotientChainComplex C a n) i).hom
  have hψ : ∀ n, F.transition n ∘ₗ ψ (n + 1) = ψ n := toQuotientHomology_compat C a i
  refine LinearEquiv.ofBijective (F.limLift ψ hψ) ?_
  obtain ⟨k₀, hk₀⟩ := artinRees_injective_toQuotientHomology C a i t ht
  obtain ⟨k₁, hk₁⟩ := artinRees_range_transition_le C a i
  let M₀ := t + k₀
  have hM₀_inj : Function.Injective (ψ M₀) := hk₀ M₀ (le_refl M₀)
  refine ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ ↦ hM₀_inj ?_, fun y ↦ ?_⟩
  · have h1 := congrArg (F.limπ M₀) hξ
    rw [← LinearMap.comp_apply, F.limπ_comp_limLift, map_zero] at h1; rwa [map_zero]
  · obtain ⟨ξ₀, hξ₀⟩ := hk₁ M₀
      ⟨(y : F.Product) (M₀ + k₁), F.transitionOfLE_coe_lim y (Nat.le_add_right M₀ k₁)⟩
    change ψ M₀ ξ₀ = (y : F.Product) M₀ at hξ₀
    refine ⟨ξ₀, Subtype.ext <| funext fun n ↦ ?_⟩
    set M := max n M₀
    obtain ⟨ξM, hξM⟩ := hk₁ M
      ⟨(y : F.Product) (M + k₁), F.transitionOfLE_coe_lim y (Nat.le_add_right M k₁)⟩
    change ψ M ξM = (y : F.Product) M at hξM
    have hcomp {p q : ℕ} (hpq : p ≤ q) (ξ : C.homology i) :
        F.transitionOfLE hpq (ψ q ξ) = ψ p ξ := by
      rw [← F.coe_limLift_apply ψ hψ ξ q, F.transitionOfLE_coe_lim, F.coe_limLift_apply]
    have hξ_eq : ξM = ξ₀ := hM₀_inj <| by
      rw [← hcomp (le_max_right n M₀) ξM, hξM, F.transitionOfLE_coe_lim, hξ₀]
    rw [F.coe_limLift_apply, ← hcomp (le_max_left n M₀) ξ₀, ← hξ_eq, hξM,
      F.transitionOfLE_coe_lim]

private def quotientChainComplexIsoTensor {M : _root_.ModuleCat.{u} R}
    (P : ProjectiveResolution M) (X : _root_.ModuleCat.{u} R) (a : _root_.Ideal R) (n : ℕ) :
    ((((tensoringLeft (_root_.ModuleCat.{u} R)).obj
      (_root_.ModuleCat.of R (X ⧸ (a ^ n • (⊤ : Submodule R X))))).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj P.complex) ≅
      quotientChainComplex
        ((((tensoringLeft (_root_.ModuleCat.{u} R)).obj X).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj P.complex) a n :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ (TensorProduct.quotSMulTopEquiv (a ^ n) X (P.complex.X k)).toModuleIso)
    fun j k _ ↦ _root_.ModuleCat.hom_ext <| _root_.TensorProduct.ext' fun qm p ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ qm
      let Qn := _root_.ModuleCat.of R (X ⧸ (a ^ n • (⊤ : Submodule R X)))
      change Submodule.mapQ _ _ (X ◁ P.complex.d j k).hom
          (Submodule.smul_top_le_comap_smul_top (a ^ n) (X ◁ P.complex.d j k).hom)
          (TensorProduct.quotSMulTopEquiv (a ^ n) X _ (Submodule.Quotient.mk x ⊗ₜ[R] p)) =
        TensorProduct.quotSMulTopEquiv (a ^ n) X _
          ((Qn ◁ P.complex.d j k).hom (Submodule.Quotient.mk x ⊗ₜ[R] p))
      rw [TensorProduct.quotSMulTopEquiv_tmul, Submodule.mapQ_apply,
        _root_.ModuleCat.hom_whiskerLeft, _root_.ModuleCat.hom_whiskerLeft,
        LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.quotSMulTopEquiv_tmul]

private def localHomologyTowerIsoQuotientTower {M L : _root_.ModuleCat.{u} R}
    (P : ProjectiveResolution L) (a : _root_.Ideal R) (i : ℕ) :
    localHomologyTower i a M L ≅
      quotientHomologyTower
        ((((tensoringLeft (_root_.ModuleCat.{u} R)).obj M).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj P.complex) a i :=
  NatIso.ofComponents
    (fun ⟨n⟩ ↦ P.isoLeftDerivedObj
        ((tensoringLeft (_root_.ModuleCat.{u} R)).obj
          (_root_.ModuleCat.of R (M ⧸ (a ^ n • (⊤ : Submodule R M))))) i ≪≫
      (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
        (ComplexShape.down ℕ) i).mapIso (quotientChainComplexIsoTensor P M a n))
    fun {m n} f ↦ by
      rcases m with ⟨m⟩; rcases n with ⟨n⟩
      let hle := leOfHom f.unop; rw [Subsingleton.elim f (homOfLE hle).op]
      let Qk (k : ℕ) := _root_.ModuleCat.of R (M ⧸ (a ^ k • (⊤ : Submodule R M)))
      let Fm := (tensoringLeft (_root_.ModuleCat.{u} R)).obj (Qk m)
      let Fn := (tensoringLeft (_root_.ModuleCat.{u} R)).obj (Qk n)
      let πmn : Qk m ⟶ Qk n :=
        _root_.ModuleCat.ofHom
          (Submodule.factor (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right hle)))
      let α : Fm ⟶ Fn := (tensoringLeft (_root_.ModuleCat.{u} R)).map πmn
      let C := (((tensoringLeft (_root_.ModuleCat.{u} R)).obj M).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj P.complex
      have hnat_chain :
          (NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex ≫
            (quotientChainComplexIsoTensor P M a n).hom =
          (quotientChainComplexIsoTensor P M a m).hom ≫ quotientChainComplexFactor C a hle := by
        refine HomologicalComplex.hom_ext _ _ fun k ↦
          _root_.ModuleCat.hom_ext <| _root_.TensorProduct.ext' fun qm p ↦ ?_
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ qm
        change TensorProduct.quotSMulTopEquiv (a ^ n) M (P.complex.X k)
            ((πmn ▷ P.complex.X k).hom (Submodule.Quotient.mk x ⊗ₜ[R] p)) =
          Submodule.factor (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right hle))
            (TensorProduct.quotSMulTopEquiv (a ^ m) M (P.complex.X k)
              (Submodule.Quotient.mk x ⊗ₜ[R] p))
        rw [_root_.ModuleCat.hom_whiskerRight, LinearMap.rTensor_tmul, _root_.ModuleCat.hom_ofHom]
        change TensorProduct.quotSMulTopEquiv (a ^ n) M (P.complex.X k)
            (Submodule.Quotient.mk x ⊗ₜ[R] p) =
          Submodule.factor (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right hle))
            (TensorProduct.quotSMulTopEquiv (a ^ m) M (P.complex.X k)
              (Submodule.Quotient.mk x ⊗ₜ[R] p))
        rw [TensorProduct.quotSMulTopEquiv_tmul, TensorProduct.quotSMulTopEquiv_tmul]; rfl
      dsimp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom]
      change (NatTrans.leftDerived α i).app L ≫ ((P.isoLeftDerivedObj Fn i).hom ≫
          (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
            (ComplexShape.down ℕ) i).map
            (quotientChainComplexIsoTensor P M a n).hom) =
        ((P.isoLeftDerivedObj Fm i).hom ≫
          (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
            (ComplexShape.down ℕ) i).map
            (quotientChainComplexIsoTensor P M a m).hom) ≫
          (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
            (ComplexShape.down ℕ) i).map
            (quotientChainComplexFactor C a hle)
      rw [ProjectiveResolution.leftDerived_app_eq α P i, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc, ← Functor.map_comp, hnat_chain, Functor.map_comp, Category.assoc]

namespace generalizedLocalHomology

/-- When `R` is Noetherian, `M` and `L` are finitely generated, and `a ^ t ≤ ann_R(L)`,
`Tor_i^R(M, L)` is `R`-linearly equivalent to `generalizedLocalHomology i a M L`. -/
def torLinearEquiv [IsNoetherianRing R] (i : ℕ) (a : _root_.Ideal R)
    (M L : _root_.ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R L] {t : ℕ}
    (ht : a ^ t ≤ Module.annihilator R L) :
    ((Tor (_root_.ModuleCat.{u} R) i).obj M).obj L ≃ₗ[R] generalizedLocalHomology i a M L := by
  let P_ex := ModuleCat.exists_projectiveResolution_finite_free L
  let P := Classical.choose P_ex
  let F := (tensoringLeft (_root_.ModuleCat.{u} R)).obj M
  let C := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  have _ : ∀ k, Module.Finite R (C.X k) := fun k ↦ by
    have _ : Module.Finite R (P.complex.X k) := (Classical.choose_spec P_ex k).2
    change Module.Finite R (M ⊗[R] P.complex.X k); infer_instance
  let isoC : ((Tor (_root_.ModuleCat.{u} R) i).obj M).obj L ≅ C.homology i :=
    P.isoLeftDerivedObj F i
  have hann : a ^ t ≤ Module.annihilator R (C.homology i) :=
    le_trans ht <| le_trans le_sup_right <|
      le_trans (ModuleCat.sup_annihilator_le_annihilator_tor i M L) fun r hr ↦
        Module.mem_annihilator.2 fun x ↦ by
          obtain ⟨y, hy⟩ := isoC.toLinearEquiv.surjective x
          rw [← hy, ← map_smul, Module.mem_annihilator.1 hr y, map_zero]
  exact isoC.toLinearEquiv.trans ((artinReesHomologyLimEquiv C a i t hann).trans
    ((TauCeti.ModuleTower.limEquivOfIso (localHomologyTowerIsoQuotientTower P a i).symm).trans
      (toLimEquiv i a M L).symm))

/-- Over a Noetherian ring `R`, if `M` and `L` are finitely generated and `a ^ t ≤ ann_R(L)`, then
`generalizedLocalHomology i a M L` is finitely generated over `AdicCompletion a R`. -/
theorem finite_of_finite_of_pow_le_annihilator [IsNoetherianRing R] (i : ℕ) (a : _root_.Ideal R)
    (M L : _root_.ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R L] {t : ℕ}
    (ht : a ^ t ≤ Module.annihilator R L) :
    Module.Finite (_root_.AdicCompletion a R) (generalizedLocalHomology i a M L) := by
  have _ : Module.Finite R (((Tor (_root_.ModuleCat.{u} R) i).obj M).obj L) :=
    ModuleCat.finite_tor i M L
  exact (AdicCompletion.finite_iff_of_pow_le_annihilator a (generalizedLocalHomology i a M L)
    (le_trans ht (le_trans le_sup_right (annihilator_le i a M L)))).mpr
    (Module.Finite.equiv (torLinearEquiv i a M L ht))

end generalizedLocalHomology

end TorComparison

section SupIdeal

variable {R : Type u} [CommRing R]

private lemma sup_pow_smul_top_eq (a J : _root_.Ideal R) (L : Type u) [AddCommGroup L] [Module R L]
    (hJ : J ≤ Module.annihilator R L) (n : ℕ) :
    (a ⊔ J) ^ n • (⊤ : Submodule R L) = a ^ n • (⊤ : Submodule R L) := by
  have hJ_bot : J • (⊤ : Submodule R L) = ⊥ :=
    eq_bot_iff.2 <| Submodule.smul_le.2 fun r hr x _ ↦ Module.mem_annihilator.1 (hJ hr) x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Submodule.mul_smul, Submodule.mul_smul, ih, Submodule.sup_smul]
    have hJK : J • (a ^ n • (⊤ : Submodule R L)) = ⊥ :=
      eq_bot_iff.2 (hJ_bot ▸ Submodule.smul_mono le_rfl le_top)
    rw [hJK, sup_bot_eq]

private lemma sup_pow_le_pow_sup (a J : _root_.Ideal R) (n : ℕ) : (a ⊔ J) ^ n ≤ a ^ n ⊔ J := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (a ⊔ J) ^ (n + 1) = (a ⊔ J) * (a ⊔ J) ^ n := pow_succ' _ n
      _ ≤ (a ⊔ J) * (a ^ n ⊔ J) := _root_.Ideal.mul_mono_right ih
      _ = (a * a ^ n ⊔ a * J) ⊔ (J * a ^ n ⊔ J * J) := by
        rw [_root_.Ideal.sup_mul, _root_.Ideal.mul_sup, _root_.Ideal.mul_sup]
      _ ≤ a ^ (n + 1) ⊔ J := sup_le
        (sup_le (by rw [← pow_succ']; exact le_sup_left)
          (le_trans _root_.Ideal.mul_le_right le_sup_right))
        (sup_le (le_trans _root_.Ideal.mul_le_left le_sup_right)
          (le_trans _root_.Ideal.mul_le_left le_sup_right))

namespace generalizedLocalHomology

private def supTowerIso (i : ℕ) (a J : _root_.Ideal R) (L N : _root_.ModuleCat.{u} R)
    (hJ : J ≤ Module.annihilator R L) :
    localHomologyTower i (a ⊔ J) L N ≅ localHomologyTower i a L N :=
  NatIso.ofComponents
    (fun ⟨n⟩ ↦ ((Tor (_root_.ModuleCat.{u} R) i).mapIso
      (Submodule.quotEquivOfEq _ _ (sup_pow_smul_top_eq a J L hJ n)).toModuleIso).app N)
    fun {m n} f ↦ by
      rcases m with ⟨m⟩; rcases n with ⟨n⟩
      rw [Subsingleton.elim f (homOfLE (leOfHom f.unop)).op]
      dsimp only [NatIso.ofComponents_hom_app]
      change ((Tor (_root_.ModuleCat.{u} R) i).map _).app N ≫
          ((Tor (_root_.ModuleCat.{u} R) i).mapIso _).hom.app N =
        ((Tor (_root_.ModuleCat.{u} R) i).mapIso _).hom.app N ≫
          ((Tor (_root_.ModuleCat.{u} R) i).map _).app N
      rw [Functor.mapIso_hom, Functor.mapIso_hom, ← NatTrans.comp_app, ← NatTrans.comp_app,
        ← Functor.map_comp, ← Functor.map_comp]
      congr 2; ext x; rfl

/-- If `J ≤ ann_R(L)`, then `generalizedLocalHomology i (a ⊔ J) L N` is `R`-linearly equivalent
to `generalizedLocalHomology i a L N`. -/
def supIdealEquiv (i : ℕ) (a J : _root_.Ideal R) (L N : _root_.ModuleCat.{u} R)
    (hJ : J ≤ Module.annihilator R L) :
    generalizedLocalHomology i (a ⊔ J) L N ≃ₗ[R] generalizedLocalHomology i a L N :=
  (toLimEquiv i (a ⊔ J) L N).trans <|
    (TauCeti.ModuleTower.limEquivOfIso (supTowerIso i a J L N hJ)).trans (toLimEquiv i a L N).symm

private lemma π_supIdealEquiv (i : ℕ) (a J : _root_.Ideal R) (L N : _root_.ModuleCat.{u} R)
    (hJ : J ≤ Module.annihilator R L) (n : ℕ) (x : generalizedLocalHomology i (a ⊔ J) L N) :
    π i a L N n (supIdealEquiv i a J L N hJ x) =
      ((supTowerIso i a J L N hJ).hom.app (op n)).hom (π i (a ⊔ J) L N n x) := by
  rw [π_apply, π_apply, supIdealEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, TauCeti.ModuleTower.limEquivOfIso_apply,
    TauCeti.ModuleTower.coe_limMap_apply, TauCeti.ModuleTower.productMap_apply, toLimEquiv_apply]

private lemma sup_step_exists (a J : _root_.Ideal R) {b_n b_succ r : R} {n : ℕ}
    (hstep : b_succ - b_n ∈ (a ⊔ J) ^ n) (hr : r - b_n ∈ J) :
    ∃ r' : R, (r' - b_succ ∈ J) ∧ (r' - r ∈ a ^ n) := by
  have hmem : b_succ - r ∈ a ^ n ⊔ J := by
    rw [show b_succ - r = (b_succ - b_n) - (r - b_n) from by ring]
    exact Submodule.sub_mem _ (sup_pow_le_pow_sup a J n hstep) ((le_sup_right : J ≤ a ^ n ⊔ J) hr)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hmem
  have hsub : (r + u) - b_succ = -v := by rw [eq_add_of_sub_eq huv.symm]; ring
  exact ⟨r + u, hsub ▸ J.neg_mem hv, by rwa [add_sub_cancel_left]⟩

private lemma exists_lift_adicCompletion_sup (i : ℕ) (a J : _root_.Ideal R)
    (L N : _root_.ModuleCat.{u} R)
    (hJ : J ≤ Module.annihilator R L) (y : _root_.AdicCompletion (a ⊔ J) R) :
    ∃ y' : _root_.AdicCompletion a R, ∀ x : generalizedLocalHomology i (a ⊔ J) L N,
      supIdealEquiv i a J L N hJ (y • x) = y' • supIdealEquiv i a J L N hJ x := by
  let e := supIdealEquiv i a J L N hJ
  choose b hb using fun n ↦
    _root_.Ideal.Quotient.mk_surjective (_root_.AdicCompletion.evalₐ (a ⊔ J) n y)
  have hstep_b : ∀ n, b (n + 1) - b n ∈ (a ⊔ J) ^ n := fun n ↦ by
    have hfac := _root_.AdicCompletion.factor_evalₐ (Nat.le_succ n) y
    rw [← hb (n + 1), ← hb n, _root_.Ideal.Quotient.factor_mk] at hfac
    exact _root_.Ideal.Quotient.eq.1 hfac
  let seq : (n : ℕ) → Σ' r : R, r - b n ∈ J := Nat.rec ⟨b 0, by simp⟩ fun n ⟨r, hr⟩ ↦
    let hex := sup_step_exists a J (hstep_b n) hr
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  let r' : ℕ → R := fun n ↦ (seq n).1
  have hcauchy : _root_.AdicCompletion.IsAdicCauchy a R r' := by
    rw [_root_.AdicCompletion.isAdicCauchy_iff]
    intro n; rw [SModEq.sub_mem, smul_eq_mul, _root_.Ideal.mul_top, ← neg_mem_iff, neg_sub]
    exact (Classical.choose_spec (sup_step_exists a J (hstep_b n) (seq n).2)).2
  refine ⟨_root_.AdicCompletion.mk a R ⟨r', hcauchy⟩, fun x ↦ ?_⟩
  ext n
  have h1 := limπ_adicCompletion_smul_eq_smul i (a ⊔ J) L N y x n (b n) (hb n).symm
  have h2 := limπ_adicCompletion_smul_eq_smul i a L N
    (_root_.AdicCompletion.mk a R ⟨r', hcauchy⟩) (e x) n (r' n)
    (_root_.AdicCompletion.evalₐ_mk a n ⟨r', hcauchy⟩)
  rw [π_supIdealEquiv, h1, map_smul, ← π_supIdealEquiv, h2]
  have hann_J : J ≤ Module.annihilator R ((localHomologyTower i a L N).obj (op n)) := by
    refine le_trans hJ (le_trans ?_ (le_trans le_sup_left
      (ModuleCat.sup_annihilator_le_annihilator_tor i
        (_root_.ModuleCat.of R (L ⧸ (a ^ n • (⊤ : Submodule R L)))) N)))
    refine fun s hs ↦ Module.mem_annihilator.2 fun q ↦ ?_
    obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Module.mem_annihilator.1 hs l, Submodule.Quotient.mk_zero]
  exact (eq_of_sub_eq_zero <| by
    rw [← sub_smul]; exact Module.mem_annihilator.1 (hann_J (seq n).2) _).symm

/-- If `J ≤ ann_R(L)`, then `generalizedLocalHomology i (a ⊔ J) L N` is finitely generated over
`AdicCompletion (a ⊔ J) R` if and only if `generalizedLocalHomology i a L N` is finitely generated
over `AdicCompletion a R`. -/
theorem finite_adicCompletion_sup_iff (i : ℕ) (a J : _root_.Ideal R)
    (L N : _root_.ModuleCat.{u} R) (hJ : J ≤ Module.annihilator R L) :
    Module.Finite (_root_.AdicCompletion (a ⊔ J) R) (generalizedLocalHomology i (a ⊔ J) L N) ↔
      Module.Finite (_root_.AdicCompletion a R) (generalizedLocalHomology i a L N) := by
  classical
  let H₁ := generalizedLocalHomology i (a ⊔ J) L N
  let H₂ := generalizedLocalHomology i a L N
  let e : H₁ ≃ₗ[R] H₂ := supIdealEquiv i a J L N hJ
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := _root_.AdicCompletion (a ⊔ J) R) (M := H₁)
    refine Module.finite_def.2 ⟨s.image e, eq_top_iff.2 fun w _ ↦ ?_⟩
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1
      (hs ▸ Submodule.mem_top :
        e.symm w ∈ Submodule.span (_root_.AdicCompletion (a ⊔ J) R) (s : Set H₁))
    rw [show w = ∑ v ∈ s, e (c v • v) from by rw [← map_sum, hc, e.apply_symm_apply]]
    refine Submodule.sum_mem _ fun v hv ↦ ?_
    obtain ⟨y', hy'⟩ := exists_lift_adicCompletion_sup i a J L N hJ (c v)
    rw [hy' v]
    exact Submodule.smul_mem _ y' (Submodule.subset_span (Finset.mem_image_of_mem e hv))
  · let φ : _root_.AdicCompletion a R →ₐ[R] _root_.AdicCompletion (a ⊔ J) R :=
      _root_.AdicCompletion.mapₐ (AlgHom.id R R) (by simp)
    have hφ_act (z : _root_.AdicCompletion a R) (x : H₁) : e (φ z • x) = z • e x := by
      ext n; obtain ⟨b, hb⟩ :=
        _root_.Ideal.Quotient.mk_surjective (_root_.AdicCompletion.evalₐ a n z)
      have hb' : _root_.AdicCompletion.evalₐ (a ⊔ J) n (φ z) =
          _root_.Ideal.Quotient.mk ((a ⊔ J) ^ n) b := by
        simp [φ, _root_.AdicCompletion.evalₐ_mapₐ, ← hb]
      rw [π_supIdealEquiv, limπ_adicCompletion_smul_eq_smul i (a ⊔ J) L N (φ z) x n b hb',
        map_smul, ← π_supIdealEquiv,
        limπ_adicCompletion_smul_eq_smul i a L N z (e x) n b hb.symm]
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := _root_.AdicCompletion a R) (M := H₂)
    refine Module.finite_def.2 ⟨s.image e.symm, eq_top_iff.2 fun w _ ↦ ?_⟩
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1
      (hs ▸ Submodule.mem_top : e w ∈ Submodule.span (_root_.AdicCompletion a R) (s : Set H₂))
    rw [show w = ∑ v ∈ s, φ (c v) • e.symm v from e.injective <| by
      rw [← hc, map_sum]; exact Finset.sum_congr rfl fun v _ ↦ by rw [hφ_act, e.apply_symm_apply]]
    exact Submodule.sum_mem _ fun v hv ↦ Submodule.smul_mem _ (φ (c v))
      (Submodule.subset_span (Finset.mem_image_of_mem e.symm hv))

end generalizedLocalHomology

end SupIdeal

end LocalHomology

end PaperLib

end
