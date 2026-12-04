module

public import PaperLib.AlgebraicGeometry.Differential.LogarithmicArrangement
public import PaperLib.AlgebraicGeometry.VectorBundle.LogarithmicTwist
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BundleExactness
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Deligne's Generalized Poincaré Residue Exact Sequence

This module constructs the Poincaré residue morphism for a simple normal crossings (SNC) divisor
arrangement `𝒟` on a `K`-scheme `X` and proves Deligne's generalized Poincaré residue short exact
sequence `0 ⟶ Ω¹_X(log 𝒟') ⟶ Ω¹_X(log 𝒟) ⟶ ⨁_{D ∈ 𝒟 \ 𝒟'} ι_{D,*} 𝒪_D ⟶ 0` for any
sub-arrangement `𝒟' ⊆ 𝒟`, under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.poincareResidueComponent`: the Poincaré residue morphism
  `Ω¹_X(log 𝒟) ⟶ ι_{D,*} 𝒪_D` along a single component `D ∈ 𝒟`.
* `PaperLib.AlgebraicGeometry.poincareResidueMap`: the direct-sum Poincaré residue morphism
  `Ω¹_X(log 𝒟) ⟶ ⨁_{D ∈ 𝒟 \ 𝒟'} ι_{D,*} 𝒪_D`.

## Main results

* `PaperLib.AlgebraicGeometry.poincareResidueMap_comp_π`: the `D`-th biproduct projection of
  `poincareResidueMap` equals `poincareResidueComponent`.
* `PaperLib.AlgebraicGeometry.logCotangentSubInclusion_comp_poincareResidueMap`: vanishing of the
  composite `Ω¹_X(log 𝒟') ⟶ Ω¹_X(log 𝒟) ⟶ ⨁_{D ∈ 𝒟 \ 𝒟'} ι_{D,*} 𝒪_D`.
* `PaperLib.AlgebraicGeometry.shortExact_poincareResidueMap`: exactness of the generalized Poincaré
  residue short complex.
* `PaperLib.AlgebraicGeometry.poincareResidueComponent_app_of_dlog`: the logarithmic-derivative
  residue identity `Res_D(df / f) = 1`.

## References

* P. Deligne, *Équations différentielles à points singuliers réguliers*, Lecture Notes in Math.
  163, Springer, 1970, Ch. II, §3, Props. 3.3 & 3.6.
* H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992,
  §2.3.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TopologicalSpace TauCeti.AlgebraicGeometry TauCeti.SmoothPair

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Ring-Level Chart Invariance of Logarithmic Basis Derivations -/

section RingChartInvariance

variable {K : Type*} [Field K] {R : Type*} [CommRing R] {σ : K →+* R} {I : Ideal R}

private lemma dvd_of_flat_mvPolynomial_X_singleton (c : AlgebraicChart K σ I)
    (i₀ j₀ : Fin c.n) (hne : j₀ ≠ i₀) {a : R}
    (hdvd : c.coord (MvPolynomial.X i₀) ∣ a * c.coord (MvPolynomial.X j₀)) :
    c.coord (MvPolynomial.X i₀) ∣ a := by
  let A := MvPolynomial (Fin c.n) K
  let : Algebra A R := c.coord.toAlgebra
  have : Algebra.Etale A R := c.etale
  let p₀ : A := MvPolynomial.X i₀
  let q₀ : A := MvPolynomial.X j₀
  let I₀ : Ideal A := Ideal.span {p₀}
  have hI₀_prime : I₀.IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero i₀)).mpr MvPolynomial.prime_X
  have hq₀_notMem : q₀ ∉ I₀ := fun hmem ↦ by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    let ev : A →+* K := MvPolynomial.eval fun j : Fin c.n ↦ if j = i₀ then 0 else 1
    have hp : ev p₀ = 0 := by dsimp [ev, p₀]; rw [MvPolynomial.eval_X]; simp
    have hq : ev q₀ = 1 := by dsimp [ev, q₀]; rw [MvPolynomial.eval_X]; simp [hne]
    have h01 := congrArg ev hg
    rw [hq, map_mul, hp, zero_mul] at h01
    exact one_ne_zero h01
  let φ : (A ⧸ I₀) →ₗ[A] (A ⧸ I₀) := LinearMap.lsmul A (A ⧸ I₀) q₀
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : q₀ * (x' - y') ∈ I₀ := by simpa [φ, mul_sub] using Ideal.Quotient.eq.mp hxy
    exact Ideal.Quotient.eq.mpr ((hI₀_prime.mem_or_mem hmem).resolve_left hq₀_notMem)
  obtain ⟨t, ht⟩ := hdvd
  have hzero : φ.lTensor R (a ⊗ₜ[A] Ideal.Quotient.mk I₀ 1) = 0 := by
    change a ⊗ₜ[A] (q₀ • Ideal.Quotient.mk I₀ (1 : A)) = 0
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, c.coord.algebraMap_toAlgebra,
      show c.coord q₀ * a = p₀ • t by
        rw [Algebra.smul_def, c.coord.algebraMap_toAlgebra, mul_comm]; exact ht,
      TensorProduct.smul_tmul, show p₀ • Ideal.Quotient.mk I₀ (1 : A) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (by
          dsimp only
          rw [smul_eq_mul, mul_one]; exact Ideal.mem_span_singleton_self p₀),
      TensorProduct.tmul_zero]
  have htmul := (Module.Flat.lTensor_preserves_injective_linearMap (M := R) φ hφ_inj)
    (hzero.trans (map_zero _).symm)
  have hmk := congrArg (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I₀).symm htmul
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, map_zero, one_smul] at hmk
  have hmem : a ∈ I₀.map c.coord := Ideal.Quotient.eq_zero_iff_mem.mp hmk
  rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmem

private lemma coord_X_mul_eq_zero_imp (c : AlgebraicChart K σ I) (k : Fin c.r)
    {a : R} (ha : c.coord (MvPolynomial.X (Fin.castLE c.le k)) * a = 0) : a = 0 := by
  have hdvd : c.coord (MvPolynomial.X (Fin.castLE c.le k)) ∣ c.generator := by
    rw [c.generator_eq_prod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  obtain ⟨q, hq⟩ := hdvd
  exact (mem_nonZeroDivisors_iff.mp c.generator_mem_nonZeroDivisors).1 a (by
    calc c.generator * a = q * (c.coord (MvPolynomial.X (Fin.castLE c.le k)) * a) := by
          rw [hq]; ring
      _ = 0 := by rw [ha, mul_zero])

private lemma exists_smul_sub_logDerivElem_of_span_eq [Algebra K R]
    (c₁ c₂ : AlgebraicChart K σ I) (hσ : algebraMap K R = σ)
    (k₁ : Fin c₁.r) (k₂ : Fin c₂.r)
    (hspan : Ideal.span {c₁.coord (MvPolynomial.X (Fin.castLE c₁.le k₁))} =
      Ideal.span {c₂.coord (MvPolynomial.X (Fin.castLE c₂.le k₂))}) :
    ∃ t : logDerivationSubmodule K I,
      logDerivElem c₂ hσ (Fin.castLE c₂.le k₂) - logDerivElem c₁ hσ (Fin.castLE c₁.le k₁) =
        c₁.coord (MvPolynomial.X (Fin.castLE c₁.le k₁)) • t := by
  let i₁ : Fin c₁.n := Fin.castLE c₁.le k₁
  let i₂ : Fin c₂.n := Fin.castLE c₂.le k₂
  let z₁ : R := c₁.coord (MvPolynomial.X i₁)
  let z₂ : R := c₂.coord (MvPolynomial.X i₂)
  let δ₁ : logDerivationSubmodule K I := logDerivElem c₁ hσ i₁
  let δ₂ : logDerivationSubmodule K I := logDerivElem c₂ hσ i₂
  have hreg : ∀ a b : R, z₁ * a = z₁ * b → a = b := fun a b hab ↦
    sub_eq_zero.mp (coord_X_mul_eq_zero_imp c₁ k₁ (by linear_combination hab))
  obtain ⟨u, hu⟩ : z₁ ∣ z₂ :=
    Ideal.mem_span_singleton.mp (hspan ▸ Ideal.mem_span_singleton_self z₂)
  obtain ⟨v, hv⟩ : z₂ ∣ z₁ :=
    Ideal.mem_span_singleton.mp (hspan.symm ▸ Ideal.mem_span_singleton_self z₁)
  have hδ₁_apply : ∀ a : R, (δ₁ : Derivation K R R) a = z₁ * coordDeriv c₁ hσ i₁ a := fun a ↦ by
    dsimp [δ₁, z₁]
    rw [coe_logDerivElem]
    have hlt : (i₁ : ℕ) < c₁.r := k₁.2
    simp only [hlt, ↓reduceIte, smul_apply, smul_eq_mul]
  have hδ₂_apply : ∀ a : R, (δ₂ : Derivation K R R) a = z₂ * coordDeriv c₂ hσ i₂ a := fun a ↦ by
    dsimp [δ₂, z₂]
    rw [coe_logDerivElem]
    have hlt : (i₂ : ℕ) < c₂.r := k₂.2
    simp only [hlt, ↓reduceIte, smul_apply, smul_eq_mul]
  have hδ₂_dvd : ∀ a : R, z₁ ∣ (δ₂ : Derivation K R R) a := fun a ↦ by
    rw [hδ₂_apply, hu]; exact ⟨u * coordDeriv c₂ hσ i₂ a, by ring⟩
  have hcoeff_dvd : ∀ j : Fin c₁.n, z₁ ∣ (logDerivationBasis c₁ hσ).repr (δ₂ - δ₁) j := fun j ↦ by
    let b := (logDerivationBasis c₁ hσ).repr (δ₂ - δ₁) j
    have hrel := logDerivationBasis_repr_apply_eq c₁ hσ (δ₂ - δ₁) j
    rw [show ((δ₂ - δ₁ : logDerivationSubmodule K I) : Derivation K R R)
        (c₁.coord (MvPolynomial.X j)) = (δ₂ : Derivation K R R) (c₁.coord (MvPolynomial.X j)) -
        (δ₁ : Derivation K R R) (c₁.coord (MvPolynomial.X j)) from rfl] at hrel
    by_cases hji : j = i₁
    · subst hji; simp only [show (i₁ : ℕ) < c₁.r from k₁.2, ↓reduceIte] at hrel
      have h1 : (δ₁ : Derivation K R R) z₁ = z₁ := by rw [hδ₁_apply, coordDeriv_coord_X]; simp
      have hδ₂z₂ : (δ₂ : Derivation K R R) z₂ = z₂ := by rw [hδ₂_apply, coordDeriv_coord_X]; simp
      have h2 : (δ₂ : Derivation K R R) z₁ = z₁ + z₂ * z₂ * coordDeriv c₂ hσ i₂ v := by
        have hleib := (δ₂ : Derivation K R R).leibniz z₂ v; simp only [smul_eq_mul] at hleib
        calc (δ₂ : Derivation K R R) z₁ = (δ₂ : Derivation K R R) (z₂ * v) := by rw [hv]
          _ = z₂ * (z₂ * coordDeriv c₂ hσ i₂ v) + v * z₂ := by rw [hleib, hδ₂_apply v, hδ₂z₂]
          _ = z₁ + z₂ * z₂ * coordDeriv c₂ hσ i₂ v := by rw [hv]; ring
      exact ⟨u * u * coordDeriv c₂ hσ i₂ v, hreg _ _ <| by
        calc z₁ * b = (δ₂ : Derivation K R R) z₁ - (δ₁ : Derivation K R R) z₁ := hrel
          _ = z₂ * z₂ * coordDeriv c₂ hσ i₂ v := by rw [h1, h2]; ring
          _ = z₁ * (z₁ * (u * u * coordDeriv c₂ hσ i₂ v)) := by rw [hu]; ring⟩
    · have h1 : (δ₁ : Derivation K R R) (c₁.coord (MvPolynomial.X j)) = 0 := by
        rw [hδ₁_apply, coordDeriv_coord_X, ite_eq_right_iff.mpr fun h ↦ absurd h hji, mul_zero]
      rw [h1, sub_zero] at hrel
      by_cases hjr : (j : ℕ) < c₁.r
      · simp only [hjr, ↓reduceIte] at hrel
        obtain ⟨c, hc⟩ := hδ₂_dvd (c₁.coord (MvPolynomial.X j))
        exact dvd_of_flat_mvPolynomial_X_singleton c₁ i₁ j hji
          ⟨c, (mul_comm b _).trans (hrel.trans hc)⟩
      · simp only [hjr, ↓reduceIte, one_mul] at hrel; rw [hrel]; exact hδ₂_dvd _
  choose q hq using hcoeff_dvd
  refine ⟨∑ j : Fin c₁.n, q j • logDerivElem c₁ hσ j, ?_⟩
  rw [Finset.smul_sum]; conv_lhs => rw [← (logDerivationBasis c₁ hσ).sum_repr (δ₂ - δ₁)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← hq j, logDerivationBasis_apply]

end RingChartInvariance

/-! ### 2. Evaluation Pairing and Affine Dual Comparison Helpers -/

section IhomEvalHelpers

private lemma hom_app_naturality {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    {V W : X.Opens} (i : W ⟶ V) (s : Γ(M, V)) :
    N.presheaf.map i.op (Scheme.Modules.Hom.app f V s) =
      Scheme.Modules.Hom.app f W (M.presheaf.map i.op s) :=
  (PresheafOfModules.naturality_apply f.val i.op s).symm

private lemma hom_app_comp {X : Scheme.{u}} {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P)
    (U : X.Opens) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app (f ≫ g) U s =
      Scheme.Modules.Hom.app g U (Scheme.Modules.Hom.app f U s) := by
  rw [Scheme.Modules.Hom.app_apply, Scheme.Modules.Hom.app_apply, Scheme.Modules.Hom.app_apply]
  exact Scheme.Modules.Hom.comp_val_app_apply f g U s

private lemma sectionsFunctor_μ_eq_forget {X : Scheme.{u}} (V : X.Opens) (M N : X.Modules) :
    Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) M N =
      (Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget X.ringCatSheaf) M N).app (op V) := by
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf :=
    _root_.SheafOfModules.forget X.ringCatSheaf
  let _ : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  change Functor.LaxMonoidal.μ
      (F ⋙ TauCeti.PresheafOfModulesOfCommRing.evaluation (op V)) M N =
    (Functor.LaxMonoidal.μ F M N).app (op V)
  erw [Functor.LaxMonoidal.comp_μ, TauCeti.PresheafOfModulesOfCommRing.evaluation_μ,
    Category.id_comp]
  rfl

private noncomputable def ihomPairApp {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (ω : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) : Γ(X, V) :=
  ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app (𝟙_ X.Modules)).hom
    ω).hom m : Γ(X, V))

private lemma ihomPairApp_add_left {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (ω₁ ω₂ : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomPairApp M V (ω₁ + ω₂) m = ihomPairApp M V ω₁ m + ihomPairApp M V ω₂ m := by
  change ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app
    (𝟙_ X.Modules)).hom (ω₁ + ω₂)).hom m) = _
  erw [map_add, ModuleCat.hom_add, LinearMap.add_apply]; rfl

private lemma ihomPairApp_smul_left {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (r : Γ(X, V)) (ω : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomPairApp M V (r • ω) m = r * ihomPairApp M V ω m := by
  change ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app
    (𝟙_ X.Modules)).hom (r • ω)).hom m) = _
  erw [map_smul, ModuleCat.hom_smul, LinearMap.smul_apply]; rfl

private lemma ihomPairApp_sub_right {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (ω : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m₁ m₂ : Γ(M, V)) :
    ihomPairApp M V ω (m₁ - m₂) = ihomPairApp M V ω m₁ - ihomPairApp M V ω m₂ :=
  map_sub _ m₁ m₂

private lemma ihomPairApp_smul_right {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (ω : Γ((ihom M).obj (𝟙_ X.Modules), V)) (r : Γ(X, V)) (m : Γ(M, V)) :
    ihomPairApp M V ω (r • m) = r * ihomPairApp M V ω m :=
  map_smul _ r m

private lemma ihomPairApp_eq_ev {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (ω : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomPairApp M V ω m = ((ihom.ev M).app (𝟙_ X.Modules)).app V
      ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) M
        ((ihom M).obj (𝟙_ X.Modules))).hom (m ⊗ₜ[Γ(X, V)] ω)) := by
  have h0 := ConcreteCategory.congr_hom
    (Functor.ihomComparison_ev (Scheme.Modules.sectionsFunctor V) M (𝟙_ X.Modules))
    (m ⊗ₜ[Γ(X, V)] ω)
  simp only [ModuleCat.hom_comp, ModuleCat.ihom_ev_app, ModuleCat.hom_ofHom] at h0; exact h0

private lemma ihomPairApp_res {X : Scheme.{u}} (M : X.Modules) {V W : X.Opens}
    (i : W ⟶ V) (ω : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomPairApp M W (((ihom M).obj (𝟙_ X.Modules)).presheaf.map i.op ω)
        (M.presheaf.map i.op m) = X.presheaf.map i.op (ihomPairApp M V ω m) := by
  let N : X.Modules := (ihom M).obj (𝟙_ X.Modules)
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf :=
    _root_.SheafOfModules.forget X.ringCatSheaf
  let _ : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  let φ : F.obj M ⊗ F.obj N ⟶ F.obj (𝟙_ X.Modules) :=
    Functor.LaxMonoidal.μ F M N ≫ F.map ((ihom.ev M).app (𝟙_ X.Modules))
  have hL : ihomPairApp M V ω m = φ.app (op V) (m ⊗ₜ[Γ(X, V)] ω) := by
    rw [ihomPairApp_eq_ev, sectionsFunctor_μ_eq_forget]; rfl
  have hR : ihomPairApp M W (N.presheaf.map i.op ω) (M.presheaf.map i.op m) =
      φ.app (op W) (((PresheafOfModulesOfCommRing.Monoidal.tensorObj (F.obj M)
        (F.obj N)).map i.op) (m ⊗ₜ[Γ(X, V)] ω)) := by
    rw [ihomPairApp_eq_ev, sectionsFunctor_μ_eq_forget]
    erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul]; rfl
  rw [hL, hR]; exact PresheafOfModulesOfCommRing.naturality_apply φ i.op (m ⊗ₜ[Γ(X, V)] ω)

private lemma ihomPairApp_pre {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (U : X.Opens) (φ : Γ((ihom N).obj (𝟙_ X.Modules), U)) (m : Γ(M, U)) :
    ihomPairApp M U (Scheme.Modules.Hom.app ((MonoidalClosed.pre f).app (𝟙_ X.Modules)) U φ) m =
      ihomPairApp N U φ (Scheme.Modules.Hom.app f U m) := by
  let F := Scheme.Modules.sectionsFunctor U
  have hc := congrArg (fun S ↦ S.app (𝟙_ X.Modules)) (Functor.ihomComparison_whiskerLeft (F := F) f)
  change ((F.ihomComparison N).app (𝟙_ X.Modules) ≫
      (MonoidalClosed.pre (F.map f)).app (F.obj (𝟙_ X.Modules))) =
    (F.map ((MonoidalClosed.pre f).app (𝟙_ X.Modules)) ≫
      (F.ihomComparison M).app (𝟙_ X.Modules)) at hc
  have hφ := congrArg (fun l : _ ⟶ _ ↦ (l.hom φ).hom m) hc
  simp only [ModuleCat.hom_comp] at hφ; exact hφ.symm

private noncomputable def localPairApp {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D : X.IdealSheafData) (V : X.Opens)
    (ω : Γ(logCotangentSheaf K X D, V)) (m : Γ(logTangentSheaf K X D, V)) : Γ(X, V) :=
  ihomPairApp (logTangentSheaf K X D) V
    (Scheme.Modules.Hom.app (eqToIso (logCotangentSheaf_def K X D)).hom V ω) m

private lemma localPairApp_add_left {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D : X.IdealSheafData) (V : X.Opens)
    (ω₁ ω₂ : Γ(logCotangentSheaf K X D, V)) (m : Γ(logTangentSheaf K X D, V)) :
    localPairApp D V (ω₁ + ω₂) m =
      localPairApp D V ω₁ m + localPairApp D V ω₂ m := by
  dsimp only [localPairApp]
  rw [map_add, ihomPairApp_add_left]

private lemma localPairApp_smul_left {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D : X.IdealSheafData) (V : X.Opens) (r : Γ(X, V))
    (ω : Γ(logCotangentSheaf K X D, V)) (m : Γ(logTangentSheaf K X D, V)) :
    localPairApp D V (r • ω) m = r * localPairApp D V ω m := by
  dsimp only [localPairApp]; rw [Scheme.Modules.Hom.app_smul, ihomPairApp_smul_left]

private lemma localPairApp_sub_right {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D : X.IdealSheafData) (V : X.Opens)
    (ω : Γ(logCotangentSheaf K X D, V)) (m₁ m₂ : Γ(logTangentSheaf K X D, V)) :
    localPairApp D V ω (m₁ - m₂) = localPairApp D V ω m₁ - localPairApp D V ω m₂ :=
  ihomPairApp_sub_right _ _ _ m₁ m₂

private lemma localPairApp_smul_right {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D : X.IdealSheafData) (V : X.Opens)
    (ω : Γ(logCotangentSheaf K X D, V)) (r : Γ(X, V)) (m : Γ(logTangentSheaf K X D, V)) :
    localPairApp D V ω (r • m) = r * localPairApp D V ω m :=
  ihomPairApp_smul_right _ _ _ r m

private lemma localPairApp_res {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D : X.IdealSheafData) {V W : X.Opens} (i : W ⟶ V)
    (ω : Γ(logCotangentSheaf K X D, V)) (m : Γ(logTangentSheaf K X D, V)) :
    localPairApp D W ((logCotangentSheaf K X D).presheaf.map i.op ω)
        ((logTangentSheaf K X D).presheaf.map i.op m) =
      X.presheaf.map i.op (localPairApp D V ω m) := by
  dsimp only [localPairApp]; rw [← hom_app_naturality (eqToIso (logCotangentSheaf_def K X D)).hom]
  exact ihomPairApp_res (logTangentSheaf K X D) i _ m

private lemma localPairApp_subInclusion {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    (h𝒟 : IsSncArrangement K 𝒟) (U : X.Opens)
    (α : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟'), U))
    (m : Γ(logTangentSheaf K X (arrangementIdeal 𝒟), U)) :
    localPairApp (arrangementIdeal 𝒟) U
        (Scheme.Modules.Hom.app (logCotangentSubInclusion K hsub h𝒟) U α) m =
      localPairApp (arrangementIdeal 𝒟') U α
        (Scheme.Modules.Hom.app (logTangentSubInclusion K hsub h𝒟) U m) := by
  dsimp only [localPairApp]
  have hmor : logCotangentSubInclusion K hsub h𝒟 ≫
      (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟))).hom =
      (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟'))).hom ≫
        (MonoidalClosed.pre (logTangentSubInclusion K hsub h𝒟)).app (𝟙_ X.Modules) := by
    rw [logCotangentSubInclusion_def, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [← hom_app_comp, hmor, hom_app_comp]
  exact ihomPairApp_pre (logTangentSubInclusion K hsub h𝒟) U _ m

end IhomEvalHelpers

/-! ### 3. Local Residue on Chart Affine Opens and Gluing to `poincareResidueComponent` -/

section PoincareResidueComponent

private noncomputable def unitToPushforwardSubscheme {X : Scheme.{u}} (D : X.IdealSheafData) :
    𝟙_ X.Modules ⟶ (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules) :=
  SheafOfModules.unitToPushforwardObjUnit D.subschemeι.toRingCatSheafHom

private noncomputable def unitToPushforwardApp {X : Scheme.{u}} (D : X.IdealSheafData)
    (U : X.Opens) :
    Γ(X, U) →ₗ[Γ(X, U)]
      Γ((Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules), U) where
  toFun s := Scheme.Modules.Hom.app (unitToPushforwardSubscheme D) U s
  map_add' s₁ s₂ := (Scheme.Modules.Hom.app (unitToPushforwardSubscheme D) U).hom.map_add s₁ s₂
  map_smul' r s := Scheme.Modules.Hom.app_smul (unitToPushforwardSubscheme D) r s

private lemma unitToPushforwardApp_eq_zero_iff {X : Scheme.{u}} (D : X.IdealSheafData)
    {U : X.Opens} {s : Γ(X, U)} :
    unitToPushforwardApp D U s = 0 ↔ s ∈ D.sections U :=
  D.subschemeι_app_eq_zero_iff

private lemma unitToPushforwardApp_surjective {X : Scheme.{u}} (D : X.IdealSheafData)
    (U : X.affineOpens) :
    Function.Surjective (unitToPushforwardApp D U.1) :=
  D.subschemeι_app_surjective U

private lemma unitToPushforwardApp_naturality {X : Scheme.{u}} (D : X.IdealSheafData)
    {V W : X.Opens} (i : W ⟶ V) (s : Γ(X, V)) :
    ((Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)).presheaf.map i.op
        (unitToPushforwardApp D V s) =
      unitToPushforwardApp D W (X.presheaf.map i.op s) :=
  hom_app_naturality (unitToPushforwardSubscheme D) i s

private lemma pushforwardUnit_eq_zero_of_ideal_top {X : Scheme.{u}} (D : X.IdealSheafData)
    {U : X.affineOpens} (hU : D.ideal U = ⊤)
    (x : Γ((Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules), U.1)) :
    x = 0 := by
  obtain ⟨s, rfl⟩ := unitToPushforwardApp_surjective D U x
  exact (unitToPushforwardApp_eq_zero_iff D).mpr
    (by rw [D.sections_eq_ideal U, hU]; exact Submodule.mem_top)

private structure SncChart (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (𝒟 : Finset X.IdealSheafData) (U : X.affineOpens) where
  c : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom)
    ((arrangementIdeal 𝒟).ideal U)
  idx : Fin c.r ↪ ↥𝒟
  hcoord : ∀ k : Fin c.r,
    (idx k).1.ideal U = Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le k))}
  hnot : ∀ D ∈ 𝒟, D ∉ Set.range (fun k ↦ (idx k).1) → D.ideal U = ⊤

private noncomputable def SncChart.restrictBasicOpen {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} {U : X.affineOpens}
    (ch : SncChart K 𝒟 U) (f : Γ(X, U)) : SncChart K 𝒟 (X.affineBasicOpen f) := by
  let W : X.affineOpens := X.affineBasicOpen f; let j : W.1 ⟶ U.1 := homOfLE (X.basicOpen_le f)
  let res : Γ(X, U) →+* Γ(X, W) := (X.presheaf.map j.op).hom
  let : Algebra Γ(X, U) Γ(X, W) := res.toAlgebra
  have : IsLocalization.Away f Γ(X, W) := U.2.isLocalization_basicOpen f
  have het : res.Etale := RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway f)
  let cW : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op W.1)).hom)
      ((arrangementIdeal 𝒟).ideal W) :=
    { n := ch.c.n, r := ch.c.r, le := ch.c.le, coord := res.comp ch.c.coord
      coord_comp_C := by
        rw [RingHom.comp_assoc, ch.c.coord_comp_C, ← CommRingCat.hom_comp,
          ← (X.baseRingToStructurePresheaf K).naturality]; rfl
      etale := het.comp ch.c.etale
      ideal_eq := by
        have h1 := congrArg (Ideal.map res) ch.c.ideal_eq
        have h0 : ((arrangementIdeal 𝒟).ideal U).map res = (arrangementIdeal 𝒟).ideal W :=
          (arrangementIdeal 𝒟).map_ideal_basicOpen U f
        rw [← h0, h1, Ideal.map_span, Set.image_singleton]; rfl }
  refine ⟨cW, ch.idx, fun k ↦ ?_, fun D hD hDn ↦ ?_⟩
  · have h1 := congrArg (Ideal.map res) (ch.hcoord k)
    have h0 : ((ch.idx k).1.ideal U).map res = (ch.idx k).1.ideal W :=
      (ch.idx k).1.map_ideal_basicOpen U f
    rw [h0, Ideal.map_span, Set.image_singleton] at h1; exact h1
  · exact (D.map_ideal_basicOpen U f).symm.trans (by rw [ch.hnot D hD hDn, Ideal.map_top]; rfl)

private noncomputable def chartLogTangentElem {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    {U : X.affineOpens} (ch : SncChart K 𝒟 U) (i : Fin ch.c.n) :
    Γ(logTangentSheaf K X (arrangementIdeal 𝒟), U.1) :=
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  (logTangentSectionsEquiv K U).symm (logDerivElem ch.c rfl i)

private noncomputable def localResFun {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    {U : X.affineOpens} (ch : SncChart K 𝒟 U) (D : X.IdealSheafData)
    (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1)) :
    Γ((Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules), U.1) := by
  classical
  exact if h : ∃ k : Fin ch.c.r, (ch.idx k).1 = D then
    unitToPushforwardApp D U.1
      (localPairApp (arrangementIdeal 𝒟) U.1 ω
        (chartLogTangentElem ch (Fin.castLE ch.c.le h.choose)))
  else 0

private lemma localResFun_of_idx {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    {U : X.affineOpens} (ch : SncChart K 𝒟 U) (D : X.IdealSheafData)
    (k : Fin ch.c.r) (hk : (ch.idx k).1 = D)
    (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1)) :
    localResFun ch D ω = unitToPushforwardApp D U.1 (localPairApp (arrangementIdeal 𝒟) U.1 ω
      (chartLogTangentElem ch (Fin.castLE ch.c.le k))) := by
  classical
  dsimp only [localResFun]
  have h : ∃ k' : Fin ch.c.r, (ch.idx k').1 = D := ⟨k, hk⟩
  simp only [h, ↓reduceDIte]
  rw [ch.idx.injective (Subtype.ext (h.choose_spec.trans hk.symm))]

private lemma localResFun_of_not_range {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    {U : X.affineOpens} (ch : SncChart K 𝒟 U) (D : X.IdealSheafData)
    (hD : D ∉ Set.range (fun k : Fin ch.c.r ↦ (ch.idx k).1))
    (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1)) :
    localResFun ch D ω = 0 := by
  classical
  dsimp only [localResFun]
  have h : ¬ ∃ k : Fin ch.c.r, (ch.idx k).1 = D := fun ⟨k, hk⟩ ↦ hD ⟨k, hk⟩
  simp only [h, ↓reduceDIte]

private lemma localResFun_add {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    {U : X.affineOpens} (ch : SncChart K 𝒟 U) (D : X.IdealSheafData)
    (ω₁ ω₂ : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1)) :
    localResFun ch D (ω₁ + ω₂) = localResFun ch D ω₁ + localResFun ch D ω₂ := by
  classical
  dsimp only [localResFun]
  split_ifs <;> [rw [localPairApp_add_left, map_add]; exact (add_zero 0).symm]

private lemma localResFun_smul {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    {U : X.affineOpens} (ch : SncChart K 𝒟 U) (D : X.IdealSheafData)
    (r : Γ(X, U.1)) (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1)) :
    localResFun ch D (r • ω) = r • localResFun ch D ω := by
  classical
  dsimp only [localResFun]
  split_ifs <;> [rw [localPairApp_smul_left, ← smul_eq_mul, map_smul]; exact (smul_zero r).symm]

private lemma localResFun_eq_of_charts {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    {U : X.affineOpens} (ch₁ ch₂ : SncChart K 𝒟 U) {D : X.IdealSheafData} (hD : D ∈ 𝒟)
    (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1)) :
    localResFun ch₁ D ω = localResFun ch₂ D ω := by
  by_cases htop : D.ideal U = ⊤
  · rw [pushforwardUnit_eq_zero_of_ideal_top D htop (localResFun ch₁ D ω),
      pushforwardUnit_eq_zero_of_ideal_top D htop (localResFun ch₂ D ω)]
  · have h1 : D ∈ Set.range (fun k : Fin ch₁.c.r ↦ (ch₁.idx k).1) :=
      by_contra fun hn ↦ htop (ch₁.hnot D hD hn)
    have h2 : D ∈ Set.range (fun k : Fin ch₂.c.r ↦ (ch₂.idx k).1) :=
      by_contra fun hn ↦ htop (ch₂.hnot D hD hn)
    obtain ⟨k₁, hk₁⟩ := h1
    obtain ⟨k₂, hk₂⟩ := h2
    dsimp only at hk₁ hk₂
    rw [localResFun_of_idx ch₁ D k₁ hk₁ ω, localResFun_of_idx ch₂ D k₂ hk₂ ω]
    let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    have hspan : Ideal.span {ch₁.c.coord (MvPolynomial.X (Fin.castLE ch₁.c.le k₁))} =
        Ideal.span {ch₂.c.coord (MvPolynomial.X (Fin.castLE ch₂.c.le k₂))} := by
      rw [← ch₁.hcoord k₁, hk₁, ← ch₂.hcoord k₂, hk₂]
    obtain ⟨t, ht⟩ := exists_smul_sub_logDerivElem_of_span_eq ch₁.c ch₂.c rfl k₁ k₂ hspan
    let z₁ : Γ(X, U) := ch₁.c.coord (MvPolynomial.X (Fin.castLE ch₁.c.le k₁))
    let t' : Γ(logTangentSheaf K X (arrangementIdeal 𝒟), U.1) :=
      (logTangentSectionsEquiv K U).symm t
    have hdiff : chartLogTangentElem ch₂ (Fin.castLE ch₂.c.le k₂) -
        chartLogTangentElem ch₁ (Fin.castLE ch₁.c.le k₁) = z₁ • t' := by
      dsimp only [chartLogTangentElem, t']
      rw [← map_sub (logTangentSectionsEquiv K U).symm, ht, map_smul]
    have hmem : localPairApp (arrangementIdeal 𝒟) U.1 ω
          (chartLogTangentElem ch₂ (Fin.castLE ch₂.c.le k₂)) -
        localPairApp (arrangementIdeal 𝒟) U.1 ω
          (chartLogTangentElem ch₁ (Fin.castLE ch₁.c.le k₁)) ∈ D.sections U.1 := by
      rw [← localPairApp_sub_right, hdiff, localPairApp_smul_right,
        D.sections_eq_ideal U, ← hk₁, ch₁.hcoord k₁, Ideal.mem_span_singleton]
      exact dvd_mul_right z₁ _
    have hzero : unitToPushforwardApp D U.1
        (localPairApp (arrangementIdeal 𝒟) U.1 ω
          (chartLogTangentElem ch₂ (Fin.castLE ch₂.c.le k₂)) -
        localPairApp (arrangementIdeal 𝒟) U.1 ω
          (chartLogTangentElem ch₁ (Fin.castLE ch₁.c.le k₁))) = 0 :=
      (unitToPushforwardApp_eq_zero_iff D).mpr hmem
    rw [map_sub] at hzero
    exact (sub_eq_zero.mp hzero).symm

private lemma chartLogTangentElem_map_basicOpen {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    {U : X.affineOpens} (ch : SncChart K 𝒟 U) (f : Γ(X, U)) (i : Fin ch.c.n) :
    (logTangentSheaf K X (arrangementIdeal 𝒟)).presheaf.map (homOfLE (X.basicOpen_le f)).op
        (chartLogTangentElem ch i) =
      chartLogTangentElem (ch.restrictBasicOpen f) i := by
  classical
  let W : X.affineOpens := X.affineBasicOpen f
  let j : W.1 ⟶ U.1 := homOfLE (X.basicOpen_le f)
  let res : Γ(X, U) →+* Γ(X, W) := (X.presheaf.map j.op).hom; let chW := ch.restrictBasicOpen f
  let iW : Fin chW.c.n := i
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let : Algebra K Γ(X, W) := ((X.baseRingToStructurePresheaf K).app (op W.1)).hom.toAlgebra
  let eW := logTangentSectionsEquiv K (D := arrangementIdeal 𝒟) W
  let sW := (logTangentSheaf K X (arrangementIdeal 𝒟)).presheaf.map j.op (chartLogTangentElem ch i)
  apply eW.injective; apply Subtype.ext
  let : Algebra (MvPolynomial (Fin chW.c.n) K) Γ(X, W) :=
    (chW.c.coord : MvPolynomial (Fin chW.c.n) K →+* Γ(X, W)).toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin chW.c.n) K) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq' chW.c.coord_comp_C.symm
  have : Algebra.Etale (MvPolynomial (Fin chW.c.n) K) Γ(X, W) := chW.c.etale
  refine Derivation.eq_of_formallyUnramified (S := MvPolynomial (Fin chW.c.n) K) fun p ↦ ?_
  induction p using MvPolynomial.induction_on with
  | C a =>
    change (eW sW : Derivation K Γ(X, W) Γ(X, W)) (chW.c.coord (MvPolynomial.C a)) =
      (eW (chartLogTangentElem chW iW) : Derivation K Γ(X, W) Γ(X, W))
        (chW.c.coord (MvPolynomial.C a))
    rw [chW.c.coord_C]; erw [Derivation.map_algebraMap, Derivation.map_algebraMap]
  | add p q hp hq =>
    change (eW sW : Derivation K Γ(X, W) Γ(X, W)) (chW.c.coord (p + q)) =
      (eW (chartLogTangentElem chW iW) : Derivation K Γ(X, W) Γ(X, W)) (chW.c.coord (p + q))
    rw [map_add, Derivation.map_add, Derivation.map_add]; exact congrArg₂ (· + ·) hp hq
  | mul_X p k hp =>
    have hk : ∀ m : Fin chW.c.n,
        (eW sW : Derivation K Γ(X, W) Γ(X, W)) (chW.c.coord (MvPolynomial.X m)) =
        (eW (chartLogTangentElem chW iW) : Derivation K Γ(X, W) Γ(X, W))
          (chW.c.coord (MvPolynomial.X m)) := fun m ↦ by
      let mU : Fin ch.c.n := m
      have hres_s : Scheme.Modules.Hom.app (logTangentι K X (arrangementIdeal 𝒟)) W.1 sW =
          ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)).presheaf.map j.op
            (Scheme.Modules.Hom.app (logTangentι K X (arrangementIdeal 𝒟)) U.1
              (chartLogTangentElem ch i)) :=
        (hom_app_naturality (logTangentι K X (arrangementIdeal 𝒟)) j _).symm
      have hLHS : (eW sW : Derivation K Γ(X, W) Γ(X, W)) (chW.c.coord (MvPolynomial.X m)) =
          res ((logDerivElem ch.c rfl i : Derivation K Γ(X, U) Γ(X, U))
            (ch.c.coord (MvPolynomial.X mU))) := by
        dsimp only [eW]; rw [logTangentSectionsEquiv_apply, tangentSectionsEquiv_apply]
        have hstep := (congrArg₂ (ihomPairApp (X.relativeDifferentials K) W.1) hres_s
          ((X.universalDerivation K).d_map j.op (ch.c.coord (MvPolynomial.X mU)))).trans
            (ihomPairApp_res (X.relativeDifferentials K) j
              (Scheme.Modules.Hom.app (logTangentι K X (arrangementIdeal 𝒟)) U.1
                (chartLogTangentElem ch i))
              ((X.universalDerivation K).d (ch.c.coord (MvPolynomial.X mU))))
        change ihomPairApp (X.relativeDifferentials K) W.1
          (Scheme.Modules.Hom.app (logTangentι K X (arrangementIdeal 𝒟)) W.1 sW)
          ((X.universalDerivation K).d (res (ch.c.coord (MvPolynomial.X mU)))) = _
        rw [hstep]; congr 1
        have happ := tangentSectionsEquiv_apply K U
          (Scheme.Modules.Hom.app (logTangentι K X (arrangementIdeal 𝒟)) U.1
            (chartLogTangentElem ch i)) (ch.c.coord (MvPolynomial.X mU))
        change _ = ihomPairApp (X.relativeDifferentials K) U.1
          (Scheme.Modules.Hom.app (logTangentι K X (arrangementIdeal 𝒟)) U.1
            (chartLogTangentElem ch i))
          ((X.universalDerivation K).d (ch.c.coord (MvPolynomial.X mU))) at happ
        rw [← happ, ← logTangentSectionsEquiv_apply]; simp [chartLogTangentElem]
      have hRHS : (eW (chartLogTangentElem chW iW) : Derivation K Γ(X, W) Γ(X, W))
            (chW.c.coord (MvPolynomial.X m)) = (logDerivElem chW.c rfl iW :
              Derivation K Γ(X, W) Γ(X, W)) (chW.c.coord (MvPolynomial.X m)) := by
        dsimp only [chartLogTangentElem, eW]; rw [LinearEquiv.apply_symm_apply]
      rw [hLHS, hRHS, coe_logDerivElem, coe_logDerivElem, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, coordDeriv_coord_X ch.c rfl i mU, coordDeriv_coord_X chW.c rfl iW m]
      by_cases hm : mU = i
      · subst hm
        simp only [show m = iW from Fin.ext rfl, ↓reduceIte,
          show (iW : ℕ) = (mU : ℕ) from rfl, show chW.c.r = ch.c.r from rfl, mul_one]
        split_ifs
        · exact congrArg (fun l : Fin ch.c.n ↦ res (ch.c.coord (MvPolynomial.X l))) (Fin.ext rfl)
        · exact map_one res
      · simp [hm, show m ≠ iW from fun h ↦ hm (Fin.ext (congrArg Fin.val h))]
    have hp' : (eW sW : Derivation K Γ(X, W) Γ(X, W)) (chW.c.coord p) =
        (eW (chartLogTangentElem chW iW) : Derivation K Γ(X, W) Γ(X, W)) (chW.c.coord p) := hp
    change (eW sW : Derivation K Γ(X, W) Γ(X, W)) (chW.c.coord (p * MvPolynomial.X k)) =
      (eW (chartLogTangentElem chW iW) : Derivation K Γ(X, W) Γ(X, W))
        (chW.c.coord (p * MvPolynomial.X k))
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp', hk k]

private lemma localResFun_basicOpen {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    {U : X.affineOpens} (ch : SncChart K 𝒟 U) (D : X.IdealSheafData) (f : Γ(X, U))
    (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1)) :
    ((Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)).presheaf.map
        (homOfLE (X.basicOpen_le f)).op (localResFun ch D ω) =
      localResFun (ch.restrictBasicOpen f) D
        ((logCotangentSheaf K X (arrangementIdeal 𝒟)).presheaf.map
          (homOfLE (X.basicOpen_le f)).op ω) := by
  let W := X.affineBasicOpen f; let j : W.1 ⟶ U.1 := homOfLE (X.basicOpen_le f)
  let ωW := (logCotangentSheaf K X (arrangementIdeal 𝒟)).presheaf.map j.op ω
  change ((Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)).presheaf.map
      j.op (localResFun ch D ω) = localResFun (ch.restrictBasicOpen f) D ωW
  by_cases hrange : D ∈ Set.range (fun k : Fin ch.c.r ↦ (ch.idx k).1)
  · obtain ⟨k, hk⟩ := hrange; dsimp only at hk
    rw [localResFun_of_idx ch D k hk, localResFun_of_idx (ch.restrictBasicOpen f) D k hk,
      unitToPushforwardApp_naturality D j]; congr 1
    rw [← localPairApp_res (arrangementIdeal 𝒟) j ω
      (chartLogTangentElem ch (Fin.castLE ch.c.le k))]
    exact congrArg (localPairApp (arrangementIdeal 𝒟) W.1 ωW)
      (chartLogTangentElem_map_basicOpen ch f (Fin.castLE ch.c.le k))
  · rw [localResFun_of_not_range ch D hrange,
      localResFun_of_not_range (ch.restrictBasicOpen f) D hrange]; exact map_zero _

private lemma localResFun_agree_on_inter {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    {D : X.IdealSheafData} (hD : D ∈ 𝒟) {V : X.Opens}
    {U₁ U₂ : X.affineOpens} (i₁ : U₁.1 ⟶ V) (i₂ : U₂.1 ⟶ V)
    (ch₁ : SncChart K 𝒟 U₁) (ch₂ : SncChart K 𝒟 U₂)
    (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), V)) :
    let M : X.Modules := (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)
    let L : X.Modules := logCotangentSheaf K X (arrangementIdeal 𝒟)
    M.presheaf.map (homOfLE inf_le_left : U₁.1 ⊓ U₂.1 ⟶ U₁.1).op
        (localResFun ch₁ D (L.presheaf.map i₁.op ω)) =
      M.presheaf.map (homOfLE inf_le_right : U₁.1 ⊓ U₂.1 ⟶ U₂.1).op
        (localResFun ch₂ D (L.presheaf.map i₂.op ω)) := by
  intro M L
  refine M.isSheaf.section_ext fun x hx ↦ ?_
  obtain ⟨f₁, f₂, heq, hxf₁⟩ := exists_basicOpen_le_affine_inter U₁.2 U₂.2 x hx
  have hW_eq : X.affineBasicOpen f₁ = X.affineBasicOpen f₂ := Subtype.ext heq
  have hW_le : (X.affineBasicOpen f₁).1 ≤ U₁.1 ⊓ U₂.1 :=
    le_inf (X.basicOpen_le f₁) (heq.trans_le (X.basicOpen_le f₂))
  refine ⟨(X.affineBasicOpen f₁).1, hW_le, hxf₁, ?_⟩
  let j₁ : (X.affineBasicOpen f₁).1 ⟶ U₁.1 := homOfLE (X.basicOpen_le f₁)
  have hL : M.presheaf.map (homOfLE hW_le).op
      (M.presheaf.map (homOfLE inf_le_left : U₁.1 ⊓ U₂.1 ⟶ U₁.1).op
        (localResFun ch₁ D (L.presheaf.map i₁.op ω))) =
      localResFun (ch₁.restrictBasicOpen f₁) D (L.presheaf.map (j₁ ≫ i₁).op ω) := by
    rw [← Functor.map_comp_apply, ← op_comp]
    have h1 := localResFun_basicOpen ch₁ D f₁ (L.presheaf.map i₁.op ω)
    rw [← Functor.map_comp_apply, ← op_comp] at h1
    exact h1
  have hR_raw : ∀ (W : X.affineOpens) (hW : W = X.affineBasicOpen f₂) (hWle : W.1 ≤ U₁.1 ⊓ U₂.1),
      M.presheaf.map (homOfLE hWle).op
        (M.presheaf.map (homOfLE inf_le_right : U₁.1 ⊓ U₂.1 ⟶ U₂.1).op
          (localResFun ch₂ D (L.presheaf.map i₂.op ω))) =
      localResFun (hW ▸ ch₂.restrictBasicOpen f₂) D
        (L.presheaf.map (homOfLE (hWle.trans inf_le_right) ≫ i₂).op ω) := by
    rintro W rfl hWle
    rw [← Functor.map_comp_apply, ← op_comp]
    have h2 := localResFun_basicOpen ch₂ D f₂ (L.presheaf.map i₂.op ω)
    rw [← Functor.map_comp_apply, ← op_comp] at h2
    exact h2
  rw [hL, hR_raw (X.affineBasicOpen f₁) hW_eq hW_le]
  have hji : (j₁ ≫ i₁ : (X.affineBasicOpen f₁).1 ⟶ V) = homOfLE (hW_le.trans inf_le_right) ≫ i₂ :=
    Subsingleton.elim _ _
  rw [hji]
  exact localResFun_eq_of_charts (ch₁.restrictBasicOpen f₁)
    (hW_eq ▸ ch₂.restrictBasicOpen f₂) hD _

private lemma chartCoverExists {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟) (V : X.Opens) :
    ∃ (U : V → X.affineOpens) (_hUV : ∀ x : V, (U x).1 ≤ V) (_ : ∀ x : V, x.1 ∈ (U x).1),
      Nonempty (∀ x : V, SncChart K 𝒟 (U x)) := by
  have hcov : ∀ x : V, ∃ (U : X.affineOpens) (_ : U.1 ≤ V) (_ : x.1 ∈ U.1),
      Nonempty (SncChart K 𝒟 U) := fun x ↦ by
    obtain ⟨U, hUV, hxU, c, idx, hcoord, hnot⟩ := h𝒟.exists_chart_le V x.2
    exact ⟨U, hUV, hxU, ⟨⟨c, idx, hcoord, hnot⟩⟩⟩
  exact ⟨fun x ↦ (hcov x).choose, fun x ↦ (hcov x).choose_spec.choose,
    fun x ↦ (hcov x).choose_spec.choose_spec.choose,
    ⟨fun x ↦ (hcov x).choose_spec.choose_spec.choose_spec.some⟩⟩

private noncomputable def gluedResidueSection {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    {D : X.IdealSheafData} (hD : D ∈ 𝒟) (V : X.Opens)
    (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), V)) :
    Γ((Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules), V) := by
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
  let M : X.Modules := (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)
  let MS : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.presheaf, M.isSheaf⟩
  let hcov := chartCoverExists h𝒟 V
  let U := hcov.choose; let hUV := hcov.choose_spec.choose
  let hxU := hcov.choose_spec.choose_spec.choose
  let ch := hcov.choose_spec.choose_spec.choose_spec.some
  let O : V → X.Opens := fun x ↦ (U x).1
  have hle : V ≤ iSup O := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  let sf : ∀ x : V, Γ(M, O x) := fun x ↦ localResFun (ch x) D
    ((logCotangentSheaf K X (arrangementIdeal 𝒟)).presheaf.map (homOfLE (hUV x)).op ω)
  have hcpt : TopCat.Presheaf.IsCompatible M.presheaf O sf := fun x₁ x₂ ↦
    localResFun_agree_on_inter hD (homOfLE (hUV x₁)) (homOfLE (hUV x₂)) (ch x₁) (ch x₂) ω
  exact (MS.existsUnique_gluing' O V (fun x ↦ homOfLE (hUV x)) hle sf hcpt).choose

private lemma gluedResidueSection_res_chart {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    {D : X.IdealSheafData} (hD : D ∈ 𝒟) (V : X.Opens) (U : X.affineOpens) (i : U.1 ⟶ V)
    (ch : SncChart K 𝒟 U) (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), V)) :
    have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
    ((Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)).presheaf.map i.op
        (gluedResidueSection h𝒟 hD V ω) =
      localResFun ch D ((logCotangentSheaf K X (arrangementIdeal 𝒟)).presheaf.map i.op ω) := by
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
  let M : X.Modules := (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)
  let MS : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.presheaf, M.isSheaf⟩
  let hcov := chartCoverExists h𝒟 V
  let U' := hcov.choose; let hUV := hcov.choose_spec.choose
  let hxU := hcov.choose_spec.choose_spec.choose
  let ch' := hcov.choose_spec.choose_spec.choose_spec.some
  let O : V → X.Opens := fun x ↦ (U' x).1
  have hle : V ≤ iSup O := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  let sf : ∀ x : V, Γ(M, O x) := fun x ↦ localResFun (ch' x) D
    ((logCotangentSheaf K X (arrangementIdeal 𝒟)).presheaf.map (homOfLE (hUV x)).op ω)
  have hcpt : TopCat.Presheaf.IsCompatible M.presheaf O sf := fun x₁ x₂ ↦
    localResFun_agree_on_inter hD (homOfLE (hUV x₁)) (homOfLE (hUV x₂)) (ch' x₁) (ch' x₂) ω
  have hspec :=
    (MS.existsUnique_gluing' O V (fun x ↦ homOfLE (hUV x)) hle sf hcpt).choose_spec.1
  refine M.isSheaf.section_ext fun x hxU_x ↦ ?_
  let xv : V := ⟨x, i.le hxU_x⟩
  refine ⟨U.1 ⊓ (U' xv).1, inf_le_left, ⟨hxU_x, hxU xv⟩, ?_⟩
  have h1 : M.presheaf.map (homOfLE inf_le_left : U.1 ⊓ (U' xv).1 ⟶ U.1).op
      (M.presheaf.map i.op (gluedResidueSection h𝒟 hD V ω)) =
      M.presheaf.map (homOfLE inf_le_right : U.1 ⊓ (U' xv).1 ⟶ (U' xv).1).op (sf xv) := by
    dsimp only [gluedResidueSection]
    rw [← hspec xv, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    rw [show (homOfLE inf_le_left ≫ i : U.1 ⊓ (U' xv).1 ⟶ V) =
      homOfLE inf_le_right ≫ homOfLE (hUV xv) from Subsingleton.elim _ _]
  rw [h1]
  exact (localResFun_agree_on_inter hD i (homOfLE (hUV xv)) ch (ch' xv) ω).symm

private lemma gluedResidueSection_add {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    {D : X.IdealSheafData} (hD : D ∈ 𝒟) (V : X.Opens)
    (ω₁ ω₂ : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), V)) :
    gluedResidueSection h𝒟 hD V (ω₁ + ω₂) =
      gluedResidueSection h𝒟 hD V ω₁ + gluedResidueSection h𝒟 hD V ω₂ := by
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
  refine ((Scheme.Modules.pushforward D.subschemeι).obj
    (𝟙_ D.subscheme.Modules)).isSheaf.section_ext fun x hxV ↦ ?_
  obtain ⟨U, hUV, hxU, c, idx, hcoord, hnot⟩ := h𝒟.exists_chart_le V hxV
  refine ⟨U.1, hUV, hxU, ?_⟩
  rw [map_add, gluedResidueSection_res_chart h𝒟 hD V U (homOfLE hUV) ⟨c, idx, hcoord, hnot⟩,
    gluedResidueSection_res_chart h𝒟 hD V U (homOfLE hUV) ⟨c, idx, hcoord, hnot⟩,
    gluedResidueSection_res_chart h𝒟 hD V U (homOfLE hUV) ⟨c, idx, hcoord, hnot⟩,
    map_add, localResFun_add]

private lemma gluedResidueSection_smul {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    {D : X.IdealSheafData} (hD : D ∈ 𝒟) (V : X.Opens)
    (r : Γ(X, V)) (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), V)) :
    gluedResidueSection h𝒟 hD V (r • ω) = r • gluedResidueSection h𝒟 hD V ω := by
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
  let M : X.Modules := (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)
  refine M.isSheaf.section_ext fun x hxV ↦ ?_
  obtain ⟨U, hUV, hxU, c, idx, hcoord, hnot⟩ := h𝒟.exists_chart_le V hxV
  refine ⟨U.1, hUV, hxU, ?_⟩
  rw [Scheme.Modules.map_smul M (homOfLE hUV) r,
    gluedResidueSection_res_chart h𝒟 hD V U (homOfLE hUV) ⟨c, idx, hcoord, hnot⟩,
    gluedResidueSection_res_chart h𝒟 hD V U (homOfLE hUV) ⟨c, idx, hcoord, hnot⟩,
    Scheme.Modules.map_smul (logCotangentSheaf K X (arrangementIdeal 𝒟)) (homOfLE hUV) r,
    localResFun_smul]

private lemma gluedResidueSection_naturality {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    {D : X.IdealSheafData} (hD : D ∈ 𝒟) {V W : X.Opens} (j : W ⟶ V)
    (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), V)) :
    ((Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)).presheaf.map j.op
        (gluedResidueSection h𝒟 hD V ω) = gluedResidueSection h𝒟 hD W
      ((logCotangentSheaf K X (arrangementIdeal 𝒟)).presheaf.map j.op ω) := by
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
  refine ((Scheme.Modules.pushforward D.subschemeι).obj
    (𝟙_ D.subscheme.Modules)).isSheaf.section_ext fun x hxW ↦ ?_
  obtain ⟨U, hUW, hxU, c, idx, hcoord, hnot⟩ := h𝒟.exists_chart_le W hxW
  refine ⟨U.1, hUW, hxU, ?_⟩
  rw [← Functor.map_comp_apply, ← op_comp,
    gluedResidueSection_res_chart h𝒟 hD V U (homOfLE hUW ≫ j) ⟨c, idx, hcoord, hnot⟩,
    gluedResidueSection_res_chart h𝒟 hD W U (homOfLE hUW) ⟨c, idx, hcoord, hnot⟩,
    ← Functor.map_comp_apply, ← op_comp]

private noncomputable def poincareResidueComponentHom {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    {D : X.IdealSheafData} (hD : D ∈ 𝒟) (U : X.Opensᵒᵖ) :
    (logCotangentSheaf K X (arrangementIdeal 𝒟)).val.obj U ⟶
      ((Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)).val.obj U :=
  let L : X.Modules := logCotangentSheaf K X (arrangementIdeal 𝒟)
  let M : X.Modules := (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)
  @ModuleCat.ofHom (X.ringCatSheaf.obj.obj U) _ (L.val.obj U) (M.val.obj U) _ _ _ _
    { toFun := gluedResidueSection h𝒟 hD U.unop
      map_add' := gluedResidueSection_add h𝒟 hD U.unop
      map_smul' := gluedResidueSection_smul h𝒟 hD U.unop }

/-- The Poincaré residue morphism `Ω¹_X(log 𝒟) ⟶ ι_{D,*} 𝒪_D` along a component `D ∈ 𝒟` of a
simple normal crossings arrangement `𝒟` on a `K`-scheme `X`. -/
noncomputable def poincareResidueComponent (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    {D : X.IdealSheafData} (hD : D ∈ 𝒟) :
    logCotangentSheaf K X (arrangementIdeal 𝒟) ⟶
      (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules) :=
  SheafOfModules.Hom.mk
    { app := poincareResidueComponentHom h𝒟 hD
      naturality := fun {U V} i ↦ by
        ext ω; exact (gluedResidueSection_naturality h𝒟 hD i.unop ω).symm }

private lemma poincareResidueComponent_app_chart {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    {D : X.IdealSheafData} (hD : D ∈ 𝒟) (U : X.affineOpens) (ch : SncChart K 𝒟 U)
    (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1)) :
    have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
    Scheme.Modules.Hom.app (poincareResidueComponent K h𝒟 hD) U.1 ω = localResFun ch D ω := by
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
  let M : X.Modules := (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)
  let L : X.Modules := logCotangentSheaf K X (arrangementIdeal 𝒟)
  have h1 := gluedResidueSection_res_chart h𝒟 hD U.1 U (𝟙 U.1) ch ω
  rw [show M.presheaf.map (𝟙 U.1).op (gluedResidueSection h𝒟 hD U.1 ω) =
      gluedResidueSection h𝒟 hD U.1 ω by rw [op_id, M.presheaf.map_id]; rfl,
    show L.presheaf.map (𝟙 U.1).op ω = ω by rw [op_id, L.presheaf.map_id]; rfl] at h1
  exact h1

end PoincareResidueComponent

/-! ### 4. Generalized Poincaré Residue Map and Short Exact Sequence -/

section PoincareResidueSequence

/-- The generalized Poincaré residue morphism
`Ω¹_X(log 𝒟) ⟶ ⨁_{D ∈ 𝒟 \ 𝒟'} ι_{D,*} 𝒪_D` for a sub-arrangement `𝒟' ⊆ 𝒟` of an SNC
arrangement `𝒟` over `K`. -/
noncomputable def poincareResidueMap (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} [DecidableEq X.IdealSheafData]
    (_hsub : 𝒟' ⊆ 𝒟) (h𝒟 : IsSncArrangement K 𝒟)
    [HasBiproductsOfShape ↥(𝒟 \ 𝒟') X.Modules] :
    logCotangentSheaf K X (arrangementIdeal 𝒟) ⟶
      ⨁ fun D : ↥(𝒟 \ 𝒟') ↦
        (Scheme.Modules.pushforward D.1.subschemeι).obj (𝟙_ D.1.subscheme.Modules) :=
  biproduct.lift fun D ↦ poincareResidueComponent K h𝒟 (Finset.mem_sdiff.mp D.2).1

/-- Composing `poincareResidueMap` with the `D`-th biproduct projection recovers
`poincareResidueComponent` along `D`. -/
@[reassoc (attr := simp)]
theorem poincareResidueMap_comp_π (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} [DecidableEq X.IdealSheafData]
    (hsub : 𝒟' ⊆ 𝒟) (h𝒟 : IsSncArrangement K 𝒟)
    [HasBiproductsOfShape ↥(𝒟 \ 𝒟') X.Modules] (D : ↥(𝒟 \ 𝒟')) :
    poincareResidueMap K hsub h𝒟 ≫ biproduct.π (fun D : ↥(𝒟 \ 𝒟') ↦
        (Scheme.Modules.pushforward D.1.subschemeι).obj (𝟙_ D.1.subscheme.Modules)) D =
      poincareResidueComponent K h𝒟 (Finset.mem_sdiff.mp D.2).1 := by
  exact biproduct.lift_π _ D

private lemma coordDeriv_eq_of_aligned' {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {σ : K →+* R} {I I' : Ideal R} (c : AlgebraicChart K σ I) (c' : AlgebraicChart K σ I')
    (hσ : algebraMap K R = σ) (hn : c'.n = c.n)
    (hcoord : ∀ i : Fin c'.n,
      c'.coord (MvPolynomial.X i) = c.coord (MvPolynomial.X (Fin.cast hn i)))
    (j : Fin c.n) :
    coordDeriv c' hσ (Fin.cast hn.symm j) = coordDeriv c hσ j := by
  let : Algebra (MvPolynomial (Fin c.n) K) R := c.coord.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin c.n) K) R :=
    IsScalarTower.of_algebraMap_eq' (hσ.trans c.coord_comp_C.symm)
  have : Algebra.Etale (MvPolynomial (Fin c.n) K) R := c.etale
  refine Derivation.eq_of_formallyUnramified (S := MvPolynomial (Fin c.n) K) fun p ↦ ?_
  change coordDeriv c' hσ (Fin.cast hn.symm j) (c.coord p) = coordDeriv c hσ j (c.coord p)
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hc : c.coord (MvPolynomial.C a) = algebraMap K R a := by rw [c.coord_C, hσ]
    rw [hc, Derivation.map_algebraMap, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp]
    congr 1
    let m' : Fin c'.n := Fin.cast hn.symm m
    have hm' : c.coord (MvPolynomial.X m) = c'.coord (MvPolynomial.X m') := by
      rw [hcoord m']; simp [m']
    conv_lhs => rw [hm', coordDeriv_coord_X]
    conv_rhs => rw [coordDeriv_coord_X]
    have heq : (m' = Fin.cast hn.symm j) ↔ (m = j) := by
      constructor
      · intro h; exact Fin.ext (by simpa [m'] using congrArg Fin.val h)
      · rintro rfl; rfl
    simp [heq]

private lemma logTangentSubInclusion_app_chartLogTangentElem {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    (h𝒟 : IsSncArrangement K 𝒟) {U : X.affineOpens}
    (ch : SncChart K 𝒟 U) (ch' : SncChart K 𝒟' U)
    (hn : ch'.c.n = ch.c.n) (hr : ch'.c.r ≤ ch.c.r)
    (hc_eq : ∀ i : Fin ch'.c.n,
      ch'.c.coord (MvPolynomial.X i) = ch.c.coord (MvPolynomial.X (Fin.cast hn i)))
    (i : Fin ch.c.n) :
    have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
    Scheme.Modules.Hom.app (logTangentSubInclusion K hsub h𝒟) U.1 (chartLogTangentElem ch i) =
      (if ch'.c.r ≤ (i : ℕ) ∧ (i : ℕ) < ch.c.r then ch.c.coord (MvPolynomial.X i) else 1) •
        chartLogTangentElem ch' (Fin.cast hn.symm i) := by
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  apply (logTangentSectionsEquiv K (D := arrangementIdeal 𝒟') U).injective
  apply Subtype.ext
  rw [logTangentSectionsEquiv_apply]
  have hcomp : Scheme.Modules.Hom.app (logTangentι K X (arrangementIdeal 𝒟')) U.1
      (Scheme.Modules.Hom.app (logTangentSubInclusion K hsub h𝒟) U.1 (chartLogTangentElem ch i)) =
      Scheme.Modules.Hom.app (logTangentι K X (arrangementIdeal 𝒟)) U.1
        (chartLogTangentElem ch i) := by
    rw [← hom_app_comp, logTangentSubInclusion_comp_ι]
  rw [hcomp, ← logTangentSectionsEquiv_apply]
  dsimp only [chartLogTangentElem]
  rw [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply]
  change (logDerivElem ch.c rfl i : Derivation K Γ(X, U) Γ(X, U)) =
    (if ch'.c.r ≤ (i : ℕ) ∧ (i : ℕ) < ch.c.r then ch.c.coord (MvPolynomial.X i) else 1) •
      (logDerivElem ch'.c rfl (Fin.cast hn.symm i) : Derivation K Γ(X, U) Γ(X, U))
  rw [coe_logDerivElem, coe_logDerivElem, coordDeriv_eq_of_aligned' ch.c ch'.c rfl hn hc_eq i]
  have hi_val : (Fin.cast hn.symm i : ℕ) = (i : ℕ) := rfl
  rw [hi_val]
  by_cases hi' : (i : ℕ) < ch'.c.r
  · have hi : (i : ℕ) < ch.c.r := lt_of_lt_of_le hi' hr
    have hx : ch'.c.coord (MvPolynomial.X (Fin.cast hn.symm i)) =
      ch.c.coord (MvPolynomial.X i) := by
      rw [hc_eq (Fin.cast hn.symm i)]; simp
    simp [hi, hi', hx]
  · have hge : ch'.c.r ≤ (i : ℕ) := Nat.le_of_not_lt hi'
    by_cases hi : (i : ℕ) < ch.c.r
    · simp [hi, hi', hge]
    · simp [hi, hi']

/-- The composite `Ω¹_X(log 𝒟') ⟶ Ω¹_X(log 𝒟) ⟶ ⨁_{D ∈ 𝒟 \ 𝒟'} ι_{D,*} 𝒪_D` vanishes. -/
theorem logCotangentSubInclusion_comp_poincareResidueMap (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} [DecidableEq X.IdealSheafData]
    (hsub : 𝒟' ⊆ 𝒟) (h𝒟 : IsSncArrangement K 𝒟)
    [HasBiproductsOfShape ↥(𝒟 \ 𝒟') X.Modules] :
    logCotangentSubInclusion K hsub h𝒟 ≫ poincareResidueMap K hsub h𝒟 = 0 := by
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
  refine biproduct.hom_ext _ _ fun D ↦ ?_
  rw [Category.assoc, poincareResidueMap_comp_π, zero_comp]
  have hD : D.1 ∈ 𝒟 := (Finset.mem_sdiff.mp D.2).1
  have hDn' : D.1 ∉ 𝒟' := (Finset.mem_sdiff.mp D.2).2
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ConcreteCategory.hom_ext _ _ fun α ↦ ?_
  let M : X.Modules := (Scheme.Modules.pushforward D.1.subschemeι).obj (𝟙_ D.1.subscheme.Modules)
  refine M.isSheaf.section_ext fun x hxV ↦ ?_
  obtain ⟨U, hUV, hxU, c, c', idx, idx', hn, hr, hc_eq, hcoord, hnot, hcoord', hnot', _, hmem⟩ :=
    h𝒟.exists_alignedCharts hsub V hxV
  let ch : SncChart K 𝒟 U := ⟨c, idx, hcoord, hnot⟩
  let ch' : SncChart K 𝒟' U := ⟨c', idx', hcoord', hnot'⟩
  let i : U.1 ⟶ V := homOfLE hUV
  refine ⟨U.1, hUV, hxU, ?_⟩
  have hres0 : M.presheaf.map i.op (Scheme.Modules.Hom.app
      (0 : logCotangentSheaf K X (arrangementIdeal 𝒟') ⟶ M) V α) = 0 := map_zero _
  rw [hres0, hom_app_naturality (logCotangentSubInclusion K hsub h𝒟 ≫
      poincareResidueComponent K h𝒟 hD) i α, hom_app_comp]
  let αU : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟'), U.1) :=
    (logCotangentSheaf K X (arrangementIdeal 𝒟')).presheaf.map i.op α
  rw [poincareResidueComponent_app_chart h𝒟 hD U ch]
  by_cases hrange : D.1 ∈ Set.range (fun k : Fin ch.c.r ↦ (ch.idx k).1)
  · obtain ⟨k, hk⟩ := hrange
    dsimp only at hk
    rw [localResFun_of_idx ch D.1 k hk]
    have hnotlt : ¬ (k : ℕ) < ch'.c.r := fun hlt ↦ hDn' (hk ▸ (hmem k).mpr hlt)
    have hge : ch'.c.r ≤ (k : ℕ) := Nat.le_of_not_lt hnotlt
    rw [localPairApp_subInclusion hsub h𝒟 U.1 αU
      (chartLogTangentElem ch (Fin.castLE ch.c.le k)),
      logTangentSubInclusion_app_chartLogTangentElem hsub h𝒟 ch ch' hn hr hc_eq
        (Fin.castLE ch.c.le k)]
    have hk_val : (Fin.castLE ch.c.le k : ℕ) = (k : ℕ) := rfl
    simp only [hk_val, hge, k.2, and_self, ↓reduceIte, localPairApp_smul_right]
    refine (unitToPushforwardApp_eq_zero_iff D.1).mpr ?_
    rw [D.1.sections_eq_ideal U, ← hk, ch.hcoord k, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · exact localResFun_of_not_range ch D.1 hrange _

private lemma hom_app_sum {X : Scheme.{u}} {M N : X.Modules} {ι : Type*} (s : Finset ι)
    (f : ι → (M ⟶ N)) (U : X.Opens) (x : Γ(M, U)) :
    Scheme.Modules.Hom.app (∑ i ∈ s, f i) U x = ∑ i ∈ s, Scheme.Modules.Hom.app (f i) U x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private noncomputable def biproductSectionsEquiv {X : Scheme.{u}} {ι : Type u} [Fintype ι]
    [DecidableEq ι] (M : ι → X.Modules) [HasBiproductsOfShape ι X.Modules] (U : X.Opens) :
    Γ(⨁ M, U) ≃ₗ[Γ(X, U)] (∀ i : ι, Γ(M i, U)) where
  toFun q i := Scheme.Modules.Hom.app (biproduct.π M i) U q
  invFun y := ∑ i : ι, Scheme.Modules.Hom.app (biproduct.ι M i) U (y i)
  left_inv q := by
    have hsum : ∑ i : ι, Scheme.Modules.Hom.app (biproduct.ι M i) U
        (Scheme.Modules.Hom.app (biproduct.π M i) U q) =
        Scheme.Modules.Hom.app (∑ i : ι, biproduct.π M i ≫ biproduct.ι M i) U q := by
      rw [hom_app_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hom_app_comp _ _ U q).symm
    dsimp only; rw [hsum, biproduct.total]; rfl
  right_inv y := by
    ext j; dsimp only; rw [map_sum]
    have hterm : ∀ i : ι, Scheme.Modules.Hom.app (biproduct.π M j) U
        (Scheme.Modules.Hom.app (biproduct.ι M i) U (y i)) =
        if h : i = j then h ▸ y i else 0 := fun i ↦ by
      rw [← hom_app_comp, biproduct.ι_π]; split_ifs with h
      · subst h; rw [eqToHom_refl]; rfl
      · rfl
    simp_rw [hterm]; simp
  map_add' q₁ q₂ := by ext i; exact map_add _ q₁ q₂
  map_smul' r q := by ext i; exact Scheme.Modules.Hom.app_smul (biproduct.π M i) r q

private noncomputable def logCotangentChartEquiv {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    {U : X.affineOpens} (ch : SncChart K 𝒟 U) :
    Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1) ≃ₗ[Γ(X, U)] (Fin ch.c.n → Γ(X, U)) :=
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over; let R := Γ(X, U)
  let : Algebra K R := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let _ : IsIso (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor U.1)
      (logTangentSheaf K X (arrangementIdeal 𝒟))).app (𝟙_ X.Modules))) :=
    (FiniteLocallyFreeSheaf.logTangent_obj K h𝒟.isNormalCrossings) ▸
      isIso_ihomComparison_sectionsFunctor_unit
        (FiniteLocallyFreeSheaf.logTangent K h𝒟.isNormalCrossings) U.2
  let eDef := Scheme.Modules.sectionsLinearEquiv
    (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟))) U.1
  let eIso := (asIso (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor U.1)
      (logTangentSheaf K X (arrangementIdeal 𝒟))).app (𝟙_ X.Modules)))).toLinearEquiv
  let eHom : ((ihom ((Scheme.Modules.sectionsFunctor U.1).obj
        (logTangentSheaf K X (arrangementIdeal 𝒟)))).obj
        ((Scheme.Modules.sectionsFunctor U.1).obj (𝟙_ X.Modules))) ≃ₗ[R]
      (Γ(logTangentSheaf K X (arrangementIdeal 𝒟), U.1) →ₗ[R] R) :=
    { toFun := fun f ↦ f.hom, invFun := fun f ↦ ModuleCat.ofHom f, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let bT := (logDerivationBasis ch.c rfl).map (logTangentSectionsEquiv K U).symm
  ((eDef.trans eIso).trans eHom).trans (bT.constr R).symm

private lemma logCotangentChartEquiv_apply {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    {U : X.affineOpens} (ch : SncChart K 𝒟 U)
    (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1)) (i : Fin ch.c.n) :
    have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
    logCotangentChartEquiv h𝒟 ch ω i =
      localPairApp (arrangementIdeal 𝒟) U.1 ω (chartLogTangentElem ch i) := by
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over; let R := Γ(X, U)
  let : Algebra K R := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let bT : Module.Basis (Fin ch.c.n) R Γ(logTangentSheaf K X (arrangementIdeal 𝒟), U.1) :=
    (logDerivationBasis ch.c rfl).map (logTangentSectionsEquiv K U).symm
  let φ : Γ(logTangentSheaf K X (arrangementIdeal 𝒟), U.1) →ₗ[R] R :=
    (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor U.1)
      (logTangentSheaf K X (arrangementIdeal 𝒟))).app (𝟙_ X.Modules)).hom
        (Scheme.Modules.Hom.app
          (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟))).hom U.1 ω)).hom
  have h1 : (bT.constr R) ((bT.constr R).symm φ) (bT i) = φ (bT i) :=
    congrArg (fun f : Γ(logTangentSheaf K X (arrangementIdeal 𝒟), U.1) →ₗ[R] R ↦ f (bT i))
      ((bT.constr R).apply_symm_apply φ)
  rw [Module.Basis.constr_basis, show bT i = chartLogTangentElem ch i by
    dsimp only [bT, chartLogTangentElem]
    rw [Module.Basis.map_apply, logDerivationBasis_apply]] at h1
  have hL : logCotangentChartEquiv h𝒟 ch ω i = (bT.constr R).symm φ i := by
    refine congrArg (fun ψ ↦ (bT.constr R).symm ψ i) ?_
    have h0 := Scheme.Modules.sectionsLinearEquiv_apply
      (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟))) U.1 ω
    change (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor U.1)
      (logTangentSheaf K X (arrangementIdeal 𝒟))).app (𝟙_ X.Modules)).hom
        (Scheme.Modules.sectionsLinearEquiv
          (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟))) U.1 ω)).hom = φ
    rw [h0]
  exact hL.trans h1

/-- Deligne's generalized Poincaré residue sequence
`0 ⟶ Ω¹_X(log 𝒟') ⟶ Ω¹_X(log 𝒟) ⟶ ⨁_{D ∈ 𝒟 \ 𝒟'} ι_{D,*} 𝒪_D ⟶ 0`
is short exact for every sub-arrangement `𝒟' ⊆ 𝒟` of an SNC arrangement `𝒟` over `K`. -/
theorem shortExact_poincareResidueMap (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} [DecidableEq X.IdealSheafData]
    (hsub : 𝒟' ⊆ 𝒟) (h𝒟 : IsSncArrangement K 𝒟)
    [HasBiproductsOfShape ↥(𝒟 \ 𝒟') X.Modules] :
    (ShortComplex.mk (logCotangentSubInclusion K hsub h𝒟) (poincareResidueMap K hsub h𝒟)
      (logCotangentSubInclusion_comp_poincareResidueMap K hsub h𝒟)).ShortExact := by
  classical
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
  have h𝒟' : IsSncArrangement K 𝒟' := h𝒟.subset hsub
  let M : ↥(𝒟 \ 𝒟') → X.Modules := fun D ↦
    (Scheme.Modules.pushforward D.1.subschemeι).obj (𝟙_ D.1.subscheme.Modules)
  have : (logCotangentSheaf K X (arrangementIdeal 𝒟')).IsQuasicoherent :=
    isQuasicoherent_logCotangentSheaf K h𝒟'.isNormalCrossings
  have : (logCotangentSheaf K X (arrangementIdeal 𝒟)).IsQuasicoherent :=
    isQuasicoherent_logCotangentSheaf K h𝒟.isNormalCrossings
  have : (⨁ M).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit
      (K := Discrete.functor M)
      (fun ⟨D⟩ ↦ Scheme.Modules.isQuasicoherent_pushforward _ D.1.subschemeι)
      (biproduct.isColimit M)
  refine shortExact_of_forall_sectionsFunctor fun x ↦ ?_
  obtain ⟨U, _, hxU, c, c', idx, idx', hn, hr, hc_eq, hcoord, hnot, hcoord', hnot', _, hmem⟩ :=
    h𝒟.exists_alignedCharts hsub ⊤ (Opens.mem_top x)
  refine ⟨U.1, hxU, U.2, ?_⟩
  let ch : SncChart K 𝒟 U := ⟨c, idx, hcoord, hnot⟩
  let ch' : SncChart K 𝒟' U := ⟨c', idx', hcoord', hnot'⟩
  let eΩ := logCotangentChartEquiv h𝒟 ch
  let eΩ' := logCotangentChartEquiv h𝒟' ch'
  let eQ := biproductSectionsEquiv M U.1
  let w : Fin ch.c.n → Γ(X, U) := fun i ↦
    if ch'.c.r ≤ (i : ℕ) ∧ (i : ℕ) < ch.c.r then ch.c.coord (MvPolynomial.X i) else 1
  have hf_coord : ∀ (α : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟'), U.1)) (i : Fin ch.c.n),
      eΩ (Scheme.Modules.Hom.app (logCotangentSubInclusion K hsub h𝒟) U.1 α) i =
        w i * eΩ' α (Fin.cast hn.symm i) := fun α i ↦ by
    rw [logCotangentChartEquiv_apply, logCotangentChartEquiv_apply,
      localPairApp_subInclusion hsub h𝒟 U.1 α (chartLogTangentElem ch i),
      logTangentSubInclusion_app_chartLogTangentElem hsub h𝒟 ch ch' hn hr hc_eq i,
      localPairApp_smul_right]
  have hg_coord : ∀ (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1)) (D : ↥(𝒟 \ 𝒟')),
      eQ (Scheme.Modules.Hom.app (poincareResidueMap K hsub h𝒟) U.1 ω) D =
        localResFun ch D.1 ω := fun ω D ↦ by
    change Scheme.Modules.Hom.app (biproduct.π M D) U.1
      (Scheme.Modules.Hom.app (poincareResidueMap K hsub h𝒟) U.1 ω) = _
    rw [← hom_app_comp, poincareResidueMap_comp_π]
    exact poincareResidueComponent_app_chart h𝒟 (Finset.mem_sdiff.mp D.2).1 U ch ω
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro ω hω
    let ω' : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1) := ω
    have hω' : Scheme.Modules.Hom.app (poincareResidueMap K hsub h𝒟) U.1 ω' = 0 := hω
    have hdiv : ∀ i : Fin ch.c.n, ∃ b : Γ(X, U), eΩ ω' i = w i * b := fun i ↦ by
      dsimp only [w]
      split_ifs with hi
      · let k : Fin ch.c.r := ⟨i.1, hi.2⟩
        have hki : Fin.castLE ch.c.le k = i := Fin.ext rfl
        have hD_sdiff : (ch.idx k).1 ∈ 𝒟 \ 𝒟' :=
          Finset.mem_sdiff.mpr ⟨(ch.idx k).2, fun h' ↦ not_lt_of_ge hi.1 ((hmem k).mp h')⟩
        let Dk : ↥(𝒟 \ 𝒟') := ⟨(ch.idx k).1, hD_sdiff⟩
        have h0 : localResFun ch Dk.1 ω' = 0 := by
          rw [← hg_coord ω' Dk, hω', map_zero]; rfl
        rw [localResFun_of_idx ch Dk.1 k rfl ω', hki,
          ← logCotangentChartEquiv_apply h𝒟 ch ω' i] at h0
        have hmem_sec : eΩ ω' i ∈ Dk.1.sections U.1 :=
          (unitToPushforwardApp_eq_zero_iff Dk.1).mp h0
        rw [Dk.1.sections_eq_ideal U, ch.hcoord k, hki, Ideal.mem_span_singleton] at hmem_sec
        exact hmem_sec
      · exact ⟨eΩ ω' i, (one_mul _).symm⟩
    choose b hb using hdiv
    refine ⟨eΩ'.symm (fun i' : Fin ch'.c.n ↦ b (Fin.cast hn i')), ?_⟩
    apply eΩ.injective
    ext i
    change eΩ (Scheme.Modules.Hom.app (logCotangentSubInclusion K hsub h𝒟) U.1
        (eΩ'.symm (fun i' : Fin ch'.c.n ↦ b (Fin.cast hn i')))) i = eΩ ω' i
    rw [hf_coord, LinearEquiv.apply_symm_apply]
    have hci : Fin.cast hn (Fin.cast hn.symm i) = i := Fin.ext rfl
    rw [hci]
    exact (hb i).symm
  · rw [ModuleCat.mono_iff_injective]
    intro α₁ α₂ hα
    let α₁' : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟'), U.1) := α₁
    let α₂' : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟'), U.1) := α₂
    have hα' : Scheme.Modules.Hom.app (logCotangentSubInclusion K hsub h𝒟) U.1 α₁' =
        Scheme.Modules.Hom.app (logCotangentSubInclusion K hsub h𝒟) U.1 α₂' := hα
    apply eΩ'.injective
    ext i'
    let i : Fin ch.c.n := Fin.cast hn i'
    have h0 : w i * (eΩ' α₁' i' - eΩ' α₂' i') = 0 := by
      have hi : eΩ (Scheme.Modules.Hom.app (logCotangentSubInclusion K hsub h𝒟) U.1 α₁') i =
          eΩ (Scheme.Modules.Hom.app (logCotangentSubInclusion K hsub h𝒟) U.1 α₂') i :=
        congrArg (fun ω ↦ eΩ ω i) hα'
      rw [hf_coord, hf_coord] at hi
      have hi' : Fin.cast hn.symm i = i' := Fin.ext rfl
      rw [hi'] at hi
      linear_combination hi
    dsimp only [w] at h0
    split_ifs at h0 with hi
    · let k : Fin ch.c.r := ⟨i.1, hi.2⟩
      have hki : Fin.castLE ch.c.le k = i := Fin.ext rfl
      rw [← hki] at h0
      exact sub_eq_zero.mp (coord_X_mul_eq_zero_imp ch.c k h0)
    · exact sub_eq_zero.mp (by simpa using h0)
  · rw [ModuleCat.epi_iff_surjective]
    intro q
    let q' : Γ(⨁ M, U.1) := q
    let y : ∀ D : ↥(𝒟 \ 𝒟'), Γ(M D, U.1) := eQ q'
    have hlift : ∀ i : Fin ch.c.n, ∃ a : Γ(X, U),
        ∀ (h : ch'.c.r ≤ (i : ℕ) ∧ (i : ℕ) < ch.c.r),
          unitToPushforwardApp (ch.idx ⟨i.1, h.2⟩).1 U.1 a =
            y ⟨(ch.idx ⟨i.1, h.2⟩).1,
              Finset.mem_sdiff.mpr ⟨(ch.idx ⟨i.1, h.2⟩).2,
                fun h' ↦ not_lt_of_ge h.1 ((hmem ⟨i.1, h.2⟩).mp h')⟩⟩ := fun i ↦ by
      by_cases hi : ch'.c.r ≤ (i : ℕ) ∧ (i : ℕ) < ch.c.r
      · let k : Fin ch.c.r := ⟨i.1, hi.2⟩
        let Dk : ↥(𝒟 \ 𝒟') := ⟨(ch.idx k).1,
          Finset.mem_sdiff.mpr ⟨(ch.idx k).2, fun h' ↦ not_lt_of_ge hi.1 ((hmem k).mp h')⟩⟩
        obtain ⟨a, ha⟩ := unitToPushforwardApp_surjective Dk.1 U (y Dk)
        exact ⟨a, fun _ ↦ ha⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
    choose a ha using hlift
    refine ⟨eΩ.symm a, ?_⟩
    apply eQ.injective
    ext D
    change eQ (Scheme.Modules.Hom.app (poincareResidueMap K hsub h𝒟) U.1 (eΩ.symm a)) D = y D
    rw [hg_coord]
    by_cases hrange : D.1 ∈ Set.range (fun k : Fin ch.c.r ↦ (ch.idx k).1)
    · obtain ⟨k, hk⟩ := hrange
      dsimp only at hk
      rw [localResFun_of_idx ch D.1 k hk]
      have hge : ch'.c.r ≤ (k : ℕ) :=
        Nat.le_of_not_lt fun hlt ↦ (Finset.mem_sdiff.mp D.2).2 (hk ▸ (hmem k).mpr hlt)
      have hev : localPairApp (arrangementIdeal 𝒟) U.1 (eΩ.symm a)
          (chartLogTangentElem ch (Fin.castLE ch.c.le k)) = a (Fin.castLE ch.c.le k) := by
        rw [← logCotangentChartEquiv_apply h𝒟 ch (eΩ.symm a) (Fin.castLE ch.c.le k),
          LinearEquiv.apply_symm_apply]
      rw [hev]
      have hspec := ha (Fin.castLE ch.c.le k) ⟨hge, k.2⟩
      have hDk : (⟨(ch.idx ⟨(Fin.castLE ch.c.le k : ℕ), k.2⟩).1,
          Finset.mem_sdiff.mpr ⟨(ch.idx ⟨(Fin.castLE ch.c.le k : ℕ), k.2⟩).2, fun h' ↦
            not_lt_of_ge hge ((hmem ⟨(Fin.castLE ch.c.le k : ℕ), k.2⟩).mp h')⟩⟩ : ↥(𝒟 \ 𝒟')) =
          D := Subtype.ext hk
      cases hDk; exact hspec
    · rw [localResFun_of_not_range ch D.1 hrange]
      exact (pushforwardUnit_eq_zero_of_ideal_top D.1
        (ch.hnot D.1 (Finset.mem_sdiff.mp D.2).1 hrange) (y D)).symm

end PoincareResidueSequence

/-! ### 5. Logarithmic-Derivative Residue Identity `Res_D(df / f) = 1` -/

section PoincareResidueDlog

private lemma localPairApp_cotangentToLogCotangent {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D : X.IdealSheafData) (W : X.Opens)
    (α : Γ(X.relativeDifferentials K, W)) (δ : Γ(logTangentSheaf K X D, W)) :
    localPairApp D W (Scheme.Modules.Hom.app (cotangentToLogCotangent K X D) W α) δ =
      ihomPairApp (X.relativeDifferentials K) W
        (Scheme.Modules.Hom.app (logTangentι K X D) W δ) α := by
  let F := Scheme.Modules.sectionsFunctor W; let Ω := X.relativeDifferentials K
  let T := (ihom Ω).obj (𝟙_ X.Modules)
  have hcmp : Scheme.Modules.Hom.app (eqToIso (logCotangentSheaf_def K X D)).hom W
      (Scheme.Modules.Hom.app (cotangentToLogCotangent K X D) W α) = Scheme.Modules.Hom.app
        ((MonoidalClosed.pre (logTangentι K X D)).app (𝟙_ X.Modules)) W
        ((TauCeti.doubleDualMap Ω).app W α) := by
    rw [← hom_app_comp, show cotangentToLogCotangent K X D ≫
        (eqToIso (logCotangentSheaf_def K X D)).hom =
        TauCeti.doubleDualMap Ω ≫ (MonoidalClosed.pre (logTangentι K X D)).app (𝟙_ X.Modules) by
      rw [cotangentToLogCotangent_def, Category.assoc, Category.assoc, eqToIso.hom, eqToIso.hom,
        eqToHom_trans, eqToHom_refl, Category.comp_id], hom_app_comp]
  dsimp only [localPairApp]; rw [hcmp, ihomPairApp_pre, ihomPairApp_eq_ev, ihomPairApp_eq_ev]
  let δ' : F.obj T := Scheme.Modules.Hom.app (logTangentι K X D) W δ; let α' : F.obj Ω := α
  have hmor : (𝟙 (F.obj T) ⊗ₘ F.map (TauCeti.doubleDualMap Ω)) ≫ Functor.LaxMonoidal.μ F T
      ((ihom T).obj (𝟙_ X.Modules)) ≫ F.map ((ihom.ev T).app (𝟙_ X.Modules)) =
      (β_ (F.obj T) (F.obj Ω)).hom ≫ Functor.LaxMonoidal.μ F Ω T ≫
      F.map ((ihom.ev Ω).app (𝟙_ X.Modules)) := by
    rw [← F.map_id, Functor.LaxMonoidal.μ_natural_assoc, MonoidalCategory.id_tensorHom,
      ← F.map_comp, TauCeti.whiskerLeft_doubleDualMap_comp_ev, F.map_comp, ← Category.assoc,
      Functor.LaxBraided.braided (F := F) T Ω, Category.assoc]
  have h0 := congrArg (fun f ↦ ModuleCat.Hom.hom f (δ' ⊗ₜ[Γ(X, W)] α')) hmor
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    CategoryTheory.id_apply, ModuleCat.MonoidalCategory.braiding_hom_apply] at h0
  exact h0

private lemma logCotangentPairApp_eq_localPairApp {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    (U : X.affineOpens) (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1))
    (δ : Γ(logTangentSheaf K X (arrangementIdeal 𝒟), U.1)) :
    PaperLib.AlgebraicGeometry.logCotangentPairApp (arrangementIdeal 𝒟) U.1 ω δ =
      localPairApp (arrangementIdeal 𝒟) U.1 ω δ := by
  classical
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over; let E := arrangementIdeal 𝒟
  let diff := PaperLib.AlgebraicGeometry.logCotangentPairApp E U.1 ω δ - localPairApp E U.1 ω δ
  have hkill : ∀ s ∈ E.ideal U, s * diff = 0 := fun s hs ↦ by
    obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin ↥(𝒟 \ ∅)
    have : HasBiproductsOfShape (Fin n) X.Modules :=
      (TauCeti.SheafOfModules.hasFiniteBiproducts X.ringCatSheaf).out n
    have : HasBiproductsOfShape ↥(𝒟 \ ∅) X.Modules := hasBiproductsOfShape_of_equiv X.Modules eFin
    have hsub : (∅ : Finset X.IdealSheafData) ⊆ 𝒟 := Finset.empty_subset 𝒟
    have : (logCotangentSheaf K X (arrangementIdeal ∅)).IsQuasicoherent :=
      isQuasicoherent_logCotangentSheaf K (h𝒟.subset hsub).isNormalCrossings
    have : (logCotangentSheaf K X E).IsQuasicoherent :=
      isQuasicoherent_logCotangentSheaf K h𝒟.isNormalCrossings
    let M : ↥(𝒟 \ ∅) → X.Modules := fun D' ↦
      (Scheme.Modules.pushforward D'.1.subschemeι).obj (𝟙_ D'.1.subscheme.Modules)
    have : (⨁ M).IsQuasicoherent := TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit
      (K := Discrete.functor M)
      (fun ⟨D'⟩ ↦ Scheme.Modules.isQuasicoherent_pushforward _ D'.1.subschemeι)
      (biproduct.isColimit M)
    have hSE := shortExact_sectionsFunctor_of_shortExact U.2
      (shortExact_poincareResidueMap K hsub h𝒟)
    have hres0 : Scheme.Modules.Hom.app (poincareResidueMap K hsub h𝒟) U.1 (s • ω) = 0 := by
      apply (biproductSectionsEquiv M U.1).injective; ext D'
      change Scheme.Modules.Hom.app (biproduct.π M D') U.1
          (Scheme.Modules.Hom.app (poincareResidueMap K hsub h𝒟) U.1 (s • ω)) =
        Scheme.Modules.Hom.app (biproduct.π M D') U.1 0
      rw [map_zero, ← hom_app_comp, poincareResidueMap_comp_π, Scheme.Modules.Hom.app_smul]
      obtain ⟨a, ha⟩ := unitToPushforwardApp_surjective D'.1 U (Scheme.Modules.Hom.app
        (poincareResidueComponent K h𝒟 (Finset.mem_sdiff.mp D'.2).1) U.1 ω)
      rw [← ha, ← map_smul, smul_eq_mul, unitToPushforwardApp_eq_zero_iff, D'.1.sections_eq_ideal U]
      exact (D'.1.ideal U).mul_mem_right a
        (arrangementIdeal_le_of_mem (Finset.mem_sdiff.mp D'.2).1 U hs)
    obtain ⟨α₀, hα₀⟩ := (ShortComplex.moduleCat_exact_iff _).mp hSE.exact (s • ω) hres0
    have : IsIso (cotangentToLogCotangent K X (arrangementIdeal ∅)) :=
      isIso_cotangentToLogCotangent_empty K X
    let α₀' : Γ(logCotangentSheaf K X (arrangementIdeal ∅), U.1) := α₀
    let α := Scheme.Modules.Hom.app (inv (cotangentToLogCotangent K X (arrangementIdeal ∅))) U.1 α₀'
    have hα : Scheme.Modules.Hom.app (cotangentToLogCotangent K X E) U.1 α = s • ω := by
      rw [← cotangentToLogCotangent_comp_subInclusion K hsub h𝒟, hom_app_comp]
      rw [show Scheme.Modules.Hom.app (cotangentToLogCotangent K X (arrangementIdeal ∅)) U.1 α =
          α₀' by dsimp only [α]; rw [← hom_app_comp, IsIso.inv_hom_id]; rfl]; exact hα₀
    have h1 : s * PaperLib.AlgebraicGeometry.logCotangentPairApp E U.1 ω δ = ihomPairApp
        (X.relativeDifferentials K) U.1 (Scheme.Modules.Hom.app (logTangentι K X E) U.1 δ) α := by
      rw [show s * PaperLib.AlgebraicGeometry.logCotangentPairApp E U.1 ω δ =
          PaperLib.AlgebraicGeometry.logCotangentPairApp E U.1 (s • ω) δ from by
        rw [← logCotangentDualEquiv_apply K h𝒟.isNormalCrossings U,
          ← logCotangentDualEquiv_apply K h𝒟.isNormalCrossings U, map_smul]; rfl,
        ← hα, logCotangentPairApp_cotangentToLogCotangent]; rfl
    have h2 : s * localPairApp E U.1 ω δ = ihomPairApp (X.relativeDifferentials K) U.1
        (Scheme.Modules.Hom.app (logTangentι K X E) U.1 δ) α := by
      rw [← localPairApp_smul_left, ← hα, localPairApp_cotangentToLogCotangent]
    dsimp only [diff]; linear_combination h1 - h2
  refine sub_eq_zero.mp ((𝟙_ X.Modules).isSheaf.section_ext fun x hx ↦ ?_)
  obtain ⟨W₀, _, hxW₀, c₀, idx₀, hcoord₀, hnot₀⟩ := h𝒟.exists_chart_le U.1 hx
  obtain ⟨g, h, heq, hxg⟩ := exists_basicOpen_le_affine_inter U.2 W₀.2 x ⟨hx, hxW₀⟩
  let V := X.affineBasicOpen g
  let res : Γ(X, U) →+* Γ(X, V) := (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
  let chV : SncChart K 𝒟 V := (Subtype.ext heq : V = X.affineBasicOpen h) ▸
    (SncChart.mk c₀ idx₀ hcoord₀ hnot₀).restrictBasicOpen h
  refine ⟨V.1, X.basicOpen_le g, hxg, ?_⟩
  have hgen : chV.c.generator ∈ (E.ideal U).map res := by
    change chV.c.generator ∈ Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
      (E.ideal U)
    rw [E.map_ideal_basicOpen U g, chV.c.generator_eq_prod, ← map_prod]
    exact chV.c.ideal_eq.ge (Ideal.mem_span_singleton_self _)
  have hmul0 : chV.c.generator * res diff = 0 := by
    refine Submodule.span_induction (fun y hy ↦ ?_) (zero_mul _)
      (fun a b _ _ ha hb ↦ by rw [add_mul, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [smul_eq_mul, mul_assoc, ha, mul_zero]) hgen
    obtain ⟨s, hs, rfl⟩ := hy; rw [← map_mul, hkill s hs, map_zero]
  exact ((mem_nonZeroDivisors_iff.mp chV.c.generator_mem_nonZeroDivisors).1 _ hmul0).trans
    (map_zero res).symm

private lemma localPairApp_mul_eq_deriv_basicOpen {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    (U : X.affineOpens) (f g : Γ(X, U)) (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1))
    (hω : ∀ δ : Γ(logTangentSheaf K X (arrangementIdeal 𝒟), U.1),
      have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
      let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
      localPairApp (arrangementIdeal 𝒟) U.1 ω δ * f =
        ((logTangentSectionsEquiv K U) δ : Derivation K Γ(X, U) Γ(X, U)) f)
    (δ' : Γ(logTangentSheaf K X (arrangementIdeal 𝒟), (X.affineBasicOpen g).1)) :
    have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
    let V := X.affineBasicOpen g; let j : V.1 ⟶ U.1 := homOfLE (X.basicOpen_le g)
    let : Algebra K Γ(X, V) := ((X.baseRingToStructurePresheaf K).app (op V.1)).hom.toAlgebra
    localPairApp (arrangementIdeal 𝒟) V.1
        ((logCotangentSheaf K X (arrangementIdeal 𝒟)).presheaf.map j.op ω) δ' *
        X.presheaf.map j.op f =
      ((logTangentSectionsEquiv K V) δ' :
        Derivation K Γ(X, V) Γ(X, V)) (X.presheaf.map j.op f) := by
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
  let E := arrangementIdeal 𝒟; let T := logTangentSheaf K X E
  let V := X.affineBasicOpen g; let j : V.1 ⟶ U.1 := homOfLE (X.basicOpen_le g)
  let res : Γ(X, U) →+* Γ(X, V) := (X.presheaf.map j.op).hom
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let : Algebra K Γ(X, V) := ((X.baseRingToStructurePresheaf K).app (op V.1)).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(X, V) := res.toAlgebra
  have : IsLocalization.Away g Γ(X, V) := U.2.isLocalization_basicOpen g
  have : T.IsQuasicoherent := isQuasicoherent_logTangentSheaf K h𝒟.isNormalCrossings
  let : Module Γ(X, U) Γ(T, V.1) := Module.compHom Γ(T, V.1) res
  have : IsLocalizedModule (.powers g)
      (T.basicOpenRestrict g : Γ(T, U.1) →ₗ[Γ(X, U)] Γ(T, V.1)) :=
    T.isLocalizedModule_basicOpenRestrict U.2 g
  obtain ⟨⟨δ, ⟨_, n, rfl⟩⟩, hδ⟩ := IsLocalizedModule.surj (.powers g)
    (T.basicOpenRestrict g : Γ(T, U.1) →ₗ[Γ(X, U)] Γ(T, V.1)) δ'
  have hsmul : (res g ^ n) • δ' = T.presheaf.map j.op δ := by
    rw [Scheme.Modules.basicOpenRestrict_apply] at hδ
    change (algebraMap Γ(X, U) Γ(X, V) (g ^ n)) • δ' = _ at hδ
    rw [show algebraMap Γ(X, U) Γ(X, V) = res from rfl, map_pow] at hδ; exact hδ
  have hderiv_res : ((logTangentSectionsEquiv K V) (T.presheaf.map j.op δ) :
        Derivation K Γ(X, V) Γ(X, V)) (res f) =
      res (((logTangentSectionsEquiv K U) δ : Derivation K Γ(X, U) Γ(X, U)) f) := by
    rw [logTangentSectionsEquiv_apply, tangentSectionsEquiv_apply, logTangentSectionsEquiv_apply,
      tangentSectionsEquiv_apply]
    change ihomPairApp (X.relativeDifferentials K) V.1
        (Scheme.Modules.Hom.app (logTangentι K X E) V.1 (T.presheaf.map j.op δ))
        ((X.universalDerivation K).d (res f)) =
      res (ihomPairApp (X.relativeDifferentials K) U.1
        (Scheme.Modules.Hom.app (logTangentι K X E) U.1 δ) ((X.universalDerivation K).d f))
    rw [← hom_app_naturality (logTangentι K X E) j δ, (X.universalDerivation K).d_map j.op f]
    exact ihomPairApp_res (X.relativeDifferentials K) j _ _
  have hEq : (res g ^ n) * (localPairApp E V.1 ((logCotangentSheaf K X E).presheaf.map j.op ω)
        δ' * res f) = (res g ^ n) *
      ((logTangentSectionsEquiv K V) δ' : Derivation K Γ(X, V) Γ(X, V)) (res f) := by
    calc (res g ^ n) * _ = localPairApp E V.1 ((logCotangentSheaf K X E).presheaf.map j.op ω)
            ((res g ^ n) • δ') * res f := by rw [localPairApp_smul_right]; ring
      _ = res (localPairApp E U.1 ω δ * f) := by rw [hsmul, localPairApp_res, map_mul]
      _ = res (((logTangentSectionsEquiv K U) δ :
            Derivation K Γ(X, U) Γ(X, U)) f) := congrArg res (hω δ)
      _ = ((logTangentSectionsEquiv K V) ((res g ^ n) • δ') :
            Derivation K Γ(X, V) Γ(X, V)) (res f) := by rw [hsmul, hderiv_res]
      _ = (res g ^ n) * ((logTangentSectionsEquiv K V) δ' : Derivation K Γ(X, V) Γ(X, V))
            (res f) := by rw [(logTangentSectionsEquiv K V).map_smul]; rfl
  exact ((IsLocalization.Away.algebraMap_isUnit (S := Γ(X, V)) g).pow n).mul_left_cancel hEq

/-- On an affine open `U` where a component `D ∈ 𝒟` is cut out by a single element
`f ∈ Γ(X, U)` (`D.ideal U = Ideal.span {f}`), any section `ω ∈ Γ(Ω¹_X(log 𝒟), U)` representing
the logarithmic differential `df / f` along `D` (meaning `ω(δ) * f = δ(f)` for every logarithmic
derivation `δ ∈ Γ(𝒯_X(-log 𝒟), U)`) has Poincaré residue `1` in `Γ(ι_{D,*} 𝒪_D, U)`. -/
theorem poincareResidueComponent_app_of_dlog (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟)
    {D : X.IdealSheafData} (hD : D ∈ 𝒟) (U : X.affineOpens) (f : Γ(X, U))
    (hf : D.ideal U = Ideal.span {f}) (ω : Γ(logCotangentSheaf K X (arrangementIdeal 𝒟), U.1))
    (hω : ∀ δ : Γ(logTangentSheaf K X (arrangementIdeal 𝒟), U.1),
      have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
      let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
      PaperLib.AlgebraicGeometry.logCotangentPairApp (arrangementIdeal 𝒟) U.1 ω δ * f =
        ((logTangentSectionsEquiv K U) δ : Derivation K Γ(X, U) Γ(X, U)) f) :
    Scheme.Modules.Hom.app (poincareResidueComponent K h𝒟 hD) U.1 ω = Scheme.Modules.Hom.app
      (SheafOfModules.unitToPushforwardObjUnit D.subschemeι.toRingCatSheafHom) U.1
      (1 : Γ(X, U.1)) := by
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
  have hω' : ∀ δ : Γ(logTangentSheaf K X (arrangementIdeal 𝒟), U.1),
      let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
      localPairApp (arrangementIdeal 𝒟) U.1 ω δ * f =
        ((logTangentSectionsEquiv K U) δ : Derivation K Γ(X, U) Γ(X, U)) f :=
    fun δ ↦ (logCotangentPairApp_eq_localPairApp h𝒟 U ω δ) ▸ hω δ
  let M : X.Modules := (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)
  refine M.isSheaf.section_ext fun x hx ↦ ?_
  obtain ⟨W₀, _, hxW₀, c₀, idx₀, hcoord₀, hnot₀⟩ := h𝒟.exists_chart_le U.1 hx
  obtain ⟨g, h, heq, hxg⟩ := exists_basicOpen_le_affine_inter U.2 W₀.2 x ⟨hx, hxW₀⟩
  let V := X.affineBasicOpen g; let j : V.1 ⟶ U.1 := homOfLE (X.basicOpen_le g)
  let chV : SncChart K 𝒟 V := (Subtype.ext heq : V = X.affineBasicOpen h) ▸
    (SncChart.mk c₀ idx₀ hcoord₀ hnot₀).restrictBasicOpen h
  let res : Γ(X, U) →+* Γ(X, V) := (X.presheaf.map j.op).hom
  refine ⟨V.1, X.basicOpen_le g, hxg, ?_⟩
  change M.presheaf.map j.op (Scheme.Modules.Hom.app (poincareResidueComponent K h𝒟 hD) U.1 ω) =
    M.presheaf.map j.op (unitToPushforwardApp D U.1 1)
  rw [hom_app_naturality (poincareResidueComponent K h𝒟 hD) j ω,
    poincareResidueComponent_app_chart h𝒟 hD V chV, unitToPushforwardApp_naturality D j 1, map_one]
  by_cases hrange : D ∈ Set.range (fun k : Fin chV.c.r ↦ (chV.idx k).1)
  · obtain ⟨k, hk⟩ := hrange; dsimp only at hk; rw [localResFun_of_idx chV D k hk]
    let : Algebra K Γ(X, V) := ((X.baseRingToStructurePresheaf K).app (op V.1)).hom.toAlgebra
    let i : Fin chV.c.n := Fin.castLE chV.c.le k
    let xk : Γ(X, V) := chV.c.coord (MvPolynomial.X i); let δk := chartLogTangentElem chV i
    have hspan : Ideal.span {xk} = Ideal.span {res f} := by
      rw [← chV.hcoord k, hk, ← D.map_ideal_basicOpen U g, hf, Ideal.map_span,
        Set.image_singleton]; rfl
    obtain ⟨a, ha⟩ : xk ∣ res f :=
      Ideal.mem_span_singleton.mp (hspan ▸ Ideal.mem_span_singleton_self _)
    obtain ⟨b, hb⟩ : res f ∣ xk :=
      Ideal.mem_span_singleton.mp (hspan.symm ▸ Ideal.mem_span_singleton_self _)
    have hi : (i : ℕ) < chV.c.r := k.2
    have hxk_d : (logDerivElem chV.c rfl i : Derivation K Γ(X, V) Γ(X, V)) xk = xk := by
      dsimp only [xk]; simp only [coe_logDerivElem, smul_apply, smul_eq_mul, hi, ↓reduceIte,
        coordDeriv_coord_X chV.c rfl i i, mul_one]
    have ha_d : (logDerivElem chV.c rfl i : Derivation K Γ(X, V) Γ(X, V)) a =
        xk * coordDeriv chV.c rfl i a := by
      simp only [coe_logDerivElem, smul_apply, smul_eq_mul, hi, ↓reduceIte]; rfl
    have hδk_eq : ((logTangentSectionsEquiv K V) δk : Derivation K Γ(X, V) Γ(X, V)) (res f) =
        (1 + b * coordDeriv chV.c rfl i a * xk) * res f := by
      rw [show (logTangentSectionsEquiv K V) δk = logDerivElem chV.c rfl i from
          (logTangentSectionsEquiv K V).apply_symm_apply _, ha, Derivation.leibniz, hxk_d, ha_d]
      calc xk * (xk * coordDeriv chV.c rfl i a) + a * xk
          = res f + (res f * b) * (coordDeriv chV.c rfl i a * xk) := by
              rw [mul_comm a xk, ← ha, ← hb]; ring
        _ = (1 + b * coordDeriv chV.c rfl i a * xk) * (xk * a) := by rw [← ha]; ring
    have hpair := localPairApp_mul_eq_deriv_basicOpen h𝒟 U f g ω hω' δk
    dsimp only at hpair; rw [show X.presheaf.map j.op f = res f from rfl, hδk_eq] at hpair
    have hdiff0 : xk * (localPairApp (arrangementIdeal 𝒟) V.1
          ((logCotangentSheaf K X (arrangementIdeal 𝒟)).presheaf.map j.op ω) δk -
        (1 + b * coordDeriv chV.c rfl i a * xk)) = 0 := by
      calc xk * _ = b * (localPairApp (arrangementIdeal 𝒟) V.1
              ((logCotangentSheaf K X (arrangementIdeal 𝒟)).presheaf.map j.op ω) δk * res f -
            (1 + b * coordDeriv chV.c rfl i a * xk) * res f) := by rw [hb]; ring
        _ = 0 := by rw [hpair, sub_self, mul_zero]
    have hsub_zero : unitToPushforwardApp D V.1 (localPairApp (arrangementIdeal 𝒟) V.1
        ((logCotangentSheaf K X (arrangementIdeal 𝒟)).presheaf.map j.op ω) δk - 1) = 0 := by
      rw [unitToPushforwardApp_eq_zero_iff, D.sections_eq_ideal V, ← hk, chV.hcoord k,
        Ideal.mem_span_singleton]
      exact ⟨b * coordDeriv chV.c rfl i a, by
        linear_combination sub_eq_zero.mp (coord_X_mul_eq_zero_imp chV.c k hdiff0)⟩
    rw [map_sub] at hsub_zero; exact sub_eq_zero.mp hsub_zero
  · rw [localResFun_of_not_range chV D hrange]
    exact (pushforwardUnit_eq_zero_of_ideal_top D (chV.hnot D hD hrange) _).symm

end PoincareResidueDlog

end PaperLib.AlgebraicGeometry
