module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.Cohomology.KollarGradedSyzygy
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import Mathlib.CategoryTheory.Abelian.Basic
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

/-!
# Twisting-Sheaf Matrix Maps and Affine-Cover Exactness on Projective Space

This module constructs matrix morphisms `sheafMatrixMap` between direct sums of twisting sheaves
`𝒪(-d)` on `projectiveSpace k n`, identifies their sections on the standard affine charts
`D₊(Zₗ)` with dehomogenized polynomial matrices, and proves affine-cover reflection of `Mono`,
`Epi`, and `ShortComplex.Exact` for quasi-coherent sheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts

namespace AlgebraicGeometry

universe u

section ProjectiveSpaceSyzygy

local notation3 "botHomIdeal" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

/-- The `i`-th homogeneous coordinate in `k[X₀, …, Xₙ] ⧸ ⊥`. -/
abbrev projVar (k : Type u) [Field k] (n : ℕ) (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) k ⧸ (botHomIdeal k n).toIdeal :=
  Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X i)

/-- The twisting sheaf `𝒪(d)` on `projectiveSpace k n`. -/
abbrev twisting (k : Type u) [Field k] (n : ℕ) (d : ℤ) : (projectiveSpace k n).Modules :=
  Proj.twistingSheaf (botHomIdeal k n).quotientGrading d

/-! #### Chart rings, Noetherianity, biproduct sections, and `sheafMatrixMap` -/

/-- The `k`-algebra isomorphism identifying the homogeneous localization away from `X_l` with
`MvPolynomial (Fin n) k` via dehomogenization. -/
def chartAwayEquivMvPoly (k : Type u) [Field k] (n : ℕ) (l : Fin (n + 1)) :
    Away (botHomIdeal k n).quotientGrading (projVar k n l) ≃ₐ[k] MvPolynomial (Fin n) k :=
  ((botHomIdeal k n).awayEquivDehomogenize l).trans
    ((Ideal.quotientEquivAlgOfEq k
      (show (botHomIdeal k n).toIdeal.map (TauCeti.dehomogenize l) = ⊥ from Ideal.map_bot)).trans
      (AlgEquiv.quotientBot k (MvPolynomial (Fin n) k)))

lemma chartAwayEquivMvPoly_mk (k : Type u) [Field k] (n : ℕ) (l : Fin (n + 1))
    {m : ℕ} {p : MvPolynomial (Fin (n + 1)) k}
    (hp : Ideal.Quotient.mk (botHomIdeal k n).toIdeal p ∈
      (botHomIdeal k n).quotientGrading (m • 1)) :
    chartAwayEquivMvPoly k n l
        (Away.mk _ ((botHomIdeal k n).mk_X_mem_quotientGrading l) m _ hp) =
      TauCeti.dehomogenize l p := by
  simp only [chartAwayEquivMvPoly, AlgEquiv.trans_apply,
    HomogeneousIdeal.awayEquivDehomogenize_mk]
  exact AlgEquiv.quotientBot_mk (TauCeti.dehomogenize l p)

/-- The ring isomorphism identifying `Γ(ℙⁿ_k, D₊(X_l))` with `MvPolynomial (Fin n) k`. -/
def chartRingEquiv (k : Type u) [Field k] (n : ℕ) (l : Fin (n + 1)) :
    Γ(projectiveSpace k n, projectiveSpaceBasicOpen k n l) ≃+* MvPolynomial (Fin n) k :=
  ((Proj.basicOpenIsoAway (botHomIdeal k n).quotientGrading (projVar k n l)
    ((botHomIdeal k n).mk_X_mem_quotientGrading l) one_pos).symm.commRingCatIsoToRingEquiv).trans
    (chartAwayEquivMvPoly k n l).toRingEquiv

lemma chartRingEquiv_symm_dehomogenize (k : Type u) [Field k] (n : ℕ) (l : Fin (n + 1))
    {r : ℕ} {f : MvPolynomial (Fin (n + 1)) k} (hf : f.IsHomogeneous r) :
    (chartRingEquiv k n l).symm (TauCeti.dehomogenize l f) =
      Proj.awayToSection (botHomIdeal k n).quotientGrading (projVar k n l)
        (Away.mk (botHomIdeal k n).quotientGrading ((botHomIdeal k n).mk_X_mem_quotientGrading l) r
          (Ideal.Quotient.mk (botHomIdeal k n).toIdeal f)
          (by
            simpa only [smul_eq_mul, mul_one] using
              TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
                ((MvPolynomial.mem_homogeneousSubmodule r f).mpr hf))) := by
  apply (chartRingEquiv k n l).injective
  rw [RingEquiv.apply_symm_apply]
  symm
  let a : Away (botHomIdeal k n).quotientGrading (projVar k n l) :=
    Away.mk (botHomIdeal k n).quotientGrading ((botHomIdeal k n).mk_X_mem_quotientGrading l) r
      (Ideal.Quotient.mk (botHomIdeal k n).toIdeal f)
      (by
        simpa only [smul_eq_mul, mul_one] using
          TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
            ((MvPolynomial.mem_homogeneousSubmodule r f).mpr hf))
  let iso := Proj.basicOpenIsoAway (botHomIdeal k n).quotientGrading (projVar k n l)
    ((botHomIdeal k n).mk_X_mem_quotientGrading l) one_pos
  change chartAwayEquivMvPoly k n l (iso.inv (Proj.awayToSection _ _ a)) = _
  rw [show Proj.awayToSection (botHomIdeal k n).quotientGrading (projVar k n l) = iso.hom from
    (Proj.basicOpenIsoAway_hom _ _ _ one_pos).symm]
  have hinv : iso.inv (iso.hom a) = a := ConcreteCategory.congr_hom iso.hom_inv_id a
  rw [hinv]
  exact chartAwayEquivMvPoly_mk k n l _

lemma isLocallyNoetherian_projectiveSpace (k : Type u) [Field k] (n : ℕ) :
    IsLocallyNoetherian (projectiveSpace k n) := by
  let S : Fin (n + 1) → (projectiveSpace k n).affineOpens := fun i ↦
    ⟨projectiveSpaceBasicOpen k n i,
      Proj.isAffineOpen_basicOpen _ _ ((botHomIdeal k n).mk_X_mem_quotientGrading i) one_pos⟩
  refine isLocallyNoetherian_of_affine_cover (S := S) (iSup_projectiveSpaceBasicOpen k n) fun i ↦ ?_
  exact isNoetherianRing_of_ringEquiv (MvPolynomial (Fin n) k) (chartRingEquiv k n i).symm

/-- Linear equivalence identifying sections of a finite biproduct `⨁ M` over `U` with the
product of sections `∀ j, Γ(M j, U)`. -/
def biproductSectionsEquiv {X : Scheme.{u}} {q : ℕ} (M : Fin q → X.Modules)
    (U : X.Opens) : Γ(⨁ M, U) ≃ₗ[Γ(X, U)] (∀ j : Fin q, Γ(M j, U)) where
  toFun s j := (biproduct.π M j).app U s
  invFun v := ∑ j : Fin q, (biproduct.ι M j).app U (v j)
  map_add' s t := funext fun j ↦ map_add _ s t
  map_smul' r s := funext fun j ↦ Scheme.Modules.Hom.app_smul (biproduct.π M j) r s
  left_inv s := by
    dsimp only
    have hsum : (∑ j : Fin q, biproduct.π M j ≫ biproduct.ι M j) = 𝟙 (⨁ M) :=
      biproduct.total
    have happ := congrArg (fun φ : (⨁ M) ⟶ (⨁ M) ↦ φ.app U s) hsum
    have hlhs : (∑ j : Fin q, biproduct.π M j ≫ biproduct.ι M j).app U s =
        ∑ j : Fin q, (biproduct.ι M j).app U ((biproduct.π M j).app U s) := by
      have : ∀ (t : Finset (Fin q)),
          (∑ j ∈ t, biproduct.π M j ≫ biproduct.ι M j).app U s =
            ∑ j ∈ t, (biproduct.ι M j).app U ((biproduct.π M j).app U s) := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp [ih]
      exact this Finset.univ
    rw [← hlhs, happ]
    simp
  right_inv v := funext fun i ↦ by
    dsimp only
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · have h : (biproduct.ι M i ≫ biproduct.π M i).app U (v i) = v i := by
        rw [biproduct.ι_π_self]
        simp
      exact h
    · intro j _ hne
      have h : (biproduct.ι M j ≫ biproduct.π M i).app U (v j) = 0 := by
        rw [biproduct.ι_π_ne M hne]
        simp
      exact h
    · intro hnot
      exact (hnot (Finset.mem_univ i)).elim

lemma biproductSectionsEquiv_matrix {X : Scheme.{u}} {p q : ℕ}
    (F : Fin q → X.Modules) (G : Fin p → X.Modules)
    (f : ∀ j i, F j ⟶ G i) (U : X.Opens) (s : Γ(⨁ F, U)) (i : Fin p) :
    biproductSectionsEquiv G U ((biproduct.matrix f).app U s) i =
      ∑ j : Fin q, (f j i).app U (biproductSectionsEquiv F U s j) := by
  have hs : s = ∑ j : Fin q, (biproduct.ι F j).app U (biproductSectionsEquiv F U s j) :=
    ((biproductSectionsEquiv F U).left_inv s).symm
  conv_lhs => rw [hs]
  change (biproduct.π G i).app U
      ((biproduct.matrix f).app U
        (∑ j : Fin q, (biproduct.ι F j).app U ((biproduct.π F j).app U s))) =
    ∑ j : Fin q, (f j i).app U ((biproduct.π F j).app U s)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp : biproduct.ι F j ≫ biproduct.matrix f ≫ biproduct.π G i = f j i := by
    simp only [biproduct.matrix_π, biproduct.ι_desc]
  have happ := congrArg (fun φ : F j ⟶ G i ↦ φ.app U ((biproduct.π F j).app U s)) hcomp
  simpa only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
    using happ

private lemma eqToHom_twisting_app_apply {A : Type u} {σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {m₁ m₂ : ℤ} (h : m₁ = m₂) (U : (Proj 𝒜).Opens)
    (t : Γ(Proj.twistingSheaf 𝒜 m₁, U)) (x : U) :
    ((eqToHom (congrArg (Proj.twistingSheaf 𝒜) h)).app U t).1 x = t.1 x := by
  subst h
  rfl

private lemma twisting_comp_app_apply {A : Type u} {σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {m₁ m₂ m₃ : ℤ}
    (φ : Proj.twistingSheaf 𝒜 m₁ ⟶ Proj.twistingSheaf 𝒜 m₂)
    (ψ : Proj.twistingSheaf 𝒜 m₂ ⟶ Proj.twistingSheaf 𝒜 m₃)
    (U : (Proj 𝒜).Opens) (t : Γ(Proj.twistingSheaf 𝒜 m₁, U)) (x : U) :
    ((φ ≫ ψ).app U t).1 x = (ψ.app U (φ.app U t)).1 x := by
  rw [Scheme.Modules.Hom.comp_app]
  rfl

private lemma proj_twisting_hom_ext {A : Type u} {σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {m₁ m₂ : ℤ}
    {φ ψ : Proj.twistingSheaf 𝒜 m₁ ⟶ Proj.twistingSheaf 𝒜 m₂}
    (h : ∀ (U : (Proj 𝒜).Opens) (t : Γ(Proj.twistingSheaf 𝒜 m₁, U)) (x : U),
      (φ.app U t).1 x = (ψ.app U t).1 x) : φ = ψ :=
  Scheme.Modules.hom_ext _ _ fun U ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t ↦
    Proj.twistingSheaf.ext (h U t)

private lemma schemeModules_sum_app {X : Scheme.{u}} {M N : X.Modules} {ι : Type*}
    (S : Finset ι) (g : ι → (M ⟶ N)) (U : X.Opens) (t : Γ(M, U)) :
    (∑ r ∈ S, g r).app U t = ∑ r ∈ S, (g r).app U t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Scheme.Modules.Hom.zero_app]
    rfl
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Scheme.Modules.Hom.add_app]
    exact congrArg ((g a).app U t + ·) ih

/-- Multiplication by a homogeneous element `r ∈ 𝒜 (d₁ - d₀)` as a morphism
`Proj.twistingSheaf 𝒜 (-d₁) ⟶ Proj.twistingSheaf 𝒜 (-d₀)` when `d₀ ≤ d₁`. -/
def mulTwistingHom {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₁ d₀ : ℕ) (hle : d₀ ≤ d₁) (r : 𝒜 (d₁ - d₀)) :
    Proj.twistingSheaf 𝒜 (-(d₁ : ℤ)) ⟶ Proj.twistingSheaf 𝒜 (-(d₀ : ℤ)) :=
  let s : Γ(Proj.twistingSheaf 𝒜 ((d₁ - d₀ : ℕ) : ℤ), ⊤) :=
    Proj.toTwistingSheaf 𝒜 rfl ⊤ r
  let φ : Proj.twistingSheaf 𝒜 (-(d₁ : ℤ)) ⟶
      Proj.twistingSheaf 𝒜 (((d₁ - d₀ : ℕ) : ℤ) + -(d₁ : ℤ)) :=
    ⟨{ app := fun U ↦ ModuleCat.ofHom
          (X := (Proj.twistingSheaf 𝒜 (-(d₁ : ℤ))).val.obj U)
          (Y := (Proj.twistingSheaf 𝒜 (((d₁ - d₀ : ℕ) : ℤ) + -(d₁ : ℤ))).val.obj U)
          (Proj.twistingSheaf.mul 𝒜 U.unop ((d₁ - d₀ : ℕ) : ℤ) (-(d₁ : ℤ))
            ((Proj.twistingSheaf 𝒜 ((d₁ - d₀ : ℕ) : ℤ)).presheaf.map (homOfLE le_top).op s)),
       naturality := fun _ ↦ rfl }⟩
  let eqH : Proj.twistingSheaf 𝒜 (((d₁ - d₀ : ℕ) : ℤ) + -(d₁ : ℤ)) ⟶
      Proj.twistingSheaf 𝒜 (-(d₀ : ℤ)) :=
    eqToHom (congrArg (Proj.twistingSheaf 𝒜) (show ((d₁ - d₀ : ℕ) : ℤ) + -(d₁ : ℤ) =
      -(d₀ : ℤ) by omega))
  φ ≫ eqH

lemma mulTwistingHom_app_apply {A : Type u} {σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (d₁ d₀ : ℕ) (hle : d₀ ≤ d₁) (r : 𝒜 (d₁ - d₀))
    (U : (Proj 𝒜).Opens) (t : Γ(Proj.twistingSheaf 𝒜 (-(d₁ : ℤ)), U)) (x : U) :
    ((mulTwistingHom 𝒜 d₁ d₀ hle r).app U t).1 x = Localization.mk r.1 1 * t.1 x := by
  refine (twisting_comp_app_apply 𝒜 _ _ U t x).trans ?_
  refine (eqToHom_twisting_app_apply 𝒜
    (show ((d₁ - d₀ : ℕ) : ℤ) + -(d₁ : ℤ) = -(d₀ : ℤ) by omega) U _ x).trans ?_
  change (Proj.twistingSheaf.mul 𝒜 U ((d₁ - d₀ : ℕ) : ℤ) (-(d₁ : ℤ)) _ t).1 x = _
  rw [Proj.twistingSheaf.mul_apply, Proj.res_toTwistingSheaf, Proj.toTwistingSheaf_apply_apply]

/-- Multiplication by `r : A` as a morphism `𝒪(-d₁) ⟶ 𝒪(-d₀)` on `Proj 𝒜` when `d₀ ≤ d₁`
(and `0` when `d₁ < d₀`). -/
def optMulTwistingHom {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₁ d₀ : ℕ) (r : A) (hr : d₀ ≤ d₁ → r ∈ 𝒜 (d₁ - d₀)) :
    Proj.twistingSheaf 𝒜 (-(d₁ : ℤ)) ⟶ Proj.twistingSheaf 𝒜 (-(d₀ : ℤ)) :=
  if hle : d₀ ≤ d₁ then mulTwistingHom 𝒜 d₁ d₀ hle ⟨r, hr hle⟩ else 0

lemma optMulTwistingHom_app_apply {A : Type u} {σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (d₁ d₀ : ℕ) (r : A) (hr0 : d₁ < d₀ → r = 0) (hr : d₀ ≤ d₁ → r ∈ 𝒜 (d₁ - d₀))
    (U : (Proj 𝒜).Opens) (t : Γ(Proj.twistingSheaf 𝒜 (-(d₁ : ℤ)), U)) (x : U) :
    ((optMulTwistingHom 𝒜 d₁ d₀ r hr).app U t).1 x = Localization.mk r 1 * t.1 x := by
  by_cases hle : d₀ ≤ d₁
  · have hte : optMulTwistingHom 𝒜 d₁ d₀ r hr = mulTwistingHom 𝒜 d₁ d₀ hle ⟨r, hr hle⟩ := by
      simp only [optMulTwistingHom, hle, ↓reduceDIte]
    exact (congrArg (fun φ : Proj.twistingSheaf 𝒜 (-(d₁ : ℤ)) ⟶
        Proj.twistingSheaf 𝒜 (-(d₀ : ℤ)) ↦ (φ.app U t).1 x) hte).trans
      (mulTwistingHom_app_apply 𝒜 d₁ d₀ hle ⟨r, hr hle⟩ U t x)
  · have hte : optMulTwistingHom 𝒜 d₁ d₀ r hr = 0 := by
      simp only [optMulTwistingHom, hle, ↓reduceDIte]
    have happ : ((optMulTwistingHom 𝒜 d₁ d₀ r hr).app U t).1 x = 0 := by
      refine (congrArg (fun φ : Proj.twistingSheaf 𝒜 (-(d₁ : ℤ)) ⟶
          Proj.twistingSheaf 𝒜 (-(d₀ : ℤ)) ↦ (φ.app U t).1 x) hte).trans ?_
      have h0 : (0 : Proj.twistingSheaf 𝒜 (-(d₁ : ℤ)) ⟶
          Proj.twistingSheaf 𝒜 (-(d₀ : ℤ))).app U t = 0 := by
        rw [Scheme.Modules.Hom.zero_app]; rfl
      exact (congrArg (fun u : Γ(Proj.twistingSheaf 𝒜 (-(d₀ : ℤ)), U) ↦ u.1 x) h0).trans
        (Proj.twistingSheaf.zero_apply x)
    exact happ.trans (by rw [hr0 (by omega), Localization.mk_zero, zero_mul])

private lemma optMulTwistingHom_eq_zero {A : Type u} {σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (d₁ d₀ : ℕ) (r : A) (hr0 : d₁ < d₀ → r = 0) (hr : d₀ ≤ d₁ → r ∈ 𝒜 (d₁ - d₀))
    (h0 : r = 0) :
    optMulTwistingHom 𝒜 d₁ d₀ r hr = 0 := by
  refine proj_twisting_hom_ext 𝒜 fun U t x ↦ ?_
  have hlhs : ((optMulTwistingHom 𝒜 d₁ d₀ r hr).app U t).1 x = 0 := by
    refine (optMulTwistingHom_app_apply 𝒜 d₁ d₀ r hr0 hr U t x).trans ?_
    rw [h0, Localization.mk_zero, zero_mul]
  have hrhs : ((0 : Proj.twistingSheaf 𝒜 (-(d₁ : ℤ)) ⟶
      Proj.twistingSheaf 𝒜 (-(d₀ : ℤ))).app U t).1 x = 0 := by
    have hz : (0 : Proj.twistingSheaf 𝒜 (-(d₁ : ℤ)) ⟶
        Proj.twistingSheaf 𝒜 (-(d₀ : ℤ))).app U t = 0 := by
      rw [Scheme.Modules.Hom.zero_app]; rfl
    exact (congrArg (fun u : Γ(Proj.twistingSheaf 𝒜 (-(d₀ : ℤ)), U) ↦ u.1 x) hz).trans
      (Proj.twistingSheaf.zero_apply x)
  exact hlhs.trans hrhs.symm

private lemma sum_optMulTwistingHom_comp {A : Type u} {σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {q : ℕ} (d₂ d₀ : ℕ) (d₁ : Fin q → ℕ) (a b : Fin q → A) (c : A)
    (ha0 : ∀ r, d₂ < d₁ r → a r = 0) (ha : ∀ r, d₁ r ≤ d₂ → a r ∈ 𝒜 (d₂ - d₁ r))
    (hb0 : ∀ r, d₁ r < d₀ → b r = 0) (hb : ∀ r, d₀ ≤ d₁ r → b r ∈ 𝒜 (d₁ r - d₀))
    (hc0 : d₂ < d₀ → c = 0) (hc : d₀ ≤ d₂ → c ∈ 𝒜 (d₂ - d₀))
    (hsum : c = ∑ r : Fin q, b r * a r) :
    (∑ r : Fin q, optMulTwistingHom 𝒜 d₂ (d₁ r) (a r) (ha r) ≫
        optMulTwistingHom 𝒜 (d₁ r) d₀ (b r) (hb r)) =
      optMulTwistingHom 𝒜 d₂ d₀ c hc := by
  refine proj_twisting_hom_ext 𝒜 fun U t x ↦ ?_
  have hlhs : ((∑ r : Fin q, optMulTwistingHom 𝒜 d₂ (d₁ r) (a r) (ha r) ≫
        optMulTwistingHom 𝒜 (d₁ r) d₀ (b r) (hb r)).app U t).1 x =
      ∑ r : Fin q, Localization.mk (b r * a r) 1 * t.1 x := by
    refine (congrArg (fun u : Γ(Proj.twistingSheaf 𝒜 (-(d₀ : ℤ)), U) ↦ u.1 x)
      (schemeModules_sum_app Finset.univ _ U t)).trans ?_
    refine (Proj.twistingSheaf.sum_apply Finset.univ _ x).trans ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine (twisting_comp_app_apply 𝒜 _ _ U t x).trans ?_
    refine (optMulTwistingHom_app_apply 𝒜 (d₁ r) d₀ (b r) (hb0 r) (hb r) U _ x).trans ?_
    rw [optMulTwistingHom_app_apply 𝒜 d₂ (d₁ r) (a r) (ha0 r) (ha r) U t x,
      ← mul_assoc, Localization.mk_mul, one_mul]
  have hrhs : ((optMulTwistingHom 𝒜 d₂ d₀ c hc).app U t).1 x =
      ∑ r : Fin q, Localization.mk (b r * a r) 1 * t.1 x := by
    refine (optMulTwistingHom_app_apply 𝒜 d₂ d₀ c hc0 hc U t x).trans ?_
    rw [hsum, Localization.mk_sum, Finset.sum_mul]
  exact hlhs.trans hrhs.symm

private lemma optMulTwistingHom_chart_apply {A : Type u} {σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {f : A} (hf : f ∈ 𝒜 1) (d₁ d₀ : ℕ) (r : A)
    (hr0 : d₁ < d₀ → r = 0) (hr : d₀ ≤ d₁ → r ∈ 𝒜 (d₁ - d₀))
    (t : Γ(Proj.twistingSheaf 𝒜 (-(d₁ : ℤ)), Proj.basicOpen 𝒜 f)) :
    (Proj.twistingSheaf.chartSectionsLinearEquiv (-(d₀ : ℤ)) f hf (Proj.basicOpen 𝒜 f) le_rfl).symm
        ((optMulTwistingHom 𝒜 d₁ d₀ r hr).app (Proj.basicOpen 𝒜 f) t) =
      (if hle : d₀ ≤ d₁ then
        Proj.awayToSection 𝒜 f (Away.mk 𝒜 hf (d₁ - d₀) r
          (by simpa only [smul_eq_mul, mul_one] using hr hle))
      else 0) *
        (Proj.twistingSheaf.chartSectionsLinearEquiv (-(d₁ : ℤ)) f hf
          (Proj.basicOpen 𝒜 f) le_rfl).symm t := by
  by_cases hle : d₀ ≤ d₁
  · simp only [hle, ↓reduceDIte]
    refine Subtype.ext <| funext fun x ↦ HomogeneousLocalization.val_injective _ ?_
    obtain ⟨x, hx⟩ := x
    let x' : Proj.basicOpen 𝒜 f := ⟨x, hx⟩
    change (((Proj.twistingSheaf.chartSectionsLinearEquiv (-(d₀ : ℤ)) f hf
          (Proj.basicOpen 𝒜 f) le_rfl).symm
          ((optMulTwistingHom 𝒜 d₁ d₀ r hr).app (Proj.basicOpen 𝒜 f) t)).1 x').val =
        ((Proj.awayToSection 𝒜 f (Away.mk 𝒜 hf (d₁ - d₀) r
          (by simpa only [smul_eq_mul, mul_one] using hr hle))).1 x' *
        ((Proj.twistingSheaf.chartSectionsLinearEquiv (-(d₁ : ℤ)) f hf
          (Proj.basicOpen 𝒜 f) le_rfl).symm t).1 x').val
    rw [Proj.twistingSheaf.chartSectionsLinearEquiv_symm_apply_val (-(d₀ : ℤ)) f hf
        (Proj.basicOpen 𝒜 f) le_rfl _ x',
      optMulTwistingHom_app_apply 𝒜 d₁ d₀ r hr0 hr (Proj.basicOpen 𝒜 f) t x',
      Proj.twistingSheaf.chartGenerator_apply, HomogeneousLocalization.val_mul,
      Proj.val_awayToSection_mk_apply,
      Proj.twistingSheaf.chartSectionsLinearEquiv_symm_apply_val (-(d₁ : ℤ)) f hf
        (Proj.basicOpen 𝒜 f) le_rfl t x',
      Proj.twistingSheaf.chartGenerator_apply]
    simp only [Int.neg_neg, Int.toNat_natCast, show (-(d₁ : ℤ)).toNat = 0 by omega,
      show (-(d₀ : ℤ)).toNat = 0 by omega, pow_zero]
    rw [mul_right_comm (Localization.mk r 1) (t.1 x'),
      mul_comm (t.1 x') (Localization.mk (f ^ d₁) _), ← mul_assoc]
    congr 1
    rw [Localization.mk_mul, Localization.mk_mul]
    apply Localization.mk_eq_mk_iff.mpr
    apply Localization.r_of_eq
    change (f ^ (d₁ - d₀) * 1) * (r * f ^ d₀) = (1 * 1) * (r * f ^ d₁)
    rw [mul_one, one_mul, one_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hle]
  · simp only [hle, ↓reduceDIte, zero_mul]
    have hte : optMulTwistingHom 𝒜 d₁ d₀ r hr = 0 := by
      simp only [optMulTwistingHom, hle, ↓reduceDIte]
    have hentry : (optMulTwistingHom 𝒜 d₁ d₀ r hr).app (Proj.basicOpen 𝒜 f) t = 0 := by
      rw [hte, Scheme.Modules.Hom.zero_app]
      rfl
    rw [hentry, map_zero]

private lemma optMulTwistingHom_chart_sum {A : Type u} {σ : Type*} {R : Type*}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [CommRing R] {q : ℕ} {f : A} (hf : f ∈ 𝒜 1) (d₁ : Fin q → ℕ) (d₀ : ℕ)
    (e : Γ(Proj 𝒜, Proj.basicOpen 𝒜 f) ≃+* R)
    (r : Fin q → A) (hr0 : ∀ j, d₁ j < d₀ → r j = 0)
    (hr : ∀ j, d₀ ≤ d₁ j → r j ∈ 𝒜 (d₁ j - d₀))
    (t : ∀ j : Fin q, Γ(Proj.twistingSheaf 𝒜 (-(d₁ j : ℤ)), Proj.basicOpen 𝒜 f)) :
    e ((Proj.twistingSheaf.chartSectionsLinearEquiv (-(d₀ : ℤ)) f hf
          (Proj.basicOpen 𝒜 f) le_rfl).symm
        (∑ j : Fin q,
          (optMulTwistingHom 𝒜 (d₁ j) d₀ (r j) (hr j)).app (Proj.basicOpen 𝒜 f) (t j))) =
      ∑ j : Fin q,
        e (if hle : d₀ ≤ d₁ j then
            Proj.awayToSection 𝒜 f (Away.mk 𝒜 hf (d₁ j - d₀) (r j)
              (by simpa only [smul_eq_mul, mul_one] using hr j hle))
          else 0) *
        e ((Proj.twistingSheaf.chartSectionsLinearEquiv (-(d₁ j : ℤ)) f hf
            (Proj.basicOpen 𝒜 f) le_rfl).symm (t j)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [optMulTwistingHom_chart_apply 𝒜 hf (d₁ j) d₀ (r j) (hr0 j) (hr j) (t j), map_mul]

/-- The `𝒪_{ℙⁿ_k}`-module morphism `𝒪(-d₁) ⟶ 𝒪(-d₀)` induced by multiplication by a homogeneous
polynomial `f` of degree `d₁ - d₀` (with `f = 0` when `d₁ < d₀`). -/
def twistingEntryHom (k : Type u) [Field k] (n d₁ d₀ : ℕ)
    (f : MvPolynomial (Fin (n + 1)) k)
    (_hf0 : d₁ < d₀ → f = 0) (hf : f.IsHomogeneous (d₁ - d₀)) :
    twisting k n (-(d₁ : ℤ)) ⟶ twisting k n (-(d₀ : ℤ)) :=
  optMulTwistingHom (botHomIdeal k n).quotientGrading d₁ d₀
    (Ideal.Quotient.mk (botHomIdeal k n).toIdeal f)
    (fun _ ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hf))

lemma twistingEntryHom_app_apply (k : Type u) [Field k] (n d₁ d₀ : ℕ)
    (f : MvPolynomial (Fin (n + 1)) k)
    (hf0 : d₁ < d₀ → f = 0) (hf : f.IsHomogeneous (d₁ - d₀))
    (U : (projectiveSpace k n).Opens)
    (t : Γ(twisting k n (-(d₁ : ℤ)), U)) (x : U) :
    ((twistingEntryHom k n d₁ d₀ f hf0 hf).app U t).1 x =
      Localization.mk (Ideal.Quotient.mk (botHomIdeal k n).toIdeal f) 1 * t.1 x :=
  optMulTwistingHom_app_apply (botHomIdeal k n).quotientGrading d₁ d₀
    (Ideal.Quotient.mk (botHomIdeal k n).toIdeal f)
    (fun hlt ↦ by rw [hf0 hlt, map_zero])
    (fun _ ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hf))
    U t x

lemma isHomogMap_eq_zero {k : Type u} [Field k] {m p q : ℕ}
    {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ}
    {φ : (Fin q → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
      (Fin p → MvPolynomial (Fin m) k)}
    (hφ : IsHomogMap d₁ d₀ φ) (j : Fin q) (i : Fin p) :
    d₁ j < d₀ i → φ (Pi.single j 1) i = 0 :=
  (hφ j i).1

lemma isHomogMap_isHomog {k : Type u} [Field k] {m p q : ℕ}
    {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ}
    {φ : (Fin q → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
      (Fin p → MvPolynomial (Fin m) k)}
    (hφ : IsHomogMap d₁ d₀ φ) (j : Fin q) (i : Fin p) :
    (φ (Pi.single j 1) i).IsHomogeneous (d₁ j - d₀ i) :=
  (hφ j i).2

/-- The morphism `⨁ j, 𝒪(-d₁ j) ⟶ ⨁ i, 𝒪(-d₀ i)` on `projectiveSpace k n` induced by a
homogeneous linear map `φ : S^q →ₗ[S] S^p`. -/
def sheafMatrixMap {k : Type u} [Field k] {n p q : ℕ}
    {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ}
    (φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k))
    (hφ : IsHomogMap d₁ d₀ φ) :
    (⨁ fun j : Fin q ↦ twisting k n (-(d₁ j : ℤ))) ⟶
      (⨁ fun i : Fin p ↦ twisting k n (-(d₀ i : ℤ))) :=
  biproduct.matrix fun j i ↦
    twistingEntryHom k n (d₁ j) (d₀ i) (φ (Pi.single j 1) i)
      (isHomogMap_eq_zero hφ j i) (isHomogMap_isHomog hφ j i)

@[simp]
lemma sheafMatrixMap_ι_π {k : Type u} [Field k] {n p q : ℕ}
    {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ}
    (φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k))
    (hφ : IsHomogMap d₁ d₀ φ) (j : Fin q) (i : Fin p) :
    biproduct.ι (fun r : Fin q ↦ twisting k n (-(d₁ r : ℤ))) j ≫
      sheafMatrixMap φ hφ ≫
        biproduct.π (fun r : Fin p ↦ twisting k n (-(d₀ r : ℤ))) i =
      twistingEntryHom k n (d₁ j) (d₀ i) (φ (Pi.single j 1) i)
        (isHomogMap_eq_zero hφ j i) (isHomogMap_isHomog hφ j i) := by
  simp only [sheafMatrixMap, biproduct.matrix_π, biproduct.ι_desc]

lemma sheafMatrixMap_eq_zero {k : Type u} [Field k] {n p q : ℕ}
    {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ}
    {φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k)}
    (hφ : IsHomogMap d₁ d₀ φ) (h0 : φ = 0) :
    sheafMatrixMap φ hφ = 0 := by
  refine biproduct.hom_ext' _ _ fun j ↦ biproduct.hom_ext _ _ fun i ↦ ?_
  rw [Category.assoc, sheafMatrixMap_ι_π, comp_zero, zero_comp]
  exact optMulTwistingHom_eq_zero (botHomIdeal k n).quotientGrading (d₁ j) (d₀ i) _
    (fun hlt ↦ by rw [isHomogMap_eq_zero hφ j i hlt, map_zero]) _
    (by rw [h0, LinearMap.zero_apply, Pi.zero_apply, map_zero])

lemma isHomogMap_comp {k : Type u} [Field k] {m p q s : ℕ}
    {d₂ : Fin s → ℕ} {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ}
    {φ : (Fin q → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
      (Fin p → MvPolynomial (Fin m) k)}
    {ψ : (Fin s → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
      (Fin q → MvPolynomial (Fin m) k)}
    (hφ : IsHomogMap d₁ d₀ φ) (hψ : IsHomogMap d₂ d₁ ψ) :
    IsHomogMap d₂ d₀ (φ.comp ψ) :=
  fun j ↦ isHomogMap_apply hφ (hψ j)

lemma sheafMatrixMap_comp {k : Type u} [Field k] {n p q s : ℕ}
    {d₂ : Fin s → ℕ} {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ}
    {φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k)}
    {ψ : (Fin s → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin q → MvPolynomial (Fin (n + 1)) k)}
    (hφ : IsHomogMap d₁ d₀ φ) (hψ : IsHomogMap d₂ d₁ ψ) :
    sheafMatrixMap ψ hψ ≫ sheafMatrixMap φ hφ =
      sheafMatrixMap (φ.comp ψ) (isHomogMap_comp hφ hψ) := by
  refine biproduct.hom_ext' _ _ fun j ↦ biproduct.hom_ext _ _ fun i ↦ ?_
  rw [Category.assoc, Category.assoc, Category.assoc, sheafMatrixMap_ι_π]
  have hlhs : biproduct.ι (fun r : Fin s ↦ twisting k n (-(d₂ r : ℤ))) j ≫
      sheafMatrixMap ψ hψ ≫ sheafMatrixMap φ hφ ≫
        biproduct.π (fun r : Fin p ↦ twisting k n (-(d₀ r : ℤ))) i =
      ∑ r : Fin q,
        twistingEntryHom k n (d₂ j) (d₁ r) (ψ (Pi.single j 1) r)
          (isHomogMap_eq_zero hψ j r) (isHomogMap_isHomog hψ j r) ≫
          twistingEntryHom k n (d₁ r) (d₀ i) (φ (Pi.single r 1) i)
            (isHomogMap_eq_zero hφ r i) (isHomogMap_isHomog hφ r i) := by
    simp only [sheafMatrixMap, biproduct.matrix_π, biproduct.ι_matrix_assoc, biproduct.lift_desc]
  rw [hlhs]
  have hcomp_entry : (φ.comp ψ) (Pi.single j 1) i =
      ∑ r : Fin q, φ (Pi.single r 1) i * ψ (Pi.single j 1) r := by
    have hψsum : ψ (Pi.single j 1) =
        ∑ r : Fin q, ψ (Pi.single j 1) r • Pi.single r (1 : MvPolynomial (Fin (n + 1)) k) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [LinearMap.comp_apply, hψsum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact sum_optMulTwistingHom_comp (botHomIdeal k n).quotientGrading (d₂ j) (d₀ i) d₁
    (fun r ↦ Ideal.Quotient.mk (botHomIdeal k n).toIdeal (ψ (Pi.single j 1) r))
    (fun r ↦ Ideal.Quotient.mk (botHomIdeal k n).toIdeal (φ (Pi.single r 1) i))
    (Ideal.Quotient.mk (botHomIdeal k n).toIdeal ((φ.comp ψ) (Pi.single j 1) i))
    (fun r hlt ↦ by rw [isHomogMap_eq_zero hψ j r hlt, map_zero]) _
    (fun r hlt ↦ by rw [isHomogMap_eq_zero hφ r i hlt, map_zero]) _
    (fun hlt ↦ by rw [isHomogMap_eq_zero (isHomogMap_comp hφ hψ) j i hlt, map_zero]) _
    (by rw [hcomp_entry, map_sum]; exact Finset.sum_congr rfl fun r _ ↦ map_mul _ _ _)

/-- Additive equivalence identifying `Γ(⨁ j, 𝒪(-d j), D₊(Zₗ))` with
`Fin p → MvPolynomial (Fin n) k`. -/
def chartBiproductEquiv (k : Type u) [Field k] {n p : ℕ} (d : Fin p → ℕ)
    (l : Fin (n + 1)) :
    Γ(⨁ fun i : Fin p ↦ twisting k n (-(d i : ℤ)), projectiveSpaceBasicOpen k n l) ≃+
      (Fin p → MvPolynomial (Fin n) k) :=
  (biproductSectionsEquiv (fun i : Fin p ↦ twisting k n (-(d i : ℤ)))
    (projectiveSpaceBasicOpen k n l)).toAddEquiv.trans
    (AddEquiv.piCongrRight fun i ↦
      ((Proj.twistingSheaf.chartSectionsLinearEquiv (-(d i : ℤ)) (projVar k n l)
        ((botHomIdeal k n).mk_X_mem_quotientGrading l)
        (Proj.basicOpen (botHomIdeal k n).quotientGrading (projVar k n l))
        le_rfl).symm.toAddEquiv).trans (chartRingEquiv k n l).toAddEquiv)

@[simp]
lemma chartBiproductEquiv_apply (k : Type u) [Field k] {n p : ℕ} (d : Fin p → ℕ)
    (l : Fin (n + 1))
    (s : Γ(⨁ fun i : Fin p ↦ twisting k n (-(d i : ℤ)), projectiveSpaceBasicOpen k n l))
    (i : Fin p) :
    chartBiproductEquiv k d l s i =
      chartRingEquiv k n l
        ((Proj.twistingSheaf.chartSectionsLinearEquiv (-(d i : ℤ)) (projVar k n l)
          ((botHomIdeal k n).mk_X_mem_quotientGrading l)
          (Proj.basicOpen (botHomIdeal k n).quotientGrading (projVar k n l))
          le_rfl).symm
          (biproductSectionsEquiv (fun r : Fin p ↦ twisting k n (-(d r : ℤ)))
            (projectiveSpaceBasicOpen k n l) s i)) :=
  rfl

lemma chartBiproductEquiv_sheafMatrixMap {k : Type u} [Field k] {n p q : ℕ}
    {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ} (l : Fin (n + 1))
    (φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k))
    (hφ : IsHomogMap d₁ d₀ φ)
    (s : Γ(⨁ fun j : Fin q ↦ twisting k n (-(d₁ j : ℤ)), projectiveSpaceBasicOpen k n l)) :
    chartBiproductEquiv k d₀ l ((sheafMatrixMap φ hφ).app (projectiveSpaceBasicOpen k n l) s) =
      dehomLinearMap l φ (chartBiproductEquiv k d₁ l s) := by
  funext i
  have hsec : biproductSectionsEquiv (fun r : Fin p ↦ twisting k n (-(d₀ r : ℤ)))
      (projectiveSpaceBasicOpen k n l)
      ((sheafMatrixMap φ hφ).app (projectiveSpaceBasicOpen k n l) s) i =
      ∑ j : Fin q, (twistingEntryHom k n (d₁ j) (d₀ i) (φ (Pi.single j 1) i)
        (isHomogMap_eq_zero hφ j i) (isHomogMap_isHomog hφ j i)).app
          (projectiveSpaceBasicOpen k n l)
          (biproductSectionsEquiv (fun r : Fin q ↦ twisting k n (-(d₁ r : ℤ)))
            (projectiveSpaceBasicOpen k n l) s j) :=
    biproductSectionsEquiv_matrix
      (fun j : Fin q ↦ twisting k n (-(d₁ j : ℤ)))
      (fun i : Fin p ↦ twisting k n (-(d₀ i : ℤ)))
      (fun j i ↦ twistingEntryHom k n (d₁ j) (d₀ i)
        (φ (Pi.single j 1) i) (isHomogMap_eq_zero hφ j i) (isHomogMap_isHomog hφ j i))
      (projectiveSpaceBasicOpen k n l) s i
  have hstep1 : chartBiproductEquiv k d₀ l
        ((sheafMatrixMap φ hφ).app (projectiveSpaceBasicOpen k n l) s) i =
      chartRingEquiv k n l
        ((Proj.twistingSheaf.chartSectionsLinearEquiv (-(d₀ i : ℤ)) (projVar k n l)
          ((botHomIdeal k n).mk_X_mem_quotientGrading l)
          (Proj.basicOpen (botHomIdeal k n).quotientGrading (projVar k n l)) le_rfl).symm
          (∑ j : Fin q, (twistingEntryHom k n (d₁ j) (d₀ i) (φ (Pi.single j 1) i)
            (isHomogMap_eq_zero hφ j i) (isHomogMap_isHomog hφ j i)).app
              (projectiveSpaceBasicOpen k n l)
              (biproductSectionsEquiv (fun r : Fin q ↦ twisting k n (-(d₁ r : ℤ)))
                (projectiveSpaceBasicOpen k n l) s j))) :=
    congrArg (fun u ↦ chartRingEquiv k n l
      ((Proj.twistingSheaf.chartSectionsLinearEquiv (-(d₀ i : ℤ)) (projVar k n l)
        ((botHomIdeal k n).mk_X_mem_quotientGrading l)
        (Proj.basicOpen (botHomIdeal k n).quotientGrading (projVar k n l)) le_rfl).symm u)) hsec
  have hstep2 := optMulTwistingHom_chart_sum (botHomIdeal k n).quotientGrading
    ((botHomIdeal k n).mk_X_mem_quotientGrading l) d₁ (d₀ i) (chartRingEquiv k n l)
    (fun j ↦ Ideal.Quotient.mk (botHomIdeal k n).toIdeal (φ (Pi.single j 1) i))
    (fun j hlt ↦ by rw [isHomogMap_eq_zero hφ j i hlt, map_zero])
    (fun j _ ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (isHomogMap_isHomog hφ j i)))
    (fun j ↦ biproductSectionsEquiv (fun r : Fin q ↦ twisting k n (-(d₁ r : ℤ)))
      (projectiveSpaceBasicOpen k n l) s j)
  refine (hstep1.trans hstep2).trans
    ((Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (dehomLinearMap_apply l φ (chartBiproductEquiv k d₁ l s) i).symm)
  refine congrArg (· * chartBiproductEquiv k d₁ l s j) ?_
  by_cases hle : d₀ i ≤ d₁ j
  · simp only [hle, ↓reduceDIte]
    refine (congrArg (chartRingEquiv k n l)
      (chartRingEquiv_symm_dehomogenize k n l (isHomogMap_isHomog hφ j i)).symm).trans ?_
    exact (chartRingEquiv k n l).apply_symm_apply _
  · simp only [hle, ↓reduceDIte, isHomogMap_eq_zero hφ j i (by omega), map_zero]
    exact map_zero (chartRingEquiv k n l)


/-! #### Affine-cover reflection of `Mono`, `Epi`, and `ShortComplex.Exact` -/

lemma mono_of_injective_on_affine_cover {X : Scheme.{u}} {ι : Type*}
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hinj : ∀ i, Function.Injective (φ.app (U i))) : Mono φ := by
  have hK : IsZero (kernel φ) := by
    rw [Scheme.Modules.isZero_iff_of_iSup_eq_top U hcov]
    intro i
    let _ : IsOpenImmersion (hU i).fromSpec := (hU i).isOpenImmersion_fromSpec
    let F := Scheme.Modules.restrictFunctor (hU i).fromSpec
    have hΓinj : Function.Injective ((moduleSpecΓFunctor.map (F.map φ)).hom) := by
      intro x y hxy
      let x' : Γ(M.restrict (hU i).fromSpec, ⊤) := x
      let y' : Γ(M.restrict (hU i).fromSpec, ⊤) := y
      change x' = y'
      apply (M.fromSpecSectionsEquiv (hU i)).symm.injective
      apply hinj i
      apply (N.fromSpecSectionsEquiv (hU i)).injective
      rw [← Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality,
        ← Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact hxy
    have hMonoΓ : Mono (moduleSpecΓFunctor.map (F.map φ)) :=
      (ModuleCat.mono_iff_injective _).mpr hΓinj
    have hmonoSpec : Mono (F.map φ) := by
      have e : tilde.map (moduleSpecΓFunctor.map (F.map φ)) ≫
            (N.restrict (hU i).fromSpec).fromTildeΓ =
          (M.restrict (hU i).fromSpec).fromTildeΓ ≫ F.map φ :=
        (tilde.adjunction (R := Γ(X, U i))).counit.naturality (F.map φ)
      let eM := @asIso _ _ _ _ _ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent
        (M.restrict (hU i).fromSpec))
      let eN := @asIso _ _ _ _ _ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent
        (N.restrict (hU i).fromSpec))
      have hMonoTilde : Mono (tilde.map (moduleSpecΓFunctor.map (F.map φ))) :=
        (tilde.functor Γ(X, U i)).map_mono (moduleSpecΓFunctor.map (F.map φ))
      have hMonoComp : Mono (eM.hom ≫ F.map φ) := by
        change Mono ((M.restrict (hU i).fromSpec).fromTildeΓ ≫ F.map φ)
        rw [← e]
        exact mono_comp' hMonoTilde (IsIso.mono_of_iso eN.hom)
      have h2 : Mono (eM.inv ≫ eM.hom ≫ F.map φ) :=
        mono_comp' (IsIso.mono_of_iso eM.inv) hMonoComp
      rwa [Iso.inv_hom_id_assoc] at h2
    have hkerSpec : IsZero (kernel (F.map φ)) :=
      Limits.isZero_kernel_of_mono (F.map φ)
    have hkerF : IsZero (F.obj (kernel φ)) :=
      hkerSpec.of_iso (PreservesKernel.iso F φ)
    have hcomp :=
      (Scheme.Modules.restrictFunctorComp (hU i).isoSpec.hom (hU i).fromSpec).app (kernel φ)
    have hcongr :=
      (Scheme.Modules.restrictFunctorCongr (hU i).isoSpec_hom_fromSpec).app (kernel φ)
    exact ((Scheme.Modules.restrictFunctor (hU i).isoSpec.hom).map_isZero hkerF).of_iso
      (hcongr.symm ≪≫ hcomp)
  exact Preadditive.mono_of_kernel_zero (hK.eq_of_src _ _)

lemma epi_of_surj_on_affine_cover {X : Scheme.{u}} {ι : Type*}
    {M N : X.Modules} [N.IsQuasicoherent] (φ : M ⟶ N)
    (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hsurj : ∀ i, Function.Surjective (φ.app (U i))) : Epi φ := by
  have hC : IsZero (cokernel φ) := by
    rw [Scheme.Modules.isZero_iff_of_iSup_eq_top U hcov]
    intro i
    let _ : IsOpenImmersion (hU i).fromSpec := (hU i).isOpenImmersion_fromSpec
    let F := Scheme.Modules.restrictFunctor (hU i).fromSpec
    have hΓsurj : Function.Surjective ((moduleSpecΓFunctor.map (F.map φ)).hom) := by
      intro y
      let y' : Γ(N.restrict (hU i).fromSpec, ⊤) := y
      obtain ⟨x, hx⟩ := hsurj i ((N.fromSpecSectionsEquiv (hU i)).symm y')
      refine ⟨M.fromSpecSectionsEquiv (hU i) x, ?_⟩
      change (F.map φ).app ⊤ (M.fromSpecSectionsEquiv (hU i) x) = y'
      rw [Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality, hx, LinearEquiv.apply_symm_apply]
    have hEpiΓ : Epi (moduleSpecΓFunctor.map (F.map φ)) :=
      (ModuleCat.epi_iff_surjective _).mpr hΓsurj
    have hepiSpec : Epi (F.map φ) := by
      have e : tilde.map (moduleSpecΓFunctor.map (F.map φ)) ≫
            (N.restrict (hU i).fromSpec).fromTildeΓ =
          (M.restrict (hU i).fromSpec).fromTildeΓ ≫ F.map φ :=
        (tilde.adjunction (R := Γ(X, U i))).counit.naturality (F.map φ)
      let eN := @asIso _ _ _ _ _ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent
        (N.restrict (hU i).fromSpec))
      have hEpiTilde : Epi (tilde.map (moduleSpecΓFunctor.map (F.map φ))) :=
        (tilde.functor Γ(X, U i)).map_epi (moduleSpecΓFunctor.map (F.map φ))
      have hEpiComp : Epi ((M.restrict (hU i).fromSpec).fromTildeΓ ≫ F.map φ) := by
        rw [← e]
        exact epi_comp' hEpiTilde (IsIso.epi_of_iso eN.hom)
      exact epi_of_epi (M.restrict (hU i).fromSpec).fromTildeΓ (F.map φ)
    have hcokSpec : IsZero (cokernel (F.map φ)) :=
      Limits.isZero_cokernel_of_epi (F.map φ)
    have hcokF : IsZero (F.obj (cokernel φ)) :=
      hcokSpec.of_iso (PreservesCokernel.iso F φ)
    have hcomp :=
      (Scheme.Modules.restrictFunctorComp (hU i).isoSpec.hom (hU i).fromSpec).app (cokernel φ)
    have hcongr :=
      (Scheme.Modules.restrictFunctorCongr (hU i).isoSpec_hom_fromSpec).app (cokernel φ)
    exact ((Scheme.Modules.restrictFunctor (hU i).isoSpec.hom).map_isZero hcokF).of_iso
      (hcongr.symm ≪≫ hcomp)
  exact Preadditive.epi_of_cokernel_zero (hC.eq_of_tgt _ _)

lemma exact_of_exact_on_affine_cover {X : Scheme.{u}} {ι : Type*}
    (S : ShortComplex X.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hex : ∀ i (y : Γ(S.X₂, U i)), S.g.app (U i) y = 0 →
      ∃ x : Γ(S.X₁, U i), S.f.app (U i) x = y) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Scheme.Modules.isZero_iff_of_iSup_eq_top U hcov]
  intro i
  let _ : IsOpenImmersion (hU i).fromSpec := (hU i).isOpenImmersion_fromSpec
  let F := Scheme.Modules.restrictFunctor (hU i).fromSpec
  let SΓ : ShortComplex (ModuleCat.{u} Γ(X, U i)) :=
    (S.map F).map (moduleSpecΓFunctor (R := Γ(X, U i)))
  have hSΓ : SΓ.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    let y' : Γ(S.X₂.restrict (hU i).fromSpec, ⊤) := y
    have hy' : S.g.app (U i) ((S.X₂.fromSpecSectionsEquiv (hU i)).symm y') = 0 := by
      apply (S.X₃.fromSpecSectionsEquiv (hU i)).injective
      rw [map_zero, ← Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality,
        LinearEquiv.apply_symm_apply]
      exact hy
    obtain ⟨x, hx⟩ := hex i _ hy'
    refine ⟨S.X₁.fromSpecSectionsEquiv (hU i) x, ?_⟩
    change (F.map S.f).app ⊤ (S.X₁.fromSpecSectionsEquiv (hU i) x) = y'
    rw [Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality, hx, LinearEquiv.apply_symm_apply]
  have hTilde : (SΓ.map (tilde.functor Γ(X, U i))).Exact :=
    ShortComplex.Exact.map hSΓ (tilde.functor Γ(X, U i))
  let e₁ := @asIso _ _ _ _ _ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent
    (S.X₁.restrict (hU i).fromSpec))
  let e₂ := @asIso _ _ _ _ _ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent
    (S.X₂.restrict (hU i).fromSpec))
  let e₃ := @asIso _ _ _ _ _ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent
    (S.X₃.restrict (hU i).fromSpec))
  let eIso : SΓ.map (tilde.functor Γ(X, U i)) ≅ S.map F :=
    ShortComplex.isoMk e₁ e₂ e₃
      ((tilde.adjunction (R := Γ(X, U i))).counit.naturality (F.map S.f)).symm
      ((tilde.adjunction (R := Γ(X, U i))).counit.naturality (F.map S.g)).symm
  have hSF : (S.map F).Exact := (ShortComplex.exact_iff_of_iso eIso).mp hTilde
  have hzeroF : IsZero (F.obj S.homology) :=
    ((ShortComplex.exact_iff_isZero_homology (S.map F)).mp hSF).of_iso (S.mapHomologyIso F).symm
  have hcomp :=
    (Scheme.Modules.restrictFunctorComp (hU i).isoSpec.hom (hU i).fromSpec).app S.homology
  have hcongr :=
    (Scheme.Modules.restrictFunctorCongr (hU i).isoSpec_hom_fromSpec).app S.homology
  exact ((Scheme.Modules.restrictFunctor (hU i).isoSpec.hom).map_isZero hzeroF).of_iso
    (hcongr.symm ≪≫ hcomp)

/-! #### Coordinate ratios on standard charts -/

/-- The coordinate ratio `X_l / X_j` as a regular function on the standard chart `D₊(X_j)`. -/
def coordRatio (k : Type u) [Field k] (n : ℕ) (j l : Fin (n + 1)) :
    Γ(projectiveSpace k n, projectiveSpaceBasicOpen k n j) :=
  Proj.awayToSection (botHomIdeal k n).quotientGrading (projVar k n j)
    (Away.mk (botHomIdeal k n).quotientGrading ((botHomIdeal k n).mk_X_mem_quotientGrading j) 1
      (projVar k n l)
      (by
        rw [one_smul]
        exact (botHomIdeal k n).mk_X_mem_quotientGrading l))

lemma val_coordRatio_apply (k : Type u) [Field k] (n : ℕ) (j l : Fin (n + 1))
    (x : Proj.basicOpen (botHomIdeal k n).quotientGrading (projVar k n j)) :
    (((coordRatio k n j l :
      Γ(Proj (botHomIdeal k n).quotientGrading,
        Proj.basicOpen (botHomIdeal k n).quotientGrading (projVar k n j))).1 x)).val =
      Localization.mk (projVar k n l) ⟨projVar k n j, x.2⟩ := by
  simpa only [coordRatio, pow_one] using
    Proj.val_awayToSection_mk_apply ((botHomIdeal k n).mk_X_mem_quotientGrading j) 1
      (projVar k n l)
      (by
        rw [one_smul]
        exact (botHomIdeal k n).mk_X_mem_quotientGrading l) x

lemma basicOpen_coordRatio (k : Type u) [Field k] (n : ℕ) (j l : Fin (n + 1)) :
    (projectiveSpace k n).basicOpen (coordRatio k n j l) =
      projectiveSpaceBasicOpen k n j ⊓ projectiveSpaceBasicOpen k n l := by
  let f : Γ(Proj (botHomIdeal k n).quotientGrading,
      Proj.basicOpen (botHomIdeal k n).quotientGrading (projVar k n j)) :=
    coordRatio k n j l
  change (Proj (botHomIdeal k n).quotientGrading).basicOpen f =
    Proj.basicOpen (botHomIdeal k n).quotientGrading (projVar k n j) ⊓
      Proj.basicOpen (botHomIdeal k n).quotientGrading (projVar k n l)
  rw [show f = Proj.awayToSection (botHomIdeal k n).quotientGrading (projVar k n j)
    (Away.mk (botHomIdeal k n).quotientGrading ((botHomIdeal k n).mk_X_mem_quotientGrading j) 1
      (projVar k n l)
      (by
        rw [one_smul]
        exact (botHomIdeal k n).mk_X_mem_quotientGrading l)) from rfl,
    Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]

@[simp] lemma coordRatio_self (k : Type u) [Field k] (n : ℕ) (j : Fin (n + 1)) :
    coordRatio k n j j = 1 := by
  refine Subtype.ext <| funext fun x ↦ HomogeneousLocalization.val_injective _ ?_
  exact (val_coordRatio_apply k n j j x).trans
    ((Localization.mk_self ⟨projVar k n j, x.2⟩).trans HomogeneousLocalization.val_one.symm)

lemma coordRatio_mul_eq (k : Type u) [Field k] (n : ℕ) (j l i : Fin (n + 1))
    (W : (projectiveSpace k n).Opens)
    (hj : W ≤ projectiveSpaceBasicOpen k n j) (hl : W ≤ projectiveSpaceBasicOpen k n l) :
    (projectiveSpace k n).presheaf.map (homOfLE hj).op (coordRatio k n j l) *
        (projectiveSpace k n).presheaf.map (homOfLE hl).op (coordRatio k n l i) =
      (projectiveSpace k n).presheaf.map (homOfLE hj).op (coordRatio k n j i) := by
  refine Subtype.ext <| funext fun x ↦ HomogeneousLocalization.val_injective _ ?_
  calc (((projectiveSpace k n).presheaf.map (homOfLE hj).op (coordRatio k n j l) *
          (projectiveSpace k n).presheaf.map (homOfLE hl).op (coordRatio k n l i)).1 x).val
    _ = (((coordRatio k n j l :
          Γ(Proj (botHomIdeal k n).quotientGrading,
            Proj.basicOpen (botHomIdeal k n).quotientGrading (projVar k n j))).1
          ⟨x.1, hj x.2⟩)).val *
        (((coordRatio k n l i :
          Γ(Proj (botHomIdeal k n).quotientGrading,
            Proj.basicOpen (botHomIdeal k n).quotientGrading (projVar k n l))).1
          ⟨x.1, hl x.2⟩)).val := HomogeneousLocalization.val_mul _ _
    _ = Localization.mk (projVar k n l) ⟨projVar k n j, hj x.2⟩ *
        Localization.mk (projVar k n i) ⟨projVar k n l, hl x.2⟩ :=
      congrArg₂ (· * ·) (val_coordRatio_apply k n j l ⟨x.1, hj x.2⟩)
        (val_coordRatio_apply k n l i ⟨x.1, hl x.2⟩)
    _ = Localization.mk (projVar k n i) ⟨projVar k n j, hj x.2⟩ := by
      rw [Localization.mk_mul]
      apply Localization.mk_eq_mk_iff.mpr
      apply Localization.r_of_eq
      exact (mul_assoc (projVar k n j) (projVar k n l) (projVar k n i)).symm
    _ = (((projectiveSpace k n).presheaf.map (homOfLE hj).op (coordRatio k n j i)).1 x).val :=
      (val_coordRatio_apply k n j i ⟨x.1, hj x.2⟩).symm

lemma coordRatio_mul_symm (k : Type u) [Field k] (n : ℕ) (j l : Fin (n + 1))
    (W : (projectiveSpace k n).Opens)
    (hj : W ≤ projectiveSpaceBasicOpen k n j) (hl : W ≤ projectiveSpaceBasicOpen k n l) :
    (projectiveSpace k n).presheaf.map (homOfLE hj).op (coordRatio k n j l) *
        (projectiveSpace k n).presheaf.map (homOfLE hl).op (coordRatio k n l j) = 1 := by
  rw [coordRatio_mul_eq k n j l j W hj hl, coordRatio_self, map_one]

end ProjectiveSpaceSyzygy

end AlgebraicGeometry
