module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarTwistingMap

import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

/-!
# Serre's Theorem A and Twisting-Sheaf Free Resolutions on Projective Space

This module proves:
1. Serre's Theorem A (`AlgebraicGeometry.exists_epi_twistingDirectSum_const`): every finite-type
   quasi-coherent sheaf on `projectiveSpace k n` is a quotient of `⨁ (_ : Fin p), 𝒪(-N₀)`.
2. Global homogeneous polynomial matrix presentation
   (`AlgebraicGeometry.exists_polyMatrix_presentation`).
3. Finite twisting-sheaf free resolutions (`AlgebraicGeometry.exists_twistingFreeRes`).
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

private instance instIsQuasicoherentTwisting (k : Type u) [Field k] (n : ℕ) (d : ℤ) :
    (twisting k n d).IsQuasicoherent :=
  Proj.isQuasicoherent_twistingSheaf (botHomIdeal k n).quotientGrading d

private def chartGen (k : Type u) [Field k] (n : ℕ) (d : ℤ) (i : Fin (n + 1))
    (W : (projectiveSpace k n).Opens) (hW : W ≤ projectiveSpaceBasicOpen k n i) :
    Γ(twisting k n d, W) :=
  Proj.twistingSheaf.chartGenerator d (projVar k n i)
    ((botHomIdeal k n).mk_X_mem_quotientGrading i) W hW

private def chartEquiv (k : Type u) [Field k] (n : ℕ) (d : ℤ) (i : Fin (n + 1))
    (W : (projectiveSpace k n).Opens) (hW : W ≤ projectiveSpaceBasicOpen k n i) :
    Γ(projectiveSpace k n, W) ≃ₗ[Γ(projectiveSpace k n, W)] Γ(twisting k n d, W) :=
  Proj.twistingSheaf.chartSectionsLinearEquiv d (projVar k n i)
    ((botHomIdeal k n).mk_X_mem_quotientGrading i) W hW

private lemma chartEquiv_apply {k : Type u} [Field k] {n : ℕ} (d : ℤ) (i : Fin (n + 1))
    (W : (projectiveSpace k n).Opens) (hW : W ≤ projectiveSpaceBasicOpen k n i)
    (a : Γ(projectiveSpace k n, W)) :
    chartEquiv k n d i W hW a = a • chartGen k n d i W hW :=
  Proj.twistingSheaf.chartSectionsLinearEquiv_apply d (projVar k n i)
    ((botHomIdeal k n).mk_X_mem_quotientGrading i) W hW a

private def projVal {k : Type u} [Field k] {n : ℕ} {W : (projectiveSpace k n).Opens}
    (a : Γ(projectiveSpace k n, W)) (x : W) :
    Localization (@Ideal.primeCompl _ _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) :=
  (a.1 x).val

private def twistingVal {k : Type u} [Field k] {n : ℕ} {d : ℤ} {W : (projectiveSpace k n).Opens}
    (s : Γ(twisting k n d, W)) (x : W) :
    Localization (@Ideal.primeCompl _ _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) :=
  s.1 x

private lemma twisting_ext {k : Type u} [Field k] {n : ℕ} {d : ℤ}
    {W : (projectiveSpace k n).Opens} {s t : Γ(twisting k n d, W)}
    (h : ∀ x : W, twistingVal s x = twistingVal t x) : s = t :=
  Proj.twistingSheaf.ext h

private lemma proj_ext {k : Type u} [Field k] {n : ℕ}
    {W : (projectiveSpace k n).Opens} {a b : Γ(projectiveSpace k n, W)}
    (h : ∀ x : W, projVal a x = projVal b x) : a = b :=
  Subtype.ext <| funext fun x ↦ HomogeneousLocalization.val_injective _ (h x)

private lemma twisting_res_apply {k : Type u} [Field k] {n : ℕ} {d : ℤ}
    {W V : (projectiveSpace k n).Opens} (i : V ⟶ W) (s : Γ(twisting k n d, W)) (x : V) :
    twistingVal ((twisting k n d).presheaf.map i.op s) x = twistingVal s ⟨x.1, i.le x.2⟩ :=
  rfl

private lemma twisting_smul_apply {k : Type u} [Field k] {n : ℕ} {d : ℤ}
    {W : (projectiveSpace k n).Opens} (r : Γ(projectiveSpace k n, W))
    (s : Γ(twisting k n d, W)) (x : W) :
    twistingVal (r • s) x = projVal r x * twistingVal s x :=
  rfl

private lemma chartGen_apply {k : Type u} [Field k] {n : ℕ} (d : ℤ) (i : Fin (n + 1))
    (W : (projectiveSpace k n).Opens) (hW : W ≤ projectiveSpaceBasicOpen k n i) (x : W) :
    twistingVal (chartGen k n d i W hW) x =
      Localization.mk (projVar k n i ^ d.toNat)
        ⟨projVar k n i ^ (-d).toNat, fun h ↦ hW x.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ :=
  Proj.twistingSheaf.chartGenerator_apply d (projVar k n i)
    ((botHomIdeal k n).mk_X_mem_quotientGrading i) W hW x

private lemma chartEquiv_symm_val {k : Type u} [Field k] {n : ℕ} (d : ℤ) (i : Fin (n + 1))
    (W : (projectiveSpace k n).Opens) (hW : W ≤ projectiveSpaceBasicOpen k n i)
    (s : Γ(twisting k n d, W)) (x : W) :
    projVal ((chartEquiv k n d i W hW).symm s) x =
      twistingVal s x * twistingVal (chartGen k n (-d) i W hW) x :=
  Proj.twistingSheaf.chartSectionsLinearEquiv_symm_apply_val d (projVar k n i)
    ((botHomIdeal k n).mk_X_mem_quotientGrading i) W hW s x

private lemma proj_res_apply_val {k : Type u} [Field k] {n : ℕ}
    {W V : (projectiveSpace k n).Opens} (i : V ⟶ W) (a : Γ(projectiveSpace k n, W)) (x : V) :
    projVal ((projectiveSpace k n).presheaf.map i.op a) x = projVal a ⟨x.1, i.le x.2⟩ :=
  rfl

private lemma proj_mul_apply_val {k : Type u} [Field k] {n : ℕ}
    {W : (projectiveSpace k n).Opens} (a b : Γ(projectiveSpace k n, W)) (x : W) :
    projVal (a * b) x = projVal a x * projVal b x :=
  HomogeneousLocalization.val_mul (a.1 x) (b.1 x)

private lemma coordRatio_val {k : Type u} [Field k] {n : ℕ} (j l : Fin (n + 1))
    (x : projectiveSpaceBasicOpen k n j) :
    projVal (coordRatio k n j l) x = Localization.mk (projVar k n l) ⟨projVar k n j, x.2⟩ :=
  val_coordRatio_apply k n j l x

private lemma twistingConst_val {k : Type u} [Field k] {n : ℕ} {d : ℤ} {a b : ℕ}
    (h : (a : ℤ) = (b : ℤ) + d)
    (r s : MvPolynomial (Fin (n + 1)) k ⧸ (botHomIdeal k n).toIdeal)
    (hr : r ∈ (botHomIdeal k n).quotientGrading a) (hs : s ∈ (botHomIdeal k n).quotientGrading b)
    (W : (projectiveSpace k n).Opens)
    (hW : W ≤ Proj.basicOpen (botHomIdeal k n).quotientGrading s) (x : W) :
    twistingVal (Proj.twistingSheaf.const h r s hr hs W hW) x = Localization.mk r ⟨s, hW x.2⟩ :=
  Proj.twistingSheaf.const_apply h r s hr hs hW x

private lemma chartRingEquiv_symm_dehomogenize_val {k : Type u} [Field k] {n r : ℕ}
    (l : Fin (n + 1)) {f : MvPolynomial (Fin (n + 1)) k} (hf : f.IsHomogeneous r)
    (x : projectiveSpaceBasicOpen k n l) :
    projVal ((chartRingEquiv k n l).symm (TauCeti.dehomogenize l f)) x =
      Localization.mk (Ideal.Quotient.mk (botHomIdeal k n).toIdeal f)
        ⟨projVar k n l ^ r, fun h ↦ x.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ := by
  change (((chartRingEquiv k n l).symm (TauCeti.dehomogenize l f)).1 x).val = _
  rw [chartRingEquiv_symm_dehomogenize k n l hf]
  exact Proj.val_awayToSection_mk_apply
    ((botHomIdeal k n).mk_X_mem_quotientGrading l) r
    (Ideal.Quotient.mk (botHomIdeal k n).toIdeal f) _ x

private lemma twistingEntryHom_val {k : Type u} [Field k] {n d₁ d₀ : ℕ}
    (f : MvPolynomial (Fin (n + 1)) k) (hf0 : d₁ < d₀ → f = 0) (hf : f.IsHomogeneous (d₁ - d₀))
    (W : (projectiveSpace k n).Opens) (t : Γ(twisting k n (-(d₁ : ℤ)), W)) (x : W) :
    twistingVal ((twistingEntryHom k n d₁ d₀ f hf0 hf).app W t) x =
      Localization.mk (Ideal.Quotient.mk (botHomIdeal k n).toIdeal f) 1 * twistingVal t x :=
  twistingEntryHom_app_apply k n d₁ d₀ f hf0 hf W t x

private lemma hom_naturality_apply {X : Scheme.{u}} {G F : X.Modules} (β : G ⟶ F)
    {W₁ W₂ : X.Opens} (i : W₂ ⟶ W₁) (s : Γ(G, W₁)) :
    F.presheaf.map i.op (β.app W₁ s) = β.app W₂ (G.presheaf.map i.op s) :=
  (PresheafOfModules.naturality_apply β.val i.op s).symm

private lemma proj_pow_apply_val_aux {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {W : (Proj 𝒜).Opens} (a : Γ(Proj 𝒜, W)) (m : ℕ) (x : W) :
    ((a ^ m).1 x).val = (a.1 x).val ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact HomogeneousLocalization.val_one (𝒜 := 𝒜)
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HomogeneousLocalization.val_mul ((a ^ m).1 x) (a.1 x)

private lemma proj_pow_apply_val {k : Type u} [Field k] {n : ℕ}
    {W : (projectiveSpace k n).Opens} (a : Γ(projectiveSpace k n, W)) (m : ℕ) (x : W) :
    projVal (a ^ m) x = projVal a x ^ m :=
  proj_pow_apply_val_aux (botHomIdeal k n).quotientGrading a m x

private lemma optMulTwistingHom_pow_chartGenerator {A : Type u} {σ : Type*}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {f : A} (hf : f ∈ 𝒜 1) {N₀ N₁ : ℕ} (hle : N₁ ≤ N₀)
    (hr : N₁ ≤ N₀ → f ^ (N₀ - N₁) ∈ 𝒜 (N₀ - N₁)) :
    (optMulTwistingHom 𝒜 N₀ N₁ (f ^ (N₀ - N₁)) hr).app (Proj.basicOpen 𝒜 f)
      (Proj.twistingSheaf.chartGenerator (-(N₀ : ℤ)) f hf (Proj.basicOpen 𝒜 f) le_rfl) =
      Proj.twistingSheaf.chartGenerator (-(N₁ : ℤ)) f hf (Proj.basicOpen 𝒜 f) le_rfl := by
  refine Proj.twistingSheaf.ext fun (x : Proj.basicOpen 𝒜 f) ↦ ?_
  rw [optMulTwistingHom_app_apply 𝒜 N₀ N₁ (f ^ (N₀ - N₁))
      (fun hlt ↦ (Nat.not_lt_of_ge hle hlt).elim) hr,
    Proj.twistingSheaf.chartGenerator_apply, Proj.twistingSheaf.chartGenerator_apply]
  simp only [Int.neg_neg, Int.toNat_natCast,
    show (-(N₀ : ℤ)).toNat = 0 by omega, show (-(N₁ : ℤ)).toNat = 0 by omega,
    pow_zero, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change f ^ N₁ * (f ^ (N₀ - N₁) * 1) = (1 * f ^ N₀) * 1
  rw [mul_one, mul_one, one_mul, ← pow_add, Nat.add_sub_cancel' hle]

private lemma twistingEntryHom_X_pow_chartGen (k : Type u) [Field k] (n N₀ N₁ : ℕ)
    (hle : N₁ ≤ N₀) (i : Fin (n + 1)) :
    (twistingEntryHom k n N₀ N₁ (MvPolynomial.X i ^ (N₀ - N₁))
      (fun hlt ↦ (Nat.not_lt_of_ge hle hlt).elim)
      (MvPolynomial.isHomogeneous_X_pow _ _)).app (projectiveSpaceBasicOpen k n i)
      (chartGen k n (-(N₀ : ℤ)) i (projectiveSpaceBasicOpen k n i) le_rfl) =
      chartGen k n (-(N₁ : ℤ)) i (projectiveSpaceBasicOpen k n i) le_rfl := by
  have h : Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X i ^ (N₀ - N₁)) =
      projVar k n i ^ (N₀ - N₁) := map_pow _ _ _
  have hr : ∀ (_ : N₁ ≤ N₀), projVar k n i ^ (N₀ - N₁) ∈
      (botHomIdeal k n).quotientGrading (N₀ - N₁) := fun _ ↦ by
    simpa only [smul_eq_mul, mul_one] using
      SetLike.pow_mem_graded (N₀ - N₁) ((botHomIdeal k n).mk_X_mem_quotientGrading i)
  have heq : (twistingEntryHom k n N₀ N₁ (MvPolynomial.X i ^ (N₀ - N₁))
      (fun hlt ↦ (Nat.not_lt_of_ge hle hlt).elim)
      (MvPolynomial.isHomogeneous_X_pow _ _)).app (projectiveSpaceBasicOpen k n i)
      (chartGen k n (-(N₀ : ℤ)) i (projectiveSpaceBasicOpen k n i) le_rfl) =
      (optMulTwistingHom (botHomIdeal k n).quotientGrading N₀ N₁
        (projVar k n i ^ (N₀ - N₁)) hr).app (projectiveSpaceBasicOpen k n i)
        (chartGen k n (-(N₀ : ℤ)) i (projectiveSpaceBasicOpen k n i) le_rfl) := by
    refine Proj.twistingSheaf.ext fun x ↦ ?_
    refine (twistingEntryHom_app_apply k n N₀ N₁ (MvPolynomial.X i ^ (N₀ - N₁))
      (fun hlt ↦ (Nat.not_lt_of_ge hle hlt).elim) (MvPolynomial.isHomogeneous_X_pow _ _)
      (projectiveSpaceBasicOpen k n i) _ x).trans ?_
    refine Eq.trans ?_ (optMulTwistingHom_app_apply (botHomIdeal k n).quotientGrading N₀ N₁
      (projVar k n i ^ (N₀ - N₁)) (fun hlt ↦ (Nat.not_lt_of_ge hle hlt).elim) hr
      (projectiveSpaceBasicOpen k n i) _ x).symm
    exact congrArg (fun a ↦ Localization.mk a 1 * _) h
  rw [heq]
  exact optMulTwistingHom_pow_chartGenerator (botHomIdeal k n).quotientGrading
    ((botHomIdeal k n).mk_X_mem_quotientGrading i) hle hr

private lemma proj_const_rel_aux {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℤ}
    {k₁ k₂ j₁ j₂ : ℕ} {f₁ f₂ : A} (hf₁ : f₁ ∈ 𝒜 1) (hf₂ : f₂ ∈ 𝒜 1)
    (h₁ : (j₁ : ℤ) = (k₁ * 1 : ℕ) + d) (h₂ : (j₂ : ℤ) = (k₂ * 1 : ℕ) + d)
    {r₁ r₂ : A} (hr₁ : r₁ ∈ 𝒜 j₁) (hr₂ : r₂ ∈ 𝒜 j₂)
    (hs₁ : f₁ ^ k₁ ∈ 𝒜 (k₁ * 1)) (hs₂ : f₂ ^ k₂ ∈ 𝒜 (k₂ * 1))
    (hU₁ : Proj.basicOpen 𝒜 f₁ ≤ Proj.basicOpen 𝒜 (f₁ ^ k₁))
    (hU₂ : Proj.basicOpen 𝒜 f₂ ≤ Proj.basicOpen 𝒜 (f₂ ^ k₂))
    (s : Γ(Proj.twistingSheaf 𝒜 d, ⊤))
    (e₁ : (Proj.twistingSheaf 𝒜 d).presheaf.map (homOfLE le_top).op s =
      Proj.twistingSheaf.const h₁ r₁ _ hr₁ hs₁ _ hU₁)
    (e₂ : (Proj.twistingSheaf 𝒜 d).presheaf.map (homOfLE le_top).op s =
      Proj.twistingSheaf.const h₂ r₂ _ hr₂ hs₂ _ hU₂) :
    ∃ N : ℕ, (f₁ * f₂) ^ N * (f₂ ^ k₂ * r₁ - f₁ ^ k₁ * r₂) = 0 := by
  have hle := (Proj.basicOpen_mul 𝒜 f₁ f₂).le
  have e : (Proj.twistingSheaf 𝒜 d).presheaf.map (homOfLE (hle.trans inf_le_left)).op
      ((Proj.twistingSheaf 𝒜 d).presheaf.map (homOfLE le_top).op s) =
      (Proj.twistingSheaf 𝒜 d).presheaf.map (homOfLE (hle.trans inf_le_right)).op
        ((Proj.twistingSheaf 𝒜 d).presheaf.map (homOfLE le_top).op s) :=
    Proj.twistingSheaf.ext fun _ ↦ rfl
  rw [e₁, e₂, Proj.twistingSheaf.res_const, Proj.twistingSheaf.res_const,
    Proj.twistingSheaf.const_eq_const_iff (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 two_pos
      (SetLike.mul_mem_graded hf₁ hf₂))] at e
  exact e

private lemma isQuasicoherent_biproduct_fin {X : Scheme.{u}} {q : ℕ}
    (M : Fin q → X.Modules) [∀ i, (M i).IsQuasicoherent] :
    (⨁ M).IsQuasicoherent :=
  TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit
    (K := Discrete.functor M) (fun i ↦ inferInstanceAs (M i.as).IsQuasicoherent)
    (biproduct.isColimit M)

private def mkSchemeModulesHom {X : Scheme.{u}} {G F : X.Modules}
    (f : ∀ U : X.Opens, Γ(G, U) →ₗ[Γ(X, U)] Γ(F, U))
    (hnat : ∀ {U V : X.Opens} (i : V ⟶ U) (s : Γ(G, U)),
      F.presheaf.map i.op (f U s) = f V (G.presheaf.map i.op s)) : G ⟶ F :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom (X := G.val.obj U) (Y := F.val.obj U) (f U.unop)
     naturality := fun {_ _} i ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦ (hnat i.unop s).symm }⟩

/-- Gluing a morphism `𝒪(-N) ⟶ F` from chart sections `t j ∈ Γ(F, D₊(Zⱼ))` satisfying
`t_j = (Z_l / Z_j)^N • t_l` on `D₊(Zⱼ) ∩ D₊(Zₗ)`, sending each chart generator to `t i`. -/
private lemma exists_glueFromTwistingNeg (k : Type u) [Field k] (n N : ℕ)
    (F : (projectiveSpace k n).Modules)
    (t : ∀ j : Fin (n + 1), Γ(F, projectiveSpaceBasicOpen k n j))
    (hcompat : ∀ j l : Fin (n + 1),
      F.presheaf.map (homOfLE inf_le_left :
          projectiveSpaceBasicOpen k n j ⊓ projectiveSpaceBasicOpen k n l ⟶
            projectiveSpaceBasicOpen k n j).op (t j) =
        ((projectiveSpace k n).presheaf.map (homOfLE inf_le_left :
            projectiveSpaceBasicOpen k n j ⊓ projectiveSpaceBasicOpen k n l ⟶
              projectiveSpaceBasicOpen k n j).op (coordRatio k n j l) ^ N) •
          F.presheaf.map (homOfLE inf_le_right :
            projectiveSpaceBasicOpen k n j ⊓ projectiveSpaceBasicOpen k n l ⟶
              projectiveSpaceBasicOpen k n l).op (t l)) :
    ∃ φ : twisting k n (-(N : ℤ)) ⟶ F, ∀ i : Fin (n + 1),
      φ.app (projectiveSpaceBasicOpen k n i)
        (chartGen k n (-(N : ℤ)) i (projectiveSpaceBasicOpen k n i) le_rfl) = t i := by
  let U := projectiveSpaceBasicOpen k n
  let chartCoord (W : (projectiveSpace k n).Opens) (j : Fin (n + 1))
      (s : Γ(twisting k n (-(N : ℤ)), W)) : Γ(projectiveSpace k n, W ⊓ U j) :=
    (chartEquiv k n (-(N : ℤ)) j (W ⊓ U j) inf_le_right).symm
      ((twisting k n (-(N : ℤ))).presheaf.map (homOfLE inf_le_left).op s)
  have hcoord_compat (W : (projectiveSpace k n).Opens) (j l : Fin (n + 1))
      (s : Γ(twisting k n (-(N : ℤ)), W)) :
      (projectiveSpace k n).presheaf.map
            (homOfLE inf_le_left : (W ⊓ U j) ⊓ (W ⊓ U l) ⟶ W ⊓ U j).op (chartCoord W j s) *
        ((projectiveSpace k n).presheaf.map (homOfLE (inf_le_left.trans inf_le_right) :
            (W ⊓ U j) ⊓ (W ⊓ U l) ⟶ U j).op (coordRatio k n j l) ^ N) =
      (projectiveSpace k n).presheaf.map
          (homOfLE inf_le_right : (W ⊓ U j) ⊓ (W ⊓ U l) ⟶ W ⊓ U l).op (chartCoord W l s) := by
    refine proj_ext fun x ↦ ?_
    simp only [proj_mul_apply_val, proj_pow_apply_val, proj_res_apply_val]
    simp only [U, chartCoord, chartEquiv_symm_val, twisting_res_apply, chartGen_apply,
      Int.neg_neg, Int.toNat_natCast, show (-(N : ℤ)).toNat = 0 by omega, pow_zero,
      coordRatio_val]
    rw [mul_assoc, Localization.mk_pow, Localization.mk_mul]
    congr 1
    apply Localization.mk_eq_mk_iff.mpr
    apply Localization.r_of_eq
    change 1 * (projVar k n j ^ N * projVar k n l ^ N) =
      (1 * projVar k n j ^ N) * projVar k n l ^ N
    ring
  have hpiece (W : (projectiveSpace k n).Opens) (s : Γ(twisting k n (-(N : ℤ)), W)) :
      ∃! y : Γ(F, W), ∀ j : Fin (n + 1),
        F.presheaf.map (homOfLE inf_le_left : W ⊓ U j ⟶ W).op y =
          chartCoord W j s • F.presheaf.map (homOfLE inf_le_right : W ⊓ U j ⟶ U j).op (t j) := by
    refine TopCat.Sheaf.existsUnique_gluing'
      (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (projectiveSpace k n))
      (fun j ↦ W ⊓ U j) W (fun j ↦ homOfLE inf_le_left)
      (by rw [← inf_iSup_eq, iSup_projectiveSpaceBasicOpen, inf_top_eq])
      (fun j ↦ chartCoord W j s • F.presheaf.map (homOfLE inf_le_right).op (t j)) ?_
    intro j l
    change F.presheaf.map (homOfLE inf_le_left : (W ⊓ U j) ⊓ (W ⊓ U l) ⟶ W ⊓ U j).op _ =
      F.presheaf.map (homOfLE inf_le_right : (W ⊓ U j) ⊓ (W ⊓ U l) ⟶ W ⊓ U l).op _
    rw [F.map_smul, F.map_smul]
    have hcomp := congrArg (F.presheaf.map (homOfLE (by
      exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) :
        (W ⊓ U j) ⊓ (W ⊓ U l) ≤ U j ⊓ U l)).op) (hcompat j l)
    rw [F.map_smul, map_pow] at hcomp
    simp only [← Functor.map_comp_apply, ← op_comp, homOfLE_comp] at hcomp ⊢
    rw [hcomp, smul_smul, hcoord_compat W j l s]
  let mapSec (W : (projectiveSpace k n).Opens) (s : Γ(twisting k n (-(N : ℤ)), W)) : Γ(F, W) :=
    (hpiece W s).choose
  have hmapSec_spec (W : (projectiveSpace k n).Opens) (s : Γ(twisting k n (-(N : ℤ)), W))
      (j : Fin (n + 1)) :
      F.presheaf.map (homOfLE inf_le_left : W ⊓ U j ⟶ W).op (mapSec W s) =
        chartCoord W j s • F.presheaf.map (homOfLE inf_le_right : W ⊓ U j ⟶ U j).op (t j) :=
    (hpiece W s).choose_spec.1 j
  have hmapSec_uniq (W : (projectiveSpace k n).Opens) (s : Γ(twisting k n (-(N : ℤ)), W))
      (y : Γ(F, W))
      (hy : ∀ j : Fin (n + 1),
        F.presheaf.map (homOfLE inf_le_left : W ⊓ U j ⟶ W).op y =
          chartCoord W j s • F.presheaf.map (homOfLE inf_le_right : W ⊓ U j ⟶ U j).op (t j)) :
      y = mapSec W s :=
    (hpiece W s).choose_spec.2 y hy
  let fW (W : (projectiveSpace k n).Opens) :
      Γ(twisting k n (-(N : ℤ)), W) →ₗ[Γ(projectiveSpace k n, W)] Γ(F, W) :=
    { toFun := mapSec W
      map_add' := fun s₁ s₂ ↦
        (hmapSec_uniq W (s₁ + s₂) (mapSec W s₁ + mapSec W s₂)
          fun j ↦ by
            rw [map_add, hmapSec_spec, hmapSec_spec, ← add_smul]
            congr 1
            simp only [chartCoord, map_add]).symm
      map_smul' := fun r s ↦ (hmapSec_uniq W (r • s) (r • mapSec W s)
        fun j ↦ by
          rw [F.map_smul, hmapSec_spec, smul_smul]
          congr 1
          simp only [chartCoord, (twisting k n (-(N : ℤ))).map_smul, map_smul,
            smul_eq_mul]).symm }
  let φ : twisting k n (-(N : ℤ)) ⟶ F := mkSchemeModulesHom fW fun {W₁ W₂} i s ↦ by
    have hle : W₂ ≤ W₁ := i.le
    obtain rfl : i = homOfLE hle := Subsingleton.elim _ _
    refine hmapSec_uniq W₂ ((twisting k n (-(N : ℤ))).presheaf.map (homOfLE hle).op s)
      (F.presheaf.map (homOfLE hle).op (mapSec W₁ s)) fun j ↦ ?_
    have hi := congrArg (F.presheaf.map (homOfLE (inf_le_inf_right (U j) hle)).op)
      (hmapSec_spec W₁ s j)
    rw [F.map_smul] at hi
    simp only [← Functor.map_comp_apply, ← op_comp, homOfLE_comp] at hi ⊢
    rw [hi]
    congr 1
    refine proj_ext fun x ↦ ?_
    simp only [proj_res_apply_val]
    simp only [U, chartCoord, chartEquiv_symm_val, twisting_res_apply, chartGen_apply]
  refine ⟨φ, fun i ↦ ?_⟩
  let s : Γ(twisting k n (-(N : ℤ)), U i) := chartGen k n (-(N : ℤ)) i (U i) le_rfl
  change mapSec (U i) s = t i
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (projectiveSpace k n))
    (fun j : Fin (n + 1) ↦ U i ⊓ U j) (U i) (fun _ ↦ homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, iSup_projectiveSpaceBasicOpen, inf_top_eq]) (mapSec (U i) s) (t i)
    fun j ↦ ?_
  change F.presheaf.map (homOfLE inf_le_left : U i ⊓ U j ⟶ U i).op (mapSec (U i) s) =
    F.presheaf.map (homOfLE inf_le_left : U i ⊓ U j ⟶ U i).op (t i)
  rw [hmapSec_spec (U i) s j, hcompat i j]
  congr 1
  refine proj_ext fun x ↦ ?_
  simp only [proj_pow_apply_val, proj_res_apply_val]
  simp only [U, chartCoord, chartEquiv_symm_val, twisting_res_apply, s, chartGen_apply,
    Int.neg_neg, Int.toNat_natCast, show (-(N : ℤ)).toNat = 0 by omega, pow_zero,
    coordRatio_val, Localization.mk_pow, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change projVar k n i ^ N * (1 * projVar k n j ^ N) =
    (projVar k n i ^ N * 1) * projVar k n j ^ N
  ring

private lemma exists_hom_twistingNeg_hit_section (k : Type u) [Field k] (n : ℕ)
    (F : (projectiveSpace k n).Modules) [F.IsQuasicoherent]
    (i : Fin (n + 1)) (g : Γ(F, projectiveSpaceBasicOpen k n i)) :
    ∃ (N : ℕ) (φ : twisting k n (-(N : ℤ)) ⟶ F),
      φ.app (projectiveSpaceBasicOpen k n i)
        (chartGen k n (-(N : ℤ)) i (projectiveSpaceBasicOpen k n i) le_rfl) = g := by
  let U := projectiveSpaceBasicOpen k n
  have haff (j : Fin (n + 1)) : IsAffineOpen (U j) :=
    Proj.isAffineOpen_basicOpen _ _ ((botHomIdeal k n).mk_X_mem_quotientGrading j) one_pos
  have hext (j : Fin (n + 1)) : ∃ (m : ℕ) (y : Γ(F, U j)),
      (projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U j ⊓ U i ⟶ U j).op
          (coordRatio k n j i) ^ m •
        F.presheaf.map (homOfLE inf_le_right : U j ⊓ U i ⟶ U i).op g =
      F.presheaf.map (homOfLE inf_le_left : U j ⊓ U i ⟶ U j).op y :=
    F.exists_pow_smul_eq_map (haff j) (coordRatio k n j i) (basicOpen_coordRatio k n j i)
      inf_le_left (F.presheaf.map (homOfLE inf_le_right).op g)
  choose m y hy using hext
  let M := Finset.univ.sup m
  obtain ⟨y', hy'⟩ : ∃ y' : ∀ j : Fin (n + 1), Γ(F, U j), ∀ j : Fin (n + 1),
      F.presheaf.map (homOfLE inf_le_left : U j ⊓ U i ⟶ U j).op (y' j) =
        (projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U j ⊓ U i ⟶ U j).op
            (coordRatio k n j i) ^ M •
          F.presheaf.map (homOfLE inf_le_right : U j ⊓ U i ⟶ U i).op g := by
    refine ⟨fun j ↦ coordRatio k n j i ^ (M - m j) • y j, fun j ↦ ?_⟩
    simp only [F.map_smul, map_pow]
    rw [← hy j, smul_smul, pow_sub_mul_pow _ (Finset.le_sup (f := m) (Finset.mem_univ j))]
  -- On `U j ⊓ U l`, the compatibility discrepancy vanishes after restricting to `U i`, hence is
  -- killed by a power of `coordRatio k n j i`.
  have hkill (p : Fin (n + 1) × Fin (n + 1)) :
      ∃ K : ℕ,
        (projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U p.1 ⊓ U p.2 ⟶ U p.1).op
            (coordRatio k n p.1 i) ^ K •
          (F.presheaf.map (homOfLE inf_le_left : U p.1 ⊓ U p.2 ⟶ U p.1).op (y' p.1) -
            ((projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U p.1 ⊓ U p.2 ⟶ U p.1).op
                (coordRatio k n p.1 p.2) ^ M) •
              F.presheaf.map (homOfLE inf_le_right : U p.1 ⊓ U p.2 ⟶ U p.2).op (y' p.2)) = 0 := by
    have hcomp_aff :
        IsCompact ((U p.1 ⊓ U p.2 : (projectiveSpace k n).Opens) : Set (projectiveSpace k n)) := by
      have heq : U p.1 ⊓ U p.2 = Proj.basicOpen (botHomIdeal k n).quotientGrading
          (projVar k n p.1 * projVar k n p.2) :=
        (Proj.basicOpen_mul _ _ _).symm
      rw [heq]
      exact (Proj.isAffineOpen_basicOpen _ _ (SetLike.mul_mem_graded
        ((botHomIdeal k n).mk_X_mem_quotientGrading p.1)
        ((botHomIdeal k n).mk_X_mem_quotientGrading p.2)) two_pos).isCompact
    refine F.exists_pow_smul_eq_zero_of_isCompact hcomp_aff
      ((projectiveSpace k n).presheaf.map (homOfLE inf_le_left).op (coordRatio k n p.1 i)) _ ?_
    have hbo : (projectiveSpace k n).basicOpen
        ((projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U p.1 ⊓ U p.2 ⟶ U p.1).op
          (coordRatio k n p.1 i)) = (U p.1 ⊓ U p.2) ⊓ U i := by
      rw [(projectiveSpace k n).basicOpen_res, basicOpen_coordRatio]
      ext x
      simp only [Opens.coe_inf, Set.mem_inter_iff]
      tauto
    have hle1 : (projectiveSpace k n).basicOpen
        ((projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U p.1 ⊓ U p.2 ⟶ U p.1).op
          (coordRatio k n p.1 i)) ≤ U p.1 ⊓ U i := by
      rw [hbo]; exact inf_le_inf_right _ inf_le_left
    have hle2 : (projectiveSpace k n).basicOpen
        ((projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U p.1 ⊓ U p.2 ⟶ U p.1).op
          (coordRatio k n p.1 i)) ≤ U p.2 ⊓ U i := by
      rw [hbo]; exact inf_le_inf_right _ inf_le_right
    rw [Scheme.Modules.basicOpenRestrict_apply, map_sub, F.map_smul, map_pow]
    have h1 := congrArg (F.presheaf.map (homOfLE hle1).op) (hy' p.1)
    have h2 := congrArg (F.presheaf.map (homOfLE hle2).op) (hy' p.2)
    rw [F.map_smul, map_pow] at h1 h2
    simp only [← Functor.map_comp_apply, ← op_comp, homOfLE_comp] at h1 h2 ⊢
    rw [h1, h2, smul_smul, ← mul_pow,
      coordRatio_mul_eq k n p.1 p.2 i _ (hle1.trans inf_le_left) (hle2.trans inf_le_left),
      sub_self]
  choose K hK using hkill
  let Kmax := Finset.univ.sup K
  let N := M + Kmax
  let t (j : Fin (n + 1)) : Γ(F, U j) :=
    if h : j = i then h ▸ g else coordRatio k n j i ^ Kmax • y' j
  have ht_eq (j : Fin (n + 1)) : t j = coordRatio k n j i ^ Kmax • y' j := by
    by_cases hji : j = i
    · subst hji
      simp only [t, ↓reduceDIte, coordRatio_self, one_pow, one_smul]
      have hself := hy' j
      have hres : F.presheaf.map (homOfLE (inf_le_left : U j ⊓ U j ≤ U j)).op (y' j) =
          F.presheaf.map (homOfLE (inf_le_right : U j ⊓ U j ≤ U j)).op g := by
        simpa [coordRatio_self] using hself
      have h1 :=
        congrArg (F.presheaf.map (homOfLE (le_inf le_rfl le_rfl : U j ≤ U j ⊓ U j)).op) hres
      simp only [← Functor.map_comp_apply, ← op_comp, homOfLE_comp] at h1
      simpa using h1.symm
    · simp [t, hji]
  have hcompat (j l : Fin (n + 1)) :
      F.presheaf.map (homOfLE inf_le_left : U j ⊓ U l ⟶ U j).op (t j) =
        ((projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U j ⊓ U l ⟶ U j).op
            (coordRatio k n j l) ^ N) •
          F.presheaf.map (homOfLE inf_le_right : U j ⊓ U l ⟶ U l).op (t l) := by
    rw [ht_eq j, ht_eq l, F.map_smul, F.map_smul, map_pow, map_pow, smul_smul]
    have hk : (projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U j ⊓ U l ⟶ U j).op
        (coordRatio k n j i) ^ Kmax •
        (F.presheaf.map (homOfLE inf_le_left : U j ⊓ U l ⟶ U j).op (y' j) -
          ((projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U j ⊓ U l ⟶ U j).op
              (coordRatio k n j l) ^ M) •
            F.presheaf.map (homOfLE inf_le_right : U j ⊓ U l ⟶ U l).op (y' l)) = 0 := by
      have hle : K (j, l) ≤ Kmax := Finset.le_sup (f := K) (Finset.mem_univ (j, l))
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hK (j, l), smul_zero]
    rw [smul_sub, sub_eq_zero, smul_smul] at hk
    rw [hk]
    congr 1
    have hpow :
        (projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U j ⊓ U l ⟶ U j).op
            (coordRatio k n j i) ^ Kmax =
          (projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U j ⊓ U l ⟶ U j).op
              (coordRatio k n j l) ^ Kmax *
            (projectiveSpace k n).presheaf.map (homOfLE inf_le_right : U j ⊓ U l ⟶ U l).op
              (coordRatio k n l i) ^ Kmax := by
      rw [← mul_pow, coordRatio_mul_eq k n j l i (U j ⊓ U l) inf_le_left inf_le_right]
    rw [hpow, show N = M + Kmax from rfl, pow_add]
    ring
  obtain ⟨φ, hφ⟩ := exists_glueFromTwistingNeg k n N F t hcompat
  refine ⟨N, φ, ?_⟩
  simpa [t] using hφ i

/-- **Serre's Theorem A on `projectiveSpace k n`**: every finite-type quasi-coherent sheaf `F` on
`projectiveSpace k n` admits an epimorphism from a finite direct sum `⨁ (_ : Fin p), 𝒪(-N₀)` with
`N₀` as large as desired (`Nmin ≤ N₀`). -/
theorem exists_epi_twistingDirectSum_const (k : Type u) [Field k] (n : ℕ)
    (F : (projectiveSpace k n).Modules) [F.IsQuasicoherent] [F.IsFiniteType] (Nmin : ℕ) :
    ∃ (N₀ p : ℕ) (_ : Nmin ≤ N₀)
      (π : (⨁ fun _ : Fin p ↦ twisting k n (-(N₀ : ℤ))) ⟶ F),
      Epi π := by
  classical
  let U := projectiveSpaceBasicOpen k n
  have haff (i : Fin (n + 1)) : IsAffineOpen (U i) :=
    Proj.isAffineOpen_basicOpen _ _ ((botHomIdeal k n).mk_X_mem_quotientGrading i) one_pos
  have hfin (i : Fin (n + 1)) : Module.Finite Γ(projectiveSpace k n, U i) Γ(F, U i) :=
    F.finite_sections_of_isAffineOpen (U i) (haff i)
  choose S hS using fun i : Fin (n + 1) ↦ (hfin i).fg_top
  let ι := Σ i : Fin (n + 1), S i
  let eqFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let p := Fintype.card ι
  have hlift (a : ι) := exists_hom_twistingNeg_hit_section k n F a.1 a.2.1
  choose Na φa hφa using hlift
  let N₀ := max Nmin (Finset.univ.sup Na)
  have hNmin : Nmin ≤ N₀ := le_max_left _ _
  have hNa (a : ι) : Na a ≤ N₀ :=
    le_trans (Finset.le_sup (f := Na) (Finset.mem_univ a)) (le_max_right _ _)
  let ψ (j : Fin p) : twisting k n (-(N₀ : ℤ)) ⟶ F :=
    twistingEntryHom k n N₀ (Na (eqFin.symm j))
      (MvPolynomial.X (eqFin.symm j).1 ^ (N₀ - Na (eqFin.symm j)))
      (fun hlt ↦ (Nat.not_lt_of_ge (hNa _) hlt).elim)
      (MvPolynomial.isHomogeneous_X_pow _ _) ≫ φa (eqFin.symm j)
  let π : (⨁ fun _ : Fin p ↦ twisting k n (-(N₀ : ℤ))) ⟶ F := biproduct.desc ψ
  refine ⟨N₀, p, hNmin, π, ?_⟩
  have : (⨁ fun _ : Fin p ↦ twisting k n (-(N₀ : ℤ))).IsQuasicoherent :=
    isQuasicoherent_biproduct_fin _
  refine epi_of_surj_on_affine_cover π U haff (iSup_projectiveSpaceBasicOpen k n) fun i ↦ ?_
  -- Every generator `g ∈ S i` lies in the image of `π.app (U i)`.
  have hmem_range (g : Γ(F, U i)) (hg : g ∈ S i) :
      ∃ x : Γ(⨁ fun _ : Fin p ↦ twisting k n (-(N₀ : ℤ)), U i), π.app (U i) x = g := by
    let j := eqFin ⟨i, ⟨g, hg⟩⟩
    let s₀ : Γ(twisting k n (-(N₀ : ℤ)), U i) := chartGen k n (-(N₀ : ℤ)) i (U i) le_rfl
    refine ⟨(biproduct.ι (fun _ : Fin p ↦ twisting k n (-(N₀ : ℤ))) j).app (U i) s₀, ?_⟩
    change (biproduct.ι (fun _ : Fin p ↦ twisting k n (-(N₀ : ℤ))) j ≫ π).app (U i) s₀ = g
    rw [biproduct.ι_desc]
    dsimp only [ψ, j]
    rw [Equiv.symm_apply_apply]
    simp only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
    rw [twistingEntryHom_X_pow_chartGen k n N₀ (Na ⟨i, ⟨g, hg⟩⟩) (hNa _) i]
    exact hφa ⟨i, ⟨g, hg⟩⟩
  intro y
  have hy : y ∈ Submodule.span Γ(projectiveSpace k n, U i) (S i : Set Γ(F, U i)) :=
    hS i ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem g hg => exact hmem_range g hg
  | zero => exact ⟨0, map_zero _⟩
  | add x₁ x₂ _ _ hx₁ hx₂ =>
    obtain ⟨a₁, rfl⟩ := hx₁
    obtain ⟨a₂, rfl⟩ := hx₂
    exact ⟨a₁ + a₂, map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, Scheme.Modules.Hom.app_smul π r a⟩

/-! #### Identification of `Hom(𝒪(-a), 𝒪(-b))` with homogeneous polynomials of degree `a - b` -/

private lemma twistingHom_chartSections_compat (k : Type u) [Field k] (n a b : ℕ) (hba : b ≤ a)
    (α : twisting k n (-(a : ℤ)) ⟶ twisting k n (-(b : ℤ))) (l₁ l₂ : Fin (n + 1)) :
    let U := projectiveSpaceBasicOpen k n
    let c (l : Fin (n + 1)) : Γ(projectiveSpace k n, U l) :=
      (chartEquiv k n (-(b : ℤ)) l (U l) le_rfl).symm
        (α.app (U l) (chartGen k n (-(a : ℤ)) l (U l) le_rfl))
    (twisting k n ((a - b : ℕ) : ℤ)).presheaf.map (homOfLE inf_le_left : U l₁ ⊓ U l₂ ⟶ U l₁).op
        (c l₁ • chartGen k n ((a - b : ℕ) : ℤ) l₁ (U l₁) le_rfl) =
      (twisting k n ((a - b : ℕ) : ℤ)).presheaf.map (homOfLE inf_le_right : U l₁ ⊓ U l₂ ⟶ U l₂).op
        (c l₂ • chartGen k n ((a - b : ℕ) : ℤ) l₂ (U l₂) le_rfl) := by
  intro U c
  have hc_app (l : Fin (n + 1)) :
      α.app (U l) (chartGen k n (-(a : ℤ)) l (U l) le_rfl) =
      c l • chartGen k n (-(b : ℤ)) l (U l) le_rfl := by
    rw [← chartEquiv_apply]
    exact ((chartEquiv k n (-(b : ℤ)) l (U l) le_rfl).apply_symm_apply _).symm
  have hgen_rel :
      (twisting k n (-(a : ℤ))).presheaf.map (homOfLE inf_le_left : U l₁ ⊓ U l₂ ⟶ U l₁).op
        (chartGen k n (-(a : ℤ)) l₁ (U l₁) le_rfl) =
      ((projectiveSpace k n).presheaf.map (homOfLE inf_le_left : U l₁ ⊓ U l₂ ⟶ U l₁).op
          (coordRatio k n l₁ l₂) ^ a) •
        (twisting k n (-(a : ℤ))).presheaf.map (homOfLE inf_le_right : U l₁ ⊓ U l₂ ⟶ U l₂).op
          (chartGen k n (-(a : ℤ)) l₂ (U l₂) le_rfl) := by
    apply twisting_ext
    intro x
    simp only [U, twisting_res_apply, twisting_smul_apply, proj_pow_apply_val,
      proj_res_apply_val, chartGen_apply, Int.neg_neg, Int.toNat_natCast,
      show (-(a : ℤ)).toNat = 0 by omega, pow_zero, coordRatio_val,
      Localization.mk_pow, Localization.mk_mul]
    apply Localization.mk_eq_mk_iff.mpr
    apply Localization.r_of_eq
    change (projVar k n l₁ ^ a * projVar k n l₂ ^ a) * 1 =
      projVar k n l₁ ^ a * (projVar k n l₂ ^ a * 1)
    ring
  have hα := congrArg (α.app (U l₁ ⊓ U l₂)) hgen_rel
  have hnat1 :=
    hom_naturality_apply α (homOfLE inf_le_left : U l₁ ⊓ U l₂ ⟶ U l₁)
      (chartGen k n (-(a : ℤ)) l₁ (U l₁) le_rfl)
  have hnat2 :=
    hom_naturality_apply α (homOfLE inf_le_right : U l₁ ⊓ U l₂ ⟶ U l₂)
      (chartGen k n (-(a : ℤ)) l₂ (U l₂) le_rfl)
  rw [Scheme.Modules.Hom.app_smul α, ← hnat1, ← hnat2, hc_app l₁, hc_app l₂,
    (twisting k n (-(b : ℤ))).map_smul, (twisting k n (-(b : ℤ))).map_smul, smul_smul] at hα
  apply twisting_ext
  intro x
  have hx := congrArg (fun t : Γ(twisting k n (-(b : ℤ)), U l₁ ⊓ U l₂) ↦ twistingVal t x) hα
  simp only [U, twisting_smul_apply, twisting_res_apply, proj_mul_apply_val, proj_pow_apply_val,
    proj_res_apply_val, chartGen_apply, Int.neg_neg, Int.toNat_natCast,
    show (-(b : ℤ)).toNat = 0 by omega, pow_zero] at hx
  have hx' := congrArg (fun z ↦ z * Localization.mk (projVar k n l₁ ^ a) 1) hx
  let Sx := @Ideal.primeCompl _ _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime
  have hcancel1 :
      Localization.mk 1 (⟨projVar k n l₁ ^ b,
          fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem b h)⟩ : Sx) *
        Localization.mk (projVar k n l₁ ^ a) (1 : Sx) =
      Localization.mk (projVar k n l₁ ^ (a - b)) (1 : Sx) := by
    rw [Localization.mk_mul]
    apply Localization.mk_eq_mk_iff.mpr
    apply Localization.r_of_eq
    change 1 * (1 * projVar k n l₁ ^ a) =
      (projVar k n l₁ ^ b * 1) * projVar k n l₁ ^ (a - b)
    rw [one_mul, one_mul, mul_one, ← pow_add, Nat.add_sub_cancel' hba]
  have hcancel2 :
      projVal (coordRatio k n l₁ l₂) ⟨x.1, x.2.1⟩ ^ a *
        Localization.mk 1 (⟨projVar k n l₂ ^ b,
          fun h ↦ x.2.2 (x.1.isPrime.mem_of_pow_mem b h)⟩ : Sx) *
        Localization.mk (projVar k n l₁ ^ a) (1 : Sx) =
      Localization.mk (projVar k n l₂ ^ (a - b)) (1 : Sx) := by
    rw [coordRatio_val, Localization.mk_pow, Localization.mk_mul, Localization.mk_mul]
    apply Localization.mk_eq_mk_iff.mpr
    apply Localization.r_of_eq
    change 1 * (projVar k n l₂ ^ a * 1 * projVar k n l₁ ^ a) =
      (projVar k n l₁ ^ a * projVar k n l₂ ^ b * 1) * projVar k n l₂ ^ (a - b)
    rw [one_mul, mul_one, mul_one, mul_assoc, ← pow_add, Nat.add_sub_cancel' hba, mul_comm]
  simp only [U, twisting_res_apply, twisting_smul_apply, chartGen_apply,
    Int.toNat_natCast, show (-((a - b : ℕ) : ℤ)).toNat = 0 by omega, pow_zero]
  calc projVal (c l₁) ⟨x.1, x.2.1⟩ * Localization.mk (projVar k n l₁ ^ (a - b)) 1
      = projVal (c l₁) ⟨x.1, x.2.1⟩ *
          Localization.mk 1
            ⟨projVar k n l₁ ^ b, fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem b h)⟩ *
          Localization.mk (projVar k n l₁ ^ a) 1 := by rw [mul_assoc, hcancel1]
    _ = (projVal (coordRatio k n l₁ l₂) ⟨x.1, x.2.1⟩ ^ a * projVal (c l₂) ⟨x.1, x.2.2⟩) *
          Localization.mk 1
            ⟨projVar k n l₂ ^ b, fun h ↦ x.2.2 (x.1.isPrime.mem_of_pow_mem b h)⟩ *
          Localization.mk (projVar k n l₁ ^ a) 1 := hx'
    _ = projVal (c l₂) ⟨x.1, x.2.2⟩ *
          (projVal (coordRatio k n l₁ l₂) ⟨x.1, x.2.1⟩ ^ a *
            Localization.mk 1
              ⟨projVar k n l₂ ^ b, fun h ↦ x.2.2 (x.1.isPrime.mem_of_pow_mem b h)⟩ *
            Localization.mk (projVar k n l₁ ^ a) 1) := by ring
    _ = projVal (c l₂) ⟨x.1, x.2.2⟩ * Localization.mk (projVar k n l₂ ^ (a - b)) 1 := by
          rw [hcancel2]

private lemma exists_homogPoly_of_twistingGlobal_charts (k : Type u) [Field k] (n d : ℕ)
    (c : ∀ l : Fin (n + 1), Γ(projectiveSpace k n, projectiveSpaceBasicOpen k n l))
    (hsLoc_compat : ∀ l₁ l₂ : Fin (n + 1),
      (twisting k n (d : ℤ)).presheaf.map
          (homOfLE inf_le_left : projectiveSpaceBasicOpen k n l₁ ⊓
            projectiveSpaceBasicOpen k n l₂ ⟶ projectiveSpaceBasicOpen k n l₁).op
          (c l₁ • chartGen k n (d : ℤ) l₁ (projectiveSpaceBasicOpen k n l₁) le_rfl) =
        (twisting k n (d : ℤ)).presheaf.map
          (homOfLE inf_le_right : projectiveSpaceBasicOpen k n l₁ ⊓
            projectiveSpaceBasicOpen k n l₂ ⟶ projectiveSpaceBasicOpen k n l₂).op
          (c l₂ • chartGen k n (d : ℤ) l₂ (projectiveSpaceBasicOpen k n l₂) le_rfl)) :
    ∃ f : MvPolynomial (Fin (n + 1)) k, f.IsHomogeneous d ∧
      ∀ l : Fin (n + 1), c l = (chartRingEquiv k n l).symm (TauCeti.dehomogenize l f) := by
  cases n with
  | zero =>
    let e0 : MvPolynomial (Fin 0) k ≃+* k := MvPolynomial.isEmptyRingEquiv k (Fin 0)
    let scalar : k := e0 (chartRingEquiv k 0 0 (c 0))
    let f : MvPolynomial (Fin 1) k := MvPolynomial.C scalar * MvPolynomial.X 0 ^ d
    have hf : f.IsHomogeneous d := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 1) scalar).mul
        (MvPolynomial.isHomogeneous_X_pow (R := k) (0 : Fin 1) d)
    refine ⟨f, hf, fun l ↦ ?_⟩
    have hl : l = 0 := Fin.ext (by omega)
    subst hl
    apply (chartRingEquiv k 0 0).injective
    rw [RingEquiv.apply_symm_apply]
    apply e0.injective
    simp [f, scalar, e0, map_mul, map_pow]
  | succ n' =>
    let U := projectiveSpaceBasicOpen k (n' + 1)
    let sLoc (l : Fin (n' + 2)) : Γ(twisting k (n' + 1) (d : ℤ), U l) :=
      c l • chartGen k (n' + 1) (d : ℤ) l (U l) le_rfl
    obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing'
      (⟨(twisting k (n' + 1) (d : ℤ)).presheaf, (twisting k (n' + 1) (d : ℤ)).isSheaf⟩ :
        TopCat.Sheaf AddCommGrpCat (projectiveSpace k (n' + 1)))
      U ⊤ (fun l ↦ homOfLE le_top) (iSup_projectiveSpaceBasicOpen k (n' + 1)).ge sLoc
      hsLoc_compat
    let sProj : Γ(Proj.twistingSheaf (botHomIdeal k (n' + 1)).quotientGrading (d : ℤ), ⊤) := s
    choose kl jl hjl rl hrl Hrl using fun l : Fin (n' + 2) ↦
      Proj.twistingSheaf.exists_eq_const_basicOpen
        ((botHomIdeal k (n' + 1)).mk_X_mem_quotientGrading l) one_pos
        ((Proj.twistingSheaf (botHomIdeal k (n' + 1)).quotientGrading
          (d : ℤ)).presheaf.map (homOfLE le_top).op sProj)
    let eBot : (MvPolynomial (Fin (n' + 2)) k ⧸ (botHomIdeal k (n' + 1)).toIdeal) ≃ₐ[k]
        MvPolynomial (Fin (n' + 2)) k := AlgEquiv.quotientBot k _
    have heBot_mk (p : MvPolynomial (Fin (n' + 2)) k) :
        eBot (Ideal.Quotient.mk (botHomIdeal k (n' + 1)).toIdeal p) = p :=
      AlgEquiv.quotientBot_mk p
    have heBot_X (l : Fin (n' + 2)) : eBot (projVar k (n' + 1) l) = MvPolynomial.X l :=
      heBot_mk _
    let pl (l : Fin (n' + 2)) : MvPolynomial (Fin (n' + 2)) k := eBot (rl l)
    have hpl_hom (l : Fin (n' + 2)) : (pl l).IsHomogeneous (jl l) := by
      obtain ⟨q, hq, hqeq⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp (hrl l)
      have : pl l = q := by dsimp only [pl]; rw [← hqeq]; exact heBot_mk q
      rw [this]
      exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp hq
    have hrel (l₁ l₂ : Fin (n' + 2)) :
        MvPolynomial.X l₂ ^ kl l₂ * pl l₁ = MvPolynomial.X l₁ ^ kl l₁ * pl l₂ := by
      obtain ⟨N, hN⟩ := proj_const_rel_aux (botHomIdeal k (n' + 1)).quotientGrading
        ((botHomIdeal k (n' + 1)).mk_X_mem_quotientGrading l₁)
        ((botHomIdeal k (n' + 1)).mk_X_mem_quotientGrading l₂)
        (hjl l₁) (hjl l₂) (hrl l₁) (hrl l₂) _ _ _ _ sProj (Hrl l₁) (Hrl l₂)
      have hN' := congrArg eBot hN
      simp only [map_mul, map_pow, map_sub, map_zero, heBot_X] at hN'
      have hnz :
          (MvPolynomial.X l₁ * MvPolynomial.X l₂ : MvPolynomial (Fin (n' + 2)) k) ^ N ≠ 0 :=
        pow_ne_zero N (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
      exact sub_eq_zero.mp ((mul_eq_zero.mp hN').resolve_left hnz)
    have h01 : (0 : Fin (n' + 2)) ≠ 1 := Fin.zero_ne_one
    have hprime0 : Prime (MvPolynomial.X (0 : Fin (n' + 2)) : MvPolynomial (Fin (n' + 2)) k) :=
      MvPolynomial.prime_X
    have hnotdvd : ¬ (MvPolynomial.X (0 : Fin (n' + 2)) : MvPolynomial (Fin (n' + 2)) k) ∣
        MvPolynomial.X (1 : Fin (n' + 2)) := by
      rintro ⟨q, hq⟩
      have hev := congrArg (MvPolynomial.eval (Pi.single (1 : Fin (n' + 2)) (1 : k))) hq
      simp [h01] at hev
    have hdvd_pow : ∀ (r : ℕ) (p : MvPolynomial (Fin (n' + 2)) k),
        MvPolynomial.X (0 : Fin (n' + 2)) ^ r ∣ MvPolynomial.X (1 : Fin (n' + 2)) ^ kl 1 * p →
        MvPolynomial.X (0 : Fin (n' + 2)) ^ r ∣ p := by
      intro r
      induction r with
      | zero => intro p _; simp
      | succ r ih =>
        intro p hp
        have h1 :
            MvPolynomial.X (0 : Fin (n' + 2)) ∣ MvPolynomial.X (1 : Fin (n' + 2)) ^ kl 1 * p :=
          dvd_trans ⟨MvPolynomial.X 0 ^ r, by rw [pow_succ']⟩ hp
        have hp1 : MvPolynomial.X (0 : Fin (n' + 2)) ∣ p :=
          (hprime0.dvd_or_dvd h1).resolve_left fun hpow ↦ hnotdvd (hprime0.dvd_of_dvd_pow hpow)
        obtain ⟨p', rfl⟩ := hp1
        have hp' : MvPolynomial.X (0 : Fin (n' + 2)) ^ r ∣
            MvPolynomial.X (1 : Fin (n' + 2)) ^ kl 1 * p' := by
          obtain ⟨t, ht⟩ := hp
          refine ⟨t, ?_⟩
          apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin (n' + 2)))
          calc MvPolynomial.X (0 : Fin (n' + 2)) * (MvPolynomial.X 1 ^ kl 1 * p')
              = MvPolynomial.X 1 ^ kl 1 * (MvPolynomial.X 0 * p') := by ring
            _ = MvPolynomial.X 0 ^ (r + 1) * t := ht
            _ = MvPolynomial.X 0 * (MvPolynomial.X 0 ^ r * t) := by rw [pow_succ']; ring
        obtain ⟨q, hq⟩ := ih p' hp'
        exact ⟨q, by rw [hq, pow_succ', mul_assoc]⟩
    obtain ⟨f, hf_eq⟩ := hdvd_pow (kl 0) (pl 0) ⟨pl 1, hrel 0 1⟩
    have hpl_eq (l : Fin (n' + 2)) : pl l = MvPolynomial.X l ^ kl l * f := by
      apply mul_left_cancel₀ (pow_ne_zero (kl 0) (MvPolynomial.X_ne_zero (0 : Fin (n' + 2))))
      have hr := hrel 0 l
      rw [hf_eq] at hr
      linear_combination hr.symm
    have hf_hom : f.IsHomogeneous d := by
      by_cases hf0 : f = 0
      · subst hf0; exact MvPolynomial.isHomogeneous_zero _ _ _
      · have hprod : MvPolynomial.X (0 : Fin (n' + 2)) ^ kl 0 * f ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) hf0
        have hhom := hpl_hom 0
        rw [hf_eq] at hhom
        have hdeg := hhom.totalDegree hprod
        rw [MvPolynomial.totalDegree_mul_of_isDomain
            (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) hf0,
          MvPolynomial.totalDegree_X_pow] at hdeg
        have hhomf := hhom.of_mul_right (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
        have hjl0 : jl 0 = kl 0 + d := by have := hjl 0; omega
        rwa [show f.totalDegree = d by omega] at hhomf
    refine ⟨f, hf_hom, fun l ↦ ?_⟩
    have hpow_mem : projVar k (n' + 1) l ^ kl l ∈
        (botHomIdeal k (n' + 1)).quotientGrading (kl l * 1) := by
      simpa only [smul_eq_mul] using
        SetLike.pow_mem_graded (kl l) ((botHomIdeal k (n' + 1)).mk_X_mem_quotientGrading l)
    have hs_eq : sLoc l = Proj.twistingSheaf.const (hjl l) (rl l)
        (projVar k (n' + 1) l ^ kl l) (hrl l) hpow_mem (U l)
        (fun x hx h ↦ hx (x.isPrime.mem_of_pow_mem _ h)) :=
      (hs l).symm.trans (Hrl l)
    have hrl_eq : rl l = projVar k (n' + 1) l ^ kl l *
        Ideal.Quotient.mk (botHomIdeal k (n' + 1)).toIdeal f := by
      apply eBot.injective
      simp only [map_mul, map_pow, heBot_X, heBot_mk]
      exact hpl_eq l
    refine proj_ext fun x ↦ ?_
    have hx := congrArg (fun t : Γ(twisting k (n' + 1) (d : ℤ), U l) ↦ twistingVal t x) hs_eq
    have htv := twistingConst_val (hjl l) (rl l) (projVar k (n' + 1) l ^ kl l) (hrl l)
      hpow_mem (U l) (fun y hy h ↦ hy (y.isPrime.mem_of_pow_mem _ h)) x
    rw [htv, hrl_eq] at hx
    simp only [U, sLoc, twisting_smul_apply, chartGen_apply] at hx
    rw [chartRingEquiv_symm_dehomogenize_val l hf_hom]
    let Sx := @Ideal.primeCompl _ _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime
    have hmul_inv := congrArg
      (fun z ↦ z * Localization.mk 1 (⟨projVar k (n' + 1) l ^ d,
        fun h ↦ x.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ : Sx)) hx
    have hleft :
        projVal (c l) x *
          Localization.mk (projVar k (n' + 1) l ^ (d : ℤ).toNat)
            (⟨projVar k (n' + 1) l ^ (-(d : ℤ)).toNat,
              fun h ↦ x.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ : Sx) *
          Localization.mk 1 (⟨projVar k (n' + 1) l ^ d,
            fun h ↦ x.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ : Sx) = projVal (c l) x := by
      rw [mul_assoc, Localization.mk_mul]
      have h1 : Localization.mk (projVar k (n' + 1) l ^ (d : ℤ).toNat * 1)
          (⟨projVar k (n' + 1) l ^ (-(d : ℤ)).toNat,
              fun h ↦ x.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ *
            ⟨projVar k (n' + 1) l ^ d,
              fun h ↦ x.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ : Sx) = 1 := by
        rw [← Localization.mk_one]
        apply Localization.mk_eq_mk_iff.mpr
        apply Localization.r_of_eq
        change 1 * (projVar k (n' + 1) l ^ (d : ℤ).toNat * 1) =
          (projVar k (n' + 1) l ^ (-(d : ℤ)).toNat * projVar k (n' + 1) l ^ d) * 1
        simp only [Int.toNat_natCast, show (-(d : ℤ)).toNat = 0 by omega, pow_zero,
          one_mul, mul_one]
      rw [h1, mul_one]
    have hright :
        Localization.mk (projVar k (n' + 1) l ^ kl l *
            Ideal.Quotient.mk (botHomIdeal k (n' + 1)).toIdeal f)
          (⟨projVar k (n' + 1) l ^ kl l,
            fun h ↦ x.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ : Sx) *
        Localization.mk 1 (⟨projVar k (n' + 1) l ^ d,
          fun h ↦ x.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ : Sx) =
        Localization.mk (Ideal.Quotient.mk (botHomIdeal k (n' + 1)).toIdeal f)
          (⟨projVar k (n' + 1) l ^ d,
            fun h ↦ x.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ : Sx) := by
      rw [Localization.mk_mul]
      apply Localization.mk_eq_mk_iff.mpr
      apply Localization.r_of_eq
      change projVar k (n' + 1) l ^ d *
          (projVar k (n' + 1) l ^ kl l *
            Ideal.Quotient.mk (botHomIdeal k (n' + 1)).toIdeal f * 1) =
        (projVar k (n' + 1) l ^ kl l * projVar k (n' + 1) l ^ d) *
          Ideal.Quotient.mk (botHomIdeal k (n' + 1)).toIdeal f
      ring
    rw [hleft, hright] at hmul_inv
    exact hmul_inv

private lemma exists_homogPoly_twistingEntryHom_eq (k : Type u) [Field k] (n a b : ℕ) (hba : b ≤ a)
    (α : twisting k n (-(a : ℤ)) ⟶ twisting k n (-(b : ℤ))) :
    ∃ (f : MvPolynomial (Fin (n + 1)) k) (hf : f.IsHomogeneous (a - b)),
      α = twistingEntryHom k n a b f (fun hlt ↦ (Nat.not_lt_of_ge hba hlt).elim) hf := by
  let U := projectiveSpaceBasicOpen k n
  let c (l : Fin (n + 1)) : Γ(projectiveSpace k n, U l) :=
    (chartEquiv k n (-(b : ℤ)) l (U l) le_rfl).symm
      (α.app (U l) (chartGen k n (-(a : ℤ)) l (U l) le_rfl))
  have hc_app (l : Fin (n + 1)) :
      α.app (U l) (chartGen k n (-(a : ℤ)) l (U l) le_rfl) =
      c l • chartGen k n (-(b : ℤ)) l (U l) le_rfl := by
    rw [← chartEquiv_apply]
    exact ((chartEquiv k n (-(b : ℤ)) l (U l) le_rfl).apply_symm_apply _).symm
  obtain ⟨f, hf, hcl⟩ := exists_homogPoly_of_twistingGlobal_charts k n (a - b) c
    (twistingHom_chartSections_compat k n a b hba α)
  refine ⟨f, hf, ?_⟩
  refine Scheme.Modules.hom_ext _ _ fun W ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t ↦ ?_
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨(twisting k n (-(b : ℤ))).presheaf, (twisting k n (-(b : ℤ))).isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat (projectiveSpace k n))
    (fun l : Fin (n + 1) ↦ W ⊓ U l) W (fun _ ↦ homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, iSup_projectiveSpaceBasicOpen, inf_top_eq]) _ _ fun l ↦ ?_
  change (twisting k n (-(b : ℤ))).presheaf.map (homOfLE inf_le_left : W ⊓ U l ⟶ W).op
      (α.app W t) =
    (twisting k n (-(b : ℤ))).presheaf.map (homOfLE inf_le_left : W ⊓ U l ⟶ W).op
      ((twistingEntryHom k n a b f (fun hlt ↦ (Nat.not_lt_of_ge hba hlt).elim) hf).app W t)
  rw [hom_naturality_apply α (homOfLE inf_le_left) t,
    hom_naturality_apply (twistingEntryHom k n a b f _ hf) (homOfLE inf_le_left) t]
  set t' := (twisting k n (-(a : ℤ))).presheaf.map (homOfLE inf_le_left : W ⊓ U l ⟶ W).op t
  set r := (chartEquiv k n (-(a : ℤ)) l (W ⊓ U l) inf_le_right).symm t'
  have ht' : t' = r • chartGen k n (-(a : ℤ)) l (W ⊓ U l) inf_le_right := by
    rw [← chartEquiv_apply]
    exact ((chartEquiv k n (-(a : ℤ)) l (W ⊓ U l) inf_le_right).apply_symm_apply t').symm
  rw [ht', Scheme.Modules.Hom.app_smul α,
    Scheme.Modules.Hom.app_smul (twistingEntryHom k n a b f _ hf)]
  congr 1
  -- Both sides agree on `chartGen (-a)` restricted from `U l` to `W ⊓ U l`.
  have hres_gen : chartGen k n (-(a : ℤ)) l (W ⊓ U l) inf_le_right =
      (twisting k n (-(a : ℤ))).presheaf.map (homOfLE inf_le_right : W ⊓ U l ⟶ U l).op
        (chartGen k n (-(a : ℤ)) l (U l) le_rfl) :=
    (Proj.twistingSheaf.res_chartGenerator (-(a : ℤ)) (projVar k n l)
      ((botHomIdeal k n).mk_X_mem_quotientGrading l) (U l) le_rfl
      (homOfLE inf_le_right : W ⊓ U l ⟶ U l)).symm
  rw [hres_gen, ← hom_naturality_apply α (homOfLE inf_le_right),
    ← hom_naturality_apply (twistingEntryHom k n a b f _ hf) (homOfLE inf_le_right)]
  congr 1
  rw [hc_app l, hcl l]
  apply twisting_ext
  intro x
  simp only [U, twisting_smul_apply, chartRingEquiv_symm_dehomogenize_val l hf,
    chartGen_apply, twistingEntryHom_val,
    Int.neg_neg, Int.toNat_natCast, show (-(a : ℤ)).toNat = 0 by omega,
    show (-(b : ℤ)).toNat = 0 by omega, pow_zero, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change (1 * projVar k n l ^ a) * (Ideal.Quotient.mk (botHomIdeal k n).toIdeal f * 1) =
    (projVar k n l ^ (a - b) * projVar k n l ^ b) *
      (Ideal.Quotient.mk (botHomIdeal k n).toIdeal f * 1)
  rw [one_mul, ← pow_add, Nat.sub_add_cancel hba]

/-! #### Global polynomial matrix presentation and finite twisting-sheaf free resolutions -/

/-- **Global homogeneous polynomial matrix presentation on `projectiveSpace k n`**: every
finite-type quasi-coherent sheaf `F` on `projectiveSpace k n` admits a right-exact presentation
`⨁ (_ : Fin q), 𝒪(-N₁) --(sheafMatrixMap A₁)--> ⨁ (_ : Fin p), 𝒪(-N₀) --(π)--> F → 0`
with `N₀ ≤ N₁` and homogeneous `A₁ : S^q →ₗ[S] S^p` of shift `(fun _ ↦ N₁) → (fun _ ↦ N₀)`. -/
theorem exists_polyMatrix_presentation (k : Type u) [Field k] (n : ℕ)
    (F : (projectiveSpace k n).Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ (N₀ N₁ p q : ℕ) (_ : N₀ ≤ N₁)
      (A₁ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
        (Fin p → MvPolynomial (Fin (n + 1)) k))
      (hA₁ : IsHomogMap (fun _ ↦ N₁) (fun _ ↦ N₀) A₁)
      (π : (⨁ fun _ : Fin p ↦ twisting k n (-(N₀ : ℤ))) ⟶ F),
      Epi π ∧
      ∃ (w : sheafMatrixMap A₁ hA₁ ≫ π = 0),
        (ShortComplex.mk (sheafMatrixMap A₁ hA₁) π w).Exact := by
  have : IsLocallyNoetherian (projectiveSpace k n) := isLocallyNoetherian_projectiveSpace k n
  obtain ⟨N₀, p, -, π, hπ⟩ := exists_epi_twistingDirectSum_const k n F 0
  have : (⨁ fun _ : Fin p ↦ twisting k n (-(N₀ : ℤ))).IsQuasicoherent :=
    isQuasicoherent_biproduct_fin _
  have : (⨁ fun _ : Fin p ↦ twisting k n (-(N₀ : ℤ))).IsCoherent := by
    have hft1 : (twisting k n (-(N₀ : ℤ))).IsFiniteType := by
      have (i : Fin (n + 1)) :
          ((twisting k n (-(N₀ : ℤ))).over (projectiveSpaceBasicOpen k n i)).IsFiniteType := by
        let R := (projectiveSpace k n).ringCatSheaf.over (projectiveSpaceBasicOpen k n i)
        have : (SheafOfModules.free (R := R) PUnit.{u + 1}).IsFinitePresentation :=
          TauCeti.SheafOfModules.isFinitePresentation_free PUnit.{u + 1}
        exact SheafOfModules.IsFiniteType.of_iso (R := R)
          (TauCeti.SheafOfModules.freePUnitIsoUnit R ≪≫
            Proj.twistingSheaf.chartIso (-(N₀ : ℤ)) (projVar k n i)
              ((botHomIdeal k n).mk_X_mem_quotientGrading i))
      exact SheafOfModules.IsFiniteType.of_coversTop
        (M := twisting k n (-(N₀ : ℤ))) (projectiveSpaceBasicOpen k n)
        (by rw [Opens.coversTop_iff]; exact iSup_projectiveSpaceBasicOpen k n)
    have hft : (⨁ fun _ : Fin p ↦ twisting k n (-(N₀ : ℤ))).IsFiniteType := by
      refine Scheme.Modules.isFiniteType_of_finite_sections _ fun U hU' ↦ ?_
      have (j : Fin p) : Module.Finite Γ(projectiveSpace k n, U)
          Γ(twisting k n (-(N₀ : ℤ)), U) :=
        (twisting k n (-(N₀ : ℤ))).finite_sections_of_isAffineOpen U hU'
      exact Module.Finite.equiv (biproductSectionsEquiv _ U).symm
    exact (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
      ⟨inferInstance, hft⟩
  have : F.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType F).mpr
      ⟨inferInstance, inferInstance⟩
  have : (kernel π).IsCoherent := inferInstance
  have : (kernel π).IsQuasicoherent := inferInstance
  have : (kernel π).IsFiniteType := inferInstance
  obtain ⟨N₁, q, hN, σ, hσ⟩ := exists_epi_twistingDirectSum_const k n (kernel π) N₀
  let ψ : (⨁ fun _ : Fin q ↦ twisting k n (-(N₁ : ℤ))) ⟶
      (⨁ fun _ : Fin p ↦ twisting k n (-(N₀ : ℤ))) := σ ≫ kernel.ι π
  have hentry (j : Fin q) (i : Fin p) :=
    exists_homogPoly_twistingEntryHom_eq k n N₁ N₀ hN
      (biproduct.ι (fun _ : Fin q ↦ twisting k n (-(N₁ : ℤ))) j ≫ ψ ≫
        biproduct.π (fun _ : Fin p ↦ twisting k n (-(N₀ : ℤ))) i)
  choose M hM_hom hM_eq using hentry
  let A₁ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k) :=
    { toFun := fun v i ↦ ∑ j : Fin q, M j i * v j
      map_add' := fun v w ↦ funext fun i ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hA₁_single (j : Fin q) (i : Fin p) : A₁ (Pi.single j 1) i = M j i := by
    simp [A₁, Pi.single_apply]
  have hA₁ : IsHomogMap (fun _ ↦ N₁) (fun _ ↦ N₀) A₁ := fun j i ↦ by
    rw [hA₁_single]
    exact ⟨fun hlt ↦ (Nat.not_lt_of_ge hN hlt).elim, hM_hom j i⟩
  have hsheaf : sheafMatrixMap A₁ hA₁ = ψ := by
    refine biproduct.hom_ext' _ _ fun j ↦ biproduct.hom_ext _ _ fun i ↦ ?_
    simp only [Category.assoc, sheafMatrixMap_ι_π, hM_eq j i, hA₁_single]
  have hw : sheafMatrixMap A₁ hA₁ ≫ π = 0 := by
    rw [hsheaf]
    simp [ψ]
  have hex : (ShortComplex.mk (sheafMatrixMap A₁ hA₁) π hw).Exact := by
    rw [ShortComplex.exact_iff_epi_kernel_lift]
    have hlift : kernel.lift π (sheafMatrixMap A₁ hA₁) hw = σ := by
      apply equalizer.hom_ext
      simpa only [kernel.lift_ι] using hsheaf
    change Epi (kernel.lift π (sheafMatrixMap A₁ hA₁) hw)
    rwa [hlift]
  exact ⟨N₀, N₁, p, q, hN, A₁, hA₁, π, hπ, hw, hex⟩

/-- A finite resolution of length `r` of an `𝒪_{ℙⁿ_k}`-module `F` by finite direct sums of
twisting sheaves `𝒪(d j)`. -/
inductive TwistingFreeRes (k : Type u) [Field k] (n : ℕ) :
    ℕ → (projectiveSpace k n).Modules → Type (u + 1)
  | free {p : ℕ} (d : Fin p → ℤ) {F : (projectiveSpace k n).Modules}
      (e : (⨁ fun j : Fin p ↦ twisting k n (d j)) ≅ F) :
      TwistingFreeRes k n 0 F
  | step {r p : ℕ} (d : Fin p → ℤ) {K F : (projectiveSpace k n).Modules}
      (ι : K ⟶ ⨁ fun j : Fin p ↦ twisting k n (d j))
      (π : (⨁ fun j : Fin p ↦ twisting k n (d j)) ⟶ F)
      (w : ι ≫ π = 0)
      (hS : (ShortComplex.mk ι π w).ShortExact)
      (tail : TwistingFreeRes k n r K) :
      TwistingFreeRes k n (r + 1) F

/-- Transport a twisting-sheaf free resolution along an isomorphism of sheaves. -/
def TwistingFreeRes.ofIso {k : Type u} [Field k] {n r : ℕ}
    {F G : (projectiveSpace k n).Modules} (e : F ≅ G) :
    TwistingFreeRes k n r F → TwistingFreeRes k n r G
  | TwistingFreeRes.free d eF => TwistingFreeRes.free d (eF ≪≫ e)
  | TwistingFreeRes.step d ι π w hS tail =>
    TwistingFreeRes.step d ι (π ≫ e.hom) (by rw [← Category.assoc, w, zero_comp])
      ((ShortComplex.shortExact_iff_of_iso
        (ShortComplex.isoMk (S₁ := ShortComplex.mk ι π w)
          (S₂ := ShortComplex.mk ι (π ≫ e.hom) (by rw [← Category.assoc, w, zero_comp]))
          (Iso.refl _) (Iso.refl _) e (by simp) (by simp))).mp hS) tail

@[simp]
lemma TwistingFreeRes.ofIso_free {k : Type u} [Field k] {n p : ℕ} (d : Fin p → ℤ)
    {F G : (projectiveSpace k n).Modules} (e : F ≅ G)
    (eF : (⨁ fun j : Fin p ↦ twisting k n (d j)) ≅ F) :
    (TwistingFreeRes.free d eF).ofIso e = TwistingFreeRes.free d (eF ≪≫ e) := rfl

private def kernelIsoKernelLift {C : Type*} [Category C] [HasZeroMorphisms C] [HasKernels C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0) :
    kernel f ≅ kernel (kernel.lift g f w) where
  hom := kernel.lift (kernel.lift g f w) (kernel.ι f) (by
    rw [← cancel_mono (kernel.ι g), Category.assoc, kernel.lift_ι, kernel.condition, zero_comp])
  inv := kernel.lift f (kernel.ι (kernel.lift g f w)) (by
    have h := congrArg (· ≫ kernel.ι g) (kernel.condition (kernel.lift g f w))
    rwa [Category.assoc, kernel.lift_ι, zero_comp] at h)
  hom_inv_id := by apply equalizer.hom_ext; simp
  inv_hom_id := by apply equalizer.hom_ext; simp

private lemma exact_sheafMatrixMap_of_range_eq_ker {k : Type u} [Field k] {n p q s : ℕ}
    {d₂ : Fin s → ℕ} {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ}
    {φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k)}
    {ψ : (Fin s → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin q → MvPolynomial (Fin (n + 1)) k)}
    (hφ : IsHomogMap d₁ d₀ φ) (hψ : IsHomogMap d₂ d₁ ψ)
    (hψ_range : LinearMap.range ψ = LinearMap.ker φ) :
    ∃ (w : sheafMatrixMap ψ hψ ≫ sheafMatrixMap φ hφ = 0),
      (ShortComplex.mk (sheafMatrixMap ψ hψ) (sheafMatrixMap φ hφ) w).Exact := by
  let U := projectiveSpaceBasicOpen k n
  have haff (l : Fin (n + 1)) : IsAffineOpen (U l) :=
    Proj.isAffineOpen_basicOpen _ _ ((botHomIdeal k n).mk_X_mem_quotientGrading l) one_pos
  have hcomp0 : sheafMatrixMap ψ hψ ≫ sheafMatrixMap φ hφ = 0 := by
    rw [sheafMatrixMap_comp]
    refine sheafMatrixMap_eq_zero _ ?_
    refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    have hmem : ψ w ∈ LinearMap.ker φ := hψ_range ▸ LinearMap.mem_range_self ψ w
    exact congrFun (LinearMap.mem_ker.mp hmem) i
  refine ⟨hcomp0, ?_⟩
  have : (⨁ fun j : Fin s ↦ twisting k n (-(d₂ j : ℤ))).IsQuasicoherent :=
    isQuasicoherent_biproduct_fin _
  have : (⨁ fun i : Fin q ↦ twisting k n (-(d₁ i : ℤ))).IsQuasicoherent :=
    isQuasicoherent_biproduct_fin _
  have : (⨁ fun i : Fin p ↦ twisting k n (-(d₀ i : ℤ))).IsQuasicoherent :=
    isQuasicoherent_biproduct_fin _
  refine exact_of_exact_on_affine_cover _ U haff (iSup_projectiveSpaceBasicOpen k n) fun l y hy ↦ ?_
  have hy_ker : chartBiproductEquiv k d₁ l y ∈ LinearMap.ker (dehomLinearMap l φ) := by
    rw [LinearMap.mem_ker, ← chartBiproductEquiv_sheafMatrixMap l φ hφ, hy, map_zero]
  have hy_range : chartBiproductEquiv k d₁ l y ∈ LinearMap.range (dehomLinearMap l ψ) := by
    rwa [range_eq_ker_dehomLinearMap l hφ hψ_range]
  obtain ⟨wBar, hwBar⟩ := hy_range
  refine ⟨(chartBiproductEquiv k d₂ l).symm wBar, (chartBiproductEquiv k d₁ l).injective ?_⟩
  rw [chartBiproductEquiv_sheafMatrixMap l ψ hψ, AddEquiv.apply_symm_apply, hwBar]

private lemma twistingFreeRes_kernel_of_gradedFreeRes {k : Type u} [Field k] {n : ℕ} :
    ∀ {r p q : ℕ} {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ}
      (φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
        (Fin p → MvPolynomial (Fin (n + 1)) k))
      (hφ : IsHomogMap d₁ d₀ φ),
      GradedFreeRes k (n + 1) r q d₁ (LinearMap.ker φ) →
      Nonempty (TwistingFreeRes k n r (kernel (sheafMatrixMap φ hφ)))
  | 0, p, q, d₁, d₀, φ, hφ, GradedFreeRes.free s d₂ ψ hψ_hom hψ_inj hψ_range => by
    let U := projectiveSpaceBasicOpen k n
    have haff (l : Fin (n + 1)) : IsAffineOpen (U l) :=
      Proj.isAffineOpen_basicOpen _ _ ((botHomIdeal k n).mk_X_mem_quotientGrading l) one_pos
    obtain ⟨hcomp0, hex⟩ := exact_sheafMatrixMap_of_range_eq_ker hφ hψ_hom hψ_range
    have : (⨁ fun j : Fin s ↦ twisting k n (-(d₂ j : ℤ))).IsQuasicoherent :=
      isQuasicoherent_biproduct_fin _
    have : (⨁ fun i : Fin q ↦ twisting k n (-(d₁ i : ℤ))).IsQuasicoherent :=
      isQuasicoherent_biproduct_fin _
    have : Mono (sheafMatrixMap ψ hψ_hom) := by
      refine mono_of_injective_on_affine_cover (sheafMatrixMap ψ hψ_hom) U haff
        (iSup_projectiveSpaceBasicOpen k n) fun l x y hxy ↦ ?_
      apply (chartBiproductEquiv k d₂ l).injective
      apply injective_dehomLinearMap l hψ_hom hψ_inj
      rw [← chartBiproductEquiv_sheafMatrixMap l ψ hψ_hom,
        ← chartBiproductEquiv_sheafMatrixMap l ψ hψ_hom, hxy]
    exact ⟨TwistingFreeRes.free (fun j ↦ -(d₂ j : ℤ))
      (IsLimit.conePointUniqueUpToIso hex.fIsKernel
        (limit.isLimit (parallelPair (sheafMatrixMap φ hφ) 0)))⟩
  | r + 1, p, q, d₁, d₀, φ, hφ, GradedFreeRes.step s d₂ ψ hψ_hom hψ_range tail => by
    obtain ⟨hcomp0, hex⟩ := exact_sheafMatrixMap_of_range_eq_ker hφ hψ_hom hψ_range
    let π' : (⨁ fun j : Fin s ↦ twisting k n (-(d₂ j : ℤ))) ⟶ kernel (sheafMatrixMap φ hφ) :=
      kernel.lift (sheafMatrixMap φ hφ) (sheafMatrixMap ψ hψ_hom) hcomp0
    have hπ'_epi : Epi π' := hex.epi_kernelLift
    have hker_iso : kernel (sheafMatrixMap ψ hψ_hom) ≅ kernel π' :=
      kernelIsoKernelLift (sheafMatrixMap ψ hψ_hom) (sheafMatrixMap φ hφ) hcomp0
    have ⟨tailRes⟩ := twistingFreeRes_kernel_of_gradedFreeRes ψ hψ_hom tail
    have hS : (ShortComplex.mk (kernel.ι π') π' (kernel.condition π')).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π'))
        inferInstance hπ'_epi
    exact ⟨TwistingFreeRes.step (fun j ↦ -(d₂ j : ℤ)) (kernel.ι π') π' (kernel.condition π') hS
      (tailRes.ofIso hker_iso)⟩

/-- **Finite twisting-sheaf free resolution on `projectiveSpace k n`**: every finite-type
quasi-coherent sheaf `F` on `projectiveSpace k n` admits a finite resolution of length `n + 3`
by finite direct sums of twisting sheaves `𝒪(d j)`. -/
theorem exists_twistingFreeRes (k : Type u) [Field k] (n : ℕ)
    (F : (projectiveSpace k n).Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    Nonempty (TwistingFreeRes k n (n + 3) F) := by
  obtain ⟨N₀, N₁, p, q, -, A₁, hA₁, π, hπ, hw, hex⟩ := exists_polyMatrix_presentation k n F
  have ⟨gres⟩ := graded_hilbert_syzygy k (n + 1) q (fun _ ↦ N₁) (LinearMap.ker A₁)
    (isHomogSubmodule_ker hA₁)
  have ⟨kres⟩ := twistingFreeRes_kernel_of_gradedFreeRes A₁ hA₁ gres
  let σ : (⨁ fun _ : Fin q ↦ twisting k n (-(N₁ : ℤ))) ⟶ kernel π :=
    kernel.lift π (sheafMatrixMap A₁ hA₁) hw
  have hσ_epi : Epi σ := hex.epi_kernelLift
  have hker_iso : kernel (sheafMatrixMap A₁ hA₁) ≅ kernel σ :=
    kernelIsoKernelLift (sheafMatrixMap A₁ hA₁) π hw
  have hS1 : (ShortComplex.mk (kernel.ι σ) σ (kernel.condition σ)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel σ))
      inferInstance hσ_epi
  have hS0 : (ShortComplex.mk (kernel.ι π) π (kernel.condition π)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π))
      inferInstance hπ
  exact ⟨TwistingFreeRes.step (fun _ ↦ -(N₀ : ℤ)) (kernel.ι π) π (kernel.condition π) hS0
    (TwistingFreeRes.step (fun _ ↦ -(N₁ : ℤ)) (kernel.ι σ) σ (kernel.condition σ) hS1
      (kres.ofIso hker_iso))⟩

end ProjectiveSpaceSyzygy

end AlgebraicGeometry
