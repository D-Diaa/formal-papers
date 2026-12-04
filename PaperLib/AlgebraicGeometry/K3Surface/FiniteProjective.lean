/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver

import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous

/-!
# Projectivity of Finite Covers of Projective Schemes

Let `R` be a commutative ring, let `Y` be a projective scheme over `Spec R` (a closed subscheme of
`Proj (Sym_R M₀)` for a finite `R`-module `M₀`), and let `f : X ⟶ Y` be a finite morphism over
`Spec R`. Then `X` is projective over `R`.

## Proof Overview

1. Compose `f` with a closed immersion `Y ⟶ P := Proj (Sym_R M₀)` over `Spec R` to obtain a finite
   morphism `h : X ⟶ P` over `Spec R`.
2. Choose a finite generating family `v : Fin k → M₀` of `M₀`, pull back `𝒪_P(1)` and its global
   sections `s₀ a` associated to `Sym.ι (v a)` along `h` to obtain an invertible sheaf `L` on `X`
   and global sections `s a ∈ Γ(L, ⊤)` whose nonvanishing loci `V a = h⁻¹(D₊(v a))` form a finite
   affine open cover of `X`.
3. Because `h` is finite and `Γ(P, D₊(v a))` is generated as an `R`-algebra by `v b / v a`, each
   `Γ(X, V a)` is generated as an `R`-algebra by the pulled-back fractions `v b / v a` together with
   finitely many module generators `g a l`.
4. By Hartshorne Lemma II.5.14(b) (`Scheme.Modules.exists_map_eq_tmulRight_tensorPowSection`), after
   passing to a single sufficiently high tensor power `L^{⊗ m}` (`m ≥ 1`), all `g a l`, all
   `v b / v a`, and `1` are ratios of global sections `σ j ∈ Γ(L^{⊗ m}, ⊤)` by `s a^{⊗ m}` on `V a`.
5. On each `V a`, dividing `σ` by `s a^{⊗ m}` defines a surjective `R`-algebra map
   `Φ a : Sym_R (J → R) →ₐ[R] Γ(X, V a)` and a morphism `g a : V a ⟶ P' := Proj (Sym_R (J → R))`.
   On overlaps `V a ∩ V b`, the maps differ by powers of a global unit, so
   `TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling` glues `{g a}` to a
   morphism `g : X ⟶ P'` over `Spec R`.
6. Each `g ∣_ D₊(j_a)` is a closed immersion (from surjectivity of `Φ a`), and `g` is proper
   (since `X ↘ Spec R` is proper and `P' ↘ Spec R` is separated), so `(Set.range g)ᶜ` is open with
   empty preimage; Zariski locality on the target gives `IsClosedImmersion g`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Chapter II, Lemma 5.14(b) and
  Section II.7.
* The Stacks Project, Tags 01PW and 01W7 (finite morphisms to projective schemes are projective).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

universe u

noncomputable section

section SectionRatio

variable {X : Scheme.{u}}

/-- The `n`-th tensor power `TauCeti.tensorPow L n` of an invertible `𝒪_X`-module is invertible. -/
private lemma isInvertible_tensorPow (L : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L] :
    ∀ n : ℕ, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (TauCeti.tensorPow L n)
  | 0 => inferInstance
  | n + 1 =>
    let _ := isInvertible_tensorPow L n
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso
      (InvertibleSheaf.tensorProductObjIso
        ⟨L, inferInstance⟩ ⟨TauCeti.tensorPow L n, inferInstance⟩)
      (InvertibleSheaf.tensorProduct
        ⟨L, inferInstance⟩ ⟨TauCeti.tensorPow L n, inferInstance⟩).property

/-- Casting `TauCeti.tensorPow L n₁` to `TauCeti.tensorPow L n₂` along `n₁ = n₂` carries
`tensorPowSection e n₁` to `tensorPowSection e n₂`. -/
private lemma eqToIso_tensorPow_tensorPowSection {L : X.Modules}
    {U : X.Opens} (e : Γ(L, U)) {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    (eqToIso (congrArg (TauCeti.tensorPow L) h)).hom.app U
      (Scheme.Modules.tensorPowSection e n₁) =
    Scheme.Modules.tensorPowSection e n₂ := by
  subst h
  rfl

/-- Given an invertible sheaf `L` and a section `e ∈ Γ(L, U)` vanishing nowhere on `U`, every
section `t ∈ Γ(L, U)` has a unique ratio `sectionRatio he t ∈ Γ(X, U)` with
`sectionRatio he t • e = t`. -/
private def sectionRatio {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {U : X.Opens} {e : Γ(L, U)} (he : U ≤ L.nonvanishingLocus e) (t : Γ(L, U)) : Γ(X, U) :=
  (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he t).choose

private lemma sectionRatio_smul {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {U : X.Opens} {e : Γ(L, U)} (he : U ≤ L.nonvanishingLocus e) (t : Γ(L, U)) :
    sectionRatio he t • e = t :=
  (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he t).choose_spec

private lemma sectionRatio_eq_of_smul {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {U : X.Opens} {e : Γ(L, U)} (he : U ≤ L.nonvanishingLocus e) {r : Γ(X, U)} {t : Γ(L, U)}
    (h : r • e = t) : sectionRatio he t = r :=
  Scheme.Modules.injective_smul_of_le_nonvanishingLocus he ((sectionRatio_smul he t).trans h.symm)

private lemma sectionRatio_self {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {U : X.Opens} {e : Γ(L, U)} (he : U ≤ L.nonvanishingLocus e) :
    sectionRatio he e = 1 :=
  sectionRatio_eq_of_smul he (one_smul _ e)

private lemma sectionRatio_map {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {U W : X.Opens} (i : W ⟶ U) {e : Γ(L, U)} (he : U ≤ L.nonvanishingLocus e)
    (heW : W ≤ L.nonvanishingLocus (L.presheaf.map i.op e)) (t : Γ(L, U)) :
    (X.presheaf.map i.op) (sectionRatio he t) =
      sectionRatio heW (L.presheaf.map i.op t) := by
  symm
  refine sectionRatio_eq_of_smul heW ?_
  rw [← Scheme.Modules.map_smul, sectionRatio_smul]

private lemma sectionRatio_change_basis {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {U : X.Opens} {e₁ e₂ : Γ(L, U)}
    (he₁ : U ≤ L.nonvanishingLocus e₁) (he₂ : U ≤ L.nonvanishingLocus e₂) (t : Γ(L, U)) :
    sectionRatio he₂ t = sectionRatio he₂ e₁ * sectionRatio he₁ t := by
  refine sectionRatio_eq_of_smul he₂ ?_
  rw [mul_comm, mul_smul, sectionRatio_smul, sectionRatio_smul]

private lemma isUnit_sectionRatio {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {U : X.Opens} {e₁ e₂ : Γ(L, U)}
    (he₁ : U ≤ L.nonvanishingLocus e₁) (he₂ : U ≤ L.nonvanishingLocus e₂) :
    IsUnit (sectionRatio he₂ e₁) := by
  refine ⟨⟨sectionRatio he₂ e₁, sectionRatio he₁ e₂, ?_, ?_⟩, rfl⟩
  · rw [← sectionRatio_change_basis he₁ he₂ e₂, sectionRatio_self]
  · rw [← sectionRatio_change_basis he₂ he₁ e₁, sectionRatio_self]

private lemma basicOpen_sectionRatio {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {U : X.Opens} {e : Γ(L, U)} (he : U ≤ L.nonvanishingLocus e) (t : Γ(L, U)) :
    X.basicOpen (sectionRatio he t) = U ⊓ L.nonvanishingLocus t := by
  rw [← inf_eq_left.mpr ((X.basicOpen_le (sectionRatio he t)).trans he),
    ← Scheme.Modules.nonvanishingLocus_smul, sectionRatio_smul,
    inf_eq_right.mpr (L.nonvanishingLocus_le t)]

/-- The left unitor `𝒪_X ⊗ L ≅ L` sends `r ⊗ e` to `r • e`. -/
private lemma leftUnitor_hom_app_tmulRight (L : X.Modules) {U : X.Opens}
    (r : Γ(X, U)) (e : Γ(L, U)) :
    (λ_ L).hom.app U (Scheme.Modules.tmulRight (𝟙_ X.Modules) e
      (show Γ(𝟙_ X.Modules, U) from r)) = r • e := by
  rw [Scheme.Modules.tmulRight_apply]
  have h := congrArg (fun φ ↦ φ.hom (r ⊗ₜ e))
    (CategoryTheory.Functor.LaxMonoidal.left_unitality (Scheme.Modules.sectionsFunctor U) L)
  simp only [Scheme.Modules.sectionsFunctor_ε, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.symm

/-- Pad a global section of `L^{⊗ n}` by tensoring `k` times with a global section `s` of `L`. -/
private def padSection {L : X.Modules} (s : Γ(L, ⊤)) :
    ∀ {n : ℕ} (k : ℕ), Γ(TauCeti.tensorPow L n, ⊤) → Γ(TauCeti.tensorPow L (n + k), ⊤)
  | _, 0, u => u
  | _, k + 1, u => Scheme.Modules.tmulRight L (padSection s k u) s

private lemma map_padSection {L : X.Modules} (s : Γ(L, ⊤)) {U : X.Opens}
    {n : ℕ} (k : ℕ) (u : Γ(TauCeti.tensorPow L n, ⊤)) {r : Γ(X, U)}
    (hu : (TauCeti.tensorPow L n).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op u =
      r • Scheme.Modules.tensorPowSection (L.presheaf.map (homOfLE le_top).op s) n) :
    (TauCeti.tensorPow L (n + k)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (padSection s k u) =
      r • Scheme.Modules.tensorPowSection
        (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) (n + k) := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    change (TauCeti.tensorPow L (n + k + 1)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (Scheme.Modules.tmulRight L (padSection s k u) s) =
      r • Scheme.Modules.tensorPowSection
        (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) (n + k + 1)
    rw [Scheme.Modules.map_tmulRight, ih, Scheme.Modules.tmulRight_smul,
      Scheme.Modules.tensorPowSection_succ]

/-- The nonvanishing locus of `tensorPowSection e n` on `U` contains `U` whenever `U ≤ X_e`. -/
private lemma le_nonvanishingLocus_tensorPowSection {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {U : X.Opens} {e : Γ(L, U)} (he : U ≤ L.nonvanishingLocus e) (n : ℕ) :
    let _ := isInvertible_tensorPow L n
    U ≤ (TauCeti.tensorPow L n).nonvanishingLocus (Scheme.Modules.tensorPowSection e n) := by
  let _ := isInvertible_tensorPow L n
  rw [Scheme.Modules.le_nonvanishingLocus_iff _ (𝟙 U)]
  intro W i
  simpa only [Category.comp_id] using Scheme.Modules.bijective_smul_tensorPowSection e
    (fun W' j ↦ by
      simpa only [Category.comp_id] using
        (Scheme.Modules.le_nonvanishingLocus_iff e (𝟙 U)).mp he W' j) n W i

/-- On a compact quasi-separated scheme `X`, any regular function `g` on the nonvanishing locus
`V = X_s` of a global section `s ∈ Γ(L, ⊤)` lifts to a global section `u ∈ Γ(L^{⊗ n}, ⊤)` with
`u|_V = g • s^{⊗ n}|_V`. -/
private lemma exists_tensorPow_globalSection_of_nonvanishingLocus
    [CompactSpace X] [QuasiSeparatedSpace X]
    {L : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    (s : Γ(L, ⊤)) (g : Γ(X, L.nonvanishingLocus s)) :
    ∃ (n : ℕ) (u : Γ(TauCeti.tensorPow L n, ⊤)),
      (TauCeti.tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op u =
        g • Scheme.Modules.tensorPowSection
          (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n := by
  have hC : IsCompact ((⊤ : X.Opens) : Set X) := isCompact_univ
  have hQS : IsQuasiSeparated ((⊤ : X.Opens) : Set X) :=
    isQuasiSeparated_univ_iff.mpr inferInstance
  obtain ⟨n, t', ht'⟩ :=
    Scheme.Modules.exists_map_eq_tmulRight_tensorPowSection (𝟙_ X.Modules) hC hQS s g
  refine ⟨n, (λ_ (TauCeti.tensorPow L n)).hom.app ⊤ t', ?_⟩
  have hnat : (TauCeti.tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op
      ((λ_ (TauCeti.tensorPow L n)).hom.app ⊤ t') =
      (λ_ (TauCeti.tensorPow L n)).hom.app (L.nonvanishingLocus s)
        ((𝟙_ X.Modules ⊗ TauCeti.tensorPow L n).presheaf.map
          (homOfLE (L.nonvanishingLocus_le s)).op t') :=
    (PresheafOfModules.naturality_apply (λ_ (TauCeti.tensorPow L n)).hom.val
      (homOfLE (L.nonvanishingLocus_le s)).op t').symm
  rw [hnat, ht']
  exact leftUnitor_hom_app_tmulRight (TauCeti.tensorPow L n) g _

end SectionRatio

section PullbackNonvanishing

variable {X Y : Scheme.{u}}

/-- Any open `W` of `X` is contained in `f ⁻¹ᵁ ⊤`. -/
private lemma le_preimage_top (f : X ⟶ Y) (W : X.Opens) : W ≤ f ⁻¹ᵁ ⊤ :=
  fun _ _ ↦ trivial

/-- Identifying `M.restrict U.ι` with `(pullback U.ι).obj M` sends a restricted section over `U` to
its pulled-back global section along `U.ι`. -/
private lemma restrictFunctorIsoPullback_hom_app_top_apply (M : X.Modules) (U : X.Opens)
    (s : Γ(M, U)) :
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app M).app ⊤
      (M.presheaf.map (homOfLE (U.ι_image_le ⊤)).op s) =
      U.ι.pullbackSectionsLE M U ⊤ (fun x _ ↦ x.2) s := by
  have hu := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction U.ι)
    (Scheme.Modules.pullbackPushforwardAdjunction U.ι) M
  have hle : (⊤ : (U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U := fun x _ ↦ x.2
  have hnat : ((Scheme.Modules.pullback U.ι).obj M).presheaf.map (homOfLE hle).op
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app M).app (U.ι ⁻¹ᵁ U)
        (((Scheme.Modules.restrictAdjunction U.ι).unit.app M).app U s)) =
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app M).app ⊤
        ((M.restrict U.ι).presheaf.map (homOfLE hle).op
          (((Scheme.Modules.restrictAdjunction U.ι).unit.app M).app U s)) :=
    (PresheafOfModules.naturality_apply
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app M).val
      (homOfLE hle).op
      (((Scheme.Modules.restrictAdjunction U.ι).unit.app M).app U s)).symm
  have h1 : (((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app M).app (U.ι ⁻¹ᵁ U))
      (((Scheme.Modules.restrictAdjunction U.ι).unit.app M).app U s) =
      U.ι.pullbackSections M U s := by
    rw [Scheme.Hom.pullbackSections_apply, ← hu]
    rfl
  have h2 : U.ι.pullbackSectionsLE M U ⊤ (fun x _ ↦ x.2) s =
      ((Scheme.Modules.pullback U.ι).obj M).presheaf.map (homOfLE hle).op
        (U.ι.pullbackSections M U s) :=
    Scheme.Hom.pullbackSectionsLE_apply U.ι M U ⊤ (fun x _ ↦ x.2) s
  rw [h2, ← h1, hnat]
  congr 1
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  exact ConcreteCategory.congr_hom
    (M.presheaf.map_comp (homOfLE (U.ι.image_preimage_le U)).op
      (U.ι.opensFunctor.map (homOfLE hle)).op) s

/-- Pulling back a trivializing section along a morphism yields a nowhere-vanishing section on the
preimage open. -/
private lemma le_nonvanishingLocus_pullbackSections (h : X ⟶ Y) (L₀ : Y.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y L₀]
    {U : Y.Opens} (e₀ : Γ(L₀, U)) (he₀ : U ≤ L₀.nonvanishingLocus e₀) :
    h ⁻¹ᵁ U ≤ ((Scheme.Modules.pullback h).obj L₀).nonvanishingLocus
      (h.pullbackSections L₀ U e₀) := by
  rw [Scheme.Modules.le_nonvanishingLocus_iff _ (𝟙 (h ⁻¹ᵁ U))]
  intro W i
  -- Represent `e₀` as an isomorphism `𝒪_U ≅ (U.ι)^* L₀` sending `1` to `U.ι.pullbackSectionsLE e₀`.
  let eU : Γ(L₀.restrict U.ι, ⊤) := L₀.presheaf.map (homOfLE (U.ι_image_le ⊤)).op e₀
  have hmapU (T : (U : Scheme.{u}).Opens) :
      (L₀.restrict U.ι).presheaf.map T.leTop.op eU =
        L₀.presheaf.map (homOfLE (U.ι_image_le T)).op e₀ :=
    (ConcreteCategory.congr_hom
      (L₀.presheaf.map_comp (homOfLE (U.ι_image_le ⊤)).op (U.ι.opensFunctor.map T.leTop).op)
      e₀).symm
  let σ₀ : 𝟙_ (U : Scheme.{u}).Modules ⟶ L₀.restrict U.ι :=
    (L₀.restrict U.ι).unitHomEquiv.symm ((L₀.restrict U.ι).sectionsEquivTop.symm eU)
  have hσ₀Iso : IsIso σ₀ := by
    refine TauCeti.SheafOfModules.isIso_unitHomEquiv_symm
      ((L₀.restrict U.ι).sectionsEquivTop.symm eU) fun T ↦ ?_
    rw [PresheafOfModules.sections.eval, Scheme.Modules.sectionsEquivTop_symm_val]
    have hfun : (fun r : Γ((U : Scheme.{u}), T.unop) ↦
          r • (L₀.restrict U.ι).presheaf.map T.unop.leTop.op eU) =
        (fun r : Γ(Y, U.ι ''ᵁ T.unop) ↦
          r • L₀.presheaf.map (homOfLE (U.ι_image_le T.unop)).op e₀) ∘
          (U.ι.appIso T.unop).inv := by
      funext r
      rw [hmapU]
      rfl
    change Function.Bijective fun r : Γ((U : Scheme.{u}), T.unop) ↦
      r • (L₀.restrict U.ι).presheaf.map T.unop.leTop.op eU
    rw [hfun]
    have hbi := (Scheme.Modules.le_nonvanishingLocus_iff e₀ (𝟙 U)).mp he₀ (U.ι ''ᵁ T.unop)
      (homOfLE (U.ι_image_le T.unop))
    have hbi' : Function.Bijective fun r : Γ(Y, U.ι ''ᵁ T.unop) ↦
        r • L₀.presheaf.map (homOfLE (U.ι_image_le T.unop)).op e₀ := by
      simpa only [Category.comp_id] using hbi
    exact hbi'.comp (ConcreteCategory.bijective_of_isIso _)
  let _ : IsIso σ₀ := hσ₀Iso
  let σ : 𝟙_ (U : Scheme.{u}).Modules ⟶ (Scheme.Modules.pullback U.ι).obj L₀ :=
    σ₀ ≫ ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L₀).hom
  have hσIso : IsIso σ := by dsimp only [σ]; infer_instance
  let _ : IsIso σ := hσIso
  -- Pull back `σ` along `fU := h ∣_ U` to obtain an isomorphism `τ : 𝒪_{h⁻¹U} ≅ (h^* L₀)|_{h⁻¹U}`.
  let fU : (h ⁻¹ᵁ U : Scheme.{u}) ⟶ (U : Scheme.{u}) := h ∣_ U
  let τ : 𝟙_ (h ⁻¹ᵁ U : Scheme.{u}).Modules ⟶
      ((Scheme.Modules.pullback h).obj L₀).restrict (h ⁻¹ᵁ U).ι :=
    (Scheme.Modules.pullbackObjUnitIso fU).inv ≫
      (Scheme.Modules.pullback fU).map σ ≫
      (Scheme.Modules.pullbackComp fU U.ι).hom.app L₀ ≫
      (Scheme.Modules.pullbackCongr (morphismRestrict_ι h U)).hom.app L₀ ≫
      (Scheme.Modules.pullbackComp (h ⁻¹ᵁ U).ι h).inv.app L₀ ≫
      ((Scheme.Modules.restrictFunctorIsoPullback (h ⁻¹ᵁ U).ι).app
        ((Scheme.Modules.pullback h).obj L₀)).inv
  have hτIso : IsIso τ := by dsimp only [τ]; infer_instance
  let _ : IsIso τ := hτIso
  -- Compute `τ.app ⊤ 1`.
  have hUtop : (⊤ : (U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U := fun x _ ↦ x.2
  have hσ1 : σ.app ⊤ (1 : Γ((U : Scheme.{u}), ⊤)) =
      U.ι.pullbackSectionsLE L₀ U ⊤ hUtop e₀ := by
    have h2 : σ₀.app ⊤ (1 : Γ((U : Scheme.{u}), ⊤)) = eU := by
      have := TauCeti.SheafOfModules.unitHomEquiv_symm_val_app
        ((L₀.restrict U.ι).sectionsEquivTop.symm eU) (op ⊤) (1 : Γ((U : Scheme.{u}), ⊤))
      rw [PresheafOfModules.sections.eval, Scheme.Modules.sectionsEquivTop_symm_val] at this
      change σ₀.app ⊤ (1 : Γ((U : Scheme.{u}), ⊤)) =
        (1 : Γ((U : Scheme.{u}), ⊤)) •
          (L₀.restrict U.ι).presheaf.map (Opens.leTop (⊤ : (U : Scheme.{u}).Opens)).op eU at this
      rw [one_smul] at this
      have hid : (⊤ : (U : Scheme.{u}).Opens).leTop = 𝟙 ⊤ := rfl
      rw [hid, op_id, CategoryTheory.Functor.map_id] at this
      exact this
    change ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app L₀).app ⊤
      (σ₀.app ⊤ (1 : Γ((U : Scheme.{u}), ⊤))) = _
    rw [h2]
    exact restrictFunctorIsoPullback_hom_app_top_apply L₀ U e₀
  have hτ1 : τ.app ⊤ (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤)) =
      ((Scheme.Modules.pullback h).obj L₀).presheaf.map
        (homOfLE ((h ⁻¹ᵁ U).ι_image_le ⊤)).op
        (h.pullbackSections L₀ U e₀) := by
    change (((Scheme.Modules.restrictFunctorIsoPullback (h ⁻¹ᵁ U).ι).app
      ((Scheme.Modules.pullback h).obj L₀)).inv.app ⊤
        (((Scheme.Modules.pullbackComp (h ⁻¹ᵁ U).ι h).inv.app L₀).app ⊤
          (((Scheme.Modules.pullbackCongr (morphismRestrict_ι h U)).hom.app L₀).app ⊤
            (((Scheme.Modules.pullbackComp fU U.ι).hom.app L₀).app ⊤
              (((Scheme.Modules.pullback fU).map σ).app ⊤
                ((Scheme.Modules.pullbackObjUnitIso fU).inv.app ⊤
                  (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤)))))))) = _
    have hnatσ : ((Scheme.Modules.pullback fU).map σ).app ⊤
        (fU.pullbackSections (𝟙_ (U : Scheme.{u}).Modules) ⊤ (1 : Γ((U : Scheme.{u}), ⊤))) =
        fU.pullbackSections ((Scheme.Modules.pullback U.ι).obj L₀) ⊤
          (σ.app ⊤ (1 : Γ((U : Scheme.{u}), ⊤))) :=
      Scheme.Hom.pullbackSections_naturality fU (𝟙_ _) ⊤ σ (1 : Γ((U : Scheme.{u}), ⊤))
    rw [Scheme.Hom.pullbackObjUnitIso_inv_app_one fU, hnatσ, hσ1]
    have h_eq1 : fU.pullbackSections ((Scheme.Modules.pullback U.ι).obj L₀) ⊤
        (U.ι.pullbackSectionsLE L₀ U ⊤ hUtop e₀) =
        fU.pullbackSectionsLE ((Scheme.Modules.pullback U.ι).obj L₀) ⊤ ⊤ (le_preimage_top fU ⊤)
          (U.ι.pullbackSectionsLE L₀ U ⊤ hUtop e₀) :=
      (Scheme.Hom.pullbackSectionsLE_self fU _ ⊤ _).symm
    rw [h_eq1, Scheme.Hom.pullbackSectionsLE_comp_hom,
      Scheme.Hom.pullbackSectionsLE_congr (h := morphismRestrict_ι h U),
      Scheme.Hom.pullbackSectionsLE_comp]
    · rw [Scheme.Hom.pullbackSectionsLE_self]
      rw [← restrictFunctorIsoPullback_hom_app_top_apply ((Scheme.Modules.pullback h).obj L₀)
        (h ⁻¹ᵁ U) (h.pullbackSections L₀ U e₀)]
      have hinv : ∀ {M₁ M₂ : (h ⁻¹ᵁ U : Scheme.{u}).Modules} (e : M₁ ≅ M₂) (x : Γ(M₁, ⊤)),
          e.inv.app ⊤ (e.hom.app ⊤ x) = x := by
        intro M₁ M₂ e x
        have h1 : Scheme.Modules.Hom.app (e.hom ≫ e.inv) ⊤ =
            Scheme.Modules.Hom.app (𝟙 M₁) ⊤ :=
          congrArg (fun φ : M₁ ⟶ M₁ ↦ Scheme.Modules.Hom.app φ ⊤) e.hom_inv_id
        exact ConcreteCategory.congr_hom h1 x
      exact hinv _ _
    · exact le_rfl
    · exact fun x _ ↦ x.2
  -- Transport bijectivity of `τ.app W'` along `W = (h ⁻¹ᵁ U).ι ''ᵁ W'`.
  let W' : (h ⁻¹ᵁ U : Scheme.{u}).Opens := (h ⁻¹ᵁ U).ι ⁻¹ᵁ W
  have hW' : (h ⁻¹ᵁ U).ι ''ᵁ W' = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr i.le]
  have hbijW' : Function.Bijective (τ.app W') := ConcreteCategory.bijective_of_isIso (τ.app W')
  have hτ_smul (r : Γ((h ⁻¹ᵁ U : Scheme.{u}), W')) :
      τ.app W' (show Γ(𝟙_ (h ⁻¹ᵁ U : Scheme.{u}).Modules, W') from r) =
        r • (((Scheme.Modules.pullback h).obj L₀).restrict (h ⁻¹ᵁ U).ι).presheaf.map W'.leTop.op
          (τ.app ⊤ (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤))) := by
    have hnat : τ.app W' ((𝟙_ (h ⁻¹ᵁ U : Scheme.{u}).Modules).presheaf.map W'.leTop.op
          (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤))) =
        (((Scheme.Modules.pullback h).obj L₀).restrict (h ⁻¹ᵁ U).ι).presheaf.map W'.leTop.op
          (τ.app ⊤ (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤))) :=
      PresheafOfModules.naturality_apply τ.val W'.leTop.op (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤))
    have hmap1 : (𝟙_ (h ⁻¹ᵁ U : Scheme.{u}).Modules).presheaf.map W'.leTop.op
          (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤)) =
        (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), W')) :=
      map_one ((h ⁻¹ᵁ U : Scheme.{u}).presheaf.map W'.leTop.op).hom
    have h1W : τ.app W' (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), W')) =
        (((Scheme.Modules.pullback h).obj L₀).restrict (h ⁻¹ᵁ U).ι).presheaf.map W'.leTop.op
          (τ.app ⊤ (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤))) := by
      rwa [hmap1] at hnat
    have hsm := τ.app_smul (U := W') r (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), W'))
    rw [← h1W, ← hsm]
    congr 1
    exact (mul_one r).symm
  have hbij_smul' : Function.Bijective fun r : Γ((h ⁻¹ᵁ U : Scheme.{u}), W') ↦
      r • (((Scheme.Modules.pullback h).obj L₀).restrict (h ⁻¹ᵁ U).ι).presheaf.map W'.leTop.op
        (τ.app ⊤ (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤))) := by
    have hfun : (fun r : Γ((h ⁻¹ᵁ U : Scheme.{u}), W') ↦
        r • (((Scheme.Modules.pullback h).obj L₀).restrict (h ⁻¹ᵁ U).ι).presheaf.map W'.leTop.op
          (τ.app ⊤ (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤)))) =
        fun r ↦ τ.app W' (show Γ(𝟙_ (h ⁻¹ᵁ U : Scheme.{u}).Modules, W') from r) :=
      funext fun r ↦ (hτ_smul r).symm
    rw [hfun]
    exact hbijW'
  have hmapW : (((Scheme.Modules.pullback h).obj L₀).restrict (h ⁻¹ᵁ U).ι).presheaf.map W'.leTop.op
        (τ.app ⊤ (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤))) =
      ((Scheme.Modules.pullback h).obj L₀).presheaf.map (homOfLE ((h ⁻¹ᵁ U).ι_image_le W')).op
        (h.pullbackSections L₀ U e₀) := by
    rw [hτ1]
    exact (ConcreteCategory.congr_hom
      (((Scheme.Modules.pullback h).obj L₀).presheaf.map_comp
        (homOfLE ((h ⁻¹ᵁ U).ι_image_le ⊤)).op ((h ⁻¹ᵁ U).ι.opensFunctor.map W'.leTop).op)
      (h.pullbackSections L₀ U e₀)).symm
  have hbijX : Function.Bijective fun r : Γ(X, (h ⁻¹ᵁ U).ι ''ᵁ W') ↦
      r • ((Scheme.Modules.pullback h).obj L₀).presheaf.map (homOfLE ((h ⁻¹ᵁ U).ι_image_le W')).op
        (h.pullbackSections L₀ U e₀) := by
    have hfun : (fun r : Γ(X, (h ⁻¹ᵁ U).ι ''ᵁ W') ↦
          r • ((Scheme.Modules.pullback h).obj L₀).presheaf.map
            (homOfLE ((h ⁻¹ᵁ U).ι_image_le W')).op (h.pullbackSections L₀ U e₀)) =
        (fun r : Γ((h ⁻¹ᵁ U : Scheme.{u}), W') ↦
          r • (((Scheme.Modules.pullback h).obj L₀).restrict (h ⁻¹ᵁ U).ι).presheaf.map W'.leTop.op
            (τ.app ⊤ (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤)))) ∘
          ((h ⁻¹ᵁ U).ι.appIso W').hom := by
      funext r
      dsimp only [Function.comp_apply]
      have hact : ((h ⁻¹ᵁ U).ι.appIso W').hom r •
            (((Scheme.Modules.pullback h).obj L₀).restrict (h ⁻¹ᵁ U).ι).presheaf.map W'.leTop.op
              (τ.app ⊤ (1 : Γ((h ⁻¹ᵁ U : Scheme.{u}), ⊤))) =
          ((h ⁻¹ᵁ U).ι.appIso W').inv (((h ⁻¹ᵁ U).ι.appIso W').hom r) •
            ((Scheme.Modules.pullback h).obj L₀).presheaf.map
              (homOfLE ((h ⁻¹ᵁ U).ι_image_le W')).op (h.pullbackSections L₀ U e₀) := by
        rw [hmapW]
        rfl
      rw [hact, ← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
    rw [hfun]
    exact hbij_smul'.comp (ConcreteCategory.bijective_of_isIso _)
  have hfin : ∀ (V : X.Opens) (j : V ⟶ h ⁻¹ᵁ U), (h ⁻¹ᵁ U).ι ''ᵁ W' = V →
      Function.Bijective fun r : Γ(X, V) ↦
        r • ((Scheme.Modules.pullback h).obj L₀).presheaf.map (j ≫ 𝟙 (h ⁻¹ᵁ U)).op
          (h.pullbackSections L₀ U e₀) := by
    rintro V j rfl
    have hj : j ≫ 𝟙 (h ⁻¹ᵁ U) = homOfLE ((h ⁻¹ᵁ U).ι_image_le W') := Subsingleton.elim _ _
    rw [hj]
    exact hbijX
  exact hfin W i hW'

/-- The nonvanishing locus of the pullback of a global section of an invertible sheaf is the
preimage of its nonvanishing locus. -/
private lemma nonvanishingLocus_pullbackSectionsLE (h : X ⟶ Y) (L₀ : Y.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y L₀] (s₀ : Γ(L₀, ⊤)) :
    ((Scheme.Modules.pullback h).obj L₀).nonvanishingLocus
        (h.pullbackSectionsLE L₀ ⊤ ⊤ (le_preimage_top h ⊤) s₀) =
      h ⁻¹ᵁ (L₀.nonvanishingLocus s₀) := by
  ext x
  obtain ⟨U, t, hxU⟩ := Scheme.Modules.exists_mem_trivialization L₀ (h.base x)
  let e₀ : Γ(L₀, U) := Scheme.Modules.trivializationGenerator L₀ t
  have he₀ : U ≤ L₀.nonvanishingLocus e₀ := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]
  let r : Γ(Y, U) := sectionRatio he₀ (L₀.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₀)
  have hr : r • e₀ = L₀.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₀ :=
    sectionRatio_smul he₀ _
  let V : X.Opens := h ⁻¹ᵁ U
  have hxV : x ∈ V := hxU
  let e : Γ((Scheme.Modules.pullback h).obj L₀, V) := h.pullbackSections L₀ U e₀
  have he : V ≤ ((Scheme.Modules.pullback h).obj L₀).nonvanishingLocus e :=
    le_nonvanishingLocus_pullbackSections h L₀ e₀ he₀
  have hsV : ((Scheme.Modules.pullback h).obj L₀).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
      (h.pullbackSectionsLE L₀ ⊤ ⊤ (le_preimage_top h ⊤) s₀) = (h.app U r) • e := by
    have h1 := Scheme.Hom.pullbackSectionsLE_map h L₀ ⊤ V (le_preimage_top h V)
      (homOfLE (le_top : U ≤ ⊤)) le_rfl s₀
    have h2 : ((Scheme.Modules.pullback h).obj L₀).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        (h.pullbackSectionsLE L₀ ⊤ ⊤ (le_preimage_top h ⊤) s₀) =
        h.pullbackSectionsLE L₀ ⊤ V (le_preimage_top h V) s₀ := by
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
        ← Functor.map_comp_apply, ← op_comp, homOfLE_comp]
    rw [h2, ← h1, ← hr, Scheme.Hom.pullbackSectionsLE_self]
    exact map_smulₛₗ (h.pullbackSections L₀ U) r e₀
  have hlocX : V ⊓ ((Scheme.Modules.pullback h).obj L₀).nonvanishingLocus
      (h.pullbackSectionsLE L₀ ⊤ ⊤ (le_preimage_top h ⊤) s₀) = X.basicOpen (h.app U r) := by
    rw [← Scheme.Modules.nonvanishingLocus_map (homOfLE (le_top : V ≤ ⊤)), hsV,
      Scheme.Modules.nonvanishingLocus_smul,
      inf_eq_left.mpr ((X.basicOpen_le (h.app U r)).trans he)]
  have hlocY : U ⊓ L₀.nonvanishingLocus s₀ = Y.basicOpen r := by
    rw [← Scheme.Modules.nonvanishingLocus_map (homOfLE (le_top : U ≤ ⊤)), ← hr,
      Scheme.Modules.nonvanishingLocus_smul,
      inf_eq_left.mpr ((Y.basicOpen_le r).trans he₀)]
  have hpre : V ⊓ h ⁻¹ᵁ (L₀.nonvanishingLocus s₀) = X.basicOpen (h.app U r) := by
    rw [← Scheme.Hom.preimage_inf, hlocY, Scheme.preimage_basicOpen]
  have hmem := congrArg (fun W : X.Opens ↦ x ∈ W) (hlocX.trans hpre.symm)
  have hiff : (x ∈ V ∧ x ∈ ((Scheme.Modules.pullback h).obj L₀).nonvanishingLocus
      (h.pullbackSectionsLE L₀ ⊤ ⊤ (le_preimage_top h ⊤) s₀)) ↔
      (x ∈ V ∧ x ∈ h ⁻¹ᵁ L₀.nonvanishingLocus s₀) := by
    simpa only [Opens.mem_inf] using eq_iff_iff.mp hmem
  exact ⟨fun hx ↦ (hiff.mp ⟨hxV, hx⟩).2, fun hx ↦ (hiff.mpr ⟨hxV, hx⟩).2⟩

end PullbackNonvanishing

section SymmetricAlgebraChartGen

/-- On a standard affine chart `D₊(ι(v a))` of `Proj (Sym_R M₀)` for a spanning family
`v : Fin k → M₀`, the ring `Γ(Proj (Sym_R M₀), D₊(ι(v a)))` is generated as an `R`-algebra by the
degree-zero fractions `ι(v b) / ι(v a)`. -/
private lemma adjoin_awayToSection_eq_top {R M₀ : Type u} [CommRing R] [AddCommMonoid M₀]
    [Module R M₀] {k : ℕ} (v : Fin k → M₀) (hv : Submodule.span R (Set.range v) = ⊤) (a : Fin k) :
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₀
    let P := Proj 𝒜
    let va : _root_.SymmetricAlgebra R M₀ := _root_.SymmetricAlgebra.ι R M₀ (v a)
    let hva : va ∈ 𝒜 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀ (v a)
    let Ua : P.Opens := Proj.basicOpen 𝒜 va
    let _ : Algebra R Γ(P, Ua) :=
      ((P ↘ Spec (.of R)).appLE ⊤ Ua (le_preimage_top (P ↘ Spec (.of R)) Ua)).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom |>.toAlgebra
    Algebra.adjoin R (Set.range fun b : Fin k ↦
      (Proj.awayToSection 𝒜 va).hom
        (HomogeneousLocalization.Away.mk 𝒜 hva 1
          (_root_.SymmetricAlgebra.ι R M₀ (v b))
          (by simpa only [smul_eq_mul, mul_one] using
            TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀ (v b)))) = ⊤ := by
  intro 𝒜 P va hva Ua _
  let gen (b : Fin k) : HomogeneousLocalization.Away 𝒜 va :=
    HomogeneousLocalization.Away.mk 𝒜 hva 1
      (_root_.SymmetricAlgebra.ι R M₀ (v b))
      (by simpa only [smul_eq_mul, mul_one] using
        TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀ (v b))
  -- Check that `awayToSection` intertwines `R → A₀ → Away 𝒜 va` with `R → Γ(P, Ua)`.
  let φR : R →+* HomogeneousLocalization.Away 𝒜 va :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers va)).comp
      (algebraMap R (𝒜 0))
  have hcomp : (Proj.awayToSection 𝒜 va).hom.comp φR = algebraMap R Γ(P, Ua) := by
    have hspec : (P ↘ Spec (.of R)).appLE ⊤ Ua (le_preimage_top (P ↘ Spec (.of R)) Ua) =
        (Scheme.ΓSpecIso (.of R)).hom ≫
          CommRingCat.ofHom (algebraMap R (𝒜 0)) ≫
          CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers va)) ≫
          Proj.awayToSection 𝒜 va := by
      have hover : P ↘ Spec (.of R) =
          Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0))) := by
        rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.projToSpec_def]
      have hmid := Scheme.Hom.appLE_comp_appLE (Proj.toSpecZero 𝒜)
        (Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))) ⊤ ⊤ Ua
        (le_preimage_top _ ⊤) (le_preimage_top _ Ua)
      have hspec1 : (P ↘ Spec (.of R)).appLE ⊤ Ua (le_preimage_top (P ↘ Spec (.of R)) Ua) =
          (Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))).appTop ≫
            (Proj.toSpecZero 𝒜).appLE ⊤ Ua (le_preimage_top (Proj.toSpecZero 𝒜) Ua) := by
        have hcomp_eq : (P ↘ Spec (.of R)).appLE ⊤ Ua (le_preimage_top (P ↘ Spec (.of R)) Ua) =
            (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))).appLE ⊤ Ua
              (le_preimage_top _ Ua) := by
          congr 1
        rw [hcomp_eq, ← hmid]
        congr 1
      rw [hspec1, Proj.toSpecZero_appLE_basicOpen 𝒜 hva one_pos]
      rw [← Category.assoc, ← Category.assoc, Scheme.ΓSpecIso_naturality]
      simp only [Category.assoc]
    ext r
    have h := congrArg (fun f : CommRingCat.of R ⟶ Γ(P, Ua) ↦ f.hom r)
      (by rw [hspec, Iso.inv_hom_id_assoc] :
        (Scheme.ΓSpecIso (.of R)).inv ≫
            (P ↘ Spec (.of R)).appLE ⊤ Ua (le_preimage_top (P ↘ Spec (.of R)) Ua) =
          CommRingCat.ofHom (algebraMap R (𝒜 0)) ≫
            CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers va)) ≫
            Proj.awayToSection 𝒜 va)
    exact h.symm
  -- Now show every element of `Away 𝒜 va` lies in the `R`-subalgebra generated by `{gen b}`.
  rw [eq_top_iff]
  intro x hx
  clear hx
  have hIsoAway : IsIso (Proj.awayToSection 𝒜 va) := by
    rw [← Proj.basicOpenIsoAway_hom 𝒜 va hva one_pos]
    infer_instance
  have hsurj : Function.Surjective (Proj.awayToSection 𝒜 va).hom :=
    (ConcreteCategory.bijective_of_isIso (Proj.awayToSection 𝒜 va)).2
  obtain ⟨z, rfl⟩ := hsurj x
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hva z
  have hp_n : p ∈ 𝒜 n := by simpa only [smul_eq_mul, mul_one] using hp
  have hp' : p ∈ Submodule.span R {q | ∃ l : List (Fin k), l.length = n ∧
      (l.map fun b ↦ _root_.SymmetricAlgebra.ι R M₀ (v b)).prod = q} := by
    rw [← TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span_of_span R M₀ v hv n]
    exact hp_n
  revert hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp'
  · rintro q ⟨l, hl, rfl⟩ hq
    have hprod : ∀ (l' : List (Fin k)) (hq' : (l'.map fun b ↦
        _root_.SymmetricAlgebra.ι R M₀ (v b)).prod ∈ 𝒜 (l'.length • 1)),
        HomogeneousLocalization.Away.mk 𝒜 hva l'.length
          (l'.map fun b ↦ _root_.SymmetricAlgebra.ι R M₀ (v b)).prod hq' =
        (l'.map gen).prod := by
      intro l'
      induction l' with
      | nil =>
        intro _
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.Away.val_mk]
      | cons b l' ih =>
        intro hq'
        have hmem_l : (l'.map fun c ↦ _root_.SymmetricAlgebra.ι R M₀ (v c)).prod ∈
            𝒜 (l'.length • 1) := by
          have h0 := TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule R M₀ (l'.map v)
          simpa only [smul_eq_mul, mul_one, List.map_map, List.length_map, Function.comp_def]
            using h0
        apply HomogeneousLocalization.val_injective
        simp only [List.map_cons, List.prod_cons, HomogeneousLocalization.val_mul,
          HomogeneousLocalization.Away.val_mk, List.length_cons, pow_succ']
        have := congrArg HomogeneousLocalization.val (ih hmem_l)
        simp only [HomogeneousLocalization.Away.val_mk] at this
        rw [← this]
        simp [gen, HomogeneousLocalization.Away.val_mk, Localization.mk_mul, mul_comm]
    subst hl
    rw [hprod l hq, map_list_prod]
    exact Subalgebra.list_prod_mem _ fun y hy ↦ by
      obtain ⟨_, hmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hmem
      exact Algebra.subset_adjoin ⟨b, rfl⟩
  · intro h0
    have hz : HomogeneousLocalization.Away.mk 𝒜 hva n 0 h0 = 0 := by
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.val_mk, Localization.mk_zero]
    rw [hz, map_zero]
    exact zero_mem _
  · intro q₁ q₂ hq₁ hq₂ ih₁ ih₂ hq12
    have hmem₁ : q₁ ∈ 𝒜 (n • 1) := by
      dsimp only [𝒜]
      rw [smul_eq_mul, mul_one,
        TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span_of_span R M₀ v hv n]
      exact hq₁
    have hmem₂ : q₂ ∈ 𝒜 (n • 1) := by
      dsimp only [𝒜]
      rw [smul_eq_mul, mul_one,
        TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span_of_span R M₀ v hv n]
      exact hq₂
    have hadd : HomogeneousLocalization.Away.mk 𝒜 hva n (q₁ + q₂) hq12 =
        HomogeneousLocalization.Away.mk 𝒜 hva n q₁ hmem₁ +
        HomogeneousLocalization.Away.mk 𝒜 hva n q₂ hmem₂ := by
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.val_mk, Localization.add_mk_self]
    rw [hadd, map_add]
    exact add_mem (ih₁ hmem₁) (ih₂ hmem₂)
  · intro r q hq ih hrq
    have hmem : q ∈ 𝒜 (n • 1) := by
      dsimp only [𝒜]
      rw [smul_eq_mul, mul_one,
        TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span_of_span R M₀ v hv n]
      exact hq
    have hsmul : HomogeneousLocalization.Away.mk 𝒜 hva n (r • q) hrq =
        φR r * HomogeneousLocalization.Away.mk 𝒜 hva n q hmem := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk]
      have hφ : (φR r).val = Localization.mk (algebraMap R (_root_.SymmetricAlgebra R M₀) r) 1 := by
        simp only [φR, RingHom.comp_apply, HomogeneousLocalization.fromZeroRingHom]
        exact HomogeneousLocalization.val_mk _
      rw [hφ, Localization.mk_mul, one_mul, Algebra.smul_def]
    rw [hsmul, map_mul]
    have hr_mem : (Proj.awayToSection 𝒜 va).hom (φR r) ∈
        Algebra.adjoin R (Set.range fun b : Fin k ↦ (Proj.awayToSection 𝒜 va).hom (gen b)) := by
      have : (Proj.awayToSection 𝒜 va).hom (φR r) = algebraMap R Γ(P, Ua) r :=
        congrArg (fun f : R →+* Γ(P, Ua) ↦ f r) hcomp
      rw [this]
      exact Subalgebra.algebraMap_mem _ r
    exact mul_mem hr_mem (ih hmem)

end SymmetricAlgebraChartGen

section FiniteProjective

/-- A closed immersion on an open whose preimage is empty. -/
private lemma isClosedImmersion_of_isEmpty {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty X] :
    IsClosedImmersion f := by
  rw [isClosedImmersion_iff]
  refine ⟨⟨fun x ↦ IsEmpty.elim ‹IsEmpty X› x⟩, ?_⟩
  refine ⟨⟨⟨?_⟩, fun x _ ↦ IsEmpty.elim ‹IsEmpty X› x⟩, ?_⟩
  · ext s
    constructor
    · intro _
      refine ⟨∅, isOpen_empty, ?_⟩
      ext x
      exact IsEmpty.elim ‹IsEmpty X› x
    · intro _
      convert isOpen_empty
      ext x
      exact IsEmpty.elim ‹IsEmpty X› x
  · rw [Set.range_eq_empty]
    exact isClosed_empty

/-- Build a `Scheme.OpenCover` from an indexed family of opens with supremum `⊤`. -/
private def openCoverOfISup {X : Scheme.{u}} {ι : Type*} (V : ι → X.Opens)
    (hV : ⨆ a, V a = ⊤) : X.OpenCover where
  I₀ := ULift.{u} ι
  X a := V a.down
  f a := (V a.down).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (hV.symm ▸ Opens.mem_top x)
    exact ⟨ULift.up a, ⟨x, ha⟩, rfl⟩

/-- A proper `R`-scheme `X` admitting an invertible sheaf `Lm` and finitely many global sections
`σ' : J → Γ(Lm, ⊤)` such that the nonvanishing loci `V a = X_{σ'(idx a)}` form a finite affine open
cover on which the ratios `σ' j / σ' (idx a)` generate `Γ(X, V a)` as an `R`-algebra is projective
over `R`. -/
private lemma isProjectiveOver_of_globalSections (R : Type u) [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (Lm : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X Lm]
    {k : ℕ} {J : Type} [Finite J]
    (σ' : J → Γ(Lm, ⊤)) (idx : Fin k → J) (V : Fin k → X.Opens)
    (hVcov : ⨆ a, V a = ⊤) (hVaff : ∀ a, IsAffineOpen (V a))
    (hVeq : ∀ a, Lm.nonvanishingLocus (σ' (idx a)) = V a)
    (hGen : ∀ a,
      let e : Γ(Lm, V a) := Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' (idx a))
      have he : V a ≤ Lm.nonvanishingLocus e := by
        rw [Scheme.Modules.nonvanishingLocus_map, hVeq a]
        exact le_inf le_rfl le_rfl
      let _ : Algebra R Γ(X, V a) :=
        (((X ↘ Spec (.of R)).appLE ⊤ (V a) (le_preimage_top (X ↘ Spec (.of R)) (V a))).hom.comp
          (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
      Algebra.adjoin R (Set.range fun j : J ↦
        sectionRatio he (Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' j))) = ⊤) :
    X.IsProjectiveOver R := by
  let _ : Fintype J := Fintype.ofFinite J
  let _ : DecidableEq J := Classical.decEq J
  let e (a : Fin k) : Γ(Lm, V a) :=
    Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' (idx a))
  have he_nv (a : Fin k) : V a ≤ Lm.nonvanishingLocus (e a) := by
    rw [Scheme.Modules.nonvanishingLocus_map, hVeq a]
    exact le_inf le_rfl le_rfl
  have hσ_aa (a : Fin k) :
      sectionRatio (he_nv a)
        (Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' (idx a))) = 1 :=
    sectionRatio_self (he_nv a)
  -- Construct `P' := Proj (Sym_R (J → R))` and local morphisms `ga : V a ⟶ P'`.
  let M : Type u := J → R
  let _ : Module.Finite R M := inferInstance
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  let P' : Scheme.{u} := Proj 𝒜
  let coord (j : J) : _root_.SymmetricAlgebra R M :=
    _root_.SymmetricAlgebra.ι R M (Pi.single j (1 : R))
  have hcoord (j : J) : coord j ∈ 𝒜 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M _
  let toR (a : Fin k) : R →+* Γ((V a : Scheme.{u}), ⊤) :=
    (((V a).ι ≫ (X ↘ Spec (.of R))).appTop.hom).comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let resV (a : Fin k) : Γ(X, V a) ≃+* Γ((V a : Scheme.{u}), ⊤) :=
    (X.presheaf.mapIso (eqToIso (by simp : (V a).ι ''ᵁ ⊤ = V a)).op).commRingCatIsoToRingEquiv
  have hresV_eq (a : Fin k) :
      (V a).ι.appLE (V a) ⊤ (fun x _ ↦ x.2) =
        (X.presheaf.mapIso (eqToIso (by simp : (V a).ι ''ᵁ ⊤ = V a)).op).hom :=
    (V a).ι_appLE (V a) ⊤ (fun x _ ↦ x.2)
  let Φ (a : Fin k) : _root_.SymmetricAlgebra R M →+* Γ((V a : Scheme.{u}), ⊤) :=
    let _ : Algebra R Γ((V a : Scheme.{u}), ⊤) := (toR a).toAlgebra
    (_root_.SymmetricAlgebra.lift (R := R) (M := M)
      ((Pi.basisFun R J).constr R fun j ↦
        resV a (sectionRatio (he_nv a)
          (Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' j))))).toRingHom
  have hΦ_comm (a : Fin k) (r0 : R) :
      Φ a (algebraMap R (_root_.SymmetricAlgebra R M) r0) = toR a r0 := by
    let _ : Algebra R Γ((V a : Scheme.{u}), ⊤) := (toR a).toAlgebra
    exact (_root_.SymmetricAlgebra.lift (R := R) (M := M)
      ((Pi.basisFun R J).constr R fun j ↦
        resV a (sectionRatio (he_nv a)
          (Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' j))))).commutes r0
  have hΦ_coord (a : Fin k) (j : J) :
      Φ a (coord j) =
        resV a (sectionRatio (he_nv a)
          (Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' j))) := by
    let _ : Algebra R Γ((V a : Scheme.{u}), ⊤) := (toR a).toAlgebra
    dsimp only [Φ, coord]
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, _root_.SymmetricAlgebra.lift_ι_apply,
      ← Pi.basisFun_apply R J j, Module.Basis.constr_basis]
  have hΦ_aa (a : Fin k) : Φ a (coord (idx a)) = 1 := by
    rw [hΦ_coord, hσ_aa, map_one]
  have hΦ_irr (a : Fin k) : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (Φ a) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hΦ_aa a]
    refine Ideal.mem_map_of_mem _ ?_
    change coord (idx a) ∈ HomogeneousIdeal.irrelevant 𝒜
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne _ (hcoord _) one_ne_zero]
  let ga (a : Fin k) : (V a : Scheme.{u}) ⟶ P' :=
    Proj.fromOfGlobalSections 𝒜 (Φ a) (hΦ_irr a)
  -- Glue `{ga}` on overlaps `V a ∩ V b` via `fromOfGlobalSections_eq_of_unit_rescaling`.
  let 𝒰 : X.OpenCover := openCoverOfISup V hVcov
  have hglue : ∀ a b : 𝒰.I₀,
      pullback.fst (𝒰.f a) (𝒰.f b) ≫ ga a.down =
        pullback.snd (𝒰.f a) (𝒰.f b) ≫ ga b.down := by
    rintro ⟨a⟩ ⟨b⟩
    let W := pullback (𝒰.f (ULift.up a)) (𝒰.f (ULift.up b))
    let p₁ : W ⟶ (V a : Scheme.{u}) := pullback.fst (𝒰.f (ULift.up a)) (𝒰.f (ULift.up b))
    let p₂ : W ⟶ (V b : Scheme.{u}) := pullback.snd (𝒰.f (ULift.up a)) (𝒰.f (ULift.up b))
    have hcond : p₁ ≫ (V a).ι = p₂ ≫ (V b).ι := pullback.condition
    let Uab : X.Opens := V a ⊓ V b
    have he_a_ab : Uab ≤ Lm.nonvanishingLocus
        (Lm.presheaf.map (homOfLE (inf_le_left : Uab ≤ V a)).op (e a)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact le_inf le_rfl (inf_le_left.trans (he_nv a))
    have he_b_ab : Uab ≤ Lm.nonvanishingLocus
        (Lm.presheaf.map (homOfLE (inf_le_right : Uab ≤ V b)).op (e b)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact le_inf le_rfl (inf_le_right.trans (he_nv b))
    have hWle : Set.range (p₁ ≫ (V a).ι).base ⊆ Set.range Uab.ι.base := by
      rintro x ⟨w, rfl⟩
      have hxa : (p₁ ≫ (V a).ι).base w ∈ V a := (p₁.base w).2
      have hpt := congrArg (fun f : W ⟶ X ↦ f.base w) hcond
      have hxb : (p₁ ≫ (V a).ι).base w ∈ V b := by
        rw [hpt]
        exact (p₂.base w).2
      exact ⟨⟨(p₁ ≫ (V a).ι).base w, ⟨hxa, hxb⟩⟩, rfl⟩
    let q : W ⟶ (Uab : Scheme.{u}) := IsOpenImmersion.lift Uab.ι (p₁ ≫ (V a).ι) hWle
    have hq_comp : q ≫ Uab.ι = p₁ ≫ (V a).ι := IsOpenImmersion.lift_fac _ _ _
    let cab : Γ(X, Uab)ˣ := (isUnit_sectionRatio he_a_ab he_b_ab).unit
    let resW : Γ(X, Uab) →+* Γ(W, ⊤) :=
      ((q ≫ Uab.ι).appLE Uab ⊤ (fun w _ ↦ (q.base w).2)).hom
    let cW : Γ(W, ⊤)ˣ := cab.map resW
    let _ : Algebra R Γ(W, ⊤) := ((p₁.appTop.hom).comp (toR a)).toAlgebra
    have htoR_eq : (p₁.appTop.hom).comp (toR a) = (p₂.appTop.hom).comp (toR b) := by
      dsimp only [toR]
      ext r
      have h1 : (p₁ ≫ (V a).ι ≫ (X ↘ Spec (.of R))).appTop =
          (p₂ ≫ (V b).ι ≫ (X ↘ Spec (.of R))).appTop := by
        rw [← Category.assoc, hcond, Category.assoc]
      have h2 := congrArg (fun k ↦ k.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) h1
      simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using h2
    let ψ₁ : _root_.SymmetricAlgebra R M →ₐ[R] Γ(W, ⊤) :=
      { toRingHom := p₁.appTop.hom.comp (Φ a)
        commutes' := fun r ↦ by
          change p₁.appTop.hom ((Φ a) (algebraMap R _ r)) = p₁.appTop.hom (toR a r)
          rw [hΦ_comm a r] }
    let ψ₂ : _root_.SymmetricAlgebra R M →ₐ[R] Γ(W, ⊤) :=
      { toRingHom := p₂.appTop.hom.comp (Φ b)
        commutes' := fun r ↦ by
          change p₂.appTop.hom ((Φ b) (algebraMap R _ r)) = p₁.appTop.hom (toR a r)
          rw [hΦ_comm b r]
          exact (congrArg (fun k : R →+* Γ(W, ⊤) ↦ k r) htoR_eq).symm }
    have hψ_ι : ∀ m₀ : M, ψ₂ (_root_.SymmetricAlgebra.ι R M m₀) =
        (cW : Γ(W, ⊤)) * ψ₁ (_root_.SymmetricAlgebra.ι R M m₀) := by
      intro m₀
      have hm₀ : m₀ = ∑ j : J, m₀ j • Pi.single j (1 : R) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hm₀, map_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, map_smul, mul_smul_comm]
      congr 1
      change p₂.appTop.hom (Φ b (coord j)) =
        (cW : Γ(W, ⊤)) * p₁.appTop.hom (Φ a (coord j))
      rw [hΦ_coord b j, hΦ_coord a j]
      have hres₁ (t : Γ(X, V a)) :
          p₁.appTop.hom (resV a t) =
            resW ((X.presheaf.map (homOfLE (inf_le_left : Uab ≤ V a)).op) t) := by
        have h' : (p₁ ≫ (V a).ι).appLE (V a) ⊤ (fun w _ ↦ (p₁.base w).2) t =
            p₁.appTop.hom (resV a t) := by
          have hcomp_app : (p₁ ≫ (V a).ι).appLE (V a) ⊤ (fun w _ ↦ (p₁.base w).2) =
              (V a).ι.appLE (V a) ⊤ (fun x _ ↦ x.2) ≫ p₁.appTop := by
            have hp1 : p₁.appLE ⊤ ⊤ (fun _ _ ↦ trivial) = p₁.appTop :=
              Scheme.Hom.appLE_eq_app (U := ⊤) p₁
            exact (Scheme.Hom.appLE_comp_appLE p₁ (V a).ι (V a) ⊤ ⊤ (fun x _ ↦ x.2)
              (fun _ _ ↦ trivial)).symm.trans (by rw [hp1])
          rw [hcomp_app, hresV_eq a]
          rfl
        rw [← h']
        have h'' : (q ≫ Uab.ι).appLE (V a) ⊤ (fun w _ ↦ (q.base w).2.1) t =
            resW ((X.presheaf.map (homOfLE (inf_le_left : Uab ≤ V a)).op) t) :=
          (ConcreteCategory.congr_hom
            (Scheme.Hom.map_appLE (q ≫ Uab.ι) (U := Uab) (V := ⊤) (fun w _ ↦ (q.base w).2)
              (homOfLE (inf_le_left : Uab ≤ V a)).op) t).symm
        rw [← h'']
        have happ_congr : ∀ {f₁ f₂ : W ⟶ X} (_ : f₁ = f₂) (h₁ : ⊤ ≤ f₁ ⁻¹ᵁ V a)
            (h₂ : ⊤ ≤ f₂ ⁻¹ᵁ V a), f₁.appLE (V a) ⊤ h₁ t = f₂.appLE (V a) ⊤ h₂ t := by
          rintro f _ rfl _ _; rfl
        exact happ_congr hq_comp.symm _ _
      have hres₂ (t : Γ(X, V b)) :
          p₂.appTop.hom (resV b t) =
            resW ((X.presheaf.map (homOfLE (inf_le_right : Uab ≤ V b)).op) t) := by
        have h' : (p₂ ≫ (V b).ι).appLE (V b) ⊤ (fun w _ ↦ (p₂.base w).2) t =
            p₂.appTop.hom (resV b t) := by
          have hcomp_app : (p₂ ≫ (V b).ι).appLE (V b) ⊤ (fun w _ ↦ (p₂.base w).2) =
              (V b).ι.appLE (V b) ⊤ (fun x _ ↦ x.2) ≫ p₂.appTop := by
            have hp2 : p₂.appLE ⊤ ⊤ (fun _ _ ↦ trivial) = p₂.appTop :=
              Scheme.Hom.appLE_eq_app (U := ⊤) p₂
            exact (Scheme.Hom.appLE_comp_appLE p₂ (V b).ι (V b) ⊤ ⊤ (fun x _ ↦ x.2)
              (fun _ _ ↦ trivial)).symm.trans (by rw [hp2])
          rw [hcomp_app, hresV_eq b]
          rfl
        rw [← h']
        have h'' : (q ≫ Uab.ι).appLE (V b) ⊤ (fun w _ ↦ (q.base w).2.2) t =
            resW ((X.presheaf.map (homOfLE (inf_le_right : Uab ≤ V b)).op) t) :=
          (ConcreteCategory.congr_hom
            (Scheme.Hom.map_appLE (q ≫ Uab.ι) (U := Uab) (V := ⊤) (fun w _ ↦ (q.base w).2)
              (homOfLE (inf_le_right : Uab ≤ V b)).op) t).symm
        rw [← h'']
        have happ_congr : ∀ {f₁ f₂ : W ⟶ X} (_ : f₁ = f₂) (h₁ : ⊤ ≤ f₁ ⁻¹ᵁ V b)
            (h₂ : ⊤ ≤ f₂ ⁻¹ᵁ V b), f₁.appLE (V b) ⊤ h₁ t = f₂.appLE (V b) ⊤ h₂ t := by
          rintro f _ rfl _ _; rfl
        exact happ_congr (hcond.symm.trans hq_comp.symm) _ _
      rw [hres₁, hres₂,
        sectionRatio_map (homOfLE (inf_le_left : Uab ≤ V a)) (he_nv a) he_a_ab,
        sectionRatio_map (homOfLE (inf_le_right : Uab ≤ V b)) (he_nv b) he_b_ab]
      have hresσ : Lm.presheaf.map (homOfLE (inf_le_left : Uab ≤ V a)).op
          (Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' j)) =
          Lm.presheaf.map (homOfLE (inf_le_right : Uab ≤ V b)).op
            (Lm.presheaf.map (homOfLE (le_top : V b ≤ ⊤)).op (σ' j)) := by
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
          homOfLE_comp, homOfLE_comp]
      rw [← hresσ, sectionRatio_change_basis he_a_ab he_b_ab, map_mul]
      rfl
    have hdeg : ∀ d, ∀ z ∈ 𝒜 d,
        (p₂.appTop.hom.comp (Φ b)) z =
          (cW : Γ(W, ⊤)) ^ d * (p₁.appTop.hom.comp (Φ a)) z :=
      fun _ _ hz ↦ AlgHom.apply_eq_pow_mul_of_forall_ι_eq ψ₁ ψ₂ (cW : Γ(W, ⊤)) hψ_ι hz
    change p₁ ≫ ga a = p₂ ≫ ga b
    dsimp only [ga]
    rw [Proj.fromOfGlobalSections_naturality, Proj.fromOfGlobalSections_naturality]
    exact (TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling 𝒜
      (p₁.appTop.hom.comp (Φ a)) (p₂.appTop.hom.comp (Φ b)) cW hdeg _).symm
  let gProj : X ⟶ P' := 𝒰.glueMorphisms (fun a ↦ ga a.down) hglue
  have hgProj_ι (a : Fin k) : (V a).ι ≫ gProj = ga a :=
    𝒰.ι_glueMorphisms (fun a ↦ ga a.down) hglue (ULift.up a)
  -- Verify `gProj` lies over `Spec R`.
  have hgProj_over : gProj ≫ (P' ↘ Spec (.of R)) = X ↘ Spec (.of R) := by
    refine 𝒰.hom_ext _ _ fun ⟨a⟩ ↦ ?_
    change (V a).ι ≫ gProj ≫ (P' ↘ Spec (.of R)) = (V a).ι ≫ (X ↘ Spec (.of R))
    rw [← Category.assoc, hgProj_ι a]
    dsimp only [ga]
    rw [Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift (𝒜 := 𝒜) (Φ a) (hΦ_irr a) one_pos
      (hcoord (idx a)) (by rw [hΦ_aa a]; exact isUnit_one)]
    rw [Category.assoc, Category.assoc, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.awayι_projToSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hAlgMap :
        (HomogeneousLocalization.Away.lift 𝒜 (Φ a)
          (by rw [hΦ_aa a]; exact isUnit_one)).comp
          ((HomogeneousLocalization.fromZeroRingHom 𝒜
            (Submonoid.powers (coord (idx a)))).comp (algebraMap R (𝒜 0))) =
        toR a := by
      ext r
      simp only [RingHom.comp_apply]
      exact (HomogeneousLocalization.Away.lift_algebraMap (Φ a)
        (by rw [hΦ_aa a]; exact isUnit_one) (algebraMap R (𝒜 0) r)).trans (hΦ_comm a r)
    rw [hAlgMap]
    dsimp only [toR]
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc]
    simp only [CommRingCat.ofHom_hom]
    have hnat := Scheme.toSpecΓ_naturality ((V a).ι ≫ (X ↘ Spec (.of R)))
    rw [← hnat, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv (.of R), Category.comp_id]
  have hgOver : gProj.IsOver (Spec (.of R)) := ⟨hgProj_over⟩
  let _ : gProj.IsOver (Spec (.of R)) := hgOver
  -- Show `gProj ⁻¹ᵁ D₊(coord (idx a)) = V a`, and `gProj ∣_ D₊(coord (idx a))` is a closed
  -- immersion.
  have hgProj_preimage (a : Fin k) : gProj ⁻¹ᵁ Proj.basicOpen 𝒜 (coord (idx a)) = V a := by
    ext x
    obtain ⟨b, hxb⟩ := Opens.mem_iSup.mp (hVcov.symm ▸ Opens.mem_top x)
    have hpre_b : (V b).ι ⁻¹ᵁ (gProj ⁻¹ᵁ Proj.basicOpen 𝒜 (coord (idx a))) =
        (V b : Scheme.{u}).basicOpen (Φ b (coord (idx a))) := by
      change ((V b).ι ≫ gProj) ⁻¹ᵁ Proj.basicOpen 𝒜 (coord (idx a)) = _
      rw [hgProj_ι b]
      exact Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 (Φ b) (hΦ_irr b) one_pos
        (hcoord (idx a))
    have hmem1 : x ∈ gProj ⁻¹ᵁ Proj.basicOpen 𝒜 (coord (idx a)) ↔
        (⟨x, hxb⟩ : V b) ∈ (V b : Scheme.{u}).basicOpen (Φ b (coord (idx a))) := by
      rw [← hpre_b]
      rfl
    change x ∈ gProj ⁻¹ᵁ Proj.basicOpen 𝒜 (coord (idx a)) ↔ x ∈ V a
    rw [hmem1, hΦ_coord b (idx a)]
    have hbas : (V b).ι ''ᵁ ((V b : Scheme.{u}).basicOpen
        (resV b (sectionRatio (he_nv b)
          (Lm.presheaf.map (homOfLE (le_top : V b ≤ ⊤)).op (σ' (idx a)))))) =
        X.basicOpen (sectionRatio (he_nv b)
          (Lm.presheaf.map (homOfLE (le_top : V b ≤ ⊤)).op (σ' (idx a)))) := by
      let r_ba : Γ(X, V b) := sectionRatio (he_nv b)
        (Lm.presheaf.map (homOfLE (le_top : V b ≤ ⊤)).op (σ' (idx a)))
      have h2 : (V b).ι.appLE (V b) ⊤ (fun x _ ↦ x.2) r_ba = resV b r_ba := by
        rw [hresV_eq b]; rfl
      have hbas1 : (V b : Scheme.{u}).basicOpen (resV b r_ba) =
          (V b).ι ⁻¹ᵁ X.basicOpen r_ba := by
        rw [← h2]
        exact (Scheme.basicOpen_appLE (V b).ι ⊤ (V b) (fun x _ ↦ x.2) r_ba).trans (top_inf_eq _)
      change (V b).ι ''ᵁ ((V b : Scheme.{u}).basicOpen (resV b r_ba)) = X.basicOpen r_ba
      rw [hbas1, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr (X.basicOpen_le _)]
    have hmem2 : (⟨x, hxb⟩ : V b) ∈ (V b : Scheme.{u}).basicOpen
        (resV b (sectionRatio (he_nv b)
          (Lm.presheaf.map (homOfLE (le_top : V b ≤ ⊤)).op (σ' (idx a))))) ↔
        x ∈ X.basicOpen (sectionRatio (he_nv b)
          (Lm.presheaf.map (homOfLE (le_top : V b ≤ ⊤)).op (σ' (idx a)))) := by
      rw [← hbas]
      exact ⟨fun hx ↦ ⟨⟨x, hxb⟩, hx, rfl⟩, fun ⟨⟨y, hyb⟩, hy, hyx⟩ ↦ by cases hyx; exact hy⟩
    rw [hmem2, basicOpen_sectionRatio, Scheme.Modules.nonvanishingLocus_map, hVeq a]
    simp only [Opens.mem_inf, hxb, true_and]
  have hClosedOnChart (a : Fin k) :
      IsClosedImmersion (gProj ∣_ Proj.basicOpen 𝒜 (coord (idx a))) := by
    let ta := coord (idx a)
    let hta := hcoord (idx a)
    let hua : IsUnit (Φ a ta) := by rw [hΦ_aa a]; exact isUnit_one
    have hsurj : Function.Surjective (HomogeneousLocalization.Away.lift 𝒜 (Φ a) hua) := by
      let S : Subring Γ((V a : Scheme.{u}), ⊤) :=
        (HomogeneousLocalization.Away.lift 𝒜 (Φ a) hua).range
      have hcoord_mem (j : J) : Φ a (coord j) ∈ S := by
        refine ⟨HomogeneousLocalization.Away.mk 𝒜 hta 1 (coord j)
          (by simpa only [smul_eq_mul, mul_one] using hcoord j), ?_⟩
        rw [HomogeneousLocalization.Away.lift_mk]
        have hu1 : hua.unit = 1 := Units.ext (by simpa [hua] using hΦ_aa a)
        simp [hu1]
      have hR_mem (r0 : R) : toR a r0 ∈ S := by
        refine ⟨HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers ta)
          (algebraMap R (𝒜 0) r0), ?_⟩
        exact (HomogeneousLocalization.Away.lift_algebraMap (Φ a) hua
          (algebraMap R (𝒜 0) r0)).trans (hΦ_comm a r0)
      intro y
      obtain ⟨y0, rfl⟩ := (resV a).surjective y
      let _ : Algebra R Γ(X, V a) :=
        (((X ↘ Spec (.of R)).appLE ⊤ (V a) (le_preimage_top (X ↘ Spec (.of R)) (V a))).hom.comp
          (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
      have hy0 : y0 ∈ Algebra.adjoin R (Set.range fun j : J ↦
          sectionRatio (he_nv a)
            (Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' j))) := by
        rw [hGen a]
        trivial
      induction hy0 using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        have hmem := hcoord_mem j
        rwa [hΦ_coord a j] at hmem
      | algebraMap r0 =>
        have hEqR : resV a (algebraMap R Γ(X, V a) r0) = toR a r0 := by
          have hcomp_app : ((V a).ι ≫ (X ↘ Spec (.of R))).appTop =
              (X ↘ Spec (.of R)).appLE ⊤ (V a) (le_preimage_top (X ↘ Spec (.of R)) (V a)) ≫
                (V a).ι.appLE (V a) ⊤ (fun x _ ↦ x.2) := by
            have htop : ((V a).ι ≫ (X ↘ Spec (.of R))).appLE ⊤ ⊤ (le_preimage_top _ ⊤) =
                ((V a).ι ≫ (X ↘ Spec (.of R))).appTop :=
              Scheme.Hom.appLE_eq_app (U := ⊤) ((V a).ι ≫ (X ↘ Spec (.of R)))
            exact htop.symm.trans
              (Scheme.Hom.appLE_comp_appLE (V a).ι (X ↘ Spec (.of R)) ⊤ (V a) ⊤
                (le_preimage_top _ _) (fun x _ ↦ x.2)).symm
          have hcomp_app' := hcomp_app
          rw [hresV_eq a] at hcomp_app'
          exact (congrArg (fun k : Γ(Spec (.of R), ⊤) ⟶ Γ((V a : Scheme.{u}), ⊤) ↦
            k.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r0)) hcomp_app').symm
        rw [hEqR]
        exact hR_mem r0
      | add z₁ z₂ _ _ ih₁ ih₂ =>
        rw [map_add]
        exact S.add_mem ih₁ ih₂
      | mul z₁ z₂ _ _ ih₁ ih₂ =>
        rw [map_mul]
        exact S.mul_mem ih₁ ih₂
    have : IsAffine (V a : Scheme.{u}) := hVaff a
    have : IsIso (V a : Scheme.{u}).toSpecΓ := (hVaff a).affine
    have hci1 : IsClosedImmersion (X.isoOfEq (hgProj_preimage a)).hom := inferInstance
    have hci2 : IsClosedImmersion (V a : Scheme.{u}).toSpecΓ := inferInstance
    have hci3 : IsClosedImmersion
        (Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.lift 𝒜 (Φ a) hua))) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    have hci4 : IsClosedImmersion (Proj.basicOpenIsoSpec 𝒜 ta hta one_pos).inv := inferInstance
    have hkey :
        (X.isoOfEq (hgProj_preimage a)).hom ≫
          (V a : Scheme.{u}).toSpecΓ ≫
          Spec.map (CommRingCat.ofHom
            (HomogeneousLocalization.Away.lift 𝒜 (Φ a) hua)) ≫
          (Proj.basicOpenIsoSpec 𝒜 ta hta one_pos).inv =
        gProj ∣_ Proj.basicOpen 𝒜 ta := by
      rw [← cancel_mono (Proj.basicOpen 𝒜 ta).ι]
      simp only [Category.assoc, Proj.basicOpenIsoSpec_inv_ι, morphismRestrict_ι]
      have hga := Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift (𝒜 := 𝒜) (Φ a) (hΦ_irr a)
        one_pos hta hua
      exact (congrArg ((X.isoOfEq (hgProj_preimage a)).hom ≫ ·) hga.symm).trans (by
        change (X.isoOfEq (hgProj_preimage a)).hom ≫ ga a =
          (gProj ⁻¹ᵁ Proj.basicOpen 𝒜 (coord (idx a))).ι ≫ gProj
        rw [← hgProj_ι a, Scheme.isoOfEq_hom_ι_assoc])
    rw [← hkey]
    exact @IsClosedImmersion.comp _ _ _ _ _ hci1
      (@IsClosedImmersion.comp _ _ _ _ _ hci2
        (@IsClosedImmersion.comp _ _ _ _ _ hci3 hci4))
  -- `gProj` is proper, so `(Set.range gProj)ᶜ` is open with empty preimage.
  let _ : IsProper (gProj ≫ (P' ↘ Spec (.of R))) := by
    rw [hgProj_over]
    infer_instance
  have hgProp : IsProper gProj := IsProper.of_comp gProj (P' ↘ Spec (.of R))
  let _ : IsProper gProj := hgProp
  have hClosedRange : IsClosed (Set.range gProj.base) := gProj.isClosedMap.isClosed_range
  let Wopen : P'.Opens := ⟨(Set.range gProj.base)ᶜ, hClosedRange.isOpen_compl⟩
  let coverOpens : Option (Fin k) → P'.Opens
    | none => Wopen
    | some a => Proj.basicOpen 𝒜 (coord (idx a))
  have hP'cov : ⨆ o : Option (Fin k), coverOpens o = ⊤ := by
    refine top_unique fun p _ ↦ ?_
    by_cases hp : p ∈ Set.range gProj.base
    · obtain ⟨x, rfl⟩ := hp
      obtain ⟨a, hxa⟩ := Opens.mem_iSup.mp (hVcov.symm ▸ Opens.mem_top x)
      rw [← hgProj_preimage a] at hxa
      exact Opens.mem_iSup.mpr ⟨some a, hxa⟩
    · exact Opens.mem_iSup.mpr ⟨none, hp⟩
  have hgCI : IsClosedImmersion gProj := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion) coverOpens hP'cov ?_
    rintro (_ | a)
    · have hEmpty : IsEmpty (gProj ⁻¹ᵁ Wopen : Scheme.{u}) :=
        ⟨fun ⟨x, hx⟩ ↦ hx ⟨x, rfl⟩⟩
      exact isClosedImmersion_of_isEmpty (gProj ∣_ Wopen)
    · exact hClosedOnChart a
  exact ⟨⟨M, inferInstance, inferInstance, inferInstance, gProj, hgCI, hgOver⟩⟩

/-- **Finite morphisms to projective schemes are projective**: if `f : X ⟶ Y` is a finite morphism
over `Spec R` and `Y` is projective over `R`, then `X` is projective over `R`. -/
theorem isProjectiveOver_of_isFinite (R : Type u) [CommRing R]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    [Y.IsProjectiveOver R] (f : X ⟶ Y) [IsFinite f] [f.IsOver (Spec (.of R))] :
    X.IsProjectiveOver R := by
  -- Step 1: Embed `Y` into `P = Proj (Sym_R M₀)` and compose with `f`.
  obtain ⟨M₀, _, _, _, i, hi, hiR⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := R) (X := Y)
  let _ : IsClosedImmersion i := hi
  let _ : i.IsOver (Spec (.of R)) := hiR
  let 𝒜₀ := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₀
  let P : Scheme.{u} := Proj 𝒜₀
  let h : X ⟶ P := f ≫ i
  have hhFin : IsFinite h := inferInstance
  let _ : IsFinite h := hhFin
  have hhOver : h.IsOver (Spec (.of R)) := inferInstance
  let _ : h.IsOver (Spec (.of R)) := hhOver
  have hXProp : IsProper (X ↘ Spec (.of R)) := by
    rw [← comp_over f (Spec (.of R))]
    infer_instance
  let _ : IsProper (X ↘ Spec (.of R)) := hXProp
  have hXComp : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  let _ : CompactSpace X := hXComp
  have hXQS : QuasiSeparatedSpace X :=
    quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of R))
  let _ : QuasiSeparatedSpace X := hXQS
  -- Step 2: Pick finite generators `v : Fin k → M₀` of `M₀`, pull back `𝒪_P(1)` and `s₀ a`.
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M₀)
  let va (a : Fin k) : _root_.SymmetricAlgebra R M₀ := _root_.SymmetricAlgebra.ι R M₀ (v a)
  have hva (a : Fin k) : va a ∈ 𝒜₀ 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀ (v a)
  have hUcov : ⨆ a : Fin k, Proj.basicOpen 𝒜₀ (va a) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M₀ v hv
  let L₀ : P.Modules := Proj.twistingSheaf 𝒜₀ 1
  have hL₀inv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P L₀ :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (_root_.SymmetricAlgebra.ι R M₀)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀)
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M₀ id (by simp)) 1
  let _ := hL₀inv
  let L : X.Modules := (Scheme.Modules.pullback h).obj L₀
  let s₀ (a : Fin k) : Γ(L₀, ⊤) := Proj.toTwistingSheaf 𝒜₀ rfl ⊤ ⟨va a, hva a⟩
  let s (a : Fin k) : Γ(L, ⊤) := h.pullbackSectionsLE L₀ ⊤ ⊤ (le_preimage_top h ⊤) (s₀ a)
  let U (a : Fin k) : P.Opens := Proj.basicOpen 𝒜₀ (va a)
  let V (a : Fin k) : X.Opens := L.nonvanishingLocus (s a)
  have hUeq (a : Fin k) : L₀.nonvanishingLocus (s₀ a) = U a :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (_root_.SymmetricAlgebra.ι R M₀)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀)
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M₀ id (by simp)) 1 ⟨va a, hva a⟩
  have hVeq (a : Fin k) : V a = h ⁻¹ᵁ U a := by
    dsimp only [V, s]
    rw [nonvanishingLocus_pullbackSectionsLE, hUeq]
  have hVcov : ⨆ a : Fin k, V a = ⊤ := by
    simp_rw [hVeq]
    rw [← Scheme.Hom.preimage_iSup, hUcov, Scheme.Hom.preimage_top]
  have hUaff (a : Fin k) : IsAffineOpen (U a) :=
    Proj.isAffineOpen_basicOpen 𝒜₀ (va a) (hva a) one_pos
  have hVaff (a : Fin k) : IsAffineOpen (V a) := by
    rw [hVeq]
    exact (hUaff a).preimage h
  -- Step 3: Compute ratios `s b / s a = h^♯(v b / v a)` and pick finite module generators `g a l`.
  let frac (a b : Fin k) : Γ(P, U a) :=
    (Proj.awayToSection 𝒜₀ (va a)).hom
      (HomogeneousLocalization.Away.mk 𝒜₀ (hva a) 1 (va b)
        (by simpa only [smul_eq_mul, mul_one] using hva b))
  have hs₀_ratio (a b : Fin k) :
      L₀.presheaf.map (homOfLE (le_top : U a ≤ ⊤)).op (s₀ b) =
        frac a b • L₀.presheaf.map (homOfLE (le_top : U a ≤ ⊤)).op (s₀ a) := by
    have hb := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := 𝒜₀) 1
      ⟨va b, hva b⟩ (hva a)
    have ha := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := 𝒜₀) 1
      ⟨va a, hva a⟩ (hva a)
    have h1 : HomogeneousLocalization.Away.mk 𝒜₀ (hva a) 1 (va a)
        (by simpa only [smul_eq_mul, mul_one] using hva a) = 1 := by
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.val_mk]
    rw [h1, map_one, one_smul] at ha
    dsimp only [s₀, U, frac]
    rw [Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf, hb, ← ha]
  have hs_ratio (a b : Fin k) :
      L.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (s b) =
        (h.appLE (U a) (V a) (hVeq a).le (frac a b)) •
          L.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (s a) := by
    have hmap (c : Fin k) :
        L.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (s c) =
          h.pullbackSectionsLE L₀ (U a) (V a) (hVeq a).le
            (L₀.presheaf.map (homOfLE (le_top : U a ≤ ⊤)).op (s₀ c)) := by
      dsimp only [s]
      have hcomp := Scheme.Hom.pullbackSectionsLE_map h L₀ ⊤ (V a) (le_preimage_top h (V a))
        (homOfLE (le_top : U a ≤ ⊤)) (hVeq a).le (s₀ c)
      rw [hcomp, Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
        ← Functor.map_comp_apply, ← op_comp, homOfLE_comp]
    rw [hmap b, hmap a, hs₀_ratio a b]
    exact map_smulₛₗ (h.pullbackSectionsLE L₀ (U a) (V a) (hVeq a).le) (frac a b) _
  have hModFin (a : Fin k) :
      let _ : Algebra Γ(P, U a) Γ(X, V a) := (h.appLE (U a) (V a) (hVeq a).le).hom.toAlgebra
      Module.Finite Γ(P, U a) Γ(X, V a) := by
    intro _
    have hfin := hhFin.finite_app (U a) (hUaff a)
    have hmap : (h.appLE (U a) (V a) (hVeq a).le).hom =
        (X.presheaf.map (eqToHom (hVeq a)).op).hom.comp (h.app (U a)).hom := by
      ext r
      rfl
    have hsurj_eq : Function.Surjective (X.presheaf.map (eqToHom (hVeq a)).op).hom :=
      (ConcreteCategory.bijective_of_isIso (X.presheaf.map (eqToHom (hVeq a)).op)).2
    have hfin' : (h.appLE (U a) (V a) (hVeq a).le).hom.Finite := by
      rw [hmap]
      exact (RingHom.Finite.of_surjective _ hsurj_eq).comp hfin
    exact (RingHom.finite_algebraMap).mp hfin'
  have hGen (a : Fin k) : ∃ (r : ℕ) (g : Fin r → Γ(X, V a)),
      let _ : Algebra Γ(P, U a) Γ(X, V a) := (h.appLE (U a) (V a) (hVeq a).le).hom.toAlgebra
      Submodule.span Γ(P, U a) (Set.range g) = ⊤ := by
    let _ : Algebra Γ(P, U a) Γ(X, V a) := (h.appLE (U a) (V a) (hVeq a).le).hom.toAlgebra
    let _ := hModFin a
    exact Module.Finite.exists_fin
  choose r g hg using hGen
  -- Step 4: Lift each `g a l` to a global section of `L^{⊗ n_{a,l}}` and pass to `L^{⊗ m}`.
  have hLift (a : Fin k) (l : Fin (r a)) :
      ∃ (n : ℕ) (u : Γ(TauCeti.tensorPow L n, ⊤)),
        (TauCeti.tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le (s a))).op u =
          g a l • Scheme.Modules.tensorPowSection
            (L.presheaf.map (homOfLE (L.nonvanishingLocus_le (s a))).op (s a)) n :=
    exists_tensorPow_globalSection_of_nonvanishingLocus (s a) (g a l)
  choose nLift uLift huLift using hLift
  let m₀ : ℕ := Finset.univ.sup fun p : Σ a : Fin k, Fin (r a) ↦ nLift p.1 p.2
  let m : ℕ := m₀ + 1
  have hm_ge (a : Fin k) (l : Fin (r a)) : nLift a l ≤ m :=
    (Finset.le_sup (f := fun p : Σ a : Fin k, Fin (r a) ↦ nLift p.1 p.2)
      (Finset.mem_univ ⟨a, l⟩)).trans (Nat.le_succ m₀)
  let Lm : X.Modules := TauCeti.tensorPow L m
  have hLminv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X Lm :=
    isInvertible_tensorPow L m
  let _ := hLminv
  let J : Type := (Fin k × Fin k) ⊕ (Σ a : Fin k, Fin (r a))
  let padToM (a : Fin k) (l : Fin (r a)) : Γ(Lm, ⊤) :=
    (eqToIso (congrArg (TauCeti.tensorPow L) (Nat.add_sub_of_le (hm_ge a l)))).hom.app ⊤
      (padSection (s a) (m - nLift a l) (uLift a l))
  let σ' : J → Γ(Lm, ⊤) := fun j ↦
    match j with
    | Sum.inl (a, b) =>
      Scheme.Modules.tmulRight L (Scheme.Modules.tensorPowSection (s a) m₀) (s b)
    | Sum.inr ⟨a, l⟩ => padToM a l
  let e (a : Fin k) : Γ(Lm, V a) :=
    Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' (Sum.inl (a, a)))
  have he_eq (a : Fin k) : e a =
      Scheme.Modules.tensorPowSection (L.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (s a)) m := by
    dsimp only [e, σ', Lm, m]
    rw [← Scheme.Modules.tensorPowSection_succ, Scheme.Modules.map_tensorPowSection]
  have he_nv (a : Fin k) : V a ≤ Lm.nonvanishingLocus (e a) := by
    rw [he_eq a]
    refine le_nonvanishingLocus_tensorPowSection ?_ m
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact le_inf le_rfl le_rfl
  have hnv_aa (a : Fin k) : Lm.nonvanishingLocus (σ' (Sum.inl (a, a))) = V a := by
    apply le_antisymm
    · intro y hy
      by_contra hya
      obtain ⟨W, tW, hyW⟩ := Scheme.Modules.exists_mem_trivialization L y
      let eW := Scheme.Modules.trivializationGenerator L tW
      have heW : W ≤ L.nonvanishingLocus eW := by
        rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      let rW := sectionRatio heW (L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (s a))
      have hrW : rW • eW = L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (s a) :=
        sectionRatio_smul heW _
      have hσW : Lm.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (σ' (Sum.inl (a, a))) =
          rW ^ m • Scheme.Modules.tensorPowSection eW m := by
        dsimp only [σ', Lm, m]
        rw [← Scheme.Modules.tensorPowSection_succ, Scheme.Modules.map_tensorPowSection,
          ← hrW, Scheme.Modules.tensorPowSection_smul]
      have h1 : W ⊓ Lm.nonvanishingLocus (σ' (Sum.inl (a, a))) = X.basicOpen (rW ^ m) := by
        rw [← Scheme.Modules.nonvanishingLocus_map (homOfLE (le_top : W ≤ ⊤)), hσW,
          Scheme.Modules.nonvanishingLocus_smul,
          inf_eq_left.mpr ((X.basicOpen_le _).trans (le_nonvanishingLocus_tensorPowSection heW m))]
      have h2 : W ⊓ L.nonvanishingLocus (s a) = X.basicOpen rW := by
        rw [← Scheme.Modules.nonvanishingLocus_map (homOfLE (le_top : W ≤ ⊤)), ← hrW,
          Scheme.Modules.nonvanishingLocus_smul,
          inf_eq_left.mpr ((X.basicOpen_le _).trans heW)]
      have hy1 : y ∈ X.basicOpen (rW ^ m) := by
        rw [← h1]
        exact ⟨hyW, hy⟩
      have hy2 : y ∈ X.basicOpen rW := by
        rwa [Scheme.basicOpen_pow _ _ (Nat.succ_pos m₀)] at hy1
      rw [← h2] at hy2
      exact hya hy2.2
    · intro y hy
      have h1 := he_nv a hy
      have h2 : Lm.nonvanishingLocus (e a) = V a ⊓ Lm.nonvanishingLocus (σ' (Sum.inl (a, a))) :=
        Scheme.Modules.nonvanishingLocus_map (homOfLE (le_top : V a ≤ ⊤)) (σ' (Sum.inl (a, a)))
      rw [h2] at h1
      exact h1.2
  have hσ_ab (a b : Fin k) :
      sectionRatio (he_nv a)
        (Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' (Sum.inl (a, b)))) =
        h.appLE (U a) (V a) (hVeq a).le (frac a b) := by
    refine sectionRatio_eq_of_smul (he_nv a) ?_
    dsimp only [σ', Lm, m]
    rw [he_eq a, Scheme.Modules.map_tmulRight, Scheme.Modules.map_tensorPowSection, hs_ratio a b,
      LinearMap.map_smul, Scheme.Modules.tensorPowSection_succ]
  have hσ_gl (a : Fin k) (l : Fin (r a)) :
      sectionRatio (he_nv a)
        (Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' (Sum.inr ⟨a, l⟩))) = g a l := by
    refine sectionRatio_eq_of_smul (he_nv a) ?_
    have hpad := map_padSection (s a) (U := V a) (m - nLift a l) (uLift a l) (huLift a l)
    have hEq := Nat.add_sub_of_le (hm_ge a l)
    have hnat : Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (padToM a l) =
        (eqToIso (congrArg (TauCeti.tensorPow L) hEq)).hom.app (V a)
          ((TauCeti.tensorPow L (nLift a l + (m - nLift a l))).presheaf.map
            (homOfLE (le_top : V a ≤ ⊤)).op (padSection (s a) (m - nLift a l) (uLift a l))) :=
      (PresheafOfModules.naturality_apply
        (eqToIso (congrArg (TauCeti.tensorPow L) hEq)).hom.val
        (homOfLE (le_top : V a ≤ ⊤)).op (padSection (s a) (m - nLift a l) (uLift a l))).symm
    dsimp only [σ']
    rw [hnat, hpad, Scheme.Modules.Hom.app_smul, he_eq a]
    congr 1
    exact (eqToIso_tensorPow_tensorPowSection _ hEq).symm
  -- Step 5: Apply `isProjectiveOver_of_globalSections`.
  refine isProjectiveOver_of_globalSections R Lm σ' (fun a ↦ Sum.inl (a, a)) V hVcov hVaff
    hnv_aa fun a ↦ ?_
  dsimp only
  let _ : Algebra R Γ(X, V a) :=
    (((X ↘ Spec (.of R)).appLE ⊤ (V a) (le_preimage_top (X ↘ Spec (.of R)) (V a))).hom.comp
      (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
  let S := Algebra.adjoin R (Set.range fun j : J ↦
    sectionRatio (he_nv a) (Lm.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op (σ' j)))
  rw [eq_top_iff]
  intro y0 _
  let _ : Algebra Γ(P, U a) Γ(X, V a) := (h.appLE (U a) (V a) (hVeq a).le).hom.toAlgebra
  have hy0 : y0 ∈ Submodule.span Γ(P, U a) (Set.range (g a)) := by
    rw [hg a]
    trivial
  have hU_mem (q : Γ(P, U a)) : h.appLE (U a) (V a) (hVeq a).le q ∈ S := by
    let _ : Algebra R Γ(P, U a) :=
      (((P ↘ Spec (.of R)).appLE ⊤ (U a) (le_preimage_top (P ↘ Spec (.of R)) (U a))).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
    have hq : q ∈ Algebra.adjoin R (Set.range (frac a)) := by
      rw [adjoin_awayToSection_eq_top v hv a]
      trivial
    induction hq using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨b, rfl⟩ := hz
      rw [← hσ_ab a b]
      exact Algebra.subset_adjoin ⟨Sum.inl (a, b), rfl⟩
    | algebraMap r0 =>
      have hEqR : h.appLE (U a) (V a) (hVeq a).le (algebraMap R Γ(P, U a) r0) =
          algebraMap R Γ(X, V a) r0 := by
        have hcomp : (X ↘ Spec (.of R)).appLE ⊤ (V a) (le_preimage_top (X ↘ Spec (.of R)) (V a)) =
            (P ↘ Spec (.of R)).appLE ⊤ (U a) (le_preimage_top (P ↘ Spec (.of R)) (U a)) ≫
              h.appLE (U a) (V a) (hVeq a).le := by
          have hover : h ≫ (P ↘ Spec (.of R)) = X ↘ Spec (.of R) := comp_over h (Spec (.of R))
          have hmid := Scheme.Hom.appLE_comp_appLE h (P ↘ Spec (.of R)) ⊤ (U a) (V a)
            (le_preimage_top (P ↘ Spec (.of R)) (U a)) (hVeq a).le
          rw [hmid]
          congr 1
          exact hover.symm
        exact (congrArg (fun k : Γ(Spec (.of R), ⊤) ⟶ Γ(X, V a) ↦
          k.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r0)) hcomp).symm
      rw [hEqR]
      exact Subalgebra.algebraMap_mem S r0
    | add z₁ z₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact S.add_mem ih₁ ih₂
    | mul z₁ z₂ _ _ ih₁ ih₂ =>
      rw [map_mul]
      exact S.mul_mem ih₁ ih₂
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy0
  · rintro _ ⟨l, rfl⟩
    rw [← hσ_gl a l]
    exact Algebra.subset_adjoin ⟨Sum.inr ⟨a, l⟩, rfl⟩
  · exact S.zero_mem
  · intro z₁ z₂ _ _ ih₁ ih₂
    exact S.add_mem ih₁ ih₂
  · intro q z _ ih
    exact S.mul_mem (hU_mem q) ih

end FiniteProjective

end

end PaperLib.AlgebraicGeometry
