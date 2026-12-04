module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.Pushforward
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver

import PaperLib.AlgebraicGeometry.Modules.Nakayama.Fiber
import PaperLib.AlgebraicGeometry.Modules.Nakayama.LocallyFree
import PaperLib.AlgebraicGeometry.Modules.Nakayama.Vanishing
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Scalars
import TauCeti.AlgebraicGeometry.Cohomology.Localization
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.LocallyBijective
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

/-!
# Serre's Theorem A and Projective Higher Direct Image Coherence

This module proves coherence of higher direct images `R^q f_* M` for morphisms into a locally
Noetherian scheme `Y` that are projective over every affine open `U ⊆ Y`, entirely in Lean with
standard axioms.
Working over a Noetherian ring `R`, it establishes global surjections onto coherent sheaves on
standard projective spaces `ℙ^{n+1}_R` from finite biproducts of negative twisting sheaves,
deduces cohomology finiteness by descending induction on degree, transfers finiteness along
closed immersions to arbitrary projective `R`-schemes, and glues coherence of `R^q f_* M` across
an affine open cover of `Y`.

## Main declarations

* `AlgebraicGeometry.grauert_finCohom_projOver`:
  cohomology finiteness (`Module.Finite R (Cohomology M q)`) for every coherent sheaf `M` on a
  scheme `X` projective over a Noetherian ring `R` and every degree `q : ℕ`.
* `AlgebraicGeometry.isCoherent_higherDirectImage_of_forall_affineOpen_isProjective`:
  target-local projective coherence: if `f : X ⟶ Y` into a locally Noetherian scheme `Y` is
  projective over every affine open `U ⊆ Y`, then `R^q f_* M` is coherent for every coherent
  sheaf `M` on `X` and every `q : ℕ`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Proj.twistingSheaf

universe u

namespace AlgebraicGeometry

/-- Finite biproducts on `X.Modules`, derived from its abelian category structure. -/
local instance instHasFiniteBiproductsModules {X : Scheme.{u}} :
    HasFiniteBiproducts X.Modules :=
  Abelian.hasFiniteBiproducts

section GradedProjHelpers

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜]

private lemma map_homOfLE_comp_apply {X : Scheme.{u}} (M : X.Modules)
    {U V W : X.Opens} (hWV : W ≤ V) (hVU : V ≤ U) (s : Γ(M, U)) :
    M.presheaf.map (homOfLE hWV).op (M.presheaf.map (homOfLE hVU).op s) =
      M.presheaf.map (homOfLE (hWV.trans hVU)).op s :=
  (M.presheaf.map_comp_apply (homOfLE hVU).op (homOfLE hWV).op s).symm

private lemma ringMap_homOfLE_comp_apply {X : Scheme.{u}}
    {U V W : X.Opens} (hWV : W ≤ V) (hVU : V ≤ U) (s : Γ(X, U)) :
    X.presheaf.map (homOfLE hWV).op (X.presheaf.map (homOfLE hVU).op s) =
      X.presheaf.map (homOfLE (hWV.trans hVU)).op s :=
  (X.presheaf.map_comp_apply (homOfLE hVU).op (homOfLE hWV).op s).symm

private def projRatio {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    Γ(Proj 𝒜, Proj.basicOpen 𝒜 f) :=
  Proj.awayToSection 𝒜 f (HomogeneousLocalization.Away.mk 𝒜 hf 1 g (by simpa using hg))

private lemma val_projRatio_apply {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (p : Proj.basicOpen 𝒜 f) :
    ((projRatio (𝒜 := 𝒜) hf hg).1 p).val =
      Localization.mk g ⟨f ^ 1, fun h ↦ p.2 (p.1.isPrime.mem_of_pow_mem 1 h)⟩ :=
  Proj.val_awayToSection_mk_apply hf 1 g (by simpa using hg) p

private lemma basicOpen_projRatio {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    (Proj 𝒜).basicOpen (projRatio (𝒜 := 𝒜) hf hg) = Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g := by
  rw [projRatio, Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]

private lemma val_section_mul (U : (Proj 𝒜).Opens) (a b : Γ(Proj 𝒜, U)) (p : U) :
    ((a * b).1 p).val = (a.1 p).val * (b.1 p).val :=
  HomogeneousLocalization.val_mul (a.1 p) (b.1 p)

private lemma val_section_pow (U : (Proj 𝒜).Opens) (a : Γ(Proj 𝒜, U)) (p : U) :
    ∀ k : ℕ, ((a ^ k).1 p).val = ((a.1 p).val) ^ k
  | 0 => by rw [pow_zero, pow_zero]; exact HomogeneousLocalization.val_one (𝒜 := 𝒜)
  | k + 1 => by rw [pow_succ, pow_succ, val_section_mul, val_section_pow U a p k]

private lemma projRatio_self {f : A} (hf : f ∈ 𝒜 1) : projRatio (𝒜 := 𝒜) hf hf = 1 := by
  refine Subtype.ext <| funext fun p ↦ ?_
  apply HomogeneousLocalization.val_injective (𝒜 := 𝒜)
  let p' : Proj.basicOpen 𝒜 f := ⟨p.1, p.2⟩
  have _ := p'.1.isPrime
  change ((projRatio (𝒜 := 𝒜) hf hf).1 p').val = HomogeneousLocalization.val 1
  rw [val_projRatio_apply, HomogeneousLocalization.val_one (𝒜 := 𝒜)]
  exact (Localization.mk_eq_mk_iff.mpr <| Localization.r_of_eq <| by
    change f * f = f ^ 1 * f; ring).trans
    (Localization.mk_self (⟨f, p'.2⟩ : p'.1.asHomogeneousIdeal.toIdeal.primeCompl))

private lemma projRatio_mul_projRatio {f g h : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hh : h ∈ 𝒜 1) :
    (Proj 𝒜).presheaf.map
        (homOfLE (inf_le_left : Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ _)).op
        (projRatio (𝒜 := 𝒜) hf hg) *
      (Proj 𝒜).presheaf.map
        (homOfLE (inf_le_right : Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ _)).op
        (projRatio (𝒜 := 𝒜) hg hh) =
    (Proj 𝒜).presheaf.map
        (homOfLE (inf_le_left : Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ _)).op
        (projRatio (𝒜 := 𝒜) hf hh) := by
  refine Subtype.ext <| funext fun p ↦ ?_
  apply HomogeneousLocalization.val_injective (𝒜 := 𝒜)
  let p' : (Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g : (Proj 𝒜).Opens) := ⟨p.1, p.2⟩
  let pf : Proj.basicOpen 𝒜 f := ⟨p'.1, p'.2.1⟩
  let pg : Proj.basicOpen 𝒜 g := ⟨p'.1, p'.2.2⟩
  refine (val_section_mul (Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g) _ _ p').trans ?_
  change ((projRatio (𝒜 := 𝒜) hf hg).1 pf).val * ((projRatio (𝒜 := 𝒜) hg hh).1 pg).val =
    ((projRatio (𝒜 := 𝒜) hf hh).1 pf).val
  rw [val_projRatio_apply (𝒜 := 𝒜) hf hg pf, val_projRatio_apply (𝒜 := 𝒜) hg hh pg,
    val_projRatio_apply (𝒜 := 𝒜) hf hh pf, Localization.mk_mul]
  exact Localization.mk_eq_mk_iff.mpr <| Localization.r_of_eq <| by
    change f ^ 1 * (g * h) = (f ^ 1 * g ^ 1) * h; ring

private lemma chartSectionsLinearEquiv_symm_change (d : ℕ) {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (V : (Proj 𝒜).Opens) (hVf : V ≤ Proj.basicOpen 𝒜 f) (hVg : V ≤ Proj.basicOpen 𝒜 g)
    (s : Γ(Proj.twistingSheaf 𝒜 (-(d : ℤ)), V)) :
    (chartSectionsLinearEquiv (-(d : ℤ)) g hg V hVg).symm s =
      (Proj 𝒜).presheaf.map (homOfLE hVf).op (projRatio (𝒜 := 𝒜) hf hg) ^ d *
        (chartSectionsLinearEquiv (-(d : ℤ)) f hf V hVf).symm s := by
  refine Subtype.ext <| funext fun p ↦ ?_
  apply HomogeneousLocalization.val_injective (𝒜 := 𝒜)
  let p' : V := ⟨p.1, p.2⟩
  have hmul : (((((Proj 𝒜).presheaf.map (homOfLE hVf).op (projRatio (𝒜 := 𝒜) hf hg) ^ d *
        (chartSectionsLinearEquiv (-(d : ℤ)) f hf V hVf).symm s).1 p').val)) =
      (((projRatio (𝒜 := 𝒜) hf hg).1 ⟨p'.1, hVf p'.2⟩).val) ^ d *
        (((chartSectionsLinearEquiv (-(d : ℤ)) f hf V hVf).symm s).1 p').val :=
    (val_section_mul V _ _ p').trans (congrArg (· * _) (val_section_pow V _ p' d))
  refine (chartSectionsLinearEquiv_symm_apply_val (-(d : ℤ)) g hg V hVg s p').trans (Eq.trans ?_
    ((congrArg₂ (· * ·)
      (congrArg (· ^ d) (val_projRatio_apply (𝒜 := 𝒜) hf hg ⟨p'.1, hVf p'.2⟩).symm)
      (chartSectionsLinearEquiv_symm_apply_val (-(d : ℤ)) f hf V hVf s p').symm).trans hmul.symm))
  have _ := p'.1.isPrime
  have hpow : (Localization.mk g
      (⟨f ^ 1, fun h ↦ hVf p'.2 (p'.1.isPrime.mem_of_pow_mem 1 h)⟩ :
        p'.1.asHomogeneousIdeal.toIdeal.primeCompl) :
        Localization.AtPrime p'.1.asHomogeneousIdeal.toIdeal) ^ d *
      (chartGenerator (-(-(d : ℤ))) f hf V hVf).1 p' =
      (chartGenerator (-(-(d : ℤ))) g hg V hVg).1 p' := by
    rw [Localization.mk_pow, chartGenerator_apply, chartGenerator_apply, Localization.mk_mul]
    exact Localization.mk_eq_mk_iff.mpr <| Localization.r_of_eq <| by
      have hpos : (-(-(d : ℤ))).toNat = d := by omega
      have hneg : (- -(-(d : ℤ))).toNat = 0 := by omega
      change g ^ (- -(-(d : ℤ))).toNat * (g ^ d * f ^ (-(-(d : ℤ))).toNat) =
        ((f ^ 1) ^ d * f ^ (- -(-(d : ℤ))).toNat) * g ^ (-(-(d : ℤ))).toNat
      rw [hpos, hneg]; ring
  rw [← mul_assoc, mul_comm (_ ^ d), mul_assoc, hpow]

private lemma exists_twistingSheaf_hom {ι : Type*} (x : ι → A) (hx : ∀ j, x j ∈ 𝒜 1)
    (hcov : ⨆ j, Proj.basicOpen 𝒜 (x j) = ⊤) (M : (Proj 𝒜).Modules) (d : ℕ)
    (w : ∀ j : ι, Γ(M, Proj.basicOpen 𝒜 (x j)))
    (hcocycle : ∀ j k : ι,
      M.presheaf.map
          (homOfLE (inf_le_left : Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x k) ≤ _)).op (w j) =
        (Proj 𝒜).presheaf.map
            (homOfLE (inf_le_left : Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x k) ≤ _)).op
            (projRatio (𝒜 := 𝒜) (hx j) (hx k)) ^ d •
          M.presheaf.map
            (homOfLE (inf_le_right : Proj.basicOpen 𝒜 (x j) ⊓ Proj.basicOpen 𝒜 (x k) ≤ _)).op
            (w k)) :
    ∃ φ : Proj.twistingSheaf 𝒜 (-(d : ℤ)) ⟶ M,
      ∀ i : ι, φ.app (Proj.basicOpen 𝒜 (x i))
        (chartGenerator (-(d : ℤ)) (x i) (hx i) (Proj.basicOpen 𝒜 (x i)) le_rfl) = w i := by
  let O := Proj.twistingSheaf 𝒜 (-(d : ℤ))
  let F : TopCat.Sheaf AddCommGrpCat (Proj 𝒜) := ⟨M.presheaf, M.isSheaf⟩
  let U (j : ι) : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (x j)
  let localVal (V : (Proj 𝒜).Opens) (s : Γ(O, V)) (j : ι) : Γ(M, V ⊓ U j) :=
    (chartSectionsLinearEquiv (-(d : ℤ)) (x j) (hx j) (V ⊓ U j) inf_le_right).symm
      (O.presheaf.map (homOfLE inf_le_left).op s) •
      M.presheaf.map (homOfLE inf_le_right).op (w j)
  have hcover (V : (Proj 𝒜).Opens) : V ≤ ⨆ j : ι, V ⊓ U j := fun p hp ↦ by
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcov ▸ Opens.mem_top p)
    exact Opens.mem_iSup.mpr ⟨j, hp, hj⟩
  have hcoord {W₁ W₂ : (Proj 𝒜).Opens} (hW : W₂ ≤ W₁) (m : ι) (h₁ : W₁ ≤ U m) (s : Γ(O, W₁)) :
      (Proj 𝒜).presheaf.map (homOfLE hW).op
        ((chartSectionsLinearEquiv (-(d : ℤ)) (x m) (hx m) W₁ h₁).symm s) =
      (chartSectionsLinearEquiv (-(d : ℤ)) (x m) (hx m) W₂ (hW.trans h₁)).symm
        (O.presheaf.map (homOfLE hW).op s) := by
    apply (chartSectionsLinearEquiv (-(d : ℤ)) (x m) (hx m) W₂ (hW.trans h₁)).injective
    rw [LinearEquiv.apply_symm_apply, ← res_chartSectionsLinearEquiv _ _ _ W₁ h₁ (homOfLE hW),
      LinearEquiv.apply_symm_apply]
  have hcompat (V : (Proj 𝒜).Opens) (s : Γ(O, V)) :
      TopCat.Presheaf.IsCompatible M.presheaf (fun j ↦ V ⊓ U j) (localVal V s) := by
    intro j k
    let W := (V ⊓ U j) ⊓ (V ⊓ U k)
    have hWj : W ≤ U j := inf_le_left.trans inf_le_right
    have hWk : W ≤ U k := inf_le_right.trans inf_le_right
    have hWjk : W ≤ U j ⊓ U k := le_inf hWj hWk
    have hWV : W ≤ V := inf_le_left.trans inf_le_left
    change M.presheaf.map (homOfLE inf_le_left).op (localVal V s j) =
      M.presheaf.map (homOfLE inf_le_right).op (localVal V s k)
    dsimp only [localVal]
    rw [M.map_smul, M.map_smul, map_homOfLE_comp_apply M inf_le_left inf_le_right,
      map_homOfLE_comp_apply M inf_le_right inf_le_right, hcoord inf_le_left j,
      hcoord inf_le_right k, map_homOfLE_comp_apply O inf_le_left inf_le_left,
      map_homOfLE_comp_apply O inf_le_right inf_le_left]
    have hcw : M.presheaf.map (homOfLE hWj).op (w j) =
        (Proj 𝒜).presheaf.map (homOfLE hWj).op (projRatio (𝒜 := 𝒜) (hx j) (hx k)) ^ d •
          M.presheaf.map (homOfLE hWk).op (w k) := by
      have h0 := congrArg (M.presheaf.map (homOfLE hWjk).op) (hcocycle j k)
      rwa [M.map_smul, map_pow, map_homOfLE_comp_apply M hWjk inf_le_left,
        map_homOfLE_comp_apply M hWjk inf_le_right,
        ringMap_homOfLE_comp_apply hWjk inf_le_left] at h0
    rw [hcw, chartSectionsLinearEquiv_symm_change d (hx j) (hx k) W hWj hWk
      (O.presheaf.map (homOfLE hWV).op s), mul_comm (_ ^ d), mul_smul]
  have hex (V : (Proj 𝒜).Opens) (s : Γ(O, V)) :=
    F.existsUnique_gluing' (fun j ↦ V ⊓ U j) V (fun _ ↦ homOfLE inf_le_left)
      (hcover V) (localVal V s) (hcompat V s)
  let appFun (V : (Proj 𝒜).Opens) (s : Γ(O, V)) : Γ(M, V) := (hex V s).choose
  have happSpec (V s j) : M.presheaf.map (homOfLE inf_le_left).op (appFun V s) = localVal V s j :=
    (hex V s).choose_spec.1 j
  have happAdd (V s₁ s₂) : appFun V (s₁ + s₂) = appFun V s₁ + appFun V s₂ :=
    F.eq_of_locally_eq' (fun j ↦ V ⊓ U j) V (fun _ ↦ homOfLE inf_le_left) (hcover V) _ _ fun j ↦ by
      change M.presheaf.map _ _ = M.presheaf.map _ _
      rw [map_add, happSpec, happSpec, happSpec]; dsimp only [localVal]
      rw [map_add, map_add, add_smul]
  have happSmul (V r s) : appFun V (r • s) = r • appFun V s :=
    F.eq_of_locally_eq' (fun j ↦ V ⊓ U j) V (fun _ ↦ homOfLE inf_le_left) (hcover V) _ _ fun j ↦ by
      change M.presheaf.map _ _ = M.presheaf.map _ _
      rw [M.map_smul, happSpec, happSpec]; dsimp only [localVal]
      rw [O.map_smul, _root_.map_smul, smul_assoc]
  have happNat {V₁ V₂ : (Proj 𝒜).Opens} (h : V₂ ≤ V₁) (s : Γ(O, V₁)) :
      appFun V₂ (O.presheaf.map (homOfLE h).op s) = M.presheaf.map (homOfLE h).op (appFun V₁ s) :=
    F.eq_of_locally_eq' (fun j ↦ V₂ ⊓ U j) V₂ (fun _ ↦ homOfLE inf_le_left)
      (hcover V₂) _ _ fun j ↦ by
        change M.presheaf.map _ _ = M.presheaf.map _ _
        rw [happSpec, map_homOfLE_comp_apply M inf_le_left h,
          ← map_homOfLE_comp_apply M (inf_le_inf_right (U j) h) inf_le_left, happSpec]
        dsimp only [localVal]
        rw [M.map_smul, map_homOfLE_comp_apply M (inf_le_inf_right (U j) h) inf_le_right,
          hcoord (inf_le_inf_right (U j) h) j, map_homOfLE_comp_apply O inf_le_left h,
          map_homOfLE_comp_apply O (inf_le_inf_right (U j) h) inf_le_left]
  let φ : O ⟶ M := ⟨PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun := appFun V.unop
          map_zero' := by have h := happSmul V.unop 0 0; rwa [zero_smul, zero_smul] at h
          map_add' := happAdd V.unop }
      naturality {V₁ V₂} i := by
        ext s
        have hi : i.unop = homOfLE i.unop.le := Subsingleton.elim _ _
        change appFun V₂.unop (O.presheaf.map i s) = M.presheaf.map i (appFun V₁.unop s)
        rw [show i = (homOfLE i.unop.le).op from congrArg op hi]
        exact happNat i.unop.le s }
    (fun V r s ↦ happSmul V.unop r s)⟩
  refine ⟨φ, fun i ↦ F.eq_of_locally_eq' (fun j ↦ U i ⊓ U j) (U i)
    (fun _ ↦ homOfLE inf_le_left) (fun p hp ↦ Opens.mem_iSup.mpr ⟨i, hp, hp⟩) _ _ fun j ↦ ?_⟩
  change M.presheaf.map (homOfLE inf_le_left).op (appFun (U i) _) = _
  rw [happSpec, hcocycle i j]
  dsimp only [localVal]
  congr 1
  rw [chartSectionsLinearEquiv_symm_change d (hx i) (hx j) (U i ⊓ U j) inf_le_left inf_le_right]
  have hone : (chartSectionsLinearEquiv (-(d : ℤ)) (x i) (hx i) (U i ⊓ U j) inf_le_left).symm
      (O.presheaf.map (homOfLE inf_le_left).op
        (chartGenerator (-(d : ℤ)) (x i) (hx i) (U i) le_rfl)) = 1 := by
    apply (chartSectionsLinearEquiv (-(d : ℤ)) (x i) (hx i) (U i ⊓ U j) inf_le_left).injective
    rw [LinearEquiv.apply_symm_apply, chartSectionsLinearEquiv_apply, one_smul]
    exact res_chartGenerator (-(d : ℤ)) (x i) (hx i) (U i) le_rfl (homOfLE inf_le_left)
  rw [hone, mul_one]

end GradedProjHelpers

section SerreTheoremA

variable (R : Type u) [CommRing R] (n : ℕ)

private abbrev stdGraded :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R)

private abbrev stdProj : Scheme.{u} := Proj (stdGraded R n)

private def stdCoord (i : Fin (n + 2)) : SymmetricAlgebra R (Fin (n + 2) → R) :=
  SymmetricAlgebra.ι R (Fin (n + 2) → R) (Pi.single i 1)

private lemma stdCoord_mem (i : Fin (n + 2)) : stdCoord R n i ∈ stdGraded R n 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin (n + 2) → R) (Pi.single i 1)

private abbrev stdOpen (i : Fin (n + 2)) : (stdProj R n).Opens :=
  Proj.basicOpen (stdGraded R n) (stdCoord R n i)

private lemma isAffineOpen_stdOpen (i : Fin (n + 2)) : IsAffineOpen (stdOpen R n i) :=
  Proj.isAffineOpen_basicOpen (stdGraded R n) (stdCoord R n i) (stdCoord_mem R n i) Nat.one_pos

private lemma iSup_stdOpen_eq_top : ⨆ i, stdOpen R n i = ⊤ :=
  TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (n + 2) → R)
    (fun i ↦ Pi.single i 1) <| by
    rw [← (Pi.basisFun R (Fin (n + 2))).span_eq]; congr 1; ext v; simp [Pi.basisFun_apply]

private abbrev stdRatio (j i : Fin (n + 2)) : Γ(stdProj R n, stdOpen R n j) :=
  projRatio (𝒜 := stdGraded R n) (stdCoord_mem R n j) (stdCoord_mem R n i)

private theorem exists_hom_twistingSheaf_hit_section (M : (stdProj R n).Modules) [M.IsQuasicoherent]
    (i : Fin (n + 2)) (t : Γ(M, stdOpen R n i)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ φ : Proj.twistingSheaf (stdGraded R n) (-(d : ℤ)) ⟶ M,
      φ.app (stdOpen R n i)
        (chartGenerator (-(d : ℤ)) (stdCoord R n i) (stdCoord_mem R n i)
          (stdOpen R n i) le_rfl) = t := by
  choose Nj uj huj using fun j : Fin (n + 2) ↦
    M.exists_pow_smul_eq_map (isAffineOpen_stdOpen R n j) (stdRatio R n j i)
      (basicOpen_projRatio (stdCoord_mem R n j) (stdCoord_mem R n i)) inf_le_left
      (M.presheaf.map (homOfLE inf_le_right).op t)
  let N : ℕ := Finset.univ.sup Nj
  let u (j : Fin (n + 2)) : Γ(M, stdOpen R n j) :=
    if h : j = i then h ▸ t else stdRatio R n j i ^ (N - Nj j) • uj j
  have hu (j : Fin (n + 2)) :
      (stdProj R n).presheaf.map (homOfLE (inf_le_left : stdOpen R n j ⊓ stdOpen R n i ≤ _)).op
          (stdRatio R n j i) ^ N •
        M.presheaf.map (homOfLE (inf_le_right : stdOpen R n j ⊓ stdOpen R n i ≤ _)).op t =
      M.presheaf.map (homOfLE (inf_le_left : stdOpen R n j ⊓ stdOpen R n i ≤ _)).op (u j) := by
    by_cases hji : j = i
    · subst hji; simp only [u, dite_true, stdRatio, projRatio_self, map_one, one_pow, one_smul]
    · rw [show u j = stdRatio R n j i ^ (N - Nj j) • uj j from by simp [u, hji], M.map_smul,
        map_pow, ← huj j, ← mul_smul, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup (f := Nj) (Finset.mem_univ j))]
  have hexK (p : Fin (n + 2) × Fin (n + 2)) :
      ∃ K : ℕ, (stdProj R n).presheaf.map
          (homOfLE (inf_le_left : stdOpen R n p.1 ⊓ stdOpen R n p.2 ≤ _)).op
          (stdRatio R n p.1 i) ^ K •
        (M.presheaf.map (homOfLE (inf_le_left : stdOpen R n p.1 ⊓ stdOpen R n p.2 ≤ _)).op (u p.1) -
          (stdProj R n).presheaf.map
              (homOfLE (inf_le_left : stdOpen R n p.1 ⊓ stdOpen R n p.2 ≤ _)).op
              (stdRatio R n p.1 p.2) ^ N •
            M.presheaf.map (homOfLE (inf_le_right : stdOpen R n p.1 ⊓ stdOpen R n p.2 ≤ _)).op
              (u p.2)) = 0 := by
    let j := p.1; let k := p.2; let W := stdOpen R n j ⊓ stdOpen R n k
    have hWeq : W = (stdProj R n).basicOpen (stdRatio R n j k) :=
      (basicOpen_projRatio (stdCoord_mem R n j) (stdCoord_mem R n k)).symm
    have hWaff : IsAffineOpen W := hWeq ▸ (isAffineOpen_stdOpen R n j).basicOpen (stdRatio R n j k)
    let rjiW : Γ(stdProj R n, W) :=
      (stdProj R n).presheaf.map (homOfLE inf_le_left).op (stdRatio R n j i)
    have hbasic : (stdProj R n).basicOpen rjiW = W ⊓ stdOpen R n i := by
      rw [(stdProj R n).basicOpen_res,
        basicOpen_projRatio (stdCoord_mem R n j) (stdCoord_mem R n i)]
      ext x; simp only [W, Opens.coe_inf, Set.mem_inter_iff]; tauto
    refine M.exists_pow_smul_eq_zero_of_isCompact hWaff.isCompact rjiW _ ?_
    rw [basicOpenRestrict_apply]
    have hle_j : (stdProj R n).basicOpen rjiW ≤ stdOpen R n j ⊓ stdOpen R n i :=
      hbasic.le.trans (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    have hle_k : (stdProj R n).basicOpen rjiW ≤ stdOpen R n k ⊓ stdOpen R n i :=
      hbasic.le.trans (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    have hle_W : (stdProj R n).basicOpen rjiW ≤ W := (stdProj R n).basicOpen_le rjiW
    have hResEq (a : Fin (n + 2))
        (ha : (stdProj R n).basicOpen rjiW ≤ stdOpen R n a ⊓ stdOpen R n i)
        (hWa : W ≤ stdOpen R n a) :
        M.presheaf.map (homOfLE hle_W).op (M.presheaf.map (homOfLE hWa).op (u a)) =
        (stdProj R n).presheaf.map (homOfLE (ha.trans inf_le_left)).op (stdRatio R n a i) ^ N •
          M.presheaf.map (homOfLE (ha.trans inf_le_right)).op t := by
      have h0 := congrArg (M.presheaf.map (homOfLE ha).op) (hu a).symm
      rw [M.map_smul, map_pow, map_homOfLE_comp_apply M ha inf_le_left,
        map_homOfLE_comp_apply M ha inf_le_right, ringMap_homOfLE_comp_apply ha inf_le_left] at h0
      rw [map_homOfLE_comp_apply M hle_W hWa]; exact h0
    have hprod := congrArg ((stdProj R n).presheaf.map (homOfLE hle_W).op)
      (projRatio_mul_projRatio (stdCoord_mem R n j) (stdCoord_mem R n k) (stdCoord_mem R n i))
    rw [map_mul, ← (stdProj R n).presheaf.map_comp_apply, ← (stdProj R n).presheaf.map_comp_apply,
      ← (stdProj R n).presheaf.map_comp_apply] at hprod
    rw [map_sub, M.map_smul, map_pow, hResEq j hle_j inf_le_left, hResEq k hle_k inf_le_right,
      ← (stdProj R n).presheaf.map_comp_apply, ← mul_smul, ← mul_pow]
    exact sub_eq_zero.mpr <| congrArg (· ^ N • _) hprod.symm
  choose Kjk hKjk using hexK
  let K : ℕ := Finset.univ.sup Kjk
  refine ⟨N + K, fun d hd ↦ ?_⟩
  let m : ℕ := d - N
  let w (j : Fin (n + 2)) : Γ(M, stdOpen R n j) := stdRatio R n j i ^ m • u j
  have hcocycle (j k : Fin (n + 2)) :
      M.presheaf.map (homOfLE (inf_le_left : stdOpen R n j ⊓ stdOpen R n k ≤ _)).op (w j) =
        (stdProj R n).presheaf.map
            (homOfLE (inf_le_left : stdOpen R n j ⊓ stdOpen R n k ≤ _)).op (stdRatio R n j k) ^ d •
          M.presheaf.map (homOfLE (inf_le_right : stdOpen R n j ⊓ stdOpen R n k ≤ _)).op (w k) := by
    dsimp only [w]
    rw [M.map_smul, M.map_smul, map_pow, map_pow]
    have hle : Kjk (j, k) ≤ m :=
      (Finset.le_sup (f := Kjk) (Finset.mem_univ (j, k))).trans (by omega)
    have hzero : (stdProj R n).presheaf.map
          (homOfLE (inf_le_left : stdOpen R n j ⊓ stdOpen R n k ≤ _)).op (stdRatio R n j i) ^ m •
        (M.presheaf.map (homOfLE (inf_le_left : stdOpen R n j ⊓ stdOpen R n k ≤ _)).op (u j) -
          (stdProj R n).presheaf.map
              (homOfLE (inf_le_left : stdOpen R n j ⊓ stdOpen R n k ≤ _)).op
              (stdRatio R n j k) ^ N •
            M.presheaf.map (homOfLE (inf_le_right : stdOpen R n j ⊓ stdOpen R n k ≤ _)).op
              (u k)) = 0 := by
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hKjk (j, k), smul_zero]
    rw [smul_sub, sub_eq_zero] at hzero
    rw [hzero, ← projRatio_mul_projRatio (stdCoord_mem R n j) (stdCoord_mem R n k)
      (stdCoord_mem R n i), mul_pow, ← mul_smul, ← mul_smul]
    congr 1; rw [← show N + m = d by omega, pow_add]; ring
  obtain ⟨φ, hφ⟩ := exists_twistingSheaf_hom (stdCoord R n) (stdCoord_mem R n)
    (iSup_stdOpen_eq_top R n) M d w hcocycle
  exact ⟨φ, (hφ i).trans <| by simp [w, u, stdRatio, projRatio_self]⟩

private theorem epi_of_surjective_on_affineCover {X : Scheme.{u}} {F M : X.Modules}
    [M.IsQuasicoherent] {ι : Type*} (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : ⨆ i, U i = ⊤) (φ : F ⟶ M)
    (hsurj : ∀ i, Function.Surjective (φ.app (U i))) : Epi φ := by
  rw [epi_iff_forall_surjective_stalkMap]
  intro x y
  obtain ⟨i, hx⟩ := Opens.mem_iSup.mp (hcover ▸ Opens.mem_top x)
  let x' : U i := ⟨x, hx⟩
  have _ := M.isLocalizedModule_germₗ x' (hU i)
  obtain ⟨⟨a, c⟩, hac⟩ := IsLocalizedModule.surj
    ((hU i).primeIdealOf x').asIdeal.primeCompl (M.germₗ x') y
  obtain ⟨b, hb⟩ := hsurj i a
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf x'
  have _ := (hU i).isLocalization_stalk x'
  obtain ⟨v, hv⟩ := IsLocalization.map_units (X.presheaf.stalk x'.1) c
  refine ⟨(v⁻¹ : (X.presheaf.stalk x)ˣ) • F.presheaf.germ (U i) x hx b, ?_⟩
  change (stalkMap φ x) (((v⁻¹ : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x) • _) = y
  rw [(stalkMap φ x).map_smul, stalkMap_germ, hb]
  have hac' : (v : X.presheaf.stalk x) • y = M.presheaf.germ (U i) x hx a := by
    rw [hv]; exact hac.trans (germₗ_apply M x' a)
  rw [← hac', ← mul_smul, Units.inv_mul, one_smul]

private theorem exists_epi_biproduct_twistingSheaf (M : (stdProj R n).Modules) [M.IsCoherent] :
    ∃ (d m : ℕ)
      (φ : (⨁ (fun _ : Fin m ↦ Proj.twistingSheaf (stdGraded R n) (-(d : ℤ)))) ⟶ M),
      Epi φ := by
  choose s hs using fun i : Fin (n + 2) ↦
    have _ := M.isCoherent_sections_of_isAffineOpen (stdOpen R n i) (isAffineOpen_stdOpen R n i)
    (inferInstance : Module.Finite Γ(stdProj R n, stdOpen R n i) Γ(M, stdOpen R n i)).fg_top
  let G : Type u := Σ i : Fin (n + 2), { t : Γ(M, stdOpen R n i) // t ∈ s i }
  let m := Fintype.card G
  let e : Fin m ≃ G := (Fintype.equivFin G).symm
  choose d₀ hd₀ using fun k : Fin m ↦ exists_hom_twistingSheaf_hit_section R n M (e k).1 (e k).2.1
  let d : ℕ := Finset.univ.sup d₀
  choose ψ hψ using fun k : Fin m ↦ hd₀ k d (Finset.le_sup (f := d₀) (Finset.mem_univ k))
  let O := Proj.twistingSheaf (stdGraded R n) (-(d : ℤ))
  let φ : (⨁ fun _ : Fin m ↦ O) ⟶ M := biproduct.desc ψ
  refine ⟨d, m, φ, epi_of_surjective_on_affineCover (stdOpen R n) (isAffineOpen_stdOpen R n)
    (iSup_stdOpen_eq_top R n) φ fun i ↦ ?_⟩
  let φi : Γ(⨁ fun _ : Fin m ↦ O, stdOpen R n i) →ₗ[Γ(stdProj R n, stdOpen R n i)]
      Γ(M, stdOpen R n i) := ((sectionsFunctor (stdOpen R n i)).map φ).hom
  have hspan : (⊤ : Submodule Γ(stdProj R n, stdOpen R n i) Γ(M, stdOpen R n i)) ≤
      LinearMap.range φi := by
    rw [← hs i, Submodule.span_le]
    rintro t ht
    let k : Fin m := e.symm ⟨i, ⟨t, ht⟩⟩
    have hek : e k = ⟨i, ⟨t, ht⟩⟩ := e.apply_symm_apply _
    let g := chartGenerator (-(d : ℤ)) (stdCoord R n i) (stdCoord_mem R n i) (stdOpen R n i) le_rfl
    refine ⟨(biproduct.ι (fun _ : Fin m ↦ O) k).app (stdOpen R n i) g, ?_⟩
    have hcomp := congrArg (fun α : O ⟶ M ↦ α.app (stdOpen R n i) g) (biproduct.ι_desc ψ k)
    change φi ((biproduct.ι (fun _ : Fin m ↦ O) k).app (stdOpen R n i) g) =
      (ψ k).app (stdOpen R n i) g at hcomp
    rw [hcomp]
    have hψk := hψ k
    cases h : e k with
    | mk i' t' => rw [h] at hek hψk; cases hek; exact hψk
  intro t; exact hspan Submodule.mem_top

end SerreTheoremA

section ProjectiveCohomologyFiniteness

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private lemma isCoherent_twistingSheaf_stdProj (n : ℕ) (m : ℤ) :
    (Proj.twistingSheaf (stdGraded R n) m).IsCoherent := by
  have _ : IsLocallyNoetherian (stdProj R n) :=
    LocallyOfFiniteType.isLocallyNoetherian (stdProj R n ↘ Spec (.of R))
  have _ := TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (Fin (n + 2) → R) m
  have _ : (Proj.twistingSheaf (stdGraded R n) m).IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation.{u, u, u}
  exact (isCoherent_iff_isFinitePresentation _).mpr inferInstance

private lemma moduleFinite_of_exact_linearMap {A B C : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [Module.Finite R A] [Module.Finite R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hex : Function.Exact f g) :
    Module.Finite R B := by
  have _ : Module.Finite R (LinearMap.ker g) := hex.linearMap_ker_eq ▸ Module.Finite.range f
  have _ : Module.Finite R (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

private theorem moduleFinite_cohomology_stdProj (n : ℕ) :
    ∀ (k q : ℕ), n + 2 ≤ q + k →
      ∀ (M : (stdProj R n).Modules) [M.IsCoherent], Module.Finite R (Cohomology M q)
  | 0, q, hq, M, _ =>
    have _ := (Pi.basisFun R (Fin (n + 2))).subsingleton_cohomology_proj_of_card_le M q
      (by simpa using hq)
    Module.Finite.of_finite
  | k + 1, q, hq, M, _ => by
    have _ : IsLocallyNoetherian (stdProj R n) :=
      LocallyOfFiniteType.isLocallyNoetherian (stdProj R n ↘ Spec (.of R))
    obtain ⟨d, m, φ, hφ⟩ := exists_epi_biproduct_twistingSheaf R n M
    have _ : (⨁ fun _ : Fin m ↦ Proj.twistingSheaf (stdGraded R n) (-(d : ℤ))).IsCoherent :=
      (isCoherent_iff_of_iso (biproduct.isoProduct _)).mpr <|
        ObjectProperty.prop_pi (isCoherent _) _ fun _ ↦
          isCoherent_twistingSheaf_stdProj (R := R) n (-(d : ℤ))
    let S := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel φ)) inferInstance hφ
    have _ := moduleFinite_cohomology_stdProj n k (q + 1) (by omega) (kernel φ)
    have _ : Module.Finite R
        (Cohomology (⨁ fun _ : Fin m ↦ Proj.twistingSheaf (stdGraded R n) (-(d : ℤ))) q) := by
      have _ (j : Fin m) :=
        (Pi.basisFun R (Fin (n + 2))).finite_cohomology_twistingSheaf (-(d : ℤ)) q
      exact Module.Finite.equiv (cohomologyBiproductLinearEquiv R _ q).symm
    exact moduleFinite_of_exact_linearMap
      (cohomologyMapBaseLinear R (stdProj R n) φ q)
      (cohomologyδBaseLinear R (stdProj R n) hS q (q + 1) rfl)
      (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R (stdProj R n) hS q)

omit [IsNoetherianRing R] in
private theorem exists_isClosedImmersion_stdProj {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [X.IsProjectiveOver R] :
    ∃ (n : ℕ) (i : X ⟶ stdProj R n), IsClosedImmersion i ∧ i.IsOver (Spec (.of R)) := by
  obtain ⟨M, _, _, _, i₀, _, _⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  let π : (Fin (n + 2) → R) →ₗ[R] M :=
    g.comp (LinearMap.funLeft R R (Fin.castLE (by omega : n ≤ n + 2)))
  have hπ : Function.Surjective π := fun m ↦ by
    obtain ⟨v, rfl⟩ := hg m
    exact ⟨fun j ↦ if h : j.1 < n then v ⟨j.1, h⟩ else 0, congrArg g (funext fun k ↦ by simp [k.2])⟩
  have hsurj : Function.Surjective (SymmetricAlgebra.gradedMap R π) := fun b ↦ by
    have htop : Algebra.adjoin R (Set.range (SymmetricAlgebra.ι R M ∘ π)) ≤
        (SymmetricAlgebra.map R π).range := Algebra.adjoin_le <| by
      rintro _ ⟨v, rfl⟩; exact ⟨SymmetricAlgebra.ι R _ v, SymmetricAlgebra.map_apply_ι R π v⟩
    rw [hπ.range_comp, SymmetricAlgebra.adjoin_range_ι] at htop
    obtain ⟨a, ha⟩ := htop Algebra.mem_top
    exact ⟨a, (SymmetricAlgebra.gradedMap_apply R π a).trans ha⟩
  let mProj := Proj.map (SymmetricAlgebra.gradedMap R π)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj)
  have _ : IsClosedImmersion mProj := Proj.isClosedImmersion_map _ _ hsurj
  have _ : mProj.IsOver (Spec (.of R)) := ⟨by
    change mProj ≫ TauCeti.SymmetricAlgebra.projToSpec R (Fin (n + 2) → R) =
      TauCeti.SymmetricAlgebra.projToSpec R M
    rw [← Proj.toSpecCoeff_homogeneousSubmodule, ← Proj.toSpecCoeff_homogeneousSubmodule]
    exact Proj.map_toSpecCoeff (f := SymmetricAlgebra.gradedMap R π)
      (hf := HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj)
      (hR := fun r ↦ Subtype.ext <| by
        rw [GradedRingHom.gradedZeroRingHom_apply_coe, SymmetricAlgebra.gradedMap_apply,
          SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap, AlgHom.commutes])⟩
  exact ⟨n, i₀ ≫ mProj, inferInstance, inferInstance⟩

/-- **Projective cohomology finiteness**: for a scheme `X` projective over a Noetherian ring `R`
and any coherent `𝒪_X`-module `M`, the sheaf cohomology `H^q(X, M)` is a finitely generated
`R`-module in every degree `q : ℕ`. -/
theorem grauert_finCohom_projOver
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  obtain ⟨n, i, _, _⟩ := exists_isClosedImmersion_stdProj (R := R) (X := X)
  have _ : IsLocallyNoetherian (stdProj R n) :=
    LocallyOfFiniteType.isLocallyNoetherian (stdProj R n ↘ Spec (.of R))
  exact (i.moduleFinite_cohomology_pushforward_iff R M q).mp <|
    moduleFinite_cohomology_stdProj (R := R) n (n + 2) q (by omega) ((pushforward i).obj M)

end ProjectiveCohomologyFiniteness

section ProjectiveHigherDirectImageCoherence

open TauCeti.AlgebraicGeometry.Scheme.Modules in
private lemma isLocalizedModule_hdiPresheaf_basicOpen
    {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace X] [QuasiSeparatedSpace X]
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) (g : Γ(Y, ⊤)) :
    IsLocalizedModule (.powers g) (PresheafOfModulesOfCommRing.map (R := Y.presheaf)
      ((f.higherDirectImagePresheaf q).obj M) (homOfLE (Y.basicOpen_le g)).op).hom := by
  let e := f.higherDirectImagePresheafToPresheafIso M q
  have hW : f ⁻¹ᵁ Y.basicOpen g = f ⁻¹ᵁ ⊤ ⊓ X.basicOpen (f.appTop g) := by
    rw [Scheme.preimage_basicOpen]
    exact (inf_eq_right.2 (X.basicOpen_le _)).symm
  have : IsLocalizedModule ((Submonoid.powers g).map f.appTop.hom)
      (cohomologyOnResLinear M q (f.preimage_mono (Y.basicOpen_le g))) := by
    rw [Submonoid.map_powers]
    exact isLocalizedModule_cohomologyOnResLinear_inf_basicOpen M _
      (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ) _ hW q
  refine IsLocalizedModule.of_bijective_semilinearMap (.powers g) _
    (cohomologyOnResLinear M q (f.preimage_mono (Y.basicOpen_le g)))
    { toFun := e.hom.app (.op ⊤)
      map_add' := map_add _
      map_smul' := fun r x ↦ ?_ }
    { toFun := e.hom.app (.op (Y.basicOpen g))
      map_add' := map_add _
      map_smul' := fun r x ↦
        f.higherDirectImagePresheafToPresheafIso_hom_app_smul M q r (Y.basicOpen g) x }
    (ConcreteCategory.bijective_of_isIso (e.hom.app (.op ⊤)))
    (ConcreteCategory.bijective_of_isIso (e.hom.app (.op (Y.basicOpen g)))) fun x ↦ ?_
  · refine (congrArg _ ?_).trans (f.higherDirectImagePresheafToPresheafIso_hom_app_smul M q r ⊤ x)
    rw [show (⊤ : Y.Opens).leTop = 𝟙 _ from rfl, op_id, CategoryTheory.Functor.map_id]
    rfl
  · rw [cohomologyOnResLinear_apply]
    exact ConcreteCategory.congr_hom (e.hom.naturality (homOfLE (Y.basicOpen_le g)).op) x

private def restrictGlobalRing {Y : Scheme.{u}} (U : Y.Opens) (r : Γ(Y, ⊤)) :
    Y.ringCatSheaf.obj.obj (op U) :=
  Y.presheaf.map U.leTop.op r

private def hdiPresheafToCohomologyOn {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : X.Modules) (q : ℕ) (V : Y.Opens) :
    ((f.higherDirectImagePresheaf q).obj M).obj (op V) →+
      TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOn M q (f ⁻¹ᵁ V) :=
  ((f.higherDirectImagePresheafToPresheafIso M q).hom.app (op V)).hom

private lemma hdiPresheafToCohomologyOn_bijective {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : X.Modules) (q : ℕ) (V : Y.Opens) :
    Function.Bijective (hdiPresheafToCohomologyOn f M q V) :=
  ConcreteCategory.bijective_of_isIso
    ((f.higherDirectImagePresheafToPresheafIso M q).hom.app (op V))

private lemma hdiPresheafToCohomologyOn_smul {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : X.Modules) (q : ℕ) (V : Y.Opens) (r : Γ(Y, ⊤))
    (x : ((f.higherDirectImagePresheaf q).obj M).obj (op V)) :
    hdiPresheafToCohomologyOn f M q V (restrictGlobalRing V r • x) =
      f.appTop r • hdiPresheafToCohomologyOn f M q V x :=
  f.higherDirectImagePresheafToPresheafIso_hom_app_smul M q r V x

private def higherDirectImageSpecGlobalSectionsLinearEquiv
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) :
    Cohomology M q ≃ₗ[R] Γ(((X ↘ Spec (.of R)).higherDirectImage q).obj M, ⊤) := by
  let Y : Scheme.{u} := Spec (.of R)
  let f : X ⟶ Y := X ↘ Y
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let P : PresheafOfModulesOfCommRing.{u} Y.presheaf := (f.higherDirectImagePresheaf q).obj M
  let Ptop : ModuleCat.{u} Γ(Y, ⊤) := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) P (op ⊤)
  let S : Y.Modules := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P
  let η : P ⟶ S.val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P
  have hη : Function.Bijective (η.app (op ⊤)) :=
    (isAffineOpen_top Y).bijective_sheafificationAdjunction_unit_app_of_isLocalizedModule P
      (isLocalizedModule_hdiPresheaf_basicOpen f M q)
  let eUnit : Ptop ≃ₗ[Γ(Y, ⊤)] Γ(S, ⊤) :=
    LinearEquiv.ofBijective (PresheafOfModules.Hom.app' (R := Y.presheaf) η (op ⊤)).hom hη
  let eSh : Ptop ≃ₗ[Γ(Y, ⊤)] Γ((f.higherDirectImage q).obj M, ⊤) :=
    eUnit.trans (((sectionsFunctor ⊤).mapIso
      ((f.higherDirectImagePresheafSheafificationIso q).app M)).toLinearEquiv)
  let eTop : Ptop ≃+ Cohomology M q :=
    (AddEquiv.ofBijective (hdiPresheafToCohomologyOn f M q ⊤)
      (hdiPresheafToCohomologyOn_bijective f M q ⊤)).trans
      (cohomologyOnTopLinearEquiv M q).toAddEquiv
  exact LinearEquiv.symm
    { toFun := fun x ↦ eTop (eSh.symm x)
      invFun := fun y ↦ eSh (eTop.symm y)
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, base_smul_globalSections, base_smul_cohomology]
        have hΓ : baseRingToGlobalSections R Y r = (Scheme.ΓSpecIso (.of R)).inv r := by
          dsimp only [Y]; rw [baseRingToGlobalSections_Spec_apply]; rfl
        have htop : restrictGlobalRing (Y := Y) ⊤ (baseRingToGlobalSections R Y r) =
            baseRingToGlobalSections R Y r := by
          change Y.presheaf.map (⊤ : Y.Opens).leTop.op _ = _
          have : (⊤ : Y.Opens).leTop.op = 𝟙 _ := Subsingleton.elim _ _
          rw [this]
          exact ConcreteCategory.congr_hom (Y.presheaf.map_id _) _
        have hsmul := hdiPresheafToCohomologyOn_smul f M q ⊤
          (baseRingToGlobalSections R Y r) (eSh.symm x)
        rw [htop] at hsmul
        rw [eSh.symm.map_smul (baseRingToGlobalSections R Y r) x]
        have h1 := congrArg (cohomologyOnTopLinearEquiv M q) hsmul
        have hsmul' := (cohomologyOnTopLinearEquiv M q).map_smul
          (f.appTop (baseRingToGlobalSections R Y r))
          (hdiPresheafToCohomologyOn f M q ⊤ (eSh.symm x))
        have hbase : f.appTop (baseRingToGlobalSections R Y r) =
            baseRingToGlobalSections R X r := by
          rw [hΓ, baseRingToGlobalSections_apply]
        have h2 : f.appTop (baseRingToGlobalSections R Y r) •
              cohomologyOnTopLinearEquiv M q (hdiPresheafToCohomologyOn f M q ⊤ (eSh.symm x)) =
            baseRingToGlobalSections R X r • eTop (eSh.symm x) := by
          rw [hbase]; rfl
        exact h1.trans (hsmul'.trans h2) }

private lemma isCoherent_higherDirectImage_of_isProjectiveOver
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    (((X ↘ Spec (.of R)).higherDirectImage q).obj M).IsCoherent := by
  let N := ((X ↘ Spec (.of R)).higherDirectImage q).obj M
  have _ := grauert_finCohom_projOver (R := R) (X := X) M q
  have _ : Module.Finite R Γ(N, ⊤) :=
    Module.Finite.equiv (higherDirectImageSpecGlobalSectionsLinearEquiv M q)
  let eΓ : Γ(N, ⊤) ≃ₗ[R] (moduleSpecΓFunctor (R := .of R)).obj N :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r s ↦ by
        rw [RingHom.id_apply, base_smul_globalSections, baseRingToGlobalSections_Spec_apply]; rfl }
  have _ : Module.Finite (CommRingCat.of R) ((moduleSpecΓFunctor (R := .of R)).obj N) :=
    Module.Finite.equiv eΓ
  have _ : Module.IsCoherent (CommRingCat.of R) ((moduleSpecΓFunctor (R := .of R)).obj N) :=
    Module.isCoherent_of_finite
  have _ : (tilde ((moduleSpecΓFunctor (R := .of R)).obj N)).IsCoherent := inferInstance
  let e : tilde ((moduleSpecΓFunctor (R := .of R)).obj N) ≅ N :=
    @asIso (Spec (.of R)).Modules _ _ _ N.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent _)
  exact IsCoherent.of_iso e

/-- **Target-local projective coherence**: if `f : X ⟶ Y` is a morphism into a locally Noetherian
scheme `Y` whose restriction over every affine open `U ⊆ Y` is projective, then `R^q f_* M` is
coherent on `Y` for every coherent `M` and every `q : ℕ`. -/
theorem isCoherent_higherDirectImage_of_forall_affineOpen_isProjective
    {X Y : Scheme.{u}} [IsLocallyNoetherian Y] (f : X ⟶ Y)
    (hf : ∀ U : Y.affineOpens, IsProjective ((f ∣_ U.1) ≫ U.2.isoSpec.hom))
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    ((f.higherDirectImage q).obj M).IsCoherent := by
  refine isCoherent_of_iSup_eq_top _ (fun U : Y.affineOpens ↦ U.1)
    (iSup_affineOpens_eq_top Y) fun U ↦ ?_
  have _ : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  refine (isCoherent_iff_of_iso ((f.higherDirectImageRestrictIso U.1 q).app M)).mpr ?_
  let g : (f ⁻¹ᵁ U.1 : Scheme.{u}) ⟶ Spec (.of Γ(Y, U.1)) := (f ∣_ U.1) ≫ U.2.isoSpec.hom
  let _ : (f ⁻¹ᵁ U.1 : Scheme.{u}).Over (Spec (.of Γ(Y, U.1))) := ⟨g⟩
  have _ : IsProjective (↑(f ⁻¹ᵁ ↑U) ↘ Spec (.of Γ(Y, U.1))) := hf U
  have _ := IsProjective.isProjectiveOver Γ(Y, U.1) (f ⁻¹ᵁ U.1 : Scheme.{u})
  have _ : ((g.higherDirectImage q).obj (M.restrict (f ⁻¹ᵁ U.1).ι)).IsCoherent :=
    isCoherent_higherDirectImage_of_isProjectiveOver (R := Γ(Y, U.1))
      (X := (f ⁻¹ᵁ U.1 : Scheme.{u})) (M.restrict (f ⁻¹ᵁ U.1).ι) q
  let eComp : pushforward (f ∣_ U.1) ⋙ restrictFunctor U.2.isoSpec.inv ≅
      𝟭 (f ⁻¹ᵁ U.1 : Scheme.{u}).Modules ⋙ pushforward g :=
    Functor.isoWhiskerLeft (pushforward (f ∣_ U.1))
        (pushforwardIsoRestrictFunctor U.2.isoSpec).symm ≪≫
      pushforwardComp (f ∣_ U.1) U.2.isoSpec.hom ≪≫ (Functor.leftUnitor (pushforward g)).symm
  have _ : (((f ∣_ U.1).higherDirectImage q).obj (M.restrict (f ⁻¹ᵁ U.1).ι)
      |>.restrict U.2.isoSpec.inv).IsCoherent := IsCoherent.of_iso <|
    ((Functor.rightDerivedCompIso (pushforward (f ∣_ U.1)) (restrictFunctor U.2.isoSpec.inv)
      (𝟭 _) (pushforward g) eComp q ≪≫ Functor.leftUnitor (g.higherDirectImage q)).app
      (M.restrict (f ⁻¹ᵁ U.1).ι)).symm
  let eBack : ((((f ∣_ U.1).higherDirectImage q).obj
      (M.restrict (f ⁻¹ᵁ U.1).ι)).restrict U.2.isoSpec.inv).restrict U.2.isoSpec.hom ≅
      ((f ∣_ U.1).higherDirectImage q).obj (M.restrict (f ⁻¹ᵁ U.1).ι) :=
    ((restrictFunctorComp U.2.isoSpec.hom U.2.isoSpec.inv).app _).symm ≪≫
      (restrictFunctorCongr U.2.isoSpec.hom_inv_id).app _ ≪≫ restrictFunctorId.app _
  exact IsCoherent.of_iso eBack

end ProjectiveHigherDirectImageCoherence

end AlgebraicGeometry
