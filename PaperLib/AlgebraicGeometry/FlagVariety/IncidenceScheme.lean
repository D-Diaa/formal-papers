module

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import PaperLib.AlgebraicGeometry.Grassmannian.ClosedSubscheme.VanishingLocus
public import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.Duality
public import PaperLib.AlgebraicGeometry.Grassmannian.Descent
public import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Relative Incidence Flag Schemes, Multi-Step Flag Functors, and Annihilator Duality

For a commutative ring `R` and `R`-module `M`, this module constructs the relative two-step
incidence flag scheme `incidenceFlagScheme R M k₁ k₂` inside `flagPairScheme R M k₁ k₂` via the
Ohm--Rush content ideal sheaf `schemeIncidenceLocus`, establishes its affine point universal
property (`incidenceFlagHomEquiv`, `incidenceFlagIteratedHomEquiv`), separation, properness for
finite `M`, over-rank emptiness (`k₁ < k₂`), and equal-rank diagonal isomorphism
(`incidenceFlagDiagIso`), and develops multi-step quotient flags `Module.QuotientFlag`
(`Module.IsQuotientFlag`, `quotientFlagFunctor`), monotone forgetting (`QuotientFlag.forget`),
isomorphism transport (`QuotientFlag.congr`), surjective pullback (`QuotientFlag.comapSurjective`,
`QuotientFlag.comapSurjectiveEquiv`, `QuotientFlag.comapSurjectiveSuccEquiv`), annihilator duality
(`QuotientFlag.dualEquiv`), field specialization (`QuotientFlag.equivPartialFlag`), and `ℤ` cases.

## Main declarations

* `Module.Grassmannian.flagPairScheme`, `Module.Grassmannian.toFlagPairHom`,
  `Module.Grassmannian.flagPairHomEquiv`, `Module.Grassmannian.schemeIncidenceLocus`,
  `Module.Grassmannian.incidenceFlagScheme`, `Module.Grassmannian.incidenceFlagHomEquiv`,
  `Module.Grassmannian.incidenceFlagIteratedHomEquiv`, `Module.Grassmannian.incidenceFlagDiagIso`.
* `Module.IsQuotientFlag`, `Module.QuotientFlag`, `Module.QuotientFlag.map`,
  `Module.Grassmannian.quotientFlagFunctor`, `Module.QuotientFlag.forget`,
  `Module.QuotientFlag.quotientFlagTwoEquiv`, `Module.QuotientFlag.congr`,
  `Module.QuotientFlag.comapSurjective`, `Module.QuotientFlag.comapSurjectiveEquiv`,
  `Module.QuotientFlag.comapSurjectiveSuccEquiv`, `Module.QuotientFlag.dualEquiv`,
  `Module.QuotientFlag.equivPartialFlag`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Scheme.IdealSheafData
open PaperLib.Module.Grassmannian

namespace Module.Grassmannian

/-! ### 1. Relative Two-Step Incidence Flag Scheme -/

section FlagPairAndIncidence

universe u
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (k₁ k₂ : ℕ)

/-- The relative Grassmannian pair scheme `Gr_R(k₁, M) ×_{Spec R} Gr_R(k₂, M)`. -/
@[expose] noncomputable def flagPairScheme : Scheme.{u} := pullback (toSpec R M k₁) (toSpec R M k₂)

/-- Definitional unfolding of `flagPairScheme`. -/
theorem flagPairScheme_def : flagPairScheme R M k₁ k₂ = pullback (toSpec R M k₁) (toSpec R M k₂) :=
  rfl

/-- First canonical projection `flagPairScheme R M k₁ k₂ ⟶ scheme R M k₁`. -/
@[expose] noncomputable def flagPairFst : flagPairScheme R M k₁ k₂ ⟶ scheme R M k₁ :=
  pullback.fst (toSpec R M k₁) (toSpec R M k₂)

/-- Definitional unfolding of `flagPairFst`. -/
theorem flagPairFst_def :
    flagPairFst R M k₁ k₂ = pullback.fst (toSpec R M k₁) (toSpec R M k₂) := rfl

/-- Second canonical projection `flagPairScheme R M k₁ k₂ ⟶ scheme R M k₂`. -/
@[expose] noncomputable def flagPairSnd : flagPairScheme R M k₁ k₂ ⟶ scheme R M k₂ :=
  pullback.snd (toSpec R M k₁) (toSpec R M k₂)

/-- Definitional unfolding of `flagPairSnd`. -/
theorem flagPairSnd_def :
    flagPairSnd R M k₁ k₂ = pullback.snd (toSpec R M k₁) (toSpec R M k₂) := rfl

/-- Structure morphism `flagPairScheme R M k₁ k₂ ⟶ Spec (.of R)`. -/
@[expose] noncomputable def flagPairToSpec : flagPairScheme R M k₁ k₂ ⟶ Spec (.of R) :=
  flagPairFst R M k₁ k₂ ≫ toSpec R M k₁

/-- Definitional unfolding of `flagPairToSpec`. -/
theorem flagPairToSpec_def : flagPairToSpec R M k₁ k₂ = flagPairFst R M k₁ k₂ ≫ toSpec R M k₁ := rfl

variable {R M k₁ k₂}

/-- `flagPairFst` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem flagPairFst_toSpec :
    flagPairFst R M k₁ k₂ ≫ toSpec R M k₁ = flagPairToSpec R M k₁ k₂ := rfl

/-- `flagPairSnd` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem flagPairSnd_toSpec :
    flagPairSnd R M k₁ k₂ ≫ toSpec R M k₂ = flagPairToSpec R M k₁ k₂ := pullback.condition.symm

/-- `flagPairToSpec R M k₁ k₂` is unconditionally separated. -/
instance isSeparated_flagPairToSpec : IsSeparated (flagPairToSpec R M k₁ k₂) := by
  change IsSeparated (pullback.fst (toSpec R M k₁) (toSpec R M k₂) ≫ toSpec R M k₁); infer_instance

/-- When `M` is finitely generated over `R`, `flagPairToSpec R M k₁ k₂` is proper. -/
instance isProper_flagPairToSpec [Module.Finite R M] : IsProper (flagPairToSpec R M k₁ k₂) := by
  change IsProper (pullback.fst (toSpec R M k₁) (toSpec R M k₂) ≫ toSpec R M k₁); infer_instance

/-- Morphism `Spec (.of A) ⟶ flagPairScheme R M k₁ k₂` classifying `(N₁, N₂)`. -/
noncomputable def toFlagPairHom {A : Type u} [CommRing A] [Algebra R A]
    (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) :
    Spec (.of A) ⟶ flagPairScheme R M k₁ k₂ :=
  pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
    ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm)

/-- Definitional unfolding of `toFlagPairHom`. -/
theorem toFlagPairHom_def {A : Type u} [CommRing A] [Algebra R A]
    (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) :
    toFlagPairHom N₁ N₂ = pullback.lift (toSchemeHom N₁) (toSchemeHom N₂)
      ((toSchemeHom_toSpec N₁).trans (toSchemeHom_toSpec N₂).symm) := by rfl

/-- Composing `toFlagPairHom N₁ N₂` with `flagPairFst` recovers `toSchemeHom N₁`. -/
@[reassoc (attr := simp)] theorem toFlagPairHom_fst {A : Type u} [CommRing A] [Algebra R A]
    (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) :
    toFlagPairHom N₁ N₂ ≫ flagPairFst R M k₁ k₂ = toSchemeHom N₁ := pullback.lift_fst _ _ _

/-- Composing `toFlagPairHom N₁ N₂` with `flagPairSnd` recovers `toSchemeHom N₂`. -/
@[reassoc (attr := simp)] theorem toFlagPairHom_snd {A : Type u} [CommRing A] [Algebra R A]
    (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) :
    toFlagPairHom N₁ N₂ ≫ flagPairSnd R M k₁ k₂ = toSchemeHom N₂ := pullback.lift_snd _ _ _

/-- `toFlagPairHom N₁ N₂` is a `Spec (.of R)`-morphism. -/
@[reassoc (attr := simp)] theorem toFlagPairHom_toSpec {A : Type u} [CommRing A] [Algebra R A]
    (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) :
    toFlagPairHom N₁ N₂ ≫ flagPairToSpec R M k₁ k₂ =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  rw [← flagPairFst_toSpec, toFlagPairHom_fst_assoc, toSchemeHom_toSpec]

private theorem flagPair_hom_ext {X : Scheme.{u}} {f g : X ⟶ flagPairScheme R M k₁ k₂}
    (h₁ : f ≫ flagPairFst R M k₁ k₂ = g ≫ flagPairFst R M k₁ k₂)
    (h₂ : f ≫ flagPairSnd R M k₁ k₂ = g ≫ flagPairSnd R M k₁ k₂) : f = g := pullback.hom_ext h₁ h₂

/-- Naturality of `toFlagPairHom` under base change along `f : A →ₐ[R] B`. -/
theorem toFlagPairHom_map {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) :
    toFlagPairHom (map f N₁) (map f N₂) =
      Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ toFlagPairHom N₁ N₂ :=
  flagPair_hom_ext (by rw [toFlagPairHom_fst, Category.assoc, toFlagPairHom_fst, toSchemeHom_map])
    (by rw [toFlagPairHom_snd, Category.assoc, toFlagPairHom_snd, toSchemeHom_map])

/-- Distinct Grassmannian pairs over `A` induce distinct morphisms into `flagPairScheme`. -/
theorem toFlagPairHom_injective {A : Type u} [CommRing A] [Algebra R A] : Function.Injective
    (fun p : G(k₁, A ⊗[R] M; A) × G(k₂, A ⊗[R] M; A) ↦ toFlagPairHom p.1 p.2) := by
  rintro ⟨N₁, N₂⟩ ⟨N₁', N₂'⟩ (h : toFlagPairHom N₁ N₂ = toFlagPairHom N₁' N₂')
  exact Prod.ext
    (toSchemeHom_injective (by rw [← toFlagPairHom_fst N₁ N₂, ← toFlagPairHom_fst N₁' N₂', h]))
    (toSchemeHom_injective (by rw [← toFlagPairHom_snd N₁ N₂, ← toFlagPairHom_snd N₁' N₂', h]))

/-- Every `Spec (.of R)`-morphism `Spec (.of A) ⟶ flagPairScheme R M k₁ k₂` classifies a pair. -/
theorem exists_toFlagPairHom_eq {A : Type u} [CommRing A] [Algebra R A]
    (t : Spec (.of A) ⟶ flagPairScheme R M k₁ k₂)
    (ht : t ≫ flagPairToSpec R M k₁ k₂ = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    ∃ (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)), toFlagPairHom N₁ N₂ = t := by
  obtain ⟨N₁, hN₁⟩ := exists_toSchemeHom_eq (t ≫ flagPairFst R M k₁ k₂)
    (by rw [Category.assoc, flagPairFst_toSpec, ht])
  obtain ⟨N₂, hN₂⟩ := exists_toSchemeHom_eq (t ≫ flagPairSnd R M k₁ k₂)
    (by rw [Category.assoc, flagPairSnd_toSpec, ht])
  exact ⟨N₁, N₂, flagPair_hom_ext (by rw [toFlagPairHom_fst, hN₁]) (by rw [toFlagPairHom_snd, hN₂])⟩

variable (R M k₁ k₂) in
/-- Universal affine point classification of `flagPairScheme R M k₁ k₂` over `Spec (.of R)`. -/
noncomputable def flagPairHomEquiv (A : Type u) [CommRing A] [Algebra R A] :
    G(k₁, A ⊗[R] M; A) × G(k₂, A ⊗[R] M; A) ≃ {t : Spec (.of A) ⟶ flagPairScheme R M k₁ k₂ //
      t ≫ flagPairToSpec R M k₁ k₂ = Spec.map (CommRingCat.ofHom (algebraMap R A))} where
  toFun p := ⟨toFlagPairHom p.1 p.2, toFlagPairHom_toSpec p.1 p.2⟩
  invFun t := ((schemeHomEquiv R M k₁ A).symm ⟨t.1 ≫ flagPairFst R M k₁ k₂, by
      rw [Category.assoc, flagPairFst_toSpec, t.2]⟩,
    (schemeHomEquiv R M k₂ A).symm ⟨t.1 ≫ flagPairSnd R M k₁ k₂, by
      rw [Category.assoc, flagPairSnd_toSpec, t.2]⟩)
  left_inv _ := Prod.ext (toSchemeHom_injective (by simp)) (toSchemeHom_injective (by simp))
  right_inv _ := Subtype.ext <| flagPair_hom_ext (by simp) (by simp)

/-- Underlying scheme morphism of `flagPairHomEquiv R M k₁ k₂ A p`. -/
@[simp] theorem coe_flagPairHomEquiv_apply {A : Type u} [CommRing A] [Algebra R A]
    (p : G(k₁, A ⊗[R] M; A) × G(k₂, A ⊗[R] M; A)) :
    (flagPairHomEquiv R M k₁ k₂ A p : Spec (.of A) ⟶ flagPairScheme R M k₁ k₂) =
      toFlagPairHom p.1 p.2 := by rfl

/-- First component morphism of `(flagPairHomEquiv R M k₁ k₂ A).symm t`. -/
@[simp] theorem toSchemeHom_flagPairHomEquiv_symm_fst {A : Type u} [CommRing A] [Algebra R A]
    (t : {t : Spec (.of A) ⟶ flagPairScheme R M k₁ k₂ //
      t ≫ flagPairToSpec R M k₁ k₂ = Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    toSchemeHom ((flagPairHomEquiv R M k₁ k₂ A).symm t).1 = t.1 ≫ flagPairFst R M k₁ k₂ :=
  toSchemeHom_schemeHomEquiv_symm_apply _

/-- Second component morphism of `(flagPairHomEquiv R M k₁ k₂ A).symm t`. -/
@[simp] theorem toSchemeHom_flagPairHomEquiv_symm_snd {A : Type u} [CommRing A] [Algebra R A]
    (t : {t : Spec (.of A) ⟶ flagPairScheme R M k₁ k₂ //
      t ≫ flagPairToSpec R M k₁ k₂ = Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    toSchemeHom ((flagPairHomEquiv R M k₁ k₂ A).symm t).2 = t.1 ≫ flagPairSnd R M k₁ k₂ :=
  toSchemeHom_schemeHomEquiv_symm_apply _

@[instance_reducible]
private noncomputable def pairSectionsAlgebra (U : (flagPairScheme R M k₁ k₂).Opens) :
    Algebra R Γ(flagPairScheme R M k₁ k₂, U) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫
    (flagPairToSpec R M k₁ k₂).appLE ⊤ U fun _ _ ↦ trivial).hom.toAlgebra

attribute [local instance] pairSectionsAlgebra

private theorem fromSpec_flagPairToSpec {U : (flagPairScheme R M k₁ k₂).Opens}
    (hU : IsAffineOpen U) : hU.fromSpec ≫ flagPairToSpec R M k₁ k₂ =
      Spec.map (CommRingCat.ofHom (algebraMap R Γ(flagPairScheme R M k₁ k₂, U))) := by
  rw [IsAffineOpen.fromSpec_comp_eq_SpecMap]; rfl

private noncomputable def pairAffinePoint {k : ℕ} (pr : flagPairScheme R M k₁ k₂ ⟶ scheme R M k)
    (hpr : pr ≫ toSpec R M k = flagPairToSpec R M k₁ k₂)
    {U : (flagPairScheme R M k₁ k₂).Opens} (hU : IsAffineOpen U) :
    G(k, Γ(flagPairScheme R M k₁ k₂, U) ⊗[R] M; Γ(flagPairScheme R M k₁ k₂, U)) :=
  (schemeHomEquiv R M k _).symm ⟨hU.fromSpec ≫ pr, by
    rw [Category.assoc, hpr, fromSpec_flagPairToSpec]⟩

private noncomputable def pairResₐ {U V : (flagPairScheme R M k₁ k₂).Opens} (h : V ≤ U) :
    Γ(flagPairScheme R M k₁ k₂, U) →ₐ[R] Γ(flagPairScheme R M k₁ k₂, V) where
  toRingHom := ((flagPairScheme R M k₁ k₂).presheaf.map (homOfLE h).op).hom
  commutes' r := congr(($((flagPairToSpec R M k₁ k₂).appLE_map (U := ⊤) (fun _ _ ↦ trivial)
    (homOfLE h).op)).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r))

private theorem map_pairResₐ_pairAffinePoint {k : ℕ} (pr : flagPairScheme R M k₁ k₂ ⟶ scheme R M k)
    (hpr : pr ≫ toSpec R M k = flagPairToSpec R M k₁ k₂)
    {U V : (flagPairScheme R M k₁ k₂).Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) : map (pairResₐ h) (pairAffinePoint pr hpr hU) = pairAffinePoint pr hpr hV :=
  toSchemeHom_injective <| by
    rw [toSchemeHom_map, pairAffinePoint, pairAffinePoint, toSchemeHom_schemeHomEquiv_symm_apply,
      toSchemeHom_schemeHomEquiv_symm_apply]; exact hU.map_fromSpec_assoc hV (homOfLE h).op _

variable (R M k₁ k₂) in
/-- Quasi-coherent incidence ideal sheaf on `flagPairScheme R M k₁ k₂` glued on affine opens `U`
from the Ohm--Rush content ideal `incidenceLocus` of the canonical projections. -/
noncomputable def schemeIncidenceLocus : (flagPairScheme R M k₁ k₂).IdealSheafData where
  ideal U := incidenceLocus (pairAffinePoint (flagPairFst R M k₁ k₂) flagPairFst_toSpec U.2)
    (pairAffinePoint (flagPairSnd R M k₁ k₂) flagPairSnd_toSpec U.2)
  map_ideal_basicOpen U f := by
    rw [← map_pairResₐ_pairAffinePoint _ _ U.2 (Scheme.affineBasicOpen _ f).2
        (Scheme.basicOpen_le _ f),
      ← map_pairResₐ_pairAffinePoint _ _ U.2 (Scheme.affineBasicOpen _ f).2
        (Scheme.basicOpen_le _ f), incidenceLocus_map]; rfl

private theorem map_ideal_schemeIncidenceLocus {C : Type u} [CommRing C] [Algebra R C]
    {U : (flagPairScheme R M k₁ k₂).Opens} (hU : IsAffineOpen U)
    (φ : Γ(flagPairScheme R M k₁ k₂, U) →ₐ[R] C)
    (N₁ : G(k₁, C ⊗[R] M; C)) (N₂ : G(k₂, C ⊗[R] M; C))
    (h : Spec.map (CommRingCat.ofHom (φ : _ →+* C)) ≫ hU.fromSpec = toFlagPairHom N₁ N₂) :
    ((schemeIncidenceLocus R M k₁ k₂).ideal ⟨U, hU⟩).map φ = incidenceLocus N₁ N₂ := by
  have hpt {k : ℕ} (pr : flagPairScheme R M k₁ k₂ ⟶ scheme R M k) (hpr) (N : G(k, C ⊗[R] M; C))
      (hN : toFlagPairHom N₁ N₂ ≫ pr = toSchemeHom N) : map φ (pairAffinePoint pr hpr hU) = N :=
    toSchemeHom_injective <| by
      rw [toSchemeHom_map, pairAffinePoint, toSchemeHom_schemeHomEquiv_symm_apply, ← Category.assoc,
        h, hN]
  have hN₁ := hpt (flagPairFst R M k₁ k₂) flagPairFst_toSpec N₁ (toFlagPairHom_fst N₁ N₂)
  have hN₂ := hpt (flagPairSnd R M k₁ k₂) flagPairSnd_toSpec N₂ (toFlagPairHom_snd N₁ N₂)
  change (incidenceLocus _ _).map φ = _; rw [← incidenceLocus_map, hN₁, hN₂]

/-- Pulling back `schemeIncidenceLocus R M k₁ k₂` along `toFlagPairHom N₁ N₂` yields the affine
ideal sheaf generated by `incidenceLocus N₁ N₂`. -/
theorem comap_toFlagPairHom_schemeIncidenceLocus {A : Type u} [CommRing A] [Algebra R A]
    (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) :
    (schemeIncidenceLocus R M k₁ k₂).comap (toFlagPairHom N₁ N₂) =
      ofIdealTop ((incidenceLocus N₁ N₂).map (Scheme.ΓSpecIso (.of A)).inv.hom) := by
  refine ext_of_iSup_eq_top _ (toFlagPairHom N₁ N₂).iSup_affineOpens_le_preimage_eq_top
    fun ⟨V, U, hVU⟩ ↦ ?_
  let ψ₀ : A →+* Γ(Spec (.of A), V) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ (Spec (.of A)).presheaf.map (homOfLE le_top).op).hom
  let : Algebra R Γ(Spec (.of A), V) := (ψ₀.comp (algebraMap R A)).toAlgebra
  let ψ : A →ₐ[R] Γ(Spec (.of A), V) := { ψ₀ with commutes' := fun _ ↦ rfl }
  have hψ : Spec.map (CommRingCat.ofHom (ψ : A →+* Γ(Spec (.of A), V))) = V.2.fromSpec := by
    rw [← (isAffineOpen_top _).map_fromSpec V.2 (homOfLE le_top).op, IsAffineOpen.fromSpec_top,
      Scheme.isoSpec_Spec_inv, ← Spec.map_comp]; rfl
  have hφ : Spec.map ((toFlagPairHom N₁ N₂).appLE U V hVU) ≫ U.2.fromSpec =
      toFlagPairHom (map ψ N₁) (map ψ N₂) := by
    rw [IsAffineOpen.SpecMap_appLE_fromSpec _ U.2 V.2, toFlagPairHom_map, hψ]
  let φ : Γ(flagPairScheme R M k₁ k₂, U) →ₐ[R] Γ(Spec (.of A), V) :=
    { ((toFlagPairHom N₁ N₂).appLE U V hVU).hom with
      commutes' r := by
        have h : CommRingCat.ofHom (algebraMap R _) ≫ (toFlagPairHom N₁ N₂).appLE U V hVU =
            CommRingCat.ofHom (algebraMap R A) ≫
              CommRingCat.ofHom (ψ : A →+* Γ(Spec (.of A), V)) :=
          Spec.map_injective <| by
            rw [Spec.map_comp, ← fromSpec_flagPairToSpec U.2, reassoc_of% hφ,
              toFlagPairHom_toSpec, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]
        exact congr(($h).hom r) }
  calc ((schemeIncidenceLocus R M k₁ k₂).comap (toFlagPairHom N₁ N₂)).ideal V
      _ = ((schemeIncidenceLocus R M k₁ k₂).ideal U).map φ :=
        ideal_comap_of_le _ (toFlagPairHom N₁ N₂) U V hVU
      _ = (incidenceLocus N₁ N₂).map ψ :=
        (map_ideal_schemeIncidenceLocus U.2 φ _ _ hφ).trans (incidenceLocus_map ψ N₁ N₂)
      _ = (ofIdealTop ((incidenceLocus N₁ N₂).map (Scheme.ΓSpecIso (.of A)).inv.hom)).ideal V := by
        rw [ofIdealTop_ideal, Ideal.map_map]; rfl

/-- **Universal property of `schemeIncidenceLocus`**: `toFlagPairHom N₁ N₂` factors through
`(schemeIncidenceLocus R M k₁ k₂).subscheme` iff `N₁.toSubmodule ≤ N₂.toSubmodule`. -/
theorem schemeIncidenceLocus_le_ker_toFlagPairHom_iff {A : Type u} [CommRing A] [Algebra R A]
    (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) :
    schemeIncidenceLocus R M k₁ k₂ ≤ (toFlagPairHom N₁ N₂).ker ↔
      N₁.toSubmodule ≤ N₂.toSubmodule := by
  rw [← Scheme.IdealSheafData.map_bot, le_map_iff_comap_le, le_bot_iff,
    comap_toFlagPairHom_schemeIncidenceLocus, ofIdealTop_eq_bot_iff,
    Ideal.map_eq_bot_iff_of_injective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).1,
    incidenceLocus_eq_bot_iff]

variable (R M k₁ k₂)

/-- The **relative two-step incidence flag scheme** `Fl_R(k₁, k₂; M)`. -/
@[expose] noncomputable def incidenceFlagScheme : Scheme.{u} :=
  (schemeIncidenceLocus R M k₁ k₂).subscheme

/-- Definitional unfolding of `incidenceFlagScheme`. -/
theorem incidenceFlagScheme_def :
    incidenceFlagScheme R M k₁ k₂ = (schemeIncidenceLocus R M k₁ k₂).subscheme := rfl

/-- Canonical closed immersion `incidenceFlagScheme R M k₁ k₂ ⟶ flagPairScheme R M k₁ k₂`. -/
@[expose] noncomputable def incidenceFlagSubschemeι :
    incidenceFlagScheme R M k₁ k₂ ⟶ flagPairScheme R M k₁ k₂ :=
  (schemeIncidenceLocus R M k₁ k₂).subschemeι

/-- `incidenceFlagSubschemeι R M k₁ k₂` is a closed immersion. -/
instance isClosedImmersion_incidenceFlagSubschemeι :
    IsClosedImmersion (incidenceFlagSubschemeι R M k₁ k₂) :=
  inferInstanceAs (IsClosedImmersion (schemeIncidenceLocus R M k₁ k₂).subschemeι)

/-- Definitional unfolding of `incidenceFlagSubschemeι`. -/
theorem incidenceFlagSubschemeι_def (k₁' k₂' : ℕ) :
    incidenceFlagSubschemeι R M k₁' k₂' = (schemeIncidenceLocus R M k₁' k₂').subschemeι := rfl

/-- First forgetful projection `incidenceFlagScheme R M k₁ k₂ ⟶ scheme R M k₁`. -/
@[expose] noncomputable def incidenceFlagFst : incidenceFlagScheme R M k₁ k₂ ⟶ scheme R M k₁ :=
  incidenceFlagSubschemeι R M k₁ k₂ ≫ flagPairFst R M k₁ k₂

/-- Definitional unfolding of `incidenceFlagFst`. -/
theorem incidenceFlagFst_def :
    incidenceFlagFst R M k₁ k₂ = incidenceFlagSubschemeι R M k₁ k₂ ≫ flagPairFst R M k₁ k₂ := rfl

/-- Second forgetful projection `incidenceFlagScheme R M k₁ k₂ ⟶ scheme R M k₂`. -/
@[expose] noncomputable def incidenceFlagSnd : incidenceFlagScheme R M k₁ k₂ ⟶ scheme R M k₂ :=
  incidenceFlagSubschemeι R M k₁ k₂ ≫ flagPairSnd R M k₁ k₂

/-- Definitional unfolding of `incidenceFlagSnd`. -/
theorem incidenceFlagSnd_def :
    incidenceFlagSnd R M k₁ k₂ = incidenceFlagSubschemeι R M k₁ k₂ ≫ flagPairSnd R M k₁ k₂ := rfl

/-- Structure morphism `incidenceFlagScheme R M k₁ k₂ ⟶ Spec (.of R)`. -/
@[expose] noncomputable def incidenceFlagToSpec : incidenceFlagScheme R M k₁ k₂ ⟶ Spec (.of R) :=
  incidenceFlagSubschemeι R M k₁ k₂ ≫ flagPairToSpec R M k₁ k₂

/-- Definitional unfolding of `incidenceFlagToSpec`. -/
theorem incidenceFlagToSpec_def : incidenceFlagToSpec R M k₁ k₂ =
    incidenceFlagSubschemeι R M k₁ k₂ ≫ flagPairToSpec R M k₁ k₂ := rfl

variable {R M k₁ k₂}

/-- Composing `incidenceFlagSubschemeι` with `flagPairFst` yields `incidenceFlagFst`. -/
@[reassoc (attr := simp)] theorem incidenceFlagSubschemeι_fst :
    incidenceFlagSubschemeι R M k₁ k₂ ≫ flagPairFst R M k₁ k₂ = incidenceFlagFst R M k₁ k₂ := rfl

/-- Composing `incidenceFlagSubschemeι` with `flagPairSnd` yields `incidenceFlagSnd`. -/
@[reassoc (attr := simp)] theorem incidenceFlagSubschemeι_snd :
    incidenceFlagSubschemeι R M k₁ k₂ ≫ flagPairSnd R M k₁ k₂ = incidenceFlagSnd R M k₁ k₂ := rfl

/-- `incidenceFlagSubschemeι` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem incidenceFlagSubschemeι_toSpec :
    incidenceFlagSubschemeι R M k₁ k₂ ≫ flagPairToSpec R M k₁ k₂ =
      incidenceFlagToSpec R M k₁ k₂ := rfl

/-- `incidenceFlagFst` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem incidenceFlagFst_toSpec :
    incidenceFlagFst R M k₁ k₂ ≫ toSpec R M k₁ = incidenceFlagToSpec R M k₁ k₂ := by
  rw [incidenceFlagFst_def, Category.assoc, flagPairFst_toSpec, incidenceFlagToSpec_def]

/-- `incidenceFlagSnd` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem incidenceFlagSnd_toSpec :
    incidenceFlagSnd R M k₁ k₂ ≫ toSpec R M k₂ = incidenceFlagToSpec R M k₁ k₂ := by
  rw [incidenceFlagSnd_def, Category.assoc, flagPairSnd_toSpec, incidenceFlagToSpec_def]

private theorem toImage_inclusion_subschemeι {A : Type u} [CommRing A] [Algebra R A]
    {N₁ : G(k₁, A ⊗[R] M; A)} {N₂ : G(k₂, A ⊗[R] M; A)} (h : N₁.toSubmodule ≤ N₂.toSubmodule) :
    ((toFlagPairHom N₁ N₂).toImage ≫
        inclusion ((schemeIncidenceLocus_le_ker_toFlagPairHom_iff N₁ N₂).2 h)) ≫
      incidenceFlagSubschemeι R M k₁ k₂ = toFlagPairHom N₁ N₂ := by
  change (_ ≫ inclusion _) ≫ (schemeIncidenceLocus R M k₁ k₂).subschemeι = _
  rw [Category.assoc, inclusion_subschemeι, Scheme.Hom.toImage_imageι]

private theorem flagPairHomEquiv_symm_toFlagPairHom {A : Type u} [CommRing A] [Algebra R A]
    (t : {t : Spec (.of A) ⟶ flagPairScheme R M k₁ k₂ //
      t ≫ flagPairToSpec R M k₁ k₂ = Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    toFlagPairHom ((flagPairHomEquiv R M k₁ k₂ A).symm t).1
      ((flagPairHomEquiv R M k₁ k₂ A).symm t).2 = t.1 := by
  rw [← coe_flagPairHomEquiv_apply]
  exact congrArg Subtype.val ((flagPairHomEquiv R M k₁ k₂ A).apply_symm_apply t)

variable (R M k₁ k₂) in
/-- **Universal affine point bijection of `incidenceFlagScheme`**: nested Grassmannian pairs
`(N₁, N₂)` with `N₁ ≤ N₂` correspond bijectively to `Spec (.of R)`-morphisms
`Spec (.of A) ⟶ incidenceFlagScheme R M k₁ k₂`. -/
noncomputable def incidenceFlagHomEquiv (A : Type u) [CommRing A] [Algebra R A] :
    {p : G(k₁, A ⊗[R] M; A) × G(k₂, A ⊗[R] M; A) // p.1.toSubmodule ≤ p.2.toSubmodule} ≃
      {h : Spec (.of A) ⟶ incidenceFlagScheme R M k₁ k₂ //
        h ≫ incidenceFlagToSpec R M k₁ k₂ = Spec.map (CommRingCat.ofHom (algebraMap R A))} where
  toFun p := ⟨(toFlagPairHom p.1.1 p.1.2).toImage ≫
      inclusion ((schemeIncidenceLocus_le_ker_toFlagPairHom_iff p.1.1 p.1.2).2 p.2), by
    change (_ ≫ inclusion _) ≫ (schemeIncidenceLocus R M k₁ k₂).subschemeι ≫ _ = _
    rw [Category.assoc, inclusion_subschemeι_assoc, Scheme.Hom.toImage_imageι_assoc,
      toFlagPairHom_toSpec]⟩
  invFun h := ⟨(flagPairHomEquiv R M k₁ k₂ A).symm ⟨h.1 ≫ incidenceFlagSubschemeι R M k₁ k₂, by
      rw [Category.assoc, incidenceFlagSubschemeι_toSpec, h.2]⟩, by
    rw [← schemeIncidenceLocus_le_ker_toFlagPairHom_iff, flagPairHomEquiv_symm_toFlagPairHom]
    change schemeIncidenceLocus R M k₁ k₂ ≤ (h.1 ≫ (schemeIncidenceLocus R M k₁ k₂).subschemeι).ker
    exact (ker_subschemeι _).ge.trans (Scheme.Hom.le_ker_comp _ _)⟩
  left_inv p := Subtype.ext <| toFlagPairHom_injective <| by
    have hf := toImage_inclusion_subschemeι p.2
    have hprop : (((toFlagPairHom p.1.1 p.1.2).toImage ≫
          inclusion ((schemeIncidenceLocus_le_ker_toFlagPairHom_iff p.1.1 p.1.2).2 p.2)) ≫
        incidenceFlagSubschemeι R M k₁ k₂) ≫ flagPairToSpec R M k₁ k₂ =
        Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
      rw [hf, toFlagPairHom_toSpec]
    exact (flagPairHomEquiv_symm_toFlagPairHom ⟨_, hprop⟩).trans hf
  right_inv h := Subtype.ext <| (cancel_mono (incidenceFlagSubschemeι R M k₁ k₂)).1 <| by
    change (_ ≫ inclusion _) ≫ (schemeIncidenceLocus R M k₁ k₂).subschemeι =
      h.1 ≫ incidenceFlagSubschemeι R M k₁ k₂
    rw [Category.assoc, inclusion_subschemeι, Scheme.Hom.toImage_imageι]
    exact flagPairHomEquiv_symm_toFlagPairHom _

/-- Composing `incidenceFlagHomEquiv R M k₁ k₂ A p` with `incidenceFlagSubschemeι` recovers
`toFlagPairHom p.1.1 p.1.2`. -/
@[reassoc (attr := simp)] theorem incidenceFlagHomEquiv_apply_comp_subschemeι
    {A : Type u} [CommRing A] [Algebra R A]
    (p : {p : G(k₁, A ⊗[R] M; A) × G(k₂, A ⊗[R] M; A) // p.1.toSubmodule ≤ p.2.toSubmodule}) :
    (incidenceFlagHomEquiv R M k₁ k₂ A p).1 ≫ incidenceFlagSubschemeι R M k₁ k₂ =
      toFlagPairHom p.1.1 p.1.2 := by
  dsimp only [incidenceFlagHomEquiv, Equiv.coe_fn_mk]
  exact toImage_inclusion_subschemeι p.2

/-- Composing `incidenceFlagHomEquiv R M k₁ k₂ A p` with `incidenceFlagFst` recovers
`toSchemeHom p.1.1`. -/
@[reassoc (attr := simp)] theorem incidenceFlagHomEquiv_apply_comp_fst {A : Type u}
    [CommRing A] [Algebra R A]
    (p : {p : G(k₁, A ⊗[R] M; A) × G(k₂, A ⊗[R] M; A) // p.1.toSubmodule ≤ p.2.toSubmodule}) :
    (incidenceFlagHomEquiv R M k₁ k₂ A p).1 ≫ incidenceFlagFst R M k₁ k₂ = toSchemeHom p.1.1 := by
  rw [incidenceFlagFst_def, ← Category.assoc, incidenceFlagHomEquiv_apply_comp_subschemeι,
    toFlagPairHom_fst]

/-- Composing `incidenceFlagHomEquiv R M k₁ k₂ A p` with `incidenceFlagSnd` recovers
`toSchemeHom p.1.2`. -/
@[reassoc (attr := simp)] theorem incidenceFlagHomEquiv_apply_comp_snd {A : Type u}
    [CommRing A] [Algebra R A]
    (p : {p : G(k₁, A ⊗[R] M; A) × G(k₂, A ⊗[R] M; A) // p.1.toSubmodule ≤ p.2.toSubmodule}) :
    (incidenceFlagHomEquiv R M k₁ k₂ A p).1 ≫ incidenceFlagSnd R M k₁ k₂ = toSchemeHom p.1.2 := by
  rw [incidenceFlagSnd_def, ← Category.assoc, incidenceFlagHomEquiv_apply_comp_subschemeι,
    toFlagPairHom_snd]

/-- The classifying pair of `(incidenceFlagHomEquiv R M k₁ k₂ A).symm h` maps to
`h.1 ≫ incidenceFlagSubschemeι`. -/
@[simp] theorem toFlagPairHom_incidenceFlagHomEquiv_symm {A : Type u} [CommRing A] [Algebra R A]
    (h : {h : Spec (.of A) ⟶ incidenceFlagScheme R M k₁ k₂ //
      h ≫ incidenceFlagToSpec R M k₁ k₂ = Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    toFlagPairHom ((incidenceFlagHomEquiv R M k₁ k₂ A).symm h).1.1
        ((incidenceFlagHomEquiv R M k₁ k₂ A).symm h).1.2 =
      h.1 ≫ incidenceFlagSubschemeι R M k₁ k₂ := by
  dsimp only [incidenceFlagHomEquiv, Equiv.coe_fn_symm_mk]
  exact flagPairHomEquiv_symm_toFlagPairHom _

variable (R M k₁ k₂) in
/-- Iterated relative quotient classification of `incidenceFlagScheme` via `flagEquiv`. -/
noncomputable def incidenceFlagIteratedHomEquiv (A : Type u) [CommRing A] [Algebra R A] :
    (Σ N₁ : G(k₁, A ⊗[R] M; A), G(k₂, (A ⊗[R] M) ⧸ N₁.toSubmodule; A)) ≃
      {h : Spec (.of A) ⟶ incidenceFlagScheme R M k₁ k₂ //
        h ≫ incidenceFlagToSpec R M k₁ k₂ = Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  (flagEquiv k₁ k₂).symm.trans (incidenceFlagHomEquiv R M k₁ k₂ A)

/-- Forward evaluation of `incidenceFlagIteratedHomEquiv`. -/
@[simp] theorem incidenceFlagIteratedHomEquiv_apply {A : Type u} [CommRing A] [Algebra R A]
    (x : Σ N₁ : G(k₁, A ⊗[R] M; A), G(k₂, (A ⊗[R] M) ⧸ N₁.toSubmodule; A)) :
    incidenceFlagIteratedHomEquiv R M k₁ k₂ A x =
      incidenceFlagHomEquiv R M k₁ k₂ A ((flagEquiv k₁ k₂).symm x) := by rfl

/-- `incidenceFlagToSpec R M k₁ k₂` is unconditionally separated for every `R`-module `M`. -/
instance isSeparated_incidenceFlagToSpec : IsSeparated (incidenceFlagToSpec R M k₁ k₂) :=
  inferInstanceAs (IsSeparated (incidenceFlagSubschemeι R M k₁ k₂ ≫ flagPairToSpec R M k₁ k₂))

/-- When `M` is finitely generated over `R`, `incidenceFlagToSpec R M k₁ k₂` is proper. -/
instance isProper_incidenceFlagToSpec [Module.Finite R M] :
    IsProper (incidenceFlagToSpec R M k₁ k₂) :=
  inferInstanceAs (IsProper (incidenceFlagSubschemeι R M k₁ k₂ ≫ flagPairToSpec R M k₁ k₂))

/-- **Over-rank emptiness**: whenever `k₁ < k₂`, `incidenceFlagScheme R M k₁ k₂` is empty. -/
theorem isEmpty_incidenceFlagScheme_of_lt (h : k₁ < k₂) :
    IsEmpty (incidenceFlagScheme R M k₁ k₂) := ⟨fun x ↦ by
  let X := incidenceFlagScheme R M k₁ k₂
  let κ := X.residueField x
  let φR : CommRingCat.of R ⟶ κ :=
    Spec.preimage (X.fromSpecResidueField x ≫ incidenceFlagToSpec R M k₁ k₂)
  let : Algebra R κ := φR.hom.toAlgebra
  have hκ : X.fromSpecResidueField x ≫ incidenceFlagToSpec R M k₁ k₂ =
      Spec.map (CommRingCat.ofHom (algebraMap R κ)) := by
    change _ = Spec.map (CommRingCat.ofHom φR.hom); rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  exact Nat.not_le_of_gt h
    (le_of_nested_toSubmodule ((incidenceFlagHomEquiv R M k₁ k₂ κ).symm ⟨_, hκ⟩).2)⟩

end FlagPairAndIncidence

section DiagonalIso

universe u
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ)

private theorem eq_of_nested_equal_rank {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    {N₁ N₂ : G(k, P; A)} (hle : N₁.toSubmodule ≤ N₂.toSubmodule) : N₁ = N₂ := by
  have hbij := Module.bijective_of_surjective_of_rankAtStalk_eq (Submodule.factor_surjective hle)
    fun _ _ ↦ by rw [N₁.rankAtStalk_eq, N₂.rankAtStalk_eq]
  exact ext <| le_antisymm hle fun _ hz ↦ (Submodule.Quotient.mk_eq_zero _).mp <|
    hbij.injective (((Submodule.Quotient.mk_eq_zero _).mpr hz).trans (map_zero _).symm)

private noncomputable def flagPairDiag : scheme R M k ⟶ flagPairScheme R M k k :=
  pullback.diagonal (toSpec R M k)

private theorem flagPairDiag_fst : flagPairDiag R M k ≫ flagPairFst R M k k = 𝟙 _ :=
  pullback.diagonal_fst (toSpec R M k)

private theorem flagPairDiag_snd : flagPairDiag R M k ≫ flagPairSnd R M k k = 𝟙 _ :=
  pullback.diagonal_snd (toSpec R M k)

private theorem schemeIncidenceLocus_le_ker_diag :
    schemeIncidenceLocus R M k k ≤ (flagPairDiag R M k).ker := by
  let 𝒰 : (scheme R M k).OpenCover :=
    Scheme.Cover.mkOfCovers (Fin k → M) _ (chartι R) chartι_jointly_surjective
  rw [← Scheme.IdealSheafData.map_bot, le_map_iff_comap_le, le_bot_iff]
  refine ext_of_comap_openCover 𝒰 fun x ↦ ?_
  let x₀ : Fin k → M := x
  let N₀ := (chartHomEquiv R x₀ (ChartAlgebra R x₀) (AlgHom.id R _)).1
  have hchart : chartι R x₀ = toSchemeHom N₀ := by
    have hid : CommRingCat.ofHom
        ((AlgHom.id R (ChartAlgebra R x₀) : ChartAlgebra R x₀ →ₐ[R] ChartAlgebra R x₀) :
          ChartAlgebra R x₀ →+* ChartAlgebra R x₀) = 𝟙 _ := rfl
    rw [toSchemeHom_chartHomEquiv, hid, Spec.map_id, Category.id_comp]
  have hdiag : chartι R x₀ ≫ flagPairDiag R M k = toFlagPairHom N₀ N₀ := flagPair_hom_ext
    (by rw [Category.assoc, flagPairDiag_fst, Category.comp_id, toFlagPairHom_fst, hchart])
    (by rw [Category.assoc, flagPairDiag_snd, Category.comp_id, toFlagPairHom_snd, hchart])
  rw [← comap_comp, comap_bot, ← le_bot_iff, ← le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]
  change schemeIncidenceLocus R M k k ≤ (chartι R x₀ ≫ flagPairDiag R M k).ker
  rw [hdiag, schemeIncidenceLocus_le_ker_toFlagPairHom_iff]

/-- Diagonal lift morphism `scheme R M k ⟶ incidenceFlagScheme R M k k`. -/
noncomputable def incidenceFlagDiagHom : scheme R M k ⟶ incidenceFlagScheme R M k k :=
  IsClosedImmersion.lift (incidenceFlagSubschemeι R M k k) (flagPairDiag R M k)
    ((ker_subschemeι _).trans_le (schemeIncidenceLocus_le_ker_diag R M k))

/-- Composing `incidenceFlagDiagHom` with `incidenceFlagSubschemeι` recovers the diagonal. -/
@[reassoc (attr := simp)] theorem incidenceFlagDiagHom_subschemeι :
    incidenceFlagDiagHom R M k ≫ incidenceFlagSubschemeι R M k k =
      pullback.diagonal (toSpec R M k) := IsClosedImmersion.lift_fac _ _ _

/-- Composing `incidenceFlagDiagHom` with `incidenceFlagFst` is the identity. -/
@[reassoc (attr := simp)] theorem incidenceFlagDiagHom_fst :
    incidenceFlagDiagHom R M k ≫ incidenceFlagFst R M k k = 𝟙 (scheme R M k) := by
  rw [incidenceFlagFst_def, ← Category.assoc, incidenceFlagDiagHom_subschemeι]
  exact flagPairDiag_fst R M k

/-- Composing `incidenceFlagDiagHom` with `incidenceFlagSnd` is the identity. -/
@[reassoc (attr := simp)] theorem incidenceFlagDiagHom_snd :
    incidenceFlagDiagHom R M k ≫ incidenceFlagSnd R M k k = 𝟙 (scheme R M k) := by
  rw [incidenceFlagSnd_def, ← Category.assoc, incidenceFlagDiagHom_subschemeι]
  exact flagPairDiag_snd R M k

/-- `incidenceFlagDiagHom` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem incidenceFlagDiagHom_toSpec :
    incidenceFlagDiagHom R M k ≫ incidenceFlagToSpec R M k k = toSpec R M k := by
  rw [← incidenceFlagFst_toSpec, ← Category.assoc, incidenceFlagDiagHom_fst, Category.id_comp]

private theorem spec_comp_incidenceFlagFst_eq_snd {C : CommRingCat.{u}}
    (h : Spec C ⟶ incidenceFlagScheme R M k k) :
    h ≫ incidenceFlagFst R M k k = h ≫ incidenceFlagSnd R M k k := by
  let φR : CommRingCat.of R ⟶ C := Spec.preimage (h ≫ incidenceFlagToSpec R M k k)
  let : Algebra R C := φR.hom.toAlgebra
  have hh : h ≫ incidenceFlagToSpec R M k k = Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
    change _ = Spec.map (CommRingCat.ofHom φR.hom); rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  let p := (incidenceFlagHomEquiv R M k k C).symm ⟨h, hh⟩
  have hp : toFlagPairHom p.1.1 p.1.2 = h ≫ incidenceFlagSubschemeι R M k k :=
    toFlagPairHom_incidenceFlagHomEquiv_symm ⟨h, hh⟩
  rw [incidenceFlagFst_def, incidenceFlagSnd_def, ← Category.assoc, ← Category.assoc, ← hp,
    toFlagPairHom_fst, toFlagPairHom_snd, eq_of_nested_equal_rank k p.2]

/-- At equal quotient ranks `k₁ = k₂ = k`, `incidenceFlagFst` and `incidenceFlagSnd` coincide. -/
theorem incidenceFlagFst_eq_incidenceFlagSnd :
    incidenceFlagFst R M k k = incidenceFlagSnd R M k k :=
  (incidenceFlagScheme R M k k).affineCover.hom_ext _ _ fun i ↦ by
    rw [← cancel_epi ((incidenceFlagScheme R M k k).affineCover.X i).isoSpec.inv,
      ← Category.assoc, ← Category.assoc]
    exact spec_comp_incidenceFlagFst_eq_snd R M k _

/-- Composing `incidenceFlagFst` with `incidenceFlagDiagHom` is the identity at equal rank. -/
@[reassoc (attr := simp)] theorem incidenceFlagFst_diagHom :
    incidenceFlagFst R M k k ≫ incidenceFlagDiagHom R M k = 𝟙 (incidenceFlagScheme R M k k) := by
  rw [← cancel_mono (incidenceFlagSubschemeι R M k k), Category.assoc, Category.id_comp,
    show incidenceFlagDiagHom R M k ≫ incidenceFlagSubschemeι R M k k = flagPairDiag R M k from
      IsClosedImmersion.lift_fac _ _ _]
  exact flagPair_hom_ext
    (by rw [Category.assoc, flagPairDiag_fst, Category.comp_id, incidenceFlagSubschemeι_fst])
    (by rw [Category.assoc, flagPairDiag_snd, Category.comp_id, incidenceFlagSubschemeι_snd,
      incidenceFlagFst_eq_incidenceFlagSnd])

/-- **Equal-rank diagonal isomorphism**: `scheme R M k ≅ incidenceFlagScheme R M k k` with inverse
`incidenceFlagFst R M k k`. -/
@[expose] noncomputable def incidenceFlagDiagIso : scheme R M k ≅ incidenceFlagScheme R M k k where
  hom := incidenceFlagDiagHom R M k
  inv := incidenceFlagFst R M k k
  hom_inv_id := incidenceFlagDiagHom_fst R M k
  inv_hom_id := incidenceFlagFst_diagHom R M k

/-- Forward morphism of `incidenceFlagDiagIso`. -/
@[simp] theorem incidenceFlagDiagIso_hom :
    (incidenceFlagDiagIso R M k).hom = incidenceFlagDiagHom R M k := rfl

/-- Inverse morphism of `incidenceFlagDiagIso`. -/
@[simp] theorem incidenceFlagDiagIso_inv :
    (incidenceFlagDiagIso R M k).inv = incidenceFlagFst R M k k := rfl

/-- Slice isomorphism `Over.mk (toSpec R M k) ≅ Over.mk (incidenceFlagToSpec R M k k)`. -/
@[expose] noncomputable def incidenceFlagDiagOverIso :
    Over.mk (toSpec R M k) ≅ Over.mk (incidenceFlagToSpec R M k k) :=
  Over.isoMk (incidenceFlagDiagIso R M k) (incidenceFlagDiagHom_toSpec R M k)

/-- Underlying morphism of `incidenceFlagDiagOverIso`. -/
@[simp] theorem incidenceFlagDiagOverIso_hom_left :
    (incidenceFlagDiagOverIso R M k).hom.left = incidenceFlagDiagHom R M k := rfl

end DiagonalIso

end Module.Grassmannian

/-! ### 2. Multi-Step Quotient Flag Functor, Forgetful Maps, Pullbacks, and Duality -/

namespace Module

/-- An `r`-tuple `F : ∀ i : Fin r, G(k i, P; A)` is a **multi-step quotient flag** of profile
`k : Fin r → ℕ` if `(F i).toSubmodule ≤ (F j).toSubmodule` whenever `i ≤ j`. -/
@[expose] def IsQuotientFlag {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    {r : ℕ} {k : Fin r → ℕ} (F : ∀ i : Fin r, Grassmannian A P (k i)) : Prop :=
  ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule

/-- Definitional unfolding of `Module.IsQuotientFlag`. -/
theorem isQuotientFlag_def {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    {r : ℕ} {k : Fin r → ℕ} (F : ∀ i : Fin r, Grassmannian A P (k i)) :
    IsQuotientFlag F = ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule := rfl

/-- Characterization of `Module.IsQuotientFlag` by monotonicity of kernel submodules. -/
@[grind =] theorem isQuotientFlag_iff {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    {r : ℕ} {k : Fin r → ℕ} {F : ∀ i : Fin r, Grassmannian A P (k i)} :
    IsQuotientFlag F ↔ ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule := Iff.rfl

/-- The carrier `Fl(k; P; A)` of `r`-step quotient flags of profile `k : Fin r → ℕ` in `P`. -/
@[expose] def QuotientFlag (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P] {r : ℕ}
    (k : Fin r → ℕ) : Type _ := {F : ∀ i : Fin r, Grassmannian A P (k i) // IsQuotientFlag F}

/-- Definitional unfolding of `Module.QuotientFlag`. -/
theorem quotientFlag_def (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P] {r : ℕ}
    (k : Fin r → ℕ) : QuotientFlag A P k = {F : ∀ i, Grassmannian A P (k i) // IsQuotientFlag F} :=
  rfl

namespace QuotientFlag

section BasicAPI

variable {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P] {r : ℕ} {k : Fin r → ℕ}

/-- Evaluation of `F : QuotientFlag A P k` at step `i : Fin r`. -/
instance instCoeFun : CoeFun (QuotientFlag A P k) (fun _ ↦ ∀ i, Grassmannian A P (k i)) := ⟨(·.1)⟩

/-- Constructor for `Module.QuotientFlag` from `F` and `IsQuotientFlag F`. -/
@[expose] def mk (F : ∀ i : Fin r, Grassmannian A P (k i)) (hF : IsQuotientFlag F) :
    QuotientFlag A P k := ⟨F, hF⟩

/-- Evaluation of `QuotientFlag.mk F hF` at step `i`. -/
@[simp, grind =] theorem mk_apply (F : ∀ i : Fin r, Grassmannian A P (k i))
    (hF : IsQuotientFlag F) (i : Fin r) : mk F hF i = F i := rfl

/-- Componentwise extensionality for `Module.QuotientFlag`. -/
@[ext] theorem ext {F₁ F₂ : QuotientFlag A P k} (h : ∀ i : Fin r, F₁ i = F₂ i) : F₁ = F₂ :=
  Subtype.ext (funext h)

/-- Nested kernel monotonicity `(F i).toSubmodule ≤ (F j).toSubmodule` for `i ≤ j`. -/
theorem mono (F : QuotientFlag A P k) {i j : Fin r} (hij : i ≤ j) :
    (F i).toSubmodule ≤ (F j).toSubmodule := F.2 hij

/-- Over a nontrivial ring `A`, quotient ranks of `F : QuotientFlag A P k` are antitone. -/
theorem antitone_rank [Nontrivial A] (F : QuotientFlag A P k) {i j : Fin r} (hij : i ≤ j) :
    k j ≤ k i := PaperLib.Module.Grassmannian.le_of_nested_toSubmodule (F.mono hij)

/-- Monotone forgetful projection along an order-preserving map `σ : Fin s → Fin r`. -/
@[expose] def forget {s : ℕ} (σ : Fin s → Fin r) (hσ : Monotone σ) (F : QuotientFlag A P k) :
    QuotientFlag A P (k ∘ σ) := mk (fun j ↦ F (σ j)) fun _ _ hij ↦ F.mono (hσ hij)

/-- Definitional unfolding of `QuotientFlag.forget`. -/
theorem forget_def {s : ℕ} (σ : Fin s → Fin r) (hσ : Monotone σ) (F : QuotientFlag A P k) :
    F.forget σ hσ = mk (fun j ↦ F (σ j)) (fun _ _ hij ↦ F.mono (hσ hij)) := rfl

/-- Evaluation of `QuotientFlag.forget` at step `j`. -/
@[simp, grind =] theorem forget_apply {s : ℕ} (σ : Fin s → Fin r) (hσ : Monotone σ)
    (F : QuotientFlag A P k) (j : Fin s) : F.forget σ hσ j = F (σ j) := rfl

/-- Forgetting along `id` is the identity on quotient flags. -/
@[simp] theorem forget_id (F : QuotientFlag A P k) : F.forget id monotone_id = F := rfl

/-- Associativity of monotone forgetting along composable order-preserving maps. -/
theorem forget_comp {s t : ℕ} (σ : Fin s → Fin r) (hσ : Monotone σ)
    (τ : Fin t → Fin s) (hτ : Monotone τ) (F : QuotientFlag A P k) :
    (F.forget σ hσ).forget τ hτ = F.forget (σ ∘ τ) (hσ.comp hτ) := rfl

private def finTwoTuple {α : Fin 2 → Type*} (x₀ : α 0) (x₁ : α 1) : ∀ i : Fin 2, α i
  | ⟨0, _⟩ => x₀ | ⟨1, _⟩ => x₁

/-- Equivalence between `2`-step quotient flags and nested Grassmannian pairs. -/
def quotientFlagTwoEquiv (k : Fin 2 → ℕ) : QuotientFlag A P k ≃
    {p : Grassmannian A P (k 0) × Grassmannian A P (k 1) //
      p.1.toSubmodule ≤ p.2.toSubmodule} where
  toFun F := ⟨(F 0, F 1), F.mono (Fin.zero_le 1)⟩
  invFun p := mk (finTwoTuple p.1.1 p.1.2) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact p.2 | exact absurd hij (by decide)
  left_inv F := by ext i; fin_cases i <;> rfl
  right_inv _ := Subtype.ext (Prod.ext rfl rfl)

/-- First component of `quotientFlagTwoEquiv k F`. -/
@[simp, grind =] theorem quotientFlagTwoEquiv_apply_fst {k : Fin 2 → ℕ} (F : QuotientFlag A P k) :
    (quotientFlagTwoEquiv k F).1.1 = F 0 := by rfl

/-- Second component of `quotientFlagTwoEquiv k F`. -/
@[simp, grind =] theorem quotientFlagTwoEquiv_apply_snd {k : Fin 2 → ℕ} (F : QuotientFlag A P k) :
    (quotientFlagTwoEquiv k F).1.2 = F 1 := by rfl

/-- Initial step of `(quotientFlagTwoEquiv k).symm p`. -/
@[simp] theorem quotientFlagTwoEquiv_symm_zero {k : Fin 2 → ℕ}
    (p : {p : Grassmannian A P (k 0) × Grassmannian A P (k 1) //
      p.1.toSubmodule ≤ p.2.toSubmodule}) : (quotientFlagTwoEquiv k).symm p 0 = p.1.1 := by rfl

/-- Second step of `(quotientFlagTwoEquiv k).symm p`. -/
@[simp] theorem quotientFlagTwoEquiv_symm_one {k : Fin 2 → ℕ}
    (p : {p : Grassmannian A P (k 0) × Grassmannian A P (k 1) //
      p.1.toSubmodule ≤ p.2.toSubmodule}) : (quotientFlagTwoEquiv k).symm p 1 = p.1.2 := by rfl

/-- Iterated relative quotient equivalence for `2`-step flags via `flagEquiv`. -/
@[expose] noncomputable def quotientFlagTwoIteratedEquiv (k : Fin 2 → ℕ) : QuotientFlag A P k ≃
    Σ N₀ : Grassmannian A P (k 0), Grassmannian A (P ⧸ N₀.toSubmodule) (k 1) :=
  (quotientFlagTwoEquiv k).trans (PaperLib.Module.Grassmannian.flagEquiv (k 0) (k 1))

/-- First sigma component of `quotientFlagTwoIteratedEquiv k F`. -/
@[simp] theorem quotientFlagTwoIteratedEquiv_fst {k : Fin 2 → ℕ} (F : QuotientFlag A P k) :
    (quotientFlagTwoIteratedEquiv k F).1 = F 0 := by rfl

end BasicAPI

section Functoriality

universe u v₁ v₂ w
variable {R : Type u} [CommRing R] {M : Type v₁} [AddCommGroup M] [Module R M]
  {M' : Type v₂} [AddCommGroup M'] [Module R M']
  {A B C : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [CommRing C] [Algebra R C] {r : ℕ} {k : Fin r → ℕ}

/-- Componentwise base change of a relative quotient flag along `f : A →ₐ[R] B`. -/
noncomputable def map (f : A →ₐ[R] B) (F : QuotientFlag A (A ⊗[R] M) k) :
    QuotientFlag B (B ⊗[R] M) k := mk (fun i ↦ Grassmannian.map f (F i)) fun i j hij ↦ by
    rw [← PaperLib.Module.Grassmannian.incidenceLocus_eq_bot_iff,
      PaperLib.Module.Grassmannian.incidenceLocus_map,
      (PaperLib.Module.Grassmannian.incidenceLocus_eq_bot_iff (F i) (F j)).2 (F.mono hij),
      Ideal.map_bot]

/-- Componentwise evaluation of `QuotientFlag.map`. -/
@[simp, grind =] theorem map_apply (f : A →ₐ[R] B) (F : QuotientFlag A (A ⊗[R] M) k) (i : Fin r) :
    F.map f i = Grassmannian.map f (F i) := by rfl

/-- Base change of a relative quotient flag along `AlgHom.id R A` is the identity. -/
@[simp] theorem map_id (F : QuotientFlag A (A ⊗[R] M) k) : F.map (AlgHom.id R A) = F :=
  ext fun i ↦ (map_apply _ F i).trans (Grassmannian.map_id (k i) (.of R A) (F i))

/-- Functorial composition law for base change of relative quotient flags. -/
theorem map_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) (F : QuotientFlag A (A ⊗[R] M) k) :
    F.map (g.comp f) = (F.map f).map g := ext fun _ ↦ by simp [Grassmannian.map_comp]

/-- Monotone forgetting commutes with base change along `f : A →ₐ[R] B`. -/
@[simp] theorem map_forget {s : ℕ} (f : A →ₐ[R] B) (σ : Fin s → Fin r) (hσ : Monotone σ)
    (F : QuotientFlag A (A ⊗[R] M) k) : (F.forget σ hσ).map f = (F.map f).forget σ hσ :=
  ext fun _ ↦ by simp

/-- Covariant transport of relative quotient flags along `e : M ≃ₗ[R] M'`. -/
def congr (e : M ≃ₗ[R] M') : QuotientFlag A (A ⊗[R] M) k ≃ QuotientFlag A (A ⊗[R] M') k where
  toFun F := mk (fun i ↦ Grassmannian.mapLinearEquiv e (F i)) fun _ _ hij ↦ by
    rw [Grassmannian.toSubmodule_mapLinearEquiv, Grassmannian.toSubmodule_mapLinearEquiv]
    exact Submodule.map_mono (F.mono hij)
  invFun F' := mk (fun i ↦ Grassmannian.mapLinearEquiv e.symm (F' i)) fun _ _ hij ↦ by
    rw [Grassmannian.toSubmodule_mapLinearEquiv, Grassmannian.toSubmodule_mapLinearEquiv]
    exact Submodule.map_mono (F'.mono hij)
  left_inv F := ext fun i ↦ by
    change Grassmannian.mapLinearEquiv e.symm (Grassmannian.mapLinearEquiv e (F i)) = F i
    rw [← Grassmannian.mapLinearEquiv_symm_apply]
    exact (Grassmannian.mapLinearEquiv e).symm_apply_apply (F i)
  right_inv F' := ext fun i ↦ by
    change Grassmannian.mapLinearEquiv e (Grassmannian.mapLinearEquiv e.symm (F' i)) = F' i
    rw [← Grassmannian.mapLinearEquiv_symm_apply]
    exact (Grassmannian.mapLinearEquiv e).apply_symm_apply (F' i)

/-- Componentwise evaluation of `QuotientFlag.congr`. -/
@[simp, grind =] theorem congr_apply (e : M ≃ₗ[R] M') (F : QuotientFlag A (A ⊗[R] M) k)
    (i : Fin r) : congr e F i = Grassmannian.mapLinearEquiv e (F i) := by rfl

/-- Inverse of `QuotientFlag.congr e` is `QuotientFlag.congr e.symm`. -/
@[simp] theorem congr_symm (e : M ≃ₗ[R] M') :
    (congr e : QuotientFlag A (A ⊗[R] M) k ≃ QuotientFlag A (A ⊗[R] M') k).symm =
      congr e.symm := by ext F' i; rfl

/-- Transport along `LinearEquiv.refl R M` is the identity on quotient flags. -/
@[simp] theorem congr_refl (F : QuotientFlag A (A ⊗[R] M) k) : congr (LinearEquiv.refl R M) F = F :=
  ext fun _ ↦ by simp

/-- Naturality of `QuotientFlag.congr` along `f : A →ₐ[R] B`. -/
theorem map_congr (f : A →ₐ[R] B) (e : M ≃ₗ[R] M') (F : QuotientFlag A (A ⊗[R] M) k) :
    (congr e F).map f = congr e (F.map f) := ext fun _ ↦ by simp [Grassmannian.map_mapLinearEquiv]

/-- Contravariant pullback of relative quotient flags along surjective `f : M →ₗ[R] M'`. -/
noncomputable def comapSurjective (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (F' : QuotientFlag A (A ⊗[R] M') k) : QuotientFlag A (A ⊗[R] M) k :=
  mk (fun i ↦ Grassmannian.comapSurjective f hf (F' i)) fun _ _ hij ↦ by
    rw [Grassmannian.toSubmodule_comapSurjective, Grassmannian.toSubmodule_comapSurjective]
    exact Submodule.comap_mono (F'.mono hij)

/-- Componentwise evaluation of `QuotientFlag.comapSurjective`. -/
@[simp, grind =] theorem comapSurjective_apply (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (F' : QuotientFlag A (A ⊗[R] M') k) (i : Fin r) :
    comapSurjective f hf F' i = Grassmannian.comapSurjective f hf (F' i) := by rfl

/-- `QuotientFlag.comapSurjective f hf` is injective for every surjective `f : M →ₗ[R] M'`. -/
theorem comapSurjective_injective (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    Function.Injective (comapSurjective (A := A) (k := k) f hf) :=
  fun _ _ h ↦ ext fun i ↦ Grassmannian.comapSurjective_injective f hf <| by
    simpa only [comapSurjective_apply] using congrArg (fun F ↦ F i) h

/-- Naturality of `QuotientFlag.comapSurjective` along `g : A →ₐ[R] B`. -/
theorem map_comapSurjective (g : A →ₐ[R] B) (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (F' : QuotientFlag A (A ⊗[R] M') k) :
    (comapSurjective f hf F').map g = comapSurjective f hf (F'.map g) :=
  ext fun _ ↦ by simp [Grassmannian.map_comapSurjective]

/-- Surjective pullback identifies `QuotientFlag A (A ⊗[R] M') k` with flags containing
`LinearMap.ker (f.baseChange A)` in every step. -/
noncomputable def comapSurjectiveEquiv (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    QuotientFlag A (A ⊗[R] M') k ≃ {F : QuotientFlag A (A ⊗[R] M) k //
      ∀ i : Fin r, LinearMap.ker (f.baseChange A) ≤ (F i).toSubmodule} where
  toFun F' := ⟨comapSurjective f hf F', fun i _ hx ↦ by
    rw [comapSurjective_apply, Grassmannian.toSubmodule_comapSurjective, Submodule.mem_comap,
      LinearMap.mem_ker.1 hx]; exact (F' i).toSubmodule.zero_mem⟩
  invFun F := mk (fun i ↦ (Grassmannian.comapSurjectiveEquiv f hf).symm
      ⟨F.1 i, (Grassmannian.submoduleVanishingIdeal_eq_bot_iff _ _).2
        ((Grassmannian.ker_baseChange_of_surjective f hf).symm.trans_le (F.2 i))⟩)
    fun _ _ hij ↦ by
      rw [Grassmannian.toSubmodule_comapSurjectiveEquiv_symm_apply,
        Grassmannian.toSubmodule_comapSurjectiveEquiv_symm_apply]
      exact Submodule.map_mono (F.1.mono hij)
  left_inv F' := ext fun i ↦ by
    change (Grassmannian.comapSurjectiveEquiv f hf).symm ⟨comapSurjective f hf F' i, _⟩ = F' i
    rw [show (⟨comapSurjective f hf F' i, _⟩ : {N : Grassmannian A (A ⊗[R] M) (k i) //
        Grassmannian.submoduleVanishingIdeal N (LinearMap.ker f) = ⊥}) =
        Grassmannian.comapSurjectiveEquiv f hf (F' i) from Subtype.ext (by simp)]
    exact (Grassmannian.comapSurjectiveEquiv f hf).symm_apply_apply (F' i)
  right_inv F := Subtype.ext <| ext fun i ↦ by
    change Grassmannian.comapSurjective f hf ((Grassmannian.comapSurjectiveEquiv f hf).symm _) = _
    rw [← Grassmannian.coe_comapSurjectiveEquiv_apply]
    exact congrArg Subtype.val ((Grassmannian.comapSurjectiveEquiv f hf).apply_symm_apply _)

/-- Underlying pulled-back flag of `comapSurjectiveEquiv f hf F'`. -/
@[simp] theorem coe_comapSurjectiveEquiv_apply (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (F' : QuotientFlag A (A ⊗[R] M') k) :
    (comapSurjectiveEquiv f hf F').1 = comapSurjective f hf F' := by rfl

/-- For `r = m + 1`, surjective pullback reduces to `LinearMap.ker (f.baseChange A) ≤ F 0`. -/
noncomputable def comapSurjectiveSuccEquiv {m : ℕ} {k : Fin (m + 1) → ℕ}
    (f : M →ₗ[R] M') (hf : Function.Surjective f) : QuotientFlag A (A ⊗[R] M') k ≃
      {F : QuotientFlag A (A ⊗[R] M) k // LinearMap.ker (f.baseChange A) ≤ (F 0).toSubmodule} :=
  (comapSurjectiveEquiv f hf).trans <|
    Equiv.subtypeEquivRight fun F ↦ ⟨fun h ↦ h 0, fun h0 i ↦ h0.trans (F.mono (Fin.zero_le i))⟩

/-- Underlying pulled-back flag of `comapSurjectiveSuccEquiv f hf F'`. -/
@[simp] theorem coe_comapSurjectiveSuccEquiv_apply {m : ℕ} {k : Fin (m + 1) → ℕ}
    (f : M →ₗ[R] M') (hf : Function.Surjective f) (F' : QuotientFlag A (A ⊗[R] M') k) :
    (comapSurjectiveSuccEquiv f hf F').1 = comapSurjective f hf F' := by rfl

end Functoriality

section Duality

universe u v w
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M] {n r : ℕ} {k : Fin r → ℕ}
  {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
private def grassmannianRankCongr {P : Type*} [AddCommGroup P] [Module A P] {k₁ k₂ : ℕ}
    (h : k₁ = k₂) : Grassmannian A P k₁ ≃ Grassmannian A P k₂ where
  toFun N := ⟨N.toSubmodule, N.finite_quotient, N.projective_quotient,
    fun p ↦ h ▸ N.rankAtStalk_eq p⟩
  invFun N := ⟨N.toSubmodule, N.finite_quotient, N.projective_quotient,
    fun p ↦ h.symm ▸ N.rankAtStalk_eq p⟩
  left_inv _ := Grassmannian.ext rfl
  right_inv _ := Grassmannian.ext rfl

/-- Order-reversing annihilator dual flag `F^⊥` of profile `i ↦ n - k i.rev`. -/
noncomputable def dual (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n)
    (hk : ∀ i : Fin r, k i ≤ n) (F : QuotientFlag A (A ⊗[R] M) k) :
    QuotientFlag A (A ⊗[R] Module.Dual R M) (fun i : Fin r ↦ n - k i.rev) :=
  mk (fun i ↦ Grassmannian.dualPoint hn (hk i.rev) (F i.rev)) fun _ _ hij _ hz ↦ by
    rw [Grassmannian.mem_toSubmodule_dualPoint_iff] at hz ⊢
    exact fun x hx ↦ hz x (F.mono (Fin.rev_le_rev.mpr hij) hx)

/-- Componentwise evaluation of `QuotientFlag.dual`. -/
@[simp, grind =] theorem dual_apply (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n)
    (hk : ∀ i : Fin r, k i ≤ n) (F : QuotientFlag A (A ⊗[R] M) k) (i : Fin r) :
    F.dual hn hk i = Grassmannian.dualPoint hn (hk i.rev) (F i.rev) := by rfl

/-- **Order-reversing annihilator duality equivalence for multi-step quotient flags**:
`QuotientFlag A (A ⊗[R] M) k ≃ QuotientFlag A (A ⊗[R] Module.Dual R M) (fun i ↦ n - k i.rev)`. -/
noncomputable def dualEquiv (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n)
    (hk : ∀ i : Fin r, k i ≤ n) : QuotientFlag A (A ⊗[R] M) k ≃
      QuotientFlag A (A ⊗[R] Module.Dual R M) (fun i : Fin r ↦ n - k i.rev) where
  toFun := dual hn hk
  invFun G := mk (fun i ↦ (Grassmannian.dualPointEquiv hn (hk i)).symm
      (grassmannianRankCongr (congrArg (fun j : Fin r ↦ n - k j) (Fin.rev_rev _)) (G i.rev)))
    fun _ _ hij ↦ by
      rw [Grassmannian.toSubmodule_dualPointEquiv_symm_apply,
        Grassmannian.toSubmodule_dualPointEquiv_symm_apply,
        Grassmannian.toSubmodule_mapLinearEquiv, Grassmannian.toSubmodule_mapLinearEquiv]
      refine Submodule.map_mono fun _ hz ↦ ?_
      rw [Grassmannian.mem_toSubmodule_dualPoint_iff] at hz ⊢
      exact fun y hy ↦ hz y (G.mono (Fin.rev_le_rev.mpr hij) hy)
  left_inv F := ext fun i ↦ by
    have hpt : grassmannianRankCongr (congrArg (fun j : Fin r ↦ n - k j) (Fin.rev_rev _))
        (Grassmannian.dualPoint hn (hk i.rev.rev) (F i.rev.rev)) =
        Grassmannian.dualPointEquiv hn (hk i) (F i) := by
      rw [Grassmannian.dualPointEquiv_apply]; apply Grassmannian.ext; ext z
      change z ∈ (Grassmannian.dualPoint _ _ _).toSubmodule ↔
        z ∈ (Grassmannian.dualPoint _ _ _).toSubmodule
      rw [Grassmannian.mem_toSubmodule_dualPoint_iff,
        Grassmannian.mem_toSubmodule_dualPoint_iff, Fin.rev_rev]
    change (Grassmannian.dualPointEquiv hn (hk i)).symm
      (grassmannianRankCongr _ (F.dual hn hk i.rev)) = F i
    rw [dual_apply, hpt]; exact (Grassmannian.dualPointEquiv hn (hk i)).symm_apply_apply (F i)
  right_inv G := ext fun i ↦ by
    let g := grassmannianRankCongr (congrArg (n - k ·) (Fin.rev_rev _)) (G i.rev.rev)
    have hpt : Grassmannian.dualPoint hn (hk i.rev)
        ((Grassmannian.dualPointEquiv hn (hk i.rev)).symm g) = g :=
      (Grassmannian.dualPointEquiv_apply hn (hk i.rev) _).symm.trans
        ((Grassmannian.dualPointEquiv hn (hk i.rev)).apply_symm_apply g)
    exact Grassmannian.ext <| (congrArg Grassmannian.toSubmodule hpt).trans <| by
      change (G i.rev.rev).toSubmodule = (G i).toSubmodule; rw [Fin.rev_rev]

/-- Forward evaluation of `QuotientFlag.dualEquiv`. -/
@[simp] theorem dualEquiv_apply (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n)
    (hk : ∀ i : Fin r, k i ≤ n) (F : QuotientFlag A (A ⊗[R] M) k) :
    dualEquiv hn hk F = F.dual hn hk := by rfl

/-- Naturality of `QuotientFlag.dualEquiv` along `f : A →ₐ[R] B`. -/
theorem map_dualEquiv (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n)
    (hk : ∀ i : Fin r, k i ≤ n) (f : A →ₐ[R] B) (F : QuotientFlag A (A ⊗[R] M) k) :
    (dualEquiv hn hk F).map f = dualEquiv hn hk (F.map f) :=
  ext fun _ ↦ by simp [Grassmannian.map_dualPoint]

end Duality

section FieldSpecialization

/-- **Field specialization**: over a field `K` with `[Module.Finite K V]`, `Module.rank K V = n`,
and `∀ i, k i ≤ n`, `QuotientFlag K V k` corresponds canonically to
`Module.PartialFlag K (fun i ↦ n - k i) V`. -/
noncomputable def equivPartialFlag {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {n r : ℕ} {k : Fin r → ℕ} (hV : Module.rank K V = n) (hk : ∀ i, k i ≤ n) :
    QuotientFlag K V k ≃ PartialFlag K (fun i : Fin r ↦ n - k i) V where
  toFun F := ⟨fun i ↦ (F i).toSubmodule, inferInstance, fun _ _ hij ↦ F.mono hij, fun i ↦ by
    obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum K))
    have hquot : Module.finrank K (V ⧸ (F i).toSubmodule) = k i :=
      (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K)
        (M := V ⧸ (F i).toSubmodule)) p).symm.trans
        ((F i).rankAtStalk_eq p)
    have hsum := ((F i).toSubmodule).finrank_quotient_add_finrank
    rw [hquot, Module.finrank_eq_of_rank_eq hV] at hsum; omega⟩
  invFun E := mk (fun i ↦ ⟨E.subspace i, inferInstance, inferInstance, fun p ↦ by
    have hstalk : Module.rankAtStalk (V ⧸ E.subspace i) p = Module.finrank K (V ⧸ E.subspace i) :=
      congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K) (M := V ⧸ E.subspace i)) p
    have hsum := (E.subspace i).finrank_quotient_add_finrank
    rw [E.finrank_subspace i, Module.finrank_eq_of_rank_eq hV] at hsum
    have hki := hk i; rw [hstalk]; omega⟩) fun _ _ hij ↦ E.mono hij
  left_inv _ := ext fun _ ↦ Grassmannian.ext rfl
  right_inv _ := PartialFlag.ext rfl

/-- Subspace at step `i` of `equivPartialFlag hV hk F`. -/
@[simp, grind =] theorem equivPartialFlag_subspace {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {n r : ℕ} {k : Fin r → ℕ} (hV : Module.rank K V = n)
    (hk : ∀ i : Fin r, k i ≤ n) (F : QuotientFlag K V k) (i : Fin r) :
    (equivPartialFlag hV hk F).subspace i = (F i).toSubmodule := by rfl

/-- Kernel submodule at step `i` of `(equivPartialFlag hV hk).symm E`. -/
@[simp, grind =] theorem toSubmodule_equivPartialFlag_symm {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {n r : ℕ} {k : Fin r → ℕ} (hV : Module.rank K V = n)
    (hk : ∀ i : Fin r, k i ≤ n) (E : PartialFlag K (fun i : Fin r ↦ n - k i) V) (i : Fin r) :
    ((equivPartialFlag hV hk).symm E i).toSubmodule = E.subspace i := by rfl

end FieldSpecialization

end QuotientFlag

namespace Grassmannian

universe u v w

/-- Covariant **relative multi-step quotient flag functor** `CommAlgCat R ⥤ Type _`. -/
@[expose, simps] noncomputable def quotientFlagFunctor (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] {r : ℕ} (k : Fin r → ℕ) :
    CommAlgCat.{w, u} R ⥤ Type (max v w) where
  obj A := QuotientFlag A (A ⊗[R] M) k
  map f := TypeCat.ofHom (QuotientFlag.map f.hom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun F ↦ QuotientFlag.map_id F
  map_comp f g := ConcreteCategory.hom_ext _ _ fun F ↦ QuotientFlag.map_comp f.hom g.hom F

/-- Natural forgetful transformation between `quotientFlagFunctor`s along monotone `σ`. -/
@[expose, simps] noncomputable def quotientFlagForgetNatTrans (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] {r s : ℕ} (k : Fin r → ℕ) (σ : Fin s → Fin r) (hσ : Monotone σ) :
    quotientFlagFunctor.{u, v, w} R M k ⟶ quotientFlagFunctor.{u, v, w} R M (k ∘ σ) where
  app A := TypeCat.ofHom fun F : QuotientFlag A (A ⊗[R] M) k ↦ F.forget σ hσ
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun F ↦
    (QuotientFlag.map_forget f.hom σ hσ F).symm

end Grassmannian

/-! ### 3. Explicit `[Nontrivial]` Positive and Negative Witnesses over `ℤ` -/

section IntWitnesses

/-- Positive non-vacuity witness for `Module.IsQuotientFlag` over `ℤ` on `Fin 3 → ℤ`. -/
theorem exists_isQuotientFlag_fin_three_int :
    ∃ F : ∀ i : Fin 2, Grassmannian ℤ (ℤ ⊗[ℤ] (Fin 3 → ℤ)) (![2, 1] i), IsQuotientFlag F := by
  obtain ⟨N₁, N₂, hle, -, -, -⟩ := PaperLib.Module.Grassmannian.intIncidenceWitness_bot_and_top
  refine ⟨QuotientFlag.finTwoTuple N₁ N₂, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact hle | exact absurd hij (by decide)

/-- Negative non-tautology witness for `Module.IsQuotientFlag` over `ℤ` on `Fin 3 → ℤ`. -/
theorem exists_not_isQuotientFlag_fin_three_int :
    ∃ F : ∀ i : Fin 2, Grassmannian ℤ (ℤ ⊗[ℤ] (Fin 3 → ℤ)) (![1, 2] i), ¬ IsQuotientFlag F := by
  obtain ⟨N₁, N₂, -, hnle, -, -⟩ := PaperLib.Module.Grassmannian.intIncidenceWitness_bot_and_top
  refine ⟨QuotientFlag.finTwoTuple N₂ N₁, fun h ↦ hnle ?_⟩; exact h (Fin.zero_le 1)

/-- Explicit `[Nontrivial]` nonemptiness witness for `incidenceFlagScheme ℤ (Fin 3 → ℤ) 2 1`. -/
theorem Grassmannian.nonempty_incidenceFlagScheme_fin_three_int :
    Nonempty (Grassmannian.incidenceFlagScheme ℤ (Fin 3 → ℤ) 2 1) := by
  obtain ⟨N₁, N₂, hle, -, -, -⟩ := PaperLib.Module.Grassmannian.intIncidenceWitness_bot_and_top
  let h := Grassmannian.incidenceFlagHomEquiv ℤ (Fin 3 → ℤ) 2 1 ℤ ⟨(N₁, N₂), hle⟩
  obtain ⟨pt⟩ := (inferInstance : Nonempty (Spec (.of ℤ))); exact ⟨h.1 pt⟩

/-- Explicit over-rank emptiness witness for `incidenceFlagScheme ℤ (Fin 3 → ℤ) 1 2`. -/
theorem Grassmannian.isEmpty_incidenceFlagScheme_fin_three_int :
    IsEmpty (Grassmannian.incidenceFlagScheme ℤ (Fin 3 → ℤ) 1 2) :=
  Grassmannian.isEmpty_incidenceFlagScheme_of_lt (by decide : 1 < 2)

end IntWitnesses

end Module
