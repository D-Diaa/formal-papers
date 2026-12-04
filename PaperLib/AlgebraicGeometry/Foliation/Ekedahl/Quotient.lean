module

public import PaperLib.AlgebraicGeometry.Foliation.Ekedahl.MorphismFoliation
public import PaperLib.AlgebraicGeometry.Morphisms.FrobeniusCover
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.RelativeSpec.Counit
public import TauCeti.AlgebraicGeometry.RelativeSpec.SubalgebraPresheaf
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import TauCeti.AlgebraicGeometry.Frobenius.Finite
import TauCeti.AlgebraicGeometry.Morphisms.UniversallyInjective
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RelativeSpec.AffineFunctions
import TauCeti.AlgebraicGeometry.RelativeSpec.MorphismProperties

/-!
# Quotient of a Characteristic-p Scheme by a Tangent Subsheaf

For an integral scheme `X` in prime characteristic `p` (`hX : (p : Γ(X, ⊤)) = 0`) over a base
scheme `S` and a tangent subsheaf `ℱ : (X ↘ S).TangentSubsheaf`, this module constructs the
quotient scheme `X / ℱ` as the relative spectrum of the annihilated subalgebra presheaf of
`(X.frobenius p hX)_* 𝒪_X` and establishes its basic algebraic-geometric properties:

1. **Quotient by a tangent subsheaf (`\ref{foltomor}`)**:
   - Proves `IsAffineHom (X.frobenius p hX)` and defines `annihilatedSubalgebraPresheaf p hX ℱ`
     of sections of `(X.frobenius p hX)_* 𝒪_X` annihilated by all local sections of `ℱ`.
   - Proves `IsCoequifibered` over integral schemes
     (`isCoequifibered_annihilatedSubalgebraPresheaf`) and defines `quotientScheme`,
     `quotientHom : X ⟶ quotientScheme`, and `quotientFactor : quotientScheme ⟶ X` satisfying
     `quotientHom ≫ quotientFactor = X.frobenius`, together with the `S`-scheme structure over
     perfect bases `[IsPerfect S p]`.
2. **Geometric properties and chart/function-field bridges**:
   - Proves `IsUniversalHomeomorphism (quotientHom p hX ℱ)`, `IsIntegral`, and `IsNormalScheme`
     for `quotientScheme p hX ℱ`.
   - Over a perfect field `k` of characteristic `p`, proves `IsFinite (quotientFactor p hX ℱ)`,
     `IsVarietyOver k` for `quotientScheme p hX ℱ`, `IsFrobCover (quotientHom p hX ℱ)`, and
     `IsHeightOnePurelyInseparable p hX (quotientHom p hX ℱ)`.
   - Provides clean chart and function-field bridges (`frobeniusChartIso`, `quotientCoverChart`,
     `quotientHom_chart_comp`, `quotientHom_functionFieldMap_of_cov`) for Ekedahl's
     correspondence.

## Main declarations

* `AlgebraicGeometry.Scheme.isAffineHom_frobenius`
* `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.frobeniusSectionsEquiv`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.annihilatedSubalgebraPresheaf`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.quotientScheme`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.quotientHom`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.quotientFactor`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.quotientHom_comp_quotientFactor`
* `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isUniversalHomeomorphism_quotientHom`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isIntegral_quotientScheme`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isNormalScheme_quotientScheme`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isFinite_quotientFactor`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isVarietyOver_quotientScheme`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isFrobCover_quotientHom`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isHeightOnePurelyInseparable_quotientHom`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
  TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry.Scheme

/-! ### 1. Quotient by a tangent subsheaf (`\ref{foltomor}`) -/

section FrobeniusAffine

/-- The absolute Frobenius `X.frobenius p hX` of any characteristic-`p` scheme is an affine
morphism, as it pulls back every open to itself. -/
instance isAffineHom_frobenius (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) :
    IsAffineHom (X.frobenius p hX) where
  isAffine_preimage _ hU := by rw [Scheme.frobenius_preimage]; exact hU

end FrobeniusAffine

namespace Hom.TangentSubsheaf

section QuotientConstruction

variable {X S : Scheme.{u}} [X.Over S]

/-- Canonical ring equivalence identifying sections of
`(X.frobenius p hX).pushforwardStructureAlgebra` over `U : X.Opens` with `Γ(X, U)`. -/
noncomputable def frobeniusSectionsEquiv (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (U : X.Opens) :
    Γ((X.frobenius p hX).pushforwardStructureAlgebra.X, U) ≃+* Γ(X, U) :=
  ((X.frobenius p hX).pushforwardStructureAlgebraSectionsRingEquiv U).trans
    (X.presheaf.mapIso (eqToIso (Scheme.frobenius_preimage hX U)).symm.op).commRingCatIsoToRingEquiv

/-- Under `frobeniusSectionsEquiv`, the structure map from `Γ(X, U)` sends `r` to `r ^ p`. -/
theorem frobeniusSectionsEquiv_algebraMap (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (U : X.Opens) (r : Γ(X, U)) :
    frobeniusSectionsEquiv p hX U
        (algebraMap Γ(X, U) Γ((X.frobenius p hX).pushforwardStructureAlgebra.X, U) r) =
      r ^ p := by
  dsimp only [frobeniusSectionsEquiv, RingEquiv.trans_apply]
  rw [Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply,
    Scheme.Hom.pushforwardStructureAlgebra_algebraMap,
    Scheme.Hom.app_eq_appLE, Scheme.frobenius_appLE_apply]
  have hid : (eqToIso (Scheme.frobenius_preimage hX U)).inv ≫
      homOfLE (Scheme.frobenius_preimage hX U).le = 𝟙 U :=
    Subsingleton.elim _ _
  change (X.presheaf.map (eqToIso (Scheme.frobenius_preimage hX U)).inv.op)
      ((X.presheaf.map (homOfLE (Scheme.frobenius_preimage hX U).le).op r) ^ p) = r ^ p
  rw [map_pow, ← CommRingCat.comp_apply, ← X.presheaf.map_comp, ← op_comp, hid, op_id,
    X.presheaf.map_id, CommRingCat.id_apply]

/-- Under `frobeniusSectionsEquiv`, the Frobenius comorphism `(X.frobenius p hX).app U` sends `r`
to `r ^ p`. -/
@[simp, grind =]
theorem frobeniusSectionsEquiv_app (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (U : X.Opens) (r : Γ(X, U)) :
    frobeniusSectionsEquiv p hX U ((X.frobenius p hX).app U r) = r ^ p := by
  have h := frobeniusSectionsEquiv_algebraMap p hX U r
  rwa [Scheme.Hom.pushforwardStructureAlgebra_algebraMap] at h

/-- Restriction of sections of `(X.frobenius p hX).pushforwardStructureAlgebra` corresponds
under `frobeniusSectionsEquiv` to ordinary restriction in `X.presheaf`. -/
theorem frobeniusSectionsEquiv_restrictSections (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) {U V : X.Opens} (i : V ⟶ U)
    (x : Γ((X.frobenius p hX).pushforwardStructureAlgebra.X, U)) :
    frobeniusSectionsEquiv p hX V
        ((X.frobenius p hX).pushforwardStructureAlgebra.restrictSections i x) =
      X.presheaf.map i.op (frobeniusSectionsEquiv p hX U x) := by
  dsimp only [frobeniusSectionsEquiv, RingEquiv.trans_apply]
  have hx : (X.frobenius p hX).pushforwardStructureAlgebraSectionsRingEquiv V
        ((X.frobenius p hX).pushforwardStructureAlgebra.restrictSections i x) =
      X.presheaf.map ((Opens.map (X.frobenius p hX).base).map i).op
        ((X.frobenius p hX).pushforwardStructureAlgebraSectionsRingEquiv U x) := by
    have h := ConcreteCategory.congr_hom
      ((X.frobenius p hX).pushforwardStructureAlgebraPresheafIso.hom.naturality i.op) x
    change ((X.frobenius p hX).pushforwardStructureAlgebraPresheafIso.hom.app (op V))
        (((X.frobenius p hX).pushforwardStructureAlgebra.sectionsPresheaf.map i.op) x) =
      X.presheaf.map ((Opens.map (X.frobenius p hX).base).map i).op
        (((X.frobenius p hX).pushforwardStructureAlgebraPresheafIso.hom.app (op U)) x) at h
    rw [Scheme.Hom.pushforwardStructureAlgebraPresheafIso_hom_app,
      Scheme.Hom.pushforwardStructureAlgebraPresheafIso_hom_app] at h
    exact h
  rw [hx]
  change (X.presheaf.map ((Opens.map (X.frobenius p hX).base).map i).op ≫
      X.presheaf.map (eqToIso (Scheme.frobenius_preimage hX V)).inv.op) _ =
    (X.presheaf.map (eqToIso (Scheme.frobenius_preimage hX U)).inv.op ≫
      X.presheaf.map i.op) _
  have hhom : (eqToIso (Scheme.frobenius_preimage hX V)).inv ≫
        (Opens.map (X.frobenius p hX).base).map i =
      i ≫ (eqToIso (Scheme.frobenius_preimage hX U)).inv := Subsingleton.elim _ _
  rw [← X.presheaf.map_comp, ← X.presheaf.map_comp, ← op_comp, ← op_comp, hhom]

private lemma evalOpen_pow_prime_eq_zero {p : ℕ} (hX : (p : Γ(X, ⊤)) = 0)
    {U V : X.Opens} (hVU : V ≤ U) (ν : (U.ι ≫ (X ↘ S)).TangentDerivation) (a : Γ(X, V)) :
    ν.evalOpen hVU (a ^ p) = 0 := by
  have hpow : ∀ n : ℕ, ν.evalOpen hVU (a ^ n) = n • (a ^ (n - 1) * ν.evalOpen hVU a) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => cases n with
      | zero => simp
      | succ n =>
        rw [pow_succ, Derivation.evalOpen_mul, ih, Nat.succ_sub_one]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        rw [pow_succ]; ring
  rw [hpow p, ← Nat.cast_smul_eq_nsmul Γ(X, V), Scheme.natCast_app_eq_zero hX V, zero_smul]

/-- The presheaf of subalgebras of `(X.frobenius p hX).pushforwardStructureAlgebra` consisting of
local sections on `U` whose underlying function on `X` is annihilated on every open `V ≤ U` by all
local derivations in `ℱ.sections V`. -/
noncomputable def annihilatedSubalgebraPresheaf (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf) :
    (X.frobenius p hX).pushforwardStructureAlgebra.SubalgebraPresheaf where
  sections U :=
    { carrier := {x | ∀ (V : X.Opens) (hVU : V ≤ U)
        (ν : (V.ι ≫ (X ↘ S)).TangentDerivation),
        ν ∈ ℱ.sections V →
          ν.evalOpen le_rfl (X.presheaf.map (homOfLE hVU).op
            (frobeniusSectionsEquiv p hX U x)) = 0}
      zero_mem' := fun _ _ _ _ ↦ by rw [map_zero, map_zero, map_zero]
      add_mem' := fun {x y} hx hy V hVU ν hν ↦ by
        rw [map_add, map_add, map_add, hx V hVU ν hν, hy V hVU ν hν, add_zero]
      mul_mem' := fun {x y} hx hy V hVU ν hν ↦ by
        rw [map_mul, map_mul, Derivation.evalOpen_mul, hx V hVU ν hν, hy V hVU ν hν,
          mul_zero, mul_zero, add_zero]
      algebraMap_mem' := fun r V _ ν _ ↦ by
        rw [frobeniusSectionsEquiv_algebraMap p hX U r, map_pow]
        exact evalOpen_pow_prime_eq_zero hX le_rfl ν _ }
  restrictSections_mem {U W} i {x} hx V hVW ν hν := by
    rw [frobeniusSectionsEquiv_restrictSections p hX i x, ← CommRingCat.comp_apply,
      ← X.presheaf.map_comp, ← op_comp]
    exact hx V (hVW.trans i.le) ν hν

/-- Definitional carrier characterization of `annihilatedSubalgebraPresheaf`. -/
theorem annihilatedSubalgebraPresheaf_def (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ℱ : (X ↘ S).TangentSubsheaf) (U : X.Opens) :
    ((annihilatedSubalgebraPresheaf p hX ℱ).sections U :
        Set Γ((X.frobenius p hX).pushforwardStructureAlgebra.X, U)) =
      {x | ∀ (V : X.Opens) (hVU : V ≤ U) (ν : (V.ι ≫ (X ↘ S)).TangentDerivation),
        ν ∈ ℱ.sections V →
          ν.evalOpen le_rfl (X.presheaf.map (homOfLE hVU).op
            (frobeniusSectionsEquiv p hX U x)) = 0} := rfl

/-- Membership characterization for `(annihilatedSubalgebraPresheaf p hX ℱ).sections U`. -/
@[simp, grind =]
theorem mem_annihilatedSubalgebraPresheaf_iff {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
    {ℱ : (X ↘ S).TangentSubsheaf} {U : X.Opens}
    {x : Γ((X.frobenius p hX).pushforwardStructureAlgebra.X, U)} :
    x ∈ (annihilatedSubalgebraPresheaf p hX ℱ).sections U ↔
      ∀ (V : X.Opens) (hVU : V ≤ U) (ν : (V.ι ≫ (X ↘ S)).TangentDerivation),
        ν ∈ ℱ.sections V →
          ν.evalOpen le_rfl (X.presheaf.map (homOfLE hVU).op
            (frobeniusSectionsEquiv p hX U x)) = 0 :=
  Iff.rfl

/-- Every nonempty open subset of an integral scheme contains its generic point. -/
lemma genericPoint_mem_of_nonempty [IsIntegral X] {U : X.Opens} (hU : Nonempty U) :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨hU.some.1, trivial, hU.some.2⟩

/-- Over a nonempty open subset of an integral scheme, sections of
`(X.frobenius p hX).pushforwardStructureAlgebra` form an integral domain. -/
lemma isDomain_frobeniusSections [IsIntegral X] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (U : X.Opens) [Nonempty U] :
    IsDomain Γ((X.frobenius p hX).pushforwardStructureAlgebra.X, U) :=
  (frobeniusSectionsEquiv p hX U).injective.isDomain (frobeniusSectionsEquiv p hX U).toRingHom

/-- Over an empty open subset, sections of `annihilatedSubalgebraPresheaf` form a subsingleton. -/
lemma subsingleton_annihilatedSections_of_not_nonempty (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf) {U : X.Opens}
    (hU : ¬ Nonempty U) :
    Subsingleton ((annihilatedSubalgebraPresheaf p hX ℱ).sections U) :=
  let hbot : U = ⊥ :=
    Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hU ⟨⟨x, hx⟩⟩)
  let _ : Subsingleton Γ(X, U) :=
    CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hbot)
  ⟨fun _ _ ↦ Subtype.ext ((frobeniusSectionsEquiv p hX U).injective (Subsingleton.elim _ _))⟩

private lemma isLocalization_away_subalgebra_frobenius {A Aₘ B Bₘ S₁ S₂ : Type*}
    [CommRing A] [CommRing Aₘ] [CommRing B] [CommRing Bₘ]
    [CommRing S₁] [CommRing S₂] (instAlg : Algebra S₁ S₂)
    (p : ℕ) [hp : Fact p.Prime] (r : B) (r₁ : S₁)
    (eU : A ≃+* B) (eDr : Aₘ ≃+* Bₘ) (φ : A →+* Aₘ) (ψ : B →+* Bₘ)
    (_ : let _ := ψ.toAlgebra; IsLocalization.Away r Bₘ)
    (ι₁ : S₁ →+* A) (ι₂ : S₂ →+* Aₘ) (hι₂ : Function.Injective ι₂)
    (hφ : ∀ x : S₁, ι₂ (@algebraMap _ _ _ _ instAlg x) = φ (ι₁ x))
    (hcomm : ∀ x : A, eDr (φ x) = ψ (eU x))
    (hr₁ : eU (ι₁ r₁) = r ^ p)
    (hinv : ∀ u : Bₘˣ, (u : Bₘ) = ψ r →
      ∃ x : S₂, ι₂ x = eDr.symm ((u⁻¹ : Bₘˣ) ^ p : Bₘ))
    (hsurj : ∀ (z : S₂) (x₀ : B) (n : ℕ), eDr (ι₂ z) * (ψ r) ^ n = ψ x₀ →
      ∃ y : S₁, ι₁ y = eU.symm (r ^ (p * n - n) * x₀))
    (hinj : Function.Injective (fun x : S₁ ↦ ψ (eU (ι₁ x)))) :
    @IsLocalization.Away S₁ _ r₁ S₂ _ instAlg := by
  let _ := instAlg; let _ := ψ.toAlgebra
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Bₘ) r
    obtain ⟨xinv, hxinv⟩ := hinv u (by simpa only [RingHom.algebraMap_toAlgebra] using hu)
    have hmul : @algebraMap _ _ _ _ instAlg r₁ * xinv = 1 := hι₂ <| by
      rw [map_mul, map_one, hφ, hxinv]
      apply eDr.injective
      rw [map_mul, map_one, hcomm, hr₁, map_pow, RingEquiv.apply_symm_apply, ← mul_pow]
      have h1 : ψ r * (u⁻¹ : Bₘˣ) = 1 := by
        change algebraMap B Bₘ r * (u⁻¹ : Bₘˣ) = 1; rw [← hu]; exact u.mul_inv
      rw [h1, one_pow]
    rw [map_pow]
    exact (isUnit_iff_exists_inv.mpr ⟨xinv, hmul⟩).pow k
  · intro z
    obtain ⟨⟨x₀, _, n, rfl⟩, hx₀⟩ := IsLocalization.surj (.powers r) (eDr (ι₂ z))
    have hx₀' : eDr (ι₂ z) * (ψ r) ^ n = ψ x₀ := by
      simpa only [RingHom.algebraMap_toAlgebra, map_pow] using hx₀
    obtain ⟨y, hy⟩ := hsurj z x₀ n hx₀'
    refine ⟨⟨y, ⟨r₁ ^ n, n, rfl⟩⟩, hι₂ <| ?_⟩
    dsimp only; rw [map_mul, map_pow, map_pow, hφ, hφ, hy]
    apply eDr.injective
    rw [map_mul, hcomm, map_pow, hcomm, hr₁, RingEquiv.apply_symm_apply, map_mul, map_pow,
      map_pow, ← hx₀', ← pow_mul, mul_comm (ψ r ^ (p * n - n)), mul_assoc, ← pow_add,
      add_comm n, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hp.out.pos)]
  · intro x y hxy
    refine ⟨1, ?_⟩
    rw [OneMemClass.coe_one, one_mul, one_mul]
    apply hinj; dsimp only
    rw [← hcomm, ← hcomm, ← hφ, ← hφ]
    exact congrArg (fun t ↦ eDr (ι₂ t)) hxy

private lemma isLocalization_away_zero_of_subsingleton {S₁ S₂ : Type*}
    [CommRing S₁] [CommRing S₂] (instAlg : Algebra S₁ S₂) [Subsingleton S₂] :
    @IsLocalization.Away S₁ _ 0 S₂ _ instAlg := by
  let _ := instAlg
  refine ⟨⟨fun _ ↦ isUnit_of_subsingleton _,
    fun _ ↦ ⟨⟨0, 1⟩, Subsingleton.elim _ _⟩,
    fun {_ _} _ ↦ ⟨⟨0, 1, pow_one _⟩, by simp⟩⟩⟩

/-- Over an integral scheme `X`, `annihilatedSubalgebraPresheaf p hX ℱ` is coequifibered over
the structure presheaf on affine opens. -/
instance isCoequifibered_annihilatedSubalgebraPresheaf [IsIntegral X] (p : ℕ) [hp : Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf) :
    (annihilatedSubalgebraPresheaf p hX ℱ).IsCoequifibered := by
  refine CommMon.SubalgebraPresheaf.IsCoequifibered.of_isLocalizationAway fun {U} hU r ↦ ?_
  by_cases hr : r = 0
  · rw [hr, map_zero]
    have hbot : X.basicOpen (0 : Γ(X, U)) = ⊥ := Scheme.basicOpen_zero X U
    have _ : Subsingleton ((annihilatedSubalgebraPresheaf p hX ℱ).sections
        (X.basicOpen (0 : Γ(X, U)))) :=
      subsingleton_annihilatedSections_of_not_nonempty p hX ℱ
        (U := X.basicOpen (0 : Γ(X, U))) fun h ↦ by rw [hbot] at h; exact h.some.2
    exact isLocalization_away_zero_of_subsingleton _
  · have hne : Nonempty (X.basicOpen r) :=
      ((Opens.ne_bot_iff_nonempty _).mp ((basicOpen_eq_bot_iff r).not.mpr hr)).to_subtype
    have _ : Nonempty U := ⟨⟨hne.some.1, X.basicOpen_le r hne.some.2⟩⟩
    let i : X.basicOpen r ⟶ U := homOfLE (X.basicOpen_le r)
    refine isLocalization_away_subalgebra_frobenius _ p r
      (algebraMap Γ(X, U) ((annihilatedSubalgebraPresheaf p hX ℱ).sections U) r)
      (frobeniusSectionsEquiv p hX U) (frobeniusSectionsEquiv p hX (X.basicOpen r))
      ((X.frobenius p hX).pushforwardStructureAlgebra.restrictSections i)
      (X.presheaf.map i.op).hom (hU.isLocalization_basicOpen r)
      ((annihilatedSubalgebraPresheaf p hX ℱ).sections U).val
      ((annihilatedSubalgebraPresheaf p hX ℱ).sections (X.basicOpen r)).val
      Subtype.val_injective (fun _ ↦ rfl) (frobeniusSectionsEquiv_restrictSections p hX i)
      (frobeniusSectionsEquiv_algebraMap p hX U r) ?_ ?_ ?_
    · intro u _
      refine ⟨⟨(frobeniusSectionsEquiv p hX (X.basicOpen r)).symm
          ((u⁻¹ : Γ(X, X.basicOpen r)ˣ) ^ p), fun V _ ν _ ↦ by
        rw [RingEquiv.apply_symm_apply, map_pow]
        exact evalOpen_pow_prime_eq_zero hX le_rfl ν _⟩, rfl⟩
    · intro z x₀ n hx₀
      let s := frobeniusSectionsEquiv p hX (X.basicOpen r) z.1
      have hnp : n ≤ p * n := Nat.le_mul_of_pos_left n hp.out.pos
      let xU : Γ(X, U) := r ^ (p * n - n) * x₀
      refine ⟨⟨(frobeniusSectionsEquiv p hX U).symm xU, fun V hVU ν hν ↦ ?_⟩, rfl⟩
      rw [RingEquiv.apply_symm_apply]
      by_cases hVne : Nonempty V
      · let W : X.Opens := V ⊓ X.basicOpen r
        have hWne : Nonempty W :=
          ⟨⟨genericPoint X, genericPoint_mem_of_nonempty hVne,
            genericPoint_mem_of_nonempty hne⟩⟩
        let _ := hWne
        let νW := Derivation.restrictLE (inf_le_left : W ≤ V) ν
        have hxU_Dr : X.presheaf.map i.op xU = s * (X.presheaf.map i.op r) ^ (p * n) := by
          change X.presheaf.map i.op (r ^ (p * n - n) * x₀) = _
          rw [map_mul, map_pow, ← hx₀, mul_comm ((X.presheaf.map i.op r) ^ (p * n - n)),
            mul_assoc, ← pow_add, add_comm n, Nat.sub_add_cancel hnp]; rfl
        have hxW : X.presheaf.map (homOfLE (inf_le_left : W ≤ V)).op
            (X.presheaf.map (homOfLE hVU).op xU) =
            X.presheaf.map (homOfLE (inf_le_right : W ≤ X.basicOpen r)).op
              (s * (X.presheaf.map i.op r) ^ (p * n)) := by
          rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp, ← op_comp,
            ← hxU_Dr, ← CommRingCat.comp_apply, ← X.presheaf.map_comp, ← op_comp]; rfl
        have hr0 : νW.evalOpen le_rfl
            ((X.presheaf.map (homOfLE (inf_le_right : W ≤ X.basicOpen r)).op
              (X.presheaf.map i.op r)) ^ (p * n)) = 0 := by
          rw [mul_comm, pow_mul]; exact evalOpen_pow_prime_eq_zero hX le_rfl νW _
        have hevW : νW.evalOpen le_rfl
            (X.presheaf.map (homOfLE (inf_le_right : W ≤ X.basicOpen r)).op
              (s * (X.presheaf.map i.op r) ^ (p * n))) = 0 := by
          rw [map_mul, map_pow, Derivation.evalOpen_mul,
            (mem_annihilatedSubalgebraPresheaf_iff.mp z.2) W inf_le_right νW
              (ℱ.restrictLE_mem inf_le_left hν), hr0, mul_zero, mul_zero, add_zero]
        rw [← hxW] at hevW
        have hres := ν.evalOpen_map (inf_le_left : W ≤ V) le_rfl
          (X.presheaf.map (homOfLE hVU).op xU)
        rw [← Derivation.evalOpen_restrictLE (inf_le_left : W ≤ V) le_rfl ν, hevW] at hres
        have hg := congrArg (X.germToFunctionField W) hres
        rw [map_zero, X.presheaf.germ_res_apply] at hg
        exact X.germToFunctionField_injective V (hg.trans (map_zero _).symm)
      · obtain rfl : V = ⊥ :=
          Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hVne ⟨⟨x, hx⟩⟩)
        exact X.IsSheaf.section_ext fun _ hx ↦ False.elim hx
    · intro x y hxy
      ext1; apply (frobeniusSectionsEquiv p hX U).injective; apply X.germToFunctionField_injective U
      have hg := congrArg (X.germToFunctionField (X.basicOpen r)) hxy
      rwa [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply] at hg

/-- The **quotient scheme** `X / ℱ` of `X` by a tangent subsheaf
`ℱ : (X ↘ S).TangentSubsheaf`, constructed as the relative spectrum `Spec_X(𝒜_ℱ)` of
`annihilatedSubalgebraPresheaf p hX ℱ`. -/
noncomputable def quotientScheme (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ℱ : (X ↘ S).TangentSubsheaf) [(annihilatedSubalgebraPresheaf p hX ℱ).IsCoequifibered] :
    Scheme.{u} :=
  (annihilatedSubalgebraPresheaf p hX ℱ).relativeSpec

/-- The **quotient morphism** `X ⟶ X / ℱ` associated to a tangent subsheaf `ℱ`. -/
noncomputable def quotientHom (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ℱ : (X ↘ S).TangentSubsheaf) [(annihilatedSubalgebraPresheaf p hX ℱ).IsCoequifibered] :
    X ⟶ quotientScheme p hX ℱ :=
  inv (X.frobenius p hX).relativeSpecFunctionsToScheme ≫
    (annihilatedSubalgebraPresheaf p hX ℱ).relativeSpecπ

/-- The **Frobenius factor morphism** `X / ℱ ⟶ X` (`relativeSpecToBase`), satisfying
`quotientHom p hX ℱ ≫ quotientFactor p hX ℱ = X.frobenius p hX`. -/
noncomputable def quotientFactor (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ℱ : (X ↘ S).TangentSubsheaf) [(annihilatedSubalgebraPresheaf p hX ℱ).IsCoequifibered] :
    quotientScheme p hX ℱ ⟶ X :=
  (annihilatedSubalgebraPresheaf p hX ℱ).relativeSpecToBase

/-- The quotient morphism factors the absolute Frobenius `X.frobenius p hX` through
`quotientFactor p hX ℱ`: `quotientHom p hX ℱ ≫ quotientFactor p hX ℱ = X.frobenius p hX`. -/
@[reassoc (attr := simp)]
theorem quotientHom_comp_quotientFactor (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ℱ : (X ↘ S).TangentSubsheaf) [(annihilatedSubalgebraPresheaf p hX ℱ).IsCoequifibered] :
    quotientHom p hX ℱ ≫ quotientFactor p hX ℱ = X.frobenius p hX := by
  dsimp only [quotientHom, quotientFactor, quotientScheme]
  rw [Category.assoc, CommMon.SubalgebraPresheaf.relativeSpecπ_relativeSpecToBase,
    IsIso.inv_comp_eq, Scheme.Hom.relativeSpecFunctionsToScheme_comp]

/-- `quotientFactor p hX ℱ` is an affine morphism. -/
instance isAffineHom_quotientFactor (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ℱ : (X ↘ S).TangentSubsheaf) [(annihilatedSubalgebraPresheaf p hX ℱ).IsCoequifibered] :
    IsAffineHom (quotientFactor p hX ℱ) :=
  CommMon.SubalgebraPresheaf.isAffineHom_relativeSpecToBase _

/-- Injectivity of the section-ring map
`(annihilatedSubalgebraPresheaf p hX ℱ).sections U → Γ(X, U)` induced by
`frobeniusSectionsEquiv p hX U`. -/
theorem annihilatedSubalgebraPresheaf_sections_injective (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf) (U : X.Opens) :
    Function.Injective (fun x : (annihilatedSubalgebraPresheaf p hX ℱ).sections U ↦
      frobeniusSectionsEquiv p hX U x.1) :=
  (frobeniusSectionsEquiv p hX U).injective.comp Subtype.val_injective

/-- The preimage of an affine open `U` of `X` under `quotientFactor p hX ℱ` is the range of the
chart `Spec ((annihilatedSubalgebraPresheaf p hX ℱ).sections U)`. -/
theorem quotientFactor_preimage (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ℱ : (X ↘ S).TangentSubsheaf) [(annihilatedSubalgebraPresheaf p hX ℱ).IsCoequifibered]
    (U : X.AffineZariskiSite) :
    quotientFactor p hX ℱ ⁻¹ᵁ U.toOpens =
      ((annihilatedSubalgebraPresheaf p hX ℱ).relativeSpecCover.f U).opensRange :=
  CommMon.SubalgebraPresheaf.relativeSpecToBase_preimage _ U

/-- The pullback along `quotientHom p hX ℱ` of `quotientFactor p hX ℱ ⁻¹ᵁ U` equals `U`. -/
@[simp, grind =]
theorem quotientHom_preimage_quotientFactor_preimage (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf)
    [(annihilatedSubalgebraPresheaf p hX ℱ).IsCoequifibered] (U : X.Opens) :
    quotientHom p hX ℱ ⁻¹ᵁ (quotientFactor p hX ℱ ⁻¹ᵁ U) = U := by
  rw [← Scheme.Hom.comp_preimage, quotientHom_comp_quotientFactor, Scheme.frobenius_preimage]

/-- Chart pullback square for `quotientFactor p hX ℱ` over an affine open `U` of `X`. -/
theorem isPullback_quotientFactor_cover (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ℱ : (X ↘ S).TangentSubsheaf) [(annihilatedSubalgebraPresheaf p hX ℱ).IsCoequifibered]
    (U : X.AffineZariskiSite) :
    IsPullback
      (Spec.map ((annihilatedSubalgebraPresheaf p hX ℱ).toSectionsPresheaf.app (op U.toOpens)) ≫
        U.2.isoSpec.inv)
      ((annihilatedSubalgebraPresheaf p hX ℱ).relativeSpecCover.f U)
      U.toOpens.ι (quotientFactor p hX ℱ) :=
  CommMon.SubalgebraPresheaf.isPullback_relativeSpecCover _ U

/-- Over a perfect base scheme `[IsPerfect S p]`, `quotientScheme p hX ℱ` inherits a canonical
`S`-scheme structure via `quotientFactor p hX ℱ ≫ (X ↘ S) ≫ inv (S.frobenius p _)`. -/
noncomputable instance instOverQuotientScheme (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    [IsPerfect S p] (ℱ : (X ↘ S).TangentSubsheaf)
    [(annihilatedSubalgebraPresheaf p hX ℱ).IsCoequifibered] :
    (quotientScheme p hX ℱ).Over S :=
  ⟨quotientFactor p hX ℱ ≫ (X ↘ S) ≫ inv (S.frobenius p IsPerfect.natCast_eq_zero)⟩

/-- Commutativity of the Frobenius-factorization square:
`quotientFactor p hX ℱ ≫ (X ↘ S) = (quotientScheme p hX ℱ ↘ S) ≫ S.frobenius p _`. -/
@[reassoc]
theorem quotientFactor_comp_over (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    [IsPerfect S p] (ℱ : (X ↘ S).TangentSubsheaf)
    [(annihilatedSubalgebraPresheaf p hX ℱ).IsCoequifibered] :
    quotientFactor p hX ℱ ≫ (X ↘ S) =
      (quotientScheme p hX ℱ ↘ S) ≫ S.frobenius p IsPerfect.natCast_eq_zero := by
  change quotientFactor p hX ℱ ≫ (X ↘ S) =
    (quotientFactor p hX ℱ ≫ (X ↘ S) ≫ inv (S.frobenius p IsPerfect.natCast_eq_zero)) ≫
      S.frobenius p IsPerfect.natCast_eq_zero
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Over a perfect base scheme `[IsPerfect S p]`, the quotient morphism `quotientHom p hX ℱ` is an
`S`-morphism. -/
instance isOver_quotientHom (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) [IsPerfect S p]
    (ℱ : (X ↘ S).TangentSubsheaf) [(annihilatedSubalgebraPresheaf p hX ℱ).IsCoequifibered] :
    (quotientHom p hX ℱ).IsOver S := by
  refine ⟨?_⟩
  change quotientHom p hX ℱ ≫
      (quotientFactor p hX ℱ ≫ (X ↘ S) ≫ inv (S.frobenius p IsPerfect.natCast_eq_zero)) =
    X ↘ S
  rw [← Category.assoc, quotientHom_comp_quotientFactor,
    Scheme.frobenius_naturality_assoc hX IsPerfect.natCast_eq_zero (X ↘ S),
    IsIso.hom_inv_id, Category.comp_id]

end QuotientConstruction

/-! ### 2. Geometric properties and chart/function-field bridges -/

section GeometricProperties

variable {X S : Scheme.{u}} [X.Over S]

private lemma frobeniusSections_pow_prime_mem {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
    (ℱ : (X ↘ S).TangentSubsheaf) (U : X.Opens)
    (x : Γ((X.frobenius p hX).pushforwardStructureAlgebra.X, U)) :
    x ^ p ∈ (annihilatedSubalgebraPresheaf p hX ℱ).sections U := by
  rw [mem_annihilatedSubalgebraPresheaf_iff]
  intro V _ ν _
  rw [map_pow, map_pow]
  exact evalOpen_pow_prime_eq_zero hX le_rfl ν _

/-- The quotient morphism `quotientHom p hX ℱ : X ⟶ quotientScheme p hX ℱ` is a universal
homeomorphism for every integral characteristic-`p` scheme `X`. -/
instance isUniversalHomeomorphism_quotientHom [IsIntegral X] (p : ℕ) [hp : Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf) :
    IsUniversalHomeomorphism (quotientHom p hX ℱ) := by
  let Sℱ := annihilatedSubalgebraPresheaf p hX ℱ
  have hpi : IsUniversalHomeomorphism Sℱ.relativeSpecπ := by
    rw [Sℱ.relativeSpecπ_iff @IsUniversalHomeomorphism]
    intro U
    let iU := algebraMap (Sℱ.sections U.toOpens)
      Γ((X.frobenius p hX).pushforwardStructureAlgebra.X, U.toOpens)
    have hint : Algebra.IsIntegral (Sℱ.sections U.toOpens)
        Γ((X.frobenius p hX).pushforwardStructureAlgebra.X, U.toOpens) :=
      ⟨fun x ↦ ⟨Polynomial.X ^ p -
          Polynomial.C ⟨x ^ p, frobeniusSections_pow_prime_mem ℱ U.toOpens x⟩,
        Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero, by simp⟩⟩
    have hsurj : Surjective (Spec.map (CommRingCat.ofHom iU)) :=
      ⟨(algebraMap_isIntegral_iff.mpr hint).comap_surjective Subtype.val_injective⟩
    have hinj : UniversallyInjective (Spec.map (CommRingCat.ofHom iU)) := by
      rw [UniversallyInjective.SpecMap_iff]
      intro K _ g₁ g₂ hcomp; ext x
      have hpK : (p : K) = 0 := by
        have hpA : (p : Γ((X.frobenius p hX).pushforwardStructureAlgebra.X, U.toOpens)) = 0 := by
          apply (frobeniusSectionsEquiv p hX U.toOpens).injective
          rw [map_natCast, map_zero, Scheme.natCast_app_eq_zero hX U.toOpens]
        rw [← map_natCast g₁ p, hpA, map_zero]
      have : CharP K p := by
        obtain ⟨c, hc⟩ := CharP.exists K
        exact ((hp.out.dvd_iff_eq (CharP.char_ne_one K c)).mp
          ((CharP.cast_eq_zero_iff K c p).mp hpK)).symm ▸ hc
      have : ExpChar K p := (expChar_prime_iff K hp.out).mpr inferInstance
      have hpow : g₁ (x ^ p) = g₂ (x ^ p) :=
        congrArg (fun φ : Sℱ.sections U.toOpens →+* K ↦
          φ ⟨x ^ p, frobeniusSections_pow_prime_mem ℱ U.toOpens x⟩) hcomp
      exact sub_eq_zero.mp (IsReduced.eq_zero _ ⟨p, by
        rw [sub_pow_expChar, ← map_pow, ← map_pow, hpow, sub_self]⟩)
    have hIH : IsIntegralHom (Spec.map (CommRingCat.ofHom iU)) :=
      IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr hint)
    exact (isUniversalHomeomorphism_iff_isIntegralHom_universallyInjective_surjective _).mpr
      ⟨hIH, hinj, hsurj⟩
  change IsUniversalHomeomorphism
    (inv (X.frobenius p hX).relativeSpecFunctionsToScheme ≫ Sℱ.relativeSpecπ)
  exact (isUniversalHomeomorphism_iff_isIntegralHom_universallyInjective_surjective _).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- The quotient morphism `quotientHom p hX ℱ` is surjective. -/
instance surjective_quotientHom [IsIntegral X] (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ℱ : (X ↘ S).TangentSubsheaf) : Surjective (quotientHom p hX ℱ) :=
  inferInstance

/-- The quotient morphism `quotientHom p hX ℱ` is dominant. -/
instance isDominant_quotientHom [IsIntegral X] (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ℱ : (X ↘ S).TangentSubsheaf) : IsDominant (quotientHom p hX ℱ) :=
  ⟨(quotientHom p hX ℱ).surjective.denseRange⟩

/-- For an integral scheme `X`, the quotient scheme `quotientScheme p hX ℱ` is integral. -/
instance isIntegral_quotientScheme [IsIntegral X] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf) :
    IsIntegral (quotientScheme p hX ℱ) := by
  let Sℱ := annihilatedSubalgebraPresheaf p hX ℱ
  let e : ↥X ≃ₜ ↥(quotientScheme p hX ℱ) :=
    (IsUniversalHomeomorphism.isHomeomorph (quotientHom p hX ℱ)).homeomorph
  have _ : IrreducibleSpace (quotientScheme p hX ℱ) :=
    @Function.Surjective.irreducibleSpace _ _ _ _ e e.continuous e.surjective inferInstance
  have _ : IsReduced (quotientScheme p hX ℱ) := by
    have : ∀ U : Sℱ.relativeSpecCover.I₀, IsReduced (Sℱ.relativeSpecCover.X U) :=
      fun U ↦ by
      let U' : X.AffineZariskiSite := U
      change IsReduced (Sℱ.relativeSpecCover.X U')
      rw [Sℱ.relativeSpecCover_X U']
      by_cases hUne : Nonempty U'.toOpens
      · have _ := hUne; have _ := isDomain_frobeniusSections p hX U'.toOpens
        have _ : IsDomain (Sℱ.sections U'.toOpens) := Subalgebra.isDomain _; infer_instance
      · have _ := subsingleton_annihilatedSections_of_not_nonempty p hX ℱ hUne; infer_instance
    exact IsReduced.of_openCover Sℱ.relativeSpec Sℱ.relativeSpecCover
  exact isIntegral_of_irreducibleSpace_of_isReduced (quotientScheme p hX ℱ)

private lemma isIntegral_lift_fractionRing {R A K : Type*} [CommRing R]
    [CommRing A] [IsDomain A] [Field K] (ι : A →+* R) (ψ : R →+* K)
    (hφ : Function.Injective (ψ.comp ι)) (z : FractionRing A) (hz : _root_.IsIntegral A z) :
    let _ : Algebra R K := ψ.toAlgebra
    _root_.IsIntegral R (IsFractionRing.lift hφ z) := by
  let _ : Algebra R K := ψ.toAlgebra
  let fK : FractionRing A →+* K := IsFractionRing.lift hφ
  obtain ⟨P, hP, hPz⟩ := hz
  refine ⟨P.map ι, hP.map ι, ?_⟩
  have hcomp : ψ.comp ι = fK.comp (algebraMap A (FractionRing A)) := by
    ext x; exact (IsFractionRing.lift_algebraMap hφ x).symm
  change (P.map ι).eval₂ ψ (fK z) = 0
  rw [Polynomial.eval₂_map, hcomp]
  have hev := congrArg fK hPz
  rwa [map_zero, Polynomial.hom_eval₂] at hev

private lemma isIntegrallyClosed_annihilatedSubalgebra_sections [IsIntegral X] [IsNormalScheme X]
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf)
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsIntegrallyClosed ((annihilatedSubalgebraPresheaf p hX ℱ).sections U) := by
  let Sℱ := annihilatedSubalgebraPresheaf p hX ℱ
  have _ : IsIntegrallyClosed Γ(X, U) := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hU
  have _ : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have _ := isDomain_frobeniusSections p hX U
  have _ : IsDomain (Sℱ.sections U) := Subalgebra.isDomain _
  let eU := frobeniusSectionsEquiv p hX U
  let ι : Sℱ.sections U →+* Γ(X, U) := eU.toRingHom.comp (Sℱ.sections U).subtype
  have hφ_inj : Function.Injective ((X.germToFunctionField U).hom.comp ι) :=
    (X.germToFunctionField_injective U).comp (eU.injective.comp Subtype.val_injective)
  let fK : FractionRing (Sℱ.sections U) →+* X.functionField := IsFractionRing.lift hφ_inj
  rw [isIntegrallyClosed_iff (FractionRing (Sℱ.sections U))]
  intro z hz
  let _ : Algebra Γ(X, U) X.functionField := (X.germToFunctionField U).hom.toAlgebra
  obtain ⟨α₀, hα₀⟩ := (isIntegrallyClosed_iff X.functionField).mp inferInstance
    (isIntegral_lift_fractionRing ι (X.germToFunctionField U).hom hφ_inj z hz)
  have hα₀' : X.germToFunctionField U α₀ = fK z := hα₀
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Sℱ.sections U) z
  have hbz : algebraMap (Sℱ.sections U) (FractionRing (Sℱ.sections U)) b * z =
      algebraMap (Sℱ.sections U) (FractionRing (Sℱ.sections U)) a := by
    rw [← hab, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]
  have hba : eU b.1 * α₀ = eU a.1 := by
    apply X.germToFunctionField_injective U
    have hfz := congrArg fK hbz
    rw [map_mul, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at hfz
    change X.germToFunctionField U (eU b.1) * fK z = _ at hfz
    rw [map_mul, hα₀']
    exact hfz
  have hmem : eU.symm α₀ ∈ Sℱ.sections U := by
    rw [mem_annihilatedSubalgebraPresheaf_iff]
    intro V hVU ν hν
    rw [RingEquiv.apply_symm_apply]
    by_cases hVne : Nonempty V
    · have _ : Nonempty V := hVne
      have hder := congrArg (ν.evalOpen le_rfl)
        (show X.presheaf.map (homOfLE hVU).op (eU b.1) * X.presheaf.map (homOfLE hVU).op α₀ =
          X.presheaf.map (homOfLE hVU).op (eU a.1) by rw [← map_mul, hba])
      rw [Derivation.evalOpen_mul,
        (mem_annihilatedSubalgebraPresheaf_iff.mp a.2) V hVU ν hν,
        (mem_annihilatedSubalgebraPresheaf_iff.mp b.2) V hVU ν hν, mul_zero, add_zero] at hder
      refine (mul_eq_zero.mp hder).resolve_left fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp hb ?_
      ext1; apply eU.injective; rw [ZeroMemClass.coe_zero, map_zero]
      apply X.germToFunctionField_injective U
      rw [← X.presheaf.germ_res_apply (homOfLE hVU) (genericPoint X)
        (genericPoint_mem_of_nonempty hVne) (eU b.1), h0, map_zero, map_zero]
    · obtain rfl : V = ⊥ :=
        Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hVne ⟨⟨x, hx⟩⟩)
      exact X.IsSheaf.section_ext fun _ hx ↦ False.elim hx
  refine ⟨⟨eU.symm α₀, hmem⟩, fK.injective ?_⟩
  rw [IsFractionRing.lift_algebraMap]
  change X.germToFunctionField U (eU (eU.symm α₀)) = fK z
  rw [RingEquiv.apply_symm_apply, hα₀']

/-- For a normal integral scheme `X`, the quotient scheme `quotientScheme p hX ℱ` is normal. -/
instance isNormalScheme_quotientScheme [IsIntegral X] [IsNormalScheme X] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf) :
    IsNormalScheme (quotientScheme p hX ℱ) := by
  let Sℱ := annihilatedSubalgebraPresheaf p hX ℱ
  change IsNormalScheme Sℱ.relativeSpec
  rw [TauCeti.AlgebraicGeometry.isNormalScheme_iff_openCover Sℱ.relativeSpecCover]
  intro U₀
  let U : X.AffineZariskiSite := U₀
  change IsNormalScheme (Sℱ.relativeSpecCover.X U)
  rw [Sℱ.relativeSpecCover_X U]
  by_cases hUne : Nonempty U.toOpens
  · have _ := hUne; have _ := isDomain_frobeniusSections p hX U.toOpens
    have _ : IsDomain (Sℱ.sections U.toOpens) := Subalgebra.isDomain _
    have _ := isIntegrallyClosed_annihilatedSubalgebra_sections p hX ℱ U.toOpens U.2
    exact TauCeti.AlgebraicGeometry.isNormalScheme_Spec (.of (Sℱ.sections U.toOpens))
  · have _ := subsingleton_annihilatedSections_of_not_nonempty p hX ℱ hUne
    rw [TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk]
    intro x
    exact False.elim (x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (Subsingleton.elim (0 : Sℱ.sections U.toOpens) 1 ▸ x.asIdeal.zero_mem) isUnit_one))

section OverField

variable {k : Type u} [Field k]

/-- Over a perfect field `k` of characteristic `p`, for an integral variety `X` over `k`,
`quotientFactor p hX ℱ : quotientScheme p hX ℱ ⟶ X` is a finite morphism. -/
instance isFinite_quotientFactor (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsVarietyOver k] [IsIntegral X]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ Spec (.of k)).TangentSubsheaf) :
    IsFinite (quotientFactor p hX ℱ) := by
  let A := (X.frobenius p hX).pushforwardStructureAlgebra
  let Sℱ := annihilatedSubalgebraPresheaf p hX ℱ
  have _ : ExpChar k p := (expChar_prime_iff k hp.out).mpr inferInstance
  have _ : IsFinite (X.frobenius p hX) := X.isFinite_frobenius (X ↘ Spec (.of k)) hX
  have hA_fin : IsFinite A.relativeSpecToBase := by
    rw [← Scheme.Hom.relativeSpecFunctionsToScheme_comp]; infer_instance
  observe hasFiniteAffineProperty : HasAffineProperty @IsFinite.{u}
    (fun X _ f _ ↦ IsAffine X ∧ RingHom.Finite (f.appTop).hom)
  have _ : IsZariskiLocalAtTarget @IsFinite.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ hasFiniteAffineProperty
  change IsFinite Sℱ.relativeSpecToBase
  rw [Sℱ.relativeSpecToBase_iff @IsFinite]
  intro U
  have hfinA : Module.Finite Γ(X, U.1) Γ(A.X, U.1) :=
    (CommMon.relativeSpec_finite_iff A).mp hA_fin U.1 U.2
  let _ : Algebra k Γ(X, U.1) :=
    ((X.baseRingToStructurePresheaf k).app (op U.1)).hom.toAlgebra
  have hft : Algebra.FiniteType k Γ(X, U.1) := by
    change ((X.baseRingToStructurePresheaf k).app (op U.1)).hom.FiniteType
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    exact (LocallyOfFiniteType.finiteType_appLE (X ↘ Spec (.of k)) (isAffineOpen_top _) U.2
      le_top).comp (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  have _ : IsNoetherianRing Γ(X, U.1) := Algebra.FiniteType.isNoetherianRing k Γ(X, U.1)
  have _ : _root_.IsNoetherian Γ(X, U.1) Γ(A.X, U.1) :=
    @isNoetherian_of_isNoetherianRing_of_finite Γ(X, U.1) Γ(A.X, U.1) _ _ _ _ hfinA
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
  exact Module.Finite.of_injective (Sℱ.sections U.1).toSubmodule.subtype Subtype.val_injective

/-- Over a perfect field `k` of characteristic `p`, the quotient `quotientScheme p hX ℱ` of an
integral `k`-variety `X` is a `k`-variety. -/
instance isVarietyOver_quotientScheme (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsVarietyOver k] [IsIntegral X]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ Spec (.of k)).TangentSubsheaf) :
    (quotientScheme p hX ℱ).IsVarietyOver k := by
  have _ : (Spec (.of k)).IsPerfect p := inferInstance
  have hover : quotientScheme p hX ℱ ↘ Spec (.of k) =
      quotientFactor p hX ℱ ≫ (X ↘ Spec (.of k)) ≫
        inv ((Spec (.of k)).frobenius p (IsPerfect.natCast_eq_zero (X := Spec (.of k)) (p := p))) :=
    rfl
  have _ : LocallyOfFiniteType (quotientScheme p hX ℱ ↘ Spec (.of k)) := by
    rw [hover]; infer_instance
  have _ : QuasiCompact (quotientScheme p hX ℱ ↘ Spec (.of k)) := by
    rw [hover]
    have _ : QuasiCompact (quotientFactor p hX ℱ ≫ (X ↘ Spec (.of k))) :=
      MorphismProperty.comp_mem @QuasiCompact _ _ inferInstance inferInstance
    exact MorphismProperty.comp_mem @QuasiCompact _ _ inferInstance inferInstance
  have _ : IsSeparated (quotientScheme p hX ℱ ↘ Spec (.of k)) := by rw [hover]; infer_instance
  exact ⟨isIntegral_quotientScheme p hX ℱ⟩

/-- Over a perfect field `k` of characteristic `p`, `quotientHom p hX ℱ` is a Frobenius cover. -/
instance isFrobCover_quotientHom (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsVarietyOver k] [IsIntegral X]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ Spec (.of k)).TangentSubsheaf) :
    IsFrobCover (quotientHom p hX ℱ) := by
  have _ : ExpChar k p := (expChar_prime_iff k hp.out).mpr inferInstance
  have _ : IsFrobCover (quotientHom p hX ℱ ≫ quotientFactor p hX ℱ) := by
    rw [quotientHom_comp_quotientFactor]
    exact X.isFrobCover_frobenius (X ↘ Spec (.of k)) hX
  exact IsFrobCover.of_comp_of_isSeparated_of_surjective
    (quotientHom p hX ℱ) (quotientFactor p hX ℱ)

/-- Over a perfect field `k` of characteristic `p`, `quotientHom p hX ℱ` is purely inseparable of
height one. -/
theorem isHeightOnePurelyInseparable_quotientHom (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsVarietyOver k] [IsIntegral X]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ Spec (.of k)).TangentSubsheaf) :
    (quotientHom p hX ℱ).IsHeightOnePurelyInseparable p hX :=
  ⟨.of_isFrobCover _, quotientFactor p hX ℱ, quotientHom_comp_quotientFactor p hX ℱ⟩

end OverField

end GeometricProperties

section ChartAndFunctionField

variable {X S : Scheme.{u}} [X.Over S]

/-- On the function field of an integral characteristic-`p` scheme `X`, the absolute Frobenius
induces the `p`-th power map `z ↦ z ^ p`. -/
lemma frobenius_functionFieldMap_apply (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    [IsIntegral X] (z : X.functionField) :
    (X.frobenius p hX).functionFieldMap z = z ^ p := by
  obtain ⟨U, hηU, a, rfl⟩ := X.presheaf.exists_germ_eq z
  have _ : Nonempty U := ⟨⟨genericPoint X, hηU⟩⟩
  have hpull := ConcreteCategory.congr_hom
    ((X.frobenius p hX).germToFunctionField_functionFieldMap U) a
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hpull
  change (X.frobenius p hX).functionFieldMap (X.germToFunctionField U a) =
    (X.germToFunctionField U a) ^ p
  rw [hpull, Scheme.Hom.app_eq_appLE, Scheme.frobenius_appLE_apply, map_pow]
  congr 1
  exact X.presheaf.germ_res_apply (homOfLE (Scheme.frobenius_preimage hX U).le)
    (genericPoint X) _ a

/-- Canonical isomorphism identifying `Spec Γ((X.frobenius p hX).pushforwardStructureAlgebra.X, U)`
with the affine open `U` of `X`. -/
noncomputable def frobeniusChartIso (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (U : X.AffineZariskiSite) :
    Spec (CommRingCat.of Γ((X.frobenius p hX).pushforwardStructureAlgebra.X, U.toOpens)) ≅
      (U.toOpens : Scheme) :=
  Scheme.Spec.mapIso (frobeniusSectionsEquiv p hX U.toOpens).symm.toCommRingCatIso.op ≪≫
    U.2.isoSpec.symm

/-- Definitional formula for `(frobeniusChartIso p hX U).hom`. -/
@[simp]
theorem frobeniusChartIso_hom (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (U : X.AffineZariskiSite) :
    (frobeniusChartIso p hX U).hom =
      Spec.map (frobeniusSectionsEquiv p hX U.toOpens).symm.toCommRingCatIso.hom ≫
        U.2.isoSpec.inv := rfl

/-- Compatibility of `frobeniusChartIso p hX U` with the open immersion `U.ι` and the canonical
chart inclusion for `(X.frobenius p hX).pushforwardStructureAlgebra`. -/
lemma frobeniusChartIso_hom_ι (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (U : X.AffineZariskiSite) :
    (frobeniusChartIso p hX U).hom ≫ U.toOpens.ι =
      (X.frobenius p hX).pushforwardStructureAlgebra.relativeSpecCover.f U ≫
        (X.frobenius p hX).relativeSpecFunctionsToScheme := by
  rw [(X.frobenius p hX).relativeSpecCover_f_relativeSpecFunctionsToScheme U]
  have hr₂ : (X.frobenius p hX).pushforwardStructureAlgebraPresheafIso.inv.app (op U.toOpens) =
      CommRingCat.ofHom
        ((X.frobenius p hX).pushforwardStructureAlgebraSectionsRingEquiv
          U.toOpens).symm.toRingHom :=
    (X.frobenius p hX).pushforwardStructureAlgebraPresheafIso_inv_app (op U.toOpens)
  have hring : (frobeniusSectionsEquiv p hX U.toOpens).symm.toCommRingCatIso.hom =
      X.presheaf.map (eqToIso (Scheme.frobenius_preimage hX U.toOpens)).hom.op ≫
        CommRingCat.ofHom
          ((X.frobenius p hX).pushforwardStructureAlgebraSectionsRingEquiv
            U.toOpens).symm.toRingHom := by
    apply ConcreteCategory.hom_ext; intro x; rfl
  rw [frobeniusChartIso_hom, Category.assoc, U.2.isoSpec_inv_ι, hring, Spec.map_comp_assoc,
    U.2.map_fromSpec (U.2.preimage (X.frobenius p hX))
      (eqToIso (Scheme.frobenius_preimage hX U.toOpens)).hom.op, ← hr₂]
  rfl

/-- Compatibility of `frobeniusChartIso p hX U` with `U.ι ≫ quotientHom p hX ℱ` on affine
charts. -/
lemma quotientHom_chart_comp [IsIntegral X] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf) (U : X.AffineZariskiSite) :
    (frobeniusChartIso p hX U).hom ≫ U.toOpens.ι ≫ quotientHom p hX ℱ =
      Spec.map ((annihilatedSubalgebraPresheaf p hX ℱ).sectionsPresheafι.app (op U.toOpens)) ≫
        (annihilatedSubalgebraPresheaf p hX ℱ).relativeSpecCover.f U := by
  let Sℱ := annihilatedSubalgebraPresheaf p hX ℱ
  let ιA := (X.frobenius p hX).pushforwardStructureAlgebra.relativeSpecCover.f U
  let φ := (X.frobenius p hX).relativeSpecFunctionsToScheme
  change (frobeniusChartIso p hX U).hom ≫ U.toOpens.ι ≫ (inv φ ≫ Sℱ.relativeSpecπ) = _
  rw [← Category.assoc, frobeniusChartIso_hom_ι]
  have hinv : (ιA ≫ φ) ≫ inv φ ≫ Sℱ.relativeSpecπ = ιA ≫ Sℱ.relativeSpecπ := by
    rw [Category.assoc, ← Category.assoc φ (inv φ) _, IsIso.hom_inv_id, Category.id_comp]
  exact hinv.trans (Sℱ.relativeSpecCover_f_relativeSpecπ U)

/-- Canonical inclusion of an integral ring `R` into the function field of `Spec (.of R)`. -/
noncomputable def specToFF (R : Type u) [CommRing R] [IsDomain R] :
    R →+* (Spec (.of R)).functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).germToFunctionField ⊤).hom

/-- `Spec (.of R).functionField` is the fraction field of `R` along `specToFF R`. -/
lemma isFractionRing_specToFF (R : Type u) [CommRing R] [IsDomain R] :
    let _ : Algebra R (Spec (.of R)).functionField := (specToFF R).toAlgebra
    IsFractionRing R (Spec (.of R)).functionField := by
  let _ : Algebra R (Spec (.of R)).functionField := (specToFF R).toAlgebra
  have _ : IsFractionRing Γ(Spec (.of R), ⊤) (Spec (.of R)).functionField :=
    functionField_isFractionRing_of_isAffineOpen (Spec (.of R)) ⊤ (isAffineOpen_top _)
  let e : R ≃+* Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  have hinj : Function.Injective (specToFF R) :=
    ((Spec (.of R)).germToFunctionField_injective ⊤).comp e.injective
  refine ⟨⟨fun ⟨_, hr⟩ ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
    mem_nonZeroDivisors_iff_ne_zero.mp hr (hinj (h0.trans (map_zero _).symm)),
    fun z ↦ ?_, fun hxy ↦ ⟨1, by
      rw [RingHom.algebraMap_toAlgebra] at hxy; simp [hinj hxy]⟩⟩⟩
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Γ(Spec (.of R), ⊤)) z
  refine ⟨⟨e.symm a, ⟨e.symm b, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
    mem_nonZeroDivisors_iff_ne_zero.mp hb
      (e.symm.injective (h0.trans (map_zero _).symm))⟩⟩, ?_⟩
  have hmul : z * algebraMap Γ(Spec (.of R), ⊤) (Spec (.of R)).functionField b =
      algebraMap Γ(Spec (.of R), ⊤) (Spec (.of R)).functionField a := by
    rw [← hab, div_mul_cancel₀]
    exact fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp hb
      ((Spec (.of R)).germToFunctionField_injective ⊤ (h0.trans (map_zero _).symm))
  change z * (Spec (.of R)).germToFunctionField ⊤ (e (e.symm b)) =
    (Spec (.of R)).germToFunctionField ⊤ (e (e.symm a))
  rw [e.apply_symm_apply, e.apply_symm_apply]
  exact hmul

/-- `Spec.map (CommRingCat.ofHom ι)` is dominant for any injective ring homomorphism `ι`. -/
lemma isDominant_specMap_of_injective {R A : Type u} [CommRing R]
    [CommRing A] (ι : R →+* A) (hι : Function.Injective ι) :
    IsDominant (Spec.map (CommRingCat.ofHom ι)) := by
  rw [isDominant_iff, DenseRange]
  exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical ι).mpr
    (by rw [(RingHom.injective_iff_ker_eq_bot ι).mp hι]; exact bot_le)

/-- Compatibility of `functionFieldMap (Spec.map (CommRingCat.ofHom ι))` with `specToFF`. -/
lemma specMap_functionFieldMap_specToFF {R A : Type u} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] (ι : R →+* A) (hι : Function.Injective ι) (r : R) :
    have _ := isDominant_specMap_of_injective ι hι
    (Spec.map (CommRingCat.ofHom ι)).functionFieldMap (specToFF R r) = specToFF A (ι r) := by
  have _ := isDominant_specMap_of_injective ι hι
  have hpull := ConcreteCategory.congr_hom
    ((Spec.map (CommRingCat.ofHom ι)).germToFunctionField_functionFieldMap ⊤)
    ((Scheme.ΓSpecIso (.of R)).inv r)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hpull
  change (Spec.map (CommRingCat.ofHom ι)).functionFieldMap
      ((Spec (.of R)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv r)) =
    specToFF A (ι r)
  have hres : (Spec (.of A)).germToFunctionField (Spec.map (CommRingCat.ofHom ι) ⁻¹ᵁ ⊤)
      ((Spec.map (CommRingCat.ofHom ι)).app ⊤ ((Scheme.ΓSpecIso (.of R)).inv r)) =
      (Spec (.of A)).germToFunctionField ⊤
        ((Spec.map (CommRingCat.ofHom ι)).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) :=
    ConcreteCategory.congr_hom ((Spec (.of A)).presheaf.germ_res (homOfLE le_top)
      (genericPoint (Spec (.of A))) trivial) _
  rw [hpull, hres]
  have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ι)) r
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat
  change (Spec (.of A)).germToFunctionField ⊤
      ((Spec.map (CommRingCat.ofHom ι)).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) = _
  rw [← hnat]; rfl

/-- Action of `(frobeniusChartIso p hX U).hom ≫ U.toOpens.ι` on function fields. -/
lemma frobeniusChartIso_comp_ι_functionFieldMap [IsIntegral X]
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (U : X.AffineZariskiSite)
    [Nonempty U.toOpens] (s : Γ(X, U.toOpens)) :
    let A := (X.frobenius p hX).pushforwardStructureAlgebra
    have _ := isDomain_frobeniusSections p hX U.toOpens
    have _ : IsDominant ((frobeniusChartIso p hX U).hom ≫ U.toOpens.ι) :=
      (IsDominant.comp_iff (f := (frobeniusChartIso p hX U).hom) (g := U.toOpens.ι)).mpr
        inferInstance
    ((frobeniusChartIso p hX U).hom ≫ U.toOpens.ι).functionFieldMap
        (X.germToFunctionField U.toOpens s) =
      specToFF Γ(A.X, U.toOpens) ((frobeniusSectionsEquiv p hX U.toOpens).symm s) := by
  intro A _ _
  have _ : IsDominant U.2.fromSpec := by
    rw [← U.2.isoSpec_inv_ι]
    exact (IsDominant.comp_iff (f := U.2.isoSpec.inv) (g := U.toOpens.ι)).mpr inferInstance
  have heq : (frobeniusChartIso p hX U).hom ≫ U.toOpens.ι =
      Spec.map (frobeniusSectionsEquiv p hX U.toOpens).symm.toCommRingCatIso.hom ≫
        U.2.fromSpec := by
    rw [frobeniusChartIso_hom, Category.assoc, U.2.isoSpec_inv_ι]
  have _ := isDominant_specMap_of_injective
    (frobeniusSectionsEquiv p hX U.toOpens).symm.toRingHom
    (frobeniusSectionsEquiv p hX U.toOpens).symm.injective
  rw [Scheme.Hom.functionFieldMap_congr heq, Scheme.Hom.functionFieldMap_comp,
    CommRingCat.comp_apply]
  have hfrom : U.2.fromSpec.functionFieldMap (X.germToFunctionField U.toOpens s) =
      specToFF Γ(X, U.toOpens) s := by
    have hpull := ConcreteCategory.congr_hom
      (U.2.fromSpec.germToFunctionField_functionFieldMap U.toOpens) s
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hpull
    change U.2.fromSpec.functionFieldMap (X.germToFunctionField U.toOpens s) = _
    rw [hpull, U.2.fromSpec_app_self, CommRingCat.comp_apply]
    exact (Spec (.of Γ(X, U.toOpens))).presheaf.germ_res_apply
      (eqToHom U.2.fromSpec_preimage_self) (genericPoint _) _ _
  rw [hfrom]
  exact specMap_functionFieldMap_specToFF
    (frobeniusSectionsEquiv p hX U.toOpens).symm.toRingHom
    (frobeniusSectionsEquiv p hX U.toOpens).symm.injective s

/-- Canonical affine open chart
`Spec ((annihilatedSubalgebraPresheaf p hX ℱ).sections U) ⟶ X / ℱ` from
`relativeSpecCover`. -/
noncomputable def quotientCoverChart [IsIntegral X]
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf)
    (U : X.AffineZariskiSite) :
    Spec (.of ((annihilatedSubalgebraPresheaf p hX ℱ).sections U.toOpens)) ⟶
      quotientScheme p hX ℱ :=
  (annihilatedSubalgebraPresheaf p hX ℱ).relativeSpecCover.f U

/-- Every chart `quotientCoverChart p hX ℱ U` is an open immersion. -/
instance isOpenImmersion_quotientCoverChart [IsIntegral X]
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf)
    (U : X.AffineZariskiSite) : IsOpenImmersion (quotientCoverChart p hX ℱ U) :=
  CommMon.SubalgebraPresheaf.isOpenImmersion_relativeSpecCover_f _ U

/-- Evaluating `(quotientHom p hX ℱ).functionFieldMap` on a fraction expressed on an affine chart
`quotientCoverChart p hX ℱ U`. -/
lemma quotientHom_functionFieldMap_of_cov [IsIntegral X] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ S).TangentSubsheaf) (U : X.AffineZariskiSite)
    [Nonempty U.toOpens] (z : (quotientScheme p hX ℱ).functionField)
    (a b : (annihilatedSubalgebraPresheaf p hX ℱ).sections U.toOpens)
    (hcov :
      let Sℱ := annihilatedSubalgebraPresheaf p hX ℱ
      have _ := isDomain_frobeniusSections p hX U.toOpens
      have _ : IsDomain (Sℱ.sections U.toOpens) := Subalgebra.isDomain _
      have _ : IsOpenImmersion (quotientCoverChart p hX ℱ U) :=
        isOpenImmersion_quotientCoverChart p hX ℱ U
      have _ : IsDominant (quotientCoverChart p hX ℱ U) := inferInstance
      (quotientCoverChart p hX ℱ U).functionFieldMap z =
        specToFF (Sℱ.sections U.toOpens) a / specToFF (Sℱ.sections U.toOpens) b) :
    (quotientHom p hX ℱ).functionFieldMap z =
      X.germToFunctionField U.toOpens (frobeniusSectionsEquiv p hX U.toOpens a.1) /
        X.germToFunctionField U.toOpens (frobeniusSectionsEquiv p hX U.toOpens b.1) := by
  let Sℱ := annihilatedSubalgebraPresheaf p hX ℱ
  let eU := frobeniusSectionsEquiv p hX U.toOpens
  let A := (X.frobenius p hX).pushforwardStructureAlgebra
  have _ := isDomain_frobeniusSections p hX U.toOpens
  have _ : IsDomain (Sℱ.sections U.toOpens) := Subalgebra.isDomain _
  let cov := quotientCoverChart p hX ℱ U
  have _ : IsOpenImmersion cov := isOpenImmersion_quotientCoverChart p hX ℱ U
  have _ : IsDominant cov := inferInstance
  have _ : IsDominant ((frobeniusChartIso p hX U).hom ≫ U.toOpens.ι) :=
    (IsDominant.comp_iff (f := (frobeniusChartIso p hX U).hom) (g := U.toOpens.ι)).mpr
      inferInstance
  have _ : IsDominant (U.toOpens.ι ≫ quotientHom p hX ℱ) :=
    (IsDominant.comp_iff (f := U.toOpens.ι) (g := quotientHom p hX ℱ)).mpr inferInstance
  have _ : IsDominant ((frobeniusChartIso p hX U).hom ≫ U.toOpens.ι ≫ quotientHom p hX ℱ) :=
    (IsDominant.comp_iff (f := (frobeniusChartIso p hX U).hom)
      (g := U.toOpens.ι ≫ quotientHom p hX ℱ)).mpr inferInstance
  have hchart : (frobeniusChartIso p hX U).hom ≫ U.toOpens.ι ≫ quotientHom p hX ℱ =
      Spec.map (CommRingCat.ofHom (Sℱ.sections U.toOpens).val.toRingHom) ≫ cov := by
    have h1 := quotientHom_chart_comp p hX ℱ U; rwa [Sℱ.sectionsPresheafι_app] at h1
  have _ := isDominant_specMap_of_injective _
    (show Function.Injective (Sℱ.sections U.toOpens).val.toRingHom from Subtype.val_injective)
  have _ : IsDominant
      (Spec.map (CommRingCat.ofHom (Sℱ.sections U.toOpens).val.toRingHom) ≫ cov) :=
    (IsDominant.comp_iff
      (f := Spec.map (CommRingCat.ofHom (Sℱ.sections U.toOpens).val.toRingHom)) (g := cov)).mpr
      inferInstance
  have hff_eq := ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_congr hchart) z
  have hlhs : ((frobeniusChartIso p hX U).hom ≫ U.toOpens.ι ≫
        quotientHom p hX ℱ).functionFieldMap z =
      ((frobeniusChartIso p hX U).hom ≫ U.toOpens.ι).functionFieldMap
        ((quotientHom p hX ℱ).functionFieldMap z) := by
    rw [Scheme.Hom.functionFieldMap_congr (Category.assoc _ _ _).symm,
      Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply]
  have hrhs : (Spec.map (CommRingCat.ofHom
        (Sℱ.sections U.toOpens).val.toRingHom) ≫ cov).functionFieldMap z =
      specToFF Γ(A.X, U.toOpens) a.1 / specToFF Γ(A.X, U.toOpens) b.1 := by
    rw [Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply]
    change (Spec.map (CommRingCat.ofHom (Sℱ.sections U.toOpens).val.toRingHom)).functionFieldMap
        (cov.functionFieldMap z) = _
    rw [hcov, map_div₀,
      specMap_functionFieldMap_specToFF _ Subtype.val_injective,
      specMap_functionFieldMap_specToFF _ Subtype.val_injective]; rfl
  have heab : ((frobeniusChartIso p hX U).hom ≫ U.toOpens.ι).functionFieldMap
        (X.germToFunctionField U.toOpens (eU a.1) / X.germToFunctionField U.toOpens (eU b.1)) =
      specToFF Γ(A.X, U.toOpens) a.1 / specToFF Γ(A.X, U.toOpens) b.1 := by
    rw [map_div₀, frobeniusChartIso_comp_ι_functionFieldMap,
      frobeniusChartIso_comp_ι_functionFieldMap, RingEquiv.symm_apply_apply,
      RingEquiv.symm_apply_apply]
  exact ((frobeniusChartIso p hX U).hom ≫ U.toOpens.ι).functionFieldMap.hom.injective
    (hlhs.symm.trans (hff_eq.trans (hrhs.trans heab.symm)))

end ChartAndFunctionField

end Hom.TangentSubsheaf

end AlgebraicGeometry.Scheme
