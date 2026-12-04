module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.K3Codifferent
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import PaperLib.AlgebraicGeometry.Modules.Nakayama.Fiber
public import PaperLib.AlgebraicGeometry.Modules.Nakayama.LocallyFree
public import PaperLib.AlgebraicGeometry.Modules.Nakayama.Vanishing
public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Relative Dualizing Invertible Sheaf and Trace Morphism for Finite Morphisms of Regular Surfaces

For a finite surjective `Spec K`-morphism `π : S ⟶ Y` between regular integral locally Noetherian
`K`-schemes with `CharZero K` and `dim Y ≤ 2`, this module constructs the relative dualizing
`𝒪_S`-module `ω_{S/Y}` (`relDualSheaf π`) as a submodule of the rational function sheaf
`Scheme.rationalFunctions S` via the trace codifferent `codiff(B, R)` of `K(S) / K(Y)` from
`K3Codifferent`, proves that `ω_{S/Y}` is an invertible sheaf on `S`, and constructs the canonical
trace morphism `relDualTrace π : π_* ω_{S/Y} ⟶ 𝒪_Y`.

## Main declarations

- `AlgebraicGeometry.K3Projective.relDualSheaf`: the relative dualizing sheaf `ω_{S/Y}` on `S`.
- `AlgebraicGeometry.K3Projective.relDualSectionsPreimageEquiv`: over an affine open `U ⊆ Y`,
  `Γ(ω_{S/Y}, π⁻¹ U) ≃ₗ[Γ(S, π⁻¹ U)] relDualCodiff π U`.
- `AlgebraicGeometry.K3Projective.isInvertible_relDualSheaf` and
  `AlgebraicGeometry.K3Projective.relDualInvertible`: `ω_{S/Y}` is an invertible sheaf on `S`.
- `AlgebraicGeometry.K3Projective.relDualTrace`: the canonical trace morphism
  `π_* ω_{S/Y} ⟶ 𝒪_Y` compatible with `Algebra.trace K(Y) K(S)`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.K3Projective

noncomputable section

section RelativeDualizingHelpers

private lemma algebraMap_functionField_eq (X : Scheme.{u}) [IrreducibleSpace X]
    (U : X.Opens) [Nonempty U] (a : Γ(X, U)) :
    algebraMap Γ(X, U) X.functionField a = X.germToFunctionField U a := by
  obtain ⟨x, hx⟩ := ‹Nonempty U›
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have _ := AlgebraicGeometry.functionField_isScalarTower X U ⟨x, hx⟩
  rw [IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk x) X.functionField]
  exact Scheme.algebraMap_germ_eq_germToFunctionField X hx a

private lemma isLocalization_of_opens_eq {X : Scheme.{u}} {U W₁ W₂ : X.Opens}
    (h₁ : W₁ ≤ U) (h₂ : W₂ ≤ U) (heq : W₁ = W₂) (M : Submonoid Γ(X, U))
    [h : @IsLocalization _ _ M _ _ ((X.presheaf.map (homOfLE h₁).op).hom.toAlgebra)] :
    @IsLocalization _ _ M _ _ ((X.presheaf.map (homOfLE h₂).op).hom.toAlgebra) := by
  subst heq
  exact h

/-- Field algebra `K(Y) → K(S)` induced by a dominant morphism `π : S ⟶ Y`. -/
@[instance_reducible]
def functionFieldAlgebra {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y]
    (π : S ⟶ Y) [IsDominant π] : Algebra Y.functionField S.functionField :=
  π.functionFieldMap.hom.toAlgebra

/-- The field trace `K(S) → K(Y)` associated to a dominant morphism `π : S ⟶ Y`. -/
def relDualTraceFun {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y]
    (π : S ⟶ Y) [IsDominant π] (f : S.functionField) : Y.functionField :=
  let _ : Algebra Y.functionField S.functionField := functionFieldAlgebra π
  Algebra.trace Y.functionField S.functionField f

@[simp]
lemma relDualTraceFun_zero {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y]
    (π : S ⟶ Y) [IsDominant π] : relDualTraceFun π 0 = 0 := by
  let _ : Algebra Y.functionField S.functionField := functionFieldAlgebra π
  exact map_zero (Algebra.trace Y.functionField S.functionField)

@[simp]
lemma relDualTraceFun_add {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y]
    (π : S ⟶ Y) [IsDominant π] (f g : S.functionField) :
    relDualTraceFun π (f + g) = relDualTraceFun π f + relDualTraceFun π g := by
  let _ : Algebra Y.functionField S.functionField := functionFieldAlgebra π
  exact map_add (Algebra.trace Y.functionField S.functionField) f g

lemma relDualTraceFun_mul_map {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y]
    (π : S ⟶ Y) [IsDominant π] (a : Y.functionField) (f : S.functionField) :
    relDualTraceFun π (π.functionFieldMap a * f) = a * relDualTraceFun π f := by
  let _ : Algebra Y.functionField S.functionField := functionFieldAlgebra π
  change Algebra.trace Y.functionField S.functionField (a • f) =
    a * Algebra.trace Y.functionField S.functionField f
  rw [map_smul, smul_eq_mul]

/-- `CharZero Y.functionField` from `CharZero K` and `Y` over `Spec K`. -/
theorem charZero_functionField_of_over {Y : Scheme.{u}} [IsIntegral Y]
    {K : Type u} [Field K] [CharZero K] [Y.Over (Spec (.of K))] :
    CharZero Y.functionField := by
  let φ : K →+* Y.functionField :=
    (Y.germToFunctionField ⊤).hom.comp
      ((Y ↘ Spec (.of K)).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)
  refine charZero_of_inj_zero fun n hn ↦ ?_
  have h0 : φ (n : K) = 0 := by
    rw [map_natCast]
    exact hn
  exact Nat.cast_eq_zero.mp ((map_eq_zero_iff φ φ.injective).mp h0)

/-- The preimage of a nonempty open under a surjective morphism is nonempty. -/
lemma nonempty_preimage_of_surjective {S Y : Scheme.{u}} (π : S ⟶ Y) [Surjective π]
    {U : Y.Opens} [Nonempty U] : Nonempty (π ⁻¹ᵁ U : S.Opens) := by
  obtain ⟨y, hy⟩ := ‹Nonempty U›
  obtain ⟨x, rfl⟩ := ‹Surjective π›.surj y
  exact ⟨⟨x, hy⟩⟩

/-- The codifferent submodule `codiff(Γ(S, π⁻¹ U), Γ(Y, U)) ⊆ K(S)` for a nonempty open `U ⊆ Y`. -/
def relDualCodiff {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y]
    (π : S ⟶ Y) [Surjective π] (U : Y.Opens) [Nonempty U] :
    Submodule Γ(S, π ⁻¹ᵁ U) S.functionField :=
  let _ : Algebra Y.functionField S.functionField := functionFieldAlgebra π
  have _ : Nonempty (π ⁻¹ᵁ U : S.Opens) := nonempty_preimage_of_surjective π
  codiffSubmodule Γ(Y, U) Γ(S, π ⁻¹ᵁ U) Y.functionField S.functionField

lemma mem_relDualCodiff_iff {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y]
    (π : S ⟶ Y) [Surjective π] (U : Y.Opens) [Nonempty U] (h : S.functionField) :
    h ∈ relDualCodiff π U ↔
      ∀ b : Γ(S, π ⁻¹ᵁ U),
        relDualTraceFun π (@Scheme.germToFunctionField S _ (π ⁻¹ᵁ U)
            (nonempty_preimage_of_surjective π) b * h) ∈
          (Y.germToFunctionField U).hom.range := by
  let _ : Algebra Y.functionField S.functionField := functionFieldAlgebra π
  have _ : Nonempty (π ⁻¹ᵁ U : S.Opens) := nonempty_preimage_of_surjective π
  constructor
  · intro hh b
    obtain ⟨r, hr⟩ := hh b
    refine ⟨r, ?_⟩
    rw [← algebraMap_functionField_eq Y U r, hr, algebraMap_functionField_eq S (π ⁻¹ᵁ U) b]
    rfl
  · intro hh b
    obtain ⟨r, hr⟩ := hh b
    refine ⟨r, ?_⟩
    rw [algebraMap_functionField_eq Y U r, hr, algebraMap_functionField_eq S (π ⁻¹ᵁ U) b]
    rfl

end RelativeDualizingHelpers

section RelativeDualizingSheaf

variable {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y]
variable (π : S ⟶ Y) [Surjective π]

/-- Local membership predicate for the relative dualizing sheaf `ω_{S/Y}` at `x : S`: there is an
affine open `U ∋ π x` such that `f ∈ K(S)` multiplies by a regular element of `Γ(S, π⁻¹ U)`
invertible at `x` into `codiff(Γ(S, π⁻¹ U), Γ(Y, U))`. -/
def IsMemRelDualAt (x : S) (f : S.functionField) : Prop :=
  ∃ (U : Y.Opens) (_ : IsAffineOpen U) (hx : π x ∈ U)
    (h : S.functionField) (s : Γ(S, π ⁻¹ᵁ U)),
    (∀ b : Γ(S, π ⁻¹ᵁ U),
      relDualTraceFun π (@Scheme.germToFunctionField S _ (π ⁻¹ᵁ U) ⟨⟨x, hx⟩⟩ b * h) ∈
        (@Scheme.germToFunctionField Y _ U ⟨⟨π x, hx⟩⟩).hom.range) ∧
    IsUnit (S.presheaf.germ (π ⁻¹ᵁ U) x hx s) ∧
    @Scheme.germToFunctionField S _ (π ⁻¹ᵁ U) ⟨⟨x, hx⟩⟩ s * f = h

/-- Over any affine open `U ⊆ Y` containing `π x`, `IsMemRelDualAt π x f` is equivalent to `f`
lying in the localization at `x` of `codiff(Γ(S, π⁻¹ U), Γ(Y, U))`. -/
theorem isMemRelDualAt_iff_of_isAffineOpen [IsFinite π] {x : S} {f : S.functionField}
    {U : Y.Opens} (hU : IsAffineOpen U) (hx : π x ∈ U) :
    IsMemRelDualAt π x f ↔
      ∃ (h : S.functionField) (s : Γ(S, π ⁻¹ᵁ U)),
        (∀ b : Γ(S, π ⁻¹ᵁ U),
          relDualTraceFun π (@Scheme.germToFunctionField S _ (π ⁻¹ᵁ U) ⟨⟨x, hx⟩⟩ b * h) ∈
            (@Scheme.germToFunctionField Y _ U ⟨⟨π x, hx⟩⟩).hom.range) ∧
        IsUnit (S.presheaf.germ (π ⁻¹ᵁ U) x hx s) ∧
        @Scheme.germToFunctionField S _ (π ⁻¹ᵁ U) ⟨⟨x, hx⟩⟩ s * f = h := by
  let _ : Algebra Y.functionField S.functionField := functionFieldAlgebra π
  have _ : Nonempty U := ⟨⟨π x, hx⟩⟩
  have _ : Nonempty (π ⁻¹ᵁ U : S.Opens) := ⟨⟨x, hx⟩⟩
  constructor
  · rintro ⟨U', hU', hx', h', s', hh', hs'u, hs'eq⟩
    have _ : Nonempty U' := ⟨⟨π x, hx'⟩⟩
    have _ : Nonempty (π ⁻¹ᵁ U' : S.Opens) := ⟨⟨x, hx'⟩⟩
    obtain ⟨r, r', hreq, hxr⟩ := exists_basicOpen_le_affine_inter hU hU' (π x) ⟨hx, hx'⟩
    let V : Y.Opens := Y.basicOpen r
    have hVU : V ≤ U := Y.basicOpen_le r
    have hVU' : V ≤ U' := by
      change Y.basicOpen r ≤ U'
      rw [hreq]
      exact Y.basicOpen_le r'
    have hxV : π x ∈ V := hxr
    have _ : Nonempty V := ⟨⟨π x, hxV⟩⟩
    have _ : Nonempty (π ⁻¹ᵁ V : S.Opens) := ⟨⟨x, hxV⟩⟩
    have hW : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
    have hW' : IsAffineOpen (π ⁻¹ᵁ U') := hU'.preimage π
    let _ : Algebra Γ(Y, U) Γ(S, π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
    let _ : Algebra Γ(Y, U') Γ(S, π ⁻¹ᵁ U') := (π.app U').hom.toAlgebra
    let _ : Algebra Γ(Y, V) Γ(S, π ⁻¹ᵁ V) := (π.app V).hom.toAlgebra
    let _ : Algebra Γ(Y, U) S.functionField :=
      ((S.germToFunctionField (π ⁻¹ᵁ U)).hom.comp (π.app U).hom).toAlgebra
    have _ : IsScalarTower Γ(Y, U) Γ(S, π ⁻¹ᵁ U) S.functionField :=
      .of_algebraMap_eq fun a ↦ by
        rw [algebraMap_functionField_eq S (π ⁻¹ᵁ U)]
        rfl
    have _ : IsScalarTower Γ(Y, U) Y.functionField S.functionField :=
      .of_algebraMap_eq fun a ↦ by
        rw [algebraMap_functionField_eq Y U]
        change S.germToFunctionField (π ⁻¹ᵁ U) (π.app U a) =
          π.functionFieldMap (Y.germToFunctionField U a)
        exact (ConcreteCategory.congr_hom (π.germToFunctionField_functionFieldMap U) a).symm
    let _ : Algebra Γ(Y, U) Γ(Y, V) := (Y.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    let _ : Algebra Γ(S, π ⁻¹ᵁ U) Γ(S, π ⁻¹ᵁ V) :=
      (S.presheaf.map (homOfLE ((Opens.map π.base).map (homOfLE hVU)).le).op).hom.toAlgebra
    let _ : Algebra Γ(Y, U) Γ(S, π ⁻¹ᵁ V) :=
      ((S.presheaf.map (homOfLE ((Opens.map π.base).map (homOfLE hVU)).le).op).hom.comp
        (π.app U).hom).toAlgebra
    have _ : IsScalarTower Γ(Y, U) Γ(Y, V) Y.functionField :=
      .of_algebraMap_eq fun a ↦ by
        rw [algebraMap_functionField_eq Y U, algebraMap_functionField_eq Y V]
        exact (Y.presheaf.germ_res_apply (homOfLE hVU) (genericPoint Y)
          (Scheme.genericPoint_mem V) a).symm
    have _ : IsScalarTower Γ(S, π ⁻¹ᵁ U) Γ(S, π ⁻¹ᵁ V) S.functionField :=
      .of_algebraMap_eq fun a ↦ by
        rw [algebraMap_functionField_eq S (π ⁻¹ᵁ U), algebraMap_functionField_eq S (π ⁻¹ᵁ V)]
        exact (S.presheaf.germ_res_apply (homOfLE _) (genericPoint S)
          (Scheme.genericPoint_mem (π ⁻¹ᵁ V)) a).symm
    have _ : Module.Finite Γ(Y, U) Γ(S, π ⁻¹ᵁ U) := π.finite_app U hU
    have _ : IsLocalization (Submonoid.powers r) Γ(Y, V) := hU.isLocalization_basicOpen r
    have hpreV : π ⁻¹ᵁ V = S.basicOpen (π.app U r) := π.preimage_basicOpen r
    have hloc_SW : IsLocalization (Submonoid.powers (π.app U r)) Γ(S, π ⁻¹ᵁ V) := by
      have _ : IsLocalization (Submonoid.powers (π.app U r)) Γ(S, S.basicOpen (π.app U r)) :=
        hW.isLocalization_basicOpen (π.app U r)
      exact isLocalization_of_opens_eq (S.basicOpen_le (π.app U r))
        ((Opens.map π.base).map (homOfLE hVU)).le hpreV.symm (Submonoid.powers (π.app U r))
    have _ : IsLocalization ((Submonoid.powers r).map (algebraMap Γ(Y, U) Γ(S, π ⁻¹ᵁ U)))
        Γ(S, π ⁻¹ᵁ V) := by
      have hmap : (Submonoid.powers r).map (algebraMap Γ(Y, U) Γ(S, π ⁻¹ᵁ U)) =
          Submonoid.powers (π.app U r) := Submonoid.map_powers _ r
      rw [hmap]
      exact hloc_SW
    have hh'V : h' ∈ codiffSubmodule Γ(Y, V) Γ(S, π ⁻¹ᵁ V) Y.functionField S.functionField := by
      let _ : Algebra Γ(Y, U') S.functionField :=
        ((S.germToFunctionField (π ⁻¹ᵁ U')).hom.comp (π.app U').hom).toAlgebra
      have _ : IsScalarTower Γ(Y, U') Γ(S, π ⁻¹ᵁ U') S.functionField :=
        .of_algebraMap_eq fun a ↦ by
          rw [algebraMap_functionField_eq S (π ⁻¹ᵁ U')]
          rfl
      have _ : IsScalarTower Γ(Y, U') Y.functionField S.functionField :=
        .of_algebraMap_eq fun a ↦ by
          rw [algebraMap_functionField_eq Y U']
          exact (ConcreteCategory.congr_hom (π.germToFunctionField_functionFieldMap U') a).symm
      let _ : Algebra Γ(Y, U') Γ(Y, V) := (Y.presheaf.map (homOfLE hVU').op).hom.toAlgebra
      let _ : Algebra Γ(S, π ⁻¹ᵁ U') Γ(S, π ⁻¹ᵁ V) :=
        (S.presheaf.map (homOfLE ((Opens.map π.base).map (homOfLE hVU')).le).op).hom.toAlgebra
      let _ : Algebra Γ(Y, U') Γ(S, π ⁻¹ᵁ V) :=
        ((S.presheaf.map (homOfLE ((Opens.map π.base).map (homOfLE hVU')).le).op).hom.comp
          (π.app U').hom).toAlgebra
      have _ : IsScalarTower Γ(Y, U') Γ(Y, V) Y.functionField :=
        .of_algebraMap_eq fun a ↦ by
          rw [algebraMap_functionField_eq Y U', algebraMap_functionField_eq Y V]
          exact (Y.presheaf.germ_res_apply (homOfLE hVU') (genericPoint Y)
            (Scheme.genericPoint_mem V) a).symm
      have _ : IsScalarTower Γ(S, π ⁻¹ᵁ U') Γ(S, π ⁻¹ᵁ V) S.functionField :=
        .of_algebraMap_eq fun a ↦ by
          rw [algebraMap_functionField_eq S (π ⁻¹ᵁ U'), algebraMap_functionField_eq S (π ⁻¹ᵁ V)]
          exact (S.presheaf.germ_res_apply (homOfLE _) (genericPoint S)
            (Scheme.genericPoint_mem (π ⁻¹ᵁ V)) a).symm
      have _ : Module.Finite Γ(Y, U') Γ(S, π ⁻¹ᵁ U') := π.finite_app U' hU'
      have _ : IsLocalization (Submonoid.powers r') Γ(Y, V) := by
        have _ : IsLocalization (Submonoid.powers r') Γ(Y, Y.basicOpen r') :=
          hU'.isLocalization_basicOpen r'
        exact isLocalization_of_opens_eq (Y.basicOpen_le r') hVU' hreq.symm (Submonoid.powers r')
      have hpreV' : π ⁻¹ᵁ V = S.basicOpen (π.app U' r') := by
        change π ⁻¹ᵁ Y.basicOpen r = _
        rw [hreq, π.preimage_basicOpen r']
      have _ : IsLocalization ((Submonoid.powers r').map (algebraMap Γ(Y, U') Γ(S, π ⁻¹ᵁ U')))
          Γ(S, π ⁻¹ᵁ V) := by
        rw [Submonoid.map_powers]
        have _ : IsLocalization (Submonoid.powers (π.app U' r')) Γ(S, S.basicOpen (π.app U' r')) :=
          hW'.isLocalization_basicOpen (π.app U' r')
        exact isLocalization_of_opens_eq (S.basicOpen_le (π.app U' r'))
          ((Opens.map π.base).map (homOfLE hVU')).le hpreV'.symm
          (Submonoid.powers (π.app U' r'))
      refine (mem_codiff_localization_iff (R := Γ(Y, U')) (B := Γ(S, π ⁻¹ᵁ U'))
        (F := Y.functionField) (E := S.functionField)
        (R' := Γ(Y, V)) (B' := Γ(S, π ⁻¹ᵁ V)) (Submonoid.powers r') h').mpr
        ⟨1, Submonoid.one_mem _, fun b ↦ ?_⟩
      rw [map_one, one_mul, algebraMap_functionField_eq S (π ⁻¹ᵁ U')]
      obtain ⟨y₀, hy₀⟩ := hh' b
      exact ⟨y₀, by rw [algebraMap_functionField_eq Y U']; exact hy₀⟩
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (mem_codiff_localization_iff (R := Γ(Y, U)) (B := Γ(S, π ⁻¹ᵁ U))
      (F := Y.functionField) (E := S.functionField)
      (R' := Γ(Y, V)) (B' := Γ(S, π ⁻¹ᵁ V)) (Submonoid.powers r) h').mp hh'V
    let s'_V : Γ(S, π ⁻¹ᵁ V) :=
      S.presheaf.map (homOfLE ((Opens.map π.base).map (homOfLE hVU')).le).op s'
    obtain ⟨⟨s₀, ⟨_, l, rfl⟩⟩, hl⟩ := IsLocalization.surj
      (Submonoid.powers (π.app U r)) (S := Γ(S, π ⁻¹ᵁ V)) s'_V
    dsimp only at hl
    have hru : IsUnit (S.presheaf.germ (π ⁻¹ᵁ U) x hx (π.app U r)) := by
      have hmem : x ∈ S.basicOpen (π.app U r) := hpreV ▸ hxV
      exact (Scheme.mem_basicOpen S (π.app U r) x hx).mp hmem
    have hs₀_germ : S.presheaf.germ (π ⁻¹ᵁ U) x hx s₀ =
        S.presheaf.germ (π ⁻¹ᵁ U) x hx ((π.app U r) ^ l) *
          S.presheaf.germ (π ⁻¹ᵁ U') x hx' s' := by
      have hxV' : x ∈ π ⁻¹ᵁ V := hxV
      have hxW : x ∈ π ⁻¹ᵁ U := hx
      have hxW' : x ∈ π ⁻¹ᵁ U' := hx'
      have h1 := congrArg (S.presheaf.germ (π ⁻¹ᵁ V) x hxV') hl
      rw [map_mul] at h1
      have h1a : S.presheaf.germ (π ⁻¹ᵁ V) x hxV' s'_V =
          S.presheaf.germ (π ⁻¹ᵁ U') x hxW' s' :=
        S.presheaf.germ_res_apply (homOfLE _) x hxV' s'
      have h1b : S.presheaf.germ (π ⁻¹ᵁ V) x hxV'
          (algebraMap Γ(S, π ⁻¹ᵁ U) Γ(S, π ⁻¹ᵁ V) ((π.app U r) ^ l)) =
          S.presheaf.germ (π ⁻¹ᵁ U) x hxW ((π.app U r) ^ l) :=
        S.presheaf.germ_res_apply (homOfLE _) x hxV' _
      have h1c : S.presheaf.germ (π ⁻¹ᵁ V) x hxV'
          (algebraMap Γ(S, π ⁻¹ᵁ U) Γ(S, π ⁻¹ᵁ V) s₀) =
          S.presheaf.germ (π ⁻¹ᵁ U) x hxW s₀ :=
        S.presheaf.germ_res_apply (homOfLE _) x hxV' _
      rw [h1a, h1b, h1c, mul_comm] at h1
      exact h1.symm
    have hs₀_u : IsUnit (S.presheaf.germ (π ⁻¹ᵁ U) x hx s₀) := by
      rw [hs₀_germ]
      exact (by rw [map_pow]; exact hru.pow l : IsUnit _).mul hs'u
    let s_final : Γ(S, π ⁻¹ᵁ U) := (π.app U r) ^ k * s₀
    have hs_final_u : IsUnit (S.presheaf.germ (π ⁻¹ᵁ U) x hx s_final) := by
      rw [map_mul, map_pow]
      exact (hru.pow k).mul hs₀_u
    have hs₀_ff : S.germToFunctionField (π ⁻¹ᵁ U) s₀ =
        S.germToFunctionField (π ⁻¹ᵁ U) ((π.app U r) ^ l) *
          S.germToFunctionField (π ⁻¹ᵁ U') s' := by
      have h1 := congrArg (S.germToFunctionField (π ⁻¹ᵁ V)) hl
      rw [map_mul] at h1
      have h1a : S.germToFunctionField (π ⁻¹ᵁ V) s'_V = S.germToFunctionField (π ⁻¹ᵁ U') s' :=
        S.presheaf.germ_res_apply (homOfLE _) (genericPoint S) (Scheme.genericPoint_mem _) s'
      have h1b : S.germToFunctionField (π ⁻¹ᵁ V) (algebraMap Γ(S, π ⁻¹ᵁ U) Γ(S, π ⁻¹ᵁ V)
          ((π.app U r) ^ l)) = S.germToFunctionField (π ⁻¹ᵁ U) ((π.app U r) ^ l) :=
        S.presheaf.germ_res_apply (homOfLE _) (genericPoint S) (Scheme.genericPoint_mem _) _
      have h1c : S.germToFunctionField (π ⁻¹ᵁ V) (algebraMap Γ(S, π ⁻¹ᵁ U) Γ(S, π ⁻¹ᵁ V) s₀) =
          S.germToFunctionField (π ⁻¹ᵁ U) s₀ :=
        S.presheaf.germ_res_apply (homOfLE _) (genericPoint S) (Scheme.genericPoint_mem _) _
      rw [h1a, h1b, h1c, mul_comm] at h1
      exact h1.symm
    refine ⟨S.germToFunctionField (π ⁻¹ᵁ U) ((π.app U r) ^ (k + l)) * h', s_final, ?_,
      hs_final_u, ?_⟩
    · intro b
      have hpow : S.germToFunctionField (π ⁻¹ᵁ U) b *
          (S.germToFunctionField (π ⁻¹ᵁ U) ((π.app U r) ^ (k + l)) * h') =
          algebraMap Γ(S, π ⁻¹ᵁ U) S.functionField (b * (π.app U r) ^ l) *
            (algebraMap Γ(Y, U) S.functionField (r ^ k) * h') := by
        rw [algebraMap_functionField_eq S (π ⁻¹ᵁ U), pow_add, map_mul, map_mul]
        change _ = _ * (S.germToFunctionField (π ⁻¹ᵁ U) (π.app U (r ^ k)) * h')
        simp only [map_pow]
        ring
      rw [hpow]
      obtain ⟨y₀, hy₀⟩ := hk (b * (π.app U r) ^ l)
      exact ⟨y₀, by rw [← algebraMap_functionField_eq Y U]; exact hy₀⟩
    · rw [map_mul, hs₀_ff, pow_add, map_mul, mul_assoc, mul_assoc, hs'eq]
      ring
  · exact fun ⟨h, s, hh, hsu, hseq⟩ ↦ ⟨U, hU, hx, h, s, hh, hsu, hseq⟩

/-- Sections of `ω_{S/Y}` over `V : S.Opens` as a `Γ(S, V)`-submodule of
`Γ(Scheme.rationalFunctions S, V)`. -/
def relDualSections [IsFinite π] (V : S.Opens) :
    Submodule Γ(S, V) Γ(Scheme.rationalFunctions S, V) where
  carrier := {s | ∀ (x : S) (hx : x ∈ V),
    IsMemRelDualAt π x (@Scheme.rationalFunctionsEquiv S _ V ⟨⟨x, hx⟩⟩ s)}
  zero_mem' x hx := by
    have _ : Nonempty V := ⟨⟨x, hx⟩⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (π x)) isOpen_univ
    rw [map_zero, isMemRelDualAt_iff_of_isAffineOpen π hU hxU]
    exact ⟨0, 1, fun b ↦ ⟨0, by simp⟩, by rw [map_one]; exact isUnit_one, by simp⟩
  add_mem' {s₁ s₂} hs₁ hs₂ x hx := by
    have _ : Nonempty V := ⟨⟨x, hx⟩⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (π x)) isOpen_univ
    have _ : Nonempty U := ⟨⟨π x, hxU⟩⟩
    have _ : Nonempty (π ⁻¹ᵁ U : S.Opens) := ⟨⟨x, hxU⟩⟩
    obtain ⟨h₁, t₁, hh₁, ht₁u, ht₁eq⟩ :=
      (isMemRelDualAt_iff_of_isAffineOpen π hU hxU).mp (hs₁ x hx)
    obtain ⟨h₂, t₂, hh₂, ht₂u, ht₂eq⟩ :=
      (isMemRelDualAt_iff_of_isAffineOpen π hU hxU).mp (hs₂ x hx)
    rw [map_add, isMemRelDualAt_iff_of_isAffineOpen π hU hxU]
    refine ⟨S.germToFunctionField (π ⁻¹ᵁ U) t₂ * h₁ + S.germToFunctionField (π ⁻¹ᵁ U) t₁ * h₂,
      t₁ * t₂, fun b ↦ ?_, by rw [map_mul]; exact ht₁u.mul ht₂u, ?_⟩
    · have hadd : S.germToFunctionField (π ⁻¹ᵁ U) b *
          (S.germToFunctionField (π ⁻¹ᵁ U) t₂ * h₁ + S.germToFunctionField (π ⁻¹ᵁ U) t₁ * h₂) =
          S.germToFunctionField (π ⁻¹ᵁ U) (b * t₂) * h₁ +
            S.germToFunctionField (π ⁻¹ᵁ U) (b * t₁) * h₂ := by
        rw [map_mul, map_mul]; ring
      rw [hadd, relDualTraceFun_add]
      obtain ⟨r₁, hr₁⟩ := hh₁ (b * t₂)
      obtain ⟨r₂, hr₂⟩ := hh₂ (b * t₁)
      exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂]⟩
    · rw [map_mul, mul_add]
      calc S.germToFunctionField (π ⁻¹ᵁ U) t₁ * S.germToFunctionField (π ⁻¹ᵁ U) t₂ *
              Scheme.rationalFunctionsEquiv V s₁ +
            S.germToFunctionField (π ⁻¹ᵁ U) t₁ * S.germToFunctionField (π ⁻¹ᵁ U) t₂ *
              Scheme.rationalFunctionsEquiv V s₂
          = S.germToFunctionField (π ⁻¹ᵁ U) t₂ *
              (S.germToFunctionField (π ⁻¹ᵁ U) t₁ * Scheme.rationalFunctionsEquiv V s₁) +
            S.germToFunctionField (π ⁻¹ᵁ U) t₁ *
              (S.germToFunctionField (π ⁻¹ᵁ U) t₂ * Scheme.rationalFunctionsEquiv V s₂) := by ring
        _ = _ := by rw [ht₁eq, ht₂eq]
  smul_mem' r {s} hs x hx := by
    have _ : Nonempty V := ⟨⟨x, hx⟩⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (π x)) isOpen_univ
    have _ : Nonempty U := ⟨⟨π x, hxU⟩⟩
    have _ : Nonempty (π ⁻¹ᵁ U : S.Opens) := ⟨⟨x, hxU⟩⟩
    obtain ⟨h, t, hh, htu, hteq⟩ := (isMemRelDualAt_iff_of_isAffineOpen π hU hxU).mp (hs x hx)
    have hW : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
    let _ : Algebra Γ(S, π ⁻¹ᵁ U) (S.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨x, hxU⟩
    have _ : IsLocalization.AtPrime (S.presheaf.stalk x) (hW.primeIdealOf ⟨x, hxU⟩).asIdeal :=
      hW.isLocalization_stalk ⟨x, hxU⟩
    obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj (hW.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (S.presheaf.germ V x hx r)
    dsimp only at hu
    have hu_u : IsUnit (S.presheaf.germ (π ⁻¹ᵁ U) x hxU u.1) :=
      (Scheme.mem_basicOpen S u.1 x hxU).mp
        ((hW.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU⟩ u.1).mpr u.2)
    have hr_ff : S.germToFunctionField (π ⁻¹ᵁ U) u.1 * S.germToFunctionField V r =
        S.germToFunctionField (π ⁻¹ᵁ U) a := by
      have h1 := congrArg (algebraMap (S.presheaf.stalk x) S.functionField) hu
      rw [map_mul] at h1
      change algebraMap (S.presheaf.stalk x) S.functionField (S.presheaf.germ V x hx r) *
          algebraMap (S.presheaf.stalk x) S.functionField (S.presheaf.germ (π ⁻¹ᵁ U) x hxU u.1) =
        algebraMap (S.presheaf.stalk x) S.functionField (S.presheaf.germ (π ⁻¹ᵁ U) x hxU a) at h1
      rw [Scheme.algebraMap_germ_eq_germToFunctionField S hx r,
        Scheme.algebraMap_germ_eq_germToFunctionField S hxU u.1,
        Scheme.algebraMap_germ_eq_germToFunctionField S hxU a, mul_comm] at h1
      exact h1
    rw [map_smul, Algebra.smul_def, algebraMap_functionField_eq S V,
      isMemRelDualAt_iff_of_isAffineOpen π hU hxU]
    refine ⟨S.germToFunctionField (π ⁻¹ᵁ U) a * h, u.1 * t, fun b ↦ ?_,
      by rw [map_mul]; exact hu_u.mul htu, ?_⟩
    · have hmul : S.germToFunctionField (π ⁻¹ᵁ U) b * (S.germToFunctionField (π ⁻¹ᵁ U) a * h) =
          S.germToFunctionField (π ⁻¹ᵁ U) (b * a) * h := by rw [map_mul, mul_assoc]
      rw [hmul]
      exact hh (b * a)
    · rw [map_mul]
      calc S.germToFunctionField (π ⁻¹ᵁ U) u.1 * S.germToFunctionField (π ⁻¹ᵁ U) t *
              (S.germToFunctionField V r * Scheme.rationalFunctionsEquiv V s)
          = (S.germToFunctionField (π ⁻¹ᵁ U) u.1 * S.germToFunctionField V r) *
              (S.germToFunctionField (π ⁻¹ᵁ U) t * Scheme.rationalFunctionsEquiv V s) := by ring
        _ = S.germToFunctionField (π ⁻¹ᵁ U) a * h := by rw [hr_ff, hteq]

/-- The relative dualizing submodule `ω_{S/Y} ≤ 𝒦_S` as a `SheafOfModules.Submodule`. -/
def relDualSubmodule [IsFinite π] : (Scheme.rationalFunctions S).Submodule where
  obj U := relDualSections π U.unop
  map {U V} f := fun s hs x hx ↦ by
    have _ : Nonempty V.unop := ⟨⟨x, hx⟩⟩
    have _ : Nonempty U.unop := ⟨⟨x, f.unop.le hx⟩⟩
    have hres : Scheme.rationalFunctionsEquiv V.unop
        ((Scheme.rationalFunctions S).presheaf.map f s) =
        Scheme.rationalFunctionsEquiv U.unop s :=
      Scheme.rationalFunctionsEquiv_map f.unop s
    change IsMemRelDualAt π x (Scheme.rationalFunctionsEquiv V.unop
      ((Scheme.rationalFunctions S).presheaf.map f s))
    rw [hres]
    exact hs x (f.unop.le hx)
  isSheaf U s hs x hx := by
    obtain ⟨V, f, hf, hxV⟩ := (Opens.mem_grothendieckTopology _).mp hs x hx
    have _ : Nonempty V := ⟨⟨x, hxV⟩⟩
    have _ : Nonempty U.unop := ⟨⟨x, hx⟩⟩
    have hmem : (Scheme.rationalFunctions S).presheaf.map f.op s ∈ relDualSections π V := hf
    have hxmem := hmem x hxV
    rwa [Scheme.rationalFunctionsEquiv_map f s] at hxmem

/-- The relative dualizing sheaf `ω_{S/Y}` as an `𝒪_S`-module. -/
def relDualSheaf [IsFinite π] : S.Modules :=
  (relDualSubmodule π).toSheafOfModules

lemma relDualSheaf_def [IsFinite π] : relDualSheaf π = (relDualSubmodule π).toSheafOfModules := rfl

/-- Over an affine open `U ⊆ Y` (`W = π⁻¹ U`), for any `g ∈ Γ(S, W)`, the rational functions
belonging to `Γ(ω_{S/Y}, S.basicOpen g)` are precisely the elements of `codiff(B, R)[1/g]`. -/
theorem mem_relDualSections_basicOpen_iff [IsFinite π] {U : Y.Opens} (hU : IsAffineOpen U)
    [Nonempty U] (g : Γ(S, π ⁻¹ᵁ U)) (s : Γ(Scheme.rationalFunctions S, S.basicOpen g)) :
    s ∈ relDualSections π (S.basicOpen g) ↔
      ∀ hne : Nonempty (S.basicOpen g),
        have _ : Nonempty (π ⁻¹ᵁ U : S.Opens) := nonempty_preimage_of_surjective π
        ∃ (k : ℕ) (h : S.functionField),
          h ∈ relDualCodiff π U ∧
          S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k) *
            @Scheme.rationalFunctionsEquiv S _ (S.basicOpen g) hne s = h := by
  let _ : Algebra Y.functionField S.functionField := functionFieldAlgebra π
  have hWne : Nonempty (π ⁻¹ᵁ U : S.Opens) := nonempty_preimage_of_surjective π
  have hW : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
  constructor
  · intro hs hne
    let f : S.functionField := Scheme.rationalFunctionsEquiv (S.basicOpen g) s
    let M : Submodule Γ(S, π ⁻¹ᵁ U) S.functionField := relDualCodiff π U
    let _ : Algebra Γ(S, π ⁻¹ᵁ U) Γ(S, S.basicOpen g) :=
      (S.presheaf.map (homOfLE (S.basicOpen_le g)).op).hom.toAlgebra
    have _ : IsLocalization.Away g Γ(S, S.basicOpen g) := hW.isLocalization_basicOpen g
    let J : Ideal Γ(S, S.basicOpen g) :=
      { carrier := {a | ∃ (k : ℕ) (h : S.functionField), h ∈ M ∧
          S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k) *
            (S.germToFunctionField (S.basicOpen g) a * f) = h}
        zero_mem' := ⟨0, 0, M.zero_mem, by simp⟩
        add_mem' := by
          rintro a₁ a₂ ⟨k₁, h₁, hh₁, heq₁⟩ ⟨k₂, h₂, hh₂, heq₂⟩
          refine ⟨k₁ + k₂, S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k₂) * h₁ +
            S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k₁) * h₂, ?_, ?_⟩
          · have h1 : S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k₂) * h₁ ∈ M := by
              rw [← algebraMap_functionField_eq S (π ⁻¹ᵁ U), ← Algebra.smul_def]
              exact M.smul_mem (g ^ k₂) hh₁
            have h2 : S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k₁) * h₂ ∈ M := by
              rw [← algebraMap_functionField_eq S (π ⁻¹ᵁ U), ← Algebra.smul_def]
              exact M.smul_mem (g ^ k₁) hh₂
            exact M.add_mem h1 h2
          · rw [map_add, add_mul, mul_add, pow_add, map_mul]
            calc S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k₁) *
                    S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k₂) *
                    (S.germToFunctionField (S.basicOpen g) a₁ * f) +
                  S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k₁) *
                    S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k₂) *
                    (S.germToFunctionField (S.basicOpen g) a₂ * f)
                = S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k₂) *
                    (S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k₁) *
                      (S.germToFunctionField (S.basicOpen g) a₁ * f)) +
                  S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k₁) *
                    (S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k₂) *
                      (S.germToFunctionField (S.basicOpen g) a₂ * f)) := by ring
              _ = _ := by rw [heq₁, heq₂]
        smul_mem' := by
          rintro c a ⟨k, h, hh, heq⟩
          obtain ⟨⟨c₀, ⟨_, l, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers g) c
          dsimp only at hc
          refine ⟨k + l, S.germToFunctionField (π ⁻¹ᵁ U) c₀ * h, ?_, ?_⟩
          · rw [← algebraMap_functionField_eq S (π ⁻¹ᵁ U), ← Algebra.smul_def]
            exact M.smul_mem c₀ hh
          · have hc_ff : S.germToFunctionField (S.basicOpen g) c *
                S.germToFunctionField (π ⁻¹ᵁ U) (g ^ l) = S.germToFunctionField (π ⁻¹ᵁ U) c₀ := by
              have h1 := congrArg (S.germToFunctionField (S.basicOpen g)) hc
              rw [map_mul] at h1
              have h1a : S.germToFunctionField (S.basicOpen g)
                  (algebraMap Γ(S, π ⁻¹ᵁ U) Γ(S, S.basicOpen g) (g ^ l)) =
                  S.germToFunctionField (π ⁻¹ᵁ U) (g ^ l) :=
                S.presheaf.germ_res_apply (homOfLE (S.basicOpen_le g)) (genericPoint S)
                  (Scheme.genericPoint_mem (S.basicOpen g)) (g ^ l)
              have h1b : S.germToFunctionField (S.basicOpen g)
                  (algebraMap Γ(S, π ⁻¹ᵁ U) Γ(S, S.basicOpen g) c₀) =
                  S.germToFunctionField (π ⁻¹ᵁ U) c₀ :=
                S.presheaf.germ_res_apply (homOfLE (S.basicOpen_le g)) (genericPoint S)
                  (Scheme.genericPoint_mem (S.basicOpen g)) c₀
              rwa [h1a, h1b] at h1
            rw [smul_eq_mul, map_mul, pow_add, map_mul]
            calc S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k) * S.germToFunctionField (π ⁻¹ᵁ U) (g ^ l) *
                    (S.germToFunctionField (S.basicOpen g) c *
                      S.germToFunctionField (S.basicOpen g) a * f)
                = (S.germToFunctionField (S.basicOpen g) c *
                    S.germToFunctionField (π ⁻¹ᵁ U) (g ^ l)) *
                    (S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k) *
                      (S.germToFunctionField (S.basicOpen g) a * f)) := by ring
              _ = S.germToFunctionField (π ⁻¹ᵁ U) c₀ * h := by rw [hc_ff, heq] }
    have hJtop : J = ⊤ := by
      by_contra hneJ
      obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal J hneJ
      have hBg : IsAffineOpen (S.basicOpen g) := hW.basicOpen g
      let pP : PrimeSpectrum Γ(S, S.basicOpen g) := ⟨P, hPmax.isPrime⟩
      let x : S := hBg.fromSpec pP
      have hxBg : x ∈ S.basicOpen g := hBg.opensRange_fromSpec ▸ Set.mem_range_self pP
      have hxW : x ∈ π ⁻¹ᵁ U := S.basicOpen_le g hxBg
      obtain ⟨h, t, hh, htu, hteq⟩ :=
        (isMemRelDualAt_iff_of_isAffineOpen π hU hxW).mp (hs x hxBg)
      let t_res : Γ(S, S.basicOpen g) := S.presheaf.map (homOfLE (S.basicOpen_le g)).op t
      have htJ : t_res ∈ J := by
        refine ⟨0, h, (mem_relDualCodiff_iff π U h).mpr hh, ?_⟩
        rw [pow_zero, map_one, one_mul]
        have htr : S.germToFunctionField (S.basicOpen g) t_res =
            S.germToFunctionField (π ⁻¹ᵁ U) t :=
          S.presheaf.germ_res_apply (homOfLE (S.basicOpen_le g)) (genericPoint S)
            (Scheme.genericPoint_mem (S.basicOpen g)) t
        rw [htr]
        exact hteq
      have htP : t_res ∈ P := hJP htJ
      have hprim : hBg.primeIdealOf ⟨x, hxBg⟩ = pP := by
        have _ : IsOpenImmersion hBg.fromSpec := hBg.isOpenImmersion_fromSpec
        apply hBg.fromSpec.isOpenEmbedding.injective
        rw [hBg.fromSpec_primeIdealOf ⟨x, hxBg⟩]
      have ht_unit_Bg : IsUnit (S.presheaf.germ (S.basicOpen g) x hxBg t_res) := by
        rw [S.presheaf.germ_res_apply]
        exact htu
      have ht_notP : t_res ∉ P := by
        have hmem := (Scheme.mem_basicOpen S t_res x hxBg).mpr ht_unit_Bg
        have hnot := (hBg.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxBg⟩ t_res).mp hmem
        rwa [hprim] at hnot
      exact ht_notP htP
    have h1J : (1 : Γ(S, S.basicOpen g)) ∈ J := hJtop.symm ▸ trivial
    obtain ⟨k, h, hh, heq⟩ := h1J
    rw [map_one, one_mul] at heq
    exact ⟨k, h, hh, heq⟩
  · intro h x hx
    have hne : Nonempty (S.basicOpen g) := ⟨⟨x, hx⟩⟩
    obtain ⟨k, h, hh, heq⟩ := h hne
    have hxW : x ∈ π ⁻¹ᵁ U := S.basicOpen_le g hx
    rw [isMemRelDualAt_iff_of_isAffineOpen π hU hxW]
    have hgu : IsUnit (S.presheaf.germ (π ⁻¹ᵁ U) x hxW (g ^ k)) := by
      rw [map_pow]
      exact ((Scheme.mem_basicOpen S g x hxW).mp hx).pow k
    exact ⟨h, g ^ k, (mem_relDualCodiff_iff π U h).mp hh, hgu, heq⟩

/-- Over any affine open `U ⊆ Y` (`W = π⁻¹ U`), the sections of `ω_{S/Y}` over `W` are canonically
`Γ(S, W)`-linearly isomorphic to `relDualCodiff π U`. -/
def relDualSectionsPreimageEquiv [IsFinite π] {U : Y.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    Γ(relDualSheaf π, π ⁻¹ᵁ U) ≃ₗ[Γ(S, π ⁻¹ᵁ U)] relDualCodiff π U := by
  have hWne : Nonempty (π ⁻¹ᵁ U : S.Opens) := nonempty_preimage_of_surjective π
  have h1 : S.basicOpen (1 : Γ(S, π ⁻¹ᵁ U)) = π ⁻¹ᵁ U := Scheme.basicOpen_one S
  have hmem_iff (s : Γ(Scheme.rationalFunctions S, π ⁻¹ᵁ U)) :
      s ∈ relDualSections π (π ⁻¹ᵁ U) ↔
        Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U) s ∈ relDualCodiff π U := by
    have hne1 : Nonempty (S.basicOpen (1 : Γ(S, π ⁻¹ᵁ U))) := h1.symm ▸ hWne
    have h := mem_relDualSections_basicOpen_iff π hU (1 : Γ(S, π ⁻¹ᵁ U))
      ((Scheme.rationalFunctions S).presheaf.map (homOfLE h1.le).op s)
    have heq_map : Scheme.rationalFunctionsEquiv (S.basicOpen (1 : Γ(S, π ⁻¹ᵁ U)))
        ((Scheme.rationalFunctions S).presheaf.map (homOfLE h1.le).op s) =
        Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U) s :=
      Scheme.rationalFunctionsEquiv_map (homOfLE h1.le) s
    constructor
    · intro hs
      have hs1 : (Scheme.rationalFunctions S).presheaf.map (homOfLE h1.le).op s ∈
          relDualSections π (S.basicOpen (1 : Γ(S, π ⁻¹ᵁ U))) :=
        (relDualSubmodule π).map (homOfLE h1.le).op hs
      obtain ⟨k, h', hh', heq'⟩ := h.mp hs1 hne1
      rw [one_pow, map_one, one_mul, heq_map] at heq'
      rwa [heq']
    · intro hf
      have hs1 : (Scheme.rationalFunctions S).presheaf.map (homOfLE h1.le).op s ∈
          relDualSections π (S.basicOpen (1 : Γ(S, π ⁻¹ᵁ U))) :=
        h.mpr fun _ ↦ ⟨0, Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U) s, hf, by
          rw [pow_zero, map_one, one_mul, heq_map]⟩
      intro x hx
      have hx1 : x ∈ S.basicOpen (1 : Γ(S, π ⁻¹ᵁ U)) := h1.symm ▸ hx
      have hres := hs1 x hx1
      rwa [heq_map] at hres
  refine LinearEquiv.ofBijective
    { toFun := fun (s : Γ(relDualSheaf π, π ⁻¹ᵁ U)) ↦
        ⟨Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U) s.1, (hmem_iff s.1).mp s.2⟩
      map_add' := fun s₁ s₂ ↦
        Subtype.ext (map_add (Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U)) s₁.1 s₂.1)
      map_smul' := fun r s ↦
        Subtype.ext ((Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U)).map_smul r s.1) }
    ⟨fun s₁ s₂ hEq ↦ Subtype.ext ((Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U)).injective
        (congrArg Subtype.val hEq)),
     fun ⟨f, hf⟩ ↦ ⟨⟨(Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U)).symm f,
        (hmem_iff _).mpr (by simpa using hf)⟩,
        Subtype.ext ((Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U)).apply_symm_apply f)⟩⟩

@[simp]
lemma relDualSectionsPreimageEquiv_apply [IsFinite π] {U : Y.Opens} (hU : IsAffineOpen U)
    [Nonempty U] (s : Γ(relDualSheaf π, π ⁻¹ᵁ U)) :
    (relDualSectionsPreimageEquiv π hU s).1 =
      @Scheme.rationalFunctionsEquiv S _ (π ⁻¹ᵁ U) (nonempty_preimage_of_surjective π) s.1 := rfl

/-- `ω_{S/Y}` is quasi-coherent on `S`. -/
theorem isQuasicoherent_relDualSheaf [IsFinite π] : (relDualSheaf π).IsQuasicoherent := by
  let ι := {U : Y.affineOpens // Nonempty U.1}
  let W : ι → S.Opens := fun U ↦ π ⁻¹ᵁ U.1.1
  have hW : ∀ i : ι, IsAffineOpen (W i) := fun i ↦ i.1.2.preimage π
  have hcov : ⨆ i : ι, W i = ⊤ := by
    refine top_unique fun x _ ↦ Opens.mem_iSup.mpr ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (π x)) isOpen_univ
    exact ⟨⟨⟨U, hU⟩, ⟨⟨π x, hxU⟩⟩⟩, hxU⟩
  refine (relDualSheaf π).isQuasicoherent_of_isLocalizedModule W hW hcov fun ⟨⟨U, hU⟩, hUne⟩ g ↦ ?_
  have _ : Nonempty U := hUne
  have hWne : Nonempty (π ⁻¹ᵁ U : S.Opens) := nonempty_preimage_of_surjective π
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    let _ : Algebra Γ(S, π ⁻¹ᵁ U) Γ(S, S.basicOpen g) :=
      (S.presheaf.map (homOfLE (S.basicOpen_le g)).op).hom.toAlgebra
    have _ : IsLocalization.Away g Γ(S, S.basicOpen g) := (hU.preimage π).isLocalization_basicOpen g
    obtain ⟨u, hu⟩ :=
      IsLocalization.map_units Γ(S, S.basicOpen g) (⟨g ^ k, k, rfl⟩ : Submonoid.powers g)
    have hu' : (u : Γ(S, S.basicOpen g)) =
        S.presheaf.map (homOfLE (S.basicOpen_le g)).op (g ^ k) := hu
    refine isUnit_iff_exists.mpr ⟨{
      toFun := fun t ↦ (u⁻¹ : Γ(S, S.basicOpen g)ˣ).1 • t
      map_add' := fun t₁ t₂ ↦ smul_add _ _ _
      map_smul' := fun b t ↦ by
        simp only [RingHom.id_apply, ← algebraMap_smul Γ(S, S.basicOpen g) b]
        rw [smul_comm] }, LinearMap.ext fun t ↦ ?_, LinearMap.ext fun t ↦ ?_⟩
    · change S.presheaf.map (homOfLE (S.basicOpen_le g)).op (g ^ k) •
        ((u⁻¹ : Γ(S, S.basicOpen g)ˣ).1 • t) = t
      rw [← mul_smul, ← hu', Units.mul_inv, one_smul]
    · change (u⁻¹ : Γ(S, S.basicOpen g)ˣ).1 •
        (S.presheaf.map (homOfLE (S.basicOpen_le g)).op (g ^ k) • t) = t
      rw [← mul_smul, ← hu', Units.inv_mul, one_smul]
  · intro t
    rcases (S.basicOpen g : Set S).eq_empty_or_nonempty with hemp | hneBg
    · have hbot : S.basicOpen g = ⊥ := SetLike.ext' hemp
      have hsub : Subsingleton Γ(Scheme.rationalFunctions S, S.basicOpen g) := by
        rw [hbot]; exact Scheme.subsingleton_rationalFunctions (X := S) (U := ⊥) rfl
      exact ⟨⟨0, ⟨1, 0, pow_zero g⟩⟩, Subtype.ext (hsub.elim _ _)⟩
    · have _ : Nonempty (S.basicOpen g) := hneBg.to_subtype
      obtain ⟨k, h, hh, heq⟩ := (mem_relDualSections_basicOpen_iff π hU g t.1).mp t.2 ‹_›
      let s₀ : Γ(relDualSheaf π, π ⁻¹ᵁ U) :=
        (relDualSectionsPreimageEquiv π hU).symm ⟨h, hh⟩
      refine ⟨⟨s₀, ⟨g ^ k, k, rfl⟩⟩, Subtype.ext ?_⟩
      apply (Scheme.rationalFunctionsEquiv (S.basicOpen g)).injective
      dsimp only
      rw [Submonoid.smul_def, Scheme.Modules.basicOpenRestrict_apply]
      let r0 : Γ(S, S.basicOpen g) := S.presheaf.map (homOfLE (S.basicOpen_le g)).op (g ^ k)
      have hsmul : Scheme.rationalFunctionsEquiv (S.basicOpen g) ((g ^ k • t).1) =
          r0 • Scheme.rationalFunctionsEquiv (S.basicOpen g) t.1 :=
        (Scheme.rationalFunctionsEquiv (S.basicOpen g)).map_smul r0 t.1
      have hmap : ((relDualSheaf π).presheaf.map (homOfLE (S.basicOpen_le g)).op s₀).1 =
          (Scheme.rationalFunctions S).presheaf.map (homOfLE (S.basicOpen_le g)).op s₀.1 := rfl
      have hres := Scheme.rationalFunctionsEquiv_map (homOfLE (S.basicOpen_le g)) s₀.1
      rw [hsmul, hmap]
      refine Eq.trans ?_ hres.symm
      rw [Algebra.smul_def, algebraMap_functionField_eq S (S.basicOpen g)]
      have hgk : S.germToFunctionField (S.basicOpen g) r0 =
          S.germToFunctionField (π ⁻¹ᵁ U) (g ^ k) :=
        S.presheaf.germ_res_apply (homOfLE (S.basicOpen_le g)) (genericPoint S)
          (Scheme.genericPoint_mem (S.basicOpen g)) (g ^ k)
      rw [hgk, heq]
      have hs₀ : Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U) s₀.1 = h := by
        have := (relDualSectionsPreimageEquiv π hU).apply_symm_apply ⟨h, hh⟩
        exact congrArg Subtype.val this
      exact hs₀.symm
  · intro s₁ s₂ hEq
    rcases (S.basicOpen g : Set S).eq_empty_or_nonempty with hemp | hneBg
    · have hg0 : g = 0 := by
        by_contra hgn
        have : genericPoint S ∈ S.basicOpen g := by
          rw [Scheme.mem_basicOpen S g (genericPoint S) (Scheme.genericPoint_mem (π ⁻¹ᵁ U))]
          have hne0 : S.germToFunctionField (π ⁻¹ᵁ U) g ≠ 0 := by
            rw [← map_zero (S.germToFunctionField (π ⁻¹ᵁ U)).hom]
            exact (S.germToFunctionField_injective (π ⁻¹ᵁ U)).ne hgn
          exact Ne.isUnit hne0
        exact hemp.subset this
      refine ⟨⟨0, 1, by simp [hg0]⟩, ?_⟩
      change (0 : Γ(S, π ⁻¹ᵁ U)) • s₁ = (0 : Γ(S, π ⁻¹ᵁ U)) • s₂
      rw [zero_smul, zero_smul]
    · have _ : Nonempty (S.basicOpen g) := hneBg.to_subtype
      refine ⟨⟨1, 0, pow_zero g⟩, ?_⟩
      change (1 : Γ(S, π ⁻¹ᵁ U)) • s₁ = (1 : Γ(S, π ⁻¹ᵁ U)) • s₂
      rw [one_smul, one_smul]
      rw [Scheme.Modules.basicOpenRestrict_apply, Scheme.Modules.basicOpenRestrict_apply] at hEq
      apply Subtype.ext
      apply (Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U)).injective
      rw [← Scheme.rationalFunctionsEquiv_map (homOfLE (S.basicOpen_le g)) s₁.1,
        ← Scheme.rationalFunctionsEquiv_map (homOfLE (S.basicOpen_le g)) s₂.1]
      exact congrArg (Scheme.rationalFunctionsEquiv (S.basicOpen g) ∘ Subtype.val) hEq

/-- `ω_{S/Y}` is of finite type and finite presentation (hence coherent) on `S`. -/
theorem isFinitePresentation_relDualSheaf [IsFinite π] {K : Type u} [Field K] [CharZero K]
    [IsLocallyNoetherian S] [IsLocallyNoetherian Y] [Y.Over (Spec (.of K))] :
    (relDualSheaf π).IsFinitePresentation := by
  have _ : (relDualSheaf π).IsQuasicoherent := isQuasicoherent_relDualSheaf π
  have _ : CharZero Y.functionField := charZero_functionField_of_over (K := K) (Y := Y)
  let _ : Algebra Y.functionField S.functionField := functionFieldAlgebra π
  let ι := {U : Y.affineOpens // Nonempty U.1}
  let W : ι → S.Opens := fun U ↦ π ⁻¹ᵁ U.1.1
  have hcov : ⨆ i : ι, W i = ⊤ := by
    refine top_unique fun x _ ↦ Opens.mem_iSup.mpr ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (π x)) isOpen_univ
    exact ⟨⟨⟨U, hU⟩, ⟨⟨π x, hxU⟩⟩⟩, hxU⟩
  have hFT : (relDualSheaf π).IsFiniteType := by
    refine TauCeti.AlgebraicGeometry.isFiniteType_of_isFiniteType_restrict
      (relDualSheaf π) W hcov fun ⟨⟨U, hU⟩, hUne⟩ ↦ ?_
    have _ : Nonempty U := hUne
    have hW : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
    have _ : Nonempty (π ⁻¹ᵁ U : S.Opens) := nonempty_preimage_of_surjective π
    let _ : Algebra Γ(Y, U) Γ(S, π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
    have _ : Module.Finite Γ(Y, U) Γ(S, π ⁻¹ᵁ U) := π.finite_app U hU
    have _ : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have _ : IsDomain Γ(Y, U) := (Y.germToFunctionField_injective U).isDomain _
    have _ : IsDomain Γ(S, π ⁻¹ᵁ U) := (S.germToFunctionField_injective (π ⁻¹ᵁ U)).isDomain _
    have _ : IsFractionRing Γ(Y, U) Y.functionField :=
      AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen Y U hU
    have _ : IsFractionRing Γ(S, π ⁻¹ᵁ U) S.functionField :=
      AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen S (π ⁻¹ᵁ U) hW
    let _ : Algebra Γ(Y, U) S.functionField :=
      ((S.germToFunctionField (π ⁻¹ᵁ U)).hom.comp (π.app U).hom).toAlgebra
    have _ : IsScalarTower Γ(Y, U) Γ(S, π ⁻¹ᵁ U) S.functionField :=
      .of_algebraMap_eq fun a ↦ by
        rw [algebraMap_functionField_eq S (π ⁻¹ᵁ U)]
        rfl
    have _ : IsScalarTower Γ(Y, U) Y.functionField S.functionField :=
      .of_algebraMap_eq fun a ↦ by
        rw [algebraMap_functionField_eq Y U]
        exact (ConcreteCategory.congr_hom (π.germToFunctionField_functionFieldMap U) a).symm
    have hinj : Function.Injective (algebraMap Γ(Y, U) Γ(S, π ⁻¹ᵁ U)) := by
      change Function.Injective (π.app U)
      have h := π.appLE_injective_of_isDominant U (π ⁻¹ᵁ U) le_rfl
      simpa [Scheme.Hom.appLE_eq_app] using h
    have _ : FiniteDimensional Y.functionField S.functionField :=
      finiteDimensional_fractionRing_of_finite (R := Γ(Y, U)) (B := Γ(S, π ⁻¹ᵁ U)) hinj
    have _ : Algebra.IsSeparable Y.functionField S.functionField :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    have _ : Module.Finite Γ(S, π ⁻¹ᵁ U) (relDualCodiff π U) :=
      (codiff_finite (R := Γ(Y, U)) (B := Γ(S, π ⁻¹ᵁ U))
        (F := Y.functionField) (E := S.functionField) hinj).2
    have _ : Module.Finite Γ(S, π ⁻¹ᵁ U) Γ(relDualSheaf π, π ⁻¹ᵁ U) :=
      Module.Finite.equiv (relDualSectionsPreimageEquiv π hU).symm
    have _ : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
    let L := (relDualSheaf π).restrict hW.fromSpec
    have _ : Module.Finite Γ(S, π ⁻¹ᵁ U) Γ(L, ⊤) :=
      Module.Finite.equiv ((relDualSheaf π).fromSpecSectionsEquiv hW)
    have _ : Module.Finite Γ(Spec Γ(S, π ⁻¹ᵁ U), ⊤) Γ(L, ⊤) :=
      Module.Finite.of_restrictScalars_finite Γ(S, π ⁻¹ᵁ U) _ _
    obtain ⟨J, _, p, hp⟩ := Scheme.Modules.exists_epi_free_of_finite L
    have _ : L.IsFiniteType := @Scheme.Modules.isFiniteType_of_epi _ _ _ p hp _
    exact SheafOfModules.IsFiniteType.of_iso (R := (π ⁻¹ᵁ U).toScheme.ringCatSheaf)
      (M := L.restrict hW.isoSpec.hom)
      (((Scheme.Modules.restrictFunctorComp hW.isoSpec.hom hW.fromSpec).app (relDualSheaf π)).symm
        ≪≫ (Scheme.Modules.restrictFunctorCongr hW.isoSpec_hom_fromSpec).app (relDualSheaf π))
  have _ : (relDualSheaf π).IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isFiniteType_of_isLocallyNoetherian (relDualSheaf π)).mpr hFT
  exact (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian _).mp
    inferInstance

/-- **Stalk invertibility of `ω_{S/Y}`**: at every point `x : S`, when `dim Y ≤ 2`, the stalk
`(ω_{S/Y})_x` is a free `𝒪_{S, x}`-module of rank `1`. -/
theorem nonempty_stalk_basis_relDualSheaf [IsFinite π] {K : Type u} [Field K] [CharZero K]
    [Y.Over (Spec (.of K))] [TauCeti.AlgebraicGeometry.IsRegular S]
    [TauCeti.AlgebraicGeometry.IsRegular Y] (hdimY : topologicalKrullDim Y ≤ (2 : WithBot ℕ∞))
    (x : S) :
    Nonempty (Module.Basis (Fin 1) (S.presheaf.stalk x) ((relDualSheaf π).presheaf.stalk x)) := by
  have _ : (relDualSheaf π).IsQuasicoherent := isQuasicoherent_relDualSheaf π
  have _ : CharZero Y.functionField := charZero_functionField_of_over (K := K) (Y := Y)
  let _ : Algebra Y.functionField S.functionField := functionFieldAlgebra π
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (π x)) isOpen_univ
  have _ : Nonempty U := ⟨⟨π x, hxU⟩⟩
  have hW : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
  have _ : Nonempty (π ⁻¹ᵁ U : S.Opens) := ⟨⟨x, hxU⟩⟩
  let R := Γ(Y, U)
  let B := Γ(S, π ⁻¹ᵁ U)
  let _ : Algebra R B := (π.app U).hom.toAlgebra
  have _ : Module.Finite R B := π.finite_app U hU
  have _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have _ : IsDomain R := (Y.germToFunctionField_injective U).isDomain _
  have _ : IsDomain B := (S.germToFunctionField_injective (π ⁻¹ᵁ U)).isDomain _
  have _ : IsFractionRing R Y.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen Y U hU
  have _ : IsFractionRing B S.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen S (π ⁻¹ᵁ U) hW
  let _ : Algebra R S.functionField :=
    ((S.germToFunctionField (π ⁻¹ᵁ U)).hom.comp (π.app U).hom).toAlgebra
  have _ : IsScalarTower R B S.functionField :=
    .of_algebraMap_eq fun a ↦ by
      rw [algebraMap_functionField_eq S (π ⁻¹ᵁ U)]
      rfl
  have _ : IsScalarTower R Y.functionField S.functionField :=
    .of_algebraMap_eq fun a ↦ by
      rw [algebraMap_functionField_eq Y U]
      exact (ConcreteCategory.congr_hom (π.germToFunctionField_functionFieldMap U) a).symm
  have hinj : Function.Injective (algebraMap R B) := by
    change Function.Injective (π.app U)
    have h := π.appLE_injective_of_isDominant U (π ⁻¹ᵁ U) le_rfl
    simpa [Scheme.Hom.appLE_eq_app] using h
  have _ : FiniteDimensional Y.functionField S.functionField :=
    finiteDimensional_fractionRing_of_finite (R := R) (B := B) hinj
  have _ : Algebra.IsSeparable Y.functionField S.functionField :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  let xW : (π ⁻¹ᵁ U : S.Opens) := ⟨x, hxU⟩
  let p := hW.primeIdealOf xW
  let q := hU.primeIdealOf ⟨π x, hxU⟩
  have hcomap : p.asIdeal.comap (algebraMap R B) = q.asIdeal := by
    change p.asIdeal.comap (π.app U).hom = q.asIdeal
    have h := congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE U hU (π ⁻¹ᵁ U) hW le_rfl hxU)
    simpa [Scheme.Hom.appLE_eq_app] using h
  let A := S.presheaf.stalk x
  let Rq := Y.presheaf.stalk (π x)
  let _ : Algebra B A := TopCat.Presheaf.algebra_section_stalk S.presheaf xW
  let _ : Algebra R Rq := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨π x, hxU⟩
  have _ : IsLocalization.AtPrime A p.asIdeal := hW.isLocalization_stalk xW
  have _ : IsLocalization.AtPrime Rq q.asIdeal := hU.isLocalization_stalk ⟨π x, hxU⟩
  have _ : IsScalarTower B A S.functionField :=
    AlgebraicGeometry.functionField_isScalarTower S (π ⁻¹ᵁ U) xW
  have hdimRq : ringKrullDim Rq ≤ 2 := by
    have h1 : ringKrullDim Rq ≤ topologicalKrullDim (⊤ : Y.Opens) := by
      rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_opens_eq_iSup_ringKrullDim_stalk]
      exact le_iSup (fun y : (⊤ : Y.Opens) ↦ ringKrullDim (Y.presheaf.stalk y)) ⟨π x, trivial⟩
    have h2 : topologicalKrullDim (⊤ : Y.Opens) = topologicalKrullDim Y :=
      (Homeomorph.Set.univ Y).isHomeomorph.topologicalKrullDim_eq
    exact h1.trans (h2.le.trans hdimY)
  let _ : Module B ((relDualSheaf π).presheaf.stalk x) :=
    Scheme.Modules.moduleSectionStalk (relDualSheaf π) xW
  have _ : IsLocalizedModule p.asIdeal.primeCompl ((relDualSheaf π).germₗ xW) :=
    (relDualSheaf π).isLocalizedModule_germₗ xW hW
  let M_loc : Submodule A S.functionField :=
    Submodule.span A (codiffSubmodule R B Y.functionField S.functionField : Set S.functionField)
  have hloc_span : IsLocalizedModule p.asIdeal.primeCompl
      (codiffToSpan R B Y.functionField S.functionField A) :=
    isLocalizedModule_span_codiff (R := R) (B := B) (F := Y.functionField)
      (E := S.functionField) (A := A) p.asIdeal
  let eSec : Γ(relDualSheaf π, π ⁻¹ᵁ U) ≃ₗ[B]
      codiffSubmodule R B Y.functionField S.functionField :=
    relDualSectionsPreimageEquiv π hU
  let f_map : Γ(relDualSheaf π, π ⁻¹ᵁ U) →ₗ[B] M_loc :=
    (codiffToSpan R B Y.functionField S.functionField A).comp eSec.toLinearMap
  have _ : IsLocalizedModule p.asIdeal.primeCompl f_map :=
    { map_units := hloc_span.map_units
      surj := fun y ↦ by
        obtain ⟨⟨m, s⟩, hm⟩ := hloc_span.surj y
        refine ⟨⟨eSec.symm m, s⟩, ?_⟩
        change s • y = codiffToSpan R B Y.functionField S.functionField A (eSec (eSec.symm m))
        rw [eSec.apply_symm_apply]
        exact hm
      exists_of_eq := fun {a b} hab ↦ by
        obtain ⟨c, hc⟩ := hloc_span.exists_of_eq (x₁ := eSec a) (x₂ := eSec b) hab
        refine ⟨c, eSec.injective ?_⟩
        simpa only [Submonoid.smul_def, map_smul] using hc }
  let e_stalk_Mloc_B : ((relDualSheaf π).presheaf.stalk x) ≃ₗ[B] M_loc :=
    IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
      ((relDualSheaf π).germₗ xW) f_map
  have _ : IsScalarTower B A ((relDualSheaf π).presheaf.stalk x) :=
    (relDualSheaf π).isScalarTower_sectionStalk xW
  let e_stalk_Mloc : ((relDualSheaf π).presheaf.stalk x) ≃ₗ[A] M_loc :=
    { e_stalk_Mloc_B.toAddEquiv with
      map_smul' := fun a v ↦ by
        obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
        obtain ⟨u, hu⟩ := IsLocalization.map_units A s
        have hs : algebraMap B A s * IsLocalization.mk' A b s = algebraMap B A b :=
          IsLocalization.mk'_spec' A b s
        have hmul : (u : A) • e_stalk_Mloc_B (IsLocalization.mk' A b s • v) =
            (u : A) • (IsLocalization.mk' A b s • e_stalk_Mloc_B v) := by
          rw [hu, algebraMap_smul, ← map_smul e_stalk_Mloc_B, ← algebraMap_smul A (s : B),
            ← mul_smul, hs, algebraMap_smul, map_smul e_stalk_Mloc_B, ← algebraMap_smul A b,
            ← hs, mul_smul]
        change e_stalk_Mloc_B (IsLocalization.mk' A b s • v) =
          IsLocalization.mk' A b s • e_stalk_Mloc_B v
        simpa using congrArg ((u⁻¹ : Aˣ).1 • ·) hmul }
  obtain ⟨b⟩ := nonempty_basis_fin_one_codiff_atPrime (R := R) (B := B)
    (F := Y.functionField) (E := S.functionField) (Rq := Rq) (A := A)
    hinj p.asIdeal q.asIdeal hcomap hdimRq
  exact ⟨b.map e_stalk_Mloc.symm⟩

/-- **Invertibility of `ω_{S/Y}`**: for a finite surjective morphism `π : S ⟶ Y` between regular
integral locally Noetherian `K`-schemes with `CharZero K` and `dim Y ≤ 2`, the relative dualizing
sheaf `ω_{S/Y}` is invertible on `S`. -/
theorem isInvertible_relDualSheaf [IsFinite π] {K : Type u} [Field K] [CharZero K]
    [Y.Over (Spec (.of K))] [TauCeti.AlgebraicGeometry.IsRegular S]
    [TauCeti.AlgebraicGeometry.IsRegular Y] (hdimY : topologicalKrullDim Y ≤ (2 : WithBot ℕ∞)) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S (relDualSheaf π) := by
  have _ : (relDualSheaf π).IsFinitePresentation := isFinitePresentation_relDualSheaf (K := K) π
  have hloc : ∀ x : S, ∃ U : S.Opens, x ∈ U ∧
      Nonempty (_root_.SheafOfModules.unit U.toScheme.ringCatSheaf ≅
        (relDualSheaf π).restrict U.ι) := by
    intro x
    obtain ⟨U, hxU, ⟨e⟩⟩ :=
      (Scheme.Modules.nonempty_stalk_basis_iff_exists_restrict_iso_free (relDualSheaf π) x 1).mp
        (nonempty_stalk_basis_relDualSheaf (K := K) π hdimY x)
    let eUnit : _root_.SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin 1)) ≅
        _root_.SheafOfModules.unit U.toScheme.ringCatSheaf :=
      coproductUniqueIso fun _ : ULift.{u} (Fin 1) ↦
        _root_.SheafOfModules.unit U.toScheme.ringCatSheaf
    exact ⟨U, hxU, ⟨eUnit.symm ≪≫ e.symm⟩⟩
  choose U hxU he using hloc
  refine TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mpr
    ⟨S, U, IsOpenCover.mk (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩), he⟩

/-- The relative dualizing sheaf `ω_{S/Y}` bundled as an `InvertibleSheaf S`. -/
def relDualInvertible [IsFinite π] {K : Type u} [Field K] [CharZero K]
    [Y.Over (Spec (.of K))] [TauCeti.AlgebraicGeometry.IsRegular S]
    [TauCeti.AlgebraicGeometry.IsRegular Y] (hdimY : topologicalKrullDim Y ≤ (2 : WithBot ℕ∞)) :
    InvertibleSheaf S :=
  ⟨relDualSheaf π, isInvertible_relDualSheaf (K := K) π hdimY⟩

@[simp]
lemma relDualInvertible_obj [IsFinite π] {K : Type u} [Field K] [CharZero K]
    [Y.Over (Spec (.of K))] [TauCeti.AlgebraicGeometry.IsRegular S]
    [TauCeti.AlgebraicGeometry.IsRegular Y] (hdimY : topologicalKrullDim Y ≤ (2 : WithBot ℕ∞)) :
    (relDualInvertible (K := K) π hdimY).obj = relDualSheaf π := rfl

private lemma trace_mem_stalk_range_of_mem_relDualSections [IsFinite π] {U : Y.Opens} [Nonempty U]
    (s : Γ(relDualSheaf π, π ⁻¹ᵁ U)) (y : Y) (hyU : y ∈ U) :
    relDualTraceFun π
        (@Scheme.rationalFunctionsEquiv S _ (π ⁻¹ᵁ U) (nonempty_preimage_of_surjective π) s.1) ∈
      (algebraMap (Y.presheaf.stalk y) Y.functionField).range := by
  classical
  let _ : Algebra Y.functionField S.functionField := functionFieldAlgebra π
  have hWne : Nonempty (π ⁻¹ᵁ U : S.Opens) := nonempty_preimage_of_surjective π
  let f : S.functionField := Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U) s.1
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  have _ : Nonempty V := ⟨⟨y, hyV⟩⟩
  have hW : IsAffineOpen (π ⁻¹ᵁ V) := hV.preimage π
  have _ : Nonempty (π ⁻¹ᵁ V : S.Opens) := nonempty_preimage_of_surjective π
  let R := Γ(Y, V)
  let B := Γ(S, π ⁻¹ᵁ V)
  let _ : Algebra R B := (π.app V).hom.toAlgebra
  have _ : Module.Finite R B := π.finite_app V hV
  have _ : IsDomain R := (Y.germToFunctionField_injective V).isDomain _
  have _ : IsDomain B := (S.germToFunctionField_injective (π ⁻¹ᵁ V)).isDomain _
  have _ : IsFractionRing R Y.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen Y V hV
  have _ : IsFractionRing B S.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen S (π ⁻¹ᵁ V) hW
  let _ : Algebra R S.functionField :=
    ((S.germToFunctionField (π ⁻¹ᵁ V)).hom.comp (π.app V).hom).toAlgebra
  have _ : IsScalarTower R B S.functionField :=
    .of_algebraMap_eq fun a ↦ by
      rw [algebraMap_functionField_eq S (π ⁻¹ᵁ V)]
      rfl
  have _ : IsScalarTower R Y.functionField S.functionField :=
    .of_algebraMap_eq fun a ↦ by
      rw [algebraMap_functionField_eq Y V]
      exact (ConcreteCategory.congr_hom (π.germToFunctionField_functionFieldMap V) a).symm
  have hinj : Function.Injective (algebraMap R B) := by
    change Function.Injective (π.app V)
    have h := π.appLE_injective_of_isDominant V (π ⁻¹ᵁ V) le_rfl
    simpa [Scheme.Hom.appLE_eq_app] using h
  let q := hV.primeIdealOf ⟨y, hyV⟩
  let Rq := Y.presheaf.stalk y
  let _ : Algebra R Rq := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hyV⟩
  have _ : IsLocalization.AtPrime Rq q.asIdeal := hV.isLocalization_stalk ⟨y, hyV⟩
  have _ : IsScalarTower R Rq Y.functionField :=
    AlgebraicGeometry.functionField_isScalarTower Y V ⟨y, hyV⟩
  let Sq : Submonoid R := q.asIdeal.primeCompl
  let SqB : Submonoid B := Sq.map (algebraMap R B)
  let Bq := Localization SqB
  have hSq_le : Sq ≤ SqB.comap (algebraMap R B) := fun r hr ↦ ⟨r, hr, rfl⟩
  let _ : Algebra Rq Bq :=
    (IsLocalization.map (M := Sq) (T := SqB) Bq (algebraMap R B) hSq_le : Rq →+* Bq).toAlgebra
  have _ : IsScalarTower R Rq Bq :=
    .of_algebraMap_eq fun r ↦ (IsLocalization.map_eq (T := SqB) hSq_le r).symm
  have _ : IsScalarTower R B Bq :=
    .of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R Rq Bq]
      exact IsLocalization.map_eq (T := SqB) hSq_le r
  have hSqB_nzd : SqB ≤ nonZeroDivisors B := by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff (algebraMap R B) hinj).mpr (fun h0 ↦ hr (h0 ▸ q.asIdeal.zero_mem)))
  let _ : Algebra Bq S.functionField :=
    (IsLocalization.lift (M := SqB) (g := algebraMap B S.functionField)
      (fun ⟨z, hz⟩ ↦ Ne.isUnit ((map_ne_zero_iff (algebraMap B S.functionField)
        (IsFractionRing.injective B S.functionField)).mpr
        (nonZeroDivisors.ne_zero (hSqB_nzd hz))))).toAlgebra
  have _ : IsScalarTower B Bq S.functionField :=
    .of_algebraMap_eq fun b ↦ (IsLocalization.lift_eq _ b).symm
  have _ : Module.Finite Rq Bq := by
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := B)
    refine Module.Finite.of_fg_top ⟨T.image (algebraMap B Bq), eq_top_iff.mpr fun z _ ↦ ?_⟩
    obtain ⟨⟨b, ⟨_, r, hr, rfl⟩⟩, hbr⟩ := IsLocalization.surj SqB z
    dsimp only at hbr
    obtain ⟨u, hu⟩ := IsLocalization.map_units Rq (⟨r, hr⟩ : Sq)
    have hz : z = (u⁻¹ : Rqˣ).1 • algebraMap B Bq b := by
      rw [Algebra.smul_def]
      have hru : IsUnit (algebraMap Rq Bq (u : Rq)) := u.isUnit.map (algebraMap Rq Bq)
      apply hru.mul_left_cancel
      rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, hu,
        ← IsScalarTower.algebraMap_apply R Rq Bq, IsScalarTower.algebraMap_apply R B Bq,
        mul_comm, hbr]
    rw [hz]
    refine Submodule.smul_mem _ _ ?_
    have hb : b ∈ Submodule.span R (T : Set B) := by rw [hT]; trivial
    clear hbr hz
    induction hb using Submodule.span_induction with
    | mem w hw =>
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add w₁ w₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c w _ ih =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R B Bq,
        IsScalarTower.algebraMap_apply R Rq Bq, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ih
  have _ : Algebra.IsIntegral Rq Bq := Algebra.IsIntegral.of_finite Rq Bq
  let M_q := codiffSubmodule Rq Bq Y.functionField S.functionField
  let J : Ideal Bq :=
    { carrier := {a | algebraMap Bq S.functionField a * f ∈ M_q}
      zero_mem' := by simp [M_q]
      add_mem' := fun {a₁ a₂} ha₁ ha₂ ↦ by
        change algebraMap Bq S.functionField (a₁ + a₂) * f ∈ M_q
        rw [map_add, add_mul]
        exact M_q.add_mem ha₁ ha₂
      smul_mem' := fun c {a} ha ↦ by
        change algebraMap Bq S.functionField (c * a) * f ∈ M_q
        rw [map_mul, mul_assoc]
        exact M_q.smul_mem c ha }
  have hJtop : J = ⊤ := by
    by_contra hneJ
    obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal J hneJ
    have hPRq_max : (P.comap (algebraMap Rq Bq)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap Rq Bq)
        (Algebra.IsIntegral.isIntegral (R := Rq)) P
    have hPRq_eq : P.comap (algebraMap Rq Bq) = IsLocalRing.maximalIdeal Rq :=
      IsLocalRing.eq_maximalIdeal hPRq_max
    let p_id : Ideal B := P.comap (algebraMap B Bq)
    have hp_prime : p_id.IsPrime := Ideal.IsPrime.comap (algebraMap B Bq)
    let p_spec : PrimeSpectrum B := ⟨p_id, hp_prime⟩
    let x : S := hW.fromSpec p_spec
    have hxW : x ∈ π ⁻¹ᵁ V := hW.opensRange_fromSpec ▸ Set.mem_range_self p_spec
    have hprim_x : hW.primeIdealOf ⟨x, hxW⟩ = p_spec := by
      have _ : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
      apply hW.fromSpec.isOpenEmbedding.injective
      rw [hW.fromSpec_primeIdealOf ⟨x, hxW⟩]
    have hcomap_x : p_id.comap (algebraMap R B) = q.asIdeal := by
      calc p_id.comap (algebraMap R B)
          = P.comap ((algebraMap B Bq).comp (algebraMap R B)) := rfl
        _ = P.comap ((algebraMap Rq Bq).comp (algebraMap R Rq)) := by
              congr 1; ext r
              change algebraMap B Bq (algebraMap R B r) = algebraMap Rq Bq (algebraMap R Rq r)
              rw [← IsScalarTower.algebraMap_apply R B Bq, ← IsScalarTower.algebraMap_apply R Rq Bq]
        _ = (P.comap (algebraMap Rq Bq)).comap (algebraMap R Rq) := rfl
        _ = (IsLocalRing.maximalIdeal Rq).comap (algebraMap R Rq) := by rw [hPRq_eq]
        _ = q.asIdeal := IsLocalization.AtPrime.under_maximalIdeal Rq q.asIdeal
    have hπx : π x = y := by
      have hq_eq : hV.primeIdealOf ⟨π x, hxW⟩ = q := by
        apply PrimeSpectrum.ext
        have hc := congrArg PrimeSpectrum.asIdeal
          (IsAffineOpen.comap_primeIdealOf_appLE V hV (π ⁻¹ᵁ V) hW le_rfl hxW)
        rw [hprim_x] at hc
        have hc' : p_id.comap (π.app V).hom = (hV.primeIdealOf ⟨π x, hxW⟩).asIdeal := by
          simpa [Scheme.Hom.appLE_eq_app] using hc
        exact hc'.symm.trans hcomap_x
      have h1 := hV.fromSpec_primeIdealOf ⟨π x, hxW⟩
      have h2 := hV.fromSpec_primeIdealOf ⟨y, hyV⟩
      rw [hq_eq] at h1
      exact h1.symm.trans h2
    have hxU : x ∈ π ⁻¹ᵁ U := by change π x ∈ U; rwa [hπx]
    obtain ⟨h, t, hh, htu, hteq⟩ :=
      (isMemRelDualAt_iff_of_isAffineOpen π hV hxW).mp (s.2 x hxU)
    have ht_notp : t ∉ p_id := by
      have hmem := (Scheme.mem_basicOpen S t x hxW).mpr htu
      have hnot := (hW.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxW⟩ t).mp hmem
      rwa [hprim_x] at hnot
    have htJ : algebraMap B Bq t ∈ J := by
      change algebraMap Bq S.functionField (algebraMap B Bq t) * f ∈ M_q
      rw [← IsScalarTower.algebraMap_apply B Bq S.functionField,
        algebraMap_functionField_eq S (π ⁻¹ᵁ V), hteq]
      refine (mem_codiff_localization_iff (R := R) (B := B) (F := Y.functionField)
        (E := S.functionField) (R' := Rq) (B' := Bq) Sq h).mpr
        ⟨1, Sq.one_mem, fun b ↦ ?_⟩
      rw [map_one, one_mul, algebraMap_functionField_eq S (π ⁻¹ᵁ V)]
      obtain ⟨y₀, hy₀⟩ := hh b
      exact ⟨y₀, by rw [algebraMap_functionField_eq Y V]; exact hy₀⟩
    exact ht_notp (hJP htJ)
  have h1J : (1 : Bq) ∈ J := hJtop.symm ▸ trivial
  have hf_Mq : f ∈ M_q := by simpa [J] using h1J
  have htr := hf_Mq (1 : Bq)
  simpa [relDualTraceFun] using htr

lemma exists_relDualTrace_section [IsFinite π] (U : Y.Opens)
    (s : Γ((Scheme.Modules.pushforward π).obj (relDualSheaf π), U)) :
    ∃ a : Γ(Y, U), ∀ hne : Nonempty U,
      @Scheme.germToFunctionField Y _ U hne a =
        relDualTraceFun π
          (@Scheme.rationalFunctionsEquiv S _ (π ⁻¹ᵁ U)
            (@nonempty_preimage_of_surjective S Y π _ U hne) s.1) := by
  rcases (U : Set Y).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, fun ⟨⟨y, hy⟩⟩ ↦ (hemp.subset hy).elim⟩
  · have _ : Nonempty U := hne.to_subtype
    obtain ⟨a, ha⟩ :=
      TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range
        (X := Y) (U := U) (fun y hy ↦ trace_mem_stalk_range_of_mem_relDualSections π s y hy)
    exact ⟨a, fun _ ↦ ha⟩

/-- Component of the trace morphism on sections over an open `U ⊆ Y`. -/
def relDualTraceApp [IsFinite π] (U : Y.Opens)
    (s : Γ((Scheme.Modules.pushforward π).obj (relDualSheaf π), U)) : Γ(Y, U) :=
  Classical.choose (exists_relDualTrace_section π U s)

lemma relDualTraceApp_germToFunctionField [IsFinite π] (U : Y.Opens) [Nonempty U]
    (s : Γ((Scheme.Modules.pushforward π).obj (relDualSheaf π), U)) :
    Y.germToFunctionField U (relDualTraceApp π U s) =
      relDualTraceFun π
        (@Scheme.rationalFunctionsEquiv S _ (π ⁻¹ᵁ U) (nonempty_preimage_of_surjective π) s.1) :=
  Classical.choose_spec (exists_relDualTrace_section π U s) ‹_›

private lemma eq_of_germToFunctionField_eq {U : Y.Opens} {a b : Γ(Y, U)}
    (h : ∀ [Nonempty U], Y.germToFunctionField U a = Y.germToFunctionField U b) :
    a = b := by
  rcases (U : Set Y).eq_empty_or_nonempty with hemp | hne
  · have hbot : U = ⊥ := SetLike.ext' hemp
    exact (CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty hbot)).elim _ _
  · have _ : Nonempty U := hne.to_subtype
    exact Y.germToFunctionField_injective U h

lemma relDualTraceApp_zero [IsFinite π] (U : Y.Opens) :
    relDualTraceApp π U 0 = 0 := by
  refine eq_of_germToFunctionField_eq fun [Nonempty U] ↦ ?_
  have _ : Nonempty (π ⁻¹ᵁ U : S.Opens) := nonempty_preimage_of_surjective π
  rw [relDualTraceApp_germToFunctionField, map_zero]
  change relDualTraceFun π (Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U) 0) = 0
  rw [map_zero, relDualTraceFun_zero]

lemma relDualTraceApp_add [IsFinite π] (U : Y.Opens)
    (s₁ s₂ : Γ((Scheme.Modules.pushforward π).obj (relDualSheaf π), U)) :
    relDualTraceApp π U (s₁ + s₂) = relDualTraceApp π U s₁ + relDualTraceApp π U s₂ := by
  refine eq_of_germToFunctionField_eq fun [Nonempty U] ↦ ?_
  have _ : Nonempty (π ⁻¹ᵁ U : S.Opens) := nonempty_preimage_of_surjective π
  rw [relDualTraceApp_germToFunctionField, map_add,
    relDualTraceApp_germToFunctionField, relDualTraceApp_germToFunctionField,
    ← relDualTraceFun_add]
  congr 1
  exact (Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U)).map_add s₁.1 s₂.1

lemma relDualTraceApp_res [IsFinite π] {U V : Y.Opens} (hVU : V ≤ U)
    (s : Γ((Scheme.Modules.pushforward π).obj (relDualSheaf π), U)) :
    relDualTraceApp π V
        (((Scheme.Modules.pushforward π).obj (relDualSheaf π)).presheaf.map (homOfLE hVU).op s) =
      Y.presheaf.map (homOfLE hVU).op (relDualTraceApp π U s) := by
  refine eq_of_germToFunctionField_eq fun [Nonempty V] ↦ ?_
  have _ : Nonempty U := by
    obtain ⟨y, hy⟩ := ‹Nonempty V›
    exact ⟨⟨y, hVU hy⟩⟩
  have _ : Nonempty (π ⁻¹ᵁ V : S.Opens) := nonempty_preimage_of_surjective π
  have _ : Nonempty (π ⁻¹ᵁ U : S.Opens) := nonempty_preimage_of_surjective π
  rw [relDualTraceApp_germToFunctionField,
    Y.presheaf.germ_res_apply (homOfLE hVU) (genericPoint Y) (Scheme.genericPoint_mem V),
    relDualTraceApp_germToFunctionField]
  congr 1
  exact Scheme.rationalFunctionsEquiv_map ((Opens.map π.base).map (homOfLE hVU)) s.1

lemma relDualTraceApp_smul [IsFinite π] (U : Y.Opens) (r : Γ(Y, U))
    (s : Γ((Scheme.Modules.pushforward π).obj (relDualSheaf π), U)) :
    relDualTraceApp π U (r • s) = r * relDualTraceApp π U s := by
  refine eq_of_germToFunctionField_eq fun [Nonempty U] ↦ ?_
  have _ : Nonempty (π ⁻¹ᵁ U : S.Opens) := nonempty_preimage_of_surjective π
  rw [relDualTraceApp_germToFunctionField, map_mul, relDualTraceApp_germToFunctionField,
    ← relDualTraceFun_mul_map]
  congr 1
  have h1 : Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U) (r • s).1 =
      π.app U r • Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U) s.1 :=
    (Scheme.rationalFunctionsEquiv (π ⁻¹ᵁ U)).map_smul (π.app U r) s.1
  rw [h1, Algebra.smul_def, algebraMap_functionField_eq S (π ⁻¹ᵁ U)]
  congr 1
  exact (ConcreteCategory.congr_hom (π.germToFunctionField_functionFieldMap U) r).symm

/-- The canonical trace morphism `relDualTrace π : π_* ω_{S/Y} ⟶ 𝒪_Y`, characterized on every
nonempty open `U ⊆ Y` by `Algebra.trace K(Y) K(S)`. -/
def relDualTrace [IsFinite π] :
    (Scheme.Modules.pushforward π).obj (relDualSheaf π) ⟶ 𝟙_ Y.Modules :=
  ⟨PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := relDualTraceApp π U.unop
          map_zero' := relDualTraceApp_zero π U.unop
          map_add' := relDualTraceApp_add π U.unop }
      naturality := fun {_ _} g ↦ by
        ext s
        exact relDualTraceApp_res π g.unop.le s }
    fun U r s ↦ relDualTraceApp_smul π U.unop r s⟩

/-- Compatibility of `relDualTrace π` with `relDualTraceFun π` (`Algebra.trace K(Y) K(S)`) on any
nonempty open `U ⊆ Y`. -/
lemma relDualTrace_app_germToFunctionField [IsFinite π] (U : Y.Opens) [Nonempty U]
    (s : Γ((Scheme.Modules.pushforward π).obj (relDualSheaf π), U)) :
    Y.germToFunctionField U ((relDualTrace π).app U s) =
      relDualTraceFun π
        (@Scheme.rationalFunctionsEquiv S _ (π ⁻¹ᵁ U) (nonempty_preimage_of_surjective π) s.1) :=
  relDualTraceApp_germToFunctionField π U s

end RelativeDualizingSheaf

end

end AlgebraicGeometry.K3Projective
