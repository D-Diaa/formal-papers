module

public import PaperLib.RingTheory.FinitisticDimension.RegularShift
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Localization.Away.Presentation

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
import TauCeti.RingTheory.QuotSMulTop

/-!
# Away-Localization Projective Bounds, Flat Gluing, and the Finitistic Flat Dimension Formula

This module establishes away-localization projective dimension bounds for arbitrary elements
(including zerodivisors), flat gluing between `T ⧸ Ideal.span {c}` and `Localization.Away c` for
`c`-regular modules, and exact formulas for `Ring.finitisticFlatDimension` of `T` and of formal
power series rings `R⟦X⟧`.

## Main declarations

* `ModuleCat.hasProjectiveDimensionLE_localizationAway_one`: for any commutative ring `T` and any
  element `c : T` (possibly a zerodivisor), `Shrink.{v} (Localization.Away c)` has projective
  dimension at most `1` as a `T`-module.
* `ModuleCat.hasProjectiveDimensionLE_restrictScalars_localizationAway_succ`,
  `ModuleCat.projectiveDimension_le_projectiveDimension_restrictScalars_localization`,
  `ModuleCat.projectiveDimension_restrictScalars_localizationAway_le`: for any `c : T` and any
  `Localization.Away c`-module `M`, `pd_{T_c} M ≤ pd_T M ≤ pd_{T_c} M + 1`.
* `Module.flat_iff_flat_quotient_and_flat_localizedModule_away`: flat gluing — if `c` is regular on
  both `T` and `L`, then `L` is flat over `T` if and only if
  `L ⧸ Ideal.span {c} • ⊤` is flat over `T ⧸ Ideal.span {c}` and
  `LocalizedModule (Submonoid.powers c) L` is flat over `Localization.Away c`.
* `Ring.finitisticFlatDimension_eq_max_quotient_and_localizationAway`: for a regular nonunit `c` of
  `T`, `FFD(T) = FFD(T ⧸ Ideal.span {c}) + 1 ⊔ FFD(Localization.Away c)`.
* `Ring.finitisticFlatDimension_powerSeries`: for every commutative ring `R`,
  `FFD(R⟦X⟧) = FFD(R) + 1 ⊔ FFD(Localization.Away (PowerSeries.X : R⟦X⟧))`.
-/

@[expose] public section

universe v u

open CategoryTheory Ideal LinearMap Submodule TensorProduct
open scoped Pointwise PowerSeries

/-! ### Away-localization projective dimension bounds -/

section AwayLocalization

variable {T : Type u} [CommRing T]

/-- For ANY element `c : T` (even a zerodivisor!), `Localization.Away c` has projective dimension
at most `1` as a `T`-module (in any module universe `v` with `[Small.{v} T]`). -/
theorem ModuleCat.hasProjectiveDimensionLE_localizationAway_one [Small.{v} T] (c : T) :
    have : Small.{v} (Localization.Away c) := small_of_surjective Localization.mkHom_surjective
    HasProjectiveDimensionLE (ModuleCat.of T (Shrink.{v} (Localization.Away c))) 1 := by
  have : Small.{v} (Localization.Away c) := small_of_surjective Localization.mkHom_surjective
  have hU : HasProjectiveDimensionLE (ModuleCat.of T (Localization.Away c)) 1 := by
    have hS := TauCeti.awayPresentation_shortExact c
    have hX3 : HasProjectiveDimensionLT (TauCeti.awayPresentation c).X₃ 2 :=
      hS.hasProjectiveDimensionLT_X₃ 1
        (inferInstance : HasProjectiveDimensionLT (TauCeti.awayPresentation c).X₁ 1)
        (inferInstance : HasProjectiveDimensionLT (TauCeti.awayPresentation c).X₂ 2)
    simpa [TauCeti.awayPresentation_X₃] using hX3
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{u, v}
    (M := ModuleCat.of T (Localization.Away c))
    (N := ModuleCat.of T (Shrink.{v} (Localization.Away c)))
    (Shrink.linearEquiv.{v} T (Localization.Away c)).symm 1

/-- Any projective `Localization.Away c`-module has projective dimension at most `1` over `T`. -/
theorem ModuleCat.hasProjectiveDimensionLE_one_of_projective_localizationAway [Small.{v} T]
    (c : T) (P : Type v) [AddCommGroup P] [Module T P] [Module (Localization.Away c) P]
    [IsScalarTower T (Localization.Away c) P] [Module.Projective (Localization.Away c) P] :
    HasProjectiveDimensionLE (ModuleCat.of T P) 1 := by
  have : Small.{v} (Localization.Away c) := small_of_surjective Localization.mkHom_surjective
  -- Express `P` as a `Localization.Away c`-retract of `P →₀ Shrink.{v} (Localization.Away c)`,
  -- which sits in a short exact sequence of free `T`-modules via `TauCeti.awayPresentation c`.
  let U := Localization.Away c
  let eShU : Shrink.{v} U ≃ₗ[U] U := Shrink.linearEquiv.{v} U U
  let eShUT : Shrink.{v} U ≃ₗ[T] U := Shrink.linearEquiv.{v} T U
  have : IsScalarTower T U (Shrink.{v} U) :=
    ⟨fun t u x ↦ eShU.injective (by
      have h1 : eShU ((t • u) • x) = (t • u) • eShU x := map_smul eShU (t • u) x
      have h2 : eShU (t • (u • x)) = t • eShU (u • x) := map_smul eShUT t (u • x)
      have h3 : eShU (u • x) = u • eShU x := map_smul eShU u x
      rw [h1, h2, h3, smul_assoc])⟩
  let F : Type v := P →₀ Shrink.{v} U
  let p : F →ₗ[U] P :=
    (Finsupp.linearCombination U _root_.id).comp (Finsupp.mapRange.linearEquiv eShU).toLinearMap
  have hp : Function.Surjective p := fun x ↦ by
    obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective U Function.surjective_id x
    exact ⟨(Finsupp.mapRange.linearEquiv eShU).symm y, by
      change Finsupp.linearCombination U _root_.id
        ((Finsupp.mapRange.linearEquiv eShU) ((Finsupp.mapRange.linearEquiv eShU).symm y)) = x
      rw [LinearEquiv.apply_symm_apply, hy]⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hp
  -- Show `P →₀ Shrink.{v} U` has `pd_T ≤ 1` via `0 → (P →₀ T[X]) → (P →₀ T[X]) → (P →₀ U) → 0`.
  have : Small.{v} (Polynomial T) :=
    small_of_injective (f := fun q : Polynomial T ↦ (q.coeff : ℕ → T)) fun _ _ h ↦ by
      ext n; exact congrFun h n
  let G : Type v := P →₀ Shrink.{v} (Polynomial T)
  let eShP : Shrink.{v} (Polynomial T) ≃ₗ[T] Polynomial T :=
    Shrink.linearEquiv.{v} T (Polynomial T)
  let f₀ : Polynomial T →ₗ[T] Polynomial T :=
    LinearMap.mulLeft T (Polynomial.C c * Polynomial.X - 1)
  let g₀ : Polynomial T →ₗ[T] U :=
    (Localization.awayEquivAdjoin c).symm.toLinearMap ∘ₗ
      (Ideal.Quotient.mkₐ T (Ideal.span {Polynomial.C c * Polynomial.X - 1})).toLinearMap
  have hf₀_inj : Function.Injective f₀ := Polynomial.mulLeft_C_mul_X_sub_one_injective T c
  have hg₀_surj : Function.Surjective g₀ :=
    (Localization.awayEquivAdjoin c).symm.surjective.comp (Ideal.Quotient.mkₐ_surjective T _)
  have hfg₀_ex : Function.Exact f₀ g₀ :=
    (Ideal.exact_mulLeft_mkₐ_span_singleton
      (Polynomial.C c * Polynomial.X - 1 : Polynomial T)).comp_injective
      _ (Localization.awayEquivAdjoin c).symm.injective (map_zero _)
  let f1 : Shrink.{v} (Polynomial T) →ₗ[T] Shrink.{v} (Polynomial T) :=
    eShP.symm.toLinearMap.comp (f₀.comp eShP.toLinearMap)
  let g1 : Shrink.{v} (Polynomial T) →ₗ[T] Shrink.{v} U :=
    eShUT.symm.toLinearMap.comp (g₀.comp eShP.toLinearMap)
  let fF : G →ₗ[T] G := Finsupp.mapRange.linearMap f1
  let gF : G →ₗ[T] F := Finsupp.mapRange.linearMap g1
  have hfF_inj : Function.Injective fF :=
    Finsupp.mapRange_injective f1 (map_zero f1)
      (eShP.symm.injective.comp (hf₀_inj.comp eShP.injective))
  have hgF_surj : Function.Surjective gF :=
    Finsupp.mapRange_surjective _ (map_zero g1)
      (eShUT.symm.surjective.comp (hg₀_surj.comp eShP.surjective))
  have hfgF_ex : Function.Exact fF gF := fun y ↦ by
    simp only [Set.mem_range]
    constructor
    · intro hy
      have hcoord : ∀ a : P, ∃ z : Shrink.{v} (Polynomial T), f1 z = y a := fun a ↦ by
        have hya : g1 (y a) = 0 := by
          have h := Finsupp.ext_iff.mp hy a
          exact h
        have hya' : g₀ (eShP (y a)) = 0 := eShUT.symm.injective (by simpa [g1] using hya)
        obtain ⟨z₀, hz₀⟩ := (hfg₀_ex _).mp hya'
        exact ⟨eShP.symm z₀, by simp [f1, hz₀]⟩
      classical
      choose z hz using hcoord
      refine ⟨Finsupp.onFinset y.support (fun a ↦ if a ∈ y.support then z a else 0)
        (fun a ha ↦ by by_contra hna; simp [hna] at ha), ?_⟩
      apply Finsupp.ext
      intro a
      change f1 (if a ∈ y.support then z a else 0) = y a
      by_cases ha : a ∈ y.support
      · simp [ha, hz a]
      · simp [ha, Finsupp.notMem_support_iff.mp ha]
    · rintro ⟨x, rfl⟩
      apply Finsupp.ext
      intro a
      change g1 (f1 (x a)) = 0
      have h0 : g₀ (f₀ (eShP (x a))) = 0 := hfg₀_ex.apply_apply_eq_zero (eShP (x a))
      simp [f1, g1, h0]
  have hGproj : Module.Projective T G := by
    have : Module.Projective T (Shrink.{v} (Polynomial T)) :=
      Module.Projective.of_equiv eShP.symm
    exact Module.Projective.of_equiv
      (Finsupp.mapRange.linearEquiv (α := P) eShP).symm
  have hS : (ModuleCat.shortComplexOfCompEqZero fF gF
      (LinearMap.ext fun x ↦ hfgF_ex.apply_apply_eq_zero x)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hfgF_ex hfF_inj hgF_surj
  have hG0 : HasProjectiveDimensionLT (ModuleCat.of T G) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := T) G).mp hGproj)
  have hF1 : HasProjectiveDimensionLE (ModuleCat.of T F) 1 :=
    hS.hasProjectiveDimensionLT_X₃ 1 hG0
      (hasProjectiveDimensionLT_of_ge (ModuleCat.of T G) 1 2 (by omega))
  have hRet : Retract (ModuleCat.of T P) (ModuleCat.of T F) :=
    Retract.mk (ModuleCat.ofHom (σ.restrictScalars T)) (ModuleCat.ofHom (p.restrictScalars T))
      (by ext x; exact LinearMap.congr_fun hσ x)
  exact hRet.hasProjectiveDimensionLT 2

/-- **Away-localization projective dimension upper bound**: for any element `c : T` (even a
zerodivisor) and any `Localization.Away c`-module `M`, if `pd_{T_c} M ≤ n` then `pd_T M ≤ n + 1`. -/
theorem ModuleCat.hasProjectiveDimensionLE_restrictScalars_localizationAway_succ [Small.{v} T]
    (c : T) (n : ℕ) (M : Type v) [AddCommGroup M] [Module T M] [Module (Localization.Away c) M]
    [IsScalarTower T (Localization.Away c) M]
    (hM : HasProjectiveDimensionLE (ModuleCat.of (Localization.Away c) M) n) :
    HasProjectiveDimensionLE (ModuleCat.of T M) (n + 1) := by
  let U := Localization.Away c
  have : Small.{v} U := small_of_surjective Localization.mkHom_surjective
  let eShU0 : Shrink.{v} U ≃ₗ[U] U := Shrink.linearEquiv.{v} U U
  let eShUT0 : Shrink.{v} U ≃ₗ[T] U := Shrink.linearEquiv.{v} T U
  have : IsScalarTower T U (Shrink.{v} U) :=
    ⟨fun t u x ↦ eShU0.injective (by
      have h1 : eShU0 ((t • u) • x) = (t • u) • eShU0 x := map_smul eShU0 (t • u) x
      have h2 : eShU0 (t • (u • x)) = t • eShU0 (u • x) := map_smul eShUT0 t (u • x)
      have h3 : eShU0 (u • x) = u • eShU0 x := map_smul eShU0 u x
      rw [h1, h2, h3, smul_assoc])⟩
  induction n generalizing M with
  | zero =>
    have : Module.Projective U M :=
      (IsProjective.iff_projective (R := U) M).mpr
        (projective_iff_hasProjectiveDimensionLT_one.mpr hM)
    exact ModuleCat.hasProjectiveDimensionLE_one_of_projective_localizationAway c M
  | succ n ih =>
    let P : Type v := M →₀ Shrink.{v} U
    let eShU : Shrink.{v} U ≃ₗ[U] U := Shrink.linearEquiv.{v} U U
    let p : P →ₗ[U] M :=
      (Finsupp.linearCombination U _root_.id).comp (Finsupp.mapRange.linearEquiv eShU).toLinearMap
    have hp : Function.Surjective p := fun m ↦ by
      obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective U Function.surjective_id m
      exact ⟨(Finsupp.mapRange.linearEquiv eShU).symm y, by
        change Finsupp.linearCombination U _root_.id
          ((Finsupp.mapRange.linearEquiv eShU) ((Finsupp.mapRange.linearEquiv eShU).symm y)) = m
        rw [LinearEquiv.apply_symm_apply, hy]⟩
    have hPproj : Module.Projective U P :=
      Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv eShU).symm
    have hker : HasProjectiveDimensionLE (ModuleCat.of U (LinearMap.ker p)) n :=
      (p.hasProjectiveDimensionLE_succ_iff_ker hp n).mp hM
    have hP1 : HasProjectiveDimensionLE (ModuleCat.of T P) 1 :=
      ModuleCat.hasProjectiveDimensionLE_one_of_projective_localizationAway c P
    have hkerT : HasProjectiveDimensionLE (ModuleCat.of T (LinearMap.ker p)) (n + 1) := ih _ hker
    let iT : LinearMap.ker p →ₗ[T] P := (LinearMap.ker p).subtype.restrictScalars T
    let pT : P →ₗ[T] M := p.restrictScalars T
    have hS : (ModuleCat.shortComplexOfCompEqZero iT pT (LinearMap.ext fun k ↦ k.2)).ShortExact :=
      ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_ker_map p)
        (Submodule.injective_subtype _) hp
    exact hS.hasProjectiveDimensionLT_X₃ (n + 2) hkerT
      (hasProjectiveDimensionLT_of_ge _ 2 (n + 3) (by omega))

/-- **Localization lower bound for projective dimension**: for any submonoid `S : Submonoid T` and
any `Localization S`-module `M`, `pd_{S⁻¹T} M ≤ pd_T M`. -/
theorem ModuleCat.projectiveDimension_le_projectiveDimension_restrictScalars_localization
    [Small.{v} T] (S : Submonoid T) (M : Type v) [AddCommGroup M] [Module T M]
    [Module (Localization S) M] [IsScalarTower T (Localization S) M] :
    projectiveDimension (ModuleCat.of (Localization S) M) ≤
      projectiveDimension (ModuleCat.of T M) := by
  have : Small.{v} (Localization S) := small_of_surjective Localization.mkHom_surjective
  have : IsLocalizedModule S (LinearMap.id : M →ₗ[T] M) :=
    isLocalizedModule_id S M (Localization S)
  let eLoc : LocalizedModule S M ≃ₗ[Localization S] M :=
    (IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S M)
      (LinearMap.id : M →ₗ[T] M)).extendScalarsOfIsLocalization S (Localization S)
  refine le_of_forall_ge fun d hd ↦ ?_
  cases d with
  | bot =>
    have hsub : Subsingleton M :=
      ModuleCat.isZero_iff_subsingleton.mp
        ((projectiveDimension_eq_bot_iff _).mp (le_bot_iff.mp hd))
    exact ((projectiveDimension_eq_bot_iff _).mpr (ModuleCat.isZero_iff_subsingleton.mpr hsub)).le
  | coe d' =>
    cases d' with
    | top => simp
    | coe n =>
      have hcast : ((n : ℕ∞) : WithBot ℕ∞) = (n : WithBot ℕ∞) := rfl
      rw [hcast, projectiveDimension_le_iff] at hd ⊢
      have hLoc : HasProjectiveDimensionLE ((ModuleCat.of T M).localizedModule S) n :=
        ModuleCat.localizedModule_hasProjectiveDimensionLE n S (ModuleCat.of T M)
      have : Small.{v} (LocalizedModule S M) :=
        small_of_surjective (IsLocalizedModule.mk'_surjective S (LocalizedModule.mkLinearMap S M))
      exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{v, v}
        (M := (ModuleCat.of T M).localizedModule S)
        (N := ModuleCat.of (Localization S) M)
        ((Shrink.linearEquiv.{v} (Localization S) (LocalizedModule S M)).trans eLoc) n

/-- **Away-localization projective dimension upper bound**: for any `c : T` (even a zerodivisor)
and any `Localization.Away c`-module `M`, `pd_T M ≤ pd_{T_c} M + 1`. -/
theorem ModuleCat.projectiveDimension_restrictScalars_localizationAway_le [Small.{v} T]
    (c : T) (M : Type v) [AddCommGroup M] [Module T M] [Module (Localization.Away c) M]
    [IsScalarTower T (Localization.Away c) M] :
    projectiveDimension (ModuleCat.of T M) ≤
      projectiveDimension (ModuleCat.of (Localization.Away c) M) + 1 := by
  cases hpd : projectiveDimension (ModuleCat.of (Localization.Away c) M) with
  | bot =>
    have hsub : Subsingleton M :=
      ModuleCat.isZero_iff_subsingleton.mp ((projectiveDimension_eq_bot_iff _).mp hpd)
    rw [(projectiveDimension_eq_bot_iff _).mpr (ModuleCat.isZero_iff_subsingleton.mpr hsub)]
    exact bot_le
  | coe x =>
    cases x with
    | top => simp
    | coe n =>
      have hcast : ((n : ℕ∞) : WithBot ℕ∞) = (n : WithBot ℕ∞) := rfl
      have hn : HasProjectiveDimensionLE (ModuleCat.of (Localization.Away c) M) n :=
        (projectiveDimension_le_iff _ n).mp (hcast ▸ hpd.le)
      exact (projectiveDimension_le_iff _ (n + 1)).mpr
        (ModuleCat.hasProjectiveDimensionLE_restrictScalars_localizationAway_succ c n M hn)

end AwayLocalization

/-! ### Flat gluing and finitistic flat dimension formula -/

section FlatGluing

variable {T : Type u} [CommRing T] {c : T}

/-- **Flat gluing**: if `c ∈ nonZeroDivisors T` is regular on a `T`-module `L`, then `L` is flat
over `T` if and only if `L ⧸ Ideal.span {c} • ⊤` is flat over `T ⧸ Ideal.span {c}` and
`LocalizedModule (Submonoid.powers c) L` is flat over `Localization.Away c`. -/
theorem Module.flat_iff_flat_quotient_and_flat_localizedModule_away (hc : c ∈ nonZeroDivisors T)
    {L : Type v} [AddCommGroup L] [Module T L] (hLreg : IsSMulRegular L c) :
    Module.Flat T L ↔
      Module.Flat (T ⧸ Ideal.span {c}) (L ⧸ Ideal.span {c} • (⊤ : Submodule T L)) ∧
      Module.Flat (Localization.Away c) (LocalizedModule (Submonoid.powers c) L) := by
  let I : Ideal T := Ideal.span {c}
  let S : Submonoid T := Submonoid.powers c
  let U := Localization.Away c
  constructor
  · intro hFlat
    exact ⟨Module.Flat.quotient_smul_top I, Module.Flat.localizedModule S⟩
  · rintro ⟨hFlatQ, hFlatLoc⟩
    -- Prove `L` is flat over `T` via `Module.Flat.iff_rTensor_injective'`: for every ideal `J`,
    -- `J.subtype.rTensor L` is injective.
    rw [Module.Flat.iff_rTensor_injective']
    intro J
    rw [injective_iff_map_eq_zero]
    intro t ht
    -- Step 1: `t` maps to `0` after localizing away from `c` (`LocalizedModule S (J ⊗ L)`).
    -- Identify `U ⊗[T] (J ⊗[T] L) ≃ (U ⊗[T] J) ⊗[U] (U ⊗[T] L)` where `U ⊗ L ≃ L_c` is `U`-flat,
    -- and `U ⊗ J → U ⊗ T` is injective (since `U` is `T`-flat).
    have hUflat : Module.Flat T U := IsLocalization.flat U S
    have hULflat : Module.Flat U (U ⊗[T] L) :=
      Module.Flat.of_linearEquiv
        ((isLocalizedModule_iff_isBaseChange S U (LocalizedModule.mkLinearMap S L)).mp
          (localizedModuleIsLocalizedModule S)).equiv
    have hJ_U_inj : Function.Injective (J.subtype.baseChange U) :=
      Module.Flat.lTensor_preserves_injective_linearMap J.subtype (Submodule.injective_subtype J)
    -- Map `t` into `(U ⊗ J) ⊗[U] (U ⊗ L)` via `1 ⊗ t`.
    let eJL : U ⊗[T] (J ⊗[T] L) ≃ₗ[U] (U ⊗[T] J) ⊗[U] (U ⊗[T] L) :=
      (AlgebraTensorModule.assoc T T U U J L).symm.trans
        (AlgebraTensorModule.cancelBaseChange T U U (U ⊗[T] J) L).symm
    let eTL : U ⊗[T] (T ⊗[T] L) ≃ₗ[U] (U ⊗[T] T) ⊗[U] (U ⊗[T] L) :=
      (AlgebraTensorModule.assoc T T U U T L).symm.trans
        (AlgebraTensorModule.cancelBaseChange T U U (U ⊗[T] T) L).symm
    have hsq : ∀ z : U ⊗[T] (J ⊗[T] L),
        eTL ((J.subtype.rTensor L).baseChange U z) =
          ((J.subtype.baseChange U).rTensor (U ⊗[T] L)) (eJL z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul u jl =>
        induction jl using TensorProduct.inductionOn with
        | tmul j l =>
          simp only [eJL, eTL, LinearEquiv.trans_apply, LinearMap.baseChange_tmul, rTensor_tmul]
          rfl
        | add a b ha hb =>
          rw [tmul_add, map_add, map_add, map_add, map_add, ha, hb]
      | add a b ha hb => simp [map_add, ha, hb]
    have h1t : (1 : U) ⊗ₜ[T] t = 0 := by
      apply eJL.injective
      apply Module.Flat.rTensor_preserves_injective_linearMap (M := U ⊗[T] L)
        (J.subtype.baseChange U) hJ_U_inj
      rw [map_zero, ← hsq, LinearMap.baseChange_tmul, ht, tmul_zero, map_zero, map_zero]
    -- Since `U ⊗[T] (J ⊗[T] L) ≃ LocalizedModule S (J ⊗[T] L)`, `1 ⊗ t = 0` means `c ^ n • t = 0`
    -- for some `n : ℕ`.
    let eLocT : U ⊗[T] (J ⊗[T] L) ≃ₗ[U] LocalizedModule S (J ⊗[T] L) :=
      ((isLocalizedModule_iff_isBaseChange S U (LocalizedModule.mkLinearMap S (J ⊗[T] L))).mp
        (localizedModuleIsLocalizedModule S)).equiv
    have hmk0 : LocalizedModule.mk t (1 : S) = 0 := by
      have h0 : eLocT ((1 : U) ⊗ₜ[T] t) = 0 := by rw [h1t, map_zero]
      have h1 : eLocT ((1 : U) ⊗ₜ[T] t) = LocalizedModule.mk t (1 : S) := by
        simp [eLocT]
      rw [← h1]; exact h0
    rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hmk0
    obtain ⟨⟨s, hs⟩, hst⟩ := hmk0
    obtain ⟨n, rfl⟩ := hs
    simp only [one_smul, smul_zero] at hst
    -- Step 2: `c` is regular on `J ⊗[T] L`, because `I.subtype.rTensor L` is injective,
    -- `c • J ≤ J` has quotient killed by `I` (giving `(c • J) ⊗ L ↪ J ⊗ L`), and
    -- `J ≃ₗ[T] c • J` via `j ↦ c • j`.
    have hIinj : Function.Injective (I.subtype.rTensor L) :=
      hLreg.span_singleton_subtype_rTensor_injective
    have hTreg : IsSMulRegular T c := fun a b hab ↦
      sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hc).1 (a - b)
        (by rw [mul_sub]; exact sub_eq_zero.mpr (by simpa [smul_eq_mul] using hab)))
    have hJreg : IsSMulRegular J c := hTreg.submodule J
    let IJ : Submodule T J := I • (⊤ : Submodule T J)
    have hIJ_inj : Function.Injective (IJ.subtype.rTensor L) :=
      I.subtype_rTensor_injective_of_smul_top_le hIinj le_rfl
    let mulEquiv : J ≃ₗ[T] IJ :=
      LinearEquiv.ofBijective
        { toFun := fun j ↦ ⟨c • j, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self c)
            Submodule.mem_top⟩
          map_add' := fun a b ↦ Subtype.ext (smul_add c a b)
          map_smul' := fun r j ↦ Subtype.ext (smul_comm c r j) }
        ⟨fun a b h ↦ hJreg (congrArg Subtype.val h),
         fun ⟨y, hy⟩ ↦ by
          change y ∈ I • (⊤ : Submodule T J) at hy
          rw [Submodule.ideal_span_singleton_smul] at hy
          obtain ⟨j, _, hcj⟩ := (Submodule.mem_smul_pointwise_iff_exists y c ⊤).mp hy
          exact ⟨j, Subtype.ext hcj⟩⟩
    have hsmul_c_inj : Function.Injective (fun z : J ⊗[T] L ↦ c • z) := by
      have heq : (fun z : J ⊗[T] L ↦ c • z) =
          (IJ.subtype.rTensor L) ∘ (LinearEquiv.rTensor L mulEquiv) := by
        funext z
        induction z using TensorProduct.inductionOn with
        | tmul j l =>
          change c • (j ⊗ₜ[T] l) = (c • j) ⊗ₜ[T] l
          exact TensorProduct.smul_tmul' c j l
        | add x y hx hy => simp [smul_add, map_add, hx, hy]
      rw [heq]
      exact hIJ_inj.comp (LinearEquiv.rTensor L mulEquiv).injective
    have hRegJL : IsSMulRegular (J ⊗[T] L) c := hsmul_c_inj
    exact (hRegJL.pow n).right_eq_zero_of_smul hst

/-- **Finitistic flat dimension formula for a regular nonunit**: for any regular nonunit `c` of a
commutative ring `T`,
`FFD(T) = FFD(T ⧸ Ideal.span {c}) + 1 ⊔ FFD(Localization.Away c)`. -/
theorem Ring.finitisticFlatDimension_eq_max_quotient_and_localizationAway [Small.{v} T]
    (hc : c ∈ nonZeroDivisors T) (hcu : ¬ IsUnit c) :
    Ring.finitisticFlatDimension.{v} T =
      (Ring.finitisticFlatDimension.{v} (T ⧸ Ideal.span {c}) + 1) ⊔
        Ring.finitisticFlatDimension.{v} (Localization.Away c) := by
  let I : Ideal T := Ideal.span {c}
  let S : Submonoid T := Submonoid.powers c
  let U := Localization.Away c
  have : Small.{v} (T ⧸ I) := small_of_surjective Ideal.Quotient.mk_surjective
  have : Small.{v} U := small_of_surjective Localization.mkHom_surjective
  have hLowerQ : Ring.finitisticFlatDimension.{v} (T ⧸ I) + 1 ≤
      Ring.finitisticFlatDimension.{v} T :=
    Ring.finitisticFlatDimension_quotient_add_one_le hc hcu
  have hLowerLoc : Ring.finitisticFlatDimension.{v} U ≤ Ring.finitisticFlatDimension.{v} T := by
    refine iSup₂_le fun N hN ↦ ?_
    let : Module T N := Module.compHom N (algebraMap T U)
    have : IsScalarTower T U N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have heq : Module.flatDimension T N = Module.flatDimension U N :=
      Module.flatDimension_restrictScalars_localization S N
    rw [← heq] at hN ⊢
    exact Ring.flatDimension_le_finitisticFlatDimension (ModuleCat.of T N) hN
  refine le_antisymm ?_ (sup_le hLowerQ hLowerLoc)
  -- Upper bound: if the RHS is `⊤`, trivial; if it is finite `h : ℕ`, prove `FFD(T) ≤ h`.
  cases hRHS : (Ring.finitisticFlatDimension.{v} (T ⧸ I) + 1) ⊔
      Ring.finitisticFlatDimension.{v} U with
  | bot =>
    have hntQ : Nontrivial (T ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      hcu (Ideal.span_singleton_eq_top.mp htop)
    have h0Q : (0 : WithBot ℕ∞) ≤ Ring.finitisticFlatDimension.{v} (T ⧸ I) :=
      Ring.zero_le_finitisticFlatDimension (T ⧸ I)
    have h1Q : (1 : WithBot ℕ∞) ≤ Ring.finitisticFlatDimension.{v} (T ⧸ I) + 1 := by
      cases hq : Ring.finitisticFlatDimension.{v} (T ⧸ I) with
      | bot => exact absurd (hq ▸ h0Q) (by decide)
      | coe x =>
        cases x with
        | top => simp
        | coe a => exact WithBot.coe_le_coe.mpr le_add_self
    have hbot1 : Ring.finitisticFlatDimension.{v} (T ⧸ I) + 1 = ⊥ :=
      (sup_eq_bot_iff.mp hRHS).1
    exact absurd (hbot1 ▸ h1Q) (by decide)
  | coe y =>
    cases y with
    | top => simp
    | coe h =>
      have hcastH : ((h : ℕ∞) : WithBot ℕ∞) = (h : WithBot ℕ∞) := rfl
      have hQle : Ring.finitisticFlatDimension.{v} (T ⧸ I) + 1 ≤ (h : WithBot ℕ∞) :=
        le_sup_left.trans (hcastH ▸ hRHS.le)
      have hLocle : Ring.finitisticFlatDimension.{v} U ≤ (h : WithBot ℕ∞) :=
        le_sup_right.trans (hcastH ▸ hRHS.le)
      have hntQ : Nontrivial (T ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
        hcu (Ideal.span_singleton_eq_top.mp htop)
      have h0Q : (0 : WithBot ℕ∞) ≤ Ring.finitisticFlatDimension.{v} (T ⧸ I) :=
        Ring.zero_le_finitisticFlatDimension (T ⧸ I)
      -- Deduce `h ≥ 1` (`h = h' + 1`) and `FFD(T ⧸ I) ≤ h'`.
      have hh_pos : 0 < h := by
        cases hq : Ring.finitisticFlatDimension.{v} (T ⧸ I) with
        | bot => exact absurd (hq ▸ h0Q) (by decide)
        | coe x =>
          cases x with
          | top => rw [hq] at hQle; exact absurd (WithBot.coe_le_coe.mp hQle) (by simp)
          | coe a =>
            rw [hq] at hQle
            have : a + 1 ≤ h := Nat.cast_le.mp (WithBot.coe_le_coe.mp hQle)
            omega
      obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh_pos)
      have hQle' : Ring.finitisticFlatDimension.{v} (T ⧸ I) ≤ (h' : WithBot ℕ∞) := by
        cases hq : Ring.finitisticFlatDimension.{v} (T ⧸ I) with
        | bot => exact bot_le
        | coe x =>
          cases x with
          | top => rw [hq] at hQle; exact absurd (WithBot.coe_le_coe.mp hQle) (by simp)
          | coe a =>
            rw [hq] at hQle
            have : a + 1 ≤ h' + 1 := Nat.cast_le.mp (WithBot.coe_le_coe.mp hQle)
            exact WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.le_of_succ_le_succ this)
      rw [hcastH, Ring.finitisticFlatDimension_le_natCast_iff]
      intro M m hm
      -- Take a free cover `F₀ → M`; its kernel `Z` is `c`-regular and has `fd_T Z ≤ m`.
      let eShT : Shrink.{v} T ≃ₗ[T] T := Shrink.linearEquiv.{v} T T
      let F0 : Type v := M →₀ Shrink.{v} T
      let p0 : F0 →ₗ[T] M :=
        (Finsupp.linearCombination T _root_.id).comp (Finsupp.mapRange.linearEquiv eShT).toLinearMap
      have hp0 : Function.Surjective p0 := fun x ↦ by
        obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective T Function.surjective_id x
        exact ⟨(Finsupp.mapRange.linearEquiv eShT).symm y, by
          change Finsupp.linearCombination T _root_.id
            ((Finsupp.mapRange.linearEquiv eShT) ((Finsupp.mapRange.linearEquiv eShT).symm y)) = x
          rw [LinearEquiv.apply_symm_apply, hy]⟩
      have hF0proj : Module.Projective T F0 :=
        Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv eShT).symm
      have hF0flat : Module.Flat T F0 := Module.Flat.of_projective
      refine (Module.hasFlatDimensionLE_succ_iff_ker p0 hp0 h').mpr ?_
      have hZ_m : Module.HasFlatDimensionLE T (LinearMap.ker p0) m :=
        (Module.hasFlatDimensionLE_succ_iff_ker p0 hp0 m).mp
          (Module.hasFlatDimensionLE_of_le (Nat.le_succ m) hm)
      have hZreg : IsSMulRegular (LinearMap.ker p0) c :=
        (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := F0) hc).submodule (LinearMap.ker p0)
      -- `fd_U (ker p0)_c ≤ h'` because `fd_U M_c ≤ h' + 1` and `(F0)_c` is flat.
      have hZloc_h' : Module.HasFlatDimensionLE U (LocalizedModule S (LinearMap.ker p0)) h' := by
        have hMloc_m : Module.HasFlatDimensionLE U (LocalizedModule S M) m := hm.localizedModule S
        have : Small.{v} (LocalizedModule S M) :=
          small_of_surjective (IsLocalizedModule.mk'_surjective S (LocalizedModule.mkLinearMap S M))
        let Ms : ModuleCat.{v} U := ModuleCat.of U (Shrink.{v} (LocalizedModule S M))
        have hMs_m : Module.HasFlatDimensionLE U Ms m :=
          (Module.hasFlatDimensionLE_of_linearEquiv
            (Shrink.linearEquiv.{v} U (LocalizedModule S M)).symm m).mp hMloc_m
        have hMs_h : Module.HasFlatDimensionLE U Ms (h' + 1) :=
          (Ring.finitisticFlatDimension_le_natCast_iff U (h' + 1)).mp hLocle Ms m hMs_m
        have hMloc_h : Module.HasFlatDimensionLE U (LocalizedModule S M) (h' + 1) :=
          (Module.hasFlatDimensionLE_of_linearEquiv
            (Shrink.linearEquiv.{v} U (LocalizedModule S M)) (h' + 1)).mp hMs_h
        have hp0Loc : Function.Surjective (LocalizedModule.map S p0) :=
          LocalizedModule.map_surjective S p0 hp0
        have hF0Loc : Module.Flat U (LocalizedModule S F0) := Module.Flat.localizedModule S
        have hkerLoc_h' :
            Module.HasFlatDimensionLE U (LinearMap.ker (LocalizedModule.map S p0)) h' :=
          (Module.hasFlatDimensionLE_succ_iff_ker (LocalizedModule.map S p0) hp0Loc h').mp hMloc_h
        -- Identify `LocalizedModule S (ker p0) ≃ₗ[U] ker (LocalizedModule.map S p0)`.
        have hLocEx : Function.Exact (LocalizedModule.map S (LinearMap.ker p0).subtype)
            (LocalizedModule.map S p0) :=
          LocalizedModule.map_exact S (LinearMap.ker p0).subtype p0
            (LinearMap.exact_subtype_ker_map p0)
        let eKerLocMap : LocalizedModule S (LinearMap.ker p0) →ₗ[U]
            LinearMap.ker (LocalizedModule.map S p0) :=
          { toFun := fun x ↦ ⟨LocalizedModule.map S (LinearMap.ker p0).subtype x,
              hLocEx.apply_apply_eq_zero x⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
            map_smul' := fun r x ↦ Subtype.ext (map_smul _ r x) }
        let eKerLoc : LocalizedModule S (LinearMap.ker p0) ≃ₗ[U]
            LinearMap.ker (LocalizedModule.map S p0) :=
          LinearEquiv.ofBijective eKerLocMap
            ⟨fun a b h ↦ LocalizedModule.map_injective S (LinearMap.ker p0).subtype
                (Submodule.injective_subtype _) (congrArg Subtype.val h),
             fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (hLocEx y).mp hy; ⟨x, Subtype.ext hx⟩⟩
        exact (Module.hasFlatDimensionLE_congr eKerLoc h').mpr hkerLoc_h'
      -- Also `Z / cZ` has `fd_{T/I} (Z / cZ) ≤ h'`.
      have hZQ_m : Module.HasFlatDimensionLE (T ⧸ I)
          ((LinearMap.ker p0) ⧸ I • (⊤ : Submodule T (LinearMap.ker p0))) m :=
        Module.hasFlatDimensionLE_quotient_smul_top hc m (LinearMap.ker p0) hZreg hZ_m
      have hZQ_h' : Module.HasFlatDimensionLE (T ⧸ I)
          ((LinearMap.ker p0) ⧸ I • (⊤ : Submodule T (LinearMap.ker p0))) h' :=
        (Ring.finitisticFlatDimension_le_natCast_iff (T ⧸ I) h').mp hQle'
          (ModuleCat.of (T ⧸ I) ((LinearMap.ker p0) ⧸ I • (⊤ : Submodule T (LinearMap.ker p0))))
          m hZQ_m
      -- Prove by induction on `k` that any `c`-regular `Z` with `fd_{T/I}(Z/cZ) ≤ k`
      -- and `fd_U(Z_c) ≤ k` satisfies `fd_T Z ≤ k`.
      suffices hGlue : ∀ (k : ℕ) (Z : Type v) [AddCommGroup Z] [Module T Z],
          IsSMulRegular Z c →
          Module.HasFlatDimensionLE (T ⧸ I) (Z ⧸ I • (⊤ : Submodule T Z)) k →
          Module.HasFlatDimensionLE U (LocalizedModule S Z) k →
          Module.HasFlatDimensionLE T Z k from hGlue h' (LinearMap.ker p0) hZreg hZQ_h' hZloc_h'
      intro k
      induction k with
      | zero =>
        intro Z _ _ hZreg' hZQ0 hZloc0
        rw [Module.hasFlatDimensionLE_zero_iff] at hZQ0 hZloc0 ⊢
        exact (Module.flat_iff_flat_quotient_and_flat_localizedModule_away hc hZreg').mpr
          ⟨hZQ0, hZloc0⟩
      | succ k ihk =>
        intro Z _ _ hZreg' hZQ_succ hZloc_succ
        let FZ : Type v := Z →₀ Shrink.{v} T
        let pZ : FZ →ₗ[T] Z :=
          (Finsupp.linearCombination T _root_.id).comp
            (Finsupp.mapRange.linearEquiv eShT).toLinearMap
        have hpZ : Function.Surjective pZ := fun x ↦ by
          obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective T Function.surjective_id x
          exact ⟨(Finsupp.mapRange.linearEquiv eShT).symm y, by
            change Finsupp.linearCombination T _root_.id
              ((Finsupp.mapRange.linearEquiv eShT) ((Finsupp.mapRange.linearEquiv eShT).symm y)) = x
            rw [LinearEquiv.apply_symm_apply, hy]⟩
        have hFZproj : Module.Projective T FZ :=
          Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv eShT).symm
        have hFZflat : Module.Flat T FZ := Module.Flat.of_projective
        have hKZreg : IsSMulRegular (LinearMap.ker pZ) c :=
          (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := FZ) hc).submodule (LinearMap.ker pZ)
        refine (Module.hasFlatDimensionLE_succ_iff_ker pZ hpZ k).mpr
          (ihk (LinearMap.ker pZ) hKZreg ?_ ?_)
        · -- `(ker pZ) / c(ker pZ) ≃ ker (pZ mod c)` has `fd_{T/I} ≤ k`.
          have hexQ := I.mapQSMulTop_exact (LinearMap.exact_subtype_ker_map pZ) hpZ
          have hinjQ := Ideal.mapQSMulTop_span_singleton_injective
            (LinearMap.exact_subtype_ker_map pZ) (Submodule.injective_subtype _) hZreg'
          have hsurjQ := I.mapQSMulTop_surjective hpZ
          let pZBar : (FZ ⧸ I • (⊤ : Submodule T FZ)) →ₗ[T ⧸ I] (Z ⧸ I • (⊤ : Submodule T Z)) :=
            (I.mapQSMulTop pZ).extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := I))
          let iZBar : ((LinearMap.ker pZ) ⧸ I • (⊤ : Submodule T (LinearMap.ker pZ))) →ₗ[T ⧸ I]
              (FZ ⧸ I • (⊤ : Submodule T FZ)) :=
            (I.mapQSMulTop (LinearMap.ker pZ).subtype).extendScalarsOfSurjective
              (Ideal.Quotient.mk_surjective (I := I))
          have hFZQ : Module.Flat (T ⧸ I) (FZ ⧸ I • (⊤ : Submodule T FZ)) :=
            Module.Flat.quotient_smul_top I
          have hkerBar_k : Module.HasFlatDimensionLE (T ⧸ I) (LinearMap.ker pZBar) k :=
            (Module.hasFlatDimensionLE_succ_iff_ker pZBar hsurjQ k).mp hZQ_succ
          let eKQMap : ((LinearMap.ker pZ) ⧸ I • (⊤ : Submodule T (LinearMap.ker pZ))) →ₗ[T ⧸ I]
              LinearMap.ker pZBar :=
            { toFun := fun x ↦ ⟨iZBar x, hexQ.apply_apply_eq_zero x⟩
              map_add' := fun _ _ ↦ Subtype.ext (map_add iZBar _ _)
              map_smul' := fun r x ↦ Subtype.ext (map_smul iZBar r x) }
          let eKQ : ((LinearMap.ker pZ) ⧸ I • (⊤ : Submodule T (LinearMap.ker pZ))) ≃ₗ[T ⧸ I]
              LinearMap.ker pZBar :=
            LinearEquiv.ofBijective eKQMap
              ⟨fun a b h ↦ hinjQ (congrArg Subtype.val h),
               fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (hexQ y).mp hy; ⟨x, Subtype.ext hx⟩⟩
          exact (Module.hasFlatDimensionLE_congr eKQ k).mpr hkerBar_k
        · -- `(ker pZ)_c ≃ ker (pZ_c)` has `fd_U ≤ k`.
          have hpZLoc : Function.Surjective (LocalizedModule.map S pZ) :=
            LocalizedModule.map_surjective S pZ hpZ
          have hFZLoc : Module.Flat U (LocalizedModule S FZ) := Module.Flat.localizedModule S
          have hkerLoc_k :
              Module.HasFlatDimensionLE U (LinearMap.ker (LocalizedModule.map S pZ)) k :=
            (Module.hasFlatDimensionLE_succ_iff_ker
              (LocalizedModule.map S pZ) hpZLoc k).mp hZloc_succ
          have hLocEx : Function.Exact (LocalizedModule.map S (LinearMap.ker pZ).subtype)
              (LocalizedModule.map S pZ) :=
            LocalizedModule.map_exact S (LinearMap.ker pZ).subtype pZ
              (LinearMap.exact_subtype_ker_map pZ)
          let eKLocMap : LocalizedModule S (LinearMap.ker pZ) →ₗ[U]
              LinearMap.ker (LocalizedModule.map S pZ) :=
            { toFun := fun x ↦ ⟨LocalizedModule.map S (LinearMap.ker pZ).subtype x,
                hLocEx.apply_apply_eq_zero x⟩
              map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
              map_smul' := fun r x ↦ Subtype.ext (map_smul _ r x) }
          let eKLoc : LocalizedModule S (LinearMap.ker pZ) ≃ₗ[U]
              LinearMap.ker (LocalizedModule.map S pZ) :=
            LinearEquiv.ofBijective eKLocMap
              ⟨fun a b h ↦ LocalizedModule.map_injective S (LinearMap.ker pZ).subtype
                  (Submodule.injective_subtype _) (congrArg Subtype.val h),
               fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (hLocEx y).mp hy; ⟨x, Subtype.ext hx⟩⟩
          exact (Module.hasFlatDimensionLE_congr eKLoc k).mpr hkerLoc_k

/-- **Finitistic flat dimension of formal power series**: for every commutative ring `R` (with
`[Small.{v} R⟦X⟧]`),
`FFD(R⟦X⟧) = (FFD(R) + 1) ⊔ FFD(Localization.Away (PowerSeries.X : R⟦X⟧))`. -/
theorem Ring.finitisticFlatDimension_powerSeries (R : Type u) [CommRing R] [Small.{v} R⟦X⟧] :
    Ring.finitisticFlatDimension.{v} R⟦X⟧ =
      (Ring.finitisticFlatDimension.{v} R + 1) ⊔
        Ring.finitisticFlatDimension.{v} (Localization.Away (PowerSeries.X : R⟦X⟧)) := by
  have : Small.{v} R := small_of_surjective PowerSeries.constantCoeff_surj
  have : Small.{v} (R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧)}) :=
    small_of_surjective Ideal.Quotient.mk_surjective
  have : Small.{v} (Localization.Away (PowerSeries.X : R⟦X⟧)) :=
    small_of_surjective Localization.mkHom_surjective
  by_cases hsub : Subsingleton R
  · have : Subsingleton R⟦X⟧ := ⟨fun f g ↦ by ext n; exact Subsingleton.elim _ _⟩
    have : Subsingleton (Localization.Away (PowerSeries.X : R⟦X⟧)) :=
      ⟨fun a b ↦ by
        obtain ⟨⟨x, s⟩, rfl⟩ := Localization.mkHom_surjective a
        obtain ⟨⟨y, t⟩, rfl⟩ := Localization.mkHom_surjective b
        rw [Subsingleton.elim x y, Subsingleton.elim s t]⟩
    rw [(Ring.finitisticFlatDimension_eq_bot_iff_subsingleton R⟦X⟧).mpr ‹_›,
      (Ring.finitisticFlatDimension_eq_bot_iff_subsingleton R).mpr hsub,
      (Ring.finitisticFlatDimension_eq_bot_iff_subsingleton _).mpr ‹_›]
    simp
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have hX : (PowerSeries.X : R⟦X⟧) ∈ nonZeroDivisors R⟦X⟧ :=
      MvPowerSeries.X_mem_nonZeroDivisors
    have hXu : ¬ IsUnit (PowerSeries.X : R⟦X⟧) := fun hu ↦ by
      have h0 : IsUnit (PowerSeries.constantCoeff (PowerSeries.X : R⟦X⟧)) :=
        hu.map PowerSeries.constantCoeff
      rw [PowerSeries.constantCoeff_X] at h0
      exact not_isUnit_zero h0
    rw [Ring.finitisticFlatDimension_eq_max_quotient_and_localizationAway hX hXu,
      (PowerSeries.quotientSpanXRingEquiv R).finitisticFlatDimension_eq]

end FlatGluing
