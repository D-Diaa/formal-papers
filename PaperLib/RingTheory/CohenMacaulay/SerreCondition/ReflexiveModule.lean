module

public import PaperLib.RingTheory.CohenMacaulay.SerreCondition

import PaperLib.RingTheory.CohenMacaulay.SerreCondition.ReflexiveExtension
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.IntegralClosure.Reflexive
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Characterization of Reflexive Modules over Noetherian Normal Domains

This module develops reflexive modules over Noetherian integrally closed (normal) domains:
1. **Localization of duals and reflexivity**: for finitely presented `M`, dualization commutes with
   localization (`PaperLib.IsLocalizedModule.dualLinearEquiv`,
   `PaperLib.LocalizedModule.dualLinearEquiv`), and reflexivity persists under localization when
   `M*` is also finitely presented (`PaperLib.Module.IsReflexive.of_isLocalizedModule`,
   `PaperLib.Module.IsReflexive.localizedModule`).
2. **Bruns–Herzog Proposition 1.4.1 / `(S_2)` equivalence**: over a Noetherian normal domain `R`,
   a finite `R`-module `M` is reflexive iff it is torsion-free and satisfies
   `Module.SatisfiesAmbientSerreS 2 R M` (equivalently `Module.SatisfiesSerreS 2 R M`).
3. **Samuel's height-1 intersection characterization**: embedding `M` and `M_p` into `K ⊗[R] M`
   (`PaperLib.LocalizedModule.toTensorFraction`), a finite `R`-module `M` over a Noetherian normal
   domain is reflexive iff it is torsion-free and
   $M = \bigcap_{\mathrm{ht}(\mathfrak{p}) = 1} M_{\mathfrak{p}}$ inside $K \otimes_R M$,
   packaged in `PaperLib.Module.isReflexive_tfae_of_isIntegrallyClosed`.
4. **Sharpness examples**: `MvPolynomial (Fin 2) ℚ` is reflexive and equals its height-1
   intersection, whereas `Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}` agrees with
   `MvPolynomial (Fin 2) ℚ` at every height-1 prime yet fails the intersection property and
   reflexivity.

## Main declarations

* `PaperLib.IsLocalizedModule.dualLinearEquiv`,
  `PaperLib.IsLocalizedModule.dualLinearEquiv_def`,
  `PaperLib.IsLocalizedModule.dualLinearEquiv_apply_mk`,
  `PaperLib.IsLocalizedModule.dualLinearEquiv_apply_mk_apply`,
  `PaperLib.IsLocalizedModule.dualLinearEquiv_symm_mapExtendScalars`,
  `PaperLib.LocalizedModule.dualLinearEquiv`, `PaperLib.LocalizedModule.dualLinearEquiv_def`,
  `PaperLib.LocalizedModule.dualLinearEquiv_apply_mk`,
  `PaperLib.LocalizedModule.dualLinearEquiv_apply_mk_mk`,
  `PaperLib.Module.IsReflexive.of_isLocalizedModule`,
  `PaperLib.Module.IsReflexive.localizedModule`,
  `PaperLib.Module.IsReflexive.of_isLocalizedModule_of_finite`,
  `PaperLib.Module.IsReflexive.localizedModule_of_finite`.
* `PaperLib.Module.IsTorsionFree.satisfiesAmbientSerreS_one`,
  `PaperLib.Module.satisfiesAmbientSerreS_one_iff_isTorsionFree`,
  `PaperLib.Module.satisfiesAmbientSerreS_two_dual`,
  `PaperLib.Module.IsReflexive.satisfiesAmbientSerreS_two`,
  `PaperLib.Module.satisfiesSerreS_iff_satisfiesAmbientSerreS_of_isTorsionFree`,
  `PaperLib.Module.isReflexive_iff_isTorsionFree_and_satisfiesAmbientSerreS_two`,
  `PaperLib.Module.isReflexive_iff_isTorsionFree_and_satisfiesSerreS_two`.
* `PaperLib.TensorProduct.mk_one_injective_of_isTorsionFree`,
  `PaperLib.LocalizedModule.toTensorFraction`, `PaperLib.LocalizedModule.toTensorFraction_def`,
  `PaperLib.LocalizedModule.toTensorFraction_mk`,
  `PaperLib.LocalizedModule.toTensorFraction_comp_mkLinearMap`,
  `PaperLib.LocalizedModule.range_tensorProduct_mk_one_le_range_toTensorFraction`,
  `PaperLib.LocalizedModule.toTensorFraction_injective`,
  `PaperLib.LocalizedModule.toTensorFraction_surjective_of_height_eq_zero`,
  `PaperLib.LocalizedModule.range_toTensorFraction_eq_top_of_height_eq_zero`,
  `PaperLib.LocalizedModule.toTensorFraction_bijective_of_height_eq_zero`,
  `PaperLib.Module.IsReflexive.mem_range_tensorFraction_of_forall_height_eq_one`,
  `PaperLib.Module.IsReflexive.range_tensorFraction_eq_iInf`,
  `PaperLib.Module.isReflexive_iff_isTorsionFree_and_forall_height_eq_one`,
  `PaperLib.Module.isReflexive_tfae_of_isIntegrallyClosed`.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*,
  Cambridge Stud. Adv. Math. **39**, Cambridge Univ. Press, 1998.
  DOI: `10.1017/cbo9780511608681`.
* N. Bourbaki, *Commutative Algebra, Chapters 1–7*,
  Springer, 1989. ISBN `3-540-19371-5`.
* H. Matsumura, *Commutative Ring Theory*,
  Cambridge Stud. Adv. Math. **8**, Cambridge Univ. Press, 1987.
  DOI: `10.1017/cbo9781139171762`.
-/

public section

universe u v w

open IsLocalRing
open scoped nonZeroDivisors TensorProduct

namespace PaperLib

private lemma finite_dual_of_finite (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite R (Module.Dual R M) := by
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R M
  exact Module.Finite.of_injective π.dualMap (LinearMap.dualMap_injective_of_surjective hπ)

/-! ### Part 1: Localization of duals and reflexivity -/

namespace IsLocalizedModule

section DualLinearEquiv

variable {R : Type*} [CommRing R] (S : Submonoid R) (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ]
  [IsLocalization S Rₛ] {M M' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [Module Rₛ M'] [IsScalarTower R Rₛ M']
  [Module Rₛ (LocalizedModule S (Module.Dual R M))]
  [IsScalarTower R Rₛ (LocalizedModule S (Module.Dual R M))]

/-- For a finitely presented `R`-module `M`, taking the `R`-dual commutes with localization at
`S`: `LocalizedModule S (Module.Dual R M) ≃ₗ[Rₛ] Module.Dual Rₛ M'` for any localization `Rₛ`
of `R` at `S` and `f : M →ₗ[R] M'` with `IsLocalizedModule S f`. -/
@[expose] noncomputable def dualLinearEquiv (f : M →ₗ[R] M') [IsLocalizedModule S f]
    [Module.FinitePresentation R M] :
    LocalizedModule S (Module.Dual R M) ≃ₗ[Rₛ] Module.Dual Rₛ M' :=
  (IsLocalizedModule.iso S
    (IsLocalizedModule.mapExtendScalars S f
      (Algebra.linearMap R Rₛ) Rₛ)).extendScalarsOfIsLocalization S Rₛ

/-- Definitional expansion of `IsLocalizedModule.dualLinearEquiv`. -/
theorem dualLinearEquiv_def (f : M →ₗ[R] M') [IsLocalizedModule S f]
    [Module.FinitePresentation R M] :
    dualLinearEquiv S Rₛ f =
      (IsLocalizedModule.iso S
        (IsLocalizedModule.mapExtendScalars S f (Algebra.linearMap R Rₛ)
          Rₛ)).extendScalarsOfIsLocalization S Rₛ :=
  rfl

/-- `IsLocalizedModule.dualLinearEquiv` sends `LocalizedModule.mk φ s` to
`IsLocalization.mk' Rₛ 1 s • IsLocalizedModule.mapExtendScalars S f (Algebra.linearMap R Rₛ) Rₛ φ`.
-/
@[simp, grind =]
theorem dualLinearEquiv_apply_mk (f : M →ₗ[R] M') [IsLocalizedModule S f]
    [Module.FinitePresentation R M] (φ : Module.Dual R M) (s : S) :
    dualLinearEquiv S Rₛ f (LocalizedModule.mk φ s) =
      IsLocalization.mk' Rₛ (1 : R) s •
        IsLocalizedModule.mapExtendScalars S f (Algebra.linearMap R Rₛ) Rₛ φ := by
  rw [dualLinearEquiv_def, LinearEquiv.extendScalarsOfIsLocalization_apply,
    IsLocalizedModule.iso_apply_mk, Module.End.algebraMap_isUnit_inv_apply_eq_iff,
    ← algebraMap_smul Rₛ, smul_smul, mul_comm,
    ← IsLocalization.mk'_one (M := S) Rₛ s.1, ← IsLocalization.mk'_mul, mul_one, one_mul,
    IsLocalization.mk'_self, one_smul]

/-- Evaluating `IsLocalizedModule.dualLinearEquiv S Rₛ f (LocalizedModule.mk φ s)` on `f m`
produces `IsLocalization.mk' Rₛ (φ m) s`. -/
theorem dualLinearEquiv_apply_mk_apply (f : M →ₗ[R] M') [IsLocalizedModule S f]
    [Module.FinitePresentation R M] (φ : Module.Dual R M) (s : S) (m : M) :
    dualLinearEquiv S Rₛ f (LocalizedModule.mk φ s) (f m) =
      IsLocalization.mk' Rₛ (φ m) s := by
  rw [dualLinearEquiv_apply_mk, LinearMap.smul_apply,
    IsLocalizedModule.mapExtendScalars_apply_apply, IsLocalizedModule.map_apply,
    Algebra.linearMap_apply, smul_eq_mul, mul_comm,
    ← IsLocalization.mk'_one (M := S) Rₛ (φ m), ← IsLocalization.mk'_mul, mul_one, one_mul]

/-- The inverse of `IsLocalizedModule.dualLinearEquiv` sends the extended-scalar dual
`IsLocalizedModule.mapExtendScalars S f (Algebra.linearMap R Rₛ) Rₛ φ` to
`LocalizedModule.mk φ 1`. -/
@[simp]
theorem dualLinearEquiv_symm_mapExtendScalars (f : M →ₗ[R] M') [IsLocalizedModule S f]
    [Module.FinitePresentation R M] (φ : Module.Dual R M) :
    (dualLinearEquiv S Rₛ f).symm
        (IsLocalizedModule.mapExtendScalars S f (Algebra.linearMap R Rₛ) Rₛ φ) =
      LocalizedModule.mk φ 1 := by
  apply (dualLinearEquiv S Rₛ f).injective
  rw [LinearEquiv.apply_symm_apply, dualLinearEquiv_apply_mk, IsLocalization.mk'_one, map_one,
    one_smul]

end DualLinearEquiv

end IsLocalizedModule

namespace LocalizedModule

/-- For a finitely presented `R`-module `M`, the localization of `Module.Dual R M` at `S` is
`Localization S`-linearly isomorphic to `Module.Dual (Localization S) (LocalizedModule S M)`. -/
@[expose] noncomputable def dualLinearEquiv {R : Type*} [CommRing R] (S : Submonoid R) (M : Type*)
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] :
    LocalizedModule S (Module.Dual R M) ≃ₗ[Localization S]
      Module.Dual (Localization S) (LocalizedModule S M) :=
  IsLocalizedModule.dualLinearEquiv S (Localization S) (LocalizedModule.mkLinearMap S M)

/-- Definitional expansion of `LocalizedModule.dualLinearEquiv`. -/
theorem dualLinearEquiv_def {R : Type*} [CommRing R] (S : Submonoid R) (M : Type*)
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] :
    dualLinearEquiv S M =
      IsLocalizedModule.dualLinearEquiv S (Localization S) (LocalizedModule.mkLinearMap S M) :=
  rfl

/-- `LocalizedModule.dualLinearEquiv` sends `LocalizedModule.mk φ s` to
`Localization.mk 1 s • IsLocalizedModule.mapExtendScalars ... φ`. -/
@[simp, grind =]
theorem dualLinearEquiv_apply_mk {R : Type*} [CommRing R] (S : Submonoid R) (M : Type*)
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
    (φ : Module.Dual R M) (s : S) :
    dualLinearEquiv S M (LocalizedModule.mk φ s) =
      Localization.mk (1 : R) s •
        IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M)
          (Algebra.linearMap R (Localization S)) (Localization S) φ := by
  rw [dualLinearEquiv_def, IsLocalizedModule.dualLinearEquiv_apply_mk, Localization.mk_eq_mk']

/-- Evaluating `LocalizedModule.dualLinearEquiv S M (LocalizedModule.mk φ s)` on
`LocalizedModule.mk m t` yields `Localization.mk (φ m) (s * t)`. -/
theorem dualLinearEquiv_apply_mk_mk {R : Type*} [CommRing R] (S : Submonoid R) (M : Type*)
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
    (φ : Module.Dual R M) (s : S) (m : M) (t : S) :
    dualLinearEquiv S M (LocalizedModule.mk φ s) (LocalizedModule.mk m t) =
      Localization.mk (φ m) (s * t) := by
  have ht : LocalizedModule.mk m t =
      Localization.mk (1 : R) t • LocalizedModule.mkLinearMap S M m := by
    rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk, one_smul, mul_one]
  rw [ht, LinearMap.map_smul, smul_eq_mul, dualLinearEquiv_def,
    IsLocalizedModule.dualLinearEquiv_apply_mk_apply, Localization.mk_eq_mk',
    ← IsLocalization.mk'_mul, one_mul, mul_comm t s, ← Localization.mk_eq_mk']

end LocalizedModule

namespace Module.IsReflexive

open _root_.Module

section Localization

/-- If `M` is reflexive and both `M` and `Module.Dual R M` are finitely presented over `R`, then
any localization `M'` of `M` at `S` is reflexive over the corresponding localization `Rₛ` of `R`. -/
theorem of_isLocalizedModule {R : Type*} [CommRing R] (S : Submonoid R) (Rₛ : Type*)
    [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ] {M M' : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] [Module Rₛ M'] [IsScalarTower R Rₛ M']
    (f : M →ₗ[R] M') [IsLocalizedModule S f] [IsReflexive R M]
    [Module.FinitePresentation R M] [Module.FinitePresentation R (Module.Dual R M)] :
    IsReflexive Rₛ M' := by
  refine ⟨(LocalizedModule.bijective_map_dual_eval_iff S Rₛ f).mp ?_⟩
  have hbij : Function.Bijective (Dual.eval R M) := bijective_dual_eval R M
  exact ⟨LocalizedModule.map_injective S _ hbij.1, LocalizedModule.map_surjective S _ hbij.2⟩

/-- If `M` is reflexive and both `M` and `Module.Dual R M` are finitely presented over `R`, then
`LocalizedModule S M` is reflexive over `Localization S`. -/
theorem localizedModule {R : Type*} [CommRing R] (S : Submonoid R) {M : Type*}
    [AddCommGroup M] [Module R M] [IsReflexive R M]
    [Module.FinitePresentation R M] [Module.FinitePresentation R (Module.Dual R M)] :
    IsReflexive (Localization S) (LocalizedModule S M) :=
  of_isLocalizedModule S (Localization S) (LocalizedModule.mkLinearMap S M)

/-- Over a Noetherian ring `R`, reflexivity of a finitely generated `R`-module `M` passes to any
localization `M'` over `Rₛ`. -/
theorem of_isLocalizedModule_of_finite {R : Type u} [CommRing R] [IsNoetherianRing R]
    (S : Submonoid R) (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ]
    {M : Type v} {M' : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup M'] [Module R M'] [Module Rₛ M'] [IsScalarTower R Rₛ M']
    (f : M →ₗ[R] M') [IsLocalizedModule S f] [IsReflexive R M] :
    IsReflexive Rₛ M' := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  have : Module.Finite R (Module.Dual R M) := finite_dual_of_finite R M
  have : Module.FinitePresentation R (Module.Dual R M) :=
    Module.finitePresentation_of_finite R (Module.Dual R M)
  exact of_isLocalizedModule S Rₛ f

/-- Over a Noetherian ring `R`, reflexivity of a finitely generated `R`-module `M` passes to
`LocalizedModule S M` over `Localization S`. -/
theorem localizedModule_of_finite {R : Type u} [CommRing R] [IsNoetherianRing R]
    (S : Submonoid R) {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsReflexive R M] :
    IsReflexive (Localization S) (LocalizedModule S M) :=
  of_isLocalizedModule_of_finite S (Localization S) (LocalizedModule.mkLinearMap S M)

end Localization

end Module.IsReflexive

/-! ### Part 2: Bruns–Herzog Proposition 1.4.1 / `(S_2)` equivalence -/

namespace Module

open _root_.Module

section SerreS1AndDual

/-- Over a Noetherian domain `R`, every torsion-free `R`-module satisfies the ambient Serre
condition `(S_1)`. -/
theorem IsTorsionFree.satisfiesAmbientSerreS_one {R : Type u} {M : Type v} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] [IsTorsionFree R M] :
    SatisfiesAmbientSerreS 1 R M := by
  rw [satisfiesAmbientSerreS_one_iff]
  intro p hp
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff, eq_bot_iff]
  obtain ⟨-, m, hm⟩ := isAssociatedPrime_iff.mp hp
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    have htop : p = ⊤ := eq_top_iff.mpr fun r _ ↦
      hm.symm ▸ Submodule.mem_colon_singleton.mpr (by simp)
    exact hp.isPrime.ne_top htop
  intro r hr
  have hrm : r • m = 0 := by
    have hr' : r ∈ Submodule.colon (⊥ : Submodule R M) {m} := hm ▸ hr
    simpa [Submodule.mem_colon_singleton] using hr'
  exact (smul_eq_zero_iff_left hm0).mp hrm

/-- Over a Noetherian domain `R`, an `R`-module `M` satisfies the ambient Serre condition `(S_1)`
if and only if `M` is torsion-free (`Module.IsTorsionFree R M`). -/
theorem satisfiesAmbientSerreS_one_iff_isTorsionFree {R : Type u} {M : Type v} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] :
    SatisfiesAmbientSerreS 1 R M ↔ IsTorsionFree R M := by
  refine ⟨fun hS1 ↦ ?_, fun hTF ↦ IsTorsionFree.satisfiesAmbientSerreS_one⟩
  have hass : associatedPrimes R M ⊆ minimalPrimes R := satisfiesAmbientSerreS_one_iff.mp hS1
  have hreg : ∀ r : R, r ≠ 0 → IsSMulRegular M r := fun r hr ↦ by
    have hnot : r ∉ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
      simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists]
      intro p hp hrp
      have hpmin := hass hp
      rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hpmin
      exact hr (by simpa [hpmin] using hrp)
    rw [biUnion_associatedPrimes_eq_compl_regular R M] at hnot
    exact of_not_not hnot
  refine ⟨fun {r} hr ↦ hreg r hr.ne_zero⟩

private lemma satisfiesAmbientSerreS_two_dual_sameUniv {R M : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    SatisfiesAmbientSerreS 2 R (Dual R M) := by
  intro p _
  have hR2 : SatisfiesAmbientSerreS 2 R R := satisfiesAmbientSerreS_two_of_isIntegrallyClosed
  have hRp := (satisfiesAmbientSerreS_self_iff.mp hR2) p
  have hdim_eq : ringKrullDim (Localization.AtPrime p) = (p.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)
  rw [hdim_eq] at hRp ⊢
  by_cases hp2 : (2 : ℕ∞) ≤ p.height
  · have hp2' : ((2 : ℕ) : WithBot ℕ∞) ≤ (p.height : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr hp2
    rw [min_eq_left hp2'] at hRp ⊢
    have hdep : (2 : ℕ∞) ≤ depth (ModuleCat.of (Localization.AtPrime p)
        (Localization.AtPrime p)) :=
      WithBot.coe_le_coe.mp hRp
    exact WithBot.coe_le_coe.mpr
      (Ideal.le_depth_localizedModule_dual (M := M) p le_rfl hdep)
  · have hp_lt : p.height < 2 := not_le.mp hp2
    have hp_le1 : p.height ≤ 1 := ENat.lt_two_iff.mp hp_lt
    rcases eq_or_lt_of_le hp_le1 with hp1 | hp0
    · have h1le : ((1 : ℕ) : WithBot ℕ∞) ≤ (p.height : WithBot ℕ∞) := by
        rw [hp1]; exact_mod_cast le_rfl
      have h12 : ((1 : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) :=
        by exact_mod_cast (by decide : 1 ≤ 2)
      have hdep1 : (1 : ℕ∞) ≤ depth (ModuleCat.of (Localization.AtPrime p)
          (Localization.AtPrime p)) :=
        WithBot.coe_le_coe.mp ((le_min h12 h1le).trans hRp)
      refine (min_le_right _ _).trans ?_
      rw [hp1]
      exact WithBot.coe_le_coe.mpr
        (Ideal.le_depth_localizedModule_dual (M := M) p (n := 1) (by decide) hdep1)
    · have hp0' : p.height = 0 := by exact_mod_cast Order.lt_one_iff.mp hp0
      rw [hp0']
      exact (min_le_right _ _).trans (by exact_mod_cast zero_le)

/-- Over a Noetherian integrally closed domain `R`, the dual `Module.Dual R M` of any finitely
generated `R`-module `M` satisfies the ambient Serre condition `(S_2)`. -/
theorem satisfiesAmbientSerreS_two_dual {R : Type u} {M : Type v} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    SatisfiesAmbientSerreS 2 R (Dual R M) := by
  have : Small.{u} M := Module.Finite.small R M
  exact (LinearEquiv.satisfiesAmbientSerreS_iff (Shrink.linearEquiv R M).dualMap).mpr
    (satisfiesAmbientSerreS_two_dual_sameUniv (M := Shrink.{u} M))

/-- Over a Noetherian integrally closed domain `R`, every finitely generated reflexive `R`-module
`M` satisfies the ambient Serre condition `(S_2)`. -/
theorem IsReflexive.satisfiesAmbientSerreS_two {R : Type u} {M : Type v} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : IsReflexive R M) :
    SatisfiesAmbientSerreS 2 R M := by
  have : Module.Finite R (Dual R M) := finite_dual_of_finite R M
  exact (LinearEquiv.satisfiesAmbientSerreS_iff (evalEquiv R M)).mpr satisfiesAmbientSerreS_two_dual

/-- Over an integral domain `R`, for any finitely generated torsion-free `R`-module `M`, the
Stacks Serre condition `(S_n)` coincides with the ambient Serre condition `(S_n)`. -/
theorem satisfiesSerreS_iff_satisfiesAmbientSerreS_of_isTorsionFree {n : ℕ} {R : Type u}
    {M : Type v} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsTorsionFree R M] :
    SatisfiesSerreS n R M ↔ SatisfiesAmbientSerreS n R M := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact ⟨fun _ ↦ satisfiesAmbientSerreS_of_subsingleton, fun _ ↦ satisfiesSerreS_of_subsingleton⟩
  · have hann : annihilator R M = ⊥ := by
      rw [eq_bot_iff]
      intro r hr
      obtain ⟨m, hm⟩ := exists_ne (0 : M)
      exact (smul_eq_zero_iff_left hm).mp (mem_annihilator.mp hr m)
    rw [satisfiesSerreS_iff, satisfiesAmbientSerreS_iff]
    refine forall_congr' fun p ↦ forall_congr' fun _ ↦ ?_
    have : Module.Finite (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
      Module.Finite.of_isLocalizedModule p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M)
    have hann_loc : annihilator (Localization.AtPrime p) (LocalizedModule p.primeCompl M) = ⊥ := by
      rw [IsLocalizedModule.annihilator_eq_map p.primeCompl (Localization.AtPrime p)
        (LocalizedModule.mkLinearMap p.primeCompl M), hann, Ideal.map_bot]
    have hdim : supportDim (Localization.AtPrime p) (LocalizedModule p.primeCompl M) =
        ringKrullDim (Localization.AtPrime p) := by
      rw [supportDim_eq_ringKrullDim_quotient_annihilator, hann_loc]
      exact RingEquiv.ringKrullDim (RingEquiv.quotientBot _)
    rw [hdim]

/-- **Bruns–Herzog Proposition 1.4.1 (ambient `(S_2)`)**: over a Noetherian integrally closed
domain `R`, a finitely generated `R`-module `M` is reflexive if and only if `M` is torsion-free and
satisfies `Module.SatisfiesAmbientSerreS 2 R M`. -/
theorem isReflexive_iff_isTorsionFree_and_satisfiesAmbientSerreS_two
    {R : Type u} {M : Type v} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsReflexive R M ↔ IsTorsionFree R M ∧ SatisfiesAmbientSerreS 2 R M := by
  refine ⟨fun h ↦ ⟨h.to_isTorsionFree, IsReflexive.satisfiesAmbientSerreS_two h⟩,
    fun ⟨hTF, hS2⟩ ↦ ?_⟩
  have : Small.{u} M := Module.Finite.small R M
  let e := Shrink.linearEquiv R M
  have : IsTorsionFree R (Shrink.{u} M) := e.injective.moduleIsTorsionFree _ e.map_smul
  have hS2' : SatisfiesAmbientSerreS 2 R (Shrink.{u} M) :=
    (LinearEquiv.satisfiesAmbientSerreS_iff e).mpr hS2
  have : IsReflexive R (Shrink.{u} M) := by
    have := Module.finitePresentation_of_finite R (Shrink.{u} M)
    refine ⟨PaperLib.LinearMap.bijective_of_localizedMap_bijective_of_height_lt_two
      (Dual.eval R (Shrink.{u} M)) hS2' IsTorsionFree.satisfiesAmbientSerreS_one
      fun p _ hp ↦ ?_⟩
    exact Ideal.bijective_localizedModule_map_dual_eval_of_height_le_one p (ENat.lt_two_iff.mp hp)
  exact equiv e

/-- **Bruns–Herzog Proposition 1.4.1 (Stacks `(S_2)`)**: over a Noetherian integrally closed
domain `R`, a finitely generated `R`-module `M` is reflexive if and only if `M` is torsion-free and
satisfies `Module.SatisfiesSerreS 2 R M`. -/
theorem isReflexive_iff_isTorsionFree_and_satisfiesSerreS_two
    {R : Type u} {M : Type v} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsReflexive R M ↔ IsTorsionFree R M ∧ SatisfiesSerreS 2 R M := by
  rw [isReflexive_iff_isTorsionFree_and_satisfiesAmbientSerreS_two]
  refine and_congr_right fun hTF ↦ ?_
  have _ := hTF
  exact satisfiesSerreS_iff_satisfiesAmbientSerreS_of_isTorsionFree.symm

end SerreS1AndDual

end Module

/-! ### Part 3: Samuel's height-1 intersection characterization -/

namespace TensorProduct

/-- Over a commutative ring `R`, if `M` is torsion-free over `R` and `K` is any fraction ring of
`R`, then the canonical map `TensorProduct.mk R K M 1 : M →ₗ[R] K ⊗[R] M` is injective. -/
theorem mk_one_injective_of_isTorsionFree {R : Type u} {K : Type w} {M : Type v} [CommRing R]
    [CommRing K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] :
    Function.Injective (TensorProduct.mk R K M 1) := by
  rw [IsLocalizedModule.injective_iff_isRegular (S := R⁰)]
  intro c
  exact Module.IsTorsionFree.isSMulRegular (isRegular_iff_mem_nonZeroDivisors.mpr c.2)

end TensorProduct

namespace LocalizedModule

section ToTensorFraction

variable (R : Type u) (K : Type w) (M : Type v) [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M]

/-- The canonical `R`-linear map `LocalizedModule p.primeCompl M →ₗ[R] K ⊗[R] M` sending a local
fraction `m / s` to `(algebraMap R K s)⁻¹ ⊗ₜ m`. -/
@[expose] noncomputable def toTensorFraction (p : Ideal R) [p.IsPrime] :
    LocalizedModule p.primeCompl M →ₗ[R] K ⊗[R] M :=
  IsLocalizedModule.lift p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M)
    (TensorProduct.mk R K M 1) fun x ↦
      IsLocalizedModule.map_units (TensorProduct.mk R K M 1)
        ⟨x.1, p.primeCompl_le_nonZeroDivisors x.2⟩

/-- Definitional expansion of `LocalizedModule.toTensorFraction`. -/
theorem toTensorFraction_def (p : Ideal R) [p.IsPrime] :
    toTensorFraction R K M p =
      IsLocalizedModule.lift p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M)
        (TensorProduct.mk R K M 1) fun x ↦
          IsLocalizedModule.map_units (TensorProduct.mk R K M 1)
            ⟨x.1, p.primeCompl_le_nonZeroDivisors x.2⟩ :=
  rfl

/-- `LocalizedModule.toTensorFraction` sends `LocalizedModule.mk m s` to
`(algebraMap R K s.1)⁻¹ ⊗ₜ[R] m`. -/
@[simp, grind =]
theorem toTensorFraction_mk (p : Ideal R) [p.IsPrime] (m : M) (s : p.primeCompl) :
    toTensorFraction R K M p (LocalizedModule.mk m s) =
      (algebraMap R K s.1)⁻¹ ⊗ₜ[R] m := by
  have hcomp : (toTensorFraction R K M p).comp (LocalizedModule.mkLinearMap p.primeCompl M) =
      TensorProduct.mk R K M 1 :=
    IsLocalizedModule.lift_comp _ _ _ _
  have hs0 : s.1 ≠ 0 := nonZeroDivisors.ne_zero (p.primeCompl_le_nonZeroDivisors s.2)
  have hKs0 : algebraMap R K s.1 ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs0
  have hsmul : s.1 • toTensorFraction R K M p (LocalizedModule.mk m s) = (1 : K) ⊗ₜ[R] m := by
    rw [← map_smul, LocalizedModule.smul'_mk, ← Submonoid.smul_def, LocalizedModule.mk_cancel,
      ← LocalizedModule.mkLinearMap_apply, ← LinearMap.comp_apply, hcomp, TensorProduct.mk_apply]
  have hsmulK : (algebraMap R K s.1) • toTensorFraction R K M p (LocalizedModule.mk m s) =
      (1 : K) ⊗ₜ[R] m := by
    rwa [algebraMap_smul K s.1]
  have hinv := congrArg ((algebraMap R K s.1)⁻¹ • ·) hsmulK
  rwa [← mul_smul, inv_mul_cancel₀ hKs0, one_smul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one] at hinv

/-- Precomposing `LocalizedModule.toTensorFraction R K M p` with `LocalizedModule.mkLinearMap`
yields `TensorProduct.mk R K M 1`. -/
theorem toTensorFraction_comp_mkLinearMap (p : Ideal R) [p.IsPrime] :
    (toTensorFraction R K M p).comp (LocalizedModule.mkLinearMap p.primeCompl M) =
      TensorProduct.mk R K M 1 :=
  IsLocalizedModule.lift_comp _ _ _ _

/-- `LinearMap.range (TensorProduct.mk R K M 1)` is always contained in
`LinearMap.range (LocalizedModule.toTensorFraction R K M p)`. -/
theorem range_tensorProduct_mk_one_le_range_toTensorFraction (p : Ideal R) [p.IsPrime] :
    LinearMap.range (TensorProduct.mk R K M 1) ≤ LinearMap.range (toTensorFraction R K M p) := by
  rintro _ ⟨m, rfl⟩
  exact ⟨LocalizedModule.mk m 1, by simp⟩

/-- If `M` is torsion-free over `R`, then `LocalizedModule.toTensorFraction R K M p` is injective
at every prime `p`. -/
theorem toTensorFraction_injective [Module.IsTorsionFree R M] (p : Ideal R) [p.IsPrime] :
    Function.Injective (toTensorFraction R K M p) := by
  refine IsLocalizedModule.injective_of_map_zero p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M) fun m hm ↦ ?_
  have h1 : TensorProduct.mk R K M 1 m = 0 := by
    rwa [← toTensorFraction_comp_mkLinearMap R K M p, LinearMap.comp_apply]
  have hm0 : m = 0 :=
    (LinearMap.map_eq_zero_iff _ TensorProduct.mk_one_injective_of_isTorsionFree).mp h1
  rw [hm0, map_zero]

/-- At any height-0 prime `p` of a domain `R`, `LocalizedModule.toTensorFraction R K M p` is
surjective. -/
theorem toTensorFraction_surjective_of_height_eq_zero {p : Ideal R} [p.IsPrime]
    (hp : p.height = 0) :
    Function.Surjective (toTensorFraction R K M p) := by
  have hpbot : p = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp hp
  intro w
  obtain ⟨⟨m, r⟩, hr⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K M 1) w
  have hr0 : r.1 ≠ 0 := nonZeroDivisors.ne_zero r.2
  have hrp : r.1 ∈ p.primeCompl := fun hmem ↦ hr0 <| by
    have hmem' : r.1 ∈ p := hmem
    rw [hpbot] at hmem'
    exact Ideal.mem_bot.mp hmem'
  refine ⟨LocalizedModule.mk m ⟨r.1, hrp⟩, ?_⟩
  rw [toTensorFraction_mk]
  have hKs0 : algebraMap R K r.1 ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr0
  have hr' : (algebraMap R K r.1) • w = (1 : K) ⊗ₜ[R] m := by
    simpa [Submonoid.smul_def, algebraMap_smul] using hr
  have hinv := congrArg ((algebraMap R K r.1)⁻¹ • ·) hr'
  simp only [← mul_smul, inv_mul_cancel₀ hKs0, one_smul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one] at hinv
  exact hinv.symm

/-- At any height-0 prime `p` of a domain `R`, the range of
`LocalizedModule.toTensorFraction R K M p` equals `⊤` (all of `K ⊗[R] M`). -/
theorem range_toTensorFraction_eq_top_of_height_eq_zero {p : Ideal R} [p.IsPrime]
    (hp : p.height = 0) :
    LinearMap.range (toTensorFraction R K M p) = ⊤ :=
  LinearMap.range_eq_top.mpr (toTensorFraction_surjective_of_height_eq_zero R K M hp)

/-- At any height-0 prime `p` of a domain `R`, if `M` is torsion-free then
`LocalizedModule.toTensorFraction R K M p` is bijective. -/
theorem toTensorFraction_bijective_of_height_eq_zero [Module.IsTorsionFree R M]
    {p : Ideal R} [p.IsPrime] (hp : p.height = 0) :
    Function.Bijective (toTensorFraction R K M p) :=
  ⟨toTensorFraction_injective R K M p, toTensorFraction_surjective_of_height_eq_zero R K M hp⟩

end ToTensorFraction

end LocalizedModule

namespace Module

open _root_.Module

section SamuelIntersection

private lemma isTorsionFree_tensorFraction {R : Type u} {K : Type w} {M : Type v} [CommRing R]
    [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M] :
    IsTorsionFree R (K ⊗[R] M) := by
  refine IsTorsionFree.of_smul_eq_zero fun r w hrw ↦ ?_
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  · right
    have hKr : algebraMap R K r ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr0
    have hrw' : (algebraMap R K r) • w = 0 := by rwa [algebraMap_smul]
    have hinv := congrArg ((algebraMap R K r)⁻¹ • ·) hrw'
    rw [← mul_smul, inv_mul_cancel₀ hKr, one_smul, smul_zero] at hinv
    exact hinv

private lemma bijective_localizedMap_codRestrict_sup
    {R : Type u} {M : Type v} {K : Type w} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M] [IsTorsionFree R M]
    {w : K ⊗[R] M}
    (hw : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
      w ∈ LinearMap.range (LocalizedModule.toTensorFraction R K M p))
    (M' : Submodule R (K ⊗[R] M))
    (hM'eq : M' = LinearMap.range (TensorProduct.mk R K M 1) ⊔ Submodule.span R {w})
    (hwM' : w ∈ M') (ι : M →ₗ[R] M') (hι : ∀ m, (ι m).1 = TensorProduct.mk R K M 1 m)
    (p : Ideal R) [p.IsPrime] (hp2 : p.height < 2) :
    Function.Bijective (LocalizedModule.map p.primeCompl ι) := by
  have hι_inj : Function.Injective ι := fun m₁ m₂ h ↦
    TensorProduct.mk_one_injective_of_isTorsionFree
      ((hι m₁).symm.trans ((congrArg Subtype.val h).trans (hι m₂)))
  refine ⟨LocalizedModule.map_injective p.primeCompl ι hι_inj, fun y ↦ ?_⟩
  have hw_loc : LocalizedModule.mk (⟨w, hwM'⟩ : M') 1 ∈
      LinearMap.range (LocalizedModule.map p.primeCompl ι) := by
    have hw_p : w ∈ LinearMap.range (LocalizedModule.toTensorFraction R K M p) := by
      rcases eq_or_lt_of_le (ENat.lt_two_iff.mp hp2) with hp1 | hp0
      · exact hw p hp1
      · exact LocalizedModule.range_toTensorFraction_eq_top_of_height_eq_zero R K M
          (Order.lt_one_iff.mp hp0) ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := hw_p
    induction u using LocalizedModule.induction_on with
    | h m s =>
      have hsmul : s.1 • w = TensorProduct.mk R K M 1 m := by
        rw [← hu, ← map_smul, LocalizedModule.smul'_mk, ← Submonoid.smul_def,
          LocalizedModule.mk_cancel, ← LocalizedModule.mkLinearMap_apply,
          ← LinearMap.comp_apply, LocalizedModule.toTensorFraction_comp_mkLinearMap]
      have hsmul' : (s : p.primeCompl) • (⟨w, hwM'⟩ : M') = ι m :=
        Subtype.ext (by simpa [Submonoid.smul_def, hι m] using hsmul)
      refine ⟨LocalizedModule.mk m s, ?_⟩
      rw [LocalizedModule.map_mk, ← hsmul', LocalizedModule.mk_cancel]
  have hrange : ∀ z : M',
      LocalizedModule.mk z 1 ∈ LinearMap.range (LocalizedModule.map p.primeCompl ι) := by
    intro ⟨z, hz⟩
    rw [hM'eq, Submodule.mem_sup] at hz
    obtain ⟨_, ⟨m, rfl⟩, _, hspan, rfl⟩ := hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    obtain ⟨xw, hxw⟩ := hw_loc
    have hsum : ι m + r • (⟨w, hwM'⟩ : M') = ⟨_, hz⟩ := Subtype.ext (by simp [hι m])
    refine ⟨LocalizedModule.mk m 1 + r • xw, ?_⟩
    rw [map_add, LinearMap.map_smul_of_tower, LocalizedModule.map_mk, hxw,
      LocalizedModule.smul'_mk, LocalizedModule.mk_add_mk, Submonoid.smul_def,
      Submonoid.smul_def, Submonoid.coe_one, one_smul, one_smul, mul_one, hsum]
  induction y using LocalizedModule.induction_on with
  | h z t =>
    obtain ⟨x, hx⟩ := hrange z
    refine ⟨Localization.mk (1 : R) t • x, ?_⟩
    rw [LinearMap.map_smul, hx, LocalizedModule.mk_smul_mk, one_smul, mul_one]

private lemma exists_preimage_of_bijective_lt_two
    {R : Type u} {M : Type v} {N : Type w} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [IsTorsionFree R N]
    (hM_S2 : SatisfiesAmbientSerreS 2 R M) (ι : M →ₗ[R] N) (w' : N)
    (hbij_loc : ∀ (p : Ideal R) [p.IsPrime], p.height < 2 →
      Function.Bijective (LocalizedModule.map p.primeCompl ι)) :
    ∃ m : M, ι m = w' := by
  have hN_S1 : SatisfiesAmbientSerreS 1 R N := IsTorsionFree.satisfiesAmbientSerreS_one
  exact (PaperLib.LinearMap.bijective_of_localizedMap_bijective_of_height_lt_two
    ι hM_S2 hN_S1 hbij_loc).2 w'

/-- **Samuel's height-1 intersection property (forward direction)**: over a Noetherian integrally
closed domain `R` with fraction field `K`, if `M` is a finitely generated reflexive `R`-module and
an element `w : K ⊗[R] M` lies in the image of `M_p → K ⊗[R] M` for every height-1 prime `p`,
then `w` lies in the image of `M → K ⊗[R] M`. -/
theorem IsReflexive.mem_range_tensorFraction_of_forall_height_eq_one
    {R : Type u} {M : Type v} {K : Type w} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [IsReflexive R M]
    {w : K ⊗[R] M}
    (hw : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
      w ∈ LinearMap.range (LocalizedModule.toTensorFraction R K M p)) :
    w ∈ LinearMap.range (TensorProduct.mk R K M 1) := by
  let M' : Submodule R (K ⊗[R] M) :=
    LinearMap.range (TensorProduct.mk R K M 1) ⊔ Submodule.span R {w}
  have hfg1 : (LinearMap.range (TensorProduct.mk R K M 1)).FG := by
    rw [← Submodule.map_top]
    exact (Module.Finite.fg_top (R := R) (M := M)).map (TensorProduct.mk R K M 1)
  have : Module.Finite R M' := Module.Finite.iff_fg.mpr (hfg1.sup (Submodule.fg_span_singleton w))
  have : Small.{u} M' := Module.Finite.small R M'
  have : IsTorsionFree R (K ⊗[R] M) := isTorsionFree_tensorFraction
  let e : Shrink.{u} M' ≃ₗ[R] ↥M' := Shrink.linearEquiv R M'
  have : IsTorsionFree R (Shrink.{u} M') := e.injective.moduleIsTorsionFree _ e.map_smul
  have hM_S2 : SatisfiesAmbientSerreS 2 R M :=
    IsReflexive.satisfiesAmbientSerreS_two (R := R) (M := M) inferInstance
  have hwM' : w ∈ M' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  let ι₀ : M →ₗ[R] ↥M' := (TensorProduct.mk R K M 1).codRestrict M' fun m ↦
    Submodule.mem_sup_left ⟨m, rfl⟩
  let ι : M →ₗ[R] Shrink.{u} M' := e.symm.toLinearMap.comp ι₀
  obtain ⟨m, hm⟩ := exists_preimage_of_bijective_lt_two hM_S2 ι (e.symm ⟨w, hwM'⟩) fun p _ hp2 ↦ by
    have h0 := bijective_localizedMap_codRestrict_sup hw M' rfl hwM' ι₀ (fun _ ↦ rfl) p hp2
    have hcomp : LocalizedModule.map p.primeCompl ι =
        (LocalizedModule.map p.primeCompl e.symm.toLinearMap).comp
          (LocalizedModule.map p.primeCompl ι₀) := by
      ext x; induction x using LocalizedModule.induction_on with | h m s => simp [ι]
    rw [hcomp]
    exact ⟨(LocalizedModule.map_injective p.primeCompl _ e.symm.injective).comp h0.1,
      (LocalizedModule.map_surjective p.primeCompl _ e.symm.surjective).comp h0.2⟩
  have hm' : e (ι m) = ⟨w, hwM'⟩ := by simpa only [e.apply_symm_apply] using congrArg e hm
  refine ⟨m, ?_⟩
  have hval := congrArg Subtype.val hm'
  simpa [ι, ι₀] using hval

private lemma bijective_localizedModule_map_of_submonoid_eq {R : Type*} [CommSemiring R]
    (S₁ S₂ : Submonoid R) (hS : S₁ = S₂) {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (l : M →ₗ[R] N)
    (h : Function.Bijective (LocalizedModule.map S₁ l)) :
    Function.Bijective (LocalizedModule.map S₂ l) := by
  subst hS; exact h

/-- **Samuel's height-1 intersection characterization**: over a Noetherian integrally closed domain
`R` with fraction field `K`, a finitely generated `R`-module `M` is reflexive if and only if `M`
is torsion-free and every element of `K ⊗[R] M` lying in the image of `M_p → K ⊗[R] M` for all
height-1 primes `p` lies in the image of `M → K ⊗[R] M`. -/
theorem isReflexive_iff_isTorsionFree_and_forall_height_eq_one
    {R : Type u} {M : Type v} (K : Type w) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsReflexive R M ↔ IsTorsionFree R M ∧
      ∀ w : K ⊗[R] M,
        (∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
          w ∈ LinearMap.range (LocalizedModule.toTensorFraction R K M p)) →
        w ∈ LinearMap.range (TensorProduct.mk R K M 1) := by
  refine ⟨fun h ↦ ⟨h.to_isTorsionFree, fun w hw ↦
    IsReflexive.mem_range_tensorFraction_of_forall_height_eq_one hw⟩, fun ⟨hTF, hw⟩ ↦ ?_⟩
  let E := Dual R (Dual R M)
  let evalM : M →ₗ[R] E := Dual.eval R M
  have : IsTorsionFree R E := inferInstance
  have : IsTorsionFree R (K ⊗[R] E) := isTorsionFree_tensorFraction
  let fK : K ⊗[R] M →ₗ[R] K ⊗[R] E :=
    IsLocalizedModule.map R⁰ (TensorProduct.mk R K M 1) (TensorProduct.mk R K E 1) evalM
  have hfK_bij : Function.Bijective fK := by
    rw [IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective]
    refine bijective_localizedModule_map_of_submonoid_eq (⊥ : Ideal R).primeCompl R⁰
      (by ext x; simp [mem_nonZeroDivisors_iff_ne_zero]) evalM ?_
    exact Ideal.bijective_localizedModule_map_dual_eval_of_height_le_one ⊥ (by simp)
  have hfK_comm : ∀ (p : Ideal R) [p.IsPrime] (x : LocalizedModule p.primeCompl M),
      fK (LocalizedModule.toTensorFraction R K M p x) =
        LocalizedModule.toTensorFraction R K E p (LocalizedModule.map p.primeCompl evalM x) := by
    intro p _ x
    induction x using LocalizedModule.induction_on with
    | h m s =>
      have hs0 : s.1 ≠ 0 := nonZeroDivisors.ne_zero (p.primeCompl_le_nonZeroDivisors s.2)
      apply smul_right_injective (K ⊗[R] E) hs0
      have h1 : s.1 • LocalizedModule.toTensorFraction R K M p (LocalizedModule.mk m s) =
          TensorProduct.mk R K M 1 m := by
        rw [← map_smul, LocalizedModule.smul'_mk, ← Submonoid.smul_def, LocalizedModule.mk_cancel,
          ← LocalizedModule.mkLinearMap_apply, ← LinearMap.comp_apply,
          LocalizedModule.toTensorFraction_comp_mkLinearMap]
      have h2 : s.1 • LocalizedModule.toTensorFraction R K E p
          (LocalizedModule.map p.primeCompl evalM (LocalizedModule.mk m s)) =
          TensorProduct.mk R K E 1 (evalM m) := by
        rw [LocalizedModule.map_mk, ← map_smul, LocalizedModule.smul'_mk, ← Submonoid.smul_def,
          LocalizedModule.mk_cancel, ← LocalizedModule.mkLinearMap_apply, ← LinearMap.comp_apply,
          LocalizedModule.toTensorFraction_comp_mkLinearMap]
      dsimp only
      rw [← map_smul, h1, h2]
      exact IsLocalizedModule.map_apply R⁰ (TensorProduct.mk R K M 1)
        (TensorProduct.mk R K E 1) evalM m
  refine ⟨⟨fun m₁ m₂ hm ↦ ?_, fun Φ ↦ ?_⟩⟩
  · apply TensorProduct.mk_one_injective_of_isTorsionFree (R := R) (K := K) (M := M)
    apply hfK_bij.1
    change fK (TensorProduct.mk R K M 1 m₁) = fK (TensorProduct.mk R K M 1 m₂)
    rw [IsLocalizedModule.map_apply, IsLocalizedModule.map_apply, hm]
  · obtain ⟨w, hwK⟩ := hfK_bij.2 (TensorProduct.mk R K E 1 Φ)
    have hw_loc : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
        w ∈ LinearMap.range (LocalizedModule.toTensorFraction R K M p) := by
      intro p _ hp
      have hbij_p := Ideal.bijective_localizedModule_map_dual_eval_of_height_le_one (M := M) p hp.le
      obtain ⟨x, hx⟩ := hbij_p.2 (LocalizedModule.mk Φ 1)
      refine ⟨x, hfK_bij.1 ?_⟩
      rw [hfK_comm p x, hx, LocalizedModule.toTensorFraction_mk, Submonoid.coe_one, map_one,
        inv_one]
      change TensorProduct.mk R K E 1 Φ = fK w
      exact hwK.symm
    obtain ⟨m, hm⟩ := hw w hw_loc
    refine ⟨m, TensorProduct.mk_one_injective_of_isTorsionFree (R := R) (K := K) (M := E) ?_⟩
    calc TensorProduct.mk R K E 1 (evalM m)
        = fK (TensorProduct.mk R K M 1 m) :=
          (IsLocalizedModule.map_apply R⁰ (TensorProduct.mk R K M 1)
            (TensorProduct.mk R K E 1) evalM m).symm
      _ = fK w := by rw [hm]
      _ = TensorProduct.mk R K E 1 Φ := hwK

/-- **Samuel's height-1 intersection equality**: for a finitely generated reflexive module `M`
over a Noetherian integrally closed domain `R` with fraction field `K`, the image of `M` inside
`K ⊗[R] M` equals the intersection of the images of `M_p` over all primes `p` of height `1`. -/
theorem IsReflexive.range_tensorFraction_eq_iInf
    {R : Type u} {M : Type v} (K : Type w) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [IsReflexive R M] :
    LinearMap.range (TensorProduct.mk R K M 1) =
      ⨅ (p : Ideal R) (_ : p.IsPrime) (_ : p.height = 1),
        LinearMap.range (LocalizedModule.toTensorFraction R K M p) := by
  refine le_antisymm ?_ fun w hw ↦ ?_
  · refine le_iInf₂ fun p _ ↦ le_iInf fun _ ↦
      LocalizedModule.range_tensorProduct_mk_one_le_range_toTensorFraction R K M p
  · simp only [Submodule.mem_iInf] at hw
    exact IsReflexive.mem_range_tensorFraction_of_forall_height_eq_one hw

/-- **Four-way characterization of reflexive modules over Noetherian normal domains**: for a
finitely generated module `M` over a Noetherian integrally closed domain `R` with fraction field
`K`, reflexivity, torsion-freeness plus ambient `(S_2)`, torsion-freeness plus `(S_2)`, and
torsion-freeness plus Samuel's height-1 intersection condition inside `K ⊗[R] M` are all
equivalent. -/
theorem isReflexive_tfae_of_isIntegrallyClosed
    (R : Type u) (M : Type v) (K : Type w) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    List.TFAE [
      IsReflexive R M,
      IsTorsionFree R M ∧ SatisfiesAmbientSerreS 2 R M,
      IsTorsionFree R M ∧ SatisfiesSerreS 2 R M,
      IsTorsionFree R M ∧
        ∀ w : K ⊗[R] M,
          (∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
            w ∈ LinearMap.range (LocalizedModule.toTensorFraction R K M p)) →
          w ∈ LinearMap.range (TensorProduct.mk R K M 1)
    ] := by
  tfae_have 1 ↔ 2 := isReflexive_iff_isTorsionFree_and_satisfiesAmbientSerreS_two
  tfae_have 1 ↔ 3 := isReflexive_iff_isTorsionFree_and_satisfiesSerreS_two
  tfae_have 1 ↔ 4 := isReflexive_iff_isTorsionFree_and_forall_height_eq_one K
  tfae_finish

end SamuelIntersection

end Module

/-! ### Part 4: Sharpness examples -/

section Witnesses

open MvPolynomial

private lemma span_X_zero_X_one_eq_ker_eval :
    Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ), X 1} =
      RingHom.ker (eval ![0, 0]) := by
  refine le_antisymm (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> simp)) fun f hf ↦ ?_
  have hsub : ∀ g : MvPolynomial (Fin 2) ℚ,
      g - C (eval ![0, 0] g) ∈ Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ), X 1} := by
    intro g; induction g using MvPolynomial.induction_on with
    | C a => simp
    | add p q ihp ihq =>
      rw [map_add, map_add, show p + q - (C (eval ![0, 0] p) + C (eval ![0, 0] q)) =
        (p - C (eval ![0, 0] p)) + (q - C (eval ![0, 0] q)) by ring]
      exact Ideal.add_mem _ ihp ihq
    | mul_X p i _ =>
      have hXi : (X i : MvPolynomial (Fin 2) ℚ) ∈
          Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ), X 1} := by
        fin_cases i <;> exact Ideal.subset_span (by simp)
      have hev : eval ![0, 0] (p * X i) = 0 := by fin_cases i <;> simp
      rw [hev, map_zero, sub_zero]; exact Ideal.mul_mem_left _ p hXi
  rw [RingHom.mem_ker] at hf; simpa [hf] using hsub f

private lemma two_le_height_span_X_zero_X_one :
    (2 : ℕ∞) ≤ (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ), X 1}).height := by
  let 𝔪 : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0, X 1}
  have hm_eq : 𝔪 = RingHom.ker (eval ![0, 0]) := span_X_zero_X_one_eq_ker_eval
  have : 𝔪.IsPrime := (hm_eq ▸ RingHom.ker_isMaximal_of_surjective _
    fun c ↦ ⟨C c, by simp⟩).isPrime
  let φ : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ := (aeval ![Polynomial.X, 0]).toRingHom
  let q : Ideal (MvPolynomial (Fin 2) ℚ) := RingHom.ker φ
  have : q.IsPrime := RingHom.ker_isPrime φ
  have hX1_ne : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h ↦ by
    have := congrArg (eval ![0, 1]) h; simp at this
  have hbot_lt_q : (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) < q := lt_of_le_of_ne bot_le fun h ↦ by
    have hX1q : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈ q := by
      change aeval ![Polynomial.X, (0 : Polynomial ℚ)] (X 1) = 0; simp
    rw [← h, Ideal.mem_bot] at hX1q; exact hX1_ne hX1q
  have hq_lt_m : q < 𝔪 := by
    refine lt_of_le_of_ne (fun f hf ↦ ?_) fun h ↦ ?_
    · rw [hm_eq, RingHom.mem_ker]
      have hcomp : (Polynomial.aeval (0 : ℚ)).comp (aeval ![Polynomial.X, (0 : Polynomial ℚ)]) =
          aeval ![0, (0 : ℚ)] := MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp
      have h0 := AlgHom.congr_fun hcomp f
      change Polynomial.aeval (0 : ℚ) (φ f) = eval ![0, 0] f at h0
      rw [RingHom.mem_ker.mp hf, map_zero] at h0; exact h0.symm
    · have hX0m : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈ 𝔪 := Ideal.subset_span (by simp)
      rw [← h] at hX0m
      have hX0q : aeval ![Polynomial.X, (0 : Polynomial ℚ)] (X 0) = 0 := RingHom.mem_ker.mp hX0m
      simp at hX0q
  let s : LTSeries (PrimeSpectrum (MvPolynomial (Fin 2) ℚ)) :=
    { length := 2
      toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨q, ‹_›⟩, ⟨𝔪, ‹_›⟩]
      step := fun i ↦ by fin_cases i <;> assumption }
  have hht := Order.length_le_height (p := s) (x := ⟨𝔪, ‹_›⟩) le_rfl
  rw [← PrimeSpectrum.height_eq_orderHeight] at hht
  simpa [s] using hht

/-- `MvPolynomial (Fin 2) ℚ` is a nontrivial Noetherian integrally closed domain that is reflexive
over itself, satisfies ambient `(S_2)` and `(S_2)`, and equals its height-1 intersection inside
`FractionRing (MvPolynomial (Fin 2) ℚ) ⊗ A`. -/
private theorem mvPolynomial_fin_two_rat_reflexive :
    let A := MvPolynomial (Fin 2) ℚ
    let K := FractionRing A
    Nontrivial A ∧
      _root_.Module.IsReflexive A A ∧
      _root_.Module.SatisfiesAmbientSerreS 2 A A ∧
      _root_.Module.SatisfiesSerreS 2 A A ∧
      LinearMap.range (TensorProduct.mk A K A 1) =
        ⨅ (p : Ideal A) (_ : p.IsPrime) (_ : p.height = 1),
          LinearMap.range (LocalizedModule.toTensorFraction A K A p) := by
  let A := MvPolynomial (Fin 2) ℚ
  let K := FractionRing A
  have : IsRegularRing A := MvPolynomial.isRegularRing_of_isRegularRing ℚ
  have : IsIntegrallyClosed A := TauCeti.IsRegularRing.isIntegrallyClosed _
  refine ⟨inferInstance, inferInstance, Module.satisfiesAmbientSerreS_two_of_isIntegrallyClosed,
    ?_, Module.IsReflexive.range_tensorFraction_eq_iInf K⟩
  exact Module.satisfiesSerreS_iff_satisfiesAmbientSerreS_of_isTorsionFree.mpr
    Module.satisfiesAmbientSerreS_two_of_isIntegrallyClosed

/-- Over `A = MvPolynomial (Fin 2) ℚ`, the origin maximal ideal `𝔪 = Ideal.span {X 0, X 1}` is
nontrivial, finitely generated, and torsion-free, agrees with `A` at every height-1 prime
(`LocalizedModule.map p.primeCompl 𝔪.subtype` is bijective), yet fails Samuel's height-1
intersection property inside `FractionRing A ⊗[A] ↥𝔪`, fails reflexivity, and fails both ambient
`(S_2)` and `(S_2)`. -/
private theorem originIdeal_not_isReflexive :
    let A := MvPolynomial (Fin 2) ℚ
    let K := FractionRing A
    let 𝔪 : Ideal A := Ideal.span {X 0, X 1}
    Nontrivial ↥𝔪 ∧
      _root_.Module.Finite A ↥𝔪 ∧
      _root_.Module.IsTorsionFree A ↥𝔪 ∧
      (∀ (p : Ideal A) [p.IsPrime], p.height = 1 →
        Function.Bijective (LocalizedModule.map p.primeCompl 𝔪.subtype)) ∧
      (∃ w : K ⊗[A] ↥𝔪,
        (∀ (p : Ideal A) [p.IsPrime], p.height = 1 →
          w ∈ LinearMap.range (LocalizedModule.toTensorFraction A K ↥𝔪 p)) ∧
        w ∉ LinearMap.range (TensorProduct.mk A K ↥𝔪 1)) ∧
      ¬ _root_.Module.IsReflexive A ↥𝔪 ∧
      ¬ _root_.Module.SatisfiesAmbientSerreS 2 A ↥𝔪 ∧
      ¬ _root_.Module.SatisfiesSerreS 2 A ↥𝔪 := by
  let A := MvPolynomial (Fin 2) ℚ
  let K := FractionRing A
  let 𝔪 : Ideal A := Ideal.span {X 0, X 1}
  have : IsRegularRing A := MvPolynomial.isRegularRing_of_isRegularRing ℚ
  have : IsIntegrallyClosed A := TauCeti.IsRegularRing.isIntegrallyClosed _
  have hx0_mem : (X (0 : Fin 2) : A) ∈ 𝔪 := Ideal.subset_span (by simp)
  have hx1_mem : (X (1 : Fin 2) : A) ∈ 𝔪 := Ideal.subset_span (by simp)
  have hx0_ne : (X (0 : Fin 2) : A) ≠ 0 := fun h ↦ by
    have := congrArg (eval ![1, 0]) h; simp at this
  have hx1_ne : (X (1 : Fin 2) : A) ≠ 0 := fun h ↦ by
    have := congrArg (eval ![0, 1]) h; simp at this
  have hnt : Nontrivial ↥𝔪 := ⟨⟨⟨X 0, hx0_mem⟩, 0, fun h ↦ hx0_ne (congrArg Subtype.val h)⟩⟩
  have hloc_bij : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 →
      Function.Bijective (LocalizedModule.map p.primeCompl 𝔪.subtype) := by
    intro p _ hp
    refine ⟨LocalizedModule.map_injective p.primeCompl _ 𝔪.injective_subtype, fun y ↦ ?_⟩
    have hnotle : ¬ 𝔪 ≤ p := fun hle ↦ by
      have h2 := two_le_height_span_X_zero_X_one.trans (Ideal.height_mono hle)
      rw [hp] at h2; exact absurd h2 (by decide)
    obtain ⟨s, hs_m, hs_p⟩ := Set.not_subset.mp hnotle
    induction y using LocalizedModule.induction_on with
    | h a t =>
      refine ⟨LocalizedModule.mk ⟨s * a, 𝔪.mul_mem_right a hs_m⟩ (⟨s, hs_p⟩ * t), ?_⟩
      rw [LocalizedModule.map_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, Submodule.coe_subtype,
        smul_eq_mul]
      ring
  let ax0 : K := algebraMap A K (X 0)
  let ax1 : K := algebraMap A K (X 1)
  have hax0 : ax0 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hx0_ne
  have hax1 : ax1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hx1_ne
  let w₀ : K ⊗[A] ↥𝔪 := ax0⁻¹ ⊗ₜ[A] ⟨X 0, hx0_mem⟩
  have hw₀_alt : w₀ = ax1⁻¹ ⊗ₜ[A] ⟨X 1, hx1_mem⟩ := by
    have hsmul_mem : (X (1 : Fin 2) : A) • (⟨X 0, hx0_mem⟩ : ↥𝔪) =
        (X (0 : Fin 2) : A) • ⟨X 1, hx1_mem⟩ := by ext; simp [smul_eq_mul, mul_comm]
    have h1 : ax1 • w₀ = (1 : K) ⊗ₜ[A] ⟨X 1, hx1_mem⟩ := by
      calc ax1 • w₀ = (ax1 * ax0⁻¹) ⊗ₜ[A] ⟨X 0, hx0_mem⟩ := by simp [w₀, TensorProduct.smul_tmul']
        _ = (algebraMap A K (X 1) * ax0⁻¹) ⊗ₜ[A] ⟨X 0, hx0_mem⟩ := rfl
        _ = ax0⁻¹ ⊗ₜ[A] ((X (1 : Fin 2) : A) • (⟨X 0, hx0_mem⟩ : ↥𝔪)) := by
            rw [← Algebra.smul_def, TensorProduct.smul_tmul]
        _ = ax0⁻¹ ⊗ₜ[A] ((X (0 : Fin 2) : A) • ⟨X 1, hx1_mem⟩) := by rw [hsmul_mem]
        _ = (ax0⁻¹ * ax0) ⊗ₜ[A] ⟨X 1, hx1_mem⟩ := by
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
        _ = (1 : K) ⊗ₜ[A] ⟨X 1, hx1_mem⟩ := by rw [inv_mul_cancel₀ hax0]
    simpa only [← mul_smul, inv_mul_cancel₀ hax1, one_smul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one] using congrArg (ax1⁻¹ • ·) h1
  have hw₀_loc : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 →
      w₀ ∈ LinearMap.range (LocalizedModule.toTensorFraction A K ↥𝔪 p) := by
    intro p _ hp
    have hnotle : ¬ 𝔪 ≤ p := fun hle ↦ by
      have h2 := two_le_height_span_X_zero_X_one.trans (Ideal.height_mono hle)
      rw [hp] at h2; exact absurd h2 (by decide)
    by_cases hx0p : (X (0 : Fin 2) : A) ∈ p
    · have hx1p : (X (1 : Fin 2) : A) ∉ p := fun hx1p ↦ hnotle <| Ideal.span_le.mpr <| by
        rintro _ (rfl | rfl) <;> assumption
      exact ⟨LocalizedModule.mk ⟨X 1, hx1_mem⟩ ⟨X 1, hx1p⟩, by
        rw [LocalizedModule.toTensorFraction_mk, ← hw₀_alt]⟩
    · exact ⟨LocalizedModule.mk ⟨X 0, hx0_mem⟩ ⟨X 0, hx0p⟩, by
        rw [LocalizedModule.toTensorFraction_mk]⟩
  have hw₀_notMem : w₀ ∉ LinearMap.range (TensorProduct.mk A K ↥𝔪 1) := by
    let φ : K ⊗[A] ↥𝔪 →ₗ[A] K := TensorProduct.lift
      { toFun := fun k ↦
          { toFun := fun x ↦ k * algebraMap A K x.1
            map_add' := fun _ _ ↦ by simp [mul_add]
            map_smul' := fun _ _ ↦ by
              simp only [RingHom.id_apply, SetLike.val_smul, smul_eq_mul, map_mul, Algebra.smul_def]
              ring }
        map_add' := fun _ _ ↦ by ext; simp [add_mul]
        map_smul' := fun _ _ ↦ by ext; simp [Algebra.smul_def, mul_assoc] }
    intro ⟨m, hm⟩
    have hφ1 : φ w₀ = 1 := inv_mul_cancel₀ hax0
    have hφ2 : φ (TensorProduct.mk A K ↥𝔪 1 m) = algebraMap A K m.1 := one_mul _
    have hm1 : m.1 = 1 :=
      IsFractionRing.injective A K ((hφ2.symm.trans (hm ▸ hφ1)).trans (map_one _).symm)
    have h1m : (1 : A) ∈ Ideal.span {(X (0 : Fin 2) : A), X 1} := hm1 ▸ m.2
    rw [span_X_zero_X_one_eq_ker_eval, RingHom.mem_ker] at h1m; simp at h1m
  have hnotRefl : ¬ _root_.Module.IsReflexive A ↥𝔪 := fun _ ↦
    hw₀_notMem (Module.IsReflexive.mem_range_tensorFraction_of_forall_height_eq_one hw₀_loc)
  have hnotAmbS2 : ¬ _root_.Module.SatisfiesAmbientSerreS 2 A ↥𝔪 := fun hS2 ↦
    hnotRefl (Module.isReflexive_iff_isTorsionFree_and_satisfiesAmbientSerreS_two.mpr
      ⟨inferInstance, hS2⟩)
  have hnotS2 : ¬ _root_.Module.SatisfiesSerreS 2 A ↥𝔪 := fun hS2 ↦
    hnotRefl (Module.isReflexive_iff_isTorsionFree_and_satisfiesSerreS_two.mpr
      ⟨inferInstance, hS2⟩)
  exact ⟨hnt, inferInstance, inferInstance, hloc_bij, ⟨w₀, hw₀_loc, hw₀_notMem⟩, hnotRefl,
    hnotAmbS2, hnotS2⟩

end Witnesses

end PaperLib
