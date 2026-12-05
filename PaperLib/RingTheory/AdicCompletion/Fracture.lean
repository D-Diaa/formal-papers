/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Localization.Away.Basic

import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Fracture
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Principal Module Localization–Completion Fracture Squares and Sharpness

For a commutative ring `R` and `r : R`, write `I = Ideal.span {r}`, `R_r = Localization.Away r`,
`R̂ = AdicCompletion I R`, and `M̂ = AdicCompletion I M`. Extending the ring-level fracture theory
to arbitrary `R`-modules without Noetherianity or separatedness assumptions,
`PaperLib.RingTheory.AdicCompletion.Fracture` establishes:

1. **Unconditional overlap surjectivity**: the canonical localization–completion difference map
   `PaperLib.AdicCompletion.fractureDiff r M : M[1/r] × M̂ →ₗ[R] M̂[1/r]` is surjective for
   every `R`-module `M`.
2. **Short exactness under scalar regularity**: when `r` is `M`-regular (`IsSMulRegular M r`),
   `PaperLib.AdicCompletion.fractureIncl r M : M →ₗ[R] M[1/r] × M̂` is injective, compatible pairs
   lift uniquely, and `PaperLib.AdicCompletion.fractureKerLinearEquiv` identifies
   `M ≃ₗ[R] ker (PaperLib.AdicCompletion.fractureDiff r M)`.
3. **Sharpness on `AwayQuotient`**: for any commutative ring `R` and regular non-unit `r : R`,
   `PaperLib.AdicCompletion.AwayQuotient R r = R[1/r] ⧸ R` is `Nontrivial` while both its
   localization away from `r` and its `(r)`-adic completion are `Subsingleton`, so
   `PaperLib.AdicCompletion.fractureIncl r (AwayQuotient R r)` fails to be injective (instantiated
   at `(ℤ, 2)` on the Prüfer `2`-group `ℤ[1/2] ⧸ ℤ`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AdicCompletion.localizedCompletionMap`: canonical `R`-linear map `M[1/r] →ₗ[R] M̂[1/r]`
  induced by `AdicCompletion.of`.
* `PaperLib.AdicCompletion.IsFractureCompatible`: compatibility predicate on `M[1/r] × M̂`.
* `PaperLib.AdicCompletion.fractureIncl`, `PaperLib.AdicCompletion.fractureDiff`: diagonal
  inclusion `M →ₗ[R] M[1/r] × M̂` and overlap difference map `M[1/r] × M̂ →ₗ[R] M̂[1/r]`.
* `PaperLib.AdicCompletion.fractureKerLinearEquiv`: canonical `R`-linear isomorphism
  `M ≃ₗ[R] LinearMap.ker (PaperLib.AdicCompletion.fractureDiff r M)` when `r` is `M`-regular.
* `PaperLib.AdicCompletion.AwayQuotient`: the quotient `R`-module
  `Localization.Away r ⧸ LinearMap.range (Algebra.linearMap R (Localization.Away r))`.

## Main results

* `PaperLib.AdicCompletion.localizedCompletionMap_def`,
  `PaperLib.AdicCompletion.localizedCompletionMap_mk`,
  `PaperLib.AdicCompletion.localizedCompletionMap_mkLinearMap`,
  `PaperLib.AdicCompletion.isFractureCompatible_iff`,
  `PaperLib.AdicCompletion.fractureIncl_def`, `PaperLib.AdicCompletion.fractureIncl_apply`,
  `PaperLib.AdicCompletion.fractureDiff_def`, `PaperLib.AdicCompletion.fractureDiff_apply`,
  `PaperLib.AdicCompletion.fractureDiff_comp_fractureIncl`,
  `PaperLib.AdicCompletion.fractureDiff_fractureIncl`: basic API and complex vanishing
  `fractureDiff ∘ₗ fractureIncl = 0`.
* `PaperLib.AdicCompletion.exists_localizedModule_sub_adicCompletion`,
  `PaperLib.AdicCompletion.fractureDiff_surjective`: unconditional overlap surjectivity.
* `PaperLib.AdicCompletion.existsUnique_localizedModule_adicCompletion_lift`,
  `PaperLib.AdicCompletion.fractureIncl_injective`,
  `PaperLib.AdicCompletion.exact_fractureIncl_fractureDiff`,
  `PaperLib.AdicCompletion.fractureKerLinearEquiv_def`,
  `PaperLib.AdicCompletion.fractureKerLinearEquiv_apply`,
  `PaperLib.AdicCompletion.fractureIncl_fractureKerLinearEquiv_symm`,
  `PaperLib.AdicCompletion.fractureKerLinearEquiv_symm_fractureIncl`: unique lifting, injectivity,
  exactness, and kernel equivalence under `IsSMulRegular M r`.
* `PaperLib.AdicCompletion.nontrivial_awayQuotient`,
  `PaperLib.AdicCompletion.subsingleton_localizedModule_awayQuotient`,
  `PaperLib.AdicCompletion.subsingleton_adicCompletion_awayQuotient`,
  `PaperLib.AdicCompletion.not_injective_fractureIncl_awayQuotient`: general sharpness showing
  that `IsSMulRegular M r` cannot be omitted in `fractureIncl_injective`.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co.
* [D. Ferrand, *Conducteur, descente et pincement*][ferrand03] (2003), Bulletin de la Société
  mathématique de France, doi:10.24033/bsmf.2455.

## Tags

adic completion, localization, fracture square, Beauville–Laszlo, Prüfer group, regular scalar
-/

public section

/-! ### Part 1: Module-level principal localization–completion fracture -/

namespace PaperLib.AdicCompletion

open _root_.AdicCompletion (of eval eval_of evalₐ pow_smul_top_eq_ker_eval)

section ModuleFracture
variable {R : Type*} [CommRing R] (r : R) (M : Type*) [AddCommGroup M] [Module R M]

/-- Canonical `R`-linear map `M[1/r] → M̂[1/r]` induced by `AdicCompletion.of`. -/
noncomputable def localizedCompletionMap :
    LocalizedModule (.powers r) M →ₗ[R]
      LocalizedModule (.powers r) (AdicCompletion (Ideal.span {r}) M) :=
  IsLocalizedModule.map (.powers r) (LocalizedModule.mkLinearMap (.powers r) M)
    (LocalizedModule.mkLinearMap (.powers r) (AdicCompletion (Ideal.span {r}) M))
    (of (Ideal.span {r}) M)

/-- Definitional unfolding of `PaperLib.AdicCompletion.localizedCompletionMap`. -/
theorem localizedCompletionMap_def : localizedCompletionMap r M =
    IsLocalizedModule.map (.powers r) (LocalizedModule.mkLinearMap (.powers r) M)
      (LocalizedModule.mkLinearMap (.powers r) (AdicCompletion (Ideal.span {r}) M))
      (of (Ideal.span {r}) M) := by rfl

/-- Action of `PaperLib.AdicCompletion.localizedCompletionMap` on `LocalizedModule.mk m s`. -/
@[simp, grind =] theorem localizedCompletionMap_mk (m : M) (s : Submonoid.powers r) :
    localizedCompletionMap r M (LocalizedModule.mk m s) =
      LocalizedModule.mk (of (Ideal.span {r}) M m) s :=
  IsLocalizedModule.map_LocalizedModules (.powers r) (of (Ideal.span {r}) M) m s

/-- Evaluation of `localizedCompletionMap` on `LocalizedModule.mkLinearMap`. -/
@[grind =] theorem localizedCompletionMap_mkLinearMap (m : M) :
    localizedCompletionMap r M (LocalizedModule.mkLinearMap (.powers r) M m) =
      LocalizedModule.mkLinearMap (.powers r) (AdicCompletion (Ideal.span {r}) M)
        (of (Ideal.span {r}) M m) :=
  IsLocalizedModule.map_apply (.powers r) (LocalizedModule.mkLinearMap (.powers r) M)
    (LocalizedModule.mkLinearMap (.powers r) (AdicCompletion (Ideal.span {r}) M))
    (of (Ideal.span {r}) M) m

variable {M} in
/-- Compatibility of `a ∈ M[1/r]` and `b ∈ M̂` in the principal overlap `M̂[1/r]`. -/
def IsFractureCompatible (a : LocalizedModule (.powers r) M)
    (b : AdicCompletion (Ideal.span {r}) M) : Prop :=
  localizedCompletionMap r M a =
    LocalizedModule.mkLinearMap (.powers r) (AdicCompletion (Ideal.span {r}) M) b

variable {r M} in
/-- Characterization of `IsFractureCompatible` as equality in `M̂[1/r]`. -/
@[simp, grind =] theorem isFractureCompatible_iff {a : LocalizedModule (.powers r) M}
    {b : AdicCompletion (Ideal.span {r}) M} :
    IsFractureCompatible r a b ↔ localizedCompletionMap r M a =
      LocalizedModule.mkLinearMap (.powers r) (AdicCompletion (Ideal.span {r}) M) b := by rfl

/-- Diagonal `R`-linear map `M →ₗ[R] M[1/r] × M̂`. -/
noncomputable def fractureIncl :
    M →ₗ[R] LocalizedModule (.powers r) M × AdicCompletion (Ideal.span {r}) M :=
  (LocalizedModule.mkLinearMap (.powers r) M).prod (of (Ideal.span {r}) M)

/-- Definitional unfolding of `PaperLib.AdicCompletion.fractureIncl`. -/
theorem fractureIncl_def : fractureIncl r M =
    (LocalizedModule.mkLinearMap (.powers r) M).prod (of (Ideal.span {r}) M) := by rfl

/-- Evaluation of `PaperLib.AdicCompletion.fractureIncl` on an element `m : M`. -/
@[simp, grind =] theorem fractureIncl_apply (m : M) : fractureIncl r M m =
    (LocalizedModule.mkLinearMap (.powers r) M m, of (Ideal.span {r}) M m) := by rfl

/-- Overlap difference `R`-linear map `(a, b) ↦ localizedCompletionMap a - mkLinearMap b`. -/
noncomputable def fractureDiff :
    LocalizedModule (.powers r) M × AdicCompletion (Ideal.span {r}) M →ₗ[R]
      LocalizedModule (.powers r) (AdicCompletion (Ideal.span {r}) M) :=
  (localizedCompletionMap r M).coprod
    (-LocalizedModule.mkLinearMap (.powers r) (AdicCompletion (Ideal.span {r}) M))

/-- Definitional unfolding of `PaperLib.AdicCompletion.fractureDiff`. -/
theorem fractureDiff_def : fractureDiff r M = (localizedCompletionMap r M).coprod
    (-LocalizedModule.mkLinearMap (.powers r) (AdicCompletion (Ideal.span {r}) M)) := by rfl

/-- Evaluation of `PaperLib.AdicCompletion.fractureDiff` on a pair `x : M[1/r] × M̂`. -/
@[simp, grind =] theorem fractureDiff_apply
    (x : LocalizedModule (.powers r) M × AdicCompletion (Ideal.span {r}) M) :
    fractureDiff r M x = localizedCompletionMap r M x.1 -
      LocalizedModule.mkLinearMap (.powers r) (AdicCompletion (Ideal.span {r}) M) x.2 :=
  (sub_eq_add_neg _ _).symm

/-- `fractureDiff ∘ₗ fractureIncl = 0` unconditionally for all `r` and `M`. -/
@[simp] theorem fractureDiff_comp_fractureIncl : fractureDiff r M ∘ₗ fractureIncl r M = 0 := by
  ext m; rw [LinearMap.comp_apply, fractureIncl_apply, fractureDiff_apply,
    localizedCompletionMap_mkLinearMap, sub_self, LinearMap.zero_apply]

/-- Elementwise vanishing `fractureDiff r M (fractureIncl r M m) = 0`. -/
@[grind =] theorem fractureDiff_fractureIncl (m : M) :
    fractureDiff r M (fractureIncl r M m) = 0 :=
  LinearMap.congr_fun (fractureDiff_comp_fractureIncl r M) m

variable {M} in
/-- Every element of `M̂[1/r]` is unconditionally a difference from `M[1/r]` and `M̂`. -/
theorem exists_localizedModule_sub_adicCompletion
    (z : LocalizedModule (.powers r) (AdicCompletion (Ideal.span {r}) M)) :
    ∃ (a : LocalizedModule (.powers r) M) (b : AdicCompletion (Ideal.span {r}) M),
      localizedCompletionMap r M a -
        LocalizedModule.mkLinearMap (.powers r) (AdicCompletion (Ideal.span {r}) M) b = z := by
  let I : Ideal R := Ideal.span {r}; let S : Submonoid R := .powers r
  induction z using LocalizedModule.induction_on with | h c s =>
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (⟨r ^ n, pow_mem (Submonoid.mem_powers r) n⟩ : S) = s :=
    ⟨s.2.choose, Subtype.ext s.2.choose_spec⟩
  obtain ⟨m₀, hm₀⟩ := Submodule.Quotient.mk_surjective _ (eval I M n c)
  have hker : c - of I M m₀ ∈ LinearMap.ker (eval I M n) := by
    rw [LinearMap.mem_ker, map_sub, ← hm₀, eval_of, Submodule.mkQ_apply, sub_self]
  rw [← pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton r), Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hker
  obtain ⟨b, -, hb⟩ := hker
  refine ⟨LocalizedModule.mk m₀ ⟨r ^ n, pow_mem (Submonoid.mem_powers r) n⟩, -b, ?_⟩
  rw [localizedCompletionMap_mk, map_neg, sub_neg_eq_add, LocalizedModule.mkLinearMap_apply,
    LocalizedModule.mk_add_mk, mul_one, one_smul]
  congr 1; change of I M m₀ + r ^ n • b = c; rw [hb, add_sub_cancel]

/-- The overlap difference map `fractureDiff r M` is unconditionally surjective. -/
theorem fractureDiff_surjective : Function.Surjective (fractureDiff r M) := fun z ↦ by
  obtain ⟨a, b, hab⟩ := exists_localizedModule_sub_adicCompletion r z
  exact ⟨(a, b), by rw [fractureDiff_apply, hab]⟩
end ModuleFracture
section RegularModuleFracture
variable {R : Type*} [CommRing R] {r : R} {M : Type*} [AddCommGroup M] [Module R M]

/-- When `r` is `M`-regular, every compatible pair in `M[1/r] × M̂` lifts uniquely to `M`. -/
theorem existsUnique_localizedModule_adicCompletion_lift (hr : IsSMulRegular M r)
    (a : LocalizedModule (.powers r) M) (b : AdicCompletion (Ideal.span {r}) M)
    (hab : IsFractureCompatible r a b) :
    ∃! m : M, LocalizedModule.mkLinearMap (.powers r) M m = a ∧ of (Ideal.span {r}) M m = b := by
  let I : Ideal R := Ideal.span {r}; let S : Submonoid R := .powers r
  have hrC : IsSMulRegular (AdicCompletion I M) r := hr.adicCompletion
  have hinjM : Function.Injective (LocalizedModule.mkLinearMap S M) := by
    rw [IsLocalizedModule.injective_iff_isRegular S]; rintro ⟨_, n, rfl⟩; exact hr.pow n
  have hinjC : Function.Injective (LocalizedModule.mkLinearMap S (AdicCompletion I M)) := by
    rw [IsLocalizedModule.injective_iff_isRegular S]; rintro ⟨_, n, rfl⟩; exact hrC.pow n
  obtain ⟨n, c, hc⟩ := IsLocalizedModule.Away.surj (LocalizedModule.mkLinearMap S M) r a
  have hcb : of I M c = r ^ n • b := hinjC <| by
    have h1 := congrArg (localizedCompletionMap r M) hc
    rw [map_smul, localizedCompletionMap_mkLinearMap, isFractureCompatible_iff.mp hab,
      ← map_smul] at h1; exact h1.symm
  have hc_eval : eval I M n (of I M c) = 0 := by
    have hmem : of I M c ∈ (I ^ n • ⊤ : Submodule R (AdicCompletion I M)) := by
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]; exact ⟨b, Submodule.mem_top, hcb.symm⟩
    rwa [pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton r), LinearMap.mem_ker] at hmem
  rw [eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hc_eval
  obtain ⟨m, -, hm⟩ := hc_eval
  have ha : LocalizedModule.mkLinearMap S M m = a :=
    IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap S M)
      (⟨r ^ n, pow_mem (Submonoid.mem_powers r) n⟩ : S)
      (by change r ^ n • _ = r ^ n • a; rw [← map_smul, hm, hc])
  have hb : of I M m = b := (hrC.pow n) (by
    change r ^ n • of I M m = r ^ n • b; rw [← (of I M).map_smul, hm, hcb])
  exact ⟨m, ⟨ha, hb⟩, fun m' hm' ↦ hinjM (hm'.1.trans ha.symm)⟩

/-- When `r` is `M`-regular, `fractureIncl r M : M →ₗ[R] M[1/r] × M̂` is injective. -/
theorem fractureIncl_injective (hr : IsSMulRegular M r) :
    Function.Injective (fractureIncl r M) := fun x _ hxy ↦
  (existsUnique_localizedModule_adicCompletion_lift hr _ _
    (localizedCompletionMap_mkLinearMap r M x)).unique ⟨rfl, rfl⟩
    ⟨(congrArg Prod.fst hxy).symm, (congrArg Prod.snd hxy).symm⟩

/-- When `r` is `M`-regular, `M → M[1/r] × M̂ → M̂[1/r]` is exact at the middle term. -/
theorem exact_fractureIncl_fractureDiff (hr : IsSMulRegular M r) :
    Function.Exact (fractureIncl r M) (fractureDiff r M) := fun y ↦
  ⟨fun hy ↦ by
    rw [fractureDiff_apply, sub_eq_zero, ← isFractureCompatible_iff] at hy
    obtain ⟨m, hm, -⟩ := existsUnique_localizedModule_adicCompletion_lift hr y.1 y.2 hy
    exact ⟨m, Prod.ext hm.1 hm.2⟩,
   by rintro ⟨m, rfl⟩; exact fractureDiff_fractureIncl r M m⟩

variable (r M) in
/-- When `r` is `M`-regular, `fractureIncl r M` restricts to `M ≃ₗ[R] ker (fractureDiff r M)`. -/
noncomputable def fractureKerLinearEquiv (hr : IsSMulRegular M r) :
    M ≃ₗ[R] LinearMap.ker (fractureDiff r M) :=
  LinearEquiv.ofBijective ((fractureIncl r M).codRestrict (LinearMap.ker (fractureDiff r M))
    fun m ↦ LinearMap.mem_ker.mpr (fractureDiff_fractureIncl r M m))
    ⟨fun _ _ hxy ↦ fractureIncl_injective hr (congrArg Subtype.val hxy), fun y ↦ by
      obtain ⟨m, hm⟩ := (exact_fractureIncl_fractureDiff hr y.val).mp y.property
      exact ⟨m, Subtype.ext hm⟩⟩

/-- Definitional unfolding of `PaperLib.AdicCompletion.fractureKerLinearEquiv`. -/
theorem fractureKerLinearEquiv_def (hr : IsSMulRegular M r) :
    (fractureKerLinearEquiv r M hr).toLinearMap = (fractureIncl r M).codRestrict
      (LinearMap.ker (fractureDiff r M))
      fun m ↦ LinearMap.mem_ker.mpr (fractureDiff_fractureIncl r M m) := by rfl

/-- Evaluation of `PaperLib.AdicCompletion.fractureKerLinearEquiv` on `m : M`. -/
@[simp, grind =] theorem fractureKerLinearEquiv_apply (hr : IsSMulRegular M r) (m : M) :
    fractureKerLinearEquiv r M hr m =
      ⟨fractureIncl r M m, LinearMap.mem_ker.mpr (fractureDiff_fractureIncl r M m)⟩ := by rfl

/-- `fractureIncl` right-inverts `(fractureKerLinearEquiv r M hr).symm`. -/
@[grind =] theorem fractureIncl_fractureKerLinearEquiv_symm (hr : IsSMulRegular M r)
    (y : LinearMap.ker (fractureDiff r M)) :
    fractureIncl r M ((fractureKerLinearEquiv r M hr).symm y) = y.val :=
  congrArg Subtype.val ((fractureKerLinearEquiv r M hr).apply_symm_apply y)

/-- `(fractureKerLinearEquiv r M hr).symm` left-inverts `fractureIncl`. -/
@[grind =] theorem fractureKerLinearEquiv_symm_fractureIncl (hr : IsSMulRegular M r) (m : M) :
    (fractureKerLinearEquiv r M hr).symm
      ⟨fractureIncl r M m, LinearMap.mem_ker.mpr (fractureDiff_fractureIncl r M m)⟩ = m :=
  (fractureKerLinearEquiv r M hr).symm_apply_apply m
end RegularModuleFracture

/-! ### Part 2: Sharpness on `AwayQuotient` -/

section Sharpness

/-- Quotient `R`-module `R[1/r] ⧸ image(R → R[1/r])` (`ℤ[1/2] ⧸ ℤ` at `(ℤ, 2)`). -/
abbrev AwayQuotient (R : Type*) [CommRing R] (r : R) : Type _ :=
  Localization.Away r ⧸ LinearMap.range (Algebra.linearMap R (Localization.Away r))

/-- Localizing `AwayQuotient R r` away from `r` yields a `Subsingleton` module. -/
theorem subsingleton_localizedModule_awayQuotient {R : Type*} [CommRing R] (r : R) :
    Subsingleton (LocalizedModule (.powers r) (AwayQuotient R r)) := by
  rw [LocalizedModule.subsingleton_iff]; intro q
  induction q using Submodule.Quotient.induction_on with | H x =>
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj r x
  refine ⟨r ^ n, pow_mem (Submonoid.mem_powers r) n, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact ⟨c, by rw [Algebra.linearMap_apply, ← hc, Algebra.smul_def, map_pow, mul_comm]⟩

/-- The `(r)`-adic completion of `AwayQuotient R r` is `Subsingleton`. -/
theorem subsingleton_adicCompletion_awayQuotient {R : Type*} [CommRing R] (r : R) :
    Subsingleton (AdicCompletion (Ideal.span {r}) (AwayQuotient R r)) := by
  let M := AwayQuotient R r
  have hsurj : Function.Surjective (fun q : M ↦ r • q) := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | H x =>
    obtain ⟨y, rfl⟩ := (TauCeti.bijective_smul_of_localizationAwayModule
      (R := R) (M := Localization.Away r) (r := r)).2 x
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  refine ⟨fun a b ↦ _root_.AdicCompletion.ext fun n ↦ ?_⟩
  have _ : Subsingleton (M ⧸ ((Ideal.span {r}) ^ n • ⊤ : Submodule R M)) := by
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]; intro q _
    obtain ⟨p, hp⟩ := (hsurj.iterate n) q; rw [smul_iterate] at hp
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]; exact ⟨p, Submodule.mem_top, hp⟩
  exact Subsingleton.elim _ _

/-- When `r : R` is regular and not a unit, `AwayQuotient R r` is `Nontrivial`. -/
theorem nontrivial_awayQuotient {R : Type*} [CommRing R] {r : R}
    (hr : IsRegular r) (hnu : ¬ IsUnit r) : Nontrivial (AwayQuotient R r) := by
  have _ : Nontrivial R := ⟨⟨1, 0, fun h ↦ hnu ⟨⟨r, 0, by rw [mul_zero, h],
    by rw [zero_mul, h]⟩, rfl⟩⟩⟩
  refine ⟨⟨Submodule.Quotient.mk (IsLocalization.Away.invSelf r), 0, fun h ↦ hnu ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at h; obtain ⟨z, hz⟩ := h
  refine isUnit_iff_exists_inv.mpr ⟨z, IsLocalization.injective (Localization.Away r)
    (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp hr)) ?_⟩
  rw [map_mul, Algebra.linearMap_apply] at *; rw [hz, IsLocalization.Away.mul_invSelf, map_one]

/-- Sharpness of scalar regularity in the fracture sequence: when `r : R` is regular and not a
unit, `fractureIncl r (AwayQuotient R r)` is not injective. -/
theorem not_injective_fractureIncl_awayQuotient {R : Type*} [CommRing R] {r : R}
    (hr : IsRegular r) (hnu : ¬ IsUnit r) :
    ¬ Function.Injective (fractureIncl r (AwayQuotient R r)) := by
  have ⟨x, y, hxy⟩ := nontrivial_awayQuotient hr hnu
  have _ := subsingleton_localizedModule_awayQuotient r
  have _ := subsingleton_adicCompletion_awayQuotient r
  exact fun hinj ↦ hxy (hinj (Subsingleton.elim _ _))
end Sharpness

/-! ### Part 3: Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma isRegular_two_int : IsRegular (2 : ℤ) := isRegular_iff_ne_zero.mpr (by decide)

private lemma adicCompletion_int_two_one_ne_zero :
    (1 : AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ) ≠ 0 := fun h10 ↦ by
  have hev := congrArg (RingHom.toAddMonoidHom (evalₐ (Ideal.span {(2 : ℤ)}) 1).toRingHom) h10
  change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)} ^ 1) 1 =
    Ideal.Quotient.mk (Ideal.span {(2 : ℤ)} ^ 1) 0 at hev
  rw [pow_one, Ideal.Quotient.eq, sub_zero, Ideal.mem_span_singleton] at hev
  obtain ⟨k, hk⟩ := hev; omega

-- Positive fracture witness at `(ℤ, 2)`: nontrivial corners, injective `fractureIncl`, and
-- compatible `(1, 1)`.
example :
    Nontrivial (LocalizedModule (.powers (2 : ℤ)) ℤ) ∧
      Nontrivial (AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ) ∧
      Function.Injective (fractureIncl (2 : ℤ) ℤ) ∧
      IsFractureCompatible (2 : ℤ) (LocalizedModule.mkLinearMap (.powers (2 : ℤ)) ℤ 1)
        (of (Ideal.span {(2 : ℤ)}) ℤ 1) := by
  refine ⟨⟨⟨LocalizedModule.mk 1 1, 0, fun h ↦ ?_⟩⟩, ⟨⟨1, 0, adicCompletion_int_two_one_ne_zero⟩⟩,
    fractureIncl_injective isRegular_two_int.isSMulRegular,
    localizedCompletionMap_mkLinearMap (2 : ℤ) ℤ 1⟩
  rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (2 : ℤ)), LocalizedModule.mk_eq] at h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := h
  simp only [one_smul, smul_zero, Submonoid.smul_def, smul_eq_mul, mul_one] at hn
  exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) hn

-- Negative compatibility witness at `(ℤ, 2)`: `(0, 1) ∈ ℤ[1/2] × ℤ_2` is incompatible.
example :
    ¬ IsFractureCompatible (2 : ℤ) (0 : LocalizedModule (.powers (2 : ℤ)) ℤ)
      (1 : AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ) := fun h ↦ by
  obtain ⟨m, ⟨hm_loc, hm_comp⟩, -⟩ :=
    existsUnique_localizedModule_adicCompletion_lift isRegular_two_int.isSMulRegular _ _ h
  rw [LocalizedModule.mkLinearMap_apply,
    ← LocalizedModule.zero_mk (1 : Submonoid.powers (2 : ℤ)), LocalizedModule.mk_eq] at hm_loc
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hm_loc
  simp only [one_smul, smul_zero, Submonoid.smul_def, smul_eq_mul] at hn
  have hm0 := (mul_eq_zero.mp hn).resolve_left (pow_ne_zero n (by decide : (2 : ℤ) ≠ 0))
  exact adicCompletion_int_two_one_ne_zero (by rw [← hm_comp, hm0]; exact LinearMap.map_zero _)

-- Prüfer `2`-group sharpness witness: `AwayQuotient ℤ 2 = ℤ[1/2] ⧸ ℤ` is `Nontrivial`, both its
-- localization away from `2` and `(2)`-adic completion are `Subsingleton`, and `fractureIncl` fails
-- to be injective.
example :
    Nontrivial (AwayQuotient ℤ (2 : ℤ)) ∧
      Subsingleton (LocalizedModule (.powers (2 : ℤ)) (AwayQuotient ℤ (2 : ℤ))) ∧
      Subsingleton (AdicCompletion (Ideal.span {(2 : ℤ)}) (AwayQuotient ℤ (2 : ℤ))) ∧
      ¬ Function.Injective (fractureIncl (2 : ℤ) (AwayQuotient ℤ (2 : ℤ))) := by
  have hnu : ¬ IsUnit (2 : ℤ) := fun h ↦ by
    rcases Int.isUnit_iff.mp h with h1 | h1 <;> exact absurd h1 (by decide)
  have h1 := nontrivial_awayQuotient isRegular_two_int hnu
  have h2 : Subsingleton (LocalizedModule (.powers (2 : ℤ)) (AwayQuotient ℤ (2 : ℤ))) := by
    convert subsingleton_localizedModule_awayQuotient (2 : ℤ); exact Subsingleton.elim _ _
  have h3 : Subsingleton (AdicCompletion (Ideal.span {(2 : ℤ)}) (AwayQuotient ℤ (2 : ℤ))) := by
    convert subsingleton_adicCompletion_awayQuotient (2 : ℤ); exact Subsingleton.elim _ _
  refine ⟨h1, h2, h3, fun hinj ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := h1
  exact hxy (hinj (Subsingleton.elim _ _))
end Witnesses
end PaperLib.AdicCompletion
