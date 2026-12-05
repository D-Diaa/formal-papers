/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.LocalRing.Pullback
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.Algebra.Module.LocalizedModule.Pullback
import TauCeti.RingTheory.AdicCompletion.Exactness
import TauCeti.RingTheory.AdicCompletion.Fracture

/-!
# Beauville–Laszlo Reconstruction of Modules and Algebras Without Noetherianity

For a commutative ring `R` and `r : R`, write `I = Ideal.span {r}`, `R_r = Localization.Away r`,
`R̂ = AdicCompletion I R`, and `R̂_r = Localization.Away (algebraMap R R̂ r)`. Extending
`PaperLib.RingTheory.AdicCompletion.Fracture`, `TauCeti.RingTheory.AdicCompletion.Fracture`, and
`TauCeti.Algebra.Module.LocalizedModule.Pullback`, this module establishes without Noetherianity:

1. **Beauville–Laszlo reconstruction of modules**: for compatible data `(M₁, M₂, P, f, g)` over
   `(R_r, R̂, R̂_r)`, `f.coprod (-g)` is surjective onto `P`, `K = ker (f.coprod (-g))` satisfies
   `K[1/r] ≃ₗ[R_r] M₁`, `K ⧸ r^n K ≃ₗ[R] M₂ ⧸ r^n M₂`, and `K̂ ≃ₗ[R̂] M̂₂` (`K̂ ≃ₗ[R̂] M₂` when
   `M₂` is `(r)`-adically complete), and `r` is `K`-regular if and only if `r` is `M₂`-regular.
2. **Beauville–Laszlo glueing of algebras**: for commutative algebras `(B₁, B₂, C, f, g)`, the
   fibre-product `R`-subalgebra `B = AlgHom.pullback f g` satisfies `IsLocalization.Away` to `B₁`,
   `R`-algebra equivalences modulo `r ^ n`, and canonical `R̂`-algebra equivalences `B̂ ≃ₐ[R̂] B̂₂`
   (`PaperLib.AlgHom.pullbackCompletionAlgEquiv`) and `B̂ ≃ₐ[R̂] B₂`
   (`PaperLib.AlgHom.pullbackCompleteAlgEquiv`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearMap.beauvilleLaszloLocalizedEquiv`: explicit `R_r`-linear equivalence
  `K[1/r] ≃ₗ[R_r] M₁`.
* `PaperLib.LinearMap.beauvilleLaszloModPowEquiv`: explicit `R`-linear equivalence
  `K ⧸ r^n K ≃ₗ[R] M₂ ⧸ r^n M₂`.
* `PaperLib.LinearMap.beauvilleLaszloCompletionEquiv`,
  `PaperLib.LinearMap.beauvilleLaszloCompleteEquiv`: canonical `R̂`-linear equivalences
  `K̂ ≃ₗ[R̂] M̂₂` and `K̂ ≃ₗ[R̂] M₂`.
* `PaperLib.AlgHom.toAwayLinearMap`: `R_r`-linear lift of an `R`-algebra map between
  `R_r`-algebras.
* `PaperLib.AdicCompletion.spanAlgebra`: canonical `R̂`-algebra structure on the principal
  completion of an `R`-algebra.
* `PaperLib.AlgHom.pullbackModPowAlgEquiv`, `PaperLib.AlgHom.pullbackCompletionAlgEquiv`,
  `PaperLib.AlgHom.pullbackCompleteAlgEquiv`: algebra-level Beauville–Laszlo equivalences modulo
  `r^n` and on `(r)`-adic completions.

## Main results

* `PaperLib.LinearMap.adicCompletion_of_map_smul`,
  `PaperLib.LinearMap.isSMulRegular_beauvilleLaszloKer_iff`,
  `PaperLib.LinearMap.isLocalizedModule_beauvilleLaszloFst`,
  `PaperLib.LinearMap.beauvilleLaszlo_coprod_surjective`,
  `PaperLib.LinearMap.beauvilleLaszlo_coprod_surjective_of_isBaseChange`,
  `PaperLib.LinearMap.beauvilleLaszlo_reduceModIdeal_snd_bijective`,
  `PaperLib.LinearMap.beauvilleLaszlo_adicCompletion_map_snd_bijective`: module-level
  regularity, localization, surjectivity, mod-`r^n`, and completion theorems.
* `PaperLib.AlgHom.isLocalizedModule_pullbackFst`,
  `PaperLib.AlgHom.isLocalization_away_pullbackFst`,
  `PaperLib.AlgHom.pullbackSnd_span_le`,
  `PaperLib.AlgHom.isAdicComplete_span_algebraMap`,
  `PaperLib.AdicCompletion.mapₐ_ofId_eq_algebraMap`,
  `PaperLib.AlgHom.pullbackSnd_quotientMap_bijective`: algebra-level localization and quotient
  bijectivity theorems.

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura87] (1987), Cambridge University Press,
  doi:10.1017/cbo9781139171762.
* [D. Ferrand, *Conducteur, descente et pincement*][ferrand03] (2003), Bulletin de la Société
  mathématique de France, doi:10.24033/bsmf.2455.

## Tags

beauville-laszlo, formal glueing, adic completion, localization, pullback, non-noetherian
-/

public section
open scoped TensorProduct

namespace PaperLib

/-! ### Part 1: Beauville–Laszlo reconstruction of modules without Noetherianity -/

namespace LinearMap

/-- For `I = (r)`, `AdicCompletion.of` on an `R̂`-module commutes with `R̂`-scalars. -/
theorem adicCompletion_of_map_smul {R : Type*} [CommRing R] {r : R} {M : Type*} [AddCommGroup M]
    [Module R M] [Module (AdicCompletion (Ideal.span {r}) R) M]
    [IsScalarTower R (AdicCompletion (Ideal.span {r}) R) M]
    (c : AdicCompletion (Ideal.span {r}) R) (x : M) :
    _root_.AdicCompletion.of (Ideal.span {r}) M (c • x) =
      c • _root_.AdicCompletion.of (Ideal.span {r}) M x := by
  let I : Ideal R := Ideal.span {r}; apply _root_.AdicCompletion.ext; intro n
  obtain ⟨r₀, hr₀⟩ := _root_.AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton r) n c
  have heval : _root_.AdicCompletion.evalₐ I n c = Ideal.Quotient.mk (I ^ n) r₀ := by
    rwa [← _root_.AdicCompletion.ker_evalₐ_eq_map_pow (Submodule.fg_span_singleton r),
      RingHom.mem_ker, map_sub, _root_.AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, _root_.AdicCompletion.evalₐ_of, sub_eq_zero] at hr₀
  simp only [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton, map_pow] at hr₀; obtain ⟨b, hb⟩ := hr₀
  have hsub : r₀ • x - c • x ∈ (I ^ n • ⊤ : Submodule R M) := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]; refine ⟨-(b • x), Submodule.mem_top, ?_⟩
    rw [show c = algebraMap R (AdicCompletion I R) r₀ +
        algebraMap R (AdicCompletion I R) r ^ n * b from sub_eq_iff_eq_add'.mp hb,
      add_smul, IsScalarTower.algebraMap_smul, mul_smul, ← map_pow,
      IsScalarTower.algebraMap_smul, smul_neg]; abel
  rw [AdicCompletion.smul_eval, AdicCompletion.val_smul_eq_evalₐ_smul, heval]
  have hq : Ideal.Quotient.mk (I ^ n) r₀ •
      Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule R M)) x =
      Submodule.Quotient.mk (r₀ • x) := by
    rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul, Submodule.Quotient.mk_smul]
  change Submodule.Quotient.mk (c • x) = Ideal.Quotient.mk (I ^ n) r₀ • Submodule.Quotient.mk x
  rw [hq, Submodule.Quotient.eq]; simpa only [neg_sub] using Submodule.neg_mem _ hsub
section BeauvilleLaszloRegularity
variable {R : Type*} [CommRing R] {r : R} {M₁ M₂ P : Type*}
  [AddCommGroup M₁] [Module R M₁] [Module (Localization.Away r) M₁]
  [IsScalarTower R (Localization.Away r) M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup P] [Module R P] (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[R] P) [IsLocalizedModule (.powers r) g]

/-- When `M₁` is an `R_r`-module and `g` localizes away from `r`, `ker (f.coprod (-g))` is
`r`-regular iff `M₂` is. -/
theorem isSMulRegular_beauvilleLaszloKer_iff :
    IsSMulRegular (LinearMap.ker (f.coprod (-g))) r ↔ IsSMulRegular M₂ r := by
  let K := LinearMap.ker (f.coprod (-g))
  have hbij₁ := TauCeti.bijective_smul_of_localizationAwayModule (R := R) (M := M₁) (r := r)
  refine ⟨fun hK m₂ m₂' hm₂ ↦ ?_, fun hM₂ k k' hk ↦ Subtype.ext (Prod.ext
    (hbij₁.1 (congrArg (fun z : K ↦ z.val.1) hk)) (hM₂ (congrArg (fun z : K ↦ z.val.2) hk)))⟩
  have hsub : r • (m₂ - m₂') = 0 := by rw [smul_sub, show r • m₂ = r • m₂' from hm₂, sub_self]
  have hgm₂ : g (m₂ - m₂') = 0 :=
    (IsLocalizedModule.eq_zero_iff (.powers r) g).mpr ⟨⟨r, Submonoid.mem_powers r⟩, hsub⟩
  let k : K := ⟨(0, m₂ - m₂'), by simp [K, hgm₂]⟩
  exact sub_eq_zero.mp (congrArg (fun z : K ↦ z.val.2)
    (hK (by rw [smul_zero]; exact Subtype.ext (Prod.ext (smul_zero r) hsub) : r • k = r • 0)))
end BeauvilleLaszloRegularity
section BeauvilleLaszloLocalization
variable {R : Type*} [CommRing R] {r : R} {M₁ M₂ P : Type*}
  [AddCommGroup M₁] [Module R M₁] [Module (Localization.Away r) M₁]
  [IsScalarTower R (Localization.Away r) M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup P] [Module R P] [Module (Localization.Away r) P]
  [IsScalarTower R (Localization.Away r) P]
  (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[R] P) [IsLocalizedModule (.powers r) g]

/-- When `M₁, P` are `R_r`-modules and `g` localizes away from `r`, the first projection on
`ker (f.coprod (-g))` localizes away from `r`. -/
theorem isLocalizedModule_beauvilleLaszloFst :
    IsLocalizedModule (.powers r)
      (LinearMap.fst R M₁ M₂ ∘ₗ (LinearMap.ker (f.coprod (-g))).subtype) := by
  have _ : IsLocalizedModule (.powers r) (LinearMap.id : M₁ →ₗ[R] M₁) :=
    isLocalizedModule_id (.powers r) M₁ (Localization.Away r)
  have _ : IsLocalizedModule (.powers r) (LinearMap.id : P →ₗ[R] P) :=
    isLocalizedModule_id (.powers r) P (Localization.Away r)
  have hg_id : IsLocalizedModule.map (.powers r) g (LinearMap.id : P →ₗ[R] P) g = LinearMap.id := by
    apply IsLocalizedModule.linearMap_ext (.powers r) g (LinearMap.id : P →ₗ[R] P)
    ext x; exact IsLocalizedModule.map_apply (.powers r) g (LinearMap.id : P →ₗ[R] P) g x
  simpa only [LinearMap.id_comp] using LinearMap.isLocalizedModule_fst_ker_coprod f g (.powers r)
    (LinearMap.id : M₁ →ₗ[R] M₁) g (LinearMap.id : P →ₗ[R] P)
    (by rw [hg_id]; exact Function.bijective_id)

/-- Explicit `Localization.Away r`-linear equivalence `(ker (f.coprod (-g)))[1/r] ≃ₗ[R_r] M₁`. -/
noncomputable def beauvilleLaszloLocalizedEquiv :
    LocalizedModule (.powers r) (LinearMap.ker (f.coprod (-g))) ≃ₗ[Localization.Away r] M₁ :=
  (LocalizedModule.equivTensorProduct (.powers r) (LinearMap.ker (f.coprod (-g)))).trans
    (@IsLocalizedModule.isBaseChange R _ (.powers r) (Localization.Away r) _ _ _ _ _ _ _ _ _ _ _
      (LinearMap.fst R M₁ M₂ ∘ₗ (LinearMap.ker (f.coprod (-g))).subtype)
      (isLocalizedModule_beauvilleLaszloFst (r := r) f g)).equiv

/-- Definitional unfolding of `LinearMap.beauvilleLaszloLocalizedEquiv`. -/
theorem beauvilleLaszloLocalizedEquiv_def : beauvilleLaszloLocalizedEquiv (r := r) f g =
    (LocalizedModule.equivTensorProduct (.powers r) (LinearMap.ker (f.coprod (-g)))).trans
      (@IsLocalizedModule.isBaseChange R _ (.powers r) (Localization.Away r) _ _ _ _ _ _ _ _ _ _ _
        (LinearMap.fst R M₁ M₂ ∘ₗ (LinearMap.ker (f.coprod (-g))).subtype)
        (isLocalizedModule_beauvilleLaszloFst (r := r) f g)).equiv := by rfl

/-- Evaluation of `beauvilleLaszloLocalizedEquiv` on a unit-denominator fraction `mk k 1`. -/
@[simp, grind =] theorem beauvilleLaszloLocalizedEquiv_mk_one
    (k : LinearMap.ker (f.coprod (-g))) :
    beauvilleLaszloLocalizedEquiv (r := r) f g (LocalizedModule.mk k 1) = k.val.1 := by
  have _ := isLocalizedModule_beauvilleLaszloFst (r := r) f g
  rw [beauvilleLaszloLocalizedEquiv_def, LinearEquiv.trans_apply,
    LocalizedModule.equivTensorProduct_apply_mk, Localization.mk_one, IsBaseChange.equiv_tmul,
    one_smul]; rfl

/-- Evaluation of `beauvilleLaszloLocalizedEquiv` on `LocalizedModule.mkLinearMap`. -/
@[grind =] theorem beauvilleLaszloLocalizedEquiv_mkLinearMap
    (k : LinearMap.ker (f.coprod (-g))) : beauvilleLaszloLocalizedEquiv (r := r) f g
      (LocalizedModule.mkLinearMap (.powers r) _ k) = k.val.1 := by
  have _ := isLocalizedModule_beauvilleLaszloFst (r := r) f g
  rw [beauvilleLaszloLocalizedEquiv_def, LinearEquiv.trans_apply, LocalizedModule.mkLinearMap_apply,
    LocalizedModule.equivTensorProduct_apply_mk, Localization.mk_one, IsBaseChange.equiv_tmul,
    one_smul]; rfl

/-- Inverse of `beauvilleLaszloLocalizedEquiv` on the first coordinate `k.val.1`. -/
@[simp, grind =] theorem beauvilleLaszloLocalizedEquiv_symm_fst
    (k : LinearMap.ker (f.coprod (-g))) :
    (beauvilleLaszloLocalizedEquiv (r := r) f g).symm k.val.1 =
      LocalizedModule.mkLinearMap (.powers r) _ k :=
  (beauvilleLaszloLocalizedEquiv (r := r) f g).symm_apply_eq.mpr
    (beauvilleLaszloLocalizedEquiv_mkLinearMap f g k).symm
end BeauvilleLaszloLocalization
section BeauvilleLaszloCompletion
local notation "rHat(" R ", " r ")" => AdicCompletion (Ideal.span ({r} : Set R)) R
local notation "rHatAway(" R ", " r ")" =>
  Localization.Away (algebraMap R (AdicCompletion (Ideal.span ({r} : Set R)) R) r)
local notation "blKer(" R ", " f ", " g ")" =>
  LinearMap.ker (LinearMap.coprod (LinearMap.restrictScalars R f) (-LinearMap.restrictScalars R g))

variable {R : Type*} [CommRing R] {r : R}
  [Algebra (Localization.Away r) rHatAway(R, r)]
  [IsScalarTower R (Localization.Away r) rHatAway(R, r)]
  {M₁ M₂ P : Type*} [AddCommGroup M₁] [Module R M₁] [Module (Localization.Away r) M₁]
  [IsScalarTower R (Localization.Away r) M₁]
  [AddCommGroup M₂] [Module R M₂] [Module rHat(R, r) M₂] [IsScalarTower R rHat(R, r) M₂]
  [AddCommGroup P] [Module R P] [Module (Localization.Away r) P]
  [IsScalarTower R (Localization.Away r) P] [Module rHat(R, r) P] [IsScalarTower R rHat(R, r) P]
  [Module rHatAway(R, r) P] [IsScalarTower (Localization.Away r) rHatAway(R, r) P]
  [IsScalarTower rHat(R, r) rHatAway(R, r) P]

private lemma algebraMap_away_eq_awayMap :
    algebraMap (Localization.Away r) rHatAway(R, r) =
      Localization.awayMap (algebraMap R rHat(R, r)) r := by
  apply IsLocalization.ringHom_ext (Submonoid.powers r); ext x
  change algebraMap (Localization.Away r) rHatAway(R, r) (algebraMap R (Localization.Away r) x) =
    Localization.awayMap (algebraMap R rHat(R, r)) r (algebraMap R (Localization.Away r) x)
  rw [← IsScalarTower.algebraMap_apply R (Localization.Away r) rHatAway(R, r),
    IsScalarTower.algebraMap_apply R rHat(R, r) rHatAway(R, r)]
  exact (IsLocalization.map_eq (Submonoid.powers r).le_comap_map x).symm
section Maps
variable (f : M₁ →ₗ[Localization.Away r] P) (g : M₂ →ₗ[rHat(R, r)] P)
  [IsLocalizedModule (.powers r) (g.restrictScalars R)]

private lemma exists_apply_sub_pow_smul_apply
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) (n : ℕ) (p : P) :
    ∃ (m₁ : M₁) (m₂ : M₂), f m₁ - r ^ n • g m₂ = p := by
  have _ : IsScalarTower R rHatAway(R, r) P :=
    IsScalarTower.to₁₃₄ R (Localization.Away r) rHatAway(R, r) P
  let d : M₁ × M₂ →ₗ[R] P := (f.restrictScalars R).coprod (-r ^ n • g.restrictScalars R)
  suffices hmem : p ∈ LinearMap.range d by
    obtain ⟨⟨m₁, m₂⟩, hm⟩ := hmem; exact ⟨m₁, m₂, by simpa [d, sub_eq_add_neg] using hm⟩
  obtain ⟨t, rfl⟩ := hf p
  induction t using TensorProduct.inductionOn with
  | tmul z m₁ =>
    rw [LinearMap.liftBaseChange_tmul]
    obtain ⟨a, b, hab⟩ := AdicCompletion.exists_localization_sub_completion r z
    rw [show z = algebraMap (Localization.Away r) rHatAway(R, r) a -
        algebraMap rHat(R, r) rHatAway(R, r) b by
      rw [algebraMap_away_eq_awayMap]; exact hab.symm, sub_smul]
    refine Submodule.sub_mem _ ?_ ?_
    · rw [IsScalarTower.algebraMap_smul rHatAway(R, r) a (f m₁), ← f.map_smul]
      exact ⟨(a • m₁, 0), by simp [d]⟩
    · obtain ⟨⟨m₂, ⟨_, k, rfl⟩⟩, hk⟩ :=
        IsLocalizedModule.surj (.powers r) (g.restrictScalars R) (f m₁)
      obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
        (Submodule.fg_span_singleton r) (n + k) b
      simp only [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
        Ideal.mem_span_singleton, map_pow] at hx; obtain ⟨b', hb'⟩ := hx
      rw [show b = algebraMap R rHat(R, r) x + algebraMap R rHat(R, r) r ^ (n + k) * b' from
        sub_eq_iff_eq_add'.mp hb', map_add, add_smul]
      refine Submodule.add_mem _ ?_ ?_
      · rw [← IsScalarTower.algebraMap_apply R rHat(R, r) rHatAway(R, r),
          IsScalarTower.algebraMap_smul rHatAway(R, r) x (f m₁), ← f.map_smul_of_tower x]
        exact ⟨(x • m₁, 0), by simp [d]⟩
      · have hterm : algebraMap rHat(R, r) rHatAway(R, r)
            (algebraMap R rHat(R, r) r ^ (n + k) * b') • f m₁ = r ^ n • g (b' • m₂) := by
          rw [pow_add, mul_assoc, map_mul, mul_smul, ← map_pow,
            ← IsScalarTower.algebraMap_apply R rHat(R, r) rHatAway(R, r),
            IsScalarTower.algebraMap_smul rHatAway(R, r) (r ^ n)]; congr 1
          rw [map_mul, mul_comm, mul_smul, ← map_pow,
            ← IsScalarTower.algebraMap_apply R rHat(R, r) rHatAway(R, r),
            IsScalarTower.algebraMap_smul rHatAway(R, r) (r ^ k) (f m₁)]
          change algebraMap rHat(R, r) rHatAway(R, r) b' • (r ^ k • f m₁) = g (b' • m₂)
          rw [show r ^ k • f m₁ = g m₂ from hk,
            IsScalarTower.algebraMap_smul rHatAway(R, r) b' (g m₂), g.map_smul]
        rw [hterm]; exact ⟨(0, -b' • m₂), by simp [d]⟩
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- Under the Beauville–Laszlo hypotheses, `(m₁, m₂) ↦ f m₁ - g m₂` onto `P` is surjective. -/
theorem beauvilleLaszlo_coprod_surjective
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) :
    Function.Surjective ((f.restrictScalars R).coprod (-g.restrictScalars R)) := fun p ↦ by
  obtain ⟨m₁, m₂, hm⟩ := exists_apply_sub_pow_smul_apply f g hf 0 p
  rw [pow_zero, one_smul] at hm; exact ⟨(m₁, m₂), by simpa [sub_eq_add_neg] using hm⟩

/-- Specialization of `LinearMap.beauvilleLaszlo_coprod_surjective` when `IsBaseChange R̂_r f`. -/
theorem beauvilleLaszlo_coprod_surjective_of_isBaseChange (hf : IsBaseChange rHatAway(R, r) f) :
    Function.Surjective ((f.restrictScalars R).coprod (-g.restrictScalars R)) :=
  beauvilleLaszlo_coprod_surjective f g hf.liftBaseChange_bijective.2

/-- For every `n : ℕ`, `π₂` induces a bijection modulo `(Ideal.span {r}) ^ n`. -/
theorem beauvilleLaszlo_reduceModIdeal_snd_bijective
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) (n : ℕ) :
    Function.Bijective ((LinearMap.snd R M₁ M₂ ∘ₗ
      Submodule.subtype blKer(R, f, g)).reduceModIdeal (Ideal.span {r} ^ n)) := by
  have hbij₁ := TauCeti.bijective_smul_of_localizationAwayModule (R := R) (M := M₁) (r := r)
  have hbijP := TauCeti.bijective_smul_of_localizationAwayModule (R := R) (M := P) (r := r)
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq
    induction q using Submodule.Quotient.induction_on with | H k =>
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    rw [LinearMap.mem_ker, LinearMap.reduceModIdeal_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hq
    obtain ⟨m₂, -, hm₂⟩ := hq; have hm₂' : r ^ n • m₂ = k.val.2 := hm₂
    have hk_eq : f k.val.1 = g k.val.2 := by
      simpa only [LinearMap.coprod_apply, LinearMap.restrictScalars_apply, LinearMap.neg_apply,
        add_neg_eq_zero] using LinearMap.mem_ker.mp k.property
    obtain ⟨y₁, hy₁⟩ := (hbij₁.iterate n).2 k.val.1; rw [smul_iterate] at hy₁
    have hy₁' : r ^ n • y₁ = k.val.1 := hy₁
    have hfy : r ^ n • (f y₁ - g m₂) = 0 := by
      rw [smul_sub, ← f.map_smul_of_tower, hy₁', ← g.map_smul_of_tower, hk_eq, hm₂', sub_self]
    have hfy0 : f y₁ - g m₂ = 0 := (hbijP.iterate n).1 <| by
      rw [congrFun (smul_iterate r n) (f y₁ - g m₂), congrFun (smul_iterate r n) (0 : P),
        smul_zero, hfy]
    let k' : blKer(R, f, g) := ⟨(y₁, m₂), by
      rw [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.restrictScalars_apply,
        LinearMap.neg_apply, LinearMap.restrictScalars_apply, ← sub_eq_add_neg]; exact hfy0⟩
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨k', Submodule.mem_top, Subtype.ext (Prod.ext hy₁' hm₂')⟩
  · intro q; induction q using Submodule.Quotient.induction_on with | H m₂ =>
    obtain ⟨m₁, y₂, hmy⟩ := exists_apply_sub_pow_smul_apply f g hf n (g m₂)
    let k : blKer(R, f, g) := ⟨(m₁, m₂ + r ^ n • y₂), by
      rw [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.restrictScalars_apply,
        LinearMap.neg_apply, LinearMap.restrictScalars_apply, ← sub_eq_add_neg, map_add,
        g.map_smul_of_tower, ← hmy]; abel⟩
    refine ⟨Submodule.Quotient.mk k, ?_⟩
    rw [LinearMap.reduceModIdeal_apply, Submodule.Quotient.eq, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨y₂, Submodule.mem_top, by change r ^ n • y₂ = (m₂ + r ^ n • y₂) - m₂; abel⟩

/-- Explicit `R`-linear equivalence modulo `r ^ n` between the glued module and `M₂`. -/
noncomputable def beauvilleLaszloModPowEquiv
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) (n : ℕ) :
    (blKer(R, f, g) ⧸ (Ideal.span {r} ^ n • ⊤ : Submodule R blKer(R, f, g))) ≃ₗ[R]
      (M₂ ⧸ (Ideal.span {r} ^ n • ⊤ : Submodule R M₂)) :=
  LinearEquiv.ofBijective (((LinearMap.snd R M₁ M₂ ∘ₗ
    Submodule.subtype blKer(R, f, g)).reduceModIdeal (Ideal.span {r} ^ n)).restrictScalars R)
    (beauvilleLaszlo_reduceModIdeal_snd_bijective f g hf n)

/-- Definitional unfolding of `LinearMap.beauvilleLaszloModPowEquiv`. -/
theorem beauvilleLaszloModPowEquiv_def
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) (n : ℕ) :
    (beauvilleLaszloModPowEquiv f g hf n).toLinearMap =
      ((LinearMap.snd R M₁ M₂ ∘ₗ Submodule.subtype blKer(R, f, g)).reduceModIdeal
        (Ideal.span {r} ^ n)).restrictScalars R := by rfl

/-- `beauvilleLaszloModPowEquiv` sends the residue class of `k` to that of `k.val.2`. -/
@[simp, grind =] theorem beauvilleLaszloModPowEquiv_mk
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) (n : ℕ) (k : blKer(R, f, g)) :
    beauvilleLaszloModPowEquiv f g hf n (Submodule.Quotient.mk k) =
      Submodule.Quotient.mk k.val.2 := by rfl

/-- Inverse of `beauvilleLaszloModPowEquiv` on the residue class of `k.val.2`. -/
@[simp, grind =] theorem beauvilleLaszloModPowEquiv_symm_mk
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) (n : ℕ) (k : blKer(R, f, g)) :
    (beauvilleLaszloModPowEquiv f g hf n).symm (Submodule.Quotient.mk k.val.2) =
      Submodule.Quotient.mk k :=
  (beauvilleLaszloModPowEquiv f g hf n).symm_apply_apply (Submodule.Quotient.mk k)

/-- Under the Beauville–Laszlo hypotheses, `AdicCompletion.map (Ideal.span {r}) π₂` is bijective. -/
theorem beauvilleLaszlo_adicCompletion_map_snd_bijective
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) :
    Function.Bijective (AdicCompletion.map (Ideal.span {r})
      (LinearMap.snd R M₁ M₂ ∘ₗ Submodule.subtype blKer(R, f, g))) := by
  let I : Ideal R := Ideal.span {r}
  let π₂ := LinearMap.snd R M₁ M₂ ∘ₗ Submodule.subtype blKer(R, f, g)
  have hbij := fun n ↦ beauvilleLaszlo_reduceModIdeal_snd_bijective f g hf n
  refine ⟨AdicCompletion.map_injective_of_reduceModIdeal_injective fun n ↦ (hbij n).1, fun y ↦ ?_⟩
  let e (n : ℕ) := LinearEquiv.ofBijective _ (hbij n); let c (n : ℕ) := (e n).symm (y.val n)
  have hc {m n : ℕ} (hmn : m ≤ n) : AdicCompletion.transitionMap I _ hmn (c n) = c m := by
    apply (e m).injective
    have hnat := LinearMap.congr_fun (AdicCompletion.transitionMap_comp_reduceModIdeal I π₂ hmn)
      (c n)
    change π₂.reduceModIdeal (I ^ m) (AdicCompletion.transitionMap I _ hmn (c n)) = (e m) (c m)
    rwa [(e m).apply_symm_apply (y.val m), ← y.property hmn, ← (e n).apply_symm_apply (y.val n),
      eq_comm]
  exact ⟨⟨c, hc⟩, AdicCompletion.ext fun n ↦ (e n).apply_symm_apply (y.val n)⟩

/-- Explicit `R̂`-linear equivalence on `(r)`-adic completions between the glued module and `M₂`. -/
noncomputable def beauvilleLaszloCompletionEquiv
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) :
    AdicCompletion (Ideal.span {r}) blKer(R, f, g) ≃ₗ[rHat(R, r)]
      AdicCompletion (Ideal.span {r}) M₂ :=
  LinearEquiv.ofBijective (AdicCompletion.map (Ideal.span {r})
    (LinearMap.snd R M₁ M₂ ∘ₗ Submodule.subtype blKer(R, f, g)))
    (beauvilleLaszlo_adicCompletion_map_snd_bijective f g hf)

/-- Definitional unfolding of `LinearMap.beauvilleLaszloCompletionEquiv`. -/
theorem beauvilleLaszloCompletionEquiv_def
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) :
    (beauvilleLaszloCompletionEquiv f g hf).toLinearMap = AdicCompletion.map (Ideal.span {r})
      (LinearMap.snd R M₁ M₂ ∘ₗ Submodule.subtype blKer(R, f, g)) := by rfl

/-- Evaluation of `beauvilleLaszloCompletionEquiv` via `AdicCompletion.map`. -/
@[grind =] theorem beauvilleLaszloCompletionEquiv_apply
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r)))
    (x : AdicCompletion (Ideal.span {r}) blKer(R, f, g)) :
    beauvilleLaszloCompletionEquiv f g hf x = AdicCompletion.map (Ideal.span {r})
      (LinearMap.snd R M₁ M₂ ∘ₗ Submodule.subtype blKer(R, f, g)) x := by rfl

/-- `beauvilleLaszloCompletionEquiv` sends `AdicCompletion.of k` to `AdicCompletion.of k.val.2`. -/
@[simp, grind =] theorem beauvilleLaszloCompletionEquiv_of
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) (k : blKer(R, f, g)) :
    beauvilleLaszloCompletionEquiv f g hf (AdicCompletion.of (Ideal.span {r}) _ k) =
      AdicCompletion.of (Ideal.span {r}) M₂ k.val.2 := by rfl

/-- Inverse of `beauvilleLaszloCompletionEquiv` on `AdicCompletion.of k.val.2`. -/
@[simp, grind =] theorem beauvilleLaszloCompletionEquiv_symm_of
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) (k : blKer(R, f, g)) :
    (beauvilleLaszloCompletionEquiv f g hf).symm (AdicCompletion.of (Ideal.span {r}) M₂ k.val.2) =
      AdicCompletion.of (Ideal.span {r}) _ k :=
  (beauvilleLaszloCompletionEquiv f g hf).symm_apply_eq.mpr
    (beauvilleLaszloCompletionEquiv_of f g hf k).symm
section Complete
variable [IsAdicComplete (Ideal.span {r}) M₂]

/-- When `M₂` is `(r)`-adically complete, the `(r)`-adic completion of the glued module is `M₂`. -/
noncomputable def beauvilleLaszloCompleteEquiv
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) :
    AdicCompletion (Ideal.span {r}) blKer(R, f, g) ≃ₗ[rHat(R, r)] M₂ :=
  (beauvilleLaszloCompletionEquiv f g hf).trans
    ({ __ := AdicCompletion.ofLinearEquiv (Ideal.span {r}) M₂,
       map_smul' := adicCompletion_of_map_smul } :
      M₂ ≃ₗ[rHat(R, r)] AdicCompletion (Ideal.span {r}) M₂).symm

/-- Definitional unfolding of `LinearMap.beauvilleLaszloCompleteEquiv`. -/
theorem beauvilleLaszloCompleteEquiv_def
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) :
    beauvilleLaszloCompleteEquiv f g hf = (beauvilleLaszloCompletionEquiv f g hf).trans
      ({ __ := AdicCompletion.ofLinearEquiv (Ideal.span {r}) M₂,
         map_smul' := adicCompletion_of_map_smul } :
        M₂ ≃ₗ[rHat(R, r)] AdicCompletion (Ideal.span {r}) M₂).symm := by rfl

/-- Composing `AdicCompletion.of` with `beauvilleLaszloCompleteEquiv` recovers
`beauvilleLaszloCompletionEquiv`. -/
@[simp, grind =] theorem of_beauvilleLaszloCompleteEquiv_apply
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r)))
    (x : AdicCompletion (Ideal.span {r}) blKer(R, f, g)) :
    AdicCompletion.of (Ideal.span {r}) M₂ (beauvilleLaszloCompleteEquiv f g hf x) =
      beauvilleLaszloCompletionEquiv f g hf x :=
  AdicCompletion.of_ofLinearEquiv_symm (Ideal.span {r}) (beauvilleLaszloCompletionEquiv f g hf x)

/-- `beauvilleLaszloCompleteEquiv` sends `AdicCompletion.of k` to `k.val.2`. -/
@[simp, grind =] theorem beauvilleLaszloCompleteEquiv_of
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) (k : blKer(R, f, g)) :
    beauvilleLaszloCompleteEquiv f g hf (AdicCompletion.of (Ideal.span {r}) _ k) = k.val.2 :=
  AdicCompletion.of_injective (Ideal.span {r}) M₂ <| by
    rw [of_beauvilleLaszloCompleteEquiv_apply, beauvilleLaszloCompletionEquiv_of]

/-- Inverse of `beauvilleLaszloCompleteEquiv` on the second coordinate `k.val.2`. -/
@[simp, grind =] theorem beauvilleLaszloCompleteEquiv_symm_snd
    (hf : Function.Surjective (f.liftBaseChange rHatAway(R, r))) (k : blKer(R, f, g)) :
    (beauvilleLaszloCompleteEquiv f g hf).symm k.val.2 = AdicCompletion.of (Ideal.span {r}) _ k :=
  (beauvilleLaszloCompleteEquiv f g hf).symm_apply_eq.mpr
    (beauvilleLaszloCompleteEquiv_of f g hf k).symm
end Complete
end Maps
end BeauvilleLaszloCompletion
end LinearMap

/-! ### Part 2: Beauville–Laszlo algebra glueing -/

namespace AlgHom
section AlgebraLocalization
variable {R : Type*} [CommRing R] {r : R} {B₁ B₂ C : Type*}
  [CommRing B₁] [Algebra R B₁] [Algebra (Localization.Away r) B₁]
  [IsScalarTower R (Localization.Away r) B₁] [CommRing B₂] [Algebra R B₂]
  [CommRing C] [Algebra R C] [Algebra (Localization.Away r) C]
  [IsScalarTower R (Localization.Away r) C] (f : B₁ →ₐ[R] C) (g : B₂ →ₐ[R] C)

private def pullbackLinearEquivKer :
    AlgHom.pullback f g ≃ₗ[R] LinearMap.ker (f.toLinearMap.coprod (-g.toLinearMap)) :=
  LinearEquiv.ofEq (Subalgebra.toSubmodule (AlgHom.pullback f g))
    (LinearMap.ker (f.toLinearMap.coprod (-g.toLinearMap))) <| by
      ext ⟨b₁, b₂⟩; simp [AlgHom.pullback, AlgHom.mem_equalizer, add_neg_eq_zero]

/-- `AlgHom.pullbackFst f g` localizes `AlgHom.pullback f g` away from `r` as an `R`-module. -/
theorem isLocalizedModule_pullbackFst [IsLocalizedModule (.powers r) g.toLinearMap] :
    IsLocalizedModule (.powers r) (AlgHom.pullbackFst f g).toLinearMap := by
  have hcomp : (AlgHom.pullbackFst f g).toLinearMap =
      (LinearMap.fst R B₁ B₂ ∘ₗ (LinearMap.ker (f.toLinearMap.coprod (-g.toLinearMap))).subtype) ∘ₗ
        (pullbackLinearEquivKer f g).toLinearMap := LinearMap.ext fun _ ↦ rfl
  rw [hcomp, IsLocalizedModule.comp_iff_of_bijective_right (.powers r) _
    (pullbackLinearEquivKer f g).bijective]
  exact LinearMap.isLocalizedModule_beauvilleLaszloFst (r := r) f.toLinearMap g.toLinearMap

/-- `AlgHom.pullbackFst f g` exhibits `B₁` as `IsLocalization.Away` of `AlgHom.pullback f g` at
`algebraMap R (AlgHom.pullback f g) r`. -/
theorem isLocalization_away_pullbackFst [IsLocalizedModule (.powers r) g.toLinearMap] :
    let _ : Algebra (AlgHom.pullback f g) B₁ := (AlgHom.pullbackFst f g).toRingHom.toAlgebra
    IsLocalization.Away (algebraMap R (AlgHom.pullback f g) r) B₁ := by
  let A := AlgHom.pullback f g; let _ : Algebra A B₁ := (AlgHom.pullbackFst f g).toRingHom.toAlgebra
  have _ : IsScalarTower R A B₁ :=
    .of_algebraMap_eq fun x ↦ ((AlgHom.pullbackFst f g).commutes x).symm
  have hloc : IsLocalizedModule (.powers r) (IsScalarTower.toAlgHom R A B₁).toLinearMap :=
    isLocalizedModule_pullbackFst f g
  rwa [isLocalizedModule_iff_isLocalization, Algebra.algebraMapSubmonoid_powers] at hloc
end AlgebraLocalization
section ToAwayLinearMap
variable {R : Type*} [CommRing R] {r : R} {B₁ C : Type*}
  [CommRing B₁] [Algebra R B₁] [Algebra (Localization.Away r) B₁]
  [IsScalarTower R (Localization.Away r) B₁] [CommRing C] [Algebra R C]
  [Algebra (Localization.Away r) C] [IsScalarTower R (Localization.Away r) C]

/-- Any `R`-algebra map between compatible `Localization.Away r`-algebras is `R_r`-linear. -/
noncomputable def toAwayLinearMap (f : B₁ →ₐ[R] C) : B₁ →ₗ[Localization.Away r] C where
  toFun := f
  map_add' := f.map_add'
  map_smul' a x := by
    have heq : f.toRingHom.comp (algebraMap (Localization.Away r) B₁) =
        algebraMap (Localization.Away r) C := by
      apply IsLocalization.ringHom_ext (Submonoid.powers r); ext y
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R (Localization.Away r) B₁,
        ← IsScalarTower.algebraMap_apply R (Localization.Away r) C]; exact f.commutes y
    rw [RingHom.id_apply, Algebra.smul_def, map_mul,
      show f (algebraMap (Localization.Away r) B₁ a) = algebraMap (Localization.Away r) C a from
        RingHom.congr_fun heq a, Algebra.smul_def]

/-- Underlying `R`-linear map of `AlgHom.toAwayLinearMap`. -/
theorem toAwayLinearMap_def (f : B₁ →ₐ[R] C) :
    (toAwayLinearMap (r := r) f).restrictScalars R = f.toLinearMap := by rfl

/-- Evaluation of `AlgHom.toAwayLinearMap` agrees with `f`. -/
@[simp, grind =] theorem toAwayLinearMap_apply (f : B₁ →ₐ[R] C) (x : B₁) :
    toAwayLinearMap (r := r) f x = f x := by rfl
end ToAwayLinearMap
section AlgebraHelpers
variable {R : Type*} [CommRing R] {r : R}

/-- `AlgHom.pullbackSnd f g` carries the principal ideal generated by `r` into that of `B₂`. -/
theorem pullbackSnd_span_le {B₁ B₂ C : Type*} [CommRing B₁] [Algebra R B₁] [CommRing B₂]
    [Algebra R B₂] [CommRing C] [Algebra R C] (f : B₁ →ₐ[R] C) (g : B₂ →ₐ[R] C) :
    Ideal.span {algebraMap R (AlgHom.pullback f g) r} ≤
      (Ideal.span {algebraMap R B₂ r}).comap (AlgHom.pullbackSnd f g) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, AlgHom.commutes]
  exact Ideal.mem_span_singleton_self _

private lemma mem_span_algebraMap_pow_iff {A : Type*} [CommRing A] [Algebra R A] (n : ℕ) (x : A) :
    x ∈ Ideal.span {algebraMap R A r} ^ n ↔ x ∈ (Ideal.span {r} ^ n • ⊤ : Submodule R A) := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Submodule.mem_top, by rw [ha, ← map_pow, Algebra.smul_def]⟩,
    fun ⟨a, _, ha⟩ ↦ ⟨a, by rw [← ha, ← map_pow, Algebra.smul_def]⟩⟩

/-- `(Ideal.span {r})`-adic completeness of `B₂` over `R` implies completeness along `(r)B₂`. -/
theorem isAdicComplete_span_algebraMap {B₂ : Type*} [CommRing B₂] [Algebra R B₂]
    [IsAdicComplete (Ideal.span {r}) B₂] : IsAdicComplete (Ideal.span {algebraMap R B₂ r}) B₂ := by
  have heq : Ideal.span {algebraMap R B₂ r} = (Ideal.span {r}).map (algebraMap R B₂) := by
    rw [Ideal.map_span, Set.image_singleton]
  rwa [heq, IsAdicComplete.map_algebraMap_iff]
end AlgebraHelpers
end AlgHom

namespace AdicCompletion
open _root_.AdicCompletion (of evalₐ evalₐ_of evalₐ_mapₐ ext_evalₐ mapₐ mapₐ_of algebraMap_apply
  ker_evalₐ_eq_map_pow exists_sub_algebraMap_mem_map_pow)

section SpanAlgebra
/-- Canonical `R̂`-algebra structure on the principal adic completion
`AdicCompletion (Ideal.span {algebraMap R A r}) A` of a commutative `R`-algebra `A`. -/
@[instance_reducible]
noncomputable def spanAlgebra (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (r : R) :
    Algebra (AdicCompletion (Ideal.span {r}) R)
      (AdicCompletion (Ideal.span {algebraMap R A r}) A) :=
  (mapₐ (Algebra.ofId R A) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      Algebra.ofId_apply]; exact Ideal.mem_span_singleton_self _)).toRingHom.toAlgebra

/-- Definitional unfolding of `algebraMap` for `AdicCompletion.spanAlgebra`. -/
theorem algebraMap_spanAlgebra_def (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (r : R) :
    let _ := spanAlgebra R A r
    algebraMap (AdicCompletion (Ideal.span {r}) R)
      (AdicCompletion (Ideal.span {algebraMap R A r}) A) =
      (mapₐ (Algebra.ofId R A) (by
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
          Algebra.ofId_apply]; exact Ideal.mem_span_singleton_self _)).toRingHom := by rfl

/-- Evaluation of `algebraMap` for `AdicCompletion.spanAlgebra` on `AdicCompletion.of`. -/
theorem algebraMap_spanAlgebra_of (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (r x : R) :
    let _ := spanAlgebra R A r
    algebraMap (AdicCompletion (Ideal.span {r}) R)
      (AdicCompletion (Ideal.span {algebraMap R A r}) A) (of (Ideal.span {r}) R x) =
      of (Ideal.span {algebraMap R A r}) A (algebraMap R A x) :=
  mapₐ_of (Algebra.ofId R A) _ x

/-- When `B₂` is already an `R̂`-algebra, `AdicCompletion.mapₐ (Algebra.ofId R B₂)` agrees with the
canonical `algebraMap` from `R̂` into `AdicCompletion (Ideal.span {algebraMap R B₂ r}) B₂`. -/
theorem mapₐ_ofId_eq_algebraMap {R B₂ : Type*} [CommRing R] {r : R} [CommRing B₂] [Algebra R B₂]
    [Algebra (AdicCompletion (Ideal.span {r}) R) B₂]
    [IsScalarTower R (AdicCompletion (Ideal.span {r}) R) B₂]
    (h : Ideal.span {r} ≤ (Ideal.span {algebraMap R B₂ r}).comap (Algebra.ofId R B₂))
    (c : AdicCompletion (Ideal.span {r}) R) :
    mapₐ (Algebra.ofId R B₂) h c =
      algebraMap (AdicCompletion (Ideal.span {r}) R)
        (AdicCompletion (Ideal.span {algebraMap R B₂ r}) B₂) c :=
  ext_evalₐ fun n ↦ by
    obtain ⟨r₀, hr₀⟩ := exists_sub_algebraMap_mem_map_pow (Submodule.fg_span_singleton r) n c
    have heval_c : evalₐ (Ideal.span {r}) n c = Ideal.Quotient.mk (Ideal.span {r} ^ n) r₀ := by
      rwa [← ker_evalₐ_eq_map_pow (Submodule.fg_span_singleton r), RingHom.mem_ker, map_sub,
        algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, evalₐ_of, sub_eq_zero] at hr₀
    simp only [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton, map_pow] at hr₀
    obtain ⟨b, hb⟩ := hr₀
    rw [algebraMap_apply, evalₐ_of, evalₐ_mapₐ, heval_c, Ideal.quotientMap_mk,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.ofId_apply, eq_comm, Ideal.Quotient.eq,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨algebraMap _ B₂ b, ?_⟩
    have hc : c = algebraMap R _ r₀ + algebraMap R _ r ^ n * b := sub_eq_iff_eq_add'.mp hb
    rw [hc, map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply R _ B₂,
      ← IsScalarTower.algebraMap_apply R _ B₂]; ring
end SpanAlgebra
end AdicCompletion

namespace AlgHom
section AlgebraCompletion
local notation "rHat(" R ", " r ")" => AdicCompletion (Ideal.span ({r} : Set R)) R
local notation "rHatAway(" R ", " r ")" =>
  Localization.Away (algebraMap R (AdicCompletion (Ideal.span ({r} : Set R)) R) r)

variable {R : Type*} [CommRing R] {r : R}
  [Algebra (Localization.Away r) rHatAway(R, r)]
  [IsScalarTower R (Localization.Away r) rHatAway(R, r)]
  {B₁ B₂ C : Type*} [CommRing B₁] [Algebra R B₁] [Algebra (Localization.Away r) B₁]
  [IsScalarTower R (Localization.Away r) B₁]
  [CommRing B₂] [Algebra R B₂] [Algebra rHat(R, r) B₂] [IsScalarTower R rHat(R, r) B₂]
  [CommRing C] [Algebra R C] [Algebra (Localization.Away r) C]
  [IsScalarTower R (Localization.Away r) C] [Algebra rHat(R, r) C]
  [IsScalarTower R rHat(R, r) C] [Algebra rHatAway(R, r) C]
  [IsScalarTower (Localization.Away r) rHatAway(R, r) C]
  [IsScalarTower rHat(R, r) rHatAway(R, r) C]
  (f : B₁ →ₐ[R] C) (g : B₂ →ₐ[R] C) [IsLocalizedModule (.powers r) g.toLinearMap]

/-- `AlgHom.pullbackSnd f g` induces a bijection modulo `r ^ n` for every `n : ℕ`. -/
theorem pullbackSnd_quotientMap_bijective
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (Ideal.span {algebraMap R B₂ r} ^ n)
      (AlgHom.pullbackSnd f g).toRingHom ((Ideal.pow_right_mono (pullbackSnd_span_le (r := r) f g)
        n).trans (Ideal.le_comap_pow _ n))) := by
  let f' : B₁ →ₗ[Localization.Away r] C := toAwayLinearMap f
  let g' : B₂ →ₗ[rHat(R, r)] C := { toFun := g, map_add' := g.map_add', map_smul' := hg }
  have _ : IsLocalizedModule (.powers r) (g'.restrictScalars R) := by
    change IsLocalizedModule (.powers r) g.toLinearMap; infer_instance
  have hbij_ker := LinearMap.beauvilleLaszlo_reduceModIdeal_snd_bijective f' g' hf n
  let K := LinearMap.ker ((f'.restrictScalars R).coprod (-g'.restrictScalars R))
  let e := pullbackLinearEquivKer f g
  let e_red : (AlgHom.pullback f g ⧸
        (Ideal.span {r} ^ n • ⊤ : Submodule R (AlgHom.pullback f g))) ≃ₗ[R]
      (K ⧸ (Ideal.span {r} ^ n • ⊤ : Submodule R K)) :=
    LinearEquiv.ofLinearMap ((e.toLinearMap.reduceModIdeal (Ideal.span {r} ^ n)).restrictScalars R)
      ((e.symm.toLinearMap.reduceModIdeal (Ideal.span {r} ^ n)).restrictScalars R)
      (LinearMap.ext fun q ↦ by
        rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
        exact congrArg Submodule.Quotient.mk (e.apply_symm_apply x))
      (LinearMap.ext fun q ↦ by
        rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
        exact congrArg Submodule.Quotient.mk (e.symm_apply_apply x))
  have hbij_red : Function.Bijective
      ((AlgHom.pullbackSnd f g).toLinearMap.reduceModIdeal (Ideal.span {r} ^ n)) := by
    have hcomp : ⇑((AlgHom.pullbackSnd f g).toLinearMap.reduceModIdeal (Ideal.span {r} ^ n)) =
        ⇑((LinearMap.snd R B₁ B₂ ∘ₗ K.subtype).reduceModIdeal (Ideal.span {r} ^ n)) ∘ ⇑e_red := by
      funext q; rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩; rfl
    rw [hcomp]; exact hbij_ker.comp e_red.bijective
  refine ⟨Ideal.quotientMap_injective' fun x hx ↦ ?_, fun q ↦ ?_⟩
  · rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      mem_span_algebraMap_pow_iff (r := r) n, ← Submodule.Quotient.mk_eq_zero] at hx
    have h0 := hbij_red.1 (show (AlgHom.pullbackSnd f g).toLinearMap.reduceModIdeal
        (Ideal.span {r} ^ n) (Submodule.Quotient.mk x) =
        (AlgHom.pullbackSnd f g).toLinearMap.reduceModIdeal (Ideal.span {r} ^ n) 0 from
      hx.trans (map_zero _).symm)
    rwa [Submodule.Quotient.mk_eq_zero, ← mem_span_algebraMap_pow_iff (r := r) n] at h0
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨q₀, hq₀⟩ := hbij_red.2 (Submodule.Quotient.mk y)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.Quotient.eq,
      mem_span_algebraMap_pow_iff (r := r) n]
    rwa [LinearMap.reduceModIdeal_apply, Submodule.Quotient.eq] at hq₀

/-- `AlgHom.pullbackSnd f g` induces an `R`-algebra equivalence modulo `r ^ n` for every `n : ℕ`. -/
noncomputable def pullbackModPowAlgEquiv
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) (n : ℕ) :
    (AlgHom.pullback f g ⧸ Ideal.span {algebraMap R (AlgHom.pullback f g) r} ^ n) ≃ₐ[R]
      (B₂ ⧸ Ideal.span {algebraMap R B₂ r} ^ n) :=
  AlgEquiv.ofBijective (Ideal.quotientMapₐ (Ideal.span {algebraMap R B₂ r} ^ n)
    (AlgHom.pullbackSnd f g) ((Ideal.pow_right_mono (pullbackSnd_span_le (r := r) f g) n).trans
      (Ideal.le_comap_pow _ n))) (pullbackSnd_quotientMap_bijective f g hf hg n)

/-- Definitional unfolding of `AlgHom.pullbackModPowAlgEquiv`. -/
theorem pullbackModPowAlgEquiv_def
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) (n : ℕ) :
    (pullbackModPowAlgEquiv f g hf hg n).toAlgHom = Ideal.quotientMapₐ
      (Ideal.span {algebraMap R B₂ r} ^ n) (AlgHom.pullbackSnd f g) ((Ideal.pow_right_mono
        (pullbackSnd_span_le (r := r) f g) n).trans (Ideal.le_comap_pow _ n)) := by rfl

/-- `pullbackModPowAlgEquiv` sends the residue class of `x` to that of `pullbackSnd f g x`. -/
@[simp, grind =] theorem pullbackModPowAlgEquiv_mk
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) (n : ℕ) (x : AlgHom.pullback f g) :
    pullbackModPowAlgEquiv f g hf hg n (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (AlgHom.pullbackSnd f g x) := by rfl

/-- Inverse of `pullbackModPowAlgEquiv` on the residue class of `(x : B₁ × B₂).2`. -/
@[simp, grind =] theorem pullbackModPowAlgEquiv_symm_mk
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) (n : ℕ) (x : AlgHom.pullback f g) :
    (pullbackModPowAlgEquiv f g hf hg n).symm (Ideal.Quotient.mk _ (x : B₁ × B₂).2) =
      Ideal.Quotient.mk _ x :=
  (pullbackModPowAlgEquiv f g hf hg n).symm_apply_eq.mpr
    (pullbackModPowAlgEquiv_mk f g hf hg n x).symm

/-- `AlgHom.pullbackSnd f g` induces an `R̂`-algebra equivalence on `(r)`-adic completions. -/
noncomputable def pullbackCompletionAlgEquiv
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) :
    let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
    AdicCompletion (Ideal.span {algebraMap R (AlgHom.pullback f g) r})
      (AlgHom.pullback f g) ≃ₐ[rHat(R, r)]
      AdicCompletion (Ideal.span {algebraMap R B₂ r}) B₂ :=
  let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
  { AlgEquiv.ofBijective (AdicCompletion.mapₐ (AlgHom.pullbackSnd f g)
      (pullbackSnd_span_le (r := r) f g)) (AdicCompletion.mapₐ_bijective (AlgHom.pullbackSnd f g)
        (pullbackSnd_span_le (r := r) f g) (pullbackSnd_quotientMap_bijective f g hf hg)) with
    commutes' c := by
      change AdicCompletion.mapₐ (AlgHom.pullbackSnd f g) (pullbackSnd_span_le (r := r) f g)
        (AdicCompletion.mapₐ (Algebra.ofId R (AlgHom.pullback f g)) _ c) =
        algebraMap rHat(R, r) (AdicCompletion (Ideal.span {algebraMap R B₂ r}) B₂) c
      rw [AdicCompletion.mapₐ_mapₐ, ← AdicCompletion.mapₐ_ofId_eq_algebraMap
        ((by rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
          Algebra.ofId_apply]; exact Ideal.mem_span_singleton_self _))]
      congr 1 }

/-- Definitional unfolding of `AlgHom.pullbackCompletionAlgEquiv` on underlying ring maps. -/
theorem pullbackCompletionAlgEquiv_def
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) :
    let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
    (pullbackCompletionAlgEquiv f g hf hg).toRingHom =
      (AdicCompletion.mapₐ (AlgHom.pullbackSnd f g)
        (pullbackSnd_span_le (r := r) f g)).toRingHom := by rfl

/-- `pullbackCompletionAlgEquiv` sends `AdicCompletion.of x` to
`AdicCompletion.of (pullbackSnd x)`. -/
@[simp] theorem pullbackCompletionAlgEquiv_of
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) (x : AlgHom.pullback f g) :
    let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
    pullbackCompletionAlgEquiv f g hf hg (AdicCompletion.of _ _ x) =
      AdicCompletion.of _ _ (AlgHom.pullbackSnd f g x) :=
  AdicCompletion.mapₐ_of (AlgHom.pullbackSnd f g) (pullbackSnd_span_le (r := r) f g) x

/-- Inverse of `pullbackCompletionAlgEquiv` on `AdicCompletion.of (x : B₁ × B₂).2`. -/
@[simp] theorem pullbackCompletionAlgEquiv_symm_of
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) (x : AlgHom.pullback f g) :
    let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
    (pullbackCompletionAlgEquiv f g hf hg).symm (AdicCompletion.of _ _ (x : B₁ × B₂).2) =
      AdicCompletion.of _ _ x := by
  let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
  exact (pullbackCompletionAlgEquiv f g hf hg).symm_apply_eq.mpr
    (pullbackCompletionAlgEquiv_of f g hf hg x).symm
section Complete
variable [IsAdicComplete (Ideal.span {r}) B₂]

/-- When `B₂` is `(r)`-adically complete, the `(r)`-adic completion of `pullback f g` is
isomorphic to `B₂` as an `R̂`-algebra. -/
noncomputable def pullbackCompleteAlgEquiv
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) :
    let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
    AdicCompletion (Ideal.span {algebraMap R (AlgHom.pullback f g) r})
      (AlgHom.pullback f g) ≃ₐ[rHat(R, r)] B₂ :=
  let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
  have _ : IsAdicComplete (Ideal.span {algebraMap R B₂ r}) B₂ :=
    isAdicComplete_span_algebraMap (R := R) (B₂ := B₂) (r := r)
  have _ : IsScalarTower rHat(R, r) B₂ (AdicCompletion (Ideal.span {algebraMap R B₂ r}) B₂) :=
    .of_algebraMap_eq' rfl
  (pullbackCompletionAlgEquiv f g hf hg).trans
    ((AdicCompletion.ofAlgEquiv (Ideal.span {algebraMap R B₂ r})).symm.restrictScalars rHat(R, r))

/-- Definitional unfolding of `AlgHom.pullbackCompleteAlgEquiv`. -/
theorem pullbackCompleteAlgEquiv_def
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) :
    let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
    pullbackCompleteAlgEquiv f g hf hg =
      have _ : IsAdicComplete (Ideal.span {algebraMap R B₂ r}) B₂ :=
        isAdicComplete_span_algebraMap (R := R) (B₂ := B₂) (r := r)
      have _ : IsScalarTower rHat(R, r) B₂ (AdicCompletion (Ideal.span {algebraMap R B₂ r}) B₂) :=
        .of_algebraMap_eq' rfl
      (pullbackCompletionAlgEquiv f g hf hg).trans
        ((AdicCompletion.ofAlgEquiv (Ideal.span {algebraMap R B₂ r})).symm.restrictScalars
          rHat(R, r)) := by rfl

/-- `pullbackCompleteAlgEquiv` sends `AdicCompletion.of x` to `AlgHom.pullbackSnd f g x`. -/
@[simp] theorem pullbackCompleteAlgEquiv_of
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) (x : AlgHom.pullback f g) :
    let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
    pullbackCompleteAlgEquiv f g hf hg (AdicCompletion.of _ _ x) = AlgHom.pullbackSnd f g x := by
  let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
  have _ : IsAdicComplete (Ideal.span {algebraMap R B₂ r}) B₂ :=
    isAdicComplete_span_algebraMap (R := R) (B₂ := B₂) (r := r)
  have _ : IsScalarTower rHat(R, r) B₂ (AdicCompletion (Ideal.span {algebraMap R B₂ r}) B₂) :=
    .of_algebraMap_eq' rfl
  rw [pullbackCompleteAlgEquiv_def, AlgEquiv.trans_apply, pullbackCompletionAlgEquiv_of,
    AlgEquiv.restrictScalars_apply, AdicCompletion.ofAlgEquiv_symm_of]

/-- Inverse of `pullbackCompleteAlgEquiv` on `AlgHom.pullbackSnd`. -/
theorem pullbackCompleteAlgEquiv_symm_snd
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) (x : AlgHom.pullback f g) :
    let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
    (pullbackCompleteAlgEquiv f g hf hg).symm (AlgHom.pullbackSnd f g x) =
      AdicCompletion.of _ _ x := by
  let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
  exact (pullbackCompleteAlgEquiv f g hf hg).symm_apply_eq.mpr
    (pullbackCompleteAlgEquiv_of f g hf hg x).symm

/-- Inverse of `pullbackCompleteAlgEquiv` on the coerced second coordinate `(x : B₁ × B₂).2`. -/
@[simp] theorem pullbackCompleteAlgEquiv_symm_coe_snd
    (hf : Function.Surjective ((toAwayLinearMap (r := r) f).liftBaseChange rHatAway(R, r)))
    (hg : ∀ (c : rHat(R, r)) (x : B₂), g (c • x) = c • g x) (x : AlgHom.pullback f g) :
    let _ := AdicCompletion.spanAlgebra R (AlgHom.pullback f g) r
    (pullbackCompleteAlgEquiv f g hf hg).symm (x : B₁ × B₂).2 =
      AdicCompletion.of _ _ x :=
  pullbackCompleteAlgEquiv_symm_snd f g hf hg x
end Complete
end AlgebraCompletion
end AlgHom

/-! ### Part 3: Active Beauville–Laszlo witness at `(ℤ, 2)` -/

section Witness

-- Active Beauville–Laszlo witness at `(ℤ, 2)` satisfying all glueing hypotheses nontrivially.
example :
    let R_hat := _root_.AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ
    let R_r := Localization.Away (2 : ℤ)
    let R_hat_r := Localization.Away (algebraMap ℤ R_hat 2)
    let _ : Algebra R_r R_hat_r := (Localization.awayMap (algebraMap ℤ R_hat) (2 : ℤ)).toAlgebra
    ∃ (f : R_r →ₗ[R_r] R_hat_r) (g : R_hat →ₗ[R_hat] R_hat_r),
      IsBaseChange R_hat_r f ∧ IsLocalizedModule (.powers (2 : ℤ)) (g.restrictScalars ℤ) ∧
      IsAdicComplete (Ideal.span {(2 : ℤ)}) R_hat ∧
      Nontrivial (LinearMap.ker ((f.restrictScalars ℤ).coprod (-g.restrictScalars ℤ))) := by
  let R_hat := _root_.AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ
  let R_r := Localization.Away (2 : ℤ)
  let R_hat_r := Localization.Away (algebraMap ℤ R_hat 2)
  let _ : Algebra R_r R_hat_r := (Localization.awayMap (algebraMap ℤ R_hat) (2 : ℤ)).toAlgebra
  let f : R_r →ₗ[R_r] R_hat_r := Algebra.linearMap R_r R_hat_r
  let g : R_hat →ₗ[R_hat] R_hat_r := Algebra.linearMap R_hat R_hat_r
  have hmap2 : algebraMap ℤ R_hat 2 = 2 := map_ofNat (algebraMap ℤ R_hat) 2
  have hmap2_r : algebraMap R_hat R_hat_r (algebraMap ℤ R_hat 2) = 2 := by
    rw [congrArg (algebraMap R_hat R_hat_r) hmap2, map_ofNat]
  have hloc : IsLocalizedModule (.powers (2 : ℤ)) (g.restrictScalars ℤ) := by
    refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ ?_
    · rw [Module.End.isUnit_iff]
      refine ⟨fun x y hxy ↦ (IsLocalization.Away.algebraMap_isUnit (S := R_hat_r)
        (algebraMap ℤ R_hat 2)).mul_right_injective ?_,
        fun y ↦ ⟨IsLocalization.Away.invSelf (algebraMap ℤ R_hat 2) * y, ?_⟩⟩
      · change (2 : ℤ) • x = (2 : ℤ) • y at hxy
        rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_ofNat, ← hmap2_r] at hxy; exact hxy
      · change (2 : ℤ) • (IsLocalization.Away.invSelf (algebraMap ℤ R_hat 2) * y) = y
        rw [zsmul_eq_mul, Int.cast_ofNat, ← mul_assoc,
          show (2 : R_hat_r) * IsLocalization.Away.invSelf (algebraMap ℤ R_hat 2) = 1 by
            simpa only [hmap2_r] using
              IsLocalization.Away.mul_invSelf (S := R_hat_r) (algebraMap ℤ R_hat 2), one_mul]
    · intro y; obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (algebraMap ℤ R_hat 2) y
      refine ⟨n, x, ?_⟩; change (2 : ℤ) ^ n • y = algebraMap R_hat R_hat_r x
      rw [zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat, mul_comm, ← hx, ← hmap2_r]
    · intro x hx; obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (IsLocalization.map_eq_zero_iff (.powers (algebraMap ℤ R_hat 2)) R_hat_r x).mp hx
      refine ⟨n, ?_⟩; change (2 : ℤ) ^ n • x = 0; rw [zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat]
      change ((algebraMap ℤ R_hat 2) ^ n) * x = 0 at hn; rwa [hmap2] at hn
  have _ : Nontrivial R_hat := ⟨⟨1, 0, fun h10 ↦ by
    have hev := congrArg (RingHom.toAddMonoidHom
      (_root_.AdicCompletion.evalₐ (Ideal.span {(2 : ℤ)}) 1).toRingHom) h10
    change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)} ^ 1) 1 =
      Ideal.Quotient.mk (Ideal.span {(2 : ℤ)} ^ 1) 0 at hev
    rw [pow_one, Ideal.Quotient.eq, sub_zero, Ideal.mem_span_singleton] at hev
    obtain ⟨k, hk⟩ := hev; omega⟩⟩
  let k1 : LinearMap.ker ((f.restrictScalars ℤ).coprod (-g.restrictScalars ℤ)) := ⟨(1, 1), by
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.restrictScalars_apply,
      LinearMap.neg_apply, LinearMap.restrictScalars_apply]
    change algebraMap R_r R_hat_r 1 + -(algebraMap R_hat R_hat_r 1) = 0
    rw [map_one, map_one, add_neg_cancel]⟩
  exact ⟨f, g, IsBaseChange.linearMap R_r R_hat_r, hloc,
    _root_.AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (2 : ℤ)),
    ⟨⟨k1, 0, fun hk ↦ one_ne_zero (congrArg (fun z ↦ z.val.2) hk : (1 : R_hat) = 0)⟩⟩⟩

end Witness

end PaperLib
end
