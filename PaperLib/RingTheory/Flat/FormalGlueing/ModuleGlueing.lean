/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Module

import Mathlib.Data.Nat.Prime.Int
import PaperLib.RingTheory.Flat.FormalGlueing.ExtDescent
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.Algebra.Module.LocalizedModule.Pullback
import TauCeti.RingTheory.FormalGlueing.Injectivity
import TauCeti.RingTheory.FormalGlueing.Morphisms
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Principal Formal Glueing of Elements, Morphisms, Modules, and Algebras

Let $R \to S$ be a flat homomorphism of commutative rings and let $r \in R$ be an element such
that $R / r R \to S / r S$ is bijective (Stacks Project, Tag 05EK), with neither Noetherianity nor
faithful flatness assumed.

1. **Unconditional principal fracture, element lifting, and morphism glueing**: the sequence
   `0 → N → (S ⊗[R] N) × N[1/r] → (S ⊗[R] N)[1/r] → 0` is short exact (`N ≃ ker(δ_N)`), giving
   unique descent of compatible elements and module homomorphisms without faithful flatness.
2. **Principal formal glueing of modules and algebras without $\mathrm{Ext}^1$**: for a principal
   formal-glueing datum $(M_1, M_2, P, f, g)$ across $(R \to S, r)$, $M_1 \times M_2 \to P$ is
   surjective and $K = M_1 \times_P M_2$ satisfies $K[1/r] \simeq M_1$ and $S \otimes_R K \simeq
   M_2$ directly, upgrading to `AlgHom.pullback f g` for associative and commutative algebras.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.TensorProduct.principalFormalGlueingAug`,
  `PaperLib.TensorProduct.principalFormalGlueingDiff`,
  `PaperLib.TensorProduct.principalFormalGlueingKerEquiv`: canonical augmentation and difference
  maps for the principal formal-glueing sequence and the equivalence `N ≃ₗ[R] ker(δ_N)`.
* `PaperLib.LinearMap.principalFormalGlueingFstEquiv`,
  `PaperLib.LinearMap.principalFormalGlueingSndEquiv`: explicit localization and base-change
  equivalences for glued modules.
* `PaperLib.AlgHom.principalFormalGlueingPullbackSndAlgEquiv`: explicit base-change algebra
  equivalence `S ⊗[R] AlgHom.pullback f g ≃ₐ[S] B₂`.

## Main results

* `PaperLib.TensorProduct.principalFormalGlueingDiff_comp_principalFormalGlueingAug`,
  `PaperLib.TensorProduct.injective_principalFormalGlueingAug`,
  `PaperLib.TensorProduct.surjective_principalFormalGlueingDiff`,
  `PaperLib.TensorProduct.existsUnique_principal_formalGlueing_lift`,
  `PaperLib.TensorProduct.exact_principalFormalGlueingAug_principalFormalGlueingDiff`:
  unconditional short exactness of the principal formal-glueing sequence and unique compatible
  element lifting.
* `PaperLib.LinearMap.existsUnique_principal_formalGlueing_lift`,
  `PaperLib.LinearMap.existsUnique_principal_formalGlueing_lift_away`: unconditional descent of
  compatible module homomorphisms across $(R \to S, r)$ without faithful flatness.
* `PaperLib.LinearMap.surjective_coprod_neg_of_principal_formalGlueing`,
  `PaperLib.LinearMap.isLocalizedModule_fst_ker_coprod_of_principal_formalGlueing`,
  `PaperLib.LinearMap.isBaseChange_snd_ker_coprod_of_principal_formalGlueing`: principal module
  glueing without $\mathrm{Ext}^1$.
* `PaperLib.AlgHom.isLocalizedModule_pullbackFst_of_principal_formalGlueing`,
  `PaperLib.AlgHom.isLocalization_away_pullbackFst_of_principal_formalGlueing`,
  `PaperLib.AlgHom.isBaseChange_pullbackSnd_of_principal_formalGlueing`: principal algebra glueing
  via pullbacks.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press (1987),
  doi:10.1017/cbo9781139171762.
* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France **131** (2003),
  553--585, doi:10.24033/bsmf.2455.
* The Stacks Project Authors, *The Stacks Project*, Tag 05EK.

## Tags

formal glueing, flat base change, localization, pullback, module glueing, algebra glueing
-/

public section
noncomputable section

open Function TensorProduct

namespace PaperLib

/-! ### Section 1: Unconditional principal fracture, element lifting, and morphism glueing -/

namespace TensorProduct

section PrincipalSequenceDefs
variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S] (r : R)
  (N : Type*) [AddCommGroup N] [Module R N]

/-- The canonical principal formal-glueing augmentation map
`n ↦ (1 ⊗ₜ n, n / 1) : N →ₗ[R] (S ⊗[R] N) × LocalizedModule (.powers r) N`. -/
def principalFormalGlueingAug : N →ₗ[R] (S ⊗[R] N) × LocalizedModule (.powers r) N :=
  (TensorProduct.mk R S N 1).prod (LocalizedModule.mkLinearMap (.powers r) N)

/-- Definitional unfolding of `TensorProduct.principalFormalGlueingAug`. -/
theorem principalFormalGlueingAug_def :
    principalFormalGlueingAug S r N =
      (TensorProduct.mk R S N 1).prod (LocalizedModule.mkLinearMap (.powers r) N) := by
  rw [principalFormalGlueingAug]

/-- Evaluation of `TensorProduct.principalFormalGlueingAug` on an element `n : N`. -/
@[simp, grind =]
theorem principalFormalGlueingAug_apply (n : N) :
    principalFormalGlueingAug S r N n =
      ((1 : S) ⊗ₜ[R] n, LocalizedModule.mkLinearMap (.powers r) N n) := by
  rw [principalFormalGlueingAug_def]; rfl

/-- The canonical principal formal-glueing difference map
`(y, z) ↦ y / 1 - (1 ⊗ ·)[1/r](z) : (S ⊗[R] N) × N[1/r] →ₗ[R] (S ⊗[R] N)[1/r]`. -/
def principalFormalGlueingDiff :
    (S ⊗[R] N) × LocalizedModule (.powers r) N →ₗ[R] LocalizedModule (.powers r) (S ⊗[R] N) :=
  (LocalizedModule.mkLinearMap (.powers r) (S ⊗[R] N)).coprod
    ((LocalizedModule.map (.powers r) (-TensorProduct.mk R S N 1)).restrictScalars R)

/-- Definitional unfolding of `TensorProduct.principalFormalGlueingDiff`. -/
theorem principalFormalGlueingDiff_def :
    principalFormalGlueingDiff S r N =
      (LocalizedModule.mkLinearMap (.powers r) (S ⊗[R] N)).coprod
        ((LocalizedModule.map (.powers r) (-TensorProduct.mk R S N 1)).restrictScalars R) := by
  rw [principalFormalGlueingDiff]

/-- Evaluation of `TensorProduct.principalFormalGlueingDiff` on a pair `(y, z)`. -/
@[simp, grind =]
theorem principalFormalGlueingDiff_apply (p : (S ⊗[R] N) × LocalizedModule (.powers r) N) :
    principalFormalGlueingDiff S r N p =
      LocalizedModule.mkLinearMap (.powers r) (S ⊗[R] N) p.1 -
        LocalizedModule.map (.powers r) (TensorProduct.mk R S N 1) p.2 := by
  rcases p with ⟨y, z⟩; induction z using LocalizedModule.induction_on with | h m t =>
  rw [principalFormalGlueingDiff_def, LinearMap.coprod_apply, LinearMap.coe_restrictScalars,
    LocalizedModule.map_mk, LocalizedModule.map_mk, LinearMap.neg_apply,
    LocalizedModule.mk_neg, sub_eq_add_neg]

/-- `principalFormalGlueingDiff ∘ₗ principalFormalGlueingAug = 0` unconditionally. -/
@[simp, grind =]
theorem principalFormalGlueingDiff_comp_principalFormalGlueingAug :
    principalFormalGlueingDiff S r N ∘ₗ principalFormalGlueingAug S r N = 0 := by
  ext n; rw [LinearMap.comp_apply, LinearMap.zero_apply, principalFormalGlueingAug_apply,
    principalFormalGlueingDiff_apply]
  dsimp only; rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mkLinearMap_apply,
    LocalizedModule.map_mk, TensorProduct.mk_apply, sub_self]
end PrincipalSequenceDefs

section PrincipalFracture
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {r : R}

private lemma exists_scalar_sub_pow_mul_of_quotientMap_bijective
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (d : ℕ) (s : S) :
    ∃ (a : R) (s' : S), s = algebraMap R S a - algebraMap R S r ^ d * s' := by
  obtain ⟨q, hq⟩ := (Ideal.quotientMap_map_pow_bijective hr d).2 (Ideal.Quotient.mk _ s)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hq
  obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton.mp
    (by simpa [Ideal.map_span, Ideal.span_singleton_pow] using hq :
      algebraMap R S a - s ∈ Ideal.span {algebraMap R S r ^ d})
  exact ⟨a, s', by linear_combination -hs'⟩

/-- Injectivity of the principal formal-glueing augmentation `N →ₗ[R] (S ⊗[R] N) × N[1/r]`. -/
theorem injective_principalFormalGlueingAug
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (N : Type*) [AddCommGroup N] [Module R N] :
    Injective (principalFormalGlueingAug S r N) := by
  have hr' : Bijective (Ideal.quotientMap ((Ideal.span (({r} : Finset R) : Set R)).map
      (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map) := by rwa [Finset.coe_singleton]
  refine (injective_iff_map_eq_zero _).mpr fun n hn ↦ ?_
  rw [principalFormalGlueingAug_apply] at hn
  exact TauCeti.eq_zero_of_one_tmul_eq_zero_of_localized hr' n (congrArg Prod.fst hn) fun g hg ↦ by
    rw [Finset.mem_singleton.mp hg]; exact congrArg Prod.snd hn

/-- Surjectivity of `(S ⊗[R] N) × N[1/r] →ₗ[R] (S ⊗[R] N)[1/r]` without faithful flatness. -/
theorem surjective_principalFormalGlueingDiff
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (N : Type*) [AddCommGroup N] [Module R N] :
    Surjective (principalFormalGlueingDiff S r N) := by
  intro w; induction w using LocalizedModule.induction_on with | h y t =>
  obtain ⟨d, hd⟩ := (Submonoid.mem_powers_iff (t : R) r).mp t.2
  induction y using TensorProduct.inductionOn with
  | tmul s n₀ =>
    obtain ⟨a, s', hs_eq⟩ := exists_scalar_sub_pow_mul_of_quotientMap_bijective hr d s
    refine ⟨((-s') ⊗ₜ[R] n₀, -LocalizedModule.mk (a • n₀) t), ?_⟩
    rw [principalFormalGlueingDiff_apply]; dsimp only
    have ha_tmul : (1 : S) ⊗ₜ[R] (a • n₀) = algebraMap R S a ⊗ₜ[R] n₀ := by
      rw [← smul_tmul, Algebra.algebraMap_eq_smul_one]
    rw [map_neg, sub_neg_eq_add, LocalizedModule.map_mk, TensorProduct.mk_apply, ha_tmul,
      LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_add_mk, one_smul, Submonoid.smul_def,
      ← hd, TensorProduct.smul_tmul', _root_.Algebra.smul_def, map_pow, ← add_tmul, one_mul]
    exact congrArg (fun x ↦ LocalizedModule.mk (x ⊗ₜ[R] n₀) t) (by rw [hs_eq]; ring)
  | add y₁ y₂ hy₁ hy₂ =>
    obtain ⟨p₁, hp₁⟩ := hy₁; obtain ⟨p₂, hp₂⟩ := hy₂
    exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂, LocalizedModule.mk_add_mk, ← smul_add,
      LocalizedModule.mk_cancel_common_left]⟩

/-- **Unconditional principal formal-glueing element lifting.** When `S` is flat over `R` and
`R ⧸ (r) → S ⧸ (r)S` is bijective, every compatible pair `(y, z) ∈ (S ⊗[R] N) × N[1/r]` agreeing in
`(S ⊗[R] N)[1/r]` lifts to a unique `n : N` with `1 ⊗ₜ n = y` and `n / 1 = z`. -/
theorem existsUnique_principal_formalGlueing_lift
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    {N : Type*} [AddCommGroup N] [Module R N] (y : S ⊗[R] N) (z : LocalizedModule (.powers r) N)
    (hz : LocalizedModule.map (.powers r) (TensorProduct.mk R S N 1) z =
        LocalizedModule.mkLinearMap (.powers r) (S ⊗[R] N) y) :
    ∃! n : N, (1 : S) ⊗ₜ[R] n = y ∧ LocalizedModule.mkLinearMap (.powers r) N n = z := by
  have hr' : Bijective (Ideal.quotientMap ((Ideal.span (({r} : Finset R) : Set R)).map
      (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map) := by rwa [Finset.coe_singleton]
  obtain ⟨n₁, hn₁⟩ := (TensorProduct.mem_range_mk_one_iff_locally_mem_range y hr').mpr
    fun g hg ↦ by rw [Finset.mem_singleton.mp hg]; exact ⟨z, hz⟩
  let locN := LocalizedModule.mkLinearMap (.powers r) N
  let locSN := LocalizedModule.mkLinearMap (.powers r) (S ⊗[R] N)
  let η := TensorProduct.mk R S N 1
  let w := z - locN n₁
  obtain ⟨⟨u, t⟩, hw⟩ := IsLocalizedModule.mk'_surjective (.powers r) locN w
  change IsLocalizedModule.mk' locN u t = w at hw
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff (t : R) r).mp t.2
  have htw : t • w = locN u := by rw [← hw, IsLocalizedModule.mk'_cancel']
  have hmap_w : LocalizedModule.map (.powers r) η w = 0 := by
    change LocalizedModule.map (.powers r) η (z - LocalizedModule.mkLinearMap (.powers r) N n₁) = 0
    rw [map_sub, hz, LocalizedModule.mkLinearMap_apply, LocalizedModule.mkLinearMap_apply,
      LocalizedModule.map_mk, hn₁, sub_self]
  have hloc_u : locSN (η u) = 0 := by
    have hmap_u : LocalizedModule.map (.powers r) η (locN u) = locSN (η u) :=
      LocalizedModule.map_mk (.powers r) η u 1
    rw [← hmap_u, ← htw, LinearMap.map_smul_of_tower, hmap_w, smul_zero]
  obtain ⟨s_m, hsm⟩ := (IsLocalizedModule.eq_zero_iff (.powers r) locSN).mp hloc_u
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff (s_m : R) r).mp s_m.2
  have hmem_ker : r ^ m • u ∈ LinearMap.ker η := by
    rw [LinearMap.mem_ker, map_smul, hm, ← Submonoid.smul_def]; exact hsm
  obtain ⟨v, hv_ker, hv_eq⟩ := FormalGlueing.exists_mem_ker_mk_one_pow_smul_eq hr hmem_ker (k + m)
  have hw_eq : w = locN v := by
    let tkm : Submonoid.powers r := ⟨r ^ (k + m), (Submonoid.mem_powers_iff _ r).mpr ⟨k + m, rfl⟩⟩
    rw [← IsLocalizedModule.smul_inj locN tkm]
    have h1 : tkm • w = r ^ m • (t • w) := by
      rw [Submonoid.smul_def, Submonoid.smul_def, ← hk, show (tkm : R) = r ^ (k + m) from rfl,
        pow_add, mul_comm, mul_smul]
    rw [h1, htw, ← map_smul, ← hv_eq, Submonoid.smul_def,
      show (tkm : R) = r ^ (k + m) from rfl, map_smul]
  have hnvS : η (n₁ + v) = y := by rw [map_add, hn₁, LinearMap.mem_ker.mp hv_ker, add_zero]
  have hnvr : locN (n₁ + v) = z := by rw [map_add, ← hw_eq, add_sub_cancel]
  refine ⟨n₁ + v, ⟨hnvS, hnvr⟩, fun n' ⟨hn'S, hn'r⟩ ↦ injective_principalFormalGlueingAug hr N ?_⟩
  rw [principalFormalGlueingAug_apply, principalFormalGlueingAug_apply]
  exact Prod.ext (hn'S.trans hnvS.symm) (hn'r.trans hnvr.symm)

/-- Exactness at the middle term of `0 → N → (S ⊗[R] N) × N[1/r] → (S ⊗[R] N)[1/r] → 0`. -/
theorem exact_principalFormalGlueingAug_principalFormalGlueingDiff
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (N : Type*) [AddCommGroup N] [Module R N] :
    Exact (principalFormalGlueingAug S r N) (principalFormalGlueingDiff S r N) := by
  intro ⟨y, z⟩; rw [principalFormalGlueingDiff_apply, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · obtain ⟨n, ⟨hnS, hnr⟩, -⟩ := existsUnique_principal_formalGlueing_lift hr y z h.symm
    exact ⟨n, (principalFormalGlueingAug_apply S r N n).trans (Prod.ext hnS hnr)⟩
  · rw [principalFormalGlueingAug_apply] at hn
    have hnS : (1 : S) ⊗ₜ[R] n = y := congrArg Prod.fst hn
    have hnr : LocalizedModule.mkLinearMap (.powers r) N n = z := congrArg Prod.snd hn
    dsimp only; rw [← hnS, ← hnr, LocalizedModule.mkLinearMap_apply,
      LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk, TensorProduct.mk_apply]

/-- The canonical `R`-linear equivalence `N ≃ₗ[R] LinearMap.ker (principalFormalGlueingDiff S r N)`.
-/
def principalFormalGlueingKerEquiv
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (N : Type*) [AddCommGroup N] [Module R N] :
    N ≃ₗ[R] LinearMap.ker (principalFormalGlueingDiff S r N) :=
  LinearEquiv.ofBijective
    ((principalFormalGlueingAug S r N).codRestrict
      (LinearMap.ker (principalFormalGlueingDiff S r N)) fun n ↦ by
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
          principalFormalGlueingDiff_comp_principalFormalGlueingAug, LinearMap.zero_apply])
    (show Bijective _ from
      ⟨fun a b hab ↦ injective_principalFormalGlueingAug hr N (congrArg Subtype.val hab),
        fun ⟨p, hp⟩ ↦
          ((exact_principalFormalGlueingAug_principalFormalGlueingDiff hr N p).mp hp).imp
            fun _ hn ↦ Subtype.ext hn⟩)

/-- Definitional unfolding of `TensorProduct.principalFormalGlueingKerEquiv`. -/
theorem principalFormalGlueingKerEquiv_def
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (N : Type*) [AddCommGroup N] [Module R N] :
    (principalFormalGlueingKerEquiv hr N).toLinearMap =
      (principalFormalGlueingAug S r N).codRestrict
        (LinearMap.ker (principalFormalGlueingDiff S r N)) (fun n ↦ by
          rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
            principalFormalGlueingDiff_comp_principalFormalGlueingAug, LinearMap.zero_apply]) :=
  LinearMap.ext fun n ↦ by
    rw [LinearEquiv.coe_coe, principalFormalGlueingKerEquiv, LinearEquiv.ofBijective_apply]

/-- Underlying coordinate value of `TensorProduct.principalFormalGlueingKerEquiv`. -/
@[simp, grind =]
theorem coe_principalFormalGlueingKerEquiv_apply
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) {N : Type*} [AddCommGroup N] [Module R N] (n : N) :
    ((principalFormalGlueingKerEquiv hr N n :
      LinearMap.ker (principalFormalGlueingDiff S r N)) :
      (S ⊗[R] N) × LocalizedModule (.powers r) N) = principalFormalGlueingAug S r N n :=
  congrArg Subtype.val (LinearMap.congr_fun (principalFormalGlueingKerEquiv_def hr N) n)

/-- Applying `1 ⊗ₜ ·` to `(principalFormalGlueingKerEquiv hr N).symm p` recovers `p.1.1`. -/
@[simp, grind =]
theorem principalFormalGlueingKerEquiv_symm_apply_tmul_one
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) {N : Type*} [AddCommGroup N] [Module R N]
    (p : LinearMap.ker (principalFormalGlueingDiff S r N)) :
    (1 : S) ⊗ₜ[R] (principalFormalGlueingKerEquiv hr N).symm p = p.1.1 := by
  have h := congrArg Subtype.val ((principalFormalGlueingKerEquiv hr N).apply_symm_apply p)
  rw [coe_principalFormalGlueingKerEquiv_apply, principalFormalGlueingAug_apply] at h
  exact congrArg Prod.fst h

/-- Applying `LocalizedModule.mkLinearMap` to `(principalFormalGlueingKerEquiv hr N).symm p`
recovers the localized coordinate `p.1.2`. -/
@[grind =]
theorem principalFormalGlueingKerEquiv_symm_apply_mkLinearMap
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) {N : Type*} [AddCommGroup N] [Module R N]
    (p : LinearMap.ker (principalFormalGlueingDiff S r N)) :
    LocalizedModule.mkLinearMap (.powers r) N ((principalFormalGlueingKerEquiv hr N).symm p) =
      p.1.2 := by
  have h := congrArg Subtype.val ((principalFormalGlueingKerEquiv hr N).apply_symm_apply p)
  rw [coe_principalFormalGlueingKerEquiv_apply, principalFormalGlueingAug_apply] at h
  exact congrArg Prod.snd h

/-- Applying `LocalizedModule.mk · 1` to `(principalFormalGlueingKerEquiv hr N).symm p` recovers
the localized coordinate `p.1.2`. -/
@[simp, grind =]
theorem principalFormalGlueingKerEquiv_symm_apply_mk_one
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) {N : Type*} [AddCommGroup N] [Module R N]
    (p : LinearMap.ker (principalFormalGlueingDiff S r N)) :
    LocalizedModule.mk ((principalFormalGlueingKerEquiv hr N).symm p) (1 : Submonoid.powers r) =
      p.1.2 :=
  principalFormalGlueingKerEquiv_symm_apply_mkLinearMap hr p
end PrincipalFracture

end TensorProduct

namespace LinearMap

section PrincipalMorphismGlueing
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {r : R}

/-- **Unconditional principal morphism glueing (`R`-linear local map formulation).** Every
compatible pair of `fS : S ⊗[R] M →ₗ[S] S ⊗[R] N` and
`fr : LocalizedModule (.powers r) M →ₗ[R] LocalizedModule (.powers r) N` descends to a unique
`f : M →ₗ[R] N` without faithful flatness or Noetherianity. -/
theorem existsUnique_principal_formalGlueing_lift
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (fS : S ⊗[R] M →ₗ[S] S ⊗[R] N)
    (fr : LocalizedModule (.powers r) M →ₗ[R] LocalizedModule (.powers r) N)
    (hcompat :
      (LocalizedModule.map (.powers r) (fS.restrictScalars R)).restrictScalars R ∘ₗ
        (LocalizedModule.map (.powers r) (TensorProduct.mk R S M 1)).restrictScalars R =
      (LocalizedModule.map (.powers r) (TensorProduct.mk R S N 1)).restrictScalars R ∘ₗ fr) :
    ∃! f : M →ₗ[R] N, f.baseChange S = fS ∧
      (LocalizedModule.map (.powers r) f).restrictScalars R = fr := by
  have hex (m : M) : ∃! n : N, (1 : S) ⊗ₜ[R] n = fS (1 ⊗ₜ[R] m) ∧
      LocalizedModule.mkLinearMap (.powers r) N n =
        fr (LocalizedModule.mkLinearMap (.powers r) M m) := by
    refine TensorProduct.existsUnique_principal_formalGlueing_lift hr (fS (1 ⊗ₜ[R] m))
      (fr (LocalizedModule.mkLinearMap (.powers r) M m)) ?_
    simpa only [LinearMap.comp_apply, LocalizedModule.map_mk, LinearMap.coe_restrictScalars,
      TensorProduct.mk_apply, LocalizedModule.mkLinearMap_apply] using
      (LinearMap.congr_fun hcompat (LocalizedModule.mk m 1)).symm
  let φ := (fS.restrictScalars R ∘ₗ TensorProduct.mk R S M 1).prod
    (fr ∘ₗ LocalizedModule.mkLinearMap (.powers r) M)
  have hφ_mem : ∀ m : M, φ m ∈ LinearMap.range (TensorProduct.principalFormalGlueingAug S r N) :=
    fun m ↦ (hex m).exists.imp fun _ hn ↦
      (TensorProduct.principalFormalGlueingAug_apply S r N _).trans (Prod.ext hn.1 hn.2)
  let F : M →ₗ[R] N := LinearMap.codRestrictOfInjective φ
    (TensorProduct.principalFormalGlueingAug S r N)
    (TensorProduct.injective_principalFormalGlueingAug hr N) hφ_mem
  have hF_aug (m : M) :
      ((1 : S) ⊗ₜ[R] F m, LocalizedModule.mkLinearMap (.powers r) N (F m)) = φ m :=
    (TensorProduct.principalFormalGlueingAug_apply S r N (F m)).symm.trans
      (LinearMap.codRestrictOfInjective_comp_apply φ (TensorProduct.principalFormalGlueingAug S r N)
        (TensorProduct.injective_principalFormalGlueingAug hr N) hφ_mem m)
  refine ⟨F, ⟨by ext m; exact congrArg Prod.fst (hF_aug m), ?_⟩, fun F' ⟨hF'S, hF'r⟩ ↦ ?_⟩
  · apply IsLocalizedModule.linearMap_ext (.powers r)
      (LocalizedModule.mkLinearMap (.powers r) M) (LocalizedModule.mkLinearMap (.powers r) N)
    ext m; exact (IsLocalizedModule.map_apply (.powers r)
      (LocalizedModule.mkLinearMap (.powers r) M)
      (LocalizedModule.mkLinearMap (.powers r) N) F m).trans (congrArg Prod.snd (hF_aug m))
  · ext m
    refine (hex m).unique ⟨by simpa using LinearMap.congr_fun hF'S (1 ⊗ₜ[R] m), ?_⟩
      ⟨congrArg Prod.fst (hF_aug m), congrArg Prod.snd (hF_aug m)⟩
    simpa only [LinearMap.coe_restrictScalars, LocalizedModule.map_mk,
      LocalizedModule.mkLinearMap_apply] using LinearMap.congr_fun hF'r (LocalizedModule.mk m 1)

/-- **Unconditional principal morphism glueing (`Localization.Away r`-linear formulation).** -/
theorem existsUnique_principal_formalGlueing_lift_away
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (fS : S ⊗[R] M →ₗ[S] S ⊗[R] N)
    (fr : LocalizedModule (.powers r) M →ₗ[Localization.Away r] LocalizedModule (.powers r) N)
    (hcompat : LocalizedModule.map (.powers r) (fS.restrictScalars R) ∘ₗ
        LocalizedModule.map (.powers r) (TensorProduct.mk R S M 1) =
      LocalizedModule.map (.powers r) (TensorProduct.mk R S N 1) ∘ₗ fr) :
    ∃! f : M →ₗ[R] N, f.baseChange S = fS ∧ LocalizedModule.map (.powers r) f = fr := by
  obtain ⟨f, ⟨hfS, hfr⟩, huniq⟩ := existsUnique_principal_formalGlueing_lift hr fS
    (fr.restrictScalars R) (congrArg (LinearMap.restrictScalars R) hcompat)
  exact ⟨f, ⟨hfS, LinearMap.restrictScalars_injective R hfr⟩, fun f' ⟨hf'S, hf'r⟩ ↦
    huniq f' ⟨hf'S, congrArg (LinearMap.restrictScalars R) hf'r⟩⟩
end PrincipalMorphismGlueing

/-! ### Section 2: Principal formal glueing of modules and algebras without `Ext¹` -/

section PrincipalModuleGlueing

private lemma bijective_localizedModuleMap_self {A : Type*} [CommRing A] (T : Submonoid A)
    {M P : Type*} [AddCommGroup M] [Module A M] [AddCommGroup P] [Module A P]
    (g : M →ₗ[A] P) [IsLocalizedModule T g] : Bijective (LocalizedModule.map T g) := by
  have hPid : IsLocalizedModule T (LinearMap.id : P →ₗ[A] P) :=
    ⟨IsLocalizedModule.map_units g, fun p ↦ ⟨(p, 1), one_smul _ _⟩, fun h ↦ ⟨1, congrArg _ h⟩⟩
  rw [← IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
    g (LinearMap.id : P →ₗ[A] P) (S := T)]
  have hid : IsLocalizedModule.map T g (LinearMap.id : P →ₗ[A] P) g = LinearMap.id := by
    apply IsLocalizedModule.linearMap_ext T g (LinearMap.id : P →ₗ[A] P); ext x; simp
  rw [hid]; exact bijective_id

section OpenLocalization
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (r : R)
  {M₁ M₂ P : Type*} [AddCommGroup M₁] [Module R M₁]
  [Module (Localization.Away r) M₁] [IsScalarTower R (Localization.Away r) M₁]
  [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
  [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]

variable {r} in
/-- For a principal formal-glueing datum `(M₁, M₂, P, f, g)`, the first projection
`π₁ : ker(f.coprod (-g)) →ₗ[R] M₁` exhibits `M₁` as the localization away from `r`. -/
theorem isLocalizedModule_fst_ker_coprod_of_principal_formalGlueing
    (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[S] P) [IsLocalizedModule (.powers r) (g.restrictScalars R)] :
    IsLocalizedModule (.powers r)
      ((LinearMap.fst R M₁ M₂).domRestrict (LinearMap.ker (f.coprod (-g.restrictScalars R)))) := by
  have hM1 := isLocalizedModule_id (.powers r) M₁ (Localization.Away r)
  have hPid : IsLocalizedModule (.powers r) (LinearMap.id : P →ₗ[R] P) :=
    ⟨IsLocalizedModule.map_units (g.restrictScalars R), fun p ↦ ⟨(p, 1), one_smul _ _⟩,
      fun h ↦ ⟨1, congrArg _ h⟩⟩
  have hg_bij := (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
    (g.restrictScalars R) (LinearMap.id : P →ₗ[R] P)).mpr
    (bijective_localizedModuleMap_self (.powers r) (g.restrictScalars R))
  have hfst := LinearMap.isLocalizedModule_fst_ker_coprod f (g.restrictScalars R) (.powers r)
    (LinearMap.id : M₁ →ₗ[R] M₁) (g.restrictScalars R) (LinearMap.id : P →ₗ[R] P) hg_bij
  rwa [show ((LinearMap.id : M₁ →ₗ[R] M₁) ∘ₗ LinearMap.fst R M₁ M₂ ∘ₗ
      (LinearMap.ker (f.coprod (-g.restrictScalars R))).subtype) =
      (LinearMap.fst R M₁ M₂).domRestrict (LinearMap.ker (f.coprod (-g.restrictScalars R))) from
    LinearMap.ext fun _ ↦ rfl] at hfst

/-- The explicit `Localization.Away r`-linear equivalence
`LocalizedModule (.powers r) (ker (f.coprod (-g))) ≃ₗ[Localization.Away r] M₁`. -/
def principalFormalGlueingFstEquiv
    (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[S] P) [IsLocalizedModule (.powers r) (g.restrictScalars R)] :
    LocalizedModule (.powers r) (LinearMap.ker (f.coprod (-g.restrictScalars R)))
      ≃ₗ[Localization.Away r] M₁ :=
  have := isLocalizedModule_fst_ker_coprod_of_principal_formalGlueing (r := r) f g
  (IsLocalizedModule.iso (.powers r) ((LinearMap.fst R M₁ M₂).domRestrict
    (LinearMap.ker (f.coprod (-g.restrictScalars R))))).extendScalarsOfIsLocalization
    (.powers r) (Localization.Away r)

/-- Definitional unfolding of `LinearMap.principalFormalGlueingFstEquiv`. -/
theorem principalFormalGlueingFstEquiv_def
    (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[S] P) [IsLocalizedModule (.powers r) (g.restrictScalars R)] :
    (principalFormalGlueingFstEquiv r f g).restrictScalars R =
      have := isLocalizedModule_fst_ker_coprod_of_principal_formalGlueing (r := r) f g
      IsLocalizedModule.iso (.powers r) ((LinearMap.fst R M₁ M₂).domRestrict
        (LinearMap.ker (f.coprod (-g.restrictScalars R)))) := by
  ext x; rw [principalFormalGlueingFstEquiv]; rfl

/-- Evaluation of `principalFormalGlueingFstEquiv` on a unit-denominator fraction `mk k 1`. -/
@[simp, grind =]
theorem principalFormalGlueingFstEquiv_mk_one
    (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[S] P) [IsLocalizedModule (.powers r) (g.restrictScalars R)]
    (k : LinearMap.ker (f.coprod (-g.restrictScalars R))) :
    principalFormalGlueingFstEquiv r f g (LocalizedModule.mk k 1) = k.1.1 := by
  have := isLocalizedModule_fst_ker_coprod_of_principal_formalGlueing (r := r) f g
  simpa using LinearEquiv.congr_fun (principalFormalGlueingFstEquiv_def r f g)
    (LocalizedModule.mk k 1)

/-- Inverse of `principalFormalGlueingFstEquiv` on the first coordinate `k.1.1`. -/
@[simp, grind =]
theorem principalFormalGlueingFstEquiv_symm_fst
    (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[S] P) [IsLocalizedModule (.powers r) (g.restrictScalars R)]
    (k : LinearMap.ker (f.coprod (-g.restrictScalars R))) :
    (principalFormalGlueingFstEquiv r f g).symm k.1.1 = LocalizedModule.mk k 1 :=
  (principalFormalGlueingFstEquiv r f g).symm_apply_eq.mpr
    (principalFormalGlueingFstEquiv_mk_one r f g k).symm
end OpenLocalization

section BaseChangeProjection
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {r : R}
  {M₁ M₂ P : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
  [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]

private lemma exists_pow_smul_and_scalar_decomp
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[S] P) [IsLocalizedModule (.powers r) (g.restrictScalars R)]
    (s : S) (x : M₁) :
    ∃ (e : ℕ) (z : M₂) (a : R) (t' : S),
      r ^ e • f x = g z ∧ s = algebraMap R S a - algebraMap R S r ^ e * t' := by
  obtain ⟨⟨z, t⟩, hz⟩ := IsLocalizedModule.surj (.powers r) (g.restrictScalars R) (f x)
  obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff (t : R) r).mp t.2
  obtain ⟨a, t', hs_eq⟩ := TensorProduct.exists_scalar_sub_pow_mul_of_quotientMap_bijective hr e s
  exact ⟨e, z, a, t', he ▸ hz, hs_eq⟩

/-- Surjectivity of `f.coprod (-g.restrictScalars R) : M₁ × M₂ →ₗ[R] P` in principal glueing. -/
theorem surjective_coprod_neg_of_principal_formalGlueing
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[S] P)
    (hf : IsBaseChange S f) [IsLocalizedModule (.powers r) (g.restrictScalars R)] :
    Surjective (f.coprod (-g.restrictScalars R)) := by
  intro p; obtain ⟨u, rfl⟩ := hf.liftBaseChange_bijective.2 p
  induction u using TensorProduct.inductionOn with
  | tmul s x =>
    obtain ⟨e, z, a, t', hze, hs_eq⟩ := exists_pow_smul_and_scalar_decomp hr f g s x
    refine ⟨(a • x, t' • z), ?_⟩
    rw [LinearMap.coprod_apply, LinearMap.neg_apply, LinearMap.coe_restrictScalars,
      LinearMap.liftBaseChange_tmul, f.map_smul, g.map_smul, ← hze, ← algebraMap_smul S a (f x),
      ← algebraMap_smul S (r ^ e) (f x), map_pow, hs_eq, sub_smul, mul_comm, mul_smul]; abel
  | add u₁ u₂ hu₁ hu₂ =>
    obtain ⟨p₁, hp₁⟩ := hu₁; obtain ⟨p₂, hp₂⟩ := hu₂
    exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂, map_add]⟩

/-- **Principal formal glueing of modules (direct base-change isomorphism without `Ext¹`).** The
second projection `π₂ : ker(f.coprod (-g)) →ₗ[R] M₂` satisfies `IsBaseChange S π₂` directly. -/
theorem isBaseChange_snd_ker_coprod_of_principal_formalGlueing
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[S] P)
    (hf : IsBaseChange S f) [IsLocalizedModule (.powers r) (g.restrictScalars R)] :
    IsBaseChange S ((LinearMap.snd R M₁ M₂).domRestrict
      (LinearMap.ker (f.coprod (-g.restrictScalars R)))) := by
  have hr' : Bijective (Ideal.quotientMap ((Ideal.span (({r} : Finset R) : Set R)).map
      (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map) := by rwa [Finset.coe_singleton]
  have hgS : IsLocalizedModule (.powers (algebraMap R S r)) g := by
    rw [← Algebra.algebraMapSubmonoid_powers]; exact IsLocalizedModule.of_restrictScalars _ g
  have hinj := LinearMap.injective_liftBaseChange_snd_ker_coprod_of_formalGlueing f g
    hf.liftBaseChange_injective {r} hr' fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx]
      exact (bijective_localizedModuleMap_self (.powers (algebraMap R S r)) g).1
  let K := LinearMap.ker (f.coprod (-g.restrictScalars R))
  let π₂ : K →ₗ[R] M₂ := (LinearMap.snd R M₁ M₂).domRestrict K
  have hexists_lift (u : S ⊗[R] M₁) :
      ∃ (x₀ : M₁) (y' : M₂) (v : S ⊗[R] K),
        f x₀ + g y' = f.liftBaseChange S u ∧ (π₂.liftBaseChange S) v = y' := by
    induction u using TensorProduct.inductionOn with
    | tmul s x =>
      obtain ⟨e, z, a, t', hze, hs_eq⟩ := exists_pow_smul_and_scalar_decomp hr f g s x
      have hk : (r ^ e • x, z) ∈ K := by
        rw [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.neg_apply,
          LinearMap.coe_restrictScalars, f.map_smul, hze, add_neg_cancel]
      refine ⟨a • x, (-t') • z, (-t') ⊗ₜ[R] ⟨(r ^ e • x, z), hk⟩, ?_, by simp [π₂]⟩
      rw [LinearMap.liftBaseChange_tmul, f.map_smul, g.map_smul, ← hze,
        ← algebraMap_smul S a (f x), ← algebraMap_smul S (r ^ e) (f x), map_pow,
        hs_eq, sub_smul, neg_smul, ← sub_eq_add_neg, mul_comm, mul_smul]
    | add u₁ u₂ hu₁ hu₂ =>
      obtain ⟨x₁, y₁, v₁, hfg₁, hv₁⟩ := hu₁; obtain ⟨x₂, y₂, v₂, hfg₂, hv₂⟩ := hu₂
      exact ⟨x₁ + x₂, y₁ + y₂, v₁ + v₂,
        by rw [map_add, map_add, map_add, ← hfg₁, ← hfg₂]; abel, by rw [map_add, hv₁, hv₂]⟩
  refine IsBaseChange.iff_liftBaseChange_bijective.mpr ⟨hinj, fun y ↦ ?_⟩
  obtain ⟨u, hu⟩ := hf.liftBaseChange_bijective.2 (g y)
  obtain ⟨x₀, y', v, hfg, hv⟩ := hexists_lift u
  have hk₀ : (x₀, y - y') ∈ K := by
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.neg_apply,
      LinearMap.coe_restrictScalars, map_sub]
    change f x₀ + -(g y - g y') = 0; rw [neg_sub, ← add_sub_assoc, hfg, hu, sub_self]
  refine ⟨(1 : S) ⊗ₜ[R] (⟨(x₀, y - y'), hk₀⟩ : K) + v, ?_⟩
  rw [map_add, LinearMap.liftBaseChange_tmul, one_smul, hv]; exact sub_add_cancel y y'

/-- The explicit `S`-linear equivalence
`S ⊗[R] LinearMap.ker (f.coprod (-g.restrictScalars R)) ≃ₗ[S] M₂`. -/
def principalFormalGlueingSndEquiv
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[S] P)
    (hf : IsBaseChange S f) [IsLocalizedModule (.powers r) (g.restrictScalars R)] :
    S ⊗[R] LinearMap.ker (f.coprod (-g.restrictScalars R)) ≃ₗ[S] M₂ :=
  (isBaseChange_snd_ker_coprod_of_principal_formalGlueing hr f g hf).equiv

/-- Definitional unfolding of `LinearMap.principalFormalGlueingSndEquiv`. -/
theorem principalFormalGlueingSndEquiv_def
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[S] P)
    (hf : IsBaseChange S f) [IsLocalizedModule (.powers r) (g.restrictScalars R)] :
    principalFormalGlueingSndEquiv hr f g hf =
      (isBaseChange_snd_ker_coprod_of_principal_formalGlueing hr f g hf).equiv := by
  rw [principalFormalGlueingSndEquiv]

/-- Evaluation of `principalFormalGlueingSndEquiv` on a pure tensor `s ⊗ₜ k`. -/
@[simp, grind =]
theorem principalFormalGlueingSndEquiv_tmul
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[S] P)
    (hf : IsBaseChange S f) [IsLocalizedModule (.powers r) (g.restrictScalars R)]
    (s : S) (k : LinearMap.ker (f.coprod (-g.restrictScalars R))) :
    principalFormalGlueingSndEquiv hr f g hf (s ⊗ₜ[R] k) = s • k.1.2 := by
  rw [principalFormalGlueingSndEquiv_def]; exact IsBaseChange.equiv_tmul _ s k

/-- Inverse of `principalFormalGlueingSndEquiv` on the second coordinate `k.1.2`. -/
@[simp, grind =]
theorem principalFormalGlueingSndEquiv_symm_snd
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (f : M₁ →ₗ[R] P) (g : M₂ →ₗ[S] P)
    (hf : IsBaseChange S f) [IsLocalizedModule (.powers r) (g.restrictScalars R)]
    (k : LinearMap.ker (f.coprod (-g.restrictScalars R))) :
    (principalFormalGlueingSndEquiv hr f g hf).symm k.1.2 = (1 : S) ⊗ₜ[R] k :=
  (principalFormalGlueingSndEquiv hr f g hf).symm_apply_eq.mpr
    ((one_smul S k.1.2).symm.trans (principalFormalGlueingSndEquiv_tmul hr f g hf 1 k).symm)
end BaseChangeProjection
end PrincipalModuleGlueing

end LinearMap

namespace AlgHom

section PrincipalAlgebraPullback
section OpenLocalization
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {r : R}

/-- For associative unital `R`-algebras `B₁, B₂, C`, `AlgHom.pullbackFst f g` exhibits `B₁` as the
module localization of `AlgHom.pullback f g` away from `r`. -/
theorem isLocalizedModule_pullbackFst_of_principal_formalGlueing
    {B₁ B₂ C : Type*} [Ring B₁] [Algebra R B₁]
    [Module (Localization.Away r) B₁] [IsScalarTower R (Localization.Away r) B₁]
    [Ring B₂] [Algebra R B₂] [Algebra S B₂] [IsScalarTower R S B₂]
    [Ring C] [Algebra R C] [Algebra S C] [IsScalarTower R S C]
    (f : B₁ →ₐ[R] C) (g : B₂ →ₐ[R] C) (hg_S : ∀ (s : S) (b : B₂), g (s • b) = s • g b)
    [IsLocalizedModule (.powers r) g.toLinearMap] :
    IsLocalizedModule (.powers r) (AlgHom.pullbackFst f g).toLinearMap := by
  let gS : B₂ →ₗ[S] C := ⟨g.toAddHom, hg_S⟩
  have : IsLocalizedModule (.powers r) (gS.restrictScalars R) :=
    ‹IsLocalizedModule (.powers r) g.toLinearMap›
  let eSub := LinearEquiv.ofEq (AlgHom.pullback f g).toSubmodule
    (LinearMap.ker (f.toLinearMap.coprod (-gS.restrictScalars R))) (by
      ext x; change f x.1 = g x.2 ↔ f x.1 + -(g x.2) = 0; rw [← sub_eq_add_neg, sub_eq_zero])
  have hfst := LinearMap.isLocalizedModule_fst_ker_coprod_of_principal_formalGlueing
    (r := r) f.toLinearMap gS
  rw [show (AlgHom.pullbackFst f g).toLinearMap =
      ((LinearMap.fst R B₁ B₂).domRestrict
        (LinearMap.ker (f.toLinearMap.coprod (-gS.restrictScalars R)))) ∘ₗ
        eSub.toLinearMap from LinearMap.ext fun _ ↦ rfl]
  exact (IsLocalizedModule.comp_iff_of_bijective_right (.powers r)
    eSub.toLinearMap eSub.bijective).mpr hfst

/-- Commutative-algebra upgrade of
`AlgHom.isLocalizedModule_pullbackFst_of_principal_formalGlueing`: `B₁` is canonically the ring
localization of `AlgHom.pullback f g` away from `algebraMap R (AlgHom.pullback f g) r`. -/
theorem isLocalization_away_pullbackFst_of_principal_formalGlueing
    {B₁ B₂ C : Type*} [CommRing B₁] [Algebra R B₁]
    [Algebra (Localization.Away r) B₁] [IsScalarTower R (Localization.Away r) B₁]
    [CommRing B₂] [Algebra R B₂] [Algebra S B₂] [IsScalarTower R S B₂]
    [CommRing C] [Algebra R C] [Algebra S C] [IsScalarTower R S C]
    (f : B₁ →ₐ[R] C) (g : B₂ →ₐ[R] C) (hg_S : ∀ (s : S) (b : B₂), g (s • b) = s • g b)
    [IsLocalizedModule (.powers r) g.toLinearMap] :
    let _ : Algebra (AlgHom.pullback f g) B₁ := (AlgHom.pullbackFst f g).toRingHom.toAlgebra
    IsLocalization.Away (algebraMap R (AlgHom.pullback f g) r) B₁ := by
  let _ : Algebra (AlgHom.pullback f g) B₁ := (AlgHom.pullbackFst f g).toRingHom.toAlgebra
  have : IsScalarTower R (AlgHom.pullback f g) B₁ :=
    IsScalarTower.of_algebraMap_eq' (AlgHom.pullbackFst f g).comp_algebraMap.symm
  have hisLoc := isLocalizedModule_iff_isLocalization.mp
    (show IsLocalizedModule (.powers r)
      (IsScalarTower.toAlgHom R (AlgHom.pullback f g) B₁).toLinearMap from
      isLocalizedModule_pullbackFst_of_principal_formalGlueing (r := r) f g hg_S)
  rwa [Algebra.algebraMapSubmonoid_powers] at hisLoc
end OpenLocalization

section BaseChange
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {r : R}

/-- For associative unital `R`-algebras `B₁, B₂, C` in a principal formal-glueing datum,
`AlgHom.pullbackSnd f g` exhibits `B₂` as `S ⊗[R] AlgHom.pullback f g` at the module level. -/
theorem isBaseChange_pullbackSnd_of_principal_formalGlueing
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    {B₁ B₂ C : Type*} [Ring B₁] [Algebra R B₁]
    [Ring B₂] [Algebra R B₂] [Algebra S B₂] [IsScalarTower R S B₂]
    [Ring C] [Algebra R C] [Algebra S C] [IsScalarTower R S C]
    (f : B₁ →ₐ[R] C) (g : B₂ →ₐ[R] C) (hg_S : ∀ (s : S) (b : B₂), g (s • b) = s • g b)
    (hf : IsBaseChange S f.toLinearMap) [IsLocalizedModule (.powers r) g.toLinearMap] :
    IsBaseChange S (AlgHom.pullbackSnd f g).toLinearMap := by
  let gS : B₂ →ₗ[S] C := ⟨g.toAddHom, hg_S⟩
  have : IsLocalizedModule (.powers r) (gS.restrictScalars R) :=
    ‹IsLocalizedModule (.powers r) g.toLinearMap›
  let eSub := LinearEquiv.ofEq (AlgHom.pullback f g).toSubmodule
    (LinearMap.ker (f.toLinearMap.coprod (-gS.restrictScalars R))) (by
      ext x; change f x.1 = g x.2 ↔ f x.1 + -(g x.2) = 0; rw [← sub_eq_add_neg, sub_eq_zero])
  have hsnd := LinearMap.isBaseChange_snd_ker_coprod_of_principal_formalGlueing
    hr f.toLinearMap gS hf
  rw [show (AlgHom.pullbackSnd f g).toLinearMap =
      ((LinearMap.snd R B₁ B₂).domRestrict
        (LinearMap.ker (f.toLinearMap.coprod (-gS.restrictScalars R)))) ∘ₗ
        eSub.toLinearMap from LinearMap.ext fun _ ↦ rfl]
  exact hsnd.comp_equiv eSub

section AlgebraPullbackEquiv
variable {B₁ B₂ C : Type*} [Ring B₁] [Algebra R B₁]
  [Ring B₂] [Algebra R B₂] [Algebra S B₂] [IsScalarTower R S B₂]
  [Ring C] [Algebra R C] [Algebra S C] [IsScalarTower R S C]

/-- **Principal formal glueing of algebras (`S ⊗[R] AlgHom.pullback f g ≃ₐ[S] B₂`).** -/
def principalFormalGlueingPullbackSndAlgEquiv
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (f : B₁ →ₐ[R] C) (g : B₂ →ₐ[R] C) (hg_S : ∀ (s : S) (b : B₂), g (s • b) = s • g b)
    (hf : IsBaseChange S f.toLinearMap) [IsLocalizedModule (.powers r) g.toLinearMap] :
    S ⊗[R] AlgHom.pullback f g ≃ₐ[S] B₂ :=
  AlgEquiv.ofBijective
    (Algebra.TensorProduct.lift (Algebra.ofId S B₂) (AlgHom.pullbackSnd f g)
      (fun s b ↦ Algebra.commutes s (AlgHom.pullbackSnd f g b)))
    (by
      let φ := Algebra.TensorProduct.lift (Algebra.ofId S B₂) (AlgHom.pullbackSnd f g)
        (fun s b ↦ Algebra.commutes s (AlgHom.pullbackSnd f g b))
      have hφ_eq : φ.toLinearMap = (AlgHom.pullbackSnd f g).toLinearMap.liftBaseChange S := by
        apply TensorProduct.AlgebraTensorModule.ext; intro s b
        exact (Algebra.TensorProduct.lift_tmul (Algebra.ofId S B₂) (AlgHom.pullbackSnd f g)
          (fun s b ↦ Algebra.commutes s (AlgHom.pullbackSnd f g b)) s b).trans
          (Algebra.smul_def s b.1.2).symm
      change Bijective φ.toLinearMap; rw [hφ_eq]
      exact (isBaseChange_pullbackSnd_of_principal_formalGlueing hr f g hg_S
        hf).liftBaseChange_bijective)

/-- Definitional unfolding of `AlgHom.principalFormalGlueingPullbackSndAlgEquiv`. -/
theorem principalFormalGlueingPullbackSndAlgEquiv_def
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (f : B₁ →ₐ[R] C) (g : B₂ →ₐ[R] C) (hg_S : ∀ (s : S) (b : B₂), g (s • b) = s • g b)
    (hf : IsBaseChange S f.toLinearMap) [IsLocalizedModule (.powers r) g.toLinearMap] :
    (principalFormalGlueingPullbackSndAlgEquiv hr f g hg_S hf).toAlgHom =
      Algebra.TensorProduct.lift (Algebra.ofId S B₂) (AlgHom.pullbackSnd f g)
        (fun s b ↦ Algebra.commutes s (AlgHom.pullbackSnd f g b)) :=
  AlgHom.ext fun x ↦ by
    rw [AlgEquiv.coe_toAlgHom, principalFormalGlueingPullbackSndAlgEquiv,
      AlgEquiv.ofBijective_apply]

/-- Evaluation of `principalFormalGlueingPullbackSndAlgEquiv` on a pure tensor `s ⊗ₜ b`. -/
@[simp, grind =]
theorem principalFormalGlueingPullbackSndAlgEquiv_tmul
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (f : B₁ →ₐ[R] C) (g : B₂ →ₐ[R] C) (hg_S : ∀ (s : S) (b : B₂), g (s • b) = s • g b)
    (hf : IsBaseChange S f.toLinearMap) [IsLocalizedModule (.powers r) g.toLinearMap]
    (s : S) (b : AlgHom.pullback f g) :
    principalFormalGlueingPullbackSndAlgEquiv hr f g hg_S hf (s ⊗ₜ[R] b) = s • b.1.2 := by
  have h := AlgHom.congr_fun
    (principalFormalGlueingPullbackSndAlgEquiv_def hr f g hg_S hf) (s ⊗ₜ[R] b)
  exact h.trans ((Algebra.TensorProduct.lift_tmul (Algebra.ofId S B₂) (AlgHom.pullbackSnd f g)
    (fun s b ↦ Algebra.commutes s (AlgHom.pullbackSnd f g b)) s b).trans
    (Algebra.smul_def s b.1.2).symm)

/-- Inverse of `principalFormalGlueingPullbackSndAlgEquiv` on the second coordinate `b.1.2`. -/
@[simp, grind =]
theorem principalFormalGlueingPullbackSndAlgEquiv_symm_coe_snd
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (f : B₁ →ₐ[R] C) (g : B₂ →ₐ[R] C) (hg_S : ∀ (s : S) (b : B₂), g (s • b) = s • g b)
    (hf : IsBaseChange S f.toLinearMap) [IsLocalizedModule (.powers r) g.toLinearMap]
    (b : AlgHom.pullback f g) :
    (principalFormalGlueingPullbackSndAlgEquiv hr f g hg_S hf).symm b.1.2 = (1 : S) ⊗ₜ[R] b :=
  (principalFormalGlueingPullbackSndAlgEquiv hr f g hg_S hf).symm_apply_eq.mpr
    ((one_smul S b.1.2).symm.trans
      (principalFormalGlueingPullbackSndAlgEquiv_tmul hr f g hg_S hf 1 b).symm)
end AlgebraPullbackEquiv
end BaseChange
end PrincipalAlgebraPullback

end AlgHom

/-! ### Section 4: Non-vacuity witness for principal formal-glueing lifting -/

namespace FormalGlueing

section PrincipalWitness

-- Non-vacuity and non-tautology witness for
-- `PaperLib.TensorProduct.existsUnique_principal_formalGlueing_lift` over `R = ℤ`,
-- `S = Localization.AtPrime (Ideal.span {(2 : ℤ)})`, and `r = 2`: both target pieces are
-- `[Nontrivial]`, compatible pairs lift uniquely, whereas `(1 ⊗ 1, 1 / 2)` admits no global lift.
example :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
    let S := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let _ : Algebra ℤ S := Algebra.ofModule
      (fun r s t ↦ by simp [zsmul_eq_mul, mul_assoc])
      (fun r s t ↦ by simp [zsmul_eq_mul, mul_left_comm])
    Nontrivial S ∧ Nontrivial (LocalizedModule (.powers (2 : ℤ)) ℤ) ∧
      (∃! n : ℤ, (1 : S) ⊗ₜ[ℤ] n = (1 : S) ⊗ₜ[ℤ] (3 : ℤ) ∧
        LocalizedModule.mkLinearMap (.powers (2 : ℤ)) ℤ n =
          LocalizedModule.mkLinearMap (.powers (2 : ℤ)) ℤ (3 : ℤ)) ∧
      (¬ ∃ n : ℤ, (1 : S) ⊗ₜ[ℤ] n = (1 : S) ⊗ₜ[ℤ] (1 : ℤ) ∧
        LocalizedModule.mkLinearMap (.powers (2 : ℤ)) ℤ n =
          LocalizedModule.mk (1 : ℤ) ⟨2, Submonoid.mem_powers 2⟩) := by
  let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  let P2 := Ideal.span {(2 : ℤ)}
  let S := Localization.AtPrime P2
  let algLoc : Algebra ℤ S := inferInstance
  have hflat_loc : @Module.Flat ℤ S _ _ algLoc.toModule := IsLocalization.flat S P2.primeCompl
  have hbij_loc : Bijective (Ideal.quotientMap (P2.map (@algebraMap ℤ S _ _ algLoc))
      (@algebraMap ℤ S _ _ algLoc) Ideal.le_comap_map) := by
    let _ : P2.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
    exact Ideal.quotientMap_atPrime_bijective_of_isMaximal P2
  let algZ : Algebra ℤ S := Algebra.ofModule
    (fun r s t ↦ by simp [zsmul_eq_mul, mul_assoc])
    (fun r s t ↦ by simp [zsmul_eq_mul, mul_left_comm])
  have halg_eq : algZ = algLoc := Subsingleton.elim algZ algLoc
  let _ : Algebra ℤ S := algZ
  have : Module.Flat ℤ S := by rwa [Subsingleton.elim (AddCommGroup.toIntModule S) algLoc.toModule]
  have hbij : Bijective (Ideal.quotientMap (P2.map (algebraMap ℤ S))
      (algebraMap ℤ S) Ideal.le_comap_map) := by
    have hmap : (@algebraMap ℤ S _ _ algZ) = (@algebraMap ℤ S _ _ algLoc) := by rw [halg_eq]
    have key : ∀ (g : ℤ →+* S), g = (@algebraMap ℤ S _ _ algLoc) →
        Bijective (Ideal.quotientMap (P2.map g) g Ideal.le_comap_map) := by
      rintro g rfl; exact hbij_loc
    exact key _ hmap
  let z_half : LocalizedModule (.powers (2 : ℤ)) ℤ :=
    LocalizedModule.mk (1 : ℤ) ⟨2, Submonoid.mem_powers 2⟩
  have hz_ne : z_half ≠ 0 := fun hz0 ↦ by
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp (hz0.trans (LocalizedModule.zero_mk 1).symm)
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff (u : ℤ) 2).mp u.2
    have hu' : (u : ℤ) * 1 = 0 := by simpa [Submonoid.smul_def] using hu
    exact pow_ne_zero k (by norm_num) (hk.trans (mul_one (u : ℤ) ▸ hu'))
  refine ⟨inferInstance, ⟨⟨z_half, 0, hz_ne⟩⟩,
    TensorProduct.existsUnique_principal_formalGlueing_lift hbij
      ((1 : S) ⊗ₜ[ℤ] (3 : ℤ)) (LocalizedModule.mkLinearMap (.powers (2 : ℤ)) ℤ (3 : ℤ))
      (by simp), ?_⟩
  rintro ⟨n, _, hnz⟩
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hnz
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff (u : ℤ) 2).mp u.2
  have hu' : (u : ℤ) * (2 * n) = (u : ℤ) * 1 := by
    simpa [Submonoid.smul_def, zsmul_eq_mul, mul_assoc] using hu
  have h2n : 2 * n = 1 := mul_left_cancel₀ (hk ▸ pow_ne_zero k (by norm_num)) hu'
  omega

end PrincipalWitness

end FormalGlueing

end PaperLib

