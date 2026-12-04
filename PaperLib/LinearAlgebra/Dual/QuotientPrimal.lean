/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Quotient Primal Spaces and Dual Coannihilators

This module studies the quotient primal module `(T^* / K)^*` associated to a submodule `K ≤ T^*`
of the dual module `T^*` of a module `T`, together with its canonical evaluation restriction
`p_K : T → K^*` (`PaperLib.Submodule.quotientPrimalProjection`) factored through
`Submodule.dualRestrict` over any commutative semiring `K₀`, dual retractions `r_{K,s} : T →
(T^* / K)^*` (`PaperLib.Submodule.quotientPrimalRetraction`), dual kernel projections `ρ_{K,s} :
T^* → K` (`PaperLib.Submodule.dualKerProjectionOfSection`), and quotient double-annihilator
evaluation maps `e_W : T → T^{**} / W^{\perp\perp}`
(`PaperLib.Submodule.quotientDualAnnihilatorEval`) over any commutative ring `K₀`. When `T` is
reflexive (`Module.IsReflexive`), we construct the injective quotient primal inclusion
`j_K : (T^* / K)^* ↪ T`, establish the bundled linear equivalence
`PaperLib.Submodule.quotientPrimalEquivDualCoannihilator` onto `Submodule.dualCoannihilator`
and middle exactness of `(T^* / K)^* → T → K^*`, and assemble the primal section `σ_{K,s} : K^* → T`
and biproduct linear equivalence `PaperLib.Submodule.quotientPrimalProdEquivOfSection` induced by
any linear section of `Submodule.mkQ`. Over a field, we identify the kernel of `e_W` with `W`,
prove surjectivity of `p_K` for finite-dimensional `K ≤ T^*` without ambient finiteness on `T`,
and establish `Module.finrank` identities when `T` is finite-dimensional. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Submodule.quotientPrimalProjection`: canonical `K₀`-linear evaluation restriction
  `p_K : T →ₗ[K₀] Module.Dual K₀ K` over a commutative semiring `K₀`.
- `PaperLib.Submodule.quotientPrimalRetraction`,
  `PaperLib.Submodule.dualKerProjectionOfSection`: dual retractions `r_{K,s} : T → (T^* / K)^*`
  and complementary dual kernel projections `ρ_{K,s} : T^* → K` induced by a `K₀`-linear section
  `s : T^* / K → T^*` of `Submodule.mkQ` over a commutative ring `K₀`.
- `PaperLib.Submodule.quotientDualAnnihilatorEval`: canonical `K₀`-linear evaluation map
  `e_W : T → T^{**} / W^{\perp\perp}` modulo the double `Submodule.dualAnnihilator` of `W ≤ T`.
- `PaperLib.Submodule.quotientPrimalInclusion`,
  `PaperLib.Submodule.quotientPrimalEquivDualCoannihilator`: injective inclusion
  `j_K : (T^* / K)^* ↪ T` for a reflexive module `T` and linear equivalence onto
  `K.dualCoannihilator`.
- `PaperLib.Submodule.quotientPrimalSection`,
  `PaperLib.Submodule.quotientPrimalProdEquivOfSection`: dual splitting section `σ_{K,s} : K^* → T`
  and bundled biproduct equivalence `T ≃ₗ[K₀] (T^* / K)^* × K^*` from a linear section of
  `Submodule.mkQ`.

## Main results

- `PaperLib.Submodule.ker_quotientPrimalProjection_eq_dualCoannihilator`,
  `PaperLib.Submodule.ker_quotientDualAnnihilatorEval`: kernel characterizations of `p_K` and `e_W`
  via `Submodule.dualCoannihilator`.
- `PaperLib.Submodule.map_evalEquiv_dualCoannihilator`,
  `PaperLib.Submodule.range_quotientPrimalInclusion_eq_dualCoannihilator`,
  `PaperLib.Submodule.exact_quotientPrimalInclusion_quotientPrimalProjection`: reflexivity
  coannihilator transport and middle exactness of `(T^* / K)^* → T → K^*`.
- `PaperLib.Submodule.surjective_quotientPrimalProjection_of_section`,
  `PaperLib.Submodule.quotientPrimalInclusion_comp_retraction_add_section_comp_projection`: split
  surjectivity of `p_K` and idempotent splitting decomposition of `LinearMap.id` on `T`.
- `PaperLib.Submodule.ker_quotientDualAnnihilatorEval_eq_self`,
  `PaperLib.Submodule.surjective_quotientPrimalProjection`,
  `PaperLib.Submodule.finrank_dual_quotient_add`, `PaperLib.Submodule.finrank_dual_quotient`:
  field-level evaluation kernel, surjectivity of `p_K` for finite-dimensional `K ≤ T^*`, and
  `Module.finrank` identities.

## References

- [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  Ch. II, §§2, 7, ISBN 3-540-64243-9, Zbl 0904.00001.
- [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. III, §6, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
- [S. Axler, *Linear algebra done right*][axler2024] (2024), 4th ed., Undergraduate Texts in
  Mathematics, Springer, Ch. 3, §3F, ISBN 978-3-031-41025-3.

## Tags

dual space, quotient dual, coannihilator, annihilator, reflexive module, split exact sequence
-/

public section

open Submodule

namespace PaperLib.Submodule

section QuotientPrimalSemiring

variable {K₀ T : Type*} [CommSemiring K₀] [AddCommMonoid T] [Module K₀ T]

/-- Over a commutative semiring `K₀`, the canonical `K₀`-linear map `p_K : T → K^*` restricting
the evaluation form `Module.Dual.eval` of `t ∈ T` to a submodule `K ≤ T^*` via
`Submodule.dualRestrict`. -/
@[expose] def quotientPrimalProjection (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    T →ₗ[K₀] _root_.Module.Dual K₀ K :=
  K.dualRestrict ∘ₗ _root_.Module.Dual.eval K₀ T

/-- Evaluating `PaperLib.Submodule.quotientPrimalProjection` at `t ∈ T` and `κ ∈ K` gives
`κ.1 t`. -/
@[simp, grind =]
theorem quotientPrimalProjection_apply (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (t : T) (κ : K) :
    quotientPrimalProjection K t κ = κ.1 t :=
  rfl

/-- Over a commutative semiring `K₀`, the kernel of `PaperLib.Submodule.quotientPrimalProjection`
(`p_K : T → K^*`) is the dual coannihilator `Submodule.dualCoannihilator` of `K` in `T`. -/
@[simp, grind =]
theorem ker_quotientPrimalProjection_eq_dualCoannihilator
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    LinearMap.ker (quotientPrimalProjection K) = K.dualCoannihilator := by
  rw [quotientPrimalProjection, LinearMap.ker_comp, K.dualRestrict_ker_eq_dualAnnihilator]
  rfl

end QuotientPrimalSemiring

section QuotientPrimalEvaluation

variable {K₀ T : Type*} [CommRing K₀] [AddCommGroup T] [Module K₀ T]

/-- Given a `K₀`-linear map `s : T^* / K → T^*` over a commutative ring `K₀`,
`PaperLib.Submodule.quotientPrimalRetraction` is the induced `K₀`-linear map
`r_{K,s} : T → (T^* / K)^*` defined via `Module.Dual.eval`. -/
@[expose] def quotientPrimalRetraction (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T) :
    T →ₗ[K₀] _root_.Module.Dual K₀ (_root_.Module.Dual K₀ T ⧸ K) :=
  s.dualMap ∘ₗ _root_.Module.Dual.eval K₀ T

/-- Evaluating `PaperLib.Submodule.quotientPrimalRetraction` at `t ∈ T` and `q ∈ T^* / K` gives
`s q t`. -/
@[simp, grind =]
theorem quotientPrimalRetraction_apply (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T) (t : T)
    (q : _root_.Module.Dual K₀ T ⧸ K) :
    quotientPrimalRetraction K s t q = s q t :=
  rfl

/-- Given a `K₀`-linear section `s : T^* / K → T^*` of `π_K : T^* ↠ T^* / K`
(`Submodule.mkQ`) over a commutative ring `K₀`, `PaperLib.Submodule.dualKerProjectionOfSection`
is the complementary `K₀`-linear retraction `ρ_{K,s} : T^* → K` sending `τ` to
`τ - s (π_K τ)`. -/
def dualKerProjectionOfSection (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) :
    _root_.Module.Dual K₀ T →ₗ[K₀] K :=
  (LinearMap.id - s.comp K.mkQ).codRestrict K fun τ ↦ by
    have h : τ - s (K.mkQ τ) ∈ LinearMap.ker K.mkQ := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply K.mkQ s, hs, LinearMap.id_apply,
        sub_self]
    rwa [_root_.Submodule.ker_mkQ] at h

/-- Coercing `PaperLib.Submodule.dualKerProjectionOfSection` at `τ ∈ T^*` to `T^*` gives
`τ - s (π_K τ)`, where `π_K : T^* ↠ T^* / K` is `Submodule.mkQ`. -/
@[simp, grind =]
theorem coe_dualKerProjectionOfSection_apply
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) (τ : _root_.Module.Dual K₀ T) :
    (dualKerProjectionOfSection K s hs τ : _root_.Module.Dual K₀ T) = τ - s (K.mkQ τ) := by
  rfl

/-- `PaperLib.Submodule.dualKerProjectionOfSection` acts as the identity on elements of `K`. -/
@[simp]
theorem dualKerProjectionOfSection_apply_coe
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) (κ : K) :
    dualKerProjectionOfSection K s hs (κ : _root_.Module.Dual K₀ T) = κ := by
  apply Subtype.ext
  rw [coe_dualKerProjectionOfSection_apply, _root_.Submodule.mkQ_apply,
    (_root_.Submodule.Quotient.mk_eq_zero K).mpr κ.2, map_zero, sub_zero]

/-- `PaperLib.Submodule.dualKerProjectionOfSection` vanishes on the image of the section `s`. -/
@[simp]
theorem dualKerProjectionOfSection_apply_section
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) (q : _root_.Module.Dual K₀ T ⧸ K) :
    dualKerProjectionOfSection K s hs (s q) = 0 := by
  have hq : K.mkQ (s q) = q := DFunLike.congr_fun hs q
  apply Subtype.ext
  rw [coe_dualKerProjectionOfSection_apply, hq, sub_self, _root_.Submodule.coe_zero]

/-- For a submodule `W ≤ T` over a commutative ring `K₀`,
`PaperLib.Submodule.quotientDualAnnihilatorEval` is the canonical `K₀`-linear map
`e_W : T → T^{**} / W^{\perp\perp}` obtained by composing `Module.Dual.eval` with `Submodule.mkQ`
modulo the double `Submodule.dualAnnihilator` of `W`. -/
@[expose] def quotientDualAnnihilatorEval (W : _root_.Submodule K₀ T) :
    T →ₗ[K₀]
      _root_.Module.Dual K₀ (_root_.Module.Dual K₀ T) ⧸ W.dualAnnihilator.dualAnnihilator :=
  W.dualAnnihilator.dualAnnihilator.mkQ ∘ₗ _root_.Module.Dual.eval K₀ T

/-- Applying `PaperLib.Submodule.quotientDualAnnihilatorEval` to `t ∈ T` gives the quotient class
via `Submodule.Quotient.mk` of its evaluation form `Module.Dual.eval` modulo
`W^{\perp\perp}`. -/
@[simp, grind =]
theorem quotientDualAnnihilatorEval_apply (W : _root_.Submodule K₀ T) (t : T) :
    quotientDualAnnihilatorEval W t =
      _root_.Submodule.Quotient.mk (_root_.Module.Dual.eval K₀ T t) :=
  rfl

/-- Over a commutative ring `K₀`, the kernel of `PaperLib.Submodule.quotientDualAnnihilatorEval` on
`W` is the `Submodule.dualCoannihilator` of the `Submodule.dualAnnihilator` of `W`. -/
@[simp, grind =]
theorem ker_quotientDualAnnihilatorEval (W : _root_.Submodule K₀ T) :
    LinearMap.ker (quotientDualAnnihilatorEval W) = W.dualAnnihilator.dualCoannihilator := by
  rw [quotientDualAnnihilatorEval, LinearMap.ker_comp, _root_.Submodule.ker_mkQ,
    _root_.Submodule.comap_dualAnnihilator]

end QuotientPrimalEvaluation

section QuotientPrimalReflexive

variable {K₀ T : Type*} [CommRing K₀] [AddCommGroup T] [Module K₀ T]
  [_root_.Module.IsReflexive K₀ T]

/-- For a reflexive `K₀`-module `T` (`Module.IsReflexive`),
`PaperLib.Submodule.quotientPrimalInclusion` is the canonical injective `K₀`-linear map
`j_K : (T^* / K)^* ↪ T` dual to the quotient projection `π_K : T^* ↠ T^* / K`
(`Submodule.mkQ`). -/
@[expose] noncomputable def quotientPrimalInclusion
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    _root_.Module.Dual K₀ (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] T :=
  (_root_.Module.evalEquiv K₀ T).symm.toLinearMap ∘ₗ K.mkQ.dualMap

/-- Evaluating `τ ∈ T^*` at `PaperLib.Submodule.quotientPrimalInclusion` of `ψ ∈ (T^* / K)^*`
gives `ψ (π_K τ)`, where `π_K : T^* ↠ T^* / K` is `Submodule.mkQ`. -/
@[simp, grind =]
theorem apply_quotientPrimalInclusion (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (ψ : _root_.Module.Dual K₀ (_root_.Module.Dual K₀ T ⧸ K)) (τ : _root_.Module.Dual K₀ T) :
    τ (quotientPrimalInclusion K ψ) = ψ (K.mkQ τ) :=
  _root_.Module.apply_evalEquiv_symm_apply K₀ T τ (K.mkQ.dualMap ψ)

/-- For a reflexive `K₀`-module `T`, the dual transpose `LinearMap.dualMap` of
`PaperLib.Submodule.quotientPrimalInclusion` equals `Module.Dual.eval` on `T^* / K` composed with
`Submodule.mkQ`. -/
theorem dualMap_quotientPrimalInclusion (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    (quotientPrimalInclusion K).dualMap =
      _root_.Module.Dual.eval K₀ (_root_.Module.Dual K₀ T ⧸ K) ∘ₗ K.mkQ := by
  ext τ ψ
  exact apply_quotientPrimalInclusion K ψ τ

/-- For a reflexive `K₀`-module `T`, the canonical `K₀`-linear map
`PaperLib.Submodule.quotientPrimalInclusion` from `(T^* / K)^*` to `T` is injective. -/
theorem injective_quotientPrimalInclusion (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    Function.Injective (quotientPrimalInclusion K) := by
  intro ψ₁ ψ₂ h
  apply LinearMap.ext
  intro q
  obtain ⟨τ, rfl⟩ := K.mkQ_surjective q
  have hτ := congr_arg (fun t : T ↦ τ t) h
  simpa only [apply_quotientPrimalInclusion] using hτ

/-- For a reflexive `K₀`-module `T`, the composition of
`PaperLib.Submodule.quotientPrimalProjection` with `PaperLib.Submodule.quotientPrimalInclusion` is
zero. -/
@[simp]
theorem quotientPrimalProjection_comp_inclusion
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    quotientPrimalProjection K ∘ₗ quotientPrimalInclusion K = 0 := by
  ext _ ⟨_, hκ⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, quotientPrimalProjection_apply,
    apply_quotientPrimalInclusion, _root_.Submodule.mkQ_apply,
    (_root_.Submodule.Quotient.mk_eq_zero K).mpr hκ, map_zero]

/-- For a reflexive `K₀`-module `T`, applying `PaperLib.Submodule.quotientPrimalProjection` to the
image of `ψ ∈ (T^* / K)^*` under `PaperLib.Submodule.quotientPrimalInclusion` yields zero. -/
@[simp]
theorem quotientPrimalProjection_inclusion_apply
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (ψ : _root_.Module.Dual K₀ (_root_.Module.Dual K₀ T ⧸ K)) :
    quotientPrimalProjection K (quotientPrimalInclusion K ψ) = 0 :=
  DFunLike.congr_fun (quotientPrimalProjection_comp_inclusion K) ψ

/-- For a reflexive `K₀`-module `T`, `Module.evalEquiv` maps `Submodule.dualCoannihilator` of
`K ≤ T^*` onto `Submodule.dualAnnihilator` of `K` in `T^{**}`. -/
theorem map_evalEquiv_dualCoannihilator (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    K.dualCoannihilator.map (_root_.Module.evalEquiv K₀ T).toLinearMap = K.dualAnnihilator := by
  ext φ
  constructor
  · rintro ⟨_, ht, rfl⟩
    exact ht
  · intro hφ
    refine ⟨(_root_.Module.evalEquiv K₀ T).symm φ, ?_,
      (_root_.Module.evalEquiv K₀ T).apply_symm_apply φ⟩
    rw [SetLike.mem_coe, _root_.Submodule.mem_dualCoannihilator]
    intro κ hκ
    have h1 := _root_.Module.apply_evalEquiv_symm_apply K₀ T κ φ
    exact h1.trans ((_root_.Submodule.mem_dualAnnihilator φ).mp hφ κ hκ)

/-- Canonical `K₀`-linear equivalence `ι_K^{\mathrm{coann}} : (T^* / K)^* ≃ K^{\mathrm{coann}}`
identifying `(T^* / K)^*` with `Submodule.dualCoannihilator` of `K ≤ T^*` for a reflexive
`K₀`-module `T`, factored as `Submodule.dualQuotEquivDualAnnihilator` composed with the submodule
restriction of the inverse of `Module.evalEquiv`. -/
noncomputable def quotientPrimalEquivDualCoannihilator
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    _root_.Module.Dual K₀ (_root_.Module.Dual K₀ T ⧸ K) ≃ₗ[K₀] K.dualCoannihilator :=
  K.dualQuotEquivDualAnnihilator ≪≫ₗ
    ((_root_.Module.evalEquiv K₀ T).ofSubmodules K.dualCoannihilator K.dualAnnihilator
      (map_evalEquiv_dualCoannihilator K)).symm

/-- Coercing the image of `ψ ∈ (T^* / K)^*` under
`PaperLib.Submodule.quotientPrimalEquivDualCoannihilator` to `T` equals
`PaperLib.Submodule.quotientPrimalInclusion` applied to `ψ`. -/
@[simp, grind =]
theorem coe_quotientPrimalEquivDualCoannihilator_apply
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (ψ : _root_.Module.Dual K₀ (_root_.Module.Dual K₀ T ⧸ K)) :
    (quotientPrimalEquivDualCoannihilator K ψ : T) = quotientPrimalInclusion K ψ := by
  rfl

/-- Evaluating the inverse of `PaperLib.Submodule.quotientPrimalEquivDualCoannihilator` at
`t ∈ K^{\mathrm{coann}}` on the quotient class `Quotient.mk τ` in `T^* / K` yields `τ t.1`. -/
@[simp, grind =]
theorem quotientPrimalEquivDualCoannihilator_symm_apply_mk
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) (t : K.dualCoannihilator)
    (τ : _root_.Module.Dual K₀ T) :
    (quotientPrimalEquivDualCoannihilator K).symm t (_root_.Submodule.Quotient.mk τ) = τ t.1 := by
  rfl

/-- Applying `PaperLib.Submodule.quotientPrimalInclusion` to the inverse of
`PaperLib.Submodule.quotientPrimalEquivDualCoannihilator` at `t ∈ K^{\mathrm{coann}}` recovers
`t.1`. -/
@[simp]
theorem quotientPrimalInclusion_quotientPrimalEquivDualCoannihilator_symm
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) (t : K.dualCoannihilator) :
    quotientPrimalInclusion K ((quotientPrimalEquivDualCoannihilator K).symm t) = t.1 := by
  rw [← coe_quotientPrimalEquivDualCoannihilator_apply, LinearEquiv.apply_symm_apply]

/-- For a reflexive `K₀`-module `T`, the range of `PaperLib.Submodule.quotientPrimalInclusion`
equals `Submodule.dualCoannihilator` of `K` in `T`. -/
@[simp]
theorem range_quotientPrimalInclusion_eq_dualCoannihilator
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    LinearMap.range (quotientPrimalInclusion K) = K.dualCoannihilator := by
  apply le_antisymm
  · rw [← ker_quotientPrimalProjection_eq_dualCoannihilator, LinearMap.range_le_ker_iff]
    exact quotientPrimalProjection_comp_inclusion K
  · intro t ht
    exact ⟨(quotientPrimalEquivDualCoannihilator K).symm ⟨t, ht⟩,
      quotientPrimalInclusion_quotientPrimalEquivDualCoannihilator_symm K ⟨t, ht⟩⟩

/-- For a reflexive `K₀`-module `T`, the range of `PaperLib.Submodule.quotientPrimalInclusion`
equals the kernel of `PaperLib.Submodule.quotientPrimalProjection`. -/
theorem range_quotientPrimalInclusion_eq_ker_quotientPrimalProjection
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    LinearMap.range (quotientPrimalInclusion K) = LinearMap.ker (quotientPrimalProjection K) := by
  rw [range_quotientPrimalInclusion_eq_dualCoannihilator,
    ker_quotientPrimalProjection_eq_dualCoannihilator]

/-- For a reflexive `K₀`-module `T`, the pair of `PaperLib.Submodule.quotientPrimalInclusion` and
`PaperLib.Submodule.quotientPrimalProjection` satisfies `Function.Exact` at `T`. -/
theorem exact_quotientPrimalInclusion_quotientPrimalProjection
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    Function.Exact (quotientPrimalInclusion K) (quotientPrimalProjection K) :=
  LinearMap.exact_iff.mpr
    (range_quotientPrimalInclusion_eq_ker_quotientPrimalProjection K).symm

end QuotientPrimalReflexive

section QuotientPrimalSplitting

variable {K₀ T : Type*} [CommRing K₀] [AddCommGroup T] [Module K₀ T]
  [_root_.Module.IsReflexive K₀ T]

/-- For a reflexive `K₀`-module `T`, if `π_K ∘ s = id` for `π_K : T^* ↠ T^* / K`
(`Submodule.mkQ`), then `PaperLib.Submodule.quotientPrimalRetraction` is a left inverse to
`PaperLib.Submodule.quotientPrimalInclusion`. -/
@[simp]
theorem quotientPrimalRetraction_comp_inclusion
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) :
    quotientPrimalRetraction K s ∘ₗ quotientPrimalInclusion K = LinearMap.id := by
  apply LinearMap.ext
  intro _
  apply LinearMap.ext
  intro q
  have hq : K.mkQ (s q) = q := DFunLike.congr_fun hs q
  simp only [LinearMap.comp_apply, quotientPrimalRetraction_apply, apply_quotientPrimalInclusion,
    LinearMap.id_apply]
  rw [hq]

/-- Given a `K₀`-linear section `s : T^* / K → T^*` of `π_K : T^* ↠ T^* / K`
(`Submodule.mkQ`) over a reflexive `K₀`-module `T`, `PaperLib.Submodule.quotientPrimalSection` is
the dual `K₀`-linear section `σ_{K,s} : K^* → T` of
`PaperLib.Submodule.quotientPrimalProjection`. -/
noncomputable def quotientPrimalSection (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) :
    _root_.Module.Dual K₀ K →ₗ[K₀] T :=
  (_root_.Module.evalEquiv K₀ T).symm.toLinearMap ∘ₗ (dualKerProjectionOfSection K s hs).dualMap

/-- Evaluating `τ ∈ T^*` on the image of `f ∈ K^*` under
`PaperLib.Submodule.quotientPrimalSection` gives `f (ρ_{K,s} τ)`, where `ρ_{K,s}` is
`PaperLib.Submodule.dualKerProjectionOfSection`. -/
@[simp, grind =]
theorem apply_quotientPrimalSection (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) (f : _root_.Module.Dual K₀ K)
    (τ : _root_.Module.Dual K₀ T) :
    τ (quotientPrimalSection K s hs f) = f (dualKerProjectionOfSection K s hs τ) :=
  _root_.Module.apply_evalEquiv_symm_apply K₀ T τ
    ((dualKerProjectionOfSection K s hs).dualMap f)

/-- For a reflexive `K₀`-module `T`, `PaperLib.Submodule.quotientPrimalSection` is a right inverse
to `PaperLib.Submodule.quotientPrimalProjection`. -/
@[simp]
theorem quotientPrimalProjection_comp_section
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) :
    quotientPrimalProjection K ∘ₗ quotientPrimalSection K s hs = LinearMap.id := by
  ext _ _
  simp only [LinearMap.comp_apply, LinearMap.id_apply, quotientPrimalProjection_apply,
    apply_quotientPrimalSection, dualKerProjectionOfSection_apply_coe]

/-- For a reflexive `K₀`-module `T`, whenever `Submodule.mkQ` on `K ≤ T^*` admits a `K₀`-linear
section `s`, `PaperLib.Submodule.quotientPrimalProjection` is surjective. -/
theorem surjective_quotientPrimalProjection_of_section
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) :
    Function.Surjective (quotientPrimalProjection K) :=
  Function.RightInverse.surjective
    (DFunLike.congr_fun (quotientPrimalProjection_comp_section K s hs))

/-- For a reflexive `K₀`-module `T`, the composition of
`PaperLib.Submodule.quotientPrimalRetraction` with `PaperLib.Submodule.quotientPrimalSection` is
zero. -/
@[simp]
theorem quotientPrimalRetraction_comp_section
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) :
    quotientPrimalRetraction K s ∘ₗ quotientPrimalSection K s hs = 0 := by
  ext _ _
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, quotientPrimalRetraction_apply,
    apply_quotientPrimalSection, dualKerProjectionOfSection_apply_section, map_zero]

/-- For a reflexive `K₀`-module `T`, `LinearMap.id` on `T` decomposes as the sum of
`PaperLib.Submodule.quotientPrimalInclusion` composed with
`PaperLib.Submodule.quotientPrimalRetraction` and `PaperLib.Submodule.quotientPrimalSection`
composed with `PaperLib.Submodule.quotientPrimalProjection`. -/
@[simp]
theorem quotientPrimalInclusion_comp_retraction_add_section_comp_projection
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) :
    quotientPrimalInclusion K ∘ₗ quotientPrimalRetraction K s +
        quotientPrimalSection K s hs ∘ₗ quotientPrimalProjection K =
      LinearMap.id := by
  ext _
  apply (_root_.Module.evalEquiv K₀ T).injective
  ext _
  simp only [_root_.Module.evalEquiv_apply, _root_.Module.Dual.eval_apply, LinearMap.add_apply,
    LinearMap.comp_apply, map_add, apply_quotientPrimalInclusion, quotientPrimalRetraction_apply,
    apply_quotientPrimalSection, quotientPrimalProjection_apply,
    coe_dualKerProjectionOfSection_apply, LinearMap.sub_apply, LinearMap.id_apply, add_sub_cancel]

/-- Bundled biproduct `K₀`-linear equivalence `Ξ_{K,s} : T ≃ (T^* / K)^* × K^*` for a reflexive
`K₀`-module `T`, induced by a `K₀`-linear section `s : T^* / K → T^*` of `Submodule.mkQ`. -/
noncomputable def quotientPrimalProdEquivOfSection
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) :
    T ≃ₗ[K₀]
      _root_.Module.Dual K₀ (_root_.Module.Dual K₀ T ⧸ K) × _root_.Module.Dual K₀ K :=
  LinearEquiv.ofLinearMap
    ((quotientPrimalRetraction K s).prod (quotientPrimalProjection K))
    ((quotientPrimalInclusion K).coprod (quotientPrimalSection K s hs))
    (by
      rw [LinearMap.prod_comp, LinearMap.comp_coprod, LinearMap.comp_coprod,
        quotientPrimalRetraction_comp_inclusion K s hs,
        quotientPrimalRetraction_comp_section K s hs,
        quotientPrimalProjection_comp_inclusion K,
        quotientPrimalProjection_comp_section K s hs]
      ext <;> simp)
    (by
      rw [LinearMap.coprod_comp_prod,
        quotientPrimalInclusion_comp_retraction_add_section_comp_projection K s hs])

/-- Applying `PaperLib.Submodule.quotientPrimalProdEquivOfSection` to `t ∈ T` yields the pair of
its images under `PaperLib.Submodule.quotientPrimalRetraction` and
`PaperLib.Submodule.quotientPrimalProjection`. -/
@[simp, grind =]
theorem quotientPrimalProdEquivOfSection_apply
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id) (t : T) :
    quotientPrimalProdEquivOfSection K s hs t =
      (quotientPrimalRetraction K s t, quotientPrimalProjection K t) := by
  rfl

/-- Applying the inverse of `PaperLib.Submodule.quotientPrimalProdEquivOfSection` to `x = (ψ, f)`
yields the sum of `PaperLib.Submodule.quotientPrimalInclusion` at `ψ` and
`PaperLib.Submodule.quotientPrimalSection` at `f`. -/
@[simp, grind =]
theorem quotientPrimalProdEquivOfSection_symm_apply
    (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    (s : (_root_.Module.Dual K₀ T ⧸ K) →ₗ[K₀] _root_.Module.Dual K₀ T)
    (hs : K.mkQ.comp s = LinearMap.id)
    (x : _root_.Module.Dual K₀ (_root_.Module.Dual K₀ T ⧸ K) × _root_.Module.Dual K₀ K) :
    (quotientPrimalProdEquivOfSection K s hs).symm x =
      quotientPrimalInclusion K x.1 + quotientPrimalSection K s hs x.2 := by
  rfl

end QuotientPrimalSplitting

section QuotientPrimalVectorSpace

variable {K₀ T : Type*} [Field K₀] [AddCommGroup T] [Module K₀ T]

/-- Over a field `K₀`, the kernel of `PaperLib.Submodule.quotientDualAnnihilatorEval` on any
subspace `W ≤ T` equals `W` (with no finiteness assumption on `T` or `W`). -/
@[grind =]
theorem ker_quotientDualAnnihilatorEval_eq_self (W : _root_.Submodule K₀ T) :
    LinearMap.ker (quotientDualAnnihilatorEval W) = W := by
  rw [ker_quotientDualAnnihilatorEval, Subspace.dualAnnihilator_dualCoannihilator_eq]

/-- Over a field `K₀`, `PaperLib.Submodule.quotientPrimalProjection` (`p_K : T → K^*`) is
surjective whenever the dual subspace `K ≤ T^*` satisfies `FiniteDimensional` (with no ambient
finiteness assumption on `T`). -/
theorem surjective_quotientPrimalProjection (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T))
    [FiniteDimensional K₀ K] :
    Function.Surjective (quotientPrimalProjection K) :=
  (Subspace.quotDualCoannihilatorToDual_bijective K).surjective.comp
    K.dualCoannihilator.mkQ_surjective

end QuotientPrimalVectorSpace

section QuotientPrimalFiniteDimensional

variable {K₀ T : Type*} [Field K₀] [AddCommGroup T] [Module K₀ T] [FiniteDimensional K₀ T]

/-- For a subspace `K ≤ T^*` of the dual of a finite-dimensional vector space `T`, `Module.finrank`
of `(T^* / K)^*` satisfies `finrank K₀ (Dual K₀ (Dual K₀ T ⧸ K)) + finrank K₀ K = finrank K₀ T`. -/
theorem finrank_dual_quotient_add (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    _root_.Module.finrank K₀ (_root_.Module.Dual K₀ (_root_.Module.Dual K₀ T ⧸ K)) +
        _root_.Module.finrank K₀ K =
      _root_.Module.finrank K₀ T := by
  rw [Subspace.dual_finrank_eq, _root_.Submodule.finrank_quotient_add_finrank,
    Subspace.dual_finrank_eq]

/-- For a subspace `K ≤ T^*` of the dual of a finite-dimensional vector space `T`, `Module.finrank`
of `(T^* / K)^*` equals `finrank K₀ T - finrank K₀ K`. -/
theorem finrank_dual_quotient (K : _root_.Submodule K₀ (_root_.Module.Dual K₀ T)) :
    _root_.Module.finrank K₀ (_root_.Module.Dual K₀ (_root_.Module.Dual K₀ T ⧸ K)) =
      _root_.Module.finrank K₀ T - _root_.Module.finrank K₀ K := by
  have h := finrank_dual_quotient_add K
  omega

end QuotientPrimalFiniteDimensional

/-! ### Private standard-basis evaluation examples on `ℚ × ℚ` -/

section Examples

private def ratPlaneFstSubmodule : _root_.Submodule ℚ (_root_.Module.Dual ℚ (ℚ × ℚ)) :=
  _root_.Submodule.span ℚ {LinearMap.fst ℚ ℚ ℚ}

private def ratPlaneFstMem : ratPlaneFstSubmodule :=
  ⟨LinearMap.fst ℚ ℚ ℚ, _root_.Submodule.subset_span (Set.mem_singleton _)⟩

private def ratPlaneSndQuotientClass :
    _root_.Module.Dual ℚ (ℚ × ℚ) ⧸ ratPlaneFstSubmodule :=
  ratPlaneFstSubmodule.mkQ (LinearMap.snd ℚ ℚ ℚ)

private def ratPlaneSndSection :
    (_root_.Module.Dual ℚ (ℚ × ℚ) ⧸ ratPlaneFstSubmodule) →ₗ[ℚ] _root_.Module.Dual ℚ (ℚ × ℚ) :=
  ratPlaneFstSubmodule.liftQ
    (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ).dualMap (by
      rw [ratPlaneFstSubmodule, _root_.Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      apply LinearMap.ext
      rintro ⟨_, _⟩
      rfl)

private lemma ratPlaneSndSection_mk (τ : _root_.Module.Dual ℚ (ℚ × ℚ)) :
    ratPlaneSndSection (_root_.Submodule.Quotient.mk τ) =
      τ (0, 1) • LinearMap.snd ℚ ℚ ℚ := by
  ext
  · simp [ratPlaneSndSection, Prod.mk_zero_zero]
  · simp [ratPlaneSndSection]

private theorem ratPlaneMkQ_comp_sndSection :
    ratPlaneFstSubmodule.mkQ.comp ratPlaneSndSection = LinearMap.id := by
  refine LinearMap.ext fun q ↦
    _root_.Submodule.Quotient.induction_on ratPlaneFstSubmodule q fun τ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, ratPlaneSndSection_mk, _root_.Submodule.mkQ_apply,
    _root_.Submodule.Quotient.eq, ratPlaneFstSubmodule, _root_.Submodule.mem_span_singleton]
  refine ⟨-τ (1, 0), by ext <;> simp⟩

-- Concrete standard-basis evaluations of `quotientPrimalProjection`, `quotientPrimalRetraction`,
-- and `Module.finrank` on `ℚ × ℚ` with `K = ℚ ∙ pr₁`.
example :
    quotientPrimalProjection ratPlaneFstSubmodule ((1 : ℚ), (0 : ℚ)) ratPlaneFstMem = 1 ∧
      quotientPrimalProjection ratPlaneFstSubmodule ((0 : ℚ), (1 : ℚ)) ratPlaneFstMem = 0 ∧
      quotientPrimalRetraction ratPlaneFstSubmodule ratPlaneSndSection
          ((1 : ℚ), (0 : ℚ)) ratPlaneSndQuotientClass = 0 ∧
      quotientPrimalRetraction ratPlaneFstSubmodule ratPlaneSndSection
          ((0 : ℚ), (1 : ℚ)) ratPlaneSndQuotientClass = 1 ∧
      _root_.Module.finrank ℚ
          (_root_.Module.Dual ℚ (_root_.Module.Dual ℚ (ℚ × ℚ) ⧸ ratPlaneFstSubmodule)) = 1 := by
  have hfst : (LinearMap.fst ℚ ℚ ℚ : _root_.Module.Dual ℚ (ℚ × ℚ)) ≠ 0 := by
    intro h
    exact one_ne_zero (DFunLike.congr_fun h (1, 0))
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [finrank_dual_quotient, _root_.Module.finrank_prod, _root_.Module.finrank_self,
    ratPlaneFstSubmodule, finrank_span_singleton hfst]

-- Concrete biproduct splitting check on `ℚ × ℚ`: `quotientPrimalProdEquivOfSection` is an
-- equivalence on `(1, 0)` and `(0, 1)`.
example :
    (quotientPrimalProdEquivOfSection ratPlaneFstSubmodule ratPlaneSndSection
        ratPlaneMkQ_comp_sndSection ((1 : ℚ), (0 : ℚ))).1 ratPlaneSndQuotientClass = 0 ∧
      (quotientPrimalProdEquivOfSection ratPlaneFstSubmodule ratPlaneSndSection
        ratPlaneMkQ_comp_sndSection ((1 : ℚ), (0 : ℚ))).2 ratPlaneFstMem = 1 :=
  ⟨rfl, rfl⟩

end Examples

end PaperLib.Submodule
