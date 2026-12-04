/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Star.Sesquilinear
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Transvection.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Basic

/-!
# Characteristic-Free $\varepsilon$-Hermitian Sign-Rescaling and Witt Extension

This module establishes characteristic-free unit rescaling and Witt extension for
$\varepsilon$-Hermitian sesquilinear forms $B : W \to_\star W \to_E E$ over an arbitrary field $E$
equipped with a non-identity involutive automorphism (`starRingEnd E ≠ RingHom.id E`, including
characteristic `2`).

## Main definitions

* `PaperLib.DoubledUnitary.unitaryTransvection`: unitary transvection along an isotropic vector.
* `PaperLib.DoubledUnitary.starRingOfInvolutive`: non-instance `StarRing` induced by an involutive
  commutative ring endomorphism.

## Main results

* `PaperLib.DoubledUnitary.exists_add_map_eq_one_of_involutive`,
  `PaperLib.DoubledUnitary.exists_ne_zero_add_map_eq_zero`,
  `PaperLib.DoubledUnitary.finrank_add_finrank_orthogonalBilin_sesq`,
  `PaperLib.Submodule.finrank_add_finrank_orthogonalBilin_star`: trace surjectivity and
  orthogonal-complement dimension formula $\dim_E W + \dim_E W^\perp = \dim_E V$.
* `PaperLib.DoubledUnitary.isRefl_of_epsilonHermitian`,
  `PaperLib.DoubledUnitary.apply_eq_star_mul_of_epsilonHermitian`,
  `PaperLib.DoubledUnitary.unitaryTransvection_isometry`,
  `PaperLib.DoubledUnitary.det_unitaryTransvection`: reflexivity and transvection API.
* `PaperLib.DoubledUnitary.exists_unit_map_eq_mul_of_involutive`,
  `PaperLib.DoubledUnitary.starRingEnd_quadraticAlgebra_ne_id`,
  `PaperLib.DoubledUnitary.exists_unit_isSymm_smul`: unit rescaling of $\varepsilon$-Hermitian
  forms to Hermitian forms.
* `PaperLib.LinearMap.unitaryIsometrySubgroup_smul_unit`,
  `PaperLib.LinearMap.unitaryIsometrySubgroup_neg`,
  `PaperLib.LinearMap.nondegenerate_smul_unit_iff`, `PaperLib.LinearMap.nondegenerate_neg_iff`,
  `PaperLib.Submodule.isIsotropic_smul_unit_iff`, `PaperLib.Submodule.isIsotropic_neg_iff`,
  `PaperLib.Submodule.orthogonalBilin_smul_unit`: unit-rescaling and negation invariance.
* `PaperLib.DoubledUnitary.exists_unitaryIsometrySubgroup_extend_of_epsilonHermitian`,
  `PaperLib.DoubledUnitary.exists_unitaryIsometrySubgroup_extend_restrict_of_epsilonHermitian`:
  characteristic-free $\varepsilon$-Hermitian Witt extension.

## Implementation notes

The characteristic-free Hermitian Witt extension helpers and orthogonal-complement dimension formula
are built directly on TauCeti sesquilinear numerical quotients (`TauCeti.LeftNumericalQuotient`,
`TauCeti.RightNumericalQuotient`).

## References

* S. Gelbart, I. Piatetski-Shapiro, S. Rallis, *Explicit Constructions of Automorphic
  $L$-Functions*, Lecture Notes in Math. 1254, Springer, 1987.
* S. S. Kudla, S. Rallis, *A regularized Siegel–Weil formula: the first term identity*,
  Ann. of Math. (2) 140 (1994), 1–80.
* A. Ichino, *A regularized Siegel–Weil formula for unitary groups*, Math. Z. 247 (2004),
  241–277.
-/

public section

namespace PaperLib

open PaperLib

namespace DoubledUnitary

/-! ### 1. Internal Characteristic-Free Hermitian Witt Machinery -/

section PrivateWittHelpers

/-- For an involutive non-identity field endomorphism `σ ≠ RingHom.id K` in arbitrary
characteristic (including `2`), there exists `t : K` with `t + σ t = 1`. -/
theorem exists_add_map_eq_one_of_involutive {K : Type*} [Field K] {σ : K →+* K}
    (hσ : Function.Involutive σ) (hne : σ ≠ RingHom.id K) : ∃ t : K, t + σ t = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : K, σ u ≠ u := by
    by_contra! h
    exact hne (RingHom.ext h)
  by_cases hsum : u + σ u = 0
  · have h2 : (2 : K) ≠ 0 := left_ne_zero_of_mul fun h0 ↦ hu <| by
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact (eq_neg_of_add_eq_zero_right (by simpa [two_mul] using h0)).symm
    exact ⟨(2 : K)⁻¹, by rw [map_inv₀, map_ofNat]; field_simp; norm_num⟩
  · refine ⟨u / (u + σ u), ?_⟩
    rw [map_div₀, show σ (u + σ u) = u + σ u by rw [map_add, hσ u, add_comm], ← add_div,
      div_self hsum]

private theorem exists_add_map_eq_of_map_eq {K : Type*} [Field K] {σ : K →+* K}
    (hσ : Function.Involutive σ) (hne : σ ≠ RingHom.id K) {c : K} (hc : σ c = c) :
    ∃ a : K, a + σ a = c := by
  obtain ⟨t, ht⟩ := exists_add_map_eq_one_of_involutive hσ hne
  exact ⟨c * t, by rw [map_mul, hc, ← mul_add, ht, mul_one]⟩

/-- For an involutive non-identity field endomorphism `σ ≠ RingHom.id K` in arbitrary
characteristic, there exists a nonzero element `s : K` satisfying `s + σ s = 0`. -/
theorem exists_ne_zero_add_map_eq_zero {K : Type*} [Field K] {σ : K →+* K}
    (hσ : Function.Involutive σ) (hne : σ ≠ RingHom.id K) :
    ∃ s : K, s ≠ 0 ∧ s + σ s = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : K, σ u ≠ u := by
    by_contra! h
    exact hne (RingHom.ext h)
  exact ⟨u - σ u, sub_ne_zero.mpr hu.symm, by rw [map_sub, hσ u]; ring⟩

private theorem finrank_leftNumericalQuotient_eq_finrank_rightNumericalQuotient
    {K L M : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (b : L →ₛₗ[σ] M →ₗ[K] K) :
    Module.finrank K (TauCeti.LeftNumericalQuotient b) =
      Module.finrank K (TauCeti.RightNumericalQuotient b) := by
  let eL := Module.finBasis K (TauCeti.LeftNumericalQuotient b)
  let eR := Module.finBasis K (TauCeti.RightNumericalQuotient b)
  let ψL : TauCeti.LeftNumericalQuotient b →ₗ[K]
      Fin (Module.finrank K (TauCeti.RightNumericalQuotient b)) → K :=
    { toFun u j := σ' (TauCeti.numericalPairing b u (eR j))
      map_add' u₁ u₂ := by ext j; simp
      map_smul' c u := by
        ext j
        change σ' (TauCeti.numericalPairing b (c • u) (eR j)) =
          c * σ' (TauCeti.numericalPairing b u (eR j))
        rw [LinearMap.map_smulₛₗ₂, smul_eq_mul, map_mul, RingHomInvPair.comp_apply_eq₂] }
  have hψL_inj : Function.Injective ψL := (injective_iff_map_eq_zero ψL).mpr fun u hu ↦ by
    have hpair : (TauCeti.numericalPairing b u : TauCeti.RightNumericalQuotient b →ₗ[K] K) = 0 :=
      eR.ext fun j ↦ by
        have hj : σ' (TauCeti.numericalPairing b u (eR j)) = 0 := congrFun hu j
        simpa using congrArg σ hj
    exact TauCeti.numericalPairing_separatingLeft b u fun v ↦ LinearMap.congr_fun hpair v
  let ψR : TauCeti.RightNumericalQuotient b →ₗ[K]
      Fin (Module.finrank K (TauCeti.LeftNumericalQuotient b)) → K :=
    LinearMap.pi fun i ↦ TauCeti.numericalPairing b (eL i)
  have hψR_inj : Function.Injective ψR := (injective_iff_map_eq_zero ψR).mpr fun v hv ↦ by
    refine TauCeti.numericalPairing_separatingRight b v fun u ↦ ?_
    obtain ⟨c, rfl⟩ := eL.repr.symm.surjective u
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      LinearMap.map_sum₂]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : TauCeti.numericalPairing b (eL i) v = 0 := congrFun hv i
    simp [hi]
  exact le_antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective hψL_inj)
    (by simpa using LinearMap.finrank_le_finrank_of_injective hψR_inj)

/-- Orthogonal-complement dimension formula for nondegenerate sesquilinear forms over finite-
dimensional vector spaces: `dim W + dim W⊥ = dim V`. -/
theorem finrank_add_finrank_orthogonalBilin_sesq
    {K V : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.Nondegenerate) (W : Submodule K V) :
    Module.finrank K W + Module.finrank K (W.orthogonalBilin B) = Module.finrank K V := by
  let BW : W →ₛₗ[σ] V →ₗ[K] K := B.comp W.subtype
  have hleft : TauCeti.leftRadical BW = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    exact Subtype.ext (hB.1 w.1 fun v ↦ (TauCeti.mem_leftRadical_iff BW w).mp hw v)
  have hright : TauCeti.rightRadical BW = W.orthogonalBilin B := by ext v; simp [BW]
  have hL := Submodule.finrank_quotient_add_finrank (TauCeti.leftRadical BW)
  have hR := Submodule.finrank_quotient_add_finrank (TauCeti.rightRadical BW)
  have hQ := finrank_leftNumericalQuotient_eq_finrank_rightNumericalQuotient (σ' := σ') BW
  have hdim : Module.finrank K W + Module.finrank K (TauCeti.rightRadical BW) =
      Module.finrank K V + Module.finrank K (TauCeti.leftRadical BW) := by
    change Module.finrank K (TauCeti.LeftNumericalQuotient BW) +
        Module.finrank K (TauCeti.leftRadical BW) = Module.finrank K W at hL
    change Module.finrank K (TauCeti.RightNumericalQuotient BW) +
        Module.finrank K (TauCeti.rightRadical BW) = Module.finrank K V at hR
    omega
  rwa [hleft, hright, finrank_bot, add_zero] at hdim

end PrivateWittHelpers

end DoubledUnitary

namespace Submodule

/-- Star-ring specialization of `PaperLib.DoubledUnitary.finrank_add_finrank_orthogonalBilin_sesq`:
for any nondegenerate `B : V →ₗ⋆[E] V →ₗ[E] E`, `dim W + dim W⊥ = dim V`. -/
theorem finrank_add_finrank_orthogonalBilin_star {E V : Type*} [Field E] [StarRing E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    {B : V →ₗ⋆[E] V →ₗ[E] E} (hB : B.Nondegenerate) (W : Submodule E V) :
    Module.finrank E W + Module.finrank E (W.orthogonalBilin B) = Module.finrank E V := by
  have : RingHomInvPair (starRingEnd E) (starRingEnd E) :=
    ⟨RingHom.ext star_involutive, RingHom.ext star_involutive⟩
  exact DoubledUnitary.finrank_add_finrank_orthogonalBilin_sesq (σ' := starRingEnd E) hB W

end Submodule

namespace DoubledUnitary

section PrivateWittHelpersCont

/-- Any `ε`-Hermitian sesquilinear form with `σ ε * ε = 1` is reflexive. -/
theorem isRefl_of_epsilonHermitian {E V : Type*} [CommSemiring E] [AddCommMonoid V] [Module E V]
    {σ : E →+* E} {B : V →ₛₗ[σ] V →ₗ[E] E} {ε : E}
    (hB : ∀ x y : V, σ (B x y) = ε * B y x) (hε : σ ε * ε = 1) : B.IsRefl := fun x y hxy ↦ by
  calc B y x = σ ε * (ε * B y x) := by rw [← mul_assoc, hε, one_mul]
    _ = 0 := by rw [← hB x y, hxy, map_zero, mul_zero]

/-- Symmetry swap formula `B u v = star ε * star (B v u)` for `ε`-Hermitian forms over a
star ring with `star ε * ε = 1`. -/
theorem apply_eq_star_mul_of_epsilonHermitian {E V : Type*} [CommRing E] [StarRing E]
    [AddCommGroup V] [Module E V] {B : V →ₗ⋆[E] V →ₗ[E] E} {ε : E}
    (hB : ∀ x y : V, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (u v : V) :
    B u v = star ε * star (B v u) := by
  rw [hB v u, ← mul_assoc, hε, one_mul]

private theorem isAlt_eq_zero_of_ne_id {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommMonoid M] [Module R M] {σ : R →+* R} {B : M →ₛₗ[σ] M →ₗ[R] R}
    (halt : B.IsAlt) (hσ : σ ≠ RingHom.id R) : B = 0 := by
  obtain ⟨α, hα⟩ : ∃ α : R, σ α ≠ α := by
    by_contra! h
    exact hσ (RingHom.ext h)
  refine LinearMap.ext₂ fun x y ↦ ?_
  have hskew : B y x = -B x y := (halt.neg x y).symm
  have hexp : B (α • x + y) (α • x + y) = 0 := halt (α • x + y)
  rw [LinearMap.map_add₂, LinearMap.map_add, LinearMap.map_add, halt (α • x), halt y, zero_add,
    add_zero, LinearMap.map_smulₛₗ₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, hskew] at hexp
  have hprod : (σ α - α) * B x y = 0 := by
    calc (σ α - α) * B x y = σ α * B x y + α * (-B x y) := by ring
      _ = 0 := hexp
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hα)

private theorem exists_apply_self_ne_zero_of_ne_id {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommMonoid M] [Module R M] {σ : R →+* R} {B : M →ₛₗ[σ] M →ₗ[R] R}
    (hσ : σ ≠ RingHom.id R) (hne : B ≠ 0) : ∃ x : M, B x x ≠ 0 := by
  by_contra! halt
  exact hne (isAlt_eq_zero_of_ne_id halt hσ)

private noncomputable def sesqLineProj {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) :
    Module.End R M :=
  ((↑hx.unit⁻¹ : R) • B x).smulRight x

private lemma sesqLineProj_apply {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) (v : M) :
    sesqLineProj B x hx v = ((↑hx.unit⁻¹ : R) * B x v) • x := rfl

private lemma sesqLineProj_self {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) :
    sesqLineProj B x hx x = x := by
  rw [sesqLineProj_apply, hx.val_inv_mul, one_smul]

private lemma sesqLineProj_idem {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) :
    sesqLineProj B x hx ∘ₗ sesqLineProj B x hx = sesqLineProj B x hx := by
  ext v
  have h1 : sesqLineProj B x hx v = ((↑hx.unit⁻¹ : R) * B x v) • x := rfl
  rw [LinearMap.comp_apply, h1, map_smul, sesqLineProj_self B x hx]

private lemma range_sesqLineProj {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) :
    LinearMap.range (sesqLineProj B x hx) = R ∙ x := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    rw [sesqLineProj_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨x, sesqLineProj_self B x hx⟩

private lemma ker_sesqLineProj {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M) (hx : IsUnit (B x x)) :
    LinearMap.ker (sesqLineProj B x hx) = (R ∙ x).orthogonalBilin B := by
  ext v
  rw [LinearMap.mem_ker, Submodule.orthogonalBilin_span_singleton, LinearMap.mem_ker]
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [sesqLineProj_apply, hv, mul_zero, zero_smul]⟩
  have h0 : B x (sesqLineProj B x hx v) = 0 := by rw [hv, map_zero]
  rw [sesqLineProj_apply, map_smul, smul_eq_mul] at h0
  calc B x v = ((↑hx.unit⁻¹ : R) * B x v) * B x x := by
        rw [mul_comm (↑hx.unit⁻¹ : R) (B x v), mul_assoc, hx.val_inv_mul, mul_one]
    _ = 0 := h0

private lemma isCompl_span_singleton_orthogonalBilin_of_isUnit {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) {x : M}
    (hx : IsUnit (B x x)) :
    IsCompl (R ∙ x) ((R ∙ x).orthogonalBilin B) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro y ⟨hy1, hy2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy1
    have hcx : B x (c • x) = 0 := hy2 x (Submodule.mem_span_singleton_self x)
    rw [map_smul, smul_eq_mul] at hcx
    have hc0 : c = 0 := by
      calc c = c * (B x x * (↑hx.unit⁻¹ : R)) := by rw [hx.mul_val_inv, mul_one]
        _ = (c * B x x) * (↑hx.unit⁻¹ : R) := by rw [mul_assoc]
        _ = 0 := by rw [hcx, zero_mul]
    rw [hc0, zero_smul, Submodule.mem_bot]
  · rw [eq_top_iff]
    intro v _
    refine Submodule.mem_sup.mpr ⟨sesqLineProj B x hx v, ?_, v - sesqLineProj B x hx v, ?_,
      add_sub_cancel _ _⟩
    · rw [← range_sesqLineProj B x hx]
      exact ⟨v, rfl⟩
    · rw [← ker_sesqLineProj B x hx, LinearMap.mem_ker, map_sub,
        ← LinearMap.comp_apply, sesqLineProj_idem B x hx, sub_self]

private lemma exists_isOrthoᵢ_finCons_of_isUnit {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {σ : R →+* R} {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsRefl)
    {x : M} (hx : IsUnit (B x x)) {d : ℕ}
    {w : Module.Basis (Fin d) R ((R ∙ x).orthogonalBilin B)}
    (hw : (B.domRestrict₁₂ ((R ∙ x).orthogonalBilin B) ((R ∙ x).orthogonalBilin B)).IsOrthoᵢ w) :
    ∃ b : Module.Basis (Fin (d + 1)) R M, B.IsOrthoᵢ b := by
  have hc := isCompl_span_singleton_orthogonalBilin_of_isUnit B hx
  have hli : ∀ c : R, ∀ y ∈ (R ∙ x).orthogonalBilin B, c • x + y = 0 → c = 0 :=
    fun c y hy hcy ↦ by
      have hcxW : c • x ∈ (R ∙ x).orthogonalBilin B := by
        rw [eq_neg_of_add_eq_zero_left hcy]
        exact neg_mem hy
      have hcx0 : c • x = 0 :=
        Submodule.disjoint_def.mp hc.disjoint (c • x)
          (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x)) hcxW
      have hBx0 : B x (c • x) = 0 := by rw [hcx0, map_zero]
      rw [map_smul, smul_eq_mul] at hBx0
      calc c = c * (B x x * (↑hx.unit⁻¹ : R)) := by rw [hx.mul_val_inv, mul_one]
        _ = (c * B x x) * (↑hx.unit⁻¹ : R) := by rw [mul_assoc]
        _ = 0 := by rw [hBx0, zero_mul]
  have hsp : ∀ z : M, ∃ c : R, z + c • x ∈ (R ∙ x).orthogonalBilin B := fun z ↦ by
    refine ⟨-((↑hx.unit⁻¹ : R) * B x z), ?_⟩
    rw [neg_smul, ← sub_eq_add_neg, ← sesqLineProj_apply B x hx z, ← ker_sesqLineProj B x hx,
      LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, sesqLineProj_idem B x hx, sub_self]
  refine ⟨Module.Basis.mkFinCons x w hli hsp, ?_⟩
  rw [LinearMap.isOrthoᵢ_def, Module.Basis.coe_mkFinCons]
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;> intro hij <;>
    simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  · exact (hij rfl).elim
  · exact (w j).2 x (Submodule.mem_span_singleton_self x)
  · exact hB.eq_zero ((w i).2 x (Submodule.mem_span_singleton_self x))
  · exact LinearMap.isOrthoᵢ_def.mp hw i j fun h ↦ hij (congrArg Fin.succ h)

section
universe v_orth

private theorem exists_isOrthoᵢ_finBasis_of_ne_id {K : Type*} {V : Type v_orth} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {σ : K →+* K}
    {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsSymm) (hσ : σ ≠ RingHom.id K) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V, B.IsOrthoᵢ b := by
  suffices ∀ n : ℕ, ∀ {U : Type v_orth} [AddCommGroup U] [Module K U] [FiniteDimensional K U],
      Module.finrank K U = n → ∀ (C : U →ₛₗ[σ] U →ₗ[K] K), C.IsSymm →
        ∃ b : Module.Basis (Fin n) K U, C.IsOrthoᵢ b from
    this (Module.finrank K V) rfl B hB
  intro n
  induction n with
  | zero =>
    intro U _ _ _ hdim C _
    exact ⟨Module.finBasisOfFinrankEq K U hdim, fun i _ _ ↦ Fin.elim0 i⟩
  | succ d ih =>
    intro U _ _ _ hdim C hC
    by_cases hC0 : C = 0
    · subst hC0
      exact ⟨Module.finBasisOfFinrankEq K U hdim, fun _ _ _ ↦ rfl⟩
    · obtain ⟨x, hx⟩ := exists_apply_self_ne_zero_of_ne_id hσ hC0
      have hx0 : x ≠ 0 := fun h0 ↦ hx (by rw [h0, map_zero])
      let W := (K ∙ x).orthogonalBilin C
      have hc := isCompl_span_singleton_orthogonalBilin_of_isUnit C hx.isUnit
      have hdim_sum := Submodule.finrank_add_eq_of_isCompl hc
      rw [finrank_span_singleton hx0] at hdim_sum
      have hdimW : Module.finrank K W = d := by dsimp only [W]; omega
      obtain ⟨w, hw⟩ := ih hdimW (C.domRestrict₁₂ W W) (hC.domRestrict W)
      exact exists_isOrthoᵢ_finCons_of_isUnit hC.isRefl hx.isUnit hw

end

private def sesqReflection {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (w : M) (lam : R)
    (hlam : lam + σ lam = lam * σ lam * B w w) : M ≃ₗ[R] M where
  toFun x := x - (lam * B w x) • w
  invFun x := x - (σ lam * B w x) • w
  map_add' x y := by simp only [map_add]; module
  map_smul' c x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]; ring_nf
  left_inv x := by
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [show (x - (lam * B w x) • w) - (σ lam * (B w x - lam * B w x * B w w)) • w =
      x - (lam + σ lam - lam * σ lam * B w w) • (B w x • w) by rw [smul_smul]; module,
      sub_eq_zero.mpr hlam, zero_smul, sub_zero]
  right_inv x := by
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [show (x - (σ lam * B w x) • w) - (lam * (B w x - σ lam * B w x * B w w)) • w =
      x - (lam + σ lam - lam * σ lam * B w w) • (B w x • w) by rw [smul_smul]; module,
      sub_eq_zero.mpr hlam, zero_smul, sub_zero]

private lemma sesqReflection_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (w : M) (lam : R)
    (hlam : lam + σ lam = lam * σ lam * B w w) (x : M) :
    sesqReflection B w lam hlam x = x - (lam * B w x) • w := rfl

private lemma sesqReflection_isometry {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsSymm) (w : M) (lam : R)
    (hlam : lam + σ lam = lam * σ lam * B w w) (x y : M) :
    B (sesqReflection B w lam hlam x) (sesqReflection B w lam hlam y) = B x y := by
  simp only [sesqReflection_apply, map_sub, map_smul, LinearMap.map_smulₛₗ₂, LinearMap.sub_apply,
    smul_eq_mul, map_mul, ← hB.eq w x]
  linear_combination -(σ (B w x) * B w y) * (sub_eq_zero.mpr hlam)

/-- Unitary transvection `τ_{v, a}(x) = x + (a * B v x) • v` along an isotropic vector `v`. -/
@[expose]
def unitaryTransvection {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a : R) (hv : B v v = 0) :
    M ≃ₗ[R] M where
  toFun x := x + (a * B v x) • v
  invFun x := x - (a * B v x) • v
  map_add' x y := by simp only [map_add]; module
  map_smul' c x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]; ring_nf
  left_inv x := by
    simp only [map_add, map_smul, smul_eq_mul, hv, mul_zero, add_zero]; module
  right_inv x := by
    simp only [map_sub, map_smul, smul_eq_mul, hv, mul_zero, sub_zero]; module

/-- Definitional characterization of `DoubledUnitary.unitaryTransvection` via
`LinearEquiv.transvection`. -/
theorem unitaryTransvection_def {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a : R) (hv : B v v = 0) :
    unitaryTransvection B v a hv =
      LinearEquiv.transvection (f := a • B v) (v := v) (by simp [hv]) := by
  ext x; rfl

/-- Evaluation formula for `DoubledUnitary.unitaryTransvection`. -/
@[simp, grind =]
theorem unitaryTransvection_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a : R) (hv : B v v = 0) (x : M) :
    unitaryTransvection B v a hv x = x + (a * B v x) • v := rfl

/-- Inverse evaluation formula for `DoubledUnitary.unitaryTransvection`. -/
@[simp, grind =]
theorem unitaryTransvection_symm_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a : R) (hv : B v v = 0) (x : M) :
    (unitaryTransvection B v a hv).symm x = x - (a * B v x) • v := rfl

/-- Zero-parameter unitary transvection is the identity. -/
@[simp, grind =]
theorem unitaryTransvection_zero_right {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (hv : B v v = 0) :
    unitaryTransvection B v 0 hv = 1 := by
  ext x; simp

/-- Multiplicativity of unitary transvections along the same isotropic vector `v`. -/
@[simp, grind =]
theorem unitaryTransvection_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a b : R) (hv : B v v = 0) :
    unitaryTransvection B v a hv * unitaryTransvection B v b hv =
      unitaryTransvection B v (a + b) hv := by
  ext x
  simp only [mul_apply_eq_comp, unitaryTransvection_apply, map_add, map_smul, hv, mul_zero]
  module

/-- Unitary transvections with skew-trace parameter `a + σ a = 0` preserve `σ`-symmetric
forms `B`. -/
theorem unitaryTransvection_isometry {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {σ : R →+* R} {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsSymm) {v : M}
    (hv : B v v = 0) {a : R} (ha : a + σ a = 0) (x y : M) :
    B (unitaryTransvection B v a hv x) (unitaryTransvection B v a hv y) = B x y := by
  have hvx : σ (B v x) = B x v := hB.eq v x
  simp only [unitaryTransvection_apply, map_add, map_smul, LinearMap.map_smulₛₗ₂,
    LinearMap.add_apply, smul_eq_mul, map_mul, hv, mul_zero, add_zero, hvx]
  linear_combination (B x v * B v y) * ha

/-- Unitary transvections have determinant `1`. -/
@[simp, grind =]
theorem det_unitaryTransvection {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a : R) (hv : B v v = 0) :
    LinearEquiv.det (unitaryTransvection B v a hv) = 1 := by
  have heq : unitaryTransvection B v a hv =
      LinearEquiv.transvection (f := a • B v) (v := v) (by simp [hv]) := by
    ext x; rfl
  rw [heq]
  exact LinearEquiv.transvection.det_eq_one _

private lemma exists_sesqReflection_apply_eq_of_sub_ne_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K →+* K} {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsSymm)
    {x y : V} (hnorm : B x x = B y y) (hsub : B (x - y) (x - y) ≠ 0) :
    ∃ Φ : V ≃ₗ[K] V, (∀ u v, B (Φ u) (Φ v) = B u v) ∧ Φ x = y := by
  let w := x - y
  have hww : B w w = B w x + σ (B w x) := by
    simp only [w, map_sub, LinearMap.sub_apply, hB.eq y x, hB.eq x x, ← hnorm]; ring
  have hwx : B w x ≠ 0 := fun h0 ↦ hsub (by rw [hww, h0, map_zero, add_zero])
  have hlam : (B w x)⁻¹ + σ (B w x)⁻¹ = (B w x)⁻¹ * σ (B w x)⁻¹ * B w w := by
    rw [hww, map_inv₀]; field_simp [hwx, (map_ne_zero σ).mpr hwx]; ring
  refine ⟨sesqReflection B w (B w x)⁻¹ hlam, sesqReflection_isometry hB w _ hlam, ?_⟩
  rw [sesqReflection_apply, inv_mul_cancel₀ hwx, one_smul]
  exact sub_sub_cancel x y

private lemma exists_sesqReflection_scale_apply_eq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {σ : K →+* K} {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsSymm) {x y : V}
    (hnorm : B x x = B y y) (hx : B x x ≠ 0) {c : K} (hc : σ c * c = 1)
    (hsub : B (x - c • y) (x - c • y) ≠ 0) :
    ∃ Φ : V ≃ₗ[K] V, (∀ u v, B (Φ u) (Φ v) = B u v) ∧ Φ x = y := by
  have hcy : B x x = B (c • y) (c • y) := by
    rw [LinearMap.map_smulₛₗ₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc, one_mul, hnorm]
  obtain ⟨Φ₁, hΦ₁_iso, hΦ₁⟩ := exists_sesqReflection_apply_eq_of_sub_ne_zero hB hcy hsub
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (hc ▸ one_ne_zero)
  have hy : B y y ≠ 0 := hnorm ▸ hx
  let lam := (1 - c⁻¹) * (B y y)⁻¹
  have hlam : lam + σ lam = lam * σ lam * B y y := by
    simp only [lam, map_mul, map_sub, map_one, map_inv₀, inv_eq_of_mul_eq_one_right hc, hB.eq y y]
    field_simp [hy, hc0]; ring
  refine ⟨sesqReflection B y lam hlam * Φ₁,
    fun u v ↦ (sesqReflection_isometry hB y lam hlam (Φ₁ u) (Φ₁ v)).trans (hΦ₁_iso u v), ?_⟩
  rw [mul_apply_eq_comp, hΦ₁, sesqReflection_apply, map_smul, smul_eq_mul,
    show (1 - c⁻¹) * (B y y)⁻¹ * (c * B y y) = c - 1 by
      rw [mul_assoc, mul_comm c (B y y), ← mul_assoc _ (B y y) c, inv_mul_cancel₀ hy, one_mul,
        sub_mul, one_mul, inv_mul_cancel₀ hc0]]
  module

private lemma exists_hermitian_apply_eq_of_apply_self_ne_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsSymm) {x y : V}
    (hnorm : B x x = B y y) (hx : B x x ≠ 0) :
    ∃ Φ : V ≃ₗ[K] V, (∀ u v, B (Φ u) (Φ v) = B u v) ∧ Φ x = y := by
  by_cases h1 : B (x - y) (x - y) ≠ 0
  · exact exists_sesqReflection_apply_eq_of_sub_ne_zero hB hnorm h1
  push Not at h1
  obtain ⟨u, hu⟩ : ∃ u : K, σ u ≠ u := by
    by_contra! h
    exact hσne (RingHom.ext h)
  have hu0 : u ≠ 0 := fun h0 ↦ hu (by rw [h0, map_zero])
  let c : K := σ u / u
  have hc_norm : σ c * c = 1 := by
    simp only [c, map_div₀, hσ u]; field_simp [hu0, (map_ne_zero σ).mpr hu0]
  have hc1 : c ≠ 1 := fun h ↦ hu (by simp only [c, div_eq_one_iff_eq hu0] at h; exact h)
  by_cases h2 : B (x - c • y) (x - c • y) ≠ 0
  · exact exists_sesqReflection_scale_apply_eq hB hnorm hx hc_norm h2
  push Not at h2
  have hσc_norm : σ (σ c) * σ c = 1 := by rw [hσ c, mul_comm, hc_norm]
  by_cases h3 : B (x - σ c • y) (x - σ c • y) ≠ 0
  · exact exists_sesqReflection_scale_apply_eq hB hnorm hx hσc_norm h3
  push Not at h3
  have hexp (a : K) : B (x - a • y) (x - a • y) =
      B x x - a * B x y - σ a * B y x + σ a * a * B y y := by
    simp only [map_sub, map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring
  have heq1 : B x y + B y x = 2 * B x x := by
    have h1' : B (x - (1 : K) • y) (x - (1 : K) • y) = 0 := by simpa only [one_smul] using h1
    rw [hexp, map_one, one_mul, ← hnorm] at h1'; linear_combination -h1'
  have heq2 : c * B x y + σ c * B y x = 2 * B x x := by
    rw [hexp, hc_norm, one_mul, ← hnorm] at h2; linear_combination -h2
  have heq3 : σ c * B x y + c * B y x = 2 * B x x := by
    rw [hexp, hσc_norm, hσ c, one_mul, ← hnorm] at h3; linear_combination -h3
  have hdiff : c * (c + σ c - 2) = (c - 1) ^ 2 := by
    have hmul : c * σ c = 1 := mul_comm c (σ c) ▸ hc_norm; linear_combination hmul
  have hne0 : c + σ c - 2 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdiff; exact hc1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff.symm))
  have hchar2 : (2 : K) = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination (heq2 + heq3) - (c + σ c) * heq1 :
      2 * B x x * (c + σ c - 2) = 0)).resolve_right hne0)).resolve_right hx
  have hyx_eq : B y x = B x y := by linear_combination heq1 + B x x * hchar2 - B x y * hchar2
  have hBxy0 : B x y = 0 := (mul_eq_zero.mp (by
    linear_combination heq2 - σ c * hyx_eq + B x x * hchar2 :
      (c + σ c) * B x y = 0)).resolve_left (by rwa [hchar2, sub_zero] at hne0)
  have hByx0 : B y x = 0 := by rw [hyx_eq, hBxy0]
  have hz_iso : B (x + y) (x + y) = 0 := by
    simp only [map_add, LinearMap.add_apply, hBxy0, hByx0, ← hnorm]
    linear_combination B x x * hchar2
  have ha : (B x x)⁻¹ + σ (B x x)⁻¹ = 0 := by
    rw [map_inv₀, hB.eq x x]; linear_combination (B x x)⁻¹ * hchar2
  refine ⟨unitaryTransvection B (x + y) (B x x)⁻¹ hz_iso,
    unitaryTransvection_isometry hB hz_iso ha, ?_⟩
  have h2x : x + x = 0 := by rw [← two_smul K x, hchar2, zero_smul]
  rw [unitaryTransvection_apply, map_add, LinearMap.add_apply, hByx0, add_zero,
    inv_mul_cancel₀ hx, one_smul, ← add_assoc, h2x, zero_add]

private lemma exists_hermitian_extend_ortho_tuple {K : Type*} [Field K] {σ : K →+* K}
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K) :
    ∀ (m : ℕ) {U : Type*} [AddCommGroup U] [Module K U] {C : U →ₛₗ[σ] U →ₗ[K] K}
      (_hC : C.IsSymm) (v w : Fin m → U),
      C.IsOrthoᵢ v → (∀ i, C (v i) (v i) ≠ 0) → (∀ i j, C (w i) (w j) = C (v i) (v j)) →
      ∃ Φ : U ≃ₗ[K] U, (∀ x y, C (Φ x) (Φ y) = C x y) ∧ ∀ i, Φ (v i) = w i := by
  intro m
  induction m with
  | zero => intro U _ _ C _ _ _ _ _ _; exact ⟨1, fun _ _ ↦ rfl, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro U _ _ C hC v w hv hv_ne hvw
    obtain ⟨Ψ, hΨ_iso_fwd, hΨ⟩ :=
      exists_hermitian_apply_eq_of_apply_self_ne_zero hσ hσne hC (hvw 0 0).symm (hv_ne 0)
    let w' : Fin (m + 1) → U := fun i ↦ Ψ.symm (w i)
    have hΨ_iso : ∀ x y, C (Ψ.symm x) (Ψ.symm y) = C x y := fun x y ↦ by
      simpa using (hΨ_iso_fwd (Ψ.symm x) (Ψ.symm y)).symm
    have hw'_eq0 : w' 0 = v 0 := by simp [w', ← hΨ]
    have hw'_iso (i j : Fin (m + 1)) : C (w' i) (w' j) = C (v i) (v j) := by rw [hΨ_iso, hvw]
    let W : Submodule K U := (K ∙ v 0).orthogonalBilin C
    have hc := isCompl_span_singleton_orthogonalBilin_of_isUnit C (hv_ne 0).isUnit
    have hvW (i : Fin m) : v i.succ ∈ W := Submodule.mem_orthogonalBilin_span.mpr fun _ h ↦ by
      rw [Set.mem_singleton_iff.mp h]; exact hv (Fin.succ_ne_zero i).symm
    have hw'W (i : Fin m) : w' i.succ ∈ W := Submodule.mem_orthogonalBilin_span.mpr fun _ h ↦ by
      rw [Set.mem_singleton_iff.mp h, ← hw'_eq0, hw'_iso]; exact hv (Fin.succ_ne_zero i).symm
    obtain ⟨ΦW, hΦW_iso, hΦW⟩ := ih (hC.domRestrict W) (fun i ↦ ⟨v i.succ, hvW i⟩)
      (fun i ↦ ⟨w' i.succ, hw'W i⟩) (fun i j hij ↦ hv (Fin.succ_injective _ |>.ne hij))
      (fun i ↦ hv_ne i.succ) (fun i j ↦ hw'_iso i.succ j.succ)
    let E := Submodule.prodEquivOfIsCompl (K ∙ v 0) W hc
    let Φ₁ : U ≃ₗ[K] U :=
      E.symm.trans ((LinearEquiv.prodCongr (LinearEquiv.refl K (K ∙ v 0)) ΦW).trans E)
    have hE (p : (K ∙ v 0) × W) : E p = p.1.1 + p.2.1 := rfl
    have hΦ₁_add (u : K ∙ v 0) (w₀ : W) : Φ₁ (u.1 + w₀.1) = u.1 + (ΦW w₀).1 := by
      rw [← hE (u, w₀)]; simp only [Φ₁, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]; rfl
    have hΦ₁_iso : ∀ a b, C (Φ₁ a) (Φ₁ b) = C a b := fun a b ↦ by
      obtain ⟨⟨u₁, w₁⟩, rfl⟩ := E.surjective a
      obtain ⟨⟨u₂, w₂⟩, rfl⟩ := E.surjective b
      rw [hE, hE, hΦ₁_add, hΦ₁_add]
      simp only [map_add, LinearMap.add_apply, w₂.2 u₁.1 u₁.2, (ΦW w₂).2 u₁.1 u₁.2,
        hC.isRefl.eq_zero (w₁.2 u₂.1 u₂.2), hC.isRefl.eq_zero ((ΦW w₁).2 u₂.1 u₂.2),
        add_zero, zero_add]
      congr 1
      exact hΦW_iso w₁ w₂
    refine ⟨Ψ * Φ₁, fun x y ↦ (hΨ_iso_fwd (Φ₁ x) (Φ₁ y)).trans (hΦ₁_iso x y),
      Fin.cases ?_ (fun j ↦ ?_)⟩
    · rw [mul_apply_eq_comp, show Φ₁ (v 0) = v 0 by
        simpa using hΦ₁_add ⟨v 0, Submodule.mem_span_singleton_self (v 0)⟩ 0]
      exact hΨ
    · have hΦ₁j : Φ₁ (v j.succ) = w' j.succ := by
        simpa [congrArg Subtype.val (hΦW j)] using hΦ₁_add 0 ⟨v j.succ, hvW j⟩
      simp [hΦ₁j, w']

private lemma exists_hyperbolic_partner_sesq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {U : Submodule K V} {u : V} (huU : u ∉ U)
    (hu_orth : u ∈ U.orthogonalBilin B) (huu : B u u = 0) :
    ∃ v : V, v ∈ U.orthogonalBilin B ∧ B u v = 1 ∧ B v v = 0 ∧ v ∉ U ⊔ (K ∙ u) := by
  have hlt : U < U ⊔ (K ∙ u) := lt_of_le_of_ne le_sup_left
    fun h ↦ huU (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
  have _ : RingHomInvPair σ σ := ⟨RingHom.ext hσ, RingHom.ext hσ⟩
  have h1 := finrank_add_finrank_orthogonalBilin_sesq (σ' := σ) hnd U
  have h2 := finrank_add_finrank_orthogonalBilin_sesq (σ' := σ) hnd (U ⊔ (K ∙ u))
  have horth_lt : (U ⊔ (K ∙ u)).orthogonalBilin B < U.orthogonalBilin B :=
    lt_of_le_of_ne (Submodule.orthogonalBilin_le le_sup_left) fun h ↦ by rw [h] at h2; omega
  obtain ⟨z, hzU, hzS⟩ := IsConcreteLE.not_le_iff_exists.1 horth_lt.not_ge
  have huz : B u z ≠ 0 := fun huz0 ↦ hzS <| Submodule.mem_orthogonalBilin.mpr fun y hy ↦ by
    obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq
    simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Submodule.mem_orthogonalBilin.mp hzU w hw, huz0, mul_zero, add_zero]
  let z₁ : V := (B u z)⁻¹ • z
  have huz₁ : B u z₁ = 1 := by simp [z₁, inv_mul_cancel₀ huz]
  obtain ⟨c, hc⟩ := exists_add_map_eq_of_map_eq hσ hσne (hB.eq z₁ z₁)
  let v : V := z₁ - c • u
  have huv : B u v = 1 := by simp [v, huz₁, huu]
  have hvv : B v v = 0 := by
    simp only [v, map_sub, map_smul, LinearMap.map_smulₛₗ₂, LinearMap.sub_apply, smul_eq_mul,
      huz₁, huu, mul_zero, mul_one, sub_zero]
    rw [← hB.eq u z₁, huz₁, map_one]
    linear_combination -hc
  refine ⟨v, Submodule.sub_mem _ (Submodule.smul_mem _ _ hzU) (Submodule.smul_mem _ _ hu_orth),
    huv, hvv, fun hv_mem ↦ ?_⟩
  obtain ⟨w, hw, y, hy, hwy⟩ := Submodule.mem_sup.mp hv_mem
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact one_ne_zero <| huv.symm.trans <| by
    rw [← hwy, map_add, map_smul, smul_eq_mul, hB.isRefl.eq_zero
      (Submodule.mem_orthogonalBilin.mp hu_orth w hw), huu, mul_zero, add_zero]

private lemma mem_sup_sup_span_pair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U : Submodule K V} {u v x : V} :
    x ∈ U ⊔ (K ∙ u) ⊔ (K ∙ v) ↔ ∃ w ∈ U, ∃ a b : K, x = w + a • u + b • v := by
  refine ⟨fun hx ↦ ?_, fun ⟨w, hw, a, b, hx⟩ ↦ hx ▸ Submodule.add_mem_sup
    (Submodule.add_mem_sup hw (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self u)))
    (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self v))⟩
  obtain ⟨s, hs, yv, hyv, hxy⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w, hw, yu, hyu, hwy⟩ := Submodule.mem_sup.mp hs
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hyu
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hyv
  exact ⟨w, hw, a, b, by rw [← hxy, ← hwy, ha, hb]⟩

private lemma radical_sup_hyperbolic_partner_eq_sesq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {σ : K →+* K} {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsSymm)
    {U : Submodule K V} {u v : V} (hu_orth : u ∈ U.orthogonalBilin B)
    (hv_orth : v ∈ U.orthogonalBilin B) (huv : B u v = 1) (huu : B u u = 0) :
    (U ⊔ (K ∙ u) ⊔ (K ∙ v)) ⊓ (U ⊔ (K ∙ u) ⊔ (K ∙ v)).orthogonalBilin B =
      U ⊓ U.orthogonalBilin B := by
  apply le_antisymm
  · rintro x ⟨hxS', hxO⟩
    obtain ⟨w, hw, a, b, rfl⟩ := mem_sup_sup_span_pair.mp hxS'
    have hb0 : b = 0 := by
      have h := Submodule.mem_orthogonalBilin.mp hxO u (Submodule.mem_sup_left
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)))
      rwa [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hB.isRefl.eq_zero (Submodule.mem_orthogonalBilin.mp hu_orth w hw), huu, huv,
        mul_zero, mul_one, add_zero, zero_add] at h
    have ha0 : a = 0 := by
      have h := Submodule.mem_orthogonalBilin.mp hxO v
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      have hvu : B v u = 1 := by rw [← hB.eq u v, huv, map_one]
      rwa [hb0, zero_smul, add_zero, map_add, map_smul, smul_eq_mul,
        hB.isRefl.eq_zero (Submodule.mem_orthogonalBilin.mp hv_orth w hw), hvu, mul_one,
        zero_add] at h
    rw [ha0, hb0, zero_smul, zero_smul, add_zero, add_zero] at hxO ⊢
    exact ⟨hw, Submodule.orthogonalBilin_le (le_sup_left.trans le_sup_left) hxO⟩
  · rintro x ⟨hxU, hxO⟩
    refine ⟨Submodule.mem_sup_left (Submodule.mem_sup_left hxU),
      Submodule.mem_orthogonalBilin.mpr fun y hy ↦ ?_⟩
    obtain ⟨w, hw, a, b, rfl⟩ := mem_sup_sup_span_pair.mp hy
    simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Submodule.mem_orthogonalBilin.mp hxO w hw,
      hB.isRefl.eq_zero (Submodule.mem_orthogonalBilin.mp hu_orth x hxU),
      hB.isRefl.eq_zero (Submodule.mem_orthogonalBilin.mp hv_orth x hxU), mul_zero, add_zero]

private lemma finrank_radical_compl_line_sesq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {σ : K →+* K} {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsSymm)
    {S : Submodule K V} {U_S : Submodule K S} {u₀ : S} (hu₀_ne : u₀ ≠ 0)
    (hu_orth : (u₀ : V) ∈ S.orthogonalBilin B) (hcompl : IsCompl (K ∙ u₀) U_S) {r : ℕ}
    (hr : Module.finrank K ↥(S ⊓ S.orthogonalBilin B) = r + 1) :
    Module.finrank K ↥(U_S.map S.subtype ⊓ (U_S.map S.subtype).orthogonalBilin B) = r := by
  set U := U_S.map S.subtype
  set u : V := (u₀ : V)
  have hS_eq : S = (K ∙ u) ⊔ U := by
    have hmap := congrArg (Submodule.map S.subtype) hcompl.sup_eq_top
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype,
      Submodule.map_span, Set.image_singleton] at hmap
    exact hmap.symm
  have hdisj : (K ∙ u) ⊓ (U ⊓ U.orthogonalBilin B) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hku, hxU, -⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hku
    obtain ⟨w, hw, hw_eq⟩ := Submodule.mem_map.mp hxU
    have hmem : c • u₀ ∈ (K ∙ u₀) ⊓ U_S := ⟨Submodule.smul_mem _ c
      (Submodule.mem_span_singleton_self u₀), (Subtype.ext hw_eq : w = c • u₀) ▸ hw⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hsup : (K ∙ u) ⊔ (U ⊓ U.orthogonalBilin B) = S ⊓ S.orthogonalBilin B := by
    apply le_antisymm
    · refine sup_le ((Submodule.span_singleton_le_iff_mem u _).mpr ⟨u₀.2, hu_orth⟩) ?_
      rintro z ⟨hzU, hzO⟩
      refine ⟨(Submodule.map_subtype_le S U_S) hzU, Submodule.mem_orthogonalBilin.mpr fun y hy ↦ ?_⟩
      rw [hS_eq] at hy
      obtain ⟨ku, hku, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hku
      simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Submodule.mem_orthogonalBilin.mp hzO w hw, hB.isRefl.eq_zero
          (Submodule.mem_orthogonalBilin.mp hu_orth z ((Submodule.map_subtype_le S U_S) hzU)),
        mul_zero, add_zero]
    · rintro z ⟨hzS, hzO⟩
      rw [hS_eq] at hzS
      obtain ⟨ku, hku, w, hw, rfl⟩ := Submodule.mem_sup.mp hzS
      refine Submodule.add_mem_sup hku ⟨hw, ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hku
      exact Submodule.orthogonalBilin_le (Submodule.map_subtype_le S U_S)
        (by simpa using Submodule.sub_mem _ hzO (Submodule.smul_mem _ c hu_orth))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ u) (U ⊓ U.orthogonalBilin B)
  rw [hsup, hdisj, finrank_bot, add_zero,
    finrank_span_singleton (fun h ↦ hu₀_ne (Subtype.ext h)), hr] at hdim
  omega

private lemma exists_hermitian_extend_aux {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) :
    ∀ (r : ℕ) (g : V →ₗ.[K] V),
      Module.finrank K ↥(g.domain ⊓ g.domain.orthogonalBilin B) = r → Function.Injective g →
      (∀ x y : g.domain, B (g x) (g y) = B x y) →
      ∃ Φ : V ≃ₗ[K] V, (∀ x y, B (Φ x) (Φ y) = B x y) ∧ ∀ x : g.domain, Φ x = g x := by
  intro r
  induction r with
  | zero =>
    intro g hr _ hiso
    have hSnd : (B.domRestrict₁₂ g.domain g.domain).SeparatingLeft := by
      intro ⟨x, hx⟩ hx'
      rw [Submodule.mk_eq_zero]
      have hmem : x ∈ g.domain ⊓ g.domain.orthogonalBilin B :=
        ⟨hx, fun y hy ↦ by simpa using hB.isRefl.eq_zero (hx' ⟨y, hy⟩)⟩
      rwa [Submodule.finrank_eq_zero.mp hr, Submodule.mem_bot] at hmem
    obtain ⟨b, hb⟩ := exists_isOrthoᵢ_finBasis_of_ne_id (hB.domRestrict g.domain) hσne
    obtain ⟨Φ, hΦ_iso, hΦ⟩ := exists_hermitian_extend_ortho_tuple hσ hσne
      (Module.finrank K g.domain) hB (fun i ↦ (b i : V)) (fun i ↦ g (b i))
      (fun i j hij ↦ hb hij) (fun i ↦ hb.not_isOrtho_basis_self_of_separatingLeft hSnd i)
      (fun i j ↦ hiso (b i) (b j))
    exact ⟨Φ, hΦ_iso, fun x ↦ LinearMap.congr_fun
      (b.ext fun i ↦ by simpa using hΦ i : (Φ.toLinearMap ∘ₗ g.domain.subtype) = g.toFun) x⟩
  | succ r ih =>
    intro g hr hinj hiso
    set S := g.domain
    have hrad_ne : S ⊓ S.orthogonalBilin B ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hr; omega
    obtain ⟨u, ⟨huS, hu_orth_S⟩, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrad_ne
    let u₀ : S := ⟨u, huS⟩
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ hu_ne (congrArg Subtype.val h)
    obtain ⟨U_S, hcompl⟩ := (K ∙ u₀).exists_isCompl
    have hu₀_not_US : u₀ ∉ U_S := fun hmem ↦ hu₀_ne <|
      Submodule.disjoint_def.mp hcompl.disjoint u₀ (Submodule.mem_span_singleton_self u₀) hmem
    have huu : B u u = 0 := Submodule.mem_orthogonalBilin.mp hu_orth_S u huS
    set U : Submodule K V := U_S.map S.subtype
    have hS_eq : S = U ⊔ (K ∙ u) := by
      have hmap := congrArg (Submodule.map S.subtype) hcompl.symm.sup_eq_top
      rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype,
        Submodule.map_span, Set.image_singleton] at hmap
      exact hmap.symm
    have hu_not_U : u ∉ U := fun ⟨x, hx, hxu⟩ ↦ hu₀_not_US ((Subtype.ext hxu : x = u₀) ▸ hx)
    have hu_orth_U : u ∈ U.orthogonalBilin B :=
      Submodule.orthogonalBilin_le (Submodule.map_subtype_le S U_S) hu_orth_S
    obtain ⟨v, hvU, huv, hvv, hv_not_S⟩ :=
      exists_hyperbolic_partner_sesq hσ hσne hB hnd hu_not_U hu_orth_U huu
    rw [← hS_eq] at hv_not_S
    set U' : Submodule K V := U_S.map g.toFun
    have hT_eq : LinearMap.range g.toFun = U' ⊔ (K ∙ g u₀) := by
      rw [← Submodule.map_top g.toFun, ← hcompl.symm.sup_eq_top, Submodule.map_sup,
        Submodule.map_span, Set.image_singleton]; rfl
    have hu'_not_U' : g u₀ ∉ U' := fun ⟨x, hx, hxu⟩ ↦ hu₀_not_US (hinj hxu ▸ hx)
    have hu'_orth_U' : g u₀ ∈ U'.orthogonalBilin B := by
      rw [Submodule.mem_orthogonalBilin]
      rintro _ ⟨x, _, rfl⟩
      change B (g x) (g u₀) = 0
      rw [hiso]
      exact Submodule.mem_orthogonalBilin.mp hu_orth_S x x.2
    obtain ⟨v', hv'U', hu'v', hv'v', hv'_not_T⟩ :=
      exists_hyperbolic_partner_sesq hσ hσne hB hnd hu'_not_U' hu'_orth_U' ((hiso u₀ u₀).trans huu)
    rw [← hT_eq] at hv'_not_T
    have hpair : ∀ s : S, B (g s) v' = B s v := fun s ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ :=
        Submodule.mem_sup.mp (hcompl.symm.sup_eq_top ▸ Submodule.mem_top (x := s))
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hgx0 := Submodule.mem_orthogonalBilin.mp hv'U' (g x) (Submodule.mem_map_of_mem hx)
      have hx0 := Submodule.mem_orthogonalBilin.mp hvU x (Submodule.mem_map_of_mem hx)
      change B (g.toFun (x + c • u₀)) v' = B ((x : V) + c • u) v
      simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearPMap.toFun_eq_coe, RingHom.id_apply, hgx0, hx0, hu'v', huv]
    let g' := g.supSpanSingleton v v' hv_not_S
    have hfin_g' : Module.finrank K ↥(g'.domain ⊓ g'.domain.orthogonalBilin B) = r := by
      change Module.finrank K ↥((S ⊔ (K ∙ v)) ⊓ (S ⊔ (K ∙ v)).orthogonalBilin B) = r
      rw [hS_eq, radical_sup_hyperbolic_partner_eq_sesq hB hu_orth_U hvU huv huu]
      exact finrank_radical_compl_line_sesq hB hu₀_ne hu_orth_S hcompl hr
    have hg'_iso : ∀ x y : g'.domain, B (g' x) (g' y) = B x y := fun x y ↦ by
      obtain ⟨s, c, hx, hgx⟩ := LinearPMap.exists_eq_add_smul_supSpanSingleton g v' hv_not_S x
      obtain ⟨t, d, hy, hgy⟩ := LinearPMap.exists_eq_add_smul_supSpanSingleton g v' hv_not_S y
      simp only [RingHom.id_apply] at hgx hgy
      rw [hgx, hgy, hx, hy]
      have h₁ := hpair s
      have h₂ : B v' (g t) = B v t := by rw [← hB.eq (g t) v', hpair t, hB.eq t v]
      have h₃ := hiso s t
      simp only [map_add, map_smul, LinearMap.map_smulₛₗ₂, LinearMap.add_apply, smul_eq_mul, hvv,
        hv'v'] at h₁ h₂ h₃ ⊢
      rw [h₁, h₂, h₃]
    obtain ⟨Φ, hΦ_iso, hext⟩ := ih g' hfin_g'
      (LinearPMap.supSpanSingleton_injective hinj hv_not_S hv'_not_T) hg'_iso
    exact ⟨Φ, hΦ_iso, fun x ↦ (hext ⟨x, Submodule.mem_sup_left x.2⟩).trans
      (LinearPMap.supSpanSingleton_apply_mk_of_mem g v' hv_not_S x.2)⟩

private theorem exists_hermitian_extend {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {S : Submodule K V} (f : S →ₗ[K] V) (hf : Function.Injective f)
    (hfB : ∀ x y : S, B (f x) (f y) = B x y) :
    ∃ Φ : V ≃ₗ[K] V, (∀ x y, B (Φ x) (Φ y) = B x y) ∧ ∀ x : S, Φ x = f x :=
  exists_hermitian_extend_aux hσ hσne hB hnd _ ⟨S, f⟩ rfl hf hfB

end PrivateWittHelpersCont

/-! ### 2. Unit Rescaling, Non-Instance Star Structures, and Quadratic Algebras -/

section UnitRescaling

variable {E : Type*}

/-- For any involutive non-identity field endomorphism `σ : E →+* E` and `ε : E` satisfying
`σ ε * ε = 1`, there exists a unit `s : Eˣ` such that `σ (s : E) = ε * (s : E)`. -/
theorem exists_unit_map_eq_mul_of_involutive [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id E) {ε : E} (hε : σ ε * ε = 1) :
    ∃ s : Eˣ, σ (s : E) = ε * (s : E) := by
  by_cases hneg : ε = -1
  · subst hneg
    obtain ⟨s, hs0, hs⟩ := exists_ne_zero_add_map_eq_zero hσ hσne
    refine ⟨Units.mk0 s hs0, ?_⟩
    have hσs : σ s = -s := eq_neg_of_add_eq_zero_right hs
    simpa [neg_mul, one_mul] using hσs
  · have h1ε : 1 + ε ≠ 0 := fun h0 ↦ hneg (eq_neg_of_add_eq_zero_right h0)
    have hε0 : ε ≠ 0 := right_ne_zero_of_mul_eq_one hε
    have hσε : σ ε = ε⁻¹ := eq_inv_of_mul_eq_one_left hε
    refine ⟨(Units.mk0 (1 + ε) h1ε)⁻¹, ?_⟩
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀, map_add, map_one, hσε]
    have hmul : 1 + ε⁻¹ = ε⁻¹ * (1 + ε) := by
      rw [mul_add, mul_one, inv_mul_cancel₀ hε0, add_comm]
    rw [hmul, mul_inv, inv_inv]

/-- Non-instance `StarRing E` constructor induced by an involutive ring endomorphism
`σ : E →+* E` of a commutative ring `E`. -/
@[expose, instance_reducible]
def starRingOfInvolutive [CommRing E] (σ : E →+* E) (hσ : Function.Involutive σ) :
    StarRing E where
  star := σ
  star_involutive := hσ
  star_mul x y := by rw [map_mul, mul_comm]
  star_add := map_add σ

/-- Definitional expansion of `DoubledUnitary.starRingOfInvolutive`. -/
theorem starRingOfInvolutive_def [CommRing E] (σ : E →+* E) (hσ : Function.Involutive σ) :
    starRingOfInvolutive σ hσ =
      { star := σ
        star_involutive := hσ
        star_mul := fun x y ↦ by rw [map_mul, mul_comm]
        star_add := map_add σ } := rfl

/-- Evaluation formula for `star` under `DoubledUnitary.starRingOfInvolutive`. -/
theorem starRingOfInvolutive_apply [CommRing E] (σ : E →+* E) (hσ : Function.Involutive σ)
    (x : E) : @star E (starRingOfInvolutive σ hσ).toStar x = σ x := rfl

/-- The `starRingEnd` ring hom induced by `DoubledUnitary.starRingOfInvolutive` equals `σ`. -/
theorem starRingEnd_starRingOfInvolutive [CommRing E] (σ : E →+* E)
    (hσ : Function.Involutive σ) :
    @starRingEnd E _ (starRingOfInvolutive σ hσ) = σ := by
  ext x; rfl

/-- The canonical star endomorphism of `QuadraticAlgebra F a b` is distinct from the identity
whenever `(2 : F) ≠ 0` or `b ≠ 0`. -/
theorem starRingEnd_quadraticAlgebra_ne_id {F : Type*} [CommRing F] {a b : F}
    (h : (2 : F) ≠ 0 ∨ b ≠ 0) :
    starRingEnd (QuadraticAlgebra F a b) ≠ RingHom.id (QuadraticAlgebra F a b) := by
  intro heq
  have hω := DFunLike.congr_fun heq (QuadraticAlgebra.omega : QuadraticAlgebra F a b)
  simp only [starRingEnd_apply, RingHom.id_apply] at hω
  have hre := congrArg QuadraticAlgebra.re hω
  have him := congrArg QuadraticAlgebra.im hω
  simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_omega,
    QuadraticAlgebra.im_omega, zero_add, mul_one] at hre him
  rcases h with h2 | hb
  · apply h2
    calc (2 : F) = 1 - (-1 : F) := by ring
      _ = 1 - 1 := by rw [him]
      _ = 0 := sub_self 1
  · exact hb hre

end UnitRescaling

end DoubledUnitary

/-! ### 3. Rescaling Invariance and Characteristic-Free $\varepsilon$-Hermitian Witt Extension -/

namespace LinearMap

variable {E W : Type*}

/-- Rescaling a sesquilinear form `B : W →ₗ⋆[E] W →ₗ[E] E` by a unit `s : Eˣ` preserves
`LinearMap.unitaryIsometrySubgroup B`. -/
@[simp]
theorem unitaryIsometrySubgroup_smul_unit [CommRing E] [StarRing E] [AddCommMonoid W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (s : Eˣ) :
    ((s : E) • B).unitaryIsometrySubgroup = B.unitaryIsometrySubgroup := by
  ext g
  simp only [LinearMap.mem_unitaryIsometrySubgroup_iff, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ by rw [h x y]⟩
  calc B (g x) (g y) = ↑s⁻¹ * ((s : E) * B (g x) (g y)) := by
        rw [← mul_assoc, s.inv_mul, one_mul]
    _ = ↑s⁻¹ * ((s : E) * B x y) := by rw [h x y]
    _ = B x y := by rw [← mul_assoc, s.inv_mul, one_mul]

/-- Negating a sesquilinear form `B : W →ₗ⋆[E] W →ₗ[E] E` preserves
`LinearMap.unitaryIsometrySubgroup B`. -/
@[simp]
theorem unitaryIsometrySubgroup_neg [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) :
    (-B).unitaryIsometrySubgroup = B.unitaryIsometrySubgroup := by
  rw [show (-B) = ((-1 : Eˣ) : E) • B from by ext x y; simp]
  exact unitaryIsometrySubgroup_smul_unit B (-1 : Eˣ)

/-- Rescaling `B` by a unit `s : Eˣ` preserves `LinearMap.Nondegenerate`. -/
theorem nondegenerate_smul_unit_iff [CommRing E] [AddCommGroup W] [Module E W]
    {σ : E →+* E} (B : W →ₛₗ[σ] W →ₗ[E] E) (s : Eˣ) :
    ((s : E) • B).Nondegenerate ↔ B.Nondegenerate := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ h.1 x fun y ↦ ?_, fun y hy ↦ h.2 y fun x ↦ ?_⟩
    · simp [hx y]
    · simp [hy x]
  · intro h
    refine ⟨fun x hx ↦ h.1 x fun y ↦ ?_, fun y hy ↦ h.2 y fun x ↦ ?_⟩
    · have hxy : (s : E) * B x y = 0 := hx y
      calc B x y = ↑s⁻¹ * ((s : E) * B x y) := by rw [← mul_assoc, s.inv_mul, one_mul]
        _ = 0 := by rw [hxy, mul_zero]
    · have hxy : (s : E) * B x y = 0 := hy x
      calc B x y = ↑s⁻¹ * ((s : E) * B x y) := by rw [← mul_assoc, s.inv_mul, one_mul]
        _ = 0 := by rw [hxy, mul_zero]

/-- Negating a sesquilinear form preserves `LinearMap.Nondegenerate`. -/
theorem nondegenerate_neg_iff [CommRing E] [AddCommGroup W] [Module E W]
    {σ : E →+* E} (B : W →ₛₗ[σ] W →ₗ[E] E) :
    (-B).Nondegenerate ↔ B.Nondegenerate := by
  rw [show (-B) = ((-1 : Eˣ) : E) • B from by ext x y; simp]
  exact nondegenerate_smul_unit_iff B (-1 : Eˣ)

end LinearMap

namespace Submodule

variable {E W : Type*}

/-- Rescaling `B` by a unit `s : Eˣ` preserves `Submodule.IsIsotropic`. -/
theorem isIsotropic_smul_unit_iff [CommRing E] [AddCommMonoid W] [Module E W]
    {σ : E →+* E} (B : W →ₛₗ[σ] W →ₗ[E] E) (s : Eˣ) (X : Submodule E W) :
    X.IsIsotropic ((s : E) • B) ↔ X.IsIsotropic B := by
  rw [Submodule.isIsotropic_iff, Submodule.isIsotropic_iff]
  constructor
  · intro h x hx y hy
    have hyx : (s : E) * B y x = 0 := by simpa using h hx y hy
    calc B y x = ↑s⁻¹ * ((s : E) * B y x) := by rw [← mul_assoc, s.inv_mul, one_mul]
      _ = 0 := by rw [hyx, mul_zero]
  · intro h x hx y hy
    change (s : E) * B y x = 0
    rw [h hx y hy, mul_zero]

/-- Negating a sesquilinear form preserves `Submodule.IsIsotropic`. -/
theorem isIsotropic_neg_iff [CommRing E] [AddCommGroup W] [Module E W]
    {σ : E →+* E} (B : W →ₛₗ[σ] W →ₗ[E] E) (X : Submodule E W) :
    X.IsIsotropic (-B) ↔ X.IsIsotropic B := by
  rw [show (-B) = ((-1 : Eˣ) : E) • B from by ext x y; simp]
  exact isIsotropic_smul_unit_iff B (-1 : Eˣ) X

/-- Rescaling `B` by a unit `s : Eˣ` preserves `Submodule.orthogonalBilin`. -/
theorem orthogonalBilin_smul_unit [CommRing E] [AddCommMonoid W] [Module E W]
    {σ : E →+* E} (B : W →ₛₗ[σ] W →ₗ[E] E) (s : Eˣ) (X : Submodule E W) :
    X.orthogonalBilin ((s : E) • B) = X.orthogonalBilin B := by
  ext v
  simp only [Submodule.mem_orthogonalBilin, LinearMap.smul_apply, smul_eq_mul]
  constructor
  · intro h u hu
    have huv := h u hu
    calc B u v = ↑s⁻¹ * ((s : E) * B u v) := by rw [← mul_assoc, s.inv_mul, one_mul]
      _ = 0 := by rw [huv, mul_zero]
  · intro h u hu
    rw [h u hu, mul_zero]

end Submodule

namespace DoubledUnitary

section EpsilonWitt

variable {E W : Type*}

private lemma isSymm_smul_of_map_eq_mul [CommRing E] [AddCommMonoid W] [Module E W]
    {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E} {ε : E} (hB : ∀ x y : W, σ (B x y) = ε * B y x)
    {s : Eˣ} (hε : σ ε * ε = 1) (hs : σ (s : E) = σ ε * (s : E)) :
    ((s : E) • B).IsSymm where
  eq x y := by
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, hB x y, hs]
    calc (σ ε * (s : E)) * (ε * B y x) = (σ ε * ε) * ((s : E) * B y x) := by ring
      _ = (s : E) * B y x := by rw [hε, one_mul]

/-- Any `ε`-Hermitian form `B` (`∀ x y, σ (B x y) = ε * B y x`) over a field `E` with involutive
`σ ≠ id` and `σ ε * ε = 1` admits a unit rescaling `s : Eˣ` such that `(s : E) • B` is
`σ`-symmetric (`IsSymm`). -/
theorem exists_unit_isSymm_smul [Field E] [AddCommMonoid W] [Module E W]
    {σ : E →+* E} (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id E)
    {B : W →ₛₗ[σ] W →ₗ[E] E} {ε : E} (hB : ∀ x y : W, σ (B x y) = ε * B y x)
    (hε : σ ε * ε = 1) :
    ∃ s : Eˣ, ((s : E) • B).IsSymm := by
  have hσε : σ (σ ε) * σ ε = 1 := by rw [hσ ε, mul_comm, hε]
  obtain ⟨s, hs⟩ := exists_unit_map_eq_mul_of_involutive hσ hσne hσε
  exact ⟨s, isSymm_smul_of_map_eq_mul hB hε hs⟩

/-- **Characteristic-free $\varepsilon$-Hermitian Witt extension**: for any finite-dimensional
nondegenerate $\varepsilon$-Hermitian space `(W, B)` over `(E, starRingEnd E)` with
`starRingEnd E ≠ RingHom.id E` and `star ε * ε = 1` (including skew-Hermitian forms `ε = -1` and
characteristic `2`), every injective form-preserving linear map `f : S →ₗ[E] W` from a subspace
`S ≤ W` extends to `Φ ∈ B.unitaryIsometrySubgroup`. -/
theorem exists_unitaryIsometrySubgroup_extend_of_epsilonHermitian [Field E] [StarRing E]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (hσne : starRingEnd E ≠ RingHom.id E) {B : W →ₗ⋆[E] W →ₗ[E] E} {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    {S : Submodule E W} (f : S →ₗ[E] W) (hf : Function.Injective f)
    (hfB : ∀ x y : S, B (f x) (f y) = B x y) :
    ∃ Φ ∈ B.unitaryIsometrySubgroup, ∀ x : S, Φ x = f x := by
  obtain ⟨s, hs⟩ := exists_unit_isSymm_smul (star_involutive (R := E)) hσne hB hε
  have hsnd : ((s : E) • B).Nondegenerate := (LinearMap.nondegenerate_smul_unit_iff B s).mpr hnd
  have hsf : ∀ x y : S, ((s : E) • B) (f x) (f y) = ((s : E) • B) x y := fun x y ↦ by
    simp [hfB x y]
  obtain ⟨Φ, hΦ_iso, hΦf⟩ := exists_hermitian_extend (star_involutive (R := E)) hσne hs hsnd f
    hf hsf
  have hΦ : Φ ∈ ((s : E) • B).unitaryIsometrySubgroup :=
    LinearMap.mem_unitaryIsometrySubgroup_iff.mpr hΦ_iso
  exact ⟨Φ, (LinearMap.unitaryIsometrySubgroup_smul_unit B s) ▸ hΦ, hΦf⟩

/-- **Characteristic-free $\varepsilon$-Hermitian Witt extension for subspace isometries**:
any form-preserving linear equivalence `e : S ≃ₗ[E] T` between subspaces `S, T ≤ W` extends to an
ambient isometry `Φ ∈ B.unitaryIsometrySubgroup`. -/
theorem exists_unitaryIsometrySubgroup_extend_restrict_of_epsilonHermitian [Field E] [StarRing E]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (hσne : starRingEnd E ≠ RingHom.id E) {B : W →ₗ⋆[E] W →ₗ[E] E} {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    {S T : Submodule E W} (e : S ≃ₗ[E] T) (he : ∀ x y : S, B (e x) (e y) = B x y) :
    ∃ Φ ∈ B.unitaryIsometrySubgroup, ∀ x : S, Φ x = e x := by
  let f : S →ₗ[E] W := T.subtype.comp e.toLinearMap
  have hf : Function.Injective f := T.injective_subtype.comp e.injective
  have hfB : ∀ x y : S, B (f x) (f y) = B x y := fun x y ↦ he x y
  exact exists_unitaryIsometrySubgroup_extend_of_epsilonHermitian hσne hB hε hnd f hf hfB

end EpsilonWitt

/-! ### 4. Concrete Skew-Hermitian Witt Extension Witness -/

section ConcreteWitness

/-- Non-vacuity witness for `exists_unitaryIsometrySubgroup_extend_of_epsilonHermitian`: on the
`2`-dimensional standard skew-Hermitian space over `QuadraticAlgebra ℚ (-1) 0`, swapping a
non-isotropic basis vector to a scalar multiple of norm `1` extends to a nontrivial ambient
unitary isometry. -/
private theorem exists_epsilon_witt_skew_witness :
    let E := QuadraticAlgebra ℚ (-1) 0
    let B : (Fin 2 → E) →ₗ⋆[E] (Fin 2 → E) →ₗ[E] E :=
      (QuadraticAlgebra.omega : E) •
        Matrix.toLinearMapₛₗ₂' E (starRingEnd E) (RingHom.id E) (1 : Matrix (Fin 2) (Fin 2) E)
    (∀ x y, star (B x y) = (-1 : E) * B y x) ∧
      B.Nondegenerate ∧
      ∃ Φ ∈ B.unitaryIsometrySubgroup, Φ ![1, 0] = ![0, 1] ∧ Φ ≠ 1 := by
  extract_lets E B
  let B0 : (Fin 2 → E) →ₗ⋆[E] (Fin 2 → E) →ₗ[E] E :=
    Matrix.toLinearMapₛₗ₂' E (starRingEnd E) (RingHom.id E) (1 : Matrix (Fin 2) (Fin 2) E)
  have hB_def : B = (QuadraticAlgebra.omega : E) • B0 := rfl
  have hB0_apply (u v : Fin 2 → E) : B0 u v = star (u 0) * v 0 + star (u 1) * v 1 := by
    simp only [B0, Matrix.toLinearMapₛₗ₂'_apply, starRingEnd_apply, RingHom.id_apply,
      Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  have hB_skew : ∀ x y, star (B x y) = (-1 : E) * B y x := fun x y ↦ by
    have hω : star (QuadraticAlgebra.omega : E) = -(QuadraticAlgebra.omega : E) := by
      ext <;> simp
    have hB0_symm : star (B0 x y) = B0 y x := by
      rw [hB0_apply x y, hB0_apply y x, star_add, star_mul, star_mul, star_star, star_star]
    change star ((QuadraticAlgebra.omega : E) * B0 x y) =
      (-1 : E) * ((QuadraticAlgebra.omega : E) * B0 y x)
    rw [star_mul, hω, hB0_symm]
    ring
  have hω_ne : (QuadraticAlgebra.omega : E) ≠ 0 := fun h ↦
    one_ne_zero (α := ℚ) (by simpa using congrArg QuadraticAlgebra.im h)
  have hB0_nd : B0.Nondegenerate := by
    refine ⟨fun u hu ↦ funext fun i ↦ ?_, fun v hv ↦ funext fun j ↦ ?_⟩
    · have hu' (k : Fin 2) : B0 u (Pi.single k 1) = 0 := hu (Pi.single k 1)
      fin_cases i
      · have h0 := hB0_apply u (Pi.single 0 1)
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          mul_one, mul_zero, add_zero] at h0
        simpa using congrArg star (h0.symm.trans (hu' 0))
      · have h1 := hB0_apply u (Pi.single 1 1)
        simp only [Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Pi.single_eq_same,
          mul_zero, mul_one, zero_add] at h1
        simpa using congrArg star (h1.symm.trans (hu' 1))
    · have hv' (k : Fin 2) : B0 (Pi.single k 1) v = 0 := hv (Pi.single k 1)
      fin_cases j
      · have h0 := hB0_apply (Pi.single 0 1) v
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          star_one, star_zero, one_mul, zero_mul, add_zero] at h0
        exact h0.symm.trans (hv' 0)
      · have h1 := hB0_apply (Pi.single 1 1) v
        simp only [Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Pi.single_eq_same,
          star_zero, star_one, zero_mul, one_mul, zero_add] at h1
        exact h1.symm.trans (hv' 1)
  have _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  have hB_nd : B.Nondegenerate := by
    rw [hB_def]
    exact (LinearMap.nondegenerate_smul_unit_iff B0 (Units.mk0 _ hω_ne)).mpr hB0_nd
  let sw : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E) :=
    { toFun := fun v ↦ ![v 1, v 0]
      invFun := fun v ↦ ![v 1, v 0]
      map_add' := fun u v ↦ by funext i; fin_cases i <;> rfl
      map_smul' := fun c u ↦ by funext i; fin_cases i <;> rfl
      left_inv := fun v ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun v ↦ by funext i; fin_cases i <;> rfl }
  let S := E ∙ (![1, 0] : Fin 2 → E)
  let f : S →ₗ[E] (Fin 2 → E) := sw.toLinearMap.comp S.subtype
  have hf_inj : Function.Injective f := sw.injective.comp S.injective_subtype
  have hsw_vec : sw ![1, 0] = ![0, 1] := rfl
  have hfB : ∀ x y : S, B (f x) (f y) = B x y := fun x y ↦ by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.2
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp y.2
    have hfx : f x = a • ![0, 1] := by
      change sw (x : Fin 2 → E) = a • ![0, 1]
      rw [← ha, sw.map_smul, hsw_vec]
    have hfy : f y = b • ![0, 1] := by
      change sw (y : Fin 2 → E) = b • ![0, 1]
      rw [← hb, sw.map_smul, hsw_vec]
    have hB01 : B ![0, 1] ![0, 1] = QuadraticAlgebra.omega := by
      change (QuadraticAlgebra.omega : E) * B0 ![0, 1] ![0, 1] = QuadraticAlgebra.omega
      rw [hB0_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, star_one,
        zero_mul, zero_add, mul_one]
    have hB10 : B ![1, 0] ![1, 0] = QuadraticAlgebra.omega := by
      change (QuadraticAlgebra.omega : E) * B0 ![1, 0] ![1, 0] = QuadraticAlgebra.omega
      rw [hB0_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, star_one,
        zero_mul, add_zero, mul_one]
    rw [hfx, hfy, ← ha, ← hb]
    simp only [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hB01, hB10]
  have hσne : starRingEnd E ≠ RingHom.id E :=
    starRingEnd_quadraticAlgebra_ne_id (Or.inl two_ne_zero)
  have hε : star (-1 : E) * (-1 : E) = 1 := by simp
  obtain ⟨Φ, hΦ_mem, hΦ⟩ := exists_unitaryIsometrySubgroup_extend_of_epsilonHermitian hσne hB_skew
    hε hB_nd f hf_inj hfB
  have hΦ_swap : Φ ![1, 0] = ![0, 1] :=
    (hΦ ⟨![1, 0], Submodule.mem_span_singleton_self _⟩).trans hsw_vec
  have hΦ_ne : Φ ≠ 1 := fun h ↦ one_ne_zero (α := E) <| by
    have hv := congrFun (DFunLike.congr_fun h ![1, 0]) 0
    rw [hΦ_swap] at hv
    exact hv.symm
  exact ⟨hB_skew, hB_nd, Φ, hΦ_mem, hΦ_swap, hΦ_ne⟩

end ConcreteWitness

end DoubledUnitary

end PaperLib
