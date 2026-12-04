/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DiscreteValuationRing.TorsionHeight
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import PaperLib.RingTheory.DiscreteValuationRing.TorsionLength
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.QuotSMulTop
import TauCeti.Algebra.Module.DiscreteValuationRing
import TauCeti.RingTheory.Length

/-!
# Truncated Cyclic Rank and Cyclic-Quotient Splitting over Discrete Valuation Rings

This module develops the truncated cyclic rank `IsDiscreteValuationRing.torsionRankGt R ϖ t M`
(`ρ_t(M) = dim_{κ(R)}(κ(R) ⊗_R ϖ^t M)`) and the exact-sequence and cyclic-summand splitting
calculus for finitely generated modules over discrete valuation rings, building on
`PaperLib.RingTheory.DiscreteValuationRing.TorsionHeight` and
`PaperLib.RingTheory.DiscreteValuationRing.TorsionLength`:

1. **Truncated cyclic rank (`IsDiscreteValuationRing.torsionRankGt`)**: canonical definition as the
   `IsLocalRing.ResidueField R`-dimension of `κ(R) ⊗[R] ↥((ϖ ^ t) • ⊤)`, evaluation at `t = 0` and
   on subsingletons, invariance under `R`-linear equivalences, antitonicity in `t`, additivity on
   binary and finite indexed products, Nakayama vanishing criterion `ρ_t(M) = 0 ↔ (ϖ ^ t) • ⊤ = ⊥`,
   evaluation on cyclic quotients `R ⧸ Ideal.span {ϖ ^ d}` and finite cyclic decompositions,
   positivity criterion via `Module.pExponent`, and Jordan–Hölder length summation formulas.
2. **Monotonicity and exact-sequence shift inequalities**: surjective monotonicity over any local
   ring, injective monotonicity over a discrete valuation ring, and `t ↦ t + e` shift bounds across
   exact sequences `K → A → B` when `(ϖ ^ e) • ⊤ = ⊥` holds on `K` or on `B`.
3. **Cyclic-quotient surjection splitting and exponent shift calculus**: direct-summand splitting of
   elements attaining maximal `ϖ`-exponent, existence of a complementary cyclic summand mapping
   surjectively under `f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ c}`, induced short exact sequence on
   `LinearMap.ker f`, kernel shift bounds for `torsionRankGt`, and preservation of
   `Module.pExponent` under `R`-linear maps modulo bounded direct-sum complements.
4. **Concrete `p`-adic examples (`PadicInt`)**: explicit evaluations of `torsionRankGt`,
   Jordan–Hölder length, and sharp kernel-shift examples on
   `(ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3}) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})`.

## Main declarations

* `IsDiscreteValuationRing.torsionRankGt`, `LinearEquiv.torsionRankGt_eq`,
  `IsDiscreteValuationRing.torsionRankGt_antitone`, `IsDiscreteValuationRing.torsionRankGt_prod`,
  `IsDiscreteValuationRing.torsionRankGt_pi`, `IsDiscreteValuationRing.torsionRankGt_eq_zero_iff`,
  `IsDiscreteValuationRing.torsionRankGt_quotient_span_pow`,
  `IsDiscreteValuationRing.torsionRankGt_pi_quotient_span_pow`,
  `IsDiscreteValuationRing.torsionRankGt_pos_iff_exists_pExponent_gt`,
  `IsDiscreteValuationRing.length_eq_sum_torsionRankGt`,
  `IsDiscreteValuationRing.toNat_length_le_mul_torsionRankGt_zero`: truncated cyclic rank `ρ_t(M)`,
  structural properties, cyclic counting, and Jordan–Hölder length identities.
* `IsDiscreteValuationRing.torsionRankGt_le_of_surjective`,
  `IsDiscreteValuationRing.torsionRankGt_le_of_injective`,
  `IsDiscreteValuationRing.torsionRankGt_add_le_of_exact_of_ker_annihilated`,
  `IsDiscreteValuationRing.torsionRankGt_add_le_of_exact_of_coker_annihilated`: monotonicity and
  exact-sequence shift inequalities for `torsionRankGt`.
* `IsDiscreteValuationRing.exists_isCompl_span_of_pExponent_eq_max`,
  `IsDiscreteValuationRing.exists_cyclic_summand_surj_of_surj_quotient_span_pow`,
  `IsDiscreteValuationRing.torsionRankGt_le_ker_add_one_of_surj_quotient_span_pow`,
  `IsDiscreteValuationRing.torsionRankGt_ker_add_le_sub_one_of_surj_quotient_span_pow`,
  `IsDiscreteValuationRing.torsionRankGt_ker_add_le_sub_one_of_max_ord_image`,
  `IsDiscreteValuationRing.pExponent_map_smul_add_eq_sub_of_gt_exp`,
  `IsDiscreteValuationRing.pExponent_map_eq_sub_of_gt_exp`: cyclic-summand splitting, kernel rank
  comparisons, and `ϖ`-exponent preservation under linear maps.
* `PadicInt.torsionRankGt_prod_quotient_cube_one`, `PadicInt.length_prod_quotient_cube_one`,
  `PadicInt.projCubeToSq`, `PadicInt.torsionRankGt_ker_proj_cube_to_sq_eq`: explicit evaluations
  and sharp splitting examples over `ℤ_[p]`.
-/

public section

open scoped Pointwise TensorProduct

/-! ### 1. Truncated cyclic rank over commutative local rings and DVRs -/

namespace IsDiscreteValuationRing

section LocalRingTorsionRank

universe u v w

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- The `t`-th *truncated cyclic rank* `ρ_t(M)` of an `R`-module `M` with respect to `ϖ ∈ R`,
defined as the `IsLocalRing.ResidueField R`-dimension of
`IsLocalRing.ResidueField R ⊗[R] ↥((ϖ ^ t) • ⊤)`. -/
@[expose] noncomputable def torsionRankGt (ϖ : R) (t : ℕ) (M : Type v) [AddCommGroup M]
    [Module R M] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField R)
    (IsLocalRing.ResidueField R ⊗[R] ↥((ϖ ^ t) • (⊤ : Submodule R M)))

/-- Definitional unfolding of `IsDiscreteValuationRing.torsionRankGt`. -/
theorem torsionRankGt_def (ϖ : R) (t : ℕ) (M : Type v) [AddCommGroup M] [Module R M] :
    torsionRankGt R ϖ t M =
      Module.finrank (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField R ⊗[R] ↥((ϖ ^ t) • (⊤ : Submodule R M))) := rfl

private theorem finrank_residueTensor_congr {N₁ : Type v} {N₂ : Type w}
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] (e : N₁ ≃ₗ[R] N₂) :
    Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] N₁) =
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] N₂) :=
  (TensorProduct.AlgebraTensorModule.congr
    (LinearEquiv.refl (IsLocalRing.ResidueField R) _) e).finrank_eq

omit [IsLocalRing R] in
private theorem moduleFinite_pPow_smul_top (ϖ : R) (t : ℕ) (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite R ↥((ϖ ^ t) • (⊤ : Submodule R M)) := by
  let f : M →ₗ[R] M := LinearMap.lsmul R M (ϖ ^ t)
  have : Module.Finite R ↥(LinearMap.range f) :=
    Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  exact Module.Finite.equiv (LinearEquiv.ofEq _ _ (TauCeti.range_lsmul_eq_smul_top (ϖ ^ t)))

private theorem moduleFinite_residueTensor {N : Type v} [AddCommGroup N] [Module R N]
    [Module.Finite R N] :
    Module.Finite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] N) := by
  have : Module.Finite R (IsLocalRing.ResidueField R ⊗[R] N) :=
    Module.Finite.equiv (TensorProduct.quotTensorEquivQuotSMul N (IsLocalRing.maximalIdeal R)).symm
  exact Module.Finite.of_restrictScalars_finite R _ _

private theorem finrank_residueTensor_le_of_surjective {N₁ : Type v} {N₂ : Type w}
    [AddCommGroup N₁] [Module R N₁] [Module.Finite R N₁] [AddCommGroup N₂] [Module R N₂]
    {g : N₁ →ₗ[R] N₂} (hg : Function.Surjective g) :
    Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] N₂) ≤
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] N₁) := by
  let κ := IsLocalRing.ResidueField R
  have : Module.Finite κ (κ ⊗[R] N₁) := moduleFinite_residueTensor R
  have hsurj : Function.Surjective (g.baseChange κ) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_surjective κ hg
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

/-- At threshold `t = 0`, `torsionRankGt R ϖ 0 M` equals the residue-field dimension of
`IsLocalRing.ResidueField R ⊗[R] M`. -/
theorem torsionRankGt_zero (ϖ : R) (M : Type v) [AddCommGroup M] [Module R M] :
    torsionRankGt R ϖ 0 M =
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) := by
  rw [torsionRankGt_def]
  exact finrank_residueTensor_congr R
    ((LinearEquiv.ofEq _ _ (Submodule.pPow_smul_top_zero ϖ M)).trans Submodule.topEquiv)

variable {R}

/-- An `R`-linear equivalence `e : M ≃ₗ[R] N` preserves `IsDiscreteValuationRing.torsionRankGt`. -/
theorem _root_.LinearEquiv.torsionRankGt_eq {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (ϖ : R) (t : ℕ) :
    torsionRankGt R ϖ t M = torsionRankGt R ϖ t N := by
  rw [torsionRankGt_def, torsionRankGt_def]
  exact finrank_residueTensor_congr R
    ((Submodule.equivMapOfInjective (e : M →ₗ[R] N) e.injective _).trans
      (LinearEquiv.ofEq _ _ (e.map_pPow_smul_top ϖ t)))

/-- Every subsingleton `R`-module has `torsionRankGt` equal to `0`. -/
@[simp, grind =]
theorem torsionRankGt_of_subsingleton {M : Type v} [AddCommGroup M] [Module R M] [Subsingleton M]
    (ϖ : R) (t : ℕ) : torsionRankGt R ϖ t M = 0 := by
  rw [torsionRankGt_def]
  exact Module.finrank_zero_of_subsingleton

/-- Over any commutative local ring `R`, for any finitely generated `R`-module `A` and surjective
`R`-linear map `f : A →ₗ[R] B`, `torsionRankGt R ϖ t B ≤ torsionRankGt R ϖ t A`. -/
theorem torsionRankGt_le_of_surjective {A : Type v} {B : Type w}
    [AddCommGroup A] [Module R A] [Module.Finite R A] [AddCommGroup B] [Module R B]
    {f : A →ₗ[R] B} (hf : Function.Surjective f) (ϖ : R) (t : ℕ) :
    torsionRankGt R ϖ t B ≤ torsionRankGt R ϖ t A := by
  have : Module.Finite R ↥((ϖ ^ t) • (⊤ : Submodule R A)) := moduleFinite_pPow_smul_top R ϖ t A
  let g : ↥((ϖ ^ t) • (⊤ : Submodule R A)) →ₗ[R] ↥((ϖ ^ t) • (⊤ : Submodule R B)) :=
    { toFun := fun x ↦ ⟨f x.1, by
        rcases Submodule.mem_pPow_smul_top_iff.mp x.2 with ⟨a, ha⟩
        exact Submodule.mem_pPow_smul_top_iff.mpr ⟨f a, by rw [← map_smul, ha]⟩⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun r x ↦ by ext; simp }
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rcases Submodule.mem_pPow_smul_top_iff.mp hy with ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨⟨(ϖ ^ t) • a, Submodule.mem_pPow_smul_top_iff.mpr ⟨a, rfl⟩⟩,
      Subtype.ext (map_smul f (ϖ ^ t) a)⟩
  exact finrank_residueTensor_le_of_surjective R hg

/-- For any finitely generated module `M` over a commutative local ring `R` and any `ϖ ∈ R`, the
function `t ↦ torsionRankGt R ϖ t M` is antitone. -/
theorem torsionRankGt_antitone (ϖ : R) (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] : Antitone (fun t : ℕ ↦ torsionRankGt R ϖ t M) := by
  intro t₁ t₂ ht
  have : Module.Finite R ↥((ϖ ^ t₁) • (⊤ : Submodule R M)) := moduleFinite_pPow_smul_top R ϖ t₁ M
  let μ : ↥((ϖ ^ t₁) • (⊤ : Submodule R M)) →ₗ[R] ↥((ϖ ^ t₂) • (⊤ : Submodule R M)) :=
    { toFun := fun x ↦ ⟨(ϖ ^ (t₂ - t₁)) • x.1, by
        rcases Submodule.mem_pPow_smul_top_iff.mp x.2 with ⟨m, hm⟩
        exact Submodule.mem_pPow_smul_top_iff.mpr
          ⟨m, by rw [← hm, ← mul_smul, ← pow_add, Nat.sub_add_cancel ht]⟩⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add (ϖ ^ (t₂ - t₁)) x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (smul_comm (ϖ ^ (t₂ - t₁)) r x.1) }
  have hμ : Function.Surjective μ := by
    rintro ⟨z, hz⟩
    rcases Submodule.mem_pPow_smul_top_iff.mp hz with ⟨m, rfl⟩
    refine ⟨⟨(ϖ ^ t₁) • m, Submodule.mem_pPow_smul_top_iff.mpr ⟨m, rfl⟩⟩, Subtype.ext ?_⟩
    change (ϖ ^ (t₂ - t₁)) • ((ϖ ^ t₁) • m) = (ϖ ^ t₂) • m
    rw [← mul_smul, ← pow_add, Nat.sub_add_cancel ht]
  exact finrank_residueTensor_le_of_surjective R hμ

private def pPowSmulTopProdEquiv (ϖ : R) (t : ℕ) (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    ↥((ϖ ^ t) • (⊤ : Submodule R (M × N))) ≃ₗ[R]
      ↥((ϖ ^ t) • (⊤ : Submodule R M)) × ↥((ϖ ^ t) • (⊤ : Submodule R N)) where
  toFun x :=
    (⟨x.1.1, by
        rcases Submodule.mem_pPow_smul_top_iff.mp x.2 with ⟨p, hp⟩
        exact Submodule.mem_pPow_smul_top_iff.mpr ⟨p.1, (Prod.ext_iff.mp hp).1⟩⟩,
     ⟨x.1.2, by
        rcases Submodule.mem_pPow_smul_top_iff.mp x.2 with ⟨p, hp⟩
        exact Submodule.mem_pPow_smul_top_iff.mpr ⟨p.2, (Prod.ext_iff.mp hp).2⟩⟩)
  invFun y :=
    ⟨(y.1.1, y.2.1), by
      rcases Submodule.mem_pPow_smul_top_iff.mp y.1.2 with ⟨m, hm⟩
      rcases Submodule.mem_pPow_smul_top_iff.mp y.2.2 with ⟨n, hn⟩
      exact Submodule.mem_pPow_smul_top_iff.mpr ⟨(m, n), Prod.ext hm hn⟩⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl

/-- Additivity of `torsionRankGt` on binary products of finitely generated modules over a
commutative local ring. -/
@[simp, grind =]
theorem torsionRankGt_prod {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (ϖ : R) (t : ℕ) :
    torsionRankGt R ϖ t (M × N) = torsionRankGt R ϖ t M + torsionRankGt R ϖ t N := by
  let κ := IsLocalRing.ResidueField R
  let N₁ := ↥((ϖ ^ t) • (⊤ : Submodule R M))
  let N₂ := ↥((ϖ ^ t) • (⊤ : Submodule R N))
  have : Module.Finite R N₁ := moduleFinite_pPow_smul_top R ϖ t M
  have : Module.Finite R N₂ := moduleFinite_pPow_smul_top R ϖ t N
  have : Module.Finite κ (κ ⊗[R] N₁) := moduleFinite_residueTensor R
  have : Module.Finite κ (κ ⊗[R] N₂) := moduleFinite_residueTensor R
  let eqv : (κ ⊗[R] ↥((ϖ ^ t) • (⊤ : Submodule R (M × N)))) ≃ₗ[κ] (κ ⊗[R] N₁) × (κ ⊗[R] N₂) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl κ κ)
      (pPowSmulTopProdEquiv ϖ t M N)).trans (TensorProduct.prodRight R κ κ N₁ N₂)
  rw [torsionRankGt_def, eqv.finrank_eq, Module.finrank_prod]
  rfl

/-- Additivity of `torsionRankGt` on finite indexed products of finitely generated modules over a
commutative local ring. -/
theorem torsionRankGt_pi {ι : Type*} [Fintype ι] (ϖ : R) (t : ℕ) (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)] :
    torsionRankGt R ϖ t (∀ i, M i) = ∑ i, torsionRankGt R ϖ t (M i) := by
  suffices h : ∀ (k : ℕ) (E : Fin k → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
      [∀ i, Module.Finite R (E i)],
      torsionRankGt R ϖ t (∀ i, E i) = ∑ i, torsionRankGt R ϖ t (E i) by
    let e := (Fintype.equivFin ι).symm
    rw [← (LinearEquiv.piCongrLeft R M e).torsionRankGt_eq, h]
    exact e.sum_comp fun i ↦ torsionRankGt R ϖ t (M i)
  intro k
  induction k with
  | zero => intro E _ _ _; simp
  | succ k ih =>
    intro E _ _ _
    rw [← (Fin.consLinearEquiv R E).torsionRankGt_eq, torsionRankGt_prod, ih, Fin.sum_univ_succ]

/-- Nakayama vanishing criterion: for any finitely generated module `M` over a commutative local
ring `R`, `torsionRankGt R ϖ t M = 0` holds if and only if `(ϖ ^ t) • (⊤ : Submodule R M) = ⊥`. -/
@[simp, grind =]
theorem torsionRankGt_eq_zero_iff {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (ϖ : R) (t : ℕ) :
    torsionRankGt R ϖ t M = 0 ↔ (ϖ ^ t) • (⊤ : Submodule R M) = ⊥ := by
  let κ := IsLocalRing.ResidueField R
  let N := ↥((ϖ ^ t) • (⊤ : Submodule R M))
  have : Module.Finite R N := moduleFinite_pPow_smul_top R ϖ t M
  have : Module.Finite κ (κ ⊗[R] N) := moduleFinite_residueTensor R
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ ?_⟩
  · have hsub_t : Subsingleton (κ ⊗[R] N) := Module.finrank_zero_iff.mp h0
    let eQ : (κ ⊗[R] N) ≃ₗ[R] (N ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R N))) :=
      TensorProduct.quotTensorEquivQuotSMul N (IsLocalRing.maximalIdeal R)
    have hsub_q : Subsingleton (N ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R N))) :=
      eQ.symm.injective.subsingleton
    have hsmul : (⊤ : Submodule R N) ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) :=
      (Submodule.Quotient.subsingleton_iff.mp hsub_q).ge
    have htop_bot : (⊤ : Submodule R N) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R) ⊤
        Module.Finite.fg_top hsmul (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxN : (⟨x, hx⟩ : N) ∈ (⊥ : Submodule R N) := htop_bot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hxN
    exact congr_arg Subtype.val hxN
  · have : Subsingleton N := Submodule.subsingleton_iff_eq_bot.mpr hbot
    rw [torsionRankGt_def]
    exact Module.finrank_zero_of_subsingleton

end LocalRingTorsionRank

section CommRingProjectionComplement

private theorem isCompl_range_ker_of_comp_eq_id {R A Q : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup Q] [Module R Q] (s : Q →ₗ[R] A) (p : A →ₗ[R] Q)
    (hsp : p.comp s = LinearMap.id) :
    IsCompl (LinearMap.range s) (LinearMap.ker p) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext x
    simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
    refine ⟨?_, fun hx ↦ by subst hx; exact ⟨⟨0, map_zero s⟩, map_zero p⟩⟩
    rintro ⟨⟨q, rfl⟩, hp0⟩
    have hq0 : q = 0 := by simpa [hp0] using (LinearMap.congr_fun hsp q).symm
    simp [hq0]
  · rw [eq_top_iff]
    intro a _
    rw [Submodule.mem_sup]
    refine ⟨s (p a), ⟨p a, rfl⟩, a - s (p a), ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub]
    simpa using sub_eq_zero.mpr (LinearMap.congr_fun hsp (p a)).symm

end CommRingProjectionComplement

section DVRTorsionRankBasic

universe u v

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

omit [IsDomain R] in
private noncomputable def residueTensorQuotientEquivOfLeMaximalIdeal {I : Ideal R}
    (hI : I ≤ IsLocalRing.maximalIdeal R) :
    (IsLocalRing.ResidueField R ⊗[R] (R ⧸ I)) ≃ₗ[IsLocalRing.ResidueField R]
      IsLocalRing.ResidueField R := by
  let κ := IsLocalRing.ResidueField R
  have hker : I ≤ LinearMap.ker (Algebra.linearMap R κ) := fun r hr ↦ by
    rw [LinearMap.mem_ker, Algebra.linearMap_apply, IsLocalRing.ResidueField.algebraMap_eq,
      IsLocalRing.residue_eq_zero_iff]
    exact hI hr
  let π : (R ⧸ I) →ₗ[R] κ := Submodule.liftQ I (Algebra.linearMap R κ) hker
  let bi : κ →ₗ[κ] ((R ⧸ I) →ₗ[R] κ) :=
    { toFun := fun c ↦
        { toFun := fun q ↦ c * π q
          map_add' := fun x y ↦ by rw [map_add, mul_add]
          map_smul' := fun r x ↦ by
            change c * π (r • x) = r • (c * π x)
            rw [map_smul, Algebra.smul_def, Algebra.smul_def, mul_left_comm] }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun _ ↦ add_mul c₁ c₂ _
      map_smul' := fun a c ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc] }
  let fwd : (κ ⊗[R] (R ⧸ I)) →ₗ[κ] κ := TensorProduct.AlgebraTensorModule.lift bi
  let inv : κ →ₗ[κ] (κ ⊗[R] (R ⧸ I)) :=
    { toFun := fun c ↦ c ⊗ₜ[R] Submodule.Quotient.mk 1
      map_add' := fun a b ↦ TensorProduct.add_tmul a b _
      map_smul' := fun a b ↦ by simp [smul_eq_mul, TensorProduct.smul_tmul'] }
  refine LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun c ↦ by
      change c * π (Submodule.Quotient.mk 1) = c
      rw [Submodule.liftQ_apply, Algebra.linearMap_apply, map_one, mul_one])
    (TensorProduct.AlgebraTensorModule.ext fun c q ↦ by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change (c * π (Submodule.Quotient.mk r)) ⊗ₜ[R] (Submodule.Quotient.mk 1 : R ⧸ I) =
        c ⊗ₜ[R] (Submodule.Quotient.mk r : R ⧸ I)
      have hr : (Submodule.Quotient.mk r : R ⧸ I) = r • Submodule.Quotient.mk 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [Submodule.liftQ_apply, Algebra.linearMap_apply, mul_comm c, ← Algebra.smul_def,
        TensorProduct.smul_tmul, ← hr])

private noncomputable def pPowSmulTopQuotientSpanPowEquiv {ϖ : R} (hϖ : ϖ ≠ 0) (t d : ℕ) :
    (R ⧸ Ideal.span {ϖ ^ (d - t)}) ≃ₗ[R]
      ↥((ϖ ^ t) • (⊤ : Submodule R (R ⧸ Ideal.span {ϖ ^ d}))) := by
  let N := (ϖ ^ t) • (⊤ : Submodule R (R ⧸ Ideal.span {ϖ ^ d}))
  let φ : R →ₗ[R] ↥N :=
    { toFun := fun r ↦ ⟨Submodule.Quotient.mk (r * ϖ ^ t),
        Submodule.mem_pPow_smul_top_iff.mpr ⟨Submodule.Quotient.mk r, by
          change (ϖ ^ t) • (Submodule.Quotient.mk r : R ⧸ Ideal.span {ϖ ^ d}) = _
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_comm]⟩⟩
      map_add' := fun a b ↦ by ext; simp [add_mul]
      map_smul' := fun a b ↦ Subtype.ext <| by
        change Submodule.Quotient.mk ((a * b) * ϖ ^ t) = a • Submodule.Quotient.mk (b * ϖ ^ t)
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_assoc] }
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rcases Submodule.mem_pPow_smul_top_iff.mp hy with ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨r, Subtype.ext ?_⟩
    change Submodule.Quotient.mk (r * ϖ ^ t) = (ϖ ^ t) • Submodule.Quotient.mk r
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_comm]
  have hker : Ideal.span {ϖ ^ (d - t)} = LinearMap.ker φ := by
    ext r
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change r ∈ Ideal.span {ϖ ^ (d - t)} ↔
      (Submodule.Quotient.mk (r * ϖ ^ t) : R ⧸ Ideal.span {ϖ ^ d}) = 0
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    by_cases hlt : d ≤ t
    · rw [Nat.sub_eq_zero_of_le hlt, pow_zero]
      exact ⟨fun _ ↦ dvd_mul_of_dvd_right (pow_dvd_pow ϖ hlt) r, fun _ ↦ one_dvd r⟩
    · push Not at hlt
      have hd : ϖ ^ d = ϖ ^ (d - t) * ϖ ^ t := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
      rw [hd]
      exact (mul_dvd_mul_iff_right (pow_ne_zero t hϖ)).symm
  exact (Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)

/-- Over a discrete valuation ring `R` with irreducible uniformizer `ϖ`, the `t`-th truncated cyclic
rank of `R ⧸ Ideal.span {ϖ ^ d}` is `1` if `t < d` and `0` otherwise. -/
theorem torsionRankGt_quotient_span_pow {ϖ : R} (hϖ : Irreducible ϖ) (t d : ℕ) :
    torsionRankGt R ϖ t (R ⧸ Ideal.span {ϖ ^ d}) = if t < d then 1 else 0 := by
  rw [torsionRankGt_def,
    ← finrank_residueTensor_congr R (pPowSmulTopQuotientSpanPowEquiv hϖ.ne_zero t d)]
  split_ifs with hlt
  · have hle : Ideal.span {ϖ ^ (d - t)} ≤ IsLocalRing.maximalIdeal R := by
      rw [Ideal.span_singleton_le_iff_mem]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d - t ≠ 0)
      rw [hk, pow_succ]
      exact Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)
    rw [(residueTensorQuotientEquivOfLeMaximalIdeal hle).finrank_eq, Module.finrank_self]
  · have hsub : d - t = 0 := by omega
    have : Subsingleton (R ⧸ Ideal.span {ϖ ^ (d - t)}) := by
      rw [hsub, pow_zero, Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_one]
    exact Module.finrank_zero_of_subsingleton

/-- Over a discrete valuation ring `R` with irreducible uniformizer `ϖ`, the `t`-th truncated cyclic
rank of a finite product `∀ i : ι, R ⧸ Ideal.span {ϖ ^ d i}` equals the number of indices `i` with
`t < d i`. -/
theorem torsionRankGt_pi_quotient_span_pow {ι : Type*} [Fintype ι] {ϖ : R} (hϖ : Irreducible ϖ)
    (t : ℕ) (d : ι → ℕ) :
    torsionRankGt R ϖ t (∀ i : ι, R ⧸ Ideal.span {ϖ ^ d i}) =
      (Finset.univ.filter (fun i : ι ↦ t < d i)).card := by
  rw [torsionRankGt_pi]
  simp_rw [torsionRankGt_quotient_span_pow hϖ]
  simp

/-- Cyclic decomposition counting corollary: if `M ≃ₗ[R] ∀ i : ι, R ⧸ Ideal.span {ϖ ^ d i}` over a
discrete valuation ring `R` with irreducible uniformizer `ϖ`, then `torsionRankGt R ϖ t M` counts
the indices `i` satisfying `t < d i`. -/
theorem _root_.LinearEquiv.torsionRankGt_eq_card_filter {M : Type v} [AddCommGroup M] [Module R M]
    {ι : Type*} [Fintype ι] {ϖ : R} (hϖ : Irreducible ϖ) {d : ι → ℕ}
    (e : M ≃ₗ[R] (∀ i : ι, R ⧸ Ideal.span {ϖ ^ d i})) (t : ℕ) :
    torsionRankGt R ϖ t M = (Finset.univ.filter (fun i : ι ↦ t < d i)).card :=
  (e.torsionRankGt_eq ϖ t).trans (torsionRankGt_pi_quotient_span_pow hϖ t d)

/-- Structure theorem for finitely generated torsion modules over a discrete valuation ring `R` with
irreducible uniformizer `ϖ`: every such module is `R`-linearly isomorphic to
`∀ i : Fin m, R ⧸ Ideal.span {ϖ ^ d i}` with positive exponents `0 < d i`. -/
theorem exists_equiv_pi_quotient_span_pow_of_isTorsion {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {ϖ : R} (hϖ : Irreducible ϖ) (hM : Module.IsTorsion R M) :
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) ∧
      Nonempty (M ≃ₗ[R] (∀ i : Fin m, R ⧸ Ideal.span {ϖ ^ d i})) := by
  obtain ⟨n, m, d, hd, ⟨eqv⟩⟩ := TauCeti.Module.equiv_pi_prod_pi_quotient_span_pow R M hϖ
  have hn : n = 0 := by
    by_contra hn0
    have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    let v : (Fin n → R) × (∀ i : Fin m, R ⧸ R ∙ ϖ ^ d i) := (Pi.single ⟨0, hpos⟩ 1, 0)
    obtain ⟨⟨a, ha⟩, hav⟩ := @hM (eqv.symm v)
    have hav' : a • v = 0 := by simpa using congr_arg eqv hav
    have ha1 : a * (1 : R) = 0 := by
      simpa [v] using congr_fun (Prod.ext_iff.mp hav').1 ⟨0, hpos⟩
    exact nonZeroDivisors.ne_zero ha (by simpa using ha1)
  subst hn
  exact ⟨m, d, hd, ⟨eqv.trans LinearEquiv.uniqueProd⟩⟩

/-- Over a discrete valuation ring `R` with irreducible uniformizer `ϖ`, for any finitely generated
torsion `R`-module `M`, `0 < torsionRankGt R ϖ t M` holds if and only if there exists `x : M` with
`t < Module.pExponent ϖ x`. -/
theorem torsionRankGt_pos_iff_exists_pExponent_gt {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {ϖ : R} (hϖ : Irreducible ϖ) (hM : Module.IsTorsion R M) (t : ℕ) :
    0 < torsionRankGt R ϖ t M ↔ ∃ x : M, t < Module.pExponent ϖ x := by
  have hM' : Module.IsTorsion' M (Submonoid.powers ϖ) :=
    (Module.isTorsion_iff_isTorsion'_powers hϖ).mp hM
  rw [Nat.pos_iff_ne_zero, ne_eq, torsionRankGt_eq_zero_iff, Submodule.eq_bot_iff]
  push Not
  simp_rw [Module.lt_pExponent_iff hM', Submodule.mem_pPow_smul_top_iff]
  exact ⟨fun ⟨_, ⟨x, hx⟩, hy⟩ ↦ ⟨x, hx ▸ hy⟩, fun ⟨x, hx⟩ ↦ ⟨(ϖ ^ t) • x, ⟨x, rfl⟩, hx⟩⟩

/-- Over a discrete valuation ring `R` with irreducible uniformizer `ϖ`, for any finitely generated
`R`-module `M` and `N : ℕ`, the Jordan–Hölder length of `M ⧸ ((ϖ ^ N) • ⊤)` equals
`∑ i ∈ Finset.range N, torsionRankGt R ϖ i M`. -/
theorem length_quotient_pow_smul_top_eq_sum_torsionRankGt {M : Type v} [AddCommGroup M]
    [Module R M] [Module.Finite R M] {ϖ : R} (hϖ : Irreducible ϖ) (N : ℕ) :
    Module.length R (M ⧸ ((ϖ ^ N) • (⊤ : Submodule R M))) =
      ((∑ i ∈ Finset.range N, torsionRankGt R ϖ i M : ℕ) : ℕ∞) := by
  induction N with
  | zero =>
    have : Subsingleton (M ⧸ ((ϖ ^ 0) • (⊤ : Submodule R M))) :=
      Submodule.Quotient.subsingleton_iff.mpr (by simp)
    simp
  | succ N ih =>
    let S : Submodule R M := (ϖ ^ (N + 1)) • ⊤
    let T : Submodule R M := (ϖ ^ N) • ⊤
    have hST : S ≤ T := Submodule.pPow_smul_top_anti ϖ M (Nat.le_succ N)
    have hexact : Module.length R (M ⧸ S) =
        Module.length R (↥T ⧸ S.comap T.subtype) + Module.length R (M ⧸ T) :=
      TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hST
    have hcomap : S.comap T.subtype = ϖ • (⊤ : Submodule R ↥T) := by
      have h1 : ϖ • (⊤ : Submodule R ↥T) = (ϖ ^ 1) • (⊤ : Submodule R ↥T) := by rw [pow_one]
      rw [h1]
      ext ⟨x, hx⟩
      rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_pPow_smul_top_iff,
        Submodule.mem_pPow_smul_top_iff]
      refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨⟨y, hy⟩, hyx⟩ ↦ ?_⟩
      · refine ⟨⟨(ϖ ^ N) • m, Submodule.mem_pPow_smul_top_iff.mpr ⟨m, rfl⟩⟩, Subtype.ext ?_⟩
        change (ϖ ^ 1) • ((ϖ ^ N) • m) = x
        rw [pow_one, ← mul_smul, ← pow_succ', hm]
      · rcases Submodule.mem_pPow_smul_top_iff.mp hy with ⟨m, rfl⟩
        have hval : ϖ • ((ϖ ^ N) • m) = x := by simpa [pow_one] using congr_arg Subtype.val hyx
        exact ⟨m, by change (ϖ ^ (N + 1)) • m = x; rw [← hval, ← mul_smul, ← pow_succ']⟩
    have : Module.Finite R ↥T := moduleFinite_pPow_smul_top R ϖ N M
    have hstep : Module.length R (↥T ⧸ S.comap T.subtype) = (torsionRankGt R ϖ N M : ℕ∞) := by
      rw [(Submodule.quotEquivOfEq _ _ hcomap).length_eq,
        length_quotient_smul_top_eq_finrank_tensorProduct hϖ]
      rfl
    rw [hexact, hstep, ih, Finset.sum_range_succ, Nat.cast_add, add_comm]

/-- Over a discrete valuation ring `R` with irreducible uniformizer `ϖ`, if `M` is finitely
generated and `torsionRankGt R ϖ t M = 0`, then
`Module.length R M = ∑ i ∈ Finset.range t, torsionRankGt R ϖ i M`. -/
theorem length_eq_sum_torsionRankGt {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {ϖ : R} (hϖ : Irreducible ϖ) {t : ℕ} (ht : torsionRankGt R ϖ t M = 0) :
    Module.length R M = ((∑ i ∈ Finset.range t, torsionRankGt R ϖ i M : ℕ) : ℕ∞) := by
  have hbot : (ϖ ^ t) • (⊤ : Submodule R M) = ⊥ := (torsionRankGt_eq_zero_iff ϖ t).mp ht
  rw [← (Submodule.quotEquivOfEqBot _ hbot).length_eq,
    length_quotient_pow_smul_top_eq_sum_torsionRankGt hϖ t]

/-- Natural-number form of `IsDiscreteValuationRing.length_eq_sum_torsionRankGt`: when
`torsionRankGt R ϖ t M = 0`,
`(Module.length R M).toNat = ∑ i ∈ Finset.range t, torsionRankGt R ϖ i M`. -/
theorem toNat_length_eq_sum_torsionRankGt {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {ϖ : R} (hϖ : Irreducible ϖ) {t : ℕ} (ht : torsionRankGt R ϖ t M = 0) :
    (Module.length R M).toNat = ∑ i ∈ Finset.range t, torsionRankGt R ϖ i M := by
  rw [length_eq_sum_torsionRankGt hϖ ht, ENat.toNat_natCast]

/-- Over a discrete valuation ring `R` with irreducible uniformizer `ϖ`, if `M` is finitely
generated and `torsionRankGt R ϖ t M = 0`, then
`(Module.length R M).toNat ≤ t * torsionRankGt R ϖ 0 M`. -/
theorem toNat_length_le_mul_torsionRankGt_zero {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {ϖ : R} (hϖ : Irreducible ϖ) {t : ℕ} (ht : torsionRankGt R ϖ t M = 0) :
    (Module.length R M).toNat ≤ t * torsionRankGt R ϖ 0 M := by
  rw [toNat_length_eq_sum_torsionRankGt hϖ ht]
  calc
    ∑ i ∈ Finset.range t, torsionRankGt R ϖ i M
      ≤ ∑ _i ∈ Finset.range t, torsionRankGt R ϖ 0 M :=
        Finset.sum_le_sum fun i _ ↦ torsionRankGt_antitone ϖ M (Nat.zero_le i)
    _ = t * torsionRankGt R ϖ 0 M := by simp

end DVRTorsionRankBasic

/-! ### 2. Injective monotonicity and exact-sequence shift inequalities -/

section DVRExactSequenceBounds

universe u v w

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private theorem finrank_residueTensor_self :
    Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] R) = 1 :=
  ((TensorProduct.AlgebraTensorModule.rid R (IsLocalRing.ResidueField R)
    (IsLocalRing.ResidueField R)).finrank_eq).trans (Module.finrank_self _)

private theorem finrank_residueTensor_fin_fun (k : ℕ) :
    Module.finrank (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField R ⊗[R] (Fin k → R)) = k := by
  obtain ⟨π, _⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [← torsionRankGt_zero R π (Fin k → R), torsionRankGt_pi]
  simp_rw [torsionRankGt_zero R π R, finrank_residueTensor_self]
  simp

private theorem finrank_residueTensor_le_of_injective {U : Type v} {V : Type w}
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [Module.Finite R V]
    {g : U →ₗ[R] V} (hg : Function.Injective g) :
    Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] U) ≤
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] V) := by
  let κ := IsLocalRing.ResidueField R
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, m, e, he, ⟨eqv⟩⟩ := TauCeti.Module.equiv_pi_prod_pi_quotient_span_pow R V hπ
  have hdimV : Module.finrank κ (κ ⊗[R] V) = n + m := by
    rw [← torsionRankGt_zero R π V, eqv.torsionRankGt_eq π 0, torsionRankGt_prod,
      torsionRankGt_zero R π (Fin n → R), finrank_residueTensor_fin_fun n,
      torsionRankGt_pi_quotient_span_pow hπ 0 e,
      Finset.filter_true_of_mem (fun i _ ↦ he i), Finset.card_fin]
  let qMap : (Fin m → R) →ₗ[R] (∀ i : Fin m, R ⧸ R ∙ π ^ e i) :=
    LinearMap.pi fun i ↦ (R ∙ π ^ e i).mkQ ∘ₗ LinearMap.proj i
  have hqMap : Function.Surjective qMap := fun y ↦ by
    choose r hr using fun i : Fin m ↦ Submodule.Quotient.mk_surjective _ (y i)
    exact ⟨r, funext fun i ↦ hr i⟩
  let splitEquiv : ((Fin n ⊕ Fin m) → R) ≃ₗ[R] (Fin n → R) × (Fin m → R) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) R R
  let Φ : ((Fin n ⊕ Fin m) → R) →ₗ[R] V :=
    eqv.symm.toLinearMap ∘ₗ (LinearMap.id.prodMap qMap) ∘ₗ splitEquiv.toLinearMap
  have hΦ : Function.Surjective Φ :=
    eqv.symm.surjective.comp ((Function.Surjective.prodMap Function.surjective_id hqMap).comp
      splitEquiv.surjective)
  let P : Submodule R ((Fin n ⊕ Fin m) → R) := (LinearMap.range g).comap Φ
  have hP_le : Module.finrank R P ≤ n + m := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le P
  let eU : ↥(LinearMap.range g) ≃ₗ[R] U := (LinearEquiv.ofInjective g hg).symm
  let ψ : ↥P →ₗ[R] U :=
    eU.toLinearMap ∘ₗ
      { toFun := fun p ↦ ⟨Φ p.1, p.2⟩
        map_add' := fun x y ↦ by ext; simp
        map_smul' := fun r x ↦ by ext; simp }
  have hψ : Function.Surjective ψ := fun u ↦ by
    obtain ⟨w, hw⟩ := hΦ (g u)
    exact ⟨⟨w, ⟨u, hw.symm⟩⟩, hg (by simpa [ψ, eU] using hw)⟩
  let r := Module.finrank R P
  let bP : Module.Basis (Fin r) R P := Module.finBasis R P
  have hfinP : Module.finrank κ (κ ⊗[R] P) = r :=
    (bP.repr.trans (Finsupp.linearEquivFunOnFinite R R (Fin r)) |>
      finrank_residueTensor_congr R).trans (finrank_residueTensor_fin_fun r)
  calc
    Module.finrank κ (κ ⊗[R] U) ≤ Module.finrank κ (κ ⊗[R] P) :=
      finrank_residueTensor_le_of_surjective R hψ
    _ = r := hfinP
    _ ≤ n + m := hP_le
    _ = Module.finrank κ (κ ⊗[R] V) := hdimV.symm

/-- Over a discrete valuation ring `R`, for any finitely generated `R`-module `B` and injective
`R`-linear map `f : A →ₗ[R] B`, `torsionRankGt R ϖ t A ≤ torsionRankGt R ϖ t B`. -/
theorem torsionRankGt_le_of_injective {A : Type v} {B : Type w}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module.Finite R B]
    {f : A →ₗ[R] B} (hf : Function.Injective f) (ϖ : R) (t : ℕ) :
    torsionRankGt R ϖ t A ≤ torsionRankGt R ϖ t B := by
  have : Module.Finite R ↥((ϖ ^ t) • (⊤ : Submodule R B)) := moduleFinite_pPow_smul_top R ϖ t B
  let g : ↥((ϖ ^ t) • (⊤ : Submodule R A)) →ₗ[R] ↥((ϖ ^ t) • (⊤ : Submodule R B)) :=
    { toFun := fun x ↦ ⟨f x.1, by
        rcases Submodule.mem_pPow_smul_top_iff.mp x.2 with ⟨a, ha⟩
        exact Submodule.mem_pPow_smul_top_iff.mpr ⟨f a, by rw [← map_smul, ha]⟩⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun r x ↦ by ext; simp }
  have hg : Function.Injective g := fun x y hxy ↦
    Subtype.ext (hf (congr_arg Subtype.val hxy))
  exact finrank_residueTensor_le_of_injective hg

/-- Kernel-annihilated exact-sequence shift bound: if `K →[i] A →[g] B` is an exact sequence of
`R`-modules over a discrete valuation ring `R` with `B` finitely generated and
`(ϖ ^ e) • (⊤ : Submodule R K) = ⊥`, then `torsionRankGt R ϖ (t + e) A ≤ torsionRankGt R ϖ t B`. -/
theorem torsionRankGt_add_le_of_exact_of_ker_annihilated {K A B : Type*}
    [AddCommGroup K] [Module R K] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B]
    {i : K →ₗ[R] A} {g : A →ₗ[R] B} (h_exact : Function.Exact i g) {ϖ : R} {e : ℕ}
    (hK : (ϖ ^ e) • (⊤ : Submodule R K) = ⊥) (t : ℕ) :
    torsionRankGt R ϖ (t + e) A ≤ torsionRankGt R ϖ t B := by
  let I := LinearMap.range g
  let N_I := (ϖ ^ t) • (⊤ : Submodule R ↥I)
  let N_A := (ϖ ^ (t + e)) • (⊤ : Submodule R A)
  have hwelldef : ∀ (a₁ a₂ : A), g ((ϖ ^ t) • a₁) = g ((ϖ ^ t) • a₂) →
      (ϖ ^ (t + e)) • a₁ = (ϖ ^ (t + e)) • a₂ := fun a₁ a₂ hgeq ↦ by
    have hker : (ϖ ^ t) • a₁ - (ϖ ^ t) • a₂ ∈ LinearMap.ker g := by
      rwa [LinearMap.mem_ker, map_sub, sub_eq_zero]
    obtain ⟨k, hk⟩ := (h_exact _).mp hker
    have hk0 : (ϖ ^ e) • k = 0 := by
      have hmem : (ϖ ^ e) • k ∈ (ϖ ^ e) • (⊤ : Submodule R K) :=
        Submodule.mem_pPow_smul_top_iff.mpr ⟨k, rfl⟩
      rwa [hK, Submodule.mem_bot] at hmem
    have hmul : (ϖ ^ e) • ((ϖ ^ t) • a₁ - (ϖ ^ t) • a₂) = 0 := by
      rw [← hk, ← map_smul, hk0, map_zero]
    rwa [smul_sub, sub_eq_zero, ← mul_smul, ← mul_smul, ← pow_add, add_comm e t] at hmul
  have hexists : ∀ y : ↥N_I, ∃ a : A, g ((ϖ ^ t) • a) = y.1.1 := by
    rintro ⟨⟨b, hb⟩, hy⟩
    rcases Submodule.mem_pPow_smul_top_iff.mp hy with ⟨⟨b₀, a, rfl⟩, hby⟩
    exact ⟨a, (map_smul g (ϖ ^ t) a).trans (congr_arg Subtype.val hby)⟩
  classical
  let ψ : ↥N_I →ₗ[R] ↥N_A :=
    { toFun := fun y ↦ ⟨(ϖ ^ (t + e)) • Classical.choose (hexists y),
        Submodule.mem_pPow_smul_top_iff.mpr ⟨Classical.choose (hexists y), rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        have heq : g ((ϖ ^ t) • Classical.choose (hexists (x + y))) =
            g ((ϖ ^ t) • (Classical.choose (hexists x) + Classical.choose (hexists y))) := by
          rw [Classical.choose_spec (hexists (x + y)), smul_add, map_add,
            Classical.choose_spec (hexists x), Classical.choose_spec (hexists y)]
          rfl
        simpa [smul_add] using hwelldef _ _ heq
      map_smul' := fun r x ↦ Subtype.ext <| by
        have heq : g ((ϖ ^ t) • Classical.choose (hexists (r • x))) =
            g ((ϖ ^ t) • (r • Classical.choose (hexists x))) := by
          rw [Classical.choose_spec (hexists (r • x)), smul_comm (ϖ ^ t) r, map_smul,
            Classical.choose_spec (hexists x)]
          rfl
        simpa [smul_comm (ϖ ^ (t + e)) r] using hwelldef _ _ heq }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨z, hz⟩
    rcases Submodule.mem_pPow_smul_top_iff.mp hz with ⟨a, rfl⟩
    let y : ↥N_I := ⟨⟨g ((ϖ ^ t) • a), ⟨(ϖ ^ t) • a, rfl⟩⟩,
      Submodule.mem_pPow_smul_top_iff.mpr
        ⟨⟨g a, ⟨a, rfl⟩⟩, Subtype.ext (map_smul g (ϖ ^ t) a).symm⟩⟩
    exact ⟨y, Subtype.ext (hwelldef _ a (Classical.choose_spec (hexists y)))⟩
  have : Module.Finite R ↥N_I := moduleFinite_pPow_smul_top R ϖ t ↥I
  exact (finrank_residueTensor_le_of_surjective R hψ_surj).trans
    (torsionRankGt_le_of_injective I.injective_subtype ϖ t)

/-- Cokernel-annihilated exact-sequence shift bound: if `K →[i] A →[g] B` is an exact sequence of
`R`-modules over a discrete valuation ring `R` with `K` finitely generated and
`(ϖ ^ e) • (⊤ : Submodule R B) = ⊥`, then `torsionRankGt R ϖ (t + e) A ≤ torsionRankGt R ϖ t K`. -/
theorem torsionRankGt_add_le_of_exact_of_coker_annihilated {K A B : Type*}
    [AddCommGroup K] [Module R K] [Module.Finite R K] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    {i : K →ₗ[R] A} {g : A →ₗ[R] B} (h_exact : Function.Exact i g) {ϖ : R} {e : ℕ}
    (hB : (ϖ ^ e) • (⊤ : Submodule R B) = ⊥) (t : ℕ) :
    torsionRankGt R ϖ (t + e) A ≤ torsionRankGt R ϖ t K := by
  let N_K := (ϖ ^ t) • (⊤ : Submodule R K)
  let M_K := N_K.map i
  have hle : (ϖ ^ (t + e)) • (⊤ : Submodule R A) ≤ M_K := fun x hx ↦ by
    rcases Submodule.mem_pPow_smul_top_iff.mp hx with ⟨a, rfl⟩
    have hg0 : g ((ϖ ^ e) • a) = 0 := by
      have hmem : (ϖ ^ e) • g a ∈ (ϖ ^ e) • (⊤ : Submodule R B) :=
        Submodule.mem_pPow_smul_top_iff.mpr ⟨g a, rfl⟩
      rw [hB, Submodule.mem_bot] at hmem
      rw [map_smul, hmem]
    obtain ⟨k, hk⟩ := (h_exact ((ϖ ^ e) • a)).mp hg0
    exact Submodule.mem_map.mpr ⟨(ϖ ^ t) • k, Submodule.mem_pPow_smul_top_iff.mpr ⟨k, rfl⟩,
      by rw [map_smul, hk, ← mul_smul, ← pow_add]⟩
  have : Module.Finite R ↥N_K := moduleFinite_pPow_smul_top R ϖ t K
  let q : ↥N_K →ₗ[R] ↥M_K :=
    { toFun := fun x ↦ ⟨i x.1, Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun r x ↦ by ext; simp }
  have hq : Function.Surjective q := fun ⟨_, hy⟩ ↦ by
    rcases Submodule.mem_map.mp hy with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩
  have : Module.Finite R ↥M_K := Module.Finite.of_surjective q hq
  exact (finrank_residueTensor_le_of_injective (Submodule.inclusion_injective hle)).trans
    (finrank_residueTensor_le_of_surjective R hq)

end DVRExactSequenceBounds

/-! ### 3. Cyclic-quotient surjection splitting and exponent shift calculus -/

section DVRCyclicSummandSplitting

universe u v w

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

omit [IsDiscreteValuationRing R] in
private theorem dvd_pow_iff_le_of_irreducible {ϖ : R} (hϖ : Irreducible ϖ) {a b : ℕ} :
    ϖ ^ a ∣ ϖ ^ b ↔ a ≤ b := by
  refine ⟨fun hdvd ↦ ?_, fun hab ↦ pow_dvd_pow ϖ hab⟩
  by_contra! hgt
  rcases hdvd with ⟨c, hc⟩
  rcases pow_dvd_pow ϖ hgt with ⟨q, hq⟩
  have hmul : ϖ ^ b * 1 = ϖ ^ b * (ϖ * (q * c)) :=
    (mul_one _).trans (hc.trans (by rw [hq, pow_succ]; ring))
  have h1 : ϖ * (q * c) = 1 := (mul_left_cancel₀ (pow_ne_zero b hϖ.ne_zero) hmul).symm
  exact hϖ.not_isUnit (IsUnit.of_mul_eq_one (q * c) h1)

private theorem notMem_maximalIdeal_of_sub_one_mem_span_pow {ϖ z : R} (hϖ : Irreducible ϖ)
    {c : ℕ} (hc : 1 ≤ c) (hz : z - 1 ∈ Ideal.span {ϖ ^ c}) :
    z ∉ IsLocalRing.maximalIdeal R := fun hz_max ↦ by
  have hdiff : z - 1 ∈ IsLocalRing.maximalIdeal R := by
    rw [hϖ.maximalIdeal_eq]
    rcases Ideal.mem_span_singleton.mp hz with ⟨q, hq⟩
    exact Ideal.mem_span_singleton.mpr
      (hq ▸ by simpa using dvd_mul_of_dvd_left (pow_dvd_pow ϖ hc) q)
  have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    simpa using Ideal.sub_mem (IsLocalRing.maximalIdeal R) hz_max hdiff
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private theorem isUnit_of_pPow_pred_smul_mk_ne_zero {ϖ : R} (hϖ : Irreducible ϖ)
    {m d : ℕ} (hm : 1 ≤ m) (hdm : d ≤ m) {r : R}
    (hne : (ϖ ^ (m - 1)) • (Submodule.Quotient.mk r : R ⧸ Ideal.span {ϖ ^ d}) ≠ 0) :
    IsUnit r ∧ d = m := by
  have hr_unit : IsUnit r := by
    by_contra hnu
    have hrmax : r ∈ Ideal.span {ϖ} := by
      rwa [← hϖ.maximalIdeal_eq, IsLocalRing.mem_maximalIdeal]
    rcases Ideal.mem_span_singleton.mp hrmax with ⟨c, rfl⟩
    apply hne
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
    exact dvd_mul_of_dvd_left (pow_dvd_pow ϖ hdm) c
  refine ⟨hr_unit, ?_⟩
  by_contra hne_dm
  apply hne
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left (pow_dvd_pow ϖ (by omega : d ≤ m - 1)) r

/-- Maximal-exponent splitting: over a discrete valuation ring `R` with irreducible uniformizer `ϖ`,
if `A` is finitely generated with `(ϖ ^ m) • (⊤ : Submodule R A) = ⊥` and `x : A` satisfies
`Module.pExponent ϖ x = m`, then `R ∙ x` has a direct-sum complement `C ≤ A` and
`↥(R ∙ x) ≃ₗ[R] (R ⧸ Ideal.span {ϖ ^ m})`. -/
theorem exists_isCompl_span_of_pExponent_eq_max {A : Type v} [AddCommGroup A] [Module R A]
    [Module.Finite R A] {ϖ : R} (hϖ : Irreducible ϖ) {m : ℕ}
    (hA : (ϖ ^ m) • (⊤ : Submodule R A) = ⊥) {x : A} (hx : Module.pExponent ϖ x = m) :
    ∃ C : Submodule R A,
      IsCompl (R ∙ x) C ∧ Nonempty (↥(R ∙ x) ≃ₗ[R] (R ⧸ Ideal.span {ϖ ^ m})) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have htop : (⊤ : Submodule R A) = ⊥ := by simpa using hA
    have : Subsingleton A := subsingleton_of_forall_eq 0 fun a ↦ by
      have ha : a ∈ (⊥ : Submodule R A) := htop ▸ Submodule.mem_top
      rwa [Submodule.mem_bot] at ha
    have : Subsingleton (R ⧸ Ideal.span {ϖ ^ 0}) := by
      rw [pow_zero, Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_one]
    have hbot_span : (R ∙ x) = ⊥ := Subsingleton.elim _ _
    refine ⟨⊥, ?_, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
    rw [hbot_span]
    exact ⟨disjoint_bot_left, codisjoint_iff.mpr (by simp [htop])⟩
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hT' : Module.IsTorsion' A (Submonoid.powers ϖ) :=
      Module.isTorsion'_powers_of_pPow_smul_top_eq_bot hA
    have hT : Module.IsTorsion R A := (Module.isTorsion_iff_isTorsion'_powers hϖ).mpr hT'
    obtain ⟨n, d, _, ⟨eqv⟩⟩ := exists_equiv_pi_quotient_span_pow_of_isTorsion hϖ hT
    have hdm : ∀ i : Fin n, d i ≤ m := fun i ↦ by
      let z := eqv.symm (Pi.single i (Submodule.Quotient.mk 1))
      have hz0 : (ϖ ^ m) • z = 0 := by
        have hmem : (ϖ ^ m) • z ∈ (ϖ ^ m) • (⊤ : Submodule R A) :=
          Submodule.mem_pPow_smul_top_iff.mpr ⟨z, rfl⟩
        rwa [hA, Submodule.mem_bot] at hmem
      have hmk0 : (ϖ ^ m) • (Submodule.Quotient.mk 1 : R ⧸ Ideal.span {ϖ ^ d i}) = 0 := by
        simpa [z] using congr_fun (congr_arg eqv hz0) i
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton] at hmk0
      exact (dvd_pow_iff_le_of_irreducible hϖ).mp hmk0
    have hx_ne : (ϖ ^ (m - 1)) • x ≠ 0 := by
      have hx_pos : x ≠ 0 := by rw [← (Module.pExponent_pos_iff hT'), hx]; omega
      simpa [hx] using Module.pPow_pred_pExponent_smul_ne_zero hT' hx_pos
    have hex_i : ∃ i : Fin n, (ϖ ^ (m - 1)) • (eqv x i) ≠ 0 := by
      by_contra! hall
      exact hx_ne (eqv.injective (by ext i; simpa using hall i))
    obtain ⟨i₀, hi₀⟩ := hex_i
    obtain ⟨r₀, hr₀⟩ := Submodule.Quotient.mk_surjective _ (eqv x i₀)
    rw [← hr₀] at hi₀
    obtain ⟨⟨u₀, rfl⟩, hdi₀⟩ := isUnit_of_pPow_pred_smul_mk_ne_zero hϖ hm (hdm i₀) hi₀
    let e_i₀ : (R ⧸ Ideal.span {ϖ ^ d i₀}) ≃ₗ[R] (R ⧸ Ideal.span {ϖ ^ m}) :=
      Submodule.quotEquivOfEq _ _ (by rw [hdi₀])
    let p : A →ₗ[R] (R ⧸ Ideal.span {ϖ ^ m}) :=
      (LinearMap.lsmul R (R ⧸ Ideal.span {ϖ ^ m}) (↑u₀⁻¹ : R)) ∘ₗ
        e_i₀.toLinearMap ∘ₗ (LinearMap.proj i₀) ∘ₗ eqv.toLinearMap
    have hker_s : Ideal.span {ϖ ^ m} ≤ LinearMap.ker (LinearMap.toSpanSingleton R A x) := by
      rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      simpa [hx] using Module.pPow_pExponent_smul hT' x
    let s : (R ⧸ Ideal.span {ϖ ^ m}) →ₗ[R] A :=
      Submodule.liftQ (Ideal.span {ϖ ^ m}) (LinearMap.toSpanSingleton R A x) hker_s
    have hsp : p.comp s = LinearMap.id := LinearMap.ext fun q ↦ by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change (↑u₀⁻¹ : R) • e_i₀ (eqv (r • x) i₀) = Submodule.Quotient.mk r
      rw [map_smul, Pi.smul_apply, ← hr₀, map_smul, smul_comm]
      have he1 : e_i₀ (Submodule.Quotient.mk (u₀ : R)) = (u₀ : R) • Submodule.Quotient.mk 1 := by
        change Submodule.Quotient.mk (u₀ : R) =
          (u₀ : R) • (Submodule.Quotient.mk 1 : R ⧸ Ideal.span {ϖ ^ m})
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [he1, ← mul_smul, ← mul_smul, mul_assoc, Units.inv_mul, mul_one,
        ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    have hran_s : LinearMap.range s = (R ∙ x) := by
      rw [Submodule.range_liftQ, LinearMap.span_singleton_eq_range]
    have hs_inj : Function.Injective s :=
      Function.LeftInverse.injective fun q ↦ by simpa using LinearMap.congr_fun hsp q
    refine ⟨LinearMap.ker p, ?_,
      ⟨(LinearEquiv.ofEq _ _ hran_s.symm).trans (LinearEquiv.ofInjective s hs_inj).symm⟩⟩
    rw [← hran_s]
    exact isCompl_range_ker_of_comp_eq_id s p hsp

private theorem nonempty_kerDomRestrictSurjQuotientEquiv {S : Type*} [AddCommGroup S] [Module R S]
    {ϖ : R} (hϖ : Irreducible ϖ) {c d : ℕ} (hcd : c ≤ d)
    (eS : S ≃ₗ[R] (R ⧸ Ideal.span {ϖ ^ d})) {g : S →ₗ[R] (R ⧸ Ideal.span {ϖ ^ c})}
    (hg : Function.Surjective g) :
    Nonempty ((R ⧸ Ideal.span {ϖ ^ (d - c)}) ≃ₗ[R] ↥(LinearMap.ker g)) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · have : Subsingleton (R ⧸ Ideal.span {ϖ ^ 0}) := by
      rw [pow_zero, Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_one]
    have hker_top : LinearMap.ker g = ⊤ :=
      LinearMap.ker_eq_top.mpr (LinearMap.ext fun x ↦ Subsingleton.elim (g x) 0)
    exact ⟨eS.symm.trans (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hker_top.symm))⟩
  · have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
    let z₀ : S := eS.symm (Submodule.Quotient.mk 1)
    obtain ⟨s₀, hs₀⟩ := hg (Submodule.Quotient.mk 1)
    obtain ⟨r₀, hr₀⟩ := Submodule.Quotient.mk_surjective _ (eS s₀)
    have hs₀_eq : s₀ = r₀ • z₀ := eS.injective <| by
      rw [map_smul, eS.apply_symm_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, hr₀]
    obtain ⟨u₁, hu₁⟩ := Submodule.Quotient.mk_surjective _ (g z₀)
    have hu₁_unit : IsUnit u₁ := by
      have hmk : (Submodule.Quotient.mk (r₀ * u₁) : R ⧸ Ideal.span {ϖ ^ c}) =
          Submodule.Quotient.mk 1 := by
        rw [← smul_eq_mul, Submodule.Quotient.mk_smul, hu₁, ← map_smul, ← hs₀_eq, hs₀]
      by_contra hnu
      exact notMem_maximalIdeal_of_sub_one_mem_span_pow hϖ hc1 ((Submodule.Quotient.eq _).mp hmk)
        (Ideal.mul_mem_left _ r₀ ((IsLocalRing.mem_maximalIdeal u₁).mpr hnu))
    let ψ : R →ₗ[R] ↥(LinearMap.ker g) :=
      { toFun := fun r ↦ ⟨(r * ϖ ^ c) • z₀, by
          rw [LinearMap.mem_ker, map_smul, ← hu₁, ← Submodule.Quotient.mk_smul, smul_eq_mul,
            Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
          exact ⟨r * u₁, by ring⟩⟩
        map_add' := fun a b ↦ by ext; simp [add_mul, add_smul]
        map_smul' := fun a b ↦ by ext; simp [mul_assoc, mul_smul] }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨x, hx⟩
      obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (eS x)
      have hx_eq : x = r • z₀ := eS.injective <| by
        rw [map_smul, eS.apply_symm_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, hr]
      have hgx : (Submodule.Quotient.mk (r * u₁) : R ⧸ Ideal.span {ϖ ^ c}) = 0 := by
        rw [← smul_eq_mul, Submodule.Quotient.mk_smul, hu₁, ← map_smul, ← hx_eq, hx]
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hgx
      rcases hu₁_unit with ⟨u, rfl⟩
      rcases hgx with ⟨q, hq⟩
      have hru : r = (q * ↑u⁻¹) * ϖ ^ c := by
        calc
          r = r * u * ↑u⁻¹ := by simp
          _ = (q * ↑u⁻¹) * ϖ ^ c := by rw [hq]; ring
      exact ⟨q * ↑u⁻¹, Subtype.ext (by simp [ψ, hx_eq, hru])⟩
    have hker : Ideal.span {ϖ ^ (d - c)} = LinearMap.ker ψ := by
      ext r
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change r ∈ Ideal.span {ϖ ^ (d - c)} ↔ (r * ϖ ^ c) • z₀ = 0
      have hz₀ : (r * ϖ ^ c) • z₀ = 0 ↔ r * ϖ ^ c ∈ Ideal.span {ϖ ^ d} := by
        rw [← eS.map_eq_zero_iff, map_smul, eS.apply_symm_apply, ← Submodule.Quotient.mk_smul,
          smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      have hd : ϖ ^ d = ϖ ^ (d - c) * ϖ ^ c := by rw [← pow_add, Nat.sub_add_cancel hcd]
      rw [hz₀, Ideal.mem_span_singleton, Ideal.mem_span_singleton, hd]
      exact (mul_dvd_mul_iff_right (pow_ne_zero c hϖ.ne_zero)).symm
    exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (ψ.quotKerEquivOfSurjective hψ_surj)⟩

/-- Cyclic-quotient surjection splitting: over a discrete valuation ring `R` with irreducible
uniformizer `ϖ`, given a finitely generated torsion `R`-module `A` and a surjective `R`-linear map
`f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ c}`, there exist complementary submodules `S, C ≤ A` and an
exponent `d ≥ c` such that `↥S ≃ₗ[R] R ⧸ Ideal.span {ϖ ^ d}` and `f` maps `S` surjectively onto
`R ⧸ Ideal.span {ϖ ^ c}`. -/
theorem exists_cyclic_summand_surj_of_surj_quotient_span_pow {A : Type v} [AddCommGroup A]
    [Module R A] [Module.Finite R A] {ϖ : R} (hϖ : Irreducible ϖ) (hA : Module.IsTorsion R A)
    {c : ℕ} {f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ c}} (hf : Function.Surjective f) :
    ∃ (S C : Submodule R A) (d : ℕ),
      IsCompl S C ∧ c ≤ d ∧ Nonempty (↥S ≃ₗ[R] (R ⧸ Ideal.span {ϖ ^ d})) ∧
        Function.Surjective (f.domRestrict S) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · have : Subsingleton (R ⧸ Ideal.span {ϖ ^ 0}) := by
      rw [pow_zero, Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_one]
    exact ⟨⊥, ⊤, 0, isCompl_bot_top, le_rfl, ⟨LinearEquiv.ofSubsingleton _ _⟩,
      fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  · have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
    obtain ⟨n, a, _, ⟨eqv⟩⟩ := exists_equiv_pi_quotient_span_pow_of_isTorsion hϖ hA
    let g : (∀ i : Fin n, R ⧸ Ideal.span {ϖ ^ a i}) →ₗ[R] R ⧸ Ideal.span {ϖ ^ c} :=
      f ∘ₗ eqv.symm.toLinearMap
    obtain ⟨v, hv⟩ := (hf.comp eqv.symm.surjective) (Submodule.Quotient.mk 1)
    have hgv : g v = Submodule.Quotient.mk 1 := hv
    have hv_sum : v = ∑ i : Fin n, LinearMap.single R _ i (v i) := by ext j; simp [Finset.sum_apply]
    have hex_i : ∃ i : Fin n, ∃ u : R, IsUnit u ∧
        g (LinearMap.single R _ i (Submodule.Quotient.mk 1)) = Submodule.Quotient.mk u := by
      by_contra! hall
      have hmem_max : ∀ i : Fin n, ∃ m ∈ IsLocalRing.maximalIdeal R,
          g (LinearMap.single R _ i (v i)) = Submodule.Quotient.mk m := fun i ↦ by
        obtain ⟨r_i, hr_i⟩ := Submodule.Quotient.mk_surjective _ (v i)
        obtain ⟨u_i, hu_i⟩ := Submodule.Quotient.mk_surjective _
          (g (LinearMap.single R _ i (Submodule.Quotient.mk 1)))
        have hu_max : u_i ∈ IsLocalRing.maximalIdeal R :=
          (IsLocalRing.mem_maximalIdeal u_i).mpr fun hu ↦ hall i u_i hu hu_i.symm
        refine ⟨r_i * u_i, Ideal.mul_mem_left _ r_i hu_max, ?_⟩
        have hv_i : v i = r_i • Submodule.Quotient.mk 1 := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, hr_i]
        rw [hv_i, map_smul, map_smul, ← hu_i, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      choose m hm_max hm_eq using hmem_max
      have hsum_eq : (Submodule.Quotient.mk (∑ i : Fin n, m i) : R ⧸ Ideal.span {ϖ ^ c}) =
          Submodule.Quotient.mk 1 := by
        rw [← hgv, hv_sum, map_sum]
        exact ((Finset.sum_congr rfl fun i _ ↦ hm_eq i).trans (by simp)).symm
      exact notMem_maximalIdeal_of_sub_one_mem_span_pow hϖ hc1
        ((Submodule.Quotient.eq _).mp hsum_eq) (Ideal.sum_mem _ fun i _ ↦ hm_max i)
    obtain ⟨i₀, u₀, hu₀, hgu₀⟩ := hex_i
    let s : (R ⧸ Ideal.span {ϖ ^ a i₀}) →ₗ[R] A :=
      eqv.symm.toLinearMap ∘ₗ LinearMap.single R (fun i ↦ R ⧸ Ideal.span {ϖ ^ a i}) i₀
    let p : A →ₗ[R] (R ⧸ Ideal.span {ϖ ^ a i₀}) := (LinearMap.proj i₀) ∘ₗ eqv.toLinearMap
    have hsp : p.comp s = LinearMap.id := LinearMap.ext fun q ↦ by simp [s, p]
    have hs_inj : Function.Injective s :=
      Function.LeftInverse.injective fun q ↦ by simpa using LinearMap.congr_fun hsp q
    let S := LinearMap.range s
    let C := LinearMap.ker p
    have hSC : IsCompl S C := isCompl_range_ker_of_comp_eq_id s p hsp
    have hsurj_S : Function.Surjective (f.domRestrict S) := fun q ↦ by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rcases hu₀ with ⟨u, rfl⟩
      refine ⟨⟨s (Submodule.Quotient.mk (r * ↑u⁻¹)), ⟨Submodule.Quotient.mk (r * ↑u⁻¹), rfl⟩⟩, ?_⟩
      change f (s (Submodule.Quotient.mk (r * ↑u⁻¹))) = Submodule.Quotient.mk r
      have hmk : (Submodule.Quotient.mk (r * ↑u⁻¹) : R ⧸ Ideal.span {ϖ ^ a i₀}) =
          (r * ↑u⁻¹) • Submodule.Quotient.mk 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [hmk, map_smul, map_smul]
      change (r * ↑u⁻¹) • g (LinearMap.single R _ i₀ (Submodule.Quotient.mk 1)) = _
      rw [hgu₀, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_assoc, Units.inv_mul, mul_one]
    have hcd : c ≤ a i₀ := by
      have hz0 : (ϖ ^ a i₀) • (Submodule.Quotient.mk 1 : R ⧸ Ideal.span {ϖ ^ a i₀}) = 0 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_span_singleton_self _
      have hgu0 : (ϖ ^ a i₀) • Submodule.Quotient.mk u₀ = (0 : R ⧸ Ideal.span {ϖ ^ c}) := by
        rw [← hgu₀, ← map_smul, ← map_smul, hz0, map_zero, map_zero]
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton] at hgu0
      rcases hu₀ with ⟨u, rfl⟩
      rcases hgu0 with ⟨q, hq⟩
      exact (dvd_pow_iff_le_of_irreducible hϖ).mp ⟨q * ↑u⁻¹, by
        calc
          ϖ ^ a i₀ = ϖ ^ a i₀ * u * ↑u⁻¹ := by simp
          _ = ϖ ^ c * (q * ↑u⁻¹) := by rw [hq]; ring⟩
    exact ⟨S, C, a i₀, hSC, hcd, ⟨(LinearEquiv.ofInjective s hs_inj).symm⟩, hsurj_S⟩

private theorem exists_exact_ker_of_cyclic_summand_surj {A : Type v} [AddCommGroup A] [Module R A]
    {ϖ : R} (hϖ : Irreducible ϖ) {S C : Submodule R A} (hSC : IsCompl S C)
    {c d : ℕ} (hcd : c ≤ d) (eS : ↥S ≃ₗ[R] (R ⧸ Ideal.span {ϖ ^ d}))
    {f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ c}} (hfS : Function.Surjective (f.domRestrict S)) :
    ∃ (i : (R ⧸ Ideal.span {ϖ ^ (d - c)}) →ₗ[R] ↥(LinearMap.ker f))
      (p : ↥(LinearMap.ker f) →ₗ[R] ↥C),
      Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p := by
  let πC : A →ₗ[R] ↥C :=
    LinearMap.snd R ↥S ↥C ∘ₗ (Submodule.prodEquivOfIsCompl S C hSC).symm.toLinearMap
  let p : ↥(LinearMap.ker f) →ₗ[R] ↥C := πC ∘ₗ (LinearMap.ker f).subtype
  have hp_surj : Function.Surjective p := fun y ↦ by
    obtain ⟨s, hs⟩ := hfS (f y.1)
    have hk_ker : y.1 - s.1 ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hs.symm
    refine ⟨⟨y.1 - s.1, hk_ker⟩, ?_⟩
    change ((Submodule.prodEquivOfIsCompl S C hSC).symm (y.1 - s.1)).2 = y
    rw [map_sub, Prod.snd_sub, Submodule.prodEquivOfIsCompl_symm_apply_right S C hSC y,
      Submodule.prodEquivOfIsCompl_symm_apply_left S C hSC s, sub_zero]
  obtain ⟨eK₀⟩ := nonempty_kerDomRestrictSurjQuotientEquiv hϖ hcd eS hfS
  let incl : ↥(LinearMap.ker (f.domRestrict S)) →ₗ[R] ↥(LinearMap.ker f) :=
    { toFun := fun s ↦ ⟨s.1.1, s.2⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  let i : (R ⧸ Ideal.span {ϖ ^ (d - c)}) →ₗ[R] ↥(LinearMap.ker f) := incl ∘ₗ eK₀.toLinearMap
  have hincl : Function.Injective incl :=
    fun _ _ hxy ↦ Subtype.ext (Subtype.ext (congr_arg (fun z : ↥(LinearMap.ker f) ↦ z.1) hxy))
  have hi_inj : Function.Injective i := hincl.comp eK₀.injective
  have hexact : Function.Exact i p := fun k ↦ by
    change ((Submodule.prodEquivOfIsCompl S C hSC).symm k.1).2 = 0 ↔ k ∈ LinearMap.range i
    rw [Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero S C hSC]
    exact ⟨fun hkS ↦ ⟨eK₀.symm ⟨⟨k.1, hkS⟩, k.2⟩, by simp [i, incl]⟩,
      fun ⟨q, hq⟩ ↦ hq ▸ (eK₀ q).1.2⟩
  exact ⟨i, p, hi_inj, hexact, hp_surj⟩

/-- For any surjective `R`-linear map `f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ c}` from a finitely
generated torsion module `A` over a discrete valuation ring `R` with irreducible uniformizer `ϖ`,
`torsionRankGt R ϖ t A ≤ torsionRankGt R ϖ t (LinearMap.ker f) + 1` for every `t : ℕ`. -/
theorem torsionRankGt_le_ker_add_one_of_surj_quotient_span_pow {A : Type v} [AddCommGroup A]
    [Module R A] [Module.Finite R A] {ϖ : R} (hϖ : Irreducible ϖ) (hA : Module.IsTorsion R A)
    {c : ℕ} {f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ c}} (hf : Function.Surjective f) (t : ℕ) :
    torsionRankGt R ϖ t A ≤ torsionRankGt R ϖ t (LinearMap.ker f) + 1 := by
  obtain ⟨S, C, d, hSC, hcd, ⟨eS⟩, hfS⟩ :=
    exists_cyclic_summand_surj_of_surj_quotient_span_pow hϖ hA hf
  obtain ⟨_, p, _, _, hp_surj⟩ := exists_exact_ker_of_cyclic_summand_surj hϖ hSC hcd eS hfS
  have hA_eq : torsionRankGt R ϖ t A =
      torsionRankGt R ϖ t (R ⧸ Ideal.span {ϖ ^ d}) + torsionRankGt R ϖ t ↥C := by
    rw [← (Submodule.prodEquivOfIsCompl S C hSC).torsionRankGt_eq ϖ t, torsionRankGt_prod,
      eS.torsionRankGt_eq]
  have hC_le : torsionRankGt R ϖ t ↥C ≤ torsionRankGt R ϖ t (LinearMap.ker f) :=
    torsionRankGt_le_of_surjective hp_surj ϖ t
  have hS_le : torsionRankGt R ϖ t (R ⧸ Ideal.span {ϖ ^ d}) ≤ 1 := by
    rw [torsionRankGt_quotient_span_pow hϖ]
    split_ifs <;> omega
  omega

/-- Under a surjective `R`-linear map `f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ c}` from a finitely
generated torsion module `A`, if `(ϖ ^ N) • (⊤ : Submodule R (LinearMap.ker f)) = ⊥`, then
`torsionRankGt R ϖ N A ≤ 1`. -/
theorem torsionRankGt_le_one_of_ker_annihilated {A : Type v}
    [AddCommGroup A] [Module R A] [Module.Finite R A] {ϖ : R} (hϖ : Irreducible ϖ)
    (hA : Module.IsTorsion R A) {c N : ℕ} {f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ c}}
    (hf : Function.Surjective f) (hker : (ϖ ^ N) • (⊤ : Submodule R (LinearMap.ker f)) = ⊥) :
    torsionRankGt R ϖ N A ≤ 1 := by
  have h0 : torsionRankGt R ϖ N (LinearMap.ker f) = 0 := (torsionRankGt_eq_zero_iff ϖ N).mpr hker
  have hle := torsionRankGt_le_ker_add_one_of_surj_quotient_span_pow hϖ hA hf N
  omega

/-- Under a surjective `R`-linear map `f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ c}` from a finitely
generated torsion module `A`, if `(ϖ ^ N) • (⊤ : Submodule R (LinearMap.ker f)) = ⊥`, there exists a
single summand exponent `d ≥ c` such that `torsionRankGt R ϖ u A = 0` whenever `d ≤ u` and `N ≤ u`.
-/
theorem exists_torsionRankGt_eq_zero_of_ker_annihilated {A : Type v}
    [AddCommGroup A] [Module R A] [Module.Finite R A] {ϖ : R} (hϖ : Irreducible ϖ)
    (hA : Module.IsTorsion R A) {c N : ℕ} {f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ c}}
    (hf : Function.Surjective f) (hker : (ϖ ^ N) • (⊤ : Submodule R (LinearMap.ker f)) = ⊥) :
    ∃ d : ℕ, c ≤ d ∧ ∀ u : ℕ, d ≤ u → N ≤ u → torsionRankGt R ϖ u A = 0 := by
  obtain ⟨S, C, d, hSC, hcd, ⟨eS⟩, hfS⟩ :=
    exists_cyclic_summand_surj_of_surj_quotient_span_pow hϖ hA hf
  obtain ⟨_, p, _, _, hp_surj⟩ := exists_exact_ker_of_cyclic_summand_surj hϖ hSC hcd eS hfS
  refine ⟨d, hcd, fun u hdu hNu ↦ ?_⟩
  have hker0 : torsionRankGt R ϖ N (LinearMap.ker f) = 0 :=
    (torsionRankGt_eq_zero_iff ϖ N).mpr hker
  have hker_u : torsionRankGt R ϖ u (LinearMap.ker f) = 0 :=
    Nat.eq_zero_of_le_zero ((torsionRankGt_antitone ϖ (LinearMap.ker f) hNu).trans hker0.le)
  have hC_u : torsionRankGt R ϖ u ↥C = 0 :=
    Nat.eq_zero_of_le_zero ((torsionRankGt_le_of_surjective hp_surj ϖ u).trans hker_u.le)
  have hS_u : torsionRankGt R ϖ u ↥S = 0 := by
    rw [eS.torsionRankGt_eq, torsionRankGt_quotient_span_pow hϖ]
    simp [Nat.not_lt.mpr hdu]
  rw [← (Submodule.prodEquivOfIsCompl S C hSC).torsionRankGt_eq ϖ u, torsionRankGt_prod,
    hS_u, hC_u]

/-- Strict cyclic-rank drop across a cyclic-quotient surjection: over a discrete valuation ring `R`
with irreducible uniformizer `ϖ`, if `A` is finitely generated with
`(ϖ ^ N) • (⊤ : Submodule R A) = ⊥`, `f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ c}` is surjective with
`N ≤ c + e`, and `t < c`, then
`torsionRankGt R ϖ (t + e) (LinearMap.ker f) + 1 ≤ torsionRankGt R ϖ t A`. -/
theorem torsionRankGt_ker_add_le_sub_one_of_surj_quotient_span_pow {A : Type v} [AddCommGroup A]
    [Module R A] [Module.Finite R A] {ϖ : R} (hϖ : Irreducible ϖ) {N c e t : ℕ}
    (hA : (ϖ ^ N) • (⊤ : Submodule R A) = ⊥) {f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ c}}
    (hf : Function.Surjective f) (hN : N ≤ c + e) (ht : t < c) :
    torsionRankGt R ϖ (t + e) (LinearMap.ker f) + 1 ≤ torsionRankGt R ϖ t A := by
  have hT : Module.IsTorsion R A :=
    (Module.isTorsion_iff_isTorsion'_powers hϖ).mpr
      (Module.isTorsion'_powers_of_pPow_smul_top_eq_bot hA)
  obtain ⟨S, C, d, hSC, hcd, ⟨eS⟩, hfS⟩ :=
    exists_cyclic_summand_surj_of_surj_quotient_span_pow hϖ hT hf
  obtain ⟨_, _, _, hexact, _⟩ := exists_exact_ker_of_cyclic_summand_surj hϖ hSC hcd eS hfS
  have hdN : d ≤ N := by
    by_contra! hgt
    have hS0 : torsionRankGt R ϖ N ↥S = 0 :=
      Nat.eq_zero_of_le_zero ((torsionRankGt_le_of_injective S.injective_subtype ϖ N).trans
        ((torsionRankGt_eq_zero_iff ϖ N).mpr hA).le)
    rw [eS.torsionRankGt_eq, torsionRankGt_quotient_span_pow hϖ] at hS0
    simp [hgt] at hS0
  have hdce : d - c ≤ e := by omega
  have hK₀ : (ϖ ^ e) • (⊤ : Submodule R (R ⧸ Ideal.span {ϖ ^ (d - c)})) = ⊥ := by
    rw [← torsionRankGt_eq_zero_iff, torsionRankGt_quotient_span_pow hϖ]
    simp [Nat.not_lt.mpr hdce]
  have hker_le : torsionRankGt R ϖ (t + e) (LinearMap.ker f) ≤ torsionRankGt R ϖ t ↥C :=
    torsionRankGt_add_le_of_exact_of_ker_annihilated hexact hK₀ t
  have hA_eq : torsionRankGt R ϖ t A = 1 + torsionRankGt R ϖ t ↥C := by
    rw [← (Submodule.prodEquivOfIsCompl S C hSC).torsionRankGt_eq ϖ t, torsionRankGt_prod,
      eS.torsionRankGt_eq, torsionRankGt_quotient_span_pow hϖ]
    simp [lt_of_lt_of_le ht hcd]
  omega

/-- Maximal-exponent image rank drop: over a discrete valuation ring `R` with irreducible
uniformizer `ϖ`, if `A` is finitely generated with `(ϖ ^ m) • (⊤ : Submodule R A) = ⊥`, `a ≤ e`,
and `f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ (m - a)}` admits `x : A` with `Module.pExponent ϖ x = m` and
`Module.pExponent ϖ (f x) = m - a`, then for every `t < m`,
`torsionRankGt R ϖ (t + e) (LinearMap.ker f) + 1 ≤ torsionRankGt R ϖ t A`. -/
theorem torsionRankGt_ker_add_le_sub_one_of_max_ord_image {A : Type v} [AddCommGroup A]
    [Module R A] [Module.Finite R A] {ϖ : R} (hϖ : Irreducible ϖ) {m a e t : ℕ}
    (hA : (ϖ ^ m) • (⊤ : Submodule R A) = ⊥) (hae : a ≤ e)
    {f : A →ₗ[R] R ⧸ Ideal.span {ϖ ^ (m - a)}}
    (hx : ∃ x : A, Module.pExponent ϖ x = m ∧ Module.pExponent ϖ (f x) = m - a) (ht : t < m) :
    torsionRankGt R ϖ (t + e) (LinearMap.ker f) + 1 ≤ torsionRankGt R ϖ t A := by
  obtain ⟨x, hxm, hxf⟩ := hx
  obtain ⟨C, hSC, ⟨eS⟩⟩ := exists_isCompl_span_of_pExponent_eq_max hϖ hA hxm
  let S := R ∙ x
  have hfS : Function.Surjective (f.domRestrict S) := by
    rcases eq_or_ne (m - a) 0 with hma0 | hma_ne
    · have : Subsingleton (R ⧸ Ideal.span {ϖ ^ (m - a)}) := by
        rw [hma0, pow_zero, Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_one]
      exact fun y ↦ ⟨0, Subsingleton.elim _ y⟩
    · have hma1 : 1 ≤ m - a := Nat.one_le_iff_ne_zero.mpr hma_ne
      have hQ_tor : Module.IsTorsion' (R ⧸ Ideal.span {ϖ ^ (m - a)}) (Submonoid.powers ϖ) := by
        refine Module.isTorsion'_powers_of_pPow_smul_top_eq_bot (m := m - a) ?_
        rw [← torsionRankGt_eq_zero_iff, torsionRankGt_quotient_span_pow hϖ]
        simp
      have hfx_ne : (ϖ ^ (m - a - 1)) • f x ≠ 0 := by
        have hfx_pos : f x ≠ 0 := by rw [← Module.pExponent_pos_iff hQ_tor, hxf]; omega
        simpa [hxf] using Module.pPow_pred_pExponent_smul_ne_zero hQ_tor hfx_pos
      obtain ⟨r₀, hr₀⟩ := Submodule.Quotient.mk_surjective _ (f x)
      rw [← hr₀] at hfx_ne
      obtain ⟨⟨u₀, rfl⟩, _⟩ := isUnit_of_pPow_pred_smul_mk_ne_zero hϖ hma1 le_rfl hfx_ne
      intro q
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨⟨(r * ↑u₀⁻¹) • x, Submodule.mem_span_singleton.mpr ⟨r * ↑u₀⁻¹, rfl⟩⟩, ?_⟩
      change f ((r * ↑u₀⁻¹) • x) = Submodule.Quotient.mk r
      rw [map_smul, ← hr₀, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_assoc, Units.inv_mul,
        mul_one]
  obtain ⟨_, _, _, hexact, _⟩ := exists_exact_ker_of_cyclic_summand_surj hϖ hSC (Nat.sub_le m a)
    eS hfS
  have hsub_le : m - (m - a) ≤ e := by omega
  have hK₀ : (ϖ ^ e) • (⊤ : Submodule R (R ⧸ Ideal.span {ϖ ^ (m - (m - a))})) = ⊥ := by
    rw [← torsionRankGt_eq_zero_iff, torsionRankGt_quotient_span_pow hϖ]
    simp [Nat.not_lt.mpr hsub_le]
  have hker_le : torsionRankGt R ϖ (t + e) (LinearMap.ker f) ≤ torsionRankGt R ϖ t ↥C :=
    torsionRankGt_add_le_of_exact_of_ker_annihilated hexact hK₀ t
  have hA_eq : torsionRankGt R ϖ t A = 1 + torsionRankGt R ϖ t ↥C := by
    rw [← (Submodule.prodEquivOfIsCompl S C hSC).torsionRankGt_eq ϖ t, torsionRankGt_prod,
      eS.torsionRankGt_eq, torsionRankGt_quotient_span_pow hϖ]
    simp [ht]
  omega

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem pExponent_eq_of_smul_eq_zero_of_pred_ne {M : Type*} [AddCommGroup M]
    [Module R M] {ϖ : R} {x : M} {m : ℕ} (hm0 : (ϖ ^ m) • x = 0)
    (hpred : (ϖ ^ (m - 1)) • x ≠ 0) :
    Module.pExponent ϖ x = m := by
  rw [Module.pExponent_def]
  apply le_antisymm (Nat.sInf_le hm0)
  by_contra! hlt
  have hle : sInf {k : ℕ | (ϖ ^ k) • x = 0} ≤ m - 1 := by omega
  have hs0 : (ϖ ^ sInf {k : ℕ | (ϖ ^ k) • x = 0}) • x = 0 :=
    Nat.sInf_mem (s := {k : ℕ | (ϖ ^ k) • x = 0}) ⟨m, hm0⟩
  exact hpred (by rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hs0, smul_zero])

/-- Exponent preservation under an `R`-linear map for `r • c₀ + y` (`y ∈ M`) when
`Module.pExponent ϖ c₀ = k`, `(ϖ ^ E) • (⊤ : Submodule R M) = ⊥`,
`E < Module.pExponent ϖ (r • c₀ + y)`, and
`(k - Module.pExponent ϖ (r • c₀ + y)) + E < Module.pExponent ϖ (f c₀)`. -/
theorem pExponent_map_smul_add_eq_sub_of_gt_exp {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {ϖ : R} (hϖ : Irreducible ϖ) {c₀ : A} {M : Submodule R A}
    {k E : ℕ} (hc₀ : Module.pExponent ϖ c₀ = k) (hM : (ϖ ^ E) • (⊤ : Submodule R M) = ⊥)
    {r : R} {y : A} (hy : y ∈ M) (hκ : E < Module.pExponent ϖ (r • c₀ + y)) (f : A →ₗ[R] B)
    (hfc₀ : (k - Module.pExponent ϖ (r • c₀ + y)) + E < Module.pExponent ϖ (f c₀)) :
    Module.pExponent ϖ (f (r • c₀ + y)) =
      Module.pExponent ϖ (f c₀) - (k - Module.pExponent ϖ (r • c₀ + y)) := by
  have hy_ann : ∀ n : ℕ, E ≤ n → (ϖ ^ n) • y = 0 := fun n hn ↦ by
    have hmem : (ϖ ^ E) • (⟨y, hy⟩ : M) ∈ (ϖ ^ E) • (⊤ : Submodule R M) :=
      Submodule.mem_pPow_smul_top_iff.mpr ⟨⟨y, hy⟩, rfl⟩
    rw [hM, Submodule.mem_bot] at hmem
    have hyE : (ϖ ^ E) • y = 0 := congr_arg Subtype.val hmem
    rw [← Nat.sub_add_cancel hn, pow_add, mul_smul, hyE, smul_zero]
  have hr_ne : r ≠ 0 := fun hr0 ↦ by
    subst hr0
    have hE0 : (ϖ ^ E) • ((0 : R) • c₀ + y) = 0 := by simp [hy_ann E le_rfl]
    have hle : Module.pExponent ϖ ((0 : R) • c₀ + y) ≤ E := Nat.sInf_le hE0
    omega
  obtain ⟨s, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr_ne hϖ
  set κ : A := ((u : R) * ϖ ^ s) • c₀ + y
  set d : ℕ := Module.pExponent ϖ κ
  have hdE : E < d := hκ
  have hset_κ : {n : ℕ | (ϖ ^ n) • κ = 0}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hd0 : d = 0 := by simp [d, Module.pExponent_def, hemp]
    omega
  have hκ_zero : (ϖ ^ d) • κ = 0 := Nat.sInf_mem hset_κ
  have hκ_pred_ne : (ϖ ^ (d - 1)) • κ ≠ 0 := fun h0 ↦ by
    have hle : d ≤ d - 1 := Nat.sInf_le h0
    omega
  have hc₀_ds : (ϖ ^ (d + s)) • c₀ = 0 := by
    have h1 : (ϖ ^ d * ((u : R) * ϖ ^ s)) • c₀ = 0 := by
      have h := hκ_zero
      rwa [smul_add, hy_ann d hdE.le, add_zero, ← mul_smul] at h
    have hmul : ϖ ^ d * ((u : R) * ϖ ^ s) = (u : R) * ϖ ^ (d + s) := by rw [pow_add]; ring
    rw [hmul, mul_smul] at h1
    simpa using congr_arg ((↑u⁻¹ : R) • ·) h1
  have hc₀_pred_ne : (ϖ ^ (d + s - 1)) • c₀ ≠ 0 := fun h0 ↦ hκ_pred_ne <| by
    have hds1 : d - 1 + s = d + s - 1 := by omega
    have hmul : ϖ ^ (d - 1) * ((u : R) * ϖ ^ s) = (u : R) * ϖ ^ (d + s - 1) := by
      rw [← hds1, pow_add]; ring
    change (ϖ ^ (d - 1)) • (((u : R) * ϖ ^ s) • c₀ + y) = 0
    rw [smul_add, hy_ann (d - 1) (by omega), add_zero, ← mul_smul, hmul, mul_smul, h0, smul_zero]
  have hk_eq : k = d + s :=
    hc₀.symm.trans (pExponent_eq_of_smul_eq_zero_of_pred_ne hc₀_ds hc₀_pred_ne)
  have hs_eq : s = k - d := by omega
  have hset_fc₀ : {n : ℕ | (ϖ ^ n) • f c₀ = 0}.Nonempty :=
    ⟨d + s, by change (ϖ ^ (d + s)) • f c₀ = 0; rw [← map_smul, hc₀_ds, map_zero]⟩
  set L : ℕ := Module.pExponent ϖ (f c₀)
  have hfc₀_zero : (ϖ ^ L) • f c₀ = 0 := Nat.sInf_mem hset_fc₀
  have hL_gt : s + E < L := hs_eq ▸ hfc₀
  have hfc₀_pred_ne : (ϖ ^ (L - 1)) • f c₀ ≠ 0 := fun h0 ↦ by
    have hle : L ≤ L - 1 := Nat.sInf_le h0
    omega
  set m : ℕ := L - s
  have hmE : E < m := by omega
  have hms : m + s = L := by omega
  have hfκ_m : (ϖ ^ m) • f κ = 0 := by
    have hmul : ϖ ^ m * ((u : R) * ϖ ^ s) = (u : R) * ϖ ^ L := by rw [← hms, pow_add]; ring
    rw [← map_smul, smul_add, hy_ann m hmE.le, add_zero, ← mul_smul, hmul, mul_smul, map_smul,
      map_smul, hfc₀_zero, smul_zero]
  have hfκ_pred_ne : (ϖ ^ (m - 1)) • f κ ≠ 0 := by
    have hms1 : m - 1 + s = L - 1 := by omega
    have hmul : ϖ ^ (m - 1) * ((u : R) * ϖ ^ s) = (u : R) * ϖ ^ (L - 1) := by
      rw [← hms1, pow_add]; ring
    have heq : (ϖ ^ (m - 1)) • f κ = (u : R) • ((ϖ ^ (L - 1)) • f c₀) := by
      rw [← map_smul, smul_add, hy_ann (m - 1) (by omega), add_zero, ← mul_smul, hmul, mul_smul,
        map_smul, map_smul]
    rw [heq]
    exact fun h0 ↦ hfc₀_pred_ne (by simpa using congr_arg ((↑u⁻¹ : R) • ·) h0)
  rw [← hs_eq]
  exact pExponent_eq_of_smul_eq_zero_of_pred_ne hfκ_m hfκ_pred_ne

/-- Exponent preservation under an `R`-linear map modulo a complementary bounded summand: if
`IsCompl (R ∙ c₀) M` with `Module.pExponent ϖ c₀ = k` and `(ϖ ^ E) • (⊤ : Submodule R M) = ⊥`, then
for any `κ : A` with `E < Module.pExponent ϖ κ` and any `f : A →ₗ[R] B` with
`(k - Module.pExponent ϖ κ) + E < Module.pExponent ϖ (f c₀)`,
`Module.pExponent ϖ (f κ) = Module.pExponent ϖ (f c₀) - (k - Module.pExponent ϖ κ)`. -/
theorem pExponent_map_eq_sub_of_gt_exp {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {ϖ : R} (hϖ : Irreducible ϖ) {c₀ : A} {M : Submodule R A}
    (hCM : IsCompl (R ∙ c₀) M) {k E : ℕ} (hc₀ : Module.pExponent ϖ c₀ = k)
    (hM : (ϖ ^ E) • (⊤ : Submodule R M) = ⊥) {κ : A} (hκ : E < Module.pExponent ϖ κ)
    (f : A →ₗ[R] B) (hfc₀ : (k - Module.pExponent ϖ κ) + E < Module.pExponent ϖ (f c₀)) :
    Module.pExponent ϖ (f κ) = Module.pExponent ϖ (f c₀) - (k - Module.pExponent ϖ κ) := by
  have htop : (κ : A) ∈ (R ∙ c₀) ⊔ M := hCM.sup_eq_top ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp htop with ⟨z, hz, y, hy, rfl⟩
  rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
  exact pExponent_map_smul_add_eq_sub_of_gt_exp hϖ hc₀ hM hy hκ f hfc₀

end DVRCyclicSummandSplitting

end IsDiscreteValuationRing

/-! ### 4. Concrete `[Nontrivial]` witnesses over `ℤ_[p]` -/

namespace PadicInt

section PadicTorsionRankWitnesses

open IsDiscreteValuationRing

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The model `ℤ_[p]`-module `(ℤ_[p] ⧸ (p^3)) × (ℤ_[p] ⧸ (p))` is nontrivial for every prime `p`. -/
theorem nontrivial_prod_quotient_cube_one :
    Nontrivial ((ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3}) ×
      (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) := by
  have hne : Ideal.span {(p : ℤ_[p])} ≠ ⊤ := by
    rw [← (PadicInt.irreducible_p (p := p)).maximalIdeal_eq]
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top
  have : Nontrivial (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) :=
    Submodule.Quotient.nontrivial_iff.mpr hne
  infer_instance

/-- Explicit evaluation of `torsionRankGt` on `(ℤ_[p] ⧸ (p^3)) × (ℤ_[p] ⧸ (p))` for all `t : ℕ`:
`ρ_0 = 2`, `ρ_1 = 1`, `ρ_2 = 1`, and `ρ_t = 0` for `3 ≤ t`. -/
theorem torsionRankGt_prod_quotient_cube_one (t : ℕ) :
    torsionRankGt ℤ_[p] (p : ℤ_[p]) t
      ((ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3}) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) =
      if t = 0 then 2 else if t < 3 then 1 else 0 := by
  have hp1 : Ideal.span {(p : ℤ_[p])} = Ideal.span {(p : ℤ_[p]) ^ 1} := by rw [pow_one]
  rw [torsionRankGt_prod, hp1,
    torsionRankGt_quotient_span_pow (PadicInt.irreducible_p (p := p)) t 3,
    torsionRankGt_quotient_span_pow (PadicInt.irreducible_p (p := p)) t 1]
  split_ifs <;> omega

/-- Explicit Jordan–Hölder length of `(ℤ_[p] ⧸ (p^3)) × (ℤ_[p] ⧸ (p))` over `ℤ_[p]`, verified via
`IsDiscreteValuationRing.length_eq_sum_torsionRankGt`. -/
theorem length_prod_quotient_cube_one :
    Module.length ℤ_[p]
      ((ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3}) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) = 4 := by
  have ht3 : torsionRankGt ℤ_[p] (p : ℤ_[p]) 3
      ((ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3}) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) = 0 := by
    rw [torsionRankGt_prod_quotient_cube_one]
    decide
  rw [length_eq_sum_torsionRankGt (PadicInt.irreducible_p (p := p)) ht3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    torsionRankGt_prod_quotient_cube_one]
  norm_num

/-- Canonical `ℤ_[p]`-linear projection `(ℤ_[p] ⧸ (p^3)) × (ℤ_[p] ⧸ (p)) → (ℤ_[p] ⧸ (p^2))`
reducing the first factor modulo `p ^ 2`. -/
@[expose] noncomputable def projCubeToSq :
    ((ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3}) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) →ₗ[ℤ_[p]]
      (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 2}) :=
  (Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow (p : ℤ_[p]) (by decide : 2 ≤ 3)))) ∘ₗ
    LinearMap.fst ℤ_[p] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3})
      (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})

/-- Definitional unfolding of `PadicInt.projCubeToSq`. -/
theorem projCubeToSq_def :
    projCubeToSq p =
      (Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr
        (pow_dvd_pow (p : ℤ_[p]) (by decide : 2 ≤ 3)))) ∘ₗ
        LinearMap.fst ℤ_[p] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3})
          (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) := rfl

@[simp, grind =]
theorem projCubeToSq_apply (r₁ r₂ : ℤ_[p]) :
    projCubeToSq p (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 3}) r₁,
        Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])}) r₂) =
      Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 2}) r₁ := rfl

private theorem pExponent_quotient_pow_mk_one {k : ℕ} :
    Module.pExponent (p : ℤ_[p])
      (Submodule.Quotient.mk 1 : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k}) = k := by
  have hbot : ((p : ℤ_[p]) ^ k) •
      (⊤ : Submodule ℤ_[p] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k})) = ⊥ := by
    rw [← torsionRankGt_eq_zero_iff,
      torsionRankGt_quotient_span_pow (PadicInt.irreducible_p (p := p))]
    simp
  have hT : Module.IsTorsion' (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k})
      (Submonoid.powers (p : ℤ_[p])) :=
    Module.isTorsion'_powers_of_pPow_smul_top_eq_bot hbot
  rcases eq_or_ne k 0 with rfl | hk0
  · have : Subsingleton (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 0}) := by
      rw [pow_zero, Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_one]
    rw [Subsingleton.elim (Submodule.Quotient.mk 1 : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 0}) 0,
      Module.pExponent_zero]
  · rw [Module.pExponent_eq_iff hT (Nat.pos_of_ne_zero hk0)]
    refine ⟨?_, ?_⟩
    · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_singleton_self _
    · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, ne_eq, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton]
      intro hdvd
      have hle := (dvd_pow_iff_le_of_irreducible (PadicInt.irreducible_p (p := p))).mp hdvd
      omega

/-- Concrete kernel-shift verification on
`A = (ℤ_[p] ⧸ (p^3)) × (ℤ_[p] ⧸ (p)) → (ℤ_[p] ⧸ (p^2))`: for all `t < 3`,
`torsionRankGt ℤ_[p] p (t + 1) (LinearMap.ker (projCubeToSq p)) + 1 ≤ torsionRankGt ℤ_[p] p t A`.
-/
theorem torsionRankGt_ker_proj_cube_to_sq_le {t : ℕ} (ht : t < 3) :
    torsionRankGt ℤ_[p] (p : ℤ_[p]) (t + 1)
      (LinearMap.ker (projCubeToSq p)) + 1 ≤
      torsionRankGt ℤ_[p] (p : ℤ_[p]) t
        ((ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3}) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) := by
  let A := (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3}) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})
  have hA : ((p : ℤ_[p]) ^ 3) • (⊤ : Submodule ℤ_[p] A) = ⊥ := by
    rw [← torsionRankGt_eq_zero_iff, torsionRankGt_prod_quotient_cube_one]
    decide
  let x₀ : A := (Submodule.Quotient.mk 1, Submodule.Quotient.mk 0)
  have hx₀ : Module.pExponent (p : ℤ_[p]) x₀ = 3 := by
    have hset (n : ℕ) : ((p : ℤ_[p]) ^ n) • x₀ = 0 ↔
        ((p : ℤ_[p]) ^ n) •
          (Submodule.Quotient.mk 1 : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3}) = 0 := by
      rw [Prod.smul_mk, Prod.mk_eq_zero]
      simp
    simp only [Module.pExponent_def, hset]
    exact pExponent_quotient_pow_mk_one p
  have hfx₀ : Module.pExponent (p : ℤ_[p]) (projCubeToSq p x₀) = 3 - 1 := by
    simp only [x₀, Ideal.Quotient.mk_eq_mk, projCubeToSq_apply]
    exact pExponent_quotient_pow_mk_one p
  exact torsionRankGt_ker_add_le_sub_one_of_max_ord_image
    (PadicInt.irreducible_p (p := p)) hA (le_rfl : 1 ≤ 1) ⟨x₀, hx₀, hfx₀⟩ ht

/-- Sharpness witness on `A = (ℤ_[p] ⧸ (p^3)) × (ℤ_[p] ⧸ (p))`: at `t = 1` and `e = 1`, the kernel
of `projCubeToSq p` is annihilated by `p`, so
`torsionRankGt ℤ_[p] p 2 (LinearMap.ker (projCubeToSq p)) + 1 = 1 = torsionRankGt ℤ_[p] p 1 A`. -/
theorem torsionRankGt_ker_proj_cube_to_sq_eq :
    torsionRankGt ℤ_[p] (p : ℤ_[p]) 2 (LinearMap.ker (projCubeToSq p)) + 1 =
      torsionRankGt ℤ_[p] (p : ℤ_[p]) 1
        ((ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3}) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) := by
  have hker_ann :
      ((p : ℤ_[p]) ^ 1) • (⊤ : Submodule ℤ_[p] (LinearMap.ker (projCubeToSq p))) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rcases Submodule.mem_pPow_smul_top_iff.mp hy with ⟨⟨⟨q₁, q₂⟩, hz_ker⟩, rfl⟩
    obtain ⟨r₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨r₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    rcases Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp hz_ker) with ⟨c, rfl⟩
    ext1
    apply Prod.ext
    · change ((p : ℤ_[p]) ^ 1) •
        (Submodule.Quotient.mk ((p : ℤ_[p]) ^ 2 * c) : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3}) = 0
      rw [pow_one, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton]
      exact ⟨c, by ring⟩
    · change ((p : ℤ_[p]) ^ 1) •
        (Submodule.Quotient.mk r₂ : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) = 0
      rw [pow_one, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton]
      exact ⟨r₂, rfl⟩
  have hker1 : torsionRankGt ℤ_[p] (p : ℤ_[p]) 1 (LinearMap.ker (projCubeToSq p)) = 0 :=
    (torsionRankGt_eq_zero_iff (p : ℤ_[p]) 1).mpr hker_ann
  have hker2 : torsionRankGt ℤ_[p] (p : ℤ_[p]) 2 (LinearMap.ker (projCubeToSq p)) = 0 :=
    Nat.eq_zero_of_le_zero
      ((torsionRankGt_antitone (p : ℤ_[p]) _ (by decide : 1 ≤ 2)).trans hker1.le)
  rw [hker2, torsionRankGt_prod_quotient_cube_one]
  decide

end PadicTorsionRankWitnesses

end PadicInt

end
